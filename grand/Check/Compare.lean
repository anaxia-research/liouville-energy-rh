import Lean
open Lean

partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then closure env rest seen else
    let seen := seen.insert n
    let local? : Bool := match env.getModuleIdxFor? n with
      | some idx => let m := env.header.moduleNames[idx.toNat]!
                    (`OAI).isPrefixOf m || (`ComparatorChallenges).isPrefixOf m
      | none => true
    if !local? then closure env rest seen else
    match env.find? n with
    | none => closure env rest seen
    | some ci =>
      let deps := ci.type.getUsedConstants.toList ++
        (match ci with
         | .defnInfo d => d.value.getUsedConstants.toList
         | .thmInfo _ => []
         | .inductInfo i => i.ctors
         | .ctorInfo c => [c.induct]
         | _ => [])
      closure env (deps ++ rest) seen

def isLocal (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => let m := env.header.moduleNames[idx.toNat]!
                (`OAI).isPrefixOf m || (`ComparatorChallenges).isPrefixOf m
  | none => true

def main (args : List String) : IO UInt32 := do
  let chal := args[0]!.toName
  let sol := args[1]!.toName
  let thms := (args.drop 2).map String.toName
  initSearchPath (← findSysroot)
  let envC ← importModules #[{ module := chal }] {} 0
  let envS ← importModules #[{ module := sol }] {} 0
  let cl := closure envC thms {}
  let mut bad := 0
  let mut nloc := 0
  for n in cl.toList do
    if !isLocal envC n then
      -- Mathlib/core constant: must be the same declaration in both
      match envC.find? n, envS.find? n with
      | some a, some b => if a.type != b.type then IO.println s!"MATHLIB TYPE DIFF {n}"; bad := bad + 1
      | _, none => IO.println s!"MISSING in solution: {n}"; bad := bad + 1
      | _, _ => pure ()
      continue
    nloc := nloc + 1
    match envC.find? n, envS.find? n with
    | some a, some b =>
      let same := a.type == b.type && (match a, b with
        | .defnInfo x, .defnInfo y => x.value == y.value
        | .thmInfo _, .thmInfo _ => true
        | .inductInfo x, .inductInfo y => x.ctors == y.ctors && x.numParams == y.numParams && x.numIndices == y.numIndices
        | .ctorInfo _, .ctorInfo _ => true
        | .axiomInfo _, _ => false
        | _, _ => a.isTheorem == b.isTheorem)
      let kindS := match b with | .axiomInfo _ => "AXIOM" | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .opaqueInfo _ => "opaque" | _ => "other"
      if !same then IO.println s!"DIFF {n} ({kindS})"; bad := bad + 1
      else IO.println s!"same {n} ({kindS})"
    | some _, none => IO.println s!"MISSING in solution: {n}"; bad := bad + 1
    | none, _ => pure ()
  IO.println s!"local constants compared: {nloc}; differences: {bad}"
  return (if bad == 0 then 0 else 1)
