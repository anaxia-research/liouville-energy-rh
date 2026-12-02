/-
Ramsey numbers of linked double stars (Subsection 38.2 of the paper).

`S c n m` is the linked double star: a path `a 0, …, a (c-1)` on `c` vertices, with `n`
leaves attached to `a 0` and `m` leaves attached to `a (c-1)`. A red/blue colouring of the
complete graph on `Fin N` is a graph `G` (the red edges); the blue edges form `Gᶜ`.
`Arrow H N` says that every such colouring contains a red or a blue copy of `H`, and
`ramsey H` is the least such `N`.

Proved here in full:

* Burr's lower bound for linked double stars, for both parities of the link: with `X` the
  class of the bipartition not containing `a 0`, of size `k = p + n` for `c = 2p` and
  `k = p + n + m` for `c = 2p + 1`, no colouring of `K_N` with `N ≤ 2k - 2` that is red inside
  two halves and blue across them contains a monochromatic copy (`not_arrow_even`,
  `not_arrow_odd`).
* Monotonicity: `S c n m ⊑ S c n m'` for `m ≤ m'`, so `r(S c n m) ≤ r(S c n m')`.
* `S c n m` is a tree, its degrees are at most `n + 1` when `m ≤ n` and `c ≥ 2`, and the
  bipartition classes have sizes `p + n`, `p + m` (`c = 2p`) and `p + n + m`, `p + 1`
  (`c = 2p + 1`).
* Even links with large stars (`even_of_KKKV`): the theorem of Karamchedu, Karamchedu, Klawe
  and Vindas-Meléndez for `m ≥ p - 2` gives the conjectured value
  `max (2n + 2p - 1) (n + 2m + 3p - 1)` for every `n ≥ 3p - 4`.
* Long links (`even_of_MPY`, `odd_of_MPY`): the theorem of Montgomery, Pavez-Signé and Yan
  gives both conjectured values whenever `n + 1 ≤ γ · |V|`.

The two cited theorems enter as hypotheses, `KKKVStatement` and `MPYStatement`, stated as in
the papers. Ramsey's theorem itself is not used.
-/
import Mathlib

namespace ReadableRH.DoubleStar

open SimpleGraph

/-! ### Ramsey numbers -/

/-- Every red/blue colouring of the complete graph on `Fin N` (red graph `G`, blue graph `Gᶜ`)
contains a red or a blue copy of `H`. -/
def Arrow {α : Type*} (H : SimpleGraph α) (N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), H ⊑ G ∨ H ⊑ Gᶜ

/-- The Ramsey number of `H`: the least `N` with `Arrow H N`. -/
noncomputable def ramsey {α : Type*} (H : SimpleGraph α) : ℕ := sInf {N | Arrow H N}

lemma Arrow.of_isContained {α β : Type*} {H : SimpleGraph α} {H' : SimpleGraph β}
    (hc : H ⊑ H') {N : ℕ} (h : Arrow H' N) : Arrow H N :=
  fun G => (h G).imp hc.trans hc.trans

lemma nonempty_of_ramsey_ne_zero {α : Type*} {H : SimpleGraph α} (h : ramsey H ≠ 0) :
    {N | Arrow H N}.Nonempty := by
  by_contra he
  rw [Set.not_nonempty_iff_eq_empty] at he
  unfold ramsey at h
  rw [he, Nat.sInf_empty] at h
  exact h rfl

/-- Ramsey numbers are monotone under containment. -/
lemma ramsey_le_of_isContained {α β : Type*} {H : SimpleGraph α} {H' : SimpleGraph β}
    (hc : H ⊑ H') (hne : {N | Arrow H' N}.Nonempty) : ramsey H ≤ ramsey H' :=
  Nat.sInf_le (Arrow.of_isContained hc (Nat.sInf_mem hne))

lemma le_ramsey_of_not_arrow {α : Type*} {H : SimpleGraph α} {r : ℕ}
    (hne : {N | Arrow H N}.Nonempty) (h : ∀ N, N + 1 ≤ r → ¬ Arrow H N) : r ≤ ramsey H := by
  have hmem : Arrow H (ramsey H) := Nat.sInf_mem hne
  by_contra hlt
  exact h _ (by omega) hmem

/-! ### Linked double stars -/

/-- Vertices of the linked double star: path vertices, leaves at `a 0`, leaves at `a (c-1)`. -/
abbrev V (c n m : ℕ) := Fin c ⊕ (Fin n ⊕ Fin m)

/-- One orientation of each edge of the linked double star. -/
def rel (c n m : ℕ) : V c n m → V c n m → Prop
  | .inl i, .inl j => i.val + 1 = j.val
  | .inl i, .inr (.inl _) => i.val = 0
  | .inl i, .inr (.inr _) => i.val + 1 = c
  | .inr _, _ => False

/-- The linked double star `S_c(n, m)`. -/
def S (c n m : ℕ) : SimpleGraph (V c n m) := SimpleGraph.fromRel (rel c n m)

instance decRel (c n m : ℕ) : DecidableRel (rel c n m)
  | .inl i, .inl j => inferInstanceAs (Decidable (i.val + 1 = j.val))
  | .inl i, .inr (.inl _) => inferInstanceAs (Decidable (i.val = 0))
  | .inl i, .inr (.inr _) => inferInstanceAs (Decidable (i.val + 1 = c))
  | .inr _, _ => inferInstanceAs (Decidable False)

lemma adj_iff {c n m : ℕ} {x y : V c n m} :
    (S c n m).Adj x y ↔ x ≠ y ∧ (rel c n m x y ∨ rel c n m y x) := by
  simp [S]

instance decAdj (c n m : ℕ) : DecidableRel (S c n m).Adj := fun _ _ =>
  decidable_of_iff' _ adj_iff

lemma adj_path {c n m : ℕ} (i j : Fin c) (h : i.val + 1 = j.val) :
    (S c n m).Adj (.inl i) (.inl j) := by
  rw [adj_iff]
  refine ⟨?_, Or.inl h⟩
  intro e
  cases e
  omega

lemma adj_left {c n m : ℕ} (i : Fin c) (hi : i.val = 0) (j : Fin n) :
    (S c n m).Adj (.inl i) (.inr (.inl j)) := by
  rw [adj_iff]
  exact ⟨Sum.inl_ne_inr, Or.inl hi⟩

lemma adj_right {c n m : ℕ} (i : Fin c) (hi : i.val + 1 = c) (j : Fin m) :
    (S c n m).Adj (.inl i) (.inr (.inr j)) := by
  rw [adj_iff]
  exact ⟨Sum.inl_ne_inr, Or.inl hi⟩

/-- The side of the bipartition: odd path vertices, the leaves at `a 0`, and the leaves at
`a (c-1)` when `c` is odd. -/
def side (c n m : ℕ) : V c n m → Prop
  | .inl i => Odd i.val
  | .inr (.inl _) => True
  | .inr (.inr _) => Odd c

lemma side_alternates {c n m : ℕ} {x y : V c n m} (h : (S c n m).Adj x y) :
    side c n m x ↔ ¬ side c n m y := by
  rw [adj_iff] at h
  obtain ⟨_, h⟩ := h
  rcases x with i | j | j <;> rcases y with i' | j' | j' <;>
    simp only [rel, or_false, false_or] at h <;> simp only [side]
  · rcases h with h | h
    · have := Nat.odd_add_one (n := i.val)
      rw [h] at this
      tauto
    · have := Nat.odd_add_one (n := i'.val)
      rw [h] at this
      tauto
  · rw [h]; decide
  · have := Nat.odd_add_one (n := i.val)
    rw [h] at this
    tauto
  · rw [h]; decide
  · have := Nat.odd_add_one (n := i'.val)
    rw [h] at this
    tauto

/-! ### Two colourings of a tree-shaped graph -/

/-- A property constant along the edges is constant. -/
lemma const_of_adj {c n m : ℕ} (hc : 0 < c) (P : V c n m → Prop)
    (hP : ∀ x y, (S c n m).Adj x y → (P x ↔ P y)) :
    ∀ x, P x ↔ P (.inl ⟨0, hc⟩) := by
  have hpath : ∀ k (hk : k < c), P (.inl ⟨k, hk⟩) ↔ P (.inl ⟨0, hc⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      exact (hP _ _ (adj_path ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl)).symm
  rintro (i | j | j)
  · exact hpath i.val i.isLt
  · exact (hP _ _ (adj_left ⟨0, hc⟩ rfl j)).symm
  · exact (hP _ _ (adj_right ⟨c - 1, by omega⟩ (by simp; omega) j)).symm.trans
      (hpath (c - 1) (by omega))

/-- A property that flips along every edge is determined by `side`. -/
lemma alt_of_adj {c n m : ℕ} (hc : 0 < c) (P : V c n m → Prop)
    (hP : ∀ x y, (S c n m).Adj x y → (P x ↔ ¬ P y)) :
    ∀ x, P x ↔ (P (.inl ⟨0, hc⟩) ↔ ¬ side c n m x) := by
  have h := const_of_adj hc (fun x => P x ↔ ¬ side c n m x) (fun x y hxy => by
    have h1 := hP x y hxy
    have h2 := side_alternates hxy
    tauto)
  intro x
  have hx := h x
  have h0 : ¬ side c n m (.inl ⟨0, hc⟩) := by simp [side]
  tauto

/-! ### Burr's lower bound -/

/-- The colouring of `K_N`: red inside the two halves `{x < k - 1}` and `{x ≥ k - 1}`. -/
def halves (N k : ℕ) : SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ (x.val < k - 1 ↔ y.val < k - 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- At most `k - 1` vertices on one side of `halves N k` when `N ≤ 2k - 2`. -/
lemma card_le_of_one_side {ι : Type*} [Fintype ι] {N k : ℕ} (hN : N + 2 ≤ 2 * k)
    (ψ : ι → Fin N) (hψ : Function.Injective ψ)
    (hside : ∀ i j, ((ψ i).val < k - 1 ↔ (ψ j).val < k - 1)) :
    Fintype.card ι ≤ k - 1 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · simp
  by_cases h0 : (ψ i0).val < k - 1
  · let g : ι → Fin (k - 1) := fun i => ⟨(ψ i).val, (hside i i0).mpr h0⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply hψ
      apply Fin.ext
      have := congrArg Fin.val hab
      simpa [g] using this
    simpa using Fintype.card_le_of_injective g hg
  · have hge : ∀ i, k - 1 ≤ (ψ i).val := fun i => by
      have : ¬ (ψ i).val < k - 1 := fun h => h0 ((hside i i0).mp h)
      omega
    let g : ι → Fin (k - 1) := fun i =>
      ⟨(ψ i).val - (k - 1), by have := (ψ i).isLt; have := hge i; omega⟩
    have hg : Function.Injective g := by
      intro a b hab
      apply hψ
      apply Fin.ext
      have h := congrArg Fin.val hab
      simp only [g] at h
      have := hge a
      have := hge b
      omega
    simpa using Fintype.card_le_of_injective g hg

/-- The embedding of the class `side` (of size `p + n`) for the even link `c = 2p`. -/
def evenSide (p n m : ℕ) : Fin p ⊕ Fin n → V (2 * p) n m
  | .inl i => .inl ⟨2 * i.val + 1, by omega⟩
  | .inr j => .inr (.inl j)

lemma evenSide_injective (p n m : ℕ) : Function.Injective (evenSide p n m) := by
  rintro (i | j) (i' | j') h <;> simp [evenSide, Fin.ext_iff] at h ⊢
  · omega
  · exact h

lemma side_evenSide (p n m : ℕ) (z : Fin p ⊕ Fin n) : side (2 * p) n m (evenSide p n m z) := by
  rcases z with i | j
  · simp [evenSide, side]
  · simp [evenSide, side]

/-- The embedding of the class `side` (of size `p + n + m`) for the odd link `c = 2p + 1`. -/
def oddSide (p n m : ℕ) : Fin p ⊕ (Fin n ⊕ Fin m) → V (2 * p + 1) n m
  | .inl i => .inl ⟨2 * i.val + 1, by omega⟩
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr j) => .inr (.inr j)

lemma oddSide_injective (p n m : ℕ) : Function.Injective (oddSide p n m) := by
  rintro (i | j | j) (i' | j' | j') h <;> simp [oddSide, Fin.ext_iff] at h ⊢
  · omega
  · exact h
  · exact h

lemma side_oddSide (p n m : ℕ) (z : Fin p ⊕ (Fin n ⊕ Fin m)) :
    side (2 * p + 1) n m (oddSide p n m z) := by
  rcases z with i | j | j
  · simp [oddSide, side]
  · simp [oddSide, side]
  · simp [oddSide, side]

/-- No red copy in `halves N k` when the graph has at least `k` vertices. -/
lemma no_red_copy {c n m N k : ℕ} (hc : 0 < c) (hN : N + 2 ≤ 2 * k)
    (hk : k ≤ c + n + m) (φ : Copy (S c n m) (halves N k)) : False := by
  have hP : ∀ x y, (S c n m).Adj x y → ((φ x).val < k - 1 ↔ (φ y).val < k - 1) :=
    fun x y h => (φ.toHom.map_adj h).2
  have hc' := const_of_adj hc (fun x => (φ x).val < k - 1) hP
  have := card_le_of_one_side hN (fun x => φ x) φ.injective
    (fun i j => (hc' i).trans (hc' j).symm)
  simp at this
  omega

/-- No blue copy: the class `side` would sit inside one half. -/
lemma no_blue_copy {c n m N k : ℕ} (hc : 0 < c) (hN : N + 2 ≤ 2 * k)
    {ι : Type*} [Fintype ι] (e : ι → V c n m) (he : Function.Injective e)
    (hse : ∀ z, side c n m (e z)) (hk : k ≤ Fintype.card ι)
    (φ : Copy (S c n m) (halves N k)ᶜ) : False := by
  have hP : ∀ x y, (S c n m).Adj x y → ((φ x).val < k - 1 ↔ ¬ (φ y).val < k - 1) := by
    intro x y h
    have h' := φ.toHom.map_adj h
    rw [compl_adj] at h'
    obtain ⟨hne, hnot⟩ := h'
    have : ¬ ((φ x).val < k - 1 ↔ (φ y).val < k - 1) := fun hh => hnot ⟨hne, hh⟩
    tauto
  have ha := alt_of_adj hc (fun x => (φ x).val < k - 1) hP
  have hside : ∀ z w, ((φ (e z)).val < k - 1 ↔ (φ (e w)).val < k - 1) := by
    intro z w
    have h1 := ha (e z)
    have h2 := ha (e w)
    have s1 := hse z
    have s2 := hse w
    tauto
  have := card_le_of_one_side hN (fun z => φ (e z)) (φ.injective.comp he) hside
  omega

/-- Burr's lower bound, even links: no colouring property at `N ≤ 2(p + n) - 2`. -/
theorem not_arrow_even {p n m N : ℕ} (hp : 1 ≤ p) (hN : N + 2 ≤ 2 * (p + n)) :
    ¬ Arrow (S (2 * p) n m) N := by
  intro h
  rcases h (halves N (p + n)) with h1 | h1
  · obtain ⟨φ⟩ := (h1 : Nonempty (Copy _ _))
    exact no_red_copy (by omega) hN (by omega) φ
  · obtain ⟨φ⟩ := (h1 : Nonempty (Copy _ _))
    exact no_blue_copy (by omega) hN (evenSide p n m) (evenSide_injective p n m)
      (side_evenSide p n m) (by simp) φ

/-- Burr's lower bound, odd links: no colouring property at `N ≤ 2(p + n + m) - 2`. -/
theorem not_arrow_odd {p n m N : ℕ} (hN : N + 2 ≤ 2 * (p + n + m)) :
    ¬ Arrow (S (2 * p + 1) n m) N := by
  intro h
  rcases h (halves N (p + n + m)) with h1 | h1
  · obtain ⟨φ⟩ := (h1 : Nonempty (Copy _ _))
    exact no_red_copy (by omega) hN (by omega) φ
  · obtain ⟨φ⟩ := (h1 : Nonempty (Copy _ _))
    exact no_blue_copy (by omega) hN (oddSide p n m) (oddSide_injective p n m)
      (side_oddSide p n m) (by simp; omega) φ

theorem le_ramsey_even {p n m : ℕ} (hp : 1 ≤ p) (hne : {N | Arrow (S (2 * p) n m) N}.Nonempty) :
    2 * n + 2 * p - 1 ≤ ramsey (S (2 * p) n m) :=
  le_ramsey_of_not_arrow hne fun _ hN => not_arrow_even hp (by omega)

theorem le_ramsey_odd {p n m : ℕ} (hne : {N | Arrow (S (2 * p + 1) n m) N}.Nonempty) :
    2 * n + 2 * m + 2 * p - 1 ≤ ramsey (S (2 * p + 1) n m) :=
  le_ramsey_of_not_arrow hne fun _ hN => not_arrow_odd (by omega)

/-! ### Monotonicity in the second star -/

/-- Inclusion of `S c n m` into `S c n m'`, `m ≤ m'`. -/
def widen (c n : ℕ) {m m' : ℕ} (h : m ≤ m') : V c n m → V c n m'
  | .inl i => .inl i
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr j) => .inr (.inr (Fin.castLE h j))

lemma isContained_widen (c n : ℕ) {m m' : ℕ} (h : m ≤ m') : S c n m ⊑ S c n m' := by
  refine ⟨⟨⟨widen c n h, ?_⟩, ?_⟩⟩
  · intro x y hxy
    rw [adj_iff] at hxy ⊢
    obtain ⟨_, hr⟩ := hxy
    rcases x with i | j | j <;> rcases y with i' | j' | j' <;>
      simp_all [rel, widen, Fin.ext_iff]
  · intro x y hxy
    rcases x with i | j | j <;> rcases y with i' | j' | j' <;>
      simp_all [widen, Fin.ext_iff]

/-! ### The cited theorem of Karamchedu, Karamchedu, Klawe and Vindas-Meléndez -/

/-- For `n ≥ m ≥ p - 2`, `m ≥ 2`, `p ≥ 2`:
`r(S_{2p}(n, m)) = max (2n + 2p - 1) (n + 2m + 3p - 1)` (arXiv:2611.19632, Conclusion). -/
def KKKVStatement : Prop :=
  ∀ p n m : ℕ, 2 ≤ p → 2 ≤ m → m ≤ n → p - 2 ≤ m →
    ramsey (S (2 * p) n m) = max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1)

/-- Even links with large stars: the conjectured value for every `n ≥ 3p - 4`. -/
theorem even_of_KKKV (hK : KKKVStatement) {p n m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (hmn : m ≤ n) (hn : 3 * p - 4 ≤ n) :
    ramsey (S (2 * p) n m) = max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1) := by
  by_cases hpm : p - 2 ≤ m
  · exact hK p n m hp hm hmn hpm
  · have h' := hK p n (p - 2) hp (by omega) (by omega) le_rfl
    have hval : ramsey (S (2 * p) n (p - 2)) = 2 * n + 2 * p - 1 := by
      rw [h']; omega
    have hne' := nonempty_of_ramsey_ne_zero (H := S (2 * p) n (p - 2)) (by omega)
    have hc := isContained_widen (2 * p) n (show m ≤ p - 2 by omega)
    have hup := ramsey_le_of_isContained hc hne'
    have hne : {N | Arrow (S (2 * p) n m) N}.Nonempty := by
      obtain ⟨N, hN⟩ := hne'
      exact ⟨N, Arrow.of_isContained hc hN⟩
    have hlow := le_ramsey_even (m := m) (by omega) hne
    have : max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1) = 2 * n + 2 * p - 1 := by
      omega
    omega

/-! ### The tree, its degrees and its bipartition -/

lemma connected_S {c n m : ℕ} (hc : 0 < c) : (S c n m).Connected := by
  have : Nonempty (V c n m) := ⟨.inl ⟨0, hc⟩⟩
  have hpath : ∀ k (hk : k < c), (S c n m).Reachable (.inl ⟨0, hc⟩) (.inl ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (adj_path ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl).reachable
  have hall : ∀ x, (S c n m).Reachable (.inl ⟨0, hc⟩) x := by
    rintro (i | j | j)
    · exact hpath i.val i.isLt
    · exact (adj_left ⟨0, hc⟩ rfl j).reachable
    · exact (hpath (c - 1) (by omega)).trans
        (adj_right ⟨c - 1, by omega⟩ (by simp; omega) j).reachable
  exact ⟨fun x y => (hall x).symm.trans (hall y)⟩

/-- Depth of a vertex: its distance from `a 0`. -/
def depth (c n m : ℕ) : V c n m → ℕ
  | .inl i => i.val
  | .inr (.inl _) => 1
  | .inr (.inr _) => c

/-- The neighbour of `x ≠ a 0` towards `a 0`. -/
def parent (c n m : ℕ) (hc : 0 < c) : V c n m → V c n m
  | .inl i => .inl ⟨i.val - 1, by omega⟩
  | .inr (.inl _) => .inl ⟨0, hc⟩
  | .inr (.inr _) => .inl ⟨c - 1, by omega⟩

lemma adj_parent {c n m : ℕ} (hc : 0 < c) (x : V c n m) (hx : x ≠ .inl ⟨0, hc⟩) :
    (S c n m).Adj x (parent c n m hc x) := by
  rcases x with i | j | j
  · have : i.val ≠ 0 := fun h => hx (by rw [show i = ⟨0, hc⟩ from Fin.ext h])
    exact (adj_path ⟨i.val - 1, by omega⟩ i (by simp; omega)).symm
  · exact (adj_left ⟨0, hc⟩ rfl j).symm
  · exact (adj_right ⟨c - 1, by omega⟩ (by simp; omega) j).symm

lemma depth_parent {c n m : ℕ} (hc : 0 < c) (x : V c n m) (hx : x ≠ .inl ⟨0, hc⟩) :
    depth c n m (parent c n m hc x) < depth c n m x := by
  rcases x with i | j | j
  · have : i.val ≠ 0 := fun h => hx (by rw [show i = ⟨0, hc⟩ from Fin.ext h])
    simp [parent, depth]; omega
  · simp [parent, depth]
  · simp [parent, depth]; omega

/-- Every edge joins a vertex to its parent. -/
lemma adj_eq_parent {c n m : ℕ} (hc : 0 < c) {x y : V c n m} (h : (S c n m).Adj x y) :
    (x ≠ .inl ⟨0, hc⟩ ∧ y = parent c n m hc x) ∨ (y ≠ .inl ⟨0, hc⟩ ∧ x = parent c n m hc y) := by
  rw [adj_iff] at h
  obtain ⟨hne, hr⟩ := h
  rcases x with i | j | j <;> rcases y with i' | j' | j' <;>
    simp only [rel, or_false, false_or] at hr
  · rcases hr with hr | hr
    · right
      refine ⟨by simp [Fin.ext_iff]; omega, ?_⟩
      simp [parent, Fin.ext_iff]; omega
    · left
      refine ⟨by simp [Fin.ext_iff]; omega, ?_⟩
      simp [parent, Fin.ext_iff]; omega
  · right
    refine ⟨by simp, ?_⟩
    simp [parent, Fin.ext_iff]; omega
  · right
    refine ⟨by simp, ?_⟩
    simp [parent, Fin.ext_iff]; omega
  · left
    refine ⟨by simp, ?_⟩
    simp [parent, Fin.ext_iff]; omega
  · left
    refine ⟨by simp, ?_⟩
    simp [parent, Fin.ext_iff]; omega

lemma card_edgeSet_S {c n m : ℕ} (hc : 0 < c) :
    Nat.card (S c n m).edgeSet + 1 = Nat.card (V c n m) := by
  classical
  let a0 : V c n m := .inl ⟨0, hc⟩
  let f : {x : V c n m // x ≠ a0} → (S c n m).edgeSet :=
    fun x => ⟨s(x.1, parent c n m hc x.1), adj_parent hc x.1 x.2⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      have hxy' : s(x, parent c n m hc x) = s(y, parent c n m hc y) := congrArg Subtype.val hxy
      rcases Sym2.eq_iff.mp hxy' with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have d1 := depth_parent hc x hx
        have d2 := depth_parent hc y hy
        rw [h2] at d1
        rw [← h1] at d2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h x y =>
        rw [mem_edgeSet] at he
        rcases adj_eq_parent hc he with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
        · exact ⟨⟨x, hx⟩, rfl⟩
        · exact ⟨⟨y, hy⟩, by simp [f, Sym2.eq_swap]⟩
  have h1 := Nat.card_eq_of_bijective f hf
  rw [← h1, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card (V c n m) := Fintype.card_pos_iff.mpr ⟨a0⟩
  omega

theorem isTree_S {c n m : ℕ} (hc : 0 < c) : (S c n m).IsTree :=
  (isTree_iff_connected_and_card).mpr ⟨connected_S hc, card_edgeSet_S hc⟩

/-- Degrees are at most `n + 1` when `m ≤ n`, `1 ≤ n` and `c ≥ 2`. -/
theorem degree_le {c n m : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n) (hmn : m ≤ n) (x : V c n m) :
    (S c n m).degree x ≤ n + 1 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  rcases x with i | j | j
  · by_cases h0 : i.val = 0
    · have hsub : (S c n m).neighborFinset (.inl i) ⊆
          insert (.inl ⟨1, by omega⟩) (Finset.univ.image fun j : Fin n => .inr (.inl j)) := by
        intro y hy
        rw [mem_neighborFinset, adj_iff] at hy
        obtain ⟨_, hr⟩ := hy
        rcases y with i' | j' | j' <;> simp only [rel, or_false] at hr <;>
          simp [Fin.ext_iff] <;> omega
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ (Finset.univ.image fun j : Fin n => (.inr (.inl j) : V c n m)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ n + 1 := by
            have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
              (f := fun j : Fin n => (.inr (.inl j) : V c n m))
            simp at this; omega
    · by_cases hl : i.val + 1 = c
      · have hsub : (S c n m).neighborFinset (.inl i) ⊆
            insert (.inl ⟨i.val - 1, by omega⟩)
              (Finset.univ.image fun j : Fin m => .inr (.inr j)) := by
          intro y hy
          rw [mem_neighborFinset, adj_iff] at hy
          obtain ⟨_, hr⟩ := hy
          rcases y with i' | j' | j' <;> simp only [rel, or_false] at hr <;>
            simp [Fin.ext_iff] <;> omega
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ (Finset.univ.image fun j : Fin m => (.inr (.inr j) : V c n m)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ n + 1 := by
              have := Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
                (f := fun j : Fin m => (.inr (.inr j) : V c n m))
              simp at this; omega
      · have hsub : (S c n m).neighborFinset (.inl i) ⊆
            {.inl ⟨i.val - 1, by omega⟩, .inl ⟨i.val + 1, by omega⟩} := by
          intro y hy
          rw [mem_neighborFinset, adj_iff] at hy
          obtain ⟨_, hr⟩ := hy
          rcases y with i' | j' | j' <;> simp only [rel, or_false] at hr <;>
            simp [Fin.ext_iff] <;> omega
        calc _ ≤ _ := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
          _ ≤ n + 1 := by omega
  · have hsub : (S c n m).neighborFinset (.inr (.inl j)) ⊆ {.inl ⟨0, by omega⟩} := by
      intro y hy
      rw [mem_neighborFinset, adj_iff] at hy
      obtain ⟨_, hr⟩ := hy
      rcases y with i' | j' | j' <;> simp only [rel, or_false, false_or] at hr
      simp [Fin.ext_iff]
      omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ n + 1 := by simp
  · have hsub : (S c n m).neighborFinset (.inr (.inr j)) ⊆ {.inl ⟨c - 1, by omega⟩} := by
      intro y hy
      rw [mem_neighborFinset, adj_iff] at hy
      obtain ⟨_, hr⟩ := hy
      rcases y with i' | j' | j' <;> simp only [rel, or_false, false_or] at hr
      simp [Fin.ext_iff]
      omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ n + 1 := by simp

/-- Membership in the image of `evenSide` is `side`. -/
lemma mem_evenSide_iff (p n m : ℕ) (x : V (2 * p) n m) :
    x ∈ Finset.univ.image (evenSide p n m) ↔ side (2 * p) n m x := by
  constructor
  · intro hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact side_evenSide p n m z
  · intro hx
    rcases x with i | j | j
    · obtain ⟨k, hk⟩ := hx
      exact Finset.mem_image.mpr ⟨.inl ⟨k, by omega⟩, Finset.mem_univ _, by
        simp [evenSide, Fin.ext_iff]; omega⟩
    · exact Finset.mem_image.mpr ⟨.inr j, Finset.mem_univ _, rfl⟩
    · exfalso
      simp [side] at hx
      exact Nat.not_odd_iff_even.mpr (even_two_mul p) hx

lemma mem_oddSide_iff (p n m : ℕ) (x : V (2 * p + 1) n m) :
    x ∈ Finset.univ.image (oddSide p n m) ↔ side (2 * p + 1) n m x := by
  constructor
  · intro hx
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
    exact side_oddSide p n m z
  · intro hx
    rcases x with i | j | j
    · obtain ⟨k, hk⟩ := hx
      exact Finset.mem_image.mpr ⟨.inl ⟨k, by omega⟩, Finset.mem_univ _, by
        simp [oddSide, Fin.ext_iff]; omega⟩
    · exact Finset.mem_image.mpr ⟨.inr (.inl j), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨.inr (.inr j), Finset.mem_univ _, rfl⟩

/-! ### The cited theorem of Montgomery, Pavez-Signé and Yan -/

/-- There is `γ > 0` such that every tree `T` with `Δ(T) ≤ γ |T|` and bipartition classes of
sizes `t₁ ≥ t₂` has `r(T) = max (2t₁) (t₁ + 2t₂) - 1` (arXiv:2509.07934, Theorem 1.1). A tree
is connected, so its bipartition is unique up to swapping the classes; the class `X` below is
any class of a proper `2`-colouring. -/
def MPYStatement : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (T : SimpleGraph α)
    [DecidableRel T.Adj], T.IsTree → (∀ x, (T.degree x : ℝ) ≤ γ * Fintype.card α) →
    ∀ X : Finset α, (∀ x y, T.Adj x y → (x ∈ X ↔ y ∉ X)) → Xᶜ.card ≤ X.card →
      ramsey T = max (2 * X.card) (X.card + 2 * Xᶜ.card) - 1

/-- Long even links: the conjectured value whenever `n + 1 ≤ γ (2p + n + m)`. -/
theorem even_of_MPY (hM : MPYStatement) : ∃ γ : ℝ, 0 < γ ∧ ∀ p n m : ℕ, 1 ≤ p → 1 ≤ n →
    m ≤ n → ((n : ℝ) + 1 ≤ γ * (2 * p + n + m)) →
    ramsey (S (2 * p) n m) = max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1) := by
  classical
  obtain ⟨γ, hγ, hT⟩ := hM
  refine ⟨γ, hγ, fun p n m hp hn hmn hdeg => ?_⟩
  set X := Finset.univ.image (evenSide p n m) with hX
  have hXc : X.card = p + n := by
    rw [Finset.card_image_of_injective _ (evenSide_injective p n m)]
    simp
  have hXc' : Xᶜ.card = p + m := by
    rw [Finset.card_compl, hXc]
    simp; omega
  have hcardV : (Fintype.card (V (2 * p) n m) : ℝ) = 2 * p + n + m := by
    simp; ring
  have := hT (V (2 * p) n m) (S (2 * p) n m) (isTree_S (by omega))
    (fun x => by
      rw [hcardV]
      have := degree_le (show 2 ≤ 2 * p by omega) hn hmn x
      calc ((S (2 * p) n m).degree x : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
        _ ≤ _ := hdeg)
    X (fun x y hxy => by
      rw [mem_evenSide_iff, mem_evenSide_iff]
      exact side_alternates hxy)
    (by omega)
  rw [this, hXc, hXc']
  omega

/-- Long odd links: the conjectured value whenever `n + 1 ≤ γ (2p + 1 + n + m)`. -/
theorem odd_of_MPY (hM : MPYStatement) : ∃ γ : ℝ, 0 < γ ∧ ∀ p n m : ℕ, 1 ≤ p → 1 ≤ n →
    m ≤ n → ((n : ℝ) + 1 ≤ γ * (2 * p + 1 + n + m)) →
    ramsey (S (2 * p + 1) n m) = max (2 * n + 2 * m + 2 * p - 1) (n + m + 3 * p + 1) := by
  classical
  obtain ⟨γ, hγ, hT⟩ := hM
  refine ⟨γ, hγ, fun p n m hp hn hmn hdeg => ?_⟩
  set X := Finset.univ.image (oddSide p n m) with hX
  have hXc : X.card = p + n + m := by
    rw [Finset.card_image_of_injective _ (oddSide_injective p n m)]
    simp; omega
  have hXc' : Xᶜ.card = p + 1 := by
    rw [Finset.card_compl, hXc]
    simp; omega
  have hcardV : (Fintype.card (V (2 * p + 1) n m) : ℝ) = 2 * p + 1 + n + m := by
    simp; ring
  have := hT (V (2 * p + 1) n m) (S (2 * p + 1) n m) (isTree_S (by omega))
    (fun x => by
      rw [hcardV]
      have := degree_le (show 2 ≤ 2 * p + 1 by omega) hn hmn x
      calc ((S (2 * p + 1) n m).degree x : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast this
        _ ≤ _ := hdeg)
    X (fun x y hxy => by
      rw [mem_oddSide_iff, mem_oddSide_iff]
      exact side_alternates hxy)
    (by omega)
  rw [this, hXc, hXc']
  omega

/-- Conjecture 1 of Karamchedu, Karamchedu, Klawe and Vindas-Meléndez holds for every even
linked double star with `m ≥ p - 2`, with `n ≥ 3p - 4`, or with `n + 1 ≤ γ (2p + n + m)`. -/
theorem even_cases (hK : KKKVStatement) (hM : MPYStatement) : ∃ γ : ℝ, 0 < γ ∧
    ∀ p n m : ℕ, 2 ≤ p → 2 ≤ m → m ≤ n →
      (p - 2 ≤ m ∨ 3 * p - 4 ≤ n ∨ (n : ℝ) + 1 ≤ γ * (2 * p + n + m)) →
      ramsey (S (2 * p) n m) = max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1) := by
  obtain ⟨γ, hγ, h⟩ := even_of_MPY hM
  refine ⟨γ, hγ, fun p n m hp hm hmn hcase => ?_⟩
  rcases hcase with h1 | h2 | h3
  · exact hK p n m hp hm hmn h1
  · exact even_of_KKKV hK hp hm hmn h2
  · exact h p n m (by omega) (by omega) hmn h3

end ReadableRH.DoubleStar
