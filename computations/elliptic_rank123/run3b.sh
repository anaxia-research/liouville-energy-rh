#!/bin/bash
cd /home/claude/certE; export OMP_NUM_THREADS=2
run() { # name N w r X
  export SEAM_N=$2 SEAM_W=$3 SEAM_R=$4 SEAM_AN=an_$1.txt
  local t0=$(date +%s)
  ./seamE samples $5 > samples_$1_$5.log 2>&1
  local t1=$(date +%s)
  ./seamE zeros $5 40 192 > zeros_$1_$5.log 2>&1
  local t2=$(date +%s)
  echo "$1 X=$5: samples $((t1-t0)) s, zeros $((t2-t1)) s" >> run3b.times
}
run 5077a1 5077 -1 3 10001
run 389a1 389 1 2 20001
run 37a1 37 -1 1 40001
echo done > run3b.done
