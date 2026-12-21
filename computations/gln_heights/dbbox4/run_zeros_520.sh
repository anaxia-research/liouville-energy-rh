#!/bin/bash
# Zeros of L(s, Sym^3 11a1) up to height 520 and the dump of the values A_l used by bar4.
# ap_11a1.bin: the coefficients a_p of 11a1 for p <= 10^7 (int32), as in the parent folder.
gcc -O2 -o lsymd lsymd.c -lflint -lm
DUMPA=A3_520_full.txt:200:770 ./lsymd 3 520 40 0.01 2.5 0.025 0.15 245 750 2120452 891 ap_11a1.bin zeros_520 20 2> zeros_520.err > zeros_520.json
