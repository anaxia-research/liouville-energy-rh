#!/bin/bash
# Zeros of L(s, Sym^2 11a1) up to height 1600 (Proposition "Zeros of L(s, Sym^2 E) up to height 1600").
# ap_11a1.bin: the a_p of 11a1 as 32-bit integers for the primes in increasing order (folder ../data of gln_heights).
# Also writes the values A_l = Lambda(c + i l h) for -400 <= l h <= 1900 (input of the barrier program bar3).
gcc -O2 -march=native -o lsymd lsymd.c -lflint -lm
DUMPA=A_1600_full.txt:-400:1900 ./lsymd 2 1600 40 0.01 2.5 0.025 0.15 240 800 344284 800 ap_11a1.bin zeros_1600 20 2> zeros_1600.err > zeros_1600.json
