The bounded sign theorem of Appendix N (Theorem N6): 11a1, 50 <= x <= 5e8, every prime p <= 1e9.

aptab.c     traces a_p for the primes in [lo,hi] by point counting (PARI/GP 2.15.4, Fl_elltrace); binary int32.
            gcc -O2 -o aptab aptab.c -lpari -lm ;  ./aptab lo hi out.bin   (twenty ranges of width 5e7 were run and
            concatenated; about 40 minutes of processor time in all).  aptab_output.txt: the prime counts and the
            check of the Hasse bound for each range (50,847,534 primes, no violation).
naive.c     a_p for single primes by a table of squares, independent of PARI and of the eta product.
            naive_sample_output.txt: thirteen primes between 4e7 and 1e9; every value equals that of aptab.
utest.cpp   the integer test.  g++ -std=c++17 -O2 -fopenmp -ftrapv utest.cpp -o utest
            ./utest 1000000000 ap_1e9.bin ../../split_window/ap11a1_1e7.txt   (73 seconds on two cores, 1.3 GB)
            utest_1e9_output.txt: its output.  The columns from "mean U" on are long double diagnostics and are not
            used in the proof.  With N = 10000000 it reproduces the numbers of verify_11a1.cpp.
The table of traces (203 MB) is not included; aptab.c regenerates it.
