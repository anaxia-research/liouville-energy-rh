# Cancellation between prime traces of an elliptic curve

This research addendum for Deep Bhattacharjee and Ushashi Bhattacharya uses the normalization and prime window of Theorem W7 in *Window energies and the Grand Riemann hypothesis*. The paper here can be read independently. It does not prove the Riemann hypothesis for an elliptic curve.

## Where to start

- Theorem 1 gives the sign criterion for a fixed curve.
- Proposition 2 treats most members of a growing family of twists. It gives no guarantee for the fixed twist with d = 1.
- Theorems 3 and 4 bound the cost of estimating finite Galois characters separately.
- Proposition 5 gives inequalities on a continuous finite interval for 11a1. The code checks this proposition only.
- Theorem 6 gives bounded subintervals inside every sufficiently large window for 11a1. The last paragraph of Section 11 explains the obstacle to extending the result to the full window. Sections 10 and 11 use no numerical data.

The analytic arguments are drafts for independent review. The code is a reproducible computation and has not been verified in a proof assistant.

## Running the finite check

Start in the unzipped directory. Use a C++17 compiler with signed 128-bit integer support, such as GCC on 64-bit Linux. The recorded runs used GCC 14.2.0. Keep assertions enabled. The program uses a transform of length 2^25 and needs a few hundred MB of free memory. No network connection or third-party library is needed.

The first build works without any table. It reconstructs all coefficients from the level 11 modular form.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -ftrapv verify_11a1.cpp -o verify
./verify > local-alone.txt
diff -u runs/without-table.txt local-alone.txt
```

The optional table comparison checks every prime and trace against the file supplied in the version 10 supplementary archive. The table has two integer columns containing the prime and its trace. The program checks the entire file including the end of the table.

```sh
./verify data/ap11a1_1e7.txt > local-1.txt
diff -u runs/modulus-167772161.txt local-1.txt
```

A second build runs the same algorithm with a different transform modulus and undefined-behavior checks. The two runs share code and the underlying mathematical argument.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all -DSECOND_MODULUS verify_11a1.cpp -o second
./second data/ap11a1_1e7.txt > local-2.txt
diff -u runs/modulus-469762049.txt local-2.txt
cmp local-1.txt local-2.txt
```

Success requires a zero exit status, the PASS line from each run and no differences. The checker uses the variable s = 2x for the breakpoints. The upper bound 8077/10000 precedes the error allowance from Section 8. The smallest recorded diagonal lower bound 12969/10000 applies to a block. The exact minimum and its position need not be computed.

## Rebuilding the paper

Use a standard TeX Live installation containing pdfLaTeX, Latin Modern, AMS packages, mathtools, geometry, booktabs, xcolor, fancyhdr, hyperref and xurl.

```sh
pdflatex -no-shell-escape -halt-on-error Prime-Trace-Cancellation.tex
pdflatex -no-shell-escape -halt-on-error Prime-Trace-Cancellation.tex
```

## Checking the archive

Before rebuilding, the command below checks the original contents of this package on Linux. Rebuilding a PDF can change its embedded timestamps.

```sh
sha256sum -c SHA256SUMS
```

## Note added in the version 10 package

This folder belongs to Appendix N of the paper. The coefficient table `data/ap11a1_1e7.txt` is not repeated
here; it is `split_window/ap11a1_1e7.txt` of Supplementary File S17. The first build (without a table) was
rerun on 19 December 2026 with GCC 13.3 and reproduced `runs/without-table.txt` exactly. An independent
floating-point evaluation of U_E at the 1,196,117 breakpoints in [50, 5e6] gave the maximum 0.80765.
