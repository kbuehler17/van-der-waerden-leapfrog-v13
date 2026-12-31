# Van der Waerden Leapfrog v13

131 New and Improved Lower Bounds for w(2; 3, k), k ≤ 200

[Paper (PDF)](Van-der-Waerden-Leapfrog-r20-v13.pdf)

The paper proves new and improved lower bounds for the van der Waerden numbers w(3, k) = w(2; 3, k) at 131 values of k ≤ 200, each from an explicit coloring, with all 131 bounds proved in Lean 4.

This work builds on the efforts of Helton091; Roland; Ahmed, Kullmann and Snevily; Chvátal; Beeler and O'Neil; Landman, Robertson and Culver; Kouril; and at least six other authors.

## Contents

- [`leapfrog-v13`](leapfrog-v13): the 131 colorings and one Lean 4 project proving all 131 bounds. Build instructions are in its README.
- [`w3k-witnesses-v13`](w3k-witnesses-v13): the witness colorings for every k from 3 to 200 (Appendix E of the paper), with their origins and two checkers. Colorings from other authors remain theirs and are credited in `witnesses.csv`.

Version 12: [van-der-waerden-leapfrog-v12](https://github.com/kbuehler17/van-der-waerden-leapfrog-v12).

Lean code: Apache 2.0. Paper: CC BY 4.0.

Kevin Buehler, supported by AI.
