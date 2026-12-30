# Lean 4 proof of the main theorem

Lean 4.37.1, Mathlib v4.37.1 (commit 58f6e1ab; fixed in `lake-manifest.json`).

    sh build.sh                 # downloads Mathlib, builds, prints the axioms

[`lean_check.pdf`](lean_check.pdf) puts the statements of the paper next to the Lean statements.

Main statements (`ThreeWell/Theorem11.lean`):

- `main_theorem`: Theorem 1.1, `qcHull (wells η₁ η₃) ⊂ pcHull (wells η₁ η₃)` for `η₁, η₃ > 0`, `η₁ ≠ η₃`.
- `corollary_four`: Corollary 1.3.
- `corollary_two` (`ThreeWell/Conjecture.lean`): Corollary 1.2, `K^qc ≠ K^pc` and `K^qc ≠ K*`, with `K*` as in Conjecture 3.1 of Muehlemann's thesis. `wells_subset_Kstar`: the wells lie in `K*` if `η₁ = 1`.

These three have one external hypothesis, `ZeroOneLaw` (Astala-Faraco 2002, Theorem 1.3). Homogeneous gradient Young measures are defined by Jensen's inequality for quasiconvex functions (Kinderlehrer-Pedregal).

Notes on the definitions:

- `ZeroOneLaw` uses the Frobenius norm, the original uses the operator norm. The squares differ by a factor of at most 2, and the statement is for all `κ ≥ 1`, so the two forms are equivalent.
- `qcHull` and `pcHull` agree with the usual hulls for compact sets; this is all that is used.

Files:

- `Hulls.lean`: the determinant is a null Lagrangian, `K^qc ⊆ K^pc`, scaling.
- `Final.lean`: Proposition 2.1 (`criterion`). `Remark.lean`, `Dual.lean`, `Scaled.lean`, `Lemma51.lean`, `Limit.lean`: Remark 2.2, Lemmas 3.2, 4.1, 4.2, 5.1, 5.2.
- `Cert/TM.lean` ... `Cert/Sound.lean`: Taylor models with integer coefficients, contraction lemma, the checker and its soundness.
- `Cert/E*.lean`: the same near `t = 1` in scaled variables. `Cert/Pair.lean`, `Axis.lean`, `Small.lean`: the interval that touches `t = 0`. `Cert/LGeo.lean`, `LSound.lean`: the interval that touches `t = ∞`.
- `Cert/Boxes*.lean`, `EP*.lean`, `EN*.lean`, `NearZero.lean`, `NearInf.lean`: the data. They were found by Python programs that are not included; Lean checks everything that is used.

No `sorry`; the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

Not in Lean: the zero-one law, the Kinderlehrer-Pedregal theorem, the inclusions between the lamination convex, rank-one convex and quasiconvex hulls, the Python programs of the paper. The formalisation follows the same idea as the paper, so it is a check of this proof and not an independent proof.

Memory: the files `Boxes*.lean` need up to about 6 GB each, so `build.sh` builds them one at a time. The last step builds the remaining files in parallel and can use about 10 GB in total; 16 GB of memory are recommended. A long chain of imports makes Lake 4.37.1 stop with a stack overflow; do not make the chain longer.
