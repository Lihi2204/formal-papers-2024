# Legendre Theorems for Certain Overpartitions and Overpartition Pairs (`arXiv:2412.11508v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of George E. Andrews and Mohamed El Bachraoui, *"Legendre theorems for certain overpartitions and overpartition pairs"* (`arXiv:2412.11508v1`), verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

## Formalization Notes

During the formalization of George E. Andrews and Mohamed El Bachraoui, *"Legendre theorems for certain overpartitions and overpartition pairs"* (`main.tex`, `arXiv:2412.11508v1`), five statement and display discrepancies were identified relative to the paper's intended results and derivations. Each discrepancy is documented below together with its compiling Lean counterexample witness and repaired formalization (all verified under standard Lean axioms).

### 1. Omitted Strict Lower Bound on Overlined Parts of `\lambda_2` in Definition 2

- **Source location**: Section 2, Definition 2 (`main.tex`, lines 293–305).
- **Note**: The prose defining `A(n)` states `s(\pi) = s(\lambda_1)` (which only implies that all parts of `\lambda_2` satisfy `\ge s(\pi)`), without stating that the overlined parts of `\lambda_2` must be strictly greater than `s(\pi)`. Immediately afterward (lines 304–305), the generating-function derivation assigns `(q^{n+1}; q)_\infty` to the overlined parts of `\lambda_2`, which is required by Equations (2.3) and (2.4) in Section 2 as well as Theorems 2 and 3 in Section 1.
- **Counterexample witness**: `Papers.arxiv_2412_11508.erratum1_witness` (`TupleEvaluations.lean`) proves that under the literal prose definition (`AProse`, `AProseSet`), the pair `((\bar{1}), (\bar{1}))` is admissible at `n = 2`, giving `AProse' 2 = -1` and `AProse'' 2 = 1`, whereas the generating series (2.3)–(2.4) and Theorems 2–3 have `A' 2 = 0` and `A'' 2 = 0`.
- **Formalization**: `ASet` (`Combinatorial.lean`) includes `∀ a ∈ p₂.2, s < a` (`overlined(\lambda_2) > s(\pi)`), under which `powerSeries_A'`, `powerSeries_A''`, `tsum_A'`, `tsum_A''`, `thm_A'_tsum`, and `thm_A''_tsum` hold unconditionally.

### 2. Typographical Slips in Section 2 Worked Examples (`A(3)`, `B(3)`, `C(3)`, `D(4)`)

- **Source location**: Section 2 (`main.tex`, lines 328–334, 375, 405, 410, 442).
- **Discrepancies**:
  1. In the `A(3)` example (lines 328–334), `((\bar{3}), \emptyset)` has `1` part (odd, contributing to `A_1(3) = 1`) and the remaining `3` pairs each have `2` parts (even, contributing to `A_0(3) = 3`), giving `A'(3) = A_1(3) - A_0(3) = 1 - 3 = -2`; the prose swaps the labels `A_0(3)` and `A_1(3)` while writing `1 - 3 = -2`.
  2. In the `B(3)` example (line 375), `B_0(3) = 2` is printed a second time where `B_1(3) = 2` is intended (`B_0(3) = 3`, `B_1(3) = 2`, `B'(3) = 1`).
  3. In the `C(3)` example (lines 405, 410), `((\bar{2}), (\bar{1}))` (which violates `s(\pi) = s(\lambda_1)` since `s(\lambda_1) = 2 \ne 1 = s(\pi)`) is printed in place of `((\bar{1}), (\bar{2}))`.
  4. In the `D(4)` example (line 442), `D(4) = 5` is stated while enumerating the `4` admissible pairs (`D(4) = 4`, `D_0(4) = 1`, `D_1(4) = 3`, `D'(4) = -2`).
- **Counterexample witnesses**: `Papers.arxiv_2412_11508.A_three_examples` (`A₀ 3 = 3 ∧ A₁ 3 = 1`), `B_three_examples` (`B₀ 3 = 3 ∧ B₁ 3 = 2`), `C_three_examples` (`C 3 = 5 ∧ C₀ 3 = 3 ∧ C₁ 3 = 2`), and `D_four_examples` (`D 4 = 4`) in `TupleEvaluations.lean`, together with `C_three_pair_erratum_witness` (`bad ∉ CSet 3 ∧ good ∈ CSet 3`) in `Corollaries.lean`.

### 3. Upper Parameter Typographical Slip in Equation (5.2)

- **Source location**: Section 5, Equation (5.2) (`main.tex`, line 589).
- **Note**: Hall's ${}_3\phi_2$ transformation (Gasper and Rahman, *Basic Hypergeometric Series*, `(III.9)`) is quoted with upper parameter `b / c` instead of `d / c` on the right-hand side:
  `{}_3\phi_2(a, d/b, b/c; d, de/(bc); q, e/a)`. In the application on line 610, the paper uses `d / c = (-q^2) / q = -q` rather than `b / c = -1 / q`.
- **Counterexample witness**: `Papers.arxiv_2412_11508.thm_GR2_literal_erratum_witness` (`TheoremsA.lean`) instantiates `(a, b, c, d, e, q) = (-2, 1/4, -2, -1/2, -1/2, 1/4) ∈ ℝ⁶`, proves all hypotheses of Hall's transformation `QCalculus.phi32_hall_transform` hold, and proves strict inequality `LHS < RHS` (hence `LHS ≠ RHS`) when `b / c` is placed in the third upper parameter.
- **Formalization**: `QCalculus.phi32_hall_transform` (`PaperLib/Analysis/QCalculus/ThreePhiTwo.lean`) formalizes the exact `(III.9)` identity with `d / c`, which powers `thm_A''_tsum` (`TheoremsA.lean`).

### 4. Lower Summation Index in Theorem 5

- **Source location**: Section 1, Theorem 5 (`main.tex`, line 207) and Section 7 (`main.tex`, lines 758 and 762).
- **Note**: The middle series on the right-hand side of Theorem 5 is displayed with lower index `n = 0`, `\sum_{n = 0}^\infty (-1)^{n + 1} q^{1 + (2n + 1)^2}`. In the step from line 754 to line 758, separating `r = 0` from `-\sum_{r, n = 0}^\infty q^{(2r + 1)^2 + (2r + 1 + 4n + 4)^2}` yields `-\sum_{n = 0}^\infty q^{(4n + 5)^2 + 1} = -\sum_{n = 1}^\infty q^{(4n + 1)^2 + 1}` starting at `n = 1`, which combines with `+\sum_{n = 0}^\infty q^{(4n + 3)^2 + 1}` to form `+\sum_{n = 1}^\infty (-1)^{n + 1} q^{1 + (2n + 1)^2}` starting at `n = 1`. Retaining `n = 0` adds a spurious `-q^2` term (while the left-hand side starts at `q^{10}`).
- **Counterexample witness**: `Papers.arxiv_2412_11508.thm_C'_literal_discrepancy` proves `RHS_literal = LHS - q^2` over any complete normed field `𝕜` with `‖q‖ < 1`, and `Papers.arxiv_2412_11508.thm_C'_literal_erratum_witness` (`TheoremC.lean`) proves `LHS ≠ RHS_literal` at `q = 1 / 2 ∈ ℝ`.
- **Formalization**: `thm_C'_qPochhammer_tsum`, `thm_C'_tsum`, and `thm_C'_tsum_prod` (`TheoremC.lean`) start the middle series at `n = 1` (`(-1)^{n + 2} q^{1 + (2(n + 1) + 1)^2}` for `n : ℕ`), matching `C'_eq` and Corollary 3 (`C'_eq_zero_of_not_sum_two_triangular`).

### 5. Duplicate Condition in Slater's Bailey Pair (8.1)

- **Source location**: Section 8, Equation (8.1) (`main.tex`, line 772).
- **Note**: Both piecewise branches of `\alpha_n` in Slater's Bailey pair relative to `1` (Slater 1951, H(1), p. 468) are printed with `"if n=0"`, omitting `"if n>0"` on the second branch `q^{n^2} (q^n - q^{-n})`.
- **Counterexample witness**: `Papers.arxiv_2412_11508.slater_erratum_witness` (`ConjBailey.lean`) proves at `q = 1 / 2 ∈ ℚ` that the literal `"if n=0"` second branch (which defaults `\alpha_n = 0` for `n > 0`, i.e., `QCalculus.unitBaileyAlpha`) fails the Bailey pair relation with `slaterBaileyBeta (1 / 2)` at `n = 1`.
- **Formalization**: `slaterBaileyAlpha` and `isBaileyPair_slater` (`ConjBailey.lean`) use the intended `n > 0` branch (`q^{n^2} (q^n - q^{-n})`) and power Section 8 (`thm_D'_tsum` in `TheoremD.lean`).

## Source & Attribution

- **Title**: *Legendre theorems for certain overpartitions and overpartition pairs*
- **Author(s)**: George E. Andrews, Mohamed El Bachraoui
- **Copyright**: Copyright © 2024 George E. Andrews, Mohamed El Bachraoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11508 (`arXiv:2412.11508v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization proves every definition, combinatorial generating series, intermediate hypergeometric and conjugate-Bailey lemma, main theorem (Theorems 1–6, Lemma 1), and concluding corollary and subclass equinumerosity (Corollaries 1–4) of `arXiv:2412.11508v1` under standard Lean axioms. Statements are formalized both in their exact analytic `tsum` forms over any complete normed field `𝕜` with `‖q‖ < 1` (plus formal `PowerSeries ℤ` generating series in Section 2 and Section 1) and as closed-form finite integer formulas for the coefficients `F'(n)`, `G'(n)`, `A'(n)`, `A''(n)`, `B'(n)`, `C'(n)`, and `D'(n)`.

Five discrepancies discovered in the source preprint—most notably the omitted strict lower bound on overlined parts of `\lambda_2` in Definition 2, the `b/c` versus `d/c` typographical slip in Hall's transformation `(5.2)`, the `n = 0` lower summation index in Theorem 5, and the duplicate `if n = 0` branch in Slater's Bailey pair `(8.1)`—are documented with explicit compiling counterexample witnesses and sharp amended theorems; see `## Formalization Notes`.

## Module Map

### Supporting Library Extension (`PaperLib`)

- `PaperLib.Analysis.QCalculus.ThreePhiTwo`: Reusable terminating and non-terminating ${}_3\phi_2$ hypergeometric theory (`q`-Vandermonde convolution, $q$-Pfaff–Saalschütz summation `(II.12)`, Hall's transformation `(III.9)`, and Sears's transformation `(III.10)`).

### Paper Formalization (`Papers/arxiv_2412_11508/`)

- `Papers/arxiv_2412_11508/Combinatorial.lean`: Overpartitions into distinct parts (`distinctOverpartitions`), overpartition pairs (`DistinctOverpartitionPair`), part-count statistics, and Section 2 restricted families `F`, `A`, literal-prose `AProse`, `B`, `C`, `D` (`Definitions 1–5`).
- `Papers/arxiv_2412_11508/TupleEvaluations.lean`: Subset-tuple bijections, small-parameter numerical checks (`F 4`, `A 3`, `B 3`, `C 3`, `D 4`, `D 5`), and `erratum1_witness` at `n = 2`.
- `Papers/arxiv_2412_11508/GeneratingSeries.lean`: Formal `PowerSeries ℤ` and analytic `tsum` generating functions `(2.1)`–`(2.7)`.
- `Papers/arxiv_2412_11508/TheoremFG.lean`: Classical Legendre distinct-partition theorems `(1.2)`–`(1.5)`, analytic power-series coefficient uniqueness on `(0, 1)`, Euler's pentagonal decomposition `(3.1)`, Fine's identity `(25.94)`, and Theorem 1(a),(b) (`F'`, `G'`).
- `Papers/arxiv_2412_11508/AndrewsWarnaar.lean`: Jacobi's cube identity `(4.1)`, Gauss's `\psi(q)` identity `(5.1)`, the Andrews–Warnaar false-theta identity `(4.3)` (for `z ≠ 0, 1` and `z = ±1`), and Theorem 4 (`B'`).
- `Papers/arxiv_2412_11508/TheoremsA.lean`: Proofs of Theorem 2 (`A'`) via Sears's `(III.10)` transformation and Theorem 3 (`A''`) via Hall's `(III.9)` transformation, exact triangular-number formulas, and `thm_GR2_literal_erratum_witness` refuting literal `(5.2)`.
- `Papers/arxiv_2412_11508/ConjBailey.lean`: Proof of Lemma 1 (conjugate-Bailey identity `(7.1)`), Lovejoy's Bailey pair `(7.2)`, Slater's Bailey pair `(8.1)`, and `slater_erratum_witness`.
- `Papers/arxiv_2412_11508/TheoremC.lean`: Proof of Theorem 5 (`C'`) with repaired `n = 1` lower index, `thm_C'_literal_discrepancy`, `thm_C'_literal_erratum_witness`, closed-form finite formula `C'_eq`, and vanishing outside sums of two squares.
- `Papers/arxiv_2412_11508/TheoremD.lean`: Proof of Theorem 6 (`D'`), closed-form finite formula `D'_eq`, and vanishing outside sums of two squares.
- `Papers/arxiv_2412_11508/Corollaries.lean`: Closed-form formula `B'_eq`, characterization `8n + 2 = x^2 + y^2 ↔ n = T_a + T_b`, Section 9 Corollaries 1–4, subclass equinumerosities (`A₀ = A₁`, `A₂ = A₃`, `B₀ = B₁`, `C₀ = C₁`, `D₀ = D₁`), and non-vacuity checks.
- `Papers/arxiv_2412_11508.lean`: Root export importing all paper modules.
