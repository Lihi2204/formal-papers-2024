# Solutions for $k$-Generalized Fibonacci Numbers Using Fuss-Catalan Numbers (`arXiv:2410.07922v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Solutions for $k$-generalized Fibonacci numbers using Fuss-Catalan numbers*
- **Author(s)**: S. R. Mane
- **Copyright**: Copyright © 2025 S. R. Mane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07922 (`arXiv:2410.07922v4`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of S. R. Mane, *"Solutions for $k$-generalized Fibonacci numbers using Fuss-Catalan numbers"* (`arXiv:2410.07922v4`), covering Sections 1–9 (`Defs`, `CharacteristicPoly`, `FussCatalanSeries`, `FussCatalanRoots`, `AuxPolyFactorization`, `RootProperties`, `BinetFormula`, `Asymptotics`, `DresdenDuRounding`, `SpickermanJoyner`, `BasisSequences`, `CompanionMatrix`, `MultinomialApplications`, and `SpecialSequences`).

## Formalization Notes

All references below are to the compiled LaTeX source `CC24_8_arxiv.tex` of `arXiv:2410.07922v4`. Each discrepancy below is accompanied by a compiling Lean counterexample on genuine mathematical carriers and a sharp repaired theorem proved under standard Lean axioms:

1. **Section 7 — Nonconstant Coefficients Remark vs. Eq. (7.2) (`\label{eq:W_basis_orig}`, `CC24_8_arxiv.tex:598-615`)**:
   - *Source discrepancy*: Line 603 remarks that $\{a_0, \dots, a_{k-1}\}$ in eq. (7.1) "do not depend on $f$ but *can* depend on $n$", and line 613 then states Wolfram's Lemma 2.2 (eq. (7.2)) as $\mathscr{W}_i(n) = \sum_{j=0}^i a_{i-j}\mathscr{W}_{k-1}(n - j - 1)$. That identity requires constant coefficients independent of $n$ (line 618 subsequently restricts the remainder of the paper to constant coefficients). At $k = 2$, $a_0(n) = 1$, $a_1(n) = n$ over $\mathbb{Z}$, $\mathscr{W}_0(3) = 3 \ne 1 \cdot 2 = a_0(m)\mathscr{W}_1(2)$ for every $m \in \mathbb{N}$.
   - *Counterexample*: `Papers.arxiv_2410_07922.wolfram_basis_nonconstant_counterexample` in [`BasisSequences.lean`](Papers/arxiv_2410_07922/BasisSequences.lean).
   - *Repaired statement*: `Papers.arxiv_2410_07922.wolfram_basis_eq` in [`BasisSequences.lean`](Papers/arxiv_2410_07922/BasisSequences.lean), for constant coefficients `a : Fin k → R`.

2. **Section 8 — Companion-Matrix Column-to-Basis Index Sign (`CC24_8_arxiv.tex:780-781`)**:
   - *Source discrepancy*: Line 781 prints $W_{k-j}(n - k - i) = c_{i,j}^{(n)}$ for the $(i, j)$ entry of $C_k^n$ ($1 \le i, j \le k$), whereas eq. (8.4) (lines 771–776) places $f(n + k - i)$ in row $i$. At $k = 2$, $n = 2$, $\beta = (1, 2)$ over $\mathbb{Q}$, and $i = j = 1$ (0-based `0, 0`), $W_1(2 - 2 - 1) = W_1(-1) = 1/2 \ne 3 = c_{1,1}^{(2)}$.
   - *Counterexample*: `Papers.arxiv_2410_07922.maneCompanion_column_index_typo_counterexample` in [`CompanionMatrix.lean`](Papers/arxiv_2410_07922/CompanionMatrix.lean).
   - *Repaired statement*: `Papers.arxiv_2410_07922.maneCompanion_pow_entry_eq_basisGenSeq` in [`CompanionMatrix.lean`](Papers/arxiv_2410_07922/CompanionMatrix.lean), proving `(maneCompanion β ^ n) i j = basisGenSeq β ⟨k - 1 - j.1, _⟩ (n + k - 1 - i.1)`.

3. **Section 8 — Missing Index Bound in Proposition 8.1 (`\label{thm:ident_cmpmtx}`, `CC24_8_arxiv.tex:782-791`)**:
   - *Source discrepancy*: Proposition 8.1 states $c_{i,j}^{(n)} = \sum_{s=0}^{\min(k-j, n-1)} \beta_{j+s} c_{i,1}^{(n-s-1)}$ for $j = 2, \dots, k$ and $n \ge 1$ (line 770) without requiring $n > i - j$. When $n = i - j$, subdiagonal entries of $C_k^n$ equal `1` while the right-hand sum vanishes: at $k = 3$, $n = 1$, $i = 3$, $j = 2$ (0-based `i = ⟨2, _⟩`, `j = ⟨1, _⟩`), $c_{3,2}^{(1)} = 1 \ne 0 = \beta_2 c_{3,1}^{(0)}$ for every $\beta$.
   - *Counterexample*: `Papers.arxiv_2410_07922.prop8_1_missing_bound_counterexample` in [`CompanionMatrix.lean`](Papers/arxiv_2410_07922/CompanionMatrix.lean).
   - *Repaired statement*: `Papers.arxiv_2410_07922.maneCompanion_pow_entry_ident` in [`CompanionMatrix.lean`](Papers/arxiv_2410_07922/CompanionMatrix.lean) (under `1 ≤ n` and `i.1 < n + j.1`), together with `Papers.arxiv_2410_07922.maneCompanion_pow_entry_eq_sum_col_zero_add` for all `1 ≤ n`.

4. **Section 4 — Negative-Index Domain Boundary for Dresden–Du Shift (Remark 4.2, `CC24_8_arxiv.tex:413-424`)**:
   - *Domain note*: Under Remark 4.1's backward extension to $n < 0$, $F_k(-1) = 1$ for every $k \ge 1$, whereas Dresden–Du's sequence $F_m^{(k)}$ satisfies $F_m^{(k)} = 0$ for $m < 1$; thus $F_k(n) = F_{n - k + 2}^{(k)}$ requires $n \ge 0$ (`n : ℕ`) and fails at $n = -1$ for $k \ge 2$.
   - *Counterexample*: `Papers.arxiv_2410_07922.fibSeqInt_neg_one_ne_dresdenDuFib` in [`BinetFormula.lean`](Papers/arxiv_2410_07922/BinetFormula.lean).
   - *Repaired statement*: `Papers.arxiv_2410_07922.fibSeq_eq_dresdenDuFib` in [`BinetFormula.lean`](Papers/arxiv_2410_07922/BinetFormula.lean) for all `k ≥ 1` and `n : ℕ`.

5. **Numerical Plots (Section 3, `roots_k40.pdf`, `arg_roots_k40.pdf`)**:
   - *Non-formalized plot artifact note*: Figures 1 and 2 (`roots_k40.pdf`, `arg_roots_k40.pdf`, lines 338–342 and 1038–1054) plot numerical root locations and normalized arguments at $k = 40$ for illustrative purposes; all underlying analytical bounds ($3^{-1/k} < \|\zeta_j\| < 1$, conjugate symmetry, parity classification of real roots, and $k \to \infty$ limits) are formalized.

## Module Architecture

- [`Papers.arxiv_2410_07922`](Papers/arxiv_2410_07922/) — Root re-export module for the entire formalization.
- [`Defs`](Papers/arxiv_2410_07922/Defs.lean) — Core definitions: $k$-generalized Fibonacci recurrence `fibRecurrence` (bridged to `LinearRecurrence.kBonacciRec`), one-sided sequence `fibSeq` (bridged to `Nat.kBonacci`), two-sided extension `fibSeqInt`, Bernoulli success-run recurrence `bernoulliRunRecurrence`, polynomials `auxPoly` / `trinomialPoly`, Fuss-Catalan coefficients `fussCatalanCoeff` / `fussCatalanNum`, root series `principalRoot` / `secondaryRoot` / `fibRoot`, and `wolframEpsilon`.
- [`CharacteristicPoly`](Papers/arxiv_2410_07922/CharacteristicPoly.lean) — Bernoulli success-run correspondence (`isSolution_bernoulliRunRecurrence_half_iff`, `fibSeq_div_two_pow_isSolution`, `charPoly_bernoulliRunRecurrence`, `eval_charPoly_bernoulliRunRecurrence_half`, `isRoot_bernoulliRunRecurrence_half_iff`), separability of `trinomialPoly`, `auxPoly`, and `(bernoulliRunRecurrence k p).charPoly` (`separable_bernoulliRunRecurrence`), and Proposition 2.1 (`principalRoot_eq_two_mul_one_sub_wolframEpsilon`, `fussCatalanNum_nat_one`).
- [`FussCatalanSeries`](Papers/arxiv_2410_07922/FussCatalanSeries.lean) — Product representations of `fussCatalanCoeff`, exponential growth bounds, series summability, Lagrange inversion via `PowerSeries.lagrangeSeries`, and generating-series bridges to `PowerSeries.fussCatalanSeries` (`lagrangeSeries_invOneSub_nat_eq_X_mul_fussCatalanSeries`, `principalRoot_eq_two_sub_tsum_fussCatalanSeries`, `wolframEpsilon_eq_tsum_fussCatalanSeries`).
- [`FussCatalanRoots`](Papers/arxiv_2410_07922/FussCatalanRoots.lean) — Rigorous bounds $2 - 2^{1-k} < \zeta_0 < 2 - 2^{-k}$, verification that `principalRoot` and `secondaryRoot` solve $B_k(x) = 0$ and $A_k(x) = 0$, unit-disk bounds $\|\zeta_j\| < 1$, and `secondaryRoot_zero_eq_one`.
- [`AuxPolyFactorization`](Papers/arxiv_2410_07922/AuxPolyFactorization.lean) — Pairwise distinctness of `fibRoot k` (`fibRoot_injective`) and complete linear factorization `auxPoly_eq_prod_fibRoot` / `isRoot_auxPoly_iff`.
- [`RootProperties`](Papers/arxiv_2410_07922/RootProperties.lean) — Dilworth–Mane and Wolfram root bounds, Wolfram's annulus $3^{-1/k} < \|\zeta_j\| < 1$, Dilworth–Mane Propositions 13 and 16 (real roots by parity of $k$, conjugate pairing $\overline{\zeta_j} = \zeta_{k - j}$ and `fibRoot_conj_pair`, absence of pure imaginary roots, equivalence of $\mathrm{Re}(\zeta_{j_1}) < \mathrm{Re}(\zeta_{j_2})$ with $\|\zeta_{j_1}\| < \|\zeta_{j_2}\|$), canonical bridges (`principalRoot_eq_inv_geomSumRoot` via `PaperLib.NumberTheory.KBonacci.DominantRoot`, `principalRoot_two_eq_goldenRatio`, `principalRoot_three_eq_tribonacciConstant`), and $k \to \infty$ limits (`tendsto_principalRoot_two`, `limsup_principalRoot_two`, `tendsto_norm_secondaryRoot`, `limsup_norm_secondaryRoot`).
- [`BinetFormula`](Papers/arxiv_2410_07922/BinetFormula.lean) — Vandermonde linear system `vandermonde_transpose_mulVec_binetCoeff`, explicit Binet coefficients `binetCoeff`, Binet expansions on $\mathbb{N}$ and $\mathbb{Z}$, and the Dresden–Du sequence `dresdenDuFib` bridged to `Nat.fibStep` and `Nat.kBonacci`.
- [`Asymptotics`](Papers/arxiv_2410_07922/Asymptotics.lean) — Principal asymptotic term `principalTerm`, Dilworth–Mane Corollary 4 error parameters (`asympDelta`, `asympKappa`, `asympThreshold`, `asympThreshold_eq`), relative bound `abs_fibSeq_sub_principalTerm_lt`, and ratio convergence `tendsto_fibSeq_div_principalRoot_pow`.
- [`DresdenDuRounding`](Papers/arxiv_2410_07922/DresdenDuRounding.lean) — Dresden–Du bound $|P_k(n) - F_k(n)| < \frac{1}{2}$ (`abs_principalTerm_sub_fibSeq_lt_half`) and nearest-integer rounding `fibSeq_eq_floor_principalTerm_add_half` (Remark 5.1).
- [`SpickermanJoyner`](Papers/arxiv_2410_07922/SpickermanJoyner.lean) — Spickerman–Joyner sequence `sjU`, geometric family `sjGeom`, Lagrange interpolation coefficients `sjCoeff`, $\mu \to 1$ limits (`tendsto_sjCoeff_one`, `tendsto_sjCoeff_closedForm_one`), root case $\mu = \zeta_i$, and Proposition 6.1 ($\mu = 2$, `sjOrigCoeff`).
- [`BasisSequences`](Papers/arxiv_2410_07922/BasisSequences.lean) — General constant-coefficient recurrence `genRecurrence`, one-sided and two-sided basis sequences `basisGenSeq` / `basisGenSeqInt` / `basisFibSeq` / `basisFibSeqInt`, Wolfram's Lemma 2.2 (`basisGenSeq_eq_sum_last`, `basisGenSeqInt_eq_sum_last`, `wolfram_basis_eq`), and precomputed $\delta$-expansion (eq. (7.10)).
- [`CompanionMatrix`](Papers/arxiv_2410_07922/CompanionMatrix.lean) — Mane companion matrix `maneCompanion` (bridged to `LinearRecurrence.companionMatrix` and `Matrix.companion`), characteristic polynomial, determinant, trace, invertibility, eigenvectors and eigenvalues (`hasEigenvalue_toLin'_maneCompanion_of_isRoot`, `hasEigenvalue_toLin'_maneCompanion_fibRoot`), power iteration, column-basis correspondence, Proposition 8.1 (`maneCompanion_pow_entry_ident`), and the Chen–Louck multinomial entry formula (`maneCompanion_pow_entry_eq_chenLouck`).
- [`MultinomialApplications`](Papers/arxiv_2410_07922/MultinomialApplications.lean) — Proposition 7.1 (`basisFibSeqInt_eq_sum_zpow`, `basisFibSeq_eq_sum_zpow`), rational generating functions via `LinearRecurrence.denomPoly` / `numeratorPoly`, multinomial sums (`basisGenSeq_last_eq_multinomial`, `fibSeq_eq_multinomial`), companion-matrix eigenvalue bridge (`isRoot_charpoly_maneCompanion_fibRecurrence`), and multivariable Dickson polynomials of the second kind `multiDicksonTwo` (bridged to `MvPolynomial.dicksonTwo`, including `maneCompanion_pow_entry_eq_dicksonTwo_all`).
- [`SpecialSequences`](Papers/arxiv_2410_07922/SpecialSequences.lean) — Narayana, Padovan, and Perrin sequences bridged to `LinearRecurrence.narayanaRec`, `Nat.padovan`, `PowerSeries.padovanSeries` (`mk_padovanSeq_eq_padovanSeries`), `Nat.perrin`, and `PowerSeries.perrinSeries` (`mk_perrinSeq_eq_perrinSeries`).

## Shared Mathematical Infrastructure

Upstream carriers and theorems reused and contributed in `PaperLib` and `TauCeti`:
- `PaperLib.NumberTheory.KBonacci.{Basic,DominantRoot,TribonacciRatio}` — `Nat.kBonacci`, `LinearRecurrence.kBonacciRec`, `Polynomial.kBonacciPoly`, `Real.tribonacciConstant`, `Real.geomSumRoot`, `Real.goldenRatio`.
- `PaperLib.Combinatorics.NoncrossingPartition.BoxedConvolution` & `PaperLib.Combinatorics.Analytic.LagrangeInversion` — `Nat.fussCatalan`, `PowerSeries.fussCatalanSeries`, `PowerSeries.lagrangeSeries`.
- `PaperLib.NumberTheory.FibonacciPolynomial.Multistep` — `Nat.fibStep`, `Nat.fibStep_succ_eq_kBonacci`.
- `PaperLib.Algebra.LinearRecurrence.{Basic,Companion,GeneratingFunction}` & `PaperLib.Algebra.HypergeometricGroupsDynamics.CompanionMatrix` — `LinearRecurrence`, `LinearRecurrence.companionMatrix`, `LinearRecurrence.denomPoly`, `LinearRecurrence.numeratorPoly`.
- `Mathlib.RingTheory.Polynomial.Dickson` & `TauCeti.RingTheory.Polynomial.Dickson` & `PaperLib.Algebra.MvPolynomial.DicksonTwo` — `Polynomial.dickson`, `Polynomial.Chebyshev.S`, `MvPolynomial.weightedTuples`, `MvPolynomial.dicksonTwo`.
- `PaperLib.NumberTheory.Real.SupergoldenRatio`, `PaperLib.Combinatorics.Enumerative.Padovan`, & `PaperLib.Combinatorics.Enumerative.Perrin` — `LinearRecurrence.narayanaRec`, `Nat.padovan`, `Nat.perrin`, `PowerSeries.perrinSeries`.
