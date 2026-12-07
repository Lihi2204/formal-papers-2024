# Formalization of `arxiv-2405.01766`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of:

> Melvyn B. Nathanson and David A. Ross, *Linear equations and multiplicative polynomial equations in infinitely many variables*, arXiv:2405.01766 (2024).

## Formalization Notes

### 1. Real vs. Complex Scalar Multipliers in Appendix A (Riesz–Abian–Eslami Theorem)

1. **Source location**: `main.tex`, Appendix A, unnumbered theorem (Section A, lines 1194–1223, specifically condition `(b)` on line 1210: *"For all $r \in \mathbf{N}$ and $h_1, \dots, h_r \in \mathbf{R}$"*).
2. **Mathematical issue & counterexample**:
   - In Section 1 (lines 290–294), the paper states that the Riesz–Abian–Eslami equivalence extends to complex coefficients and complex solutions and refers to Appendix A for the proof; likewise, Appendix A's setup and proof treat general scalars (`(b_i)_{i \in \mathbf{N}}` *"a sequence of numbers"* on line 1197, *"Let $h_1, \dots, h_r, h'_1, \dots, h'_r$ be scalars"* on line 1288).
   - Over $\mathbb{K} = \mathbb{R}$, condition `(b)` with $h_1, \dots, h_r \in \mathbb{R}$ is true verbatim.
   - Over $\mathbb{K} = \mathbb{C}$, however, restricting the multipliers $h_1, \dots, h_r$ in `(b)` to $\mathbb{R}$ rather than $\mathbb{C}$ makes the implications `(b) → (a)` and `(b) → (c)` **false**, because real-scalar norm bounds only force well-definedness and $\mathbb{R}$-linearity (not $\mathbb{C}$-linearity) on the span of $\{\mathbf{a}_i\}$. Concretely, take the conjugate pair $(p, q) = (2, 2)$, $M = 1 > 0$,
     $$\mathbf{a}_1 = e_1, \quad b_1 = 1, \qquad \mathbf{a}_2 = i e_1, \quad b_2 = -i, \qquad \mathbf{a}_k = 0, \quad b_k = 0 \quad (k \ge 3).$$
     Since $b_k = \overline{a_{k,1}}$ for all $k \in \mathbf{N}$, every real tuple $h_1, \dots, h_r \in \mathbb{R}$ satisfies
     $$\left|\sum_{k=1}^r h_k b_k\right| = \left|\overline{\sum_{k=1}^r h_k a_{k,1}}\right| = \left|\sum_{k=1}^r h_k a_{k,1}\right| = 1 \cdot \left(\sum_{j=1}^\infty \left|\sum_{k=1}^r h_k a_{k,j}\right|^2\right)^{1/2},$$
     so `(b)` holds for all $r \in \mathbf{N}$ and $h_1, \dots, h_r \in \mathbb{R}$. Yet the first two equations $x_1 = 1$ and $i x_1 = -i$ have no solution in $\mathbb{C}$ (forcing $i = -i$), so both `(a)` (at $r = 2$) and `(c)` fail.
3. **Lean 4 counterexample and formalization**:
   - `lp.riesz_real_scalars_counterexample_complex` and `lp.not_riesz_real_scalars_tfae_complex` in `Papers/arxiv_2405_01766/Riesz.lean` satisfy `ENNReal.IsConjugatePair 2 2` and `0 < (1 : ℝ)` and prove that `(b)` with `h : ℕ+ → ℝ` holds while both `(a)` and `(c)` fail in `ℓ^2(ℕ+, ℂ)`.
4. **Sharp amended theorem**:
   - `lp.riesz_abian_eslami_tfae` and `lp.riesz_abian_eslami_norm_tfae` in `Papers/arxiv_2405_01766/Riesz.lean` prove the three-way equivalence over any `[RCLike 𝕜]` by quantifying `h : ℕ+ → 𝕜` over the full scalar field `𝕜`, while `lp.riesz_abian_eslami_real_tfae` provides the verbatim `ℝ` specialization with `h : ℕ+ → ℝ`.

### Minor Non-Theorem Prose Display Typos Noted

The following minor subscript/branch typos occur only in illustrative prose displays or proof calculations (not in any theorem or lemma statement) and require no hypothesis changes:

- **Section 1, line 306**: In Helly's counterexample, the piecewise display for $a_{i,j}$ writes $a_i$ for $j \ge i$, immediately clarified to $a_j$ on lines 311–322 ($L_i(\mathbf{x}) = \sum_{j=i}^\infty a_j x_j = 1$) and lines 347–354; formalized faithfully as `(lp.hellyRow a i) j = if i ≤ j then a j else 0`.
- **Section 4, lines 830, 837, 899, and 913–918**: In the proof of Lemma 2 (Section 4), the tail estimate writes $3M$ and $\|\tilde{\mathbf{y}} - \tilde{\mathbf{x}}\|_q$ in place of $3M^d$ and $\|\tilde{\mathbf{y}}^d - \tilde{\mathbf{x}}^d\|_{q/d}$; the statement of Lemma 2 itself is true verbatim and proved cleanly via uniform convergence of finite coordinate partial sums in `lp.continuous_powPairing_closedBallOmega`.
- **Section 5, line 1046**: For general complex $s_d \in \mathbb{C}$ and non-integer $r = q / (q - d)$, the principal-branch equality $(1 / j^{s_d})^r = 1 / j^{r s_d}$ need not hold in $\mathbb{C}$ due to branch-cut wrapping, whereas their norms agree unconditionally for every $j \in \mathbb{N}^+$, $s_d \in \mathbb{C}$, and $r \in \mathbb{R}$ (`norm_one_div_pnat_cpow_rpow`), which establishes both absolute convergence of $\zeta(q s_d / (q - d))$ (`summable_norm_one_div_pnat_cpow_mul_multConjExp`, `riemannZeta_mul_multConjExp_eq_tsum`) and $\ell^{q/(q-d)}$ membership (`lp.memℓp_one_div_pnat_cpow`).
- **Section 5, lines 1078 & 1086**: After defining the multiplicative Dirichlet coefficient $a_{\Delta, J} = (j_1^{s_{d_1}} \cdots j_k^{s_{d_k}})^{-1}$ on line 1070, the expanded displays on lines 1078 and 1086 write $j_1^{s_1} \cdots j_k^{s_k}$ instead of $j_1^{s_{d_1}} \cdots j_k^{s_{d_k}}$; formalized faithfully using $s_{d_r}$ from line 1070 (`multCoeff_dirichletMultPolyCoeffs`, `multPolyEval_dirichletMultPolyCoeffs`).

## Source & Attribution

- **Title**: *Linear equations and multiplicative polynomial equations in infinitely many variables*
- **Author(s)**: Melvyn B. Nathanson, David A. Ross
- **Copyright**: Copyright © 2024 Melvyn B. Nathanson, David A. Ross (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01766 (`arXiv:2405.01766v2`); DOI: https://doi.org/10.1080/00927872.2024.2438729; Communications in Algebra (2024), 1--17
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper establishes compact-product-space ("finitely many implies infinitely many") solvability principles for infinite systems of linear equations and nonlinear $q$-multiplicative polynomial equations in infinitely many variables over $\mathbb{R}$ and $\mathbb{C}$ (`[RCLike 𝕜]`), together with classical functional-analytic equivalences (F. Riesz and Abian–Eslami), sharpness counterexamples (Helly's unbounded upper-triangular system and failure over $\mathbb{Q}$), and an application to Dirichlet series taking prescribed values on infinite sets in the half-plane $\Re(s) > 1/2$.

All sequence spaces are formalized directly on Mathlib's canonical `lp (α := ℕ+) (fun _ ↦ 𝕜) q` Banach/normed spaces, with multiplicative polynomial evaluations defined directly as genuine infinite multi-index series over $J \in (\mathbb{N}^+)^k$ (`multPolyEval`) and proved equal to their finite-sum-of-products factorization (`multPolyEval_eq_multPolyFactored`). All declarations live inside `namespace Papers.arxiv_2405_01766` (names in the tables below omit the `Papers.arxiv_2405_01766.` prefix for readability).

## Module Map

| File | Scope |
|:--- |:--- |
| `Papers/arxiv_2405_01766.lean` | Umbrella module re-exporting all four paper modules |
| `Papers/arxiv_2405_01766/Defs.lean` | Sections 1–3: conjugate pairs, `multConjExp`, `ℓ^p`/`ℓ^q` pairings, coordinatewise powers, `𝒟_k` combinatorics, multi-index multiplicative polynomials, absolute summability, and Fubini factorization |
| `Papers/arxiv_2405_01766/Compactness.lean` | Section 4 & Theorems 1–5: product space `Ω`, compactness of `X_{q,M}` (Lemma 1), continuity of power pairings and multiplicative polynomials (Lemma 2), and Theorems 1, 2, 3, 4, 5 |
| `Papers/arxiv_2405_01766/Riesz.lean` | Appendix A & Section 1 counterexamples: Riesz–Abian–Eslami 3-way equivalence via Hahn–Banach + `lp.dualEquiv`, complex-scalar real-multiplier disproof, Helly's counterexample, and rational-field $\mathbb{Q}$ counterexamples |
| `Papers/arxiv_2405_01766/Dirichlet.lean` | Section 5 & non-vacuity witnesses: general $q$-multiplicative Dirichlet polynomials, Theorem 6 (Dirichlet series interpolation for $\Re(s_i) > 1/2$), and finite-support truncation witnesses for Theorems 4, 5, and 6 |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, conjugate pairs (lines 211–216) | `ENNReal.IsConjugatePair`, `ENNReal.not_isConjugatePair_top_left`, `ENNReal.isConjugatePair_iff` |
| Section 1, Eq. (1) (lines 230–263) | `lp.pairing`, `lp.memℓp_mul_one`, `lp.tsum_norm_mul_le`, `lp.norm_pairing_le`, `lp.IsLinearSolution`, `lp.HasApproxLinearSolution` |
| Theorem 1 (Abian–Eslami, lines 273–285) | `lp.abian_eslami` |
| Section 1, Helly's counterexample (lines 301–356) | `lp.hellyRow`, `lp.hellyWitness`, `lp.helly_finite_solvable`, `lp.helly_solutions_unbounded`, `lp.helly_no_global_solution`, `lp.exists_forall_ne_zero` |
| Theorem 2 (lines 363–384) | `lp.exists_linear_solution_of_approx` |
| Section 1, field $\mathbb{Q}$ counterexample (lines 405–410) | `rational_approx_solvable`, `rational_no_exact_solution_finset`, `lp.rational_lp_counterexample`, `lp.exists_forall_irrational` |
| Section 2, multiplicative conjugate exponents & powers (lines 418–456) | `ENNReal.multConjExp`, `ENNReal.multConjExp_top`, `ENNReal.toReal_multConjExp_of_ne_top`, `lp.pow`, `lp.norm_pow`, `lp.powPairing`, `lp.norm_powPairing_le` |
| Section 2, Eqs. (2)–(3) (lines 459–533) | `multDegTuples`, `card_multDegTuples`, `sum_card_multDegTuples`, `multMonomial` |
| Section 3, multiplicative polynomials & factorization (lines 538–625) | `MultPolyCoeffs`, `multCoeff`, `multPolyEval`, `multPolyFactored`, `summable_norm_multPolyTerm`, `tsum_multPolyTerm_eq_prod`, `multPolyEval_eq_multPolyFactored`, `multPolyEval_one` |
| Theorem 3 (lines 633–660) | `exists_exact_solution_multPoly_of_finite` |
| Theorem 4 (lines 683–723) | `exists_exact_solution_multPoly_of_approx` |
| Lemma 1 (lines 731–796) | `lp.Omega`, `lp.closedBallOmega`, `lp.isClosed_closedBallOmega`, `lp.isCompact_closedBallOmega`, `lp.isCompact_closedBallOmega_of_pos` |
| Lemma 2 (lines 799–925) | `lp.continuous_powPairing_closedBallOmega`, `continuous_multPolyEval_closedBallOmega` |
| Theorem 5 (lines 975–1030) | `exists_exact_solution_multPoly_of_coord_bound` |
| Section 5, Dirichlet multiplicative polynomials (lines 1036–1099) | `ENNReal.inv_toReal_multConjExp_of_ne_top`, `riemannZeta_eq_tsum_one_div_pnat_cpow`, `lp.dirichletSeq`, `dirichletMultPolyCoeffs`, `multCoeff_dirichletMultPolyCoeffs`, `multPolyEval_dirichletMultPolyCoeffs`, `lp.summable_norm_dirichletSeries`, `multPolyEval_dirichletMultPolyCoeffs_one_two` |
| Theorem 6 (Dirichlet series, lines 1106–1128) | `exists_dirichlet_series_solution_of_approx` |
| Appendix A, Riesz–Abian–Eslami Theorem (lines 1194–1325) | `lp.riesz_abian_eslami_tfae`, `lp.riesz_abian_eslami_norm_tfae`, `lp.riesz_abian_eslami_real_tfae` (with complex-scalar real-multiplier disproofs `lp.riesz_real_scalars_counterexample_complex`, `lp.not_riesz_real_scalars_tfae_complex`) |
| Intended-domain joint non-vacuity witnesses | `exists_finitelySupported_dirichlet_zeta_approx`, `exists_nontrivial_dirichlet_zeta_interpolation`, `exists_finitelySupported_quadratic_dirichlet_approx`, `exists_nontrivial_quadratic_dirichlet_multPoly_norm_solution`, `exists_nontrivial_quadratic_dirichlet_multPoly_solution` |

*(Section 6 of `main.tex` consists solely of open research questions and contains no theorems, lemmas, or definitions.)*
