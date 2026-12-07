# Explicit Bounds for Bell Numbers and Their Ratios (`arXiv:2408.14182`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor statement discrepancies in intermediate formulas of the compiled source
`Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`,
unversioned source archive; Jerzy Grunwald and Grzegorz Serafin, *"Explicit bounds for Bell numbers
and their ratios"*). All main theorems, propositions, and corollaries in Sections 4 and 5 hold
verbatim as stated in the paper.

### 1. Lower summation index in the Bell number recurrence (Section 2.1, line 250)

- **Source location**: `Bounds_for_Bell_numbers_-_final.tex`,
  Section 2.1 ("Bell numbers"), line 250 (`arXiv:2408.14182`).
- **Note**: The binomial recurrence for the Bell numbers is printed as
  $$B_0 = 1, \qquad B_{n+1} = \sum_{k=1}^n \binom{n}{k} B_k,$$
  starting the summation at $k = 1$ rather than $k = 0$ and thereby omitting the term
  $\binom{n}{0} B_0 = 1$. In particular, at $n = 0$ the printed sum over $1 \le k \le 0$ is empty
  and evaluates to $0$, whereas $B_1 = 1$ (and for every $n \ge 0$, the printed sum equals
  $B_{n+1} - 1$).
- **Lean counterexample**: `Papers.arxiv_2408_14182.not_forall_bell_succ_eq_sum_Icc_one` in
  `Papers/arxiv_2408_14182/Preliminaries.lean` refutes
  `∀ n : ℕ, Nat.bell (n + 1) = ∑ k ∈ Finset.Icc 1 n, n.choose k * Nat.bell k`.
- **Formalized statement**: `Papers.arxiv_2408_14182.bell_succ_eq_sum_range` in
  `Papers/arxiv_2408_14182/Preliminaries.lean` proves the standard recurrence
  $$B_{n+1} = \sum_{k=0}^n \binom{n}{k} B_k$$
  for all $n \in \mathbb{N}$, from which the exponential generating function and
  Dobiński's formula follow as used in the paper.

### 2. Omitted $1 / \varepsilon$ prefactor in Proposition 3.3 and Corollary 3.4 (Section 3, lines 635–639, 654–655, 687–692)

- **Source location**: `Bounds_for_Bell_numbers_-_final.tex`,
  Section 3, Proposition 3.3 (`\label{Fakt1}`, lines 635–639 and proof lines 654–655) and Corollary
  3.4 (`\label{cor:JJJ}`, lines 687–692) (`arXiv:2408.14182`).
- **Note**: Proposition 3.3 states that for $R = W_0(n + 1) \ge 4$ and $0 < \varepsilon <
  1 / 2$,
  $$\left|\frac{J_4}{E_n}\right| \le
    3 \left[\exp\!\left(e^R(\cos \varepsilon - 1) - \frac{1}{2} R\right) +
      R \exp\!\left(-\frac{2}{R} e^R + \frac{1}{2} R\right)\right],$$
  and Corollary 3.4 combines Propositions 3.2 and 3.3 to state that for $R \ge 5$ and
  $0 < \varepsilon < 1 / 2$,
  $$\left|\frac{J_2 + J_3 + J_4}{E_n}\right| \le
    4 \exp\!\left(-\frac{11}{24} \varepsilon^2 e^R - \frac{3}{8} R\right) +
    3 R \exp\!\left(-\frac{2}{R} e^R + \frac{1}{2} R\right).$$
  In lines 654–655 of the proof of Proposition 3.3, when bounding $J_{4,1}$, the factor
  $\frac{1}{\varepsilon (1 - \varepsilon^2 / 6) \cos(6 / (5 R))}$ is bounded above by the constant
  $\frac{5}{2}$, omitting the $1 / \varepsilon$ factor. For fixed $n$ with large $R = W_0(n + 1)$,
  as $\varepsilon \to 0^+$ the vertical and horizontal segments $J_1, J_2, J_3$ vanish while the
  major arc $J_4$ approaches the full Cauchy circle integral $B_n$, so $\|J_4 / E_n\|$ and
  $\|(J_2 + J_3 + J_4) / E_n\|$ converge to $B_n / E_n \approx 1$, whereas the $\varepsilon$-free
  right-hand sides above remain bounded by $3 e^{-R / 2} + o(1)$ and $4 e^{-3 R / 8} + o(1)$,
  respectively (for instance, at $n = 600{,}000$, where $R = W_0(600{,}001) > 10$).
- **Lean counterexamples**:
  `Papers.arxiv_2408_14182.not_forall_norm_bellContourJ4_div_bellAsympE_le_printed` and
  `Papers.arxiv_2408_14182.not_forall_norm_bellContourJ234_div_bellAsympE_le_printed` in
  `Papers/arxiv_2408_14182/TailContours.lean` refute the $\varepsilon$-free printed bounds on
  `0 < ε < 1 / 2` using the concrete witness $n = 600{,}000$ ($R = W_0(600{,}001) \ge 10$).
- **Amended statements and downstream impact**: In `Papers/arxiv_2408_14182/TailContours.lean`:
  - `Papers.arxiv_2408_14182.norm_bellContourJ4_div_bellAsympE_le` proves the sharp bound for all
    $0 < \varepsilon < 1 / 2$ and $R \ge 4$ with prefactor $1 / \varepsilon$ on the first term:
    $$\left|\frac{J_4}{E_n}\right| \le
      \frac{1}{\varepsilon} \exp\!\left(e^R(\cos \varepsilon - 1) - \frac{1}{2} R\right) +
      3 R \exp\!\left(-\frac{2}{R} e^R + \frac{1}{2} R\right),$$
    and `norm_bellContourJ4_div_bellAsympE_le_of_one_third_le` recovers the constant prefactor $3$
    on the subinterval $1 / 3 \le \varepsilon < 1 / 2$.
  - `Papers.arxiv_2408_14182.norm_bellContourJ234_div_bellAsympE_le` proves the corresponding
    sharp bound for all $0 < \varepsilon < 1 / 2$ and $R \ge 5$ with prefactor $1 + 1 / \varepsilon$:
    $$\left|\frac{J_2 + J_3 + J_4}{E_n}\right| \le
      \left(1 + \frac{1}{\varepsilon}\right)
        \exp\!\left(-\frac{11}{24} \varepsilon^2 e^R - \frac{3}{8} R\right) +
      3 R \exp\!\left(-\frac{2}{R} e^R + \frac{1}{2} R\right),$$
    and `norm_bellContourJ234_div_bellAsympE_le_of_one_third_le` recovers the constant prefactor $4$
    on $1 / 3 \le \varepsilon < 1 / 2$.
  - At the saddle-point width $\varepsilon = \frac{3}{2} e^{-R / 4}$ chosen in the proof of Theorem
    4.1 (`\label{thm:master}`, line 727), $1 + 1 / \varepsilon \le e^{R / 4}$ is absorbed by the
    super-exponential Gaussian decay $\exp(-\frac{99}{96} e^{R / 2})$, and
    `Papers.arxiv_2408_14182.norm_bellContourJ234_div_bellAsympE_le_opt` establishes the paper's
    claimed bound $\|(J_2 + J_3 + J_4) / E_n\| \le 0.05\, e^{-2 R}$ for all $R \ge 5$ without
    change. Consequently, Theorem 4.1 and all subsequent results hold with
    their exact published constants.

## Source & Attribution

- **Title**: *Explicit bounds for Bell numbers and their ratios*
- **Author(s)**: Jerzy Grunwald, Grzegorz Serafin
- **Copyright**: Copyright © 2025 Jerzy Grunwald, Grzegorz Serafin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14182 (`arXiv:2408.14182v1`); DOI: https://doi.org/10.1016/j.jmaa.2025.129527; Journal of Mathematical Analysis and Applications (Rank #118)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes every definition, lemma, proposition, theorem, corollary, remark, and
finite-index verification from Sections 1–5 and the Appendix of Jerzy Grunwald and Grzegorz
Serafin, *"Explicit bounds for Bell numbers and their ratios"*, `arXiv:2408.14182`
(`Bounds_for_Bell_numbers_-_final.tex`, lines 1–1257; unversioned
source archive corresponding to *Journal of Mathematical Analysis and Applications*, 2025, DOI
`10.1016/j.jmaa.2025.129527`).

All declarations reside inside `namespace Papers.arxiv_2408_14182` and are proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorem axioms and no unproven or conditional hypotheses. Both the analytical saddle-point
regime ($W_0(n + 1) \ge 5$, i.e., $n \ge 742$) and the finite initial index ranges ($1 \le n \le
742$) from the Appendix are verified inside Lean via certified rational enclosures for Dobiński
partial sums and tails, $\pi$, $\exp$, $\ln$, and $W_0$.

## Shared Mathematical Carriers

All results are stated directly on canonical upstream types and functions:

- `Nat.bell : ℕ → ℕ` (`Mathlib.Combinatorics.Enumerative.Bell`) for the Bell numbers $B_n$.
- `Real.lambertW : ℝ → ℝ` (`PaperLib.Analysis.SpecialFunctions.LambertW`) for the principal
  branch $W_0$ of the Lambert $W$ function.
- `Real.upperIncompleteGamma : ℝ → ℝ → ℝ`
  (`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`) for the upper incomplete Gamma
  function $\Gamma(p, x)$ governing Gaussian and polynomial saddle-point moment tails.
- `Stirling.stirlingSeq : ℕ → ℝ` (`Mathlib.Analysis.SpecialFunctions.Stirling`) for explicit
  Stirling factorial bounds.
- `circleIntegral`, `Complex.log`, and `Real.Gamma` (`Mathlib`) for the complex Cauchy saddle-point
  contour analysis.

## Section-to-Module Mapping

| Paper Section / Result | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1–2.2: Bell recurrence, EGF (`eq:egf`), Dobiński (`eq:Dobinski`), $E_n$ (`eq:E_n`), $E_n^*$ (`eq:E_n^*`), Lambert $W$ (`eq:eW=x/W`, `eq:derW`, `eq:aux7`, `eq:Wbounds0`, `eq:omega`, `eq:intW`), Borwein–Chan bound | `Preliminaries.lean` | `bell_succ_eq_sum_range`, `bell_eq_exp_neg_one_mul_tsum`, `tsum_bell_div_factorial`, `bellAsympE`, `bellAsympEStar`, `concaveOn_lambertW`, `lambertW_bounds_log`, `omegaConst_bounds`, `integral_lambertW`, `upperIncompleteGamma_le_rpow_mul_exp_neg_div` |
| Sec. 2.3: Auxiliary function $Q(x)$, sequence $q_n$, Lemma 2.1 (`eq:q0`, `eq:q1`, `eq:q2`) | `SpecialSequence.lean` | `bellAuxQ`, `bellSeqQ`, `five_le_lambertW_nat_add_one_iff`, `bellSeqQ_le_one`, `one_sub_exp_neg_div_twelve_le_bellSeqQ`, `bellSeqQ_add_mul_exp_le_one`, `abs_bellSeqQ_succ_sub_le` |
| Sec. 1, Sec. 4 Lemma 4.4 (`lem:EE`), Sec. 5 Lemma 5.1 (`lem:E/E`): Integral forms (`eq:aux2`), $E_n / E_n^*$ and $E_n / E_{n-1}$ bounds | `AsymptoticForms.lean` | `bellAsympEStar_eq_exp_integral_div`, `bellAsympE_eq_factorial_mul_exp_integral_div`, `bellAsympE_bounds_bellAsympEStar`, `bellAsympE_div_sub_exp_bounds` |
| Sec. 3: Cauchy circle integral (`eq:2`) and contour deformation $B_n = J_1 + J_2 + J_3 + J_4$ (`eq:3`) | `CauchyContour.lean` | `bell_eq_circleIntegral`, `bellContourJ1`..`bellContourJ4`, `bell_eq_add_bellContour`, `re_bellContourJ1_eq_integral`, `norm_bellContourJ2_add_J3_le`, `norm_bellContourJ4_le` |
| Sec. 3: Proposition 3.1 (`prop:J_1`, `prop1`) saddle-point expansion of $J_1 / E_n$ | `SaddlePointJ1Taylor.lean`, `SaddlePointJ1.lean` | `abs_saddleRem_le`, `bellAuxQ_eq_one_add_moments`, `abs_re_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le`, `norm_bellContourJ1_div_bellAsympE_sub_le`, `norm_bellContourJ1_div_bellAsympE_sub_bellSeqQ_le_opt` |
| Sec. 3: Proposition 3.2 (`Fakt2`), Proposition 3.3 (`Fakt1`), Corollary 3.4 (`cor:JJJ`) tail contour bounds | `TailContours.lean` | `norm_bellContourJ2_add_J3_div_bellAsympE_le`, `norm_bellContourJ4_div_bellAsympE_le`, `norm_bellContourJ234_div_bellAsympE_le`, `norm_bellContourJ234_div_bellAsympE_le_opt` |
| Appendix: Certified rational transcendental enclosures and finite-index bounds ($1 \le n \le 742$) | `LambertWCert.lean`, `DobinskiCert.lean`, `FiniteBounds.lean` | `lambertW_nat_bounds`, `dobBounds_spec`, `asympESqBounds_spec`, `asympEStarSqBounds_spec`, `abs_bell_div_bellAsympE_sub_bellSeqQ_le_finite`, `bell_bounds_bellAsympEStar_finite`, `abs_bell_div_pred_sub_exp_lambertW_le_finite` |
| Sec. 4: Theorem 4.1 (`thm:master`), Proposition 4.3 (`prop:main`), Corollary 4.5 (`cor:errorlim`), Theorem 4.6 (`prop:main2`, `eq:mainintro`) | `ExplicitBounds.lean` | `abs_bell_div_bellAsympE_sub_bellSeqQ_le`, `abs_bell_div_bellAsympE_sub_le`, `bell_le_bellAsympE`, `abs_bell_div_bellAsympE_sub_one_le_exp`, `abs_bell_div_bellAsympE_sub_one_le_log_div`, `tendsto_bell_div_bellAsympE_sub_one_mul_div_log`, `tendsto_bell_div_bellAsympEStar_sub_one_mul_div_log`, `bell_bounds_bellAsympEStar` |
| Sec. 4: Proposition 4.7 (`prop:ele`, `eq:expl1`, `eq:expl2`) and Remark 4.8 elementary bounds & root asymptotics | `ElementaryBounds.lean` | `pow_div_exp_mul_log_le_bell`, `bell_le_pow_three_quarters_mul_div_log`, `bell_elementary_bounds`, `bell_le_pow_div_exp_mul_log_mul_one_add`, `eventually_bell_le_pow_mul_div_log`, `tendsto_bell_rpow_inv_div_elementary` |
| Sec. 5: Theorem 5.2 (`thm:B/B`) consecutive Bell number ratio bound | `RatioBounds.lean` | `abs_bell_div_pred_sub_exp_lambertW_le` |
