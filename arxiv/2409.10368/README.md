# On the Tensorization of the Variational Distance (`arXiv:2409.10368`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of Aryeh Kontorovich, *On the tensorization of the variational distance*, `arXiv:2409.10368` (*Electronic Communications in Probability*, 2025, DOI: `10.1214/25-ecp680`), verified under standard Lean axioms.

## Source & Attribution

- **Title**: *On the tensorization of the variational distance*
- **Author(s)**: Aryeh Kontorovich
- **Copyright**: Copyright © 2025 Aryeh Kontorovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10368 (`arXiv:2409.10368v2`); DOI: https://doi.org/10.1214/25-ecp680; *Electronic Communications in Probability*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Conditional Hypotheses

- **Conditional hypotheses**: Zero open-conjecture or external preprint `Prop` hypotheses are assumed. All three theorems, all four lemmas, all background and intermediate comparison bounds (`\label{eq:triv}`, `[Kontorovich 2024]` min-sum bound, and the Section 2.5 hyperbolic inequality), and George Lowther's concave-moment inequality for independent symmetric sums are proved unconditionally under standard Lean axioms.

## Module Structure

All paper-specific declarations reside in `namespace Papers.arxiv_2409_10368`:

- Umbrella module: [`Papers/arxiv_2409_10368.lean`](Papers/arxiv_2409_10368/)
- [`Defs.lean`](Papers/arxiv_2409_10368/Defs.lean): Canonical definitions and norm/algebraic API for `marginalTvSeq` (`EuclideanSpace ℝ ι`), `bernoulliProductMeasure` (`Measure (ι → Fin 2)`), and symmetrized Bernoulli parameters `symmetrizedGamma`, `symmetrizedUpperParam`, `symmetrizedLowerParam` (`unitInterval`).
- [`ElementaryBounds.lean`](Papers/arxiv_2409_10368/ElementaryBounds.lean): Scalar identities and bounds (`\label{eq:uvmin}`, repaired `\label{eq:log2x}` on `[0, 1)` with counterexample `two_mul_le_log_one_add_div_one_sub_counterexample`), monotonicity and concavity of `t ↦ 1 - exp (-t / 2)` on `[0, ∞)`, rational enclosures for `exp (-1 / 2)` and `1 - exp (-1)`, and `(1 - n⁻¹)^n ≤ exp (-1)`.
- [`Preliminaries.lean`](Papers/arxiv_2409_10368/Preliminaries.lean): Trivial `ℓ∞`/`ℓ¹` tensorization bounds, achievability of both trivial bounds, `n`-to-`√n` ratio bounds, finite-sum and product tensorization formulas for `hellingerSq` and `klDiv`, normalized Le Cam Hellinger–TV bounds, shared-carrier counterexample and sharp `Q_min` Csiszár–Talata / reverse-Pinsker repair for `\label{eq:kl}`, unbounded-ratio proofs for `\label{eq:brp}`, Scheffé's finite subset-supremum identity, and coordinatewise Bernoulli data-processing reduction.
- [`Symmetrization.lean`](Papers/arxiv_2409_10368/Symmetrization.lean): Explicit binary symmetrizing Markov kernel `symmetrizedKernel`, coordinate pushforward laws, product Bernoulli symmetrization, and an explicit asymmetric `Fin 2` strict-contraction witness (`exists_nontrivial_symmetrization_witness`).
- [`SymmetricUpperBound.lean`](Papers/arxiv_2409_10368/SymmetricUpperBound.lean): Unconditional proof under standard Lean axioms of the symmetric Bernoulli product TV upper bound, unconditional proofs of the Section 2.5 min-sum exponential lower bound (`bernoulliProduct_symm_sum_min_ge`) and hyperbolic inequality (`one_sub_exp_neg_sum_log_cosh_sub_sqrt_le`), a `Fin 2` non-vacuity witness, and `symmUb_partial_deriv_formula_counterexample` paired with the repaired derivative `hasDerivAt_symmUb_bivariate`.
- [`MainTheorem.lean`](Papers/arxiv_2409_10368/MainTheorem.lean): Universal constant `kontorovichConst` (`> 1798 / 10000` and `2 * kontorovichConst > 3597 / 10000`), Bernoulli and general heterogeneous product TV tensorization lower bounds, two-sided constant-factor `ℓ²` equivalence for symmetric Bernoulli products (`probTvDist_bernoulliProduct_symm_bounds`), universe-polymorphic existential form, and a heterogeneous `Fin 2 × Fin 3` intended-domain witness.
- [`Optimality.lean`](Papers/arxiv_2409_10368/Optimality.lean): Asymmetric vs. symmetric Bernoulli product separation proving the optimal `√n` gap at identical marginal TV vectors `marginalTvSeq`, worst-case `√n` gap for arbitrary `marginalTvSeq`-based lower/upper estimators (`marginalTvSeq_estimator_sqrt_gap`), universal constant `> 63 / 100`, and concrete `n = 4` witness.

Shared reusable `PaperLib` modules:

- [`PaperLib/Probability/Moments/Lowther.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/Lowther.lean): Unconditional proof under standard Lean axioms of Lowther's inequality (`ProbabilityTheory.lowtherConst`, `ProbabilityTheory.inv_lowtherConst_gt`, `ProbabilityTheory.rademacher_concave_sqrt_sum_sq_le`, `ProbabilityTheory.integral_concave_sqrt_sum_sq_le`).
- [`PaperLib/Probability/Coupling/ProductTV.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Coupling/ProductTV.lean): `ProbabilityTheory.probTvDist_comp_le`, `ProbabilityTheory.exists_measurableSet_probTvDist_eq`, `ProbabilityTheory.probTvDist_eq_measureReal_sub_singleton_lt`, `ProbabilityTheory.probTvDist_prod_le`, `ProbabilityTheory.probTvDist_pi_le_min_one_sum`, `ProbabilityTheory.probTvDist_le_probTvDist_pi`, `ProbabilityTheory.probTvDist_pi_comp_le`.
- [`PaperLib/InformationTheory/KullbackLeibler/DivergenceBounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/KullbackLeibler/DivergenceBounds.lean) & [`ProductTotalVariation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/KullbackLeibler/ProductTotalVariation.lean): `InformationTheory.probTvDist_eq_half_sum_abs`, `InformationTheory.probTvDist_eq_one_sub_sum_min`, `InformationTheory.probTvDist_le_sqrt_half_klDiv`, `InformationTheory.hellingerAffinity_eq_sum_sqrt`, `InformationTheory.hellingerSq_le_tvDist`, `InformationTheory.tvDist_sq_le_hellingerSq_mul_four_sub`, `InformationTheory.tvDist_sq_le_four_mul_one_sub_sq_hellingerAffinity`.

## Source-to-Lean Correspondence

| Source label (`ell2tv-arxiv.tex`) | Lean declarations | Module |
| :--- | :--- | :--- |
| `\label{eq:tv-def}` | `InformationTheory.probTvDist_eq_half_sum_abs` | `PaperLib` (`ProductTotalVariation`) |
| `\label{eq:berp}` | `bernoulliProductMeasure`, `bernoulliProductMeasure_real_singleton`, `probTvDist_bernoulliMeasure_fin2` | `Defs` |
| `\label{eq:mtv}` | `marginalTvSeq`, `norm_marginalTvSeq_eq`, `norm_toLp_one_marginalTvSeq`, `marginalTvSeq_bernoulli` | `Defs` |
| `\label{eq:triv}` & tightness | `probTvDist_pi_trivial_bounds`, `probTvDist_pi_trivial_lower_achievable`, `probTvDist_pi_trivial_upper_achievable`, `min_one_norm_toLp_one_le_card_mul_norm_toLp_top`, `norm_toLp_one_le_sqrt_card_mul_norm`, `min_one_norm_toLp_one_le_sqrt_card_mul_min_one_norm`; `ProbabilityTheory.probTvDist_prod_le` | `Preliminaries` & `PaperLib` (`ProductTV`) |
| `\label{thm:main}` | `kontorovichConst`, `kontorovichConst_gt`, `two_mul_kontorovichConst_gt`, `probTvDist_bernoulliProduct_ge`, `probTvDist_bernoulliProduct_symm_bounds`, `probTvDist_pi_ge_kontorovich`, `exists_const_probTvDist_pi_ge`, `exists_nontrivial_kontorovich_witness` | `MainTheorem` |
| `\label{thm:sqrt-opt}` | `probTvDist_bernoulliProduct_zero`, `probTvDist_bernoulliProduct_inv_zero`, `probTvDist_bernoulliProduct_symm_const_bounds`, `bernoulliProduct_sqrt_gap`, `exists_const_bernoulliProduct_sqrt_gap`, `marginalTvSeq_estimator_sqrt_gap`, `exists_bernoulliProduct_sqrt_gap_witness` | `Optimality` |
| `\label{thm:symm-ub}` & Sec. 2.5 | `probTvDist_bernoulliProduct_symm_le`, `probTvDist_bernoulliProduct_symm_le_norm_marginalTvSeq`, `bernoulliProduct_symm_sum_min_ge`, `one_sub_exp_neg_sum_log_cosh_sub_sqrt_le`, `exists_nontrivial_symm_ub_witness`, `symmUb_partial_deriv_formula_counterexample`, `hasDerivAt_symmUb_bivariate` | `SymmetricUpperBound` |
| `\label{eq:H2}` & tensorization | `hellingerSq_eq_sum_sq_sqrt`, `one_sub_half_hellingerSq_pi`, `probTvDist_hellingerSq_bounds` | `Preliminaries` |
| `\label{eq:kl}` & tensorization | `klDiv_pi_eq_sum`, `probTvDist_klDiv_pmin_counterexample`, `toReal_klDiv_le_neg_log_div_one_sub_mul_probTvDist`, `probTvDist_klDiv_qmin_bounds`; `InformationTheory.probTvDist_le_sqrt_half_klDiv` | `Preliminaries` & `PaperLib` (`ProductTotalVariation`) |
| `\label{eq:brp}` | `min_one_norm_toLp_one_le_card_mul_norm_toLp_top`, `hellingerSq_bounds_ratio_unbounded`, `klDiv_qmin_bounds_ratio_unbounded` | `Preliminaries` |
| `\label{eq:scheffe}` | `probTvDist_eq_sup_measureReal_sub_finset`; `InformationTheory.probTvDist_eq_one_sub_sum_min` | `Preliminaries` & `PaperLib` (`ProductTotalVariation`) |
| `\label{lem:data-proc}` | `ProbabilityTheory.probTvDist_comp_le` | `PaperLib` (`ProductTV`) |
| `\label{lem:red-ber}` | `exists_bernoulliProduct_le_pi`, `probTvDist_pi_lower_of_bernoulli` | `Preliminaries` |
| `\label{eq:gpq}` | `symmetrizedGamma`, `symmetrizedUpperParam`, `symmetrizedLowerParam` | `Defs` |
| `\label{eq:M}` | `symmetrizedKernel`, `symmetrizedKernel_real_*_of_lt`, `symmetrizedKernel_comp_{left,right}` | `Symmetrization` |
| `\label{lem:sym}`, `\label{eq:pqhattv}` | `half_abs_sub_le_symmetrizedGamma`, `half_norm_marginalTvSeq_le_symmetrized`, `probTvDist_symmetrized_bernoulliProduct_le`, `symmetrization_bernoulliProduct`, `exists_nontrivial_symmetrization_witness` | `Symmetrization` |
| `\label{eq:uvmin}` | `min_eq_sqrt_mul_exp_abs_log_div` | `ElementaryBounds` |
| `\label{eq:log2x}` (discrepancy + repair) | `two_mul_le_log_one_add_div_one_sub_counterexample`, `two_mul_le_log_one_add_div_one_sub` | `ElementaryBounds` |
| `\label{eq:expx}` | `one_sub_exp_neg_ge_min` | `ElementaryBounds` |
| `\label{lem:lowther}`, `\label{eq:lowether}` | `ProbabilityTheory.lowtherConst`, `ProbabilityTheory.inv_lowtherConst_gt`, `ProbabilityTheory.rademacher_concave_sqrt_sum_sq_le`, `ProbabilityTheory.integral_concave_sqrt_sum_sq_le` | `PaperLib` (`Lowther`) |

## Formalization Notes

1. **Generalization from finite sample spaces to heterogeneous measurable spaces**: While `ell2tv-arxiv.tex` restricts discussion to probability distributions on finite sets indexed by `[n]`, `marginalTvSeq`, `probTvDist_pi_trivial_bounds`, `klDiv_pi_eq_sum`, `exists_bernoulliProduct_le_pi`, `probTvDist_pi_lower_of_bernoulli`, `probTvDist_pi_ge_kontorovich`, and `exists_const_probTvDist_pi_ge` are formalized in full measure-theoretic generality for arbitrary finite index types `[Fintype ι]` and arbitrary measurable spaces `Ω i`.
2. **Reverse Pinsker transcription in `\label{eq:kl}` (`ell2tv-arxiv.tex`, lines 741–762)**:
   - The background display writes $D_{\mathrm{KL}}(P \| Q) / (2 \log P_{\min}) \le d_{\mathrm{TV}}(P, Q)$ with $P_{\min} = \min_{\omega \in \Omega} P(\omega) < 1/2$. When $0 < P_{\min} < 1/2$ and $0 < D_{\mathrm{KL}}(P \| Q) < \infty$, $\log P_{\min} < 0$ makes $D_{\mathrm{KL}}(P \| Q) / (2 \log P_{\min}) < 0$ unusable as a positive lower bound $\mathrm{LB}(P, Q)$ in `\label{eq:brp}`, and even replacing $\log P_{\min}$ by $\log(1 / P_{\min}) > 0$ fails because $D_{\mathrm{KL}}(P \| Q)$ diverges as $Q_{\min} \to 0$ at fixed $P$.
   - **Shared-carrier counterexample & sharp repair** (`Preliminaries.lean`): `probTvDist_klDiv_pmin_counterexample` exhibits $P = \mathrm{Ber}(1/4)$ ($P_{\min} = 1/4 < 1/2$) and $Q = \mathrm{Ber}(1/1000)$ ($Q_{\min} = 1/1000 < 1/2$) on `Fin 2` refuting $(D_{\mathrm{KL}}(P \| Q)).\mathrm{toReal} / (2 \log(1 / P_{\min})) \le d_{\mathrm{TV}}(P, Q)$. Replacing $P_{\min}$ by $Q_{\min} = \min_{\omega \in \Omega} Q(\omega) \in (0, 1/2]$ and $\log Q_{\min}$ by $\log(1 / Q_{\min}) > 0$ (matching the cited Polyanskiy & Wu Theorem 7.10) gives the sharp repaired Csiszár–Talata and two-sided KL–TV bounds `toReal_klDiv_le_neg_log_div_one_sub_mul_probTvDist` and `probTvDist_klDiv_qmin_bounds`, whose upper-to-lower ratio is still proved unbounded in `klDiv_qmin_bounds_ratio_unbounded`.
3. **Omitted upper domain bound in `\label{eq:log2x}` (`ell2tv-arxiv.tex`, lines 1140–1144)**:
   - Section 2.3 displays $\log\frac{1+x}{1-x} \ge 2x$ for $x \ge 0$, omitting $x < 1$. For $x > 1$ (e.g., $x = 2$), $(1 + x) / (1 - x) = -3 < 0 < e^{2x}$, and even $\log|(1 + x)/(1 - x)| = \log 3 < 4 = 2x$ fails (`two_mul_le_log_one_add_div_one_sub_counterexample` in `ElementaryBounds.lean`).
   - **Sharp repair & boundary handling**: `two_mul_le_log_one_add_div_one_sub` proves $2x \le \log\frac{1+x}{1-x}$ on the sharp domain $0 \le x < 1$. In `probTvDist_bernoulliProduct_ge` (`MainTheorem.lean`), when any coordinate attains extreme symmetrized bias $\hat\gamma_i = 1$ ($\{p_i, q_i\} = \{0, 1\}$, `symmetrizedGamma_eq_one_iff`), the single-coordinate marginal lower bound `probTvDist_le_probTvDist_pi` gives $d_{\mathrm{TV}}(\mathrm{Ber}(p), \mathrm{Ber}(q)) = 1 > \mathrm{kontorovichConst}$, so `\label{thm:main}` holds unconditionally for all distributions.
4. **Partial-derivative sign slip and `[Kontorovich 2024]` citation in Section 2.5 (`ell2tv-arxiv.tex`, lines 1445–1536)**:
   - Differentiating the exponential term $\exp(-\sum_{i=1}^2 \log\cosh t_i - \sqrt{t_1^2 + t_2^2})$ of $F(t_1, t_2)$ with respect to $t_1$ yields a minus sign on the first fraction inside the parentheses rather than the displayed plus sign (`symmUb_partial_deriv_formula_counterexample` at $(t_1, t_2) = (1, 1)$ and repaired derivative `hasDerivAt_symmUb_bivariate` in `SymmetricUpperBound.lean`).
   - All claims in Section 2.5 hold unconditionally: `probTvDist_bernoulliProduct_symm_le` proves `\label{thm:symm-ub}` for all $p : \iota \to [0, 1]$ (including boundary values $0$ and $1$) via Hellinger affinity factorization, Le Cam's inequality, and Weierstrass's inequality, while `bernoulliProduct_symm_sum_min_ge` and `one_sub_exp_neg_sum_log_cosh_sub_sqrt_le` prove the cited `[Kontorovich 2024]` min-sum bound and the hyperbolic inequality unconditionally from first principles.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2409_10368'
lake exe axioms --module 'Papers.arxiv_2409_10368'
```
