# Characterization of Finite Shift via Herglotz's Representation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Francisco J. Cruz-Zamorano**, *Characterization of finite shift via Herglotz's representation* (`arXiv:2407.10664v1`, published in *Journal of Mathematical Analysis and Applications*, 2025).

## Source & Attribution

- **Title**: *Characterization of finite shift via Herglotz's representation*
- **Author(s)**: Francisco J. Cruz-Zamorano
- **Copyright**: Copyright © 2025 Francisco J. Cruz-Zamorano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10664 (`arXiv:2407.10664v1`); DOI: https://doi.org/10.1016/j.jmaa.2024.128883; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and mathematical remark in `main.tex` (`arXiv:2407.10664v1`) is formalized in `namespace Papers.arxiv_2407_10664` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture or preprint hypotheses.

Reusable background theory on half-plane iteration, nontangential limits and multipliers at infinity, Nevanlinna–Herglotz representation of parabolic self-maps, hyperbolic step, Pommerenke's step theorem, angular regularity classes $C_A^p(\tau)$, and finite shift is developed in `PaperLib/Dynamics/Complex/HalfPlaneIteration/` and `PaperLib/Dynamics/HolomorphicSemigroup/`, likewise proved under standard Lean axioms.

## Module Structure

- `Papers/arxiv_2407_10664.lean`: Top-level entry module re-exporting all modules of the formalization.
- `Papers/arxiv_2407_10664/ParabolicDynamics.lean`: Preliminaries from Sections 1 and 2 (Denjoy–Wolff theorem on $\mathbb{H}$, nontangential multiplier at $\infty$, Herglotz representation and parabolicity characterization, finite/infinite shift on $\mathbb{H}$ and $\mathbb{D}$, zero/positive hyperbolic step, Pommerenke's theorem, finite shift implies positive hyperbolic step, existence of infinite-shift maps of positive hyperbolic step), together with the Herglotz drift, half-line kernel decompositions, regimes `FiniteShiftHerglotzCaseI` and `FiniteShiftHerglotzCaseII`, reflection symmetries, and quarter-plane tail decay.
- `Papers/arxiv_2407_10664/FirstMomentNecessity.lean`: Subsection 3.1 proof of the first part of Theorem 1.5 ($\int_{\mathbb{R}} \lvert t \rvert \, d\mu(t) < +\infty$ for parabolic maps of finite shift), including orbit horizontal drift asymptotics, the product/series/boundedness equivalence and Tonelli identity of Lemma 3.1 ($\int_{(0,+\infty)} t^2 \, d\mu(t) < +\infty$ when $\Delta > 0$), the $z + \tilde{\beta} + p_1(z) + p_0(z)$ decomposition, $y$-monotonicity of $\mathrm{Re}\, p_1(x + i y)$, the Fatou blowup $\lim_{x \to +\infty} \int_{(-\infty, 0]} \frac{1 + tx}{t - x} \, d\omega(t) = +\infty$, and necessity of Case (i) or Case (ii).
- `Papers/arxiv_2407_10664/HerglotzSufficiency.lean`: Subsections 3.2–3.4 core results, including sufficiency of Cases (i) and (ii) for finite shift, Proposition 3.2 (equivalence of positive hyperbolic step and finite shift under finite first moment), angular regularity $C_A^1(\tau)$ and Proposition 3.5 ($\int_{\mathbb{R}} \lvert t \rvert \, d\mu(t) < +\infty \implies \phi \in C_A^2(\tau)$) together with the counterexample $f(z) = z + i$ to its converse, quarter-plane Cesàro convergence and Vitali/Montel normal-family upgrade for $f^n / n$, and the non-degenerate two-sided Dirac family $\mu = \delta_{-1} + \delta_1$.
- `Papers/arxiv_2407_10664/ConvergenceRate.lean`: Complete Herglotz characterization of finite shift (Theorem 1.5), angular-class characterization of finite shift under positive hyperbolic step (Theorem 3.4), locally uniform convergence of $f^n / n \to \beta - \int_{\mathbb{R}} t \, d\mu(t)$ on $\mathbb{H}$ (Corollary 1.6), Section 4 Cayley identity (Lemma 4.1), exact uniform convergence rates $n \lvert g^n - \tau \rvert \to C$ (Theorem 1.7) and $t \lvert \phi_t - \tau \rvert \to C$ for continuous parabolic semigroups of finite shift (Theorem 4.2) with $C = 2 / \lvert \beta - \int_{\mathbb{R}} t \, d\mu(t) \rvert$ (Remark 4.3), and concrete non-degenerate witnesses.

## Correspondence with `arXiv:2407.10664v1`

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2407_10664`) |
| :--- | :--- |
| Theorem 1.1 & multiplier at $\infty$ | `denjoy_wolff_uhp_theorem`, `nontangential_escape_and_multiplier` |
| Herglotz representation & Theorem 1.2 | `herglotz_uhp_representation`, `herglotz_parameters_unique`, `parabolic_at_inf_iff_herglotz` |
| Definition 1.3, Remark 1.4, & disc shift | `finiteShift_basepoint_indep`, `finiteShift_disc_iff_uhp` |
| Theorem 1.5 | `integrable_abs_of_isFiniteShiftUHP`, `isFiniteShiftUHP_iff_herglotz_cases`, `finiteShift_herglotz_characterization` |
| Corollary 1.6 | `tendstoLocallyUniformlyOn_iterate_div_of_isFiniteShiftUHP`, `tendstoUniformlyOn_iterate_div_of_isFiniteShiftUHP` |
| Theorem 1.7 | `exists_pos_tendstoUniformlyOn_mul_norm_sub_of_isFiniteShiftDiscAt`, `tendstoUniformlyOn_mul_norm_sub_discFiniteShiftRateConstant` |
| Definition 2.1 | `pseudoHyperbolic_step_antitone_and_zero_indep` |
| Theorem 2.2 | `pommerenke_orbit_step_theorem` |
| Theorem 2.3 | `finiteShift_imp_positiveHyperbolicStep` |
| Remark 2.4 | `exists_infiniteShift_and_positiveHyperbolicStep` |
| Lemma 3.1 & Fatou limit (Equation (6)) | `bddAbove_im_iterate_iff_prod_and_summable`, `integrable_tsum_herglotz_and_eq_tsum_im_step`, `integrableOn_sq_Ioi_of_isFiniteShiftUHP_of_pos_step`, `tendsto_integral_herglotzNegMeasure_atTop` |
| Proposition 3.2 | `isPositiveHyperbolicStepUHP_iff_isFiniteShiftUHP_of_integrable_abs` |
| Definition 3.3 | `isAngularClassAt_one_of_nonEllipticDisc` |
| Theorem 3.4 | `isFiniteShiftDiscAt_iff_isAngularClassAt_two` |
| Proposition 3.5 & converse failure | `isAngularClassAt_two_uhpToDiscConj_of_integrable_abs`, `isAngularClassAt_two_of_cayley_conj_integrable_abs`, `exists_isAngularClassAt_two_not_integrable_abs` |
| Lemma 4.1 | `iterate_sub_denjoyWolff_eq_div_cayley` |
| Theorem 4.2 | `exists_pos_tendstoUniformlyOn_mul_norm_sub_of_isFiniteShiftSemigroup`, `tendstoUniformlyOn_mul_norm_sub_semigroup` |
| Remark 4.3 | `discFiniteShiftRateConstant` |

## Formalization Notes

No substantive divergences from the source paper.
