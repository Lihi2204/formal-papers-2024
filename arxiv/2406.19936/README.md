# Deep Learning of Multivariate Extremes via a Geometric Representation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results, estimator constructions, diagnostic identities,
and benchmark copula gauge functions of `arXiv:2406.19936v2`.

## Formalization Notes

The notes below record one mathematical statement discrepancy encountered while formalizing
Callum J. R. Murphy-Barltrop, Reetam Majumder, and Jordan Richards, *Deep Learning of Multivariate
Extremes via a Geometric Representation* (`arXiv:2406.19936v2`, `main_JASA.tex`).

### 1. Proposition 2.6 (`prop:wads_tawn_exp_laplace`)

- **Source location**: `main_JASA.tex`, Proposition 2.6
  (lines 264–269) and Appendix B.5 (`proof:prop:wads_tawn_exp_laplace`, lines 719–734) in
  `arXiv:2406.19936v2`.
- **Statement in source**: Given $w \in \mathcal{S}_+^{d-1}$ with $w_i > 0$ for all $i$ (or in the
  positive orthant), assuming the Wadsworth–Tawn representation
  $\Pr(\min_i X_{E,i}/w_i > u) \sim L(e^u; w) e^{-\lambda(w) u}$ holds on standard exponential
  margins $X_E$, Proposition 2.6 asserts that on standard Laplace margins
  $X_i = t_{\mathrm{EL}}(X_{E,i})$ one has
  $\Pr(\min_i X_i / w_i > u) \sim L(e^u; w) e^{-\lambda(w) u}$ as $u \to \infty$.
- **Mathematical note**: For $w_i u > \log 2$, the marginal transformation satisfies
  $X_{E,i} > w_i u \iff X_i > w_i u - \log 2$, so
  $\Pr(\min_i X_{E,i}/w_i > u) = \Pr(X_i > w_i u - \log 2 \text{ for all } i)$.
  In Appendix B.5 (line 726), this probability is equated asymptotically with
  $\Pr(X_i > w_i u \text{ for all } i)$. However, shifting every coordinate by $\log 2$ translates
  $u$ along the ray $w$ only when $w_1 = \dots = w_d$ (and even on the main diagonal it multiplies
  the joint survival probability by $2^{-d}$ rather than $1$). Off the main diagonal, shifting by
  the fixed vector $(\log 2, \dots, \log 2)$ moves across distinct angular rays, so regular
  variation along each single ray $w$ does not force the ratio
  $\Pr(X_i > w_i u \;\forall i) / \Pr(X_i > w_i u - \log 2 \;\forall i)$ to converge as
  $u \to \infty$.
- **Formalized counterexamples (`Papers/arxiv-2406.19936/ErrataCounterexamples.lean`)**:
  1. `Papers.arxiv_2406_19936.prop_2_6_counterexample_iid_exp`: For independent standard
     exponential coordinates $X_E \sim \mathrm{Exp}(1)^2$ with Laplace transform $X$, every
     standing assumption holds (`Exp(1)` and `Laplace(0, 1)` marginals, continuous joint Laplace
     density satisfying `HasGaugeConvergence` to `l1Gauge`, and `HasAngularDependence` with
     $\lambda(w) = w_0 + w_1$ and $L(\cdot; w) \equiv 1$), yet at $w = (2^{-1/2}, 2^{-1/2})$ the
     ratio $\Pr(\min_i X_i/w_i > u) / (L(e^u; w) e^{-\lambda(w) u})$ equals $1/4 \ne 1$ for all
     $u \ge 0$.
  2. `Papers.arxiv_2406_19936.prop_2_6_counterexample_double_tent`: Constructs a continuous,
     strictly positive bivariate joint density $f_2$ on $\mathbb{R}^2$ whose coordinate marginals
     are exact $\mathrm{Laplace}(0, 1)$ laws (and whose inverse-transformed vector $X_{E,2}$ has
     exact $\mathrm{Exp}(1)$ marginals), with full-sphere `HasGaugeConvergence` to `l1Gauge` and
     exact `HasAngularDependence` for $X_{E,2}$ along every $w' \in \mathcal{S}_+^1$ (with
     $L(\cdot; w') \equiv 1$), yet at $w^* = (3/5, 4/5)$ no slowly varying function $L'$ and
     exponent $\lambda'$ satisfy $\Pr(\min_i X_{2,i}/w_i^* > u) \sim L'(e^u) e^{-\lambda' u}$.
- **Formalized amended statements (`Papers/arxiv-2406.19936/ExtendedADF.lean`)**:
  - `Papers.arxiv_2406_19936.prop_wads_tawn_exp_laplace_sandwich` and
    `Papers.arxiv_2406_19936.prop_wads_tawn_exp_laplace_log_tendsto`: unconditional ray-shift
    sandwich inequalities and logarithmic convergence
    $-\log \Pr(\min_i X_i/w_i > u) / u \to \lambda(w)$ for all $w \in \mathcal{S}_+^{d-1}$ with
    strictly positive coordinates.
  - `Papers.arxiv_2406_19936.prop_wads_tawn_exp_laplace_diagonal`: exact Wadsworth–Tawn
    representation on the main diagonal $w_i = d^{-1/2}$ with slowly varying prefactor
    $L_{\mathrm{Lap}}(t) = e^{-\sqrt{d}\log 2\,\lambda(w)} L(e^{-\sqrt{d}\log 2} t; w)$.
  - `Papers.arxiv_2406_19936.prop_wads_tawn_exp_laplace_iff_rayShift`: exact necessary and
    sufficient condition (existence of a slowly varying asymptotic ratio between the shifted and
    unshifted exponential-margin orthant probabilities) for the full slowly-varying Laplace-margin
    representation at an arbitrary positive angle $w$.
  - Downstream Proposition 2.7 (`prop_extended_ADF`) cannot be derived from exponential-margin
    angular dependence alone due to the Proposition 2.6 off-diagonal counterexample; accordingly,
    `prop_extended_ADF` strengthens the hypothesis from exponential-margin to Laplace-margin
    orthant angular dependence (`HasAngularDependence` on each reflected vector `signScale hc ∘ X`),
    while `prop_extended_ADF_of_exp_diagonal` restricts to `d = 1` and
    `prop_extended_ADF_of_exp_rayShift` adds the ray-shift slow-variation hypothesis `hshift`.
    Proposition 2.8 (`prop_extended_ADF_boundary_link`) and Corollary 2.3 (`corol_gauge_adf_bound`)
    are proved directly from `HasExtendedADF` without loss of strength.

## Source & Attribution

- **Title**: *Deep Learning of Multivariate Extremes via a Geometric Representation*
- **Author(s)**: Callum J. R. Murphy-Barltrop, Reetam Majumder, Jordan Richards
- **Copyright**: Copyright © 2024 Callum J. R. Murphy-Barltrop, Reetam Majumder, Jordan Richards (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.19936 (`arXiv:2406.19936v2`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Source version**: `arXiv:2406.19936v2` (`main_JASA.tex`).
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved conjecture hypotheses.
- **Formalized content**: Covers all mathematical definitions, propositions, lemmas, corollaries, remarks, neural architecture / loss definitions, goodness-of-fit probability integral transforms, return-level set calibrations, and parametric copula gauge functions across Section 2 (2.1–2.4), Section 3 (3.1–3.5), Section 4.2, Appendix A (A.1–A.2), and Appendix B (B.1–B.9), together with reusable geometric extreme-value background in `PaperLib/Probability/ExtremeValue/AngularDependence.lean`.
- **Empirical / numerical scope**: Numerical Monte Carlo simulation tables and meteorological case-study data analyses in Sections 4.1, 4.3, and 5 are empirical experiments outside formal theorem scope.
- **Notational normalizations & formalization notes**: Routine typographical conventions in Section 3.3 (normalizing the regularized upper incomplete Gamma function as $Q(\alpha, z) = \Gamma(\alpha, z)/\Gamma(\alpha)$) and Section 4.2 (writing the Gaussian copula gauge quadratic form on signed square-root coordinates $\mathrm{sign}(x_i)\lvert x_i\rvert^{1/2}$ so positive $1$-homogeneity holds) are formalized in their standard mathematical form. A statement discrepancy in Proposition 2.6 (`prop:wads_tawn_exp_laplace`) is documented with counterexamples and sharp amended forms in `## Formalization Notes`, `ErrataCounterexamples.lean`, and `ExtendedADF.lean`.

## Module & Section Correspondence

| Source section (`main_JASA.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Background: exponential–Laplace PIT, gauge limit sets, Nolde–Wadsworth Proposition 3.3 | `PaperLib/Probability/ExtremeValue/AngularDependence.lean` | `ProbabilityTheory.expToLaplace`, `ProbabilityTheory.HasGaugeConvergence`, `ProbabilityTheory.HasPosGaugeConvergence`, `ProbabilityTheory.HasAngularDependence`, `ProbabilityTheory.rayScaleCoeff_inv_eq_csInf`, `ProbabilityTheory.angularDependence_eq_linftyNorm_mul_inv_rayScale` |
| Secs. 2.1–2.2, Prop. 2.1, Remark 1, App. B.1 | `Papers/arxiv-2406.19936/AngularRadial.lean` | `radialAngularEquiv`, `bijective_radialAngular`, `unitLevelSet_eq_radial`, `density_exp_laplace_eq`, `prop_gauge_exp_laplace`, `remark_gauge_exp_laplace_unitLevelSet`, `remark_exp_adf_transfers_to_laplace_gauge` |
| Sec. 2.3, Props. 2.2–2.4, Lemma 2.1, Cors. 2.1–2.2, Remark 2, App. B.2–B.4 | `Papers/arxiv-2406.19936/RescaledGauge.lean` | `prop_g_lowerbound`, `prop_limit_set_properties`, `starBodyOfRadial`, `lem_kappa_bijective`, `prop_rescaling`, `tildeG`, `corol_rescaled_gauge_estimate`, `corol_all_properties`, `remark_rescaled_boundary_valid` |
| Sec. 2.4, Props. 2.5–2.8, Cor. 2.3, Remarks 3–4, App. B.5–B.8 | `Papers/arxiv-2406.19936/ExtendedADF.lean` | `prop_trans_gauge`, `remark_trans_gauge_orthants`, `prop_wads_tawn_exp_laplace_sandwich`, `prop_wads_tawn_exp_laplace_log_tendsto`, `prop_wads_tawn_exp_laplace_diagonal`, `prop_wads_tawn_exp_laplace_iff_rayShift`, `HasExtendedADF`, `prop_extended_ADF`, `remark_extended_ADF_axis_discont`, `prop_extended_ADF_boundary_link`, `corol_gauge_adf_bound` |
| Secs. 3.1–3.5, Sec. 4.2, App. A.1–A.2, App. B.9 | `Papers/arxiv-2406.19936/DeepGaugeInference.lean` | `mkDeepGaugeMLP`, `deepRadialThreshold`, `deepRescaledGauge_valid`, `tiltedLoss_nonneg`, `truncGammaMeasure_eq_cond`, `truncGammaNLL_eq_neg_log_truncGammaPDF`, `empExtendedADF`, `jointTailProb_cond_factorization`, `hasLaw_truncGammaPIT`, `tendsto_extADFScaledExcess_tail`, `measureReal_Iic_returnLevelRadius`, `bivariateSlice_subset_unitSquare`, `gaussianCopulaGauge`, `studentTCopulaGauge`, `mcGaugeISE` |
| Prop. 2.1 / Remark 1 witness & Prop. 2.6 counterexamples | `Papers/arxiv-2406.19936/ErrataCounterexamples.lean` | `prop_2_1_and_remark_1_witness_iid_exp`, `prop_2_6_counterexample_iid_exp`, `prop_2_6_counterexample_double_tent` |
