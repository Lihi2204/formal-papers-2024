# Formalization of `arXiv:2412.14488v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chuan He, *"A stochastic first-order method with multi-extrapolated momentum for highly smooth unconstrained optimization"* (`arXiv:2412.14488v4`).

## Source & Attribution

- **Title**: *A stochastic first-order method with multi-extrapolated momentum for highly smooth unconstrained optimization*
- **Author(s)**: Chuan He
- **Copyright**: Copyright © 2025 Chuan He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.14488 (`arXiv:2412.14488v4`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

- **Carrier generality**: Where the paper works on `ℝ^n` with strictly positive smoothness and variance parameters (`L_1, L_p, σ > 0`), the Lean formalization carries out the full convergence and complexity analysis over any complete, separable real inner product space `E` (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]`) and relaxes `L_1, L_p` to `0 ≤ L_1, L_p` (while preserving `0 < σ` in `IsUnbiasedBoundedVar`).
- **Source version**: Pinned to `arXiv:2412.14488v4` (submitted `2025-04-08`).
- **Formalized results & empirical benchmark plots**: Every mathematical assumption (`asp:basic`, `asp:ave-smt`, `asp:pth-smth`), algorithm (`alg:unf-sfom`), lemma (`lem:pth-desc`, `lem:1-desc`, `lem:3rd-rec`, `lem:p-sol`, `lem:pth-rec`, `lem:series`, `lem:rate-complexity`, `lem:lag-inter`, `lem:ppt-3`, `lem:pth-theta-p`), proposition (`pro:special`), theorem (`thm:3rd-conv`, `cor:rate-3`, `thm:pth-conv`, `cor:rate-p`), and the explicit non-mean-squared-smooth Gaussian stochastic oracle from Section 4 / Appendix A (`apx:ctexp`) is formalized, together with end-to-end instantiations of the `p = 3` and general-`p` complexity theorems on `EuclideanSpace ℝ (Fin 2)` with an i.i.d. standard normal product space. Section 4 (`sec:ne`) also presents MATLAB convergence plots on synthetic sigmoid regression and UCI datasets (`red wine quality`, `white wine quality`, and `real estate valuation`) as experimental benchmark figures.
- **Minor source typographical notes**: In `main.tex` (`arXiv:2412.14488v4`), display `(expect-kappa-p)` writes lowercase `k ≥ ...` in place of `K ≥ ...`, and two intermediate sum displays in the proof of `cor:rate-p` write `∑_{k=1}^{K-1}` before the final inequality restores `∑_{k=0}^{K-1}`. The Lean formalization uses the corrected `K ≥ ...` threshold and `0 ≤ k < K` sums.

## Module Map

| Module | Paper Sections / Labels | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv-2412.14488/Parameters.lean` | §5 (`lem:series`, `upbd:series-ka`, `lem:rate-complexity`, `lem:lag-inter`), §3.2 (`lem:p-sol`) | `sum_Icc_le_integral_of_convexOn`, `sum_Icc_inv_le`, `sum_Icc_rpow_neg_le`, `sum_Icc_rpow_neg_le_of_one_lt`, `rpow_neg_mul_log_le`, `existsUnique_eval_eq_of_injOn`, `eval_eq_lagrange_sum`, `vandermondeWeight`, `vandermondeWeight_spec`, `vandermondeWeight_unique`, `vandermondeWeight_sign`, `sum_vandermondeWeight_eq`, `sum_vandermondeWeight_eq_one_sub_prod` |
| `Papers/arxiv-2412.14488/Schedules.lean` | §3 & §5 (`lem:ppt-3`, `lem:pth-theta-p`) | `eta3`, `gamma3`, `theta3`, `potCoeff3`, `theta3_lss`, `theta3_sum_mem`, `theta3_sq_le`, `potCoeff3_recurrence`, `etaP`, `gammaP`, `thetaP`, `thetaP_explicit`, `potCoeffP`, `thetaP_lss`, `thetaP_sum_mem`, `thetaP_sq_le`, `potCoeffP_recurrence` |
| `Papers/arxiv-2412.14488/Algorithm.lean` | §2 (`asp:basic`, `asp:ave-smt`, `asp:pth-smth`, `lem:pth-desc`), §3 (`alg:unf-sfom`, `lem:1-desc`) | `iteratedGrad`, `norm_grad_sub_taylor_le`, `IsUnbiasedBoundedVar`, `IsMeanSquaredSmooth`, `sfomIter`, `sfomX`, `sfomM`, `sfomZ`, `sfomFiltration`, `sfom_descent_step`, `condExp_comp_indep_ae_eq`, `condExp_oracle_sub_grad_ae_eq`, `condExp_weighted_oracle_noise_sq_ae_le` |
| `Papers/arxiv-2412.14488/DoubleMomentum.lean` | §3.1 & §5.2 (`lem:3rd-rec`, `thm:3rd-conv`, `cor:rate-3`) | `rec3_condExp_sq_le`, `integral_rec3_sq_le`, `pot3`, `integrable_pot3`, `pot3_condExp_descent`, `pot3_integral_descent`, `rate3Const`, `rate3_avg_grad_norm_le`, `rate3_prod_uniform_le`, `rate3_stopping_le`, `rate3_complexity_le`, `rate3_prod_complexity_le` |
| `Papers/arxiv-2412.14488/MultiMomentum.lean` | §3.2 & §5.3 (`lem:pth-rec`, `thm:pth-conv`, `cor:rate-p`) | `recP_condExp_sq_le`, `integral_recP_sq_le`, `potP`, `potP_condExp_descent`, `potP_integral_descent`, `ratePConst`, `rateP_avg_grad_norm_le`, `rateP_prod_uniform_le`, `rateP_stopping_le`, `rateP_complexity_le`, `rateP_prod_complexity_le` |
| `Papers/arxiv-2412.14488/MeanSquaredCounterexample.lean` | §4 & Appendix A (`apx:ctexp`, `pro:special`) | `specialOracle`, `specialOracle_prop`, `counterexampleObj`, `counterexampleOracle`, `counterexampleOracle_isUnbiasedBoundedVar`, `not_isMeanSquaredSmooth_counterexampleOracle`, `iidGaussianMeasure`, `iidGaussianRV`, `counterexample_intendedDomain_sfom`, `exists_intendedDomain_sfom_instance` |
| `Papers/arxiv-2412.14488.lean` | Umbrella & end-to-end witnesses | Re-exports all modules and instantiates `counterexample_rate3_prod_uniform_le`, `counterexample_rate3_prod_complexity_le`, `counterexample_rateP_prod_uniform_le`, and `counterexample_rateP_prod_complexity_le` |
