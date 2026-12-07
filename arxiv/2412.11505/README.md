# Fast Reflected Forward-Backward Algorithm (arXiv:2412.11505)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference source: `fastreflectedfb20251016.tex` (`arXiv:2412.11505`).

1. **Section 1.2, Eq. (1.8) (lines 263–265), used in Theorem 2.9 (lines 941–945)**

   - **Statement in source**: The text asserts the universal comparison
     $$0 \le r_{\mathrm{fix}}(z) \le r_{\mathrm{tan}}(z) \quad \forall z \in \mathcal{H},$$
     where $r_{\mathrm{fix}}(z) = \|z - J_{\gamma M}(z - \gamma F(z))\|$ and $r_{\mathrm{tan}}(z) = \mathrm{dist}(0, M(z) + F(z))$, and cites Eq. (1.8) to deduce $r_{\mathrm{fix}}(z_k) = o(1/k)$ in Theorem 2.9.
   - **Note**: Because $r_{\mathrm{fix}}(z)$ depends on the stepsize $\gamma > 0$ whereas $r_{\mathrm{tan}}(z)$ does not, the unscaled inequality $r_{\mathrm{fix}}(z) \le r_{\mathrm{tan}}(z)$ can fail whenever $\gamma > 1$ (which is permitted under the standing condition $0 < \gamma < \frac{1}{2L}$ whenever $L < \frac{1}{2}$). For example, taking $\mathcal{H} = \mathbb{R}$, $M(z) = \{0\}$, $F(z) = \frac{1}{10} z$ ($L = \frac{1}{10}$), $\gamma = 2 < \frac{1}{2L} = 5$, and $z = 1$ satisfies all standing assumptions of the monotone-inclusion problem and gives $r_{\mathrm{tan}}(1) = \frac{1}{10} < \frac{1}{5} = r_{\mathrm{fix}}(1)$.
   - **Formalized counterexample**: `Papers.arxiv_2412_11505.tanfixres_counterexample_real` in `Papers/arxiv_2412_11505/Preliminaries.lean`.
   - **Formalized statement**: The sharp general inequality for every $\gamma > 0$ and nonempty $M(z)$ is
     $$r_{\mathrm{fix}}(z) \le \gamma \, r_{\mathrm{tan}}(z)$$
     (`Papers.arxiv_2412_11505.fixedPointResidual_le_mul_tangentResidual`), which recovers the unscaled bound $r_{\mathrm{fix}}(z) \le r_{\mathrm{tan}}(z)$ whenever $0 < \gamma \le 1$ (`fixedPointResidual_le_tangentResidual_of_le_one`). Because $\gamma$ is constant along the iteration, $r_{\mathrm{fix}}(z_k) = o(1/k)$ in Theorem 2.9 (`fastRFB_littleO_rates`) still holds for all $\gamma > 0$.

## Source & Attribution

- **Title**: *Fast Reflected Forward-Backward algorithm: achieving fast convergence rates for convex optimization with linear cone constraints*
- **Author(s)**: Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang Zong
- **Copyright**: Copyright © 2025 Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang Zong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11505 (`arXiv:2412.11505v2`); DOI: https://doi.org/10.1007/s10915-025-03103-9; Journal of Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical results in Sections 1.2, 2, 3, and Appendix A of `fastreflectedfb20251016.tex` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1.2 & Appendix A (`Preliminaries.lean`)**: Cesàro-type convergence lemma (`lem_lim_u_k`), quasi-Fejér lemma (`lem_quasi_Fej`), Opial's weak convergence principle (`lem_opial`), quadratic inner-product inequalities (`lem_quad_nonneg`, `lem_quad_nonpos`), tangent and fixed-point residuals (`tangentResidual`, `fixedPointResidual`), sharp comparison `fixedPointResidual_le_mul_tangentResidual`, and `o(1/k)`/`O(1/k)` rate helpers.
- **Section 2 (`Algorithm.lean`, `LyapunovEnergy.lean`, `Lyapunov.lean`, `EnergyBounds.lean`, `Convergence.lean`)**: Fast Reflected Forward-Backward (Fast RFB) algorithm (`FastRFBParams`, `fastRFB_z`, `fastRFB_y`, `fastRFB_w`), dual-inclusion reformulation (Proposition 2.1), Lyapunov energy identities and quasi-Fejér estimates (Lemmas 2.4–2.6), energy convergence, summability, iterate boundedness, and $O(1/k)$ bounds (Proposition 2.7), weak convergence of iterates (Theorem 2.8), and nonergodic $o(1/k)$ convergence rates for discrete velocity, inclusion residual, solution pairing, tangent residual, and fixed-point residual (Theorem 2.9).
- **Section 3 (`PrimalDual.lean`, `ConicOptimization.lean`, `Witnesses.lean`)**: Full splitting primal-dual algorithms and convergence theorems for convex-concave saddle-point problems (Theorem 3.1, `fastSaddle_convergence`), composite convex optimization (Theorem 3.2, `fastComposite_convergence`), and linear-cone-constrained convex optimization with $o(1/k)$ objective, KKT/cone-feasibility residual ($\|v_k - Ax_k + b\|$ with $v_k \in N_{\mathcal{K}^*}(\lambda_k)$), and complementarity rates (Theorem 3.4, `fastConic_convergence`), together with concrete joint non-vacuity witnesses (`Witnesses.lean`).
- **Omitted section**: Section 4 (numerical experiments) is not formalized.

## Module Correspondence

| Source Reference | Lean Module | Key Declarations |
| --- | --- | --- |
| Appendix A (Lemmas A.1–A.4), Sec. 1.2 (Eq. (1.8)) | `Preliminaries.lean` | `lem_lim_u_k`, `lem_quasi_Fej`, `lem_opial`, `lem_quad_nonneg`, `tangentResidual`, `fixedPointResidual`, `fixedPointResidual_le_mul_tangentResidual`, `tanfixres_counterexample_real` |
| Sec. 2 (Algorithm 1, Proposition 2.1, Eqs. (2.6), (2.8)) | `Algorithm.lean` | `FastRFBParams`, `fastRFB_z`, `fastRFB_y`, `fastRFB_w`, `fastRFB_xi`, `fastRFB_scheme_iff`, `fastRFB_v`, `fastRFB_lip_bound`, `fastRFB_diff_z_eq` |
| Sec. 2 (Lemma 2.4, Lemma 2.5(i)) | `LyapunovEnergy.lean` | `fastRFB_u`, `fastRFB_E`, `fastRFB_G`, `fastRFB_R`, `fastRFB_E_sub_eq`, `fastRFB_G_sub_le` |
| Sec. 2 (Lemma 2.5(ii), Lemma 2.6) | `Lyapunov.lean` | `fastRFB_G_lower_bound`, `fastRFB_exists_delta`, `fastRFB_exists_lambda_bounds_and_R_nonpos`, `fastRFB_exists_mu_nonneg` |
| Sec. 2 (Proposition 2.7) | `EnergyBounds.lean` | `fastRFB_tendsto_E_and_G`, `fastRFB_summable_inner_and_steps`, `fastRFB_explicit_bounds_at`, `fastRFB_bounded_and_bigO_rates` |
| Sec. 2 (Theorems 2.8–2.9) | `Convergence.lean` | `fastRFB_tendsto_toWeakSpace`, `fastRFB_littleO_rates`, `fastRFB_convergence_witness_real` |
| Sec. 3.1–3.2 (Theorems 3.1–3.2) | `PrimalDual.lean` | `prodSubdiff`, `saddleGradOp`, `IsSaddlePoint`, `fastSaddle_convergence`, `IsCompositeKKT`, `fastComposite_convergence` |
| Sec. 3.3 (Algorithm 4, Theorem 3.4) | `ConicOptimization.lean` | `conicLagrangian`, `IsConicKKT`, `isConicKKT_iff_isSaddlePoint`, `fastConic_convergence` |
| Sec. 3 non-vacuity witnesses | `Witnesses.lean` | `fastSaddle_convergence_witness_real`, `fastComposite_convergence_witness_real`, `fastConic_convergence_witness_fin2` |
