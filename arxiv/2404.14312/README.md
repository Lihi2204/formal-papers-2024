# Structure-Preserving Neural Networks for the Regularized Entropy-Based Closure of the Boltzmann Moment System

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex`
of `arXiv:2404.14312v3`.

### 1. Missing factor `m_0` in the ansatz relation and middle error estimate

- **Source location (`arXiv:2404.14312v3`)**:
  - Section 3.2, Eq. `eq_rel_f_f_tilde` (`main.tex:445`):
    `f^\gamma_u = \exp(-\frac{\gamma}{2} \|(\alpha_u^\gamma)_\#\|^2) \widetilde{f}_u^\gamma`.
  - Section 3.3.1, Theorem 4 (`theo_reg_ansatz_error`), Eq. `eq:ugamma-diffs` (`main.tex:601–602`):
    `\|u^\gamma - u\| \le u_0 \gamma M + (1 - \exp(-\frac{\gamma}{2} M^2)) \|\widetilde{u}^\gamma\|`.
- **Note**: From Theorem 2 (`thm_grad_h`), `g_u^\gamma = \alpha_u^\gamma - \frac{\gamma}{2} [\|(\alpha_u^\gamma)_\#\|^2, 0^\top]^\top`, so taking the inner product with `m(v) = [m_0, m_\#(v)^\top]^\top` introduces a factor `m_0` in the exponent:
  `f_u^\gamma(v) = \exp(-\frac{\gamma}{2} m_0 \|(\alpha_u^\gamma)_\#\|^2) \widetilde{f}_u^\gamma(v)`
  and
  `u^\gamma = \exp(-\frac{\gamma}{2} m_0 \|\beta_{\overline{u}_\#}^\gamma\|^2) \widetilde{u}^\gamma`.
  Notice that Appendix B.7 (`main.tex:1765–1772`) includes `m_0` in the exponent during the proof, whereas Eqs. `eq_rel_f_f_tilde` and `eq:ugamma-diffs` omit it. For normalized spherical harmonics on `𝕊²`, `m_0 = 1/\sqrt{4\pi} < 1`, so omitting `m_0` makes the middle inequality weaker (still valid), although Eq. `eq_rel_f_f_tilde` fails as an equality. Under the paper's general standing assumption that `m_0 > 0` is constant, when `m_0 > 1`, both Eq. `eq_rel_f_f_tilde` and the middle inequality of Eq. `eq:ugamma-diffs` fail.
- **Lean counterexamples**:
  - `Papers.arxiv_2404_14312.counterexample_eq_rel_f_f_tilde` (`Counterexamples.lean`), on `(𝕊², sphereMeasure3)` with constant `m_0 = 4` and linearly independent basis `m(v) = [4, v_0]^\top`.
  - `Papers.arxiv_2404_14312.counterexample_thm4_middle_bound_missing_m0` (`Counterexamples.lean`), on the same carrier.
- **Amended statements**:
  - `Papers.arxiv_2404_14312.gradAnsatz_eq_exp_mul_primalAnsatz` (`MomentError.lean`), restoring `m_0` in the exponent.
  - `Papers.arxiv_2404_14312.norm_gradReconstructedMoment_sub_le_middle` (`MomentError.lean`), proving `\|u^\gamma - u\| \le u_0 \gamma M + (1 - \exp(-\frac{\gamma}{2} M^2 m_0)) \|\widetilde{u}^\gamma\|`.

### 2. Missing factor `1 / m_0` in the outer moment reconstruction error bound

- **Source location (`arXiv:2404.14312v3`)**:
  - Section 3.3.1, Theorem 4 (`theo_reg_ansatz_error`), Eq. `eq:ugamma-diffs` (`main.tex:602`):
    `\|u^\gamma - u\| \le u_0 (\gamma M + (n+1) (\frac{n+1}{|\mathbb{S}^2|})^{1/2} (1 - \exp(-\frac{\gamma}{2} M^2)))`.
  - Appendix B.7 (`main.tex:1780`):
    `\|\widetilde{u}^\gamma / u_0\| \le \frac{(n+1)^{3/2}}{|\mathbb{S}^2|^{1/2}}`.
- **Note**: Since `u_0 = \langle m_0 \widetilde{f}_u^\gamma \rangle = m_0 \langle \widetilde{f}_u^\gamma \rangle`, the integral of the density is `\langle \widetilde{f}_u^\gamma \rangle = u_0 / m_0` rather than `u_0`. Bounding each entry by `\max_i \sup_{v \in \mathbb{S}^2} |m_i(v)| \le C` therefore yields
  `\|\widetilde{u}^\gamma / u_0\| \le \frac{\sqrt{n+1}}{m_0} C \le \frac{n+1}{m_0} C`.
  For `L^2(\mathbb{S}^2)`-orthonormal spherical harmonics with `m_0 = |\mathbb{S}^2|^{-1/2} = (4\pi)^{-1/2}` and `C = ((n+1)/|\mathbb{S}^2|)^{1/2}`, the `|\mathbb{S}^2|^{-1/2}` factors cancel to give the sharper bound `\|\widetilde{u}^\gamma / u_0\| \le \sqrt{n+1}`. When `n + 1 \ge 4` (for example, full 3D `M_N` closures with `N \ge 1`, or 2D `M_N` closures with `N \ge 2`), `\sqrt{4\pi} < 4 \le n + 1`, so the printed outer bound in Eq. `eq:ugamma-diffs` holds despite the omitted `1/m_0`. However, for `n + 1 \le 3` — including the 2D `M_1` orthonormal spherical harmonic basis (`n = 2`, `n + 1 = 3`, `m(v) = (4\pi)^{-1/2} [1, \sqrt{3} v_0, \sqrt{3} v_1]^\top`) — both Eq. `main.tex:1780` and the outer bound in Eq. `eq:ugamma-diffs` fail because `3^{3/2} / \sqrt{4\pi} < 1.5` while `\|\widetilde{u}^\gamma / u_0\|` approaches `2`.
- **Lean counterexample**:
  - `Papers.arxiv_2404_14312.counterexample_thm4_outer_bound_2D_M1` (`Counterexamples.lean`), on `(𝕊², sphereMeasure3)` with the `L^2(\mathbb{S}^2)`-orthonormal 2D `M_1` basis `m1Basis2D` (`n = 2`).
- **Amended statements**:
  - `Papers.arxiv_2404_14312.norm_gradReconstructedMoment_sub_le_repaired_sqrt` and `norm_gradReconstructedMoment_sub_le_repaired` (`MomentError.lean`), restoring `1 / m_0` and `m_0` for general constant `m_0 > 0`.
  - `Papers.arxiv_2404_14312.norm_gradReconstructedMoment_sub_le_sphericalHarmonic` (`MomentError.lean`), establishing the sharp bound `u_0 (\gamma M + \sqrt{n+1}(1 - \exp(-\frac{\gamma}{2} M^2 m_0)))` for orthonormal spherical harmonics on `𝕊²`.
  - `Papers.arxiv_2404_14312.norm_gradReconstructedMoment_sub_le_sphericalHarmonic_printed` (`MomentError.lean`), proving the exact printed bound of Eq. `eq:ugamma-diffs` under the additional condition `4 \le n + 1`.

### 3. Extraneous factor `u_0` in the perspective-extension gradient with respect to `u_\#`

- **Source location (`arXiv:2404.14312v3`)**:
  - Section 4.1, Eq. `eq_alpha_0_approx` (`main.tex:697–698`):
    `\nabla_{u_\#} h^p(u) = u_0 \nabla_w \hat{h}^p(\overline{u}_\#) \equiv u_0 \beta_{\overline{u}_\#}^p`.
- **Note**: Differentiating `h^p(u) = u_0 \hat{h}^p(u_\# / u_0) + (u_0 / m_0) \log u_0` (`eq_extend_approximation`, `main.tex:681`) with respect to `u_\#` cancels the prefactor `u_0` against the chain-rule factor `1 / u_0`:
  `\nabla_{u_\#} h^p(u) = u_0 \cdot u_0^{-1} \nabla_w \hat{h}^p(u_\# / u_0) = \nabla_w \hat{h}^p(\overline{u}_\#) = \beta_{\overline{u}_\#}^p`.
  Note that Algorithm 2 (`assets/algorithms/alg_network_inference_nr.tex:20`) and Theorem 2 + Theorem 3 for `h^\gamma` use the factor-free formula `\beta_{\overline{u}_\#}^p`; the printed Eq. `eq_alpha_0_approx` has an extraneous factor `u_0` (which appears instead when differentiating with respect to the normalized variable `\overline{u}_\# = u_\# / u_0`).
- **Lean counterexample**:
  - `Papers.arxiv_2404_14312.counterexample_eq_alpha_0_approx_extra_u0` (`Counterexamples.lean`), on the strictly convex reduced entropy `\hat{h}^p(w) = \frac{1}{2}\|w\|^2` at `u = [2, 2]^\top`, `m_0 = 1`.
- **Amended statements**:
  - `Papers.arxiv_2404_14312.hasGradientAt_perspectiveEntropy` (`HessianRescaling.lean`) and `Papers.arxiv_2404_14312.frunc_gradient_perspectiveEntropy` (`MomentError.lean`), proving `\nabla_{u_\#} h^p(u) = \nabla_w \hat{h}^p(\overline{u}_\#)`.

## Source & Attribution

- **Title**: *Structure-preserving neural networks for the regularized entropy-based closure of the Boltzmann moment system*
- **Author(s)**: Steffen Schotthöfer, M. Paul Laiu, Martin Frank, Cory D. Hauck
- **Copyright**: Copyright © 2024 Steffen Schotthöfer, M. Paul Laiu, Martin Frank, Cory D. Hauck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.14312 (`arXiv:2404.14312v3`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical theory in Sections 2–4 and
Appendices A–B of `arXiv:2404.14312v3`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or `sorry`s.

- **Formalized scope**: All mathematical definitions (Definitions 1–4), lemmas (Lemmas 1–4),
  theorems (Theorems 1–5), corollaries (Corollary 1), strong duality of the partially regularized
  primal/dual optimization problems, spherical harmonic sup-norm bounds on `𝕊²`, input-convex
  neural network perspective-extension properties, and formal moment-map estimates in Sections 2–4
  and Appendices A–B. Three statement discrepancies in the preprint are documented, accompanied by
  compiling counterexamples on canonical carriers, and repaired in `## Formalization Notes`.
- **Out of scope**: Sections 5–6 describe the finite-volume/Heun numerical solver, neural network
  training runs, and radiation-transport benchmark simulations (line source and hohlraum test
  cases), which are empirical and not formalized here.

## Section-to-Module Mapping

| Source Section / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1–2.3, 3.2, 3.3.1, 4.1 (Defs. 1–4, realizable sets, functionals, `𝕊²` & `[-1, 1]` measures) | [`Defs.lean`](Papers/arxiv_2404_14312/Defs.lean) | `frunc`, `normalizeVec`, `mbEntropy`, `mbDual`, `realizableSet`, `primalObj`, `dualObj`, `thetaMap`, `reducedDualObj`, `psiMap`, `multiplierBall`, `sphereMeasure3`, `slabMeasure` |
| Sec. 2.3 & App. A (Theorem 1, Dirac sequences) | [`SlabDivergence.lean`](Papers/arxiv_2404_14312/SlabDivergence.lean) | `unregEntropy`, `tendsto_mbEntropy_slabDiracSeq`, `tendsto_mbEntropy_slabMultiDiracSeq`, `tendsto_unregEntropy_frontier_slab` |
| Sec. 3.2 & App. B.2–B.4 (Lemmas 1–3, strong duality) | [`DualOptimization.lean`](Papers/arxiv_2404_14312/DualOptimization.lean) | `dualMin_zero_eq_theta`, `reducedDualObj_eq`, `strictConvexOn_reducedDualObj`, `reducedDualMin`, `dualMin`, `partRegEntropy_eq_sInf_primalObj`, `dualMin_normalized_eq_consVec` |
| Sec. 3.2 & App. B.1, B.5–B.6 (Lemma 4, Theorems 2–3, Corollary 1) | [`HessianRescaling.lean`](Papers/arxiv_2404_14312/HessianRescaling.lean) | `conditionNumber_reducedHessian_eq`, `conditionNumber_reducedHessian_le`, `dualMin_eq_normalized_add`, `reducedEntropy_eq_fenchelConjugate`, `hasGradientAt_reducedEntropy`, `partRegEntropy_eq_rescale`, `hasGradientAt_partRegEntropy`, `entropyHessian_posDef`, `strictConvexOn_partRegEntropy` |
| Sec. 3.3.1, 4.1–4.2 & App. B.7 (Theorem 4, ICNN extension, `ψ^γ` bounds) | [`MomentError.lean`](Papers/arxiv_2404_14312/MomentError.lean) | `gradAnsatz_eq_exp_mul_primalAnsatz`, `primalReconstructedMoment_eq_sub`, `norm_primalReconstructedMoment_sub_le`, `norm_gradReconstructedMoment_sub_le_repaired`, `norm_gradReconstructedMoment_sub_le_sphericalHarmonic`, `norm_gradReconstructedMoment_sub_le_sphericalHarmonic_printed`, `strictConvexOn_perspectiveEntropy_ficnn`, `norm_psiMap_zero_sub_le`, `isBounded_image_reducedEntropy_frontier` |
| Sec. 2.1, 3.3.2, 4.1 & App. B.8 (Theorem 5, collision dissipation, hyperbolicity) | [`EntropyHyperbolicity.lean`](Papers/arxiv_2404_14312/EntropyHyperbolicity.lean) | `integral_log_mul_collisionOp_nonpos`, `partReg_entropy_entropyFlux_compat`, `partReg_entropy_dissipation_law`, `partReg_symmetrizable_hyperbolic`, `partReg_sphere3_entropy_dissipation_and_hyperbolic`, `perspective_entropy_dissipation_and_hyperbolic` |
| Non-vacuity witnesses & `## Formalization Notes` counterexamples | [`Counterexamples.lean`](Papers/arxiv_2404_14312/Counterexamples.lean) | `m1Basis3D_joint_witness`, `slabMonomials2_frontier_divergence`, `counterexample_thm4_outer_bound_2D_M1`, `counterexample_eq_rel_f_f_tilde`, `counterexample_thm4_middle_bound_missing_m0`, `counterexample_eq_alpha_0_approx_extra_u0` |
| Umbrella entry point | [`../arxiv-2404.14312.lean`](Papers/arxiv_2404_14312/) | Re-exports all modules above |
