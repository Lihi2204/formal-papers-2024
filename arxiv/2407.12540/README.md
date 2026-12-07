# Modified Patankar Linear Multistep Methods for Production–Destruction Systems (`arXiv:2407.12540v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical clarifications, edge-case hypotheses, and typographical slips identified in the compiled LaTeX source `Izzo_Messina_Pezzella_Vecchio.tex` (`arXiv:2407.12540v1`, *Modified Patankar Linear Multistep methods for production-destruction systems*, by Giuseppe Izzo, Eleonora Messina, Mario Pezzella, and Antonia Vecchio) during formalization in Lean 4, together with formal disproofs and amended statements in `Papers.arxiv_2407_12540`.

### 1. Printed 3-Step Method of Zhu et al. (Section 2, line 208)

- **Compiled claim**: At line 208 of `Izzo_Messina_Pezzella_Vecchio.tex`, the 3-step second-order method of Zhu et al. is printed with $\bm{\alpha} = (3/4, 0, 1/4)^{\mathsf{T}}$ and $\bm{\beta} = (0, 3/2, 0)^{\mathsf{T}}$.
- **Note**: With $\bm{\beta} = (0, 3/2, 0)^{\mathsf{T}}$, the $q = 2$ order condition $\sum_{r=1}^3 (r^2 \alpha_r - 2 r \beta_r) = 0$ evaluates to $1^2 \cdot \frac{3}{4} + 3^2 \cdot \frac{1}{4} - 2 \cdot 2 \cdot \frac{3}{2} = -3 \ne 0$, so the printed coefficients are only first-order consistent.
- **Formalization**:
  - Disproof: `Papers.arxiv_2407_12540.not_lmPreConsistent_zhu22Printed_two` (`Papers/arxiv_2407_12540/SchemeProperties.lean`).
  - Repair: `Papers.arxiv_2407_12540.zhu22Repaired` with $\bm{\beta} = (3/2, 0, 0)^{\mathsf{T}}$, verified to satisfy order-2 pre-consistency (`lmPreConsistent_zhu22Repaired`) and the Dahlquist root condition (`satisfiesDahlquistRootCondition_zhu22Repaired`).

### 2. Standing Normalization and Implicit Positivity Hypotheses in Lemmas 2.2 and 2.3 (Section 2)

- **Source context**:
  - Section 2 introduces the standing pre-consistency assumption (2.1), including $\sum_{r=1}^k \alpha_r = 1$, prior to Definition 2.1, and invokes it in the proof of Lemma 2.3.
  - Lemma 2.2 (unconditional positivity) assumes (1.4), (1.5), and positive starting values $\bm{y}^0, \dots, \bm{y}^{k-1} > 0$, relying on the standing normalization (2.1) so that $\bm{\alpha}$ is not identically zero.
  - Lemma 2.3 (unconditional mass conservation) assumes (1.4), (1.5), and equal initial masses $\bm{e}^{\mathsf{T}}\bm{y}^0 = \dots = \bm{e}^{\mathsf{T}}\bm{y}^{k-1} = \eta$, and relies on the standing normalization (2.1) as well as strictly positive starting values $\bm{y}^0, \dots, \bm{y}^{k-1} > 0$ so that the conservativity identity (1.5)—stated only for componentwise positive vectors—applies at every step.
- **Note**:
  - In Lean, `MPLMMethod` stores general weight vectors $\bm{\alpha}, \bm{\beta}$ without baking in (2.1), so the standing normalization (or, for positivity, the weaker non-degeneracy condition $\exists r, \alpha_r > 0$) is stated explicitly as a hypothesis in the formalized lemmas.
  - Lemma 2.3 also explicitly requires positive starting values $\bm{y}^0, \dots, \bm{y}^{k-1} > 0$, because without positivity of the starting vectors the pointwise condition (1.5) on strictly positive states does not prevent mass loss at step $k$.
- **Formalization**:
  - Sharpness witnesses: `Papers.arxiv_2407_12540.exists_alpha_zero_not_mplmIterate_pos`, `Papers.arxiv_2407_12540.exists_sum_alpha_ne_one_not_conservative`, and `Papers.arxiv_2407_12540.exists_nonpos_init_not_conservative` (`Papers/arxiv_2407_12540/SchemeProperties.lean`).
  - Formalized statements: `Papers.arxiv_2407_12540.mplmIterate_pos` (assuming $\exists r, \alpha_r > 0$), `Papers.arxiv_2407_12540.mplmIterate_pos_of_sum_alpha_eq_one`, and `Papers.arxiv_2407_12540.mplmIterate_sum_eq` (assuming $\sum_{r=1}^k \alpha_r = 1$ and positive starting values).

### 3. Unquantified Necessary Consistency Condition and Appendix A System Misprint (Section 3, Theorem 3.2; Appendix A)

- **Compiled claims**:
  - Theorem 3.2 states that if an MPLM-$k$ scheme is consistent of order $p \ge 1$ with a production–destruction system (1.1), then its Patankar weight denominators satisfy (3.2), i.e., $\sigma_i(\bm{y}(t_{n-1}), \dots, \bm{y}(t_{n-k})) = y_i(t_n) + \mathcal{O}(h^p)$.
  - Appendix A, equation (A.1), defines the test system by $P_{j^*}(\bm{y}) = \mu y_{j^*}$ and $D_{i^*}(\bm{y}) = \mu y_{i^*}$.
- **Note**:
  - For a fixed trivial production–destruction system ($P = D = 0$), or in dimension $N = 1$ where every fully conservative system vanishes identically on positive states, constant $\sigma \equiv 1$ yields identically zero local truncation error on every trajectory while failing (3.2) whenever $y_i(t_n) \ne 1$.
  - In Appendix A, equation (A.1), $P_{j^*}(\bm{y}) = \mu y_{j^*}$ with $D_{i^*}(\bm{y}) = \mu y_{i^*}$ violates mass conservation whenever $\mu \ne 0$ and $y_{j^*} \ne y_{i^*}$; the conservative linear transfer system requires $p_{j^* i^*}(\bm{y}) = d_{i^* j^*}(\bm{y}) = \mu y_{i^*}$.
- **Formalization**:
  - Disproofs: `Papers.arxiv_2407_12540.exists_pds_zero_consistent_not_cond_sigma`, `Papers.arxiv_2407_12540.exists_dim_one_all_conservative_consistent_not_cond_sigma`, and `Papers.arxiv_2407_12540.appendixA_literal_not_conservative` (`Papers/arxiv_2407_12540/TransferAndRegularity.lean`).
  - Repairs: `Papers.arxiv_2407_12540.transferPDS` and `Papers.arxiv_2407_12540.necessary_sigma_approx_of_universal_consistency` (quantifying over smooth positive fully conservative production–destruction systems in dimension $N \ge 2$ and concluding (3.2) along the repaired Appendix A transfer trajectories `transferTraj`, together with `Papers.arxiv_2407_12540.sigma_approx_of_prodVec_eq_zero_destVec_pos` for general trajectories with $P_i = 0$ and uniformly positive $D_i$).

### 4. Uniform-in-$h$ Derivative Bounds for $h$-Dependent PWDs in Convergence Analysis (Section 3, Theorem 3.5)

- **Compiled claim**: Theorem 3.5 assumes that the Patankar weight denominators are $C^1$ on $\Omega^k$ and satisfy (3.2), and invokes a uniform Jacobian bound $J$ independent of $h$ in (3.8) when applied to $h$-dependent PWDs in Theorem 3.6.
- **Note**: For an $h$-dependent family of Patankar weight denominators $\sigma^n_h$, $C^1$ regularity at each fixed $h > 0$ together with $\sigma^n_h(\bm{y}(t_{n-1}), \dots, \bm{y}(t_{n-k})) = \bm{y}(t_n) + \mathcal{O}(h^p)$ does not rule out spatial derivatives $\|D\sigma^n_h\|$ blowing up as $h \to 0^+$.
- **Formalization**:
  - Disproof: `Papers.arxiv_2407_12540.exists_oscillating_pwd_unbounded_fderiv` (`Papers/arxiv_2407_12540/Convergence.lean`), constructing $\sigma_h(x) = x_0 (1 + \frac{1}{2} h^p \sin(x_0 / h^{2p}))$ which is positive, $C^\infty$, and satisfies (3.2) of order $p$, while $\|D\sigma_h(1)\| \ge (2 h^p)^{-1} \to \infty$ as $h \to 0^+$.
  - Repairs: `Papers.arxiv_2407_12540.mplmIterate_convergence_of_pwd_family` (`Papers/arxiv_2407_12540/Convergence.lean`), which includes uniform-in-$h$ positivity and $C^1$ bounds on $\Omega^k$, and `Papers.arxiv_2407_12540.sigmaEmbedding_uniform_bounds` (`Papers/arxiv_2407_12540/SigmaEmbedding.lean`), which proves these uniform bounds inductively for the recursive $\sigma$-embedding hierarchy.

### 5. Sign Discrepancy in Interior Semi-Discrete Diffusion Scheme (Section 4.5, equation (4.12))

- **Compiled claim**: Equation (4.12) writes the interior finite-volume semi-discretization of the 1D heterogeneous diffusion equation as
  $$v'_j(t) = \frac{\mathfrak{D}(x_{j+1/2}) v_{j+1}(t) - \bigl(\mathfrak{D}(x_{j+1/2}) - \mathfrak{D}(x_{j-1/2})\bigr) v_j(t) + \mathfrak{D}(x_{j-1/2}) v_{j-1}(t)}{\Delta x^2}.$$
- **Note**: The diagonal coefficient must be $-(\mathfrak{D}(x_{j+1/2}) + \mathfrak{D}(x_{j-1/2}))$, matching the tridiagonal matrix in (4.14). With the printed minus sign, semi-discrete mass conservation (Theorem 4.1) fails whenever $N_x \ge 2$, $\Delta x \ne 0$, and $\mathfrak{D}(\Delta x) \ne 0$.
- **Formalization**:
  - Disproof: `Papers.arxiv_2407_12540.erratum5LiteralRhs` and `Papers.arxiv_2407_12540.erratum5_sign_flip_not_conservative` (`Papers/arxiv_2407_12540/DiffusionPDE.lean`).
  - Repairs: `Papers.arxiv_2407_12540.diffusionMatrix_mulVec_eq_interior_boundary` and `Papers.arxiv_2407_12540.semidiscrete_diffusion_mass_conservation` (`Papers/arxiv_2407_12540/DiffusionPDE.lean`).

## Source & Attribution

- **Title**: *Modified Patankar Linear Multistep methods for production-destruction systems*
- **Author(s)**: Giuseppe Izzo, Eleonora Messina, Mario Pezzella, Antonia Vecchio
- **Copyright**: Copyright © 2024 Giuseppe Izzo, Eleonora Messina, Mario Pezzella, Antonia Vecchio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.12540 (`arXiv:2407.12540v1`); DOI: https://doi.org/10.1007/s10915-025-02804-5; J Sci Comput 102, 87 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas, theorems, numerical benchmark models, and spatial finite-volume conservation results in `Izzo_Messina_Pezzella_Vecchio.tex` (`arXiv:2407.12540v1`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Module Map

- `Papers/arxiv_2407_12540/Defs.lean` — Continuous production–destruction systems (`ProdDestruction`, `IsNonnegPDS`, `IsFullyConservative`, `IsODETrajectory`, `IsPositivePDS`, continuous mass conservation), Modified Patankar Linear Multistep schemes (`MPLMMethod`, `stepMatrix`, `mplmStep`, `mplmIterate`, `localTruncationError`, `deltaLM`), concrete schemes (MPE, Zhu et al., and Table 1 methods up to order 6), recursive $\sigma$-embedding trees (`PWDTree`, `sigmaEmbedding`), and Section 4 benchmark definitions.
- `Papers/arxiv_2407_12540/SchemeProperties.lean` — M-matrix and monotonicity properties of `MPLMMethod.stepMatrix`, unconditional discrete positivity (Lemma 2.2, `mplmIterate_pos`), unconditional discrete linear invariant conservation (Lemma 2.3, `mplmIterate_sum_eq`), hypothesis-sharpness witnesses for Formalization Notes 1–2, and non-negativity, pre-consistency, and Dahlquist root-condition certificates for all concrete methods.
- `Papers/arxiv_2407_12540/Consistency.lean` — Algebraic pre-consistency equivalence with classical linear multistep order (`MPLMMethod.lmPreConsistent_iff_isConsistentOfOrder`), $C^{p+1}$ ODE trajectory smoothness bootstrap (`contDiffOn_odeTrajectory`), $\mathcal{O}(h^{p+1})$ linear multistep local truncation error bound (`norm_deltaLM_le`), and sufficient order-$p$ consistency (Theorem 3.1, `localTruncationError_bound_of_pwd_family` and `localTruncationError_bound_of_sigma`).
- `Papers/arxiv_2407_12540/TransferAndRegularity.lean` — Necessary order-$p$ consistency condition via the conservative linear transfer system (Theorem 3.2 and Appendix A, `necessary_sigma_approx_of_universal_consistency`) with Note 3 disproofs, $C^1$ regularity of Patankar matrix inverses and step maps (Lemma 3.3, `contDiffOn_mplmStep`), Lipschitz-to-`fderivWithin` bridges, and multistep discrete Grönwall bounds (Lemma 3.4, `discrete_gronwall_multistep_prefix` and `discrete_gronwall_multistep`).
- `Papers/arxiv_2407_12540/Convergence.lean` — Global $\mathcal{O}(h^p)$ convergence of MPLM-$k$ methods for $h$-dependent and $h$-independent Patankar weight denominator families (Theorem 3.5, `mplmIterate_convergence_of_pwd_family` and `mplmIterate_convergence_of_sigma`) and the Note 4 unbounded-slope PWD counterexample (`exists_oscillating_pwd_unbounded_fderiv`).
- `Papers/arxiv_2407_12540/SigmaEmbedding.lean` — Recursive $\sigma$-embedding positivity (`sigmaEmbedding_pos`), uniform-in-$h$ lower and $C^1$ derivative bounds (`sigmaEmbedding_uniform_bounds`), $\mathcal{O}(h^p)$ consistency (`sigmaEmbedding_approx`), arbitrary high-order convergence (Theorem 3.6, `mplmIterate_convergence_of_pwdTree`), and concrete convergence corollaries for all Table 1 schemes up to order 6 (`mplmIterate_convergence_mpe` through `mplmIterate_convergence_mplm106`).
- `Papers/arxiv_2407_12540/Benchmarks.lean` — Non-negativity, full conservativity, smoothness, and continuous trajectory positivity for Tests 1–4 (`test1PDS`, `test2PDS`, `brusselatorPDS`, `saceirqdPDS`), closed-form Test 1 trajectories (`test1Traj`) and joint non-vacuity witness (`test1_mplm22_joint_nonvacuity`), Test 2 partial-derivative bound (`test2PDS_fderiv_prod_bound`), and closed-form integral evaluation for the SACEIRQD Italy parameters (`saceirqdItalyParams_lam`, `saceirqdItalyParams_kd`).
- `Papers/arxiv_2407_12540/DiffusionPDE.lean` — Finite-volume spatial semi-discretization of the 1D heterogeneous diffusion equation (Test 5, `diffusionPDS`, `diffusionMatrix`), semi-discrete mass conservation (Theorem 4.1, `semidiscrete_diffusion_mass_conservation`), Note 5 sign-flip disproof (`erratum5_sign_flip_not_conservative`), and end-to-end sixth-order convergence of `mplm106Tree` on `test1PDS` (`test1_mplm106_sixth_order_convergence`).
- `## Formalization Notes` — Detailed documentation of source discrepancies in `arXiv:2407.12540v1` and their Lean 4 counterexamples and amended statements.

## Scope

- All definitions, intermediate lemmas, and main theorems of Sections 1–4 and Appendix A of `arXiv:2407.12540v1` are formalized inside `namespace Papers.arxiv_2407_12540` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical floating-point CPU timings, experimental order tables, and work-precision plots in Section 4 are empirical benchmark measurements rather than mathematical propositions and are outside the formal theorem scope.
