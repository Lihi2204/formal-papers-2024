# Global-in-Time Energy Stability Analysis for the ETDRK2 Scheme for the Phase Field Crystal Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Global-in-time energy stability analysis for the exponential time differencing Runge-Kutta scheme for the phase field crystal equation*
- **Author(s)**: Xiao Li, Zhonghua Qiao, Cheng Wang, Nan Zheng
- **Copyright**: Copyright © 2024 Xiao Li, Zhonghua Qiao, Cheng Wang, Nan Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06272 (`arXiv:2406.06272v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the complete mathematical content of Xiao Li, Zhonghua Qiao, Cheng Wang, and Nan Zheng, *Global-in-time energy stability analysis for the exponential time differencing Runge--Kutta scheme for the phase field crystal equation* (`arXiv:2406.06272v1`, `draft1.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization models the 3D periodic grid $\mathcal{C}_{\mathrm{per}}$ on $\Omega = (0, L)^3$ via `(ZMod N × ZMod N × ZMod N) → ℝ`, connected to the upstream periodic finite-difference Laplacian (`Matrix.periodicLaplacian`) and cyclic discrete Fourier transform (`ZMod.dft`). Every analytical estimate in the paper—including Appendices A and B, discrete 3D $H_h^2 \hookrightarrow \ell^\infty$ Sobolev embedding, rough single-step $H_h^2$ and $\ell^\infty$ bounds for $\tilde{u}^{n+1}$ and $u^{n+1}$, $\kappa$-selection, global-in-time energy dissipation (**Theorem 3.1**), and refined uniform-in-time $H_h^2$ and $\ell^\infty$ bounds—is proved without `sorry`.

## Module Map

| Module | Source Section | Mathematical Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_06272/PhiFunctions.lean` | Sections 2.1–2.4 | Exponential time differencing basis functions $\phi_0, \phi_1, \phi_2$ (Eq. (2.1)), monotonicity/positivity bounds (Lemma 2.2), and modewise spectral inequalities. |
| `Papers/arxiv_2406_06272/GridOperators.lean` | Section 2.1 | 3D periodic grid, discrete operators $\nabla_h, \nabla_h \cdot, \Delta_h$, inner products, norms, discrete free energy $E_h(u)$, and summation-by-parts identities (Lemma 2.1). |
| `Papers/arxiv_2406_06272/FourierSpectral.lean` | Section 2.3 | 3D DFT/IDFT, Parseval/Plancherel identities, and spectral diagonalization of $\Delta_h$, $\Delta_h^2$, and $\nabla_h$. |
| `Papers/arxiv_2406_06272/SpectralOperators.lean` | Section 2.3 | Exponential semigroup $e^{-\tau L_\kappa}$ and Fourier multiplier operators $G_h, G^{(0)}_h, G^{(1)}_h, G^{(2)}_h, G^{(3)}_h, G^{(4)}_h, G^{(5)}_h$. |
| `Papers/arxiv_2406_06272/SpectralEstimates.lean` | Section 2.4, Appendices A & B | Spectral interpolation, coercivity, contractions (Proposition 2.4), and two-state exponential stability (Proposition 2.5 and Remark 2.6). |
| `Papers/arxiv_2406_06272/DiscreteSobolev.lean` | Section 2.4 | Discrete 3D $H_h^2 \hookrightarrow \ell^\infty$ Sobolev embedding, cubic gradient bound, and discrete Poincaré inequality (Lemma 2.7). |
| `Papers/arxiv_2406_06272/ETDRK2Scheme.lean` | Section 2.2, Section 3 | Stabilized ETDRK2 scheme, two-substage decompositions, mass conservation, free energy coercivity, and single-step energy stability (Lemma 2.3). |
| `Papers/arxiv_2406_06272/IntermediateH2Estimate.lean` | Section 3.1 | $\kappa$-independent *a priori* rough $H_h^2$ and $\ell^\infty$ estimates for $\tilde{u}^{n+1}$ (Eqs. (3.3)–(3.4) and (3.22)–(3.24)). |
| `Papers/arxiv_2406_06272/GlobalEnergyStability.lean` | Sections 3.2–3.4 | Rough $H_h^2$ and $\ell^\infty$ estimates for $u^{n+1}$, $\kappa$ choice, global-in-time energy stability (**Theorem 3.1**), refined global bounds, and non-vacuity witness. |
| `Papers/arxiv_2406_06272.lean` | All sections | Top-level module re-exporting all formalization modules. |

## Source-to-Lean Fidelity Summary

| Source Item | Source Ref. | Lean Declaration | Module | Proof Status | Axiom Status | Fidelity Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Discrete PFC energy functional | Section 2.2 (discrete energy $E_h$) | `energyH` | `GridOperators.lean` | Proved | Standard Lean axioms | Exact discrete $H_h^2$ and quartic free energy functional on $(0, L)^3$. |
| Discrete summation by parts | Lemma 2.1 | `innerH_divH`, `innerH_lapH`, `innerH_lapH2`, `innerH_lapH_lapH2`, `innerH_lapH3_lapH2` | `GridOperators.lean` | Proved | Standard Lean axioms | All five discrete summation-by-parts identities proved on 3D periodic grids. |
| $\phi$-function monotonicity & bounds | Eq. (2.1), Lemma 2.2 | `phi0_strictAnti`, `phi1_strictAntiOn`, `phi2_strictAntiOn`, `phi1_pos`, `phi1_le_one`, `phi2_pos`, `phi2_le_half`, `phiRatio21_pos`, `phiRatio21_le_one` | `PhiFunctions.lean` | Proved | Standard Lean axioms | Monotonicity and sharp upper/lower bounds proved on $[0, \infty)$ via continuous extension at $0$. |
| Stabilized ETDRK2 scheme | Eqs. (2.3)–(2.4) | `nonlinFKappa`, `etdrk2Stage1`, `etdrk2Step`, `etdrk2Seq` | `ETDRK2Scheme.lean` | Proved | Standard Lean axioms | Both equivalent forms (Eq. (2.4a) and `etdrk2Step_eq_expanded`) formalized. |
| Single-step energy stability | Lemma 2.3 | `lem_energy_stab_1` | `ETDRK2Scheme.lean` | Proved | Standard Lean axioms | Unconditional single-step energy dissipation for all $\tau > 0$ when $\kappa \ge (3 M_0^2 - \varepsilon)/2$. |
| Spectral operators $G_h, G^{(0)}_h$–$G^{(5)}_h$ | Section 2.3, Eq. (2.6) | `opGh`, `opGh0`, `opGh1`, `opGh2`, `opGh3`, `opGh4`, `opGh5` | `SpectralOperators.lean` | Proved | Standard Lean axioms | Defined via 3D DFT multipliers; includes summation-by-parts `innerH_opGh_eq`, `innerH_opGh1_eq`. |
| Spectral interpolation & coercivity | Proposition 2.4 (Eqs. (2.7)–(2.12)), Appendix A | `prop1_interp`, `prop1_lap_ge_tau_gh5`, `prop1_coercivity`, `prop1_exp_coercivity`, `prop1_gh0_contraction`, `prop1_gh3_le_gh0`, `prop1_gh3_contraction`, `prop1_gh4_contraction` | `SpectralEstimates.lean` | Proved | Standard Lean axioms | All six inequalities in Proposition 2.4 proved directly in 3D Fourier space. |
| Two-state exponential stability | Proposition 2.5 (Eq. (2.13)), Remark 2.6, Appendix B | `prop2_two_state_bound`, `remark2_1_weaker_bound` | `SpectralEstimates.lean` | Proved | Standard Lean axioms | Proved via exact complex modewise quadratic inequality `prop2_mode_ineq`. |
| Discrete Sobolev & Poincaré bounds | Lemma 2.7 (Eqs. (2.14)–(2.15)) | `lem2_linf_bound`, `lem2_cubic_grad_bound`, `lem2_grad_lap_bound` | `DiscreteSobolev.lean` | Proved | Standard Lean axioms | Proved with explicit $\Omega$-dependent constants $C_2$ and $C_3 = L/4$. |
| Discrete mass conservation | Section 3 (mass conservation) | `meanH_etdrk2Stage1`, `meanH_etdrk2Step`, `meanH_etdrk2Seq` | `ETDRK2Scheme.lean` | Proved | Standard Lean axioms | Proves $\overline{u^n} = \overline{u^0}$ for all $n \ge 0$. |
| Energy coercivity & $\tilde{C}_1$ | Eq. (3.2) | `energyH_coercive_lapH`, `energyBoundC1`, `lapH_norm2H_le_energyBoundC1` | `ETDRK2Scheme.lean` | Proved | Standard Lean axioms | Proves $\|\Delta_h u\|_2 \le 2(E_h(u) + L^3)^{1/2}$ for $\varepsilon \le 1$. |
| Intermediate stage rough $H_h^2, \ell^\infty$ bounds | Eqs. (3.3)–(3.4), (3.22)–(3.24) | `stage1_h2_dissipation`, `stage1_lapH_bound`, `stage1_linf_bound`, `stage1_cubic_grad_bound`, `stage1_diff_dissipation_bound` | `IntermediateH2Estimate.lean` | Proved | Standard Lean axioms | Establishes $\kappa$-independent bounds $\tilde{C}_4, \tilde{C}_5, \tilde{C}_6$ under Eq. (3.21). |
| Full-step rough $H_h^2, \ell^\infty$ bounds | Eqs. (3.28)–(3.45) | `step_lapH_ineq`, `step_rhs1_bound`, `step_rhs2_bound`, `step_lapH_ineq_combined`, `step_lapH_bound`, `step_linf_bound` | `GlobalEnergyStability.lean` | Proved | Standard Lean axioms | Establishes $\kappa$-independent bounds $\tilde{C}_9, \tilde{C}_{10}$ under Eq. (3.44). |
| Global-in-time energy stability | Theorem 3.1 | `thm_energy_stab_2_and_monotone`, `thm_energy_stab_2_step`, `thm_energy_stab_2` | `GlobalEnergyStability.lean` | Proved | Standard Lean axioms | Proves $E_h(u^{n+1}) \le E_h(u^n) \le E_h(u^0)$ for all $n \ge 0$ by induction. |
| Refined global-in-time $H_h^2, \ell^\infty$ bounds | Eq. (3.48) and Section 3.4 | `global_lapH_bound`, `global_linf_bound` | `GlobalEnergyStability.lean` | Proved | Standard Lean axioms | Recovers uniform-in-time bounds $\tilde{C}_1$ and $\tilde{C}_2$ from Theorem 3.1. |
