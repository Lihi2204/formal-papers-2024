# Physics-Informed Tailored Finite Point Operator Network for Parametric Interface Problems (`arXiv:2409.10284v1`)

## Formalization Notes

All entries below refer to the compiled LaTeX source of Ting Du, Xianliang Xu, Wang Kong, Ye Li, and Zhongyi Huang, *Physics-Informed Tailored Finite Point Operator Network for Parametric Interface Problems*, `arXiv:2409.10284v1` (submitted 2024-09-16), specifically `anonymous-submission-latex-2025.tex` and `appendix.tex`. Each discrepancy is accompanied by a compiling Lean 4 counterexample on genuine broken Sobolev (`BrokenH2`) and local reconstruction (`localReconstruct1D`, `localReconstruct2D`) carriers in `Papers/arxiv-2409.10284/Errata.lean` and a amended statement in `Papers/arxiv-2409.10284/Stability.lean` or `Papers/arxiv-2409.10284/Convergence.lean`.

### 1. Lemma 1 (Appendix, `appendix.tex:75-90`) — Missing non-negativity hypothesis `c ≥ 0`

- **Note**: Lemma 1 states the a priori broken-$H^2$ stability bound `‖u‖_{2,*} ≤ C (‖f‖_{L^2} + ...)` without assuming `c(x) ≥ 0` on `[a, b]`. Without `c ≥ 0`, the operator `-u'' + c u` can have a nontrivial kernel.
- **Counterexample (`erratum_lemma1_missing_c_nonneg`)**: On `[0, 1]` with `M = 1`, `c(t) = -π^2`, `f = 0`, homogeneous Dirichlet boundary values `u(0) = u(1) = 0`, and zero interior jumps, the eigenfunction `u(t) = sin(π t)` solves `-u'' + c u = 0` with `brokenH2NormSq u > 0`, making any inequality `brokenH2NormSq u ≤ C * 0` impossible.
- **Formalized statement**: `stability_estimate_1d` (`Stability.lean`) assumes `0 ≤ c t ≤ cMax` on `[a, b]`.

### 2. Lemma 1 (Appendix, `appendix.tex:75-90`) — Constant `C` depends on `cMax`

- **Note**: Lemma 1 states that the stability constant `C` depends only on the domain `Ω`, whereas `brokenH2SemiNormSq u` involves `u'' = c u - f` and therefore grows with `cMax^2`.
- **Counterexample (`erratum_lemma1_depends_on_c`)**: On `[0, 1]` with `M = 1`, constant `c(t) = k^2` (`k ≥ 1`), `f = 0`, `u(0) = 0`, `u(1) = 1`, and zero interior jumps, the exact solution `u(t) = sinh(k t) / sinh k` satisfies `-u'' + k^2 u = 0` while `brokenH2NormSq u ≥ k^4 * brokenL2NormSq u → ∞` as `k → ∞` even though the boundary data `0^2 + 1^2 = 1` is fixed.
- **Formalized statement**: `stability_estimate_1d` (`Stability.lean`) tracks the explicit dependence of `C` on `cMax`.

### 3. Lemma 1 (Appendix, `appendix.tex:75-90`) — Constant `C` depends on the cell count `M`

- **Note**: Because the global broken Poincaré constant across `M` cells scales with `M` (`brokenL2NormSq_le_poincare`), the stability constant `C` in Lemma 1 cannot be independent of `M`.
- **Counterexample (`erratum_lemma1_depends_on_M`)**: On `[0, 1]` divided uniformly into `M` cells (`M ≥ 2`) with `c(t) = 1`, `u_j(t) = j - (M - 1) t` on cell `j`, `f_j(t) = u_j(t)`, `[u]|_{x_{i+1}} = 1`, `[u']|_{x_{i+1}} = 0`, and `u(0) = u(1) = 0`, the ratio `brokenH2NormSq u / (‖f‖_{L^2}^2 + ∑ ([u]^2 + [u']^2) + u(0)^2 + u(1)^2)` grows without bound as `M → ∞`.
- **Formalized statement**: `stability_estimate_1d` (`Stability.lean`) fixes the subdivision `x : Fin (M + 1) → ℝ` (hence `M` and minimum cell width) before quantifying over `C`.

### 4. Theorem 1, Eq. (9) (`anonymous-submission-latex-2025.tex:325-334`) — Constant `C` in front of `√(ℒ_C + ℒ_B + ℒ_J)` depends on `h`

- **Note**: Eq. (9) writes `‖u_h - u‖_{2,*} ≤ C h^2 (‖f‖_{L^2} + ‖g_D‖_{∞,Γ} + ‖g_N‖_{∞,Γ}) + C √(ℒ_C + ℒ_B + ℒ_J)` with a single constant `C` stated to be independent of `h` and `M`. When `ℒ_C` or `ℒ_B` is nonzero, the Poincaré constant relating jumps/boundary traces to `‖u_h - u‖_{0,*}` grows as `M = 1/h` increases.
- **Counterexample (`erratum_thm1_depends_on_h`)**: On a uniform `M`-cell mesh of `[0, 1]` (`M = 2 K`, `h = 1 / (2 K)`) with `c = 0` (`p = q = 0` in `localReconstruct1D`), `f ≡ 0`, `uExact = 0`, and `uApprox` piecewise linear with jump `1` across non-interface interior nodes, `lossB = 0`, `lossJ = 0`, and `lossC = 2 K - 2`, while `brokenH1SemiNormSq (uApprox - uExact) = (2 K - 2)^2` (so `brokenH2Norm (uApprox - uExact) ≥ 2 K - 2`). Thus `brokenH2Norm (uApprox - uExact) / √lossC ≥ √(2 K - 2) = √(1 / h - 2) → ∞` as `h → 0`.
- **Formalized statement**: `convergence_pi_tfponet_1d` (`Convergence.lean`) fixes the mesh `x` before quantifying over `C`, and `convergence_pi_tfponet_1d_zero_loss` isolates the `O(h^2)` convergence bound when `ℒ_C + ℒ_B + ℒ_J = 0`.

### 5. Preliminary & Theoretical Results, Eq. (6) (`anonymous-submission-latex-2025.tex:240-265`) — Cellwise constant RHS approximation in 2D fails `O(h^2)` broken-$H^2$ accuracy

- **Note**: Eq. (6) approximates the 2D PDE `-Δ u + c(x, y) u = F(x, y)` on each cell by constant coefficients `(c_0, F_0)`. Replacing a smooth source term `F` by a cellwise constant `F_0` incurs an `O(h)` error in `-Δ u + c_0 u`, so the broken-$H^2$ error `‖u_h - u‖_{2,*}` cannot decay as `O(h^2)`.
- **Counterexample (`erratum_thm1_2d_piecewise_const_fails_O_h2`)**: On the `N × N` uniform square subdivision `Δ_j` of `(0, 1)^2` with `h = 1 / N`, `c_0 = 1`, smooth exact source `F(z) = z_0`, and any `C^2`/`H^2(Δ_j)` solution `u` of `-Δ u + u = z_0` on each cell `Δ_j`, any local basis reconstruction `v = localReconstruct2D 1 (F₀ j) (c₁ j) (c₂ j) (c₃ j) (c₄ j)` satisfies `-Δ v + v = F₀ j`. Hence `F₀ j - z_0 = (v - u) - Δ(v - u)`, giving `∫_{Δ_j} (|e_j z|^2 + ‖D^2 e_j z‖^2) ≥ (1 / 9) ∫_{Δ_j} (F₀ j - z_0)^2 ≥ h^4 / 108` on each cell and `∑_j ∫_{Δ_j} (|e_j z|^2 + ‖D^2 e_j z‖^2) ≥ h^2 / 108` (so the broken-$H^2$ error norm is at least `h / √108`) summed over all `N^2 = 1/h^2` cells.

### 6. Lemma 2 (Appendix, `appendix.tex:183-198`) — Missing strict positivity hypothesis `c ≥ c_0 > 0`

- **Note**: Lemma 2 states an `ε`-uniform stability bound in `‖·‖_{ε,Ω}^*` for `-ε u'' + c u = f` without assuming `c(x) ≥ c_0 > 0`. When `c ≡ 0`, the zero-order reaction term disappears and `‖u‖_{L^2}` scales as `O(1 / ε)`.
- **Counterexample (`erratum_lemma2_missing_c_pos`)**: On `[0, 1]` with `M = 1`, `c ≡ 0`, `f ≡ 1`, `u(0) = u(1) = 0`, and `u(t) = t (1 - t) / (2 ε)`, `-ε u'' + 0 · u = 1` holds identically, while `brokenEpsNormSq ε u ≥ ε * brokenH1SemiNormSq u = 1 / (12 ε) → ∞` as `ε → 0^+` despite `‖f‖_{L^2}^2 = 1`.
- **Formalized statement**: `singular_stability_estimate_1d` (`Stability.lean`) assumes `0 < c₀ ≤ c t ≤ cMax` on `[a, b]`.

### 7. Lemma 2 (Appendix, `appendix.tex:183-198`) — Constant `C` depends on `c_0`, `cMax`, and `M`

- **Note**: Lemma 2 states that `C` depends only on `Ω`, omitting dependence on the reaction coefficient `c` and cell count `M`.
- **Counterexample (`erratum_lemma2_depends_on_c_M`)**: Already at `ε = 1`, the same constructions as in Notes 2 and 3 refute `c`- and `M`-independence of `C`: (i) on `[0, 1]` (`M = 1`) with `c ≡ k^2` (`k ≥ 1`), `f = 0`, and `u(t) = sinh(k t) / sinh k`, `brokenEpsNormSq 1 u ≥ brokenH1SemiNormSq u ≥ k / 4 → ∞` as `k → ∞` despite fixed boundary data `0^2 + 1^2 = 1`; and (ii) on a uniform `M`-cell mesh of `[0, 1]` (`M ≥ 2`) with `c ≡ 1`, `u_j(t) = j - (M - 1) t`, `f_j(t) = u_j(t)`, `[u] = 1`, `[u'] = 0`, and `u(0) = u(1) = 0`, `‖f‖_{L^2}^2 ≤ 1` while `brokenEpsNormSq 1 u ≥ (M - 1)^2`, so `brokenEpsNormSq 1 u / (‖f‖_{L^2}^2 + (M - 1)) → ∞` as `M → ∞`.
- **Formalized statement**: `singular_stability_estimate_1d` (`Stability.lean`) fixes `x`, `c₀ > 0`, and `cMax` and proves `C` is strictly independent of `ε ∈ (0, 1]`.

### 8. Lemma 2 (Appendix, `appendix.tex:183-198`) — Blowup under an `O(1)` flux jump `[ε u']|_{x_{i+1}} = b_i`

- **Note**: Lemma 2 bounds `‖u‖_{ε,Ω}^*` uniformly in `ε` by `C (‖f‖_{L^2} + ∑ (|a_i| + |b_i|) + |p_0| + |q_0|)` where `[ε u']|_{x_{i+1}} = b_i`. Because the fundamental layer solution `exp(-|t - x_{i+1}| / √ε) / (2 √ε)` of `-ε u'' + u = 0` with `[ε u'] = ± 1` has `‖u‖_{ε,Ω}^* = Θ(ε^{-1/4})`, an `O(1)` flux jump produces an `O(ε^{-1/4})` broken-`ε` norm.
- **Counterexample (`erratum_lemma2_not_eps_uniform_flux_jump`)**: On `[0, 1]` with `M = 2`, interface at `x_1 = 1/2`, `c ≡ 1`, `f ≡ 0`, `u(0) = u(1) = 0`, `[u]|_{0.5} = 0`, and `[ε u']|_{0.5} = 1`, the exact hyperbolic-sine layer solution satisfies `brokenEpsNormSq ε u ≥ tanh(1 / (2 √ε)) / (2 √ε) → ∞` as `ε → 0^+`.
- **Formalized statement**: `singular_stability_estimate_1d_homogeneous` (`Stability.lean`) proves the `ε`-uniform bound when interface jumps and boundary values vanish, and `singular_stability_estimate_1d` establishes the sharp `O(ε^{-1/4})` jump-lifting bound `brokenEpsNormSq ε u ≤ C (‖f‖_{L^2}^2 + ε^{-1/2} (∑ ([u]^2 + [ε u']^2) + p_0^2 + q_0^2))`.

### 9. Theorem 2, Eq. (12) (`anonymous-submission-latex-2025.tex:364-373`) — Unscaled derivative jump `[u'] - g_N` in `ℒ_J`

- **Note**: Eq. (12) states an `ε`-uniform broken-`ε`-norm convergence bound using the unscaled jump loss `ℒ_J` (`lossJ`, which penalizes `[u'] - g_N` rather than `[ε u'] - g_N`, cf. Eq. (11)). When `g_D = 0` and `[ε uExact'] = g_N ≠ 0`, `[uExact'] = g_N / ε`, so a function `uApprox` with `[uApprox'] = g_N` achieves `ℒ_J(uApprox) = 0` while `[ε (uApprox - uExact)'] = (ε - 1) g_N = O(1)`.
- **Counterexample (`erratum_thm2_unscaled_flux_jump_blowup`)**: Taking `uExact` as the hyperbolic-sine layer solution of `-ε u'' + u = 0` with `[ε uExact']|_{0.5} = 1` (`g_N = 1`) and `uApprox = ε • uExact`, we have `lossC = 0`, `lossB = 0`, and `lossJ = 0` (`[uApprox']|_{0.5} = 1 = g_N`), whereas `brokenEpsNormSq ε (uApprox - uExact) = (1 - ε)^2 brokenEpsNormSq ε uExact → ∞` as `ε → 0^+`.
- **Formalized statement**: `uniform_convergence_pi_tfponet_1d` (`Convergence.lean`) uses the `ε`-scaled jump losses `singularLossC` and `singularLossJ` (`[ε u'] - g_N`) and establishes `brokenEpsNorm ε (uApprox - uExact) ≤ C h^2 (‖f‖_{L^2} + ε^{-1/4} (‖g_D‖_{∞,Γ} + ‖g_N‖_{∞,Γ})) + C ε^{-1/4} √(ℒ_{C,ε} + ℒ_B + ℒ_{J,ε})` with `C > 0` completely independent of `ε ∈ (0, 1]`.

### 10. Global continuity of `c` and `f` on `[a, b]` in `Stability.lean` and `Convergence.lean`

- **Note**: Eq. (1) and the 1D benchmarks in *Computational Results* allow piecewise-smooth (possibly discontinuous across `Γ`) coefficients and source terms. In `Stability.lean` (`stability_estimate_1d`, `singular_stability_estimate_1d_homogeneous`, `singular_stability_estimate_1d`) and `Convergence.lean` (`convergence_pi_tfponet_1d`, `uniform_convergence_pi_tfponet_1d` and their specializations), the hypotheses are stated with global `ContinuousOn c (Set.Icc a b)` and `ContinuousOn f (Set.Icc a b)` rather than cellwise continuity on each `[x_j, x_{j+1}]`.
- **Scope impact**: This stronger regularity hypothesis excludes piecewise-discontinuous coefficients such as `benchmark1DSingularReaction` and `benchmark1DHighContrastReaction` defined in `Benchmarks.lean`. Consequently, the non-vacuity instantiation `exists_nontrivial_interface_witness` in `Benchmarks.lean` uses the smooth reaction coefficient `benchmarkCoeff t = 1 + t^2` with a discontinuous interface jump `[u]|_{0.5} = 1`.

## Source & Attribution

- **Title**: *Physics-Informed Tailored Finite Point Operator Network for Parametric Interface Problems*
- **Author(s)**: Ting Du, Xianliang Xu, Wang Kong, Ye Li, Zhongyi Huang
- **Copyright**: Copyright © 2024 Ting Du, Xianliang Xu, Wang Kong, Ye Li, Zhongyi Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10284 (`arXiv:2409.10284v1`, submitted 2024-09-16); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical definitions, local basis constructions, energy and trace inequalities, a priori stability estimates, a priori convergence estimates, and Computational Results benchmark specifications of `arXiv:2409.10284v1` (`anonymous-submission-latex-2025.tex` and `appendix.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **1D & 2D Local Tailored Finite Point Basis & Reconstruction (*Preliminary*)**: Exact Airy/exponential/trigonometric local basis functions (Eq. (5)), Wronskian non-vanishing and linear independence, Green's function particular solutions, exact 1D ODE reconstruction (Eq. (4)), and 2D exponential local reconstruction (Eq. (6)).
- **Broken Sobolev Spaces, Losses & Evaluation Metrics (*Preliminary*–*Computational Results*)**: Cellwise $W^{2,2}$ broken Sobolev spaces (`BrokenH2`), endpoint trace and jump operators, broken $H^2$ and $\varepsilon$-norms, coordinate transformations (Eq. (1)), piecewise-linear coefficient interpolation and $O(h^2)$ bounds, 1D FNN coefficient evaluation, unsupervised physics-informed loss functionals (Eq. (7)), and discrete relative $L^2$/$L^\infty$ metrics.
- **1D Stability & Convergence Analysis (*Theoretical Results* & *Appendix: Additional Theoretical Results*)**: Global broken Poincaré inequality, global cellwise integration-by-parts energy identity, linear-cutoff boundary flux bounds, sharp repaired 1D stability estimates (Lemmas 1 and 2 of `appendix.tex`), and sharp repaired 1D broken-$H^2$ and $\varepsilon$-uniform broken-$\varepsilon$-norm convergence theorems (Theorems 1 and 2 of `anonymous-submission-latex-2025.tex`, Eqs. (9) and (12)).
- **Computational Results Benchmarks & Non-Vacuity Witnesses**: Exact coefficient and boundary/jump specifications for the 1D (`1D smooth`, `1D singular`, `1D high-contrast`) and 2D (`2D interface`, `2D singular`) benchmark problems (Eqs. (15) and (16)), together with explicit multi-cell (`M = 2`) instantiations of Theorems 1 and 2.
- **Formalization Notes & Counterexamples**: Formal counterexamples on genuine broken Sobolev and local reconstruction carriers for 9 statement discrepancies in Lemmas 1–2 and Theorems 1–2, plus disclosure of the global continuity hypothesis (see `## Formalization Notes`).

Note on 2D convergence: `arXiv:2409.10284v1` states Theorems 1 and 2 in 1D and does not prove a global 2D broken-$H^2$ convergence theorem; as formalized in `Papers/arxiv-2409.10284/Errata.lean` (`erratum_thm1_2d_piecewise_const_fails_O_h2`), cellwise constant approximation of a smooth source term in Eq. (6) incurs an $\Omega(h)$ broken-$H^2$ error in 2D.

## Module Map

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Preliminary, Methods, Computational Results (Eqs. (1), (7)) | `Papers.arxiv_2409_10284.Defs` | `BrokenH2`, `leftTrace`, `rightTrace`, `interiorJump`, `interiorDerivJump`, `brokenH2Norm`, `brokenEpsNorm`, `coordTransform`, `cellLinearCoeff`, `abs_sub_endpointLinearInterp_le`, `IsOneDimTFPONetArch`, `evalCoeffFNN`, `lossC`, `lossB`, `lossJ`, `totalLoss`, `discreteRelativeL2Error`, `discreteRelativeLinfError` |
| Preliminary (Eqs. (4)–(6)) | `Papers.arxiv_2409_10284.LocalBasis` | `localBasis1`, `localBasis2`, `wronskian_localBasis`, `linearIndependent_localBasis`, `existsUnique_localBasis_of_deriv_deriv_eq_on_Ioo`, `leftFundSol`, `rightFundSol`, `localGreensFn`, `localParticular`, `localReconstruct1D`, `ode_localReconstruct1D`, `exists_wkp_localReconstruct1D`, `eq_localReconstruct1D_of_ode`, `localReconstruct2D`, `laplacian_localReconstruct2D` |
| Appendix: Additional Theoretical Results | `Papers.arxiv_2409_10284.TracePoincare` | `coordTransform_ode_identity`, `leftTrace_sq_le`, `rightTrace_sq_le`, `sqrt_eps_mul_leftTrace_sq_le`, `sqrt_eps_mul_rightTrace_sq_le`, `brokenL2NormSq_le_poincare` |
| Appendix: Additional Theoretical Results | `Papers.arxiv_2409_10284.Energy` | `singular_energy_identity_1d`, `abs_eps_leftDerivTrace_le`, `abs_eps_rightDerivTrace_le`, `brokenH2SemiNormSq_le_of_ode`, `flux_sq_le_of_ode`, `integral_c_cellRep_sq_ge`, `integral_f_mul_cellRep_le` |
| Appendix: Additional Theoretical Results (Lemmas 1–2) | `Papers.arxiv_2409_10284.Stability` | `stability_estimate_1d`, `singular_stability_estimate_1d_homogeneous`, `singular_stability_estimate_1d` |
| Theoretical Results (Eqs. (9), (11), (12)) | `Papers.arxiv_2409_10284.Convergence` | `singularLossC`, `singularLossJ`, `convergence_pi_tfponet_1d`, `convergence_pi_tfponet_1d_zero_loss`, `convergence_pi_tfponet_1d_reconstructed`, `uniform_convergence_pi_tfponet_1d`, `uniform_convergence_pi_tfponet_1d_homogeneous_jumps`, `uniform_convergence_pi_tfponet_1d_zero_loss` |
| Computational Results (Eqs. (15), (16)) | `Papers.arxiv_2409_10284.Benchmarks` | `benchmark1DSmoothReaction_bounds`, `benchmark1DSingularReaction_bounds`, `benchmark1DHighContrastReaction_bounds`, `benchmark2DReaction_bounds`, `exists_nontrivial_interface_witness`, `instantiated_convergence_theorems_benchmark` |
| Theoretical Results & Appendix | `Papers.arxiv_2409_10284.Errata` | `erratum_lemma1_missing_c_nonneg`, `erratum_lemma1_depends_on_c`, `erratum_lemma1_depends_on_M`, `erratum_thm1_depends_on_h`, `erratum_thm1_2d_piecewise_const_fails_O_h2`, `erratum_lemma2_missing_c_pos`, `erratum_lemma2_depends_on_c_M`, `erratum_lemma2_not_eps_uniform_flux_jump`, `erratum_thm2_unscaled_flux_jump_blowup` |
