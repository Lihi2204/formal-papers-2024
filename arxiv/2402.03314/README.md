# Formalization of `arXiv:2402.03314v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady, *Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem* (`arXiv:2402.03314v1`), compiled source `AA-ResultsOnFE4CR.tex` (lines 1–1846 through `\end{document}`).

## Formalization Notes

The notes below record the mathematical discrepancies found in the compiled preprint `AA-ResultsOnFE4CR.tex` (Constantin Bacuta, Daniel Hayes, and Tyler O'Grady, *Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*, `arXiv:2402.03314v1`, lines 1–1846 through `\end{document}`), together with compiling counterexamples on canonical spaces and repaired formalizations.

1. **Theorem 3.2 (`th:ap-PG` / `eq:Approx-Disc`, lines 576–610): inner-product hypothesis needed for `‖·‖_{*,h}`.**
   - *Source statement and proof*: Theorem 3.2 states the Petrov–Galerkin quasi-optimality bound `‖u - u_h‖_{*,h} ≤ c₀ (M / m_h) inf_{p_h ∈ M_h} ‖u - p_h‖_{*,h}` assuming only that `‖·‖_{*,h}` is a norm on `Q` equivalent via `‖q‖_* ≤ c₀ ‖q‖_{*,h}`. Its proof invokes the Kato–Szyld identity `‖I - T_h‖ = ‖T_h‖` for the nontrivial idempotent Petrov–Galerkin projector `T_h`, which holds in Hilbert spaces but can fail on general normed spaces.
   - *Counterexample*: `Papers.arxiv_2402_03314.th_ap_PG_counterexample` (`Papers/arxiv-2402.03314/Errata.lean`) takes `V = Q_* = (ℝ², ‖·‖₂)` (`EuclideanSpace ℝ (Fin 2)`), `‖·‖_{*,h} = ‖·‖₁` (`PiLp 1`), `b(v, q) = ⟪v, q⟫_ℝ`, `M_h = span {(1, 0)}`, and `V_h = span {(1, 1)}`. All continuity, continuous inf–sup (`M = m = 1`, `c₀ = 1`), and discrete inf–sup (`m_h = 1 / √2`) hypotheses hold, yet `T_h(y₀, y₁) = (y₀ + y₁, 0)` satisfies `T_h² = T_h`, `‖T_h‖ = 1`, `‖I - T_h‖ = 2 ≠ 1`, and at `u = (0, 1)` with `u_h = (1, 0)`, `‖u - u_h‖₁ = 2 > √2 = c₀ (M / m_h) inf_{p_h ∈ M_h} ‖u - p_h‖₁`.
   - *Repair*: Equipping the discrete norm space `Q_h` with a Hilbert inner product (`[InnerProductSpace ℝ Qh]` in `Papers.arxiv_2402_03314.petrovGalerkin_error_estimate`, or a coercive symmetric continuous bilinear form `aQh` in `Papers.arxiv_2402_03314.petrovGalerkin_error_estimate_of_bilin`, inside `Papers/arxiv-2402.03314/AbstractSPLS.lean`) validates `‖I - T_h‖ = ‖T_h‖`. This inner-product structure is satisfied by every Section 5 discrete norm.

2. **Printed Petrov–Galerkin linear system (`1d-PG-ls`, lines 960–962): extra factor of `h` in the artificial diffusion stiffness coefficient.**
   - *Source statement*: Following (`PG4model-hR`), the matrix system (`1d-PG-ls`) is printed as `((ε / h + 2h / 3) S + C) U = F_{PG}`.
   - *Mathematical discrepancy*: On the uniform mesh of size `h = 1 / n`, `a₀(u_h, φ_j) = h⁻¹ (S U)_j`, so the artificial diffusion term `(2h / 3) a₀(u_h, φ_j)` contributes `(2h / 3) h⁻¹ (S U)_j = (2 / 3) (S U)_j`. The matrix system equivalent to (`PG4model-h`) is therefore `((ε / h + 2 / 3) S + C) U = F_{PG}`, without `h` multiplying `2 / 3`.
   - *Counterexample*: `Papers.arxiv_2402_03314.pg_linearSystem_printed_counterexample` (`Papers/arxiv-2402.03314/Errata.lean`) verifies for `n = 2` (`h = 1 / 2`), `ε = 1`, and `f = 1` that `U_p = 3 / 28` solves the printed system `((ε / h + 2h / 3) S + C) U_p = F_{PG}` while violating (`PG4model-h`).
   - *Repair*: `Papers.arxiv_2402_03314.pgDiscretization_iff_linearSystem` (`Papers/arxiv-2402.03314/UpwindPetrovGalerkin1D.lean`) establishes equivalence between (`PG4model-h`) and `((ε / h + 2 / 3) S + C) U = F_{PG}`.

3. **Streamline diffusion error estimate (`eq:EE-sd`, lines 1023–1025): missing `√ε h ‖u''‖` term for general `ε > 0` (or omitted `-ε u''` residual term).**
   - *Source statement*: Without assuming `ε ≲ h` in Section 4.4 and while defining `F_{SD}(w_h) = (f, w_h + δ_i w'_h)` (omitting the `-ε u''` Galerkin residual contribution), (`eq:EE-sd`) states `‖u - u_h‖_{sd} ≤ c_{sd} h^{3/2} ‖u''‖` with a constant `c_{sd}` independent of `ε`.
   - *Mathematical discrepancy*: With `f = -ε u'' + u'` and `δ = 2h / 3`, testing `F_{SD}` with `δ w'_h` introduces the consistency term `δ ε (u'', w'_h)` of order `√ε h ‖u''‖` in `‖·‖_{sd}`, which dominates `h^{3/2}` when `ε` grows independently of `h`.
   - *Counterexample*: `Papers.arxiv_2402_03314.sd_error_estimate_general_eps_counterexample` (`Papers/arxiv-2402.03314/Errata.lean`) constructs `u(x) = x(1 - x) ∈ H²(0, 1) ∩ H¹₀(0, 1)` on `n = 2` (`h = 1 / 2`) for any candidate `c_{sd}` and shows that for sufficiently large `ε > 0`, `‖u - u_h‖_{sd} > c_{sd} h^{3/2} ‖u''‖`.
   - *Repair*: `Papers.arxiv_2402_03314.sdNorm_sub_le` (`Papers/arxiv-2402.03314/StreamlineDiffusion1D.lean`) proves the sharp general-`ε` bound `‖u - u_h‖_{sd} ≤ ((1 / π + 2 / 3) √ε h + (√(2 / 3) / π + √(3 / 2) / π²) h^{3/2}) ‖u''‖`, and `Papers.arxiv_2402_03314.sdNorm_sub_le_of_le_mul_meshStep` proves the `O(h^{3/2}) ‖u''‖` bound in the convection-dominated regime `ε ≤ κ h`.

4. **Intermediate display prefactor in (`weekN`, line 1158): extra `1 / n` on `∑ ∫_{x_{i-1}}^{x_i} u² dx`.**
   - *Source display*: Line 1158 writes `|u|_{*,h}² ≤ (1 / n) ∑_{i=1}^n ((1 / h) ∫_{x_{i-1}}^{x_i} u dx)² ≤ (1 / n) ∑_{i=1}^n ∫_{x_{i-1}}^{x_i} u² dx = ‖u‖_{L²(0, 1)}²`.
   - *Mathematical discrepancy*: By Cauchy–Schwarz on each subinterval of length `h = 1 / n`, `((1 / h) ∫_{x_{i-1}}^{x_i} u dx)² ≤ (1 / h) ∫_{x_{i-1}}^{x_i} u² dx = n ∫_{x_{i-1}}^{x_i} u² dx`, so multiplying by `1 / n` cancels the `n` and leaves `∑_{i=1}^n ∫_{x_{i-1}}^{x_i} u² dx = ‖u‖_{L²(0, 1)}²` with coefficient `1`, not `1 / n`.
   - *Counterexample*: `Papers.arxiv_2402_03314.weekN_middle_prefactor_counterexample` (`Papers/arxiv-2402.03314/LinearStability1D.lean`) shows on `n = 2` with `u = φ₁ ∈ H¹₀(0, 1)` that both `(1 / 2) ∑ cellMean² ≤ (1 / 2) ∑ ∫ u²` fails (`1 / 4 ≰ 1 / 6`) and `(1 / 2) ∑ ∫ u² ≠ ‖u‖_{L²(0, 1)}²`.
   - *Repair*: `Papers.arxiv_2402_03314.sum_cellMean_sq_le_norm_sq` and `Papers.arxiv_2402_03314.p1OptSeminorm_sq_le_norm_sq` (`Papers/arxiv-2402.03314/LinearStability1D.lean`) prove `|u|_{*,h}² ≤ (1 / n) ∑_{i=1}^n ((1 / h) ∫_{x_{i-1}}^{x_i} u dx)² ≤ ∑_{i=1}^n ∫_{x_{i-1}}^{x_i} u² dx = ‖u‖_{L²(0, 1)}²`.

## Source & Attribution

- **Title**: *Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
- **Author(s)**: Constantin Bacuta, Daniel Hayes, Tyler O'Grady
- **Copyright**: Copyright © 2023 Constantin Bacuta, Daniel Hayes, Tyler O'Grady (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03314 (`arXiv:2402.03314v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Faithfully formalizes all mathematical definitions, constructions, propositions, theorems, corollaries, and proofs across Sections 1–5 and the balanced norm comparison of Section 6.2:
  - Abstract mixed variational well-posedness (`prop:well4mixed`), symmetric saddle-point equivalence (`abstract:variational2`), sharp two-sided SPLS error estimate (`th:sharpEE` / `eq:er4LS`), and Hilbert-norm Petrov–Galerkin quasi-optimality via Kato–Szyld (`th:ap-PG` / `eq:Approx-Disc`).
  - 1D model convection–diffusion problem (`eq:1d-model`, `VF1d`) on canonical Sobolev/Lebesgue spaces `W¹²₀((0, 1))`, `W²²((0, 1))`, and `L²(0, 1)`.
  - Uniform-mesh `C⁰-P¹` discretization (`dVF`, `1d-LS`), simplified `ε = 0` solvability (`∫₀¹ f = 0`), reduced IVPs (`VF1d-reduced`, `VF1d-reduced2`), odd/even parity decoupling (`lin-reduced`, `sys-even`, `sys-odd`, `sys-sol-odd`, `sys-sol-odd-f1`), and even-mesh kernel/solvability conditions.
  - Continuous and discrete SPLS formulations (`SPLS4model2`, `SPLS4model-h`, `SPLS4model-h-R`).
  - Quadratic bubbles (`eq:B-prop`), upwinding Petrov–Galerkin test space (`PG4model`, `PG4model-h`, `eq:upBh`, `eq:upBph`, `eq:bPG`, `PG4model-hR`, `eq:vhwh`, repaired `1d-PG-ls`), and streamline diffusion (`SD4model-h`, `eq:RHS-sd`, `eq:RHS=`, repaired `eq:EE-sd`).
  - Optimal continuous and discrete trial norms (`eq:T-Action`, `eq:T-NormSq`, `eq:COptNorm`, `eq:dotn`, `eq:COptNorm-h`, `eq:PhTu-Norm`, Proposition `relateOptNorms` / `eq:eqNorms` / `eq:eqNorms2` with sharp Wirtinger constant `c_p = 1 / π`, Theorem `th:opt-lin`, repaired `weekN`, `n = 2m` oscillatory zig-zag modes, `(P¹–P²)` SPLS invariance and `H²` convergence rate, upwinding PG optimal norm `propPG` / `eq:PG8Ineq` / `thm:PGError`, Section 6.2 `balancedNorm`, and a joint `H²(0, 1) ∩ H¹₀(0, 1)` non-vacuity witness).
- **Non-theorem exclusions**: Section 4 and Section 6 empirical numerical plots and error tables (`Fig. 1–10`, `fig:LinearvsSPLS`, and `table:Test1`–`table:Test4`) are non-theorem numerical experiments and are not formalized. Four mathematical discrepancies in `arXiv:2402.03314v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Source Coverage |
| --- | --- |
| `Papers/arxiv-2402.03314.lean` | Root umbrella re-exporting all 12 paper modules |
| `Papers/arxiv-2402.03314/AbstractSPLS.lean` | Sections 2–3: mixed operator `B`, well-posedness, saddle-point equivalence, SPLS & PG error estimates |
| `Papers/arxiv-2402.03314/ConvectionDiffusion1D.lean` | Sections 1 & 4: `W¹²₀((0, 1))`/`L²(0, 1)` setup, Friedrichs–Poincaré, `VF1d` well-posedness, mesh spaces |
| `Papers/arxiv-2402.03314/MeshBasis1D.lean` | Section 4: nodal basis `φ_j`, cell slopes, finite-dimensionality, `P¹` `a₀`-orthogonality |
| `Papers/arxiv-2402.03314/InterpWirtinger1D.lean` | Sections 4–5: sharp `c_p = 1 / π` cell Wirtinger bounds, strong–weak equivalence, `P¹` `H²` rates |
| `Papers/arxiv-2402.03314/Discretizations1D.lean` | Sections 4.1–4.2: `P¹` Galerkin system, `ε = 0` parity analysis, continuous/discrete SPLS |
| `Papers/arxiv-2402.03314/QuadraticBubbles1D.lean` | Section 4.3: generic and mesh quadratic bubbles `B_i`, moments, mutual `a₀`-orthogonality |
| `Papers/arxiv-2402.03314/UpwindPetrovGalerkin1D.lean` | Section 4.3: upwinding PG bubble decomposition, `2h / 3` diffusion, norm scaling, repaired `1d-PG-ls` |
| `Papers/arxiv-2402.03314/StreamlineDiffusion1D.lean` | Section 4.4: streamline diffusion system, PG equivalence criterion, repaired general-`ε` & `ε ≤ κ h` bounds |
| `Papers/arxiv-2402.03314/OptimalNorms1D.lean` | Section 5.1: antisymmetric operator `T`, continuous & discrete optimal trial norms, Dirichlet wrappers |
| `Papers/arxiv-2402.03314/LinearStability1D.lean` | Section 5.2: `P_h = I_h`, Proposition 5.1 norm equivalences, Theorem 5.2, repaired `weekN`, zig-zag modes |
| `Papers/arxiv-2402.03314/StabilityRates1D.lean` | Sections 5.3–5.4 & 6.2: `(P¹–P²)` SPLS invariance & rates, PG optimal norm & `thm:PGError`, balanced norm, joint witness |
| `Papers/arxiv-2402.03314/Errata.lean` | Compiling canonical-carrier counterexamples for `th:ap-PG`, printed `1d-PG-ls`, and general-`ε` `eq:EE-sd` |
