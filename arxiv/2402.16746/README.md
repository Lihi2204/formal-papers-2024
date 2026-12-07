# Asymptotic-Preserving and Energy-Stable DLRA for Thermal Radiative Transfer Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Chinmay Patwardhan, Martin Frank, and Jonas Kusch,
*"Asymptotic-preserving and energy stable dynamical low-rank approximation for thermal radiative
transfer equations"* (`arXiv:2402.16746v1`, submitted 2024-02-26, DOI
[10.1137/24M1646303](https://doi.org/10.1137/24M1646303)).

## Source & Attribution

- **Title**: *Asymptotic-preserving and energy stable dynamical low-rank approximation for thermal radiative transfer equations*
- **Author(s)**: Chinmay Patwardhan, Martin Frank, Jonas Kusch
- **Copyright**: Copyright © 2024 Chinmay Patwardhan, Martin Frank, Jonas Kusch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.16746v1 (`arXiv:2402.16746v1`); DOI: https://doi.org/10.1137/24M1646303
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & axioms**: Every declaration lives strictly inside `namespace Papers.arxiv_2402_16746`
  and is proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`) using canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`
  (orthonormal Legendre/Jacobi polynomials, Gauss–Legendre quadrature, orthonormal columns,
  low-rank tangent-space projections, thin QR factorizations, compact SVD, and Leibniz
  differentiation under the integral sign).
- **Mathematical scope**: Formalizes all continuous models, semi-discrete and fully discrete
  schemes, asymptotic-preserving diffusion limits, CFL energy-stability theorems, mass
  conservation laws, and supporting staggered-grid/quadrature lemmas in Sections 2–4 and
  Appendices A–B of the paper (Theorems 1–7, Lemmas 1–6, and Property 1, plus supporting
  equations and remarks), together with non-degenerate intended-domain joint witnesses and
  formal counterexamples to source discrepancies. Section 5 (numerical experiments and plots)
  lies outside the formal theorem scope, though its discrete mass functional
  `totalDiscreteMass` and CFL selection criteria `SatisfiesCFL` / `satisfiesCFL_of_le` /
  `satisfiesCFL_of_uniform_bound` are formally verified.
- **Source discrepancies**: Ten source statement and proof discrepancies identified during
  formalization—including `Ψ` placement in `δ⁰`, the missing absorption term `-L G_σ` in the
  continuous modal BUG L-step (Section 4.1), the omitted `Ψ` in Theorem 3, the rank `r ≥ 2`
  singularity of `S_Lᵀ (X₀ᵀ diag(σ^a) X₀)`, the Section 4.2 transpose/overwrite/normalization/threshold
  typos, the singularity of `Ŝ^{rem}` at `ε = 0` in Lemma 1 and Theorem 6, and the Appendix A
  typos—are documented with formal Lean counterexamples and proved repairs in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [../arxiv_2402_16746.lean](Papers/arxiv_2402_16746/) | Umbrella module re-exporting all seven submodules |
| [PnQuadrature.lean](Papers/arxiv_2402_16746/PnQuadrature.lean) | Orthonormal Legendre basis `P_k`, Gauss–Legendre quadrature `T_f`, `T`, `A_f`, `A`, `A⁺`/`A⁻`/`|A|`, uniform `β_N ≤ 4 π` bound, and repaired `P_N` preservation (Lemma 4) |
| [StaggeredGrid.lean](Papers/arxiv_2402_16746/StaggeredGrid.lean) | Periodic and zero-boundary staggered difference operators, discrete `L²` norms, Property 1, Lemma 2, Lemma 3, Lemma 5, repaired Lemma 6, and Appendix A counterexamples |
| [ContinuousModels.lean](Papers/arxiv_2402_16746/ContinuousModels.lean) | Continuous TRT equations (Eq. (2.1)), Rosseland limit (Eq. (2.2)), bidirectional macro-micro equivalence (Eq. (2.4)), modal `P_N` system (Eq. (2.6)), DLRA tangent space, Koch–Lubich ODEs, and BUG tangent invariance |
| [ModalEnergyStability.lean](Papers/arxiv_2402_16746/ModalEnergyStability.lean) | Fully discrete nonlinear/linear modal macro-micro schemes (Eqs. (3.1), (3.3)), Theorem 1, Theorem 2, CFL condition (Eq. (3.4)), discrete mass conservation, and `Ψ`-placement counterexample |
| [FixedRankBUG.lean](Papers/arxiv_2402_16746/FixedRankBUG.lean) | Fixed-rank modal BUG scheme (Eqs. (4.2)–(4.6)), rank `r ≥ 2` obstruction and unconditional Theorem 3, Theorem 4, and local/global mass conservation (Theorem 5, Eq. (4.16a)) |
| [AugmentedBUG.lean](Papers/arxiv_2402_16746/AugmentedBUG.lean) | Modified rank-adaptive augmented BUG integrator (Eqs. (4.17)–(4.21)), Lemma 1 (with explicit invertibility), unconditional Theorem 6 via Parseval, and Theorem 7 |
| [Witnesses.lean](Papers/arxiv_2402_16746/Witnesses.lean) | Non-degenerate intended-domain joint witnesses (including rank-reduced `N = 4, N_x = 4, r = 1` augmented BUG with `ε`-varying QR bases) and Section 4.1–4.2 discrepancy counterexamples |
| [Formalization Notes](#formalization-notes) | Catalog of source statement/proof discrepancies, counterexamples, and formal repairs |

## Source-to-Lean Correspondence

| Paper reference | Primary Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Sec. 2.1, Eqs. (2.1)–(2.2) | `IsTRTSolutionAt`, `rosseland_from_hilbert_orders` | [ContinuousModels.lean](Papers/arxiv_2402_16746/ContinuousModels.lean) |
| Sec. 2.1.1, Eqs. (2.3)–(2.5) | `microDecomp`, `mesoDecomp`, `IsMacMicSolutionAt`, `macMicSys_iff_rte`, `rosseland_of_macMic_orderZero` | [ContinuousModels.lean](Papers/arxiv_2402_16746/ContinuousModels.lean) |
| Sec. 2.1.2, Eq. (2.6) | `orthonormalLegendre`, `fluxMatrix`, `momentCouplingVec`; `pnMoment`, `pnMoment_advection_eq_fluxMatrix`, `IsModalMacMicSolutionAt`, `modalMacMic_of_pnAnsatz` | [PnQuadrature.lean](Papers/arxiv_2402_16746/PnQuadrature.lean), [ContinuousModels.lean](Papers/arxiv_2402_16746/ContinuousModels.lean) |
| Sec. 2.2 (DLRA, Koch–Lubich, BUG tangent) | `lowRankTangentProj_factorized`, `lowRankTangentProj_best_frob_approx`, `kochLubich_equations`, `augmentedBug_galerkin_fixes_tangentProj`, `augmentedBug_galerkin_tangent_invariance` | [ContinuousModels.lean](Papers/arxiv_2402_16746/ContinuousModels.lean) |
| Sec. 3.1 (Quadrature factorization & stabilization) | `glNode`, `glWeight`, `betaN`, `fullTransformMatrix`, `truncTransformMatrix`, `absFluxMatrix`, `fluxMatrixPos`, `fluxMatrixNeg` | [PnQuadrature.lean](Papers/arxiv_2402_16746/PnQuadrature.lean) |
| Sec. 3.1, Eq. (3.1), Theorem 1 | `IsNonlinearModalMacMicStep`, `nonlinearModalMacMic_eq_diffusion_at_zero`, `tendsto_nonlinearModalMacMic_diffusion_limit`, `nonlinearPsi_placement_erratum_counterexample` | [ModalEnergyStability.lean](Papers/arxiv_2402_16746/ModalEnergyStability.lean) |
| Sec. 3.2, Eq. (3.3), Theorem 2, Eq. (3.4) | `IsLinearModalMacMicStep`, `SatisfiesCFL`, `modalEnergy`, `linearModalEnergy_step_le`, `linearModalMacMic_energy_stable`, `linearModalMacMic_global_mass_conservation` | [ModalEnergyStability.lean](Papers/arxiv_2402_16746/ModalEnergyStability.lean) |
| Sec. 4.1, Eqs. (4.2)–(4.6) | `modalBugKStepRhs`, `modalBugLStepRhs`, `modalBugSStepRhs`, `fixedRankBug_modal_correspondence`; `IsFixedRankBUGStep` | [ContinuousModels.lean](Papers/arxiv_2402_16746/ContinuousModels.lean), [FixedRankBUG.lean](Papers/arxiv_2402_16746/FixedRankBUG.lean) |
| Sec. 4.1, Theorem 3 | `fixedRankBug_SL_invertible_impossible_of_two_le_rank`, `fixedRankBug_ap_subspace_at_zero`, `fixedRankBug_eq_diffusion_at_zero`, `tendsto_fixedRankBug_diffusion_limit` | [FixedRankBUG.lean](Papers/arxiv_2402_16746/FixedRankBUG.lean) |
| Sec. 4.1.2, Property 1 | `sum_of_squares`, `sum_of_squares_dotProduct` | [StaggeredGrid.lean](Papers/arxiv_2402_16746/StaggeredGrid.lean) |
| Sec. 4.1.2, Theorem 4 | `matFrobNorm_proj_mul_proj_le`, `fixedRankBug_linear_energy_stable` | [FixedRankBUG.lean](Papers/arxiv_2402_16746/FixedRankBUG.lean) |
| Sec. 4.1.3, Theorem 5, Eq. (4.16a) | `scalarFluxGrid`, `totalDiscreteMass`, `fixedRankBug_local_mass_conservation`, `fixedRankBug_global_mass_conservation`, `fixedRankBug_global_mass_conservation_zeroBC` | [ModalEnergyStability.lean](Papers/arxiv_2402_16746/ModalEnergyStability.lean), [FixedRankBUG.lean](Papers/arxiv_2402_16746/FixedRankBUG.lean) |
| Sec. 4.2, Eqs. (4.17)–(4.21) | `exists_augmented_basis_qr`, `exists_angular_augmented_basis_qr`, `exists_spatial_augmented_basis_qr`, `AugmentedBUGTruncation`, `exists_augmentedBUG_truncation`, `exists_augmentedBUG_truncation_minimal`, `augmentedBugSInit`, `IsAugmentedBUGStep` | [AugmentedBUG.lean](Papers/arxiv_2402_16746/AugmentedBUG.lean) |
| Sec. 4.2 & App. B, Lemma 1 | `augmentedBug_aux1`, `AugmentedBUGTruncation.aux1` | [AugmentedBUG.lean](Papers/arxiv_2402_16746/AugmentedBUG.lean) |
| Sec. 4.2, Theorem 6 | `isUnit_gram_add_smul_one`, `augmentedBug_eq_diffusion_at_zero`, `tendsto_augmentedBug_diffusion_limit` | [AugmentedBUG.lean](Papers/arxiv_2402_16746/AugmentedBUG.lean) |
| Sec. 4.2.1, Theorem 7 | `augmentedBug_truncation_frobenius_le`, `augmentedBug_truncation_norm_le`, `augmentedBug_truncation_ap_dot_eq`, `augmentedBug_init_norm_le`, `augmentedBug_linear_energy_stable` | [AugmentedBUG.lean](Papers/arxiv_2402_16746/AugmentedBUG.lean) |
| App. A, Lemma 2 | `sumByParts_scalar_diffPlus`, `sumByParts_scalar_diffMinus`, `sumByParts_scalar_deltaZero`, `sumByParts_diffPlus`, `sumByParts_diffMinus`, `sumByParts_zeroBC`, `sumByParts_zDiffMinus_zeroBC`, `sumByParts_zeroBC_of_outside` | [StaggeredGrid.lean](Papers/arxiv_2402_16746/StaggeredGrid.lean) |
| App. A, Lemma 3 | `sum_diffPlus_scalar_sq_le`, `sum_diffPlus_sq_le`, `boundForDp_zeroBC`, `boundForDp_zeroBC_of_outside` | [StaggeredGrid.lean](Papers/arxiv_2402_16746/StaggeredGrid.lean) |
| App. A, Lemma 4 | `pnPreservation_absFluxMatrix`, `pnPreservation_coupling`, `pnPreservation_fluxMatrixSq_add`, `pnPreservation_erratum_counterexample` | [PnQuadrature.lean](Papers/arxiv_2402_16746/PnQuadrature.lean), [StaggeredGrid.lean](Papers/arxiv_2402_16746/StaggeredGrid.lean) |
| App. A, Lemma 5 | `sum_advecOp_self`, `sum_advecOp_self_nonneg`, `sum_advecOp_step`, `positivity_erratum_counterexample` | [StaggeredGrid.lean](Papers/arxiv_2402_16746/StaggeredGrid.lean) |
| App. A, Lemma 6 | `betaN_le_four_pi`, `exists_betaN_uniform_bound`, `sum_advecOpAdj_sq_le_hat`, `sum_advecOpAdj_sq_le_flux_add`, `sum_advecOpAdj_sq_le_betaN`, `boundedness_erratum_counterexample` | [PnQuadrature.lean](Papers/arxiv_2402_16746/PnQuadrature.lean), [StaggeredGrid.lean](Papers/arxiv_2402_16746/StaggeredGrid.lean) |
| Joint witnesses & Sec. 4.1–4.2 counterexamples | `continuous_*_witness`, `nonlinearModalMacMic_family_witness`, `linearModalMacMic_joint_witness`, `fixedRankBug_r2_*_witness`, `augmentedBug_*_witness`, `augmentedBug_singular_Shat_rem_at_zero`, `augmentedBug_*` counterexamples | [Witnesses.lean](Papers/arxiv_2402_16746/Witnesses.lean) |

## Verification

Verified with zero warnings or errors via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2402_16746`
- `lake exe axioms --module Papers.arxiv_2402_16746` (all declarations within `[propext, Classical.choice, Quot.sound]`)

## Formalization Notes

Source statement and proof discrepancies identified while formalizing
Chinmay Patwardhan, Martin Frank, and Jonas Kusch, *"Asymptotic-preserving and energy stable
dynamical low-rank approximation for thermal radiative transfer equations"* (`arXiv:2402.16746v1`).
Every item below is accompanied by a formal Lean 4 counterexample on canonical carriers and a
proved repair under standard Lean axioms inside `namespace Papers.arxiv_2402_16746`.

---

### 1. Placement of `Ψ` inside `δ⁰` in discrete microscopic equations (Eq. (3.1b) and BUG variants)

- **Source location**: Section 3.1, Eq. (3.1b), repeated in Section 4.1, Eqs. (4.2), (4.3), and (4.4).
- **Discrepancy**: The discrete microscopic equation writes
  `b δ⁰(a c Ψ^n_{i+1/2} T^n_{i+1/2} + ε² h^n_{i+1/2})`, placing `Ψ` inside the difference
  operator `δ⁰` rather than multiplying `δ⁰(a c T^n_{i+1/2})`. By contrast, the continuous
  macro-micro system (Eq. (2.4b) and Eq. (2.6b)), Eq. (3.2), and the `O(ε⁰)` balance in the
  proof of Theorem 3 use `Ψ^n_{i+1/2} δ⁰(a c T^n_{i+1/2})`. Evaluating `δ⁰(a c Ψ^n T^n)` on
  spatially varying `T₀` produces a different diffusion limit because `Ψ = 4 T³` is
  differentiated across cells.
- **Counterexample**: [`nonlinearPsi_placement_erratum_counterexample`](Papers/arxiv_2402_16746/ModalEnergyStability.lean)
  exhibits an `N = 1, N_x = 3` solution (`T₀ = ![1, 2, 0]`, `Ψ = ![4, 32, 0]`, unit constants)
  of the literal `Ψ`-inside-`δ⁰` scheme `IsNonlinearModalMacMicStepLiteral` at `ε = 0` whose
  scaled tendency `(1 + 2 Ψ_0)(T¹_0 - T⁰_0)` equals `112 / 3`, whereas the discrete diffusion
  stencil in Theorem 1 equals `32 / 3`.
- **Formal repair**: `IsNonlinearModalMacMicStep`, `IsFixedRankBUGStep`, and
  `IsAugmentedBUGStep` factor `faceAvg Ψ i` outside `deltaZero dx (fun j ↦ a * c * T₀ j) i`, under
  which `nonlinearModalMacMic_eq_diffusion_at_zero`,
  `tendsto_nonlinearModalMacMic_diffusion_limit`, `fixedRankBug_eq_diffusion_at_zero`,
  `tendsto_fixedRankBug_diffusion_limit`, `augmentedBug_eq_diffusion_at_zero`, and
  `tendsto_augmentedBug_diffusion_limit` recover the exact limiting diffusion stencil.

---

### 2. Omitted absorption term in the continuous modal BUG L-step (Section 4.1)

- **Source location**: Section 4.1, continuous L-step ODE.
- **Discrepancy**: The continuous L-step ODE for `L(t) = V(t) S(t)ᵀ` omits the absorption
  contribution `-L(t) ⟨σ^a X^n, X^{n,ᵀ}⟩_x`, whereas the continuous K-step, continuous S-step,
  and fully discrete L-step (Eq. (4.3)) include the absorption term.
- **Counterexample**: [`continuous_modalBugLStep_omission_counterexample`](Papers/arxiv_2402_16746/Witnesses.lean) constructs
  an explicit `N = 2, N_x = 3, r = 1` instance (`σ^a = ![1, 2, 1]`, `D = 0`, `s = 0`, `ε = 1`)
  where `(fixedRankBugLStepRhs F X₀ L)ᵀ` equals `modalBugLStepRhs` (`-Lᵀ (X₀ᵀ diag(σ^a) X₀)`)
  and differs strictly from the absorption-free formula written in Section 4.1.
- **Formal repair**: `modalBugLStepRhs` (`ContinuousModels.lean`) includes `-L * G_σ`, and
  `fixedRankBug_modal_correspondence` verifies exact agreement with the semi-discrete modal
  macro-micro operator `F(G)` across all three BUG substeps.

---

### 3. Omission of `Ψ` in the limiting diffusion PDE of Theorem 3

- **Source location**: Section 4.1.1, Theorem 3.
- **Discrepancy**: The stated limiting PDE reads
  `(1 + 2 a Ψ / c_ν) ∂_t T = (2 a c / (3 c_ν)) ∂_x ((1 / σ^a) ∂_x T)`, omitting `Ψ` (`B'(T) / (a c) = 4 T³`) inside the spatial diffusion flux `(Ψ / σ^a) ∂_x T`. Both Theorem 1
  and the `O(ε⁰)` balance inside the proof of Theorem 3 contain `Ψ` inside the diffusion flux.
- **Counterexample**: [`discreteDiffusionStencil_psi_omission_ne`](Papers/arxiv_2402_16746/FixedRankBUG.lean) demonstrates
  on `T₀ = ![0, 1, 0]`, `Ψ = ![2, 2, 2]`, `σ^a = ![1, 1, 1]` that omitting `Ψ` (`Ψ_omitted = 1`)
  inside the RHS spatial flux `(Ψ / σ^a) ∂_x T` (while retaining `Ψ` on the LHS
  `(1 + 2 a Ψ / c_ν)`) strictly changes the discrete diffusion flux stencil.
- **Formal repair**: `fixedRankBug_eq_diffusion_at_zero` and `tendsto_fixedRankBug_diffusion_limit`
  (`FixedRankBUG.lean`) prove convergence to the full `Ψ`-dependent discrete diffusion equation.

---

### 4. Invertibility of `S_Lᵀ (X₀ᵀ diag(σ^a) X₀)` in the proof of Theorem 3

- **Source location**: Section 4.1.1, proof of Theorem 3.
- **Discrepancy**: At `ε = 0`, the proof of Theorem 3 assumes that
  `S_Lᵀ (X₀ᵀ diag(σ^a) X₀)` is invertible in order to deduce `b ∈ Range(V^{n+1})` from
  `L^{n+1} (X₀ᵀ diag(σ^a) X₀) = -b (X₀ᵀ f)ᵀ`. Because the right-hand side is an outer product of
  rank at most `1`, `L^{n+1} (X₀ᵀ diag(σ^a) X₀)` has rank `≤ 1`, so whenever `r ≥ 2` and `V^{n+1}`
  has orthonormal columns, `S_Lᵀ (X₀ᵀ diag(σ^a) X₀)` is necessarily singular (not invertible).
- **Counterexamples**:
  - [`fixedRankBug_SL_invertible_impossible_of_two_le_rank`](Papers/arxiv_2402_16746/FixedRankBUG.lean) proves the
    universal obstruction for every `r ≥ 2` at `ε = 0`.
  - [`fixedRankBug_r2_singular_LStep_witness`](Papers/arxiv_2402_16746/Witnesses.lean) constructs an explicit rank `r = 2`,
    `N = 2, N_x = 3` solution of `IsFixedRankBUGStep` at `ε = 0` where
    `¬ IsUnit (S_Lᵀ * (X₀ᵀ * Matrix.diagonal σaf * X₀))`.
  - By contrast, [`fixedRankBug_r_one_SL_invertible_exists`](Papers/arxiv_2402_16746/FixedRankBUG.lean) confirms that
    invertibility can hold when `r = 1`.
- **Formal repair**: [`tendsto_fixedRankBug_diffusion_limit`](Papers/arxiv_2402_16746/FixedRankBUG.lean) (and witness
  [`fixedRankBug_r2_tendsto_witness`](Papers/arxiv_2402_16746/Witnesses.lean) at `r = 2`) establishes the `ε → 0`
  asymptotic-preserving diffusion limit for every rank `r ≥ 1` without inverting
  `S_Lᵀ (X₀ᵀ diag(σ^a) X₀)`, assuming only `V₀ᵀ b ≠ 0` and `X₀ᵀ f ≠ 0`.

---

### 5. Initial-condition transpose mismatch in Section 4.2, Step 2

- **Source location**: Section 4.2, Step 2.
- **Discrepancy**: The Galerkin initial condition is written `S̃^n = M̂ᵀ S^n N̂ᵀ` with
  `M̂ = X̂^{n+1,ᵀ} X^n ∈ ℝ^{(2r+1)×r}` and `N̂ = V̂^{n+1,ᵀ} V^n ∈ ℝ^{(2r+1)×r}`. Since `M̂ᵀ` has
  shape `r × (2r + 1)` while `S^n` has shape `r × r`, the product `M̂ᵀ S^n` is dimensionally
  undefined for every `r : ℕ`. The intended expression (matching Section 2.2)
  is `S̃^n = M̂ S^n N̂ᵀ ∈ ℝ^{(2r+1)×(2r+1)}`.
- **Counterexample & repair**: [`augmentedBugSInit_transpose_typo_impossible`](Papers/arxiv_2402_16746/AugmentedBUG.lean)
  proves `1 + 2 * r ≠ r` for all `r : ℕ`, while `augmentedBugSInit` uses `M̂ * S₀ * N̂ᵀ`,
  preserving initial reconstruction (`augmentedBug_init_eq_of_range`) and Frobenius norm
  (`augmentedBug_init_norm_le`).

---

### 6. Section 4.2, Step 3: `K̂^{ap}` overwrite, unnormalized `V̂^{ap}`, and SVD threshold

- **Source location**: Section 4.2, Step 3.
- **Discrepancies**:
  1. Step 3 writes `K̂^{ap} = [(σ^a)^{-1} Ψ^n δ⁰(a c T^n)]` rather than taking the
     leading column of `K̂ = X̂^{n+1} Ŝ^{n+1}`. Overwriting column `0` of `X̂^{n+1} Ŝ^{n+1}` breaks
     `X̂^{n+1} Ŝ^{n+1} = [K̂^{ap}, K̂^{rem}]` (used in Lemma 1) and
     can cause the truncated Frobenius norm `‖X^{n+1} S^{n+1} V^{n+1,ᵀ}‖_F` to exceed
     `‖X̂^{n+1} Ŝ^{n+1} V̂^{n+1,ᵀ}‖_F`, invalidating the norm contraction needed in
     Theorem 7. At `ε = 0`, column `0` of `X̂^{n+1} Ŝ^{n+1}` is `-‖b‖ u_{ap}`, so
     splitting `X̂^{n+1} Ŝ^{n+1} = [K̂^{ap}, K̂^{rem}]` preserves both the AP limit and norm
     contraction.
  2. Step 3 writes `V̂^{ap} = [b]`, where `b = (γ₁, 0, …, 0)ᵀ` has `‖b‖² = γ₁² = 2 / 3 ≠ 1`,
     so `V̂^{n+1}` and `V^{n+1}` fail column orthonormality. Normalizing to `V̂^{ap} = ‖b‖⁻¹ b`
     (`exists_augmented_basis_qr`, `AugmentedBUG.lean`) restores column orthonormality while
     preserving `(V̂^{rem})ᵀ b = 0`.
  3. The singular-value truncation criterion in Step 3 writes
     `(∑_{i=r^*+1}^{2r} σ̂_i)^{1/2} ≤ ϑ`, omitting the square `σ̂_i²` present in Section 2.2.
- **Counterexamples**: [`augmentedBug_khat_ap_overwrite_erratum`](Papers/arxiv_2402_16746/Witnesses.lean) (breaking
  `X̂ Ŝ₁ = [K̂^{ap}, K̂^{rem}]` and strictly increasing `‖·‖_F²` from `3` to `5`),
  [`augmentedBug_vhat_ap_eq_b_not_orthonormal`](Papers/arxiv_2402_16746/Witnesses.lean) (proving `(Matrix.of ![b])` is
  not `IsOrthonormalCols` for any `N ≥ 1`), and
  [`augmentedBug_svd_threshold_square_omission`](Papers/arxiv_2402_16746/Witnesses.lean) (exhibiting `σ̂ = ![1, 1/4],
  ϑ = 1/4` satisfying the `σ̂_i²` criterion while failing the un-squared formula).

---

### 7. Unstated invertibility in Lemma 1 and singularity of `Ŝ^{rem}` at `ε = 0` (Theorem 6)

- **Source location**: Section 4.2 (Lemma 1 and Theorem 6) and Appendix B.
- **Discrepancies**:
  1. Lemma 1 and Appendix B take
     inverses `R₂^{-⊤}`, `(S^{ap})^{-⊤}`, `(Ŝ^{rem})^{-⊤}`, and `(S^{rem})^{-⊤}` without
     invertibility hypotheses.
  2. In Theorem 6, the proof invokes Lemma 1 in the limit
     `ε → 0`. However, at `ε = 0`, `X̂^{n+1} Ŝ^{n+1} = -u_{ap} (bᵀ V̂^{n+1})` with
     `(V̂^{rem})ᵀ b = 0` forces `K̂^{rem} = 0`, whence `Ŝ^{rem} = 0` and `S^{rem} = 0` identically;
     thus neither `Ŝ^{rem}` nor `S^{rem}` is invertible at `ε = 0`.
- **Counterexample**: [`augmentedBug_singular_Shat_rem_at_zero`](Papers/arxiv_2402_16746/Witnesses.lean) exhibits an
  explicit valid `IsAugmentedBUGStep` at `ε = 0` (`N = 4, N_x = 4, r = 1, r^* = 1`, `1 + 2 r < N_x`)
  for which `T_trunc.Shat_rem = 0`, `¬ IsUnit T_trunc.Shat_rem`, `T_trunc.S_rem = 0`, and
  `¬ IsUnit T_trunc.S_rem`.
- **Formal repair**: [`AugmentedBUGTruncation.aux1`](Papers/arxiv_2402_16746/AugmentedBUG.lean) and
  [`augmentedBug_aux1`](Papers/arxiv_2402_16746/AugmentedBUG.lean) formalize Lemma 1 under explicit `IsUnit`
  hypotheses on `R₂`, `S_ap`, and `Shat_rem` (inhabited on a non-degenerate matrix in
  `augmentedBug_aux1_invertible_witness`), while [`augmentedBug_eq_diffusion_at_zero`](Papers/arxiv_2402_16746/AugmentedBUG.lean)
  and [`tendsto_augmentedBug_diffusion_limit`](Papers/arxiv_2402_16746/AugmentedBUG.lean) prove Theorem 6
  unconditionally without inverting `Ŝ^{rem}`, `S^{ap}`, or `R₂` by showing
  `‖X_{rem} S_{rem}‖_F² ≤ ‖Ŝ^{rem}‖_F² = ‖K̂^{rem}‖_F² → 0` via Parseval.

---

### 8. Omitted rank-one coupling term `(aᵀ g)²` in Lemma 4

- **Source location**: Appendix A, Lemma 4 (citing Lemma 3.4 of Einkemmer, Kusch, and Serrano (2022)).
- **Discrepancy**: The first identity states `gᵀ A² g = v̂ᵀ M² v̂`. Because the `(0, j)` block entry
  of the full flux matrix `A_f` is `aᵀ`, extending `g ∈ ℝ^N` by `v = (0, g)`
  yields `A_f v = (aᵀ g, A g)` and therefore `gᵀ A² g + (aᵀ g)² = v̂ᵀ M² v̂`, omitting `(aᵀ g)² = a₀² g₁²` on the left-hand side (`gᵀ A² g ≤ v̂ᵀ M² v̂` holds in general).
- **Counterexample**: [`pnPreservation_erratum_counterexample`](Papers/arxiv_2402_16746/StaggeredGrid.lean) shows that for
  `N = 1` and `g = ![1]`, `gᵀ A² g = 0 < 1 / 3 = v̂ᵀ M² v̂`.
- **Formal repair**: [`pnPreservation_fluxMatrixSq_add`](Papers/arxiv_2402_16746/PnQuadrature.lean) proves the exact
  identity `g ⬝ᵥ ((fluxMatrix N ^ 2) *ᵥ g) + (scaledCouplingVec N ⬝ᵥ g) ^ 2 = hatMicVec N g ⬝ᵥ ((nodeDiagMatrix N ^ 2) *ᵥ hatMicVec N g)`.

---

### 9. Sign typo in the step-splitting identity of Lemma 5

- **Source location**: Appendix A, Lemma 5.
- **Discrepancy**: The second identity writes a `+` sign before
  `∑_i (g^n_{i+1/2} - g^{n+1}_{i+1/2})ᵀ (A⁺ D⁺ + A⁻ D⁻) g^{n+1}_{i+1/2}`, whereas the true sign is
  `-` (the proof of Theorem 2 itself uses `-`).
- **Counterexample**: [`positivity_erratum_counterexample`](Papers/arxiv_2402_16746/StaggeredGrid.lean) exhibits a
  strict inequality for `N = 1, N_x = 2, Δx = 1, g₀ = 0, g₁ = ![ ![1], ![0] ]`.
- **Formal repair**: [`sum_advecOp_step`](Papers/arxiv_2402_16746/StaggeredGrid.lean) proves the corrected `-` identity.

---

### 10. Omitted rank-one coupling term in Lemma 6

- **Source location**: Appendix A, Lemma 6.
- **Discrepancy**: The inequality states
  `∑_i ‖(A⁺ D⁺ + A⁻ D⁻) g^{n+1}_{i+1/2}‖² ≤ 2 β_N ∑_i (D⁺ g^{n+1}_{i+1/2})ᵀ A² (D⁺ g^{n+1}_{i+1/2})`,
  omitting `(aᵀ D⁺ g^{n+1}_{i+1/2})²` inherited from Lemma 4. Notice that this
  omission does not invalidate Theorem 2: replacing `2 β_N A²` by the exact full
  quadrature bound `2 (D⁺ v̂)ᵀ M² (D⁺ v̂)` (which equals `2 ((D⁺ g)ᵀ A² (D⁺ g) + (aᵀ D⁺ g)²)`)
  still suffices for the CFL proof.
- **Counterexample**: [`boundedness_erratum_counterexample`](Papers/arxiv_2402_16746/StaggeredGrid.lean) exhibits `N = 1`,
  `N_x = 2`, `Δx = 1`, `g = ![ ![1], ![0] ]`, for which `A = fluxMatrix 1 = 0` makes the stated
  right-hand side `0` while the left-hand side is strictly positive.
- **Formal repair**: [`sum_advecOpAdj_sq_le_hat`](Papers/arxiv_2402_16746/StaggeredGrid.lean) proves the sharp `2 v̂ᵀ M² v̂`
  bound (used in `ModalEnergyStability.lean`), and [`sum_advecOpAdj_sq_le_betaN`](Papers/arxiv_2402_16746/StaggeredGrid.lean)
  proves the `2 β_N ((D⁺ g)ᵀ A² (D⁺ g) + (aᵀ D⁺ g)²)` form.
