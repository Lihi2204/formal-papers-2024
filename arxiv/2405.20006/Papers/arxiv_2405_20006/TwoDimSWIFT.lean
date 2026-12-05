module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas M. Bendall, James Kent, "SWIFT: A
   Monotonic, Flux-Form Semi-Lagrangian Tracer Transport Scheme for Flow with Large Courant
   Numbers", arXiv:2405.20006 (v1), https://arxiv.org/abs/2405.20006v1. Original paper (c) 2024
   Crown Copyright, Met Office, and the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original authors or copyright holders is
   implied. See README.md.
-/

public import Papers.arxiv_2405_20006.TwoDimSWIFTCore

/-!
# Analysis of Two-Dimensional SWIFT Splitting, Monotonicity, and Large-Courant Witness

This module builds on `Papers.arxiv_2405_20006.TwoDimSWIFTCore` to formalize Sections 3.4.1–3.4.4
and 4.1 of Bendall & Kent (`arXiv:2405.20006v1`):

* **Conservation, symmetry, divergence-linearity, and tracer consistency of 2D SWIFT**
  (`swiftDensityStep2D_conservation_periodic`, `swiftTracerMassStep2D_conservation_periodic`,
  `swiftDensityStep2D_swap2D`, `swiftTracerMixStep2D_swap2D`, `swiftAdvTracerStep2D_swap2D`,
  `swiftDensityStep2D_divergence_linear`, `swiftDensityStep2D_const_of_div2D_zero`,
  `swiftTracerMixStep2D_const`).
* **Arbitrary-Courant 2D monotonicity and positivity preservation** (`swiftTracerMixStep2D_mem_Icc`,
  `swiftTracerMixStep2D_ppmLimited_mem_Icc`, `swiftTracerMixStep2D_ppmLimited_nonneg`,
  `swiftAdvTracerStep2D_ppmLimited_mem_Icc`), proved by expressing the outer 2D SWIFT tracer step
  as the convex average of two conservative 1D FFSL tracer updates with recomputed intermediate
  dry-mass departure cells.
* **Relationship to COSMIC and linear stability reduction**
  (`cosmicInnerX2D_eq_avg_swiftAdvDensityX2D`, `cosmicInnerY2D_eq_avg_swiftAdvDensityY2D`,
  `cosmicDensityStep2D_linear_eq_four_flux`,
  `cosmicDensityStep2D_eq_swiftDensityStep2D_of_div_zero`,
  `cosmicDensityStep2D_eq_swiftDensityStep2D_const_wind`,
  `cosmicTracerMixStep2D_eq_swiftTracerMixStep2D_of_const_density`).
* **Large-Courant (`c = 2 > 1`) non-monotonicity of COSMIC vs strict monotonicity of SWIFT**
  (`cosmic_nonmonotone_vs_swift_monotone_ppmLimited`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `swiftDensityStep2D_conservation_periodic`, `swiftTracerMassStep2D_conservation_periodic`,
  `swiftDensityStep2D_swap2D`, `swiftTracerMixStep2D_swap2D`, `swiftAdvTracerStep2D_swap2D`,
  `swiftDensityStep2D_divergence_linear`, `swiftTracerMixStep2D_const`: conservation, horizontal
  symmetry, divergence-linearity, and consistency of 2D SWIFT.
* `swiftTracerMixStep2D_mem_Icc`, `swiftTracerMixStep2D_ppmLimited_mem_Icc`,
  `swiftTracerMixStep2D_ppmLimited_nonneg`, `swiftAdvTracerStep2D_ppmLimited_mem_Icc`:
  arbitrary-Courant 2D monotonicity and positivity theorems.
* `cosmicDensityStep2D_eq_swiftDensityStep2D_of_div_zero`,
  `cosmicTracerMixStep2D_eq_swiftTracerMixStep2D_of_const_density`: linear stability reduction of
  SWIFT to COSMIC.
* `cosmic_nonmonotone_vs_swift_monotone_ppmLimited`: Courant-number-2 doubly-periodic witness where
  SWIFT with `ppmLimitedSubgrid` remains in `[0, 1]` everywhere while COSMIC with
  `ppmLimitedSubgrid` produces `-1 / 4 < 0`.

## Source correspondence

* Section 3.4.1: `swiftDensityStep2D_divergence_linear`, `swiftDensityStep2D_const_of_div2D_zero`.
* Section 3.4.2: `swiftInnerMixX2D_const`, `swiftInnerMixY2D_const`, `swiftTracerMassStep2D_const`,
  `swiftTracerMixStep2D_const`.
* Section 3.4.3: `swiftTracerMixStep2D_eq_avg_tracerMixStep1D`, `swiftTracerMixStep2D_mem_Icc`,
  `swiftTracerMixStep2D_ppmLimited_mem_Icc`, `swiftTracerMixStep2D_ppmLimited_nonneg`,
  `swiftAdvTracerStep2D_ppmLimited_mem_Icc`.
* Section 3.4.4: `cosmicInnerX2D_eq_avg_swiftAdvDensityX2D`,
  `cosmicDensityStep2D_linear_eq_four_flux`,
  `cosmicDensityStep2D_eq_swiftDensityStep2D_of_div_zero`,
  `cosmicTracerMixStep2D_eq_swiftTracerMixStep2D_of_const_density`.
* Section 4.1 (`sec:test1`): `cosmic_nonmonotone_vs_swift_monotone_ppmLimited`.

## Formalization Notes

None in this module (see `Papers.arxiv_2405_20006.TwoDimSWIFTCore` for Section 3.3 Erratum 3).
-/

@[expose] public section

namespace Papers.arxiv_2405_20006

open Finset

/-! ## 1. Section 3.4: Conservation, Symmetry, Linearity, Consistency & Monotonicity of SWIFT -/
section SwiftAnalysis2D

/-! ### Doubly-Periodic Mass Conservation & Horizontal Symmetry -/

lemma swiftDryFluxX2D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {Nx Ny : ℕ} {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} (dt : ℝ)
    (hρ : IsPeriodic2D Nx Ny ρ) (hux : IsPeriodic2D Nx Ny ux) (huy : IsPeriodic2D Nx Ny uy)
    (hSx : IsPeriodic2D Nx Ny Sx) (hSy : IsPeriodic2D Nx Ny Sy) (hV : IsPeriodic2D Nx Ny V) :
    IsPeriodic2D Nx Ny (swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V) := by
  have hIy : IsPeriodic2D Nx Ny (swiftInnerDensityY2D subgrid ρ uy Sy dt V) := by
    have heq : swiftInnerDensityY2D subgrid ρ uy Sy dt V =
        fun i j ↦ ρ i j - dt * divY2D (ffslFluxY2D subgrid ρ uy Sy dt V) Sy V i j := by
      ext i j; rw [swiftInnerDensityY2D_def]
    rw [heq]; exact hρ.sub (((ffslFluxY2D_periodic hsh dt hρ huy hSy hV).divY2D hSy hV).smul dt)
  have hσy : IsPeriodic2D Nx Ny (swiftSigmaY2D subgrid uy Sy dt V) := by
    have heq : swiftSigmaY2D subgrid uy Sy dt V =
        fun i j ↦ 1 - dt * divY2D (ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V) Sy V i j := by
      ext i j; rw [swiftSigmaY2D_def]
    rw [heq]
    exact (isPeriodic2D_const Nx Ny 1).sub
      (((ffslFluxY2D_periodic hsh dt (isPeriodic2D_const Nx Ny 1) huy hSy hV).divY2D hSy hV).smul
        dt)
  have hAy : IsPeriodic2D Nx Ny (swiftAdvDensityY2D subgrid ρ uy Sy dt V) := by
    have heq : swiftAdvDensityY2D subgrid ρ uy Sy dt V =
        fun i j ↦ swiftInnerDensityY2D subgrid ρ uy Sy dt V i j /
          swiftSigmaY2D subgrid uy Sy dt V i j := by
      ext i j; rw [swiftAdvDensityY2D_def]
    rw [heq]; exact hIy.div hσy
  have heq : swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V =
      fun i j ↦ (1 / 2 : ℝ) * (ffslFluxX2D subgrid ρ ux Sx dt V i j +
        ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid ρ uy Sy dt V) ux Sx dt
          (fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l) i j) := by
    ext i j; rw [swiftDryFluxX2D_def]
  rw [heq]
  exact ((ffslFluxX2D_periodic hsh dt hρ hux hSx hV).add
    (ffslFluxX2D_periodic hsh dt hAy hux hSx (hσy.mul hV))).smul (1 / 2 : ℝ)

lemma swiftDryFluxY2D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {Nx Ny : ℕ} {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} (dt : ℝ)
    (hρ : IsPeriodic2D Nx Ny ρ) (hux : IsPeriodic2D Nx Ny ux) (huy : IsPeriodic2D Nx Ny uy)
    (hSx : IsPeriodic2D Nx Ny Sx) (hSy : IsPeriodic2D Nx Ny Sy) (hV : IsPeriodic2D Nx Ny V) :
    IsPeriodic2D Nx Ny (swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V) := by
  have hIx : IsPeriodic2D Nx Ny (swiftInnerDensityX2D subgrid ρ ux Sx dt V) := by
    have heq : swiftInnerDensityX2D subgrid ρ ux Sx dt V =
        fun i j ↦ ρ i j - dt * divX2D (ffslFluxX2D subgrid ρ ux Sx dt V) Sx V i j := by
      ext i j; rw [swiftInnerDensityX2D_def]
    rw [heq]; exact hρ.sub (((ffslFluxX2D_periodic hsh dt hρ hux hSx hV).divX2D hSx hV).smul dt)
  have hσx : IsPeriodic2D Nx Ny (swiftSigmaX2D subgrid ux Sx dt V) := by
    have heq : swiftSigmaX2D subgrid ux Sx dt V =
        fun i j ↦ 1 - dt * divX2D (ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V) Sx V i j := by
      ext i j; rw [swiftSigmaX2D_def]
    rw [heq]
    exact (isPeriodic2D_const Nx Ny 1).sub
      (((ffslFluxX2D_periodic hsh dt (isPeriodic2D_const Nx Ny 1) hux hSx hV).divX2D hSx hV).smul
        dt)
  have hAx : IsPeriodic2D Nx Ny (swiftAdvDensityX2D subgrid ρ ux Sx dt V) := by
    have heq : swiftAdvDensityX2D subgrid ρ ux Sx dt V =
        fun i j ↦ swiftInnerDensityX2D subgrid ρ ux Sx dt V i j /
          swiftSigmaX2D subgrid ux Sx dt V i j := by
      ext i j; rw [swiftAdvDensityX2D_def]
    rw [heq]; exact hIx.div hσx
  have heq : swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V =
      fun i j ↦ (1 / 2 : ℝ) * (ffslFluxY2D subgrid ρ uy Sy dt V i j +
        ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid ρ ux Sx dt V) uy Sy dt
          (fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l) i j) := by
    ext i j; rw [swiftDryFluxY2D_def]
  rw [heq]
  exact ((ffslFluxY2D_periodic hsh dt hρ huy hSy hV).add
    (ffslFluxY2D_periodic hsh dt hAx huy hSy (hσx.mul hV))).smul (1 / 2 : ℝ)

/-- Doubly-periodic dry mass conservation of 2D SWIFT density transport. -/
theorem swiftDensityStep2D_conservation_periodic {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid) {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (hρ : IsPeriodic2D Nx Ny ρ) (hux : IsPeriodic2D Nx Ny ux) (huy : IsPeriodic2D Nx Ny uy)
    (hSx : IsPeriodic2D Nx Ny Sx) (hSy : IsPeriodic2D Nx Ny Sy) (hV : IsPeriodic2D Nx Ny V)
    (hVne : ∀ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j ≠ 0) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
      ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ),
        V i j * swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j =
      ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
        ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j * ρ i j := by
  simp_rw [swiftDensityStep2D_eq_div_dryFlux]
  exact sum_mul_sub_div2D_periodic dt hNx hNy
    (swiftDryFluxX2D_periodic hsh dt hρ hux huy hSx hSy hV)
    (swiftDryFluxY2D_periodic hsh dt hρ hux huy hSx hSy hV) hSx hSy hVne

/-- Doubly-periodic tracer mass conservation of consistent 2D SWIFT tracer transport. -/
theorem swiftTracerMassStep2D_conservation_periodic {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid) {ρ m ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (hρ : IsPeriodic2D Nx Ny ρ) (hm : IsPeriodic2D Nx Ny m)
    (hux : IsPeriodic2D Nx Ny ux) (huy : IsPeriodic2D Nx Ny uy)
    (hSx : IsPeriodic2D Nx Ny Sx) (hSy : IsPeriodic2D Nx Ny Sy) (hV : IsPeriodic2D Nx Ny V)
    (hVne : ∀ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j ≠ 0) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
      ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ),
        V i j * swiftTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V i j =
      ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
        ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j * (ρ i j * m i j) := by
  set Fx := swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V
  set Fy := swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V
  set ρx := swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V
  set ρy := swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V
  set mx := swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V
  set my := swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V
  have hFx : IsPeriodic2D Nx Ny Fx := swiftDryFluxX2D_periodic hsh dt hρ hux huy hSx hSy hV
  have hFy : IsPeriodic2D Nx Ny Fy := swiftDryFluxY2D_periodic hsh dt hρ hux huy hSx hSy hV
  have hρx : IsPeriodic2D Nx Ny ρx := by
    have heq : ρx = fun i j ↦ ρ i j - dt * divX2D Fx Sx V i j :=
      funext fun i ↦ funext fun j ↦ swiftIntermDensityX2D_def subgrid ρ ux uy Sx Sy dt V i j
    rw [heq]; exact hρ.sub ((hFx.divX2D hSx hV).smul dt)
  have hρy : IsPeriodic2D Nx Ny ρy := by
    have heq : ρy = fun i j ↦ ρ i j - dt * divY2D Fy Sy V i j :=
      funext fun i ↦ funext fun j ↦ swiftIntermDensityY2D_def subgrid ρ ux uy Sx Sy dt V i j
    rw [heq]; exact hρ.sub ((hFy.divY2D hSy hV).smul dt)
  have hQx1 := ffslFluxX2D_periodic hsh dt hm hFx hSx (hρ.mul hV)
  have hQy1 := ffslFluxY2D_periodic hsh dt hm hFy hSy (hρ.mul hV)
  have hmx : IsPeriodic2D Nx Ny mx := by
    have heq : mx = fun i j ↦
        (ρ i j * m i j -
          dt * divX2D (ffslFluxX2D subgrid m Fx Sx dt (fun k l ↦ ρ k l * V k l)) Sx V i j) /
          ρx i j := rfl
    rw [heq]; exact ((hρ.mul hm).sub ((hQx1.divX2D hSx hV).smul dt)).div hρx
  have hmy : IsPeriodic2D Nx Ny my := by
    have heq : my = fun i j ↦
        (ρ i j * m i j -
          dt * divY2D (ffslFluxY2D subgrid m Fy Sy dt (fun k l ↦ ρ k l * V k l)) Sy V i j) /
          ρy i j := rfl
    rw [heq]; exact ((hρ.mul hm).sub ((hQy1.divY2D hSy hV).smul dt)).div hρy
  have hQx2 := ffslFluxX2D_periodic hsh dt hmy hFx hSx (hρy.mul hV)
  have hQy2 := ffslFluxY2D_periodic hsh dt hmx hFy hSy (hρx.mul hV)
  let QxAvg : ℤ → ℤ → ℝ := fun k l ↦
    (1 / 2 : ℝ) * (ffslFluxX2D subgrid m Fx Sx dt (fun a b ↦ ρ a b * V a b) k l +
      ffslFluxX2D subgrid my Fx Sx dt (fun a b ↦ ρy a b * V a b) k l)
  let QyAvg : ℤ → ℤ → ℝ := fun k l ↦
    (1 / 2 : ℝ) * (ffslFluxY2D subgrid m Fy Sy dt (fun a b ↦ ρ a b * V a b) k l +
      ffslFluxY2D subgrid mx Fy Sy dt (fun a b ↦ ρx a b * V a b) k l)
  have hform : ∀ i j : ℤ, swiftTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V i j =
      ρ i j * m i j - dt * divX2D QxAvg Sx V i j - dt * divY2D QyAvg Sy V i j := by
    intro i j
    rw [swiftTracerMassStep2D_def]; dsimp only [QxAvg, QyAvg]
    rw [divX2D_smul, divX2D_add, divY2D_smul, divY2D_add]
    ring
  simp_rw [hform]
  exact sum_mul_sub_div2D_periodic dt hNx hNy
    ((hQx1.add hQx2).smul (1 / 2 : ℝ)) ((hQy1.add hQy2).smul (1 / 2 : ℝ)) hSx hSy hVne

/-- Horizontal `x ↔ y` symmetry of 2D SWIFT density transport. -/
theorem swiftDensityStep2D_swap2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftDensityStep2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
        (swap2D Sy) (swap2D Sx) dt (swap2D V) i j =
      swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V j i := by
  have hFx : swiftDryFluxX2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
      (swap2D Sy) (swap2D Sx) dt (swap2D V) =
      swap2D (swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V) := rfl
  have hFy : swiftDryFluxY2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
      (swap2D Sy) (swap2D Sx) dt (swap2D V) =
      swap2D (swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V) := rfl
  rw [swiftDensityStep2D_eq_div_dryFlux, hFx, hFy, divX2D_swap2D, divY2D_swap2D,
    swiftDensityStep2D_eq_div_dryFlux, swap2D_apply]
  ring

/-- Horizontal `x ↔ y` symmetry of consistent 2D SWIFT tracer mixing-ratio transport. -/
theorem swiftTracerMixStep2D_swap2D (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftTracerMixStep2D subgrid (swap2D ρ) (swap2D m) (swap2D uy) (swap2D ux)
        (swap2D Sy) (swap2D Sx) dt (swap2D V) i j =
      swiftTracerMixStep2D subgrid ρ m ux uy Sx Sy dt V j i := by
  have hMass : swiftTracerMassStep2D subgrid (swap2D ρ) (swap2D m) (swap2D uy) (swap2D ux)
      (swap2D Sy) (swap2D Sx) dt (swap2D V) i j =
      swiftTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V j i := by
    rw [swiftTracerMassStep2D_eq_branch_avg, swiftTracerMassStep2D_eq_branch_avg]; dsimp only
    have hB1 : swiftInnerTracerY2D subgrid (swap2D ρ) (swap2D m) (swap2D uy) (swap2D ux)
          (swap2D Sy) (swap2D Sx) dt (swap2D V) i j -
        dt * divX2D (ffslFluxX2D subgrid
          (swiftInnerMixY2D subgrid (swap2D ρ) (swap2D m) (swap2D uy) (swap2D ux)
            (swap2D Sy) (swap2D Sx) dt (swap2D V))
          (swiftDryFluxX2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
            (swap2D Sy) (swap2D Sx) dt (swap2D V))
          (swap2D Sy) dt
          (fun k l ↦ swiftIntermDensityY2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
            (swap2D Sy) (swap2D Sx) dt (swap2D V) k l * swap2D V k l))
          (swap2D Sy) (swap2D V) i j =
        swiftInnerTracerX2D subgrid ρ m ux uy Sx Sy dt V j i -
        dt * divY2D (ffslFluxY2D subgrid
          (swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V)
          (swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V) Sy dt
          (fun k l ↦ swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V k l * V k l))
          Sy V j i := rfl
    have hB2 : swiftInnerTracerX2D subgrid (swap2D ρ) (swap2D m) (swap2D uy) (swap2D ux)
          (swap2D Sy) (swap2D Sx) dt (swap2D V) i j -
        dt * divY2D (ffslFluxY2D subgrid
          (swiftInnerMixX2D subgrid (swap2D ρ) (swap2D m) (swap2D uy) (swap2D ux)
            (swap2D Sy) (swap2D Sx) dt (swap2D V))
          (swiftDryFluxY2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
            (swap2D Sy) (swap2D Sx) dt (swap2D V))
          (swap2D Sx) dt
          (fun k l ↦ swiftIntermDensityX2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
            (swap2D Sy) (swap2D Sx) dt (swap2D V) k l * swap2D V k l))
          (swap2D Sx) (swap2D V) i j =
        swiftInnerTracerY2D subgrid ρ m ux uy Sx Sy dt V j i -
        dt * divX2D (ffslFluxX2D subgrid
          (swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V)
          (swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V) Sx dt
          (fun k l ↦ swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V k l * V k l))
          Sx V j i := rfl
    rw [hB1, hB2]; ring
  rw [swiftTracerMixStep2D_def, swiftTracerMixStep2D_def, hMass, swiftDensityStep2D_swap2D]

/-- Horizontal `x ↔ y` symmetry of 2D advective tracer SWIFT. -/
theorem swiftAdvTracerStep2D_swap2D (subgrid : SubgridScheme) (m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftAdvTracerStep2D subgrid (swap2D m) (swap2D uy) (swap2D ux)
        (swap2D Sy) (swap2D Sx) dt (swap2D V) i j =
      swiftAdvTracerStep2D subgrid m ux uy Sx Sy dt V j i := by
  have hNum : swiftAdvTracerNum2D subgrid (swap2D m) (swap2D uy) (swap2D ux)
      (swap2D Sy) (swap2D Sx) dt (swap2D V) i j =
      swiftAdvTracerNum2D subgrid m ux uy Sx Sy dt V j i := by
    rw [swiftAdvTracerNum2D_eq_swiftDensityStep2D, swiftDensityStep2D_swap2D,
      swiftAdvTracerNum2D_eq_swiftDensityStep2D]
  have hDen : swiftSigmaNext2D subgrid (swap2D uy) (swap2D ux) (swap2D Sy) (swap2D Sx)
      dt (swap2D V) i j = swiftSigmaNext2D subgrid ux uy Sx Sy dt V j i := by
    have hX : divX2D (ffslFluxX2D subgrid (fun _ _ ↦ 1) (swap2D uy) (swap2D Sy) dt (swap2D V))
        (swap2D Sy) (swap2D V) i j =
        divY2D (ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V) Sy V j i := rfl
    have hY : divY2D (ffslFluxY2D subgrid (fun _ _ ↦ 1) (swap2D ux) (swap2D Sx) dt (swap2D V))
        (swap2D Sx) (swap2D V) i j =
        divX2D (ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V) Sx V j i := rfl
    rw [swiftSigmaNext2D_def, swiftSigmaNext2D_def, hX, hY]; ring
  rw [swiftAdvTracerStep2D_def, swiftAdvTracerStep2D_def, hNum, hDen]

/-! ### 3.4.1 Divergence-Linearity -/

lemma swiftAdvDensityX2D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ux Sx V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hV : IsUniformlyPositive (fun k ↦ V k j))
    (hSx : ∀ k : ℤ, 0 < Sx k j) (hdt : 0 < dt)
    (hσx : swiftSigmaX2D subgrid ux Sx dt V i j ≠ 0) :
    swiftAdvDensityX2D subgrid (fun _ _ ↦ K) ux Sx dt V i j = K := by
  have hFK_i := ffslFluxX2D_const hconst K ux Sx dt V i j hV (hSx i) hdt
  have hFK_p := ffslFluxX2D_const hconst K ux Sx dt V (i - 1) j hV (hSx (i - 1)) hdt
  have hF1_i : ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V i j = ux i j := by
    simpa using ffslFluxX2D_const hconst 1 ux Sx dt V i j hV (hSx i) hdt
  have hF1_p : ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V (i - 1) j = ux (i - 1) j := by
    simpa using ffslFluxX2D_const hconst 1 ux Sx dt V (i - 1) j hV (hSx (i - 1)) hdt
  have hσ_eq : swiftSigmaX2D subgrid ux Sx dt V i j = 1 - dt * divX2D ux Sx V i j := by
    rw [swiftSigmaX2D_def, divX2D_eq_of_eq hF1_i hF1_p]
  have hI_eq : swiftInnerDensityX2D subgrid (fun _ _ ↦ K) ux Sx dt V i j =
      K * swiftSigmaX2D subgrid ux Sx dt V i j := by
    rw [swiftInnerDensityX2D_def, divX2D_eq_smul hFK_i hFK_p, hσ_eq]; ring
  rw [swiftAdvDensityX2D_def, hI_eq, mul_div_cancel_right₀ _ hσx]

lemma swiftAdvDensityY2D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {uy Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hV : IsUniformlyPositive (fun l ↦ V i l))
    (hSy : ∀ l : ℤ, 0 < Sy i l) (hdt : 0 < dt)
    (hσy : swiftSigmaY2D subgrid uy Sy dt V i j ≠ 0) :
    swiftAdvDensityY2D subgrid (fun _ _ ↦ K) uy Sy dt V i j = K := by
  have hFK_j := ffslFluxY2D_const hconst K uy Sy dt V i j hV (hSy j) hdt
  have hFK_p := ffslFluxY2D_const hconst K uy Sy dt V i (j - 1) hV (hSy (j - 1)) hdt
  have hF1_j : ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V i j = uy i j := by
    simpa using ffslFluxY2D_const hconst 1 uy Sy dt V i j hV (hSy j) hdt
  have hF1_p : ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V i (j - 1) = uy i (j - 1) := by
    simpa using ffslFluxY2D_const hconst 1 uy Sy dt V i (j - 1) hV (hSy (j - 1)) hdt
  have hσ_eq : swiftSigmaY2D subgrid uy Sy dt V i j = 1 - dt * divY2D uy Sy V i j := by
    rw [swiftSigmaY2D_def, divY2D_eq_of_eq hF1_j hF1_p]
  have hI_eq : swiftInnerDensityY2D subgrid (fun _ _ ↦ K) uy Sy dt V i j =
      K * swiftSigmaY2D subgrid uy Sy dt V i j := by
    rw [swiftInnerDensityY2D_def, divY2D_eq_smul hFK_j hFK_p, hσ_eq]; ring
  rw [swiftAdvDensityY2D_def, hI_eq, mul_div_cancel_right₀ _ hσy]

lemma swiftDryFluxX2D_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) (ux uy Sx Sy V : ℤ → ℤ → ℝ) (dt : ℝ) (i j : ℤ)
    (hV : IsUniformlyPositive2D V)
    (hVy : IsUniformlyPositive (fun k ↦ swiftSigmaY2D subgrid uy Sy dt V k j * V k j))
    (hSx : 0 < Sx i j) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hσy : ∀ k : ℤ, swiftSigmaY2D subgrid uy Sy dt V k j ≠ 0) :
    swiftDryFluxX2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V i j = K * ux i j := by
  have hAy : (fun k ↦ swiftAdvDensityY2D subgrid (fun _ _ ↦ K) uy Sy dt V k j) = fun _ ↦ K :=
    funext fun k ↦ swiftAdvDensityY2D_const hconst K k j (hV.col k) (fun l ↦ hSy k l) hdt (hσy k)
  rw [swiftDryFluxX2D_def, ffslFluxX2D_const hconst K ux Sx dt V i j (hV.row j) hSx hdt,
    ffslFluxX2D_def, hAy,
    ffslFlux1D_const hconst K (fun k ↦ ux k j) (fun k ↦ Sx k j) dt _ i hVy hSx hdt]
  ring

lemma swiftDryFluxY2D_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) (ux uy Sx Sy V : ℤ → ℤ → ℝ) (dt : ℝ) (i j : ℤ)
    (hV : IsUniformlyPositive2D V)
    (hVx : IsUniformlyPositive (fun l ↦ swiftSigmaX2D subgrid ux Sx dt V i l * V i l))
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : 0 < Sy i j) (hdt : 0 < dt)
    (hσx : ∀ l : ℤ, swiftSigmaX2D subgrid ux Sx dt V i l ≠ 0) :
    swiftDryFluxY2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V i j = K * uy i j := by
  have hAx : (fun l ↦ swiftAdvDensityX2D subgrid (fun _ _ ↦ K) ux Sx dt V i l) = fun _ ↦ K :=
    funext fun l ↦ swiftAdvDensityX2D_const hconst K i l (hV.row l) (fun k ↦ hSx k l) hdt (hσx l)
  rw [swiftDryFluxY2D_def, ffslFluxY2D_const hconst K uy Sy dt V i j (hV.col i) hSy hdt,
    ffslFluxY2D_def, hAx,
    ffslFlux1D_const hconst K (fun l ↦ uy i l) (fun l ↦ Sy i l) dt _ j hVx hSy hdt]
  ring

/-- Divergence-linearity of 2D SWIFT density transport: on a spatially constant initial density
`\rho \equiv K`, `\rho^{n+1} = K (1 - \Delta t \nabla \cdot \mathbf{u})`. -/
theorem swiftDensityStep2D_divergence_linear {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hV : IsUniformlyPositive2D V)
    (hσxPos : IsUniformlyPositive2D (swiftSigmaX2D subgrid ux Sx dt V))
    (hσyPos : IsUniformlyPositive2D (swiftSigmaY2D subgrid uy Sy dt V))
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt) :
    swiftDensityStep2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V i j =
      K * (1 - dt * div2D ux uy Sx Sy V i j) := by
  have hVx := (hσxPos.mul hV).col i
  have hVy := (hσyPos.mul hV).row j
  have hFx_i := swiftDryFluxX2D_const hconst K ux uy Sx Sy V dt i j hV hVy (hSx i j) hSy hdt
    (fun k ↦ hσyPos.ne_zero k j)
  have hFx_p := swiftDryFluxX2D_const hconst K ux uy Sx Sy V dt (i - 1) j hV hVy
    (hSx (i - 1) j) hSy hdt (fun k ↦ hσyPos.ne_zero k j)
  have hFy_j := swiftDryFluxY2D_const hconst K ux uy Sx Sy V dt i j hV hVx hSx (hSy i j) hdt
    (fun l ↦ hσxPos.ne_zero i l)
  have hFy_p := swiftDryFluxY2D_const hconst K ux uy Sx Sy V dt i (j - 1) hV hVx hSx
    (hSy i (j - 1)) hdt (fun l ↦ hσxPos.ne_zero i l)
  rw [swiftDensityStep2D_eq_div_dryFlux, divX2D_eq_smul hFx_i hFx_p,
    divY2D_eq_smul hFy_j hFy_p, div2D_def]
  ring

/-- Under a discrete divergence-free velocity field (`\nabla \cdot \mathbf{u} = 0`), 2D SWIFT
preserves any spatially constant density `K`. -/
theorem swiftDensityStep2D_const_of_div2D_zero {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hV : IsUniformlyPositive2D V)
    (hσxPos : IsUniformlyPositive2D (swiftSigmaX2D subgrid ux Sx dt V))
    (hσyPos : IsUniformlyPositive2D (swiftSigmaY2D subgrid uy Sy dt V))
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hdiv0 : div2D ux uy Sx Sy V i j = 0) :
    swiftDensityStep2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V i j = K := by
  rw [swiftDensityStep2D_divergence_linear hconst K i j hV hσxPos hσyPos hSx hSy hdt, hdiv0]; ring

/-! ### 3.4.2 Tracer Consistency -/

lemma swiftInnerTracerX2D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hMx : IsUniformlyPositive (fun k ↦ ρ k j * V k j))
    (hSx : ∀ k : ℤ, 0 < Sx k j) (hdt : 0 < dt) :
    swiftInnerTracerX2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V i j =
      K * swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i j := by
  set Fx := swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V
  have hQi := ffslFluxX2D_const hconst K Fx Sx dt (fun k l ↦ ρ k l * V k l) i j hMx (hSx i) hdt
  have hQp := ffslFluxX2D_const hconst K Fx Sx dt (fun k l ↦ ρ k l * V k l) (i - 1) j hMx
    (hSx (i - 1)) hdt
  rw [swiftInnerTracerX2D_def, swiftIntermDensityX2D_def]; dsimp only
  rw [divX2D_eq_smul hQi hQp]; ring

lemma swiftInnerTracerY2D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hMy : IsUniformlyPositive (fun l ↦ ρ i l * V i l))
    (hSy : ∀ l : ℤ, 0 < Sy i l) (hdt : 0 < dt) :
    swiftInnerTracerY2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V i j =
      K * swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V i j := by
  set Fy := swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V
  have hQj := ffslFluxY2D_const hconst K Fy Sy dt (fun k l ↦ ρ k l * V k l) i j hMy (hSy j) hdt
  have hQp := ffslFluxY2D_const hconst K Fy Sy dt (fun k l ↦ ρ k l * V k l) i (j - 1) hMy
    (hSy (j - 1)) hdt
  rw [swiftInnerTracerY2D_def, swiftIntermDensityY2D_def]; dsimp only
  rw [divY2D_eq_smul hQj hQp]; ring

lemma swiftInnerMixX2D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hMx : IsUniformlyPositive (fun k ↦ ρ k j * V k j))
    (hSx : ∀ k : ℤ, 0 < Sx k j) (hdt : 0 < dt)
    (hρx : swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i j ≠ 0) :
    swiftInnerMixX2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V i j = K := by
  rw [swiftInnerMixX2D_def, swiftInnerTracerX2D_const hconst K i j hMx hSx hdt,
    mul_div_cancel_right₀ _ hρx]

lemma swiftInnerMixY2D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hMy : IsUniformlyPositive (fun l ↦ ρ i l * V i l))
    (hSy : ∀ l : ℤ, 0 < Sy i l) (hdt : 0 < dt)
    (hρy : swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V i j ≠ 0) :
    swiftInnerMixY2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V i j = K := by
  rw [swiftInnerMixY2D_def, swiftInnerTracerY2D_const hconst K i j hMy hSy hdt,
    mul_div_cancel_right₀ _ hρy]

/-- Tracer mass consistency of 2D SWIFT: on a spatially constant mixing ratio `m \equiv K`,
`(\rho m)^{n+1} = K \rho^{n+1}`. -/
theorem swiftTracerMassStep2D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hM : IsUniformlyPositive2D (fun k l ↦ ρ k l * V k l))
    (hMx : IsUniformlyPositive (fun l ↦
      swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i l * V i l))
    (hMy : IsUniformlyPositive (fun k ↦
      swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V k j * V k j))
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hρx : ∀ l : ℤ, swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i l ≠ 0)
    (hρy : ∀ k : ℤ, swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V k j ≠ 0) :
    swiftTracerMassStep2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V i j =
      K * swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j := by
  set Fx := swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V
  set Fy := swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V
  have hmy : (fun k ↦ swiftInnerMixY2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V k j) =
      fun _ ↦ K :=
    funext fun k ↦ swiftInnerMixY2D_const hconst K k j (hM.col k) (fun l ↦ hSy k l) hdt (hρy k)
  have hmx : (fun l ↦ swiftInnerMixX2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V i l) =
      fun _ ↦ K :=
    funext fun l ↦ swiftInnerMixX2D_const hconst K i l (hM.row l) (fun k ↦ hSx k l) hdt (hρx l)
  have hQx1_i := ffslFluxX2D_const hconst K Fx Sx dt (fun k l ↦ ρ k l * V k l) i j
    (hM.row j) (hSx i j) hdt
  have hQx1_p := ffslFluxX2D_const hconst K Fx Sx dt (fun k l ↦ ρ k l * V k l) (i - 1) j
    (hM.row j) (hSx (i - 1) j) hdt
  have hQx2_i : ffslFluxX2D subgrid (swiftInnerMixY2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V)
      Fx Sx dt (fun k l ↦ swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V k l * V k l) i j =
      K * Fx i j := by
    rw [ffslFluxX2D_def, hmy]
    exact ffslFlux1D_const hconst K (fun k ↦ Fx k j) (fun k ↦ Sx k j) dt _ i hMy (hSx i j) hdt
  have hQx2_p : ffslFluxX2D subgrid (swiftInnerMixY2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V)
      Fx Sx dt (fun k l ↦ swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V k l * V k l)
      (i - 1) j = K * Fx (i - 1) j := by
    rw [ffslFluxX2D_def, hmy]
    exact ffslFlux1D_const hconst K (fun k ↦ Fx k j) (fun k ↦ Sx k j) dt _ (i - 1)
      hMy (hSx (i - 1) j) hdt
  have hQy1_j := ffslFluxY2D_const hconst K Fy Sy dt (fun k l ↦ ρ k l * V k l) i j
    (hM.col i) (hSy i j) hdt
  have hQy1_p := ffslFluxY2D_const hconst K Fy Sy dt (fun k l ↦ ρ k l * V k l) i (j - 1)
    (hM.col i) (hSy i (j - 1)) hdt
  have hQy2_j : ffslFluxY2D subgrid (swiftInnerMixX2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V)
      Fy Sy dt (fun k l ↦ swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V k l * V k l) i j =
      K * Fy i j := by
    rw [ffslFluxY2D_def, hmx]
    exact ffslFlux1D_const hconst K (fun l ↦ Fy i l) (fun l ↦ Sy i l) dt _ j hMx (hSy i j) hdt
  have hQy2_p : ffslFluxY2D subgrid (swiftInnerMixX2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V)
      Fy Sy dt (fun k l ↦ swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V k l * V k l)
      i (j - 1) = K * Fy i (j - 1) := by
    rw [ffslFluxY2D_def, hmx]
    exact ffslFlux1D_const hconst K (fun l ↦ Fy i l) (fun l ↦ Sy i l) dt _ (j - 1)
      hMx (hSy i (j - 1)) hdt
  rw [swiftTracerMassStep2D_def, swiftDensityStep2D_eq_div_dryFlux]; dsimp only
  rw [divX2D_eq_smul hQx1_i hQx1_p, divX2D_eq_smul hQx2_i hQx2_p,
    divY2D_eq_smul hQy1_j hQy1_p, divY2D_eq_smul hQy2_j hQy2_p]
  ring

/-- Tracer consistency of 2D SWIFT: a spatially constant mixing ratio `m \equiv K` is preserved
identically (`m^{n+1} = K`). -/
theorem swiftTracerMixStep2D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hM : IsUniformlyPositive2D (fun k l ↦ ρ k l * V k l))
    (hMx : IsUniformlyPositive (fun l ↦
      swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i l * V i l))
    (hMy : IsUniformlyPositive (fun k ↦
      swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V k j * V k j))
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hρx : ∀ l : ℤ, swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i l ≠ 0)
    (hρy : ∀ k : ℤ, swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V k j ≠ 0)
    (hρNext : swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j ≠ 0) :
    swiftTracerMixStep2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V i j = K := by
  rw [swiftTracerMixStep2D_def,
    swiftTracerMassStep2D_const hconst K i j hM hMx hMy hSx hSy hdt hρx hρy,
    mul_div_cancel_right₀ _ hρNext]

/-! ### 3.4.3 Arbitrary-Courant 2D Monotonicity & Positivity Preservation -/

/-- Each inner `x`-step mixing-ratio update `m^x` in 2D SWIFT is an exact 1D conservative FFSL
mixing-ratio update `tracerMixStep1D` along row `j` with dry flux `F^x`. -/
lemma swiftInnerMixX2D_eq_tracerMixStep1D (subgrid : SubgridScheme)
    (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V i j =
      tracerMixStep1D subgrid (fun k ↦ ρ k j) (fun k ↦ m k j)
        (fun k ↦ swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V k j)
        (fun k ↦ Sx k j) dt (fun k ↦ V k j) i := rfl

/-- Each inner `y`-step mixing-ratio update `m^y` in 2D SWIFT is an exact 1D conservative FFSL
mixing-ratio update `tracerMixStep1D` along column `i` with dry flux `F^y`. -/
lemma swiftInnerMixY2D_eq_tracerMixStep1D (subgrid : SubgridScheme)
    (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V i j =
      tracerMixStep1D subgrid (fun l ↦ ρ i l) (fun l ↦ m i l)
        (fun l ↦ swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V i l)
        (fun l ↦ Sy i l) dt (fun l ↦ V i l) j := rfl

/-- Structural convex-combination decomposition of 2D SWIFT: whenever the intermediate 1D densities
`\rho^x_{i,j}` and `\rho^y_{i,j}` are nonzero, the final 2D SWIFT mixing ratio `m^{n+1}_{i,j}` is
the exact arithmetic mean of two 1D conservative FFSL mixing-ratio updates applied to
`(\rho^y, m^y)` along `x` and to `(\rho^x, m^x)` along `y`. -/
theorem swiftTracerMixStep2D_eq_avg_tracerMixStep1D (subgrid : SubgridScheme)
    (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ)
    (hρx : swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i j ≠ 0)
    (hρy : swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V i j ≠ 0) :
    swiftTracerMixStep2D subgrid ρ m ux uy Sx Sy dt V i j =
      let Fx := swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V
      let Fy := swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V
      let ρx := swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V
      let ρy := swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V
      let mx := swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V
      let my := swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V
      (1 / 2 : ℝ) *
        (tracerMixStep1D subgrid (fun k ↦ ρy k j) (fun k ↦ my k j) (fun k ↦ Fx k j)
            (fun k ↦ Sx k j) dt (fun k ↦ V k j) i +
         tracerMixStep1D subgrid (fun l ↦ ρx i l) (fun l ↦ mx i l) (fun l ↦ Fy i l)
            (fun l ↦ Sy i l) dt (fun l ↦ V i l) j) := by
  have hTy : swiftInnerTracerY2D subgrid ρ m ux uy Sx Sy dt V i j =
      swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V i j *
        swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V i j := by
    rw [swiftInnerMixY2D_def, mul_div_cancel₀ _ hρy]
  have hTx : swiftInnerTracerX2D subgrid ρ m ux uy Sx Sy dt V i j =
      swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i j *
        swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V i j := by
    rw [swiftInnerMixX2D_def, mul_div_cancel₀ _ hρx]
  have hDenY : swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V i j -
      dt * div1D (fun k ↦ swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V k j)
        (fun k ↦ Sx k j) (fun k ↦ V k j) i =
      swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j := by
    rw [← divX2D_def, swiftIntermDensityY2D_sub_divX2D]
  have hDenX : swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i j -
      dt * div1D (fun l ↦ swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V i l)
        (fun l ↦ Sy i l) (fun l ↦ V i l) j =
      swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j := by
    rw [← divY2D_def, swiftIntermDensityX2D_sub_divY2D]
  rw [swiftTracerMixStep2D_def, swiftTracerMassStep2D_eq_branch_avg]; dsimp only
  rw [hTy, hTx]
  simp only [tracerMixStep1D_def, tracerMassStep1D_def, hDenY, hDenX,
    divX2D_def, divY2D_def, ffslFluxX2D_def, ffslFluxY2D_def]
  ring

/-- Arbitrary-Courant 2D monotonicity theorem for consistent SWIFT tracer transport: for any
cell-average-preserving, range-bounded 1D subgrid scheme (including `ppmLimitedSubgrid` and
`upwindSubgrid`), any Courant number, and any positive mesh and dry-mass states (`\rho V`,
`\rho^x V`, `\rho^y V`, and `\rho^{n+1}_{i,j} > 0`), if `mMin ≤ m k l ≤ mMax` everywhere, then
`mMin ≤ m^{n+1}_{i,j} ≤ mMax`. -/
theorem swiftTracerMixStep2D_mem_Icc {subgrid : SubgridScheme}
    (havg : IsCellAvgSubgrid subgrid) (hrange : IsRangeBoundedSubgrid subgrid)
    {ρ m ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ} {i j : ℤ} {mMin mMax : ℝ}
    (hM : IsUniformlyPositive2D (fun k l ↦ ρ k l * V k l))
    (hMx : IsUniformlyPositive (fun l ↦
      swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i l * V i l))
    (hMy : IsUniformlyPositive (fun k ↦
      swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V k j * V k j))
    (hV : ∀ k l : ℤ, 0 < V k l)
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hm : ∀ k l : ℤ, mMin ≤ m k l ∧ m k l ≤ mMax)
    (hρNext : 0 < swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j) :
    mMin ≤ swiftTracerMixStep2D subgrid ρ m ux uy Sx Sy dt V i j ∧
      swiftTracerMixStep2D subgrid ρ m ux uy Sx Sy dt V i j ≤ mMax := by
  have hρx_pos : ∀ l : ℤ, 0 < swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i l :=
    fun l ↦ pos_of_mul_pos_left (hMx.pos l) (hV i l).le
  have hρy_pos : ∀ k : ℤ, 0 < swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V k j :=
    fun k ↦ pos_of_mul_pos_left (hMy.pos k) (hV k j).le
  have hmx_bounds : ∀ l : ℤ,
      mMin ≤ swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V i l ∧
        swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V i l ≤ mMax := by
    intro l
    rw [swiftInnerMixX2D_eq_tracerMixStep1D]
    refine tracerMixStep1D_mem_Icc havg hrange (hM.row l) (hV i l) (fun k ↦ hSx k l) hdt
      (fun k ↦ hm k l) ?_
    rw [← divX2D_def, ← swiftIntermDensityX2D_def]; exact hρx_pos l
  have hmy_bounds : ∀ k : ℤ,
      mMin ≤ swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V k j ∧
        swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V k j ≤ mMax := by
    intro k
    rw [swiftInnerMixY2D_eq_tracerMixStep1D]
    refine tracerMixStep1D_mem_Icc havg hrange (hM.col k) (hV k j) (fun l ↦ hSy k l) hdt
      (fun l ↦ hm k l) ?_
    rw [← divY2D_def, ← swiftIntermDensityY2D_def]; exact hρy_pos k
  have hb1 := tracerMixStep1D_mem_Icc havg hrange hMy (hV i j) (fun k ↦ hSx k j) hdt hmy_bounds
    (by rw [← divX2D_def, swiftIntermDensityY2D_sub_divX2D]; exact hρNext)
  have hb2 := tracerMixStep1D_mem_Icc havg hrange hMx (hV i j) (fun l ↦ hSy i l) hdt hmx_bounds
    (by rw [← divY2D_def, swiftIntermDensityX2D_sub_divY2D]; exact hρNext)
  rw [swiftTracerMixStep2D_eq_avg_tracerMixStep1D subgrid ρ m ux uy Sx Sy dt V i j
    (hρx_pos j).ne' (hρy_pos i).ne']
  dsimp only
  exact ⟨by linarith [hb1.1, hb2.1], by linarith [hb1.2, hb2.2]⟩

/-- Arbitrary-Courant 2D SWIFT monotonicity theorem specialized to `ppmLimitedSubgrid`. -/
theorem swiftTracerMixStep2D_ppmLimited_mem_Icc
    {ρ m ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ} {i j : ℤ} {mMin mMax : ℝ}
    (hM : IsUniformlyPositive2D (fun k l ↦ ρ k l * V k l))
    (hMx : IsUniformlyPositive (fun l ↦
      swiftIntermDensityX2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V i l * V i l))
    (hMy : IsUniformlyPositive (fun k ↦
      swiftIntermDensityY2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V k j * V k j))
    (hV : ∀ k l : ℤ, 0 < V k l)
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hm : ∀ k l : ℤ, mMin ≤ m k l ∧ m k l ≤ mMax)
    (hρNext : 0 < swiftDensityStep2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V i j) :
    mMin ≤ swiftTracerMixStep2D ppmLimitedSubgrid ρ m ux uy Sx Sy dt V i j ∧
      swiftTracerMixStep2D ppmLimitedSubgrid ρ m ux uy Sx Sy dt V i j ≤ mMax :=
  swiftTracerMixStep2D_mem_Icc isCellAvgSubgrid_ppmLimited isRangeBoundedSubgrid_ppmLimited
    hM hMx hMy hV hSx hSy hdt hm hρNext

/-- Arbitrary-Courant 2D SWIFT positivity preservation specialized to `ppmLimitedSubgrid` without
requiring a global upper bound on `m`. -/
theorem swiftTracerMixStep2D_ppmLimited_nonneg
    {ρ m ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ} {i j : ℤ}
    (hM : IsUniformlyPositive2D (fun k l ↦ ρ k l * V k l))
    (hMx : IsUniformlyPositive (fun l ↦
      swiftIntermDensityX2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V i l * V i l))
    (hMy : IsUniformlyPositive (fun k ↦
      swiftIntermDensityY2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V k j * V k j))
    (hV : ∀ k l : ℤ, 0 < V k l)
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hm : ∀ k l : ℤ, 0 ≤ m k l)
    (hρNext : 0 < swiftDensityStep2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V i j) :
    0 ≤ swiftTracerMixStep2D ppmLimitedSubgrid ρ m ux uy Sx Sy dt V i j := by
  have hρx_pos : ∀ l : ℤ, 0 < swiftIntermDensityX2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V i l :=
    fun l ↦ pos_of_mul_pos_left (hMx.pos l) (hV i l).le
  have hρy_pos : ∀ k : ℤ, 0 < swiftIntermDensityY2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V k j :=
    fun k ↦ pos_of_mul_pos_left (hMy.pos k) (hV k j).le
  have hmx_nonneg : ∀ l : ℤ, 0 ≤ swiftInnerMixX2D ppmLimitedSubgrid ρ m ux uy Sx Sy dt V i l := by
    intro l
    rw [swiftInnerMixX2D_eq_tracerMixStep1D]
    refine tracerMixStep1D_ppmLimited_nonneg (hM.row l) (hV i l) (fun k ↦ hSx k l) hdt
      (fun k ↦ hm k l) ?_
    rw [← divX2D_def, ← swiftIntermDensityX2D_def]; exact hρx_pos l
  have hmy_nonneg : ∀ k : ℤ, 0 ≤ swiftInnerMixY2D ppmLimitedSubgrid ρ m ux uy Sx Sy dt V k j := by
    intro k
    rw [swiftInnerMixY2D_eq_tracerMixStep1D]
    refine tracerMixStep1D_ppmLimited_nonneg (hM.col k) (hV k j) (fun l ↦ hSy k l) hdt
      (fun l ↦ hm k l) ?_
    rw [← divY2D_def, ← swiftIntermDensityY2D_def]; exact hρy_pos k
  have hb1 := tracerMixStep1D_ppmLimited_nonneg hMy (hV i j) (fun k ↦ hSx k j) hdt hmy_nonneg
    (by rw [← divX2D_def, swiftIntermDensityY2D_sub_divX2D]; exact hρNext)
  have hb2 := tracerMixStep1D_ppmLimited_nonneg hMx (hV i j) (fun l ↦ hSy i l) hdt hmx_nonneg
    (by rw [← divY2D_def, swiftIntermDensityX2D_sub_divY2D]; exact hρNext)
  rw [swiftTracerMixStep2D_eq_avg_tracerMixStep1D ppmLimitedSubgrid ρ m ux uy Sx Sy dt V i j
    (hρx_pos j).ne' (hρy_pos i).ne']
  dsimp only
  linarith

/-- Arbitrary-Courant 2D monotonicity theorem for advective tracer SWIFT (`swiftAdvTracerStep2D`)
with `ppmLimitedSubgrid`. -/
theorem swiftAdvTracerStep2D_ppmLimited_mem_Icc
    {m ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ} {i j : ℤ} {mMin mMax : ℝ}
    (hV : IsUniformlyPositive2D V)
    (hσxPos : IsUniformlyPositive2D (swiftSigmaX2D ppmLimitedSubgrid ux Sx dt V))
    (hσyPos : IsUniformlyPositive2D (swiftSigmaY2D ppmLimitedSubgrid uy Sy dt V))
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hm : ∀ k l : ℤ, mMin ≤ m k l ∧ m k l ≤ mMax)
    (hσNext : 0 < swiftSigmaNext2D ppmLimitedSubgrid ux uy Sx Sy dt V i j) :
    mMin ≤ swiftAdvTracerStep2D ppmLimitedSubgrid m ux uy Sx Sy dt V i j ∧
      swiftAdvTracerStep2D ppmLimitedSubgrid m ux uy Sx Sy dt V i j ≤ mMax := by
  rw [swiftAdvTracerStep2D_eq_swiftTracerMixStep2D_one isConstPreservingSubgrid_ppmLimited
    m i j hV hσxPos hσyPos hSx hSy hdt]
  have h1V : (fun k l : ℤ ↦ (1 : ℝ) * V k l) = V := by ext k l; simp
  have hVx := hσxPos.mul hV
  have hVy := hσyPos.mul hV
  have hρx : (fun l ↦ swiftIntermDensityX2D ppmLimitedSubgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V i l *
      V i l) = fun l ↦ swiftSigmaX2D ppmLimitedSubgrid ux Sx dt V i l * V i l :=
    funext fun l ↦ by
      rw [swiftIntermDensityX2D_one isConstPreservingSubgrid_ppmLimited ux uy Sx Sy V dt i l
        (hV.row l) (hVy.row l) (fun k ↦ hSx k l) hdt (fun k ↦ hσyPos.ne_zero k l)]
  have hρy : (fun k ↦ swiftIntermDensityY2D ppmLimitedSubgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V k j *
      V k j) = fun k ↦ swiftSigmaY2D ppmLimitedSubgrid uy Sy dt V k j * V k j :=
    funext fun k ↦ by
      rw [swiftIntermDensityY2D_one isConstPreservingSubgrid_ppmLimited ux uy Sx Sy V dt k j
        (hV.col k) (hVx.col k) (fun l ↦ hSy k l) hdt (fun l ↦ hσxPos.ne_zero k l)]
  have hDen := swiftDensityStep2D_one_eq_swiftSigmaNext2D isConstPreservingSubgrid_ppmLimited
    ux uy Sx Sy V dt i j hV (hVx.col i) (hVy.row j) hSx hSy hdt
    (fun l ↦ hσxPos.ne_zero i l) (fun k ↦ hσyPos.ne_zero k j)
  exact swiftTracerMixStep2D_ppmLimited_mem_Icc
    (by rw [h1V]; exact hV)
    (by rw [hρx]; exact hVx.col i)
    (by rw [hρy]; exact hVy.row j)
    hV.pos hSx hSy hdt hm (by rw [hDen]; exact hσNext)

/-! ### 3.4.4 Relationship to COSMIC & Linear Stability Reduction -/

/-- Exact identity between the COSMIC inner `x`-half-step `\rho_A^{x/2}` and the arithmetic mean
of `\rho^n` and the SWIFT inner `x`-advective state `\rho_A^x`. -/
theorem cosmicInnerX2D_eq_avg_swiftAdvDensityX2D (subgrid : SubgridScheme)
    (ρ ux Sx : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicInnerX2D subgrid ρ ux Sx dt V i j =
      (1 / 2 : ℝ) * ρ i j + (1 / 2 : ℝ) * swiftAdvDensityX2D subgrid ρ ux Sx dt V i j := by
  simp only [cosmicInnerX2D_def, advIncX2D_def, advectiveIncrement1D_def,
    swiftAdvDensityX2D_def, swiftInnerDensityX2D_def, swiftSigmaX2D_def,
    divX2D_def, ffslFluxX2D_def]
  ring

/-- Exact identity between the COSMIC inner `y`-half-step `\rho_A^{y/2}` and the arithmetic mean
of `\rho^n` and the SWIFT inner `y`-advective state `\rho_A^y`. -/
theorem cosmicInnerY2D_eq_avg_swiftAdvDensityY2D (subgrid : SubgridScheme)
    (ρ uy Sy : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicInnerY2D subgrid ρ uy Sy dt V i j =
      (1 / 2 : ℝ) * ρ i j + (1 / 2 : ℝ) * swiftAdvDensityY2D subgrid ρ uy Sy dt V i j := by
  simp only [cosmicInnerY2D_def, advIncY2D_def, advectiveIncrement1D_def,
    swiftAdvDensityY2D_def, swiftInnerDensityY2D_def, swiftSigmaY2D_def,
    divY2D_def, ffslFluxY2D_def]
  ring

/-- Four-flux expansion of 2D COSMIC density transport when the 1D subgrid reconstruction is
linear (`IsLinearSubgrid`, e.g. `ppmUnlimitedSubgrid`). -/
theorem cosmicDensityStep2D_linear_eq_four_flux {subgrid : SubgridScheme}
    (hlin : IsLinearSubgrid subgrid) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicDensityStep2D subgrid ρ ux uy Sx Sy dt V i j =
      ρ i j -
        (dt / 2) * divX2D (ffslFluxX2D subgrid ρ ux Sx dt V) Sx V i j -
        (dt / 2) * divX2D
          (ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid ρ uy Sy dt V) ux Sx dt V) Sx V i j -
        (dt / 2) * divY2D (ffslFluxY2D subgrid ρ uy Sy dt V) Sy V i j -
        (dt / 2) * divY2D
          (ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid ρ ux Sx dt V) uy Sy dt V) Sy V i j := by
  have hInY : cosmicInnerY2D subgrid ρ uy Sy dt V =
      fun k l ↦ (1 / 2 : ℝ) * ρ k l + (1 / 2 : ℝ) * swiftAdvDensityY2D subgrid ρ uy Sy dt V k l :=
    funext fun k ↦ funext fun l ↦ cosmicInnerY2D_eq_avg_swiftAdvDensityY2D subgrid ρ uy Sy dt V k l
  have hInX : cosmicInnerX2D subgrid ρ ux Sx dt V =
      fun k l ↦ (1 / 2 : ℝ) * ρ k l + (1 / 2 : ℝ) * swiftAdvDensityX2D subgrid ρ ux Sx dt V k l :=
    funext fun k ↦ funext fun l ↦ cosmicInnerX2D_eq_avg_swiftAdvDensityX2D subgrid ρ ux Sx dt V k l
  have hFx : cosmicDryFluxX2D subgrid ρ ux uy Sx Sy dt V =
      fun k l ↦ (1 / 2 : ℝ) * ffslFluxX2D subgrid ρ ux Sx dt V k l +
        (1 / 2 : ℝ) *
          ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid ρ uy Sy dt V) ux Sx dt V k l := by
    ext k l
    rw [cosmicDryFluxX2D_def, hInY,
      ffslFluxX2D_linear hlin (1 / 2) (1 / 2) ρ (swiftAdvDensityY2D subgrid ρ uy Sy dt V)]
  have hFy : cosmicDryFluxY2D subgrid ρ ux uy Sx Sy dt V =
      fun k l ↦ (1 / 2 : ℝ) * ffslFluxY2D subgrid ρ uy Sy dt V k l +
        (1 / 2 : ℝ) *
          ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid ρ ux Sx dt V) uy Sy dt V k l := by
    ext k l
    rw [cosmicDryFluxY2D_def, hInX,
      ffslFluxY2D_linear hlin (1 / 2) (1 / 2) ρ (swiftAdvDensityX2D subgrid ρ ux Sx dt V)]
  rw [cosmicDensityStep2D_def, hFx, hFy, divX2D_add, divX2D_smul, divX2D_smul,
    divY2D_add, divY2D_smul, divY2D_smul]
  ring

private lemma swiftSigmaX2D_eq_one_of_divX2D_zero {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) {ux Sx V : ℤ → ℤ → ℝ} {dt : ℝ}
    (hV : IsUniformlyPositive2D V) (hSx : ∀ k l : ℤ, 0 < Sx k l) (hdt : 0 < dt)
    (hdivX : ∀ k l : ℤ, divX2D ux Sx V k l = 0) :
    swiftSigmaX2D subgrid ux Sx dt V = fun _ _ ↦ 1 := by
  ext k l
  have h1 : ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V k l = ux k l := by
    simpa using ffslFluxX2D_const hconst 1 ux Sx dt V k l (hV.row l) (hSx k l) hdt
  have h2 : ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V (k - 1) l = ux (k - 1) l := by
    simpa using ffslFluxX2D_const hconst 1 ux Sx dt V (k - 1) l (hV.row l) (hSx (k - 1) l) hdt
  rw [swiftSigmaX2D_def, divX2D_eq_of_eq h1 h2, hdivX]; ring

private lemma swiftSigmaY2D_eq_one_of_divY2D_zero {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) {uy Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (hV : IsUniformlyPositive2D V) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hdivY : ∀ k l : ℤ, divY2D uy Sy V k l = 0) :
    swiftSigmaY2D subgrid uy Sy dt V = fun _ _ ↦ 1 := by
  ext k l
  have h1 : ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V k l = uy k l := by
    simpa using ffslFluxY2D_const hconst 1 uy Sy dt V k l (hV.col k) (hSy k l) hdt
  have h2 : ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V k (l - 1) = uy k (l - 1) := by
    simpa using ffslFluxY2D_const hconst 1 uy Sy dt V k (l - 1) (hV.col k) (hSy k (l - 1)) hdt
  rw [swiftSigmaY2D_def, divY2D_eq_of_eq h1 h2, hdivY]; ring

/-- Linear stability reduction for density: when the 1D subgrid reconstruction is linear and
constant-preserving (such as `ppmUnlimitedSubgrid`) and the directional velocity divergences vanish
(`\nabla_x \cdot u^x = 0` and `\nabla_y \cdot u^y = 0`), 2D SWIFT density transport coincides
identically with 2D COSMIC density transport. -/
theorem cosmicDensityStep2D_eq_swiftDensityStep2D_of_div_zero {subgrid : SubgridScheme}
    (hlin : IsLinearSubgrid subgrid) (hconst : IsConstPreservingSubgrid subgrid)
    (ρ : ℤ → ℤ → ℝ) {ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ} (i j : ℤ)
    (hV : IsUniformlyPositive2D V)
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hdivX : ∀ k l : ℤ, divX2D ux Sx V k l = 0)
    (hdivY : ∀ k l : ℤ, divY2D uy Sy V k l = 0) :
    cosmicDensityStep2D subgrid ρ ux uy Sx Sy dt V i j =
      swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j := by
  have hσx := swiftSigmaX2D_eq_one_of_divX2D_zero hconst hV hSx hdt hdivX
  have hσy := swiftSigmaY2D_eq_one_of_divY2D_zero hconst hV hSy hdt hdivY
  have hVx : (fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l) = V := by
    ext k l; rw [hσx]; simp
  have hVy : (fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l) = V := by
    ext k l; rw [hσy]; simp
  rw [cosmicDensityStep2D_linear_eq_four_flux hlin, swiftDensityStep2D_eq_four_flux, hVx, hVy]

/-- Spatially constant wind specialization of
`cosmicDensityStep2D_eq_swiftDensityStep2D_of_div_zero` on a uniform-area mesh (`ux ≡ ux₀`,
`uy ≡ uy₀`, `Sx ≡ Sx₀`, `Sy ≡ Sy₀`): 2D SWIFT and 2D COSMIC have identical linear von Neumann
stability properties. -/
theorem cosmicDensityStep2D_eq_swiftDensityStep2D_const_wind {subgrid : SubgridScheme}
    (hlin : IsLinearSubgrid subgrid) (hconst : IsConstPreservingSubgrid subgrid)
    (ρ : ℤ → ℤ → ℝ) (ux₀ uy₀ Sx₀ Sy₀ dt : ℝ) {V : ℤ → ℤ → ℝ} (i j : ℤ)
    (hV : IsUniformlyPositive2D V) (hSx : 0 < Sx₀) (hSy : 0 < Sy₀) (hdt : 0 < dt) :
    cosmicDensityStep2D subgrid ρ (fun _ _ ↦ ux₀) (fun _ _ ↦ uy₀)
        (fun _ _ ↦ Sx₀) (fun _ _ ↦ Sy₀) dt V i j =
      swiftDensityStep2D subgrid ρ (fun _ _ ↦ ux₀) (fun _ _ ↦ uy₀)
        (fun _ _ ↦ Sx₀) (fun _ _ ↦ Sy₀) dt V i j :=
  cosmicDensityStep2D_eq_swiftDensityStep2D_of_div_zero hlin hconst ρ i j hV
    (fun _ _ ↦ hSx) (fun _ _ ↦ hSy) hdt
    (fun k l ↦ by rw [divX2D_def, div1D_def]; ring)
    (fun k l ↦ by rw [divY2D_def, div1D_def]; ring)

/-- Linear stability reduction for consistent tracers on a spatially constant background density
`\rho \equiv K > 0` under directionally divergence-free winds: for any linear, constant-preserving
1D subgrid scheme, 2D SWIFT tracer mixing-ratio transport coincides identically with 2D COSMIC
tracer mixing-ratio transport and equals `(1 / K)` times the 2D SWIFT density step applied to
`\rho m = K m`. -/
theorem cosmicTracerMixStep2D_eq_swiftTracerMixStep2D_of_const_density {subgrid : SubgridScheme}
    (hlin : IsLinearSubgrid subgrid) (hconst : IsConstPreservingSubgrid subgrid)
    {K : ℝ} (hK : 0 < K) (m : ℤ → ℤ → ℝ)
    {ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ} (i j : ℤ)
    (hV : IsUniformlyPositive2D V)
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hdivX : ∀ k l : ℤ, divX2D ux Sx V k l = 0)
    (hdivY : ∀ k l : ℤ, divY2D uy Sy V k l = 0) :
    cosmicTracerMixStep2D subgrid (fun _ _ ↦ K) m ux uy Sx Sy dt V i j =
      swiftTracerMixStep2D subgrid (fun _ _ ↦ K) m ux uy Sx Sy dt V i j ∧
    swiftTracerMixStep2D subgrid (fun _ _ ↦ K) m ux uy Sx Sy dt V i j =
      (1 / K) * swiftDensityStep2D subgrid (fun k l ↦ K * m k l) ux uy Sx Sy dt V i j := by
  have hσx := swiftSigmaX2D_eq_one_of_divX2D_zero hconst hV hSx hdt hdivX
  have hσy := swiftSigmaY2D_eq_one_of_divY2D_zero hconst hV hSy hdt hdivY
  have hσxPos : IsUniformlyPositive2D (swiftSigmaX2D subgrid ux Sx dt V) := by
    rw [hσx]; exact isUniformlyPositive2D_const one_pos
  have hσyPos : IsUniformlyPositive2D (swiftSigmaY2D subgrid uy Sy dt V) := by
    rw [hσy]; exact isUniformlyPositive2D_const one_pos
  have hVx : (fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l) = V := by
    ext k l; rw [hσx]; simp
  have hVy : (fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l) = V := by
    ext k l; rw [hσy]; simp
  have hneX : ∀ k l : ℤ, 1 - dt * divX2D ux Sx V k l ≠ 0 := fun k l ↦ by rw [hdivX]; norm_num
  have hneY : ∀ k l : ℤ, 1 - dt * divY2D uy Sy V k l ≠ 0 := fun k l ↦ by rw [hdivY]; norm_num
  have hcFx : cosmicDryFluxX2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V =
      fun k l ↦ K * ux k l := by
    ext k l
    have hIn : (fun r ↦ cosmicInnerY2D subgrid (fun _ _ ↦ K) uy Sy dt V r l) = fun _ ↦ K :=
      funext fun r ↦ cosmicInnerY2D_const hconst K r l (hV.col r) (fun s ↦ hSy r s) hdt (hneY r l)
    rw [cosmicDryFluxX2D_def, ffslFluxX2D_def, hIn]
    exact ffslFlux1D_const hconst K _ _ dt _ k (hV.row l) (hSx k l) hdt
  have hcFy : cosmicDryFluxY2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V =
      fun k l ↦ K * uy k l := by
    ext k l
    have hIn : (fun s ↦ cosmicInnerX2D subgrid (fun _ _ ↦ K) ux Sx dt V k s) = fun _ ↦ K :=
      funext fun s ↦ cosmicInnerX2D_const hconst K k s (hV.row s) (fun r ↦ hSx r s) hdt (hneX k s)
    rw [cosmicDryFluxY2D_def, ffslFluxY2D_def, hIn]
    exact ffslFlux1D_const hconst K _ _ dt _ l (hV.col k) (hSy k l) hdt
  have hcDen : cosmicDensityStep2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V i j = K :=
    cosmicDensityStep2D_const_of_div2D_zero hconst K i j hV hSx hSy hdt
      (fun l ↦ hneX i l) (fun k ↦ hneY k j) (by rw [div2D_def, hdivX, hdivY, add_zero])
  have hcMix : cosmicTracerMixStep2D subgrid (fun _ _ ↦ K) m ux uy Sx Sy dt V i j =
      cosmicDensityStep2D subgrid m ux uy Sx Sy dt V i j := by
    have hQx : ffslFluxX2D subgrid (cosmicInnerY2D subgrid m uy Sy dt V)
        (fun k l ↦ K * ux k l) Sx dt (fun k l ↦ K * V k l) =
        fun k l ↦ K * cosmicDryFluxX2D subgrid m ux uy Sx Sy dt V k l :=
      funext fun k ↦ funext fun l ↦ ffslFluxX2D_scale hK subgrid _ ux Sx dt V k l
    have hQy : ffslFluxY2D subgrid (cosmicInnerX2D subgrid m ux Sx dt V)
        (fun k l ↦ K * uy k l) Sy dt (fun k l ↦ K * V k l) =
        fun k l ↦ K * cosmicDryFluxY2D subgrid m ux uy Sx Sy dt V k l :=
      funext fun k ↦ funext fun l ↦ ffslFluxY2D_scale hK subgrid _ uy Sy dt V k l
    have hMass : cosmicTracerMassStep2D subgrid (fun _ _ ↦ K) m ux uy Sx Sy dt V i j =
        K * cosmicDensityStep2D subgrid m ux uy Sx Sy dt V i j := by
      rw [cosmicTracerMassStep2D_def, cosmicDensityStep2D_def]; dsimp only
      rw [hcFx, hcFy, hQx, hQy, divX2D_smul, divY2D_smul]; ring
    rw [cosmicTracerMixStep2D_def, hMass, hcDen, mul_div_cancel_left₀ _ hK.ne']
  have hsFx : swiftDryFluxX2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V =
      fun k l ↦ K * ux k l :=
    funext fun k ↦ funext fun l ↦ swiftDryFluxX2D_const hconst K ux uy Sx Sy V dt k l hV
      ((hσyPos.mul hV).row l) (hSx k l) hSy hdt (fun r ↦ hσyPos.ne_zero r l)
  have hsFy : swiftDryFluxY2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V =
      fun k l ↦ K * uy k l :=
    funext fun k ↦ funext fun l ↦ swiftDryFluxY2D_const hconst K ux uy Sx Sy V dt k l hV
      ((hσxPos.mul hV).col k) hSx (hSy k l) hdt (fun s ↦ hσxPos.ne_zero k s)
  have hsρx : swiftIntermDensityX2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V = fun _ _ ↦ K := by
    ext k l; rw [swiftIntermDensityX2D_def, hsFx, divX2D_smul, hdivX]; ring
  have hsρy : swiftIntermDensityY2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V = fun _ _ ↦ K := by
    ext k l; rw [swiftIntermDensityY2D_def, hsFy, divY2D_smul, hdivY]; ring
  have hsDen : swiftDensityStep2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V i j = K :=
    swiftDensityStep2D_const_of_div2D_zero hconst K i j hV hσxPos hσyPos hSx hSy hdt
      (by rw [div2D_def, hdivX, hdivY, add_zero])
  have hsmx : swiftInnerMixX2D subgrid (fun _ _ ↦ K) m ux uy Sx Sy dt V =
      swiftAdvDensityX2D subgrid m ux Sx dt V := by
    ext k l
    have hsc : ffslFluxX2D subgrid m (fun a b ↦ K * ux a b) Sx dt (fun a b ↦ K * V a b) =
        fun a b ↦ K * ffslFluxX2D subgrid m ux Sx dt V a b :=
      funext fun a ↦ funext fun b ↦ ffslFluxX2D_scale hK subgrid m ux Sx dt V a b
    rw [swiftInnerMixX2D_def, swiftInnerTracerX2D_def, swiftAdvDensityX2D_def,
      swiftInnerDensityX2D_def]; dsimp only
    rw [hsFx, hsc, divX2D_smul, hsρx, hσx]
    field_simp [hK.ne']
  have hsmy : swiftInnerMixY2D subgrid (fun _ _ ↦ K) m ux uy Sx Sy dt V =
      swiftAdvDensityY2D subgrid m uy Sy dt V := by
    ext k l
    have hsc : ffslFluxY2D subgrid m (fun a b ↦ K * uy a b) Sy dt (fun a b ↦ K * V a b) =
        fun a b ↦ K * ffslFluxY2D subgrid m uy Sy dt V a b :=
      funext fun a ↦ funext fun b ↦ ffslFluxY2D_scale hK subgrid m uy Sy dt V a b
    rw [swiftInnerMixY2D_def, swiftInnerTracerY2D_def, swiftAdvDensityY2D_def,
      swiftInnerDensityY2D_def]; dsimp only
    rw [hsFy, hsc, divY2D_smul, hsρy, hσy]
    field_simp [hK.ne']
  have hsMix : swiftTracerMixStep2D subgrid (fun _ _ ↦ K) m ux uy Sx Sy dt V i j =
      swiftDensityStep2D subgrid m ux uy Sx Sy dt V i j := by
    have hQx1 : ffslFluxX2D subgrid m (fun a b ↦ K * ux a b) Sx dt (fun a b ↦ K * V a b) =
        fun a b ↦ K * ffslFluxX2D subgrid m ux Sx dt V a b :=
      funext fun a ↦ funext fun b ↦ ffslFluxX2D_scale hK subgrid m ux Sx dt V a b
    have hQx2 : ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid m uy Sy dt V)
        (fun a b ↦ K * ux a b) Sx dt (fun a b ↦ K * V a b) =
        fun a b ↦ K * ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid m uy Sy dt V)
          ux Sx dt V a b :=
      funext fun a ↦ funext fun b ↦ ffslFluxX2D_scale hK subgrid _ ux Sx dt V a b
    have hQy1 : ffslFluxY2D subgrid m (fun a b ↦ K * uy a b) Sy dt (fun a b ↦ K * V a b) =
        fun a b ↦ K * ffslFluxY2D subgrid m uy Sy dt V a b :=
      funext fun a ↦ funext fun b ↦ ffslFluxY2D_scale hK subgrid m uy Sy dt V a b
    have hQy2 : ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid m ux Sx dt V)
        (fun a b ↦ K * uy a b) Sy dt (fun a b ↦ K * V a b) =
        fun a b ↦ K * ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid m ux Sx dt V)
          uy Sy dt V a b :=
      funext fun a ↦ funext fun b ↦ ffslFluxY2D_scale hK subgrid _ uy Sy dt V a b
    have hMass : swiftTracerMassStep2D subgrid (fun _ _ ↦ K) m ux uy Sx Sy dt V i j =
        K * swiftDensityStep2D subgrid m ux uy Sx Sy dt V i j := by
      rw [swiftTracerMassStep2D_def, swiftDensityStep2D_eq_four_flux]; dsimp only
      rw [hsFx, hsFy, hsρx, hsρy, hsmx, hsmy, hVx, hVy, hQx1, hQx2, hQy1, hQy2,
        divX2D_smul, divX2D_smul, divY2D_smul, divY2D_smul]
      ring
    rw [swiftTracerMixStep2D_def, hMass, hsDen, mul_div_cancel_left₀ _ hK.ne']
  have hLinScale : swiftDensityStep2D subgrid (fun k l ↦ K * m k l) ux uy Sx Sy dt V i j =
      K * swiftDensityStep2D subgrid m ux uy Sx Sy dt V i j := by
    have hsmulX : ∀ q : ℤ → ℤ → ℝ,
        ffslFluxX2D subgrid (fun k l ↦ K * q k l) ux Sx dt V =
          fun k l ↦ K * ffslFluxX2D subgrid q ux Sx dt V k l := fun q ↦ by
      ext k l
      have h0 : (fun a b ↦ K * q a b) = fun a b ↦ K * q a b + 0 * q a b := by ext; ring
      rw [h0, ffslFluxX2D_linear hlin K 0 q q]; ring
    have hsmulY : ∀ q : ℤ → ℤ → ℝ,
        ffslFluxY2D subgrid (fun k l ↦ K * q k l) uy Sy dt V =
          fun k l ↦ K * ffslFluxY2D subgrid q uy Sy dt V k l := fun q ↦ by
      ext k l
      have h0 : (fun a b ↦ K * q a b) = fun a b ↦ K * q a b + 0 * q a b := by ext; ring
      rw [h0, ffslFluxY2D_linear hlin K 0 q q]; ring
    have hAy : swiftAdvDensityY2D subgrid (fun k l ↦ K * m k l) uy Sy dt V =
        fun k l ↦ K * swiftAdvDensityY2D subgrid m uy Sy dt V k l := by
      ext k l
      rw [swiftAdvDensityY2D_def, swiftInnerDensityY2D_def, swiftAdvDensityY2D_def,
        swiftInnerDensityY2D_def, hσy, hsmulY m, divY2D_smul]; ring
    have hAx : swiftAdvDensityX2D subgrid (fun k l ↦ K * m k l) ux Sx dt V =
        fun k l ↦ K * swiftAdvDensityX2D subgrid m ux Sx dt V k l := by
      ext k l
      rw [swiftAdvDensityX2D_def, swiftInnerDensityX2D_def, swiftAdvDensityX2D_def,
        swiftInnerDensityX2D_def, hσx, hsmulX m, divX2D_smul]; ring
    rw [swiftDensityStep2D_eq_four_flux, swiftDensityStep2D_eq_four_flux, hVx, hVy,
      hAy, hAx, hsmulX m, hsmulX (swiftAdvDensityY2D subgrid m uy Sy dt V),
      hsmulY m, hsmulY (swiftAdvDensityX2D subgrid m ux Sx dt V),
      divX2D_smul, divX2D_smul, divY2D_smul, divY2D_smul]
    ring
  refine ⟨?_, ?_⟩
  · rw [hcMix, hsMix]
    exact cosmicDensityStep2D_eq_swiftDensityStep2D_of_div_zero hlin hconst m i j
      hV hSx hSy hdt hdivX hdivY
  · rw [hsMix, hLinScale, one_div, inv_mul_cancel_left₀ hK.ne']

end SwiftAnalysis2D

/-! ## 2. Section 4.1: Large-Courant (`c = 2 > 1`) COSMIC Non-Monotonicity vs SWIFT Monotonicity -/
section LargeCourantWitness

private lemma ffslFlux1D_of_exact_pos (subgrid : SubgridScheme) (q u V : ℤ → ℝ)
    (i : ℤ) (N : ℕ) (hV : IsUniformlyPositive V) (hu : 0 ≤ u i)
    (hsum : ∑ r ∈ Finset.range N, V (i - (r : ℤ)) = u i) :
    ffslFlux1D subgrid q u (fun _ ↦ 1) 1 V i =
      ∑ r ∈ Finset.range N, q (i - (r : ℤ)) * V (i - (r : ℤ)) := by
  have hDisp : |u i| * 1 * 1 = u i := by rw [abs_of_nonneg hu]; ring
  have hsw : sweptCellsPos (|u i| * 1 * 1) V i = N := by
    rw [sweptCellsPos_eq_iff (by positivity) hV i N, hDisp, Finset.sum_range_succ, hsum]
    exact ⟨le_rfl, lt_add_of_pos_right _ (hV.pos _)⟩
  have hInt : intCourant u (fun _ ↦ 1) 1 V i = (N : ℤ) := by
    rw [intCourant_def, ite_eq_left hu, hsw]
  have hIntNat : (intCourant u (fun _ ↦ 1) 1 V i).natAbs = N := by
    rw [hInt]; exact Int.natAbs_natCast N
  have hfw : fracWind u (fun _ ↦ 1) 1 V i = 0 := by
    rw [fracWind_def, ite_eq_left hu, hIntNat, hsum]; ring
  have hfc : fracCourant u (fun _ ↦ 1) 1 V i = 0 := by
    rw [fracCourant_def, ite_eq_left hu, hfw]; ring
  rw [ffslFlux1D_def, ffslIntFlux_def, ffslFracFlux_def]; dsimp only
  rw [ite_eq_left hu, ite_eq_left hu, hIntNat, hfc, sub_zero, intervalIntegral.integral_same]
  ring

private def lcDensity : ℤ → ℤ → ℝ := fun i _ ↦
  if i % 4 = 0 then 2 else if i % 4 = 1 then 3 else if i % 4 = 2 then 4 else 3

private def lcTracer : ℤ → ℤ → ℝ := fun i j ↦
  if i % 4 = 0 ∧ j % 4 = 2 then 1 else 0

/-- Large-Courant (`c_x = c_y = 2 > 1`) non-monotonicity of COSMIC vs monotonicity of SWIFT: on a
`4 × 4` doubly-periodic uniform positive mesh (`V ≡ 1`, `Sx ≡ 1`, `Sy ≡ 1`, `dt = 1`) with
constant velocity `ux ≡ 2`, `uy ≡ 2` (directional Courant numbers `c_x = c_y = 2 > 1`), strictly
positive `4`-periodic density `\rho \in [2, 4]`, and `[0, 1]`-valued `4 × 4`-periodic tracer `m`
using the Colella–Woodward monotonic limiter `ppmLimitedSubgrid`:

1. Every intermediate and final density field in both SWIFT and COSMIC remains strictly positive
   (`\geq 2` across `ℤ × ℤ`);
2. 2D SWIFT (`swiftTracerMixStep2D ppmLimitedSubgrid`) preserves `0 ≤ m^{n+1}_{i,j} ≤ 1` at every
   cell `(i, j) : ℤ × ℤ`;
3. 2D COSMIC (`cosmicTracerMixStep2D ppmLimitedSubgrid`) violates both monotonicity and positivity
   at `(0, 0)`, producing `m^{n+1}_{0,0} = -1 / 4 < 0`. -/
theorem cosmic_nonmonotone_vs_swift_monotone_ppmLimited :
    let V : ℤ → ℤ → ℝ := fun _ _ ↦ 1
    let Sx : ℤ → ℤ → ℝ := fun _ _ ↦ 1
    let Sy : ℤ → ℤ → ℝ := fun _ _ ↦ 1
    let ux : ℤ → ℤ → ℝ := fun _ _ ↦ 2
    let uy : ℤ → ℤ → ℝ := fun _ _ ↦ 2
    let dt : ℝ := 1
    let ρ : ℤ → ℤ → ℝ := fun i _ ↦
      if i % 4 = 0 then 2 else if i % 4 = 1 then 3 else if i % 4 = 2 then 4 else 3
    let m : ℤ → ℤ → ℝ := fun i j ↦ if i % 4 = 0 ∧ j % 4 = 2 then 1 else 0
    IsPeriodic2D 4 4 ρ ∧ IsPeriodic2D 4 4 m ∧
      (∀ i j : ℤ, 2 ≤ ρ i j ∧ 0 ≤ m i j ∧ m i j ≤ 1) ∧
      (∀ i j : ℤ, 2 ≤ swiftIntermDensityX2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V i j ∧
        2 ≤ swiftIntermDensityY2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V i j ∧
        2 ≤ swiftDensityStep2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V i j) ∧
      0 < cosmicDensityStep2D ppmLimitedSubgrid ρ ux uy Sx Sy dt V 0 0 ∧
      (∀ i j : ℤ,
        0 ≤ swiftTracerMixStep2D ppmLimitedSubgrid ρ m ux uy Sx Sy dt V i j ∧
          swiftTracerMixStep2D ppmLimitedSubgrid ρ m ux uy Sx Sy dt V i j ≤ 1) ∧
      cosmicTracerMixStep2D ppmLimitedSubgrid ρ m ux uy Sx Sy dt V 0 0 = -(1 / 4 : ℝ) ∧
      cosmicTracerMixStep2D ppmLimitedSubgrid ρ m ux uy Sx Sy dt V 0 0 < 0 := by
  change IsPeriodic2D 4 4 lcDensity ∧ IsPeriodic2D 4 4 lcTracer ∧
      (∀ i j : ℤ, 2 ≤ lcDensity i j ∧ 0 ≤ lcTracer i j ∧ lcTracer i j ≤ 1) ∧
      (∀ i j : ℤ,
        2 ≤ swiftIntermDensityX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
          (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i j ∧
        2 ≤ swiftIntermDensityY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
          (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i j ∧
        2 ≤ swiftDensityStep2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
          (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i j) ∧
      0 < cosmicDensityStep2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) 0 0 ∧
      (∀ i j : ℤ,
        0 ≤ swiftTracerMixStep2D ppmLimitedSubgrid lcDensity lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 2)
          (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i j ∧
          swiftTracerMixStep2D ppmLimitedSubgrid lcDensity lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 2)
            (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i j ≤ 1) ∧
      cosmicTracerMixStep2D ppmLimitedSubgrid lcDensity lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) 0 0 = -(1 / 4 : ℝ) ∧
      cosmicTracerMixStep2D ppmLimitedSubgrid lcDensity lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) 0 0 < 0
  have hV : IsUniformlyPositive2D (fun _ _ ↦ (1 : ℝ)) := isUniformlyPositive2D_const one_pos
  have hV1 : IsUniformlyPositive (fun _ : ℤ ↦ (1 : ℝ)) := ⟨1, one_pos, fun _ ↦ le_rfl⟩
  have hρ_per : IsPeriodic2D 4 4 lcDensity := by
    refine ⟨fun i j ↦ ?_, fun _ _ ↦ rfl⟩
    simp only [lcDensity, show (i + (4 : ℕ)) % 4 = i % 4 by omega]
  have hm_per : IsPeriodic2D 4 4 lcTracer := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp only [lcTracer, show (i + (4 : ℕ)) % 4 = i % 4 by omega]
    · simp only [lcTracer, show (j + (4 : ℕ)) % 4 = j % 4 by omega]
  have hρ_indep : ∀ i j : ℤ, lcDensity i j = lcDensity i 0 := fun _ _ ↦ rfl
  have hρm_bounds : ∀ i j : ℤ, 2 ≤ lcDensity i j ∧ 0 ≤ lcTracer i j ∧ lcTracer i j ≤ 1 := by
    intro i j; refine ⟨?_, ?_⟩
    · simp only [lcDensity]; split_ifs <;> norm_num
    · simp only [lcTracer]; split_ifs <;> norm_num
  have hM : IsUniformlyPositive2D (fun k l ↦ lcDensity k l * (1 : ℝ)) :=
    ⟨2, by norm_num, fun k l ↦ by linarith [(hρm_bounds k l).1]⟩
  have hdivX_ux : ∀ k l : ℤ, divX2D (fun _ _ ↦ 2) (fun _ _ ↦ 1) (fun _ _ ↦ 1) k l = 0 :=
    fun k l ↦ by rw [divX2D_def, div1D_def]; ring
  have hdivY_uy : ∀ k l : ℤ, divY2D (fun _ _ ↦ 2) (fun _ _ ↦ 1) (fun _ _ ↦ 1) k l = 0 :=
    fun k l ↦ by rw [divY2D_def, div1D_def]; ring
  have hσx : swiftSigmaX2D ppmLimitedSubgrid (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) =
      fun _ _ ↦ 1 :=
    swiftSigmaX2D_eq_one_of_divX2D_zero isConstPreservingSubgrid_ppmLimited hV
      (fun _ _ ↦ one_pos) one_pos hdivX_ux
  have hσy : swiftSigmaY2D ppmLimitedSubgrid (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) =
      fun _ _ ↦ 1 :=
    swiftSigmaY2D_eq_one_of_divY2D_zero isConstPreservingSubgrid_ppmLimited hV
      (fun _ _ ↦ one_pos) one_pos hdivY_uy
  have hFl2 : ∀ (q : ℤ → ℝ) (p : ℤ),
      ffslFlux1D ppmLimitedSubgrid q (fun _ ↦ 2) (fun _ ↦ 1) 1 (fun _ ↦ 1) p =
        q p + q (p - 1) := fun q p ↦ by
    rw [ffslFlux1D_of_exact_pos ppmLimitedSubgrid q (fun _ ↦ 2) (fun _ ↦ 1) p 2 hV1
      (by norm_num) (by norm_num [Finset.sum_range_succ])]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, sub_zero]
    ring
  have hρAy : swiftAdvDensityY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
      (fun _ _ ↦ 1) = lcDensity := by
    ext k l
    have hFy_ρ : ∀ s : ℤ, ffslFluxY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
        (fun _ _ ↦ 1) k s = 2 * lcDensity k 0 := fun s ↦ by
      rw [ffslFluxY2D_def, hFl2 (fun r ↦ lcDensity k r) s, hρ_indep k s, hρ_indep k (s - 1)]
      ring
    rw [swiftAdvDensityY2D_def, hσy, swiftInnerDensityY2D_def, divY2D_def, div1D_def,
      hFy_ρ l, hFy_ρ (l - 1), hρ_indep k l]
    ring
  have hsFx_eq : ∀ k l : ℤ,
      swiftDryFluxX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k l =
        lcDensity k l + lcDensity (k - 1) l := by
    intro k l
    have hVy : (fun a b ↦ swiftSigmaY2D ppmLimitedSubgrid (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
        (fun _ _ ↦ 1) a b * (1 : ℝ)) = fun _ _ ↦ 1 := by
      ext a b; rw [hσy]; ring
    rw [swiftDryFluxX2D_def, hρAy, hVy, ffslFluxX2D_def, hFl2 (fun r ↦ lcDensity r l) k]; ring
  have hρx_eq : ∀ k l : ℤ,
      swiftIntermDensityX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k l = lcDensity (k - 2) 0 := by
    intro k l
    rw [swiftIntermDensityX2D_def, divX2D_def, div1D_def, hsFx_eq k l, hsFx_eq (k - 1) l,
      show k - 1 - 1 = k - 2 by ring, hρ_indep (k - 2) l]
    ring
  have hρx_ge2 : ∀ k l : ℤ,
      2 ≤ swiftIntermDensityX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k l := by
    intro k l; rw [hρx_eq k l]; exact (hρm_bounds (k - 2) 0).1
  have hsFy_indep : ∀ k l : ℤ,
      swiftDryFluxY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k l =
        lcDensity k 0 + lcDensity (k - 2) 0 := by
    intro k l
    have hVx : (fun a b ↦ swiftSigmaX2D ppmLimitedSubgrid (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
        (fun _ _ ↦ 1) a b * (1 : ℝ)) = fun _ _ ↦ 1 := by
      ext a b; rw [hσx]; ring
    have hAx : ∀ s : ℤ, swiftAdvDensityX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k s = lcDensity (k - 2) 0 := fun s ↦ by
      rw [swiftAdvDensityX2D_def, hσx, swiftInnerDensityX2D_def, divX2D_def, div1D_def,
        ffslFluxX2D_def, ffslFluxX2D_def, hFl2 (fun r ↦ lcDensity r s) k,
        hFl2 (fun r ↦ lcDensity r s) (k - 1), show k - 1 - 1 = k - 2 by ring,
        hρ_indep (k - 2) s]
      ring
    rw [swiftDryFluxY2D_def, hVx, ffslFluxY2D_def, ffslFluxY2D_def,
      hFl2 (fun s ↦ lcDensity k s) l,
      hFl2 (fun s ↦ swiftAdvDensityX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k s) l,
      hAx l, hAx (l - 1), hρ_indep k l, hρ_indep k (l - 1)]
    ring
  have hdivY_sFy : ∀ k l : ℤ,
      divY2D (swiftDryFluxY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1)) (fun _ _ ↦ 1) (fun _ _ ↦ 1) k l = 0 := by
    intro k l
    rw [divY2D_def, div1D_def, hsFy_indep k l, hsFy_indep k (l - 1)]; ring
  have hρy_eq : ∀ k l : ℤ,
      swiftIntermDensityY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k l = lcDensity k l := by
    intro k l; rw [swiftIntermDensityY2D_def, hdivY_sFy]; ring
  have hsDen_eq : ∀ k l : ℤ,
      swiftDensityStep2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k l = lcDensity (k - 2) 0 := by
    intro k l; rw [← swiftIntermDensityX2D_sub_divY2D, hdivY_sFy, hρx_eq]; ring
  have hSwiftDensBounds : ∀ i j : ℤ,
      2 ≤ swiftIntermDensityX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i j ∧
      2 ≤ swiftIntermDensityY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i j ∧
      2 ≤ swiftDensityStep2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i j := fun i j ↦
    ⟨hρx_ge2 i j, by rw [hρy_eq]; exact (hρm_bounds i j).1,
     by rw [hsDen_eq]; exact (hρm_bounds (i - 2) 0).1⟩
  have hSwiftMono : ∀ i j : ℤ,
      0 ≤ swiftTracerMixStep2D ppmLimitedSubgrid lcDensity lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i j ∧
        swiftTracerMixStep2D ppmLimitedSubgrid lcDensity lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 2)
          (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i j ≤ 1 := by
    intro i j
    have hMx : IsUniformlyPositive (fun l ↦
        swiftIntermDensityX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
          (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) i l * (1 : ℝ)) :=
      ⟨2, by norm_num, fun l ↦ by linarith [hρx_ge2 i l]⟩
    have hMy : IsUniformlyPositive (fun k ↦
        swiftIntermDensityY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
          (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k j * (1 : ℝ)) :=
      ⟨2, by norm_num, fun k ↦ by dsimp only; rw [hρy_eq]; linarith [(hρm_bounds k j).1]⟩
    exact swiftTracerMixStep2D_ppmLimited_mem_Icc hM hMx hMy
      (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos) one_pos
      (fun k l ↦ (hρm_bounds k l).2) (by linarith [(hSwiftDensBounds i j).2.2])
  -- Evaluate 2D COSMIC density and tracer updates at `(0, 0)`
  have hcInY_ρ : cosmicInnerY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
      (fun _ _ ↦ 1) = lcDensity := by
    ext k l; rw [cosmicInnerY2D_eq_avg_swiftAdvDensityY2D, hρAy]; ring
  have hcFx : ∀ k l : ℤ,
      cosmicDryFluxX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k l =
        lcDensity k l + lcDensity (k - 1) l := by
    intro k l
    rw [cosmicDryFluxX2D_def, hcInY_ρ, ffslFluxX2D_def, hFl2 (fun r ↦ lcDensity r l) k]
  have hcFy_indep : ∀ k l : ℤ,
      cosmicDryFluxY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k l =
        lcDensity k 0 + lcDensity (k - 2) 0 := by
    intro k l
    have hcInX : ∀ s : ℤ, cosmicInnerX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k s =
        (1 / 2 : ℝ) * (lcDensity k 0 + lcDensity (k - 2) 0) := fun s ↦ by
      rw [cosmicInnerX2D_eq_avg_swiftAdvDensityX2D, swiftAdvDensityX2D_def, hσx,
        swiftInnerDensityX2D_def, divX2D_def, div1D_def, ffslFluxX2D_def, ffslFluxX2D_def,
        hFl2 (fun r ↦ lcDensity r s) k, hFl2 (fun r ↦ lcDensity r s) (k - 1),
        show k - 1 - 1 = k - 2 by ring, hρ_indep k s, hρ_indep (k - 2) s]
      ring
    rw [cosmicDryFluxY2D_def, ffslFluxY2D_def,
      hFl2 (fun s ↦ cosmicInnerX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k s) l,
      hcInX l, hcInX (l - 1)]
    ring
  have hcDen00 : cosmicDensityStep2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
      (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) 0 0 = 4 := by
    rw [cosmicDensityStep2D_def, divX2D_def, div1D_def, divY2D_def, div1D_def, zero_sub,
      hcFx 0 0, hcFx (-1) 0, hcFy_indep 0 0, hcFy_indep 0 (-1)]
    norm_num [lcDensity]
  have hmY_val : ∀ k : ℤ,
      cosmicInnerY2D ppmLimitedSubgrid lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
        (fun _ _ ↦ 1) k 0 = if k % 4 = 0 then (1 / 2 : ℝ) else 0 := by
    intro k
    rw [cosmicInnerY2D_eq_avg_swiftAdvDensityY2D, swiftAdvDensityY2D_def, hσy,
      swiftInnerDensityY2D_def, divY2D_def, div1D_def, ffslFluxY2D_def, ffslFluxY2D_def, zero_sub,
      hFl2 (fun s ↦ lcTracer k s) 0, hFl2 (fun s ↦ lcTracer k s) (-1)]
    simp only [lcTracer]
    by_cases hk : k % 4 = 0 <;> simp [hk]
  have hmX_col0 : ∀ s : ℤ,
      cosmicInnerX2D ppmLimitedSubgrid lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
        (fun _ _ ↦ 1) 0 s = if s % 4 = 2 then (1 / 2 : ℝ) else 0 := by
    intro s
    rw [cosmicInnerX2D_eq_avg_swiftAdvDensityX2D, swiftAdvDensityX2D_def, hσx,
      swiftInnerDensityX2D_def, divX2D_def, div1D_def, ffslFluxX2D_def, ffslFluxX2D_def, zero_sub,
      hFl2 (fun r ↦ lcTracer r s) 0, hFl2 (fun r ↦ lcTracer r s) (-1)]
    simp only [lcTracer]
    by_cases hs : s % 4 = 2 <;> simp [hs]
  have hcQx0 : ffslFluxX2D ppmLimitedSubgrid
      (cosmicInnerY2D ppmLimitedSubgrid lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1))
      (cosmicDryFluxX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1))
      (fun _ _ ↦ 1) 1 (fun k l ↦ lcDensity k l * 1) 0 0 = 1 := by
    rw [ffslFluxX2D_def]
    have hEx := ffslFlux1D_of_exact_pos ppmLimitedSubgrid
      (fun k ↦ cosmicInnerY2D ppmLimitedSubgrid lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
        (fun _ _ ↦ 1) k 0)
      (fun k ↦ cosmicDryFluxX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k 0)
      (fun k ↦ lcDensity k 0 * 1) 0 2 (hM.row 0)
      (by rw [hcFx 0 0]; norm_num [lcDensity])
      (by rw [hcFx 0 0]; norm_num [Finset.sum_range_succ, lcDensity])
    rw [hEx]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, zero_sub, neg_zero]
    rw [hmY_val 0, hmY_val (-1)]; norm_num [lcDensity]
  have hcQx_neg1 : ffslFluxX2D ppmLimitedSubgrid
      (cosmicInnerY2D ppmLimitedSubgrid lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1))
      (cosmicDryFluxX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1))
      (fun _ _ ↦ 1) 1 (fun k l ↦ lcDensity k l * 1) (-1) 0 = 0 := by
    rw [ffslFluxX2D_def]
    have hEx := ffslFlux1D_of_exact_pos ppmLimitedSubgrid
      (fun k ↦ cosmicInnerY2D ppmLimitedSubgrid lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
        (fun _ _ ↦ 1) k 0)
      (fun k ↦ cosmicDryFluxX2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) k 0)
      (fun k ↦ lcDensity k 0 * 1) (-1) 2 (hM.row 0)
      (by rw [hcFx (-1) 0]; norm_num [lcDensity])
      (by rw [hcFx (-1) 0]; norm_num [Finset.sum_range_succ, lcDensity])
    rw [hEx]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, sub_zero, show (-1 : ℤ) - 1 = -2 by ring]
    rw [hmY_val (-1), hmY_val (-2)]; norm_num [lcDensity]
  have hcQy0 : ffslFluxY2D ppmLimitedSubgrid
      (cosmicInnerX2D ppmLimitedSubgrid lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1))
      (cosmicDryFluxY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1))
      (fun _ _ ↦ 1) 1 (fun k l ↦ lcDensity k l * 1) 0 0 = 1 := by
    rw [ffslFluxY2D_def]
    have hFy0 : cosmicDryFluxY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) 0 0 = 6 := by
      rw [hcFy_indep 0 0]; norm_num [lcDensity]
    have hEx := ffslFlux1D_of_exact_pos ppmLimitedSubgrid
      (fun l ↦ cosmicInnerX2D ppmLimitedSubgrid lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
        (fun _ _ ↦ 1) 0 l)
      (fun l ↦ cosmicDryFluxY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) 0 l)
      (fun l ↦ lcDensity 0 l * 1) 0 3 (hM.col 0)
      (by rw [hFy0]; norm_num)
      (by rw [hFy0]; norm_num [Finset.sum_range_succ, lcDensity])
    rw [hEx]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_sub, neg_zero]
    rw [hmX_col0 0, hmX_col0 (-1), hmX_col0 (-2)]; norm_num [lcDensity]
  have hcQy_neg1 : ffslFluxY2D ppmLimitedSubgrid
      (cosmicInnerX2D ppmLimitedSubgrid lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1))
      (cosmicDryFluxY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1))
      (fun _ _ ↦ 1) 1 (fun k l ↦ lcDensity k l * 1) 0 (-1) = 1 := by
    rw [ffslFluxY2D_def]
    have hFy1 : cosmicDryFluxY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) 0 (-1) = 6 := by
      rw [hcFy_indep 0 (-1)]; norm_num [lcDensity]
    have hEx := ffslFlux1D_of_exact_pos ppmLimitedSubgrid
      (fun l ↦ cosmicInnerX2D ppmLimitedSubgrid lcTracer (fun _ _ ↦ 2) (fun _ _ ↦ 1) 1
        (fun _ _ ↦ 1) 0 l)
      (fun l ↦ cosmicDryFluxY2D ppmLimitedSubgrid lcDensity (fun _ _ ↦ 2) (fun _ _ ↦ 2)
        (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) 0 l)
      (fun l ↦ lcDensity 0 l * 1) (-1) 3 (hM.col 0)
      (by rw [hFy1]; norm_num)
      (by rw [hFy1]; norm_num [Finset.sum_range_succ, lcDensity])
    rw [hEx]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero,
      show (-1 : ℤ) - 1 = -2 by ring, show (-1 : ℤ) - 2 = -3 by ring]
    rw [hmX_col0 (-1), hmX_col0 (-2), hmX_col0 (-3)]; norm_num [lcDensity]
  have hcMix00 : cosmicTracerMixStep2D ppmLimitedSubgrid lcDensity lcTracer
      (fun _ _ ↦ 2) (fun _ _ ↦ 2) (fun _ _ ↦ 1) (fun _ _ ↦ 1) 1 (fun _ _ ↦ 1) 0 0 =
      -(1 / 4 : ℝ) := by
    rw [cosmicTracerMixStep2D_def, hcDen00, cosmicTracerMassStep2D_def]; dsimp only
    rw [divX2D_def, div1D_def, divY2D_def, div1D_def, zero_sub, hcQx0, hcQx_neg1, hcQy0, hcQy_neg1]
    norm_num [lcDensity, lcTracer]
  exact ⟨hρ_per, hm_per, hρm_bounds, hSwiftDensBounds, by linarith, hSwiftMono,
    hcMix00, by linarith⟩

end LargeCourantWitness

end Papers.arxiv_2405_20006
