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

public import Papers.arxiv_2405_20006.ThreeDimSWIFT

/-!
# Three-Dimensional SWIFT Scheme for Co-Located Conservative Tracers

This module formalizes Section 5.1.2 of Bendall & Kent (`arXiv:2405.20006v1`): three-dimensional
conservative tracer transport combining vertical Strang splitting with horizontal two-dimensional
SWIFT splitting on co-located hexahedral meshes.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `swift3DFluxTracerMassStep_conservation_horizPeriodic`,
  `swift3DFluxTracerMassStep_conservation_triplyPeriodic`,
  `swift3DFluxTracerMixStep_const`, `swift3DFluxTracerMixStep_mem_Icc`,
  `swift3DFluxTracerMixStep_ppmLimited_nonneg`: flux-driven 5-stage 3D tracer conservation,
  constant preservation, and arbitrary-Courant monotonicity and positivity.
* `swift3DTracerZ`, `swift3DMixZ`, `swift3DTracerX`, `swift3DTracerY`, `swift3DMixX`,
  `swift3DMixY`, `swift3DTracerXY`, `swift3DMixXY`, `swift3DTracerMassStep`,
  `swift3DTracerMixStep`: co-located 5-stage 3D SWIFT tracer scheme, global conservation,
  consistency (`swift3DTracerMixStep_const`), arbitrary-Courant monotonicity and positivity
  (`swift3DTracerMixStep_mem_Icc`, `swift3DTracerMixStep_ppmLimited_mem_Icc`,
  `swift3DTracerMixStep_ppmLimited_nonneg`), and a concrete `c = 2 > 1` non-vacuity witness
  (`swift3D_largeCourant_c2_nonvacuity`).

## Source correspondence

* Section 5.1.2 (3D SWIFT for co-located tracers): `swift3DTracer*`, `swift3DMix*`,
  `swift3DTracerMassStep_conservation_horizPeriodic`,
  `swift3DTracerMassStep_conservation_triplyPeriodic`, `swift3DTracerMixStep_const`,
  `swift3DTracerMixStep_ppmLimited_mem_Icc`, `swift3DTracerMixStep_ppmLimited_nonneg`.

## Formalization Notes

None in this module (see `Papers.arxiv_2405_20006.ThreeDimSWIFT` for Section 5.1.1 density-flux
and intermediate-density errata).
-/

@[expose] public section

namespace Papers.arxiv_2405_20006

open Finset

/-! ## 1. Three-Dimensional SWIFT for Co-Located Tracers (Section 5.1.2) -/
section Tracer3D

/-- General flux-driven 3D tracer global conservation on `[0, Nx) × [0, Ny) × [a, b]` under
horizontal periodicity and zero vertical boundary dry-mass fluxes at `a - 1` and `b`. -/
theorem swift3DFluxTracerMassStep_conservation_horizPeriodic {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid)
    {ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ}
    {dt : ℝ} {Nx Ny : ℕ} {a b : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hab : a ≤ b)
    (hρ : IsHorizPeriodic3D Nx Ny ρ) (hρZ : IsHorizPeriodic3D Nx Ny ρZ)
    (hρX : IsHorizPeriodic3D Nx Ny ρX) (hρY : IsHorizPeriodic3D Nx Ny ρY)
    (hm : IsHorizPeriodic3D Nx Ny m)
    (hFx : IsHorizPeriodic3D Nx Ny Fx) (hFy : IsHorizPeriodic3D Nx Ny Fy)
    (hFz1 : IsHorizPeriodic3D Nx Ny Fz1)
    (hSx : IsHorizPeriodic3D Nx Ny Sx) (hSy : IsHorizPeriodic3D Nx Ny Sy)
    (hSz : IsHorizPeriodic3D Nx Ny Sz) (hV : IsHorizPeriodic3D Nx Ny V)
    (hρV : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      IsUniformlyPositive (fun r ↦ ρ i j r * V i j r))
    (hρXYV : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      IsUniformlyPositive (fun r ↦ ρXY i j r * V i j r))
    (hFz1a : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ), Fz1 i j (a - 1) = 0)
    (hFz1b : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ), Fz1 i j b = 0)
    (hFz2a : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ), Fz2 i j (a - 1) = 0)
    (hFz2b : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ), Fz2 i j b = 0)
    (hVne : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      ∀ k ∈ Icc a b, V i j k ≠ 0) :
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Icc a b,
      V i j k *
        swift3DFluxTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Icc a b,
      V i j k * (ρ i j k * m i j k) := by
  have hmZ : IsHorizPeriodic3D Nx Ny (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) :=
    ((hρ.mul hm).sub ((isHorizPeriodic3D_divZ3D
      (isHorizPeriodic3D_ffslFluxZ3D subgrid hm hFz1 hSz (hρ.mul hV)) hSz hV).smul dt)).div hρZ
  have hmX : IsHorizPeriodic3D Nx Ny (swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V) :=
    (((hρ.mul hm).sub ((isHorizPeriodic3D_divZ3D
      (isHorizPeriodic3D_ffslFluxZ3D subgrid hm hFz1 hSz (hρ.mul hV)) hSz hV).smul dt)).sub
      ((isHorizPeriodic3D_divX3D
        (isHorizPeriodic3D_ffslFluxX3D hsh hmZ hFx hSx (hρZ.mul hV)) hSx hV).smul dt)).div hρX
  have hmY : IsHorizPeriodic3D Nx Ny (swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V) :=
    (((hρ.mul hm).sub ((isHorizPeriodic3D_divZ3D
      (isHorizPeriodic3D_ffslFluxZ3D subgrid hm hFz1 hSz (hρ.mul hV)) hSz hV).smul dt)).sub
      ((isHorizPeriodic3D_divY3D
        (isHorizPeriodic3D_ffslFluxY3D hsh hmZ hFy hSy (hρZ.mul hV)) hSy hV).smul dt)).div hρY
  set Gx : ℤ → ℤ → ℤ → ℝ := fun p q r ↦ (1 / 2) *
    (ffslFluxX3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fx Sx dt
      (fun a' b' c' ↦ ρZ a' b' c' * V a' b' c') p q r +
      ffslFluxX3D subgrid (swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V) Fx Sx dt
        (fun a' b' c' ↦ ρY a' b' c' * V a' b' c') p q r)
  set Gy : ℤ → ℤ → ℤ → ℝ := fun p q r ↦ (1 / 2) *
    (ffslFluxY3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fy Sy dt
      (fun a' b' c' ↦ ρZ a' b' c' * V a' b' c') p q r +
      ffslFluxY3D subgrid (swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V) Fy Sy dt
        (fun a' b' c' ↦ ρX a' b' c' * V a' b' c') p q r)
  set Gz : ℤ → ℤ → ℤ → ℝ := fun p q r ↦
    ffslFluxZ3D subgrid m Fz1 Sz dt (fun a' b' c' ↦ ρ a' b' c' * V a' b' c') p q r +
    ffslFluxZ3D subgrid (swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V)
      Fz2 Sz dt (fun a' b' c' ↦ ρXY a' b' c' * V a' b' c') p q r
  have hGx : IsHorizPeriodic3D Nx Ny Gx :=
    ((isHorizPeriodic3D_ffslFluxX3D hsh hmZ hFx hSx (hρZ.mul hV)).add
      (isHorizPeriodic3D_ffslFluxX3D hsh hmY hFx hSx (hρY.mul hV))).smul (1 / 2)
  have hGy : IsHorizPeriodic3D Nx Ny Gy :=
    ((isHorizPeriodic3D_ffslFluxY3D hsh hmZ hFy hSy (hρZ.mul hV)).add
      (isHorizPeriodic3D_ffslFluxY3D hsh hmX hFy hSy (hρX.mul hV))).smul (1 / 2)
  have hGza : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ), Gz i j (a - 1) = 0 := by
    intro i hi j hj
    dsimp only [Gz]; rw [ffslFluxZ3D_def, ffslFluxZ3D_def,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hρV i hi j hj) (hFz1a i hi j hj),
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hρXYV i hi j hj) (hFz2a i hi j hj),
      add_zero]
  have hGzb : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ), Gz i j b = 0 := by
    intro i hi j hj
    dsimp only [Gz]; rw [ffslFluxZ3D_def, ffslFluxZ3D_def,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hρV i hi j hj) (hFz1b i hi j hj),
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hρXYV i hi j hj) (hFz2b i hi j hj),
      add_zero]
  have hterm : ∀ i j k,
      V i j k *
        swift3DFluxTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
        V i j k * (ρ i j k * m i j k) - dt * (V i j k * div3D Gx Gy Gz Sx Sy Sz V i j k) :=
    fun i j k ↦ by rw [swift3DFluxTracerMassStep_eq_flux_div]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_div3D_horizPeriodic_eq_zero hNx hNy hab hGx hSx hGy hSy hGza hGzb hVne]; ring

/-- General flux-driven 3D tracer global conservation on `[0, Nx) × [0, Ny) × [0, Nz)` under
triple periodicity. -/
theorem swift3DFluxTracerMassStep_conservation_triplyPeriodic {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid)
    {ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ}
    {dt : ℝ} {Nx Ny Nz : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hNz : 0 < Nz)
    (hρ : IsTriplyPeriodic3D Nx Ny Nz ρ) (hρZ : IsTriplyPeriodic3D Nx Ny Nz ρZ)
    (hρX : IsTriplyPeriodic3D Nx Ny Nz ρX) (hρY : IsTriplyPeriodic3D Nx Ny Nz ρY)
    (hρXY : IsTriplyPeriodic3D Nx Ny Nz ρXY) (hm : IsTriplyPeriodic3D Nx Ny Nz m)
    (hFx : IsTriplyPeriodic3D Nx Ny Nz Fx) (hFy : IsTriplyPeriodic3D Nx Ny Nz Fy)
    (hFz1 : IsTriplyPeriodic3D Nx Ny Nz Fz1) (hFz2 : IsTriplyPeriodic3D Nx Ny Nz Fz2)
    (hSx : IsTriplyPeriodic3D Nx Ny Nz Sx) (hSy : IsTriplyPeriodic3D Nx Ny Nz Sy)
    (hSz : IsTriplyPeriodic3D Nx Ny Nz Sz) (hV : IsTriplyPeriodic3D Nx Ny Nz V)
    (hVne : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      ∀ k ∈ Ico (0 : ℤ) (Nz : ℤ), V i j k ≠ 0) :
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Ico (0 : ℤ) (Nz : ℤ),
      V i j k *
        swift3DFluxTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Ico (0 : ℤ) (Nz : ℤ),
      V i j k * (ρ i j k * m i j k) := by
  have hzPer_fluxZ : ∀ {q uz W : ℤ → ℤ → ℤ → ℝ},
      IsTriplyPeriodic3D Nx Ny Nz q → IsTriplyPeriodic3D Nx Ny Nz uz →
      IsTriplyPeriodic3D Nx Ny Nz W →
      IsTriplyPeriodic3D Nx Ny Nz (ffslFluxZ3D subgrid q uz Sz dt W) :=
    fun hq huz hW ↦ ⟨isHorizPeriodic3D_ffslFluxZ3D subgrid hq.1 huz.1 hSz.1 hW.1,
      fun i j k ↦ ffslFlux1D_periodic hsh (hq.lineZ i j) (huz.lineZ i j)
        (hSz.lineZ i j) (hW.lineZ i j) k⟩
  have hzPer_fluxX : ∀ {q W : ℤ → ℤ → ℤ → ℝ},
      IsTriplyPeriodic3D Nx Ny Nz q → IsTriplyPeriodic3D Nx Ny Nz W →
      IsTriplyPeriodic3D Nx Ny Nz (ffslFluxX3D subgrid q Fx Sx dt W) :=
    fun hq hW ↦ ⟨isHorizPeriodic3D_ffslFluxX3D hsh hq.1 hFx.1 hSx.1 hW.1,
      fun i j k ↦ by simp only [ffslFluxX3D_def, hq.2, hFx.2, hSx.2, hW.2]⟩
  have hzPer_fluxY : ∀ {q W : ℤ → ℤ → ℤ → ℝ},
      IsTriplyPeriodic3D Nx Ny Nz q → IsTriplyPeriodic3D Nx Ny Nz W →
      IsTriplyPeriodic3D Nx Ny Nz (ffslFluxY3D subgrid q Fy Sy dt W) :=
    fun hq hW ↦ ⟨isHorizPeriodic3D_ffslFluxY3D hsh hq.1 hFy.1 hSy.1 hW.1,
      fun i j k ↦ by simp only [ffslFluxY3D_def, hq.2, hFy.2, hSy.2, hW.2]⟩
  have hmulT : ∀ {f g : ℤ → ℤ → ℤ → ℝ}, IsTriplyPeriodic3D Nx Ny Nz f →
      IsTriplyPeriodic3D Nx Ny Nz g → IsTriplyPeriodic3D Nx Ny Nz (fun a b c ↦ f a b c * g a b c) :=
    fun hf hg ↦ ⟨hf.1.mul hg.1, fun i j k ↦ by dsimp only; rw [hf.2, hg.2]⟩
  have htrZ : IsTriplyPeriodic3D Nx Ny Nz (swift3DFluxTracerZ subgrid ρ m Fz1 Sz dt V) := by
    have hf1 := hzPer_fluxZ hm hFz1 (hmulT hρ hV)
    exact ⟨(hρ.1.mul hm.1).sub ((isHorizPeriodic3D_divZ3D hf1.1 hSz.1 hV.1).smul dt),
      fun i j k ↦ by
        simp only [swift3DFluxTracerZ_def, divZ3D_def, hρ.2, hm.2,
          periodic_div1D (hf1.lineZ i j) (hSz.lineZ i j) (hV.lineZ i j) k]⟩
  have hmZ : IsTriplyPeriodic3D Nx Ny Nz (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) :=
    ⟨htrZ.1.div hρZ.1, fun i j k ↦ by simp only [swift3DFluxMixZ_def, htrZ.2, hρZ.2]⟩
  have htrX : IsTriplyPeriodic3D Nx Ny Nz
      (swift3DFluxTracerX subgrid ρ ρZ m Fx Fz1 Sx Sz dt V) := by
    have hfx := hzPer_fluxX hmZ (hmulT hρZ hV)
    exact ⟨htrZ.1.sub ((isHorizPeriodic3D_divX3D hfx.1 hSx.1 hV.1).smul dt),
      fun i j k ↦ by simp only [swift3DFluxTracerX_def, divX3D_def, div1D_def,
        htrZ.2, hfx.2, hSx.2, hV.2]⟩
  have hmX : IsTriplyPeriodic3D Nx Ny Nz
      (swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V) :=
    ⟨htrX.1.div hρX.1, fun i j k ↦ by simp only [swift3DFluxMixX_def, htrX.2, hρX.2]⟩
  have htrY : IsTriplyPeriodic3D Nx Ny Nz
      (swift3DFluxTracerY subgrid ρ ρZ m Fy Fz1 Sy Sz dt V) := by
    have hfy := hzPer_fluxY hmZ (hmulT hρZ hV)
    exact ⟨htrZ.1.sub ((isHorizPeriodic3D_divY3D hfy.1 hSy.1 hV.1).smul dt),
      fun i j k ↦ by simp only [swift3DFluxTracerY_def, divY3D_def, div1D_def,
        htrZ.2, hfy.2, hSy.2, hV.2]⟩
  have hmY : IsTriplyPeriodic3D Nx Ny Nz
      (swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V) :=
    ⟨htrY.1.div hρY.1, fun i j k ↦ by simp only [swift3DFluxMixY_def, htrY.2, hρY.2]⟩
  have hmXY : IsTriplyPeriodic3D Nx Ny Nz
      (swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V) := by
    have hfy := hzPer_fluxY hmX (hmulT hρX hV)
    have hfx := hzPer_fluxX hmY (hmulT hρY hV)
    have htrXY : IsTriplyPeriodic3D Nx Ny Nz
        (swift3DFluxTracerXY subgrid ρ ρZ ρX ρY m Fx Fy Fz1 Sx Sy Sz dt V) :=
      ⟨(((htrX.1.sub ((isHorizPeriodic3D_divY3D hfy.1 hSy.1 hV.1).smul dt)).add htrY.1).sub
          ((isHorizPeriodic3D_divX3D hfx.1 hSx.1 hV.1).smul dt)).smul (1 / 2),
       fun i j k ↦ by simp only [swift3DFluxTracerXY_def, divX3D_def, divY3D_def, div1D_def,
         htrX.2, htrY.2, hfx.2, hfy.2, hSx.2, hSy.2, hV.2]⟩
    exact ⟨htrXY.1.div hρXY.1, fun i j k ↦ by simp only [swift3DFluxMixXY_def, htrXY.2, hρXY.2]⟩
  set Gx : ℤ → ℤ → ℤ → ℝ := fun p q r ↦ (1 / 2) *
    (ffslFluxX3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fx Sx dt
      (fun a' b' c' ↦ ρZ a' b' c' * V a' b' c') p q r +
      ffslFluxX3D subgrid (swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V) Fx Sx dt
        (fun a' b' c' ↦ ρY a' b' c' * V a' b' c') p q r)
  set Gy : ℤ → ℤ → ℤ → ℝ := fun p q r ↦ (1 / 2) *
    (ffslFluxY3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fy Sy dt
      (fun a' b' c' ↦ ρZ a' b' c' * V a' b' c') p q r +
      ffslFluxY3D subgrid (swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V) Fy Sy dt
        (fun a' b' c' ↦ ρX a' b' c' * V a' b' c') p q r)
  set Gz : ℤ → ℤ → ℤ → ℝ := fun p q r ↦
    ffslFluxZ3D subgrid m Fz1 Sz dt (fun a' b' c' ↦ ρ a' b' c' * V a' b' c') p q r +
    ffslFluxZ3D subgrid (swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V)
      Fz2 Sz dt (fun a' b' c' ↦ ρXY a' b' c' * V a' b' c') p q r
  have hGx : IsHorizPeriodic3D Nx Ny Gx :=
    (((hzPer_fluxX hmZ (hmulT hρZ hV)).1).add ((hzPer_fluxX hmY (hmulT hρY hV)).1)).smul (1 / 2)
  have hGy : IsHorizPeriodic3D Nx Ny Gy :=
    (((hzPer_fluxY hmZ (hmulT hρZ hV)).1).add ((hzPer_fluxY hmX (hmulT hρX hV)).1)).smul (1 / 2)
  have hGz : IsTriplyPeriodic3D Nx Ny Nz Gz := by
    have hz1 := hzPer_fluxZ hm hFz1 (hmulT hρ hV)
    have hz2 := hzPer_fluxZ hmXY hFz2 (hmulT hρXY hV)
    exact ⟨hz1.1.add hz2.1, fun i j k ↦ by dsimp only [Gz]; rw [hz1.2, hz2.2]⟩
  have hterm : ∀ i j k,
      V i j k *
        swift3DFluxTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
        V i j k * (ρ i j k * m i j k) - dt * (V i j k * div3D Gx Gy Gz Sx Sy Sz V i j k) :=
    fun i j k ↦ by rw [swift3DFluxTracerMassStep_eq_flux_div]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_div3D_triplyPeriodic_eq_zero hNx hNy hNz hGx hSx.1 hGy hSy.1 hGz hSz hVne]; ring

/-- General flux-driven 3D tracer consistency: when `m \equiv K` and `(ρZ, ρX, ρY, ρXY, ρNext)`
satisfy the 5 dry-mass continuity equations, every stage mixing ratio equals `K` and
`(\rho m)^{n+1} = K \rho^{n+1}`. -/
theorem swift3DFluxTracerMixStep_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ)
    {ρ ρZ ρX ρY ρXY ρNext Fx Fy Fz1 Fz2 Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} (i j k : ℤ)
    (hSx : ∀ p q r, 0 < Sx p q r) (hSy : ∀ p q r, 0 < Sy p q r)
    (hSz : ∀ p q r, 0 < Sz p q r) (hdt : 0 < dt)
    (hρV : IsUniformlyPositive3D (fun p q r ↦ ρ p q r * V p q r))
    (hρZV : IsUniformlyPositive3D (fun p q r ↦ ρZ p q r * V p q r))
    (hρXV : IsUniformlyPositive3D (fun p q r ↦ ρX p q r * V p q r))
    (hρYV : IsUniformlyPositive3D (fun p q r ↦ ρY p q r * V p q r))
    (hρXYV : IsUniformlyPositive3D (fun p q r ↦ ρXY p q r * V p q r))
    (hρNext_ne : ρNext i j k ≠ 0)
    (hEqZ : ∀ p q r, ρZ p q r = ρ p q r - dt * divZ3D Fz1 Sz V p q r)
    (hEqX : ∀ p q r, ρX p q r = ρZ p q r - dt * divX3D Fx Sx V p q r)
    (hEqY : ∀ p q r, ρY p q r = ρZ p q r - dt * divY3D Fy Sy V p q r)
    (hEqXY : ∀ p q r,
      ρXY p q r = ρZ p q r - dt * divX3D Fx Sx V p q r - dt * divY3D Fy Sy V p q r)
    (hEqNext : ρNext i j k = ρXY i j k - dt * divZ3D Fz2 Sz V i j k) :
    let mK : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ K
    swift3DFluxMixZ subgrid ρ ρZ mK Fz1 Sz dt V i j k = K ∧
    swift3DFluxMixX subgrid ρ ρZ ρX mK Fx Fz1 Sx Sz dt V i j k = K ∧
    swift3DFluxMixY subgrid ρ ρZ ρY mK Fy Fz1 Sy Sz dt V i j k = K ∧
    swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY mK Fx Fy Fz1 Sx Sy Sz dt V i j k = K ∧
    swift3DFluxTracerMassStep subgrid ρ ρZ ρX ρY ρXY mK Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
      K * ρNext i j k ∧
    swift3DFluxTracerMixStep subgrid ρ ρZ ρX ρY ρXY ρNext mK Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
      K := by
  intro mK
  have hρZ_ne : ∀ p q r, ρZ p q r ≠ 0 := fun p q r h0 ↦ hρZV.ne_zero p q r (by rw [h0, zero_mul])
  have hρX_ne : ∀ p q r, ρX p q r ≠ 0 := fun p q r h0 ↦ hρXV.ne_zero p q r (by rw [h0, zero_mul])
  have hρY_ne : ∀ p q r, ρY p q r ≠ 0 := fun p q r h0 ↦ hρYV.ne_zero p q r (by rw [h0, zero_mul])
  have hρXY_ne : ∀ p q r, ρXY p q r ≠ 0 :=
    fun p q r h0 ↦ hρXYV.ne_zero p q r (by rw [h0, zero_mul])
  have htrZ : ∀ p q r, swift3DFluxTracerZ subgrid ρ mK Fz1 Sz dt V p q r = K * ρZ p q r :=
    fun p q r ↦ by
      rw [swift3DFluxTracerZ_def, divZ3D_ffslFluxZ3D_const hconst K p q r (hρV.lineZ p q)
        (fun s ↦ hSz p q s) hdt, hEqZ p q r]; dsimp only [mK]; ring
  have hmZ_eq : swift3DFluxMixZ subgrid ρ ρZ mK Fz1 Sz dt V = mK := funext fun p ↦
    funext fun q ↦ funext fun r ↦ by
      rw [swift3DFluxMixZ_def, htrZ p q r, mul_div_cancel_right₀ _ (hρZ_ne p q r)]
  have htrX : ∀ p q r,
      swift3DFluxTracerX subgrid ρ ρZ mK Fx Fz1 Sx Sz dt V p q r = K * ρX p q r :=
    fun p q r ↦ by
      rw [swift3DFluxTracerX_def, htrZ p q r, hmZ_eq,
        divX3D_ffslFluxX3D_const hconst K p q r (hρZV.lineX q r) (fun s ↦ hSx s q r) hdt,
        hEqX p q r]; ring
  have hmX_eq : swift3DFluxMixX subgrid ρ ρZ ρX mK Fx Fz1 Sx Sz dt V = mK := funext fun p ↦
    funext fun q ↦ funext fun r ↦ by
      rw [swift3DFluxMixX_def, htrX p q r, mul_div_cancel_right₀ _ (hρX_ne p q r)]
  have htrY : ∀ p q r,
      swift3DFluxTracerY subgrid ρ ρZ mK Fy Fz1 Sy Sz dt V p q r = K * ρY p q r :=
    fun p q r ↦ by
      rw [swift3DFluxTracerY_def, htrZ p q r, hmZ_eq,
        divY3D_ffslFluxY3D_const hconst K p q r (hρZV.lineY p r) (fun s ↦ hSy p s r) hdt,
        hEqY p q r]; ring
  have hmY_eq : swift3DFluxMixY subgrid ρ ρZ ρY mK Fy Fz1 Sy Sz dt V = mK := funext fun p ↦
    funext fun q ↦ funext fun r ↦ by
      rw [swift3DFluxMixY_def, htrY p q r, mul_div_cancel_right₀ _ (hρY_ne p q r)]
  have htrXY : ∀ p q r,
      swift3DFluxTracerXY subgrid ρ ρZ ρX ρY mK Fx Fy Fz1 Sx Sy Sz dt V p q r = K * ρXY p q r :=
    fun p q r ↦ by
      rw [swift3DFluxTracerXY_def, htrX p q r, htrY p q r, hmX_eq, hmY_eq,
        divY3D_ffslFluxY3D_const hconst K p q r (hρXV.lineY p r) (fun s ↦ hSy p s r) hdt,
        divX3D_ffslFluxX3D_const hconst K p q r (hρYV.lineX q r) (fun s ↦ hSx s q r) hdt,
        hEqX p q r, hEqY p q r, hEqXY p q r]; ring
  have hmXY_eq : swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY mK Fx Fy Fz1 Sx Sy Sz dt V = mK :=
    funext fun p ↦ funext fun q ↦ funext fun r ↦ by
      rw [swift3DFluxMixXY_def, htrXY p q r, mul_div_cancel_right₀ _ (hρXY_ne p q r)]
  have hmass :
      swift3DFluxTracerMassStep subgrid ρ ρZ ρX ρY ρXY mK Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
        K * ρNext i j k := by
    rw [swift3DFluxTracerMassStep_def, htrXY i j k, hmXY_eq,
      divZ3D_ffslFluxZ3D_const hconst K i j k (hρXYV.lineZ i j) (fun s ↦ hSz i j s) hdt,
      hEqNext]; ring
  exact ⟨congr_fun (congr_fun (congr_fun hmZ_eq i) j) k,
    congr_fun (congr_fun (congr_fun hmX_eq i) j) k,
    congr_fun (congr_fun (congr_fun hmY_eq i) j) k,
    congr_fun (congr_fun (congr_fun hmXY_eq i) j) k,
    hmass, by rw [swift3DFluxTracerMixStep_def, hmass, mul_div_cancel_right₀ _ hρNext_ne]⟩

private lemma swift3DFluxTracer_stages_eq_1D (subgrid : SubgridScheme)
    {ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2 Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} {i j k : ℤ}
    (hρZ_ne : ∀ p q r, ρZ p q r ≠ 0) (hρX_ne : ∀ p q r, ρX p q r ≠ 0)
    (hρY_ne : ∀ p q r, ρY p q r ≠ 0) (hρXY_ne : ∀ p q r, ρXY p q r ≠ 0)
    (hEqZ : ∀ p q r, ρZ p q r = ρ p q r - dt * divZ3D Fz1 Sz V p q r)
    (hEqX : ∀ p q r, ρX p q r = ρZ p q r - dt * divX3D Fx Sx V p q r)
    (hEqY : ∀ p q r, ρY p q r = ρZ p q r - dt * divY3D Fy Sy V p q r)
    (hEqXY : ∀ p q r,
      ρXY p q r = ρZ p q r - dt * divX3D Fx Sx V p q r - dt * divY3D Fy Sy V p q r)
    (hEqNext : ρNext i j k = ρXY i j k - dt * divZ3D Fz2 Sz V i j k) :
    (∀ p q r, swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V p q r =
      tracerMixStep1D subgrid (fun s ↦ ρ p q s) (fun s ↦ m p q s) (fun s ↦ Fz1 p q s)
        (fun s ↦ Sz p q s) dt (fun s ↦ V p q s) r) ∧
    (∀ p q r, swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V p q r =
      tracerMixStep1D subgrid (fun s ↦ ρZ s q r)
        (fun s ↦ swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V s q r)
        (fun s ↦ Fx s q r) (fun s ↦ Sx s q r) dt (fun s ↦ V s q r) p) ∧
    (∀ p q r, swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V p q r =
      tracerMixStep1D subgrid (fun s ↦ ρZ p s r)
        (fun s ↦ swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V p s r)
        (fun s ↦ Fy p s r) (fun s ↦ Sy p s r) dt (fun s ↦ V p s r) q) ∧
    (∀ p q r, swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V p q r =
      (1 / 2) *
        (tracerMixStep1D subgrid (fun s ↦ ρX p s r)
          (fun s ↦ swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V p s r)
          (fun s ↦ Fy p s r) (fun s ↦ Sy p s r) dt (fun s ↦ V p s r) q +
         tracerMixStep1D subgrid (fun s ↦ ρY s q r)
          (fun s ↦ swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V s q r)
          (fun s ↦ Fx s q r) (fun s ↦ Sx s q r) dt (fun s ↦ V s q r) p)) ∧
    swift3DFluxTracerMixStep subgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
      tracerMixStep1D subgrid (fun s ↦ ρXY i j s)
        (fun s ↦ swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V i j s)
        (fun s ↦ Fz2 i j s) (fun s ↦ Sz i j s) dt (fun s ↦ V i j s) k := by
  refine ⟨fun p q r ↦ ?_, fun p q r ↦ ?_, fun p q r ↦ ?_, fun p q r ↦ ?_, ?_⟩
  · simp only [swift3DFluxMixZ_def, swift3DFluxTracerZ_def, hEqZ p q r, tracerMixStep1D_def,
      tracerMassStep1D_def, divZ3D_def, ffslFluxZ3D_def]
  · rw [swift3DFluxMixX_def, swift3DFluxTracerX_def, hEqX p q r, tracerMixStep1D_def,
      tracerMassStep1D_def, swift3DFluxMixZ_def, mul_div_cancel₀ _ (hρZ_ne p q r)]
    simp only [divX3D_def, ffslFluxX3D_def, swift3DFluxMixZ_def]
  · rw [swift3DFluxMixY_def, swift3DFluxTracerY_def, hEqY p q r, tracerMixStep1D_def,
      tracerMassStep1D_def, swift3DFluxMixZ_def, mul_div_cancel₀ _ (hρZ_ne p q r)]
    simp only [divY3D_def, ffslFluxY3D_def, swift3DFluxMixZ_def]
  · have hρXY_eq1 : ρX p q r - dt * div1D (fun s ↦ Fy p s r) (fun s ↦ Sy p s r)
        (fun s ↦ V p s r) q = ρXY p q r := by rw [← divY3D_def, hEqXY p q r, hEqX p q r]
    have hρXY_eq2 : ρY p q r - dt * div1D (fun s ↦ Fx s q r) (fun s ↦ Sx s q r)
        (fun s ↦ V s q r) p = ρXY p q r := by rw [← divX3D_def, hEqXY p q r, hEqY p q r]; ring
    have hmulX : ρX p q r * swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V p q r =
        swift3DFluxTracerX subgrid ρ ρZ m Fx Fz1 Sx Sz dt V p q r := by
      rw [swift3DFluxMixX_def, mul_div_cancel₀ _ (hρX_ne p q r)]
    have hmulY : ρY p q r * swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V p q r =
        swift3DFluxTracerY subgrid ρ ρZ m Fy Fz1 Sy Sz dt V p q r := by
      rw [swift3DFluxMixY_def, mul_div_cancel₀ _ (hρY_ne p q r)]
    rw [swift3DFluxMixXY_def, swift3DFluxTracerXY_def, tracerMixStep1D_def, tracerMixStep1D_def,
      tracerMassStep1D_def, tracerMassStep1D_def, hρXY_eq1, hρXY_eq2, hmulX, hmulY]
    simp only [divX3D_def, divY3D_def, ffslFluxX3D_def, ffslFluxY3D_def]; ring
  · rw [swift3DFluxTracerMixStep_def, swift3DFluxTracerMassStep_def, hEqNext,
      tracerMixStep1D_def, tracerMassStep1D_def, swift3DFluxMixXY_def,
      mul_div_cancel₀ _ (hρXY_ne i j k)]
    simp only [divZ3D_def, ffslFluxZ3D_def, swift3DFluxMixXY_def]

/-- General flux-driven 3D arbitrary-Courant monotonicity theorem: for any cell-average-preserving,
range-bounded subgrid scheme, if `mMin ≤ m ≤ mMax` everywhere and intermediate densities satisfy
the 5 continuity equations and are positive, then `mMin ≤ m^{n+1}_{i,j,k} ≤ mMax` at arbitrarily
large Courant numbers. -/
theorem swift3DFluxTracerMixStep_mem_Icc {subgrid : SubgridScheme}
    (havg : IsCellAvgSubgrid subgrid) (hrange : IsRangeBoundedSubgrid subgrid)
    {ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2 Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ}
    {dt : ℝ} {i j k : ℤ} {mMin mMax : ℝ}
    (hV : ∀ p q r, 0 < V p q r)
    (hSx : ∀ p q r, 0 < Sx p q r) (hSy : ∀ p q r, 0 < Sy p q r)
    (hSz : ∀ p q r, 0 < Sz p q r) (hdt : 0 < dt)
    (hρV : IsUniformlyPositive3D (fun p q r ↦ ρ p q r * V p q r))
    (hρZV : IsUniformlyPositive3D (fun p q r ↦ ρZ p q r * V p q r))
    (hρXV : IsUniformlyPositive3D (fun p q r ↦ ρX p q r * V p q r))
    (hρYV : IsUniformlyPositive3D (fun p q r ↦ ρY p q r * V p q r))
    (hρXYV : IsUniformlyPositive3D (fun p q r ↦ ρXY p q r * V p q r))
    (hρNext_pos : 0 < ρNext i j k)
    (hEqZ : ∀ p q r, ρZ p q r = ρ p q r - dt * divZ3D Fz1 Sz V p q r)
    (hEqX : ∀ p q r, ρX p q r = ρZ p q r - dt * divX3D Fx Sx V p q r)
    (hEqY : ∀ p q r, ρY p q r = ρZ p q r - dt * divY3D Fy Sy V p q r)
    (hEqXY : ∀ p q r,
      ρXY p q r = ρZ p q r - dt * divX3D Fx Sx V p q r - dt * divY3D Fy Sy V p q r)
    (hEqNext : ρNext i j k = ρXY i j k - dt * divZ3D Fz2 Sz V i j k)
    (hm : ∀ p q r, mMin ≤ m p q r ∧ m p q r ≤ mMax) :
    mMin ≤
        swift3DFluxTracerMixStep subgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k ∧
      swift3DFluxTracerMixStep subgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k ≤
        mMax := by
  have hρZ_pos := fun p q r ↦ pos_of_mul_pos_left (hρZV.pos p q r) (hV p q r).le
  have hρX_pos := fun p q r ↦ pos_of_mul_pos_left (hρXV.pos p q r) (hV p q r).le
  have hρY_pos := fun p q r ↦ pos_of_mul_pos_left (hρYV.pos p q r) (hV p q r).le
  have hρXY_pos := fun p q r ↦ pos_of_mul_pos_left (hρXYV.pos p q r) (hV p q r).le
  obtain ⟨hZ1, hX1, hY1, hXY1, hF1⟩ := swift3DFluxTracer_stages_eq_1D subgrid
    (fun p q r ↦ (hρZ_pos p q r).ne') (fun p q r ↦ (hρX_pos p q r).ne')
    (fun p q r ↦ (hρY_pos p q r).ne') (fun p q r ↦ (hρXY_pos p q r).ne')
    hEqZ hEqX hEqY hEqXY hEqNext
  have hmZ : ∀ p q r, mMin ≤ swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V p q r ∧
      swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V p q r ≤ mMax := fun p q r ↦ by
    rw [hZ1 p q r]
    exact tracerMixStep1D_mem_Icc havg hrange (hρV.lineZ p q) (hV p q r) (fun s ↦ hSz p q s) hdt
      (fun s ↦ hm p q s) (by rw [← divZ3D_def, ← hEqZ p q r]; exact hρZ_pos p q r)
  have hmX : ∀ p q r, mMin ≤ swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V p q r ∧
      swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V p q r ≤ mMax := fun p q r ↦ by
    rw [hX1 p q r]
    exact tracerMixStep1D_mem_Icc havg hrange (hρZV.lineX q r) (hV p q r) (fun s ↦ hSx s q r) hdt
      (fun s ↦ hmZ s q r) (by rw [← divX3D_def, ← hEqX p q r]; exact hρX_pos p q r)
  have hmY : ∀ p q r, mMin ≤ swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V p q r ∧
      swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V p q r ≤ mMax := fun p q r ↦ by
    rw [hY1 p q r]
    exact tracerMixStep1D_mem_Icc havg hrange (hρZV.lineY p r) (hV p q r) (fun s ↦ hSy p s r) hdt
      (fun s ↦ hmZ p s r) (by rw [← divY3D_def, ← hEqY p q r]; exact hρY_pos p q r)
  have hmXY : ∀ p q r,
      mMin ≤ swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V p q r ∧
      swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V p q r ≤ mMax :=
    fun p q r ↦ by
      have hb1 := tracerMixStep1D_mem_Icc havg hrange (hρXV.lineY p r) (hV p q r)
        (fun s ↦ hSy p s r) hdt (fun s ↦ hmX p s r)
        (by rw [← divY3D_def, hEqX p q r, ← hEqXY p q r]; exact hρXY_pos p q r)
      have hb2 := tracerMixStep1D_mem_Icc havg hrange (hρYV.lineX q r) (hV p q r)
        (fun s ↦ hSx s q r) hdt (fun s ↦ hmY s q r)
        (by have h2 : ρY p q r - dt * divX3D Fx Sx V p q r = ρXY p q r := by
              rw [hEqY p q r, hEqXY p q r]; ring
            rw [← divX3D_def, h2]; exact hρXY_pos p q r)
      rw [hXY1 p q r]; exact ⟨by linarith, by linarith⟩
  rw [hF1]
  exact tracerMixStep1D_mem_Icc havg hrange (hρXYV.lineZ i j) (hV i j k) (fun s ↦ hSz i j s) hdt
    (fun s ↦ hmXY i j s) (by rw [← divZ3D_def, ← hEqNext]; exact hρNext_pos)

/-- General flux-driven 3D arbitrary-Courant positivity preservation for `ppmLimitedSubgrid`
without requiring a global upper bound on `m`. -/
theorem swift3DFluxTracerMixStep_ppmLimited_nonneg
    {ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2 Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} {i j k : ℤ}
    (hV : ∀ p q r, 0 < V p q r)
    (hSx : ∀ p q r, 0 < Sx p q r) (hSy : ∀ p q r, 0 < Sy p q r)
    (hSz : ∀ p q r, 0 < Sz p q r) (hdt : 0 < dt)
    (hρV : IsUniformlyPositive3D (fun p q r ↦ ρ p q r * V p q r))
    (hρZV : IsUniformlyPositive3D (fun p q r ↦ ρZ p q r * V p q r))
    (hρXV : IsUniformlyPositive3D (fun p q r ↦ ρX p q r * V p q r))
    (hρYV : IsUniformlyPositive3D (fun p q r ↦ ρY p q r * V p q r))
    (hρXYV : IsUniformlyPositive3D (fun p q r ↦ ρXY p q r * V p q r))
    (hρNext_pos : 0 < ρNext i j k)
    (hEqZ : ∀ p q r, ρZ p q r = ρ p q r - dt * divZ3D Fz1 Sz V p q r)
    (hEqX : ∀ p q r, ρX p q r = ρZ p q r - dt * divX3D Fx Sx V p q r)
    (hEqY : ∀ p q r, ρY p q r = ρZ p q r - dt * divY3D Fy Sy V p q r)
    (hEqXY : ∀ p q r,
      ρXY p q r = ρZ p q r - dt * divX3D Fx Sx V p q r - dt * divY3D Fy Sy V p q r)
    (hEqNext : ρNext i j k = ρXY i j k - dt * divZ3D Fz2 Sz V i j k)
    (hm : ∀ p q r, 0 ≤ m p q r) :
    0 ≤ swift3DFluxTracerMixStep ppmLimitedSubgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2
      Sx Sy Sz dt V i j k := by
  have hρZ_pos := fun p q r ↦ pos_of_mul_pos_left (hρZV.pos p q r) (hV p q r).le
  have hρX_pos := fun p q r ↦ pos_of_mul_pos_left (hρXV.pos p q r) (hV p q r).le
  have hρY_pos := fun p q r ↦ pos_of_mul_pos_left (hρYV.pos p q r) (hV p q r).le
  have hρXY_pos := fun p q r ↦ pos_of_mul_pos_left (hρXYV.pos p q r) (hV p q r).le
  obtain ⟨hZ1, hX1, hY1, hXY1, hF1⟩ := swift3DFluxTracer_stages_eq_1D ppmLimitedSubgrid
    (fun p q r ↦ (hρZ_pos p q r).ne') (fun p q r ↦ (hρX_pos p q r).ne')
    (fun p q r ↦ (hρY_pos p q r).ne') (fun p q r ↦ (hρXY_pos p q r).ne')
    hEqZ hEqX hEqY hEqXY hEqNext
  have hmZ : ∀ p q r, 0 ≤ swift3DFluxMixZ ppmLimitedSubgrid ρ ρZ m Fz1 Sz dt V p q r :=
    fun p q r ↦ by
      rw [hZ1 p q r]
      exact tracerMixStep1D_ppmLimited_nonneg (hρV.lineZ p q) (hV p q r) (fun s ↦ hSz p q s) hdt
        (fun s ↦ hm p q s) (by rw [← divZ3D_def, ← hEqZ p q r]; exact hρZ_pos p q r)
  have hmX : ∀ p q r, 0 ≤ swift3DFluxMixX ppmLimitedSubgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V p q r :=
    fun p q r ↦ by
      rw [hX1 p q r]
      exact tracerMixStep1D_ppmLimited_nonneg (hρZV.lineX q r) (hV p q r) (fun s ↦ hSx s q r) hdt
        (fun s ↦ hmZ s q r) (by rw [← divX3D_def, ← hEqX p q r]; exact hρX_pos p q r)
  have hmY : ∀ p q r, 0 ≤ swift3DFluxMixY ppmLimitedSubgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V p q r :=
    fun p q r ↦ by
      rw [hY1 p q r]
      exact tracerMixStep1D_ppmLimited_nonneg (hρZV.lineY p r) (hV p q r) (fun s ↦ hSy p s r) hdt
        (fun s ↦ hmZ p s r) (by rw [← divY3D_def, ← hEqY p q r]; exact hρY_pos p q r)
  have hmXY : ∀ p q r,
      0 ≤ swift3DFluxMixXY ppmLimitedSubgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V p q r :=
    fun p q r ↦ by
      have hb1 := tracerMixStep1D_ppmLimited_nonneg (hρXV.lineY p r) (hV p q r)
        (fun s ↦ hSy p s r) hdt (fun s ↦ hmX p s r)
        (by rw [← divY3D_def, hEqX p q r, ← hEqXY p q r]; exact hρXY_pos p q r)
      have hb2 := tracerMixStep1D_ppmLimited_nonneg (hρYV.lineX q r) (hV p q r)
        (fun s ↦ hSx s q r) hdt (fun s ↦ hmY s q r)
        (by have h2 : ρY p q r - dt * divX3D Fx Sx V p q r = ρXY p q r := by
              rw [hEqY p q r, hEqXY p q r]; ring
            rw [← divX3D_def, h2]; exact hρXY_pos p q r)
      rw [hXY1 p q r]; linarith
  rw [hF1]
  exact tracerMixStep1D_ppmLimited_nonneg (hρXYV.lineZ i j) (hV i j k) (fun s ↦ hSz i j s) hdt
    (fun s ↦ hmXY i j s) (by rw [← divZ3D_def, ← hEqNext]; exact hρNext_pos)

/-! ### Co-Located 3D SWIFT Tracer Scheme (Section 5.1.2) -/

/-- Co-located 3D SWIFT first vertical half-step tracer mass `(\rho m)^z`. -/
noncomputable def swift3DTracerZ (subgrid : SubgridScheme)
    (ρ m uz Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerZ subgrid ρ m (swift3DFluxZ1 subgrid ρ uz Sz dt V) Sz dt V i j k

/-- Co-located 3D SWIFT first vertical half-step mixing ratio `m^z = (\rho m)^z / \rho^z`. -/
noncomputable def swift3DMixZ (subgrid : SubgridScheme)
    (ρ m uz Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DTracerZ subgrid ρ m uz Sz dt V i j k / swift3DRhoZ subgrid ρ uz Sz dt V i j k

/-- Co-located 3D SWIFT `x`-stage tracer mass `(\rho m)^x`. -/
noncomputable def swift3DTracerX (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerX subgrid ρ (swift3DRhoZ subgrid ρ uz Sz dt V) m
    (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) (swift3DFluxZ1 subgrid ρ uz Sz dt V)
    Sx Sz dt V i j k

/-- Co-located 3D SWIFT `x`-stage mixing ratio `m^x = (\rho m)^x / \rho^x`. -/
noncomputable def swift3DMixX (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DTracerX subgrid ρ m ux uy uz Sx Sy Sz dt V i j k /
    swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V i j k

/-- Co-located 3D SWIFT `y`-stage tracer mass `(\rho m)^y`. -/
noncomputable def swift3DTracerY (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerY subgrid ρ (swift3DRhoZ subgrid ρ uz Sz dt V) m
    (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V) (swift3DFluxZ1 subgrid ρ uz Sz dt V)
    Sy Sz dt V i j k

/-- Co-located 3D SWIFT `y`-stage mixing ratio `m^y = (\rho m)^y / \rho^y`. -/
noncomputable def swift3DMixY (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DTracerY subgrid ρ m ux uy uz Sx Sy Sz dt V i j k /
    swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V i j k

/-- Co-located 3D SWIFT horizontal symmetric tracer mass `(\rho m)^{xy}`. -/
noncomputable def swift3DTracerXY (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerXY subgrid ρ (swift3DRhoZ subgrid ρ uz Sz dt V)
    (swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V)
    (swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V) m
    (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V)
    (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V)
    (swift3DFluxZ1 subgrid ρ uz Sz dt V) Sx Sy Sz dt V i j k

/-- Co-located 3D SWIFT horizontal mixing ratio `m^{xy} = (\rho m)^{xy} / \rho^{xy}`. -/
noncomputable def swift3DMixXY (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DTracerXY subgrid ρ m ux uy uz Sx Sy Sz dt V i j k /
    swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V i j k

/-- Co-located 3D SWIFT full-step tracer mass update `(\rho m)^{n+1}`. -/
noncomputable def swift3DTracerMassStep (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerMassStep subgrid ρ (swift3DRhoZ subgrid ρ uz Sz dt V)
    (swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V)
    (swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V)
    (swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V) m
    (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V)
    (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V)
    (swift3DFluxZ1 subgrid ρ uz Sz dt V)
    (swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V) Sx Sy Sz dt V i j k

/-- Co-located 3D SWIFT full-step tracer mixing ratio `m^{n+1} = (\rho m)^{n+1} / \rho^{n+1}`. -/
noncomputable def swift3DTracerMixStep (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DTracerMassStep subgrid ρ m ux uy uz Sx Sy Sz dt V i j k /
    swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k

@[simp, grind =] lemma swift3DTracerZ_def (subgrid : SubgridScheme)
    (ρ m uz Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DTracerZ subgrid ρ m uz Sz dt V i j k =
      swift3DFluxTracerZ subgrid ρ m (swift3DFluxZ1 subgrid ρ uz Sz dt V) Sz dt V i j k := rfl

@[simp, grind =] lemma swift3DMixZ_def (subgrid : SubgridScheme)
    (ρ m uz Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DMixZ subgrid ρ m uz Sz dt V i j k =
      swift3DTracerZ subgrid ρ m uz Sz dt V i j k / swift3DRhoZ subgrid ρ uz Sz dt V i j k := rfl

@[simp, grind =] lemma swift3DTracerX_def (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DTracerX subgrid ρ m ux uy uz Sx Sy Sz dt V i j k =
      swift3DFluxTracerX subgrid ρ (swift3DRhoZ subgrid ρ uz Sz dt V) m
        (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) (swift3DFluxZ1 subgrid ρ uz Sz dt V)
        Sx Sz dt V i j k := rfl

@[simp, grind =] lemma swift3DMixX_def (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DMixX subgrid ρ m ux uy uz Sx Sy Sz dt V i j k =
      swift3DTracerX subgrid ρ m ux uy uz Sx Sy Sz dt V i j k /
        swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V i j k := rfl

@[simp, grind =] lemma swift3DTracerY_def (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DTracerY subgrid ρ m ux uy uz Sx Sy Sz dt V i j k =
      swift3DFluxTracerY subgrid ρ (swift3DRhoZ subgrid ρ uz Sz dt V) m
        (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V) (swift3DFluxZ1 subgrid ρ uz Sz dt V)
        Sy Sz dt V i j k := rfl

@[simp, grind =] lemma swift3DMixY_def (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DMixY subgrid ρ m ux uy uz Sx Sy Sz dt V i j k =
      swift3DTracerY subgrid ρ m ux uy uz Sx Sy Sz dt V i j k /
        swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V i j k := rfl

@[grind =] lemma swift3DTracerXY_def (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DTracerXY subgrid ρ m ux uy uz Sx Sy Sz dt V i j k =
      swift3DFluxTracerXY subgrid ρ (swift3DRhoZ subgrid ρ uz Sz dt V)
        (swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V)
        (swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V) m
        (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V)
        (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V)
        (swift3DFluxZ1 subgrid ρ uz Sz dt V) Sx Sy Sz dt V i j k := rfl

@[grind =] lemma swift3DMixXY_def (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DMixXY subgrid ρ m ux uy uz Sx Sy Sz dt V i j k =
      swift3DTracerXY subgrid ρ m ux uy uz Sx Sy Sz dt V i j k /
        swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V i j k := rfl

@[grind =] lemma swift3DTracerMassStep_def (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DTracerMassStep subgrid ρ m ux uy uz Sx Sy Sz dt V i j k =
      swift3DFluxTracerMassStep subgrid ρ (swift3DRhoZ subgrid ρ uz Sz dt V)
        (swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V)
        (swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V)
        (swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V) m
        (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V)
        (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V)
        (swift3DFluxZ1 subgrid ρ uz Sz dt V)
        (swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V) Sx Sy Sz dt V i j k := rfl

@[grind =] lemma swift3DTracerMixStep_def (subgrid : SubgridScheme)
    (ρ m ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DTracerMixStep subgrid ρ m ux uy uz Sx Sy Sz dt V i j k =
      swift3DTracerMassStep subgrid ρ m ux uy uz Sx Sy Sz dt V i j k /
        swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k := rfl

/-- Co-located 3D SWIFT global tracer mass conservation on `[0, Nx) × [0, Ny) × [a, b]` under
horizontal periodicity and zero vertical dry-mass fluxes at `a - 1` and `b`. -/
theorem swift3DTracerMassStep_conservation_horizPeriodic {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid)
    {ρ m ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ}
    {dt : ℝ} {Nx Ny : ℕ} {a b : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hab : a ≤ b)
    (hρ : IsHorizPeriodic3D Nx Ny ρ) (hm : IsHorizPeriodic3D Nx Ny m)
    (hux : IsHorizPeriodic3D Nx Ny ux) (huy : IsHorizPeriodic3D Nx Ny uy)
    (huz : IsHorizPeriodic3D Nx Ny uz)
    (hSx : IsHorizPeriodic3D Nx Ny Sx) (hSy : IsHorizPeriodic3D Nx Ny Sy)
    (hSz : IsHorizPeriodic3D Nx Ny Sz) (hV : IsHorizPeriodic3D Nx Ny V)
    (hρV : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      IsUniformlyPositive (fun r ↦ ρ i j r * V i j r))
    (hρXYV : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      IsUniformlyPositive
        (fun r ↦ swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V i j r * V i j r))
    (hFz1a : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      swift3DFluxZ1 subgrid ρ uz Sz dt V i j (a - 1) = 0)
    (hFz1b : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      swift3DFluxZ1 subgrid ρ uz Sz dt V i j b = 0)
    (hFz2a : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V i j (a - 1) = 0)
    (hFz2b : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V i j b = 0)
    (hVne : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      ∀ k ∈ Icc a b, V i j k ≠ 0) :
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Icc a b,
      V i j k * swift3DTracerMassStep subgrid ρ m ux uy uz Sx Sy Sz dt V i j k =
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Icc a b,
      V i j k * (ρ i j k * m i j k) := by
  have huz2 := huz.div (isHorizPeriodic3D_const Nx Ny 2)
  have hFz1 : IsHorizPeriodic3D Nx Ny (swift3DFluxZ1 subgrid ρ uz Sz dt V) :=
    isHorizPeriodic3D_ffslFluxZ3D subgrid hρ huz2 hSz hV
  have hρZ : IsHorizPeriodic3D Nx Ny (swift3DRhoZ subgrid ρ uz Sz dt V) :=
    hρ.sub ((isHorizPeriodic3D_divZ3D hFz1 hSz hV).smul dt)
  have hFx : IsHorizPeriodic3D Nx Ny (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) :=
    isHorizPeriodic3D_swift3DFluxX hsh hρ hux huy huz hSx hSy hSz hV
  have hFy : IsHorizPeriodic3D Nx Ny (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V) :=
    isHorizPeriodic3D_swift3DFluxY hsh hρ hux huy huz hSx hSy hSz hV
  have hρX : IsHorizPeriodic3D Nx Ny (swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V) :=
    hρZ.sub ((isHorizPeriodic3D_divX3D hFx hSx hV).smul dt)
  have hρY : IsHorizPeriodic3D Nx Ny (swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V) :=
    hρZ.sub ((isHorizPeriodic3D_divY3D hFy hSy hV).smul dt)
  exact swift3DFluxTracerMassStep_conservation_horizPeriodic hsh hNx hNy hab
    hρ hρZ hρX hρY hm hFx hFy hFz1 hSx hSy hSz hV hρV hρXYV hFz1a hFz1b hFz2a hFz2b hVne

/-- Co-located 3D SWIFT global tracer mass conservation on `[0, Nx) × [0, Ny) × [0, Nz)` under
triple periodicity. -/
theorem swift3DTracerMassStep_conservation_triplyPeriodic {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid)
    {ρ m ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ}
    {dt : ℝ} {Nx Ny Nz : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hNz : 0 < Nz)
    (hρ : IsTriplyPeriodic3D Nx Ny Nz ρ)
    (hρZ : IsTriplyPeriodic3D Nx Ny Nz (swift3DRhoZ subgrid ρ uz Sz dt V))
    (hρX : IsTriplyPeriodic3D Nx Ny Nz (swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hρY : IsTriplyPeriodic3D Nx Ny Nz (swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hρXY : IsTriplyPeriodic3D Nx Ny Nz (swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hm : IsTriplyPeriodic3D Nx Ny Nz m)
    (hFx : IsTriplyPeriodic3D Nx Ny Nz (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hFy : IsTriplyPeriodic3D Nx Ny Nz (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hFz1 : IsTriplyPeriodic3D Nx Ny Nz (swift3DFluxZ1 subgrid ρ uz Sz dt V))
    (hFz2 : IsTriplyPeriodic3D Nx Ny Nz (swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hSx : IsTriplyPeriodic3D Nx Ny Nz Sx) (hSy : IsTriplyPeriodic3D Nx Ny Nz Sy)
    (hSz : IsTriplyPeriodic3D Nx Ny Nz Sz) (hV : IsTriplyPeriodic3D Nx Ny Nz V)
    (hVne : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      ∀ k ∈ Ico (0 : ℤ) (Nz : ℤ), V i j k ≠ 0) :
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Ico (0 : ℤ) (Nz : ℤ),
      V i j k * swift3DTracerMassStep subgrid ρ m ux uy uz Sx Sy Sz dt V i j k =
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Ico (0 : ℤ) (Nz : ℤ),
      V i j k * (ρ i j k * m i j k) :=
  swift3DFluxTracerMassStep_conservation_triplyPeriodic hsh hNx hNy hNz
    hρ hρZ hρX hρY hρXY hm hFx hFy hFz1 hFz2 hSx hSy hSz hV hVne

/-- Co-located 3D SWIFT tracer consistency (constant preservation): if `m \equiv K`, then every
stage mixing ratio equals `K`, `(\rho m)^{n+1} = K \rho^{n+1}`, and `m^{n+1} = K`. -/
theorem swift3DTracerMixStep_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ)
    {ρ ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} (i j k : ℤ)
    (hSx : ∀ p q r, 0 < Sx p q r) (hSy : ∀ p q r, 0 < Sy p q r)
    (hSz : ∀ p q r, 0 < Sz p q r) (hdt : 0 < dt)
    (hρV : IsUniformlyPositive3D (fun p q r ↦ ρ p q r * V p q r))
    (hρZV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoZ subgrid ρ uz Sz dt V p q r * V p q r))
    (hρXV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρYV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρXYV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρNext_ne : swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k ≠ 0) :
    let mK : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ K
    swift3DMixZ subgrid ρ mK uz Sz dt V i j k = K ∧
    swift3DMixX subgrid ρ mK ux uy uz Sx Sy Sz dt V i j k = K ∧
    swift3DMixY subgrid ρ mK ux uy uz Sx Sy Sz dt V i j k = K ∧
    swift3DMixXY subgrid ρ mK ux uy uz Sx Sy Sz dt V i j k = K ∧
    swift3DTracerMassStep subgrid ρ mK ux uy uz Sx Sy Sz dt V i j k =
      K * swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k ∧
    swift3DTracerMixStep subgrid ρ mK ux uy uz Sx Sy Sz dt V i j k = K :=
  swift3DFluxTracerMixStep_const hconst K i j k hSx hSy hSz hdt hρV hρZV hρXV hρYV hρXYV
    hρNext_ne
    (fun p q r ↦ by rw [swift3DRhoZ_def]; rfl)
    (fun p q r ↦ swift3DRhoX_def subgrid ρ ux uy uz Sx Sy Sz dt V p q r)
    (fun p q r ↦ swift3DRhoY_def subgrid ρ ux uy uz Sx Sy Sz dt V p q r)
    (fun p q r ↦ swift3DRhoXY_eq_flux_div subgrid ρ ux uy uz Sx Sy Sz dt V p q r)
    (by rw [swift3DDensityStep_def]; rfl)

/-- Co-located 3D SWIFT arbitrary-Courant monotonicity for any cell-average-preserving,
range-bounded subgrid scheme. -/
theorem swift3DTracerMixStep_mem_Icc {subgrid : SubgridScheme}
    (havg : IsCellAvgSubgrid subgrid) (hrange : IsRangeBoundedSubgrid subgrid)
    {ρ m ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} {i j k : ℤ} {mMin mMax : ℝ}
    (hV : ∀ p q r, 0 < V p q r)
    (hSx : ∀ p q r, 0 < Sx p q r) (hSy : ∀ p q r, 0 < Sy p q r)
    (hSz : ∀ p q r, 0 < Sz p q r) (hdt : 0 < dt)
    (hρV : IsUniformlyPositive3D (fun p q r ↦ ρ p q r * V p q r))
    (hρZV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoZ subgrid ρ uz Sz dt V p q r * V p q r))
    (hρXV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρYV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρXYV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρNext_pos : 0 < swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k)
    (hm : ∀ p q r, mMin ≤ m p q r ∧ m p q r ≤ mMax) :
    mMin ≤ swift3DTracerMixStep subgrid ρ m ux uy uz Sx Sy Sz dt V i j k ∧
      swift3DTracerMixStep subgrid ρ m ux uy uz Sx Sy Sz dt V i j k ≤ mMax :=
  swift3DFluxTracerMixStep_mem_Icc havg hrange hV hSx hSy hSz hdt hρV hρZV hρXV hρYV hρXYV
    hρNext_pos
    (fun p q r ↦ by rw [swift3DRhoZ_def]; rfl)
    (fun p q r ↦ swift3DRhoX_def subgrid ρ ux uy uz Sx Sy Sz dt V p q r)
    (fun p q r ↦ swift3DRhoY_def subgrid ρ ux uy uz Sx Sy Sz dt V p q r)
    (fun p q r ↦ swift3DRhoXY_eq_flux_div subgrid ρ ux uy uz Sx Sy Sz dt V p q r)
    (by rw [swift3DDensityStep_def]; rfl) hm

/-- Co-located 3D SWIFT arbitrary-Courant monotonicity specialized to `ppmLimitedSubgrid`. -/
theorem swift3DTracerMixStep_ppmLimited_mem_Icc
    {ρ m ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} {i j k : ℤ} {mMin mMax : ℝ}
    (hV : ∀ p q r, 0 < V p q r)
    (hSx : ∀ p q r, 0 < Sx p q r) (hSy : ∀ p q r, 0 < Sy p q r)
    (hSz : ∀ p q r, 0 < Sz p q r) (hdt : 0 < dt)
    (hρV : IsUniformlyPositive3D (fun p q r ↦ ρ p q r * V p q r))
    (hρZV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoZ ppmLimitedSubgrid ρ uz Sz dt V p q r * V p q r))
    (hρXV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoX ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρYV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoY ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρXYV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoXY ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρNext_pos : 0 < swift3DDensityStep ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V i j k)
    (hm : ∀ p q r, mMin ≤ m p q r ∧ m p q r ≤ mMax) :
    mMin ≤ swift3DTracerMixStep ppmLimitedSubgrid ρ m ux uy uz Sx Sy Sz dt V i j k ∧
      swift3DTracerMixStep ppmLimitedSubgrid ρ m ux uy uz Sx Sy Sz dt V i j k ≤ mMax :=
  swift3DTracerMixStep_mem_Icc isCellAvgSubgrid_ppmLimited isRangeBoundedSubgrid_ppmLimited
    hV hSx hSy hSz hdt hρV hρZV hρXV hρYV hρXYV hρNext_pos hm

/-- Co-located 3D SWIFT arbitrary-Courant positivity preservation for `ppmLimitedSubgrid` without
requiring a global upper bound on `m`. -/
theorem swift3DTracerMixStep_ppmLimited_nonneg
    {ρ m ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} {i j k : ℤ}
    (hV : ∀ p q r, 0 < V p q r)
    (hSx : ∀ p q r, 0 < Sx p q r) (hSy : ∀ p q r, 0 < Sy p q r)
    (hSz : ∀ p q r, 0 < Sz p q r) (hdt : 0 < dt)
    (hρV : IsUniformlyPositive3D (fun p q r ↦ ρ p q r * V p q r))
    (hρZV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoZ ppmLimitedSubgrid ρ uz Sz dt V p q r * V p q r))
    (hρXV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoX ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρYV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoY ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρXYV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DRhoXY ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V p q r * V p q r))
    (hρNext_pos : 0 < swift3DDensityStep ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V i j k)
    (hm : ∀ p q r, 0 ≤ m p q r) :
    0 ≤ swift3DTracerMixStep ppmLimitedSubgrid ρ m ux uy uz Sx Sy Sz dt V i j k :=
  swift3DFluxTracerMixStep_ppmLimited_nonneg hV hSx hSy hSz hdt hρV hρZV hρXV hρYV hρXYV
    hρNext_pos
    (fun p q r ↦ by rw [swift3DRhoZ_def]; rfl)
    (fun p q r ↦ swift3DRhoX_def ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V p q r)
    (fun p q r ↦ swift3DRhoY_def ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V p q r)
    (fun p q r ↦ swift3DRhoXY_eq_flux_div ppmLimitedSubgrid ρ ux uy uz Sx Sy Sz dt V p q r)
    (by rw [swift3DDensityStep_def]; rfl) hm

/-- Concrete 3D large-Courant (`c = 2 > 1`) non-vacuity witness for 3D SWIFT monotonicity: on a
unit 3D mesh with constant positive density `\rho \equiv 1`, wind `(ux, uy, uz) \equiv (2, 2, 2)`
having Courant number `2 > 1` in all three coordinate directions, and non-constant `[0, 1]`
checkerboard tracer `m`, every intermediate density positivity hypothesis holds simultaneously and
`0 ≤ swift3DTracerMixStep ppmLimitedSubgrid ... i j k ≤ 1` everywhere. -/
theorem swift3D_largeCourant_c2_nonvacuity :
    let ρ : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let u : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 2
    let S : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let V : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let dt : ℝ := 1
    let m : ℤ → ℤ → ℤ → ℝ := fun i j k ↦ if (i + j + k) % 2 = 0 then 1 else 0
    1 < NumericalAnalysis.courantNumber (u 0 0 0) dt 1 ∧
      m 0 0 0 = 1 ∧ m 1 0 0 = 0 ∧
      (∀ i j k : ℤ,
        0 ≤ swift3DTracerMixStep ppmLimitedSubgrid ρ m u u u S S S dt V i j k ∧
          swift3DTracerMixStep ppmLimitedSubgrid ρ m u u u S S S dt V i j k ≤ 1) := by
  intro ρ u S V dt m
  have hV : IsUniformlyPositive3D V := isUniformlyPositive3D_const one_pos
  have hS : ∀ p q r : ℤ, 0 < S p q r := fun _ _ _ ↦ one_pos
  have hσz : swift3DSigmaZ ppmLimitedSubgrid u S dt V = ρ := funext fun p ↦ funext fun q ↦
    funext fun r ↦ by
      rw [swift3DSigmaZ_eq_divZ isConstPreservingSubgrid_ppmLimited p q r (hV.lineZ p q)
        (fun _ ↦ one_pos) one_pos, divZ3D_def, div1D_def]; norm_num [u, S, V, dt, ρ]
  have hσx : swift3DSigmaX ppmLimitedSubgrid u u S S dt V = ρ := funext fun p ↦ funext fun q ↦
    funext fun r ↦ by
      rw [swift3DSigmaX_def, hσz, divX3D_ffslFluxX3D_const isConstPreservingSubgrid_ppmLimited 1
        p q r (hV.lineX q r) (fun _ ↦ one_pos) one_pos, divX3D_def, div1D_def]
      norm_num [u, S, V, dt, ρ]
  have hσy : swift3DSigmaY ppmLimitedSubgrid u u S S dt V = ρ := funext fun p ↦ funext fun q ↦
    funext fun r ↦ by
      rw [swift3DSigmaY_def, hσz, divY3D_ffslFluxY3D_const isConstPreservingSubgrid_ppmLimited 1
        p q r (hV.lineY p r) (fun _ ↦ one_pos) one_pos, divY3D_def, div1D_def]
      norm_num [u, S, V, dt, ρ]
  have hσxy : swift3DSigmaXY ppmLimitedSubgrid u u u S S S dt V = ρ := funext fun p ↦
    funext fun q ↦ funext fun r ↦ by
      rw [swift3DSigmaXY_def, hσz, divX3D_ffslFluxX3D_const isConstPreservingSubgrid_ppmLimited 1
        p q r (hV.lineX q r) (fun _ ↦ one_pos) one_pos,
        divY3D_ffslFluxY3D_const isConstPreservingSubgrid_ppmLimited 1 p q r (hV.lineY p r)
        (fun _ ↦ one_pos) one_pos, divX3D_def, divY3D_def, div1D_def, div1D_def]
      norm_num [u, S, V, dt, ρ]
  have hρV : IsUniformlyPositive3D (fun p q r ↦ ρ p q r * V p q r) := by
    simpa [ρ, V] using hV
  have hσzV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaZ ppmLimitedSubgrid u S dt V p q r * V p q r) := by
    rw [hσz]; exact hρV
  have hσxV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaX ppmLimitedSubgrid u u S S dt V p q r * V p q r) := by
    rw [hσx]; exact hρV
  have hσyV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaY ppmLimitedSubgrid u u S S dt V p q r * V p q r) := by
    rw [hσy]; exact hρV
  have hσxyV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaXY ppmLimitedSubgrid u u u S S S dt V p q r * V p q r) := by
    rw [hσxy]; exact hρV
  have hlin := fun p q r ↦ swift3DDensityStep_divergence_linear
    isConstPreservingSubgrid_ppmLimited 1 p q r hV hS hS hS one_pos hσzV hσxV hσyV hσxyV
  have hρZ : swift3DRhoZ ppmLimitedSubgrid ρ u S dt V = ρ := funext fun p ↦ funext fun q ↦
    funext fun r ↦ by rw [(hlin p q r).1, hσz, one_mul]
  have hρAz : swift3DRhoAZ ppmLimitedSubgrid ρ u S dt V = ρ := funext fun p ↦ funext fun q ↦
    funext fun r ↦ (hlin p q r).2.1
  have hρAx : swift3DRhoAX ppmLimitedSubgrid ρ u u S S dt V = ρ := funext fun p ↦ funext fun q ↦
    funext fun r ↦ by rw [swift3DRhoAX_def, (hlin p q r).2.2.1, hσx]; norm_num [ρ]
  have hρAy : swift3DRhoAY ppmLimitedSubgrid ρ u u S S dt V = ρ := funext fun p ↦ funext fun q ↦
    funext fun r ↦ by rw [swift3DRhoAY_def, (hlin p q r).2.2.2.1, hσy]; norm_num [ρ]
  have hρXY : swift3DRhoXY ppmLimitedSubgrid ρ u u u S S S dt V = ρ := funext fun p ↦
    funext fun q ↦ funext fun r ↦ by rw [(hlin p q r).2.2.2.2.1, hσxy, one_mul]
  have hρX : swift3DRhoX ppmLimitedSubgrid ρ u u u S S S dt V = ρ := funext fun p ↦
    funext fun q ↦ funext fun r ↦ by
      have hFx : swift3DFluxX ppmLimitedSubgrid ρ u u u S S S dt V = u := funext fun a ↦
        funext fun b ↦ funext fun c ↦ by
          rw [swift3DFluxX_def, hρAz, hρAy, ffslFluxX3D_def, ffslFluxX3D_def,
            ffslFlux1D_const isConstPreservingSubgrid_ppmLimited 1 _ _ _ _ a (hσzV.lineX b c)
              one_pos one_pos,
            ffslFlux1D_const isConstPreservingSubgrid_ppmLimited 1 _ _ _ _ a (hσyV.lineX b c)
              one_pos one_pos]; norm_num [u]
      rw [swift3DRhoX_def, hρZ, hFx, divX3D_def, div1D_def]; norm_num [u, S, V, dt, ρ]
  have hρY : swift3DRhoY ppmLimitedSubgrid ρ u u u S S S dt V = ρ := funext fun p ↦
    funext fun q ↦ funext fun r ↦ by
      have hFy : swift3DFluxY ppmLimitedSubgrid ρ u u u S S S dt V = u := funext fun a ↦
        funext fun b ↦ funext fun c ↦ by
          rw [swift3DFluxY_def, hρAz, hρAx, ffslFluxY3D_def, ffslFluxY3D_def,
            ffslFlux1D_const isConstPreservingSubgrid_ppmLimited 1 _ _ _ _ b (hσzV.lineY a c)
              one_pos one_pos,
            ffslFlux1D_const isConstPreservingSubgrid_ppmLimited 1 _ _ _ _ b (hσxV.lineY a c)
              one_pos one_pos]; norm_num [u]
      rw [swift3DRhoY_def, hρZ, hFy, divY3D_def, div1D_def]; norm_num [u, S, V, dt, ρ]
  have hρNext : ∀ p q r, swift3DDensityStep ppmLimitedSubgrid ρ u u u S S S dt V p q r = 1 :=
    fun p q r ↦ by
      rw [(hlin p q r).2.2.2.2.2.2, div3D_def, divX3D_def, divY3D_def, divZ3D_def]
      simp only [div1D_def, u, S, V]; norm_num
  have hm_bdd : ∀ p q r, 0 ≤ m p q r ∧ m p q r ≤ 1 := fun p q r ↦ by
    dsimp only [m]; split_ifs <;> norm_num
  refine ⟨by rw [NumericalAnalysis.courantNumber_apply]; norm_num [u, dt], by norm_num [m],
    by norm_num [m], fun i j k ↦ ?_⟩
  exact swift3DTracerMixStep_ppmLimited_mem_Icc (fun _ _ _ ↦ one_pos) hS hS hS one_pos
    hρV (by rw [hρZ]; exact hρV) (by rw [hρX]; exact hρV) (by rw [hρY]; exact hρV)
    (by rw [hρXY]; exact hρV) (by rw [hρNext]; exact one_pos) hm_bdd

end Tracer3D

end Papers.arxiv_2405_20006
