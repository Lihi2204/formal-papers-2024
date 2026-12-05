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

public import Papers.arxiv_2405_20006.OneDimFFSL

/-!
# Three-Dimensional SWIFT Scheme for Density Transport

This module formalizes the three-dimensional hexahedral mesh operators and Section 5.1.1 of
Bendall & Kent (`arXiv:2405.20006v1`), combining vertical Strang splitting with horizontal
two-dimensional SWIFT splitting for three-dimensional conservative density transport.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `divX3D`, `divY3D`, `divZ3D`, `div3D`, `ffslFluxX3D`, `ffslFluxY3D`, `ffslFluxZ3D`,
  `IsUniformlyPositive3D`, `IsHorizPeriodic3D`, `IsTriplyPeriodic3D`: 3D hexahedral discrete
  divergence and directional FFSL flux operators with global conservation under both
  horizontally-periodic rigid-lid and triply-periodic boundary conditions.
* `swift3DSigmaZ`, `swift3DSigmaX`, `swift3DSigmaY`, `swift3DSigmaXY`, `swift3DRhoZ`,
  `swift3DRhoAZ`, `swift3DRhoIX`, `swift3DRhoAX`, `swift3DRhoIY`, `swift3DRhoAY`, `swift3DRhoXY`,
  `swift3DRhoAXY`, `swift3DDensityStep`, `swift3DFluxZ1`, `swift3DFluxZ2`, `swift3DFluxX`,
  `swift3DFluxY`, `swift3DRhoX`, `swift3DRhoY`: 5-stage 3D SWIFT density transport, exact
  flux-divergence decomposition, global density conservation, and 3D divergence-linearity
  (`swift3DDensityStep_divergence_linear`).
* `printedEq64Density3D`, `erratum4_printedEq64_counterexample`, `printedEq65cFluxX3D`,
  `erratum4_printedEq65c_counterexample`, `printedEq66RhoX3D`,
  `erratum4_printedEq66_counterexample`: Erratum 4 counterexamples on positive densities and meshes.
* `swift3DFluxTracer*`, `swift3DFluxMix*`, `swift3DFluxTracerMassStep_eq_flux_div`: 5-stage
  flux-driven 3D tracer transport operators and exact flux-divergence decomposition.

## Source correspondence

* Section 5.1.1 (3D SWIFT for density, Eqs. 61–66): `swift3DSigma*`, `swift3DRho*`,
  `swift3DDensityStep`, `swift3DDensityStep_eq_flux_div`, `swift3DDensityStep_divergence_linear`.
* Section 5.1.2 (flux-driven 3D tracer operators, Eq. 67): `swift3DFluxTracer*`, `swift3DFluxMix*`.

## Formalization Notes

* Section 5.1.1 (Erratum 4, Eqs. 64, 65b–d, and 66):
  1. In Eq. 64 for `\rho^{n+1}`, the vertical flux divergences carry `\Delta t` rather than
     `\Delta t / 2` because `F_1^z` and `F_2^z` already use `u^z / 2`.
  2. In Eqs. 65b–d for `F_2^z`, `F^x`, and `F^y`, the cell-volume arguments retain the unity
     factors `\sigma^{xy} V` and `\sigma^z V` used in the 5-stage density updates (Eqs. 61b–c, e).
  3. In Eq. 66 for the intermediate densities `\rho^x` and `\rho^y`, the horizontal flux
     divergences subtract from `\rho^z` (after the first vertical half-step) rather than `\rho^n`.
-/

@[expose] public section

namespace Papers.arxiv_2405_20006

open Finset

/-! ## 1. 3D Hexahedral Mesh Operators and Global Divergence Conservation -/
section Mesh3D

/-- Discrete 3D `x`-direction divergence along `(·, j, k)`. -/
noncomputable def divX3D (Fx Sx V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  div1D (fun p ↦ Fx p j k) (fun p ↦ Sx p j k) (fun p ↦ V p j k) i

/-- Discrete 3D `y`-direction divergence along `(i, ·, k)`. -/
noncomputable def divY3D (Fy Sy V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  div1D (fun q ↦ Fy i q k) (fun q ↦ Sy i q k) (fun q ↦ V i q k) j

/-- Discrete 3D `z`-direction divergence along `(i, j, ·)`. -/
noncomputable def divZ3D (Fz Sz V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  div1D (fun r ↦ Fz i j r) (fun r ↦ Sz i j r) (fun r ↦ V i j r) k

/-- Total discrete 3D divergence `\nabla_x \cdot Fx + \nabla_y \cdot Fy + \nabla_z \cdot Fz`. -/
noncomputable def div3D (Fx Fy Fz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  divX3D Fx Sx V i j k + divY3D Fy Sy V i j k + divZ3D Fz Sz V i j k

@[simp, grind =] lemma divX3D_def (Fx Sx V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    divX3D Fx Sx V i j k = div1D (fun p ↦ Fx p j k) (fun p ↦ Sx p j k) (fun p ↦ V p j k) i := rfl

@[simp, grind =] lemma divY3D_def (Fy Sy V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    divY3D Fy Sy V i j k = div1D (fun q ↦ Fy i q k) (fun q ↦ Sy i q k) (fun q ↦ V i q k) j := rfl

@[simp, grind =] lemma divZ3D_def (Fz Sz V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    divZ3D Fz Sz V i j k = div1D (fun r ↦ Fz i j r) (fun r ↦ Sz i j r) (fun r ↦ V i j r) k := rfl

@[simp, grind =] lemma div3D_def (Fx Fy Fz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    div3D Fx Fy Fz Sx Sy Sz V i j k =
      divX3D Fx Sx V i j k + divY3D Fy Sy V i j k + divZ3D Fz Sz V i j k := rfl

lemma divX3D_add (F G Sx V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    divX3D (fun p q r ↦ F p q r + G p q r) Sx V i j k =
      divX3D F Sx V i j k + divX3D G Sx V i j k := div1D_add _ _ _ _ i

lemma divY3D_add (F G Sy V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    divY3D (fun p q r ↦ F p q r + G p q r) Sy V i j k =
      divY3D F Sy V i j k + divY3D G Sy V i j k := div1D_add _ _ _ _ j

lemma divZ3D_add (F G Sz V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    divZ3D (fun p q r ↦ F p q r + G p q r) Sz V i j k =
      divZ3D F Sz V i j k + divZ3D G Sz V i j k := div1D_add _ _ _ _ k

lemma divX3D_smul (c : ℝ) (F Sx V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    divX3D (fun p q r ↦ c * F p q r) Sx V i j k = c * divX3D F Sx V i j k := div1D_smul c _ _ _ i

lemma divY3D_smul (c : ℝ) (F Sy V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    divY3D (fun p q r ↦ c * F p q r) Sy V i j k = c * divY3D F Sy V i j k := div1D_smul c _ _ _ j

lemma divZ3D_smul (c : ℝ) (F Sz V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    divZ3D (fun p q r ↦ c * F p q r) Sz V i j k = c * divZ3D F Sz V i j k := div1D_smul c _ _ _ k

/-- Directional 1D FFSL flux along `x` at facet `(i, j, k)`. -/
noncomputable def ffslFluxX3D (subgrid : SubgridScheme) (q ux Sx : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  ffslFlux1D subgrid (fun p ↦ q p j k) (fun p ↦ ux p j k) (fun p ↦ Sx p j k) dt
    (fun p ↦ V p j k) i

/-- Directional 1D FFSL flux along `y` at facet `(i, j, k)`. -/
noncomputable def ffslFluxY3D (subgrid : SubgridScheme) (q uy Sy : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  ffslFlux1D subgrid (fun q' ↦ q i q' k) (fun q' ↦ uy i q' k) (fun q' ↦ Sy i q' k) dt
    (fun q' ↦ V i q' k) j

/-- Directional 1D FFSL flux along `z` at facet `(i, j, k)`. -/
noncomputable def ffslFluxZ3D (subgrid : SubgridScheme) (q uz Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  ffslFlux1D subgrid (fun r ↦ q i j r) (fun r ↦ uz i j r) (fun r ↦ Sz i j r) dt
    (fun r ↦ V i j r) k

@[simp, grind =] lemma ffslFluxX3D_def (subgrid : SubgridScheme) (q ux Sx : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    ffslFluxX3D subgrid q ux Sx dt V i j k =
      ffslFlux1D subgrid (fun p ↦ q p j k) (fun p ↦ ux p j k) (fun p ↦ Sx p j k) dt
        (fun p ↦ V p j k) i := rfl

@[simp, grind =] lemma ffslFluxY3D_def (subgrid : SubgridScheme) (q uy Sy : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    ffslFluxY3D subgrid q uy Sy dt V i j k =
      ffslFlux1D subgrid (fun q' ↦ q i q' k) (fun q' ↦ uy i q' k) (fun q' ↦ Sy i q' k) dt
        (fun q' ↦ V i q' k) j := rfl

@[simp, grind =] lemma ffslFluxZ3D_def (subgrid : SubgridScheme) (q uz Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    ffslFluxZ3D subgrid q uz Sz dt V i j k =
      ffslFlux1D subgrid (fun r ↦ q i j r) (fun r ↦ uz i j r) (fun r ↦ Sz i j r) dt
        (fun r ↦ V i j r) k := rfl

/-- Uniform positivity of a 3D cell volume or mass field across `ℤ × ℤ × ℤ`. -/
def IsUniformlyPositive3D (V : ℤ → ℤ → ℤ → ℝ) : Prop :=
  ∃ vMin > 0, ∀ i j k : ℤ, vMin ≤ V i j k

@[simp, grind =] lemma isUniformlyPositive3D_def (V : ℤ → ℤ → ℤ → ℝ) :
    IsUniformlyPositive3D V ↔ ∃ vMin > 0, ∀ i j k : ℤ, vMin ≤ V i j k := Iff.rfl

lemma IsUniformlyPositive3D.pos {V : ℤ → ℤ → ℤ → ℝ} (hV : IsUniformlyPositive3D V)
    (i j k : ℤ) : 0 < V i j k := by
  rcases hV with ⟨vMin, hv, hle⟩; exact lt_of_lt_of_le hv (hle i j k)

lemma IsUniformlyPositive3D.ne_zero {V : ℤ → ℤ → ℤ → ℝ} (hV : IsUniformlyPositive3D V)
    (i j k : ℤ) : V i j k ≠ 0 := (hV.pos i j k).ne'

lemma IsUniformlyPositive3D.lineX {V : ℤ → ℤ → ℤ → ℝ} (hV : IsUniformlyPositive3D V)
    (j k : ℤ) : IsUniformlyPositive (fun i ↦ V i j k) := by
  rcases hV with ⟨vMin, hv, hle⟩; exact ⟨vMin, hv, fun i ↦ hle i j k⟩

lemma IsUniformlyPositive3D.lineY {V : ℤ → ℤ → ℤ → ℝ} (hV : IsUniformlyPositive3D V)
    (i k : ℤ) : IsUniformlyPositive (fun j ↦ V i j k) := by
  rcases hV with ⟨vMin, hv, hle⟩; exact ⟨vMin, hv, fun j ↦ hle i j k⟩

lemma IsUniformlyPositive3D.lineZ {V : ℤ → ℤ → ℤ → ℝ} (hV : IsUniformlyPositive3D V)
    (i j : ℤ) : IsUniformlyPositive (fun k ↦ V i j k) := by
  rcases hV with ⟨vMin, hv, hle⟩; exact ⟨vMin, hv, fun k ↦ hle i j k⟩

lemma isUniformlyPositive3D_const {c : ℝ} (hc : 0 < c) :
    IsUniformlyPositive3D (fun _ _ _ ↦ c) := ⟨c, hc, fun _ _ _ ↦ le_rfl⟩

lemma IsUniformlyPositive3D.mul {V W : ℤ → ℤ → ℤ → ℝ}
    (hV : IsUniformlyPositive3D V) (hW : IsUniformlyPositive3D W) :
    IsUniformlyPositive3D (fun i j k ↦ V i j k * W i j k) := by
  rcases hV with ⟨vMin, hv, hVle⟩; rcases hW with ⟨wMin, hw, hWle⟩
  exact ⟨vMin * wMin, mul_pos hv hw, fun i j k ↦
    mul_le_mul (hVle i j k) (hWle i j k) hw.le (lt_of_lt_of_le hv (hVle i j k)).le⟩

/-- Double horizontal periodicity with periods `(Nx, Ny)` in `(x, y)` on a 3D mesh field. -/
def IsHorizPeriodic3D (Nx Ny : ℕ) (f : ℤ → ℤ → ℤ → ℝ) : Prop :=
  (∀ i j k : ℤ, f (i + (Nx : ℤ)) j k = f i j k) ∧
    (∀ i j k : ℤ, f i (j + (Ny : ℤ)) k = f i j k)

@[simp, grind =] lemma isHorizPeriodic3D_def (Nx Ny : ℕ) (f : ℤ → ℤ → ℤ → ℝ) :
    IsHorizPeriodic3D Nx Ny f ↔
      (∀ i j k : ℤ, f (i + (Nx : ℤ)) j k = f i j k) ∧
        (∀ i j k : ℤ, f i (j + (Ny : ℤ)) k = f i j k) := Iff.rfl

lemma IsHorizPeriodic3D.lineX {Nx Ny : ℕ} {f : ℤ → ℤ → ℤ → ℝ}
    (hf : IsHorizPeriodic3D Nx Ny f) (j k : ℤ) : Function.Periodic (fun i ↦ f i j k) (Nx : ℤ) :=
  fun i ↦ hf.1 i j k

lemma IsHorizPeriodic3D.lineY {Nx Ny : ℕ} {f : ℤ → ℤ → ℤ → ℝ}
    (hf : IsHorizPeriodic3D Nx Ny f) (i k : ℤ) : Function.Periodic (fun j ↦ f i j k) (Ny : ℤ) :=
  fun j ↦ hf.2 i j k

lemma isHorizPeriodic3D_const (Nx Ny : ℕ) (c : ℝ) :
    IsHorizPeriodic3D Nx Ny (fun _ _ _ ↦ c) := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

lemma IsHorizPeriodic3D.add {Nx Ny : ℕ} {f g : ℤ → ℤ → ℤ → ℝ}
    (hf : IsHorizPeriodic3D Nx Ny f) (hg : IsHorizPeriodic3D Nx Ny g) :
    IsHorizPeriodic3D Nx Ny (fun i j k ↦ f i j k + g i j k) :=
  ⟨fun i j k ↦ by dsimp only; rw [hf.1, hg.1], fun i j k ↦ by dsimp only; rw [hf.2, hg.2]⟩

lemma IsHorizPeriodic3D.sub {Nx Ny : ℕ} {f g : ℤ → ℤ → ℤ → ℝ}
    (hf : IsHorizPeriodic3D Nx Ny f) (hg : IsHorizPeriodic3D Nx Ny g) :
    IsHorizPeriodic3D Nx Ny (fun i j k ↦ f i j k - g i j k) :=
  ⟨fun i j k ↦ by dsimp only; rw [hf.1, hg.1], fun i j k ↦ by dsimp only; rw [hf.2, hg.2]⟩

lemma IsHorizPeriodic3D.mul {Nx Ny : ℕ} {f g : ℤ → ℤ → ℤ → ℝ}
    (hf : IsHorizPeriodic3D Nx Ny f) (hg : IsHorizPeriodic3D Nx Ny g) :
    IsHorizPeriodic3D Nx Ny (fun i j k ↦ f i j k * g i j k) :=
  ⟨fun i j k ↦ by dsimp only; rw [hf.1, hg.1], fun i j k ↦ by dsimp only; rw [hf.2, hg.2]⟩

lemma IsHorizPeriodic3D.div {Nx Ny : ℕ} {f g : ℤ → ℤ → ℤ → ℝ}
    (hf : IsHorizPeriodic3D Nx Ny f) (hg : IsHorizPeriodic3D Nx Ny g) :
    IsHorizPeriodic3D Nx Ny (fun i j k ↦ f i j k / g i j k) :=
  ⟨fun i j k ↦ by dsimp only; rw [hf.1, hg.1], fun i j k ↦ by dsimp only; rw [hf.2, hg.2]⟩

lemma IsHorizPeriodic3D.smul {Nx Ny : ℕ} (c : ℝ) {f : ℤ → ℤ → ℤ → ℝ}
    (hf : IsHorizPeriodic3D Nx Ny f) :
    IsHorizPeriodic3D Nx Ny (fun i j k ↦ c * f i j k) :=
  ⟨fun i j k ↦ by dsimp only; rw [hf.1], fun i j k ↦ by dsimp only; rw [hf.2]⟩

/-- Triple periodicity with periods `(Nx, Ny, Nz)` on a 3D mesh field. -/
def IsTriplyPeriodic3D (Nx Ny Nz : ℕ) (f : ℤ → ℤ → ℤ → ℝ) : Prop :=
  IsHorizPeriodic3D Nx Ny f ∧ ∀ i j k : ℤ, f i j (k + (Nz : ℤ)) = f i j k

@[simp, grind =] lemma isTriplyPeriodic3D_def (Nx Ny Nz : ℕ) (f : ℤ → ℤ → ℤ → ℝ) :
    IsTriplyPeriodic3D Nx Ny Nz f ↔
      IsHorizPeriodic3D Nx Ny f ∧ ∀ i j k : ℤ, f i j (k + (Nz : ℤ)) = f i j k := Iff.rfl

lemma IsTriplyPeriodic3D.lineZ {Nx Ny Nz : ℕ} {f : ℤ → ℤ → ℤ → ℝ}
    (hf : IsTriplyPeriodic3D Nx Ny Nz f) (i j : ℤ) :
    Function.Periodic (fun k ↦ f i j k) (Nz : ℤ) :=
  fun k ↦ hf.2 i j k

lemma sum_divX3D_horizPeriodic_eq_zero {Fx Sx V : ℤ → ℤ → ℤ → ℝ} {Nx : ℕ}
    (sY sZ : Finset ℤ) (hNx : 0 < Nx)
    (hFx : ∀ j ∈ sY, ∀ k ∈ sZ, Function.Periodic (fun i ↦ Fx i j k) (Nx : ℤ))
    (hSx : ∀ j ∈ sY, ∀ k ∈ sZ, Function.Periodic (fun i ↦ Sx i j k) (Nx : ℤ))
    (hV : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ sY, ∀ k ∈ sZ, V i j k ≠ 0) :
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ sY, ∑ k ∈ sZ, V i j k * divX3D Fx Sx V i j k = 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  exact sum_Ico_mul_div1D_eq_zero hNx (hFx j hj k hk) (hSx j hj k hk) fun i hi ↦ hV i hi j hj k hk

lemma sum_divY3D_horizPeriodic_eq_zero {Fy Sy V : ℤ → ℤ → ℤ → ℝ} {Ny : ℕ}
    (sX sZ : Finset ℤ) (hNy : 0 < Ny)
    (hFy : ∀ i ∈ sX, ∀ k ∈ sZ, Function.Periodic (fun j ↦ Fy i j k) (Ny : ℤ))
    (hSy : ∀ i ∈ sX, ∀ k ∈ sZ, Function.Periodic (fun j ↦ Sy i j k) (Ny : ℤ))
    (hV : ∀ i ∈ sX, ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∀ k ∈ sZ, V i j k ≠ 0) :
    ∑ i ∈ sX, ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ sZ, V i j k * divY3D Fy Sy V i j k = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  exact sum_Ico_mul_div1D_eq_zero hNy (hFy i hi k hk) (hSy i hi k hk) fun j hj ↦ hV i hi j hj k hk

lemma sum_divZ3D_boundary_eq_zero {Fz Sz V : ℤ → ℤ → ℤ → ℝ} {a b : ℤ}
    (sX sY : Finset ℤ) (hab : a ≤ b)
    (hV : ∀ i ∈ sX, ∀ j ∈ sY, ∀ k ∈ Icc a b, V i j k ≠ 0)
    (hFa : ∀ i ∈ sX, ∀ j ∈ sY, Fz i j (a - 1) = 0)
    (hFb : ∀ i ∈ sX, ∀ j ∈ sY, Fz i j b = 0) :
    ∑ i ∈ sX, ∑ j ∈ sY, ∑ k ∈ Icc a b, V i j k * divZ3D Fz Sz V i j k = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  exact sum_Icc_mul_div1D_eq_zero_of_boundary hab (fun k hk ↦ hV i hi j hj k hk)
    (hFa i hi j hj) (hFb i hi j hj)

lemma sum_divZ3D_periodic_eq_zero {Fz Sz V : ℤ → ℤ → ℤ → ℝ} {Nz : ℕ}
    (sX sY : Finset ℤ) (hNz : 0 < Nz)
    (hFz : ∀ i ∈ sX, ∀ j ∈ sY, Function.Periodic (fun k ↦ Fz i j k) (Nz : ℤ))
    (hSz : ∀ i ∈ sX, ∀ j ∈ sY, Function.Periodic (fun k ↦ Sz i j k) (Nz : ℤ))
    (hV : ∀ i ∈ sX, ∀ j ∈ sY, ∀ k ∈ Ico (0 : ℤ) (Nz : ℤ), V i j k ≠ 0) :
    ∑ i ∈ sX, ∑ j ∈ sY, ∑ k ∈ Ico (0 : ℤ) (Nz : ℤ), V i j k * divZ3D Fz Sz V i j k = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  exact sum_Ico_mul_div1D_eq_zero hNz (hFz i hi j hj) (hSz i hi j hj) fun k hk ↦ hV i hi j hj k hk

/-- Global 3D divergence conservation on `[0, Nx) × [0, Ny) × [a, b]` for horizontally
`(Nx, Ny)`-periodic fluxes with zero vertical flux at `k = a - 1` and `k = b`. -/
theorem sum_div3D_horizPeriodic_eq_zero {Fx Fy Fz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ}
    {Nx Ny : ℕ} {a b : ℤ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hab : a ≤ b)
    (hFx : IsHorizPeriodic3D Nx Ny Fx) (hSx : IsHorizPeriodic3D Nx Ny Sx)
    (hFy : IsHorizPeriodic3D Nx Ny Fy) (hSy : IsHorizPeriodic3D Nx Ny Sy)
    (hFza : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ), Fz i j (a - 1) = 0)
    (hFzb : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ), Fz i j b = 0)
    (hV : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∀ k ∈ Icc a b, V i j k ≠ 0) :
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Icc a b,
      V i j k * div3D Fx Fy Fz Sx Sy Sz V i j k = 0 := by
  simp only [div3D_def, mul_add, Finset.sum_add_distrib]
  rw [sum_divX3D_horizPeriodic_eq_zero _ _ hNx (fun j _ k _ ↦ hFx.lineX j k)
      (fun j _ k _ ↦ hSx.lineX j k) hV,
    sum_divY3D_horizPeriodic_eq_zero _ _ hNy (fun i _ k _ ↦ hFy.lineY i k)
      (fun i _ k _ ↦ hSy.lineY i k) hV,
    sum_divZ3D_boundary_eq_zero _ _ hab hV hFza hFzb]; ring

/-- Global 3D divergence conservation on `[0, Nx) × [0, Ny) × [0, Nz)` for triply-periodic
fluxes and facet areas. -/
theorem sum_div3D_triplyPeriodic_eq_zero {Fx Fy Fz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ}
    {Nx Ny Nz : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny) (hNz : 0 < Nz)
    (hFx : IsHorizPeriodic3D Nx Ny Fx) (hSx : IsHorizPeriodic3D Nx Ny Sx)
    (hFy : IsHorizPeriodic3D Nx Ny Fy) (hSy : IsHorizPeriodic3D Nx Ny Sy)
    (hFz : IsTriplyPeriodic3D Nx Ny Nz Fz) (hSz : IsTriplyPeriodic3D Nx Ny Nz Sz)
    (hV : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      ∀ k ∈ Ico (0 : ℤ) (Nz : ℤ), V i j k ≠ 0) :
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Ico (0 : ℤ) (Nz : ℤ),
      V i j k * div3D Fx Fy Fz Sx Sy Sz V i j k = 0 := by
  simp only [div3D_def, mul_add, Finset.sum_add_distrib]
  rw [sum_divX3D_horizPeriodic_eq_zero _ _ hNx (fun j _ k _ ↦ hFx.lineX j k)
      (fun j _ k _ ↦ hSx.lineX j k) hV,
    sum_divY3D_horizPeriodic_eq_zero _ _ hNy (fun i _ k _ ↦ hFy.lineY i k)
      (fun i _ k _ ↦ hSy.lineY i k) hV,
    sum_divZ3D_periodic_eq_zero _ _ hNz (fun i _ j _ ↦ hFz.lineZ i j)
      (fun i _ j _ ↦ hSz.lineZ i j) hV]; ring

lemma isHorizPeriodic3D_divZ3D {Nx Ny : ℕ} {Fz Sz V : ℤ → ℤ → ℤ → ℝ}
    (hFz : IsHorizPeriodic3D Nx Ny Fz) (hSz : IsHorizPeriodic3D Nx Ny Sz)
    (hV : IsHorizPeriodic3D Nx Ny V) : IsHorizPeriodic3D Nx Ny (divZ3D Fz Sz V) :=
  ⟨fun i j k ↦ by simp only [divZ3D_def, div1D_def, hFz.1, hSz.1, hV.1],
   fun i j k ↦ by simp only [divZ3D_def, div1D_def, hFz.2, hSz.2, hV.2]⟩

lemma isHorizPeriodic3D_divX3D {Nx Ny : ℕ} {Fx Sx V : ℤ → ℤ → ℤ → ℝ}
    (hFx : IsHorizPeriodic3D Nx Ny Fx) (hSx : IsHorizPeriodic3D Nx Ny Sx)
    (hV : IsHorizPeriodic3D Nx Ny V) : IsHorizPeriodic3D Nx Ny (divX3D Fx Sx V) :=
  ⟨fun i j k ↦ periodic_div1D (hFx.lineX j k) (hSx.lineX j k) (hV.lineX j k) i,
   fun i j k ↦ by simp only [divX3D_def, div1D_def, hFx.2, hSx.2, hV.2]⟩

lemma isHorizPeriodic3D_divY3D {Nx Ny : ℕ} {Fy Sy V : ℤ → ℤ → ℤ → ℝ}
    (hFy : IsHorizPeriodic3D Nx Ny Fy) (hSy : IsHorizPeriodic3D Nx Ny Sy)
    (hV : IsHorizPeriodic3D Nx Ny V) : IsHorizPeriodic3D Nx Ny (divY3D Fy Sy V) :=
  ⟨fun i j k ↦ by simp only [divY3D_def, div1D_def, hFy.1, hSy.1, hV.1],
   fun i j k ↦ periodic_div1D (hFy.lineY i k) (hSy.lineY i k) (hV.lineY i k) j⟩

lemma isHorizPeriodic3D_ffslFluxX3D {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid) {Nx Ny : ℕ} {q ux Sx V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ}
    (hq : IsHorizPeriodic3D Nx Ny q) (hux : IsHorizPeriodic3D Nx Ny ux)
    (hSx : IsHorizPeriodic3D Nx Ny Sx) (hV : IsHorizPeriodic3D Nx Ny V) :
    IsHorizPeriodic3D Nx Ny (ffslFluxX3D subgrid q ux Sx dt V) :=
  ⟨fun i j k ↦ ffslFlux1D_periodic hsh (hq.lineX j k) (hux.lineX j k)
      (hSx.lineX j k) (hV.lineX j k) i,
   fun i j k ↦ by simp only [ffslFluxX3D_def, hq.2, hux.2, hSx.2, hV.2]⟩

lemma isHorizPeriodic3D_ffslFluxY3D {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid) {Nx Ny : ℕ} {q uy Sy V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ}
    (hq : IsHorizPeriodic3D Nx Ny q) (huy : IsHorizPeriodic3D Nx Ny uy)
    (hSy : IsHorizPeriodic3D Nx Ny Sy) (hV : IsHorizPeriodic3D Nx Ny V) :
    IsHorizPeriodic3D Nx Ny (ffslFluxY3D subgrid q uy Sy dt V) :=
  ⟨fun i j k ↦ by simp only [ffslFluxY3D_def, hq.1, huy.1, hSy.1, hV.1],
   fun i j k ↦ ffslFlux1D_periodic hsh (hq.lineY i k) (huy.lineY i k)
      (hSy.lineY i k) (hV.lineY i k) j⟩

lemma isHorizPeriodic3D_ffslFluxZ3D (subgrid : SubgridScheme)
    {Nx Ny : ℕ} {q uz Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ}
    (hq : IsHorizPeriodic3D Nx Ny q) (huz : IsHorizPeriodic3D Nx Ny uz)
    (hSz : IsHorizPeriodic3D Nx Ny Sz) (hV : IsHorizPeriodic3D Nx Ny V) :
    IsHorizPeriodic3D Nx Ny (ffslFluxZ3D subgrid q uz Sz dt V) :=
  ⟨fun i j k ↦ by simp only [ffslFluxZ3D_def, hq.1, huz.1, hSz.1, hV.1],
   fun i j k ↦ by simp only [ffslFluxZ3D_def, hq.2, huz.2, hSz.2, hV.2]⟩

/-- Zero normal wind at facet `i` produces zero 1D FFSL flux for every subgrid scheme on a
uniformly positive mesh. -/
lemma ffslFlux1D_eq_zero_of_wind_eq_zero (subgrid : SubgridScheme) (q u S : ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) (hV : IsUniformlyPositive V) (hu : u i = 0) :
    ffslFlux1D subgrid q u S dt V i = 0 := by
  have hswept : sweptCellsPos (|u i| * S i * dt) V i = 0 := by
    rw [hu, abs_zero, zero_mul, zero_mul, sweptCellsPos_eq_iff le_rfl hV i 0]
    exact ⟨by simp, by simpa using hV.pos i⟩
  have hcInt : intCourant u S dt V i = 0 := by
    rw [intCourant_def, ite_eq_left (by rw [hu]), hswept]; rfl
  have hfw : fracWind u S dt V i = 0 := by
    rw [fracWind_def, ite_eq_left (by rw [hu]), hcInt]; simp [hu]
  have hcFrac : fracCourant u S dt V i = 0 := by
    rw [fracCourant_def, ite_eq_left (by rw [hu]), hfw]; simp
  rw [ffslFlux1D_def, ffslIntFlux_def, ffslFracFlux_def]; dsimp only
  rw [ite_eq_left (by rw [hu]), ite_eq_left (by rw [hu]), hcInt, hcFrac]; simp

lemma divX3D_ffslFluxX3D_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) {ux Sx V W : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} (i j k : ℤ)
    (hW : IsUniformlyPositive (fun s ↦ W s j k)) (hSx : ∀ s : ℤ, 0 < Sx s j k) (hdt : 0 < dt) :
    divX3D (ffslFluxX3D subgrid (fun _ _ _ ↦ K) ux Sx dt W) Sx V i j k =
      K * divX3D ux Sx V i j k := by
  have h1 := ffslFlux1D_const hconst K (fun s ↦ ux s j k) (fun s ↦ Sx s j k) dt
    (fun s ↦ W s j k) i hW (hSx i) hdt
  have h2 := ffslFlux1D_const hconst K (fun s ↦ ux s j k) (fun s ↦ Sx s j k) dt
    (fun s ↦ W s j k) (i - 1) hW (hSx (i - 1)) hdt
  rw [divX3D_def, div1D_def, ffslFluxX3D_def, ffslFluxX3D_def, h1, h2, divX3D_def, div1D_def]; ring

lemma divY3D_ffslFluxY3D_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) {uy Sy V W : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} (i j k : ℤ)
    (hW : IsUniformlyPositive (fun s ↦ W i s k)) (hSy : ∀ s : ℤ, 0 < Sy i s k) (hdt : 0 < dt) :
    divY3D (ffslFluxY3D subgrid (fun _ _ _ ↦ K) uy Sy dt W) Sy V i j k =
      K * divY3D uy Sy V i j k := by
  have h1 := ffslFlux1D_const hconst K (fun s ↦ uy i s k) (fun s ↦ Sy i s k) dt
    (fun s ↦ W i s k) j hW (hSy j) hdt
  have h2 := ffslFlux1D_const hconst K (fun s ↦ uy i s k) (fun s ↦ Sy i s k) dt
    (fun s ↦ W i s k) (j - 1) hW (hSy (j - 1)) hdt
  rw [divY3D_def, div1D_def, ffslFluxY3D_def, ffslFluxY3D_def, h1, h2, divY3D_def, div1D_def]; ring

lemma divZ3D_ffslFluxZ3D_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) {uz Sz V W : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} (i j k : ℤ)
    (hW : IsUniformlyPositive (fun s ↦ W i j s)) (hSz : ∀ s : ℤ, 0 < Sz i j s) (hdt : 0 < dt) :
    divZ3D (ffslFluxZ3D subgrid (fun _ _ _ ↦ K) uz Sz dt W) Sz V i j k =
      K * divZ3D uz Sz V i j k := by
  have h1 := ffslFlux1D_const hconst K (fun s ↦ uz i j s) (fun s ↦ Sz i j s) dt
    (fun s ↦ W i j s) k hW (hSz k) hdt
  have h2 := ffslFlux1D_const hconst K (fun s ↦ uz i j s) (fun s ↦ Sz i j s) dt
    (fun s ↦ W i j s) (k - 1) hW (hSz (k - 1)) hdt
  rw [divZ3D_def, div1D_def, ffslFluxZ3D_def, ffslFluxZ3D_def, h1, h2, divZ3D_def, div1D_def]; ring

end Mesh3D

/-! ## 2. Three-Dimensional SWIFT for Density and Erratum 4 (Section 5.1.1) -/
section Density3D

/-- Transported unity field `\sigma^z` after the first vertical half-step. -/
noncomputable def swift3DSigmaZ (subgrid : SubgridScheme) (uz Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  1 - dt * divZ3D (ffslFluxZ3D subgrid (fun _ _ _ ↦ 1) (fun p q r ↦ uz p q r / 2) Sz dt V)
    Sz V i j k

/-- Transported unity field `\sigma^x` after the `x` increment from `\sigma^z`. -/
noncomputable def swift3DSigmaX (subgrid : SubgridScheme) (ux uz Sx Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DSigmaZ subgrid uz Sz dt V i j k -
    dt * divX3D (ffslFluxX3D subgrid (fun _ _ _ ↦ 1) ux Sx dt V) Sx V i j k

/-- Transported unity field `\sigma^y` after the `y` increment from `\sigma^z`. -/
noncomputable def swift3DSigmaY (subgrid : SubgridScheme) (uy uz Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DSigmaZ subgrid uz Sz dt V i j k -
    dt * divY3D (ffslFluxY3D subgrid (fun _ _ _ ↦ 1) uy Sy dt V) Sy V i j k

/-- Transported unity field `\sigma^{xy}` after both horizontal increments from `\sigma^z`. -/
noncomputable def swift3DSigmaXY (subgrid : SubgridScheme)
    (ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DSigmaZ subgrid uz Sz dt V i j k -
    dt * divX3D (ffslFluxX3D subgrid (fun _ _ _ ↦ 1) ux Sx dt V) Sx V i j k -
    dt * divY3D (ffslFluxY3D subgrid (fun _ _ _ ↦ 1) uy Sy dt V) Sy V i j k

@[simp, grind =] lemma swift3DSigmaZ_def (subgrid : SubgridScheme) (uz Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DSigmaZ subgrid uz Sz dt V i j k =
      1 - dt * divZ3D (ffslFluxZ3D subgrid (fun _ _ _ ↦ 1) (fun p q r ↦ uz p q r / 2) Sz dt V)
        Sz V i j k := rfl

@[simp, grind =] lemma swift3DSigmaX_def (subgrid : SubgridScheme) (ux uz Sx Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DSigmaX subgrid ux uz Sx Sz dt V i j k =
      swift3DSigmaZ subgrid uz Sz dt V i j k -
        dt * divX3D (ffslFluxX3D subgrid (fun _ _ _ ↦ 1) ux Sx dt V) Sx V i j k := rfl

@[simp, grind =] lemma swift3DSigmaY_def (subgrid : SubgridScheme) (uy uz Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DSigmaY subgrid uy uz Sy Sz dt V i j k =
      swift3DSigmaZ subgrid uz Sz dt V i j k -
        dt * divY3D (ffslFluxY3D subgrid (fun _ _ _ ↦ 1) uy Sy dt V) Sy V i j k := rfl

@[simp, grind =] lemma swift3DSigmaXY_def (subgrid : SubgridScheme)
    (ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V i j k =
      swift3DSigmaZ subgrid uz Sz dt V i j k -
        dt * divX3D (ffslFluxX3D subgrid (fun _ _ _ ↦ 1) ux Sx dt V) Sx V i j k -
        dt * divY3D (ffslFluxY3D subgrid (fun _ _ _ ↦ 1) uy Sy dt V) Sy V i j k := rfl

/-- First vertical half-step density `\rho^z` in 3D SWIFT. -/
noncomputable def swift3DRhoZ (subgrid : SubgridScheme) (ρ uz Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  ρ i j k - dt * divZ3D (ffslFluxZ3D subgrid ρ (fun p q r ↦ uz p q r / 2) Sz dt V) Sz V i j k

/-- Advective-form density `\rho_A^z = \rho^z / \sigma^z`. -/
noncomputable def swift3DRhoAZ (subgrid : SubgridScheme) (ρ uz Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DRhoZ subgrid ρ uz Sz dt V i j k / swift3DSigmaZ subgrid uz Sz dt V i j k

/-- Inner `x`-transported density `\rho_I^x` in 3D SWIFT. -/
noncomputable def swift3DRhoIX (subgrid : SubgridScheme) (ρ ux uz Sx Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DRhoZ subgrid ρ uz Sz dt V i j k -
    dt * divX3D (ffslFluxX3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) ux Sx dt
      (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r)) Sx V i j k

/-- Advective-form density `\rho_A^x = \rho_I^x / \sigma^x`. -/
noncomputable def swift3DRhoAX (subgrid : SubgridScheme) (ρ ux uz Sx Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DRhoIX subgrid ρ ux uz Sx Sz dt V i j k / swift3DSigmaX subgrid ux uz Sx Sz dt V i j k

/-- Inner `y`-transported density `\rho_I^y` in 3D SWIFT. -/
noncomputable def swift3DRhoIY (subgrid : SubgridScheme) (ρ uy uz Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DRhoZ subgrid ρ uz Sz dt V i j k -
    dt * divY3D (ffslFluxY3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) uy Sy dt
      (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r)) Sy V i j k

/-- Advective-form density `\rho_A^y = \rho_I^y / \sigma^y`. -/
noncomputable def swift3DRhoAY (subgrid : SubgridScheme) (ρ uy uz Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DRhoIY subgrid ρ uy uz Sy Sz dt V i j k / swift3DSigmaY subgrid uy uz Sy Sz dt V i j k

/-- Horizontally updated density `\rho^{xy}` after the symmetric 2D SWIFT step. -/
noncomputable def swift3DRhoXY (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  (1 / 2) *
    (swift3DRhoIX subgrid ρ ux uz Sx Sz dt V i j k -
      dt * divY3D (ffslFluxY3D subgrid (swift3DRhoAX subgrid ρ ux uz Sx Sz dt V) uy Sy dt
        (fun p q r ↦ swift3DSigmaX subgrid ux uz Sx Sz dt V p q r * V p q r)) Sy V i j k +
      swift3DRhoIY subgrid ρ uy uz Sy Sz dt V i j k -
      dt * divX3D (ffslFluxX3D subgrid (swift3DRhoAY subgrid ρ uy uz Sy Sz dt V) ux Sx dt
        (fun p q r ↦ swift3DSigmaY subgrid uy uz Sy Sz dt V p q r * V p q r)) Sx V i j k)

/-- Advective-form density `\rho_A^{xy} = \rho^{xy} / \sigma^{xy}`. -/
noncomputable def swift3DRhoAXY (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V i j k /
    swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V i j k

/-- Full 5-stage 3D SWIFT density update `\rho^{n+1}`. -/
noncomputable def swift3DDensityStep (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V i j k -
    dt * divZ3D (ffslFluxZ3D subgrid (swift3DRhoAXY subgrid ρ ux uy uz Sx Sy Sz dt V)
      (fun p q r ↦ uz p q r / 2) Sz dt
      (fun p q r ↦ swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V p q r * V p q r)) Sz V i j k

@[simp, grind =] lemma swift3DRhoZ_def (subgrid : SubgridScheme) (ρ uz Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoZ subgrid ρ uz Sz dt V i j k =
      ρ i j k - dt * divZ3D (ffslFluxZ3D subgrid ρ (fun p q r ↦ uz p q r / 2) Sz dt V)
        Sz V i j k := rfl

@[simp, grind =] lemma swift3DRhoAZ_def (subgrid : SubgridScheme) (ρ uz Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoAZ subgrid ρ uz Sz dt V i j k =
      swift3DRhoZ subgrid ρ uz Sz dt V i j k / swift3DSigmaZ subgrid uz Sz dt V i j k := rfl

@[simp, grind =] lemma swift3DRhoIX_def (subgrid : SubgridScheme) (ρ ux uz Sx Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoIX subgrid ρ ux uz Sx Sz dt V i j k =
      swift3DRhoZ subgrid ρ uz Sz dt V i j k -
        dt * divX3D (ffslFluxX3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) ux Sx dt
          (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r)) Sx V i j k := rfl

@[simp, grind =] lemma swift3DRhoAX_def (subgrid : SubgridScheme) (ρ ux uz Sx Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoAX subgrid ρ ux uz Sx Sz dt V i j k =
      swift3DRhoIX subgrid ρ ux uz Sx Sz dt V i j k /
        swift3DSigmaX subgrid ux uz Sx Sz dt V i j k := rfl

@[simp, grind =] lemma swift3DRhoIY_def (subgrid : SubgridScheme) (ρ uy uz Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoIY subgrid ρ uy uz Sy Sz dt V i j k =
      swift3DRhoZ subgrid ρ uz Sz dt V i j k -
        dt * divY3D (ffslFluxY3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) uy Sy dt
          (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r)) Sy V i j k := rfl

@[simp, grind =] lemma swift3DRhoAY_def (subgrid : SubgridScheme) (ρ uy uz Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoAY subgrid ρ uy uz Sy Sz dt V i j k =
      swift3DRhoIY subgrid ρ uy uz Sy Sz dt V i j k /
        swift3DSigmaY subgrid uy uz Sy Sz dt V i j k := rfl

@[simp, grind =] lemma swift3DRhoXY_def (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
      (1 / 2) *
        (swift3DRhoIX subgrid ρ ux uz Sx Sz dt V i j k -
          dt * divY3D (ffslFluxY3D subgrid (swift3DRhoAX subgrid ρ ux uz Sx Sz dt V) uy Sy dt
            (fun p q r ↦ swift3DSigmaX subgrid ux uz Sx Sz dt V p q r * V p q r)) Sy V i j k +
          swift3DRhoIY subgrid ρ uy uz Sy Sz dt V i j k -
          dt * divX3D (ffslFluxX3D subgrid (swift3DRhoAY subgrid ρ uy uz Sy Sz dt V) ux Sx dt
            (fun p q r ↦ swift3DSigmaY subgrid uy uz Sy Sz dt V p q r * V p q r))
            Sx V i j k) := rfl

@[simp, grind =] lemma swift3DRhoAXY_def (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoAXY subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
      swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V i j k /
        swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V i j k := rfl

@[grind =] lemma swift3DDensityStep_def (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
      swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V i j k -
        dt * divZ3D (ffslFluxZ3D subgrid (swift3DRhoAXY subgrid ρ ux uy uz Sx Sy Sz dt V)
          (fun p q r ↦ uz p q r / 2) Sz dt
          (fun p q r ↦ swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V p q r * V p q r))
          Sz V i j k := rfl

/-- First vertical half-step dry mass flux `F_1^z`. -/
noncomputable def swift3DFluxZ1 (subgrid : SubgridScheme) (ρ uz Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  ffslFluxZ3D subgrid ρ (fun p q r ↦ uz p q r / 2) Sz dt V i j k

/-- Repaired second vertical half-step dry mass flux `F_2^z`, retaining `\sigma^{xy} V`. -/
noncomputable def swift3DFluxZ2 (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  ffslFluxZ3D subgrid (swift3DRhoAXY subgrid ρ ux uy uz Sx Sy Sz dt V)
    (fun p q r ↦ uz p q r / 2) Sz dt
    (fun p q r ↦ swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V p q r * V p q r) i j k

/-- Repaired horizontal `x` dry mass flux `F^x`, retaining `\sigma^z V` in the first branch. -/
noncomputable def swift3DFluxX (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  (1 / 2) *
    (ffslFluxX3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) ux Sx dt
      (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r) i j k +
      ffslFluxX3D subgrid (swift3DRhoAY subgrid ρ uy uz Sy Sz dt V) ux Sx dt
        (fun p q r ↦ swift3DSigmaY subgrid uy uz Sy Sz dt V p q r * V p q r) i j k)

/-- Repaired horizontal `y` dry mass flux `F^y`, retaining `\sigma^z V` in the first branch. -/
noncomputable def swift3DFluxY (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  (1 / 2) *
    (ffslFluxY3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) uy Sy dt
      (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r) i j k +
      ffslFluxY3D subgrid (swift3DRhoAX subgrid ρ ux uz Sx Sz dt V) uy Sy dt
        (fun p q r ↦ swift3DSigmaX subgrid ux uz Sx Sz dt V p q r * V p q r) i j k)

/-- Repaired intermediate density `\rho^x = \rho^z - \Delta t \nabla_x \cdot F^x`. -/
noncomputable def swift3DRhoX (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DRhoZ subgrid ρ uz Sz dt V i j k -
    dt * divX3D (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) Sx V i j k

/-- Repaired intermediate density `\rho^y = \rho^z - \Delta t \nabla_y \cdot F^y`. -/
noncomputable def swift3DRhoY (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DRhoZ subgrid ρ uz Sz dt V i j k -
    dt * divY3D (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V) Sy V i j k

@[simp, grind =] lemma swift3DFluxZ1_def (subgrid : SubgridScheme) (ρ uz Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxZ1 subgrid ρ uz Sz dt V i j k =
      ffslFluxZ3D subgrid ρ (fun p q r ↦ uz p q r / 2) Sz dt V i j k := rfl

@[simp, grind =] lemma swift3DFluxZ2_def (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
      ffslFluxZ3D subgrid (swift3DRhoAXY subgrid ρ ux uy uz Sx Sy Sz dt V)
        (fun p q r ↦ uz p q r / 2) Sz dt
        (fun p q r ↦ swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V p q r * V p q r)
        i j k := rfl

@[simp, grind =] lemma swift3DFluxX_def (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
      (1 / 2) *
        (ffslFluxX3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) ux Sx dt
          (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r) i j k +
          ffslFluxX3D subgrid (swift3DRhoAY subgrid ρ uy uz Sy Sz dt V) ux Sx dt
            (fun p q r ↦ swift3DSigmaY subgrid uy uz Sy Sz dt V p q r * V p q r) i j k) := rfl

@[simp, grind =] lemma swift3DFluxY_def (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
      (1 / 2) *
        (ffslFluxY3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) uy Sy dt
          (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r) i j k +
          ffslFluxY3D subgrid (swift3DRhoAX subgrid ρ ux uz Sx Sz dt V) uy Sy dt
            (fun p q r ↦ swift3DSigmaX subgrid ux uz Sx Sz dt V p q r * V p q r) i j k) := rfl

@[simp, grind =] lemma swift3DRhoX_def (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoX subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
      swift3DRhoZ subgrid ρ uz Sz dt V i j k -
        dt * divX3D (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) Sx V i j k := rfl

@[simp, grind =] lemma swift3DRhoY_def (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoY subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
      swift3DRhoZ subgrid ρ uz Sz dt V i j k -
        dt * divY3D (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V) Sy V i j k := rfl

/-- Exact horizontal flux-divergence identity for `\rho^{xy}` relative to `\rho^z`. -/
theorem swift3DRhoXY_eq_flux_div (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DRhoXY subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
      swift3DRhoZ subgrid ρ uz Sz dt V i j k -
        dt * divX3D (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) Sx V i j k -
        dt * divY3D (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V) Sy V i j k := by
  have hx : divX3D (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) Sx V i j k =
      (1 / 2) * (divX3D (ffslFluxX3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) ux Sx dt
          (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r)) Sx V i j k +
        divX3D (ffslFluxX3D subgrid (swift3DRhoAY subgrid ρ uy uz Sy Sz dt V) ux Sx dt
          (fun p q r ↦ swift3DSigmaY subgrid uy uz Sy Sz dt V p q r * V p q r)) Sx V i j k) := by
    change divX3D (fun p q r ↦ (1 / 2) * _) Sx V i j k = _; rw [divX3D_smul, divX3D_add]
  have hy : divY3D (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V) Sy V i j k =
      (1 / 2) * (divY3D (ffslFluxY3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) uy Sy dt
          (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r)) Sy V i j k +
        divY3D (ffslFluxY3D subgrid (swift3DRhoAX subgrid ρ ux uz Sx Sz dt V) uy Sy dt
          (fun p q r ↦ swift3DSigmaX subgrid ux uz Sx Sz dt V p q r * V p q r)) Sy V i j k) := by
    change divY3D (fun p q r ↦ (1 / 2) * _) Sy V i j k = _; rw [divY3D_smul, divY3D_add]
  rw [swift3DRhoXY_def, swift3DRhoIX_def, swift3DRhoIY_def, hx, hy]; ring

/-- Exact full-step flux-divergence decomposition for 3D SWIFT density transport, carrying full
`\Delta t` on both `F_1^z` and `F_2^z`. -/
theorem swift3DDensityStep_eq_flux_div (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
      ρ i j k -
        dt * divX3D (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) Sx V i j k -
        dt * divY3D (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V) Sy V i j k -
        dt * divZ3D (swift3DFluxZ1 subgrid ρ uz Sz dt V) Sz V i j k -
        dt * divZ3D (swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V) Sz V i j k := by
  rw [swift3DDensityStep_def, swift3DRhoXY_eq_flux_div, swift3DRhoZ_def]
  have hz1 : ffslFluxZ3D subgrid ρ (fun p q r ↦ uz p q r / 2) Sz dt V =
      swift3DFluxZ1 subgrid ρ uz Sz dt V := rfl
  have hz2 : ffslFluxZ3D subgrid (swift3DRhoAXY subgrid ρ ux uy uz Sx Sy Sz dt V)
      (fun p q r ↦ uz p q r / 2) Sz dt
      (fun p q r ↦ swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V p q r * V p q r) =
      swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V := rfl
  rw [hz1, hz2]; ring

lemma isHorizPeriodic3D_swift3DFluxX {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid) {Nx Ny : ℕ}
    {ρ ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ}
    (hρ : IsHorizPeriodic3D Nx Ny ρ) (hux : IsHorizPeriodic3D Nx Ny ux)
    (huy : IsHorizPeriodic3D Nx Ny uy) (huz : IsHorizPeriodic3D Nx Ny uz)
    (hSx : IsHorizPeriodic3D Nx Ny Sx) (hSy : IsHorizPeriodic3D Nx Ny Sy)
    (hSz : IsHorizPeriodic3D Nx Ny Sz) (hV : IsHorizPeriodic3D Nx Ny V) :
    IsHorizPeriodic3D Nx Ny (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) := by
  have huz2 := huz.div (isHorizPeriodic3D_const Nx Ny 2)
  have hσz : IsHorizPeriodic3D Nx Ny (swift3DSigmaZ subgrid uz Sz dt V) :=
    (isHorizPeriodic3D_const Nx Ny 1).sub ((isHorizPeriodic3D_divZ3D
      (isHorizPeriodic3D_ffslFluxZ3D subgrid (isHorizPeriodic3D_const Nx Ny 1) huz2 hSz hV)
      hSz hV).smul dt)
  have hσy : IsHorizPeriodic3D Nx Ny (swift3DSigmaY subgrid uy uz Sy Sz dt V) :=
    hσz.sub ((isHorizPeriodic3D_divY3D
      (isHorizPeriodic3D_ffslFluxY3D hsh (isHorizPeriodic3D_const Nx Ny 1) huy hSy hV)
      hSy hV).smul dt)
  have hρz : IsHorizPeriodic3D Nx Ny (swift3DRhoZ subgrid ρ uz Sz dt V) :=
    hρ.sub ((isHorizPeriodic3D_divZ3D
      (isHorizPeriodic3D_ffslFluxZ3D subgrid hρ huz2 hSz hV) hSz hV).smul dt)
  have hρAz : IsHorizPeriodic3D Nx Ny (swift3DRhoAZ subgrid ρ uz Sz dt V) := hρz.div hσz
  have hρAy : IsHorizPeriodic3D Nx Ny (swift3DRhoAY subgrid ρ uy uz Sy Sz dt V) :=
    (hρz.sub ((isHorizPeriodic3D_divY3D
      (isHorizPeriodic3D_ffslFluxY3D hsh hρAz huy hSy (hσz.mul hV)) hSy hV).smul dt)).div hσy
  exact ((isHorizPeriodic3D_ffslFluxX3D hsh hρAz hux hSx (hσz.mul hV)).add
    (isHorizPeriodic3D_ffslFluxX3D hsh hρAy hux hSx (hσy.mul hV))).smul (1 / 2)

lemma isHorizPeriodic3D_swift3DFluxY {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid) {Nx Ny : ℕ}
    {ρ ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ}
    (hρ : IsHorizPeriodic3D Nx Ny ρ) (hux : IsHorizPeriodic3D Nx Ny ux)
    (huy : IsHorizPeriodic3D Nx Ny uy) (huz : IsHorizPeriodic3D Nx Ny uz)
    (hSx : IsHorizPeriodic3D Nx Ny Sx) (hSy : IsHorizPeriodic3D Nx Ny Sy)
    (hSz : IsHorizPeriodic3D Nx Ny Sz) (hV : IsHorizPeriodic3D Nx Ny V) :
    IsHorizPeriodic3D Nx Ny (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V) := by
  have huz2 := huz.div (isHorizPeriodic3D_const Nx Ny 2)
  have hσz : IsHorizPeriodic3D Nx Ny (swift3DSigmaZ subgrid uz Sz dt V) :=
    (isHorizPeriodic3D_const Nx Ny 1).sub ((isHorizPeriodic3D_divZ3D
      (isHorizPeriodic3D_ffslFluxZ3D subgrid (isHorizPeriodic3D_const Nx Ny 1) huz2 hSz hV)
      hSz hV).smul dt)
  have hσx : IsHorizPeriodic3D Nx Ny (swift3DSigmaX subgrid ux uz Sx Sz dt V) :=
    hσz.sub ((isHorizPeriodic3D_divX3D
      (isHorizPeriodic3D_ffslFluxX3D hsh (isHorizPeriodic3D_const Nx Ny 1) hux hSx hV)
      hSx hV).smul dt)
  have hρz : IsHorizPeriodic3D Nx Ny (swift3DRhoZ subgrid ρ uz Sz dt V) :=
    hρ.sub ((isHorizPeriodic3D_divZ3D
      (isHorizPeriodic3D_ffslFluxZ3D subgrid hρ huz2 hSz hV) hSz hV).smul dt)
  have hρAz : IsHorizPeriodic3D Nx Ny (swift3DRhoAZ subgrid ρ uz Sz dt V) := hρz.div hσz
  have hρAx : IsHorizPeriodic3D Nx Ny (swift3DRhoAX subgrid ρ ux uz Sx Sz dt V) :=
    (hρz.sub ((isHorizPeriodic3D_divX3D
      (isHorizPeriodic3D_ffslFluxX3D hsh hρAz hux hSx (hσz.mul hV)) hSx hV).smul dt)).div hσx
  exact ((isHorizPeriodic3D_ffslFluxY3D hsh hρAz huy hSy (hσz.mul hV)).add
    (isHorizPeriodic3D_ffslFluxY3D hsh hρAx huy hSy (hσx.mul hV))).smul (1 / 2)

/-- 3D global density conservation over `[0, Nx) × [0, Ny) × [a, b]` on a horizontally-periodic
domain with zero vertical boundary flux (`F_1^z = F_2^z = 0` at `a - 1` and `b`). -/
theorem swift3DDensityStep_conservation_horizPeriodic (subgrid : SubgridScheme)
    {ρ ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} {Nx Ny : ℕ} {a b : ℤ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (hab : a ≤ b)
    (hFx : IsHorizPeriodic3D Nx Ny (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hSx : IsHorizPeriodic3D Nx Ny Sx)
    (hFy : IsHorizPeriodic3D Nx Ny (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hSy : IsHorizPeriodic3D Nx Ny Sy)
    (hFz1a : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      swift3DFluxZ1 subgrid ρ uz Sz dt V i j (a - 1) = 0)
    (hFz1b : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      swift3DFluxZ1 subgrid ρ uz Sz dt V i j b = 0)
    (hFz2a : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V i j (a - 1) = 0)
    (hFz2b : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V i j b = 0)
    (hV : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      ∀ k ∈ Icc a b, V i j k ≠ 0) :
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Icc a b,
      V i j k * swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Icc a b,
      V i j k * ρ i j k := by
  have hterm : ∀ i j k,
      V i j k * swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
        V i j k * ρ i j k -
        dt * (V i j k * div3D (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V)
          (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V)
          (fun p q r ↦ swift3DFluxZ1 subgrid ρ uz Sz dt V p q r +
            swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V p q r) Sx Sy Sz V i j k) :=
    fun i j k ↦ by rw [swift3DDensityStep_eq_flux_div, div3D_def, divZ3D_add]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_div3D_horizPeriodic_eq_zero hNx hNy hab hFx hSx hFy hSy
    (fun i hi j hj ↦ by rw [hFz1a i hi j hj, hFz2a i hi j hj, add_zero])
    (fun i hi j hj ↦ by rw [hFz1b i hi j hj, hFz2b i hi j hj, add_zero]) hV]; ring

/-- 3D global density conservation over `[0, Nx) × [0, Ny) × [0, Nz)` on a triply-periodic
domain. -/
theorem swift3DDensityStep_conservation_triplyPeriodic (subgrid : SubgridScheme)
    {ρ ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} {Nx Ny Nz : ℕ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (hNz : 0 < Nz)
    (hFx : IsHorizPeriodic3D Nx Ny (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hSx : IsHorizPeriodic3D Nx Ny Sx)
    (hFy : IsHorizPeriodic3D Nx Ny (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hSy : IsHorizPeriodic3D Nx Ny Sy)
    (hFz1 : IsTriplyPeriodic3D Nx Ny Nz (swift3DFluxZ1 subgrid ρ uz Sz dt V))
    (hFz2 : IsTriplyPeriodic3D Nx Ny Nz (swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V))
    (hSz : IsTriplyPeriodic3D Nx Ny Nz Sz)
    (hV : ∀ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Ico (0 : ℤ) (Ny : ℤ),
      ∀ k ∈ Ico (0 : ℤ) (Nz : ℤ), V i j k ≠ 0) :
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Ico (0 : ℤ) (Nz : ℤ),
      V i j k * swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
    ∑ i ∈ Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Ico (0 : ℤ) (Ny : ℤ), ∑ k ∈ Ico (0 : ℤ) (Nz : ℤ),
      V i j k * ρ i j k := by
  have hterm : ∀ i j k,
      V i j k * swift3DDensityStep subgrid ρ ux uy uz Sx Sy Sz dt V i j k =
        V i j k * ρ i j k -
        dt * (V i j k * div3D (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V)
          (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V)
          (fun p q r ↦ swift3DFluxZ1 subgrid ρ uz Sz dt V p q r +
            swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V p q r) Sx Sy Sz V i j k) :=
    fun i j k ↦ by rw [swift3DDensityStep_eq_flux_div, div3D_def, divZ3D_add]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hFzSum : IsTriplyPeriodic3D Nx Ny Nz
      (fun p q r ↦ swift3DFluxZ1 subgrid ρ uz Sz dt V p q r +
        swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V p q r) :=
    ⟨hFz1.1.add hFz2.1, fun i j k ↦ by dsimp only; rw [hFz1.2, hFz2.2]⟩
  rw [sum_div3D_triplyPeriodic_eq_zero hNx hNy hNz hFx hSx hFy hSy hFzSum hSz hV]; ring

/-! ### 3D Divergence-Linearity of SWIFT Density Transport -/

lemma swift3DSigmaZ_eq_divZ {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    {uz Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} (i j k : ℤ)
    (hVz : IsUniformlyPositive (fun r ↦ V i j r)) (hSz : ∀ r : ℤ, 0 < Sz i j r) (hdt : 0 < dt) :
    swift3DSigmaZ subgrid uz Sz dt V i j k = 1 - (dt / 2) * divZ3D uz Sz V i j k := by
  rw [swift3DSigmaZ_def, divZ3D_ffslFluxZ3D_const hconst 1 i j k hVz hSz hdt,
    divZ3D_def, div1D_def, divZ3D_def, div1D_def]; ring

lemma swift3DRhoZ_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) {uz Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} (i j k : ℤ)
    (hVz : IsUniformlyPositive (fun r ↦ V i j r)) (hSz : ∀ r : ℤ, 0 < Sz i j r) (hdt : 0 < dt) :
    swift3DRhoZ subgrid (fun _ _ _ ↦ K) uz Sz dt V i j k =
      K * swift3DSigmaZ subgrid uz Sz dt V i j k := by
  rw [swift3DRhoZ_def, divZ3D_ffslFluxZ3D_const hconst K i j k hVz hSz hdt,
    swift3DSigmaZ_eq_divZ hconst i j k hVz hSz hdt, divZ3D_def, div1D_def,
    divZ3D_def, div1D_def]; ring

lemma swift3DRhoAZ_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) {uz Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} (i j k : ℤ)
    (hVz : IsUniformlyPositive (fun r ↦ V i j r)) (hSz : ∀ r : ℤ, 0 < Sz i j r) (hdt : 0 < dt)
    (hσz : swift3DSigmaZ subgrid uz Sz dt V i j k ≠ 0) :
    swift3DRhoAZ subgrid (fun _ _ _ ↦ K) uz Sz dt V i j k = K := by
  rw [swift3DRhoAZ_def, swift3DRhoZ_const hconst K i j k hVz hSz hdt, mul_div_cancel_right₀ _ hσz]

/-- Step-by-step 3D divergence-linearity theorem for 3D SWIFT density transport (Melvin et al.
2024): when `\rho \equiv K`, every intermediate advective density equals `K`, each flux-form
density equals `K` times its transported unity field, and the full-step update satisfies
`\rho^{n+1} = K (1 - \Delta t \, \nabla \cdot \mathbf{u})`. -/
theorem swift3DDensityStep_divergence_linear {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ)
    {ux uy uz Sx Sy Sz V : ℤ → ℤ → ℤ → ℝ} {dt : ℝ} (i j k : ℤ)
    (hV : IsUniformlyPositive3D V)
    (hSx : ∀ p q r : ℤ, 0 < Sx p q r) (hSy : ∀ p q r : ℤ, 0 < Sy p q r)
    (hSz : ∀ p q r : ℤ, 0 < Sz p q r) (hdt : 0 < dt)
    (hσzV : IsUniformlyPositive3D (fun p q r ↦ swift3DSigmaZ subgrid uz Sz dt V p q r * V p q r))
    (hσxV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaX subgrid ux uz Sx Sz dt V p q r * V p q r))
    (hσyV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaY subgrid uy uz Sy Sz dt V p q r * V p q r))
    (hσxyV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V p q r * V p q r)) :
    let ρK : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ K
    swift3DRhoZ subgrid ρK uz Sz dt V i j k = K * swift3DSigmaZ subgrid uz Sz dt V i j k ∧
    swift3DRhoAZ subgrid ρK uz Sz dt V i j k = K ∧
    swift3DRhoIX subgrid ρK ux uz Sx Sz dt V i j k =
      K * swift3DSigmaX subgrid ux uz Sx Sz dt V i j k ∧
    swift3DRhoIY subgrid ρK uy uz Sy Sz dt V i j k =
      K * swift3DSigmaY subgrid uy uz Sy Sz dt V i j k ∧
    swift3DRhoXY subgrid ρK ux uy uz Sx Sy Sz dt V i j k =
      K * swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V i j k ∧
    swift3DRhoAXY subgrid ρK ux uy uz Sx Sy Sz dt V i j k = K ∧
    swift3DDensityStep subgrid ρK ux uy uz Sx Sy Sz dt V i j k =
      K * (1 - dt * div3D ux uy uz Sx Sy Sz V i j k) := by
  intro ρK
  have hσz_ne : ∀ p q r, swift3DSigmaZ subgrid uz Sz dt V p q r ≠ 0 :=
    fun p q r h0 ↦ hσzV.ne_zero p q r (by rw [h0, zero_mul])
  have hσx_ne : ∀ p q r, swift3DSigmaX subgrid ux uz Sx Sz dt V p q r ≠ 0 :=
    fun p q r h0 ↦ hσxV.ne_zero p q r (by rw [h0, zero_mul])
  have hσy_ne : ∀ p q r, swift3DSigmaY subgrid uy uz Sy Sz dt V p q r ≠ 0 :=
    fun p q r h0 ↦ hσyV.ne_zero p q r (by rw [h0, zero_mul])
  have hσxy_ne : ∀ p q r, swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V p q r ≠ 0 :=
    fun p q r h0 ↦ hσxyV.ne_zero p q r (by rw [h0, zero_mul])
  have hρAz : swift3DRhoAZ subgrid ρK uz Sz dt V = ρK := funext fun p ↦ funext fun q ↦
    funext fun r ↦ swift3DRhoAZ_const hconst K p q r (hV.lineZ p q) (fun s ↦ hSz p q s) hdt
      (hσz_ne p q r)
  have hρIx_all : ∀ p q r, swift3DRhoIX subgrid ρK ux uz Sx Sz dt V p q r =
      K * swift3DSigmaX subgrid ux uz Sx Sz dt V p q r := fun p q r ↦ by
    rw [swift3DRhoIX_def, hρAz, swift3DRhoZ_const hconst K p q r (hV.lineZ p q)
      (fun s ↦ hSz p q s) hdt, divX3D_ffslFluxX3D_const hconst K p q r (hσzV.lineX q r)
      (fun s ↦ hSx s q r) hdt, swift3DSigmaX_def, divX3D_ffslFluxX3D_const hconst 1 p q r
      (hV.lineX q r) (fun s ↦ hSx s q r) hdt]; ring
  have hρAx : swift3DRhoAX subgrid ρK ux uz Sx Sz dt V = ρK := funext fun p ↦ funext fun q ↦
    funext fun r ↦ by rw [swift3DRhoAX_def, hρIx_all p q r, mul_div_cancel_right₀ _ (hσx_ne p q r)]
  have hρIy_all : ∀ p q r, swift3DRhoIY subgrid ρK uy uz Sy Sz dt V p q r =
      K * swift3DSigmaY subgrid uy uz Sy Sz dt V p q r := fun p q r ↦ by
    rw [swift3DRhoIY_def, hρAz, swift3DRhoZ_const hconst K p q r (hV.lineZ p q)
      (fun s ↦ hSz p q s) hdt, divY3D_ffslFluxY3D_const hconst K p q r (hσzV.lineY p r)
      (fun s ↦ hSy p s r) hdt, swift3DSigmaY_def, divY3D_ffslFluxY3D_const hconst 1 p q r
      (hV.lineY p r) (fun s ↦ hSy p s r) hdt]; ring
  have hρAy : swift3DRhoAY subgrid ρK uy uz Sy Sz dt V = ρK := funext fun p ↦ funext fun q ↦
    funext fun r ↦ by rw [swift3DRhoAY_def, hρIy_all p q r, mul_div_cancel_right₀ _ (hσy_ne p q r)]
  have hρXY_all : ∀ p q r, swift3DRhoXY subgrid ρK ux uy uz Sx Sy Sz dt V p q r =
      K * swift3DSigmaXY subgrid ux uy uz Sx Sy Sz dt V p q r := fun p q r ↦ by
    rw [swift3DRhoXY_def, hρIx_all p q r, hρIy_all p q r, hρAx, hρAy,
      divY3D_ffslFluxY3D_const hconst K p q r (hσxV.lineY p r) (fun s ↦ hSy p s r) hdt,
      divX3D_ffslFluxX3D_const hconst K p q r (hσyV.lineX q r) (fun s ↦ hSx s q r) hdt,
      swift3DSigmaXY_def, swift3DSigmaX_def, swift3DSigmaY_def,
      divX3D_ffslFluxX3D_const hconst 1 p q r (hV.lineX q r) (fun s ↦ hSx s q r) hdt,
      divY3D_ffslFluxY3D_const hconst 1 p q r (hV.lineY p r) (fun s ↦ hSy p s r) hdt]; ring
  have hρAxy : swift3DRhoAXY subgrid ρK ux uy uz Sx Sy Sz dt V = ρK := funext fun p ↦
    funext fun q ↦ funext fun r ↦ by
      rw [swift3DRhoAXY_def, hρXY_all p q r, mul_div_cancel_right₀ _ (hσxy_ne p q r)]
  have hstep : swift3DDensityStep subgrid ρK ux uy uz Sx Sy Sz dt V i j k =
      K * (1 - dt * div3D ux uy uz Sx Sy Sz V i j k) := by
    rw [swift3DDensityStep_def, hρXY_all i j k, hρAxy,
      divZ3D_ffslFluxZ3D_const hconst K i j k (hσxyV.lineZ i j) (fun s ↦ hSz i j s) hdt,
      swift3DSigmaXY_def, swift3DSigmaZ_eq_divZ hconst i j k (hV.lineZ i j) (fun s ↦ hSz i j s) hdt,
      divX3D_ffslFluxX3D_const hconst 1 i j k (hV.lineX j k) (fun s ↦ hSx s j k) hdt,
      divY3D_ffslFluxY3D_const hconst 1 i j k (hV.lineY i k) (fun s ↦ hSy i s k) hdt,
      div3D_def, divZ3D_def, div1D_def, divZ3D_def, div1D_def]; ring
  exact ⟨swift3DRhoZ_const hconst K i j k (hV.lineZ i j) (fun s ↦ hSz i j s) hdt,
    congr_fun (congr_fun (congr_fun hρAz i) j) k, hρIx_all i j k, hρIy_all i j k,
    hρXY_all i j k, congr_fun (congr_fun (congr_fun hρAxy i) j) k, hstep⟩

/-! ### Erratum 4 Counterexamples (Section 5.1.1) -/

/-- Unrepaired full-step 3D flux-divergence formula that multiplies `\nabla_z \cdot F_1^z` and
`\nabla_z \cdot F_2^z` by `\Delta t / 2` despite `F_1^z` and `F_2^z` already using `u^z / 2`. -/
noncomputable def printedEq64Density3D (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  ρ i j k -
    dt * divX3D (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) Sx V i j k -
    dt * divY3D (swift3DFluxY subgrid ρ ux uy uz Sx Sy Sz dt V) Sy V i j k -
    (dt / 2) * divZ3D (swift3DFluxZ1 subgrid ρ uz Sz dt V) Sz V i j k -
    (dt / 2) * divZ3D (swift3DFluxZ2 subgrid ρ ux uy uz Sx Sy Sz dt V) Sz V i j k

/-- Unrepaired horizontal `x` dry mass flux that uses bare volume `V` rather than `\sigma^z V` in
its first summand. -/
noncomputable def printedEq65cFluxX3D (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  (1 / 2) *
    (ffslFluxX3D subgrid (swift3DRhoAZ subgrid ρ uz Sz dt V) ux Sx dt V i j k +
      ffslFluxX3D subgrid (swift3DRhoAY subgrid ρ uy uz Sy Sz dt V) ux Sx dt
        (fun p q r ↦ swift3DSigmaY subgrid uy uz Sy Sz dt V p q r * V p q r) i j k)

/-- Unrepaired intermediate density `\rho^x = \rho^n - \Delta t \nabla_x \cdot F^x`, subtracting
from `\rho^n` instead of the first vertical half-step density `\rho^z`. -/
noncomputable def printedEq66RhoX3D (subgrid : SubgridScheme)
    (ρ ux uy uz Sx Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  ρ i j k - dt * divX3D (swift3DFluxX subgrid ρ ux uy uz Sx Sy Sz dt V) Sx V i j k

lemma ffslFlux1D_of_exact_pos_cells (subgrid : SubgridScheme) (q u S : ℤ → ℝ)
    (dt : ℝ) (W : ℤ → ℝ) (i : ℤ) (N : ℕ) (hW : IsUniformlyPositive W)
    (hu : 0 ≤ u i) (hS : 0 < S i) (hdt : 0 < dt)
    (hsum : ∑ j ∈ Finset.range N, W (i - (j : ℤ)) = u i * S i * dt) :
    ffslFlux1D subgrid q u S dt W i =
      (∑ j ∈ Finset.range N, q (i - (j : ℤ)) * W (i - (j : ℤ))) / (S i * dt) := by
  have hSdt : 0 < S i * dt := mul_pos hS hdt
  have habs : |u i| * S i * dt = u i * S i * dt := by rw [abs_of_nonneg hu]
  have hswept : sweptCellsPos (|u i| * S i * dt) W i = N := by
    rw [habs, sweptCellsPos_eq_iff (mul_nonneg (mul_nonneg hu hS.le) hdt.le) hW i N]
    refine ⟨by rw [hsum], ?_⟩
    rw [Finset.sum_range_succ, hsum]; linarith [hW.pos (i - (N : ℤ))]
  have hcInt : intCourant u S dt W i = (N : ℤ) := by rw [intCourant_def, ite_eq_left hu, hswept]
  have hnat : (intCourant u S dt W i).natAbs = N := by rw [hcInt]; exact Int.natAbs_natCast N
  have hfw : fracWind u S dt W i = 0 := by
    rw [fracWind_def, ite_eq_left hu, hnat, hsum, mul_assoc, mul_div_cancel_right₀ _ hSdt.ne',
      sub_self]
  have hcFrac : fracCourant u S dt W i = 0 := by rw [fracCourant_def, ite_eq_left hu, hfw]; simp
  rw [ffslFlux1D_def, ffslIntFlux_def, ffslFracFlux_def]; dsimp only
  rw [ite_eq_left hu, ite_eq_left hu, hnat, hcFrac, sub_zero, intervalIntegral.integral_same,
    mul_zero, add_zero]

private lemma erratum4_zero_horiz_flux_sigma {uz : ℤ → ℤ → ℤ → ℝ}
    (hσzV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaZ ppmLimitedSubgrid uz (fun _ _ _ ↦ 1) 1 (fun _ _ _ ↦ 1) p q r *
        1)) :
    let ux : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 0
    let uy : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 0
    let S : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let V : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    swift3DSigmaX ppmLimitedSubgrid ux uz S S 1 V = swift3DSigmaZ ppmLimitedSubgrid uz S 1 V ∧
    swift3DSigmaY ppmLimitedSubgrid uy uz S S 1 V = swift3DSigmaZ ppmLimitedSubgrid uz S 1 V ∧
    swift3DSigmaXY ppmLimitedSubgrid ux uy uz S S S 1 V =
      swift3DSigmaZ ppmLimitedSubgrid uz S 1 V ∧
    (∀ ρ p q r, swift3DFluxX ppmLimitedSubgrid ρ ux uy uz S S S 1 V p q r = 0) ∧
    (∀ ρ p q r, swift3DFluxY ppmLimitedSubgrid ρ ux uy uz S S S 1 V p q r = 0) := by
  intro ux uy S V
  have hV : IsUniformlyPositive3D V := isUniformlyPositive3D_const one_pos
  have hσx : swift3DSigmaX ppmLimitedSubgrid ux uz S S 1 V =
      swift3DSigmaZ ppmLimitedSubgrid uz S 1 V := funext fun a ↦ funext fun b ↦ funext fun c ↦ by
    rw [swift3DSigmaX_def, divX3D_def, div1D_def, ffslFluxX3D_def, ffslFluxX3D_def,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hV.lineX b c) rfl,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hV.lineX b c) rfl]; norm_num
  have hσy : swift3DSigmaY ppmLimitedSubgrid uy uz S S 1 V =
      swift3DSigmaZ ppmLimitedSubgrid uz S 1 V := funext fun a ↦ funext fun b ↦ funext fun c ↦ by
    rw [swift3DSigmaY_def, divY3D_def, div1D_def, ffslFluxY3D_def, ffslFluxY3D_def,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hV.lineY a c) rfl,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hV.lineY a c) rfl]; norm_num
  have hσxy : swift3DSigmaXY ppmLimitedSubgrid ux uy uz S S S 1 V =
      swift3DSigmaZ ppmLimitedSubgrid uz S 1 V := funext fun a ↦ funext fun b ↦ funext fun c ↦ by
    rw [swift3DSigmaXY_def, divX3D_def, div1D_def, ffslFluxX3D_def, ffslFluxX3D_def,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hV.lineX b c) rfl,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hV.lineX b c) rfl,
      divY3D_def, div1D_def, ffslFluxY3D_def, ffslFluxY3D_def,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hV.lineY a c) rfl,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hV.lineY a c) rfl]; norm_num
  have hσxV : IsUniformlyPositive3D
      (fun a b c ↦ swift3DSigmaX ppmLimitedSubgrid ux uz S S 1 V a b c * V a b c) := by
    simpa only [hσx] using hσzV
  have hσyV : IsUniformlyPositive3D
      (fun a b c ↦ swift3DSigmaY ppmLimitedSubgrid uy uz S S 1 V a b c * V a b c) := by
    simpa only [hσy] using hσzV
  refine ⟨hσx, hσy, hσxy, fun ρ p q r ↦ ?_, fun ρ p q r ↦ ?_⟩
  · rw [swift3DFluxX_def, ffslFluxX3D_def, ffslFluxX3D_def,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hσzV.lineX q r) rfl,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hσyV.lineX q r) rfl]; ring
  · rw [swift3DFluxY_def, ffslFluxY3D_def, ffslFluxY3D_def,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hσzV.lineY p r) rfl,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hσxV.lineY p r) rfl]; ring

private lemma erratum4_uz_half_sigmaZ :
    let uz : ℤ → ℤ → ℤ → ℝ := fun _ _ k ↦ if k = 0 then 1 / 2 else 0
    let S : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let V : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    (∀ p q r, swift3DSigmaZ ppmLimitedSubgrid uz S 1 V p q r =
      if r = 0 then 3 / 4 else if r = 1 then 5 / 4 else 1) ∧
    IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaZ ppmLimitedSubgrid uz S 1 V p q r * V p q r) := by
  intro uz S V
  have hV : IsUniformlyPositive3D V := isUniformlyPositive3D_const one_pos
  have hval : ∀ p q r, swift3DSigmaZ ppmLimitedSubgrid uz S 1 V p q r =
      if r = 0 then 3 / 4 else if r = 1 then 5 / 4 else 1 := fun p q r ↦ by
    rw [swift3DSigmaZ_eq_divZ isConstPreservingSubgrid_ppmLimited p q r
      (hV.lineZ p q) (fun _ ↦ one_pos) one_pos, divZ3D_def, div1D_def]
    dsimp only [uz, S, V]
    by_cases hr0 : r = 0
    · subst hr0; norm_num
    · by_cases hr1 : r = 1
      · subst hr1; norm_num
      · have hrm1 : r - 1 ≠ 0 := by omega
        simp [hr0, hr1, hrm1]
  refine ⟨hval, ⟨3 / 4, by norm_num, fun p q r ↦ ?_⟩⟩
  dsimp only [V]; rw [hval]; split_ifs <;> norm_num

/-- Counterexample for the half-weighted vertical flux summary: on positive constant density
`\rho \equiv 1`, unit mesh `V \equiv 1`, `S \equiv 1`, `dt = 1`, `ux \equiv 0`, `uy \equiv 0`, and
divergent vertical wind `uz i j k = 1 / 2` at `k = 0` (`0` elsewhere), every intermediate density
and unity field is strictly positive (`\ge 1 / 2`), yet `printedEq64Density3D` yields
`3 / 4 \ne 1 / 2 = swift3DDensityStep`. -/
theorem erratum4_printedEq64_counterexample :
    let ρ : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let ux : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 0
    let uy : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 0
    let uz : ℤ → ℤ → ℤ → ℝ := fun _ _ k ↦ if k = 0 then 1 / 2 else 0
    let S : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let V : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let dt : ℝ := 1
    IsUniformlyPositive3D V ∧
      IsUniformlyPositive3D
        (fun i j k ↦ swift3DSigmaZ ppmLimitedSubgrid uz S dt V i j k * V i j k) ∧
      0 < swift3DDensityStep ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 ∧
      printedEq64Density3D ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 ≠
        swift3DDensityStep ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 := by
  intro ρ ux uy uz S V dt
  have hV : IsUniformlyPositive3D V := isUniformlyPositive3D_const one_pos
  have hS : ∀ p q r : ℤ, 0 < S p q r := fun _ _ _ ↦ one_pos
  obtain ⟨_, hσzV⟩ := erratum4_uz_half_sigmaZ
  obtain ⟨hσx_eq, hσy_eq, hσxy_eq, hFx0, hFy0⟩ := erratum4_zero_horiz_flux_sigma hσzV
  have hσxV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaX ppmLimitedSubgrid ux uz S S dt V p q r * V p q r) := by
    dsimp only [ux, uz, S, V, dt]; rw [hσx_eq]; exact hσzV
  have hσyV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaY ppmLimitedSubgrid uy uz S S dt V p q r * V p q r) := by
    dsimp only [uy, uz, S, V, dt]; rw [hσy_eq]; exact hσzV
  have hσxyV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaXY ppmLimitedSubgrid ux uy uz S S S dt V p q r * V p q r) := by
    dsimp only [ux, uy, uz, S, V, dt]; rw [hσxy_eq]; exact hσzV
  have hlin := swift3DDensityStep_divergence_linear isConstPreservingSubgrid_ppmLimited 1
    0 0 0 hV hS hS hS one_pos hσzV hσxV hσyV hσxyV
  have hactual : swift3DDensityStep ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 = 1 / 2 := by
    rw [hlin.2.2.2.2.2.2, div3D_def, divX3D_def, divY3D_def, divZ3D_def]
    simp only [div1D_def, ux, uy, S, V]; norm_num [uz]
  have hρAxy_all : swift3DRhoAXY ppmLimitedSubgrid ρ ux uy uz S S S dt V = ρ := funext fun a ↦
    funext fun b ↦ funext fun c ↦
      (swift3DDensityStep_divergence_linear isConstPreservingSubgrid_ppmLimited 1
        a b c hV hS hS hS one_pos hσzV hσxV hσyV hσxyV).2.2.2.2.2.1
  have hdivZ1 : divZ3D (swift3DFluxZ1 ppmLimitedSubgrid ρ uz S dt V) S V 0 0 0 = 1 / 4 := by
    change divZ3D (ffslFluxZ3D ppmLimitedSubgrid ρ (fun p q r ↦ uz p q r / 2) S dt V) S V 0 0 0 = _
    rw [divZ3D_ffslFluxZ3D_const isConstPreservingSubgrid_ppmLimited 1 0 0 0 (hV.lineZ 0 0)
      (fun _ ↦ one_pos) one_pos, divZ3D_def, div1D_def]; norm_num [uz, S, V]
  have hdivZ2 : divZ3D (swift3DFluxZ2 ppmLimitedSubgrid ρ ux uy uz S S S dt V) S V 0 0 0 =
      1 / 4 := by
    change divZ3D (ffslFluxZ3D ppmLimitedSubgrid _ (fun p q r ↦ uz p q r / 2) S dt _) S V 0 0 0 = _
    rw [hρAxy_all, divZ3D_ffslFluxZ3D_const isConstPreservingSubgrid_ppmLimited 1 0 0 0
      (hσxyV.lineZ 0 0) (fun _ ↦ one_pos) one_pos, divZ3D_def, div1D_def]; norm_num [uz, S, V]
  have hprinted : printedEq64Density3D ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 = 3 / 4 := by
    rw [printedEq64Density3D, funext fun p ↦ funext fun q ↦ funext fun r ↦ hFx0 ρ p q r,
      funext fun p ↦ funext fun q ↦ funext fun r ↦ hFy0 ρ p q r, hdivZ1, hdivZ2]
    simp only [divX3D_def, divY3D_def, div1D_zero, ρ, dt]; norm_num
  refine ⟨hV, hσzV, by linarith, ?_⟩
  rw [hprinted, hactual]; norm_num

/-- Counterexample for the bare-volume horizontal `x` dry flux: on positive horizontally-varying
density `\rho i j k = if i = 1 then 2 else 1`, `ux \equiv 1`, `uy \equiv 0`, and vertically-varying
`uz i j k = 1` for `k = 0` and `i \in \{-1, 0, 1\}` (`0` elsewhere), `printedEq65cFluxX3D` omits
`\sigma^z = 1 / 2` in its departure-point mass sum, yielding `7 / 4 \ne 3 / 2 = swift3DFluxX` and
breaking the horizontal flux-divergence identity for `\rho^{xy}`. -/
theorem erratum4_printedEq65c_counterexample :
    let ρ : ℤ → ℤ → ℤ → ℝ := fun i _ _ ↦ if i = 1 then 2 else 1
    let ux : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let uy : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 0
    let uz : ℤ → ℤ → ℤ → ℝ := fun i _ k ↦ if k = 0 ∧ (i = -1 ∨ i = 0 ∨ i = 1) then 1 else 0
    let S : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let V : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let dt : ℝ := 1
    IsUniformlyPositive3D V ∧
      IsUniformlyPositive3D (fun i j k ↦ ρ i j k * V i j k) ∧
      IsUniformlyPositive3D
        (fun i j k ↦ swift3DSigmaZ ppmLimitedSubgrid uz S dt V i j k * V i j k) ∧
      printedEq65cFluxX3D ppmLimitedSubgrid ρ ux uy uz S S S dt V 1 0 0 ≠
        swift3DFluxX ppmLimitedSubgrid ρ ux uy uz S S S dt V 1 0 0 ∧
      swift3DRhoZ ppmLimitedSubgrid ρ uz S dt V 1 0 0 -
        dt * divX3D (printedEq65cFluxX3D ppmLimitedSubgrid ρ ux uy uz S S S dt V) S V 1 0 0 -
        dt * divY3D (swift3DFluxY ppmLimitedSubgrid ρ ux uy uz S S S dt V) S V 1 0 0 ≠
          swift3DRhoXY ppmLimitedSubgrid ρ ux uy uz S S S dt V 1 0 0 := by
  intro ρ ux uy uz S V dt
  have hV : IsUniformlyPositive3D V := isUniformlyPositive3D_const one_pos
  have hρV : IsUniformlyPositive3D (fun i j k ↦ ρ i j k * V i j k) :=
    ⟨1, one_pos, fun i j k ↦ by dsimp only [ρ, V]; split_ifs <;> norm_num⟩
  have hσz_val : ∀ p q r : ℤ, swift3DSigmaZ ppmLimitedSubgrid uz S dt V p q r =
      if p = -1 ∨ p = 0 ∨ p = 1 then (if r = 0 then 1 / 2 else if r = 1 then 3 / 2 else 1)
      else 1 := fun p q r ↦ by
    rw [swift3DSigmaZ_eq_divZ isConstPreservingSubgrid_ppmLimited p q r
      (hV.lineZ p q) (fun _ ↦ one_pos) one_pos, divZ3D_def, div1D_def]
    dsimp only [uz, S, V, dt]
    by_cases hp : p = -1 ∨ p = 0 ∨ p = 1
    · rw [ite_eq_left hp]
      by_cases hr0 : r = 0
      · subst hr0; simp [hp]; norm_num
      · by_cases hr1 : r = 1
        · subst hr1; simp [hp]; norm_num
        · have hrm1 : r - 1 ≠ 0 := by omega
          simp [hr0, hr1, hrm1]
    · rw [ite_eq_right hp]; simp [hp]
  have hσzV : IsUniformlyPositive3D
      (fun p q r ↦ swift3DSigmaZ ppmLimitedSubgrid uz S dt V p q r * V p q r) :=
    ⟨1 / 2, by norm_num, fun p q r ↦ by dsimp only [V]; rw [hσz_val]; split_ifs <;> norm_num⟩
  have hρAz : swift3DRhoAZ ppmLimitedSubgrid ρ uz S dt V = ρ := funext fun p ↦ funext fun q ↦
    funext fun r ↦ swift3DRhoAZ_const isConstPreservingSubgrid_ppmLimited (ρ p q r) p q r
      (hV.lineZ p q) (fun _ ↦ one_pos) one_pos fun h0 ↦ hσzV.ne_zero p q r (by rw [h0, zero_mul])
  have hσy_eq : swift3DSigmaY ppmLimitedSubgrid uy uz S S dt V =
      swift3DSigmaZ ppmLimitedSubgrid uz S dt V := funext fun a ↦ funext fun b ↦ funext fun c ↦ by
    rw [swift3DSigmaY_def, divY3D_def, div1D_def, ffslFluxY3D_def, ffslFluxY3D_def,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hV.lineY a c) rfl,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hV.lineY a c) rfl]; norm_num
  have hρIy_eq : swift3DRhoIY ppmLimitedSubgrid ρ uy uz S S dt V =
      swift3DRhoZ ppmLimitedSubgrid ρ uz S dt V := funext fun a ↦ funext fun b ↦ funext fun c ↦ by
    rw [swift3DRhoIY_def, divY3D_def, div1D_def, ffslFluxY3D_def, ffslFluxY3D_def,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hσzV.lineY a c) rfl,
      ffslFlux1D_eq_zero_of_wind_eq_zero _ _ _ _ _ _ _ (hσzV.lineY a c) rfl]; norm_num
  have hρAy : swift3DRhoAY ppmLimitedSubgrid ρ uy uz S S dt V = ρ := by
    rw [funext fun a ↦ funext fun b ↦ funext fun c ↦
      swift3DRhoAY_def ppmLimitedSubgrid ρ uy uz S S dt V a b c, hρIy_eq, hσy_eq]; exact hρAz
  have hflux_unit : ∀ p : ℤ, ffslFluxX3D ppmLimitedSubgrid ρ ux S dt V p 0 0 = ρ p 0 0 := fun p ↦ by
    rw [ffslFluxX3D_def, ffslFlux1D_of_exact_pos_cells _ _ _ _ _ _ p 1 (hV.lineX 0 0)
      (by norm_num [ux]) one_pos one_pos (by norm_num [V, ux, S, dt])]
    norm_num [V, S, dt]
  have hflux_sigma : ∀ p : ℤ, (p = 1 ∨ p = 0) →
      ffslFluxX3D ppmLimitedSubgrid ρ ux S dt
        (fun a b c ↦ swift3DSigmaZ ppmLimitedSubgrid uz S dt V a b c * V a b c) p 0 0 =
        (ρ p 0 0 + ρ (p - 1) 0 0) / 2 := fun p hp ↦ by
    have hWp : swift3DSigmaZ ppmLimitedSubgrid uz S dt V p 0 0 * V p 0 0 = 1 / 2 := by
      rw [hσz_val]; rcases hp with rfl | rfl <;> norm_num [V]
    have hWpm1 : swift3DSigmaZ ppmLimitedSubgrid uz S dt V (p - 1) 0 0 * V (p - 1) 0 0 = 1 / 2 := by
      rw [hσz_val]; rcases hp with rfl | rfl <;> norm_num [V]
    rw [ffslFluxX3D_def, ffslFlux1D_of_exact_pos_cells _ _ _ _ _ _ p 2 (hσzV.lineX 0 0)
      (by norm_num [ux]) one_pos one_pos]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one, hWp, hWpm1, S, dt]; ring
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_one, hWp, hWpm1, ux, S, dt]; norm_num
  have hFx_actual_1 : swift3DFluxX ppmLimitedSubgrid ρ ux uy uz S S S dt V 1 0 0 = 3 / 2 := by
    rw [swift3DFluxX_def, hρAz, hρAy, hσy_eq, hflux_sigma 1 (Or.inl rfl)]; norm_num [ρ]
  have hFx_actual_0 : swift3DFluxX ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 = 1 := by
    rw [swift3DFluxX_def, hρAz, hρAy, hσy_eq, hflux_sigma 0 (Or.inr rfl)]; norm_num [ρ]
  have hFx_printed_1 : printedEq65cFluxX3D ppmLimitedSubgrid ρ ux uy uz S S S dt V 1 0 0 =
      7 / 4 := by
    rw [printedEq65cFluxX3D, hρAz, hρAy, hσy_eq, hflux_unit 1, hflux_sigma 1 (Or.inl rfl)]
    norm_num [ρ]
  have hFx_printed_0 : printedEq65cFluxX3D ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 = 1 := by
    rw [printedEq65cFluxX3D, hρAz, hρAy, hσy_eq, hflux_unit 0, hflux_sigma 0 (Or.inr rfl)]
    norm_num [ρ]
  refine ⟨hV, hρV, hσzV, by rw [hFx_printed_1, hFx_actual_1]; norm_num, ?_⟩
  rw [swift3DRhoXY_eq_flux_div]; intro heq
  have hdiv_eq : divX3D (printedEq65cFluxX3D ppmLimitedSubgrid ρ ux uy uz S S S dt V) S V 1 0 0 =
      divX3D (swift3DFluxX ppmLimitedSubgrid ρ ux uy uz S S S dt V) S V 1 0 0 := by linarith
  rw [divX3D_def, divX3D_def, div1D_def, div1D_def] at hdiv_eq
  have h1m1 : (1 : ℤ) - 1 = 0 := by ring
  rw [h1m1, hFx_printed_1, hFx_printed_0, hFx_actual_1, hFx_actual_0] at hdiv_eq
  norm_num [S, V] at hdiv_eq

/-- Counterexample on positive constant density `\rho \equiv 1`, `ux \equiv 0`, `uy \equiv 0`,
and divergent vertical wind `uz i j k = 1 / 2` at `k = 0` (`0` elsewhere): `printedEq66RhoX3D`
gives `\rho^x_{printed} = 1` whereas `\rho^z = \rho^x = 3 / 4`. -/
theorem erratum4_printedEq66_counterexample :
    let ρ : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let ux : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 0
    let uy : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 0
    let uz : ℤ → ℤ → ℤ → ℝ := fun _ _ k ↦ if k = 0 then 1 / 2 else 0
    let S : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let V : ℤ → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
    let dt : ℝ := 1
    IsUniformlyPositive3D V ∧
      0 < swift3DRhoX ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 ∧
      printedEq66RhoX3D ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 ≠
        swift3DRhoX ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 := by
  intro ρ ux uy uz S V dt
  have hV : IsUniformlyPositive3D V := isUniformlyPositive3D_const one_pos
  obtain ⟨hσz_val, hσzV⟩ := erratum4_uz_half_sigmaZ
  obtain ⟨_, _, _, hFx0, _⟩ := erratum4_zero_horiz_flux_sigma hσzV
  have hρz0 : swift3DRhoZ ppmLimitedSubgrid ρ uz S dt V 0 0 0 = 3 / 4 := by
    rw [swift3DRhoZ_const isConstPreservingSubgrid_ppmLimited 1 0 0 0
      (hV.lineZ 0 0) (fun _ ↦ one_pos) one_pos, hσz_val]; norm_num
  have hρx_actual : swift3DRhoX ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 = 3 / 4 := by
    rw [swift3DRhoX_def, hρz0, funext fun p ↦ funext fun q ↦ funext fun r ↦ hFx0 ρ p q r,
      divX3D_def, div1D_zero]; norm_num
  have hρx_printed : printedEq66RhoX3D ppmLimitedSubgrid ρ ux uy uz S S S dt V 0 0 0 = 1 := by
    rw [printedEq66RhoX3D, funext fun p ↦ funext fun q ↦ funext fun r ↦ hFx0 ρ p q r,
      divX3D_def, div1D_zero]; norm_num [ρ]
  refine ⟨hV, by linarith, ?_⟩
  rw [hρx_printed, hρx_actual]; norm_num

end Density3D

/-! ## 3. Flux-Driven 5-Stage 3D Tracer Operators (Section 5.1.2) -/
section FluxTracerDefs3D

/-- Stage-1 vertical half-step tracer mass `(\rho m)^z` driven by dry-mass flux `Fz1`. -/
noncomputable def swift3DFluxTracerZ (subgrid : SubgridScheme)
    (ρ m Fz1 Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  ρ i j k * m i j k -
    dt * divZ3D (ffslFluxZ3D subgrid m Fz1 Sz dt (fun p q r ↦ ρ p q r * V p q r)) Sz V i j k

/-- Stage-1 mixing ratio `m^z = (\rho m)^z / \rho^z`. -/
noncomputable def swift3DFluxMixZ (subgrid : SubgridScheme)
    (ρ ρZ m Fz1 Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerZ subgrid ρ m Fz1 Sz dt V i j k / ρZ i j k

/-- Stage-2 `x`-direction tracer mass `(\rho m)^x` driven by dry-mass flux `Fx`. -/
noncomputable def swift3DFluxTracerX (subgrid : SubgridScheme)
    (ρ ρZ m Fx Fz1 Sx Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerZ subgrid ρ m Fz1 Sz dt V i j k -
    dt * divX3D (ffslFluxX3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fx Sx dt
      (fun p q r ↦ ρZ p q r * V p q r)) Sx V i j k

/-- Stage-2 `x`-direction mixing ratio `m^x = (\rho m)^x / \rho^x`. -/
noncomputable def swift3DFluxMixX (subgrid : SubgridScheme)
    (ρ ρZ ρX m Fx Fz1 Sx Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerX subgrid ρ ρZ m Fx Fz1 Sx Sz dt V i j k / ρX i j k

/-- Stage-2 `y`-direction tracer mass `(\rho m)^y` driven by dry-mass flux `Fy`. -/
noncomputable def swift3DFluxTracerY (subgrid : SubgridScheme)
    (ρ ρZ m Fy Fz1 Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerZ subgrid ρ m Fz1 Sz dt V i j k -
    dt * divY3D (ffslFluxY3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fy Sy dt
      (fun p q r ↦ ρZ p q r * V p q r)) Sy V i j k

/-- Stage-2 `y`-direction mixing ratio `m^y = (\rho m)^y / \rho^y`. -/
noncomputable def swift3DFluxMixY (subgrid : SubgridScheme)
    (ρ ρZ ρY m Fy Fz1 Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerY subgrid ρ ρZ m Fy Fz1 Sy Sz dt V i j k / ρY i j k

/-- Stage-3 horizontal symmetric tracer mass `(\rho m)^{xy}`. -/
noncomputable def swift3DFluxTracerXY (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY m Fx Fy Fz1 Sx Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  (1 / 2) *
    (swift3DFluxTracerX subgrid ρ ρZ m Fx Fz1 Sx Sz dt V i j k -
      dt * divY3D (ffslFluxY3D subgrid (swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V)
        Fy Sy dt (fun p q r ↦ ρX p q r * V p q r)) Sy V i j k +
      swift3DFluxTracerY subgrid ρ ρZ m Fy Fz1 Sy Sz dt V i j k -
      dt * divX3D (ffslFluxX3D subgrid (swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V)
        Fx Sx dt (fun p q r ↦ ρY p q r * V p q r)) Sx V i j k)

/-- Stage-3 horizontal mixing ratio `m^{xy} = (\rho m)^{xy} / \rho^{xy}`. -/
noncomputable def swift3DFluxMixXY (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerXY subgrid ρ ρZ ρX ρY m Fx Fy Fz1 Sx Sy Sz dt V i j k / ρXY i j k

/-- Stage-4 full-step flux-driven tracer mass `(\rho m)^{n+1}`. -/
noncomputable def swift3DFluxTracerMassStep (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerXY subgrid ρ ρZ ρX ρY m Fx Fy Fz1 Sx Sy Sz dt V i j k -
    dt * divZ3D (ffslFluxZ3D subgrid
      (swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V) Fz2 Sz dt
      (fun p q r ↦ ρXY p q r * V p q r)) Sz V i j k

/-- Stage-4 full-step flux-driven tracer mixing ratio `m^{n+1} = (\rho m)^{n+1} / \rho^{n+1}`. -/
noncomputable def swift3DFluxTracerMixStep (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2 Sx Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  swift3DFluxTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k /
    ρNext i j k

@[simp, grind =] lemma swift3DFluxTracerZ_def (subgrid : SubgridScheme)
    (ρ m Fz1 Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxTracerZ subgrid ρ m Fz1 Sz dt V i j k =
      ρ i j k * m i j k -
        dt * divZ3D (ffslFluxZ3D subgrid m Fz1 Sz dt (fun p q r ↦ ρ p q r * V p q r))
          Sz V i j k := rfl

@[simp, grind =] lemma swift3DFluxMixZ_def (subgrid : SubgridScheme)
    (ρ ρZ m Fz1 Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V i j k =
      swift3DFluxTracerZ subgrid ρ m Fz1 Sz dt V i j k / ρZ i j k := rfl

@[simp, grind =] lemma swift3DFluxTracerX_def (subgrid : SubgridScheme)
    (ρ ρZ m Fx Fz1 Sx Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxTracerX subgrid ρ ρZ m Fx Fz1 Sx Sz dt V i j k =
      swift3DFluxTracerZ subgrid ρ m Fz1 Sz dt V i j k -
        dt * divX3D (ffslFluxX3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fx Sx dt
          (fun p q r ↦ ρZ p q r * V p q r)) Sx V i j k := rfl

@[simp, grind =] lemma swift3DFluxMixX_def (subgrid : SubgridScheme)
    (ρ ρZ ρX m Fx Fz1 Sx Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V i j k =
      swift3DFluxTracerX subgrid ρ ρZ m Fx Fz1 Sx Sz dt V i j k / ρX i j k := rfl

@[simp, grind =] lemma swift3DFluxTracerY_def (subgrid : SubgridScheme)
    (ρ ρZ m Fy Fz1 Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxTracerY subgrid ρ ρZ m Fy Fz1 Sy Sz dt V i j k =
      swift3DFluxTracerZ subgrid ρ m Fz1 Sz dt V i j k -
        dt * divY3D (ffslFluxY3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fy Sy dt
          (fun p q r ↦ ρZ p q r * V p q r)) Sy V i j k := rfl

@[simp, grind =] lemma swift3DFluxMixY_def (subgrid : SubgridScheme)
    (ρ ρZ ρY m Fy Fz1 Sy Sz : ℤ → ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V i j k =
      swift3DFluxTracerY subgrid ρ ρZ m Fy Fz1 Sy Sz dt V i j k / ρY i j k := rfl

@[simp, grind =] lemma swift3DFluxTracerXY_def (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY m Fx Fy Fz1 Sx Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxTracerXY subgrid ρ ρZ ρX ρY m Fx Fy Fz1 Sx Sy Sz dt V i j k =
      (1 / 2) *
        (swift3DFluxTracerX subgrid ρ ρZ m Fx Fz1 Sx Sz dt V i j k -
          dt * divY3D (ffslFluxY3D subgrid (swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V)
            Fy Sy dt (fun p q r ↦ ρX p q r * V p q r)) Sy V i j k +
          swift3DFluxTracerY subgrid ρ ρZ m Fy Fz1 Sy Sz dt V i j k -
          dt * divX3D (ffslFluxX3D subgrid (swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V)
            Fx Sx dt (fun p q r ↦ ρY p q r * V p q r)) Sx V i j k) := rfl

@[simp, grind =] lemma swift3DFluxMixXY_def (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V i j k =
      swift3DFluxTracerXY subgrid ρ ρZ ρX ρY m Fx Fy Fz1 Sx Sy Sz dt V i j k / ρXY i j k := rfl

@[simp, grind =] lemma swift3DFluxTracerMassStep_def (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
      swift3DFluxTracerXY subgrid ρ ρZ ρX ρY m Fx Fy Fz1 Sx Sy Sz dt V i j k -
        dt * divZ3D (ffslFluxZ3D subgrid
          (swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V) Fz2 Sz dt
          (fun p q r ↦ ρXY p q r * V p q r)) Sz V i j k := rfl

@[simp, grind =] lemma swift3DFluxTracerMixStep_def (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2 Sx Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    swift3DFluxTracerMixStep subgrid ρ ρZ ρX ρY ρXY ρNext m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
      swift3DFluxTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k /
        ρNext i j k := rfl

/-- Flux-divergence decomposition of `swift3DFluxTracerMassStep`. -/
lemma swift3DFluxTracerMassStep_eq_flux_div (subgrid : SubgridScheme)
    (ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz : ℤ → ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    let Gx : ℤ → ℤ → ℤ → ℝ := fun p q r ↦ (1 / 2) *
      (ffslFluxX3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fx Sx dt
        (fun a b c ↦ ρZ a b c * V a b c) p q r +
        ffslFluxX3D subgrid (swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V) Fx Sx dt
          (fun a b c ↦ ρY a b c * V a b c) p q r)
    let Gy : ℤ → ℤ → ℤ → ℝ := fun p q r ↦ (1 / 2) *
      (ffslFluxY3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fy Sy dt
        (fun a b c ↦ ρZ a b c * V a b c) p q r +
        ffslFluxY3D subgrid (swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V) Fy Sy dt
          (fun a b c ↦ ρX a b c * V a b c) p q r)
    let Gz : ℤ → ℤ → ℤ → ℝ := fun p q r ↦
      ffslFluxZ3D subgrid m Fz1 Sz dt (fun a b c ↦ ρ a b c * V a b c) p q r +
      ffslFluxZ3D subgrid (swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V)
        Fz2 Sz dt (fun a b c ↦ ρXY a b c * V a b c) p q r
    swift3DFluxTracerMassStep subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Fz2 Sx Sy Sz dt V i j k =
      ρ i j k * m i j k - dt * div3D Gx Gy Gz Sx Sy Sz V i j k := by
  intro Gx Gy Gz
  have hx : divX3D Gx Sx V i j k = (1 / 2) *
      (divX3D (ffslFluxX3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fx Sx dt
          (fun a b c ↦ ρZ a b c * V a b c)) Sx V i j k +
        divX3D (ffslFluxX3D subgrid (swift3DFluxMixY subgrid ρ ρZ ρY m Fy Fz1 Sy Sz dt V) Fx Sx dt
          (fun a b c ↦ ρY a b c * V a b c)) Sx V i j k) := by
    dsimp only [Gx]; rw [divX3D_smul, divX3D_add]
  have hy : divY3D Gy Sy V i j k = (1 / 2) *
      (divY3D (ffslFluxY3D subgrid (swift3DFluxMixZ subgrid ρ ρZ m Fz1 Sz dt V) Fy Sy dt
          (fun a b c ↦ ρZ a b c * V a b c)) Sy V i j k +
        divY3D (ffslFluxY3D subgrid (swift3DFluxMixX subgrid ρ ρZ ρX m Fx Fz1 Sx Sz dt V) Fy Sy dt
          (fun a b c ↦ ρX a b c * V a b c)) Sy V i j k) := by
    dsimp only [Gy]; rw [divY3D_smul, divY3D_add]
  have hz : divZ3D Gz Sz V i j k =
      divZ3D (ffslFluxZ3D subgrid m Fz1 Sz dt (fun a b c ↦ ρ a b c * V a b c)) Sz V i j k +
      divZ3D (ffslFluxZ3D subgrid
        (swift3DFluxMixXY subgrid ρ ρZ ρX ρY ρXY m Fx Fy Fz1 Sx Sy Sz dt V) Fz2 Sz dt
        (fun a b c ↦ ρXY a b c * V a b c)) Sz V i j k := by
    dsimp only [Gz]; rw [divZ3D_add]
  rw [swift3DFluxTracerMassStep_def, swift3DFluxTracerXY_def, swift3DFluxTracerX_def,
    swift3DFluxTracerY_def, swift3DFluxTracerZ_def, div3D_def, hx, hy, hz]; ring

end FluxTracerDefs3D

end Papers.arxiv_2405_20006
