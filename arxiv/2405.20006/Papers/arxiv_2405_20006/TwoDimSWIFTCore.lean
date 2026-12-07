module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas M. Bendall, James Kent, "SWIFT: A
   Monotonic, Flux-Form Semi-Lagrangian Tracer Transport Scheme for Flow with Large Courant
   Numbers", arXiv:2405.20006 (v3), https://arxiv.org/abs/2405.20006v3. Original paper (c) 2024
   Crown Copyright, Met Office, and the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized in Lean 4; no endorsement by the original authors or copyright holders is
   implied. See README.md.
-/

public import Papers.arxiv_2405_20006.OneDimFFSL

/-!
# Two-Dimensional Mesh Operators, COSMIC Splitting, and Core SWIFT Operators

This module formalizes the two-dimensional quadrilateral mesh operators, the two-dimensional COSMIC
transport splitting, and the two-dimensional SWIFT density, consistent tracer, and advective tracer
operators from Sections 2.3 and 3.1–3.3 of Bendall & Kent (`arXiv:2405.20006v3`), building directly
on `Papers.arxiv_2405_20006.OneDimFFSL`:

* **2D quadrilateral mesh operators** (`divX2D`, `divY2D`, `div2D`, `ffslFluxX2D`, `ffslFluxY2D`),
  doubly-periodic fields (`IsPeriodic2D`), uniform positivity (`IsUniformlyPositive2D`), global
  doubly-periodic conservation, and horizontal transpose covariance (`swap2D`).
* **Two-dimensional COSMIC splitting** (`advIncX2D`, `advIncY2D`, `cosmicInnerX2D`,
  `cosmicInnerY2D`, `cosmicDryFluxX2D`, `cosmicDryFluxY2D`, `cosmicDensityStep2D`,
  `cosmicTracerMassStep2D`, `cosmicTracerMixStep2D`) together with doubly-periodic mass
  conservation, horizontal symmetry, divergence-linearity, and tracer consistency.
* **Two-dimensional SWIFT operators** for density (`swiftInnerDensityX2D`, `swiftInnerDensityY2D`,
  `swiftSigmaX2D`, `swiftSigmaY2D`, `swiftAdvDensityX2D`, `swiftAdvDensityY2D`,
  `swiftDryFluxX2D`, `swiftDryFluxY2D`, `swiftIntermDensityX2D`, `swiftIntermDensityY2D`,
  `swiftDensityStep2D`), consistent conservative tracers (`swiftInnerTracerX2D`,
  `swiftInnerTracerY2D`, `swiftInnerMixX2D`, `swiftInnerMixY2D`, `swiftTracerMassStep2D`,
  `swiftTracerMixStep2D`), and advective tracers (`swiftAdvTracerNum2D`, `swiftSigmaNext2D`,
  `swiftAdvTracerStep2D`), including exact unit-density equivalence and the Erratum 3
  counterexample (`erratum3_printedEq50_counterexample`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `divX2D`, `divY2D`, `div2D`, `ffslFluxX2D`, `ffslFluxY2D`, `IsPeriodic2D`,
  `IsUniformlyPositive2D`, `swap2D`: 2D quadrilateral mesh operators, periodicity, positivity, and
  transpose symmetry.
* `cosmicDensityStep2D`, `cosmicTracerMassStep2D`, `cosmicTracerMixStep2D`: 2D COSMIC density and
  consistent tracer updates with conservation, symmetry, divergence-linearity, and consistency.
* `swiftDensityStep2D`, `swiftTracerMassStep2D`, `swiftTracerMixStep2D`, `swiftAdvTracerStep2D`,
  `swiftAdvTracerStep2D_eq_swiftTracerMixStep2D_one`: 2D SWIFT density, conservative tracer, and
  advective tracer updates and their unit-density equivalence.
* `printedEq50SigmaNext2D`, `erratum3_printedEq50_counterexample`: counterexample on unit-tracer
  preservation and unit-density equivalence for the printed denominator without `\Delta t`.

## Source correspondence

* Section 2.3 (`sec:cosmic`, `sec:cosmic_density`, `sec:advective_increment`,
  `sec:cosmic_tracer`): `advIncX2D`, `advIncY2D`, `cosmicInnerX2D`, `cosmicInnerY2D`,
  `cosmicDensityStep2D`, `cosmicTracerMassStep2D`, `cosmicTracerMixStep2D`.
* Section 3.1 (`sec:swift_density`): `swiftInnerDensityX2D`, `swiftInnerDensityY2D`,
  `swiftSigmaX2D`, `swiftSigmaY2D`, `swiftAdvDensityX2D`, `swiftAdvDensityY2D`,
  `swiftDensityStep2D`, `swiftDensityStep2D_eq_four_flux`, `swiftDensityStep2D_eq_div_dryFlux`.
* Section 3.2 (`sec:swift_tracer`): `swiftInnerTracerX2D`, `swiftInnerTracerY2D`,
  `swiftInnerMixX2D`, `swiftInnerMixY2D`, `swiftTracerMassStep2D`,
  `swiftTracerMassStep2D_eq_branch_avg`, `swiftTracerMixStep2D`.
* Section 3.3: `swiftAdvTracerNum2D`, `swiftSigmaNext2D`, `swiftAdvTracerStep2D`,
  `swiftAdvTracerStep2D_eq_swiftTracerMixStep2D_one`.

## Formalization Notes

* Section 3.3, Eq. (50) (`arXiv:2405.20006v3`): the update for `\sigma^{n+1}` in advective tracer
  SWIFT omits the time step `\Delta t` multiplying `\nabla_y \cdot \mathcal{F}^y(\sigma, u^y, V)`.
  `swiftSigmaNext2D` restores `\Delta t`, establishing exact unit-tracer preservation and exact
  equivalence with conservative tracer SWIFT at `\rho \equiv 1`
  (`swiftAdvTracerStep2D_eq_swiftTracerMixStep2D_one`), while
  `erratum3_printedEq50_counterexample` exhibits a smooth periodic positive-volume flow with
  `\Delta t = 2` where the printed denominator violates both properties.
-/

@[expose] public section

namespace Papers.arxiv_2405_20006

open Finset

/-! ## 1. 2D Quadrilateral Mesh Operators, Doubly-Periodic Conservation & Symmetry -/
section Mesh2D

/-- Discrete `x`-direction divergence on a 2D regular quadrilateral mesh, reusing `div1D` along
constant-`j` grid lines. -/
noncomputable def divX2D (Fx Sx V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  div1D (fun k ↦ Fx k j) (fun k ↦ Sx k j) (fun k ↦ V k j) i

@[simp, grind =]
lemma divX2D_def (Fx Sx V : ℤ → ℤ → ℝ) (i j : ℤ) :
    divX2D Fx Sx V i j = div1D (fun k ↦ Fx k j) (fun k ↦ Sx k j) (fun k ↦ V k j) i := rfl

/-- Discrete `y`-direction divergence on a 2D regular quadrilateral mesh, reusing `div1D` along
constant-`i` grid lines. -/
noncomputable def divY2D (Fy Sy V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  div1D (fun k ↦ Fy i k) (fun k ↦ Sy i k) (fun k ↦ V i k) j

@[simp, grind =]
lemma divY2D_def (Fy Sy V : ℤ → ℤ → ℝ) (i j : ℤ) :
    divY2D Fy Sy V i j = div1D (fun k ↦ Fy i k) (fun k ↦ Sy i k) (fun k ↦ V i k) j := rfl

/-- Total 2D discrete divergence `\nabla \cdot \mathbf{F} = \nabla_x \cdot F^x + \nabla_y \cdot F^y`
at cell `(i, j)`. -/
noncomputable def div2D (Fx Fy Sx Sy V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  divX2D Fx Sx V i j + divY2D Fy Sy V i j

@[simp, grind =]
lemma div2D_def (Fx Fy Sx Sy V : ℤ → ℤ → ℝ) (i j : ℤ) :
    div2D Fx Fy Sx Sy V i j = divX2D Fx Sx V i j + divY2D Fy Sy V i j := rfl

lemma divX2D_zero (Sx V : ℤ → ℤ → ℝ) (i j : ℤ) :
    divX2D (fun _ _ ↦ 0) Sx V i j = 0 := by
  rw [divX2D_def, div1D_zero]

lemma divY2D_zero (Sy V : ℤ → ℤ → ℝ) (i j : ℤ) :
    divY2D (fun _ _ ↦ 0) Sy V i j = 0 := by
  rw [divY2D_def, div1D_zero]

lemma divX2D_add (Fx Gx Sx V : ℤ → ℤ → ℝ) (i j : ℤ) :
    divX2D (fun k l ↦ Fx k l + Gx k l) Sx V i j =
      divX2D Fx Sx V i j + divX2D Gx Sx V i j := by
  rw [divX2D_def, divX2D_def, divX2D_def, div1D_add]

lemma divY2D_add (Fy Gy Sy V : ℤ → ℤ → ℝ) (i j : ℤ) :
    divY2D (fun k l ↦ Fy k l + Gy k l) Sy V i j =
      divY2D Fy Sy V i j + divY2D Gy Sy V i j := by
  rw [divY2D_def, divY2D_def, divY2D_def, div1D_add]

lemma divX2D_smul (c : ℝ) (Fx Sx V : ℤ → ℤ → ℝ) (i j : ℤ) :
    divX2D (fun k l ↦ c * Fx k l) Sx V i j = c * divX2D Fx Sx V i j := by
  rw [divX2D_def, divX2D_def, div1D_smul]

lemma divY2D_smul (c : ℝ) (Fy Sy V : ℤ → ℤ → ℝ) (i j : ℤ) :
    divY2D (fun k l ↦ c * Fy k l) Sy V i j = c * divY2D Fy Sy V i j := by
  rw [divY2D_def, divY2D_def, div1D_smul]

lemma divX2D_eq_of_eq {Fx Gx Sx V : ℤ → ℤ → ℝ} {i j : ℤ}
    (hi : Fx i j = Gx i j) (hp : Fx (i - 1) j = Gx (i - 1) j) :
    divX2D Fx Sx V i j = divX2D Gx Sx V i j :=
  div1D_congr hi hp rfl rfl rfl

lemma divY2D_eq_of_eq {Fy Gy Sy V : ℤ → ℤ → ℝ} {i j : ℤ}
    (hi : Fy i j = Gy i j) (hp : Fy i (j - 1) = Gy i (j - 1)) :
    divY2D Fy Sy V i j = divY2D Gy Sy V i j :=
  div1D_congr hi hp rfl rfl rfl

lemma divX2D_eq_smul {Fx ux Sx V : ℤ → ℤ → ℝ} {c : ℝ} {i j : ℤ}
    (hi : Fx i j = c * ux i j) (hp : Fx (i - 1) j = c * ux (i - 1) j) :
    divX2D Fx Sx V i j = c * divX2D ux Sx V i j := by
  rw [divX2D_def, div1D_congr (F₂ := fun k ↦ c * ux k j) hi hp rfl rfl rfl,
    div1D_smul, divX2D_def]

lemma divY2D_eq_smul {Fy uy Sy V : ℤ → ℤ → ℝ} {c : ℝ} {i j : ℤ}
    (hi : Fy i j = c * uy i j) (hp : Fy i (j - 1) = c * uy i (j - 1)) :
    divY2D Fy Sy V i j = c * divY2D uy Sy V i j := by
  rw [divY2D_def, div1D_congr (F₂ := fun l ↦ c * uy i l) hi hp rfl rfl rfl,
    div1D_smul, divY2D_def]

/-- One-dimensional FFSL flux operator applied in the `x`-direction along row `j`. -/
noncomputable def ffslFluxX2D (subgrid : SubgridScheme) (q ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  ffslFlux1D subgrid (fun k ↦ q k j) (fun k ↦ ux k j) (fun k ↦ Sx k j) dt (fun k ↦ V k j) i

@[simp, grind =]
lemma ffslFluxX2D_def (subgrid : SubgridScheme) (q ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    ffslFluxX2D subgrid q ux Sx dt V i j =
      ffslFlux1D subgrid (fun k ↦ q k j) (fun k ↦ ux k j) (fun k ↦ Sx k j)
        dt (fun k ↦ V k j) i := rfl

/-- One-dimensional FFSL flux operator applied in the `y`-direction along column `i`. -/
noncomputable def ffslFluxY2D (subgrid : SubgridScheme) (q uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  ffslFlux1D subgrid (fun k ↦ q i k) (fun k ↦ uy i k) (fun k ↦ Sy i k) dt (fun k ↦ V i k) j

@[simp, grind =]
lemma ffslFluxY2D_def (subgrid : SubgridScheme) (q uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    ffslFluxY2D subgrid q uy Sy dt V i j =
      ffslFlux1D subgrid (fun k ↦ q i k) (fun k ↦ uy i k) (fun k ↦ Sy i k)
        dt (fun k ↦ V i k) j := rfl

lemma ffslFluxX2D_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) (ux Sx : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ)
    (hV : IsUniformlyPositive (fun k ↦ V k j)) (hS : 0 < Sx i j) (hdt : 0 < dt) :
    ffslFluxX2D subgrid (fun _ _ ↦ K) ux Sx dt V i j = K * ux i j :=
  ffslFlux1D_const hconst K (fun k ↦ ux k j) (fun k ↦ Sx k j) dt (fun k ↦ V k j) i hV hS hdt

lemma ffslFluxY2D_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) (uy Sy : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ)
    (hV : IsUniformlyPositive (fun l ↦ V i l)) (hS : 0 < Sy i j) (hdt : 0 < dt) :
    ffslFluxY2D subgrid (fun _ _ ↦ K) uy Sy dt V i j = K * uy i j :=
  ffslFlux1D_const hconst K (fun l ↦ uy i l) (fun l ↦ Sy i l) dt (fun l ↦ V i l) j hV hS hdt

lemma ffslFluxX2D_linear {subgrid : SubgridScheme} (hlin : IsLinearSubgrid subgrid)
    (a b : ℝ) (q1 q2 ux Sx : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    ffslFluxX2D subgrid (fun k l ↦ a * q1 k l + b * q2 k l) ux Sx dt V i j =
      a * ffslFluxX2D subgrid q1 ux Sx dt V i j + b * ffslFluxX2D subgrid q2 ux Sx dt V i j :=
  ffslFlux1D_linear hlin a b (fun k ↦ q1 k j) (fun k ↦ q2 k j)
    (fun k ↦ ux k j) (fun k ↦ Sx k j) dt (fun k ↦ V k j) i

lemma ffslFluxY2D_linear {subgrid : SubgridScheme} (hlin : IsLinearSubgrid subgrid)
    (a b : ℝ) (q1 q2 uy Sy : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    ffslFluxY2D subgrid (fun k l ↦ a * q1 k l + b * q2 k l) uy Sy dt V i j =
      a * ffslFluxY2D subgrid q1 uy Sy dt V i j + b * ffslFluxY2D subgrid q2 uy Sy dt V i j :=
  ffslFlux1D_linear hlin a b (fun l ↦ q1 i l) (fun l ↦ q2 i l)
    (fun l ↦ uy i l) (fun l ↦ Sy i l) dt (fun l ↦ V i l) j

lemma ffslFlux1D_scale {K : ℝ} (hK : 0 < K) (subgrid : SubgridScheme)
    (q u S : ℤ → ℝ) (dt : ℝ) (V : ℤ → ℝ) (i : ℤ) :
    ffslFlux1D subgrid q (fun k ↦ K * u k) S dt (fun k ↦ K * V k) i =
      K * ffslFlux1D subgrid q u S dt V i := by
  have hu_iff : 0 ≤ K * u i ↔ 0 ≤ u i := mul_nonneg_iff_of_pos_left hK
  have hInt := intCourant_scale hK u S dt V i
  have hcFrac := fracCourant_scale hK u S dt V i
  rw [ffslFlux1D_def, ffslFlux1D_def, ffslIntFlux_def, ffslIntFlux_def,
    ffslFracFlux_def, ffslFracFlux_def]; dsimp only
  rw [hInt, hcFrac]
  by_cases hu : 0 ≤ u i
  · rw [ite_eq_left (hu_iff.mpr hu), ite_eq_left hu,
      ite_eq_left (hu_iff.mpr hu), ite_eq_left hu]
    have hsum : ∑ r ∈ Finset.range (intCourant u S dt V i).natAbs,
        q (i - (r : ℤ)) * (K * V (i - (r : ℤ))) =
        K * ∑ r ∈ Finset.range (intCourant u S dt V i).natAbs,
          q (i - (r : ℤ)) * V (i - (r : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    rw [hsum]; ring
  · rw [ite_eq_right (mt hu_iff.mp hu), ite_eq_right hu,
      ite_eq_right (mt hu_iff.mp hu), ite_eq_right hu]
    have hsum : ∑ r ∈ Finset.range (intCourant u S dt V i).natAbs,
        q (i + 1 + (r : ℤ)) * (K * V (i + 1 + (r : ℤ))) =
        K * ∑ r ∈ Finset.range (intCourant u S dt V i).natAbs,
          q (i + 1 + (r : ℤ)) * V (i + 1 + (r : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    rw [hsum]; ring

lemma ffslFluxX2D_scale {K : ℝ} (hK : 0 < K) (subgrid : SubgridScheme)
    (q ux Sx : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    ffslFluxX2D subgrid q (fun k l ↦ K * ux k l) Sx dt (fun k l ↦ K * V k l) i j =
      K * ffslFluxX2D subgrid q ux Sx dt V i j :=
  ffslFlux1D_scale hK subgrid (fun k ↦ q k j) (fun k ↦ ux k j)
    (fun k ↦ Sx k j) dt (fun k ↦ V k j) i

lemma ffslFluxY2D_scale {K : ℝ} (hK : 0 < K) (subgrid : SubgridScheme)
    (q uy Sy : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    ffslFluxY2D subgrid q (fun k l ↦ K * uy k l) Sy dt (fun k l ↦ K * V k l) i j =
      K * ffslFluxY2D subgrid q uy Sy dt V i j :=
  ffslFlux1D_scale hK subgrid (fun l ↦ q i l) (fun l ↦ uy i l)
    (fun l ↦ Sy i l) dt (fun l ↦ V i l) j

/-- Doubly-periodic 2D cell or staggered facet field with periods `(Nx, Ny)`. -/
def IsPeriodic2D (Nx Ny : ℕ) (f : ℤ → ℤ → ℝ) : Prop :=
  (∀ i j : ℤ, f (i + (Nx : ℤ)) j = f i j) ∧ (∀ i j : ℤ, f i (j + (Ny : ℤ)) = f i j)

@[simp, grind =]
lemma isPeriodic2D_def (Nx Ny : ℕ) (f : ℤ → ℤ → ℝ) :
    IsPeriodic2D Nx Ny f ↔
      (∀ i j : ℤ, f (i + (Nx : ℤ)) j = f i j) ∧
        (∀ i j : ℤ, f i (j + (Ny : ℤ)) = f i j) := Iff.rfl

lemma IsPeriodic2D.row {Nx Ny : ℕ} {f : ℤ → ℤ → ℝ} (hf : IsPeriodic2D Nx Ny f) (j : ℤ) :
    Function.Periodic (fun i ↦ f i j) (Nx : ℤ) :=
  fun i ↦ hf.1 i j

lemma IsPeriodic2D.col {Nx Ny : ℕ} {f : ℤ → ℤ → ℝ} (hf : IsPeriodic2D Nx Ny f) (i : ℤ) :
    Function.Periodic (fun j ↦ f i j) (Ny : ℤ) :=
  fun j ↦ hf.2 i j

lemma isPeriodic2D_const (Nx Ny : ℕ) (c : ℝ) : IsPeriodic2D Nx Ny (fun _ _ ↦ c) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

lemma IsPeriodic2D.add {Nx Ny : ℕ} {f g : ℤ → ℤ → ℝ}
    (hf : IsPeriodic2D Nx Ny f) (hg : IsPeriodic2D Nx Ny g) :
    IsPeriodic2D Nx Ny (fun i j ↦ f i j + g i j) :=
  ⟨fun i j ↦ by dsimp only; rw [hf.1 i j, hg.1 i j],
   fun i j ↦ by dsimp only; rw [hf.2 i j, hg.2 i j]⟩

lemma IsPeriodic2D.sub {Nx Ny : ℕ} {f g : ℤ → ℤ → ℝ}
    (hf : IsPeriodic2D Nx Ny f) (hg : IsPeriodic2D Nx Ny g) :
    IsPeriodic2D Nx Ny (fun i j ↦ f i j - g i j) :=
  ⟨fun i j ↦ by dsimp only; rw [hf.1 i j, hg.1 i j],
   fun i j ↦ by dsimp only; rw [hf.2 i j, hg.2 i j]⟩

lemma IsPeriodic2D.mul {Nx Ny : ℕ} {f g : ℤ → ℤ → ℝ}
    (hf : IsPeriodic2D Nx Ny f) (hg : IsPeriodic2D Nx Ny g) :
    IsPeriodic2D Nx Ny (fun i j ↦ f i j * g i j) :=
  ⟨fun i j ↦ by dsimp only; rw [hf.1 i j, hg.1 i j],
   fun i j ↦ by dsimp only; rw [hf.2 i j, hg.2 i j]⟩

lemma IsPeriodic2D.div {Nx Ny : ℕ} {f g : ℤ → ℤ → ℝ}
    (hf : IsPeriodic2D Nx Ny f) (hg : IsPeriodic2D Nx Ny g) :
    IsPeriodic2D Nx Ny (fun i j ↦ f i j / g i j) :=
  ⟨fun i j ↦ by dsimp only; rw [hf.1 i j, hg.1 i j],
   fun i j ↦ by dsimp only; rw [hf.2 i j, hg.2 i j]⟩

lemma IsPeriodic2D.smul {Nx Ny : ℕ} (c : ℝ) {f : ℤ → ℤ → ℝ} (hf : IsPeriodic2D Nx Ny f) :
    IsPeriodic2D Nx Ny (fun i j ↦ c * f i j) :=
  ⟨fun i j ↦ by dsimp only; rw [hf.1 i j],
   fun i j ↦ by dsimp only; rw [hf.2 i j]⟩

lemma IsPeriodic2D.divX2D {Nx Ny : ℕ} {Fx Sx V : ℤ → ℤ → ℝ}
    (hF : IsPeriodic2D Nx Ny Fx) (hS : IsPeriodic2D Nx Ny Sx) (hV : IsPeriodic2D Nx Ny V) :
    IsPeriodic2D Nx Ny (divX2D Fx Sx V) :=
  ⟨fun i j ↦ periodic_div1D (hF.row j) (hS.row j) (hV.row j) i,
   fun i j ↦ by
     simp only [divX2D_def]
     exact div1D_congr (hF.2 i j) (hF.2 (i - 1) j) (hS.2 i j) (hS.2 (i - 1) j) (hV.2 i j)⟩

lemma IsPeriodic2D.divY2D {Nx Ny : ℕ} {Fy Sy V : ℤ → ℤ → ℝ}
    (hF : IsPeriodic2D Nx Ny Fy) (hS : IsPeriodic2D Nx Ny Sy) (hV : IsPeriodic2D Nx Ny V) :
    IsPeriodic2D Nx Ny (divY2D Fy Sy V) :=
  ⟨fun i j ↦ by
     simp only [divY2D_def]
     exact div1D_congr (hF.1 i j) (hF.1 i (j - 1)) (hS.1 i j) (hS.1 i (j - 1)) (hV.1 i j),
   fun i j ↦ periodic_div1D (hF.col i) (hS.col i) (hV.col i) j⟩

lemma ffslFluxX2D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {Nx Ny : ℕ} {q ux Sx V : ℤ → ℤ → ℝ} (dt : ℝ)
    (hq : IsPeriodic2D Nx Ny q) (hu : IsPeriodic2D Nx Ny ux)
    (hS : IsPeriodic2D Nx Ny Sx) (hV : IsPeriodic2D Nx Ny V) :
    IsPeriodic2D Nx Ny (ffslFluxX2D subgrid q ux Sx dt V) := by
  refine ⟨fun i j ↦ ffslFlux1D_periodic hsh (hq.row j) (hu.row j) (hS.row j) (hV.row j) i,
    fun i j ↦ ?_⟩
  simp only [ffslFluxX2D_def]
  rw [funext fun k ↦ hq.2 k j, funext fun k ↦ hu.2 k j,
    funext fun k ↦ hS.2 k j, funext fun k ↦ hV.2 k j]

lemma ffslFluxY2D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {Nx Ny : ℕ} {q uy Sy V : ℤ → ℤ → ℝ} (dt : ℝ)
    (hq : IsPeriodic2D Nx Ny q) (hu : IsPeriodic2D Nx Ny uy)
    (hS : IsPeriodic2D Nx Ny Sy) (hV : IsPeriodic2D Nx Ny V) :
    IsPeriodic2D Nx Ny (ffslFluxY2D subgrid q uy Sy dt V) := by
  refine ⟨fun i j ↦ ?_,
    fun i j ↦ ffslFlux1D_periodic hsh (hq.col i) (hu.col i) (hS.col i) (hV.col i) j⟩
  simp only [ffslFluxY2D_def]
  rw [funext fun k ↦ hq.1 i k, funext fun k ↦ hu.1 i k,
    funext fun k ↦ hS.1 i k, funext fun k ↦ hV.1 i k]

/-- Uniform positivity of a 2D cell volume or dry-mass field across the infinite 2D mesh. -/
def IsUniformlyPositive2D (V : ℤ → ℤ → ℝ) : Prop :=
  ∃ vMin : ℝ, 0 < vMin ∧ ∀ i j : ℤ, vMin ≤ V i j

@[simp, grind =]
lemma isUniformlyPositive2D_def (V : ℤ → ℤ → ℝ) :
    IsUniformlyPositive2D V ↔ ∃ vMin : ℝ, 0 < vMin ∧ ∀ i j : ℤ, vMin ≤ V i j := Iff.rfl

lemma IsUniformlyPositive2D.pos {V : ℤ → ℤ → ℝ} (hV : IsUniformlyPositive2D V) (i j : ℤ) :
    0 < V i j := by
  rcases hV with ⟨vMin, hv, hle⟩; exact lt_of_lt_of_le hv (hle i j)

lemma IsUniformlyPositive2D.ne_zero {V : ℤ → ℤ → ℝ} (hV : IsUniformlyPositive2D V) (i j : ℤ) :
    V i j ≠ 0 := (hV.pos i j).ne'

lemma IsUniformlyPositive2D.row {V : ℤ → ℤ → ℝ} (hV : IsUniformlyPositive2D V) (j : ℤ) :
    IsUniformlyPositive (fun i ↦ V i j) := by
  rcases hV with ⟨vMin, hv, hle⟩
  rw [isUniformlyPositive_def]
  exact ⟨vMin, hv, fun i ↦ hle i j⟩

lemma IsUniformlyPositive2D.col {V : ℤ → ℤ → ℝ} (hV : IsUniformlyPositive2D V) (i : ℤ) :
    IsUniformlyPositive (fun j ↦ V i j) := by
  rcases hV with ⟨vMin, hv, hle⟩
  rw [isUniformlyPositive_def]
  exact ⟨vMin, hv, fun j ↦ hle i j⟩

lemma isUniformlyPositive2D_const {c : ℝ} (hc : 0 < c) :
    IsUniformlyPositive2D (fun _ _ ↦ c) :=
  ⟨c, hc, fun _ _ ↦ le_rfl⟩

lemma IsUniformlyPositive2D.mul {V W : ℤ → ℤ → ℝ}
    (hV : IsUniformlyPositive2D V) (hW : IsUniformlyPositive2D W) :
    IsUniformlyPositive2D (fun i j ↦ V i j * W i j) := by
  rcases hV with ⟨vMin, hv, hVle⟩; rcases hW with ⟨wMin, hw, hWle⟩
  exact ⟨vMin * wMin, mul_pos hv hw, fun i j ↦
    mul_le_mul (hVle i j) (hWle i j) hw.le (lt_of_lt_of_le hv (hVle i j)).le⟩

private lemma apply_emod_of_periodic {N : ℕ} {f : ℤ → ℝ}
    (hf : Function.Periodic f (N : ℤ)) (i : ℤ) : f (i % (N : ℤ)) = f i := by
  have hdiv : i % (N : ℤ) + (i / (N : ℤ)) * (N : ℤ) = i := by
    linarith [Int.emod_add_mul_ediv i (N : ℤ)]
  simpa [Int.cast_id, hdiv] using (hf.int_mul (i / (N : ℤ)) (i % (N : ℤ))).symm

/-- Any pointwise-positive doubly-periodic 2D field on a nonempty period cell is uniformly
positive across `ℤ × ℤ`. -/
lemma isUniformlyPositive2D_of_periodic {Nx Ny : ℕ} {V : ℤ → ℤ → ℝ}
    (hNx : 0 < Nx) (hNy : 0 < Ny) (hper : IsPeriodic2D Nx Ny V)
    (hpos : ∀ i j : ℤ, 0 < V i j) : IsUniformlyPositive2D V := by
  classical
  let dom := Finset.Ico (0 : ℤ) (Nx : ℤ) ×ˢ Finset.Ico (0 : ℤ) (Ny : ℤ)
  have hNxZ : (0 : ℤ) < (Nx : ℤ) := by exact_mod_cast hNx
  have hNyZ : (0 : ℤ) < (Ny : ℤ) := by exact_mod_cast hNy
  have hne : dom.Nonempty :=
    ⟨((0 : ℤ), (0 : ℤ)), Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_rfl, hNxZ⟩, Finset.mem_Ico.mpr ⟨le_rfl, hNyZ⟩⟩⟩
  let vMin := dom.inf' hne (fun p ↦ V p.1 p.2)
  obtain ⟨p0, _, hp0⟩ := Finset.exists_mem_eq_inf' hne (fun p ↦ V p.1 p.2)
  refine ⟨vMin, by dsimp only [vMin]; rw [hp0]; exact hpos p0.1 p0.2, fun i j ↦ ?_⟩
  have hmem : (i % (Nx : ℤ), j % (Ny : ℤ)) ∈ dom :=
    Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg i hNxZ.ne', Int.emod_lt_of_pos i hNxZ⟩,
       Finset.mem_Ico.mpr ⟨Int.emod_nonneg j hNyZ.ne', Int.emod_lt_of_pos j hNyZ⟩⟩
  rw [← apply_emod_of_periodic (hper.row j) i,
    ← apply_emod_of_periodic (hper.col (i % (Nx : ℤ))) j]
  exact Finset.inf'_le (fun p : ℤ × ℤ ↦ V p.1 p.2) hmem

/-- Doubly-periodic vanishing of the volume-weighted `x`-divergence over `[0, Nx) × [0, Ny)`. -/
theorem sum_mul_divX2D_eq_zero {Fx Sx V : ℤ → ℤ → ℝ} {Nx Ny : ℕ} (hNx : 0 < Nx)
    (hFx : ∀ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), Function.Periodic (fun i ↦ Fx i j) (Nx : ℤ))
    (hSx : ∀ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), Function.Periodic (fun i ↦ Sx i j) (Nx : ℤ))
    (hV : ∀ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j ≠ 0) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
      ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j * divX2D Fx Sx V i j = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  simp only [divX2D_def]
  exact sum_Ico_mul_div1D_eq_zero hNx (hFx j hj) (hSx j hj) (fun i hi ↦ hV i hi j hj)

/-- Doubly-periodic vanishing of the volume-weighted `y`-divergence over `[0, Nx) × [0, Ny)`. -/
theorem sum_mul_divY2D_eq_zero {Fy Sy V : ℤ → ℤ → ℝ} {Nx Ny : ℕ} (hNy : 0 < Ny)
    (hFy : ∀ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), Function.Periodic (fun j ↦ Fy i j) (Ny : ℤ))
    (hSy : ∀ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), Function.Periodic (fun j ↦ Sy i j) (Ny : ℤ))
    (hV : ∀ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j ≠ 0) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
      ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j * divY2D Fy Sy V i j = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  simp only [divY2D_def]
  exact sum_Ico_mul_div1D_eq_zero hNy (hFy i hi) (hSy i hi) (fun j hj ↦ hV i hi j hj)

lemma sum_mul_sub_div2D_periodic {q Fx Fy Sx Sy V : ℤ → ℤ → ℝ} (dt : ℝ)
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (hFx : IsPeriodic2D Nx Ny Fx) (hFy : IsPeriodic2D Nx Ny Fy)
    (hSx : IsPeriodic2D Nx Ny Sx) (hSy : IsPeriodic2D Nx Ny Sy)
    (hVne : ∀ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j ≠ 0) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
      ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ),
        V i j * (q i j - dt * divX2D Fx Sx V i j - dt * divY2D Fy Sy V i j) =
      ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
        ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j * q i j := by
  have hsum : ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
      ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ),
        V i j * (q i j - dt * divX2D Fx Sx V i j - dt * divY2D Fy Sy V i j) =
      (∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j * q i j) -
      dt * (∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ),
        V i j * divX2D Fx Sx V i j) -
      dt * (∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ),
        V i j * divY2D Fy Sy V i j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hsum, sum_mul_divX2D_eq_zero hNx (fun j _ ↦ hFx.row j) (fun j _ ↦ hSx.row j) hVne,
    sum_mul_divY2D_eq_zero hNy (fun i _ ↦ hFy.col i) (fun i _ ↦ hSy.col i) hVne]
  ring

/-- Horizontal transpose operator exchanging the `x` and `y` mesh indices `(i, j) ↦ (j, i)`. -/
def swap2D (q : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ := q j i

@[simp, grind =]
lemma swap2D_apply (q : ℤ → ℤ → ℝ) (i j : ℤ) : swap2D q i j = q j i := rfl

@[simp, grind =]
lemma swap2D_swap2D (q : ℤ → ℤ → ℝ) : swap2D (swap2D q) = q := rfl

lemma divX2D_swap2D (Fy Sy V : ℤ → ℤ → ℝ) (i j : ℤ) :
    divX2D (swap2D Fy) (swap2D Sy) (swap2D V) i j = divY2D Fy Sy V j i := rfl

lemma divY2D_swap2D (Fx Sx V : ℤ → ℤ → ℝ) (i j : ℤ) :
    divY2D (swap2D Fx) (swap2D Sx) (swap2D V) i j = divX2D Fx Sx V j i := rfl

lemma div2D_swap2D (Fx Fy Sx Sy V : ℤ → ℤ → ℝ) (i j : ℤ) :
    div2D (swap2D Fy) (swap2D Fx) (swap2D Sy) (swap2D Sx) (swap2D V) i j =
      div2D Fx Fy Sx Sy V j i := by
  rw [div2D_def, divX2D_swap2D, divY2D_swap2D, div2D_def, add_comm]

lemma ffslFluxX2D_swap2D (subgrid : SubgridScheme) (q uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    ffslFluxX2D subgrid (swap2D q) (swap2D uy) (swap2D Sy) dt (swap2D V) i j =
      ffslFluxY2D subgrid q uy Sy dt V j i := rfl

lemma ffslFluxY2D_swap2D (subgrid : SubgridScheme) (q ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    ffslFluxY2D subgrid (swap2D q) (swap2D ux) (swap2D Sx) dt (swap2D V) i j =
      ffslFluxX2D subgrid q ux Sx dt V j i := rfl

end Mesh2D

/-! ## 2. Section 2.3: Two-Dimensional COSMIC Splitting -/
section Cosmic2D

/-- Advective increment `\Delta t \mathcal{A}^x(q, u^x)` in the `x`-direction. -/
noncomputable def advIncX2D (subgrid : SubgridScheme) (q ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  advectiveIncrement1D subgrid (fun k ↦ q k j) (fun k ↦ ux k j) (fun k ↦ Sx k j)
    dt (fun k ↦ V k j) i

@[simp, grind =]
lemma advIncX2D_def (subgrid : SubgridScheme) (q ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    advIncX2D subgrid q ux Sx dt V i j =
      advectiveIncrement1D subgrid (fun k ↦ q k j) (fun k ↦ ux k j) (fun k ↦ Sx k j)
        dt (fun k ↦ V k j) i := rfl

/-- Advective increment `\Delta t \mathcal{A}^y(q, u^y)` in the `y`-direction. -/
noncomputable def advIncY2D (subgrid : SubgridScheme) (q uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  advectiveIncrement1D subgrid (fun k ↦ q i k) (fun k ↦ uy i k) (fun k ↦ Sy i k)
    dt (fun k ↦ V i k) j

@[simp, grind =]
lemma advIncY2D_def (subgrid : SubgridScheme) (q uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    advIncY2D subgrid q uy Sy dt V i j =
      advectiveIncrement1D subgrid (fun k ↦ q i k) (fun k ↦ uy i k) (fun k ↦ Sy i k)
        dt (fun k ↦ V i k) j := rfl

/-- Inner `x`-direction advective half-step `q_A^{x/2} = q - \frac{1}{2}\Delta t \mathcal{A}^x`
in the COSMIC splitting. -/
noncomputable def cosmicInnerX2D (subgrid : SubgridScheme) (q ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  q i j - (1 / 2 : ℝ) * advIncX2D subgrid q ux Sx dt V i j

@[simp, grind =]
lemma cosmicInnerX2D_def (subgrid : SubgridScheme) (q ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicInnerX2D subgrid q ux Sx dt V i j =
      q i j - (1 / 2 : ℝ) * advIncX2D subgrid q ux Sx dt V i j := rfl

/-- Inner `y`-direction advective half-step `q_A^{y/2} = q - \frac{1}{2}\Delta t \mathcal{A}^y`
in the COSMIC splitting. -/
noncomputable def cosmicInnerY2D (subgrid : SubgridScheme) (q uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  q i j - (1 / 2 : ℝ) * advIncY2D subgrid q uy Sy dt V i j

@[simp, grind =]
lemma cosmicInnerY2D_def (subgrid : SubgridScheme) (q uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicInnerY2D subgrid q uy Sy dt V i j =
      q i j - (1 / 2 : ℝ) * advIncY2D subgrid q uy Sy dt V i j := rfl

/-- Outer `x`-direction dry mass flux `\mathcal{F}^x(\rho_A^{y/2}, u^x, V)` in 2D COSMIC. -/
noncomputable def cosmicDryFluxX2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  ffslFluxX2D subgrid (cosmicInnerY2D subgrid ρ uy Sy dt V) ux Sx dt V i j

@[simp, grind =]
lemma cosmicDryFluxX2D_def (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicDryFluxX2D subgrid ρ ux uy Sx Sy dt V i j =
      ffslFluxX2D subgrid (cosmicInnerY2D subgrid ρ uy Sy dt V) ux Sx dt V i j := rfl

/-- Outer `y`-direction dry mass flux `\mathcal{F}^y(\rho_A^{x/2}, u^y, V)` in 2D COSMIC. -/
noncomputable def cosmicDryFluxY2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  ffslFluxY2D subgrid (cosmicInnerX2D subgrid ρ ux Sx dt V) uy Sy dt V i j

@[simp, grind =]
lemma cosmicDryFluxY2D_def (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicDryFluxY2D subgrid ρ ux uy Sx Sy dt V i j =
      ffslFluxY2D subgrid (cosmicInnerX2D subgrid ρ ux Sx dt V) uy Sy dt V i j := rfl

/-- Two-dimensional COSMIC density transport step `\rho^{n+1}`. -/
noncomputable def cosmicDensityStep2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  ρ i j - dt * divX2D (cosmicDryFluxX2D subgrid ρ ux uy Sx Sy dt V) Sx V i j -
    dt * divY2D (cosmicDryFluxY2D subgrid ρ ux uy Sx Sy dt V) Sy V i j

@[simp, grind =]
lemma cosmicDensityStep2D_def (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicDensityStep2D subgrid ρ ux uy Sx Sy dt V i j =
      ρ i j - dt * divX2D (cosmicDryFluxX2D subgrid ρ ux uy Sx Sy dt V) Sx V i j -
        dt * divY2D (cosmicDryFluxY2D subgrid ρ ux uy Sx Sy dt V) Sy V i j := rfl

/-- Consistent two-dimensional COSMIC tracer mass step `(\rho m)^{n+1}` reusing the COSMIC dry
mass fluxes `F^x, F^y` and cell dry mass `\rho^n V`. -/
noncomputable def cosmicTracerMassStep2D (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  let Fx := cosmicDryFluxX2D subgrid ρ ux uy Sx Sy dt V
  let Fy := cosmicDryFluxY2D subgrid ρ ux uy Sx Sy dt V
  let M := fun k l ↦ ρ k l * V k l
  ρ i j * m i j -
    dt * divX2D (ffslFluxX2D subgrid (cosmicInnerY2D subgrid m uy Sy dt V) Fx Sx dt M) Sx V i j -
    dt * divY2D (ffslFluxY2D subgrid (cosmicInnerX2D subgrid m ux Sx dt V) Fy Sy dt M) Sy V i j

@[simp, grind =]
lemma cosmicTracerMassStep2D_def (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V i j =
      let Fx := cosmicDryFluxX2D subgrid ρ ux uy Sx Sy dt V
      let Fy := cosmicDryFluxY2D subgrid ρ ux uy Sx Sy dt V
      let M := fun k l ↦ ρ k l * V k l
      ρ i j * m i j -
        dt * divX2D
          (ffslFluxX2D subgrid (cosmicInnerY2D subgrid m uy Sy dt V) Fx Sx dt M) Sx V i j -
        dt * divY2D
          (ffslFluxY2D subgrid (cosmicInnerX2D subgrid m ux Sx dt V) Fy Sy dt M) Sy V i j := rfl

/-- Consistent two-dimensional COSMIC tracer mixing-ratio update
`m^{n+1} = (\rho m)^{n+1} / \rho^{n+1}`. -/
noncomputable def cosmicTracerMixStep2D (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  cosmicTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V i j /
    cosmicDensityStep2D subgrid ρ ux uy Sx Sy dt V i j

@[simp, grind =]
lemma cosmicTracerMixStep2D_def (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicTracerMixStep2D subgrid ρ m ux uy Sx Sy dt V i j =
      cosmicTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V i j /
        cosmicDensityStep2D subgrid ρ ux uy Sx Sy dt V i j := rfl

lemma advIncX2D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {Nx Ny : ℕ} {q ux Sx V : ℤ → ℤ → ℝ} (dt : ℝ)
    (hq : IsPeriodic2D Nx Ny q) (hu : IsPeriodic2D Nx Ny ux)
    (hS : IsPeriodic2D Nx Ny Sx) (hV : IsPeriodic2D Nx Ny V) :
    IsPeriodic2D Nx Ny (advIncX2D subgrid q ux Sx dt V) := by
  have hFq := ffslFluxX2D_periodic hsh dt hq hu hS hV
  have hF1 := ffslFluxX2D_periodic hsh dt (isPeriodic2D_const Nx Ny 1) hu hS hV
  have hnum := hq.sub ((hFq.divX2D hS hV).smul dt)
  have hden := (isPeriodic2D_const Nx Ny 1).sub ((hF1.divX2D hS hV).smul dt)
  have heq : advIncX2D subgrid q ux Sx dt V =
      fun i j ↦ q i j -
        (q i j - dt * divX2D (ffslFluxX2D subgrid q ux Sx dt V) Sx V i j) /
          (1 - dt * divX2D (ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V) Sx V i j) := by
    ext i j; rw [advIncX2D_def, advectiveIncrement1D_def]; rfl
  rw [heq]; exact hq.sub (hnum.div hden)

lemma advIncY2D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {Nx Ny : ℕ} {q uy Sy V : ℤ → ℤ → ℝ} (dt : ℝ)
    (hq : IsPeriodic2D Nx Ny q) (hu : IsPeriodic2D Nx Ny uy)
    (hS : IsPeriodic2D Nx Ny Sy) (hV : IsPeriodic2D Nx Ny V) :
    IsPeriodic2D Nx Ny (advIncY2D subgrid q uy Sy dt V) := by
  have hFq := ffslFluxY2D_periodic hsh dt hq hu hS hV
  have hF1 := ffslFluxY2D_periodic hsh dt (isPeriodic2D_const Nx Ny 1) hu hS hV
  have hnum := hq.sub ((hFq.divY2D hS hV).smul dt)
  have hden := (isPeriodic2D_const Nx Ny 1).sub ((hF1.divY2D hS hV).smul dt)
  have heq : advIncY2D subgrid q uy Sy dt V =
      fun i j ↦ q i j -
        (q i j - dt * divY2D (ffslFluxY2D subgrid q uy Sy dt V) Sy V i j) /
          (1 - dt * divY2D (ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V) Sy V i j) := by
    ext i j; rw [advIncY2D_def, advectiveIncrement1D_def]; rfl
  rw [heq]; exact hq.sub (hnum.div hden)

lemma cosmicInnerX2D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {Nx Ny : ℕ} {q ux Sx V : ℤ → ℤ → ℝ} (dt : ℝ)
    (hq : IsPeriodic2D Nx Ny q) (hu : IsPeriodic2D Nx Ny ux)
    (hS : IsPeriodic2D Nx Ny Sx) (hV : IsPeriodic2D Nx Ny V) :
    IsPeriodic2D Nx Ny (cosmicInnerX2D subgrid q ux Sx dt V) :=
  hq.sub ((advIncX2D_periodic hsh dt hq hu hS hV).smul (1 / 2 : ℝ))

lemma cosmicInnerY2D_periodic {subgrid : SubgridScheme} (hsh : IsShiftEquivariantSubgrid subgrid)
    {Nx Ny : ℕ} {q uy Sy V : ℤ → ℤ → ℝ} (dt : ℝ)
    (hq : IsPeriodic2D Nx Ny q) (hu : IsPeriodic2D Nx Ny uy)
    (hS : IsPeriodic2D Nx Ny Sy) (hV : IsPeriodic2D Nx Ny V) :
    IsPeriodic2D Nx Ny (cosmicInnerY2D subgrid q uy Sy dt V) :=
  hq.sub ((advIncY2D_periodic hsh dt hq hu hS hV).smul (1 / 2 : ℝ))

/-- Doubly-periodic dry mass conservation of 2D COSMIC density transport. -/
theorem cosmicDensityStep2D_conservation_periodic {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid) {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (hρ : IsPeriodic2D Nx Ny ρ) (hux : IsPeriodic2D Nx Ny ux) (huy : IsPeriodic2D Nx Ny uy)
    (hSx : IsPeriodic2D Nx Ny Sx) (hSy : IsPeriodic2D Nx Ny Sy) (hV : IsPeriodic2D Nx Ny V)
    (hVne : ∀ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j ≠ 0) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
      ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ),
        V i j * cosmicDensityStep2D subgrid ρ ux uy Sx Sy dt V i j =
      ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
        ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j * ρ i j :=
  sum_mul_sub_div2D_periodic dt hNx hNy
    (ffslFluxX2D_periodic hsh dt (cosmicInnerY2D_periodic hsh dt hρ huy hSy hV) hux hSx hV)
    (ffslFluxY2D_periodic hsh dt (cosmicInnerX2D_periodic hsh dt hρ hux hSx hV) huy hSy hV)
    hSx hSy hVne

/-- Doubly-periodic tracer mass conservation of consistent 2D COSMIC tracer transport. -/
theorem cosmicTracerMassStep2D_conservation_periodic {subgrid : SubgridScheme}
    (hsh : IsShiftEquivariantSubgrid subgrid) {ρ m ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    {Nx Ny : ℕ} (hNx : 0 < Nx) (hNy : 0 < Ny)
    (hρ : IsPeriodic2D Nx Ny ρ) (hm : IsPeriodic2D Nx Ny m)
    (hux : IsPeriodic2D Nx Ny ux) (huy : IsPeriodic2D Nx Ny uy)
    (hSx : IsPeriodic2D Nx Ny Sx) (hSy : IsPeriodic2D Nx Ny Sy) (hV : IsPeriodic2D Nx Ny V)
    (hVne : ∀ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ), ∀ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j ≠ 0) :
    ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
      ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ),
        V i j * cosmicTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V i j =
      ∑ i ∈ Finset.Ico (0 : ℤ) (Nx : ℤ),
        ∑ j ∈ Finset.Ico (0 : ℤ) (Ny : ℤ), V i j * (ρ i j * m i j) := by
  have hFx := ffslFluxX2D_periodic hsh dt (cosmicInnerY2D_periodic hsh dt hρ huy hSy hV) hux hSx hV
  have hFy := ffslFluxY2D_periodic hsh dt (cosmicInnerX2D_periodic hsh dt hρ hux hSx hV) huy hSy hV
  exact sum_mul_sub_div2D_periodic dt hNx hNy
    (ffslFluxX2D_periodic hsh dt (cosmicInnerY2D_periodic hsh dt hm huy hSy hV) hFx hSx
      (hρ.mul hV))
    (ffslFluxY2D_periodic hsh dt (cosmicInnerX2D_periodic hsh dt hm hux hSx hV) hFy hSy
      (hρ.mul hV))
    hSx hSy hVne

/-- Horizontal `x ↔ y` symmetry of 2D COSMIC density transport. -/
theorem cosmicDensityStep2D_swap2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicDensityStep2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
        (swap2D Sy) (swap2D Sx) dt (swap2D V) i j =
      cosmicDensityStep2D subgrid ρ ux uy Sx Sy dt V j i := by
  have hFx : cosmicDryFluxX2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
      (swap2D Sy) (swap2D Sx) dt (swap2D V) =
      swap2D (cosmicDryFluxY2D subgrid ρ ux uy Sx Sy dt V) := rfl
  have hFy : cosmicDryFluxY2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
      (swap2D Sy) (swap2D Sx) dt (swap2D V) =
      swap2D (cosmicDryFluxX2D subgrid ρ ux uy Sx Sy dt V) := rfl
  rw [cosmicDensityStep2D_def, hFx, hFy, divX2D_swap2D, divY2D_swap2D,
    cosmicDensityStep2D_def, swap2D_apply]
  ring

/-- Horizontal `x ↔ y` symmetry of 2D COSMIC consistent tracer mixing-ratio transport. -/
theorem cosmicTracerMixStep2D_swap2D (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    cosmicTracerMixStep2D subgrid (swap2D ρ) (swap2D m) (swap2D uy) (swap2D ux)
        (swap2D Sy) (swap2D Sx) dt (swap2D V) i j =
      cosmicTracerMixStep2D subgrid ρ m ux uy Sx Sy dt V j i := by
  have hMass : cosmicTracerMassStep2D subgrid (swap2D ρ) (swap2D m) (swap2D uy) (swap2D ux)
      (swap2D Sy) (swap2D Sx) dt (swap2D V) i j =
      cosmicTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V j i := by
    rw [cosmicTracerMassStep2D_def, cosmicTracerMassStep2D_def]; dsimp only
    have hQx : ffslFluxX2D subgrid
        (cosmicInnerY2D subgrid (swap2D m) (swap2D ux) (swap2D Sx) dt (swap2D V))
        (cosmicDryFluxX2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
          (swap2D Sy) (swap2D Sx) dt (swap2D V))
        (swap2D Sy) dt (fun k l ↦ swap2D ρ k l * swap2D V k l) =
        swap2D (ffslFluxY2D subgrid (cosmicInnerX2D subgrid m ux Sx dt V)
          (cosmicDryFluxY2D subgrid ρ ux uy Sx Sy dt V) Sy dt (fun k l ↦ ρ k l * V k l)) := rfl
    have hQy : ffslFluxY2D subgrid
        (cosmicInnerX2D subgrid (swap2D m) (swap2D uy) (swap2D Sy) dt (swap2D V))
        (cosmicDryFluxY2D subgrid (swap2D ρ) (swap2D uy) (swap2D ux)
          (swap2D Sy) (swap2D Sx) dt (swap2D V))
        (swap2D Sx) dt (fun k l ↦ swap2D ρ k l * swap2D V k l) =
        swap2D (ffslFluxX2D subgrid (cosmicInnerY2D subgrid m uy Sy dt V)
          (cosmicDryFluxX2D subgrid ρ ux uy Sx Sy dt V) Sx dt (fun k l ↦ ρ k l * V k l)) := rfl
    rw [hQx, hQy, divX2D_swap2D, divY2D_swap2D, swap2D_apply, swap2D_apply]; ring
  rw [cosmicTracerMixStep2D_def, cosmicTracerMixStep2D_def, hMass, cosmicDensityStep2D_swap2D]

lemma cosmicInnerX2D_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) {ux Sx V : ℤ → ℤ → ℝ} {dt : ℝ} (i j : ℤ)
    (hV : IsUniformlyPositive (fun k ↦ V k j)) (hSx : ∀ k : ℤ, 0 < Sx k j) (hdt : 0 < dt)
    (hne : 1 - dt * divX2D ux Sx V i j ≠ 0) :
    cosmicInnerX2D subgrid (fun _ _ ↦ K) ux Sx dt V i j = K := by
  rw [cosmicInnerX2D_def, advIncX2D_def,
    advectiveIncrement1D_const hconst K i hV hSx hdt (by simpa [divX2D_def] using hne)]
  ring

lemma cosmicInnerY2D_const {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (K : ℝ) {uy Sy V : ℤ → ℤ → ℝ} {dt : ℝ} (i j : ℤ)
    (hV : IsUniformlyPositive (fun k ↦ V i k)) (hSy : ∀ k : ℤ, 0 < Sy i k) (hdt : 0 < dt)
    (hne : 1 - dt * divY2D uy Sy V i j ≠ 0) :
    cosmicInnerY2D subgrid (fun _ _ ↦ K) uy Sy dt V i j = K := by
  rw [cosmicInnerY2D_def, advIncY2D_def,
    advectiveIncrement1D_const hconst K j hV hSy hdt (by simpa [divY2D_def] using hne)]
  ring

/-- Divergence-linearity of 2D COSMIC density transport: on a spatially constant initial density
`\rho \equiv K`, `\rho^{n+1} = K (1 - \Delta t \nabla \cdot \mathbf{u})`. -/
theorem cosmicDensityStep2D_divergence_linear {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hV : IsUniformlyPositive2D V)
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hneX : ∀ l : ℤ, 1 - dt * divX2D ux Sx V i l ≠ 0)
    (hneY : ∀ k : ℤ, 1 - dt * divY2D uy Sy V k j ≠ 0) :
    cosmicDensityStep2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V i j =
      K * (1 - dt * div2D ux uy Sx Sy V i j) := by
  have hInY : (fun k ↦ cosmicInnerY2D subgrid (fun _ _ ↦ K) uy Sy dt V k j) = fun _ ↦ K :=
    funext fun k ↦ cosmicInnerY2D_const hconst K k j (hV.col k) (fun l ↦ hSy k l) hdt (hneY k)
  have hInX : (fun l ↦ cosmicInnerX2D subgrid (fun _ _ ↦ K) ux Sx dt V i l) = fun _ ↦ K :=
    funext fun l ↦ cosmicInnerX2D_const hconst K i l (hV.row l) (fun k ↦ hSx k l) hdt (hneX l)
  have hFx_eq : ∀ p : ℤ, cosmicDryFluxX2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V p j =
      K * ux p j := fun p ↦ by
    rw [cosmicDryFluxX2D_def, ffslFluxX2D_def, hInY]
    exact ffslFlux1D_const hconst K (fun k ↦ ux k j) (fun k ↦ Sx k j) dt (fun k ↦ V k j) p
      (hV.row j) (hSx p j) hdt
  have hFy_eq : ∀ p : ℤ, cosmicDryFluxY2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V i p =
      K * uy i p := fun p ↦ by
    rw [cosmicDryFluxY2D_def, ffslFluxY2D_def, hInX]
    exact ffslFlux1D_const hconst K (fun l ↦ uy i l) (fun l ↦ Sy i l) dt (fun l ↦ V i l) p
      (hV.col i) (hSy i p) hdt
  rw [cosmicDensityStep2D_def,
    divX2D_eq_smul (hFx_eq i) (hFx_eq (i - 1)),
    divY2D_eq_smul (hFy_eq j) (hFy_eq (j - 1)), div2D_def]
  ring

/-- Under a discrete divergence-free velocity field (`\nabla \cdot \mathbf{u} = 0`), 2D COSMIC
preserves any spatially constant density `K`. -/
theorem cosmicDensityStep2D_const_of_div2D_zero {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hV : IsUniformlyPositive2D V)
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hneX : ∀ l : ℤ, 1 - dt * divX2D ux Sx V i l ≠ 0)
    (hneY : ∀ k : ℤ, 1 - dt * divY2D uy Sy V k j ≠ 0)
    (hdiv0 : div2D ux uy Sx Sy V i j = 0) :
    cosmicDensityStep2D subgrid (fun _ _ ↦ K) ux uy Sx Sy dt V i j = K := by
  rw [cosmicDensityStep2D_divergence_linear hconst K i j hV hSx hSy hdt hneX hneY, hdiv0]; ring

/-- Tracer consistency of 2D COSMIC: on a spatially constant mixing ratio `m \equiv K`,
`(\rho m)^{n+1} = K \rho^{n+1}` and hence `m^{n+1} = K`. -/
theorem cosmicTracerMixStep2D_const {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (K : ℝ) {ρ ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    (i j : ℤ) (hV : IsUniformlyPositive2D V)
    (hMx : IsUniformlyPositive (fun k ↦ ρ k j * V k j))
    (hMy : IsUniformlyPositive (fun l ↦ ρ i l * V i l))
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hneX : ∀ l : ℤ, 1 - dt * divX2D ux Sx V i l ≠ 0)
    (hneY : ∀ k : ℤ, 1 - dt * divY2D uy Sy V k j ≠ 0)
    (hρNext : cosmicDensityStep2D subgrid ρ ux uy Sx Sy dt V i j ≠ 0) :
    cosmicTracerMixStep2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V i j = K := by
  have hmY : (fun k ↦ cosmicInnerY2D subgrid (fun _ _ ↦ K) uy Sy dt V k j) = fun _ ↦ K :=
    funext fun k ↦ cosmicInnerY2D_const hconst K k j (hV.col k) (fun l ↦ hSy k l) hdt (hneY k)
  have hmX : (fun l ↦ cosmicInnerX2D subgrid (fun _ _ ↦ K) ux Sx dt V i l) = fun _ ↦ K :=
    funext fun l ↦ cosmicInnerX2D_const hconst K i l (hV.row l) (fun k ↦ hSx k l) hdt (hneX l)
  set Fx := cosmicDryFluxX2D subgrid ρ ux uy Sx Sy dt V
  set Fy := cosmicDryFluxY2D subgrid ρ ux uy Sx Sy dt V
  have hQx : ∀ p : ℤ,
      ffslFluxX2D subgrid (cosmicInnerY2D subgrid (fun _ _ ↦ K) uy Sy dt V) Fx Sx dt
        (fun k l ↦ ρ k l * V k l) p j = K * Fx p j := fun p ↦ by
    rw [ffslFluxX2D_def, hmY]
    exact ffslFlux1D_const hconst K (fun k ↦ Fx k j) (fun k ↦ Sx k j) dt
      (fun k ↦ ρ k j * V k j) p hMx (hSx p j) hdt
  have hQy : ∀ p : ℤ,
      ffslFluxY2D subgrid (cosmicInnerX2D subgrid (fun _ _ ↦ K) ux Sx dt V) Fy Sy dt
        (fun k l ↦ ρ k l * V k l) i p = K * Fy i p := fun p ↦ by
    rw [ffslFluxY2D_def, hmX]
    exact ffslFlux1D_const hconst K (fun l ↦ Fy i l) (fun l ↦ Sy i l) dt
      (fun l ↦ ρ i l * V i l) p hMy (hSy i p) hdt
  have hMass : cosmicTracerMassStep2D subgrid ρ (fun _ _ ↦ K) ux uy Sx Sy dt V i j =
      K * cosmicDensityStep2D subgrid ρ ux uy Sx Sy dt V i j := by
    rw [cosmicTracerMassStep2D_def, cosmicDensityStep2D_def]; dsimp only
    rw [divX2D_eq_smul (hQx i) (hQx (i - 1)), divY2D_eq_smul (hQy j) (hQy (j - 1))]
    ring
  rw [cosmicTracerMixStep2D_def, hMass, mul_div_cancel_right₀ _ hρNext]

end Cosmic2D

/-! ## 3. Sections 3.1–3.3: Two-Dimensional Monotonic SWIFT Splitting & Erratum 3 -/
section Swift2D

/-! ### 3.1 SWIFT Splitting for Density -/

/-- Inner `x`-direction conservative density update `\rho_I^x` in 2D SWIFT. -/
noncomputable def swiftInnerDensityX2D (subgrid : SubgridScheme) (ρ ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  ρ i j - dt * divX2D (ffslFluxX2D subgrid ρ ux Sx dt V) Sx V i j

@[simp, grind =]
lemma swiftInnerDensityX2D_def (subgrid : SubgridScheme) (ρ ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftInnerDensityX2D subgrid ρ ux Sx dt V i j =
      ρ i j - dt * divX2D (ffslFluxX2D subgrid ρ ux Sx dt V) Sx V i j := rfl

/-- Inner `y`-direction conservative density update `\rho_I^y` in 2D SWIFT. -/
noncomputable def swiftInnerDensityY2D (subgrid : SubgridScheme) (ρ uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  ρ i j - dt * divY2D (ffslFluxY2D subgrid ρ uy Sy dt V) Sy V i j

@[simp, grind =]
lemma swiftInnerDensityY2D_def (subgrid : SubgridScheme) (ρ uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftInnerDensityY2D subgrid ρ uy Sy dt V i j =
      ρ i j - dt * divY2D (ffslFluxY2D subgrid ρ uy Sy dt V) Sy V i j := rfl

/-- Conservatively `x`-transported unity field `\sigma^x = 1 - \Delta t \nabla_x \cdot
\mathcal{F}^x(1, u^x, V)` in 2D SWIFT. -/
noncomputable def swiftSigmaX2D (subgrid : SubgridScheme) (ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  1 - dt * divX2D (ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V) Sx V i j

@[simp, grind =]
lemma swiftSigmaX2D_def (subgrid : SubgridScheme) (ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftSigmaX2D subgrid ux Sx dt V i j =
      1 - dt * divX2D (ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V) Sx V i j := rfl

/-- Conservatively `y`-transported unity field `\sigma^y = 1 - \Delta t \nabla_y \cdot
\mathcal{F}^y(1, u^y, V)` in 2D SWIFT. -/
noncomputable def swiftSigmaY2D (subgrid : SubgridScheme) (uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  1 - dt * divY2D (ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V) Sy V i j

@[simp, grind =]
lemma swiftSigmaY2D_def (subgrid : SubgridScheme) (uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftSigmaY2D subgrid uy Sy dt V i j =
      1 - dt * divY2D (ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V) Sy V i j := rfl

/-- Inner `x`-direction advective density update `\rho_A^x = \rho_I^x / \sigma^x`. -/
noncomputable def swiftAdvDensityX2D (subgrid : SubgridScheme) (ρ ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  swiftInnerDensityX2D subgrid ρ ux Sx dt V i j / swiftSigmaX2D subgrid ux Sx dt V i j

@[simp, grind =]
lemma swiftAdvDensityX2D_def (subgrid : SubgridScheme) (ρ ux Sx : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftAdvDensityX2D subgrid ρ ux Sx dt V i j =
      swiftInnerDensityX2D subgrid ρ ux Sx dt V i j / swiftSigmaX2D subgrid ux Sx dt V i j := rfl

/-- Inner `y`-direction advective density update `\rho_A^y = \rho_I^y / \sigma^y`. -/
noncomputable def swiftAdvDensityY2D (subgrid : SubgridScheme) (ρ uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  swiftInnerDensityY2D subgrid ρ uy Sy dt V i j / swiftSigmaY2D subgrid uy Sy dt V i j

@[simp, grind =]
lemma swiftAdvDensityY2D_def (subgrid : SubgridScheme) (ρ uy Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftAdvDensityY2D subgrid ρ uy Sy dt V i j =
      swiftInnerDensityY2D subgrid ρ uy Sy dt V i j / swiftSigmaY2D subgrid uy Sy dt V i j := rfl

/-- Two-dimensional SWIFT outer density transport step `\rho^{n+1}`, averaging the two directional
outer updates applied to `\rho_I^y` and `\rho_I^x` with deformed cell volumes `\sigma^y V` and
`\sigma^x V`. -/
noncomputable def swiftDensityStep2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  let ρAy := swiftAdvDensityY2D subgrid ρ uy Sy dt V
  let ρAx := swiftAdvDensityX2D subgrid ρ ux Sx dt V
  let Vy := fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l
  let Vx := fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l
  (1 / 2 : ℝ) *
    (swiftInnerDensityY2D subgrid ρ uy Sy dt V i j -
      dt * divX2D (ffslFluxX2D subgrid ρAy ux Sx dt Vy) Sx V i j +
     swiftInnerDensityX2D subgrid ρ ux Sx dt V i j -
      dt * divY2D (ffslFluxY2D subgrid ρAx uy Sy dt Vx) Sy V i j)

@[simp, grind =]
lemma swiftDensityStep2D_def (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j =
      let ρAy := swiftAdvDensityY2D subgrid ρ uy Sy dt V
      let ρAx := swiftAdvDensityX2D subgrid ρ ux Sx dt V
      let Vy := fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l
      let Vx := fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l
      (1 / 2 : ℝ) *
        (swiftInnerDensityY2D subgrid ρ uy Sy dt V i j -
          dt * divX2D (ffslFluxX2D subgrid ρAy ux Sx dt Vy) Sx V i j +
         swiftInnerDensityX2D subgrid ρ ux Sx dt V i j -
          dt * divY2D (ffslFluxY2D subgrid ρAx uy Sy dt Vx) Sy V i j) := rfl

/-- Stored `x`-direction dry mass flux `F^x` in 2D SWIFT, equal to the average of the inner and
outer `x`-fluxes. -/
noncomputable def swiftDryFluxX2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 2 : ℝ) *
    (ffslFluxX2D subgrid ρ ux Sx dt V i j +
     ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid ρ uy Sy dt V) ux Sx dt
       (fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l) i j)

@[simp, grind =]
lemma swiftDryFluxX2D_def (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V i j =
      (1 / 2 : ℝ) *
        (ffslFluxX2D subgrid ρ ux Sx dt V i j +
         ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid ρ uy Sy dt V) ux Sx dt
           (fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l) i j) := rfl

/-- Stored `y`-direction dry mass flux `F^y` in 2D SWIFT, equal to the average of the inner and
outer `y`-fluxes. -/
noncomputable def swiftDryFluxY2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (1 / 2 : ℝ) *
    (ffslFluxY2D subgrid ρ uy Sy dt V i j +
     ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid ρ ux Sx dt V) uy Sy dt
       (fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l) i j)

@[simp, grind =]
lemma swiftDryFluxY2D_def (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V i j =
      (1 / 2 : ℝ) *
        (ffslFluxY2D subgrid ρ uy Sy dt V i j +
         ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid ρ ux Sx dt V) uy Sy dt
           (fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l) i j) := rfl

/-- Stored intermediate `x`-transported density `\rho^x = \rho^n - \Delta t \nabla_x \cdot F^x`
for consistent SWIFT tracer transport. -/
noncomputable def swiftIntermDensityX2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  ρ i j - dt * divX2D (swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V) Sx V i j

@[simp, grind =]
lemma swiftIntermDensityX2D_def (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i j =
      ρ i j - dt * divX2D (swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V) Sx V i j := rfl

/-- Stored intermediate `y`-transported density `\rho^y = \rho^n - \Delta t \nabla_y \cdot F^y`
for consistent SWIFT tracer transport. -/
noncomputable def swiftIntermDensityY2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  ρ i j - dt * divY2D (swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V) Sy V i j

@[simp, grind =]
lemma swiftIntermDensityY2D_def (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V i j =
      ρ i j - dt * divY2D (swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V) Sy V i j := rfl

/-- Exact equivalence of `swiftDensityStep2D` with its four-flux expansion. -/
theorem swiftDensityStep2D_eq_four_flux (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j =
      ρ i j - (dt / 2) * divX2D (ffslFluxX2D subgrid ρ ux Sx dt V) Sx V i j -
        (dt / 2) * divX2D (ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid ρ uy Sy dt V) ux Sx dt
          (fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l)) Sx V i j -
        (dt / 2) * divY2D (ffslFluxY2D subgrid ρ uy Sy dt V) Sy V i j -
        (dt / 2) * divY2D (ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid ρ ux Sx dt V) uy Sy dt
          (fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l)) Sy V i j := by
  rw [swiftDensityStep2D_def, swiftInnerDensityY2D_def, swiftInnerDensityX2D_def]; ring

/-- Exact equivalence of `swiftDensityStep2D` with conservative flux-divergence form in terms of
the stored dry mass fluxes `F^x = swiftDryFluxX2D` and `F^y = swiftDryFluxY2D`. -/
theorem swiftDensityStep2D_eq_div_dryFlux (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j =
      ρ i j - dt * divX2D (swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V) Sx V i j -
        dt * divY2D (swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V) Sy V i j := by
  have hFx : swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V =
      fun k l ↦ (1 / 2 : ℝ) * (ffslFluxX2D subgrid ρ ux Sx dt V k l +
        ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid ρ uy Sy dt V) ux Sx dt
          (fun a b ↦ swiftSigmaY2D subgrid uy Sy dt V a b * V a b) k l) := rfl
  have hFy : swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V =
      fun k l ↦ (1 / 2 : ℝ) * (ffslFluxY2D subgrid ρ uy Sy dt V k l +
        ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid ρ ux Sx dt V) uy Sy dt
          (fun a b ↦ swiftSigmaX2D subgrid ux Sx dt V a b * V a b) k l) := rfl
  rw [swiftDensityStep2D_eq_four_flux, hFx, hFy, divX2D_smul, divX2D_add,
    divY2D_smul, divY2D_add]
  ring

lemma swiftIntermDensityX2D_sub_divY2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i j -
      dt * divY2D (swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V) Sy V i j =
      swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j := by
  rw [swiftIntermDensityX2D_def, swiftDensityStep2D_eq_div_dryFlux]

lemma swiftIntermDensityY2D_sub_divX2D (subgrid : SubgridScheme) (ρ ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V i j -
      dt * divX2D (swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V) Sx V i j =
      swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j := by
  rw [swiftIntermDensityY2D_def, swiftDensityStep2D_eq_div_dryFlux]; ring

/-! ### 3.2 SWIFT Splitting for Consistent Tracers -/

/-- Inner `x`-direction conservative tracer mass update `(\rho m)^x` in 2D SWIFT. -/
noncomputable def swiftInnerTracerX2D (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  let Fx := swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V
  ρ i j * m i j -
    dt * divX2D (ffslFluxX2D subgrid m Fx Sx dt (fun k l ↦ ρ k l * V k l)) Sx V i j

@[simp, grind =]
lemma swiftInnerTracerX2D_def (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftInnerTracerX2D subgrid ρ m ux uy Sx Sy dt V i j =
      let Fx := swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V
      ρ i j * m i j -
        dt * divX2D (ffslFluxX2D subgrid m Fx Sx dt (fun k l ↦ ρ k l * V k l)) Sx V i j := rfl

/-- Inner `y`-direction conservative tracer mass update `(\rho m)^y` in 2D SWIFT. -/
noncomputable def swiftInnerTracerY2D (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  let Fy := swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V
  ρ i j * m i j -
    dt * divY2D (ffslFluxY2D subgrid m Fy Sy dt (fun k l ↦ ρ k l * V k l)) Sy V i j

@[simp, grind =]
lemma swiftInnerTracerY2D_def (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftInnerTracerY2D subgrid ρ m ux uy Sx Sy dt V i j =
      let Fy := swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V
      ρ i j * m i j -
        dt * divY2D (ffslFluxY2D subgrid m Fy Sy dt (fun k l ↦ ρ k l * V k l)) Sy V i j := rfl

/-- Inner `x`-direction tracer mixing-ratio update `m^x = (\rho m)^x / \rho^x`. -/
noncomputable def swiftInnerMixX2D (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  swiftInnerTracerX2D subgrid ρ m ux uy Sx Sy dt V i j /
    swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i j

@[simp, grind =]
lemma swiftInnerMixX2D_def (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V i j =
      swiftInnerTracerX2D subgrid ρ m ux uy Sx Sy dt V i j /
        swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V i j := rfl

/-- Inner `y`-direction tracer mixing-ratio update `m^y = (\rho m)^y / \rho^y`. -/
noncomputable def swiftInnerMixY2D (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  swiftInnerTracerY2D subgrid ρ m ux uy Sx Sy dt V i j /
    swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V i j

@[simp, grind =]
lemma swiftInnerMixY2D_def (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V i j =
      swiftInnerTracerY2D subgrid ρ m ux uy Sx Sy dt V i j /
        swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V i j := rfl

/-- Two-dimensional consistent SWIFT tracer mass update `(\rho m)^{n+1}`, combining inner and
outer tracer fluxes with recomputed dry-mass departure cells `\rho^y V` and `\rho^x V`. -/
noncomputable def swiftTracerMassStep2D (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  let Fx := swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V
  let Fy := swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V
  let ρx := swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V
  let ρy := swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V
  let mx := swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V
  let my := swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V
  ρ i j * m i j -
    (dt / 2) * divX2D (ffslFluxX2D subgrid m Fx Sx dt (fun k l ↦ ρ k l * V k l)) Sx V i j -
    (dt / 2) * divX2D (ffslFluxX2D subgrid my Fx Sx dt (fun k l ↦ ρy k l * V k l)) Sx V i j -
    (dt / 2) * divY2D (ffslFluxY2D subgrid m Fy Sy dt (fun k l ↦ ρ k l * V k l)) Sy V i j -
    (dt / 2) * divY2D (ffslFluxY2D subgrid mx Fy Sy dt (fun k l ↦ ρx k l * V k l)) Sy V i j

@[simp, grind =]
lemma swiftTracerMassStep2D_def (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V i j =
      let Fx := swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V
      let Fy := swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V
      let ρx := swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V
      let ρy := swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V
      let mx := swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V
      let my := swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V
      ρ i j * m i j -
        (dt / 2) * divX2D (ffslFluxX2D subgrid m Fx Sx dt (fun k l ↦ ρ k l * V k l)) Sx V i j -
        (dt / 2) * divX2D (ffslFluxX2D subgrid my Fx Sx dt (fun k l ↦ ρy k l * V k l)) Sx V i j -
        (dt / 2) * divY2D (ffslFluxY2D subgrid m Fy Sy dt (fun k l ↦ ρ k l * V k l)) Sy V i j -
        (dt / 2) * divY2D (ffslFluxY2D subgrid mx Fy Sy dt (fun k l ↦ ρx k l * V k l)) Sy V i j :=
  rfl

/-- Exact equivalence of `swiftTracerMassStep2D` with the average of two 1D conservative tracer
mass updates starting from `(\rho m)^y` and `(\rho m)^x`. -/
theorem swiftTracerMassStep2D_eq_branch_avg (subgrid : SubgridScheme)
    (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V i j =
      let Fx := swiftDryFluxX2D subgrid ρ ux uy Sx Sy dt V
      let Fy := swiftDryFluxY2D subgrid ρ ux uy Sx Sy dt V
      let ρx := swiftIntermDensityX2D subgrid ρ ux uy Sx Sy dt V
      let ρy := swiftIntermDensityY2D subgrid ρ ux uy Sx Sy dt V
      let mx := swiftInnerMixX2D subgrid ρ m ux uy Sx Sy dt V
      let my := swiftInnerMixY2D subgrid ρ m ux uy Sx Sy dt V
      (1 / 2 : ℝ) *
        ((swiftInnerTracerY2D subgrid ρ m ux uy Sx Sy dt V i j -
            dt * divX2D (ffslFluxX2D subgrid my Fx Sx dt (fun k l ↦ ρy k l * V k l)) Sx V i j) +
         (swiftInnerTracerX2D subgrid ρ m ux uy Sx Sy dt V i j -
            dt * divY2D (ffslFluxY2D subgrid mx Fy Sy dt (fun k l ↦ ρx k l * V k l))
              Sy V i j)) := by
  rw [swiftTracerMassStep2D_def, swiftInnerTracerY2D_def, swiftInnerTracerX2D_def]; ring

/-- Two-dimensional consistent SWIFT tracer mixing-ratio update
`m^{n+1} = (\rho m)^{n+1} / \rho^{n+1}`. -/
noncomputable def swiftTracerMixStep2D (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  swiftTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V i j /
    swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j

@[simp, grind =]
lemma swiftTracerMixStep2D_def (subgrid : SubgridScheme) (ρ m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftTracerMixStep2D subgrid ρ m ux uy Sx Sy dt V i j =
      swiftTracerMassStep2D subgrid ρ m ux uy Sx Sy dt V i j /
        swiftDensityStep2D subgrid ρ ux uy Sx Sy dt V i j := rfl


/-! ### 3.3 SWIFT Splitting for Advective Tracers & Erratum 3 -/

/-- Numerator `(\sigma m)^{n+1}` of advective tracer SWIFT, obtained by applying the 2D SWIFT
density update to the mixing ratio `m`. -/
noncomputable def swiftAdvTracerNum2D (subgrid : SubgridScheme) (m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  m i j -
    (dt / 2) * divX2D (ffslFluxX2D subgrid m ux Sx dt V) Sx V i j -
    (dt / 2) * divX2D (ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid m uy Sy dt V) ux Sx dt
      (fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l)) Sx V i j -
    (dt / 2) * divY2D (ffslFluxY2D subgrid m uy Sy dt V) Sy V i j -
    (dt / 2) * divY2D (ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid m ux Sx dt V) uy Sy dt
      (fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l)) Sy V i j

@[simp, grind =]
lemma swiftAdvTracerNum2D_def (subgrid : SubgridScheme) (m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftAdvTracerNum2D subgrid m ux uy Sx Sy dt V i j =
      m i j -
        (dt / 2) * divX2D (ffslFluxX2D subgrid m ux Sx dt V) Sx V i j -
        (dt / 2) * divX2D (ffslFluxX2D subgrid (swiftAdvDensityY2D subgrid m uy Sy dt V) ux Sx dt
          (fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l)) Sx V i j -
        (dt / 2) * divY2D (ffslFluxY2D subgrid m uy Sy dt V) Sy V i j -
        (dt / 2) * divY2D (ffslFluxY2D subgrid (swiftAdvDensityX2D subgrid m ux Sx dt V) uy Sy dt
          (fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l)) Sy V i j := rfl

lemma swiftAdvTracerNum2D_eq_swiftDensityStep2D (subgrid : SubgridScheme)
    (m ux uy Sx Sy : ℤ → ℤ → ℝ) (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftAdvTracerNum2D subgrid m ux uy Sx Sy dt V i j =
      swiftDensityStep2D subgrid m ux uy Sx Sy dt V i j := by
  rw [swiftAdvTracerNum2D_def, swiftDensityStep2D_eq_four_flux]

/-- Whole-step transported unity field
`\sigma^{n+1} = 1 - \Delta t \nabla_x \cdot \mathcal{F}^x(1, u^x, V)
  - \Delta t \nabla_y \cdot \mathcal{F}^y(1, u^y, V)` for advective tracer SWIFT. -/
noncomputable def swiftSigmaNext2D (subgrid : SubgridScheme) (ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  1 - dt * divX2D (ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V) Sx V i j -
    dt * divY2D (ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V) Sy V i j

@[simp, grind =]
lemma swiftSigmaNext2D_def (subgrid : SubgridScheme) (ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftSigmaNext2D subgrid ux uy Sx Sy dt V i j =
      1 - dt * divX2D (ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V) Sx V i j -
        dt * divY2D (ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V) Sy V i j := rfl

/-- Two-dimensional advective tracer SWIFT update `m^{n+1} = (\sigma m)^{n+1} / \sigma^{n+1}`. -/
noncomputable def swiftAdvTracerStep2D (subgrid : SubgridScheme) (m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  swiftAdvTracerNum2D subgrid m ux uy Sx Sy dt V i j /
    swiftSigmaNext2D subgrid ux uy Sx Sy dt V i j

@[simp, grind =]
lemma swiftAdvTracerStep2D_def (subgrid : SubgridScheme) (m ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    swiftAdvTracerStep2D subgrid m ux uy Sx Sy dt V i j =
      swiftAdvTracerNum2D subgrid m ux uy Sx Sy dt V i j /
        swiftSigmaNext2D subgrid ux uy Sx Sy dt V i j := rfl

lemma swiftAdvDensityX2D_one (subgrid : SubgridScheme) {ux Sx V : ℤ → ℤ → ℝ} {dt : ℝ}
    {i j : ℤ} (hσx : swiftSigmaX2D subgrid ux Sx dt V i j ≠ 0) :
    swiftAdvDensityX2D subgrid (fun _ _ ↦ 1) ux Sx dt V i j = 1 := by
  rw [swiftAdvDensityX2D_def, swiftInnerDensityX2D_def, ← swiftSigmaX2D_def, div_self hσx]

lemma swiftAdvDensityY2D_one (subgrid : SubgridScheme) {uy Sy V : ℤ → ℤ → ℝ} {dt : ℝ}
    {i j : ℤ} (hσy : swiftSigmaY2D subgrid uy Sy dt V i j ≠ 0) :
    swiftAdvDensityY2D subgrid (fun _ _ ↦ 1) uy Sy dt V i j = 1 := by
  rw [swiftAdvDensityY2D_def, swiftInnerDensityY2D_def, ← swiftSigmaY2D_def, div_self hσy]

lemma swiftDryFluxX2D_one {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (ux uy Sx Sy V : ℤ → ℤ → ℝ) (dt : ℝ) (i j : ℤ)
    (hV : IsUniformlyPositive (fun k ↦ V k j))
    (hVy : IsUniformlyPositive (fun k ↦ swiftSigmaY2D subgrid uy Sy dt V k j * V k j))
    (hSx : 0 < Sx i j) (hdt : 0 < dt)
    (hσy : ∀ k : ℤ, swiftSigmaY2D subgrid uy Sy dt V k j ≠ 0) :
    swiftDryFluxX2D subgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V i j = ux i j := by
  have hAy : (fun k ↦ swiftAdvDensityY2D subgrid (fun _ _ ↦ 1) uy Sy dt V k j) = fun _ ↦ 1 :=
    funext fun k ↦ swiftAdvDensityY2D_one subgrid (hσy k)
  rw [swiftDryFluxX2D_def, ffslFluxX2D_const hconst 1 ux Sx dt V i j hV hSx hdt,
    ffslFluxX2D_def, hAy,
    ffslFlux1D_const hconst 1 (fun k ↦ ux k j) (fun k ↦ Sx k j) dt _ i hVy hSx hdt]
  ring

lemma swiftDryFluxY2D_one {subgrid : SubgridScheme} (hconst : IsConstPreservingSubgrid subgrid)
    (ux uy Sx Sy V : ℤ → ℤ → ℝ) (dt : ℝ) (i j : ℤ)
    (hV : IsUniformlyPositive (fun l ↦ V i l))
    (hVx : IsUniformlyPositive (fun l ↦ swiftSigmaX2D subgrid ux Sx dt V i l * V i l))
    (hSy : 0 < Sy i j) (hdt : 0 < dt)
    (hσx : ∀ l : ℤ, swiftSigmaX2D subgrid ux Sx dt V i l ≠ 0) :
    swiftDryFluxY2D subgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V i j = uy i j := by
  have hAx : (fun l ↦ swiftAdvDensityX2D subgrid (fun _ _ ↦ 1) ux Sx dt V i l) = fun _ ↦ 1 :=
    funext fun l ↦ swiftAdvDensityX2D_one subgrid (hσx l)
  rw [swiftDryFluxY2D_def, ffslFluxY2D_const hconst 1 uy Sy dt V i j hV hSy hdt,
    ffslFluxY2D_def, hAx,
    ffslFlux1D_const hconst 1 (fun l ↦ uy i l) (fun l ↦ Sy i l) dt _ j hVx hSy hdt]
  ring

lemma swiftIntermDensityX2D_one {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (ux uy Sx Sy V : ℤ → ℤ → ℝ) (dt : ℝ) (i j : ℤ)
    (hV : IsUniformlyPositive (fun k ↦ V k j))
    (hVy : IsUniformlyPositive (fun k ↦ swiftSigmaY2D subgrid uy Sy dt V k j * V k j))
    (hSx : ∀ k : ℤ, 0 < Sx k j) (hdt : 0 < dt)
    (hσy : ∀ k : ℤ, swiftSigmaY2D subgrid uy Sy dt V k j ≠ 0) :
    swiftIntermDensityX2D subgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V i j =
      swiftSigmaX2D subgrid ux Sx dt V i j := by
  have hFx_i := swiftDryFluxX2D_one hconst ux uy Sx Sy V dt i j hV hVy (hSx i) hdt hσy
  have hFx_p := swiftDryFluxX2D_one hconst ux uy Sx Sy V dt (i - 1) j hV hVy (hSx (i - 1)) hdt hσy
  have hF1_i : ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V i j = ux i j := by
    simpa using ffslFluxX2D_const hconst 1 ux Sx dt V i j hV (hSx i) hdt
  have hF1_p : ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V (i - 1) j = ux (i - 1) j := by
    simpa using ffslFluxX2D_const hconst 1 ux Sx dt V (i - 1) j hV (hSx (i - 1)) hdt
  rw [swiftIntermDensityX2D_def, swiftSigmaX2D_def,
    divX2D_eq_of_eq hFx_i hFx_p, divX2D_eq_of_eq hF1_i hF1_p]

lemma swiftIntermDensityY2D_one {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (ux uy Sx Sy V : ℤ → ℤ → ℝ) (dt : ℝ) (i j : ℤ)
    (hV : IsUniformlyPositive (fun l ↦ V i l))
    (hVx : IsUniformlyPositive (fun l ↦ swiftSigmaX2D subgrid ux Sx dt V i l * V i l))
    (hSy : ∀ l : ℤ, 0 < Sy i l) (hdt : 0 < dt)
    (hσx : ∀ l : ℤ, swiftSigmaX2D subgrid ux Sx dt V i l ≠ 0) :
    swiftIntermDensityY2D subgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V i j =
      swiftSigmaY2D subgrid uy Sy dt V i j := by
  have hFy_j := swiftDryFluxY2D_one hconst ux uy Sx Sy V dt i j hV hVx (hSy j) hdt hσx
  have hFy_p := swiftDryFluxY2D_one hconst ux uy Sx Sy V dt i (j - 1) hV hVx (hSy (j - 1)) hdt hσx
  have hF1_j : ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V i j = uy i j := by
    simpa using ffslFluxY2D_const hconst 1 uy Sy dt V i j hV (hSy j) hdt
  have hF1_p : ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V i (j - 1) = uy i (j - 1) := by
    simpa using ffslFluxY2D_const hconst 1 uy Sy dt V i (j - 1) hV (hSy (j - 1)) hdt
  rw [swiftIntermDensityY2D_def, swiftSigmaY2D_def,
    divY2D_eq_of_eq hFy_j hFy_p, divY2D_eq_of_eq hF1_j hF1_p]

lemma swiftDensityStep2D_one_eq_swiftSigmaNext2D {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (ux uy Sx Sy V : ℤ → ℤ → ℝ) (dt : ℝ) (i j : ℤ)
    (hV : IsUniformlyPositive2D V)
    (hVx : IsUniformlyPositive (fun l ↦ swiftSigmaX2D subgrid ux Sx dt V i l * V i l))
    (hVy : IsUniformlyPositive (fun k ↦ swiftSigmaY2D subgrid uy Sy dt V k j * V k j))
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt)
    (hσx : ∀ l : ℤ, swiftSigmaX2D subgrid ux Sx dt V i l ≠ 0)
    (hσy : ∀ k : ℤ, swiftSigmaY2D subgrid uy Sy dt V k j ≠ 0) :
    swiftDensityStep2D subgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V i j =
      swiftSigmaNext2D subgrid ux uy Sx Sy dt V i j := by
  have hIx := swiftIntermDensityX2D_one hconst ux uy Sx Sy V dt i j
    (hV.row j) hVy (fun k ↦ hSx k j) hdt hσy
  have hIy := swiftIntermDensityY2D_one hconst ux uy Sx Sy V dt i j
    (hV.col i) hVx (fun l ↦ hSy i l) hdt hσx
  rw [swiftDensityStep2D_eq_div_dryFlux, swiftSigmaNext2D_def]
  rw [swiftIntermDensityX2D_def, swiftSigmaX2D_def] at hIx
  rw [swiftIntermDensityY2D_def, swiftSigmaY2D_def] at hIy
  linarith

/-- Exact equivalence of advective tracer SWIFT (with `\sigma^{n+1}` including `\Delta t` on both
directional divergences) and consistent conservative tracer SWIFT when the dry density is the unity
field `\rho \equiv 1`. -/
theorem swiftAdvTracerStep2D_eq_swiftTracerMixStep2D_one {subgrid : SubgridScheme}
    (hconst : IsConstPreservingSubgrid subgrid) (m : ℤ → ℤ → ℝ)
    {ux uy Sx Sy V : ℤ → ℤ → ℝ} {dt : ℝ} (i j : ℤ)
    (hV : IsUniformlyPositive2D V)
    (hσxPos : IsUniformlyPositive2D (swiftSigmaX2D subgrid ux Sx dt V))
    (hσyPos : IsUniformlyPositive2D (swiftSigmaY2D subgrid uy Sy dt V))
    (hSx : ∀ k l : ℤ, 0 < Sx k l) (hSy : ∀ k l : ℤ, 0 < Sy k l) (hdt : 0 < dt) :
    swiftAdvTracerStep2D subgrid m ux uy Sx Sy dt V i j =
      swiftTracerMixStep2D subgrid (fun _ _ ↦ 1) m ux uy Sx Sy dt V i j := by
  have hVx : IsUniformlyPositive2D (fun k l ↦ swiftSigmaX2D subgrid ux Sx dt V k l * V k l) :=
    hσxPos.mul hV
  have hVy : IsUniformlyPositive2D (fun k l ↦ swiftSigmaY2D subgrid uy Sy dt V k l * V k l) :=
    hσyPos.mul hV
  have hFx : swiftDryFluxX2D subgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V = ux :=
    funext fun k ↦ funext fun l ↦ swiftDryFluxX2D_one hconst ux uy Sx Sy V dt k l
      (hV.row l) (hVy.row l) (hSx k l) hdt (fun r ↦ hσyPos.ne_zero r l)
  have hFy : swiftDryFluxY2D subgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V = uy :=
    funext fun k ↦ funext fun l ↦ swiftDryFluxY2D_one hconst ux uy Sx Sy V dt k l
      (hV.col k) (hVx.col k) (hSy k l) hdt (fun r ↦ hσxPos.ne_zero k r)
  have hρx : swiftIntermDensityX2D subgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V =
      swiftSigmaX2D subgrid ux Sx dt V :=
    funext fun k ↦ funext fun l ↦ swiftIntermDensityX2D_one hconst ux uy Sx Sy V dt k l
      (hV.row l) (hVy.row l) (fun r ↦ hSx r l) hdt (fun r ↦ hσyPos.ne_zero r l)
  have hρy : swiftIntermDensityY2D subgrid (fun _ _ ↦ 1) ux uy Sx Sy dt V =
      swiftSigmaY2D subgrid uy Sy dt V :=
    funext fun k ↦ funext fun l ↦ swiftIntermDensityY2D_one hconst ux uy Sx Sy V dt k l
      (hV.col k) (hVx.col k) (fun r ↦ hSy k r) hdt (fun r ↦ hσxPos.ne_zero k r)
  have h1V : (fun k l : ℤ ↦ (1 : ℝ) * V k l) = V := by ext k l; simp
  have hmx : swiftInnerMixX2D subgrid (fun _ _ ↦ 1) m ux uy Sx Sy dt V =
      swiftAdvDensityX2D subgrid m ux Sx dt V := by
    ext k l
    rw [swiftInnerMixX2D_def, swiftInnerTracerX2D_def, swiftAdvDensityX2D_def,
      swiftInnerDensityX2D_def]; dsimp only
    rw [hFx, h1V, hρx, one_mul]
  have hmy : swiftInnerMixY2D subgrid (fun _ _ ↦ 1) m ux uy Sx Sy dt V =
      swiftAdvDensityY2D subgrid m uy Sy dt V := by
    ext k l
    rw [swiftInnerMixY2D_def, swiftInnerTracerY2D_def, swiftAdvDensityY2D_def,
      swiftInnerDensityY2D_def]; dsimp only
    rw [hFy, h1V, hρy, one_mul]
  have hNum : swiftTracerMassStep2D subgrid (fun _ _ ↦ 1) m ux uy Sx Sy dt V i j =
      swiftAdvTracerNum2D subgrid m ux uy Sx Sy dt V i j := by
    rw [swiftTracerMassStep2D_def, swiftAdvTracerNum2D_def]; dsimp only
    rw [hFx, hFy, hρx, hρy, hmx, hmy, h1V, one_mul]
  have hDen := swiftDensityStep2D_one_eq_swiftSigmaNext2D hconst ux uy Sx Sy V dt i j hV
    (hVx.col i) (hVy.row j) hSx hSy hdt (fun l ↦ hσxPos.ne_zero i l) (fun k ↦ hσyPos.ne_zero k j)
  rw [swiftAdvTracerStep2D_def, swiftTracerMixStep2D_def, hNum, hDen]

/-- Whole-step transported unity field variant omitting the factor `\Delta t` multiplying
`\nabla_y \cdot \mathcal{F}^y(\sigma, u^y, V)`. -/
noncomputable def printedEq50SigmaNext2D (subgrid : SubgridScheme) (ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  1 - dt * divX2D (ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V) Sx V i j -
    divY2D (ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V) Sy V i j

@[simp, grind =]
lemma printedEq50SigmaNext2D_def (subgrid : SubgridScheme) (ux uy Sx Sy : ℤ → ℤ → ℝ)
    (dt : ℝ) (V : ℤ → ℤ → ℝ) (i j : ℤ) :
    printedEq50SigmaNext2D subgrid ux uy Sx Sy dt V i j =
      1 - dt * divX2D (ffslFluxX2D subgrid (fun _ _ ↦ 1) ux Sx dt V) Sx V i j -
        divY2D (ffslFluxY2D subgrid (fun _ _ ↦ 1) uy Sy dt V) Sy V i j := rfl

/-- Counterexample for the denominator omitting `\Delta t` on `\nabla_y`: on a positive periodic
mesh (`V ≡ 1`, `Sx ≡ 1`, `Sy ≡ 1`, `dt = 2`, `ux ≡ 0`, and periodic wind `uy i j = ± 1/8` with
`\sigma^x = 1 > 0`, `\sigma^y ≥ 1/2 > 0`, and `\sigma^{n+1}_{0,0} = 1/2 > 0`), dividing
`(\sigma m)^{n+1}` on unit tracer `m ≡ 1` by `printedEq50SigmaNext2D` returns `2 / 3 ≠ 1`,
violating both constant preservation and equivalence with conservative tracer SWIFT at `\rho ≡ 1`.
-/
theorem erratum3_printedEq50_counterexample :
    let V : ℤ → ℤ → ℝ := fun _ _ ↦ 1
    let Sx : ℤ → ℤ → ℝ := fun _ _ ↦ 1
    let Sy : ℤ → ℤ → ℝ := fun _ _ ↦ 1
    let ux : ℤ → ℤ → ℝ := fun _ _ ↦ 0
    let uy : ℤ → ℤ → ℝ := fun _ j ↦ if j % 2 = 0 then (1 / 8 : ℝ) else -(1 / 8 : ℝ)
    let dt : ℝ := 2
    let m1 : ℤ → ℤ → ℝ := fun _ _ ↦ 1
    IsUniformlyPositive2D V ∧
      IsUniformlyPositive2D (swiftSigmaX2D ppmLimitedSubgrid ux Sx dt V) ∧
      IsUniformlyPositive2D (swiftSigmaY2D ppmLimitedSubgrid uy Sy dt V) ∧
      0 < swiftSigmaNext2D ppmLimitedSubgrid ux uy Sx Sy dt V 0 0 ∧
      0 < printedEq50SigmaNext2D ppmLimitedSubgrid ux uy Sx Sy dt V 0 0 ∧
      swiftAdvTracerStep2D ppmLimitedSubgrid m1 ux uy Sx Sy dt V 0 0 = 1 ∧
      swiftAdvTracerNum2D ppmLimitedSubgrid m1 ux uy Sx Sy dt V 0 0 /
        printedEq50SigmaNext2D ppmLimitedSubgrid ux uy Sx Sy dt V 0 0 ≠ 1 := by
  intro V Sx Sy ux uy dt m1
  have hV : IsUniformlyPositive2D V := isUniformlyPositive2D_const one_pos
  have hdt : (0 : ℝ) < dt := by norm_num [dt]
  have hF1x : ffslFluxX2D ppmLimitedSubgrid (fun _ _ ↦ 1) ux Sx dt V = ux :=
    funext fun k ↦ funext fun l ↦ by
      simpa using ffslFluxX2D_const isConstPreservingSubgrid_ppmLimited 1 ux Sx dt V k l
        (hV.row l) (by norm_num [Sx]) hdt
  have hF1y : ffslFluxY2D ppmLimitedSubgrid (fun _ _ ↦ 1) uy Sy dt V = uy :=
    funext fun k ↦ funext fun l ↦ by
      simpa using ffslFluxY2D_const isConstPreservingSubgrid_ppmLimited 1 uy Sy dt V k l
        (hV.col k) (by norm_num [Sy]) hdt
  have hdivX : ∀ k l : ℤ, divX2D ux Sx V k l = 0 := fun k l ↦ by
    rw [divX2D_def, div1D_def]; norm_num [ux, Sx, V]
  have hdivY_bounds : ∀ k l : ℤ, -(1 / 4 : ℝ) ≤ divY2D uy Sy V k l ∧
      divY2D uy Sy V k l ≤ 1 / 4 := by
    intro k l; rw [divY2D_def, div1D_def]; dsimp only [uy, Sy, V]
    by_cases h0 : l % 2 = 0
    · have h1 : (l - 1) % 2 ≠ 0 := by omega
      rw [ite_eq_left h0, ite_eq_right h1]; norm_num
    · have h1 : (l - 1) % 2 = 0 := by omega
      rw [ite_eq_right h0, ite_eq_left h1]; norm_num
  have hdivY00 : divY2D uy Sy V 0 0 = 1 / 4 := by
    rw [divY2D_def, div1D_def]; norm_num [uy, Sy, V]
  have hσx_eq : ∀ k l : ℤ, swiftSigmaX2D ppmLimitedSubgrid ux Sx dt V k l = 1 := fun k l ↦ by
    rw [swiftSigmaX2D_def, hF1x, hdivX]; ring
  have hσxPos : IsUniformlyPositive2D (swiftSigmaX2D ppmLimitedSubgrid ux Sx dt V) := by
    rw [isUniformlyPositive2D_def]
    exact ⟨1, one_pos, fun k l ↦ by rw [hσx_eq]⟩
  have hσyPos : IsUniformlyPositive2D (swiftSigmaY2D ppmLimitedSubgrid uy Sy dt V) := by
    rw [isUniformlyPositive2D_def]
    refine ⟨1 / 2, by norm_num, fun k l ↦ ?_⟩
    rw [swiftSigmaY2D_def, hF1y]
    linarith [(hdivY_bounds k l).2, show dt = 2 from rfl]
  have hσNext00 : swiftSigmaNext2D ppmLimitedSubgrid ux uy Sx Sy dt V 0 0 = 1 / 2 := by
    rw [swiftSigmaNext2D_def, hF1x, hF1y, hdivX, hdivY00]; norm_num [dt]
  have hPrinted00 : printedEq50SigmaNext2D ppmLimitedSubgrid ux uy Sx Sy dt V 0 0 = 3 / 4 := by
    rw [printedEq50SigmaNext2D_def, hF1x, hF1y, hdivX, hdivY00]; norm_num [dt]
  have hNum00 : swiftAdvTracerNum2D ppmLimitedSubgrid m1 ux uy Sx Sy dt V 0 0 = 1 / 2 := by
    rw [swiftAdvTracerNum2D_eq_swiftDensityStep2D,
      swiftDensityStep2D_one_eq_swiftSigmaNext2D isConstPreservingSubgrid_ppmLimited
        ux uy Sx Sy V dt 0 0 hV ((hσxPos.mul hV).col 0) ((hσyPos.mul hV).row 0)
        (fun _ _ ↦ one_pos) (fun _ _ ↦ one_pos) hdt
        (fun l ↦ hσxPos.ne_zero 0 l) (fun k ↦ hσyPos.ne_zero k 0),
      hσNext00]
  refine ⟨hV, hσxPos, hσyPos, by linarith, by linarith, ?_, ?_⟩
  · rw [swiftAdvTracerStep2D_def, hNum00, hσNext00]; norm_num
  · rw [hNum00, hPrinted00]; norm_num

end Swift2D

end Papers.arxiv_2405_20006
