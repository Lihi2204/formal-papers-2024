module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Gupta, Medha Sawhney, Arka Daw,
   Youzuo Lin, Anuj Karpatne, "A Unified Framework for Forward and Inverse Problems in
   Subsurface Imaging using Latent Space Translations", arXiv:2410.11247 (v3),
   https://arxiv.org/abs/2410.11247v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Subsurface Acoustic Wave PDE and OpenFWI Euclidean Spaces

This module formalizes the continuous two-dimensional subsurface acoustic wave partial differential
equation and the finite-dimensional Euclidean Hilbert spaces underlying the OpenFWI subsurface
imaging benchmarks under standard Lean axioms.

## Main declarations

* `SubsurfaceVelocity`, `SpacetimeWavefield`, `IsPositiveVelocity`, `isPositiveVelocity_def`,
  `isPositiveVelocity_iff`: continuous 2D spatial velocity fields `v(x, z)` and `(2+1)D` spacetime
  wavefields `p(x, z, t)` with strict positivity guard `v(x, z) > 0`.
* `secondPartialDeriv`, `spatialLaplacian`, `temporalSecondDeriv`, `spatialCoords`,
  `acousticWaveOp`, `IsAcousticWaveSolution`: coordinate second partial derivatives along
  `EuclideanSpace ℝ (Fin 3)` basis directions, the 2D acoustic wave differential operator
  `∇² p(x, z, t) - (1 / v(x, z)²) ∂_t² p(x, z, t)`, and twice continuously differentiable
  solutions `IsAcousticWaveSolution v s p`.
* `acousticWaveOp_add`, `acousticWaveOp_smul`, `acousticWaveOp_sub`,
  `isAcousticWaveSolution_add`, `isAcousticWaveSolution_smul`,
  `isAcousticWaveSolution_sub_homogeneous`: linearity and superposition theorems for `C²`
  wavefields.
* `isAcousticWaveSolution_planeWave`, `exists_variableVelocity_acousticWaveSolution`: exact
  analytical plane-wave dispersion solution `cos (kx * x + kz * z - ω * t)` for constant positive
  velocity and a non-constant strictly positive variable-velocity solution
  `v(x, z) = 1 + x² + z²`.
* `VelocityGrid`, `WaveformGrid`, `LatentGrid`, `openFwiVelocitySpace`, `openFwiWaveformSpace`,
  `openFwiLatentSpace`, `bottleneckLatentSpace`, `finrank_velocityGrid`, `finrank_waveformGrid`,
  `finrank_latentGrid`, `finrank_openFwiVelocitySpace`, `finrank_openFwiWaveformSpace`,
  `finrank_openFwiLatentSpace`, `finrank_bottleneckLatentSpace`,
  `openFwiSpaces_nontrivial_witnesses`: Euclidean Hilbert spaces for OpenFWI velocity maps
  `(1, 70, 70)`, seismic waveforms `(5, 1000, 70)`, U-Net/iUNet latent representations
  `(128, 70, 70)`, and bottleneck representations `(512, 1, 1)` with exact dimension and
  non-degeneracy theorems.

## Source correspondence

* `arXiv:2410.11247v3`, Section 1: continuous 2D+t acoustic wave equation
  governing subsurface velocity maps `v(x, z)`, seismic waveforms `p(x, z, t)`, and source `s`.
* `arXiv:2410.11247v3`, Section 4.1, Appendix Section A (`\label{tab:openfwi_dataset}`, Table 2),
  and Appendix Section B: OpenFWI velocity tensor shape
  `(1, 70, 70)` and seismic waveform tensor shape `(5, 1000, 70)`.
* `arXiv:2410.11247v3`, Sections 3.2–3.4 and Appendix Section D.3
  (`\label{tab:enc_dec_arch_detail}`, Table 3): spatial latent space shape `(128, 70, 70)` and
  bottleneck latent space shape `(512, 1, 1)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_11247

section AcousticWavePDE

/-- Two-dimensional subsurface acoustic velocity field `v(x, z)` mapping horizontal and depth
coordinates `(x, z) ∈ ℝ²` to wave propagation speed. -/
abbrev SubsurfaceVelocity : Type := EuclideanSpace ℝ (Fin 2) → ℝ

/-- Spacetime acoustic wavefield or source `p(x, z, t)` on horizontal-depth-time coordinates
`(x, z, t) ∈ ℝ³`. -/
abbrev SpacetimeWavefield : Type := EuclideanSpace ℝ (Fin 3) → ℝ

/-- Strict positivity predicate `v(x, z) > 0` on a subsurface velocity field, guarding against
division by zero in the slowness-squared factor `1 / v(x, z)²`. -/
def IsPositiveVelocity (v : SubsurfaceVelocity) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 2), 0 < v x

/-- Definitional unfolding of `IsPositiveVelocity`. -/
theorem isPositiveVelocity_def (v : SubsurfaceVelocity) :
    IsPositiveVelocity v ↔ ∀ x : EuclideanSpace ℝ (Fin 2), 0 < v x :=
  Iff.rfl

/-- Pointwise positivity characterization of `IsPositiveVelocity`. -/
@[simp, grind =]
theorem isPositiveVelocity_iff (v : SubsurfaceVelocity) :
    IsPositiveVelocity v ↔ ∀ x : EuclideanSpace ℝ (Fin 2), 0 < v x :=
  Iff.rfl

/-- Second partial derivative of a spacetime wavefield `p` at `q ∈ ℝ³` along coordinate direction
`j : Fin 3`, defined via the univariate second iterated derivative of the slice
`τ ↦ p (q + τ • e_j)` at `τ = 0`. -/
noncomputable def secondPartialDeriv (j : Fin 3) (p : SpacetimeWavefield)
    (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  iteratedDeriv 2 (fun τ : ℝ ↦ p (q + τ • EuclideanSpace.single j (1 : ℝ))) 0

/-- Definitional unfolding of `secondPartialDeriv`. -/
theorem secondPartialDeriv_def (j : Fin 3) (p : SpacetimeWavefield)
    (q : EuclideanSpace ℝ (Fin 3)) :
    secondPartialDeriv j p q =
      iteratedDeriv 2 (fun τ : ℝ ↦ p (q + τ • EuclideanSpace.single j (1 : ℝ))) 0 :=
  rfl

private lemma contDiffAt_slice (j : Fin 3) {p : SpacetimeWavefield} (hp : ContDiff ℝ 2 p)
    (q : EuclideanSpace ℝ (Fin 3)) :
    ContDiffAt ℝ 2 (fun τ : ℝ ↦ p (q + τ • EuclideanSpace.single j (1 : ℝ))) 0 := by
  have hline : ContDiff ℝ 2 (fun τ : ℝ ↦ q + τ • EuclideanSpace.single j (1 : ℝ)) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  exact (hp.comp hline).contDiffAt

/-- Additivity of `secondPartialDeriv` on `C²` spacetime wavefields. -/
theorem secondPartialDeriv_add (j : Fin 3) {p₁ p₂ : SpacetimeWavefield}
    (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂) (q : EuclideanSpace ℝ (Fin 3)) :
    secondPartialDeriv j (p₁ + p₂) q =
      secondPartialDeriv j p₁ q + secondPartialDeriv j p₂ q := by
  simp only [secondPartialDeriv_def, Pi.add_apply]
  exact iteratedDeriv_fun_add (contDiffAt_slice j hp₁ q) (contDiffAt_slice j hp₂ q)

/-- Scalar homogeneity of `secondPartialDeriv` on `C²` spacetime wavefields. -/
theorem secondPartialDeriv_smul (j : Fin 3) (c : ℝ) {p : SpacetimeWavefield}
    (hp : ContDiff ℝ 2 p) (q : EuclideanSpace ℝ (Fin 3)) :
    secondPartialDeriv j (c • p) q = c * secondPartialDeriv j p q := by
  simp only [secondPartialDeriv_def, Pi.smul_apply, smul_eq_mul]
  exact iteratedDeriv_fun_const_smul (contDiffAt_slice j hp q) c

/-- Subtraction linearity of `secondPartialDeriv` on `C²` spacetime wavefields. -/
theorem secondPartialDeriv_sub (j : Fin 3) {p₁ p₂ : SpacetimeWavefield}
    (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂) (q : EuclideanSpace ℝ (Fin 3)) :
    secondPartialDeriv j (p₁ - p₂) q =
      secondPartialDeriv j p₁ q - secondPartialDeriv j p₂ q := by
  simp only [secondPartialDeriv_def, Pi.sub_apply]
  exact iteratedDeriv_fun_sub (contDiffAt_slice j hp₁ q) (contDiffAt_slice j hp₂ q)

/-- Two-dimensional spatial Laplacian `∂_x² p + ∂_z² p` of a spacetime wavefield `p` at `q`. -/
noncomputable def spatialLaplacian (p : SpacetimeWavefield) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  secondPartialDeriv 0 p q + secondPartialDeriv 1 p q

/-- Definitional unfolding of `spatialLaplacian`. -/
theorem spatialLaplacian_def (p : SpacetimeWavefield) (q : EuclideanSpace ℝ (Fin 3)) :
    spatialLaplacian p q = secondPartialDeriv 0 p q + secondPartialDeriv 1 p q :=
  rfl

/-- Additivity of `spatialLaplacian` on `C²` spacetime wavefields. -/
theorem spatialLaplacian_add {p₁ p₂ : SpacetimeWavefield}
    (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂) (q : EuclideanSpace ℝ (Fin 3)) :
    spatialLaplacian (p₁ + p₂) q = spatialLaplacian p₁ q + spatialLaplacian p₂ q := by
  simp only [spatialLaplacian_def, secondPartialDeriv_add 0 hp₁ hp₂ q,
    secondPartialDeriv_add 1 hp₁ hp₂ q]
  ring

/-- Scalar homogeneity of `spatialLaplacian` on `C²` spacetime wavefields. -/
theorem spatialLaplacian_smul (c : ℝ) {p : SpacetimeWavefield}
    (hp : ContDiff ℝ 2 p) (q : EuclideanSpace ℝ (Fin 3)) :
    spatialLaplacian (c • p) q = c * spatialLaplacian p q := by
  simp only [spatialLaplacian_def, secondPartialDeriv_smul 0 c hp q,
    secondPartialDeriv_smul 1 c hp q]
  ring

/-- Subtraction linearity of `spatialLaplacian` on `C²` spacetime wavefields. -/
theorem spatialLaplacian_sub {p₁ p₂ : SpacetimeWavefield}
    (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂) (q : EuclideanSpace ℝ (Fin 3)) :
    spatialLaplacian (p₁ - p₂) q = spatialLaplacian p₁ q - spatialLaplacian p₂ q := by
  simp only [spatialLaplacian_def, secondPartialDeriv_sub 0 hp₁ hp₂ q,
    secondPartialDeriv_sub 1 hp₁ hp₂ q]
  ring

/-- Temporal second partial derivative `∂_t² p` of a spacetime wavefield `p` at `q`. -/
noncomputable def temporalSecondDeriv (p : SpacetimeWavefield)
    (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  secondPartialDeriv 2 p q

/-- Definitional unfolding of `temporalSecondDeriv`. -/
theorem temporalSecondDeriv_def (p : SpacetimeWavefield) (q : EuclideanSpace ℝ (Fin 3)) :
    temporalSecondDeriv p q = secondPartialDeriv 2 p q :=
  rfl

/-- Additivity of `temporalSecondDeriv` on `C²` spacetime wavefields. -/
theorem temporalSecondDeriv_add {p₁ p₂ : SpacetimeWavefield}
    (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂) (q : EuclideanSpace ℝ (Fin 3)) :
    temporalSecondDeriv (p₁ + p₂) q = temporalSecondDeriv p₁ q + temporalSecondDeriv p₂ q :=
  secondPartialDeriv_add 2 hp₁ hp₂ q

/-- Scalar homogeneity of `temporalSecondDeriv` on `C²` spacetime wavefields. -/
theorem temporalSecondDeriv_smul (c : ℝ) {p : SpacetimeWavefield}
    (hp : ContDiff ℝ 2 p) (q : EuclideanSpace ℝ (Fin 3)) :
    temporalSecondDeriv (c • p) q = c * temporalSecondDeriv p q :=
  secondPartialDeriv_smul 2 c hp q

/-- Subtraction linearity of `temporalSecondDeriv` on `C²` spacetime wavefields. -/
theorem temporalSecondDeriv_sub {p₁ p₂ : SpacetimeWavefield}
    (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂) (q : EuclideanSpace ℝ (Fin 3)) :
    temporalSecondDeriv (p₁ - p₂) q = temporalSecondDeriv p₁ q - temporalSecondDeriv p₂ q :=
  secondPartialDeriv_sub 2 hp₁ hp₂ q

/-- Projection of a spacetime coordinate `q = (x, z, t) ∈ ℝ³` onto its two-dimensional spatial
component `(x, z) ∈ ℝ²`. -/
def spatialCoords (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[q 0, q 1]

/-- Definitional unfolding of `spatialCoords`. -/
theorem spatialCoords_def (q : EuclideanSpace ℝ (Fin 3)) :
    spatialCoords q = !₂[q 0, q 1] :=
  rfl

/-- Coordinate evaluation of `spatialCoords`. -/
@[simp, grind =]
theorem spatialCoords_apply (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    spatialCoords q i = q i.castSucc := by
  fin_cases i <;> rfl

/-- The two-dimensional acoustic wave differential operator
`∇² p(x, z, t) - (1 / v(x, z)²) ∂_t² p(x, z, t)` evaluated at spacetime point `q`. -/
noncomputable def acousticWaveOp (v : SubsurfaceVelocity) (p : SpacetimeWavefield)
    (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  spatialLaplacian p q - (1 / (v (spatialCoords q)) ^ 2) * temporalSecondDeriv p q

/-- Definitional unfolding of `acousticWaveOp`. -/
theorem acousticWaveOp_def (v : SubsurfaceVelocity) (p : SpacetimeWavefield)
    (q : EuclideanSpace ℝ (Fin 3)) :
    acousticWaveOp v p q =
      spatialLaplacian p q - (1 / (v (spatialCoords q)) ^ 2) * temporalSecondDeriv p q :=
  rfl

/-- Expanded coordinate formula for `acousticWaveOp`. -/
@[simp, grind =]
theorem acousticWaveOp_apply (v : SubsurfaceVelocity) (p : SpacetimeWavefield)
    (q : EuclideanSpace ℝ (Fin 3)) :
    acousticWaveOp v p q =
      secondPartialDeriv 0 p q + secondPartialDeriv 1 p q -
        (1 / (v (spatialCoords q)) ^ 2) * secondPartialDeriv 2 p q :=
  rfl

/-- Classical `C²` solution predicate for the inhomogeneous 2D acoustic wave equation with
strictly positive subsurface velocity `v`, source `s`, and wavefield `p`. -/
def IsAcousticWaveSolution (v : SubsurfaceVelocity) (s p : SpacetimeWavefield) : Prop :=
  IsPositiveVelocity v ∧ ContDiff ℝ 2 p ∧
    ∀ q : EuclideanSpace ℝ (Fin 3), acousticWaveOp v p q = s q

/-- Definitional unfolding of `IsAcousticWaveSolution`. -/
theorem isAcousticWaveSolution_def (v : SubsurfaceVelocity) (s p : SpacetimeWavefield) :
    IsAcousticWaveSolution v s p ↔
      IsPositiveVelocity v ∧ ContDiff ℝ 2 p ∧
        ∀ q : EuclideanSpace ℝ (Fin 3), acousticWaveOp v p q = s q :=
  Iff.rfl

/-- Equivalence characterizing `IsAcousticWaveSolution`. -/
@[simp, grind =]
theorem isAcousticWaveSolution_iff (v : SubsurfaceVelocity) (s p : SpacetimeWavefield) :
    IsAcousticWaveSolution v s p ↔
      IsPositiveVelocity v ∧ ContDiff ℝ 2 p ∧
        ∀ q : EuclideanSpace ℝ (Fin 3), acousticWaveOp v p q = s q :=
  Iff.rfl

/-- Additivity of the 2D acoustic wave operator on `C²` wavefields. -/
theorem acousticWaveOp_add (v : SubsurfaceVelocity) {p₁ p₂ : SpacetimeWavefield}
    (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂) (q : EuclideanSpace ℝ (Fin 3)) :
    acousticWaveOp v (p₁ + p₂) q = acousticWaveOp v p₁ q + acousticWaveOp v p₂ q := by
  simp only [acousticWaveOp_def, spatialLaplacian_add hp₁ hp₂ q,
    temporalSecondDeriv_add hp₁ hp₂ q]
  ring

/-- Scalar homogeneity of the 2D acoustic wave operator on `C²` wavefields. -/
theorem acousticWaveOp_smul (v : SubsurfaceVelocity) (c : ℝ) {p : SpacetimeWavefield}
    (hp : ContDiff ℝ 2 p) (q : EuclideanSpace ℝ (Fin 3)) :
    acousticWaveOp v (c • p) q = c * acousticWaveOp v p q := by
  simp only [acousticWaveOp_def, spatialLaplacian_smul c hp q,
    temporalSecondDeriv_smul c hp q]
  ring

/-- Subtraction linearity of the 2D acoustic wave operator on `C²` wavefields. -/
theorem acousticWaveOp_sub (v : SubsurfaceVelocity) {p₁ p₂ : SpacetimeWavefield}
    (hp₁ : ContDiff ℝ 2 p₁) (hp₂ : ContDiff ℝ 2 p₂) (q : EuclideanSpace ℝ (Fin 3)) :
    acousticWaveOp v (p₁ - p₂) q = acousticWaveOp v p₁ q - acousticWaveOp v p₂ q := by
  simp only [acousticWaveOp_def, spatialLaplacian_sub hp₁ hp₂ q,
    temporalSecondDeriv_sub hp₁ hp₂ q]
  ring

/-- Linear superposition of two acoustic wave solutions for the same velocity medium `v`. -/
theorem isAcousticWaveSolution_add {v : SubsurfaceVelocity} {s₁ s₂ p₁ p₂ : SpacetimeWavefield}
    (h₁ : IsAcousticWaveSolution v s₁ p₁) (h₂ : IsAcousticWaveSolution v s₂ p₂) :
    IsAcousticWaveSolution v (s₁ + s₂) (p₁ + p₂) := by
  refine ⟨h₁.1, h₁.2.1.add h₂.2.1, fun q ↦ ?_⟩
  rw [acousticWaveOp_add v h₁.2.1 h₂.2.1 q, h₁.2.2 q, h₂.2.2 q, Pi.add_apply]

/-- Scalar scaling of an acoustic wave solution for a fixed velocity medium `v`. -/
theorem isAcousticWaveSolution_smul {v : SubsurfaceVelocity} (c : ℝ)
    {s p : SpacetimeWavefield} (h : IsAcousticWaveSolution v s p) :
    IsAcousticWaveSolution v (c • s) (c • p) := by
  refine ⟨h.1, contDiff_const.smul h.2.1, fun q ↦ ?_⟩
  rw [acousticWaveOp_smul v c h.2.1 q, h.2.2 q, Pi.smul_apply, smul_eq_mul]

/-- The difference of two acoustic wave solutions sharing the same medium `v` and source `s`
solves the homogeneous acoustic wave equation. -/
theorem isAcousticWaveSolution_sub_homogeneous {v : SubsurfaceVelocity}
    {s p₁ p₂ : SpacetimeWavefield}
    (h₁ : IsAcousticWaveSolution v s p₁) (h₂ : IsAcousticWaveSolution v s p₂) :
    IsAcousticWaveSolution v 0 (p₁ - p₂) := by
  refine ⟨h₁.1, h₁.2.1.sub h₂.2.1, fun q ↦ ?_⟩
  rw [acousticWaveOp_sub v h₁.2.1 h₂.2.1 q, h₁.2.2 q, h₂.2.2 q, sub_self, Pi.zero_apply]

private lemma iteratedDeriv_two_cos_affine (θ α : ℝ) :
    iteratedDeriv 2 (fun τ : ℝ ↦ Real.cos (θ + α * τ)) 0 = -(α ^ 2) * Real.cos θ := by
  have hf : ContDiff ℝ 2 (fun z : ℝ ↦ Real.cos (θ + z)) :=
    Real.contDiff_cos.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_comp_const_mul hf α, iteratedDeriv_comp_const_add 2 Real.cos θ]
  simp [Real.iteratedDeriv_even_cos 1]

private lemma coord_contDiff (j : Fin 3) :
    ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 3) ↦ q j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.of_le le_top

private lemma secondPartialDeriv_planeWave_slice (kx kz ω : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (α : ℝ)
    (hslice : ∀ τ : ℝ,
      kx * (q + τ • EuclideanSpace.single j (1 : ℝ)) 0 +
      kz * (q + τ • EuclideanSpace.single j (1 : ℝ)) 1 -
      ω * (q + τ • EuclideanSpace.single j (1 : ℝ)) 2 =
      (kx * q 0 + kz * q 1 - ω * q 2) + α * τ) :
    secondPartialDeriv j (fun q' ↦ Real.cos (kx * q' 0 + kz * q' 1 - ω * q' 2)) q =
      -(α ^ 2) * Real.cos (kx * q 0 + kz * q 1 - ω * q 2) := by
  rw [secondPartialDeriv_def]
  have hfun : (fun τ : ℝ ↦ Real.cos
      (kx * (q + τ • EuclideanSpace.single j (1 : ℝ)) 0 +
       kz * (q + τ • EuclideanSpace.single j (1 : ℝ)) 1 -
       ω * (q + τ • EuclideanSpace.single j (1 : ℝ)) 2)) =
      (fun τ : ℝ ↦ Real.cos ((kx * q 0 + kz * q 1 - ω * q 2) + α * τ)) := by
    ext τ
    rw [hslice τ]
  rw [hfun, iteratedDeriv_two_cos_affine]

/-- Exact analytical plane-wave dispersion theorem: for any constant positive velocity `v₀ > 0` and
wavevector `(kx, kz, ω)` satisfying `ω² = v₀² (kx² + kz²)`, the monochromatic plane wave
`p(x, z, t) = cos(kx x + kz z - ω t)` solves the homogeneous 2D acoustic wave equation. -/
theorem isAcousticWaveSolution_planeWave {v₀ : ℝ} (hv₀ : 0 < v₀) (kx kz ω : ℝ)
    (hdisp : ω ^ 2 = v₀ ^ 2 * (kx ^ 2 + kz ^ 2)) :
    IsAcousticWaveSolution (fun _ ↦ v₀) 0
      (fun q ↦ Real.cos (kx * q 0 + kz * q 1 - ω * q 2)) := by
  refine ⟨fun _ ↦ hv₀, ?_, fun q ↦ ?_⟩
  · exact Real.contDiff_cos.comp
      (((contDiff_const.mul (coord_contDiff 0)).add
        (contDiff_const.mul (coord_contDiff 1))).sub
        (contDiff_const.mul (coord_contDiff 2)))
  · have h0 : secondPartialDeriv 0
        (fun q' ↦ Real.cos (kx * q' 0 + kz * q' 1 - ω * q' 2)) q =
        -(kx ^ 2) * Real.cos (kx * q 0 + kz * q 1 - ω * q 2) :=
      secondPartialDeriv_planeWave_slice kx kz ω q 0 kx fun τ ↦ by
        simp [PiLp.add_apply, PiLp.smul_apply]; ring
    have h1 : secondPartialDeriv 1
        (fun q' ↦ Real.cos (kx * q' 0 + kz * q' 1 - ω * q' 2)) q =
        -(kz ^ 2) * Real.cos (kx * q 0 + kz * q 1 - ω * q 2) :=
      secondPartialDeriv_planeWave_slice kx kz ω q 1 kz fun τ ↦ by
        simp [PiLp.add_apply, PiLp.smul_apply]; ring
    have h2 : secondPartialDeriv 2
        (fun q' ↦ Real.cos (kx * q' 0 + kz * q' 1 - ω * q' 2)) q =
        -(ω ^ 2) * Real.cos (kx * q 0 + kz * q 1 - ω * q 2) := by
      rw [secondPartialDeriv_planeWave_slice kx kz ω q 2 (-ω) fun τ ↦ by
        simp [PiLp.add_apply, PiLp.smul_apply]; ring, neg_sq]
    rw [acousticWaveOp_apply, h0, h1, h2, Pi.zero_apply]
    have hv₀_ne : v₀ ≠ 0 := hv₀.ne'
    field_simp
    rw [hdisp]
    ring

private lemma iteratedDeriv_two_sq_add (a b : ℝ) :
    iteratedDeriv 2 (fun τ : ℝ ↦ (a + b * τ) ^ 2) 0 = 2 * b ^ 2 := by
  have hf : ContDiff ℝ 2 (fun z : ℝ ↦ (a + z) ^ 2) :=
    (contDiff_const.add contDiff_id).pow 2
  rw [iteratedDeriv_comp_const_mul hf b, iteratedDeriv_comp_const_add 2 (· ^ 2) a]
  simp [iteratedDeriv_pow 2 2]
  ring

private lemma secondPartialDeriv_sum_sq (q : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    secondPartialDeriv j
      (fun q' ↦ q' 0 ^ 2 + q' 1 ^ 2 + q' 2 ^ 2) q = 2 := by
  rw [secondPartialDeriv_def]
  have hs : (fun τ : ℝ ↦
      (q + τ • EuclideanSpace.single j (1 : ℝ)) 0 ^ 2 +
      (q + τ • EuclideanSpace.single j (1 : ℝ)) 1 ^ 2 +
      (q + τ • EuclideanSpace.single j (1 : ℝ)) 2 ^ 2) =
      (fun τ : ℝ ↦
        (q 0 + (if (0 : Fin 3) = j then (1 : ℝ) else 0) * τ) ^ 2 +
        (q 1 + (if (1 : Fin 3) = j then (1 : ℝ) else 0) * τ) ^ 2 +
        (q 2 + (if (2 : Fin 3) = j then (1 : ℝ) else 0) * τ) ^ 2) := by
    ext τ
    simp [PiLp.add_apply, PiLp.smul_apply, mul_comm]
  have hterm : ∀ a b : ℝ, ContDiffAt ℝ 2 (fun τ : ℝ ↦ (a + b * τ) ^ 2) 0 := fun a b ↦
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).pow 2).contDiffAt
  rw [hs, iteratedDeriv_fun_add ((hterm _ _).add (hterm _ _)) (hterm _ _),
    iteratedDeriv_fun_add (hterm _ _) (hterm _ _),
    iteratedDeriv_two_sq_add, iteratedDeriv_two_sq_add, iteratedDeriv_two_sq_add]
  fin_cases j <;> norm_num

/-- Non-vacuity witness for spatially varying media: there exist a non-constant strictly positive
subsurface velocity field `v(x, z) = 1 + x² + z²`, source `s(x, z, t) = 4 - 2 / (1 + x² + z²)²`,
and `C²` wavefield `p(x, z, t) = x² + z² + t²` solving the 2D acoustic wave equation. -/
theorem exists_variableVelocity_acousticWaveSolution :
    ∃ (v : SubsurfaceVelocity) (s p : SpacetimeWavefield),
      (¬ ∃ c : ℝ, ∀ x, v x = c) ∧ IsAcousticWaveSolution v s p := by
  let v : SubsurfaceVelocity := fun x ↦ 1 + x 0 ^ 2 + x 1 ^ 2
  let s : SpacetimeWavefield := fun q ↦ 4 - 2 / (1 + q 0 ^ 2 + q 1 ^ 2) ^ 2
  let p : SpacetimeWavefield := fun q ↦ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2
  refine ⟨v, s, p, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc (EuclideanSpace.single 0 (1 : ℝ))
    simp only [v, PiLp.zero_apply, PiLp.single_apply] at h0 h1
    norm_num at h0 h1
    linarith
  · intro x
    dsimp only [v]
    positivity
  · exact (((coord_contDiff 0).pow 2).add ((coord_contDiff 1).pow 2)).add
      ((coord_contDiff 2).pow 2)
  · intro q
    rw [acousticWaveOp_apply, secondPartialDeriv_sum_sq q 0, secondPartialDeriv_sum_sq q 1,
      secondPartialDeriv_sum_sq q 2]
    simp only [v, s, spatialCoords_apply, Fin.castSucc_zero, Fin.castSucc_one]
    ring

end AcousticWavePDE

section OpenFWISpaces

/-- Discretized two-dimensional subsurface velocity grid `(1, nDepth, nRecv)` endowed with the
standard Euclidean inner product and `L²` norm. -/
abbrev VelocityGrid (nDepth nRecv : ℕ) : Type :=
  EuclideanSpace ℝ (Fin 1 × Fin nDepth × Fin nRecv)

/-- Discretized multi-source seismic waveform grid `(nSrc, nTime, nRecv)` endowed with the
standard Euclidean inner product and `L²` norm. -/
abbrev WaveformGrid (nSrc nTime nRecv : ℕ) : Type :=
  EuclideanSpace ℝ (Fin nSrc × Fin nTime × Fin nRecv)

/-- Discretized three-dimensional feature-map latent tensor space `(nChan, nH, nW)` endowed with
the standard Euclidean inner product and `L²` norm. -/
abbrev LatentGrid (nChan nH nW : ℕ) : Type :=
  EuclideanSpace ℝ (Fin nChan × Fin nH × Fin nW)

/-- Standard OpenFWI velocity map Hilbert space of tensor shape `(1, 70, 70)`. -/
abbrev openFwiVelocitySpace : Type := VelocityGrid 70 70

/-- Standard OpenFWI seismic waveform Hilbert space of tensor shape `(5, 1000, 70)`. -/
abbrev openFwiWaveformSpace : Type := WaveformGrid 5 1000 70

/-- Standard OpenFWI spatial latent representation Hilbert space of tensor shape `(128, 70, 70)`. -/
abbrev openFwiLatentSpace : Type := LatentGrid 128 70 70

/-- Bottleneck latent representation Hilbert space of tensor shape `(512, 1, 1)`. -/
abbrev bottleneckLatentSpace : Type := LatentGrid 512 1 1

/-- Exact real vector-space dimension of `VelocityGrid nDepth nRecv`. -/
theorem finrank_velocityGrid (nDepth nRecv : ℕ) :
    Module.finrank ℝ (VelocityGrid nDepth nRecv) = nDepth * nRecv := by
  simp [VelocityGrid]

/-- Exact real vector-space dimension of `WaveformGrid nSrc nTime nRecv`. -/
theorem finrank_waveformGrid (nSrc nTime nRecv : ℕ) :
    Module.finrank ℝ (WaveformGrid nSrc nTime nRecv) = nSrc * nTime * nRecv := by
  simp [WaveformGrid, mul_assoc]

/-- Exact real vector-space dimension of `LatentGrid nChan nH nW`. -/
theorem finrank_latentGrid (nChan nH nW : ℕ) :
    Module.finrank ℝ (LatentGrid nChan nH nW) = nChan * nH * nW := by
  simp [LatentGrid, mul_assoc]

/-- Exact dimension `4900` of the OpenFWI velocity Hilbert space `(1, 70, 70)`. -/
theorem finrank_openFwiVelocitySpace :
    Module.finrank ℝ openFwiVelocitySpace = 4900 := by
  simpa only [openFwiVelocitySpace] using finrank_velocityGrid 70 70

/-- Exact dimension `350000` of the OpenFWI seismic waveform Hilbert space `(5, 1000, 70)`. -/
theorem finrank_openFwiWaveformSpace :
    Module.finrank ℝ openFwiWaveformSpace = 350000 := by
  simpa only [openFwiWaveformSpace] using finrank_waveformGrid 5 1000 70

/-- Exact dimension `627200` of the OpenFWI spatial latent Hilbert space `(128, 70, 70)`. -/
theorem finrank_openFwiLatentSpace :
    Module.finrank ℝ openFwiLatentSpace = 627200 := by
  simpa only [openFwiLatentSpace] using finrank_latentGrid 128 70 70

/-- Exact dimension `512` of the bottleneck latent Hilbert space `(512, 1, 1)`. -/
theorem finrank_bottleneckLatentSpace :
    Module.finrank ℝ bottleneckLatentSpace = 512 := by
  simpa only [bottleneckLatentSpace] using finrank_latentGrid 512 1 1

/-- Non-degeneracy witness establishing that all four OpenFWI Euclidean Hilbert spaces are
nontrivial and admit explicit nonzero unit-entry grids with exact `L²` norms. -/
theorem openFwiSpaces_nontrivial_witnesses :
    (Nontrivial openFwiVelocitySpace ∧
      ∃ v : openFwiVelocitySpace, v ≠ 0 ∧ ‖v‖ ^ 2 = 4900) ∧
    (Nontrivial openFwiWaveformSpace ∧
      ∃ p : openFwiWaveformSpace, p ≠ 0 ∧ ‖p‖ ^ 2 = 350000) ∧
    (Nontrivial openFwiLatentSpace ∧
      ∃ z : openFwiLatentSpace, z ≠ 0 ∧ ‖z‖ ^ 2 = 627200) ∧
    (Nontrivial bottleneckLatentSpace ∧
      ∃ b : bottleneckLatentSpace, b ≠ 0 ∧ ‖b‖ ^ 2 = 512) := by
  refine ⟨⟨inferInstance, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), ?_, ?_⟩,
    ⟨inferInstance, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), ?_, ?_⟩,
    ⟨inferInstance, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), ?_, ?_⟩,
    ⟨inferInstance, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), ?_, ?_⟩⟩
  all_goals first
    | (intro h; have h0 := congrArg (fun f ↦ f (0, 0, 0)) h; simp at h0)
    | simp [EuclideanSpace.real_norm_sq_eq]

end OpenFWISpaces

end Papers.arxiv_2410_11247
