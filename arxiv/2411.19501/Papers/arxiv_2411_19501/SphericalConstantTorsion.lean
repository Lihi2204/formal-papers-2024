module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "A Characterization of Curves
   that Lie on a Totally Umbilical Surface of a Space Form", arXiv:2411.19501,
   https://arxiv.org/abs/2411.19501. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19501.SpaceFormSurfaces

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Constant-Torsion Curves on the Geodesic Sphere $U^s_{(0,0,0,1), 1/2} \subset \mathbb{S}^3$

This module formalizes the spherical geodesic-sphere constant-torsion example in Section 3 of
`arXiv:2411.19501` (`characterization-curve-v3.tex`, lines 440–482)
under standard Lean axioms, built on `Papers.arxiv_2411_19501.SpaceFormSurfaces`:

1. **Geodesic sphere identification and spherical coordinates** (`\eqref{as}`, `\eqref{ss2}`):
   - Radius `sphGeodesicSphereRadius = √3 / 2`, geodesic-sphere witness
     `isSphGeodesicSphere_half`, mean curvature `abs_sphMeanCurvature_half`, and the homeomorphism
     `sphGeodesicSphereSliceEquiv` onto `Metric.sphere 0 (√3 / 2)` in `EuclideanSpace ℝ (Fin 3)`.
   - Spherical-coordinate curve `sphGeodesicSphereCurve`, its containment
     `sphGeodesicSphereCurve_mem_umbilical`, and the unit-speed equivalence
     `sphGeodesicSphereCurve_unitSpeed_iff` (`φ'^2 + θ'^2 cos^2 φ = 4 / 3`).
2. **Exact curvature relation and missing `+ 1 / 3` term** (`\eqref{ks2}`):
   - Verbatim left-hand side `printedKs2LHS` and the exact identity
     `four_div_three_mul_curvature_sq_eq_printedKs2LHS_add_one_third` proving
     `(4 / 3) * κ^2 = printedKs2LHS + 1 / 3`.
3. **Counterexamples and repaired constant-torsion characterization** (Remark 3.2(1), Figure 3):
   - Pointwise equator counterexample `equator_ks2_discrepancy_counterexample`.
   - Non-vacuous $C^4$ counterexample `exists_printedKs2_nonconstant_torsion_counterexample` to the
     printed equation `\eqref{ks2}` (solving the spherical Darboux ODE via
     `TauCeti.dysonSeriesLeft` with Figure 3's initial conditions).
   - Repaired equivalence `repaired_ks2_iff_curvature`, constant-torsion theorem
     `repaired_remark_3_2_const_torsion`, and genuine constant-torsion solution
     `exists_repairedKs2_const_torsion_solution`.

## Main declarations

- `Papers.arxiv_2411_19501.sphGeodesicSphereRadius`,
  `Papers.arxiv_2411_19501.isSphGeodesicSphere_half`,
  `Papers.arxiv_2411_19501.abs_sphMeanCurvature_half`,
  `Papers.arxiv_2411_19501.sphGeodesicSphereSliceEquiv`
- `Papers.arxiv_2411_19501.sphGeodesicSphereCurve`,
  `Papers.arxiv_2411_19501.sphGeodesicSphereCurve_mem_umbilical`,
  `Papers.arxiv_2411_19501.sphGeodesicSphereCurve_unitSpeed_iff`
- `Papers.arxiv_2411_19501.printedKs2LHS`,
  `Papers.arxiv_2411_19501.four_div_three_mul_curvature_sq_eq_printedKs2LHS_add_one_third`
- `Papers.arxiv_2411_19501.equator_ks2_discrepancy_counterexample`,
  `Papers.arxiv_2411_19501.exists_printedKs2_nonconstant_torsion_counterexample`,
  `Papers.arxiv_2411_19501.repaired_ks2_iff_curvature`,
  `Papers.arxiv_2411_19501.repaired_remark_3_2_const_torsion`,
  `Papers.arxiv_2411_19501.exists_repairedKs2_const_torsion_solution`

## Source correspondence

- `characterization-curve-v3.tex`:
  - Section 3 (lines 440–454, `\eqref{as}`, `\eqref{ss2}`): `sphGeodesicSphereRadius`,
    `isSphGeodesicSphere_half`, `abs_sphMeanCurvature_half`, `sphGeodesicSphereSliceEquiv`,
    `sphGeodesicSphereCurve`, `sphGeodesicSphereCurve_mem_umbilical`,
    `sphGeodesicSphereCurve_unitSpeed_iff`.
  - Section 3 (lines 455–481, `\eqref{ks2}`, Remark 3.2(1), Figure 3): `printedKs2LHS`,
    `four_div_three_mul_curvature_sq_eq_printedKs2LHS_add_one_third`,
    `equator_ks2_discrepancy_counterexample`,
    `exists_printedKs2_nonconstant_torsion_counterexample`, `repaired_ks2_iff_curvature`,
    `repaired_remark_3_2_const_torsion`, `exists_repairedKs2_const_torsion_solution`.

## Formalization Notes

- In `arXiv:2411.19501` (Section 3, lines 460–466, `\eqref{ks2}`), expressing
  $\frac{4}{3}\kappa^2 = \frac{4}{9\sin^2(\tau s)}$ in spherical coordinates $(\varphi, \theta)$ on
  $U^s_{(0,0,0,1), 1/2}$ omits the constant term $+\frac{1}{3}$ arising from the fourth ambient
  coordinate $\frac{1}{2}$ of $\alpha'' + \alpha$
  (`four_div_three_mul_curvature_sq_eq_printedKs2LHS_add_one_third`). Consequently, the unadjusted
  equation `\eqref{ks2}` neither holds along the unit-speed equator with $\kappa = 1/\sqrt{3}$
  (`equator_ks2_discrepancy_counterexample`) nor ensures constant torsion for its $C^4$ solutions
  (`exists_printedKs2_nonconstant_torsion_counterexample`). Adding $+\frac{1}{3}$ to the left-hand
  side of `\eqref{ks2}` restores both equivalence with $\kappa(s) = (\sqrt{3}\sin(\tau s))^{-1}$
  and constant torsion $\pm \tau$ (`repaired_ks2_iff_curvature`,
  `repaired_remark_3_2_const_torsion`, `exists_repairedKs2_const_torsion_solution`).
-/

public section

namespace Papers.arxiv_2411_19501

open scoped BigOperators ContDiff Matrix
open Set

/-! ### 1. Geodesic Sphere `U^s_{(0,0,0,1), 1/2}` and Spherical-Coordinate Curves -/

section GeodesicSphere

/-- Euclidean radius `R = √3 / 2` of the geodesic sphere `U^s_{(0,0,0,1), 1/2} ⊂ 𝕊³`. -/
@[expose] noncomputable def sphGeodesicSphereRadius : ℝ := Real.sqrt 3 / 2

/-- Definitional unfolding of `sphGeodesicSphereRadius`. -/
theorem sphGeodesicSphereRadius_def : sphGeodesicSphereRadius = Real.sqrt 3 / 2 := rfl

private lemma sphGeodesicSphereRadius_pos : 0 < sphGeodesicSphereRadius := by
  rw [sphGeodesicSphereRadius_def]; positivity

private lemma sphGeodesicSphereRadius_sq : sphGeodesicSphereRadius ^ 2 = 3 / 4 := by
  rw [sphGeodesicSphereRadius_def, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- `U^s_{(0,0,0,1), 1/2}` is a geodesic sphere in `𝕊³`. -/
theorem isSphGeodesicSphere_half : IsSphGeodesicSphere 3 ![0, 0, 0, 1] (1 / 2) := by
  rw [isSphGeodesicSphere_iff, spaceFormInner_three_apply]
  norm_num

/-- Mean curvature magnitude `|H| = 1 / √3` for `U^s_{(0,0,0,1), 1/2}`. -/
theorem abs_sphMeanCurvature_half : |sphMeanCurvature (1 / 2)| = 1 / Real.sqrt 3 := by
  have hsq : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hH : sphMeanCurvature (1 / 2) = 1 / Real.sqrt 3 := by
    rw [sphMeanCurvature_def, hsq]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3]
  rw [hH, abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))]

private lemma mem_sphUmbilicalSurface_half_iff {p : Fin 4 → ℝ} :
    p ∈ sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2) ↔
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = sphGeodesicSphereRadius ^ 2 ∧ p 3 = 1 / 2 := by
  rw [mem_sphUmbilicalSurface_iff, mem_spaceFormQuadric_iff, spaceFormInner_three_apply,
    spaceFormInner_three_apply, sphGeodesicSphereRadius_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    have hp3 : p 3 = 1 / 2 := by linarith
    refine ⟨?_, hp3⟩
    nlinarith [hp3]
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by nlinarith [h1, h2], fun h ↦ by norm_num at h⟩, by linarith [h2]⟩

/-- Canonical homeomorphism identifying `U^s_{(0,0,0,1), 1/2} ⊂ 𝕊³` with the Euclidean sphere
of radius `√3 / 2` in `EuclideanSpace ℝ (Fin 3)` via `(x₁, x₂, x₃, 1/2) ↦ (x₁, x₂, x₃)`. -/
@[expose] noncomputable def sphGeodesicSphereSliceEquiv :
    sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) sphGeodesicSphereRadius where
  toFun p := ⟨WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2], by
    rw [EuclideanSpace.sphere_zero_eq sphGeodesicSphereRadius sphGeodesicSphereRadius_pos.le,
      Set.mem_ofPred_eq, Fin.sum_univ_three]
    exact (mem_sphUmbilicalSurface_half_iff.mp p.2).1⟩
  invFun q := ⟨![q.1 0, q.1 1, q.1 2, 1 / 2], by
    rw [mem_sphUmbilicalSurface_half_iff]
    refine ⟨?_, rfl⟩
    simpa [EuclideanSpace.sphere_zero_eq sphGeodesicSphereRadius sphGeodesicSphereRadius_pos.le,
      Fin.sum_univ_three] using q.2⟩
  left_inv p := by
    refine Subtype.ext ?_
    have hp3 : p.1 3 = 1 / 2 := (mem_sphUmbilicalSurface_half_iff.mp p.2).2
    ext i; fin_cases i
    · rfl
    · rfl
    · rfl
    · exact hp3.symm
  right_inv q := by
    refine Subtype.ext ?_
    ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ ?_)).subtype_mk _
    fin_cases i
    · change Continuous fun p : sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2) ↦ p.1 0
      exact (continuous_apply 0).comp continuous_subtype_val
    · change Continuous fun p : sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2) ↦ p.1 1
      exact (continuous_apply 1).comp continuous_subtype_val
    · change Continuous fun p : sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2) ↦ p.1 2
      exact (continuous_apply 2).comp continuous_subtype_val
  continuous_invFun := by
    refine (continuous_pi fun i ↦ ?_).subtype_mk _
    have hcont : Continuous fun q :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) sphGeodesicSphereRadius ↦
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)) q.1 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).continuous.comp continuous_subtype_val
    fin_cases i
    · change Continuous fun q :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) sphGeodesicSphereRadius ↦
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)) q.1) 0
      exact (continuous_apply 0).comp hcont
    · change Continuous fun q :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) sphGeodesicSphereRadius ↦
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)) q.1) 1
      exact (continuous_apply 1).comp hcont
    · change Continuous fun q :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) sphGeodesicSphereRadius ↦
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)) q.1) 2
      exact (continuous_apply 2).comp hcont
    · change Continuous fun _ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) sphGeodesicSphereRadius ↦ (1 / 2 : ℝ)
      exact continuous_const

/-- Evaluation formula for `sphGeodesicSphereSliceEquiv`. -/
@[simp] theorem sphGeodesicSphereSliceEquiv_apply
    (p : sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2)) :
    (sphGeodesicSphereSliceEquiv p).1 = WithLp.toLp 2 ![p.1 0, p.1 1, p.1 2] := rfl

/-- Evaluation formula for `sphGeodesicSphereSliceEquiv.symm`. -/
@[simp] theorem sphGeodesicSphereSliceEquiv_symm_apply
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) sphGeodesicSphereRadius) :
    (sphGeodesicSphereSliceEquiv.symm q).1 = ![q.1 0, q.1 1, q.1 2, 1 / 2] := rfl

/-- Spherical-coordinate curve lifted to the geodesic sphere `U^s_{(0,0,0,1), 1/2} ⊂ 𝕊³`. -/
@[expose] noncomputable def sphGeodesicSphereCurve (φ θ : ℝ → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ![sphGeodesicSphereRadius * Real.cos (φ s) * Real.cos (θ s),
    sphGeodesicSphereRadius * Real.cos (φ s) * Real.sin (θ s),
    sphGeodesicSphereRadius * Real.sin (φ s),
    1 / 2]

/-- Definitional unfolding of `sphGeodesicSphereCurve`. -/
theorem sphGeodesicSphereCurve_def (φ θ : ℝ → ℝ) (s : ℝ) :
    sphGeodesicSphereCurve φ θ s =
      ![sphGeodesicSphereRadius * Real.cos (φ s) * Real.cos (θ s),
        sphGeodesicSphereRadius * Real.cos (φ s) * Real.sin (θ s),
        sphGeodesicSphereRadius * Real.sin (φ s),
        1 / 2] := rfl

/-- Every spherical-coordinate curve `sphGeodesicSphereCurve φ θ` lies in
`U^s_{(0,0,0,1), 1/2}`. -/
theorem sphGeodesicSphereCurve_mem_umbilical (φ θ : ℝ → ℝ) (s : ℝ) :
    sphGeodesicSphereCurve φ θ s ∈ sphUmbilicalSurface ![0, 0, 0, 1] (1 / 2) := by
  rw [mem_sphUmbilicalSurface_half_iff, sphGeodesicSphereCurve_def]
  refine ⟨?_, rfl⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Real.cos_sq_add_sin_sq (φ s)
  have h2 := Real.cos_sq_add_sin_sq (θ s)
  linear_combination (sphGeodesicSphereRadius ^ 2 * Real.cos (φ s) ^ 2) * h2 +
    (sphGeodesicSphereRadius ^ 2) * h1

private noncomputable def sphEr (φ θ : ℝ → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ![Real.cos (φ s) * Real.cos (θ s), Real.cos (φ s) * Real.sin (θ s), Real.sin (φ s), 0]

private noncomputable def sphEphi (φ θ : ℝ → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ![-Real.sin (φ s) * Real.cos (θ s), -Real.sin (φ s) * Real.sin (θ s), Real.cos (φ s), 0]

private noncomputable def sphEtheta (θ : ℝ → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ![-Real.sin (θ s), Real.cos (θ s), 0, 0]

private lemma sphGeodesicSphereCurve_eq_frame (φ θ : ℝ → ℝ) (s : ℝ) :
    sphGeodesicSphereCurve φ θ s =
      sphGeodesicSphereRadius • sphEr φ θ s + ![0, 0, 0, 1 / 2] := by
  rw [sphGeodesicSphereCurve_def]
  ext i; fin_cases i <;> simp [sphEr] <;> ring

private lemma sphFrame_orthonormal (φ θ : ℝ → ℝ) (s : ℝ) :
    spaceFormInner 1 (sphEr φ θ s) (sphEr φ θ s) = 1 ∧
    spaceFormInner 1 (sphEphi φ θ s) (sphEphi φ θ s) = 1 ∧
    spaceFormInner 1 (sphEtheta θ s) (sphEtheta θ s) = 1 ∧
    spaceFormInner 1 (sphEr φ θ s) (sphEphi φ θ s) = 0 ∧
    spaceFormInner 1 (sphEr φ θ s) (sphEtheta θ s) = 0 ∧
    spaceFormInner 1 (sphEphi φ θ s) (sphEtheta θ s) = 0 ∧
    spaceFormInner 1 (sphEr φ θ s) ![0, 0, 0, 1 / 2] = 0 ∧
    spaceFormInner 1 (sphEphi φ θ s) ![0, 0, 0, 1 / 2] = 0 ∧
    spaceFormInner 1 (sphEtheta θ s) ![0, 0, 0, 1 / 2] = 0 := by
  have hφ := Real.cos_sq_add_sin_sq (φ s)
  have hθ := Real.cos_sq_add_sin_sq (θ s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [spaceFormInner_three_apply]
    simp only [sphEr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.cos (φ s) ^ 2 * hθ + hφ
  · rw [spaceFormInner_three_apply]
    simp only [sphEphi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination Real.sin (φ s) ^ 2 * hθ + hφ
  · rw [spaceFormInner_three_apply]
    simp only [sphEtheta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hθ
  · rw [spaceFormInner_three_apply]
    simp only [sphEr, sphEphi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -(Real.cos (φ s) * Real.sin (φ s)) * hθ
  · rw [spaceFormInner_three_apply]
    simp only [sphEr, sphEtheta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [spaceFormInner_three_apply]
    simp only [sphEphi, sphEtheta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · rw [spaceFormInner_three_apply]; simp [sphEr]
  · rw [spaceFormInner_three_apply]; simp [sphEphi]
  · rw [spaceFormInner_three_apply]; simp [sphEtheta]

private lemma hasDerivAt_vec4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ s : ℝ}
    (h₀ : HasDerivAt f₀ d₀ s) (h₁ : HasDerivAt f₁ d₁ s)
    (h₂ : HasDerivAt f₂ d₂ s) (h₃ : HasDerivAt f₃ d₃ s) :
    HasDerivAt (fun t ↦ ![f₀ t, f₁ t, f₂ t, f₃ t]) ![d₀, d₁, d₂, d₃] s := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

private lemma hasDerivAt_sphEr {φ θ : ℝ → ℝ} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ s) (hθ : DifferentiableAt ℝ θ s) :
    HasDerivAt (sphEr φ θ)
      (deriv φ s • sphEphi φ θ s + (deriv θ s * Real.cos (φ s)) • sphEtheta θ s) s := by
  have hdφ := hφ.hasDerivAt
  have hdθ := hθ.hasDerivAt
  refine (hasDerivAt_vec4 (hdφ.cos.mul hdθ.cos) (hdφ.cos.mul hdθ.sin) hdφ.sin
    (hasDerivAt_const s 0)).congr_deriv ?_
  ext i; fin_cases i <;> simp [sphEphi, sphEtheta] <;> ring

private lemma hasDerivAt_sphEphi {φ θ : ℝ → ℝ} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ s) (hθ : DifferentiableAt ℝ θ s) :
    HasDerivAt (sphEphi φ θ)
      (-(deriv φ s) • sphEr φ θ s - (deriv θ s * Real.sin (φ s)) • sphEtheta θ s) s := by
  have hdφ := hφ.hasDerivAt
  have hdθ := hθ.hasDerivAt
  refine (hasDerivAt_vec4 (hdφ.sin.neg.mul hdθ.cos) (hdφ.sin.neg.mul hdθ.sin) hdφ.cos
    (hasDerivAt_const s 0)).congr_deriv ?_
  ext i; fin_cases i <;> simp [sphEr, sphEtheta] <;> ring

private lemma hasDerivAt_sphEtheta {φ θ : ℝ → ℝ} {s : ℝ} (hθ : DifferentiableAt ℝ θ s) :
    HasDerivAt (sphEtheta θ)
      (-(deriv θ s * Real.cos (φ s)) • sphEr φ θ s +
        (deriv θ s * Real.sin (φ s)) • sphEphi φ θ s) s := by
  have hdθ := hθ.hasDerivAt
  have hcs := Real.cos_sq_add_sin_sq (φ s)
  refine (hasDerivAt_vec4 hdθ.sin.neg hdθ.cos (hasDerivAt_const s 0)
    (hasDerivAt_const s 0)).congr_deriv ?_
  ext i; fin_cases i <;> simp [sphEr, sphEphi]
  · linear_combination (deriv θ s * Real.cos (θ s)) * hcs
  · linear_combination (deriv θ s * Real.sin (θ s)) * hcs
  · ring

private lemma hasDerivAt_sphGeodesicSphereCurve {φ θ : ℝ → ℝ} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ s) (hθ : DifferentiableAt ℝ θ s) :
    HasDerivAt (sphGeodesicSphereCurve φ θ)
      ((sphGeodesicSphereRadius * deriv φ s) • sphEphi φ θ s +
        (sphGeodesicSphereRadius * deriv θ s * Real.cos (φ s)) • sphEtheta θ s) s := by
  rw [funext (sphGeodesicSphereCurve_eq_frame φ θ)]
  have hd := ((hasDerivAt_sphEr hφ hθ).const_smul sphGeodesicSphereRadius).add
    (hasDerivAt_const s (![0, 0, 0, 1 / 2] : Fin 4 → ℝ))
  refine hd.congr_deriv ?_
  rw [add_zero, smul_add, smul_smul, smul_smul, mul_assoc sphGeodesicSphereRadius]

/-- Unit-speed condition in spherical coordinates on `U^s_{(0,0,0,1), 1/2}`:
`⟨α'(s), α'(s)⟩₁ = 1 ↔ φ'(s)^2 + θ'(s)^2 cos^2(φ(s)) = 4 / 3`. -/
theorem sphGeodesicSphereCurve_unitSpeed_iff {φ θ : ℝ → ℝ} {s : ℝ}
    (hφ : DifferentiableAt ℝ φ s) (hθ : DifferentiableAt ℝ θ s) :
    spaceFormInner 1 (deriv (sphGeodesicSphereCurve φ θ) s)
        (deriv (sphGeodesicSphereCurve φ θ) s) = 1 ↔
      deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2 = 4 / 3 := by
  obtain ⟨_, hEφ, hEθ, _, _, hEφθ, _⟩ := sphFrame_orthonormal φ θ s
  have hθφ : spaceFormInner 1 (sphEtheta θ s) (sphEphi φ θ s) = 0 := by
    rw [spaceFormInner_comm]; exact hEφθ
  rw [(hasDerivAt_sphGeodesicSphereCurve hφ hθ).deriv]
  simp only [spaceFormInner_add_left, spaceFormInner_add_right, spaceFormInner_smul_left,
    spaceFormInner_smul_right, hEφ, hEθ, hEφθ, hθφ]
  have hR2 := sphGeodesicSphereRadius_sq
  have hval : (sphGeodesicSphereRadius * deriv φ s) * (sphGeodesicSphereRadius * deriv φ s * 1 +
      sphGeodesicSphereRadius * deriv θ s * Real.cos (φ s) * 0) +
      (sphGeodesicSphereRadius * deriv θ s * Real.cos (φ s)) *
        (sphGeodesicSphereRadius * deriv φ s * 0 +
          sphGeodesicSphereRadius * deriv θ s * Real.cos (φ s) * 1) =
      (3 / 4 : ℝ) * (deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2) := by
    calc
      _ = sphGeodesicSphereRadius ^ 2 * (deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2) := by
        ring
      _ = (3 / 4 : ℝ) * (deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2) := by rw [hR2]
  rw [hval]
  constructor <;> intro h <;> linarith

end GeodesicSphere

/-! ### 2. Unadjusted Curvature Left-Hand Side and Exact `+ 1 / 3` Identity -/

section CurvatureIdentity

/-- Unadjusted spherical-coordinate curvature left-hand side on `U^s_{(0,0,0,1), 1/2}`. -/
@[expose] noncomputable def printedKs2LHS (φ θ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.cos (φ s) ^ 2 * deriv (deriv θ) s ^ 2 +
    deriv (deriv φ) s ^ 2 -
    2 * deriv θ s * deriv (deriv θ) s * deriv φ s * Real.sin (2 * φ s) +
    deriv θ s ^ 2 * Real.sin (2 * φ s) * deriv (deriv φ) s -
    deriv θ s ^ 2 * (deriv φ s ^ 2 * (Real.cos (2 * φ s) - 3) + Real.cos (2 * φ s) + 1) +
    deriv θ s ^ 4 * Real.cos (φ s) ^ 2 +
    deriv φ s ^ 4 - 2 * deriv φ s ^ 2 + 1

/-- Definitional unfolding of `printedKs2LHS`. -/
theorem printedKs2LHS_def (φ θ : ℝ → ℝ) (s : ℝ) :
    printedKs2LHS φ θ s =
      Real.cos (φ s) ^ 2 * deriv (deriv θ) s ^ 2 +
        deriv (deriv φ) s ^ 2 -
        2 * deriv θ s * deriv (deriv θ) s * deriv φ s * Real.sin (2 * φ s) +
        deriv θ s ^ 2 * Real.sin (2 * φ s) * deriv (deriv φ) s -
        deriv θ s ^ 2 * (deriv φ s ^ 2 * (Real.cos (2 * φ s) - 3) + Real.cos (2 * φ s) + 1) +
        deriv θ s ^ 4 * Real.cos (φ s) ^ 2 +
        deriv φ s ^ 4 - 2 * deriv φ s ^ 2 + 1 := rfl

private lemma sum_of_squares_eq_printedKs2LHS (φ θ : ℝ → ℝ) (s : ℝ) :
    (1 - deriv φ s ^ 2 - deriv θ s ^ 2 * Real.cos (φ s) ^ 2) ^ 2 +
      (deriv (deriv φ) s + deriv θ s ^ 2 * Real.sin (φ s) * Real.cos (φ s)) ^ 2 +
      (deriv (deriv θ) s * Real.cos (φ s) - 2 * deriv φ s * deriv θ s * Real.sin (φ s)) ^ 2 =
      printedKs2LHS φ θ s := by
  rw [printedKs2LHS_def, Real.sin_two_mul, Real.cos_two_mul]
  have hcs : Real.cos (φ s) ^ 2 + Real.sin (φ s) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ s)
  linear_combination (deriv θ s ^ 4 * Real.cos (φ s) ^ 2 + 4 * deriv φ s ^ 2 * deriv θ s ^ 2) *
    hcs

private lemma curveCovAccel_sphGeodesicSphereCurve {φ θ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hφ : ContDiffOn ℝ 2 φ I) (hθ : ContDiffOn ℝ 2 θ I)
    (hss2 : ∀ u ∈ I, deriv φ u ^ 2 + deriv θ u ^ 2 * Real.cos (φ u) ^ 2 = 4 / 3)
    {s : ℝ} (hs : s ∈ I) :
    curveCovAccel 1 (sphGeodesicSphereCurve φ θ) s =
      sphGeodesicSphereRadius •
        ((1 - deriv φ s ^ 2 - deriv θ s ^ 2 * Real.cos (φ s) ^ 2) • sphEr φ θ s +
         (deriv (deriv φ) s + deriv θ s ^ 2 * Real.sin (φ s) * Real.cos (φ s)) •
           sphEphi φ θ s +
         (deriv (deriv θ) s * Real.cos (φ s) - 2 * deriv φ s * deriv θ s * Real.sin (φ s)) •
           sphEtheta θ s) +
        ![0, 0, 0, 1 / 2] := by
  have hφ_diff : ∀ u ∈ I, DifferentiableAt ℝ φ u := fun u hu ↦
    (hφ.contDiffAt (hI.mem_nhds hu)).differentiableAt (by norm_num)
  have hθ_diff : ∀ u ∈ I, DifferentiableAt ℝ θ u := fun u hu ↦
    (hθ.contDiffAt (hI.mem_nhds hu)).differentiableAt (by norm_num)
  have hφ'_diff : DifferentiableAt ℝ (deriv φ) s :=
    ((hφ.deriv_of_isOpen hI (by norm_num)).contDiffAt (hI.mem_nhds hs)).differentiableAt
      one_ne_zero
  have hθ'_diff : DifferentiableAt ℝ (deriv θ) s :=
    ((hθ.deriv_of_isOpen hI (by norm_num)).contDiffAt (hI.mem_nhds hs)).differentiableAt
      one_ne_zero
  have hd_eq : ∀ u ∈ I, deriv (sphGeodesicSphereCurve φ θ) u =
      (sphGeodesicSphereRadius * deriv φ u) • sphEphi φ θ u +
        (sphGeodesicSphereRadius * deriv θ u * Real.cos (φ u)) • sphEtheta θ u := fun u hu ↦
    (hasDerivAt_sphGeodesicSphereCurve (hφ_diff u hu) (hθ_diff u hu)).deriv
  have hev : deriv (sphGeodesicSphereCurve φ θ) =ᶠ[nhds s]
      fun u ↦ (sphGeodesicSphereRadius * deriv φ u) • sphEphi φ θ u +
        (sphGeodesicSphereRadius * deriv θ u * Real.cos (φ u)) • sphEtheta θ u :=
    Filter.eventually_of_mem (hI.mem_nhds hs) hd_eq
  have hc1 : HasDerivAt (fun u ↦ sphGeodesicSphereRadius * deriv φ u)
      (sphGeodesicSphereRadius * deriv (deriv φ) s) s :=
    hφ'_diff.hasDerivAt.const_mul sphGeodesicSphereRadius
  have hc2 : HasDerivAt (fun u ↦ sphGeodesicSphereRadius * deriv θ u * Real.cos (φ u))
      ((sphGeodesicSphereRadius * deriv (deriv θ) s) * Real.cos (φ s) +
        (sphGeodesicSphereRadius * deriv θ s) * (-Real.sin (φ s) * deriv φ s)) s :=
    (hθ'_diff.hasDerivAt.const_mul sphGeodesicSphereRadius).mul (hφ_diff s hs).hasDerivAt.cos
  have ht1 := hc1.smul (hasDerivAt_sphEphi (hφ_diff s hs) (hθ_diff s hs))
  have ht2 := hc2.smul (hasDerivAt_sphEtheta (φ := φ) (hθ_diff s hs))
  have hd2 := (ht1.add ht2).congr_of_eventuallyEq hev
  have htan : ∀ᶠ u in nhds s,
      IsTangentAt 1 (sphGeodesicSphereCurve φ θ u) (deriv (sphGeodesicSphereCurve φ θ) u) :=
    Filter.eventually_of_mem (hI.mem_nhds hs) fun u hu ↦
      isTangentAt_deriv_of_mem_spaceFormQuadric
        (Filter.Eventually.of_forall fun v ↦ (sphGeodesicSphereCurve_mem_umbilical φ θ v).1)
        (hasDerivAt_sphGeodesicSphereCurve (hφ_diff u hu)
          (hθ_diff u hu)).differentiableAt.hasDerivAt
  have hunit : spaceFormInner 1 (deriv (sphGeodesicSphereCurve φ θ) s)
      (deriv (sphGeodesicSphereCurve φ θ) s) = 1 :=
    (sphGeodesicSphereCurve_unitSpeed_iff (hφ_diff s hs) (hθ_diff s hs)).mpr (hss2 s hs)
  rw [curveCovAccel_def, spaceFormCovDeriv_deriv_of_unitSpeed
    (hasDerivAt_sphGeodesicSphereCurve (hφ_diff s hs) (hθ_diff s hs)).differentiableAt.hasDerivAt
    hd2.differentiableAt.hasDerivAt htan hunit, hd2.deriv, sphGeodesicSphereCurve_eq_frame,
    one_smul]
  simp only [smul_sub, smul_add, neg_smul, smul_neg, smul_smul, sq]
  module

/-- **Exact curvature discrepancy identity**: along any `C^2` curve in
`U^s_{(0,0,0,1), 1/2}` satisfying `φ'^2 + θ'^2 cos^2 φ = 4 / 3`,
`(4 / 3) * κ(s)^2 = printedKs2LHS φ θ s + 1 / 3`. -/
theorem four_div_three_mul_curvature_sq_eq_printedKs2LHS_add_one_third
    {φ θ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hφ : ContDiffOn ℝ 2 φ I) (hθ : ContDiffOn ℝ 2 θ I)
    (hss2 : ∀ u ∈ I, deriv φ u ^ 2 + deriv θ u ^ 2 * Real.cos (φ u) ^ 2 = 4 / 3)
    {s : ℝ} (hs : s ∈ I) :
    (4 / 3 : ℝ) * spaceFormCurvature 1 (sphGeodesicSphereCurve φ θ) s ^ 2 =
      printedKs2LHS φ θ s + 1 / 3 := by
  obtain ⟨hEr, hEφ, hEθ, hErφ, hErθ, hEφθ, hEr4, hEφ4, hEθ4⟩ := sphFrame_orthonormal φ θ s
  have hφr : spaceFormInner 1 (sphEphi φ θ s) (sphEr φ θ s) = 0 := by
    rw [spaceFormInner_comm]; exact hErφ
  have hθr : spaceFormInner 1 (sphEtheta θ s) (sphEr φ θ s) = 0 := by
    rw [spaceFormInner_comm]; exact hErθ
  have hθφ : spaceFormInner 1 (sphEtheta θ s) (sphEphi φ θ s) = 0 := by
    rw [spaceFormInner_comm]; exact hEφθ
  have h4Er : spaceFormInner 1 ![0, 0, 0, 1 / 2] (sphEr φ θ s) = 0 := by
    rw [spaceFormInner_comm]; exact hEr4
  have h4Eφ : spaceFormInner 1 ![0, 0, 0, 1 / 2] (sphEphi φ θ s) = 0 := by
    rw [spaceFormInner_comm]; exact hEφ4
  have h4Eθ : spaceFormInner 1 ![0, 0, 0, 1 / 2] (sphEtheta θ s) = 0 := by
    rw [spaceFormInner_comm]; exact hEθ4
  have h44 : spaceFormInner 1 (![0, 0, 0, 1 / 2] : Fin 4 → ℝ) ![0, 0, 0, 1 / 2] = 1 / 4 := by
    rw [spaceFormInner_three_apply]; norm_num
  rw [sq_spaceFormCurvature (Or.inr rfl) (sphGeodesicSphereCurve_mem_umbilical φ θ s).1,
    curveCovAccel_sphGeodesicSphereCurve hI hφ hθ hss2 hs]
  simp only [spaceFormInner_add_left, spaceFormInner_add_right, spaceFormInner_smul_left,
    spaceFormInner_smul_right, hEr, hEφ, hEθ, hErφ, hErθ, hEφθ, hφr, hθr, hθφ,
    hEr4, hEφ4, hEθ4, h4Er, h4Eφ, h4Eθ, h44]
  have hR2 := sphGeodesicSphereRadius_sq
  have hsum := sum_of_squares_eq_printedKs2LHS φ θ s
  linear_combination (4 / 3 * printedKs2LHS φ θ s) * hR2 + (4 / 3 * sphGeodesicSphereRadius ^ 2) *
    hsum

end CurvatureIdentity

/-! ### 3. Spherical Darboux ODE Helper via `TauCeti.dysonSeriesLeft` -/

section SphericalDarbouxODE

private lemma dot3_add_left (u₁ u₂ w : Fin 3 → ℝ) :
    (u₁ 0 + u₂ 0) * w 0 + (u₁ 1 + u₂ 1) * w 1 + (u₁ 2 + u₂ 2) * w 2 =
      (u₁ 0 * w 0 + u₁ 1 * w 1 + u₁ 2 * w 2) + (u₂ 0 * w 0 + u₂ 1 * w 1 + u₂ 2 * w 2) := by ring

private lemma dot3_smul_left (r : ℝ) (u w : Fin 3 → ℝ) :
    (r * u 0) * w 0 + (r * u 1) * w 1 + (r * u 2) * w 2 =
      r * (u 0 * w 0 + u 1 * w 1 + u 2 * w 2) := by ring

private noncomputable def dot3Inner (u : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ u 0 * w 0 + u 1 * w 1 + u 2 * w 2
      map_add' := fun w₁ w₂ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r w ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private noncomputable def dot3CLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := dot3Inner
      map_add' := fun u₁ u₂ ↦ by
        ext w; simp only [dot3Inner, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, add_apply, Pi.add_apply]
        exact dot3_add_left u₁ u₂ w
      map_smul' := fun r u ↦ by
        ext w; simp only [dot3Inner, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, smul_apply, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        exact dot3_smul_left r u w }

private lemma dot3CLM_apply (u w : Fin 3 → ℝ) :
    dot3CLM u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := rfl

private noncomputable def darbouxBaseCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![(2 / Real.sqrt 3) * v 1, -(2 / Real.sqrt 3) * v 0, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> dsimp <;> ring
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> dsimp <;> ring }

private noncomputable def darbouxBendCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![0, v 2, -v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> dsimp <;> ring
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> dsimp <;> ring }

private noncomputable def darbouxOp (k : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  darbouxBaseCLM + k • darbouxBendCLM

private lemma darbouxOp_apply (k : ℝ) (v : Fin 3 → ℝ) :
    darbouxOp k v = ![(2 / Real.sqrt 3) * v 1, -(2 / Real.sqrt 3) * v 0 + k * v 2, -k * v 1] := by
  ext i
  rw [darbouxOp, add_apply, smul_apply]
  simp only [darbouxBaseCLM, darbouxBendCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · simp
  · simp
  · simp

private lemma darbouxOp_skew (k : ℝ) (u w : Fin 3 → ℝ) :
    dot3CLM (darbouxOp k u) w + dot3CLM u (darbouxOp k w) = 0 := by
  rw [dot3CLM_apply, dot3CLM_apply, darbouxOp_apply, darbouxOp_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private noncomputable def fig3InitFrame : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, Real.sqrt 3 / 2, 1 / 2], ![0, -(1 / 2), Real.sqrt 3 / 2]]

private lemma fig3InitFrame_transpose_mul : fig3InitFrameᵀ * fig3InitFrame = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext j k
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp_rw [Matrix.transpose_apply]
  fin_cases j <;> fin_cases k <;> simp [fig3InitFrame] <;> nlinarith [h3]

private lemma vec3_proj_hasDerivAt {f : ℝ → Fin 3 → ℝ} {d : Fin 3 → ℝ} {s : ℝ}
    (hf : HasDerivAt f d s) (i : Fin 3) : HasDerivAt (fun u ↦ f u i) (d i) s :=
  (hasDerivAt_pi.mp hf) i

private lemma exists_spherical_darboux_solution
    {s₀ : ℝ} {J₀ : Set ℝ} (hJ₀ : IsOpen J₀) (hs₀ : s₀ ∈ J₀)
    {κg : ℝ → ℝ} (hκg : ContDiffOn ℝ 3 κg J₀) :
    ∃ (J : Set ℝ) (φ θ : ℝ → ℝ),
      IsOpen J ∧ IsConnected J ∧ J ⊆ J₀ ∧ s₀ ∈ J ∧
      ContDiffOn ℝ 4 φ J ∧ ContDiffOn ℝ 4 θ J ∧
      φ s₀ = 0 ∧ θ s₀ = 0 ∧
      deriv θ s₀ = 1 ∧ deriv φ s₀ = 1 / Real.sqrt 3 ∧
      (∀ s ∈ J, deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2 = 4 / 3) ∧
      (∀ s ∈ J, spaceFormCurvature 1 (sphGeodesicSphereCurve φ θ) s ^ 2 = 1 / 3 + κg s ^ 2) ∧
      (∀ s ∈ J, printedKs2LHS φ θ s = 1 / 9 + (4 / 3) * κg s ^ 2) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hJ₀ s₀ hs₀
  let a : ℝ := s₀ - r / 2
  let b : ℝ := s₀ + r / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hIcc_sub : Icc a b ⊆ J₀ := fun s hs ↦ hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [a, b] at hs; constructor <;> linarith [hs.1, hs.2])
  let clamp : ℝ → ℝ := fun s ↦ max a (min b s)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Icc a b := fun s ↦
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_eq : ∀ s ∈ Ioo a b, clamp s = s := fun s hs ↦ by
    dsimp only [clamp]; rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
  let κgExt : ℝ → ℝ := fun s ↦ κg (clamp s)
  have hκgExt_cont : Continuous κgExt :=
    ((hκg.continuousOn).mono hIcc_sub).comp_continuous hclamp_cont hclamp_mem
  let M : ℝ → (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := fun t ↦ darbouxOp (κgExt (s₀ + t))
  have hM_cont : Continuous M := by
    change Continuous fun t ↦ darbouxBaseCLM + κgExt (s₀ + t) • darbouxBendCLM
    exact continuous_const.add ((hκgExt_cont.comp (continuous_const.add continuous_id)).smul
      continuous_const)
  let Γ := TauCeti.dysonSeriesLeft M
  let Emat : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s i j ↦ (Γ (s - s₀) (fun k ↦ fig3InitFrame k j)) i
  let E₁ : ℝ → Fin 3 → ℝ := fun s j ↦ Emat s 0 j
  let E₂ : ℝ → Fin 3 → ℝ := fun s j ↦ Emat s 1 j
  let E₃ : ℝ → Fin 3 → ℝ := fun s j ↦ Emat s 2 j
  have hcol_hd : ∀ j : Fin 3, ∀ s : ℝ,
      HasDerivAt (fun u ↦ Γ (u - s₀) (fun k ↦ fig3InitFrame k j))
        (darbouxOp (κgExt s) (Γ (s - s₀) (fun k ↦ fig3InitFrame k j))) s := fun j s ↦ by
    have hΓ := (TauCeti.hasDerivAt_dysonSeriesLeft_apply hM_cont (fun k ↦ fig3InitFrame k j)
      (s - s₀)).scomp s ((hasDerivAt_id' s).sub_const s₀)
    refine hΓ.congr_deriv ?_
    dsimp only [Γ, M]
    simp only [one_smul, add_sub_cancel]
  have hE₁_hd : ∀ s : ℝ, HasDerivAt E₁ ((2 / Real.sqrt 3) • E₂ s) s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    have h := vec3_proj_hasDerivAt (hcol_hd j s) 0
    refine h.congr_deriv ?_
    rw [darbouxOp_apply]
    rfl
  have hE₂_hd : ∀ s : ℝ, HasDerivAt E₂ (-(2 / Real.sqrt 3) • E₁ s + κgExt s • E₃ s) s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    have h := vec3_proj_hasDerivAt (hcol_hd j s) 1
    refine h.congr_deriv ?_
    rw [darbouxOp_apply]
    rfl
  have hE₃_hd : ∀ s : ℝ, HasDerivAt E₃ (-(κgExt s) • E₂ s) s := fun s ↦ by
    refine hasDerivAt_pi.mpr fun j ↦ ?_
    have h := vec3_proj_hasDerivAt (hcol_hd j s) 2
    refine h.congr_deriv ?_
    rw [darbouxOp_apply]
    rfl
  have hEmat_s₀ : Emat s₀ = fig3InitFrame := by
    ext i j; simp [Emat, Γ]
  have hE₁_s₀ : E₁ s₀ = ![1, 0, 0] := by
    ext j; change Emat s₀ 0 j = _; rw [hEmat_s₀]; fin_cases j <;> simp [fig3InitFrame]
  have hE₂_s₀ : E₂ s₀ = ![0, Real.sqrt 3 / 2, 1 / 2] := by
    ext j; change Emat s₀ 1 j = _; rw [hEmat_s₀]; fin_cases j <;> simp [fig3InitFrame]
  have hE₃_s₀ : E₃ s₀ = ![0, -(1 / 2), Real.sqrt 3 / 2] := by
    ext j; change Emat s₀ 2 j = _; rw [hEmat_s₀]; fin_cases j <;> simp [fig3InitFrame]
  have hEmat_tmul : ∀ s : ℝ, (Emat s)ᵀ * Emat s = 1 := fun s ↦ by
    ext j k
    have hskew : ∀ r u w, dot3CLM (M r u) w + dot3CLM u (M r w) = 0 := fun r u w ↦
      darbouxOp_skew (κgExt (s₀ + r)) u w
    have hiso := TauCeti.apply_dysonSeriesLeft_apply_dysonSeriesLeft hM_cont dot3CLM hskew
      (s - s₀) (fun i ↦ fig3InitFrame i j) (fun i ↦ fig3InitFrame i k)
    have hlhs : ((Emat s)ᵀ * Emat s) j k =
        dot3CLM (Γ (s - s₀) (fun i ↦ fig3InitFrame i j))
          (Γ (s - s₀) (fun i ↦ fig3InitFrame i k)) := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, dot3CLM_apply]; rfl
    have hrhs : (fig3InitFrameᵀ * fig3InitFrame) j k =
        dot3CLM (fun i ↦ fig3InitFrame i j) (fun i ↦ fig3InitFrame i k) := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, dot3CLM_apply]; rfl
    rw [hlhs, hiso, ← hrhs, fig3InitFrame_transpose_mul]
  have hEmat_mul_t : ∀ s : ℝ, Emat s * (Emat s)ᵀ = 1 := fun s ↦ by
    have hdet : IsUnit (Emat s).det := Matrix.isUnit_det_of_left_inverse (hEmat_tmul s)
    have hinv : (Emat s)⁻¹ = (Emat s)ᵀ := Matrix.inv_eq_left_inv (hEmat_tmul s)
    rw [← hinv]
    exact Matrix.mul_nonsing_inv (Emat s) hdet
  have hE_on : ∀ s : ℝ,
      (E₁ s 0 ^ 2 + E₁ s 1 ^ 2 + E₁ s 2 ^ 2 = 1) ∧
      (E₂ s 0 ^ 2 + E₂ s 1 ^ 2 + E₂ s 2 ^ 2 = 1) ∧
      (E₃ s 0 ^ 2 + E₃ s 1 ^ 2 + E₃ s 2 ^ 2 = 1) ∧
      (E₁ s 0 * E₃ s 0 + E₁ s 1 * E₃ s 1 + E₁ s 2 * E₃ s 2 = 0) := fun s ↦ by
    have h00 := congrFun (congrFun (hEmat_mul_t s) 0) 0
    have h11 := congrFun (congrFun (hEmat_mul_t s) 1) 1
    have h22 := congrFun (congrFun (hEmat_mul_t s) 2) 2
    have h02 := congrFun (congrFun (hEmat_mul_t s) 0) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three] at h00 h11 h22 h02
    simp only [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2)] at h02
    refine ⟨?_, ?_, ?_, h02⟩
    · simpa [E₁, sq] using h00
    · simpa [E₂, sq] using h11
    · simpa [E₃, sq] using h22
  have hE_cd : ∀ n : ℕ, n ≤ 4 →
      ContDiffOn ℝ n E₁ (Ioo a b) ∧ ContDiffOn ℝ n E₂ (Ioo a b) ∧ ContDiffOn ℝ n E₃ (Ioo a b) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨(contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s ↦
          (hE₁_hd s).continuousAt)).contDiffOn,
        (contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s ↦
          (hE₂_hd s).continuousAt)).contDiffOn,
        (contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s ↦
          (hE₃_hd s).continuousAt)).contDiffOn⟩
    | succ m ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih (Nat.le_of_succ_le hn)
      have hm_le : (m : ℕ∞ω) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
      have hκg_m : ContDiffOn ℝ m κg (Ioo a b) :=
        (hκg.mono (Ioo_subset_Icc_self.trans hIcc_sub)).of_le hm_le
      have hd1_eq : EqOn (deriv E₁) (fun s ↦ (2 / Real.sqrt 3) • E₂ s) (Ioo a b) :=
        fun s _ ↦ (hE₁_hd s).deriv
      have hd2_eq : EqOn (deriv E₂)
          (fun s ↦ -(2 / Real.sqrt 3) • E₁ s + κg s • E₃ s) (Ioo a b) := fun s hs ↦ by
        rw [(hE₂_hd s).deriv]
        dsimp only [κgExt]
        rw [hclamp_eq s hs]
      have hd3_eq : EqOn (deriv E₃) (fun s ↦ -(κg s) • E₂ s) (Ioo a b) := fun s hs ↦ by
        rw [(hE₃_hd s).deriv]
        dsimp only [κgExt]
        rw [hclamp_eq s hs]
      refine ⟨(contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
          ⟨fun s _ ↦ (hE₁_hd s).differentiableAt.differentiableWithinAt, by simp,
            (ih2.const_smul _).congr hd1_eq⟩,
        (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
          ⟨fun s _ ↦ (hE₂_hd s).differentiableAt.differentiableWithinAt, by simp,
            ((ih1.const_smul _).add (hκg_m.smul ih3)).congr hd2_eq⟩,
        (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
          ⟨fun s _ ↦ (hE₃_hd s).differentiableAt.differentiableWithinAt, by simp,
            (hκg_m.neg.smul ih2).congr hd3_eq⟩⟩
  have hE₁_cd4 : ContDiffOn ℝ 4 E₁ (Ioo a b) := (hE_cd 4 le_rfl).1
  have hE₁_cont0 : ContinuousAt (fun s ↦ E₁ s 0) s₀ :=
    ((continuous_apply 0).comp (continuous_iff_continuousAt.mpr fun s ↦
      (hE₁_hd s).continuousAt)).continuousAt
  have hE₁_cont2 : ContinuousAt (fun s ↦ E₁ s 2) s₀ :=
    ((continuous_apply 2).comp (continuous_iff_continuousAt.mpr fun s ↦
      (hE₁_hd s).continuousAt)).continuousAt
  have hnb0 : ∀ᶠ s in nhds s₀, (1 / 2 : ℝ) < E₁ s 0 :=
    hE₁_cont0.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < E₁ s₀ 0 by rw [hE₁_s₀]; norm_num))
  have hnb2 : ∀ᶠ s in nhds s₀, |E₁ s 2| < (1 / 2 : ℝ) :=
    (continuous_abs.continuousAt.comp hE₁_cont2).eventually
      (gt_mem_nhds (show |E₁ s₀ 2| < (1 / 2 : ℝ) by rw [hE₁_s₀]; norm_num))
  have hnbIoo : ∀ᶠ s in nhds s₀, s ∈ Ioo a b :=
    isOpen_Ioo.mem_nhds (⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩ : s₀ ∈ Ioo a b)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp ((hnb0.and hnb2).and hnbIoo)
  let J : Set ℝ := Ioo (s₀ - δ) (s₀ + δ)
  have hJ_open : IsOpen J := isOpen_Ioo
  have hJ_conn : IsConnected J := isConnected_Ioo (by linarith)
  have hs₀_J : s₀ ∈ J := ⟨by linarith, by linarith⟩
  have hJ_props : ∀ s ∈ J, (1 / 2 : ℝ) < E₁ s 0 ∧ |E₁ s 2| < (1 / 2 : ℝ) ∧ s ∈ Ioo a b :=
    fun s hs ↦ by
      have hm : s ∈ Metric.ball s₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
      have hp := hδ_sub hm
      exact ⟨hp.1.1, hp.1.2, hp.2⟩
  have hJ_Ioo : J ⊆ Ioo a b := fun s hs ↦ (hJ_props s hs).2.2
  have hJ_J₀ : J ⊆ J₀ := hJ_Ioo.trans (Ioo_subset_Icc_self.trans hIcc_sub)
  let φ : ℝ → ℝ := fun s ↦ Real.arcsin (E₁ s 2)
  let θ : ℝ → ℝ := fun s ↦ Real.arctan (E₁ s 1 / E₁ s 0)
  have hE₁_cd4_J : ContDiffOn ℝ 4 E₁ J := hE₁_cd4.mono hJ_Ioo
  have hφ_cd4 : ContDiffOn ℝ 4 φ J := by
    refine Real.contDiffOn_arcsin.comp (contDiffOn_pi.mp hE₁_cd4_J 2) fun s hs ↦ ?_
    have h2 : |E₁ s 2| < 1 / 2 := (hJ_props s hs).2.1
    rintro (hneg | hpos)
    · linarith [(abs_lt.mp h2).1]
    · rw [Set.mem_singleton_iff] at hpos; linarith [(abs_lt.mp h2).2]
  have hθ_cd4 : ContDiffOn ℝ 4 θ J :=
    ((contDiffOn_pi.mp hE₁_cd4_J 1).div (contDiffOn_pi.mp hE₁_cd4_J 0) fun s hs ↦
      by linarith [(hJ_props s hs).1]).arctan
  have hφ_s₀ : φ s₀ = 0 := by dsimp [φ]; rw [hE₁_s₀]; simp
  have hθ_s₀ : θ s₀ = 0 := by dsimp [θ]; rw [hE₁_s₀]; simp
  have hdφ_s₀ : deriv φ s₀ = 1 / Real.sqrt 3 := by
    have h2 := vec3_proj_hasDerivAt (hE₁_hd s₀) 2
    rw [Pi.smul_apply, smul_eq_mul, hE₂_s₀] at h2
    have h2' : HasDerivAt (fun u ↦ E₁ u 2) (1 / Real.sqrt 3) s₀ := by
      refine h2.congr_deriv ?_
      simp only [Matrix.cons_val]
      have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h3]
    have harc := (Real.hasDerivAt_arcsin (x := E₁ s₀ 2)
      (by rw [hE₁_s₀]; norm_num) (by rw [hE₁_s₀]; norm_num)).comp s₀ h2'
    have hderiv : deriv φ s₀ = (1 / Real.sqrt (1 - E₁ s₀ 2 ^ 2)) * (1 / Real.sqrt 3) :=
      harc.deriv
    rw [hderiv, hE₁_s₀]
    norm_num
  have hdθ_s₀ : deriv θ s₀ = 1 := by
    have h0 := vec3_proj_hasDerivAt (hE₁_hd s₀) 0
    have h1 := vec3_proj_hasDerivAt (hE₁_hd s₀) 1
    rw [Pi.smul_apply, smul_eq_mul, hE₂_s₀] at h0 h1
    have hdiv := h1.div h0 (by rw [hE₁_s₀]; norm_num)
    have harc := (Real.hasDerivAt_arctan (E₁ s₀ 1 / E₁ s₀ 0)).comp s₀ hdiv
    change deriv (Real.arctan ∘ ((fun u ↦ E₁ u 1) / fun u ↦ E₁ u 0)) s₀ = 1
    rw [harc.deriv, hE₁_s₀]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h3]
    norm_num
  let α := sphGeodesicSphereCurve φ θ
  have hα_eq : ∀ s ∈ J, α s = ![sphGeodesicSphereRadius * E₁ s 0,
      sphGeodesicSphereRadius * E₁ s 1, sphGeodesicSphereRadius * E₁ s 2, 1 / 2] := by
    intro s hs
    have h0pos : 0 < E₁ s 0 := by linarith [(hJ_props s hs).1]
    have h2lt : |E₁ s 2| < 1 := by linarith [(hJ_props s hs).2.1]
    have h2Icc : E₁ s 2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [(abs_lt.mp h2lt).1],
      by linarith [(abs_lt.mp h2lt).2]⟩
    have hsq_pos : 0 < 1 - E₁ s 2 ^ 2 := by
      have : E₁ s 2 ^ 2 < 1 := by nlinarith [(abs_lt.mp h2lt).1, (abs_lt.mp h2lt).2]
      linarith
    have hE01 : E₁ s 0 ^ 2 + E₁ s 1 ^ 2 = 1 - E₁ s 2 ^ 2 := by
      linarith [(hE_on s).1]
    have hsinφ : Real.sin (φ s) = E₁ s 2 := Real.sin_arcsin' h2Icc
    have hcosφ : Real.cos (φ s) = Real.sqrt (1 - E₁ s 2 ^ 2) := Real.cos_arcsin (E₁ s 2)
    let q := E₁ s 1 / E₁ s 0
    have hq_sqrt : Real.sqrt (1 + q ^ 2) = Real.sqrt (1 - E₁ s 2 ^ 2) / E₁ s 0 := by
      have h1q : 1 + q ^ 2 = (1 - E₁ s 2 ^ 2) / E₁ s 0 ^ 2 := by
        dsimp [q]; field_simp [h0pos.ne']; linarith [hE01]
      rw [h1q, Real.sqrt_div hsq_pos.le, Real.sqrt_sq h0pos.le]
    have hrt_pos : 0 < Real.sqrt (1 - E₁ s 2 ^ 2) := Real.sqrt_pos.mpr hsq_pos
    have hcosθ : Real.cos (θ s) = E₁ s 0 / Real.sqrt (1 - E₁ s 2 ^ 2) := by
      dsimp [θ]; change Real.cos (Real.arctan q) = _
      rw [Real.cos_arctan, hq_sqrt, one_div_div]
    have hsinθ : Real.sin (θ s) = E₁ s 1 / Real.sqrt (1 - E₁ s 2 ^ 2) := by
      dsimp [θ]; change Real.sin (Real.arctan q) = _
      rw [Real.sin_arctan, hq_sqrt]
      dsimp [q]; field_simp [h0pos.ne', hrt_pos.ne']
    rw [show α s = sphGeodesicSphereCurve φ θ s from rfl, sphGeodesicSphereCurve_def,
      hsinφ, hcosφ, hcosθ, hsinθ]
    ext i; fin_cases i <;> simp <;> field_simp [hrt_pos.ne']
  have hα_deriv : ∀ s ∈ J, deriv α s = ![E₂ s 0, E₂ s 1, E₂ s 2, 0] := fun s hs ↦ by
    have hev : α =ᶠ[nhds s] fun u ↦ ![sphGeodesicSphereRadius * E₁ u 0,
        sphGeodesicSphereRadius * E₁ u 1, sphGeodesicSphereRadius * E₁ u 2, 1 / 2] :=
      Filter.eventually_of_mem (hJ_open.mem_nhds hs) hα_eq
    have h0 := (vec3_proj_hasDerivAt (hE₁_hd s) 0).const_mul sphGeodesicSphereRadius
    have h1 := (vec3_proj_hasDerivAt (hE₁_hd s) 1).const_mul sphGeodesicSphereRadius
    have h2 := (vec3_proj_hasDerivAt (hE₁_hd s) 2).const_mul sphGeodesicSphereRadius
    have hvec := (hasDerivAt_vec4 h0 h1 h2 (hasDerivAt_const s (1 / 2))).congr_of_eventuallyEq hev
    have hR : sphGeodesicSphereRadius * (2 / Real.sqrt 3) = 1 := by
      rw [sphGeodesicSphereRadius_def]
      have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h3]
    rw [hvec.deriv]
    ext i; fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul]
    · change sphGeodesicSphereRadius * ((2 / Real.sqrt 3) * E₂ s 0) = E₂ s 0
      linear_combination E₂ s 0 * hR
    · change sphGeodesicSphereRadius * ((2 / Real.sqrt 3) * E₂ s 1) = E₂ s 1
      linear_combination E₂ s 1 * hR
    · change sphGeodesicSphereRadius * ((2 / Real.sqrt 3) * E₂ s 2) = E₂ s 2
      linear_combination E₂ s 2 * hR
    · rfl
  have hφ_diff : ∀ s ∈ J, DifferentiableAt ℝ φ s := fun s hs ↦
    ((hφ_cd4.of_le (by norm_num)).contDiffAt (hJ_open.mem_nhds hs)).differentiableAt one_ne_zero
  have hθ_diff : ∀ s ∈ J, DifferentiableAt ℝ θ s := fun s hs ↦
    ((hθ_cd4.of_le (by norm_num)).contDiffAt (hJ_open.mem_nhds hs)).differentiableAt one_ne_zero
  have hss2 : ∀ s ∈ J, deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2 = 4 / 3 := fun s hs ↦ by
    rw [← sphGeodesicSphereCurve_unitSpeed_iff (hφ_diff s hs) (hθ_diff s hs)]
    rw [show deriv (sphGeodesicSphereCurve φ θ) s = deriv α s from rfl, hα_deriv s hs,
      spaceFormInner_three_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h := (hE_on s).2.1
    linarith [h]
  have hcurv_sq : ∀ s ∈ J, spaceFormCurvature 1 α s ^ 2 = 1 / 3 + κg s ^ 2 := fun s hs ↦ by
    have hev : deriv α =ᶠ[nhds s] fun u ↦ ![E₂ u 0, E₂ u 1, E₂ u 2, 0] :=
      Filter.eventually_of_mem (hJ_open.mem_nhds hs) hα_deriv
    have h0 := vec3_proj_hasDerivAt (hE₂_hd s) 0
    have h1 := vec3_proj_hasDerivAt (hE₂_hd s) 1
    have h2 := vec3_proj_hasDerivAt (hE₂_hd s) 2
    have hd2 := (hasDerivAt_vec4 h0 h1 h2 (hasDerivAt_const s 0)).congr_of_eventuallyEq hev
    have htan : ∀ᶠ u in nhds s, IsTangentAt 1 (α u) (deriv α u) :=
      Filter.eventually_of_mem (hJ_open.mem_nhds hs) fun u hu ↦
        isTangentAt_deriv_of_mem_spaceFormQuadric
          (Filter.Eventually.of_forall fun v ↦ (sphGeodesicSphereCurve_mem_umbilical φ θ v).1)
          (hasDerivAt_sphGeodesicSphereCurve (hφ_diff u hu)
            (hθ_diff u hu)).differentiableAt.hasDerivAt
    have hunit : spaceFormInner 1 (deriv α s) (deriv α s) = 1 :=
      (sphGeodesicSphereCurve_unitSpeed_iff (hφ_diff s hs) (hθ_diff s hs)).mpr (hss2 s hs)
    rw [sq_spaceFormCurvature (Or.inr rfl) (sphGeodesicSphereCurve_mem_umbilical φ θ s).1,
      curveCovAccel_def, spaceFormCovDeriv_deriv_of_unitSpeed
        (hasDerivAt_sphGeodesicSphereCurve (hφ_diff s hs)
          (hθ_diff s hs)).differentiableAt.hasDerivAt
        hd2.differentiableAt.hasDerivAt htan hunit,
      hd2.deriv]
    rw [show sphGeodesicSphereCurve φ θ s = α s from rfl, hα_eq s hs, one_smul,
      spaceFormInner_three_apply]
    have hR_sub : -(2 / Real.sqrt 3) + sphGeodesicSphereRadius = -1 / (2 * Real.sqrt 3) := by
      rw [sphGeodesicSphereRadius_def]
      have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h3]; rw [Real.sq_sqrt (by norm_num)]; norm_num
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hκg_eq : κgExt s = κg s := by dsimp only [κgExt]; rw [hclamp_eq s (hJ_Ioo hs)]
    obtain ⟨h1n, _, h3n, h13⟩ := hE_on s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hκg_eq]
    have halg : ∀ j : Fin 3,
        (-(2 / Real.sqrt 3) * E₁ s j + κg s * E₃ s j + sphGeodesicSphereRadius * E₁ s j) =
          (-1 / (2 * Real.sqrt 3)) * E₁ s j + κg s * E₃ s j := fun j ↦ by
      linear_combination E₁ s j * hR_sub
    rw [halg 0, halg 1, halg 2]
    have hsum : ((-1 / (2 * Real.sqrt 3)) * E₁ s 0 + κg s * E₃ s 0) *
          ((-1 / (2 * Real.sqrt 3)) * E₁ s 0 + κg s * E₃ s 0) +
        ((-1 / (2 * Real.sqrt 3)) * E₁ s 1 + κg s * E₃ s 1) *
          ((-1 / (2 * Real.sqrt 3)) * E₁ s 1 + κg s * E₃ s 1) +
        ((-1 / (2 * Real.sqrt 3)) * E₁ s 2 + κg s * E₃ s 2) *
          ((-1 / (2 * Real.sqrt 3)) * E₁ s 2 + κg s * E₃ s 2) +
        1 * (0 + 1 / 2) * (0 + 1 / 2) =
        (-1 / (2 * Real.sqrt 3)) ^ 2 * (E₁ s 0 ^ 2 + E₁ s 1 ^ 2 + E₁ s 2 ^ 2) +
          κg s ^ 2 * (E₃ s 0 ^ 2 + E₃ s 1 ^ 2 + E₃ s 2 ^ 2) +
          2 * (-1 / (2 * Real.sqrt 3)) * κg s *
            (E₁ s 0 * E₃ s 0 + E₁ s 1 * E₃ s 1 + E₁ s 2 * E₃ s 2) + 1 / 4 := by ring
    rw [hsum, h1n, h3n, h13]
    have hcoeff : (-1 / (2 * Real.sqrt 3)) ^ 2 = 1 / 12 := by
      rw [div_pow, neg_one_pow_two, mul_pow, h3]; norm_num
    linarith [hcoeff]
  have hks2 : ∀ s ∈ J, printedKs2LHS φ θ s = 1 / 9 + (4 / 3) * κg s ^ 2 := fun s hs ↦ by
    have hid := four_div_three_mul_curvature_sq_eq_printedKs2LHS_add_one_third hJ_open
      (hφ_cd4.of_le (by norm_num)) (hθ_cd4.of_le (by norm_num)) hss2 hs
    rw [hcurv_sq s hs] at hid
    linarith
  exact ⟨J, φ, θ, hJ_open, hJ_conn, hJ_J₀, hs₀_J, hφ_cd4, hθ_cd4, hφ_s₀, hθ_s₀, hdθ_s₀, hdφ_s₀,
    hss2, hcurv_sq, hks2⟩

end SphericalDarbouxODE

/-! ### 4. Counterexamples and Repaired Remark 3.2(1) -/

section CounterexamplesAndRepairedTheorem

/-- **Pointwise equator counterexample to the unadjusted curvature equation**: for any `τ > 0`,
along the unit-speed equator `φ(s) = 0`, `θ(s) = (2 / √3) s` at `s₀ = π / (2τ)`,
`φ'^2 + θ'^2 cos^2 φ = 4 / 3` holds and `κ(s₀) = 1 / (√3 sin(τ s₀)) = 1 / √3`, yet
`printedKs2LHS φ θ s₀ = 1 / 9 ≠ 4 / 9`, whereas adding `1 / 3` gives `4 / (9 sin(τ s₀)^2)`. -/
theorem equator_ks2_discrepancy_counterexample {τ : ℝ} (hτ : 0 < τ) :
    let φ : ℝ → ℝ := fun _ ↦ 0
    let θ : ℝ → ℝ := fun s ↦ (2 / Real.sqrt 3) * s
    let s₀ : ℝ := Real.pi / (2 * τ)
    ContDiff ℝ ⊤ φ ∧ ContDiff ℝ ⊤ θ ∧
      (∀ s, deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2 = 4 / 3) ∧
      0 < Real.sin (τ * s₀) ∧
      spaceFormCurvature 1 (sphGeodesicSphereCurve φ θ) s₀ =
        1 / (Real.sqrt 3 * Real.sin (τ * s₀)) ∧
      printedKs2LHS φ θ s₀ = 1 / 9 ∧
      printedKs2LHS φ θ s₀ ≠ 4 / (9 * Real.sin (τ * s₀) ^ 2) ∧
      printedKs2LHS φ θ s₀ + 1 / 3 = 4 / (9 * Real.sin (τ * s₀) ^ 2) := by
  dsimp only
  let φ : ℝ → ℝ := fun _ ↦ 0
  let θ : ℝ → ℝ := fun s ↦ (2 / Real.sqrt 3) * s
  let s₀ : ℝ := Real.pi / (2 * τ)
  have hφ_cd : ContDiff ℝ ⊤ φ := contDiff_const
  have hθ_cd : ContDiff ℝ ⊤ θ := contDiff_const.mul contDiff_id
  have hφ_d : ∀ s, deriv φ s = 0 := fun s ↦ deriv_const s (0 : ℝ)
  have hθ_d : ∀ s, deriv θ s = 2 / Real.sqrt 3 := fun s ↦ by
    have hd : HasDerivAt θ (2 / Real.sqrt 3) s := by
      simpa using (hasDerivAt_id' s).const_mul (2 / Real.sqrt 3)
    exact hd.deriv
  have hss2 : ∀ s, deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2 = 4 / 3 := fun s ↦ by
    rw [hφ_d s, hθ_d s]
    simp only [φ, Real.cos_zero, one_pow, mul_one, zero_pow two_ne_zero, zero_add, div_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hτs₀ : τ * s₀ = Real.pi / 2 := by
    dsimp [s₀]; field_simp [hτ.ne']
  have hsin : Real.sin (τ * s₀) = 1 := by rw [hτs₀, Real.sin_pi_div_two]
  have hφ2_d : deriv (deriv φ) s₀ = 0 := by
    have heq : deriv φ = fun _ ↦ 0 := funext hφ_d
    rw [heq, deriv_const]
  have hθ2_d : deriv (deriv θ) s₀ = 0 := by
    have heq : deriv θ = fun _ ↦ 2 / Real.sqrt 3 := funext hθ_d
    rw [heq, deriv_const]
  have hks2_val : printedKs2LHS φ θ s₀ = 1 / 9 := by
    rw [printedKs2LHS_def, hφ_d s₀, hθ_d s₀, hφ2_d, hθ2_d]
    simp only [φ, Real.cos_zero, mul_zero, Real.sin_zero, zero_mul, sub_zero, add_zero,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 4 ≠ 0)]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4 : (2 / Real.sqrt 3) ^ 4 = 16 / 9 := by
      rw [div_pow, show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, hsq3]; norm_num
    have h2 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
      rw [div_pow, hsq3]; norm_num
    rw [h2, h4]; norm_num
  have hid := four_div_three_mul_curvature_sq_eq_printedKs2LHS_add_one_third isOpen_univ
    (hφ_cd.of_le le_top).contDiffOn (hθ_cd.of_le le_top).contDiffOn
    (fun u _ ↦ hss2 u) (Set.mem_univ s₀)
  rw [hks2_val] at hid
  have hcurv_sq : spaceFormCurvature 1 (sphGeodesicSphereCurve φ θ) s₀ ^ 2 = 1 / 3 := by linarith
  have hcurv_eq : spaceFormCurvature 1 (sphGeodesicSphereCurve φ θ) s₀ =
      1 / (Real.sqrt 3 * Real.sin (τ * s₀)) := by
    rw [hsin, mul_one]
    refine (sq_eq_sq₀ (spaceFormCurvature_nonneg _ _ _) (by positivity)).mp ?_
    rw [hcurv_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨hφ_cd, hθ_cd, hss2, by rw [hsin]; norm_num, hcurv_eq, hks2_val, ?_, ?_⟩
  · rw [hks2_val, hsin]; norm_num
  · rw [hks2_val, hsin]; norm_num

private lemma strictly_decreasing_torsion_rational {u₁ u₂ : ℝ}
    (hu₁ : 0 < u₁) (hu : u₁ < u₂) (hu₂ : u₂ < 1) :
    (1 - u₂) / ((4 - u₂) * (4 + 3 * u₂) ^ 2) < (1 - u₁) / ((4 - u₁) * (4 + 3 * u₁) ^ 2) := by
  have hden₁ : 0 < (4 - u₁) * (4 + 3 * u₁) ^ 2 := by nlinarith
  have hden₂ : 0 < (4 - u₂) * (4 + 3 * u₂) ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ hden₂ hden₁]
  have hden_lt : (4 - u₁) * (4 + 3 * u₁) ^ 2 < (4 - u₂) * (4 + 3 * u₂) ^ 2 := by
    have hdiff : (4 - u₂) * (4 + 3 * u₂) ^ 2 - (4 - u₁) * (4 + 3 * u₁) ^ 2 =
        (u₂ - u₁) * (80 + 12 * (u₁ + u₂) - 9 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)) := by ring
    have hpos : 0 < 80 + 12 * (u₁ + u₂) - 9 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) := by nlinarith
    have hmul : 0 < (u₂ - u₁) * (80 + 12 * (u₁ + u₂) - 9 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)) :=
      mul_pos (sub_pos.mpr hu) hpos
    linarith
  nlinarith

/-- **Non-vacuous `C^4` solution counterexample to the unadjusted constant-torsion claim**:
for every `τ > 0`, there exist an open connected interval `J ⊆ (0, π / (2τ))` containing
`s₀ = π / (4τ)` and `C^4` functions `φ, θ` satisfying `φ(s₀) = 0`, `θ(s₀) = 0`, `θ'(s₀) = 1`,
`φ'(s₀) = 1 / √3`, `φ'^2 + θ'^2 cos^2 φ = 4 / 3`, and `printedKs2LHS φ θ s = 4 / (9 sin(τ s)^2)`
on `J`, yet `sphGeodesicSphereCurve φ θ` is a Frenet curve in `𝕊³` whose torsion is
non-constant on `J`. -/
theorem exists_printedKs2_nonconstant_torsion_counterexample {τ : ℝ} (hτ : 0 < τ) :
    ∃ (J : Set ℝ) (φ θ : ℝ → ℝ),
      IsOpen J ∧ IsConnected J ∧ J ⊆ Ioo 0 (Real.pi / (2 * τ)) ∧
      Real.pi / (4 * τ) ∈ J ∧
      ContDiffOn ℝ 4 φ J ∧ ContDiffOn ℝ 4 θ J ∧
      φ (Real.pi / (4 * τ)) = 0 ∧ θ (Real.pi / (4 * τ)) = 0 ∧
      deriv θ (Real.pi / (4 * τ)) = 1 ∧ deriv φ (Real.pi / (4 * τ)) = 1 / Real.sqrt 3 ∧
      IsFrenetCurveOn 1 (sphGeodesicSphereCurve φ θ) J ∧
      (∀ s ∈ J, deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2 = 4 / 3) ∧
      (∀ s ∈ J, printedKs2LHS φ θ s = 4 / (9 * Real.sin (τ * s) ^ 2)) ∧
      ¬ ∃ c₀ : ℝ, ∀ s ∈ J, spaceFormTorsion 1 (sphGeodesicSphereCurve φ θ) s = c₀ := by
  let s₀ : ℝ := Real.pi / (4 * τ)
  let J₀ : Set ℝ := Ioo (Real.pi / (6 * τ)) (Real.pi / (3 * τ))
  have hs₀ : s₀ ∈ J₀ := by
    refine ⟨?_, ?_⟩ <;> dsimp [s₀] <;>
      exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hJ₀_sub : J₀ ⊆ Ioo 0 (Real.pi / (2 * τ)) := fun s hs ↦
    ⟨lt_trans (div_pos Real.pi_pos (by positivity)) hs.1,
      lt_trans hs.2 (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))⟩
  have htrig : ∀ s ∈ J₀, 0 < Real.sin (τ * s) ∧ Real.sin (τ * s) < 1 ∧ 0 < Real.cos (τ * s) :=
    fun s hs ↦ by
      have h1 : Real.pi / 6 < τ * s := by
        calc Real.pi / 6 = τ * (Real.pi / (6 * τ)) := by field_simp [hτ.ne']
          _ < τ * s := mul_lt_mul_of_pos_left hs.1 hτ
      have h2 : τ * s < Real.pi / 3 := by
        calc τ * s < τ * (Real.pi / (3 * τ)) := mul_lt_mul_of_pos_left hs.2 hτ
          _ = Real.pi / 3 := by field_simp [hτ.ne']
      have hsin_pos : 0 < Real.sin (τ * s) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hcos_pos : 0 < Real.cos (τ * s) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hsin_lt : Real.sin (τ * s) < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [Real.pi_pos])
      exact ⟨hsin_pos, hsin_lt, hcos_pos⟩
  let κg : ℝ → ℝ :=
    fun s ↦ Real.sqrt (4 - Real.sin (τ * s) ^ 2) / (2 * Real.sqrt 3 * Real.sin (τ * s))
  have hκg_cd : ContDiffOn ℝ 3 κg J₀ := by
    have hnum : ContDiffOn ℝ 3 (fun s ↦ Real.sqrt (4 - Real.sin (τ * s) ^ 2)) J₀ := by
      refine ((contDiff_const.sub ((Real.contDiff_sin.comp
        (contDiff_const.mul contDiff_id)).pow 2)).contDiffOn).sqrt fun s hs ↦ ?_
      have hsin1 := (htrig s hs).2.1
      have hsin0 := (htrig s hs).1
      dsimp only [Function.comp_def, id_eq]
      nlinarith
    have hden : ContDiffOn ℝ 3 (fun s ↦ 2 * Real.sqrt 3 * Real.sin (τ * s)) J₀ :=
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffOn
    exact hnum.div hden fun s hs ↦ mul_ne_zero (by positivity) (htrig s hs).1.ne'
  obtain ⟨J, φ, θ, hJ_open, hJ_conn, hJ_sub, hs₀_J, hφ_cd, hθ_cd, hφ₀, hθ₀, hdθ₀, hdφ₀,
      hss2, hcurv_sq, hks2_base⟩ := exists_spherical_darboux_solution isOpen_Ioo hs₀ hκg_cd
  let α := sphGeodesicSphereCurve φ θ
  have hks2 : ∀ s ∈ J, printedKs2LHS φ θ s = 4 / (9 * Real.sin (τ * s) ^ 2) := fun s hs ↦ by
    have hsin_ne : Real.sin (τ * s) ≠ 0 := (htrig s (hJ_sub hs)).1.ne'
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrad : 0 ≤ 4 - Real.sin (τ * s) ^ 2 := by
      have h1 := (htrig s (hJ_sub hs)).2.1
      have h0 := (htrig s (hJ_sub hs)).1
      nlinarith
    have hκg_sq : κg s ^ 2 = (4 - Real.sin (τ * s) ^ 2) / (12 * Real.sin (τ * s) ^ 2) := by
      dsimp [κg]
      rw [div_pow, Real.sq_sqrt hrad, mul_pow, mul_pow, h3]
      ring
    rw [hks2_base s hs, hκg_sq]
    field_simp [hsin_ne]
    ring
  have hα_cd4 : ContDiffOn ℝ 4 α J := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (contDiffOn_const.mul hφ_cd.cos).mul hθ_cd.cos
    · exact (contDiffOn_const.mul hφ_cd.cos).mul hθ_cd.sin
    · exact contDiffOn_const.mul hφ_cd.sin
    · exact contDiffOn_const
  have hφ_diff : ∀ s ∈ J, DifferentiableAt ℝ φ s := fun s hs ↦
    ((hφ_cd.of_le (by norm_num)).contDiffAt (hJ_open.mem_nhds hs)).differentiableAt one_ne_zero
  have hθ_diff : ∀ s ∈ J, DifferentiableAt ℝ θ s := fun s hs ↦
    ((hθ_cd.of_le (by norm_num)).contDiffAt (hJ_open.mem_nhds hs)).differentiableAt one_ne_zero
  have hfrenet : IsFrenetCurveOn 1 α J := by
    refine ⟨hJ_open, hJ_conn, hα_cd4,
      fun s _ ↦ (sphGeodesicSphereCurve_mem_umbilical φ θ s).1,
      fun s hs ↦ (sphGeodesicSphereCurve_unitSpeed_iff (hφ_diff s hs) (hθ_diff s hs)).mpr
        (hss2 s hs),
      fun s hs ↦ ?_⟩
    have hpos : 0 < spaceFormCurvature 1 α s ^ 2 := by rw [hcurv_sq s hs]; positivity
    exact sq_pos_iff.mp hpos |> fun hne ↦ lt_of_le_of_ne (spaceFormCurvature_nonneg _ _ _) hne.symm
  have hκ_eq : ∀ s ∈ J, spaceFormCurvature 1 α s =
      Real.sqrt ((4 + 3 * Real.sin (τ * s) ^ 2) / (12 * Real.sin (τ * s) ^ 2)) := fun s hs ↦ by
    have hsin_ne : Real.sin (τ * s) ≠ 0 := (htrig s (hJ_sub hs)).1.ne'
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrad : 0 ≤ 4 - Real.sin (τ * s) ^ 2 := by
      have h1 := (htrig s (hJ_sub hs)).2.1
      have h0 := (htrig s (hJ_sub hs)).1
      nlinarith
    have hκg_sq : κg s ^ 2 = (4 - Real.sin (τ * s) ^ 2) / (12 * Real.sin (τ * s) ^ 2) := by
      dsimp [κg]; rw [div_pow, Real.sq_sqrt hrad, mul_pow, mul_pow, h3]; ring
    have hcurv2 : spaceFormCurvature 1 α s ^ 2 =
        (4 + 3 * Real.sin (τ * s) ^ 2) / (12 * Real.sin (τ * s) ^ 2) := by
      rw [hcurv_sq s hs, hκg_sq]; field_simp [hsin_ne]; ring
    exact (sq_eq_sq₀ (spaceFormCurvature_nonneg _ _ _) (Real.sqrt_nonneg _)).mp
      (by rw [hcurv2, Real.sq_sqrt (by positivity)])
  have hκ'_formula : ∀ s ∈ J, deriv (spaceFormCurvature 1 α) s =
      (-2 * τ * Real.cos (τ * s) / (3 * Real.sin (τ * s) ^ 3)) /
        (2 * spaceFormCurvature 1 α s) := fun s hs ↦ by
    have hsin_pos := (htrig s (hJ_sub hs)).1
    have hsin_ne : Real.sin (τ * s) ≠ 0 := hsin_pos.ne'
    let f : ℝ → ℝ := fun u ↦ (1 / 3 : ℝ) * (Real.sin (τ * u) ^ 2)⁻¹ + 1 / 4
    have hf_eq : ∀ u ∈ J, (4 + 3 * Real.sin (τ * u) ^ 2) / (12 * Real.sin (τ * u) ^ 2) = f u :=
      fun u hu ↦ by
        dsimp [f]; field_simp [(htrig u (hJ_sub hu)).1.ne']; ring
    have hev : spaceFormCurvature 1 α =ᶠ[nhds s] fun u ↦ Real.sqrt (f u) :=
      Filter.eventually_of_mem (hJ_open.mem_nhds hs) fun u hu ↦ by
        rw [hκ_eq u hu, hf_eq u hu]
    have hsin_hd : HasDerivAt (fun u ↦ Real.sin (τ * u)) (τ * Real.cos (τ * s)) s := by
      refine (((hasDerivAt_id' s).const_mul τ).sin).congr_deriv ?_; ring
    have hsq_hd : HasDerivAt (fun u ↦ Real.sin (τ * u) ^ 2)
        (2 * Real.sin (τ * s) * (τ * Real.cos (τ * s))) s := by
      simpa [mul_assoc] using hsin_hd.fun_pow 2
    have hinv_hd := hsq_hd.inv (pow_ne_zero 2 hsin_ne)
    have hf_hd : HasDerivAt f (-2 * τ * Real.cos (τ * s) / (3 * Real.sin (τ * s) ^ 3)) s := by
      have hsum := (hinv_hd.const_mul (1 / 3 : ℝ)).add_const (1 / 4 : ℝ)
      refine hsum.congr_deriv ?_
      field_simp [hsin_ne]
    have hf_pos : f s ≠ 0 := by dsimp [f]; positivity
    have hsqrt_hd := (hf_hd.sqrt hf_pos).congr_of_eventuallyEq hev
    rw [hsqrt_hd.deriv, hκ_eq s hs, hf_eq s hs]
  have hκ'_ne : ∀ s ∈ J, deriv (spaceFormCurvature 1 α) s ≠ 0 := fun s hs ↦ by
    rw [hκ'_formula s hs]
    have hsin_pos := (htrig s (hJ_sub hs)).1
    have hcos_pos := (htrig s (hJ_sub hs)).2.2
    exact div_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hτ.ne') hcos_pos.ne')
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hsin_pos.ne')))
      (mul_ne_zero two_ne_zero (hfrenet.curvature_ne_zero hs))
  have hτ_ne : ∀ s ∈ J, spaceFormTorsion 1 α s ≠ 0 := fun s hs ↦
    torsion_ne_zero_of_mem_umbilicalSlice_of_deriv_curvature_ne_zero (Or.inr rfl) hfrenet
      (fun u _ ↦ sphGeodesicSphereCurve_mem_umbilical φ θ u) (by norm_num) hs (hκ'_ne s hs)
  have hτ_sq : ∀ s ∈ J, spaceFormTorsion 1 α s ^ 2 =
      64 * τ ^ 2 * (1 - Real.sin (τ * s) ^ 2) /
        ((4 - Real.sin (τ * s) ^ 2) * (4 + 3 * Real.sin (τ * s) ^ 2) ^ 2) := fun s hs ↦ by
    have hU : IsSphUmbilical 3 ![0, 0, 0, 1] (1 / 2) :=
      ⟨isSphGeodesicSphere_half.1, isSphGeodesicSphere_half.2.1⟩
    have hinv := sph_curvature_torsion_eq_of_mem_umbilical hU (by norm_num) hfrenet
      (fun u _ ↦ sphGeodesicSphereCurve_mem_umbilical φ θ u) hτ_ne s hs
    have hH2 : 1 / sphMeanCurvature (1 / 2) ^ 2 = 3 := by
      have ha : sphMeanCurvature (1 / 2) ^ 2 = 1 / 3 := by
        rw [← sq_abs, abs_sphMeanCurvature_half, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [ha]; norm_num
    rw [hH2] at hinv
    have hsin_pos := (htrig s (hJ_sub hs)).1
    have hsin_lt := (htrig s (hJ_sub hs)).2.1
    have hsin_ne : Real.sin (τ * s) ≠ 0 := hsin_pos.ne'
    have hκ0 : spaceFormCurvature 1 α s ≠ 0 := hfrenet.curvature_ne_zero hs
    have hτ0 : spaceFormTorsion 1 α s ≠ 0 := hτ_ne s hs
    have hκ2 : spaceFormCurvature 1 α s ^ 2 =
        (4 + 3 * Real.sin (τ * s) ^ 2) / (12 * Real.sin (τ * s) ^ 2) := by
      rw [hκ_eq s hs, Real.sq_sqrt (by positivity)]
    have hκ'2 : deriv (spaceFormCurvature 1 α) s ^ 2 =
        4 * τ ^ 2 * (1 - Real.sin (τ * s) ^ 2) /
          (9 * Real.sin (τ * s) ^ 6 * 4 * spaceFormCurvature 1 α s ^ 2) := by
      rw [hκ'_formula s hs, div_pow, div_pow, mul_pow, Real.cos_sq']
      ring
    have h1 : (4 - Real.sin (τ * s) ^ 2) ≠ 0 := by nlinarith
    have h2 : (4 + 3 * Real.sin (τ * s) ^ 2) ≠ 0 := by positivity
    rw [hκ'2] at hinv
    have hκ4 : spaceFormCurvature 1 α s ^ 4 = (spaceFormCurvature 1 α s ^ 2) ^ 2 := by ring
    rw [hκ4, hκ2] at hinv
    field_simp [hκ0, hτ0, hsin_ne, h1, h2] at hinv ⊢
    linarith
  refine ⟨J, φ, θ, hJ_open, hJ_conn, hJ_sub.trans hJ₀_sub, hs₀_J, hφ_cd, hθ_cd, hφ₀, hθ₀,
    hdθ₀, hdφ₀, hfrenet, hss2, hks2, ?_⟩
  rintro ⟨c₀, hc₀⟩
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hJ_open s₀ hs₀_J
  let s₁ := s₀
  let s₂ := s₀ + r₁ / 2
  have hs₁_J : s₁ ∈ J := hs₀_J
  have hs₂_J : s₂ ∈ J := hr₁_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [s₁, s₂]; constructor <;> linarith)
  have hs₁₂ : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hτs₁_ge : 0 ≤ τ * s₁ := mul_nonneg hτ.le (hJ₀_sub (hJ_sub hs₁_J)).1.le
  have hτs₂_le : τ * s₂ ≤ Real.pi / 2 := by
    have := (hJ₀_sub (hJ_sub hs₂_J)).2.le
    calc τ * s₂ ≤ τ * (Real.pi / (2 * τ)) := mul_le_mul_of_nonneg_left this hτ.le
      _ = Real.pi / 2 := by field_simp [hτ.ne']
  have hsin_lt_sin : Real.sin (τ * s₁) < Real.sin (τ * s₂) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos, hτs₁_ge], le_trans (mul_lt_mul_of_pos_left hs₁₂ hτ).le hτs₂_le⟩
      ⟨by linarith [Real.pi_pos, hτs₁_ge, mul_lt_mul_of_pos_left hs₁₂ hτ], hτs₂_le⟩
      (mul_lt_mul_of_pos_left hs₁₂ hτ)
  have hu₁ : 0 < Real.sin (τ * s₁) ^ 2 := sq_pos_of_pos (htrig s₁ (hJ_sub hs₁_J)).1
  have hu₁₂ : Real.sin (τ * s₁) ^ 2 < Real.sin (τ * s₂) ^ 2 :=
    sq_lt_sq' (by linarith [(htrig s₁ (hJ_sub hs₁_J)).1, (htrig s₂ (hJ_sub hs₂_J)).1]) hsin_lt_sin
  have hu₂ : Real.sin (τ * s₂) ^ 2 < 1 := by
    have hlt := (htrig s₂ (hJ_sub hs₂_J)).2.1
    have hpos := (htrig s₂ (hJ_sub hs₂_J)).1
    nlinarith
  have hrat := strictly_decreasing_torsion_rational hu₁ hu₁₂ hu₂
  have hτ_lt : spaceFormTorsion 1 α s₂ ^ 2 < spaceFormTorsion 1 α s₁ ^ 2 := by
    rw [hτ_sq s₂ hs₂_J, hτ_sq s₁ hs₁_J]
    have hpow : 0 < 64 * τ ^ 2 := by positivity
    simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left hrat hpow
  rw [hc₀ s₂ hs₂_J, hc₀ s₁ hs₁_J] at hτ_lt
  exact lt_irrefl (c₀ ^ 2) hτ_lt

/-- **Repaired curvature equivalence**: under `φ'^2 + θ'^2 cos^2 φ = 4 / 3` and `sin(τ s) > 0`,
adding `1 / 3` to `printedKs2LHS φ θ s` gives exact equivalence with
`κ(s) = 1 / (√3 sin(τ s))`. -/
theorem repaired_ks2_iff_curvature {φ θ : ℝ → ℝ} {I : Set ℝ} {τ : ℝ} (hI : IsOpen I)
    (hφ : ContDiffOn ℝ 2 φ I) (hθ : ContDiffOn ℝ 2 θ I)
    (hss2 : ∀ u ∈ I, deriv φ u ^ 2 + deriv θ u ^ 2 * Real.cos (φ u) ^ 2 = 4 / 3)
    {s : ℝ} (hs : s ∈ I) (hsin : 0 < Real.sin (τ * s)) :
    printedKs2LHS φ θ s + 1 / 3 = 4 / (9 * Real.sin (τ * s) ^ 2) ↔
      spaceFormCurvature 1 (sphGeodesicSphereCurve φ θ) s =
        1 / (Real.sqrt 3 * Real.sin (τ * s)) := by
  rw [← four_div_three_mul_curvature_sq_eq_printedKs2LHS_add_one_third hI hφ hθ hss2 hs]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin_ne : Real.sin (τ * s) ≠ 0 := hsin.ne'
  have hrhs : 4 / (9 * Real.sin (τ * s) ^ 2) =
      (4 / 3 : ℝ) * (1 / (Real.sqrt 3 * Real.sin (τ * s))) ^ 2 := by
    rw [div_pow, one_pow, mul_pow, h3]; ring
  rw [hrhs]
  constructor
  · intro heq
    have hsq : spaceFormCurvature 1 (sphGeodesicSphereCurve φ θ) s ^ 2 =
        (1 / (Real.sqrt 3 * Real.sin (τ * s))) ^ 2 := by linarith
    exact (sq_eq_sq₀ (spaceFormCurvature_nonneg _ _ _) (by positivity)).mp hsq
  · intro heq
    rw [heq]

private lemma deriv_inv_sqrt3_sin_ne_zero {κ : ℝ → ℝ} {I : Set ℝ} {τ s : ℝ}
    (hI : IsOpen I) (hτ : τ ≠ 0) (hs : s ∈ I)
    (hκ : ∀ u ∈ I, κ u = 1 / (Real.sqrt 3 * Real.sin (τ * u)))
    (hsin : 0 < Real.sin (τ * s)) (hcos : Real.cos (τ * s) ≠ 0) :
    HasDerivAt κ (-(τ * Real.cos (τ * s)) / (Real.sqrt 3 * Real.sin (τ * s) ^ 2)) s ∧
      deriv κ s ≠ 0 := by
  have hev : κ =ᶠ[nhds s] fun u ↦ 1 / (Real.sqrt 3 * Real.sin (τ * u)) :=
    Filter.eventually_of_mem (hI.mem_nhds hs) hκ
  have hsin_hd : HasDerivAt (fun u ↦ Real.sin (τ * u)) (τ * Real.cos (τ * s)) s := by
    refine (((hasDerivAt_id' s).const_mul τ).sin).congr_deriv ?_; ring
  have hmul_hd : HasDerivAt (fun u ↦ Real.sqrt 3 * Real.sin (τ * u))
      (Real.sqrt 3 * (τ * Real.cos (τ * s))) s := hsin_hd.const_mul (Real.sqrt 3)
  have hden_ne : Real.sqrt 3 * Real.sin (τ * s) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hsin.ne'
  have hinv_hd : HasDerivAt κ (-(Real.sqrt 3 * (τ * Real.cos (τ * s))) /
      (Real.sqrt 3 * Real.sin (τ * s)) ^ 2) s := by
    have h := hmul_hd.inv hden_ne
    simp_rw [← one_div] at h
    exact h.congr_of_eventuallyEq hev
  have hderiv_hd :
      HasDerivAt κ (-(τ * Real.cos (τ * s)) / (Real.sqrt 3 * Real.sin (τ * s) ^ 2)) s := by
    refine hinv_hd.congr_deriv ?_
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    field_simp [hsin.ne', h3_ne]
  refine ⟨hderiv_hd, ?_⟩
  rw [hderiv_hd.deriv]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hτ hcos))
    (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (pow_ne_zero 2 hsin.ne'))

/-- **Repaired constant-torsion characterization on `U^s_{(0,0,0,1), 1/2}`**: on an open
connected interval `I ⊆ ℝ`, any `C^4` spherical-coordinate curve `sphGeodesicSphereCurve φ θ`
satisfying `φ'^2 + θ'^2 cos^2 φ = 4 / 3`, `printedKs2LHS φ θ s + 1 / 3 = 4 / (9 sin(τ s)^2)`,
`τ ≠ 0`, `sin(τ s) > 0`, and `cos(τ s) ≠ 0` is a Frenet curve in `𝕊³` with constant torsion
equal to `τ` everywhere on `I` or `-τ` everywhere on `I`. -/
theorem repaired_remark_3_2_const_torsion {φ θ : ℝ → ℝ} {I : Set ℝ} {τ : ℝ}
    (hI : IsOpen I) (hIconn : IsConnected I) (hτ : τ ≠ 0)
    (hφ : ContDiffOn ℝ 4 φ I) (hθ : ContDiffOn ℝ 4 θ I)
    (hsin : ∀ s ∈ I, 0 < Real.sin (τ * s)) (hcos : ∀ s ∈ I, Real.cos (τ * s) ≠ 0)
    (hss2 : ∀ s ∈ I, deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2 = 4 / 3)
    (hks2 : ∀ s ∈ I, printedKs2LHS φ θ s + 1 / 3 = 4 / (9 * Real.sin (τ * s) ^ 2)) :
    IsFrenetCurveOn 1 (sphGeodesicSphereCurve φ θ) I ∧
      ((∀ s ∈ I, spaceFormTorsion 1 (sphGeodesicSphereCurve φ θ) s = τ) ∨
        (∀ s ∈ I, spaceFormTorsion 1 (sphGeodesicSphereCurve φ θ) s = -τ)) := by
  let α := sphGeodesicSphereCurve φ θ
  have hα_cd4 : ContDiffOn ℝ 4 α I := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (contDiffOn_const.mul hφ.cos).mul hθ.cos
    · exact (contDiffOn_const.mul hφ.cos).mul hθ.sin
    · exact contDiffOn_const.mul hφ.sin
    · exact contDiffOn_const
  have hφ_diff : ∀ s ∈ I, DifferentiableAt ℝ φ s := fun s hs ↦
    ((hφ.of_le (by norm_num)).contDiffAt (hI.mem_nhds hs)).differentiableAt one_ne_zero
  have hθ_diff : ∀ s ∈ I, DifferentiableAt ℝ θ s := fun s hs ↦
    ((hθ.of_le (by norm_num)).contDiffAt (hI.mem_nhds hs)).differentiableAt one_ne_zero
  have hκ : ∀ s ∈ I, spaceFormCurvature 1 α s = 1 / (Real.sqrt 3 * Real.sin (τ * s)) :=
    fun s hs ↦ (repaired_ks2_iff_curvature hI (hφ.of_le (by norm_num)) (hθ.of_le (by norm_num))
      hss2 hs (hsin s hs)).mp (hks2 s hs)
  have hfrenet : IsFrenetCurveOn 1 α I :=
    ⟨hI, hIconn, hα_cd4, fun s _ ↦ (sphGeodesicSphereCurve_mem_umbilical φ θ s).1,
      fun s hs ↦ (sphGeodesicSphereCurve_unitSpeed_iff (hφ_diff s hs) (hθ_diff s hs)).mpr
        (hss2 s hs),
      fun s hs ↦ by rw [hκ s hs]; exact div_pos one_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (hsin s hs))⟩
  have hκ'_formula : ∀ s ∈ I, deriv (spaceFormCurvature 1 α) s =
      -(τ * Real.cos (τ * s)) / (Real.sqrt 3 * Real.sin (τ * s) ^ 2) := fun s hs ↦
    (deriv_inv_sqrt3_sin_ne_zero hI hτ hs hκ (hsin s hs) (hcos s hs)).1.deriv
  have hκ'_ne : ∀ s ∈ I, deriv (spaceFormCurvature 1 α) s ≠ 0 := fun s hs ↦
    (deriv_inv_sqrt3_sin_ne_zero hI hτ hs hκ (hsin s hs) (hcos s hs)).2
  have hτ_ne : ∀ s ∈ I, spaceFormTorsion 1 α s ≠ 0 := fun s hs ↦
    torsion_ne_zero_of_mem_umbilicalSlice_of_deriv_curvature_ne_zero (Or.inr rfl) hfrenet
      (fun u _ ↦ sphGeodesicSphereCurve_mem_umbilical φ θ u) (by norm_num) hs (hκ'_ne s hs)
  have hτ_sq : ∀ s ∈ I, spaceFormTorsion 1 α s ^ 2 = τ ^ 2 := fun s hs ↦ by
    have hU : IsSphUmbilical 3 ![0, 0, 0, 1] (1 / 2) :=
      ⟨isSphGeodesicSphere_half.1, isSphGeodesicSphere_half.2.1⟩
    have hinv := sph_curvature_torsion_eq_of_mem_umbilical hU (by norm_num) hfrenet
      (fun u _ ↦ sphGeodesicSphereCurve_mem_umbilical φ θ u) hτ_ne s hs
    have hH2 : 1 / sphMeanCurvature (1 / 2) ^ 2 = 3 := by
      have ha : sphMeanCurvature (1 / 2) ^ 2 = 1 / 3 := by
        rw [← sq_abs, abs_sphMeanCurvature_half, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      rw [ha]; norm_num
    rw [hH2, hκ s hs, hκ'_formula s hs] at hinv
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsin_ne : Real.sin (τ * s) ≠ 0 := (hsin s hs).ne'
    have hcos_ne : Real.cos (τ * s) ≠ 0 := hcos s hs
    have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hcos_sq : Real.cos (τ * s) ^ 2 = 1 - Real.sin (τ * s) ^ 2 := Real.cos_sq' (τ * s)
    field_simp [hsin_ne, h3_ne, hτ_ne s hs] at hinv
    have hpoly : 3 * Real.sin (τ * s) ^ 2 * spaceFormTorsion 1 α s ^ 2 +
        3 * τ ^ 2 * Real.cos (τ * s) ^ 2 = 3 * spaceFormTorsion 1 α s ^ 2 := by
      rw [h3] at hinv
      linarith
    have hfac : 3 * Real.cos (τ * s) ^ 2 * (spaceFormTorsion 1 α s ^ 2 - τ ^ 2) = 0 := by
      linear_combination (3 * spaceFormTorsion 1 α s ^ 2) * hcos_sq - hpoly
    have hzero := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hcos_ne))
    linarith
  have hcont : ContinuousOn (spaceFormTorsion 1 α) I :=
    (hfrenet.contDiffOn_spaceFormTorsion (Or.inr rfl)).continuousOn
  obtain ⟨s₀, hs₀⟩ := hIconn.nonempty
  have hpm : ∀ s ∈ I, spaceFormTorsion 1 α s = τ ∨ spaceFormTorsion 1 α s = -τ := fun s hs ↦
    sq_eq_sq_iff_eq_or_eq_neg.mp (hτ_sq s hs)
  have hconst_of_init : ∀ {c₀ : ℝ}, c₀ = τ ∨ c₀ = -τ → spaceFormTorsion 1 α s₀ = c₀ →
      ∀ s ∈ I, spaceFormTorsion 1 α s = c₀ := by
    intro c₀ hc₀_mem hc₀_s₀ s hs
    by_contra hne
    have hs_other : spaceFormTorsion 1 α s = -c₀ := by
      rcases hc₀_mem with rfl | rfl <;> rcases hpm s hs with h | h <;> simp_all
    have hsub : uIcc s₀ s ⊆ I := hIconn.isPreconnected.ordConnected.uIcc_subset hs₀ hs
    have hcont_uIcc : ContinuousOn (spaceFormTorsion 1 α) (uIcc s₀ s) := hcont.mono hsub
    have h0_mem : (0 : ℝ) ∈ spaceFormTorsion 1 α '' uIcc s₀ s := by
      refine intermediate_value_uIcc hcont_uIcc ?_
      rw [hc₀_s₀, hs_other]
      rcases le_total c₀ 0 with h | h
      · exact Set.mem_uIcc.mpr (Or.inl ⟨h, by linarith⟩)
      · exact Set.mem_uIcc.mpr (Or.inr ⟨by linarith, h⟩)
    obtain ⟨c, hc_mem, hc_val⟩ := h0_mem
    exact hτ_ne c (hsub hc_mem) hc_val
  refine ⟨hfrenet, ?_⟩
  rcases hpm s₀ hs₀ with hpos | hneg
  · exact Or.inl (hconst_of_init (Or.inl rfl) hpos)
  · exact Or.inr (hconst_of_init (Or.inr rfl) hneg)

/-- **Genuine constant-torsion solution on `U^s_{(0,0,0,1), 1/2}`**: for every `τ > 0`, there
exist an open connected interval `J ⊆ (0, π / (2τ))` containing `s₀ = π / (4τ)` and `C^4`
functions `φ, θ` satisfying `φ(s₀) = 0`, `θ(s₀) = 0`, `θ'(s₀) = 1`, `φ'(s₀) = 1 / √3`,
`φ'^2 + θ'^2 cos^2 φ = 4 / 3`, `printedKs2LHS φ θ s + 1 / 3 = 4 / (9 sin(τ s)^2)`, `κ' ≠ 0`,
and constant torsion equal to `τ` or `-τ` identically on `J`. -/
theorem exists_repairedKs2_const_torsion_solution {τ : ℝ} (hτ : 0 < τ) :
    ∃ (J : Set ℝ) (φ θ : ℝ → ℝ),
      IsOpen J ∧ IsConnected J ∧ J ⊆ Ioo 0 (Real.pi / (2 * τ)) ∧
      Real.pi / (4 * τ) ∈ J ∧
      ContDiffOn ℝ 4 φ J ∧ ContDiffOn ℝ 4 θ J ∧
      φ (Real.pi / (4 * τ)) = 0 ∧ θ (Real.pi / (4 * τ)) = 0 ∧
      deriv θ (Real.pi / (4 * τ)) = 1 ∧ deriv φ (Real.pi / (4 * τ)) = 1 / Real.sqrt 3 ∧
      IsFrenetCurveOn 1 (sphGeodesicSphereCurve φ θ) J ∧
      (∀ s ∈ J, deriv φ s ^ 2 + deriv θ s ^ 2 * Real.cos (φ s) ^ 2 = 4 / 3) ∧
      (∀ s ∈ J, printedKs2LHS φ θ s + 1 / 3 = 4 / (9 * Real.sin (τ * s) ^ 2)) ∧
      (∀ s ∈ J, deriv (spaceFormCurvature 1 (sphGeodesicSphereCurve φ θ)) s ≠ 0) ∧
      ((∀ s ∈ J, spaceFormTorsion 1 (sphGeodesicSphereCurve φ θ) s = τ) ∨
        (∀ s ∈ J, spaceFormTorsion 1 (sphGeodesicSphereCurve φ θ) s = -τ)) := by
  let s₀ : ℝ := Real.pi / (4 * τ)
  let J₀ : Set ℝ := Ioo (Real.pi / (6 * τ)) (Real.pi / (3 * τ))
  have hs₀ : s₀ ∈ J₀ := by
    refine ⟨?_, ?_⟩ <;> dsimp [s₀] <;>
      exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hJ₀_sub : J₀ ⊆ Ioo 0 (Real.pi / (2 * τ)) := fun s hs ↦
    ⟨lt_trans (div_pos Real.pi_pos (by positivity)) hs.1,
      lt_trans hs.2 (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith))⟩
  have htrig : ∀ s ∈ J₀, 0 < Real.sin (τ * s) ∧ Real.cos (τ * s) ≠ 0 := fun s hs ↦ by
    have h1 : 0 < τ * s := mul_pos hτ (lt_trans (div_pos Real.pi_pos (by positivity)) hs.1)
    have h2 : τ * s < Real.pi / 2 := by
      calc τ * s < τ * (Real.pi / (2 * τ)) := mul_lt_mul_of_pos_left (hJ₀_sub hs).2 hτ
        _ = Real.pi / 2 := by field_simp [hτ.ne']
    exact ⟨Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos]),
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩).ne'⟩
  let κg : ℝ → ℝ := fun s ↦ Real.cos (τ * s) / (Real.sqrt 3 * Real.sin (τ * s))
  have hκg_cd : ContDiffOn ℝ 3 κg J₀ := by
    have hnum : ContDiffOn ℝ 3 (fun s ↦ Real.cos (τ * s)) J₀ :=
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn
    have hden : ContDiffOn ℝ 3 (fun s ↦ Real.sqrt 3 * Real.sin (τ * s)) J₀ :=
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffOn
    exact hnum.div hden fun s hs ↦
      mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (htrig s hs).1.ne'
  obtain ⟨J, φ, θ, hJ_open, hJ_conn, hJ_sub, hs₀_J, hφ_cd, hθ_cd, hφ₀, hθ₀, hdθ₀, hdφ₀,
      hss2, _, hks2_base⟩ := exists_spherical_darboux_solution isOpen_Ioo hs₀ hκg_cd
  have hks2 : ∀ s ∈ J, printedKs2LHS φ θ s + 1 / 3 = 4 / (9 * Real.sin (τ * s) ^ 2) :=
    fun s hs ↦ by
      have hsin_ne : Real.sin (τ * s) ≠ 0 := (htrig s (hJ_sub hs)).1.ne'
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hκg_sq : κg s ^ 2 = Real.cos (τ * s) ^ 2 / (3 * Real.sin (τ * s) ^ 2) := by
        dsimp [κg]; rw [div_pow, mul_pow, h3]
      rw [hks2_base s hs, hκg_sq]
      calc
        1 / 9 + 4 / 3 * (Real.cos (τ * s) ^ 2 / (3 * Real.sin (τ * s) ^ 2)) + 1 / 3
            = (4 * Real.sin (τ * s) ^ 2 + 4 * Real.cos (τ * s) ^ 2) /
              (9 * Real.sin (τ * s) ^ 2) := by
          field_simp [hsin_ne]; ring
        _ = 4 * (Real.cos (τ * s) ^ 2 + Real.sin (τ * s) ^ 2) / (9 * Real.sin (τ * s) ^ 2) := by
          ring
        _ = 4 / (9 * Real.sin (τ * s) ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
  obtain ⟨hfrenet, hτ_const⟩ := repaired_remark_3_2_const_torsion hJ_open hJ_conn hτ.ne'
    hφ_cd hθ_cd (fun s hs ↦ (htrig s (hJ_sub hs)).1) (fun s hs ↦ (htrig s (hJ_sub hs)).2)
    hss2 hks2
  have hκ : ∀ s ∈ J, spaceFormCurvature 1 (sphGeodesicSphereCurve φ θ) s =
      1 / (Real.sqrt 3 * Real.sin (τ * s)) := fun s hs ↦
    (repaired_ks2_iff_curvature hJ_open (hφ_cd.of_le (by norm_num)) (hθ_cd.of_le (by norm_num))
      hss2 hs (htrig s (hJ_sub hs)).1).mp (hks2 s hs)
  have hκ'_ne : ∀ s ∈ J, deriv (spaceFormCurvature 1 (sphGeodesicSphereCurve φ θ)) s ≠ 0 :=
    fun s hs ↦
      (deriv_inv_sqrt3_sin_ne_zero hJ_open hτ.ne' hs hκ (htrig s (hJ_sub hs)).1
        (htrig s (hJ_sub hs)).2).2
  exact ⟨J, φ, θ, hJ_open, hJ_conn, hJ_sub.trans hJ₀_sub, hs₀_J, hφ_cd, hθ_cd, hφ₀, hθ₀,
    hdθ₀, hdφ₀, hfrenet, hss2, hks2, hκ'_ne, hτ_const⟩

end CounterexamplesAndRepairedTheorem

end Papers.arxiv_2411_19501
