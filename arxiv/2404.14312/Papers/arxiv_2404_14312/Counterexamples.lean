module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, M. Paul Laiu, Martin
   Frank, Cory D. Hauck, "Structure-preserving neural networks for the regularized entropy-based
   closure of the Boltzmann moment system", arXiv:2404.14312 (v1),
   https://arxiv.org/abs/2404.14312v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14312.SlabDivergence
public import Papers.arxiv_2404_14312.MomentError
public import Papers.arxiv_2404_14312.EntropyHyperbolicity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Concrete Intended-Domain Witnesses and Source Discrepancy Counterexamples

This module constructs concrete orthonormal spherical harmonic bases on the 2-sphere
`(unitSphere3, sphereMeasure3)` and the polynomial slab basis on `(ℝ, slabMeasure)` to witness
joint satisfiability of the paper's main theorems on their intended physical domains, and supplies
compiling counterexamples on genuine carriers for the three discrepancies documented in
`README.md#formalization-notes`. All results are proved unconditionally under standard Lean
axioms.

## Main declarations

- `m0Sphere`, `m1Basis2D`, `m1Basis3D`: concrete `L²(sphereMeasure3)`-orthonormal spherical
  harmonic moment bases on `𝕊²` for 2D `M₁` (`n = 2`) and 3D `M₁` (`n = 3`).
- `m1Basis3D_joint_witness`: joint instantiation of the main optimization, Hessian conditioning,
  rescaling, convexity, spherical harmonic reconstruction error, and PDE entropy dissipation /
  symmetrizable hyperbolicity theorems on `(unitSphere3, sphereMeasure3)` with `m1Basis3D`.
- `slabMonomials2`, `slabMonomials2_frontier_divergence`: concrete 1D slab `M₂` monomial basis
  `(1, X, X²)` with an explicit frontier point witnessing boundary divergence of `unregEntropy`.
- `counterexample_thm4_outer_bound_2D_M1`: counterexample on `(unitSphere3, sphereMeasure3)` with
  `m1Basis2D` to the printed outer bound omitting the factor `1 / m₀`.
- `mScaled`, `counterexample_eq_rel_f_f_tilde`, `counterexample_thm4_middle_bound_missing_m0`:
  counterexamples on `(unitSphere3, sphereMeasure3)` with constant `m₀ = 4` to the unscaled
  ansatz relation and middle moment error bound omitting `m₀` inside the exponential.
- `counterexample_eq_alpha_0_approx_extra_u0`: counterexample to the extraneous `u₀` factor in
  the printed fruncated gradient of the perspective extension.

## Source correspondence

Witnesses and errata counterexamples for `arXiv:2404.14312v1` (`theo_diverging_entropy`,
`lem_alpha_0`, `lem_reduced_dual_obj`, `lem_reduced_dual_min`, `lem_hessian_cond`, `thm_grad_h`,
`thm_reg_rescale`, `corr_h_convexity`, `eq_rel_f_f_tilde`, `theo_reg_ansatz_error`,
`eq:ugamma-diffs`, `theo_entropy_dissipation`, and `eq_alpha_0_approx`).
-/

@[expose] public section

namespace Papers.arxiv_2404_14312

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

/-! ### Auxiliary integration and geometry lemmas on the 2-sphere -/

section SphereHelpers

private theorem integral_sphereMeasure3_eq_mul_uniform {f : unitSphere3 → ℝ} :
    ∫ v, f v ∂sphereMeasure3 =
      sphereMeasure3.real Set.univ *
        ∫ v, f v ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  have h : ∫ v, f v ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      (sphereMeasure3.real Set.univ)⁻¹ * ∫ v, f v ∂sphereMeasure3 := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure]
    change ((sphereMeasure3 Set.univ)⁻¹).toReal • ∫ v, f v ∂sphereMeasure3 = _
    rw [ENNReal.toReal_inv, smul_eq_mul, Measure.real_def]
  rw [h, ← mul_assoc, mul_inv_cancel₀ sphereMeasure3_real_univ_pos.ne', one_mul]

private theorem integral_unitSphere3_coord_eq_zero (i : Fin 3) :
    ∫ v : unitSphere3, v.1 i ∂sphereMeasure3 = 0 := by
  rw [integral_sphereMeasure3_eq_mul_uniform]
  have hint :
      Integrable (fun v : unitSphere3 ↦ (v : EuclideanSpace ℝ (Fin 3)))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
    refine Integrable.of_bound continuous_subtype_val.aestronglyMeasurable 1
      (Eventually.of_forall fun v ↦ ?_)
    exact le_of_eq (mem_sphere_zero_iff_norm.mp v.2)
  have hcomm := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hint
  have hzero :
      ∫ v : unitSphere3, (v : EuclideanSpace ℝ (Fin 3))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 0 :=
    TauCeti.Probability.integral_coe_uniformSphereMeasure
  have hcoord :
      ∫ v : unitSphere3, v.1 i
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 0 := by
    simpa [EuclideanSpace.proj, PiLp.proj_apply, hzero] using hcomm
  rw [hcoord, mul_zero]

private theorem integral_unitSphere3_coord_mul_eq (i j : Fin 3) :
    ∫ v : unitSphere3, v.1 i * v.1 j ∂sphereMeasure3 =
      if i = j then sphereMeasure3.real Set.univ / 3 else 0 := by
  rw [integral_sphereMeasure3_eq_mul_uniform]
  have hinner :=
    TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hfun : (fun v : unitSphere3 ↦ v.1 i * v.1 j) =
      fun v : unitSphere3 ↦
        ⟪EuclideanSpace.single i (1 : ℝ), (v : EuclideanSpace ℝ (Fin 3))⟫ *
          ⟪EuclideanSpace.single j (1 : ℝ), (v : EuclideanSpace ℝ (Fin 3))⟫ := by
    ext v
    simp [EuclideanSpace.inner_single_left]
  rw [hfun, hinner]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [hdim, EuclideanSpace.inner_single_left]
  by_cases hij : i = j
  · subst hij
    simp [div_eq_mul_inv]
  · simp [hij]

private theorem unitSphere3_norm_sq_eq (v : unitSphere3) :
    (v.1 0) ^ 2 + (v.1 1) ^ 2 + (v.1 2) ^ 2 = 1 := by
  have h1 : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hsq : ‖v.1‖ ^ 2 = 1 := by rw [h1, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq
  exact hsq

private theorem abs_unitSphere3_coord_le_one (v : unitSphere3) (i : Fin 3) :
    |v.1 i| ≤ 1 := by
  have hle : ‖v.1 i‖ ≤ ‖v.1‖ := PiLp.norm_apply_le v.1 i
  rw [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp v.2] at hle
  exact hle

private noncomputable def northPole3 : unitSphere3 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

private noncomputable def southPole3 : unitSphere3 :=
  ⟨EuclideanSpace.single 0 (-1 : ℝ), by simp⟩

private theorem northPole3_coord_zero : northPole3.1 0 = 1 := by
  simp [northPole3]

private theorem southPole3_coord_zero : southPole3.1 0 = -1 := by
  simp [southPole3]

private theorem integral_scaled_coord_mul_eq (k l : Fin 3) :
    ∫ v : unitSphere3,
      (Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 k) *
        (Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 l) ∂sphereMeasure3 =
      if k = l then 1 else 0 := by
  have hA : 0 < sphereMeasure3.real Set.univ := sphereMeasure3_real_univ_pos
  have hfun : (fun v : unitSphere3 ↦
      (Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 k) *
        (Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 l)) =
      fun v : unitSphere3 ↦
        (Real.sqrt (3 / sphereMeasure3.real Set.univ) *
          Real.sqrt (3 / sphereMeasure3.real Set.univ)) * (v.1 k * v.1 l) := by
    ext v; ring
  rw [hfun, integral_const_mul, integral_unitSphere3_coord_mul_eq k l,
    Real.mul_self_sqrt (by positivity)]
  by_cases h : k = l
  · subst h
    simp only [↓reduceIte]
    field_simp [hA.ne']
  · simp [h]

private theorem integral_const_mul_scaled_coord_eq_zero (c : ℝ) (k : Fin 3) :
    ∫ v : unitSphere3,
      c * (Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 k) ∂sphereMeasure3 = 0 := by
  have hfun : (fun v : unitSphere3 ↦
      c * (Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 k)) =
      fun v : unitSphere3 ↦
        (c * Real.sqrt (3 / sphereMeasure3.real Set.univ)) * v.1 k := by
    ext v; ring
  rw [hfun, integral_const_mul, integral_unitSphere3_coord_eq_zero k, mul_zero]

private theorem integral_scaled_coord_mul_const_eq_zero (c : ℝ) (k : Fin 3) :
    ∫ v : unitSphere3,
      (Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 k) * c ∂sphereMeasure3 = 0 := by
  have hfun : (fun v : unitSphere3 ↦
      (Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 k) * c) =
      fun v : unitSphere3 ↦
        (c * Real.sqrt (3 / sphereMeasure3.real Set.univ)) * v.1 k := by
    ext v; ring
  rw [hfun, integral_const_mul, integral_unitSphere3_coord_eq_zero k, mul_zero]

end SphereHelpers

/-! ### Part 1A: 2D `M₁` Orthonormal Spherical Harmonic Basis on `𝕊²` -/

section SphereBasis2D

/-- Zeroth normalized spherical harmonic constant `m₀ = |𝕊²|⁻¹/² = 1 / √(4π)`. -/
noncomputable def m0Sphere : ℝ :=
  (sphereMeasure3.real Set.univ)⁻¹.sqrt

theorem m0Sphere_def : m0Sphere = (sphereMeasure3.real Set.univ)⁻¹.sqrt := rfl

theorem m0Sphere_eq_one_div_sqrt :
    m0Sphere = 1 / Real.sqrt (sphereMeasure3.real Set.univ) := by
  rw [m0Sphere_def, Real.sqrt_inv, one_div]

theorem m0Sphere_eq_inv_sqrt_four_pi :
    m0Sphere = 1 / Real.sqrt (4 * Real.pi) := by
  rw [m0Sphere_eq_one_div_sqrt, sphereMeasure3_real_univ]

theorem m0Sphere_pos : 0 < m0Sphere := by
  rw [m0Sphere_eq_one_div_sqrt]
  exact div_pos one_pos (Real.sqrt_pos.mpr sphereMeasure3_real_univ_pos)

/-- Concrete 2D `M₁` orthonormal spherical harmonic moment basis on `𝕊²` (`n = 2`, `n + 1 = 3`):
`m(v) = [|𝕊²|⁻¹/², √(3 / |𝕊²|) v₀, √(3 / |𝕊²|) v₁]ᵀ`. -/
noncomputable def m1Basis2D (v : unitSphere3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![m0Sphere,
    Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 0,
    Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 1]

theorem m1Basis2D_zero : ∀ v : unitSphere3, m1Basis2D v 0 = m0Sphere :=
  fun _ ↦ rfl

theorem continuous_m1Basis2D : Continuous m1Basis2D := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val)
  · exact continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val)

theorem measurable_m1Basis2D : Measurable m1Basis2D :=
  continuous_m1Basis2D.measurable

/-- Uniform Euclidean norm bound `‖m1Basis2D v‖ ≤ √(4 / |𝕊²|)` on `𝕊²`. -/
theorem m1Basis2D_norm_le :
    ∀ v : unitSphere3, ‖m1Basis2D v‖ ≤ Real.sqrt (4 / sphereMeasure3.real Set.univ) := by
  intro v
  have hA : 0 < sphereMeasure3.real Set.univ := sphereMeasure3_real_univ_pos
  have hsq : ‖m1Basis2D v‖ ^ 2 ≤ (Real.sqrt (4 / sphereMeasure3.real Set.univ)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    simp only [m1Basis2D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [m0Sphere_def, Real.sq_sqrt (inv_nonneg.mpr hA.le), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 3 / sphereMeasure3.real Set.univ)]
    have hsum : (v.1 0) ^ 2 + (v.1 1) ^ 2 ≤ 1 := by
      linarith [unitSphere3_norm_sq_eq v, sq_nonneg (v.1 2)]
    have hcoeff : 0 ≤ 3 / sphereMeasure3.real Set.univ := by positivity
    have hbound : (3 / sphereMeasure3.real Set.univ) * ((v.1 0) ^ 2 + (v.1 1) ^ 2) ≤
        3 / sphereMeasure3.real Set.univ := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hsum hcoeff
    have hadd : (sphereMeasure3.real Set.univ)⁻¹ + 3 / sphereMeasure3.real Set.univ =
        4 / sphereMeasure3.real Set.univ := by
      field_simp [hA.ne']
      ring
    linarith
  nlinarith [norm_nonneg (m1Basis2D v), Real.sqrt_nonneg (4 / sphereMeasure3.real Set.univ)]

theorem isBounded_range_m1Basis2D : Bornology.IsBounded (Set.range m1Basis2D) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))]
  refine ⟨Real.sqrt (4 / sphereMeasure3.real Set.univ), ?_⟩
  rintro _ ⟨v, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using m1Basis2D_norm_le v

/-- Uniform entrywise sup-norm bound `|m1Basis2D v i| ≤ √(3 / |𝕊²|)` matching `√((n + 1) / |𝕊²|)`
for `n = 2`. -/
theorem m1Basis2D_entry_le :
    ∀ (v : unitSphere3) (i : Fin 3),
      |m1Basis2D v i| ≤ Real.sqrt (3 / sphereMeasure3.real Set.univ) := by
  intro v i
  have hA : 0 < sphereMeasure3.real Set.univ := sphereMeasure3_real_univ_pos
  fin_cases i
  · change |m0Sphere| ≤ Real.sqrt (3 / sphereMeasure3.real Set.univ)
    rw [abs_of_pos m0Sphere_pos, m0Sphere_def]
    refine Real.sqrt_le_sqrt ?_
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by norm_num) hA.le
  · change |Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 0| ≤
      Real.sqrt (3 / sphereMeasure3.real Set.univ)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_unitSphere3_coord_le_one v 0)
  · change |Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 1| ≤
      Real.sqrt (3 / sphereMeasure3.real Set.univ)
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_unitSphere3_coord_le_one v 1)

/-- Exact `L²(sphereMeasure3)`-orthonormality of the 2D `M₁` spherical harmonic basis. -/
theorem m1Basis2D_orthonormal :
    ∀ i j : Fin 3,
      ∫ v, m1Basis2D v i * m1Basis2D v j ∂sphereMeasure3 = if i = j then 1 else 0 := by
  intro i j
  have h00 : ∫ _v : unitSphere3, m0Sphere * m0Sphere ∂sphereMeasure3 = 1 := by
    rw [integral_const, smul_eq_mul, m0Sphere_def,
      Real.mul_self_sqrt (inv_nonneg.mpr sphereMeasure3_real_univ_pos.le)]
    exact mul_inv_cancel₀ sphereMeasure3_real_univ_pos.ne'
  fin_cases i <;> fin_cases j <;>
    simp only [m1Basis2D, WithLp.ofLp_toLp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, h00, integral_const_mul_scaled_coord_eq_zero,
      integral_scaled_coord_mul_const_eq_zero, integral_scaled_coord_mul_eq]

end SphereBasis2D

/-! ### Part 1B: 3D `M₁` Orthonormal Spherical Harmonic Basis and Joint Non-Vacuity Witness -/

section SphereBasis3D

/-- Concrete 3D `M₁` orthonormal spherical harmonic moment basis on `𝕊²` (`n = 3`, `n + 1 = 4`):
`m(v) = [|𝕊²|⁻¹/², √(3 / |𝕊²|) v₀, √(3 / |𝕊²|) v₁, √(3 / |𝕊²|) v₂]ᵀ`. -/
noncomputable def m1Basis3D (v : unitSphere3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![m0Sphere,
    Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 0,
    Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 1,
    Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 2]

theorem m1Basis3D_zero : ∀ v : unitSphere3, m1Basis3D v 0 = m0Sphere :=
  fun _ ↦ rfl

theorem continuous_m1Basis3D : Continuous m1Basis3D := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_const
  · exact continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val)
  · exact continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val)
  · exact continuous_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)

theorem measurable_m1Basis3D : Measurable m1Basis3D :=
  continuous_m1Basis3D.measurable

/-- Exact constant Euclidean norm `‖m1Basis3D v‖ = √(4 / |𝕊²|)` for every `v ∈ 𝕊²`. -/
theorem m1Basis3D_norm_eq :
    ∀ v : unitSphere3, ‖m1Basis3D v‖ = Real.sqrt (4 / sphereMeasure3.real Set.univ) := by
  intro v
  have hA : 0 < sphereMeasure3.real Set.univ := sphereMeasure3_real_univ_pos
  have hsq : ‖m1Basis3D v‖ ^ 2 = (Real.sqrt (4 / sphereMeasure3.real Set.univ)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Real.sq_sqrt (by positivity)]
    simp only [m1Basis3D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [m0Sphere_def, Real.sq_sqrt (inv_nonneg.mpr hA.le), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 3 / sphereMeasure3.real Set.univ)]
    have hsum := unitSphere3_norm_sq_eq v
    have hmul :
        (3 / sphereMeasure3.real Set.univ) * (v.1 0) ^ 2 +
          (3 / sphereMeasure3.real Set.univ) * (v.1 1) ^ 2 +
          (3 / sphereMeasure3.real Set.univ) * (v.1 2) ^ 2 =
        3 / sphereMeasure3.real Set.univ := by
      calc (3 / sphereMeasure3.real Set.univ) * (v.1 0) ^ 2 +
              (3 / sphereMeasure3.real Set.univ) * (v.1 1) ^ 2 +
              (3 / sphereMeasure3.real Set.univ) * (v.1 2) ^ 2
          = (3 / sphereMeasure3.real Set.univ) *
              ((v.1 0) ^ 2 + (v.1 1) ^ 2 + (v.1 2) ^ 2) := by ring
        _ = (3 / sphereMeasure3.real Set.univ) * 1 := by rw [hsum]
        _ = 3 / sphereMeasure3.real Set.univ := mul_one _
    have hadd : (sphereMeasure3.real Set.univ)⁻¹ + 3 / sphereMeasure3.real Set.univ =
        4 / sphereMeasure3.real Set.univ := by
      field_simp [hA.ne']
      ring
    linarith
  nlinarith [norm_nonneg (m1Basis3D v), Real.sqrt_nonneg (4 / sphereMeasure3.real Set.univ)]

theorem isBounded_range_m1Basis3D : Bornology.IsBounded (Set.range m1Basis3D) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 4))]
  refine ⟨Real.sqrt (4 / sphereMeasure3.real Set.univ), ?_⟩
  rintro _ ⟨v, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using le_of_eq (m1Basis3D_norm_eq v)

/-- Exact `L²(sphereMeasure3)`-orthonormality of the 3D `M₁` spherical harmonic basis. -/
theorem m1Basis3D_orthonormal :
    ∀ i j : Fin 4,
      ∫ v, m1Basis3D v i * m1Basis3D v j ∂sphereMeasure3 = if i = j then 1 else 0 := by
  intro i j
  have h00 : ∫ _v : unitSphere3, m0Sphere * m0Sphere ∂sphereMeasure3 = 1 := by
    rw [integral_const, smul_eq_mul, m0Sphere_def,
      Real.mul_self_sqrt (inv_nonneg.mpr sphereMeasure3_real_univ_pos.le)]
    exact mul_inv_cancel₀ sphereMeasure3_real_univ_pos.ne'
  fin_cases i <;> fin_cases j <;>
    simp only [m1Basis3D, WithLp.ofLp_toLp, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, h00, integral_const_mul_scaled_coord_eq_zero,
      integral_scaled_coord_mul_const_eq_zero, integral_scaled_coord_mul_eq]

/-- At the isotropic multiplier `β = 0`, the formal moment map vanishes for `m1Basis3D`. -/
theorem psiMap_m1Basis3D_zero (γ : ℝ) :
    psiMap sphereMeasure3 m1Basis3D m0Sphere γ 0 = 0 := by
  have : IsFiniteMeasure sphereMeasure3 := isFiniteMeasure_sphereMeasure3
  have : NeZero sphereMeasure3 := neZero_sphereMeasure3
  rw [psiMap_eq_inv_smul_integral_add (μ := sphereMeasure3) measurable_m1Basis3D
    isBounded_range_m1Basis3D m0Sphere_pos m1Basis3D_zero γ 0]
  simp only [inner_zero_left, Real.exp_zero, one_smul, smul_zero, add_zero]
  have hint : Integrable (fun v : unitSphere3 ↦ frunc (m1Basis3D v)) sphereMeasure3 := by
    refine Integrable.of_bound
      (fruncCLM.continuous.comp continuous_m1Basis3D).aestronglyMeasurable
      (Real.sqrt (4 / sphereMeasure3.real Set.univ))
      (Eventually.of_forall fun v ↦
        (norm_frunc_le (m1Basis3D v)).trans_eq (m1Basis3D_norm_eq v))
  have hzero : ∫ v, frunc (m1Basis3D v) ∂sphereMeasure3 = 0 := by
    ext k
    have hcomm := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) k) hint
    change (EuclideanSpace.proj (𝕜 := ℝ) k) (∫ v, frunc (m1Basis3D v) ∂sphereMeasure3) = 0
    rw [← hcomm]
    fin_cases k
    · change ∫ v : unitSphere3, Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 0
          ∂sphereMeasure3 = 0
      rw [integral_const_mul, integral_unitSphere3_coord_eq_zero 0, mul_zero]
    · change ∫ v : unitSphere3, Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 1
          ∂sphereMeasure3 = 0
      rw [integral_const_mul, integral_unitSphere3_coord_eq_zero 1, mul_zero]
    · change ∫ v : unitSphere3, Real.sqrt (3 / sphereMeasure3.real Set.univ) * v.1 2
          ∂sphereMeasure3 = 0
      rw [integral_const_mul, integral_unitSphere3_coord_eq_zero 2, mul_zero]
  rw [hzero, smul_zero]

/-- At the isotropic normalized moment `w = 0`, the unique reduced dual minimizer is `0`. -/
theorem reducedDualMin_m1Basis3D_zero {γ : ℝ} (hγ : 0 < γ) :
    reducedDualMin sphereMeasure3 m1Basis3D m0Sphere γ 0 = 0 := by
  have : IsFiniteMeasure sphereMeasure3 := isFiniteMeasure_sphereMeasure3
  have : NeZero sphereMeasure3 := neZero_sphereMeasure3
  have h := reducedDualMin_psiMap (μ := sphereMeasure3) measurable_m1Basis3D
    isBounded_range_m1Basis3D m0Sphere_pos m1Basis3D_zero hγ 0
  rwa [psiMap_m1Basis3D_zero γ] at h

/-- Joint intended-domain non-vacuity witness instantiating the dual optimization, Hessian
conditioning, entropy rescaling, convexity, printed spherical harmonic error bound, and PDE
entropy dissipation / symmetrizable hyperbolicity theorems on `(unitSphere3, sphereMeasure3)` with
the concrete 3D `M₁` spherical harmonic basis `m1Basis3D`, `γ = 1`, `M = 1`, constant isotropic
collision kernel `k ≡ 1`, and isotropic equilibrium state `u = consVec 1 0`. -/
theorem m1Basis3D_joint_witness :
    let u : EuclideanSpace ℝ (Fin 4) := consVec 1 0
    let uField : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun _ _ ↦ u
    (dualMin sphereMeasure3 m1Basis3D 1 u 0 =
      thetaMap sphereMeasure3 m1Basis3D m0Sphere (frunc (dualMin sphereMeasure3 m1Basis3D 1 u))) ∧
    StrictConvexOn ℝ Set.univ (reducedDualObj sphereMeasure3 m1Basis3D m0Sphere 1 0) ∧
    (∃! β, IsMinOn (reducedDualObj sphereMeasure3 m1Basis3D m0Sphere 1 0) Set.univ β) ∧
    (reducedHessian sphereMeasure3 m1Basis3D m0Sphere 1 0).PosDef ∧
    (TauCeti.conditionNumber
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian sphereMeasure3 m1Basis3D m0Sphere 1 0)) ≤
      1 + (1 : ℝ)⁻¹ * Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_reducedHessian sphereMeasure3 m1Basis3D m0Sphere 0 0).eigenvalues) ∧
    HasGradientAt (partRegEntropy sphereMeasure3 m1Basis3D 1)
      (entropyGrad sphereMeasure3 m1Basis3D 1 u) u ∧
    (partRegEntropy sphereMeasure3 m1Basis3D 1 u =
      u 0 * reducedEntropy sphereMeasure3 m1Basis3D m0Sphere 1 (frunc (normalizeVec u)) +
        (u 0 / m0Sphere) * Real.log (u 0)) ∧
    StrictConvexOn ℝ {x : EuclideanSpace ℝ (Fin 4) | 0 < x 0}
      (partRegEntropy sphereMeasure3 m1Basis3D 1) ∧
    ‖gradReconstructedMoment sphereMeasure3 m1Basis3D 1 u - u‖ ≤
      u 0 * ((1 : ℝ) * 1 +
        (4 : ℝ) * Real.sqrt ((4 : ℝ) / sphereMeasure3.real Set.univ) *
          (1 - Real.exp (-((1 : ℝ) / 2) * (1 : ℝ) ^ 2))) ∧
    ((∀ i : Fin 3,
        gradient (partRegEntropyFlux sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3)))
            m1Basis3D 1 i) (uField 0 0) =
          (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (dualFluxHessian sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m1Basis3D i
              (entropyGrad sphereMeasure3 m1Basis3D 1 (uField 0 0)) *
              entropyHessian sphereMeasure3 m1Basis3D m0Sphere 1 (uField 0 0))).adjoint
            (gradient (partRegEntropy sphereMeasure3 m1Basis3D 1) (uField 0 0))) ∧
      (entropyHessian sphereMeasure3 m1Basis3D m0Sphere 1 (uField 0 0)).PosDef ∧
      (∀ a : Fin 3 → ℝ,
        let A := (∑ i : Fin 3, a i •
          dualFluxHessian sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m1Basis3D i
            (entropyGrad sphereMeasure3 m1Basis3D 1 (uField 0 0))) *
          entropyHessian sphereMeasure3 m1Basis3D m0Sphere 1 (uField 0 0)
        ∃ (B : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (d : Fin 4 → ℝ),
          ∀ j : Fin 4, Matrix.toEuclideanCLM (𝕜 := ℝ) A (B j) = d j • B j)) := by
  have : IsFiniteMeasure sphereMeasure3 := isFiniteMeasure_sphereMeasure3
  have : NeZero sphereMeasure3 := neZero_sphereMeasure3
  set u : EuclideanSpace ℝ (Fin 4) := consVec 1 0
  set uField : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun _ _ ↦ u
  set k : unitSphere3 → unitSphere3 → ℝ := fun _ _ ↦ 1
  have hu0 : u 0 = 1 := rfl
  have hu_pos : 0 < u 0 := by rw [hu0]; exact zero_lt_one
  have hnorm_u : frunc (normalizeVec u) = 0 := by
    rw [frunc_normalizeVec, hu0, inv_one, one_smul, frunc_consVec]
  have hmin_zero :
      reducedDualMin sphereMeasure3 m1Basis3D m0Sphere 1 (frunc (normalizeVec u)) = 0 := by
    rw [hnorm_u]
    exact reducedDualMin_m1Basis3D_zero zero_lt_one
  have hM :
      reducedDualMin sphereMeasure3 m1Basis3D (1 / Real.sqrt (sphereMeasure3.real Set.univ)) 1
        (frunc (normalizeVec u)) ∈ multiplierBall 3 1 := by
    rw [← m0Sphere_eq_one_div_sqrt, hmin_zero, mem_multiplierBall_iff, norm_zero]
    exact zero_lt_one
  have hm0_div : ∀ v, m1Basis3D v 0 = 1 / Real.sqrt (sphereMeasure3.real Set.univ) := fun v ↦ by
    rw [m1Basis3D_zero v, m0Sphere_eq_one_div_sqrt]
  have hm_norm :
      ∀ v, ‖m1Basis3D v‖ ≤ Real.sqrt (((3 : ℕ) + 1 : ℝ) / sphereMeasure3.real Set.univ) :=
    fun v ↦ by
      have h4 : ((3 : ℕ) + 1 : ℝ) = 4 := by norm_num
      rw [h4]
      exact le_of_eq (m1Basis3D_norm_eq v)
  have hlem1 := dualMin_zero_eq_theta (μ := sphereMeasure3) measurable_m1Basis3D
    isBounded_range_m1Basis3D m0Sphere_pos m1Basis3D_zero 1 hu0
    (dualMin_spec (μ := sphereMeasure3) measurable_m1Basis3D isBounded_range_m1Basis3D
      m0Sphere_pos m1Basis3D_zero zero_lt_one hu_pos)
  have hlem2 := strictConvexOn_reducedDualObj (μ := sphereMeasure3) measurable_m1Basis3D
    isBounded_range_m1Basis3D m0Sphere_pos m1Basis3D_zero zero_lt_one 0
  have hlem3 := existsUnique_isMinOn_reducedDualObj (μ := sphereMeasure3) measurable_m1Basis3D
    isBounded_range_m1Basis3D m0Sphere_pos m1Basis3D_zero zero_lt_one 0
  have hlem4_pd := reducedHessian_posDef (μ := sphereMeasure3) measurable_m1Basis3D
    isBounded_range_m1Basis3D m0Sphere_pos zero_lt_one 0
  have hlem4_cond := conditionNumber_reducedHessian_le (μ := sphereMeasure3) measurable_m1Basis3D
    isBounded_range_m1Basis3D m0Sphere_pos zero_lt_one 0
  have hthm2 := hasGradientAt_partRegEntropy (μ := sphereMeasure3) measurable_m1Basis3D
    isBounded_range_m1Basis3D m0Sphere_pos m1Basis3D_zero zero_lt_one hu_pos
  have hthm3 := partRegEntropy_eq_rescale (μ := sphereMeasure3) measurable_m1Basis3D
    isBounded_range_m1Basis3D m0Sphere_pos m1Basis3D_zero zero_lt_one hu_pos
  have hcorr1 := strictConvexOn_partRegEntropy (μ := sphereMeasure3) measurable_m1Basis3D
    isBounded_range_m1Basis3D m0Sphere_pos m1Basis3D_zero zero_lt_one
  have hthm4 := norm_gradReconstructedMoment_sub_le_sphericalHarmonic_printed
    measurable_m1Basis3D hm0_div hm_norm (by decide : 4 ≤ 3 + 1) zero_lt_one hu_pos hM
  have h4cast : ((3 : ℕ) + 1 : ℝ) = 4 := by norm_num
  rw [h4cast] at hthm4
  have hpde :
      (0 : EuclideanSpace ℝ (Fin 4)) + ∑ i : Fin 3,
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (dualFluxHessian sphereMeasure3 (fun v ↦ (v : EuclideanSpace ℝ (Fin 3))) m1Basis3D i
            (entropyGrad sphereMeasure3 m1Basis3D 1 (uField 0 0)) *
            entropyHessian sphereMeasure3 m1Basis3D m0Sphere 1 (uField 0 0)) 0 =
      momentVec sphereMeasure3 m1Basis3D
        (collisionOp sphereMeasure3 k
          (expAnsatz m1Basis3D (entropyGrad sphereMeasure3 m1Basis3D 1 (uField 0 0)))) := by
    have hfr_g : frunc (entropyGrad sphereMeasure3 m1Basis3D 1 u) = 0 := by
      rw [entropyGrad_def, frunc_sub, frunc_smul, frunc_consVec, smul_zero, sub_zero,
        frunc_dualMin_eq_reducedDualMin (μ := sphereMeasure3) measurable_m1Basis3D
          isBounded_range_m1Basis3D m0Sphere_pos m1Basis3D_zero zero_lt_one hu_pos, hmin_zero]
    have hexp_const : ∀ v : unitSphere3,
        expAnsatz m1Basis3D (entropyGrad sphereMeasure3 m1Basis3D 1 u) v =
          Real.exp (entropyGrad sphereMeasure3 m1Basis3D 1 u 0 * m0Sphere) := fun v ↦ by
      rw [expAnsatz_def, inner_eq_head_add_frunc, hfr_g, inner_zero_left, add_zero,
        m1Basis3D_zero v]
    have hcoll_zero : ∀ v : unitSphere3,
        collisionOp sphereMeasure3 k
          (expAnsatz m1Basis3D (entropyGrad sphereMeasure3 m1Basis3D 1 u)) v = 0 := fun v ↦ by
      rw [collisionOp_def]
      have hfun : (fun v' : unitSphere3 ↦
          k v v' * (expAnsatz m1Basis3D (entropyGrad sphereMeasure3 m1Basis3D 1 u) v' -
            expAnsatz m1Basis3D (entropyGrad sphereMeasure3 m1Basis3D 1 u) v)) = fun _ ↦ 0 := by
        ext v'
        rw [hexp_const v', hexp_const v, sub_self, mul_zero]
      rw [hfun, integral_zero]
    have hcoll_fun : collisionOp sphereMeasure3 k
        (expAnsatz m1Basis3D (entropyGrad sphereMeasure3 m1Basis3D 1 u)) =
        fun _ ↦ (0 : ℝ) * (0 : ℝ) := by
      ext v; simp [hcoll_zero v]
    simp only [uField, map_zero, Finset.sum_const_zero, add_zero]
    rw [hcoll_fun, momentVec_smul, zero_smul]
  have hk_bdd : Bornology.IsBounded (Set.range (Function.uncurry k)) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨⟨_, _⟩, rfl⟩; simp [k]⟩
  have hthm5 := partReg_sphere3_entropy_dissipation_and_hyperbolic
    measurable_m1Basis3D isBounded_range_m1Basis3D
    (k := k) measurable_const hk_bdd (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl)
    m0Sphere_pos m1Basis3D_zero zero_lt_one
    (uField := uField) (t := 0) (x := 0) (ut := 0) (ux := fun _ ↦ 0)
    hu_pos (hasDerivAt_const (0 : ℝ) u) (fun _ ↦ hasDerivAt_const (0 : ℝ) u) hpde
  exact ⟨hlem1, hlem2, hlem3, hlem4_pd, hlem4_cond, hthm2, hthm3, hcorr1, hthm4,
    hthm5.1, hthm5.2.2.2.2.1, hthm5.2.2.2.2.2.2⟩

end SphereBasis3D

/-! ### Part 1C: 1D Slab Monomial Basis `M₂` and Frontier Divergence Witness -/

section SlabBasisWitness

/-- Concrete 1D slab monomial basis `(1, X, X²)` (`n = 2`) on `[-1, 1]`. -/
noncomputable def slabMonomials2 : Fin 3 → Polynomial ℝ :=
  ![1, Polynomial.X, Polynomial.X ^ 2]

theorem slabMonomials2_zero : slabMonomials2 0 = Polynomial.C 1 := by
  simp [slabMonomials2]

theorem linearIndependent_slabMonomials2 : LinearIndependent ℝ slabMonomials2 := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  rw [Fin.sum_univ_three] at hsum
  simp only [slabMonomials2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Algebra.smul_def, Polynomial.algebraMap_eq] at hsum
  have h0 : (Polynomial.C (c 0) * 1 + Polynomial.C (c 1) * Polynomial.X +
      Polynomial.C (c 2) * Polynomial.X ^ 2).coeff 0 = 0 := by
    rw [hsum, Polynomial.coeff_zero]
  have h1 : (Polynomial.C (c 0) * 1 + Polynomial.C (c 1) * Polynomial.X +
      Polynomial.C (c 2) * Polynomial.X ^ 2).coeff 1 = 0 := by
    rw [hsum, Polynomial.coeff_zero]
  have h2 : (Polynomial.C (c 0) * 1 + Polynomial.C (c 1) * Polynomial.X +
      Polynomial.C (c 2) * Polynomial.X ^ 2).coeff 2 = 0 := by
    rw [hsum, Polynomial.coeff_zero]
  simp only [mul_one, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow] at h0 h1 h2
  norm_num at h0 h1 h2
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The point-mass moment `[1, 1]ᵀ` at `v₀ = 1` lies on the frontier of the reduced realizable set
for the 1D slab `M₂` basis `(1, X, X²)`. -/
theorem mem_frontier_slabMonomials2 :
    (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) ∈
      frontier (reducedRealizableSet slabMeasure (polyMomentBasis slabMonomials2)) := by
  set w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set S := reducedRealizableSet slabMeasure (polyMomentBasis slabMonomials2)
  refine ⟨?_, ?_⟩
  · have hmem := inv_smul_frunc_mem_closure_reducedRealizableSet
      zero_lt_one slabMonomials2_zero (v₀ := (1 : ℝ)) (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
    have heq : (1 : ℝ)⁻¹ • frunc (polyMomentBasis slabMonomials2 1) = w₀ := by
      ext i
      fin_cases i <;> simp [w₀, slabMonomials2]
    rwa [heq] at hmem
  · intro hint
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w₀ hint
    set w₁ : EuclideanSpace ℝ (Fin 2) := w₀ + (ε / 2) • EuclideanSpace.single 0 (1 : ℝ)
    have hw₁_ball : w₁ ∈ Metric.ball w₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w₁ - w₀ = (ε / 2) • EuclideanSpace.single 0 (1 : ℝ) := add_sub_cancel_left _ _
      have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
        have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp
        nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hsingle, mul_one]
      linarith
    have hw₁_S : w₁ ∈ S := interior_subset (hball hw₁_ball)
    rcases hw₁_S with ⟨⟨g, hg, hmg⟩, _⟩
    have hg_int : Integrable g slabMeasure := by
      have h0 := (headCoordCLM (n := 2)).integrable_comp hg.2.1
      simpa [headCoordCLM_apply, polyMomentBasis_apply, slabMonomials2] using h0
    have hint_g : ∫ v, g v ∂slabMeasure = 1 := by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hmg
      rw [consVec_zero, momentVec_apply hg.2.1 0] at h0
      simpa [slabMonomials2] using h0
    have hint_gv : Integrable (fun v ↦ g v * v) slabMeasure := by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).integrable_comp hg.2.1
      simpa [EuclideanSpace.proj, PiLp.proj_apply, slabMonomials2] using h1
    have hw₁_0 : w₁ 0 = ∫ v, g v * v ∂slabMeasure := by
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x (Fin.succ 0)) hmg
      rw [consVec_succ, momentVec_apply hg.2.1 (Fin.succ 0)] at h1
      simpa [slabMonomials2] using h1.symm
    have hle : w₁ 0 ≤ 1 := by
      rw [hw₁_0, ← hint_g]
      refine integral_mono_ae hint_gv hg_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact mul_le_of_le_one_right (hg.1 v) hv.2
    have hval : w₁ 0 = 1 + ε / 2 := by
      simp [w₁, w₀]
    linarith

/-- Nonempty frontier divergence witness instantiating `tendsto_unregEntropy_frontier_slab` on the
concrete 1D slab `M₂` monomial basis `(1, X, X²)`. -/
theorem slabMonomials2_frontier_divergence :
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    w₀ ∈ frontier (reducedRealizableSet slabMeasure (polyMomentBasis slabMonomials2)) ∧
    Filter.Tendsto
      (fun w ↦ unregEntropy slabMeasure (polyMomentBasis slabMonomials2) (consVec 1 w))
      (nhdsWithin w₀ (reducedRealizableSet slabMeasure (polyMomentBasis slabMonomials2)))
      Filter.atTop :=
  ⟨mem_frontier_slabMonomials2,
    tendsto_unregEntropy_frontier_slab linearIndependent_slabMonomials2 zero_lt_one
      slabMonomials2_zero mem_frontier_slabMonomials2⟩

end SlabBasisWitness

/-! ### Part 2A: Counterexample 1 (Missing `1 / m₀` in Printed Outer Bound for 2D `M₁`) -/

section Counterexample1

private theorem sphereMeasure3_cap_pos :
    0 < sphereMeasure3.real {v : unitSphere3 | (39 / 40 : ℝ) ≤ v.1 0} := by
  have : IsFiniteMeasure sphereMeasure3 := isFiniteMeasure_sphereMeasure3
  set B : Set unitSphere3 := {v : unitSphere3 | (39 / 40 : ℝ) ≤ v.1 0}
  have hsub : Metric.ball northPole3 (1 / 40 : ℝ) ⊆ B := by
    intro v hv
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] at hv
    have hcoord : |v.1 0 - 1| < 1 / 40 := by
      have h1 : ‖(v.1 - northPole3.1) 0‖ ≤ ‖v.1 - northPole3.1‖ :=
        PiLp.norm_apply_le (v.1 - northPole3.1) 0
      rw [PiLp.sub_apply, northPole3_coord_zero, Real.norm_eq_abs] at h1
      exact h1.trans_lt hv
    have hlow := (abs_lt.mp hcoord).1
    change (39 / 40 : ℝ) ≤ v.1 0
    linarith
  have hopen_pos : 0 < sphereMeasure3 (Metric.ball northPole3 (1 / 40 : ℝ)) := by
    have : sphereMeasure3.IsOpenPosMeasure :=
      Measure.toSphere.instIsOpenPosMeasure (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    exact Metric.isOpen_ball.measure_pos sphereMeasure3
      ⟨northPole3, Metric.mem_ball_self (by norm_num)⟩
  have hB_pos : 0 < sphereMeasure3 B := hopen_pos.trans_le (measure_mono hsub)
  rw [Measure.real_def]
  exact ENNReal.toReal_pos hB_pos.ne' (measure_ne_top sphereMeasure3 B)

private theorem sphere_exp_ratio_ge_nine_tenths {c : ℝ}
    (hc : 1600 * sphereMeasure3.real Set.univ /
        sphereMeasure3.real {v : unitSphere3 | (39 / 40 : ℝ) ≤ v.1 0} ≤ c) :
    (9 / 10 : ℝ) * ∫ v : unitSphere3, Real.exp (c * v.1 0) ∂sphereMeasure3 ≤
      ∫ v : unitSphere3, v.1 0 * Real.exp (c * v.1 0) ∂sphereMeasure3 := by
  have : IsFiniteMeasure sphereMeasure3 := isFiniteMeasure_sphereMeasure3
  set A : Set unitSphere3 := {v : unitSphere3 | (19 / 20 : ℝ) ≤ v.1 0}
  set B : Set unitSphere3 := {v : unitSphere3 | (39 / 40 : ℝ) ≤ v.1 0}
  set δ : ℝ := sphereMeasure3.real B
  have hδ : 0 < δ := sphereMeasure3_cap_pos
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.comp
        continuous_subtype_val.measurable)
  have hB_meas : MeasurableSet B :=
    measurableSet_le measurable_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.comp
        continuous_subtype_val.measurable)
  have hBA : B ⊆ A := fun v hv ↦ by
    change (19 / 20 : ℝ) ≤ v.1 0
    linarith [show (39 / 40 : ℝ) ≤ v.1 0 from hv]
  have hc_pos : 0 < c :=
    lt_of_lt_of_le
      (div_pos (mul_pos (by norm_num) sphereMeasure3_real_univ_pos) sphereMeasure3_cap_pos) hc
  have hint_exp : Integrable (fun v : unitSphere3 ↦ Real.exp (c * v.1 0)) sphereMeasure3 := by
    have hcont : Continuous (fun v : unitSphere3 ↦ Real.exp (c * v.1 0)) :=
      Real.continuous_exp.comp (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val))
    refine Integrable.of_bound hcont.aestronglyMeasurable (Real.exp c)
      (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hv1 : v.1 0 ≤ 1 := (le_abs_self _).trans (abs_unitSphere3_coord_le_one v 0)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hint_vexp :
      Integrable (fun v : unitSphere3 ↦ v.1 0 * Real.exp (c * v.1 0)) sphereMeasure3 := by
    have hcont : Continuous (fun v : unitSphere3 ↦ v.1 0 * Real.exp (c * v.1 0)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val).mul
        (Real.continuous_exp.comp (continuous_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val)))
    refine Integrable.of_bound hcont.aestronglyMeasurable (Real.exp c)
      (Eventually.of_forall fun v ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hv1 : v.1 0 ≤ 1 := (le_abs_self _).trans (abs_unitSphere3_coord_le_one v 0)
    calc |v.1 0| * Real.exp (c * v.1 0)
        ≤ 1 * Real.exp c :=
          mul_le_mul (abs_unitSphere3_coord_le_one v 0) (Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_pos _).le zero_le_one
      _ = Real.exp c := one_mul _
  set f : unitSphere3 → ℝ := fun v ↦ (v.1 0 - 9 / 10) * Real.exp (c * v.1 0)
  have hf_int : Integrable f sphereMeasure3 := by
    have hfun : f = fun v ↦ v.1 0 * Real.exp (c * v.1 0) - (9 / 10) * Real.exp (c * v.1 0) := by
      ext v; ring
    rw [hfun]
    exact hint_vexp.sub (hint_exp.const_mul (9 / 10))
  have hsplit : ∫ v, f v ∂sphereMeasure3 =
      (∫ v in A, f v ∂sphereMeasure3) + (∫ v in Aᶜ, f v ∂sphereMeasure3) :=
    (integral_add_compl hA_meas hf_int).symm
  have hA_ge : (1 / 20 : ℝ) * Real.exp (c * (39 / 40)) * δ ≤ ∫ v in A, f v ∂sphereMeasure3 := by
    have hAB : ∫ v in B, f v ∂sphereMeasure3 ≤ ∫ v in A, f v ∂sphereMeasure3 := by
      refine setIntegral_mono_set hf_int.integrableOn ?_ (Eventually.of_forall hBA)
      filter_upwards [ae_restrict_mem hA_meas] with v hv
      have hv' : (19 / 20 : ℝ) ≤ v.1 0 := hv
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hB_lb : (1 / 20 : ℝ) * Real.exp (c * (39 / 40)) * δ ≤ ∫ v in B, f v ∂sphereMeasure3 := by
      have hconst : ∫ _v in B, ((1 / 20 : ℝ) * Real.exp (c * (39 / 40))) ∂sphereMeasure3 =
          (1 / 20 : ℝ) * Real.exp (c * (39 / 40)) * δ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      refine setIntegral_mono_on (integrable_const _).integrableOn hf_int.integrableOn hB_meas
        fun v hv ↦ ?_
      have hv' : (39 / 40 : ℝ) ≤ v.1 0 := hv
      exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith))
        (Real.exp_pos _).le (by linarith)
    exact hB_lb.trans hAB
  have hAc_ge : -2 * Real.exp (c * (19 / 20)) * sphereMeasure3.real Set.univ ≤
      ∫ v in Aᶜ, f v ∂sphereMeasure3 := by
    have hlb : ∫ _v in Aᶜ, (-2 * Real.exp (c * (19 / 20))) ∂sphereMeasure3 ≤
        ∫ v in Aᶜ, f v ∂sphereMeasure3 := by
      refine setIntegral_mono_on (integrable_const _).integrableOn hf_int.integrableOn
        hA_meas.compl fun v hv ↦ ?_
      have hv_lt : v.1 0 < 19 / 20 := not_le.mp hv
      have hv_ge : -1 ≤ v.1 0 := (abs_le.mp (abs_unitSphere3_coord_le_one v 0)).1
      have hexp_le : Real.exp (c * v.1 0) ≤ Real.exp (c * (19 / 20)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hcoef : -2 ≤ v.1 0 - 9 / 10 := by linarith
      have h1 : -2 * Real.exp (c * (19 / 20)) ≤ -2 * Real.exp (c * v.1 0) := by nlinarith
      have h2 : -2 * Real.exp (c * v.1 0) ≤ (v.1 0 - 9 / 10) * Real.exp (c * v.1 0) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
      exact h1.trans h2
    have hconst : ∫ _v in Aᶜ, (-2 * Real.exp (c * (19 / 20))) ∂sphereMeasure3 =
        -2 * Real.exp (c * (19 / 20)) * sphereMeasure3.real Aᶜ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hmeas_le : sphereMeasure3.real Aᶜ ≤ sphereMeasure3.real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    rw [hconst] at hlb
    have hneg_le : -2 * Real.exp (c * (19 / 20)) * sphereMeasure3.real Set.univ ≤
        -2 * Real.exp (c * (19 / 20)) * sphereMeasure3.real Aᶜ := by
      nlinarith [Real.exp_pos (c * (19 / 20))]
    exact hneg_le.trans hlb
  have hexp_split :
      Real.exp (c * (39 / 40)) = Real.exp (c * (19 / 20)) * Real.exp (c / 40) := by
    rw [← Real.exp_add]
    congr 1; ring
  have hexp_ge : 40 * sphereMeasure3.real Set.univ / δ ≤ Real.exp (c / 40) := by
    have hlin := Real.add_one_le_exp (c / 40)
    have hdiv : 40 * sphereMeasure3.real Set.univ / δ ≤ c / 40 := by
      have hmul : 40 * (40 * sphereMeasure3.real Set.univ / δ) ≤ c := by
        calc 40 * (40 * sphereMeasure3.real Set.univ / δ)
            = 1600 * sphereMeasure3.real Set.univ / δ := by ring
          _ ≤ c := hc
      linarith
    linarith
  have hmain : 0 ≤ (1 / 20 : ℝ) * Real.exp (c * (39 / 40)) * δ -
      2 * Real.exp (c * (19 / 20)) * sphereMeasure3.real Set.univ := by
    rw [hexp_split]
    have hinner : 2 * sphereMeasure3.real Set.univ ≤ (1 / 20 : ℝ) * Real.exp (c / 40) * δ := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ 1 / 20)) hδ.le
      have hsimp : (1 / 20 : ℝ) * (40 * sphereMeasure3.real Set.univ / δ) * δ =
          2 * sphereMeasure3.real Set.univ := by
        field_simp [hδ.ne']
        ring
      linarith
    nlinarith [Real.exp_pos (c * (19 / 20))]
  have hf_nn : 0 ≤ ∫ v, f v ∂sphereMeasure3 := by linarith
  have hf_eq : ∫ v, f v ∂sphereMeasure3 =
      (∫ v, v.1 0 * Real.exp (c * v.1 0) ∂sphereMeasure3) -
        (9 / 10 : ℝ) * ∫ v, Real.exp (c * v.1 0) ∂sphereMeasure3 := by
    have hfun : f = fun v ↦ v.1 0 * Real.exp (c * v.1 0) - (9 / 10) * Real.exp (c * v.1 0) := by
      ext v; ring
    rw [hfun, integral_sub hint_vexp (hint_exp.const_mul (9 / 10)), integral_const_mul]
  linarith

/-- Counterexample on `(unitSphere3, sphereMeasure3)` with the `L²(sphereMeasure3)`-orthonormal 2D
`M₁` spherical harmonic basis `m1Basis2D` (`n = 2`, `n + 1 = 3`, `m₀ = |𝕊²|⁻¹/²`,
`|m_i(v)| ≤ √(3 / |𝕊²|)`) refuting the printed outer moment error bound without the `1 / m₀`
factor. -/
theorem counterexample_thm4_outer_bound_2D_M1 :
    ∃ (γ M : ℝ) (u : EuclideanSpace ℝ (Fin 3)),
      0 < γ ∧ 0 < M ∧ 0 < u 0 ∧
      reducedDualMin sphereMeasure3 m1Basis2D m0Sphere γ (frunc (normalizeVec u)) ∈
        multiplierBall 2 M ∧
      (3 : ℝ) * Real.sqrt ((3 : ℝ) / sphereMeasure3.real Set.univ) <
        ‖primalReconstructedMoment sphereMeasure3 m1Basis2D γ u‖ / u 0 ∧
      u 0 * (γ * M + (3 : ℝ) * Real.sqrt ((3 : ℝ) / sphereMeasure3.real Set.univ) *
          (1 - Real.exp (-(γ / 2) * M ^ 2))) <
        ‖gradReconstructedMoment sphereMeasure3 m1Basis2D γ u - u‖ := by
  have : IsFiniteMeasure sphereMeasure3 := isFiniteMeasure_sphereMeasure3
  have : NeZero sphereMeasure3 := neZero_sphereMeasure3
  set A : ℝ := sphereMeasure3.real Set.univ
  have hA : 0 < A := sphereMeasure3_real_univ_pos
  set s : ℝ := Real.sqrt (3 / A)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set δ : ℝ := sphereMeasure3.real {v : unitSphere3 | (39 / 40 : ℝ) ≤ v.1 0}
  have hδ : 0 < δ := sphereMeasure3_cap_pos
  set b : ℝ := max (1600 * A / (δ * s)) (20000 / m0Sphere)
  have hb_pos : 0 < b := lt_of_lt_of_le (div_pos (by norm_num) m0Sphere_pos) (le_max_right _ _)
  set γ : ℝ := (100 * b)⁻¹
  set M : ℝ := 2 * b
  set β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![b, 0]
  set u : EuclideanSpace ℝ (Fin 3) := consVec 1 (psiMap sphereMeasure3 m1Basis2D m0Sphere γ β)
  have hγ : 0 < γ := by positivity
  have hM_pos : 0 < M := by positivity
  have hu0 : u 0 = 1 := rfl
  have hu_pos : 0 < u 0 := by rw [hu0]; exact zero_lt_one
  have hnorm_u : frunc (normalizeVec u) = psiMap sphereMeasure3 m1Basis2D m0Sphere γ β := by
    rw [frunc_normalizeVec, hu0, inv_one, one_smul, frunc_consVec]
  have hβ_min :
      reducedDualMin sphereMeasure3 m1Basis2D m0Sphere γ (frunc (normalizeVec u)) = β := by
    rw [hnorm_u]
    exact reducedDualMin_psiMap (μ := sphereMeasure3) measurable_m1Basis2D
      isBounded_range_m1Basis2D m0Sphere_pos m1Basis2D_zero hγ β
  have hβ_norm : ‖β‖ = b := by
    have hsq : ‖β‖ ^ 2 = b ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [β]
    nlinarith [norm_nonneg β]
  have hβ_ball :
      reducedDualMin sphereMeasure3 m1Basis2D m0Sphere γ (frunc (normalizeVec u)) ∈
        multiplierBall 2 M := by
    rw [hβ_min, mem_multiplierBall_iff, hβ_norm]
    linarith
  have h3s_lt : 3 * s < 3 / 2 := by
    have hA_gt : 12 < A := by
      change 12 < sphereMeasure3.real Set.univ
      rw [sphereMeasure3_real_univ]
      linarith [Real.pi_gt_three]
    have hdiv_lt : 3 / A < 1 / 4 := by
      rw [div_lt_div_iff₀ hA (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hs_lt : s < 1 / 2 := by
      have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hhalf]
      exact Real.sqrt_lt_sqrt (by positivity) hdiv_lt
    linarith
  set uTilde := primalReconstructedMoment sphereMeasure3 m1Basis2D γ u
  have huTilde_0 : uTilde 0 = 1 := by
    dsimp only [uTilde]
    rw [primalReconstructedMoment_eq_sub (μ := sphereMeasure3) measurable_m1Basis2D
      isBounded_range_m1Basis2D m0Sphere_pos m1Basis2D_zero hγ hu_pos]
    simp [u]
  set c : ℝ := b * s
  have hc_ge : 1600 * A / δ ≤ c := by
    have hb1 : 1600 * A / (δ * s) ≤ b := le_max_left _ _
    have hmul := mul_le_mul_of_nonneg_right hb1 hs_pos.le
    calc 1600 * A / δ = (1600 * A / (δ * s)) * s := by field_simp [hδ.ne', hs_pos.ne']
      _ ≤ b * s := hmul
  have hinner_eq : ∀ v : unitSphere3, ⟪β, frunc (m1Basis2D v)⟫ = c * v.1 0 := fun v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [β, frunc_apply, m1Basis2D, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, mul_zero,
      add_zero, c, s, A]
    ring
  have hdenom_pos : 0 < ∫ v : unitSphere3, Real.exp (c * v.1 0) ∂sphereMeasure3 := by
    have hpos := integral_exp_inner_frunc_pos (μ := sphereMeasure3) measurable_m1Basis2D
      isBounded_range_m1Basis2D β
    simpa [hinner_eq] using hpos
  have huTilde_1 : uTilde 1 = Real.sqrt 3 *
      ((∫ v : unitSphere3, v.1 0 * Real.exp (c * v.1 0) ∂sphereMeasure3) /
        (∫ v : unitSphere3, Real.exp (c * v.1 0) ∂sphereMeasure3)) := by
    have hsub := primalReconstructedMoment_eq_sub (μ := sphereMeasure3) measurable_m1Basis2D
      isBounded_range_m1Basis2D m0Sphere_pos m1Basis2D_zero hγ hu_pos
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x (Fin.succ 0)) hsub
    rw [hβ_min] at h1
    have hpsi := psiMap_eq_inv_smul_integral_add (μ := sphereMeasure3) measurable_m1Basis2D
      isBounded_range_m1Basis2D m0Sphere_pos m1Basis2D_zero γ β
    have hsub_psi : psiMap sphereMeasure3 m1Basis2D m0Sphere γ β - γ • β =
        (m0Sphere * ∫ v, Real.exp ⟪β, frunc (m1Basis2D v)⟫ ∂sphereMeasure3)⁻¹ •
          (∫ v, Real.exp ⟪β, frunc (m1Basis2D v)⟫ • frunc (m1Basis2D v) ∂sphereMeasure3) := by
      rw [hpsi, add_sub_cancel_right]
    have hu1_eq : uTilde 1 = (psiMap sphereMeasure3 m1Basis2D m0Sphere γ β - γ • β) 0 := by
      change uTilde (Fin.succ 0) = _
      dsimp only [uTilde]
      rw [h1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, hu0, one_mul]
      dsimp only [u]
      rw [consVec_succ, consVec_succ]
    rw [hu1_eq, hsub_psi, PiLp.smul_apply, smul_eq_mul]
    have hint_fr := integrable_exp_inner_frunc_smul (μ := sphereMeasure3) measurable_m1Basis2D
      isBounded_range_m1Basis2D β
    have hproj := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
      hint_fr
    change (m0Sphere * ∫ v, Real.exp ⟪β, frunc (m1Basis2D v)⟫ ∂sphereMeasure3)⁻¹ *
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
          (∫ v, Real.exp ⟪β, frunc (m1Basis2D v)⟫ • frunc (m1Basis2D v) ∂sphereMeasure3) = _
    rw [← hproj]
    have hnum_fun : (fun v : unitSphere3 ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
          (Real.exp ⟪β, frunc (m1Basis2D v)⟫ • frunc (m1Basis2D v))) =
        fun v : unitSphere3 ↦ s * (v.1 0 * Real.exp (c * v.1 0)) := by
      ext v
      have hm1 : (frunc (m1Basis2D v)) 0 = s * v.1 0 := rfl
      change Real.exp ⟪β, frunc (m1Basis2D v)⟫ * (frunc (m1Basis2D v)) 0 = _
      rw [hinner_eq v, hm1]
      ring
    rw [hnum_fun, integral_const_mul]
    simp_rw [hinner_eq]
    have hratio : s / m0Sphere = Real.sqrt 3 := by
      rw [show s = Real.sqrt (3 / A) from rfl, m0Sphere_eq_one_div_sqrt,
        Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
      have hsqA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      change Real.sqrt 3 / Real.sqrt A / (1 / Real.sqrt A) = Real.sqrt 3
      field_simp [hsqA]
    rw [← hratio]
    field_simp [m0Sphere_pos.ne', hdenom_pos.ne']
  have huTilde_1_ge : Real.sqrt 3 * (9 / 10 : ℝ) ≤ uTilde 1 := by
    rw [huTilde_1]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 3)
    rw [le_div_iff₀ hdenom_pos]
    linarith [sphere_exp_ratio_ge_nine_tenths hc_ge]
  have huTilde_norm_gt : (37 / 20 : ℝ) < ‖uTilde‖ := by
    have hsq : (37 / 20 : ℝ) ^ 2 < ‖uTilde‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, huTilde_0]
      have h1sq : 3 * (9 / 10 : ℝ) ^ 2 ≤ (uTilde 1) ^ 2 := by
        have h := sq_le_sq' (by nlinarith [Real.sqrt_nonneg 3]) huTilde_1_ge
        rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
      nlinarith [sq_nonneg (uTilde 2)]
    nlinarith [norm_nonneg uTilde]
  have hfirst : (3 : ℝ) * s < ‖uTilde‖ / u 0 := by
    rw [hu0, div_one]
    linarith
  have hsecond :
      u 0 * (γ * M + (3 : ℝ) * s * (1 - Real.exp (-(γ / 2) * M ^ 2))) <
        ‖gradReconstructedMoment sphereMeasure3 m1Basis2D γ u - u‖ := by
    have hγM : γ * M = 1 / 50 := by
      dsimp only [γ, M]
      field_simp [hb_pos.ne']
      ring
    have hlhs_lt : u 0 * (γ * M + (3 : ℝ) * s * (1 - Real.exp (-(γ / 2) * M ^ 2))) < 38 / 25 := by
      rw [hu0, one_mul, hγM]
      have hexp_pos : 0 < Real.exp (-(γ / 2) * M ^ 2) := Real.exp_pos _
      have h1e_lt : 1 - Real.exp (-(γ / 2) * M ^ 2) < 1 := by linarith
      have hprod : (3 : ℝ) * s * (1 - Real.exp (-(γ / 2) * M ^ 2)) < 3 / 2 := by
        calc (3 : ℝ) * s * (1 - Real.exp (-(γ / 2) * M ^ 2))
            ≤ (3 : ℝ) * s * 1 := mul_le_mul_of_nonneg_left h1e_lt.le (by positivity)
          _ = 3 * s := mul_one _
          _ < 3 / 2 := h3s_lt
      linarith
    set α : ℝ := Real.exp (-(γ / 2) * ‖β‖ ^ 2 * m0Sphere)
    have hα_lt : α < 1 / 100 := by
      have harg : -(γ / 2) * ‖β‖ ^ 2 * m0Sphere = -(b * m0Sphere / 200) := by
        rw [hβ_norm]
        dsimp only [γ]
        field_simp [hb_pos.ne']
        ring
      have hb2 : 20000 / m0Sphere ≤ b := le_max_right _ _
      have h100 : (100 : ℝ) ≤ b * m0Sphere / 200 := by
        have hmul := mul_le_mul_of_nonneg_right hb2 m0Sphere_pos.le
        have hsimp : (20000 / m0Sphere) * m0Sphere = 20000 :=
          div_mul_cancel₀ _ m0Sphere_pos.ne'
        linarith
      have hexp_ge : 101 ≤ Real.exp (b * m0Sphere / 200) := by
        linarith [Real.add_one_le_exp (b * m0Sphere / 200)]
      rw [show α = Real.exp (-(b * m0Sphere / 200)) by rw [← harg], Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hgrad_eq : gradReconstructedMoment sphereMeasure3 m1Basis2D γ u = α • uTilde := by
      simpa [α, hβ_min] using gradReconstructedMoment_eq_exp_smul (μ := sphereMeasure3)
        measurable_m1Basis2D isBounded_range_m1Basis2D m0Sphere_pos m1Basis2D_zero hγ hu_pos
    have hdiff_primal : ‖gradReconstructedMoment sphereMeasure3 m1Basis2D γ u - uTilde‖ =
        (1 - α) * ‖uTilde‖ := by
      rw [hgrad_eq]
      have hvec : α • uTilde - uTilde = -((1 - α) • uTilde) := by
        rw [sub_smul, one_smul, neg_sub]
      rw [hvec, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hreg_err : ‖uTilde - u‖ = 1 / 100 := by
      rw [norm_primalReconstructedMoment_sub_eq (μ := sphereMeasure3) measurable_m1Basis2D
        isBounded_range_m1Basis2D m0Sphere_pos m1Basis2D_zero hγ hu_pos, hu0, one_mul, hβ_min,
        hβ_norm]
      dsimp only [γ]
      field_simp [hb_pos.ne']
    have htri : ‖gradReconstructedMoment sphereMeasure3 m1Basis2D γ u - uTilde‖ ≤
        ‖gradReconstructedMoment sphereMeasure3 m1Basis2D γ u - u‖ + ‖uTilde - u‖ := by
      calc ‖gradReconstructedMoment sphereMeasure3 m1Basis2D γ u - uTilde‖
          ≤ ‖gradReconstructedMoment sphereMeasure3 m1Basis2D γ u - u‖ + ‖u - uTilde‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖gradReconstructedMoment sphereMeasure3 m1Basis2D γ u - u‖ + ‖uTilde - u‖ := by
            rw [norm_sub_rev u uTilde]
    nlinarith
  exact ⟨γ, M, u, hγ, hM_pos, hu_pos, hβ_ball, hfirst, hsecond⟩

end Counterexample1

/-! ### Part 2B: Counterexample 2 (Missing `m₀` Inside `exp` for Constant `m₀ = 4`) -/

section Counterexample2

/-- Concrete smooth bounded linearly independent moment basis `m(v) = [4, v₀]ᵀ` on `𝕊²` with
constant zeroth component `m₀ = 4 > 1`. -/
noncomputable def mScaled (v : unitSphere3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4, v.1 0]

theorem mScaled_zero : ∀ v : unitSphere3, mScaled v 0 = 4 :=
  fun _ ↦ rfl

theorem continuous_mScaled : Continuous mScaled := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_const
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val

theorem measurable_mScaled : Measurable mScaled :=
  continuous_mScaled.measurable

theorem mScaled_norm_le : ∀ v : unitSphere3, ‖mScaled v‖ ≤ Real.sqrt 17 := by
  intro v
  have hsq : ‖mScaled v‖ ^ 2 ≤ (Real.sqrt 17) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    simp only [mScaled, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hv : (v.1 0) ^ 2 ≤ 1 := by
      have h := abs_unitSphere3_coord_le_one v 0
      rw [← sq_abs]
      nlinarith [abs_nonneg (v.1 0)]
    linarith
  nlinarith [norm_nonneg (mScaled v), Real.sqrt_nonneg 17]

theorem isBounded_range_mScaled : Bornology.IsBounded (Set.range mScaled) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨Real.sqrt 17, ?_⟩
  rintro _ ⟨v, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using mScaled_norm_le v

/-- Linear independence of the coordinate functions of `mScaled` on `𝕊²`. -/
theorem mScaled_linearIndependent (c : EuclideanSpace ℝ (Fin 2))
    (hc : ∀ v : unitSphere3, ⟪c, mScaled v⟫ = 0) : c = 0 := by
  have hn := hc northPole3
  have hs := hc southPole3
  rw [PiLp.inner_apply, Fin.sum_univ_two] at hn hs
  simp only [mScaled, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    northPole3_coord_zero, southPole3_coord_zero, RCLike.inner_apply, conj_trivial] at hn hs
  ext i
  fin_cases i
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith

/-- Counterexample on `(unitSphere3, sphereMeasure3)` with `mScaled` (`m₀ = 4`) refuting the
printed ansatz relation `f_u^γ = exp(-(γ / 2) ‖(α_u^γ)_#‖²) f̃_u^γ` at every `v ∈ 𝕊²`. -/
theorem counterexample_eq_rel_f_f_tilde :
    ∃ (γ : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      0 < γ ∧ 0 < u 0 ∧
      ∀ v : unitSphere3,
        gradAnsatz sphereMeasure3 mScaled γ u v ≠
          Real.exp (-(γ / 2) * ‖frunc (dualMin sphereMeasure3 mScaled γ u)‖ ^ 2) *
            primalAnsatz sphereMeasure3 mScaled γ u v := by
  have : IsFiniteMeasure sphereMeasure3 := isFiniteMeasure_sphereMeasure3
  have : NeZero sphereMeasure3 := neZero_sphereMeasure3
  set β : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set u : EuclideanSpace ℝ (Fin 2) := consVec 1 (psiMap sphereMeasure3 mScaled 4 1 β)
  have hu0 : u 0 = 1 := rfl
  have hu_pos : 0 < u 0 := by rw [hu0]; exact zero_lt_one
  have hnorm_u : frunc (normalizeVec u) = psiMap sphereMeasure3 mScaled 4 1 β := by
    rw [frunc_normalizeVec, hu0, inv_one, one_smul, frunc_consVec]
  have hfr_min : frunc (dualMin sphereMeasure3 mScaled 1 u) = β := by
    rw [frunc_dualMin_eq_reducedDualMin (μ := sphereMeasure3) measurable_mScaled
      isBounded_range_mScaled (by norm_num : (0 : ℝ) < 4) mScaled_zero zero_lt_one hu_pos,
      hnorm_u]
    exact reducedDualMin_psiMap (μ := sphereMeasure3) measurable_mScaled isBounded_range_mScaled
      (by norm_num : (0 : ℝ) < 4) mScaled_zero zero_lt_one β
  have hβ_sq : ‖β‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    simp [β]
  refine ⟨1, u, zero_lt_one, hu_pos, fun v heq ↦ ?_⟩
  rw [gradAnsatz_eq_exp_mul_primalAnsatz sphereMeasure3 mScaled mScaled_zero 1 u v,
    hfr_min, hβ_sq] at heq
  have hpos : 0 < primalAnsatz sphereMeasure3 mScaled 1 u v := Real.exp_pos _
  have hexp := mul_right_cancel₀ hpos.ne' heq
  have harg := Real.exp_injective hexp
  norm_num at harg

/-- Counterexample on `(unitSphere3, sphereMeasure3)` with `mScaled` (`m₀ = 4`) refuting the
printed middle moment error bound without the `m₀` factor inside the exponential. -/
theorem counterexample_thm4_middle_bound_missing_m0 :
    ∃ (γ M : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      0 < γ ∧ 0 < M ∧ 0 < u 0 ∧
      reducedDualMin sphereMeasure3 mScaled 4 γ (frunc (normalizeVec u)) ∈
        multiplierBall 1 M ∧
      u 0 * γ * M + (1 - Real.exp (-(γ / 2) * M ^ 2)) *
          ‖primalReconstructedMoment sphereMeasure3 mScaled γ u‖ <
        ‖gradReconstructedMoment sphereMeasure3 mScaled γ u - u‖ := by
  have : IsFiniteMeasure sphereMeasure3 := isFiniteMeasure_sphereMeasure3
  have : NeZero sphereMeasure3 := neZero_sphereMeasure3
  set β : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![100]
  set M : ℝ := 101
  set γ : ℝ := (10000 : ℝ)⁻¹
  set u : EuclideanSpace ℝ (Fin 2) := consVec 1 (psiMap sphereMeasure3 mScaled 4 γ β)
  have hγ : 0 < γ := by positivity
  have hM_pos : 0 < M := by norm_num
  have hu0 : u 0 = 1 := rfl
  have hu_pos : 0 < u 0 := by rw [hu0]; exact zero_lt_one
  have hnorm_u : frunc (normalizeVec u) = psiMap sphereMeasure3 mScaled 4 γ β := by
    rw [frunc_normalizeVec, hu0, inv_one, one_smul, frunc_consVec]
  have hβ_min :
      reducedDualMin sphereMeasure3 mScaled 4 γ (frunc (normalizeVec u)) = β := by
    rw [hnorm_u]
    exact reducedDualMin_psiMap (μ := sphereMeasure3) measurable_mScaled isBounded_range_mScaled
      (by norm_num : (0 : ℝ) < 4) mScaled_zero hγ β
  have hβ_norm : ‖β‖ = 100 := by
    have hsq : ‖β‖ ^ 2 = (100 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
      simp [β]
    nlinarith [norm_nonneg β]
  have hβ_ball :
      reducedDualMin sphereMeasure3 mScaled 4 γ (frunc (normalizeVec u)) ∈
        multiplierBall 1 M := by
    rw [hβ_min, mem_multiplierBall_iff, hβ_norm]
    norm_num [M]
  set uTilde := primalReconstructedMoment sphereMeasure3 mScaled γ u
  have huTilde_le : ‖uTilde‖ ≤ 21 / 20 := by
    have h1 : ‖uTilde‖ ≤ (u 0 / 4) * Real.sqrt 17 :=
      norm_primalReconstructedMoment_le_of_norm_bound (μ := sphereMeasure3)
        measurable_mScaled (by norm_num : (0 : ℝ) < 4) mScaled_zero mScaled_norm_le hγ hu_pos
    rw [hu0] at h1
    have hsq17 : Real.sqrt 17 ≤ 21 / 5 := by
      have hsq : (Real.sqrt 17) ^ 2 ≤ (21 / 5 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 17]
    linarith
  have h1e_le : 1 - Real.exp (-(γ / 2) * M ^ 2) ≤ 10201 / 20000 := by
    have harg : -(γ / 2) * M ^ 2 = -(10201 / 20000 : ℝ) := by norm_num [γ, M]
    rw [harg]
    linarith [Real.add_one_le_exp (-(10201 / 20000 : ℝ))]
  have hlhs_le : u 0 * γ * M + (1 - Real.exp (-(γ / 2) * M ^ 2)) * ‖uTilde‖ ≤
      218261 / 400000 := by
    have h1e_nn : 0 ≤ 1 - Real.exp (-(γ / 2) * M ^ 2) := by
      have harg_np : -(γ / 2) * M ^ 2 ≤ 0 := by norm_num [γ, M]
      linarith [Real.exp_le_one_iff.mpr harg_np]
    have hprod : (1 - Real.exp (-(γ / 2) * M ^ 2)) * ‖uTilde‖ ≤ (10201 / 20000) * (21 / 20) :=
      mul_le_mul h1e_le huTilde_le (norm_nonneg _) (by norm_num)
    rw [hu0]
    norm_num [γ, M] at hprod ⊢
    linarith
  have huTilde_0 : uTilde 0 = 1 := by
    dsimp only [uTilde]
    rw [primalReconstructedMoment_eq_sub (μ := sphereMeasure3) measurable_mScaled
      isBounded_range_mScaled (by norm_num : (0 : ℝ) < 4) mScaled_zero hγ hu_pos]
    simp [u]
  have hgrad_0 : (gradReconstructedMoment sphereMeasure3 mScaled γ u - u) 0 =
      Real.exp (-2) - 1 := by
    rw [PiLp.sub_apply, gradReconstructedMoment_eq_exp_smul (μ := sphereMeasure3)
      measurable_mScaled isBounded_range_mScaled (by norm_num : (0 : ℝ) < 4) mScaled_zero hγ
      hu_pos, hβ_min, hβ_norm, PiLp.smul_apply, smul_eq_mul, huTilde_0, hu0, mul_one]
    have harg : -(γ / 2) * (100 : ℝ) ^ 2 * 4 = -2 := by norm_num [γ]
    rw [harg]
  have hexp_neg_two_le : Real.exp (-2) ≤ 1 / 4 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  have hrhs_ge : (3 / 4 : ℝ) ≤ ‖gradReconstructedMoment sphereMeasure3 mScaled γ u - u‖ := by
    have hcoord := PiLp.norm_apply_le (gradReconstructedMoment sphereMeasure3 mScaled γ u - u) 0
    rw [hgrad_0, Real.norm_eq_abs] at hcoord
    have habs : 1 - Real.exp (-2) ≤ |Real.exp (-2) - 1| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    calc (3 / 4 : ℝ) ≤ 1 - Real.exp (-2) := by linarith
      _ ≤ |Real.exp (-2) - 1| := habs
      _ ≤ ‖gradReconstructedMoment sphereMeasure3 mScaled γ u - u‖ := hcoord
  have hineq : u 0 * γ * M + (1 - Real.exp (-(γ / 2) * M ^ 2)) * ‖uTilde‖ <
      ‖gradReconstructedMoment sphereMeasure3 mScaled γ u - u‖ :=
    lt_of_le_of_lt hlhs_le (lt_of_lt_of_le (by norm_num) hrhs_ge)
  exact ⟨γ, M, u, hγ, hM_pos, hu_pos, hβ_ball, hineq⟩

end Counterexample2

/-! ### Part 2C: Counterexample 3 (Extraneous `u₀` Factor in Perspective Extension Gradient) -/

section Counterexample3

/-- Counterexample refuting the extraneous `u₀` factor in the printed fruncated gradient formula
`∇_{u_#} h^p(u) = u₀ ∇_w ĥ^p(ū_#)` on the smooth strictly convex quadratic `ĥ(w) = (1 / 2) ‖w‖²`
with `m₀ = 1` and `u = [2, 2]ᵀ`. -/
theorem counterexample_eq_alpha_0_approx_extra_u0 :
    let hHat : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2) * ‖w‖ ^ 2
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
    StrictConvexOn ℝ Set.univ hHat ∧
    0 < u 0 ∧
    frunc (gradient (perspectiveEntropy 1 hHat) u) = gradient hHat (frunc (normalizeVec u)) ∧
    frunc (gradient (perspectiveEntropy 1 hHat) u) ≠
      u 0 • gradient hHat (frunc (normalizeVec u)) := by
  set hHat : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2) * ‖w‖ ^ 2
  set u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 2]
  have hu0 : u 0 = 2 := rfl
  have hu_pos : 0 < u 0 := by rw [hu0]; norm_num
  have hsc : StrictConvexOn ℝ Set.univ hHat := by
    refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
    simp only [hHat, smul_eq_mul]
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
        inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      have hb1 : b = 1 - a := by linarith
      rw [hb1]
      ring
    have hxy : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hpos : 0 < a * b * ‖x - y‖ ^ 2 := mul_pos (mul_pos ha hb) hxy
    linarith
  have hhHat : ∀ w : EuclideanSpace ℝ (Fin 1), HasGradientAt hHat w w := fun w ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : hHat = fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ⟪x, x⟫ := by
      ext x
      rw [real_inner_self_eq_norm_sq]
    rw [hfun]
    have hfd := ((hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)).const_mul (1 / 2 : ℝ)
    refine hfd.congr_fderiv ?_
    ext d
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      InnerProductSpace.toDual_apply_apply, id_eq, smul_eq_mul]
    rw [real_inner_comm d w]
    ring
  set w₀ : EuclideanSpace ℝ (Fin 1) := frunc (normalizeVec u)
  have hgrad_w₀ : gradient hHat w₀ = w₀ := (hhHat w₀).gradient
  have hfr_eq : frunc (gradient (perspectiveEntropy 1 hHat) u) = gradient hHat w₀ := by
    rw [frunc_gradient_perspectiveEntropy 1 hu_pos (hhHat w₀), hgrad_w₀]
  have hfr_ne : frunc (gradient (perspectiveEntropy 1 hHat) u) ≠ u 0 • gradient hHat w₀ := by
    rw [hfr_eq, hgrad_w₀]
    intro heq
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) heq
    have hw₀_0 : w₀ 0 = 1 := by
      change (u 0)⁻¹ * u 1 = 1
      change ((2 : ℝ))⁻¹ * (2 : ℝ) = 1
      norm_num
    rw [PiLp.smul_apply, smul_eq_mul, hu0, hw₀_0] at hcoord
    norm_num at hcoord
  exact ⟨hsc, hu_pos, hfr_eq, hfr_ne⟩

end Counterexample3

end Papers.arxiv_2404_14312
