/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Bonavia, S. Chockalingam, T. Cohen,
   "On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit",
   arXiv:2411.04948 (v1), https://arxiv.org/abs/2411.04948. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04948.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kinematics of the Nonlinear Ellipsoidal Inclusion Problem

Formalizes Sections 2 and 3.1–3.5 of `arXiv:2411.04948v1`:
* Reference inclusion volume `V⁰ = (4π / 3) A₁³ Φ₀₂ Φ₀₃` (Eq. (7)), grown volume `V*` (Eq. (14)),
  normalized change `Δ` (Eq. (21); `ellipsoid_volume_conservation_eq`), and region membership
  (Eq. (6)).
* Multiplicative decomposition `F = F^e F^*` (Eq. (2); `deformationMatrix_decomp`,
  `det_deform_decomp`), local-to-pointwise incompressibility (Eqs. (3)–(4);
  `det_F_eq_det_Fstar_of_incompressible`, `det_F_eq_det_Fstar_of_isVolumePreserving`,
  `isVolumePreserving_F_of_matrix`), and isotropic transformation strain (Eqs. (8)–(9), (12);
  `infinitesimalStrain_isotropic`).
* Implicit ellipsoidal foliation gradient `∂Λ / ∂X_k` (Eq. (5)), ellipsoids-to-ellipsoids mapping
  (Eqs. (13), (15); `ellipsoidalDeform_maps_ellipsoid`), `Matrix.deformationMatrix` of
  `ellipsoidalDeform` (Eq. (16)), repaired Jacobian determinant `J` (Eq. (18)), and Erratum 1
  counterexample.
* Incompressibility constraints (Eqs. (19a)–(19c)), uniform inclusion theorem (Eqs. (22)–(24)),
  uniform Cauchy stress (Section 3.5; `uniform_cauchyStress_inclusion`), and matrix ODE
  (Eqs. (25)–(26)).
* Confocal and generalized ellipsoidal aspect ratios (Eqs. (10), (27)–(28)).
-/

public section

namespace Papers.arxiv_2411_04948

noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology

/-! ### 1. Reference Inclusion Volume (Eq. (7)) -/

private def diagLinearMap (d : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun X := WithLp.toLp 2 fun i ↦ d i * X i
  map_add' _ _ := by ext i; simp [mul_add]
  map_smul' _ _ := by ext i; simp [mul_left_comm]

private theorem det_diagLinearMap (d : Fin 3 → ℝ) :
    LinearMap.det (diagLinearMap d) = ∏ i : Fin 3, d i := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, ← Matrix.det_diagonal]
  congr 1; ext i j; rw [LinearMap.toMatrix_apply]
  change (diagLinearMap d (EuclideanSpace.basisFun (Fin 3) ℝ j)) i = Matrix.diagonal d i j
  simp only [diagLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]
  by_cases hij : i = j <;> simp [hij]

private theorem inclusionRegion_eq_image_closedBall {A₁ Φ₀₂ Φ₀₃ : ℝ} (hA₁ : 0 < A₁)
    (hΦ₂ : 0 < Φ₀₂) (hΦ₃ : 0 < Φ₀₃) : inclusionRegion A₁ Φ₀₂ Φ₀₃ =
      diagLinearMap ![A₁, A₁ * Φ₀₂, A₁ * Φ₀₃] '' Metric.closedBall 0 1 := by
  ext X; simp only [mem_inclusionRegion_iff, ellipsoidQuad_def, Set.mem_image,
    Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun hX ↦ ⟨WithLp.toLp 2 ![X 0 / A₁, X 1 / (A₁ * Φ₀₂), X 2 / (A₁ * Φ₀₃)], ?_, ?_⟩, ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simpa [Fin.sum_univ_three] using hX
  · ext i; fin_cases i <;> simp [diagLinearMap, mul_div_cancel₀ _ hA₁.ne',
      mul_div_cancel₀ _ (mul_pos hA₁ hΦ₂).ne', mul_div_cancel₀ _ (mul_pos hA₁ hΦ₃).ne']
  · rintro ⟨Y, hY, rfl⟩
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three] at hY
    simpa [diagLinearMap, mul_div_cancel_left₀ _ hA₁.ne', mul_div_cancel_left₀ _
      (mul_pos hA₁ hΦ₂).ne', mul_div_cancel_left₀ _ (mul_pos hA₁ hΦ₃).ne'] using hY

/-- Reference volume `V⁰ = (4π / 3) A₁³ Φ₀₂ Φ₀₃` (Eq. (7)). -/
theorem volume_inclusionRegion {A₁ Φ₀₂ Φ₀₃ : ℝ} (hA₁ : 0 < A₁) (hΦ₂ : 0 < Φ₀₂) (hΦ₃ : 0 < Φ₀₃) :
    volume.real (inclusionRegion A₁ Φ₀₂ Φ₀₃) = inclusionVolume A₁ Φ₀₂ Φ₀₃ := by
  have hprod : (∏ i : Fin 3, ![A₁, A₁ * Φ₀₂, A₁ * Φ₀₃] i) = A₁ ^ 3 * Φ₀₂ * Φ₀₃ := by
    rw [Fin.prod_univ_three]; change A₁ * (A₁ * Φ₀₂) * (A₁ * Φ₀₃) = _; ring
  rw [inclusionRegion_eq_image_closedBall hA₁ hΦ₂ hΦ₃, measureReal_def,
    Measure.addHaar_image_linearMap, det_diagLinearMap, hprod,
    EuclideanSpace.volume_closedBall_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.toReal_ofReal (by positivity),
    abs_of_pos (by positivity), inclusionVolume_def]; ring

/-- Volume conservation in the inclusion (Eqs. (14) and (20)) and the
normalized volume change `Δ = (3 / (4π A₁³)) (V* - V⁰) = Φ₀₂ Φ₀₃ (J*_I - 1)`
(Section 3.2, Eqs. (14) and (21)). -/
theorem ellipsoid_volume_conservation_eq {A₁ Φ₀₂ Φ₀₃ φ₀₂ φ₀₃ α₀ JStarI : ℝ}
    (hA₁ : 0 < A₁) (hΦ₂ : 0 < Φ₀₂) (hΦ₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₀₂) (hφ₃ : 0 < φ₀₃)
    (hα₀ : 0 < α₀) (hTot : φ₀₂ * φ₀₃ * α₀ ^ 3 = JStarI * Φ₀₂ * Φ₀₃) :
    volume.real (inclusionRegion (α₀ * A₁) φ₀₂ φ₀₃) = grownVolume A₁ Φ₀₂ Φ₀₃ JStarI ∧
      (3 / (4 * Real.pi * A₁ ^ 3)) *
        (volume.real (inclusionRegion (α₀ * A₁) φ₀₂ φ₀₃) -
          volume.real (inclusionRegion A₁ Φ₀₂ Φ₀₃)) =
        growthDelta Φ₀₂ Φ₀₃ JStarI := by
  have hVdef : volume.real (inclusionRegion (α₀ * A₁) φ₀₂ φ₀₃) =
      grownVolume A₁ Φ₀₂ Φ₀₃ JStarI := by
    rw [volume_inclusionRegion (mul_pos hα₀ hA₁) hφ₂ hφ₃, inclusionVolume_def,
      grownVolume_def, inclusionVolume_def]
    linear_combination (4 * Real.pi / 3) * A₁ ^ 3 * hTot
  have hV0 : volume.real (inclusionRegion A₁ Φ₀₂ Φ₀₃) = inclusionVolume A₁ Φ₀₂ Φ₀₃ :=
    volume_inclusionRegion hA₁ hΦ₂ hΦ₃
  refine ⟨hVdef, ?_⟩
  rw [hVdef, hV0, grownVolume_def, inclusionVolume_def, growthDelta_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hA₁.ne']

/-- Region classification (Eq. (6)) for constant aspect ratios `Φ_J(Λ) = Φ₀J`:
`0 ≤ Λ ≤ 1` lies in `inclusionRegion`, `Λ = 1` on `interfaceSurface`, and `1 ≤ Λ` in
`matrixRegion`. -/
theorem mem_region_of_implicitEllipsoid_const {A₁ Φ₀₂ Φ₀₃ Λ : ℝ}
    {X : EuclideanSpace ℝ (Fin 3)} (hA₁ : 0 < A₁) (hΦ₂ : 0 < Φ₀₂) (hΦ₃ : 0 < Φ₀₃)
    (hΛ : 0 ≤ Λ)
    (himp : implicitEllipsoidLHS A₁ (fun _ ↦ Φ₀₂) (fun _ ↦ Φ₀₃) X Λ = 0) :
    (Λ ≤ 1 → X ∈ inclusionRegion A₁ Φ₀₂ Φ₀₃) ∧
      (Λ = 1 → X ∈ interfaceSurface A₁ Φ₀₂ Φ₀₃) ∧
      (1 ≤ Λ → X ∈ matrixRegion A₁ Φ₀₂ Φ₀₃) := by
  have hquad : ellipsoidQuad A₁ (A₁ * Φ₀₂) (A₁ * Φ₀₃) X = Λ ^ 2 := by
    rw [implicitEllipsoidLHS_def] at himp
    rw [ellipsoidQuad_def]
    have hsum : X 0 ^ 2 + (X 1 / Φ₀₂) ^ 2 + (X 2 / Φ₀₃) ^ 2 = A₁ ^ 2 * Λ ^ 2 :=
      sub_eq_zero.mp himp
    calc (X 0 / A₁) ^ 2 + (X 1 / (A₁ * Φ₀₂)) ^ 2 + (X 2 / (A₁ * Φ₀₃)) ^ 2
        = (X 0 ^ 2 + (X 1 / Φ₀₂) ^ 2 + (X 2 / Φ₀₃) ^ 2) / A₁ ^ 2 := by
            field_simp [hA₁.ne', hΦ₂.ne', hΦ₃.ne']
      _ = (A₁ ^ 2 * Λ ^ 2) / A₁ ^ 2 := by rw [hsum]
      _ = Λ ^ 2 := by field_simp [hA₁.ne']
  refine ⟨fun hle ↦ ?_, fun heq ↦ ?_, fun hge ↦ ?_⟩
  · rw [mem_inclusionRegion_iff, hquad]; nlinarith
  · rw [mem_interfaceSurface_iff, hquad, heq, one_pow]
  · rw [mem_matrixRegion_iff, hquad]; nlinarith

/-! ### 2. Multiplicative Decomposition, Strain & Incompressibility (Eqs. (2)–(4)) -/

/-- Multiplicative decomposition `F = F^e F^*` for `χ = χ^e ∘ χ^*` (Eq. (2)). -/
theorem deformationMatrix_decomp
    {χe χStar : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {X : EuclideanSpace ℝ (Fin 3)} (hχe : DifferentiableAt ℝ χe (χStar X))
    (hχStar : DifferentiableAt ℝ χStar X) :
    Matrix.deformationMatrix (χe ∘ χStar) X =
      Matrix.deformationMatrix χe (χStar X) * Matrix.deformationMatrix χStar X :=
  Matrix.deformationMatrix_comp hχe hχStar

/-- Multiplicative determinant law for `F = F^e F^*` (Eq. (2)). -/
theorem det_deform_decomp (Fe Fstar : Matrix (Fin 3) (Fin 3) ℝ) :
    (Fe * Fstar).det = Fe.det * Fstar.det := Matrix.det_mul Fe Fstar

private theorem integral_pos_of_pos_on_open {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hcont : ContinuousOn g U)
    (hint : ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.ball c r ⊆ U → ∫ x in Metric.ball c r, g x = 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) (hgx : 0 < g x) : False := by
  have hopen : IsOpen (U ∩ {y | 0 < g y}) := isOpen_iff_mem_nhds.mpr fun y hy ↦
    Filter.inter_mem (hU.mem_nhds hy.1)
      ((hcont.continuousAt (hU.mem_nhds hy.1)).preimage_mem_nhds (isOpen_Ioi.mem_nhds hy.2))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hx, hgx⟩
  have hsub : Metric.ball x (r / 2) ⊆ U ∩ {y | 0 < g y} :=
    fun _ hy ↦ hball (Metric.ball_subset_ball (half_le_self hr.le) hy)
  have hpos : 0 < ∫ y in Metric.ball x (r / 2), g y :=
    (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.mono (ae_restrict_mem
      Metric.isOpen_ball.measurableSet) fun y hy ↦ (hsub hy).2.le) (((hcont.mono fun y hy ↦
      (hball ((Metric.mem_closedBall.mp hy).trans_lt (half_lt_self hr))).1).integrableOn_compact
      (isCompact_closedBall x (r / 2))).mono_set Metric.ball_subset_closedBall)).mpr
      (by rw [Set.inter_eq_right.mpr fun y hy ↦ (hsub hy).2.ne']
          exact Metric.measure_ball_pos volume x (half_pos hr))
  linarith [hint x hx (r / 2) (half_pos hr) (fun _ hy ↦ (hsub hy).1)]

/-- If `Je` is continuous on an open region `U` and `∫_B (Je - 1) = 0` for every open ball
`B ⊆ U`, then `Je = 1` everywhere on `U` (Eq. (3)). -/
theorem eq_one_of_integral_sub_one_eq_zero_on {Je : EuclideanSpace ℝ (Fin 3) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hcont : ContinuousOn Je U)
    (hint : ∀ c ∈ U, ∀ r : ℝ, 0 < r → Metric.ball c r ⊆ U →
      ∫ x in Metric.ball c r, (Je x - 1) = 0) : ∀ x ∈ U, Je x = 1 := by
  intro x hx; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact integral_pos_of_pos_on_open hU (continuousOn_const.sub hcont) (fun c hc r hr hsub ↦ by
      rw [show ((fun _ ↦ (1 : ℝ)) - Je) = fun y ↦ -(Je y - 1) by ext y; dsimp; ring,
        integral_neg, hint c hc r hr hsub, neg_zero]) hx (sub_pos.mpr hlt)
  · exact integral_pos_of_pos_on_open hU (hcont.sub continuousOn_const) hint hx (sub_pos.mpr hgt)

/-- Global form of local-to-pointwise incompressibility (Eq. (3)). -/
theorem eq_one_of_integral_sub_one_eq_zero {Je : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcont : Continuous Je) (hint : ∀ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r →
      ∫ x in Metric.ball c r, (Je x - 1) = 0) : ∀ x, Je x = 1 := fun x ↦
  eq_one_of_integral_sub_one_eq_zero_on isOpen_univ hcont.continuousOn
    (fun c _ r hr _ ↦ hint c r hr) x (Set.mem_univ x)

/-- Incompressibility `det(F^e) = 1` implies `det(F) = det(F^*)` (Eq. (4)). -/
theorem det_F_eq_det_Fstar_of_incompressible {F Fe Fstar : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F = Fe * Fstar) (hJe : Fe.det = 1) : F.det = Fstar.det := by
  rw [hF, det_deform_decomp, hJe, one_mul]

/-- Elastic volume preservation `Elasticity.IsVolumePreserving F^e` implies `det(F) = det(F^*)`
(Eq. (4)). -/
theorem det_F_eq_det_Fstar_of_isVolumePreserving {F Fe Fstar : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F = Fe * Fstar) (hFe : Elasticity.IsVolumePreserving Fe) : F.det = Fstar.det :=
  det_F_eq_det_Fstar_of_incompressible hF (Elasticity.isVolumePreserving_iff.mp hFe)

/-- In the matrix (`F^* = 1`), elastic volume preservation `Elasticity.IsVolumePreserving F^e`
implies `Elasticity.IsVolumePreserving F` (Section 2.1). -/
theorem isVolumePreserving_F_of_matrix {F Fe Fstar : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : F = Fe * Fstar) (hFstar : Fstar = 1) (hFe : Elasticity.IsVolumePreserving Fe) :
    Elasticity.IsVolumePreserving F := by
  rw [hF, hFstar, mul_one]
  exact hFe

/-- Inside an isotropically transforming inclusion (`F^* = λ^* I`), `det(F^e) = 1` gives
`det(F) = (λ^*)^3` (Eqs. (4) and (12)). -/
theorem det_F_eq_cube_of_isotropic {F Fe : Matrix (Fin 3) (Fin 3) ℝ} {lamStar : ℝ}
    (hF : F = Fe * (lamStar • (1 : Matrix (Fin 3) (Fin 3) ℝ))) (hJe : Fe.det = 1) :
    F.det = lamStar ^ 3 := by
  rw [det_F_eq_det_Fstar_of_incompressible hF hJe, Matrix.det_smul, Matrix.det_one,
    Fintype.card_fin, mul_one]

/-- Linearized transformation strain `(1 / 2)(F^* + (F^*)^T) - I` (Eq. (8)) coincides
with `Matrix.infinitesimalStrain (F^* - 1)`. -/
theorem half_add_transpose_sub_one_eq_infinitesimalStrain (Fstar : Matrix (Fin 3) (Fin 3) ℝ) :
    (1 / 2 : ℝ) • (Fstar + Fstarᵀ) - 1 = Matrix.infinitesimalStrain (Fstar - 1) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.infinitesimalStrain_apply]
  by_cases hij : i = j <;> simp [hij, eq_comm]; ring

/-- For isotropic transformation gradient `F^* = λ^* I`, the infinitesimal transformation strain
is `ε^* = (λ^* - 1) I` (Eqs. (8), (9), and (12)). -/
theorem infinitesimalStrain_isotropic (lamStar : ℝ) :
    Matrix.infinitesimalStrain ((lamStar • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - 1) =
      (lamStar - 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hsymm : ((lamStar • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - 1).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  rw [Matrix.infinitesimalStrain_eq_self_of_isSymm hsymm, sub_smul, one_smul]

/-! ### 3. Rank-One Matrix Determinant Lemma -/

/-- Determinant of `c I + u ⊗ v` in `ℝ³` via `Matrix.charpoly_vecMulVec`. -/
theorem det_smul_one_add_vecMulVec (c : ℝ) (u v : Fin 3 → ℝ) :
    (c • (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.vecMulVec u v).det =
      c ^ 3 + c ^ 2 * (u ⬝ᵥ v) := by
  have hmat : c • (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.vecMulVec u v =
      Matrix.scalar (Fin 3) c - Matrix.vecMulVec (-u) v := by
    ext i j; by_cases hij : i = j <;>
      simp [hij, Matrix.scalar_apply, Matrix.vecMulVec_apply, sub_eq_add_neg]
  rw [hmat, ← Matrix.eval_charpoly (Matrix.vecMulVec (-u) v) c, Matrix.charpoly_vecMulVec]
  simp [Fintype.card_fin, Polynomial.smul_eq_C_mul]; ring

/-! ### 4. Implicit Ellipsoidal Foliation, Deformation Gradient & Erratum 1 -/

/-- Normalized coordinates `u_j = X_j / (A₁ Λ Φ_j)` on `implicitEllipsoidLHS = 0` lie on the
unit sphere `u₁² + u₂² + u₃² = 1`. -/
theorem normalizedCoord_sq_sum {A₁ Φ₂ Φ₃ Λ : ℝ} {X : EuclideanSpace ℝ (Fin 3)}
    (hA₁ : A₁ ≠ 0) (hΛ : Λ ≠ 0) (hΦ₂ : Φ₂ ≠ 0) (hΦ₃ : Φ₃ ≠ 0)
    (himp : X 0 ^ 2 + (X 1 / Φ₂) ^ 2 + (X 2 / Φ₃) ^ 2 - A₁ ^ 2 * Λ ^ 2 = 0) :
    (X 0 / (A₁ * Λ)) ^ 2 + (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + (X 2 / (A₁ * Λ * Φ₃)) ^ 2 = 1 := by
  rw [show (X 0 / (A₁ * Λ)) ^ 2 + (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + (X 2 / (A₁ * Λ * Φ₃)) ^ 2 =
      (X 0 ^ 2 + (X 1 / Φ₂) ^ 2 + (X 2 / Φ₃) ^ 2) / (A₁ ^ 2 * Λ ^ 2) by field_simp,
    sub_eq_zero.mp himp, div_self (mul_ne_zero (pow_ne_zero 2 hA₁) (pow_ne_zero 2 hΛ))]

/-- Under `ellipsoidalDeform`, points on the reference ellipsoid with semi-axes
`(A₁ Λ, A₁ Λ Φ₂(Λ), A₁ Λ Φ₃(Λ))` map to the deformed ellipsoid with semi-axes
`(A₁ α(Λ), A₁ α(Λ) φ₂(Λ), A₁ α(Λ) φ₃(Λ))` (Eqs. (13) and (15)). -/
theorem ellipsoidalDeform_maps_ellipsoid {A₁ : ℝ} {α φ₂ φ₃ Φ₂ Φ₃ : ℝ → ℝ}
    {Λ : EuclideanSpace ℝ (Fin 3) → ℝ} {X : EuclideanSpace ℝ (Fin 3)}
    (hA₁ : A₁ ≠ 0) (hΛ : Λ X ≠ 0) (hΦ₂ : Φ₂ (Λ X) ≠ 0) (hΦ₃ : Φ₃ (Λ X) ≠ 0)
    (hφ₂ : φ₂ (Λ X) ≠ 0) (hφ₃ : φ₃ (Λ X) ≠ 0)
    (himp : implicitEllipsoidLHS A₁ Φ₂ Φ₃ X (Λ X) = 0) :
    implicitEllipsoidLHS A₁ (fun _ ↦ φ₂ (Λ X)) (fun _ ↦ φ₃ (Λ X))
      (ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ X) (α (Λ X)) = 0 := by
  have hnorm := normalizedCoord_sq_sum hA₁ hΛ hΦ₂ hΦ₃
    (by simpa [implicitEllipsoidLHS_def] using himp)
  simp only [implicitEllipsoidLHS_def, ellipsoidalDeform_apply, aspectVec_zero,
    aspectVec_one, aspectVec_two]
  have hdiff : ((X 0 / (A₁ * Λ X)) ^ 2 + (X 1 / (A₁ * Λ X * Φ₂ (Λ X))) ^ 2 +
      (X 2 / (A₁ * Λ X * Φ₃ (Λ X))) ^ 2 - 1) = 0 := sub_eq_zero.mpr hnorm
  calc (1 / 1 * (α (Λ X) / Λ X) * X 0) ^ 2 +
        ((φ₂ (Λ X) / Φ₂ (Λ X) * (α (Λ X) / Λ X) * X 1) / φ₂ (Λ X)) ^ 2 +
        ((φ₃ (Λ X) / Φ₃ (Λ X) * (α (Λ X) / Λ X) * X 2) / φ₃ (Λ X)) ^ 2 -
        A₁ ^ 2 * α (Λ X) ^ 2
      = A₁ ^ 2 * α (Λ X) ^ 2 * ((X 0 / (A₁ * Λ X)) ^ 2 +
          (X 1 / (A₁ * Λ X * Φ₂ (Λ X))) ^ 2 + (X 2 / (A₁ * Λ X * Φ₃ (Λ X))) ^ 2 - 1) := by
          field_simp [hA₁, hΛ, hΦ₂, hΦ₃, hφ₂, hφ₃]
    _ = 0 := by rw [hdiff, mul_zero]

section Foliation

variable {A₁ : ℝ} {α φ₂ φ₃ Φ₂ Φ₃ : ℝ → ℝ}
  {Λ : EuclideanSpace ℝ (Fin 3) → ℝ} {X : EuclideanSpace ℝ (Fin 3)}

private theorem hasFDerivAt_div_sq {Φ : ℝ → ℝ} {i : Fin 3} (hΛ_diff : DifferentiableAt ℝ Λ X)
    (hΦ_diff : DifferentiableAt ℝ Φ (Λ X)) (hΦ : Φ (Λ X) ≠ 0) :
    HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin 3) ↦ (Y i / Φ (Λ Y)) ^ 2)
      ((2 * X i / Φ (Λ X) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) i -
        (2 * (X i ^ 2 * deriv Φ (Λ X) / Φ (Λ X) ^ 3)) • fderiv ℝ Λ X) X := by
  have hinv := (hΦ_diff.hasDerivAt.fun_inv hΦ).comp_hasFDerivAt X hΛ_diff.hasFDerivAt
  refine ((((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 X i).fun_mul hinv).pow 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Y ↦ by simp [div_eq_mul_inv])).congr_fderiv ?_
  ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  field_simp [hΦ]
  linear_combination (-(X i ^ 2 * deriv Φ (Λ X) * fderiv ℝ Λ X v * 2) +
    Φ (Λ X) * X i * EuclideanSpace.proj (𝕜 := ℝ) i v * 2) * mul_inv_cancel₀ hΦ

private theorem hasFDerivAt_ellipsoidLHS (hΛ_diff : DifferentiableAt ℝ Λ X)
    (hΦ₂_diff : DifferentiableAt ℝ Φ₂ (Λ X)) (hΦ₃_diff : DifferentiableAt ℝ Φ₃ (Λ X))
    (hΦ₂ : Φ₂ (Λ X) ≠ 0) (hΦ₃ : Φ₃ (Λ X) ≠ 0) :
    HasFDerivAt (fun Y ↦ implicitEllipsoidLHS A₁ Φ₂ Φ₃ Y (Λ Y))
      ((2 * X 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * X 1 / Φ₂ (Λ X) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (2 * X 2 / Φ₃ (Λ X) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 2 -
        (2 * (X 1 ^ 2 * deriv Φ₂ (Λ X) / Φ₂ (Λ X) ^ 3 +
          X 2 ^ 2 * deriv Φ₃ (Λ X) / Φ₃ (Λ X) ^ 3 + A₁ ^ 2 * Λ X)) • fderiv ℝ Λ X) X := by
  have h0 : HasFDerivAt (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 0 ^ 2)
      ((2 * X 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) X := by
    simpa [pow_one, mul_comm, smul_smul] using (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 X 0).pow 2
  have hA : HasFDerivAt (fun Y ↦ A₁ ^ 2 * Λ Y ^ 2) ((2 * (A₁ ^ 2 * Λ X)) • fderiv ℝ Λ X) X := by
    convert (hΛ_diff.hasFDerivAt.pow 2).const_mul (A₁ ^ 2) using 1; ext v; simp; ring
  rw [show (fun Y ↦ implicitEllipsoidLHS A₁ Φ₂ Φ₃ Y (Λ Y)) = fun Y ↦
    Y 0 ^ 2 + (Y 1 / Φ₂ (Λ Y)) ^ 2 + (Y 2 / Φ₃ (Λ Y)) ^ 2 - A₁ ^ 2 * Λ Y ^ 2 from
      funext fun Y ↦ implicitEllipsoidLHS_def A₁ Φ₂ Φ₃ Y (Λ Y)]
  convert ((h0.add (hasFDerivAt_div_sq (i := 1) hΛ_diff hΦ₂_diff hΦ₂)).add
    (hasFDerivAt_div_sq (i := 2) hΛ_diff hΦ₃_diff hΦ₃)).sub hA using 1; ext v; simp; ring

/-- Fréchet derivative evaluation for `Λ(X)` along `implicitEllipsoidLHS = 0`
(Eq. (5)). -/
theorem fderiv_ellipsoidParam_apply (hA₁ : A₁ ≠ 0)
    (hΛ_eq : ∀ᶠ Y in 𝓝 X, implicitEllipsoidLHS A₁ Φ₂ Φ₃ Y (Λ Y) = 0)
    (hΛ_diff : DifferentiableAt ℝ Λ X) (hΦ₂_diff : DifferentiableAt ℝ Φ₂ (Λ X))
    (hΦ₃_diff : DifferentiableAt ℝ Φ₃ (Λ X)) (hΛX : Λ X ≠ 0) (hΦ₂ : Φ₂ (Λ X) ≠ 0)
    (hΦ₃ : Φ₃ (Λ X) ≠ 0) (hΓ : gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
      (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X ≠ 0) (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ Λ X v = (∑ k : Fin 3, (X k / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) k ^ 2) * v k) /
      (A₁ ^ 2 * Λ X * gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
        (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X) := by
  have hv := DFunLike.congr_fun ((hasFDerivAt_ellipsoidLHS hΛ_diff hΦ₂_diff hΦ₃_diff hΦ₂ hΦ₃
    (A₁ := A₁)).unique ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) X).congr_of_eventuallyEq hΛ_eq)) v
  simp only [zero_apply, sub_apply, add_apply, smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul] at hv
  have hcoeff : X 1 ^ 2 * deriv Φ₂ (Λ X) / Φ₂ (Λ X) ^ 3 + X 2 ^ 2 * deriv Φ₃ (Λ X) /
      Φ₃ (Λ X) ^ 3 + A₁ ^ 2 * Λ X = A₁ ^ 2 * Λ X * gammaCapital (aspectLogDeriv Φ₂ (Λ X))
        (aspectLogDeriv Φ₃ (Λ X)) (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X := by
    rw [gammaCapital_def, aspectLogDeriv_def, aspectLogDeriv_def]; field_simp; ring
  rw [Fin.sum_univ_three, aspectVec_zero, aspectVec_one, aspectVec_two,
    eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hA₁) hΛX) hΓ)]
  simp only [one_pow, div_one]; rw [← hcoeff]
  have : 2 * (X 0 * v 0 + X 1 / Φ₂ (Λ X) ^ 2 * v 1 + X 2 / Φ₃ (Λ X) ^ 2 * v 2) =
      2 * X 0 * v 0 + 2 * X 1 / Φ₂ (Λ X) ^ 2 * v 1 + 2 * X 2 / Φ₃ (Λ X) ^ 2 * v 2 := by ring
  linarith

/-- Coordinate partial derivatives `∂Λ / ∂X_k = (X_k / Φ_k²) / (A₁² Λ Γ)`. -/
theorem fderiv_ellipsoidParam_basisFun (hA₁ : A₁ ≠ 0)
    (hΛ_eq : ∀ᶠ Y in 𝓝 X, implicitEllipsoidLHS A₁ Φ₂ Φ₃ Y (Λ Y) = 0)
    (hΛ_diff : DifferentiableAt ℝ Λ X) (hΦ₂_diff : DifferentiableAt ℝ Φ₂ (Λ X))
    (hΦ₃_diff : DifferentiableAt ℝ Φ₃ (Λ X)) (hΛX : Λ X ≠ 0) (hΦ₂ : Φ₂ (Λ X) ≠ 0)
    (hΦ₃ : Φ₃ (Λ X) ≠ 0) (hΓ : gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
      (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X ≠ 0) (k : Fin 3) :
    fderiv ℝ Λ X (EuclideanSpace.basisFun (Fin 3) ℝ k) =
      (X k / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) k ^ 2) /
        (A₁ ^ 2 * Λ X * gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
          (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X) := by
  rw [fderiv_ellipsoidParam_apply hA₁ hΛ_eq hΛ_diff hΦ₂_diff hΦ₃_diff hΛX hΦ₂ hΦ₃ hΓ]
  fin_cases k <;> simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Full `HasFDerivAt` gradient formula for `Λ(X)` along `implicitEllipsoidLHS = 0`. -/
theorem hasFDerivAt_ellipsoidParam (hA₁ : A₁ ≠ 0)
    (hΛ_eq : ∀ᶠ Y in 𝓝 X, implicitEllipsoidLHS A₁ Φ₂ Φ₃ Y (Λ Y) = 0)
    (hΛ_diff : DifferentiableAt ℝ Λ X) (hΦ₂_diff : DifferentiableAt ℝ Φ₂ (Λ X))
    (hΦ₃_diff : DifferentiableAt ℝ Φ₃ (Λ X)) (hΛX : Λ X ≠ 0) (hΦ₂ : Φ₂ (Λ X) ≠ 0)
    (hΦ₃ : Φ₃ (Λ X) ≠ 0) (hΓ : gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
      (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X ≠ 0) :
    HasFDerivAt Λ (∑ k : Fin 3, ((X k / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) k ^ 2) /
      (A₁ ^ 2 * Λ X * gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
        (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X)) • EuclideanSpace.proj (𝕜 := ℝ) k) X := by
  convert hΛ_diff.hasFDerivAt using 1; ext v
  rw [fderiv_ellipsoidParam_apply hA₁ hΛ_eq hΛ_diff hΦ₂_diff hΦ₃_diff hΛX hΦ₂ hΦ₃ hΓ]
  simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, div_mul_eq_mul_div,
    ← Finset.sum_div]

private theorem hasDerivAt_scaleFactor (j : Fin 3) {l : ℝ} (hα_diff : DifferentiableAt ℝ α l)
    (hφ₂_diff : DifferentiableAt ℝ φ₂ l) (hφ₃_diff : DifferentiableAt ℝ φ₃ l)
    (hΦ₂_diff : DifferentiableAt ℝ Φ₂ l) (hΦ₃_diff : DifferentiableAt ℝ Φ₃ l) (hl : l ≠ 0)
    (hΦ₂ : Φ₂ l ≠ 0) (hΦ₃ : Φ₃ l ≠ 0) (hφ₂ : φ₂ l ≠ 0) (hφ₃ : φ₃ l ≠ 0) :
    HasDerivAt (fun t ↦ (aspectVec (φ₂ t) (φ₃ t) j / aspectVec (Φ₂ t) (Φ₃ t) j) * (α t / t))
      ((aspectVec (φ₂ l) (φ₃ l) j / aspectVec (Φ₂ l) (Φ₃ l) j) * (1 / l) *
        ((deriv α l + ![0, deformedAspectLogDeriv φ₂ α l, deformedAspectLogDeriv φ₃ α l] j) -
          (α l / l) * (1 + ![0, aspectLogDeriv Φ₂ l, aspectLogDeriv Φ₃ l] j))) l := by
  have hαdiv := hα_diff.hasDerivAt.fun_div (hasDerivAt_id l) hl
  fin_cases j <;> dsimp
  · convert hαdiv using 1
    · ext t; simp [aspectVec_zero]
    · simp [aspectVec_zero, id_eq]; field_simp
  · convert (hφ₂_diff.hasDerivAt.fun_div hΦ₂_diff.hasDerivAt hΦ₂).mul hαdiv using 1
    · ext t; simp [aspectVec_one]
    · simp [aspectVec_one, deformedAspectLogDeriv_def, aspectLogDeriv_def, id_eq]; field_simp
      ring
  · convert (hφ₃_diff.hasDerivAt.fun_div hΦ₃_diff.hasDerivAt hΦ₃).mul hαdiv using 1
    · ext t; simp [aspectVec_two]
    · simp [aspectVec_two, deformedAspectLogDeriv_def, aspectLogDeriv_def, id_eq]; field_simp
      ring

/-- Exact deformation gradient matrix `F_{jk}` of `ellipsoidalDeform` (Eq. (16) with
`A₁²`). -/
theorem deformationMatrix_ellipsoidalDeform (hA₁ : A₁ ≠ 0)
    (hΛ_eq : ∀ᶠ Y in 𝓝 X, implicitEllipsoidLHS A₁ Φ₂ Φ₃ Y (Λ Y) = 0)
    (hΛ_diff : DifferentiableAt ℝ Λ X) (hα_diff : DifferentiableAt ℝ α (Λ X))
    (hφ₂_diff : DifferentiableAt ℝ φ₂ (Λ X)) (hφ₃_diff : DifferentiableAt ℝ φ₃ (Λ X))
    (hΦ₂_diff : DifferentiableAt ℝ Φ₂ (Λ X)) (hΦ₃_diff : DifferentiableAt ℝ Φ₃ (Λ X))
    (hΛX : Λ X ≠ 0) (hΦ₂ : Φ₂ (Λ X) ≠ 0) (hΦ₃ : Φ₃ (Λ X) ≠ 0) (hφ₂ : φ₂ (Λ X) ≠ 0)
    (hφ₃ : φ₃ (Λ X) ≠ 0) (hΓ : gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
      (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X ≠ 0) (j k : Fin 3) :
    Matrix.deformationMatrix (ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ) X j k =
      (aspectVec (φ₂ (Λ X)) (φ₃ (Λ X)) j / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) j) *
        ((α (Λ X) / Λ X) * (if j = k then 1 else 0) + ((deriv α (Λ X) +
          ![0, deformedAspectLogDeriv φ₂ α (Λ X), deformedAspectLogDeriv φ₃ α (Λ X)] j) -
          (α (Λ X) / Λ X) * (1 + ![0, aspectLogDeriv Φ₂ (Λ X), aspectLogDeriv Φ₃ (Λ X)] j)) /
          (A₁ ^ 2 * Λ X ^ 2 * gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
            (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X) *
          (X j * X k / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) k ^ 2)) := by
  have hcomp (i : Fin 3) := (((hasDerivAt_scaleFactor (α := α) (φ₂ := φ₂) (φ₃ := φ₃)
      (Φ₂ := Φ₂) (Φ₃ := Φ₃) i hα_diff hφ₂_diff hφ₃_diff hΦ₂_diff hΦ₃_diff hΛX hΦ₂ hΦ₃ hφ₂
      hφ₃).comp_hasFDerivAt X hΛ_diff.hasFDerivAt).fun_mul
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 X i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun Y ↦ ellipsoidalDeform_apply α φ₂ φ₃ Φ₂ Φ₃ Λ Y i)
  have hproj := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ X) j).comp
    X ((differentiableAt_piLp 2).mpr fun i ↦ (hcomp i).differentiableAt).hasFDerivAt
  rw [deformationMatrix_apply_eq]
  change (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) j ∘L
    fderiv ℝ (ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ) X) (EuclideanSpace.basisFun (Fin 3) ℝ k) = _
  rw [DFunLike.congr_fun (hproj.unique (hcomp j)) (EuclideanSpace.basisFun (Fin 3) ℝ k)]
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, Function.comp_apply, smul_eq_mul]
  rw [fderiv_ellipsoidParam_basisFun hA₁ hΛ_eq hΛ_diff hΦ₂_diff hΦ₃_diff hΛX hΦ₂ hΦ₃ hΓ k]
  simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have hΦj : aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) j ≠ 0 := by fin_cases j <;> simp [hΦ₂, hΦ₃]
  by_cases hjk : j = k
  · subst hjk; simp; field_simp [hΦj]
  · simp [hjk]; field_simp [hΦj]

/-- Repaired three-dimensional Jacobian determinant `det F` for `ellipsoidalDeform`
(Eq. (18)). -/
theorem det_deformationMatrix_ellipsoidalDeform (hA₁ : A₁ ≠ 0)
    (hΛ_eq : ∀ᶠ Y in 𝓝 X, implicitEllipsoidLHS A₁ Φ₂ Φ₃ Y (Λ Y) = 0)
    (hΛ_diff : DifferentiableAt ℝ Λ X) (hα_diff : DifferentiableAt ℝ α (Λ X))
    (hφ₂_diff : DifferentiableAt ℝ φ₂ (Λ X)) (hφ₃_diff : DifferentiableAt ℝ φ₃ (Λ X))
    (hΦ₂_diff : DifferentiableAt ℝ Φ₂ (Λ X)) (hΦ₃_diff : DifferentiableAt ℝ Φ₃ (Λ X))
    (hΛX : Λ X ≠ 0) (hΦ₂ : Φ₂ (Λ X) ≠ 0) (hΦ₃ : Φ₃ (Λ X) ≠ 0) (hφ₂ : φ₂ (Λ X) ≠ 0)
    (hφ₃ : φ₃ (Λ X) ≠ 0) (hΓ : gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
      (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X ≠ 0) :
    (Matrix.deformationMatrix (ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ) X).det =
      (φ₂ (Λ X) * φ₃ (Λ X) / (Φ₂ (Λ X) * Φ₃ (Λ X))) * (α (Λ X) / Λ X) ^ 2 *
        ((deriv α (Λ X) +
          deformedAspectLogDeriv φ₂ α (Λ X) * (X 1 / (A₁ * Λ X * Φ₂ (Λ X))) ^ 2 +
          deformedAspectLogDeriv φ₃ α (Λ X) * (X 2 / (A₁ * Λ X * Φ₃ (Λ X))) ^ 2) /
         (1 + aspectLogDeriv Φ₂ (Λ X) * (X 1 / (A₁ * Λ X * Φ₂ (Λ X))) ^ 2 +
           aspectLogDeriv Φ₃ (Λ X) * (X 2 / (A₁ * Λ X * Φ₃ (Λ X))) ^ 2)) := by
  let β₂ := deformedAspectLogDeriv φ₂ α (Λ X); let β₃ := deformedAspectLogDeriv φ₃ α (Λ X)
  let γ₂ := aspectLogDeriv Φ₂ (Λ X); let γ₃ := aspectLogDeriv Φ₃ (Λ X)
  let Γ := gammaCapital γ₂ γ₃ (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X
  let lbar := α (Λ X) / Λ X; let lam := deriv α (Λ X)
  let u₀ := X 0 / (A₁ * Λ X); let u₁ := X 1 / (A₁ * Λ X * Φ₂ (Λ X))
  let u₂ := X 2 / (A₁ * Λ X * Φ₃ (Λ X))
  let d : Fin 3 → ℝ := fun j ↦
    aspectVec (φ₂ (Λ X)) (φ₃ (Λ X)) j / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) j
  let u : Fin 3 → ℝ := fun j ↦ (lam + ![0, β₂, β₃] j - lbar * (1 + ![0, γ₂, γ₃] j)) * X j
  let v : Fin 3 → ℝ := fun k ↦
    (X k / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) k ^ 2) / (A₁ ^ 2 * Λ X ^ 2 * Γ)
  have hF : Matrix.deformationMatrix (ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ) X =
      Matrix.diagonal d * (lbar • (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.vecMulVec u v) := by
    ext j k
    rw [deformationMatrix_ellipsoidalDeform hA₁ hΛ_eq hΛ_diff hα_diff hφ₂_diff hφ₃_diff
      hΦ₂_diff hΦ₃_diff hΛX hΦ₂ hΦ₃ hφ₂ hφ₃ hΓ j k]
    simp only [Matrix.diagonal_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, d, u, v, lam, lbar, Γ, β₂, β₃, γ₂, γ₃]; ring
  rw [hF, Matrix.det_mul, Matrix.det_diagonal, det_smul_one_add_vecMulVec]
  have hu : u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 = 1 := normalizedCoord_sq_sum hA₁ hΛX hΦ₂ hΦ₃
    (by simpa [implicitEllipsoidLHS_def] using hΛ_eq.self_of_nhds)
  have hΓ_eq : 1 + γ₂ * u₁ ^ 2 + γ₃ * u₂ ^ 2 = Γ := by
    simp only [Γ, gammaCapital_def, u₁, u₂]; ring
  have hΓ' : Γ ≠ 0 := hΓ
  have hb2 : ![0, β₂, β₃] 2 = β₃ := rfl; have hg2 : ![0, γ₂, γ₃] 2 = γ₃ := rfl
  have hdot : u ⬝ᵥ v = (lam + β₂ * u₁ ^ 2 + β₃ * u₂ ^ 2) / Γ - lbar := by
    have hsum : u ⬝ᵥ v * Γ = (lam - lbar) * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) +
        (β₂ - lbar * γ₂) * u₁ ^ 2 + (β₃ - lbar * γ₃) * u₂ ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, u, v, u₀, u₁, u₂, aspectVec_zero, aspectVec_one,
        aspectVec_two, Matrix.cons_val_zero, Matrix.cons_val_one, hb2, hg2, one_pow, div_one]
      field_simp [hA₁, hΛX, hΦ₂, hΦ₃, hΓ']; ring
    rw [hu] at hsum; rw [eq_sub_iff_add_eq, eq_div_iff hΓ']
    linear_combination hsum - lbar * hΓ_eq
  rw [hΓ_eq, hdot, Fin.prod_univ_three]; dsimp only [d, lbar, lam, u₁, u₂, β₂, β₃, γ₂, γ₃]
  simp only [aspectVec_zero, aspectVec_one, aspectVec_two, div_one, one_mul]
  field_simp [hΓ']; ring

end Foliation

private lemma erratum_foliation_eq {Y : EuclideanSpace ℝ (Fin 3)} (hY : 0 < Y 1 ^ 2 + Y 2 ^ 2) :
    implicitEllipsoidLHS 2 (fun l ↦ l) (fun l ↦ l) Y
      (Real.sqrt ((Y 0 ^ 2 + Real.sqrt (Y 0 ^ 4 + 16 * (Y 1 ^ 2 + Y 2 ^ 2))) / 8)) = 0 := by
  set r := Y 0 ^ 4 + 16 * (Y 1 ^ 2 + Y 2 ^ 2); set s := Y 0 ^ 2 + Real.sqrt r
  have hr : 0 < r := by positivity
  have hs : 0 < s := add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.sqrt_pos.mpr hr)
  have hsq : Real.sqrt (s / 8) ^ 2 = s / 8 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt (s / 8) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpoly : 4 * (s / 8) ^ 2 - Y 0 ^ 2 * (s / 8) - (Y 1 ^ 2 + Y 2 ^ 2) = 0 := by
    linear_combination (1 / 16 : ℝ) * (by
      rw [show s - Y 0 ^ 2 = Real.sqrt r by ring, Real.sq_sqrt hr.le] : (s - Y 0 ^ 2) ^ 2 = r)
  rw [implicitEllipsoidLHS_def]; field_simp [hne]
  rw [show Real.sqrt (s / 8) ^ 4 = (Real.sqrt (s / 8) ^ 2) ^ 2 by ring, hsq]; linarith

/-- **Erratum 1 counterexample**: at `A₁ = 2`, `X = ![0, 2, 0]`, `Λ(X) = 1`, `Φ₂ = Φ₃ = id`,
`φ₂ = id`, `φ₃ = 1`, `α = 1`, `implicitEllipsoidLHS = 0` holds on `B(X, 1)`, yet
`gammaCapitalUnnorm` (`= 5`) and unnormalized `J` (`= 4/5`) strictly disagree with `Γ = 2` and
`det F = 1/2`. -/
theorem erratum1_counterexample :
    let X : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 2, 0]
    let Λ : EuclideanSpace ℝ (Fin 3) → ℝ := fun Z ↦
      Real.sqrt ((Z 0 ^ 2 + Real.sqrt (Z 0 ^ 4 + 16 * (Z 1 ^ 2 + Z 2 ^ 2))) / 8)
    let Φ₂ : ℝ → ℝ := fun l ↦ l; let Φ₃ : ℝ → ℝ := fun l ↦ l
    let φ₂ : ℝ → ℝ := fun l ↦ l; let φ₃ : ℝ → ℝ := fun _ ↦ 1; let α : ℝ → ℝ := fun _ ↦ 1
    let Γtrue := gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
      (Φ₂ (Λ X)) (Φ₃ (Λ X)) 2 (Λ X) X
    let Γunnorm := gammaCapitalUnnorm (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
      (Φ₂ (Λ X)) (Φ₃ (Λ X)) X
    let Junnorm := (φ₂ (Λ X) * φ₃ (Λ X) / (Φ₂ (Λ X) * Φ₃ (Λ X))) * (α (Λ X) / Λ X) ^ 2 *
      ((deriv α (Λ X) + deformedAspectLogDeriv φ₂ α (Λ X) * (X 1 ^ 2 / Φ₂ (Λ X) ^ 2) +
        deformedAspectLogDeriv φ₃ α (Λ X) * (X 2 ^ 2 / Φ₃ (Λ X) ^ 2)) / Γunnorm)
    (∀ Y ∈ Metric.ball X 1, implicitEllipsoidLHS 2 Φ₂ Φ₃ Y (Λ Y) = 0) ∧ Λ X = 1 ∧
      Γtrue = 2 ∧ Γunnorm = 5 ∧ Γtrue ≠ Γunnorm ∧ fderiv ℝ Λ X (EuclideanSpace.basisFun (Fin 3)
      ℝ 1) = (X 1 / Φ₂ (Λ X) ^ 2) / (2 ^ 2 * Λ X * Γtrue) ∧ fderiv ℝ Λ X
      (EuclideanSpace.basisFun (Fin 3) ℝ 1) ≠ (X 1 / Φ₂ (Λ X) ^ 2) / (2 ^ 2 * Λ X * Γunnorm) ∧
      (Matrix.deformationMatrix (ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ) X).det = 1 / 2 ∧
      Junnorm = 4 / 5 ∧
      (Matrix.deformationMatrix (ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ) X).det ≠ Junnorm := by
  intro X Λ Φ₂ Φ₃ φ₂ φ₃ α Γtrue Γunnorm Junnorm
  have hX0 : X 0 = 0 := rfl; have hX1 : X 1 = 2 := rfl; have hX2 : X 2 = 0 := rfl
  have h64 : Real.sqrt ((0 : ℝ) ^ 4 + 16 * (2 ^ 2 + 0 ^ 2)) = 8 := by
    rw [show (0 : ℝ) ^ 4 + 16 * (2 ^ 2 + 0 ^ 2) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hΛX : Λ X = 1 := by dsimp only [Λ]; rw [hX0, hX1, hX2, h64]; norm_num
  have hball : ∀ Y ∈ Metric.ball X 1, implicitEllipsoidLHS 2 Φ₂ Φ₃ Y (Λ Y) = 0 := fun Y hY ↦ by
    have h1 : dist (Y 1) (X 1) ^ 2 ≤ dist Y X ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (dist (Y i) (X i))) (Finset.mem_univ 1)
    have hd2 : dist Y X ^ 2 < 1 := by
      have hd : dist Y X < 1 := Metric.mem_ball.mp hY
      rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (dist_nonneg (x := Y) (y := X))]
      exact hd
    have hlt : (Y 1 - 2) ^ 2 < 1 := by simpa [Real.dist_eq, hX1, sq_abs] using h1.trans_lt hd2
    have hpos : 1 < Y 1 := by nlinarith
    exact erratum_foliation_eq (by nlinarith [sq_nonneg (Y 2)])
  have hΛ_eq := Filter.eventually_of_mem (Metric.ball_mem_nhds X zero_lt_one) hball
  have hΛ_diff : DifferentiableAt ℝ Λ X := by
    have hp (i : Fin 3) := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 X i).differentiableAt
    have hnum := ((hp 0).fun_pow 2).fun_add ((((hp 0).fun_pow 4).fun_add
      ((((hp 1).fun_pow 2).fun_add ((hp 2).fun_pow 2)).const_mul 16)).sqrt
      (by rw [hX0, hX1, hX2]; norm_num))
    exact (by simpa only [div_eq_mul_inv] using hnum.mul_const (8⁻¹ : ℝ) : DifferentiableAt ℝ
      (fun Z ↦ (Z 0 ^ 2 + Real.sqrt (Z 0 ^ 4 + 16 * (Z 1 ^ 2 + Z 2 ^ 2))) / 8) X).sqrt
      (by rw [hX0, hX1, hX2, h64]; norm_num)
  have hΓtrue : Γtrue = 2 := by
    simp [Γtrue, gammaCapital_def, aspectLogDeriv_def, hΛX, Φ₂, Φ₃, hX1, hX2]; norm_num
  have hΓunnorm : Γunnorm = 5 := by
    simp [Γunnorm, gammaCapitalUnnorm_def, aspectLogDeriv_def, hΛX, Φ₂, Φ₃, hX1, hX2]; norm_num
  have hΓne : gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
      (Φ₂ (Λ X)) (Φ₃ (Λ X)) 2 (Λ X) X ≠ 0 := by change Γtrue ≠ 0; rw [hΓtrue]; norm_num
  have hfderiv : fderiv ℝ Λ X (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
      (X 1 / Φ₂ (Λ X) ^ 2) / (2 ^ 2 * Λ X * Γtrue) := by
    simpa [Φ₂, Φ₃, Γtrue, aspectVec_one] using fderiv_ellipsoidParam_basisFun (by norm_num)
      hΛ_eq hΛ_diff differentiableAt_id differentiableAt_id (by rw [hΛX]; norm_num)
      (by simp [Φ₂, hΛX]) (by simp [Φ₃, hΛX]) hΓne 1
  have hdet : (Matrix.deformationMatrix (ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ) X).det = 1 / 2 := by
    rw [det_deformationMatrix_ellipsoidalDeform (α := α) (φ₂ := φ₂) (φ₃ := φ₃) (by norm_num)
      hΛ_eq hΛ_diff (differentiableAt_const 1) differentiableAt_id (differentiableAt_const 1)
      differentiableAt_id differentiableAt_id (by rw [hΛX]; norm_num) (by simp [Φ₂, hΛX])
      (by simp [Φ₃, hΛX]) (by simp [φ₂, hΛX]) (by simp [φ₃]) hΓne]
    simp [aspectLogDeriv_def, deformedAspectLogDeriv_def, Φ₂, Φ₃, φ₂, φ₃, α, hX1, hX2, hΛX]
    norm_num
  have hJunnorm : Junnorm = 4 / 5 := by
    simp [Junnorm, deformedAspectLogDeriv_def, Φ₂, Φ₃, φ₂, φ₃, α, hΓunnorm, hΛX, hX1, hX2]
    norm_num
  refine ⟨hball, hΛX, hΓtrue, hΓunnorm, by rw [hΓtrue, hΓunnorm]; norm_num, hfderiv, ?_, hdet,
    hJunnorm, by rw [hdet, hJunnorm]; norm_num⟩
  rw [hfderiv, hΓtrue, hΓunnorm, hΛX]; simp [Φ₂, hX1]; norm_num

/-! ### 5. Incompressibility Constraints, Uniform Inclusion Theorem & Matrix ODE -/

/-- Three algebraic incompressibility constraints (Eqs. (19a)–(19c)) from
evaluating Eq. (18) at `(A₁ Λ, 0, 0)`, `(0, A₁ Λ Φ₂, 0)`, and `(0, 0, A₁ Λ Φ₃)`. -/
theorem incompressibility_constraints_of_axes {φ₂ φ₃ Φ₂ Φ₃ lbar lam β₂ β₃ γ₂ γ₃ A₁ Λ JStar : ℝ}
    (hA₁ : A₁ ≠ 0) (hΛ : Λ ≠ 0) (hΦ₂ : Φ₂ ≠ 0) (hΦ₃ : Φ₃ ≠ 0) (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0)
    (hlbar : lbar ≠ 0) (hγ₂ : 1 + γ₂ ≠ 0) (hγ₃ : 1 + γ₃ ≠ 0)
    (hX₁ : let X := WithLp.toLp 2 ![A₁ * Λ, 0, 0]; (φ₂ * φ₃ / (Φ₂ * Φ₃)) * lbar ^ 2 *
      ((lam + β₂ * (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + β₃ * (X 2 / (A₁ * Λ * Φ₃)) ^ 2) /
        (1 + γ₂ * (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + γ₃ * (X 2 / (A₁ * Λ * Φ₃)) ^ 2)) = JStar)
    (hX₂ : let X := WithLp.toLp 2 ![0, A₁ * Λ * Φ₂, 0]; (φ₂ * φ₃ / (Φ₂ * Φ₃)) * lbar ^ 2 *
      ((lam + β₂ * (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + β₃ * (X 2 / (A₁ * Λ * Φ₃)) ^ 2) /
        (1 + γ₂ * (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + γ₃ * (X 2 / (A₁ * Λ * Φ₃)) ^ 2)) = JStar)
    (hX₃ : let X := WithLp.toLp 2 ![0, 0, A₁ * Λ * Φ₃]; (φ₂ * φ₃ / (Φ₂ * Φ₃)) * lbar ^ 2 *
      ((lam + β₂ * (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + β₃ * (X 2 / (A₁ * Λ * Φ₃)) ^ 2) /
        (1 + γ₂ * (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + γ₃ * (X 2 / (A₁ * Λ * Φ₃)) ^ 2)) = JStar) :
    (φ₂ * φ₃ / (Φ₂ * Φ₃)) * lbar ^ 2 * lam = JStar ∧ β₂ = lam * γ₂ ∧ β₃ = lam * γ₃ := by
  have h1 : (φ₂ * φ₃ / (Φ₂ * Φ₃)) * lbar ^ 2 * lam = JStar := by simpa using hX₁
  have hpre : (φ₂ * φ₃ / (Φ₂ * Φ₃)) * lbar ^ 2 ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hφ₂ hφ₃) (mul_ne_zero hΦ₂ hΦ₃)) (pow_ne_zero 2 hlbar)
  refine ⟨h1, ?_, ?_⟩
  · have h2 : (φ₂ * φ₃ / (Φ₂ * Φ₃)) * lbar ^ 2 * ((lam + β₂) / (1 + γ₂)) = JStar := by
      simpa [div_self (mul_ne_zero (mul_ne_zero hA₁ hΛ) hΦ₂)] using hX₂
    have heq := mul_left_cancel₀ hpre (h2.trans h1.symm); rw [div_eq_iff hγ₂] at heq; linarith
  · have h3 : (φ₂ * φ₃ / (Φ₂ * Φ₃)) * lbar ^ 2 * ((lam + β₃) / (1 + γ₃)) = JStar := by
      simpa [div_self (mul_ne_zero (mul_ne_zero hA₁ hΛ) hΦ₃)] using hX₃
    have heq := mul_left_cancel₀ hpre (h3.trans h1.symm); rw [div_eq_iff hγ₃] at heq; linarith

/-- If Eq. (18) equals `JStar` on an ellipsoidal shell, Eqs. (19a)–(19c)
hold. -/
theorem incompressibility_constraints_on_ellipsoid
    {φ₂ φ₃ Φ₂ Φ₃ lbar lam β₂ β₃ γ₂ γ₃ A₁ Λ JStar : ℝ} (hA₁ : A₁ ≠ 0) (hΛ : Λ ≠ 0)
    (hΦ₂ : Φ₂ ≠ 0) (hΦ₃ : Φ₃ ≠ 0) (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0) (hlbar : lbar ≠ 0)
    (hγ₂ : 1 + γ₂ ≠ 0) (hγ₃ : 1 + γ₃ ≠ 0) (hJ : ∀ X : EuclideanSpace ℝ (Fin 3),
      X 0 ^ 2 + (X 1 / Φ₂) ^ 2 + (X 2 / Φ₃) ^ 2 - A₁ ^ 2 * Λ ^ 2 = 0 →
      1 + γ₂ * (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + γ₃ * (X 2 / (A₁ * Λ * Φ₃)) ^ 2 ≠ 0 →
      (φ₂ * φ₃ / (Φ₂ * Φ₃)) * lbar ^ 2 *
        ((lam + β₂ * (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + β₃ * (X 2 / (A₁ * Λ * Φ₃)) ^ 2) /
          (1 + γ₂ * (X 1 / (A₁ * Λ * Φ₂)) ^ 2 + γ₃ * (X 2 / (A₁ * Λ * Φ₃)) ^ 2)) = JStar) :
    (φ₂ * φ₃ / (Φ₂ * Φ₃)) * lbar ^ 2 * lam = JStar ∧ β₂ = lam * γ₂ ∧ β₃ = lam * γ₃ :=
  incompressibility_constraints_of_axes hA₁ hΛ hΦ₂ hΦ₃ hφ₂ hφ₃ hlbar hγ₂ hγ₃
    (hJ _ (by simp; ring) (by simp))
    (hJ _ (by simp; field_simp; ring)
      (by simpa [div_self (mul_ne_zero (mul_ne_zero hA₁ hΛ) hΦ₂)] using hγ₂))
    (hJ _ (by simp; field_simp; ring)
      (by simpa [div_self (mul_ne_zero (mul_ne_zero hA₁ hΛ) hΦ₃)] using hγ₃))

/-- Pointwise reduction of Eq. (20) + Eq. (19a) to `α'(Λ) = α(Λ) / Λ`. -/
theorem deriv_alpha_eq_div_of_incomp {α φ₂ φ₃ Φ₂ Φ₃ : ℝ → ℝ} {JStarI Λ : ℝ} (hΛ : Λ ≠ 0)
    (hα : α Λ ≠ 0) (hΦ₂ : Φ₂ Λ ≠ 0) (hΦ₃ : Φ₃ Λ ≠ 0) (hφ₂ : φ₂ Λ ≠ 0) (hφ₃ : φ₃ Λ ≠ 0)
    (hTot : φ₂ Λ * φ₃ Λ * α Λ ^ 3 = JStarI * Φ₂ Λ * Φ₃ Λ * Λ ^ 3)
    (hRad : (φ₂ Λ * φ₃ Λ / (Φ₂ Λ * Φ₃ Λ)) * (α Λ / Λ) ^ 2 * deriv α Λ = JStarI) :
    deriv α Λ = α Λ / Λ := by
  apply mul_left_cancel₀ (mul_ne_zero (div_ne_zero (mul_ne_zero hφ₂ hφ₃) (mul_ne_zero hΦ₂ hΦ₃))
    (pow_ne_zero 2 (div_ne_zero hα hΛ)))
  rw [hRad]; field_simp; linarith [hTot]

/-- **Uniform Inclusion Theorem** (Eq. (22)): on `(0, 1]`, total volume conservation
and radial incompressibility imply `α(Λ) = α(1) Λ`. -/
theorem uniform_inclusion_alpha_general {α φ₂ φ₃ Φ₂ Φ₃ : ℝ → ℝ} {JStarI : ℝ}
    (hcont : ContinuousOn α (Set.Ioc 0 1)) (hdiff : DifferentiableOn ℝ α (Set.Ioo 0 1))
    (hα_pos : ∀ Λ ∈ Set.Ioo 0 1, 0 < α Λ) (hΦ₂_pos : ∀ Λ ∈ Set.Ioo 0 1, 0 < Φ₂ Λ)
    (hΦ₃_pos : ∀ Λ ∈ Set.Ioo 0 1, 0 < Φ₃ Λ) (hφ₂_pos : ∀ Λ ∈ Set.Ioo 0 1, 0 < φ₂ Λ)
    (hφ₃_pos : ∀ Λ ∈ Set.Ioo 0 1, 0 < φ₃ Λ)
    (hTot : ∀ Λ ∈ Set.Ioo 0 1, φ₂ Λ * φ₃ Λ * α Λ ^ 3 = JStarI * Φ₂ Λ * Φ₃ Λ * Λ ^ 3)
    (hRad : ∀ Λ ∈ Set.Ioo 0 1,
      (φ₂ Λ * φ₃ Λ / (Φ₂ Λ * Φ₃ Λ)) * (α Λ / Λ) ^ 2 * deriv α Λ = JStarI) :
    ∀ Λ ∈ Set.Ioc 0 1, α Λ = α 1 * Λ := by
  let g : ℝ → ℝ := fun Λ ↦ α Λ / Λ
  have hg_cont : ContinuousOn g (Set.Ioc 0 1) := hcont.div continuousOn_id fun _ h ↦ h.1.ne'
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 1) :=
    hdiff.div differentiableOn_id fun _ h ↦ h.1.ne'
  have hg_deriv : Set.EqOn (deriv g) 0 (Set.Ioo 0 1) := fun Λ hΛ ↦ by
    have hode := deriv_alpha_eq_div_of_incomp hΛ.1.ne' (hα_pos Λ hΛ).ne'
      (hΦ₂_pos Λ hΛ).ne' (hΦ₃_pos Λ hΛ).ne' (hφ₂_pos Λ hΛ).ne' (hφ₃_pos Λ hΛ).ne'
      (hTot Λ hΛ) (hRad Λ hΛ)
    have hdg : HasDerivAt g ((deriv α Λ * Λ - α Λ * 1) / Λ ^ 2) Λ := by
      simpa only [id_eq] using
        (hdiff.differentiableAt (isOpen_Ioo.mem_nhds hΛ)).hasDerivAt.fun_div
          (hasDerivAt_id Λ) hΛ.1.ne'
    simp only [Pi.zero_apply]; rw [hdg.deriv, hode]; field_simp [hΛ.1.ne']; ring
  intro Λ hΛ; rcases eq_or_lt_of_le hΛ.2 with rfl | hlt
  · ring
  · have hconst : ∀ x ∈ Set.Ioo 0 1, g x = g Λ := fun x hx ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hg_diff hg_deriv hx ⟨hΛ.1, hlt⟩
    have hlim₁ : Tendsto g (𝓝[Set.Ioo 0 1] 1) (𝓝 (g Λ)) := tendsto_const_nhds.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ (hconst x hx).symm)
    have hlim₂ : Tendsto g (𝓝[Set.Ioo 0 1] 1) (𝓝 (g 1)) :=
      (hg_cont 1 ⟨zero_lt_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 Set.Ioo_subset_Ioc_self)
    have : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] 1) := right_nhdsWithin_Ioo_neBot zero_lt_one
    exact (div_eq_iff hΛ.1.ne').mp (by simpa [g] using tendsto_nhds_unique hlim₁ hlim₂)

/-- Explicit uniform inclusion scaling (Eq. (23)) when `Φ_J = Φ₀J`, `φ_J = φ₀J`, and
`J*_I = (λ^*)^3`. -/
theorem uniform_inclusion_alpha {α : ℝ → ℝ} {lamStar Φ₀₂ Φ₀₃ φ₀₂ φ₀₃ : ℝ} (hlam : 0 < lamStar)
    (hΦ₂ : 0 < Φ₀₂) (hΦ₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₀₂) (hφ₃ : 0 < φ₀₃) (hα1 : 0 < α 1)
    (hTot1 : φ₀₂ * φ₀₃ * α 1 ^ 3 = lamStar ^ 3 * Φ₀₂ * Φ₀₃)
    (hLin : ∀ Λ ∈ Set.Ioc 0 1, α Λ = α 1 * Λ) :
    ∀ Λ ∈ Set.Ioc 0 1, α Λ = lamStar * (Φ₀₂ * Φ₀₃ / (φ₀₂ * φ₀₃)) ^ (1 / 3 : ℝ) * Λ := by
  have hrhs_pos : 0 < lamStar * (Φ₀₂ * Φ₀₃ / (φ₀₂ * φ₀₃)) ^ (1 / 3 : ℝ) := by positivity
  have hcube : (lamStar * (Φ₀₂ * Φ₀₃ / (φ₀₂ * φ₀₃)) ^ (1 / 3 : ℝ)) ^ 3 =
      lamStar ^ 3 * (Φ₀₂ * Φ₀₃ / (φ₀₂ * φ₀₃)) := by
    rw [mul_pow, ← Real.rpow_natCast ((Φ₀₂ * Φ₀₃ / (φ₀₂ * φ₀₃)) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by positivity)]; norm_num
  have hα1_eq := (pow_left_inj₀ hα1.le hrhs_pos.le (by norm_num : (3 : ℕ) ≠ 0)).mp
    (by rw [hcube]; field_simp; linarith [hTot1])
  intro Λ hΛ; rw [hLin Λ hΛ, hα1_eq]

/-- Uniform elastic deformation gradient `F^e` inside the inclusion (Eq. (24)), with
`det(F^e) = 1`. -/
theorem elastic_deformGrad_inclusion_uniform {α : ℝ → ℝ} {Λ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {X : EuclideanSpace ℝ (Fin 3)} {lamStar Φ₀₂ Φ₀₃ φ₀₂ φ₀₃ : ℝ} (hlam : 0 < lamStar)
    (hΦ₂ : 0 < Φ₀₂) (hΦ₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₀₂) (hφ₃ : 0 < φ₀₃)
    (hΛ_ne : ∀ᶠ Y in 𝓝 X, Λ Y ≠ 0) (hα_eq : ∀ᶠ Y in 𝓝 X,
      α (Λ Y) = lamStar * (Φ₀₂ * Φ₀₃ / (φ₀₂ * φ₀₃)) ^ (1 / 3 : ℝ) * Λ Y) :
    let F := Matrix.deformationMatrix
      (ellipsoidalDeform α (fun _ ↦ φ₀₂) (fun _ ↦ φ₀₃) (fun _ ↦ Φ₀₂) (fun _ ↦ Φ₀₃) Λ) X
    let Fe := F * (lamStar⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    F = Matrix.diagonal (fun j : Fin 3 ↦ (aspectVec φ₀₂ φ₀₃ j / aspectVec Φ₀₂ Φ₀₃ j) *
      lamStar * (Φ₀₂ * Φ₀₃ / (φ₀₂ * φ₀₃)) ^ (1 / 3 : ℝ)) ∧
    Fe = Matrix.diagonal (fun j : Fin 3 ↦ (aspectVec φ₀₂ φ₀₃ j / aspectVec Φ₀₂ Φ₀₃ j) *
      (Φ₀₂ * Φ₀₃ / (φ₀₂ * φ₀₃)) ^ (1 / 3 : ℝ)) ∧ Fe.det = 1 := by
  intro F Fe; let r := (Φ₀₂ * Φ₀₃ / (φ₀₂ * φ₀₃)) ^ (1 / 3 : ℝ)
  let d : Fin 3 → ℝ := fun j ↦ (aspectVec φ₀₂ φ₀₃ j / aspectVec Φ₀₂ Φ₀₃ j) * lamStar * r
  have hlin_eq : ∀ᶠ Y in 𝓝 X,
      ellipsoidalDeform α (fun _ ↦ φ₀₂) (fun _ ↦ φ₀₃) (fun _ ↦ Φ₀₂) (fun _ ↦ Φ₀₃) Λ Y =
        diagLinearMap d Y := by
    filter_upwards [hΛ_ne, hα_eq] with Y hYn hYa; ext j
    rw [ellipsoidalDeform_apply, hYa, mul_div_cancel_right₀ _ hYn]
    simp only [diagLinearMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, d]; ring
  have hχ_der := (diagLinearMap d).toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq hlin_eq
  have hF_eq : F = Matrix.diagonal d := by
    ext j k; dsimp only [F]; rw [deformationMatrix_apply_eq, hχ_der.fderiv]
    simp only [LinearMap.coe_toContinuousLinearMap', diagLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_toLp, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases hjk : j = k <;> simp [hjk]
  have hFe_eq : Fe = Matrix.diagonal (fun j : Fin 3 ↦
      (aspectVec φ₀₂ φ₀₃ j / aspectVec Φ₀₂ Φ₀₃ j) * r) := by
    ext j k; simp only [Fe, hF_eq, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.diagonal_apply]
    by_cases hjk : j = k
    · subst hjk; simp [d]; field_simp [hlam.ne']
    · simp [hjk]
  have hr3 : r ^ 3 = Φ₀₂ * Φ₀₃ / (φ₀₂ * φ₀₃) := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨hF_eq, hFe_eq, ?_⟩
  rw [hFe_eq, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [aspectVec_zero, aspectVec_one, aspectVec_two, div_one, one_mul]
  rw [show r * (φ₀₂ / Φ₀₂ * r) * (φ₀₃ / Φ₀₃ * r) =
    (φ₀₂ * φ₀₃ / (Φ₀₂ * Φ₀₃)) * r ^ 3 by ring, hr3]; field_simp

/-- If `F^e` and `p` are constant on an open inclusion region `U`, the neo-Hookean Cauchy stress
`T = μ B^d - p I` has vanishing spatial derivative `fderiv ℝ T X = 0` and zero entrywise
divergence at every `X ∈ U` (Section 3.5). -/
theorem uniform_cauchyStress_inclusion
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {Fe : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Fe₀ : Matrix (Fin 3) (Fin 3) ℝ} {μ pI : ℝ}
    (hFe : ∀ Y ∈ U, Fe Y = Fe₀) (hp : ∀ Y ∈ U, p Y = pI)
    {X : EuclideanSpace ℝ (Fin 3)} (hX : X ∈ U) :
    let T : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun Y ↦ neoHookeanCauchyStress μ (p Y) (Fe Y)
    fderiv ℝ T X = 0 ∧
      ∀ j : Fin 3,
        ∑ k : Fin 3, fderiv ℝ (fun Y ↦ T Y j k) X (EuclideanSpace.basisFun (Fin 3) ℝ k) = 0 := by
  intro T
  have hev : ∀ᶠ Y in 𝓝 X, T Y = neoHookeanCauchyStress μ pI Fe₀ :=
    Filter.eventually_of_mem (hU.mem_nhds hX) fun Y hY ↦ by
      dsimp only [T]; rw [hp Y hY, hFe Y hY]
  have hfT : fderiv ℝ T X = 0 :=
    ((hasFDerivAt_const (𝕜 := ℝ) (neoHookeanCauchyStress μ pI Fe₀) X).congr_of_eventuallyEq
      hev).fderiv
  refine ⟨hfT, fun j ↦ ?_⟩
  have hf_entry (k : Fin 3) : fderiv ℝ (fun Y ↦ T Y j k) X = 0 := by
    have hev_jk : ∀ᶠ Y in 𝓝 X,
        (fun Z ↦ T Z j k) Y = neoHookeanCauchyStress μ pI Fe₀ j k :=
      hev.mono fun Y hY ↦ congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M j k) hY
    have hconst : HasFDerivAt (fun _ ↦ neoHookeanCauchyStress μ pI Fe₀ j k) 0 X :=
      hasFDerivAt_const (𝕜 := ℝ) (neoHookeanCauchyStress μ pI Fe₀ j k) X
    exact (hconst.congr_of_eventuallyEq hev_jk).fderiv
  simp [hf_entry]

/-- On an open preconnected inclusion region `U` where `F^e` is spatially constant (`F^e = F^e₀`),
mechanical equilibrium `div(T) = 0` for the incompressible neo-Hookean Cauchy stress
`T = μ B^d - p I` implies that `grad(p) = 0` on `U`, so `p` and `T` are spatially constant on
`U` (Section 3.5). -/
theorem uniform_pressure_of_equilibrium_inclusion
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hUc : IsPreconnected U)
    {Fe : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    {Fe₀ : Matrix (Fin 3) (Fin 3) ℝ} {μ : ℝ}
    (hFe : ∀ Y ∈ U, Fe Y = Fe₀) (hp_diff : DifferentiableOn ℝ p U)
    (heq : ∀ X ∈ U, ∀ j : Fin 3,
      ∑ k : Fin 3,
        fderiv ℝ (fun Y ↦ neoHookeanCauchyStress μ (p Y) (Fe Y) j k) X
          (EuclideanSpace.basisFun (Fin 3) ℝ k) = 0) :
    (∀ X ∈ U, fderiv ℝ p X = 0) ∧
      ∀ X ∈ U, ∀ Y ∈ U, p X = p Y ∧
        neoHookeanCauchyStress μ (p X) (Fe X) = neoHookeanCauchyStress μ (p Y) (Fe Y) := by
  have hfp : ∀ X ∈ U, fderiv ℝ p X = 0 := by
    intro X hX
    have hpX : DifferentiableAt ℝ p X := hp_diff.differentiableAt (hU.mem_nhds hX)
    have hbasis (j : Fin 3) :
        fderiv ℝ p X (EuclideanSpace.basisFun (Fin 3) ℝ j) = 0 := by
      have hsum_eq :
          (∑ k : Fin 3,
            fderiv ℝ (fun Y ↦ neoHookeanCauchyStress μ (p Y) (Fe Y) j k) X
              (EuclideanSpace.basisFun (Fin 3) ℝ k)) =
            -fderiv ℝ p X (EuclideanSpace.basisFun (Fin 3) ℝ j) := by
        have hterm (k : Fin 3) :
            fderiv ℝ (fun Y ↦ neoHookeanCauchyStress μ (p Y) (Fe Y) j k) X
              (EuclideanSpace.basisFun (Fin 3) ℝ k) =
              -((1 : Matrix (Fin 3) (Fin 3) ℝ) j k *
                fderiv ℝ p X (EuclideanSpace.basisFun (Fin 3) ℝ k)) := by
          let c := μ * Elasticity.deviatoric (leftCauchyGreen Fe₀) j k
          let δ := (1 : Matrix (Fin 3) (Fin 3) ℝ) j k
          have hev : ∀ᶠ Y in 𝓝 X,
              neoHookeanCauchyStress μ (p Y) (Fe Y) j k = c + (-δ) * p Y :=
            Filter.eventually_of_mem (hU.mem_nhds hX) fun Y hY ↦ by
              simp only [neoHookeanCauchyStress_def, Matrix.sub_apply, Matrix.smul_apply,
                smul_eq_mul, hFe Y hY, c, δ]
              ring
          have hfd : HasFDerivAt (fun Y ↦ c + (-δ) * p Y) ((-δ) • fderiv ℝ p X) X :=
            (hpX.hasFDerivAt.const_mul (-δ)).const_add c
          rw [(hfd.congr_of_eventuallyEq hev).fderiv]
          simp [δ]
        simp_rw [hterm, Finset.sum_neg_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ]
        simp
      have h0 := heq X hX j
      rw [hsum_eq] at h0
      linarith
    ext v
    have hv := ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' v).symm
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun j _ ↦ mul_eq_zero_of_right _ (hbasis j)
  refine ⟨hfp, fun X hX Y hY ↦ ?_⟩
  have hp_eq : p X = p Y := hU.is_const_of_fderiv_eq_zero hUc hp_diff hfp hX hY
  exact ⟨hp_eq, by rw [hp_eq, hFe X hX, hFe Y hY]⟩

/-- Matrix ODE (Eq. (25)): `α' / α = Φ₂ Φ₃ Λ² / (Δ + Φ₂ Φ₃ Λ³)`. -/
theorem matrix_alpha_ode {α φ₂ φ₃ Φ₂ Φ₃ : ℝ → ℝ} {Δ Λ : ℝ} (hΛ : Λ ≠ 0) (hα : α Λ ≠ 0)
    (hΦ₂ : Φ₂ Λ ≠ 0) (hΦ₃ : Φ₃ Λ ≠ 0) (hφ₂ : φ₂ Λ ≠ 0) (hφ₃ : φ₃ Λ ≠ 0)
    (hTot : φ₂ Λ * φ₃ Λ * α Λ ^ 3 = Φ₂ Λ * Φ₃ Λ * Λ ^ 3 + Δ)
    (hRad : (φ₂ Λ * φ₃ Λ / (Φ₂ Λ * Φ₃ Λ)) * (α Λ / Λ) ^ 2 * deriv α Λ = 1) :
    Δ + Φ₂ Λ * Φ₃ Λ * Λ ^ 3 ≠ 0 ∧
      deriv α Λ / α Λ = Φ₂ Λ * Φ₃ Λ * Λ ^ 2 / (Δ + Φ₂ Λ * Φ₃ Λ * Λ ^ 3) := by
  have hden : Δ + Φ₂ Λ * Φ₃ Λ * Λ ^ 3 ≠ 0 := by
    rw [add_comm, ← hTot]; exact mul_ne_zero (mul_ne_zero hφ₂ hφ₃) (pow_ne_zero 3 hα)
  have h1 : deriv α Λ * (φ₂ Λ * φ₃ Λ * α Λ ^ 2) = Φ₂ Λ * Φ₃ Λ * Λ ^ 2 := by
    field_simp at hRad; linarith [hRad]
  refine ⟨hden, (div_eq_div_iff hα hden).mpr ?_⟩
  rw [add_comm Δ, ← hTot]; linear_combination α Λ * h1

/-- Logarithmic derivative form of Eq. (25). -/
theorem hasDerivAt_log_alpha_matrix {α φ₂ φ₃ Φ₂ Φ₃ : ℝ → ℝ} {Δ Λ : ℝ} (hΛ : Λ ≠ 0)
    (hα : 0 < α Λ) (hα_diff : DifferentiableAt ℝ α Λ) (hΦ₂ : Φ₂ Λ ≠ 0) (hΦ₃ : Φ₃ Λ ≠ 0)
    (hφ₂ : φ₂ Λ ≠ 0) (hφ₃ : φ₃ Λ ≠ 0)
    (hTot : φ₂ Λ * φ₃ Λ * α Λ ^ 3 = Φ₂ Λ * Φ₃ Λ * Λ ^ 3 + Δ)
    (hRad : (φ₂ Λ * φ₃ Λ / (Φ₂ Λ * Φ₃ Λ)) * (α Λ / Λ) ^ 2 * deriv α Λ = 1) :
    HasDerivAt (fun t ↦ Real.log (α t))
      (Φ₂ Λ * Φ₃ Λ * Λ ^ 2 / (Δ + Φ₂ Λ * Φ₃ Λ * Λ ^ 3)) Λ := by
  rw [← (matrix_alpha_ode hΛ hα.ne' hΦ₂ hΦ₃ hφ₂ hφ₃ hTot hRad).2]
  exact hα_diff.hasDerivAt.log hα.ne'

/-- Simplified elastic deformation gradient `F^e_{jk}` in the matrix (Eq. (26)). -/
theorem deformationMatrix_ellipsoidalDeform_incomp {A₁ : ℝ} {α φ₂ φ₃ Φ₂ Φ₃ : ℝ → ℝ}
    {Λ : EuclideanSpace ℝ (Fin 3) → ℝ} {X : EuclideanSpace ℝ (Fin 3)} (hA₁ : A₁ ≠ 0)
    (hΛ_eq : ∀ᶠ Y in 𝓝 X, implicitEllipsoidLHS A₁ Φ₂ Φ₃ Y (Λ Y) = 0)
    (hΛ_diff : DifferentiableAt ℝ Λ X) (hα_diff : DifferentiableAt ℝ α (Λ X))
    (hφ₂_diff : DifferentiableAt ℝ φ₂ (Λ X)) (hφ₃_diff : DifferentiableAt ℝ φ₃ (Λ X))
    (hΦ₂_diff : DifferentiableAt ℝ Φ₂ (Λ X)) (hΦ₃_diff : DifferentiableAt ℝ Φ₃ (Λ X))
    (hΛX : Λ X ≠ 0) (hΦ₂ : Φ₂ (Λ X) ≠ 0) (hΦ₃ : Φ₃ (Λ X) ≠ 0) (hφ₂ : φ₂ (Λ X) ≠ 0)
    (hφ₃ : φ₃ (Λ X) ≠ 0) (hΓ : gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
      (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X ≠ 0)
    (hβ₂ : deformedAspectLogDeriv φ₂ α (Λ X) = deriv α (Λ X) * aspectLogDeriv Φ₂ (Λ X))
    (hβ₃ : deformedAspectLogDeriv φ₃ α (Λ X) = deriv α (Λ X) * aspectLogDeriv Φ₃ (Λ X))
    (j k : Fin 3) :
    Matrix.deformationMatrix (ellipsoidalDeform α φ₂ φ₃ Φ₂ Φ₃ Λ) X j k =
      (aspectVec (φ₂ (Λ X)) (φ₃ (Λ X)) j / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) j) *
        ((α (Λ X) / Λ X) * (if j = k then 1 else 0) + ((deriv α (Λ X) - α (Λ X) / Λ X) *
          (1 + ![0, aspectLogDeriv Φ₂ (Λ X), aspectLogDeriv Φ₃ (Λ X)] j)) /
          (A₁ ^ 2 * Λ X ^ 2 * gammaCapital (aspectLogDeriv Φ₂ (Λ X)) (aspectLogDeriv Φ₃ (Λ X))
            (Φ₂ (Λ X)) (Φ₃ (Λ X)) A₁ (Λ X) X) *
          (X j * X k / aspectVec (Φ₂ (Λ X)) (Φ₃ (Λ X)) k ^ 2)) := by
  rw [deformationMatrix_ellipsoidalDeform hA₁ hΛ_eq hΛ_diff hα_diff hφ₂_diff hφ₃_diff
    hΦ₂_diff hΦ₃_diff hΛX hΦ₂ hΦ₃ hφ₂ hφ₃ hΓ j k]
  fin_cases j <;> dsimp <;> [skip; rw [hβ₂]; rw [hβ₃]] <;> ring

/-! ### 6. Generalized Ellipsoidal Aspect Ratios (Eqs. (10), (27), and (28)) -/

/-- At `Λ = 1`, `generalizedAspect Φ₀ Φinf 1 = Φ₀` for `Φ₀ ≥ 0`. -/
theorem generalizedAspect_one {Φ₀ : ℝ} (hΦ₀ : 0 ≤ Φ₀) (Φinf : ℝ) :
    generalizedAspect Φ₀ Φinf 1 = Φ₀ := by rw [generalizedAspect_def]; simp [Real.sqrt_sq hΦ₀]

/-- Confocal specialization (Eq. (10)): `generalizedAspect Φ₀ 1 Λ = confocalAspect Φ₀ Λ`. -/
theorem generalizedAspect_confocal (Φ₀ Λ : ℝ) :
    generalizedAspect Φ₀ 1 Λ = confocalAspect Φ₀ Λ := (confocalAspect_def Φ₀ Λ).symm

/-- Positivity of `generalizedAspect Φ₀ Φinf Λ` for `Φ₀ > 0` and `Λ ≥ 1`. -/
theorem generalizedAspect_pos {Φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) (Φinf : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 < generalizedAspect Φ₀ Φinf Λ := by
  rw [generalizedAspect_def]
  exact div_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hΦ₀)
    (mul_nonneg (sq_nonneg _) (by nlinarith)))) (lt_of_lt_of_le zero_lt_one hΛ)

/-- Generalized semi-axis bound `Φ₀ ≤ Λ * generalizedAspect Φ₀ Φinf Λ` for `Φ₀ ≥ 0` and
`1 ≤ Λ`. -/
theorem le_mul_generalizedAspect {Φ₀ : ℝ} (hΦ₀ : 0 ≤ Φ₀) (Φinf : ℝ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Φ₀ ≤ Λ * generalizedAspect Φ₀ Φinf Λ := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  rw [generalizedAspect_def, mul_div_cancel₀ _ hΛ_pos.ne']
  calc Φ₀ = Real.sqrt (Φ₀ ^ 2) := (Real.sqrt_sq hΦ₀).symm
    _ ≤ Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (by nlinarith)))

/-- Region classification (Eq. (6)) for generalized ellipsoidal foliations
`generalizedAspect`: points with `1 ≤ Λ` lie in `matrixRegion`, and `Λ = 1` lies on
`interfaceSurface`. -/
theorem mem_region_of_implicitEllipsoid_generalized
    {A₁ Φ₀₂ Φ₀₃ Φinf₂ Φinf₃ Λ : ℝ} {X : EuclideanSpace ℝ (Fin 3)}
    (hA₁ : 0 < A₁) (hΦ₂ : 0 < Φ₀₂) (hΦ₃ : 0 < Φ₀₃) (hΛ : 1 ≤ Λ)
    (himp : implicitEllipsoidLHS A₁ (generalizedAspect Φ₀₂ Φinf₂)
      (generalizedAspect Φ₀₃ Φinf₃) X Λ = 0) :
    X ∈ matrixRegion A₁ Φ₀₂ Φ₀₃ ∧ (Λ = 1 → X ∈ interfaceSurface A₁ Φ₀₂ Φ₀₃) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hg₂ : 0 < generalizedAspect Φ₀₂ Φinf₂ Λ := generalizedAspect_pos hΦ₂ Φinf₂ hΛ
  have hg₃ : 0 < generalizedAspect Φ₀₃ Φinf₃ Λ := generalizedAspect_pos hΦ₃ Φinf₃ hΛ
  have hnorm := normalizedCoord_sq_sum hA₁.ne' hΛ_pos.ne' hg₂.ne' hg₃.ne'
    (by simpa [implicitEllipsoidLHS_def] using himp)
  have hle₂ : Φ₀₂ ≤ Λ * generalizedAspect Φ₀₂ Φinf₂ Λ :=
    le_mul_generalizedAspect hΦ₂.le Φinf₂ hΛ
  have hle₃ : Φ₀₃ ≤ Λ * generalizedAspect Φ₀₃ Φinf₃ Λ :=
    le_mul_generalizedAspect hΦ₃.le Φinf₃ hΛ
  have hterm0 : (X 0 / (A₁ * Λ)) ^ 2 ≤ (X 0 / A₁) ^ 2 := by
    rw [div_pow, div_pow]
    have hmul : A₁ ≤ A₁ * Λ := le_mul_of_one_le_right hA₁.le hΛ
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hA₁) (by nlinarith)
  have hterm1 : (X 1 / (A₁ * Λ * generalizedAspect Φ₀₂ Φinf₂ Λ)) ^ 2 ≤
      (X 1 / (A₁ * Φ₀₂)) ^ 2 := by
    rw [div_pow, div_pow]
    have hden : 0 < (A₁ * Φ₀₂) ^ 2 := sq_pos_of_pos (mul_pos hA₁ hΦ₂)
    have hsq : (A₁ * Φ₀₂) ^ 2 ≤ (A₁ * Λ * generalizedAspect Φ₀₂ Φinf₂ Λ) ^ 2 := by
      have hmul : A₁ * Φ₀₂ ≤ A₁ * (Λ * generalizedAspect Φ₀₂ Φinf₂ Λ) :=
        mul_le_mul_of_nonneg_left hle₂ hA₁.le
      nlinarith [mul_pos hA₁ hΦ₂]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden hsq
  have hterm2 : (X 2 / (A₁ * Λ * generalizedAspect Φ₀₃ Φinf₃ Λ)) ^ 2 ≤
      (X 2 / (A₁ * Φ₀₃)) ^ 2 := by
    rw [div_pow, div_pow]
    have hden : 0 < (A₁ * Φ₀₃) ^ 2 := sq_pos_of_pos (mul_pos hA₁ hΦ₃)
    have hsq : (A₁ * Φ₀₃) ^ 2 ≤ (A₁ * Λ * generalizedAspect Φ₀₃ Φinf₃ Λ) ^ 2 := by
      have hmul : A₁ * Φ₀₃ ≤ A₁ * (Λ * generalizedAspect Φ₀₃ Φinf₃ Λ) :=
        mul_le_mul_of_nonneg_left hle₃ hA₁.le
      nlinarith [mul_pos hA₁ hΦ₃]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden hsq
  refine ⟨?_, fun heq ↦ ?_⟩
  · rw [mem_matrixRegion_iff, ellipsoidQuad_def]
    linarith
  · subst heq
    have himp' : implicitEllipsoidLHS A₁ (fun _ ↦ Φ₀₂) (fun _ ↦ Φ₀₃) X 1 = 0 := by
      simpa [implicitEllipsoidLHS_def, generalizedAspect_one hΦ₂.le Φinf₂,
        generalizedAspect_one hΦ₃.le Φinf₃] using himp
    exact (mem_region_of_implicitEllipsoid_const hA₁ hΦ₂ hΦ₃ zero_le_one himp').2.1 rfl

private theorem generalizedAspect_eq_sqrt_add {Φ₀ Φinf Λ : ℝ} (hΛ : 0 < Λ) :
    generalizedAspect Φ₀ Φinf Λ = Real.sqrt (Φinf ^ 2 + (Φ₀ ^ 2 - Φinf ^ 2) / Λ ^ 2) := by
  rw [generalizedAspect_def]; conv_lhs => rhs; rw [← Real.sqrt_sq hΛ.le]
  rw [← Real.sqrt_div' _ (sq_nonneg Λ)]; congr 1; field_simp; ring

/-- Far-field limit (`Λ → ∞`): `generalizedAspect Φ₀ Φinf Λ → |Φinf|`. -/
theorem generalizedAspect_tendsto_atTop (Φ₀ Φinf : ℝ) :
    Tendsto (generalizedAspect Φ₀ Φinf) atTop (𝓝 |Φinf|) := by
  have hev : ∀ᶠ Λ : ℝ in atTop, generalizedAspect Φ₀ Φinf Λ =
      Real.sqrt (Φinf ^ 2 + (Φ₀ ^ 2 - Φinf ^ 2) / Λ ^ 2) := Filter.eventually_atTop.mpr
    ⟨1, fun _ hΛ ↦ generalizedAspect_eq_sqrt_add (lt_of_lt_of_le zero_lt_one hΛ)⟩
  have hsq : Tendsto (fun Λ : ℝ ↦ Λ ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hlim : Tendsto (fun Λ : ℝ ↦ Real.sqrt (Φinf ^ 2 + (Φ₀ ^ 2 - Φinf ^ 2) / Λ ^ 2))
      atTop (𝓝 (Real.sqrt (Φinf ^ 2))) := Real.continuous_sqrt.continuousAt.tendsto.comp (by
    simpa [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.add
      (tendsto_const_nhds.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hsq)))
  simpa [Real.sqrt_sq_eq_abs] using hlim.congr' (hev.mono fun _ h ↦ h.symm)

/-- Far-field limit (`Λ → ∞`) for `Φinf ≥ 0`: `generalizedAspect Φ₀ Φinf Λ → Φinf`. -/
theorem generalizedAspect_tendsto_atTop_of_nonneg (Φ₀ : ℝ) {Φinf : ℝ} (hΦinf : 0 ≤ Φinf) :
    Tendsto (generalizedAspect Φ₀ Φinf) atTop (𝓝 Φinf) := by
  simpa [abs_of_nonneg hΦinf] using generalizedAspect_tendsto_atTop Φ₀ Φinf

private lemma inv_sq_lt_inv_sq {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b ^ 2)⁻¹ < (a ^ 2)⁻¹ :=
  (inv_lt_inv₀ (sq_pos_of_pos (ha.trans hab)) (sq_pos_of_pos ha)).mpr
    (sq_lt_sq' (by linarith) hab)

/-- Strict monotonicity on `[1, ∞)` when `0 ≤ Φ₀ < Φinf`. -/
theorem generalizedAspect_strictMonoOn {Φ₀ Φinf : ℝ} (hΦ₀ : 0 ≤ Φ₀) (hlt : Φ₀ < Φinf) :
    StrictMonoOn (generalizedAspect Φ₀ Φinf) (Set.Ici 1) := by
  intro Λ₁ hΛ₁ Λ₂ _ h12; have hpos₁ : 0 < Λ₁ := lt_of_lt_of_le zero_lt_one hΛ₁
  rw [generalizedAspect_eq_sqrt_add hpos₁, generalizedAspect_eq_sqrt_add (hpos₁.trans h12),
    div_eq_mul_inv, div_eq_mul_inv]
  have hneg : Φ₀ ^ 2 - Φinf ^ 2 < 0 := sub_neg.mpr (sq_lt_sq' (by linarith) hlt)
  have hinv := inv_sq_lt_inv_sq hpos₁ h12
  have hle : (Λ₁ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [Set.mem_Ici.mp hΛ₁])
  exact Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg Φ₀]) (by nlinarith)

/-- Strict antitonicity on `[1, ∞)` when `0 ≤ Φinf < Φ₀`. -/
theorem generalizedAspect_strictAntiOn {Φ₀ Φinf : ℝ} (hΦinf : 0 ≤ Φinf) (hlt : Φinf < Φ₀) :
    StrictAntiOn (generalizedAspect Φ₀ Φinf) (Set.Ici 1) := by
  intro Λ₁ hΛ₁ Λ₂ _ h12; have hpos₁ : 0 < Λ₁ := lt_of_lt_of_le zero_lt_one hΛ₁
  rw [generalizedAspect_eq_sqrt_add hpos₁, generalizedAspect_eq_sqrt_add (hpos₁.trans h12),
    div_eq_mul_inv, div_eq_mul_inv]
  have hpos_diff : 0 < Φ₀ ^ 2 - Φinf ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hlt)
  have hinv := inv_sq_lt_inv_sq hpos₁ h12
  exact Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hpos_diff.le (by positivity)))
    (by nlinarith)

/-- Constant case (`Φ₀ = Φinf ≥ 0`): `generalizedAspect Φ₀ Φ₀ Λ = Φ₀` for `Λ > 0`. -/
theorem generalizedAspect_const_of_eq {Φ₀ : ℝ} (hΦ₀ : 0 ≤ Φ₀) {Λ : ℝ} (hΛ : 0 < Λ) :
    generalizedAspect Φ₀ Φ₀ Λ = Φ₀ := by
  rw [generalizedAspect_eq_sqrt_add hΛ]; simp [Real.sqrt_sq hΦ₀]

/-- Derivative of `generalizedAspect Φ₀ Φinf` at `Λ ≠ 0` when `Φ₀² + Φinf² (Λ² - 1) > 0`. -/
theorem hasDerivAt_generalizedAspect {Φ₀ Φinf Λ : ℝ}
    (hΛ : Λ ≠ 0) (hq : 0 < Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) :
    HasDerivAt (generalizedAspect Φ₀ Φinf)
      ((Φinf ^ 2 - Φ₀ ^ 2) / (Λ ^ 2 * Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)))) Λ := by
  have hq_der : HasDerivAt (fun t ↦ Φ₀ ^ 2 + Φinf ^ 2 * (t ^ 2 - 1)) (2 * Φinf ^ 2 * Λ) Λ := by
    convert (((hasDerivAt_pow 2 Λ).sub_const 1).const_mul (Φinf ^ 2)).const_add (Φ₀ ^ 2) using 1
    ring
  have hsqrt_der : HasDerivAt (generalizedAspect Φ₀ Φinf)
      (((2 * Φinf ^ 2 * Λ) / (2 * Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1))) * Λ -
        Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) * 1) / Λ ^ 2) Λ := by
    simpa only [id_eq, show (fun t ↦ Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (t ^ 2 - 1)) / t) =
      generalizedAspect Φ₀ Φinf from funext fun t ↦ (generalizedAspect_def Φ₀ Φinf t).symm]
      using (hq_der.sqrt hq.ne').fun_div (hasDerivAt_id Λ) hΛ
  convert hsqrt_der using 1
  have hsne : Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp; rw [Real.sq_sqrt hq.le]; ring

/-- Closed-form logarithmic derivative `γ_J = Φ_∞² / Φ_J² - 1` (Eq. (28)). -/
theorem aspectLogDeriv_generalizedAspect {Φ₀ Φinf Λ : ℝ}
    (hΛ : Λ ≠ 0) (hq : 0 < Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) :
    aspectLogDeriv (generalizedAspect Φ₀ Φinf) Λ =
      gammaFormula (generalizedAspect Φ₀ Φinf Λ) Φinf := by
  rw [aspectLogDeriv_def, gammaFormula_def, (hasDerivAt_generalizedAspect hΛ hq).deriv,
    generalizedAspect_def]
  have hsne : Real.sqrt (Φ₀ ^ 2 + Φinf ^ 2 * (Λ ^ 2 - 1)) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp; rw [Real.sq_sqrt hq.le]; ring

end

end Papers.arxiv_2411_04948
