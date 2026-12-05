module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15188.CurvatureConvexity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Module
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Auxiliary Origin-Symmetric Body $M_a$ and Lemma 4

This module formalizes `axisVec`, `axisScaleMap` (with determinant and adjoint identities), the
origin-symmetric body $M_a$ (`bodyMInvGauge`, `bodyMGauge`, `bodyMSet`, `bodyMConvexBody`),
$O(a^{n-4})$ $C^2$ perturbation estimates (`bodyMPerturb_c2_bounds`), and Lemma 4
(`exists_bodyM_convex_strictlyPositiveCurvature`), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_15188.axisVec`, `Papers.arxiv_2404_15188.axisScaleMap`,
  `Papers.arxiv_2404_15188.axisScaleMap_det`, `Papers.arxiv_2404_15188.axisScaleMap_adjoint`,
  `Papers.arxiv_2404_15188.norm_sq_axisScaleMap`
- `Papers.arxiv_2404_15188.bodyMInvGauge`, `Papers.arxiv_2404_15188.bodyMGauge`,
  `Papers.arxiv_2404_15188.bodyMSet`, `Papers.arxiv_2404_15188.bodyMPerturb_c2_bounds`,
  `Papers.arxiv_2404_15188.bodyMConvexBody`, `Papers.arxiv_2404_15188.coe_bodyMConvexBody`,
  `Papers.arxiv_2404_15188.exists_bodyM_convex_strictlyPositiveCurvature`

## Source correspondence

- `main.tex`, Section 4 (`Main result`, lines 212–227):
  definition of $M_a$ and Lemma 4 (`\label{M_strictly_convex}`).
-/

namespace Papers.arxiv_2404_15188

open Set Metric Filter
open scoped BigOperators RealInnerProductSpace Topology ContDiff

public section

section AuxiliaryBodyM

/-- The last standard basis vector `eₙ = (0, …, 0, 1)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def axisVec (n : ℕ) (hn : 1 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ)

/-- Definitional unfolding of `axisVec`. -/
theorem axisVec_def (n : ℕ) (hn : 1 ≤ n) :
    axisVec n hn = EuclideanSpace.single ⟨n - 1, by omega⟩ (1 : ℝ) := by rfl

theorem inner_axisVec_eq_last (n : ℕ) (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (axisVec n hn) = x ⟨n - 1, by omega⟩ := by
  rw [axisVec_def, EuclideanSpace.inner_single_right]; simp

theorem norm_axisVec (n : ℕ) (hn : 1 ≤ n) : ‖axisVec n hn‖ = 1 := by
  rw [axisVec_def, PiLp.norm_single, norm_one]

private noncomputable def axisScaleLin (n : ℕ) (c : ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = n - 1 then c * x i else x i)
  map_add' x y := by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- The invertible diagonal linear map on `EuclideanSpace ℝ (Fin n)` scaling only the last
coordinate by `a⁻¹`. -/
noncomputable def axisScaleMap (n : ℕ) (_hn : 1 ≤ n) (a : ℝ) (ha : a ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofLinearMap (axisScaleLin n a⁻¹) (axisScaleLin n a)
    (by
      ext x i
      change (if i.1 = n - 1 then a⁻¹ * (if i.1 = n - 1 then a * x i else x i) else
        (if i.1 = n - 1 then a * x i else x i)) = x i
      split_ifs <;> [exact inv_mul_cancel_left₀ ha _; rfl])
    (by
      ext x i
      change (if i.1 = n - 1 then a * (if i.1 = n - 1 then a⁻¹ * x i else x i) else
        (if i.1 = n - 1 then a⁻¹ * x i else x i)) = x i
      split_ifs <;> [exact mul_inv_cancel_left₀ ha _; rfl])

@[simp]
theorem axisScaleMap_apply (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : a ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    axisScaleMap n hn a ha x i = if i.1 = n - 1 then a⁻¹ * x i else x i := by rfl

@[simp]
theorem axisScaleMap_symm_apply (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : a ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (axisScaleMap n hn a ha).symm x i = if i.1 = n - 1 then a * x i else x i := by rfl

/-- The determinant of `axisScaleMap` equals `a⁻¹`. -/
theorem axisScaleMap_det (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : a ≠ 0) :
    LinearMap.det ((axisScaleMap n hn a ha : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      a⁻¹ := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b
      ((axisScaleMap n hn a ha : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      Matrix.diagonal (fun i : Fin n ↦ if i.1 = n - 1 then a⁻¹ else 1) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    change (axisScaleMap n hn a ha (EuclideanSpace.basisFun (Fin n) ℝ j)) i = _
    rw [axisScaleMap_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  let idx : Fin n := ⟨n - 1, by omega⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx),
    Finset.prod_eq_one fun i hi ↦ by
      simp [show i.1 ≠ n - 1 from fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)]]
  simp [idx]

/-- `axisScaleMap` is self-adjoint; in particular `(axisScaleMap.symm)† = axisScaleMap.symm`. -/
theorem axisScaleMap_adjoint (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : a ≠ 0) :
    ContinuousLinearMap.adjoint
      ((axisScaleMap n hn a ha).symm.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      ((axisScaleMap n hn a ha).symm.toContinuousLinearEquiv :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℝ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearEquiv.coe_coe, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change x i * ((axisScaleMap n hn a ha).symm y i) = ((axisScaleMap n hn a ha).symm x i) * y i
  rw [axisScaleMap_symm_apply, axisScaleMap_symm_apply]; split_ifs <;> ring

/-- Squared norm identity: `‖axisScaleMap x‖² = ‖x‖² + (a⁻² - 1) * ⟪x, eₙ⟫²`. -/
theorem norm_sq_axisScaleMap (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (ha : a ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖axisScaleMap n hn a ha x‖ ^ 2 =
      ‖x‖ ^ 2 + (a⁻¹ ^ 2 - 1) * (inner ℝ x (axisVec n hn)) ^ 2 := by
  let idx : Fin n := ⟨n - 1, by omega⟩
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, inner_axisVec_eq_last]
  have h1 := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ ‖axisScaleMap n hn a ha x i‖ ^ 2)
    (Finset.mem_univ idx)
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ ‖x i‖ ^ 2) (Finset.mem_univ idx)
  have herase : ∑ i ∈ Finset.univ.erase idx, ‖axisScaleMap n hn a ha x i‖ ^ 2 =
      ∑ i ∈ Finset.univ.erase idx, ‖x i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi' : i.1 ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [axisScaleMap_apply, hi']
  have hlast : ‖axisScaleMap n hn a ha x idx‖ ^ 2 = a⁻¹ ^ 2 * (x idx) ^ 2 := by
    simp [idx, axisScaleMap_apply, Real.norm_eq_abs, mul_pow]
  rw [← h1, ← h2, herase, hlast, Real.norm_eq_abs, sq_abs]; ring

/-- The inverse Minkowski gauge `‖x‖_M⁻¹` of `M_a` (`main.tex` line 214). -/
noncomputable def bodyMInvGauge (n : ℕ) (hn : 1 ≤ n) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else
    ‖x‖⁻¹ - 2 * a ^ (n - 2) *
      (‖x‖ ^ 2 + (a⁻¹ ^ 2 - 1) * (inner ℝ x (axisVec n hn)) ^ 2) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `bodyMInvGauge`. -/
theorem bodyMInvGauge_def (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bodyMInvGauge n hn a x =
      if x = 0 then 0 else
        ‖x‖⁻¹ - 2 * a ^ (n - 2) *
          (‖x‖ ^ 2 + (a⁻¹ ^ 2 - 1) * (inner ℝ x (axisVec n hn)) ^ 2) ^ (-(1 / 2 : ℝ)) := by rfl

@[simp]
theorem bodyMInvGauge_zero (n : ℕ) (hn : 1 ≤ n) (a : ℝ) : bodyMInvGauge n hn a 0 = 0 := by
  simp [bodyMInvGauge_def]

theorem bodyMInvGauge_eq_sub_axisScale (n : ℕ) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    bodyMInvGauge n hn a x = ‖x‖⁻¹ - 2 * a ^ (n - 2) * ‖axisScaleMap n hn a ha.ne' x‖⁻¹ := by
  rw [bodyMInvGauge_def, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
    ← norm_sq_axisScaleMap n hn a ha.ne' x]
  have hnorm_pos : 0 < ‖axisScaleMap n hn a ha.ne' x‖ :=
    norm_pos_iff.mpr ((axisScaleMap n hn a ha.ne').map_ne_zero_iff.mpr hx)
  rw [← Real.rpow_natCast ‖axisScaleMap n hn a ha.ne' x‖ 2, ← Real.rpow_mul hnorm_pos.le,
    show (2 : ℕ) * (-(1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]

/-- The Minkowski gauge `‖x‖_M` of `M_a`. -/
noncomputable def bodyMGauge (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if x = 0 then 0 else (bodyMInvGauge n hn a x)⁻¹

/-- Definitional unfolding of `bodyMGauge`. -/
theorem bodyMGauge_def (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bodyMGauge n hn a x = if x = 0 then 0 else (bodyMInvGauge n hn a x)⁻¹ := by rfl

@[simp]
theorem bodyMGauge_zero (n : ℕ) (hn : 1 ≤ n) (a : ℝ) : bodyMGauge n hn a 0 = 0 := by
  simp [bodyMGauge_def]

/-- The underlying set `M_a = {x | bodyMGauge n hn a x ≤ 1}`. -/
def bodyMSet (n : ℕ) (hn : 1 ≤ n) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | bodyMGauge n hn a x ≤ 1}

/-- Definitional unfolding of `bodyMSet`. -/
theorem bodyMSet_def (n : ℕ) (hn : 1 ≤ n) (a : ℝ) :
    bodyMSet n hn a = {x | bodyMGauge n hn a x ≤ 1} := by rfl

theorem norm_le_norm_axisScaleMap (n : ℕ) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) : ‖x‖ ≤ ‖axisScaleMap n hn a ha.ne' x‖ := by
  have h1 : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha1
  have hsq : ‖x‖ ^ 2 ≤ ‖axisScaleMap n hn a ha.ne' x‖ ^ 2 := by
    rw [norm_sq_axisScaleMap]
    linarith [mul_nonneg (show 0 ≤ a⁻¹ ^ 2 - 1 by nlinarith)
      (sq_nonneg (inner ℝ x (axisVec n hn)))]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- Quantitative lower bound `bodyMInvGauge ≥ (3 / 4) * ‖x‖⁻¹` for `5 ≤ n` and `0 < a ≤ 1 / 2`. -/
theorem bodyMInvGauge_ge_three_fourths {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a)
    (ha_half : a ≤ 1 / 2) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (3 / 4 : ℝ) * ‖x‖⁻¹ ≤ bodyMInvGauge n (by omega) a x := by
  have hn1 : 1 ≤ n := by omega
  rw [bodyMInvGauge_eq_sub_axisScale n hn1 ha hx]
  have hinv_le :=
    inv_anti₀ (norm_pos_iff.mpr hx) (norm_le_norm_axisScaleMap n hn1 ha (by linarith) x)
  have hpow_le : a ^ (n - 2) ≤ (1 / 2 : ℝ) ^ 3 :=
    (pow_le_pow_left₀ ha.le ha_half (n - 2)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have h2a_le : 2 * a ^ (n - 2) ≤ 1 / 4 := by linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
  linarith [mul_le_mul h2a_le hinv_le (inv_nonneg.mpr (norm_nonneg _)) (by norm_num)]

theorem bodyMInvGauge_pos {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a) (ha_half : a ≤ 1 / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < bodyMInvGauge n (by omega) a x := by
  linarith [bodyMInvGauge_ge_three_fourths hn5 ha ha_half hx,
    mul_pos (by norm_num : (0 : ℝ) < 3 / 4) (inv_pos.mpr (norm_pos_iff.mpr hx))]

theorem bodyMGauge_pos {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a) (ha_half : a ≤ 1 / 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < bodyMGauge n (by omega) a x := by
  rw [bodyMGauge_def, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]
  exact inv_pos.mpr (bodyMInvGauge_pos hn5 ha ha_half hx)

theorem bodyMInvGauge_smul_pos (n : ℕ) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    bodyMInvGauge n hn a (t • x) = t⁻¹ * bodyMInvGauge n hn a x := by
  rw [bodyMInvGauge_eq_sub_axisScale n hn ha (smul_ne_zero ht.ne' hx),
    bodyMInvGauge_eq_sub_axisScale n hn ha hx, map_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg ht.le, mul_inv, mul_inv]; ring

theorem bodyMGauge_smul_pos (n : ℕ) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    bodyMGauge n hn a (t • x) = t * bodyMGauge n hn a x := by
  rw [bodyMGauge_def, ite_eq_right_iff.mpr (fun h ↦ (smul_ne_zero ht.ne' hx h).elim),
    bodyMGauge_def, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
    bodyMInvGauge_smul_pos n hn ha ht hx, mul_inv, inv_inv]

theorem bodyMInvGauge_neg (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bodyMInvGauge n hn a (-x) = bodyMInvGauge n hn a x := by
  by_cases hx : x = 0 <;> simp [bodyMInvGauge_def, hx, norm_neg, inner_neg_left]

theorem bodyMGauge_neg (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bodyMGauge n hn a (-x) = bodyMGauge n hn a x := by
  by_cases hx : x = 0 <;> simp [bodyMGauge_def, hx, bodyMInvGauge_neg]

theorem bodyMInvGauge_rot_inv (n : ℕ) (hn : 1 ≤ n) (a : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : T (axisVec n hn) = axisVec n hn) (x : EuclideanSpace ℝ (Fin n)) :
    bodyMInvGauge n hn a (T x) = bodyMInvGauge n hn a x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hTx : T x ≠ 0 := fun h0 ↦ hx (T.injective (h0.trans (map_zero T).symm))
    have hinner : inner ℝ (T x) (axisVec n hn) = inner ℝ x (axisVec n hn) := by
      simpa [hT] using T.inner_map_map x (axisVec n hn)
    simp [bodyMInvGauge_def, hx, hTx, T.norm_map, hinner]

theorem bodyMGauge_rot_inv (n : ℕ) (hn : 1 ≤ n) (a : ℝ)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : T (axisVec n hn) = axisVec n hn) (x : EuclideanSpace ℝ (Fin n)) :
    bodyMGauge n hn a (T x) = bodyMGauge n hn a x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hTx : T x ≠ 0 := fun h0 ↦ hx (T.injective (h0.trans (map_zero T).symm))
    simp [bodyMGauge_def, hx, hTx, bodyMInvGauge_rot_inv n hn a T hT]

theorem contDiffOn_bodyMInvGauge (n : ℕ) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bodyMInvGauge n hn a) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (axisScaleMap n hn a ha.ne').toContinuousLinearEquiv.toContinuousLinearMap
  have hnorm_c2 : ContDiffOn ℝ (⊤ : ℕ∞) (norm : EuclideanSpace ℝ (Fin n) → ℝ) ({0}ᶜ) :=
    fun _ hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖⁻¹) ({0}ᶜ) :=
    hnorm_c2.inv fun _ hx ↦ norm_ne_zero_iff.mpr hx
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖L x‖⁻¹) ({0}ᶜ) :=
    (hnorm_c2.comp L.contDiff.contDiffOn fun x hx ↦
      (axisScaleMap n hn a ha.ne').map_ne_zero_iff.mpr hx).inv fun x hx ↦
      norm_ne_zero_iff.mpr ((axisScaleMap n hn a ha.ne').map_ne_zero_iff.mpr hx)
  exact (h1.sub (contDiffOn_const.mul h2)).congr fun x hx ↦
    bodyMInvGauge_eq_sub_axisScale n hn ha hx

theorem contDiffOn_bodyMGauge {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a) (ha_half : a ≤ 1 / 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bodyMGauge n (by omega) a)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
  ((contDiffOn_bodyMInvGauge n (by omega) ha).inv
    fun _ hx ↦ (bodyMInvGauge_pos hn5 ha ha_half hx).ne').congr fun x hx ↦ by
      change bodyMGauge n (by omega) a x = (bodyMInvGauge n (by omega) a x)⁻¹
      have hx0 : x ≠ 0 := hx
      rw [bodyMGauge_def, ite_eq_right_iff.mpr (fun h ↦ (hx0 h).elim)]

private lemma opNorm_axisScaleMap_le (n : ℕ) (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ‖(axisScaleMap n hn a ha.ne').toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ a⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le) fun x ↦ ?_
  have h1 : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr ha1
  have hinner_le : (inner ℝ x (axisVec n hn)) ^ 2 ≤ ‖x‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm x (axisVec n hn)
    rw [norm_axisVec, mul_one] at hcs; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hsq : ‖axisScaleMap n hn a ha.ne' x‖ ^ 2 ≤ (a⁻¹ * ‖x‖) ^ 2 := by
    rw [norm_sq_axisScaleMap, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hinner_le (show 0 ≤ a⁻¹ ^ 2 - 1 by nlinarith)]
  exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg x))
    (by simpa [sq] using hsq)

private lemma rpow_neg_mul_le_one {r : ℝ} (hr : 1 ≤ r) {k m : ℕ} (hkm : m ≤ k) :
    r ^ (-((k : ℝ))) * r ^ m ≤ 1 := by
  have hrp : 0 < r := by linarith
  rw [Real.rpow_neg hrp.le, Real.rpow_natCast, inv_mul_le_one₀ (pow_pos hrp k)]
  exact pow_le_pow_right₀ hr hkm

/-- Explicit $O(a^{n-4})$ $C^0, C^1, C^2$ bounds on the perturbation function
`p_a(x) = 2 a^{n-2} ‖axisScaleMap x‖⁻¹` on `S^{n-1}` (`main.tex` line 224). -/
theorem bodyMPerturb_c2_bounds {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a) (ha_half : a ≤ 1 / 2) :
    let hn1 : 1 ≤ n := by omega
    let p : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ 2 * a ^ (n - 2) * ‖axisScaleMap n hn1 a ha.ne' x‖⁻¹
    ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |p x| ≤ 2 * a ^ (n - 2) ∧
      ‖fderiv ℝ p x‖ ≤ 2 * a ^ (n - 3) ∧
      ‖fderiv ℝ (fderiv ℝ p) x‖ ≤ 8 * a ^ (n - 4) := by
  intro hn1 p x hx
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (axisScaleMap n hn1 a ha.ne').toContinuousLinearEquiv.toContinuousLinearMap
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hL_op : ‖L‖ ≤ a⁻¹ := opNorm_axisScaleMap_le n hn1 ha (by linarith)
  have hLx_ge1 : 1 ≤ ‖L x‖ := hx1 ▸ norm_le_norm_axisScaleMap n hn1 ha (by linarith) x
  have hLx_pos : 0 < ‖L x‖ := by linarith
  have hLx_ne : L x ≠ 0 := norm_ne_zero_iff.mp hLx_pos.ne'
  have hp_eqL : p = fun z ↦ 2 * a ^ (n - 2) * ‖L z‖ ^ (-1 : ℝ) :=
    funext fun z ↦ by simp [p, L, Real.rpow_neg_one]
  have h0 : |p x| ≤ 2 * a ^ (n - 2) := by
    rw [abs_of_nonneg (by positivity)]; change 2 * a ^ (n - 2) * ‖L x‖⁻¹ ≤ 2 * a ^ (n - 2)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hLx_ge1)
      (mul_nonneg zero_le_two (pow_nonneg ha.le _))
  have hp_fd_eq : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
      fderiv ℝ p y = (-(2 * a ^ (n - 2)) * ‖L y‖ ^ (-3 : ℝ)) • ((innerSL ℝ (L y)).comp L) := by
    intro y hy
    have hLy : L y ≠ 0 := (axisScaleMap n hn1 a ha.ne').map_ne_zero_iff.mpr hy
    have h1 : HasFDerivAt p
        ((2 * a ^ (n - 2)) • (((-1 : ℝ) * ‖L y‖ ^ (-1 - 2 : ℝ)) • innerSL ℝ (L y)).comp L) y :=
      (((TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hLy).comp y
        L.hasFDerivAt).const_mul (2 * a ^ (n - 2))).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [hp_eqL])
    rw [h1.fderiv]; ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
    rw [show (-1 : ℝ) - 2 = -3 by norm_num]; ring
  have hAx_le : ‖(innerSL ℝ (L x)).comp L‖ ≤ ‖L x‖ * a⁻¹ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [innerSL_apply_norm]; exact mul_le_mul_of_nonneg_left hL_op hLx_pos.le)
  have h1 : ‖fderiv ℝ p x‖ ≤ 2 * a ^ (n - 3) := by
    rw [hp_fd_eq x hx_ne, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (by positivity), abs_of_nonneg (Real.rpow_nonneg hLx_pos.le _)]
    have hpow_mul : ‖L x‖ ^ (-3 : ℝ) * ‖L x‖ ≤ 1 := by
      simpa using rpow_neg_mul_le_one hLx_ge1 (k := 3) (m := 1) (by omega)
    have ha_exp : a ^ (n - 2) * a⁻¹ = a ^ (n - 3) := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, mul_inv_cancel_right₀ ha.ne']
    calc _ ≤ (2 * a ^ (n - 2) * ‖L x‖ ^ (-3 : ℝ)) * (‖L x‖ * a⁻¹) :=
          mul_le_mul_of_nonneg_left hAx_le (by positivity)
      _ = (2 * (a ^ (n - 2) * a⁻¹)) * (‖L x‖ ^ (-3 : ℝ) * ‖L x‖) := by ring
      _ ≤ (2 * (a ^ (n - 2) * a⁻¹)) * 1 := mul_le_mul_of_nonneg_left hpow_mul (by positivity)
      _ = 2 * a ^ (n - 3) := by rw [mul_one, ha_exp]
  have h2 : ‖fderiv ℝ (fderiv ℝ p) x‖ ≤ 8 * a ^ (n - 4) := by
    set cfun : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ -(2 * a ^ (n - 2)) * ‖L y‖ ^ (-3 : ℝ)
    set Afun : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      fun y ↦ (innerSL ℝ (L y)).comp L
    have hev : fderiv ℝ p =ᶠ[𝓝 x] (fun y ↦ cfun y • Afun y) :=
      eventually_of_mem (isOpen_ne.mem_nhds hx_ne) fun y hy ↦ hp_fd_eq y hy
    have hcfun_fd : HasFDerivAt cfun ((6 * a ^ (n - 2) * ‖L x‖ ^ (-5 : ℝ)) • Afun x) x := by
      refine (((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hLx_ne).comp x
        L.hasFDerivAt).const_mul (-(2 * a ^ (n - 2)))).congr_fderiv ?_
      ext v; simp only [Afun, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
      rw [show (-3 : ℝ) - 2 = -5 by norm_num]; ring
    set bilin : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).flip
        L).comp ((innerSL ℝ (E := EuclideanSpace ℝ (Fin n))).comp L)
    have hAfun_fd : HasFDerivAt Afun bilin x :=
      (show Afun = bilin by ext y v; simp [Afun, bilin]) ▸ bilin.hasFDerivAt
    rw [((hcfun_fd.smul hAfun_fd).congr_of_eventuallyEq hev).fderiv]
    have hbilin_le : ‖bilin‖ ≤ a⁻¹ ^ 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦
        ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg _) (norm_nonneg v)) fun w ↦ by
          change |inner ℝ (L v) (L w)| ≤ _
          have hv := (L.le_opNorm v).trans (mul_le_mul_of_nonneg_right hL_op (norm_nonneg v))
          have hw := (L.le_opNorm w).trans (mul_le_mul_of_nonneg_right hL_op (norm_nonneg w))
          calc |inner ℝ (L v) (L w)| ≤ ‖L v‖ * ‖L w‖ := abs_real_inner_le_norm _ _
            _ ≤ (a⁻¹ * ‖v‖) * (a⁻¹ * ‖w‖) := mul_le_mul hv hw (norm_nonneg _) (by positivity)
            _ = a⁻¹ ^ 2 * ‖v‖ * ‖w‖ := by ring
    have ha_exp2 : a ^ (n - 2) * a⁻¹ ^ 2 = a ^ (n - 4) := by
      rw [show n - 2 = (n - 4) + 2 by omega, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ ha.ne', one_pow, mul_one]
    have hLx_neg3 : ‖L x‖ ^ (-3 : ℝ) ≤ 1 := by
      simpa using rpow_neg_mul_le_one hLx_ge1 (k := 3) (m := 0) (by omega)
    have hLx_neg5_sq : ‖L x‖ ^ (-5 : ℝ) * ‖L x‖ ^ 2 ≤ 1 := by
      simpa using rpow_neg_mul_le_one hLx_ge1 (k := 5) (m := 2) (by omega)
    have htermA : ‖cfun x • bilin‖ ≤ 2 * a ^ (n - 4) := by
      rw [norm_smul, Real.norm_eq_abs, show |cfun x| = 2 * a ^ (n - 2) * ‖L x‖ ^ (-3 : ℝ) by
        dsimp [cfun]; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity),
          abs_of_nonneg (Real.rpow_nonneg hLx_pos.le _)]]
      calc _ ≤ (2 * a ^ (n - 2) * 1) * a⁻¹ ^ 2 := mul_le_mul
            (mul_le_mul_of_nonneg_left hLx_neg3 (by positivity)) hbilin_le (norm_nonneg _)
            (by positivity)
        _ = 2 * a ^ (n - 4) := by rw [mul_one, mul_assoc, ha_exp2]
    have htermB : ‖((6 * a ^ (n - 2) * ‖L x‖ ^ (-5 : ℝ)) • Afun x).smulRight (Afun x)‖ ≤
        6 * a ^ (n - 4) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      calc _ ≤ (6 * a ^ (n - 2) * ‖L x‖ ^ (-5 : ℝ) * (‖L x‖ * a⁻¹)) * (‖L x‖ * a⁻¹) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hAx_le (by positivity)) hAx_le
              (norm_nonneg _) (by positivity)
        _ = (6 * (a ^ (n - 2) * a⁻¹ ^ 2)) * (‖L x‖ ^ (-5 : ℝ) * ‖L x‖ ^ 2) := by ring
        _ ≤ (6 * (a ^ (n - 2) * a⁻¹ ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hLx_neg5_sq (by positivity)
        _ = 6 * a ^ (n - 4) := by rw [mul_one, ha_exp2]
    exact (norm_add_le _ _).trans (by linarith)
  exact ⟨h0, h1, h2⟩

private lemma bodyMGauge_hess_bound {n : ℕ} {a qx : ℝ} (hq_pos : 0 < qx)
    (ha4_nn : 0 ≤ a ^ (n - 4)) (hq_inv2_le : (qx ^ 2)⁻¹ ≤ 16 / 9)
    (hq_inv2_sub1 : |(qx ^ 2)⁻¹ - 1| ≤ 8 * a ^ (n - 4))
    (hq3_diff : |2 / qx ^ 3 - 2| ≤ 40 * a ^ (n - 4))
    {A0 B2 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {u0 u1 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hA0_le : ‖A0‖ ≤ 4) (hu0_norm : ‖u0‖ = 1) (hu1_sub_u0 : ‖u1 - u0‖ ≤ 2 * a ^ (n - 4))
    (hu1_le : ‖u1‖ ≤ 2) (hB2_le : ‖B2‖ ≤ 8 * a ^ (n - 4)) :
    ‖(-(qx ^ 2)⁻¹) • (A0 - B2) + ((2 / qx ^ 3) • u1).smulRight u1 -
      (-A0 + ((2 : ℝ) • u0).smulRight u0)‖ ≤ 256 * a ^ (n - 4) := by
  have hB0_C0 : ‖(-(qx ^ 2)⁻¹) • (A0 - B2) - (-A0)‖ ≤ 48 * a ^ (n - 4) := by
    rw [show (-(qx ^ 2)⁻¹) • (A0 - B2) - (-A0) =
        (-((qx ^ 2)⁻¹ - 1)) • A0 + (qx ^ 2)⁻¹ • B2 by
      ext v w; simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring]
    have hT1 : ‖(-((qx ^ 2)⁻¹ - 1)) • A0‖ ≤ 32 * a ^ (n - 4) := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
      exact (mul_le_mul hq_inv2_sub1 hA0_le (norm_nonneg _) (by positivity)).trans (by linarith)
    have hT2 : ‖(qx ^ 2)⁻¹ • B2‖ ≤ 16 * a ^ (n - 4) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hq_pos))]
      exact (mul_le_mul hq_inv2_le hB2_le (norm_nonneg _) (by norm_num)).trans (by linarith)
    exact (norm_add_le _ _).trans (by linarith)
  have hB1_C1 :
      ‖((2 / qx ^ 3) • u1).smulRight u1 - ((2 : ℝ) • u0).smulRight u0‖ ≤ 172 * a ^ (n - 4) := by
    rw [show ((2 / qx ^ 3) • u1).smulRight u1 - ((2 : ℝ) • u0).smulRight u0 =
        ((2 / qx ^ 3 - 2) • u1).smulRight u1 +
          (((2 : ℝ) • (u1 - u0)).smulRight u1 + ((2 : ℝ) • u0).smulRight (u1 - u0)) by
      ext v w; simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul]; ring]
    have hT3 : ‖((2 / qx ^ 3 - 2) • u1).smulRight u1‖ ≤ 160 * a ^ (n - 4) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (mul_le_mul hq3_diff hu1_le (norm_nonneg _) (by positivity))
        hu1_le (norm_nonneg _) (by positivity)).trans (by linarith)
    have hT4 : ‖((2 : ℝ) • (u1 - u0)).smulRight u1‖ ≤ 8 * a ^ (n - 4) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (mul_le_mul (show 2 * ‖u1 - u0‖ ≤ 4 * a ^ (n - 4) by linarith) hu1_le
        (norm_nonneg _) (by positivity)).trans (by linarith)
    have hT5 : ‖((2 : ℝ) • u0).smulRight (u1 - u0)‖ ≤ 4 * a ^ (n - 4) := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), hu0_norm, mul_one]; linarith
    exact (norm_add_le _ _).trans ((add_le_add hT3 ((norm_add_le _ _).trans
      (add_le_add hT4 hT5))).trans (by linarith))
  rw [show ((-(qx ^ 2)⁻¹) • (A0 - B2) + ((2 / qx ^ 3) • u1).smulRight u1) -
      (-A0 + ((2 : ℝ) • u0).smulRight u0) =
      ((-(qx ^ 2)⁻¹) • (A0 - B2) - (-A0)) +
        (((2 / qx ^ 3) • u1).smulRight u1 - ((2 : ℝ) • u0).smulRight u0) by abel]
  exact (norm_add_le _ _).trans (by linarith)

private lemma hasFDerivAt_norm_inv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {y : F} (hy : y ≠ 0) :
    HasFDerivAt (fun z : F ↦ ‖z‖⁻¹) ((-(‖y‖ ^ (-3 : ℝ))) • innerSL ℝ y) y := by
  have h := TauCeti.hasFDerivAt_norm_rpow_of_ne (-1 : ℝ) hy
  rw [show (fun z : F ↦ ‖z‖ ^ (-1 : ℝ)) = fun z ↦ ‖z‖⁻¹ from
    funext fun z ↦ Real.rpow_neg_one ‖z‖] at h
  refine h.congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; rw [show (-1 : ℝ) - 2 = -3 by norm_num]; ring

private lemma innerLin_fderiv_norm_unit {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {x : F} (hx1 : ‖x‖ = 1) :
    let innerLin : F →L[ℝ] F →L[ℝ] ℝ :=
      (innerSL ℝ (E := F)).toLinearMap.toContinuousLinearMap
    fderiv ℝ (fderiv ℝ (fun z : F ↦ ‖z‖⁻¹)) x =
      -innerLin + ((3 : ℝ) • innerSL ℝ x).smulRight (innerSL ℝ x) ∧
    fderiv ℝ (fderiv ℝ (norm : F → ℝ)) x = innerLin - (innerSL ℝ x).smulRight (innerSL ℝ x) ∧
    ‖-innerLin‖ ≤ 1 := by
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  set innerLin : F →L[ℝ] F →L[ℝ] ℝ := (innerSL ℝ (E := F)).toLinearMap.toContinuousLinearMap
  have hinnerLin_app : ∀ u w : F, innerLin u w = inner ℝ u w := fun _ _ ↦ rfl
  have hinv2 : fderiv ℝ (fderiv ℝ (fun z : F ↦ ‖z‖⁻¹)) x =
      -innerLin + ((3 : ℝ) • innerSL ℝ x).smulRight (innerSL ℝ x) := by
    have hev : fderiv ℝ (fun z ↦ ‖z‖⁻¹) =ᶠ[𝓝 x] (fun y ↦ (-(‖y‖ ^ (-3 : ℝ))) • innerLin y) :=
      eventually_of_mem (isOpen_ne.mem_nhds hx_ne) fun y hy ↦ (hasFDerivAt_norm_inv hy).fderiv
    have hc : HasFDerivAt (fun y : F ↦ -(‖y‖ ^ (-3 : ℝ))) ((3 : ℝ) • innerSL ℝ x) x := by
      refine ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hx_ne).neg).congr_fderiv ?_
      ext v; simp only [neg_apply, smul_apply, smul_eq_mul, hx1, Real.one_rpow]; ring
    rw [((hc.smul innerLin.hasFDerivAt).congr_of_eventuallyEq hev).fderiv]
    ext v w; simp only [add_apply, neg_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, hinnerLin_app, innerSL_apply_apply, hx1, Real.one_rpow]; ring
  have hnorm2 : fderiv ℝ (fderiv ℝ (norm : F → ℝ)) x =
      innerLin - (innerSL ℝ x).smulRight (innerSL ℝ x) := by
    have hev : fderiv ℝ (norm : F → ℝ) =ᶠ[𝓝 x] (fun y ↦ ‖y‖⁻¹ • innerLin y) :=
      eventually_of_mem (isOpen_ne.mem_nhds hx_ne) fun y hy ↦
        (TauCeti.hasFDerivAt_norm_of_ne hy).fderiv
    have hc : HasFDerivAt (fun y : F ↦ ‖y‖⁻¹) (-(innerSL ℝ x)) x := by
      simpa [hx1] using hasFDerivAt_norm_inv hx_ne
    rw [((hc.smul innerLin.hasFDerivAt).congr_of_eventuallyEq hev).fderiv]
    ext v w; simp only [add_apply, sub_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, hinnerLin_app, innerSL_apply_apply, hx1, inv_one]; ring
  have hlin_le : ‖-innerLin‖ ≤ 1 := by
    rw [norm_neg]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      ContinuousLinearMap.opNorm_le_bound _ (by simpa only [one_mul] using norm_nonneg v) fun w ↦ ?_
    change |inner ℝ v w| ≤ 1 * ‖v‖ * ‖w‖; rw [one_mul]; exact abs_real_inner_le_norm v w
  exact ⟨hinv2, hnorm2, hlin_le⟩

private lemma bodyMGauge_c2_bound_step {n : ℕ} {a qx px : ℝ} (ha : 0 < a)
    (hq_pos : 0 < qx) (hq_ge : (3 / 4 : ℝ) ≤ qx) (hq_eq : qx = 1 - px)
    (hp0' : |px| ≤ 2 * a ^ (n - 4)) (hp_qtr : |px| ≤ 1 / 4) :
    (qx ^ 2)⁻¹ ≤ 16 / 9 ∧ |(qx ^ 2)⁻¹ - 1| ≤ 8 * a ^ (n - 4) ∧
      |2 / qx ^ 3 - 2| ≤ 40 * a ^ (n - 4) := by
  have ha4_nn : 0 ≤ a ^ (n - 4) := pow_nonneg ha.le _
  have hq_le : qx ≤ 5 / 4 := by linarith [(abs_le.mp hp_qtr).1]
  have hq_inv_le : qx⁻¹ ≤ 4 / 3 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hq_ge; norm_num at this; exact this
  have hq_inv2_le : (qx ^ 2)⁻¹ ≤ 16 / 9 := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hq_pos.le) hq_inv_le 2).trans (by norm_num)
  have hq_inv2_sub1 : |(qx ^ 2)⁻¹ - 1| ≤ 8 * a ^ (n - 4) := by
    rw [show (qx ^ 2)⁻¹ - 1 = (px * (2 - px)) / qx ^ 2 by
          field_simp [hq_pos.ne']; nlinarith [hq_eq],
      abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hq_pos)]
    have h2mp : |2 - px| ≤ 9 / 4 := by
      have := abs_le.mp hp_qtr; rw [abs_le]; constructor <;> linarith
    linarith [div_le_div₀ (by positivity) (mul_le_mul hp0' h2mp (abs_nonneg _) (by positivity))
      (by norm_num : (0 : ℝ) < 9 / 16) (by nlinarith : (9 / 16 : ℝ) ≤ qx ^ 2),
      show (2 * a ^ (n - 4)) * (9 / 4 : ℝ) / (9 / 16 : ℝ) = 8 * a ^ (n - 4) by ring]
  have hq3_diff : |2 / qx ^ 3 - 2| ≤ 40 * a ^ (n - 4) := by
    rw [show 2 / qx ^ 3 - 2 = (2 * px * (1 + qx + qx ^ 2)) / qx ^ 3 by
      field_simp [hq_pos.ne']; nlinarith [hq_eq],
      abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (pow_pos hq_pos 3)]
    have hquad : |1 + qx + qx ^ 2| ≤ 4 := by rw [abs_of_nonneg (by positivity)]; nlinarith
    have hnum : 2 * |px| * |1 + qx + qx ^ 2| ≤ 16 * a ^ (n - 4) := by
      nlinarith [abs_nonneg (1 + qx + qx ^ 2)]
    have hdiv := div_le_div₀ (by positivity) hnum (by norm_num : (0 : ℝ) < 27 / 64)
      (by nlinarith [sq_nonneg qx] : (27 / 64 : ℝ) ≤ qx ^ 3)
    have hconst : (16 * a ^ (n - 4)) / (27 / 64 : ℝ) = (1024 / 27 : ℝ) * a ^ (n - 4) := by ring
    linarith
  exact ⟨hq_inv2_le, hq_inv2_sub1, hq3_diff⟩

/-- $C^2$ closeness of `bodyMGauge` to the Euclidean norm on `S^{n-1}` as `a → 0⁺`. -/
private lemma bodyMGauge_c2_close_norm {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a)
    (ha_half : a ≤ 1 / 2) :
    let hn1 : 1 ≤ n := by omega
    ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |bodyMGauge n hn1 a x - ‖x‖| ≤ 256 * a ^ (n - 4) ∧
      ‖fderiv ℝ (bodyMGauge n hn1 a) x - fderiv ℝ (norm : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤
        256 * a ^ (n - 4) ∧
      ‖fderiv ℝ (fderiv ℝ (bodyMGauge n hn1 a)) x -
        fderiv ℝ (fderiv ℝ (norm : EuclideanSpace ℝ (Fin n) → ℝ)) x‖ ≤ 256 * a ^ (n - 4) := by
  intro hn1 x hx
  set p : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ 2 * a ^ (n - 2) * ‖axisScaleMap n hn1 a ha.ne' y‖⁻¹
  set q : EuclideanSpace ℝ (Fin n) → ℝ := bodyMInvGauge n hn1 a
  set g : EuclideanSpace ℝ (Fin n) → ℝ := bodyMGauge n hn1 a
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  obtain ⟨hp0, hp1, hp2⟩ := bodyMPerturb_c2_bounds hn5 ha ha_half x hx
  have ha4_nn : 0 ≤ a ^ (n - 4) := pow_nonneg ha.le _
  have hp0' : |p x| ≤ 2 * a ^ (n - 4) := hp0.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ha.le (by linarith) (by omega)) zero_le_two)
  have hp1' : ‖fderiv ℝ p x‖ ≤ 2 * a ^ (n - 4) := hp1.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ha.le (by linarith) (by omega)) zero_le_two)
  have hq_ge : (3 / 4 : ℝ) ≤ q x := by
    have := bodyMInvGauge_ge_three_fourths hn5 ha ha_half hx_ne; rwa [hx1, inv_one, mul_one] at this
  have hq_pos : 0 < q x := by linarith
  have hq_eq : q x = 1 - p x := by
    dsimp [q, p]; rw [bodyMInvGauge_eq_sub_axisScale n hn1 ha hx_ne, hx1, inv_one]
  have hp_qtr : |p x| ≤ 1 / 4 := hp0.trans (by
    have h1 : a ^ (n - 2) ≤ (1 / 2 : ℝ) ^ 3 := (pow_le_pow_left₀ ha.le ha_half (n - 2)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
    linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num])
  obtain ⟨hq_inv2_le, hq_inv2_sub1, hq3_diff⟩ :=
    bodyMGauge_c2_bound_step ha hq_pos hq_ge hq_eq hp0' hp_qtr
  have h0 : |g x - ‖x‖| ≤ 256 * a ^ (n - 4) := by
    rw [show g x = (q x)⁻¹ from by
      rw [show g x = bodyMGauge n hn1 a x from rfl, bodyMGauge_def,
        ite_eq_right_iff.mpr (fun h ↦ (hx_ne h).elim)],
      hx1, show (q x)⁻¹ - 1 = p x / q x by field_simp [hq_pos.ne']; linarith [hq_eq],
      abs_div, abs_of_pos hq_pos]
    linarith [div_le_div₀ (by positivity) hp0' (by norm_num : (0 : ℝ) < 3 / 4) hq_ge]
  have hnorm_fd1 : fderiv ℝ (norm : EuclideanSpace ℝ (Fin n) → ℝ) x = innerSL ℝ x := by
    simpa [hx1] using (TauCeti.hasFDerivAt_norm_of_ne hx_ne).fderiv
  have hinv_fd1_x : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖⁻¹) x = -(innerSL ℝ x) := by
    rw [(hasFDerivAt_norm_inv hx_ne).fderiv]; simp [hx1]
  obtain ⟨hinv_fd2_x, hnorm_fd2_x, hinnerLin_neg_le⟩ := innerLin_fderiv_norm_unit hx1
  have hq_loc : q =ᶠ[𝓝 x] (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ - p y) :=
    eventually_of_mem (isOpen_ne.mem_nhds hx_ne) fun y hy ↦
      bodyMInvGauge_eq_sub_axisScale n hn1 ha hy
  have hnorm_c2 : ContDiffOn ℝ 2 (norm : EuclideanSpace ℝ (Fin n) → ℝ) ({0}ᶜ) :=
    fun _ hy ↦ (contDiffAt_norm ℝ hy).contDiffWithinAt
  have hp_c2 : ContDiffOn ℝ 2 p ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
    set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (axisScaleMap n hn1 a ha.ne').toContinuousLinearEquiv.toContinuousLinearMap
    exact contDiffOn_const.mul ((hnorm_c2.comp L.contDiff.contDiffOn fun y hy ↦
      (axisScaleMap n hn1 a ha.ne').map_ne_zero_iff.mpr hy).inv fun y hy ↦
      norm_ne_zero_iff.mpr ((axisScaleMap n hn1 a ha.ne').map_ne_zero_iff.mpr hy))
  have hinv_c2 : ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹) ({0}ᶜ) :=
    hnorm_c2.inv fun _ hy ↦ norm_ne_zero_iff.mpr hy
  have hq_fd1_loc : fderiv ℝ q =ᶠ[𝓝 x]
      (fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖⁻¹) y - fderiv ℝ p y) := by
    filter_upwards [hq_loc.fderiv (𝕜 := ℝ), isOpen_ne.mem_nhds hx_ne] with y hfd hy
    exact hfd.trans (fderiv_sub
      ((hinv_c2.contDiffAt (isOpen_ne.mem_nhds hy)).differentiableAt (by norm_num))
      ((hp_c2.contDiffAt (isOpen_ne.mem_nhds hy)).differentiableAt (by norm_num)))
  have hq_fd1_x : fderiv ℝ q x = -(innerSL ℝ x) - fderiv ℝ p x := by
    rw [hq_fd1_loc.self_of_nhds]; dsimp only; rw [hinv_fd1_x]
  have hq_fd2_x : fderiv ℝ (fderiv ℝ q) x =
      fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖⁻¹)) x -
        fderiv ℝ (fderiv ℝ p) x := by
    rw [hq_fd1_loc.fderiv_eq]
    exact fderiv_sub
      (((hinv_c2.contDiffAt (isOpen_ne.mem_nhds hx_ne)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero)
      (((hp_c2.contDiffAt (isOpen_ne.mem_nhds hx_ne)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero)
  have hq_c2 : ContDiffOn ℝ 2 q ({0}ᶜ) := (contDiffOn_bodyMInvGauge n hn1 ha).of_le (by simp)
  have hg_fd1_loc : fderiv ℝ g =ᶠ[𝓝 x] (fun y ↦ (-(q y ^ 2)⁻¹) • fderiv ℝ q y) := by
    filter_upwards [isOpen_ne.mem_nhds hx_ne] with y hy
    have hloc_y : g =ᶠ[𝓝 y] (fun z ↦ (q z)⁻¹) :=
      eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz ↦ by
        rw [show g z = bodyMGauge n hn1 a z from rfl, bodyMGauge_def,
          ite_eq_right_iff.mpr (fun h ↦ (hz h).elim)]
    exact hloc_y.fderiv_eq.trans ((hasDerivAt_inv
      (bodyMInvGauge_pos hn5 ha ha_half hy).ne').comp_hasFDerivAt y
      ((hq_c2.contDiffAt (isOpen_ne.mem_nhds hy)).differentiableAt
        (by norm_num)).hasFDerivAt).fderiv
  have h1 : ‖fderiv ℝ g x - fderiv ℝ (norm : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤
      256 * a ^ (n - 4) := by
    rw [hg_fd1_loc.self_of_nhds]; dsimp only; rw [hq_fd1_x, hnorm_fd1]
    rw [show (-(q x ^ 2)⁻¹) • (-(innerSL ℝ x) - fderiv ℝ p x) - innerSL ℝ x =
        ((q x ^ 2)⁻¹ - 1) • innerSL ℝ x + (q x ^ 2)⁻¹ • fderiv ℝ p x by
      ext v; simp only [add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]; ring]
    have hA : ‖((q x ^ 2)⁻¹ - 1) • innerSL ℝ x‖ ≤ 8 * a ^ (n - 4) := by
      rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, hx1, mul_one]; exact hq_inv2_sub1
    have hB : ‖(q x ^ 2)⁻¹ • fderiv ℝ p x‖ ≤ 4 * a ^ (n - 4) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hq_pos))]
      exact (mul_le_mul hq_inv2_le hp1' (norm_nonneg _) (by norm_num)).trans (by linarith)
    exact (norm_add_le _ _).trans (by linarith)
  have h2 : ‖fderiv ℝ (fderiv ℝ g) x -
      fderiv ℝ (fderiv ℝ (norm : EuclideanSpace ℝ (Fin n) → ℝ)) x‖ ≤ 256 * a ^ (n - 4) := by
    have hc_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ -(q y ^ 2)⁻¹)
        ((2 / q x ^ 3) • fderiv ℝ q x) x := by
      have hderiv : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) (2 / q x ^ 3) (q x) := by
        have h1d : HasDerivAt (fun t : ℝ ↦ -(t ^ (-2 : ℝ)))
            (-((-2 : ℝ) * q x ^ (-3 : ℝ))) (q x) :=
          ((hasDerivAt_id (q x)).rpow_const (Or.inl hq_pos.ne')
            (p := (-2 : ℝ))).neg.congr_deriv (by norm_num)
        have heq_f : (fun t : ℝ ↦ -(t ^ (-2 : ℝ))) =ᶠ[𝓝 (q x)] (fun t : ℝ ↦ -(t ^ 2)⁻¹) :=
          eventually_of_mem (isOpen_Ioi.mem_nhds hq_pos) fun t ht ↦ by
            dsimp only
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
        refine (h1d.congr_of_eventuallyEq heq_f.symm).congr_deriv ?_
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq_pos.le,
          Real.rpow_natCast]; ring
      exact hderiv.comp_hasFDerivAt x
        ((hq_c2.contDiffAt (isOpen_ne.mem_nhds hx_ne)).differentiableAt (by norm_num)).hasFDerivAt
    have hg_fd2_x : fderiv ℝ (fderiv ℝ g) x =
        (-(q x ^ 2)⁻¹) • fderiv ℝ (fderiv ℝ q) x +
          ((2 / q x ^ 3) • fderiv ℝ q x).smulRight (fderiv ℝ q x) :=
      ((hc_fd.smul (((hq_c2.contDiffAt (isOpen_ne.mem_nhds hx_ne)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
        hg_fd1_loc).fderiv
    have hbase_eq : fderiv ℝ (fderiv ℝ (norm : EuclideanSpace ℝ (Fin n) → ℝ)) x =
        -(fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖⁻¹)) x) +
          ((2 : ℝ) • (-(innerSL ℝ x))).smulRight (-(innerSL ℝ x)) := by
      rw [hnorm_fd2_x, hinv_fd2_x]
      ext v w; simp only [add_apply, sub_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul]; ring
    have hA0_le : ‖fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖⁻¹)) x‖ ≤ 4 := by
      rw [hinv_fd2_x]
      have h2' : ‖((3 : ℝ) • innerSL ℝ x).smulRight (innerSL ℝ x)‖ = 3 := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 3), innerSL_apply_norm, hx1]; norm_num
      exact (norm_add_le _ _).trans (by linarith)
    have hu0_norm : ‖-(innerSL ℝ x)‖ = 1 := by rw [norm_neg, innerSL_apply_norm, hx1]
    have hu1_sub_u0 : ‖fderiv ℝ q x - -(innerSL ℝ x)‖ ≤ 2 * a ^ (n - 4) := by
      rw [show fderiv ℝ q x - -(innerSL ℝ x) = -(fderiv ℝ p x) by rw [hq_fd1_x]; abel, norm_neg]
      exact hp1'
    have hu1_le : ‖fderiv ℝ q x‖ ≤ 2 := by
      have ha_pow_le : a ^ (n - 4) ≤ 1 / 2 :=
        (pow_le_pow_left₀ ha.le ha_half (n - 4)).trans
          (by simpa only [pow_one] using
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (show 1 ≤ n - 4 by omega))
      have htri : ‖(fderiv ℝ q x - -(innerSL ℝ x)) + -(innerSL ℝ x)‖ ≤
          ‖fderiv ℝ q x - -(innerSL ℝ x)‖ + ‖-(innerSL ℝ x)‖ := norm_add_le _ _
      rw [sub_add_cancel] at htri; linarith
    rw [hg_fd2_x, hbase_eq, hq_fd2_x]
    exact bodyMGauge_hess_bound hq_pos ha4_nn hq_inv2_le hq_inv2_sub1 hq3_diff
      hA0_le hu0_norm hu1_sub_u0 hu1_le hp2
  exact ⟨h0, h1, h2⟩

/-- Constructs the canonical `ConvexBody (EuclideanSpace ℝ (Fin n))` for `M_a` whenever
`bodyMGauge` has coercive half-squared Hessian. -/
noncomputable def bodyMConvexBody {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a) (ha_half : a ≤ 1 / 2)
    {c : ℝ} (hcoerc : HasCoerciveHalfSqHessian (bodyMGauge n (by omega) a) c) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  convexBody_of_coerciveHalfSqHessian
    (fun {t} ht _ hx ↦ bodyMGauge_smul_pos n (by omega) ha ht hx)
    (fun _ hx ↦ bodyMGauge_pos hn5 ha ha_half hx) (bodyMGauge_zero n (by omega) a) hcoerc

/-- Coercion of `bodyMConvexBody` to a set is `bodyMSet`. -/
@[simp]
theorem coe_bodyMConvexBody {n : ℕ} (hn5 : 5 ≤ n) {a : ℝ} (ha : 0 < a) (ha_half : a ≤ 1 / 2)
    {c : ℝ} (hcoerc : HasCoerciveHalfSqHessian (bodyMGauge n (by omega) a) c) :
    ((bodyMConvexBody hn5 ha ha_half hcoerc : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = bodyMSet n (by omega) a :=
  coe_convexBody_of_coerciveHalfSqHessian
    (fun {t} ht _ hx ↦ bodyMGauge_smul_pos n (by omega) ha ht hx)
    (fun _ hx ↦ bodyMGauge_pos hn5 ha ha_half hx) (bodyMGauge_zero n (by omega) a) hcoerc

/-- **Lemma 4 (`\label{M_strictly_convex}`, `main.tex` lines 220–225).** -/
theorem exists_bodyM_convex_strictlyPositiveCurvature {n : ℕ} (hn5 : 5 ≤ n) :
    let hn1 : 1 ≤ n := by omega
    ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ 1 / 2 ∧ ∀ a ∈ Ioo (0 : ℝ) a₀,
      HasCoerciveHalfSqHessian (bodyMGauge n hn1 a) (1 / 2) ∧
      Convex ℝ (bodyMSet n hn1 a) ∧
      IsCompact (bodyMSet n hn1 a) ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (bodyMSet n hn1 a) ∧
      (∀ x ∈ bodyMSet n hn1 a, -x ∈ bodyMSet n hn1 a) ∧
      (∀ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        T (axisVec n hn1) = axisVec n hn1 → ∀ x ∈ bodyMSet n hn1 a, T x ∈ bodyMSet n hn1 a) ∧
      gauge (bodyMSet n hn1 a) = bodyMGauge n hn1 a ∧
      (∀ x ≠ 0, Convex.radialFun (bodyMSet n hn1 a) x = bodyMInvGauge n hn1 a x) ∧
      HasStrictlyPositiveCurvature (bodyMSet n hn1 a) := by
  intro hn1
  obtain ⟨δ, hδ_pos, hδ_coerc⟩ :=
    exists_coerciveHalfSqHessian_of_c2_close
      (hasCoerciveHalfSqHessian_norm (E := EuclideanSpace ℝ (Fin n)))
  set a₀ : ℝ := min (1 / 2) (δ / 256)
  refine ⟨a₀, lt_min (by norm_num) (div_pos hδ_pos (by norm_num)), min_le_left _ _,
    fun a ⟨ha_pos, ha_lt⟩ ↦ ?_⟩
  have ha_half : a ≤ 1 / 2 := le_trans ha_lt.le (min_le_left _ _)
  have ha_small : 256 * a ^ (n - 4) ≤ δ := by
    have hpow : a ^ (n - 4) ≤ a := by
      simpa using pow_le_pow_of_le_one ha_pos.le (by linarith) (show 1 ≤ n - 4 by omega)
    have ha_le_δ : a ≤ δ / 256 := le_trans ha_lt.le (min_le_right _ _)
    linarith
  have hcoerc : HasCoerciveHalfSqHessian (bodyMGauge n hn1 a) (1 / 2) := by
    simpa only [one_div] using hδ_coerc (bodyMGauge n hn1 a)
      ((contDiffOn_bodyMGauge hn5 ha_pos ha_half).of_le (by simp)) fun x hx ↦ by
        obtain ⟨h0, h1, h2⟩ := bodyMGauge_c2_close_norm hn5 ha_pos ha_half x hx
        exact ⟨h0.trans ha_small, h1.trans ha_small, h2.trans ha_small⟩
  obtain ⟨_, hcoerc_c2, _⟩ := (hasCoerciveHalfSqHessian_def (bodyMGauge n hn1 a) (1 / 2)).mp hcoerc
  have hhom : ∀ {t : ℝ}, 0 < t → ∀ x ≠ 0, bodyMGauge n hn1 a (t • x) = t * bodyMGauge n hn1 a x :=
    fun {t} ht _ hx ↦ bodyMGauge_smul_pos n hn1 ha_pos ht hx
  have hpos : ∀ x ≠ 0, 0 < bodyMGauge n hn1 a x := fun _ hx ↦ bodyMGauge_pos hn5 ha_pos ha_half hx
  have hzero : bodyMGauge n hn1 a 0 = 0 := bodyMGauge_zero n hn1 a
  let K := bodyMConvexBody hn5 ha_pos ha_half hcoerc
  have hK_coe : (K : Set (EuclideanSpace ℝ (Fin n))) = bodyMSet n hn1 a :=
    coe_bodyMConvexBody hn5 ha_pos ha_half hcoerc
  refine ⟨hcoerc, hK_coe ▸ K.convex, hK_coe ▸ K.isCompact,
    zero_mem_interior_sublevel_of_homog_one hhom hpos hzero hcoerc_c2.continuousOn,
    fun x hx ↦ by change bodyMGauge n hn1 a (-x) ≤ 1; rw [bodyMGauge_neg]; exact hx,
    fun T hT x hx ↦ by
      change bodyMGauge n hn1 a (T x) ≤ 1; rw [bodyMGauge_rot_inv n hn1 a T hT]; exact hx,
    gauge_sublevel_eq hhom hpos hzero, fun x hx ↦ ?_,
    hasStrictlyPositiveCurvature_of_coerciveHalfSqHessian hhom hpos hzero hcoerc⟩
  rw [bodyMSet_def, radialFun_sublevel_eq_inv hhom hpos hzero hx, bodyMGauge_def,
    ite_eq_right_iff.mpr (fun h ↦ (hx h).elim), inv_inv]

end AuxiliaryBodyM

end

end Papers.arxiv_2404_15188
