module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Héctor A. Chang-Lara, "A Visual Approach to
   the Regularity Theory for Fully Nonlinear Elliptic Equations", arXiv:2401.14638 (v2),
   https://arxiv.org/abs/2401.14638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2401_14638.Defs
public import Papers.arxiv_2401_14638.Aleksandrov
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Barrier Localization and Localized Measure Estimates

This module formalizes Lemma 3.9 (`lem:loc`: `localization_estimate`,
`localization_estimate_large_grad`, `localization_estimate_pucci`) and Corollary 3.10
(`cor:mest`: `localized_measure_estimate`, `localized_measure_estimate_pucci`) of Héctor A.
Chang-Lara, *A Visual Approach to the Regularity Theory for Fully Nonlinear Elliptic Equations*
(`arXiv:2401.14638v2`), building on `Aleksandrov.lean`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix Topology Pointwise
open MeasureTheory Metric Set TauCeti.PDE

/-- Standard unit vector `e₀` in `EuclideanSpace ℝ (Fin n)` when `n ≠ 0`. -/
private noncomputable def stdE0 {n : ℕ} [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (0 : Fin n) (1 : ℝ)

private lemma norm_stdE0 {n : ℕ} [NeZero n] : ‖(stdE0 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [stdE0]

/-! ### Lemma 3.9 and Corollary 3.10: Barrier Localization and Localized Measure Estimate -/

section Localization

variable {n : ℕ}

/-- Smooth radial barrier profile `ψ(z) = c * ((‖z‖^2)^{-α/2} - r₁^{-α})` away from `0`. -/
private noncomputable def radialBarrier (c α r₁ : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  c * ((‖z‖ ^ 2) ^ (-(α / 2)) - r₁ ^ (-α))

/-- Value of `radialBarrier` in terms of `‖z‖ ^ (-α)` for `z ≠ 0`. -/
private lemma radialBarrier_eq_rpow {c α r₁ : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    radialBarrier c α r₁ z = c * (‖z‖ ^ (-α) - r₁ ^ (-α)) := by
  simp only [radialBarrier]
  congr 2
  rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]
  congr 1; ring

/-- `radialBarrier` is `C^2` away from the origin. -/
private lemma contDiffAt_radialBarrier {c α r₁ : ℝ} {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    ContDiffAt ℝ 2 (radialBarrier c α r₁) z := by
  have hnsq_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have h1 : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) => (‖w‖ ^ 2) ^ (-(α / 2))) z :=
    ((contDiff_id.norm_sq ℝ).contDiffAt.of_le le_top).rpow_const_of_ne hnsq_ne
  exact contDiffAt_const.mul (h1.sub contDiffAt_const)

/-- Explicit gradient of `radialBarrier` away from the origin. -/
private lemma hasGradientAt_radialBarrier {c α r₁ : ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ≠ 0) :
    HasGradientAt (radialBarrier c α r₁)
      ((-c * α * (‖z‖ ^ 2) ^ (-(α / 2) - 1)) • z) z := by
  have hnsq_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have hnsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z := by
    convert (hasFDerivAt_id z).norm_sq using 1
    · rfl
    · rw [← Nat.cast_smul_eq_nsmul ℝ 2]; norm_num
  have hrpow : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => (‖w‖ ^ 2) ^ (-(α / 2)))
      ((-(α / 2) * (‖z‖ ^ 2) ^ (-(α / 2) - 1)) • ((2 : ℝ) • innerSL ℝ z)) z :=
    hnsq.rpow_const (Or.inl hnsq_ne)
  have hfull := (hrpow.sub_const (r₁ ^ (-α))).const_mul c
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => c * ((‖w‖ ^ 2) ^ (-(α / 2)) - r₁ ^ (-α)))
    _ z
  convert hfull using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  ring

/-- Explicit Hessian matrix of `radialBarrier` away from the origin. -/
private lemma hessianMatrix_radialBarrier {c α r₁ : ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ≠ 0) (i j : Fin n) :
    hessianMatrix (radialBarrier c α r₁) z i j =
      c * α * (‖z‖ ^ 2) ^ (-(α / 2) - 1) *
        ((α + 2) * ((‖z‖ ^ 2)⁻¹ * z.ofLp i * z.ofLp j) - if i = j then 1 else 0) := by
  have hnsq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hz)
  have hev : fderiv ℝ (radialBarrier c α r₁) =ᶠ[𝓝 z]
      fun w => (-c * α * (‖w‖ ^ 2) ^ (-(α / 2) - 1)) • innerSL ℝ w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [(hasGradientAt_radialBarrier hw).hasFDerivAt.fderiv]
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  have hnsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z := by
    convert (hasFDerivAt_id z).norm_sq using 1
    · rfl
    · rw [← Nat.cast_smul_eq_nsmul ℝ 2]; norm_num
  have hs : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => -c * α * (‖w‖ ^ 2) ^ (-(α / 2) - 1))
      ((-c * α) • (((-(α / 2) - 1) * (‖z‖ ^ 2) ^ (-(α / 2) - 1 - 1)) •
        ((2 : ℝ) • innerSL ℝ z))) z :=
    (hnsq.rpow_const (Or.inl hnsq_pos.ne')).const_mul (-c * α)
  have hdual : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => innerSL ℝ w)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap z :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.hasFDerivAt
  have h2 := hs.smul hdual
  change HasFDerivAt (fun w => (-c * α * (‖w‖ ^ 2) ^ (-(α / 2) - 1)) • innerSL ℝ w) _ z at h2
  rw [hessianMatrix_apply, hev.fderiv_eq, h2.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toLinearEquiv, InnerProductSpace.toDual_apply_apply,
    innerSL_apply_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
    RCLike.conj_to_real, one_mul]
  have hpow : (‖z‖ ^ 2) ^ (-(α / 2) - 1 - 1) = (‖z‖ ^ 2) ^ (-(α / 2) - 1) * (‖z‖ ^ 2)⁻¹ := by
    rw [Real.rpow_sub hnsq_pos, Real.rpow_one, div_eq_mul_inv]
  rw [hpow]
  by_cases hij : i = j
  · subst hij
    have hs1 : (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1 := by simp
    rw [hs1]
    simp only [↓reduceIte]
    ring
  · have hs0 : (EuclideanSpace.single i (1 : ℝ)).ofLp j = 0 := by simp [Ne.symm hij]
    rw [hs0, ite_eq_right_iff.mpr fun h => absurd h hij]
    ring

/-- Lower Loewner bound and lower Pucci bound on `hessianMatrix (radialBarrier c α r₁) z`. -/
private lemma radialBarrier_hessian_bounds [NeZero n] {lam Lam c α r₁ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hc : 0 < c) (hα : α = (n : ℝ) * Lam / lam)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    (-(c * α * ‖z‖ ^ (-α - 2))) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        hessianMatrix (radialBarrier c α r₁) z ∧
      2 * lam * c * α * ‖z‖ ^ (-α - 2) ≤
        pucciMin lam Lam (hessianMatrix (radialBarrier c α r₁) z) := by
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hα_pos : 0 < α := by rw [hα]; positivity
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hpow_eq : (‖z‖ ^ 2) ^ (-(α / 2) - 1) = ‖z‖ ^ (-α - 2) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]; congr 1; ring
  set s : ℝ := c * α * ‖z‖ ^ (-α - 2)
  have hs_pos : 0 < s := by positivity
  let uz : EuclideanSpace ℝ (Fin n) := ‖z‖⁻¹ • z
  have huz_norm : ‖uz‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hmat_entry : ∀ i j : Fin n, hessianMatrix (radialBarrier c α r₁) z i j =
      s * ((α + 2) * (uz.ofLp i * uz.ofLp j) - if i = j then 1 else 0) := fun i j => by
    rw [hessianMatrix_radialBarrier hz i j, hpow_eq]
    have huz_ij : uz.ofLp i * uz.ofLp j = (‖z‖ ^ 2)⁻¹ * z.ofLp i * z.ofLp j := by
      simp only [uz, PiLp.smul_apply, smul_eq_mul]; field_simp [hnorm_pos.ne']
    rw [huz_ij]
  constructor
  · rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hsym_H : (hessianMatrix (radialBarrier c α r₁) z).IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hessianMatrix_isSymm (contDiffAt_radialBarrier hz)).eq
    refine ⟨hsym_H.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), fun v => ?_⟩
    have hcalc : star v ⬝ᵥ ((hessianMatrix (radialBarrier c α r₁) z -
        (-s) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) =
        s * (α + 2) * (∑ i : Fin n, uz.ofLp i * v i) ^ 2 := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, conj_trivial,
        Pi.smul_apply, smul_eq_mul, hmat_entry]
      have h1 : (∑ i : Fin n, v i * ∑ j : Fin n,
          s * ((α + 2) * (uz.ofLp i * uz.ofLp j) - if i = j then 1 else 0) * v j) =
          s * (α + 2) * (∑ i : Fin n, uz.ofLp i * v i) ^ 2 - s * ∑ i : Fin n, v i * v i := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
          ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        congr 1
        · rw [sq, Finset.sum_mul]
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
        · refine Finset.sum_congr rfl fun i _ => ?_; ring
      have h2 : ∑ i : Fin n, v i * (-s * v i) = -(s * ∑ i : Fin n, v i * v i) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [h1, h2]; ring
    rw [hcalc]
    positivity
  · obtain ⟨A, hA_mem, hA_eq⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMin hlamLam
      (hessianMatrix (radialBarrier c α r₁) z)
    rw [← hA_eq]
    rw [mem_pucciAdmissibleSet_iff_toQuadraticForm'] at hA_mem
    have htr_calc : (A * hessianMatrix (radialBarrier c α r₁) z).trace =
        s * ((α + 2) * A.toQuadraticForm' uz - ∑ i : Fin n, A i i) := by
      rw [Matrix.toQuadraticForm'_apply]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hmat_entry, dotProduct,
        Matrix.mulVec]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hA_mem.1.apply i j]; ring
      · refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [htr_calc]
    have hq_lo : lam ≤ A.toQuadraticForm' uz := by
      have := (hA_mem.2 uz).1; rwa [huz_norm, one_pow, mul_one] at this
    have htr_hi : ∑ i : Fin n, A i i ≤ (n : ℝ) * Lam := by
      calc ∑ i : Fin n, A i i
          ≤ ∑ _i : Fin n, Lam := Finset.sum_le_sum fun i _ => by
            have hq := (hA_mem.2 (EuclideanSpace.single i 1)).2
            have heq : A.toQuadraticForm' (EuclideanSpace.single i (1 : ℝ)) = A i i := by
              rw [Matrix.toQuadraticForm'_apply]
              simp [dotProduct, Matrix.mulVec]
            rw [heq] at hq
            simpa using hq
        _ = (n : ℝ) * Lam := by simp
    have hcomb : 2 * lam ≤ (α + 2) * A.toQuadraticForm' uz - ∑ i : Fin n, A i i := by
      have h1 : (α + 2) * lam ≤ (α + 2) * A.toQuadraticForm' uz :=
        mul_le_mul_of_nonneg_left hq_lo (by linarith)
      have h2 : (α + 2) * lam - (n : ℝ) * Lam = 2 * lam := by
        rw [hα]; field_simp [hlam.ne']; ring
      linarith
    calc 2 * lam * c * α * ‖z‖ ^ (-α - 2) = s * (2 * lam) := by simp only [s]; ring
      _ ≤ s * ((α + 2) * A.toQuadraticForm' uz - ∑ i : Fin n, A i i) :=
        mul_le_mul_of_nonneg_left hcomb hs_pos.le

/-- Explicit inverse of `∇ (radialBarrier c α r₁)` away from the origin. -/
private noncomputable def radialGradInv (c α : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (-((c * α) ^ ((α + 1)⁻¹) * (‖p‖ ^ 2) ^ (-(α + 2) / (2 * (α + 1))))) • p

/-- `radialGradInv` is a left inverse of `∇ (radialBarrier c α r₁)` on `{z ≠ 0}`. -/
private lemma radialGradInv_grad {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    radialGradInv c α ((-c * α * (‖z‖ ^ 2) ^ (-(α / 2) - 1)) • z) = z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hca_pos : 0 < c * α := mul_pos hc hα
  have hα1_pos : 0 < α + 1 := by linarith
  set p := (-c * α * (‖z‖ ^ 2) ^ (-(α / 2) - 1)) • z
  have hp_norm : ‖p‖ = (c * α) * ‖z‖ ^ (-α - 1) := by
    simp only [p, norm_smul, Real.norm_eq_abs]
    have hpow : (‖z‖ ^ 2) ^ (-(α / 2) - 1) = ‖z‖ ^ (-α - 2) := by
      rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring
    rw [hpow, show -c * α * ‖z‖ ^ (-α - 2) = -((c * α) * ‖z‖ ^ (-α - 2)) by ring,
      abs_neg, abs_of_pos (by positivity), mul_assoc,
      ← Real.rpow_add_one hnorm_pos.ne']
    congr 2; ring
  have hp2 : (‖p‖ ^ 2) ^ (-(α + 2) / (2 * (α + 1))) =
      (c * α) ^ (-(α + 2) / (α + 1)) * ‖z‖ ^ (α + 2) := by
    rw [← Real.rpow_natCast ‖p‖ 2, ← Real.rpow_mul (norm_nonneg p)]
    simp only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-(α + 2) / (2 * (α + 1))) = -(α + 2) / (α + 1) by
        field_simp [hα1_pos.ne'],
      hp_norm, Real.mul_rpow hca_pos.le (Real.rpow_nonneg hnorm_pos.le _),
      ← Real.rpow_mul hnorm_pos.le]
    congr 2
    field_simp [hα1_pos.ne']; ring
  simp only [radialGradInv]
  rw [hp2]
  simp only [p, smul_smul]
  have hpow_z : (‖z‖ ^ 2) ^ (-(α / 2) - 1) = ‖z‖ ^ (-α - 2) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring
  rw [hpow_z]
  have hcoef : -((c * α) ^ (α + 1)⁻¹ * ((c * α) ^ (-(α + 2) / (α + 1)) * ‖z‖ ^ (α + 2))) *
      (-c * α * ‖z‖ ^ (-α - 2)) = 1 := by
    have hca_comb : (c * α) ^ (α + 1)⁻¹ * (c * α) ^ (-(α + 2) / (α + 1)) * (c * α) = 1 := by
      rw [← Real.rpow_add hca_pos, ← Real.rpow_add_one hca_pos.ne']
      have hexp : (α + 1)⁻¹ + -(α + 2) / (α + 1) + 1 = 0 := by field_simp [hα1_pos.ne']; ring
      rw [hexp, Real.rpow_zero]
    have hz_comb : ‖z‖ ^ (α + 2) * ‖z‖ ^ (-α - 2) = 1 := by
      rw [← Real.rpow_add hnorm_pos, show (α + 2) + (-α - 2) = 0 by ring, Real.rpow_zero]
    calc -((c * α) ^ (α + 1)⁻¹ * ((c * α) ^ (-(α + 2) / (α + 1)) * ‖z‖ ^ (α + 2))) *
            (-c * α * ‖z‖ ^ (-α - 2))
        = ((c * α) ^ (α + 1)⁻¹ * (c * α) ^ (-(α + 2) / (α + 1)) * (c * α)) *
            (‖z‖ ^ (α + 2) * ‖z‖ ^ (-α - 2)) := by ring
      _ = 1 := by rw [hca_comb, hz_comb, mul_one]
  rw [hcoef, one_smul]

/-- Explicit derivative and operator-norm bound for `radialGradInv` away from the origin. -/
private lemma hasFDerivAt_radialGradInv_and_opNorm {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt (radialGradInv c α) L p ∧
      ‖L‖ ≤ (c * α) ^ ((α + 1)⁻¹) * (1 + (α + 2) / (α + 1)) *
        (‖p‖ ^ 2) ^ (-(α + 2) / (2 * (α + 1))) := by
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hnsq_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hca_pos : 0 < c * α := mul_pos hc hα
  have hα1_pos : 0 < α + 1 := by linarith
  set κ : ℝ := (c * α) ^ ((α + 1)⁻¹)
  set β : ℝ := -(α + 2) / (2 * (α + 1))
  have hκ_pos : 0 < κ := Real.rpow_pos_of_pos hca_pos _
  have hnsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ p) p := by
    convert (hasFDerivAt_id p).norm_sq using 1
    · rfl
    · rw [← Nat.cast_smul_eq_nsmul ℝ 2]; norm_num
  have hs : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) => -(κ * (‖w‖ ^ 2) ^ β))
      ((-κ) • ((β * (‖p‖ ^ 2) ^ (β - 1)) • ((2 : ℝ) • innerSL ℝ p))) p := by
    simpa only [neg_mul] using ((hnsq.rpow_const (Or.inl hnsq_pos.ne')).const_mul (-κ))
  have hfull := hs.smul (hasFDerivAt_id p)
  refine ⟨_, hfull, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul, id_eq]
  have hpow : (‖p‖ ^ 2) ^ (β - 1) * ‖p‖ ^ 2 = (‖p‖ ^ 2) ^ β := by
    rw [Real.rpow_sub hnsq_pos, Real.rpow_one, div_mul_cancel₀ _ hnsq_pos.ne']
  have habs_β : 2 * |β| = (α + 2) / (α + 1) := by
    have hβ_neg : β < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    rw [abs_of_neg hβ_neg]; simp only [β]; field_simp [hα1_pos.ne']
  rw [add_comm]
  calc ‖(-κ * (β * (‖p‖ ^ 2) ^ (β - 1) * (2 * ⟪p, v⟫))) • p + (-(κ * (‖p‖ ^ 2) ^ β)) • v‖
      ≤ ‖(-κ * (β * (‖p‖ ^ 2) ^ (β - 1) * (2 * ⟪p, v⟫))) • p‖ +
          ‖(-(κ * (‖p‖ ^ 2) ^ β)) • v‖ := norm_add_le _ _
    _ = (κ * (2 * |β|) * (‖p‖ ^ 2) ^ (β - 1) * |⟪p, v⟫|) * ‖p‖ +
          (κ * (‖p‖ ^ 2) ^ β) * ‖v‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hκ_pos,
          abs_of_pos (Real.rpow_pos_of_pos hnsq_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
    _ ≤ (κ * (2 * |β|) * (‖p‖ ^ 2) ^ (β - 1) * (‖p‖ * ‖v‖)) * ‖p‖ +
          (κ * (‖p‖ ^ 2) ^ β) * ‖v‖ := by
        gcongr; exact abs_real_inner_le_norm p v
    _ = κ * (1 + 2 * |β|) * (‖p‖ ^ 2) ^ β * ‖v‖ := by
        have : (‖p‖ ^ 2) ^ (β - 1) * (‖p‖ * ‖v‖) * ‖p‖ = (‖p‖ ^ 2) ^ β * ‖v‖ := by
          calc (‖p‖ ^ 2) ^ (β - 1) * (‖p‖ * ‖v‖) * ‖p‖
              = ((‖p‖ ^ 2) ^ (β - 1) * ‖p‖ ^ 2) * ‖v‖ := by ring
            _ = (‖p‖ ^ 2) ^ β * ‖v‖ := by rw [hpow]
        calc (κ * (2 * |β|) * (‖p‖ ^ 2) ^ (β - 1) * (‖p‖ * ‖v‖)) * ‖p‖ + (κ * (‖p‖ ^ 2) ^ β) * ‖v‖
            = κ * (2 * |β|) * ((‖p‖ ^ 2) ^ (β - 1) * (‖p‖ * ‖v‖) * ‖p‖) +
                (κ * (‖p‖ ^ 2) ^ β) * ‖v‖ := by ring
          _ = κ * (2 * |β|) * ((‖p‖ ^ 2) ^ β * ‖v‖) + (κ * (‖p‖ ^ 2) ^ β) * ‖v‖ := by rw [this]
          _ = κ * (1 + 2 * |β|) * (‖p‖ ^ 2) ^ β * ‖v‖ := by ring
    _ = κ * (1 + (α + 2) / (α + 1)) * (‖p‖ ^ 2) ^ β * ‖v‖ := by rw [habs_β]

/-- Contact-point surjectivity step for Lemma 3.9: sliding the shifted radial barrier
`z ↦ radialBarrier c α r₁ (z - y₀)` up from below produces an interior contact point `x₀` in the
large-gradient region with lower Hessian and Pucci bounds and `T(x₀) = y₀`. -/
private lemma localization_contact_surj [NeZero n]
    {lam Lam ρ α r₁ r₂ C₁ C₀ c M p_min K γ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2)
    (hα_def : α = (n : ℝ) * Lam / lam) (hr₁ : r₁ = 1 - ρ / 2) (hr₂ : r₂ = 1 / 2 + ρ / 2)
    (hC₁_eq : C₁ = (r₂ ^ (-α) - r₁ ^ (-α))⁻¹) (hC₀_ge1 : 1 ≤ C₀)
    (hC₀_pucci : 1 / (2 * lam * C₁ * α * (1 + ρ / 2) ^ (-α - 2)) ≤ C₀)
    (hc_eq : c = C₀ * C₁) (hM_eq : M = c * ((ρ / 2) ^ (-α) - r₁ ^ (-α)))
    (hp_min_eq : p_min = c * α * (1 + ρ / 2) ^ (-α - 1))
    (hK_eq : K = c * α * (ρ / 2) ^ (-α - 2)) (hγ_le : γ ≤ p_min / 2)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u (ball 0 1))
    (hu_c2 : ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}))
    (hUγ_open : IsOpen ({x ∈ ball 0 1 | γ < ‖gradient u x‖}))
    (hu_nonneg : ∀ x ∈ ball 0 1, 0 ≤ u x)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁_cb : x₁ ∈ closedBall 0 (1 / 2 : ℝ)) (hux₁ : u x₁ ≤ 1)
    (hno : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ, M < u x)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ ball 0 (ρ / 2)) :
    ∃ x₀ ∈ {x ∈ ball 0 1 | γ < ‖gradient u x‖},
      p_min ≤ ‖gradient u x₀‖ ∧
      (-K) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x₀ ∧
      1 ≤ pucciMin lam Lam (hessianMatrix u x₀) ∧
      x₀ - radialGradInv c α (gradient u x₀) = y₀ := by
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  have hr₁_pos : 0 < r₁ := by rw [hr₁]; linarith
  have hr₂_pos : 0 < r₂ := by rw [hr₂]; linarith
  have hr₂_lt_r₁ : r₂ < r₁ := by rw [hr₁, hr₂]; linarith
  have hρ2_pos : 0 < ρ / 2 := half_pos hρ0
  have hden_pos : 0 < r₂ ^ (-α) - r₁ ^ (-α) := by
    have hlt : r₁ ^ (-α) < r₂ ^ (-α) :=
      Real.rpow_lt_rpow_of_neg hr₂_pos hr₂_lt_r₁ (neg_lt_zero.2 hα_pos)
    linarith
  have hC₁_pos : 0 < C₁ := by rw [hC₁_eq]; exact inv_pos.2 hden_pos
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos hC₀_ge1
  have hc_pos : 0 < c := by rw [hc_eq]; exact mul_pos hC₀_pos hC₁_pos
  have hp_min_pos : 0 < p_min := by rw [hp_min_eq]; positivity
  rw [mem_ball_zero_iff] at hy₀
  let r₀ : ℝ := 1 - (ρ / 2 - ‖y₀‖) / 2
  have hr₀_lt1 : r₀ < 1 := by simp only [r₀]; linarith
  have hr₀_gt : r₁ + ‖y₀‖ < r₀ := by simp only [r₀, hr₁]; linarith
  have hhalf_lt_r₀ : 1 / 2 < r₀ := by simp only [r₀]; linarith [norm_nonneg y₀]
  let Kset : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 r₀ \ ball 0 ρ
  have hK_compact : IsCompact Kset :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀).diff isOpen_ball
  have hK_sub_B1 : Kset ⊆ ball 0 1 := fun z hz => closedBall_subset_ball hr₀_lt1 hz.1
  have hx₁_K : x₁ ∈ Kset := by
    refine ⟨?_, fun hball => ?_⟩
    · rw [mem_closedBall_zero_iff] at hx₁_cb ⊢; linarith
    · have hM_ge1 : 1 ≤ M := by
        have hρ2_lt_r₂ : ρ / 2 < r₂ := by rw [hr₂]; linarith
        have hlt : r₂ ^ (-α) < (ρ / 2) ^ (-α) :=
          Real.rpow_lt_rpow_of_neg hρ2_pos hρ2_lt_r₂ (neg_lt_zero.2 hα_pos)
        have h1 : 1 ≤ C₁ * ((ρ / 2) ^ (-α) - r₁ ^ (-α)) := by
          have : C₁ * (r₂ ^ (-α) - r₁ ^ (-α)) = 1 := by
            rw [hC₁_eq]; exact inv_mul_cancel₀ hden_pos.ne'
          nlinarith
        have h2 : C₁ * ((ρ / 2) ^ (-α) - r₁ ^ (-α)) ≤
            C₀ * (C₁ * ((ρ / 2) ^ (-α) - r₁ ^ (-α))) :=
          le_mul_of_one_le_left (by linarith) hC₀_ge1
        rw [hM_eq, hc_eq]; linarith
      linarith [hno x₁ (ball_subset_closedBall hball)]
  have hdist_K : ∀ z ∈ Kset, ρ / 2 < ‖z - y₀‖ := fun z hz => by
    have hz_ge : ρ ≤ ‖z‖ := by
      have := hz.2; rw [mem_ball_zero_iff] at this; linarith
    linarith [norm_sub_norm_le z y₀]
  have hcont_K : ContinuousOn (fun z => u z - radialBarrier c α r₁ (z - y₀)) Kset := by
    refine (hu_c1.continuousOn.mono hK_sub_B1).sub ?_
    intro z hz
    have hne : z - y₀ ≠ 0 := norm_pos_iff.1 (lt_trans hρ2_pos (hdist_K z hz))
    exact (ContinuousAt.comp (g := radialBarrier c α r₁) (f := fun w => w - y₀)
      (contDiffAt_radialBarrier hne).continuousAt
      (continuous_sub_right y₀).continuousAt).continuousWithinAt
  obtain ⟨x₀, hx₀_K, hx₀_min⟩ := hK_compact.exists_isMinOn ⟨x₁, hx₁_K⟩ hcont_K
  have hval₁ : u x₁ - radialBarrier c α r₁ (x₁ - y₀) < 0 := by
    have hne : x₁ - y₀ ≠ 0 := norm_pos_iff.1 (lt_trans hρ2_pos (hdist_K x₁ hx₁_K))
    have hlt_r₂ : ‖x₁ - y₀‖ < r₂ := by
      rw [mem_closedBall_zero_iff] at hx₁_cb
      rw [hr₂]
      calc ‖x₁ - y₀‖ ≤ ‖x₁‖ + ‖y₀‖ := norm_sub_le x₁ y₀
        _ < 1 / 2 + ρ / 2 := by linarith
    have hgt : r₂ ^ (-α) < ‖x₁ - y₀‖ ^ (-α) :=
      Real.rpow_lt_rpow_of_neg (norm_pos_iff.2 hne) hlt_r₂ (neg_lt_zero.2 hα_pos)
    have hbar : 1 < radialBarrier c α r₁ (x₁ - y₀) := by
      rw [radialBarrier_eq_rpow]
      have h1 : 1 < C₁ * (‖x₁ - y₀‖ ^ (-α) - r₁ ^ (-α)) := by
        have hmul : C₁ * (r₂ ^ (-α) - r₁ ^ (-α)) = 1 := by
          rw [hC₁_eq]; exact inv_mul_cancel₀ hden_pos.ne'
        have hlt' : C₁ * (r₂ ^ (-α) - r₁ ^ (-α)) < C₁ * (‖x₁ - y₀‖ ^ (-α) - r₁ ^ (-α)) :=
          mul_lt_mul_of_pos_left (sub_lt_sub_right hgt _) hC₁_pos
        linarith
      have h2 : C₁ * (‖x₁ - y₀‖ ^ (-α) - r₁ ^ (-α)) ≤
          C₀ * (C₁ * (‖x₁ - y₀‖ ^ (-α) - r₁ ^ (-α))) :=
        le_mul_of_one_le_left (by linarith) hC₀_ge1
      rw [hc_eq, mul_assoc]; linarith
    linarith
  have hval_x₀ : u x₀ - radialBarrier c α r₁ (x₀ - y₀) < 0 :=
    lt_of_le_of_lt (hx₀_min hx₁_K) hval₁
  have hx₀_lt_r₀ : ‖x₀‖ < r₀ := by
    by_contra hge; push Not at hge
    have hgt_r₁ : r₁ < ‖x₀ - y₀‖ := by linarith [norm_sub_norm_le x₀ y₀]
    have hbar_neg : radialBarrier c α r₁ (x₀ - y₀) < 0 := by
      rw [radialBarrier_eq_rpow]
      have hlt := Real.rpow_lt_rpow_of_neg hr₁_pos hgt_r₁ (neg_lt_zero.2 hα_pos)
      exact mul_neg_of_pos_of_neg hc_pos (sub_neg.2 hlt)
    linarith [hu_nonneg x₀ (hK_sub_B1 hx₀_K)]
  have hx₀_gt_ρ : ρ < ‖x₀‖ := by
    by_contra hle; push Not at hle
    have hux₀_gt : M < u x₀ := hno x₀ (mem_closedBall_zero_iff.2 hle)
    have hbar_lt : radialBarrier c α r₁ (x₀ - y₀) < M := by
      rw [radialBarrier_eq_rpow, hM_eq]
      have hlt := Real.rpow_lt_rpow_of_neg hρ2_pos (hdist_K x₀ hx₀_K) (neg_lt_zero.2 hα_pos)
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hlt _) hc_pos
    linarith
  have hx₀_B1 : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hK_sub_B1 hx₀_K
  have hloc : IsLocalMin (fun z => u z - radialBarrier c α r₁ (z - y₀)) x₀ := by
    have hopen_ann : IsOpen (ball (0 : EuclideanSpace ℝ (Fin n)) r₀ \ closedBall 0 ρ) :=
      isOpen_ball.sdiff isClosed_closedBall
    have hx₀_ann : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀ \ closedBall 0 ρ :=
      ⟨mem_ball_zero_iff.2 hx₀_lt_r₀, fun h => by rw [mem_closedBall_zero_iff] at h; linarith⟩
    filter_upwards [hopen_ann.mem_nhds hx₀_ann] with z hz
    exact hx₀_min ⟨ball_subset_closedBall hz.1, fun hb => hz.2 (ball_subset_closedBall hb)⟩
  have hz_ne : x₀ - y₀ ≠ 0 := norm_pos_iff.1 (lt_trans hρ2_pos (hdist_K x₀ hx₀_K))
  have hgrad_bar : HasGradientAt (fun z => radialBarrier c α r₁ (z - y₀))
      ((-c * α * (‖x₀ - y₀‖ ^ 2) ^ (-(α / 2) - 1)) • (x₀ - y₀)) x₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hasGradientAt_radialBarrier (c := c) (α := α) (r₁ := r₁) hz_ne).hasFDerivAt.comp
      x₀ ((hasFDerivAt_id x₀).sub_const y₀)
    convert hcomp using 1
    · ext v; rfl
    · ext v; rfl
  have hgrad_eq : gradient u x₀ =
      (-c * α * (‖x₀ - y₀‖ ^ 2) ^ (-(α / 2) - 1)) • (x₀ - y₀) := by
    have hfd_sub : HasFDerivAt (fun z => u z - radialBarrier c α r₁ (z - y₀))
        (InnerProductSpace.toDual ℝ _
          (gradient u x₀ - (-c * α * (‖x₀ - y₀‖ ^ 2) ^ (-(α / 2) - 1)) • (x₀ - y₀))) x₀ := by
      rw [map_sub]
      have hu_diff :=
        (hu_c1.contDiffAt (isOpen_ball.mem_nhds hx₀_B1)).differentiableAt one_ne_zero
      exact hu_diff.hasGradientAt.hasFDerivAt.sub hgrad_bar.hasFDerivAt
    have hfd := hloc.fderiv_eq_zero; rw [hfd_sub.fderiv] at hfd
    rw [← map_zero (InnerProductSpace.toDual ℝ _)] at hfd
    exact sub_eq_zero.1 ((InnerProductSpace.toDual ℝ _).injective hfd)
  have hnorm_z_lt : ‖x₀ - y₀‖ < 1 + ρ / 2 := by
    rw [mem_ball_zero_iff] at hx₀_B1
    calc ‖x₀ - y₀‖ ≤ ‖x₀‖ + ‖y₀‖ := norm_sub_le x₀ y₀
      _ < 1 + ρ / 2 := by linarith
  have hnorm_grad : p_min ≤ ‖gradient u x₀‖ := by
    rw [hgrad_eq, norm_smul, Real.norm_eq_abs]
    have hpow : (‖x₀ - y₀‖ ^ 2) ^ (-(α / 2) - 1) = ‖x₀ - y₀‖ ^ (-α - 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [hpow, show -c * α * ‖x₀ - y₀‖ ^ (-α - 2) = -(c * α * ‖x₀ - y₀‖ ^ (-α - 2)) by ring,
      abs_neg, abs_of_pos (by positivity), mul_assoc,
      ← Real.rpow_add_one (norm_pos_iff.2 hz_ne).ne',
      show (-α - 2) + 1 = -α - 1 by ring]
    have hlt : (1 + ρ / 2) ^ (-α - 1) < ‖x₀ - y₀‖ ^ (-α - 1) :=
      Real.rpow_lt_rpow_of_neg (norm_pos_iff.2 hz_ne) hnorm_z_lt (by linarith)
    rw [hp_min_eq]
    exact (mul_lt_mul_of_pos_left hlt (mul_pos hc_pos hα_pos)).le
  have hx₀_Uγ : x₀ ∈ {x ∈ ball 0 1 | γ < ‖gradient u x‖} := ⟨hx₀_B1, by linarith⟩
  have hux₀_c2 : ContDiffAt ℝ 2 u x₀ := hu_c2.contDiffAt (hUγ_open.mem_nhds hx₀_Uγ)
  have hbar_c2 : ContDiffAt ℝ 2 (fun z => radialBarrier c α r₁ (z - y₀)) x₀ :=
    ContDiffAt.comp (g := radialBarrier c α r₁) (f := fun z => z - y₀) x₀
      (contDiffAt_radialBarrier hz_ne) (contDiff_id.sub contDiff_const).contDiffAt
  have hhess_shift : hessianMatrix (fun z => radialBarrier c α r₁ (z - y₀)) x₀ =
      hessianMatrix (radialBarrier c α r₁) (x₀ - y₀) := by
    have h1 : (fun z => radialBarrier c α r₁ (z - y₀)) =
        fun z => radialBarrier c α r₁ ((1 : ℝ) • z + (-y₀)) := by
      ext z; simp [sub_eq_add_neg]
    have hbar_at : ContDiffAt ℝ 2 (radialBarrier c α r₁) ((1 : ℝ) • x₀ + (-y₀)) := by
      simpa [sub_eq_add_neg] using contDiffAt_radialBarrier hz_ne
    rw [h1, hessianMatrix_comp_affine hbar_at]
    simp [sub_eq_add_neg]
  have hhess_le_bar := hessianMatrix_le_of_isLocalMin hux₀_c2 hbar_c2 hloc
  rw [hhess_shift] at hhess_le_bar
  obtain ⟨hbar_lo, hbar_pucci⟩ := radialBarrier_hessian_bounds hlam hlamLam hc_pos hα_def hz_ne
  have hhess_lo : (-K) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x₀ := by
    have hK_ge : c * α * ‖x₀ - y₀‖ ^ (-α - 2) ≤ K := by
      have hlt := Real.rpow_lt_rpow_of_neg hρ2_pos (hdist_K x₀ hx₀_K) (by linarith : -α - 2 < 0)
      rw [hK_eq]
      exact (mul_lt_mul_of_pos_left hlt (mul_pos hc_pos hα_pos)).le
    have h1 : (-K) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤
        (-(c * α * ‖x₀ - y₀‖ ^ (-α - 2))) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← sub_nonneg, ← sub_smul, Matrix.nonneg_iff_posSemidef]
      exact Matrix.PosSemidef.one.smul (by linarith)
    exact h1.trans (hbar_lo.trans hhess_le_bar)
  have hpucci_ge1 : 1 ≤ pucciMin lam Lam (hessianMatrix u x₀) := by
    have hsym_b := coefficientSymmetricPart_eq_self_of_isSymm
      (hessianMatrix_isSymm (contDiffAt_radialBarrier (c := c) (α := α) (r₁ := r₁) hz_ne))
    have hsym_u := coefficientSymmetricPart_eq_self_of_isSymm (hessianMatrix_isSymm hux₀_c2)
    have hmono : pucciMin lam Lam (hessianMatrix (radialBarrier c α r₁) (x₀ - y₀)) ≤
        pucciMin lam Lam (hessianMatrix u x₀) :=
      pucciMin_mono_of_le hlam.le hlamLam (by rwa [hsym_b, hsym_u])
    have hlt : (1 + ρ / 2) ^ (-α - 2) < ‖x₀ - y₀‖ ^ (-α - 2) :=
      Real.rpow_lt_rpow_of_neg (norm_pos_iff.2 hz_ne) hnorm_z_lt (by linarith)
    have h1 : 1 ≤ 2 * lam * c * α * (1 + ρ / 2) ^ (-α - 2) := by
      have hpos : 0 < 2 * lam * C₁ * α * (1 + ρ / 2) ^ (-α - 2) := by positivity
      have hmul := (div_le_iff₀ hpos).1 hC₀_pucci
      have heq : 2 * lam * c * α * (1 + ρ / 2) ^ (-α - 2) =
          C₀ * (2 * lam * C₁ * α * (1 + ρ / 2) ^ (-α - 2)) := by rw [hc_eq]; ring
      linarith
    have h2 : 2 * lam * c * α * (1 + ρ / 2) ^ (-α - 2) ≤
        2 * lam * c * α * ‖x₀ - y₀‖ ^ (-α - 2) :=
      (mul_lt_mul_of_pos_left hlt (by positivity)).le
    linarith
  have hTx₀ : x₀ - radialGradInv c α (gradient u x₀) = y₀ := by
    simp only [hgrad_eq, radialGradInv_grad hc_pos hα_pos hz_ne, sub_sub_cancel]
  exact ⟨x₀, hx₀_Uγ, hnorm_grad, hhess_lo, hpucci_ge1, hTx₀⟩

/-- Pointwise Jacobian determinant bound for `T(x) = x - radialGradInv c α (∇u(x))` on the
contact set in Lemma 3.9. -/
private lemma localization_jacobian_bound
    {lam Lam c α p_min K C_G C_H C_det : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hc_pos : 0 < c) (hα_pos : 0 < α)
    (hp_min_pos : 0 < p_min) (hK_pos : 0 < K)
    (hCG_eq : C_G = (c * α) ^ ((α + 1)⁻¹) * (1 + (α + 2) / (α + 1)) *
      (p_min ^ 2) ^ (-(α + 2) / (2 * (α + 1))))
    (hCH_eq : C_H = K + ((n : ℝ) * Lam / lam) * K + 1 / lam)
    (hCdet_eq : C_det = (Nat.factorial n : ℝ) * (1 + C_G * C_H) ^ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hux : ContDiffAt ℝ 2 u x)
    (hgp : p_min ≤ ‖gradient u x‖)
    (hlo : (-K) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x)
    (hpucci : 1 ≤ pucciMin lam Lam (hessianMatrix u x)) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt (fun z => z - radialGradInv c α (gradient u z)) L x ∧
      |(L.toLinearMap).det| ≤
        C_det * (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n := by
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  have hCG_pos : 0 < C_G := by rw [hCG_eq]; positivity
  have hCH_pos : 0 < C_H := by rw [hCH_eq]; positivity
  have hgp_ne : gradient u x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hp_min_pos hgp)
  obtain ⟨LG, hLG, hLG_norm⟩ := hasFDerivAt_radialGradInv_and_opNorm hc_pos hα_pos hgp_ne
  have hgrad_fd : HasFDerivAt (gradient u) (fderiv ℝ (gradient u) x) x :=
    ((hux.gradient_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
  let L := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    LG.comp (fderiv ℝ (gradient u) x)
  refine ⟨L, (hasFDerivAt_id x).sub (hLG.comp x hgrad_fd), ?_⟩
  set P : ℝ := max (pucciMin lam Lam (hessianMatrix u x)) 0
  have hP_ge1 : 1 ≤ P := le_trans hpucci (le_max_left _ _)
  have hM : (hessianMatrix u x).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hessianMatrix_isSymm hux).eq
  have heig : ∀ k : Fin n, |hM.eigenvalues k| ≤ C_H * P := fun k => by
    have hlo_k := eigenvalues_ge_of_neg_smul_one_le hM hlo k
    have hhi_k := eigenvalue_le_of_pucciMin_of_lower_bound hlam hlamLam hK_pos.le hM
      (fun j => eigenvalues_ge_of_neg_smul_one_le hM hlo j) k
    rw [abs_le]
    have hP1 : K ≤ K * P := le_mul_of_one_le_right hK_pos.le hP_ge1
    have hP2 : ((n : ℝ) * Lam / lam) * K ≤ ((n : ℝ) * Lam / lam) * K * P :=
      le_mul_of_one_le_right (by positivity) hP_ge1
    have hP3 : P / lam = (1 / lam) * P := by ring
    have hnn1 : 0 ≤ ((n : ℝ) * Lam / lam) * K * P := by positivity
    have hnn2 : 0 ≤ (1 / lam) * P := by positivity
    constructor
    · rw [hCH_eq]; linarith
    · rw [hCH_eq]; linarith
  have hH_norm : ‖fderiv ℝ (gradient u) x‖ ≤ C_H * P :=
    opNorm_fderiv_gradient_le hux hM (by positivity) heig
  have hG_norm : ‖LG‖ ≤ C_G := by
    have hsq : p_min ^ 2 ≤ ‖gradient u x‖ ^ 2 := by nlinarith
    have hrpow : (‖gradient u x‖ ^ 2) ^ (-(α + 2) / (2 * (α + 1))) ≤
        (p_min ^ 2) ^ (-(α + 2) / (2 * (α + 1))) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hp_min_pos) hsq
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    calc ‖LG‖ ≤ (c * α) ^ ((α + 1)⁻¹) * (1 + (α + 2) / (α + 1)) *
            (‖gradient u x‖ ^ 2) ^ (-(α + 2) / (2 * (α + 1))) := hLG_norm
      _ ≤ C_G := by rw [hCG_eq]; gcongr
  have hL_norm : ‖L‖ ≤ (1 + C_G * C_H) * P := by
    have h1 : ‖L‖ ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ +
        ‖LG.comp (fderiv ℝ (gradient u) x)‖ := norm_sub_le _ _
    have h2 : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have h3 : ‖LG.comp (fderiv ℝ (gradient u) x)‖ ≤ ‖LG‖ * ‖fderiv ℝ (gradient u) x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have h4 : ‖LG‖ * ‖fderiv ℝ (gradient u) x‖ ≤ C_G * (C_H * P) :=
      mul_le_mul hG_norm hH_norm (norm_nonneg _) hCG_pos.le
    linarith
  calc |(L.toLinearMap).det| ≤ (Nat.factorial n : ℝ) * ‖L‖ ^ n :=
        abs_det_le_factorial_mul_norm_pow L
    _ ≤ (Nat.factorial n : ℝ) * ((1 + C_G * C_H) * P) ^ n := by gcongr
    _ = C_det * P ^ n := by rw [hCdet_eq, mul_pow]; ring

/-- **Generalized Lemma 3.9 (`lem:loc`, Localization Estimate with Large-Gradient Regularity)**:
Given ellipticity constants `0 < λ ≤ Λ` and `ρ ∈ (0, 1/2)`, there exist `δ ∈ (0, 1)`,
`γ_loc > 0`, and `M ≥ 1` such that for any `γ ∈ [0, γ_loc]` and any nonnegative
`u ∈ C¹(B₁) ∩ C²({|∇u| > γ} ∩ B₁)` satisfying
`‖(𝒫⁻_{λ,Λ}(D²u))₊‖_{L^n({|∇u| > γ} ∩ B₁)} ≤ δ`, if `min_{\overline{B_{1/2}}} u ≤ 1` then
`min_{\overline{B_ρ}} u ≤ M`. -/
theorem localization_estimate_large_grad {n : ℕ} [NeZero n] {lam Lam ρ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    ∃ δ γ_loc M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < γ_loc ∧ 1 ≤ M ∧
      ∀ γ ∈ Set.Icc 0 γ_loc,
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u (ball 0 1) →
          ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) →
          (∀ x ∈ ball 0 1, 0 ≤ u x) →
          eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
            (ENNReal.ofReal n)
            (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient u x‖})) ≤ ENNReal.ofReal δ →
          (∃ x ∈ closedBall 0 (1 / 2 : ℝ), u x ≤ 1) →
          ∃ x ∈ closedBall 0 ρ, u x ≤ M := by
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  set α : ℝ := (n : ℝ) * Lam / lam with hα_def
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  set r₁ : ℝ := 1 - ρ / 2 with hr₁_def
  set r₂ : ℝ := 1 / 2 + ρ / 2 with hr₂_def
  have hr₂_pos : 0 < r₂ := by simp only [r₂]; linarith
  have hr₂_lt_r₁ : r₂ < r₁ := by simp only [r₁, r₂]; linarith
  have hρ2_pos : 0 < ρ / 2 := half_pos hρ0
  have hρ2_lt_r₂ : ρ / 2 < r₂ := by simp only [r₂]; linarith
  have hden_pos : 0 < r₂ ^ (-α) - r₁ ^ (-α) := by
    have hlt : r₁ ^ (-α) < r₂ ^ (-α) :=
      Real.rpow_lt_rpow_of_neg hr₂_pos hr₂_lt_r₁ (neg_lt_zero.2 hα_pos)
    linarith
  set C₁ : ℝ := (r₂ ^ (-α) - r₁ ^ (-α))⁻¹ with hC₁_def
  have hC₁_pos : 0 < C₁ := inv_pos.2 hden_pos
  set C₀ : ℝ := max 1 (1 / (2 * lam * C₁ * α * (1 + ρ / 2) ^ (-α - 2)))
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le one_pos hC₀_ge1
  set c : ℝ := C₀ * C₁ with hc_def
  have hc_pos : 0 < c := mul_pos hC₀_pos hC₁_pos
  set M : ℝ := c * ((ρ / 2) ^ (-α) - r₁ ^ (-α)) with hM_def
  have hM_ge1 : 1 ≤ M := by
    have hlt : r₂ ^ (-α) < (ρ / 2) ^ (-α) :=
      Real.rpow_lt_rpow_of_neg hρ2_pos hρ2_lt_r₂ (neg_lt_zero.2 hα_pos)
    have h1 : 1 ≤ C₁ * ((ρ / 2) ^ (-α) - r₁ ^ (-α)) := by
      have : C₁ * (r₂ ^ (-α) - r₁ ^ (-α)) = 1 := inv_mul_cancel₀ hden_pos.ne'
      nlinarith
    have h2 : C₁ * ((ρ / 2) ^ (-α) - r₁ ^ (-α)) ≤ C₀ * (C₁ * ((ρ / 2) ^ (-α) - r₁ ^ (-α))) :=
      le_mul_of_one_le_left (by linarith) hC₀_ge1
    simp only [M, c]; linarith
  set p_min : ℝ := c * α * (1 + ρ / 2) ^ (-α - 1) with hp_min_def
  have hp_min_pos : 0 < p_min := by positivity
  set γ_loc : ℝ := p_min / 2
  have hγ_loc_pos : 0 < γ_loc := half_pos hp_min_pos
  set K : ℝ := c * α * (ρ / 2) ^ (-α - 2) with hK_def
  have hK_pos : 0 < K := by positivity
  set C_G : ℝ := (c * α) ^ ((α + 1)⁻¹) * (1 + (α + 2) / (α + 1)) *
    (p_min ^ 2) ^ (-(α + 2) / (2 * (α + 1))) with hCG_def
  set C_H : ℝ := K + ((n : ℝ) * Lam / lam) * K + 1 / lam with hCH_def
  set C_det : ℝ := (Nat.factorial n : ℝ) * (1 + C_G * C_H) ^ n with hCdet_def
  have hCdet_pos : 0 < C_det := by
    have hCG_pos : 0 < C_G := by positivity
    have hCH_pos : 0 < C_H := by positivity
    positivity
  set Vρ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (ρ / 2))).toReal
  have hVρ_vol := volume_ball_pos_and_lt_top (0 : EuclideanSpace ℝ (Fin n)) hρ2_pos
  have hVρ_pos : 0 < Vρ := ENNReal.toReal_pos hVρ_vol.1.ne' hVρ_vol.2.ne
  have hVρ_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (ρ / 2)) = ENNReal.ofReal Vρ :=
    (ENNReal.ofReal_toReal hVρ_vol.2.ne).symm
  set δ : ℝ := min (1 / 2) ((Vρ / (2 * C_det)) ^ ((n : ℝ)⁻¹))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ, γ_loc, M, hδ_pos, hδ_lt1, hγ_loc_pos, hM_ge1, ?_⟩
  intro γ hγ u hu_c1 hu_c2 hu_nonneg hlp ⟨x₁, hx₁_cb, hux₁⟩
  by_contra hno
  push Not at hno
  let Uγ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ ball 0 1 | γ < ‖gradient u x‖}
  have hgrad_cont : ContinuousOn (gradient u) (ball 0 1) := by
    have hfd := hu_c1.continuousOn_fderiv_of_isOpen isOpen_ball (by decide : (1 : WithTop ℕ∞) ≤ 1)
    exact (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn hfd
  have hUγ_open : IsOpen Uγ := by
    have hcl : IsOpen ((↑) ⁻¹' Uγ : Set (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
      convert isOpen_lt (continuous_const (y := γ)) hgrad_cont.norm.domRestrict using 1
      ext ⟨x, hx⟩
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1 hcl
    have heq : Uγ = ball 0 1 ∩ W := by
      ext x; constructor
      · intro hx
        refine ⟨hx.1, ?_⟩
        have hmem : (⟨x, hx.1⟩ : ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∈ (↑) ⁻¹' W := by
          rw [hWeq]; exact hx
        exact hmem
      · rintro ⟨hx, hxW⟩
        have hmem : (⟨x, hx⟩ : ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∈ (↑) ⁻¹' Uγ := by
          rw [← hWeq]; exact hxW
        exact hmem
    rw [heq]; exact isOpen_ball.inter hW
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => x - radialGradInv c α (gradient u x)
  let A' : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ Uγ | p_min ≤ ‖gradient u x‖ ∧ (-K) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x ∧
      1 ≤ pucciMin lam Lam (hessianMatrix u x)}
  -- Step 1: `A'` is measurable.
  have hA'_meas : MeasurableSet A' := by
    have hrel : ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Uγ) (a : ℝ),
        MeasurableSet {x ∈ Uγ | a ≤ f x} := fun {f} hf a => by
      have hcl : IsClosed ((↑) ⁻¹' {x ∈ Uγ | a ≤ f x} : Set Uγ) := by
        convert isClosed_le (continuous_const (y := a)) hf.domRestrict using 1
        ext ⟨x, hx⟩
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      obtain ⟨F, hF, hFeq⟩ := isClosed_induced_iff.1 hcl
      have heq : {x ∈ Uγ | a ≤ f x} = Uγ ∩ F := by
        ext x; constructor
        · intro hx
          refine ⟨hx.1, ?_⟩
          have hmem : (⟨x, hx.1⟩ : Uγ) ∈ (↑) ⁻¹' F := by rw [hFeq]; exact hx
          exact hmem
        · rintro ⟨hx, hxF⟩
          have hmem : (⟨x, hx⟩ : Uγ) ∈ (↑) ⁻¹' {x ∈ Uγ | a ≤ f x} := by
            rw [← hFeq]; exact hxF
          exact hmem
      rw [heq]; exact hUγ_open.measurableSet.inter hF.measurableSet
    have hA'_eq : A' = {x ∈ Uγ | p_min ≤ ‖gradient u x‖} ∩
        ({x ∈ Uγ | (-K) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x} ∩
          {x ∈ Uγ | 1 ≤ pucciMin lam Lam (hessianMatrix u x)}) := by
      ext x; simp [A']
    rw [hA'_eq]
    have hUγ_sub : Uγ ⊆ ball 0 1 := fun _ hx => hx.1
    exact (hrel (hgrad_cont.mono hUγ_sub).norm p_min).inter
      ((measurableSet_loewner_ge hUγ_open hu_c2 K).inter
        (hrel (continuousOn_pucciMin_hessian hlam hlamLam hUγ_open hu_c2) 1))
  -- Step 2: Surjectivity `ball 0 (ρ / 2) ⊆ T '' A'`.
  have hsurj : ball (0 : EuclideanSpace ℝ (Fin n)) (ρ / 2) ⊆ T '' A' := by
    intro y₀ hy₀
    obtain ⟨x₀, hx₀_Uγ, hnorm_grad, hhess_lo, hpucci_ge1, hTx₀⟩ :=
      localization_contact_surj hlam hlamLam hρ0 hρ1 hα_def hr₁_def hr₂_def hC₁_def hC₀_ge1
        (le_max_right _ _) hc_def hM_def hp_min_def hK_def hγ.2 hu_c1 hu_c2 hUγ_open hu_nonneg
        hx₁_cb hux₁ hno hy₀
    exact ⟨x₀, ⟨hx₀_Uγ, hnorm_grad, hhess_lo, hpucci_ge1⟩, hTx₀⟩
  -- Step 3: Differentiability and Jacobian determinant bound for `T` on `A'`.
  have hT_fderiv : ∀ x ∈ A',
      ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivWithinAt T L A' x ∧
        |(L.toLinearMap).det| ≤
          C_det * (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n := by
    intro x hx
    have hux : ContDiffAt ℝ 2 u x := hu_c2.contDiffAt (hUγ_open.mem_nhds hx.1)
    obtain ⟨L, hL_fd, hL_det⟩ := localization_jacobian_bound hlam hlamLam hc_pos hα_pos
      hp_min_pos hK_pos hCG_def hCH_def hCdet_def hux hx.2.1 hx.2.2.1 hx.2.2.2
    exact ⟨L, hL_fd.hasFDerivWithinAt, hL_det⟩
  -- Step 4: Area formula gives `Vρ ≤ C_det * δ^n ≤ Vρ / 2`, contradiction!
  choose Lf hLf_fd hLf_det using fun (x : A') => hT_fderiv x.1 x.2
  classical
  let f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun x => if hx : x ∈ A' then Lf ⟨x, hx⟩ else 0
  have hf'_fd : ∀ x ∈ A', HasFDerivWithinAt T (f' x) A' x := fun x hx => by
    simp only [f', hx]; exact hLf_fd ⟨x, hx⟩
  have hmeas_pucci : AEStronglyMeasurable
      (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (volume.restrict Uγ) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam hUγ_open hu_c2).sup
      continuousOn_const).aestronglyMeasurable hUγ_open.measurableSet
  have hcontra : ENNReal.ofReal Vρ ≤ ENNReal.ofReal (C_det * δ ^ n) :=
    calc ENNReal.ofReal Vρ = volume (ball (0 : EuclideanSpace ℝ (Fin n)) (ρ / 2)) := hVρ_eq.symm
      _ ≤ volume (T '' A') := measure_mono hsurj
      _ ≤ ∫⁻ x in A', ENNReal.ofReal |((f' x).toLinearMap).det| ∂volume :=
          addHaar_image_le_lintegral_abs_det_fderiv volume hA'_meas hf'_fd
      _ ≤ ∫⁻ x in A', ENNReal.ofReal C_det *
            ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n ∂volume := by
          refine setLIntegral_mono_ae' hA'_meas (Filter.Eventually.of_forall fun x hx => ?_)
          simp only [f', hx]
          rw [← ENNReal.ofReal_pow (le_max_right _ _) n, ← ENNReal.ofReal_mul hCdet_pos.le]
          exact ENNReal.ofReal_le_ofReal (hLf_det ⟨x, hx⟩)
      _ = ENNReal.ofReal C_det *
            ∫⁻ x in A', ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n
              ∂volume := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C_det *
            (eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
              (ENNReal.ofReal (n : ℝ)) (volume.restrict Uγ)) ^ n := by
          gcongr
          exact setLIntegral_pow_le_eLpNorm_pow hUγ_open.measurableSet (fun _ hx => hx.1)
            (fun _ _ => le_max_right _ _) hmeas_pucci
      _ ≤ ENNReal.ofReal C_det * (ENNReal.ofReal δ) ^ n := by gcongr
      _ = ENNReal.ofReal (C_det * δ ^ n) := by
          rw [← ENNReal.ofReal_pow hδ_pos.le n, ← ENNReal.ofReal_mul hCdet_pos.le]
  have hδ_pow : C_det * δ ^ n ≤ Vρ / 2 := by
    have hpow : δ ^ n ≤ Vρ / (2 * C_det) :=
      calc δ ^ n ≤ ((Vρ / (2 * C_det)) ^ ((n : ℝ)⁻¹)) ^ n :=
            pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) n
        _ = ((Vρ / (2 * C_det)) ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
        _ = (Vρ / (2 * C_det)) ^ ((n : ℝ)⁻¹ * (n : ℝ)) := (Real.rpow_mul (by positivity) _ _).symm
        _ = Vρ / (2 * C_det) := by
            rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), Real.rpow_one]
    calc C_det * δ ^ n ≤ C_det * (Vρ / (2 * C_det)) := mul_le_mul_of_nonneg_left hpow hCdet_pos.le
      _ = Vρ / 2 := by field_simp [hCdet_pos.ne']
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcontra
  linarith

/-- **`(𝒫⁻_{λ,Λ}(D²u))₊` form of Lemma 3.9 (`lem:loc`, Localization Estimate)**: Given
ellipticity constants `0 < λ ≤ Λ` and `ρ ∈ (0, 1/2)`, there exist `δ ∈ (0, 1)` and `M ≥ 1` such that
any nonnegative `u ∈ C²(B₁)` with `‖(𝒫⁻_{λ,Λ}(D²u))₊‖_{L^n(B₁)} ≤ δ` and
`min_{\overline{B_{1/2}}} u ≤ 1` satisfies `min_{\overline{B_ρ}} u ≤ M`. -/
theorem localization_estimate_pucci {n : ℕ} [NeZero n] {lam Lam ρ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    ∃ δ M : ℝ, 0 < δ ∧ δ < 1 ∧ 1 ≤ M ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (∀ x ∈ ball 0 1, 0 ≤ u x) →
        eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
          (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        (∃ x ∈ closedBall 0 (1 / 2 : ℝ), u x ≤ 1) →
        ∃ x ∈ closedBall 0 ρ, u x ≤ M := by
  obtain ⟨δ, γ_loc, M, hδ0, hδ1, hγ_pos, hM1, hloc⟩ :=
    localization_estimate_large_grad (n := n) hlam hlamLam hρ0 hρ1
  refine ⟨δ, M, hδ0, hδ1, hM1, fun u hu_c2 hu_nn hlp hmin => ?_⟩
  refine hloc 0 ⟨le_rfl, hγ_pos.le⟩ u (hu_c2.of_le (by decide)) (hu_c2.mono fun _ hx => hx.1)
    hu_nn ?_ hmin
  have hsub : {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | (0 : ℝ) < ‖gradient u x‖} ⊆ ball 0 1 :=
    fun _ hx => hx.1
  exact le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)) hlp

/-- **`(𝒫⁻_{λ,Λ}(D²u))₊` form of Corollary 3.10 (`cor:mest`, Localized Measure Estimate)**:
Given ellipticity constants `0 < λ ≤ Λ` and `ρ ∈ (0, 1/2)`, there exist `δ, η ∈ (0, 1)` and
`M ≥ 1` such that any nonnegative `u ∈ C²(B₁)` with `‖(𝒫⁻_{λ,Λ}(D²u))₊‖_{L^n(B₁)} ≤ δ` and
`min_{\overline{B_{1/2}}} u ≤ 1` satisfies `|{u ≤ M} ∩ B_ρ| ≥ η |B_ρ|`. -/
theorem localized_measure_estimate_pucci {n : ℕ} [NeZero n] {lam Lam ρ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    ∃ δ η M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ M ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (∀ x ∈ ball 0 1, 0 ≤ u x) →
        eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
          (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        (∃ x ∈ closedBall 0 (1 / 2 : ℝ), u x ≤ 1) →
        ENNReal.ofReal η * volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) ≤
          volume ({x ∈ ball 0 ρ | u x ≤ M}) := by
  obtain ⟨δ₁, M₀, hδ₁0, hδ₁1, hM₀1, hloc⟩ :=
    localization_estimate_pucci (n := n) hlam hlamLam (half_pos hρ0) (by linarith)
  obtain ⟨δ₂, θ, η₀, hδ₂0, hδ₂1, hθ0, hθ1, hη₀0, hη₀1, habp⟩ :=
    measure_estimate_abp_pucci (n := n) hlam hlamLam
  set V₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ))).toReal
  have hV₁_vol := volume_ball_pos_and_lt_top (0 : EuclideanSpace ℝ (Fin n)) one_pos
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos hV₁_vol.1.ne' hV₁_vol.2.ne
  have hV₁_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ)) = ENNReal.ofReal V₁ :=
    (ENNReal.ofReal_toReal hV₁_vol.2.ne).symm
  set δ : ℝ := min δ₁ δ₂
  set M : ℝ := M₀ / θ
  set η : ℝ := min (1 / 2) (η₀ / ((2 : ℝ) ^ n * V₁))
  have hδ_pos : 0 < δ := lt_min hδ₁0 hδ₂0
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) hδ₁1
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hM_ge1 : 1 ≤ M := (one_le_div hθ0).2 (by linarith)
  refine ⟨δ, η, M, hδ_pos, hδ_lt1, hη_pos, hη_lt1, hM_ge1, ?_⟩
  intro u hu_c2 hu_nn hlp hmin
  have hlp₁ : eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ₁ :=
    hlp.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  obtain ⟨x₀, hx₀_cb, hux₀⟩ := hloc u hu_c2 hu_nn hlp₁ hmin
  have hρ2_pos : 0 < ρ / 2 := half_pos hρ0
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => (ρ / 2) • z + x₀
  have hφ_ball : φ '' ball 0 1 = ball x₀ (ρ / 2) := by
    simpa [φ] using image_affine_ball x₀ hρ2_pos 1
  have hball_sub_ρ : ball x₀ (ρ / 2) ⊆ ball 0 ρ := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_closedBall_zero_iff] at hx₀_cb
    rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < ρ / 2 + ρ / 2 := by linarith
      _ = ρ := add_halves ρ
  have hball_sub_1 : ball x₀ (ρ / 2) ⊆ ball 0 1 :=
    hball_sub_ρ.trans (ball_subset_ball (by linarith))
  set a : ℝ := θ / M₀
  have ha_pos : 0 < a := div_pos hθ0 (lt_of_lt_of_le one_pos hM₀1)
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => a * u (φ z)
  have hφ_c2 : ContDiff ℝ 2 φ := (contDiff_id.const_smul (ρ / 2)).add contDiff_const
  have hv_c2 : ContDiffOn ℝ 2 v (ball 0 1) :=
    contDiffOn_const.mul
      (hu_c2.comp hφ_c2.contDiffOn fun z hz => hball_sub_1 (hφ_ball ▸ ⟨z, hz, rfl⟩))
  have hv_nn : ∀ z ∈ ball 0 1, 0 ≤ v z := fun z hz =>
    mul_nonneg ha_pos.le (hu_nn (φ z) (hball_sub_1 (hφ_ball ▸ ⟨z, hz, rfl⟩)))
  have hv0 : v 0 ≤ θ := by
    simp only [v, φ, smul_zero, zero_add, a]
    calc (θ / M₀) * u x₀ ≤ (θ / M₀) * M₀ := mul_le_mul_of_nonneg_left hux₀ ha_pos.le
      _ = θ := div_mul_cancel₀ θ (by linarith)
  -- Rescale the `L^n` norm of `(𝒫⁻(D²v))₊`.
  have hhess_v : ∀ z ∈ ball 0 1,
      hessianMatrix v z = (a * (ρ / 2) ^ 2) • hessianMatrix u (φ z) := fun z hz => by
    have hu_at : ContDiffAt ℝ 2 u (φ z) :=
      hu_c2.contDiffAt (isOpen_ball.mem_nhds (hball_sub_1 (hφ_ball ▸ ⟨z, hz, rfl⟩)))
    have hcomp_at : ContDiffAt ℝ 2 (fun w => u (φ w)) z := hu_at.comp z hφ_c2.contDiffAt
    have hsmul_hess : hessianMatrix (fun w => a * u (φ w)) z =
        a • hessianMatrix (fun w => u (φ w)) z := by
      have hfd1 : fderiv ℝ (fun w => a * u (φ w)) =ᶠ[𝓝 z]
          fun w => a • fderiv ℝ (fun t => u (φ t)) w := by
        filter_upwards [hcomp_at.eventually (by simp)] with w hw
        exact fderiv_const_mul (hw.differentiableAt (by decide)) a
      have hfd2 : fderiv ℝ (fderiv ℝ (fun w => a * u (φ w))) z =
          a • fderiv ℝ (fderiv ℝ (fun w => u (φ w))) z := by
        rw [hfd1.fderiv_eq]
        have hdiff := (hcomp_at.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
        exact fderiv_const_smul hdiff a
      ext i j; simp [hessianMatrix_apply, hfd2]
    rw [show v = fun w => a * u (φ w) from rfl, hsmul_hess, hessianMatrix_comp_affine hu_at,
      smul_smul]
  have hv_lp : eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix v z)) 0)
      (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ₂ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
    have hp_eq : ENNReal.ofReal (n : ℝ) = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
    have hp0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have hptop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    have hv_meas : AEStronglyMeasurable
        (fun z => max (pucciMin lam Lam (hessianMatrix v z)) 0) (volume.restrict (ball 0 1)) :=
      ((continuousOn_pucciMin_hessian hlam hlamLam isOpen_ball hv_c2).sup
        continuousOn_const).aestronglyMeasurable isOpen_ball.measurableSet
    have hu_meas : AEStronglyMeasurable
        (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0) (volume.restrict (ball 0 1)) :=
      ((continuousOn_pucciMin_hessian hlam hlamLam isOpen_ball hu_c2).sup
        continuousOn_const).aestronglyMeasurable isOpen_ball.measurableSet
    have hφ_fd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        HasFDerivWithinAt φ ((ρ / 2) • ContinuousLinearMap.id ℝ _) (ball 0 1) z := fun z _ =>
      (((hasFDerivAt_id z).const_smul (ρ / 2)).add_const x₀).hasFDerivWithinAt
    have hφ_inj : Set.InjOn φ (ball 0 1) := fun z₁ _ z₂ _ heq =>
      smul_right_injective _ hρ2_pos.ne' (add_right_cancel heq)
    have hdet_φ :
        |(((ρ / 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).toLinearMap).det| =
        (ρ / 2) ^ n := by
      change |(LinearMap.det ((ρ / 2) • LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))))| = _
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
        abs_of_pos (pow_pos hρ2_pos n)]
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      isOpen_ball.measurableSet hφ_fd hφ_inj
      (fun y => ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u y)) 0) ^ n)
    rw [hφ_ball] at hcov
    have hcov' : ENNReal.ofReal ((ρ / 2) ^ n) *
        ∫⁻ z in ball 0 1, ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u (φ z))) 0) ^ n
          ∂volume =
        ∫⁻ y in ball x₀ (ρ / 2),
          ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u y)) 0) ^ n ∂volume := by
      rw [hcov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z _ => ?_
      rw [hdet_φ]
    have hint_v : ∫⁻ z in ball 0 1,
        ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix v z)) 0) ^ n ∂volume ≤
        ENNReal.ofReal (δ₂ ^ n) := by
      have hcongr : ∫⁻ z in ball 0 1,
          ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix v z)) 0) ^ n ∂volume =
          ENNReal.ofReal ((a * (ρ / 2) ^ 2) ^ n) *
            ∫⁻ z in ball 0 1,
              ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u (φ z))) 0) ^ n ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun isOpen_ball.measurableSet fun z hz => ?_
        have hmax : max (a * (ρ / 2) ^ 2 * pucciMin lam Lam (hessianMatrix u (φ z))) 0 =
            a * (ρ / 2) ^ 2 * max (pucciMin lam Lam (hessianMatrix u (φ z))) 0 := by
          rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
        rw [hhess_v z hz, pucciMin_smul_of_nonneg hlamLam (by positivity), hmax,
          ENNReal.ofReal_mul (by positivity), mul_pow, ← ENNReal.ofReal_pow (by positivity) n]
      have hscale : (a * (ρ / 2) ^ 2) ^ n = (a * (ρ / 2)) ^ n * (ρ / 2) ^ n := by
        rw [← mul_pow]; congr 1; ring
      have haρ_le1 : (a * (ρ / 2)) ^ n ≤ 1 := by
        refine pow_le_one₀ (by positivity) ?_
        have h1 : a ≤ 1 := (div_le_one (lt_of_lt_of_le one_pos hM₀1)).2 (by linarith)
        nlinarith
      rw [hcongr, hscale, ENNReal.ofReal_mul (by positivity), mul_assoc, hcov']
      calc ENNReal.ofReal ((a * (ρ / 2)) ^ n) *
              ∫⁻ y in ball x₀ (ρ / 2),
                ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u y)) 0) ^ n ∂volume
          ≤ ENNReal.ofReal 1 *
              (eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
                (ENNReal.ofReal (n : ℝ)) (volume.restrict (ball 0 1))) ^ n := by
            gcongr
            exact setLIntegral_pow_le_eLpNorm_pow isOpen_ball.measurableSet hball_sub_1
              (fun _ _ => le_max_right _ _) hu_meas
        _ ≤ 1 * (ENNReal.ofReal δ) ^ n := by rw [ENNReal.ofReal_one]; gcongr
        _ ≤ ENNReal.ofReal (δ₂ ^ n) := by
            rw [one_mul, ← ENNReal.ofReal_pow hδ_pos.le n]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) n)
    rw [hp_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hv_meas]
    simp only [ENNReal.toReal_natCast, one_div]
    have hcongr_e : ∫⁻ z in ball 0 1,
        ‖max (pucciMin lam Lam (hessianMatrix v z)) 0‖ₑ ^ (n : ℝ) ∂volume =
        ∫⁻ z in ball 0 1,
          ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix v z)) 0) ^ n ∂volume :=
      setLIntegral_congr_fun isOpen_ball.measurableSet fun z _ => by
        rw [ENNReal.rpow_natCast, Real.eNorm_eq_ofReal (le_max_right _ _)]
    rw [hcongr_e]
    calc (∫⁻ z in ball 0 1,
            ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix v z)) 0) ^ n ∂volume) ^ (n : ℝ)⁻¹
        ≤ (ENNReal.ofReal (δ₂ ^ n)) ^ (n : ℝ)⁻¹ := ENNReal.rpow_le_rpow hint_v (by positivity)
      _ = ENNReal.ofReal δ₂ := by
          rw [ENNReal.ofReal_pow hδ₂0.le n, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            mul_inv_cancel₀ hn_pos.ne', ENNReal.rpow_one]
  -- Apply `measure_estimate_abp_pucci` to `v` and push forward `{v ≤ 1}` via `φ`.
  have hv_vol : ENNReal.ofReal η₀ ≤ volume ({z ∈ ball 0 1 | v z ≤ 1}) :=
    habp v hv_c2 hv_nn hv_lp hv0
  have hpush_sub : φ '' {z ∈ ball 0 1 | v z ≤ 1} ⊆ {y ∈ ball 0 ρ | u y ≤ M} := by
    rintro _ ⟨z, ⟨hz, hvz⟩, rfl⟩
    refine ⟨hball_sub_ρ (hφ_ball ▸ ⟨z, hz, rfl⟩), ?_⟩
    simp only [v, a] at hvz
    have h1 : u (φ z) ≤ M₀ / θ := by
      have := mul_le_mul_of_nonneg_left hvz (div_nonneg (lt_of_lt_of_le one_pos hM₀1).le hθ0.le)
      have hcancel : (M₀ / θ) * ((θ / M₀) * u (φ z)) = u (φ z) := by
        field_simp [hθ0.ne', (lt_of_lt_of_le one_pos hM₀1).ne']
      linarith
    exact h1
  have hpush_vol : volume (φ '' {z ∈ ball 0 1 | v z ≤ 1}) =
      ENNReal.ofReal ((ρ / 2) ^ n) * volume ({z ∈ ball 0 1 | v z ≤ 1}) := by
    have htr : φ '' {z ∈ ball 0 1 | v z ≤ 1} =
        (fun w => w + x₀) '' ((ρ / 2) • {z ∈ ball 0 1 | v z ≤ 1}) := by
      ext y
      simp only [φ, Set.mem_image, Set.mem_smul_set]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(ρ / 2) • w, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, rfl⟩
    rw [htr, image_add_right, measure_preimage_add_right,
      Measure.addHaar_smul volume (ρ / 2), finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hρ2_pos n)]
  have hball_ρ : volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) =
      ENNReal.ofReal (ρ ^ n * V₁) := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      ⟨⟨stdE0, 0, fun h => by have := congr_arg norm h; simp [norm_stdE0] at this⟩⟩
    rw [Measure.addHaar_ball volume 0 hρ0.le, finrank_euclideanSpace_fin, hV₁_eq,
      ← ENNReal.ofReal_mul (pow_nonneg hρ0.le n)]
  calc ENNReal.ofReal η * volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ)
      ≤ ENNReal.ofReal (η₀ / ((2 : ℝ) ^ n * V₁)) * ENNReal.ofReal (ρ ^ n * V₁) := by
        rw [hball_ρ]; gcongr; exact min_le_right _ _
    _ = ENNReal.ofReal ((ρ / 2) ^ n) * ENNReal.ofReal η₀ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [div_pow]; field_simp [hV₁_pos.ne']
    _ ≤ ENNReal.ofReal ((ρ / 2) ^ n) * volume ({z ∈ ball 0 1 | v z ≤ 1}) := by gcongr
    _ = volume (φ '' {z ∈ ball 0 1 | v z ≤ 1}) := hpush_vol.symm
    _ ≤ volume ({x ∈ ball 0 ρ | u x ≤ M}) := measure_mono hpush_sub

/-- Pointwise domination `𝒫⁻_{λ,Λ}(D²u) ≤ f` by nonnegative `f` bounds the `L^n(B₁)` norm of
`(𝒫⁻_{λ,Λ}(D²u))₊` without requiring measurability of `f`. -/
private lemma eLpNorm_pucciMin_pos_le_of_le {lam Lam δ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (ball 0 1))
    (hf_nn : ∀ x ∈ ball 0 1, 0 ≤ f x)
    (hf_lp : eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ)
    (hpucci : ∀ x ∈ ball 0 1, pucciMin lam Lam (hessianMatrix u x) ≤ f x) :
    eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ := by
  have hmeas : AEStronglyMeasurable
      (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (volume.restrict (ball 0 1)) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam isOpen_ball hu_c2).sup
      continuousOn_const).aestronglyMeasurable isOpen_ball.measurableSet
  refine le_trans (eLpNorm_mono_ae hmeas ?_) hf_lp
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
    abs_of_nonneg (hf_nn x hx)]
  exact max_le (hpucci x hx) (hf_nn x hx)

/-- An open-ball infimum bound `\inf_{B_{1/2}} u ≤ 1` for `u ∈ C²(B₁)` yields a point
`x₀ ∈ \overline{B_{1/2}}` with `u x₀ ≤ 1`. -/
private lemma exists_closedBall_half_le_one_of_sInf_le_one
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_c2 : ContDiffOn ℝ 2 u (ball 0 1))
    (hinf : sInf (u '' ball 0 (1 / 2 : ℝ)) ≤ 1) :
    ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ), u x ≤ 1 := by
  have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ) ⊆ ball 0 1 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨x₀, hx₀_cb, hx₀_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ)).exists_isMinOn
      (nonempty_closedBall.2 (by norm_num)) (hu_c2.continuousOn.mono hcb_sub)
  have hne : (u '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ)).Nonempty :=
    ⟨u 0, 0, mem_ball_self (by norm_num), rfl⟩
  have hle_inf : u x₀ ≤ sInf (u '' ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2 : ℝ)) :=
    le_csInf hne fun _ ⟨z, hz, hy⟩ => hy ▸ hx₀_min (ball_subset_closedBall hz)
  exact ⟨x₀, hx₀_cb, hle_inf.trans hinf⟩

/-- **Lemma 3.9 (`lem:loc`, Localization Estimate)**: Given ellipticity constants `0 < λ ≤ Λ` and
`ρ ∈ (0, 1/2)`, there exist `δ ∈ (0, 1)` and `M ≥ 1` such that for any nonnegative `u ∈ C²(B₁)`
and nonnegative `f : B₁ → ℝ` with `‖f‖_{L^n(B₁)} ≤ δ` and `𝒫⁻_{λ,Λ}(D²u) ≤ f` in `B₁`, if
`\inf_{B_{1/2}} u ≤ 1` then `\inf_{B_ρ} u ≤ M`. -/
theorem localization_estimate {n : ℕ} [NeZero n] {lam Lam ρ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    ∃ δ M : ℝ, 0 < δ ∧ δ < 1 ∧ 1 ≤ M ∧
      ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (∀ x ∈ ball 0 1, 0 ≤ u x) →
        (∀ x ∈ ball 0 1, 0 ≤ f x) →
        eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        (∀ x ∈ ball 0 1, pucciMin lam Lam (hessianMatrix u x) ≤ f x) →
        sInf (u '' ball 0 (1 / 2 : ℝ)) ≤ 1 →
        sInf (u '' ball 0 ρ) ≤ M := by
  obtain ⟨δ, M, hδ0, hδ1, hM1, hloc⟩ :=
    localization_estimate_pucci (n := n) hlam hlamLam (half_pos hρ0) (by linarith)
  refine ⟨δ, M, hδ0, hδ1, hM1, fun u f hu_c2 hu_nn hf_nn hf_lp hpucci hinf => ?_⟩
  obtain ⟨x₀, hx₀_cb, hux₀⟩ := hloc u hu_c2 hu_nn
    (eLpNorm_pucciMin_pos_le_of_le hlam hlamLam hu_c2 hf_nn hf_lp hpucci)
    (exists_closedBall_half_le_one_of_sInf_le_one hu_c2 hinf)
  have hx₀_ball : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ :=
    closedBall_subset_ball (half_lt_self hρ0) hx₀_cb
  have hbdd : BddBelow (u '' ball (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
    ⟨0, fun _ ⟨y, hy, hyu⟩ => hyu ▸ hu_nn y (ball_subset_ball (by linarith) hy)⟩
  exact (csInf_le hbdd ⟨x₀, hx₀_ball, rfl⟩).trans hux₀

/-- **Corollary 3.10 (`cor:mest`, Localized Measure Estimate)**: Given ellipticity constants
`0 < λ ≤ Λ` and `ρ ∈ (0, 1/2)`, there exist `δ, η ∈ (0, 1)` and `M ≥ 1` such that for any
nonnegative `u ∈ C²(B₁)` and nonnegative `f : B₁ → ℝ` with `‖f‖_{L^n(B₁)} ≤ δ` and
`𝒫⁻_{λ,Λ}(D²u) ≤ f` in `B₁`, if `\inf_{B_{1/2}} u ≤ 1` then `|{u ≤ M} ∩ B_ρ| ≥ η |B_ρ|`. -/
theorem localized_measure_estimate {n : ℕ} [NeZero n] {lam Lam ρ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    ∃ δ η M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ M ∧
      ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (∀ x ∈ ball 0 1, 0 ≤ u x) →
        (∀ x ∈ ball 0 1, 0 ≤ f x) →
        eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        (∀ x ∈ ball 0 1, pucciMin lam Lam (hessianMatrix u x) ≤ f x) →
        sInf (u '' ball 0 (1 / 2 : ℝ)) ≤ 1 →
        ENNReal.ofReal η * volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) ≤
          volume ({x ∈ ball 0 ρ | u x ≤ M}) := by
  obtain ⟨δ, η, M, hδ0, hδ1, hη0, hη1, hM1, hmest⟩ :=
    localized_measure_estimate_pucci (n := n) hlam hlamLam hρ0 hρ1
  refine ⟨δ, η, M, hδ0, hδ1, hη0, hη1, hM1,
    fun u f hu_c2 hu_nn hf_nn hf_lp hpucci hinf => ?_⟩
  exact hmest u hu_c2 hu_nn
    (eLpNorm_pucciMin_pos_le_of_le hlam hlamLam hu_c2 hf_nn hf_lp hpucci)
    (exists_closedBall_half_le_one_of_sInf_le_one hu_c2 hinf)

end Localization

end Papers.arxiv_2401_14638
