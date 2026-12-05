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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2401_14638.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Aleksandrov Convex Estimate and ABP Measure Estimate

This module formalizes the Aleksandrov and Aleksandrov–Bakelman–Pucci (ABP) measure estimates of
Section 3 of Héctor A. Chang-Lara, *A Visual Approach to the Regularity Theory for Fully Nonlinear
Elliptic Equations* (`arXiv:2401.14638v2`), under standard Lean axioms:

- `aleksandrov_convex_estimate`: Aleksandrov's lemma for convex functions vanishing on the
  boundary of a bounded convex open domain (Lemma 3.7).
- `measure_estimate_abp` (and `(ℳ⁻_{λ,Λ}(D²u))₊` form `measure_estimate_abp_pucci`):
  sliding-paraboloids ABP measure estimate (Lemma 3.8).

The barrier localization estimate (Lemma 3.9) and localized measure estimate (Corollary 3.10) are
formalized in `Papers.«arxiv-2401.14638».MeasureEstimates`.
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix Topology Pointwise
open MeasureTheory Metric Set TauCeti.PDE

/-! ### Private Linear-Algebra, Calculus, and Measure Helpers -/

section Helpers

variable {n : ℕ}

/-- Standard unit vector `e₀` in `EuclideanSpace ℝ (Fin n)` when `n ≠ 0`. -/
private noncomputable def stdE0 [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (0 : Fin n) (1 : ℝ)

private lemma norm_stdE0 [NeZero n] : ‖(stdE0 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [stdE0]

/-- Householder reflection linear map about the hyperplane orthogonal to `e₁ - stdE0`. -/
private noncomputable def householderMap [NeZero n] (e₁ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  if e₁ = stdE0 then LinearMap.id
  else
    let w : EuclideanSpace ℝ (Fin n) := e₁ - stdE0
    LinearMap.id - (2 / ‖w‖ ^ 2) • (innerSL ℝ w).toLinearMap.smulRight w

private lemma householderMap_apply_ne [NeZero n] {e₁ : EuclideanSpace ℝ (Fin n)}
    (h : e₁ ≠ stdE0) (v : EuclideanSpace ℝ (Fin n)) :
    householderMap e₁ v = v - ((2 / ‖e₁ - stdE0‖ ^ 2) * ⟪e₁ - stdE0, v⟫) • (e₁ - stdE0) := by
  simp [householderMap, ite_eq_right_iff.mpr (fun heq => absurd heq h), mul_smul, inner_sub_left]

/-- Householder linear isometry equivalence sending `stdE0` to any given unit vector `e₁`. -/
private noncomputable def householderTo [NeZero n] (e₁ : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toLinearEquiv := LinearEquiv.ofInvolutive (householderMap e₁) fun v => by
      by_cases h : e₁ = stdE0
      · simp [householderMap, h]
      · set w := e₁ - stdE0
        have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
        rw [householderMap_apply_ne h, householderMap_apply_ne h, inner_sub_right,
          inner_smul_right, real_inner_self_eq_norm_sq]
        have hcoef : (2 / ‖w‖ ^ 2) * (⟪w, v⟫ - (2 / ‖w‖ ^ 2) * ⟪w, v⟫ * ‖w‖ ^ 2) =
            -((2 / ‖w‖ ^ 2) * ⟪w, v⟫) := by field_simp [hw]; ring
        rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    norm_map' := fun v => by
      change ‖householderMap e₁ v‖ = ‖v‖
      by_cases h : e₁ = stdE0
      · simp [householderMap, h]
      · set w := e₁ - stdE0
        have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
        have hsq : ‖householderMap e₁ v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [householderMap_apply_ne h, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
            sq_abs, inner_smul_right, real_inner_comm v w]
          field_simp [hw]; ring
        nlinarith [norm_nonneg (householderMap e₁ v), norm_nonneg v] }

private lemma householderTo_stdE0 [NeZero n] {e₁ : EuclideanSpace ℝ (Fin n)} (he₁ : ‖e₁‖ = 1) :
    householderTo e₁ stdE0 = e₁ := by
  change householderMap e₁ stdE0 = e₁
  by_cases h : e₁ = stdE0
  · simp [householderMap, h]
  · set w : EuclideanSpace ℝ (Fin n) := e₁ - stdE0
    have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h)
    have hinner : ⟪w, stdE0⟫ = -(‖w‖ ^ 2 / 2) := by
      have hsq : ‖w‖ ^ 2 = 2 - 2 * ⟪e₁, stdE0⟫ := by
        simp only [w, norm_sub_sq_real, he₁, norm_stdE0]; ring
      have h1 : ⟪w, stdE0⟫ = ⟪e₁, stdE0⟫ - 1 := by
        simp only [w, inner_sub_left, real_inner_self_eq_norm_sq, norm_stdE0]; ring
      linarith
    rw [householderMap_apply_ne h, hinner]
    have hcoef : (2 / ‖w‖ ^ 2) * -(‖w‖ ^ 2 / 2) = -1 := by field_simp [hw]
    rw [hcoef, neg_one_smul, sub_neg_eq_add]
    simp

/-- For `u` twice continuously differentiable at `x`, `fderiv ℝ (gradient u) x` has matrix
`(hessianMatrix u x)` in the standard orthonormal basis. -/
private lemma inner_fderiv_gradient_single {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    ⟪fderiv ℝ (gradient u) x (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ =
      hessianMatrix u x i j := by
  have hgrad_eq : gradient u = fun y =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u y) := by
    ext y; rfl
  have hL : HasFDerivAt (gradient u)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ u) x)) x := by
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
      |>.hasFDerivAt.comp x (hu.hasFDerivAt_fderiv (by decide))
  rw [hL.fderiv, ContinuousLinearMap.comp_apply, hessianMatrix_apply]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)), EuclideanSpace.single j 1⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]

/-- Matrix entries of a linear map on `EuclideanSpace ℝ (Fin n)` in the standard basis. -/
private lemma toMatrix_basisFun_apply (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L i j =
      ⟪L (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [LinearMap.toMatrix_apply, b.coe_toBasis]
  have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by simp [b]
  have hrepr : ∀ v : EuclideanSpace ℝ (Fin n),
      b.toBasis.repr v i = ⟪v, EuclideanSpace.single i 1⟫ := fun v => by
    have h1 : b.toBasis.repr v i = (b.repr v).ofLp i := by simp [OrthonormalBasis.toBasis]
    rw [h1, b.repr_apply_apply]
    simp [b, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  rw [hrepr, hbj]

/-- Determinant of `fderiv ℝ (gradient u) x` equals `(hessianMatrix u x).det`. -/
private lemma det_fderiv_gradient {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    ((fderiv ℝ (gradient u) x).toLinearMap).det = (hessianMatrix u x).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (fderiv ℝ (gradient u) x).toLinearMap =
      hessianMatrix u x := by
    ext i j
    rw [toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe, inner_fderiv_gradient_single hu j i]
    exact (hessianMatrix_isSymm hu).apply i j
  rw [hmat]

/-- Determinant of `I + fderiv ℝ (gradient u) x` equals `(1 + hessianMatrix u x).det`. -/
private lemma det_id_add_fderiv_gradient {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        fderiv ℝ (gradient u) x).toLinearMap).det =
      (1 + hessianMatrix u x).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) +
        fderiv ℝ (gradient u) x).toLinearMap = 1 + hessianMatrix u x := by
    ext i j
    rw [toMatrix_basisFun_apply, Matrix.add_apply, Matrix.one_apply]
    simp only [ContinuousLinearMap.coe_coe, add_apply,
      ContinuousLinearMap.id_apply, inner_add_left, inner_fderiv_gradient_single hu j i,
      EuclideanSpace.inner_single_left]
    rw [(hessianMatrix_isSymm hu).apply i j]
    by_cases hij : i = j <;> simp [hij]
  rw [hmat]

/-- Elementary Leibniz determinant bound `|det L| ≤ n! * ‖L‖^n` on `EuclideanSpace ℝ (Fin n)`. -/
theorem abs_det_le_factorial_mul_norm_pow
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    |(L.toLinearMap).det| ≤ (Nat.factorial n : ℝ) * ‖L‖ ^ n := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
  have hentry : ∀ i j : Fin n, |LinearMap.toMatrix b b L.toLinearMap i j| ≤ ‖L‖ := fun i j => by
    rw [toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe]
    calc |⟪L (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫|
        ≤ ‖L (EuclideanSpace.single j 1)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖L (EuclideanSpace.single j 1)‖ := by simp
      _ ≤ ‖L‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := L.le_opNorm _
      _ = ‖L‖ := by simp
  calc |∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ • ∏ i : Fin n, LinearMap.toMatrix b b L.toLinearMap (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n),
          |Equiv.Perm.sign σ • ∏ i : Fin n, LinearMap.toMatrix b b L.toLinearMap (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ‖L‖ ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsignR : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsignR, one_mul, Finset.abs_prod]
        calc ∏ i : Fin n, |LinearMap.toMatrix b b L.toLinearMap (σ i) i|
            ≤ ∏ _i : Fin n, ‖L‖ :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hentry (σ i) i)
          _ = ‖L‖ ^ n := by simp
    _ = (Nat.factorial n : ℝ) * ‖L‖ ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Lower bound on eigenvalues from a Loewner lower bound `(-K) • 1 ≤ M`. -/
theorem eigenvalues_ge_of_neg_smul_one_le {K : ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hle : (-K) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ M) (k : Fin n) :
    -K ≤ hM.eigenvalues k := by
  have hpsd : (M - (-K) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rwa [← Matrix.nonneg_iff_posSemidef, sub_nonneg]
  let v : Fin n → ℝ := (hM.eigenvectorBasis k).ofLp
  have hv_norm : ∑ i : Fin n, v i * v i = 1 := by
    have h2 : ⟪hM.eigenvectorBasis k, hM.eigenvectorBasis k⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 k, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa [v, dotProduct] using h2
  have hquad : 0 ≤ star v ⬝ᵥ ((M - (-K) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpsd).2 v
  have hcalc : star v ⬝ᵥ ((M - (-K) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) =
      hM.eigenvalues k - (-K) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hM.mulVec_eigenvectorBasis k, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul, dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
    rw [hv_norm, mul_one, mul_one]
  linarith

/-- Operator norm bound for `fderiv ℝ (gradient u) x` in terms of an eigenvalue bound. -/
theorem opNorm_fderiv_gradient_le {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x)
    (hM : (hessianMatrix u x).IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (heig : ∀ k : Fin n, |hM.eigenvalues k| ≤ B) :
    ‖fderiv ℝ (gradient u) x‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  have hvec : ∀ (w : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      (fderiv ℝ (gradient u) x w).ofLp i = (hessianMatrix u x *ᵥ w.ofLp) i := fun w i => by
    have hw : w = ∑ j : Fin n, w.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    calc (fderiv ℝ (gradient u) x w).ofLp i
        = ⟪fderiv ℝ (gradient u) x w, EuclideanSpace.single i 1⟫ := by
          simp [EuclideanSpace.inner_single_right]
      _ = ∑ j : Fin n, w.ofLp j * hessianMatrix u x j i := by
          conv_lhs => rw [hw]
          simp only [map_sum, map_smul, sum_inner, inner_smul_left, RCLike.conj_to_real,
            inner_fderiv_gradient_single hu]
      _ = ∑ j : Fin n, hessianMatrix u x i j * w.ofLp j :=
          Finset.sum_congr rfl fun j _ => by rw [(hessianMatrix_isSymm hu).apply j i, mul_comm]
      _ = (hessianMatrix u x *ᵥ w.ofLp) i := rfl
  let b := hM.eigenvectorBasis
  have hv_exp : v = ∑ k : Fin n, ⟪b k, v⟫ • b k := (b.sum_repr' v).symm
  have hLv : fderiv ℝ (gradient u) x v = ∑ k : Fin n, (hM.eigenvalues k * ⟪b k, v⟫) • b k := by
    have hLb : ∀ k : Fin n, fderiv ℝ (gradient u) x (b k) = hM.eigenvalues k • b k := fun k => by
      ext i; rw [hvec (b k) i, hM.mulVec_eigenvectorBasis k]; simp [b]
    conv_lhs => rw [hv_exp]
    simp only [map_sum, map_smul, hLb, smul_smul, mul_comm]
  have hsq : ‖fderiv ℝ (gradient u) x v‖ ^ 2 ≤ (B * ‖v‖) ^ 2 := by
    have hlhs :
        ‖fderiv ℝ (gradient u) x v‖ ^ 2 = ∑ k : Fin n, (hM.eigenvalues k * ⟪b k, v⟫) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq, hLv]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [b.repr_apply_apply, inner_sum]
      have hsum : ∑ j : Fin n, ⟪b k, (hM.eigenvalues j * ⟪b j, v⟫) • b j⟫ =
          hM.eigenvalues k * ⟪b k, v⟫ := by
        rw [Finset.sum_eq_single k]
        · rw [inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k]; ring
        · intro j _ hjk
          rw [inner_smul_right, b.orthonormal.2 hjk.symm, mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hsum, Real.norm_eq_abs, sq_abs]
    have hrhs : ‖v‖ ^ 2 = ∑ k : Fin n, ⟪b k, v⟫ ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hlhs, mul_pow, hrhs, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_pow]
    have hk : (hM.eigenvalues k) ^ 2 ≤ B ^ 2 := by
      nlinarith [heig k, abs_nonneg (hM.eigenvalues k), sq_abs (hM.eigenvalues k)]
    exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
  nlinarith [norm_nonneg (fderiv ℝ (gradient u) x v), mul_nonneg hB (norm_nonneg v)]

/-- Continuity of each entry of `hessianMatrix u` on an open set `U` where `u` is `C²`. -/
private lemma continuousOn_hessianMatrix_entry {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (i j : Fin n) : ContinuousOn (fun x => hessianMatrix u x i j) U := by
  have hcont2 := (hu.fderiv_of_isOpen hU (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2))
    |>.continuousOn_fderiv_of_isOpen hU (by decide : (1 : WithTop ℕ∞) ≤ 1)
  have h2 : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) U :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (EuclideanSpace.single i 1)).continuous.comp_continuousOn hcont2))
  exact h2.congr fun x _ => hessianMatrix_apply u x i j

/-- Continuity of `x ↦ pucciMin lam Lam (hessianMatrix u x)` on an open set `U` where
`u` is `C²`. -/
theorem continuousOn_pucciMin_hessian {lam Lam : ℝ} (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) :
    ContinuousOn (fun x => pucciMin lam Lam (hessianMatrix u x)) U := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  have hK_pos : 0 < Lam * ((n : ℝ) ^ 3 + 1) := by positivity
  set η : ℝ := ε / (Lam * ((n : ℝ) ^ 3 + 1))
  have hη_pos : 0 < η := div_pos hε hK_pos
  have hent : ∀ i j : Fin n, ∃ δ > 0, ∀ y ∈ U, dist y x < δ →
      |hessianMatrix u y i j - hessianMatrix u x i j| < η := fun i j => by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1
      (continuousOn_hessianMatrix_entry hU hu i j x hx) η hη_pos
    exact ⟨δ, hδ, fun y hy hdist => by simpa [Real.dist_eq] using h hy hdist⟩
  choose δf hδf_pos hδf using hent
  have hfin : (Finset.univ : Finset (Fin n × Fin n)).Nonempty ∨ n = 0 := by
    by_cases hn : n = 0
    · exact Or.inr hn
    · exact Or.inl ⟨(⟨0, Nat.pos_of_ne_zero hn⟩, ⟨0, Nat.pos_of_ne_zero hn⟩), Finset.mem_univ _⟩
  rcases hfin with hne | rfl
  · set δ := (Finset.univ : Finset (Fin n × Fin n)).inf' hne fun p => δf p.1 p.2
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).2 fun p _ => hδf_pos p.1 p.2
    refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
    have hbd : ∀ i j : Fin n, |hessianMatrix u y i j - hessianMatrix u x i j| < η := fun i j =>
      hδf i j y hy (lt_of_lt_of_le hdist (Finset.inf'_le (f := fun p : Fin n × Fin n => δf p.1 p.2)
        (Finset.mem_univ (i, j))))
    have hdiff : ∀ X Y : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |X i j - Y i j| ≤ η) →
        pucciMin lam Lam X - pucciMin lam Lam Y ≤ Lam * (n : ℝ) ^ 3 * η := fun X Y hXY => by
      have h1 := pucciMin_sub_pucciMin_le_pucciMax_sub hlamLam X Y
      have hle : coefficientSymmetricPart (X - Y) ≤
          ((n : ℝ) ^ 2 * η) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨(Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)).sub
          (isHermitian_coefficientSymmetricPart _), fun v => ?_⟩
        let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
        have hq : star v ⬝ᵥ ((((n : ℝ) ^ 2 * η) • (1 : Matrix (Fin n) (Fin n) ℝ) -
            coefficientSymmetricPart (X - Y)) *ᵥ v) =
            ((n : ℝ) ^ 2 * η) * ‖ξ‖ ^ 2 - (X - Y).toQuadraticForm' ξ := by
          rw [Matrix.sub_mulVec, dotProduct_sub]
          have hA : star v ⬝ᵥ ((((n : ℝ) ^ 2 * η) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) =
              ((n : ℝ) ^ 2 * η) * ‖ξ‖ ^ 2 := by
            rw [star_trivial, ← Matrix.toQuadraticForm'_apply]
            exact TauCeti.PDE.toQuadraticForm'_smul_one ((n : ℝ) ^ 2 * η) ξ
          have hB : star v ⬝ᵥ (coefficientSymmetricPart (X - Y) *ᵥ v) =
              (X - Y).toQuadraticForm' ξ := by
            rw [star_trivial, ← Matrix.toQuadraticForm'_apply]
            exact TauCeti.PDE.toQuadraticForm'_coefficientSymmetricPart (X - Y) ξ
          rw [hA, hB]
        rw [hq]
        have hup : (X - Y).toQuadraticForm' ξ ≤ ((n : ℝ) ^ 2 * η) * ‖ξ‖ ^ 2 := by
          calc (X - Y).toQuadraticForm' ξ
              ≤ ‖matrixBilinearForm (X - Y)‖ * ‖ξ‖ ^ 2 :=
                TauCeti.PDE.toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq (X - Y) ξ
            _ ≤ (∑ i : Fin n, ∑ j : Fin n, |(X - Y) i j|) * ‖ξ‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs _)
                  (sq_nonneg _)
            _ ≤ ((n : ℝ) ^ 2 * η) * ‖ξ‖ ^ 2 := by
                refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                calc ∑ i : Fin n, ∑ j : Fin n, |(X - Y) i j|
                    ≤ ∑ _i : Fin n, ∑ _j : Fin n, η :=
                      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hXY i j
                  _ = (n : ℝ) ^ 2 * η := by simp [sq]; ring
        linarith
      have hsym1 : coefficientSymmetricPart (((n : ℝ) ^ 2 * η) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
          ((n : ℝ) ^ 2 * η) • (1 : Matrix (Fin n) (Fin n) ℝ) :=
        coefficientSymmetricPart_eq_self_of_isSymm (Matrix.isSymm_one.smul _)
      have hmono : pucciMax lam Lam (X - Y) ≤
          pucciMax lam Lam (((n : ℝ) ^ 2 * η) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
        pucciMax_mono_of_le hlam.le hlamLam (by rw [hsym1]; exact hle)
      have hsmul : pucciMax lam Lam (((n : ℝ) ^ 2 * η) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
          ((n : ℝ) ^ 2 * η) * pucciMax lam Lam (1 : Matrix (Fin n) (Fin n) ℝ) :=
        pucciMax_smul_of_nonneg hlamLam (by positivity) _
      have hone : pucciMax lam Lam (1 : Matrix (Fin n) (Fin n) ℝ) = Lam * (n : ℝ) := by
        have htr : ∀ A ∈ pucciAdmissibleSet (Fin n) lam Lam, (A * 1).trace ≤ Lam * (n : ℝ) := by
          intro A hA
          rw [mul_one, Matrix.trace]
          simp only [Matrix.diag_apply]
          rw [mem_pucciAdmissibleSet_iff_toQuadraticForm'] at hA
          calc ∑ i : Fin n, A i i
              ≤ ∑ _i : Fin n, Lam := Finset.sum_le_sum fun i _ => by
                have hq := (hA.2 (EuclideanSpace.single i 1)).2
                have heq : A.toQuadraticForm' (EuclideanSpace.single i (1 : ℝ)) = A i i := by
                  rw [Matrix.toQuadraticForm'_apply]
                  simp [dotProduct, Matrix.mulVec]
                rw [heq] at hq
                simpa using hq
            _ = Lam * (n : ℝ) := by simp [mul_comm]
        obtain ⟨A, hA, hAeq⟩ := exists_mem_pucciAdmissibleSet_trace_eq_pucciMax hlamLam
          (1 : Matrix (Fin n) (Fin n) ℝ)
        have hle1 : pucciMax lam Lam (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Lam * (n : ℝ) := by
          rw [← hAeq]; exact htr A hA
        have hge1 : Lam * (n : ℝ) ≤ pucciMax lam Lam (1 : Matrix (Fin n) (Fin n) ℝ) := by
          have hmem := smul_one_mem_pucciAdmissibleSet (ι := Fin n) hlamLam le_rfl
          have := trace_mul_le_pucciMax hmem (1 : Matrix (Fin n) (Fin n) ℝ)
          simpa [Matrix.trace, Matrix.diag_apply, mul_comm] using this
        exact le_antisymm hle1 hge1
      rw [hsmul, hone] at hmono
      linarith
    have hlt : Lam * (n : ℝ) ^ 3 * η < ε := by
      have h1 : Lam * (n : ℝ) ^ 3 * η < Lam * ((n : ℝ) ^ 3 + 1) * η := by nlinarith
      have h2 : Lam * ((n : ℝ) ^ 3 + 1) * η = ε := by
        simp only [η]; field_simp [hK_pos.ne']
      linarith
    rw [Real.dist_eq, abs_lt]
    have hd1 := hdiff (hessianMatrix u y) (hessianMatrix u x) fun i j => (hbd i j).le
    have hd2 := hdiff (hessianMatrix u x) (hessianMatrix u y) fun i j => by
      rw [abs_sub_comm]; exact (hbd i j).le
    constructor <;> linarith
  · refine ⟨1, one_pos, fun y _ _ => ?_⟩
    simp [pucciMin_def, hε]

/-- Measurability of `{x ∈ U | (-K) • 1 ≤ hessianMatrix u x}` on an open set `U` where
`u ∈ C²(U)`. -/
theorem measurableSet_loewner_ge {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (K : ℝ) :
    MeasurableSet {x ∈ U | (-K) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x} := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ U | (-K) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x}
  have hcl_sub : IsClosed ((↑) ⁻¹' S : Set U) := by
    have heq : ((↑) ⁻¹' S : Set U) =
        ⋂ (v : Fin n → ℝ), {x : U |
          0 ≤ star v ⬝ᵥ ((hessianMatrix u x.1 - (-K) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v)} := by
      ext ⟨x, hx⟩
      simp only [S, mem_preimage, mem_ofPred_eq, mem_iInter]
      constructor
      · intro h v
        have hpsd : (hessianMatrix u x - (-K) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
          rw [← Matrix.nonneg_iff_posSemidef, sub_nonneg]; exact h.2
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpsd).2 v
      · intro hv
        refine ⟨hx, ?_⟩
        rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
        have hsym_u : (hessianMatrix u x).IsHermitian := by
          simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
            (hessianMatrix_isSymm (hu.contDiffAt (hU.mem_nhds hx))).eq
        exact ⟨hsym_u.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all _)), hv⟩
    rw [heq]
    have hcont_sum : ∀ (s : Finset (Fin n)) (g : Fin n → U → ℝ),
        (∀ k ∈ s, Continuous (g k)) → Continuous (fun x => ∑ k ∈ s, g k x) := by
      intro s g hg
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        have h1 : (fun x => ∑ k ∈ Finset.cons a s ha, g k x) =
            fun x => g a x + ∑ k ∈ s, g k x := by ext x; exact Finset.sum_cons _
        rw [h1]
        exact (hg a (Finset.mem_cons_self a s)).add
          (ih fun k hk => hg k (Finset.mem_cons_of_mem hk))
    refine isClosed_iInter fun v => isClosed_le continuous_const ?_
    simp only [dotProduct, Matrix.mulVec]
    refine hcont_sum Finset.univ _ fun i _ => continuous_const.mul ?_
    refine hcont_sum Finset.univ _ fun j _ => ?_
    have hij : Continuous (fun x : U => hessianMatrix u x.1 i j) :=
      (continuousOn_hessianMatrix_entry hU hu i j).domRestrict
    exact (hij.sub continuous_const).mul continuous_const
  rw [isClosed_induced_iff] at hcl_sub
  obtain ⟨F, hF_closed, hF_eq⟩ := hcl_sub
  have hS_eq : S = U ∩ F := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      have hmem : (⟨x, hx.1⟩ : U) ∈ ((↑) ⁻¹' F : Set U) := by rw [hF_eq]; exact hx
      exact hmem
    · rintro ⟨hxU, hxF⟩
      have hmem : (⟨x, hxU⟩ : U) ∈ ((↑) ⁻¹' S : Set U) := by rw [← hF_eq]; exact hxF
      exact hmem
  rw [show {x ∈ U | (-K) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x} = U ∩ F from hS_eq]
  exact hU.measurableSet.inter hF_closed.measurableSet

/-- Relating the `L^n` integral of a nonnegative function to `eLpNorm` of order `n`. -/
theorem setLIntegral_pow_le_eLpNorm_pow [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {s U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MeasurableSet U) (hsU : s ⊆ U) (hf_nonneg : ∀ x ∈ U, 0 ≤ f x)
    (hf_meas : AEStronglyMeasurable f (volume.restrict U)) :
    ∫⁻ x in s, ENNReal.ofReal (f x) ^ n ∂volume ≤
      (eLpNorm f (ENNReal.ofReal (n : ℝ)) (volume.restrict U)) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hp_eq : ENNReal.ofReal (n : ℝ) = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  have hp0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hptop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rw [hp_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf_meas]
  simp only [ENNReal.toReal_natCast, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ hn_pos.ne', ENNReal.rpow_one]
  refine le_trans (lintegral_mono_set hsU) ?_
  refine le_of_eq (setLIntegral_congr_fun hU fun x hx => ?_)
  rw [ENNReal.rpow_natCast, Real.eNorm_eq_ofReal (hf_nonneg x hx)]

/-- Positive finite volume of an open ball in `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_ball_pos_and_lt_top (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    0 < volume (ball x₀ r) ∧ volume (ball x₀ r) < ⊤ :=
  ⟨isOpen_ball.measure_pos volume (nonempty_ball.2 hr), measure_ball_lt_top⟩

end Helpers

/-! ### Lemma 3.7: Aleksandrov's Estimate for Convex Functions -/

section Aleksandrov

/-- Area-formula bound for the gradient image of a `C²` convex function on an open set `Ω`. -/
private lemma volume_image_gradient_le_lintegral_det_of_convexOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ_open : IsOpen Ω) (hu_c2 : ContDiffOn ℝ 2 u Ω) (hu_conv : ConvexOn ℝ Ω u) :
    volume (gradient u '' Ω) ≤ ∫⁻ y in Ω, ENNReal.ofReal (hessianMatrix u y).det ∂volume := by
  have hgrad_fderiv : ∀ y ∈ Ω,
      HasFDerivWithinAt (gradient u) (fderiv ℝ (gradient u) y) Ω y := fun y hy => by
    have huy : ContDiffAt ℝ 2 u y := hu_c2.contDiffAt (hΩ_open.mem_nhds hy)
    exact ((huy.gradient_right (m := 1) (by decide)).differentiableAt
      one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  calc volume (gradient u '' Ω)
      ≤ ∫⁻ y in Ω, ENNReal.ofReal |((fderiv ℝ (gradient u) y).toLinearMap).det| ∂volume :=
        addHaar_image_le_lintegral_abs_det_fderiv volume hΩ_open.measurableSet hgrad_fderiv
    _ = ∫⁻ y in Ω, ENNReal.ofReal (hessianMatrix u y).det ∂volume := by
        refine setLIntegral_congr_fun hΩ_open.measurableSet fun y hy => ?_
        have huy : ContDiffAt ℝ 2 u y := hu_c2.contDiffAt (hΩ_open.mem_nhds hy)
        rw [det_fderiv_gradient huy]
        have hpsd : (hessianMatrix u y).PosSemidef := by
          let aff : EuclideanSpace ℝ (Fin n) → ℝ := fun z => u y + ⟪gradient u y, z - y⟫
          have haff_c2 : ContDiffAt ℝ 2 aff y :=
            (contDiff_const.add ((innerSL ℝ (gradient u y)).contDiff.comp
              (contDiff_id.sub contDiff_const))).contDiffAt
          have hmin : IsLocalMin (fun z => u z - aff z) y := by
            filter_upwards [hΩ_open.mem_nhds hy] with z hz
            simp only [aff, sub_self, inner_zero_right, add_zero]
            have hdiff_t : HasDerivAt (fun t : ℝ => u (y + t • (z - y)))
                ⟪gradient u y, z - y⟫ 0 := by
              have h1 : HasDerivAt (fun t : ℝ => y + t • (z - y)) (z - y) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - y)).const_add y
              have h0 : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u y))
                  (y + (0 : ℝ) • (z - y)) := by
                simpa using (huy.differentiableAt (by decide)).hasGradientAt.hasFDerivAt
              exact h0.comp_hasDerivAt 0 h1
            have hslope : Filter.Tendsto (fun t : ℝ => (u (y + t • (z - y)) - u y) / t)
                (𝓝[>] 0) (𝓝 ⟪gradient u y, z - y⟫) := by
              simpa [smul_eq_mul, div_eq_inv_mul] using hdiff_t.tendsto_slope_zero_right
            have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (u (y + t • (z - y)) - u y) / t ≤ u z - u y := by
              filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
              have hcomb : (1 - t) • y + t • z = y + t • (z - y) := by
                rw [sub_smul, one_smul, smul_sub]; abel
              have hc := hu_conv.2 hy hz (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
              rw [hcomb] at hc
              simp only [smul_eq_mul] at hc
              rw [div_le_iff₀ ht.1]; linarith
            linarith [le_of_tendsto hslope hev]
          have hhess_aff : hessianMatrix aff y = 0 := by
            have hfd : fderiv ℝ aff = fun _ => innerSL ℝ (gradient u y) := by
              ext w v
              have h1 : HasFDerivAt aff (innerSL ℝ (gradient u y)) w := by
                simpa [aff] using ((innerSL ℝ (gradient u y)).hasFDerivAt.comp w
                  ((hasFDerivAt_id w).sub_const y)).const_add (u y)
              rw [h1.fderiv]
            ext i j; rw [hessianMatrix_apply, hfd, fderiv_const_apply]; simp
          have hle := hessianMatrix_le_of_isLocalMin huy haff_c2 hmin
          rwa [hhess_aff, Matrix.nonneg_iff_posSemidef] at hle
        rw [abs_of_nonneg hpsd.det_nonneg]

/-- **Lemma 3.7 (Aleksandrov's Lemma)**: There exists a dimensional constant `C ≥ 1` such that
for any bounded convex open set `Ω ⊆ ℝ^n` and any convex function `u ∈ C²(Ω) ∩ C(closure Ω)`
vanishing on `frontier Ω`, every `x ∈ Ω` satisfies
`|u(x)|^n / dist(x, ∂Ω) ≤ C * diam(Ω)^{n-1} * ∫_Ω det(D²u)`. -/
theorem aleksandrov_convex_estimate {n : ℕ} [NeZero n] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ Ω : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u Ω → ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
        (∀ z ∈ frontier Ω, u z = 0) →
        ∀ x ∈ Ω,
          ENNReal.ofReal (|u x| ^ n / Metric.infDist x (frontier Ω)) ≤
            ENNReal.ofReal (C * (Metric.diam Ω) ^ (n - 1)) *
              ∫⁻ y in Ω, ENNReal.ofReal (hessianMatrix u y).det ∂volume := by
  refine ⟨2 * (n : ℝ) ^ (n - 1), ?_, ?_⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 (NeZero.pos n)
    linarith [one_le_pow₀ hn1 (n := n - 1)]
  intro Ω hΩ_open hΩ_conv hΩ_bdd u hu_c2 hu_cont hu_conv hu_bdry x hx
  -- Step 1: `frontier Ω` is compact and nonempty, giving a closest boundary point `z₀`.
  have hcl_compact : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  have hfr_compact : IsCompact (frontier Ω) :=
    hcl_compact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfr_nonempty : (frontier Ω).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hcl_eq : closure Ω = Ω := subset_antisymm (fun z hz => by
      by_contra hnot
      exact Set.notMem_empty z (hemp ▸ (hΩ_open.frontier_eq.symm ▸ ⟨hz, hnot⟩))) subset_closure
    have hclopen : IsClopen Ω := ⟨closure_eq_iff_isClosed.1 hcl_eq, hΩ_open⟩
    rcases isClopen_iff.1 hclopen with h0 | huniv
    · exact absurd (h0 ▸ hx) (notMem_empty x)
    · rw [huniv] at hΩ_bdd
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
      have hmem : (|R| + 1) • (stdE0 : EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 R :=
        hR (mem_univ _)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_stdE0, mul_one] at hmem
      linarith [le_abs_self R]
  obtain ⟨z₀, hz₀_fr, hd_eq⟩ := hfr_compact.exists_infDist_eq_dist hfr_nonempty x
  set d : ℝ := Metric.infDist x (frontier Ω)
  have hz₀_not_Ω : z₀ ∉ Ω := (hΩ_open.frontier_eq ▸ hz₀_fr).2
  have hd_pos : 0 < d := by
    rw [hd_eq, dist_pos]; rintro rfl; exact hz₀_not_Ω hx
  have hball_sub : ball x d ⊆ Ω := by
    have hdisj : Disjoint (ball x d) (frontier Ω) := Set.disjoint_left.2 fun y hy hfr => by
      rw [mem_ball] at hy
      have hle : d ≤ dist y x := dist_comm y x ▸ Metric.infDist_le_dist_of_mem hfr
      linarith
    by_contra hnot
    obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.1 hnot
    have hcov : ball x d ⊆ Ω ∪ interior (Ωᶜ) := fun w hw => by
      by_cases hwΩ : w ∈ Ω
      · exact Or.inl hwΩ
      · right
        rw [interior_compl]
        intro hcl
        exact Set.disjoint_left.1 hdisj hw (hΩ_open.frontier_eq.symm ▸ ⟨hcl, hwΩ⟩)
    have hy_ic : y ∈ interior (Ωᶜ) := by
      rw [interior_compl]
      intro hcl
      exact Set.disjoint_left.1 hdisj hy_ball (hΩ_open.frontier_eq.symm ▸ ⟨hcl, hy_not⟩)
    rcases (convex_ball x d).isPreconnected Ω (interior (Ωᶜ)) hΩ_open isOpen_interior hcov
        ⟨x, mem_ball_self hd_pos, hx⟩ ⟨y, hy_ball, hy_ic⟩ with ⟨w, _, hwΩ, hwc⟩
    exact interior_subset hwc hwΩ
  set D : ℝ := Metric.diam Ω with hD_def
  have hD_cl : D = Metric.diam (closure Ω) := hD_def.trans (Metric.diam_closure Ω).symm
  have hd_le_D : d ≤ D := by
    rw [hd_eq, hD_cl]
    exact Metric.dist_le_diam_of_mem hΩ_bdd.closure (subset_closure hx)
      (frontier_subset_closure hz₀_fr)
  have hD_pos : 0 < D := lt_of_lt_of_le hd_pos hd_le_D
  -- Step 2: `u x ≤ 0` by intersecting `Ω` with a line through `x`.
  have hu_conv_cl : ConvexOn ℝ (closure Ω) u := by
    refine ⟨hΩ_conv.closure, fun a ha b hb s t hs ht hst => ?_⟩
    obtain ⟨an, han_mem, han_lim⟩ := mem_closure_iff_seq_limit.1 ha
    obtain ⟨bn, hbn_mem, hbn_lim⟩ := mem_closure_iff_seq_limit.1 hb
    have hcomb_lim : Filter.Tendsto (fun k => s • an k + t • bn k) Filter.atTop
        (𝓝 (s • a + t • b)) := (han_lim.const_smul s).add (hbn_lim.const_smul t)
    have hlim_u : ∀ {c : EuclideanSpace ℝ (Fin n)} {cn : ℕ → EuclideanSpace ℝ (Fin n)},
        (∀ k, cn k ∈ Ω) → Filter.Tendsto cn Filter.atTop (𝓝 c) → c ∈ closure Ω →
        Filter.Tendsto (fun k => u (cn k)) Filter.atTop (𝓝 (u c)) := fun hmem hlim hc =>
      (hu_cont.continuousWithinAt hc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Filter.Eventually.of_forall fun k => subset_closure (hmem k)))
    have hlhs := hlim_u (fun k => hΩ_conv (han_mem k) (hbn_mem k) hs ht hst) hcomb_lim
      (hΩ_conv.closure ha hb hs ht hst)
    have hrhs := ((hlim_u han_mem han_lim ha).const_mul s).add
      ((hlim_u hbn_mem hbn_lim hb).const_mul t)
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Filter.Eventually.of_forall fun k => hu_conv.2 (han_mem k) (hbn_mem k) hs ht hst)
  have hray : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      ∃ t : ℝ, 0 < t ∧ x + t • e ∈ frontier Ω := fun e he => by
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • e ∉ Ω}
    have hS_bdd : BddBelow S := ⟨0, fun _ h => h.1⟩
    have hS_ne : S.Nonempty := ⟨D + 1, by positivity, fun hmem => by
      have hdist := Metric.dist_le_diam_of_mem hΩ_bdd hmem hx
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        he, mul_one] at hdist
      linarith [hD_def]⟩
    have hS_closed : IsClosed S := isClosed_Ici.inter (hΩ_open.isClosed_compl.preimage
      (continuous_const.add (continuous_id.smul continuous_const)))
    set t : ℝ := sInf S
    have ht_mem : t ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h0 =>
      ht_mem.2 (by rw [← h0, zero_smul, add_zero]; exact hx)
    refine ⟨t, ht_pos, hΩ_open.frontier_eq.symm ▸ ⟨?_, ht_mem.2⟩⟩
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun k => x + ((1 - (1 : ℝ) / ((k : ℝ) + 2)) * t) • e, fun k => ?_, ?_⟩
    · by_contra hnot
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := (div_le_one hk).2 (by linarith)
      have hlt : (1 - (1 : ℝ) / ((k : ℝ) + 2)) * t < t := by
        nlinarith [div_pos one_pos hk]
      have hmem_s : (1 - (1 : ℝ) / ((k : ℝ) + 2)) * t ∈ S := ⟨by nlinarith, hnot⟩
      linarith [csInf_le hS_bdd hmem_s]
    · have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      have hlim : Filter.Tendsto (fun k : ℕ => (1 - (1 : ℝ) / ((k : ℝ) + 2)) * t)
          Filter.atTop (𝓝 t) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const t
      exact tendsto_const_nhds.add (hlim.smul_const e)
  have hux_nonpos : u x ≤ 0 := by
    obtain ⟨t₁, ht₁_pos, hy₁_fr⟩ := hray stdE0 norm_stdE0
    obtain ⟨t₂, ht₂_pos, hy₂_fr⟩ := hray (-stdE0) (by rw [norm_neg, norm_stdE0])
    have hsum_pos : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
    have hx_comb : (t₂ / (t₁ + t₂)) • (x + t₁ • stdE0) +
        (t₁ / (t₁ + t₂)) • (x + t₂ • (-stdE0)) = x := by
      have h1 : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by field_simp [hsum_pos.ne']; ring
      have h2 : t₂ / (t₁ + t₂) * t₁ + t₁ / (t₁ + t₂) * (-t₂) = 0 := by ring
      calc (t₂ / (t₁ + t₂)) • (x + t₁ • stdE0) + (t₁ / (t₁ + t₂)) • (x + t₂ • (-stdE0))
          = (t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂)) • x +
              (t₂ / (t₁ + t₂) * t₁ + t₁ / (t₁ + t₂) * (-t₂)) • stdE0 := by
            simp only [smul_add, smul_neg, smul_smul, add_smul]; module
        _ = x := by rw [h1, h2, one_smul, zero_smul, add_zero]
    have hconv := hu_conv_cl.2 (frontier_subset_closure hy₁_fr) (frontier_subset_closure hy₂_fr)
      (div_nonneg ht₂_pos.le hsum_pos.le) (div_nonneg ht₁_pos.le hsum_pos.le)
      (by field_simp [hsum_pos.ne']; ring)
    rw [hx_comb, hu_bdry _ hy₁_fr, hu_bdry _ hy₂_fr] at hconv
    simpa using hconv
  rcases eq_or_lt_of_le hux_nonpos with hux0 | hux_neg
  · rw [hux0, abs_zero, zero_pow (NeZero.ne n), zero_div, ENNReal.ofReal_zero]
    exact bot_le
  set h : ℝ := -u x with hh_def
  have hh_pos : 0 < h := neg_pos.2 hux_neg
  have habs_ux : |u x| = h := abs_of_neg hux_neg
  -- Step 3: Supporting hyperplane at `z₀` via geometric Hahn–Banach.
  set e₁ : EuclideanSpace ℝ (Fin n) := d⁻¹ • (z₀ - x)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hd_pos.le), ← dist_eq_norm, dist_comm,
      ← hd_eq, inv_mul_cancel₀ hd_pos.ne']
  have hsup : ∀ y ∈ closure Ω, ⟪e₁, y - x⟫ ≤ d := by
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩ_conv hΩ_open hz₀_not_Ω
    let v : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm f
    have hfv : ∀ y, f y = ⟪v, y⟫ := fun y => by simp [v, InnerProductSpace.toDual_symm_apply]
    have hv_ne : v ≠ 0 := fun hv0 => by
      have h1 := hf x hx; rw [hfv, hfv, hv0, inner_zero_left, inner_zero_left] at h1
      exact lt_irrefl 0 h1
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    have hball_ineq : ∀ r ∈ Set.Ioo (0 : ℝ) d, r * ‖v‖ < ⟪v, z₀ - x⟫ := fun r hr => by
      have hmem : x + (r * ‖v‖⁻¹) • v ∈ Ω := hball_sub (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (mul_nonneg hr.1.le (inv_nonneg.2 hv_pos.le)),
          mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one]
        exact hr.2)
      have hlt := hf _ hmem
      rw [hfv, hfv, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hlt
      rw [inner_sub_right]
      have heq : r * ‖v‖⁻¹ * ‖v‖ ^ 2 = r * ‖v‖ := by field_simp [hv_pos.ne']
      linarith
    have hge : d * ‖v‖ ≤ ⟪v, z₀ - x⟫ := by
      by_contra hlt
      push Not at hlt
      set r : ℝ := (d + ⟪v, z₀ - x⟫ / ‖v‖) / 2 with hr_def
      have hr1 : ⟪v, z₀ - x⟫ / ‖v‖ < d := (div_lt_iff₀ hv_pos).2 (by linarith)
      have hpos : 0 < ⟪v, z₀ - x⟫ := by
        have := hf x hx; rw [hfv, hfv] at this; rw [inner_sub_right]; linarith
      have hr_pos : 0 < r := by linarith [hr_def, div_pos hpos hv_pos]
      have hr_lt : r < d := by linarith [hr_def]
      have hbi := hball_ineq r ⟨hr_pos, hr_lt⟩
      have hrmul : r * ‖v‖ = (d * ‖v‖ + ⟪v, z₀ - x⟫) / 2 := by
        rw [hr_def]; field_simp [hv_pos.ne']
      linarith
    have hcs : ⟪v, z₀ - x⟫ ≤ ‖v‖ * d :=
      (real_inner_le_norm v (z₀ - x)).trans_eq (by rw [← dist_eq_norm, dist_comm, ← hd_eq])
    have heq_inner : ⟪v, z₀ - x⟫ = ‖v‖ * d := le_antisymm hcs (by linarith)
    have he₁_eq : e₁ = ‖v‖⁻¹ • v := by
      have hsq : ‖e₁ - ‖v‖⁻¹ • v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, he₁_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
        have h1 : ⟪e₁, ‖v‖⁻¹ • v⟫ = 1 := by
          simp only [e₁, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
          rw [real_inner_comm v (z₀ - x), heq_inner]
          field_simp [hd_pos.ne', hv_pos.ne']
        rw [h1]; ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (e₁ - ‖v‖⁻¹ • v)]))
    intro y hy
    obtain ⟨yn, hyn_mem, hyn_lim⟩ := mem_closure_iff_seq_limit.1 hy
    have hfy : ⟪v, y⟫ ≤ ⟪v, z₀⟫ := le_of_tendsto
      ((continuous_const.inner continuous_id).continuousAt.tendsto.comp hyn_lim)
      (Filter.Eventually.of_forall fun k => by
        have := (hf (yn k) (hyn_mem k)).le; rwa [hfv, hfv] at this)
    rw [he₁_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    have hdiff : ⟪v, y⟫ - ⟪v, x⟫ ≤ ‖v‖ * d := by
      rw [← heq_inner, inner_sub_right]; linarith
    calc ‖v‖⁻¹ * (⟪v, y⟫ - ⟪v, x⟫) ≤ ‖v‖⁻¹ * (‖v‖ * d) :=
          mul_le_mul_of_nonneg_left hdiff (inv_nonneg.2 hv_pos.le)
      _ = d := by field_simp [hv_pos.ne']
  -- Step 4: Construct the box of slopes `L '' B ⊆ gradient u '' Ω`.
  let L := householderTo e₁
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    {q | 0 < q.ofLp 0 ∧ q.ofLp 0 < h / (2 * d) ∧
      ∀ i : Fin n, i ≠ 0 → |q.ofLp i| < h / (2 * (n : ℝ) * D)}
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hsub_img : L '' B ⊆ gradient u '' Ω := by
    rintro p ⟨q, hq, rfl⟩
    have hbdry_lt : ∀ y ∈ frontier Ω, u x - ⟪L q, x⟫ < u y - ⟪L q, y⟫ := fun y hy => by
      rw [hu_bdry y hy]
      have hdecomp : L q = q.ofLp 0 • e₁ + L (q - q.ofLp 0 • stdE0) := by
        rw [map_sub, map_smul, householderTo_stdE0 he₁_norm]; abel
      set p_perp := L (q - q.ofLp 0 • stdE0)
      have hp_perp_norm : ‖p_perp‖ < h / (2 * D) := by
        rw [show ‖p_perp‖ = ‖q - q.ofLp 0 • stdE0‖ from L.norm_map _]
        have hle_sum : ‖q - q.ofLp 0 • stdE0‖ ≤ ∑ i : Fin n, |(q - q.ofLp 0 • stdE0).ofLp i| := by
          rw [EuclideanSpace.norm_eq]
          refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
          calc ∑ i : Fin n, ‖(q - q.ofLp 0 • stdE0).ofLp i‖ ^ 2
              = ∑ i : Fin n,
                  |(q - q.ofLp 0 • stdE0).ofLp i| * |(q - q.ofLp 0 • stdE0).ofLp i| := by
                simp [Real.norm_eq_abs, sq]
            _ ≤ ∑ i : Fin n, |(q - q.ofLp 0 • stdE0).ofLp i| *
                  ∑ j : Fin n, |(q - q.ofLp 0 • stdE0).ofLp j| :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun j : Fin n => |(q - q.ofLp 0 • stdE0).ofLp j|)
                    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
                  (abs_nonneg _)
            _ = (∑ i : Fin n, |(q - q.ofLp 0 • stdE0).ofLp i|) ^ 2 := by
                rw [← Finset.sum_mul, sq]
        have hsum_lt : ∑ i : Fin n, |(q - q.ofLp 0 • stdE0).ofLp i| < h / (2 * D) := by
          have hterm : ∀ i : Fin n, |(q - q.ofLp 0 • stdE0).ofLp i| < h / (2 * (n : ℝ) * D) := by
            intro i
            by_cases hi : i = 0
            · subst hi
              have h0 : (q - q.ofLp 0 • stdE0).ofLp 0 = 0 := by simp [stdE0]
              rw [h0, abs_zero]
              exact div_pos hh_pos (by positivity)
            · have hzero : (stdE0 : EuclideanSpace ℝ (Fin n)).ofLp i = 0 := by
                simp [stdE0, hi]
              simpa [hzero] using hq.2.2 i hi
          have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hterm i
          have hrhs : ∑ _i : Fin n, (h / (2 * (n : ℝ) * D)) = h / (2 * D) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne', hD_pos.ne']
          linarith
        linarith
      have hterm1 : q.ofLp 0 * ⟪e₁, y - x⟫ < h / 2 :=
        calc q.ofLp 0 * ⟪e₁, y - x⟫ ≤ q.ofLp 0 * d :=
              mul_le_mul_of_nonneg_left (hsup y (frontier_subset_closure hy)) hq.1.le
          _ < (h / (2 * d)) * d := mul_lt_mul_of_pos_right hq.2.1 hd_pos
          _ = h / 2 := by field_simp [hd_pos.ne']
      have hterm2 : ⟪p_perp, y - x⟫ < h / 2 := by
        have hyx : ‖y - x‖ ≤ D := by
          rw [← dist_eq_norm, hD_cl]
          exact Metric.dist_le_diam_of_mem hΩ_bdd.closure (frontier_subset_closure hy)
            (subset_closure hx)
        calc ⟪p_perp, y - x⟫ ≤ ‖p_perp‖ * ‖y - x‖ := real_inner_le_norm _ _
          _ ≤ ‖p_perp‖ * D := mul_le_mul_of_nonneg_left hyx (norm_nonneg _)
          _ < (h / (2 * D)) * D := mul_lt_mul_of_pos_right hp_perp_norm hD_pos
          _ = h / 2 := by field_simp [hD_pos.ne']
      have hinner : ⟪L q, y - x⟫ < h := by
        rw [hdecomp, inner_add_left, inner_smul_left, RCLike.conj_to_real]; linarith
      rw [inner_sub_right] at hinner
      linarith [hh_def]
    obtain ⟨y₀, hy₀_cl, hy₀_min⟩ := hcl_compact.exists_isMinOn ⟨x, subset_closure hx⟩
      (hu_cont.sub (continuous_const.inner continuous_id).continuousOn)
    have hy₀_Ω : y₀ ∈ Ω := by
      by_contra hnot
      have h1 : u y₀ - ⟪L q, y₀⟫ ≤ u x - ⟪L q, x⟫ := hy₀_min (subset_closure hx)
      linarith [hbdry_lt y₀ (hΩ_open.frontier_eq.symm ▸ ⟨hy₀_cl, hnot⟩)]
    refine ⟨y₀, hy₀_Ω, ?_⟩
    have hloc : IsLocalMin (fun y => u y - ⟪L q, y⟫) y₀ := by
      filter_upwards [hΩ_open.mem_nhds hy₀_Ω] with y hy
      exact hy₀_min (subset_closure hy)
    have hfd_sub : HasFDerivAt (fun y => u y - ⟪L q, y⟫)
        (InnerProductSpace.toDual ℝ _ (gradient u y₀ - L q)) y₀ := by
      rw [map_sub]
      have hu_diff := (hu_c2.contDiffAt (hΩ_open.mem_nhds hy₀_Ω)).differentiableAt (by decide)
      exact hu_diff.hasGradientAt.hasFDerivAt.sub (innerSL ℝ (L q)).hasFDerivAt
    have h0 : gradient u y₀ - L q = 0 := by
      have hfd := hloc.fderiv_eq_zero; rw [hfd_sub.fderiv] at hfd
      rw [← map_zero (InnerProductSpace.toDual ℝ _)] at hfd
      exact (InnerProductSpace.toDual ℝ _).injective hfd
    exact sub_eq_zero.1 h0
  -- Step 5: Compute the volume of `L '' B = B`.
  have hvol_LB : volume (L '' B) =
      ENNReal.ofReal (h ^ n / (2 * (n : ℝ) ^ (n - 1) * d * D ^ (n - 1))) := by
    have hvol_eq : volume (L '' B) = volume B := by
      have hpre : L.symm ⁻¹' B = L '' B := by
        ext y; constructor
        · intro hy; exact ⟨L.symm y, hy, L.apply_symm_apply y⟩
        · rintro ⟨w, hw, rfl⟩; simpa using hw
      rw [← hpre]
      exact L.symm.measurePreserving.measure_preimage_emb L.symm.toHomeomorph.measurableEmbedding B
    rw [hvol_eq]
    let box : Set (Fin n → ℝ) := Set.univ.pi fun i : Fin n =>
      if i = 0 then Set.Ioo 0 (h / (2 * d))
      else Set.Ioo (-(h / (2 * (n : ℝ) * D))) (h / (2 * (n : ℝ) * D))
    have hpre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' box = B := by
      ext q
      simp only [mem_preimage, box, mem_univ_pi, B, mem_ofPred_eq]
      constructor
      · intro hq
        have h0 := hq 0; simp only [↓reduceIte, mem_Ioo] at h0
        refine ⟨h0.1, h0.2, fun i hi => ?_⟩
        have hi' := hq i
        rw [ite_eq_right_iff.mpr fun h => absurd h hi] at hi'
        exact abs_lt.2 hi'
      · rintro ⟨h1, h2, h3⟩ i
        by_cases hi : i = 0
        · subst hi; simp [h1, h2]
        · rw [ite_eq_right_iff.mpr fun h => absurd h hi]
          exact abs_lt.1 (h3 i hi)
    have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun i => by
      split_ifs <;> exact measurableSet_Ioo
    rw [← hpre, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage
      hbox_meas.nullMeasurableSet, volume_pi_pi]
    have hprod : ∏ i : Fin n,
        volume (if i = (0 : Fin n) then Set.Ioo (0 : ℝ) (h / (2 * d))
          else Set.Ioo (-(h / (2 * (n : ℝ) * D))) (h / (2 * (n : ℝ) * D))) =
        ENNReal.ofReal (h / (2 * d)) * (ENNReal.ofReal (h / ((n : ℝ) * D))) ^ (n - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
      simp only [↓reduceIte, Real.volume_Ioo, sub_zero]
      congr 1
      have hcongr : ∏ i ∈ Finset.univ.erase (0 : Fin n),
          volume (if i = (0 : Fin n) then Set.Ioo (0 : ℝ) (h / (2 * d))
            else Set.Ioo (-(h / (2 * (n : ℝ) * D))) (h / (2 * (n : ℝ) * D))) =
          ∏ _i ∈ Finset.univ.erase (0 : Fin n), ENNReal.ofReal (h / ((n : ℝ) * D)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [ite_eq_right_iff.mpr fun h0 => absurd h0 (Finset.mem_erase.1 hi).1, Real.volume_Ioo]
        congr 1; ring
      rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin n)),
        Finset.card_fin]
    rw [hprod, ← ENNReal.ofReal_pow (by positivity) (n - 1), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow_h : h * h ^ (n - 1) = h ^ n := by rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n)]
    rw [div_pow, mul_pow]
    calc (h / (2 * d)) * (h ^ (n - 1) / ((n : ℝ) ^ (n - 1) * D ^ (n - 1)))
        = (h * h ^ (n - 1)) / (2 * (n : ℝ) ^ (n - 1) * d * D ^ (n - 1)) := by ring
      _ = h ^ n / (2 * (n : ℝ) ^ (n - 1) * d * D ^ (n - 1)) := by rw [hpow_h]
  -- Step 6: Area formula on `Ω` and nonnegativity of `det (hessianMatrix u y)` from convexity.
  have harea : volume (gradient u '' Ω) ≤
      ∫⁻ y in Ω, ENNReal.ofReal (hessianMatrix u y).det ∂volume :=
    volume_image_gradient_le_lintegral_det_of_convexOn hΩ_open hu_c2 hu_conv
  -- Step 7: Combine the bounds.
  have hmul_eq : ENNReal.ofReal (|u x| ^ n / d) =
      ENNReal.ofReal (2 * (n : ℝ) ^ (n - 1) * D ^ (n - 1)) * volume (L '' B) := by
    rw [hvol_LB, ← ENNReal.ofReal_mul (by positivity), habs_ux]
    congr 1
    have hden : 2 * (n : ℝ) ^ (n - 1) * D ^ (n - 1) ≠ 0 := by positivity
    field_simp [hden, hd_pos.ne']
  calc ENNReal.ofReal (|u x| ^ n / d)
      = ENNReal.ofReal (2 * (n : ℝ) ^ (n - 1) * D ^ (n - 1)) * volume (L '' B) := hmul_eq
    _ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (n - 1) * D ^ (n - 1)) * volume (gradient u '' Ω) := by
        gcongr
    _ ≤ ENNReal.ofReal (2 * (n : ℝ) ^ (n - 1) * D ^ (n - 1)) *
          ∫⁻ y in Ω, ENNReal.ofReal (hessianMatrix u y).det ∂volume := by
        gcongr

end Aleksandrov

/-! ### Lemma 3.8: Sliding-Paraboloids Measure Estimate (ABP-Type) -/

section MeasureEstimateABP

/-- **`(ℳ⁻_{λ,Λ}(D²u))₊` form of Lemma 3.8 (`lem:abp`, Measure Estimate)**: Given ellipticity
constants `0 < λ ≤ Λ`, there exist `δ, θ, η ∈ (0, 1)` such that any nonnegative `u ∈ C²(B₁)`
with `‖(ℳ⁻_{λ,Λ}(D²u))₊‖_{L^n(B₁)} ≤ δ` and `u(0) ≤ θ` satisfies `|{u ≤ 1} ∩ B₁| ≥ η`. -/
theorem measure_estimate_abp_pucci {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ δ θ η : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < η ∧ η < 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (∀ x ∈ ball 0 1, 0 ≤ u x) →
        eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
          (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        u 0 ≤ θ →
        ENNReal.ofReal η ≤ volume ({x ∈ ball 0 1 | u x ≤ 1}) := by
  have hLam_pos : 0 < Lam := hlam.trans_le hlamLam
  set V : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4 : ℝ))).toReal
  have hV_vol :=
    volume_ball_pos_and_lt_top (0 : EuclideanSpace ℝ (Fin n)) (by norm_num : (0 : ℝ) < 1 / 4)
  have hV_pos : 0 < V := ENNReal.toReal_pos hV_vol.1.ne' hV_vol.2.ne
  have hV_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4 : ℝ)) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal hV_vol.2.ne).symm
  set C₁ : ℝ := (2 * (1 + (n : ℝ) * Lam / lam)) ^ n
  set C₂ : ℝ := (2 * 1 / lam) ^ n
  have hC₁_pos : 0 < C₁ := pow_pos (by positivity) n
  have hC₂_pos : 0 < C₂ := pow_pos (by positivity) n
  set δ : ℝ := min (1 / 2) ((V / (2 * C₂)) ^ ((n : ℝ)⁻¹))
  set η : ℝ := min (1 / 2) (V / (2 * C₁))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ, 1 / 4, η, hδ_pos, hδ_lt1, by norm_num, by norm_num, hη_pos, hη_lt1, ?_⟩
  intro u hu_c2 hu_nonneg hlp hu0
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => x + gradient u x
  let A' : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ ball 0 1 | u x ≤ 1 ∧ (-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x}
  -- Step 1: `A'` is measurable.
  have hA'_meas : MeasurableSet A' := by
    have hA'_eq : A' = ({x ∈ ball 0 1 | u x ≤ 1}) ∩
        {x ∈ ball 0 1 | (-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x} := by
      ext x; simp [A']
    have hu1_meas : MeasurableSet {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | u x ≤ 1} := by
      have hcl : IsClosed ((↑) ⁻¹' {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | u x ≤ 1} :
          Set (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
        convert isClosed_le hu_c2.continuousOn.domRestrict (continuous_const (y := (1 : ℝ))) using 1
        ext ⟨x, hx⟩
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      obtain ⟨F, hF, hFeq⟩ := isClosed_induced_iff.1 hcl
      have heq : {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | u x ≤ 1} = ball 0 1 ∩ F := by
        ext x; constructor
        · intro hx
          refine ⟨hx.1, ?_⟩
          have hmem : (⟨x, hx.1⟩ : ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∈ (↑) ⁻¹' F := by
            rw [hFeq]; exact hx
          exact hmem
        · rintro ⟨hx, hxF⟩
          have hmem : (⟨x, hx⟩ : ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∈
              (↑) ⁻¹' {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | u x ≤ 1} := by
            rw [← hFeq]; exact hxF
          exact hmem
      rw [heq]; exact isOpen_ball.measurableSet.inter hF.measurableSet
    rw [hA'_eq]
    exact hu1_meas.inter (measurableSet_loewner_ge isOpen_ball hu_c2 1)
  -- Step 2: Surjectivity `ball 0 (1/4) ⊆ T '' A'`.
  have hsurj : ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4 : ℝ) ⊆ T '' A' := by
    intro y₀ hy₀
    rw [mem_ball_zero_iff] at hy₀
    let r₀ : ℝ := ‖y₀‖ + 3 / 4
    have hr₀_lt1 : r₀ < 1 := by simp only [r₀]; linarith
    have hr₀_pos : 0 < r₀ := by positivity
    have hcb_sub : closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀ ⊆ ball 0 1 :=
      closedBall_subset_ball hr₀_lt1
    have hcont : ContinuousOn (fun z => u z - paraboloid 1 y₀ z) (closedBall 0 r₀) :=
      (hu_c2.continuousOn.mono hcb_sub).sub (contDiff_paraboloid 1 y₀).continuous.continuousOn
    obtain ⟨x₀, hx₀_cb, hx₀_min⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀).exists_isMinOn
        (nonempty_closedBall.2 hr₀_pos.le) hcont
    have hval0 : u 0 - paraboloid 1 y₀ 0 < 9 / 32 := by
      rw [paraboloid_def, zero_sub, norm_neg]
      have hsq : ‖y₀‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg y₀]
      linarith
    have hval_x₀ : u x₀ - paraboloid 1 y₀ x₀ < 9 / 32 :=
      lt_of_le_of_lt (hx₀_min (mem_closedBall_self hr₀_pos.le)) hval0
    have hx₀_ball : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
      rw [mem_ball_zero_iff]
      by_contra hge
      push Not at hge
      have hdist : 3 / 4 ≤ ‖x₀ - y₀‖ := by
        have := norm_sub_norm_le x₀ y₀
        simp only [r₀] at hge
        linarith
      have hpar : paraboloid 1 y₀ x₀ ≤ -(9 / 32 : ℝ) := by rw [paraboloid_def]; nlinarith
      linarith [hu_nonneg x₀ (hcb_sub hx₀_cb)]
    have hx₀_B1 : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := hcb_sub hx₀_cb
    have hux₀_le1 : u x₀ ≤ 1 := by
      have hpar_nonpos : paraboloid 1 y₀ x₀ ≤ 0 := by
        rw [paraboloid_def]; nlinarith [sq_nonneg ‖x₀ - y₀‖]
      linarith
    have hloc : IsLocalMin (fun z => u z - paraboloid 1 y₀ z) x₀ := by
      filter_upwards [isOpen_ball.mem_nhds hx₀_ball] with z hz
      exact hx₀_min (ball_subset_closedBall hz)
    have hux₀_c2 : ContDiffAt ℝ 2 u x₀ := hu_c2.contDiffAt (isOpen_ball.mem_nhds hx₀_B1)
    have hhess_le : (-1 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ hessianMatrix u x₀ := by
      have h1 := hessianMatrix_le_of_isLocalMin hux₀_c2
        ((contDiff_paraboloid 1 y₀).contDiffAt.of_le le_top) hloc
      rwa [hessianMatrix_paraboloid] at h1
    have hTx₀ : T x₀ = y₀ := by
      have hfd_sub : HasFDerivAt (fun z => u z - paraboloid 1 y₀ z)
          (InnerProductSpace.toDual ℝ _ (gradient u x₀ - (-1 : ℝ) • (x₀ - y₀))) x₀ := by
        rw [map_sub]
        exact (hux₀_c2.differentiableAt (by decide)).hasGradientAt.hasFDerivAt.sub
          (hasGradientAt_paraboloid 1 y₀ x₀).hasFDerivAt
      have h0 : gradient u x₀ - (-1 : ℝ) • (x₀ - y₀) = 0 := by
        have hfd := hloc.fderiv_eq_zero; rw [hfd_sub.fderiv] at hfd
        exact (InnerProductSpace.toDual ℝ _).injective (by simpa using hfd)
      simp only [T]
      rw [neg_one_smul, sub_neg_eq_add] at h0
      exact sub_eq_zero.1 (by rw [← h0]; abel)
    exact ⟨x₀, ⟨hx₀_B1, hux₀_le1, hhess_le⟩, hTx₀⟩
  -- Step 3: Area formula and Pucci determinant bound.
  have hT_fderiv : ∀ x ∈ A',
      HasFDerivWithinAt T (ContinuousLinearMap.id ℝ _ + fderiv ℝ (gradient u) x) A' x := by
    intro x hx
    have hux : ContDiffAt ℝ 2 u x := hu_c2.contDiffAt (isOpen_ball.mem_nhds hx.1)
    have hgrad_fd : HasFDerivAt (gradient u) (fderiv ℝ (gradient u) x) x :=
      ((hux.gradient_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt
    exact ((hasFDerivAt_id x).add hgrad_fd).hasFDerivWithinAt
  have harea : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4 : ℝ)) ≤
      ∫⁻ x in A', (ENNReal.ofReal C₁ + ENNReal.ofReal C₂ *
        ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n) ∂volume := by
    calc volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4 : ℝ))
        ≤ volume (T '' A') := measure_mono hsurj
      _ ≤ ∫⁻ x in A', ENNReal.ofReal
            |((ContinuousLinearMap.id ℝ _ + fderiv ℝ (gradient u) x).toLinearMap).det| ∂volume :=
          addHaar_image_le_lintegral_abs_det_fderiv volume hA'_meas hT_fderiv
      _ ≤ ∫⁻ x in A', (ENNReal.ofReal C₁ + ENNReal.ofReal C₂ *
            ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n) ∂volume := by
          refine setLIntegral_mono_ae' hA'_meas (Filter.Eventually.of_forall fun x hx => ?_)
          have hux : ContDiffAt ℝ 2 u x := hu_c2.contDiffAt (isOpen_ball.mem_nhds hx.1)
          have hM : (hessianMatrix u x).IsHermitian := by
            simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
              (hessianMatrix_isSymm hux).eq
          have hlo : ∀ k : Fin n, -((1 : ℝ)⁻¹) ≤ hM.eigenvalues k := fun k => by
            simpa using eigenvalues_ge_of_neg_smul_one_le hM hx.2.2 k
          have hdet_bnd := det_one_add_smul_le_of_pucciMin hlam hlamLam one_pos hM hlo
          rw [one_smul] at hdet_bnd
          rw [det_id_add_fderiv_gradient hux, abs_of_nonneg hdet_bnd.1]
          rw [← ENNReal.ofReal_pow (le_max_right _ _) n, ← ENNReal.ofReal_mul hC₂_pos.le,
            ← ENNReal.ofReal_add hC₁_pos.le (by positivity)]
          exact ENNReal.ofReal_le_ofReal hdet_bnd.2
  -- Step 4: Evaluate the RHS and absorb `C₂ δ^n`.
  have hmeas_pucci : AEStronglyMeasurable
      (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (volume.restrict (ball 0 1)) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam isOpen_ball hu_c2).sup
      continuousOn_const).aestronglyMeasurable isOpen_ball.measurableSet
  have hrhs_split :
      ∫⁻ x in A', (ENNReal.ofReal C₁ + ENNReal.ofReal C₂ *
        ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n) ∂volume ≤
      ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) +
        ENNReal.ofReal C₂ * ENNReal.ofReal (δ ^ n) := by
    rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hlp_pow : ∫⁻ x in A',
        ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n ∂volume ≤
        ENNReal.ofReal (δ ^ n) :=
      calc ∫⁻ x in A', ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n ∂volume
          ≤ (eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
              (ENNReal.ofReal (n : ℝ)) (volume.restrict (ball 0 1))) ^ n :=
            setLIntegral_pow_le_eLpNorm_pow isOpen_ball.measurableSet (fun _ hx => hx.1)
              (fun _ _ => le_max_right _ _) hmeas_pucci
        _ ≤ (ENNReal.ofReal δ) ^ n := pow_le_pow_left' hlp n
        _ = ENNReal.ofReal (δ ^ n) := (ENNReal.ofReal_pow hδ_pos.le n).symm
    have h1 : ENNReal.ofReal C₁ * volume A' ≤
        ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) := by
      gcongr; exact fun _ hx => ⟨hx.1, hx.2.1⟩
    have h2 : ENNReal.ofReal C₂ *
        ∫⁻ x in A', ENNReal.ofReal (max (pucciMin lam Lam (hessianMatrix u x)) 0) ^ n ∂volume ≤
        ENNReal.ofReal C₂ * ENNReal.ofReal (δ ^ n) := by gcongr
    exact add_le_add h1 h2
  have hδ_pow : C₂ * δ ^ n ≤ V / 2 := by
    have hpow : δ ^ n ≤ V / (2 * C₂) :=
      calc δ ^ n ≤ ((V / (2 * C₂)) ^ ((n : ℝ)⁻¹)) ^ n :=
            pow_le_pow_left₀ hδ_pos.le (min_le_right _ _) n
        _ = ((V / (2 * C₂)) ^ ((n : ℝ)⁻¹)) ^ (n : ℝ) := (Real.rpow_natCast _ n).symm
        _ = (V / (2 * C₂)) ^ ((n : ℝ)⁻¹ * (n : ℝ)) := (Real.rpow_mul (by positivity) _ _).symm
        _ = V / (2 * C₂) := by
            rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne n)), Real.rpow_one]
    calc C₂ * δ ^ n ≤ C₂ * (V / (2 * C₂)) := mul_le_mul_of_nonneg_left hpow hC₂_pos.le
      _ = V / 2 := by field_simp [hC₂_pos.ne']
  have hcomb : ENNReal.ofReal V ≤
      ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) + ENNReal.ofReal (V / 2) :=
    calc ENNReal.ofReal V = volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 4 : ℝ)) := hV_eq.symm
      _ ≤ ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) +
            ENNReal.ofReal C₂ * ENNReal.ofReal (δ ^ n) := harea.trans hrhs_split
      _ = ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) +
            ENNReal.ofReal (C₂ * δ ^ n) := by rw [← ENNReal.ofReal_mul hC₂_pos.le]
      _ ≤ ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) +
            ENNReal.ofReal (V / 2) := by gcongr
  have hhalf : ENNReal.ofReal (V / 2) ≤ ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) := by
    have hV_split : ENNReal.ofReal V = ENNReal.ofReal (V / 2) + ENNReal.ofReal (V / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [hV_split] at hcomb
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hcomb
  have hfinal : ENNReal.ofReal (V / (2 * C₁)) ≤ volume ({x ∈ ball 0 1 | u x ≤ 1}) := by
    rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hC₁_pos).ne' ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal C₁ * ENNReal.ofReal (V / (2 * C₁))
        = ENNReal.ofReal (C₁ * (V / (2 * C₁))) := (ENNReal.ofReal_mul hC₁_pos.le).symm
      _ = ENNReal.ofReal (V / 2) := by congr 1; field_simp [hC₁_pos.ne']
      _ ≤ ENNReal.ofReal C₁ * volume ({x ∈ ball 0 1 | u x ≤ 1}) := hhalf
  exact le_trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hfinal

/-- **Lemma 3.8 (`lem:abp`, Measure Estimate)**: Given ellipticity constants `0 < λ ≤ Λ`, there
exist `δ, θ, η ∈ (0, 1)` such that for any nonnegative `u ∈ C²(B₁)` and nonnegative `f : B₁ → ℝ`
with `‖f‖_{L^n(B₁)} ≤ δ` and `ℳ⁻_{λ,Λ}(D²u) ≤ f` in `B₁`, if `u(0) ≤ θ` then
`|{u ≤ 1} ∩ B₁| ≥ η`. -/
theorem measure_estimate_abp {n : ℕ} [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ δ θ η : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < η ∧ η < 1 ∧
      ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiffOn ℝ 2 u (ball 0 1) →
        (∀ x ∈ ball 0 1, 0 ≤ u x) →
        (∀ x ∈ ball 0 1, 0 ≤ f x) →
        eLpNorm f (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ →
        (∀ x ∈ ball 0 1, pucciMin lam Lam (hessianMatrix u x) ≤ f x) →
        u 0 ≤ θ →
        ENNReal.ofReal η ≤ volume ({x ∈ ball 0 1 | u x ≤ 1}) := by
  obtain ⟨δ, θ, η, hδ0, hδ1, hθ0, hθ1, hη0, hη1, habp⟩ :=
    measure_estimate_abp_pucci (n := n) hlam hlamLam
  refine ⟨δ, θ, η, hδ0, hδ1, hθ0, hθ1, hη0, hη1,
    fun u f hu_c2 hu_nonneg hf_nonneg hf_lp hpucci hu0 => ?_⟩
  have hmeas : AEStronglyMeasurable
      (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (volume.restrict (ball 0 1)) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam isOpen_ball hu_c2).sup
      continuousOn_const).aestronglyMeasurable isOpen_ball.measurableSet
  have hlp_pucci : eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
      (ENNReal.ofReal n) (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal δ := by
    refine le_trans (eLpNorm_mono_ae hmeas ?_) hf_lp
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
      abs_of_nonneg (hf_nonneg x hx)]
    exact max_le (hpucci x hx) (hf_nonneg x hx)
  exact habp u hu_c2 hu_nonneg hlp_pucci hu0

end MeasureEstimateABP

end Papers.arxiv_2401_14638
