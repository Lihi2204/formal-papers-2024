module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Dong-Hyun Jung,
   Jeonghun Park, Wonjae Shin, "Rate-Splitting for Joint Unicast and Multicast Transmission in
   LEO Satellite Networks with Non-Uniform Traffic Demand", arXiv:2408.02872 (v1),
   https://arxiv.org/abs/2408.02872v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2408_02872.SignalModel
public import Papers.arxiv_2408_02872.NepvKkt

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Concrete GPI-RS-NOUM Euclidean Iteration and Algorithm 1 Instantaneous Rates

Formalization of Section III-B Step IV (the concrete `GPI-RS-NOUM` iterative update on the joint
Euclidean $\ell_2$ space `EuclideanSpace ℂ (noumJointIdx K Nt)`, equation (51)) and Algorithm 1
(instantaneous unicast and multicast rate evaluation and common-stream budget conservation) of
Jaehyup Seong, Juha Park, Dong-Hyun Jung, Jeonghun Park, and Wonjae Shin, *Rate-Splitting for
Joint Unicast and Multicast Transmission in LEO Satellite Networks with Non-Uniform Traffic Demand*
(`arXiv:2408.02872v1`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Concrete `GPI-RS-NOUM` Euclidean $\ell_2$ iteration**:
  * `Papers.arxiv_2408_02872.norm_sq_toLp_noumStackJoint`,
    `Papers.arxiv_2408_02872.noumNepvEuclideanOp`,
    `Papers.arxiv_2408_02872.noumGpiStep`,
    `Papers.arxiv_2408_02872.noumGpiIterate`,
    `Papers.arxiv_2408_02872.norm_noumGpiStep`,
    `Papers.arxiv_2408_02872.noumGpiStep_invariants`,
    `Papers.arxiv_2408_02872.noumGpiIterate_invariants`,
    `Papers.arxiv_2408_02872.dotProduct_noumMatrixDKkt_eq_noumLambda_mul_EKkt`,
    `Papers.arxiv_2408_02872.noumGpiStep_fixedPt_iff_combinedNepv`,
    `Papers.arxiv_2408_02872.noumJointKkt_of_noumGpiStep_fixedPt`.
* **Algorithm 1 instantaneous unicast and multicast output rates**:
  * `Papers.arxiv_2408_02872.noumNormalizePrecoder`,
    `Papers.arxiv_2408_02872.rsmaTotalPrecoderPower_noumNormalizePrecoder`,
    `Papers.arxiv_2408_02872.noumAlgorithm1InstCommonRate`,
    `Papers.arxiv_2408_02872.noumAlgorithm1UnicastRate`,
    `Papers.arxiv_2408_02872.noumAlgorithm1MulticastRate`,
    `Papers.arxiv_2408_02872.noumAlgorithm1CommonBudget_eq`,
    `Papers.arxiv_2408_02872.noumAlgorithm1CommonBudget_le_userInstCommonRate`,
    `Papers.arxiv_2408_02872.sum_noumAlgorithm1UnicastRate_add_multicast`.

## Source correspondence

In `arXiv.tex` (Section III-B Step IV and Algorithm 1,
lines 1462–1485 and 1586–1604):
*  (Eq. (51), lines 1465–1476): `noumNepvEuclideanOp`–
  `noumJointKkt_of_noumGpiStep_fixedPt`.
*  (Algorithm 1, line 1602): `noumNormalizePrecoder`–
  `sum_noumAlgorithm1UnicastRate_add_multicast`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02872

open scoped BigOperators ComplexOrder

/-! ### Concrete Step IV `GPI-RS-NOUM` Iteration on Euclidean $\ell_2$ Space -/

section ConcreteGpiRsNoum

variable {K Nt : ℕ}

/-- Squared Euclidean $\ell_2$ norm of a stacked joint state `WithLp.toLp 2 (noumStackJoint fBar v)`
decomposes into $\|\bar{\mathbf{f}}\|_2^2 + \|\mathbf{v}\|_2^2$. -/
theorem norm_sq_toLp_noumStackJoint (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    ‖(WithLp.toLp 2 (noumStackJoint fBar v) : EuclideanSpace ℂ (noumJointIdx K Nt))‖ ^ 2 =
      (∑ p : Fin (K + 1) × Fin Nt, ‖fBar p‖ ^ 2) + ∑ m : Fin (K + 1), (v m) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fintype.sum_sum_type, noumStackJoint_inl, noumStackJoint_inr,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Concrete nonlinear eigenvector-dependent operator
$x \mapsto \mathbf{U}(\bar{\mathbf{f}}, \mathbf{v})^{-1}
\mathbf{W}(\bar{\mathbf{f}}, \mathbf{v}) [\bar{\mathbf{f}}^{\sf T}, \mathbf{v}^{\sf T}]^{\sf T}$
on the Euclidean $\ell_2$ space `EuclideanSpace ℂ (noumJointIdx K Nt)`. -/
noncomputable def noumNepvEuclideanOp (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (x : EuclideanSpace ℂ (noumJointIdx K Nt)) :
    EuclideanSpace ℂ (noumJointIdx K Nt) :=
  let fBar := noumUnstackJointPrecoder x.ofLp
  let v := noumUnstackJointPortion x.ofLp
  WithLp.toLp 2
    (((noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
        noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec
      (noumStackJoint fBar v))

theorem noumNepvEuclideanOp_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (x : EuclideanSpace ℂ (noumJointIdx K Nt)) :
    noumNepvEuclideanOp a γ σnSq P α rTarget rTargetMc ηMc x =
      WithLp.toLp 2
        (((noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc
            (noumUnstackJointPrecoder x.ofLp) (noumUnstackJointPortion x.ofLp))⁻¹ *
          noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc
            (noumUnstackJointPrecoder x.ofLp) (noumUnstackJointPortion x.ofLp)).mulVec
          (noumStackJoint (noumUnstackJointPrecoder x.ofLp) (noumUnstackJointPortion x.ofLp))) := by
  rfl

/-- Concrete one-step `GPI-RS-NOUM` update on `EuclideanSpace ℂ (noumJointIdx K Nt)` normalizing
`noumNepvEuclideanOp` in the Euclidean $\ell_2$ norm. -/
noncomputable def noumGpiStep (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (x : EuclideanSpace ℂ (noumJointIdx K Nt)) :
    EuclideanSpace ℂ (noumJointIdx K Nt) :=
  gpiStep (noumNepvEuclideanOp a γ σnSq P α rTarget rTargetMc ηMc) x

theorem noumGpiStep_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (x : EuclideanSpace ℂ (noumJointIdx K Nt)) :
    noumGpiStep a γ σnSq P α rTarget rTargetMc ηMc x =
      gpiStep (noumNepvEuclideanOp a γ σnSq P α rTarget rTargetMc ηMc) x := by rfl

/-- Concrete `GPI-RS-NOUM` iterate trajectory $x^{[t]}$ on
`EuclideanSpace ℂ (noumJointIdx K Nt)`. -/
noncomputable def noumGpiIterate (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (x0 : EuclideanSpace ℂ (noumJointIdx K Nt)) (t : ℕ) :
    EuclideanSpace ℂ (noumJointIdx K Nt) :=
  gpiIterate (noumNepvEuclideanOp a γ σnSq P α rTarget rTargetMc ηMc) x0 t

theorem noumGpiIterate_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (x0 : EuclideanSpace ℂ (noumJointIdx K Nt)) (t : ℕ) :
    noumGpiIterate a γ σnSq P α rTarget rTargetMc ηMc x0 t =
      gpiIterate (noumNepvEuclideanOp a γ σnSq P α rTarget rTargetMc ηMc) x0 t := by rfl

@[simp, grind =]
theorem noumGpiIterate_zero (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (x0 : EuclideanSpace ℂ (noumJointIdx K Nt)) :
    noumGpiIterate a γ σnSq P α rTarget rTargetMc ηMc x0 0 = x0 := by
  rw [noumGpiIterate_def, gpiIterate_zero]

theorem noumGpiIterate_succ (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P α : ℝ)
    (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (x0 : EuclideanSpace ℂ (noumJointIdx K Nt)) (t : ℕ) :
    noumGpiIterate a γ σnSq P α rTarget rTargetMc ηMc x0 (t + 1) =
      noumGpiStep a γ σnSq P α rTarget rTargetMc ηMc
        (noumGpiIterate a γ σnSq P α rTarget rTargetMc ηMc x0 t) := by
  rw [noumGpiIterate_def, noumGpiIterate_def, noumGpiStep_def, gpiIterate_succ]

private theorem mulVec_ne_zero_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [Field 𝕜] {M : Matrix ι ι 𝕜} (hM : IsUnit M) {x : ι → 𝕜} (hx : x ≠ 0) :
    M.mulVec x ≠ 0 := by
  intro hzero
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hx0 : x = 0 := by
    calc
      x = (M⁻¹ * M).mulVec x := by rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
      _ = M⁻¹.mulVec (M.mulVec x) := (Matrix.mulVec_mulVec x M⁻¹ M).symm
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  exact hx hx0

/-- Explicit block decomposition of `(noumNepvEuclideanOp ... x).ofLp` into the precoder and
portion KKT operators. -/
theorem ofLp_noumNepvEuclideanOp [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {x : EuclideanSpace ℂ (noumJointIdx K Nt)}
    (hf : noumUnstackJointPrecoder x.ofLp ≠ 0) (hv : noumUnstackJointPortion x.ofLp ≠ 0) :
    (noumNepvEuclideanOp a γ σnSq P α rTarget rTargetMc ηMc x).ofLp =
      noumStackJoint
        (((noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc
            (noumUnstackJointPrecoder x.ofLp) (noumUnstackJointPortion x.ofLp))⁻¹ *
          noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc
            (noumUnstackJointPrecoder x.ofLp) (noumUnstackJointPortion x.ofLp)).mulVec
          (noumUnstackJointPrecoder x.ofLp))
        (((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc
            (noumUnstackJointPrecoder x.ofLp) (noumUnstackJointPortion x.ofLp))⁻¹ *
          noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc
            (noumUnstackJointPrecoder x.ofLp) (noumUnstackJointPortion x.ofLp)).mulVec
          (noumUnstackJointPortion x.ofLp)) := by
  rw [noumNepvEuclideanOp_def, WithLp.ofLp_toLp]
  exact noumMatrixUKkt_inv_mul_noumMatrixWKkt_mulVec a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc
    hηMc hf hv

/-- The Euclidean NEPv operator preserves nonzeroness of both blocks and hence is nonzero whenever
the unstacked precoder and portion vectors are nonzero. -/
theorem noumNepvEuclideanOp_ne_zero [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {x : EuclideanSpace ℂ (noumJointIdx K Nt)}
    (hf : noumUnstackJointPrecoder x.ofLp ≠ 0) (hv : noumUnstackJointPortion x.ofLp ≠ 0) :
    noumNepvEuclideanOp a γ σnSq P α rTarget rTargetMc ηMc x ≠ 0 := by
  let fBar := noumUnstackJointPrecoder x.ofLp
  let v := noumUnstackJointPortion x.ofLp
  have hB : IsUnit (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
    isUnit_noumMatrixBKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc.le hηMc.le hf v
  have hA : IsUnit (noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
    isUnit_noumMatrixAKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc.le hηMc.le hf v
  have hBinv : IsUnit (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ :=
    (Matrix.isUnit_nonsing_inv_iff.mpr hB)
  have hf' :
      ((noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
        noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar ≠ 0 :=
    mulVec_ne_zero_of_isUnit (hBinv.mul hA) hf
  intro hzero
  have hofLp : (noumNepvEuclideanOp a γ σnSq P α rTarget rTargetMc ηMc x).ofLp = 0 := by
    rw [hzero]
    rfl
  rw [ofLp_noumNepvEuclideanOp a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv,
    noumStackJoint_eq_zero_iff] at hofLp
  exact hf' hofLp.1

/-- Every `GPI-RS-NOUM` update produces a vector of unit Euclidean $\ell_2$ norm whenever the
input precoder and portion blocks are nonzero. -/
theorem norm_noumGpiStep [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {x : EuclideanSpace ℂ (noumJointIdx K Nt)}
    (hf : noumUnstackJointPrecoder x.ofLp ≠ 0) (hv : noumUnstackJointPortion x.ofLp ≠ 0) :
    ‖noumGpiStep a γ σnSq P α rTarget rTargetMc ηMc x‖ = 1 := by
  rw [noumGpiStep_def]
  exact norm_gpiStep
    (noumNepvEuclideanOp_ne_zero a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv)

/-- One-step `GPI-RS-NOUM` preservation of unit $\ell_2$ norm, nonzero precoder block, nonzero real
portion block, and zero imaginary part on all `Sum.inr` coordinates. -/
theorem noumGpiStep_invariants [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {x : EuclideanSpace ℂ (noumJointIdx K Nt)}
    (hf : noumUnstackJointPrecoder x.ofLp ≠ 0) (hv : noumUnstackJointPortion x.ofLp ≠ 0) :
    let y := noumGpiStep a γ σnSq P α rTarget rTargetMc ηMc x
    ‖y‖ = 1 ∧
      noumUnstackJointPrecoder y.ofLp ≠ 0 ∧
      noumUnstackJointPortion y.ofLp ≠ 0 ∧
      ∀ m : Fin (K + 1), (y.ofLp (Sum.inr m)).im = 0 := by
  dsimp only
  let Tx := noumNepvEuclideanOp a γ σnSq P α rTarget rTargetMc ηMc x
  have hTx_ne : Tx ≠ 0 :=
    noumNepvEuclideanOp_ne_zero a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv
  have hc_ne : (‖Tx‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hTx_ne)
  let fBar := noumUnstackJointPrecoder x.ofLp
  let v := noumUnstackJointPortion x.ofLp
  have hB : IsUnit (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
    isUnit_noumMatrixBKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc.le hηMc.le hf v
  have hA : IsUnit (noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
    isUnit_noumMatrixAKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc.le hηMc.le hf v
  have hE : IsUnit (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
    isUnit_noumMatrixEKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv
  have hD : IsUnit (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v) :=
    isUnit_noumMatrixDKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv
  have hf' :
      ((noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
        noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar ≠ 0 :=
    mulVec_ne_zero_of_isUnit ((Matrix.isUnit_nonsing_inv_iff.mpr hB).mul hA) hf
  have hv' :
      ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
        noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v ≠ 0 :=
    mulVec_ne_zero_of_isUnit ((Matrix.isUnit_nonsing_inv_iff.mpr hE).mul hD) hv
  have hy_ofLp :
      (noumGpiStep a γ σnSq P α rTarget rTargetMc ηMc x).ofLp =
        noumStackJoint
          ((‖Tx‖⁻¹ : ℝ) •
            ((noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
              noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec fBar)
          ((‖Tx‖⁻¹ : ℝ) •
            ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
              noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v) := by
    rw [noumGpiStep_def, gpiStep_def, gpiNormalize_def, WithLp.ofLp_smul,
      ofLp_noumNepvEuclideanOp a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv,
      ← noumStackJoint_smul]
  refine ⟨norm_noumGpiStep a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv, ?_, ?_, ?_⟩
  · rw [hy_ofLp, noumUnstackJointPrecoder_noumStackJoint]
    exact smul_ne_zero hc_ne hf'
  · rw [hy_ofLp, noumUnstackJointPortion_noumStackJoint]
    exact smul_ne_zero hc_ne hv'
  · intro m
    rw [hy_ofLp, noumStackJoint_inr_im]

/-- Inductive preservation of unit Euclidean $\ell_2$ norm, nonzero precoder block, nonzero real
portion block, and real-valued `Sum.inr` coordinates across all iterations $t \in \mathbb{N}$ of
`noumGpiIterate`. -/
theorem noumGpiIterate_invariants [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {x0 : EuclideanSpace ℂ (noumJointIdx K Nt)}
    (hx0_norm : ‖x0‖ = 1)
    (hf0 : noumUnstackJointPrecoder x0.ofLp ≠ 0)
    (hv0 : noumUnstackJointPortion x0.ofLp ≠ 0)
    (hx0_im : ∀ m : Fin (K + 1), (x0.ofLp (Sum.inr m)).im = 0) (t : ℕ) :
    let xt := noumGpiIterate a γ σnSq P α rTarget rTargetMc ηMc x0 t
    ‖xt‖ = 1 ∧
      noumUnstackJointPrecoder xt.ofLp ≠ 0 ∧
      noumUnstackJointPortion xt.ofLp ≠ 0 ∧
      ∀ m : Fin (K + 1), (xt.ofLp (Sum.inr m)).im = 0 := by
  induction t with
  | zero =>
    simpa [noumGpiIterate_zero] using ⟨hx0_norm, hf0, hv0, hx0_im⟩
  | succ t ih =>
    rcases ih with ⟨_, hft, hvt, _⟩
    simpa [noumGpiIterate_succ] using
      noumGpiStep_invariants a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hft hvt

/-- Radial Euler homogeneity identity for the portion KKT matrices: for every nonzero portion
vector $\mathbf{v} \neq 0$,
$\mathbf{v}^{\sf T} \mathbf{D}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v} =
\lambda(\bar{\mathbf{f}}, \mathbf{v}) \,
(\mathbf{v}^{\sf T} \mathbf{E}(\bar{\mathbf{f}}, \mathbf{v}) \mathbf{v})$. -/
theorem dotProduct_noumMatrixDKkt_eq_noumLambda_mul_EKkt (a : Fin K → Fin Nt → ℂ)
    (γ : Fin K → ℝ) (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {v : Fin (K + 1) → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
      noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v *
        (v ⬝ᵥ (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v) := by
  have hv_ne : v ⬝ᵥ v ≠ 0 := (dotProduct_self_pos_of_ne_zero hv).ne'
  have hsum_sq : (∑ m : Fin (K + 1), (v m) ^ 2) = v ⬝ᵥ v := by simp [dotProduct, sq]
  have hratio : ∀ m : Fin (K + 1), (v m) ^ 2 / (v ⬝ᵥ v) = noumPortionRatio v m := fun m ↦ by
    rw [noumPortionRatio_def, hsum_sq]
  have hweighted (f : Fin (K + 1) → ℝ) (c lamFactor : ℝ) :
      (∑ m : Fin (K + 1), v m * ((lamFactor * (f m / (v ⬝ᵥ v) + c / (v ⬝ᵥ v))) * v m)) =
        lamFactor * ((∑ m : Fin (K + 1), f m * noumPortionRatio v m) + c) := by
    have hsplit :
        (∑ m : Fin (K + 1), v m * ((lamFactor * (f m / (v ⬝ᵥ v) + c / (v ⬝ᵥ v))) * v m)) =
          lamFactor * ((∑ m : Fin (K + 1), f m * ((v m) ^ 2 / (v ⬝ᵥ v))) +
            (c / (v ⬝ᵥ v)) * ∑ m : Fin (K + 1), (v m) ^ 2) := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.mul_sum (a := c * (v ⬝ᵥ v)⁻¹), mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsplit, hsum_sq, div_mul_cancel₀ c hv_ne]
    simp_rw [hratio]
  rw [noumMatrixDKkt_eq_diagonal, noumMatrixEKkt_eq_diagonal]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  set L := noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar)
  let f₁ : Fin (K + 1) → ℝ := Fin.lastCases (ηMc * rTargetMc) rTarget
  let f₂ : Fin (K + 1) → ℝ := Fin.lastCases
    (ηMc * (L * noumPortionRatio v (Fin.last K)))
    (fun j ↦ L * noumPortionRatio v j.castSucc + noumRayleighPrivateRate a γ σnSq P fBar j)
  have hsum₂ :
      (∑ j : Fin K,
        (L * noumPortionRatio v j.castSucc * (noumPortionRatio v j.castSucc / (v ⬝ᵥ v)) +
          noumRayleighPrivateRate a γ σnSq P fBar j *
            (noumPortionRatio v j.castSucc / (v ⬝ᵥ v)))) +
        ηMc * (L * noumPortionRatio v (Fin.last K) *
          (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v))) =
        (∑ r : Fin (K + 1), f₂ r * noumPortionRatio v r) / (v ⬝ᵥ v) := by
    rw [Fin.sum_univ_castSucc, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [f₂, Fin.lastCases_castSucc, div_eq_mul_inv]
      ring
    · simp only [f₂, Fin.lastCases_last, div_eq_mul_inv]
      ring
  have hsum₁ :
      (∑ j : Fin K, rTarget j * (noumPortionRatio v j.castSucc / (v ⬝ᵥ v))) +
        ηMc * (rTargetMc * (noumPortionRatio v (Fin.last K) / (v ⬝ᵥ v))) =
        (∑ r : Fin (K + 1), f₁ r * noumPortionRatio v r) / (v ⬝ᵥ v) := by
    rw [Fin.sum_univ_castSucc, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [f₁, Fin.lastCases_castSucc, div_eq_mul_inv]
      ring
    · simp only [f₁, Fin.lastCases_last, div_eq_mul_inv]
      ring
  have hD_eq :
      (∑ m : Fin (K + 1),
        v m * (noumDiagDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v m * v m)) =
      ∑ m : Fin (K + 1),
        v m * ((noumLambdaNum a γ σnSq P α rTarget fBar v *
          (f₁ m / (v ⬝ᵥ v) + (∑ r : Fin (K + 1), f₂ r * noumPortionRatio v r) / (v ⬝ᵥ v))) *
          v m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; congr 1
    rw [noumDiagDKkt_apply, add_assoc, hsum₂]
    rcases Fin.eq_castSucc_or_eq_last m with ⟨j, rfl⟩ | rfl <;>
      simp only [f₁, Fin.lastCases_castSucc, Fin.lastCases_last, mul_div_assoc]
  have hE_eq :
      (∑ m : Fin (K + 1),
        v m * (noumDiagEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v m * v m)) =
      ∑ m : Fin (K + 1),
        v m * ((noumLambdaDen a γ σnSq P α rTargetMc ηMc fBar v *
          (f₂ m / (v ⬝ᵥ v) + (∑ r : Fin (K + 1), f₁ r * noumPortionRatio v r) / (v ⬝ᵥ v))) *
          v m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; congr 1
    rw [noumDiagEKkt_apply, add_assoc, hsum₁]
    rcases Fin.eq_castSucc_or_eq_last m with ⟨j, rfl⟩ | rfl <;>
      simp only [f₂, Fin.lastCases_castSucc, Fin.lastCases_last, add_div, mul_div_assoc] <;> rfl
  rw [hD_eq, hE_eq, hweighted, hweighted, ← mul_assoc,
    noumLambda_mul_noumLambdaDen a γ σnSq P α rTarget rTargetMc ηMc fBar v, add_comm]

/-- Exact fixed-point equivalence for `GPI-RS-NOUM`: a unit-norm stacked joint state
`x = WithLp.toLp 2 (noumStackJoint fBar v)` with `fBar ≠ 0` and `v ≠ 0` is a fixed point of
`noumGpiStep` if and only if `(fBar, v)` solves the combined NEPv with eigenvalue
$\lambda(\bar{\mathbf{f}}, \mathbf{v})$ (automatically forcing
$\|\mathrm{noumNepvEuclideanOp}\ x\|_2 = \lambda(\bar{\mathbf{f}}, \mathbf{v})$ via radial Euler
homogeneity). -/
theorem noumGpiStep_fixedPt_iff_combinedNepv [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0)
    {v : Fin (K + 1) → ℝ} (hv : v ≠ 0)
    (hx : ‖(WithLp.toLp 2 (noumStackJoint fBar v) : EuclideanSpace ℂ (noumJointIdx K Nt))‖ = 1) :
    noumGpiStep a γ σnSq P α rTarget rTargetMc ηMc (WithLp.toLp 2 (noumStackJoint fBar v)) =
        WithLp.toLp 2 (noumStackJoint fBar v) ↔
      ((noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
          noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec
          (noumStackJoint fBar v) =
        (noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v : ℂ) • noumStackJoint fBar v := by
  let x : EuclideanSpace ℂ (noumJointIdx K Nt) := WithLp.toLp 2 (noumStackJoint fBar v)
  let T := noumNepvEuclideanOp a γ σnSq P α rTarget rTargetMc ηMc
  let lam := noumLambda a γ σnSq P α rTarget rTargetMc ηMc fBar v
  have hlam : 0 < lam := noumLambda_pos a γ σnSq P α rTarget rTargetMc ηMc fBar v
  have hTx_eq :
      T x = WithLp.toLp 2
        (((noumMatrixUKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
            noumMatrixWKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec
          (noumStackJoint fBar v)) := by
    simp [T, x, noumNepvEuclideanOp_def]
  constructor
  · intro hfix
    have hfx : noumUnstackJointPrecoder x.ofLp ≠ 0 := by simpa [x] using hf
    have hvx : noumUnstackJointPortion x.ofLp ≠ 0 := by simpa [x] using hv
    have hTx_ne : T x ≠ 0 :=
      noumNepvEuclideanOp_ne_zero a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hfx hvx
    have hnorm_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx_ne
    have hTx_mu : T x = ‖T x‖ • x :=
      (gpiStep_eq_self_iff_eigenvector hx hnorm_pos).mpr ⟨hfix, rfl⟩
    have hv_mu :
        ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
            noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
          ‖T x‖ • v := by
      have hofLp := congrArg (fun z : EuclideanSpace ℂ (noumJointIdx K Nt) ↦
        noumUnstackJointPortion z.ofLp) hTx_mu
      have hlhs :
          noumUnstackJointPortion (T x).ofLp =
            ((noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v)⁻¹ *
              noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v := by
        rw [ofLp_noumNepvEuclideanOp a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hfx hvx]
        simp [x]
      have hrhs : noumUnstackJointPortion (‖T x‖ • x).ofLp = ‖T x‖ • v := by
        ext m
        simp [x, Complex.real_smul]
      rwa [hlhs, hrhs] at hofLp
    have hdetE : IsUnit (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_noumMatrixEKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar hv)
    have hDE_mu :
        (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
          ‖T x‖ • (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v := by
      have hmul := congrArg
        (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec hv_mu
      rwa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetE,
        Matrix.one_mul, Matrix.mulVec_smul] at hmul
    have hquadE_pos :
        0 < v ⬝ᵥ (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v := by
      simpa using (posDef_noumMatrixEKkt a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc fBar
        hv).dotProduct_mulVec_pos hv
    have hmu_eq_lam : ‖T x‖ = lam := by
      have h1 :
          v ⬝ᵥ (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v =
            ‖T x‖ *
              (v ⬝ᵥ (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc fBar v).mulVec v) := by
        rw [hDE_mu, dotProduct_smul, smul_eq_mul]
      have h2 :=
        dotProduct_noumMatrixDKkt_eq_noumLambda_mul_EKkt a γ σnSq P α rTarget rTargetMc ηMc fBar hv
      exact mul_right_cancel₀ hquadE_pos.ne' (h1.symm.trans h2)
    rw [hmu_eq_lam] at hTx_mu
    have hofLp := congrArg WithLp.ofLp hTx_mu
    simpa [hTx_eq, x, Complex.real_smul] using hofLp
  · intro hNepv
    have hofLp : (T x).ofLp = (lam • x).ofLp := by
      simpa [hTx_eq, x, Complex.real_smul] using hNepv
    have hTx_lam : T x = lam • x := by
      rw [← WithLp.toLp_ofLp 2 (T x), ← WithLp.toLp_ofLp 2 (lam • x), hofLp]
    exact ((gpiStep_eq_self_iff_eigenvector hx hlam).mp hTx_lam).1

/-- Any unit-norm fixed point of `noumGpiStep` with nonzero precoder and portion blocks is a joint
first-order KKT stationary point of Problem $\mathscr{P}_5$. -/
theorem noumJointKkt_of_noumGpiStep_fixedPt [NeZero K] (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) {α : ℝ} (hα : 0 < α) (hγ : ∀ k : Fin K, 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P)
    {rTarget : Fin K → ℝ} (hrTarget : ∀ j : Fin K, 0 < rTarget j)
    {rTargetMc ηMc : ℝ} (hrTargetMc : 0 < rTargetMc) (hηMc : 0 < ηMc)
    {fBar : Fin (K + 1) × Fin Nt → ℂ} (hf : fBar ≠ 0)
    {v : Fin (K + 1) → ℝ} (hv : v ≠ 0)
    (hx : ‖(WithLp.toLp 2 (noumStackJoint fBar v) : EuclideanSpace ℂ (noumJointIdx K Nt))‖ = 1)
    (hfix :
      noumGpiStep a γ σnSq P α rTarget rTargetMc ηMc (WithLp.toLp 2 (noumStackJoint fBar v)) =
        WithLp.toLp 2 (noumStackJoint fBar v)) :
    fderiv ℝ
      (fun p : (Fin (K + 1) × Fin Nt → ℂ) × (Fin (K + 1) → ℝ) ↦
        noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc p.1 p.2)
      (fBar, v) = 0 :=
  noumJointKkt_of_combinedNepv a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv
    ((noumGpiStep_fixedPt_iff_combinedNepv a γ σnSq P hα hγ hσ hP hrTarget hrTargetMc hηMc hf hv
      hx).mp hfix)

end ConcreteGpiRsNoum

/-! ### Algorithm 1 Instantaneous Unicast and Multicast Output Rates -/

section Algorithm1OutputRates

variable {K Nt : ℕ}

/-- Radially normalizes a stacked precoder $\bar{\mathbf{f}}^{[\star]}$ to unit Euclidean $\ell_2$
norm so that the total precoder power satisfies
$\|\mathbf{f}_{\sf c}\|^2 + \sum_{j=1}^K \|\mathbf{f}_j\|^2 = 1$. -/
noncomputable def noumNormalizePrecoder (fBarStar : Fin (K + 1) × Fin Nt → ℂ) :
    Fin (K + 1) × Fin Nt → ℂ :=
  (gpiNormalize (WithLp.toLp 2 fBarStar : EuclideanSpace ℂ (Fin (K + 1) × Fin Nt))).ofLp

theorem noumNormalizePrecoder_def (fBarStar : Fin (K + 1) × Fin Nt → ℂ) :
    noumNormalizePrecoder fBarStar =
      (gpiNormalize
        (WithLp.toLp 2 fBarStar : EuclideanSpace ℂ (Fin (K + 1) × Fin Nt))).ofLp := by rfl

/-- Any nonzero stacked precoder normalized via `noumNormalizePrecoder` has unit total RSMA
precoder power. -/
theorem rsmaTotalPrecoderPower_noumNormalizePrecoder {fBarStar : Fin (K + 1) × Fin Nt → ℂ}
    (hf : fBarStar ≠ 0) :
    rsmaTotalPrecoderPower
      (noumUnstackCommon (noumNormalizePrecoder fBarStar))
      (noumUnstackPrivate (noumNormalizePrecoder fBarStar)) = 1 := by
  have htoLp_ne : (WithLp.toLp 2 fBarStar : EuclideanSpace ℂ (Fin (K + 1) × Fin Nt)) ≠ 0 := by
    intro hzero
    exact hf (congrArg WithLp.ofLp hzero)
  have hnorm :
      ‖gpiNormalize (WithLp.toLp 2 fBarStar : EuclideanSpace ℂ (Fin (K + 1) × Fin Nt))‖ = 1 :=
    norm_gpiNormalize htoLp_ne
  rw [rsmaTotalPrecoderPower_def, ← sum_norm_sq_eq_noumUnstack, noumNormalizePrecoder_def,
    ← EuclideanSpace.norm_sq_eq, hnorm, one_pow]

/-- Instantaneous common-stream rate $\min_{k \in \mathcal{K}} R_{{\sf c}, k}^{\sf ins}$ achieved by
the normalized output precoder $\bar{\mathbf{f}}^{[\star]}$ across the synchronized LEO satellite
channels $\mathbf{h}_k = g_k \mathbf{a}_k$. -/
noncomputable def noumAlgorithm1InstCommonRate
    (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ) (σnSq P : ℝ)
    (fBarStar : Fin (K + 1) × Fin Nt → ℂ) : ℝ :=
  let fNorm := noumNormalizePrecoder fBarStar
  ⨅ k : Fin K,
    rsmaInstCommonRate (leoSyncChannelVec (g k) (a k))
      (noumUnstackCommon fNorm) (noumUnstackPrivate fNorm) σnSq P 1

theorem noumAlgorithm1InstCommonRate_def
    (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ) (σnSq P : ℝ)
    (fBarStar : Fin (K + 1) × Fin Nt → ℂ) :
    noumAlgorithm1InstCommonRate g a σnSq P fBarStar =
      ⨅ k : Fin K,
        rsmaInstCommonRate (leoSyncChannelVec (g k) (a k))
          (noumUnstackCommon (noumNormalizePrecoder fBarStar))
          (noumUnstackPrivate (noumNormalizePrecoder fBarStar)) σnSq P 1 := by rfl

/-- Instantaneous unicast rate $R_k^{\sf ins}$ returned by Algorithm 1 for user $k$, combining user
$k$'s instantaneous private rate with user $k$'s allocated fraction of the instantaneous common
rate. -/
noncomputable def noumAlgorithm1UnicastRate
    (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ) (σnSq P : ℝ)
    (fBarStar : Fin (K + 1) × Fin Nt → ℂ) (vStar : Fin (K + 1) → ℝ) (k : Fin K) : ℝ :=
  let fNorm := noumNormalizePrecoder fBarStar
  rsmaInstPrivateRate k (leoSyncChannelVec (g k) (a k))
      (noumUnstackPrivate fNorm) σnSq P 1 +
    noumPortionRatio vStar (Fin.castSucc k) *
      noumAlgorithm1InstCommonRate g a σnSq P fBarStar

theorem noumAlgorithm1UnicastRate_def
    (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ) (σnSq P : ℝ)
    (fBarStar : Fin (K + 1) × Fin Nt → ℂ) (vStar : Fin (K + 1) → ℝ) (k : Fin K) :
    noumAlgorithm1UnicastRate g a σnSq P fBarStar vStar k =
      rsmaInstPrivateRate k (leoSyncChannelVec (g k) (a k))
          (noumUnstackPrivate (noumNormalizePrecoder fBarStar)) σnSq P 1 +
        noumPortionRatio vStar (Fin.castSucc k) *
          noumAlgorithm1InstCommonRate g a σnSq P fBarStar := by rfl

/-- Instantaneous multicast rate $C_{\sf mc}^{\sf ins}$ returned by Algorithm 1, equal to the
multicast portion ratio of the instantaneous common rate. -/
noncomputable def noumAlgorithm1MulticastRate
    (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ) (σnSq P : ℝ)
    (fBarStar : Fin (K + 1) × Fin Nt → ℂ) (vStar : Fin (K + 1) → ℝ) : ℝ :=
  noumPortionRatio vStar (Fin.last K) *
    noumAlgorithm1InstCommonRate g a σnSq P fBarStar

theorem noumAlgorithm1MulticastRate_def
    (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ) (σnSq P : ℝ)
    (fBarStar : Fin (K + 1) × Fin Nt → ℂ) (vStar : Fin (K + 1) → ℝ) :
    noumAlgorithm1MulticastRate g a σnSq P fBarStar vStar =
      noumPortionRatio vStar (Fin.last K) *
        noumAlgorithm1InstCommonRate g a σnSq P fBarStar := by rfl

/-- Equivalently expresses user $k$'s instantaneous common rate on $\mathbf{h}_k = g_k \mathbf{a}_k$
via channel power gain $G_k = |g_k|^2$ on spatial steering vector $\mathbf{a}_k$. -/
theorem rsmaInstCommonRate_leoSyncChannelVec_one (gk : ℂ) (ak fc : Fin Nt → ℂ)
    (f : Fin K → Fin Nt → ℂ) (σnSq P : ℝ) :
    rsmaInstCommonRate (leoSyncChannelVec gk ak) fc f σnSq P 1 =
      rsmaInstCommonRate ak fc f σnSq P (‖gk‖ ^ 2) := by
  simp only [rsmaInstCommonRate_def, one_mul, norm_sq_star_leoSyncChannelVec_dotProduct]

/-- Equivalently expresses user $k$'s instantaneous private rate on
$\mathbf{h}_k = g_k \mathbf{a}_k$ via channel power gain $G_k = |g_k|^2$ on spatial steering vector
$\mathbf{a}_k$. -/
theorem rsmaInstPrivateRate_leoSyncChannelVec_one (k : Fin K) (gk : ℂ) (ak : Fin Nt → ℂ)
    (f : Fin K → Fin Nt → ℂ) (σnSq P : ℝ) :
    rsmaInstPrivateRate k (leoSyncChannelVec gk ak) f σnSq P 1 =
      rsmaInstPrivateRate k ak f σnSq P (‖gk‖ ^ 2) := by
  simp only [rsmaInstPrivateRate_def, one_mul, norm_sq_star_leoSyncChannelVec_dotProduct]

/-- Non-negativity of the Algorithm 1 instantaneous common rate for $\sigma_n^2 > 0$ and $P > 0$. -/
theorem noumAlgorithm1InstCommonRate_nonneg (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ)
    {σnSq P : ℝ} (hσ : 0 < σnSq) (hP : 0 < P) (fBarStar : Fin (K + 1) × Fin Nt → ℂ) :
    0 ≤ noumAlgorithm1InstCommonRate g a σnSq P fBarStar := by
  rw [noumAlgorithm1InstCommonRate_def]
  refine Real.iInf_nonneg fun k ↦ ?_
  rw [rsmaInstCommonRate_eq_rsmaSinrLogRate]
  exact rsmaSinrLogRate_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (div_pos hσ hP) zero_le_one

/-- Non-negativity of every user's Algorithm 1 instantaneous unicast rate $R_k^{\sf ins} \ge 0$. -/
theorem noumAlgorithm1UnicastRate_nonneg (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ)
    {σnSq P : ℝ} (hσ : 0 < σnSq) (hP : 0 < P)
    (fBarStar : Fin (K + 1) × Fin Nt → ℂ) (vStar : Fin (K + 1) → ℝ) (k : Fin K) :
    0 ≤ noumAlgorithm1UnicastRate g a σnSq P fBarStar vStar k := by
  rw [noumAlgorithm1UnicastRate_def]
  have hpriv :
      0 ≤ rsmaInstPrivateRate k (leoSyncChannelVec (g k) (a k))
        (noumUnstackPrivate (noumNormalizePrecoder fBarStar)) σnSq P 1 := by
    rw [rsmaInstPrivateRate_eq_rsmaSinrLogRate]
    exact rsmaSinrLogRate_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (div_pos hσ hP) zero_le_one
  exact add_nonneg hpriv
    (mul_nonneg (noumPortionRatio_nonneg vStar (Fin.castSucc k))
      (noumAlgorithm1InstCommonRate_nonneg g a hσ hP fBarStar))

/-- Non-negativity of the Algorithm 1 instantaneous multicast rate $C_{\sf mc}^{\sf ins} \ge 0$. -/
theorem noumAlgorithm1MulticastRate_nonneg (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ)
    {σnSq P : ℝ} (hσ : 0 < σnSq) (hP : 0 < P)
    (fBarStar : Fin (K + 1) × Fin Nt → ℂ) (vStar : Fin (K + 1) → ℝ) :
    0 ≤ noumAlgorithm1MulticastRate g a σnSq P fBarStar vStar := by
  rw [noumAlgorithm1MulticastRate_def]
  exact mul_nonneg (noumPortionRatio_nonneg vStar (Fin.last K))
    (noumAlgorithm1InstCommonRate_nonneg g a hσ hP fBarStar)

/-- Exact common-rate budget conservation for Algorithm 1: when $\mathbf{v}^{[\star]} \neq 0$, the
unicast common-rate portions and the instantaneous multicast rate sum to the instantaneous common
rate $\min_{k \in \mathcal{K}} R_{{\sf c}, k}^{\sf ins}$. -/
theorem noumAlgorithm1CommonBudget_eq (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ) (σnSq P : ℝ)
    (fBarStar : Fin (K + 1) × Fin Nt → ℂ) {vStar : Fin (K + 1) → ℝ} (hv : vStar ≠ 0) :
    (∑ k : Fin K,
        noumPortionRatio vStar (Fin.castSucc k) *
          noumAlgorithm1InstCommonRate g a σnSq P fBarStar) +
      noumAlgorithm1MulticastRate g a σnSq P fBarStar vStar =
      noumAlgorithm1InstCommonRate g a σnSq P fBarStar := by
  rw [noumAlgorithm1MulticastRate_def, ← Finset.sum_mul, ← add_mul, ← Fin.sum_univ_castSucc,
    sum_noumPortionRatio hv, one_mul]

/-- Common-stream decodability at every user $k$: when $\mathbf{v}^{[\star]} \neq 0$, the total
allocated instantaneous common-stream budget does not exceed user $k$'s instantaneous decodable
common rate $R_{{\sf c}, k}^{\sf ins}$. -/
theorem noumAlgorithm1CommonBudget_le_userInstCommonRate (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ)
    (σnSq P : ℝ) (fBarStar : Fin (K + 1) × Fin Nt → ℂ) {vStar : Fin (K + 1) → ℝ} (hv : vStar ≠ 0)
    (k : Fin K) :
    (∑ j : Fin K,
        noumPortionRatio vStar (Fin.castSucc j) *
          noumAlgorithm1InstCommonRate g a σnSq P fBarStar) +
      noumAlgorithm1MulticastRate g a σnSq P fBarStar vStar ≤
      rsmaInstCommonRate (leoSyncChannelVec (g k) (a k))
        (noumUnstackCommon (noumNormalizePrecoder fBarStar))
        (noumUnstackPrivate (noumNormalizePrecoder fBarStar)) σnSq P 1 := by
  rw [noumAlgorithm1CommonBudget_eq g a σnSq P fBarStar hv, noumAlgorithm1InstCommonRate_def]
  exact ciInf_le (Set.finite_range _).bddBelow k

/-- Total instantaneous sum-rate identity for Algorithm 1: when $\mathbf{v}^{[\star]} \neq 0$, the
sum of all $K$ instantaneous unicast rates plus the instantaneous multicast rate equals the sum of
the $K$ instantaneous private rates plus the instantaneous common rate. -/
theorem sum_noumAlgorithm1UnicastRate_add_multicast (g : Fin K → ℂ) (a : Fin K → Fin Nt → ℂ)
    (σnSq P : ℝ) (fBarStar : Fin (K + 1) × Fin Nt → ℂ) {vStar : Fin (K + 1) → ℝ}
    (hv : vStar ≠ 0) :
    (∑ k : Fin K, noumAlgorithm1UnicastRate g a σnSq P fBarStar vStar k) +
      noumAlgorithm1MulticastRate g a σnSq P fBarStar vStar =
      (∑ k : Fin K,
        rsmaInstPrivateRate k (leoSyncChannelVec (g k) (a k))
          (noumUnstackPrivate (noumNormalizePrecoder fBarStar)) σnSq P 1) +
        noumAlgorithm1InstCommonRate g a σnSq P fBarStar := by
  simp_rw [noumAlgorithm1UnicastRate_def]
  rw [Finset.sum_add_distrib, add_assoc, noumAlgorithm1CommonBudget_eq g a σnSq P fBarStar hv]

end Algorithm1OutputRates

end Papers.arxiv_2408_02872

end
