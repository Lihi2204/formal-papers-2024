module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Fogg, Jaime Ortiz, Ivan Pocrnić, J. A.
   Julian Hall, Gregor Gorjanc, "Robust Optimal Contribution Selection", arXiv:2412.02888,
   https://arxiv.org/abs/2412.02888. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2412_02888.RobustReformulation

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sequential Quadratic Programming Cutting-Plane Approximation for Robust OCS

This module formalizes Section 4 of *Robust Optimal Contribution Selection* (`arXiv:2412.02888`):

1. **Tangent-plane gradient and soundness (`eq:robust-ocs-sqp`)**: `sqpPlaneGrad`, Fréchet
   differentiability and exact gradient `hasGradientAt_sqrt_quadForm` of `√(w ⬝ᵥ (Omega *ᵥ w))`
   away from `0`, non-vanishing on probability/sire-dam cohorts (`ne_zero_of_sum_eq_one`,
   `exists_pos_of_nonneg_sum_eq_one`, `ne_zero_of_isSireDamFeasible`), and global
   supporting-hyperplane underestimator soundness (`sqpPlaneGrad_dotProduct_le_sqrt`,
   `sqpPlaneGrad_dotProduct_self`).
2. **SQP master quadratic program (`eq:robust-ocs-sqp`)**: `IsSQPFeasible`, `IsSQPOptimal`,
   convexity of the master Hessian (`posSemidef_sqpQPHessian`), and exact reduction to
   `Optimization.IsQPPrimalOpt` on `ι ⊕ Unit` (`isSQPOptimal_iff_isQPPrimalOpt`).
3. **Outer approximation, cutting-plane monotonicity, strict separation, and gap certification**:
   containment of conic feasibility (`isSQPFeasible_of_isConicFeasible`), global upper-bound
   property (`robustOcsSqrtObj_le_sqpOpt`), monotonicity when appending planes via `Fin.snoc`,
   strict cut separation when `z < √(w ⬝ᵥ (Omega *ᵥ w))`, and exact/approximate optimality
   certificates under the `|z - √(w ⬝ᵥ (Omega *ᵥ w))| ≤ eps` stopping criterion.

## Main declarations

- `Papers.arxiv_2412_02888.sqpPlaneGrad`,
  `Papers.arxiv_2412_02888.hasGradientAt_sqrt_quadForm`,
  `Papers.arxiv_2412_02888.sqpPlaneGrad_dotProduct_le_sqrt`,
  `Papers.arxiv_2412_02888.sqpPlaneGrad_dotProduct_self`.
- `Papers.arxiv_2412_02888.IsSQPFeasible`, `Papers.arxiv_2412_02888.IsSQPOptimal`,
  `Papers.arxiv_2412_02888.sqpQPHessian`, `Papers.arxiv_2412_02888.posSemidef_sqpQPHessian`,
  `Papers.arxiv_2412_02888.sqpQPGrad`, `Papers.arxiv_2412_02888.sqpQPMatrix`,
  `Papers.arxiv_2412_02888.sqpQPRHS`, `Papers.arxiv_2412_02888.isSQPOptimal_iff_isQPPrimalOpt`.
- `Papers.arxiv_2412_02888.isSQPFeasible_of_isConicFeasible`,
  `Papers.arxiv_2412_02888.robustOcsSqrtObj_le_sqpOpt`,
  `Papers.arxiv_2412_02888.sqpOpt_antitone_snoc`,
  `Papers.arxiv_2412_02888.not_isSQPFeasible_snoc_of_lt_sqrt`,
  `Papers.arxiv_2412_02888.isRobustOCSOptimal_of_isSQPOptimal_zero_gap`,
  `Papers.arxiv_2412_02888.robustOcsSqrtObj_sub_le_of_isSQPOptimal_gap`.

## Source correspondence

- `\label{sect:SQP}`, `\label{eq:robust-ocs-sqp}`: `sqpPlaneGrad`,
  `hasGradientAt_sqrt_quadForm`, `sqpPlaneGrad_dotProduct_le_sqrt`, `IsSQPFeasible`,
  `IsSQPOptimal`, `posSemidef_sqpQPHessian`, `isSQPOptimal_iff_isQPPrimalOpt`,
  `robustOcsSqrtObj_le_sqpOpt`, `sqpOpt_antitone_snoc`, `not_isSQPFeasible_snoc_of_lt_sqrt`,
  `isRobustOCSOptimal_of_isSQPOptimal_zero_gap`, `robustOcsSqrtObj_sub_le_of_isSQPOptimal_gap`.
-/

@[expose] public section

namespace Papers.arxiv_2412_02888

open Matrix
open scoped InnerProductSpace

section NoFintype

variable {ι : Type*}

/-- Any vector whose entries sum to `1` is nonzero. -/
theorem ne_zero_of_sum_eq_one [Fintype ι] {w : ι → ℝ} (hsum : ∑ i, w i = 1) : w ≠ 0 := by
  intro h0
  rw [h0] at hsum
  simp at hsum

/-- Any nonnegative vector whose entries sum to `1` has a strictly positive entry. -/
theorem exists_pos_of_nonneg_sum_eq_one [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) : ∃ i, 0 < w i := by
  by_contra hnone
  push Not at hnone
  have hzero : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnone i) (hw i)
  linarith

/-- Any sire/dam feasible vector is nonzero. -/
theorem ne_zero_of_isSireDamFeasible {S D : Finset ι} {w : ι → ℝ}
    (hSD : IsSireDamFeasible S D w) : w ≠ 0 := by
  intro h0
  have hS := hSD.1
  rw [h0] at hS
  simp at hS

private lemma isSymm_of_posSemidef_sqp {A : Matrix ι ι ℝ} (hA : A.PosSemidef) : A.IsSymm := by
  ext i j
  simpa [Matrix.conjTranspose] using congr_fun (congr_fun hA.isHermitian.eq i) j

end NoFintype

section TangentPlanes

variable {ι : Type*} [Fintype ι]

/-- Gradient of `f(w) = √(w ⬝ᵥ (Omega *ᵥ w))` at `wk`, namely
`(√(wk ⬝ᵥ (Omega *ᵥ wk)))⁻¹ • (Omega *ᵥ wk)`. -/
noncomputable def sqpPlaneGrad (Omega : Matrix ι ι ℝ) (wk : ι → ℝ) : ι → ℝ :=
  (Real.sqrt (wk ⬝ᵥ (Omega *ᵥ wk)))⁻¹ • (Omega *ᵥ wk)

/-- Definitional equality for `sqpPlaneGrad`. -/
theorem sqpPlaneGrad_def (Omega : Matrix ι ι ℝ) (wk : ι → ℝ) :
    sqpPlaneGrad Omega wk = (Real.sqrt (wk ⬝ᵥ (Omega *ᵥ wk)))⁻¹ • (Omega *ᵥ wk) := rfl

/-- At `wk = 0`, `sqpPlaneGrad Omega 0 = 0`. -/
@[simp, grind =]
theorem sqpPlaneGrad_zero (Omega : Matrix ι ι ℝ) : sqpPlaneGrad Omega 0 = 0 := by
  simp [sqpPlaneGrad_def]

private lemma exists_factor_mul_transpose_self_sqp {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃ E : Matrix ι ι ℝ, A = E * Eᵀ := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hAf : (A.submatrix e.symm e.symm).PosSemidef := hA.submatrix e.symm
  obtain ⟨L, -, -, hL⟩ := hAf.exists_isLowerTriangular_mul_transpose_self
  refine ⟨L.submatrix e e, ?_⟩
  have hmul : L.submatrix e e * (L.submatrix e e)ᵀ = (L * Lᵀ).submatrix e e := by
    rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul_equiv L Lᵀ e e e]
  rw [hmul, ← hL]
  ext i j
  simp

private lemma euclidean_inner_eq_dotProduct_sqp (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma hasGradientAt_quadForm (Omega : Matrix ι ι ℝ) (hOmega : Omega.IsSymm) (w : ι → ℝ) :
    HasGradientAt (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (Omega *ᵥ x.ofLp))
      (WithLp.toLp 2 ((2 : ℝ) • (Omega *ᵥ w))) (WithLp.toLp 2 w) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε
  let C : ℝ := ∑ i : ι, ∑ j : ι, |Omega i j|
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι)
    (div_pos hε hC1)) fun h hh ↦ ?_
  have hh_lt : ‖h‖ < ε / (C + 1) := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hsym : ∀ u v : ι → ℝ, u ⬝ᵥ (Omega *ᵥ v) = v ⬝ᵥ (Omega *ᵥ u) := fun u v ↦ by
    calc u ⬝ᵥ (Omega *ᵥ v) = (u ᵥ* Omega) ⬝ᵥ v := dotProduct_mulVec u Omega v
      _ = (Omegaᵀ *ᵥ u) ⬝ᵥ v := by rw [← mulVec_transpose]
      _ = (Omega *ᵥ u) ⬝ᵥ v := by rw [hOmega.eq]
      _ = v ⬝ᵥ (Omega *ᵥ u) := dotProduct_comm _ _
  have hrem : (WithLp.toLp 2 w + h).ofLp ⬝ᵥ (Omega *ᵥ (WithLp.toLp 2 w + h).ofLp) -
      w ⬝ᵥ (Omega *ᵥ w) -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (WithLp.toLp 2 ((2 : ℝ) • (Omega *ᵥ w)))) h =
      h.ofLp ⬝ᵥ (Omega *ᵥ h.ofLp) := by
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (WithLp.toLp 2 ((2 : ℝ) • (Omega *ᵥ w)))) h =
        ((2 : ℝ) • (Omega *ᵥ w)) ⬝ᵥ h.ofLp := by
      rw [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_dotProduct_sqp]
    change (w + h.ofLp) ⬝ᵥ (Omega *ᵥ (w + h.ofLp)) - w ⬝ᵥ (Omega *ᵥ w) - _ = _
    rw [hdual, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      smul_dotProduct, smul_eq_mul, hsym w h.ofLp, dotProduct_comm (Omega *ᵥ w) h.ofLp]
    ring
  have hcoord : ∀ i : ι, |h.ofLp i| ≤ ‖h‖ := fun i ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
  have hbound : |h.ofLp ⬝ᵥ (Omega *ᵥ h.ofLp)| ≤ C * ‖h‖ ^ 2 := by
    have heq : h.ofLp ⬝ᵥ (Omega *ᵥ h.ofLp) =
        ∑ i : ι, ∑ j : ι, Omega i j * (h.ofLp i * h.ofLp j) :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; simp only [C, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul, sq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (norm_nonneg h)) (abs_nonneg _)
  have hCδ : C * (ε / (C + 1)) ≤ ε := by
    simpa [mul_div_assoc] using (div_le_iff₀ hC1).mpr (by nlinarith : C * ε ≤ ε * (C + 1))
  change ‖(WithLp.toLp 2 w + h).ofLp ⬝ᵥ (Omega *ᵥ (WithLp.toLp 2 w + h).ofLp) -
      w ⬝ᵥ (Omega *ᵥ w) -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (WithLp.toLp 2 ((2 : ℝ) • (Omega *ᵥ w)))) h‖ ≤ ε * ‖h‖
  rw [hrem, Real.norm_eq_abs]
  calc |h.ofLp ⬝ᵥ (Omega *ᵥ h.ofLp)| ≤ C * ‖h‖ ^ 2 := hbound
    _ = C * ‖h‖ * ‖h‖ := by ring
    _ ≤ C * (ε / (C + 1)) * ‖h‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hh_lt.le hC_nn) (norm_nonneg h)
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hCδ (norm_nonneg h)

/-- Exact gradient of `f(w) = √(w ⬝ᵥ (Omega *ᵥ w))` at any `w ≠ 0` when `Omega.PosDef`. -/
theorem hasGradientAt_sqrt_quadForm {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosDef)
    {w : ι → ℝ} (hw : w ≠ 0) :
    HasGradientAt (fun x : EuclideanSpace ℝ ι ↦ Real.sqrt (x.ofLp ⬝ᵥ (Omega *ᵥ x.ofLp)))
      (WithLp.toLp 2 (sqpPlaneGrad Omega w)) (WithLp.toLp 2 w) := by
  have hq_pos : 0 < w ⬝ᵥ (Omega *ᵥ w) := by simpa using hOmega.dotProduct_mulVec_pos hw
  have hgrad_q := hasGradientAt_quadForm Omega (isSymm_of_posSemidef_sqp hOmega.posSemidef) w
  have hcomp := (Real.hasDerivAt_sqrt hq_pos.ne').comp_hasFDerivAt (WithLp.toLp 2 w)
    hgrad_q.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have hderiv : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
      (WithLp.toLp 2 (sqpPlaneGrad Omega w)) =
      (1 / (2 * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)))) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
          (WithLp.toLp 2 ((2 : ℝ) • (Omega *ᵥ w))) := by
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_dotProduct_sqp]
    change sqpPlaneGrad Omega w ⬝ᵥ v.ofLp =
      1 / (2 * Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) * (((2 : ℝ) • (Omega *ᵥ w)) ⬝ᵥ v.ofLp)
    rw [sqpPlaneGrad_def, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have hs_ne : Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    field_simp [hs_ne]
  rw [hderiv]
  exact hcomp

/-- Soundness of the tangent-plane underestimator: for `Omega.PosSemidef` and all `wk w : ι → ℝ`,
`sqpPlaneGrad Omega wk ⬝ᵥ w ≤ √(w ⬝ᵥ (Omega *ᵥ w))`. -/
theorem sqpPlaneGrad_dotProduct_le_sqrt {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosSemidef)
    (wk w : ι → ℝ) :
    sqpPlaneGrad Omega wk ⬝ᵥ w ≤ Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) := by
  obtain ⟨E, hE⟩ := exists_factor_mul_transpose_self_sqp hOmega
  let uk : EuclideanSpace ℝ ι := WithLp.toLp 2 (Eᵀ *ᵥ wk)
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 (Eᵀ *ᵥ w)
  have huk_sq : wk ⬝ᵥ (Omega *ᵥ wk) = ‖uk‖ ^ 2 := by
    rw [hE, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      EuclideanSpace.norm_sq_eq]
    simp only [uk, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hu_sq : w ⬝ᵥ (Omega *ᵥ w) = ‖u‖ ^ 2 := by
    rw [hE, ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      EuclideanSpace.norm_sq_eq]
    simp only [u, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hinner : (Omega *ᵥ wk) ⬝ᵥ w = ⟪uk, u⟫_ℝ := by
    rw [euclidean_inner_eq_dotProduct_sqp, hE, ← Matrix.mulVec_mulVec,
      dotProduct_comm (E *ᵥ (Eᵀ *ᵥ wk)) w, dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dotProduct_comm]
  rw [sqpPlaneGrad_def, smul_dotProduct, smul_eq_mul, hinner, huk_sq, hu_sq,
    Real.sqrt_sq (norm_nonneg uk), Real.sqrt_sq (norm_nonneg u)]
  by_cases huk0 : ‖uk‖ = 0
  · simp [huk0, norm_nonneg u]
  · have huk_pos : 0 < ‖uk‖ := lt_of_le_of_ne (norm_nonneg uk) (Ne.symm huk0)
    have hcs : ⟪uk, u⟫_ℝ ≤ ‖uk‖ * ‖u‖ := real_inner_le_norm uk u
    calc ‖uk‖⁻¹ * ⟪uk, u⟫_ℝ ≤ ‖uk‖⁻¹ * (‖uk‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr huk_pos.le)
      _ = ‖u‖ := by field_simp [huk_pos.ne']

/-- Exactness of the tangent plane at its base point `wk`:
`sqpPlaneGrad Omega wk ⬝ᵥ wk = √(wk ⬝ᵥ (Omega *ᵥ wk))`. -/
theorem sqpPlaneGrad_dotProduct_self {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosSemidef)
    (wk : ι → ℝ) :
    sqpPlaneGrad Omega wk ⬝ᵥ wk = Real.sqrt (wk ⬝ᵥ (Omega *ᵥ wk)) := by
  rw [sqpPlaneGrad_def, smul_dotProduct, smul_eq_mul, dotProduct_comm (Omega *ᵥ wk) wk]
  have hnn : 0 ≤ wk ⬝ᵥ (Omega *ᵥ wk) := by simpa using hOmega.dotProduct_mulVec_nonneg wk
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · simp [← h0]
  · have hs_pos : 0 < Real.sqrt (wk ⬝ᵥ (Omega *ᵥ wk)) := Real.sqrt_pos.mpr hpos
    calc (Real.sqrt (wk ⬝ᵥ (Omega *ᵥ wk)))⁻¹ * (wk ⬝ᵥ (Omega *ᵥ wk))
        = (Real.sqrt (wk ⬝ᵥ (Omega *ᵥ wk)))⁻¹ * (Real.sqrt (wk ⬝ᵥ (Omega *ᵥ wk))) ^ 2 := by
          rw [Real.sq_sqrt hnn]
      _ = Real.sqrt (wk ⬝ᵥ (Omega *ᵥ wk)) := by field_simp [hs_pos.ne']

/-- Equivalence between the normalized tangent-plane cut `sqpPlaneGrad Omega wk ⬝ᵥ w ≤ z` and
the cleared-denominator form `(Omega *ᵥ wk) ⬝ᵥ w ≤ √(wk ⬝ᵥ (Omega *ᵥ wk)) * z` whenever
`0 < wk ⬝ᵥ (Omega *ᵥ wk)`. -/
theorem sqpPlaneGrad_dotProduct_le_iff {Omega : Matrix ι ι ℝ} {wk w : ι → ℝ}
    (hwk : 0 < wk ⬝ᵥ (Omega *ᵥ wk)) (z : ℝ) :
    sqpPlaneGrad Omega wk ⬝ᵥ w ≤ z ↔
      (Omega *ᵥ wk) ⬝ᵥ w ≤ Real.sqrt (wk ⬝ᵥ (Omega *ᵥ wk)) * z := by
  have hs_pos : 0 < Real.sqrt (wk ⬝ᵥ (Omega *ᵥ wk)) := Real.sqrt_pos.mpr hwk
  rw [sqpPlaneGrad_def, smul_dotProduct, smul_eq_mul, inv_mul_le_iff₀ hs_pos]

end TangentPlanes

section SQPMaster

section NoFintypeMaster

variable {ι κ_con κ_cut : Type*}

/-- Block Hessian of the SQP master QP on `ι ⊕ Unit` (`fromBlocks (lam • Sigma) 0 0 0`). -/
def sqpQPHessian (Sigma : Matrix ι ι ℝ) (lam : ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (lam • Sigma) 0 0 0

/-- Definitional equality for `sqpQPHessian`. -/
theorem sqpQPHessian_def (Sigma : Matrix ι ι ℝ) (lam : ℝ) :
    sqpQPHessian Sigma lam = Matrix.fromBlocks (lam • Sigma) 0 0 0 := rfl

@[simp, grind =]
theorem sqpQPHessian_inl_inl (Sigma : Matrix ι ι ℝ) (lam : ℝ) (i j : ι) :
    sqpQPHessian Sigma lam (Sum.inl i) (Sum.inl j) = lam * Sigma i j := rfl

@[simp, grind =]
theorem sqpQPHessian_inl_inr (Sigma : Matrix ι ι ℝ) (lam : ℝ) (i : ι) (u : Unit) :
    sqpQPHessian Sigma lam (Sum.inl i) (Sum.inr u) = 0 := rfl

@[simp, grind =]
theorem sqpQPHessian_inr_inl (Sigma : Matrix ι ι ℝ) (lam : ℝ) (u : Unit) (j : ι) :
    sqpQPHessian Sigma lam (Sum.inr u) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem sqpQPHessian_inr_inr (Sigma : Matrix ι ι ℝ) (lam : ℝ) (u₁ u₂ : Unit) :
    sqpQPHessian Sigma lam (Sum.inr u₁) (Sum.inr u₂) = 0 := rfl

/-- Convexity of the SQP master QP Hessian: `sqpQPHessian Sigma lam` is positive semidefinite
whenever `Sigma.PosSemidef` and `0 ≤ lam`. -/
theorem posSemidef_sqpQPHessian {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.PosSemidef) {lam : ℝ}
    (hlam : 0 ≤ lam) : (sqpQPHessian Sigma lam).PosSemidef := by
  have hH : (lam • Sigma).PosSemidef := hSigma.smul hlam
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [sqpQPHessian_def]
    exact Matrix.isHermitian_fromBlocks_iff.mpr
      ⟨hH.isHermitian, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero,
        Matrix.isHermitian_zero⟩
  · let y : ι →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
    have hsupp : y.support = x.support.preimage Sum.inl Sum.inl_injective.injOn := by
      ext i; simp [y]
    have hinner : ∀ r ∈ x.support,
        (x.sum fun c xc ↦ star (x r) * sqpQPHessian Sigma lam r c * xc) =
          match r with
          | Sum.inl i => y.sum fun j yj ↦ star (y i) * (lam • Sigma) i j * yj
          | Sum.inr _ => 0 := by
      intro r _
      rcases r with i | u
      · simp only [Finsupp.sum, hsupp]
        rw [← Finset.sum_preimage Sum.inl x.support Sum.inl_injective.injOn
          (fun c ↦ star (x (Sum.inl i)) * sqpQPHessian Sigma lam (Sum.inl i) c * x c)
          fun c _ hc ↦ by
            rcases c with j | u
            · exact (hc ⟨j, rfl⟩).elim
            · simp]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [y]
      · exact Finset.sum_eq_zero fun c _ ↦ by
          rcases c with j | v <;> simp
    have hquad :
        (x.sum fun r xr ↦ x.sum fun c xc ↦ star xr * sqpQPHessian Sigma lam r c * xc) =
          (y.sum fun i yi ↦ y.sum fun j yj ↦ star yi * (lam • Sigma) i j * yj) := by
      calc (x.sum fun r xr ↦ x.sum fun c xc ↦ star xr * sqpQPHessian Sigma lam r c * xc)
          = ∑ r ∈ x.support,
              (match r with
              | Sum.inl i => y.sum fun j yj ↦ star (y i) * (lam • Sigma) i j * yj
              | Sum.inr _ => 0) := Finset.sum_congr rfl hinner
        _ = y.sum fun i _ ↦ y.sum fun j yj ↦ star (y i) * (lam • Sigma) i j * yj := by
              let f : ι ⊕ Unit → ℝ := fun r ↦ match r with
                | Sum.inl i => y.sum fun j yj ↦ star (y i) * (lam • Sigma) i j * yj
                | Sum.inr _ => 0
              have hf : ∑ r ∈ x.support, f r =
                  ∑ i ∈ x.support.preimage Sum.inl Sum.inl_injective.injOn, f (Sum.inl i) := by
                refine (Finset.sum_preimage Sum.inl x.support Sum.inl_injective.injOn f
                  fun c _ hc ↦ ?_).symm
                rcases c with j | u
                · exact (hc ⟨j, rfl⟩).elim
                · rfl
              simpa only [f, Finsupp.sum, hsupp] using hf
    rw [hquad]
    exact hH.2 y

/-- Linear gradient vector of the SQP master QP on `ι ⊕ Unit`
(`Sum.elim (-muBar) (fun _ ↦ kappa)`). -/
def sqpQPGrad (muBar : ι → ℝ) (kappa : ℝ) : ι ⊕ Unit → ℝ :=
  Sum.elim (-muBar) (fun _ ↦ kappa)

/-- Definitional equality for `sqpQPGrad`. -/
theorem sqpQPGrad_def (muBar : ι → ℝ) (kappa : ℝ) :
    sqpQPGrad muBar kappa = Sum.elim (-muBar) (fun _ ↦ kappa) := rfl

@[simp, grind =]
theorem sqpQPGrad_inl (muBar : ι → ℝ) (kappa : ℝ) (i : ι) :
    sqpQPGrad muBar kappa (Sum.inl i) = -muBar i := rfl

@[simp, grind =]
theorem sqpQPGrad_inr (muBar : ι → ℝ) (kappa : ℝ) (u : Unit) :
    sqpQPGrad muBar kappa (Sum.inr u) = kappa := rfl

/-- Right-hand side vector for the SQP master QP. -/
def sqpQPRHS (l u : ι → ℝ) (m : κ_con → ℝ) :
    ((κ_con ⊕ κ_con) ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ κ_cut) → ℝ
  | Sum.inl r0 => ocsQPRHS l u m r0
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 0

/-- Definitional equality for `sqpQPRHS`. -/
theorem sqpQPRHS_def (l u : ι → ℝ) (m : κ_con → ℝ) :
    (sqpQPRHS l u m : ((κ_con ⊕ κ_con) ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ κ_cut) → ℝ) = fun r ↦ match r with
      | Sum.inl r0 => ocsQPRHS l u m r0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr _) => 0 := by
  ext r; rcases r with r0 | (u₀ | k) <;> rfl

@[simp, grind =]
theorem sqpQPRHS_inl (l u : ι → ℝ) (m : κ_con → ℝ) (r0 : (κ_con ⊕ κ_con) ⊕ (ι ⊕ ι)) :
    sqpQPRHS (κ_cut := κ_cut) l u m (Sum.inl r0) = ocsQPRHS l u m r0 := rfl

@[simp, grind =]
theorem sqpQPRHS_inr_inl (l u : ι → ℝ) (m : κ_con → ℝ) (u₀ : Unit) :
    sqpQPRHS (κ_cut := κ_cut) l u m (Sum.inr (Sum.inl u₀)) = 0 := rfl

@[simp, grind =]
theorem sqpQPRHS_inr_inr (l u : ι → ℝ) (m : κ_con → ℝ) (k : κ_cut) :
    sqpQPRHS l u m (Sum.inr (Sum.inr k)) = 0 := rfl

end NoFintypeMaster

variable {ι κ_con κ_cut : Type*} [Fintype ι]

/-- Feasibility for the SQP cutting-plane QP with anchor points `W`. -/
def IsSQPFeasible (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ)
    (Omega : Matrix ι ι ℝ) (W : κ_cut → ι → ℝ) (w : ι → ℝ) (z : ℝ) : Prop :=
  IsOCSFeasible l u M m w ∧ 0 ≤ z ∧ ∀ k, sqpPlaneGrad Omega (W k) ⬝ᵥ w ≤ z

/-- Definitional equality for `IsSQPFeasible`. -/
theorem isSQPFeasible_def (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ)
    (Omega : Matrix ι ι ℝ) (W : κ_cut → ι → ℝ) (w : ι → ℝ) (z : ℝ) :
    IsSQPFeasible l u M m Omega W w z =
      (IsOCSFeasible l u M m w ∧ 0 ≤ z ∧ ∀ k, sqpPlaneGrad Omega (W k) ⬝ᵥ w ≤ z) := rfl

/-- Logical characterization of `IsSQPFeasible`. -/
@[simp, grind =]
theorem isSQPFeasible_iff {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ}
    {Omega : Matrix ι ι ℝ} {W : κ_cut → ι → ℝ} {w : ι → ℝ} {z : ℝ} :
    IsSQPFeasible l u M m Omega W w z ↔
      IsOCSFeasible l u M m w ∧ 0 ≤ z ∧ ∀ k, sqpPlaneGrad Omega (W k) ⬝ᵥ w ≤ z := Iff.rfl

/-- Global optimality for the SQP cutting-plane QP. -/
def IsSQPOptimal (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ) (kappa lam : ℝ)
    (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ) (W : κ_cut → ι → ℝ)
    (w : ι → ℝ) (z : ℝ) : Prop :=
  IsSQPFeasible l u M m Omega W w z ∧
    ∀ v t, IsSQPFeasible l u M m Omega W v t →
      conicObj muBar Sigma kappa lam v t ≤ conicObj muBar Sigma kappa lam w z

/-- Definitional equality for `IsSQPOptimal`. -/
theorem isSQPOptimal_def (muBar : ι → ℝ) (Omega Sigma : Matrix ι ι ℝ) (kappa lam : ℝ)
    (l u : ι → ℝ) (M : Matrix κ_con ι ℝ) (m : κ_con → ℝ) (W : κ_cut → ι → ℝ)
    (w : ι → ℝ) (z : ℝ) :
    IsSQPOptimal muBar Omega Sigma kappa lam l u M m W w z =
      (IsSQPFeasible l u M m Omega W w z ∧
        ∀ v t, IsSQPFeasible l u M m Omega W v t →
          conicObj muBar Sigma kappa lam v t ≤ conicObj muBar Sigma kappa lam w z) := rfl

/-- Logical characterization of `IsSQPOptimal`. -/
@[simp, grind =]
theorem isSQPOptimal_iff {muBar : ι → ℝ} {Omega Sigma : Matrix ι ι ℝ} {kappa lam : ℝ}
    {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ} {W : κ_cut → ι → ℝ}
    {w : ι → ℝ} {z : ℝ} :
    IsSQPOptimal muBar Omega Sigma kappa lam l u M m W w z ↔
      IsSQPFeasible l u M m Omega W w z ∧
        ∀ v t, IsSQPFeasible l u M m Omega W v t →
          conicObj muBar Sigma kappa lam v t ≤ conicObj muBar Sigma kappa lam w z := Iff.rfl

/-- Linear inequality constraint matrix for the SQP master QP on `ι ⊕ Unit`. -/
noncomputable def sqpQPMatrix [DecidableEq ι] (M : Matrix κ_con ι ℝ) (Omega : Matrix ι ι ℝ)
    (W : κ_cut → ι → ℝ) :
    Matrix (((κ_con ⊕ κ_con) ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ κ_cut)) (ι ⊕ Unit) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl r0 => match c with
      | Sum.inl j => ocsQPMatrix M r0 j
      | Sum.inr _ => 0
    | Sum.inr (Sum.inl _) => match c with
      | Sum.inl _ => 0
      | Sum.inr _ => -1
    | Sum.inr (Sum.inr k) => match c with
      | Sum.inl j => sqpPlaneGrad Omega (W k) j
      | Sum.inr _ => -1

/-- Definitional equality for `sqpQPMatrix`. -/
theorem sqpQPMatrix_def [DecidableEq ι] (M : Matrix κ_con ι ℝ) (Omega : Matrix ι ι ℝ)
    (W : κ_cut → ι → ℝ) :
    sqpQPMatrix M Omega W = Matrix.of fun r c ↦ match r with
      | Sum.inl r0 => match c with
        | Sum.inl j => ocsQPMatrix M r0 j
        | Sum.inr _ => 0
      | Sum.inr (Sum.inl _) => match c with
        | Sum.inl _ => 0
        | Sum.inr _ => -1
      | Sum.inr (Sum.inr k) => match c with
        | Sum.inl j => sqpPlaneGrad Omega (W k) j
        | Sum.inr _ => -1 := rfl

@[simp, grind =]
theorem sqpQPMatrix_inl_inl [DecidableEq ι] (M : Matrix κ_con ι ℝ) (Omega : Matrix ι ι ℝ)
    (W : κ_cut → ι → ℝ) (r0 : (κ_con ⊕ κ_con) ⊕ (ι ⊕ ι)) (j : ι) :
    sqpQPMatrix M Omega W (Sum.inl r0) (Sum.inl j) = ocsQPMatrix M r0 j := rfl

@[simp, grind =]
theorem sqpQPMatrix_inl_inr [DecidableEq ι] (M : Matrix κ_con ι ℝ) (Omega : Matrix ι ι ℝ)
    (W : κ_cut → ι → ℝ) (r0 : (κ_con ⊕ κ_con) ⊕ (ι ⊕ ι)) (u : Unit) :
    sqpQPMatrix M Omega W (Sum.inl r0) (Sum.inr u) = 0 := rfl

@[simp, grind =]
theorem sqpQPMatrix_inr_inl_inl [DecidableEq ι] (M : Matrix κ_con ι ℝ) (Omega : Matrix ι ι ℝ)
    (W : κ_cut → ι → ℝ) (u : Unit) (j : ι) :
    sqpQPMatrix M Omega W (Sum.inr (Sum.inl u)) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem sqpQPMatrix_inr_inl_inr [DecidableEq ι] (M : Matrix κ_con ι ℝ) (Omega : Matrix ι ι ℝ)
    (W : κ_cut → ι → ℝ) (u₁ u₂ : Unit) :
    sqpQPMatrix M Omega W (Sum.inr (Sum.inl u₁)) (Sum.inr u₂) = -1 := rfl

@[simp, grind =]
theorem sqpQPMatrix_inr_inr_inl [DecidableEq ι] (M : Matrix κ_con ι ℝ) (Omega : Matrix ι ι ℝ)
    (W : κ_cut → ι → ℝ) (k : κ_cut) (j : ι) :
    sqpQPMatrix M Omega W (Sum.inr (Sum.inr k)) (Sum.inl j) = sqpPlaneGrad Omega (W k) j := rfl

@[simp, grind =]
theorem sqpQPMatrix_inr_inr_inr [DecidableEq ι] (M : Matrix κ_con ι ℝ) (Omega : Matrix ι ι ℝ)
    (W : κ_cut → ι → ℝ) (k : κ_cut) (u : Unit) :
    sqpQPMatrix M Omega W (Sum.inr (Sum.inr k)) (Sum.inr u) = -1 := rfl

/-- Exact equivalence between `Optimization.IsQPFeasible` for `(sqpQPMatrix, sqpQPRHS)` and
`IsSQPFeasible`. -/
theorem isQPFeasible_sqp_iff [DecidableEq ι] (l u : ι → ℝ) (M : Matrix κ_con ι ℝ)
    (m : κ_con → ℝ) (Omega : Matrix ι ι ℝ) (W : κ_cut → ι → ℝ) (x : ι ⊕ Unit → ℝ) :
    Optimization.IsQPFeasible (sqpQPMatrix M Omega W) (sqpQPRHS l u m) x ↔
      IsSQPFeasible l u M m Omega W (x ∘ Sum.inl) (x (Sum.inr ())) := by
  have h1 : ∀ r0, (sqpQPMatrix M Omega W *ᵥ x) (Sum.inl r0) =
      (ocsQPMatrix M *ᵥ (x ∘ Sum.inl)) r0 := fun r0 ↦ by
    simp [sqpQPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h2 : (sqpQPMatrix M Omega W *ᵥ x) (Sum.inr (Sum.inl ())) = -x (Sum.inr ()) := by
    simp [sqpQPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h3 : ∀ k, (sqpQPMatrix M Omega W *ᵥ x) (Sum.inr (Sum.inr k)) =
      sqpPlaneGrad Omega (W k) ⬝ᵥ (x ∘ Sum.inl) - x (Sum.inr ()) := fun k ↦ by
    simp [sqpQPMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg]
  rw [Optimization.isQPFeasible_iff, isSQPFeasible_iff, ← isQPFeasible_ocs_iff l u M m]
  constructor
  · intro h
    refine ⟨fun r0 ↦ ?_, ?_, fun k ↦ ?_⟩
    · have := h (Sum.inl r0)
      rwa [h1 r0] at this
    · have := h (Sum.inr (Sum.inl ()))
      rw [h2] at this
      exact neg_nonpos.mp this
    · have := h (Sum.inr (Sum.inr k))
      rw [h3 k] at this
      exact sub_nonpos.mp this
  · rintro ⟨hocs, hz, hcut⟩ r
    rcases r with r0 | (⟨⟩ | k)
    · rw [h1 r0]; exact hocs r0
    · rw [h2]; exact neg_nonpos.mpr hz
    · rw [h3 k]; exact sub_nonpos.mpr (hcut k)

/-- Exact identity `Optimization.qpObj (sqpQPHessian Sigma lam) (sqpQPGrad muBar kappa) x =
-conicObj muBar Sigma kappa lam (x ∘ Sum.inl) (x (Sum.inr ()))`. -/
theorem qpObj_sqp_eq (muBar : ι → ℝ) (Sigma : Matrix ι ι ℝ) (kappa lam : ℝ)
    (x : ι ⊕ Unit → ℝ) :
    Optimization.qpObj (sqpQPHessian Sigma lam) (sqpQPGrad muBar kappa) x =
      -conicObj muBar Sigma kappa lam (x ∘ Sum.inl) (x (Sum.inr ())) := by
  rw [Optimization.qpObj_def, conicObj_def, sqpQPHessian, sqpQPGrad]
  have hdot : Sum.elim (-muBar) (fun _ : Unit ↦ kappa) ⬝ᵥ x =
      -(muBar ⬝ᵥ (x ∘ Sum.inl)) + kappa * x (Sum.inr ()) := by
    simp [dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  have hquad : x ⬝ᵥ (Matrix.fromBlocks (lam • Sigma) 0 0 0 *ᵥ x) =
      lam * ((x ∘ Sum.inl) ⬝ᵥ (Sigma *ᵥ (x ∘ Sum.inl))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mul_zero,
      Matrix.smul_apply, smul_eq_mul]
    calc ∑ i : ι, x (Sum.inl i) * ∑ j : ι, lam * Sigma i j * x (Sum.inl j)
        = ∑ i : ι, x (Sum.inl i) * (lam * ∑ j : ι, Sigma i j * x (Sum.inl j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : ι, lam * (x (Sum.inl i) * ∑ j : ι, Sigma i j * x (Sum.inl j)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = lam * ∑ i : ι, (x ∘ Sum.inl) i * ∑ j : ι, Sigma i j * (x ∘ Sum.inl) j := by
          rw [Finset.mul_sum]; rfl
  rw [hdot, hquad, dotProduct_comm (x ∘ Sum.inl) muBar]
  ring

/-- Exact equivalence between `IsSQPOptimal` and `Optimization.IsQPPrimalOpt` on `ι ⊕ Unit`. -/
theorem isSQPOptimal_iff_isQPPrimalOpt [DecidableEq ι] (muBar : ι → ℝ)
    (Omega Sigma : Matrix ι ι ℝ) (kappa lam : ℝ) (l u : ι → ℝ) (M : Matrix κ_con ι ℝ)
    (m : κ_con → ℝ) (W : κ_cut → ι → ℝ) (w : ι → ℝ) (z : ℝ) :
    IsSQPOptimal muBar Omega Sigma kappa lam l u M m W w z ↔
      Optimization.IsQPPrimalOpt (sqpQPHessian Sigma lam) (sqpQPGrad muBar kappa)
        (sqpQPMatrix M Omega W) (sqpQPRHS l u m) (Sum.elim w (fun _ ↦ z)) := by
  rw [isSQPOptimal_iff, Optimization.isQPPrimalOpt_iff, isQPFeasible_sqp_iff]
  have hcomp : Sum.elim w (fun _ : Unit ↦ z) ∘ Sum.inl = w := by ext i; rfl
  have hunit : Sum.elim w (fun _ : Unit ↦ z) (Sum.inr ()) = z := rfl
  rw [hcomp, hunit]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h v t hvt ↦ ?_⟩
  · rw [qpObj_sqp_eq, qpObj_sqp_eq, neg_le_neg_iff]
    rw [isQPFeasible_sqp_iff] at hq
    exact h (q ∘ Sum.inl) (q (Sum.inr ())) hq
  · have hq := h (Sum.elim v (fun _ ↦ t))
      ((isQPFeasible_sqp_iff l u M m Omega W _).mpr hvt)
    rwa [qpObj_sqp_eq, qpObj_sqp_eq, neg_le_neg_iff] at hq

end SQPMaster

section ConvergenceAndCertificates

variable {ι κ_con κ_cut : Type*} [Fintype ι]

/-- Outer-approximation containment: every conic-feasible pair `(w, z)` is SQP-feasible for
every finite collection of tangent planes `W`. -/
theorem isSQPFeasible_of_isConicFeasible {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ}
    {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosSemidef) (W : κ_cut → ι → ℝ) {w : ι → ℝ} {z : ℝ}
    (hwz : IsConicFeasible l u M m Omega w z) : IsSQPFeasible l u M m Omega W w z := by
  refine ⟨hwz.1, hwz.2.1, fun k ↦ ?_⟩
  have hrt : Real.sqrt (w ⬝ᵥ (Omega *ᵥ w)) ≤ z := Real.sqrt_le_iff.mpr ⟨hwz.2.1, hwz.2.2⟩
  exact (sqpPlaneGrad_dotProduct_le_sqrt hOmega (W k) w).trans hrt

/-- Every OCS-feasible vector `w` lifts to an SQP-feasible pair `(w, √(w ⬝ᵥ (Omega *ᵥ w)))`. -/
theorem isSQPFeasible_sqrt {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ}
    {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosSemidef) (W : κ_cut → ι → ℝ) {w : ι → ℝ}
    (hw : IsOCSFeasible l u M m w) :
    IsSQPFeasible l u M m Omega W w (Real.sqrt (w ⬝ᵥ (Omega *ᵥ w))) :=
  isSQPFeasible_of_isConicFeasible hOmega W (isConicFeasible_sqrt hOmega hw)

/-- Upper-bound property: the optimal value of any SQP cutting-plane relaxation upper-bounds
the exact robust OCS objective at every feasible `w`. -/
theorem robustOcsSqrtObj_le_sqpOpt {muBar : ι → ℝ} {Omega Sigma : Matrix ι ι ℝ}
    (hOmega : Omega.PosSemidef) {kappa lam : ℝ} {l u : ι → ℝ} {M : Matrix κ_con ι ℝ}
    {m : κ_con → ℝ} {W : κ_cut → ι → ℝ} {wStar : ι → ℝ} {zStar : ℝ}
    (hopt : IsSQPOptimal muBar Omega Sigma kappa lam l u M m W wStar zStar)
    {w : ι → ℝ} (hw : IsOCSFeasible l u M m w) :
    robustOcsSqrtObj muBar Omega Sigma kappa lam w ≤
      conicObj muBar Sigma kappa lam wStar zStar := by
  rw [← conicObj_sqrt muBar Omega Sigma kappa lam w]
  exact hopt.2 w _ (isSQPFeasible_sqrt hOmega W hw)

/-- Monotonicity under adding a cutting plane `Fin.snoc W wNew`: feasibility shrinks. -/
theorem isSQPFeasible_of_snoc {K : ℕ} {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ}
    {Omega : Matrix ι ι ℝ} {W : Fin K → ι → ℝ} {wNew w : ι → ℝ} {z : ℝ}
    (h : IsSQPFeasible l u M m Omega (Fin.snoc W wNew) w z) :
    IsSQPFeasible l u M m Omega W w z :=
  ⟨h.1, h.2.1, fun k ↦ by simpa [Fin.snoc_castSucc] using h.2.2 (Fin.castSucc k)⟩

/-- Monotonicity of SQP optimal objective values under adding a cutting plane `Fin.snoc W wNew`. -/
theorem sqpOpt_antitone_snoc {K : ℕ} {muBar : ι → ℝ} {Omega Sigma : Matrix ι ι ℝ}
    {kappa lam : ℝ} {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ}
    {W : Fin K → ι → ℝ} {wNew w₁ w₂ : ι → ℝ} {z₁ z₂ : ℝ}
    (hopt₁ : IsSQPOptimal muBar Omega Sigma kappa lam l u M m W w₁ z₁)
    (hopt₂ : IsSQPOptimal muBar Omega Sigma kappa lam l u M m (Fin.snoc W wNew) w₂ z₂) :
    conicObj muBar Sigma kappa lam w₂ z₂ ≤ conicObj muBar Sigma kappa lam w₁ z₁ :=
  hopt₁.2 w₂ z₂ (isSQPFeasible_of_snoc hopt₂.1)

/-- Strict separation: if `zStar < √(wStar ⬝ᵥ (Omega *ᵥ wStar))`, then adding the tangent plane at
`wStar` strictly cuts off `(wStar, zStar)`. -/
theorem not_isSQPFeasible_snoc_of_lt_sqrt {K : ℕ} {l u : ι → ℝ} {M : Matrix κ_con ι ℝ}
    {m : κ_con → ℝ} {Omega : Matrix ι ι ℝ} (hOmega : Omega.PosSemidef)
    (W : Fin K → ι → ℝ) {wStar : ι → ℝ} {zStar : ℝ}
    (hlt : zStar < Real.sqrt (wStar ⬝ᵥ (Omega *ᵥ wStar))) :
    ¬ IsSQPFeasible l u M m Omega (Fin.snoc W wStar) wStar zStar := by
  intro hfeas
  have hcut := hfeas.2.2 (Fin.last K)
  rw [Fin.snoc_last, sqpPlaneGrad_dotProduct_self hOmega wStar] at hcut
  linarith

/-- Exact global optimality certificate: if `(wStar, zStar)` solves the SQP relaxation and
satisfies `√(wStar ⬝ᵥ (Omega *ᵥ wStar)) ≤ zStar` with `0 ≤ kappa`, then `wStar` is globally
optimal for the exact square-root robust OCS problem. -/
theorem isRobustOCSOptimal_of_isSQPOptimal_zero_gap {muBar : ι → ℝ} {Omega Sigma : Matrix ι ι ℝ}
    (hOmega : Omega.PosSemidef) {kappa : ℝ} (hkappa : 0 ≤ kappa) (lam : ℝ)
    {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ} {W : κ_cut → ι → ℝ}
    {wStar : ι → ℝ} {zStar : ℝ}
    (hopt : IsSQPOptimal muBar Omega Sigma kappa lam l u M m W wStar zStar)
    (hgap : Real.sqrt (wStar ⬝ᵥ (Omega *ᵥ wStar)) ≤ zStar) :
    IsRobustOCSOptimal muBar Omega Sigma kappa lam l u M m wStar := by
  refine ⟨hopt.1.1, fun v hv ↦ ?_⟩
  have hle_conic := robustOcsSqrtObj_le_sqpOpt hOmega hopt hv
  have hconic_le_sqrt : conicObj muBar Sigma kappa lam wStar zStar ≤
      robustOcsSqrtObj muBar Omega Sigma kappa lam wStar := by
    rw [conicObj_def, robustOcsSqrtObj_def]
    linarith [mul_le_mul_of_nonneg_left hgap hkappa]
  exact hle_conic.trans hconic_le_sqrt

/-- Gap-tolerance optimality certificate under the stopping condition
`|zStar - √(wStar ⬝ᵥ (Omega *ᵥ wStar))| ≤ eps`: if `(wStar, zStar)` solves an SQP relaxation
and `0 ≤ kappa`, then `wStar` is `(kappa * eps)`-optimal for the exact robust OCS problem. -/
theorem robustOcsSqrtObj_sub_le_of_isSQPOptimal_gap {muBar : ι → ℝ} {Omega Sigma : Matrix ι ι ℝ}
    (hOmega : Omega.PosSemidef) {kappa : ℝ} (hkappa : 0 ≤ kappa) (lam : ℝ)
    {l u : ι → ℝ} {M : Matrix κ_con ι ℝ} {m : κ_con → ℝ} {W : κ_cut → ι → ℝ}
    {wStar : ι → ℝ} {zStar eps : ℝ}
    (hopt : IsSQPOptimal muBar Omega Sigma kappa lam l u M m W wStar zStar)
    (hgap : |zStar - Real.sqrt (wStar ⬝ᵥ (Omega *ᵥ wStar))| ≤ eps)
    {v : ι → ℝ} (hv : IsOCSFeasible l u M m v) :
    robustOcsSqrtObj muBar Omega Sigma kappa lam v -
        robustOcsSqrtObj muBar Omega Sigma kappa lam wStar ≤
      kappa * eps := by
  have hle := robustOcsSqrtObj_le_sqpOpt hOmega hopt hv
  have hdiff : conicObj muBar Sigma kappa lam wStar zStar -
      robustOcsSqrtObj muBar Omega Sigma kappa lam wStar =
      kappa * (Real.sqrt (wStar ⬝ᵥ (Omega *ᵥ wStar)) - zStar) := by
    rw [conicObj_def, robustOcsSqrtObj_def]; ring
  have hbd : Real.sqrt (wStar ⬝ᵥ (Omega *ᵥ wStar)) - zStar ≤ eps := by
    have hab := abs_sub_comm zStar (Real.sqrt (wStar ⬝ᵥ (Omega *ᵥ wStar)))
    rw [hab] at hgap
    exact (abs_le.mp hgap).2
  have hmul : kappa * (Real.sqrt (wStar ⬝ᵥ (Omega *ᵥ wStar)) - zStar) ≤ kappa * eps :=
    mul_le_mul_of_nonneg_left hbd hkappa
  linarith

end ConvergenceAndCertificates

end Papers.arxiv_2412_02888
