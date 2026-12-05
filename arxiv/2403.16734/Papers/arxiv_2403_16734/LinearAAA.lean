module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Xiangyu Chang,
   Zhihua Zhang, "Anderson Acceleration Without Restart: A Novel Method with $n$-Step Super
   Quadratic Convergence Rate", arXiv:2403.16734v1, https://arxiv.org/abs/2403.16734.
   Copyright (c) 2024 Haishan Ye, Dachao Lin, Xiangyu Chang, Zhihua Zhang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16734.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Linear-System Analysis of Adjusted Anderson Acceleration (`arXiv:2403.16734v1`, Sections 4.1–4.2)

Formalization of Sections 4.1–4.2 of Ye, Lin, Chang, and Zhang (`arXiv:2403.16734v1`):
Sherman–Morrison inverse update for Adjusted Anderson Acceleration (`AAA`), null-space
preservation and kernel monotonicity (`Proposition 4.2`, `\label{prop:R}`), one-step Frobenius
residual reduction, and exact $n$-step termination and expected Frobenius error decay for both
greedy and Gaussian random `AAA` on linear systems `F(x) = J x - b` (`Theorem 4.3`,
`\label{thm:main2}`).

## Source correspondence

* `main.tex` lines 474–677:
  * lines 475–480: `aaaInvUpdateRepair`, `aaaUpdate_mul_aaaInvUpdateRepair`,
    `aaaUpdate_mul_aaaInvUpdate_discrepancy`, `aaaInvUpdate_counterexample`.
  * `\label{prop:R}` (`\label{eq:null_space_1}`, `\label{eq:rank_dec_1}`): `aaa_null_space`,
    `aaa_ker_mono`.
  * lines 591–608: `frobeniusNorm_aaaUpdate_sub_sq_eq`, `frobeniusNorm_aaaUpdate_sub_sq`.
  * `\label{thm:main2}` (`\label{eq:sup_decay}`): `greedy_linear_frobenius_decay`,
    `greedy_linear_termination`, `random_linear_expected_frobenius_decay_of_eq`,
    `random_linear_ae_termination_of_eq`.

## Formalization notes

* In `main.tex` line 478, the Sherman–Morrison inverse update writes
  `s_k^\top R_k^\top R_k s_k + (s_k^\top R_k^\top R_k C_k)(R_k s_k)` with a `+` sign in the
  denominator; because `B_{k+1} = B_k - R_k s_k s_k^\top R_k^\top R_k / (s_k^\top R_k^\top R_k s_k)`
  for `R_k = B_k - J_k`, the exact Sherman–Morrison denominator has a `-` sign. See
  `aaaInvUpdate_counterexample` and `aaaUpdate_mul_aaaInvUpdateRepair`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16734

/-! ### 1. Matrix algebra and Sherman–Morrison inverse update -/

section ShermanMorrison

variable {n : ℕ}

private lemma vecMulVec_mul_vecMulVec (a b c d : Fin n → ℝ) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma mul_vecMulVec (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    M * vecMulVec a b = vecMulVec (M *ᵥ a) b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_mul (a b : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    vecMulVec a b * M = vecMulVec a (Mᵀ *ᵥ b) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.transpose_apply,
    dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma vecMulVec_mulVec (a b x : Fin n → ℝ) : vecMulVec a b *ᵥ x = (b ⬝ᵥ x) • a := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma neg_sub_mulVec_ne_zero {A B : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (h : (A - B) *ᵥ x ≠ 0) : (B - A) *ᵥ x ≠ 0 := by
  intro h0; apply h; rw [show A - B = -(B - A) by simp, Matrix.neg_mulVec, h0, neg_zero]

private lemma dotProduct_transpose_mul_self_self (R : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Rᵀ * R) *ᵥ x) = ‖WithLp.toLp 2 (R *ᵥ x)‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private lemma dotProduct_transpose_mul_self_pos {R : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hx : R *ᵥ x ≠ 0) : 0 < x ⬝ᵥ ((Rᵀ * R) *ᵥ x) := by
  rw [dotProduct_transpose_mul_self_self]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h))

private lemma aaaUpdate_sub_eq_of_ne {B J : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} (hs : (J - B) *ᵥ s.ofLp ≠ 0) :
    let R := B - J
    let α := s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp)
    aaaUpdate B J s - J = R - α⁻¹ • (vecMulVec (R *ᵥ s.ofLp) ((Rᵀ * R) *ᵥ s.ofLp)) := by
  intro R α
  rw [aaaUpdate_def, ite_eq_left hs]
  have hJB : J - B = -R := by simp [R]
  have hnum : (J - B) * vecMulVec s.ofLp s.ofLp * (J - B)ᵀ * (J - B) =
      -(vecMulVec (R *ᵥ s.ofLp) ((Rᵀ * R) *ᵥ s.ofLp)) := by
    calc (J - B) * vecMulVec s.ofLp s.ofLp * (J - B)ᵀ * (J - B)
        = (-R) * vecMulVec s.ofLp s.ofLp * (-R)ᵀ * (-R) := by simp [hJB]
      _ = -(R * vecMulVec s.ofLp s.ofLp * Rᵀ * R) := by simp [Matrix.transpose_neg]
      _ = -(vecMulVec (R *ᵥ s.ofLp) s.ofLp * (Rᵀ * R)) := by rw [mul_vecMulVec, Matrix.mul_assoc]
      _ = -(vecMulVec (R *ᵥ s.ofLp) ((Rᵀ * R) *ᵥ s.ofLp)) := by
          rw [vecMulVec_mul]; simp [Matrix.transpose_mul]
  rw [show (J - B)ᵀ * (J - B) = Rᵀ * R by simp [hJB], hnum, smul_neg]
  ext i j
  simp only [R, α, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]; ring

/-- Corrected Sherman–Morrison inverse update for `aaaUpdate` (`main.tex:478`), using the `-`
denominator `sᵀ Rᵀ R s - (sᵀ Rᵀ R C)(R s)`. -/
def aaaInvUpdateRepair (C R : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  let u := R *ᵥ s.ofLp
  let v := (Rᵀ * R * C)ᵀ *ᵥ s.ofLp
  if R *ᵥ s.ofLp ≠ 0 then
    C + ((s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp) - v ⬝ᵥ u)⁻¹) • (vecMulVec (C *ᵥ u) v)
  else C

/-- Unfolding lemma for `aaaInvUpdateRepair`. -/
theorem aaaInvUpdateRepair_def (C R : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    aaaInvUpdateRepair C R s =
      let u := R *ᵥ s.ofLp
      let v := (Rᵀ * R * C)ᵀ *ᵥ s.ofLp
      if R *ᵥ s.ofLp ≠ 0 then
        C + ((s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp) - v ⬝ᵥ u)⁻¹) • (vecMulVec (C *ᵥ u) v)
      else C := by
  unfold aaaInvUpdateRepair; rfl

private lemma aaa_rankOne_mul_pair {B C J : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} (hBC : B * C = 1) (hs : (B - J) *ᵥ s.ofLp ≠ 0) (γ : ℝ) :
    let R := B - J
    let u := R *ᵥ s.ofLp
    let v := (Rᵀ * R * C)ᵀ *ᵥ s.ofLp
    let α := s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp)
    aaaUpdate B J s * (C + γ • vecMulVec (C *ᵥ u) v) =
      1 + (γ - α⁻¹ - α⁻¹ * γ * (v ⬝ᵥ u)) • vecMulVec u v := by
  intro R u v α
  have hB : aaaUpdate B J s = B - α⁻¹ • vecMulVec u ((Rᵀ * R) *ᵥ s.ofLp) := by
    have hsub := aaaUpdate_sub_eq_of_ne (neg_sub_mulVec_ne_zero hs)
    dsimp only at hsub
    ext i j; have hij := congrFun (congrFun hsub i) j
    simp only [R, u, α, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢; linarith
  have hvC : Cᵀ *ᵥ ((Rᵀ * R) *ᵥ s.ofLp) = v := by
    rw [Matrix.mulVec_mulVec]; simp [v, Matrix.transpose_mul, Matrix.mul_assoc]
  have hvu : ((Rᵀ * R) *ᵥ s.ofLp) ⬝ᵥ (C *ᵥ u) = v ⬝ᵥ u := by
    rw [← hvC, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hB, sub_mul, mul_add, mul_add, hBC, Matrix.mul_smul, mul_vecMulVec, Matrix.mulVec_mulVec,
    hBC, Matrix.one_mulVec, Matrix.smul_mul, vecMulVec_mul, hvC, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, vecMulVec_mul_vecMulVec, hvu, smul_smul]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Exact product identity for the paper's `aaaInvUpdate` (`main.tex:478`), showing the rank-one
discrepancy `-(2 (v ⬝ᵥ u) / (α (α + v ⬝ᵥ u))) • (u vᵀ)` caused by the `+` denominator sign. -/
theorem aaaUpdate_mul_aaaInvUpdate_discrepancy {B C J R : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} (hBC : B * C = 1) (hR : R = B - J)
    (hs : R *ᵥ s.ofLp ≠ 0)
    (hden : s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp) + ((Rᵀ * R * C)ᵀ *ᵥ s.ofLp) ⬝ᵥ (R *ᵥ s.ofLp) ≠ 0) :
    let u := R *ᵥ s.ofLp
    let v := (Rᵀ * R * C)ᵀ *ᵥ s.ofLp
    let α := s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp)
    aaaUpdate B J s * aaaInvUpdate C R s =
      1 - ((2 * (v ⬝ᵥ u)) / (α * (α + v ⬝ᵥ u))) • vecMulVec u v := by
  subst hR; intro u v α
  rw [aaaInvUpdate_def, ite_eq_left hs]
  have hα : α ≠ 0 := (dotProduct_transpose_mul_self_pos hs).ne'
  have hden' : α + v ⬝ᵥ u ≠ 0 := hden
  have hprod := aaa_rankOne_mul_pair hBC hs ((α + v ⬝ᵥ u)⁻¹)
  dsimp only at hprod; rw [hprod]
  have hcoeff : (α + v ⬝ᵥ u)⁻¹ - α⁻¹ - α⁻¹ * (α + v ⬝ᵥ u)⁻¹ * (v ⬝ᵥ u) =
      -((2 * (v ⬝ᵥ u)) / (α * (α + v ⬝ᵥ u))) := by field_simp [hα, hden']; ring
  rw [hcoeff, neg_smul, ← sub_eq_add_neg]

/-- Concrete `1 × 1` counterexample (`B = 2`, `C = 1/2`, `J = 1`, `s = 1`) showing that the
unmodified formula `aaaInvUpdate` from `main.tex:478` yields `2/3 ≠ 1` as inverse of
`aaaUpdate 2 1 1 = 1`. -/
theorem aaaInvUpdate_counterexample :
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let C : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 2]
    let J : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let R : Matrix (Fin 1) (Fin 1) ℝ := B - J
    let s : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    B * C = 1 ∧ R *ᵥ s.ofLp ≠ 0 ∧
      s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp) + ((Rᵀ * R * C)ᵀ *ᵥ s.ofLp) ⬝ᵥ (R *ᵥ s.ofLp) ≠ 0 ∧
      aaaUpdate B J s * aaaInvUpdate C R s ≠ 1 := by
  intro B C J R s
  have hBC : B * C = 1 := by ext i j; fin_cases i; fin_cases j; simp [B, C]
  have hs : R *ᵥ s.ofLp ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; simp [R, B, J, s, Matrix.mulVec, dotProduct] at h0; norm_num at h0
  have hden : s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp) + ((Rᵀ * R * C)ᵀ *ᵥ s.ofLp) ⬝ᵥ (R *ᵥ s.ofLp) ≠ 0 := by
    simp [R, B, C, J, s, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    norm_num
  refine ⟨hBC, hs, hden, fun h ↦ ?_⟩
  rw [aaaUpdate_mul_aaaInvUpdate_discrepancy hBC rfl hs hden] at h
  have h00 := congrFun (congrFun h 0) 0
  simp [B, C, J, s, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply] at h00; norm_num at h00

/-- Right-inverse Sherman–Morrison identity for `aaaInvUpdateRepair` (`main.tex:478` repaired). -/
theorem aaaUpdate_mul_aaaInvUpdateRepair {B C J R : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} (hBC : B * C = 1) (hR : R = B - J)
    (hden : s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp) - ((Rᵀ * R * C)ᵀ *ᵥ s.ofLp) ⬝ᵥ (R *ᵥ s.ofLp) ≠ 0) :
    aaaUpdate B J s * aaaInvUpdateRepair C R s = 1 := by
  subst hR
  by_cases hs : (B - J) *ᵥ s.ofLp = 0
  · have hsJB : (J - B) *ᵥ s.ofLp = 0 := by
      rw [show J - B = -(B - J) by simp, Matrix.neg_mulVec, hs, neg_zero]
    rw [aaaUpdate_def, ite_eq_right (not_not.mpr hsJB), aaaInvUpdateRepair_def,
      ite_eq_right (not_not.mpr hs), hBC]
  · rw [aaaInvUpdateRepair_def, ite_eq_left hs]
    set u := (B - J) *ᵥ s.ofLp
    set v := ((B - J)ᵀ * (B - J) * C)ᵀ *ᵥ s.ofLp
    set α := s.ofLp ⬝ᵥ (((B - J)ᵀ * (B - J)) *ᵥ s.ofLp)
    have hα : α ≠ 0 := (dotProduct_transpose_mul_self_pos hs).ne'
    have hden' : α - v ⬝ᵥ u ≠ 0 := hden
    have hprod := aaa_rankOne_mul_pair hBC hs ((α - v ⬝ᵥ u)⁻¹)
    dsimp only at hprod; rw [hprod]
    have hcoeff : (α - v ⬝ᵥ u)⁻¹ - α⁻¹ - α⁻¹ * (α - v ⬝ᵥ u)⁻¹ * (v ⬝ᵥ u) = 0 := by
      field_simp [hα, hden']; ring
    rw [hcoeff, zero_smul, add_zero]

/-- Left-inverse Sherman–Morrison identity for `aaaInvUpdateRepair` (`main.tex:478` repaired). -/
theorem aaaInvUpdateRepair_mul_aaaUpdate {B C J R : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} (hBC : B * C = 1) (hR : R = B - J)
    (hden : s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp) - ((Rᵀ * R * C)ᵀ *ᵥ s.ofLp) ⬝ᵥ (R *ᵥ s.ofLp) ≠ 0) :
    aaaInvUpdateRepair C R s * aaaUpdate B J s = 1 :=
  mul_eq_one_comm.mp (aaaUpdate_mul_aaaInvUpdateRepair hBC hR hden)

end ShermanMorrison

/-! ### 2. Null-space preservation and kernel monotonicity (`Proposition 4.2`) -/

section Prop41

variable {n : ℕ}

/-- **Proposition 4.2(1) (`\label{prop:R}`, `\label{eq:null_space_1}`)**:
`(AAA(B, J, s) - J) s = 0` for every `B`, `J`, and `s`. -/
theorem aaa_null_space (B J : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    (aaaUpdate B J s - J) *ᵥ s.ofLp = 0 := by
  by_cases hs : (J - B) *ᵥ s.ofLp = 0
  · rw [aaaUpdate_def, ite_eq_right (not_not.mpr hs),
      show B - J = -(J - B) by simp, Matrix.neg_mulVec, hs, neg_zero]
  · have hsub := aaaUpdate_sub_eq_of_ne hs
    dsimp only at hsub
    rw [hsub, Matrix.sub_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec,
      dotProduct_comm (((B - J)ᵀ * (B - J)) *ᵥ s.ofLp) s.ofLp, smul_smul,
      inv_mul_cancel₀ (dotProduct_transpose_mul_self_pos (neg_sub_mulVec_ne_zero hs)).ne',
      one_smul, sub_self]

/-- **Proposition 4.2(2) (`\label{prop:R}`, `\label{eq:rank_dec_1}`)**:
`ker(B - J) ≤ ker(AAA(B, J, s) - J)`. -/
theorem aaa_ker_mono (B J : Matrix (Fin n) (Fin n) ℝ) (s : EuclideanSpace ℝ (Fin n)) :
    LinearMap.ker (B - J).toEuclideanLin ≤ LinearMap.ker (aaaUpdate B J s - J).toEuclideanLin := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.toLpLin_apply] at hv ⊢
  have hv0 : (B - J) *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hv
  ext i; simp only [PiLp.zero_apply]
  by_cases hs : (J - B) *ᵥ s.ofLp = 0
  · rw [aaaUpdate_def, ite_eq_right (not_not.mpr hs)]; exact congrFun hv0 i
  · have hsub := aaaUpdate_sub_eq_of_ne hs
    dsimp only at hsub
    have hGv : ((B - J)ᵀ * (B - J)) *ᵥ v.ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec, hv0, Matrix.mulVec_zero]
    have hvG : v.ofLp ⬝ᵥ (((B - J)ᵀ * (B - J)) *ᵥ s.ofLp) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose, hGv, zero_dotProduct]
    have hmul : (aaaUpdate B J s - J) *ᵥ v.ofLp = 0 := by
      rw [hsub, Matrix.sub_mulVec, hv0, zero_sub, Matrix.smul_mulVec, vecMulVec_mulVec,
        dotProduct_comm _ v.ofLp, hvG, zero_smul, smul_zero, neg_zero]
    exact congrFun hmul i

/-- Trajectory form of `Proposition 4.2` for greedy `AAA` with constant Jacobian `J`. -/
theorem greedyAAAIter_null_space [Nonempty (Fin n)]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ((greedyAAAIter F (fun _ ↦ J) x₀ B₀ (k + 1)).2 - J) *ᵥ
      (greedyDirection (greedyAAAIter F (fun _ ↦ J) x₀ B₀ k).2 J).ofLp = 0 := by
  rw [greedyAAAIter_succ, greedyAAAStep_def]; exact aaa_null_space _ J _

/-- Kernel monotonicity along a greedy `AAA` trajectory with constant Jacobian `J`. -/
theorem greedyAAAIter_ker_mono [Nonempty (Fin n)]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    LinearMap.ker ((greedyAAAIter F (fun _ ↦ J) x₀ B₀ k).2 - J).toEuclideanLin ≤
      LinearMap.ker ((greedyAAAIter F (fun _ ↦ J) x₀ B₀ (k + 1)).2 - J).toEuclideanLin := by
  rw [greedyAAAIter_succ, greedyAAAStep_def]; exact aaa_ker_mono _ J _

/-- Trajectory form of `Proposition 4.2` for random `AAA` with constant Jacobian `J`. -/
theorem randomAAAIter_null_space
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω (k + 1)).2 - J) *ᵥ (ω k).ofLp = 0 := by
  rw [randomAAAIter_succ, randomAAAStep_def]; exact aaa_null_space _ J _

/-- Kernel monotonicity along a random `AAA` trajectory with constant Jacobian `J`. -/
theorem randomAAAIter_ker_mono
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    LinearMap.ker ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω k).2 - J).toEuclideanLin ≤
      LinearMap.ker ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω (k + 1)).2 - J).toEuclideanLin := by
  rw [randomAAAIter_succ, randomAAAStep_def]; exact aaa_ker_mono _ J _

end Prop41

/-! ### 3. One-step Frobenius residual reduction (`main.tex:591-608`) -/

section FrobeniusReduction

variable {n : ℕ}

private lemma trace_symm_mul_vecMulVec_mul_symm {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : Gᵀ = G) (s : Fin n → ℝ) :
    (G * vecMulVec s s * G).trace = ‖WithLp.toLp 2 (G *ᵥ s)‖ ^ 2 := by
  rw [mul_vecMulVec, vecMulVec_mul, hG, Matrix.trace, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, sq]

/-- Exact one-step squared Frobenius norm reduction identity (`main.tex:601`): when `(J - B) s ≠ 0`,
`‖AAA(B, J, s) - J‖_F² = ‖B - J‖_F² - ‖(B - J)ᵀ (B - J) s‖₂² / ‖(B - J) s‖₂²`. -/
theorem frobeniusNorm_aaaUpdate_sub_sq_eq {B J : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} (hs : (J - B) *ᵥ s.ofLp ≠ 0) :
    frobeniusNorm (aaaUpdate B J s - J) ^ 2 =
      frobeniusNorm (B - J) ^ 2 -
        ‖WithLp.toLp 2 (((B - J)ᵀ * (B - J)) *ᵥ s.ofLp)‖ ^ 2 /
          ‖WithLp.toLp 2 ((B - J) *ᵥ s.ofLp)‖ ^ 2 := by
  set R := B - J
  set G := Rᵀ * R
  set α := s.ofLp ⬝ᵥ (G *ᵥ s.ofLp)
  have hα_pos : 0 < α := dotProduct_transpose_mul_self_pos (neg_sub_mulVec_ne_zero hs)
  have hG_symm : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hsub := aaaUpdate_sub_eq_of_ne hs
  dsimp only at hsub
  have hR1 : aaaUpdate B J s - J = R - α⁻¹ • (R * vecMulVec s.ofLp s.ofLp * G) := by
    rw [hsub, mul_vecMulVec, vecMulVec_mul, hG_symm]
  have hR1T : (aaaUpdate B J s - J)ᵀ = Rᵀ - α⁻¹ • (G * vecMulVec s.ofLp s.ofLp * Rᵀ) := by
    rw [hR1, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, hG_symm,
      Matrix.transpose_mul, Matrix.transpose_vecMulVec]
    simp only [G, Matrix.mul_assoc]
  have hquad : vecMulVec s.ofLp s.ofLp * G * vecMulVec s.ofLp s.ofLp =
      α • vecMulVec s.ofLp s.ofLp := by
    rw [vecMulVec_mul, hG_symm, vecMulVec_mul_vecMulVec, dotProduct_comm (G *ᵥ s.ofLp) s.ofLp]
  have hgram : (aaaUpdate B J s - J)ᵀ * (aaaUpdate B J s - J) =
      G - α⁻¹ • (G * vecMulVec s.ofLp s.ofLp * G) := by
    calc (aaaUpdate B J s - J)ᵀ * (aaaUpdate B J s - J)
        = G - α⁻¹ • (G * (vecMulVec s.ofLp s.ofLp * G)) -
            α⁻¹ • (G * (vecMulVec s.ofLp s.ofLp * G)) +
            (α⁻¹ * α⁻¹) • (G * ((vecMulVec s.ofLp s.ofLp * G * vecMulVec s.ofLp s.ofLp) * G)) := by
          rw [hR1T, hR1]
          simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, G,
            Matrix.mul_assoc]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
      _ = G - α⁻¹ • (G * vecMulVec s.ofLp s.ofLp * G) := by
          rw [hquad, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            show α⁻¹ * α⁻¹ * α = α⁻¹ by field_simp [hα_pos.ne']]
          simp only [G, Matrix.mul_assoc]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
  rw [frobeniusNorm_sq_eq_trace_transpose_mul, hgram, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, ← frobeniusNorm_sq_eq_trace_transpose_mul,
    trace_symm_mul_vecMulVec_mul_symm hG_symm, div_eq_inv_mul]
  change frobeniusNorm R ^ 2 - (s.ofLp ⬝ᵥ ((Rᵀ * R) *ᵥ s.ofLp))⁻¹ * _ = _
  rw [dotProduct_transpose_mul_self_self R s.ofLp]

/-- One-step squared Frobenius norm reduction inequality (`main.tex:603`): when `(J - B) s ≠ 0`,
`‖AAA(B, J, s) - J‖_F² ≤ ‖B - J‖_F² - ‖(B - J) s‖₂² / ‖s‖₂²`. -/
theorem frobeniusNorm_aaaUpdate_sub_sq {B J : Matrix (Fin n) (Fin n) ℝ}
    {s : EuclideanSpace ℝ (Fin n)} (hs : (J - B) *ᵥ s.ofLp ≠ 0) :
    frobeniusNorm (aaaUpdate B J s - J) ^ 2 ≤
      frobeniusNorm (B - J) ^ 2 - ‖WithLp.toLp 2 ((B - J) *ᵥ s.ofLp)‖ ^ 2 / ‖s‖ ^ 2 := by
  rw [frobeniusNorm_aaaUpdate_sub_sq_eq hs]
  have hR := neg_sub_mulVec_ne_zero hs
  set u := WithLp.toLp 2 ((B - J) *ᵥ s.ofLp)
  set w := WithLp.toLp 2 (((B - J)ᵀ * (B - J)) *ᵥ s.ofLp)
  have hu_pos : 0 < ‖u‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h ↦ hR (congrArg WithLp.ofLp h))
  have hs_pos : 0 < ‖s‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hs0 ↦ hR (by simp [hs0]))
  have hinner : inner ℝ s w = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact dotProduct_transpose_mul_self_self (B - J) s.ofLp
  have hcs : ‖u‖ ^ 2 ≤ ‖s‖ * ‖w‖ := hinner ▸ real_inner_le_norm s w
  have hcs_sq : (‖u‖ ^ 2) ^ 2 ≤ ‖s‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]; nlinarith [norm_nonneg s, norm_nonneg w]
  have hfrac : ‖u‖ ^ 2 / ‖s‖ ^ 2 ≤ ‖w‖ ^ 2 / ‖u‖ ^ 2 := by
    rw [div_le_div_iff₀ hs_pos hu_pos]; nlinarith
  linarith

/-- Unconditional one-step monotonicity of squared Frobenius residual error. -/
theorem frobeniusNorm_aaaUpdate_sub_sq_le (B J : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    frobeniusNorm (aaaUpdate B J s - J) ^ 2 ≤ frobeniusNorm (B - J) ^ 2 := by
  by_cases hs : (J - B) *ᵥ s.ofLp = 0
  · rw [aaaUpdate_def, ite_eq_right (not_not.mpr hs)]
  · have hle := frobeniusNorm_aaaUpdate_sub_sq hs
    have hnonneg : 0 ≤ ‖WithLp.toLp 2 ((B - J) *ᵥ s.ofLp)‖ ^ 2 / ‖s‖ ^ 2 := by positivity
    linarith

private lemma decay_step_factor {n k : ℕ} (hk : k < n) {x y C : ℝ}
    (hx : x ≤ (1 - 1 / ((n : ℝ) - (k : ℝ))) * y)
    (hy : y ≤ max (1 - (k : ℝ) / (n : ℝ)) 0 * C) :
    x ≤ max (1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ)) 0 * C := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hrem_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk; linarith
  have hfac_nonneg : 0 ≤ 1 - 1 / ((n : ℝ) - (k : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
      have : (k + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      linarith
    have : 1 / ((n : ℝ) - (k : ℝ)) ≤ 1 := (div_le_one hrem_pos).mpr h1
    linarith
  have hmax_k : max (1 - (k : ℝ) / (n : ℝ)) 0 = 1 - (k : ℝ) / (n : ℝ) :=
    max_eq_left (by have : (k : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (le_of_lt hk)); linarith)
  have hmax_k1 : max (1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ)) 0 =
      1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ) :=
    max_eq_left (by have : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk); linarith)
  calc x ≤ (1 - 1 / ((n : ℝ) - (k : ℝ))) * y := hx
    _ ≤ (1 - 1 / ((n : ℝ) - (k : ℝ))) * (max (1 - (k : ℝ) / (n : ℝ)) 0 * C) :=
          mul_le_mul_of_nonneg_left hy hfac_nonneg
    _ = (1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ)) * C := by
          rw [hmax_k, ← mul_assoc]; push_cast; field_simp [hrem_pos.ne', hn_pos.ne']; ring
    _ = max (1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ)) 0 * C := by rw [hmax_k1]

private lemma linear_resid_eq_zero_of_eq_J {J : Matrix (Fin n) (Fin n) ℝ}
    {b xk : EuclideanSpace ℝ (Fin n)} (hJ : IsUnit J) :
    WithLp.toLp 2 (J *ᵥ (xk.ofLp - J⁻¹ *ᵥ (J *ᵥ xk.ofLp - b.ofLp)) - b.ofLp) = 0 := by
  ext i
  change (J *ᵥ (xk.ofLp - J⁻¹ *ᵥ (J *ᵥ xk.ofLp - b.ofLp)) - b.ofLp) i = 0
  have hdet := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul J hdet, Matrix.one_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hdet, Matrix.one_mulVec]
  simp

end FrobeniusReduction

/-! ### 4. `$n$-Step` greedy linear convergence (`Theorem 4.3`, Greedy part) -/

section GreedyLinear

variable {n : ℕ}

private def zeroColSet (R : Matrix (Fin n) (Fin n) ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ R *ᵥ (stdBasisVec i).ofLp = 0

private lemma mem_zeroColSet_iff {R : Matrix (Fin n) (Fin n) ℝ} {i : Fin n} :
    i ∈ zeroColSet R ↔ R *ᵥ (stdBasisVec i).ofLp = 0 := by simp [zeroColSet]

private lemma zeroColSet_eq_univ_iff {R : Matrix (Fin n) (Fin n) ℝ} :
    zeroColSet R = Finset.univ ↔ R = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext i; simp [zeroColSet]⟩
  ext i j
  have hj := mem_zeroColSet_iff.mp (by simp [h] : j ∈ zeroColSet R)
  rw [stdBasisVec_def] at hj; simpa [Matrix.mulVec_single] using congrFun hj i

private lemma zeroColSet_mono {B J : Matrix (Fin n) (Fin n) ℝ} (s : EuclideanSpace ℝ (Fin n)) :
    zeroColSet (B - J) ⊆ zeroColSet (aaaUpdate B J s - J) := by
  intro i hi; rw [mem_zeroColSet_iff] at hi ⊢
  have hker : stdBasisVec i ∈ LinearMap.ker (B - J).toEuclideanLin := by
    rw [LinearMap.mem_ker, Matrix.toLpLin_apply]; ext j; exact congrFun hi j
  have hker' := aaa_ker_mono B J s hker
  rw [LinearMap.mem_ker, Matrix.toLpLin_apply] at hker'; exact congrArg WithLp.ofLp hker'

private lemma zeroColSet_ssubset_greedy [Nonempty (Fin n)] {B J : Matrix (Fin n) (Fin n) ℝ}
    (hs : (B - J) *ᵥ (greedyDirection B J).ofLp ≠ 0) :
    zeroColSet (B - J) ⊂ zeroColSet (aaaUpdate B J (greedyDirection B J) - J) := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨zeroColSet_mono _, fun heq ↦ ?_⟩
  obtain ⟨i, hi⟩ := greedyDirection_mem_basis B J
  have hi_in : i ∈ zeroColSet (aaaUpdate B J (greedyDirection B J) - J) := by
    rw [mem_zeroColSet_iff, ← hi]; exact aaa_null_space B J (greedyDirection B J)
  rw [← heq, mem_zeroColSet_iff, ← hi] at hi_in; exact hs hi_in

private lemma greedy_eq_zero_of_dir_eq_zero [Nonempty (Fin n)] {B J : Matrix (Fin n) (Fin n) ℝ}
    (hs : (B - J) *ᵥ (greedyDirection B J).ofLp = 0) : B = J := by
  suffices hR : B - J = 0 from sub_eq_zero.mp hR
  rw [← zeroColSet_eq_univ_iff]; ext i; simp only [Finset.mem_univ, iff_true, mem_zeroColSet_iff]
  have hmax := norm_mulVec_le_greedyDirection B J i
  have hJB : (J - B) *ᵥ (greedyDirection B J).ofLp = 0 := by
    rw [show J - B = -(B - J) by simp, Matrix.neg_mulVec, hs, neg_zero]
  rw [hJB, WithLp.toLp_zero, norm_zero] at hmax
  have hvec0 : (J - B) *ᵥ (stdBasisVec i).ofLp = 0 :=
    congrArg WithLp.ofLp (norm_eq_zero.mp (le_antisymm hmax (norm_nonneg _)))
  rw [show B - J = -(J - B) by simp, Matrix.neg_mulVec, hvec0, neg_zero]

private lemma frobeniusNorm_sq_le_greedy_mul_card [Nonempty (Fin n)]
    {B J : Matrix (Fin n) (Fin n) ℝ} :
    frobeniusNorm (B - J) ^ 2 ≤
      ((Finset.univ \ zeroColSet (B - J)).card : ℝ) *
        ‖WithLp.toLp 2 ((B - J) *ᵥ (greedyDirection B J).ofLp)‖ ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum_col_sq]
  have hsplit : ∑ j : Fin n, ‖WithLp.toLp 2 ((B - J) *ᵥ Pi.single j 1)‖ ^ 2 =
      ∑ j ∈ Finset.univ \ zeroColSet (B - J),
        ‖WithLp.toLp 2 ((B - J) *ᵥ Pi.single j 1)‖ ^ 2 := by
    symm; refine Finset.sum_subset Finset.sdiff_subset fun j _ hj ↦ ?_
    rw [Finset.mem_sdiff, not_and, not_not] at hj
    have hj0 := mem_zeroColSet_iff.mp (hj (Finset.mem_univ j))
    rw [stdBasisVec_def] at hj0; simp [hj0]
  rw [hsplit]
  have hterm : ∀ j ∈ Finset.univ \ zeroColSet (B - J),
      ‖WithLp.toLp 2 ((B - J) *ᵥ Pi.single j 1)‖ ^ 2 ≤
        ‖WithLp.toLp 2 ((B - J) *ᵥ (greedyDirection B J).ofLp)‖ ^ 2 := by
    intro j _
    have hnorm := norm_mulVec_le_greedyDirection B J j
    have hneg1 : ‖WithLp.toLp 2 ((J - B) *ᵥ (stdBasisVec j).ofLp)‖ =
        ‖WithLp.toLp 2 ((B - J) *ᵥ Pi.single j 1)‖ := by
      have : WithLp.toLp 2 ((J - B) *ᵥ (stdBasisVec j).ofLp) =
          -WithLp.toLp 2 ((B - J) *ᵥ Pi.single j 1) := by
        ext i; simp only [stdBasisVec_def, Matrix.sub_mulVec, WithLp.ofLp_toLp, PiLp.neg_apply,
          Pi.sub_apply]; ring
      rw [this, norm_neg]
    have hneg2 : ‖WithLp.toLp 2 ((J - B) *ᵥ (greedyDirection B J).ofLp)‖ =
        ‖WithLp.toLp 2 ((B - J) *ᵥ (greedyDirection B J).ofLp)‖ := by
      have : WithLp.toLp 2 ((J - B) *ᵥ (greedyDirection B J).ofLp) =
          -WithLp.toLp 2 ((B - J) *ᵥ (greedyDirection B J).ofLp) := by
        ext i; simp only [Matrix.sub_mulVec, PiLp.neg_apply, Pi.sub_apply]; ring
      rw [this, norm_neg]
    rw [hneg1, hneg2] at hnorm
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  calc ∑ j ∈ Finset.univ \ zeroColSet (B - J), ‖WithLp.toLp 2 ((B - J) *ᵥ Pi.single j 1)‖ ^ 2
      ≤ ∑ _j ∈ Finset.univ \ zeroColSet (B - J),
          ‖WithLp.toLp 2 ((B - J) *ᵥ (greedyDirection B J).ofLp)‖ ^ 2 := Finset.sum_le_sum hterm
    _ = ((Finset.univ \ zeroColSet (B - J)).card : ℝ) *
          ‖WithLp.toLp 2 ((B - J) *ᵥ (greedyDirection B J).ofLp)‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma greedy_iter_invariant [Nonempty (Fin n)]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    let Bk := (greedyAAAIter F (fun _ ↦ J) x₀ B₀ k).2
    (k ≤ (zeroColSet (Bk - J)).card ∨ Bk = J) ∧
      frobeniusNorm (Bk - J) ^ 2 ≤ max (1 - (k : ℝ) / (n : ℝ)) 0 * frobeniusNorm (B₀ - J) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hcard_or_eq, hdecay⟩
    set Bk := (greedyAAAIter F (fun _ ↦ J) x₀ B₀ k).2
    set sk := greedyDirection Bk J
    have hBk1 : (greedyAAAIter F (fun _ ↦ J) x₀ B₀ (k + 1)).2 = aaaUpdate Bk J sk := by
      rw [greedyAAAIter_succ, greedyAAAStep_def]
    by_cases hdir : (Bk - J) *ᵥ sk.ofLp = 0
    · have hBk1J : (greedyAAAIter F (fun _ ↦ J) x₀ B₀ (k + 1)).2 = J := by
        rw [hBk1, greedy_eq_zero_of_dir_eq_zero hdir, aaaUpdate_def, ite_eq_right (by simp)]
      refine ⟨Or.inr hBk1J, ?_⟩
      rw [hBk1J, sub_self, frobeniusNorm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (le_max_right _ _) (sq_nonneg _)
    · have hk_le_card : k ≤ (zeroColSet (Bk - J)).card :=
        hcard_or_eq.resolve_right fun h ↦ hdir (by rw [h, sub_self, Matrix.zero_mulVec])
      have hssub := zeroColSet_ssubset_greedy hdir
      have hcard_succ : k + 1 ≤
          (zeroColSet ((greedyAAAIter F (fun _ ↦ J) x₀ B₀ (k + 1)).2 - J)).card := by
        rw [hBk1]; exact Nat.succ_le_of_lt (lt_of_le_of_lt hk_le_card (Finset.card_lt_card hssub))
      have hcard_lt_n : (zeroColSet (Bk - J)).card < n := by
        simpa using Finset.card_lt_card
          (Finset.ssubset_of_ssubset_of_subset hssub (Finset.subset_univ _))
      have hk_lt_n : k < n := lt_of_le_of_lt hk_le_card hcard_lt_n
      have hrem_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
        have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk_lt_n; linarith
      have hrem_card : ((Finset.univ \ zeroColSet (Bk - J)).card : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          Nat.cast_sub (le_of_lt hcard_lt_n)]
        have : (k : ℝ) ≤ ((zeroColSet (Bk - J)).card : ℝ) := Nat.cast_le.mpr hk_le_card; linarith
      have hcol_bound : frobeniusNorm (Bk - J) ^ 2 ≤
          ((n : ℝ) - (k : ℝ)) * ‖WithLp.toLp 2 ((Bk - J) *ᵥ sk.ofLp)‖ ^ 2 :=
        frobeniusNorm_sq_le_greedy_mul_card.trans
          (mul_le_mul_of_nonneg_right hrem_card (sq_nonneg _))
      have hstep := frobeniusNorm_aaaUpdate_sub_sq (neg_sub_mulVec_ne_zero hdir)
      rw [norm_greedyDirection, one_pow, div_one] at hstep
      have hstep' : frobeniusNorm ((greedyAAAIter F (fun _ ↦ J) x₀ B₀ (k + 1)).2 - J) ^ 2 ≤
          (1 - 1 / ((n : ℝ) - (k : ℝ))) * frobeniusNorm (Bk - J) ^ 2 := by
        rw [hBk1]
        have hdiv : frobeniusNorm (Bk - J) ^ 2 / ((n : ℝ) - (k : ℝ)) ≤
            ‖WithLp.toLp 2 ((Bk - J) *ᵥ sk.ofLp)‖ ^ 2 := (div_le_iff₀' hrem_pos).mpr hcol_bound
        have hlin : frobeniusNorm (Bk - J) ^ 2 - frobeniusNorm (Bk - J) ^ 2 / ((n : ℝ) - (k : ℝ)) =
            (1 - 1 / ((n : ℝ) - (k : ℝ))) * frobeniusNorm (Bk - J) ^ 2 := by ring
        linarith
      exact ⟨Or.inl hcard_succ, decay_step_factor hk_lt_n hstep' hdecay⟩

/-- **Theorem 4.3, Greedy part (`\label{thm:main2}`, `\label{eq:sup_decay}`)**:
For greedy `AAA` with constant Jacobian `J`, `‖B_k - J‖_F² ≤ (1 - k/n)_+ ‖B_0 - J‖_F²` for all `k`
and `B_n = J`. -/
theorem greedy_linear_frobenius_decay [Nonempty (Fin n)]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    frobeniusNorm ((greedyAAAIter F (fun _ ↦ J) x₀ B₀ k).2 - J) ^ 2 ≤
      max (1 - (k : ℝ) / (n : ℝ)) 0 * frobeniusNorm (B₀ - J) ^ 2 ∧
      (greedyAAAIter F (fun _ ↦ J) x₀ B₀ n).2 = J := by
  refine ⟨(greedy_iter_invariant F J x₀ B₀ k).2, ?_⟩
  rcases (greedy_iter_invariant F J x₀ B₀ n).1 with hcard | hEq
  · have huniv : zeroColSet ((greedyAAAIter F (fun _ ↦ J) x₀ B₀ n).2 - J) = Finset.univ := by
      apply Finset.eq_univ_of_card; rw [Fintype.card_fin]
      exact Nat.le_antisymm (by simpa using Finset.card_le_univ (zeroColSet _)) hcard
    exact sub_eq_zero.mp (zeroColSet_eq_univ_iff.mp huniv)
  · exact hEq

/-- **Theorem 4.3, Greedy termination (`\label{thm:main2}`)**:
If `kStar` is the first step with `(B_{kStar} - J) s_{kStar} = 0`, then `kStar ≤ n`,
`B_{kStar} = J`, and `F(x_{kStar + 1}) = 0` for `F(x) = J x - b` with `J` invertible. -/
theorem greedy_linear_termination [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (hF : ∀ x, F x = WithLp.toLp 2 (J *ᵥ x.ofLp - b.ofLp)) (hJ : IsUnit J)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (kStar : ℕ)
    (hmin : ∀ m < kStar,
      ((greedyAAAIter F (fun _ ↦ J) x₀ B₀ m).2 - J) *ᵥ
        (greedyDirection (greedyAAAIter F (fun _ ↦ J) x₀ B₀ m).2 J).ofLp ≠ 0)
    (hzero : ((greedyAAAIter F (fun _ ↦ J) x₀ B₀ kStar).2 - J) *ᵥ
      (greedyDirection (greedyAAAIter F (fun _ ↦ J) x₀ B₀ kStar).2 J).ofLp = 0) :
    kStar ≤ n ∧
      (greedyAAAIter F (fun _ ↦ J) x₀ B₀ kStar).2 = J ∧
      F (greedyAAAIter F (fun _ ↦ J) x₀ B₀ (kStar + 1)).1 = 0 := by
  have hkStar : kStar ≤ n := by
    by_contra hgt; push Not at hgt
    apply hmin n hgt; simp [(greedy_linear_frobenius_decay F J x₀ B₀ n).2]
  have hBkStar : (greedyAAAIter F (fun _ ↦ J) x₀ B₀ kStar).2 = J :=
    greedy_eq_zero_of_dir_eq_zero hzero
  refine ⟨hkStar, hBkStar, ?_⟩
  rw [greedyAAAIter_succ, greedyAAAStep_def, hBkStar, hF, hF]
  exact linear_resid_eq_zero_of_eq_J hJ

end GreedyLinear

/-! ### 5. `$n$-Step` Gaussian random linear convergence (`Theorem 4.3`, Random part) -/

section RandomLinear

variable {n : ℕ}

private noncomputable def gaussDirMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  stdGaussian (EuclideanSpace ℝ (Fin n))

private instance instIsProbGaussDir (n : ℕ) : IsProbabilityMeasure (gaussDirMeasure n) := by
  unfold gaussDirMeasure; infer_instance

private noncomputable def gaussFinMeasure (n k : ℕ) :
    Measure (Fin k → EuclideanSpace ℝ (Fin n)) :=
  Measure.pi fun _ : Fin k ↦ gaussDirMeasure n

private instance instIsProbGaussFin (n k : ℕ) : IsProbabilityMeasure (gaussFinMeasure n k) := by
  unfold gaussFinMeasure; infer_instance

private lemma measurable_ofLp_apply {α : Type*} [MeasurableSpace α]
    {x : α → EuclideanSpace ℝ (Fin n)} (hx : Measurable x) (j : Fin n) :
    Measurable (fun a ↦ (x a).ofLp j) :=
  (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) j).comp
    ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp hx)

private lemma measurable_matrix_sub_const {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin n) (Fin n) ℝ} (hM : Measurable M) (C : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun a ↦ M a - C) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)).sub measurable_const

private lemma measurable_mulVec_ofLp {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin n) (Fin n) ℝ} (hM : Measurable M)
    {x : α → EuclideanSpace ℝ (Fin n)} (hx : Measurable x) :
    Measurable (fun a ↦ M a *ᵥ (x a).ofLp) :=
  Measurable.of_eval fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)).mul
      (measurable_ofLp_apply hx j)

private lemma measurableSet_mulVec_sub_eq_zero {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin n) (Fin n) ℝ} (hM : Measurable M) (J : Matrix (Fin n) (Fin n) ℝ)
    {x : α → EuclideanSpace ℝ (Fin n)} (hx : Measurable x) :
    MeasurableSet {a | (M a - J) *ᵥ (x a).ofLp = 0} :=
  isClosed_singleton.measurableSet.preimage
    (measurable_mulVec_ofLp (measurable_matrix_sub_const hM J) hx)

private lemma measurable_frobeniusNorm_sub_sq {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin n) (Fin n) ℝ} (hM : Measurable M) (J : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun a ↦ frobeniusNorm (M a - J) ^ 2) := by
  simp only [frobeniusNorm_sq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM)).sub
      measurable_const).pow_const 2

private lemma integrable_of_nonneg_le_const {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (h0 : ∀ a, 0 ≤ f a) (hC : ∀ a, f a ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun a ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 a)]; exact hC a)

private lemma measurePreserving_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

private lemma gaussDirMeasure_ne_zero_ae {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ≠ 0) :
    ∀ᵐ s ∂gaussDirMeasure n, R *ᵥ s.ofLp ≠ 0 := by
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, R i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hR (Matrix.ext fun i j ↦ hall i j)
  let rowVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ R i₀ j)
  have hrow_ne : rowVec ≠ 0 :=
    fun h0 ↦ hij (by simpa [rowVec] using congrFun (congrArg WithLp.ofLp h0) j₀)
  have hc_pos : 0 < ‖rowVec‖ := norm_pos_iff.mpr hrow_ne
  let w : EuclideanSpace ℝ (Fin n) := ‖rowVec‖⁻¹ • rowVec
  have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hc_pos.ne']
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ w
  have hlaw : (gaussDirMeasure n).map L = gaussianReal 0 1 := by
    have hLnorm : ‖L‖ = 1 := by rw [innerSL_apply_norm, hw_norm]
    rw [gaussDirMeasure, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]; simp [hLnorm]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hnull : gaussDirMeasure n (L ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0), hlaw,
      measure_singleton]
  rw [ae_iff]
  refine measure_mono_null (fun s hs ↦ ?_) hnull
  simp only [ne_eq, not_not] at hs
  simp only [Set.mem_preimage, Set.mem_singleton_iff, L, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, w, rowVec, WithLp.ofLp_smul,
    dotProduct_smul, smul_eq_mul]
  have hi₀ : (R *ᵥ s.ofLp) i₀ = 0 := congrFun hs i₀
  have hdot : ((fun j ↦ R i₀ j) ⬝ᵥ s.ofLp) = 0 := hi₀
  rw [dotProduct_comm, hdot, mul_zero]

private lemma pi_gaussianReal_sum_sq_ne_zero {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1), ∑ j ∈ S, u j ^ 2 ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := hS
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have heval : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ((fun u : Fin n → ℝ ↦ u i₀) ⁻¹' {0}) =
      0 := by
    rw [← Measure.map_apply (measurable_pi_apply i₀) (measurableSet_singleton 0),
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i₀).map_eq, measure_singleton]
  rw [ae_iff]
  refine measure_mono_null (fun u hu ↦ ?_) heval
  simp only [ne_eq, not_not] at hu
  have hle : u i₀ ^ 2 ≤ ∑ j ∈ S, u j ^ 2 := Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) hi₀
  simp [sq_eq_zero_iff.mp (le_antisymm (hu ▸ hle) (sq_nonneg _))]

private lemma integral_pi_gaussianReal_coord_ratio {S : Finset (Fin n)} (hS : S.Nonempty)
    {i : Fin n} (hi : i ∈ S) :
    ∫ u, u i ^ 2 / (∑ j ∈ S, u j ^ 2) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      (S.card : ℝ)⁻¹ := by
  set μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hint : ∀ j ∈ S, Integrable (fun u : Fin n → ℝ ↦ u j ^ 2 / (∑ l ∈ S, u l ^ 2)) μ :=
    fun j hj ↦ integrable_of_nonneg_le_const (f := fun u : Fin n → ℝ ↦ u j ^ 2 / (∑ l ∈ S, u l ^ 2))
      (Measurable.div (by fun_prop) (by fun_prop)) (fun _ ↦ by positivity) fun u ↦
        div_le_one_of_le₀ (Finset.single_le_sum (fun l _ ↦ sq_nonneg (u l)) hj)
          (Finset.sum_nonneg fun l _ ↦ sq_nonneg (u l))
  have hsymm : ∀ a ∈ S, ∀ b ∈ S,
      ∫ u, u a ^ 2 / (∑ l ∈ S, u l ^ 2) ∂μ = ∫ u, u b ^ 2 / (∑ l ∈ S, u l ^ 2) ∂μ := by
    intro a ha b hb
    let σ : Fin n ≃ Fin n := Equiv.swap a b
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ) μ μ :=
      measurePreserving_piCongrLeft (fun _ : Fin n ↦ gaussianReal 0 1) σ
    have hinv : ∀ u : Fin n → ℝ,
        ∑ l ∈ S, (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ u l) ^ 2 =
          ∑ l ∈ S, u l ^ 2 := by
      intro u
      symm
      refine Finset.sum_nbij σ (fun l hl ↦ ?_) σ.injective.injOn (fun l hl ↦ ?_)
        (fun l _ ↦ by simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply])
      · by_cases hla : l = a
        · subst hla; simpa [σ] using hb
        · by_cases hlb : l = b
          · subst hlb; simpa [σ] using ha
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hla hlb, hl]
      · refine ⟨σ l, ?_, by simp [σ]⟩
        by_cases hla : l = a
        · subst hla; simpa [σ] using hb
        · by_cases hlb : l = b
          · subst hlb; simpa [σ] using ha
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hla hlb, hl]
    rw [← hmp.integral_comp' (fun u ↦ u a ^ 2 / (∑ l ∈ S, u l ^ 2))]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only; rw [hinv u]
    have ha_eq : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ u) a = u b := by
      have hsb : σ b = a := Equiv.swap_apply_right a b
      rw [← hsb, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    rw [ha_eq]
  have hsum_one : ∑ j ∈ S, ∫ u, u j ^ 2 / (∑ l ∈ S, u l ^ 2) ∂μ = 1 := by
    rw [← integral_finsetSum S hint]
    have hae : ∀ᵐ u ∂μ, ∑ j ∈ S, u j ^ 2 / (∑ l ∈ S, u l ^ 2) = 1 := by
      filter_upwards [pi_gaussianReal_sum_sq_ne_zero hS] with u hu
      rw [← Finset.sum_div, div_self hu]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hsum_const : ∑ j ∈ S, ∫ u, u j ^ 2 / (∑ l ∈ S, u l ^ 2) ∂μ =
      (S.card : ℝ) * ∫ u, u i ^ 2 / (∑ l ∈ S, u l ^ 2) ∂μ := by
    calc ∑ j ∈ S, ∫ u, u j ^ 2 / (∑ l ∈ S, u l ^ 2) ∂μ
        = ∑ _j ∈ S, ∫ u, u i ^ 2 / (∑ l ∈ S, u l ^ 2) ∂μ :=
            Finset.sum_congr rfl fun j hj ↦ hsymm j hj i hi
      _ = (S.card : ℝ) * ∫ u, u i ^ 2 / (∑ l ∈ S, u l ^ 2) ∂μ := by
            simp [Finset.sum_const, nsmul_eq_mul]
  exact eq_inv_of_mul_eq_one_right (hsum_const.symm.trans hsum_one)

private lemma measurable_aaaUpdate_snd (J : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      aaaUpdate p.1 J p.2) := by
  classical
  have hR : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      J - p.1) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      measurable_const.sub
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))
  have hcond : MeasurableSet {p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) |
      (J - p.1) *ᵥ p.2.ofLp ≠ 0} :=
    (isClosed_singleton.measurableSet.preimage (measurable_mulVec_ofLp hR measurable_snd)).compl
  have hRT : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      (J - p.1)ᵀ) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hR)
  have hmul : ∀ {A B : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) →
        Matrix (Fin n) (Fin n) ℝ},
      Measurable A → Measurable B → Measurable (fun p ↦ A p * B p) := fun hA hB ↦
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hA)).mul
          ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hB))
  have hden : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      (p.2.ofLp ⬝ᵥ (((J - p.1)ᵀ * (J - p.1)) *ᵥ p.2.ofLp))⁻¹) :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_ofLp_apply measurable_snd j).mul
        ((measurable_pi_apply j).comp
          (measurable_mulVec_ofLp (hmul hRT hR) measurable_snd))).inv
  have hvv : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      vecMulVec p.2.ofLp p.2.ofLp) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      (measurable_ofLp_apply measurable_snd i).mul (measurable_ofLp_apply measurable_snd j)
  have hnum := hmul (hmul (hmul hR hvv) hRT) hR
  have hf1 : Measurable (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      p.1 + (((p.2.ofLp ⬝ᵥ (((J - p.1)ᵀ * (J - p.1)) *ᵥ p.2.ofLp))⁻¹) •
        ((J - p.1) * vecMulVec p.2.ofLp p.2.ofLp * (J - p.1)ᵀ * (J - p.1)))) :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      Measurable.add ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))
        (hden.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hnum)))
  have heq : (fun p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      aaaUpdate p.1 J p.2) =
      fun p ↦ if (J - p.1) *ᵥ p.2.ofLp ≠ 0 then
        p.1 + (((p.2.ofLp ⬝ᵥ (((J - p.1)ᵀ * (J - p.1)) *ᵥ p.2.ofLp))⁻¹) •
          ((J - p.1) * vecMulVec p.2.ofLp p.2.ofLp * (J - p.1)ᵀ * (J - p.1)))
      else p.1 := by
    ext p i j; rw [aaaUpdate_def]
  rw [heq]
  exact Measurable.ite hcond hf1 measurable_fst

private lemma single_step_gaussian_decay {B J : Matrix (Fin n) (Fin n) ℝ} {k : ℕ}
    (hk : k < n) (hker : k ≤ Module.finrank ℝ (LinearMap.ker (B - J).toEuclideanLin)) :
    ∫ s, frobeniusNorm (aaaUpdate B J s - J) ^ 2 ∂gaussDirMeasure n ≤
      (1 - 1 / ((n : ℝ) - (k : ℝ))) * frobeniusNorm (B - J) ^ 2 := by
  by_cases hBJ : B = J
  · subst hBJ
    simp [fun s ↦ show frobeniusNorm (aaaUpdate B B s - B) ^ 2 = 0 by
      rw [aaaUpdate_def, ite_eq_right (by simp), sub_self, frobeniusNorm_zero]; norm_num]
  · set R := B - J
    have hR : R ≠ 0 := sub_ne_zero.mpr hBJ
    set G := Rᵀ * R
    have hG_psd : G.PosSemidef := by
      simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self R
    have hG_herm : G.IsHermitian := hG_psd.isHermitian
    let b := hG_herm.eigenvectorBasis
    let lam := hG_herm.eigenvalues
    have hsum_lam : ∑ i : Fin n, lam i = frobeniusNorm R ^ 2 := by
      rw [frobeniusNorm_sq_eq_trace_transpose_mul, hG_herm.trace_eq_sum_eigenvalues]; simp [G, lam]
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ lam i ≠ 0
    have hS_ne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hfrob0 : frobeniusNorm R ^ 2 = 0 := by
        rw [← hsum_lam]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_contra hne; have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        simp [hempty] at this
      exact hR ((frobeniusNorm_eq_zero_iff R).mp (sq_eq_zero_iff.mp hfrob0))
    have hker_le : LinearMap.ker R.toEuclideanLin ≤ LinearMap.ker G.toEuclideanLin := by
      intro v hv; rw [LinearMap.mem_ker, Matrix.toLpLin_apply] at hv ⊢
      have hv0 : R *ᵥ v.ofLp = 0 := congrArg WithLp.ofLp hv
      ext i; simp [G, ← Matrix.mulVec_mulVec, hv0]
    have hfinrank_range : Module.finrank ℝ (LinearMap.range G.toEuclideanLin) = G.rank := by
      rw [Matrix.rank]
      let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
      have hconj : LinearMap.range G.mulVecLin =
          Submodule.map e.toLinearMap (LinearMap.range G.toEuclideanLin) := by
        ext x; simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe,
          Matrix.mulVecLin_apply, Matrix.toLpLin_apply]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨WithLp.toLp 2 (G *ᵥ y), ⟨WithLp.toLp 2 y, rfl⟩, hy⟩,
          fun ⟨_, ⟨y, rfl⟩, hy⟩ ↦ ⟨y.ofLp, hy⟩⟩
      rw [hconj, e.finrank_map_eq]
    have hScard_le : S.card ≤ n - k := by
      have hrank_G : G.rank = S.card := by
        rw [hG_herm.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
      have hsum := LinearMap.finrank_range_add_finrank_ker G.toEuclideanLin
      rw [finrank_euclideanSpace_fin, hfinrank_range, hrank_G] at hsum
      have h1 : k ≤ Module.finrank ℝ (LinearMap.ker G.toEuclideanLin) :=
        hker.trans (Submodule.finrank_mono hker_le)
      omega
    have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
    have hrem_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hk; linarith
    have hScard_real_le : (S.card : ℝ) ≤ (n : ℝ) - (k : ℝ) := by
      have hle : (S.card : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr hScard_le
      rwa [Nat.cast_sub (le_of_lt hk)] at hle
    have hmeas_step : Measurable (fun s : EuclideanSpace ℝ (Fin n) ↦
        frobeniusNorm (aaaUpdate B J s - J) ^ 2) :=
      measurable_frobeniusNorm_sub_sq
        ((measurable_aaaUpdate_snd J).comp (measurable_const.prodMk measurable_id)) J
    set μ_pi : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    have hmeas_basis : Measurable (fun u : Fin n → ℝ ↦ ∑ i, u i • b i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).smul_const (b i)
    have hint_eq : ∫ s, frobeniusNorm (aaaUpdate B J s - J) ^ 2 ∂gaussDirMeasure n =
        ∫ u, frobeniusNorm (aaaUpdate B J (∑ i, u i • b i) - J) ^ 2 ∂μ_pi := by
      rw [gaussDirMeasure, stdGaussian_eq_map_pi_orthonormalBasis b,
        integral_map hmeas_basis.aemeasurable hmeas_step.aestronglyMeasurable]
    have hpointwise : ∀ u : Fin n → ℝ,
        frobeniusNorm (aaaUpdate B J (∑ i, u i • b i) - J) ^ 2 ≤
          frobeniusNorm R ^ 2 - (∑ i ∈ S, lam i * u i ^ 2) / (∑ i ∈ S, u i ^ 2) := by
      intro u
      set s : EuclideanSpace ℝ (Fin n) := ∑ i, u i • b i
      have hGs : G *ᵥ s.ofLp = ∑ i : Fin n, (u i * lam i) • (b i).ofLp := by
        have hof : s.ofLp = ∑ i : Fin n, u i • (b i).ofLp := by ext j; simp [s]
        rw [hof, Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Matrix.mulVec_smul, hG_herm.mulVec_eigenvectorBasis i, smul_smul]
      have htoLp : WithLp.toLp 2 (G *ᵥ s.ofLp) = ∑ i : Fin n, (u i * lam i) • b i := by
        ext j; simp [hGs]
      have hinner_sum : ∀ c d : Fin n → ℝ,
          inner ℝ (∑ i : Fin n, c i • b i) (∑ i : Fin n, d i • b i) = ∑ i : Fin n, c i * d i :=
        fun c d ↦ by
          rw [← b.repr.inner_map_map, PiLp.inner_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm, Pi.single_apply]
      have hquad1 : s.ofLp ⬝ᵥ (G *ᵥ s.ofLp) = ∑ i ∈ S, lam i * u i ^ 2 := by
        rw [dotProduct_comm, ← star_trivial s.ofLp, ← EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, htoLp, hinner_sum,
          show ∑ i : Fin n, u i * (u i * lam i) = ∑ i : Fin n, lam i * u i ^ 2 from
            Finset.sum_congr rfl fun i _ ↦ by ring]
        symm; refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
      have hquad2 : ‖WithLp.toLp 2 (G *ᵥ s.ofLp)‖ ^ 2 = ∑ i ∈ S, lam i ^ 2 * u i ^ 2 := by
        rw [htoLp, ← real_inner_self_eq_norm_sq, hinner_sum,
          show ∑ i : Fin n, (u i * lam i) * (u i * lam i) = ∑ i : Fin n, lam i ^ 2 * u i ^ 2 from
            Finset.sum_congr rfl fun i _ ↦ by ring]
        symm; refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
      by_cases hs0 : (J - B) *ᵥ s.ofLp = 0
      · have hRs0 : R *ᵥ s.ofLp = 0 := by
          rw [show R = -(J - B) by simp [R], Matrix.neg_mulVec, hs0, neg_zero]
        have hq0 : ∑ i ∈ S, lam i * u i ^ 2 = 0 := by
          rw [← hquad1, dotProduct_transpose_mul_self_self, hRs0, WithLp.toLp_zero, norm_zero]
          norm_num
        rw [aaaUpdate_def, ite_eq_right (not_not.mpr hs0), hq0, zero_div, sub_zero]
      · have hq1_pos : 0 < ∑ i ∈ S, lam i * u i ^ 2 :=
          hquad1 ▸ dotProduct_transpose_mul_self_pos (neg_sub_mulVec_ne_zero hs0)
        have hq0_pos : 0 < ∑ i ∈ S, u i ^ 2 := by
          by_contra hle0
          have h0 : ∑ i ∈ S, u i ^ 2 = 0 :=
            le_antisymm (not_lt.mp hle0) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i))
          have hq1_0 : ∑ i ∈ S, lam i * u i ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
            have hui : u i ^ 2 = 0 :=
              le_antisymm (h0 ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) hi) (sq_nonneg _)
            simp [hui]
          linarith
        have hcs : (∑ i ∈ S, lam i * u i ^ 2) ^ 2 ≤
            (∑ i ∈ S, lam i ^ 2 * u i ^ 2) * (∑ i ∈ S, u i ^ 2) := by
          convert Finset.sum_mul_sq_le_sq_mul_sq S (fun i ↦ lam i * u i) (fun i ↦ u i) using 2 <;>
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hratio : (∑ i ∈ S, lam i * u i ^ 2) / (∑ i ∈ S, u i ^ 2) ≤
            (∑ i ∈ S, lam i ^ 2 * u i ^ 2) / (∑ i ∈ S, lam i * u i ^ 2) := by
          rw [div_le_div_iff₀ hq0_pos hq1_pos]; nlinarith
        rw [frobeniusNorm_aaaUpdate_sub_sq_eq hs0, ← dotProduct_transpose_mul_self_self R s.ofLp]
        change frobeniusNorm R ^ 2 -
            ‖WithLp.toLp 2 (G *ᵥ s.ofLp)‖ ^ 2 / (s.ofLp ⬝ᵥ (G *ᵥ s.ofLp)) ≤
          frobeniusNorm R ^ 2 - (∑ i ∈ S, lam i * u i ^ 2) / (∑ i ∈ S, u i ^ 2)
        rw [hquad1, hquad2]; linarith
    have hint_lhs : Integrable (fun u : Fin n → ℝ ↦
        frobeniusNorm (aaaUpdate B J (∑ i, u i • b i) - J) ^ 2) μ_pi :=
      integrable_of_nonneg_le_const (hmeas_step.comp hmeas_basis) (fun _ ↦ sq_nonneg _)
        fun u ↦ frobeniusNorm_aaaUpdate_sub_sq_le B J _
    have hint_term : ∀ i ∈ S, Integrable (fun u : Fin n → ℝ ↦
        lam i * (u i ^ 2 / (∑ j ∈ S, u j ^ 2))) μ_pi := fun i hi ↦
      (integrable_of_nonneg_le_const (f := fun u : Fin n → ℝ ↦ u i ^ 2 / (∑ j ∈ S, u j ^ 2))
        (Measurable.div (by fun_prop) (by fun_prop)) (fun _ ↦ by positivity) fun u ↦
          div_le_one_of_le₀ (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) hi)
            (Finset.sum_nonneg fun j _ ↦ sq_nonneg (u j))).const_mul (lam i)
    have hrew : (fun u : Fin n → ℝ ↦ (∑ i ∈ S, lam i * u i ^ 2) / (∑ i ∈ S, u i ^ 2)) =
        fun u ↦ ∑ i ∈ S, lam i * (u i ^ 2 / (∑ j ∈ S, u j ^ 2)) := by
      ext u; simp [Finset.sum_div, mul_div_assoc]
    have hint_rhs : Integrable (fun u : Fin n → ℝ ↦
        frobeniusNorm R ^ 2 - (∑ i ∈ S, lam i * u i ^ 2) / (∑ i ∈ S, u i ^ 2)) μ_pi := by
      have : (fun u : Fin n → ℝ ↦
          frobeniusNorm R ^ 2 - (∑ i ∈ S, lam i * u i ^ 2) / (∑ i ∈ S, u i ^ 2)) =
          fun u ↦ frobeniusNorm R ^ 2 - ∑ i ∈ S, lam i * (u i ^ 2 / (∑ j ∈ S, u j ^ 2)) := by
        ext u; exact congrArg (frobeniusNorm R ^ 2 - ·) (congrFun hrew u)
      rw [this]; exact (integrable_const _).sub (integrable_finsetSum S hint_term)
    have hint_eval : ∫ u, (∑ i ∈ S, lam i * u i ^ 2) / (∑ i ∈ S, u i ^ 2) ∂μ_pi =
        (S.card : ℝ)⁻¹ * frobeniusNorm R ^ 2 := by
      rw [hrew, integral_finsetSum S hint_term]
      have hsumS : ∑ i ∈ S, lam i = frobeniusNorm R ^ 2 := by
        rw [← hsum_lam]; refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi
      calc ∑ i ∈ S, ∫ u, lam i * (u i ^ 2 / (∑ j ∈ S, u j ^ 2)) ∂μ_pi
          = ∑ i ∈ S, lam i * ∫ u, u i ^ 2 / (∑ j ∈ S, u j ^ 2) ∂μ_pi :=
              Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
        _ = (∑ i ∈ S, lam i) * (S.card : ℝ)⁻¹ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi ↦ by
                rw [integral_pi_gaussianReal_coord_ratio hS_ne hi]
        _ = (S.card : ℝ)⁻¹ * frobeniusNorm R ^ 2 := by rw [hsumS, mul_comm]
    have h_exp_S : ∫ s, frobeniusNorm (aaaUpdate B J s - J) ^ 2 ∂gaussDirMeasure n ≤
        (1 - 1 / (S.card : ℝ)) * frobeniusNorm R ^ 2 := by
      rw [hint_eq]
      calc ∫ u, frobeniusNorm (aaaUpdate B J (∑ i, u i • b i) - J) ^ 2 ∂μ_pi
          ≤ ∫ u, (frobeniusNorm R ^ 2 -
              (∑ i ∈ S, lam i * u i ^ 2) / (∑ i ∈ S, u i ^ 2)) ∂μ_pi :=
            integral_mono hint_lhs hint_rhs hpointwise
        _ = frobeniusNorm R ^ 2 - (S.card : ℝ)⁻¹ * frobeniusNorm R ^ 2 := by
            rw [integral_sub (integrable_const _) (hrew ▸ integrable_finsetSum S hint_term),
              integral_const, probReal_univ, one_smul, hint_eval]
        _ = (1 - 1 / (S.card : ℝ)) * frobeniusNorm R ^ 2 := by ring
    have hinv_le : 1 / ((n : ℝ) - (k : ℝ)) ≤ 1 / (S.card : ℝ) :=
      one_div_le_one_div_of_le hScard_pos hScard_real_le
    calc ∫ s, frobeniusNorm (aaaUpdate B J s - J) ^ 2 ∂gaussDirMeasure n
        ≤ (1 - 1 / (S.card : ℝ)) * frobeniusNorm R ^ 2 := h_exp_S
      _ ≤ (1 - 1 / ((n : ℝ) - (k : ℝ))) * frobeniusNorm R ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private noncomputable def randomStateFin
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ
  | 0, _ => (x₀, B₀)
  | k + 1, v =>
    randomAAAStep F (fun _ ↦ J) (randomStateFin F J x₀ B₀ k (Fin.init v)) (v (Fin.last k))

private noncomputable def randomMatFin (J B₀ : Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin n)) → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => B₀
  | k + 1, v => aaaUpdate (randomMatFin J B₀ k (Fin.init v)) J (v (Fin.last k))

private lemma randomStateFin_snd
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    (randomStateFin F J x₀ B₀ k v).2 = randomMatFin J B₀ k v := by
  induction k with
  | zero => rfl
  | succ k ih => simp [randomStateFin, randomMatFin, randomAAAStep_def, ih]

private lemma randomAAAIter_eq_randomStateFin
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    randomAAAIter F (fun _ ↦ J) x₀ B₀ ω k = randomStateFin F J x₀ B₀ k (fun i : Fin k ↦ ω i.1) := by
  induction k with
  | zero => simp [randomStateFin]
  | succ k ih => rw [randomAAAIter_succ, ih]; rfl

private lemma measurable_randomMatFin (J B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    Measurable (randomMatFin J B₀ k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [randomMatFin]
    have hinit : Measurable (fun v : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ Fin.init v) := by
      rw [measurable_pi_iff]; intro _; exact measurable_pi_apply _
    exact (measurable_aaaUpdate_snd J).comp ((ih.comp hinit).prodMk (measurable_pi_apply _))

private lemma frobeniusNorm_randomMatFin_sq_le (J B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) :
    frobeniusNorm (randomMatFin J B₀ k v - J) ^ 2 ≤ frobeniusNorm (B₀ - J) ^ 2 := by
  induction k with
  | zero => simp [randomMatFin]
  | succ k ih =>
    simp only [randomMatFin]; exact (frobeniusNorm_aaaUpdate_sub_sq_le _ J _).trans (ih _)

private lemma measurePreserving_restrictFin (n k : ℕ) :
    MeasurePreserving (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ ω i.1)
      (Measure.infinitePi fun _ : ℕ ↦ gaussDirMeasure n) (gaussFinMeasure n k) := by
  let e : Fin k ≃ (Finset.range k : Set ℕ) :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have h1 : MeasurePreserving (Finset.range k).restrict
      (Measure.infinitePi fun _ : ℕ ↦ gaussDirMeasure n)
      (Measure.pi fun _ : (Finset.range k : Set ℕ) ↦ gaussDirMeasure n) :=
    ⟨Finset.measurable_restrict _,
      Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ gaussDirMeasure n) (I := Finset.range k)⟩
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft
        (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin n)) e.symm)
      (Measure.pi fun _ : (Finset.range k : Set ℕ) ↦ gaussDirMeasure n)
      (gaussFinMeasure n k) :=
    measurePreserving_piCongrLeft (fun _ : Fin k ↦ gaussDirMeasure n) e.symm
  exact h2.comp h1

private noncomputable def snocMeasEquiv (n k : ℕ) :
    (Fin (k + 1) → EuclideanSpace ℝ (Fin n)) ≃ᵐ
      (Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin n))
    (Fin.last k)).trans MeasurableEquiv.prodComm

private lemma snocMeasEquiv_apply (n k : ℕ) (v : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) :
    snocMeasEquiv n k v = (Fin.init v, v (Fin.last k)) := by
  apply Prod.ext
  · ext i j; simp [snocMeasEquiv, MeasurableEquiv.trans_apply, Fin.init]; rfl
  · rfl

private lemma measurePreserving_snocFin (n k : ℕ) :
    MeasurePreserving (snocMeasEquiv n k) (gaussFinMeasure n (k + 1))
      ((gaussFinMeasure n k).prod (gaussDirMeasure n)) :=
  (Measure.measurePreserving_swap).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ gaussDirMeasure n) (Fin.last k))

private def goodRandomPrefix (J B₀ : Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → (Fin k → EuclideanSpace ℝ (Fin n)) → Prop
  | 0, _ => True
  | k + 1, v =>
    goodRandomPrefix J B₀ k (Fin.init v) ∧
      (randomMatFin J B₀ k (Fin.init v) = J ∨
        (randomMatFin J B₀ k (Fin.init v) - J) *ᵥ (v (Fin.last k)).ofLp ≠ 0)

private lemma measurableSet_goodRandomPrefix (J B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    MeasurableSet {v : Fin k → EuclideanSpace ℝ (Fin n) | goodRandomPrefix J B₀ k v} := by
  induction k with
  | zero => simp [goodRandomPrefix]
  | succ k ih =>
    have hinit : Measurable (fun v : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦ Fin.init v) := by
      rw [measurable_pi_iff]; intro _; exact measurable_pi_apply _
    have hB := (measurable_randomMatFin J B₀ k).comp hinit
    exact (ih.preimage hinit).inter
      ((isClosed_singleton.measurableSet.preimage hB).union
        (measurableSet_mulVec_sub_eq_zero hB J (measurable_pi_apply _)).compl)

private lemma goodRandomPrefix_finrank_le (J B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) (hg : goodRandomPrefix J B₀ k v) (hk : k ≤ n) :
    k ≤ Module.finrank ℝ (LinearMap.ker (randomMatFin J B₀ k v - J).toEuclideanLin) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rcases hg with ⟨hg_prev, hor⟩
    have hk_prev := ih (Fin.init v) hg_prev (Nat.le_of_succ_le hk)
    change k + 1 ≤ Module.finrank ℝ
      (LinearMap.ker (aaaUpdate (randomMatFin J B₀ k (Fin.init v)) J (v (Fin.last k)) -
        J).toEuclideanLin)
    set B := randomMatFin J B₀ k (Fin.init v)
    set s := v (Fin.last k)
    rcases hor with hBJ | hs
    · have hupd : aaaUpdate B J s = J := by
        rw [hBJ, aaaUpdate_def, ite_eq_right (by simp)]
      have htop : LinearMap.ker (0 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin = ⊤ := by ext x; simp
      rw [hupd, sub_self, htop, finrank_top, finrank_euclideanSpace_fin]; exact hk
    · have hlt_sub : LinearMap.ker (B - J).toEuclideanLin <
          LinearMap.ker (aaaUpdate B J s - J).toEuclideanLin := by
        rw [lt_iff_le_and_ne]
        refine ⟨aaa_ker_mono B J s, fun heq ↦ hs ?_⟩
        have hmem : s ∈ LinearMap.ker (aaaUpdate B J s - J).toEuclideanLin := by
          rw [LinearMap.mem_ker, Matrix.toLpLin_apply]; ext i
          exact congrFun (aaa_null_space B J s) i
        rw [← heq, LinearMap.mem_ker, Matrix.toLpLin_apply] at hmem
        exact congrArg WithLp.ofLp hmem
      exact Nat.succ_le_of_lt
        (lt_of_le_of_lt hk_prev (Submodule.finrank_lt_finrank_of_lt hlt_sub))

private lemma goodRandomPrefix_ae (J B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∀ᵐ v ∂gaussFinMeasure n k, goodRandomPrefix J B₀ k v := by
  induction k with
  | zero => exact ae_of_all _ fun _ ↦ trivial
  | succ k ih =>
    have hmp := measurePreserving_snocFin n k
    let badPair : Set ((Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n)) :=
      {p | ¬ (randomMatFin J B₀ k p.1 = J ∨ (randomMatFin J B₀ k p.1 - J) *ᵥ p.2.ofLp ≠ 0)}
    have hB : Measurable (fun p : (Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
        randomMatFin J B₀ k p.1) := (measurable_randomMatFin J B₀ k).comp measurable_fst
    have hbad_meas : MeasurableSet badPair :=
      ((isClosed_singleton.measurableSet.preimage hB).union
        (measurableSet_mulVec_sub_eq_zero hB J measurable_snd).compl).compl
    have hbad_null : ((gaussFinMeasure n k).prod (gaussDirMeasure n)) badPair = 0 := by
      rw [Measure.prod_apply hbad_meas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hbad_meas)).mpr ?_
      filter_upwards with v_prev
      by_cases hBJ : randomMatFin J B₀ k v_prev = J
      · have hempty : Prod.mk v_prev ⁻¹' badPair = ∅ := by ext s; simp [badPair, hBJ]
        simp [hempty]
      · have hae_s := gaussDirMeasure_ne_zero_ae (sub_ne_zero.mpr hBJ)
        rw [ae_iff] at hae_s
        refine measure_mono_null (fun s hs ↦ ?_) hae_s
        simp only [Set.mem_preimage, badPair, Set.mem_ofPred_eq, not_or, not_not] at hs
        simp [hs.2]
    have hae_pair : ∀ᵐ p ∂((gaussFinMeasure n k).prod (gaussDirMeasure n)),
        goodRandomPrefix J B₀ k p.1 ∧
          (randomMatFin J B₀ k p.1 = J ∨ (randomMatFin J B₀ k p.1 - J) *ᵥ p.2.ofLp ≠ 0) := by
      have hf2 : ∀ᵐ p ∂((gaussFinMeasure n k).prod (gaussDirMeasure n)), p ∉ badPair :=
        ae_iff.mpr (by simpa using hbad_null)
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ih, hf2] with p hp1 hp2
      exact ⟨hp1, not_not.mp hp2⟩
    have hm_set : MeasurableSet {p : (Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) |
        goodRandomPrefix J B₀ k p.1 ∧
          (randomMatFin J B₀ k p.1 = J ∨ (randomMatFin J B₀ k p.1 - J) *ᵥ p.2.ofLp ≠ 0)} := by
      convert ((measurableSet_goodRandomPrefix J B₀ k).preimage measurable_fst).inter
        hbad_meas.compl using 1
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_ofPred_eq, badPair, not_not]
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hm_set] at hae_pair
    filter_upwards [hae_pair] with v hv
    simpa only [snocMeasEquiv_apply, goodRandomPrefix] using hv

private lemma random_fin_expected_decay (J B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∫ v, frobeniusNorm (randomMatFin J B₀ k v - J) ^ 2 ∂gaussFinMeasure n k ≤
      max (1 - (k : ℝ) / (n : ℝ)) 0 * frobeniusNorm (B₀ - J) ^ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have hB0J : B₀ = J := Subsingleton.elim B₀ J
    have h0 : ∀ v : Fin k → EuclideanSpace ℝ (Fin 0),
        frobeniusNorm (randomMatFin J J k v - J) ^ 2 = 0 := fun v ↦ by
      rw [Subsingleton.elim (randomMatFin J J k v) J, sub_self, frobeniusNorm_zero]; norm_num
    simp [hB0J, h0]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  induction k with
  | zero => simp [randomMatFin]
  | succ k ih =>
    have hmp := measurePreserving_snocFin n k
    have hint_k : Integrable (fun v_prev : Fin k → EuclideanSpace ℝ (Fin n) ↦
        frobeniusNorm (randomMatFin J B₀ k v_prev - J) ^ 2) (gaussFinMeasure n k) :=
      integrable_of_nonneg_le_const
        (measurable_frobeniusNorm_sub_sq (measurable_randomMatFin J B₀ k) J)
        (fun _ ↦ sq_nonneg _) (frobeniusNorm_randomMatFin_sq_le J B₀ k)
    by_cases hk : k < n
    · have hmeas_pair : Measurable
          (fun p : (Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            frobeniusNorm (aaaUpdate (randomMatFin J B₀ k p.1) J p.2 - J) ^ 2) :=
        measurable_frobeniusNorm_sub_sq ((measurable_aaaUpdate_snd J).comp
          (((measurable_randomMatFin J B₀ k).comp measurable_fst).prodMk measurable_snd)) J
      have hint_prod : Integrable
          (fun p : (Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
            frobeniusNorm (aaaUpdate (randomMatFin J B₀ k p.1) J p.2 - J) ^ 2)
          ((gaussFinMeasure n k).prod (gaussDirMeasure n)) :=
        integrable_of_nonneg_le_const hmeas_pair (fun _ ↦ sq_nonneg _) fun p ↦
          (frobeniusNorm_aaaUpdate_sub_sq_le _ J _).trans
            (frobeniusNorm_randomMatFin_sq_le J B₀ k p.1)
      have hfubini : ∫ v, frobeniusNorm (randomMatFin J B₀ (k + 1) v - J) ^ 2
            ∂gaussFinMeasure n (k + 1) =
          ∫ v_prev, (∫ s, frobeniusNorm (aaaUpdate (randomMatFin J B₀ k v_prev) J s - J) ^ 2
            ∂gaussDirMeasure n) ∂gaussFinMeasure n k := by
        have hcomp : (fun v : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦
            frobeniusNorm (randomMatFin J B₀ (k + 1) v - J) ^ 2) =
            (fun p : (Fin k → EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦
              frobeniusNorm (aaaUpdate (randomMatFin J B₀ k p.1) J p.2 - J) ^ 2) ∘
              snocMeasEquiv n k := by ext v; simp [randomMatFin, snocMeasEquiv_apply]
        rw [hcomp]
        exact (measurePreserving_integral_comp hmp hmeas_pair).trans (integral_prod _ hint_prod)
      have hae_step : ∀ᵐ v_prev ∂gaussFinMeasure n k,
          ∫ s, frobeniusNorm (aaaUpdate (randomMatFin J B₀ k v_prev) J s - J) ^ 2
            ∂gaussDirMeasure n ≤
            (1 - 1 / ((n : ℝ) - (k : ℝ))) * frobeniusNorm (randomMatFin J B₀ k v_prev - J) ^ 2 := by
        filter_upwards [goodRandomPrefix_ae J B₀ k] with v_prev hg
        exact single_step_gaussian_decay hk
          (goodRandomPrefix_finrank_le J B₀ k v_prev hg (le_of_lt hk))
      have hexp_step : ∫ v, frobeniusNorm (randomMatFin J B₀ (k + 1) v - J) ^ 2
            ∂gaussFinMeasure n (k + 1) ≤
          (1 - 1 / ((n : ℝ) - (k : ℝ))) *
            ∫ v_prev, frobeniusNorm (randomMatFin J B₀ k v_prev - J) ^ 2 ∂gaussFinMeasure n k := by
        rw [hfubini, ← integral_const_mul]
        exact integral_mono_ae hint_prod.integral_prod_left (hint_k.const_mul _) hae_step
      exact decay_step_factor hk hexp_step ih
    · have hk_ge : n ≤ k := Nat.not_lt.mp hk
      have hmax0 : max (1 - (k : ℝ) / (n : ℝ)) 0 = 0 :=
        max_eq_right (by have : 1 ≤ (k : ℝ) / (n : ℝ) :=
          (one_le_div hn_pos).mpr (Nat.cast_le.mpr hk_ge); linarith)
      have hmax1 : max (1 - ((k + 1 : ℕ) : ℝ) / (n : ℝ)) 0 = 0 :=
        max_eq_right (by have : 1 ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) :=
          (one_le_div hn_pos).mpr (Nat.cast_le.mpr (Nat.le_succ_of_le hk_ge)); linarith)
      rw [hmax0, zero_mul] at ih; rw [hmax1, zero_mul]
      have hint_k1 : Integrable (fun v : Fin (k + 1) → EuclideanSpace ℝ (Fin n) ↦
          frobeniusNorm (randomMatFin J B₀ (k + 1) v - J) ^ 2) (gaussFinMeasure n (k + 1)) :=
        integrable_of_nonneg_le_const
          (measurable_frobeniusNorm_sub_sq (measurable_randomMatFin J B₀ (k + 1)) J)
          (fun _ ↦ sq_nonneg _) (frobeniusNorm_randomMatFin_sq_le J B₀ (k + 1))
      have hmp_init : MeasurePreserving
          (Prod.fst ∘ snocMeasEquiv n k) (gaussFinMeasure n (k + 1)) (gaussFinMeasure n k) :=
        measurePreserving_fst.comp hmp
      have hmono : ∫ v, frobeniusNorm (randomMatFin J B₀ (k + 1) v - J) ^ 2
            ∂gaussFinMeasure n (k + 1) ≤
          ∫ v, frobeniusNorm (randomMatFin J B₀ k ((Prod.fst ∘ snocMeasEquiv n k) v) - J) ^ 2
            ∂gaussFinMeasure n (k + 1) :=
        integral_mono hint_k1 (hmp_init.integrable_comp_of_integrable hint_k) fun v ↦ by
          simp only [Function.comp_apply, snocMeasEquiv_apply, randomMatFin]
          exact frobeniusNorm_aaaUpdate_sub_sq_le _ J _
      have heq_init := measurePreserving_integral_comp hmp_init
        (measurable_frobeniusNorm_sub_sq (measurable_randomMatFin J B₀ k) J)
      linarith

/-- **Theorem 4.3, Random expectation (`\label{thm:main2}`, `\label{eq:sup_decay}`)**:
For i.i.d. standard Gaussian directions `s_k ~ N(0, I_n)`,
`E[‖B_k - J‖_F²] ≤ (1 - k/n)_+ ‖B_0 - J‖_F²` for all `k`. -/
theorem random_linear_expected_frobenius_decay_of_eq
    {μ : Measure (ℕ → EuclideanSpace ℝ (Fin n))}
    (hμ : μ = Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (J : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∫ ω, frobeniusNorm ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω k).2 - J) ^ 2 ∂μ ≤
      max (1 - (k : ℝ) / (n : ℝ)) 0 * frobeniusNorm (B₀ - J) ^ 2 := by
  subst hμ
  change ∫ ω, frobeniusNorm ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω k).2 - J) ^ 2
    ∂(Measure.infinitePi fun _ : ℕ ↦ gaussDirMeasure n) ≤ _
  have hmp := measurePreserving_restrictFin n k
  have heq : (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦
      frobeniusNorm ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω k).2 - J) ^ 2) =
      (fun v : Fin k → EuclideanSpace ℝ (Fin n) ↦
        frobeniusNorm (randomMatFin J B₀ k v - J) ^ 2) ∘
        (fun ω : ℕ → EuclideanSpace ℝ (Fin n) ↦ fun i : Fin k ↦ ω i.1) := by
    ext ω; simp [randomAAAIter_eq_randomStateFin, randomStateFin_snd]
  rw [heq]
  exact (measurePreserving_integral_comp hmp
    (measurable_frobeniusNorm_sub_sq (measurable_randomMatFin J B₀ k) J)).trans_le
    (random_fin_expected_decay J B₀ k)

/-- **Theorem 4.3, Random almost-sure $n$-step termination (`\label{thm:main2}`)**:
For i.i.d. standard Gaussian directions `s_k ~ N(0, I_n)`, almost surely the first index
`kStar` with `(B_{kStar} - J) s_{kStar} = 0` satisfies `kStar ≤ n`, `B_{kStar} = J`, and
`F(x_{kStar + 1}) = 0` for `F(x) = J x - b` with `J` invertible. -/
theorem random_linear_ae_termination_of_eq
    {μ : Measure (ℕ → EuclideanSpace ℝ (Fin n))}
    (hμ : μ = Measure.infinitePi fun _ : ℕ ↦ stdGaussian (EuclideanSpace ℝ (Fin n)))
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (hF : ∀ x, F x = WithLp.toLp 2 (J *ᵥ x.ofLp - b.ofLp)) (hJ : IsUnit J)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ᵐ ω ∂μ, ∃ kStar ≤ n,
      (∀ m < kStar, ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω m).2 - J) *ᵥ (ω m).ofLp ≠ 0) ∧
        ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω kStar).2 - J) *ᵥ (ω kStar).ofLp = 0 ∧
        (randomAAAIter F (fun _ ↦ J) x₀ B₀ ω kStar).2 = J ∧
        F (randomAAAIter F (fun _ ↦ J) x₀ B₀ ω (kStar + 1)).1 = 0 := by
  subst hμ
  let μ_inf := Measure.infinitePi fun _ : ℕ ↦ gaussDirMeasure n
  change ∀ᵐ ω ∂μ_inf, _
  have hae_n : ∀ᵐ ω ∂μ_inf, (randomAAAIter F (fun _ ↦ J) x₀ B₀ ω n).2 = J := by
    have hmp := measurePreserving_restrictFin n n
    have hae_fin : ∀ᵐ v ∂gaussFinMeasure n n, randomMatFin J B₀ n v = J := by
      filter_upwards [goodRandomPrefix_ae J B₀ n] with v hg
      have hfin := goodRandomPrefix_finrank_le J B₀ n v hg (le_refl n)
      have hle :
          Module.finrank ℝ (LinearMap.ker (randomMatFin J B₀ n v - J).toEuclideanLin) ≤ n := by
        simpa [finrank_euclideanSpace_fin] using
          Submodule.finrank_le (LinearMap.ker (randomMatFin J B₀ n v - J).toEuclideanLin)
      have htop : LinearMap.ker (randomMatFin J B₀ n v - J).toEuclideanLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by rw [finrank_euclideanSpace_fin]; exact le_antisymm hle hfin)
      apply sub_eq_zero.mp; ext i j
      have hmem : WithLp.toLp 2 (Pi.single j 1) ∈
          LinearMap.ker (randomMatFin J B₀ n v - J).toEuclideanLin := by rw [htop]; trivial
      rw [LinearMap.mem_ker, Matrix.toLpLin_apply] at hmem
      simpa [Matrix.mulVec_single] using congrFun (congrArg WithLp.ofLp hmem) i
    have hmeas_n :
        MeasurableSet {v : Fin n → EuclideanSpace ℝ (Fin n) | randomMatFin J B₀ n v = J} :=
      isClosed_singleton.measurableSet.preimage (measurable_randomMatFin J B₀ n)
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable hmeas_n] at hae_fin
    filter_upwards [hae_fin] with ω hω
    simpa [randomAAAIter_eq_randomStateFin, randomStateFin_snd] using hω
  have hae_step : ∀ m : ℕ, ∀ᵐ ω ∂μ_inf,
      ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω m).2 - J) *ᵥ (ω m).ofLp = 0 →
        (randomAAAIter F (fun _ ↦ J) x₀ B₀ ω m).2 = J := by
    intro m
    have hmp := measurePreserving_restrictFin n (m + 1)
    have hae_fin := goodRandomPrefix_ae J B₀ (m + 1)
    rw [← hmp.map_eq, ae_map_iff hmp.measurable.aemeasurable
      (measurableSet_goodRandomPrefix J B₀ (m + 1))] at hae_fin
    filter_upwards [hae_fin] with ω hω hzero
    rcases hω.2 with hBJ | hne
    · simpa [randomAAAIter_eq_randomStateFin, randomStateFin_snd, Fin.init_def] using hBJ
    · exfalso; apply hne
      simpa [randomAAAIter_eq_randomStateFin, randomStateFin_snd, Fin.init_def] using hzero
  have hae_all_m : ∀ᵐ ω ∂μ_inf, ∀ m ∈ Finset.range (n + 1),
      ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω m).2 - J) *ᵥ (ω m).ofLp = 0 →
        (randomAAAIter F (fun _ ↦ J) x₀ B₀ ω m).2 = J :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun m _ ↦ hae_step m
  filter_upwards [hae_n, hae_all_m] with ω hBn hall_m
  classical
  have hex : ∃ k ≤ n, ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω k).2 - J) *ᵥ (ω k).ofLp = 0 :=
    ⟨n, le_refl n, by simp [hBn]⟩
  let kStar := Nat.find hex
  have hkStar_spec := Nat.find_spec hex
  have hkStar_min : ∀ m < kStar,
      ((randomAAAIter F (fun _ ↦ J) x₀ B₀ ω m).2 - J) *ᵥ (ω m).ofLp ≠ 0 := by
    intro m hm hzero
    exact Nat.find_min hex hm ⟨(lt_of_lt_of_le hm hkStar_spec.1).le, hzero⟩
  have hBkStar : (randomAAAIter F (fun _ ↦ J) x₀ B₀ ω kStar).2 = J :=
    hall_m kStar (Finset.mem_range.mpr (Nat.lt_succ_of_le hkStar_spec.1)) hkStar_spec.2
  refine ⟨kStar, hkStar_spec.1, hkStar_min, hkStar_spec.2, hBkStar, ?_⟩
  rw [randomAAAIter_succ, randomAAAStep_def, hBkStar, hF, hF]
  exact linear_resid_eq_zero_of_eq_J hJ

end RandomLinear

end Papers.arxiv_2403_16734
