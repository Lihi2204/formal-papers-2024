module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ravi Dwivedi, Vivek Sahai, "On the discrete analogues of Appell function $F_2$",
arXiv:2401.06501 (arXiv:2401.06501v1), https://arxiv.org/abs/2401.06501.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_06501.Operators

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Papers.arxiv_2401_06501.BranchHelpers

/-!
# Terminating Polynomial-Parameter Difference Recursions for `ℱ₂⁽¹⁾`

Arbitrary-`(t₁, t₂ : ℂ)` polynomial-branch companions to `DifferenceRecursionsFirst.lean`, proving
all 10 first-order `(Θ_{t₁}, Θ_{t₂})` difference relations on both polynomial truncation families
(`*_of_neg_nat_a` and `*_of_neg_nat_b`) and all 45 combined second-order difference recursions on
`a = -((L + 1 : ℕ) : ℂ)` (`*_of_neg_nat_a`) for `ℱ₂⁽¹⁾` (`arXiv:2401.06501v1`), proved under
standard Lean axioms (the 45 combined recursions on `b₁ = -(M + 1), b₂ = -(N + 1)` appear in
`DifferenceRecursionsFirstCombinedBranches.lean`):

1. `a = -((L + 1 : ℕ) : ℂ)` (`*_of_neg_nat_a`) with arbitrary `b₁, b₂, c₁, c₂, t₁, t₂, x, y : ℂ`
   and `hk₁ : 1 ≤ k₁`, `hk₂ : 1 ≤ k₂`.
2. `b₁ = -((M + 1 : ℕ) : ℂ)` and `b₂ = -((N + 1 : ℕ) : ℂ)` (`*_of_neg_nat_b`) with arbitrary
   `a, c₁, c₂, t₁, t₂, x, y : ℂ` and `hk₁ : 1 ≤ k₁`, `hk₂ : 1 ≤ k₂`.

## Main declarations

- **First-order `(Θ_{t₁}, Θ_{t₂})` relations**:
  `discreteAppellF2₁_theta_rel_{a,b₁,b₂,c₁,c₂}_{add,sub}_of_neg_nat_{a,b}`.
- **Combined `(Θ_{t₁}, Θ_{t₂})` recursions (`*_of_neg_nat_a`)**:
  all 45 pairwise recursions `discreteAppellF2₁_theta_rec_*_of_neg_nat_a`.

## Source correspondence

- Section 5, `main.tex` lines 536–548: 10 first-order `(Θ_{t₁}, Θ_{t₂})` difference relations.
- Section 5, `main.tex` lines 549–613: 45 combined `(Θ_{t₁}, Θ_{t₂})` difference recursions.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Section 1: Box-Polynomial Difference Operator Framework -/

private lemma poch_add_mul_left (c : ℂ) (n : ℕ) :
    c * (ascPochhammer ℂ n).eval (c + 1) = (c + n) * (ascPochhammer ℂ n).eval c := by
  rw [← ascPochhammer_eval_succ_left, ascPochhammer_succ_eval, mul_comm]

private lemma poch_div_sub_one {c : ℂ} (hc : ∀ n : ℕ, c - 1 + (n : ℂ) ≠ 0) (n : ℕ) :
    (c - 1) / (ascPochhammer ℂ n).eval (c - 1) = (c - 1 + n) / (ascPochhammer ℂ n).eval c := by
  rcases n with _ | n'
  · simp
  · have hc0 : c - 1 ≠ 0 := by simpa using hc 0
    have hc' : ∀ j : ℕ, c + (j : ℂ) ≠ 0 :=
      fun j h ↦ hc (j + 1) (by push_cast; linear_combination h)
    have hpm : (ascPochhammer ℂ n').eval c ≠ 0 := ascPochhammer_eval_ne_zero hc' n'
    rw [ascPochhammer_eval_succ_left (c - 1) n', sub_add_cancel, ascPochhammer_succ_eval]
    push_cast; field_simp [hc0, hc' n', hpm]; ring

private def baseCoeff (a b₁ b₂ c₁ c₂ x y : ℂ) (m n : ℕ) : ℂ :=
  ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂) /
    ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n

private def fallFact (r : ℕ) (u : ℂ) : ℂ := (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (-u)

private def boxSumF2₁ (k₁ k₂ M N : ℕ) (w : ℕ → ℕ → ℂ) (u₁ u₂ : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
    w m n * fallFact (m * k₁) u₁ * fallFact (n * k₂) u₂

private def HasBoxSupp (M N : ℕ) (a b₁ b₂ c₁ c₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) : Prop :=
  ∀ u₁ u₂ : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y p = 0

private lemma hasBoxSupp_neg_nat_a {K L : ℕ} (hKL : K ≤ L) (b₁ b₂ c₁ c₂ : ℂ) (k₁ k₂ : ℕ)
    (x y : ℂ) : HasBoxSupp L L (-(K : ℂ)) b₁ b₂ c₁ c₂ k₁ k₂ x y := by
  intro u₁ u₂ p hp
  have hlt : K < p.1 + p.2 := by omega
  have hz : (ascPochhammer ℂ (p.1 + p.2)).eval (-(K : ℂ)) = 0 := by
    rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨K, hlt, by simp⟩
  simp [discreteAppellF2₁Term_def, hz]

private lemma hasBoxSupp_neg_nat_a_shift (L : ℕ) (b₁ b₂ c₁ c₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    HasBoxSupp (L + 2) (L + 2) (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ k₁ k₂ x y ∧
      HasBoxSupp (L + 2) (L + 2) (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ k₁ k₂ x y ∧
      HasBoxSupp (L + 2) (L + 2) (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ k₁ k₂ x y := by
  refine ⟨hasBoxSupp_neg_nat_a (by omega) b₁ b₂ c₁ c₂ k₁ k₂ x y, ?_, ?_⟩
  · rw [show -((L + 1 : ℕ) : ℂ) + 1 = -(L : ℂ) by push_cast; ring]
    exact hasBoxSupp_neg_nat_a (by omega) b₁ b₂ c₁ c₂ k₁ k₂ x y
  · rw [show -((L + 1 : ℕ) : ℂ) - 1 = -((L + 2 : ℕ) : ℂ) by push_cast; ring]
    exact hasBoxSupp_neg_nat_a le_rfl b₁ b₂ c₁ c₂ k₁ k₂ x y

private lemma hasBoxSupp_neg_nat_b {K₁ K₂ M N : ℕ} (hKM : K₁ ≤ M) (hKN : K₂ ≤ N)
    (a c₁ c₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    HasBoxSupp M N a (-(K₁ : ℂ)) (-(K₂ : ℂ)) c₁ c₂ k₁ k₂ x y := by
  intro u₁ u₂ p hp
  rcases hp with hm | hn
  · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ a K₁ (-(K₂ : ℂ)) c₁ c₂ u₁ u₂ k₁ k₂ x y
      (lt_of_le_of_lt hKM hm)
  · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₂ a (-(K₁ : ℂ)) K₂ c₁ c₂ u₁ u₂ k₁ k₂ x y
      (lt_of_le_of_lt hKN hn)

private lemma hasBoxSupp_neg_nat_b_shift (a : ℂ) (M N : ℕ) (c₁ c₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    HasBoxSupp (M + 2) (N + 2) a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ k₁ k₂ x y ∧
      HasBoxSupp (M + 2) (N + 2) a (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ k₁ k₂ x y ∧
      HasBoxSupp (M + 2) (N + 2) a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ k₁ k₂ x y ∧
      HasBoxSupp (M + 2) (N + 2) a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1)
        c₁ c₂ k₁ k₂ x y ∧
      HasBoxSupp (M + 2) (N + 2) a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1)
        c₁ c₂ k₁ k₂ x y := by
  refine ⟨hasBoxSupp_neg_nat_b (by omega) (by omega) a c₁ c₂ k₁ k₂ x y, ?_, ?_, ?_, ?_⟩
  · rw [show -((M + 1 : ℕ) : ℂ) + 1 = -(M : ℂ) by push_cast; ring]
    exact hasBoxSupp_neg_nat_b (by omega) (by omega) a c₁ c₂ k₁ k₂ x y
  · rw [show -((M + 1 : ℕ) : ℂ) - 1 = -((M + 2 : ℕ) : ℂ) by push_cast; ring]
    exact hasBoxSupp_neg_nat_b le_rfl (by omega) a c₁ c₂ k₁ k₂ x y
  · rw [show -((N + 1 : ℕ) : ℂ) + 1 = -(N : ℂ) by push_cast; ring]
    exact hasBoxSupp_neg_nat_b (by omega) (by omega) a c₁ c₂ k₁ k₂ x y
  · rw [show -((N + 1 : ℕ) : ℂ) - 1 = -((N + 2 : ℕ) : ℂ) by push_cast; ring]
    exact hasBoxSupp_neg_nat_b (by omega) le_rfl a c₁ c₂ k₁ k₂ x y

private lemma f21_eq_boxSumF2₁_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ}
    (hsupp : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y) :
    (fun u₁ u₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) =
      boxSumF2₁ k₁ k₂ M N (baseCoeff a b₁ b₂ c₁ c₂ x y) := by
  ext u₁ u₂
  rw [discreteAppellF2₁_eq_sum_of_box a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ M N x y (hsupp u₁ u₂), boxSumF2₁]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteAppellF2₁Term_def, baseCoeff, fallFact]; ring

private def dLinOp (α β γ : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) (u₁ u₂ : ℂ) : ℂ :=
  α * G u₁ u₂ + β * (1 / (k₁ : ℂ)) * DiscreteDiff.discreteTheta (fun v₁ ↦ G v₁ u₂) u₁ +
    γ * (1 / (k₂ : ℂ)) * DiscreteDiff.discreteTheta (fun v₂ ↦ G u₁ v₂) u₂

private lemma discreteTheta_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (t : ℂ) :
    DiscreteDiff.discreteTheta (fun u ↦ ∑ i ∈ s, f i u) t =
      ∑ i ∈ s, DiscreteDiff.discreteTheta (f i) t := by
  have hfun : (fun u ↦ ∑ i ∈ s, f i u) = ∑ i ∈ s, f i := by ext u; simp
  rw [hfun]
  simpa only [Finset.sum_apply] using congrFun (DiscreteDiff.discreteTheta_finset_sum s f) t

private lemma dLinOp_const_mul (α β γ c : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) (u₁ u₂ : ℂ) :
    dLinOp α β γ k₁ k₂ (fun v₁ v₂ ↦ c * G v₁ v₂) u₁ u₂ = c * dLinOp α β γ k₁ k₂ G u₁ u₂ := by
  simp only [dLinOp, DiscreteDiff.discreteTheta_const_mul]; ring

private lemma dLinOp_boxSumF2₁ (α β γ : ℂ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (M N : ℕ)
    (w : ℕ → ℕ → ℂ) (u₁ u₂ : ℂ) :
    dLinOp α β γ k₁ k₂ (boxSumF2₁ k₁ k₂ M N w) u₁ u₂ =
      boxSumF2₁ k₁ k₂ M N (fun m n ↦ (α + β * m + γ * n) * w m n) u₁ u₂ := by
  have hk₁C : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk₁)
  have hk₂C : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk₂)
  have hL : DiscreteDiff.discreteTheta (fun v₁ ↦ boxSumF2₁ k₁ k₂ M N w v₁ u₂) u₁ =
      boxSumF2₁ k₁ k₂ M N (fun m n ↦ ((m * k₁ : ℕ) : ℂ) * w m n) u₁ u₂ := by
    simp only [boxSumF2₁, discreteTheta_sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hf : (fun v₁ ↦ w m n * fallFact (m * k₁) v₁ * fallFact (n * k₂) u₂) = fun v₁ ↦
        (w m n * fallFact (n * k₂) u₂) *
          ((-1 : ℂ) ^ (m * k₁) * (ascPochhammer ℂ (m * k₁)).eval (-v₁)) := by
      ext v₁; simp only [fallFact]; ring
    rw [hf, DiscreteDiff.discreteTheta_const_mul]; dsimp only
    rw [DiscreteDiff.discreteTheta_neg_one_pow_ascPochhammer]; simp only [fallFact]; ring
  have hR : DiscreteDiff.discreteTheta (fun v₂ ↦ boxSumF2₁ k₁ k₂ M N w u₁ v₂) u₂ =
      boxSumF2₁ k₁ k₂ M N (fun m n ↦ ((n * k₂ : ℕ) : ℂ) * w m n) u₁ u₂ := by
    simp only [boxSumF2₁, discreteTheta_sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hf : (fun v₂ ↦ w m n * fallFact (m * k₁) u₁ * fallFact (n * k₂) v₂) = fun v₂ ↦
        (w m n * fallFact (m * k₁) u₁) *
          ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-v₂)) := by
      ext v₂; simp only [fallFact]
    rw [hf, DiscreteDiff.discreteTheta_const_mul]; dsimp only
    rw [DiscreteDiff.discreteTheta_neg_one_pow_ascPochhammer]; simp only [fallFact]; ring
  rw [dLinOp, hL, hR]
  simp only [boxSumF2₁, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  field_simp [hk₁C, hk₂C]; push_cast; ring

private lemma f21_dLinOp_comm_of_box (α₁ β₁ γ₁ α₂ β₂ γ₂ : ℂ)
    {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hsupp : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y) (t₁ t₂ : ℂ) :
    dLinOp α₁ β₁ γ₁ k₁ k₂ (dLinOp α₂ β₂ γ₂ k₁ k₂
        (fun p q ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ p q k₁ k₂ x y)) t₁ t₂ =
      dLinOp α₂ β₂ γ₂ k₁ k₂ (dLinOp α₁ β₁ γ₁ k₁ k₂
        (fun p q ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ p q k₁ k₂ x y)) t₁ t₂ := by
  rw [f21_eq_boxSumF2₁_of_box hsupp]
  have hP : ∀ c₁' c₂' c₃',
      dLinOp c₁' c₂' c₃' k₁ k₂ (boxSumF2₁ k₁ k₂ M N (baseCoeff a b₁ b₂ c₁ c₂ x y)) =
        boxSumF2₁ k₁ k₂ M N
          (fun m n ↦ (c₁' + c₂' * m + c₃' * n) * baseCoeff a b₁ b₂ c₁ c₂ x y m n) :=
    fun _ _ _ ↦ funext fun v₁ ↦ funext fun v₂ ↦ dLinOp_boxSumF2₁ _ _ _ hk₁ hk₂ M N _ v₁ v₂
  rw [hP α₂ β₂ γ₂, hP α₁ β₁ γ₁, dLinOp_boxSumF2₁ _ _ _ hk₁ hk₂, dLinOp_boxSumF2₁ _ _ _ hk₁ hk₂]
  simp only [boxSumF2₁]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma f21_mul_eq_dLinOp_of_box (s α β γ : ℂ)
    {a₁ b₁₁ b₂₁ c₁₁ c₂₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hsupp₁ : HasBoxSupp M N a₁ b₁₁ b₂₁ c₁₁ c₂₁ k₁ k₂ x y)
    (hsupp₂ : HasBoxSupp M N a₂ b₁₂ b₂₂ c₁₂ c₂₂ k₁ k₂ x y)
    (h : ∀ m n : ℕ, s * baseCoeff a₁ b₁₁ b₂₁ c₁₁ c₂₁ x y m n =
      (α + β * (m : ℂ) + γ * (n : ℂ)) * baseCoeff a₂ b₁₂ b₂₂ c₁₂ c₂₂ x y m n)
    (t₁ t₂ : ℂ) :
    s * discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ x y =
      dLinOp α β γ k₁ k₂
        (fun u₁ u₂ ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  have hf1 := congrFun (congrFun (f21_eq_boxSumF2₁_of_box hsupp₁) t₁) t₂
  rw [f21_eq_boxSumF2₁_of_box hsupp₂, dLinOp_boxSumF2₁ α β γ hk₁ hk₂ M N, hf1,
    boxSumF2₁, boxSumF2₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show s * (baseCoeff a₁ b₁₁ b₂₁ c₁₁ c₂₁ x y m n * fallFact (m * k₁) t₁ *
      fallFact (n * k₂) t₂) = (s * baseCoeff a₁ b₁₁ b₂₁ c₁₁ c₂₁ x y m n) *
      fallFact (m * k₁) t₁ * fallFact (n * k₂) t₂ by ring, h m n]

private lemma dLinOp_op12 (a : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) :
    discreteShiftTheta₁₂ a k₁ k₂ G = dLinOp a 1 1 k₁ k₂ G := by
  ext u₁ u₂; simp only [discreteShiftTheta₁₂_apply, dLinOp, one_mul]

private lemma dLinOp_op1 (b : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) :
    discreteShiftTheta₁ b k₁ G = dLinOp b 1 0 k₁ k₂ G := by
  ext u₁ u₂; simp only [discreteShiftTheta₁_apply, dLinOp, one_mul, zero_mul, add_zero]

private lemma dLinOp_op2 (b : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) :
    discreteShiftTheta₂ b k₂ G = dLinOp b 0 1 k₁ k₂ G := by
  ext u₁ u₂; simp only [discreteShiftTheta₂_apply, dLinOp, one_mul, zero_mul, add_zero]

private lemma rel_a_add_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (h1 : HasBoxSupp M N (a + 1) b₁ b₂ c₁ c₂ k₁ k₂ x y)
    (h0 : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y) (u₁ u₂ : ℂ) :
    a * discreteAppellF2₁ (a + 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y =
      dLinOp a 1 1 k₁ k₂ (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ :=
  f21_mul_eq_dLinOp_of_box a a 1 1 hk₁ hk₂ h1 h0 (fun m n ↦ by
    simp only [baseCoeff]; have hp := poch_add_mul_left a (m + n); push_cast at hp
    linear_combination ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) *
        (n.factorial : ℂ)) * x ^ m * y ^ n) * hp) u₁ u₂

private lemma rel_a_sub_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (h0 : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y)
    (h1 : HasBoxSupp M N (a - 1) b₁ b₂ c₁ c₂ k₁ k₂ x y) (u₁ u₂ : ℂ) :
    dLinOp (a - 1) 1 1 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (a - 1) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ u₂ =
      (a - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (rel_a_add_box hk₁ hk₂ (by simpa [sub_add_cancel] using h0) h1 u₁ u₂).symm

private lemma rel_b₁_add_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (h1 : HasBoxSupp M N a (b₁ + 1) b₂ c₁ c₂ k₁ k₂ x y)
    (h0 : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y) (u₁ u₂ : ℂ) :
    b₁ * discreteAppellF2₁ a (b₁ + 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y =
      dLinOp b₁ 1 0 k₁ k₂ (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ :=
  f21_mul_eq_dLinOp_of_box b₁ b₁ 1 0 hk₁ hk₂ h1 h0 (fun m n ↦ by
    simp only [baseCoeff]; have hp := poch_add_mul_left b₁ m
    linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ n).eval b₂ /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) *
        (n.factorial : ℂ)) * x ^ m * y ^ n) * hp) u₁ u₂

private lemma rel_b₁_sub_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (h0 : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y)
    (h1 : HasBoxSupp M N a (b₁ - 1) b₂ c₁ c₂ k₁ k₂ x y) (u₁ u₂ : ℂ) :
    dLinOp (b₁ - 1) 1 0 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a (b₁ - 1) b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ u₂ =
      (b₁ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (rel_b₁_add_box hk₁ hk₂ (by simpa [sub_add_cancel] using h0) h1 u₁ u₂).symm

private lemma rel_b₂_add_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (h1 : HasBoxSupp M N a b₁ (b₂ + 1) c₁ c₂ k₁ k₂ x y)
    (h0 : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y) (u₁ u₂ : ℂ) :
    b₂ * discreteAppellF2₁ a b₁ (b₂ + 1) c₁ c₂ u₁ u₂ k₁ k₂ x y =
      dLinOp b₂ 0 1 k₁ k₂ (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ :=
  f21_mul_eq_dLinOp_of_box b₂ b₂ 0 1 hk₁ hk₂ h1 h0 (fun m n ↦ by
    simp only [baseCoeff]; have hp := poch_add_mul_left b₂ n
    linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) *
        (n.factorial : ℂ)) * x ^ m * y ^ n) * hp) u₁ u₂

private lemma rel_b₂_sub_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (h0 : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y)
    (h1 : HasBoxSupp M N a b₁ (b₂ - 1) c₁ c₂ k₁ k₂ x y) (u₁ u₂ : ℂ) :
    dLinOp (b₂ - 1) 0 1 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ (b₂ - 1) c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ u₂ =
      (b₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y := by
  simpa [sub_add_cancel] using
    (rel_b₂_add_box hk₁ hk₂ (by simpa [sub_add_cancel] using h0) h1 u₁ u₂).symm

private lemma rel_c₁_sub_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (h1 : HasBoxSupp M N a b₁ b₂ (c₁ - 1) c₂ k₁ k₂ x y)
    (h0 : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y) (u₁ u₂ : ℂ) :
    (c₁ - 1) * discreteAppellF2₁ a b₁ b₂ (c₁ - 1) c₂ u₁ u₂ k₁ k₂ x y =
      dLinOp (c₁ - 1) 1 0 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ u₂ :=
  f21_mul_eq_dLinOp_of_box (c₁ - 1) (c₁ - 1) 1 0 hk₁ hk₂ h1 h0 (fun m n ↦ by
    simp only [baseCoeff]; have hp := poch_div_sub_one hc₁ m
    linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ / ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) *
        (n.factorial : ℂ)) * x ^ m * y ^ n) * hp) u₁ u₂

private lemma rel_c₁_add_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0)
    (h0 : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y)
    (h1 : HasBoxSupp M N a b₁ b₂ (c₁ + 1) c₂ k₁ k₂ x y) (u₁ u₂ : ℂ) :
    dLinOp c₁ 1 0 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ (c₁ + 1) c₂ v₁ v₂ k₁ k₂ x y) u₁ u₂ =
      c₁ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y := by
  simpa [add_sub_cancel_right] using
    (rel_c₁_sub_box hk₁ hk₂ (fun m ↦ by simpa [add_sub_cancel_right] using hc₁ m)
      (by simpa [add_sub_cancel_right] using h0) h1 u₁ u₂).symm

private lemma rel_c₂_sub_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (h1 : HasBoxSupp M N a b₁ b₂ c₁ (c₂ - 1) k₁ k₂ x y)
    (h0 : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y) (u₁ u₂ : ℂ) :
    (c₂ - 1) * discreteAppellF2₁ a b₁ b₂ c₁ (c₂ - 1) u₁ u₂ k₁ k₂ x y =
      dLinOp (c₂ - 1) 0 1 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ u₂ :=
  f21_mul_eq_dLinOp_of_box (c₂ - 1) (c₂ - 1) 0 1 hk₁ hk₂ h1 h0 (fun m n ↦ by
    simp only [baseCoeff]; have hp := poch_div_sub_one hc₂ n
    linear_combination ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ / ((ascPochhammer ℂ m).eval c₁ * (m.factorial : ℂ) *
        (n.factorial : ℂ)) * x ^ m * y ^ n) * hp) u₁ u₂

private lemma rel_c₂_add_box {a b₁ b₂ c₁ c₂ : ℂ} {k₁ k₂ M N : ℕ} {x y : ℂ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (h0 : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y)
    (h1 : HasBoxSupp M N a b₁ b₂ c₁ (c₂ + 1) k₁ k₂ x y) (u₁ u₂ : ℂ) :
    dLinOp c₂ 0 1 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ (c₂ + 1) v₁ v₂ k₁ k₂ x y) u₁ u₂ =
      c₂ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y := by
  simpa [add_sub_cancel_right] using
    (rel_c₂_sub_box hk₁ hk₂ (fun n ↦ by simpa [add_sub_cancel_right] using hc₂ n)
      (by simpa [add_sub_cancel_right] using h0) h1 u₁ u₂).symm

private lemma theta_combine {k₁ k₂ : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂
    t₁ t₂ x y : ℂ} (α₁ β₁ γ₁ α₂ β₂ γ₂ s₁ s₂ : ℂ)
    (h1 : ∀ u₁ u₂, s₁ * discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u₁ u₂ k₁ k₂ x y =
      dLinOp α₁ β₁ γ₁ k₁ k₂ (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ u₂)
    (h2 : ∀ u₁ u₂, dLinOp α₂ β₂ γ₂ k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ v₁ v₂ k₁ k₂ x y) u₁ u₂ =
      s₂ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) :
    s₁ * s₂ * discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ x y -
      dLinOp α₁ β₁ γ₁ k₁ k₂ (dLinOp α₂ β₂ γ₂ k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ v₁ v₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  have h2' : dLinOp α₂ β₂ γ₂ k₁ k₂
      (fun v₁ v₂ ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ v₁ v₂ k₁ k₂ x y) =
      fun v₁ v₂ ↦ s₂ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y :=
    funext fun u₁ ↦ funext fun u₂ ↦ h2 u₁ u₂
  rw [h2', dLinOp_const_mul, ← h1 t₁ t₂]; ring

private lemma theta_combine_flip {k₁ k₂ M N : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ x y : ℂ} (α₁ β₁ γ₁ α₂ β₂ γ₂ s₁ s₂ : ℂ) (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hsupp₂ : HasBoxSupp M N a₂ b₁₂ b₂₂ c₁₂ c₂₂ k₁ k₂ x y)
    (h1 : ∀ u₁ u₂, s₁ * discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u₁ u₂ k₁ k₂ x y =
      dLinOp α₁ β₁ γ₁ k₁ k₂ (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ u₂)
    (h2 : ∀ u₁ u₂, dLinOp α₂ β₂ γ₂ k₁ k₂
        (fun p q ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ p q k₁ k₂ x y) u₁ u₂ =
      s₂ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) :
    s₁ * s₂ * discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t₁ t₂ k₁ k₂ x y -
      dLinOp α₂ β₂ γ₂ k₁ k₂ (dLinOp α₁ β₁ γ₁ k₁ k₂
        (fun p q ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ p q k₁ k₂ x y)) t₁ t₂ = 0 := by
  rw [f21_dLinOp_comm_of_box α₂ β₂ γ₂ α₁ β₁ γ₁ hk₁ hk₂ hsupp₂ t₁ t₂]
  exact theta_combine α₁ β₁ γ₁ α₂ β₂ γ₂ s₁ s₂ h1 h2

private lemma theta_combine_comm {k₁ k₂ M N : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ x y : ℂ} (α₁ β₁ γ₁ α₂ β₂ γ₂ s₁ s₂ : ℂ) (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hsupp : HasBoxSupp M N a b₁ b₂ c₁ c₂ k₁ k₂ x y)
    (h1 : ∀ u₁ u₂, s₁ * discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u₁ u₂ k₁ k₂ x y =
      dLinOp α₁ β₁ γ₁ k₁ k₂ (fun p q ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ p q k₁ k₂ x y) u₁ u₂)
    (h2 : ∀ u₁ u₂, s₂ * discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u₁ u₂ k₁ k₂ x y =
      dLinOp α₂ β₂ γ₂ k₁ k₂ (fun p q ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ p q k₁ k₂ x y) u₁ u₂) :
    s₁ * dLinOp α₂ β₂ γ₂ k₁ k₂
        (fun p q ↦ discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ p q k₁ k₂ x y) t₁ t₂ -
      s₂ * dLinOp α₁ β₁ γ₁ k₁ k₂
        (fun p q ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ p q k₁ k₂ x y) t₁ t₂ = 0 := by
  have h1' : (fun p q ↦ s₁ * discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ p q k₁ k₂ x y) =
      dLinOp α₁ β₁ γ₁ k₁ k₂ (fun p q ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ p q k₁ k₂ x y) :=
    funext fun u₁ ↦ funext fun u₂ ↦ h1 u₁ u₂
  have h2' : (fun p q ↦ s₂ * discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ p q k₁ k₂ x y) =
      dLinOp α₂ β₂ γ₂ k₁ k₂ (fun p q ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ p q k₁ k₂ x y) :=
    funext fun u₁ ↦ funext fun u₂ ↦ h2 u₁ u₂
  rw [← dLinOp_const_mul, ← dLinOp_const_mul, h1', h2',
    f21_dLinOp_comm_of_box α₂ β₂ γ₂ α₁ β₁ γ₁ hk₁ hk₂ hsupp t₁ t₂, sub_self]

private lemma theta_combine_rev {k₁ k₂ : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂
    t₁ t₂ x y : ℂ} (α₁ β₁ γ₁ α₂ β₂ γ₂ s₁ s₂ : ℂ)
    (h1 : ∀ u₁ u₂, dLinOp α₁ β₁ γ₁ k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ v₁ v₂ k₁ k₂ x y) u₁ u₂ =
      s₁ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y)
    (h2 : ∀ u₁ u₂, dLinOp α₂ β₂ γ₂ k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ v₁ v₂ k₁ k₂ x y) u₁ u₂ =
      s₂ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) :
    s₂ * dLinOp α₁ β₁ γ₁ k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ v₁ v₂ k₁ k₂ x y) t₁ t₂ -
      s₁ * dLinOp α₂ β₂ γ₂ k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ v₁ v₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  rw [h1 t₁ t₂, h2 t₁ t₂]; ring

private lemma theta_combine_swap {k₁ k₂ M N : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ x y : ℂ} (α₁ β₁ γ₁ α₂ β₂ γ₂ s₁ s₂ : ℂ) (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hsupp₁ : HasBoxSupp M N a₁ b₁₁ b₂₁ c₁₁ c₂₁ k₁ k₂ x y)
    (h1 : ∀ u₁ u₂, dLinOp α₁ β₁ γ₁ k₁ k₂
        (fun p q ↦ discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ p q k₁ k₂ x y) u₁ u₂ =
      s₁ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y)
    (h2 : ∀ u₁ u₂, s₂ * discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u₁ u₂ k₁ k₂ x y =
      dLinOp α₂ β₂ γ₂ k₁ k₂ (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ u₂) :
    dLinOp α₁ β₁ γ₁ k₁ k₂ (dLinOp α₂ β₂ γ₂ k₁ k₂
        (fun p q ↦ discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ p q k₁ k₂ x y)) t₁ t₂ -
      s₂ * s₁ * discreteAppellF2₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t₁ t₂ k₁ k₂ x y = 0 := by
  have h1' : dLinOp α₁ β₁ γ₁ k₁ k₂
      (fun p q ↦ discreteAppellF2₁ a₁ b₁₁ b₂₁ c₁₁ c₂₁ p q k₁ k₂ x y) =
      fun v₁ v₂ ↦ s₁ * discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y :=
    funext fun u₁ ↦ funext fun u₂ ↦ h1 u₁ u₂
  rw [f21_dLinOp_comm_of_box α₁ β₁ γ₁ α₂ β₂ γ₂ hk₁ hk₂ hsupp₁ t₁ t₂,
    h1', dLinOp_const_mul, ← h2 t₁ t₂]; ring

/-! ### Section 2: First-Order `(Θ_{t₁}, Θ_{t₂})` Relations for `a = -(L + 1)` -/

/-- First-order relation (1) for `a = -(L + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_a_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ)) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  have hs := hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y
  rw [dLinOp_op12]; exact rel_a_add_box hk₁ hk₂ hs.2.1 hs.1 t₁ t₂

/-- First-order relation (2) for `a = -(L + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_a_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ) - 1) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ =
      (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  have hs := hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y
  rw [dLinOp_op12]; exact rel_a_sub_box hk₁ hk₂ hs.1 hs.2.2 t₁ t₂

/-- First-order relation (3) for `a = -(L + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_b₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    b₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteShiftTheta₁ b₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  rw [dLinOp_op1 _ k₁ k₂]
  exact rel_b₁_add_box hk₁ hk₂ (hasBoxSupp_neg_nat_a_shift L (b₁ + 1) b₂ c₁ c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (4) for `a = -(L + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteShiftTheta₁ (b₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ =
      (b₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  rw [dLinOp_op1 _ k₁ k₂]
  exact rel_b₁_sub_box hk₁ hk₂ (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_a_shift L (b₁ - 1) b₂ c₁ c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (5) for `a = -(L + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    b₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteShiftTheta₂ b₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  rw [dLinOp_op2 _ k₁ k₂]
  exact rel_b₂_add_box hk₁ hk₂ (hasBoxSupp_neg_nat_a_shift L b₁ (b₂ + 1) c₁ c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (6) for `a = -(L + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteShiftTheta₂ (b₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ =
      (b₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  rw [dLinOp_op2 _ k₁ k₂]
  exact rel_b₂_sub_box hk₁ hk₂ (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_a_shift L b₁ (b₂ - 1) c₁ c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (7) for `a = -(L + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    (c₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y =
      discreteShiftTheta₁ (c₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  rw [dLinOp_op1 _ k₁ k₂]
  exact rel_c₁_sub_box hk₁ hk₂ hc₁ (hasBoxSupp_neg_nat_a_shift L b₁ b₂ (c₁ - 1) c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (8) for `a = -(L + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    discreteShiftTheta₁ c₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ =
      c₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  rw [dLinOp_op1 _ k₁ k₂]
  exact rel_c₁_add_box hk₁ hk₂ hc₁ (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ (c₁ + 1) c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (9) for `a = -(L + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    (c₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y =
      discreteShiftTheta₂ (c₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  rw [dLinOp_op2 _ k₁ k₂]
  exact rel_c₂_sub_box hk₁ hk₂ hc₂ (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ (c₂ - 1) k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (10) for `a = -(L + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    discreteShiftTheta₂ c₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y) t₁ t₂ =
      c₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  rw [dLinOp_op2 _ k₁ k₂]
  exact rel_c₂_add_box hk₁ hk₂ hc₂ (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ (c₂ + 1) k₁ k₂ x y).1 t₁ t₂

/-! ### Section 3: First-Order `(Θ_{t₁}, Θ_{t₂})` Relations for `b₁ = -(M + 1), b₂ = -(N + 1)` -/

/-- First-order relation (1) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_a_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    a * discreteAppellF2₁ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteShiftTheta₁₂ a k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
          c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  rw [dLinOp_op12]
  exact rel_a_add_box hk₁ hk₂ (hasBoxSupp_neg_nat_b_shift (a + 1) M N c₁ c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_b_shift a M N c₁ c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (2) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_a_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteShiftTheta₁₂ (a - 1) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
          c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ =
      (a - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  rw [dLinOp_op12]
  exact rel_a_sub_box hk₁ hk₂ (hasBoxSupp_neg_nat_b_shift a M N c₁ c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_b_shift (a - 1) M N c₁ c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (3) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_b₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    -((M + 1 : ℕ) : ℂ) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteShiftTheta₁ (-((M + 1 : ℕ) : ℂ)) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
          c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  have hs := hasBoxSupp_neg_nat_b_shift a M N c₁ c₂ k₁ k₂ x y
  rw [dLinOp_op1 _ k₁ k₂]; exact rel_b₁_add_box hk₁ hk₂ hs.2.1 hs.1 t₁ t₂

/-- First-order relation (4) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_b₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteShiftTheta₁ (-((M + 1 : ℕ) : ℂ) - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ))
          c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ =
      (-((M + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  have hs := hasBoxSupp_neg_nat_b_shift a M N c₁ c₂ k₁ k₂ x y
  rw [dLinOp_op1 _ k₁ k₂]; exact rel_b₁_sub_box hk₁ hk₂ hs.1 hs.2.2.1 t₁ t₂

/-- First-order relation (5) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_b₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    -((N + 1 : ℕ) : ℂ) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1)
        c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteShiftTheta₂ (-((N + 1 : ℕ) : ℂ)) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
          c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  have hs := hasBoxSupp_neg_nat_b_shift a M N c₁ c₂ k₁ k₂ x y
  rw [dLinOp_op2 _ k₁ k₂]; exact rel_b₂_add_box hk₁ hk₂ hs.2.2.2.1 hs.1 t₁ t₂

/-- First-order relation (6) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_b₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteShiftTheta₂ (-((N + 1 : ℕ) : ℂ) - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1)
          c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ =
      (-((N + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  have hs := hasBoxSupp_neg_nat_b_shift a M N c₁ c₂ k₁ k₂ x y
  rw [dLinOp_op2 _ k₁ k₂]; exact rel_b₂_sub_box hk₁ hk₂ hs.1 hs.2.2.2.2 t₁ t₂

/-- First-order relation (7) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    (c₁ - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y =
      discreteShiftTheta₁ (c₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
          c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  rw [dLinOp_op1 _ k₁ k₂]
  exact rel_c₁_sub_box hk₁ hk₂ hc₁ (hasBoxSupp_neg_nat_b_shift a M N (c₁ - 1) c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_b_shift a M N c₁ c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (8) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    discreteShiftTheta₁ c₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
          (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ =
      c₁ * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  rw [dLinOp_op1 _ k₁ k₂]
  exact rel_c₁_add_box hk₁ hk₂ hc₁ (hasBoxSupp_neg_nat_b_shift a M N c₁ c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_b_shift a M N (c₁ + 1) c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (9) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    (c₂ - 1) * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y =
      discreteShiftTheta₂ (c₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
          c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ := by
  rw [dLinOp_op2 _ k₁ k₂]
  exact rel_c₂_sub_box hk₁ hk₂ hc₂ (hasBoxSupp_neg_nat_b_shift a M N c₁ (c₂ - 1) k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_b_shift a M N c₁ c₂ k₁ k₂ x y).1 t₁ t₂

/-- First-order relation (10) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_theta_rel_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    discreteShiftTheta₂ c₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
          c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y) t₁ t₂ =
      c₂ * discreteAppellF2₁ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ))
        c₁ c₂ t₁ t₂ k₁ k₂ x y := by
  rw [dLinOp_op2 _ k₁ k₂]
  exact rel_c₂_add_box hk₁ hk₂ hc₂ (hasBoxSupp_neg_nat_b_shift a M N c₁ c₂ k₁ k₂ x y).1
    (hasBoxSupp_neg_nat_b_shift a M N c₁ (c₂ + 1) k₁ k₂ x y).1 t₁ t₂

/-! ### Section 4: Combined `(Θ_{t₁}, Θ_{t₂})` Recursions for `a = -((L + 1 : ℕ) : ℂ)` -/

private lemma rel_a_add_a {L k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {b₁ b₂ c₁ c₂ x y : ℂ}
    (u₁ u₂ : ℂ) :
    -((L + 1 : ℕ) : ℂ) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y =
      dLinOp (-((L + 1 : ℕ) : ℂ)) 1 1 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ := by
  rw [← dLinOp_op12]
  exact discreteAppellF2₁_theta_rel_a_add_of_neg_nat_a L b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ hk₁ hk₂ x y

private lemma rel_a_sub_a {L k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {b₁ b₂ c₁ c₂ x y : ℂ}
    (u₁ u₂ : ℂ) :
    dLinOp (-((L + 1 : ℕ) : ℂ) - 1) 1 1 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ =
      (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y := by
  rw [← dLinOp_op12]
  exact discreteAppellF2₁_theta_rel_a_sub_of_neg_nat_a L b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ hk₁ hk₂ x y

private lemma rel_b₁_add_a {L k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {b₁ b₂ c₁ c₂ x y : ℂ}
    (u₁ u₂ : ℂ) :
    b₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y =
      dLinOp b₁ 1 0 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ := by
  rw [← dLinOp_op1]
  exact discreteAppellF2₁_theta_rel_b₁_add_of_neg_nat_a L b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ hk₁ hk₂ x y

private lemma rel_b₁_sub_a {L k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {b₁ b₂ c₁ c₂ x y : ℂ}
    (u₁ u₂ : ℂ) :
    dLinOp (b₁ - 1) 1 0 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ =
      (b₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y := by
  rw [← dLinOp_op1]
  exact discreteAppellF2₁_theta_rel_b₁_sub_of_neg_nat_a L b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ hk₁ hk₂ x y

private lemma rel_b₂_add_a {L k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {b₁ b₂ c₁ c₂ x y : ℂ}
    (u₁ u₂ : ℂ) :
    b₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ u₁ u₂ k₁ k₂ x y =
      dLinOp b₂ 0 1 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ := by
  rw [← dLinOp_op2]
  exact discreteAppellF2₁_theta_rel_b₂_add_of_neg_nat_a L b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ hk₁ hk₂ x y

private lemma rel_b₂_sub_a {L k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {b₁ b₂ c₁ c₂ x y : ℂ}
    (u₁ u₂ : ℂ) :
    dLinOp (b₂ - 1) 0 1 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ =
      (b₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y := by
  rw [← dLinOp_op2]
  exact discreteAppellF2₁_theta_rel_b₂_sub_of_neg_nat_a L b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ hk₁ hk₂ x y

private lemma rel_c₁_sub_a {L k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {b₁ b₂ c₁ c₂ : ℂ}
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) {x y : ℂ} (u₁ u₂ : ℂ) :
    (c₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ u₁ u₂ k₁ k₂ x y =
      dLinOp (c₁ - 1) 1 0 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ := by
  rw [← dLinOp_op1]
  exact discreteAppellF2₁_theta_rel_c₁_sub_of_neg_nat_a L b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ hk₁ hk₂ hc₁ x y

private lemma rel_c₁_add_a {L k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {b₁ b₂ c₁ c₂ : ℂ}
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) {x y : ℂ} (u₁ u₂ : ℂ) :
    dLinOp c₁ 1 0 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ =
      c₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y := by
  rw [← dLinOp_op1]
  exact discreteAppellF2₁_theta_rel_c₁_add_of_neg_nat_a L b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ hk₁ hk₂ hc₁ x y

private lemma rel_c₂_sub_a {L k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {b₁ b₂ c₁ c₂ : ℂ}
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) {x y : ℂ} (u₁ u₂ : ℂ) :
    (c₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) u₁ u₂ k₁ k₂ x y =
      dLinOp (c₂ - 1) 0 1 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
        u₁ u₂ := by
  rw [← dLinOp_op2]
  exact discreteAppellF2₁_theta_rel_c₂_sub_of_neg_nat_a L b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ hk₁ hk₂ hc₂ x y

private lemma rel_c₂_add_a {L k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {b₁ b₂ c₁ c₂ : ℂ}
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) {x y : ℂ} (u₁ u₂ : ℂ) :
    dLinOp c₂ 0 1 k₁ k₂
        (fun v₁ v₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) v₁ v₂ k₁ k₂ x y)
        u₁ u₂ =
      c₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y := by
  rw [← dLinOp_op2]
  exact discreteAppellF2₁_theta_rel_c₂_add_of_neg_nat_a L b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ hk₁ hk₂ hc₂ x y

/-- Combined recursion (1) for `a = -(L + 1)`, pairing `(a + 1)` and `(a - 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_add_a_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ)) k₁ k₂ (discreteShiftTheta₁₂
        (-((L + 1 : ℕ) : ℂ) - 1) k₁ k₂ (fun u₁ u₂ ↦
          discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂]
  exact theta_combine _ 1 1 _ 1 1 _ _ (rel_a_add_a hk₁ hk₂) (rel_a_sub_a hk₁ hk₂)

/-- Combined recursion (2) for `a = -(L + 1)`, pairing `(a + 1)` and `(b₁ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_add_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * (b₁ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ)) k₁ k₂ (discreteShiftTheta₁ (b₁ - 1) k₁
        (fun u₁ u₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y))
        t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op1 _ k₁ k₂]
  exact theta_combine _ 1 1 _ 1 0 _ _ (rel_a_add_a hk₁ hk₂) (rel_b₁_sub_a hk₁ hk₂)

/-- Combined recursion (3) for `a = -(L + 1)`, pairing `(a + 1)` and `(b₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_add_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * (b₂ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ)) k₁ k₂ (discreteShiftTheta₂ (b₂ - 1) k₂
        (fun u₁ u₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u₁ u₂ k₁ k₂ x y))
        t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine _ 1 1 _ 0 1 _ _ (rel_a_add_a hk₁ hk₂) (rel_b₂_sub_a hk₁ hk₂)

/-- Combined recursion (4) for `a = -(L + 1)`, pairing `(a + 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_add_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * c₁ *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ)) k₁ k₂ (discreteShiftTheta₁ c₁ k₁
        (fun u₁ u₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y))
        t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op1 _ k₁ k₂]
  exact theta_combine _ 1 1 _ 1 0 _ _ (rel_a_add_a hk₁ hk₂) (rel_c₁_add_a hk₁ hk₂ hc₁)

/-- Combined recursion (5) for `a = -(L + 1)`, pairing `(a + 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_add_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * c₂ *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ)) k₁ k₂ (discreteShiftTheta₂ c₂ k₂
        (fun u₁ u₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y))
        t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine _ 1 1 _ 0 1 _ _ (rel_a_add_a hk₁ hk₂) (rel_c₂_add_a hk₁ hk₂ hc₂)

/-- Combined recursion (6) for `a = -(L + 1)`, pairing `(a + 1)` and `(b₁ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_add_b₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * discreteShiftTheta₁ b₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      b₁ * discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ)) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op1 _ k₁ k₂]
  exact theta_combine_comm _ 1 1 _ 1 0 _ _ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_a_add_a hk₁ hk₂) (rel_b₁_add_a hk₁ hk₂)

/-- Combined recursion (7) for `a = -(L + 1)`, pairing `(a + 1)` and `(b₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_add_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * discreteShiftTheta₂ b₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      b₂ * discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ)) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_comm _ 1 1 _ 0 1 _ _ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_a_add_a hk₁ hk₂) (rel_b₂_add_a hk₁ hk₂)

/-- Combined recursion (8) for `a = -(L + 1)`, pairing `(a + 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_add_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * discreteShiftTheta₁ (c₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (c₁ - 1) * discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ)) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op1 _ k₁ k₂]
  exact theta_combine_comm _ 1 1 _ 1 0 _ _ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_a_add_a hk₁ hk₂) (rel_c₁_sub_a hk₁ hk₂ hc₁)

/-- Combined recursion (9) for `a = -(L + 1)`, pairing `(a + 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_add_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * discreteShiftTheta₂ (c₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (c₂ - 1) * discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ)) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_comm _ 1 1 _ 0 1 _ _ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_a_add_a hk₁ hk₂) (rel_c₂_sub_a hk₁ hk₂ hc₂)

/-- Combined recursion (10) for `a = -(L + 1)`, pairing `(a - 1)` and `(b₁ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_sub_b₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ) - 1) k₁ k₂ (discreteShiftTheta₁ b₁ k₁
        (fun u₁ u₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y))
        t₁ t₂ -
      b₁ * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op1 _ k₁ k₂]
  exact theta_combine_swap _ 1 1 _ 1 0 _ _ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).2.2
    (rel_a_sub_a hk₁ hk₂) (rel_b₁_add_a hk₁ hk₂)

/-- Combined recursion (11) for `a = -(L + 1)`, pairing `(a - 1)` and `(b₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_sub_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ) - 1) k₁ k₂ (discreteShiftTheta₂ b₂ k₂
        (fun u₁ u₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y))
        t₁ t₂ -
      b₂ * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_swap _ 1 1 _ 0 1 _ _ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).2.2
    (rel_a_sub_a hk₁ hk₂) (rel_b₂_add_a hk₁ hk₂)

/-- Combined recursion (12) for `a = -(L + 1)`, pairing `(a - 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_sub_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ) - 1) k₁ k₂ (discreteShiftTheta₁ (c₁ - 1) k₁
        (fun u₁ u₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y))
        t₁ t₂ -
      (c₁ - 1) * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op1 _ k₁ k₂]
  exact theta_combine_swap _ 1 1 _ 1 0 _ _ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).2.2
    (rel_a_sub_a hk₁ hk₂) (rel_c₁_sub_a hk₁ hk₂ hc₁)

/-- Combined recursion (13) for `a = -(L + 1)`, pairing `(a - 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_sub_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ) - 1) k₁ k₂ (discreteShiftTheta₂ (c₂ - 1) k₂
        (fun u₁ u₂ ↦ discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y))
        t₁ t₂ -
      (c₂ - 1) * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_swap _ 1 1 _ 0 1 _ _ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).2.2
    (rel_a_sub_a hk₁ hk₂) (rel_c₂_sub_a hk₁ hk₂ hc₂)

/-- Combined recursion (14) for `a = -(L + 1)`, pairing `(a - 1)` and `(b₁ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_sub_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    (b₁ - 1) * discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ) - 1) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (-((L + 1 : ℕ) : ℂ) - 1) * discreteShiftTheta₁ (b₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op1 _ k₁ k₂]
  exact theta_combine_rev _ 1 1 _ 1 0 _ _ (rel_a_sub_a hk₁ hk₂) (rel_b₁_sub_a hk₁ hk₂)

/-- Combined recursion (15) for `a = -(L + 1)`, pairing `(a - 1)` and `(b₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_sub_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    (b₂ - 1) * discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ) - 1) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (-((L + 1 : ℕ) : ℂ) - 1) * discreteShiftTheta₂ (b₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_rev _ 1 1 _ 0 1 _ _ (rel_a_sub_a hk₁ hk₂) (rel_b₂_sub_a hk₁ hk₂)

/-- Combined recursion (16) for `a = -(L + 1)`, pairing `(a - 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_sub_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ) - 1) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (-((L + 1 : ℕ) : ℂ) - 1) * discreteShiftTheta₁ c₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op1 _ k₁ k₂]
  exact theta_combine_rev _ 1 1 _ 1 0 _ _ (rel_a_sub_a hk₁ hk₂) (rel_c₁_add_a hk₁ hk₂ hc₁)

/-- Combined recursion (17) for `a = -(L + 1)`, pairing `(a - 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_a_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * discreteShiftTheta₁₂ (-((L + 1 : ℕ) : ℂ) - 1) k₁ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (-((L + 1 : ℕ) : ℂ) - 1) * discreteShiftTheta₂ c₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op12 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_rev _ 1 1 _ 0 1 _ _ (rel_a_sub_a hk₁ hk₂) (rel_c₂_add_a hk₁ hk₂ hc₂)

/-- Combined recursion (18) for `a = -(L + 1)`, pairing `(b₁ + 1)` and `(b₁ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_add_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    b₁ * (b₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁ b₁ k₁ (discreteShiftTheta₁ (b₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂]
  exact theta_combine b₁ 1 0 (b₁ - 1) 1 0 b₁ (b₁ - 1) (rel_b₁_add_a hk₁ hk₂) (rel_b₁_sub_a hk₁ hk₂)

/-- Combined recursion (19) for `a = -(L + 1)`, pairing `(b₁ + 1)` and `(b₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_add_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    b₁ * discreteShiftTheta₂ b₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      b₂ * discreteShiftTheta₁ b₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_comm b₁ 1 0 b₂ 0 1 b₁ b₂ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_b₁_add_a hk₁ hk₂) (rel_b₂_add_a hk₁ hk₂)

/-- Combined recursion (20) for `a = -(L + 1)`, pairing `(b₁ + 1)` and `(b₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_add_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    b₁ * (b₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁ b₁ k₁ (discreteShiftTheta₂ (b₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine b₁ 1 0 (b₂ - 1) 0 1 b₁ (b₂ - 1) (rel_b₁_add_a hk₁ hk₂) (rel_b₂_sub_a hk₁ hk₂)

/-- Combined recursion (21) for `a = -(L + 1)`, pairing `(b₁ + 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_add_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    b₁ * discreteShiftTheta₁ (c₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (c₁ - 1) * discreteShiftTheta₁ b₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂]
  exact theta_combine_comm b₁ 1 0 (c₁ - 1) 1 0 b₁ (c₁ - 1) hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_b₁_add_a hk₁ hk₂) (rel_c₁_sub_a hk₁ hk₂ hc₁)

/-- Combined recursion (22) for `a = -(L + 1)`, pairing `(b₁ + 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_add_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    b₁ * discreteShiftTheta₂ (c₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (c₂ - 1) * discreteShiftTheta₁ b₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_comm b₁ 1 0 (c₂ - 1) 0 1 b₁ (c₂ - 1) hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_b₁_add_a hk₁ hk₂) (rel_c₂_sub_a hk₁ hk₂ hc₂)

/-- Combined recursion (23) for `a = -(L + 1)`, pairing `(b₁ + 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_add_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    b₁ * c₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁ c₁ k₁ (discreteShiftTheta₁ b₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂]
  exact theta_combine_flip b₁ 1 0 c₁ 1 0 b₁ c₁ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ (c₁ + 1) c₂ k₁ k₂ x y).1
    (rel_b₁_add_a hk₁ hk₂) (rel_c₁_add_a hk₁ hk₂ hc₁)

/-- Combined recursion (24) for `a = -(L + 1)`, pairing `(b₁ + 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_add_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₁ * c₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₂ c₂ k₂ (discreteShiftTheta₁ b₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_flip b₁ 1 0 c₂ 0 1 b₁ c₂ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ (c₂ + 1) k₁ k₂ x y).1
    (rel_b₁_add_a hk₁ hk₂) (rel_c₂_add_a hk₁ hk₂ hc₂)

/-- Combined recursion (25) for `a = -(L + 1)`, pairing `(b₂ + 1)` and `(b₁ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₂_add_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    b₂ * (b₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₂ b₂ k₂ (discreteShiftTheta₁ (b₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine b₂ 0 1 (b₁ - 1) 1 0 b₂ (b₁ - 1) (rel_b₂_add_a hk₁ hk₂) (rel_b₁_sub_a hk₁ hk₂)

/-- Combined recursion (26) for `a = -(L + 1)`, pairing `(b₂ + 1)` and `(b₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₂_add_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    b₂ * (b₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₂ b₂ k₂ (discreteShiftTheta₂ (b₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  simp only [dLinOp_op2 _ k₁ k₂]
  exact theta_combine b₂ 0 1 (b₂ - 1) 0 1 b₂ (b₂ - 1) (rel_b₂_add_a hk₁ hk₂) (rel_b₂_sub_a hk₁ hk₂)

/-- Combined recursion (27) for `a = -(L + 1)`, pairing `(b₂ + 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₂_add_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    b₂ * discreteShiftTheta₁ (c₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (c₁ - 1) * discreteShiftTheta₂ b₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_comm b₂ 0 1 (c₁ - 1) 1 0 b₂ (c₁ - 1) hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_b₂_add_a hk₁ hk₂) (rel_c₁_sub_a hk₁ hk₂ hc₁)

/-- Combined recursion (28) for `a = -(L + 1)`, pairing `(b₂ + 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₂_add_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    b₂ * discreteShiftTheta₂ (c₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (c₂ - 1) * discreteShiftTheta₂ b₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op2 _ k₁ k₂]
  exact theta_combine_comm b₂ 0 1 (c₂ - 1) 0 1 b₂ (c₂ - 1) hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_b₂_add_a hk₁ hk₂) (rel_c₂_sub_a hk₁ hk₂ hc₂)

/-- Combined recursion (29) for `a = -(L + 1)`, pairing `(b₂ + 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₂_add_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * c₁ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁ c₁ k₁ (discreteShiftTheta₂ b₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_flip b₂ 0 1 c₁ 1 0 b₂ c₁ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ (c₁ + 1) c₂ k₁ k₂ x y).1
    (rel_b₂_add_a hk₁ hk₂) (rel_c₁_add_a hk₁ hk₂ hc₁)

/-- Combined recursion (30) for `a = -(L + 1)`, pairing `(b₂ + 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₂_add_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    b₂ * c₂ * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₂ c₂ k₂ (discreteShiftTheta₂ b₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  simp only [dLinOp_op2 _ k₁ k₂]
  exact theta_combine_flip b₂ 0 1 c₂ 0 1 b₂ c₂ hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ (c₂ + 1) k₁ k₂ x y).1
    (rel_b₂_add_a hk₁ hk₂) (rel_c₂_add_a hk₁ hk₂ hc₂)

/-- Combined recursion (31) for `a = -(L + 1)`, pairing `(b₁ - 1)` and `(b₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_sub_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (x y : ℂ) :
    (b₂ - 1) * discreteShiftTheta₁ (b₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (b₁ - 1) * discreteShiftTheta₂ (b₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_rev (b₁ - 1) 1 0 (b₂ - 1) 0 1 (b₁ - 1) (b₂ - 1)
    (rel_b₁_sub_a hk₁ hk₂) (rel_b₂_sub_a hk₁ hk₂)

/-- Combined recursion (32) for `a = -(L + 1)`, pairing `(b₁ - 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_sub_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    discreteShiftTheta₁ (b₁ - 1) k₁ (discreteShiftTheta₁ (c₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ -
      (c₁ - 1) * (b₁ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂]
  exact theta_combine_swap (b₁ - 1) 1 0 (c₁ - 1) 1 0 (b₁ - 1) (c₁ - 1) hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L (b₁ - 1) b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_b₁_sub_a hk₁ hk₂) (rel_c₁_sub_a hk₁ hk₂ hc₁)

/-- Combined recursion (33) for `a = -(L + 1)`, pairing `(b₁ - 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_sub_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    discreteShiftTheta₁ (b₁ - 1) k₁ (discreteShiftTheta₂ (c₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ -
      (c₂ - 1) * (b₁ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_swap (b₁ - 1) 1 0 (c₂ - 1) 0 1 (b₁ - 1) (c₂ - 1) hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L (b₁ - 1) b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_b₁_sub_a hk₁ hk₂) (rel_c₂_sub_a hk₁ hk₂ hc₂)

/-- Combined recursion (34) for `a = -(L + 1)`, pairing `(b₁ - 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_sub_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * discreteShiftTheta₁ (b₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (b₁ - 1) * discreteShiftTheta₁ c₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂]
  exact theta_combine_rev (b₁ - 1) 1 0 c₁ 1 0 (b₁ - 1) c₁
    (rel_b₁_sub_a hk₁ hk₂) (rel_c₁_add_a hk₁ hk₂ hc₁)

/-- Combined recursion (35) for `a = -(L + 1)`, pairing `(b₁ - 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₁_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * discreteShiftTheta₁ (b₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (b₁ - 1) * discreteShiftTheta₂ c₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_rev (b₁ - 1) 1 0 c₂ 0 1 (b₁ - 1) c₂
    (rel_b₁_sub_a hk₁ hk₂) (rel_c₂_add_a hk₁ hk₂ hc₂)

/-- Combined recursion (36) for `a = -(L + 1)`, pairing `(b₂ - 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₂_sub_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    discreteShiftTheta₂ (b₂ - 1) k₂ (discreteShiftTheta₁ (c₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ -
      (c₁ - 1) * (b₂ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_swap (b₂ - 1) 0 1 (c₁ - 1) 1 0 (b₂ - 1) (c₁ - 1) hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ (b₂ - 1) c₁ c₂ k₁ k₂ x y).1
    (rel_b₂_sub_a hk₁ hk₂) (rel_c₁_sub_a hk₁ hk₂ hc₁)

/-- Combined recursion (37) for `a = -(L + 1)`, pairing `(b₂ - 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₂_sub_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    discreteShiftTheta₂ (b₂ - 1) k₂ (discreteShiftTheta₂ (c₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ -
      (c₂ - 1) * (b₂ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [dLinOp_op2 _ k₁ k₂]
  exact theta_combine_swap (b₂ - 1) 0 1 (c₂ - 1) 0 1 (b₂ - 1) (c₂ - 1) hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ (b₂ - 1) c₁ c₂ k₁ k₂ x y).1
    (rel_b₂_sub_a hk₁ hk₂) (rel_c₂_sub_a hk₁ hk₂ hc₂)

/-- Combined recursion (38) for `a = -(L + 1)`, pairing `(b₂ - 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₂_sub_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * discreteShiftTheta₂ (b₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (b₂ - 1) * discreteShiftTheta₁ c₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_rev (b₂ - 1) 0 1 c₁ 1 0 (b₂ - 1) c₁
    (rel_b₂_sub_a hk₁ hk₂) (rel_c₁_add_a hk₁ hk₂ hc₁)

/-- Combined recursion (39) for `a = -(L + 1)`, pairing `(b₂ - 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_b₂_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * discreteShiftTheta₂ (b₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (b₂ - 1) * discreteShiftTheta₂ c₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op2 _ k₁ k₂]
  exact theta_combine_rev (b₂ - 1) 0 1 c₂ 0 1 (b₂ - 1) c₂
    (rel_b₂_sub_a hk₁ hk₂) (rel_c₂_add_a hk₁ hk₂ hc₂)

/-- Combined recursion (40) for `a = -(L + 1)`, pairing `(c₁ - 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_c₁_sub_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (x y : ℂ) :
    c₁ * (c₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁ (c₁ - 1) k₁ (discreteShiftTheta₁ c₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  have hc₁' : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0 :=
    fun m h ↦ hc₁ (m + 1) (by push_cast; linear_combination h)
  simp only [dLinOp_op1 _ k₁ k₂, mul_comm c₁ (c₁ - 1)]
  exact theta_combine (c₁ - 1) 1 0 c₁ 1 0 (c₁ - 1) c₁
    (rel_c₁_sub_a hk₁ hk₂ hc₁) (rel_c₁_add_a hk₁ hk₂ hc₁')

/-- Combined recursion (41) for `a = -(L + 1)`, pairing `(c₁ - 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_c₁_sub_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (c₁ - 1) * discreteShiftTheta₂ (c₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      (c₂ - 1) * discreteShiftTheta₁ (c₁ - 1) k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_comm (c₁ - 1) 1 0 (c₂ - 1) 0 1 (c₁ - 1) (c₂ - 1) hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ c₁ c₂ k₁ k₂ x y).1
    (rel_c₁_sub_a hk₁ hk₂ hc₁) (rel_c₂_sub_a hk₁ hk₂ hc₂)

/-- Combined recursion (42) for `a = -(L + 1)`, pairing `(c₁ - 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_c₁_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * (c₁ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₁ (c₁ - 1) k₁ (discreteShiftTheta₂ c₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂, mul_comm c₂ (c₁ - 1)]
  exact theta_combine (c₁ - 1) 1 0 c₂ 0 1 (c₁ - 1) c₂
    (rel_c₁_sub_a hk₁ hk₂ hc₁) (rel_c₂_add_a hk₁ hk₂ hc₂)

/-- Combined recursion (43) for `a = -(L + 1)`, pairing `(c₁ + 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₁_theta_rec_c₁_add_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    discreteShiftTheta₁ c₁ k₁ (discreteShiftTheta₂ (c₂ - 1) k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y)) t₁ t₂ -
      c₁ * (c₂ - 1) *
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂, mul_comm c₁ (c₂ - 1)]
  exact theta_combine_swap c₁ 1 0 (c₂ - 1) 0 1 c₁ (c₂ - 1) hk₁ hk₂
    (hasBoxSupp_neg_nat_a_shift L b₁ b₂ (c₁ + 1) c₂ k₁ k₂ x y).1
    (rel_c₁_add_a hk₁ hk₂ hc₁) (rel_c₂_sub_a hk₁ hk₂ hc₂)

/-- Combined recursion (44) for `a = -(L + 1)`, pairing `(c₁ + 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_c₁_add_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * discreteShiftTheta₁ c₁ k₁ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u₁ u₂ k₁ k₂ x y) t₁ t₂ -
      c₁ * discreteShiftTheta₂ c₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y) t₁ t₂ = 0 := by
  simp only [dLinOp_op1 _ k₁ k₂, dLinOp_op2 _ k₁ k₂]
  exact theta_combine_rev c₁ 1 0 c₂ 0 1 c₁ c₂
    (rel_c₁_add_a hk₁ hk₂ hc₁) (rel_c₂_add_a hk₁ hk₂ hc₂)

/-- Combined recursion (45) for `a = -(L + 1)`, pairing `(c₂ - 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₁_theta_rec_c₂_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (x y : ℂ) :
    c₂ * (c₂ - 1) * discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t₁ t₂ k₁ k₂ x y -
      discreteShiftTheta₂ (c₂ - 1) k₂ (discreteShiftTheta₂ c₂ k₂ (fun u₁ u₂ ↦
        discreteAppellF2₁ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u₁ u₂ k₁ k₂ x y)) t₁ t₂ = 0 := by
  have hc₂' : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0 :=
    fun n h ↦ hc₂ (n + 1) (by push_cast; linear_combination h)
  simp only [dLinOp_op2 _ k₁ k₂, mul_comm c₂ (c₂ - 1)]
  exact theta_combine (c₂ - 1) 0 1 c₂ 0 1 (c₂ - 1) c₂
    (rel_c₂_sub_a hk₁ hk₂ hc₂) (rel_c₂_add_a hk₁ hk₂ hc₂')

end Papers.arxiv_2401_06501

end
