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
# Terminating Polynomial-Parameter Difference-Differential Recursions for `ℱ₂⁽²⁾`

Arbitrary-`t : ℂ` polynomial-branch companions to `DifferenceRecursionsSecond.lean`, proving all 10
first-order `(Θ_t, θ, φ)` difference-differential relations and all 17 compiled combined
second-order difference-differential recursion relations for the second discrete Appell function
`ℱ₂⁽²⁾` (`arXiv:2401.06501v1`), proved under standard Lean axioms, on the two polynomial
truncation families:

1. `a = -((L + 1 : ℕ) : ℂ)` (`*_of_neg_nat_a`) with arbitrary `b₁, b₂, c₁, c₂, t, x, y : ℂ`
   and `hk : 1 ≤ k`.
2. `b₁ = -((M + 1 : ℕ) : ℂ)` and `b₂ = -((N + 1 : ℕ) : ℂ)` (`*_of_neg_nat_b`) with arbitrary
   `a, c₁, c₂, t, x, y : ℂ` and `hk : 1 ≤ k`.

## Main declarations

- **First-order `(Θ_t, θ, φ)` relations (`*_of_neg_nat_a`, `*_of_neg_nat_b`)**:
  `discreteAppellF2₂_theta_rel_{a,b₁,b₂,c₁,c₂}_{add,sub}_of_neg_nat_{a,b}`.
- **Combined `(Θ_t, θ, φ)` recursions (`*_of_neg_nat_a`, `*_of_neg_nat_b`)**:
  all 17 compiled recursions `discreteAppellF2₂_theta_rec_*_of_neg_nat_{a,b}`.

## Source correspondence

- Section 6.4, `main.tex` lines 807–819: 10 first-order `(Θ_t, θ, φ)` difference-differential
  relations for `ℱ₂⁽²⁾`.
- Section 6.4, `main.tex` lines 820–838: 17 compiled combined `(Θ_t, θ, φ)`
  difference-differential recursion formulas for `ℱ₂⁽²⁾`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Section 1: Box-Polynomial Difference-Differential Operator Framework -/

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
    have hcm : c + (n' : ℂ) ≠ 0 := hc' n'
    have hpm : (ascPochhammer ℂ n').eval c ≠ 0 := ascPochhammer_eval_ne_zero hc' n'
    rw [ascPochhammer_eval_succ_left (c - 1) n', sub_add_cancel, ascPochhammer_succ_eval]
    push_cast; field_simp [hc0, hcm, hpm]; ring

private def baseCoeff₂ (a b₁ b₂ c₁ c₂ : ℂ) (m n : ℕ) : ℂ :=
  ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂) /
    ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ))

private def fallFact (r : ℕ) (u : ℂ) : ℂ :=
  (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (-u)

private def boxSumF2₂ (k M N : ℕ) (w : ℕ → ℕ → ℂ) (u x y : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
    w m n * fallFact ((m + n) * k) u * x ^ m * y ^ n

private def HasBoxSupp₂ (M N : ℕ) (a b₁ b₂ c₁ c₂ : ℂ) (k : ℕ) : Prop :=
  ∀ u x y : ℂ, ∀ p : ℕ × ℕ, M < p.1 ∨ N < p.2 →
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ u k x y p = 0

private lemma hasBoxSupp₂_neg_nat_a {K L : ℕ} (hKL : K ≤ L) (b₁ b₂ c₁ c₂ : ℂ) (k : ℕ) :
    HasBoxSupp₂ L L (-(K : ℂ)) b₁ b₂ c₁ c₂ k := by
  intro u x y p hp
  have hlt : K < p.1 + p.2 := by omega
  have hz : (ascPochhammer ℂ (p.1 + p.2)).eval (-(K : ℂ)) = 0 := by
    rw [ascPochhammer_eval_eq_zero_iff]
    exact ⟨K, hlt, by simp⟩
  simp [discreteAppellF2₂Term_def, hz]

private lemma hasBoxSupp₂_neg_nat_a_self (L : ℕ) (b₁ b₂ c₁ c₂ : ℂ) (k : ℕ) :
    HasBoxSupp₂ (L + 2) (L + 2) (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ k :=
  hasBoxSupp₂_neg_nat_a (by omega) b₁ b₂ c₁ c₂ k

private lemma hasBoxSupp₂_neg_nat_a_add (L : ℕ) (b₁ b₂ c₁ c₂ : ℂ) (k : ℕ) :
    HasBoxSupp₂ (L + 2) (L + 2) (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ k := by
  rw [show -((L + 1 : ℕ) : ℂ) + 1 = -(L : ℂ) by push_cast; ring]
  exact hasBoxSupp₂_neg_nat_a (by omega) b₁ b₂ c₁ c₂ k

private lemma hasBoxSupp₂_neg_nat_a_sub (L : ℕ) (b₁ b₂ c₁ c₂ : ℂ) (k : ℕ) :
    HasBoxSupp₂ (L + 2) (L + 2) (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ k := by
  rw [show -((L + 1 : ℕ) : ℂ) - 1 = -((L + 2 : ℕ) : ℂ) by push_cast; ring]
  exact hasBoxSupp₂_neg_nat_a (le_rfl) b₁ b₂ c₁ c₂ k

private lemma hasBoxSupp₂_neg_nat_b {K₁ K₂ M N : ℕ} (hKM : K₁ ≤ M) (hKN : K₂ ≤ N)
    (a c₁ c₂ : ℂ) (k : ℕ) :
    HasBoxSupp₂ M N a (-(K₁ : ℂ)) (-(K₂ : ℂ)) c₁ c₂ k := by
  intro u x y p hp
  rcases hp with hm | hn
  · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₁ a K₁ (-(K₂ : ℂ)) c₁ c₂ u k x y
      (lt_of_le_of_lt hKM hm)
  · exact discreteAppellF2₂Term_eq_zero_of_neg_nat_b₂ a (-(K₁ : ℂ)) K₂ c₁ c₂ u k x y
      (lt_of_le_of_lt hKN hn)

private lemma hasBoxSupp₂_neg_nat_b_self (a : ℂ) (M N : ℕ) (c₁ c₂ : ℂ) (k : ℕ) :
    HasBoxSupp₂ (M + 2) (N + 2) a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ k :=
  hasBoxSupp₂_neg_nat_b (by omega) (by omega) a c₁ c₂ k

private lemma hasBoxSupp₂_neg_nat_b₁_add (a : ℂ) (M N : ℕ) (c₁ c₂ : ℂ) (k : ℕ) :
    HasBoxSupp₂ (M + 2) (N + 2) a (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ k := by
  rw [show -((M + 1 : ℕ) : ℂ) + 1 = -(M : ℂ) by push_cast; ring]
  exact hasBoxSupp₂_neg_nat_b (by omega) (by omega) a c₁ c₂ k

private lemma hasBoxSupp₂_neg_nat_b₁_sub (a : ℂ) (M N : ℕ) (c₁ c₂ : ℂ) (k : ℕ) :
    HasBoxSupp₂ (M + 2) (N + 2) a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ k := by
  rw [show -((M + 1 : ℕ) : ℂ) - 1 = -((M + 2 : ℕ) : ℂ) by push_cast; ring]
  exact hasBoxSupp₂_neg_nat_b le_rfl (by omega) a c₁ c₂ k

private lemma hasBoxSupp₂_neg_nat_b₂_add (a : ℂ) (M N : ℕ) (c₁ c₂ : ℂ) (k : ℕ) :
    HasBoxSupp₂ (M + 2) (N + 2) a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ k := by
  rw [show -((N + 1 : ℕ) : ℂ) + 1 = -(N : ℂ) by push_cast; ring]
  exact hasBoxSupp₂_neg_nat_b (by omega) (by omega) a c₁ c₂ k

private lemma hasBoxSupp₂_neg_nat_b₂_sub (a : ℂ) (M N : ℕ) (c₁ c₂ : ℂ) (k : ℕ) :
    HasBoxSupp₂ (M + 2) (N + 2) a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂ k := by
  rw [show -((N + 1 : ℕ) : ℂ) - 1 = -((N + 2 : ℕ) : ℂ) by push_cast; ring]
  exact hasBoxSupp₂_neg_nat_b (by omega) le_rfl a c₁ c₂ k

private lemma f22_eq_boxSumF2₂_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ}
    (hsupp : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k) :
    (fun u x y ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k x y) =
      boxSumF2₂ k M N (baseCoeff₂ a b₁ b₂ c₁ c₂) := by
  ext u x y
  rw [discreteAppellF2₂_eq_sum_of_box a b₁ b₂ c₁ c₂ u k M N x y (hsupp u x y), boxSumF2₂]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteAppellF2₂Term_def, baseCoeff₂, fallFact]; ring

private def dtLinOp (α β γ δ : ℂ) (k : ℕ) (F : ℂ → ℂ → ℂ → ℂ) (u x y : ℂ) : ℂ :=
  α * F u x y + β * (1 / (k : ℂ)) * DiscreteDiff.discreteTheta (fun v ↦ F v x y) u +
    γ * eulerThetaX (fun p q ↦ F u p q) x y + δ * eulerPhiY (fun p q ↦ F u p q) x y

private lemma discreteTheta_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (t : ℂ) :
    DiscreteDiff.discreteTheta (fun u ↦ ∑ i ∈ s, f i u) t =
      ∑ i ∈ s, DiscreteDiff.discreteTheta (f i) t := by
  have hfun : (fun u ↦ ∑ i ∈ s, f i u) = ∑ i ∈ s, f i := by ext u; simp
  rw [hfun]
  simpa only [Finset.sum_apply] using congrFun (DiscreteDiff.discreteTheta_finset_sum s f) t

private lemma dtLinOp_const_mul (α β γ δ c : ℂ) (k : ℕ) (F : ℂ → ℂ → ℂ → ℂ) (u x y : ℂ) :
    dtLinOp α β γ δ k (fun v p q ↦ c * F v p q) u x y = c * dtLinOp α β γ δ k F u x y := by
  simp only [dtLinOp, DiscreteDiff.discreteTheta_const_mul, eulerThetaX_const_mul,
    eulerPhiY_const_mul]
  ring

private lemma dtLinOp_boxSumF2₂ (α β γ δ : ℂ) {k : ℕ} (hk : 1 ≤ k) (M N : ℕ)
    (w : ℕ → ℕ → ℂ) (u x y : ℂ) :
    dtLinOp α β γ δ k (boxSumF2₂ k M N w) u x y =
      boxSumF2₂ k M N (fun m n ↦ (α + β * (m + n : ℂ) + γ * m + δ * n) * w m n) u x y := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk)
  have hT : DiscreteDiff.discreteTheta (fun v ↦ boxSumF2₂ k M N w v x y) u =
      boxSumF2₂ k M N (fun m n ↦ (((m + n) * k : ℕ) : ℂ) * w m n) u x y := by
    simp only [boxSumF2₂, discreteTheta_sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hf : (fun v ↦ w m n * fallFact ((m + n) * k) v * x ^ m * y ^ n) =
        fun v ↦ (w m n * x ^ m * y ^ n) *
          ((-1 : ℂ) ^ ((m + n) * k) * (ascPochhammer ℂ ((m + n) * k)).eval (-v)) := by
      ext v; simp only [fallFact]; ring
    rw [hf, DiscreteDiff.discreteTheta_const_mul]
    dsimp only
    rw [DiscreteDiff.discreteTheta_neg_one_pow_ascPochhammer]
    simp only [fallFact]; ring
  have hX : eulerThetaX (fun p q ↦ boxSumF2₂ k M N w u p q) x y =
      boxSumF2₂ k M N (fun m n ↦ (m : ℂ) * w m n) u x y := by
    have h := eulerThetaX_sum_pow (Finset.range (M + 1)) (Finset.range (N + 1))
      (fun m n ↦ w m n * fallFact ((m + n) * k) u) x y
    simpa only [boxSumF2₂] using
      h.trans (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring)
  have hY : eulerPhiY (fun p q ↦ boxSumF2₂ k M N w u p q) x y =
      boxSumF2₂ k M N (fun m n ↦ (n : ℂ) * w m n) u x y := by
    have h := eulerPhiY_sum_pow (Finset.range (M + 1)) (Finset.range (N + 1))
      (fun m n ↦ w m n * fallFact ((m + n) * k) u) x y
    simpa only [boxSumF2₂] using
      h.trans (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring)
  rw [dtLinOp, hT, hX, hY]
  simp only [boxSumF2₂, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  field_simp [hkC]; push_cast; ring

private lemma f22_dtLinOp_comm_of_box (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℂ)
    {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (hsupp : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k) (t x y : ℂ) :
    dtLinOp α₁ β₁ γ₁ δ₁ k (dtLinOp α₂ β₂ γ₂ δ₂ k
        (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)) t x y =
      dtLinOp α₂ β₂ γ₂ δ₂ k (dtLinOp α₁ β₁ γ₁ δ₁ k
        (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)) t x y := by
  rw [f22_eq_boxSumF2₂_of_box hsupp]
  have hP : ∀ c₁' c₂' c₃' c₄',
      dtLinOp c₁' c₂' c₃' c₄' k (boxSumF2₂ k M N (baseCoeff₂ a b₁ b₂ c₁ c₂)) =
        boxSumF2₂ k M N
          (fun m n ↦ (c₁' + c₂' * (m + n : ℂ) + c₃' * m + c₄' * n) *
            baseCoeff₂ a b₁ b₂ c₁ c₂ m n) :=
    fun _ _ _ _ ↦ funext fun u ↦ funext fun p ↦ funext fun q ↦
      dtLinOp_boxSumF2₂ _ _ _ _ hk M N _ u p q
  rw [hP α₂ β₂ γ₂ δ₂, hP α₁ β₁ γ₁ δ₁, dtLinOp_boxSumF2₂ _ _ _ _ hk,
    dtLinOp_boxSumF2₂ _ _ _ _ hk]
  simp only [boxSumF2₂]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma f22_mul_eq_dtLinOp_of_box (s α β γ δ : ℂ)
    {a₁ b₁₁ b₂₁ c₁₁ c₂₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (hsupp₁ : HasBoxSupp₂ M N a₁ b₁₁ b₂₁ c₁₁ c₂₁ k)
    (hsupp₂ : HasBoxSupp₂ M N a₂ b₁₂ b₂₂ c₁₂ c₂₂ k)
    (h : ∀ m n : ℕ, s * baseCoeff₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ m n =
      (α + β * ((m : ℂ) + (n : ℂ)) + γ * (m : ℂ) + δ * (n : ℂ)) *
        baseCoeff₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ m n)
    (t x y : ℂ) :
    s * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t k x y =
      dtLinOp α β γ δ k
        (fun u p q ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k p q) t x y := by
  have hf1 := congrFun (congrFun (congrFun (f22_eq_boxSumF2₂_of_box hsupp₁) t) x) y
  rw [f22_eq_boxSumF2₂_of_box hsupp₂, dtLinOp_boxSumF2₂ α β γ δ hk M N, hf1,
    boxSumF2₂, boxSumF2₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show s * (baseCoeff₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ m n * fallFact ((m + n) * k) t * x ^ m * y ^ n) =
      (s * baseCoeff₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ m n) * fallFact ((m + n) * k) t * x ^ m * y ^ n by ring,
    h m n]

private lemma dtLinOp_discrete (c : ℂ) (k : ℕ) (F : ℂ → ℂ → ℂ → ℂ) (u x y : ℂ) :
    discreteShiftTheta c k (fun v ↦ F v x y) u = dtLinOp c 1 0 0 k F u x y := by
  simp only [discreteShiftTheta_apply, dtLinOp, one_mul, zero_mul, add_zero]

private lemma dtLinOp_theta (c : ℂ) (k : ℕ) (F : ℂ → ℂ → ℂ → ℂ) (u x y : ℂ) :
    eulerShiftTheta c (fun p q ↦ F u p q) x y = dtLinOp c 0 1 0 k F u x y := by
  simp only [eulerShiftTheta_apply, dtLinOp, one_mul, zero_mul, add_zero]

private lemma dtLinOp_phi (c : ℂ) (k : ℕ) (F : ℂ → ℂ → ℂ → ℂ) (u x y : ℂ) :
    eulerShiftPhi c (fun p q ↦ F u p q) x y = dtLinOp c 0 0 1 k F u x y := by
  simp only [eulerShiftPhi_apply, dtLinOp, one_mul, zero_mul, add_zero]

private lemma dtLinOp_discrete_discrete (c₁ c₂ : ℂ) (k : ℕ) (F : ℂ → ℂ → ℂ → ℂ) (u x y : ℂ) :
    discreteShiftTheta c₁ k (discreteShiftTheta c₂ k (fun v ↦ F v x y)) u =
      dtLinOp c₁ 1 0 0 k (dtLinOp c₂ 1 0 0 k F) u x y := by
  have h : (discreteShiftTheta c₂ k fun v ↦ F v x y) = fun v ↦ dtLinOp c₂ 1 0 0 k F v x y :=
    funext fun v ↦ dtLinOp_discrete c₂ k F v x y
  rw [h, dtLinOp_discrete]

private lemma dtLinOp_discrete_theta (c₁ c₂ : ℂ) (k : ℕ) (F : ℂ → ℂ → ℂ → ℂ) (u x y : ℂ) :
    discreteShiftTheta c₁ k (fun v ↦ eulerShiftTheta c₂ (fun p q ↦ F v p q) x y) u =
      dtLinOp c₁ 1 0 0 k (dtLinOp c₂ 0 1 0 k F) u x y := by
  have h : (fun v ↦ eulerShiftTheta c₂ (fun p q ↦ F v p q) x y) =
      fun v ↦ dtLinOp c₂ 0 1 0 k F v x y :=
    funext fun v ↦ dtLinOp_theta c₂ k F v x y
  rw [h, dtLinOp_discrete]

private lemma dtLinOp_discrete_phi (c₁ c₂ : ℂ) (k : ℕ) (F : ℂ → ℂ → ℂ → ℂ) (u x y : ℂ) :
    discreteShiftTheta c₁ k (fun v ↦ eulerShiftPhi c₂ (fun p q ↦ F v p q) x y) u =
      dtLinOp c₁ 1 0 0 k (dtLinOp c₂ 0 0 1 k F) u x y := by
  have h : (fun v ↦ eulerShiftPhi c₂ (fun p q ↦ F v p q) x y) =
      fun v ↦ dtLinOp c₂ 0 0 1 k F v x y :=
    funext fun v ↦ dtLinOp_phi c₂ k F v x y
  rw [h, dtLinOp_discrete]

private lemma dtLinOp_discrete_f22 (c a b₁ b₂ c₁ c₂ : ℂ) (k : ℕ) (u x y : ℂ) :
    discreteShiftTheta c k (fun v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k x y) u =
      dtLinOp c 1 0 0 k (fun v p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k p q) u x y :=
  dtLinOp_discrete c k (fun v p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k p q) u x y

private lemma dtLinOp_theta_f22 (c a b₁ b₂ c₁ c₂ : ℂ) (k : ℕ) (u x y : ℂ) :
    eulerShiftTheta c (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q) x y =
      dtLinOp c 0 1 0 k (fun v p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k p q) u x y :=
  dtLinOp_theta c k (fun v p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k p q) u x y

private lemma dtLinOp_phi_f22 (c a b₁ b₂ c₁ c₂ : ℂ) (k : ℕ) (u x y : ℂ) :
    eulerShiftPhi c (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q) x y =
      dtLinOp c 0 0 1 k (fun v p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k p q) u x y :=
  dtLinOp_phi c k (fun v p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k p q) u x y

private lemma baseCoeff₂_a_add (a b₁ b₂ c₁ c₂ : ℂ) (m n : ℕ) :
    a * baseCoeff₂ (a + 1) b₁ b₂ c₁ c₂ m n =
      (a + 1 * ((m : ℂ) + (n : ℂ)) + 0 * (m : ℂ) + 0 * (n : ℂ)) *
        baseCoeff₂ a b₁ b₂ c₁ c₂ m n := by
  simp only [baseCoeff₂]
  have hp := poch_add_mul_left a (m + n)
  push_cast at hp; linear_combination
    ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ))) * hp

private lemma baseCoeff₂_b₁_add (a b₁ b₂ c₁ c₂ : ℂ) (m n : ℕ) :
    b₁ * baseCoeff₂ a (b₁ + 1) b₂ c₁ c₂ m n =
      (b₁ + 0 * ((m : ℂ) + (n : ℂ)) + 1 * (m : ℂ) + 0 * (n : ℂ)) *
        baseCoeff₂ a b₁ b₂ c₁ c₂ m n := by
  simp only [baseCoeff₂]
  have hp := poch_add_mul_left b₁ m
  linear_combination
    ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ n).eval b₂ /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ))) * hp

private lemma baseCoeff₂_b₂_add (a b₁ b₂ c₁ c₂ : ℂ) (m n : ℕ) :
    b₂ * baseCoeff₂ a b₁ (b₂ + 1) c₁ c₂ m n =
      (b₂ + 0 * ((m : ℂ) + (n : ℂ)) + 0 * (m : ℂ) + 1 * (n : ℂ)) *
        baseCoeff₂ a b₁ b₂ c₁ c₂ m n := by
  simp only [baseCoeff₂]
  have hp := poch_add_mul_left b₂ n
  linear_combination
    ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
      ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
        (m.factorial : ℂ) * (n.factorial : ℂ))) * hp

private lemma baseCoeff₂_c₁_sub (a b₁ b₂ : ℂ) {c₁ : ℂ}
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (c₂ : ℂ) (m n : ℕ) :
    (c₁ - 1) * baseCoeff₂ a b₁ b₂ (c₁ - 1) c₂ m n =
      ((c₁ - 1) + 0 * ((m : ℂ) + (n : ℂ)) + 1 * (m : ℂ) + 0 * (n : ℂ)) *
        baseCoeff₂ a b₁ b₂ c₁ c₂ m n := by
  simp only [baseCoeff₂]
  have hp := poch_div_sub_one hc₁ m
  linear_combination
    ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ /
      ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ))) * hp

private lemma baseCoeff₂_c₂_sub (a b₁ b₂ c₁ : ℂ) {c₂ : ℂ}
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (m n : ℕ) :
    (c₂ - 1) * baseCoeff₂ a b₁ b₂ c₁ (c₂ - 1) m n =
      ((c₂ - 1) + 0 * ((m : ℂ) + (n : ℂ)) + 0 * (m : ℂ) + 1 * (n : ℂ)) *
        baseCoeff₂ a b₁ b₂ c₁ c₂ m n := by
  simp only [baseCoeff₂]
  have hp := poch_div_sub_one hc₂ n
  linear_combination
    ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂ /
      ((ascPochhammer ℂ m).eval c₁ * (m.factorial : ℂ) * (n.factorial : ℂ))) * hp

private lemma rel_a_add_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (h1 : HasBoxSupp₂ M N (a + 1) b₁ b₂ c₁ c₂ k) (h0 : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k)
    (u p q : ℂ) :
    a * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ u k p q =
      dtLinOp a 1 0 0 k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) u p q :=
  f22_mul_eq_dtLinOp_of_box a a 1 0 0 hk h1 h0 (baseCoeff₂_a_add a b₁ b₂ c₁ c₂) u p q

private lemma rel_a_sub_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (h0 : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k) (h1 : HasBoxSupp₂ M N (a - 1) b₁ b₂ c₁ c₂ k)
    (u p q : ℂ) :
    dtLinOp (a - 1) 1 0 0 k
        (fun v r s ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ v k r s) u p q =
      (a - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q := by
  simpa [sub_add_cancel] using
    (rel_a_add_of_box hk (by simpa [sub_add_cancel] using h0) h1 u p q).symm

private lemma rel_b₁_add_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (h1 : HasBoxSupp₂ M N a (b₁ + 1) b₂ c₁ c₂ k) (h0 : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k)
    (u p q : ℂ) :
    b₁ * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ u k p q =
      dtLinOp b₁ 0 1 0 k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) u p q :=
  f22_mul_eq_dtLinOp_of_box b₁ b₁ 0 1 0 hk h1 h0 (baseCoeff₂_b₁_add a b₁ b₂ c₁ c₂) u p q

private lemma rel_b₁_sub_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (h0 : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k) (h1 : HasBoxSupp₂ M N a (b₁ - 1) b₂ c₁ c₂ k)
    (u p q : ℂ) :
    dtLinOp (b₁ - 1) 0 1 0 k
        (fun v r s ↦ discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ v k r s) u p q =
      (b₁ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q := by
  simpa [sub_add_cancel] using
    (rel_b₁_add_of_box hk (by simpa [sub_add_cancel] using h0) h1 u p q).symm

private lemma rel_b₂_add_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (h1 : HasBoxSupp₂ M N a b₁ (b₂ + 1) c₁ c₂ k) (h0 : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k)
    (u p q : ℂ) :
    b₂ * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ u k p q =
      dtLinOp b₂ 0 0 1 k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) u p q :=
  f22_mul_eq_dtLinOp_of_box b₂ b₂ 0 0 1 hk h1 h0 (baseCoeff₂_b₂_add a b₁ b₂ c₁ c₂) u p q

private lemma rel_b₂_sub_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (h0 : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k) (h1 : HasBoxSupp₂ M N a b₁ (b₂ - 1) c₁ c₂ k)
    (u p q : ℂ) :
    dtLinOp (b₂ - 1) 0 0 1 k
        (fun v r s ↦ discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ v k r s) u p q =
      (b₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q := by
  simpa [sub_add_cancel] using
    (rel_b₂_add_of_box hk (by simpa [sub_add_cancel] using h0) h1 u p q).symm

private lemma rel_c₁_sub_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0)
    (h1 : HasBoxSupp₂ M N a b₁ b₂ (c₁ - 1) c₂ k) (h0 : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k)
    (u p q : ℂ) :
    (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ u k p q =
      dtLinOp (c₁ - 1) 0 1 0 k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) u p q :=
  f22_mul_eq_dtLinOp_of_box (c₁ - 1) (c₁ - 1) 0 1 0 hk h1 h0
    (baseCoeff₂_c₁_sub a b₁ b₂ hc₁ c₂) u p q

private lemma rel_c₁_add_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0)
    (h0 : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k) (h1 : HasBoxSupp₂ M N a b₁ b₂ (c₁ + 1) c₂ k)
    (u p q : ℂ) :
    dtLinOp c₁ 0 1 0 k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ v k r s) u p q =
      c₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q := by
  simpa [add_sub_cancel_right] using
    (rel_c₁_sub_of_box hk (fun m ↦ by simpa [add_sub_cancel_right] using hc₁ m)
      (by simpa [add_sub_cancel_right] using h0) h1 u p q).symm

private lemma rel_c₂_sub_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0)
    (h1 : HasBoxSupp₂ M N a b₁ b₂ c₁ (c₂ - 1) k) (h0 : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k)
    (u p q : ℂ) :
    (c₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) u k p q =
      dtLinOp (c₂ - 1) 0 0 1 k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) u p q :=
  f22_mul_eq_dtLinOp_of_box (c₂ - 1) (c₂ - 1) 0 0 1 hk h1 h0
    (baseCoeff₂_c₂_sub a b₁ b₂ c₁ hc₂) u p q

private lemma rel_c₂_add_of_box {a b₁ b₂ c₁ c₂ : ℂ} {k M N : ℕ} (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0)
    (h0 : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k) (h1 : HasBoxSupp₂ M N a b₁ b₂ c₁ (c₂ + 1) k)
    (u p q : ℂ) :
    dtLinOp c₂ 0 0 1 k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) v k r s) u p q =
      c₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q := by
  simpa [add_sub_cancel_right] using
    (rel_c₂_sub_of_box hk (fun n ↦ by simpa [add_sub_cancel_right] using hc₂ n)
      (by simpa [add_sub_cancel_right] using h0) h1 u p q).symm

private lemma dt_combine {k : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ t x y : ℂ} (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ s₁ s₂ : ℂ)
    (h1 : ∀ u p q : ℂ,
      s₁ * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k p q =
        dtLinOp α₁ β₁ γ₁ δ₁ k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) u p q)
    (h2 : ∀ u p q : ℂ,
      dtLinOp α₂ β₂ γ₂ δ₂ k (fun v r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ v k r s) u p q =
        s₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q) :
    s₁ * s₂ * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t k x y -
      dtLinOp α₁ β₁ γ₁ δ₁ k (dtLinOp α₂ β₂ γ₂ δ₂ k
        (fun u r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s)) t x y = 0 := by
  have h2' : dtLinOp α₂ β₂ γ₂ δ₂ k (fun u r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s) =
      fun u r s ↦ s₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s :=
    funext fun u ↦ funext fun p ↦ funext fun q ↦ h2 u p q
  rw [h2', dtLinOp_const_mul, ← h1 t x y]; ring

private lemma dt_combine_comm {k M N : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ t x y : ℂ} (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ s₁ s₂ : ℂ) (hk : 1 ≤ k)
    (hsupp : HasBoxSupp₂ M N a b₁ b₂ c₁ c₂ k)
    (h1 : ∀ u p q : ℂ,
      s₁ * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k p q =
        dtLinOp α₁ β₁ γ₁ δ₁ k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) u p q)
    (h2 : ∀ u p q : ℂ,
      s₂ * discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k p q =
        dtLinOp α₂ β₂ γ₂ δ₂ k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) u p q) :
    s₁ * dtLinOp α₂ β₂ γ₂ δ₂ k
        (fun u r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s) t x y -
      s₂ * dtLinOp α₁ β₁ γ₁ δ₁ k
        (fun u r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s) t x y = 0 := by
  have h1' : (fun u r s ↦ s₁ * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s) =
      dtLinOp α₁ β₁ γ₁ δ₁ k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) :=
    funext fun u ↦ funext fun p ↦ funext fun q ↦ h1 u p q
  have h2' : (fun u r s ↦ s₂ * discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s) =
      dtLinOp α₂ β₂ γ₂ δ₂ k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) :=
    funext fun u ↦ funext fun p ↦ funext fun q ↦ h2 u p q
  rw [← dtLinOp_const_mul, ← dtLinOp_const_mul, h1', h2',
    f22_dtLinOp_comm_of_box α₂ β₂ γ₂ δ₂ α₁ β₁ γ₁ δ₁ hk hsupp t x y, sub_self]

private lemma dt_combine_swap {k M N : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ t x y : ℂ} (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ s₁ s₂ : ℂ) (hk : 1 ≤ k)
    (hsupp₁ : HasBoxSupp₂ M N a₁ b₁₁ b₂₁ c₁₁ c₂₁ k)
    (h1 : ∀ u p q : ℂ,
      dtLinOp α₁ β₁ γ₁ δ₁ k (fun v r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ v k r s) u p q =
        s₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)
    (h2 : ∀ u p q : ℂ,
      s₂ * discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k p q =
        dtLinOp α₂ β₂ γ₂ δ₂ k (fun v r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ v k r s) u p q) :
    dtLinOp α₁ β₁ γ₁ δ₁ k (dtLinOp α₂ β₂ γ₂ δ₂ k
        (fun u r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s)) t x y -
      s₂ * s₁ * discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ t k x y = 0 := by
  have h1' : dtLinOp α₁ β₁ γ₁ δ₁ k (fun u r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s) =
      fun u r s ↦ s₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s :=
    funext fun u ↦ funext fun p ↦ funext fun q ↦ h1 u p q
  rw [f22_dtLinOp_comm_of_box α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ hk hsupp₁ t x y,
    h1', dtLinOp_const_mul, ← h2 t x y]; ring

private lemma dt_combine_rev {k : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ t x y : ℂ} (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ s₁ s₂ : ℂ)
    (h1 : ∀ u p q : ℂ,
      dtLinOp α₁ β₁ γ₁ δ₁ k (fun v r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ v k r s) u p q =
        s₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)
    (h2 : ∀ u p q : ℂ,
      dtLinOp α₂ β₂ γ₂ δ₂ k (fun v r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ v k r s) u p q =
        s₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q) :
    s₂ * dtLinOp α₁ β₁ γ₁ δ₁ k
        (fun u r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s) t x y -
      s₁ * dtLinOp α₂ β₂ γ₂ δ₂ k
        (fun u r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s) t x y = 0 := by
  rw [h1 t x y, h2 t x y]; ring

/-! ### Section 2: First-Order `(Θ_t, θ, φ)` Relations for `a = -((L + 1 : ℕ) : ℂ)` -/

/-- First-order relation (1) for `a = -(L + 1)` and arbitrary `t : ℂ`:
`a ℱ₂⁽²⁾(a + 1) = (a + (1/k) Θ_t) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_a_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t k x y =
      discreteShiftTheta (-((L + 1 : ℕ) : ℂ)) k
        (fun u ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u k x y) t := by
  rw [dtLinOp_discrete_f22]
  exact rel_a_add_of_box hk (hasBoxSupp₂_neg_nat_a_add L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k) t x y

/-- First-order relation (2) for `a = -(L + 1)` and arbitrary `t : ℂ`:
`(a - 1 + (1/k) Θ_t) ℱ₂⁽²⁾(a - 1) = (a - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_a_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    discreteShiftTheta (-((L + 1 : ℕ) : ℂ) - 1) k
        (fun u ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u k x y) t =
      (-((L + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t k x y := by
  rw [dtLinOp_discrete_f22]
  exact rel_a_sub_of_box hk (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_sub L b₁ b₂ c₁ c₂ k) t x y

/-- First-order relation (3) for `a = -(L + 1)` and arbitrary `t : ℂ`:
`b₁ ℱ₂⁽²⁾(b₁ + 1) = (b₁ + θ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    b₁ * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t k x y =
      eulerShiftTheta b₁
        (fun p q ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t k p q) x y := by
  rw [dtLinOp_theta_f22]
  exact rel_b₁_add_of_box hk (hasBoxSupp₂_neg_nat_a_self L (b₁ + 1) b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k) t x y

/-- First-order relation (4) for `a = -(L + 1)` and arbitrary `t : ℂ`:
`(b₁ - 1 + θ) ℱ₂⁽²⁾(b₁ - 1) = (b₁ - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    eulerShiftTheta (b₁ - 1)
        (fun p q ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t k p q) x y =
      (b₁ - 1) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t k x y := by
  rw [dtLinOp_theta_f22]
  exact rel_b₁_sub_of_box hk (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L (b₁ - 1) b₂ c₁ c₂ k) t x y

/-- First-order relation (5) for `a = -(L + 1)` and arbitrary `t : ℂ`:
`b₂ ℱ₂⁽²⁾(b₂ + 1) = (b₂ + φ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    b₂ * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t k x y =
      eulerShiftPhi b₂
        (fun p q ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t k p q) x y := by
  rw [dtLinOp_phi_f22]
  exact rel_b₂_add_of_box hk (hasBoxSupp₂_neg_nat_a_self L b₁ (b₂ + 1) c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k) t x y

/-- First-order relation (6) for `a = -(L + 1)` and arbitrary `t : ℂ`:
`(b₂ - 1 + φ) ℱ₂⁽²⁾(b₂ - 1) = (b₂ - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    eulerShiftPhi (b₂ - 1)
        (fun p q ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t k p q) x y =
      (b₂ - 1) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t k x y := by
  rw [dtLinOp_phi_f22]
  exact rel_b₂_sub_of_box hk (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ (b₂ - 1) c₁ c₂ k) t x y

/-- First-order relation (7) for `a = -(L + 1)` and arbitrary `t : ℂ`:
`(c₁ - 1) ℱ₂⁽²⁾(c₁ - 1) = (c₁ - 1 + θ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    (c₁ - 1) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t k x y =
      eulerShiftTheta (c₁ - 1)
        (fun p q ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t k p q) x y := by
  rw [dtLinOp_theta_f22]
  exact rel_c₁_sub_of_box hk hc₁ (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ (c₁ - 1) c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k) t x y

/-- First-order relation (8) for `a = -(L + 1)` and arbitrary `t : ℂ`:
`(c₁ + θ) ℱ₂⁽²⁾(c₁ + 1) = c₁ ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta c₁
        (fun p q ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t k p q) x y =
      c₁ * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t k x y := by
  rw [dtLinOp_theta_f22]
  exact rel_c₁_add_of_box hk hc₁ (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ (c₁ + 1) c₂ k) t x y

/-- First-order relation (9) for `a = -(L + 1)` and arbitrary `t : ℂ`:
`(c₂ - 1) ℱ₂⁽²⁾(c₂ - 1) = (c₂ - 1 + φ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (c₂ - 1) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t k x y =
      eulerShiftPhi (c₂ - 1)
        (fun p q ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t k p q) x y := by
  rw [dtLinOp_phi_f22]
  exact rel_c₂_sub_of_box hk hc₂ (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ (c₂ - 1) k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k) t x y

/-- First-order relation (10) for `a = -(L + 1)` and arbitrary `t : ℂ`:
`(c₂ + φ) ℱ₂⁽²⁾(c₂ + 1) = c₂ ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi c₂
        (fun p q ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t k p q) x y =
      c₂ * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ t k x y := by
  rw [dtLinOp_phi_f22]
  exact rel_c₂_add_of_box hk hc₂ (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ (c₂ + 1) k) t x y

/-! ### Section 3: First-Order `(Θ_t, θ, φ)` Relations for `b₁ = -(M + 1), b₂ = -(N + 1)` -/

/-- First-order relation (1) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`:
`a ℱ₂⁽²⁾(a + 1) = (a + (1/k) Θ_t) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_a_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    a * discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y =
      discreteShiftTheta a k (fun u ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k x y) t := by
  rw [dtLinOp_discrete_f22]
  exact rel_a_add_of_box hk (hasBoxSupp₂_neg_nat_b_self (a + 1) M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) t x y

/-- First-order relation (2) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`:
`(a - 1 + (1/k) Θ_t) ℱ₂⁽²⁾(a - 1) = (a - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_a_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    discreteShiftTheta (a - 1) k (fun u ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k x y) t =
      (a - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y := by
  rw [dtLinOp_discrete_f22]
  exact rel_a_sub_of_box hk (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self (a - 1) M N c₁ c₂ k) t x y

/-- First-order relation (3) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`:
`b₁ ℱ₂⁽²⁾(b₁ + 1) = (b₁ + θ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    -((M + 1 : ℕ) : ℂ) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y =
      eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k p q) x y := by
  rw [dtLinOp_theta_f22]
  exact rel_b₁_add_of_box hk (hasBoxSupp₂_neg_nat_b₁_add a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) t x y

/-- First-order relation (4) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`:
`(b₁ - 1 + θ) ℱ₂⁽²⁾(b₁ - 1) = (b₁ - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k p q) x y =
      (-((M + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y := by
  rw [dtLinOp_theta_f22]
  exact rel_b₁_sub_of_box hk (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b₁_sub a M N c₁ c₂ k) t x y

/-- First-order relation (5) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`:
`b₂ ℱ₂⁽²⁾(b₂ + 1) = (b₂ + φ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    -((N + 1 : ℕ) : ℂ) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t k x y =
      eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k p q) x y := by
  rw [dtLinOp_phi_f22]
  exact rel_b₂_add_of_box hk (hasBoxSupp₂_neg_nat_b₂_add a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) t x y

/-- First-order relation (6) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`:
`(b₂ - 1 + φ) ℱ₂⁽²⁾(b₂ - 1) = (b₂ - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂ t k p q) x y =
      (-((N + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y := by
  rw [dtLinOp_phi_f22]
  exact rel_b₂_sub_of_box hk (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b₂_sub a M N c₁ c₂ k) t x y

/-- First-order relation (7) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`:
`(c₁ - 1) ℱ₂⁽²⁾(c₁ - 1) = (c₁ - 1 + θ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    (c₁ - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂ t k x y =
      eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k p q) x y := by
  rw [dtLinOp_theta_f22]
  exact rel_c₁_sub_of_box hk hc₁ (hasBoxSupp₂_neg_nat_b_self a M N (c₁ - 1) c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) t x y

/-- First-order relation (8) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`:
`(c₁ + θ) ℱ₂⁽²⁾(c₁ + 1) = c₁ ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ t k p q) x y =
      c₁ * discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y := by
  rw [dtLinOp_theta_f22]
  exact rel_c₁_add_of_box hk hc₁ (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N (c₁ + 1) c₂ k) t x y

/-- First-order relation (9) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`:
`(c₂ - 1) ℱ₂⁽²⁾(c₂ - 1) = (c₂ - 1 + φ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (c₂ - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1) t k x y =
      eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k p q) x y := by
  rw [dtLinOp_phi_f22]
  exact rel_c₂_sub_of_box hk hc₂ (hasBoxSupp₂_neg_nat_b_self a M N c₁ (c₂ - 1) k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) t x y

/-- First-order relation (10) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`:
`(c₂ + φ) ℱ₂⁽²⁾(c₂ + 1) = c₂ ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ) (k : ℕ)
    (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) t k p q) x y =
      c₂ * discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y := by
  rw [dtLinOp_phi_f22]
  exact rel_c₂_add_of_box hk hc₂ (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ (c₂ + 1) k) t x y

/-! ### Section 4: Combined `(Θ_t, θ, φ)` Recursions for `a = -((L + 1 : ℕ) : ℂ)` -/

private lemma rel_a_add_a {L k : ℕ} (hk : 1 ≤ k) {b₁ b₂ c₁ c₂ : ℂ} (u p q : ℂ) :
    -((L + 1 : ℕ) : ℂ) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ u k p q =
      dtLinOp (-((L + 1 : ℕ) : ℂ)) 1 0 0 k
        (fun v r s ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ v k r s) u p q :=
  rel_a_add_of_box hk (hasBoxSupp₂_neg_nat_a_add L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k) u p q

private lemma rel_a_sub_a {L k : ℕ} (hk : 1 ≤ k) {b₁ b₂ c₁ c₂ : ℂ} (u p q : ℂ) :
    dtLinOp (-((L + 1 : ℕ) : ℂ) - 1) 1 0 0 k
        (fun v r s ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ v k r s) u p q =
      (-((L + 1 : ℕ) : ℂ) - 1) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u k p q :=
  rel_a_sub_of_box hk (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_sub L b₁ b₂ c₁ c₂ k) u p q

private lemma rel_b₁_add_a {L k : ℕ} (hk : 1 ≤ k) {b₁ b₂ c₁ c₂ : ℂ} (u p q : ℂ) :
    b₁ * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ u k p q =
      dtLinOp b₁ 0 1 0 k
        (fun v r s ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ v k r s) u p q :=
  rel_b₁_add_of_box hk (hasBoxSupp₂_neg_nat_a_self L (b₁ + 1) b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k) u p q

private lemma rel_b₁_sub_a {L k : ℕ} (hk : 1 ≤ k) {b₁ b₂ c₁ c₂ : ℂ} (u p q : ℂ) :
    dtLinOp (b₁ - 1) 0 1 0 k
        (fun v r s ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ v k r s) u p q =
      (b₁ - 1) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u k p q :=
  rel_b₁_sub_of_box hk (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L (b₁ - 1) b₂ c₁ c₂ k) u p q

private lemma rel_b₂_add_a {L k : ℕ} (hk : 1 ≤ k) {b₁ b₂ c₁ c₂ : ℂ} (u p q : ℂ) :
    b₂ * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ u k p q =
      dtLinOp b₂ 0 0 1 k
        (fun v r s ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ v k r s) u p q :=
  rel_b₂_add_of_box hk (hasBoxSupp₂_neg_nat_a_self L b₁ (b₂ + 1) c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k) u p q

private lemma rel_b₂_sub_a {L k : ℕ} (hk : 1 ≤ k) {b₁ b₂ c₁ c₂ : ℂ} (u p q : ℂ) :
    dtLinOp (b₂ - 1) 0 0 1 k
        (fun v r s ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ v k r s) u p q =
      (b₂ - 1) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u k p q :=
  rel_b₂_sub_of_box hk (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ (b₂ - 1) c₁ c₂ k) u p q

private lemma rel_c₁_sub_a {L k : ℕ} (hk : 1 ≤ k) {b₁ b₂ c₁ c₂ : ℂ}
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (u p q : ℂ) :
    (c₁ - 1) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ u k p q =
      dtLinOp (c₁ - 1) 0 1 0 k
        (fun v r s ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ v k r s) u p q :=
  rel_c₁_sub_of_box hk hc₁ (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ (c₁ - 1) c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k) u p q

private lemma rel_c₁_add_a {L k : ℕ} (hk : 1 ≤ k) {b₁ b₂ c₁ c₂ : ℂ}
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (u p q : ℂ) :
    dtLinOp c₁ 0 1 0 k
        (fun v r s ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ v k r s) u p q =
      c₁ * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u k p q :=
  rel_c₁_add_of_box hk hc₁ (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ (c₁ + 1) c₂ k) u p q

private lemma rel_c₂_sub_a {L k : ℕ} (hk : 1 ≤ k) {b₁ b₂ c₁ c₂ : ℂ}
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (u p q : ℂ) :
    (c₂ - 1) * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) u k p q =
      dtLinOp (c₂ - 1) 0 0 1 k
        (fun v r s ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ v k r s) u p q :=
  rel_c₂_sub_of_box hk hc₂ (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ (c₂ - 1) k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k) u p q

private lemma rel_c₂_add_a {L k : ℕ} (hk : 1 ≤ k) {b₁ b₂ c₁ c₂ : ℂ}
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (u p q : ℂ) :
    dtLinOp c₂ 0 0 1 k
        (fun v r s ↦ discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) v k r s) u p q =
      c₂ * discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ c₂ u k p q :=
  rel_c₂_add_of_box hk hc₂ (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ (c₂ + 1) k) u p q

/-- Combined recursion (1) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(a - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_a_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t k x y -
      discreteShiftTheta (-((L + 1 : ℕ) : ℂ)) k
        (discreteShiftTheta (-((L + 1 : ℕ) : ℂ) - 1) k (fun u ↦
          discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u k x y)) t = 0 := by
  rw [dtLinOp_discrete_discrete]
  exact dt_combine _ 1 0 0 _ 1 0 0 _ _ (rel_a_add_a hk) (rel_a_sub_a hk)

/-- Combined recursion (2) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(b₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * (b₁ - 1) *
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t k x y -
      discreteShiftTheta (-((L + 1 : ℕ) : ℂ)) k (fun u ↦ eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ u k p q) x y) t = 0 := by
  rw [dtLinOp_discrete_theta]
  exact dt_combine _ 1 0 0 _ 0 1 0 _ _ (rel_a_add_a hk) (rel_b₁_sub_a hk)

/-- Combined recursion (3) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(b₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * (b₂ - 1) *
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t k x y -
      discreteShiftTheta (-((L + 1 : ℕ) : ℂ)) k (fun u ↦ eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ u k p q) x y) t = 0 := by
  rw [dtLinOp_discrete_phi]
  exact dt_combine _ 1 0 0 _ 0 0 1 _ _ (rel_a_add_a hk) (rel_b₂_sub_a hk)

/-- Combined recursion (4) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * c₁ *
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t k x y -
      discreteShiftTheta (-((L + 1 : ℕ) : ℂ)) k (fun u ↦ eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ u k p q) x y) t = 0 := by
  rw [dtLinOp_discrete_theta]
  exact dt_combine _ 1 0 0 _ 0 1 0 _ _ (rel_a_add_a hk) (rel_c₁_add_a hk hc₁)

/-- Combined recursion (5) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * c₂ *
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t k x y -
      discreteShiftTheta (-((L + 1 : ℕ) : ℂ)) k (fun u ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) u k p q) x y) t = 0 := by
  rw [dtLinOp_discrete_phi]
  exact dt_combine _ 1 0 0 _ 0 0 1 _ _ (rel_a_add_a hk) (rel_c₂_add_a hk hc₂)

/-- Combined recursion (6) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(b₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t k p q) x y -
      b₁ * discreteShiftTheta (-((L + 1 : ℕ) : ℂ)) k (fun u ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ u k x y) t = 0 := by
  rw [dtLinOp_theta_f22,
    dtLinOp_discrete_f22]
  exact dt_combine_comm _ 1 0 0 _ 0 1 0 _ _ hk (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (rel_a_add_a hk) (rel_b₁_add_a hk)

/-- Combined recursion (7) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(b₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t k p q) x y -
      b₂ * discreteShiftTheta (-((L + 1 : ℕ) : ℂ)) k (fun u ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ u k x y) t = 0 := by
  rw [dtLinOp_phi_f22,
    dtLinOp_discrete_f22]
  exact dt_combine_comm _ 1 0 0 _ 0 0 1 _ _ hk (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (rel_a_add_a hk) (rel_b₂_add_a hk)

/-- Combined recursion (8) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t k p q) x y -
      (c₁ - 1) * discreteShiftTheta (-((L + 1 : ℕ) : ℂ)) k (fun u ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ u k x y) t = 0 := by
  rw [dtLinOp_theta_f22,
    dtLinOp_discrete_f22]
  exact dt_combine_comm _ 1 0 0 _ 0 1 0 _ _ hk (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (rel_a_add_a hk) (rel_c₁_sub_a hk hc₁)

/-- Combined recursion (9) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    -((L + 1 : ℕ) : ℂ) * eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) + 1) b₁ b₂ c₁ c₂ t k p q) x y -
      (c₂ - 1) * discreteShiftTheta (-((L + 1 : ℕ) : ℂ)) k (fun u ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) u k x y) t = 0 := by
  rw [dtLinOp_phi_f22,
    dtLinOp_discrete_f22]
  exact dt_combine_comm _ 1 0 0 _ 0 0 1 _ _ hk (hasBoxSupp₂_neg_nat_a_self L b₁ b₂ c₁ c₂ k)
    (rel_a_add_a hk) (rel_c₂_sub_a hk hc₂)

/-- Combined recursion (10) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(b₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteShiftTheta (-((L + 1 : ℕ) : ℂ) - 1) k (fun u ↦ eulerShiftTheta b₁ (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u k p q) x y) t -
      b₁ * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) (b₁ + 1) b₂ c₁ c₂ t k x y = 0 := by
  rw [dtLinOp_discrete_theta]
  exact dt_combine_swap _ 1 0 0 _ 0 1 0 _ _ hk (hasBoxSupp₂_neg_nat_a_sub L b₁ b₂ c₁ c₂ k)
    (rel_a_sub_a hk) (rel_b₁_add_a hk)

/-- Combined recursion (11) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(b₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteShiftTheta (-((L + 1 : ℕ) : ℂ) - 1) k (fun u ↦ eulerShiftPhi b₂ (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u k p q) x y) t -
      b₂ * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ + 1) c₁ c₂ t k x y = 0 := by
  rw [dtLinOp_discrete_phi]
  exact dt_combine_swap _ 1 0 0 _ 0 0 1 _ _ hk (hasBoxSupp₂_neg_nat_a_sub L b₁ b₂ c₁ c₂ k)
    (rel_a_sub_a hk) (rel_b₂_add_a hk)

/-- Combined recursion (12) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    discreteShiftTheta (-((L + 1 : ℕ) : ℂ) - 1) k (fun u ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u k p q) x y) t -
      (c₁ - 1) * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ - 1) c₂ t k x y = 0 := by
  rw [dtLinOp_discrete_theta]
  exact dt_combine_swap _ 1 0 0 _ 0 1 0 _ _ hk (hasBoxSupp₂_neg_nat_a_sub L b₁ b₂ c₁ c₂ k)
    (rel_a_sub_a hk) (rel_c₁_sub_a hk hc₁)

/-- Combined recursion (13) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    discreteShiftTheta (-((L + 1 : ℕ) : ℂ) - 1) k (fun u ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u k p q) x y) t -
      (c₂ - 1) * (-((L + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ - 1) t k x y = 0 := by
  rw [dtLinOp_discrete_phi]
  exact dt_combine_swap _ 1 0 0 _ 0 0 1 _ _ hk (hasBoxSupp₂_neg_nat_a_sub L b₁ b₂ c₁ c₂ k)
    (rel_a_sub_a hk) (rel_c₂_sub_a hk hc₂)

/-- Combined recursion (14) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(b₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₁_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    (b₁ - 1) * discreteShiftTheta (-((L + 1 : ℕ) : ℂ) - 1) k (fun u ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u k x y) t -
      (-((L + 1 : ℕ) : ℂ) - 1) * eulerShiftTheta (b₁ - 1) (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) (b₁ - 1) b₂ c₁ c₂ t k p q) x y = 0 := by
  rw [dtLinOp_discrete_f22,
    dtLinOp_theta_f22]
  exact dt_combine_rev _ 1 0 0 _ 0 1 0 _ _ (rel_a_sub_a hk) (rel_b₁_sub_a hk)

/-- Combined recursion (15) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(b₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₂_sub_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    (b₂ - 1) * discreteShiftTheta (-((L + 1 : ℕ) : ℂ) - 1) k (fun u ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u k x y) t -
      (-((L + 1 : ℕ) : ℂ) - 1) * eulerShiftPhi (b₂ - 1) (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ (b₂ - 1) c₁ c₂ t k p q) x y = 0 := by
  rw [dtLinOp_discrete_f22,
    dtLinOp_phi_f22]
  exact dt_combine_rev _ 1 0 0 _ 0 0 1 _ _ (rel_a_sub_a hk) (rel_b₂_sub_a hk)

/-- Combined recursion (16) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₁_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * discreteShiftTheta (-((L + 1 : ℕ) : ℂ) - 1) k (fun u ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u k x y) t -
      (-((L + 1 : ℕ) : ℂ) - 1) * eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ (c₁ + 1) c₂ t k p q) x y = 0 := by
  rw [dtLinOp_discrete_f22,
    dtLinOp_theta_f22]
  exact dt_combine_rev _ 1 0 0 _ 0 1 0 _ _ (rel_a_sub_a hk) (rel_c₁_add_a hk hc₁)

/-- Combined recursion (17) for `a = -(L + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₂_add_of_neg_nat_a (L : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * discreteShiftTheta (-((L + 1 : ℕ) : ℂ) - 1) k (fun u ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ) - 1) b₁ b₂ c₁ c₂ u k x y) t -
      (-((L + 1 : ℕ) : ℂ) - 1) * eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₂ (-((L + 1 : ℕ) : ℂ)) b₁ b₂ c₁ (c₂ + 1) t k p q) x y = 0 := by
  rw [dtLinOp_discrete_f22,
    dtLinOp_phi_f22]
  exact dt_combine_rev _ 1 0 0 _ 0 0 1 _ _ (rel_a_sub_a hk) (rel_c₂_add_a hk hc₂)

/-! ### Section 5: Combined `(Θ_t, θ, φ)` Recursions for `b₁ = -(M + 1), b₂ = -(N + 1)` -/

private lemma rel_a_add_b {M N k : ℕ} (hk : 1 ≤ k) {a c₁ c₂ : ℂ} (u p q : ℂ) :
    a * discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q =
      dtLinOp a 1 0 0 k (fun v r s ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ v k r s) u p q :=
  rel_a_add_of_box hk (hasBoxSupp₂_neg_nat_b_self (a + 1) M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) u p q

private lemma rel_a_sub_b {M N k : ℕ} (hk : 1 ≤ k) {a c₁ c₂ : ℂ} (u p q : ℂ) :
    dtLinOp (a - 1) 1 0 0 k (fun v r s ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ v k r s) u p q =
      (a - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q :=
  rel_a_sub_of_box hk (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self (a - 1) M N c₁ c₂ k) u p q

private lemma rel_b₁_add_b {M N k : ℕ} (hk : 1 ≤ k) {a c₁ c₂ : ℂ} (u p q : ℂ) :
    -((M + 1 : ℕ) : ℂ) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q =
      dtLinOp (-((M + 1 : ℕ) : ℂ)) 0 1 0 k (fun v r s ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ v k r s) u p q :=
  rel_b₁_add_of_box hk (hasBoxSupp₂_neg_nat_b₁_add a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) u p q

private lemma rel_b₁_sub_b {M N k : ℕ} (hk : 1 ≤ k) {a c₁ c₂ : ℂ} (u p q : ℂ) :
    dtLinOp (-((M + 1 : ℕ) : ℂ) - 1) 0 1 0 k (fun v r s ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ v k r s) u p q =
      (-((M + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q :=
  rel_b₁_sub_of_box hk (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b₁_sub a M N c₁ c₂ k) u p q

private lemma rel_b₂_add_b {M N k : ℕ} (hk : 1 ≤ k) {a c₁ c₂ : ℂ} (u p q : ℂ) :
    -((N + 1 : ℕ) : ℂ) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ u k p q =
      dtLinOp (-((N + 1 : ℕ) : ℂ)) 0 0 1 k (fun v r s ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ v k r s) u p q :=
  rel_b₂_add_of_box hk (hasBoxSupp₂_neg_nat_b₂_add a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) u p q

private lemma rel_b₂_sub_b {M N k : ℕ} (hk : 1 ≤ k) {a c₁ c₂ : ℂ} (u p q : ℂ) :
    dtLinOp (-((N + 1 : ℕ) : ℂ) - 1) 0 0 1 k (fun v r s ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂ v k r s) u p q =
      (-((N + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q :=
  rel_b₂_sub_of_box hk (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b₂_sub a M N c₁ c₂ k) u p q

private lemma rel_c₁_sub_b {M N k : ℕ} (hk : 1 ≤ k) {a c₁ c₂ : ℂ}
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (u p q : ℂ) :
    (c₁ - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂ u k p q =
      dtLinOp (c₁ - 1) 0 1 0 k (fun v r s ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ v k r s) u p q :=
  rel_c₁_sub_of_box hk hc₁ (hasBoxSupp₂_neg_nat_b_self a M N (c₁ - 1) c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) u p q

private lemma rel_c₁_add_b {M N k : ℕ} (hk : 1 ≤ k) {a c₁ c₂ : ℂ}
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (u p q : ℂ) :
    dtLinOp c₁ 0 1 0 k (fun v r s ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ v k r s) u p q =
      c₁ * discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q :=
  rel_c₁_add_of_box hk hc₁ (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N (c₁ + 1) c₂ k) u p q

private lemma rel_c₂_sub_b {M N k : ℕ} (hk : 1 ≤ k) {a c₁ c₂ : ℂ}
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (u p q : ℂ) :
    (c₂ - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1) u k p q =
      dtLinOp (c₂ - 1) 0 0 1 k (fun v r s ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ v k r s) u p q :=
  rel_c₂_sub_of_box hk hc₂ (hasBoxSupp₂_neg_nat_b_self a M N c₁ (c₂ - 1) k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) u p q

private lemma rel_c₂_add_b {M N k : ℕ} (hk : 1 ≤ k) {a c₁ c₂ : ℂ}
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (u p q : ℂ) :
    dtLinOp c₂ 0 0 1 k (fun v r s ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) v k r s) u p q =
      c₂ * discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q :=
  rel_c₂_add_of_box hk hc₂ (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ (c₂ + 1) k) u p q

/-- Combined recursion (1) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(a - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_a_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    a * (a - 1) *
        discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y -
      discreteShiftTheta a k (discreteShiftTheta (a - 1) k (fun u ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k x y))
        t = 0 := by
  rw [dtLinOp_discrete_discrete]
  exact dt_combine a 1 0 0 (a - 1) 1 0 0 a (a - 1) (rel_a_add_b hk) (rel_a_sub_b hk)

/-- Combined recursion (2) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(b₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    a * (-((M + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y -
      discreteShiftTheta a k (fun u ↦ eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q)
        x y) t = 0 := by
  rw [dtLinOp_discrete_theta]
  exact dt_combine a 1 0 0 _ 0 1 0 a _ (rel_a_add_b hk) (rel_b₁_sub_b hk)

/-- Combined recursion (3) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(b₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    a * (-((N + 1 : ℕ) : ℂ) - 1) *
        discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y -
      discreteShiftTheta a k (fun u ↦ eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂ u k p q)
        x y) t = 0 := by
  rw [dtLinOp_discrete_phi]
  exact dt_combine a 1 0 0 _ 0 0 1 a _ (rel_a_add_b hk) (rel_b₂_sub_b hk)

/-- Combined recursion (4) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    a * c₁ *
        discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y -
      discreteShiftTheta a k (fun u ↦ eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ u k p q)
        x y) t = 0 := by
  rw [dtLinOp_discrete_theta]
  exact dt_combine a 1 0 0 c₁ 0 1 0 a c₁ (rel_a_add_b hk) (rel_c₁_add_b hk hc₁)

/-- Combined recursion (5) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    a * c₂ *
        discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y -
      discreteShiftTheta a k (fun u ↦ eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) u k p q)
        x y) t = 0 := by
  rw [dtLinOp_discrete_phi]
  exact dt_combine a 1 0 0 c₂ 0 0 1 a c₂ (rel_a_add_b hk) (rel_c₂_add_b hk hc₂)

/-- Combined recursion (6) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(b₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    a * eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k p q) x y -
      -((M + 1 : ℕ) : ℂ) * discreteShiftTheta a k (fun u ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k x y)
        t = 0 := by
  rw [dtLinOp_theta_f22,
    dtLinOp_discrete_f22]
  exact dt_combine_comm a 1 0 0 _ 0 1 0 a _ hk (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (rel_a_add_b hk) (rel_b₁_add_b hk)

/-- Combined recursion (7) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(b₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    a * eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k p q) x y -
      -((N + 1 : ℕ) : ℂ) * discreteShiftTheta a k (fun u ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ u k x y)
        t = 0 := by
  rw [dtLinOp_phi_f22,
    dtLinOp_discrete_f22]
  exact dt_combine_comm a 1 0 0 _ 0 0 1 a _ hk (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k)
    (rel_a_add_b hk) (rel_b₂_add_b hk)

/-- Combined recursion (8) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    a * eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k p q) x y -
      (c₁ - 1) * discreteShiftTheta a k (fun u ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂ u k x y)
        t = 0 := by
  rw [dtLinOp_theta_f22,
    dtLinOp_discrete_f22]
  exact dt_combine_comm a 1 0 0 (c₁ - 1) 0 1 0 a (c₁ - 1) hk
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) (rel_a_add_b hk) (rel_c₁_sub_b hk hc₁)

/-- Combined recursion (9) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a + 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    a * eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₂ (a + 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k p q) x y -
      (c₂ - 1) * discreteShiftTheta a k (fun u ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1) u k x y)
        t = 0 := by
  rw [dtLinOp_phi_f22,
    dtLinOp_discrete_f22]
  exact dt_combine_comm a 1 0 0 (c₂ - 1) 0 0 1 a (c₂ - 1) hk
    (hasBoxSupp₂_neg_nat_b_self a M N c₁ c₂ k) (rel_a_add_b hk) (rel_c₂_sub_b hk hc₂)

/-- Combined recursion (10) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(b₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteShiftTheta (a - 1) k (fun u ↦ eulerShiftTheta (-((M + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q)
        x y) t -
      -((M + 1 : ℕ) : ℂ) * (a - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ) + 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k x y = 0 := by
  rw [dtLinOp_discrete_theta]
  exact dt_combine_swap (a - 1) 1 0 0 _ 0 1 0 (a - 1) _ hk
    (hasBoxSupp₂_neg_nat_b_self (a - 1) M N c₁ c₂ k) (rel_a_sub_b hk) (rel_b₁_add_b hk)

/-- Combined recursion (11) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(b₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteShiftTheta (a - 1) k (fun u ↦ eulerShiftPhi (-((N + 1 : ℕ) : ℂ)) (fun p q ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q)
        x y) t -
      -((N + 1 : ℕ) : ℂ) * (a - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) + 1) c₁ c₂ t k x y = 0 := by
  rw [dtLinOp_discrete_phi]
  exact dt_combine_swap (a - 1) 1 0 0 _ 0 0 1 (a - 1) _ hk
    (hasBoxSupp₂_neg_nat_b_self (a - 1) M N c₁ c₂ k) (rel_a_sub_b hk) (rel_b₂_add_b hk)

/-- Combined recursion (12) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    discreteShiftTheta (a - 1) k (fun u ↦ eulerShiftTheta (c₁ - 1) (fun p q ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q)
        x y) t -
      (c₁ - 1) * (a - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ - 1) c₂ t k x y = 0 := by
  rw [dtLinOp_discrete_theta]
  exact dt_combine_swap (a - 1) 1 0 0 (c₁ - 1) 0 1 0 (a - 1) (c₁ - 1) hk
    (hasBoxSupp₂_neg_nat_b_self (a - 1) M N c₁ c₂ k) (rel_a_sub_b hk) (rel_c₁_sub_b hk hc₁)

/-- Combined recursion (13) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    discreteShiftTheta (a - 1) k (fun u ↦ eulerShiftPhi (c₂ - 1) (fun p q ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k p q)
        x y) t -
      (c₂ - 1) * (a - 1) *
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ - 1) t k x y = 0 := by
  rw [dtLinOp_discrete_phi]
  exact dt_combine_swap (a - 1) 1 0 0 (c₂ - 1) 0 0 1 (a - 1) (c₂ - 1) hk
    (hasBoxSupp₂_neg_nat_b_self (a - 1) M N c₁ c₂ k) (rel_a_sub_b hk) (rel_c₂_sub_b hk hc₂)

/-- Combined recursion (14) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(b₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₁_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    (-((M + 1 : ℕ) : ℂ) - 1) * discreteShiftTheta (a - 1) k (fun u ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k x y) t -
      (a - 1) * eulerShiftTheta (-((M + 1 : ℕ) : ℂ) - 1) (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ) - 1) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ t k p q)
        x y = 0 := by
  rw [dtLinOp_discrete_f22,
    dtLinOp_theta_f22]
  exact dt_combine_rev (a - 1) 1 0 0 _ 0 1 0 (a - 1) _ (rel_a_sub_b hk) (rel_b₁_sub_b hk)

/-- Combined recursion (15) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(b₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₂_sub_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    (-((N + 1 : ℕ) : ℂ) - 1) * discreteShiftTheta (a - 1) k (fun u ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k x y) t -
      (a - 1) * eulerShiftPhi (-((N + 1 : ℕ) : ℂ) - 1) (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ) - 1) c₁ c₂ t k p q)
        x y = 0 := by
  rw [dtLinOp_discrete_f22,
    dtLinOp_phi_f22]
  exact dt_combine_rev (a - 1) 1 0 0 _ 0 0 1 (a - 1) _ (rel_a_sub_b hk) (rel_b₂_sub_b hk)

/-- Combined recursion (16) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₁_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * discreteShiftTheta (a - 1) k (fun u ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k x y) t -
      (a - 1) * eulerShiftTheta c₁ (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) (c₁ + 1) c₂ t k p q)
        x y = 0 := by
  rw [dtLinOp_discrete_f22,
    dtLinOp_theta_f22]
  exact dt_combine_rev (a - 1) 1 0 0 c₁ 0 1 0 (a - 1) c₁ (rel_a_sub_b hk) (rel_c₁_add_b hk hc₁)

/-- Combined recursion (17) for `b₁ = -(M + 1)`, `b₂ = -(N + 1)` and arbitrary `t : ℂ`,
pairing `(a - 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₂_add_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * discreteShiftTheta (a - 1) k (fun u ↦
        discreteAppellF2₂ (a - 1) (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ c₂ u k x y) t -
      (a - 1) * eulerShiftPhi c₂ (fun p q ↦
        discreteAppellF2₂ a (-((M + 1 : ℕ) : ℂ)) (-((N + 1 : ℕ) : ℂ)) c₁ (c₂ + 1) t k p q)
        x y = 0 := by
  rw [dtLinOp_discrete_f22,
    dtLinOp_phi_f22]
  exact dt_combine_rev (a - 1) 1 0 0 c₂ 0 0 1 (a - 1) c₂ (rel_a_sub_b hk) (rel_c₂_add_b hk hc₂)

end Papers.arxiv_2401_06501

end
