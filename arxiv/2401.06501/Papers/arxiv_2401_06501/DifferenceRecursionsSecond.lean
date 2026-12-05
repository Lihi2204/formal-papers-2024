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

/-!
# Difference-Differential Recursion Relations for `ℱ₂⁽²⁾`

First-order `(Θ_t, θ, φ)` difference-differential relations and compiled second-order combined
difference-differential recursion relations for the second discrete Appell function `ℱ₂⁽²⁾`
(`arXiv:2401.06501v1`), proved under standard Lean axioms.

## Main declarations

- **First-order `(Θ_t, θ, φ)` difference-differential relations**:
  `discreteAppellF2₂_theta_rel_a_add`, `discreteAppellF2₂_theta_rel_a_sub`,
  `discreteAppellF2₂_theta_rel_b₁_add`, `discreteAppellF2₂_theta_rel_b₁_sub`,
  `discreteAppellF2₂_theta_rel_b₂_add`, `discreteAppellF2₂_theta_rel_b₂_sub`,
  `discreteAppellF2₂_theta_rel_c₁_sub`, `discreteAppellF2₂_theta_rel_c₁_add`,
  `discreteAppellF2₂_theta_rel_c₂_sub`, `discreteAppellF2₂_theta_rel_c₂_add`.
- **Combined `(Θ_t, θ, φ)` difference-differential recursion relations**:
  all 17 compiled recursions `discreteAppellF2₂_theta_rec_*`:
  `discreteAppellF2₂_theta_rec_a_add_a_sub`, `discreteAppellF2₂_theta_rec_a_add_b₁_sub`,
  `discreteAppellF2₂_theta_rec_a_add_b₂_sub`, `discreteAppellF2₂_theta_rec_a_add_c₁_add`,
  `discreteAppellF2₂_theta_rec_a_add_c₂_add`, `discreteAppellF2₂_theta_rec_a_add_b₁_add`,
  `discreteAppellF2₂_theta_rec_a_add_b₂_add`, `discreteAppellF2₂_theta_rec_a_add_c₁_sub`,
  `discreteAppellF2₂_theta_rec_a_add_c₂_sub`, `discreteAppellF2₂_theta_rec_a_sub_b₁_add`,
  `discreteAppellF2₂_theta_rec_a_sub_b₂_add`, `discreteAppellF2₂_theta_rec_a_sub_c₁_sub`,
  `discreteAppellF2₂_theta_rec_a_sub_c₂_sub`, `discreteAppellF2₂_theta_rec_a_sub_b₁_sub`,
  `discreteAppellF2₂_theta_rec_a_sub_b₂_sub`, `discreteAppellF2₂_theta_rec_a_sub_c₁_add`,
  `discreteAppellF2₂_theta_rec_a_sub_c₂_add`.

## Source correspondence

- Section 6.4, `main.tex` lines 807–819: 10 first-order `(Θ_t, θ, φ)` difference-differential
  relations for `ℱ₂⁽²⁾`.
- Section 6.4, `main.tex` lines 820–838: 17 compiled combined `(Θ_t, θ, φ)`
  difference-differential recursion formulas for `ℱ₂⁽²⁾` (the subsequent `%`-commented lines
  839–866 are not part of the compiled source).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Section 1: Joint Difference-Differential Operator Framework -/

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

private def boxSumF2₂ (k M : ℕ) (w : ℕ → ℕ → ℂ) (u x y : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (M + 1),
    w m n * fallFact ((m + n) * k) u * x ^ m * y ^ n

private lemma f22_eq_boxSumF2₂ (a b₁ b₂ c₁ c₂ : ℂ) (t k M : ℕ) (hk : 1 ≤ k) (hM : t ≤ M)
    (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      boxSumF2₂ k M (baseCoeff₂ a b₁ b₂ c₁ c₂) (t : ℂ) x y := by
  rw [discreteAppellF2₂_eq_sum_box a b₁ b₂ c₁ c₂ t k M M hk hM hM x y, boxSumF2₂]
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

private lemma dtLinOp_eq_of_box {F H : ℂ → ℂ → ℂ → ℂ} {t : ℕ} (α β γ δ : ℂ) (k : ℕ)
    (hFH : ∀ n ≤ t, ∀ p q : ℂ, F (n : ℂ) p q = H (n : ℂ) p q) :
    ∀ n ≤ t, ∀ p q : ℂ,
      dtLinOp α β γ δ k F (n : ℂ) p q = dtLinOp α β γ δ k H (n : ℂ) p q := by
  intro n hn p q
  have hfn : (fun r s ↦ F (n : ℂ) r s) = (fun r s ↦ H (n : ℂ) r s) := by
    ext r s; exact hFH n hn r s
  rw [dtLinOp, dtLinOp, hFH n hn p q,
    discreteTheta_eq_of_nat_le (g := fun v ↦ H v p q) fun m hm ↦ hFH m (le_trans hm hn) p q,
    hfn]

private lemma dtLinOp_const_mul (α β γ δ c : ℂ) (k : ℕ) (F : ℂ → ℂ → ℂ → ℂ) (u x y : ℂ) :
    dtLinOp α β γ δ k (fun v p q ↦ c * F v p q) u x y = c * dtLinOp α β γ δ k F u x y := by
  simp only [dtLinOp, DiscreteDiff.discreteTheta_const_mul, eulerThetaX_const_mul,
    eulerPhiY_const_mul]
  ring

private lemma dtLinOp_boxSumF2₂ (α β γ δ : ℂ) {k : ℕ} (hk : 1 ≤ k) (M : ℕ)
    (w : ℕ → ℕ → ℂ) (u x y : ℂ) :
    dtLinOp α β γ δ k (boxSumF2₂ k M w) u x y =
      boxSumF2₂ k M (fun m n ↦ (α + β * (m + n : ℂ) + γ * m + δ * n) * w m n) u x y := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk)
  have hT : DiscreteDiff.discreteTheta (fun v ↦ boxSumF2₂ k M w v x y) u =
      boxSumF2₂ k M (fun m n ↦ (((m + n) * k : ℕ) : ℂ) * w m n) u x y := by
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
  have hX : eulerThetaX (fun p q ↦ boxSumF2₂ k M w u p q) x y =
      boxSumF2₂ k M (fun m n ↦ (m : ℂ) * w m n) u x y := by
    have h := eulerThetaX_sum_pow (Finset.range (M + 1)) (Finset.range (M + 1))
      (fun m n ↦ w m n * fallFact ((m + n) * k) u) x y
    simpa only [boxSumF2₂] using
      h.trans (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring)
  have hY : eulerPhiY (fun p q ↦ boxSumF2₂ k M w u p q) x y =
      boxSumF2₂ k M (fun m n ↦ (n : ℂ) * w m n) u x y := by
    have h := eulerPhiY_sum_pow (Finset.range (M + 1)) (Finset.range (M + 1))
      (fun m n ↦ w m n * fallFact ((m + n) * k) u) x y
    simpa only [boxSumF2₂] using
      h.trans (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring)
  rw [dtLinOp, hT, hX, hY]
  simp only [boxSumF2₂, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  field_simp [hkC]; push_cast; ring

private lemma f22_dtLinOp_comm (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ)
    (hk : 1 ≤ k) (x y : ℂ) :
    dtLinOp α₁ β₁ γ₁ δ₁ k (dtLinOp α₂ β₂ γ₂ δ₂ k
        (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)) (t : ℂ) x y =
      dtLinOp α₂ β₂ γ₂ δ₂ k (dtLinOp α₁ β₁ γ₁ δ₁ k
        (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)) (t : ℂ) x y := by
  let P := boxSumF2₂ k t (baseCoeff₂ a b₁ b₂ c₁ c₂)
  let F : ℂ → ℂ → ℂ → ℂ := fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q
  have hFP : ∀ n ≤ t, ∀ p q : ℂ, F (n : ℂ) p q = P (n : ℂ) p q := fun n hn p q ↦
    f22_eq_boxSumF2₂ a b₁ b₂ c₁ c₂ n k t hk hn p q
  have h1 := dtLinOp_eq_of_box α₁ β₁ γ₁ δ₁ k
    (dtLinOp_eq_of_box α₂ β₂ γ₂ δ₂ k hFP) t le_rfl x y
  have h2 := dtLinOp_eq_of_box α₂ β₂ γ₂ δ₂ k
    (dtLinOp_eq_of_box α₁ β₁ γ₁ δ₁ k hFP) t le_rfl x y
  change dtLinOp α₁ β₁ γ₁ δ₁ k (dtLinOp α₂ β₂ γ₂ δ₂ k F) (t : ℂ) x y =
    dtLinOp α₂ β₂ γ₂ δ₂ k (dtLinOp α₁ β₁ γ₁ δ₁ k F) (t : ℂ) x y
  rw [h1, h2]
  have hP : ∀ c₁' c₂' c₃' c₄', dtLinOp c₁' c₂' c₃' c₄' k P = boxSumF2₂ k t
      (fun m n ↦ (c₁' + c₂' * (m + n : ℂ) + c₃' * m + c₄' * n) *
        baseCoeff₂ a b₁ b₂ c₁ c₂ m n) :=
    fun _ _ _ _ ↦ funext fun u ↦ funext fun p ↦ funext fun q ↦
      dtLinOp_boxSumF2₂ _ _ _ _ hk t _ u p q
  rw [hP α₂ β₂ γ₂ δ₂, hP α₁ β₁ γ₁ δ₁, dtLinOp_boxSumF2₂ _ _ _ _ hk,
    dtLinOp_boxSumF2₂ _ _ _ _ hk]
  simp only [boxSumF2₂]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring

private lemma f22_mul_eq_dtLinOp_of (s α β γ δ a₁ b₁₁ b₂₁ c₁₁ c₂₁ a₂ b₁₂ b₂₂ c₁₂ c₂₂ : ℂ)
    (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ)
    (h : ∀ m n : ℕ, s * baseCoeff₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ m n =
      (α + β * ((m : ℂ) + (n : ℂ)) + γ * (m : ℂ) + δ * (n : ℂ)) *
        baseCoeff₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ m n) :
    s * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ (t : ℂ) k x y =
      dtLinOp α β γ δ k
        (fun u p q ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k p q) (t : ℂ) x y := by
  let P := boxSumF2₂ k t (baseCoeff₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂)
  have hFP : ∀ n ≤ t, ∀ p q : ℂ,
      discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ (n : ℂ) k p q = P (n : ℂ) p q :=
    fun n hn p q ↦ f22_eq_boxSumF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ n k t hk hn p q
  rw [dtLinOp_eq_of_box α β γ δ k
      (F := fun u p q ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k p q) (H := P)
      hFP t le_rfl x y,
    dtLinOp_boxSumF2₂ α β γ δ hk t,
    f22_eq_boxSumF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t k t hk le_rfl x y,
    boxSumF2₂, boxSumF2₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show s * (baseCoeff₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ m n * fallFact ((m + n) * k) (t : ℂ) *
      x ^ m * y ^ n) = (s * baseCoeff₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ m n) *
      fallFact ((m + n) * k) (t : ℂ) * x ^ m * y ^ n by ring, h m n]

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

/-! ### Section 2: First-Order `(Θ_t, θ, φ)` Difference-Differential Relations -/

/-- First-order difference-differential relation (1):
`a ℱ₂⁽²⁾(a + 1) = (a + (1/k) Θ_t) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_a_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    a * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y =
      discreteShiftTheta a k (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k x y) (t : ℂ) := by
  rw [dtLinOp_discrete _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)]
  exact f22_mul_eq_dtLinOp_of a a 1 0 0 (a + 1) b₁ b₂ c₁ c₂ a b₁ b₂ c₁ c₂ t k hk x y
    fun m n ↦ by
      simp only [baseCoeff₂]
      have hp := poch_add_mul_left a (m + n)
      push_cast at hp; linear_combination
        ((ascPochhammer ℂ m).eval b₁ * (ascPochhammer ℂ n).eval b₂ /
          ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
            (m.factorial : ℂ) * (n.factorial : ℂ))) * hp

/-- First-order difference-differential relation (2):
`(a - 1 + (1/k) Θ_t) ℱ₂⁽²⁾(a - 1) = (a - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_a_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    discreteShiftTheta (a - 1) k
        (fun u ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k x y) (t : ℂ) =
      (a - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₂_theta_rel_a_add (a - 1) b₁ b₂ c₁ c₂ t k hk x y).symm

/-- First-order difference-differential relation (3):
`b₁ ℱ₂⁽²⁾(b₁ + 1) = (b₁ + θ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    b₁ * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k x y =
      eulerShiftTheta b₁
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k p q) x y := by
  rw [dtLinOp_theta _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)]
  exact f22_mul_eq_dtLinOp_of b₁ b₁ 0 1 0 a (b₁ + 1) b₂ c₁ c₂ a b₁ b₂ c₁ c₂ t k hk x y
    fun m n ↦ by
      simp only [baseCoeff₂]
      have hp := poch_add_mul_left b₁ m
      linear_combination
        ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ n).eval b₂ /
          ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
            (m.factorial : ℂ) * (n.factorial : ℂ))) * hp

/-- First-order difference-differential relation (4):
`(b₁ - 1 + θ) ℱ₂⁽²⁾(b₁ - 1) = (b₁ - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    eulerShiftTheta (b₁ - 1)
        (fun p q ↦ discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k p q) x y =
      (b₁ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₂_theta_rel_b₁_add a (b₁ - 1) b₂ c₁ c₂ t k hk x y).symm

/-- First-order difference-differential relation (5):
`b₂ ℱ₂⁽²⁾(b₂ + 1) = (b₂ + φ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    b₂ * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k x y =
      eulerShiftPhi b₂
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k p q) x y := by
  rw [dtLinOp_phi _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)]
  exact f22_mul_eq_dtLinOp_of b₂ b₂ 0 0 1 a b₁ (b₂ + 1) c₁ c₂ a b₁ b₂ c₁ c₂ t k hk x y
    fun m n ↦ by
      simp only [baseCoeff₂]
      have hp := poch_add_mul_left b₂ n
      linear_combination
        ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ /
          ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
            (m.factorial : ℂ) * (n.factorial : ℂ))) * hp

/-- First-order difference-differential relation (6):
`(b₂ - 1 + φ) ℱ₂⁽²⁾(b₂ - 1) = (b₂ - 1) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_b₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k) (x y : ℂ) :
    eulerShiftPhi (b₂ - 1)
        (fun p q ↦ discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k p q) x y =
      (b₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y := by
  simpa [sub_add_cancel] using
    (discreteAppellF2₂_theta_rel_b₂_add a b₁ (b₂ - 1) c₁ c₂ t k hk x y).symm

/-- First-order difference-differential relation (7):
`(c₁ - 1) ℱ₂⁽²⁾(c₁ - 1) = (c₁ - 1 + θ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k x y =
      eulerShiftTheta (c₁ - 1)
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k p q) x y := by
  rw [dtLinOp_theta _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)]
  exact f22_mul_eq_dtLinOp_of (c₁ - 1) (c₁ - 1) 0 1 0 a b₁ b₂ (c₁ - 1) c₂ a b₁ b₂ c₁ c₂
    t k hk x y fun m n ↦ by
      simp only [baseCoeff₂]
      have hp := poch_div_sub_one hc₁ m
      linear_combination
        ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
          (ascPochhammer ℂ n).eval b₂ /
          ((ascPochhammer ℂ n).eval c₂ * (m.factorial : ℂ) * (n.factorial : ℂ))) * hp

/-- First-order difference-differential relation (8):
`(c₁ + θ) ℱ₂⁽²⁾(c₁ + 1) = c₁ ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftTheta c₁
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k p q) x y =
      c₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y := by
  simpa [add_sub_cancel_right] using (discreteAppellF2₂_theta_rel_c₁_sub a b₁ b₂ (c₁ + 1) c₂
    t k hk (fun m ↦ by simpa [add_sub_cancel_right] using hc₁ m) x y).symm

/-- First-order difference-differential relation (9):
`(c₂ - 1) ℱ₂⁽²⁾(c₂ - 1) = (c₂ - 1 + φ) ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    (c₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k x y =
      eulerShiftPhi (c₂ - 1)
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k p q) x y := by
  rw [dtLinOp_phi _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k p q)]
  exact f22_mul_eq_dtLinOp_of (c₂ - 1) (c₂ - 1) 0 0 1 a b₁ b₂ c₁ (c₂ - 1) a b₁ b₂ c₁ c₂
    t k hk x y fun m n ↦ by
      simp only [baseCoeff₂]
      have hp := poch_div_sub_one hc₂ n
      linear_combination
        ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
          (ascPochhammer ℂ n).eval b₂ /
          ((ascPochhammer ℂ m).eval c₁ * (m.factorial : ℂ) * (n.factorial : ℂ))) * hp

/-- First-order difference-differential relation (10):
`(c₂ + φ) ℱ₂⁽²⁾(c₂ + 1) = c₂ ℱ₂⁽²⁾`. -/
theorem discreteAppellF2₂_theta_rel_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerShiftPhi c₂
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k p q) x y =
      c₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k x y := by
  simpa [add_sub_cancel_right] using (discreteAppellF2₂_theta_rel_c₂_sub a b₁ b₂ c₁ (c₂ + 1)
    t k hk (fun n ↦ by simpa [add_sub_cancel_right] using hc₂ n) x y).symm

/-! ### Section 3: Compiled Combined `(Θ_t, θ, φ)` Difference-Differential Recursions -/

private lemma rel_a_add {a b₁ b₂ c₁ c₂ : ℂ} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (p q : ℂ) :
    a * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (n : ℂ) k p q =
      dtLinOp a 1 0 0 k (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s) (n : ℂ) p q := by
  rw [← dtLinOp_discrete]; exact discreteAppellF2₂_theta_rel_a_add _ _ _ _ _ n _ hk p q

private lemma rel_a_sub {a b₁ b₂ c₁ c₂ : ℂ} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (p q : ℂ) :
    dtLinOp (a - 1) 1 0 0 k
        (fun u r s ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k r s) (n : ℂ) p q =
      (a - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (n : ℂ) k p q := by
  rw [← dtLinOp_discrete]; exact discreteAppellF2₂_theta_rel_a_sub _ _ _ _ _ n _ hk p q

private lemma rel_b₁_add {a b₁ b₂ c₁ c₂ : ℂ} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (p q : ℂ) :
    b₁ * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (n : ℂ) k p q =
      dtLinOp b₁ 0 1 0 k
        (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s) (n : ℂ) p q := by
  rw [← dtLinOp_theta]; exact discreteAppellF2₂_theta_rel_b₁_add _ _ _ _ _ n _ hk p q

private lemma rel_b₁_sub {a b₁ b₂ c₁ c₂ : ℂ} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (p q : ℂ) :
    dtLinOp (b₁ - 1) 0 1 0 k
        (fun u r s ↦ discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ u k r s) (n : ℂ) p q =
      (b₁ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (n : ℂ) k p q := by
  rw [← dtLinOp_theta]; exact discreteAppellF2₂_theta_rel_b₁_sub _ _ _ _ _ n _ hk p q

private lemma rel_b₂_add {a b₁ b₂ c₁ c₂ : ℂ} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (p q : ℂ) :
    b₂ * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (n : ℂ) k p q =
      dtLinOp b₂ 0 0 1 k
        (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s) (n : ℂ) p q := by
  rw [← dtLinOp_phi]; exact discreteAppellF2₂_theta_rel_b₂_add _ _ _ _ _ n _ hk p q

private lemma rel_b₂_sub {a b₁ b₂ c₁ c₂ : ℂ} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (p q : ℂ) :
    dtLinOp (b₂ - 1) 0 0 1 k
        (fun u r s ↦ discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ u k r s) (n : ℂ) p q =
      (b₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (n : ℂ) k p q := by
  rw [← dtLinOp_phi]; exact discreteAppellF2₂_theta_rel_b₂_sub _ _ _ _ _ n _ hk p q

private lemma rel_c₁_sub {a b₁ b₂ c₁ c₂ : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (n : ℕ) (p q : ℂ) :
    (c₁ - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (n : ℂ) k p q =
      dtLinOp (c₁ - 1) 0 1 0 k
        (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s) (n : ℂ) p q := by
  rw [← dtLinOp_theta]; exact discreteAppellF2₂_theta_rel_c₁_sub _ _ _ _ _ n _ hk hc₁ p q

private lemma rel_c₁_add {a b₁ b₂ c₁ c₂ : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (n : ℕ) (p q : ℂ) :
    dtLinOp c₁ 0 1 0 k
        (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ u k r s) (n : ℂ) p q =
      c₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (n : ℂ) k p q := by
  rw [← dtLinOp_theta]; exact discreteAppellF2₂_theta_rel_c₁_add _ _ _ _ _ n _ hk hc₁ p q

private lemma rel_c₂_sub {a b₁ b₂ c₁ c₂ : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hc₂ : ∀ j : ℕ, c₂ - 1 + (j : ℂ) ≠ 0) (n : ℕ) (p q : ℂ) :
    (c₂ - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (n : ℂ) k p q =
      dtLinOp (c₂ - 1) 0 0 1 k
        (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s) (n : ℂ) p q := by
  rw [← dtLinOp_phi]; exact discreteAppellF2₂_theta_rel_c₂_sub _ _ _ _ _ n _ hk hc₂ p q

private lemma rel_c₂_add {a b₁ b₂ c₁ c₂ : ℂ} {k : ℕ} (hk : 1 ≤ k)
    (hc₂ : ∀ j : ℕ, c₂ + (j : ℂ) ≠ 0) (n : ℕ) (p q : ℂ) :
    dtLinOp c₂ 0 0 1 k
        (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) u k r s) (n : ℂ) p q =
      c₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (n : ℂ) k p q := by
  rw [← dtLinOp_phi]; exact discreteAppellF2₂_theta_rel_c₂_add _ _ _ _ _ n _ hk hc₂ p q

private lemma dt_combine {k t : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ x y : ℂ} (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ s₁ s₂ : ℂ)
    (h1 : ∀ n : ℕ, ∀ p q : ℂ,
      s₁ * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ (n : ℂ) k p q =
        dtLinOp α₁ β₁ γ₁ δ₁ k
          (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s) (n : ℂ) p q)
    (h2 : ∀ n : ℕ, ∀ p q : ℂ,
      dtLinOp α₂ β₂ γ₂ δ₂ k
          (fun u r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s) (n : ℂ) p q =
        s₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (n : ℂ) k p q) :
    s₁ * s₂ * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ (t : ℂ) k x y -
      dtLinOp α₁ β₁ γ₁ δ₁ k (dtLinOp α₂ β₂ γ₂ δ₂ k
        (fun u r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s)) (t : ℂ) x y = 0 := by
  rw [dtLinOp_eq_of_box α₁ β₁ γ₁ δ₁ k
      (H := fun u r s ↦ s₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s)
      (fun n _ p q ↦ h2 n p q) t le_rfl x y,
    dtLinOp_const_mul, ← h1 t x y]; ring

private lemma dt_combine_comm {k t : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ x y : ℂ} (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ s₁ s₂ : ℂ) (hk : 1 ≤ k)
    (h1 : ∀ n : ℕ, ∀ p q : ℂ,
      s₁ * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ (n : ℂ) k p q =
        dtLinOp α₁ β₁ γ₁ δ₁ k
          (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s) (n : ℂ) p q)
    (h2 : ∀ n : ℕ, ∀ p q : ℂ,
      s₂ * discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ (n : ℂ) k p q =
        dtLinOp α₂ β₂ γ₂ δ₂ k
          (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s) (n : ℂ) p q) :
    s₁ * dtLinOp α₂ β₂ γ₂ δ₂ k
        (fun u r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s) (t : ℂ) x y -
      s₂ * dtLinOp α₁ β₁ γ₁ δ₁ k
        (fun u r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s) (t : ℂ) x y = 0 := by
  rw [← dtLinOp_const_mul, ← dtLinOp_const_mul,
    dtLinOp_eq_of_box α₂ β₂ γ₂ δ₂ k
      (F := fun u r s ↦ s₁ * discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s)
      (H := dtLinOp α₁ β₁ γ₁ δ₁ k (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s))
      (fun n _ p q ↦ h1 n p q) t le_rfl x y,
    dtLinOp_eq_of_box α₁ β₁ γ₁ δ₁ k
      (F := fun u r s ↦ s₂ * discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s)
      (H := dtLinOp α₂ β₂ γ₂ δ₂ k (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s))
      (fun n _ p q ↦ h2 n p q) t le_rfl x y,
    f22_dtLinOp_comm α₂ β₂ γ₂ δ₂ α₁ β₁ γ₁ δ₁ a b₁ b₂ c₁ c₂ t k hk x y, sub_self]

private lemma dt_combine_swap {k t : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ x y : ℂ} (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ s₁ s₂ : ℂ) (hk : 1 ≤ k)
    (h1 : ∀ n : ℕ, ∀ p q : ℂ,
      dtLinOp α₁ β₁ γ₁ δ₁ k
          (fun u r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s) (n : ℂ) p q =
        s₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (n : ℂ) k p q)
    (h2 : ∀ n : ℕ, ∀ p q : ℂ,
      s₂ * discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ (n : ℂ) k p q =
        dtLinOp α₂ β₂ γ₂ δ₂ k
          (fun u r s ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s) (n : ℂ) p q) :
    dtLinOp α₁ β₁ γ₁ δ₁ k (dtLinOp α₂ β₂ γ₂ δ₂ k
        (fun u r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s)) (t : ℂ) x y -
      s₂ * s₁ * discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ (t : ℂ) k x y = 0 := by
  rw [f22_dtLinOp_comm α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ t k hk x y,
    dtLinOp_eq_of_box α₂ β₂ γ₂ δ₂ k
      (H := fun u r s ↦ s₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ u k r s)
      (fun n _ p q ↦ h1 n p q) t le_rfl x y,
    dtLinOp_const_mul, ← h2 t x y]; ring

private lemma dt_combine_rev {k t : ℕ} {a b₁ b₂ c₁ c₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁
    a₂ b₁₂ b₂₂ c₁₂ c₂₂ x y : ℂ} (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ s₁ s₂ : ℂ)
    (h1 : ∀ n : ℕ, ∀ p q : ℂ,
      dtLinOp α₁ β₁ γ₁ δ₁ k
          (fun u r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s) (n : ℂ) p q =
        s₁ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (n : ℂ) k p q)
    (h2 : ∀ n : ℕ, ∀ p q : ℂ,
      dtLinOp α₂ β₂ γ₂ δ₂ k
          (fun u r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s) (n : ℂ) p q =
        s₂ * discreteAppellF2₂ a b₁ b₂ c₁ c₂ (n : ℂ) k p q) :
    s₂ * dtLinOp α₁ β₁ γ₁ δ₁ k
        (fun u r s ↦ discreteAppellF2₂ a₁ b₁₁ b₂₁ c₁₁ c₂₁ u k r s) (t : ℂ) x y -
      s₁ * dtLinOp α₂ β₂ γ₂ δ₂ k
        (fun u r s ↦ discreteAppellF2₂ a₂ b₁₂ b₂₂ c₁₂ c₂₂ u k r s) (t : ℂ) x y = 0 := by
  rw [h1 t x y, h2 t x y]; ring

/-- Combined difference-differential recursion (1), pairing `(a + 1)` and `(a - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_a_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    a * (a - 1) * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y -
      discreteShiftTheta a k (discreteShiftTheta (a - 1) k
        (fun u ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k x y)) (t : ℂ) = 0 := by
  rw [dtLinOp_discrete_discrete _ _ k
    (fun u p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q)]
  exact dt_combine a 1 0 0 (a - 1) 1 0 0 a (a - 1) (rel_a_add hk) (rel_a_sub hk)

/-- Combined difference-differential recursion (2), pairing `(a + 1)` and `(b₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    a * (b₁ - 1) * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y -
      discreteShiftTheta a k (fun u ↦ eulerShiftTheta (b₁ - 1)
        (fun p q ↦ discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ u k p q) x y) (t : ℂ) = 0 := by
  rw [dtLinOp_discrete_theta _ _ k (fun u p q ↦ discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ u k p q)]
  exact dt_combine a 1 0 0 (b₁ - 1) 0 1 0 a (b₁ - 1) (rel_a_add hk) (rel_b₁_sub hk)

/-- Combined difference-differential recursion (3), pairing `(a + 1)` and `(b₂ - 1)`
(correcting the printed symbol `\mathcal{F}^{(1)}_1(b_2 - 1)` in `main.tex` line 824). -/
theorem discreteAppellF2₂_theta_rec_a_add_b₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    a * (b₂ - 1) * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y -
      discreteShiftTheta a k (fun u ↦ eulerShiftPhi (b₂ - 1)
        (fun p q ↦ discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ u k p q) x y) (t : ℂ) = 0 := by
  rw [dtLinOp_discrete_phi _ _ k (fun u p q ↦ discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ u k p q)]
  exact dt_combine a 1 0 0 (b₂ - 1) 0 0 1 a (b₂ - 1) (rel_a_add hk) (rel_b₂_sub hk)

/-- Combined difference-differential recursion (4), pairing `(a + 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    a * c₁ * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y -
      discreteShiftTheta a k (fun u ↦ eulerShiftTheta c₁
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ u k p q) x y) (t : ℂ) = 0 := by
  rw [dtLinOp_discrete_theta _ _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ u k p q)]
  exact dt_combine a 1 0 0 c₁ 0 1 0 a c₁ (rel_a_add hk) (rel_c₁_add hk hc₁)

/-- Combined difference-differential recursion (5), pairing `(a + 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    a * c₂ * discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k x y -
      discreteShiftTheta a k (fun u ↦ eulerShiftPhi c₂
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) u k p q) x y) (t : ℂ) = 0 := by
  rw [dtLinOp_discrete_phi _ _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) u k p q)]
  exact dt_combine a 1 0 0 c₂ 0 0 1 a c₂ (rel_a_add hk) (rel_c₂_add hk hc₂)

/-- Combined difference-differential recursion (6), pairing `(a + 1)` and `(b₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    a * eulerShiftTheta b₁
        (fun p q ↦ discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k p q) x y -
      b₁ * discreteShiftTheta a k
        (fun u ↦ discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ u k x y) (t : ℂ) = 0 := by
  rw [dtLinOp_theta _ k (fun u p q ↦ discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ u k p q),
    dtLinOp_discrete _ k (fun u p q ↦ discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ u k p q)]
  exact dt_combine_comm a 1 0 0 b₁ 0 1 0 a b₁ hk (rel_a_add hk) (rel_b₁_add hk)

/-- Combined difference-differential recursion (7), pairing `(a + 1)` and `(b₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_b₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    a * eulerShiftPhi b₂
        (fun p q ↦ discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k p q) x y -
      b₂ * discreteShiftTheta a k
        (fun u ↦ discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ u k x y) (t : ℂ) = 0 := by
  rw [dtLinOp_phi _ k (fun u p q ↦ discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ u k p q),
    dtLinOp_discrete _ k (fun u p q ↦ discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ u k p q)]
  exact dt_combine_comm a 1 0 0 b₂ 0 0 1 a b₂ hk (rel_a_add hk) (rel_b₂_add hk)

/-- Combined difference-differential recursion (8), pairing `(a + 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    a * eulerShiftTheta (c₁ - 1)
        (fun p q ↦ discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k p q) x y -
      (c₁ - 1) * discreteShiftTheta a k
        (fun u ↦ discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ u k x y) (t : ℂ) = 0 := by
  rw [dtLinOp_theta _ k (fun u p q ↦ discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ u k p q),
    dtLinOp_discrete _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ u k p q)]
  exact dt_combine_comm a 1 0 0 (c₁ - 1) 0 1 0 a (c₁ - 1) hk (rel_a_add hk) (rel_c₁_sub hk hc₁)

/-- Combined difference-differential recursion (9), pairing `(a + 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_add_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    a * eulerShiftPhi (c₂ - 1)
        (fun p q ↦ discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ (t : ℂ) k p q) x y -
      (c₂ - 1) * discreteShiftTheta a k
        (fun u ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) u k x y) (t : ℂ) = 0 := by
  rw [dtLinOp_phi _ k (fun u p q ↦ discreteAppellF2₂ (a + 1) b₁ b₂ c₁ c₂ u k p q),
    dtLinOp_discrete _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) u k p q)]
  exact dt_combine_comm a 1 0 0 (c₂ - 1) 0 0 1 a (c₂ - 1) hk (rel_a_add hk) (rel_c₂_sub hk hc₂)

/-- Combined difference-differential recursion (10), pairing `(a - 1)` and `(b₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    discreteShiftTheta (a - 1) k (fun u ↦ eulerShiftTheta b₁
        (fun p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q) x y) (t : ℂ) -
      b₁ * (a - 1) * discreteAppellF2₂ a (b₁ + 1) b₂ c₁ c₂ (t : ℂ) k x y = 0 := by
  rw [dtLinOp_discrete_theta _ _ k (fun u p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q)]
  exact dt_combine_swap (a - 1) 1 0 0 b₁ 0 1 0 (a - 1) b₁ hk (rel_a_sub hk) (rel_b₁_add hk)

/-- Combined difference-differential recursion (11), pairing `(a - 1)` and `(b₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    discreteShiftTheta (a - 1) k (fun u ↦ eulerShiftPhi b₂
        (fun p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q) x y) (t : ℂ) -
      b₂ * (a - 1) * discreteAppellF2₂ a b₁ (b₂ + 1) c₁ c₂ (t : ℂ) k x y = 0 := by
  rw [dtLinOp_discrete_phi _ _ k (fun u p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q)]
  exact dt_combine_swap (a - 1) 1 0 0 b₂ 0 0 1 (a - 1) b₂ hk (rel_a_sub hk) (rel_b₂_add hk)

/-- Combined difference-differential recursion (12), pairing `(a - 1)` and `(c₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ - 1 + (m : ℂ) ≠ 0) (x y : ℂ) :
    discreteShiftTheta (a - 1) k (fun u ↦ eulerShiftTheta (c₁ - 1)
        (fun p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q) x y) (t : ℂ) -
      (c₁ - 1) * (a - 1) * discreteAppellF2₂ a b₁ b₂ (c₁ - 1) c₂ (t : ℂ) k x y = 0 := by
  rw [dtLinOp_discrete_theta _ _ k (fun u p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q)]
  exact dt_combine_swap (a - 1) 1 0 0 (c₁ - 1) 0 1 0 (a - 1) (c₁ - 1) hk
    (rel_a_sub hk) (rel_c₁_sub hk hc₁)

/-- Combined difference-differential recursion (13), pairing `(a - 1)` and `(c₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ - 1 + (n : ℂ) ≠ 0) (x y : ℂ) :
    discreteShiftTheta (a - 1) k (fun u ↦ eulerShiftPhi (c₂ - 1)
        (fun p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q) x y) (t : ℂ) -
      (c₂ - 1) * (a - 1) * discreteAppellF2₂ a b₁ b₂ c₁ (c₂ - 1) (t : ℂ) k x y = 0 := by
  rw [dtLinOp_discrete_phi _ _ k (fun u p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q)]
  exact dt_combine_swap (a - 1) 1 0 0 (c₂ - 1) 0 0 1 (a - 1) (c₂ - 1) hk
    (rel_a_sub hk) (rel_c₂_sub hk hc₂)

/-- Combined difference-differential recursion (14), pairing `(a - 1)` and `(b₁ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₁_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    (b₁ - 1) * discreteShiftTheta (a - 1) k
        (fun u ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k x y) (t : ℂ) -
      (a - 1) * eulerShiftTheta (b₁ - 1)
        (fun p q ↦ discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ (t : ℂ) k p q) x y = 0 := by
  rw [dtLinOp_discrete _ k (fun u p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q),
    dtLinOp_theta _ k (fun u p q ↦ discreteAppellF2₂ a (b₁ - 1) b₂ c₁ c₂ u k p q)]
  exact dt_combine_rev (a - 1) 1 0 0 (b₁ - 1) 0 1 0 (a - 1) (b₁ - 1)
    (rel_a_sub hk) (rel_b₁_sub hk)

/-- Combined difference-differential recursion (15), pairing `(a - 1)` and `(b₂ - 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_b₂_sub (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (x y : ℂ) :
    (b₂ - 1) * discreteShiftTheta (a - 1) k
        (fun u ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k x y) (t : ℂ) -
      (a - 1) * eulerShiftPhi (b₂ - 1)
        (fun p q ↦ discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ (t : ℂ) k p q) x y = 0 := by
  rw [dtLinOp_discrete _ k (fun u p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q),
    dtLinOp_phi _ k (fun u p q ↦ discreteAppellF2₂ a b₁ (b₂ - 1) c₁ c₂ u k p q)]
  exact dt_combine_rev (a - 1) 1 0 0 (b₂ - 1) 0 0 1 (a - 1) (b₂ - 1)
    (rel_a_sub hk) (rel_b₂_sub hk)

/-- Combined difference-differential recursion (16), pairing `(a - 1)` and `(c₁ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₁_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    c₁ * discreteShiftTheta (a - 1) k
        (fun u ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k x y) (t : ℂ) -
      (a - 1) * eulerShiftTheta c₁
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ (t : ℂ) k p q) x y = 0 := by
  rw [dtLinOp_discrete _ k (fun u p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q),
    dtLinOp_theta _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ (c₁ + 1) c₂ u k p q)]
  exact dt_combine_rev (a - 1) 1 0 0 c₁ 0 1 0 (a - 1) c₁ (rel_a_sub hk) (rel_c₁_add hk hc₁)

/-- Combined difference-differential recursion (17), pairing `(a - 1)` and `(c₂ + 1)`. -/
theorem discreteAppellF2₂_theta_rec_a_sub_c₂_add (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (hk : 1 ≤ k)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    c₂ * discreteShiftTheta (a - 1) k
        (fun u ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k x y) (t : ℂ) -
      (a - 1) * eulerShiftPhi c₂
        (fun p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) (t : ℂ) k p q) x y = 0 := by
  rw [dtLinOp_discrete _ k (fun u p q ↦ discreteAppellF2₂ (a - 1) b₁ b₂ c₁ c₂ u k p q),
    dtLinOp_phi _ k (fun u p q ↦ discreteAppellF2₂ a b₁ b₂ c₁ (c₂ + 1) u k p q)]
  exact dt_combine_rev (a - 1) 1 0 0 c₂ 0 0 1 (a - 1) c₂ (rel_a_sub hk) (rel_c₂_add hk hc₂)

end Papers.arxiv_2401_06501

end
