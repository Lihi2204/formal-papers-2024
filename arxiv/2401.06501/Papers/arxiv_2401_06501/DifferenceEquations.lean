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

import Mathlib.Analysis.Calculus.Deriv.Basic
import Papers.arxiv_2401_06501.BranchHelpers

/-!
# Difference and Difference-Differential Equations for Discrete Appell Functions

Difference equations satisfied by the first discrete Appell function $\mathcal{F}_2^{(1)}$ and
difference-differential equations satisfied by the second discrete Appell function
$\mathcal{F}_2^{(2)}$ (`arXiv:2401.06501v1`), formalized under standard Lean axioms.

## Main declarations

- **Difference equations for `discreteAppellF2₁`**:
  `discreteAppellF2₁_difference_eq_first`, `discreteAppellF2₁_difference_eq_second`,
  `discreteAppellF2₁_difference_eq_first_of_neg_nat_a`,
  `discreteAppellF2₁_difference_eq_second_of_neg_nat_a`.
- **Repaired difference-differential equations for `discreteAppellF2₂`**:
  `discreteAppellF2₂_diff_difference_eq_first`,
  `discreteAppellF2₂_diff_difference_eq_second`,
  `discreteAppellF2₂_diff_difference_eq_first_of_neg_nat_a`,
  `discreteAppellF2₂_diff_difference_eq_second_of_neg_nat_a`.
- **Counterexamples to the printed Section 6 equations with spurious factor `k`**:
  `discreteAppellF2₂_printed_eq_first_eval`,
  `discreteAppellF2₂_printed_eq_first_counterexample`,
  `discreteAppellF2₂_printed_eq_first_exists_counterexample`,
  `discreteAppellF2₂_printed_eq_second_eval`,
  `discreteAppellF2₂_printed_eq_second_counterexample`,
  `discreteAppellF2₂_printed_eq_second_exists_counterexample`.

## Source correspondence

- Section 2.1, `main.tex` lines 144–163 (Eqs. (2.12)–(2.13)):
  `discreteAppellF2₁_difference_eq_first`, `discreteAppellF2₁_difference_eq_second`,
  `discreteAppellF2₁_difference_eq_first_of_neg_nat_a`,
  `discreteAppellF2₁_difference_eq_second_of_neg_nat_a`.
- Section 6, `main.tex` lines 647–653:
  `discreteAppellF2₂_diff_difference_eq_first`,
  `discreteAppellF2₂_diff_difference_eq_second`,
  `discreteAppellF2₂_diff_difference_eq_first_of_neg_nat_a`,
  `discreteAppellF2₂_diff_difference_eq_second_of_neg_nat_a`,
  `discreteAppellF2₂_printed_eq_first_counterexample`,
  `discreteAppellF2₂_printed_eq_second_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06501

open scoped BigOperators
open Polynomial

/-! ### Internal Algebraic and Symmetry Helpers -/

private lemma discreteAppellF2₁Term_symm (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ)
    (p : ℕ × ℕ) :
    discreteAppellF2₁Term a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y p =
      discreteAppellF2₁Term a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x (Equiv.prodComm ℕ ℕ p) := by
  simp only [discreteAppellF2₁Term_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Nat.add_comm p.1 p.2]
  ring

private lemma discreteAppellF2₁_symm (a b₁ b₂ c₁ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (x y : ℂ) :
    discreteAppellF2₁ a b₁ b₂ c₁ c₂ t₁ t₂ k₁ k₂ x y =
      discreteAppellF2₁ a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x := by
  rw [discreteAppellF2₁_def, discreteAppellF2₁_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ (discreteAppellF2₁Term_symm a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ y x p).symm

private lemma discreteAppellF2₂Term_symm (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) (p : ℕ × ℕ) :
    discreteAppellF2₂Term a b₁ b₂ c₁ c₂ t k x y p =
      discreteAppellF2₂Term a b₂ b₁ c₂ c₁ t k y x (Equiv.prodComm ℕ ℕ p) := by
  simp only [discreteAppellF2₂Term_def, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
    Nat.add_comm p.1 p.2]
  ring

private lemma discreteAppellF2₂_symm (a b₁ b₂ c₁ c₂ t : ℂ) (k : ℕ) (x y : ℂ) :
    discreteAppellF2₂ a b₁ b₂ c₁ c₂ t k x y =
      discreteAppellF2₂ a b₂ b₁ c₂ c₁ t k y x := by
  rw [discreteAppellF2₂_def, discreteAppellF2₂_def, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  exact tsum_congr fun p ↦ (discreteAppellF2₂Term_symm a b₂ b₁ c₂ c₁ t k y x p).symm

private lemma discreteShiftTheta₂_swap (c : ℂ) (k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ u₂ : ℂ) :
    discreteShiftTheta₂ c k₂ G t₁ u₂ =
      discreteShiftTheta₁ c k₂ (fun v₁ v₂ ↦ G v₂ v₁) u₂ t₁ := by
  simp only [discreteShiftTheta₂_apply, discreteShiftTheta₁_apply]

private lemma discreteShiftTheta₁₂_swap (a : ℂ) (k₁ k₂ : ℕ) (G : ℂ → ℂ → ℂ) (t₁ u₂ : ℂ) :
    discreteShiftTheta₁₂ a k₁ k₂ G t₁ u₂ =
      discreteShiftTheta₁₂ a k₂ k₁ (fun v₁ v₂ ↦ G v₂ v₁) u₂ t₁ := by
  simp only [discreteShiftTheta₁₂_apply]; ring

private lemma diffEqF2₁_swap {G G' : ℂ → ℂ → ℂ} (hG : ∀ v₁ v₂, G v₁ v₂ = G' v₂ v₁)
    (a b₂ c₂ t₁ t₂ : ℂ) (k₁ k₂ : ℕ) (y : ℂ) :
    DiscreteDiff.discreteTheta (fun u₂ ↦ discreteShiftTheta₂ (c₂ - 1) k₂ G t₁ u₂) t₂ -
        (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * y *
          (DiscreteDiff.backShift (1 : ℂ))^[k₂] (fun u₂ ↦ discreteShiftTheta₁₂ a k₁ k₂
            (discreteShiftTheta₂ b₂ k₂ G) t₁ u₂) t₂ =
      DiscreteDiff.discreteTheta (fun u₂ ↦ discreteShiftTheta₁ (c₂ - 1) k₂ G' u₂ t₁) t₂ -
        (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * y *
          (DiscreteDiff.backShift (1 : ℂ))^[k₂] (fun u₂ ↦ discreteShiftTheta₁₂ a k₂ k₁
            (discreteShiftTheta₁ b₂ k₂ G') u₂ t₁) t₂ := by
  have hfun : G = fun v₁ v₂ ↦ G' v₂ v₁ := by ext v₁ v₂; exact hG v₁ v₂
  have hlhs : (fun u₂ ↦ discreteShiftTheta₂ (c₂ - 1) k₂ G t₁ u₂) =
      fun u₂ ↦ discreteShiftTheta₁ (c₂ - 1) k₂ G' u₂ t₁ := by
    ext u₂; rw [hfun]; exact discreteShiftTheta₂_swap (c₂ - 1) k₂ _ t₁ u₂
  have hrhs : (fun u₂ ↦ discreteShiftTheta₁₂ a k₁ k₂ (discreteShiftTheta₂ b₂ k₂ G) t₁ u₂) =
      fun u₂ ↦ discreteShiftTheta₁₂ a k₂ k₁ (discreteShiftTheta₁ b₂ k₂ G') u₂ t₁ := by
    ext u₂; rw [hfun, discreteShiftTheta₁₂_swap]
    have hinner : (fun v₁ v₂ ↦ discreteShiftTheta₂ b₂ k₂ (fun w₁ w₂ ↦ G' w₂ w₁) v₂ v₁) =
        discreteShiftTheta₁ b₂ k₂ G' := by
      ext v₁ v₂; exact discreteShiftTheta₂_swap b₂ k₂ _ v₂ v₁
    rw [hinner]
  rw [hlhs, hrhs]

private lemma diffDiffEqF2₂_swap {F F' : ℂ → ℂ → ℂ → ℂ}
    (hF : ∀ σ u v, F σ u v = F' σ v u) (a b₂ c₂ t : ℂ) (k : ℕ) (coef x y : ℂ) :
    eulerPhiY (eulerShiftPhi (c₂ - 1) (F t)) x y -
        coef * (DiscreteDiff.backShift (1 : ℂ))^[k] (fun τ ↦ discreteShiftTheta a k
          (fun σ ↦ eulerShiftPhi b₂ (F σ) x y) τ) t =
      eulerThetaX (eulerShiftTheta (c₂ - 1) (F' t)) y x -
        coef * (DiscreteDiff.backShift (1 : ℂ))^[k] (fun τ ↦ discreteShiftTheta a k
          (fun σ ↦ eulerShiftTheta b₂ (F' σ) y x) τ) t := by
  have hFt : F t = fun u v ↦ F' t v u := by ext u v; exact hF t u v
  have hlhs : eulerPhiY (eulerShiftPhi (c₂ - 1) (F t)) x y =
      eulerThetaX (eulerShiftTheta (c₂ - 1) (F' t)) y x := by
    rw [hFt]; simp only [eulerPhiY_def, eulerThetaX_def, eulerShiftPhi_apply, eulerShiftTheta_apply]
  have hrhs : (fun σ ↦ eulerShiftPhi b₂ (F σ) x y) =
      fun σ ↦ eulerShiftTheta b₂ (F' σ) y x := by
    ext σ; have hFσ : F σ = fun u v ↦ F' σ v u := by ext u v; exact hF σ u v
    rw [hFσ]; simp only [eulerShiftPhi_apply, eulerShiftTheta_apply, eulerPhiY_def, eulerThetaX_def]
  rw [hlhs, hrhs]

private def baseCoeff (a b₁ b₂ c₁ c₂ x y : ℂ) (m n : ℕ) : ℂ :=
  ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
      (ascPochhammer ℂ n).eval b₂) /
    ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
      (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n

private lemma baseCoeff_def (a b₁ b₂ c₁ c₂ x y : ℂ) (m n : ℕ) :
    baseCoeff a b₁ b₂ c₁ c₂ x y m n =
      ((ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
          (ascPochhammer ℂ n).eval b₂) /
        ((ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
          (m.factorial : ℂ) * (n.factorial : ℂ)) * x ^ m * y ^ n := rfl

private def fallFact (r : ℕ) (u : ℂ) : ℂ :=
  (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (-u)

private lemma fallFact_def (r : ℕ) (u : ℂ) :
    fallFact r u = (-1 : ℂ) ^ r * (ascPochhammer ℂ r).eval (-u) := rfl

private lemma discreteTheta_fallFact (r : ℕ) (u : ℂ) :
    DiscreteDiff.discreteTheta (fallFact r) u = (r : ℂ) * fallFact r u :=
  DiscreteDiff.discreteTheta_neg_one_pow_ascPochhammer r u

private lemma discreteTheta_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (t : ℂ) :
    DiscreteDiff.discreteTheta (fun u ↦ ∑ i ∈ s, f i u) t =
      ∑ i ∈ s, DiscreteDiff.discreteTheta (f i) t := by
  have hfun : (fun u ↦ ∑ i ∈ s, f i u) = ∑ i ∈ s, f i := by ext u; simp
  rw [hfun]
  simpa only [Finset.sum_apply] using congrFun (DiscreteDiff.discreteTheta_finset_sum s f) t

private lemma fallFact_succ_mul (t : ℂ) (m k : ℕ) :
    fallFact ((m + 1) * k) t = fallFact k t * fallFact (m * k) (t - (k : ℂ)) := by
  simp only [fallFact_def]
  rw [show (m + 1) * k = k + m * k by ring, pow_add, ascPochhammer_eval_add_nat (-t) k (m * k),
    show -(t - (k : ℂ)) = -t + (k : ℂ) by ring]
  ring

private lemma baseCoeff_succ_left (a b₁ b₂ c₁ c₂ x y : ℂ)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (m n : ℕ) :
    ((m + 1 : ℕ) : ℂ) * (c₁ - 1 + ((m + 1 : ℕ) : ℂ)) *
        baseCoeff a b₁ b₂ c₁ c₂ x y (m + 1) n =
      x * (a + (m : ℂ) + (n : ℂ)) * (b₁ + (m : ℂ)) *
        baseCoeff a b₁ b₂ c₁ c₂ x y m n := by
  have hcancel : (c₁ + (m : ℂ)) * ((m + 1 : ℕ) : ℂ) ≠ 0 :=
    mul_ne_zero (hc₁ m) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  have hm1n : m + 1 + n = (m + n) + 1 := by omega
  simp only [baseCoeff_def, hm1n, ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
  set num := (ascPochhammer ℂ (m + n)).eval a * (ascPochhammer ℂ m).eval b₁ *
    (ascPochhammer ℂ n).eval b₂
  set den := (ascPochhammer ℂ m).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
    (m.factorial : ℂ) * (n.factorial : ℂ)
  have hfrac :
      ((m + 1 : ℕ) : ℂ) * (c₁ - 1 + ((m + 1 : ℕ) : ℂ)) *
          (((ascPochhammer ℂ (m + n)).eval a * (a + ((m + n : ℕ) : ℂ)) *
            ((ascPochhammer ℂ m).eval b₁ * (b₁ + (m : ℂ))) *
            (ascPochhammer ℂ n).eval b₂) /
          ((ascPochhammer ℂ m).eval c₁ * (c₁ + (m : ℂ)) *
            (ascPochhammer ℂ n).eval c₂ * (((m + 1) * m.factorial : ℕ) : ℂ) *
            (n.factorial : ℂ))) =
        (a + (m : ℂ) + (n : ℂ)) * (b₁ + (m : ℂ)) * (num / den) := by
    calc
      _ = ((a + (m : ℂ) + (n : ℂ)) * (b₁ + (m : ℂ)) * num *
            ((c₁ + (m : ℂ)) * ((m + 1 : ℕ) : ℂ))) /
          (den * ((c₁ + (m : ℂ)) * ((m + 1 : ℕ) : ℂ))) := by dsimp [num, den]; push_cast; ring
      _ = _ := by rw [mul_div_mul_right _ _ hcancel, mul_div_assoc]
  linear_combination (x * x ^ m * y ^ n) * hfrac

private lemma baseCoeff_mul_top_eq_zero_of_ascPochhammer {a : ℂ} (b₁ b₂ c₁ c₂ x y : ℂ)
    {M n : ℕ} (ha : (ascPochhammer ℂ (M + 1 + n)).eval a = 0) :
    (a + (M : ℂ) + (n : ℂ)) * baseCoeff a b₁ b₂ c₁ c₂ x y M n = 0 := by
  have hm1n : M + 1 + n = (M + n) + 1 := by omega
  rw [hm1n, ascPochhammer_succ_eval, Nat.cast_add] at ha
  rw [baseCoeff_def]
  set den := (ascPochhammer ℂ M).eval c₁ * (ascPochhammer ℂ n).eval c₂ *
    (M.factorial : ℂ) * (n.factorial : ℂ)
  calc
    _ = (((ascPochhammer ℂ (M + n)).eval a * (a + ((M : ℂ) + (n : ℂ)))) *
          (ascPochhammer ℂ M).eval b₁ * (ascPochhammer ℂ n).eval b₂) /
          den * x ^ M * y ^ n := by ring
    _ = 0 := by rw [ha]; simp

/-! ### Section 1: Difference Equations for `discreteAppellF2₁` -/

private def boxSumF2₁ (k₁ k₂ M N : ℕ) (w : ℕ → ℕ → ℂ) (u₁ u₂ : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
    w m n * fallFact (m * k₁) u₁ * fallFact (n * k₂) u₂

private lemma boxSumF2₁_def (k₁ k₂ M N : ℕ) (w : ℕ → ℕ → ℂ) (u₁ u₂ : ℂ) :
    boxSumF2₁ k₁ k₂ M N w u₁ u₂ =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        w m n * fallFact (m * k₁) u₁ * fallFact (n * k₂) u₂ := rfl

private lemma poly_eq_boxSumF2₁ (a b₁ b₂ c₁ c₂ : ℂ) (k₁ k₂ M N : ℕ) (x y u₁ u₂ : ℂ) :
    (∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₁Term a b₁ b₂ c₁ c₂ u₁ u₂ k₁ k₂ x y (m, n)) =
      boxSumF2₁ k₁ k₂ M N (baseCoeff a b₁ b₂ c₁ c₂ x y) u₁ u₂ := by
  rw [boxSumF2₁_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteAppellF2₁Term_def, baseCoeff_def, fallFact_def]; ring

private lemma discreteTheta_boxSumF2₁_left (k₁ k₂ M N : ℕ) (w : ℕ → ℕ → ℂ) (u₁ u₂ : ℂ) :
    DiscreteDiff.discreteTheta (fun v₁ ↦ boxSumF2₁ k₁ k₂ M N w v₁ u₂) u₁ =
      boxSumF2₁ k₁ k₂ M N (fun m n ↦ ((m * k₁ : ℕ) : ℂ) * w m n) u₁ u₂ := by
  simp only [boxSumF2₁_def, discreteTheta_sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hfun : (fun v₁ ↦ w m n * fallFact (m * k₁) v₁ * fallFact (n * k₂) u₂) =
      fun v₁ ↦ (w m n * fallFact (n * k₂) u₂) * fallFact (m * k₁) v₁ := by ext v₁; ring
  rw [hfun, DiscreteDiff.discreteTheta_const_mul]; dsimp only; rw [discreteTheta_fallFact]; ring

private lemma discreteTheta_boxSumF2₁_right (k₁ k₂ M N : ℕ) (w : ℕ → ℕ → ℂ) (u₁ u₂ : ℂ) :
    DiscreteDiff.discreteTheta (fun v₂ ↦ boxSumF2₁ k₁ k₂ M N w u₁ v₂) u₂ =
      boxSumF2₁ k₁ k₂ M N (fun m n ↦ ((n * k₂ : ℕ) : ℂ) * w m n) u₁ u₂ := by
  simp only [boxSumF2₁_def, discreteTheta_sum_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  rw [DiscreteDiff.discreteTheta_const_mul]; dsimp only; rw [discreteTheta_fallFact]; ring

private lemma discreteShiftTheta₁_boxSumF2₁ (c : ℂ) {k₁ : ℕ} (hk₁ : 1 ≤ k₁) (k₂ M N : ℕ)
    (w : ℕ → ℕ → ℂ) (u₁ u₂ : ℂ) :
    discreteShiftTheta₁ c k₁ (boxSumF2₁ k₁ k₂ M N w) u₁ u₂ =
      boxSumF2₁ k₁ k₂ M N (fun m n ↦ (c + (m : ℂ)) * w m n) u₁ u₂ := by
  have hk₁C : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk₁)
  rw [discreteShiftTheta₁_apply, discreteTheta_boxSumF2₁_left, boxSumF2₁_def, boxSumF2₁_def,
    boxSumF2₁_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  field_simp [hk₁C]; push_cast; ring

private lemma discreteShiftTheta₁₂_boxSumF2₁ (a : ℂ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (M N : ℕ) (w : ℕ → ℕ → ℂ) (u₁ u₂ : ℂ) :
    discreteShiftTheta₁₂ a k₁ k₂ (boxSumF2₁ k₁ k₂ M N w) u₁ u₂ =
      boxSumF2₁ k₁ k₂ M N (fun m n ↦ (a + (m : ℂ) + (n : ℂ)) * w m n) u₁ u₂ := by
  have hk₁C : (k₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk₁)
  have hk₂C : (k₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk₂)
  rw [discreteShiftTheta₁₂_apply, discreteTheta_boxSumF2₁_left, discreteTheta_boxSumF2₁_right]
  simp only [boxSumF2₁_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  field_simp [hk₁C, hk₂C]; push_cast; ring

private lemma boxSumF2₁_difference_eq_first (a b₁ b₂ c₁ c₂ : ℂ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (M N : ℕ) (x y u₁ u₂ : ℂ)
    (htop : ∀ n ∈ Finset.range (N + 1),
      (ascPochhammer ℂ (M + 1 + n)).eval a = 0 ∨
        (ascPochhammer ℂ ((M + 1) * k₁)).eval (-u₁) = 0 ∨ b₁ + (M : ℂ) = 0) :
    DiscreteDiff.discreteTheta
        (fun v₁ ↦ discreteShiftTheta₁ (c₁ - 1) k₁
          (boxSumF2₁ k₁ k₂ M N (baseCoeff a b₁ b₂ c₁ c₂ x y)) v₁ u₂) u₁ -
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-u₁) * x *
        (DiscreteDiff.backShift (1 : ℂ))^[k₁] (fun v₁ ↦ discreteShiftTheta₁₂ a k₁ k₂
          (discreteShiftTheta₁ b₁ k₁
            (boxSumF2₁ k₁ k₂ M N (baseCoeff a b₁ b₂ c₁ c₂ x y))) v₁ u₂) u₁ = 0 := by
  set B := baseCoeff a b₁ b₂ c₁ c₂ x y
  have hshift₁ : discreteShiftTheta₁ (c₁ - 1) k₁ (boxSumF2₁ k₁ k₂ M N B) =
      boxSumF2₁ k₁ k₂ M N (fun m n ↦ (c₁ - 1 + (m : ℂ)) * B m n) := by
    ext v₁ v₂; exact discreteShiftTheta₁_boxSumF2₁ (c₁ - 1) hk₁ k₂ M N B v₁ v₂
  have hshift₂ : discreteShiftTheta₁ b₁ k₁ (boxSumF2₁ k₁ k₂ M N B) =
      boxSumF2₁ k₁ k₂ M N (fun m n ↦ (b₁ + (m : ℂ)) * B m n) := by
    ext v₁ v₂; exact discreteShiftTheta₁_boxSumF2₁ b₁ hk₁ k₂ M N B v₁ v₂
  have hshift₁₂ : (fun v₁ ↦ discreteShiftTheta₁₂ a k₁ k₂
        (discreteShiftTheta₁ b₁ k₁ (boxSumF2₁ k₁ k₂ M N B)) v₁ u₂) =
      fun v₁ ↦ boxSumF2₁ k₁ k₂ M N
        (fun m n ↦ (a + (m : ℂ) + (n : ℂ)) * ((b₁ + (m : ℂ)) * B m n)) v₁ u₂ := by
    ext v₁; rw [hshift₂]; exact discreteShiftTheta₁₂_boxSumF2₁ a hk₁ hk₂ M N _ v₁ u₂
  rw [hshift₁, discreteTheta_boxSumF2₁_left, hshift₁₂, backShift_one_iter]
  have hlhs : boxSumF2₁ k₁ k₂ M N
        (fun m n ↦ ((m * k₁ : ℕ) : ℂ) * ((c₁ - 1 + (m : ℂ)) * B m n)) u₁ u₂ =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range (N + 1),
        (((m + 1) * k₁ : ℕ) : ℂ) * ((c₁ - 1 + ((m + 1 : ℕ) : ℂ)) * B (m + 1) n) *
          fallFact ((m + 1) * k₁) u₁ * fallFact (n * k₂) u₂ := by
    rw [boxSumF2₁_def, Finset.sum_range_succ']; simp
  have hrhs : boxSumF2₁ k₁ k₂ M N
        (fun m n ↦ (a + (m : ℂ) + (n : ℂ)) * ((b₁ + (m : ℂ)) * B m n)) (u₁ - (k₁ : ℂ)) u₂ =
      (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range (N + 1),
        (a + (m : ℂ) + (n : ℂ)) * ((b₁ + (m : ℂ)) * B m n) *
          fallFact (m * k₁) (u₁ - (k₁ : ℂ)) * fallFact (n * k₂) u₂) +
      (∑ n ∈ Finset.range (N + 1),
        (a + (M : ℂ) + (n : ℂ)) * ((b₁ + (M : ℂ)) * B M n) *
          fallFact (M * k₁) (u₁ - (k₁ : ℂ)) * fallFact (n * k₂) u₂) := by
    rw [boxSumF2₁_def, Finset.sum_range_succ]
  have htail : (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-u₁) * x *
      (∑ n ∈ Finset.range (N + 1),
        (a + (M : ℂ) + (n : ℂ)) * ((b₁ + (M : ℂ)) * B M n) *
          fallFact (M * k₁) (u₁ - (k₁ : ℂ)) * fallFact (n * k₂) u₂) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hfall := fallFact_succ_mul u₁ M k₁
    simp only [fallFact_def] at hfall ⊢
    rcases htop n hn with ha | hu | hb
    · have h0 := baseCoeff_mul_top_eq_zero_of_ascPochhammer b₁ b₂ c₁ c₂ x y ha
      linear_combination (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-u₁) * x *
        (b₁ + (M : ℂ)) * ((-1 : ℂ) ^ (M * k₁) *
          (ascPochhammer ℂ (M * k₁)).eval (-(u₁ - (k₁ : ℂ)))) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-u₂)) * h0
    · rw [hu, mul_zero] at hfall
      linear_combination -(k₁ : ℂ) * x * ((a + (M : ℂ) + (n : ℂ)) * ((b₁ + (M : ℂ)) * B M n)) *
        ((-1 : ℂ) ^ (n * k₂) * (ascPochhammer ℂ (n * k₂)).eval (-u₂)) * hfall
    · rw [hb]; ring
  rw [hlhs, hrhs, mul_add, htail, add_zero, Finset.mul_sum]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hstep := baseCoeff_succ_left a b₁ b₂ c₁ c₂ x y hc₁ m n
  have hfall := fallFact_succ_mul u₁ m k₁
  rw [hfall, fallFact_def k₁ u₁]
  push_cast at hstep ⊢
  linear_combination (k₁ : ℂ) * ((-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-u₁) *
    fallFact (m * k₁) (u₁ - (k₁ : ℂ))) * fallFact (n * k₂) u₂ * hstep

private lemma discreteShiftTheta₁_eq_of_box {G H : ℂ → ℂ → ℂ} {t₁ t₂ : ℕ} (c : ℂ) (k₁ : ℕ)
    (hGH : ∀ n₁ ≤ t₁, ∀ n₂ ≤ t₂, G (n₁ : ℂ) (n₂ : ℂ) = H (n₁ : ℂ) (n₂ : ℂ)) :
    ∀ n₁ ≤ t₁, ∀ n₂ ≤ t₂,
      discreteShiftTheta₁ c k₁ G (n₁ : ℂ) (n₂ : ℂ) =
        discreteShiftTheta₁ c k₁ H (n₁ : ℂ) (n₂ : ℂ) := by
  intro n₁ hn₁ n₂ hn₂
  rw [discreteShiftTheta₁_apply, discreteShiftTheta₁_apply, hGH n₁ hn₁ n₂ hn₂]
  rw [discreteTheta_eq_of_nat_le (g := fun u₁ ↦ H u₁ (n₂ : ℂ))
    fun m₁ hm₁ ↦ hGH m₁ (le_trans hm₁ hn₁) n₂ hn₂]

private lemma discreteShiftTheta₁₂_eq_of_box {G H : ℂ → ℂ → ℂ} {t₁ t₂ : ℕ} (a : ℂ) (k₁ k₂ : ℕ)
    (hGH : ∀ n₁ ≤ t₁, ∀ n₂ ≤ t₂, G (n₁ : ℂ) (n₂ : ℂ) = H (n₁ : ℂ) (n₂ : ℂ)) :
    ∀ n₁ ≤ t₁, ∀ n₂ ≤ t₂,
      discreteShiftTheta₁₂ a k₁ k₂ G (n₁ : ℂ) (n₂ : ℂ) =
        discreteShiftTheta₁₂ a k₁ k₂ H (n₁ : ℂ) (n₂ : ℂ) := by
  intro n₁ hn₁ n₂ hn₂
  rw [discreteShiftTheta₁₂_apply, discreteShiftTheta₁₂_apply, hGH n₁ hn₁ n₂ hn₂]
  rw [discreteTheta_eq_of_nat_le (g := fun u₁ ↦ H u₁ (n₂ : ℂ))
      fun m₁ hm₁ ↦ hGH m₁ (le_trans hm₁ hn₁) n₂ hn₂,
    discreteTheta_eq_of_nat_le (g := fun u₂ ↦ H (n₁ : ℂ) u₂)
      fun m₂ hm₂ ↦ hGH n₁ hn₁ m₂ (le_trans hm₂ hn₂)]

/-- First pure difference equation in `t₁` satisfied by the first discrete Appell function
`ℱ₂⁽¹⁾` on the nonnegative integer lattice `(t₁, t₂) ∈ ℕ × ℕ` for positive step sizes
`k₁, k₂ ≥ 1`. -/
theorem discreteAppellF2₁_difference_eq_first (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    DiscreteDiff.discreteTheta
        (fun u₁ ↦ discreteShiftTheta₁ (c₁ - 1) k₁
          (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ (t₂ : ℂ))
        (t₁ : ℂ) -
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-(t₁ : ℂ)) * x *
        (DiscreteDiff.backShift (1 : ℂ))^[k₁]
          (fun u₁ ↦ discreteShiftTheta₁₂ a k₁ k₂
            (discreteShiftTheta₁ b₁ k₁
              (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y))
            u₁ (t₂ : ℂ))
          (t₁ : ℂ) = 0 := by
  let P : ℂ → ℂ → ℂ := boxSumF2₁ k₁ k₂ t₁ t₂ (baseCoeff a b₁ b₂ c₁ c₂ x y)
  let G : ℂ → ℂ → ℂ := fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y
  have hGP : ∀ n₁ ≤ t₁, ∀ n₂ ≤ t₂, G (n₁ : ℂ) (n₂ : ℂ) = P (n₁ : ℂ) (n₂ : ℂ) := by
    intro n₁ hn₁ n₂ hn₂; dsimp only [G, P]
    rw [discreteAppellF2₁_eq_sum_box a b₁ b₂ c₁ c₂ n₁ n₂ k₁ k₂ t₁ t₂ hk₁ hk₂ hn₁ hn₂ x y]
    exact poly_eq_boxSumF2₁ a b₁ b₂ c₁ c₂ k₁ k₂ t₁ t₂ x y (n₁ : ℂ) (n₂ : ℂ)
  have hterm₁ :
      DiscreteDiff.discreteTheta (fun u₁ ↦ discreteShiftTheta₁ (c₁ - 1) k₁ G u₁ (t₂ : ℂ))
          (t₁ : ℂ) =
        DiscreteDiff.discreteTheta (fun u₁ ↦ discreteShiftTheta₁ (c₁ - 1) k₁ P u₁ (t₂ : ℂ))
          (t₁ : ℂ) :=
    discreteTheta_eq_of_nat_le fun n₁ hn₁ ↦
      discreteShiftTheta₁_eq_of_box (c₁ - 1) k₁ hGP n₁ hn₁ t₂ le_rfl
  have hterm₂ :
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-(t₁ : ℂ)) * x *
          (DiscreteDiff.backShift (1 : ℂ))^[k₁] (fun u₁ ↦ discreteShiftTheta₁₂ a k₁ k₂
            (discreteShiftTheta₁ b₁ k₁ G) u₁ (t₂ : ℂ)) (t₁ : ℂ) =
        (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-(t₁ : ℂ)) * x *
          (DiscreteDiff.backShift (1 : ℂ))^[k₁] (fun u₁ ↦ discreteShiftTheta₁₂ a k₁ k₂
            (discreteShiftTheta₁ b₁ k₁ P) u₁ (t₂ : ℂ)) (t₁ : ℂ) := by
    by_cases htk : t₁ < k₁
    · have hpz : (ascPochhammer ℂ k₁).eval (-(t₁ : ℂ)) = 0 := by
        simpa using ascPochhammer_neg_natCast_mul_eq_zero (m := 1) hk₁ (by simpa using htk)
      simp [hpz]
    · congr 1
      exact backShift_iter_eq_of_nat_le (Nat.le_of_not_lt htk) fun n₁ hn₁ ↦
        discreteShiftTheta₁₂_eq_of_box a k₁ k₂
          (discreteShiftTheta₁_eq_of_box b₁ k₁ hGP) n₁ hn₁ t₂ le_rfl
  change DiscreteDiff.discreteTheta (fun u₁ ↦ discreteShiftTheta₁ (c₁ - 1) k₁ G u₁ (t₂ : ℂ))
      (t₁ : ℂ) - _ = 0
  rw [hterm₁, hterm₂]
  refine boxSumF2₁_difference_eq_first a b₁ b₂ c₁ c₂ hk₁ hk₂ hc₁ t₁ t₂ x y (t₁ : ℂ) (t₂ : ℂ)
    fun _ _ ↦ Or.inr (Or.inl ?_)
  exact ascPochhammer_neg_natCast_mul_eq_zero hk₁
    (lt_of_lt_of_le (Nat.lt_succ_self t₁) (Nat.le_mul_of_pos_right (t₁ + 1) hk₁))

/-- Second pure difference equation in `t₂` satisfied by the first discrete Appell function
`ℱ₂⁽¹⁾` on the nonnegative integer lattice `(t₁, t₂) ∈ ℕ × ℕ` for positive step sizes
`k₁, k₂ ≥ 1`. -/
theorem discreteAppellF2₁_difference_eq_second (a b₁ b₂ c₁ c₂ : ℂ) (t₁ t₂ k₁ k₂ : ℕ)
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    DiscreteDiff.discreteTheta
        (fun u₂ ↦ discreteShiftTheta₂ (c₂ - 1) k₂
          (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) (t₁ : ℂ) u₂)
        (t₂ : ℂ) -
      (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-(t₂ : ℂ)) * y *
        (DiscreteDiff.backShift (1 : ℂ))^[k₂]
          (fun u₂ ↦ discreteShiftTheta₁₂ a k₁ k₂
            (discreteShiftTheta₂ b₂ k₂
              (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y))
            (t₁ : ℂ) u₂)
          (t₂ : ℂ) = 0 := by
  rw [diffEqF2₁_swap (fun v₁ v₂ ↦ discreteAppellF2₁_symm a b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)]
  exact discreteAppellF2₁_difference_eq_first a b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ hk₂ hk₁ hc₂ y x

/-- Complex-parameter polynomial companion to `discreteAppellF2₁_difference_eq_first` when
`a = -(N : ℂ)` terminates the double series for arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_difference_eq_first_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    DiscreteDiff.discreteTheta
        (fun u₁ ↦ discreteShiftTheta₁ (c₁ - 1) k₁
          (fun v₁ v₂ ↦ discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ t₂)
        t₁ -
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x *
        (DiscreteDiff.backShift (1 : ℂ))^[k₁]
          (fun u₁ ↦ discreteShiftTheta₁₂ (-(N : ℂ)) k₁ k₂
            (discreteShiftTheta₁ b₁ k₁
              (fun v₁ v₂ ↦ discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y))
            u₁ t₂)
          t₁ = 0 := by
  have hG :
      (fun v₁ v₂ ↦ discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) =
        boxSumF2₁ k₁ k₂ N N (baseCoeff (-(N : ℂ)) b₁ b₂ c₁ c₂ x y) := by
    ext v₁ v₂
    rw [discreteAppellF2₁_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y]
    exact poly_eq_boxSumF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ k₁ k₂ N N x y v₁ v₂
  rw [hG]
  refine boxSumF2₁_difference_eq_first (-(N : ℂ)) b₁ b₂ c₁ c₂ hk₁ hk₂ hc₁ N N x y t₁ t₂
    fun n _ ↦ Or.inl ?_
  have hlt : N < N + 1 + n := by omega
  have hsucc : N + 1 + n = (N + n) + 1 := by omega
  rw [hsucc]; exact ascPochhammer_eval_neg_natCast_of_lt (hsucc ▸ hlt)

/-- Complex-parameter polynomial companion to `discreteAppellF2₁_difference_eq_second` when
`a = -(N : ℂ)` terminates the double series for arbitrary `t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_difference_eq_second_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    DiscreteDiff.discreteTheta
        (fun u₂ ↦ discreteShiftTheta₂ (c₂ - 1) k₂
          (fun v₁ v₂ ↦ discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y) t₁ u₂)
        t₂ -
      (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * y *
        (DiscreteDiff.backShift (1 : ℂ))^[k₂]
          (fun u₂ ↦ discreteShiftTheta₁₂ (-(N : ℂ)) k₁ k₂
            (discreteShiftTheta₂ b₂ k₂
              (fun v₁ v₂ ↦ discreteAppellF2₁ (-(N : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y))
            t₁ u₂)
          t₂ = 0 := by
  rw [diffEqF2₁_swap (fun v₁ v₂ ↦ discreteAppellF2₁_symm (-(N : ℂ)) b₁ b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)]
  exact discreteAppellF2₁_difference_eq_first_of_neg_nat_a N b₂ b₁ c₂ c₁ t₂ t₁ k₂ k₁ hk₂ hk₁ hc₂ y x

/-- Complex-parameter polynomial companion to `discreteAppellF2₁_difference_eq_first` when
`b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)` terminate the double series for arbitrary `a, t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_difference_eq_first_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    DiscreteDiff.discreteTheta
        (fun u₁ ↦ discreteShiftTheta₁ (c₁ - 1) k₁
          (fun v₁ v₂ ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ v₁ v₂ k₁ k₂ x y) u₁ t₂)
        t₁ -
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x *
        (DiscreteDiff.backShift (1 : ℂ))^[k₁]
          (fun u₁ ↦ discreteShiftTheta₁₂ a k₁ k₂
            (discreteShiftTheta₁ (-(M : ℂ)) k₁
              (fun v₁ v₂ ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ v₁ v₂ k₁ k₂ x y))
            u₁ t₂)
          t₁ = 0 := by
  have hG :
      (fun v₁ v₂ ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ v₁ v₂ k₁ k₂ x y) =
        boxSumF2₁ k₁ k₂ M N (baseCoeff a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ x y) := by
    ext v₁ v₂
    rw [discreteAppellF2₁_eq_sum_of_neg_nat_b a M N c₁ c₂ v₁ v₂ k₁ k₂ x y]
    exact poly_eq_boxSumF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ k₁ k₂ M N x y v₁ v₂
  rw [hG]
  refine boxSumF2₁_difference_eq_first a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ hk₁ hk₂ hc₁ M N x y t₁ t₂
    fun _ _ ↦ Or.inr (Or.inr (neg_add_cancel _))

/-- Complex-parameter polynomial companion to `discreteAppellF2₁_difference_eq_second` when
`b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)` terminate the double series for arbitrary `a, t₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_difference_eq_second_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t₁ t₂ : ℂ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    DiscreteDiff.discreteTheta
        (fun u₂ ↦ discreteShiftTheta₂ (c₂ - 1) k₂
          (fun v₁ v₂ ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ v₁ v₂ k₁ k₂ x y) t₁ u₂)
        t₂ -
      (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * y *
        (DiscreteDiff.backShift (1 : ℂ))^[k₂]
          (fun u₂ ↦ discreteShiftTheta₁₂ a k₁ k₂
            (discreteShiftTheta₂ (-(N : ℂ)) k₂
              (fun v₁ v₂ ↦ discreteAppellF2₁ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ v₁ v₂ k₁ k₂ x y))
            t₁ u₂)
          t₂ = 0 := by
  rw [diffEqF2₁_swap
    (fun v₁ v₂ ↦ discreteAppellF2₁_symm a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ v₁ v₂ k₁ k₂ x y)]
  exact discreteAppellF2₁_difference_eq_first_of_neg_nat_b a N M c₂ c₁ t₂ t₁ k₂ k₁ hk₂ hk₁ hc₂ y x

/-- Mixed terminating companion to `discreteAppellF2₁_difference_eq_first` when
`b₁ = -(M : ℂ)` and `t₂ : ℕ` with `1 ≤ k₂`, valid for arbitrary `a, b₂, t₁ : ℂ`. -/
theorem discreteAppellF2₁_difference_eq_first_of_neg_nat_b₁_nat_t₂ (a : ℂ) (M : ℕ)
    (b₂ c₁ c₂ t₁ : ℂ) (t₂ k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    DiscreteDiff.discreteTheta
        (fun u₁ ↦ discreteShiftTheta₁ (c₁ - 1) k₁
          (fun v₁ v₂ ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y)
          u₁ (t₂ : ℂ))
        t₁ -
      (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x *
        (DiscreteDiff.backShift (1 : ℂ))^[k₁]
          (fun u₁ ↦ discreteShiftTheta₁₂ a k₁ k₂
            (discreteShiftTheta₁ (-(M : ℂ)) k₁
              (fun v₁ v₂ ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y))
            u₁ (t₂ : ℂ))
          t₁ = 0 := by
  let P : ℂ → ℂ → ℂ := boxSumF2₁ k₁ k₂ M t₂ (baseCoeff a (-(M : ℂ)) b₂ c₁ c₂ x y)
  let G : ℂ → ℂ → ℂ := fun v₁ v₂ ↦ discreteAppellF2₁ a (-(M : ℂ)) b₂ c₁ c₂ v₁ v₂ k₁ k₂ x y
  have hGP : ∀ v₁ : ℂ, ∀ n₂ ≤ t₂, G v₁ (n₂ : ℂ) = P v₁ (n₂ : ℂ) := by
    intro v₁ n₂ hn₂
    dsimp only [G, P]
    rw [discreteAppellF2₁_eq_sum_of_box a (-(M : ℂ)) b₂ c₁ c₂ v₁ (n₂ : ℂ) k₁ k₂ M t₂ x y]
    · exact poly_eq_boxSumF2₁ a (-(M : ℂ)) b₂ c₁ c₂ k₁ k₂ M t₂ x y v₁ (n₂ : ℂ)
    · rintro ⟨m, n⟩ (hm | hn)
      · exact discreteAppellF2₁Term_eq_zero_of_neg_nat_b₁ a M b₂ c₁ c₂ v₁ (n₂ : ℂ) k₁ k₂ x y hm
      · simp only [discreteAppellF2₁Term_def]
        rw [ascPochhammer_neg_natCast_mul_eq_zero hk₂
          (lt_of_le_of_lt hn₂ (lt_of_lt_of_le hn (Nat.le_mul_of_pos_right n hk₂)))]; simp
  have h1 : ∀ u₁ : ℂ,
      discreteShiftTheta₁ (c₁ - 1) k₁ G u₁ (t₂ : ℂ) =
        discreteShiftTheta₁ (c₁ - 1) k₁ P u₁ (t₂ : ℂ) := fun u₁ ↦ by
    simp only [discreteShiftTheta₁_apply, DiscreteDiff.discreteTheta_apply,
      hGP u₁ t₂ le_rfl, hGP (u₁ - 1) t₂ le_rfl]
  have h2 : ∀ u₁ : ℂ,
      discreteShiftTheta₁₂ a k₁ k₂ (discreteShiftTheta₁ (-(M : ℂ)) k₁ G) u₁ (t₂ : ℂ) =
        discreteShiftTheta₁₂ a k₁ k₂ (discreteShiftTheta₁ (-(M : ℂ)) k₁ P) u₁ (t₂ : ℂ) := by
    intro u₁
    have hs : ∀ v₁ : ℂ, ∀ n₂ ≤ t₂,
        discreteShiftTheta₁ (-(M : ℂ)) k₁ G v₁ (n₂ : ℂ) =
          discreteShiftTheta₁ (-(M : ℂ)) k₁ P v₁ (n₂ : ℂ) := fun v₁ n₂ hn₂ ↦ by
      simp only [discreteShiftTheta₁_apply, DiscreteDiff.discreteTheta_apply,
        hGP v₁ n₂ hn₂, hGP (v₁ - 1) n₂ hn₂]
    simp only [discreteShiftTheta₁₂_apply, hs u₁ t₂ le_rfl,
      DiscreteDiff.discreteTheta_apply, hs (u₁ - 1) t₂ le_rfl]
    congr 2
    by_cases ht2 : t₂ = 0
    · simp [ht2]
    · have hle : t₂ - 1 ≤ t₂ := Nat.sub_le t₂ 1
      have hcast : ((t₂ : ℂ) - 1) = ((t₂ - 1 : ℕ) : ℂ) := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr ht2), Nat.cast_one]
      rw [hcast, hs u₁ (t₂ - 1) hle]
  have heq :
      DiscreteDiff.discreteTheta (fun u₁ ↦ discreteShiftTheta₁ (c₁ - 1) k₁ G u₁ (t₂ : ℂ)) t₁ -
        (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x *
          (DiscreteDiff.backShift (1 : ℂ))^[k₁]
            (fun u₁ ↦ discreteShiftTheta₁₂ a k₁ k₂ (discreteShiftTheta₁ (-(M : ℂ)) k₁ G) u₁
              (t₂ : ℂ)) t₁ =
      DiscreteDiff.discreteTheta (fun u₁ ↦ discreteShiftTheta₁ (c₁ - 1) k₁ P u₁ (t₂ : ℂ)) t₁ -
        (k₁ : ℂ) * (-1 : ℂ) ^ k₁ * (ascPochhammer ℂ k₁).eval (-t₁) * x *
          (DiscreteDiff.backShift (1 : ℂ))^[k₁]
            (fun u₁ ↦ discreteShiftTheta₁₂ a k₁ k₂ (discreteShiftTheta₁ (-(M : ℂ)) k₁ P) u₁
              (t₂ : ℂ)) t₁ := by
    simp only [DiscreteDiff.discreteTheta_apply, backShift_one_iter, h1, h2]
  rw [heq]
  exact boxSumF2₁_difference_eq_first a (-(M : ℂ)) b₂ c₁ c₂ hk₁ hk₂ hc₁ M t₂ x y t₁ (t₂ : ℂ)
    fun _ _ ↦ Or.inr (Or.inr (neg_add_cancel _))

/-- Mixed terminating companion to `discreteAppellF2₁_difference_eq_second` when
`t₁ : ℕ` (`1 ≤ k₁`) and `b₂ = -(N : ℂ)`, valid for arbitrary `a, b₁, t₂ : ℂ`. -/
theorem discreteAppellF2₁_difference_eq_second_of_nat_t₁_neg_nat_b₂ (a b₁ : ℂ) (N : ℕ)
    (c₁ c₂ : ℂ) (t₁ : ℕ) (t₂ : ℂ) (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    DiscreteDiff.discreteTheta
        (fun u₂ ↦ discreteShiftTheta₂ (c₂ - 1) k₂
          (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ v₁ v₂ k₁ k₂ x y)
          (t₁ : ℂ) u₂)
        t₂ -
      (k₂ : ℂ) * (-1 : ℂ) ^ k₂ * (ascPochhammer ℂ k₂).eval (-t₂) * y *
        (DiscreteDiff.backShift (1 : ℂ))^[k₂]
          (fun u₂ ↦ discreteShiftTheta₁₂ a k₁ k₂
            (discreteShiftTheta₂ (-(N : ℂ)) k₂
              (fun v₁ v₂ ↦ discreteAppellF2₁ a b₁ (-(N : ℂ)) c₁ c₂ v₁ v₂ k₁ k₂ x y))
            (t₁ : ℂ) u₂)
          t₂ = 0 := by
  rw [diffEqF2₁_swap (fun v₁ v₂ ↦ discreteAppellF2₁_symm a b₁ (-(N : ℂ)) c₁ c₂ v₁ v₂ k₁ k₂ x y)]
  exact discreteAppellF2₁_difference_eq_first_of_neg_nat_b₁_nat_t₂ a N b₁ c₂ c₁ t₂ t₁ k₂ k₁
    hk₂ hk₁ hc₂ y x

/-! ### Section 2: Difference-Differential Equations for `discreteAppellF2₂` -/

private def boxSumF2₂ (k M N : ℕ) (w : ℕ → ℕ → ℂ) (σ u v : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
    (w m n * fallFact ((m + n) * k) σ) * u ^ m * v ^ n

private lemma boxSumF2₂_def (k M N : ℕ) (w : ℕ → ℕ → ℂ) (σ u v : ℂ) :
    boxSumF2₂ k M N w σ u v =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        (w m n * fallFact ((m + n) * k) σ) * u ^ m * v ^ n := rfl

private lemma poly_eq_boxSumF2₂ (a b₁ b₂ c₁ c₂ : ℂ) (k M N : ℕ) (σ u v : ℂ) :
    (∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        discreteAppellF2₂Term a b₁ b₂ c₁ c₂ σ k u v (m, n)) =
      boxSumF2₂ k M N (baseCoeff a b₁ b₂ c₁ c₂ 1 1) σ u v := by
  rw [boxSumF2₂_def]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [discreteAppellF2₂Term_def, baseCoeff_def, fallFact_def, one_pow, mul_one]; ring

private lemma eulerThetaX_boxSumF2₂ (k M N : ℕ) (w : ℕ → ℕ → ℂ) (σ x y : ℂ) :
    eulerThetaX (fun u v ↦ boxSumF2₂ k M N w σ u v) x y =
      boxSumF2₂ k M N (fun m n ↦ (m : ℂ) * w m n) σ x y := by
  simp only [boxSumF2₂_def]; rw [eulerThetaX_sum_pow]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma eulerShiftTheta_boxSumF2₂ (c : ℂ) (k M N : ℕ) (w : ℕ → ℕ → ℂ) (σ x y : ℂ) :
    eulerShiftTheta c (fun u v ↦ boxSumF2₂ k M N w σ u v) x y =
      boxSumF2₂ k M N (fun m n ↦ (c + (m : ℂ)) * w m n) σ x y := by
  rw [eulerShiftTheta_apply, eulerThetaX_boxSumF2₂, boxSumF2₂_def, boxSumF2₂_def, boxSumF2₂_def,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma discreteShiftTheta_boxSumF2₂ (a : ℂ) {k : ℕ} (hk : 1 ≤ k) (M N : ℕ)
    (w : ℕ → ℕ → ℂ) (τ x y : ℂ) :
    discreteShiftTheta a k (fun σ ↦ boxSumF2₂ k M N w σ x y) τ =
      boxSumF2₂ k M N (fun m n ↦ (a + (m : ℂ) + (n : ℂ)) * w m n) τ x y := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_zero_of_lt hk)
  rw [discreteShiftTheta_apply]
  simp only [boxSumF2₂_def, discreteTheta_sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  have hfun : (fun σ ↦ (w m n * fallFact ((m + n) * k) σ) * x ^ m * y ^ n) =
      fun σ ↦ (w m n * x ^ m * y ^ n) * fallFact ((m + n) * k) σ := by ext σ; ring
  rw [hfun, DiscreteDiff.discreteTheta_const_mul]; dsimp only; rw [discreteTheta_fallFact]
  field_simp [hkC]; push_cast; ring

private lemma boxSumF2₂_diff_difference_eq_first (a b₁ b₂ c₁ c₂ : ℂ) {k : ℕ} (hk : 1 ≤ k)
    (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (M N : ℕ) (t x y : ℂ)
    (htop : ∀ n ∈ Finset.range (N + 1),
      (ascPochhammer ℂ (M + 1 + n)).eval a = 0 ∨
        (ascPochhammer ℂ ((M + 1 + n) * k)).eval (-t) = 0 ∨ b₁ + (M : ℂ) = 0) :
    eulerThetaX
        (eulerShiftTheta (c₁ - 1)
          (fun u v ↦ boxSumF2₂ k M N (baseCoeff a b₁ b₂ c₁ c₂ 1 1) t u v)) x y -
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * x *
        (DiscreteDiff.backShift (1 : ℂ))^[k] (fun τ ↦ discreteShiftTheta a k
          (fun σ ↦ eulerShiftTheta b₁
            (fun u v ↦ boxSumF2₂ k M N (baseCoeff a b₁ b₂ c₁ c₂ 1 1) σ u v) x y) τ) t = 0 := by
  set B := baseCoeff a b₁ b₂ c₁ c₂ 1 1
  have hshift₁ : eulerShiftTheta (c₁ - 1) (fun u v ↦ boxSumF2₂ k M N B t u v) =
      fun u v ↦ boxSumF2₂ k M N (fun m n ↦ (c₁ - 1 + (m : ℂ)) * B m n) t u v := by
    ext u v; exact eulerShiftTheta_boxSumF2₂ (c₁ - 1) k M N B t u v
  have hshift₂ : (fun τ ↦ discreteShiftTheta a k
        (fun σ ↦ eulerShiftTheta b₁ (fun u v ↦ boxSumF2₂ k M N B σ u v) x y) τ) =
      fun τ ↦ boxSumF2₂ k M N
        (fun m n ↦ (a + (m : ℂ) + (n : ℂ)) * ((b₁ + (m : ℂ)) * B m n)) τ x y := by
    ext τ
    have heul : (fun σ ↦ eulerShiftTheta b₁ (fun u v ↦ boxSumF2₂ k M N B σ u v) x y) =
        fun σ ↦ boxSumF2₂ k M N (fun m n ↦ (b₁ + (m : ℂ)) * B m n) σ x y := by
      ext σ; exact eulerShiftTheta_boxSumF2₂ b₁ k M N B σ x y
    rw [heul]; exact discreteShiftTheta_boxSumF2₂ a hk M N _ τ x y
  rw [hshift₁, eulerThetaX_boxSumF2₂, hshift₂, backShift_one_iter]
  have hlhs : boxSumF2₂ k M N (fun m n ↦ (m : ℂ) * ((c₁ - 1 + (m : ℂ)) * B m n)) t x y =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range (N + 1),
        (((m + 1 : ℕ) : ℂ) * ((c₁ - 1 + ((m + 1 : ℕ) : ℂ)) * B (m + 1) n) *
          fallFact ((m + 1 + n) * k) t) * x ^ (m + 1) * y ^ n := by
    rw [boxSumF2₂_def, Finset.sum_range_succ']; simp
  have hrhs : boxSumF2₂ k M N
        (fun m n ↦ (a + (m : ℂ) + (n : ℂ)) * ((b₁ + (m : ℂ)) * B m n)) (t - (k : ℂ)) x y =
      (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range (N + 1),
        ((a + (m : ℂ) + (n : ℂ)) * ((b₁ + (m : ℂ)) * B m n) *
          fallFact ((m + n) * k) (t - (k : ℂ))) * x ^ m * y ^ n) +
      (∑ n ∈ Finset.range (N + 1),
        ((a + (M : ℂ) + (n : ℂ)) * ((b₁ + (M : ℂ)) * B M n) *
          fallFact ((M + n) * k) (t - (k : ℂ))) * x ^ M * y ^ n) := by
    rw [boxSumF2₂_def, Finset.sum_range_succ]
  have htail : (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * x *
      (∑ n ∈ Finset.range (N + 1),
        ((a + (M : ℂ) + (n : ℂ)) * ((b₁ + (M : ℂ)) * B M n) *
          fallFact ((M + n) * k) (t - (k : ℂ))) * x ^ M * y ^ n) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hm1n : M + 1 + n = (M + n) + 1 := by omega
    have hfall := fallFact_succ_mul t (M + n) k
    rw [← hm1n] at hfall
    simp only [fallFact_def] at hfall ⊢
    rcases htop n hn with ha | ht | hb
    · have h0 := baseCoeff_mul_top_eq_zero_of_ascPochhammer b₁ b₂ c₁ c₂ 1 1 ha
      linear_combination (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * x * (b₁ + (M : ℂ)) *
        ((-1 : ℂ) ^ ((M + n) * k) * (ascPochhammer ℂ ((M + n) * k)).eval (-(t - (k : ℂ)))) *
        x ^ M * y ^ n * h0
    · rw [ht, mul_zero] at hfall
      linear_combination -x * ((a + (M : ℂ) + (n : ℂ)) * ((b₁ + (M : ℂ)) * B M n)) *
        x ^ M * y ^ n * hfall
    · rw [hb]; ring
  rw [hlhs, hrhs, mul_add, htail, add_zero, Finset.mul_sum]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hm1n : m + 1 + n = (m + n) + 1 := by omega
  have hstep := baseCoeff_succ_left a b₁ b₂ c₁ c₂ 1 1 hc₁ m n
  have hfall := fallFact_succ_mul t (m + n) k
  rw [← hm1n] at hfall
  rw [hfall, fallFact_def k t, pow_succ]
  linear_combination ((-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) *
    fallFact ((m + n) * k) (t - (k : ℂ))) * (x ^ m * x * y ^ n) * hstep

/-- First difference-differential equation (in `t` and `x`) satisfied by the second discrete
Appell function `ℱ₂⁽²⁾` for `t ∈ ℕ` and positive step size `k ≥ 1`. -/
theorem discreteAppellF2₂_diff_difference_eq_first (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ)
    (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerThetaX
        (eulerShiftTheta (c₁ - 1)
          (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v))
        x y -
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * x *
        (DiscreteDiff.backShift (1 : ℂ))^[k]
          (fun τ ↦ discreteShiftTheta a k
            (fun σ ↦ eulerShiftTheta b₁
              (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ σ k u v) x y)
            τ)
          (t : ℂ) = 0 := by
  let Q : ℂ → ℂ → ℂ → ℂ := boxSumF2₂ k t t (baseCoeff a b₁ b₂ c₁ c₂ 1 1)
  let F : ℂ → ℂ → ℂ → ℂ := fun σ u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ σ k u v
  have hFQ : ∀ n₀ ≤ t, F (n₀ : ℂ) = Q (n₀ : ℂ) := by
    intro n₀ hn₀; ext u v; dsimp only [F, Q]
    rw [discreteAppellF2₂_eq_sum_box a b₁ b₂ c₁ c₂ n₀ k t t hk hn₀ hn₀ u v]
    exact poly_eq_boxSumF2₂ a b₁ b₂ c₁ c₂ k t t (n₀ : ℂ) u v
  have hshiftQ : ∀ n₀ ≤ t,
      discreteShiftTheta a k (fun σ ↦ eulerShiftTheta b₁ (F σ) x y) (n₀ : ℂ) =
        discreteShiftTheta a k (fun σ ↦ eulerShiftTheta b₁ (Q σ) x y) (n₀ : ℂ) := by
    intro n₀ hn₀
    rw [discreteShiftTheta_apply, discreteShiftTheta_apply, hFQ n₀ hn₀]
    rw [discreteTheta_eq_of_nat_le (g := fun σ ↦ eulerShiftTheta b₁ (Q σ) x y)
      fun m₀ hm₀ ↦ by rw [hFQ m₀ (le_trans hm₀ hn₀)]]
  have hterm₂ :
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * x *
          (DiscreteDiff.backShift (1 : ℂ))^[k] (fun τ ↦ discreteShiftTheta a k
            (fun σ ↦ eulerShiftTheta b₁ (F σ) x y) τ) (t : ℂ) =
        (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * x *
          (DiscreteDiff.backShift (1 : ℂ))^[k] (fun τ ↦ discreteShiftTheta a k
            (fun σ ↦ eulerShiftTheta b₁ (Q σ) x y) τ) (t : ℂ) := by
    by_cases htk : t < k
    · have hpz : (ascPochhammer ℂ k).eval (-(t : ℂ)) = 0 := by
        simpa using ascPochhammer_neg_natCast_mul_eq_zero (m := 1) hk (by simpa using htk)
      simp [hpz]
    · congr 1
      exact backShift_iter_eq_of_nat_le (Nat.le_of_not_lt htk) hshiftQ
  change eulerThetaX (eulerShiftTheta (c₁ - 1) (F (t : ℂ))) x y - _ = 0
  rw [hFQ t le_rfl, hterm₂]
  refine boxSumF2₂_diff_difference_eq_first a b₁ b₂ c₁ c₂ hk hc₁ t t (t : ℂ) x y
    fun n _ ↦ Or.inr (Or.inl ?_)
  have hlt : t < (t + 1 + n) * k :=
    lt_of_lt_of_le (by omega : t < t + 1 + n) (Nat.le_mul_of_pos_right (t + 1 + n) hk)
  exact ascPochhammer_neg_natCast_mul_eq_zero hk hlt

/-- Second difference-differential equation (in `t` and `y`) satisfied by the second discrete
Appell function `ℱ₂⁽²⁾` for `t ∈ ℕ` and positive step size `k ≥ 1`. -/
theorem discreteAppellF2₂_diff_difference_eq_second (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ)
    (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerPhiY
        (eulerShiftPhi (c₂ - 1)
          (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v))
        x y -
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * y *
        (DiscreteDiff.backShift (1 : ℂ))^[k]
          (fun τ ↦ discreteShiftTheta a k
            (fun σ ↦ eulerShiftPhi b₂
              (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ σ k u v) x y)
            τ)
          (t : ℂ) = 0 := by
  rw [diffDiffEqF2₂_swap (fun σ u v ↦ discreteAppellF2₂_symm a b₁ b₂ c₁ c₂ σ k u v)]
  exact discreteAppellF2₂_diff_difference_eq_first a b₂ b₁ c₂ c₁ t k hk hc₂ y x

/-- Complex-parameter polynomial companion to `discreteAppellF2₂_diff_difference_eq_first` when
`a = -(N : ℂ)` terminates the double series for arbitrary `t : ℂ`. -/
theorem discreteAppellF2₂_diff_difference_eq_first_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerThetaX
        (eulerShiftTheta (c₁ - 1)
          (fun u v ↦ discreteAppellF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ t k u v))
        x y -
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * x *
        (DiscreteDiff.backShift (1 : ℂ))^[k]
          (fun τ ↦ discreteShiftTheta (-(N : ℂ)) k
            (fun σ ↦ eulerShiftTheta b₁
              (fun u v ↦ discreteAppellF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ σ k u v) x y)
            τ)
          t = 0 := by
  have hF : ∀ σ : ℂ,
      (fun u v ↦ discreteAppellF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ σ k u v) =
        boxSumF2₂ k N N (baseCoeff (-(N : ℂ)) b₁ b₂ c₁ c₂ 1 1) σ := by
    intro σ; ext u v
    rw [discreteAppellF2₂_eq_sum_of_neg_nat_a N b₁ b₂ c₁ c₂ σ k u v]
    exact poly_eq_boxSumF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ k N N σ u v
  simp only [hF]
  refine boxSumF2₂_diff_difference_eq_first (-(N : ℂ)) b₁ b₂ c₁ c₂ hk hc₁ N N t x y
    fun n _ ↦ Or.inl ?_
  have hlt : N < N + 1 + n := by omega
  have hsucc : N + 1 + n = (N + n) + 1 := by omega
  rw [hsucc]; exact ascPochhammer_eval_neg_natCast_of_lt (hsucc ▸ hlt)

/-- Complex-parameter polynomial companion to `discreteAppellF2₂_diff_difference_eq_second` when
`a = -(N : ℂ)` terminates the double series for arbitrary `t : ℂ`. -/
theorem discreteAppellF2₂_diff_difference_eq_second_of_neg_nat_a (N : ℕ) (b₁ b₂ c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerPhiY
        (eulerShiftPhi (c₂ - 1)
          (fun u v ↦ discreteAppellF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ t k u v))
        x y -
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * y *
        (DiscreteDiff.backShift (1 : ℂ))^[k]
          (fun τ ↦ discreteShiftTheta (-(N : ℂ)) k
            (fun σ ↦ eulerShiftPhi b₂
              (fun u v ↦ discreteAppellF2₂ (-(N : ℂ)) b₁ b₂ c₁ c₂ σ k u v) x y)
            τ)
          t = 0 := by
  rw [diffDiffEqF2₂_swap (fun σ u v ↦ discreteAppellF2₂_symm (-(N : ℂ)) b₁ b₂ c₁ c₂ σ k u v)]
  exact discreteAppellF2₂_diff_difference_eq_first_of_neg_nat_a N b₂ b₁ c₂ c₁ t k hk hc₂ y x

/-- Complex-parameter polynomial companion to `discreteAppellF2₂_diff_difference_eq_first` when
`b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)` terminate the double series for arbitrary `a, t : ℂ`. -/
theorem discreteAppellF2₂_diff_difference_eq_first_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₁ : ∀ m : ℕ, c₁ + (m : ℂ) ≠ 0) (x y : ℂ) :
    eulerThetaX
        (eulerShiftTheta (c₁ - 1)
          (fun u v ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k u v))
        x y -
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * x *
        (DiscreteDiff.backShift (1 : ℂ))^[k]
          (fun τ ↦ discreteShiftTheta a k
            (fun σ ↦ eulerShiftTheta (-(M : ℂ))
              (fun u v ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ σ k u v) x y)
            τ)
          t = 0 := by
  have hF : ∀ σ : ℂ,
      (fun u v ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ σ k u v) =
        boxSumF2₂ k M N (baseCoeff a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ 1 1) σ := by
    intro σ; ext u v
    rw [discreteAppellF2₂_eq_sum_of_neg_nat_b a M N c₁ c₂ σ k u v]
    exact poly_eq_boxSumF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ k M N σ u v
  simp only [hF]
  refine boxSumF2₂_diff_difference_eq_first a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ hk hc₁ M N t x y
    fun _ _ ↦ Or.inr (Or.inr (neg_add_cancel _))

/-- Complex-parameter polynomial companion to `discreteAppellF2₂_diff_difference_eq_second` when
`b₁ = -(M : ℂ)` and `b₂ = -(N : ℂ)` terminate the double series for arbitrary `a, t : ℂ`. -/
theorem discreteAppellF2₂_diff_difference_eq_second_of_neg_nat_b (a : ℂ) (M N : ℕ) (c₁ c₂ t : ℂ)
    (k : ℕ) (hk : 1 ≤ k) (hc₂ : ∀ n : ℕ, c₂ + (n : ℂ) ≠ 0) (x y : ℂ) :
    eulerPhiY
        (eulerShiftPhi (c₂ - 1)
          (fun u v ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ t k u v))
        x y -
      (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-t) * y *
        (DiscreteDiff.backShift (1 : ℂ))^[k]
          (fun τ ↦ discreteShiftTheta a k
            (fun σ ↦ eulerShiftPhi (-(N : ℂ))
              (fun u v ↦ discreteAppellF2₂ a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ σ k u v) x y)
            τ)
          t = 0 := by
  rw [diffDiffEqF2₂_swap
    (fun σ u v ↦ discreteAppellF2₂_symm a (-(M : ℂ)) (-(N : ℂ)) c₁ c₂ σ k u v)]
  exact discreteAppellF2₂_diff_difference_eq_first_of_neg_nat_b a N M c₂ c₁ t k hk hc₂ y x

/-! ### Section 3: Counterexamples to Printed Equations with Spurious Factor `k` -/

private lemma hc_one_add_nat_ne_zero : ∀ m : ℕ, (1 : ℂ) + (m : ℂ) ≠ 0 := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at hre
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith

private lemma discreteAppellF2₂_at_zero_t (a b₁ b₂ c₁ c₂ : ℂ) {k : ℕ} (hk : 1 ≤ k)
    (u v : ℂ) : discreteAppellF2₂ a b₁ b₂ c₁ c₂ 0 k u v = 1 := by
  simpa using discreteAppellF2₂_eq_sum_range a b₁ b₂ c₁ c₂ 0 k hk u v

/-- Exact evaluation (`-1 / 2`) of the printed first difference-differential expression for
`ℱ₂⁽²⁾` (retaining the spurious factor `k`) at `a = b₁ = b₂ = c₁ = c₂ = 1`, `t = 2`, `k = 2`,
`x = 1 / 4`, `y = 0`. -/
theorem discreteAppellF2₂_printed_eq_first_eval :
    eulerThetaX
        (eulerShiftTheta ((1 : ℂ) - 1)
          (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 ((2 : ℕ) : ℂ) 2 u v))
        (1 / 4) 0 -
      ((2 : ℕ) : ℂ) * (-1 : ℂ) ^ (2 : ℕ) *
        (ascPochhammer ℂ 2).eval (-((2 : ℕ) : ℂ)) * (1 / 4 : ℂ) *
        (DiscreteDiff.backShift (1 : ℂ))^[2]
          (fun τ ↦ discreteShiftTheta 1 2
            (fun σ ↦ eulerShiftTheta 1
              (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 σ 2 u v) (1 / 4) 0)
            τ)
          ((2 : ℕ) : ℂ) = -(1 / 2 : ℂ) := by
  have hrep := discreteAppellF2₂_diff_difference_eq_first 1 1 1 1 1 2 2 (by omega)
    hc_one_add_nat_ne_zero (1 / 4) 0
  have hshift :
      (DiscreteDiff.backShift (1 : ℂ))^[2] (fun τ ↦ discreteShiftTheta 1 2
        (fun σ ↦ eulerShiftTheta 1
          (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 σ 2 u v) (1 / 4) 0) τ) ((2 : ℕ) : ℂ) = 1 := by
    rw [backShift_one_iter, sub_self, discreteShiftTheta_apply, DiscreteDiff.discreteTheta_apply,
      zero_mul, mul_zero, add_zero, one_mul]
    have hF0 : (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 0 2 u v) = fun _ _ ↦ 1 := by
      ext u v; exact discreteAppellF2₂_at_zero_t 1 1 1 1 1 (by omega) u v
    rw [hF0, eulerShiftTheta_apply, eulerThetaX_def, deriv_const, mul_zero, add_zero, mul_one]
  have hpoch : (ascPochhammer ℂ 2).eval (-((2 : ℕ) : ℂ)) = 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, ascPochhammer_succ_eval, ascPochhammer_one, eval_X]
    norm_num
  linear_combination hrep - (by rw [hshift, hpoch]; norm_num :
    (-1 : ℂ) ^ (2 : ℕ) * (ascPochhammer ℂ 2).eval (-((2 : ℕ) : ℂ)) * (1 / 4 : ℂ) *
      (DiscreteDiff.backShift (1 : ℂ))^[2] (fun τ ↦ discreteShiftTheta 1 2
        (fun σ ↦ eulerShiftTheta 1
          (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 σ 2 u v) (1 / 4) 0) τ) ((2 : ℕ) : ℂ) =
      (1 / 2 : ℂ))

/-- Counterexample showing that the printed first difference-differential equation for `ℱ₂⁽²⁾`
with factor `k` is nonzero at `a = b₁ = b₂ = c₁ = c₂ = 1`, `t = 2`, `k = 2`, `x = 1 / 4`,
`y = 0`. -/
theorem discreteAppellF2₂_printed_eq_first_counterexample :
    eulerThetaX
        (eulerShiftTheta ((1 : ℂ) - 1)
          (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 ((2 : ℕ) : ℂ) 2 u v))
        (1 / 4) 0 -
      ((2 : ℕ) : ℂ) * (-1 : ℂ) ^ (2 : ℕ) *
        (ascPochhammer ℂ 2).eval (-((2 : ℕ) : ℂ)) * (1 / 4 : ℂ) *
        (DiscreteDiff.backShift (1 : ℂ))^[2]
          (fun τ ↦ discreteShiftTheta 1 2
            (fun σ ↦ eulerShiftTheta 1
              (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 σ 2 u v) (1 / 4) 0)
            τ)
          ((2 : ℕ) : ℂ) ≠ 0 := by
  rw [discreteAppellF2₂_printed_eq_first_eval]; norm_num

/-- Existential witness inside the domain `1 ≤ k`, `0 < c₁.re`, `0 < c₂.re`, `‖x‖ + ‖y‖ < 1`
refuting the printed first difference-differential equation for `ℱ₂⁽²⁾` with factor `k`. -/
theorem discreteAppellF2₂_printed_eq_first_exists_counterexample :
    ∃ (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (x y : ℂ),
      1 ≤ k ∧ 0 < a.re ∧ 0 < b₁.re ∧ 0 < b₂.re ∧ 0 < c₁.re ∧ 0 < c₂.re ∧
        ‖x‖ + ‖y‖ < 1 ∧
        eulerThetaX
            (eulerShiftTheta (c₁ - 1)
              (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v))
            x y -
          (k : ℂ) * (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * x *
            (DiscreteDiff.backShift (1 : ℂ))^[k]
              (fun τ ↦ discreteShiftTheta a k
                (fun σ ↦ eulerShiftTheta b₁
                  (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ σ k u v) x y)
                τ)
              (t : ℂ) ≠ 0 := by
  refine ⟨1, 1, 1, 1, 1, 2, 2, 1 / 4, 0, by omega, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, discreteAppellF2₂_printed_eq_first_counterexample⟩

/-- Exact evaluation (`-1 / 2`) of the printed second difference-differential expression for
`ℱ₂⁽²⁾` (retaining the spurious factor `k`) at `a = b₁ = b₂ = c₁ = c₂ = 1`, `t = 2`, `k = 2`,
`x = 0`, `y = 1 / 4`. -/
theorem discreteAppellF2₂_printed_eq_second_eval :
    eulerPhiY
        (eulerShiftPhi ((1 : ℂ) - 1)
          (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 ((2 : ℕ) : ℂ) 2 u v))
        0 (1 / 4) -
      ((2 : ℕ) : ℂ) * (-1 : ℂ) ^ (2 : ℕ) *
        (ascPochhammer ℂ 2).eval (-((2 : ℕ) : ℂ)) * (1 / 4 : ℂ) *
        (DiscreteDiff.backShift (1 : ℂ))^[2]
          (fun τ ↦ discreteShiftTheta 1 2
            (fun σ ↦ eulerShiftPhi 1
              (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 σ 2 u v) 0 (1 / 4))
            τ)
          ((2 : ℕ) : ℂ) = -(1 / 2 : ℂ) := by
  rw [diffDiffEqF2₂_swap (fun σ u v ↦ discreteAppellF2₂_symm 1 1 1 1 1 σ 2 u v)]
  exact discreteAppellF2₂_printed_eq_first_eval

/-- Counterexample showing that the printed second difference-differential equation for `ℱ₂⁽²⁾`
with factor `k` is nonzero at `a = b₁ = b₂ = c₁ = c₂ = 1`, `t = 2`, `k = 2`, `x = 0`,
`y = 1 / 4`. -/
theorem discreteAppellF2₂_printed_eq_second_counterexample :
    eulerPhiY
        (eulerShiftPhi ((1 : ℂ) - 1)
          (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 ((2 : ℕ) : ℂ) 2 u v))
        0 (1 / 4) -
      ((2 : ℕ) : ℂ) * (-1 : ℂ) ^ (2 : ℕ) *
        (ascPochhammer ℂ 2).eval (-((2 : ℕ) : ℂ)) * (1 / 4 : ℂ) *
        (DiscreteDiff.backShift (1 : ℂ))^[2]
          (fun τ ↦ discreteShiftTheta 1 2
            (fun σ ↦ eulerShiftPhi 1
              (fun u v ↦ discreteAppellF2₂ 1 1 1 1 1 σ 2 u v) 0 (1 / 4))
            τ)
          ((2 : ℕ) : ℂ) ≠ 0 := by
  rw [discreteAppellF2₂_printed_eq_second_eval]; norm_num

/-- Existential witness inside the domain `1 ≤ k`, `0 < c₁.re`, `0 < c₂.re`, `‖x‖ + ‖y‖ < 1`
refuting the printed second difference-differential equation for `ℱ₂⁽²⁾` with factor `k`. -/
theorem discreteAppellF2₂_printed_eq_second_exists_counterexample :
    ∃ (a b₁ b₂ c₁ c₂ : ℂ) (t k : ℕ) (x y : ℂ),
      1 ≤ k ∧ 0 < a.re ∧ 0 < b₁.re ∧ 0 < b₂.re ∧ 0 < c₁.re ∧ 0 < c₂.re ∧
        ‖x‖ + ‖y‖ < 1 ∧
        eulerPhiY
            (eulerShiftPhi (c₂ - 1)
              (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ (t : ℂ) k u v))
            x y -
          (k : ℂ) * (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (-(t : ℂ)) * y *
            (DiscreteDiff.backShift (1 : ℂ))^[k]
              (fun τ ↦ discreteShiftTheta a k
                (fun σ ↦ eulerShiftPhi b₂
                  (fun u v ↦ discreteAppellF2₂ a b₁ b₂ c₁ c₂ σ k u v) x y)
                τ)
              (t : ℂ) ≠ 0 := by
  refine ⟨1, 1, 1, 1, 1, 2, 2, 0, 1 / 4, by omega, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, discreteAppellF2₂_printed_eq_second_counterexample⟩

end Papers.arxiv_2401_06501

end
