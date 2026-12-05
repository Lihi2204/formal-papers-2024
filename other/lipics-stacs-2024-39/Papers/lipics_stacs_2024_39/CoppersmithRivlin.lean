module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Zero-`log d` Coppersmith–Rivlin Polynomial Growth Bound

This module establishes `abs_eval_le_exp_of_forall_nat`: any real polynomial `p` of degree at most
`d` (`2 * d ≤ k`) bounded in absolute value by `1` at all integers `0, …, k` satisfies
`|p(x)| ≤ exp(45 d^2 / k + 8)` on `[0, k]`, via Bernstein's inequality and quadratic nodes.
-/

public section

open Finset Real Polynomial
open Set (Icc)

namespace Papers.lipics_stacs_2024_39

/-! ### Elementary Exponential and Product Helpers -/

private lemma inv_one_sub_le_exp_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    (1 - t)⁻¹ ≤ Real.exp (2 * t) := by
  have hden : 0 < 1 - t := by linarith
  have h1 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ hden]
    nlinarith [sq_nonneg t]
  exact h1.trans (Real.add_one_le_exp (2 * t) |>.trans_eq' (by ring))

private lemma prod_inv_one_sub_le_exp {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf0 : ∀ r ∈ S, 0 ≤ f r) (hf1 : ∀ r ∈ S, f r ≤ 1 / 2) :
    ∏ r ∈ S, (1 - f r)⁻¹ ≤ Real.exp (2 * ∑ r ∈ S, f r) := by
  have hnn : ∀ r ∈ S, 0 ≤ (1 - f r)⁻¹ := fun r hr ↦ by
    have hpos : 0 < 1 - f r := by linarith [hf1 r hr]
    exact inv_nonneg.mpr hpos.le
  calc ∏ r ∈ S, (1 - f r)⁻¹
      ≤ ∏ r ∈ S, Real.exp (2 * f r) :=
        Finset.prod_le_prod₀ hnn (fun r hr ↦ inv_one_sub_le_exp_two_mul (hf0 r hr) (hf1 r hr))
    _ = Real.exp (∑ r ∈ S, 2 * f r) := (Real.exp_sum S (fun r ↦ 2 * f r)).symm
    _ = Real.exp (2 * ∑ r ∈ S, f r) := by rw [Finset.mul_sum]

private lemma sum_Ico_sub_tel (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (f i - f (i + 1)) = f a - f b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
      ring

private lemma sum_inv_sq_Ico_le {s d : ℕ} (hs : 1 ≤ s) :
    ∑ i ∈ Finset.Ico (s + 1) (d + 1), (1 : ℝ) / ((i : ℝ) ^ 2) ≤ 1 / (s : ℝ) := by
  rcases le_or_gt (d + 1) (s + 1) with hle | hlt
  · rw [Finset.Ico_eq_empty (by omega : ¬ s + 1 < d + 1), Finset.sum_empty]
    positivity
  calc ∑ i ∈ Finset.Ico (s + 1) (d + 1), (1 : ℝ) / ((i : ℝ) ^ 2)
      ≤ ∑ i ∈ Finset.Ico (s + 1) (d + 1), ((1 : ℝ) / ((i : ℝ) - 1) - 1 / (i : ℝ)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_mem := Finset.mem_Ico.mp hi
        have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 2 ≤ i)
        have hpos1 : (0 : ℝ) < (i : ℝ) - 1 := by linarith
        have hpos2 : (0 : ℝ) < (i : ℝ) := by linarith
        rw [div_sub_div _ _ hpos1.ne' hpos2.ne', one_mul, mul_one,
          show (i : ℝ) - ((i : ℝ) - 1) = 1 from by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
    _ = 1 / (s : ℝ) - 1 / (d : ℝ) := by
        have ht := sum_Ico_sub_tel (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) - 1)) (by omega : s + 1 ≤ d + 1)
        have hcongr : ∑ i ∈ Finset.Ico (s + 1) (d + 1), ((1 : ℝ) / ((i : ℝ) - 1) - 1 / (i : ℝ)) =
            ∑ i ∈ Finset.Ico (s + 1) (d + 1),
              ((1 : ℝ) / ((i : ℝ) - 1) - (1 : ℝ) / (((i + 1 : ℕ) : ℝ) - 1)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast; ring_nf
        rw [hcongr, ht]
        push_cast
        ring_nf
    _ ≤ 1 / (s : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
        linarith

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ A ∩ B, 0 ≤ f x) :
    ∑ x ∈ A ∪ B, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg hf
  linarith

private lemma sum_inv_abs_sq_sub_sq_le {s i d : ℕ} (hi : s < i) (hid : i ≤ d) :
    ∑ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
      (1 : ℝ) / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| ≤ 3 := by
  classical
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hsub : (Finset.Ico (s + 1) (d + 1)).erase i ⊆
      Finset.Ico 1 i ∪ Finset.Ico (i + 1) (min (2 * i + 1) (d + 1)) ∪
        Finset.Ico (2 * i + 1) (d + 1) := by
    intro r hr
    rw [Finset.mem_erase, Finset.mem_Ico] at hr
    rcases lt_trichotomy r i with hlt | rfl | hgt
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, hlt⟩))
    · exact False.elim (hr.1 rfl)
    · rcases le_or_gt r (2 * i) with hle2 | hgt2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_Ico.mpr ⟨hgt, by omega⟩))
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hgt2, hr.2.2⟩)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans ?_
  have hle1 : ∑ r ∈ Finset.Ico 1 i, (1 : ℝ) / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| ≤ 1 := by
    have hsum : ∑ r ∈ Finset.Ico 1 i, (1 : ℝ) / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| ≤
        ∑ _r ∈ Finset.Ico 1 i, (1 : ℝ) / (i : ℝ) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hri : (r : ℝ) < i := by exact_mod_cast hr.2
      have hge : (i : ℝ) ≤ |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| := by
        have hpos : (0 : ℝ) < (i : ℝ) ^ 2 - (r : ℝ) ^ 2 := by nlinarith
        rw [abs_of_pos hpos]
        have h1 : (1 : ℝ) ≤ (i : ℝ) - (r : ℝ) := by
          have : (r : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hr.2
          linarith
        have h2 : (i : ℝ) ≤ (i : ℝ) + (r : ℝ) := by
          have : (0 : ℝ) ≤ (r : ℝ) := by positivity
          linarith
        calc (i : ℝ) = 1 * (i : ℝ) := (one_mul _).symm
          _ ≤ ((i : ℝ) - r) * (i + r) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (i : ℝ) ^ 2 - (r : ℝ) ^ 2 := by ring
      exact one_div_le_one_div_of_le hi_pos hge
    refine hsum.trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div, div_le_one hi_pos]
    exact_mod_cast (by omega : i - 1 ≤ i)
  have hle2 : ∑ r ∈ Finset.Ico (i + 1) (min (2 * i + 1) (d + 1)),
      (1 : ℝ) / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| ≤ 1 := by
    have hsum : ∑ r ∈ Finset.Ico (i + 1) (min (2 * i + 1) (d + 1)),
        (1 : ℝ) / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| ≤
        ∑ _r ∈ Finset.Ico (i + 1) (min (2 * i + 1) (d + 1)), (1 : ℝ) / (i : ℝ) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hge : (i : ℝ) ≤ |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| := by
        have hr1 : (i : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
        have hneg : (i : ℝ) ^ 2 - (r : ℝ) ^ 2 < 0 := by nlinarith
        rw [abs_of_neg hneg]
        have h1 : (1 : ℝ) ≤ (r : ℝ) - (i : ℝ) := by
          have : (i : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr.1
          linarith
        have h2 : (i : ℝ) ≤ (r : ℝ) + (i : ℝ) := by
          have : (0 : ℝ) ≤ (r : ℝ) := by positivity
          linarith
        calc (i : ℝ) = 1 * (i : ℝ) := (one_mul _).symm
          _ ≤ ((r : ℝ) - i) * (r + i) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = -((i : ℝ) ^ 2 - (r : ℝ) ^ 2) := by ring
      exact one_div_le_one_div_of_le hi_pos hge
    refine hsum.trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div, div_le_one hi_pos]
    exact_mod_cast (by omega : min (2 * i + 1) (d + 1) - (i + 1) ≤ i)
  have hle3 : ∑ r ∈ Finset.Ico (2 * i + 1) (d + 1),
      (1 : ℝ) / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| ≤ 1 := by
    have hsum : ∑ r ∈ Finset.Ico (2 * i + 1) (d + 1),
        (1 : ℝ) / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| ≤
        2 * ∑ r ∈ Finset.Ico (2 * i + 1) (d + 1), (1 : ℝ) / ((r : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hri : 2 * (i : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 2 * i < r)
      have hneg : (i : ℝ) ^ 2 - (r : ℝ) ^ 2 < 0 := by nlinarith
      rw [abs_of_neg hneg, mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith
    refine hsum.trans ?_
    have hi1 : 1 ≤ 2 * i := by omega
    have hinv := sum_inv_sq_Ico_le (d := d) hi1
    have hge1 : (1 : ℝ) / (2 * (i : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2 * i))
    push_cast at hinv
    linarith
  have hu1 := sum_union_le_of_nonneg
    (Finset.Ico 1 i ∪ Finset.Ico (i + 1) (min (2 * i + 1) (d + 1)))
    (Finset.Ico (2 * i + 1) (d + 1))
    (fun r ↦ (1 : ℝ) / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) (fun _ _ ↦ by positivity)
  have hu2 := sum_union_le_of_nonneg (Finset.Ico 1 i)
    (Finset.Ico (i + 1) (min (2 * i + 1) (d + 1)))
    (fun r ↦ (1 : ℝ) / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) (fun _ _ ↦ by positivity)
  linarith

private lemma factorial_sq_le_factorial_mul_factorial {i d : ℕ} (hi : i ≤ d) :
    d.factorial ^ 2 ≤ (d - i).factorial * (d + i).factorial := by
  induction i with
  | zero => simp [sq]
  | succ i ih =>
    have ih' := ih (by omega : i ≤ d)
    have hstep1 : (d - i).factorial = (d - i) * (d - (i + 1)).factorial := by
      have : d - i = (d - (i + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hstep2 : (d + (i + 1)).factorial = (d + i + 1) * (d + i).factorial := by
      rw [← Nat.add_assoc, Nat.factorial_succ]
    rw [hstep2]
    have hmul : d - i ≤ d + i + 1 := by omega
    calc d.factorial ^ 2 ≤ (d - i).factorial * (d + i).factorial := ih'
      _ = (d - i) * (d - (i + 1)).factorial * (d + i).factorial := by rw [hstep1]
      _ ≤ (d + i + 1) * (d - (i + 1)).factorial * (d + i).factorial := by gcongr
      _ = (d - (i + 1)).factorial * ((d + i + 1) * (d + i).factorial) := by ring

private lemma prod_Ico_rev_sub {i : ℕ} :
    ∏ r ∈ Finset.Ico 1 i, (i - r) = (i - 1).factorial := by
  induction i with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hmem : 1 ∈ Finset.Ico 1 (k + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rw [← Finset.mul_prod_erase (Finset.Ico 1 (k + 1)) (fun x ↦ k + 1 - x) hmem]
      have hset : (Finset.Ico 1 (k + 1)).erase 1 = Finset.Ico 2 (k + 1) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [hset]
      have hshift : ∏ x ∈ Finset.Ico 2 (k + 1), (k + 1 - x) = ∏ x ∈ Finset.Ico 1 k, (k - x) := by
        refine Finset.prod_bij (fun x _ ↦ x - 1) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Ico] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ h; rw [Finset.mem_Ico] at hx₁ hx₂; omega
        · intro y hy; rw [Finset.mem_Ico] at hy
          exact ⟨y + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro x hx; rw [Finset.mem_Ico] at hx; omega
      rw [hshift, ih, Nat.add_sub_cancel]
      exact Nat.mul_factorial_pred hk.ne'

private lemma prod_Ico_sub_eq_factorial {i d : ℕ} (hi : i ≤ d) :
    ∏ r ∈ Finset.Ico (i + 1) (d + 1), (r - i) = (d - i).factorial := by
  have hbi : ∏ r ∈ Finset.Ico (i + 1) (d + 1), (r - i) =
      ∏ k ∈ Finset.Ico 1 (d - i + 1), k := by
    refine Finset.prod_bij (fun r _ ↦ r - i) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨i + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hbi, Finset.prod_Ico_id_eq_factorial]

private lemma prod_abs_sub_range_erase {i d : ℕ} (hid : i ≤ d) :
    ∏ j ∈ (Finset.range (d + 1)).erase i, |(i : ℝ) - (j : ℝ)| =
      (i.factorial : ℝ) * ((d - i).factorial : ℝ) := by
  have hsplit : (Finset.range (d + 1)).erase i =
      Finset.range i ∪ Finset.Ico (i + 1) (d + 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.range i) (Finset.Ico (i + 1) (d + 1)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
  rw [hsplit, Finset.prod_union hdisj]
  have hl : ∏ j ∈ Finset.range i, |(i : ℝ) - (j : ℝ)| = (i.factorial : ℝ) := by
    have : ∀ j ∈ Finset.range i, |(i : ℝ) - (j : ℝ)| = ((i - j : ℕ) : ℝ) := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      have hlt_r : (j : ℝ) < (i : ℝ) := by exact_mod_cast hj
      rw [abs_of_pos (sub_pos.mpr hlt_r), Nat.cast_sub hj.le]
    rw [Finset.prod_congr rfl this, ← Nat.cast_prod]
    congr 1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · have hmem0 : 0 ∈ Finset.Ico 0 i := Finset.mem_Ico.mpr ⟨le_rfl, hi0⟩
      rw [← Nat.Ico_zero_eq_range,
        ← Finset.mul_prod_erase (Finset.Ico 0 i) (fun j ↦ i - j) hmem0]
      have hsub : (Finset.Ico 0 i).erase 0 = Finset.Ico 1 i := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [hsub, prod_Ico_rev_sub, Nat.sub_zero]
      exact Nat.mul_factorial_pred hi0.ne'
  have hr : ∏ j ∈ Finset.Ico (i + 1) (d + 1), |(i : ℝ) - (j : ℝ)| =
      ((d - i).factorial : ℝ) := by
    have : ∀ j ∈ Finset.Ico (i + 1) (d + 1), |(i : ℝ) - (j : ℝ)| = ((j - i : ℕ) : ℝ) := by
      intro j hj; rw [Finset.mem_Ico] at hj
      have hlt_r : (i : ℝ) < (j : ℝ) := by exact_mod_cast hj.1
      rw [abs_of_neg (sub_neg.mpr hlt_r), Nat.cast_sub (by omega : i ≤ j)]
      ring
    rw [Finset.prod_congr rfl this, ← Nat.cast_prod, prod_Ico_sub_eq_factorial hid]
  rw [hl, hr]

private lemma prod_sq_div_abs_sq_sub_sq_le {i d : ℕ} (hi1 : 1 ≤ i) (hid : i ≤ d) :
    ∏ r ∈ (Finset.Ico 1 (d + 1)).erase i, ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) ≤ 2 := by
  have hsplit : (Finset.Ico 1 (d + 1)).erase i =
      Finset.Ico 1 i ∪ Finset.Ico (i + 1) (d + 1) := by
    ext r
    simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ico 1 i) (Finset.Ico (i + 1) (d + 1)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rw [Finset.mem_Ico] at hr1 hr2
    omega
  rw [hsplit, Finset.prod_union hdisj, Finset.prod_div_distrib, Finset.prod_div_distrib]
  have hnum_left : ∏ r ∈ Finset.Ico 1 i, (r : ℝ) ^ 2 = ((i - 1).factorial : ℝ) ^ 2 := by
    rw [Finset.prod_pow, ← Nat.cast_prod]
    have hi_eq : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hi_eq, Finset.prod_Ico_id_eq_factorial]
  have hnum_right : ∏ r ∈ Finset.Ico (i + 1) (d + 1), (r : ℝ) ^ 2 =
      ((d.factorial : ℝ) / (i.factorial : ℝ)) ^ 2 := by
    rw [Finset.prod_pow, ← Nat.cast_prod]
    congr 1
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), mul_comm, ← Nat.cast_mul]
    congr 1
    rw [← Finset.prod_Ico_id_eq_factorial i,
      Finset.prod_Ico_consecutive (fun x ↦ x) (by omega : 1 ≤ i + 1) (by omega : i + 1 ≤ d + 1),
      Finset.prod_Ico_id_eq_factorial]
  have hden_left : ∏ r ∈ Finset.Ico 1 i, |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| =
      (((i - 1).factorial : ℝ) * ((2 * i - 1).factorial : ℝ)) / (i.factorial : ℝ) := by
    have hpos : ∀ r ∈ Finset.Ico 1 i, |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| =
        ((i - r : ℕ) : ℝ) * ((i + r : ℕ) : ℝ) := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      have hri : (r : ℝ) < i := by exact_mod_cast hr.2
      rw [abs_of_pos (by nlinarith), Nat.cast_sub hr.2.le, Nat.cast_add]
      ring
    rw [Finset.prod_congr rfl hpos, Finset.prod_mul_distrib]
    have hp1 : ∏ r ∈ Finset.Ico 1 i, ((i - r : ℕ) : ℝ) = ((i - 1).factorial : ℝ) := by
      rw [← Nat.cast_prod, prod_Ico_rev_sub]
    have hp2 : ∏ r ∈ Finset.Ico 1 i, ((i + r : ℕ) : ℝ) =
        ((2 * i - 1).factorial : ℝ) / (i.factorial : ℝ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), ← Nat.cast_prod,
        ← Nat.cast_mul]
      congr 1
      have hbi : ∏ r ∈ Finset.Ico 1 i, (i + r) = ∏ x ∈ Finset.Ico (i + 1) (2 * i), x := by
        refine Finset.prod_bij (fun r _ ↦ i + r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
        · intro _ _ _ _ h; omega
        · intro x hx; rw [Finset.mem_Ico] at hx
          exact ⟨x - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbi, mul_comm, ← Finset.prod_Ico_id_eq_factorial i,
        Finset.prod_Ico_consecutive (fun x ↦ x) (by omega) (by omega)]
      have h2i : 2 * i = (2 * i - 1) + 1 := by omega
      conv_lhs => rw [h2i, Finset.prod_Ico_id_eq_factorial]
    rw [hp1, hp2, mul_div_assoc]
  have hden_right : ∏ r ∈ Finset.Ico (i + 1) (d + 1), |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| =
      (((d - i).factorial : ℝ) * ((d + i).factorial : ℝ)) / ((2 * i).factorial : ℝ) := by
    have hpos : ∀ r ∈ Finset.Ico (i + 1) (d + 1), |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| =
        ((r - i : ℕ) : ℝ) * ((r + i : ℕ) : ℝ) := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      have hir : (i : ℝ) < r := by exact_mod_cast hr.1
      rw [abs_of_neg (by nlinarith), Nat.cast_sub (by omega : i ≤ r), Nat.cast_add]
      ring
    rw [Finset.prod_congr rfl hpos, Finset.prod_mul_distrib]
    have hp1 : ∏ r ∈ Finset.Ico (i + 1) (d + 1), ((r - i : ℕ) : ℝ) =
        ((d - i).factorial : ℝ) := by
      rw [← Nat.cast_prod, prod_Ico_sub_eq_factorial hid]
    have hp2 : ∏ r ∈ Finset.Ico (i + 1) (d + 1), ((r + i : ℕ) : ℝ) =
        ((d + i).factorial : ℝ) / ((2 * i).factorial : ℝ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), ← Nat.cast_prod,
        ← Nat.cast_mul]
      congr 1
      have hbi : ∏ r ∈ Finset.Ico (i + 1) (d + 1), (r + i) =
          ∏ x ∈ Finset.Ico (2 * i + 1) (d + i + 1), x := by
        refine Finset.prod_bij (fun r _ ↦ r + i) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
        · intro _ _ _ _ h; omega
        · intro x hx; rw [Finset.mem_Ico] at hx
          exact ⟨x - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbi, mul_comm, ← Finset.prod_Ico_id_eq_factorial (2 * i),
        Finset.prod_Ico_consecutive (fun x ↦ x) (by omega) (by omega),
        Finset.prod_Ico_id_eq_factorial]
    rw [hp1, hp2, mul_div_assoc]
  rw [hnum_left, hnum_right, hden_left, hden_right]
  have hf1 : ((i - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((2 * i - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf5 : ((d - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf6 : ((d + i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2i : ((2 * i).factorial : ℝ) = 2 * (i : ℝ) * ((2 * i - 1).factorial : ℝ) := by
    have : 2 * i = (2 * i - 1) + 1 := by omega
    rw [this, Nat.factorial_succ]
    push_cast
    have : ((2 * i - 1 : ℕ) : ℝ) + 1 = 2 * (i : ℝ) := by
      exact_mod_cast (by omega : 2 * i - 1 + 1 = 2 * i)
    rw [this]
  have hi_fac : (i.factorial : ℝ) = (i : ℝ) * ((i - 1).factorial : ℝ) := by
    have : i = (i - 1) + 1 := by omega
    rw [this, Nat.factorial_succ]
    push_cast
    have : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast (by omega : i - 1 + 1 = i)
    rw [this]
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_eq : (((i - 1).factorial : ℝ) ^ 2 /
      (((i - 1).factorial : ℝ) * ((2 * i - 1).factorial : ℝ) / (i.factorial : ℝ))) *
      (((d.factorial : ℝ) / (i.factorial : ℝ)) ^ 2 /
        (((d - i).factorial : ℝ) * ((d + i).factorial : ℝ) / ((2 * i).factorial : ℝ))) =
      2 * ((d.factorial : ℝ) ^ 2 / (((d - i).factorial : ℝ) * ((d + i).factorial : ℝ))) := by
    rw [h2i, hi_fac]
    field_simp [hf1, hf3, hf5, hf6, hi_ne]
  rw [h_eq]
  have hle : (d.factorial : ℝ) ^ 2 ≤ ((d - i).factorial : ℝ) * ((d + i).factorial : ℝ) := by
    exact_mod_cast factorial_sq_le_factorial_mul_factorial hid
  have hdiv : (d.factorial : ℝ) ^ 2 / (((d - i).factorial : ℝ) * ((d + i).factorial : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hle
  linarith

/-! ### Zero-Drift Coppersmith–Rivlin Bound -/

private lemma cr_x0_le_S0 {p : ℝ[X]} {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d ≤ k)
    (hp : p.natDegree ≤ d) (hbound : ∀ i : ℕ, i ≤ k → |p.eval (i : ℝ)| ≤ 1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) ((k : ℝ) / 2))
    (hmax : ∀ x ∈ Icc (0 : ℝ) (k : ℝ), |p.eval x| ≤ |p.eval x₀|)
    (hM2 : 2 < |p.eval x₀|) :
    x₀ ≤ ((9 * d ^ 2 / k + 1 : ℕ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set S₀ : ℕ := 9 * d ^ 2 / k + 1
  by_contra hgt
  push Not at hgt
  let i₀ : ℕ := Nat.floor x₀
  have hi₀_le : (i₀ : ℝ) ≤ x₀ := Nat.floor_le hx₀.1
  have hx₀_lt : x₀ - (i₀ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one x₀]
  have hi₀_k : i₀ ≤ k := by
    have : (i₀ : ℝ) ≤ (k : ℝ) := hi₀_le.trans (hx₀.2.trans (by linarith [hx₀.1]))
    exact_mod_cast this
  have hi₀_S₀ : S₀ ≤ i₀ := Nat.le_floor hgt.le
  have hi₀_gt : 8 * (d : ℝ) ^ 2 / (k : ℝ) < (i₀ : ℝ) := by
    have hdiv : 8 * (d : ℝ) ^ 2 < (k : ℝ) * (S₀ : ℝ) := by
      have hnat : 9 * d ^ 2 < k * S₀ := by
        dsimp only [S₀]
        have := Nat.lt_div_mul_add (a := 9 * d ^ 2) (by omega : 0 < k)
        nlinarith
      have h1 : (9 : ℝ) * (d : ℝ) ^ 2 < (k : ℝ) * (S₀ : ℝ) := by exact_mod_cast hnat
      nlinarith
    have hle' : (S₀ : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast hi₀_S₀
    rw [div_lt_iff₀ hk_pos]
    nlinarith
  have hderiv_le : ∀ t ∈ Icc (i₀ : ℝ) x₀, |p.derivative.eval t| ≤ |p.eval x₀| / 2 := by
    intro t ht
    have ht0 : 0 ≤ t := (Nat.cast_nonneg i₀).trans ht.1
    have ht_ge : 8 * (d : ℝ) ^ 2 / (k : ℝ) ≤ t := hi₀_gt.le.trans ht.1
    have ht_le : t ≤ (k : ℝ) / 2 := ht.2.trans hx₀.2
    have htk_ge : 4 * (d : ℝ) ^ 2 ≤ t * ((k : ℝ) - t) := by
      have h1 : (k : ℝ) / 2 ≤ (k : ℝ) - t := by linarith
      calc 4 * (d : ℝ) ^ 2 = (8 * (d : ℝ) ^ 2 / (k : ℝ)) * ((k : ℝ) / 2) := by
            field_simp [hk_pos.ne']; ring
        _ ≤ t * ((k : ℝ) - t) := mul_le_mul ht_ge h1 (by positivity) ht0
    let a : ℝ := (k : ℝ) / 2
    let q : ℝ[X] := p.comp (C a * (1 + X))
    have hq_deg : q.natDegree ≤ d := by
      calc q.natDegree ≤ p.natDegree * (C a * (1 + X)).natDegree := natDegree_comp_le
        _ ≤ d * 1 := Nat.mul_le_mul hp ((natDegree_C_mul_le _ _).trans (by simp))
        _ = d := mul_one d
    have hq_bound : ∀ u ∈ Icc (-1 : ℝ) 1, |q.eval u| ≤ |p.eval x₀| := by
      intro u hu
      have hval : a * (1 + u) ∈ Icc (0 : ℝ) (k : ℝ) := ⟨by
        have ha0 : 0 ≤ a := by positivity
        have hu0 : 0 ≤ 1 + u := by linarith [hu.1]
        exact mul_nonneg ha0 hu0, by
        dsimp only [a]
        have hu2 : 1 + u ≤ 2 := by linarith [hu.2]
        nlinarith [hk_pos]⟩
      simpa [q, eval_comp] using hmax (a * (1 + u)) hval
    let u : ℝ := 2 * t / (k : ℝ) - 1
    have hu_mem : u ∈ Icc (-1 : ℝ) 1 := ⟨by
      dsimp only [u]; rw [le_sub_iff_add_le]
      have h2t : 0 ≤ 2 * t / (k : ℝ) := div_nonneg (mul_nonneg (by norm_num) ht0) hk_pos.le
      linarith, by
      dsimp only [u]
      have : 2 * t / (k : ℝ) ≤ 2 := by rw [div_le_iff₀ hk_pos]; linarith
      linarith⟩
    have hbern := Polynomial.sqrt_mul_abs_eval_derivative_le hq_deg hq_bound hu_mem
    have hsqrt_eq : Real.sqrt (1 - u ^ 2) = 2 / (k : ℝ) * Real.sqrt (t * ((k : ℝ) - t)) := by
      have h1u : 1 - u ^ 2 = (2 / (k : ℝ)) ^ 2 * (t * ((k : ℝ) - t)) := by
        dsimp only [u]; field_simp [hk_pos.ne']; ring
      rw [h1u, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hqderiv : q.derivative.eval u = a * p.derivative.eval t := by
      have hcomp : q.derivative =
          (C a * (1 + X)).derivative * (p.derivative.comp (C a * (1 + X))) :=
        derivative_comp p (C a * (1 + X))
      have hlin : (C a * (1 + X)).derivative = C a := by
        rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_add, derivative_one,
          derivative_X, zero_add, mul_one]
      have heval : (C a * (1 + X)).eval u = t := by
        simp only [eval_mul, eval_C, eval_add, eval_one, eval_X]
        dsimp only [a, u]; field_simp [hk_pos.ne']; ring
      rw [hcomp, hlin, eval_mul, eval_comp, eval_C, heval]
    rw [hsqrt_eq, hqderiv, abs_mul, abs_of_pos (by positivity : 0 < a)] at hbern
    have hcancel : (2 / (k : ℝ) * Real.sqrt (t * ((k : ℝ) - t))) * (a * |p.derivative.eval t|) =
        Real.sqrt (t * ((k : ℝ) - t)) * |p.derivative.eval t| := by
      dsimp only [a]; field_simp [hk_pos.ne']
    rw [hcancel] at hbern
    have hsqrt_ge : 2 * (d : ℝ) ≤ Real.sqrt (t * ((k : ℝ) - t)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (d : ℝ))]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hmul_le : (d : ℝ) * (2 * |p.derivative.eval t|) ≤ (d : ℝ) * |p.eval x₀| := by
      have h1 := (mul_le_mul_of_nonneg_right hsqrt_ge (abs_nonneg _)).trans hbern
      linarith
    have hdiv_d := le_of_mul_le_mul_left hmul_le hd_pos
    linarith
  have hlt_ix : (i₀ : ℝ) < x₀ := by
    rcases eq_or_lt_of_le hi₀_le with h | h
    · exfalso
      have hp1 : |p.eval x₀| ≤ 1 := h ▸ hbound i₀ hi₀_k
      linarith
    · exact h
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ p.eval t)
    (fun t ↦ p.derivative.eval t) hlt_ix (fun t _ ↦ p.continuous.continuousAt.continuousWithinAt)
    (fun t _ ↦ p.hasDerivAt t)
  have hslope_le : |p.eval x₀ - p.eval (i₀ : ℝ)| ≤ |p.eval x₀| / 2 := by
    have hdiff : p.eval x₀ - p.eval (i₀ : ℝ) = p.derivative.eval ξ * (x₀ - (i₀ : ℝ)) := by
      rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt_ix.ne')]
    rw [hdiff, abs_mul, abs_of_pos (sub_pos.mpr hlt_ix)]
    have hd_ξ := hderiv_le ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
    calc |p.derivative.eval ξ| * (x₀ - (i₀ : ℝ))
        ≤ (|p.eval x₀| / 2) * 1 :=
          mul_le_mul hd_ξ hx₀_lt.le (sub_pos.mpr hlt_ix).le (by positivity)
      _ = |p.eval x₀| / 2 := mul_one _
  have hi₀_b := hbound i₀ hi₀_k
  have htri : |p.eval x₀| ≤ |p.eval x₀ - p.eval (i₀ : ℝ)| + |p.eval (i₀ : ℝ)| := by
    simpa using abs_add_le (p.eval x₀ - p.eval (i₀ : ℝ)) (p.eval (i₀ : ℝ))
  linarith

private lemma cr_case_S0_le_d {p : ℝ[X]} {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d ≤ k)
    (hp : p.natDegree ≤ d) (hbound : ∀ i : ℕ, i ≤ k → |p.eval (i : ℝ)| ≤ 1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) ((k : ℝ) / 2))
    (hx₀_S₀ : x₀ ≤ ((9 * d ^ 2 / k + 1 : ℕ) : ℝ))
    (hS₀_d : 9 * d ^ 2 / k + 1 ≤ d) (hd_le : d ≤ 2 * (9 * d ^ 2 / k + 1)) :
    |p.eval x₀| ≤ Real.exp (45 * (d : ℝ) ^ 2 / (k : ℝ) + 8) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hsum_le : |p.eval x₀| ≤ Real.exp (2 * (d : ℝ)) := by
    have hinj : Set.InjOn (fun i : ℕ ↦ (i : ℝ)) (Finset.range (d + 1)) := by
      intro a _ b _ hab; dsimp only at hab; exact_mod_cast hab
    have hdeg : p.degree < #(Finset.range (d + 1)) := by
      rw [Finset.card_range]
      exact (degree_le_natDegree.trans (Nat.cast_le.mpr hp)).trans_lt (Nat.cast_lt.mpr (by omega))
    rw [Lagrange.eval_eq_sum_eval_basis_mul_eval hinj hdeg x₀]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (d + 1),
        |(Lagrange.basis (Finset.range (d + 1)) Nat.cast i).eval x₀ * p.eval (i : ℝ)| ≤
          (d.choose i : ℝ) * Real.exp (d : ℝ) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hid : i ≤ d := by omega
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hbound i (by omega))).trans ?_
      rw [Lagrange.eval_basis, abs_prod]
      have hnum : ∏ j ∈ (Finset.range (d + 1)).erase i, |x₀ - (j : ℝ)| ≤ (d : ℝ) ^ d := by
        have hx₀_d : x₀ ≤ (d : ℝ) := hx₀_S₀.trans (by exact_mod_cast hS₀_d)
        have h1 : ∏ j ∈ (Finset.range (d + 1)).erase i, |x₀ - (j : ℝ)| ≤
            ∏ _j ∈ (Finset.range (d + 1)).erase i, (d : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_range] at hj
          have hj_d : (j : ℝ) ≤ d := by exact_mod_cast (by omega : j ≤ d)
          rw [abs_le]
          constructor <;> linarith [hx₀.1]
        refine h1.trans ?_
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
          Finset.card_range]
        simp
      simp_rw [abs_div]
      rw [Finset.prod_div_distrib, prod_abs_sub_range_erase hid]
      have hden_pos : (0 : ℝ) < (i.factorial : ℝ) * ((d - i).factorial : ℝ) := by positivity
      refine (div_le_div_of_nonneg_right hnum hden_pos.le).trans ?_
      have hch : (d.factorial : ℝ) =
          (d.choose i : ℝ) * ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) := by
        have hnat := (Nat.choose_mul_factorial_mul_factorial hid).symm
        rw [mul_assoc] at hnat
        exact_mod_cast hnat
      have hpow_fac : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) :=
        Real.pow_div_factorial_le_exp (d : ℝ) hd_pos.le d
      have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hch_ne : (d.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hid).ne'
      calc (d : ℝ) ^ d / ((i.factorial : ℝ) * ((d - i).factorial : ℝ))
          = (d.choose i : ℝ) * ((d : ℝ) ^ d / (d.factorial : ℝ)) := by
            rw [hch]; field_simp [hden_pos.ne', hfac_ne, hch_ne]
        _ ≤ (d.choose i : ℝ) * Real.exp (d : ℝ) := by gcongr
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hbin : ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) = (2 : ℝ) ^ d := by
      exact_mod_cast Nat.sum_range_choose d
    rw [hbin]
    have h2e : (2 : ℝ) ^ d ≤ Real.exp (d : ℝ) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ d ≤ (Real.exp 1) ^ d := pow_le_pow_left₀ (by norm_num) h2 d
        _ = Real.exp ((d : ℝ) * 1) := (Real.exp_nat_mul 1 d).symm
        _ = Real.exp (d : ℝ) := by ring_nf
    calc (2 : ℝ) ^ d * Real.exp (d : ℝ) ≤ Real.exp (d : ℝ) * Real.exp (d : ℝ) := by gcongr
      _ = Real.exp (2 * (d : ℝ)) := by rw [← Real.exp_add]; ring_nf
  refine hsum_le.trans (Real.exp_le_exp.mpr ?_)
  have hmul_div : 4 * (9 * d ^ 2 / k) ≤ 36 * d ^ 2 / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k)]
    have h1 := Nat.div_mul_le_self (9 * d ^ 2) k
    nlinarith
  have hnat : 2 * d ≤ 45 * d ^ 2 / k + 8 := by
    have hdiv_le : 36 * d ^ 2 / k ≤ 45 * d ^ 2 / k := Nat.div_le_div_right (by nlinarith)
    omega
  have hreal : (2 * (d : ℝ)) ≤ ((45 * d ^ 2 / k : ℕ) : ℝ) + 8 := by exact_mod_cast hnat
  have hdiv_r : ((45 * d ^ 2 / k : ℕ) : ℝ) ≤ 45 * (d : ℝ) ^ 2 / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast Nat.div_mul_le_self (45 * d ^ 2) k
  linarith

private lemma cr_case_d_lt_S0 {p : ℝ[X]} {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d ≤ k)
    (hp : p.natDegree ≤ d) (hbound : ∀ i : ℕ, i ≤ k → |p.eval (i : ℝ)| ≤ 1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) ((k : ℝ) / 2))
    (hd_lt : d < 9 * d ^ 2 / k + 1) :
    |p.eval x₀| ≤ Real.exp (45 * (d : ℝ) ^ 2 / (k : ℝ) + 8) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hk_le_9d : k ≤ 9 * d := by
    have h1 : d ≤ 9 * d ^ 2 / k := by omega
    have h2 : d * k ≤ 9 * d ^ 2 := by
      calc d * k ≤ (9 * d ^ 2 / k) * k := Nat.mul_le_mul_right k h1
        _ ≤ 9 * d ^ 2 := Nat.div_mul_le_self _ _
    nlinarith
  have hk_real : (k : ℝ) ≤ 9 * (d : ℝ) := by exact_mod_cast hk_le_9d
  have hsum_le : |p.eval x₀| ≤ Real.exp (3 * (d : ℝ)) := by
    have hinj : Set.InjOn (fun i : ℕ ↦ ((2 * i : ℕ) : ℝ)) (Finset.range (d + 1)) := by
      intro a _ b _ hab; dsimp only at hab
      have : 2 * a = 2 * b := by exact_mod_cast hab
      omega
    have hdeg : p.degree < #(Finset.range (d + 1)) := by
      rw [Finset.card_range]
      exact (degree_le_natDegree.trans (Nat.cast_le.mpr hp)).trans_lt (Nat.cast_lt.mpr (by omega))
    rw [Lagrange.eval_eq_sum_eval_basis_mul_eval hinj hdeg x₀]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (d + 1),
        |(Lagrange.basis (Finset.range (d + 1)) (fun r ↦ ((2 * r : ℕ) : ℝ)) i).eval x₀ *
            p.eval ((2 * i : ℕ) : ℝ)| ≤
          (d.choose i : ℝ) * ((9 / 4 : ℝ) * Real.exp 1) ^ d := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hid : i ≤ d := by omega
      rw [abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) (hbound (2 * i) (by omega))).trans ?_
      rw [Lagrange.eval_basis, abs_prod]
      have hnum : ∏ j ∈ (Finset.range (d + 1)).erase i, |x₀ - ((2 * j : ℕ) : ℝ)| ≤
          ((9 / 2 : ℝ) * (d : ℝ)) ^ d := by
        have h1 : ∏ j ∈ (Finset.range (d + 1)).erase i, |x₀ - ((2 * j : ℕ) : ℝ)| ≤
            ∏ _j ∈ (Finset.range (d + 1)).erase i, (9 / 2 : ℝ) * (d : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ?_
          rw [Finset.mem_erase, Finset.mem_range] at hj
          have hj_le : ((2 * j : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
            exact_mod_cast (by omega : 2 * j ≤ 2 * d)
          have hx₀_le : x₀ ≤ 9 / 2 * (d : ℝ) := by linarith [hx₀.2]
          rw [abs_le]
          constructor <;> linarith [hx₀.1]
        refine h1.trans ?_
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
          Finset.card_range]
        simp
      have hden : ∏ j ∈ (Finset.range (d + 1)).erase i,
          |((2 * i : ℕ) : ℝ) - ((2 * j : ℕ) : ℝ)| =
          (2 : ℝ) ^ d * ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) := by
        have heq_abs : ∀ j ∈ (Finset.range (d + 1)).erase i,
            |((2 * i : ℕ) : ℝ) - ((2 * j : ℕ) : ℝ)| = (2 : ℝ) * |(i : ℝ) - (j : ℝ)| := by
          intro j _
          push_cast
          rw [show (2 : ℝ) * (i : ℝ) - 2 * (j : ℝ) = 2 * ((i : ℝ) - (j : ℝ)) by ring, abs_mul,
            abs_of_pos (by norm_num)]
        rw [Finset.prod_congr rfl heq_abs, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range,
          Nat.add_sub_cancel, prod_abs_sub_range_erase hid]
      simp_rw [abs_div]
      rw [Finset.prod_div_distrib, hden]
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ d * ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) := by
        positivity
      refine (div_le_div_of_nonneg_right hnum hden_pos.le).trans ?_
      have hch : (d.factorial : ℝ) =
          (d.choose i : ℝ) * ((i.factorial : ℝ) * ((d - i).factorial : ℝ)) := by
        have hnat := (Nat.choose_mul_factorial_mul_factorial hid).symm
        rw [mul_assoc] at hnat
        exact_mod_cast hnat
      have hpow_fac : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp (d : ℝ) :=
        Real.pow_div_factorial_le_exp (d : ℝ) hd_pos.le d
      have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      have hch_ne : (d.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hid).ne'
      have h2ne : (2 : ℝ) ^ d ≠ 0 := by positivity
      calc ((9 / 2 : ℝ) * (d : ℝ)) ^ d /
              ((2 : ℝ) ^ d * ((i.factorial : ℝ) * ((d - i).factorial : ℝ)))
          = (d.choose i : ℝ) * ((9 / 4 : ℝ) ^ d * ((d : ℝ) ^ d / (d.factorial : ℝ))) := by
            rw [hch, mul_pow]; field_simp [hden_pos.ne', hfac_ne, hch_ne, h2ne]
            rw [← mul_pow]; norm_num
        _ ≤ (d.choose i : ℝ) * ((9 / 4 : ℝ) ^ d * Real.exp (d : ℝ)) := by gcongr
        _ = (d.choose i : ℝ) * ((9 / 4 : ℝ) * Real.exp 1) ^ d := by
            rw [mul_pow, ← Real.exp_nat_mul, mul_one]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hbin : ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) = (2 : ℝ) ^ d := by
      exact_mod_cast Nat.sum_range_choose d
    rw [hbin, ← mul_pow]
    have hbase : (2 : ℝ) * ((9 / 4 : ℝ) * Real.exp 1) ≤ Real.exp 3 := by
      have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have hs := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
          Nat.factorial_one, Nat.factorial_two] at hs
        norm_num at hs; linarith
      have hsq : (9 / 2 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
      calc (2 : ℝ) * ((9 / 4 : ℝ) * Real.exp 1) = (9 / 2 : ℝ) * Real.exp 1 := by ring
        _ ≤ (Real.exp 1) ^ 2 * Real.exp 1 := by gcongr
        _ = (Real.exp 1) ^ 3 := by ring
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    calc ((2 : ℝ) * ((9 / 4 : ℝ) * Real.exp 1)) ^ d ≤ (Real.exp 3) ^ d :=
          pow_le_pow_left₀ (by positivity) hbase d
      _ = Real.exp (3 * (d : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  refine hsum_le.trans (Real.exp_le_exp.mpr ?_)
  have h3d : 3 * (d : ℝ) ≤ 5 * (d : ℝ) := by linarith
  have h5d : 5 * (d : ℝ) ≤ 45 * (d : ℝ) ^ 2 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; nlinarith
  linarith

private lemma cr_part1_bound {k d s : ℕ} (hk_pos : 0 < (k : ℝ)) (hd_pos : 0 < (d : ℝ))
    (hs_gt_18 : 18 * (d : ℝ) ^ 2 / (k : ℝ) < (s : ℝ))
    (hs_real : (s : ℝ) ≤ 18 * (d : ℝ) ^ 2 / (k : ℝ) + 2)
    (hs_ge_2 : 2 ≤ s) (hs_lt_d : s < d)
    {y : ℕ → ℕ} (hy_def : ∀ r, y r = if r ≤ s then r else k * r ^ 2 / d ^ 2)
    (hy_mono : StrictMonoOn y (Set.Iic d)) (hy_le_k : ∀ r ≤ d, y r ≤ k)
    (hy_gt_half : ∀ r : ℕ, s < r → (k : ℝ) * (r : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) ≤ (y r : ℝ))
    {p : ℝ[X]} (hbound : ∀ i : ℕ, i ≤ k → |p.eval (i : ℝ)| ≤ 1)
    {x₀ : ℝ} (hx₀_nn : 0 ≤ x₀) (hx₀_half_s : x₀ ≤ (s : ℝ) / 2) :
    |∑ i ∈ Finset.range (s + 1),
      (Lagrange.basis (Finset.range (d + 1)) (fun r ↦ (y r : ℝ)) i).eval x₀ *
        p.eval (y i : ℝ)| ≤ Real.exp (40 * (d : ℝ) ^ 2 / (k : ℝ) + 4) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm1 : ∀ i ∈ Finset.range (s + 1),
      |(Lagrange.basis (Finset.range (d + 1)) (fun r ↦ (y r : ℝ)) i).eval x₀ *
          p.eval (y i : ℝ)| ≤
        (s.choose i : ℝ) * Real.exp (s : ℝ) * Real.exp (4 * (d : ℝ) ^ 2 / (k : ℝ)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have his : i ≤ s := by omega
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hbound (y i) (hy_le_k i (by omega)))).trans ?_
    rw [Lagrange.eval_basis, abs_prod]
    have hsplit_er : (Finset.range (d + 1)).erase i =
        (Finset.range (s + 1)).erase i ∪ Finset.Ico (s + 1) (d + 1) := by
      ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj_er : Disjoint ((Finset.range (s + 1)).erase i) (Finset.Ico (s + 1) (d + 1)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      rw [Finset.mem_erase, Finset.mem_range] at hr1; rw [Finset.mem_Ico] at hr2; omega
    rw [hsplit_er, Finset.prod_union hdisj_er]
    have hpref : ∏ r ∈ (Finset.range (s + 1)).erase i,
        |(x₀ - (y r : ℝ)) / ((y i : ℝ) - (y r : ℝ))| ≤ (s.choose i : ℝ) * Real.exp (s : ℝ) := by
      simp_rw [abs_div, Finset.prod_div_distrib]
      have hy_i : (y i : ℝ) = (i : ℝ) := by simp [hy_def, his]
      have hnum : ∏ r ∈ (Finset.range (s + 1)).erase i, |x₀ - (y r : ℝ)| ≤ (s : ℝ) ^ s := by
        have h1 : ∏ r ∈ (Finset.range (s + 1)).erase i, |x₀ - (y r : ℝ)| ≤
            ∏ _r ∈ (Finset.range (s + 1)).erase i, (s : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r hr ↦ ?_
          rw [Finset.mem_erase, Finset.mem_range] at hr
          have hyr : (y r : ℝ) = (r : ℝ) := by simp [hy_def, show r ≤ s by omega]
          rw [hyr, abs_le]
          have hr_s : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : r ≤ s)
          constructor <;> linarith
        refine h1.trans ?_
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)),
          Finset.card_range]
        simp
      have hden : ∏ r ∈ (Finset.range (s + 1)).erase i, |(y i : ℝ) - (y r : ℝ)| =
          (i.factorial : ℝ) * ((s - i).factorial : ℝ) := by
        have hcongr : ∀ r ∈ (Finset.range (s + 1)).erase i,
            |(y i : ℝ) - (y r : ℝ)| = |(i : ℝ) - (r : ℝ)| := by
          intro r hr; rw [Finset.mem_erase, Finset.mem_range] at hr
          have hyr : (y r : ℝ) = (r : ℝ) := by simp [hy_def, show r ≤ s by omega]
          rw [hy_i, hyr]
        rw [Finset.prod_congr rfl hcongr, prod_abs_sub_range_erase his]
      rw [hden]
      have hden_pos : (0 : ℝ) < (i.factorial : ℝ) * ((s - i).factorial : ℝ) := by positivity
      refine (div_le_div_of_nonneg_right hnum hden_pos.le).trans ?_
      have hch : (s.factorial : ℝ) =
          (s.choose i : ℝ) * ((i.factorial : ℝ) * ((s - i).factorial : ℝ)) := by
        have hnat := (Nat.choose_mul_factorial_mul_factorial his).symm
        rw [mul_assoc] at hnat; exact_mod_cast hnat
      have hpow_fac : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp (s : ℝ) :=
        Real.pow_div_factorial_le_exp (s : ℝ) (by positivity) s
      have hfac_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hch_ne : (s.choose i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos his).ne'
      calc (s : ℝ) ^ s / ((i.factorial : ℝ) * ((s - i).factorial : ℝ))
          = (s.choose i : ℝ) * ((s : ℝ) ^ s / (s.factorial : ℝ)) := by
            rw [hch]; field_simp [hden_pos.ne', hfac_ne, hch_ne]
        _ ≤ (s.choose i : ℝ) * Real.exp (s : ℝ) := by gcongr
    have htail : ∏ r ∈ Finset.Ico (s + 1) (d + 1),
        |(x₀ - (y r : ℝ)) / ((y i : ℝ) - (y r : ℝ))| ≤ Real.exp (4 * (d : ℝ) ^ 2 / (k : ℝ)) := by
      have hle_inv : ∏ r ∈ Finset.Ico (s + 1) (d + 1),
          |(x₀ - (y r : ℝ)) / ((y i : ℝ) - (y r : ℝ))| ≤
          ∏ r ∈ Finset.Ico (s + 1) (d + 1),
            (1 - 2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (r : ℝ) ^ 2))⁻¹ := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r hr ↦ ?_
        rw [Finset.mem_Ico] at hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hyr_gt : (s : ℝ) < (y r : ℝ) := by
          have := hy_mono (by simp; omega) (by simp; omega) hr.1
          have hys : (y s : ℝ) = (s : ℝ) := by simp [hy_def]
          rw [← hys]; exact_mod_cast this
        have hyi_le : (y i : ℝ) ≤ (s : ℝ) := by simp [hy_def, his]
        have hpos_num : 0 < (y r : ℝ) - x₀ := by linarith
        have hpos_den : 0 < (y r : ℝ) - (y i : ℝ) := by linarith
        rw [abs_div, abs_of_neg (by linarith : x₀ - (y r : ℝ) < 0),
          abs_of_neg (by linarith : (y i : ℝ) - (y r : ℝ) < 0)]
        have h1 : (-(x₀ - (y r : ℝ))) / (-((y i : ℝ) - (y r : ℝ))) ≤
            (y r : ℝ) / ((y r : ℝ) - (s : ℝ)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
        have h2 : (y r : ℝ) / ((y r : ℝ) - (s : ℝ)) = (1 - (s : ℝ) / (y r : ℝ))⁻¹ := by
          have hyr0 : (y r : ℝ) ≠ 0 := by linarith
          have hlt1 : (s : ℝ) / (y r : ℝ) < 1 := (div_lt_one (by linarith)).mpr hyr_gt
          rw [inv_eq_one_div, eq_div_iff (by linarith)]
          field_simp [hyr0, show (y r : ℝ) - (s : ℝ) ≠ 0 by linarith]
        have hyr_half := hy_gt_half r hr.1
        have h3 : (s : ℝ) / (y r : ℝ) ≤ 2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (r : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          calc (s : ℝ) * ((k : ℝ) * (r : ℝ) ^ 2) =
                (2 * (s : ℝ) * (d : ℝ) ^ 2) * ((k : ℝ) * (r : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2)) := by
                  field_simp [hd_pos.ne']
            _ ≤ (2 * (s : ℝ) * (d : ℝ) ^ 2) * (y r : ℝ) := by gcongr
        have hrs' : (s : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
        have hks : 18 * (d : ℝ) ^ 2 < (k : ℝ) * (s : ℝ) := by
          rw [div_lt_iff₀ hk_pos] at hs_gt_18; linarith
        have hsr_sq : (s : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by nlinarith
        have hrsd : 18 * (d : ℝ) ^ 2 * (s : ℝ) < (k : ℝ) * (r : ℝ) ^ 2 := by nlinarith
        have h4 : 2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (r : ℝ) ^ 2) < 1 := by
          rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg (d : ℝ)]
        have h5 : (1 - (s : ℝ) / (y r : ℝ))⁻¹ ≤
            (1 - 2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (r : ℝ) ^ 2))⁻¹ := by
          rw [inv_eq_one_div, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by linarith) (by linarith)
        exact h1.trans (h2.symm ▸ h5)
      refine hle_inv.trans ?_
      have hexp_le := prod_inv_one_sub_le_exp (Finset.Ico (s + 1) (d + 1))
        (fun r ↦ 2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (r : ℝ) ^ 2))
        (fun _ _ ↦ by positivity)
        (fun r hr ↦ by
          rw [Finset.mem_Ico] at hr
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          have hrs' : (s : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
          have hks : 18 * (d : ℝ) ^ 2 < (k : ℝ) * (s : ℝ) := by
            rw [div_lt_iff₀ hk_pos] at hs_gt_18; linarith
          have hsr_sq : (s : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by nlinarith
          have hrsd : 18 * (d : ℝ) ^ 2 * (s : ℝ) < (k : ℝ) * (r : ℝ) ^ 2 := by nlinarith
          rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg (d : ℝ)])
      refine hexp_le.trans (Real.exp_le_exp.mpr ?_)
      have hfact : ∑ r ∈ Finset.Ico (s + 1) (d + 1),
          2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (r : ℝ) ^ 2) =
          (2 * (s : ℝ) * (d : ℝ) ^ 2 / (k : ℝ)) *
            ∑ r ∈ Finset.Ico (s + 1) (d + 1), (1 : ℝ) / (r : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hfact]
      have hinv_s := sum_inv_sq_Ico_le (d := d) (by omega : 1 ≤ s)
      have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      calc 2 * ((2 * (s : ℝ) * (d : ℝ) ^ 2 / (k : ℝ)) *
            ∑ r ∈ Finset.Ico (s + 1) (d + 1), (1 : ℝ) / (r : ℝ) ^ 2)
          ≤ 2 * ((2 * (s : ℝ) * (d : ℝ) ^ 2 / (k : ℝ)) * (1 / (s : ℝ))) := by gcongr
        _ = 4 * (d : ℝ) ^ 2 / (k : ℝ) := by field_simp [hs_ne, hk_pos.ne']; norm_num
    exact (mul_le_mul hpref htail (by positivity) (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum hterm1).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hbin : ∑ i ∈ Finset.range (s + 1), (s.choose i : ℝ) = (2 : ℝ) ^ s := by
    exact_mod_cast Nat.sum_range_choose s
  rw [hbin]
  have h2e : (2 : ℝ) ^ s ≤ Real.exp (s : ℝ) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ s ≤ (Real.exp 1) ^ s := pow_le_pow_left₀ (by norm_num) h2 s
      _ = Real.exp ((s : ℝ) * 1) := (Real.exp_nat_mul 1 s).symm
      _ = Real.exp (s : ℝ) := by ring_nf
  calc (2 : ℝ) ^ s * Real.exp (s : ℝ) * Real.exp (4 * (d : ℝ) ^ 2 / (k : ℝ))
      ≤ Real.exp (s : ℝ) * Real.exp (s : ℝ) * Real.exp (4 * (d : ℝ) ^ 2 / (k : ℝ)) := by gcongr
    _ = Real.exp (2 * (s : ℝ) + 4 * (d : ℝ) ^ 2 / (k : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (40 * (d : ℝ) ^ 2 / (k : ℝ) + 4) := by
        refine Real.exp_le_exp.mpr ?_
        calc 2 * (s : ℝ) + 4 * (d : ℝ) ^ 2 / (k : ℝ)
            ≤ 2 * (18 * (d : ℝ) ^ 2 / (k : ℝ) + 2) + 4 * (d : ℝ) ^ 2 / (k : ℝ) := by linarith
          _ = 40 * (d : ℝ) ^ 2 / (k : ℝ) + 4 := by ring

private lemma cr_part2_quad {k d s i : ℕ} (hk_pos : 0 < (k : ℝ)) (hd_pos : 0 < (d : ℝ))
    (hs_gt_18 : 18 * (d : ℝ) ^ 2 / (k : ℝ) < (s : ℝ)) (hs_ge_2 : 2 ≤ s) (hrs : s < i)
    (hid : i ≤ d) {y : ℕ → ℕ} (hy_def : ∀ r, y r = if r ≤ s then r else k * r ^ 2 / d ^ 2)
    (hy_mono : StrictMonoOn y (Set.Iic d))
    (hy_gt_half : ∀ r : ℕ, s < r → (k : ℝ) * (r : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) ≤ (y r : ℝ))
    {x₀ : ℝ} (hx₀_nn : 0 ≤ x₀) (hx₀_half_s : x₀ ≤ (s : ℝ) / 2) :
    ∏ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
        |(x₀ - (y r : ℝ)) / ((y i : ℝ) - (y r : ℝ))| ≤
      (∏ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
        ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|)) *
        Real.exp (6 * (d : ℝ) ^ 2 / (k : ℝ)) := by
  have hd_nat : 0 < d := by exact_mod_cast hd_pos
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hks18 : 18 * (d : ℝ) ^ 2 < (k : ℝ) * (s : ℝ) := by
    rw [div_lt_iff₀ hk_pos] at hs_gt_18; linarith
  have hdist_r : ∀ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
      2 * (s : ℝ) ≤ |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| := by
    intro r hr
    rw [Finset.mem_erase, Finset.mem_Ico] at hr
    rcases lt_or_gt_of_ne hr.1 with hlt | hgt
    · have h1 : 2 * s + r ^ 2 ≤ i ^ 2 := by
        have hsq : r ^ 2 + (i - r) * (i + r) = i ^ 2 := by zify [hlt.le]; ring
        have : 2 * s ≤ (i - r) * (i + r) := by
          nlinarith [show 1 ≤ i - r by omega, show 2 * s ≤ i + r by omega]
        omega
      have hri_r : (r : ℝ) ^ 2 < (i : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_lt_pow_left hlt two_ne_zero
      rw [abs_of_pos (sub_pos.mpr hri_r)]
      have h1r : (2 : ℝ) * (s : ℝ) + (r : ℝ) ^ 2 ≤ (i : ℝ) ^ 2 := by exact_mod_cast h1
      linarith
    · have h1 : 2 * s + i ^ 2 ≤ r ^ 2 := by
        have hsq : i ^ 2 + (r - i) * (r + i) = r ^ 2 := by zify [hgt.le]; ring
        have : 2 * s ≤ (r - i) * (r + i) := by
          nlinarith [show 1 ≤ r - i by omega, show 2 * s ≤ r + i by omega]
        omega
      have hir_r : (i : ℝ) ^ 2 < (r : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_lt_pow_left hgt two_ne_zero
      rw [abs_of_neg (sub_neg.mpr hir_r)]
      have h1r : (2 : ℝ) * (s : ℝ) + (i : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by exact_mod_cast h1
      linarith
  have hterm_q : ∀ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
      |(x₀ - (y r : ℝ)) / ((y i : ℝ) - (y r : ℝ))| ≤
        ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) *
          (1 - (d : ℝ) ^ 2 / ((k : ℝ) * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|))⁻¹ := by
    intro r hr
    have hr_mem := hr
    rw [Finset.mem_erase, Finset.mem_Ico] at hr
    have hrs' : s < r := hr.2.1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hri : r ≠ i := hr.1
    have hyr_gt0 : (s : ℝ) < (y r : ℝ) := by
      have hrs'' : (s : ℝ) < (r : ℝ) := by exact_mod_cast hrs'
      have hkr2 : 18 * (d : ℝ) ^ 2 < (k : ℝ) * (r : ℝ) := by nlinarith
      have hbig : (s : ℝ) < (k : ℝ) * (r : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) := by
        rw [lt_div_iff₀ (by positivity)]
        have hsr : (s : ℝ) * (2 * (d : ℝ) ^ 2) < (r : ℝ) * (18 * (d : ℝ) ^ 2) := by
          calc (s : ℝ) * (2 * (d : ℝ) ^ 2) < (r : ℝ) * (2 * (d : ℝ) ^ 2) := by gcongr
            _ ≤ (r : ℝ) * (18 * (d : ℝ) ^ 2) := by gcongr; norm_num
        have hrk : (r : ℝ) * (18 * (d : ℝ) ^ 2) < (r : ℝ) * ((k : ℝ) * (r : ℝ)) := by nlinarith
        linarith
      linarith [hy_gt_half r hrs']
    have hnum_r : |x₀ - (y r : ℝ)| ≤ (k : ℝ) * (r : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
      have hyr_le : (y r : ℝ) ≤ (k : ℝ) * (r : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
        simp only [hy_def, show ¬ r ≤ s by omega, ↓reduceIte]
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (k * r ^ 2) (d ^ 2)
      rw [abs_of_neg (by linarith)]; linarith
    have habs_diff : (k : ℝ) / (d : ℝ) ^ 2 * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| - 1 ≤
        |(y i : ℝ) - (y r : ℝ)| := by
      have hyi_ge1 : (k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 - 1 ≤ (y i : ℝ) := by
        simp only [hy_def, show ¬ i ≤ s by omega, ↓reduceIte]
        have hdiv := Nat.lt_div_mul_add (a := k * i ^ 2) (by positivity : 0 < d ^ 2)
        have hdiv_r : (k : ℝ) * (i : ℝ) ^ 2 <
            ((k * i ^ 2 / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 := by exact_mod_cast hdiv
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
      have hyr_ge1 : (k : ℝ) * (r : ℝ) ^ 2 / (d : ℝ) ^ 2 - 1 ≤ (y r : ℝ) := by
        simp only [hy_def, show ¬ r ≤ s by omega, ↓reduceIte]
        have hdiv := Nat.lt_div_mul_add (a := k * r ^ 2) (by positivity : 0 < d ^ 2)
        have hdiv_r : (k : ℝ) * (r : ℝ) ^ 2 <
            ((k * r ^ 2 / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 := by exact_mod_cast hdiv
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
      have hyi_le : (y i : ℝ) ≤ (k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
        simp only [hy_def, show ¬ i ≤ s by omega, ↓reduceIte]
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self _ _
      have hyr_le : (y r : ℝ) ≤ (k : ℝ) * (r : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
        simp only [hy_def, show ¬ r ≤ s by omega, ↓reduceIte]
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self _ _
      rcases lt_or_gt_of_ne hri with hlt | hgt
      · have hri_r : (r : ℝ) < (i : ℝ) := by exact_mod_cast hlt
        rw [abs_of_pos (by nlinarith : 0 < (i : ℝ) ^ 2 - (r : ℝ) ^ 2)]
        have hy_pos : (y r : ℝ) < (y i : ℝ) := by
          exact_mod_cast hy_mono (by simp; omega) (by simp; omega) hlt
        rw [abs_of_pos (by linarith : 0 < (y i : ℝ) - (y r : ℝ))]
        calc (k : ℝ) / (d : ℝ) ^ 2 * ((i : ℝ) ^ 2 - (r : ℝ) ^ 2) - 1
            = ((k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 - 1) -
              (k : ℝ) * (r : ℝ) ^ 2 / (d : ℝ) ^ 2 := by ring
          _ ≤ (y i : ℝ) - (y r : ℝ) := by linarith
      · have hir_r : (i : ℝ) < (r : ℝ) := by exact_mod_cast hgt
        rw [abs_of_neg (by nlinarith : (i : ℝ) ^ 2 - (r : ℝ) ^ 2 < 0)]
        have hy_neg : (y i : ℝ) < (y r : ℝ) := by
          exact_mod_cast hy_mono (by simp; omega) (by simp; omega) hgt
        rw [abs_of_neg (by linarith : (y i : ℝ) - (y r : ℝ) < 0)]
        calc (k : ℝ) / (d : ℝ) ^ 2 * (-((i : ℝ) ^ 2 - (r : ℝ) ^ 2)) - 1
            = ((k : ℝ) * (r : ℝ) ^ 2 / (d : ℝ) ^ 2 - 1) -
              (k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 := by ring
          _ ≤ (y r : ℝ) - (y i : ℝ) := by linarith
          _ = -((y i : ℝ) - (y r : ℝ)) := by ring
    have hir_ne : |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| ≠ 0 := by
      have hne : (i : ℝ) ^ 2 ≠ (r : ℝ) ^ 2 := fun heq ↦
        hri (by exact_mod_cast ((sq_eq_sq₀ hi_pos.le hr_pos.le).mp heq).symm)
      exact abs_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hdr := hdist_r r hr_mem
    have hpos_ir : 0 < |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| := by linarith
    have hk_diff : 36 * (d : ℝ) ^ 2 < (k : ℝ) * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| := by nlinarith
    have hden_pos : 0 < (k : ℝ) / (d : ℝ) ^ 2 * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| - 1 := by
      rw [sub_pos, div_mul_eq_mul_div, one_lt_div (by positivity)]
      nlinarith [sq_nonneg (d : ℝ)]
    have heq_den : (k : ℝ) / (d : ℝ) ^ 2 * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| - 1 =
        ((k : ℝ) / (d : ℝ) ^ 2 * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) *
          (1 - (d : ℝ) ^ 2 / ((k : ℝ) * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|)) := by
      rw [mul_sub, mul_one]
      congr 1
      field_simp [hd_pos.ne', hk_pos.ne', hir_ne]
    have hsub_ne : 1 - (d : ℝ) ^ 2 / ((k : ℝ) * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) ≠ 0 := by
      have hlt1 : (d : ℝ) ^ 2 / ((k : ℝ) * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) < 1 := by
        rw [div_lt_one (by positivity)]
        nlinarith [sq_nonneg (d : ℝ)]
      linarith
    rw [abs_div]
    calc |x₀ - (y r : ℝ)| / |(y i : ℝ) - (y r : ℝ)|
        ≤ ((k : ℝ) * (r : ℝ) ^ 2 / (d : ℝ) ^ 2) /
            ((k : ℝ) / (d : ℝ) ^ 2 * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| - 1) :=
          div_le_div₀ (by positivity) hnum_r hden_pos habs_diff
      _ = ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) *
            (1 - (d : ℝ) ^ 2 / ((k : ℝ) * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|))⁻¹ := by
          rw [heq_den]
          field_simp [hd_pos.ne', hk_pos.ne', hir_ne, hsub_ne]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm_q).trans ?_
  rw [Finset.prod_mul_distrib]
  gcongr
  have hexp := prod_inv_one_sub_le_exp ((Finset.Ico (s + 1) (d + 1)).erase i)
    (fun r ↦ (d : ℝ) ^ 2 / ((k : ℝ) * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|))
    (fun _ _ ↦ by positivity)
    (fun r hr ↦ by
      have hdr := hdist_r r hr
      have hpos_ir : 0 < |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| := by linarith
      have hk_diff : 36 * (d : ℝ) ^ 2 < (k : ℝ) * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (d : ℝ)])
  refine hexp.trans (Real.exp_le_exp.mpr ?_)
  have hsum_eq : ∑ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
      (d : ℝ) ^ 2 / ((k : ℝ) * |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) =
      ((d : ℝ) ^ 2 / (k : ℝ)) * ∑ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
        1 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)| := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_eq]
  have hsum3 := sum_inv_abs_sq_sub_sq_le hrs hid
  calc 2 * ((d : ℝ) ^ 2 / (k : ℝ) * ∑ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
        1 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|)
      ≤ 2 * ((d : ℝ) ^ 2 / (k : ℝ) * 3) := by gcongr
    _ = 6 * (d : ℝ) ^ 2 / (k : ℝ) := by ring

private lemma cr_part2_term_bound {k d s i : ℕ} (hk_pos : 0 < (k : ℝ)) (hd_pos : 0 < (d : ℝ))
    (hs_gt_18 : 18 * (d : ℝ) ^ 2 / (k : ℝ) < (s : ℝ)) (hs_ge_2 : 2 ≤ s) (hrs : s < i)
    (hid : i ≤ d) {y : ℕ → ℕ} (hy_def : ∀ r, y r = if r ≤ s then r else k * r ^ 2 / d ^ 2)
    (hy_mono : StrictMonoOn y (Set.Iic d)) (hy_le_k : ∀ r ≤ d, y r ≤ k)
    (hy_gt_half : ∀ r : ℕ, s < r → (k : ℝ) * (r : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) ≤ (y r : ℝ))
    {p : ℝ[X]} (hbound : ∀ j : ℕ, j ≤ k → |p.eval (j : ℝ)| ≤ 1)
    {x₀ : ℝ} (hx₀_nn : 0 ≤ x₀) (hx₀_half_s : x₀ ≤ (s : ℝ) / 2) :
    |(Lagrange.basis (Finset.range (d + 1)) (fun r ↦ (y r : ℝ)) i).eval x₀ *
        p.eval (y i : ℝ)| ≤
      (2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
        Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ)) := by
  have hd_nat : 0 < d := by exact_mod_cast hd_pos
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hks18 : 18 * (d : ℝ) ^ 2 < (k : ℝ) * (s : ℝ) := by
    rw [div_lt_iff₀ hk_pos] at hs_gt_18; linarith
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hbound (y i) (hy_le_k i hid))).trans ?_
  rw [Lagrange.eval_basis, abs_prod]
  have hsplit_er : (Finset.range (d + 1)).erase i =
      {0} ∪ Finset.Ico 1 (s + 1) ∪ (Finset.Ico (s + 1) (d + 1)).erase i := by
    ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico,
      Finset.mem_union]
    omega
  have hd1 : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 (s + 1)) := by simp
  have hd2 : Disjoint ({0} ∪ Finset.Ico 1 (s + 1)) ((Finset.Ico (s + 1) (d + 1)).erase i) := by
    rw [Finset.disjoint_left]; intro r hr1 hr2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_erase] at hr1 hr2
    omega
  rw [hsplit_er, Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton]
  have hy0 : (y 0 : ℝ) = 0 := by simp [hy_def]
  have hyi_gt := hy_gt_half i hrs
  have hyi_pos : 0 < (y i : ℝ) := by
    have : 0 < (k : ℝ) * (i : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) := by positivity
    linarith
  have hf0 : |(x₀ - (y 0 : ℝ)) / ((y i : ℝ) - (y 0 : ℝ))| ≤
      (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2) := by
    rw [hy0, sub_zero, sub_zero, abs_div, abs_of_nonneg hx₀_nn, abs_of_pos hyi_pos]
    rw [div_le_div_iff₀ hyi_pos (by positivity)]
    calc x₀ * ((k : ℝ) * (i : ℝ) ^ 2)
        ≤ ((s : ℝ) / 2) * ((k : ℝ) * (i : ℝ) ^ 2) := by gcongr
      _ = ((s : ℝ) * (d : ℝ) ^ 2) * ((k : ℝ) * (i : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2)) := by
          field_simp [hd_pos.ne']
      _ ≤ ((s : ℝ) * (d : ℝ) ^ 2) * (y i : ℝ) := by gcongr
  have hf_lin : ∏ r ∈ Finset.Ico 1 (s + 1),
      |(x₀ - (y r : ℝ)) / ((y i : ℝ) - (y r : ℝ))| ≤
      ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) ^ s *
        Real.exp (2 * (d : ℝ) ^ 2 / (k : ℝ)) := by
    have hsi : (s : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hrs
    have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_2
    have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
    have hsi_sq : (s : ℝ) * ((s : ℝ) + 1) ≤ (i : ℝ) ^ 2 := by nlinarith
    have hsmall : ((s : ℝ) + 1) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2) ≤ 1 / 2 := by
      have hm1 : ((s : ℝ) + 1) * (18 * (d : ℝ) ^ 2) < ((s : ℝ) + 1) * ((k : ℝ) * (s : ℝ)) := by
        nlinarith
      have h1 : ((s : ℝ) + 1) * (d : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * ((k : ℝ) * (i : ℝ) ^ 2) := by
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      exact h1
    have hterm_r : ∀ r ∈ Finset.Ico 1 (s + 1),
        |(x₀ - (y r : ℝ)) / ((y i : ℝ) - (y r : ℝ))| ≤
          ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
            (1 - ((s : ℝ) + 1) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2))⁻¹ := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      have hyr : (y r : ℝ) = (r : ℝ) := by simp [hy_def, show r ≤ s by omega]
      have hr_s : (r : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : r ≤ s)
      have h1 : |x₀ - (r : ℝ)| ≤ (s : ℝ) := by rw [abs_le]; constructor <;> linarith
      have hyi_ge1 : (k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 - 1 ≤ (y i : ℝ) := by
        simp only [hy_def, show ¬ i ≤ s by omega, ↓reduceIte]
        have hdiv := Nat.lt_div_mul_add (a := k * i ^ 2) (by positivity : 0 < d ^ 2)
        have hdiv_r : (k : ℝ) * (i : ℝ) ^ 2 <
            ((k * i ^ 2 / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
          exact_mod_cast hdiv
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        linarith
      have hden_pos : 0 < (k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 - ((s : ℝ) + 1) := by
        rw [sub_pos, lt_div_iff₀ (by positivity)]
        have hle_half : ((s : ℝ) + 1) * (d : ℝ) ^ 2 ≤ 1 / 2 * ((k : ℝ) * (i : ℝ) ^ 2) := by
          rw [div_le_iff₀ (by positivity)] at hsmall; linarith
        have hki_pos : 0 < (k : ℝ) * (i : ℝ) ^ 2 := by positivity
        linarith
      have hyir : (k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 *
          (1 - ((s : ℝ) + 1) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) ≤ (y i : ℝ) - (r : ℝ) := by
        calc (k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 *
              (1 - ((s : ℝ) + 1) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2))
            = (k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 - ((s : ℝ) + 1) := by
              field_simp [hd_pos.ne', hk_pos.ne', hi_pos.ne']
          _ ≤ (y i : ℝ) - (r : ℝ) := by linarith
      have hfac_pos : 0 < (k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 *
          (1 - ((s : ℝ) + 1) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) := by
        have h1s : 0 < 1 - ((s : ℝ) + 1) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2) := by linarith
        positivity
      rw [hyr, abs_div, abs_of_pos (show 0 < (y i : ℝ) - (r : ℝ) by linarith)]
      calc |x₀ - (r : ℝ)| / ((y i : ℝ) - (r : ℝ))
          ≤ (s : ℝ) / ((k : ℝ) * (i : ℝ) ^ 2 / (d : ℝ) ^ 2 *
              (1 - ((s : ℝ) + 1) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2))) :=
            div_le_div₀ (by positivity) h1 hfac_pos hyir
        _ = ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
              (1 - ((s : ℝ) + 1) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2))⁻¹ := by
            field_simp [hd_pos.ne', hk_pos.ne', hi_pos.ne']
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hterm_r).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, show s + 1 - 1 = s by omega]
    gcongr
    have hexp := prod_inv_one_sub_le_exp (Finset.Ico 1 (s + 1))
      (fun _ ↦ ((s : ℝ) + 1) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2))
      (fun _ _ ↦ by positivity) (fun _ _ ↦ hsmall)
    refine hexp.trans (Real.exp_le_exp.mpr ?_)
    rw [Finset.sum_const, Nat.card_Ico, show s + 1 - 1 = s by omega, nsmul_eq_mul]
    calc 2 * ((s : ℝ) * (((s : ℝ) + 1) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)))
        = 2 * ((s : ℝ) * ((s : ℝ) + 1)) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2) := by ring
      _ ≤ 2 * (i : ℝ) ^ 2 * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2) := by gcongr
      _ = 2 * (d : ℝ) ^ 2 / (k : ℝ) := by field_simp [hi_pos.ne']
  have hf_quad := cr_part2_quad hk_pos hd_pos hs_gt_18 hs_ge_2 hrs hid hy_def hy_mono hy_gt_half
    hx₀_nn hx₀_half_s
  have hcomb : ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) ^ s *
      (∏ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
        ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|)) ≤
      2 * Real.exp ((s : ℝ) + (d : ℝ) ^ 2 / (k : ℝ)) := by
    have hprod_split : (∏ r ∈ (Finset.Ico 1 (d + 1)).erase i,
        ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|)) =
        (∏ r ∈ Finset.Ico 1 (s + 1), ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|)) *
        (∏ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
          ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|)) := by
      have hsp : (Finset.Ico 1 (d + 1)).erase i =
          Finset.Ico 1 (s + 1) ∪ (Finset.Ico (s + 1) (d + 1)).erase i := by
        ext r; simp only [Finset.mem_erase, Finset.mem_Ico, Finset.mem_union]; omega
      have hdj : Disjoint (Finset.Ico 1 (s + 1)) ((Finset.Ico (s + 1) (d + 1)).erase i) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        rw [Finset.mem_Ico] at hr1; rw [Finset.mem_erase, Finset.mem_Ico] at hr2; omega
      rw [hsp, Finset.prod_union hdj]
    have hpref_ge : ((s.factorial : ℝ) / (i : ℝ) ^ s) ^ 2 ≤
        ∏ r ∈ Finset.Ico 1 (s + 1), ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) := by
      have hp_eq : ((s.factorial : ℝ) / (i : ℝ) ^ s) ^ 2 =
          ∏ r ∈ Finset.Ico 1 (s + 1), ((r : ℝ) ^ 2 / (i : ℝ) ^ 2) := by
        rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_const, Nat.card_Ico,
          show s + 1 - 1 = s by omega, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial,
          div_pow, ← pow_mul, ← pow_mul, mul_comm 2 s]
      rw [hp_eq]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hri : (r : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : r < i)
      have hpos_ir : 0 < (i : ℝ) ^ 2 - (r : ℝ) ^ 2 := by nlinarith
      rw [abs_of_pos hpos_ir]
      refine div_le_div_of_nonneg_left (sq_nonneg _) hpos_ir ?_
      nlinarith
    have h2_bound := prod_sq_div_abs_sq_sub_sq_le (by omega : 1 ≤ i) hid
    rw [hprod_split] at h2_bound
    have hpref_pos : 0 < ((s.factorial : ℝ) / (i : ℝ) ^ s) ^ 2 := by positivity
    have hquad_le : ∏ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
        ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|) ≤
        2 / ((s.factorial : ℝ) / (i : ℝ) ^ s) ^ 2 := by
      rw [le_div_iff₀ hpref_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right hpref_ge (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans
        h2_bound
    have hfac_s : ((s.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hsimp : ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) ^ s *
        (2 / ((s.factorial : ℝ) / (i : ℝ) ^ s) ^ 2) =
        2 * (((s : ℝ) ^ s / (s.factorial : ℝ)) *
          (((d : ℝ) ^ 2 / (k : ℝ)) ^ s / (s.factorial : ℝ))) := by
      have hpow_d : ((d : ℝ) ^ 2 / (k : ℝ)) ^ s = (d : ℝ) ^ (2 * s) / (k : ℝ) ^ s := by
        rw [div_pow, ← pow_mul]
      have hpow_i : ((s.factorial : ℝ) / (i : ℝ) ^ s) ^ 2 =
          (s.factorial : ℝ) ^ 2 / (i : ℝ) ^ (2 * s) := by
        rw [div_pow, ← pow_mul, mul_comm s 2]
      rw [div_pow, mul_pow, mul_pow, hpow_d, hpow_i]
      field_simp [hk_pos.ne', hi_pos.ne', hfac_s]
      rw [← pow_mul, ← pow_mul]; ring
    calc ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) ^ s *
          (∏ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
            ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|))
        ≤ ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) ^ s *
            (2 / ((s.factorial : ℝ) / (i : ℝ) ^ s) ^ 2) := by gcongr
      _ = 2 * (((s : ℝ) ^ s / (s.factorial : ℝ)) *
            (((d : ℝ) ^ 2 / (k : ℝ)) ^ s / (s.factorial : ℝ))) := hsimp
      _ ≤ 2 * (Real.exp (s : ℝ) * Real.exp ((d : ℝ) ^ 2 / (k : ℝ))) := by
          gcongr
          · exact Real.pow_div_factorial_le_exp (s : ℝ) (by positivity) s
          · exact Real.pow_div_factorial_le_exp ((d : ℝ) ^ 2 / (k : ℝ)) (by positivity) s
      _ = 2 * Real.exp ((s : ℝ) + (d : ℝ) ^ 2 / (k : ℝ)) := by rw [← Real.exp_add]
  have hpref_nn : 0 ≤ (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2) := by positivity
  calc |(x₀ - (y 0 : ℝ)) / ((y i : ℝ) - (y 0 : ℝ))| *
          (∏ r ∈ Finset.Ico 1 (s + 1), |(x₀ - (y r : ℝ)) / ((y i : ℝ) - (y r : ℝ))|) *
          (∏ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
            |(x₀ - (y r : ℝ)) / ((y i : ℝ) - (y r : ℝ))|)
      ≤ ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
          (((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) ^ s *
            Real.exp (2 * (d : ℝ) ^ 2 / (k : ℝ))) *
          ((∏ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
            ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|)) *
              Real.exp (6 * (d : ℝ) ^ 2 / (k : ℝ))) := by gcongr
    _ = ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
          (((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) ^ s *
            ∏ r ∈ (Finset.Ico (s + 1) (d + 1)).erase i,
              ((r : ℝ) ^ 2 / |((i : ℝ) ^ 2 - (r : ℝ) ^ 2)|)) *
          (Real.exp (2 * (d : ℝ) ^ 2 / (k : ℝ)) * Real.exp (6 * (d : ℝ) ^ 2 / (k : ℝ))) := by ring
    _ ≤ ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
          (2 * Real.exp ((s : ℝ) + (d : ℝ) ^ 2 / (k : ℝ))) *
          Real.exp (8 * (d : ℝ) ^ 2 / (k : ℝ)) := by
        rw [← Real.exp_add]
        have hexp_eq : 2 * (d : ℝ) ^ 2 / (k : ℝ) + 6 * (d : ℝ) ^ 2 / (k : ℝ) =
            8 * (d : ℝ) ^ 2 / (k : ℝ) := by ring
        rw [hexp_eq]; gcongr
    _ = (2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
          Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ)) := by
        rw [show ((s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
              (2 * Real.exp ((s : ℝ) + (d : ℝ) ^ 2 / (k : ℝ))) *
              Real.exp (8 * (d : ℝ) ^ 2 / (k : ℝ)) =
            (2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
              (Real.exp ((s : ℝ) + (d : ℝ) ^ 2 / (k : ℝ)) *
                Real.exp (8 * (d : ℝ) ^ 2 / (k : ℝ))) by ring]
        rw [← Real.exp_add]; ring_nf

private lemma abs_eval_le_exp_of_half {p : ℝ[X]} {k d : ℕ} (hd : 1 ≤ d) (hk : 2 * d ≤ k)
    (hp : p.natDegree ≤ d) (hbound : ∀ i : ℕ, i ≤ k → |p.eval (i : ℝ)| ≤ 1)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) ((k : ℝ) / 2))
    (hmax : ∀ x ∈ Icc (0 : ℝ) (k : ℝ), |p.eval x| ≤ |p.eval x₀|) :
    |p.eval x₀| ≤ Real.exp (45 * (d : ℝ) ^ 2 / (k : ℝ) + 8) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hM2 : |p.eval x₀| ≤ 2
  · have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h0 : (0 : ℝ) ≤ 45 * (d : ℝ) ^ 2 / (k : ℝ) := by positivity
    exact hM2.trans (h1.trans (Real.exp_le_exp.mpr (by linarith)))
  push Not at hM2
  set S₀ : ℕ := 9 * d ^ 2 / k + 1
  have hx₀_le_S₀ : x₀ ≤ (S₀ : ℝ) := cr_x0_le_S0 hd hk hp hbound hx₀ hmax hM2
  by_cases hd_S0 : d < S₀
  · exact cr_case_d_lt_S0 hd hk hp hbound hx₀ hd_S0
  push Not at hd_S0
  by_cases hd_le : d ≤ 2 * S₀
  · exact cr_case_S0_le_d hd hk hp hbound hx₀ hx₀_le_S₀ hd_S0 hd_le
  push Not at hd_le
  set s : ℕ := 2 * S₀
  have hs_lt_d : s < d := hd_le
  have hs_ge_2 : 2 ≤ s := by have h1 : 1 ≤ S₀ := Nat.le_add_left 1 _; omega
  have hx₀_half_s : x₀ ≤ (s : ℝ) / 2 := by
    have : (S₀ : ℝ) = (s : ℝ) / 2 := by push_cast [s]; ring
    linarith
  have hs_gt_18 : 18 * (d : ℝ) ^ 2 / (k : ℝ) < (s : ℝ) := by
    have hnat : 9 * d ^ 2 < k * S₀ := by
      have := Nat.lt_div_mul_add (a :=
        9 * d ^ 2) (by omega : 0 < k); dsimp only [S₀] at *; nlinarith
    rw [div_lt_iff₀ hk_pos]
    have h1 : (9 : ℝ) * (d : ℝ) ^ 2 < (k : ℝ) * (S₀ : ℝ) := by exact_mod_cast hnat
    have hs_eq : (s : ℝ) = 2 * (S₀ : ℝ) := by exact_mod_cast rfl
    nlinarith
  have hs_real : (s : ℝ) ≤ 18 * (d : ℝ) ^ 2 / (k : ℝ) + 2 := by
    have hdiv : ((9 * d ^ 2 / k : ℕ) : ℝ) ≤ 9 * (d : ℝ) ^ 2 / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self (9 * d ^ 2) k
    have hS0 : (S₀ : ℝ) ≤ 9 * (d : ℝ) ^ 2 / (k : ℝ) + 1 := by dsimp only [S₀]; push_cast; linarith
    have hs_eq : (s : ℝ) = 2 * (S₀ : ℝ) := by exact_mod_cast rfl
    calc (s : ℝ) = 2 * (S₀ : ℝ) := hs_eq
      _ ≤ 2 * (9 * (d : ℝ) ^ 2 / (k : ℝ) + 1) := by linarith
      _ = 18 * (d : ℝ) ^ 2 / (k : ℝ) + 2 := by ring
  let y : ℕ → ℕ := fun r ↦ if r ≤ s then r else (k * r ^ 2) / d ^ 2
  have hy_def : ∀ r, y r = if r ≤ s then r else k * r ^ 2 / d ^ 2 := fun _ ↦ rfl
  have hy_strict : ∀ r < d, y r < y (r + 1) := by
    intro r hr
    by_cases h1 : r < s
    · simp only [y, show r ≤ s by omega, show r + 1 ≤ s by omega, ↓reduceIte]; omega
    · by_cases h2 : r = s
      · rw [h2]; simp only [y, le_refl, ↓reduceIte, show ¬ s + 1 ≤ s by omega]
        have hks : 18 * d ^ 2 < k * s := by
          exact_mod_cast ((div_lt_iff₀ hk_pos).mp hs_gt_18).trans_eq (mul_comm _ _)
        have hnum : (s + 2) * d ^ 2 ≤ k * (s + 1) ^ 2 := by nlinarith
        exact Nat.lt_of_lt_of_le (by omega : s < s + 2)
          ((Nat.le_div_iff_mul_le (by positivity : 0 < d ^ 2)).mpr hnum)
      · have hrs : s < r := by omega
        simp only [y, show ¬ r ≤ s by omega, show ¬ r + 1 ≤ s by omega, ↓reduceIte]
        have hk1 : 18 * d ^ 2 < k * r := by
          have h1' : 18 * (d : ℝ) ^ 2 < (k : ℝ) * (s : ℝ) := by
            rw [div_lt_iff₀ hk_pos] at hs_gt_18; linarith
          have hs_r : (s : ℝ) < (r : ℝ) := by exact_mod_cast hrs
          exact_mod_cast (show 18 * (d : ℝ) ^ 2 < (k : ℝ) * (r : ℝ) by nlinarith)
        have hle_div : k * r ^ 2 / d ^ 2 * d ^ 2 ≤ k * r ^ 2 := Nat.div_mul_le_self _ _
        have hlt_mul : (k * r ^ 2 / d ^ 2 + 1) * d ^ 2 ≤ k * (r + 1) ^ 2 := by nlinarith
        exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by positivity : 0 < d ^ 2)).mpr hlt_mul)
  have hy_mono : StrictMonoOn y (Set.Iic d) := by
    intro a ha b hb hab
    have hrec : ∀ m n : ℕ, n ≤ d → m < n → y m < y n := by
      intro m n hn hmn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmn) with rfl | hlt
        · exact hy_strict m (by omega)
        · exact (ih (by omega) hlt).trans (hy_strict n (by omega))
    exact hrec a b hb hab
  have hy_le_k : ∀ r ≤ d, y r ≤ k := by
    intro r hr; by_cases hrs : r ≤ s
    · simp only [y, hrs, ↓reduceIte]; omega
    · simp only [y, hrs, ↓reduceIte]
      have hr2 : r ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hr 2
      exact Nat.div_le_of_le_mul (by nlinarith)
  have hinj : Set.InjOn (fun r : ℕ ↦ (y r : ℝ)) (Finset.range (d + 1)) := by
    intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    dsimp only at hab
    have hab' : y a = y b := by exact_mod_cast hab
    exact hy_mono.injOn (by simp; omega) (by simp; omega) hab'
  have hdeg : p.degree < #(Finset.range (d + 1)) := by
    rw [Finset.card_range]
    exact (degree_le_natDegree.trans (Nat.cast_le.mpr hp)).trans_lt (Nat.cast_lt.mpr (by omega))
  rw [Lagrange.eval_eq_sum_eval_basis_mul_eval hinj hdeg x₀]
  have hsplit_sum : ∑ i ∈ Finset.range (d + 1),
      (Lagrange.basis (Finset.range (d + 1)) (fun r ↦ (y r : ℝ)) i).eval x₀ * p.eval (y i : ℝ) =
      ∑ i ∈ Finset.range (s + 1),
        (Lagrange.basis (Finset.range (d + 1)) (fun r ↦ (y r : ℝ)) i).eval x₀ * p.eval (y i : ℝ) +
      ∑ i ∈ Finset.Ico (s + 1) (d + 1),
        (Lagrange.basis (Finset.range (d + 1)) (fun r ↦ (y r : ℝ)) i).eval x₀ *
          p.eval (y i : ℝ) := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (by omega : 0 ≤ s + 1) (by omega : s + 1 ≤ d + 1),
      Nat.Ico_zero_eq_range]
  rw [hsplit_sum]
  refine (abs_add_le _ _).trans ?_
  have hy_gt_half : ∀ r : ℕ, s < r → (k : ℝ) * (r : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) ≤ (y r : ℝ) := by
    intro r hrs
    simp only [y, show ¬ r ≤ s by omega, ↓reduceIte]
    have hge1 : (k : ℝ) * (r : ℝ) ^ 2 / (d : ℝ) ^ 2 - 1 ≤ ((k * r ^ 2 / d ^ 2 : ℕ) : ℝ) := by
      have hdiv := Nat.lt_div_mul_add (a := k * r ^ 2) (by positivity : 0 < d ^ 2)
      have hdiv_r : (k : ℝ) * (r : ℝ) ^ 2 <
          ((k * r ^ 2 / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 + (d : ℝ) ^ 2 := by
        exact_mod_cast hdiv
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith
    have hbig : 2 ≤ (k : ℝ) * (r : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
      have hks : 18 * (d : ℝ) ^ 2 < (k : ℝ) * (s : ℝ) := by
        rw [div_lt_iff₀ hk_pos] at hs_gt_18; linarith
      have hrs' : (s : ℝ) < (r : ℝ) := by exact_mod_cast hrs
      have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_2
      have hsr2 : (s : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
      have hkr2 : 18 * (d : ℝ) ^ 2 < (k : ℝ) * (r : ℝ) ^ 2 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (d : ℝ)]
    have hhalf : (k : ℝ) * (r : ℝ) ^ 2 / (2 * (d : ℝ) ^ 2) =
        ((k : ℝ) * (r : ℝ) ^ 2 / (d : ℝ) ^ 2) / 2 := by ring
    linarith
  have hpart1 := cr_part1_bound hk_pos hd_pos hs_gt_18 hs_real hs_ge_2 hs_lt_d hy_def hy_mono
    hy_le_k hy_gt_half hbound hx₀.1 hx₀_half_s
  have hpart2 : |∑ i ∈ Finset.Ico (s + 1) (d + 1),
      (Lagrange.basis (Finset.range (d + 1)) (fun r ↦ (y r : ℝ)) i).eval x₀ * p.eval (y i : ℝ)| ≤
      Real.exp (30 * (d : ℝ) ^ 2 / (k : ℝ) + 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm2 : ∀ i ∈ Finset.Ico (s + 1) (d + 1),
        |(Lagrange.basis (Finset.range (d + 1)) (fun r ↦ (y r : ℝ)) i).eval x₀ *
            p.eval (y i : ℝ)| ≤
          (2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
            Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ)) := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi
      exact cr_part2_term_bound hk_pos hd_pos hs_gt_18 hs_ge_2 hi.1 (by omega) hy_def hy_mono
        hy_le_k hy_gt_half hbound hx₀.1 hx₀_half_s
    refine (Finset.sum_le_sum hterm2).trans ?_
    have hfactor : ∑ i ∈ Finset.Ico (s + 1) (d + 1),
        (2 * (s : ℝ) * (d : ℝ) ^ 2 / ((k : ℝ) * (i : ℝ) ^ 2)) *
          Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ)) =
        (2 * (s : ℝ) * (d : ℝ) ^ 2 / (k : ℝ) *
          Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ))) *
          ∑ i ∈ Finset.Ico (s + 1) (d + 1), (1 : ℝ) / (i : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor]
    have hinv_s := sum_inv_sq_Ico_le (d := d) (by omega : 1 ≤ s)
    have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    have h1 : (2 * (s : ℝ) * (d : ℝ) ^ 2 / (k : ℝ) *
          Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ))) *
          ∑ i ∈ Finset.Ico (s + 1) (d + 1), (1 : ℝ) / (i : ℝ) ^ 2 ≤
        (2 * (s : ℝ) * (d : ℝ) ^ 2 / (k : ℝ) *
          Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ))) * (1 / (s : ℝ)) := by gcongr
    refine h1.trans ?_
    have hcoef_eq : (2 * (s : ℝ) * (d : ℝ) ^ 2 / (k : ℝ) *
          Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ))) * (1 / (s : ℝ)) =
        (2 * (d : ℝ) ^ 2 / (k : ℝ)) * Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ)) := by
      field_simp [hs_ne, hk_pos.ne']
    rw [hcoef_eq]
    have h2exp : 2 * (d : ℝ) ^ 2 / (k : ℝ) ≤ Real.exp (2 * (d : ℝ) ^ 2 / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (2 * (d : ℝ) ^ 2 / (k : ℝ))]
    calc (2 * (d : ℝ) ^ 2 / (k : ℝ)) * Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ))
        ≤ Real.exp (2 * (d : ℝ) ^ 2 / (k : ℝ)) *
            Real.exp ((s : ℝ) + 9 * (d : ℝ) ^ 2 / (k : ℝ)) := by gcongr
      _ = Real.exp ((s : ℝ) + 11 * (d : ℝ) ^ 2 / (k : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (30 * (d : ℝ) ^ 2 / (k : ℝ) + 3) := by
          refine Real.exp_le_exp.mpr ?_
          have : (0 : ℝ) ≤ (d : ℝ) ^ 2 / (k : ℝ) := by positivity
          simp only [mul_div_assoc] at hs_real ⊢; linarith
  have hexp_bound : Real.exp (40 * (d : ℝ) ^ 2 / (k : ℝ) + 4) +
      Real.exp (30 * (d : ℝ) ^ 2 / (k : ℝ) + 3) ≤
      Real.exp (45 * (d : ℝ) ^ 2 / (k : ℝ) + 8) := by
    have hnn : (0 : ℝ) ≤ (d : ℝ) ^ 2 / (k : ℝ) := by positivity
    have hmono : Real.exp (30 * (d : ℝ) ^ 2 / (k : ℝ) + 3) ≤
        Real.exp (40 * (d : ℝ) ^ 2 / (k : ℝ) + 4) := by
      refine Real.exp_le_exp.mpr ?_; rw [mul_div_assoc, mul_div_assoc]; linarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (40 * (d : ℝ) ^ 2 / (k : ℝ) + 4) +
          Real.exp (30 * (d : ℝ) ^ 2 / (k : ℝ) + 3)
        ≤ 2 * Real.exp (40 * (d : ℝ) ^ 2 / (k : ℝ) + 4) := by linarith
      _ ≤ Real.exp 1 * Real.exp (40 * (d : ℝ) ^ 2 / (k : ℝ) + 4) := by gcongr
      _ = Real.exp (40 * (d : ℝ) ^ 2 / (k : ℝ) + 5) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (45 * (d : ℝ) ^ 2 / (k : ℝ) + 8) := by
          refine Real.exp_le_exp.mpr ?_; rw [mul_div_assoc, mul_div_assoc]; linarith
  linarith

/-- **Zero-`log d` Coppersmith–Rivlin bound**: any real polynomial `p` of degree at most `d`
(`2 * d ≤ k`) bounded in absolute value by `1` on all integers `0, …, k` satisfies
`|p(x)| ≤ exp(45 d^2 / k + 8)` on `[0, k]`. -/
theorem abs_eval_le_exp_of_forall_nat {p : ℝ[X]} {k d : ℕ} (hk : 2 * d ≤ k)
    (hp : p.natDegree ≤ d) (hbound : ∀ i : ℕ, i ≤ k → |p.eval (i : ℝ)| ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (k : ℝ)) :
    |p.eval x| ≤ Real.exp (45 * (d : ℝ) ^ 2 / (k : ℝ) + 8) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hdeg0 : p.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hdeg0]
    simp only [eval_C]
    have h0 : |p.coeff 0| ≤ 1 := by
      have hb := hbound 0 (Nat.zero_le k)
      rw [eq_C_of_natDegree_eq_zero hdeg0] at hb
      simpa using hb
    exact h0.trans (Real.one_le_exp (by norm_num))
  · obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := (k : ℝ))).exists_isMaxOn
        ⟨0, by simp⟩ (p.continuous.abs.continuousOn)
    have hmax_val : ∀ y ∈ Icc (0 : ℝ) (k : ℝ), |p.eval y| ≤ |p.eval x₀| :=
      fun y hy ↦ hx₀_max hy
    have hx_le := hmax_val x hx
    refine hx_le.trans ?_
    rcases le_or_gt x₀ ((k : ℝ) / 2) with hx₀_left | hx₀_right
    · exact abs_eval_le_exp_of_half hd hk hp hbound ⟨hx₀_mem.1, hx₀_left⟩ hmax_val
    · let p' : ℝ[X] := p.comp (C (k : ℝ) - X)
      have hp'_deg : p'.natDegree ≤ d := by
        calc p'.natDegree ≤ p.natDegree * (C (k : ℝ) - X).natDegree := natDegree_comp_le
          _ ≤ d * 1 := Nat.mul_le_mul hp ((natDegree_sub_le _ _).trans (by simp))
          _ = d := mul_one d
      have hp'_bound : ∀ i : ℕ, i ≤ k → |p'.eval (i : ℝ)| ≤ 1 := by
        intro i hi
        have hev : p'.eval (i : ℝ) = p.eval ((k - i : ℕ) : ℝ) := by
          simp [p', eval_comp, Nat.cast_sub hi]
        rw [hev]
        exact hbound (k - i) (by omega)
      have hp'_max : ∀ y ∈ Icc (0 : ℝ) (k : ℝ), |p'.eval y| ≤ |p'.eval ((k : ℝ) - x₀)| := by
        intro y hy
        have hev1 : p'.eval y = p.eval ((k : ℝ) - y) := by simp [p', eval_comp]
        have hev2 : p'.eval ((k : ℝ) - x₀) = p.eval x₀ := by
          simp [p', eval_comp]
        rw [hev1, hev2]
        exact hmax_val ((k : ℝ) - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hev_eq : |p.eval x₀| = |p'.eval ((k : ℝ) - x₀)| := by
        simp [p', eval_comp]
      rw [hev_eq]
      exact abs_eval_le_exp_of_half hd hk hp'_deg hp'_bound
        ⟨by linarith [hx₀_mem.2], by linarith⟩ hp'_max

end Papers.lipics_stacs_2024_39
