module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.MajorityAmplification
public import Papers.arxiv_2407_08385.Paturi
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paturi interior promise lower bound and promise-function composition

This module proves Links 2 and 3 of the proof of Theorem 2.10 (`DavidBGK18`) under standard Lean
axioms:

* **Link 2 (`promise_threshold_degree_lower_bound`)**: If `1 ≤ k` and `N / 4 ≤ k ≤ 3 N / 4`, then
  every degree-`D` polynomial `1/3`-approximating the promise `(weight = k - 1, weight = k)` on
  `{0,1}^N` satisfies `N ≤ 480 * (D + 1)`.
* **Link 3 (`full_promise_outer_comp_promise_inner`, `full_promise_outer_comp_total_inner`)**:
  Sherstov-style dual composition showing that full-degree promise outer functions multiply
  approximate degree with both promise and total inner functions.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal Polynomial

/-! ### Link 2: Paturi interior full-degree lower bound for promise threshold transitions -/

private theorem abs_eval_le_mul_two_pow_of_int_grid {D N : ℕ} {r : ℝ[X]} (hr : r.natDegree ≤ D)
    (hDN : D ≤ N) (hgrid : ∀ j : ℕ, j ≤ N → |r.eval (j : ℝ)| ≤ 1)
    {x : ℝ} (hx0 : 0 ≤ x) (hxN : x ≤ N) :
    |r.eval x| ≤ ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ D := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · have hC := Polynomial.eq_C_of_natDegree_le_zero hr
    rw [hC, Polynomial.eval_C]
    have h0 := hgrid 0 (Nat.zero_le N)
    rw [hC, Polynomial.eval_C] at h0
    simpa using h0
  set a : ℕ := min (Nat.floor x) (N - D)
  have haD : a + D ≤ N := by omega
  have hax : (a : ℝ) ≤ x := by
    have hle : a ≤ Nat.floor x := min_le_left _ _
    exact (Nat.cast_le.2 hle).trans (Nat.floor_le hx0)
  have hxaD : x ≤ ((a + D : ℕ) : ℝ) := by
    rcases le_total (Nat.floor x) (N - D) with hle | hge
    · have ha_eq : a = Nat.floor x := min_eq_left hle
      rw [ha_eq, Nat.cast_add]
      have hlt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
      linarith
    · have ha_eq : a = N - D := min_eq_right hge
      rw [ha_eq, show N - D + D = N by omega]
      exact hxN
  let s : Finset ℕ := range (D + 1)
  let v : ℕ → ℝ := fun i => ((a + i : ℕ) : ℝ)
  have hv_inj : Set.InjOn v s := fun i _ j _ h => by
    have h' : a + i = a + j := Nat.cast_injective h
    omega
  have hdeg_lt : r.degree < #s := by
    rw [card_range]
    have hlt : r.natDegree < D + 1 := Nat.lt_succ_of_le hr
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (Nat.cast_lt.2 hlt)
  rw [Lagrange.eval_eq_sum_eval_basis_mul_eval hv_inj hdeg_lt x]
  set t : ℝ := x - (a : ℝ)
  have ht0 : 0 ≤ t := sub_nonneg.2 hax
  have htD : t ≤ (D : ℝ) := by rw [Nat.cast_add] at hxaD; linarith
  set m : ℕ := min (Nat.floor t) (D - 1)
  have hm_lt : m < D := by omega
  have hmt : (m : ℝ) ≤ t := (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le ht0)
  have htm1 : t ≤ ((m + 1 : ℕ) : ℝ) := by
    rcases le_total (Nat.floor t) (D - 1) with hle | hge
    · rw [show m = Nat.floor t from min_eq_left hle, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one t).le
    · rw [show m = D - 1 from min_eq_right hge, show D - 1 + 1 = D by omega]
      exact htD
  have hbasis_le (i : ℕ) (hi : i ∈ s) :
      |(Lagrange.basis s v i).eval x| ≤ ((D + 1 : ℕ) : ℝ) * (D.choose i : ℝ) := by
    have hiD : i ≤ D := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [Lagrange.eval_basis, Finset.abs_prod]
    have hnum_le : ∏ l ∈ s.erase i, |x - v l| ≤ ((D + 1).factorial : ℝ) := by
      have hsplit : s.erase i =
          ((s.erase i).filter (· ≤ m)) ∪ ((s.erase i).filter (m < ·)) := by
        ext l; simp only [mem_union, mem_filter]
        by_cases hl : l ∈ s.erase i
        · simp only [hl, true_and, true_iff]; omega
        · simp [hl]
      have hdisj : Disjoint ((s.erase i).filter (· ≤ m)) ((s.erase i).filter (m < ·)) := by
        rw [Finset.disjoint_left]; intro l h1 h2; simp only [mem_filter] at h1 h2; omega
      rw [hsplit, prod_union hdisj]
      have hleft : ∏ l ∈ (s.erase i).filter (· ≤ m), |x - v l| ≤ ((m + 1).factorial : ℝ) := by
        have hstep1 : ∏ l ∈ (s.erase i).filter (· ≤ m), |x - v l| ≤
            ∏ l ∈ (s.erase i).filter (· ≤ m), ((m + 1 - l : ℕ) : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l hl => ?_
          have hlm : l ≤ m := (mem_filter.1 hl).2
          have heq : x - v l = t - (l : ℝ) := by dsimp only [v, t]; push_cast; ring
          rw [heq, abs_of_nonneg (by linarith [show (l : ℝ) ≤ (m : ℝ) from by exact_mod_cast hlm])]
          rw [Nat.cast_sub (by omega : l ≤ m + 1)]; linarith
        have hnat : ∏ l ∈ (s.erase i).filter (· ≤ m), (m + 1 - l) ≤ (m + 1).factorial := by
          calc ∏ l ∈ (s.erase i).filter (· ≤ m), (m + 1 - l)
              ≤ ∏ l ∈ range (m + 1), (m + 1 - l) :=
                Finset.prod_le_prod_of_subset_of_one_le (fun l hl => mem_range.2 (by
                  have := (mem_filter.1 hl).2; omega)) (fun l hl _ => by
                  have := mem_range.1 hl; omega)
            _ = ∏ k ∈ range (m + 1), (k + 1) := by
                refine prod_bij (fun l _ => m - l) (fun l hl => mem_range.2 (by
                  have := mem_range.1 hl; omega)) (fun a ha b hb h => by
                  have := mem_range.1 ha; have := mem_range.1 hb; omega)
                  (fun k hk => ⟨m - k, mem_range.2 (by have := mem_range.1 hk; omega), by
                    have := mem_range.1 hk; omega⟩) (fun l hl => by
                  have := mem_range.1 hl; omega)
            _ = (m + 1).factorial := Finset.prod_range_add_one_eq_factorial (m + 1)
        exact hstep1.trans (by exact_mod_cast hnat)
      have hright : ∏ l ∈ (s.erase i).filter (m < ·), |x - v l| ≤ ((D - m).factorial : ℝ) := by
        have hstep1 : ∏ l ∈ (s.erase i).filter (m < ·), |x - v l| ≤
            ∏ l ∈ (s.erase i).filter (m < ·), ((l - m : ℕ) : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l hl => ?_
          have hml : m < l := (mem_filter.1 hl).2
          have heq : x - v l = -((l : ℝ) - t) := by dsimp only [v, t]; push_cast; ring
          rw [heq, abs_neg, abs_of_nonneg (by
            have : ((m + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hml
            linarith)]
          rw [Nat.cast_sub hml.le]; linarith
        have hnat : ∏ l ∈ (s.erase i).filter (m < ·), (l - m) ≤ (D - m).factorial := by
          calc ∏ l ∈ (s.erase i).filter (m < ·), (l - m)
              ≤ ∏ l ∈ Icc (m + 1) D, (l - m) :=
                Finset.prod_le_prod_of_subset_of_one_le (fun l hl => by
                  have h1 := mem_range.1 (mem_erase.1 (mem_filter.1 hl).1).2
                  have h2 := (mem_filter.1 hl).2
                  exact mem_Icc.2 ⟨by omega, by omega⟩) (fun l hl _ => by
                  have := (mem_Icc.1 hl).1; omega)
            _ = ∏ k ∈ range (D - m), (k + 1) := by
                refine prod_bij (fun l _ => l - (m + 1)) (fun l hl => mem_range.2 (by
                  have := mem_Icc.1 hl; omega)) (fun a ha b hb h => by
                  have := mem_Icc.1 ha; have := mem_Icc.1 hb; omega)
                  (fun k hk => ⟨k + m + 1, mem_Icc.2 ⟨by omega, by have := mem_range.1 hk; omega⟩,
                    by omega⟩) (fun l hl => by have := mem_Icc.1 hl; omega)
            _ = (D - m).factorial := Finset.prod_range_add_one_eq_factorial (D - m)
        exact hstep1.trans (by exact_mod_cast hnat)
      have hfac_le : (m + 1).factorial * (D - m).factorial ≤ (D + 1).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ D + 1 by omega)
        have hpos : 1 ≤ (D + 1).choose (m + 1) := Nat.choose_pos (by omega)
        have hsub : D + 1 - (m + 1) = D - m := by omega
        rw [hsub] at hch
        nlinarith
      calc (∏ l ∈ (s.erase i).filter (· ≤ m), |x - v l|) *
              (∏ l ∈ (s.erase i).filter (m < ·), |x - v l|)
          ≤ ((m + 1).factorial : ℝ) * ((D - m).factorial : ℝ) :=
            mul_le_mul hleft hright (prod_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
        _ ≤ ((D + 1).factorial : ℝ) := by exact_mod_cast hfac_le
    have hden_eq : ∏ l ∈ s.erase i, |v i - v l| = (i.factorial : ℝ) * ((D - i).factorial : ℝ) := by
      have hsplit : s.erase i =
          ((s.erase i).filter (· < i)) ∪ ((s.erase i).filter (i < ·)) := by
        ext l; simp only [mem_union, mem_filter]
        by_cases hl : l ∈ s.erase i
        · have hne : l ≠ i := (mem_erase.1 hl).1
          simp only [hl, true_and, true_iff]
          exact lt_or_gt_of_ne hne
        · simp [hl]
      have hdisj : Disjoint ((s.erase i).filter (· < i)) ((s.erase i).filter (i < ·)) := by
        rw [Finset.disjoint_left]; intro l h1 h2; simp only [mem_filter] at h1 h2; omega
      rw [hsplit, prod_union hdisj]
      have hL : ∏ l ∈ (s.erase i).filter (· < i), |v i - v l| = (i.factorial : ℝ) := by
        have hbij : ∏ l ∈ (s.erase i).filter (· < i), |v i - v l| =
            ∏ k ∈ range i, ((k + 1 : ℕ) : ℝ) := by
          refine prod_bij (fun l _ => i - 1 - l) (fun l hl => mem_range.2 (by
            have := (mem_filter.1 hl).2; omega)) (fun a ha b hb h => by
            have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; omega)
            (fun k hk =>
            ⟨i - 1 - k, mem_filter.2 ⟨mem_erase.2 ⟨by have := mem_range.1 hk; omega,
              mem_range.2 (by have := mem_range.1 hk; omega)⟩, by have := mem_range.1 hk; omega⟩,
              by have := mem_range.1 hk; omega⟩) (fun l hl => by
            have hli : l < i := (mem_filter.1 hl).2
            have heq : v i - v l = ((i - l : ℕ) : ℝ) := by
              dsimp only [v]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hli.le]; ring
            rw [heq, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast (by omega : i - l = i - 1 - l + 1))
        rw [hbij]
        exact_mod_cast Finset.prod_range_add_one_eq_factorial i
      have hR : ∏ l ∈ (s.erase i).filter (i < ·), |v i - v l| = ((D - i).factorial : ℝ) := by
        have hbij : ∏ l ∈ (s.erase i).filter (i < ·), |v i - v l| =
            ∏ k ∈ range (D - i), ((k + 1 : ℕ) : ℝ) := by
          refine prod_bij (fun l _ => l - (i + 1)) (fun l hl => mem_range.2 (by
            have h1 := mem_range.1 (mem_erase.1 (mem_filter.1 hl).1).2
            have h2 := (mem_filter.1 hl).2; omega)) (fun a ha b hb h => by
            have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; omega)
            (fun k hk =>
            ⟨k + i + 1, mem_filter.2 ⟨mem_erase.2 ⟨by omega,
              mem_range.2 (by have := mem_range.1 hk; omega)⟩, by omega⟩, by omega⟩) (fun l hl => by
            have hil : i < l := (mem_filter.1 hl).2
            have heq : v i - v l = -((l - i : ℕ) : ℝ) := by
              dsimp only [v]; rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hil.le]; ring
            rw [heq, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast (by omega : l - i = l - (i + 1) + 1))
        rw [hbij]
        exact_mod_cast Finset.prod_range_add_one_eq_factorial (D - i)
      rw [hL, hR]
    have hprod_div : ∏ l ∈ s.erase i, |(x - v l) / (v i - v l)| =
        (∏ l ∈ s.erase i, |x - v l|) / (∏ l ∈ s.erase i, |v i - v l|) := by
      simp_rw [abs_div, prod_div_distrib]
    rw [hprod_div, hden_eq]
    have hfac_pos : (0 : ℝ) < (i.factorial : ℝ) * ((D - i).factorial : ℝ) := by positivity
    rw [div_le_iff₀ hfac_pos]
    have hch : (D.choose i : ℝ) * ((i.factorial : ℝ) * ((D - i).factorial : ℝ)) =
        (D.factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial hiD
      have hcast : ((D.choose i * i.factorial * (D - i).factorial : ℕ) : ℝ) = (D.factorial : ℝ) :=
        by exact_mod_cast this
      push_cast at hcast; linarith
    have hD1 : ((D + 1).factorial : ℝ) = ((D + 1 : ℕ) : ℝ) * (D.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ D
    calc ∏ l ∈ s.erase i, |x - v l| ≤ ((D + 1).factorial : ℝ) := hnum_le
      _ = ((D + 1 : ℕ) : ℝ) * (D.factorial : ℝ) := hD1
      _ = ((D + 1 : ℕ) : ℝ) * (D.choose i : ℝ) * ((i.factorial : ℝ) * ((D - i).factorial : ℝ)) := by
          rw [mul_assoc, hch]
  calc |∑ i ∈ s, (Lagrange.basis s v i).eval x * r.eval (v i)|
      ≤ ∑ i ∈ s, |(Lagrange.basis s v i).eval x * r.eval (v i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ((D + 1 : ℕ) : ℝ) * (D.choose i : ℝ) := by
        refine sum_le_sum fun i hi => ?_
        have hiD : i ≤ D := Nat.lt_succ_iff.1 (mem_range.1 hi)
        rw [abs_mul]
        have hri : |r.eval (v i)| ≤ 1 := hgrid (a + i) (by omega)
        calc |(Lagrange.basis s v i).eval x| * |r.eval (v i)|
            ≤ |(Lagrange.basis s v i).eval x| * 1 :=
              mul_le_mul_of_nonneg_left hri (abs_nonneg _)
          _ = |(Lagrange.basis s v i).eval x| := mul_one _
          _ ≤ ((D + 1 : ℕ) : ℝ) * (D.choose i : ℝ) := hbasis_le i hi
    _ = ((D + 1 : ℕ) : ℝ) * ∑ i ∈ range (D + 1), (D.choose i : ℝ) := (mul_sum ..).symm
    _ = ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ D := by
        congr 1; exact_mod_cast Nat.sum_range_choose D

private theorem one_sub_mul_le_pow_nat {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := sub_nonneg.2 hx1
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    nlinarith only [hmul, hsq]

/-- **Link 2 (Paturi interior promise lower bound)**: If `1 ≤ k` and `N / 4 ≤ k ≤ 3 N / 4`, then
every degree-`D` polynomial `1/3`-approximating the promise `(weight = k - 1, weight = k)` on
`{0,1}^N` satisfies `N ≤ 480 * (D + 1)`. -/
theorem promise_threshold_degree_lower_bound {N k D : ℕ} (hk1 : 1 ≤ k)
    (hk_lo : N ≤ 4 * k) (hk_hi : 4 * k ≤ 3 * N)
    {p : BitString N → ℝ} (hp : p ∈ lowDegree ℝ (Fin N) D)
    (hpa : IsPromiseApprox (fun x => weight x = k - 1) (fun x => weight x = k) (1 / 3) p) :
    N ≤ 480 * (D + 1) := by
  classical
  by_contra hbig
  push Not at hbig
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hp
  simp only [Fintype.card_fin] at hq_eval
  have hlayer_Icc (j : ℕ) (hj : j ≤ N) : layerAverage p j ∈ Set.Icc (0 : ℝ) 1 := by
    have hne : (univ.filter fun x : BitString N => weight x = j).Nonempty :=
      ⟨fun i : Fin N => decide (i.val < j), mem_filter.2 ⟨mem_univ _, weight_prefix hj⟩⟩
    unfold layerAverage
    have hcard_pos : (0 : ℝ) < (#(univ.filter fun x : BitString N => weight x = j) : ℝ) := by
      exact_mod_cast hne.card_pos
    simp only [Finset.expect_eq_sum_div_card]
    refine ⟨div_nonneg (sum_nonneg fun x _ => (hpa.1 x).1) hcard_pos.le,
      (div_le_one hcard_pos).2 ?_⟩
    calc ∑ x ∈ univ.filter (fun x : BitString N => weight x = j), p x
        ≤ ∑ _x ∈ univ.filter (fun x : BitString N => weight x = j), (1 : ℝ) :=
          sum_le_sum fun x _ => (hpa.1 x).2
      _ = (#(univ.filter fun x : BitString N => weight x = j) : ℝ) := by simp
  have hq_lo : q.eval ((k - 1 : ℕ) : ℝ) ≤ 1 / 3 := by
    have hne : (univ.filter fun x : BitString N => weight x = k - 1).Nonempty :=
      ⟨fun i : Fin N => decide (i.val < k - 1), mem_filter.2 ⟨mem_univ _, weight_prefix (by omega)⟩⟩
    rw [hq_eval (k - 1) (by omega)]
    unfold layerAverage
    simp only [Finset.expect_eq_sum_div_card]
    have hcard_pos : (0 : ℝ) < (#(univ.filter fun x : BitString N => weight x = k - 1) : ℝ) := by
      exact_mod_cast hne.card_pos
    rw [div_le_iff₀ hcard_pos]
    calc ∑ x ∈ univ.filter (fun x : BitString N => weight x = k - 1), p x
        ≤ ∑ _x ∈ univ.filter (fun x : BitString N => weight x = k - 1), (1 / 3 : ℝ) :=
          sum_le_sum fun x hx => hpa.2.1 x (mem_filter.1 hx).2
      _ = 1 / 3 * (#(univ.filter fun x : BitString N => weight x = k - 1) : ℝ) := by
          simp [mul_comm]
  have hq_hi : 2 / 3 ≤ q.eval (k : ℝ) := by
    have hne : (univ.filter fun x : BitString N => weight x = k).Nonempty :=
      ⟨fun i : Fin N => decide (i.val < k), mem_filter.2 ⟨mem_univ _, weight_prefix (by omega)⟩⟩
    rw [hq_eval k (by omega)]
    unfold layerAverage
    simp only [Finset.expect_eq_sum_div_card]
    have hcard_pos : (0 : ℝ) < (#(univ.filter fun x : BitString N => weight x = k) : ℝ) := by
      exact_mod_cast hne.card_pos
    rw [le_div_iff₀ hcard_pos]
    calc 2 / 3 * (#(univ.filter fun x : BitString N => weight x = k) : ℝ)
        = ∑ _x ∈ univ.filter (fun x : BitString N => weight x = k), (2 / 3 : ℝ) := by
          simp [mul_comm]
      _ ≤ ∑ x ∈ univ.filter (fun x : BitString N => weight x = k), p x :=
          sum_le_sum fun x hx => by linarith [hpa.2.2 x (mem_filter.1 hx).2]
  let r : ℝ[X] := 2 * q - 1
  have hr_deg : r.natDegree ≤ D := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    rw [show (2 : ℝ[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
    exact (Polynomial.natDegree_C_mul_le _ _).trans hq_deg
  have hr_grid (j : ℕ) (hj : j ≤ N) : |r.eval (j : ℝ)| ≤ 1 := by
    have hmem := hlayer_Icc j hj
    rw [← hq_eval j hj] at hmem
    simp only [r, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one, abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  have hr_jump : 2 / 3 ≤ r.eval (k : ℝ) - r.eval ((k - 1 : ℕ) : ℝ) := by
    simp only [r, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    linarith
  set L : ℕ := min k (N - k)
  have hL_ge : 119 * (D + 1) ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let P : ℝ[X] := r.comp (Polynomial.C (k : ℝ) + Polynomial.C (L : ℝ) * Polynomial.X)
  have hP_deg : P.natDegree ≤ D := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have haff : (Polynomial.C (k : ℝ) + Polynomial.C (L : ℝ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    calc r.natDegree * (Polynomial.C (k : ℝ) + Polynomial.C (L : ℝ) * Polynomial.X).natDegree
        ≤ D * 1 := Nat.mul_le_mul hr_deg haff
      _ = D := mul_one _
  have hP_eval (u : ℝ) : P.eval u = r.eval ((k : ℝ) + (L : ℝ) * u) := by
    simp [P]
  have hP_grid (j : ℤ) (hjlo : -(L : ℤ) ≤ j) (hjhi : j ≤ (L : ℤ)) :
      |P.eval ((j : ℝ) / (L : ℝ))| ≤ 1 := by
    rw [hP_eval, mul_div_cancel₀ _ hL_pos.ne']
    have hnat_val : 0 ≤ (k : ℤ) + j := by omega
    set w : ℕ := ((k : ℤ) + j).toNat
    have hw_eq : (w : ℝ) = (k : ℝ) + (j : ℝ) := by
      have : (w : ℤ) = (k : ℤ) + j := Int.toNat_of_nonneg hnat_val
      exact_mod_cast this
    rw [← hw_eq]
    exact hr_grid w (by omega)
  have hP_bound (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
      |P.eval u| ≤ ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ D := by
    rw [hP_eval]
    refine abs_eval_le_mul_two_pow_of_int_grid hr_deg (by omega) hr_grid ?_ ?_
    · have hkL : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast min_le_left k (N - k)
      nlinarith [hu.1]
    · have hkL : (k : ℝ) + (L : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show k + L ≤ N by omega)
      nlinarith [hu.2]
  let Q : ℝ[X] := P * (1 - Polynomial.X ^ 2) ^ (D + 1)
  have hQ_deg : Q.natDegree ≤ 3 * D + 2 := by
    have h1 : (1 - Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    have h2 : ((1 - Polynomial.X ^ 2 : ℝ[X]) ^ (D + 1)).natDegree ≤ 2 * (D + 1) :=
      Polynomial.natDegree_pow_le.trans (by nlinarith)
    exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP_deg h2)).trans (by omega)
  have hQ_eval (u : ℝ) : Q.eval u = P.eval u * (1 - u ^ 2) ^ (D + 1) := by
    simp [Q]
  have hQ_cont : Continuous (fun u : ℝ => Q.eval u) :=
    Polynomial.continuous_eval₂ Q (RingHom.id ℝ)
  have hQ_edge (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) (hedge : 7 / 8 ≤ |u|) :
      |Q.eval u| ≤ 1 / 2 := by
    rw [hQ_eval, abs_mul]
    have h1mu_nn : 0 ≤ 1 - u ^ 2 := by nlinarith only [hu.1, hu.2]
    have h1mu_le : 1 - u ^ 2 ≤ 1 / 4 := by
      have : (7 / 8 : ℝ) ^ 2 ≤ u ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (by norm_num) hedge 2
      nlinarith only [this]
    rw [abs_pow, abs_of_nonneg h1mu_nn]
    have hD_two : ((D + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ D := by
      clear * -
      induction D with
      | zero => norm_num
      | succ d ih =>
        rw [pow_succ]; push_cast at ih ⊢; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) d]
    have hquarter : (1 / 4 : ℝ) ^ D = 1 / ((2 : ℝ) ^ D * (2 : ℝ) ^ D) := by
      rw [_root_.one_div_pow, ← mul_pow]; norm_num
    calc |P.eval u| * (1 - u ^ 2) ^ (D + 1)
        ≤ (((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ D) * (1 / 4 : ℝ) ^ (D + 1) :=
          mul_le_mul (hP_bound u hu) (pow_le_pow_left₀ h1mu_nn h1mu_le _) (by positivity)
            (by positivity)
      _ = ((D + 1 : ℕ) : ℝ) / (4 * (2 : ℝ) ^ D) := by
          rw [pow_succ, hquarter]
          have hpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
          field_simp [hpos.ne']
      _ ≤ (2 * (2 : ℝ) ^ D) / (4 * (2 : ℝ) ^ D) :=
          div_le_div_of_nonneg_right hD_two (by positivity)
      _ = 1 / 2 := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
          field_simp [hpos.ne']; norm_num
  have hcont : ContinuousOn (fun u => |Q.eval u|) (Set.Icc (-1 : ℝ) 1) :=
    (hQ_cont.abs).continuousOn
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) hcont
  set M : ℝ := |Q.eval u₀|
  have hM_bound (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) : |Q.eval u| ≤ M := hmax hu
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hL100 : (100 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 100 ≤ L by omega)
  have hM_le2 : M ≤ 2 := by
    by_cases hM1 : M ≤ 1
    · linarith
    · push Not at hM1
      have hu₀_int : |u₀| < 7 / 8 := by
        by_contra hge
        push Not at hge
        linarith [hQ_edge u₀ hu₀ hge]
      set j₀ : ℤ := round ((L : ℝ) * u₀)
      have hj_dist : |(L : ℝ) * u₀ - (j₀ : ℝ)| ≤ 1 / 2 := by
        simpa [j₀, abs_sub_comm] using abs_sub_round ((L : ℝ) * u₀)
      have hj_lo : -(L : ℤ) ≤ j₀ := by
        have h1 : -((L : ℝ) : ℝ) ≤ (j₀ : ℝ) := by
          have hu_lo : -(7 / 8 : ℝ) < u₀ := (abs_lt.1 hu₀_int).1
          nlinarith [abs_le.1 hj_dist]
        exact_mod_cast h1
      have hj_hi : j₀ ≤ (L : ℤ) := by
        have h1 : (j₀ : ℝ) ≤ (L : ℝ) := by
          have hu_hi : u₀ < 7 / 8 := (abs_lt.1 hu₀_int).2
          nlinarith [abs_le.1 hj_dist]
        exact_mod_cast h1
      set v₀ : ℝ := (j₀ : ℝ) / (L : ℝ)
      have hv₀_dist : |u₀ - v₀| ≤ 1 / (2 * (L : ℝ)) := by
        have heq : u₀ - v₀ = ((L : ℝ) * u₀ - (j₀ : ℝ)) / (L : ℝ) := by
          dsimp only [v₀]; field_simp [hL_pos.ne']
        rw [heq, abs_div, abs_of_pos hL_pos]
        rw [div_le_div_iff₀ hL_pos (by positivity)]
        nlinarith [hj_dist, hL_pos]
      have hQv₀ : |Q.eval v₀| ≤ 1 := by
        rw [hQ_eval, abs_mul]
        have hv₀_Icc : v₀ ∈ Set.Icc (-1 : ℝ) 1 := by
          dsimp only [v₀]
          have h1 : -(L : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj_lo
          have h2 : (j₀ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj_hi
          exact ⟨(le_div_iff₀ hL_pos).2 (by linarith), (div_le_iff₀ hL_pos).2 (by linarith)⟩
        have h1mv_nn : 0 ≤ 1 - v₀ ^ 2 := by nlinarith [hv₀_Icc.1, hv₀_Icc.2]
        have h1mv_le1 : 1 - v₀ ^ 2 ≤ 1 := by nlinarith [sq_nonneg v₀]
        rw [abs_pow, abs_of_nonneg h1mv_nn]
        calc |P.eval v₀| * (1 - v₀ ^ 2) ^ (D + 1)
            ≤ 1 * 1 := mul_le_mul (hP_grid j₀ hj_lo hj_hi) (pow_le_one₀ h1mv_nn h1mv_le1)
              (by positivity) zero_le_one
          _ = 1 := mul_one 1
      have hdiff_le : |Q.eval u₀ - Q.eval v₀| ≤
          (3 * ((3 * D + 2 : ℕ) : ℝ) / (2 * (L : ℝ))) * M := by
        by_cases heq : u₀ = v₀
        · rw [heq, sub_self, abs_zero]; positivity
        · set a_m := min u₀ v₀
          set b_m := max u₀ v₀
          have hab : a_m < b_m := min_lt_max.2 heq
          have hmvt := exists_hasDerivAt_eq_slope (fun t => Q.eval t)
            (fun t => (Polynomial.derivative Q).eval t) hab
            hQ_cont.continuousOn (fun t _ => Q.hasDerivAt t)
          obtain ⟨ξ, ⟨hξa, hξb⟩, hslope⟩ := hmvt
          have hξ_abs : |ξ| ≤ 9 / 10 := by
            have hv_abs : |v₀| ≤ 9 / 10 := by
              have h1 := abs_sub_abs_le_abs_sub v₀ u₀
              rw [abs_sub_comm] at h1
              have h2 : 1 / (2 * (L : ℝ)) ≤ 1 / 200 :=
                div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
              linarith [hu₀_int]
            rw [abs_le]
            have ha_lo : -(9 / 10 : ℝ) ≤ a_m := le_min (by linarith [(abs_lt.1 hu₀_int).1])
              (by linarith [(abs_le.1 hv_abs).1])
            have hb_hi : b_m ≤ 9 / 10 := max_le (by linarith [(abs_lt.1 hu₀_int).2])
              (by linarith [(abs_le.1 hv_abs).2])
            exact ⟨by linarith, by linarith⟩
          have hξ_Icc : ξ ∈ Set.Icc (-1 : ℝ) 1 :=
            ⟨by linarith [(abs_le.1 hξ_abs).1], by linarith [(abs_le.1 hξ_abs).2]⟩
          have hbern := Polynomial.sqrt_mul_abs_eval_derivative_le hQ_deg hM_bound hξ_Icc
          have hsqrt_ge : 1 / 3 ≤ Real.sqrt (1 - ξ ^ 2) := by
            have h13 : (1 / 3 : ℝ) = Real.sqrt (1 / 9) := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num
            rw [h13]
            refine Real.sqrt_le_sqrt ?_
            have hsq : ξ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg ξ) hξ_abs 2
            nlinarith only [hsq]
          have hderiv_le : |(Polynomial.derivative Q).eval ξ| ≤
              3 * (((3 * D + 2 : ℕ) : ℝ) * M) := by
            have h1 : (1 / 3 : ℝ) * |(Polynomial.derivative Q).eval ξ| ≤
                Real.sqrt (1 - ξ ^ 2) * |(Polynomial.derivative Q).eval ξ| :=
              mul_le_mul_of_nonneg_right hsqrt_ge (abs_nonneg _)
            linarith only [h1, hbern]
          have hgap_eq : b_m - a_m = |u₀ - v₀| := by
            dsimp only [a_m, b_m]; rcases le_total u₀ v₀ with h | h
            · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
            · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]
          have hnum_eq : |Q.eval b_m - Q.eval a_m| = |Q.eval u₀ - Q.eval v₀| := by
            dsimp only [a_m, b_m]; rcases le_total u₀ v₀ with h | h
            · rw [max_eq_right h, min_eq_left h, abs_sub_comm]
            · rw [max_eq_left h, min_eq_right h]
          have hmul_eq : Q.eval b_m - Q.eval a_m =
              (Polynomial.derivative Q).eval ξ * (b_m - a_m) := by
            rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hab.ne')]
          calc |Q.eval u₀ - Q.eval v₀| = |Q.eval b_m - Q.eval a_m| := hnum_eq.symm
            _ = |(Polynomial.derivative Q).eval ξ| * |u₀ - v₀| := by
                rw [hmul_eq, abs_mul, abs_of_pos (sub_pos.2 hab), hgap_eq]
            _ ≤ (3 * (((3 * D + 2 : ℕ) : ℝ) * M)) * (1 / (2 * (L : ℝ))) :=
                mul_le_mul hderiv_le hv₀_dist (abs_nonneg _) (by positivity)
            _ = (3 * ((3 * D + 2 : ℕ) : ℝ) / (2 * (L : ℝ))) * M := by ring
      have hcoeff : 3 * ((3 * D + 2 : ℕ) : ℝ) / (2 * (L : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hL_R : (119 : ℝ) * ((D : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast hL_ge
        push_cast; linarith only [hL_R]
      have hM_sub : M - 1 ≤ |Q.eval u₀ - Q.eval v₀| := by
        have htri := abs_sub_abs_le_abs_sub (Q.eval u₀) (Q.eval v₀)
        linarith only [htri, hQv₀]
      nlinarith only [hM_sub, hdiff_le, hcoeff, hM_nn]
  have hneg_lt : -(1 / (L : ℝ)) < 0 := neg_lt_zero.2 (one_div_pos.2 hL_pos)
  obtain ⟨ξ, ⟨hξa, hξb⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun t => Q.eval t)
    (fun t => (Polynomial.derivative Q).eval t) hneg_lt
    hQ_cont.continuousOn (fun t _ => Q.hasDerivAt t)
  have hξ_Icc : ξ ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : -(1 : ℝ) ≤ -(1 / (L : ℝ)) := by
      have : 1 / (L : ℝ) ≤ 1 := (div_le_one hL_pos).2 (by linarith only [hL100])
      linarith only [this]
    exact ⟨by linarith only [h1, hξa], by linarith only [hξb]⟩
  have hbern := Polynomial.sqrt_mul_abs_eval_derivative_le hQ_deg hM_bound hξ_Icc
  have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 - ξ ^ 2) := by
    have h12 : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
    rw [h12]
    refine Real.sqrt_le_sqrt ?_
    have hξ_lo : -(1 / 2 : ℝ) ≤ ξ := by
      have : 1 / (L : ℝ) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one two_pos (by linarith only [hL100])
      linarith only [this, hξa]
    nlinarith only [hξ_lo, hξb]
  have hQ_jump_ub : |Q.eval 0 - Q.eval (-(1 / (L : ℝ)))| ≤
      4 * ((3 * D + 2 : ℕ) : ℝ) / (L : ℝ) := by
    have hmul_eq : Q.eval 0 - Q.eval (-(1 / (L : ℝ))) =
        (Polynomial.derivative Q).eval ξ * (1 / (L : ℝ)) := by
      have hdiff : 0 - -(1 / (L : ℝ)) = 1 / (L : ℝ) := by ring
      rw [hslope, hdiff, div_mul_cancel₀ _ (by positivity)]
    have hderiv_le : |(Polynomial.derivative Q).eval ξ| ≤ 4 * ((3 * D + 2 : ℕ) : ℝ) := by
      have h1 : (1 / 2 : ℝ) * |(Polynomial.derivative Q).eval ξ| ≤
          Real.sqrt (1 - ξ ^ 2) * |(Polynomial.derivative Q).eval ξ| :=
        mul_le_mul_of_nonneg_right hsqrt_ge (abs_nonneg _)
      have hDnn : (0 : ℝ) ≤ ((3 * D + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [h1, hbern, hM_le2, hDnn]
    rw [hmul_eq, abs_mul, abs_of_pos (one_div_pos.2 hL_pos)]
    have hmul_ub := mul_le_mul_of_nonneg_right hderiv_le (one_div_pos.2 hL_pos).le
    rw [show 4 * ((3 * D + 2 : ℕ) : ℝ) / (L : ℝ) = 4 * ((3 * D + 2 : ℕ) : ℝ) * (1 / (L : ℝ)) by
      ring]
    exact hmul_ub
  have hQ_jump_lb : 2 / 3 - ((D + 1 : ℕ) : ℝ) / (L : ℝ) ^ 2 ≤
      Q.eval 0 - Q.eval (-(1 / (L : ℝ))) := by
    have hQ0 : Q.eval 0 = r.eval (k : ℝ) := by simp [hQ_eval, hP_eval]
    have hP_neg : P.eval (-(1 / (L : ℝ))) = r.eval ((k - 1 : ℕ) : ℝ) := by
      rw [hP_eval, Nat.cast_sub hk1, Nat.cast_one]
      congr 1; field_simp [hL_pos.ne']; ring
    have hP_neg_abs : |P.eval (-(1 / (L : ℝ)))| ≤ 1 := by
      rw [hP_neg]; exact hr_grid (k - 1) (by omega)
    have hLsq_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL100]
    have hle1 : 1 / (L : ℝ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hL_pos)).2 hLsq_ge1
    have hsq_neg : (-(1 / (L : ℝ))) ^ 2 = 1 / (L : ℝ) ^ 2 := by ring
    have hpow_ge : 1 - ((D + 1 : ℕ) : ℝ) / (L : ℝ) ^ 2 ≤
        (1 - (-(1 / (L : ℝ))) ^ 2) ^ (D + 1) := by
      rw [hsq_neg]
      have hb := one_sub_mul_le_pow_nat hle1 (D + 1)
      have hrew : ((D + 1 : ℕ) : ℝ) * (1 / (L : ℝ) ^ 2) = ((D + 1 : ℕ) : ℝ) / (L : ℝ) ^ 2 := by
        ring
      linarith only [hb, hrew]
    have hpow_le : (1 - (-(1 / (L : ℝ))) ^ 2) ^ (D + 1) ≤ 1 := by
      rw [hsq_neg]
      have hnn : 0 ≤ 1 - 1 / (L : ℝ) ^ 2 := sub_nonneg.2 hle1
      have hsub1 : 1 - 1 / (L : ℝ) ^ 2 ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2 := by positivity
        linarith only [this]
      exact pow_le_one₀ hnn hsub1
    have hpert : |Q.eval (-(1 / (L : ℝ))) - P.eval (-(1 / (L : ℝ)))| ≤
        ((D + 1 : ℕ) : ℝ) / (L : ℝ) ^ 2 := by
      rw [hQ_eval, show P.eval (-(1 / (L : ℝ))) * (1 - (-(1 / (L : ℝ))) ^ 2) ^ (D + 1) -
          P.eval (-(1 / (L : ℝ))) =
          P.eval (-(1 / (L : ℝ))) * ((1 - (-(1 / (L : ℝ))) ^ 2) ^ (D + 1) - 1) by ring, abs_mul]
      have hdiff_abs : |(1 - (-(1 / (L : ℝ))) ^ 2) ^ (D + 1) - 1| ≤
          ((D + 1 : ℕ) : ℝ) / (L : ℝ) ^ 2 := by
        rw [abs_of_nonpos (sub_nonpos.2 hpow_le)]; linarith only [hpow_ge]
      calc |P.eval (-(1 / (L : ℝ)))| * |(1 - (-(1 / (L : ℝ))) ^ 2) ^ (D + 1) - 1|
          ≤ 1 * (((D + 1 : ℕ) : ℝ) / (L : ℝ) ^ 2) :=
            mul_le_mul hP_neg_abs hdiff_abs (abs_nonneg _) zero_le_one
        _ = ((D + 1 : ℕ) : ℝ) / (L : ℝ) ^ 2 := one_mul _
    rw [hQ0]
    linarith only [(abs_le.1 hpert).2, hP_neg, hr_jump]
  have hL_R : (119 : ℝ) * ((D : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hub_lt : 4 * ((3 * D + 2 : ℕ) : ℝ) / (L : ℝ) ≤ 1 / 5 := by
    rw [div_le_iff₀ hL_pos]; push_cast; linarith only [hL_R]
  have hpert_lt : ((D + 1 : ℕ) : ℝ) / (L : ℝ) ^ 2 ≤ 1 / 100 := by
    rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]; push_cast; nlinarith only [hL_R, hL100]
  have habs_lb := le_abs_self (Q.eval 0 - Q.eval (-(1 / (L : ℝ))))
  linarith only [habs_lb, hQ_jump_ub, hQ_jump_lb, hub_lt, hpert_lt]

/-! ### Link 3: Sherstov-style dual composition for full-degree promise outer functions -/

/-- Pure high-degree orthogonality of each Sherstov remainder term `ΦS S` (`#S < K`) for general
block distributions `μ₀, μ₁, μ0b, μ1b`. -/
private theorem promise_phiS_orth {t m D₁ K d₂ : ℕ} (hK_pos : 1 ≤ K) (h2K : 2 * K ≤ D₁)
    (hd2_pos : 1 ≤ d₂)
    {φ : BitString t → ℝ} (hφ_orth : ∀ q ∈ lowDegree ℝ (Fin t) (D₁ - 1), ∑ z, φ z * q z = 0)
    {ψ μ₀ μ₁ μ0b μ1b : BitString m → ℝ}
    (hdiff : ∀ y, μ₁ y - μ₀ y = 2 * ψ y)
    (hψ_orth : ∀ q ∈ lowDegree ℝ (Fin m) (d₂ - 1), ∑ y, ψ y * q y = 0)
    (S : Finset (Fin t)) (hS : #S < K)
    {p : BitString (t * m) → ℝ} (hp : p ∈ lowDegree ℝ (Fin (t * m)) (K * d₂ - 1)) :
    ∑ x : BitString (t * m),
      (∑ z : BitString t, φ z *
        (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
        (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))) * p x = 0 := by
  classical
  let ΦS (x : BitString (t * m)) : ℝ :=
    ∑ z : BitString t, φ z *
      (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
      (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))
  change ∑ x : BitString (t * m), ΦS x * p x = 0
  have hmon (U : Finset (Fin (t * m))) (hU : #U ≤ K * d₂ - 1) :
      ∑ x : BitString (t * m), ΦS x * monomial ℝ U x = 0 := by
    let blockU (i : Fin t) : Finset (Fin m) :=
      univ.filter fun j : Fin m => finProdFinEquiv (i, j) ∈ U
    have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin t))
        (fun i => (blockU i).image fun j => finProdFinEquiv (i, j)) := by
      intro i₁ _ i₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro k hk₁ hk₂
      obtain ⟨j₁, _, rfl⟩ := mem_image.1 hk₁
      obtain ⟨j₂, _, h2⟩ := mem_image.1 hk₂
      exact hne (congrArg Prod.fst (finProdFinEquiv.injective h2)).symm
    have hunion : (univ : Finset (Fin t)).biUnion
        (fun i => (blockU i).image fun j => finProdFinEquiv (i, j)) = U := by
      ext k
      simp only [mem_biUnion, mem_univ, true_and, mem_image, blockU, mem_filter]
      constructor
      · rintro ⟨i, j, hj, rfl⟩; exact hj
      · intro hk
        refine ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2, ?_, ?_⟩
        · rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]; exact hk
        · rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
    have hU_card : ∑ i : Fin t, #(blockU i) = #U := by
      rw [← hunion, card_biUnion hdisj]
      refine sum_congr rfl fun i _ =>
        (card_image_of_injective _ fun j₁ j₂ hj =>
          congrArg Prod.snd (finProdFinEquiv.injective hj)).symm
    have hmon_split (x : BitString (t * m)) :
        monomial ℝ U x = ∏ i : Fin t, monomial ℝ (blockU i) (splitBlock x i) := by
      unfold monomial
      rw [← hunion, prod_biUnion hdisj]
      refine prod_congr rfl fun i _ => ?_
      rw [prod_image fun j₁ _ j₂ _ hj => congrArg Prod.snd (finProdFinEquiv.injective hj)]
      rfl
    let A : Finset (Fin t) := univ.filter fun i : Fin t => d₂ ≤ #(blockU i)
    have hA_lt : #A < K := by
      have hsum_A : #A * d₂ ≤ #U := by
        calc #A * d₂ = ∑ _i ∈ A, d₂ := by simp
          _ ≤ ∑ i ∈ A, #(blockU i) := sum_le_sum fun i hi => (mem_filter.1 hi).2
          _ ≤ ∑ i : Fin t, #(blockU i) := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = #U := hU_card
      have hKd2 : 1 ≤ K * d₂ := Nat.mul_pos hK_pos hd2_pos
      exact Nat.lt_of_mul_lt_mul_right (by omega : #A * d₂ < K * d₂)
    let F (i : Fin t) (b : Bool) : ℝ :=
      if i ∈ S then
        ∑ y : BitString m, (if b then μ1b y else μ0b y) * monomial ℝ (blockU i) y
      else
        ∑ y : BitString m, (if b then μ₁ y else μ₀ y) * monomial ℝ (blockU i) y
    have hfactor : ∑ x : BitString (t * m), ΦS x * monomial ℝ U x =
        ∑ z : BitString t, φ z * ∏ i : Fin t, F i (z i) := by
      have hswap : ∑ x : BitString (t * m), ΦS x * monomial ℝ U x =
          ∑ z : BitString t, φ z *
            ∑ x : BitString (t * m),
              (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
              (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) *
              monomial ℝ U x := by
        dsimp only [ΦS]
        simp_rw [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
      rw [hswap]
      refine sum_congr rfl fun z _ => congrArg (φ z * ·) ?_
      rw [Fintype.sum_equiv (bitStringMulEquiv t m) _
        (fun xs => ∏ i : Fin t,
          (if i ∈ S then (if z i then μ1b (xs i) else μ0b (xs i))
           else (if z i then μ₁ (xs i) else μ₀ (xs i))) * monomial ℝ (blockU i) (xs i))]
      · rw [← Fintype.prod_sum (fun (i : Fin t) (y : BitString m) =>
          (if i ∈ S then (if z i then μ1b y else μ0b y)
           else (if z i then μ₁ y else μ₀ y)) * monomial ℝ (blockU i) y)]
        refine prod_congr rfl fun i _ => ?_
        dsimp only [F]; split_ifs <;> rfl
      · intro x
        rw [hmon_split x]
        have hmerge :
            (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
            (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) =
            ∏ i : Fin t,
              if i ∈ S then (if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i))
              else (if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) := by
          rw [← prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin t))) (p := (· ∈ S))]
          congr 1
          · rw [filter_mem_eq_inter, univ_inter]
            exact prod_congr rfl fun i hi => by simp [hi]
          · have hsdiff : (univ.filter fun i : Fin t => i ∉ S) = univ \ S := by ext i; simp
            rw [hsdiff]
            exact prod_congr rfl fun i hi => by simp [(mem_sdiff.1 hi).2]
        rw [hmerge, ← prod_mul_distrib]; rfl
    have hF_const (i : Fin t) (hi : i ∉ S ∪ A) : F i true = F i false := by
      have hniS : i ∉ S := fun h => hi (mem_union_left A h)
      have hniA : i ∉ A := fun h => hi (mem_union_right S h)
      have hdeg : #(blockU i) ≤ d₂ - 1 := by
        simp only [A, mem_filter, mem_univ, true_and, not_le] at hniA; omega
      have horth_i : ∑ y : BitString m, ψ y * monomial ℝ (blockU i) y = 0 :=
        hψ_orth _ (monomial_mem_lowDegree hdeg)
      have hsub0 : ∑ y : BitString m, μ₁ y * monomial ℝ (blockU i) y -
          ∑ y : BitString m, μ₀ y * monomial ℝ (blockU i) y = 0 := by
        rw [← sum_sub_distrib]
        have hterm (y : BitString m) :
            μ₁ y * monomial ℝ (blockU i) y - μ₀ y * monomial ℝ (blockU i) y =
            2 * (ψ y * monomial ℝ (blockU i) y) := by
          calc μ₁ y * monomial ℝ (blockU i) y - μ₀ y * monomial ℝ (blockU i) y
              = (μ₁ y - μ₀ y) * monomial ℝ (blockU i) y := by ring
            _ = (2 * ψ y) * monomial ℝ (blockU i) y := by rw [hdiff y]
            _ = 2 * (ψ y * monomial ℝ (blockU i) y) := by ring
        simp_rw [hterm, ← mul_sum, horth_i, mul_zero]
      dsimp only [F]
      simp only [hniS, ↓reduceIte, Bool.false_eq_true]
      linarith
    have hpoly_mem : (fun z : BitString t => ∏ i : Fin t, F i (z i)) ∈
        lowDegree ℝ (Fin t) (D₁ - 1) := by
      have hsplit_prod (z : BitString t) :
          (∏ i : Fin t, F i (z i)) =
            (∏ i ∈ univ \ (S ∪ A), F i false) * ∏ i ∈ S ∪ A, F i (z i) := by
        rw [← prod_sdiff (subset_univ (S ∪ A))]
        congr 1
        exact prod_congr rfl fun i hi => by
          cases hzi : z i
          · rfl
          · exact hF_const i (mem_sdiff.1 hi).2
      have heq_fn : (fun z : BitString t => ∏ i : Fin t, F i (z i)) =
          (∏ i ∈ univ \ (S ∪ A), F i false) • fun z => ∏ i ∈ S ∪ A, F i (z i) := by
        funext z; exact hsplit_prod z
      rw [heq_fn]
      refine Submodule.smul_mem _ _ ?_
      have hdeg_le : #(S ∪ A) ≤ D₁ - 1 := by have := card_union_le S A; omega
      refine lowDegree_mono hdeg_le ?_
      have hprod_mem : ∀ T : Finset (Fin t),
          (fun z : BitString t => ∏ i ∈ T, F i (z i)) ∈ lowDegree ℝ (Fin t) #T := by
        intro T
        induction T using Finset.induction_on with
        | empty => simpa using const_mem_lowDegree (R := ℝ) (ι := Fin t) 0 (1 : ℝ)
        | insert i T hi ih =>
          rw [card_insert_of_notMem hi]
          have hfac_mem : (fun z : BitString t => F i (z i)) ∈ lowDegree ℝ (Fin t) 1 := by
            have hlin : (fun z : BitString t => F i (z i)) =
                (fun _ => F i false) + (F i true - F i false) • monomial ℝ {i} := by
              funext z
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, monomial_singleton]
              cases z i <;> simp
            rw [hlin]
            exact Submodule.add_mem _ (const_mem_lowDegree 1 _)
              (Submodule.smul_mem _ _ (monomial_mem_lowDegree (by simp)))
          have hmul_eq : (fun z : BitString t => ∏ j ∈ insert i T, F j (z j)) =
              (fun z => F i (z i)) * (fun z => ∏ j ∈ T, F j (z j)) := by
            funext z; simp [prod_insert hi]
          rw [hmul_eq, Nat.add_comm]
          exact mul_mem_lowDegree hfac_mem ih
      exact hprod_mem (S ∪ A)
    rw [hfactor]
    exact hφ_orth _ hpoly_mem
  induction hp using Submodule.span_induction with
  | mem _ h => obtain ⟨U, hU, rfl⟩ := h; exact hmon U hU
  | zero => simp
  | add p₁ p₂ _ _ ih₁ ih₂ =>
    calc ∑ x, ΦS x * (p₁ + p₂) x
        = (∑ x, ΦS x * p₁ x) + ∑ x, ΦS x * p₂ x := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => mul_add _ _ _
      _ = 0 := by rw [ih₁, ih₂, add_zero]
  | smul a q _ ih =>
    calc ∑ x, ΦS x * (a • q) x
        = a * ∑ x, ΦS x * q x := by
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 0 := by rw [ih, mul_zero]

/-- `L₁` bound for each remainder term `ΦS S`. -/
private theorem promise_phiS_l1_le {t m : ℕ} {η : ℝ}
    {φ : BitString t → ℝ} (hφ_norm : ∑ z, |φ z| = 1)
    {μ₀ μ₁ μ0b μ1b : BitString m → ℝ}
    (hμ0_nn : ∀ y, 0 ≤ μ₀ y) (hμ1_nn : ∀ y, 0 ≤ μ₁ y)
    (hμ0b_nn : ∀ y, 0 ≤ μ0b y) (hμ1b_nn : ∀ y, 0 ≤ μ1b y)
    (hμ0_sum : ∑ y, μ₀ y = 1) (hμ1_sum : ∑ y, μ₁ y = 1)
    (hμ0b_sum : ∑ y, μ0b y = η) (hμ1b_sum : ∑ y, μ1b y = η)
    (S : Finset (Fin t)) :
    ∑ x : BitString (t * m),
      |∑ z : BitString t, φ z *
        (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
        (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))| ≤
      η ^ #S := by
  classical
  calc ∑ x : BitString (t * m),
        |∑ z : BitString t, φ z *
          (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
          (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))|
      ≤ ∑ x : BitString (t * m), ∑ z : BitString t, |φ z| *
          (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
          (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) := by
        refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
        have hp1 : 0 ≤ ∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i) :=
          prod_nonneg fun i _ => by cases z i <;> simp [hμ0b_nn, hμ1b_nn]
        have hp2 : 0 ≤ ∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i) :=
          prod_nonneg fun i _ => by cases z i <;> simp [hμ0_nn, hμ1_nn]
        rw [abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp2]
    _ = ∑ z : BitString t, |φ z| *
          ∑ x : BitString (t * m),
            (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
            (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) := by
        rw [sum_comm]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by ring
    _ = ∑ z : BitString t, |φ z| * η ^ #S := by
        refine sum_congr rfl fun z _ => congrArg (|φ z| * ·) ?_
        rw [Fintype.sum_equiv (bitStringMulEquiv t m) _
          (fun xs => ∏ i : Fin t,
            if i ∈ S then (if z i then μ1b (xs i) else μ0b (xs i))
            else (if z i then μ₁ (xs i) else μ₀ (xs i)))]
        · rw [← Fintype.prod_sum (fun (i : Fin t) (y : BitString m) =>
            if i ∈ S then (if z i then μ1b y else μ0b y)
            else (if z i then μ₁ y else μ₀ y))]
          rw [← prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin t))) (p := (· ∈ S))]
          have h1 : ∏ i ∈ univ.filter (· ∈ S),
              ∑ y : BitString m,
                (if i ∈ S then (if z i then μ1b y else μ0b y)
                 else (if z i then μ₁ y else μ₀ y)) = η ^ #S := by
            rw [filter_mem_eq_inter, univ_inter]
            calc ∏ i ∈ S, ∑ y : BitString m,
                  (if i ∈ S then (if z i then μ1b y else μ0b y)
                   else (if z i then μ₁ y else μ₀ y))
                = ∏ _i ∈ S, η := prod_congr rfl fun i hi => by
                    simp only [hi, ↓reduceIte]; cases z i <;> simp [hμ0b_sum, hμ1b_sum]
              _ = η ^ #S := by simp
          have h2 : ∏ i ∈ univ.filter (fun i : Fin t => i ∉ S),
              ∑ y : BitString m,
                (if i ∈ S then (if z i then μ1b y else μ0b y)
                 else (if z i then μ₁ y else μ₀ y)) = 1 := by
            refine prod_eq_one fun i hi => ?_
            have hni : i ∉ S := (mem_filter.1 hi).2
            simp only [hni, ↓reduceIte]; cases z i <;> simp [hμ0_sum, hμ1_sum]
          rw [h1, h2, mul_one]
        · intro x
          rw [← prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin t))) (p := (· ∈ S))]
          congr 1
          · rw [filter_mem_eq_inter, univ_inter]
            exact prod_congr rfl fun i hi => by simp [hi, bitStringMulEquiv_apply]
          · have hsdiff : (univ.filter fun i : Fin t => i ∉ S) = univ \ S := by ext i; simp
            rw [hsdiff]
            exact prod_congr rfl fun i hi => by
              simp [(mem_sdiff.1 hi).2, bitStringMulEquiv_apply]
    _ = η ^ #S := by rw [← sum_mul, hφ_norm, one_mul]

/-- Rejecting composed promise predicate `(P0, P1) ∘ (G0, G1)` on `t * N` bits. -/
@[expose] def promiseComp0 {t N : ℕ} (P0 : BitString t → Prop)
    (G0 G1 : BitString N → Prop) (x : BitString (t * N)) : Prop :=
  ∃ z : BitString t, (∀ i, if z i then G1 (splitBlock x i) else G0 (splitBlock x i)) ∧ P0 z

/-- Accepting composed promise predicate `(P0, P1) ∘ (G0, G1)` on `t * N` bits. -/
@[expose] def promiseComp1 {t N : ℕ} (P1 : BitString t → Prop)
    (G0 G1 : BitString N → Prop) (x : BitString (t * N)) : Prop :=
  ∃ z : BitString t, (∀ i, if z i then G1 (splitBlock x i) else G0 (splitBlock x i)) ∧ P1 z

/-- Direct 1-bit monotone projection lower bound for composed promise functions (handles small
outer dimension `t`). -/
theorem promiseApproxDegree_le_of_monotone_edge {t N D_Q : ℕ}
    {P0 P1 : BitString t → Prop} {G0 G1 : BitString N → Prop}
    (hedge : ∃ (z₀ : BitString t) (i₀ : Fin t),
      z₀ i₀ = false ∧ P0 z₀ ∧ P1 (Function.update z₀ i₀ true))
    {Q : BitString (t * N) → ℝ} (hQ_mem : Q ∈ lowDegree ℝ (Fin (t * N)) D_Q)
    (hQ_pa : IsPromiseApprox (promiseComp0 P0 G0 G1) (promiseComp1 P1 G0 G1) (1 / 3) Q) :
    promiseApproxDegree G0 G1 (1 / 3) ≤ D_Q := by
  classical
  by_cases hG0 : ∃ y₀, G0 y₀
  · by_cases hG1 : ∃ y₁, G1 y₁
    · obtain ⟨y₀, hy₀⟩ := hG0
      obtain ⟨y₁, hy₁⟩ := hG1
      obtain ⟨z₀, i₀, hz₀_false, hP0z, hP1z⟩ := hedge
      let φ : BitString N → BitString (t * N) := fun y =>
        joinBlock fun i => if i = i₀ then y else if z₀ i then y₁ else y₀
      have hφ_deg : ∀ k : Fin (t * N),
          (fun y : BitString N => bitVal ℝ (φ y k)) ∈ lowDegree ℝ (Fin N) 1 := by
        intro k
        set p := finProdFinEquiv.symm k
        have heq : (fun y : BitString N => bitVal ℝ (φ y k)) =
            if p.1 = i₀ then monomial ℝ {p.2}
            else fun _ => bitVal ℝ (if z₀ p.1 then y₁ p.2 else y₀ p.2) := by
          funext y
          have hfk : φ y k = (if p.1 = i₀ then y else if z₀ p.1 then y₁ else y₀) p.2 := by
            change (if (finProdFinEquiv.symm k).1 = i₀ then y
              else if z₀ (finProdFinEquiv.symm k).1 then y₁ else y₀)
              (finProdFinEquiv.symm k).2 = _
            rfl
          rw [hfk]
          by_cases hpi : p.1 = i₀
          · simp only [hpi, ↓reduceIte, monomial_singleton]
          · simp only [hpi, ↓reduceIte]; cases z₀ p.1 <;> rfl
        rw [heq]
        by_cases hpi : p.1 = i₀
        · simp only [hpi, ↓reduceIte]; exact monomial_mem_lowDegree (by simp)
        · simp only [hpi, ↓reduceIte]; exact const_mem_lowDegree 1 _
      have hcomp_mem : (fun y => Q (φ y)) ∈ lowDegree ℝ (Fin N) D_Q :=
        comp_mem_lowDegree hφ_deg hQ_mem
      refine promiseApproxDegree_le_of_mem_lowDegree hcomp_mem
        ⟨fun y => hQ_pa.1 (φ y), fun y hy => hQ_pa.2.1 (φ y) ?_, fun y hy => hQ_pa.2.2 (φ y) ?_⟩
      · refine ⟨z₀, fun i => ?_, hP0z⟩
        have hblk : splitBlock (φ y) i = if i = i₀ then y else if z₀ i then y₁ else y₀ :=
          splitBlock_joinBlock _ i
        rw [hblk]
        by_cases hi : i = i₀
        · subst hi; simp [hz₀_false, hy]
        · simp only [hi, ↓reduceIte]; cases z₀ i <;> simp [hy₀, hy₁]
      · refine ⟨Function.update z₀ i₀ true, fun i => ?_, hP1z⟩
        have hblk : splitBlock (φ y) i = if i = i₀ then y else if z₀ i then y₁ else y₀ :=
          splitBlock_joinBlock _ i
        rw [hblk]
        by_cases hi : i = i₀
        · subst hi; simp [hy]
        · simp only [hi, ↓reduceIte, Function.update_of_ne hi]; cases z₀ i <;> simp [hy₀, hy₁]
    · push Not at hG1
      have h0 : promiseApproxDegree G0 G1 (1 / 3) ≤ 0 :=
        promiseApproxDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 0)
          ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => by norm_num, fun y hy => (hG1 y hy).elim⟩
      omega
  · push Not at hG0
    have h0 : promiseApproxDegree G0 G1 (1 / 3) ≤ 0 :=
      promiseApproxDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 1)
        ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun y hy => (hG0 y hy).elim, fun _ _ => by norm_num⟩
    omega

private theorem promise_ideal_corr_lb {t N : ℕ}
    {P0 P1 : BitString t → Prop} [DecidablePred P0] [DecidablePred P1]
    {G0 G1 : BitString N → Prop}
    {φ : BitString t → ℝ} {μ0g μ1g : BitString N → ℝ} {η : ℝ}
    {Q_tilde : BitString (t * N) → ℝ}
    (hη_lt : η < 1)
    (hφ_norm : ∑ z, |φ z| = 1)
    (hφ_bad_lt :
      ∑ z, (if P1 z then max (-φ z) 0 else if P0 z then max (φ z) 0 else |φ z|) <
      (1 - 2 * (1 / 3 : ℝ)) *
        ∑ z, (if P1 z then max (φ z) 0 else if P0 z then max (-φ z) 0 else 0))
    (hμ0g_nn : ∀ y, 0 ≤ μ0g y) (hμ1g_nn : ∀ y, 0 ≤ μ1g y)
    (hμ0g_sum : ∑ y, μ0g y = 1 - η) (hμ1g_sum : ∑ y, μ1g y = 1 - η)
    (hμ0g_supp : ∀ y, μ0g y ≠ 0 → G0 y) (hμ1g_supp : ∀ y, μ1g y ≠ 0 → G1 y)
    (hQt_abs : ∀ x, |Q_tilde x| ≤ 1)
    (hQt_0 : ∀ x, promiseComp0 P0 G0 G1 x → Q_tilde x ≤ -(5 / 6))
    (hQt_1 : ∀ x, promiseComp1 P1 G0 G1 x → 5 / 6 ≤ Q_tilde x) :
    (3 / 8 : ℝ) * (1 - η) ^ t <
      ∑ x : BitString (t * N),
        (∑ z : BitString t, φ z *
          ∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) *
        Q_tilde x := by
  classical
  have hprod_g_sum (z : BitString t) :
      ∑ x : BitString (t * N),
        (∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) =
      (1 - η) ^ t := by
    rw [Fintype.sum_equiv (bitStringMulEquiv t N) _
      (fun xs => ∏ i : Fin t, if z i then μ1g (xs i) else μ0g (xs i))]
    · rw [← Fintype.prod_sum
        (fun (i : Fin t) (y : BitString N) => if z i then μ1g y else μ0g y)]
      calc ∏ i : Fin t, ∑ y : BitString N, (if z i then μ1g y else μ0g y)
          = ∏ _i : Fin t, (1 - η) :=
              prod_congr rfl fun i _ => by cases z i <;> simp [hμ0g_sum, hμ1g_sum]
        _ = (1 - η) ^ t := by simp
    · intro x; rfl
  have hswap :
      ∑ x : BitString (t * N),
        (∑ z : BitString t, φ z *
          ∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) *
        Q_tilde x =
      ∑ z : BitString t, ∑ x : BitString (t * N),
        φ z * (∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) *
          Q_tilde x := by
    simp_rw [sum_mul]; rw [sum_comm]
  rw [hswap]
  set Good_φ := ∑ z, (if P1 z then max (φ z) 0 else if P0 z then max (-φ z) 0 else 0)
  set Bad_φ := ∑ z, (if P1 z then max (-φ z) 0 else if P0 z then max (φ z) 0 else |φ z|)
  have hBG_φ : Bad_φ + Good_φ = 1 := by
    rw [← hφ_norm, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    split_ifs
    · rcases le_total (φ z) 0 with h | h
      · rw [max_eq_left (by linarith only [h]), max_eq_right h, add_zero, abs_of_nonpos h]
      · rw [max_eq_right (by linarith only [h]), max_eq_left h, zero_add, abs_of_nonneg h]
    · rcases le_total (φ z) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith only [h]), zero_add, abs_of_nonpos h]
      · rw [max_eq_left h, max_eq_right (by linarith only [h]), add_zero, abs_of_nonneg h]
    · rw [add_zero]
  have h56_gt : (3 / 8 : ℝ) < (5 / 6 : ℝ) * Good_φ - Bad_φ := by
    have h3 : Bad_φ < (1 / 3 : ℝ) * Good_φ := by
      simpa only [show (1 : ℝ) - 2 * (1 / 3) = 1 / 3 by norm_num] using hφ_bad_lt
    linarith only [hBG_φ, h3]
  have hper_z (z : BitString t) :
      ((5 / 6 : ℝ) * (if P1 z then max (φ z) 0 else if P0 z then max (-φ z) 0 else 0) -
        (if P1 z then max (-φ z) 0 else if P0 z then max (φ z) 0 else |φ z|)) * (1 - η) ^ t ≤
      ∑ x : BitString (t * N),
        φ z * (∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) *
          Q_tilde x := by
    rw [← hprod_g_sum z, mul_sum]
    refine sum_le_sum fun x _ => ?_
    set w := ∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)
    have hw_nn : 0 ≤ w := prod_nonneg fun i _ => by cases z i <;> simp [hμ0g_nn, hμ1g_nn]
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hmatch : ∀ i, if z i then G1 (splitBlock x i) else G0 (splitBlock x i) := by
        intro i
        have hne : (if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) ≠ 0 :=
          fun h0 => hw0 (prod_eq_zero (mem_univ i) h0)
        cases hzi : z i
        · simp only [hzi, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          exact hμ0g_supp _ hne
        · simp only [hzi, ↓reduceIte] at hne ⊢
          exact hμ1g_supp _ hne
      have hQ_lo := (abs_le.1 (hQt_abs x)).1
      have hQ_hi := (abs_le.1 (hQt_abs x)).2
      by_cases hz1 : P1 z
      · have hQ1 : 5 / 6 ≤ Q_tilde x := hQt_1 x ⟨z, hmatch, hz1⟩
        simp only [hz1, ↓reduceIte]
        rcases le_total (φ z) 0 with hφ | hφ
        · rw [max_eq_right hφ, max_eq_left (by linarith only [hφ])]
          have hmw : φ z * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hφ hw_nn
          nlinarith only [hmw, hQ_hi]
        · rw [max_eq_left hφ, max_eq_right (by linarith only [hφ])]
          have hmw : 0 ≤ φ z * w := mul_nonneg hφ hw_nn
          nlinarith only [hmw, hQ1]
      · by_cases hz0 : P0 z
        · have hQ0 : Q_tilde x ≤ -(5 / 6) := hQt_0 x ⟨z, hmatch, hz0⟩
          simp only [hz1, hz0, ↓reduceIte]
          rcases le_total (φ z) 0 with hφ | hφ
          · rw [max_eq_left (by linarith only [hφ]), max_eq_right hφ]
            have hmw : φ z * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hφ hw_nn
            nlinarith only [hmw, hQ0]
          · rw [max_eq_right (by linarith only [hφ]), max_eq_left hφ]
            have hmw : 0 ≤ φ z * w := mul_nonneg hφ hw_nn
            nlinarith only [hmw, hQ_lo]
        · simp only [hz1, hz0, ↓reduceIte, mul_zero, zero_sub]
          rcases le_total (φ z) 0 with hφ | hφ
          · rw [abs_of_nonpos hφ]
            have hmw : φ z * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hφ hw_nn
            nlinarith only [hmw, hQ_hi]
          · rw [abs_of_nonneg hφ]
            have hmw : 0 ≤ φ z * w := mul_nonneg hφ hw_nn
            nlinarith only [hmw, hQ_lo]
  have hsum_le := sum_le_sum fun z (_ : z ∈ univ) => hper_z z
  rw [← sum_mul, sum_sub_distrib, ← mul_sum] at hsum_le
  exact (mul_lt_mul_of_pos_right h56_gt (pow_pos (by linarith only [hη_lt]) t)).trans_le hsum_le

private theorem promise_tail_corr_ub {t N K : ℕ}
    {φ : BitString t → ℝ} {μ₀ μ₁ μ0b μ1b : BitString N → ℝ} {η : ℝ}
    {Q_tilde : BitString (t * N) → ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hηK : η ^ K ≤ (1 / 32 : ℝ) ^ t)
    (hφ_norm : ∑ z, |φ z| = 1)
    (hμ0_nn : ∀ y, 0 ≤ μ₀ y) (hμ1_nn : ∀ y, 0 ≤ μ₁ y)
    (hμ0b_nn : ∀ y, 0 ≤ μ0b y) (hμ1b_nn : ∀ y, 0 ≤ μ1b y)
    (hμ0_sum : ∑ y, μ₀ y = 1) (hμ1_sum : ∑ y, μ₁ y = 1)
    (hμ0b_sum : ∑ y, μ0b y = η) (hμ1b_sum : ∑ y, μ1b y = η)
    (hQt_abs : ∀ x, |Q_tilde x| ≤ 1) :
    |∑ x : BitString (t * N),
      (∑ S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S), (-1 : ℝ) ^ #S *
        (∑ z : BitString t, φ z *
          (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
          (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)))) *
      Q_tilde x| ≤ (1 / 16 : ℝ) ^ t := by
  classical
  let ΦS (S : Finset (Fin t)) (x : BitString (t * N)) : ℝ :=
    ∑ z : BitString t, φ z *
      (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
      (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))
  let R (x : BitString (t * N)) : ℝ :=
    ∑ S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S), (-1 : ℝ) ^ #S * ΦS S x
  change |∑ x, R x * Q_tilde x| ≤ (1 / 16 : ℝ) ^ t
  calc |∑ x, R x * Q_tilde x|
      ≤ ∑ x, |R x * Q_tilde x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |R x| := sum_le_sum fun x _ => by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hQt_abs x) (abs_nonneg _)).trans_eq (mul_one _)
    _ ≤ ∑ x, ∑ S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S), |ΦS S x| :=
        sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])
    _ = ∑ S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S), ∑ x, |ΦS S x| := sum_comm
    _ ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S), η ^ #S :=
        sum_le_sum fun S _ => promise_phiS_l1_le hφ_norm hμ0_nn hμ1_nn hμ0b_nn hμ1b_nn
          hμ0_sum hμ1_sum hμ0b_sum hμ1b_sum S
    _ ≤ ∑ _S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S), η ^ K :=
        sum_le_sum fun S hS => pow_le_pow_of_le_one hη_pos.le hη_le (mem_filter.1 hS).2
    _ = ((univ.filter fun S : Finset (Fin t) => K ≤ #S).card : ℝ) * η ^ K := by simp
    _ ≤ (2 : ℝ) ^ t * (1 / 32 : ℝ) ^ t := by
        refine mul_le_mul ?_ hηK (pow_nonneg hη_pos.le _) (by positivity)
        have hc : (univ.filter fun S : Finset (Fin t) => K ≤ #S).card ≤ 2 ^ t :=
          (card_filter_le _ _).trans (by simp)
        exact_mod_cast hc
    _ = (1 / 16 : ℝ) ^ t := by rw [← mul_pow]; norm_num

/-- **Link 3B (Sherstov dual composition for full-degree promise outer & promise inner)**:
For every `α > 0`, there exists `C > 0` such that whenever `t ≥ 1`, `(P0, P1)` has
`α * t ≤ promiseApproxDegree P0 P1 (1 / 3)` and either `2 ≤ promiseApproxDegree P0 P1 (1 / 3)`
or `(P0, P1)` has a monotone edge, any degree-`D_Q` `1/3`-promise approximator of
`(P0, P1) ∘ (G0, G1)` satisfies `t * promiseApproxDegree G0 G1 (1 / 3) ≤ C * D_Q`. -/
theorem full_promise_outer_comp_promise_inner {α : ℝ} (hα : 0 < α) :
    ∃ C : ℕ, 0 < C ∧ ∀ {t N D_Q : ℕ}
      {P0 P1 : BitString t → Prop} {G0 G1 : BitString N → Prop},
      1 ≤ t →
      (∀ z, ¬(P0 z ∧ P1 z)) →
      (∀ y, ¬(G0 y ∧ G1 y)) →
      α * (t : ℝ) ≤ (promiseApproxDegree P0 P1 (1 / 3) : ℝ) →
      (2 ≤ promiseApproxDegree P0 P1 (1 / 3) ∨
        ∃ (z₀ : BitString t) (i₀ : Fin t),
          z₀ i₀ = false ∧ P0 z₀ ∧ P1 (Function.update z₀ i₀ true)) →
      ∀ {Q : BitString (t * N) → ℝ}, Q ∈ lowDegree ℝ (Fin (t * N)) D_Q →
        IsPromiseApprox (promiseComp0 P0 G0 G1) (promiseComp1 P1 G0 G1) (1 / 3) Q →
        t * promiseApproxDegree G0 G1 (1 / 3) ≤ C * D_Q := by
  classical
  set r : ℕ := Nat.ceil (4 / α) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hr_ge : 4 / α ≤ (r : ℝ) := (Nat.le_ceil _).trans (by dsimp only [r]; push_cast; linarith)
  set η : ℝ := (1 / 32 : ℝ) ^ r
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 32 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr_pos).trans_eq (pow_one _)
  set ε_g : ℝ := (1 - η / 2) / 2
  have hεg_pos : 0 < ε_g := by dsimp only [ε_g]; linarith
  have hεg_lt : ε_g < 1 / 2 := by dsimp only [ε_g]; linarith
  obtain ⟨c_g, hc_g, hred_g⟩ := promiseApproxDegree_error_reduction hεg_pos hεg_lt
  obtain ⟨c_boost, hc_boost, hboost⟩ := promise_error_reduction_log (ε₁ := 1 / 3)
    (by norm_num) (by norm_num)
  set B_boost : ℕ := c_boost * (Nat.ceil (Real.log (1 / (1 / 12 : ℝ))) + 1)
  have hB_pos : 0 < B_boost := by positivity
  set T₀ : ℕ := Nat.ceil (2 / α) + 1
  refine ⟨max T₀ (4 * r * c_g * B_boost), by positivity,
    fun {t N D_Q P0 P1 G0 G1} ht hdisjP hdisjG hdegP hedge {Q} hQ_mem hQ_pa => ?_⟩
  set D₁ := promiseApproxDegree P0 P1 (1 / 3)
  rcases lt_or_ge D₁ 2 with hD1_lt | hD1_ge
  · have hmon : ∃ (z₀ : BitString t) (i₀ : Fin t),
        z₀ i₀ = false ∧ P0 z₀ ∧ P1 (Function.update z₀ i₀ true) :=
      hedge.resolve_left (by omega)
    have ht_le : t ≤ T₀ := by
      have h1 : α * (t : ℝ) ≤ 1 := hdegP.trans (by exact_mod_cast (show D₁ ≤ 1 by omega))
      have h2 : (t : ℝ) ≤ 1 / α := (le_div_iff₀ hα).2 (by linarith)
      have h3 : 2 / α ≤ (T₀ : ℝ) := (Nat.le_ceil _).trans (by dsimp only [T₀]; push_cast; linarith)
      have h4 : (t : ℝ) ≤ (T₀ : ℝ) := by
        have : 1 / α ≤ 2 / α := div_le_div_of_nonneg_right (by norm_num) hα.le
        linarith
      exact_mod_cast h4
    have hproj := promiseApproxDegree_le_of_monotone_edge hmon hQ_mem hQ_pa
    calc t * promiseApproxDegree G0 G1 (1 / 3) ≤ T₀ * D_Q := Nat.mul_le_mul ht_le hproj
      _ ≤ max T₀ (4 * r * c_g * B_boost) * D_Q := Nat.mul_le_mul_right _ (le_max_left _ _)
  set K : ℕ := D₁ / 2
  have hK_pos : 1 ≤ K := by omega
  have h2K : 2 * K ≤ D₁ := by omega
  have h4K : D₁ ≤ 4 * K := by omega
  have hrK_ge_t : t ≤ r * K := by
    have h1 : (t : ℝ) ≤ (r : ℝ) * (K : ℝ) := by
      have h4KR : (D₁ : ℝ) ≤ 4 * (K : ℝ) := by exact_mod_cast h4K
      have hmul : 4 * (t : ℝ) ≤ (r : ℝ) * (α * (t : ℝ)) := by
        have := (div_le_iff₀ hα).1 hr_ge
        nlinarith only [this, show (0 : ℝ) ≤ t by positivity]
      nlinarith only [hmul, hdegP, h4KR]
    exact_mod_cast h1
  set d₂ := promiseApproxDegree G0 G1 ε_g
  rcases Nat.eq_zero_or_pos d₂ with hd2_0 | hd2_pos
  · have hg0 : promiseApproxDegree G0 G1 (1 / 3) = 0 := by
      have h1 : promiseApproxDegree G0 G1 (1 / 3) ≤ c_g * d₂ := hred_g hdisjG
      rw [hd2_0, mul_zero] at h1
      exact Nat.le_zero.1 h1
    rw [hg0, mul_zero]; exact Nat.zero_le _
  obtain ⟨Q', hQ'_mem, hQ'_pa⟩ := hboost (ε₂ := 1 / 12) (by norm_num) hQ_mem hQ_pa
  let Q_tilde : BitString (t * N) → ℝ := fun x => 2 * Q' x - 1
  have hQt_mem : Q_tilde ∈ lowDegree ℝ (Fin (t * N)) (B_boost * D_Q) := by
    have hrew : Q_tilde = (2 : ℝ) • Q' - fun _ => (1 : ℝ) := by
      funext x; simp [Q_tilde]
    rw [hrew]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hQ'_mem) (const_mem_lowDegree _ _)
  have hQt_abs (x : BitString (t * N)) : |Q_tilde x| ≤ 1 := by
    rw [abs_le]; dsimp only [Q_tilde]; constructor <;> linarith [(hQ'_pa.1 x).1, (hQ'_pa.1 x).2]
  have hQt_0 (x : BitString (t * N)) (hx : promiseComp0 P0 G0 G1 x) : Q_tilde x ≤ -(5 / 6) := by
    dsimp only [Q_tilde]; linarith [hQ'_pa.2.1 x hx]
  have hQt_1 (x : BitString (t * N)) (hx : promiseComp1 P1 G0 G1 x) : 5 / 6 ≤ Q_tilde x := by
    dsimp only [Q_tilde]; linarith [hQ'_pa.2.2 x hx]
  have hnoP : ¬∃ p ∈ lowDegree ℝ (Fin t) (D₁ - 1), IsPromiseApprox P0 P1 (1 / 3) p := by
    rintro ⟨p, hp, hpa⟩
    have := promiseApproxDegree_le_of_mem_lowDegree hp hpa
    omega
  have hnoG : ¬∃ p ∈ lowDegree ℝ (Fin N) (d₂ - 1), IsPromiseApprox G0 G1 ε_g p := by
    rintro ⟨p, hp, hpa⟩
    have := promiseApproxDegree_le_of_mem_lowDegree hp hpa
    omega
  obtain ⟨φ, hφ_norm, hφ_orth, hφ_bad_lt⟩ :=
    exists_promise_dual hdisjP (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) hnoP
  obtain ⟨ψ, hψ_norm, hψ_orth, hψ_bad_lt⟩ :=
    exists_promise_dual hdisjG hεg_pos hεg_lt hnoG
  have hψ_bal : ∑ y, ψ y = 0 := by
    simpa using hψ_orth (fun _ => (1 : ℝ)) (const_mem_lowDegree _ 1)
  set μ₀ := dualNegDist ψ
  set μ₁ := dualPosDist ψ
  have hμ0_nn : ∀ y, 0 ≤ μ₀ y := dualNegDist_nonneg ψ
  have hμ1_nn : ∀ y, 0 ≤ μ₁ y := dualPosDist_nonneg ψ
  have hμ0_sum : ∑ y, μ₀ y = 1 := sum_dualNegDist hψ_norm hψ_bal
  have hμ1_sum : ∑ y, μ₁ y = 1 := sum_dualPosDist hψ_norm hψ_bal
  set Bad_ψ := ∑ y, (if G1 y then max (-ψ y) 0 else if G0 y then max (ψ y) 0 else |ψ y|)
  set Good_ψ := ∑ y, (if G1 y then max (ψ y) 0 else if G0 y then max (-ψ y) 0 else 0)
  have hBG_ψ : Bad_ψ + Good_ψ = 1 := by
    rw [← hψ_norm, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs
    · rcases le_total (ψ y) 0 with h | h
      · rw [max_eq_left (by linarith only [h]), max_eq_right h, add_zero, abs_of_nonpos h]
      · rw [max_eq_right (by linarith only [h]), max_eq_left h, zero_add, abs_of_nonneg h]
    · rcases le_total (ψ y) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith only [h]), zero_add, abs_of_nonpos h]
      · rw [max_eq_left h, max_eq_right (by linarith only [h]), add_zero, abs_of_nonneg h]
    · rw [add_zero]
  have hBad_ψ_lt : Bad_ψ < η / 2 := by
    have hBad_nn : 0 ≤ Bad_ψ := sum_nonneg fun y _ => by
      split_ifs
      · exact le_max_right _ _
      · exact le_max_right _ _
      · exact abs_nonneg _
    have h12 : 1 - 2 * ε_g = η / 2 := by dsimp only [ε_g]; ring
    rw [h12] at hψ_bad_lt
    nlinarith only [hBG_ψ, hBad_nn, hψ_bad_lt, hη_pos]
  have hμ1_eq (y : BitString N) : μ₁ y = 2 * max (ψ y) 0 := dualPosDist_eq_max ψ y
  have hμ0_eq (y : BitString N) : μ₀ y = 2 * max (-ψ y) 0 := dualNegDist_eq_max ψ y
  set p₁ : ℝ := ∑ y, if G1 y then μ₁ y else 0
  set p₀ : ℝ := ∑ y, if G0 y then μ₀ y else 0
  have hp1_gt : 1 - η < p₁ := by
    have hcomp : 1 - p₁ = ∑ y, if G1 y then 0 else μ₁ y := by
      rw [← hμ1_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => by split_ifs <;> ring
    have hle : ∑ y, (if G1 y then 0 else μ₁ y) ≤ 2 * Bad_ψ := by
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [hμ1_eq y]
      split_ifs
      · linarith only [le_max_right (-ψ y) (0 : ℝ)]
      · exact le_rfl
      · have hle_abs : max (ψ y) 0 ≤ |ψ y| := max_le (le_abs_self _) (abs_nonneg _)
        linarith only [hle_abs]
    linarith only [hcomp, hle, hBad_ψ_lt]
  have hp0_gt : 1 - η < p₀ := by
    have hcomp : 1 - p₀ = ∑ y, if G0 y then 0 else μ₀ y := by
      rw [← hμ0_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => by split_ifs <;> ring
    have hle : ∑ y, (if G0 y then 0 else μ₀ y) ≤ 2 * Bad_ψ := by
      rw [mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [hμ0_eq y]
      by_cases hy1 : G1 y
      · have hy0 : ¬G0 y := fun h => hdisjG y ⟨h, hy1⟩
        simp only [hy0, hy1, ↓reduceIte]; exact le_rfl
      · by_cases hy0 : G0 y
        · simp only [hy0, hy1, ↓reduceIte]; linarith only [le_max_right (ψ y) (0 : ℝ)]
        · simp only [hy0, hy1, ↓reduceIte]
          have hle_abs : max (-ψ y) 0 ≤ |ψ y| := max_le (neg_le_abs _) (abs_nonneg _)
          linarith only [hle_abs]
    linarith only [hcomp, hle, hBad_ψ_lt]
  have hp1_pos : 0 < p₁ := by linarith only [hp1_gt, hη_le]
  have hp0_pos : 0 < p₀ := by linarith only [hp0_gt, hη_le]
  let μ1g (y : BitString N) : ℝ := if G1 y then ((1 - η) / p₁) * μ₁ y else 0
  let μ0g (y : BitString N) : ℝ := if G0 y then ((1 - η) / p₀) * μ₀ y else 0
  let μ1b (y : BitString N) : ℝ := μ₁ y - μ1g y
  let μ0b (y : BitString N) : ℝ := μ₀ y - μ0g y
  have hμ1g_nn (y : BitString N) : 0 ≤ μ1g y := by
    dsimp only [μ1g]; split_ifs
    · exact mul_nonneg (div_nonneg (by linarith only [hη_le]) hp1_pos.le) (hμ1_nn y)
    · exact le_rfl
  have hμ0g_nn (y : BitString N) : 0 ≤ μ0g y := by
    dsimp only [μ0g]; split_ifs
    · exact mul_nonneg (div_nonneg (by linarith only [hη_le]) hp0_pos.le) (hμ0_nn y)
    · exact le_rfl
  have hμ1b_nn (y : BitString N) : 0 ≤ μ1b y := by
    dsimp only [μ1b, μ1g]; split_ifs
    · have : (1 - η) / p₁ ≤ 1 := (div_le_one hp1_pos).2 hp1_gt.le
      nlinarith only [this, hμ1_nn y]
    · linarith only [hμ1_nn y]
  have hμ0b_nn (y : BitString N) : 0 ≤ μ0b y := by
    dsimp only [μ0b, μ0g]; split_ifs
    · have : (1 - η) / p₀ ≤ 1 := (div_le_one hp0_pos).2 hp0_gt.le
      nlinarith only [this, hμ0_nn y]
    · linarith only [hμ0_nn y]
  have hμ1g_sum : ∑ y, μ1g y = 1 - η := by
    have hrew : ∑ y, μ1g y = ((1 - η) / p₁) * p₁ := by
      rw [mul_sum]; refine sum_congr rfl fun y _ => by dsimp only [μ1g]; split_ifs <;> ring
    rw [hrew, div_mul_cancel₀ _ hp1_pos.ne']
  have hμ0g_sum : ∑ y, μ0g y = 1 - η := by
    have hrew : ∑ y, μ0g y = ((1 - η) / p₀) * p₀ := by
      rw [mul_sum]; refine sum_congr rfl fun y _ => by dsimp only [μ0g]; split_ifs <;> ring
    rw [hrew, div_mul_cancel₀ _ hp0_pos.ne']
  have hμ1b_sum : ∑ y, μ1b y = η := by
    simp only [μ1b, sum_sub_distrib, hμ1_sum, hμ1g_sum]; ring
  have hμ0b_sum : ∑ y, μ0b y = η := by
    simp only [μ0b, sum_sub_distrib, hμ0_sum, hμ0g_sum]; ring
  let ΦS (S : Finset (Fin t)) (x : BitString (t * N)) : ℝ :=
    ∑ z : BitString t, φ z *
      (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
      (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))
  let Φ_ideal (x : BitString (t * N)) : ℝ :=
    ∑ z : BitString t, φ z *
      ∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)
  have hbinom_expand (x : BitString (t * N)) :
      Φ_ideal x = ∑ S : Finset (Fin t), (-1 : ℝ) ^ #S * ΦS S x := by
    unfold Φ_ideal ΦS
    have hprod_expand (z : BitString t) :
        (∏ i : Fin t, if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) =
        ∑ S : Finset (Fin t), (-1 : ℝ) ^ #S *
          (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
          (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) := by
      have hsub (i : Fin t) :
          (if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i)) =
          (-(if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i))) +
            (if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) := by
        cases z i <;> simp [μ1b, μ0b]
      simp_rw [hsub, prod_add]
      rw [show (univ : Finset (Fin t)).powerset = univ from powerset_univ]
      refine sum_congr rfl fun S _ => by rw [prod_neg]
    calc ∑ z : BitString t, φ z *
          ∏ i : Fin t, (if z i then μ1g (splitBlock x i) else μ0g (splitBlock x i))
        = ∑ z : BitString t, φ z * ∑ S : Finset (Fin t), (-1 : ℝ) ^ #S *
            (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
            (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) :=
          sum_congr rfl fun z _ => by rw [hprod_expand z]
      _ = ∑ z : BitString t, ∑ S : Finset (Fin t), (-1 : ℝ) ^ #S * (φ z *
            (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
            (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))) :=
          sum_congr rfl fun z _ => by rw [mul_sum]; exact sum_congr rfl fun S _ => by ring
      _ = ∑ S : Finset (Fin t), ∑ z : BitString t, (-1 : ℝ) ^ #S * (φ z *
            (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
            (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i))) :=
          sum_comm
      _ = ∑ S : Finset (Fin t), (-1 : ℝ) ^ #S *
            ∑ z : BitString t, φ z *
              (∏ i ∈ S, if z i then μ1b (splitBlock x i) else μ0b (splitBlock x i)) *
              (∏ i ∈ univ \ S, if z i then μ₁ (splitBlock x i) else μ₀ (splitBlock x i)) :=
          sum_congr rfl fun S _ => (mul_sum ..).symm
  let R (x : BitString (t * N)) : ℝ :=
    ∑ S ∈ univ.filter (fun S : Finset (Fin t) => K ≤ #S), (-1 : ℝ) ^ #S * ΦS S x
  let Ψ (x : BitString (t * N)) : ℝ := Φ_ideal x - R x
  have hΨ_eq (x : BitString (t * N)) :
      Ψ x = ∑ S ∈ univ.filter (fun S : Finset (Fin t) => #S < K), (-1 : ℝ) ^ #S * ΦS S x := by
    dsimp only [Ψ, R]
    rw [hbinom_expand x]
    have hsplit := sum_filter_add_sum_filter_not (s := (univ : Finset (Finset (Fin t))))
      (p := fun S : Finset (Fin t) => #S < K) (f := fun S => (-1 : ℝ) ^ #S * ΦS S x)
    have hnot : (univ.filter fun S : Finset (Fin t) => ¬#S < K) =
        univ.filter fun S : Finset (Fin t) => K ≤ #S := by ext S; simp [not_lt]
    rw [hnot] at hsplit; linarith only [hsplit]
  have hΨ_orth : ∀ p ∈ lowDegree ℝ (Fin (t * N)) (K * d₂ - 1), ∑ x, Ψ x * p x = 0 := by
    intro p hp
    have hsum_Ψ : ∑ x, Ψ x * p x =
        ∑ S ∈ univ.filter (fun S : Finset (Fin t) => #S < K),
          (-1 : ℝ) ^ #S * ∑ x, ΦS S x * p x := by
      simp_rw [hΨ_eq, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    rw [hsum_Ψ]
    refine sum_eq_zero fun S hS => ?_
    rw [promise_phiS_orth hK_pos h2K hd2_pos hφ_orth (dualPosDist_sub_dualNegDist ψ) hψ_orth
      S (mem_filter.1 hS).2 hp, mul_zero]
  have hideal_lb : (3 / 8 : ℝ) * (1 - η) ^ t < ∑ x, Φ_ideal x * Q_tilde x :=
    promise_ideal_corr_lb (by linarith only [hη_le]) hφ_norm hφ_bad_lt
      hμ0g_nn hμ1g_nn hμ0g_sum hμ1g_sum
      (fun y hy => by by_contra h; exact hy (by simp [μ0g, h]))
      (fun y hy => by by_contra h; exact hy (by simp [μ1g, h]))
      hQt_abs hQt_0 hQt_1
  have hηK : η ^ K ≤ (1 / 32 : ℝ) ^ t := by
    calc η ^ K = (1 / 32 : ℝ) ^ (r * K) := by rw [pow_mul]
      _ ≤ (1 / 32 : ℝ) ^ t := pow_le_pow_of_le_one (by norm_num) (by norm_num) hrK_ge_t
  have hR_ub : |∑ x, R x * Q_tilde x| ≤ (1 / 16 : ℝ) ^ t :=
    promise_tail_corr_ub hη_pos (by linarith only [hη_le]) hηK hφ_norm
      hμ0_nn hμ1_nn hμ0b_nn hμ1b_nn hμ0_sum hμ1_sum hμ0b_sum hμ1b_sum hQt_abs
  have hgap_pos : (1 / 16 : ℝ) ^ t < (3 / 8 : ℝ) * (1 - η) ^ t := by
    have hbase : (31 / 32 : ℝ) ^ t ≤ (1 - η) ^ t :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hη_le]) t
    have hpow_strict : (1 / 16 : ℝ) ^ t < (3 / 8 : ℝ) * (31 / 32 : ℝ) ^ t := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      rw [pow_succ, pow_succ]
      have h1 : (1 / 16 : ℝ) ^ k ≤ (31 / 32 : ℝ) ^ k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have hpos : (0 : ℝ) < (31 / 32 : ℝ) ^ k := by positivity
      nlinarith only [h1, hpos]
    linarith only [hbase, hpow_strict]
  have hΨ_pos : 0 < ∑ x, Ψ x * Q_tilde x := by
    have hrew : ∑ x, Ψ x * Q_tilde x = (∑ x, Φ_ideal x * Q_tilde x) - ∑ x, R x * Q_tilde x := by
      simp only [Ψ, sub_mul, sum_sub_distrib]
    rw [hrew]
    linarith only [hideal_lb, (abs_le.1 hR_ub).2, hgap_pos]
  have hKd2_le : K * d₂ ≤ B_boost * D_Q := by
    by_contra hlt
    push Not at hlt
    have hmem' : Q_tilde ∈ lowDegree ℝ (Fin (t * N)) (K * d₂ - 1) :=
      lowDegree_mono (by omega) hQt_mem
    have hzero : ∑ x, Ψ x * Q_tilde x = 0 := hΨ_orth Q_tilde hmem'
    linarith only [hΨ_pos, hzero]
  have hd_inner : promiseApproxDegree G0 G1 (1 / 3) ≤ c_g * d₂ := hred_g hdisjG
  have h1 : t * promiseApproxDegree G0 G1 (1 / 3) ≤ (r * K) * (c_g * d₂) :=
    Nat.mul_le_mul hrK_ge_t hd_inner
  have h2 : (r * K) * (c_g * d₂) = (r * c_g) * (K * d₂) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm K c_g d₂, ← Nat.mul_assoc]
  have h3 : (r * c_g) * (K * d₂) ≤ (r * c_g) * (B_boost * D_Q) :=
    Nat.mul_le_mul_left (r * c_g) hKd2_le
  have h4 : (r * c_g) * (B_boost * D_Q) = (r * c_g * B_boost) * D_Q :=
    (Nat.mul_assoc (r * c_g) B_boost D_Q).symm
  have h5 : r * c_g * B_boost ≤ 4 * r * c_g * B_boost := by
    have h4r : r ≤ 4 * r := Nat.le_mul_of_pos_left r (by decide : 0 < 4)
    exact Nat.mul_le_mul_right B_boost (Nat.mul_le_mul_right c_g h4r)
  have h6 : (r * c_g * B_boost) * D_Q ≤ max T₀ (4 * r * c_g * B_boost) * D_Q :=
    Nat.mul_le_mul_right D_Q (h5.trans (le_max_right T₀ _))
  exact h1.trans ((h2.trans_le h3).trans_eq h4 |>.trans h6)

/-- **Link 3A (Sherstov dual composition for full-degree promise outer & total inner)**:
Corollary of `full_promise_outer_comp_promise_inner` for a total inner Boolean function `g`. -/
theorem full_promise_outer_comp_total_inner {α : ℝ} (hα : 0 < α) :
    ∃ C : ℕ, 0 < C ∧ ∀ {t m D_Q : ℕ} {P0 P1 : BitString t → Prop} (g : BooleanFunction m),
      1 ≤ t →
      (∀ z, ¬(P0 z ∧ P1 z)) →
      α * (t : ℝ) ≤ (promiseApproxDegree P0 P1 (1 / 3) : ℝ) →
      (2 ≤ promiseApproxDegree P0 P1 (1 / 3) ∨
        ∃ (z₀ : BitString t) (i₀ : Fin t),
          z₀ i₀ = false ∧ P0 z₀ ∧ P1 (Function.update z₀ i₀ true)) →
      ∀ {Q : BitString (t * m) → ℝ}, Q ∈ lowDegree ℝ (Fin (t * m)) D_Q →
        IsPromiseApprox (fun x => P0 fun i => g (splitBlock x i))
          (fun x => P1 fun i => g (splitBlock x i)) (1 / 3) Q →
        t * approxDegree (1 / 3) g ≤ C * D_Q := by
  obtain ⟨C, hC, hmain⟩ := full_promise_outer_comp_promise_inner hα
  refine ⟨C, hC, fun {t m D_Q P0 P1} g ht hdisjP hdegP hedge {Q} hQ_mem hQ_pa => ?_⟩
  let G0 : BitString m → Prop := fun y => g y = false
  let G1 : BitString m → Prop := fun y => g y = true
  have hdisjG : ∀ y, ¬(G0 y ∧ G1 y) := fun y ⟨h0, h1⟩ => by
    simp only [G0, G1] at h0 h1; rw [h0] at h1; cases h1
  have hQ_pa' : IsPromiseApprox (promiseComp0 P0 G0 G1) (promiseComp1 P1 G0 G1) (1 / 3) Q := by
    refine ⟨hQ_pa.1, fun x ⟨z, hz, hPz⟩ => hQ_pa.2.1 x ?_, fun x ⟨z, hz, hPz⟩ => hQ_pa.2.2 x ?_⟩
    · have hzeq : (fun i => g (splitBlock x i)) = z := by
        funext i; have hi := hz i; cases hzi : z i <;> simpa [hzi, G0, G1] using hi
      change P0 (fun i => g (splitBlock x i))
      rwa [hzeq]
    · have hzeq : (fun i => g (splitBlock x i)) = z := by
        funext i; have hi := hz i; cases hzi : z i <;> simpa [hzi, G0, G1] using hi
      change P1 (fun i => g (splitBlock x i))
      rwa [hzeq]
  have hbound := hmain ht hdisjP hdisjG hdegP hedge hQ_mem hQ_pa'
  have hadeg_le : approxDegree (1 / 3) g ≤ promiseApproxDegree G0 G1 (1 / 3) := by
    obtain ⟨p, hp, hpa⟩ :=
      exists_mem_lowDegree_promiseApproxDegree hdisjG (by norm_num : (0 : ℝ) ≤ 1 / 3)
    refine approxDegree_le_of_mem_lowDegree hp fun y => ?_
    cases hgy : g y
    · rw [bitVal_false, sub_zero, abs_of_nonneg (hpa.1 y).1]
      exact hpa.2.1 y hgy
    · rw [bitVal_true, abs_of_nonpos (sub_nonpos.2 (hpa.1 y).2)]
      push_cast
      linarith [hpa.2.2 y hgy]
  exact (Nat.mul_le_mul_left t hadeg_le).trans hbound

end Papers.arxiv_2407_08385
