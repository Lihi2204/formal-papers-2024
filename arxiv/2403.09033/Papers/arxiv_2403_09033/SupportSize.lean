module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.BinomialEstimators
public import Papers.arxiv_2403_09033.Defs
public import Papers.arxiv_2403_09033.JacksonNoisePairs
public import Papers.arxiv_2403_09033.MomentMatching
public import Papers.arxiv_2403_09033.PolynomialApprox
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.IID.Occurrence
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sublinear Support-Size Estimation and Sample-Complexity Bounds

This module proves the support-size component of Lemma 6 (`main.tex:605-613`) from Trinh and Yu
(`arXiv:2403.09033`):

## Main definitions

- `empiricalSupportSize`: Empirical distinct-symbol counter `|image x|`.
- `supportSizeEstimator`: Universal finite-sample estimator switching between empirical distinct
  count (when `64 * L / N ≤ 2 / k`) and the exact Bernstein–Chebyshev polynomial estimator
  (`bernsteinCoeff` applied to `suppIndicatorPoly`).

## Main results

- `lemma6_supportSize_upper`: For `k ≥ 2 ^ 320`, `α = 1 / 8`, `γ = 327680`, and any `ε ∈ (0, 1)`,
  using `N = ⌈(γ / ε²) * (k / log k)⌉` samples, `supportSizeEstimator k N` estimates `S(P)` to
  within relative error `< ε` with failure probability `≤ exp (-k ^ α)`.
- `lemma6_supportSize_lower`: Unconditional `Ω(k / log k)` lower bound for constant `ε ≤ 1 / 512`
  via `momentMatching_lower_bound_engine` and `supportSize_jackson_pair`.
- `disproof_supportSize_literal_inv_eps_sq`: Public refutation of the literal `Ω(k / (ε² log k))`
  optimality claim across arbitrarily small `ε → 0⁺` (`main.tex:611`), witnessed by
  `empiricalSupportSize` achieving zero error with probability `≥ 1 - exp (-k ^ (1 / 8))` in
  `O(k (log k + k ^ (1 / 8)))` samples independent of `ε`.
-/

open scoped BigOperators Polynomial
open Cslib.Probability Cslib.Probability.PMF
open Polynomial.Chebyshev

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: Elementary log/rpow helpers and PMF indicator bridge -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma fifteen_le_exp_three : (15 : ℝ) ≤ Real.exp 3 := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  calc (15 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
    _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3

private lemma log_le_mul_rpow {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    Real.log x ≤ a * x ^ (1 / a) := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < x ^ (1 / a) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log (x ^ (1 / a)) = (1 / a) * Real.log x := Real.log_rpow hx0 _
  have hle : (1 / a) * Real.log x ≤ x ^ (1 / a) := by
    linarith [Real.log_le_sub_one_of_pos hu]
  have hmul := mul_le_mul_of_nonneg_left hle ha.le
  rwa [← mul_assoc, mul_one_div_cancel ha.ne', one_mul] at hmul

private lemma log_le_sixteen_rpow {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 16 * x ^ (1 / 16 : ℝ) :=
  log_le_mul_rpow hx (by norm_num)

private lemma two_mul_exp_neg_add_one_le (x : ℝ) :
    2 * Real.exp (-(x + 1)) ≤ Real.exp (-x) := by
  rw [show -(x + 1) = -x + -1 by ring, Real.exp_add, Real.exp_neg 1]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : 2 * (Real.exp 1)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (Real.exp_pos 1)]; linarith
  nlinarith [Real.exp_pos (-x)]

private lemma sum_iid_indicator_eq_toOuterMeasure {α : Type*} [Fintype α] {N : ℕ}
    (P : PMF α) (A : (Fin N → α) → Prop) [DecidablePred A] :
    ∑ x : Fin N → α, (iid P N x).toReal * (if A x then (1 : ℝ) else 0) =
      ((iid P N).toOuterMeasure {x | A x}).toReal := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun x _ => by
    by_cases hx : A x
    · rw [Set.indicator_of_mem hx]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : A x <;> simp [Set.indicator, hx]

private lemma one_sub_pow_le_exp {p : ℝ} (hp1 : p ≤ 1) (N : ℕ) :
    (1 - p) ^ N ≤ Real.exp (-(N : ℝ) * p) := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc (1 - p) ^ N ≤ (Real.exp (-p)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
    _ = Real.exp (-(N : ℝ) * p) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma rpow_ge_of_pow_two_le {k m n : ℕ} {r : ℝ}
    (hk : 2 ^ m ≤ k) (hr : 0 ≤ r) (hmn : (n : ℝ) ≤ (m : ℝ) * r) :
    (2 : ℝ) ^ n ≤ (k : ℝ) ^ r := by
  have hk_r : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk
  calc (2 : ℝ) ^ n
      = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * r) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hmn
    _ = ((2 : ℝ) ^ (m : ℝ)) ^ r := Real.rpow_mul (by norm_num) (m : ℝ) r
    _ = ((2 : ℝ) ^ m) ^ r := by rw [Real.rpow_natCast]
    _ ≤ (k : ℝ) ^ r := Real.rpow_le_rpow (by positivity) hk_r hr

private lemma occurrenceCount_update_eq {α : Type*} [DecidableEq α] {N : ℕ}
    (x : Fin N → α) (i : Fin N) (a b : α) :
    occurrenceCount (Function.update x i a) b =
      if b = a then
        if x i = a then occurrenceCount x b else occurrenceCount x b + 1
      else if b = x i then occurrenceCount x b - 1
      else occurrenceCount x b := by
  have hdiff : (occurrenceCount (Function.update x i a) b : ℝ) =
      (occurrenceCount x b : ℝ) + (if a = b then (1 : ℝ) else 0) -
        (if x i = b then (1 : ℝ) else 0) := by
    rw [occurrenceCount_eq_sum, occurrenceCount_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (f := fun j => if x j = b then (1 : ℝ) else 0) _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (if Function.update x i a j = b then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.univ.erase i, (if x j = b then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]; ring
  have hpos_of_eq : x i = b → 1 ≤ occurrenceCount x b := fun h => by
    have h1 : (1 : ℝ) ≤ (occurrenceCount x b : ℝ) := by
      rw [occurrenceCount_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [h, ↓reduceIte]
      linarith [Finset.sum_nonneg (s := Finset.univ.erase i) fun j _ =>
        (by split_ifs <;> norm_num : (0 : ℝ) ≤ if x j = b then 1 else 0)]
    exact_mod_cast h1
  split_ifs with h1 h2 h3
  · subst h1; rw [h2] at hdiff; simp only [↓reduceIte, add_sub_cancel_right] at hdiff
    exact_mod_cast hdiff
  · subst h1; simp only [h2, ↓reduceIte, sub_zero] at hdiff; exact_mod_cast hdiff
  · subst h3; have hne : a ≠ x i := Ne.symm h1
    simp only [hne, ↓reduceIte, add_zero] at hdiff
    have : ((occurrenceCount x (x i) - 1 : ℕ) : ℝ) = (occurrenceCount x (x i) : ℝ) - 1 := by
      rw [Nat.cast_sub (hpos_of_eq rfl), Nat.cast_one]
    exact_mod_cast (hdiff.trans this.symm)
  · simp only [Ne.symm h1, Ne.symm h3, ↓reduceIte, add_zero, sub_zero] at hdiff
    exact_mod_cast hdiff

/-! ### Part 2: Empirical distinct-symbol counter `empiricalSupportSize` -/

/-- Empirical support-size estimator returning the number of distinct symbols observed in `x`. -/
def empiricalSupportSize {α : Type*} [DecidableEq α] {N : ℕ} (x : Fin N → α) : ℝ :=
  ((Finset.univ.image x).card : ℝ)

theorem empiricalSupportSize_eq_sum {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (x : Fin N → α) :
    empiricalSupportSize x =
      ∑ a : α, if occurrenceCount x a = 0 then (0 : ℝ) else 1 := by
  unfold empiricalSupportSize
  have hset : Finset.univ.image x = Finset.univ.filter (fun a : α => occurrenceCount x a ≠ 0) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      have h1 : (1 : ℝ) ≤ (occurrenceCount x (x i) : ℝ) := by
        rw [occurrenceCount_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        linarith [Finset.sum_nonneg (s := Finset.univ.erase i) fun j _ =>
          (by split_ifs <;> norm_num : (0 : ℝ) ≤ if x j = x i then 1 else 0)]
      have h1n : 1 ≤ occurrenceCount x (x i) := by exact_mod_cast h1
      omega
    · intro hne
      by_contra hno
      push Not at hno
      have hz : (occurrenceCount x a : ℝ) = 0 := by
        rw [occurrenceCount_eq_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hno i]
      have hzn : occurrenceCount x a = 0 := by exact_mod_cast hz
      exact hne hzn
  rw [hset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : occurrenceCount x a = 0 <;> simp [h]

theorem empiricalSupportSize_mean {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ} (P : PMF α) :
    ∑ x : Fin N → α, (iid P N x).toReal * empiricalSupportSize x =
      ∑ a : α, (1 - (1 - (P a).toReal) ^ N) := by
  simp_rw [empiricalSupportSize_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_iid_mul_fn_occurrenceCount P a N (fun r => if r = 0 then (0 : ℝ) else 1)]
  have hsplit : ∑ r ∈ Finset.range (N + 1),
        binomialProb N r (P a).toReal * (if r = 0 then (0 : ℝ) else 1) =
      (∑ r ∈ Finset.range (N + 1), binomialProb N r (P a).toReal) -
        binomialProb N 0 (P a).toReal := by
    rw [Finset.sum_range_succ' (f := fun r =>
      binomialProb N r (P a).toReal * (if r = 0 then (0 : ℝ) else 1)) N,
      Finset.sum_range_succ' (f := fun r => binomialProb N r (P a).toReal) N]
    simp only [↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero, mul_one, add_sub_cancel_right]
  rw [hsplit, sum_binomialProb_eq_one, binomialProb_zero]

theorem empiricalSupportSize_bounded_diff {α : Type*} [DecidableEq α] {N : ℕ}
    (x : Fin N → α) (i : Fin N) (a : α) :
    |empiricalSupportSize (Function.update x i a) - empiricalSupportSize x| ≤ 1 := by
  unfold empiricalSupportSize
  let s₀ : Finset α := (Finset.univ.erase i).image x
  have h1 : Finset.univ.image x = insert (x i) s₀ := by
    ext b; simp only [s₀, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (by rw [hj])
      · exact Or.inr ⟨j, ⟨hj, trivial⟩, rfl⟩
    · rintro (rfl | ⟨j, _, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
  have h2 : Finset.univ.image (Function.update x i a) = insert a s₀ := by
    ext b; simp only [s₀, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (by rw [hj, Function.update_self])
      · exact Or.inr ⟨j, ⟨hj, trivial⟩, (Function.update_of_ne hj a x).symm⟩
    · rintro (hb | ⟨j, ⟨hj, _⟩, hb⟩)
      · exact ⟨i, by rw [Function.update_self, hb]⟩
      · exact ⟨j, by rw [Function.update_of_ne hj a x, hb]⟩
  rw [h1, h2, abs_le]
  have hr1 : (s₀.card : ℝ) ≤ ((insert (x i) s₀).card : ℝ) ∧
      ((insert (x i) s₀).card : ℝ) ≤ (s₀.card : ℝ) + 1 :=
    ⟨by exact_mod_cast Finset.card_le_card (Finset.subset_insert _ _),
     by exact_mod_cast Finset.card_insert_le _ _⟩
  have hr2 : (s₀.card : ℝ) ≤ ((insert a s₀).card : ℝ) ∧
      ((insert a s₀).card : ℝ) ≤ (s₀.card : ℝ) + 1 :=
    ⟨by exact_mod_cast Finset.card_le_card (Finset.subset_insert _ _),
     by exact_mod_cast Finset.card_insert_le _ _⟩
  constructor <;> linarith

/-- Exact zero-error probability bound for `empiricalSupportSize` under the `1 / |α|` minimum-mass
assumption: `Pr[empiricalSupportSize x ≠ supportSize P] ≤ |α| * exp (-N / |α|)`. -/
theorem empiricalSupportSize_ne_prob_le {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (P : PMF α) (hmin : ∀ a : α, P a = 0 ∨ (Fintype.card α : ℝ)⁻¹ ≤ (P a).toReal) :
    ((iid P N).toOuterMeasure {x | empiricalSupportSize x ≠ (supportSize P : ℝ)}).toReal ≤
      (Fintype.card α : ℝ) * Real.exp (-(N : ℝ) / (Fintype.card α : ℝ)) := by
  classical
  rw [← sum_iid_indicator_eq_toOuterMeasure]
  have hsupp_det : ∀ x : Fin N → α, (iid P N x).toReal ≠ 0 →
      empiricalSupportSize x ≠ (supportSize P : ℝ) →
      ∃ a : α, P a ≠ 0 ∧ occurrenceCount x a = 0 := by
    intro x hx hne
    have hall_supp : ∀ i : Fin N, P (x i) ≠ 0 := by
      intro i h0
      apply hx
      have hiid : iid P N x = 0 := by
        rw [iid_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      simp [hiid]
    have hsub : Finset.univ.image x ⊆ Finset.univ.filter (fun a : α => P a ≠ 0) := by
      intro a ha
      rw [Finset.mem_image] at ha
      rcases ha with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall_supp i⟩
    by_contra hnone
    push Not at hnone
    have heq : Finset.univ.image x = Finset.univ.filter (fun a : α => P a ≠ 0) := by
      refine Finset.Subset.antisymm hsub fun a ha => ?_
      have hpa : P a ≠ 0 := (Finset.mem_filter.mp ha).2
      have hcnt : occurrenceCount x a ≠ 0 := hnone a hpa
      have hnot0 : ¬ (∀ i : Fin N, x i ≠ a) := by
        intro hall
        apply hcnt
        have hz : (occurrenceCount x a : ℝ) = 0 := by
          rw [occurrenceCount_eq_sum]
          exact Finset.sum_eq_zero fun i _ => by simp [hall i]
        exact_mod_cast hz
      push Not at hnot0
      rcases hnot0 with ⟨i, hi⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    apply hne
    unfold empiricalSupportSize
    rw [heq, supportSize_eq_card_filter]
  have hpt : ∀ x : Fin N → α,
      (iid P N x).toReal * (if empiricalSupportSize x ≠ (supportSize P : ℝ) then (1 : ℝ) else 0) ≤
      (iid P N x).toReal * ∑ a : α,
        if P a ≠ 0 ∧ occurrenceCount x a = 0 then (1 : ℝ) else 0 := fun x => by
    by_cases hx : (iid P N x).toReal = 0
    · rw [hx, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs with hne
      · obtain ⟨a, hpa, hcnt⟩ := hsupp_det x hx hne
        calc (1 : ℝ) = if P a ≠ 0 ∧ occurrenceCount x a = 0 then (1 : ℝ) else 0 := by
              simp [hpa, hcnt]
          _ ≤ ∑ b : α, if P b ≠ 0 ∧ occurrenceCount x b = 0 then (1 : ℝ) else 0 :=
              Finset.single_le_sum
                (f := fun b : α => if P b ≠ 0 ∧ occurrenceCount x b = 0 then (1 : ℝ) else 0)
                (fun b _ => by split_ifs <;> norm_num) (Finset.mem_univ a)
      · exact Finset.sum_nonneg fun b _ => by split_ifs <;> norm_num
  calc ∑ x : Fin N → α,
          (iid P N x).toReal * (if empiricalSupportSize x ≠ (supportSize P : ℝ) then (1 : ℝ) else 0)
      ≤ ∑ x : Fin N → α, (iid P N x).toReal *
          ∑ a : α, (if P a ≠ 0 ∧ occurrenceCount x a = 0 then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ a : α, ∑ x : Fin N → α, (iid P N x).toReal *
          (if P a ≠ 0 ∧ occurrenceCount x a = 0 then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ _a : α, Real.exp (-(N : ℝ) / (Fintype.card α : ℝ)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases hpa : P a = 0
        · simp [hpa, (Real.exp_pos _).le]
        · have hge : (Fintype.card α : ℝ)⁻¹ ≤ (P a).toReal := (hmin a).resolve_left hpa
          have heq_f : ∀ x : Fin N → α,
              (if P a ≠ 0 ∧ occurrenceCount x a = 0 then (1 : ℝ) else 0) =
                (if occurrenceCount x a = 0 then (1 : ℝ) else 0) := fun x => by simp [hpa]
          simp_rw [heq_f]
          rw [sum_iid_mul_fn_occurrenceCount P a N (fun r => if r = 0 then (1 : ℝ) else 0),
            Finset.sum_range_succ']
          have hrest : ∑ r ∈ Finset.range N,
              binomialProb N (r + 1) (P a).toReal * (if r + 1 = 0 then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun r _ => by simp
          rw [hrest, zero_add, binomialProb_zero]
          simp only [↓reduceIte, mul_one]
          have hp1 : (P a).toReal ≤ 1 := by
            have := PMF.coe_le_one P a
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
          refine (one_sub_pow_le_exp hp1 N).trans (Real.exp_le_exp.mpr ?_)
          rw [neg_div, div_eq_mul_inv]
          have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          nlinarith
    _ = (Fintype.card α : ℝ) * Real.exp (-(N : ℝ) / (Fintype.card α : ℝ)) := by simp

/-! ### Part 3: Universal Bernstein–Chebyshev support-size estimator and Lemma 6 upper bound -/

/-- Universal finite-sample support-size estimator on `Fin k`: uses `empiricalSupportSize` when
`64 * L / N ≤ 2 / k` (`L = ⌊log k / 40⌋`) and the exact Bernstein–Chebyshev polynomial estimator
otherwise (`main.tex:605-610`). -/
noncomputable def supportSizeEstimator (k N : ℕ) (x : Fin N → Fin k) : ℝ :=
  let L : ℕ := Nat.floor (Real.log (k : ℝ) / 40)
  let b : ℝ := 64 * (L : ℝ) / (N : ℝ)
  if b ≤ 2 / (k : ℝ) then
    empiricalSupportSize x
  else
    ∑ a : Fin k,
      (1 - bernsteinCoeff N L (suppIndicatorPoly L ((k : ℝ)⁻¹) b) (occurrenceCount x a))

private lemma supportSize_params_aux {k N : ℕ} (hk : 2 ^ 320 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hN_lo : (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) ≤ (N : ℝ)) :
    160 ≤ Real.log (k : ℝ) ∧
    (Nat.floor (Real.log (k : ℝ) / 40) : ℝ) ≤ Real.log (k : ℝ) / 40 ∧
    Real.log (k : ℝ) / 80 ≤ (Nat.floor (Real.log (k : ℝ) / 40) : ℝ) ∧
    2 * Nat.floor (Real.log (k : ℝ) / 40) ≤ N := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_ge : 160 ≤ Real.log (k : ℝ) := by
    have hk_r : (2 : ℝ) ^ (320 : ℕ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 := Real.log_le_log (by positivity) hk_r
    rw [Real.log_pow] at h1; push_cast at h1; linarith [half_le_log_two]
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hL_le : (Nat.floor (Real.log (k : ℝ) / 40) : ℝ) ≤ Real.log (k : ℝ) / 40 :=
    Nat.floor_le (by positivity)
  have hL_ge : Real.log (k : ℝ) / 80 ≤ (Nat.floor (Real.log (k : ℝ) / 40) : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.log (k : ℝ) / 40); linarith
  have hLN : 2 * Nat.floor (Real.log (k : ℝ) / 40) ≤ N := by
    have hlog_le := log_le_sixteen_rpow hk_ge1
    have hsq : (Real.log (k : ℝ)) ^ 2 ≤ 256 * (k : ℝ) ^ (1 / 8 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlog_pos.le hlog_le 2
      have h2 : ((k : ℝ) ^ (1 / 16 : ℝ)) ^ 2 = (k : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      nlinarith [h1, h2]
    have hk_ge_18 : (k : ℝ) ^ (1 / 8 : ℝ) ≤ (k : ℝ) := by
      calc (k : ℝ) ^ (1 / 8 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
        _ = (k : ℝ) := Real.rpow_one _
    have h1 : Real.log (k : ℝ) ≤ 327680 * ((k : ℝ) / Real.log (k : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hlog_pos]; nlinarith
    have hε1' : 1 ≤ 1 / ε ^ 2 := by rw [one_le_div (sq_pos_of_pos hε0)]; nlinarith
    have hmul : 327680 * ((k : ℝ) / Real.log (k : ℝ)) ≤
        (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) := by
      rw [show 327680 / ε ^ 2 = 327680 * (1 / ε ^ 2) by ring]
      nlinarith [show 0 ≤ (k : ℝ) / Real.log (k : ℝ) by positivity]
    have h2Lr : 2 * (Nat.floor (Real.log (k : ℝ) / 40) : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h2Lr
  exact ⟨hlog_ge, hL_le, hL_ge, hLN⟩

private lemma supportSizeEstimator_poly_bias {k N : ℕ} (hk : 2 ^ 320 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε_lo : (k : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ε)
    (hN_lo : (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) ≤ (N : ℝ))
    (hb_gt : 2 / (k : ℝ) < 64 * ((Nat.floor (Real.log (k : ℝ) / 40) : ℕ) : ℝ) / (N : ℝ))
    (P : PMF (Fin k)) (hmin : ∀ a : Fin k, P a = 0 ∨ (k : ℝ)⁻¹ ≤ (P a).toReal) :
    let L : ℕ := Nat.floor (Real.log (k : ℝ) / 40)
    let b : ℝ := 64 * (L : ℝ) / (N : ℝ)
    |(∑ x : Fin N → Fin k, (iid P N x).toReal *
        (∑ a : Fin k,
          (1 - bernsteinCoeff N L (suppIndicatorPoly L ((k : ℝ)⁻¹) b) (occurrenceCount x a)))) -
      (supportSize P : ℝ)| / (k : ℝ) ≤ ε / 4 := by
  classical
  intro L b
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hlog_ge, hL_le, hL_ge, hLN⟩ := supportSize_params_aux hk hε0 hε1 hN_lo
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_lo
  let Q : ℝ[X] := suppIndicatorPoly L ((k : ℝ)⁻¹) b
  have hQ_deg : Q.natDegree ≤ L := suppIndicatorPoly_natDegree_le L _ _
  have hb_2k : 2 * (k : ℝ)⁻¹ < b := by
    have : 2 * (k : ℝ)⁻¹ = 2 / (k : ℝ) := by ring
    linarith [hb_gt]
  have hb_gt_inv : (k : ℝ)⁻¹ < b := by linarith [inv_pos.mpr hk_pos]
  have hmean_eq :
      ∑ x : Fin N → Fin k, (iid P N x).toReal *
          (∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount x a))) =
        ∑ a : Fin k, (1 - (1 - (P a).toReal) ^ (N - L) * Q.eval (P a).toReal) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_iid_mul_fn_occurrenceCount P a N (fun r => 1 - bernsteinCoeff N L Q r)]
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [sum_binomialProb_eq_one, sum_binomialProb_mul_bernsteinCoeff (by omega) hQ_deg]
  have hsupp_eq : (supportSize P : ℝ) = ∑ a : Fin k, if P a = 0 then (0 : ℝ) else 1 := by
    rw [supportSize_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : P a = 0 <;> simp [h]
  rw [hmean_eq, hsupp_eq, ← Finset.sum_sub_distrib]
  have hpt : ∀ a : Fin k,
      |(1 - (1 - (P a).toReal) ^ (N - L) * Q.eval (P a).toReal) -
        (if P a = 0 then (0 : ℝ) else 1)| ≤ ε / 4 := by
    intro a
    set p : ℝ := (P a).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 := by
      have := PMF.coe_le_one P a
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
    rcases hmin a with hpa0 | hpa_ge
    · have hp_zero : p = 0 := by simp [p, hpa0]
      simp only [hpa0, ↓reduceIte, hp_zero, sub_zero, one_pow, one_mul, Q,
        suppIndicatorPoly_eval_zero L (inv_pos.mpr hk_pos) hb_gt_inv, sub_self, abs_zero]
      positivity
    · by_cases hpa0 : P a = 0
      · exfalso
        have hp_zero : p = 0 := by simp [p, hpa0]
        linarith [inv_pos.mpr hk_pos]
      · simp only [hpa0, ↓reduceIte, show (1 - (1 - p) ^ (N - L) * Q.eval p) - 1 =
            -((1 - p) ^ (N - L) * Q.eval p) by ring, abs_neg, abs_mul,
          abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - p) (N - L))]
        by_cases hpb : p ≤ b
        · -- Middle interval `[1 / k, b]`: Chebyshev bound `≤ 2 * exp (-8 / ε) ≤ ε / 4`.
          have h1mp_le1 : (1 - p) ^ (N - L) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have hQ_le := abs_suppIndicatorPoly_le_on_Icc L (inv_pos.mpr hk_pos) hb_gt_inv hpa_ge hpb
          have hb_pos : 0 < b := lt_trans (inv_pos.mpr hk_pos) hb_gt_inv
          have hkb_gt2 : 2 < (k : ℝ) * b := by
            have := (div_lt_iff₀ hk_pos).mp hb_gt
            linarith
          set δ₀ : ℝ := 2 / ((k : ℝ) * b)
          have hδ₀_pos : 0 < δ₀ := by positivity
          have hδ₀_le2 : δ₀ ≤ 2 := by
            dsimp only [δ₀]; rw [div_le_iff₀ (by linarith)]; linarith
          have hu_ge : 1 + δ₀ ≤ (b + (k : ℝ)⁻¹) / (b - (k : ℝ)⁻¹) := by
            have hba : 0 < b - (k : ℝ)⁻¹ := by linarith
            rw [le_div_iff₀ hba]
            have h1 : δ₀ * b = 2 / (k : ℝ) := by
              dsimp only [δ₀]; field_simp [hk_pos.ne', hb_pos.ne']
            have hnn : 0 ≤ δ₀ * (k : ℝ)⁻¹ := by positivity
            have h3 : 2 / (k : ℝ) = 2 * (k : ℝ)⁻¹ := by ring
            have hexp : (1 + δ₀) * (b - (k : ℝ)⁻¹) =
                b - (k : ℝ)⁻¹ + δ₀ * b - δ₀ * (k : ℝ)⁻¹ := by ring
            linarith
          have hT_ge : (1 / 2 : ℝ) * Real.exp ((L : ℝ) * Real.sqrt (δ₀ / 2)) ≤
              (T ℝ L).eval ((b + (k : ℝ)⁻¹) / (b - (k : ℝ)⁻¹)) :=
            (chebyshevT_eval_ge_half_exp L hδ₀_pos hδ₀_le2).trans
              (chebyshevT_eval_mono_on_Ici L (by linarith) hu_ge)
          have hexp_arg : 8 / ε ≤ (L : ℝ) * Real.sqrt (δ₀ / 2) := by
            have hkb_le : (k : ℝ) * b ≤ (64 * (L : ℝ) * ε ^ 2 * Real.log (k : ℝ)) / 327680 := by
              have hN_inv : 1 / (N : ℝ) ≤ ε ^ 2 * Real.log (k : ℝ) / (327680 * (k : ℝ)) := by
                rw [one_div_le hN_pos (by positivity), one_div_div]
                calc (327680 * (k : ℝ)) / (ε ^ 2 * Real.log (k : ℝ))
                    = (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) := by ring
                  _ ≤ (N : ℝ) := hN_lo
              calc (k : ℝ) * b = (k : ℝ) * (64 * (L : ℝ)) * (1 / (N : ℝ)) := by
                    dsimp only [b]; ring
                _ ≤ (k : ℝ) * (64 * (L : ℝ)) *
                      (ε ^ 2 * Real.log (k : ℝ) / (327680 * (k : ℝ))) :=
                    mul_le_mul_of_nonneg_left hN_inv (by positivity)
                _ = (64 * (L : ℝ) * ε ^ 2 * Real.log (k : ℝ)) / 327680 := by
                    field_simp [hk_pos.ne']
            have hsq_ge : (8 / ε) ^ 2 ≤ ((L : ℝ) * Real.sqrt (δ₀ / 2)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              have hδ2 : δ₀ / 2 = 1 / ((k : ℝ) * b) := by dsimp only [δ₀]; ring
              rw [hδ2, mul_one_div, div_pow, div_le_div_iff₀ (sq_pos_of_pos hε0) (by linarith)]
              calc 8 ^ 2 * ((k : ℝ) * b)
                  ≤ 64 * ((64 * (L : ℝ) * ε ^ 2 * Real.log (k : ℝ)) / 327680) := by
                    have : (8 : ℝ) ^ 2 = 64 := by norm_num
                    rw [this]; exact mul_le_mul_of_nonneg_left hkb_le (by norm_num)
                _ = (L : ℝ) * ε ^ 2 * (Real.log (k : ℝ) / 80) := by ring
                _ ≤ (L : ℝ) * ε ^ 2 * (L : ℝ) :=
                    mul_le_mul_of_nonneg_left hL_ge (by positivity)
                _ = (L : ℝ) ^ 2 * ε ^ 2 := by ring
            nlinarith [sq_nonneg ((L : ℝ) * Real.sqrt (δ₀ / 2) - 8 / ε),
              show (0 : ℝ) < 8 / ε by positivity,
              show (0 : ℝ) ≤ (L : ℝ) * Real.sqrt (δ₀ / 2) by positivity]
          have hT_ge2 : (1 / 2 : ℝ) * Real.exp (8 / ε) ≤
              (T ℝ L).eval ((b + (k : ℝ)⁻¹) / (b - (k : ℝ)⁻¹)) :=
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)).trans hT_ge
          have hinv_le : ((T ℝ L).eval ((b + (k : ℝ)⁻¹) / (b - (k : ℝ)⁻¹)))⁻¹ ≤ ε / 4 := by
            have hT_pos : 0 < (1 / 2 : ℝ) * Real.exp (8 / ε) := by positivity
            have h1 : ((T ℝ L).eval ((b + (k : ℝ)⁻¹) / (b - (k : ℝ)⁻¹)))⁻¹ ≤
                ((1 / 2 : ℝ) * Real.exp (8 / ε))⁻¹ :=
              inv_anti₀ hT_pos hT_ge2
            have h2 : ((1 / 2 : ℝ) * Real.exp (8 / ε))⁻¹ ≤ ε / 4 := by
              rw [inv_le_comm₀ hT_pos (by positivity)]
              have hexp : 8 / ε ≤ Real.exp (8 / ε) := by
                linarith [Real.add_one_le_exp (8 / ε)]
              have hinv4 : (ε / 4)⁻¹ = (1 / 2 : ℝ) * (8 / ε) := by
                field_simp [hε0.ne']; ring
              rw [hinv4]; linarith
            exact h1.trans h2
          calc (1 - p) ^ (N - L) * |Q.eval p|
              ≤ 1 * ((T ℝ L).eval ((b + (k : ℝ)⁻¹) / (b - (k : ℝ)⁻¹)))⁻¹ :=
                mul_le_mul h1mp_le1 hQ_le (abs_nonneg _) zero_le_one
            _ ≤ ε / 4 := by linarith
        · -- Tail interval `p > b`: `(1 - p)^{N - L} * (8 p / b)^L ≤ exp (-28 L) ≤ ε / 4`.
          push Not at hpb
          have hQ_le := abs_suppIndicatorPoly_le_of_ge L (inv_pos.mpr hk_pos) hb_2k.le hpb.le
          have h1mp := one_sub_pow_le_exp hp1 (N - L)
          have hNL_ge : (N : ℝ) / 2 ≤ ((N - L : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            have : 2 * (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
            linarith
          set u : ℝ := p / b
          have hu1 : 1 ≤ u := (one_le_div (by positivity)).mpr hpb.le
          have hNLp : 32 * (L : ℝ) * u ≤ ((N - L : ℕ) : ℝ) * p := by
            have hbp : b * u = p := by dsimp only [u]; field_simp [(by positivity : b ≠ 0)]
            have hNLb : 32 * (L : ℝ) ≤ ((N - L : ℕ) : ℝ) * b := by
              calc 32 * (L : ℝ) = ((N : ℝ) / 2) * (64 * (L : ℝ) / (N : ℝ)) := by
                    field_simp [hN_pos.ne']; ring
                _ ≤ ((N - L : ℕ) : ℝ) * b :=
                    mul_le_mul_of_nonneg_right hNL_ge (by positivity)
            calc 32 * (L : ℝ) * u ≤ ((N - L : ℕ) : ℝ) * b * u :=
                  mul_le_mul_of_nonneg_right hNLb (by positivity)
              _ = ((N - L : ℕ) : ℝ) * p := by rw [mul_assoc, hbp]
          have hbase_le : Real.exp (-32 * u) * (8 * u) ≤ Real.exp (-28) := by
            have h8 : (8 : ℝ) ≤ Real.exp 3 := le_trans (by norm_num) fifteen_le_exp_three
            have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
            calc Real.exp (-32 * u) * (8 * u)
                ≤ Real.exp (-32 * u) * (Real.exp 3 * Real.exp u) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul h8 hu_exp (by positivity) (Real.exp_pos 3).le)
                    (Real.exp_pos _).le
              _ = Real.exp (-32 * u + (3 + u)) := by rw [← Real.exp_add, ← Real.exp_add]
              _ ≤ Real.exp (-28) := Real.exp_le_exp.mpr (by linarith)
          have hpow_le : Real.exp (-((N - L : ℕ) : ℝ) * p) * (8 * p / b) ^ L ≤
              Real.exp (-28 * (L : ℝ)) := by
            have h1 : Real.exp (-((N - L : ℕ) : ℝ) * p) ≤ Real.exp (-(32 * (L : ℝ) * u)) :=
              Real.exp_le_exp.mpr (by linarith)
            have h2 : Real.exp (-(32 * (L : ℝ) * u)) = (Real.exp (-32 * u)) ^ L := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            have h3 : 8 * p / b = 8 * u := by dsimp only [u]; ring
            calc Real.exp (-((N - L : ℕ) : ℝ) * p) * (8 * p / b) ^ L
                ≤ (Real.exp (-32 * u)) ^ L * (8 * u) ^ L := by
                  rw [h3, ← h2]
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = (Real.exp (-32 * u) * (8 * u)) ^ L := (mul_pow _ _ _).symm
              _ ≤ (Real.exp (-28)) ^ L := pow_le_pow_left₀ (by positivity) hbase_le L
              _ = Real.exp (-28 * (L : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          have hk_720 : Real.exp (-28 * (L : ℝ)) ≤ (k : ℝ) ^ (-(7 / 20 : ℝ)) := by
            rw [Real.rpow_def_of_pos hk_pos]
            apply Real.exp_le_exp.mpr
            linarith
          have hk_eps : (k : ℝ) ^ (-(7 / 20 : ℝ)) ≤ ε / 4 := by
            have hk_gap : (4 : ℝ) ≤ (k : ℝ) ^ (9 / 40 : ℝ) :=
              (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ (72 : ℕ)).trans
                (rpow_ge_of_pow_two_le (m := 320) (n := 72) hk (by norm_num) (by norm_num))
            have hprod : (k : ℝ) ^ (-(7 / 20 : ℝ)) * (k : ℝ) ^ (9 / 40 : ℝ) =
                (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
              rw [← Real.rpow_add hk_pos]; norm_num
            have h4 : 4 * (k : ℝ) ^ (-(7 / 20 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
              calc 4 * (k : ℝ) ^ (-(7 / 20 : ℝ))
                  ≤ (k : ℝ) ^ (9 / 40 : ℝ) * (k : ℝ) ^ (-(7 / 20 : ℝ)) :=
                    mul_le_mul_of_nonneg_right hk_gap (Real.rpow_pos_of_pos hk_pos _).le
                _ = (k : ℝ) ^ (-(1 / 8 : ℝ)) := by rw [mul_comm, hprod]
            linarith
          calc (1 - p) ^ (N - L) * |Q.eval p|
              ≤ Real.exp (-((N - L : ℕ) : ℝ) * p) * (8 * p / b) ^ L :=
                mul_le_mul h1mp hQ_le (abs_nonneg _) (Real.exp_pos _).le
            _ ≤ Real.exp (-28 * (L : ℝ)) := hpow_le
            _ ≤ (k : ℝ) ^ (-(7 / 20 : ℝ)) := hk_720
            _ ≤ ε / 4 := hk_eps
  rw [div_le_iff₀ hk_pos]
  calc |∑ a : Fin k, _|
      ≤ ∑ a : Fin k, |(1 - (1 - (P a).toReal) ^ (N - L) * Q.eval (P a).toReal) -
          (if P a = 0 then (0 : ℝ) else 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin k, (ε / 4) := Finset.sum_le_sum fun a _ => hpt a
    _ = ε / 4 * (k : ℝ) := by simp [mul_comm]

private lemma supportSize_regimeB1_exp_ge {k N : ℕ} {ε : ℝ}
    (hk : 2 ^ 320 ≤ k) (hε0 : 0 < ε) (hε4 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε ^ 4)
    (hlog_pos : 0 < Real.log (k : ℝ)) (hlog_ge : 160 ≤ Real.log (k : ℝ))
    (hk18_ge : (2 : ℝ) ^ (40 : ℕ) ≤ (k : ℝ) ^ (1 / 8 : ℝ))
    (hN_pos : (0 : ℝ) < (N : ℝ))
    (hN_hi : (N : ℝ) ≤ 2 * (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ))) :
    (k : ℝ) ^ (1 / 8 : ℝ) + 1 ≤
      2 * (ε / 2) ^ 2 / ((N : ℝ) * (1 / (k : ℝ)) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show 2 * (ε / 2) ^ 2 / ((N : ℝ) * (1 / (k : ℝ)) ^ 2) =
      ε ^ 2 * (k : ℝ) ^ 2 / (2 * (N : ℝ)) by field_simp [hk_pos.ne', hN_pos.ne'],
    le_div_iff₀ (by positivity)]
  have h1le : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) :=
    (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ)).trans hk18_ge
  have h2k : ((k : ℝ) ^ (1 / 8 : ℝ) + 1) * (2 * (N : ℝ)) ≤
      (8 * 327680 * (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ)) / (ε ^ 2 * Real.log (k : ℝ)) := by
    have hmul : 2 * (N : ℝ) ≤ 4 * 327680 / ε ^ 2 * ((k : ℝ) / Real.log (k : ℝ)) := by
      have : 2 * (2 * (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ))) =
          4 * 327680 / ε ^ 2 * ((k : ℝ) / Real.log (k : ℝ)) := by ring
      linarith
    calc ((k : ℝ) ^ (1 / 8 : ℝ) + 1) * (2 * (N : ℝ))
        ≤ 2 * (k : ℝ) ^ (1 / 8 : ℝ) * (2 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2 * (k : ℝ) ^ (1 / 8 : ℝ) * (4 * 327680 / ε ^ 2 * ((k : ℝ) / Real.log (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (8 * 327680 * (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ)) / (ε ^ 2 * Real.log (k : ℝ)) := by
          field_simp [hε0.ne', hlog_pos.ne']; ring
  refine h2k.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have h4g : 8 * 327680 ≤ (k : ℝ) ^ (3 / 8 : ℝ) * Real.log (k : ℝ) := by
    have hk38 : (2 : ℝ) ^ (120 : ℕ) ≤ (k : ℝ) ^ (3 / 8 : ℝ) :=
      rpow_ge_of_pow_two_le (m := 320) (n := 120) hk (by norm_num) (by norm_num)
    have h2120 : (8 * 327680 : ℝ) ≤ (2 : ℝ) ^ (120 : ℕ) := by norm_num
    nlinarith
  have hadd : (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 8 : ℝ) * (k : ℝ) =
      (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ 2 := by
    calc (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 8 : ℝ) * (k : ℝ)
        = (k : ℝ) ^ (1 / 8 + 3 / 8 : ℝ) * (k : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add hk_pos, Real.rpow_one]
      _ = (k : ℝ) ^ (-(1 / 2) + 2 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
      _ = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ 2 := by rw [Real.rpow_add hk_pos, Real.rpow_two]
  calc 8 * 327680 * (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ)
      ≤ ((k : ℝ) ^ (3 / 8 : ℝ) * Real.log (k : ℝ)) * (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h4g (Real.rpow_pos_of_pos hk_pos _).le) hk_pos.le
    _ = ((k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 8 : ℝ) * (k : ℝ)) * Real.log (k : ℝ) := by ring
    _ = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by rw [hadd]
    _ ≤ ε ^ 4 * (k : ℝ) ^ 2 * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε4 (sq_nonneg _)) hlog_pos.le
    _ = ε ^ 2 * (k : ℝ) ^ 2 * (ε ^ 2 * Real.log (k : ℝ)) := by ring

private lemma supportSize_regimeB2_exp_ge {k N L : ℕ} {ε : ℝ}
    (hk : 2 ^ 320 ≤ k) (hε0 : 0 < ε) (hε4 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε ^ 4)
    (hlog_pos : 0 < Real.log (k : ℝ)) (hlog_ge : 160 ≤ Real.log (k : ℝ))
    (hL_le : (L : ℝ) ≤ Real.log (k : ℝ) / 40)
    (hk18_ge : (2 : ℝ) ^ (40 : ℕ) ≤ (k : ℝ) ^ (1 / 8 : ℝ))
    (hN_pos : (0 : ℝ) < (N : ℝ))
    (hN_hi : (N : ℝ) ≤ 2 * (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ))) :
    (k : ℝ) ^ (1 / 8 : ℝ) + 1 ≤
      2 * (ε / 2) ^ 2 / ((N : ℝ) * (4 * (15 : ℝ) ^ L / (k : ℝ)) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h15_sq : ((15 : ℝ) ^ L) ^ 2 ≤ (k : ℝ) ^ (3 / 20 : ℝ) := by
    calc ((15 : ℝ) ^ L) ^ 2 ≤ ((Real.exp 3) ^ L) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (pow_le_pow_left₀ (by norm_num) fifteen_le_exp_three L) 2
      _ = Real.exp (6 * (L : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp ((3 / 20 : ℝ) * Real.log (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (k : ℝ) ^ (3 / 20 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
  rw [show 2 * (ε / 2) ^ 2 / ((N : ℝ) * (4 * (15 : ℝ) ^ L / (k : ℝ)) ^ 2) =
      ε ^ 2 * (k : ℝ) ^ 2 / (32 * (N : ℝ) * ((15 : ℝ) ^ L) ^ 2) by
    field_simp [hk_pos.ne', hN_pos.ne', (by positivity : (15 : ℝ) ^ L ≠ 0)]; ring,
    le_div_iff₀ (by positivity)]
  have h1le : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) :=
    (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ)).trans hk18_ge
  have h2k : ((k : ℝ) ^ (1 / 8 : ℝ) + 1) * (32 * (N : ℝ) * ((15 : ℝ) ^ L) ^ 2) ≤
      (128 * 327680 * (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) * (k : ℝ) ^ (3 / 20 : ℝ)) /
        (ε ^ 2 * Real.log (k : ℝ)) := by
    have hstep : 32 * (N : ℝ) * ((15 : ℝ) ^ L) ^ 2 ≤
        64 * 327680 / ε ^ 2 * ((k : ℝ) / Real.log (k : ℝ)) * (k : ℝ) ^ (3 / 20 : ℝ) := by
      have h1 : 32 * (N : ℝ) ≤ 64 * 327680 / ε ^ 2 * ((k : ℝ) / Real.log (k : ℝ)) := by
        have : 32 * (2 * (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ))) =
            64 * 327680 / ε ^ 2 * ((k : ℝ) / Real.log (k : ℝ)) := by ring
        linarith
      exact mul_le_mul h1 h15_sq (by positivity) (by positivity)
    calc ((k : ℝ) ^ (1 / 8 : ℝ) + 1) * (32 * (N : ℝ) * ((15 : ℝ) ^ L) ^ 2)
        ≤ 2 * (k : ℝ) ^ (1 / 8 : ℝ) * (32 * (N : ℝ) * ((15 : ℝ) ^ L) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2 * (k : ℝ) ^ (1 / 8 : ℝ) *
          (64 * 327680 / ε ^ 2 * ((k : ℝ) / Real.log (k : ℝ)) * (k : ℝ) ^ (3 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (128 * 327680 * (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) * (k : ℝ) ^ (3 / 20 : ℝ)) /
            (ε ^ 2 * Real.log (k : ℝ)) := by field_simp [hε0.ne', hlog_pos.ne']; ring
  refine h2k.trans ((div_le_iff₀ (by positivity)).mpr ?_)
  have h128g : 128 * 327680 ≤ (k : ℝ) ^ (9 / 40 : ℝ) * Real.log (k : ℝ) := by
    have hk940 : (2 : ℝ) ^ (72 : ℕ) ≤ (k : ℝ) ^ (9 / 40 : ℝ) :=
      rpow_ge_of_pow_two_le (m := 320) (n := 72) hk (by norm_num) (by norm_num)
    have h272 : (128 * 327680 : ℝ) ≤ (2 : ℝ) ^ (72 : ℕ) := by norm_num
    nlinarith
  have hpow : (k : ℝ) ^ (9 / 40 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) *
      (k : ℝ) ^ (3 / 20 : ℝ) = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ 2 := by
    calc (k : ℝ) ^ (9 / 40 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) * (k : ℝ) ^ (3 / 20 : ℝ)
        = (k : ℝ) ^ (9 / 40 + 1 / 8 : ℝ) * (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (3 / 20 : ℝ) := by
          rw [← Real.rpow_add hk_pos, Real.rpow_one]
      _ = (k : ℝ) ^ (9 / 40 + 1 / 8 + 1 + 3 / 20 : ℝ) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
      _ = (k : ℝ) ^ (-(1 / 2) + 2 : ℝ) := by norm_num
      _ = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ 2 := by rw [Real.rpow_add hk_pos, Real.rpow_two]
  calc 128 * 327680 * (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) * (k : ℝ) ^ (3 / 20 : ℝ)
      ≤ ((k : ℝ) ^ (9 / 40 : ℝ) * Real.log (k : ℝ)) *
          ((k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) * (k : ℝ) ^ (3 / 20 : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h128g
          (by positivity : 0 ≤ (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) * (k : ℝ) ^ (3 / 20 : ℝ))
        linarith
    _ = ((k : ℝ) ^ (9 / 40 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) *
          (k : ℝ) ^ (3 / 20 : ℝ)) * Real.log (k : ℝ) := by ring
    _ = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by rw [hpow]
    _ ≤ ε ^ 4 * (k : ℝ) ^ 2 * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε4 (sq_nonneg _)) hlog_pos.le
    _ = ε ^ 2 * (k : ℝ) ^ 2 * (ε ^ 2 * Real.log (k : ℝ)) := by ring

/-- **Lemma 6 (Support-Size Upper Bound, `main.tex:605-610`)**:
For `k ≥ 2 ^ 320`, `α = 1 / 8`, `γ = 327680`, and any `ε ∈ (0, 1)`, using
`N = ⌈(γ / ε²) * (k / log k)⌉` samples, `supportSizeEstimator k N` estimates `S(P)` to within
relative error `< ε` with failure probability at most `exp (-k ^ α)` on all distributions `P`
satisfying `P(i) ∉ (0, 1 / k)`. -/
theorem lemma6_supportSize_upper :
    ∃ (k₀ : ℕ) (α γ : ℝ), 0 < α ∧ 0 < γ ∧
      ∀ k ≥ k₀, ∀ ε : ℝ, 0 < ε → ε < 1 →
        let N : ℕ := Nat.ceil ((γ / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
        IsSupportSizeEstimator (supportSizeEstimator k N) ε (Real.exp (-(k : ℝ) ^ α)) := by
  refine ⟨2 ^ 320, 1 / 8, 327680, by norm_num, by norm_num, fun k hk ε hε0 hε1 => ?_⟩
  classical
  intro N
  rw [isSupportSizeEstimator_iff]
  intro P hmin
  simp only [Fintype.card_fin] at hmin ⊢
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hN_lo : (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) ≤ (N : ℝ) := Nat.le_ceil _
  obtain ⟨hlog_ge, hL_le, hL_ge, hLN⟩ := supportSize_params_aux hk hε0 hε1 hN_lo
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlog_le : Real.log (k : ℝ) ≤ 16 * (k : ℝ) ^ (1 / 16 : ℝ) := log_le_sixteen_rpow hk_ge1
  have hk18_ge : (2 : ℝ) ^ (40 : ℕ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) :=
    rpow_ge_of_pow_two_le (m := 320) (n := 40) hk (by norm_num) (by norm_num)
  have hbase_ge1 : 1 ≤ (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) := by
    have hk_ge_log : Real.log (k : ℝ) ≤ (k : ℝ) := by
      have : (k : ℝ) ^ (1 / 16 : ℝ) * 16 ≤ (k : ℝ) := by
        have h15 : (16 : ℝ) ≤ (k : ℝ) ^ (15 / 16 : ℝ) := by
          have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (300 : ℕ) :=
            (by norm_num : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ)).le.trans
              (pow_le_pow_right₀ (by norm_num) (by omega))
          exact h16.trans
            (rpow_ge_of_pow_two_le (m := 320) (n := 300) hk (by norm_num) (by norm_num))
        calc (k : ℝ) ^ (1 / 16 : ℝ) * 16
            ≤ (k : ℝ) ^ (1 / 16 : ℝ) * (k : ℝ) ^ (15 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_left h15 (Real.rpow_pos_of_pos hk_pos _).le
          _ = (k : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
      linarith
    have h1 : 1 ≤ (k : ℝ) / Real.log (k : ℝ) := (one_le_div hlog_pos).mpr hk_ge_log
    have h2 : 1 ≤ 327680 / ε ^ 2 := by rw [one_le_div (sq_pos_of_pos hε0)]; nlinarith
    nlinarith
  have hN_hi : (N : ℝ) ≤ 2 * (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (by positivity :
      0 ≤ (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let L : ℕ := Nat.floor (Real.log (k : ℝ) / 40)
  let b : ℝ := 64 * (L : ℝ) / (N : ℝ)
  by_cases hε_small : ε < (k : ℝ) ^ (-(1 / 8 : ℝ))
  · -- Regime A (`ε < k^{-1/8}`): `b ≤ 2 / k`, empirical distinct count has zero error w.h.p.
    have hinv_eps_sq : (k : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / ε ^ 2 := by
      have h1 : ε ^ 2 ≤ ((k : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hε0.le hε_small.le 2
      have h2 : ((k : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2 = ((k : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le,
          show -(1 / 8 : ℝ) * (2 : ℕ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hk_pos.le]
      rw [h2] at h1
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      calc (k : ℝ) ^ (1 / 4 : ℝ) * ε ^ 2
          ≤ (k : ℝ) ^ (1 / 4 : ℝ) * ((k : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hk_pos _).le
        _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hk_pos _).ne'
    have hN_div_k : Real.log (k : ℝ) + (k : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
      have h1 : 327680 * ((k : ℝ) ^ (1 / 4 : ℝ) / Real.log (k : ℝ)) ≤ (N : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        calc 327680 * ((k : ℝ) ^ (1 / 4 : ℝ) / Real.log (k : ℝ)) * (k : ℝ)
            = (327680 * (k : ℝ) ^ (1 / 4 : ℝ)) * ((k : ℝ) / Real.log (k : ℝ)) := by ring
          _ ≤ (327680 * (1 / ε ^ 2)) * ((k : ℝ) / Real.log (k : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hinv_eps_sq (by norm_num)) (by positivity)
          _ = (327680 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) := by ring
          _ ≤ (N : ℝ) := hN_lo
      have h2 : (k : ℝ) ^ (3 / 16 : ℝ) / 16 ≤ (k : ℝ) ^ (1 / 4 : ℝ) / Real.log (k : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hlog_pos]
        have hmul_rp : (k : ℝ) ^ (3 / 16 : ℝ) * (k : ℝ) ^ (1 / 16 : ℝ) = (k : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hk_pos]; norm_num
        calc (k : ℝ) ^ (3 / 16 : ℝ) * Real.log (k : ℝ)
            ≤ (k : ℝ) ^ (3 / 16 : ℝ) * (16 * (k : ℝ) ^ (1 / 16 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_le (Real.rpow_pos_of_pos hk_pos _).le
          _ = (k : ℝ) ^ (1 / 4 : ℝ) * 16 := by rw [← mul_assoc, mul_comm _ (16 : ℝ), mul_assoc,
              hmul_rp, mul_comm]
      have h3 : (k : ℝ) ^ (1 / 8 : ℝ) ≤ (k : ℝ) ^ (3 / 16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      have h4 : (k : ℝ) ^ (1 / 16 : ℝ) ≤ (k : ℝ) ^ (3 / 16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
      linarith
    have hb_le : b ≤ 2 / (k : ℝ) := by
      dsimp only [b]
      rw [div_le_div_iff₀ hN_pos hk_pos]
      have hN_ge : (k : ℝ) * Real.log (k : ℝ) ≤ (N : ℝ) := by
        have := (le_div_iff₀ hk_pos).mp hN_div_k
        nlinarith [Real.rpow_pos_of_pos hk_pos (1 / 8 : ℝ)]
      nlinarith [hL_le]
    have hest_eq : ∀ x, supportSizeEstimator k N x = empiricalSupportSize x := fun x => by
      dsimp only [b, L] at hb_le
      simp only [supportSizeEstimator, hb_le, ↓reduceIte]
    have hmono :
        ((iid P N).toOuterMeasure
            {x | ε ≤ |supportSizeEstimator k N x - (supportSize P : ℝ)| / (k : ℝ)}).toReal ≤
        ((iid P N).toOuterMeasure
            {x | empiricalSupportSize x ≠ (supportSize P : ℝ)}).toReal := by
      rw [← sum_iid_indicator_eq_toOuterMeasure, ← sum_iid_indicator_eq_toOuterMeasure]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [hest_eq x]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; push Not at h2; rw [h2, sub_self, abs_zero, zero_div] at h1; linarith
      · norm_num
      · exact le_rfl
    calc ((iid P N).toOuterMeasure
            {x | ε ≤ |supportSizeEstimator k N x - (supportSize P : ℝ)| / (k : ℝ)}).toReal
        ≤ ((iid P N).toOuterMeasure
            {x | empiricalSupportSize x ≠ (supportSize P : ℝ)}).toReal := hmono
      _ ≤ (k : ℝ) * Real.exp (-(N : ℝ) / (k : ℝ)) := by
          simpa using empiricalSupportSize_ne_prob_le P (by simpa using hmin)
      _ ≤ (k : ℝ) * Real.exp (-(Real.log (k : ℝ) + (k : ℝ) ^ (1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) hk_pos.le
      _ = Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ)) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hk_pos,
            ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
  · -- Regimes B1 & B2 (`k^{-1/8} ≤ ε < 1`).
    push Not at hε_small
    have hε4 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε ^ 4 := by
      calc (k : ℝ) ^ (-(1 / 2 : ℝ))
          = ((k : ℝ) ^ (-(1 / 8 : ℝ))) ^ (4 : ℕ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
        _ ≤ ε ^ 4 := pow_le_pow_left₀ (Real.rpow_pos_of_pos hk_pos _).le hε_small 4
    by_cases hb_le : b ≤ 2 / (k : ℝ)
    · -- Regime B1 (`b ≤ 2 / k`): empirical count has bias `≤ ε / 2` and tail `≤ exp (-k^{1/8})`.
      have hest_eq : ∀ x, supportSizeEstimator k N x = empiricalSupportSize x := fun x => by
        dsimp only [b, L] at hb_le
        simp only [supportSizeEstimator, hb_le, ↓reduceIte]
      have hbias : |(∑ x : Fin N → Fin k, (iid P N x).toReal * empiricalSupportSize x) -
            (supportSize P : ℝ)| / (k : ℝ) ≤ ε / 2 := by
        rw [empiricalSupportSize_mean]
        have hsupp_eq : (supportSize P : ℝ) = ∑ a : Fin k, if P a = 0 then (0 : ℝ) else 1 := by
          rw [supportSize_eq_card_filter, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun a _ => by by_cases h : P a = 0 <;> simp [h]
        rw [hsupp_eq, ← Finset.sum_sub_distrib, div_le_iff₀ hk_pos]
        have hN_k_ge : (2 / 5 : ℝ) * Real.log (k : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
          have hb' : 32 * (L : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
            have := (div_le_div_iff₀ hN_pos hk_pos).mp hb_le
            rw [le_div_iff₀ hk_pos]; linarith
          linarith
        have hexp_le : Real.exp (-(N : ℝ) / (k : ℝ)) ≤ ε / 2 := by
          have h1 : Real.exp (-(N : ℝ) / (k : ℝ)) ≤ (k : ℝ) ^ (-(2 / 5 : ℝ)) := by
            rw [Real.rpow_def_of_pos hk_pos]
            apply Real.exp_le_exp.mpr
            rw [neg_div]; linarith
          have h2 : (2 : ℝ) ≤ (k : ℝ) ^ (11 / 40 : ℝ) :=
            (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (88 : ℕ)).trans
              (rpow_ge_of_pow_two_le (m := 320) (n := 88) hk (by norm_num) (by norm_num))
          have hprod : (k : ℝ) ^ (11 / 40 : ℝ) * (k : ℝ) ^ (-(2 / 5 : ℝ)) =
              (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
            rw [← Real.rpow_add hk_pos]; norm_num
          have h3 : 2 * (k : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
            calc 2 * (k : ℝ) ^ (-(2 / 5 : ℝ))
                ≤ (k : ℝ) ^ (11 / 40 : ℝ) * (k : ℝ) ^ (-(2 / 5 : ℝ)) :=
                  mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos hk_pos _).le
              _ = (k : ℝ) ^ (-(1 / 8 : ℝ)) := hprod
          linarith
        calc |∑ a : Fin k, ((1 - (1 - (P a).toReal) ^ N) - if P a = 0 then (0 : ℝ) else 1)|
            ≤ ∑ a : Fin k, |(1 - (1 - (P a).toReal) ^ N) - if P a = 0 then (0 : ℝ) else 1| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a : Fin k, (ε / 2) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rcases hmin a with hpa0 | hpa_ge
              · simp only [hpa0, ENNReal.toReal_zero, sub_zero, one_pow, sub_self, abs_zero,
                  ↓reduceIte]
                positivity
              · by_cases hpa0 : P a = 0
                · exfalso; simp [hpa0] at hpa_ge; omega
                · simp only [hpa0, ↓reduceIte,
                    show (1 - (1 - (P a).toReal) ^ N) - 1 = -((1 - (P a).toReal) ^ N) by ring,
                    abs_neg]
                  have hp1 : (P a).toReal ≤ 1 :=
                    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one P a)
                  rw [abs_of_nonneg (pow_nonneg (by linarith) N)]
                  refine ((one_sub_pow_le_exp hp1 N).trans
                    (Real.exp_le_exp.mpr ?_)).trans hexp_le
                  rw [neg_div, div_eq_mul_inv]
                  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
                  nlinarith
          _ = ε / 2 * (k : ℝ) := by simp [mul_comm]
      let f : (Fin N → Fin k) → ℝ := fun x => empiricalSupportSize x / (k : ℝ)
      let μ : ℝ := ∑ y : Fin N → Fin k, (iid P N y).toReal * f y
      have hμ_eq : μ = (∑ y : Fin N →
        Fin k, (iid P N y).toReal * empiricalSupportSize y) / (k : ℝ) := by
        simp only [μ, f, Finset.sum_div, mul_div_assoc]
      have hbd : ∀ x i a, |f (Function.update x i a) - f x| ≤ 1 / (k : ℝ) := fun x i a => by
        simp only [f, ← sub_div, abs_div, abs_of_pos hk_pos]
        exact div_le_div_of_nonneg_right (empiricalSupportSize_bounded_diff x i a) hk_pos.le
      rw [← sum_iid_indicator_eq_toOuterMeasure]
      have hdet : ∀ x : Fin N → Fin k,
          ε ≤ |supportSizeEstimator k N x - (supportSize P : ℝ)| / (k : ℝ) →
          ε / 2 ≤ |f x - μ| := fun x hx => by
        rw [hest_eq] at hx
        have htri : |empiricalSupportSize x - (supportSize P : ℝ)| / (k : ℝ) ≤
            |f x - μ| + |(∑ y, (iid P N y).toReal * empiricalSupportSize y) -
              (supportSize P : ℝ)| / (k : ℝ) := by
          rw [hμ_eq, show f x - (∑ y, (iid P N y).toReal * empiricalSupportSize y) / (k : ℝ) =
              (empiricalSupportSize x -
                ∑ y, (iid P N y).toReal * empiricalSupportSize y) / (k : ℝ) by
            simp only [f, sub_div], abs_div, abs_of_pos hk_pos, ← add_div]
          refine div_le_div_of_nonneg_right ?_ hk_pos.le
          have := abs_add_le
            (empiricalSupportSize x - ∑ y, (iid P N y).toReal * empiricalSupportSize y)
            ((∑ y, (iid P N y).toReal * empiricalSupportSize y) - (supportSize P : ℝ))
          simpa using this
        linarith
      have hle_ind :
          ∑ x : Fin N → Fin k, (iid P N x).toReal *
              (if ε ≤ |supportSizeEstimator k N x - (supportSize P : ℝ)| / (k : ℝ)
                then (1 : ℝ) else 0) ≤
          ∑ x : Fin N → Fin k, (iid P N x).toReal * (if ε / 2 ≤ |f x - μ| then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
          split_ifs with h1 h2
          · exact le_rfl
          · exact (h2 (hdet x h1)).elim
          · norm_num
          · exact le_rfl) ENNReal.toReal_nonneg
      refine hle_ind.trans <| (iid_abs_sub_mean_ge_le P f hbd (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)).trans
        (two_mul_exp_neg_add_one_le ((k : ℝ) ^ (1 / 8 : ℝ)))
      rw [show -2 * (ε / 2) ^ 2 / ((N : ℝ) * (1 / (k : ℝ)) ^ 2) =
          -(2 * (ε / 2) ^ 2 / ((N : ℝ) * (1 / (k : ℝ)) ^ 2)) by ring, neg_le_neg_iff]
      exact supportSize_regimeB1_exp_ge hk hε0 hε4 hlog_pos hlog_ge hk18_ge hN_pos hN_hi
    · -- Regime B2 (`2 / k < b`, `k^{-1/8} ≤ ε < 1`): Bernstein–Chebyshev estimator.
      push Not at hb_le
      let Q : ℝ[X] := suppIndicatorPoly L ((k : ℝ)⁻¹) b
      have hest_eq : ∀ x, supportSizeEstimator k N x =
          ∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount x a)) := fun x => by
        have hnot : ¬ (64 * ((Nat.floor (Real.log (k : ℝ) / 40) : ℕ) : ℝ) / (N : ℝ) ≤
            2 / (k : ℝ)) := not_le.mpr hb_le
        simp only [supportSizeEstimator, hnot, ↓reduceIte, Q, L, b]
      have hbias := supportSizeEstimator_poly_bias hk hε0 hε1 hε_small hN_lo hb_le P hmin
      have hQ_deg : Q.natDegree ≤ L := suppIndicatorPoly_natDegree_le L _ _
      have hb_2k : 2 * (k : ℝ)⁻¹ ≤ b := by
        have : 2 * (k : ℝ)⁻¹ = 2 / (k : ℝ) := by ring
        linarith
      have h2LN : 2 * (L : ℝ) / (N : ℝ) ≤ b := by
        dsimp only [b]; rw [div_le_div_iff_of_pos_right hN_pos]; linarith
      have hN1 : 1 ≤ N := Nat.cast_pos.mp hN_pos
      have hcoeff_bd : ∀ m : ℕ, |bernsteinCoeff N L Q m| ≤ (15 : ℝ) ^ L := fun m =>
        (abs_bernsteinCoeff_le_polyNorm hLN hN1 hQ_deg h2LN m).trans
          (polyNorm_suppIndicatorPoly_le L (inv_pos.mpr hk_pos) hb_2k)
      let f : (Fin N → Fin k) → ℝ := fun x =>
        (∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount x a))) / (k : ℝ)
      let μ : ℝ := ∑ y : Fin N → Fin k, (iid P N y).toReal * f y
      have hμ_eq : μ = (∑ y : Fin N → Fin k, (iid P N y).toReal *
            (∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount y a)))) / (k : ℝ) := by
        simp only [μ, f, Finset.sum_div, mul_div_assoc]
      have hbd : ∀ x i a, |f (Function.update x i a) - f x| ≤ 4 * (15 : ℝ) ^ L / (k : ℝ) := by
        intro x i a
        simp only [f, ← sub_div, abs_div, abs_of_pos hk_pos]
        refine div_le_div_of_nonneg_right ?_ hk_pos.le
        rw [← Finset.sum_sub_distrib]
        let S₂ : Finset (Fin k) := {a, x i}
        have hsum_eq : ∑ c : Fin k,
              ((1 - bernsteinCoeff N L Q (occurrenceCount (Function.update x i a) c)) -
                (1 - bernsteinCoeff N L Q (occurrenceCount x c))) =
            ∑ c : Fin k,
              (bernsteinCoeff N L Q (occurrenceCount x c) -
                bernsteinCoeff N L Q (occurrenceCount (Function.update x i a) c)) :=
          Finset.sum_congr rfl fun c _ => by ring
        have hsub : ∑ c : Fin k,
              (bernsteinCoeff N L Q (occurrenceCount x c) -
                bernsteinCoeff N L Q (occurrenceCount (Function.update x i a) c)) =
            ∑ c ∈ S₂,
              (bernsteinCoeff N L Q (occurrenceCount x c) -
                bernsteinCoeff N L Q (occurrenceCount (Function.update x i a) c)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S₂) fun c _ hnot => ?_
          have hne1 : c ≠ a := fun h => hnot (by simp [S₂, h])
          have hne2 : c ≠ x i := fun h => hnot (by simp [S₂, h])
          have hcnt := occurrenceCount_update_eq x i a c
          simp only [hne1, hne2, ↓reduceIte] at hcnt
          rw [hcnt, sub_self]
        rw [hsum_eq, hsub]
        have hcard_le : (S₂.card : ℝ) ≤ 2 := by
          have : S₂.card ≤ 2 := Finset.card_le_two
          exact_mod_cast this
        calc |∑ c ∈ S₂, (bernsteinCoeff N L Q (occurrenceCount x c) -
                bernsteinCoeff N L Q (occurrenceCount (Function.update x i a) c))|
            ≤ ∑ c ∈ S₂, |bernsteinCoeff N L Q (occurrenceCount x c) -
                bernsteinCoeff N L Q (occurrenceCount (Function.update x i a) c)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _c ∈ S₂, (2 * (15 : ℝ) ^ L) := Finset.sum_le_sum fun c _ => by
              have h1 := hcoeff_bd (occurrenceCount x c)
              have h2 := hcoeff_bd (occurrenceCount (Function.update x i a) c)
              exact (abs_sub _ _).trans (by linarith)
          _ = (S₂.card : ℝ) * (2 * (15 : ℝ) ^ L) := by simp
          _ ≤ 2 * (2 * (15 : ℝ) ^ L) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = 4 * (15 : ℝ) ^ L := by ring
      rw [← sum_iid_indicator_eq_toOuterMeasure]
      have hdet : ∀ x : Fin N → Fin k,
          ε ≤ |supportSizeEstimator k N x - (supportSize P : ℝ)| / (k : ℝ) →
          ε / 2 ≤ |f x - μ| := fun x hx => by
        rw [hest_eq] at hx
        have htri : |(∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount x a))) -
              (supportSize P : ℝ)| / (k : ℝ) ≤
            |f x - μ| + |(∑ y, (iid P N y).toReal *
              (∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount y a)))) -
              (supportSize P : ℝ)| / (k : ℝ) := by
          rw [hμ_eq, show f x - (∑ y, (iid P N y).toReal *
                (∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount y a)))) / (k : ℝ) =
              ((∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount x a))) -
                ∑ y, (iid P N y).toReal *
                  (∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount y a)))) / (k : ℝ) by
            simp only [f, sub_div], abs_div, abs_of_pos hk_pos, ← add_div]
          refine div_le_div_of_nonneg_right ?_ hk_pos.le
          have := abs_add_le
            ((∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount x a))) -
              ∑ y, (iid P N y).toReal *
                (∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount y a))))
            ((∑ y, (iid P N y).toReal *
              (∑ a : Fin k, (1 - bernsteinCoeff N L Q (occurrenceCount y a)))) -
              (supportSize P : ℝ))
          simpa using this
        linarith
      have hle_ind :
          ∑ x : Fin N → Fin k, (iid P N x).toReal *
              (if ε ≤ |supportSizeEstimator k N x - (supportSize P : ℝ)| / (k : ℝ)
                then (1 : ℝ) else 0) ≤
          ∑ x : Fin N → Fin k, (iid P N x).toReal * (if ε / 2 ≤ |f x - μ| then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
          split_ifs with h1 h2
          · exact le_rfl
          · exact (h2 (hdet x h1)).elim
          · norm_num
          · exact le_rfl) ENNReal.toReal_nonneg
      refine hle_ind.trans <| (iid_abs_sub_mean_ge_le P f hbd (by positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)).trans
        (two_mul_exp_neg_add_one_le ((k : ℝ) ^ (1 / 8 : ℝ)))
      rw [show -2 * (ε / 2) ^ 2 / ((N : ℝ) * (4 * (15 : ℝ) ^ L / (k : ℝ)) ^ 2) =
          -(2 * (ε / 2) ^ 2 / ((N : ℝ) * (4 * (15 : ℝ) ^ L / (k : ℝ)) ^ 2)) by ring,
        neg_le_neg_iff]
      exact supportSize_regimeB2_exp_ge hk hε0 hε4 hlog_pos hlog_ge hL_le hk18_ge hN_pos hN_hi

/-! ### Part 4: Sharp `Ω(k / log k)` lower bound and small-`ε` disproof -/

private lemma supportSize_lower_chebyshev {k d : ℕ} (hk : 2 ^ 50 ≤ k) (hd_ge : 4 ≤ d)
    (hd_le_2log : (d : ℝ) ≤ 2 * Real.log (k : ℝ))
    {μ v : Fin (6 * d) → ℝ} (hμ : ∀ r, 0 ≤ μ r) (hsum : ∑ r, μ r = 1)
    (hv_bd : ∀ r, 0 ≤ v r ∧ v r ≤ 9 * (d : ℝ) ^ 2) (hmv : ∑ r, μ r * v r = 7 / 8) :
    let ind : Fin (6 * d) → ℝ := fun r => if v r = 0 then 0 else 1
    let pμ : ℝ := ∑ r : Fin (6 * d), μ r * ind r
    ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if |∑ i : Fin k, v (ω i) - (k : ℝ) * (7 / 8)| ≤ (k : ℝ) / 8 ∧
            |∑ i : Fin k, ind (ω i) - (k : ℝ) * pμ| < (k : ℝ) / 512
          then (0 : ℝ) else 1) ≤ 1 / 50 := by
  intro ind pμ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsum_le :
      ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if |∑ i : Fin k, v (ω i) - (k : ℝ) * (7 / 8)| ≤ (k : ℝ) / 8 ∧
            |∑ i : Fin k, ind (ω i) - (k : ℝ) * pμ| < (k : ℝ) / 512
          then (0 : ℝ) else 1) ≤
      (∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if (k : ℝ) / 8 ≤ |∑ i : Fin k, v (ω i) - (k : ℝ) * (7 / 8)| then (1 : ℝ) else 0)) +
      (∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if (k : ℝ) / 512 ≤ |∑ i : Fin k, ind (ω i) - (k : ℝ) * pμ| then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (prodPrior_nonneg hμ ω)
    by_cases h1 : |∑ i : Fin k, v (ω i) - (k : ℝ) * (7 / 8)| ≤ (k : ℝ) / 8
    · by_cases h2 : |∑ i : Fin k, ind (ω i) - (k : ℝ) * pμ| < (k : ℝ) / 512
      · simp only [h1, h2, and_self, ↓reduceIte]; positivity
      · simp only [h1, h2, and_false, ↓reduceIte, not_lt.mp h2]; split_ifs <;> norm_num
    · simp only [h1, false_and, ↓reduceIte, le_of_not_ge h1]; split_ifs <;> norm_num
  have hc1 : ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if (k : ℝ) / 8 ≤ |∑ i : Fin k, v (ω i) - (k : ℝ) * (7 / 8)| then (1 : ℝ) else 0) ≤
      1 / 100 := by
    have hc := prodPrior_chebyshev (k := k) hμ hsum v (B := 9 * (d : ℝ) ^ 2) (t := (k : ℝ) / 8)
      (by positivity) (fun r => by
        rw [hmv, abs_le]; constructor <;> nlinarith [(hv_bd r).1, (hv_bd r).2,
          show (4 : ℝ) ≤ d by exact_mod_cast hd_ge])
    rw [hmv] at hc
    refine hc.trans ?_
    have hd_le : (d : ℝ) ≤ 50 * (k : ℝ) ^ (1 / 25 : ℝ) := by
      have hlog := log_le_mul_rpow (x := (k : ℝ)) (a := 25)
        (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
      linarith [hd_le_2log]
    have hM_sq : (9 * (d : ℝ) ^ 2) ^ 2 ≤ 81 * (50 : ℝ) ^ 4 * (k : ℝ) ^ (4 / 25 : ℝ) := by
      have hd4 : (d : ℝ) ^ 4 ≤ (50 * (k : ℝ) ^ (1 / 25 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hd_pos.le hd_le 4
      have hrp : ((k : ℝ) ^ (1 / 25 : ℝ)) ^ (4 : ℕ) = (k : ℝ) ^ (4 / 25 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      rw [mul_pow, hrp] at hd4; nlinarith
    have hk21 : (6400 * 81 * (50 : ℝ) ^ 4 : ℝ) ≤ (k : ℝ) ^ (21 / 25 : ℝ) :=
      (by norm_num : (6400 * 81 * (50 : ℝ) ^ 4 : ℝ) ≤ (2 : ℝ) ^ (42 : ℕ)).trans
        (rpow_ge_of_pow_two_le (m := 50) (n := 42) hk (by norm_num) (by norm_num))
    rw [div_le_iff₀ (by positivity)]
    have hprod : (k : ℝ) ^ (4 / 25 : ℝ) * (k : ℝ) ^ (21 / 25 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc (k : ℝ) * (9 * (d : ℝ) ^ 2) ^ 2
        ≤ (k : ℝ) * (81 * (50 : ℝ) ^ 4 * (k : ℝ) ^ (4 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_left hM_sq hk_pos.le
      _ ≤ (k : ℝ) * ((1 / 6400 : ℝ) * (k : ℝ) ^ (21 / 25 : ℝ) * (k : ℝ) ^ (4 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_pos_of_pos hk_pos _).le) hk_pos.le
      _ = (1 / 100 : ℝ) * ((k : ℝ) / 8) ^ 2 := by
          rw [mul_assoc, mul_comm ((k : ℝ) ^ (21 / 25 : ℝ)), hprod]; ring
  have hc2 : ∑ ω : Fin k → Fin (6 * d), prodPrior μ ω *
        (if (k : ℝ) / 512 ≤ |∑ i : Fin k, ind (ω i) - (k : ℝ) * pμ| then (1 : ℝ) else 0) ≤
      1 / 100 := by
    have hpμ0 : 0 ≤ pμ := Finset.sum_nonneg fun r _ =>
      mul_nonneg (hμ r) (by dsimp only [ind]; split_ifs <;> norm_num)
    have hpμ1 : pμ ≤ 1 := calc
      pμ ≤ ∑ r : Fin (6 * d), μ r * 1 := Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (by dsimp only [ind]; split_ifs <;> norm_num) (hμ r)
      _ = 1 := by simp [hsum]
    have hc := prodPrior_chebyshev (k := k) hμ hsum ind (B := 1) (t := (k : ℝ) / 512)
      (by positivity) (fun r => by
        rw [abs_le]; dsimp only [ind]; split_ifs <;> constructor <;> linarith)
    refine hc.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    have hk50 : (100 * 512 ^ 2 : ℝ) ≤ (k : ℝ) :=
      (by norm_num : (100 * 512 ^ 2 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ)).trans (by exact_mod_cast hk)
    nlinarith
  linarith

/-- **Lemma 6 (Support-Size `Ω(k / log k)` Lower Bound)**:
For `k ≥ 2 ^ 50` and any `0 < ε ≤ 1 / 512`, every classical support-size estimator on `Fin k`
succeeding with error `< ε` and failure probability `≤ 1 / 8` requires at least
`k / (288 * log k)` samples. -/
theorem lemma6_supportSize_lower {k N : ℕ} (hk : 2 ^ 50 ≤ k) {ε : ℝ}
    (hε_hi : ε ≤ 1 / 512)
    {E : (Fin N → Fin k) → ℝ} (hE : IsSupportSizeEstimator E ε (1 / 8)) :
    (k : ℝ) / (288 * Real.log (k : ℝ)) ≤ (N : ℝ) := by
  classical
  rw [isSupportSizeEstimator_iff] at hE
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge : 25 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (50 : ℕ) ≤
      (k : ℝ) by exact_mod_cast hk)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [half_le_log_two]
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  by_contra hN_lt
  push Not at hN_lt
  generalize hd_eq : Nat.log 2 k + 10 = d
  have hd_ge : 4 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_le_2log : (d : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    rw [Real.log_pow] at h1
    have hlt : (0.693 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
    rw [← hd_eq]; push_cast; nlinarith only [h1, hlt, hlog_ge]
  have hk_lt_pow : (k : ℝ) * (3 * (1 / 2 : ℝ) ^ (d + 1)) < 1 / 100 := by
    have hlt : (k : ℝ) < (2 : ℝ) ^ (Nat.log 2 k + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
    have hsplit : (1 / 2 : ℝ) ^ (d + 1) = ((2 : ℝ) ^ (Nat.log 2 k + 1))⁻¹ * (1 / 2 : ℝ) ^ 10 := by
      rw [← hd_eq, show Nat.log 2 k + 10 + 1 = (Nat.log 2 k + 1) + 10 by omega, pow_add, one_div,
        inv_pow]
    rw [hsplit]
    have h1 : (k : ℝ) * ((2 : ℝ) ^ (Nat.log 2 k + 1))⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by positivity)]; linarith only [hlt]
    nlinarith only [h1, show 3 * (1 / 2 : ℝ) ^ 10 < 1 / 100 by norm_num,
      show (0 : ℝ) < (1 / 2 : ℝ) ^ 10 by positivity]
  obtain ⟨μP, μM, v, hμP, hsumP, hμM, hsumM, hv_bd, hv_dichot, hmeanP, hmeanM, hmom_raw, hgap⟩ :=
    supportSize_jackson_pair hd_ge
  have hv_nn : ∀ j, 0 ≤ v j := fun j => (hv_bd j).1
  let M : ℝ := 9 * (d : ℝ) ^ 2
  have hM_pos : 0 < M := by positivity
  let lam : ℝ := ((d + 1 : ℕ) : ℝ) / (2 * Real.exp 1 * M)
  have hlam_pos : 0 < lam := by positivity
  let μ₀ : ℝ := lam * (M / 2)
  let D : ℝ := lam * (M / 2)
  have hμ₀_pos : 0 < μ₀ := by positivity
  have hbound : ∀ j : Fin (6 * d), |lam * v j - μ₀| ≤ D := fun j => by
    rw [abs_le]
    have hvj := hv_bd j
    constructor
    · dsimp only [μ₀, D]; nlinarith [hvj.1, hlam_pos]
    · dsimp only [μ₀, D, M]; nlinarith [hvj.2, hlam_pos]
  have hmom : ∀ r ≤ d,
      ∑ j : Fin (6 * d), μP j * (lam * v j - μ₀) ^ r =
      ∑ j : Fin (6 * d), μM j * (lam * v j - μ₀) ^ r := fun r hr => by
    have hexp : ∀ (μ : Fin (6 * d) → ℝ),
        ∑ j : Fin (6 * d), μ j * (lam * v j - μ₀) ^ r =
        ∑ s ∈ Finset.range (r + 1),
          ((r.choose s : ℝ) * lam ^ s * (-μ₀) ^ (r - s)) *
            ∑ j : Fin (6 * d), μ j * v j ^ s := fun μ => by
      simp_rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow]; ring
    rw [hexp μP, hexp μM]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ≤ d := by have := Finset.mem_range.mp hs; omega
    rw [hmom_raw s hs']
  have hcond : 4 * Real.exp 1 * D ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * μ₀ := by
    have hlamM : 4 * Real.exp 1 * (lam * (M / 2)) = ((d + 1 : ℕ) : ℝ) := by
      dsimp only [lam]; field_simp [(Real.exp_pos 1).ne', hM_pos.ne']; ring
    have : 4 * Real.exp 1 * D ^ 2 = (4 * Real.exp 1 * (lam * (M / 2))) * μ₀ := by
      dsimp only [D, μ₀]; ring
    rw [this, hlamM]
  let ind : Fin (6 * d) → ℝ := fun j => if v j = 0 then (0 : ℝ) else 1
  let pP : ℝ := ∑ j : Fin (6 * d), μP j * ind j
  let pM : ℝ := ∑ j : Fin (6 * d), μM j * ind j
  let τ : ℝ := ((pP + pM) / 2) * (k : ℝ)
  let T : (Fin N → Fin k) → ℝ := fun y => if τ ≤ E y then (1 : ℝ) else 0
  have hT : ∀ y, 0 ≤ T y ∧ T y ≤ 1 := fun y => by dsimp only [T]; split_ifs <;> norm_num
  let GP : (Fin k → Fin (6 * d)) → Prop := fun ω =>
    |∑ i : Fin k, v (ω i) - (k : ℝ) * (7 / 8)| ≤ (k : ℝ) / 8 ∧
    |∑ i : Fin k, ind (ω i) - (k : ℝ) * pP| < (k : ℝ) / 512
  let GM : (Fin k → Fin (6 * d)) → Prop := fun ω =>
    |∑ i : Fin k, v (ω i) - (k : ℝ) * (7 / 8)| ≤ (k : ℝ) / 8 ∧
    |∑ i : Fin k, ind (ω i) - (k : ℝ) * pM| < (k : ℝ) / 512
  have hGP_S : ∀ ω, GP ω → 0 < ∑ i : Fin k, v (ω i) := fun ω hω => by
    have := (abs_le.mp hω.1).1; linarith
  have hGM_S : ∀ ω, GM ω → 0 < ∑ i : Fin k, v (ω i) := fun ω hω => by
    have := (abs_le.mp hω.1).1; linarith
  have hP_min : ∀ (ω : Fin k → Fin (6 * d)) (hS : 0 < ∑ i : Fin k, v (ω i)),
      ∑ i : Fin k, v (ω i) ≤ (k : ℝ) →
      ∀ i : Fin k,
        pmfOfWeights (fun j => v (ω j)) (fun j => hv_nn (ω j)) hS i = 0 ∨
        ((Fintype.card (Fin k) : ℝ))⁻¹ ≤
          (pmfOfWeights (fun j => v (ω j)) (fun j => hv_nn (ω j)) hS i).toReal := by
    intro ω hS hSle i
    rw [pmfOfWeights_toReal]
    rcases hv_dichot (ω i) with hv0 | hv1
    · left
      have htr : (pmfOfWeights (fun j => v (ω j)) (fun j => hv_nn (ω j)) hS i).toReal = 0 := by
        rw [pmfOfWeights_toReal, hv0, zero_div]
      exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right (PMF.apply_ne_top _ _)
    · right
      simp only [Fintype.card_fin]
      rw [inv_eq_one_div, div_le_div_iff₀ hk_pos hS]
      nlinarith
  have hsupp_pmf : ∀ (ω : Fin k → Fin (6 * d)) (hS : 0 < ∑ i : Fin k, v (ω i)),
      (supportSize (pmfOfWeights (fun j => v (ω j)) (fun j => hv_nn (ω j)) hS) : ℝ) =
        ∑ i : Fin k, ind (ω i) := by
    intro ω hS
    rw [supportSize_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : pmfOfWeights (fun j => v (ω j)) (fun j => hv_nn (ω j)) hS i = 0 ↔ v (ω i) = 0 := by
      constructor
      · intro h0
        have htr : (pmfOfWeights (fun j => v (ω j)) (fun j => hv_nn (ω j)) hS i).toReal = 0 := by
          simp [h0]
        rw [pmfOfWeights_toReal] at htr
        exact (div_eq_zero_iff.mp htr).resolve_right hS.ne'
      · intro hv0
        have htr : (pmfOfWeights (fun j => v (ω j)) (fun j => hv_nn (ω j)) hS i).toReal = 0 := by
          rw [pmfOfWeights_toReal, hv0, zero_div]
        exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right (PMF.apply_ne_top _ _)
    by_cases hv0 : v (ω i) = 0
    · simp [ind, hv0, hiff.mpr hv0]
    · simp [ind, hv0, mt hiff.mp hv0]
  let μ_min : ℝ := (k : ℝ) / (144 * Real.log (k : ℝ))
  have hGP_lam : ∀ ω, GP ω →
      2 * (N : ℝ) ≤ lam * ∑ i : Fin k, v (ω i) ∧ μ_min ≤ lam * ∑ i : Fin k, v (ω i) := by
    intro ω hω
    have hS_ge : (3 / 4 : ℝ) * (k : ℝ) ≤ ∑ i : Fin k, v (ω i) := by
      have := (abs_le.mp hω.1).1; linarith
    have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hlam_ge : 1 / (54 * (d : ℝ)) ≤ lam := by
      dsimp only [lam, M]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [sq_nonneg (d : ℝ), hd_pos]
    have hprod_ge : μ_min ≤ lam * ∑ i : Fin k, v (ω i) := by
      calc μ_min = (k : ℝ) / (144 * Real.log (k : ℝ)) := rfl
        _ ≤ (k : ℝ) / (72 * (d : ℝ)) := by
            refine div_le_div_of_nonneg_left hk_pos.le (by positivity) (by linarith)
        _ = (1 / (54 * (d : ℝ))) * ((3 / 4 : ℝ) * (k : ℝ)) := by
            field_simp [hd_pos.ne']; ring
        _ ≤ lam * ∑ i : Fin k, v (ω i) :=
            mul_le_mul hlam_ge hS_ge (by positivity) hlam_pos.le
    refine ⟨?_, hprod_ge⟩
    have h2N : 2 * (N : ℝ) ≤ μ_min := by
      have hmul : 2 * ((k : ℝ) / (288 * Real.log (k : ℝ))) =
          (k : ℝ) / (144 * Real.log (k : ℝ)) := by ring
      dsimp only [μ_min]; linarith
    exact h2N.trans hprod_ge
  have hgp_to_acc : ∀ (ω : Fin k → Fin (6 * d)) (hS : 0 < ∑ i : Fin k, v (ω i)),
      ∑ i : Fin k, v (ω i) ≤ (k : ℝ) →
      (∀ y, E y < τ → ε ≤ |E y - (supportSize
          (pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) hS) : ℝ)| / (k : ℝ)) →
      7 / 8 ≤ ∑ y : Fin N → Fin k,
        (iid (pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) hS) N y).toReal * T y := by
    intro ω hS hSle hdet
    let Pω := pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) hS
    have hfail := hE Pω (hP_min ω hS hSle)
    simp only [Fintype.card_fin] at hfail
    rw [← sum_iid_indicator_eq_toOuterMeasure] at hfail
    have hcompl : ∑ y : Fin N → Fin k, (iid Pω N y).toReal * T y +
        ∑ y : Fin N → Fin k, (iid Pω N y).toReal * (if E y < τ then (1 : ℝ) else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ y, (iid Pω N y).toReal * T y +
          (iid Pω N y).toReal * (if E y < τ then (1 : ℝ) else 0) = (iid Pω N y).toReal :=
            fun y => by
        dsimp only [T]
        by_cases h : τ ≤ E y
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      simp_rw [hpt]; exact sum_toReal (iid Pω N)
    have hle_fail : ∑ y : Fin N → Fin k, (iid Pω N y).toReal * (if E y < τ then (1 : ℝ) else 0) ≤
        1 / 8 :=
      (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
        split_ifs with h1 h2
        · exact le_rfl
        · exact (h2 (hdet y h1)).elim
        · norm_num
        · exact le_rfl) ENNReal.toReal_nonneg).trans hfail
    linarith
  have hGP_acc : ∀ ω (hω : GP ω),
      7 / 8 ≤ ∑ y : Fin N → Fin k,
        (iid (pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGP_S ω hω)) N y).toReal *
          T y := fun ω hω =>
    hgp_to_acc ω (hGP_S ω hω) (by linarith [(abs_le.mp hω.1).2]) fun y hy => by
      rw [hsupp_pmf ω (hGP_S ω hω), le_div_iff₀ hk_pos]
      have h1 : (k : ℝ) * pP - (k : ℝ) / 512 < ∑ i : Fin k, ind (ω i) := by
        linarith [(abs_lt.mp hω.2).1]
      have h2 : τ + (k : ℝ) / 512 < ∑ i : Fin k, ind (ω i) := by
        dsimp only [τ]; nlinarith [hgap]
      rw [abs_of_neg (by linarith)]; nlinarith [hε_hi]
  have hGM_acc : ∀ ω (hω : GM ω),
      ∑ y : Fin N → Fin k,
        (iid (pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGM_S ω hω)) N y).toReal *
          T y ≤ 1 / 8 := by
    intro ω hω
    let Pω := pmfOfWeights (fun i => v (ω i)) (fun i => hv_nn (ω i)) (hGM_S ω hω)
    have hS_le : ∑ i : Fin k, v (ω i) ≤ (k : ℝ) := by
      have := (abs_le.mp hω.1).2; linarith
    have hfail := hE Pω (hP_min ω (hGM_S ω hω) hS_le)
    simp only [Fintype.card_fin] at hfail
    rw [← sum_iid_indicator_eq_toOuterMeasure] at hfail
    have hdet : ∀ y, τ ≤ E y → ε ≤ |E y - (supportSize Pω : ℝ)| / (k : ℝ) := fun y hy => by
      rw [hsupp_pmf ω (hGM_S ω hω), le_div_iff₀ hk_pos]
      have h1 : ∑ i : Fin k, ind (ω i) < (k : ℝ) * pM + (k : ℝ) / 512 := by
        linarith [(abs_lt.mp hω.2).2]
      have h2 : ∑ i : Fin k, ind (ω i) + (k : ℝ) / 512 < τ := by
        dsimp only [τ]; nlinarith [hgap]
      rw [abs_of_pos (by linarith)]
      nlinarith [hε_hi]
    refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
      dsimp only [T]
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 (hdet y h1)).elim
      · norm_num
      · exact le_rfl) ENNReal.toReal_nonneg).trans hfail
  have hηP : ∑ ω : Fin k →
    Fin (6 * d), prodPrior μP ω * (if GP ω then (0 : ℝ) else 1) ≤ 1 / 50 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_))
      (supportSize_lower_chebyshev hk hd_ge hd_le_2log hμP hsumP hv_bd hmeanP)
    by_cases h : GP ω <;> simp only [h, ↓reduceIte] <;> simp only [GP, pP, ind] at h <;>
      simp only [h, and_self, ↓reduceIte]
  have hηM : ∑ ω : Fin k →
    Fin (6 * d), prodPrior μM ω * (if GM ω then (0 : ℝ) else 1) ≤ 1 / 50 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun ω _ => ?_))
      (supportSize_lower_chebyshev hk hd_ge hd_le_2log hμM hsumM hv_bd hmeanM)
    by_cases h : GM ω <;> simp only [h, ↓reduceIte] <;> simp only [GM, pM, ind] at h <;>
      simp only [h, and_self, ↓reduceIte]
  have heng := momentMatching_lower_bound_engine hμP hsumP hμM hsumM hv_nn hlam_pos hμ₀_pos
    hbound hmom hcond hT GP GM hGP_S hGP_lam hGP_acc hGM_S hGM_acc hηP hηM
    (by norm_num) (by norm_num)
  have hexp_μ : Real.exp (-μ_min / 12) ≤ 1 / 100 := by
    have hμ_ge : 1200 ≤ μ_min := by
      dsimp only [μ_min]
      rw [le_div_iff₀ (by positivity)]
      have hk16 := log_le_sixteen_rpow (x := (k : ℝ)) (by exact_mod_cast (by omega : 1 ≤ k))
      have hk1516 : (1200 * 144 * 16 : ℝ) ≤ (k : ℝ) ^ (15 / 16 : ℝ) :=
        (by norm_num : (1200 * 144 * 16 : ℝ) ≤ (2 : ℝ) ^ (46 : ℕ)).trans
          (rpow_ge_of_pow_two_le (m := 50) (n := 46) hk (by norm_num) (by norm_num))
      calc 1200 * (144 * Real.log (k : ℝ))
          ≤ 1200 * (144 * (16 * (k : ℝ) ^ (1 / 16 : ℝ))) := by linarith only [hk16]
        _ = (1200 * 144 * 16) * (k : ℝ) ^ (1 / 16 : ℝ) := by ring
        _ ≤ (k : ℝ) ^ (15 / 16 : ℝ) * (k : ℝ) ^ (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right hk1516 (Real.rpow_pos_of_pos hk_pos _).le
        _ = (k : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
    have h100 : (100 : ℝ) ≤ Real.exp 100 := by linarith only [Real.add_one_le_exp (100 : ℝ)]
    calc Real.exp (-μ_min / 12) ≤ Real.exp (-100) := Real.exp_le_exp.mpr (by linarith only [hμ_ge])
      _ = (Real.exp 100)⁻¹ := Real.exp_neg 100
      _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) h100
  linarith only [heng, hexp_μ, hk_lt_pow]

/-- **Public Refutation of Literal `Ω(k / (ε² log k))` Optimality for Support-Size Estimation
(`main.tex:611`)**:
In the small-`ε` regime (`ε → 0⁺`), the literal `Ω(k / (ε² log k))` lower bound stated in Lemma 6
fails because `empiricalSupportSize` achieves zero error with probability `≥ 1 - exp (-k ^ (1 / 8))`
using only `N = ⌈k * (log k + k ^ (1 / 8))⌉` samples, completely independent of `ε`. -/
theorem disproof_supportSize_literal_inv_eps_sq :
    ¬ (∃ (k₀ : ℕ) (c : ℝ), 0 < c ∧
      ∀ k ≥ k₀, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ N : ℕ,
        (∃ E : (Fin N → Fin k) → ℝ,
          IsSupportSizeEstimator E ε (Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ)))) →
        c * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) ≤ (N : ℝ)) := by
  rintro ⟨k₀, c, hc, hbound⟩
  let k : ℕ := max k₀ 16
  have hk_k₀ : k₀ ≤ k := le_max_left _ _
  have hk16 : 16 ≤ k := le_max_right _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  let N : ℕ := Nat.ceil ((k : ℝ) * (Real.log (k : ℝ) + (k : ℝ) ^ (1 / 8 : ℝ)))
  have hN_ge : (k : ℝ) * (Real.log (k : ℝ) + (k : ℝ) ^ (1 / 8 : ℝ)) ≤ (N : ℝ) := Nat.le_ceil _
  let ε : ℝ := min (1 / 2) (Real.sqrt (c * (k : ℝ) / (2 * ((N : ℝ) + 1) * Real.log (k : ℝ))))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hest : IsSupportSizeEstimator (empiricalSupportSize (α := Fin k) (N := N)) ε
      (Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ))) := by
    rw [isSupportSizeEstimator_iff]
    intro P hmin
    simp only [Fintype.card_fin] at hmin ⊢
    have hmono :
        ((iid P N).toOuterMeasure
            {x | ε ≤ |empiricalSupportSize x - (supportSize P : ℝ)| / (k : ℝ)}).toReal ≤
        ((iid P N).toOuterMeasure
            {x | empiricalSupportSize x ≠ (supportSize P : ℝ)}).toReal := by
      rw [← sum_iid_indicator_eq_toOuterMeasure, ← sum_iid_indicator_eq_toOuterMeasure]
      refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; push Not at h2; rw [h2, sub_self, abs_zero, zero_div] at h1; linarith
      · norm_num
      · exact le_rfl
    calc ((iid P N).toOuterMeasure
            {x | ε ≤ |empiricalSupportSize x - (supportSize P : ℝ)| / (k : ℝ)}).toReal
        ≤ ((iid P N).toOuterMeasure
            {x | empiricalSupportSize x ≠ (supportSize P : ℝ)}).toReal := hmono
      _ ≤ (k : ℝ) * Real.exp (-(N : ℝ) / (k : ℝ)) := by
          simpa using empiricalSupportSize_ne_prob_le P (by simpa using hmin)
      _ ≤ (k : ℝ) * Real.exp (-(Real.log (k : ℝ) + (k : ℝ) ^ (1 / 8 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hk_pos.le
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ hk_pos]
          linarith
      _ = Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ)) := by
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hk_pos,
            ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
  have hlb := hbound k hk_k₀ ε hε_pos hε_lt1 N ⟨empiricalSupportSize, hest⟩
  have hε_sq : ε ^ 2 ≤ c * (k : ℝ) / (2 * ((N : ℝ) + 1) * Real.log (k : ℝ)) := by
    have hle : ε ≤ Real.sqrt (c * (k : ℝ) / (2 * ((N : ℝ) + 1) * Real.log (k : ℝ))) :=
      min_le_right _ _
    calc ε ^ 2 ≤ (Real.sqrt (c * (k : ℝ) / (2 * ((N : ℝ) + 1) * Real.log (k : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ hε_pos.le hle 2
      _ = c * (k : ℝ) / (2 * ((N : ℝ) + 1) * Real.log (k : ℝ)) :=
          Real.sq_sqrt (by positivity)
  have hbig : 2 * ((N : ℝ) + 1) ≤ c * ((k : ℝ) / (ε ^ 2 * Real.log (k : ℝ))) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hε_sq
      (by positivity : 0 ≤ 2 * ((N : ℝ) + 1) * Real.log (k : ℝ))
    have hcancel : 2 * ((N : ℝ) + 1) * Real.log (k : ℝ) *
        (c * (k : ℝ) / (2 * ((N : ℝ) + 1) * Real.log (k : ℝ))) = c * (k : ℝ) := by
      field_simp [(by positivity : (2 * ((N : ℝ) + 1) * Real.log (k : ℝ)) ≠ 0)]
    linarith
  linarith

end

end Papers.arxiv_2403_09033
