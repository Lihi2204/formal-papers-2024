module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananda Theertha Suresh, Andrew Thangaraj,
   Aditya Nanda Kishore Khandavally, "Rate of Model Collapse in Recursive Training",
   arXiv:2412.17646 (v1), https://arxiv.org/abs/2412.17646. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Iterated Exponential Sequence and Binomial Moment Bounds

This module formalizes the iterated exponential sequence $g_k$ defined by $g_1 = 1$ and
$g_{k+1} = 1 - e^{-g_k}$, together with the analytic exponential, harmonic, squared-sum, and
binomial-moment inequalities used in the Poisson and Bernoulli model-collapse analyses of
`arXiv:2412.17646v1`, under standard Lean axioms.

## Main declarations
- `gSeq`, `gSeq_def`, `gSeq_apply`, `gSeq_zero`, `gSeq_one`, `gSeq_succ_of_pos`, `gSeq_pos`,
  `gSeq_nonneg`, `gSeq_le_one`, `gSeq_lt_one`, `gSeq_succ_le`, `gSeq_antitoneOn`.
- `lemma_a_bound`, `lemma_poisson1`.
- `gSeq_le_two_div`, `sum_gSeq_sq_le_three`, `one_sub_exp_sq_add_exp_two_mul_le_one`.
- `lemma_upper_lambda`, `exists_counterexample_lemma_upper_lambda_unbounded`.
- `binom_exp_quad_lower_step`, `lemma_lower_lambda`.

## Source correspondence
- `arXiv:2412.17646v1` (`content_arxiv.tex`):
  - `\eqref{eq:gk}`: `gSeq`, `gSeq_zero`, `gSeq_one`, `gSeq_succ_of_pos`, `gSeq_pos`,
    `gSeq_le_one`, `gSeq_lt_one`, `gSeq_succ_le`, `gSeq_antitoneOn`.
  - `\label{lem:a_bound}`: `lemma_a_bound`.
  - `\label{lem:poisson1}`: `lemma_poisson1`.
  - `\label{lem:upper_lambda}`: `lemma_upper_lambda` (with `1 ≤ n` and `lam ≤ n`),
    `exists_counterexample_lemma_upper_lambda_unbounded`.
  - `\label{lem:lower_lambda}`: `lemma_lower_lambda`.
  - `\label{th:discrete_main}` supporting sharp bounds: `gSeq_le_two_div`,
    `sum_gSeq_sq_le_three`, `one_sub_exp_sq_add_exp_two_mul_le_one`,
    `binom_exp_quad_lower_step`.

## Formalization notes
- `\label{lem:upper_lambda}` omits the hypotheses `1 ≤ n` and `λ ≤ n` in the source statement;
  when `λ > n`, the inequality can fail, as witnessed by
  `exists_counterexample_lemma_upper_lambda_unbounded` at `n = 2`, `j = 1`, `λ = 10`.
-/

public section

namespace Papers.arxiv_2412_17646

/-! ### 1. The Iterated Exponential Sequence `gSeq` -/

/-- The iterated exponential sequence defined by `gSeq 0 = 0`, `gSeq 1 = 1`, and
`gSeq (k + 1) = 1 - Real.exp (-gSeq k)` for `1 ≤ k`. -/
noncomputable def gSeq (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((fun x : ℝ ↦ 1 - Real.exp (-x))^[k - 1] 1)

/-- Defining equation for `gSeq` as a function. -/
theorem gSeq_def :
    gSeq = fun k : ℕ ↦ if k = 0 then 0 else ((fun x : ℝ ↦ 1 - Real.exp (-x))^[k - 1] 1) := by
  rfl

/-- Pointwise evaluation of `gSeq`. -/
theorem gSeq_apply (k : ℕ) :
    gSeq k = if k = 0 then 0 else ((fun x : ℝ ↦ 1 - Real.exp (-x))^[k - 1] 1) := by
  rfl

/-- Base value of `gSeq` at `0`. -/
@[simp]
theorem gSeq_zero : gSeq 0 = 0 := by
  simp [gSeq_apply]

/-- Initial positive value of `gSeq` at `1`. -/
@[simp]
theorem gSeq_one : gSeq 1 = 1 := by
  simp [gSeq_apply]

/-- Recurrence relation for `gSeq` at positive indices `1 ≤ k`. -/
theorem gSeq_succ_of_pos {k : ℕ} (hk : 1 ≤ k) :
    gSeq (k + 1) = 1 - Real.exp (-gSeq k) := by
  have hk0 : k ≠ 0 := by omega
  have hks : k + 1 ≠ 0 := by omega
  rw [gSeq_apply, gSeq_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hks),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, Function.iterate_succ_apply']

/-- Positivity of `gSeq k` for all `1 ≤ k`. -/
theorem gSeq_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gSeq k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      rw [gSeq_succ_of_pos hm]
      have hexp : Real.exp (-gSeq m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith

/-- Nonnegativity of `gSeq k` for all `k : ℕ`. -/
theorem gSeq_nonneg (k : ℕ) : 0 ≤ gSeq k := by
  rcases k with _ | k
  · simp
  · exact (gSeq_pos (Nat.succ_pos k)).le

/-- Upper bound `gSeq k ≤ 1` for all `k : ℕ`. -/
theorem gSeq_le_one (k : ℕ) : gSeq k ≤ 1 := by
  rcases k with _ | _ | k
  · simp
  · simp
  · rw [gSeq_succ_of_pos (by omega)]
    have hexp : 0 < Real.exp (-gSeq (k + 1)) := Real.exp_pos _
    linarith

/-- Strict upper bound `gSeq k < 1` for all `2 ≤ k`. -/
theorem gSeq_lt_one {k : ℕ} (hk : 2 ≤ k) : gSeq k < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 2 = (m + 1) + 1 by omega, gSeq_succ_of_pos (by omega)]
  have hexp : 0 < Real.exp (-gSeq (m + 1)) := Real.exp_pos _
  linarith

/-- Stepwise monotonicity `gSeq (k + 1) ≤ gSeq k` for `1 ≤ k`. -/
theorem gSeq_succ_le {k : ℕ} (hk : 1 ≤ k) : gSeq (k + 1) ≤ gSeq k := by
  rw [gSeq_succ_of_pos hk]
  linarith [Real.one_sub_le_exp_neg (gSeq k)]

/-- Antitonicity of `gSeq` on `{k : ℕ | 1 ≤ k}`. -/
theorem gSeq_antitoneOn : AntitoneOn gSeq (Set.Ici 1) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hb hab
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 : 1 ≤ a + d := by omega
      exact (gSeq_succ_le h1).trans ih

/-! ### 2. Exponential Bounds and Harmonic Envelope -/

private lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ 1 - Real.exp (-x) := by
  let f : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.exp (-t) - 1 + t) t := by
    intro t
    have h1 := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_sub 1
    have h2 := (hasDerivAt_id t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    refine (h1.fun_sub h2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt)
    intro t
    rw [(hderiv t).deriv]
    linarith [Real.one_sub_le_exp_neg t]
  have h0 : f 0 ≤ f x := hmono hx
  have hf0 : f 0 = 0 := by simp [f]
  dsimp [f] at h0 hf0
  linarith

private lemma one_sub_exp_neg_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - Real.exp (-x) ≤ x - x ^ 2 / 3 := by
  have hexp : Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3 := by
    have hb := Real.exp_bound' hx0 hx1 (by norm_num : 0 < 3)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    norm_num at hb
    linarith
  have hnonneg : 0 ≤ 1 - x + x ^ 2 / 3 := by nlinarith [sq_nonneg x]
  have hmul : (1 - x + x ^ 2 / 3) * Real.exp x ≤
      (1 - x + x ^ 2 / 3) * (1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3) :=
    mul_le_mul_of_nonneg_left hexp hnonneg
  have hpoly : (1 - x + x ^ 2 / 3) * (1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3) ≤ 1 := by
    have hdiff : (1 - x + x ^ 2 / 3) * (1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3) - 1 =
        x ^ 2 / 54 * (-9 + 3 * x - 3 * x ^ 2 + 4 * x ^ 3) := by ring
    have hx3 : x ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hquad : -9 + 3 * x - 3 * x ^ 2 + 4 * x ^ 3 ≤ 0 := by nlinarith
    have hprod : x ^ 2 / 54 * (-9 + 3 * x - 3 * x ^ 2 + 4 * x ^ 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hquad
    linarith
  have hprod : (1 - x + x ^ 2 / 3) * Real.exp x ≤ 1 := hmul.trans hpoly
  have hinv : 1 - x + x ^ 2 / 3 ≤ Real.exp (-x) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact (le_div_iff₀ (Real.exp_pos x)).mpr (by linarith)
  linarith

private lemma one_sub_exp_neg_le_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ x - x ^ 2 / 2 + x ^ 3 / 6 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1 + t - t ^ 2 / 2 + t ^ 3 / 6
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 - t + t ^ 2 / 2 - Real.exp (-t)) t := by
    intro t
    have hexp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h1 := (hexp.sub_const 1).fun_add (hasDerivAt_id t)
    have h2 := (hasDerivAt_pow 2 t).div_const 2
    have h3 := (hasDerivAt_pow 3 t).div_const 6
    refine ((h1.fun_sub h2).fun_add h3).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      linarith [one_sub_exp_neg_ge ht.le]
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have hf0 : f 0 = 0 := by simp [f]
  dsimp [f] at h0 hf0
  linarith

/-- Two-sided exponential approximation for `(1 - a) ^ n` when `1 ≤ n` and `a ∈ [0, 1]`. -/
theorem lemma_a_bound (n : ℕ) (hn : 1 ≤ n) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp (-a * n) * (1 - n * a ^ 2) ≤ (1 - a) ^ n ∧ (1 - a) ^ n ≤ Real.exp (-a * n) := by
  rcases n with _ | m
  · omega
  · have hnonneg : 0 ≤ 1 - a := by linarith
    have hupper : (1 - a) ^ (m + 1) ≤ Real.exp (-a * (m + 1 : ℕ)) := by
      have h1 := pow_le_pow_left₀ hnonneg (Real.one_sub_le_exp_neg a) (m + 1)
      rw [← Real.exp_nat_mul] at h1
      have hexp : ((m + 1 : ℕ) : ℝ) * -a = -a * ((m + 1 : ℕ) : ℝ) := by ring
      rwa [hexp] at h1
    refine ⟨?_, hupper⟩
    have hpos_one_add : 0 ≤ 1 + a := by linarith
    have hadd_exp : (1 + a) ^ (m + 1) ≤ Real.exp (a * (m + 1 : ℕ)) := by
      have hle : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
      have h1 := pow_le_pow_left₀ hpos_one_add hle (m + 1)
      rw [← Real.exp_nat_mul] at h1
      have hexp : ((m + 1 : ℕ) : ℝ) * a = a * ((m + 1 : ℕ) : ℝ) := by ring
      rwa [hexp] at h1
    have hsq : 1 - ((m + 1 : ℕ) : ℝ) * a ^ 2 ≤ (1 - a ^ 2) ^ (m + 1) := by
      have ha2 : -2 ≤ -(a ^ 2) := by nlinarith
      have hb := one_add_mul_le_pow ha2 (m + 1)
      simpa [sub_eq_add_neg] using hb
    have hmul : 1 - ((m + 1 : ℕ) : ℝ) * a ^ 2 ≤
        (1 - a) ^ (m + 1) * Real.exp (a * (m + 1 : ℕ)) := by
      calc
        1 - ((m + 1 : ℕ) : ℝ) * a ^ 2 ≤ (1 - a ^ 2) ^ (m + 1) := hsq
        _ = ((1 - a) * (1 + a)) ^ (m + 1) := by ring_nf
        _ = (1 - a) ^ (m + 1) * (1 + a) ^ (m + 1) := mul_pow (1 - a) (1 + a) (m + 1)
        _ ≤ (1 - a) ^ (m + 1) * Real.exp (a * (m + 1 : ℕ)) :=
            mul_le_mul_of_nonneg_left hadd_exp (pow_nonneg hnonneg (m + 1))
    have hexp_pos : 0 < Real.exp (-a * (m + 1 : ℕ)) := Real.exp_pos _
    have hfin := mul_le_mul_of_nonneg_left hmul hexp_pos.le
    have hcancel : Real.exp (-a * (m + 1 : ℕ)) *
        ((1 - a) ^ (m + 1) * Real.exp (a * (m + 1 : ℕ))) = (1 - a) ^ (m + 1) := by
      rw [mul_left_comm, ← Real.exp_add]
      simp
    linarith

/-- Harmonic lower and upper envelope `1 / i ≤ gSeq i ≤ 3 / i` for all `1 ≤ i`. -/
theorem lemma_poisson1 {i : ℕ} (hi : 1 ≤ i) :
    1 / (i : ℝ) ≤ gSeq i ∧ gSeq i ≤ 3 / (i : ℝ) := by
  have hmono : Monotone (fun x : ℝ ↦ 1 - Real.exp (-x)) := by
    intro x y hxy
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  have hlower : ∀ m : ℕ, 1 ≤ m → 1 / (m : ℝ) ≤ gSeq m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
        rw [gSeq_succ_of_pos hk]
        have h1 : 1 - Real.exp (-(1 / (k : ℝ))) ≤ 1 - Real.exp (-gSeq k) := hmono ih
        have h2 : 1 / (k : ℝ) - (1 / (k : ℝ)) ^ 2 / 2 ≤ 1 - Real.exp (-(1 / (k : ℝ))) :=
          one_sub_exp_neg_ge (by positivity)
        have h3 : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) - (1 / (k : ℝ)) ^ 2 / 2 := by
          have hkpos : (0 : ℝ) < k := by positivity
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          rw [← sub_nonneg]
          have hid : 1 / (k : ℝ) - (1 / (k : ℝ)) ^ 2 / 2 - 1 / ((k + 1 : ℕ) : ℝ) =
              ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2 * ((k : ℝ) + 1)) := by
            push_cast
            field_simp
            ring
          rw [hid]
          positivity
        linarith
  refine ⟨hlower i hi, ?_⟩
  rcases Nat.lt_or_ge i 3 with hi3 | hi3
  · have h1 : gSeq i ≤ 1 := gSeq_le_one i
    have h2 : (i : ℝ) ≤ 3 := by exact_mod_cast (by omega : i ≤ 3)
    have hipos : (0 : ℝ) < i := by positivity
    rw [le_div_iff₀ hipos]
    nlinarith
  · clear hi
    induction i, hi3 using Nat.le_induction with
    | base =>
        calc
          gSeq 3 ≤ 1 := gSeq_le_one 3
          _ = 3 / ((3 : ℕ) : ℝ) := by norm_num
    | succ k hk ih =>
        rw [gSeq_succ_of_pos (by omega)]
        have hkpos : (0 : ℝ) < k := by positivity
        have hk1 : 3 / (k : ℝ) ≤ 1 := by
          rw [div_le_one hkpos]
          exact_mod_cast hk
        have h1 : 1 - Real.exp (-gSeq k) ≤ 1 - Real.exp (-(3 / (k : ℝ))) := hmono ih
        have h2 : 1 - Real.exp (-(3 / (k : ℝ))) ≤ 3 / (k : ℝ) - (3 / (k : ℝ)) ^ 2 / 3 :=
          one_sub_exp_neg_le (by positivity) hk1
        have h3 : 3 / (k : ℝ) - (3 / (k : ℝ)) ^ 2 / 3 ≤ 3 / ((k + 1 : ℕ) : ℝ) := by
          rw [← sub_nonneg]
          have hid : 3 / ((k + 1 : ℕ) : ℝ) - (3 / (k : ℝ) - (3 / (k : ℝ)) ^ 2 / 3) =
              3 / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) := by
            push_cast
            field_simp
            ring
          rw [hid]
          positivity
        linarith

/-! ### 3. Sharp Recurrence Bounds for `gSeq` -/

/-- Sharp harmonic upper bound `gSeq k ≤ 2 / k` for all `1 ≤ k`. -/
theorem gSeq_le_two_div {k : ℕ} (hk : 1 ≤ k) : gSeq k ≤ 2 / (k : ℝ) := by
  have hmono : Monotone (fun x : ℝ ↦ 1 - Real.exp (-x)) := by
    intro x y hxy
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have hk' : 2 ≤ k := by omega
    clear hk hk2
    induction k, hk' using Nat.le_induction with
    | base =>
        calc
          gSeq 2 ≤ 1 := gSeq_le_one 2
          _ = 2 / ((2 : ℕ) : ℝ) := by norm_num
    | succ m hm ih =>
        rw [gSeq_succ_of_pos (by omega)]
        have h1 : 1 - Real.exp (-gSeq m) ≤ 1 - Real.exp (-(2 / (m : ℝ))) := hmono ih
        have h2 : 1 - Real.exp (-(2 / (m : ℝ))) ≤
            2 / (m : ℝ) - (2 / (m : ℝ)) ^ 2 / 2 + (2 / (m : ℝ)) ^ 3 / 6 :=
          one_sub_exp_neg_le_cubic (by positivity)
        have h3 : 2 / (m : ℝ) - (2 / (m : ℝ)) ^ 2 / 2 + (2 / (m : ℝ)) ^ 3 / 6 ≤
            2 / ((m + 1 : ℕ) : ℝ) := by
          have hmpos : (0 : ℝ) < m := by positivity
          have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
          rw [← sub_nonneg]
          have hid : 2 / ((m + 1 : ℕ) : ℝ) -
              (2 / (m : ℝ) - (2 / (m : ℝ)) ^ 2 / 2 + (2 / (m : ℝ)) ^ 3 / 6) =
              2 * ((m : ℝ) - 2) / (3 * (m : ℝ) ^ 3 * ((m : ℝ) + 1)) := by
            push_cast
            field_simp
            ring
          rw [hid]
          have hnum : 0 ≤ 2 * ((m : ℝ) - 2) := by linarith
          exact div_nonneg hnum (by positivity)
        linarith

private lemma gSeq_two_le : gSeq 2 ≤ 0.6322 := by
  rw [gSeq_succ_of_pos le_rfl, gSeq_one]
  linarith [Real.exp_neg_one_gt_d9]

private lemma gSeq_three_le : gSeq 3 ≤ 0.48 := by
  have hmono : Monotone (fun x : ℝ ↦ 1 - Real.exp (-x)) := by
    intro x y hxy
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  rw [show (3 : ℕ) = 2 + 1 by rfl, gSeq_succ_of_pos (by omega)]
  have h1 : 1 - Real.exp (-gSeq 2) ≤ 1 - Real.exp (-0.6322) := hmono gSeq_two_le
  have h2 : 1 - Real.exp (-0.6322) ≤ 0.6322 - 0.6322 ^ 2 / 2 + 0.6322 ^ 3 / 6 :=
    one_sub_exp_neg_le_cubic (by norm_num)
  linarith

private lemma gSeq_four_le : gSeq 4 ≤ 0.5 := by
  have h := gSeq_le_two_div (k := 4) (by omega)
  norm_num at h ⊢
  linarith

/-- Sum-of-squares bound `∑ m ∈ Finset.Icc 1 k, gSeq m ^ 2 ≤ 3` for all `k : ℕ`. -/
theorem sum_gSeq_sq_le_three (k : ℕ) : (∑ m ∈ Finset.Icc 1 k, gSeq m ^ 2) ≤ 3 := by
  have hsub : Finset.Icc 1 k ⊆ Finset.Icc 1 4 ∪ Finset.Icc 5 k := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 4) (Finset.Icc 5 k) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_Icc] at hm1 hm2
    omega
  have hsplit : ∑ m ∈ Finset.Icc 1 k, gSeq m ^ 2 ≤
      (∑ m ∈ Finset.Icc 1 4, gSeq m ^ 2) + ∑ m ∈ Finset.Icc 5 k, gSeq m ^ 2 := by
    calc
      ∑ m ∈ Finset.Icc 1 k, gSeq m ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 4 ∪ Finset.Icc 5 k, gSeq m ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ ↦ sq_nonneg _)
      _ = (∑ m ∈ Finset.Icc 1 4, gSeq m ^ 2) + ∑ m ∈ Finset.Icc 5 k, gSeq m ^ 2 :=
            Finset.sum_union hdisj
  have hhead : ∑ m ∈ Finset.Icc 1 4, gSeq m ^ 2 ≤ 2 := by
    have h4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, gSeq_one, one_pow]
    have hg2 : gSeq 2 ^ 2 ≤ 0.6322 ^ 2 :=
      sq_le_sq' (by linarith [gSeq_nonneg 2]) gSeq_two_le
    have hg3 : gSeq 3 ^ 2 ≤ 0.48 ^ 2 :=
      sq_le_sq' (by linarith [gSeq_nonneg 3]) gSeq_three_le
    have hg4 : gSeq 4 ^ 2 ≤ 0.5 ^ 2 :=
      sq_le_sq' (by linarith [gSeq_nonneg 4]) gSeq_four_le
    linarith
  have htele : ∀ n : ℕ, 5 ≤ n →
      ∑ m ∈ Finset.Ico 5 (n + 1), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
        1 / 4 - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top (by omega : 5 ≤ m + 1), ih]
        simp only [Nat.add_sub_cancel]
        ring
  have htail : ∑ m ∈ Finset.Icc 5 k, gSeq m ^ 2 ≤ 1 := by
    rcases lt_or_ge k 5 with hk5 | hk5
    · have hemp : Finset.Icc 5 k = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hemp]
    · have hterm : ∀ m ∈ Finset.Icc 5 k,
          gSeq m ^ 2 ≤ 4 * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm1 : 1 ≤ m := by omega
        have hle := gSeq_le_two_div hm1
        have hsq : gSeq m ^ 2 ≤ (2 / (m : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [gSeq_nonneg m, show (0 : ℝ) ≤ 2 / (m : ℝ) by positivity]) hle
        have hmpos : (0 : ℝ) < m := by positivity
        have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (5 : ℝ) ≤ m := by exact_mod_cast hm.1
          linarith
        have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub hm1, Nat.cast_one]
        have hdiff : 4 * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) - (2 / (m : ℝ)) ^ 2 =
            4 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by
          rw [hcast]
          field_simp
          ring
        have hpos : 0 ≤ 4 / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by positivity
        linarith
      have hsum_le : ∑ m ∈ Finset.Icc 5 k, gSeq m ^ 2 ≤
          4 * ∑ m ∈ Finset.Icc 5 k, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      have hIcc : Finset.Icc 5 k = Finset.Ico 5 (k + 1) := rfl
      rw [hIcc]
      rw [hIcc] at hsum_le
      rw [htele k hk5] at hsum_le
      have hkpos : 0 ≤ 1 / (k : ℝ) := by positivity
      linarith
  linarith

/-- Analytic inequality `(1 - exp (-x))^2 + exp (2 * (1 - exp (-x) - x)) ≤ 1` for `0 ≤ x`. -/
theorem one_sub_exp_sq_add_exp_two_mul_le_one {x : ℝ} (hx : 0 ≤ x) :
    (1 - Real.exp (-x)) ^ 2 + Real.exp (2 * (1 - Real.exp (-x) - x)) ≤ 1 := by
  let t : ℝ := 1 - Real.exp (-x)
  have ht0 : 0 ≤ t := by
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp [t]
    linarith
  have ht1 : t < 1 := by
    have : 0 < Real.exp (-x) := Real.exp_pos (-x)
    dsimp [t]
    linarith
  have hlog : 2 * t ≤ Real.log ((1 + t) / (1 - t)) := by
    have hsum := Real.sum_range_le_log_div ht0 ht1 1
    simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one] at hsum
    linarith
  have hexp_le : Real.exp (2 * t) ≤ (1 + t) / (1 - t) := by
    have h1t : 0 < 1 + t := by linarith
    have h2t : 0 < 1 - t := by linarith
    calc
      Real.exp (2 * t) ≤ Real.exp (Real.log ((1 + t) / (1 - t))) := Real.exp_le_exp.mpr hlog
      _ = (1 + t) / (1 - t) := Real.exp_log (div_pos h1t h2t)
  have hsq : (1 - t) ^ 2 * Real.exp (2 * t) ≤ 1 - t ^ 2 := by
    have h2t : 0 < 1 - t := by linarith
    have hmul := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (1 - t))
    have heq : (1 - t) ^ 2 * ((1 + t) / (1 - t)) = 1 - t ^ 2 := by
      field_simp
      ring
    linarith
  have hrewrite : Real.exp (2 * (1 - Real.exp (-x) - x)) = (1 - t) ^ 2 * Real.exp (2 * t) := by
    have h1t : 1 - t = Real.exp (-x) := by dsimp [t]; ring
    rw [h1t, show Real.exp (-x) ^ 2 = Real.exp (2 * (-x)) by rw [← Real.exp_nat_mul]; simp,
      ← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  rw [hrewrite]
  dsimp [t] at hsq ⊢
  linarith

/-! ### 4. Binomial Moment Identities and Inductive Step Bounds -/

private lemma sum_choose_mul_pow (n : ℕ) (x y : ℝ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * x ^ i * y ^ (n - i)) = (x + y) ^ n := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma sum_choose_mul_idx_mul_pow (n : ℕ) (x y : ℝ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (i : ℝ) * x ^ i * y ^ (n - i)) =
      (n : ℝ) * x * (x + y) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.succ_sub_one]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * x ^ (k + 1) * y ^ (m + 1 - (k + 1)) =
        ((m + 1 : ℕ) : ℝ) * x * ((m.choose k : ℝ) * x ^ k * y ^ (m - k)) := by
      intro k _
      have hch : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
      have hpow : x ^ (k + 1) = x * x ^ k := pow_succ' x k
      rw [Nat.succ_sub_succ_eq_sub, hpow]
      calc
        ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) * (x * x ^ k) * y ^ (m - k)
          = (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (x * x ^ k) * y ^ (m - k) := by
              ring
        _ = ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) * (x * x ^ k) * y ^ (m - k) := by rw [hch]
        _ = ((m + 1 : ℕ) : ℝ) * x * ((m.choose k : ℝ) * x ^ k * y ^ (m - k)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_mul_pow]

private lemma sum_choose_mul_idx_sq_mul_pow (n : ℕ) (x y : ℝ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (i : ℝ) ^ 2 * x ^ i * y ^ (n - i)) =
      (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 * (x + y) ^ (n - 2) + (n : ℝ) * x * (x + y) ^ (n - 1) := by
  rcases n with _ | _ | m
  · simp
  · simp [Finset.sum_range_succ]
  · have hsplit : ∀ i ∈ Finset.range (m + 2 + 1),
        ((m + 2).choose i : ℝ) * (i : ℝ) ^ 2 * x ^ i * y ^ (m + 2 - i) =
        ((m + 2).choose i : ℝ) * ((i : ℝ) * ((i : ℝ) - 1)) * x ^ i * y ^ (m + 2 - i) +
          ((m + 2).choose i : ℝ) * (i : ℝ) * x ^ i * y ^ (m + 2 - i) := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, sum_choose_mul_idx_mul_pow]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [Finset.sum_range_succ']
    simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((m + 2).choose (k + 2) : ℝ) * (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) *
          x ^ (k + 2) * y ^ (m + 2 - (k + 2)) =
        ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * x ^ 2 *
          ((m.choose k : ℝ) * x ^ k * y ^ (m - k)) := by
      intro k _
      have h1 : ((m + 2).choose (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ) =
          ((m + 2 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq (m + 1) (k + 1)).symm
      have h2 : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
      have hsub1 : ((k + 2 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hsub2 : ((m + 2 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      have hpow : x ^ (k + 2) = x ^ 2 * x ^ k := by ring
      have hsub_nat : m + 2 - (k + 2) = m - k := by omega
      rw [hsub1, hsub2, hpow, hsub_nat]
      calc
        ((m + 2).choose (k + 2) : ℝ) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            (x ^ 2 * x ^ k) * y ^ (m - k)
          = (((m + 2).choose (k + 2) : ℝ) * ((k + 2 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) *
              (x ^ 2 * x ^ k) * y ^ (m - k) := by ring
        _ = ((m + 2 : ℕ) : ℝ) * (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
              (x ^ 2 * x ^ k) * y ^ (m - k) := by rw [h1]; ring
        _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * x ^ 2 *
              ((m.choose k : ℝ) * x ^ k * y ^ (m - k)) := by rw [h2]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_mul_pow,
      show m + 1 + 1 - 2 = m by omega]

/-- Upper bound on the binomial-exponential step for `1 ≤ n`, `1 ≤ j`, and `0 ≤ lam ≤ n`. -/
theorem lemma_upper_lambda {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlamn : lam ≤ n) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i *
      (1 - lam / n) ^ (n - i) * Real.exp (-(i : ℝ) * gSeq j)) ≤
      Real.exp (-lam * gSeq (j + 1)) := by
  let p : ℝ := lam / n
  let r : ℝ := Real.exp (-gSeq j)
  have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i *
      (1 - lam / n) ^ (n - i) * Real.exp (-(i : ℝ) * gSeq j)) =
      (1 - p * gSeq (j + 1)) ^ n := by
    have hterm : ∀ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (lam / n) ^ i * (1 - lam / n) ^ (n - i) *
          Real.exp (-(i : ℝ) * gSeq j) =
        (n.choose i : ℝ) * (p * r) ^ i * (1 - p) ^ (n - i) := by
      intro i _
      have hexp : Real.exp (-(i : ℝ) * gSeq j) = r ^ i := by
        dsimp [r]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hexp, mul_pow]
      dsimp [p]
      ring
    rw [Finset.sum_congr rfl hterm, sum_choose_mul_pow]
    congr 1
    rw [gSeq_succ_of_pos hj]
    dsimp [r]
    ring
  rw [hsum]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hp0 : 0 ≤ p := div_nonneg hlam0 (by positivity)
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).mpr hlamn
  have hg0 : 0 ≤ gSeq (j + 1) := gSeq_nonneg (j + 1)
  have hg1 : gSeq (j + 1) ≤ 1 := gSeq_le_one (j + 1)
  have hq0 : 0 ≤ 1 - p * gSeq (j + 1) := by nlinarith
  have hpow := pow_le_pow_left₀ hq0 (Real.one_sub_le_exp_neg (p * gSeq (j + 1))) n
  rw [← Real.exp_nat_mul] at hpow
  have hexp_eq : (n : ℝ) * -(p * gSeq (j + 1)) = -lam * gSeq (j + 1) := by
    dsimp [p]
    field_simp
  rwa [hexp_eq] at hpow

/-- Counterexample showing `lemma_upper_lambda` fails without `lam ≤ n`, at `n = 2, j = 1,
lam = 10`. -/
theorem exists_counterexample_lemma_upper_lambda_unbounded :
    ∃ n j : ℕ, 1 ≤ n ∧ 1 ≤ j ∧ ∃ lam : ℝ, 0 ≤ lam ∧
      Real.exp (-lam * gSeq (j + 1)) <
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i *
          (1 - lam / n) ^ (n - i) * Real.exp (-(i : ℝ) * gSeq j) := by
  refine ⟨2, 1, by omega, by omega, 10, by norm_num, ?_⟩
  have hsum : ∑ i ∈ Finset.range (2 + 1), ((2 : ℕ).choose i : ℝ) * (10 / ((2 : ℕ) : ℝ)) ^ i *
      (1 - 10 / ((2 : ℕ) : ℝ)) ^ (2 - i) * Real.exp (-(i : ℝ) * gSeq 1) =
      (1 - 5 * gSeq 2) ^ 2 := by
    have h2 : gSeq 2 = 1 - Real.exp (-1) := by rw [gSeq_succ_of_pos le_rfl, gSeq_one]
    have hexp2 : Real.exp (-((2 : ℕ) : ℝ)) = Real.exp (-1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [h2]
    norm_num [Finset.sum_range_succ, gSeq_one]
    rw [show Real.exp (-2) = Real.exp (-1) ^ 2 by simpa using hexp2]
    ring
  rw [show (1 + 1 : ℕ) = 2 by rfl, hsum]
  have hg2_pos : 0 < gSeq 2 := gSeq_pos (by omega)
  have hlhs : Real.exp (-10 * gSeq 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hg2_half : 1 / 2 < gSeq 2 := by
    rw [gSeq_succ_of_pos le_rfl, gSeq_one]
    linarith [Real.exp_neg_one_lt_half]
  have hrhs : 1 < (1 - 5 * gSeq 2) ^ 2 := by nlinarith
  exact hlhs.trans hrhs

/-- Sharp quadratic binomial-exponential lower step used in the `0.5` discrete bound. -/
theorem binom_exp_quad_lower_step {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) {a b lam : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlam0 : 0 ≤ lam) (hlamn : lam ≤ n) :
    Real.exp (-lam * gSeq (j + 1)) *
      (1 - ((gSeq (j + 1) ^ 2 + a * Real.exp (2 * (gSeq (j + 1) - gSeq j))) * lam ^ 2 +
        (b + a) * Real.exp (gSeq (j + 1) - gSeq j) * lam) / n) ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i *
        (1 - lam / n) ^ (n - i) * Real.exp (-(i : ℝ) * gSeq j) *
        (1 - (a * (i : ℝ) ^ 2 + b * (i : ℝ)) / n) := by
  let p : ℝ := lam / n
  let r : ℝ := Real.exp (-gSeq j)
  let x : ℝ := p * r
  let y : ℝ := 1 - p
  let q : ℝ := 1 - p * gSeq (j + 1)
  have hxy : x + y = q := by
    dsimp [x, y, q, r]
    rw [gSeq_succ_of_pos hj]
    ring
  have hsum : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i *
      (1 - lam / n) ^ (n - i) * Real.exp (-(i : ℝ) * gSeq j) *
      (1 - (a * (i : ℝ) ^ 2 + b * (i : ℝ)) / n) =
      q ^ n - a * ((n : ℝ) - 1) * x ^ 2 * q ^ (n - 2) - (b + a) * x * q ^ (n - 1) := by
    have hterm : ∀ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * (lam / n) ^ i * (1 - lam / n) ^ (n - i) *
          Real.exp (-(i : ℝ) * gSeq j) * (1 - (a * (i : ℝ) ^ 2 + b * (i : ℝ)) / n) =
        (n.choose i : ℝ) * x ^ i * y ^ (n - i) -
          (a / n) * ((n.choose i : ℝ) * (i : ℝ) ^ 2 * x ^ i * y ^ (n - i)) -
          (b / n) * ((n.choose i : ℝ) * (i : ℝ) * x ^ i * y ^ (n - i)) := by
      intro i _
      have hexp : Real.exp (-(i : ℝ) * gSeq j) = r ^ i := by
        dsimp [r]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      have hpow : x ^ i = (lam / n) ^ i * Real.exp (-(i : ℝ) * gSeq j) := by
        dsimp [x, p]
        rw [mul_pow, hexp]
      rw [hpow]
      dsimp [y, p]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, sum_choose_mul_pow, sum_choose_mul_idx_sq_mul_pow,
      sum_choose_mul_idx_mul_pow, hxy]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [hsum]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hp0 : 0 ≤ p := div_nonneg hlam0 hn_pos.le
  have hp1 : p ≤ 1 := (div_le_one hn_pos).mpr hlamn
  have hg0 : 0 ≤ gSeq (j + 1) := gSeq_nonneg (j + 1)
  have hg1 : gSeq (j + 1) ≤ 1 := gSeq_le_one (j + 1)
  have hpg0 : 0 ≤ p * gSeq (j + 1) := mul_nonneg hp0 hg0
  have hpg1 : p * gSeq (j + 1) ≤ 1 := by nlinarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq_le_exp : q ≤ Real.exp (-p * gSeq (j + 1)) := by
    have hle := Real.one_sub_le_exp_neg (p * gSeq (j + 1))
    rw [← neg_mul] at hle
    exact hle
  have hq_pow_le : ∀ k : ℕ, q ^ k ≤ Real.exp (-(k : ℝ) * (p * gSeq (j + 1))) := by
    intro k
    have hk := pow_le_pow_left₀ hq0 hq_le_exp k
    rw [← Real.exp_nat_mul] at hk
    convert hk using 2
    ring
  have hterm1 :
      Real.exp (-lam * gSeq (j + 1)) * (1 - gSeq (j + 1) ^ 2 * lam ^ 2 / n) ≤ q ^ n := by
    have hbound := (lemma_a_bound n hn hpg0 hpg1).1
    have hmul_eq : -(p * gSeq (j + 1)) * (n : ℝ) = -lam * gSeq (j + 1) := by
      dsimp [p]
      field_simp
    have hsq_eq : (n : ℝ) * (p * gSeq (j + 1)) ^ 2 = gSeq (j + 1) ^ 2 * lam ^ 2 / n := by
      dsimp [p]
      field_simp
    dsimp [q]
    rwa [hmul_eq, hsq_eq] at hbound
  have hterm2 : a * ((n : ℝ) - 1) * x ^ 2 * q ^ (n - 2) ≤
      Real.exp (-lam * gSeq (j + 1)) *
        (a * Real.exp (2 * (gSeq (j + 1) - gSeq j)) * lam ^ 2 / n) := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · simp only [Nat.cast_one, sub_self, mul_zero, zero_mul]
      positivity
    · have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n)]
        norm_num
      have hq2 := hq_pow_le (n - 2)
      rw [hcast] at hq2
      have hmul_exp : Real.exp (-2 * gSeq j) * q ^ (n - 2) ≤
          Real.exp (-lam * gSeq (j + 1) + 2 * (gSeq (j + 1) - gSeq j)) := by
        have h1 := mul_le_mul_of_nonneg_left hq2 (Real.exp_pos (-2 * gSeq j)).le
        rw [← Real.exp_add] at h1
        refine h1.trans (Real.exp_le_exp.mpr ?_)
        have hexp_eq : -2 * gSeq j + -((n : ℝ) - 2) * (p * gSeq (j + 1)) =
            -lam * gSeq (j + 1) + 2 * (p * gSeq (j + 1) - gSeq j) := by
          dsimp [p]
          field_simp
          ring
        rw [hexp_eq]
        have : p * gSeq (j + 1) ≤ gSeq (j + 1) := by nlinarith
        linarith
      have hx2 : x ^ 2 = (lam / n) ^ 2 * Real.exp (-2 * gSeq j) := by
        dsimp [x, p, r]
        rw [mul_pow, ← Real.exp_nat_mul]
        congr 2
        ring
      have hn1_le : ((n : ℝ) - 1) / n ≤ 1 := by
        rw [div_le_one hn_pos]
        linarith
      have hcoeff : a * ((n : ℝ) - 1) * (lam / n) ^ 2 ≤ a * lam ^ 2 / n := by
        have h1 : a * ((n : ℝ) - 1) * (lam / n) ^ 2 =
            (((n : ℝ) - 1) / n) * (a * lam ^ 2 / n) := by
          field_simp
        rw [h1]
        have hnonneg : 0 ≤ a * lam ^ 2 / n := by positivity
        simpa using mul_le_mul_of_nonneg_right hn1_le hnonneg
      calc
        a * ((n : ℝ) - 1) * x ^ 2 * q ^ (n - 2)
          = (a * ((n : ℝ) - 1) * (lam / n) ^ 2) * (Real.exp (-2 * gSeq j) * q ^ (n - 2)) := by
              rw [hx2]; ring
        _ ≤ (a * lam ^ 2 / n) * Real.exp (-lam * gSeq (j + 1) + 2 * (gSeq (j + 1) - gSeq j)) :=
            mul_le_mul hcoeff hmul_exp (by positivity) (by positivity)
        _ = Real.exp (-lam * gSeq (j + 1)) *
              (a * Real.exp (2 * (gSeq (j + 1) - gSeq j)) * lam ^ 2 / n) := by
            rw [Real.exp_add]
            ring
  have hterm3 : (b + a) * x * q ^ (n - 1) ≤
      Real.exp (-lam * gSeq (j + 1)) *
        ((b + a) * Real.exp (gSeq (j + 1) - gSeq j) * lam / n) := by
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have hq1 := hq_pow_le (n - 1)
    rw [hcast] at hq1
    have hmul_exp : Real.exp (-gSeq j) * q ^ (n - 1) ≤
        Real.exp (-lam * gSeq (j + 1) + (gSeq (j + 1) - gSeq j)) := by
      have h1 := mul_le_mul_of_nonneg_left hq1 (Real.exp_pos (-gSeq j)).le
      rw [← Real.exp_add] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hexp_eq : -gSeq j + -((n : ℝ) - 1) * (p * gSeq (j + 1)) =
          -lam * gSeq (j + 1) + (p * gSeq (j + 1) - gSeq j) := by
        dsimp [p]
        field_simp
        ring
      rw [hexp_eq]
      have : p * gSeq (j + 1) ≤ gSeq (j + 1) := by nlinarith
      linarith
    have hnonneg : 0 ≤ (b + a) * p := mul_nonneg (by linarith) hp0
    calc
      (b + a) * x * q ^ (n - 1)
        = ((b + a) * p) * (Real.exp (-gSeq j) * q ^ (n - 1)) := by
            dsimp [x, r]
            ring
      _ ≤ ((b + a) * p) * Real.exp (-lam * gSeq (j + 1) + (gSeq (j + 1) - gSeq j)) :=
          mul_le_mul_of_nonneg_left hmul_exp hnonneg
      _ = Real.exp (-lam * gSeq (j + 1)) *
            ((b + a) * Real.exp (gSeq (j + 1) - gSeq j) * lam / n) := by
          rw [Real.exp_add]
          dsimp [p]
          ring
  have hid : Real.exp (-lam * gSeq (j + 1)) *
        (1 - ((gSeq (j + 1) ^ 2 + a * Real.exp (2 * (gSeq (j + 1) - gSeq j))) * lam ^ 2 +
          (b + a) * Real.exp (gSeq (j + 1) - gSeq j) * lam) / n) =
      Real.exp (-lam * gSeq (j + 1)) * (1 - gSeq (j + 1) ^ 2 * lam ^ 2 / n) -
        Real.exp (-lam * gSeq (j + 1)) *
          (a * Real.exp (2 * (gSeq (j + 1) - gSeq j)) * lam ^ 2 / n) -
        Real.exp (-lam * gSeq (j + 1)) *
          ((b + a) * Real.exp (gSeq (j + 1) - gSeq j) * lam / n) := by
    ring
  linarith

/-- Inductive step lower bound for the binomial-exponential expectation in the Bernoulli
analysis. -/
theorem lemma_lower_lambda {n j : ℕ} (hn : 1 ≤ n) (hj : 1 ≤ j) {c₁ c₂ lam : ℝ}
    (hc₁ : 1 ≤ c₁) (hc₂ : 0 ≤ c₂) (hlam0 : 0 ≤ lam) (hlamn : lam ≤ n) :
    Real.exp (-lam * gSeq (j + 1)) *
      (1 - (c₁ * lam ^ 2 + (c₁ + c₂) * lam) / n * ∑ m ∈ Finset.Icc 1 j.succ, gSeq m ^ 2) ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i *
        (1 - lam / n) ^ (n - i) * Real.exp (-(i : ℝ) * gSeq j) *
        (1 - (c₁ * (i : ℝ) ^ 2 + c₂ * (i : ℝ)) / n * ∑ m ∈ Finset.Icc 1 j, gSeq m ^ 2) := by
  let S : ℝ := ∑ m ∈ Finset.Icc 1 j, gSeq m ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  have hS_succ : ∑ m ∈ Finset.Icc 1 j.succ, gSeq m ^ 2 = S + gSeq (j + 1) ^ 2 := by
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
  have hstep := binom_exp_quad_lower_step hn hj (a := c₁ * S) (b := c₂ * S)
    (mul_nonneg (by linarith) hS0) (mul_nonneg hc₂ hS0) hlam0 hlamn
  have hrhs_eq : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i *
        (1 - lam / n) ^ (n - i) * Real.exp (-(i : ℝ) * gSeq j) *
        (1 - (c₁ * S * (i : ℝ) ^ 2 + c₂ * S * (i : ℝ)) / n)) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (lam / n) ^ i *
        (1 - lam / n) ^ (n - i) * Real.exp (-(i : ℝ) * gSeq j) *
        (1 - (c₁ * (i : ℝ) ^ 2 + c₂ * (i : ℝ)) / n * S) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrhs_eq] at hstep
  have hdiff_le : gSeq (j + 1) - gSeq j ≤ 0 := sub_nonpos.mpr (gSeq_succ_le hj)
  have hexp1 : Real.exp (gSeq (j + 1) - gSeq j) ≤ 1 := Real.exp_le_one_iff.mpr hdiff_le
  have hexp2 : Real.exp (2 * (gSeq (j + 1) - gSeq j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hquad_coeff : gSeq (j + 1) ^ 2 + c₁ * S * Real.exp (2 * (gSeq (j + 1) - gSeq j)) ≤
      c₁ * (S + gSeq (j + 1) ^ 2) := by
    have hc1_sq : gSeq (j + 1) ^ 2 ≤ c₁ * gSeq (j + 1) ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hc₁
    have hexp_le : c₁ * S * Real.exp (2 * (gSeq (j + 1) - gSeq j)) ≤ c₁ * S := by
      simpa using mul_le_mul_of_nonneg_left hexp2 (mul_nonneg (by linarith) hS0)
    linarith
  have hlin_coeff : (c₂ * S + c₁ * S) * Real.exp (gSeq (j + 1) - gSeq j) ≤
      (c₁ + c₂) * (S + gSeq (j + 1) ^ 2) := by
    have h1 : (c₂ * S + c₁ * S) * Real.exp (gSeq (j + 1) - gSeq j) ≤ c₂ * S + c₁ * S := by
      simpa using mul_le_mul_of_nonneg_left hexp1 (by nlinarith)
    have h2 : 0 ≤ (c₁ + c₂) * gSeq (j + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hnum_le : (gSeq (j + 1) ^ 2 + c₁ * S * Real.exp (2 * (gSeq (j + 1) - gSeq j))) * lam ^ 2 +
        (c₂ * S + c₁ * S) * Real.exp (gSeq (j + 1) - gSeq j) * lam ≤
      (c₁ * lam ^ 2 + (c₁ + c₂) * lam) * (S + gSeq (j + 1) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hquad_coeff (sq_nonneg lam)
    have h2 := mul_le_mul_of_nonneg_right hlin_coeff hlam0
    linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  have hdiv_le : ((gSeq (j + 1) ^ 2 + c₁ * S * Real.exp (2 * (gSeq (j + 1) - gSeq j))) *
        lam ^ 2 + (c₂ * S + c₁ * S) * Real.exp (gSeq (j + 1) - gSeq j) * lam) / n ≤
      (c₁ * lam ^ 2 + (c₁ + c₂) * lam) / n * (S + gSeq (j + 1) ^ 2) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum_le hn_pos.le
  have hlhs_le : Real.exp (-lam * gSeq (j + 1)) *
        (1 - (c₁ * lam ^ 2 + (c₁ + c₂) * lam) / n * (S + gSeq (j + 1) ^ 2)) ≤
      Real.exp (-lam * gSeq (j + 1)) *
        (1 - ((gSeq (j + 1) ^ 2 + c₁ * S * Real.exp (2 * (gSeq (j + 1) - gSeq j))) * lam ^ 2 +
          (c₂ * S + c₁ * S) * Real.exp (gSeq (j + 1) - gSeq j) * lam) / n) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  rw [hS_succ]
  exact hlhs_le.trans hstep

end Papers.arxiv_2412_17646
