module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, "A stochastic first-order method
   with multi-extrapolated momentum for highly smooth unconstrained optimization",
   arXiv:2412.14488, https://arxiv.org/abs/2412.14488. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14488.Parameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Parameter Schedules for Double- and Multi-Extrapolated Momentum

This module formalizes the concrete step-size, extrapolation, weight, and potential-coefficient
schedules for `p = 3` (`eta3`, `gamma3`, `theta3`, `potCoeff3`) and general `p ≥ 2`
(`etaP`, `gammaP`, `thetaP`, `potCoeffP`) from `arXiv:2412.14488` (Sections 3 and 5), together
with their algebraic, sign, sum, squared-norm, and potential-weight transition estimates
(`lem:ppt-3` and `lem:pth-theta-p`).

## Main declarations

- `Papers.«arxiv-2412.14488».eta3`, `gamma3`, `theta3`, `potCoeff3`
- `Papers.«arxiv-2412.14488».theta3_lss`, `theta3_sum_mem`, `theta3_sq_le`,
  `potCoeff3_recurrence`
- `Papers.«arxiv-2412.14488».etaP`, `gammaP`, `thetaP`, `potCoeffP`
- `Papers.«arxiv-2412.14488».thetaP_explicit`, `thetaP_lss`, `thetaP_sum_mem`, `thetaP_sq_le`,
  `potCoeffP_recurrence`

## Source correspondence

- `\label{lem:ppt-3}` (`\label{eta-gamma-3}`, `\label{theta-3}`, `\label{p-3}`, `\label{3rd-lss}`,
  `\label{ppt-3-sum-theta-square-bd}`, `\label{ppt-3-sum-theta-square-bd-2}`, `\label{thetak-3rd}`):
  `eta3`, `gamma3`, `theta3`, `potCoeff3`, `theta3_lss`, `theta3_sum_mem`, `theta3_sq_le`,
  `potCoeff3_recurrence`, `potCoeff3_succ_le_two_mul`.
- `\label{lem:pth-theta-p}` (`\label{eta-gamma-p}`, `\label{theta-p}`, `\label{p-pk}`,
  `\label{pth-lss}`, `\label{sum-theta-kt-p}`, `\label{upbd-sq-theta-kt-p}`, `\label{thetak-pth}`):
  `etaP`, `gammaP`, `thetaP`, `thetaP_explicit`, `potCoeffP`, `thetaP_lss`, `thetaP_sum_mem`,
  `thetaP_sq_le`, `potCoeffP_recurrence`, `potCoeffP_succ_le_two_mul`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped BigOperators

namespace Papers.arxiv_2412_14488

private lemma rpow_le_one_add_mul_of_nonneg {a r : ℝ} (ha : 0 ≤ a) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (1 + a) ^ r ≤ 1 + r * a := by
  let φ : ℝ → ℝ := fun t ↦ (1 + t) ^ r - (1 + r * t)
  have hanti : AntitoneOn φ (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuousOn_const.add continuousOn_id).rpow_const fun x (hx : x ∈ Set.Ici (0 : ℝ)) ↦
        Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ici.mp hx])).sub
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    · refine DifferentiableOn.fun_sub ?_ ?_
      · refine ((differentiableOn_const (1 : ℝ)).add differentiableOn_id).rpow_const ?_
        intro x hx
        rw [interior_Ici] at hx
        exact Or.inl (by simp only [Pi.add_apply, id_eq]; linarith [Set.mem_Ioi.mp hx])
      · exact (differentiableOn_const (1 : ℝ)).add
          ((differentiableOn_const r).mul differentiableOn_id)
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : 0 < 1 + x := by change 0 < x at hx; linarith
      have hd : HasDerivAt φ (r * (1 + x) ^ (r - 1) - r) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ r) (1 * r * (1 + x) ^ (r - 1)) x :=
          ((hasDerivAt_id x).const_add (1 : ℝ)).rpow_const (p := r) (Or.inl hx1.ne')
        have h2 : HasDerivAt (fun t : ℝ ↦ 1 + r * t) (r * 1) x :=
          ((hasDerivAt_id x).const_mul r).const_add (1 : ℝ)
        simpa only [one_mul, mul_one] using h1.fun_sub h2
      rw [hd.deriv]
      have hpow : (1 + x) ^ (r - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by change 0 < x at hx; linarith) (by linarith)
      nlinarith
  have hle := hanti (Set.mem_Ici.mpr le_rfl) ha ha
  have h0 : φ 0 = 0 := by simp [φ]
  linarith

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hfa := hf a ha_mem
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : (1 - f a) * (1 - ∑ i ∈ s, f i) ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
      mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hfa.2)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).1
    nlinarith [mul_nonneg hfa.1 hsum_nonneg]

/-! ### Section 1: Specific Schedule for `p = 3` (`lem:ppt-3`) -/

section DoubleSchedule

/-- Step sizes `η_k = (k + 3)^(-7/10)` for double-extrapolated momentum (`p = 3`). -/
noncomputable def eta3 (k : ℕ) : ℝ := ((k : ℝ) + 3) ^ (-(7 : ℝ) / 10)

/-- Defining formula for `eta3`. -/
theorem eta3_def (k : ℕ) : eta3 k = ((k : ℝ) + 3) ^ (-(7 : ℝ) / 10) := rfl

/-- Extrapolation parameters `γ_{k,1} = (k + 3)^(-3/5)`, `γ_{k,2} = (1/2) (k + 3)^(-3/5)`
(`eta-gamma-3`). -/
noncomputable def gamma3 (k : ℕ) (t : Fin 2) : ℝ :=
  match t with
  | 0 => ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5)
  | 1 => (1 / 2 : ℝ) * ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5)

/-- Defining formula for `gamma3`. -/
theorem gamma3_def (k : ℕ) (t : Fin 2) :
    gamma3 k t =
      match t with
      | 0 => ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5)
      | 1 => (1 / 2 : ℝ) * ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5) := rfl

/-- Closed-form value `gamma3 k 0 = (k + 3)^(-3/5)`. -/
theorem gamma3_zero (k : ℕ) : gamma3 k 0 = ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5) := rfl

/-- Closed-form value `gamma3 k 1 = (1/2) * (k + 3)^(-3/5)`. -/
theorem gamma3_one (k : ℕ) : gamma3 k 1 = (1 / 2 : ℝ) * ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5) := rfl

/-- Weighting parameters `θ_{k,1}`, `θ_{k,2}` for double-extrapolated momentum (`theta-3`). -/
noncomputable def theta3 (k : ℕ) (t : Fin 2) : ℝ :=
  match t with
  | 0 => (2 * ((k : ℝ) + 3) ^ ((3 : ℝ) / 5) - 1) / ((k : ℝ) + 3) ^ ((6 : ℝ) / 5)
  | 1 => (1 - ((k : ℝ) + 3) ^ ((3 : ℝ) / 5)) / (2 * ((k : ℝ) + 3) ^ ((6 : ℝ) / 5))

/-- Defining formula for `theta3`. -/
theorem theta3_def (k : ℕ) (t : Fin 2) :
    theta3 k t =
      match t with
      | 0 => (2 * ((k : ℝ) + 3) ^ ((3 : ℝ) / 5) - 1) / ((k : ℝ) + 3) ^ ((6 : ℝ) / 5)
      | 1 => (1 - ((k : ℝ) + 3) ^ ((3 : ℝ) / 5)) / (2 * ((k : ℝ) + 3) ^ ((6 : ℝ) / 5)) := rfl

/-- Closed-form value of `theta3 k 0`. -/
theorem theta3_zero (k : ℕ) :
    theta3 k 0 = (2 * ((k : ℝ) + 3) ^ ((3 : ℝ) / 5) - 1) / ((k : ℝ) + 3) ^ ((6 : ℝ) / 5) := rfl

/-- Closed-form value of `theta3 k 1`. -/
theorem theta3_one (k : ℕ) :
    theta3 k 1 = (1 - ((k : ℝ) + 3) ^ ((3 : ℝ) / 5)) / (2 * ((k : ℝ) + 3) ^ ((6 : ℝ) / 5)) := rfl

/-- Potential weights `p_k = (k + 3)^(1/5)` for double-extrapolated momentum (`p-3`). -/
noncomputable def potCoeff3 (k : ℕ) : ℝ := ((k : ℝ) + 3) ^ ((1 : ℝ) / 5)

/-- Defining formula for `potCoeff3`. -/
theorem potCoeff3_def (k : ℕ) : potCoeff3 k = ((k : ℝ) + 3) ^ ((1 : ℝ) / 5) := rfl

/-- Positivity of `eta3 k`. -/
lemma eta3_pos (k : ℕ) : 0 < eta3 k := Real.rpow_pos_of_pos (by positivity) _

/-- Monotonicity: `eta3` is nonincreasing. -/
lemma eta3_antitone : Antitone eta3 := by
  intro a b hab
  simp only [eta3]
  have ha : (0 : ℝ) < (a : ℝ) + 3 := by positivity
  have hba : (a : ℝ) + 3 ≤ (b : ℝ) + 3 := by exact_mod_cast Nat.add_le_add_right hab 3
  rw [show (-(7 : ℝ) / 10) = -((7 : ℝ) / 10) by ring, Real.rpow_neg ha.le,
    Real.rpow_neg (ha.trans_le hba).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hba (by norm_num))

/-- Positivity of `potCoeff3 k`. -/
lemma potCoeff3_pos (k : ℕ) : 0 < potCoeff3 k := Real.rpow_pos_of_pos (by positivity) _

private lemma three_rpow_three_fifths_gt_one (k : ℕ) :
    1 < ((k : ℝ) + 3) ^ ((3 : ℝ) / 5) :=
  Real.one_lt_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)

private lemma three_rpow_three_fifths_gt_three_halves (k : ℕ) :
    (3 / 2 : ℝ) < ((k : ℝ) + 3) ^ ((3 : ℝ) / 5) := by
  have hbase : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h32 : (3 / 2 : ℝ) < (3 : ℝ) ^ ((3 : ℝ) / 5) := by
    have hpow : (3 / 2 : ℝ) ^ (5 : ℕ) < ((3 : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ ((3 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 5 (Real.rpow_nonneg (by norm_num) _) hpow
  exact h32.trans_le (Real.rpow_le_rpow (by norm_num) hbase (by norm_num))

/-- `gamma3 k t ∈ (0, 1)` for all `k` and `t : Fin 2`. -/
lemma gamma3_mem_Ioo (k : ℕ) (t : Fin 2) : gamma3 k t ∈ Set.Ioo 0 1 := by
  have hgt : 1 < ((k : ℝ) + 3) ^ ((3 : ℝ) / 5) := three_rpow_three_fifths_gt_one k
  have hinv : ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5) = (((k : ℝ) + 3) ^ ((3 : ℝ) / 5))⁻¹ := by
    rw [show (-(3 : ℝ) / 5) = -((3 : ℝ) / 5) by ring, Real.rpow_neg (by positivity)]
  fin_cases t
  · simp only [gamma3, Set.mem_Ioo, hinv]
    exact ⟨inv_pos.mpr (by positivity), inv_lt_one_of_one_lt₀ hgt⟩
  · simp only [gamma3, Set.mem_Ioo, hinv]
    constructor
    · positivity
    · have h1 := inv_lt_one_of_one_lt₀ hgt
      linarith

/-- `theta3 k` solves the `q = 2` linear system `3rd-lss` (`lem:ppt-3`). -/
lemma theta3_lss (k : ℕ) :
    theta3 k 0 / gamma3 k 0 + theta3 k 1 / gamma3 k 1 = 1 ∧
      theta3 k 0 / (gamma3 k 0) ^ 2 + theta3 k 1 / (gamma3 k 1) ^ 2 = 1 := by
  let x : ℝ := ((k : ℝ) + 3) ^ ((3 : ℝ) / 5)
  have hx_pos : 0 < x := by positivity
  have hx_sq : x ^ 2 = ((k : ℝ) + 3) ^ ((6 : ℝ) / 5) := by
    simp only [x, ← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hinv : ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5) = x⁻¹ := by
    rw [show (-(3 : ℝ) / 5) = -((3 : ℝ) / 5) by ring, Real.rpow_neg (by positivity)]
  simp only [theta3, gamma3, hinv, ← hx_sq]
  constructor
  · field_simp [hx_pos.ne']; ring
  · field_simp [hx_pos.ne']; ring

/-- Sum bounds `theta3 k 0 + theta3 k 1 ∈ ( (k+3)^(-3/5), (3/2)(k+3)^(-3/5) ) ⊂ (0, 1)`
(`ppt-3-sum-theta-square-bd`). -/
lemma theta3_sum_mem (k : ℕ) :
    ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5) < theta3 k 0 + theta3 k 1 ∧
      theta3 k 0 + theta3 k 1 < (3 / 2 : ℝ) * ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5) ∧
      theta3 k 0 + theta3 k 1 ∈ Set.Ioo 0 1 := by
  let x : ℝ := ((k : ℝ) + 3) ^ ((3 : ℝ) / 5)
  have hx_pos : 0 < x := by positivity
  have hx_gt1 : 1 < x := three_rpow_three_fifths_gt_one k
  have hx_gt32 : (3 / 2 : ℝ) < x := three_rpow_three_fifths_gt_three_halves k
  have hx_sq : x ^ 2 = ((k : ℝ) + 3) ^ ((6 : ℝ) / 5) := by
    simp only [x, ← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hinv : ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5) = x⁻¹ := by
    rw [show (-(3 : ℝ) / 5) = -((3 : ℝ) / 5) by ring, Real.rpow_neg (by positivity)]
  have hsum : theta3 k 0 + theta3 k 1 = (3 * x - 1) / (2 * x ^ 2) := by
    simp only [theta3, ← hx_sq]
    field_simp [hx_pos.ne']; ring
  have hlow : x⁻¹ < (3 * x - 1) / (2 * x ^ 2) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hx_pos (by positivity)]
    nlinarith [hx_gt1]
  have hhigh : (3 * x - 1) / (2 * x ^ 2) < (3 / 2 : ℝ) * x⁻¹ := by
    rw [inv_eq_one_div, show (3 / 2 : ℝ) * (1 / x) = 3 / (2 * x) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hx_pos]
  have hlt1 : (3 / 2 : ℝ) * x⁻¹ < 1 := by
    rw [inv_eq_one_div, show (3 / 2 : ℝ) * (1 / x) = 3 / (2 * x) by ring,
      div_lt_one (by positivity)]
    linarith
  rw [hinv, hsum]
  exact ⟨hlow, hhigh, ⟨lt_trans (inv_pos.mpr hx_pos) hlow, lt_trans hhigh hlt1⟩⟩

/-- Squared weight bounds for `theta3` (`ppt-3-sum-theta-square-bd-2`). -/
lemma theta3_sq_le (k : ℕ) :
    (theta3 k 0) ^ 2 ≤ 4 / ((k : ℝ) + 3) ^ ((6 : ℝ) / 5) ∧
      (theta3 k 1) ^ 2 ≤ 1 / (4 * ((k : ℝ) + 3) ^ ((6 : ℝ) / 5)) := by
  let x : ℝ := ((k : ℝ) + 3) ^ ((3 : ℝ) / 5)
  have hx_pos : 0 < x := by positivity
  have hx_gt1 : 1 < x := three_rpow_three_fifths_gt_one k
  have hx_sq : x ^ 2 = ((k : ℝ) + 3) ^ ((6 : ℝ) / 5) := by
    simp only [x, ← Real.rpow_natCast]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have ht0 : theta3 k 0 = (2 * x - 1) / x ^ 2 := by simp [theta3, x, hx_sq]
  have ht1 : theta3 k 1 = (1 - x) / (2 * x ^ 2) := by simp [theta3, x, hx_sq]
  rw [ht0, ht1, ← hx_sq]
  constructor
  · rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : (2 * x - 1) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos (by positivity : 0 < x ^ 2)]
  · rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : (1 - x) ^ 2 ≤ x ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos (by positivity : 0 < x ^ 2)]

/-- Potential weight transition inequality `thetak-3rd` for `p = 3` (`lem:ppt-3`). -/
lemma potCoeff3_recurrence (k : ℕ) :
    (1 - theta3 k 0 - theta3 k 1) * potCoeff3 (k + 1) ≤
      (1 - (theta3 k 0 + theta3 k 1) / 2) * potCoeff3 k := by
  obtain ⟨hs_low, _, hs_mem⟩ := theta3_sum_mem k
  set s : ℝ := theta3 k 0 + theta3 k 1
  have hs0 : 0 < s := hs_mem.1
  have hs1 : s < 1 := hs_mem.2
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hLHS_ratio : (1 - s / 2) / (1 - s) > 1 + 1 / (2 * ((k : ℝ) + 3) ^ ((3 : ℝ) / 5)) := by
    have h1 : (1 - s / 2) / (1 - s) = 1 + s / (2 * (1 - s)) := by
      field_simp [h1s_pos.ne']; ring
    have h2 : s / 2 < s / (2 * (1 - s)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have h3 : ((k : ℝ) + 3) ^ (-(3 : ℝ) / 5) / 2 =
        1 / (2 * ((k : ℝ) + 3) ^ ((3 : ℝ) / 5)) := by
      rw [show (-(3 : ℝ) / 5) = -((3 : ℝ) / 5) by ring, Real.rpow_neg (by positivity)]
      ring
    linarith [hs_low]
  have hp_ratio : potCoeff3 (k + 1) / potCoeff3 k ≤ 1 + 1 / (5 * ((k : ℝ) + 3)) := by
    have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have heq : potCoeff3 (k + 1) / potCoeff3 k = (1 + 1 / ((k : ℝ) + 3)) ^ ((1 : ℝ) / 5) := by
      simp only [potCoeff3]
      rw [← Real.div_rpow (by positivity) hk3.le]
      congr 1; push_cast; field_simp [hk3.ne']; ring
    rw [heq]
    have hbern := rpow_le_one_add_mul_of_nonneg (a := 1 / ((k : ℝ) + 3)) (r := (1 : ℝ) / 5)
      (by positivity) (by norm_num) (by norm_num)
    refine hbern.trans_eq ?_
    field_simp [hk3.ne']
  have hcomp : 2 * ((k : ℝ) + 3) ^ ((3 : ℝ) / 5) < 5 * ((k : ℝ) + 3) := by
    have hpow : ((k : ℝ) + 3) ^ ((3 : ℝ) / 5) ≤ (k : ℝ) + 3 :=
      Real.rpow_le_self_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    linarith [show (0 : ℝ) < (k : ℝ) + 3 by positivity]
  have hfrac_le : 1 / (5 * ((k : ℝ) + 3)) < 1 / (2 * ((k : ℝ) + 3) ^ ((3 : ℝ) / 5)) :=
    one_div_lt_one_div_of_lt (by positivity) hcomp
  have hratio_le : potCoeff3 (k + 1) / potCoeff3 k ≤ (1 - s / 2) / (1 - s) :=
    le_trans hp_ratio (le_of_lt (lt_trans (by linarith) hLHS_ratio))
  have hpk_pos : 0 < potCoeff3 k := potCoeff3_pos k
  rw [div_le_div_iff₀ hpk_pos h1s_pos] at hratio_le
  linarith [hratio_le]

/-- Doubling upper bound `potCoeff3 (k + 1) ≤ 2 * potCoeff3 k`. -/
lemma potCoeff3_succ_le_two_mul (k : ℕ) : potCoeff3 (k + 1) ≤ 2 * potCoeff3 k := by
  simp only [potCoeff3]
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have h1 : ((k + 1 : ℕ) : ℝ) + 3 ≤ 2 * ((k : ℝ) + 3) := by push_cast; linarith
  have h2 : (((k + 1 : ℕ) : ℝ) + 3) ^ ((1 : ℝ) / 5) ≤
      (2 * ((k : ℝ) + 3)) ^ ((1 : ℝ) / 5) :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  rw [Real.mul_rpow (by norm_num) hk3.le] at h2
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 5) ≤ 2 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  exact h2.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hk3.le _))

end DoubleSchedule

/-! ### Section 2: Specific Schedule for General `p ≥ 2` (`lem:pth-theta-p`) -/

section GeneralSchedule

/-- Step sizes `η_k = (k + p)^(-(2p+1)/(3p+1))` (`eta-gamma-p`). -/
noncomputable def etaP (p k : ℕ) : ℝ :=
  ((k : ℝ) + p) ^ (-((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1)))

/-- Defining formula for `etaP`. -/
theorem etaP_def (p k : ℕ) :
    etaP p k = ((k : ℝ) + p) ^ (-((2 * (p : ℝ) + 1) / (3 * (p : ℝ) + 1))) := rfl

/-- Extrapolation parameters `γ_{k,t} = (t + 1)⁻¹ * (k + p)^(-(2p)/(3p+1))` for `t : Fin (p - 1)`
(`eta-gamma-p`). -/
noncomputable def gammaP (p k : ℕ) (t : Fin (p - 1)) : ℝ :=
  (((t : ℕ) : ℝ) + 1)⁻¹ * ((k : ℝ) + p) ^ (-(2 * (p : ℝ)) / (3 * (p : ℝ) + 1))

/-- Defining formula for `gammaP`. -/
theorem gammaP_def (p k : ℕ) (t : Fin (p - 1)) :
    gammaP p k t =
      (((t : ℕ) : ℝ) + 1)⁻¹ * ((k : ℝ) + p) ^ (-(2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) := rfl

/-- Weighting parameters `θ_{k,t} = vandermondeWeight (gammaP p k) t` (`theta-p`). -/
noncomputable def thetaP (p k : ℕ) (t : Fin (p - 1)) : ℝ :=
  vandermondeWeight (gammaP p k) t

/-- Defining formula for `thetaP`. -/
theorem thetaP_def (p k : ℕ) (t : Fin (p - 1)) :
    thetaP p k t = vandermondeWeight (gammaP p k) t := rfl

/-- Explicit closed-form formula for `thetaP` (`theta-p` in `lem:pth-theta-p` and `cor:rate-p`). -/
lemma thetaP_explicit (p k : ℕ) (t : Fin (p - 1)) :
    thetaP p k t =
      (∏ s ∈ Finset.univ.erase t,
          (1 - (((s : ℕ) : ℝ) + 1) * ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)))) /
        ((((t : ℕ) : ℝ) + 1) * ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) *
          ∏ s ∈ Finset.univ.erase t,
            (((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1)) *
              ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)))) := by
  have hp : 2 ≤ p := by have := t.isLt; omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hkp : 0 ≤ (k : ℝ) + p := by linarith [Nat.cast_nonneg (α := ℝ) k]
  let X : ℝ := ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1))
  have hX_inv : ((k : ℝ) + p) ^ (-(2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) = X⁻¹ := by
    dsimp [X]
    rw [neg_div, Real.rpow_neg hkp]
  have hgamma_inv : ∀ s : Fin (p - 1), (gammaP p k s)⁻¹ = (((s : ℕ) : ℝ) + 1) * X := by
    intro s
    have hs : gammaP p k s = (((s : ℕ) : ℝ) + 1)⁻¹ * X⁻¹ := by simp only [gammaP, hX_inv]
    rw [hs, mul_inv, inv_inv, inv_inv, mul_comm]
  rw [thetaP_def, vandermondeWeight_def]
  simp_rw [hgamma_inv]
  congr 2
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  ring

/-- Potential weights `p_k = (k + p)^((p-1)/(3p+1))` (`p-pk`). -/
noncomputable def potCoeffP (p k : ℕ) : ℝ :=
  ((k : ℝ) + p) ^ (((p : ℝ) - 1) / (3 * (p : ℝ) + 1))

/-- Defining formula for `potCoeffP`. -/
theorem potCoeffP_def (p k : ℕ) :
    potCoeffP p k = ((k : ℝ) + p) ^ (((p : ℝ) - 1) / (3 * (p : ℝ) + 1)) := rfl

/-- Positivity of `etaP p k` for `2 ≤ p`. -/
lemma etaP_pos {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : 0 < etaP p k := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) _

/-- Monotonicity: `etaP p` is nonincreasing for `2 ≤ p`. -/
lemma etaP_antitone {p : ℕ} (hp : 2 ≤ p) : Antitone (etaP p) := by
  intro a b hab
  simp only [etaP]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ha : (0 : ℝ) < (a : ℝ) + p := by positivity
  have hba : (a : ℝ) + p ≤ (b : ℝ) + p := by exact_mod_cast Nat.add_le_add_right hab p
  rw [Real.rpow_neg ha.le, Real.rpow_neg (ha.trans_le hba).le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hba (by positivity))

/-- Positivity of `potCoeffP p k` for `2 ≤ p`. -/
lemma potCoeffP_pos {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : 0 < potCoeffP p k := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  exact Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) _

/-- Doubling upper bound `potCoeffP p (k + 1) ≤ 2 * potCoeffP p k` for `2 ≤ p`. -/
lemma potCoeffP_succ_le_two_mul {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    potCoeffP p (k + 1) ≤ 2 * potCoeffP p k := by
  simp only [potCoeffP]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hkp : (0 : ℝ) < (k : ℝ) + p := by positivity
  have h1 : ((k + 1 : ℕ) : ℝ) + p ≤ 2 * ((k : ℝ) + p) := by push_cast; linarith
  have hexp_pos : 0 ≤ ((p : ℝ) - 1) / (3 * (p : ℝ) + 1) :=
    div_nonneg (by linarith) (by positivity)
  have hexp_le : ((p : ℝ) - 1) / (3 * (p : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have h2 : (((k + 1 : ℕ) : ℝ) + p) ^ (((p : ℝ) - 1) / (3 * (p : ℝ) + 1)) ≤
      (2 * ((k : ℝ) + p)) ^ (((p : ℝ) - 1) / (3 * (p : ℝ) + 1)) :=
    Real.rpow_le_rpow (by positivity) h1 hexp_pos
  rw [Real.mul_rpow (by norm_num) hkp.le] at h2
  have h2pow : (2 : ℝ) ^ (((p : ℝ) - 1) / (3 * (p : ℝ) + 1)) ≤ 2 :=
    Real.rpow_le_self_of_one_le (by norm_num) hexp_le
  exact h2.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hkp.le _))

private lemma rpow_two_p_div_ge_four_thirds {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (4 / 3 : ℝ) ≤ ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hexp : (4 / 7 : ℝ) ≤ (2 * (p : ℝ)) / (3 * (p : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have h1 : (2 : ℝ) ^ (4 / 7 : ℝ) ≤ ((k : ℝ) + p) ^ ((4 : ℝ) / 7) :=
    Real.rpow_le_rpow (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
  have h2 : ((k : ℝ) + p) ^ ((4 : ℝ) / 7) ≤
      ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) hexp
  have h3 : (4 / 3 : ℝ) < (2 : ℝ) ^ (4 / 7 : ℝ) := by
    have hpow : (4 / 3 : ℝ) ^ (7 : ℕ) < ((2 : ℝ) ^ (4 / 7 : ℝ)) ^ (7 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (4 / 7 : ℝ)) 7, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 7 (Real.rpow_nonneg (by norm_num) _) hpow
  exact h3.le.trans (h1.trans h2)

/-- `gammaP p k t ∈ (0, 1)` for `2 ≤ p`, `k`, and `t : Fin (p - 1)`. -/
lemma gammaP_mem_Ioo {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (t : Fin (p - 1)) :
    gammaP p k t ∈ Set.Ioo 0 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hgt : (4 / 3 : ℝ) ≤ ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) :=
    rpow_two_p_div_ge_four_thirds hp k
  have hpos : 0 < ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) := by linarith
  have hinv : ((k : ℝ) + p) ^ (-(2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) =
      (((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity)]
  simp only [gammaP, hinv, Set.mem_Ioo]
  constructor
  · positivity
  · have ht1 : (1 : ℝ) ≤ ((t : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (t : ℕ)]
    have ht_inv : (((t : ℕ) : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    have hX_inv : (((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)))⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith)
    calc (((t : ℕ) : ℝ) + 1)⁻¹ * (((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)))⁻¹
        ≤ 1 * (((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_right ht_inv (inv_nonneg.mpr hpos.le)
      _ < 1 := by linarith

/-- `gammaP p k` is strictly antitone in `t : Fin (p - 1)` for `2 ≤ p`. -/
lemma gammaP_strictAnti {p : ℕ} (hp : 2 ≤ p) (k : ℕ) : StrictAnti (gammaP p k) := by
  intro i j hij
  simp only [gammaP]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hX : 0 < ((k : ℝ) + p) ^ (-(2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) :=
    Real.rpow_pos_of_pos (by positivity) _
  refine mul_lt_mul_of_pos_right ?_ hX
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
    (by exact_mod_cast Nat.add_lt_add_right hij 1)

/-- `thetaP p k` solves the Vandermonde linear system `pth-lss` (`lem:pth-theta-p`). -/
lemma thetaP_lss {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (s : Fin (p - 1)) :
    ∑ t : Fin (p - 1), thetaP p k t / (gammaP p k t) ^ ((s : ℕ) + 1) = 1 :=
  vandermondeWeight_spec (fun t ↦ (gammaP_mem_Ioo hp k t).1) (gammaP_strictAnti hp k).injective s

private lemma log_two_mul_sub_one_lt_rpow {p : ℕ} (hp : 2 ≤ p) :
    Real.log (2 * (p : ℝ) - 1) < (p : ℝ) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let z : ℝ := (p : ℝ) ^ ((4 : ℝ) / 7)
  have hz_pos : 0 < z := Real.rpow_pos_of_pos (by positivity) _
  have h_log_p : Real.log (p : ℝ) = (7 / 4 : ℝ) * Real.log z := by
    simp only [z, Real.log_rpow (by positivity : (0 : ℝ) < p)]
    ring
  have h_log_z : Real.log z ≤ Real.log (7 / 4 : ℝ) + (4 / 7 : ℝ) * z - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (4 / 7 : ℝ) * z) (by positivity)
    rw [Real.log_mul (by norm_num) hz_pos.ne'] at h
    have hlog_inv : Real.log (4 / 7 : ℝ) = -Real.log (7 / 4 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hexp7 : (823543 : ℝ) / 1024 < Real.exp 7 := by
    have he : (8 / 3 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h7 : ((8 / 3 : ℝ) ^ (7 : ℕ)) < (Real.exp 1) ^ (7 : ℕ) :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h7
    norm_num at h7 ⊢
    linarith
  have hconst : Real.log 2 + (7 / 4 : ℝ) * Real.log (7 / 4 : ℝ) < 7 / 4 := by
    have hlog7 : Real.log ((823543 : ℝ) / 1024) < 7 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      exact hexp7
    have heq : Real.log ((823543 : ℝ) / 1024) = 7 * Real.log (7 / 4 : ℝ) + 4 * Real.log 2 := by
      have h1 : ((823543 : ℝ) / 1024) = (7 / 4 : ℝ) ^ (7 : ℕ) * (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    linarith
  have hlt_z : Real.log (2 * (p : ℝ) - 1) < z := by
    have h2p : Real.log (2 * (p : ℝ) - 1) < Real.log (2 * (p : ℝ)) :=
      Real.log_lt_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by positivity), h_log_p] at h2p
    linarith
  have hz_le : z ≤ (p : ℝ) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  exact lt_of_lt_of_le hlt_z hz_le

private lemma one_add_rpow_le_inv {a : ℝ} {r : ℕ} (ha0 : -1 ≤ a) (ha1 : a ≤ 0)
    (hden : 0 < 1 - (r : ℝ) * a) :
    (1 + a) ^ r ≤ (1 - (r : ℝ) * a)⁻¹ := by
  have h1a_nonneg : 0 ≤ 1 + a := by linarith
  have hbern : 1 - (r : ℝ) * a ≤ (1 - a) ^ r := by
    have h := one_add_mul_le_pow (R := ℝ) (by linarith : -2 ≤ -a) r
    simpa [sub_eq_add_neg, neg_mul] using h
  have hprod : (1 + a) ^ r * (1 - (r : ℝ) * a) ≤ 1 := by
    have h1ma2 : 0 ≤ 1 - a ^ 2 := by nlinarith [sq_nonneg a]
    have hle1 : 1 - a ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    calc (1 + a) ^ r * (1 - (r : ℝ) * a)
        ≤ (1 + a) ^ r * (1 - a) ^ r :=
          mul_le_mul_of_nonneg_left hbern (pow_nonneg h1a_nonneg r)
      _ = (1 - a ^ 2) ^ r := by rw [← mul_pow]; ring_nf
      _ ≤ 1 ^ r := pow_le_pow_left₀ h1ma2 hle1 r
      _ = 1 := one_pow r
  have hdiv : (1 + a) ^ r ≤ 1 / (1 - (r : ℝ) * a) := (le_div_iff₀ hden).mpr (by linarith)
  simpa only [one_div] using hdiv

/-- Sum bounds for `thetaP` (`sum-theta-kt-p` in `lem:pth-theta-p`). -/
lemma thetaP_sum_mem {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (1 / 2 : ℝ) * ((k : ℝ) + p) ^ (-(2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) ≤
        ∑ t : Fin (p - 1), thetaP p k t ∧
      ∑ t : Fin (p - 1), thetaP p k t ≤
        Real.log (2 * (p : ℝ) - 1) * ((k : ℝ) + p) ^ (-(2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) ∧
      ∑ t : Fin (p - 1), thetaP p k t ∈ Set.Ioo 0 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : 0 < p - 1 := by omega
  have hsum_eq : ∑ t : Fin (p - 1), thetaP p k t =
      1 - ∏ t : Fin (p - 1), (1 - gammaP p k t) :=
    sum_vandermondeWeight_eq_one_sub_prod (fun t ↦ (gammaP_mem_Ioo hp k t).1)
      (gammaP_strictAnti hp k).injective
  let X : ℝ := ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1))
  have hX_ge : (4 / 3 : ℝ) ≤ X := rpow_two_p_div_ge_four_thirds hp k
  have hX_pos : 0 < X := by linarith
  have hX_inv : ((k : ℝ) + p) ^ (-(2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) = X⁻¹ := by
    dsimp [X]
    rw [neg_div, Real.rpow_neg (by positivity)]
  have hgamma_eq : ∀ t : Fin (p - 1), gammaP p k t = ((((t : ℕ) : ℝ) + 1) * X)⁻¹ := by
    intro t; simp only [gammaP, hX_inv, mul_inv]
  have hprod_low : 1 - Real.log (2 * (p : ℝ) - 1) * X⁻¹ ≤
      ∏ t : Fin (p - 1), (1 - gammaP p k t) := by
    have hweier : 1 - ∑ t : Fin (p - 1), gammaP p k t ≤
        ∏ t : Fin (p - 1), (1 - gammaP p k t) :=
      one_sub_sum_le_prod_one_sub Finset.univ (gammaP p k)
        fun t _ ↦ ⟨(gammaP_mem_Ioo hp k t).1.le, (gammaP_mem_Ioo hp k t).2.le⟩
    have hsum_gamma : ∑ t : Fin (p - 1), gammaP p k t ≤ Real.log (2 * (p : ℝ) - 1) * X⁻¹ := by
      have hfac : ∑ t : Fin (p - 1), gammaP p k t =
          (∑ t : Fin (p - 1), (((t : ℕ) : ℝ) + 1)⁻¹) * X⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ by simp [gammaP, hX_inv]
      have hharm : ∑ t : Fin (p - 1), (((t : ℕ) : ℝ) + 1)⁻¹ ≤ Real.log (2 * (p : ℝ) - 1) := by
        have hIcc : ∑ t : Fin (p - 1), (((t : ℕ) : ℝ) + 1)⁻¹ =
            ∑ m ∈ Finset.Icc 1 (p - 1), (m : ℝ)⁻¹ := by
          refine Finset.sum_bij (fun t _ ↦ (t : ℕ) + 1) (fun t _ ↦ Finset.mem_Icc.mpr ⟨by omega,
            by have := t.isLt; omega⟩) (fun _ _ _ _ h ↦ Fin.ext (by omega))
            (fun m hm ↦ by
              rw [Finset.mem_Icc] at hm
              refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
              dsimp; omega) (fun _ _ ↦ by simp)
        rw [hIcc]
        have hinv := sum_Icc_inv_le (a := 1) (b := p - 1) le_rfl (by omega)
        have hl : Real.log (((p - 1 : ℕ) : ℝ) + 1 / 2) - Real.log (((1 : ℕ) : ℝ) - 1 / 2) =
            Real.log (2 * (p : ℝ) - 1) := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          have harg1 : (p : ℝ) - 1 + 1 / 2 = (2 * (p : ℝ) - 1) / 2 := by ring
          have harg2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
          rw [harg1, harg2, Real.log_div (by linarith) (by norm_num), one_div, Real.log_inv,
            sub_neg_eq_add]
          ring
        rwa [hl] at hinv
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hharm (inv_nonneg.mpr hX_pos.le)
    linarith
  have hlog_lt_X : Real.log (2 * (p : ℝ) - 1) < X := by
    have h1 := log_two_mul_sub_one_lt_rpow hp
    have h2 : (p : ℝ) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) ≤ X :=
      Real.rpow_le_rpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact lt_of_lt_of_le h1 h2
  have hprod_pos : 0 < ∏ t : Fin (p - 1), (1 - gammaP p k t) :=
    Finset.prod_pos fun t _ ↦ sub_pos.mpr (gammaP_mem_Ioo hp k t).2
  have hprod_high : ∏ t : Fin (p - 1), (1 - gammaP p k t) ≤ 1 - (1 / 2 : ℝ) * X⁻¹ := by
    have hterm : ∀ t : Fin (p - 1),
        1 - gammaP p k t ≤ 1 - (((p - 1 : ℕ) : ℝ) * X)⁻¹ := by
      intro t
      rw [hgamma_eq t]
      refine sub_le_sub_left ?_ 1
      have ht_le : ((t : ℕ) : ℝ) + 1 ≤ ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt t.isLt
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right ht_le hX_pos.le)
    have hpow : ∏ t : Fin (p - 1), (1 - gammaP p k t) ≤
        (1 - (((p - 1 : ℕ) : ℝ) * X)⁻¹) ^ (p - 1) := by
      calc ∏ t : Fin (p - 1), (1 - gammaP p k t)
          ≤ ∏ _t : Fin (p - 1), (1 - (((p - 1 : ℕ) : ℝ) * X)⁻¹) :=
            Finset.prod_le_prod₀ (fun t _ ↦ sub_nonneg.mpr (gammaP_mem_Ioo hp k t).2.le)
              fun t _ ↦ hterm t
        _ = (1 - (((p - 1 : ℕ) : ℝ) * X)⁻¹) ^ (p - 1) := by
            simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have ha_ge : -1 ≤ -((((p - 1 : ℕ) : ℝ) * X)⁻¹) := by
      have hp1_ge : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hq
      have hden_ge : 1 ≤ ((p - 1 : ℕ) : ℝ) * X := by nlinarith
      linarith [inv_le_one_of_one_le₀ hden_ge]
    have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have hden_eq : 1 - ((p - 1 : ℕ) : ℝ) * -((((p - 1 : ℕ) : ℝ) * X)⁻¹) = 1 + X⁻¹ := by
      field_simp [hp1_ne, hX_pos.ne']; ring
    have hbern := one_add_rpow_le_inv (a := -((((p - 1 : ℕ) : ℝ) * X)⁻¹)) (r := p - 1)
      ha_ge (by rw [neg_nonpos]; positivity) (by rw [hden_eq]; positivity)
    have hrw1 : 1 + -((((p - 1 : ℕ) : ℝ) * X)⁻¹) = 1 - (((p - 1 : ℕ) : ℝ) * X)⁻¹ := by ring
    have hrw2 : (1 + X⁻¹)⁻¹ = 1 - (X + 1)⁻¹ := by
      field_simp [hX_pos.ne', (by linarith : X + 1 ≠ 0)]; ring
    rw [hrw1, hden_eq, hrw2] at hbern
    have hX2 : (X + 1)⁻¹ ≥ (1 / 2 : ℝ) * X⁻¹ := by
      rw [ge_iff_le, show (1 / 2 : ℝ) * X⁻¹ = (2 * X)⁻¹ by ring]
      exact inv_anti₀ (by positivity) (by linarith)
    exact hpow.trans (hbern.trans (by linarith))
  have hsum_low : (1 / 2 : ℝ) * X⁻¹ ≤ ∑ t : Fin (p - 1), thetaP p k t := by linarith
  have hsum_high : ∑ t : Fin (p - 1), thetaP p k t ≤ Real.log (2 * (p : ℝ) - 1) * X⁻¹ := by
    linarith
  have hsum_pos : 0 < ∑ t : Fin (p - 1), thetaP p k t :=
    lt_of_lt_of_le (by positivity) hsum_low
  have hsum_lt1 : ∑ t : Fin (p - 1), thetaP p k t < 1 := by linarith
  rw [hX_inv]
  exact ⟨hsum_low, hsum_high, ⟨hsum_pos, hsum_lt1⟩⟩

private lemma abs_thetaP_eq {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (t : Fin (p - 1)) :
    |thetaP p k t| =
      (∏ s : Fin (p - 1), (1 - gammaP p k s)) *
        ((∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1)) /
          ((((((t : ℕ) : ℝ) + 1) * ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1))) - 1) *
            |∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))|)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let X : ℝ := ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1))
  have hX_pos : 0 < X := by positivity [rpow_two_p_div_ge_four_thirds hp k]
  have hX_inv : ((k : ℝ) + p) ^ (-(2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) = X⁻¹ := by
    dsimp [X]
    rw [neg_div, Real.rpow_neg (by positivity)]
  have hgamma_inv : ∀ s : Fin (p - 1), (gammaP p k s)⁻¹ = (((s : ℕ) : ℝ) + 1) * X := by
    intro s
    have : gammaP p k s = (((s : ℕ) : ℝ) + 1)⁻¹ * X⁻¹ := by simp only [gammaP, hX_inv]
    rw [this, mul_inv, inv_inv, inv_inv, mul_comm]
  simp only [thetaP, vandermondeWeight_def]
  have hnum_rew : ∏ s ∈ Finset.univ.erase t, (1 - (gammaP p k s)⁻¹) =
      (∏ s ∈ Finset.univ.erase t, ((gammaP p k s)⁻¹)) *
        (∏ s ∈ Finset.univ.erase t, (gammaP p k s - 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [mul_sub, inv_mul_cancel₀ (gammaP_mem_Ioo hp k s).1.ne', mul_one]
  have hcard : (Finset.univ.erase t : Finset (Fin (p - 1))).card = p - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
    omega
  have hden_rew :
      (gammaP p k t)⁻¹ * ∏ s ∈ Finset.univ.erase t, ((gammaP p k t)⁻¹ - (gammaP p k s)⁻¹) =
      ((((t : ℕ) : ℝ) + 1) * X) *
        (X ^ (p - 2) * ∏ s ∈ Finset.univ.erase t,
          ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))) := by
    congr 1
    · exact hgamma_inv t
    · rw [← hcard, ← Finset.prod_const (b := X), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      rw [hgamma_inv t, hgamma_inv s]; ring
  have hprod_gamma : ∏ s ∈ Finset.univ.erase t, (gammaP p k s)⁻¹ =
      X ^ (p - 2) * ∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1) := by
    rw [← hcard, ← Finset.prod_const (b := X), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [hgamma_inv s]; ring
  have hprod_sub : ∏ s ∈ Finset.univ.erase t, (1 - gammaP p k s) =
      (∏ s : Fin (p - 1), (1 - gammaP p k s)) / (1 - gammaP p k t) := by
    rw [← Finset.mul_prod_erase (s := Finset.univ) (a := t) (Finset.mem_univ t)
      (f := fun s ↦ 1 - gammaP p k s)]
    have hne : 1 - gammaP p k t ≠ 0 := sub_ne_zero.mpr (gammaP_mem_Ioo hp k t).2.ne'
    field_simp [hne]
  have h1g_abs : |∏ s ∈ Finset.univ.erase t, (gammaP p k s - 1)| =
      ∏ s ∈ Finset.univ.erase t, (1 - gammaP p k s) := by
    have hneg : ∀ s, |gammaP p k s - 1| = 1 - gammaP p k s := fun s ↦ by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (gammaP_mem_Ioo hp k s).2)]
    rw [Finset.abs_prod]
    exact Finset.prod_congr rfl fun s _ ↦ hneg s
  have hpos1 : 0 < ∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1) :=
    Finset.prod_pos fun s _ ↦ by positivity
  have hpos2 : 0 < (((t : ℕ) : ℝ) + 1) * X := by positivity
  have ht_diff : (1 - gammaP p k t) * ((((t : ℕ) : ℝ) + 1) * X) =
      (((t : ℕ) : ℝ) + 1) * X - 1 := by
    have hgt_ne : (((t : ℕ) : ℝ) + 1) * X ≠ 0 := hpos2.ne'
    have hgt_eq : gammaP p k t = ((((t : ℕ) : ℝ) + 1) * X)⁻¹ := by
      rw [← inv_inv (gammaP p k t), hgamma_inv t]
    rw [sub_mul, one_mul, hgt_eq, inv_mul_cancel₀ hgt_ne]
  rw [hnum_rew, hden_rew, hprod_gamma, abs_div, abs_mul, abs_mul, h1g_abs, hprod_sub]
  have hX_pow_pos : 0 < X ^ (p - 2) := pow_pos hX_pos _
  have h1gt_pos : 0 < 1 - gammaP p k t := sub_pos.mpr (gammaP_mem_Ioo hp k t).2
  have hnum_abs1 : |X ^ (p - 2)| = X ^ (p - 2) := abs_of_pos hX_pow_pos
  have hnum_abs2 : |∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1)| =
      ∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1) := abs_of_pos hpos1
  have hden_abs : |(((t : ℕ) : ℝ) + 1) * X *
      (X ^ (p - 2) *
        ∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1)))| =
      ((((t : ℕ) : ℝ) + 1) * X) * (X ^ (p - 2) *
        |∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))|) := by
    rw [abs_mul, abs_of_pos hpos2, abs_mul, abs_of_pos hX_pow_pos]
  rw [hnum_abs1, hnum_abs2, hden_abs]
  have h_abs_ne :
      |∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))| ≠ 0 := by
    rw [abs_ne_zero, Finset.prod_ne_zero_iff]
    intro s hs
    have hst : s ≠ t := (Finset.mem_erase.mp hs).1
    intro h0
    apply hst; ext
    have : ((t : ℕ) : ℝ) = ((s : ℕ) : ℝ) := by linarith
    exact_mod_cast this.symm
  calc (X ^ (p - 2) * ∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1)) *
          ((∏ s : Fin (p - 1), (1 - gammaP p k s)) / (1 - gammaP p k t)) /
          ((((t : ℕ) : ℝ) + 1) * X *
            (X ^ (p - 2) *
              |∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))|))
      = (∏ s : Fin (p - 1), (1 - gammaP p k s)) *
          ((∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1)) /
            (((1 - gammaP p k t) * ((((t : ℕ) : ℝ) + 1) * X)) *
              |∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))|)) := by
          field_simp [h1gt_pos.ne', hpos2.ne', hX_pow_pos.ne', h_abs_ne]
    _ = _ := by rw [ht_diff]

/-- Upper bound on `(thetaP p k t)^2` (`upbd-sq-theta-kt-p` in `lem:pth-theta-p`). -/
lemma thetaP_sq_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (t : Fin (p - 1)) :
    (thetaP p k t) ^ 2 ≤
      16 * (((p - 1).factorial : ℝ) ^ 2) /
        ((((t : ℕ) : ℝ) + 1) ^ 2 * ((k : ℝ) + p) ^ ((4 * (p : ℝ)) / (3 * (p : ℝ) + 1))) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  let X : ℝ := ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1))
  have hX_ge : (4 / 3 : ℝ) ≤ X := rpow_two_p_div_ge_four_thirds hp k
  have hX_pos : 0 < X := by linarith
  have hX_sq : X ^ 2 = ((k : ℝ) + p) ^ ((4 * (p : ℝ)) / (3 * (p : ℝ) + 1)) := by
    simp only [X, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (k : ℝ) + p)]
    congr 1; ring
  have hfac_eq : |thetaP p k t| =
      (∏ s : Fin (p - 1), (1 - gammaP p k s)) *
        ((∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1)) /
          ((((((t : ℕ) : ℝ) + 1) * X) - 1) *
            |∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))|)) :=
    abs_thetaP_eq hp k t
  have h1 : ∏ s : Fin (p - 1), (1 - gammaP p k s) ≤ 1 :=
    Finset.prod_le_one₀ (fun s _ ↦ sub_nonneg.mpr (gammaP_mem_Ioo hp k s).2.le)
      (fun s _ ↦ sub_le_self 1 (gammaP_mem_Ioo hp k s).1.le)
  have h2 : ∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1) ≤ ((p - 1).factorial : ℝ) := by
    have hle : ∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1) ≤
        ∏ s : Fin (p - 1), (((s : ℕ) : ℝ) + 1) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.erase_subset _ _)
        (fun s _ ↦ by positivity) (fun s _ _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) (s : ℕ)])
    have hfac : ∏ s : Fin (p - 1), (((s : ℕ) : ℝ) + 1) = ((p - 1).factorial : ℝ) := by
      have : ∏ s : Fin (p - 1), ((s : ℕ) + 1) = (p - 1).factorial := by
        rw [Fin.prod_univ_eq_prod_range (fun i ↦ i + 1)]
        exact (Nat.factorial_eq_prod_range_add_one (p - 1)).symm
      exact_mod_cast this
    exact hle.trans_eq hfac
  have h3 : (1 : ℝ) ≤ |∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))| := by
    rw [Finset.abs_prod]
    refine Finset.one_le_prod₀ fun s hs ↦ ?_
    have hst : (s : ℕ) ≠ (t : ℕ) := Fin.val_ne_of_ne (Finset.mem_erase.mp hs).1
    rcases lt_or_gt_of_ne hst with hlt | hgt
    · have h1 : (1 : ℝ) ≤ ((t : ℕ) : ℝ) - ((s : ℕ) : ℝ) := by
        have hr : ((s : ℕ) : ℝ) + 1 ≤ ((t : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      exact h1.trans (by rw [show (((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1) =
        ((t : ℕ) : ℝ) - ((s : ℕ) : ℝ) by ring]; exact le_abs_self _)
    · have h1 : (1 : ℝ) ≤ ((s : ℕ) : ℝ) - ((t : ℕ) : ℝ) := by
        have hr : ((t : ℕ) : ℝ) + 1 ≤ ((s : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
      exact h1.trans (by rw [abs_sub_comm, show (((s : ℕ) : ℝ) + 1) - (((t : ℕ) : ℝ) + 1) =
        ((s : ℕ) : ℝ) - ((t : ℕ) : ℝ) by ring]; exact le_abs_self _)
  have h4 : ((((t : ℕ) : ℝ) + 1) * X) / 4 ≤ (((t : ℕ) : ℝ) + 1) * X - 1 := by
    have ht1 : (1 : ℝ) ≤ ((t : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (t : ℕ)]
    have hprod_ge : (4 / 3 : ℝ) ≤ (((t : ℕ) : ℝ) + 1) * X := by nlinarith
    linarith
  have habs_le : |thetaP p k t| ≤ 4 * ((p - 1).factorial : ℝ) / ((((t : ℕ) : ℝ) + 1) * X) := by
    rw [hfac_eq]
    have htX_pos : 0 < (((t : ℕ) : ℝ) + 1) * X := by positivity
    have hden_ge : ((((t : ℕ) : ℝ) + 1) * X) / 4 ≤
        ((((t : ℕ) : ℝ) + 1) * X - 1) *
          |∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))| := by
      calc ((((t : ℕ) : ℝ) + 1) * X) / 4
          ≤ ((((t : ℕ) : ℝ) + 1) * X - 1) * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
    have hfrac : (∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1)) /
          (((((t : ℕ) : ℝ) + 1) * X - 1) *
            |∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))|) ≤
        4 * ((p - 1).factorial : ℝ) / ((((t : ℕ) : ℝ) + 1) * X) := by
      calc (∏ s ∈ Finset.univ.erase t, (((s : ℕ) : ℝ) + 1)) /
              (((((t : ℕ) : ℝ) + 1) * X - 1) *
                |∏ s ∈ Finset.univ.erase t, ((((t : ℕ) : ℝ) + 1) - (((s : ℕ) : ℝ) + 1))|)
          ≤ ((p - 1).factorial : ℝ) / (((((t : ℕ) : ℝ) + 1) * X) / 4) :=
            div_le_div₀ (by positivity) h2 (by positivity) hden_ge
        _ = 4 * ((p - 1).factorial : ℝ) / ((((t : ℕ) : ℝ) + 1) * X) := by
            field_simp [htX_pos.ne']
    calc (∏ s : Fin (p - 1), (1 - gammaP p k s)) * _
        ≤ 1 * (4 * ((p - 1).factorial : ℝ) / ((((t : ℕ) : ℝ) + 1) * X)) :=
          mul_le_mul h1 hfrac (div_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (mul_nonneg (by linarith) (abs_nonneg _))) (by norm_num)
      _ = _ := one_mul _
  calc (thetaP p k t) ^ 2 = |thetaP p k t| ^ 2 := (sq_abs _).symm
    _ ≤ (4 * ((p - 1).factorial : ℝ) / ((((t : ℕ) : ℝ) + 1) * X)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    _ = 16 * (((p - 1).factorial : ℝ) ^ 2) /
          ((((t : ℕ) : ℝ) + 1) ^ 2 * ((k : ℝ) + p) ^ ((4 * (p : ℝ)) / (3 * (p : ℝ) + 1))) := by
        rw [div_pow, mul_pow, mul_pow, hX_sq]; ring

/-- Potential weight transition inequality `thetak-pth` for general `p ≥ 2` (`lem:pth-theta-p`). -/
lemma potCoeffP_recurrence {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    (1 - ∑ t : Fin (p - 1), thetaP p k t) * potCoeffP p (k + 1) ≤
      (1 - (∑ t : Fin (p - 1), thetaP p k t) / ((p : ℝ) + 1)) * potCoeffP p k := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨hs_low, _, hs_mem⟩ := thetaP_sum_mem hp k
  set s : ℝ := ∑ t : Fin (p - 1), thetaP p k t
  set X : ℝ := ((k : ℝ) + p) ^ ((2 * (p : ℝ)) / (3 * (p : ℝ) + 1))
  have hX_pos : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  have hX_inv : ((k : ℝ) + p) ^ (-(2 * (p : ℝ)) / (3 * (p : ℝ) + 1)) = X⁻¹ := by
    dsimp [X]
    rw [neg_div, Real.rpow_neg (by positivity)]
  rw [hX_inv] at hs_low
  have hs0 : 0 < s := hs_mem.1
  have hs1 : s < 1 := hs_mem.2
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hLHS_ratio : (1 - s / ((p : ℝ) + 1)) / (1 - s) >
      1 + (p : ℝ) / (2 * ((p : ℝ) + 1) * X) := by
    have h1 : (1 - s / ((p : ℝ) + 1)) / (1 - s) =
        1 + (p : ℝ) * s / (((p : ℝ) + 1) * (1 - s)) := by
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h1s_pos.ne', hp1]; ring
    have h2 : (p : ℝ) * s / ((p : ℝ) + 1) < (p : ℝ) * s / (((p : ℝ) + 1) * (1 - s)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (by positivity : (0 : ℝ) < p) hs0,
        mul_pos (by positivity : (0 : ℝ) < (p : ℝ) + 1) h1s_pos]
    have h3 : (p : ℝ) / (2 * ((p : ℝ) + 1) * X) =
        (p : ℝ) * ((1 / 2 : ℝ) * X⁻¹) / ((p : ℝ) + 1) := by
      field_simp [hX_pos.ne', (by positivity : (p : ℝ) + 1 ≠ 0)]
    have h4 : (p : ℝ) * ((1 / 2 : ℝ) * X⁻¹) / ((p : ℝ) + 1) ≤ (p : ℝ) * s / ((p : ℝ) + 1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_low (by positivity)) (by positivity)
    linarith
  have hp_ratio : potCoeffP p (k + 1) / potCoeffP p k ≤
      1 + ((p : ℝ) - 1) / ((3 * (p : ℝ) + 1) * ((k : ℝ) + p)) := by
    have hkp : (0 : ℝ) < (k : ℝ) + p := by positivity
    have heq : potCoeffP p (k + 1) / potCoeffP p k =
        (1 + 1 / ((k : ℝ) + p)) ^ (((p : ℝ) - 1) / (3 * (p : ℝ) + 1)) := by
      simp only [potCoeffP]
      rw [← Real.div_rpow (by positivity) hkp.le]
      congr 1; push_cast; field_simp [hkp.ne']; ring
    rw [heq]
    have hbern := rpow_le_one_add_mul_of_nonneg (a := 1 / ((k : ℝ) + p))
      (r := ((p : ℝ) - 1) / (3 * (p : ℝ) + 1)) (by positivity)
      (div_nonneg (by linarith) (by positivity)) (by rw [div_le_one (by positivity)]; linarith)
    refine hbern.trans_eq ?_
    field_simp [hkp.ne', (by positivity : (3 * (p : ℝ) + 1) ≠ 0)]
  have hcomp_coeff : ((p : ℝ) - 1) / (3 * (p : ℝ) + 1) ≤ (p : ℝ) / (2 * ((p : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hcomp_pow : X ≤ (k : ℝ) + p :=
    Real.rpow_le_self_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by
      rw [div_le_one (by positivity)]; linarith)
  have hfrac_le : ((p : ℝ) - 1) / ((3 * (p : ℝ) + 1) * ((k : ℝ) + p)) ≤
      (p : ℝ) / (2 * ((p : ℝ) + 1) * X) := by
    have h1 : ((p : ℝ) - 1) / ((3 * (p : ℝ) + 1) * ((k : ℝ) + p)) =
        (((p : ℝ) - 1) / (3 * (p : ℝ) + 1)) / ((k : ℝ) + p) := by
      field_simp [(by positivity : (3 * (p : ℝ) + 1) ≠ 0), (by positivity : (k : ℝ) + p ≠ 0)]
    have h2 : (((p : ℝ) - 1) / (3 * (p : ℝ) + 1)) / ((k : ℝ) + p) ≤
        ((p : ℝ) / (2 * ((p : ℝ) + 1))) / X :=
      div_le_div₀ (div_nonneg (by linarith) (by positivity)) hcomp_coeff hX_pos hcomp_pow
    have h3 : ((p : ℝ) / (2 * ((p : ℝ) + 1))) / X = (p : ℝ) / (2 * ((p : ℝ) + 1) * X) := by
      field_simp [(by positivity : (p : ℝ) + 1 ≠ 0), hX_pos.ne']
    exact h1 ▸ h2.trans_eq h3
  have hratio_le : potCoeffP p (k + 1) / potCoeffP p k ≤ (1 - s / ((p : ℝ) + 1)) / (1 - s) :=
    le_trans hp_ratio (le_of_lt (lt_of_le_of_lt (by linarith) hLHS_ratio))
  have hpk_pos : 0 < potCoeffP p k := potCoeffP_pos hp k
  rw [div_le_div_iff₀ hpk_pos h1s_pos] at hratio_le
  linarith [hratio_le]

end GeneralSchedule

end Papers.arxiv_2412_14488
