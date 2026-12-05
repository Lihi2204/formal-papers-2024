module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2409_07332.BlockEncoding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B-Spline Window Function: Self-Convolution, Closed Form, Fourier Transform, and Cost

Formalization of Section 3.2 (`section:b_spline`, Eqs. 18–21, Table 1 row 3, lines 642–665 &
703) of O'Brien and Sünderhauf, "Quantum state preparation via piecewise QSVT" (`arXiv:2409.07332`).

## Main definitions

* `Papers.arxiv_2409_07332.bsplineWindow`:
  recursive `m`-fold self-convolution `w_m` (Eqs. 18–19, lines 646–654).
* `Papers.arxiv_2409_07332.bsplineClosedForm`, `bsplinePiecePoly`:
  exact truncated-power closed form (Eq. 20) and degree-`≤ m - 1` polynomial on each equal piece.
* `Papers.arxiv_2409_07332.bsplinePrepToffoliCost`:
  equal-segment piecewise-QSVT Toffoli cost using `equalSegmentBlockEncodingToffoliCost`
  (Section 3.2 line 655, Section 4.1 line 737, Table 1 row 3).

## Main results

* `Papers.arxiv_2409_07332.bsplineWindow_eq_closedForm`, `bsplineWindow_eq_piecePoly`:
  exact closed form and `m`-piecewise polynomial structure of degree `m - 1` (Eq. 20, line 655).
* `Papers.arxiv_2409_07332.bsplineWindow_fourierIntegral`, `bsplineWindow_fourier_at_dft`:
  exact Fourier transform proportional to `sinc(x π / m)^m` (Eq. 21, line 662).
* `Papers.arxiv_2409_07332.bsplineEq20_prefactor_eq`:
  exact verification of the Eq. (20) normalized prefactor `m^{m+1} / 2^{n(m-1/2)} * (π/(3m))^{1/4}`.
* `Papers.arxiv_2409_07332.bspline_toffoli_cost_bound`, `bspline_toffoli_cost_table1`:
  `O(m^{5/4} max(n, m, b))` (line 655) and Table 1 row 3 `O(m^{5/4} max(n, b))` Toffoli scaling.
-/

public section

namespace Papers.arxiv_2409_07332

open MeasureTheory Polynomial
open scoped Real

/-! ### Self-Convolution Definition & Basic Properties (Eqs. 18–19) -/

/-- The `m`-th B-spline window function `w_m(x)` on `[-2^{n-1}, 2^{n-1}]` obtained by `m`-fold
rescaled self-convolution of the rectangular window `w_1(x) = 1_{|x| < 2^n / 2}` (Eqs. 18–19,
lines 646–654). Note `(2 : ℝ) ^ n / 2 = (2 : ℝ) ^ (n - 1)` for all `n ≥ 1`. -/
public noncomputable def bsplineWindow (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => if |x| < (2 : ℝ) ^ n / 2 then 1 else 0
  | m + 2, x =>
    ∫ z : ℝ,
      bsplineWindow n 1 (((m + 2 : ℕ) : ℝ) * z) *
        bsplineWindow n (m + 1) ((((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (x - z))

/-- Exact truncated-power closed form for the `m`-th B-spline window (`m ≥ 2`) on
`[-2^{n-1}, 2^{n-1}]` (matching Eq. 20, line 657, before normalization by `1 / 𝒩̃`). -/
public noncomputable def bsplineClosedForm (n m : ℕ) (x : ℝ) : ℝ :=
  ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
    ∑ p ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ p *
        (max 0 (x - ((p : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)))) ^ (m - 1)) /
        ((p.factorial : ℝ) * ((m - p).factorial : ℝ))

/-- Explicit degree-`≤ m - 1` polynomial agreeing with `bsplineWindow n m` on the `j`-th equal
sub-interval `[(j - m/2) * 2^n / m, (j + 1 - m/2) * 2^n / m]` (`j < m`, `m ≥ 2`, line 655). -/
public noncomputable def bsplinePiecePoly (n m j : ℕ) : ℝ[X] :=
  Polynomial.C ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) *
    ∑ p ∈ Finset.range (j + 1),
      Polynomial.C
          ((-1 : ℝ) ^ p / ((p.factorial : ℝ) * ((m - p).factorial : ℝ))) *
        (X - Polynomial.C (((p : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)))) ^ (m - 1)

/-- Degree bound `(bsplinePiecePoly n m j).natDegree ≤ m - 1` (line 655). -/
public theorem natDegree_bsplinePiecePoly_le (n m j : ℕ) :
    (bsplinePiecePoly n m j).natDegree ≤ m - 1 := by
  unfold bsplinePiecePoly
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p _ ↦ ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Support of `bsplineWindow n m`: `w_m(x) = 0` whenever `(2 : ℝ) ^ n / 2 ≤ |x|` (`m ≥ 1`). -/
public theorem bsplineWindow_eq_zero_of_abs_ge (n : ℕ) :
    ∀ (m : ℕ), 1 ≤ m → ∀ {x : ℝ}, (2 : ℝ) ^ n / 2 ≤ |x| → bsplineWindow n m x = 0
  | 0, hm, _, _ => by omega
  | 1, _, x, hx => by
    simp only [bsplineWindow]
    exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx h).elim
  | m + 2, _, x, hx => by
    rw [bsplineWindow]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hM : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hM1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    by_cases hz : |((m + 2 : ℕ) : ℝ) * z| < (2 : ℝ) ^ n / 2
    · have hz_abs : |z| < ((2 : ℝ) ^ n / 2) / ((m + 2 : ℕ) : ℝ) := by
        rw [abs_mul, abs_of_pos hM] at hz
        rwa [lt_div_iff₀ hM, mul_comm]
      have hxz : (2 : ℝ) ^ n / 2 ≤ |(((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (x - z)| := by
        rw [abs_mul, abs_of_pos (div_pos hM hM1)]
        have htri : |x| - |z| ≤ |x - z| := abs_sub_abs_le_abs_sub x z
        have hge : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ n / 2) ≤ |x| - |z| := by
          have h1 : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          have h2 : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ n / 2) +
              ((2 : ℝ) ^ n / 2) / ((m + 2 : ℕ) : ℝ) = (2 : ℝ) ^ n / 2 := by
            field_simp [hM.ne']; rw [h1]
          linarith
        have hmul := mul_le_mul_of_nonneg_left (le_trans hge htri) (div_pos hM hM1).le
        have hcancel : (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
            (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ n / 2)) = (2 : ℝ) ^ n / 2 := by
          field_simp [hM.ne', hM1.ne']
        linarith
      rw [bsplineWindow_eq_zero_of_abs_ge n (m + 1) (by omega) hxz, mul_zero]; rfl
    · simp only [bsplineWindow, hz, ↓reduceIte, zero_mul]; rfl

/-- Nonnegativity `0 ≤ bsplineWindow n m x` for all `n, m, x`. -/
public theorem bsplineWindow_nonneg (n : ℕ) : ∀ (m : ℕ) (x : ℝ), 0 ≤ bsplineWindow n m x
  | 0, _ => by simp [bsplineWindow]
  | 1, x => by
    simp only [bsplineWindow]
    split_ifs <;> norm_num
  | m + 2, x => by
    rw [bsplineWindow]
    refine MeasureTheory.integral_nonneg fun z ↦
      mul_nonneg (bsplineWindow_nonneg n 1 _) (bsplineWindow_nonneg n (m + 1) _)

/-! ### Exact Closed Form & Piecewise Polynomial Structure (Eq. 20) -/

/-- `u ↦ (max 0 u)^(k + 2)` is everywhere differentiable on `ℝ` with derivative
`(k + 2) * (max 0 u)^(k + 1)`. -/
private theorem hasDerivAt_max_zero_pow (k : ℕ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ (k + 2))
      (((k + 2 : ℕ) : ℝ) * (max 0 u) ^ (k + 1)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : (fun t : ℝ ↦ (max 0 t) ^ (k + 2)) =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hu] with t ht
      rw [max_eq_left ht.le, zero_pow (by omega)]
    rw [max_eq_left hu.le, zero_pow (by omega), mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [max_self, zero_pow (by omega), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hle : ∀ t : ℝ,
        ‖t⁻¹ • ((max 0 (0 + t)) ^ (k + 2) - (max 0 (0 : ℝ)) ^ (k + 2))‖ ≤ |t| ^ (k + 1) := by
      intro t
      rw [zero_add, max_self, zero_pow (by omega), sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv]
      by_cases ht : t ≤ 0
      · rw [max_eq_left ht, zero_pow (by omega), abs_zero, mul_zero]; positivity
      · push Not at ht
        rw [max_eq_right ht.le, abs_of_pos (pow_pos ht _), abs_of_pos ht, pow_succ',
          ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    have h0 : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (k + 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : Continuous (fun t : ℝ ↦ |t| ^ (k + 1)) := continuous_abs.pow (k + 1)
      have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {(0 : ℝ)}ᶜ))
      simpa [zero_pow (Nat.succ_ne_zero k)] using h
    exact squeeze_zero_norm hle h0
  · have heq : (fun t : ℝ ↦ (max 0 t) ^ (k + 2)) =ᶠ[nhds u] fun t ↦ t ^ (k + 2) := by
      filter_upwards [lt_mem_nhds hu] with t ht
      rw [max_eq_right ht.le]
    rw [max_eq_right hu.le]
    exact (hasDerivAt_pow (k + 2) u).congr_of_eventuallyEq heq

/-- Integral of `(max 0 (c * (x - z) - a))^(k + 1)` over `[-r, r]` for `c > 0`. -/
private theorem integral_max_zero_linear_pow {c r x a : ℝ} (hc : 0 < c) (k : ℕ) :
    ∫ z in (-r)..r, (max 0 (c * (x - z) - a)) ^ (k + 1) =
      (1 / (c * ((k + 2 : ℕ) : ℝ))) *
        ((max 0 (c * (x + r) - a)) ^ (k + 2) - (max 0 (c * (x - r) - a)) ^ (k + 2)) := by
  let G : ℝ → ℝ := fun z ↦
    -(1 / (c * ((k + 2 : ℕ) : ℝ))) * (max 0 (c * (x - z) - a)) ^ (k + 2)
  have hderiv : ∀ z ∈ Set.uIcc (-r) r,
      HasDerivAt G ((max 0 (c * (x - z) - a)) ^ (k + 1)) z := by
    intro z _
    have hlin : HasDerivAt (fun s : ℝ ↦ c * (x - s) - a) (-c) z := by
      have h1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) z := (hasDerivAt_id z).const_sub x
      have h2 := (h1.const_mul c).sub_const a
      simpa using h2
    have hcomp := (hasDerivAt_max_zero_pow k (c * (x - z) - a)).comp z hlin
    have hmul := hcomp.const_mul (-(1 / (c * ((k + 2 : ℕ) : ℝ))))
    have hsimp : -(1 / (c * ((k + 2 : ℕ) : ℝ))) *
        ((((k + 2 : ℕ) : ℝ) * (max 0 (c * (x - z) - a)) ^ (k + 1)) * -c) =
        (max 0 (c * (x - z) - a)) ^ (k + 1) := by
      have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hc.ne', hk2]
    rwa [hsimp] at hmul
  have hint : IntervalIntegrable (fun z : ℝ ↦ (max 0 (c * (x - z) - a)) ^ (k + 1))
      volume (-r) r := by
    refine Continuous.intervalIntegrable ?_ (-r) r
    exact ((continuous_const.max
      (((continuous_const.sub continuous_id).const_mul c).sub continuous_const))).pow (k + 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, sub_neg_eq_add]
  ring

/-- Helper: linearity of interval integrals over finite sums. -/
private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf_i : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hf_s : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume a b := by
      clear ih hi hf_i hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj iht =>
        have h1 := hf_s j (Finset.mem_insert_self j t)
        have h2 := iht fun k hk ↦ hf_s k (Finset.mem_insert_of_mem hk)
        have hrew : (fun x ↦ ∑ k ∈ insert j t, f k x) = fun x ↦ f j x + ∑ k ∈ t, f k x := by
          funext x; exact Finset.sum_insert hj
        rw [hrew]
        exact h1.add h2
    have hrew : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
      funext x; exact Finset.sum_insert hi
    rw [hrew, intervalIntegral.integral_add hf_i hsum_int, ih hf_s, Finset.sum_insert hi]

/-- Base case `m = 2`: `bsplineWindow n 2 x = bsplineClosedForm n 2 x`. -/
private theorem bsplineWindow_two_eq_closedForm (n : ℕ) (x : ℝ) :
    bsplineWindow n 2 x = bsplineClosedForm n 2 x := by
  set H : ℝ := (2 : ℝ) ^ n / 2
  have hH : 0 < H := by positivity
  let a : ℝ := max (-(H / 2)) (x - H / 2)
  let b : ℝ := min (H / 2) (x + H / 2)
  have hfun : (fun z : ℝ ↦
        bsplineWindow n 1 (((2 : ℕ) : ℝ) * z) *
          bsplineWindow n 1 ((((2 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) * (x - z))) =
      Set.indicator (Set.Ioo a b) (fun _ : ℝ ↦ (1 : ℝ)) := by
    funext z
    simp only [bsplineWindow, Nat.cast_ofNat, Nat.cast_one, div_one, Set.indicator, Set.mem_Ioo]
    have h1 : |2 * z| < H ↔ -(H / 2) < z ∧ z < H / 2 := by
      rw [abs_lt]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h2 : |2 * (x - z)| < H ↔ x - H / 2 < z ∧ z < x + H / 2 := by
      rw [abs_lt]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hand : (|2 * z| < H ∧ |2 * (x - z)| < H) ↔ a < z ∧ z < b := by
      rw [h1, h2]
      simp only [a, b, max_lt_iff, lt_min_iff]
      tauto
    by_cases hc : a < z ∧ z < b
    · have ⟨hc1, hc2⟩ := hand.mpr hc
      simp only [H, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hc1 hc2
      simp [hc, hc1, hc2]
    · by_cases hc1 : |2 * z| < H
      · have hc2 : ¬|2 * (x - z)| < H := fun h ↦ hc (hand.mp ⟨hc1, h⟩)
        simp only [H, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hc1 hc2
        simp [hc, hc2]
      · simp only [H, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hc1
        simp [hc, hc1]
  have hvol : (ENNReal.ofReal (b - a)).toReal = max 0 (b - a) := by
    by_cases hba : 0 ≤ b - a
    · rw [ENNReal.toReal_ofReal hba, max_eq_right hba]
    · push Not at hba
      rw [ENNReal.ofReal_of_nonpos hba.le, ENNReal.toReal_zero, max_eq_left hba.le]
  have hlhs : bsplineWindow n 2 x = max 0 (b - a) := by
    rw [bsplineWindow, hfun, MeasureTheory.integral_indicator measurableSet_Ioo,
      MeasureTheory.setIntegral_const, Measure.real_def, Real.volume_Ioo, smul_eq_mul, mul_one,
      hvol]
  have hrhs : bsplineClosedForm n 2 x = max 0 (x + H) - 2 * max 0 x + max 0 (x - H) := by
    unfold bsplineClosedForm
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hH2 : (2 : ℝ) ^ n / (2 : ℝ) = H := rfl
    norm_num [hH2]
    ring
  rw [hlhs, hrhs]
  by_cases hx1 : x ≤ -H
  · have hb : b = x + H / 2 := min_eq_right (by linarith)
    have ha : a = -(H / 2) := max_eq_left (by linarith)
    rw [hb, ha, max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  · push Not at hx1
    by_cases hx2 : x ≤ 0
    · have hb : b = x + H / 2 := min_eq_right (by linarith)
      have ha : a = -(H / 2) := max_eq_left (by linarith)
      rw [hb, ha, max_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    · push Not at hx2
      by_cases hx3 : x ≤ H
      · have hb : b = H / 2 := min_eq_left (by linarith)
        have ha : a = x - H / 2 := max_eq_right (by linarith)
        rw [hb, ha, max_eq_right (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · push Not at hx3
        have hb : b = H / 2 := min_eq_left (by linarith)
        have ha : a = x - H / 2 := max_eq_right (by linarith)
        rw [hb, ha, max_eq_left (by linarith), max_eq_right (by linarith),
          max_eq_right (by linarith), max_eq_right (by linarith)]; ring

/-- Exact closed form of the `m`-th B-spline window function (`m ≥ 2`, Eq. 20, line 657):
`bsplineWindow n m x = bsplineClosedForm n m x`. -/
public theorem bsplineWindow_eq_closedForm (n : ℕ) :
    ∀ (m : ℕ), 2 ≤ m → ∀ x : ℝ, bsplineWindow n m x = bsplineClosedForm n m x
  | 0, hm, _ => by omega
  | 1, hm, _ => by omega
  | 2, _, x => bsplineWindow_two_eq_closedForm n x
  | m + 3, _, x => by
    set H : ℝ := (2 : ℝ) ^ n / 2
    set M : ℕ := m + 3
    set m' : ℕ := m + 2
    have hH : 0 < H := by positivity
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hm'pos : (0 : ℝ) < (m' : ℝ) := by positivity
    set r : ℝ := H / (M : ℝ)
    set c : ℝ := (M : ℝ) / (m' : ℝ)
    have hr : 0 < r := div_pos hH hMpos
    have hc : 0 < c := div_pos hMpos hm'pos
    -- Rewrite the recursive integral over `ℝ` as an interval integral over `[-r, r]`
    have hrec : bsplineWindow n M x =
        ∫ z in (-r)..r, bsplineClosedForm n m' (c * (x - z)) := by
      rw [show M = m + 1 + 2 from rfl, bsplineWindow]
      have hind : (fun z : ℝ ↦ bsplineWindow n 1 ((M : ℝ) * z) *
            bsplineWindow n m' (c * (x - z))) =
          Set.indicator (Set.Ioo (-r) r) (fun z ↦ bsplineClosedForm n m' (c * (x - z))) := by
        funext z
        have hmem : |(M : ℝ) * z| < H ↔ z ∈ Set.Ioo (-r) r := by
          rw [abs_lt, Set.mem_Ioo]
          constructor <;> intro ⟨h1, h2⟩ <;> constructor
          · simp only [r, ← neg_div]; rw [div_lt_iff₀ hMpos]; linarith
          · simp only [r]; rw [lt_div_iff₀ hMpos]; linarith
          · simp only [r, ← neg_div] at h1; rw [div_lt_iff₀ hMpos] at h1; linarith
          · simp only [r] at h2; rw [lt_div_iff₀ hMpos] at h2; linarith
        simp only [bsplineWindow, Set.indicator]
        by_cases hz : z ∈ Set.Ioo (-r) r
        · have hz' := hmem.mpr hz
          simp only [H] at hz'
          simp only [hz, hz', ↓reduceIte, one_mul]
          exact bsplineWindow_eq_closedForm n m' (by omega) _
        · have hz' : ¬|(M : ℝ) * z| < H := mt hmem.mp hz
          simp only [H] at hz'
          simp only [hz, hz', ↓reduceIte, zero_mul]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Ioo,
        intervalIntegral.integral_of_le (by linarith : -r ≤ r),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hrec]
    -- Expand `bsplineClosedForm n m'` and pull constants and the finite sum outside the integral
    have hcont_term : ∀ q : ℕ,
        IntervalIntegrable
          (fun z : ℝ ↦
            ((-1 : ℝ) ^ q *
              (max 0 (c * (x - z) - ((q : ℝ) - (m' : ℝ) / 2) * ((2 : ℝ) ^ n / (m' : ℝ)))) ^
                (m' - 1)) /
            ((q.factorial : ℝ) * ((m' - q).factorial : ℝ)))
          volume (-r) r := fun q ↦ by
      refine Continuous.intervalIntegrable ?_ (-r) r
      have h1 : Continuous (fun z : ℝ ↦
          max 0 (c * (x - z) - ((q : ℝ) - (m' : ℝ) / 2) * ((2 : ℝ) ^ n / (m' : ℝ)))) :=
        continuous_const.max
          (((continuous_const.sub continuous_id).const_mul c).sub continuous_const)
      exact (continuous_const.mul (h1.pow (m' - 1))).div_const _
    unfold bsplineClosedForm
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_finset_sum _ fun q _ ↦ hcont_term q]
    -- Evaluate each term's integral using `integral_max_zero_linear_pow`
    let f : ℕ → ℝ := fun p ↦
      (max 0 (x - ((p : ℝ) - (M : ℝ) / 2) * ((2 : ℝ) ^ n / (M : ℝ)))) ^ m'
    have hterm_int : ∀ q ∈ Finset.range (m' + 1),
        (∫ z in (-r)..r,
          ((-1 : ℝ) ^ q *
            (max 0 (c * (x - z) - ((q : ℝ) - (m' : ℝ) / 2) * ((2 : ℝ) ^ n / (m' : ℝ)))) ^
              (m' - 1)) /
          ((q.factorial : ℝ) * ((m' - q).factorial : ℝ))) =
        ((M : ℝ) ^ (m' - 1) / (m' : ℝ) ^ m') *
          (((-1 : ℝ) ^ q / ((q.factorial : ℝ) * ((m' - q).factorial : ℝ))) *
            (f q - f (q + 1))) := by
      intro q _
      have hpull : (fun z : ℝ ↦
          ((-1 : ℝ) ^ q *
            (max 0 (c * (x - z) - ((q : ℝ) - (m' : ℝ) / 2) * ((2 : ℝ) ^ n / (m' : ℝ)))) ^
              (m' - 1)) /
          ((q.factorial : ℝ) * ((m' - q).factorial : ℝ))) =
          fun z : ℝ ↦
            ((-1 : ℝ) ^ q / ((q.factorial : ℝ) * ((m' - q).factorial : ℝ))) *
              (max 0 (c * (x - z) - ((q : ℝ) - (m' : ℝ) / 2) * ((2 : ℝ) ^ n / (m' : ℝ)))) ^
                (m + 1) := by
        funext z
        have hm1 : m' - 1 = m + 1 := rfl
        rw [hm1]; ring
      rw [hpull, intervalIntegral.integral_const_mul, integral_max_zero_linear_pow hc m]
      have hknot_plus :
          c * (x + r) - ((q : ℝ) - (m' : ℝ) / 2) * ((2 : ℝ) ^ n / (m' : ℝ)) =
          c * (x - ((q : ℝ) - (M : ℝ) / 2) * ((2 : ℝ) ^ n / (M : ℝ))) := by
        have hM_eq : (M : ℝ) = (m' : ℝ) + 1 := by simp only [M, m']; push_cast; ring
        have hH_eq : H = (2 : ℝ) ^ n / 2 := rfl
        simp only [c, r, hH_eq]
        field_simp [hMpos.ne', hm'pos.ne']
        rw [hM_eq]; ring
      have hknot_minus :
          c * (x - r) - ((q : ℝ) - (m' : ℝ) / 2) * ((2 : ℝ) ^ n / (m' : ℝ)) =
          c * (x - (((q + 1 : ℕ) : ℝ) - (M : ℝ) / 2) * ((2 : ℝ) ^ n / (M : ℝ))) := by
        have hM_eq : (M : ℝ) = (m' : ℝ) + 1 := by simp only [M, m']; push_cast; ring
        have hH_eq : H = (2 : ℝ) ^ n / 2 := rfl
        simp only [c, r, hH_eq]
        push_cast
        field_simp [hMpos.ne', hm'pos.ne']
        rw [hM_eq]; ring
      have hmax_mul : ∀ y : ℝ, max 0 (c * y) = c * max 0 y := fun y ↦ by
        by_cases hy : 0 ≤ y
        · rw [max_eq_right hy, max_eq_right (mul_nonneg hc.le hy)]
        · push Not at hy
          rw [max_eq_left hy.le, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.le hy.le), mul_zero]
      rw [hknot_plus, hknot_minus, hmax_mul, hmax_mul, mul_pow, mul_pow]
      have hpow_fac : (1 / (c * ((m + 2 : ℕ) : ℝ))) * c ^ (m + 2) =
          (M : ℝ) ^ (m' - 1) / (m' : ℝ) ^ m' := by
        have hcm : c * ((m + 2 : ℕ) : ℝ) = (M : ℝ) := by
          simp only [c, m']; field_simp [hm'pos.ne']
        rw [hcm]
        have hm'm : m + 2 = m' := rfl
        have hMpow : (M : ℝ) ^ m' = (M : ℝ) ^ (m' - 1) * (M : ℝ) := by
          have : m' = (m' - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        rw [hm'm]
        simp only [c, div_pow]
        rw [hMpow]
        field_simp [hMpos.ne', hm'pos.ne']
      simp only [f, show m + 2 = m' from rfl]
      linear_combination
        ((-1 : ℝ) ^ q / ((q.factorial : ℝ) * ((m' - q).factorial : ℝ))) *
          ((max 0 (x - ((q : ℝ) - (M : ℝ) / 2) * ((2 : ℝ) ^ n / (M : ℝ)))) ^ m' -
            (max 0 (x - (((q + 1 : ℕ) : ℝ) - (M : ℝ) / 2) * ((2 : ℝ) ^ n / (M : ℝ)))) ^ m') *
          hpow_fac
    rw [Finset.sum_congr rfl hterm_int, ← Finset.mul_sum]
    -- Pascal telescoping identity for the alternating binomial sum
    have htelescope :
        (∑ q ∈ Finset.range (m' + 1),
          ((-1 : ℝ) ^ q / ((q.factorial : ℝ) * ((m' - q).factorial : ℝ))) * (f q - f (q + 1))) =
        (M : ℝ) * ∑ p ∈ Finset.range (M + 1),
          ((-1 : ℝ) ^ p * f p) / ((p.factorial : ℝ) * ((M - p).factorial : ℝ)) := by
      have hsplit_sub :
          (∑ q ∈ Finset.range (m' + 1),
            ((-1 : ℝ) ^ q / ((q.factorial : ℝ) * ((m' - q).factorial : ℝ))) * (f q - f (q + 1))) =
          (∑ q ∈ Finset.range (m' + 1),
            ((-1 : ℝ) ^ q / ((q.factorial : ℝ) * ((m' - q).factorial : ℝ))) * f q) -
          (∑ q ∈ Finset.range (m' + 1),
            ((-1 : ℝ) ^ q / ((q.factorial : ℝ) * ((m' - q).factorial : ℝ))) * f (q + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hsplit_sub]
      rw [Finset.sum_range_succ' _ m', Finset.sum_range_succ _ m']
      have hM_eq_succ : M = m' + 1 := rfl
      rw [hM_eq_succ, Finset.sum_range_succ _ (m' + 1), Finset.sum_range_succ' _ m']
      have hmid :
          (∑ k ∈ Finset.range m',
            ((-1 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) * ((m' - (k + 1)).factorial : ℝ))) *
              f (k + 1)) -
          (∑ k ∈ Finset.range m',
            ((-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((m' - k).factorial : ℝ))) * f (k + 1)) =
          ((m' + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range m',
            ((-1 : ℝ) ^ (k + 1) * f (k + 1)) /
              (((k + 1).factorial : ℝ) * ((m' + 1 - (k + 1)).factorial : ℝ)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m' := Finset.mem_range.mp hk
        have hsub_eq : m' - k = (m' - (k + 1)) + 1 := by omega
        have hsub2 : m' + 1 - (k + 1) = m' - k := by omega
        have hcoeff :
            (-1 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) * ((m' - (k + 1)).factorial : ℝ)) -
              (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((m' - k).factorial : ℝ)) =
            ((m' + 1 : ℕ) : ℝ) *
              ((-1 : ℝ) ^ (k + 1) /
                (((k + 1).factorial : ℝ) * ((m' + 1 - (k + 1)).factorial : ℝ))) := by
          rw [hsub2, hsub_eq, Nat.factorial_succ (m' - (k + 1)), Nat.factorial_succ k]
          have hf1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hf2 : ((m' - (k + 1)).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hmk : ((m' - (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          simp only [pow_succ, mul_neg_one]
          push_cast
          field_simp [hf1, hf2, hk1, hmk]
          have hm_eq : (m' : ℝ) = (k : ℝ) + 1 + ((m' - (k + 1) : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m' = k + 1 + (m' - (k + 1)))
          rw [hm_eq]; ring
        calc (-1 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) * ((m' - (k + 1)).factorial : ℝ)) *
                f (k + 1) -
              (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((m' - k).factorial : ℝ)) * f (k + 1)
            = ((-1 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) * ((m' - (k + 1)).factorial : ℝ)) -
                (-1 : ℝ) ^ k / ((k.factorial : ℝ) * ((m' - k).factorial : ℝ))) * f (k + 1) := by
              ring
          _ = ((m' + 1 : ℕ) : ℝ) *
                ((-1 : ℝ) ^ (k + 1) * f (k + 1) /
                  (((k + 1).factorial : ℝ) * ((m' + 1 - (k + 1)).factorial : ℝ))) := by
              rw [hcoeff]; ring
      have h0_term :
          ((-1 : ℝ) ^ 0 / (((0 : ℕ).factorial : ℝ) * ((m' - 0).factorial : ℝ))) * f 0 =
          ((m' + 1 : ℕ) : ℝ) *
            (((-1 : ℝ) ^ 0 * f 0) /
              (((0 : ℕ).factorial : ℝ) * (((m' + 1) - 0).factorial : ℝ))) := by
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.factorial_succ]
        have hf : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm1 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hf, hm1]
      have htop_term :
          -((-1 : ℝ) ^ m' / ((m'.factorial : ℝ) * ((m' - m').factorial : ℝ))) * f (m' + 1) =
          ((m' + 1 : ℕ) : ℝ) *
            (((-1 : ℝ) ^ (m' + 1) * f (m' + 1)) /
              (((m' + 1).factorial : ℝ) * ((m' + 1 - (m' + 1)).factorial : ℝ))) := by
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, Nat.factorial_succ,
          pow_succ]
        have hf : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hm1 : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hf, hm1]
      linear_combination hmid + h0_term + htop_term
    rw [htelescope]
    have hpref :
        ((m' : ℝ) ^ (m' - 1) / ((m' - 1).factorial : ℝ)) *
          ((M : ℝ) ^ (m' - 1) / (m' : ℝ) ^ m') * (M : ℝ) =
        (M : ℝ) ^ (M - 1) / ((M - 1).factorial : ℝ) := by
      have hMsub : M - 1 = m' := rfl
      have hfac : (m'.factorial : ℝ) = (m' : ℝ) * ((m' - 1).factorial : ℝ) := by
        exact_mod_cast (show m'.factorial = m' * (m' - 1).factorial from Nat.factorial_succ (m + 1))
      have hfac_ne : ((m' - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hm'pow : (m' : ℝ) ^ m' = (m' : ℝ) ^ (m' - 1) * (m' : ℝ) := pow_succ (m' : ℝ) (m + 1)
      have hMpow : (M : ℝ) ^ m' = (M : ℝ) ^ (m' - 1) * (M : ℝ) := pow_succ (M : ℝ) (m + 1)
      rw [hMsub, hfac, hm'pow, hMpow]
      field_simp [hm'pos.ne', hfac_ne]
    calc ((m' : ℝ) ^ (m' - 1) / ((m' - 1).factorial : ℝ)) *
          (((M : ℝ) ^ (m' - 1) / (m' : ℝ) ^ m') *
            ((M : ℝ) * ∑ p ∈ Finset.range (M + 1),
              ((-1 : ℝ) ^ p * f p) / ((p.factorial : ℝ) * ((M - p).factorial : ℝ))))
        = (((m' : ℝ) ^ (m' - 1) / ((m' - 1).factorial : ℝ)) *
            ((M : ℝ) ^ (m' - 1) / (m' : ℝ) ^ m') * (M : ℝ)) *
          ∑ p ∈ Finset.range (M + 1),
            ((-1 : ℝ) ^ p * f p) / ((p.factorial : ℝ) * ((M - p).factorial : ℝ)) := by ring
      _ = ((M : ℝ) ^ (M - 1) / ((M - 1).factorial : ℝ)) *
          ∑ p ∈ Finset.range (M + 1),
            ((-1 : ℝ) ^ p * f p) / ((p.factorial : ℝ) * ((M - p).factorial : ℝ)) := by rw [hpref]

/-- The `m`-th B-spline window (`m ≥ 2`) is an `m`-piecewise polynomial of degree `m - 1`:
on the `j`-th equal segment `[(j - m/2) * 2^n / m, (j + 1 - m/2) * 2^n / m]` (`j < m`),
`bsplineWindow n m x = (bsplinePiecePoly n m j).eval x` (Section 3.2, line 655). -/
public theorem bsplineWindow_eq_piecePoly {n m j : ℕ} (hm : 2 ≤ m) (hj : j < m) {x : ℝ}
    (hx : x ∈ Set.Icc
      (((j : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)))
      ((((j + 1 : ℕ) : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)))) :
    bsplineWindow n m x = (bsplinePiecePoly n m j).eval x := by
  rw [bsplineWindow_eq_closedForm n m hm x]
  unfold bsplineClosedForm bsplinePiecePoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
  congr 1
  have hstep_pos : (0 : ℝ) < (2 : ℝ) ^ n / (m : ℝ) := by positivity
  have hsplit : Finset.range (m + 1) = Finset.range (j + 1) ∪ Finset.Ico (j + 1) (m + 1) := by
    ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) (m + 1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_range] at hp1
    rw [Finset.mem_Ico] at hp2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have htail :
      (∑ p ∈ Finset.Ico (j + 1) (m + 1),
        ((-1 : ℝ) ^ p *
          (max 0 (x - ((p : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)))) ^ (m - 1)) /
          ((p.factorial : ℝ) * ((m - p).factorial : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hjp : j + 1 ≤ p := (Finset.mem_Ico.mp hp).1
    have hle : x - ((p : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)) ≤ 0 := by
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hjp
      have h2 : (((j + 1 : ℕ) : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)) ≤
          ((p : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)) := by gcongr
      linarith [hx.2]
    rw [max_eq_left hle, zero_pow (by omega : m - 1 ≠ 0), mul_zero, zero_div]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpj : p ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hge : 0 ≤ x - ((p : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)) := by
    have h1 : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hpj
    have h2 : ((p : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)) ≤
        ((j : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)) := by gcongr
    linarith [hx.1]
  rw [max_eq_right hge]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
  ring

/-! ### Exact Fourier Transform & Eq. (20) Normalization Identity (Eqs. 20–21) -/

/-- `bsplineWindow n m` is continuous for `m ≥ 2`. -/
private theorem continuous_bsplineWindow (n : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    Continuous (bsplineWindow n m) := by
  have heq : bsplineWindow n m = bsplineClosedForm n m :=
    funext (bsplineWindow_eq_closedForm n m hm)
  rw [heq]
  unfold bsplineClosedForm
  refine continuous_const.mul ?_
  have hsum : ∀ s : Finset ℕ, Continuous (fun x : ℝ ↦ ∑ p ∈ s,
      ((-1 : ℝ) ^ p *
        (max 0 (x - ((p : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)))) ^ (m - 1)) /
        ((p.factorial : ℝ) * ((m - p).factorial : ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert p t hp ih =>
      have hrew : (fun x : ℝ ↦ ∑ q ∈ insert p t,
            ((-1 : ℝ) ^ q *
              (max 0 (x - ((q : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)))) ^ (m - 1)) /
              ((q.factorial : ℝ) * ((m - q).factorial : ℝ))) =
          fun x ↦
            (((-1 : ℝ) ^ p *
              (max 0 (x - ((p : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)))) ^ (m - 1)) /
              ((p.factorial : ℝ) * ((m - p).factorial : ℝ))) +
            ∑ q ∈ t,
              ((-1 : ℝ) ^ q *
                (max 0 (x - ((q : ℝ) - (m : ℝ) / 2) * ((2 : ℝ) ^ n / (m : ℝ)))) ^ (m - 1)) /
                ((q.factorial : ℝ) * ((m - q).factorial : ℝ)) := by
        funext x; exact Finset.sum_insert hp
      rw [hrew]
      exact ((continuous_const.mul
        ((continuous_const.max (continuous_id.sub continuous_const)).pow (m - 1))).div_const _).add
        ih
  exact hsum (Finset.range (m + 1))

/-- `bsplineWindow n m` is measurable and bounded by a constant on `ℝ` for every `m ≥ 1`. -/
private theorem bsplineWindow_measurable_and_bounded (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Measurable (bsplineWindow n m) ∧ ∃ B : ℝ, ∀ x : ℝ, |bsplineWindow n m x| ≤ B := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨?_, 1, fun x ↦ ?_⟩
    · have h1 : bsplineWindow n 1 = fun x : ℝ ↦ if |x| < (2 : ℝ) ^ n / 2 then (1 : ℝ) else 0 :=
        funext fun x ↦ by simp only [bsplineWindow]
      rw [h1]
      exact Measurable.ite (measurableSet_lt continuous_abs.measurable measurable_const)
        measurable_const measurable_const
    · simp only [bsplineWindow]
      split_ifs <;> norm_num
  · have hc : Continuous (bsplineWindow n m) := continuous_bsplineWindow n hm2
    refine ⟨hc.measurable, ?_⟩
    set H : ℝ := (2 : ℝ) ^ n / 2
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (-H) H) hc.continuousOn
    refine ⟨max B 0, fun x ↦ ?_⟩
    by_cases hx : |x| < H
    · have hmem : x ∈ Set.Icc (-H) H := ⟨(abs_lt.mp hx).1.le, (abs_lt.mp hx).2.le⟩
      exact le_trans (by simpa [Real.norm_eq_abs] using hB x hmem) (le_max_left _ _)
    · push Not at hx
      rw [bsplineWindow_eq_zero_of_abs_ge n m hm hx, abs_zero]
      exact le_max_right _ _

/-- **Equation (21)** (Section 3.2, lines 660–664): exact Fourier transform of the `m`-th B-spline
window `bsplineWindow n m`:
`∫ x : ℝ, (w_m x : ℂ) * exp(-i ω x) = ((2^n)^m / (m * m!)) * sinc(2^{n-1} ω / m)^m`
for all `n : ℕ`, `m ≥ 1`, and `ω : ℝ`. -/
public theorem bsplineWindow_fourierIntegral (n : ℕ) :
    ∀ (m : ℕ), 1 ≤ m → ∀ ω : ℝ,
      ∫ x : ℝ, (bsplineWindow n m x : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) =
        ((((2 : ℝ) ^ n) ^ m / ((m : ℝ) * (m.factorial : ℝ)) *
          (Real.sinc (((2 : ℝ) ^ n / 2) * ω / (m : ℝ))) ^ m : ℝ) : ℂ)
  | 0, hm, _ => by omega
  | 1, _, ω => by
    set H : ℝ := (2 : ℝ) ^ n / 2
    have hH : 0 < H := by positivity
    have hind : (fun x : ℝ ↦ (bsplineWindow n 1 x : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) =
        Set.indicator (Set.Ioo (-H) H)
          (fun x : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) := by
      funext x
      simp only [bsplineWindow, Set.indicator, Set.mem_Ioo]
      by_cases hx : |x| < H
      · have hx' := abs_lt.mp hx
        simp only [H] at hx
        simp [hx, hx']
      · have hx' : ¬(-H < x ∧ x < H) := mt abs_lt.mpr hx
        simp only [H] at hx
        simp [hx, hx']
    rw [hind, MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    have h2H : (2 : ℝ) ^ n = 2 * H := by simp only [H]; ring
    by_cases hω : ω = 0
    · subst hω
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, sub_neg_eq_add, Complex.real_smul, mul_one,
        pow_one, Nat.cast_one, Nat.factorial_one, div_one, Real.sinc_zero]
      rw [h2H]
      push_cast; ring
    · have hderiv : ∀ x ∈ Set.uIcc (-H) H,
          HasDerivAt
            (fun t : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) / (-Complex.I * (ω : ℂ)))
            (Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) x := by
        intro x _
        have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (ω : ℂ) * (t : ℂ))
            (-Complex.I * (ω : ℂ)) x := by
          have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          simpa using h1.const_mul (-Complex.I * (ω : ℂ))
        have hexp := hlin.cexp
        have hdiv := hexp.div_const (-Complex.I * (ω : ℂ))
        have hne : -Complex.I * (ω : ℂ) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hω)
        have hsimp : Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) * (-Complex.I * (ω : ℂ)) /
            (-Complex.I * (ω : ℂ)) = Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) :=
          mul_div_cancel_right₀ _ hne
        rwa [hsimp] at hdiv
      have hint : IntervalIntegrable
          (fun x : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) volume (-H) H :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      have hHω_ne : H * ω ≠ 0 := mul_ne_zero hH.ne' hω
      simp only [Nat.cast_one, div_one, pow_one, Nat.factorial_one, mul_one]
      rw [Real.sinc_of_ne_zero hHω_ne]
      have hsin : Complex.exp (-Complex.I * (ω : ℂ) * (H : ℂ)) -
          Complex.exp (-Complex.I * (ω : ℂ) * ((-H : ℝ) : ℂ)) =
          -2 * Complex.I * Complex.sin ((H * ω : ℝ) : ℂ) := by
        rw [Complex.sin]
        have he1 : -Complex.I * (ω : ℂ) * (H : ℂ) = -(((H * ω : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        have he2 : -Complex.I * (ω : ℂ) * ((-H : ℝ) : ℂ) = ((H * ω : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [he1, he2]
        have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        field_simp [h2I]
        rw [Complex.I_sq]
        ring
      rw [← sub_div, hsin, ← Complex.ofReal_sin, h2H]
      have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      have hHc : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
      push_cast
      field_simp [Complex.I_ne_zero, hωc, hHc]
  | m + 2, _, ω => by
    set H : ℝ := (2 : ℝ) ^ n / 2
    set M : ℕ := m + 2
    set m' : ℕ := m + 1
    have hH : 0 < H := by positivity
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hm'pos : (0 : ℝ) < (m' : ℝ) := by positivity
    set r : ℝ := H / (M : ℝ)
    set c : ℝ := (M : ℝ) / (m' : ℝ)
    have hr : 0 < r := div_pos hH hMpos
    have hc : 0 < c := div_pos hMpos hm'pos
    let K : ℝ → ℝ → ℂ := fun x z ↦
      (bsplineWindow n 1 ((M : ℝ) * z) : ℂ) * (bsplineWindow n m' (c * (x - z)) : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))
    have hstep1 : (∫ x : ℝ, (bsplineWindow n M x : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) =
        ∫ x : ℝ, ∫ z : ℝ, K x z := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [show M = m + 2 from rfl, bsplineWindow]
      have hof : (((∫ z : ℝ, bsplineWindow n 1 (((m + 2 : ℕ) : ℝ) * z) *
            bsplineWindow n (m + 1)
              ((((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (x - z))) : ℝ) : ℂ) =
          ∫ z : ℝ, (((bsplineWindow n 1 (((m + 2 : ℕ) : ℝ) * z) *
            bsplineWindow n (m + 1)
              ((((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (x - z))) : ℝ) : ℂ) :=
        (integral_ofReal (𝕜 := ℂ)).symm
      rw [hof, ← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [K, M, m', c, Complex.ofReal_mul]
    rw [hstep1]
    obtain ⟨hm1_meas, B1, hB1⟩ := bsplineWindow_measurable_and_bounded n (m := 1) le_rfl
    obtain ⟨hm'_meas, Bm', hBm'⟩ := bsplineWindow_measurable_and_bounded n (m := m') (by omega)
    have hK_meas : Measurable (Function.uncurry K) := by
      have h1 : Measurable (fun p : ℝ × ℝ ↦ (bsplineWindow n 1 ((M : ℝ) * p.2) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (hm1_meas.comp (measurable_const.mul measurable_snd))
      have h2 : Measurable (fun p : ℝ × ℝ ↦ (bsplineWindow n m' (c * (p.1 - p.2)) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp
          (hm'_meas.comp (measurable_const.mul (measurable_fst.sub measurable_snd)))
      have h3 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (p.1 : ℂ))) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))
      exact (h1.mul h2).mul h3
    have hK_supp : ∀ p : ℝ × ℝ,
        p ∉ Set.Icc (-H) H ×ˢ Set.Icc (-r) r → Function.uncurry K p = 0 := by
      intro ⟨x, z⟩ hp
      simp only [Function.uncurry, K]
      by_cases hz : |(M : ℝ) * z| < H
      · have hz_mem : z ∈ Set.Icc (-r) r := by
          rw [abs_lt] at hz
          exact ⟨by simp only [r, ← neg_div]; rw [div_le_iff₀ hMpos]; linarith,
            by simp only [r]; rw [le_div_iff₀ hMpos]; linarith⟩
        have hx_not : x ∉ Set.Icc (-H) H := fun hx ↦ hp ⟨hx, hz_mem⟩
        have hx_ge : H ≤ |x| := by
          by_contra hlt; push Not at hlt
          exact hx_not ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
        have hz_lt : |z| < r := by
          rw [abs_mul, abs_of_pos hMpos] at hz
          rwa [lt_div_iff₀ hMpos, mul_comm]
        have hxz : H ≤ |c * (x - z)| := by
          rw [abs_mul, abs_of_pos hc]
          have htri : |x| - |z| ≤ |x - z| := abs_sub_abs_le_abs_sub x z
          have hM_eq : (M : ℝ) = (m' : ℝ) + 1 := by simp only [M, m']; push_cast; ring
          have h1 : (m' : ℝ) / (M : ℝ) * H + r = H := by
            simp only [r]; field_simp [hMpos.ne']; rw [hM_eq]
          have h2 : c * ((m' : ℝ) / (M : ℝ) * H) = H := by
            simp only [c]; field_simp [hMpos.ne', hm'pos.ne']
          nlinarith
        rw [bsplineWindow_eq_zero_of_abs_ge n m' (by omega) hxz, Complex.ofReal_zero,
          mul_zero, zero_mul]
      · simp only [bsplineWindow, show ¬|(M : ℝ) * z| < (2 : ℝ) ^ n / 2 from hz,
          ↓reduceIte, Complex.ofReal_zero, zero_mul]
    have hK_int : Integrable (Function.uncurry K) (volume.prod volume) := by
      have hfin : (volume.prod volume) (Set.Icc (-H) H ×ˢ Set.Icc (-r) r) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (by simp) (by simp)
      have hon : IntegrableOn (Function.uncurry K) (Set.Icc (-H) H ×ˢ Set.Icc (-r) r)
          (volume.prod volume) := by
        refine Measure.integrableOn_of_bounded hfin.ne hK_meas.aestronglyMeasurable
          (M := max B1 0 * max Bm' 0) (Filter.Eventually.of_forall fun ⟨x, z⟩ ↦ ?_)
        simp only [Function.uncurry, K, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hexp_norm : ‖Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          have hre : (-Complex.I * (ω : ℂ) * (x : ℂ)).re = 0 := by simp
          rw [hre, Real.exp_zero]
        rw [hexp_norm, mul_one]
        exact mul_le_mul (le_trans (hB1 _) (le_max_left _ _))
          (le_trans (hBm' _) (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
      exact (MeasureTheory.integrableOn_iff_integrable_of_support_subset
        (fun p hp ↦ by by_contra hnot; exact hp (hK_supp p hnot))).mp hon
    rw [MeasureTheory.integral_integral_swap hK_int]
    -- Compute inner `x`-integral for each `z`
    have hinner : ∀ z : ℝ,
        (∫ x : ℝ, K x z) =
        (bsplineWindow n 1 ((M : ℝ) * z) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (z : ℂ)) *
          ((c⁻¹ : ℝ) : ℂ) *
          (∫ s : ℝ, (bsplineWindow n m' s : ℂ) *
            Complex.exp (-Complex.I * ((ω / c : ℝ) : ℂ) * (s : ℂ))) := by
      intro z
      let g : ℝ → ℂ := fun u ↦
        (bsplineWindow n m' (c * u) : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ))
      have hfac : (fun x : ℝ ↦ K x z) =
          fun x : ℝ ↦
            ((bsplineWindow n 1 ((M : ℝ) * z) : ℂ) *
              Complex.exp (-Complex.I * (ω : ℂ) * (z : ℂ))) * g (x - z) := by
        funext x
        simp only [K, g]
        have he : Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) =
            Complex.exp (-Complex.I * (ω : ℂ) * (z : ℂ)) *
              Complex.exp (-Complex.I * (ω : ℂ) * ((x - z : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [he]; ring
      have hg_supp : ∀ u : ℝ, u ∉ Set.Ioc (-(H / c)) (H / c) → g u = 0 := by
        intro u hu
        simp only [g]
        have hcu : H ≤ |c * u| := by
          by_contra hlt; push Not at hlt
          rw [abs_lt] at hlt
          exact hu ⟨by rw [← neg_div, div_lt_iff₀ hc]; linarith,
            by rw [le_div_iff₀ hc]; linarith⟩
        rw [bsplineWindow_eq_zero_of_abs_ge n m' (by omega) hcu, Complex.ofReal_zero, zero_mul]
      have hshift_int : (∫ x : ℝ, g (x - z)) = ∫ u in (-(H / c))..(H / c), g u := by
        have hsupp_x : ∀ x : ℝ, x ∉ Set.Ioc (z - H / c) (z + H / c) → g (x - z) = 0 := by
          intro x hx
          refine hg_supp (x - z) fun hmem ↦ hx ?_
          exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_x,
          ← intervalIntegral.integral_of_le (by linarith [div_pos hH hc])]
        rw [intervalIntegral.integral_comp_sub_right (f := g) z]
        have hlo : z - H / c - z = -(H / c) := by ring
        have hhi : z + H / c - z = H / c := by ring
        rw [hlo, hhi]
      have hscale : ∫ u in (-(H / c))..(H / c), g u =
          ((c⁻¹ : ℝ) : ℂ) *
            ∫ s : ℝ, (bsplineWindow n m' s : ℂ) *
              Complex.exp (-Complex.I * ((ω / c : ℝ) : ℂ) * (s : ℂ)) := by
        have hg_rew : g = fun u : ℝ ↦
            (bsplineWindow n m' (c * u) : ℂ) *
              Complex.exp (-Complex.I * ((ω / c : ℝ) : ℂ) * ((c * u : ℝ) : ℂ)) := by
          funext u; simp only [g]; congr 2; push_cast; field_simp [hc.ne']
        rw [hg_rew, intervalIntegral.integral_comp_mul_left (f := fun s : ℝ ↦
            (bsplineWindow n m' s : ℂ) *
              Complex.exp (-Complex.I * ((ω / c : ℝ) : ℂ) * (s : ℂ))) hc.ne']
        have hlo : c * -(H / c) = -H := by field_simp [hc.ne']
        have hhi : c * (H / c) = H := by field_simp [hc.ne']
        rw [hlo, hhi, Complex.real_smul, intervalIntegral.integral_of_le (by linarith)]
        congr 1
        refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
        have hs_ge : H ≤ |s| := by
          by_contra hlt; push Not at hlt
          exact hs ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
        rw [bsplineWindow_eq_zero_of_abs_ge n m' (by omega) hs_ge, Complex.ofReal_zero, zero_mul]
      rw [hfac, MeasureTheory.integral_const_mul, hshift_int.trans hscale]
      ring
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner)]
    rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_mul_const]
    have hIH := bsplineWindow_fourierIntegral n m' (by omega) (ω / c)
    rw [hIH]
    have h1_scale :
        (∫ z : ℝ, (bsplineWindow n 1 ((M : ℝ) * z) : ℂ) *
          Complex.exp (-Complex.I * (ω : ℂ) * (z : ℂ))) =
        (((M : ℝ)⁻¹ : ℝ) : ℂ) *
          ((((2 : ℝ) ^ n) ^ 1 / ((1 : ℝ) * ((1 : ℕ).factorial : ℝ)) *
            (Real.sinc (((2 : ℝ) ^ n / 2) * (ω / (M : ℝ)) / (1 : ℝ))) ^ 1 : ℝ) : ℂ) := by
      have h1 := bsplineWindow_fourierIntegral n 1 le_rfl (ω / (M : ℝ))
      simp only [Nat.cast_one] at h1
      rw [← h1]
      have hrew : (fun z : ℝ ↦ (bsplineWindow n 1 ((M : ℝ) * z) : ℂ) *
            Complex.exp (-Complex.I * (ω : ℂ) * (z : ℂ))) =
          fun z : ℝ ↦ (bsplineWindow n 1 ((M : ℝ) * z) : ℂ) *
            Complex.exp (-Complex.I * ((ω / (M : ℝ) : ℝ) : ℂ) * (((M : ℝ) * z : ℝ) : ℂ)) := by
        funext z; congr 2; push_cast
        have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hMc]
      rw [hrew, MeasureTheory.Measure.integral_comp_mul_left
        (fun t : ℝ ↦ (bsplineWindow n 1 t : ℂ) *
          Complex.exp (-Complex.I * ((ω / (M : ℝ) : ℝ) : ℂ) * (t : ℂ))) (M : ℝ)]
      rw [abs_of_pos (inv_pos.mpr hMpos), Complex.real_smul]
    rw [h1_scale]
    have harg : ((2 : ℝ) ^ n / 2) * (ω / c) / (m' : ℝ) = ((2 : ℝ) ^ n / 2) * ω / (M : ℝ) := by
      simp only [c]; field_simp [hMpos.ne', hm'pos.ne']
    have harg1 : ((2 : ℝ) ^ n / 2) * (ω / (M : ℝ)) / (1 : ℝ) = ((2 : ℝ) ^ n / 2) * ω / (M : ℝ) := by
      ring
    rw [harg, harg1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have hMfac : (M.factorial : ℝ) = (M : ℝ) * (m'.factorial : ℝ) := by
      simp only [M, m', Nat.factorial_succ]; push_cast; ring
    have hpowM : ((2 : ℝ) ^ n) ^ M = (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ m' := by
      simp only [M, m', pow_succ']
    have hsincM : (Real.sinc (((2 : ℝ) ^ n / 2) * ω / (M : ℝ))) ^ M =
        Real.sinc (((2 : ℝ) ^ n / 2) * ω / (M : ℝ)) *
          (Real.sinc (((2 : ℝ) ^ n / 2) * ω / (M : ℝ))) ^ m' := by
      simp only [M, m', pow_succ']
    have hm'fac_ne : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hMfac, hpowM, hsincM]
    simp only [c, pow_one, Nat.factorial_one, Nat.cast_one, mul_one, div_one]
    field_simp [hMpos.ne', hm'pos.ne', hm'fac_ne]

/-- **Equation (21) & Equation (23)** evaluated at DFT frequencies `ω = 2π k / 2^n`:
the Fourier transform of `bsplineWindow n m` is proportional to `sinc(k π / m)^m`. -/
public theorem bsplineWindow_fourier_at_dft (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (k : ℝ) :
    ∫ x : ℝ, (bsplineWindow n m x : ℂ) *
        Complex.exp (-Complex.I * ((2 * Real.pi * k / (2 : ℝ) ^ n : ℝ) : ℂ) * (x : ℂ)) =
      ((((2 : ℝ) ^ n) ^ m / ((m : ℝ) * (m.factorial : ℝ)) *
        (Real.sinc (k * Real.pi / (m : ℝ))) ^ m : ℝ) : ℂ) := by
  have h := bsplineWindow_fourierIntegral n m hm (2 * Real.pi * k / (2 : ℝ) ^ n)
  have harg : ((2 : ℝ) ^ n / 2) * (2 * Real.pi * k / (2 : ℝ) ^ n) / (m : ℝ) =
      k * Real.pi / (m : ℝ) := by
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n]
  rwa [harg] at h

/-- Exact algebraic prefactor verification for **Equation (20)** (line 657):
dividing the exact closed-form prefactor `m^{m-1} / (m-1)!` by the Parseval Gaussian norm
`((2^n)^m / (m * m! * √(2^n))) * (3m / π)^{1/4}` yields exactly
`m^{m+1} / 2^{n(m - 1/2)} * (π / (3m))^{1/4}`. -/
public theorem bsplineEq20_prefactor_eq (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) /
      ((((2 : ℝ) ^ n) ^ m / ((m : ℝ) * (m.factorial : ℝ) * Real.sqrt ((2 : ℝ) ^ n))) *
        (3 * (m : ℝ) / Real.pi) ^ (1 / 4 : ℝ)) =
    ((m : ℝ) ^ (m + 1) / (2 : ℝ) ^ ((n : ℝ) * ((m : ℝ) - 1 / 2))) *
      (Real.pi / (3 * (m : ℝ))) ^ (1 / 4 : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2npos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfac : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.factorial_succ]
  have hfac_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow2 : (2 : ℝ) ^ ((n : ℝ) * ((m : ℝ) - 1 / 2)) =
      ((2 : ℝ) ^ n) ^ m / Real.sqrt ((2 : ℝ) ^ n) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ n) m,
      ← Real.rpow_sub h2npos, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num)]
  have hpow_inv : ((3 * (m : ℝ) / Real.pi) ^ (1 / 4 : ℝ))⁻¹ =
      (Real.pi / (3 * (m : ℝ))) ^ (1 / 4 : ℝ) := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hm_pow : (m : ℝ) ^ (m - 1) * (m : ℝ) * (m : ℝ) = (m : ℝ) ^ (m + 1) := by
    have h1 : m - 1 + 1 = m := by omega
    calc (m : ℝ) ^ (m - 1) * (m : ℝ) * (m : ℝ)
        = (m : ℝ) ^ (m - 1 + 1) * (m : ℝ) := by rw [pow_succ]
      _ = (m : ℝ) ^ m * (m : ℝ) := by rw [h1]
      _ = (m : ℝ) ^ (m + 1) := by rw [pow_succ]
  rw [hpow2, hfac, div_mul_eq_div_div, div_eq_mul_inv _ ((3 * (m : ℝ) / Real.pi) ^ (1 / 4 : ℝ)),
    hpow_inv]
  congr 1
  have hsqrt_ne : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := (Real.sqrt_pos.mpr h2npos).ne'
  have h2nm_ne : ((2 : ℝ) ^ n) ^ m ≠ 0 := by positivity
  rw [← hm_pow]
  field_simp [hmpos.ne', hfac_ne, hsqrt_ne, h2nm_ne]

/-! ### B-Spline State Preparation Toffoli Cost (Line 655 & Table 1 Row 3) -/

/-- Total Toffoli cost for preparing the `m`-th B-spline window on `n` qubits with `b` rotation
precision bits and `A` amplitude-amplification rounds, using the equal-segment block encoding
improvement (`equalSegmentBlockEncodingToffoliCost n = n + 1`, Section 3.2 line 655 &
Section 4.1 line 737). -/
public def bsplinePrepToffoliCost (n m b A : ℕ) : ℕ :=
  (2 * A + 1) *
    (2 * (m - 1) * (equalSegmentBlockEncodingToffoliCost n + m + 2 * b + n) + m + 2 * b + 3 * n)

/-- **Section 3.2 Toffoli scaling** (line 655):
when `A ≤ C_A * m^{1/4}` (`m ≥ 1`, `n ≥ 1`, `b ≥ 1`), the Toffoli cost satisfies
`bsplinePrepToffoliCost n m b A ≤ (2 * C_A + 1) * 18 * m^{5/4} * max(n, max(m, b))`. -/
public theorem bspline_toffoli_cost_bound {n m b A : ℕ} {C_A : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hb : 1 ≤ b) (hCA : 0 ≤ C_A) (hA : (A : ℝ) ≤ C_A * (m : ℝ) ^ (1 / 4 : ℝ)) :
    (bsplinePrepToffoliCost n m b A : ℝ) ≤
      (2 * C_A + 1) * 18 * (m : ℝ) ^ (5 / 4 : ℝ) * max (n : ℝ) (max (m : ℝ) (b : ℝ)) := by
  set M : ℝ := max (n : ℝ) (max (m : ℝ) (b : ℝ))
  have hnM : (n : ℝ) ≤ M := le_max_left _ _
  have hmM : (m : ℝ) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hbM : (b : ℝ) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1M : (1 : ℝ) ≤ M := le_trans (by exact_mod_cast hn) hnM
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm14_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow hm_ge1 (by norm_num)
  have h2A1 : (2 * (A : ℝ) + 1) ≤ (2 * C_A + 1) * (m : ℝ) ^ (1 / 4 : ℝ) := by
    nlinarith
  have hinner :
      (2 * ((m - 1 : ℕ) : ℝ) *
          ((equalSegmentBlockEncodingToffoliCost n : ℝ) + (m : ℝ) + 2 * (b : ℝ) + (n : ℝ)) +
        (m : ℝ) + 2 * (b : ℝ) + 3 * (n : ℝ)) ≤ 18 * (m : ℝ) * M := by
    have hbe : (equalSegmentBlockEncodingToffoliCost n : ℝ) = (n : ℝ) + 1 := by
      rw [equalSegmentBlockEncodingToffoliCost_eq]; push_cast; rfl
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hsum1 : (equalSegmentBlockEncodingToffoliCost n : ℝ) + (m : ℝ) + 2 * (b : ℝ) + (n : ℝ) ≤
        6 * M := by rw [hbe]; linarith
    have hsum2 : (m : ℝ) + 2 * (b : ℝ) + 3 * (n : ℝ) ≤ 6 * M := by linarith
    have h1 : 2 * ((m - 1 : ℕ) : ℝ) *
        ((equalSegmentBlockEncodingToffoliCost n : ℝ) + (m : ℝ) + 2 * (b : ℝ) + (n : ℝ)) ≤
        12 * (m : ℝ) * M := by
      calc 2 * ((m - 1 : ℕ) : ℝ) *
            ((equalSegmentBlockEncodingToffoliCost n : ℝ) + (m : ℝ) + 2 * (b : ℝ) + (n : ℝ))
          ≤ 2 * (m : ℝ) * (6 * M) := by gcongr
        _ = 12 * (m : ℝ) * M := by ring
    nlinarith
  have hpow : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) = (m : ℝ) ^ (5 / 4 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
    rw [← Real.rpow_add (by positivity)]
    norm_num
  unfold bsplinePrepToffoliCost
  push_cast
  calc (2 * (A : ℝ) + 1) *
        (2 * ((m - 1 : ℕ) : ℝ) *
            ((equalSegmentBlockEncodingToffoliCost n : ℝ) + (m : ℝ) + 2 * (b : ℝ) + (n : ℝ)) +
          (m : ℝ) + 2 * (b : ℝ) + 3 * (n : ℝ))
      ≤ ((2 * C_A + 1) * (m : ℝ) ^ (1 / 4 : ℝ)) * (18 * (m : ℝ) * M) := by
        refine mul_le_mul h2A1 hinner (by positivity) (by positivity)
    _ = (2 * C_A + 1) * 18 * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ)) * M := by ring
    _ = (2 * C_A + 1) * 18 * (m : ℝ) ^ (5 / 4 : ℝ) * M := by rw [hpow]

/-- **Table 1 Row 3 Toffoli scaling** (line 703):
in the standard regime `m ≤ n`, `max(n, m, b) = max(n, b)`, so the Toffoli cost scales as
`O(m^{5/4} * max(n, b))`. -/
public theorem bspline_toffoli_cost_table1 {n m b A : ℕ} {C_A : ℝ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hb : 1 ≤ b) (hmn : m ≤ n) (hCA : 0 ≤ C_A) (hA : (A : ℝ) ≤ C_A * (m : ℝ) ^ (1 / 4 : ℝ)) :
    (bsplinePrepToffoliCost n m b A : ℝ) ≤
      (2 * C_A + 1) * 18 * (m : ℝ) ^ (5 / 4 : ℝ) * max (n : ℝ) (b : ℝ) := by
  have h := bspline_toffoli_cost_bound hn hm hb hCA hA
  have hmax : max (n : ℝ) (max (m : ℝ) (b : ℝ)) = max (n : ℝ) (b : ℝ) := by
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    rw [← max_assoc, max_eq_left hmn']
  rwa [hmax] at h

end Papers.arxiv_2409_07332
