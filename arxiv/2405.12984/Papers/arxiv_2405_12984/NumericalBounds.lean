module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rzadkowski, "Approximation of the
   Gompertz function with a multilogistic function", arXiv:2405.12984,
   https://arxiv.org/abs/2405.12984. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Rat.Interval
public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2405_12984.GrowthCurves

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Verified Outward-Rounded Enclosures and Finite-Sample Bounds

Computable outward-rounded `ScaledInterval` evaluators for the exponential function, sigmoid
function, Gompertz curve, and three-wave multilogistic approximations, together with kernel-verified
finite-sample bounds on `Fin 202` and grid bounds over `[0, 100]` for the numerical example in
Section 3 of Grzegorz Rządkowski, "Approximation of the Gompertz function with a multilogistic
function" (`arXiv:2405.12984`).

## Main declarations

* `Papers.arxiv_2405_12984.exampleGompertz`,
  `Papers.arxiv_2405_12984.initialMultilogistic`,
  `Papers.arxiv_2405_12984.optimizedMultilogistic`.
* `Papers.arxiv_2405_12984.expScale`,
  `Papers.arxiv_2405_12984.scaledExpSmall`,
  `Papers.arxiv_2405_12984.mem_scaledExpSmall`,
  `Papers.arxiv_2405_12984.scaledExpPow64`,
  `Papers.arxiv_2405_12984.mem_scaledExpPow64`,
  `Papers.arxiv_2405_12984.scaledExp?`,
  `Papers.arxiv_2405_12984.mem_scaledExp?`,
  `Papers.arxiv_2405_12984.scaledExp`,
  `Papers.arxiv_2405_12984.mem_scaledExp`,
  `Papers.arxiv_2405_12984.scaledSigmoid?`,
  `Papers.arxiv_2405_12984.mem_scaledSigmoid?`,
  `Papers.arxiv_2405_12984.scaledSigmoid`,
  `Papers.arxiv_2405_12984.scaledExampleGompertz?`,
  `Papers.arxiv_2405_12984.scaledExampleGompertz`,
  `Papers.arxiv_2405_12984.scaledInitialMultilogistic?`,
  `Papers.arxiv_2405_12984.scaledInitialMultilogistic`,
  `Papers.arxiv_2405_12984.scaledOptimizedMultilogistic?`,
  `Papers.arxiv_2405_12984.scaledOptimizedMultilogistic`.
* `Papers.arxiv_2405_12984.exampleGompertz_initialMultilogistic_maxAbsError_bounds`,
  `Papers.arxiv_2405_12984.exampleGompertz_optimizedMultilogistic_maxAbsError_bounds`,
  `Papers.arxiv_2405_12984.exampleGompertz_sum_bounds`,
  `Papers.arxiv_2405_12984.exampleGompertz_sumSq_bounds`,
  `Papers.arxiv_2405_12984.initialMultilogistic_sum_bounds`,
  `Papers.arxiv_2405_12984.initialMultilogistic_sumSq_bounds`,
  `Papers.arxiv_2405_12984.exampleGompertz_initialMultilogistic_dot_bounds`,
  `Papers.arxiv_2405_12984.exampleGompertz_initialMultilogistic_sumSq_bounds`,
  `Papers.arxiv_2405_12984.optimizedMultilogistic_sum_bounds`,
  `Papers.arxiv_2405_12984.optimizedMultilogistic_sumSq_bounds`,
  `Papers.arxiv_2405_12984.exampleGompertz_optimizedMultilogistic_dot_bounds`,
  `Papers.arxiv_2405_12984.exampleGompertz_optimizedMultilogistic_sumSq_bounds`.
* `Papers.arxiv_2405_12984.gridPts`, `Papers.arxiv_2405_12984.gridSegs`,
  `Papers.arxiv_2405_12984.gridSegs_coversIcc`,
  `Papers.arxiv_2405_12984.gridSegs_quad_bound`.

## Source correspondence

From `gomp_logist_arx.tex`, Section 3 (Applications):
* Eq. (4a): `exampleGompertz`.
* Initial three-wave wavelet fit: `initialMultilogistic`,
  `exampleGompertz_initialMultilogistic_maxAbsError_bounds`,
  `exampleGompertz_initialMultilogistic_sumSq_bounds`.
* Eq. (4b) and continuous error bounds: `optimizedMultilogistic`,
  `exampleGompertz_optimizedMultilogistic_maxAbsError_bounds`,
  `exampleGompertz_optimizedMultilogistic_sumSq_bounds`, `gridPts`, `gridSegs`,
  `gridSegs_coversIcc`, `gridSegs_quad_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_12984

/-! ### Growth curve instances -/

/-- The benchmark Gompertz growth curve $x(t) = 100000 \exp(-\exp(-(t - 50) / 10))$. -/
noncomputable def exampleGompertz (t : ℝ) : ℝ :=
  gompertzFun 100000 (1 / 10) 50 t

/-- Function-level unfolding identity for `exampleGompertz`. -/
theorem exampleGompertz_def :
    exampleGompertz = fun t ↦ gompertzFun 100000 (1 / 10) 50 t := rfl

/-- Pointwise evaluation identity for `exampleGompertz`. -/
@[simp, grind =]
theorem exampleGompertz_apply (t : ℝ) :
    exampleGompertz t = gompertzFun 100000 (1 / 10) 50 t := rfl

/-- The initial three-wave multilogistic approximation produced by wavelet parameter
estimation. -/
noncomputable def initialMultilogistic (t : ℝ) : ℝ :=
  logisticFun 87959 (1000 / 6115) 50 t - logisticFun 10910 (1000 / 4028) 34 t +
    logisticFun 21698 (100 / 674) 66 t

/-- Function-level unfolding identity for `initialMultilogistic`. -/
theorem initialMultilogistic_def :
    initialMultilogistic = fun t ↦
      logisticFun 87959 (1000 / 6115) 50 t - logisticFun 10910 (1000 / 4028) 34 t +
        logisticFun 21698 (100 / 674) 66 t := rfl

/-- Pointwise evaluation identity for `initialMultilogistic`. -/
@[simp, grind =]
theorem initialMultilogistic_apply (t : ℝ) :
    initialMultilogistic t =
      logisticFun 87959 (1000 / 6115) 50 t - logisticFun 10910 (1000 / 4028) 34 t +
        logisticFun 21698 (100 / 674) 66 t := rfl

/-- Sum-of-waves form of `initialMultilogistic` using a negative saturation level on the
inhibitory second wave. -/
theorem initialMultilogistic_eq_add_neg (t : ℝ) :
    initialMultilogistic t =
      logisticFun 87959 (1000 / 6115) 50 t + logisticFun (-10910) (1000 / 4028) 34 t +
        logisticFun 21698 (100 / 674) 66 t := by
  simp only [initialMultilogistic_apply, logisticFun_apply]
  ring

/-- The optimized three-wave multilogistic approximation minimizing the maximum absolute
error. -/
noncomputable def optimizedMultilogistic (t : ℝ) : ℝ :=
  logisticFun 88057 (100 / 617) 50 t - logisticFun 10919 (100 / 512) (3355 / 100) t +
    logisticFun 22846 (100 / 877) (6717 / 100) t

/-- Function-level unfolding identity for `optimizedMultilogistic`. -/
theorem optimizedMultilogistic_def :
    optimizedMultilogistic = fun t ↦
      logisticFun 88057 (100 / 617) 50 t - logisticFun 10919 (100 / 512) (3355 / 100) t +
        logisticFun 22846 (100 / 877) (6717 / 100) t := rfl

/-- Pointwise evaluation identity for `optimizedMultilogistic`. -/
@[simp, grind =]
theorem optimizedMultilogistic_apply (t : ℝ) :
    optimizedMultilogistic t =
      logisticFun 88057 (100 / 617) 50 t - logisticFun 10919 (100 / 512) (3355 / 100) t +
        logisticFun 22846 (100 / 877) (6717 / 100) t := rfl

/-- Sum-of-waves form of `optimizedMultilogistic` using a negative saturation level on the
inhibitory second wave. -/
theorem optimizedMultilogistic_eq_add_neg (t : ℝ) :
    optimizedMultilogistic t =
      logisticFun 88057 (100 / 617) 50 t + logisticFun (-10919) (100 / 512) (3355 / 100) t +
        logisticFun 22846 (100 / 877) (6717 / 100) t := by
  simp only [optimizedMultilogistic_apply, logisticFun_apply]
  ring

/-! ### Outward-rounded `ScaledInterval` exponential and sigmoid evaluators -/

/-- Default fixed-point scale `10 ^ 12` providing sub-millisecond relative precision across
exponentiations and 202-point sample sums. -/
def expScale : ℕ := 10 ^ 12

/-- Positivity of `expScale`. -/
theorem expScale_pos : 0 < expScale := by decide

/-- Helper Horner loop for outward-rounded exponential Taylor evaluation when `0 ≤ z`. -/
def expTaylorPos (S : ℕ) (z : ℤ) (den : ℕ) : ℕ → ℤ → ℤ → ScaledInterval
  | 0, lo, hi => ⟨lo, hi⟩
  | k + 1, lo, hi =>
    let d := den * (k + 1)
    expTaylorPos S z den k
      ((S : ℤ) + ScaledInterval.floorDiv (lo * z) d)
      ((S : ℤ) + ScaledInterval.ceilDiv (hi * z) d)

/-- Helper Horner loop for outward-rounded exponential Taylor evaluation when `z ≤ 0`. -/
def expTaylorNeg (S : ℕ) (z : ℤ) (den : ℕ) : ℕ → ℤ → ℤ → ScaledInterval
  | 0, lo, hi => ⟨lo, hi⟩
  | k + 1, lo, hi =>
    let d := den * (k + 1)
    expTaylorNeg S z den k
      ((S : ℤ) + ScaledInterval.floorDiv (hi * z) d)
      ((S : ℤ) + ScaledInterval.ceilDiv (lo * z) d)

private noncomputable def expHornerReal (q : ℝ) : ℕ → ℝ → ℝ
  | 0, acc => acc
  | k + 1, acc => expHornerReal q k (1 + acc * q / ((k + 1 : ℕ) : ℝ))

private lemma expHornerReal_eq (q : ℝ) :
    ∀ (k : ℕ) (acc : ℝ),
      expHornerReal q k acc =
        (∑ m ∈ Finset.range k, q ^ m / (m.factorial : ℝ)) +
          acc * (q ^ k / (k.factorial : ℝ))
  | 0, acc => by simp [expHornerReal]
  | k + 1, acc => by
    rw [expHornerReal, expHornerReal_eq q k (1 + acc * q / ((k + 1 : ℕ) : ℝ)),
      Finset.sum_range_succ, Nat.factorial_succ, pow_succ]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast
    field_simp
    ring

private lemma mem_stepPos {S : ℕ} {z : ℤ} {den d : ℕ} {lo hi : ℤ} {x : ℝ}
    (hS : 0 < S) (hden : 0 < den) (hd : 0 < d) (hz : 0 ≤ z)
    (hx : (ScaledInterval.mk lo hi).mem S x) :
    (ScaledInterval.mk
      ((S : ℤ) + ScaledInterval.floorDiv (lo * z) (den * d))
      ((S : ℤ) + ScaledInterval.ceilDiv (hi * z) (den * d))).mem S
      (1 + x * ((z : ℝ) / den) / d) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hden' : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdd : 0 < den * d := Nat.mul_pos hden hd
  have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
  have hq : 0 ≤ (z : ℝ) / den / d := div_nonneg (div_nonneg hz' hden'.le) hd'.le
  have hlo := ScaledInterval.floorDiv_le_div (a := lo * z) hdd
  have hhi := ScaledInterval.div_le_ceilDiv (a := hi * z) hdd
  have hlo1 : (((S : ℤ) + ScaledInterval.floorDiv (lo * z) (den * d) : ℤ) : ℝ) / S ≤
      1 + ((lo : ℝ) / S) * ((z : ℝ) / den) / d := by
    have hdiv := div_le_div_of_nonneg_right hlo hS'.le
    push_cast
    rw [add_div, div_self hS'.ne']
    refine add_le_add_right ?_ 1
    calc
      (ScaledInterval.floorDiv (lo * z) (den * d) : ℝ) / S
          ≤ (((lo * z : ℤ) : ℝ) / ((den * d : ℕ) : ℝ)) / S := hdiv
      _ = ((lo : ℝ) / S) * ((z : ℝ) / den) / d := by
        push_cast; field_simp
  have hhi1 : 1 + ((hi : ℝ) / S) * ((z : ℝ) / den) / d ≤
      (((S : ℤ) + ScaledInterval.ceilDiv (hi * z) (den * d) : ℤ) : ℝ) / S := by
    have hdiv := div_le_div_of_nonneg_right hhi hS'.le
    push_cast
    rw [add_div, div_self hS'.ne']
    refine add_le_add_right ?_ 1
    calc
      ((hi : ℝ) / S) * ((z : ℝ) / den) / d
          = (((hi * z : ℤ) : ℝ) / ((den * d : ℕ) : ℝ)) / S := by
        push_cast; field_simp
      _ ≤ (ScaledInterval.ceilDiv (hi * z) (den * d) : ℝ) / S := hdiv
  rw [ScaledInterval.mem_mk] at hx ⊢
  have hmul1 : ((lo : ℝ) / S) * ((z : ℝ) / den) / d ≤ x * ((z : ℝ) / den) / d := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hx.1 hq
  have hmul2 : x * ((z : ℝ) / den) / d ≤ ((hi : ℝ) / S) * ((z : ℝ) / den) / d := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hx.2 hq
  exact ⟨le_trans hlo1 (add_le_add_right hmul1 1), le_trans (add_le_add_right hmul2 1) hhi1⟩

private lemma mem_stepNeg {S : ℕ} {z : ℤ} {den d : ℕ} {lo hi : ℤ} {x : ℝ}
    (hS : 0 < S) (hden : 0 < den) (hd : 0 < d) (hz : z ≤ 0)
    (hx : (ScaledInterval.mk lo hi).mem S x) :
    (ScaledInterval.mk
      ((S : ℤ) + ScaledInterval.floorDiv (hi * z) (den * d))
      ((S : ℤ) + ScaledInterval.ceilDiv (lo * z) (den * d))).mem S
      (1 + x * ((z : ℝ) / den) / d) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hden' : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdd : 0 < den * d := Nat.mul_pos hden hd
  have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast hz
  have hq : (z : ℝ) / den / d ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hz' hden'.le) hd'.le
  have hlo := ScaledInterval.floorDiv_le_div (a := hi * z) hdd
  have hhi := ScaledInterval.div_le_ceilDiv (a := lo * z) hdd
  have hlo1 : (((S : ℤ) + ScaledInterval.floorDiv (hi * z) (den * d) : ℤ) : ℝ) / S ≤
      1 + ((hi : ℝ) / S) * ((z : ℝ) / den) / d := by
    have hdiv := div_le_div_of_nonneg_right hlo hS'.le
    push_cast
    rw [add_div, div_self hS'.ne']
    refine add_le_add_right ?_ 1
    calc
      (ScaledInterval.floorDiv (hi * z) (den * d) : ℝ) / S
          ≤ (((hi * z : ℤ) : ℝ) / ((den * d : ℕ) : ℝ)) / S := hdiv
      _ = ((hi : ℝ) / S) * ((z : ℝ) / den) / d := by
        push_cast; field_simp
  have hhi1 : 1 + ((lo : ℝ) / S) * ((z : ℝ) / den) / d ≤
      (((S : ℤ) + ScaledInterval.ceilDiv (lo * z) (den * d) : ℤ) : ℝ) / S := by
    have hdiv := div_le_div_of_nonneg_right hhi hS'.le
    push_cast
    rw [add_div, div_self hS'.ne']
    refine add_le_add_right ?_ 1
    calc
      ((lo : ℝ) / S) * ((z : ℝ) / den) / d
          = (((lo * z : ℤ) : ℝ) / ((den * d : ℕ) : ℝ)) / S := by
        push_cast; field_simp
      _ ≤ (ScaledInterval.ceilDiv (lo * z) (den * d) : ℝ) / S := hdiv
  rw [ScaledInterval.mem_mk] at hx ⊢
  have hmul1 : ((hi : ℝ) / S) * ((z : ℝ) / den) / d ≤ x * ((z : ℝ) / den) / d := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonpos_right hx.2 hq
  have hmul2 : x * ((z : ℝ) / den) / d ≤ ((lo : ℝ) / S) * ((z : ℝ) / den) / d := by
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonpos_right hx.1 hq
  exact ⟨le_trans hlo1 (add_le_add_right hmul1 1), le_trans (add_le_add_right hmul2 1) hhi1⟩

private lemma mem_expTaylorPos {S : ℕ} {z : ℤ} {den : ℕ}
    (hS : 0 < S) (hden : 0 < den) (hz : 0 ≤ z) :
    ∀ (k : ℕ) (lo hi : ℤ) (x : ℝ),
      (ScaledInterval.mk lo hi).mem S x →
      (expTaylorPos S z den k lo hi).mem S (expHornerReal ((z : ℝ) / den) k x)
  | 0, _, _, _, hx => hx
  | k + 1, _, _, _, hx =>
    mem_expTaylorPos hS hden hz k _ _ _ (mem_stepPos hS hden (Nat.succ_pos k) hz hx)

private lemma mem_expTaylorNeg {S : ℕ} {z : ℤ} {den : ℕ}
    (hS : 0 < S) (hden : 0 < den) (hz : z ≤ 0) :
    ∀ (k : ℕ) (lo hi : ℤ) (x : ℝ),
      (ScaledInterval.mk lo hi).mem S x →
      (expTaylorNeg S z den k lo hi).mem S (expHornerReal ((z : ℝ) / den) k x)
  | 0, _, _, _, hx => hx
  | k + 1, _, _, _, hx =>
    mem_expTaylorNeg hS hden hz k _ _ _ (mem_stepNeg hS hden (Nat.succ_pos k) hz hx)

private lemma factorial_14_mul_14 : Nat.factorial 14 * 14 = 1220496076800 := by decide

/-- Outward-rounded 14-term Taylor enclosure of `exp (num / den)` for `|num / den| ≤ 1`. -/
def scaledExpSmallFrac (S : ℕ) (num : ℤ) (den : ℕ) : ScaledInterval :=
  let acc :=
    if 0 ≤ num then expTaylorPos S num den 13 (S : ℤ) (S : ℤ)
    else expTaylorNeg S num den 13 (S : ℤ) (S : ℤ)
  let rem := ScaledInterval.ceilDiv (15 * (S : ℤ)) 1220496076800
  ⟨acc.lo - rem, acc.hi + rem⟩

/-- Soundness of `scaledExpSmallFrac` for `0 < S`, `0 < den`, and `|(num : ℝ) / den| ≤ 1`. -/
theorem mem_scaledExpSmallFrac {S : ℕ} {num : ℤ} {den : ℕ}
    (hS : 0 < S) (hden : 0 < den) (hq : |(num : ℝ) / den| ≤ 1) :
    (scaledExpSmallFrac S num den).mem S (Real.exp ((num : ℝ) / den)) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  let q : ℝ := (num : ℝ) / den
  have h1 : (ScaledInterval.mk (S : ℤ) (S : ℤ)).mem S 1 := by
    have h := ScaledInterval.mem_ofInt hS 1
    rw [ScaledInterval.mem_def, ScaledInterval.ofInt_lo, ScaledInterval.ofInt_hi, one_mul,
      Int.cast_one, ← ScaledInterval.mem_mk] at h
    exact h
  have hacc :
      (if 0 ≤ num then expTaylorPos S num den 13 (S : ℤ) (S : ℤ)
        else expTaylorNeg S num den 13 (S : ℤ) (S : ℤ)).mem S
        (∑ m ∈ Finset.range 14, q ^ m / (m.factorial : ℝ)) := by
    have hhorner : expHornerReal q 13 1 = ∑ m ∈ Finset.range 14, q ^ m / (m.factorial : ℝ) := by
      rw [expHornerReal_eq, one_mul, ← Finset.sum_range_succ (n := 13)]
    rw [← hhorner]
    split_ifs with hnum
    · exact mem_expTaylorPos hS hden hnum 13 (S : ℤ) (S : ℤ) 1 h1
    · exact mem_expTaylorNeg hS hden (le_of_not_ge hnum) 13 (S : ℤ) (S : ℤ) 1 h1
  have hbound := Real.exp_bound (x := q) hq (by decide : 0 < 14)
  have hq14 : |q| ^ 14 ≤ 1 := pow_le_one₀ (abs_nonneg q) hq
  have hden_fac : (0 : ℝ) ≤ ((Nat.succ 14 : ℕ) : ℝ) / ((Nat.factorial 14 : ℝ) * 14) := by
    positivity
  have hrem_le : |q| ^ 14 * (((Nat.succ 14 : ℕ) : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) ≤
      (ScaledInterval.ceilDiv (15 * (S : ℤ)) 1220496076800 : ℝ) / S := by
    have hceil := ScaledInterval.div_le_ceilDiv (a := 15 * (S : ℤ))
      (b := 1220496076800) (by decide : 0 < 1220496076800)
    have hfac : ((Nat.factorial 14 : ℝ) * 14) = (1220496076800 : ℝ) := by
      exact_mod_cast factorial_14_mul_14
    calc
      |q| ^ 14 * (((Nat.succ 14 : ℕ) : ℝ) / ((Nat.factorial 14 : ℝ) * 14))
          ≤ 1 * (((Nat.succ 14 : ℕ) : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) :=
        mul_le_mul_of_nonneg_right hq14 hden_fac
      _ = (((15 * (S : ℤ) : ℤ) : ℝ) / (1220496076800 : ℕ)) / S := by
        rw [one_mul, hfac]; push_cast; field_simp
      _ ≤ (ScaledInterval.ceilDiv (15 * (S : ℤ)) 1220496076800 : ℝ) / S :=
        div_le_div_of_nonneg_right hceil hS'.le
  have habs := abs_sub_le_iff.mp (le_trans hbound hrem_le)
  rw [ScaledInterval.mem_mk] at hacc
  dsimp only [scaledExpSmallFrac]
  rw [ScaledInterval.mem_mk, Int.cast_sub, Int.cast_add, sub_div, add_div]
  exact ⟨by linarith [hacc.1, habs.2], by linarith [hacc.2, habs.1]⟩

/-- Outward-rounded 14-term Taylor enclosure of `Real.exp (q : ℝ)` for rational `|q| ≤ 1`. -/
def scaledExpSmall (S : ℕ) (q : ℚ) : ScaledInterval :=
  scaledExpSmallFrac S q.num q.den

/-- Soundness of `scaledExpSmall` for `0 < S` and `|(q : ℝ)| ≤ 1`. -/
theorem mem_scaledExpSmall {S : ℕ} {q : ℚ} (hS : 0 < S) (hq : |(q : ℝ)| ≤ 1) :
    (scaledExpSmall S q).mem S (Real.exp (q : ℝ)) := by
  have hq' : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
  rw [hq'] at hq ⊢
  exact mem_scaledExpSmallFrac hS q.pos hq

/-- Kernel-friendly nonnegative squaring step on `ScaledInterval` endpoints. -/
def sqStrict (S : ℕ) (lo hi : ℤ) : ScaledInterval :=
  match lo, hi with
  | Int.ofNat a, Int.ofNat b =>
    if a ≤ b then
      ⟨ScaledInterval.floorDiv (Int.ofNat (a * a)) S,
       ScaledInterval.ceilDiv (Int.ofNat (b * b)) S⟩
    else
      ⟨ScaledInterval.floorDiv (Int.ofNat (b * b)) S,
       ScaledInterval.ceilDiv (Int.ofNat (a * a)) S⟩
  | _, _ => (ScaledInterval.mk lo hi).sq S

private lemma mem_sqStrict {S : ℕ} {lo hi : ℤ} {x : ℝ}
    (hS : 0 < S) (hx : (ScaledInterval.mk lo hi).mem S x) :
    (sqStrict S lo hi).mem S (x ^ 2) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  cases lo with
  | ofNat a =>
    cases hi with
    | ofNat b =>
      dsimp only [sqStrict]
      rw [ScaledInterval.mem_mk] at hx
      by_cases hab : a ≤ b
      · simp only [hab, ↓reduceIte]
        have ha0 : (0 : ℝ) ≤ (a : ℝ) / S := div_nonneg (Nat.cast_nonneg a) hS'.le
        have hsq1 : ((a : ℝ) / S) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ha0 hx.1 2
        have hsq2 : x ^ 2 ≤ ((b : ℝ) / S) ^ 2 :=
          pow_le_pow_left₀ (le_trans ha0 hx.1) hx.2 2
        have hlo := div_le_div_of_nonneg_right
          (ScaledInterval.floorDiv_le_div (a := Int.ofNat (a * a)) hS) hS'.le
        have hhi := div_le_div_of_nonneg_right
          (ScaledInterval.div_le_ceilDiv (a := Int.ofNat (b * b)) hS) hS'.le
        rw [ScaledInterval.mem_mk]
        refine ⟨le_trans (le_trans hlo ?_) hsq1, le_trans hsq2 (le_trans ?_ hhi)⟩
        · have hcast : ((Int.ofNat (a * a) : ℤ) : ℝ) = (a : ℝ) * a := by
            rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
          rw [hcast, div_pow, div_div, _root_.sq (S : ℝ), _root_.sq (a : ℝ)]
        · have hcast : ((Int.ofNat (b * b) : ℤ) : ℝ) = (b : ℝ) * b := by
            rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_mul]
          rw [hcast, div_pow, div_div, _root_.sq (S : ℝ), _root_.sq (b : ℝ)]
      · have hba : (b : ℝ) / S < (a : ℝ) / S := by
          rw [div_lt_div_iff_of_pos_right hS']
          exact_mod_cast Nat.lt_of_not_ge hab
        exact absurd (le_trans hx.1 hx.2) (not_le_of_gt hba)
    | negSucc b => exact ScaledInterval.mem_sq hS hx
  | negSucc a => exact ScaledInterval.mem_sq hS hx

/-- Repeated interval squaring helper evaluating `I ^ (2 ^ k)`. -/
def sqLoop (S : ℕ) : ℕ → ScaledInterval → ScaledInterval
  | 0, I => I
  | k + 1, I =>
    match I with
    | ⟨lo, hi⟩ => sqLoop S k (sqStrict S lo hi)

private lemma mem_sqLoop {S : ℕ} (hS : 0 < S) :
    ∀ (k : ℕ) (I : ScaledInterval) (x : ℝ),
      I.mem S x → (sqLoop S k I).mem S (x ^ (2 ^ k))
  | 0, I, x, hx => by simpa [sqLoop] using hx
  | k + 1, ⟨lo, hi⟩, x, hx => by
    dsimp only [sqLoop]
    rw [pow_succ', pow_mul]
    exact mem_sqLoop hS k _ (x ^ 2) (mem_sqStrict hS hx)

/-- Outward-rounded enclosure of `exp (num / den)` via argument reduction by `64` and six
squarings, valid for `|num / den| ≤ 64`. -/
def scaledExpPow64Frac (S : ℕ) (num : ℤ) (den : ℕ) : ScaledInterval :=
  sqLoop S 6 (scaledExpSmallFrac S num (64 * den))

/-- Soundness of `scaledExpPow64Frac` for `0 < S`, `0 < den`, and `|(num : ℝ) / den| ≤ 64`. -/
theorem mem_scaledExpPow64Frac {S : ℕ} {num : ℤ} {den : ℕ}
    (hS : 0 < S) (hden : 0 < den) (hq : |(num : ℝ) / den| ≤ 64) :
    (scaledExpPow64Frac S num den).mem S (Real.exp ((num : ℝ) / den)) := by
  have hdiv64 : (num : ℝ) / ((64 * den : ℕ) : ℝ) = ((num : ℝ) / den) / 64 := by
    push_cast; ring
  have hsmall : |(num : ℝ) / ((64 * den : ℕ) : ℝ)| ≤ 1 := by
    rw [hdiv64, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    exact (div_le_one (by norm_num)).mpr hq
  have hmem := mem_sqLoop hS 6 _ _ (mem_scaledExpSmallFrac hS (Nat.mul_pos (by decide) hden) hsmall)
  have hexp : Real.exp ((num : ℝ) / ((64 * den : ℕ) : ℝ)) ^ (2 ^ 6) =
      Real.exp ((num : ℝ) / den) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  rw [hexp] at hmem
  exact hmem

/-- Outward-rounded enclosure of `Real.exp (q : ℝ)` via argument reduction `q / 64` and six
squarings, valid for rational `|q| ≤ 64`. -/
def scaledExpPow64 (S : ℕ) (q : ℚ) : ScaledInterval :=
  sqLoop S 6 (scaledExpSmall S (q / 64))

/-- Soundness of `scaledExpPow64` for `0 < S` and `|(q : ℝ)| ≤ 64`. -/
theorem mem_scaledExpPow64 {S : ℕ} {q : ℚ} (hS : 0 < S) (hq : |(q : ℝ)| ≤ 64) :
    (scaledExpPow64 S q).mem S (Real.exp (q : ℝ)) := by
  have hsmall : |((q / 64 : ℚ) : ℝ)| ≤ 1 := by
    rw [Rat.cast_div, Rat.cast_ofNat, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
    exact (div_le_one (by norm_num)).mpr hq
  have hmem := mem_sqLoop hS 6 _ _ (mem_scaledExpSmall hS hsmall)
  have hexp : Real.exp (((q / 64 : ℚ) : ℝ)) ^ (2 ^ 6) = Real.exp (q : ℝ) := by
    rw [← Real.exp_nat_mul, Rat.cast_div, Rat.cast_ofNat]
    congr 1
    push_cast
    ring
  rw [hexp] at hmem
  exact hmem

private lemma exp_le_ceilDiv_pow25 {S : ℕ} {x : ℝ} (hS : 0 < S) (hx : x ≤ -25) :
    Real.exp x ≤ (ScaledInterval.ceilDiv S 33554432 : ℝ) / S := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hexp25 : Real.exp x ≤ Real.exp (-25) := Real.exp_le_exp.mpr hx
  have hpow : Real.exp (-25) = (Real.exp (-1)) ^ 25 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hhalf : (Real.exp (-1)) ^ 25 ≤ (1 / 2 : ℝ) ^ 25 :=
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le 25
  have hceil := ScaledInterval.div_le_ceilDiv (a := (S : ℤ)) (b := 33554432) (by decide)
  have hdiv : ((1 / 2 : ℝ) ^ 25) = (((S : ℤ) : ℝ) / (33554432 : ℕ)) / S := by
    push_cast; field_simp; norm_num
  exact le_trans hexp25 (le_trans (hpow ▸ hhalf)
    (hdiv ▸ div_le_div_of_nonneg_right hceil hS'.le))

/-- Partial outward-rounded scaled interval exponential, returning `some` whenever `I` lies in
`(-∞, -25]` or `[-64, 64]`. -/
def scaledExp? (S : ℕ) (I : ScaledInterval) : Option ScaledInterval :=
  match I with
  | ⟨lo, hi⟩ =>
    if hi ≤ -25 * (S : ℤ) then
      some ⟨0, ScaledInterval.ceilDiv S 33554432⟩
    else if -(64 * (S : ℤ)) ≤ lo ∧ hi ≤ 64 * (S : ℤ) then
      if lo = hi then some (scaledExpPow64Frac S lo S)
      else some ⟨(scaledExpPow64Frac S lo S).lo, (scaledExpPow64Frac S hi S).hi⟩
    else none

/-- Soundness of `scaledExp?` at any positive scale `S`. -/
theorem mem_scaledExp? {S : ℕ} {I K : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hK : scaledExp? S I = some K) (hx : I.mem S x) :
    K.mem S (Real.exp x) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rcases I with ⟨lo, hi⟩
  rw [ScaledInterval.mem_mk] at hx
  dsimp only [scaledExp?] at hK
  split_ifs at hK with h25 h64 heq
  · obtain rfl := Option.some.inj hK
    have hx25 : x ≤ -25 := by
      have hhi : (hi : ℝ) / S ≤ -25 := by
        rw [div_le_iff₀ hS']
        exact_mod_cast h25
      exact le_trans hx.2 hhi
    rw [ScaledInterval.mem_mk, Int.cast_zero, zero_div]
    exact ⟨(Real.exp_pos x).le, exp_le_ceilDiv_pow25 hS hx25⟩
  · obtain rfl := Option.some.inj hK
    subst heq
    have hxeq : x = (lo : ℝ) / S := le_antisymm hx.2 hx.1
    have hlo_abs : |(lo : ℝ) / S| ≤ 64 := by
      rw [abs_div, abs_of_pos hS', div_le_iff₀ hS', abs_le]
      exact ⟨by exact_mod_cast h64.1, by exact_mod_cast h64.2⟩
    rw [hxeq]
    exact mem_scaledExpPow64Frac hS hS hlo_abs
  · obtain rfl := Option.some.inj hK
    have hlohi : lo ≤ hi :=
      Int.cast_le.mp ((div_le_div_iff_of_pos_right hS').mp (le_trans hx.1 hx.2))
    have hlo_abs : |(lo : ℝ) / S| ≤ 64 := by
      rw [abs_div, abs_of_pos hS', div_le_iff₀ hS', abs_le]
      exact ⟨by exact_mod_cast h64.1, by exact_mod_cast le_trans hlohi h64.2⟩
    have hhi_abs : |(hi : ℝ) / S| ≤ 64 := by
      rw [abs_div, abs_of_pos hS', div_le_iff₀ hS', abs_le]
      exact ⟨by exact_mod_cast le_trans h64.1 hlohi, by exact_mod_cast h64.2⟩
    have hmemLo := mem_scaledExpPow64Frac hS hS hlo_abs
    have hmemHi := mem_scaledExpPow64Frac hS hS hhi_abs
    rw [ScaledInterval.mem_mk] at hmemLo hmemHi ⊢
    exact ⟨le_trans hmemLo.1 (Real.exp_le_exp.mpr hx.1),
      le_trans (Real.exp_le_exp.mpr hx.2) hmemHi.2⟩

/-- Totalized outward-rounded scaled interval exponential (returning `⟨0, 0⟩` outside its
supported domain `(-∞, -25] ∪ [-64, 64]`). -/
def scaledExp (S : ℕ) (I : ScaledInterval) : ScaledInterval :=
  (scaledExp? S I).getD ⟨0, 0⟩

/-- Soundness of `scaledExp` under the explicit domain guard. -/
theorem mem_scaledExp {S : ℕ} {I : ScaledInterval} {x : ℝ}
    (hS : 0 < S)
    (hdom : I.hi ≤ -25 * (S : ℤ) ∨ (-(64 * (S : ℤ)) ≤ I.lo ∧ I.hi ≤ 64 * (S : ℤ)))
    (hx : I.mem S x) : (scaledExp S I).mem S (Real.exp x) := by
  have hsome : ∃ K, scaledExp? S I = some K := by
    rcases I with ⟨lo, hi⟩
    dsimp only [scaledExp?]
    rcases hdom with h25 | h64
    · have h25' : hi ≤ -(25 * (S : ℤ)) := by linarith
      simp [h25']
    · split_ifs
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := hsome
  simpa [scaledExp, hK] using mem_scaledExp? hS hK hx

/-- Partial outward-rounded scaled exponential at an exact rational `num / den`. -/
def scaledExpFrac? (S : ℕ) (num : ℤ) (den : ℕ) : Option ScaledInterval :=
  if den = 0 then none
  else if num ≤ -25 * (den : ℤ) then
    some ⟨0, ScaledInterval.ceilDiv S 33554432⟩
  else if -(64 * (den : ℤ)) ≤ num ∧ num ≤ 64 * (den : ℤ) then
    some (scaledExpPow64Frac S num den)
  else none

/-- Soundness of `scaledExpFrac?` at any positive scale `S`. -/
theorem mem_scaledExpFrac? {S : ℕ} {num : ℤ} {den : ℕ} {K : ScaledInterval}
    (hS : 0 < S) (hK : scaledExpFrac? S num den = some K) :
    K.mem S (Real.exp ((num : ℝ) / den)) := by
  dsimp only [scaledExpFrac?] at hK
  split_ifs at hK with hden0 h25 h64
  · obtain rfl := Option.some.inj hK
    have hden : (0 : ℝ) < den := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hden0)
    have hx25 : (num : ℝ) / den ≤ -25 := by
      rw [div_le_iff₀ hden]
      exact_mod_cast h25
    rw [ScaledInterval.mem_mk, Int.cast_zero, zero_div]
    exact ⟨(Real.exp_pos _).le, exp_le_ceilDiv_pow25 hS hx25⟩
  · obtain rfl := Option.some.inj hK
    have hden : 0 < den := Nat.pos_of_ne_zero hden0
    have hden' : (0 : ℝ) < den := Nat.cast_pos.mpr hden
    have hq : |(num : ℝ) / den| ≤ 64 := by
      rw [abs_div, abs_of_pos hden', div_le_iff₀ hden', abs_le]
      exact ⟨by exact_mod_cast h64.1, by exact_mod_cast h64.2⟩
    exact mem_scaledExpPow64Frac hS hden hq

/-- Partial outward-rounded scaled interval sigmoid `1 / (1 + exp (-x))`. -/
def scaledSigmoid? (S : ℕ) (I : ScaledInterval) : Option ScaledInterval :=
  match scaledExp? S I.neg with
  | none => none
  | some e => (ScaledInterval.ofInt S 1).div? S ((ScaledInterval.ofInt S 1).add e)

/-- Soundness of `scaledSigmoid?` at any positive scale `S`. -/
theorem mem_scaledSigmoid? {S : ℕ} {I K : ScaledInterval} {x : ℝ}
    (hS : 0 < S) (hK : scaledSigmoid? S I = some K) (hx : I.mem S x) :
    K.mem S (Real.sigmoid x) := by
  dsimp only [scaledSigmoid?] at hK
  cases hexp : scaledExp? S I.neg with
  | none => simp [hexp] at hK
  | some e =>
    simp only [hexp] at hK
    have h1 : (ScaledInterval.ofInt S 1).mem S (1 : ℝ) := by
      simpa using ScaledInterval.mem_ofInt hS 1
    have he := mem_scaledExp? hS hexp (ScaledInterval.mem_neg hx)
    have hden := ScaledInterval.mem_add h1 he
    have hsig : Real.sigmoid x = (1 : ℝ) / (1 + Real.exp (-x)) := by
      rw [Real.sigmoid_def, one_div]
    rw [hsig]
    exact ScaledInterval.mem_div? hS hK h1 hden

/-- Totalized outward-rounded scaled interval sigmoid. -/
def scaledSigmoid (S : ℕ) (I : ScaledInterval) : ScaledInterval :=
  (scaledSigmoid? S I).getD ⟨0, 0⟩

/-- Partial outward-rounded scaled sigmoid at an exact rational `num / den`. -/
def scaledSigmoidFrac? (S : ℕ) (num : ℤ) (den : ℕ) : Option ScaledInterval :=
  match scaledExpFrac? S (-num) den with
  | none => none
  | some e => (ScaledInterval.ofInt S 1).div? S ((ScaledInterval.ofInt S 1).add e)

/-- Soundness of `scaledSigmoidFrac?` at any positive scale `S`. -/
theorem mem_scaledSigmoidFrac? {S : ℕ} {num : ℤ} {den : ℕ} {K : ScaledInterval}
    (hS : 0 < S) (hK : scaledSigmoidFrac? S num den = some K) :
    K.mem S (Real.sigmoid ((num : ℝ) / den)) := by
  dsimp only [scaledSigmoidFrac?] at hK
  cases hexp : scaledExpFrac? S (-num) den with
  | none => simp [hexp] at hK
  | some e =>
    simp only [hexp] at hK
    have h1 : (ScaledInterval.ofInt S 1).mem S (1 : ℝ) := by
      simpa using ScaledInterval.mem_ofInt hS 1
    have he := mem_scaledExpFrac? hS hexp
    have he' : e.mem S (Real.exp (-((num : ℝ) / den))) := by
      simpa [neg_div] using he
    have hden := ScaledInterval.mem_add h1 he'
    have hsig :
        Real.sigmoid ((num : ℝ) / den) = (1 : ℝ) / (1 + Real.exp (-((num : ℝ) / den))) := by
      rw [Real.sigmoid_def, one_div]
    rw [hsig]
    exact ScaledInterval.mem_div? hS hK h1 hden

/-- Exact scaling of a `ScaledInterval` by an integer factor `c`. -/
def scaleIntInterval (c : ℤ) (I : ScaledInterval) : ScaledInterval :=
  if 0 ≤ c then ⟨c * I.lo, c * I.hi⟩ else ⟨c * I.hi, c * I.lo⟩

private lemma mem_scaleIntInterval {S : ℕ} {c : ℤ} {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S x) : (scaleIntInterval c I).mem S ((c : ℝ) * x) := by
  rw [ScaledInterval.mem_mk] at hx
  dsimp only [scaleIntInterval]
  split_ifs with hc
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    rw [ScaledInterval.mem_mk, Int.cast_mul, Int.cast_mul, mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hc', mul_le_mul_of_nonneg_left hx.2 hc'⟩
  · have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hc
    rw [ScaledInterval.mem_mk, Int.cast_mul, Int.cast_mul, mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hx.2 hc', mul_le_mul_of_nonpos_left hx.1 hc'⟩

/-- Partial outward-rounded scaled enclosure of a single logistic wave at rational `q`. -/
def scaledLogisticParam? (S : ℕ) (xSat : ℤ) (anum aden : ℕ) (bnum : ℤ) (bden : ℕ)
    (q : ℚ) : Option ScaledInterval :=
  match scaledSigmoidFrac? S
      ((q.num * (bden : ℤ) - bnum * (q.den : ℤ)) * (aden : ℤ))
      (q.den * bden * anum) with
  | none => none
  | some s => some (scaleIntInterval xSat s)

private lemma mem_scaledLogisticParam? {S : ℕ} {xSat : ℤ} {anum aden : ℕ}
    {bnum : ℤ} {bden : ℕ} {q : ℚ} {K : ScaledInterval}
    (hS : 0 < S) (hanum : (anum : ℝ) ≠ 0) (hbden : (bden : ℝ) ≠ 0)
    (hK : scaledLogisticParam? S xSat anum aden bnum bden q = some K) :
    K.mem S (logisticFun (xSat : ℝ) ((aden : ℝ) / anum) ((bnum : ℝ) / bden) (q : ℝ)) := by
  dsimp only [scaledLogisticParam?] at hK
  cases hsig : scaledSigmoidFrac? S
      ((q.num * (bden : ℤ) - bnum * (q.den : ℤ)) * (aden : ℤ))
      (q.den * bden * anum) with
  | none => simp [hsig] at hK
  | some s =>
    simp only [hsig, Option.some.injEq] at hK
    subst hK
    have hs := mem_scaledSigmoidFrac? hS hsig
    have hq : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
    have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have harg :
        (((q.num * (bden : ℤ) - bnum * (q.den : ℤ)) * (aden : ℤ) : ℤ) : ℝ) /
            ((q.den * bden * anum : ℕ) : ℝ) =
          ((aden : ℝ) / anum) * ((q : ℝ) - (bnum : ℝ) / bden) := by
      rw [hq]
      push_cast
      field_simp
    rw [harg] at hs
    rw [logisticFun_apply]
    exact mem_scaleIntInterval hs

/-- Partial outward-rounded scaled enclosure of `exampleGompertz (q : ℝ)`. -/
def scaledExampleGompertz? (S : ℕ) (q : ℚ) : Option ScaledInterval :=
  match scaledExpFrac? S (50 * (q.den : ℤ) - q.num) (10 * q.den) with
  | none => none
  | some e1 =>
    match scaledExp? S e1.neg with
    | none => none
    | some e2 => some ⟨100000 * e2.lo, 100000 * e2.hi⟩

/-- Soundness of `scaledExampleGompertz?` at any positive scale `S`. -/
theorem mem_scaledExampleGompertz? {S : ℕ} {q : ℚ} {K : ScaledInterval}
    (hS : 0 < S) (hK : scaledExampleGompertz? S q = some K) :
    K.mem S (exampleGompertz (q : ℝ)) := by
  dsimp only [scaledExampleGompertz?] at hK
  cases he1 : scaledExpFrac? S (50 * (q.den : ℤ) - q.num) (10 * q.den) with
  | none => simp [he1] at hK
  | some e1 =>
    simp only [he1] at hK
    cases he2 : scaledExp? S e1.neg with
    | none => simp [he2] at hK
    | some e2 =>
      simp only [he2, Option.some.injEq] at hK
      subst hK
      have hm1 := mem_scaledExpFrac? hS he1
      have hq : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
      have hqden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have harg : ((50 * (q.den : ℤ) - q.num : ℤ) : ℝ) / ((10 * q.den : ℕ) : ℝ) =
          -(1 / 10 : ℝ) * ((q : ℝ) - 50) := by
        rw [hq]
        push_cast
        field_simp
        ring
      rw [harg] at hm1
      have hm2 := mem_scaledExp? hS he2 (ScaledInterval.mem_neg hm1)
      have hm3 : (scaleIntInterval 100000 e2).mem S
          ((100000 : ℤ) * Real.exp (-Real.exp (-(1 / 10 : ℝ) * ((q : ℝ) - 50)))) :=
        mem_scaleIntInterval hm2
      have hnonneg : (0 : ℤ) ≤ 100000 := by decide
      simpa [exampleGompertz_apply, gompertzFun_apply, scaleIntInterval, hnonneg] using hm3

/-- Totalized outward-rounded scaled enclosure of `exampleGompertz (q : ℝ)`. -/
def scaledExampleGompertz (S : ℕ) (q : ℚ) : ScaledInterval :=
  (scaledExampleGompertz? S q).getD ⟨0, 0⟩

/-- Partial outward-rounded scaled enclosure of `initialMultilogistic (q : ℝ)`. -/
def scaledInitialMultilogistic? (S : ℕ) (q : ℚ) : Option ScaledInterval :=
  match scaledLogisticParam? S 87959 6115 1000 50 1 q with
  | none => none
  | some t1 =>
    match scaledLogisticParam? S (-10910) 4028 1000 34 1 q with
    | none => none
    | some t2 =>
      match scaledLogisticParam? S 21698 674 100 66 1 q with
      | none => none
      | some t3 => some ((t1.add t2).add t3)

/-- Soundness of `scaledInitialMultilogistic?` at any positive scale `S`. -/
theorem mem_scaledInitialMultilogistic? {S : ℕ} {q : ℚ} {K : ScaledInterval}
    (hS : 0 < S) (hK : scaledInitialMultilogistic? S q = some K) :
    K.mem S (initialMultilogistic (q : ℝ)) := by
  dsimp only [scaledInitialMultilogistic?] at hK
  cases h1 : scaledLogisticParam? S 87959 6115 1000 50 1 q with
  | none => simp [h1] at hK
  | some t1 =>
    simp only [h1] at hK
    cases h2 : scaledLogisticParam? S (-10910) 4028 1000 34 1 q with
    | none => simp [h2] at hK
    | some t2 =>
      simp only [h2] at hK
      cases h3 : scaledLogisticParam? S 21698 674 100 66 1 q with
      | none => simp [h3] at hK
      | some t3 =>
        simp only [h3, Option.some.injEq] at hK
        subst hK
        have hm1 := mem_scaledLogisticParam? hS (by norm_num) (by norm_num) h1
        have hm2 := mem_scaledLogisticParam? hS (by norm_num) (by norm_num) h2
        have hm3 := mem_scaledLogisticParam? hS (by norm_num) (by norm_num) h3
        rw [initialMultilogistic_eq_add_neg]
        simpa using ScaledInterval.mem_add (ScaledInterval.mem_add hm1 hm2) hm3

/-- Totalized outward-rounded scaled enclosure of `initialMultilogistic (q : ℝ)`. -/
def scaledInitialMultilogistic (S : ℕ) (q : ℚ) : ScaledInterval :=
  (scaledInitialMultilogistic? S q).getD ⟨0, 0⟩

/-- Partial outward-rounded scaled enclosure of `optimizedMultilogistic (q : ℝ)`. -/
def scaledOptimizedMultilogistic? (S : ℕ) (q : ℚ) : Option ScaledInterval :=
  match scaledLogisticParam? S 88057 617 100 50 1 q with
  | none => none
  | some t1 =>
    match scaledLogisticParam? S (-10919) 512 100 3355 100 q with
    | none => none
    | some t2 =>
      match scaledLogisticParam? S 22846 877 100 6717 100 q with
      | none => none
      | some t3 => some ((t1.add t2).add t3)

/-- Soundness of `scaledOptimizedMultilogistic?` at any positive scale `S`. -/
theorem mem_scaledOptimizedMultilogistic? {S : ℕ} {q : ℚ} {K : ScaledInterval}
    (hS : 0 < S) (hK : scaledOptimizedMultilogistic? S q = some K) :
    K.mem S (optimizedMultilogistic (q : ℝ)) := by
  dsimp only [scaledOptimizedMultilogistic?] at hK
  cases h1 : scaledLogisticParam? S 88057 617 100 50 1 q with
  | none => simp [h1] at hK
  | some t1 =>
    simp only [h1] at hK
    cases h2 : scaledLogisticParam? S (-10919) 512 100 3355 100 q with
    | none => simp [h2] at hK
    | some t2 =>
      simp only [h2] at hK
      cases h3 : scaledLogisticParam? S 22846 877 100 6717 100 q with
      | none => simp [h3] at hK
      | some t3 =>
        simp only [h3, Option.some.injEq] at hK
        subst hK
        have hm1 := mem_scaledLogisticParam? hS (by norm_num) (by norm_num) h1
        have hm2 := mem_scaledLogisticParam? hS (by norm_num) (by norm_num) h2
        have hm3 := mem_scaledLogisticParam? hS (by norm_num) (by norm_num) h3
        rw [optimizedMultilogistic_eq_add_neg]
        simpa using ScaledInterval.mem_add (ScaledInterval.mem_add hm1 hm2) hm3

/-- Totalized outward-rounded scaled enclosure of `optimizedMultilogistic (q : ℝ)`. -/
def scaledOptimizedMultilogistic (S : ℕ) (q : ℚ) : ScaledInterval :=
  (scaledOptimizedMultilogistic? S q).getD ⟨0, 0⟩

/-! ### Finite-sample bounds on `Fin 202` -/

private structure SampleAcc where
  sumY : ScaledInterval
  sumY2 : ScaledInterval
  sumInit : ScaledInterval
  sumInit2 : ScaledInterval
  sumYInit : ScaledInterval
  sumErrInit2 : ScaledInterval
  sumOpt : ScaledInterval
  sumOpt2 : ScaledInterval
  sumYOpt : ScaledInterval
  sumErrOpt2 : ScaledInterval
  maxInitHi : ℤ
  maxOptHi : ℤ

private def sampleZero : SampleAcc :=
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 0, 0⟩

private def sampleFold (S : ℕ) : ℕ → Option SampleAcc
  | 0 => some sampleZero
  | k + 1 =>
    match sampleFold S k with
    | none => none
    | some acc =>
      match scaledExampleGompertz? S (k : ℚ) with
      | none => none
      | some y =>
        match scaledInitialMultilogistic? S (k : ℚ) with
        | none => none
        | some fi =>
          match scaledOptimizedMultilogistic? S (k : ℚ) with
          | none => none
          | some fo =>
            let eInit := y.sub fi
            let eOpt := y.sub fo
            some
              { sumY := acc.sumY.add y
                sumY2 := acc.sumY2.add (y.sq S)
                sumInit := acc.sumInit.add fi
                sumInit2 := acc.sumInit2.add (fi.sq S)
                sumYInit := acc.sumYInit.add (y.mul S fi)
                sumErrInit2 := acc.sumErrInit2.add (eInit.sq S)
                sumOpt := acc.sumOpt.add fo
                sumOpt2 := acc.sumOpt2.add (fo.sq S)
                sumYOpt := acc.sumYOpt.add (y.mul S fo)
                sumErrOpt2 := acc.sumErrOpt2.add (eOpt.sq S)
                maxInitHi := max acc.maxInitHi eInit.abs.hi
                maxOptHi := max acc.maxOptHi eOpt.abs.hi }

private lemma sampleFold_spec (S : ℕ) (hS : 0 < S) :
    ∀ (k : ℕ) (acc : SampleAcc), sampleFold S k = some acc →
      acc.sumY.mem S (∑ j ∈ Finset.range k, exampleGompertz j) ∧
      acc.sumY2.mem S (∑ j ∈ Finset.range k, exampleGompertz j ^ 2) ∧
      acc.sumInit.mem S (∑ j ∈ Finset.range k, initialMultilogistic j) ∧
      acc.sumInit2.mem S (∑ j ∈ Finset.range k, initialMultilogistic j ^ 2) ∧
      acc.sumYInit.mem S (∑ j ∈ Finset.range k, exampleGompertz j * initialMultilogistic j) ∧
      acc.sumErrInit2.mem S
        (∑ j ∈ Finset.range k, (exampleGompertz j - initialMultilogistic j) ^ 2) ∧
      acc.sumOpt.mem S (∑ j ∈ Finset.range k, optimizedMultilogistic j) ∧
      acc.sumOpt2.mem S (∑ j ∈ Finset.range k, optimizedMultilogistic j ^ 2) ∧
      acc.sumYOpt.mem S (∑ j ∈ Finset.range k, exampleGompertz j * optimizedMultilogistic j) ∧
      acc.sumErrOpt2.mem S
        (∑ j ∈ Finset.range k, (exampleGompertz j - optimizedMultilogistic j) ^ 2) ∧
      (∀ j < k, |exampleGompertz j - initialMultilogistic j| ≤ (acc.maxInitHi : ℝ) / S) ∧
      (∀ j < k, |exampleGompertz j - optimizedMultilogistic j| ≤ (acc.maxOptHi : ℝ) / S)
  | 0, acc, h => by
    simp only [sampleFold, Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [sampleZero, ScaledInterval.mem_mk]
  | k + 1, acc, h => by
    dsimp only [sampleFold] at h
    cases hf : sampleFold S k with
    | none => simp [hf] at h
    | some prev =>
      simp only [hf] at h
      cases hy : scaledExampleGompertz? S (k : ℚ) with
      | none => simp [hy] at h
      | some y =>
        simp only [hy] at h
        cases hfi : scaledInitialMultilogistic? S (k : ℚ) with
        | none => simp [hfi] at h
        | some fi =>
          simp only [hfi] at h
          cases hfo : scaledOptimizedMultilogistic? S (k : ℚ) with
          | none => simp [hfo] at h
          | some fo =>
            simp only [hfo, Option.some.injEq] at h
            subst h
            have ih := sampleFold_spec S hS k prev hf
            have my : y.mem S (exampleGompertz k) := by
              simpa using mem_scaledExampleGompertz? hS hy
            have mfi : fi.mem S (initialMultilogistic k) := by
              simpa using mem_scaledInitialMultilogistic? hS hfi
            have mfo : fo.mem S (optimizedMultilogistic k) := by
              simpa using mem_scaledOptimizedMultilogistic? hS hfo
            have mei := ScaledInterval.mem_sub my mfi
            have meo := ScaledInterval.mem_sub my mfo
            have mai := ScaledInterval.mem_abs mei
            have mao := ScaledInterval.mem_abs meo
            have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [Finset.sum_range_succ]; exact ScaledInterval.mem_add ih.1 my
            · rw [Finset.sum_range_succ]
              exact ScaledInterval.mem_add ih.2.1 (ScaledInterval.mem_sq hS my)
            · rw [Finset.sum_range_succ]; exact ScaledInterval.mem_add ih.2.2.1 mfi
            · rw [Finset.sum_range_succ]
              exact ScaledInterval.mem_add ih.2.2.2.1 (ScaledInterval.mem_sq hS mfi)
            · rw [Finset.sum_range_succ]
              exact ScaledInterval.mem_add ih.2.2.2.2.1 (ScaledInterval.mem_mul hS my mfi)
            · rw [Finset.sum_range_succ]
              exact ScaledInterval.mem_add ih.2.2.2.2.2.1 (ScaledInterval.mem_sq hS mei)
            · rw [Finset.sum_range_succ]; exact ScaledInterval.mem_add ih.2.2.2.2.2.2.1 mfo
            · rw [Finset.sum_range_succ]
              exact ScaledInterval.mem_add ih.2.2.2.2.2.2.2.1 (ScaledInterval.mem_sq hS mfo)
            · rw [Finset.sum_range_succ]
              exact ScaledInterval.mem_add ih.2.2.2.2.2.2.2.2.1 (ScaledInterval.mem_mul hS my mfo)
            · rw [Finset.sum_range_succ]
              exact ScaledInterval.mem_add ih.2.2.2.2.2.2.2.2.2.1 (ScaledInterval.mem_sq hS meo)
            · intro j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact le_trans (ih.2.2.2.2.2.2.2.2.2.2.1 j hlt)
                  (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) hS'.le)
              · rw [ScaledInterval.mem_def] at mai
                exact le_trans mai.2
                  (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS'.le)
            · intro j hj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact le_trans (ih.2.2.2.2.2.2.2.2.2.2.2 j hlt)
                  (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) hS'.le)
              · rw [ScaledInterval.mem_def] at mao
                exact le_trans mao.2
                  (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hS'.le)

private def inScaledBounds (S : ℕ) (I : ScaledInterval) (loNum hiNum : ℤ) (den : ℕ) : Bool :=
  decide (loNum * (S : ℤ) ≤ I.lo * (den : ℤ)) &&
    decide (I.hi * (den : ℤ) ≤ hiNum * (S : ℤ))

private lemma mem_bounds_of_inScaledBounds {S : ℕ} {I : ScaledInterval} {x : ℝ}
    {loNum hiNum : ℤ} {den : ℕ}
    (hS : 0 < S) (hden : 0 < den)
    (hchk : inScaledBounds S I loNum hiNum den = true) (hx : I.mem S x) :
    (loNum : ℝ) / den ≤ x ∧ x ≤ (hiNum : ℝ) / den := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hden' : (0 : ℝ) < den := Nat.cast_pos.mpr hden
  simp only [inScaledBounds, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [ScaledInterval.mem_def] at hx
  constructor
  · have h1 : (loNum : ℝ) / den ≤ (I.lo : ℝ) / S := by
      rw [div_le_div_iff₀ hden' hS']
      exact_mod_cast hchk.1
    exact le_trans h1 hx.1
  · have h2 : (I.hi : ℝ) / S ≤ (hiNum : ℝ) / den := by
      rw [div_le_div_iff₀ hS' hden']
      exact_mod_cast hchk.2
    exact le_trans hx.2 h2

private def checkSampleSummary (S : ℕ) : Bool :=
  match sampleFold S 202 with
  | none => false
  | some acc =>
    inScaledBounds S acc.sumY 1457278458 1457278467 100 &&
    inScaledBounds S acc.sumY2 1387963765538 1387963770701 1 &&
    inScaledBounds S acc.sumInit 1443830409 1443830413 100 &&
    inScaledBounds S acc.sumInit2 1363158124410 1363158128834 1 &&
    inScaledBounds S acc.sumYInit 1375466179135 1375466183939 1 &&
    inScaledBounds S acc.sumErrInit2 189531606 189531730 1 &&
    inScaledBounds S acc.sumOpt 1457552428 1457552431 100 &&
    inScaledBounds S acc.sumOpt2 1387973091921 1387973094663 1 &&
    inScaledBounds S acc.sumYOpt 1387965841814 1387965845770 1 &&
    inScaledBounds S acc.sumErrOpt2 5173821 5173833 1 &&
    decide (acc.maxInitHi < 1809 * (S : ℤ)) &&
    decide (acc.maxOptHi < 526 * (S : ℤ))

private theorem checkSampleSummary_cert : checkSampleSummary expScale = true := by
  decide +kernel

private def checkLowerAt48 (S : ℕ) : Bool :=
  match scaledExampleGompertz? S 48 with
  | none => false
  | some y =>
    match scaledInitialMultilogistic? S 48 with
    | none => false
    | some fi =>
      match scaledOptimizedMultilogistic? S 48 with
      | none => false
      | some fo =>
        decide (1808 * (S : ℤ) < (y.sub fi).abs.lo) &&
          decide (525 * (S : ℤ) < (y.sub fo).abs.lo)

private theorem checkLowerAt48_cert : checkLowerAt48 expScale = true := by
  decide +kernel

private lemma sampleAcc_extract :
    ∃ acc : SampleAcc,
      sampleFold expScale 202 = some acc ∧
      inScaledBounds expScale acc.sumY 1457278458 1457278467 100 = true ∧
      inScaledBounds expScale acc.sumY2 1387963765538 1387963770701 1 = true ∧
      inScaledBounds expScale acc.sumInit 1443830409 1443830413 100 = true ∧
      inScaledBounds expScale acc.sumInit2 1363158124410 1363158128834 1 = true ∧
      inScaledBounds expScale acc.sumYInit 1375466179135 1375466183939 1 = true ∧
      inScaledBounds expScale acc.sumErrInit2 189531606 189531730 1 = true ∧
      inScaledBounds expScale acc.sumOpt 1457552428 1457552431 100 = true ∧
      inScaledBounds expScale acc.sumOpt2 1387973091921 1387973094663 1 = true ∧
      inScaledBounds expScale acc.sumYOpt 1387965841814 1387965845770 1 = true ∧
      inScaledBounds expScale acc.sumErrOpt2 5173821 5173833 1 = true ∧
      acc.maxInitHi < 1809 * (expScale : ℤ) ∧
      acc.maxOptHi < 526 * (expScale : ℤ) := by
  have h := checkSampleSummary_cert
  dsimp only [checkSampleSummary] at h
  cases hs : sampleFold expScale 202 with
  | none => simp [hs] at h
  | some acc =>
    simp only [hs, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    exact ⟨acc, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- Bounds on $\sum_{n=0}^{201} x(n)$ for the benchmark Gompertz curve. -/
theorem exampleGompertz_sum_bounds :
    (1457278458 / 100 : ℝ) ≤ (∑ n : Fin 202, exampleGompertz n) ∧
      (∑ n : Fin 202, exampleGompertz n) ≤ (1457278467 / 100 : ℝ) := by
  obtain ⟨acc, hf, hchk, _⟩ := sampleAcc_extract
  have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ exampleGompertz j) 202]
  simpa using mem_bounds_of_inScaledBounds expScale_pos (by decide : 0 < 100) hchk hspec.1

/-- Bounds on $\sum_{n=0}^{201} x(n)^2$ for the benchmark Gompertz curve. -/
theorem exampleGompertz_sumSq_bounds :
    (1387963765538 : ℝ) ≤ (∑ n : Fin 202, exampleGompertz n ^ 2) ∧
      (∑ n : Fin 202, exampleGompertz n ^ 2) ≤ (1387963770701 : ℝ) := by
  obtain ⟨acc, hf, _, hchk, _⟩ := sampleAcc_extract
  have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ exampleGompertz j ^ 2) 202]
  simpa using mem_bounds_of_inScaledBounds expScale_pos (by decide : 0 < 1) hchk hspec.2.1

/-- Bounds on $\sum_{n=0}^{201} f_{\mathrm{init}}(n)$ for the initial multilogistic fit. -/
theorem initialMultilogistic_sum_bounds :
    (1443830409 / 100 : ℝ) ≤ (∑ n : Fin 202, initialMultilogistic n) ∧
      (∑ n : Fin 202, initialMultilogistic n) ≤ (1443830413 / 100 : ℝ) := by
  obtain ⟨acc, hf, _, _, hchk, _⟩ := sampleAcc_extract
  have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ initialMultilogistic j) 202]
  simpa using mem_bounds_of_inScaledBounds expScale_pos (by decide : 0 < 100) hchk hspec.2.2.1

/-- Bounds on $\sum_{n=0}^{201} f_{\mathrm{init}}(n)^2$ for the initial multilogistic fit. -/
theorem initialMultilogistic_sumSq_bounds :
    (1363158124410 : ℝ) ≤ (∑ n : Fin 202, initialMultilogistic n ^ 2) ∧
      (∑ n : Fin 202, initialMultilogistic n ^ 2) ≤ (1363158128834 : ℝ) := by
  obtain ⟨acc, hf, _, _, _, hchk, _⟩ := sampleAcc_extract
  have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ initialMultilogistic j ^ 2) 202]
  simpa using mem_bounds_of_inScaledBounds expScale_pos (by decide : 0 < 1) hchk hspec.2.2.2.1

/-- Bounds on $\sum_{n=0}^{201} x(n) f_{\mathrm{init}}(n)$ for the initial multilogistic
fit. -/
theorem exampleGompertz_initialMultilogistic_dot_bounds :
    (1375466179135 : ℝ) ≤ (∑ n : Fin 202, exampleGompertz n * initialMultilogistic n) ∧
      (∑ n : Fin 202, exampleGompertz n * initialMultilogistic n) ≤ (1375466183939 : ℝ) := by
  obtain ⟨acc, hf, _, _, _, _, hchk, _⟩ := sampleAcc_extract
  have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ exampleGompertz j * initialMultilogistic j) 202]
  simpa using mem_bounds_of_inScaledBounds expScale_pos (by decide : 0 < 1) hchk hspec.2.2.2.2.1

/-- Bounds on $\sum_{n=0}^{201} (x(n) - f_{\mathrm{init}}(n))^2$ for the initial
multilogistic fit. -/
theorem exampleGompertz_initialMultilogistic_sumSq_bounds :
    (189531606 : ℝ) ≤ (∑ n : Fin 202, (exampleGompertz n - initialMultilogistic n) ^ 2) ∧
      (∑ n : Fin 202, (exampleGompertz n - initialMultilogistic n) ^ 2) ≤ (189531730 : ℝ) := by
  obtain ⟨acc, hf, _, _, _, _, _, hchk, _⟩ := sampleAcc_extract
  have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ (exampleGompertz j - initialMultilogistic j) ^ 2) 202]
  simpa using
    mem_bounds_of_inScaledBounds expScale_pos (by decide : 0 < 1) hchk hspec.2.2.2.2.2.1

/-- Bounds on $\sum_{n=0}^{201} f_{\mathrm{opt}}(n)$ for the optimized multilogistic fit. -/
theorem optimizedMultilogistic_sum_bounds :
    (1457552428 / 100 : ℝ) ≤ (∑ n : Fin 202, optimizedMultilogistic n) ∧
      (∑ n : Fin 202, optimizedMultilogistic n) ≤ (1457552431 / 100 : ℝ) := by
  obtain ⟨acc, hf, _, _, _, _, _, _, hchk, _⟩ := sampleAcc_extract
  have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ optimizedMultilogistic j) 202]
  simpa using
    mem_bounds_of_inScaledBounds expScale_pos (by decide : 0 < 100) hchk hspec.2.2.2.2.2.2.1

/-- Bounds on $\sum_{n=0}^{201} f_{\mathrm{opt}}(n)^2$ for the optimized multilogistic
fit. -/
theorem optimizedMultilogistic_sumSq_bounds :
    (1387973091921 : ℝ) ≤ (∑ n : Fin 202, optimizedMultilogistic n ^ 2) ∧
      (∑ n : Fin 202, optimizedMultilogistic n ^ 2) ≤ (1387973094663 : ℝ) := by
  obtain ⟨acc, hf, _, _, _, _, _, _, _, hchk, _⟩ := sampleAcc_extract
  have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ optimizedMultilogistic j ^ 2) 202]
  simpa using
    mem_bounds_of_inScaledBounds expScale_pos (by decide : 0 < 1) hchk hspec.2.2.2.2.2.2.2.1

/-- Bounds on $\sum_{n=0}^{201} x(n) f_{\mathrm{opt}}(n)$ for the optimized multilogistic
fit. -/
theorem exampleGompertz_optimizedMultilogistic_dot_bounds :
    (1387965841814 : ℝ) ≤ (∑ n : Fin 202, exampleGompertz n * optimizedMultilogistic n) ∧
      (∑ n : Fin 202, exampleGompertz n * optimizedMultilogistic n) ≤ (1387965845770 : ℝ) := by
  obtain ⟨acc, hf, _, _, _, _, _, _, _, _, hchk, _⟩ := sampleAcc_extract
  have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ exampleGompertz j * optimizedMultilogistic j) 202]
  simpa using
    mem_bounds_of_inScaledBounds expScale_pos (by decide : 0 < 1) hchk hspec.2.2.2.2.2.2.2.2.1

/-- Bounds on $\sum_{n=0}^{201} (x(n) - f_{\mathrm{opt}}(n))^2$ for the optimized
multilogistic fit. -/
theorem exampleGompertz_optimizedMultilogistic_sumSq_bounds :
    (5173821 : ℝ) ≤ (∑ n : Fin 202, (exampleGompertz n - optimizedMultilogistic n) ^ 2) ∧
      (∑ n : Fin 202, (exampleGompertz n - optimizedMultilogistic n) ^ 2) ≤ (5173833 : ℝ) := by
  obtain ⟨acc, hf, _, _, _, _, _, _, _, _, _, hchk, _⟩ := sampleAcc_extract
  have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ (exampleGompertz j - optimizedMultilogistic j) ^ 2) 202]
  simpa using
    mem_bounds_of_inScaledBounds expScale_pos (by decide : 0 < 1) hchk hspec.2.2.2.2.2.2.2.2.2.1

/-- Maximum absolute error bounds $1808 < \max_{0 \le n \le 201} |x(n) - f_{\mathrm{init}}(n)| <
1809$ for the initial multilogistic fit. -/
theorem exampleGompertz_initialMultilogistic_maxAbsError_bounds :
    1808 < (Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin 202 ↦ |exampleGompertz n - initialMultilogistic n|) ∧
    (Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin 202 ↦ |exampleGompertz n - initialMultilogistic n|) < 1809 := by
  have h48 := checkLowerAt48_cert
  dsimp only [checkLowerAt48] at h48
  cases hy : scaledExampleGompertz? expScale 48 with
  | none => simp [hy] at h48
  | some y =>
    simp only [hy] at h48
    cases hfi : scaledInitialMultilogistic? expScale 48 with
    | none => simp [hfi] at h48
    | some fi =>
      simp only [hfi] at h48
      cases hfo : scaledOptimizedMultilogistic? expScale 48 with
      | none => simp [hfo] at h48
      | some fo =>
        simp only [hfo, Bool.and_eq_true, decide_eq_true_eq] at h48
        have my : y.mem expScale (exampleGompertz 48) := by
          simpa using mem_scaledExampleGompertz? expScale_pos hy
        have mfi : fi.mem expScale (initialMultilogistic 48) := by
          simpa using mem_scaledInitialMultilogistic? expScale_pos hfi
        have mai := ScaledInterval.mem_abs (ScaledInterval.mem_sub my mfi)
        rw [ScaledInterval.mem_def] at mai
        have hS' : (0 : ℝ) < expScale := Nat.cast_pos.mpr expScale_pos
        have hlt48 : (1808 : ℝ) < |exampleGompertz 48 - initialMultilogistic 48| := by
          have h1 : (1808 : ℝ) < ((y.sub fi).abs.lo : ℝ) / expScale := by
            rw [lt_div_iff₀ hS']
            exact_mod_cast h48.1
          exact lt_of_lt_of_le h1 mai.1
        have hle48 := Finset.le_sup'
          (fun n : Fin 202 ↦ |exampleGompertz n - initialMultilogistic n|)
          (Finset.mem_univ (⟨48, by decide⟩ : Fin 202))
        have h48eq : ((⟨48, by decide⟩ : Fin 202) : ℝ) = (48 : ℝ) := by norm_num
        rw [h48eq] at hle48
        obtain ⟨acc, hf, _, _, _, _, _, _, _, _, _, _, hmax, _⟩ := sampleAcc_extract
        have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
        have hup : (acc.maxInitHi : ℝ) / expScale < 1809 := by
          rw [div_lt_iff₀ hS']
          exact_mod_cast hmax
        refine ⟨lt_of_lt_of_le hlt48 hle48, lt_of_le_of_lt (Finset.sup'_le _ _ fun n _ ↦ ?_) hup⟩
        exact hspec.2.2.2.2.2.2.2.2.2.2.1 n.val n.isLt

/-- Maximum absolute error bounds $525 < \max_{0 \le n \le 201} |x(n) - f_{\mathrm{opt}}(n)| <
526$ for the optimized multilogistic fit. -/
theorem exampleGompertz_optimizedMultilogistic_maxAbsError_bounds :
    525 < (Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin 202 ↦ |exampleGompertz n - optimizedMultilogistic n|) ∧
    (Finset.univ.sup' Finset.univ_nonempty
      fun n : Fin 202 ↦ |exampleGompertz n - optimizedMultilogistic n|) < 526 := by
  have h48 := checkLowerAt48_cert
  dsimp only [checkLowerAt48] at h48
  cases hy : scaledExampleGompertz? expScale 48 with
  | none => simp [hy] at h48
  | some y =>
    simp only [hy] at h48
    cases hfi : scaledInitialMultilogistic? expScale 48 with
    | none => simp [hfi] at h48
    | some fi =>
      simp only [hfi] at h48
      cases hfo : scaledOptimizedMultilogistic? expScale 48 with
      | none => simp [hfo] at h48
      | some fo =>
        simp only [hfo, Bool.and_eq_true, decide_eq_true_eq] at h48
        have my : y.mem expScale (exampleGompertz 48) := by
          simpa using mem_scaledExampleGompertz? expScale_pos hy
        have mfo : fo.mem expScale (optimizedMultilogistic 48) := by
          simpa using mem_scaledOptimizedMultilogistic? expScale_pos hfo
        have mao := ScaledInterval.mem_abs (ScaledInterval.mem_sub my mfo)
        rw [ScaledInterval.mem_def] at mao
        have hS' : (0 : ℝ) < expScale := Nat.cast_pos.mpr expScale_pos
        have hlt48 : (525 : ℝ) < |exampleGompertz 48 - optimizedMultilogistic 48| := by
          have h1 : (525 : ℝ) < ((y.sub fo).abs.lo : ℝ) / expScale := by
            rw [lt_div_iff₀ hS']
            exact_mod_cast h48.2
          exact lt_of_lt_of_le h1 mao.1
        have hle48 := Finset.le_sup'
          (fun n : Fin 202 ↦ |exampleGompertz n - optimizedMultilogistic n|)
          (Finset.mem_univ (⟨48, by decide⟩ : Fin 202))
        have h48eq : ((⟨48, by decide⟩ : Fin 202) : ℝ) = (48 : ℝ) := by norm_num
        rw [h48eq] at hle48
        obtain ⟨acc, hf, _, _, _, _, _, _, _, _, _, _, _, hmax⟩ := sampleAcc_extract
        have hspec := sampleFold_spec expScale expScale_pos 202 acc hf
        have hup : (acc.maxOptHi : ℝ) / expScale < 526 := by
          rw [div_lt_iff₀ hS']
          exact_mod_cast hmax
        refine ⟨lt_of_lt_of_le hlt48 hle48, lt_of_le_of_lt (Finset.sup'_le _ _ fun n _ ↦ ?_) hup⟩
        exact hspec.2.2.2.2.2.2.2.2.2.2.2 n.val n.isLt

/-! ### Rational partition and pointwise error enclosures on `[0, 100]` -/

/-- Adaptive 100-point rational partition of `[0, 100]` supporting the quadratic interpolation
error bound with second-derivative bound `M₂ ≤ 1260`. -/
def gridPts : List ℚ :=
  [0, 7/4, 7/2, 21/4, 111/16, 69/8, 165/16, 12, 219/16, 245/16, 271/16, 149/8, 325/16, 22,
   95/4, 407/16, 433/16, 459/16, 485/16, 32, 535/16, 277/8, 569/16, 581/16, 295/8, 597/16,
   603/16, 609/16, 615/16, 621/16, 157/4, 637/16, 649/16, 665/16, 343/8, 709/16, 725/16, 737/16,
   373/8, 47, 189/4, 759/16, 761/16, 763/16, 191/4, 765/16, 383/8, 767/16, 48, 769/16, 385/8,
   771/16, 193/4, 773/16, 775/16, 777/16, 195/4, 49, 395/8, 399/8, 809/16, 103/2, 211/4, 217/4,
   887/16, 451/8, 457/8, 925/16, 935/16, 945/16, 955/16, 483/8, 489/8, 993/16, 1011/16,
   1033/16, 1059/16, 1083/16, 1105/16, 1125/16, 143/2, 1163/16, 591/8, 1201/16, 1221/16, 621/8,
   79, 161/2, 1313/16, 335/4, 171/2, 1395/16, 1421/16, 1447/16, 1473/16, 1499/16, 381/4,
   1549/16, 1575/16, 100]

/-- Rational segments `(tᵢ, tᵢ₊₁)` induced by `gridPts`. -/
def gridSegs : List (ℚ × ℚ) :=
  gridPts.zip gridPts.tail

/-- Unfolding identity for `gridSegs`. -/
theorem gridSegs_def : gridSegs = gridPts.zip gridPts.tail := rfl

/-- Decidable certificate that `gridSegs` covers the rational interval `[0, 100]`. -/
theorem gridSegs_coversIcc : Rat.coversIcc 0 100 gridSegs = true := by
  decide +kernel

private def gridCheckAux (S : ℕ) : ℚ → ℤ → List ℚ → Bool
  | _, _, [] => true
  | prevPt, prevErrHi, curPt :: rest =>
    if decide (prevPt.num * (curPt.den : ℤ) ≤ curPt.num * (prevPt.den : ℤ)) then
      match scaledExampleGompertz? S curPt with
      | none => false
      | some y =>
        match scaledOptimizedMultilogistic? S curPt with
        | none => false
        | some f =>
          let curErrHi := (y.sub f).abs.hi
          let diffNum := curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ)
          let diffDen := curPt.den * prevPt.den
          let quad := ScaledInterval.ceilDiv (1260 * (diffNum * diffNum) * (S : ℤ))
            (8 * (diffDen * diffDen))
          if decide (prevErrHi + quad ≤ 526 * (S : ℤ)) &&
              decide (curErrHi + quad ≤ 526 * (S : ℤ)) then
            gridCheckAux S curPt curErrHi rest
          else false
    else false

private def gridCheck (S : ℕ) : Bool :=
  match gridPts with
  | [] => false
  | q₀ :: rest =>
    match scaledExampleGompertz? S q₀ with
    | none => false
    | some y =>
      match scaledOptimizedMultilogistic? S q₀ with
      | none => false
      | some f => gridCheckAux S q₀ (y.sub f).abs.hi rest

private theorem gridCheck_cert : gridCheck expScale = true := by
  decide +kernel

private lemma gridQuad_le_ceilDiv {S : ℕ} (hS : 0 < S) (prevPt curPt : ℚ) :
    (1260 : ℝ) * ((curPt : ℝ) - prevPt) ^ 2 / 8 ≤
      (ScaledInterval.ceilDiv
        (1260 * ((curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ)) *
          (curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ))) * (S : ℤ))
        (8 * (curPt.den * prevPt.den * (curPt.den * prevPt.den))) : ℝ) / S := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hpden : (0 : ℝ) < prevPt.den := Nat.cast_pos.mpr prevPt.pos
  have hcden : (0 : ℝ) < curPt.den := Nat.cast_pos.mpr curPt.pos
  have hdiff : ((curPt : ℝ) - prevPt) ^ 2 =
      (((curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ) : ℤ) : ℝ) ^ 2) /
        ((curPt.den * prevPt.den : ℕ) : ℝ) ^ 2 := by
    rw [Rat.cast_def curPt, Rat.cast_def prevPt]
    push_cast
    field_simp
  have hden8 : 0 < 8 * (curPt.den * prevPt.den * (curPt.den * prevPt.den)) :=
    Nat.mul_pos (by decide)
      (Nat.mul_pos (Nat.mul_pos curPt.pos prevPt.pos) (Nat.mul_pos curPt.pos prevPt.pos))
  have hceil := ScaledInterval.div_le_ceilDiv
    (a := 1260 * ((curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ)) *
      (curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ))) * (S : ℤ))
    (b := 8 * (curPt.den * prevPt.den * (curPt.den * prevPt.den))) hden8
  have hdiv := div_le_div_of_nonneg_right hceil hS'.le
  calc
    (1260 : ℝ) * ((curPt : ℝ) - prevPt) ^ 2 / 8
        = (1260 * (((curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ) : ℤ) : ℝ) *
            ((curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ) : ℤ) : ℝ)) * (S : ℝ) /
            ((8 * (curPt.den * prevPt.den * (curPt.den * prevPt.den)) : ℕ) : ℝ)) / S := by
          rw [hdiff]; push_cast; field_simp
    _ ≤ _ := by simpa using hdiv

private lemma gridCheckAux_spec {S : ℕ} (hS : 0 < S) :
    ∀ (rest : List ℚ) (prevPt : ℚ) (prevErrHi : ℤ),
      |exampleGompertz prevPt - optimizedMultilogistic prevPt| ≤ (prevErrHi : ℝ) / S →
      gridCheckAux S prevPt prevErrHi rest = true →
      ∀ seg ∈ (prevPt :: rest).zip rest,
        seg.1 ≤ seg.2 ∧
        |exampleGompertz seg.1 - optimizedMultilogistic seg.1| +
          (1260 : ℝ) * ((seg.2 : ℝ) - seg.1) ^ 2 / 8 ≤ 526 ∧
        |exampleGompertz seg.2 - optimizedMultilogistic seg.2| +
          (1260 : ℝ) * ((seg.2 : ℝ) - seg.1) ^ 2 / 8 ≤ 526
  | [], _, _, _, _, seg, hmem => by simp at hmem
  | curPt :: rest, prevPt, prevErrHi, hprev, hchk, seg, hmem => by
    dsimp only [gridCheckAux] at hchk
    split_ifs at hchk with hle
    · cases hy : scaledExampleGompertz? S curPt with
      | none => simp [hy] at hchk
      | some y =>
        simp only [hy] at hchk
        cases hf : scaledOptimizedMultilogistic? S curPt with
        | none => simp [hf] at hchk
        | some f =>
          simp only [hf] at hchk
          split_ifs at hchk with hbound
          · have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
            have hle' : prevPt ≤ curPt := by
              have hcast : (prevPt : ℝ) ≤ (curPt : ℝ) := by
                have hpden : (0 : ℝ) < prevPt.den := Nat.cast_pos.mpr prevPt.pos
                have hcden : (0 : ℝ) < curPt.den := Nat.cast_pos.mpr curPt.pos
                rw [Rat.cast_def prevPt, Rat.cast_def curPt, div_le_div_iff₀ hpden hcden]
                exact_mod_cast decide_eq_true_eq.mp hle
              exact Rat.cast_le.mp hcast
            have hcurMem : |exampleGompertz curPt - optimizedMultilogistic curPt| ≤
                ((y.sub f).abs.hi : ℝ) / S := by
              have my := mem_scaledExampleGompertz? hS hy
              have mf := mem_scaledOptimizedMultilogistic? hS hf
              exact ((ScaledInterval.mem_def S _ _).mp
                (ScaledInterval.mem_abs (ScaledInterval.mem_sub my mf))).2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbound
            have hmem' : seg = (prevPt, curPt) ∨ seg ∈ (curPt :: rest).zip rest := by
              simpa [List.zip_cons_cons] using hmem
            rcases hmem' with rfl | htail
            · have hquad := gridQuad_le_ceilDiv hS prevPt curPt
              have hsum1 : ((prevErrHi : ℝ) +
                  (ScaledInterval.ceilDiv
                    (1260 * ((curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ)) *
                      (curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ))) * (S : ℤ))
                    (8 * (curPt.den * prevPt.den * (curPt.den * prevPt.den))) : ℝ)) / S ≤ 526 := by
                rw [div_le_iff₀ hS']
                exact_mod_cast hbound.1
              have hsum2 : (((y.sub f).abs.hi : ℝ) +
                  (ScaledInterval.ceilDiv
                    (1260 * ((curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ)) *
                      (curPt.num * (prevPt.den : ℤ) - prevPt.num * (curPt.den : ℤ))) * (S : ℤ))
                    (8 * (curPt.den * prevPt.den * (curPt.den * prevPt.den))) : ℝ)) / S ≤ 526 := by
                rw [div_le_iff₀ hS']
                exact_mod_cast hbound.2
              rw [add_div] at hsum1 hsum2
              exact ⟨hle', by linarith, by linarith⟩
            · exact gridCheckAux_spec hS rest curPt (y.sub f).abs.hi hcurMem hchk seg htail

/-- Pointwise endpoint error and quadratic step bound across every segment `(a, b) ∈ gridSegs`:
`a ≤ b` and `|exampleGompertz x - optimizedMultilogistic x| + 1260 * (b - a)^2 / 8 ≤ 526`
for both `x = a` and `x = b`. -/
theorem gridSegs_quad_bound :
    ∀ seg ∈ gridSegs,
      seg.1 ≤ seg.2 ∧
      |exampleGompertz seg.1 - optimizedMultilogistic seg.1| +
        (1260 : ℝ) * ((seg.2 : ℝ) - seg.1) ^ 2 / 8 ≤ 526 ∧
      |exampleGompertz seg.2 - optimizedMultilogistic seg.2| +
        (1260 : ℝ) * ((seg.2 : ℝ) - seg.1) ^ 2 / 8 ≤ 526 := by
  have h := gridCheck_cert
  dsimp only [gridCheck] at h
  cases hg : gridPts with
  | nil => simp [hg] at h
  | cons q₀ rest =>
    simp only [hg] at h
    cases hy : scaledExampleGompertz? expScale q₀ with
    | none => simp [hy] at h
    | some y =>
      simp only [hy] at h
      cases hf : scaledOptimizedMultilogistic? expScale q₀ with
      | none => simp [hf] at h
      | some f =>
        simp only [hf] at h
        have hq₀ : |exampleGompertz q₀ - optimizedMultilogistic q₀| ≤
            ((y.sub f).abs.hi : ℝ) / expScale := by
          have my := mem_scaledExampleGompertz? expScale_pos hy
          have mf := mem_scaledOptimizedMultilogistic? expScale_pos hf
          exact ((ScaledInterval.mem_def expScale _ _).mp
            (ScaledInterval.mem_abs (ScaledInterval.mem_sub my mf))).2
        intro seg hseg
        rw [gridSegs_def, hg, List.tail_cons] at hseg
        exact gridCheckAux_spec expScale_pos rest q₀ (y.sub f).abs.hi hq₀ h seg hseg

end Papers.arxiv_2405_12984
