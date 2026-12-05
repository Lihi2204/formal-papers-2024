module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Sérgio
   Pequito, "Logarithmically Quantized Distributed Optimization over Dynamic Multi-Agent
   Networks", arXiv:2410.20345 (v1), https://arxiv.org/abs/2410.20345. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Logarithmic and Uniform Quantizers and Multiplicative Sector Bounds

Formalization of the scalar logarithmic quantizer `\eqref{eq_quan_log}` and uniform quantizer
$q_u(z) = \rho [z / \rho]$ from Mohammadreza Doostmohammadian and Sérgio Pequito,
*"Logarithmically Quantized Distributed Optimization over Dynamic Multi-Agent Networks"*
(`arXiv:2410.20345v1`), together with exact multiplicative sector bounds, near-zero quantization
error decay, uniform deadzone analysis, and compiling counterexamples to the linear sector bound
stated in the paper.

## Main declarations

- **Nearest-integer rounding**:
  `Papers.«arxiv-2410.20345».IsNearestIntRounding`,
  `Papers.«arxiv-2410.20345».isNearestIntRounding_def`,
  `Papers.«arxiv-2410.20345».isNearestIntRounding_iff`,
  `Papers.«arxiv-2410.20345».nearestInt`,
  `Papers.«arxiv-2410.20345».nearestInt_def`,
  `Papers.«arxiv-2410.20345».isNearestIntRounding_nearestInt`,
  `Papers.«arxiv-2410.20345».nearestInt_eq_of_mem_Ioo`,
  `Papers.«arxiv-2410.20345».nearestInt_eq_zero_of_abs_lt`.
- **Logarithmic quantization**:
  `Papers.«arxiv-2410.20345».logQuantWith`,
  `Papers.«arxiv-2410.20345».logQuant`,
  `Papers.«arxiv-2410.20345».logQuantWith_zero`,
  `Papers.«arxiv-2410.20345».logQuant_zero`,
  `Papers.«arxiv-2410.20345».logQuantWith_neg`,
  `Papers.«arxiv-2410.20345».logQuant_neg`,
  `Papers.«arxiv-2410.20345».logQuantWith_pos_of_pos`,
  `Papers.«arxiv-2410.20345».logQuantWith_neg_of_neg`,
  `Papers.«arxiv-2410.20345».logQuantWith_eq_zero_iff`,
  `Papers.«arxiv-2410.20345».logQuant_eq_zero_iff`,
  `Papers.«arxiv-2410.20345».mul_logQuantWith_nonneg`,
  `Papers.«arxiv-2410.20345».mul_logQuantWith_pos_iff`,
  `Papers.«arxiv-2410.20345».logQuantWith_monotone`,
  `Papers.«arxiv-2410.20345».logQuant_monotone`,
  `Papers.«arxiv-2410.20345».logQuant_eq_exp_of_mem_Ioo`.
- **Multiplicative sector bounds & near-zero error**:
  `Papers.«arxiv-2410.20345».logQuantGainWith`,
  `Papers.«arxiv-2410.20345».logQuantGain`,
  `Papers.«arxiv-2410.20345».logQuantGainWith_mul_self`,
  `Papers.«arxiv-2410.20345».logQuantGainWith_mem_Icc`,
  `Papers.«arxiv-2410.20345».logQuantWith_div_mem_Icc`,
  `Papers.«arxiv-2410.20345».logQuantWith_mul_self_bounds`,
  `Papers.«arxiv-2410.20345».logQuantWith_nonneg_bounds`,
  `Papers.«arxiv-2410.20345».logQuantWith_nonpos_bounds`,
  `Papers.«arxiv-2410.20345».abs_logQuantWith_sub_le`,
  `Papers.«arxiv-2410.20345».tendsto_logQuantWith_sub_zero`.
- **Uniform quantization & deadzone comparison**:
  `Papers.«arxiv-2410.20345».uniQuantWith`,
  `Papers.«arxiv-2410.20345».uniQuant`,
  `Papers.«arxiv-2410.20345».abs_uniQuantWith_sub_le`,
  `Papers.«arxiv-2410.20345».uniQuant_eq_zero_of_abs_lt`,
  `Papers.«arxiv-2410.20345».uniQuant_deadzone_error`.
- **Erratum 1 counterexamples**:
  `Papers.«arxiv-2410.20345».erratum_logQuant_upper_sector_false`,
  `Papers.«arxiv-2410.20345».erratum_logQuant_neg_sector_false`.

## Source correspondence

- Section III.A (`\label{sec_dyn_sol}`, `\eqref{eq_quan_log}`): `IsNearestIntRounding`,
  `nearestInt`, `logQuantWith`, `logQuant`, `logQuantGainWith`, `logQuantGain`, oddness and
  sign-preservation lemmas, `logQuant_monotone`, `logQuantWith_div_mem_Icc`,
  `logQuantWith_mul_self_bounds`, `logQuantWith_nonneg_bounds`, `logQuantWith_nonpos_bounds`,
  `abs_logQuantWith_sub_le`, and `tendsto_logQuantWith_sub_zero`.
- Section IV (`\label{sec_sim}`, uniform quantizer $q_u(z) = \rho [z / \rho]$): `uniQuantWith`,
  `uniQuant`, `abs_uniQuantWith_sub_le`, `uniQuant_eq_zero_of_abs_lt`, and
  `uniQuant_deadzone_error`.

## Formalization notes

- **Erratum 1** (Section III.A, `\eqref{eq_quan_log}`, and Section III.B, `\eqref{eq_Qlmi}`,
  `arXiv:2410.20345v1`): The paper states that the logarithmic quantizer satisfies the linear
  sector inequality $(1 - \rho / 2) z \le q(z) \le (1 + \rho / 2) z$ for $0 < \rho < 2$. This
  inequality fails on the upper bound for $z > 0$ because $\exp(\rho / 2) > 1 + \rho / 2$ for
  all $\rho > 0$ (disproved at $\rho = 1$, $z = \exp(-9 / 20)$ in
  `erratum_logQuant_upper_sector_false`, and for every $\rho > 0$ at $z = \exp(-\rho / 2)$ in
  `erratum_logQuant_upper_sector_false_forall_pos`), and reverses orientation for $z < 0$
  (disproved at $\rho = 1$, $z = -1$ in `erratum_logQuant_neg_sector_false`). The exact sector
  bounds are $\exp(-\rho / 2) z^2 \le z \, q(z) \le \exp(\rho / 2) z^2$
  (`logQuantWith_mul_self_bounds`) and $q(z) / z \in [\exp(-\rho / 2), \exp(\rho / 2)]$ for
  $z \neq 0$ (`logQuantWith_div_mem_Icc`).
-/

@[expose] public section

namespace Papers.arxiv_2410_20345

/-! ### Nearest-integer rounding -/

section Rounding

/-- A rounding map `r : ℝ → ℤ` rounds every real number `u` to an integer within distance
`1 / 2`. -/
def IsNearestIntRounding (r : ℝ → ℤ) : Prop :=
  ∀ u : ℝ, |(r u : ℝ) - u| ≤ 1 / 2

theorem isNearestIntRounding_def (r : ℝ → ℤ) :
    IsNearestIntRounding r = (∀ u : ℝ, |(r u : ℝ) - u| ≤ 1 / 2) := rfl

@[simp, grind =]
theorem isNearestIntRounding_iff {r : ℝ → ℤ} :
    IsNearestIntRounding r ↔ ∀ u : ℝ, |(r u : ℝ) - u| ≤ 1 / 2 := Iff.rfl

/-- Every nearest-integer rounding rule is monotone on `ℝ`. -/
theorem IsNearestIntRounding.monotone {r : ℝ → ℤ} (hr : IsNearestIntRounding r) :
    Monotone r := by
  intro u v huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · by_contra! hgt
    have hcast : (r v : ℝ) + 1 ≤ (r u : ℝ) := by
      exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hu : (r u : ℝ) - u ≤ 1 / 2 := (abs_le.mp (hr u)).2
    have hv : -(1 / 2) ≤ (r v : ℝ) - v := (abs_le.mp (hr v)).1
    linarith

/-- Every nearest-integer rounding rule fixes `0`. -/
theorem IsNearestIntRounding.apply_zero {r : ℝ → ℤ} (hr : IsNearestIntRounding r) :
    r 0 = 0 := by
  have h := hr 0
  rw [sub_zero, abs_le] at h
  have hlt1 : (r 0 : ℝ) < (1 : ℤ) := by
    push_cast
    linarith
  have hgt1 : (-1 : ℤ) < (r 0 : ℝ) := by
    push_cast
    linarith
  have hle : r 0 ≤ 0 := Int.lt_add_one_iff.mp (Int.cast_lt.mp hlt1)
  have hge : 0 ≤ r 0 := Int.add_one_le_iff.mp (Int.cast_lt.mp hgt1)
  exact le_antisymm hle hge

/-- Canonical nearest-integer rounding `u ↦ ⌊u + 1 / 2⌋`, breaking half-integer ties upward. -/
noncomputable def nearestInt (u : ℝ) : ℤ :=
  ⌊u + 1 / 2⌋

theorem nearestInt_def (u : ℝ) : nearestInt u = ⌊u + 1 / 2⌋ := rfl

/-- The canonical rounding function `nearestInt` satisfies `IsNearestIntRounding`. -/
theorem isNearestIntRounding_nearestInt : IsNearestIntRounding nearestInt := by
  intro u
  rw [nearestInt_def, abs_le]
  have hle : (⌊u + 1 / 2⌋ : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have hlt : u + 1 / 2 < (⌊u + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  constructor <;> linarith

/-- `nearestInt` is monotone on `ℝ`. -/
theorem nearestInt_monotone : Monotone nearestInt :=
  isNearestIntRounding_nearestInt.monotone

@[simp]
theorem nearestInt_zero : nearestInt 0 = 0 :=
  isNearestIntRounding_nearestInt.apply_zero

/-- Any point in the open interval `(k - 1 / 2, k + 1 / 2)` rounds to the integer `k`. -/
theorem nearestInt_eq_of_mem_Ioo {u : ℝ} {k : ℤ}
    (hlo : (k : ℝ) - 1 / 2 < u) (hhi : u < (k : ℝ) + 1 / 2) :
    nearestInt u = k := by
  rw [nearestInt_def]
  have hle : (⌊u + 1 / 2⌋ : ℝ) ≤ u + 1 / 2 := Int.floor_le (u + 1 / 2)
  have hlt : u + 1 / 2 < (⌊u + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (u + 1 / 2)
  have h1 : (⌊u + 1 / 2⌋ : ℝ) < (k + 1 : ℤ) := by
    push_cast
    linarith
  have h2 : (k : ℝ) < (⌊u + 1 / 2⌋ + 1 : ℤ) := by
    push_cast
    linarith
  exact le_antisymm
    (Int.lt_add_one_iff.mp (Int.cast_lt.mp h1))
    (Int.lt_add_one_iff.mp (Int.cast_lt.mp h2))

/-- Any real number strictly within `1 / 2` of `0` rounds to `0` under `nearestInt`. -/
theorem nearestInt_eq_zero_of_abs_lt {u : ℝ} (hu : |u| < 1 / 2) :
    nearestInt u = 0 := by
  rw [abs_lt] at hu
  exact nearestInt_eq_of_mem_Ioo (by push_cast; linarith) (by push_cast; linarith)

end Rounding

/-! ### Logarithmic quantizer and basic properties -/

section LogQuant

/-- Logarithmic quantization with level `ρ` parameterized by a nearest-integer rounding rule
`r : ℝ → ℤ`, extended by `0` at `z = 0`. -/
noncomputable def logQuantWith (r : ℝ → ℤ) (ρ z : ℝ) : ℝ :=
  if z = 0 then 0 else Real.sign z * Real.exp (ρ * (r (Real.log |z| / ρ) : ℝ))

theorem logQuantWith_def (r : ℝ → ℤ) (ρ z : ℝ) :
    logQuantWith r ρ z =
      if z = 0 then 0 else Real.sign z * Real.exp (ρ * (r (Real.log |z| / ρ) : ℝ)) := rfl

/-- Canonical logarithmic quantization with level `ρ` using `nearestInt`. -/
noncomputable def logQuant (ρ z : ℝ) : ℝ :=
  logQuantWith nearestInt ρ z

theorem logQuant_def (ρ z : ℝ) : logQuant ρ z = logQuantWith nearestInt ρ z := rfl

/-- Unfolding `logQuantWith` at a nonzero argument `z ≠ 0`. -/
theorem logQuantWith_apply_of_ne_zero (r : ℝ → ℤ) (ρ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    logQuantWith r ρ z = Real.sign z * Real.exp (ρ * (r (Real.log |z| / ρ) : ℝ)) := by
  rw [logQuantWith_def, ite_eq_right_iff]
  exact fun h => (hz h).elim

/-- Unfolding `logQuant` at a nonzero argument `z ≠ 0`. -/
theorem logQuant_apply_of_ne_zero (ρ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    logQuant ρ z = Real.sign z * Real.exp (ρ * (nearestInt (Real.log |z| / ρ) : ℝ)) :=
  logQuantWith_apply_of_ne_zero nearestInt ρ hz

@[simp]
theorem logQuantWith_zero (r : ℝ → ℤ) (ρ : ℝ) : logQuantWith r ρ 0 = 0 := by
  rw [logQuantWith_def, ite_eq_left_iff]
  exact fun h => (h rfl).elim

@[simp]
theorem logQuant_zero (ρ : ℝ) : logQuant ρ 0 = 0 :=
  logQuantWith_zero nearestInt ρ

/-- `logQuantWith r ρ` is an odd function on `ℝ`. -/
theorem logQuantWith_neg (r : ℝ → ℤ) (ρ z : ℝ) :
    logQuantWith r ρ (-z) = -logQuantWith r ρ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [logQuantWith_apply_of_ne_zero r ρ hnz, logQuantWith_apply_of_ne_zero r ρ hz,
      Real.sign_neg, abs_neg, neg_mul]

/-- `logQuant ρ` is an odd function on `ℝ`. -/
theorem logQuant_neg (ρ z : ℝ) : logQuant ρ (-z) = -logQuant ρ z :=
  logQuantWith_neg nearestInt ρ z

/-- `logQuantWith r ρ` maps positive inputs to positive outputs. -/
theorem logQuantWith_pos_of_pos {r : ℝ → ℤ} {ρ z : ℝ} (hz : 0 < z) :
    0 < logQuantWith r ρ z := by
  rw [logQuantWith_apply_of_ne_zero r ρ hz.ne', Real.sign_of_pos hz, one_mul]
  exact Real.exp_pos _

/-- `logQuant ρ` maps positive inputs to positive outputs. -/
theorem logQuant_pos_of_pos {ρ z : ℝ} (hz : 0 < z) : 0 < logQuant ρ z :=
  logQuantWith_pos_of_pos hz

/-- `logQuantWith r ρ` maps negative inputs to negative outputs. -/
theorem logQuantWith_neg_of_neg {r : ℝ → ℤ} {ρ z : ℝ} (hz : z < 0) :
    logQuantWith r ρ z < 0 := by
  rw [logQuantWith_apply_of_ne_zero r ρ hz.ne, Real.sign_of_neg hz]
  linarith [Real.exp_pos (ρ * (r (Real.log |z| / ρ) : ℝ))]

/-- `logQuant ρ` maps negative inputs to negative outputs. -/
theorem logQuant_neg_of_neg {ρ z : ℝ} (hz : z < 0) : logQuant ρ z < 0 :=
  logQuantWith_neg_of_neg hz

/-- `logQuantWith r ρ z` vanishes if and only if `z = 0`. -/
@[simp]
theorem logQuantWith_eq_zero_iff {r : ℝ → ℤ} {ρ z : ℝ} :
    logQuantWith r ρ z = 0 ↔ z = 0 := by
  constructor
  · intro h
    obtain hn | rfl | hp := lt_trichotomy z 0
    · exact ((logQuantWith_neg_of_neg hn).ne h).elim
    · rfl
    · exact ((logQuantWith_pos_of_pos hp).ne' h).elim
  · rintro rfl
    exact logQuantWith_zero r ρ

/-- `logQuant ρ z` vanishes if and only if `z = 0`. -/
@[simp]
theorem logQuant_eq_zero_iff {ρ z : ℝ} : logQuant ρ z = 0 ↔ z = 0 :=
  logQuantWith_eq_zero_iff

/-- Strong sign preservation: `z * logQuantWith r ρ z ≥ 0` for all `z : ℝ`. -/
theorem mul_logQuantWith_nonneg (r : ℝ → ℤ) (ρ z : ℝ) :
    0 ≤ z * logQuantWith r ρ z := by
  obtain hn | rfl | hp := lt_trichotomy z 0
  · exact mul_nonneg_of_nonpos_of_nonpos hn.le (logQuantWith_neg_of_neg hn).le
  · simp
  · exact mul_nonneg hp.le (logQuantWith_pos_of_pos hp).le

/-- Strong sign preservation: `z * logQuant ρ z ≥ 0` for all `z : ℝ`. -/
theorem mul_logQuant_nonneg (ρ z : ℝ) : 0 ≤ z * logQuant ρ z :=
  mul_logQuantWith_nonneg nearestInt ρ z

/-- Strict sign preservation away from the origin: `0 < z * logQuantWith r ρ z ↔ z ≠ 0`. -/
theorem mul_logQuantWith_pos_iff {r : ℝ → ℤ} {ρ z : ℝ} :
    0 < z * logQuantWith r ρ z ↔ z ≠ 0 := by
  constructor
  · intro h hz
    subst hz
    simp at h
  · intro hz
    obtain hn | hp := hz.lt_or_gt
    · exact mul_pos_of_neg_of_neg hn (logQuantWith_neg_of_neg hn)
    · exact mul_pos hp (logQuantWith_pos_of_pos hp)

/-- Strict sign preservation away from the origin: `0 < z * logQuant ρ z ↔ z ≠ 0`. -/
theorem mul_logQuant_pos_iff {ρ z : ℝ} : 0 < z * logQuant ρ z ↔ z ≠ 0 :=
  mul_logQuantWith_pos_iff

private theorem logQuantWith_monotone_of_pos {r : ℝ → ℤ} (hr : IsNearestIntRounding r)
    {ρ x y : ℝ} (hρ : 0 < ρ) (hx : 0 < x) (hxy : x ≤ y) :
    logQuantWith r ρ x ≤ logQuantWith r ρ y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  rw [logQuantWith_apply_of_ne_zero r ρ hx.ne', logQuantWith_apply_of_ne_zero r ρ hy.ne',
    Real.sign_of_pos hx, Real.sign_of_pos hy, one_mul, one_mul, abs_of_pos hx, abs_of_pos hy]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hρ.le)
  exact Int.cast_le.mpr (hr.monotone (div_le_div_of_nonneg_right (Real.log_le_log hx hxy) hρ.le))

/-- `logQuantWith r ρ` is monotone on `ℝ` whenever `r` is a nearest-integer rounding rule and
`0 < ρ`. -/
theorem logQuantWith_monotone {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ : ℝ} (hρ : 0 < ρ) :
    Monotone (logQuantWith r ρ) := by
  intro x y hxy
  obtain hxn | rfl | hxp := lt_trichotomy x 0
  · obtain hyn | rfl | hyp := lt_trichotomy y 0
    · have hneg := logQuantWith_monotone_of_pos hr hρ (neg_pos.mpr hyn) (neg_le_neg hxy)
      rw [logQuantWith_neg, logQuantWith_neg] at hneg
      linarith
    · rw [logQuantWith_zero]
      exact (logQuantWith_neg_of_neg hxn).le
    · exact le_trans (logQuantWith_neg_of_neg hxn).le (logQuantWith_pos_of_pos hyp).le
  · obtain hyn | rfl | hyp := lt_trichotomy y 0
    · linarith
    · exact le_rfl
    · rw [logQuantWith_zero]
      exact (logQuantWith_pos_of_pos hyp).le
  · exact logQuantWith_monotone_of_pos hr hρ hxp hxy

/-- The canonical logarithmic quantizer `logQuant ρ` is monotone on `ℝ` for every `0 < ρ`. -/
theorem logQuant_monotone {ρ : ℝ} (hρ : 0 < ρ) : Monotone (logQuant ρ) :=
  logQuantWith_monotone isNearestIntRounding_nearestInt hρ

/-- On the open logarithmic quantization bin `(exp ((k - 1 / 2) * ρ), exp ((k + 1 / 2) * ρ))`,
`logQuant ρ` takes the constant value `exp (k * ρ)`. -/
theorem logQuant_eq_exp_of_mem_Ioo {ρ z : ℝ} {k : ℤ} (hρ : 0 < ρ)
    (hlo : Real.exp (((k : ℝ) - 1 / 2) * ρ) < z)
    (hhi : z < Real.exp (((k : ℝ) + 1 / 2) * ρ)) :
    logQuant ρ z = Real.exp ((k : ℝ) * ρ) := by
  have hz : 0 < z := lt_trans (Real.exp_pos _) hlo
  have hlog_lo : ((k : ℝ) - 1 / 2) * ρ < Real.log z := by
    rw [← Real.log_exp (((k : ℝ) - 1 / 2) * ρ)]
    exact Real.log_lt_log (Real.exp_pos _) hlo
  have hlog_hi : Real.log z < ((k : ℝ) + 1 / 2) * ρ := by
    rw [← Real.log_exp (((k : ℝ) + 1 / 2) * ρ)]
    exact Real.log_lt_log hz hhi
  have hdiv_lo : (k : ℝ) - 1 / 2 < Real.log z / ρ := by
    rw [lt_div_iff₀ hρ]
    exact hlog_lo
  have hdiv_hi : Real.log z / ρ < (k : ℝ) + 1 / 2 := by
    rw [div_lt_iff₀ hρ]
    exact hlog_hi
  rw [logQuant_def, logQuantWith_apply_of_ne_zero nearestInt ρ hz.ne',
    Real.sign_of_pos hz, one_mul, abs_of_pos hz,
    nearestInt_eq_of_mem_Ioo hdiv_lo hdiv_hi, mul_comm]

end LogQuant

/-! ### Multiplicative sector bounds and near-zero quantization error -/

section SectorBounds

private theorem sign_mul_abs (z : ℝ) : Real.sign z * |z| = z := by
  obtain hn | rfl | hp := lt_trichotomy z 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]
    ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp, one_mul]

/-- Effective multiplicative sector gain `ξ(z)` of `logQuantWith r ρ`, equal to
`logQuantWith r ρ z / z` for `z ≠ 0` and `1` at `z = 0`. -/
noncomputable def logQuantGainWith (r : ℝ → ℤ) (ρ z : ℝ) : ℝ :=
  if z = 0 then 1 else logQuantWith r ρ z / z

theorem logQuantGainWith_def (r : ℝ → ℤ) (ρ z : ℝ) :
    logQuantGainWith r ρ z = if z = 0 then 1 else logQuantWith r ρ z / z := rfl

/-- Canonical effective multiplicative sector gain of `logQuant ρ`. -/
noncomputable def logQuantGain (ρ z : ℝ) : ℝ :=
  logQuantGainWith nearestInt ρ z

theorem logQuantGain_def (ρ z : ℝ) : logQuantGain ρ z = logQuantGainWith nearestInt ρ z := rfl

theorem logQuantGainWith_apply_of_ne_zero (r : ℝ → ℤ) (ρ : ℝ) {z : ℝ} (hz : z ≠ 0) :
    logQuantGainWith r ρ z = logQuantWith r ρ z / z := by
  rw [logQuantGainWith_def, ite_eq_right_iff]
  exact fun h => (hz h).elim

@[simp]
theorem logQuantGainWith_zero (r : ℝ → ℤ) (ρ : ℝ) : logQuantGainWith r ρ 0 = 1 := by
  rw [logQuantGainWith_def, ite_eq_left_iff]
  exact fun h => (h rfl).elim

@[simp]
theorem logQuantGain_zero (ρ : ℝ) : logQuantGain ρ 0 = 1 :=
  logQuantGainWith_zero nearestInt ρ

/-- Linearization identity `logQuantGainWith r ρ z * z = logQuantWith r ρ z` for all `z : ℝ`. -/
theorem logQuantGainWith_mul_self (r : ℝ → ℤ) (ρ z : ℝ) :
    logQuantGainWith r ρ z * z = logQuantWith r ρ z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [logQuantGainWith_apply_of_ne_zero r ρ hz, div_mul_cancel₀ _ hz]

/-- Linearization identity `logQuantGain ρ z * z = logQuant ρ z` for all `z : ℝ`. -/
theorem logQuantGain_mul_self (ρ z : ℝ) :
    logQuantGain ρ z * z = logQuant ρ z :=
  logQuantGainWith_mul_self nearestInt ρ z

private theorem logQuantWith_div_eq_exp (r : ℝ → ℤ) {ρ z : ℝ} (hρ : ρ ≠ 0) (hz : z ≠ 0) :
    logQuantWith r ρ z / z =
      Real.exp (ρ * ((r (Real.log |z| / ρ) : ℝ) - Real.log |z| / ρ)) := by
  have habs : 0 < |z| := abs_pos.mpr hz
  have hsign : Real.sign z ≠ 0 := mt Real.sign_eq_zero_iff.mp hz
  calc
    logQuantWith r ρ z / z
        = (Real.sign z * Real.exp (ρ * (r (Real.log |z| / ρ) : ℝ))) /
            (Real.sign z * |z|) := by
          rw [logQuantWith_apply_of_ne_zero r ρ hz, sign_mul_abs]
    _ = Real.exp (ρ * (r (Real.log |z| / ρ) : ℝ)) / |z| :=
          mul_div_mul_left _ _ hsign
    _ = Real.exp (ρ * (r (Real.log |z| / ρ) : ℝ)) / Real.exp (Real.log |z|) := by
          rw [Real.exp_log habs]
    _ = Real.exp (ρ * (r (Real.log |z| / ρ) : ℝ) - Real.log |z|) :=
          (Real.exp_sub _ _).symm
    _ = Real.exp (ρ * ((r (Real.log |z| / ρ) : ℝ) - Real.log |z| / ρ)) := by
          congr 1
          rw [mul_sub, mul_div_cancel₀ _ hρ]

/-- Exact multiplicative ratio sector bound for nonzero inputs:
`logQuantWith r ρ z / z ∈ [exp (-ρ / 2), exp (ρ / 2)]`. -/
theorem logQuantWith_div_mem_Icc {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ z : ℝ}
    (hρ : 0 < ρ) (hz : z ≠ 0) :
    logQuantWith r ρ z / z ∈ Set.Icc (Real.exp (-ρ / 2)) (Real.exp (ρ / 2)) := by
  rw [logQuantWith_div_eq_exp r hρ.ne' hz, Set.mem_Icc]
  have hround := abs_le.mp (hr (Real.log |z| / ρ))
  constructor
  · refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hround.1 hρ.le
    linarith
  · refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hround.2 hρ.le
    linarith

/-- Exact multiplicative ratio sector bound for `logQuant ρ` at nonzero inputs. -/
theorem logQuant_div_mem_Icc {ρ z : ℝ} (hρ : 0 < ρ) (hz : z ≠ 0) :
    logQuant ρ z / z ∈ Set.Icc (Real.exp (-ρ / 2)) (Real.exp (ρ / 2)) :=
  logQuantWith_div_mem_Icc isNearestIntRounding_nearestInt hρ hz

/-- Global sector containment `logQuantGainWith r ρ z ∈ [exp (-ρ / 2), exp (ρ / 2)]` for all
`z : ℝ`. -/
theorem logQuantGainWith_mem_Icc {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ : ℝ}
    (hρ : 0 < ρ) (z : ℝ) :
    logQuantGainWith r ρ z ∈ Set.Icc (Real.exp (-ρ / 2)) (Real.exp (ρ / 2)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [logQuantGainWith_zero, Set.mem_Icc]
    exact ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp (by linarith)⟩
  · rw [logQuantGainWith_apply_of_ne_zero r ρ hz]
    exact logQuantWith_div_mem_Icc hr hρ hz

/-- Global sector containment `logQuantGain ρ z ∈ [exp (-ρ / 2), exp (ρ / 2)]` for all `z : ℝ`. -/
theorem logQuantGain_mem_Icc {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    logQuantGain ρ z ∈ Set.Icc (Real.exp (-ρ / 2)) (Real.exp (ρ / 2)) :=
  logQuantGainWith_mem_Icc isNearestIntRounding_nearestInt hρ z

/-- Positivity of the effective sector gain `logQuantGainWith r ρ z` for all `z : ℝ`. -/
theorem logQuantGainWith_pos {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ : ℝ}
    (hρ : 0 < ρ) (z : ℝ) :
    0 < logQuantGainWith r ρ z :=
  lt_of_lt_of_le (Real.exp_pos _) (logQuantGainWith_mem_Icc hr hρ z).1

/-- Positivity of the canonical effective sector gain `logQuantGain ρ z` for all `z : ℝ`. -/
theorem logQuantGain_pos {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    0 < logQuantGain ρ z :=
  logQuantGainWith_pos isNearestIntRounding_nearestInt hρ z

private theorem one_sub_half_le_exp_neg_half (ρ : ℝ) :
    1 - ρ / 2 ≤ Real.exp (-ρ / 2) := by
  linarith [Real.add_one_le_exp (-ρ / 2)]

/-- Quadratic multiplicative sector bounds for `logQuantWith r ρ` valid for all `z : ℝ` and
`0 < ρ`:
`(1 - ρ / 2) * z ^ 2 ≤ exp (-ρ / 2) * z ^ 2 ≤ z * logQuantWith r ρ z ≤ exp (ρ / 2) * z ^ 2`. -/
theorem logQuantWith_mul_self_bounds {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ : ℝ}
    (hρ : 0 < ρ) (z : ℝ) :
    (1 - ρ / 2) * z ^ 2 ≤ Real.exp (-ρ / 2) * z ^ 2 ∧
      Real.exp (-ρ / 2) * z ^ 2 ≤ z * logQuantWith r ρ z ∧
      z * logQuantWith r ρ z ≤ Real.exp (ρ / 2) * z ^ 2 := by
  have hgain := logQuantGainWith_mem_Icc hr hρ z
  have hsq : 0 ≤ z ^ 2 := sq_nonneg z
  have hprod : z * logQuantWith r ρ z = logQuantGainWith r ρ z * z ^ 2 := by
    rw [← logQuantGainWith_mul_self r ρ z]
    ring
  rw [hprod]
  exact ⟨mul_le_mul_of_nonneg_right (one_sub_half_le_exp_neg_half ρ) hsq,
    mul_le_mul_of_nonneg_right hgain.1 hsq,
    mul_le_mul_of_nonneg_right hgain.2 hsq⟩

/-- Quadratic multiplicative sector bounds for `logQuant ρ` valid for all `z : ℝ` and `0 < ρ`. -/
theorem logQuant_mul_self_bounds {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    (1 - ρ / 2) * z ^ 2 ≤ Real.exp (-ρ / 2) * z ^ 2 ∧
      Real.exp (-ρ / 2) * z ^ 2 ≤ z * logQuant ρ z ∧
      z * logQuant ρ z ≤ Real.exp (ρ / 2) * z ^ 2 :=
  logQuantWith_mul_self_bounds isNearestIntRounding_nearestInt hρ z

/-- Sector bounds for `logQuantWith r ρ` on nonnegative inputs `0 ≤ z`. -/
theorem logQuantWith_nonneg_bounds {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ z : ℝ}
    (hρ : 0 < ρ) (hz : 0 ≤ z) :
    (1 - ρ / 2) * z ≤ Real.exp (-ρ / 2) * z ∧
      Real.exp (-ρ / 2) * z ≤ logQuantWith r ρ z ∧
      logQuantWith r ρ z ≤ Real.exp (ρ / 2) * z := by
  have hgain := logQuantGainWith_mem_Icc hr hρ z
  rw [← logQuantGainWith_mul_self r ρ z]
  exact ⟨mul_le_mul_of_nonneg_right (one_sub_half_le_exp_neg_half ρ) hz,
    mul_le_mul_of_nonneg_right hgain.1 hz,
    mul_le_mul_of_nonneg_right hgain.2 hz⟩

/-- Sector bounds for `logQuant ρ` on nonnegative inputs `0 ≤ z`. -/
theorem logQuant_nonneg_bounds {ρ z : ℝ} (hρ : 0 < ρ) (hz : 0 ≤ z) :
    (1 - ρ / 2) * z ≤ Real.exp (-ρ / 2) * z ∧
      Real.exp (-ρ / 2) * z ≤ logQuant ρ z ∧
      logQuant ρ z ≤ Real.exp (ρ / 2) * z :=
  logQuantWith_nonneg_bounds isNearestIntRounding_nearestInt hρ hz

/-- Sector bounds for `logQuantWith r ρ` on nonpositive inputs `z ≤ 0`. -/
theorem logQuantWith_nonpos_bounds {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ z : ℝ}
    (hρ : 0 < ρ) (hz : z ≤ 0) :
    Real.exp (ρ / 2) * z ≤ logQuantWith r ρ z ∧
      logQuantWith r ρ z ≤ Real.exp (-ρ / 2) * z ∧
      Real.exp (-ρ / 2) * z ≤ (1 - ρ / 2) * z := by
  have hgain := logQuantGainWith_mem_Icc hr hρ z
  rw [← logQuantGainWith_mul_self r ρ z]
  exact ⟨mul_le_mul_of_nonpos_right hgain.2 hz,
    mul_le_mul_of_nonpos_right hgain.1 hz,
    mul_le_mul_of_nonpos_right (one_sub_half_le_exp_neg_half ρ) hz⟩

/-- Sector bounds for `logQuant ρ` on nonpositive inputs `z ≤ 0`. -/
theorem logQuant_nonpos_bounds {ρ z : ℝ} (hρ : 0 < ρ) (hz : z ≤ 0) :
    Real.exp (ρ / 2) * z ≤ logQuant ρ z ∧
      logQuant ρ z ≤ Real.exp (-ρ / 2) * z ∧
      Real.exp (-ρ / 2) * z ≤ (1 - ρ / 2) * z :=
  logQuantWith_nonpos_bounds isNearestIntRounding_nearestInt hρ hz

/-- Linear relative error bound for `logQuantWith r ρ`:
`|logQuantWith r ρ z - z| ≤ (exp (ρ / 2) - 1) * |z|` for all `z : ℝ`. -/
theorem abs_logQuantWith_sub_le {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ : ℝ}
    (hρ : 0 < ρ) (z : ℝ) :
    |logQuantWith r ρ z - z| ≤ (Real.exp (ρ / 2) - 1) * |z| := by
  have hgain := logQuantGainWith_mem_Icc hr hρ z
  have hcosh : 2 ≤ Real.exp (ρ / 2) + Real.exp (-ρ / 2) := by
    linarith [Real.add_one_le_exp (ρ / 2), Real.add_one_le_exp (-ρ / 2)]
  have hdiff : |logQuantGainWith r ρ z - 1| ≤ Real.exp (ρ / 2) - 1 := by
    rw [abs_le]
    constructor <;> linarith [hgain.1, hgain.2]
  have hfactor : logQuantWith r ρ z - z = (logQuantGainWith r ρ z - 1) * z := by
    rw [← logQuantGainWith_mul_self r ρ z]
    ring
  rw [hfactor, abs_mul]
  exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg z)

/-- Linear relative error bound for `logQuant ρ`:
`|logQuant ρ z - z| ≤ (exp (ρ / 2) - 1) * |z|` for all `z : ℝ`. -/
theorem abs_logQuant_sub_le {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    |logQuant ρ z - z| ≤ (Real.exp (ρ / 2) - 1) * |z| :=
  abs_logQuantWith_sub_le isNearestIntRounding_nearestInt hρ z

/-- The logarithmic quantization error `logQuantWith r ρ z - z` converges to `0` as `z → 0`. -/
theorem tendsto_logQuantWith_sub_zero {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ : ℝ}
    (hρ : 0 < ρ) :
    Filter.Tendsto (fun z => logQuantWith r ρ z - z) (nhds 0) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC : 0 < Real.exp (ρ / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hρ))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hC)] with z hz
  rw [Metric.mem_ball] at hz
  rw [Real.dist_eq, sub_zero] at hz ⊢
  calc
    |logQuantWith r ρ z - z| ≤ (Real.exp (ρ / 2) - 1) * |z| :=
      abs_logQuantWith_sub_le hr hρ z
    _ < (Real.exp (ρ / 2) - 1) * (ε / (Real.exp (ρ / 2) - 1)) :=
      mul_lt_mul_of_pos_left hz hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- The canonical logarithmic quantization error `logQuant ρ z - z` converges to `0` as `z → 0`. -/
theorem tendsto_logQuant_sub_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Filter.Tendsto (fun z => logQuant ρ z - z) (nhds 0) (nhds 0) :=
  tendsto_logQuantWith_sub_zero isNearestIntRounding_nearestInt hρ

/-- `logQuantWith r ρ` is continuous at `0`. -/
theorem continuousAt_logQuantWith_zero {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ContinuousAt (logQuantWith r ρ) 0 := by
  rw [ContinuousAt, logQuantWith_zero]
  have h := (tendsto_logQuantWith_sub_zero hr hρ).add Filter.tendsto_id
  simpa using h

/-- `logQuant ρ` is continuous at `0`. -/
theorem continuousAt_logQuant_zero {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousAt (logQuant ρ) 0 :=
  continuousAt_logQuantWith_zero isNearestIntRounding_nearestInt hρ

end SectorBounds

/-! ### Uniform quantizer and deadzone comparison -/

section UniQuant

/-- Uniform quantization with quantization step `ρ` parameterized by a nearest-integer rounding
rule `r : ℝ → ℤ`. -/
noncomputable def uniQuantWith (r : ℝ → ℤ) (ρ z : ℝ) : ℝ :=
  ρ * (r (z / ρ) : ℝ)

theorem uniQuantWith_def (r : ℝ → ℤ) (ρ z : ℝ) :
    uniQuantWith r ρ z = ρ * (r (z / ρ) : ℝ) := rfl

/-- Canonical uniform quantization with quantization step `ρ` using `nearestInt`. -/
noncomputable def uniQuant (ρ z : ℝ) : ℝ :=
  uniQuantWith nearestInt ρ z

theorem uniQuant_def (ρ z : ℝ) : uniQuant ρ z = uniQuantWith nearestInt ρ z := rfl

theorem uniQuantWith_zero {r : ℝ → ℤ} (hr : IsNearestIntRounding r) (ρ : ℝ) :
    uniQuantWith r ρ 0 = 0 := by
  rw [uniQuantWith_def, zero_div, hr.apply_zero, Int.cast_zero, mul_zero]

@[simp]
theorem uniQuant_zero (ρ : ℝ) : uniQuant ρ 0 = 0 :=
  uniQuantWith_zero isNearestIntRounding_nearestInt ρ

/-- `uniQuantWith r ρ` is monotone on `ℝ` whenever `r` is a nearest-integer rounding rule and
`0 < ρ`. -/
theorem uniQuantWith_monotone {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ : ℝ} (hρ : 0 < ρ) :
    Monotone (uniQuantWith r ρ) := by
  intro x y hxy
  rw [uniQuantWith_def, uniQuantWith_def]
  exact mul_le_mul_of_nonneg_left
    (Int.cast_le.mpr (hr.monotone (div_le_div_of_nonneg_right hxy hρ.le))) hρ.le

/-- `uniQuant ρ` is monotone on `ℝ` for every `0 < ρ`. -/
theorem uniQuant_monotone {ρ : ℝ} (hρ : 0 < ρ) : Monotone (uniQuant ρ) :=
  uniQuantWith_monotone isNearestIntRounding_nearestInt hρ

/-- Uniform additive quantization error bound `|uniQuantWith r ρ z - z| ≤ ρ / 2`. -/
theorem abs_uniQuantWith_sub_le {r : ℝ → ℤ} (hr : IsNearestIntRounding r) {ρ : ℝ}
    (hρ : 0 < ρ) (z : ℝ) :
    |uniQuantWith r ρ z - z| ≤ ρ / 2 := by
  have hfactor : uniQuantWith r ρ z - z = ρ * ((r (z / ρ) : ℝ) - z / ρ) := by
    rw [uniQuantWith_def, mul_sub, mul_div_cancel₀ z hρ.ne']
  rw [hfactor, abs_mul, abs_of_pos hρ]
  have hmul := mul_le_mul_of_nonneg_left (hr (z / ρ)) hρ.le
  linarith

/-- Uniform additive quantization error bound `|uniQuant ρ z - z| ≤ ρ / 2`. -/
theorem abs_uniQuant_sub_le {ρ : ℝ} (hρ : 0 < ρ) (z : ℝ) :
    |uniQuant ρ z - z| ≤ ρ / 2 :=
  abs_uniQuantWith_sub_le isNearestIntRounding_nearestInt hρ z

/-- On the open uniform quantization bin `((k - 1 / 2) * ρ, (k + 1 / 2) * ρ)`, `uniQuant ρ` takes
the constant value `k * ρ`. -/
theorem uniQuant_eq_mul_of_mem_Ioo {ρ z : ℝ} {k : ℤ} (hρ : 0 < ρ)
    (hlo : ((k : ℝ) - 1 / 2) * ρ < z) (hhi : z < ((k : ℝ) + 1 / 2) * ρ) :
    uniQuant ρ z = (k : ℝ) * ρ := by
  have hdiv_lo : (k : ℝ) - 1 / 2 < z / ρ := by
    rw [lt_div_iff₀ hρ]
    exact hlo
  have hdiv_hi : z / ρ < (k : ℝ) + 1 / 2 := by
    rw [div_lt_iff₀ hρ]
    exact hhi
  rw [uniQuant_def, uniQuantWith_def, nearestInt_eq_of_mem_Ioo hdiv_lo hdiv_hi, mul_comm]

/-- Deadzone of the uniform quantizer: `uniQuant ρ z = 0` whenever `|z| < ρ / 2`. -/
theorem uniQuant_eq_zero_of_abs_lt {ρ z : ℝ} (hρ : 0 < ρ) (hz : |z| < ρ / 2) :
    uniQuant ρ z = 0 := by
  rw [abs_lt] at hz
  have h := uniQuant_eq_mul_of_mem_Ioo (z := z) (k := 0) hρ
    (by push_cast; linarith) (by push_cast; linarith)
  simpa using h

/-- Deadzone error comparison near the origin: for `0 < ε < ρ / 2`, uniform quantization incurs
100% error `|uniQuant ρ ε - ε| = ε`, whereas logarithmic quantization satisfies
`|logQuant ρ ε - ε| ≤ (exp (ρ / 2) - 1) * ε`. -/
theorem uniQuant_deadzone_error {ρ ε : ℝ} (hρ : 0 < ρ) (hε_pos : 0 < ε) (hε_lt : ε < ρ / 2) :
    |uniQuant ρ ε - ε| = ε ∧ |logQuant ρ ε - ε| ≤ (Real.exp (ρ / 2) - 1) * ε := by
  have habs : |ε| = ε := abs_of_pos hε_pos
  refine ⟨?_, ?_⟩
  · rw [uniQuant_eq_zero_of_abs_lt hρ (habs.symm ▸ hε_lt), zero_sub, abs_neg, habs]
  · simpa [habs] using abs_logQuant_sub_le hρ ε

end UniQuant

/-! ### Erratum 1 counterexamples to the stated linear sector bound -/

section Errata

/-- Disproof of the stated upper sector bound `q(z) ≤ (1 + ρ / 2) * z` for any nearest-integer
rounding rule at `ρ = 1` and `z = exp (-9 / 20)`. -/
theorem erratum_logQuantWith_upper_sector_false {r : ℝ → ℤ} (hr : IsNearestIntRounding r) :
    let ρ : ℝ := 1
    let z : ℝ := Real.exp (-9 / 20)
    (0 < ρ ∧ ρ < 2) ∧ 0 < z ∧
      r (Real.log |z| / ρ) = 0 ∧
      logQuantWith r ρ z = 1 ∧
      (1 + ρ / 2) * z < logQuantWith r ρ z := by
  dsimp only
  have hz_pos : 0 < Real.exp (-9 / 20) := Real.exp_pos _
  have hlog : Real.log |Real.exp (-9 / 20)| / (1 : ℝ) = -9 / 20 := by
    rw [abs_of_pos hz_pos, Real.log_exp, div_one]
  have hr0 : r (Real.log |Real.exp (-9 / 20)| / (1 : ℝ)) = 0 := by
    rw [hlog]
    have h := abs_le.mp (hr (-9 / 20))
    have hlt1 : (r (-9 / 20) : ℝ) < (1 : ℤ) := by
      push_cast
      linarith
    have hgt1 : (-1 : ℤ) < (r (-9 / 20) : ℝ) := by
      push_cast
      linarith
    exact le_antisymm
      (Int.lt_add_one_iff.mp (Int.cast_lt.mp hlt1))
      (Int.add_one_le_iff.mp (Int.cast_lt.mp hgt1))
  have hq : logQuantWith r 1 (Real.exp (-9 / 20)) = 1 := by
    rw [logQuantWith_apply_of_ne_zero r 1 hz_pos.ne', Real.sign_of_pos hz_pos, one_mul, hr0,
      Int.cast_zero, mul_zero, Real.exp_zero]
  have hexp : (3 / 2 : ℝ) < Real.exp (9 / 20) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20) 3
    norm_num [Finset.sum_range_succ] at hsum
    linarith
  have hprod : Real.exp (9 / 20) * Real.exp (-9 / 20) = 1 := by
    rw [← Real.exp_add]
    norm_num
  refine ⟨by norm_num, hz_pos, hr0, hq, ?_⟩
  rw [hq]
  have hmul := mul_lt_mul_of_pos_right hexp hz_pos
  linarith

/-- Disproof of the stated upper sector bound `q(z) ≤ (1 + ρ / 2) * z` at `ρ = 1` and
`z = exp (-9 / 20)` for the canonical logarithmic quantizer `logQuant`. -/
theorem erratum_logQuant_upper_sector_false :
    let ρ : ℝ := 1
    let z : ℝ := Real.exp (-9 / 20)
    (0 < ρ ∧ ρ < 2) ∧ 0 < z ∧
      nearestInt (Real.log |z| / ρ) = 0 ∧
      logQuant ρ z = 1 ∧
      (1 + ρ / 2) * z < logQuant ρ z :=
  erratum_logQuantWith_upper_sector_false isNearestIntRounding_nearestInt

/-- Universal failure of the upper linear sector bound for every `ρ > 0`: at `z = exp (-ρ / 2)`,
`logQuant ρ z = 1 > (1 + ρ / 2) * z`. -/
theorem erratum_logQuant_upper_sector_false_forall_pos {ρ : ℝ} (hρ : 0 < ρ) :
    let z : ℝ := Real.exp (-ρ / 2)
    0 < z ∧ logQuant ρ z = 1 ∧ (1 + ρ / 2) * z < logQuant ρ z := by
  dsimp only
  have hz_pos : 0 < Real.exp (-ρ / 2) := Real.exp_pos _
  have hlog : Real.log |Real.exp (-ρ / 2)| / ρ = -1 / 2 := by
    rw [abs_of_pos hz_pos, Real.log_exp]
    field_simp [hρ.ne']
  have hn0 : nearestInt (-1 / 2 : ℝ) = 0 := by
    rw [nearestInt_def]
    norm_num
  have hq : logQuant ρ (Real.exp (-ρ / 2)) = 1 := by
    rw [logQuant_def, logQuantWith_apply_of_ne_zero nearestInt ρ hz_pos.ne',
      Real.sign_of_pos hz_pos, one_mul, hlog, hn0, Int.cast_zero, mul_zero, Real.exp_zero]
  have hexp : 1 + ρ / 2 < Real.exp (ρ / 2) := by
    linarith [Real.add_one_lt_exp (half_pos hρ).ne']
  have hsum : ρ / 2 + -ρ / 2 = 0 := by ring
  have hprod : Real.exp (ρ / 2) * Real.exp (-ρ / 2) = 1 := by
    rw [← Real.exp_add, hsum, Real.exp_zero]
  refine ⟨hz_pos, hq, ?_⟩
  rw [hq]
  have hmul := mul_lt_mul_of_pos_right hexp hz_pos
  linarith

/-- Disproof of the stated sign-unaware sector bound `(1 - ρ / 2) * z ≤ q(z)` on negative inputs
at `ρ = 1` and `z = -1`, where `logQuant 1 (-1) = -1 < -1 / 2 = (1 - 1 / 2) * (-1)`. -/
theorem erratum_logQuant_neg_sector_false :
    let ρ : ℝ := 1
    let z : ℝ := -1
    (0 < ρ ∧ ρ < 2) ∧ z < 0 ∧ logQuant ρ z < (1 - ρ / 2) * z := by
  dsimp only
  have hq : logQuant 1 (-1) = -1 := by
    rw [logQuant_def, logQuantWith_apply_of_ne_zero nearestInt 1 (by norm_num),
      Real.sign_of_neg (by norm_num)]
    norm_num
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [hq]
  norm_num

/-- Negation of the universally quantified positive-orthant linear sector bound. -/
theorem not_forall_logQuant_sector_bound_pos :
    ¬ (∀ ρ z : ℝ, 0 < ρ → ρ < 2 → 0 < z →
      (1 - ρ / 2) * z ≤ logQuant ρ z ∧ logQuant ρ z ≤ (1 + ρ / 2) * z) := by
  intro h
  obtain ⟨⟨hρ0, hρ2⟩, hz0, _, _, hgt⟩ := erratum_logQuant_upper_sector_false
  linarith [(h 1 (Real.exp (-9 / 20)) hρ0 hρ2 hz0).2]

/-- Negation of the universally quantified negative-orthant linear sector bound. -/
theorem not_forall_logQuant_sector_bound_neg :
    ¬ (∀ ρ z : ℝ, 0 < ρ → ρ < 2 → z < 0 →
      (1 - ρ / 2) * z ≤ logQuant ρ z ∧ logQuant ρ z ≤ (1 + ρ / 2) * z) := by
  intro h
  obtain ⟨⟨hρ0, hρ2⟩, hz0, hlt⟩ := erratum_logQuant_neg_sector_false
  linarith [(h 1 (-1) hρ0 hρ2 hz0).1]

end Errata

end Papers.arxiv_2410_20345
