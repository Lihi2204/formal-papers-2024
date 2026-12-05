module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gayoung An, Jin Woo Jang, Donghyun Lee,
   "Quantitative pointwise estimates of the cooling process for inelastic Boltzmann equation",
   arXiv:2406.15077v2, https://arxiv.org/abs/2406.15077, DOI:
   https://doi.org/10.1007/s10955-025-03494-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.15077/README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convex Hinge Moment Truncations and Scalar Barrier Principle

Analytical infrastructure under standard Lean axioms for polynomial and Maxwellian moment estimates
of the spatially homogeneous inelastic Boltzmann equation (`arXiv:2406.15077v2`):

1. **Convex linear-tail power truncation**: the $C^1$ convex hinge truncation `powerLinearTrunc` of
   `r ↦ r ^ p` (`1 < p`, `0 < K`), its bounded linear-growth defect `powerLinearDefect`, exact
   second-order hinge integral representation `powerLinearTrunc_eq_integral_hinge`, monotonicity
   `powerLinearTrunc_mono`, convexity `convexOn_powerLinearTrunc`, and monotone convergence as
   `K → ∞`.
2. **Inelastic collision hinge difference and 1D barrier lemma**: the pointwise hinge collision
   inequality `hinge_collision_diff_le_min`, uniform-in-`K` inelastic collision difference bound
   `powerLinearTrunc_collision_diff_le`, and the scalar barrier invariant-region theorem
   `barrier_le_of_integral_nonpos_on_band`.

## Main declarations

- **Convex linear-tail power truncation**:
  `powerLinearTrunc`, `powerLinearDefect`, `powerLinearTrunc_def`, `powerLinearDefect_def`,
  `powerLinearTrunc_zero`, `powerLinearDefect_zero`, `powerLinearTrunc_of_nonpos`,
  `powerLinearDefect_of_nonpos`, `powerLinearTrunc_of_mem_Ioc`, `powerLinearTrunc_of_gt`,
  `powerLinearTrunc_eq_sub_defect`, `powerLinearDefect_nonneg`, `powerLinearDefect_le`,
  `continuous_powerLinearTrunc`, `continuous_powerLinearDefect`,
  `powerLinearTrunc_eq_integral_hinge`, `powerLinearTrunc_mono`, `convexOn_powerLinearTrunc`,
  `powerLinearTrunc_mono_K`, `tendsto_powerLinearTrunc_atTop`.
- **Inelastic collision hinge bounds and 1D barrier lemma**:
  `hinge_collision_diff_le_min`, `powerLinearTrunc_collision_diff_le`,
  `barrier_le_of_integral_nonpos_on_band`.

## Source correspondence

- `main.tex` (`arXiv:2406.15077v2`):
  - Section 1.5 (Remark `\ref{thm_remark}`, `η = 2` case, lines 579–584) and Section 3
    (Theorem 1.2 proof, `\label{thm_upper}`, `\eqref{C_2_thm}`, lines 1247–1288):
    `powerLinearTrunc`, `powerLinearDefect`, `powerLinearTrunc_eq_integral_hinge`,
    `powerLinearTrunc_mono`, `convexOn_powerLinearTrunc`, `hinge_collision_diff_le_min`,
    `powerLinearTrunc_collision_diff_le`, `barrier_le_of_integral_nonpos_on_band`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_15077

open MeasureTheory Set Filter Topology

/-! ### Convex Hinge Truncation and 1D Barrier Invariant-Region Lemma -/

/-- Convex $C^1$ linear-tail truncation of `r ↦ r ^ p` at threshold `K > 0`: equal to `0` for
`r ≤ 0`, `r ^ p` for `0 < r ≤ K`, and its tangent line `K ^ p + p * K ^ (p - 1) * (r - K)` for
`r > K`. -/
def powerLinearTrunc (p K r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r ≤ K then r ^ p else K ^ p + p * K ^ (p - 1) * (r - K)

/-- Nonnegative bounded defect between the linear upper slope `p * K ^ (p - 1) * max r 0` and
`powerLinearTrunc p K r`. -/
def powerLinearDefect (p K r : ℝ) : ℝ :=
  p * K ^ (p - 1) * max r 0 - powerLinearTrunc p K r

/-- Definitional expansion of `powerLinearTrunc`. -/
theorem powerLinearTrunc_def (p K r : ℝ) :
    powerLinearTrunc p K r =
      if r ≤ 0 then 0 else if r ≤ K then r ^ p else K ^ p + p * K ^ (p - 1) * (r - K) := rfl

/-- Definitional expansion of `powerLinearDefect`. -/
theorem powerLinearDefect_def (p K r : ℝ) :
    powerLinearDefect p K r = p * K ^ (p - 1) * max r 0 - powerLinearTrunc p K r := rfl

/-- `powerLinearTrunc p K` evaluates to `0` at `r = 0`. -/
@[simp, grind =]
theorem powerLinearTrunc_zero (p K : ℝ) : powerLinearTrunc p K 0 = 0 := by simp [powerLinearTrunc]

/-- `powerLinearDefect p K` evaluates to `0` at `r = 0`. -/
@[simp, grind =]
theorem powerLinearDefect_zero (p K : ℝ) : powerLinearDefect p K 0 = 0 := by
  simp [powerLinearDefect]

/-- `powerLinearTrunc p K r` vanishes for `r ≤ 0`. -/
theorem powerLinearTrunc_of_nonpos (p K : ℝ) {r : ℝ} (hr : r ≤ 0) :
    powerLinearTrunc p K r = 0 := by simp [powerLinearTrunc, hr]

/-- `powerLinearDefect p K r` vanishes for `r ≤ 0`. -/
theorem powerLinearDefect_of_nonpos (p K : ℝ) {r : ℝ} (hr : r ≤ 0) :
    powerLinearDefect p K r = 0 := by
  simp [powerLinearDefect, max_eq_right hr, powerLinearTrunc_of_nonpos p K hr]

/-- Evaluation of `powerLinearTrunc p K r` on `r ∈ (0, K]`. -/
theorem powerLinearTrunc_of_mem_Ioc (p : ℝ) {K r : ℝ} (hr : r ∈ Set.Ioc 0 K) :
    powerLinearTrunc p K r = r ^ p := by simp [powerLinearTrunc, not_le.mpr hr.1, hr.2]

/-- Evaluation of `powerLinearTrunc p K r` on the linear tail `K < r` (`0 < K`). -/
theorem powerLinearTrunc_of_gt (p : ℝ) {K r : ℝ} (hK : 0 < K) (hr : K < r) :
    powerLinearTrunc p K r = K ^ p + p * K ^ (p - 1) * (r - K) := by
  simp [powerLinearTrunc, not_le.mpr (hK.trans hr), not_le.mpr hr]

/-- Decomposition `powerLinearTrunc p K r = p * K ^ (p - 1) * r - powerLinearDefect p K r` for
`0 ≤ r`, expressing the truncated moment weight as a conserved linear energy multiple minus a
bounded nonnegative defect. -/
theorem powerLinearTrunc_eq_sub_defect (p K : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    powerLinearTrunc p K r = p * K ^ (p - 1) * r - powerLinearDefect p K r := by
  simp [powerLinearDefect, max_eq_left hr]

/-- Young inequality helper `p * K ^ (p - 1) * r ≤ r ^ p + (p - 1) * K ^ p` for `1 < p` and
`0 ≤ r`, `0 ≤ K`. -/
private lemma mul_rpow_sub_one_le_rpow_add {p K r : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (hr : 0 ≤ r) :
    p * K ^ (p - 1) * r ≤ r ^ p + (p - 1) * K ^ p := by
  have hp_pos : 0 < p := by linarith
  have hw_sum : 1 / p + (p - 1) / p = 1 := by field_simp [hp_pos.ne']; ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity)
    (div_nonneg (by linarith) hp_pos.le) (Real.rpow_nonneg hr p) (Real.rpow_nonneg hK p) hw_sum
  rw [← Real.rpow_mul hr, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
    ← Real.rpow_mul hK, mul_div_cancel₀ _ hp_pos.ne'] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm hp_pos.le
  have hrhs : p * (1 / p * r ^ p + (p - 1) / p * K ^ p) = r ^ p + (p - 1) * K ^ p := by
    field_simp [hp_pos.ne']
  linarith

/-- Nonnegativity of `powerLinearDefect p K r` for `1 < p` and `0 < K`. -/
theorem powerLinearDefect_nonneg {p K : ℝ} (hp : 1 < p) (hK : 0 < K) (r : ℝ) :
    0 ≤ powerLinearDefect p K r := by
  rcases le_or_gt r 0 with hr_le | hr_pos
  · rw [powerLinearDefect_of_nonpos p K hr_le]
  · simp only [powerLinearDefect, max_eq_left hr_pos.le, powerLinearTrunc, not_le.mpr hr_pos,
      ↓reduceIte]
    split_ifs with hrK
    · have hr_pow : r ^ p = r ^ (p - 1) * r := by
        rw [← Real.rpow_add_one hr_pos.ne' (p - 1), sub_add_cancel]
      have hpow_le : r ^ (p - 1) ≤ p * K ^ (p - 1) :=
        (Real.rpow_le_rpow hr_pos.le hrK (by linarith)).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hK.le _) hp.le)
      rw [hr_pow]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hpow_le hr_pos.le)
    · have hK_pow : K ^ (p - 1) * K = K ^ p := by
        rw [← Real.rpow_add_one hK.ne' (p - 1), sub_add_cancel]
      have heq : p * K ^ (p - 1) * r - (K ^ p + p * K ^ (p - 1) * (r - K)) =
          (p - 1) * K ^ p := by
        calc p * K ^ (p - 1) * r - (K ^ p + p * K ^ (p - 1) * (r - K))
            = p * (K ^ (p - 1) * K) - K ^ p := by ring
          _ = (p - 1) * K ^ p := by rw [hK_pow]; ring
      rw [heq]; exact mul_nonneg (by linarith) (Real.rpow_nonneg hK.le p)

/-- Uniform upper bound `powerLinearDefect p K r ≤ (p - 1) * K ^ p` for `1 < p` and `0 < K`. -/
theorem powerLinearDefect_le {p K : ℝ} (hp : 1 < p) (hK : 0 < K) (r : ℝ) :
    powerLinearDefect p K r ≤ (p - 1) * K ^ p := by
  rcases le_or_gt r 0 with hr_le | hr_pos
  · rw [powerLinearDefect_of_nonpos p K hr_le]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg hK.le p)
  · simp only [powerLinearDefect, max_eq_left hr_pos.le, powerLinearTrunc, not_le.mpr hr_pos,
      ↓reduceIte]
    split_ifs with hrK
    · linarith [mul_rpow_sub_one_le_rpow_add hp hK.le hr_pos.le]
    · have hK_pow : K ^ (p - 1) * K = K ^ p := by
        rw [← Real.rpow_add_one hK.ne' (p - 1), sub_add_cancel]
      exact le_of_eq <| calc
        p * K ^ (p - 1) * r - (K ^ p + p * K ^ (p - 1) * (r - K))
          = p * (K ^ (p - 1) * K) - K ^ p := by ring
        _ = (p - 1) * K ^ p := by rw [hK_pow]; ring

/-- Continuity of `powerLinearTrunc p K` for `1 < p` and `0 < K`. -/
theorem continuous_powerLinearTrunc {p K : ℝ} (hp : 1 < p) (hK : 0 < K) :
    Continuous (powerLinearTrunc p K) := by
  have hp_pos : 0 < p := by linarith
  have heq : powerLinearTrunc p K = fun r : ℝ ↦
      if r ≤ 0 then (0 : ℝ) else if r ≤ K then (max r 0) ^ p
      else K ^ p + p * K ^ (p - 1) * (r - K) := by
    ext r; simp only [powerLinearTrunc]; split_ifs with h1 h2
    · rfl
    · rw [max_eq_left (not_le.mp h1).le]
    · rfl
  rw [heq]
  have hpow_cont : Continuous (fun r : ℝ ↦ (max r 0) ^ p) :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp_pos.le
  have hlin_cont : Continuous (fun r : ℝ ↦ K ^ p + p * K ^ (p - 1) * (r - K)) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  refine continuous_if_le continuous_id continuous_const continuousOn_const ?_ ?_
  · refine (continuous_if_le continuous_id continuous_const hpow_cont.continuousOn
      hlin_cont.continuousOn ?_).continuousOn
    intro r hr; change r = K at hr; rw [hr, max_eq_left hK.le, sub_self, mul_zero, add_zero]
  · intro r hr; change r = 0 at hr; simp [hr, hK.le, Real.zero_rpow hp_pos.ne']

/-- Continuity of `powerLinearDefect p K` for `1 < p` and `0 < K`. -/
theorem continuous_powerLinearDefect {p K : ℝ} (hp : 1 < p) (hK : 0 < K) :
    Continuous (powerLinearDefect p K) :=
  (continuous_const.mul (continuous_id.max continuous_const)).sub
    (continuous_powerLinearTrunc hp hK)

/-- Interval integrability of the second-order hinge integrand on `0..K` for `1 < p` and
`0 ≤ K`. -/
private lemma intervalIntegrable_hinge {p K : ℝ} (hp : 1 < p) (hK : 0 ≤ K) (r : ℝ) :
    IntervalIntegrable (fun τ ↦ p * (p - 1) * τ ^ (p - 2) * max (r - τ) 0) volume 0 K := by
  rcases le_or_gt r 0 with hr_le | hr_pos
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    intro τ hτ; dsimp only; rw [Set.uIoc_of_le hK] at hτ
    rw [max_eq_right (by linarith [hτ.1]), mul_zero]
  · let M := min r K
    have hM0 : 0 ≤ M := le_min hr_pos.le hK
    have hMK : M ≤ K := min_le_right r K
    have hMr : M ≤ r := min_le_left r K
    have hint1 : IntervalIntegrable
        (fun τ ↦ p * (p - 1) * r * τ ^ (p - 2) - p * (p - 1) * τ ^ (p - 1)) volume 0 M :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 2)).const_mul _).sub
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul _)
    have h1 : IntervalIntegrable
        (fun τ ↦ p * (p - 1) * τ ^ (p - 2) * max (r - τ) 0) volume 0 M := by
      refine hint1.congr fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le hM0] at hτ
      rw [max_eq_left (sub_nonneg.mpr (hτ.2.trans hMr))]
      have hpow : τ ^ (p - 2) * τ = τ ^ (p - 1) := by
        rw [← Real.rpow_add_one hτ.1.ne' (p - 2)]; ring_nf
      calc p * (p - 1) * r * τ ^ (p - 2) - p * (p - 1) * τ ^ (p - 1)
          = p * (p - 1) * r * τ ^ (p - 2) - p * (p - 1) * (τ ^ (p - 2) * τ) := by rw [hpow]
        _ = p * (p - 1) * τ ^ (p - 2) * (r - τ) := by ring
    have h2 : IntervalIntegrable
        (fun τ ↦ p * (p - 1) * τ ^ (p - 2) * max (r - τ) 0) volume M K := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le hMK] at hτ
      have hr_lt_τ : r < τ := by
        rcases min_cases r K with ⟨hM, _⟩ | ⟨hM, _⟩ <;> linarith [hτ.1, hτ.2]
      rw [max_eq_right (by linarith), mul_zero]
    exact h1.trans h2

/-- Second-order hinge integral representation of `powerLinearTrunc`: for `1 < p`, `0 < K`, and
`0 ≤ r`, `powerLinearTrunc p K r = ∫ τ in 0..K, p * (p - 1) * τ ^ (p - 2) * max (r - τ) 0`. -/
theorem powerLinearTrunc_eq_integral_hinge {p K r : ℝ} (hp : 1 < p) (hK : 0 < K) (hr : 0 ≤ r) :
    powerLinearTrunc p K r =
      ∫ τ in (0 : ℝ)..K, p * (p - 1) * τ ^ (p - 2) * max (r - τ) 0 := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [powerLinearTrunc_zero, intervalIntegral.integral_of_le hK.le]
    symm
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    rw [zero_sub, max_eq_right (neg_nonpos.mpr hτ.1.le), mul_zero]
  · let M := min r K
    have hM_pos : 0 < M := lt_min hr_pos hK
    have hMK : M ≤ K := min_le_right r K
    have hMr : M ≤ r := min_le_left r K
    have h_MK : IntervalIntegrable
        (fun τ ↦ p * (p - 1) * τ ^ (p - 2) * max (r - τ) 0) volume M K :=
      (intervalIntegrable_hinge hp hK.le r).mono_set (by
        rw [Set.uIcc_of_le hMK, Set.uIcc_of_le hK.le]; exact Set.Icc_subset_Icc_left hM_pos.le)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_hinge hp hM_pos.le r) h_MK
    have htail_zero : (∫ τ in M..K, p * (p - 1) * τ ^ (p - 2) * max (r - τ) 0) = 0 := by
      rw [intervalIntegral.integral_of_le hMK]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
      have hr_lt_τ : r < τ := by
        rcases min_cases r K with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [hτ.1, hτ.2]
      rw [max_eq_right (by linarith), mul_zero]
    rw [← hsplit, htail_zero, add_zero]
    have hcongr : (∫ τ in (0 : ℝ)..M, p * (p - 1) * τ ^ (p - 2) * max (r - τ) 0) =
        ∫ τ in (0 : ℝ)..M, (p * (p - 1) * r * τ ^ (p - 2) - p * (p - 1) * τ ^ (p - 1)) := by
      rw [intervalIntegral.integral_of_le hM_pos.le, intervalIntegral.integral_of_le hM_pos.le]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      rw [max_eq_left (sub_nonneg.mpr (hτ.2.trans hMr))]
      have hpow : τ ^ (p - 2) * τ = τ ^ (p - 1) := by
        rw [← Real.rpow_add_one hτ.1.ne' (p - 2)]; ring_nf
      calc p * (p - 1) * τ ^ (p - 2) * (r - τ)
          = p * (p - 1) * r * τ ^ (p - 2) - p * (p - 1) * (τ ^ (p - 2) * τ) := by ring
        _ = p * (p - 1) * r * τ ^ (p - 2) - p * (p - 1) * τ ^ (p - 1) := by rw [hpow]
    rw [hcongr, intervalIntegral.integral_sub
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 2)).const_mul _)
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < p - 2)),
      integral_rpow (Or.inl (by linarith : -1 < p - 1))]
    have hp1_ne : p - 1 ≠ 0 := by linarith
    have hp_ne : p ≠ 0 := by linarith
    have hexp1 : p - 2 + 1 = p - 1 := by ring
    have hexp2 : p - 1 + 1 = p := by ring
    rw [hexp1, hexp2, Real.zero_rpow hp1_ne, Real.zero_rpow hp_ne, sub_zero, sub_zero]
    have hval : p * (p - 1) * r * (M ^ (p - 1) / (p - 1)) - p * (p - 1) * (M ^ p / p) =
        p * M ^ (p - 1) * r - (p - 1) * M ^ p := by field_simp [hp1_ne, hp_ne]
    rw [hval]
    rcases le_or_gt r K with hrK | hKr
    · rw [powerLinearTrunc_of_mem_Ioc p ⟨hr_pos, hrK⟩, show M = r from min_eq_left hrK]
      have hr_pow : r ^ (p - 1) * r = r ^ p := by
        rw [← Real.rpow_add_one hr_pos.ne' (p - 1), sub_add_cancel]
      calc r ^ p = p * (r ^ (p - 1) * r) - (p - 1) * r ^ p := by rw [hr_pow]; ring
        _ = p * r ^ (p - 1) * r - (p - 1) * r ^ p := by ring
    · rw [powerLinearTrunc_of_gt p hK hKr, show M = K from min_eq_right hKr.le]
      have hK_pow : K ^ (p - 1) * K = K ^ p := by
        rw [← Real.rpow_add_one hK.ne' (p - 1), sub_add_cancel]
      calc K ^ p + p * K ^ (p - 1) * (r - K)
          = p * K ^ (p - 1) * r + K ^ p - p * (K ^ (p - 1) * K) := by ring
        _ = p * K ^ (p - 1) * r - (p - 1) * K ^ p := by rw [hK_pow]; ring

/-- Monotonicity of `r ↦ powerLinearTrunc p K r` on `ℝ` for `1 < p` and `0 < K`. -/
theorem powerLinearTrunc_mono {p K : ℝ} (hp : 1 < p) (hK : 0 < K) :
    Monotone (powerLinearTrunc p K) := by
  have hmono_nonneg : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ →
      powerLinearTrunc p K r₁ ≤ powerLinearTrunc p K r₂ := by
    intro r₁ r₂ hr₁ hr
    rw [powerLinearTrunc_eq_integral_hinge hp hK hr₁,
      powerLinearTrunc_eq_integral_hinge hp hK (hr₁.trans hr),
      intervalIntegral.integral_of_le hK.le, intervalIntegral.integral_of_le hK.le]
    refine MeasureTheory.setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le).mp
        (intervalIntegrable_hinge hp hK.le r₁))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le).mp
        (intervalIntegrable_hinge hp hK.le r₂))
      measurableSet_Ioc fun τ hτ ↦ ?_
    refine mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) ?_
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hτ.1.le _)
  intro r₁ r₂ hr
  rcases le_or_gt r₁ 0 with hr₁ | hr₁
  · rw [powerLinearTrunc_of_nonpos p K hr₁]
    rcases le_or_gt r₂ 0 with hr₂ | hr₂
    · rw [powerLinearTrunc_of_nonpos p K hr₂]
    · simpa only [powerLinearTrunc_zero] using hmono_nonneg le_rfl hr₂.le
  · exact hmono_nonneg hr₁.le hr

/-- Convexity of `r ↦ powerLinearTrunc p K r` on `[0, ∞)` for `1 < p` and `0 < K`. -/
theorem convexOn_powerLinearTrunc {p K : ℝ} (hp : 1 < p) (hK : 0 < K) :
    ConvexOn ℝ (Set.Ici 0) (powerLinearTrunc p K) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  rw [powerLinearTrunc_eq_integral_hinge hp hK hxy,
    powerLinearTrunc_eq_integral_hinge hp hK hx,
    powerLinearTrunc_eq_integral_hinge hp hK hy,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((intervalIntegrable_hinge hp hK.le x).const_mul a)
      ((intervalIntegrable_hinge hp hK.le y).const_mul b),
    intervalIntegral.integral_of_le hK.le, intervalIntegral.integral_of_le hK.le]
  refine MeasureTheory.setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le).mp
      (intervalIntegrable_hinge hp hK.le (a * x + b * y)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le).mp
      (((intervalIntegrable_hinge hp hK.le x).const_mul a).add
        ((intervalIntegrable_hinge hp hK.le y).const_mul b)))
    measurableSet_Ioc fun τ hτ ↦ ?_
  have hw_nonneg : 0 ≤ p * (p - 1) * τ ^ (p - 2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hτ.1.le _)
  have hmax : max (a * x + b * y - τ) 0 ≤ a * max (x - τ) 0 + b * max (y - τ) 0 := by
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    calc a * x + b * y - τ
        = a * x + b * y - (a + b) * τ := by rw [hab, one_mul]
      _ = a * (x - τ) + b * (y - τ) := by ring
      _ ≤ a * max (x - τ) 0 + b * max (y - τ) 0 :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  calc p * (p - 1) * τ ^ (p - 2) * max (a * x + b * y - τ) 0
      ≤ p * (p - 1) * τ ^ (p - 2) * (a * max (x - τ) 0 + b * max (y - τ) 0) :=
        mul_le_mul_of_nonneg_left hmax hw_nonneg
    _ = a * (p * (p - 1) * τ ^ (p - 2) * max (x - τ) 0) +
          b * (p * (p - 1) * τ ^ (p - 2) * max (y - τ) 0) := by ring

/-- Monotonicity of `powerLinearTrunc p K r` in the truncation threshold `K > 0` for `1 < p` and
`0 ≤ r`. -/
theorem powerLinearTrunc_mono_K {p K₁ K₂ r : ℝ} (hp : 1 < p) (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂)
    (hr : 0 ≤ r) :
    powerLinearTrunc p K₁ r ≤ powerLinearTrunc p K₂ r := by
  have hK₂ : 0 < K₂ := hK₁.trans_le hK
  rw [powerLinearTrunc_eq_integral_hinge hp hK₁ hr, powerLinearTrunc_eq_integral_hinge hp hK₂ hr]
  have h_K1K2 : IntervalIntegrable
      (fun τ ↦ p * (p - 1) * τ ^ (p - 2) * max (r - τ) 0) volume K₁ K₂ :=
    (intervalIntegrable_hinge hp hK₂.le r).mono_set (by
      rw [Set.uIcc_of_le hK, Set.uIcc_of_le hK₂.le]; exact Set.Icc_subset_Icc_left hK₁.le)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_hinge hp hK₁.le r) h_K1K2
  rw [← hsplit, le_add_iff_nonneg_right, intervalIntegral.integral_of_le hK]
  refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦ ?_
  have hτ_pos : 0 < τ := lt_trans hK₁ hτ.1
  exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (Real.rpow_nonneg hτ_pos.le _)) (le_max_right _ 0)

/-- Monotone convergence `powerLinearTrunc p K r → r ^ p` as `K → ∞` for `1 < p` and `0 ≤ r`. -/
theorem tendsto_powerLinearTrunc_atTop {p r : ℝ} (hp : 1 < p) (hr : 0 ≤ r) :
    Tendsto (fun K ↦ powerLinearTrunc p K r) atTop (𝓝 (r ^ p)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.mem_atTop (max r 1)] with K hK
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [powerLinearTrunc_zero, Real.zero_rpow (by linarith)]
  · exact (powerLinearTrunc_of_mem_Ioc p ⟨hr_pos, (le_max_left r 1).trans hK⟩).symm

/-- Pointwise inelastic collision hinge inequality: for real pre-collisional quantities `r, rStar`,
nonnegative post-collisional quantities `r', rStar'` satisfying `r' + rStar' ≤ r + rStar`, and
every threshold `τ > 0`,
`(r' - τ)₊ + (rStar' - τ)₊ - (r - τ)₊ - (rStar - τ)₊ ≤ 1_{(-∞, r + rStar)}(τ) min(r, rStar)`. -/
theorem hinge_collision_diff_le_min {r rStar r' rStar' : ℝ}
    (hr' : 0 ≤ r') (hrStar' : 0 ≤ rStar')
    (hsum : r' + rStar' ≤ r + rStar) {τ : ℝ} (hτ : 0 < τ) :
    max (r' - τ) 0 + max (rStar' - τ) 0 - max (r - τ) 0 - max (rStar - τ) 0 ≤
      (Set.Iio (r + rStar)).indicator (fun _ ↦ min r rStar) τ := by
  rcases lt_or_ge τ (r + rStar) with hτ_lt | hτ_ge
  · have hτ_mem : τ ∈ Set.Iio (r + rStar) := hτ_lt
    rw [Set.indicator_of_mem hτ_mem]
    have hpost : max (r' - τ) 0 + max (rStar' - τ) 0 ≤ r + rStar - τ := by
      rcases max_cases (r' - τ) 0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases max_cases (rStar' - τ) 0 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
    exact le_min (by linarith [le_max_right (r - τ) 0, le_max_left (rStar - τ) 0])
      (by linarith [le_max_left (r - τ) 0, le_max_right (rStar - τ) 0])
  · rw [Set.indicator_of_notMem (not_lt.mpr hτ_ge)]
    rw [max_eq_right (by linarith : r' - τ ≤ 0), max_eq_right (by linarith : rStar' - τ ≤ 0)]
    linarith [le_max_right (r - τ) 0, le_max_right (rStar - τ) 0]

/-- Uniform-in-`K` inelastic collision difference bound for `powerLinearTrunc`: for `1 < p`,
`0 < K`, nonnegative `r, rStar, r', rStar'`, and `r' + rStar' ≤ r + rStar`,
`powerLinearTrunc p K r' + powerLinearTrunc p K rStar' - powerLinearTrunc p K r -
  powerLinearTrunc p K rStar ≤ p * min r rStar * (r + rStar) ^ (p - 1)`. -/
theorem powerLinearTrunc_collision_diff_le {p K r rStar r' rStar' : ℝ}
    (hp : 1 < p) (hK : 0 < K)
    (hr : 0 ≤ r) (hrStar : 0 ≤ rStar) (hr' : 0 ≤ r') (hrStar' : 0 ≤ rStar')
    (hsum : r' + rStar' ≤ r + rStar) :
    powerLinearTrunc p K r' + powerLinearTrunc p K rStar' -
      powerLinearTrunc p K r - powerLinearTrunc p K rStar ≤
        p * min r rStar * (r + rStar) ^ (p - 1) := by
  rw [powerLinearTrunc_eq_integral_hinge hp hK hr',
    powerLinearTrunc_eq_integral_hinge hp hK hrStar',
    powerLinearTrunc_eq_integral_hinge hp hK hr,
    powerLinearTrunc_eq_integral_hinge hp hK hrStar]
  have hi_r' := intervalIntegrable_hinge hp hK.le r'
  have hi_s' := intervalIntegrable_hinge hp hK.le rStar'
  have hi_r := intervalIntegrable_hinge hp hK.le r
  have hi_s := intervalIntegrable_hinge hp hK.le rStar
  rw [← intervalIntegral.integral_add hi_r' hi_s',
    ← intervalIntegral.integral_sub (hi_r'.add hi_s') hi_r,
    ← intervalIntegral.integral_sub ((hi_r'.add hi_s').sub hi_r) hi_s,
    intervalIntegral.integral_of_le hK.le]
  let w : ℝ → ℝ := fun τ ↦ p * (p - 1) * τ ^ (p - 2)
  let lhs : ℝ → ℝ := fun τ ↦
    w τ * max (r' - τ) 0 + w τ * max (rStar' - τ) 0 -
      w τ * max (r - τ) 0 - w τ * max (rStar - τ) 0
  let L := min K (r + rStar)
  have hL_nonneg : 0 ≤ L := le_min hK.le (add_nonneg hr hrStar)
  have hLK : L ≤ K := min_le_left K (r + rStar)
  have hL_sum : L ≤ r + rStar := min_le_right K (r + rStar)
  have hpp1_nonneg : 0 ≤ p * (p - 1) := mul_nonneg (by linarith) (by linarith)
  let maj : ℝ → ℝ := (Set.Ioc 0 L).indicator (fun τ ↦ p * (p - 1) * min r rStar * τ ^ (p - 2))
  have hmaj_int_L : IntegrableOn (fun τ ↦ p * (p - 1) * min r rStar * τ ^ (p - 2))
      (Set.Ioc 0 L) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hL_nonneg]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 2)).const_mul _
  have hmaj_int : IntegrableOn maj (Set.Ioc 0 K) volume :=
    (hmaj_int_L.integrable_indicator measurableSet_Ioc).integrableOn
  have hdom : ∀ τ ∈ Set.Ioc 0 K, lhs τ ≤ maj τ := fun τ hτ ↦ by
    have hw_nonneg : 0 ≤ w τ := mul_nonneg hpp1_nonneg (Real.rpow_nonneg hτ.1.le _)
    have hprod := mul_le_mul_of_nonneg_left
      (hinge_collision_diff_le_min hr' hrStar' hsum hτ.1) hw_nonneg
    have hfactor : lhs τ = w τ *
        (max (r' - τ) 0 + max (rStar' - τ) 0 - max (r - τ) 0 - max (rStar - τ) 0) := by
      dsimp only [lhs]; ring
    rw [hfactor]
    refine hprod.trans ?_
    rcases lt_or_ge τ (r + rStar) with hτ_lt | hτ_ge
    · have hτ_iio : τ ∈ Set.Iio (r + rStar) := hτ_lt
      have hτ_mem : τ ∈ Set.Ioc 0 L := ⟨hτ.1, le_min hτ.2 hτ_lt.le⟩
      simp only [w, maj, Set.indicator_of_mem hτ_iio, Set.indicator_of_mem hτ_mem]
      exact le_of_eq (by ring)
    · rw [Set.indicator_of_notMem (not_lt.mpr hτ_ge), mul_zero]
      by_cases hτL : τ ∈ Set.Ioc 0 L
      · simp only [maj, Set.indicator_of_mem hτL]
        exact mul_nonneg (mul_nonneg hpp1_nonneg (le_min hr hrStar)) (Real.rpow_nonneg hτ.1.le _)
      · simp [maj, Set.indicator_of_notMem hτL]
  have hint_lhs : IntegrableOn lhs (Set.Ioc 0 K) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hK.le]
    exact ((hi_r'.add hi_s').sub hi_r).sub hi_s
  have hle_maj := MeasureTheory.setIntegral_mono_on hint_lhs hmaj_int measurableSet_Ioc hdom
  have hmaj_eval : (∫ τ in Set.Ioc 0 K, maj τ) = p * min r rStar * L ^ (p - 1) := by
    simp only [maj]
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self,
      min_eq_right hLK, ← intervalIntegral.integral_of_le hL_nonneg,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < p - 2))]
    have hp1_ne : p - 1 ≠ 0 := by linarith
    rw [show p - 2 + 1 = p - 1 by ring, Real.zero_rpow hp1_ne, sub_zero]; field_simp [hp1_ne]
  have hL_pow_le : p * min r rStar * L ^ (p - 1) ≤ p * min r rStar * (r + rStar) ^ (p - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL_nonneg hL_sum (by linarith))
      (mul_nonneg (by linarith) (le_min hr hrStar))
  exact hle_maj.trans (hmaj_eval.le.trans hL_pow_le)

/-- Scalar 1D barrier invariant-region lemma: if `U t = U 0 + ∫_0^t G s ds` on `[0, T]` with
`G` integrable on `[0, T]`, `U 0 ≤ a < b`, and `G s ≤ 0` whenever `s ∈ [0, T]` and
`a ≤ U s ≤ b`, then `U t ≤ b` for all `t ∈ [0, T]`. -/
theorem barrier_le_of_integral_nonpos_on_band {T a b : ℝ} {U G : ℝ → ℝ}
    (hT : 0 ≤ T) (hab : a < b) (hG : IntegrableOn G (Set.Icc 0 T) volume)
    (hU : ∀ t ∈ Set.Icc 0 T, U t = U 0 + ∫ s in (0 : ℝ)..t, G s)
    (hU0 : U 0 ≤ a)
    (hband : ∀ s ∈ Set.Icc 0 T, a ≤ U s → U s ≤ b → G s ≤ 0) :
    ∀ t ∈ Set.Icc 0 T, U t ≤ b := by
  have hG_ivl : IntervalIntegrable G volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hG.mono_set Set.Ioc_subset_Icc_self)
  have hprim_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, G s) (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT] using
      intervalIntegral.continuousOn_primitive_interval' hG_ivl Set.left_mem_uIcc
  have hU_cont : ContinuousOn U (Set.Icc 0 T) :=
    (continuousOn_const.add hprim_cont).congr fun t ht ↦ hU t ht
  by_contra! hcontra
  obtain ⟨t₁, ht₁, hbt₁⟩ := hcontra
  let Sb : Set ℝ := Set.Icc 0 t₁ ∩ U ⁻¹' Set.Ici b
  have hSb_closed : IsClosed Sb :=
    (hU_cont.mono (Set.Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  let tb := sInf Sb
  have htb_mem : tb ∈ Sb :=
    hSb_closed.csInf_mem ⟨t₁, ⟨ht₁.1, le_rfl⟩, hbt₁.le⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hUtb : b ≤ U tb := htb_mem.2
  have htb_Icc : tb ∈ Set.Icc 0 T := ⟨htb_mem.1.1, htb_mem.1.2.trans ht₁.2⟩
  let Sa : Set ℝ := Set.Icc 0 tb ∩ U ⁻¹' Set.Iic a
  have hSa_closed : IsClosed Sa :=
    (hU_cont.mono (Set.Icc_subset_Icc_right htb_Icc.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hSa_bdd : BddAbove Sa := ⟨tb, fun _ hs ↦ hs.1.2⟩
  let ta := sSup Sa
  have hta_mem : ta ∈ Sa := hSa_closed.csSup_mem ⟨0, ⟨le_rfl, htb_mem.1.1⟩, hU0⟩ hSa_bdd
  have hUta : U ta ≤ a := hta_mem.2
  have hta_Icc : ta ∈ Set.Icc 0 T := ⟨hta_mem.1.1, hta_mem.1.2.trans htb_Icc.2⟩
  have hta_lt_tb : ta < tb := lt_of_le_of_ne hta_mem.1.2 fun heq ↦ by
    have hle : U tb ≤ a := heq ▸ hUta; linarith
  have hG_nonpos_Ioo : ∀ s ∈ Set.Ioo ta tb, G s ≤ 0 := fun s hs ↦ by
    have hs_T : s ∈ Set.Icc 0 T := ⟨hta_Icc.1.trans hs.1.le, hs.2.le.trans htb_Icc.2⟩
    have ha_lt : a < U s := by
      by_contra! hle
      exact notMem_of_csSup_lt hs.1 hSa_bdd ⟨⟨hta_Icc.1.trans hs.1.le, hs.2.le⟩, hle⟩
    have hb_gt : U s < b := by
      by_contra! hge
      exact notMem_of_lt_csInf hs.2 ⟨0, fun _ h ↦ h.1.1⟩
        ⟨⟨hta_Icc.1.trans hs.1.le, hs.2.le.trans htb_mem.1.2⟩, hge⟩
    exact hband s hs_T ha_lt.le hb_gt.le
  have hG_0_ta : IntervalIntegrable G volume 0 ta :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hta_Icc.1).mpr
      (hG.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hta_Icc.2)))
  have hG_ta_tb : IntervalIntegrable G volume ta tb :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hta_lt_tb.le).mpr
      (hG.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc hta_Icc.1 htb_Icc.2)))
  have hdiff : U tb - U ta = ∫ s in ta..tb, G s := by
    rw [hU tb htb_Icc, hU ta hta_Icc,
      ← intervalIntegral.integral_add_adjacent_intervals hG_0_ta hG_ta_tb]
    ring
  rw [intervalIntegral.integral_of_le hta_lt_tb.le,
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hdiff
  have hint_nonpos : (∫ s in Set.Ioo ta tb, G s) ≤ 0 :=
    MeasureTheory.setIntegral_nonpos measurableSet_Ioo hG_nonpos_Ioo
  linarith

end Papers.arxiv_2406_15077

end
