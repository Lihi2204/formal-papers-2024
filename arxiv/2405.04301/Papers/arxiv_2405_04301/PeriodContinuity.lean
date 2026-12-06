module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haizhong Li, Yao Wan, "Classification of
   solutions to the isotropic horospherical p-Minkowski problem in hyperbolic plane",
   arXiv:2405.04301, https://arxiv.org/abs/2405.04301, DOI: https://doi.org/10.1063/5.0264813.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04301.PeriodFunction

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rescaled Kernel Helpers, Joint Continuity, and Parameter Continuity of Period Functions

Joint continuity in `(p, q, α, r)` and `(p, q, γ, E)`, parameter-slice continuity in `(p, q)`,
rescaled `[0, 1]` radicand helpers, and turning-point monotonicity-inversion continuity lemmas
for `arXiv:2405.04301` under standard Lean axioms.

## Main declarations

* `rescaledRadFPQ`, `rescaledRadFPQ_def`, `radicandFPQ_at_endpoints`,
  `periodThetaPQBrace_eq_rescaled`, `rescaledRadFPQ_ae_bound`,
  `intervalIntegrable_and_integral_inv_sqrt_quad`, `intervalIntegrable_inv_sqrt_two_y_one_sub_y`:
  rescaled `[0, 1]` representation and dominating integrable bound for `periodThetaPQBrace`.
* `tendsto_of_strictMonoOn_interior`, `weightedConstLHS_uCritPQ_sq_eq`: implicit-root convergence
  helper and `weightedConstLHS` identity at `(uCritPQ p q γ)^2`.
* `continuousOn_periodThetaPQBrace_joint`, `continuousOn_periodThetaPQ_joint`,
  `continuousOn_periodThetaPQBrace`, `continuousOn_periodThetaPQ`,
  `continuousOn_periodThetaPQBrace_p`, `continuousOn_periodThetaPQ_p`,
  `continuousOn_periodThetaPQBrace_q`, `continuousOn_periodThetaPQ_q`,
  `continuousOn_periodThetaPBrace`, `continuousOn_periodThetaP`,
  `continuousOn_periodThetaPBrace_p`, `continuousOn_periodThetaP_p`: joint and parameter-slice
  continuity on `\bar{D}_1`, `D_1`, and `D_2`.

## Source correspondence

* `main.tex` (`arXiv:2405.04301`) — Section 3 `\label{Thm3.1}`
  continuity statements (lines 466–470) and Section 6.3 `\label{Thm6.3}` continuity statements
  (lines 870–874).

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology ContDiff Interval

namespace Papers.arxiv_2405_04301

/-! ### Part 1: Rescaled Kernel Helpers and Dominating Integral Bounds -/

/-- Rescaled `[0, 1]` radicand `F_{p,q}(1 + (r - 1)y, α, r) / (r - 1)^2` for
`periodThetaPQBrace`. -/
noncomputable def rescaledRadFPQ (p q α r y : ℝ) : ℝ :=
  radicandFPQ p q (1 + (r - 1) * y) α r / (r - 1) ^ 2

/-- Unfolding equation for `rescaledRadFPQ`. -/
theorem rescaledRadFPQ_def (p q α r y : ℝ) :
    rescaledRadFPQ p q α r y = radicandFPQ p q (1 + (r - 1) * y) α r / (r - 1) ^ 2 := by rfl

private lemma ae_ne_vol (c : ℝ) : ∀ᵐ t ∂volume, t ≠ c := by
  rw [ae_iff]; simp [measure_singleton c]

private lemma rpow_neg_two_eq {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]

/-- Endpoint vanishing `radicandFPQ p q 1 α r = 0` and `radicandFPQ p q r α r = 0` for
`p < 0`, `0 < q`, `1 < r`. -/
theorem radicandFPQ_at_endpoints {p q α r : ℝ} (hp : p < 0) (hq : 0 < q) (hr : 1 < r) :
    radicandFPQ p q 1 α r = 0 ∧ radicandFPQ p q r α r = 0 := by
  have hr_pos := zero_lt_one.trans hr
  have hden : 1 - r ^ (2 * p) ≠ 0 :=
    sub_ne_zero.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr (by linarith)).ne'
  refine ⟨?_, ?_⟩ <;> rw [radicandFPQ_def]
  · rw [Real.one_rpow, sub_self, zero_div, zero_mul, zero_add, div_self hden, one_mul,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one, Real.one_rpow]
    ring
  · rw [sub_self, zero_div, zero_mul, add_zero, div_self hden, one_mul,
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hq.ne', Real.rpow_one,
      rpow_neg_two_eq hr_pos]
    field_simp [hr_pos.ne']; ring

/-- Rescaled `[0, 1]` integral representation of `periodThetaPQBrace p q α r` for `p ≤ -1`,
`1 ≤ q`, `0 ≤ α ≤ 1`, and `1 < r`. -/
theorem periodThetaPQBrace_eq_rescaled {p q α r : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : 1 < r) :
    periodThetaPQBrace p q α r =
      ∫ y in (0 : ℝ)..1, (Real.sqrt (rescaledRadFPQ p q α r y))⁻¹ := by
  have hp_neg : p < 0 := by linarith
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (fun s : ℝ ↦ (Real.sqrt (radicandFPQ p q s α r))⁻¹) (r - 1) 1 (a := 0) (b := 1)
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] at hcomp
  rw [periodThetaPQBrace_def, ← hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le zero_le_one] at hy
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [rescaledRadFPQ, (radicandFPQ_at_endpoints hp_neg hq_pos hr).1]
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · simp [rescaledRadFPQ, (radicandFPQ_at_endpoints hp_neg hq_pos hr).2]
  have hrad := radicandFPQ_pos (s := 1 + (r - 1) * y) hp hq hα0 hα1 hr
    ⟨by nlinarith [hr1, hy0], by nlinarith [hr1, hy1]⟩
  dsimp only [rescaledRadFPQ]; rw [Real.sqrt_div hrad.le, Real.sqrt_sq hr1.le]
  field_simp [(Real.sqrt_pos.mpr hrad).ne', hr1.ne']

private lemma two_mul_y_one_sub_le_rescaledRadFPQ {p q α r y : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : 1 < r) (hy : y ∈ Ioo 0 1) :
    2 * y * (1 - y) ≤ rescaledRadFPQ p q α r y := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr; set s := 1 + (r - 1) * y
  have hs1 : 1 < s := by dsimp [s]; nlinarith [hy.1]
  have hrad := s_inv_sq_mul_le_radicandFPQ hp hq hα0 hα1 hr
    ⟨hs1.le, by dsimp [s]; nlinarith [hy.2]⟩
  have hle : 2 * (r - 1) ^ 2 * y * (1 - y) ≤ (r ^ 2 - s ^ 2) * (s ^ 2 - 1) / s ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans hs1)),
      show (r ^ 2 - s ^ 2) * (s ^ 2 - 1) =
        (r - 1) ^ 2 * y * (1 - y) * ((s + 1) * (r + s)) by dsimp [s]; ring]
    have hsr : 2 * s ^ 2 ≤ (s + 1) * (r + s) := by
      have : s ≤ r := by dsimp [s]; nlinarith [hy.2]
      nlinarith
    calc 2 * (r - 1) ^ 2 * y * (1 - y) * s ^ 2
        = (r - 1) ^ 2 * y * (1 - y) * (2 * s ^ 2) := by ring
      _ ≤ (r - 1) ^ 2 * y * (1 - y) * ((s + 1) * (r + s)) := mul_le_mul_of_nonneg_left hsr
          (mul_nonneg (mul_nonneg (sq_nonneg (r - 1)) hy.1.le) (sub_nonneg.mpr hy.2.le))
  rw [rescaledRadFPQ, le_div_iff₀ (sq_pos_of_pos hr1)]; linarith

/-- Exact integrability and `π` evaluation of `∫ s in a..b, ((b - s) * (s - a))^(-1/2)`
for `a < b`. -/
theorem intervalIntegrable_and_integral_inv_sqrt_quad {a b : ℝ} (hab : a < b) :
    IntervalIntegrable (fun s : ℝ ↦ (Real.sqrt ((b - s) * (s - a)))⁻¹) volume a b ∧
      ∫ s in a..b, (Real.sqrt ((b - s) * (s - a)))⁻¹ = Real.pi := by
  set m := (b - a) / 2; set c := (b + a) / 2; have hm_pos : 0 < m := by dsimp [m]; linarith
  have hF_cont : ContinuousOn (fun s ↦ Real.arcsin ((s - c) / m)) (Icc a b) :=
    Real.continuous_arcsin.comp_continuousOn
      ((continuousOn_id.sub continuousOn_const).div_const m)
  have hF_deriv : ∀ s ∈ Ioo a b,
      HasDerivAt (fun s ↦ Real.arcsin ((s - c) / m)) ((Real.sqrt ((b - s) * (s - a)))⁻¹) s :=
    fun s hs ↦ by
    have hz_gt : -1 < (s - c) / m := by rw [lt_div_iff₀ hm_pos]; dsimp [c, m]; linarith [hs.1]
    have hz_lt : (s - c) / m < 1 := by rw [div_lt_iff₀ hm_pos]; dsimp [c, m]; linarith [hs.2]
    refine ((Real.hasDerivAt_arcsin hz_gt.ne' hz_lt.ne).comp s
      (by simpa using ((hasDerivAt_id' s).sub_const c).div_const m)).congr_deriv ?_
    have hq_pos : 0 < (b - s) * (s - a) := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1)
    rw [show 1 - ((s - c) / m) ^ 2 = (b - s) * (s - a) / m ^ 2 by
        rw [div_pow, one_sub_div (sq_pos_of_pos hm_pos).ne']; congr 1; dsimp [c, m]; ring,
      Real.sqrt_div hq_pos.le, Real.sqrt_sq hm_pos.le]
    field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hq_pos).ne']
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
    (intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_deriv
      fun _ _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hF_cont hF_deriv hint]
  dsimp [c, m]
  rw [show (b - (b + a) / 2) / ((b - a) / 2) = 1 by field_simp [(sub_pos.mpr hab).ne']; ring,
    show (a - (b + a) / 2) / ((b - a) / 2) = -1 by field_simp [(sub_pos.mpr hab).ne']; ring,
    Real.arcsin_neg, Real.arcsin_one]; ring

/-- Integrability of `(Real.sqrt (2 * y * (1 - y)))⁻¹` on `[0, 1]`. -/
theorem intervalIntegrable_inv_sqrt_two_y_one_sub_y :
    IntervalIntegrable (fun y : ℝ ↦ (Real.sqrt (2 * y * (1 - y)))⁻¹) volume 0 1 :=
  ((intervalIntegrable_and_integral_inv_sqrt_quad zero_lt_one).1.const_mul
    (Real.sqrt 2)⁻¹).congr fun _ _ ↦ by
    rw [sub_zero, mul_assoc 2, mul_comm (1 - _), Real.sqrt_mul zero_le_two, mul_inv]

/-- Uniform a.e. dominating bound on `(Real.sqrt (rescaledRadFPQ p q α r y))⁻¹` on `[0, 1]`. -/
theorem rescaledRadFPQ_ae_bound {p q α r : ℝ}
    (hp : p ≤ -1) (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hr : 1 < r) :
    ∀ᵐ y ∂volume, y ∈ Ι (0 : ℝ) 1 →
      ‖(Real.sqrt (rescaledRadFPQ p q α r y))⁻¹‖ ≤ (Real.sqrt (2 * y * (1 - y)))⁻¹ := by
  filter_upwards [ae_ne_vol 1] with y hy1 hy
  rw [uIoc_of_le zero_le_one] at hy; have hy_oo : y ∈ Ioo 0 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hy_oo.1) (sub_pos.mpr hy_oo.2)))
    (Real.sqrt_le_sqrt (two_mul_y_one_sub_le_rescaledRadFPQ hp hq hα0 hα1 hr hy_oo))

private lemma continuousAt_rescaledRadFPQ_joint {w₀ : ℝ × ℝ × ℝ × ℝ} {y : ℝ}
    (hp₀ : w₀.1 < 0) (hq₀ : 0 < w₀.2.1) (hr₀ : 1 < w₀.2.2.2) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ rescaledRadFPQ w.1 w.2.1 w.2.2.1 w.2.2.2 y) w₀ := by
  rcases w₀ with ⟨p₀, q₀, α₀, r₀⟩; dsimp only at hp₀ hq₀ hr₀ ⊢
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀; set s₀ := 1 + (r₀ - 1) * y
  have hs₀_gt1 : 1 < s₀ := by dsimp [s₀]; nlinarith [hy.1]
  have hs₀_pos : 0 < s₀ := zero_lt_one.trans hs₀_gt1
  have hden_pos : 0 < 1 - r₀ ^ (2 * p₀) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hr₀ (by linarith))
  have hB₀_pos : 0 < (1 - s₀ ^ (2 * p₀)) / (1 - r₀ ^ (2 * p₀)) * (r₀ ^ 2 + α₀ ^ 2) ^ q₀ +
      (s₀ ^ (2 * p₀) - r₀ ^ (2 * p₀)) / (1 - r₀ ^ (2 * p₀)) * (1 + α₀ ^ 2 * r₀ ^ 2) ^ q₀ :=
    add_pos (mul_pos (div_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hs₀_gt1
      (by linarith))) hden_pos) (Real.rpow_pos_of_pos (by positivity) _))
      (mul_pos (div_pos (sub_pos.mpr (Real.rpow_lt_rpow_of_neg hs₀_pos
        (by dsimp [s₀]; nlinarith [hy.2]) (by linarith))) hden_pos)
        (Real.rpow_pos_of_pos (by positivity) _))
  have hcr : ContinuousAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.2) (p₀, q₀, α₀, r₀) :=
    continuousAt_snd.snd.snd
  have hcs : ContinuousAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ 1 + (w.2.2.2 - 1) * y) (p₀, q₀, α₀, r₀) :=
    continuousAt_const.add ((hcr.sub continuousAt_const).mul continuousAt_const)
  have hcs2p := hcs.rpow ((continuousAt_const (y := (2 : ℝ))).mul continuousAt_fst)
    (Or.inl hs₀_pos.ne')
  have hcr2p := hcr.rpow ((continuousAt_const (y := (2 : ℝ))).mul continuousAt_fst)
    (Or.inl hr₀_pos.ne')
  have h1 := ((hcr.pow 2).add (continuousAt_snd.snd.fst.pow 2)).rpow continuousAt_snd.fst
    (Or.inl (by positivity : r₀ ^ 2 + α₀ ^ 2 ≠ 0))
  have h2 := ((continuousAt_const (y := (1 : ℝ))).add
    ((continuousAt_snd.snd.fst.pow 2).mul (hcr.pow 2))).rpow continuousAt_snd.fst
      (Or.inl (by positivity : 1 + α₀ ^ 2 * r₀ ^ 2 ≠ 0))
  have hcB := (((continuousAt_const (y := (1 : ℝ))).sub hcs2p).div
    ((continuousAt_const (y := (1 : ℝ))).sub hcr2p) hden_pos.ne').mul h1 |>.add
    (((hcs2p.sub hcr2p).div ((continuousAt_const (y := (1 : ℝ))).sub hcr2p) hden_pos.ne').mul h2)
  have hBq := hcB.rpow ((continuousAt_const (y := (1 : ℝ))).div continuousAt_snd.fst hq₀.ne')
    (Or.inl hB₀_pos.ne')
  simp only [rescaledRadFPQ, radicandFPQ_def]
  exact ((hBq.sub (hcs.pow 2)).sub (((continuousAt_snd.snd.fst.pow 2).mul (hcr.pow 2)).mul
    (hcs.rpow (continuousAt_const (y := (-2 : ℝ))) (Or.inl hs₀_pos.ne')))).div
      ((hcr.sub continuousAt_const).pow 2) (pow_ne_zero 2 (sub_pos.mpr hr₀).ne')

/-! ### Part 2: Joint Continuity and Parameter-Slice Continuity -/

/-- Joint continuity of `(p, q, α, r) ↦ Θ_{p, q}{α, r}` on
`(-∞, -1] × [1, ∞) × [0, 1] × (1, ∞)`. -/
theorem continuousOn_periodThetaPQBrace_joint :
    ContinuousOn (fun w : ℝ × ℝ × ℝ × ℝ ↦ periodThetaPQBrace w.1 w.2.1 w.2.2.1 w.2.2.2)
      (Iic (-1) ×ˢ Ici 1 ×ˢ Icc 0 1 ×ˢ Ioi 1) := by
  intro w₀ ⟨hp₀, hq₀, ⟨hα₀_0, hα₀_1⟩, hr₀⟩
  have hp₀' : w₀.1 ≤ -1 := hp₀; have hq₀' : 1 ≤ w₀.2.1 := hq₀; have hr₀' : 1 < w₀.2.2.2 := hr₀
  refine (intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun y ↦ (Real.sqrt (2 * y * (1 - y)))⁻¹)
    (F := fun w y ↦ (Real.sqrt (rescaledRadFPQ w.1 w.2.1 w.2.2.1 w.2.2.2 y))⁻¹)
    (a := 0) (b := 1) (s := Iic (-1) ×ˢ Ici 1 ×ˢ Icc 0 1 ×ˢ Ioi 1) (x₀ := w₀)
    (Filter.Eventually.of_forall fun w ↦ by
      simp only [rescaledRadFPQ, radicandFPQ_def]
      exact (by measurability : Measurable _).aestronglyMeasurable.restrict)
    (Filter.Eventually.mono self_mem_nhdsWithin fun w ⟨hp, hq, ⟨hα0, hα1⟩, hr⟩ ↦
      rescaledRadFPQ_ae_bound hp hq hα0 hα1 hr)
    intervalIntegrable_inv_sqrt_two_y_one_sub_y ?_).congr_of_eventuallyEq
      (Filter.Eventually.mono self_mem_nhdsWithin fun w ⟨hp, hq, ⟨hα0, hα1⟩, hr⟩ ↦
        periodThetaPQBrace_eq_rescaled hp hq hα0 hα1 hr)
      (periodThetaPQBrace_eq_rescaled hp₀' hq₀' hα₀_0 hα₀_1 hr₀')
  filter_upwards [ae_ne_vol 1] with y hy1 hy
  rw [uIoc_of_le zero_le_one] at hy; have hy_oo : y ∈ Ioo 0 1 := ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩
  have hrad_pos := (mul_pos (mul_pos two_pos hy_oo.1) (sub_pos.mpr hy_oo.2)).trans_le
    (two_mul_y_one_sub_le_rescaledRadFPQ hp₀' hq₀' hα₀_0 hα₀_1 hr₀' hy_oo)
  exact (((continuousAt_rescaledRadFPQ_joint (by linarith) (by linarith) hr₀' hy_oo).sqrt).inv₀
    (Real.sqrt_pos.mpr hrad_pos).ne').continuousWithinAt

/-- Filter convergence of unique zeros for families of strictly increasing functions on an open
interval. -/
theorem tendsto_of_strictMonoOn_interior {α : Type*} {l : Filter α} {F : α → ℝ → ℝ}
    {I : α → Set ℝ} {u : α → ℝ} {a₀ u₀ b₀ : ℝ} (hab : a₀ < u₀ ∧ u₀ < b₀)
    (hev : ∀ᶠ z in l, Ioo a₀ b₀ ⊆ I z ∧ u z ∈ I z ∧ F z (u z) = 0 ∧ StrictMonoOn (F z) (I z))
    (hlo : ∀ y ∈ Ioo a₀ u₀, ∀ᶠ z in l, F z y < 0)
    (hhi : ∀ y ∈ Ioo u₀ b₀, ∀ᶠ z in l, 0 < F z y) : Tendsto u l (𝓝 u₀) := by
  rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · set c' := max c ((a₀ + u₀) / 2)
    filter_upwards [hev, hlo c' ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
      max_lt hc (by linarith)⟩] with z ⟨hsub, hu_mem, hFz, hmono⟩ _
    refine (le_max_left c ((a₀ + u₀) / 2)).trans_lt ?_; by_contra! hle
    linarith [hmono.monotoneOn hu_mem (hsub ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _),
      (max_lt hc (by linarith)).trans hab.2⟩) hle]
  · set c' := min c ((u₀ + b₀) / 2)
    filter_upwards [hev, hhi c' ⟨lt_min hc (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩] with z ⟨hsub, hu_mem, hFz, hmono⟩ _
    refine lt_of_lt_of_le ?_ (min_le_left c ((u₀ + b₀) / 2)); by_contra! hge
    linarith [hmono.monotoneOn (hsub ⟨hab.1.trans (lt_min hc (by linarith)),
      lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩) hu_mem hge]

private lemma continuousWithinAt_of_strictMonoOn_zero {X : Type*} [TopologicalSpace X]
    {F : X → ℝ → ℝ} {I : X → Set ℝ} {u : X → ℝ} {S : Set X} {a₀ b₀ : ℝ} {z₀ : X}
    (hab : a₀ < u z₀ ∧ u z₀ < b₀)
    (h₀ : Ioo a₀ b₀ ⊆ I z₀ ∧ u z₀ ∈ I z₀ ∧ F z₀ (u z₀) = 0 ∧ StrictMonoOn (F z₀) (I z₀))
    (hev : ∀ᶠ z in 𝓝[S] z₀,
      Ioo a₀ b₀ ⊆ I z ∧ u z ∈ I z ∧ F z (u z) = 0 ∧ StrictMonoOn (F z) (I z))
    (hcont : ∀ y ∈ Ioo a₀ b₀, ContinuousWithinAt (fun z ↦ F z y) S z₀) :
    ContinuousWithinAt u S z₀ :=
  tendsto_of_strictMonoOn_interior hab hev
    (fun y hy ↦ (hcont y ⟨hy.1, hy.2.trans hab.2⟩).eventually (Iio_mem_nhds
      (h₀.2.2.1 ▸ h₀.2.2.2 (h₀.1 ⟨hy.1, hy.2.trans hab.2⟩) h₀.2.1 hy.2)))
    (fun y hy ↦ (hcont y ⟨hab.1.trans hy.1, hy.2⟩).eventually (Ioi_mem_nhds
      (h₀.2.2.1 ▸ h₀.2.2.2 h₀.2.1 (h₀.1 ⟨hab.1.trans hy.1, hy.2⟩) hy.1)))

/-- Evaluation of `weightedConstLHS p q` at `(uCritPQ p q γ)^2` equals `γ` for `p < 0`,
`1 ≤ q`, and `0 < γ`. -/
theorem weightedConstLHS_uCritPQ_sq_eq {p q γ : ℝ} (hp : p < 0) (hq : 1 ≤ q) (hγ : 0 < γ) :
    weightedConstLHS p q ((uCritPQ p q γ) ^ 2) = γ := by
  set u := uCritPQ p q γ; have hu_pos : 0 < u := zero_lt_one.trans (uCritPQ_spec hp hq hγ).1
  have hr2 : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := rpow_neg_two_eq hu_pos
  have hw_pos : 0 < u ^ 2 + u ^ (-2 : ℝ) := by rw [hr2]; positivity
  have h1 : (u ^ 2) ^ (-p) * u ^ 2 = u ^ (2 - 2 * p) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]
    congr 1; push_cast; ring
  have h2 : (u ^ 2) ^ (-p) * (u ^ 2)⁻¹ = u ^ (-2 - 2 * p) := by
    rw [← Real.rpow_neg_one (u ^ 2), ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le,
      ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]; congr 1; push_cast; ring
  have hpow : (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * (u ^ 2 + u ^ (-2 : ℝ)) ^ (1 - q) = 1 := by
    rw [← Real.rpow_add hw_pos, show q - 1 + (1 - q) = 0 by ring, Real.rpow_zero]
  rw [weightedConstLHS_def, ← hr2, Real.div_rpow hw_pos.le zero_le_two]
  calc (u ^ 2) ^ (-p) * ((u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) / 2 ^ (q - 1)) *
          ((u ^ 2 - u ^ (-2 : ℝ)) / 2)
      = (u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * ((u ^ 2) ^ (-p) * u ^ 2 -
          (u ^ 2) ^ (-p) * (u ^ 2)⁻¹) / (2 ^ (q - 1) * 2) := by rw [hr2]; ring
    _ = ((u ^ 2 + u ^ (-2 : ℝ)) ^ (q - 1) * (u ^ 2 + u ^ (-2 : ℝ)) ^ (1 - q)) *
          (2 ^ q * γ) / 2 ^ q := by
        rw [h1, h2, uCritPQ_rpow_sub_eq hp hq hγ, ← Real.rpow_add_one zero_lt_two.ne',
          show q - 1 + 1 = q by ring]; ring
    _ = γ := by
        rw [hpow, one_mul, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos zero_lt_two q).ne']

private lemma continuousOn_uCritPQ_joint :
    ContinuousOn (fun w : ℝ × ℝ × ℝ ↦ uCritPQ w.1 w.2.1 w.2.2) (Iio 0 ×ˢ Ici 1 ×ˢ Ioi 0) := by
  rintro w₀ ⟨hp₀, hq₀, hγ₀⟩
  have hspec : ∀ w ∈ (Iio (0 : ℝ) ×ˢ Ici (1 : ℝ) ×ˢ Ioi (0 : ℝ)),
      Ioo 1 (uCritPQ w₀.1 w₀.2.1 w₀.2.2 + 1) ⊆ Ioi 1 ∧ uCritPQ w.1 w.2.1 w.2.2 ∈ Ioi 1 ∧
        weightedConstLHS w.1 w.2.1 ((uCritPQ w.1 w.2.1 w.2.2) ^ 2) - w.2.2 = 0 ∧
        StrictMonoOn (fun y ↦ weightedConstLHS w.1 w.2.1 (y ^ 2) - w.2.2) (Ioi 1) :=
    fun ⟨p, q, γ⟩ ⟨hp, hq, hγ⟩ ↦ ⟨fun _ hy ↦ hy.1, (uCritPQ_spec hp hq hγ).1,
      sub_eq_zero.mpr (weightedConstLHS_uCritPQ_sq_eq hp hq hγ),
      fun y₁ hy₁ y₂ hy₂ hlt ↦ sub_lt_sub_right (strictMonoOn_weightedConstLHS hp.le hq
        (one_le_pow₀ hy₁.le) (one_le_pow₀ hy₂.le)
        (pow_lt_pow_left₀ hlt (zero_lt_one.trans hy₁).le two_ne_zero)) γ⟩
  refine continuousWithinAt_of_strictMonoOn_zero (u := fun w ↦ uCritPQ w.1 w.2.1 w.2.2)
    (F := fun w y ↦ weightedConstLHS w.1 w.2.1 (y ^ 2) - w.2.2) (I := fun _ ↦ Ioi 1)
    (S := Iio 0 ×ˢ Ici 1 ×ˢ Ioi 0) (a₀ := 1) (b₀ := uCritPQ w₀.1 w₀.2.1 w₀.2.2 + 1)
    ⟨(uCritPQ_spec hp₀ hq₀ hγ₀).1, by linarith⟩ (hspec w₀ ⟨hp₀, hq₀, hγ₀⟩)
    (Filter.Eventually.mono self_mem_nhdsWithin hspec) fun y hy ↦ ?_
  have hy2 : 0 < y ^ 2 := sq_pos_of_pos (zero_lt_one.trans hy.1)
  have hw2 : 0 < (y ^ 2 + (y ^ 2)⁻¹) / 2 := by positivity
  simp only [weightedConstLHS_def]
  exact (((((continuousAt_const.rpow continuousAt_fst.neg (Or.inl hy2.ne')).mul
    (continuousAt_const.rpow (continuousAt_snd.fst.sub continuousAt_const)
      (Or.inl hw2.ne'))).mul continuousAt_const).sub continuousAt_snd.snd)).continuousWithinAt

private def barDomain4 : Set (ℝ × ℝ × ℝ × ℝ) :=
  {w | w.1 < 0 ∧ 1 ≤ w.2.1 ∧ (w.2.2.1, w.2.2.2) ∈ periodDomainBarD1 w.1 w.2.1}

private lemma continuousAt_energyWellPQ_joint {y : ℝ} (hy : 0 < y)
    {w₀ : ℝ × ℝ × ℝ × ℝ} (hp_ne : w₀.1 ≠ 0) (hq_ne : w₀.2.1 ≠ 0) :
    ContinuousAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ energyWellPQ w.1 w.2.1 w.2.2.1 y) w₀ := by
  have hw_pos : 0 < y ^ 2 + y ^ (-2 : ℝ) := by
    have := Real.rpow_pos_of_pos hy (-2 : ℝ); positivity
  simp only [energyWellPQ_def]
  exact (((continuousAt_const.rpow continuousAt_snd.fst (Or.inl hw_pos.ne')).div
    continuousAt_snd.fst hq_ne).sub ((((continuousAt_const.rpow continuousAt_snd.fst
      (Or.inl two_ne_zero)).mul continuousAt_snd.snd.fst).div continuousAt_fst hp_ne).mul
      (continuousAt_const.rpow (continuousAt_const.mul continuousAt_fst) (Or.inl hy.ne'))))

private lemma continuousOn_turningPQ_joint :
    ContinuousOn (fun w : ℝ × ℝ × ℝ × ℝ ↦ uPlusPQ w.1 w.2.1 w.2.2.1 w.2.2.2) barDomain4 ∧
      ContinuousOn (fun w : ℝ × ℝ × ℝ × ℝ ↦ uMinusPQ w.1 w.2.1 w.2.2.1 w.2.2.2) barDomain4 := by
  have hcrit : ContinuousOn (fun w : ℝ × ℝ × ℝ × ℝ ↦ uCritPQ w.1 w.2.1 w.2.2.1) barDomain4 :=
    fun w hw ↦ (continuousOn_uCritPQ_joint (w.1, w.2.1, w.2.2.1) ⟨hw.1, hw.2.1, hw.2.2.1⟩).comp
      (f := fun x : ℝ × ℝ × ℝ × ℝ ↦ (x.1, x.2.1, x.2.2.1))
      (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ ↦ (x.1, x.2.1, x.2.2.1)).continuousWithinAt
      fun _ hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1⟩
  refine ⟨fun w₀ ⟨hp₀, hq₀, hγ₀, hE₀⟩ ↦ ?_, fun w₀ ⟨hp₀, hq₀, hγ₀, hE₀⟩ ↦ ?_⟩
  · set uC₀ := uCritPQ w₀.1 w₀.2.1 w₀.2.2.1; set uP₀ := uPlusPQ w₀.1 w₀.2.1 w₀.2.2.1 w₀.2.2.2
    have hup₀ := (uPlusPQ_spec hp₀ hq₀ hγ₀ hE₀).1
    have ha₀_pos : 0 < (uC₀ + uP₀) / 2 :=
      (zero_lt_one.trans (uCritPQ_spec hp₀ hq₀ hγ₀).1).trans (by linarith)
    have hcond : ∀ w ∈ barDomain4, uCritPQ w.1 w.2.1 w.2.2.1 < (uC₀ + uP₀) / 2 →
        Ioo ((uC₀ + uP₀) / 2) (uP₀ + 1) ⊆ Ioi (uCritPQ w.1 w.2.1 w.2.2.1) ∧
          uPlusPQ w.1 w.2.1 w.2.2.1 w.2.2.2 ∈ Ioi (uCritPQ w.1 w.2.1 w.2.2.1) ∧
          energyWellPQ w.1 w.2.1 w.2.2.1 (uPlusPQ w.1 w.2.1 w.2.2.1 w.2.2.2) - w.2.2.2 = 0 ∧
          StrictMonoOn (fun y ↦ energyWellPQ w.1 w.2.1 w.2.2.1 y - w.2.2.2)
            (Ioi (uCritPQ w.1 w.2.1 w.2.2.1)) := fun w ⟨hp, hq, hγ, hE⟩ hclt ↦ by
      obtain ⟨hup_gt, hup_eq⟩ := uPlusPQ_spec hp hq hγ hE
      exact ⟨fun _ hy ↦ hclt.trans hy.1, hup_gt, sub_eq_zero.mpr hup_eq, fun _ hy₁ _ hy₂ hlt ↦
        sub_lt_sub_right (strictMonoOn_energyWellPQ_Ici hp hq hγ hy₁.le hy₂.le hlt) _⟩
    exact continuousWithinAt_of_strictMonoOn_zero (S := barDomain4) ⟨by linarith, by linarith⟩
      (hcond w₀ ⟨hp₀, hq₀, hγ₀, hE₀⟩ (by linarith))
      (Filter.Eventually.mono (Filter.inter_mem self_mem_nhdsWithin
        ((hcrit w₀ ⟨hp₀, hq₀, hγ₀, hE₀⟩).eventually (Iio_mem_nhds (by linarith))))
        fun w ⟨hw, h⟩ ↦ hcond w hw h)
      fun y hy ↦ ((continuousAt_energyWellPQ_joint (ha₀_pos.trans hy.1) hp₀.ne
        (zero_lt_one.trans_le hq₀).ne').sub continuousAt_snd.snd.snd).continuousWithinAt
  · set uC₀ := uCritPQ w₀.1 w₀.2.1 w₀.2.2.1; set uM₀ := uMinusPQ w₀.1 w₀.2.1 w₀.2.2.1 w₀.2.2.2
    obtain ⟨⟨hum₀_pos, hum₀_lt⟩, _⟩ := uMinusPQ_spec hp₀ hq₀ hγ₀ hE₀
    have ha₀_pos : 0 < uM₀ / 2 := half_pos hum₀_pos
    have hcond : ∀ w ∈ barDomain4, (uM₀ + uC₀) / 2 < uCritPQ w.1 w.2.1 w.2.2.1 →
        Ioo (uM₀ / 2) ((uM₀ + uC₀) / 2) ⊆ Ioo 0 (uCritPQ w.1 w.2.1 w.2.2.1) ∧
          uMinusPQ w.1 w.2.1 w.2.2.1 w.2.2.2 ∈ Ioo 0 (uCritPQ w.1 w.2.1 w.2.2.1) ∧
          w.2.2.2 - energyWellPQ w.1 w.2.1 w.2.2.1 (uMinusPQ w.1 w.2.1 w.2.2.1 w.2.2.2) = 0 ∧
          StrictMonoOn (fun y ↦ w.2.2.2 - energyWellPQ w.1 w.2.1 w.2.2.1 y)
            (Ioo 0 (uCritPQ w.1 w.2.1 w.2.2.1)) := fun w ⟨hp, hq, hγ, hE⟩ hcgt ↦ by
      obtain ⟨⟨hum_pos, hum_lt⟩, hum_eq⟩ := uMinusPQ_spec hp hq hγ hE
      exact ⟨fun _ hy ↦ ⟨ha₀_pos.trans hy.1, hy.2.trans hcgt⟩, ⟨hum_pos, hum_lt⟩,
        sub_eq_zero.mpr hum_eq.symm, fun _ hy₁ _ hy₂ hlt ↦ sub_lt_sub_left
          (strictAntiOn_energyWellPQ_Ioc hp hq hγ ⟨hy₁.1, hy₁.2.le⟩ ⟨hy₂.1, hy₂.2.le⟩ hlt) _⟩
    exact continuousWithinAt_of_strictMonoOn_zero (S := barDomain4) ⟨by linarith, by linarith⟩
      (hcond w₀ ⟨hp₀, hq₀, hγ₀, hE₀⟩ (by linarith))
      (Filter.Eventually.mono (Filter.inter_mem self_mem_nhdsWithin
        ((hcrit w₀ ⟨hp₀, hq₀, hγ₀, hE₀⟩).eventually (Ioi_mem_nhds (by linarith))))
        fun w ⟨hw, h⟩ ↦ hcond w hw h)
      fun y hy ↦ (continuousAt_snd.snd.snd.sub (continuousAt_energyWellPQ_joint
        (ha₀_pos.trans hy.1) hp₀.ne (zero_lt_one.trans_le hq₀).ne')).continuousWithinAt

/-- Joint continuity of `(p, q, γ, E) ↦ Θ_{p, q}(γ, E)` on
`{(p, q, γ, E) | p ≤ -1 ∧ 1 ≤ q ∧ (γ, E) ∈ \bar{D}_1(p, q)}`. -/
theorem continuousOn_periodThetaPQ_joint :
    ContinuousOn (fun w : ℝ × ℝ × ℝ × ℝ ↦ periodThetaPQ w.1 w.2.1 w.2.2.1 w.2.2.2)
      {w : ℝ × ℝ × ℝ × ℝ | w.1 ≤ -1 ∧ 1 ≤ w.2.1 ∧
        (w.2.2.1, w.2.2.2) ∈ periodDomainBarD1 w.1 w.2.1} := by
  set T₁ := {w : ℝ × ℝ × ℝ × ℝ | w.1 ≤ -1 ∧ 1 ≤ w.2.1 ∧
    (w.2.2.1, w.2.2.2) ∈ periodDomainBarD1 w.1 w.2.1}
  have hsub : T₁ ⊆ barDomain4 := fun _ ⟨hp, hq, hD⟩ ↦ ⟨by linarith, hq, hD⟩
  have hup := continuousOn_turningPQ_joint.1.mono hsub
  have hum := continuousOn_turningPQ_joint.2.mono hsub
  set Ψ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun w ↦
    (w.1, w.2.1, (uMinusPQ w.1 w.2.1 w.2.2.1 w.2.2.2 * uPlusPQ w.1 w.2.1 w.2.2.1 w.2.2.2)⁻¹,
      uPlusPQ w.1 w.2.1 w.2.2.1 w.2.2.2 / uMinusPQ w.1 w.2.1 w.2.2.1 w.2.2.2)
  have hΨ_cont : ContinuousOn Ψ T₁ :=
    continuousOn_fst.prodMk (continuousOn_snd.fst.prodMk (ContinuousOn.prodMk
      ((hum.mul hup).inv₀ fun w ⟨_, hq, hγ, hE⟩ ↦ by
        obtain ⟨⟨hm_pos, hm_lt⟩, _⟩ := uMinusPQ_spec (by linarith) hq hγ hE
        exact (mul_pos hm_pos (hm_pos.trans
          (hm_lt.trans (uPlusPQ_spec (by linarith) hq hγ hE).1))).ne')
      (hup.div hum fun w ⟨_, hq, hγ, hE⟩ ↦ (uMinusPQ_spec (by linarith) hq hγ hE).1.1.ne')))
  have hΨ_maps : MapsTo Ψ T₁ (Iic (-1) ×ˢ Ici 1 ×ˢ Icc 0 1 ×ˢ Ioi 1) := fun w ⟨hp, hq, hD⟩ ↦ by
    obtain ⟨⟨hα0, hα1, hr⟩, _, _⟩ := alpha_r_mem_periodDomainD2_and_inv (by linarith) hq hD
    exact ⟨hp, hq, ⟨hα0.le, hα1.le⟩, hr⟩
  exact (continuousOn_periodThetaPQBrace_joint.comp' hΨ_cont hΨ_maps).congr
    fun w ⟨_, hq, hD⟩ ↦ periodThetaPQ_eq_periodThetaPQBrace (by linarith) hq hD

/-- Continuity of `(α, r) ↦ Θ_{p, q}{α, r}` on `D_2` for `p ≤ -1` and `1 ≤ q`. -/
theorem continuousOn_periodThetaPQBrace {p q : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) :
    ContinuousOn (Function.uncurry (periodThetaPQBrace p q)) periodDomainD2 :=
  continuousOn_periodThetaPQBrace_joint.comp (f := fun y : ℝ × ℝ ↦ (p, q, y.1, y.2))
    (by fun_prop : Continuous fun y : ℝ × ℝ ↦ (p, q, y.1, y.2)).continuousOn
    fun _ hy ↦ ⟨hp, hq, ⟨hy.1.le, hy.2.1.le⟩, hy.2.2⟩

/-- Continuity of `(γ, E) ↦ Θ_{p, q}(γ, E)` on `\bar{D}_1(p, q)` for `p ≤ -1` and `1 ≤ q`. -/
theorem continuousOn_periodThetaPQ {p q : ℝ} (hp : p ≤ -1) (hq : 1 ≤ q) :
    ContinuousOn (Function.uncurry (periodThetaPQ p q)) (periodDomainBarD1 p q) :=
  continuousOn_periodThetaPQ_joint.comp (f := fun y : ℝ × ℝ ↦ (p, q, y.1, y.2))
    (by fun_prop : Continuous fun y : ℝ × ℝ ↦ (p, q, y.1, y.2)).continuousOn
    fun _ hy ↦ ⟨hp, hq, hy⟩

/-- Continuity of `p ↦ Θ_{p, q}{α, r}` on `(-∞, -1]` for `1 ≤ q` and `(α, r) ∈ D_2`. -/
theorem continuousOn_periodThetaPQBrace_p {q α r : ℝ} (hq : 1 ≤ q) (h : (α, r) ∈ periodDomainD2) :
    ContinuousOn (fun p ↦ periodThetaPQBrace p q α r) (Iic (-1)) :=
  continuousOn_periodThetaPQBrace_joint.comp (f := fun p' : ℝ ↦ (p', q, α, r))
    (by fun_prop : Continuous fun p' : ℝ ↦ (p', q, α, r)).continuousOn
    fun _ hp' ↦ ⟨hp', hq, ⟨h.1.le, h.2.1.le⟩, h.2.2⟩

/-- Continuity of `p ↦ Θ_{p, q}(γ, E)` on `{p | p ≤ -1 ∧ (γ, E) ∈ \bar{D}_1(p, q)}` for
`1 ≤ q`. -/
theorem continuousOn_periodThetaPQ_p {q γ E : ℝ} (hq : 1 ≤ q) :
    ContinuousOn (fun p ↦ periodThetaPQ p q γ E)
      {p | p ≤ -1 ∧ (γ, E) ∈ periodDomainBarD1 p q} :=
  continuousOn_periodThetaPQ_joint.comp (f := fun p' : ℝ ↦ (p', q, γ, E))
    (by fun_prop : Continuous fun p' : ℝ ↦ (p', q, γ, E)).continuousOn
    fun _ ⟨hp', hD'⟩ ↦ ⟨hp', hq, hD'⟩

/-- Continuity of `q ↦ Θ_{p, q}{α, r}` on `[1, ∞)` for `p ≤ -1` and `(α, r) ∈ D_2`. -/
theorem continuousOn_periodThetaPQBrace_q {p α r : ℝ}
    (hp : p ≤ -1) (h : (α, r) ∈ periodDomainD2) :
    ContinuousOn (fun q ↦ periodThetaPQBrace p q α r) (Ici 1) :=
  continuousOn_periodThetaPQBrace_joint.comp (f := fun q' : ℝ ↦ (p, q', α, r))
    (by fun_prop : Continuous fun q' : ℝ ↦ (p, q', α, r)).continuousOn
    fun _ hq' ↦ ⟨hp, hq', ⟨h.1.le, h.2.1.le⟩, h.2.2⟩

/-- Continuity of `q ↦ Θ_{p, q}(γ, E)` on `{q | 1 ≤ q ∧ (γ, E) ∈ \bar{D}_1(p, q)}` for
`p ≤ -1`. -/
theorem continuousOn_periodThetaPQ_q {p γ E : ℝ} (hp : p ≤ -1) :
    ContinuousOn (fun q ↦ periodThetaPQ p q γ E)
      {q | 1 ≤ q ∧ (γ, E) ∈ periodDomainBarD1 p q} :=
  continuousOn_periodThetaPQ_joint.comp (f := fun q' : ℝ ↦ (p, q', γ, E))
    (by fun_prop : Continuous fun q' : ℝ ↦ (p, q', γ, E)).continuousOn
    fun _ ⟨hq', hD'⟩ ↦ ⟨hp, hq', hD'⟩

/-- Continuity of `(α, r) ↦ Θ_p{α, r}` on `D_2` for `p ≤ -1`. -/
theorem continuousOn_periodThetaPBrace {p : ℝ} (hp : p ≤ -1) :
    ContinuousOn (Function.uncurry (periodThetaPBrace p)) periodDomainD2 :=
  (continuousOn_periodThetaPQBrace hp le_rfl).congr fun x _ ↦
    (periodThetaPQBrace_one p x.1 x.2).symm

/-- Continuity of `(γ, E) ↦ Θ_p(γ, E)` on `D_1(p)` for `p ≤ -1`. -/
theorem continuousOn_periodThetaP {p : ℝ} (hp : p ≤ -1) :
    ContinuousOn (Function.uncurry (periodThetaP p)) (periodDomainD1 p) := by
  rw [← periodDomainBarD1_one]
  exact (continuousOn_periodThetaPQ hp le_rfl).congr fun x _ ↦ (periodThetaPQ_one p x.1 x.2).symm

/-- Continuity of `p ↦ Θ_p{α, r}` on `(-∞, -1]` for `(α, r) ∈ D_2`. -/
theorem continuousOn_periodThetaPBrace_p {α r : ℝ} (h : (α, r) ∈ periodDomainD2) :
    ContinuousOn (fun p ↦ periodThetaPBrace p α r) (Iic (-1)) :=
  (continuousOn_periodThetaPQBrace_p le_rfl h).congr fun p _ ↦ (periodThetaPQBrace_one p α r).symm

/-- Continuity of `p ↦ Θ_p(γ, E)` on `{p | p ≤ -1 ∧ (γ, E) ∈ D_1(p)}`. -/
theorem continuousOn_periodThetaP_p {γ E : ℝ} :
    ContinuousOn (fun p ↦ periodThetaP p γ E) {p | p ≤ -1 ∧ (γ, E) ∈ periodDomainD1 p} := by
  have hset : {p | p ≤ -1 ∧ (γ, E) ∈ periodDomainD1 p} =
      {p | p ≤ -1 ∧ (γ, E) ∈ periodDomainBarD1 p 1} := by ext p; simp [periodDomainBarD1_one]
  rw [hset]
  exact (continuousOn_periodThetaPQ_p le_rfl).congr fun p _ ↦ (periodThetaPQ_one p γ E).symm

end Papers.arxiv_2405_04301
