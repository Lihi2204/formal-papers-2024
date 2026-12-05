module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fritz Gesztesy, Michael M. H. Pang, and Jonathan Stanfill,
"Logarithmic Refinements of a Power Weighted Hardy--Rellich-Type Inequality",
arXiv:2407.05212 (v1, 2024-07-06 preprint), https://arxiv.org/abs/2407.05212v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2407_05212.Defs

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Radial Logarithmic Scaling Profiles and Mode-Localized Test Functions for Optimality

This module constructs the smooth compactly supported radial logarithmic scaling profiles
`optRadialProfile a r₀ m` on $(0, r_0)$ and the single-mode Euclidean test functions
`optTestFun n γ r₀ j ℓ m` in $C_0^\infty(B_n(0; r_0) \setminus \{0\})$ needed to prove optimality
of the weighted Hardy--Rellich constant $A_{n,\gamma}$.

## Main declarations

* `Papers.arxiv_2407_05212.optBump`: fixed smooth bump function supported in $[-1/2, 1/2]$ with
  $\int_{\mathbb{R}} \mathrm{optBump}(u)^2\,du > 0$.
* `Papers.arxiv_2407_05212.optRadialProfile`: compactly supported radial profile
  $r \mapsto r^a\,\mathrm{optBump}((\ln r + m + 2 - \ln r_0) / (m + 1))$ on $(0, r_0)$.
* `Papers.arxiv_2407_05212.contDiff_optRadialProfile`,
  `Papers.arxiv_2407_05212.hasCompactSupport_and_tsupport_optRadialProfile`,
  `Papers.arxiv_2407_05212.optRadialProfile_pos_norm_sq_integral`,
  `Papers.arxiv_2407_05212.tendsto_optRadialProfile_first_quotient`,
  `Papers.arxiv_2407_05212.tendsto_optRadialProfile_second_quotient`: regularity, support,
  positivity of the
  weighted $L^2$-norm, and sharp scaling limits as $m \to \infty$.
* `Papers.arxiv_2407_05212.optTestFun`, `Papers.arxiv_2407_05212.optTestFun_smul_eq`,
  `Papers.arxiv_2407_05212.contDiff_optTestFun`,
  `Papers.arxiv_2407_05212.hasCompactSupport_and_tsupport_optTestFun`,
  `Papers.arxiv_2407_05212.sphericalFourierMode_optTestFun`,
  `Papers.arxiv_2407_05212.deriv_sphericalFourierMode_optTestFun`,
  `Papers.arxiv_2407_05212.iteratedDeriv_two_sphericalFourierMode_optTestFun`: single-mode test
  functions on
  $B_n(0; r_0) \setminus \{0\}$ with exact mode collapse onto `(j, ℓ)`.

## Source correspondence

* `main.tex` (`arXiv:2407.05212v1`, Section 2, proof of
  `\label{t2.3}` optimality): `Papers.arxiv_2407_05212.optRadialProfile`,
  `Papers.arxiv_2407_05212.optTestFun`,
  `Papers.arxiv_2407_05212.tendsto_optRadialProfile_second_quotient`,
  `Papers.arxiv_2407_05212.sphericalFourierMode_optTestFun`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Manifold Metric Module MvPolynomial Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2407_05212

open MeasureTheory

/-! ### Section 1: Fixed bump function and radial logarithmic scaling profiles -/

section RadialProfile

/-- Fixed smooth real bump function supported in `[-1/2, 1/2]` and equal to `1` on
`[-1/4, 1/4]`. -/
def optBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Topological support of `optBump` equals `[-1/2, 1/2]`. -/
theorem tsupport_optBump_eq : tsupport (optBump : ℝ → ℝ) = Icc (-1 / 2 : ℝ) (1 / 2) := by
  rw [optBump.tsupport_eq]
  change Metric.closedBall (0 : ℝ) (1 / 2) = Icc (-1 / 2 : ℝ) (1 / 2)
  rw [Real.closedBall_eq_Icc]
  norm_num

/-- Strict positivity of `∫ u : ℝ, (optBump u) ^ 2`. -/
theorem integral_optBump_sq_pos : 0 < ∫ u : ℝ, (optBump u) ^ 2 := by
  have hc : Continuous (fun u : ℝ ↦ (optBump u) ^ 2) :=
    (optBump.contDiff (n := (⊤ : ℕ∞))).continuous.pow 2
  have hs : HasCompactSupport (fun u : ℝ ↦ (optBump u) ^ 2) := by
    simpa only [Function.comp_def] using
      optBump.hasCompactSupport.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)
  have hi : Integrable (fun u : ℝ ↦ (optBump u) ^ 2) := hc.integrable_of_hasCompactSupport hs
  refine (integral_pos_iff_support_of_nonneg (fun u ↦ sq_nonneg (optBump u)) hi).mpr ?_
  have hsub : Metric.ball (0 : ℝ) (1 / 4) ⊆ Function.support (fun u : ℝ ↦ (optBump u) ^ 2) := by
    intro u hu
    have hu' : u ∈ Metric.closedBall (0 : ℝ) optBump.rIn := ball_subset_closedBall hu
    have h1 : optBump u = 1 := optBump.one_of_mem_closedBall hu'
    simp [h1]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : ℝ) (by norm_num)) (measure_mono hsub)

/-- Smooth radial logarithmic scaling profile on `(0, r₀)`:
`optRadialProfile a r₀ m r = r ^ a * optBump ((log r + (m + 2 - log r₀)) / (m + 1))` for `0 < r`
and `0` for `r ≤ 0`. -/
def optRadialProfile (a r₀ : ℝ) (m : ℕ) (r : ℝ) : ℝ :=
  if 0 < r then
    r ^ a * optBump ((Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1))
  else 0

/-- Definitional unfolding of `optRadialProfile`. -/
theorem optRadialProfile_def (a r₀ : ℝ) (m : ℕ) (r : ℝ) :
    optRadialProfile a r₀ m r =
      if 0 < r then
        r ^ a * optBump ((Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1))
      else 0 := rfl

@[simp]
theorem optRadialProfile_of_pos (a r₀ : ℝ) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    optRadialProfile a r₀ m r =
      r ^ a * optBump ((Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1)) :=
  ite_eq_left_iff.mpr fun h ↦ (h hr).elim

@[simp]
theorem optRadialProfile_of_nonpos (a r₀ : ℝ) (m : ℕ) {r : ℝ} (hr : r ≤ 0) :
    optRadialProfile a r₀ m r = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (not_le.mpr h hr).elim

private lemma optRadialProfile_support_bounds (a : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (m : ℕ) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < r₀ ∧
      ∀ r : ℝ, r ∉ Ioo lo hi → optRadialProfile a r₀ m r = 0 := by
  set s : ℝ := (m : ℝ) + 1
  set lo_pt : ℝ := r₀ * Real.exp (-3 * s / 2 - 1)
  set hi_pt : ℝ := r₀ * Real.exp (-s / 2 - 1)
  have hs : 0 < s := by dsimp [s]; positivity
  have hlo_pos : 0 < lo_pt := mul_pos hr₀ (Real.exp_pos _)
  have hlo_hi : lo_pt < hi_pt := by
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hr₀
    linarith
  have hhi_lt : hi_pt < r₀ := by
    have hexp : Real.exp (-s / 2 - 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    simpa [hi_pt] using mul_lt_mul_of_pos_left hexp hr₀
  refine ⟨lo_pt / 2, (hi_pt + r₀) / 2, half_pos hlo_pos, by linarith, by linarith, fun r hr ↦ ?_⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · exact optRadialProfile_of_nonpos a r₀ m hr0
  · rw [optRadialProfile_of_pos a r₀ m hr0]
    set u : ℝ := (Real.log r + (s + 1 - Real.log r₀)) / s
    have hu_eq : (Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1) = u := by
      dsimp [u, s]; ring
    rw [hu_eq]
    suffices hnot : u ∉ tsupport (optBump : ℝ → ℝ) by
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    rw [tsupport_optBump_eq, mem_Icc, not_and_or, not_le, not_le]
    have hr_out : r ≤ lo_pt / 2 ∨ (hi_pt + r₀) / 2 ≤ r := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
      exact hr
    rcases hr_out with hle | hge
    · left
      have hrl : r < lo_pt := lt_of_le_of_lt hle (by linarith)
      have hlog : Real.log r < Real.log lo_pt := Real.log_lt_log hr0 hrl
      have hlog_lo : Real.log lo_pt = Real.log r₀ + (-3 * s / 2 - 1) := by
        dsimp [lo_pt]
        rw [Real.log_mul hr₀.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hlog_lo] at hlog
      dsimp [u]
      rw [div_lt_iff₀ hs]
      linarith
    · right
      have hrh : hi_pt < r := lt_of_lt_of_le (by linarith) hge
      have hlog : Real.log hi_pt < Real.log r := Real.log_lt_log (mul_pos hr₀ (Real.exp_pos _)) hrh
      have hlog_hi : Real.log hi_pt = Real.log r₀ + (-s / 2 - 1) := by
        dsimp [hi_pt]
        rw [Real.log_mul hr₀.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hlog_hi] at hlog
      dsimp [u]
      rw [lt_div_iff₀ hs]
      linarith

/-- Global smoothness `ContDiff ℝ ∞` of `optRadialProfile a r₀ m` on `ℝ` for `0 < r₀`. -/
theorem contDiff_optRadialProfile (a : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (m : ℕ) :
    ContDiff ℝ ∞ (optRadialProfile a r₀ m) := by
  obtain ⟨lo, hi, hlo, hlt, _, hzero⟩ := optRadialProfile_support_bounds a hr₀ m
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases le_or_gt r (lo / 2) with hr | hr
  · have hev : optRadialProfile a r₀ m =ᶠ[𝓝 r] 0 := by
      filter_upwards [Iio_mem_nhds (by linarith : r < lo)] with t (ht : t < lo)
      exact hzero t fun hm ↦ (not_le.mpr hm.1) ht.le
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hr_pos : 0 < r := by linarith
    have hev : optRadialProfile a r₀ m =ᶠ[𝓝 r] fun t : ℝ ↦
        t ^ a * optBump ((Real.log t + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with t (ht : 0 < t)
      exact optRadialProfile_of_pos a r₀ m ht
    have hpow : ContDiffAt ℝ ∞ (fun t : ℝ ↦ t ^ a) r :=
      Real.contDiffAt_rpow_const_of_ne hr_pos.ne'
    have hlog : ContDiffAt ℝ ∞ Real.log r := Real.contDiffAt_log.mpr hr_pos.ne'
    have haff : ContDiffAt ℝ ∞
        (fun t : ℝ ↦ (Real.log t + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1)) r :=
      (hlog.add contDiffAt_const).div_const _
    have hbump : ContDiffAt ℝ ∞ (fun t : ℝ ↦
        optBump ((Real.log t + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1))) r :=
      (optBump.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp r haff
    exact (hpow.mul hbump).congr_of_eventuallyEq hev

/-- Compact support and support containment `tsupport ⊆ Ioo 0 r₀` for `optRadialProfile a r₀ m`. -/
theorem hasCompactSupport_and_tsupport_optRadialProfile (a : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (m : ℕ) :
    HasCompactSupport (optRadialProfile a r₀ m) ∧
      tsupport (optRadialProfile a r₀ m) ⊆ Ioo (0 : ℝ) r₀ := by
  obtain ⟨lo, hi, hlo, hlt, hhi, hzero⟩ := optRadialProfile_support_bounds a hr₀ m
  have hsub : Function.support (optRadialProfile a r₀ m) ⊆ Icc lo hi := fun r hr ↦ by
    by_contra hnot
    exact hr (hzero r fun hm ↦ hnot ⟨hm.1.le, hm.2.le⟩)
  have hts : tsupport (optRadialProfile a r₀ m) ⊆ Icc lo hi :=
    isClosed_Icc.closure_subset_iff.mpr hsub
  refine ⟨HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub, ?_⟩
  exact hts.trans fun r hr ↦ ⟨lt_of_lt_of_le hlo hr.1, lt_of_le_of_lt hr.2 hhi⟩

private lemma deriv_optRadialProfile_of_pos (a r₀ : ℝ) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (optRadialProfile a r₀ m) r = r ^ (a - 1) *
      (a * optBump ((Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1)) +
        ((m : ℝ) + 1)⁻¹ *
          deriv optBump ((Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1))) := by
  set s : ℝ := (m : ℝ) + 1
  set T : ℝ := (m : ℝ) + 2 - Real.log r₀
  set u : ℝ → ℝ := fun t ↦ (Real.log t + T) / s
  have hev : optRadialProfile a r₀ m =ᶠ[𝓝 r] fun t ↦ t ^ a * optBump (u t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
    exact optRadialProfile_of_pos a r₀ m ht
  have hs_ne : s ≠ 0 := by dsimp [s]; positivity
  have hd_u : HasDerivAt u ((s * r)⁻¹) r := by
    have hlog := Real.hasDerivAt_log hr.ne'
    have h1 := (hlog.add_const T).div_const s
    convert h1 using 1
    field_simp [hs_ne, hr.ne']
  have hd_b : HasDerivAt (fun t ↦ optBump (u t)) (deriv optBump (u r) * (s * r)⁻¹) r :=
    ((optBump.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp r hd_u
  have hd_p : HasDerivAt (fun t : ℝ ↦ t ^ a) (a * r ^ (a - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hd_prod := hd_p.fun_mul hd_b
  rw [hev.deriv_eq, hd_prod.deriv]
  have hpow : r ^ a = r * r ^ (a - 1) := by
    conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add hr, Real.rpow_one]
  rw [hpow]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne, hs_ne]
  ring

private lemma iteratedDeriv_two_optRadialProfile_of_pos (a r₀ : ℝ) (m : ℕ) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv 2 (optRadialProfile a r₀ m) r = r ^ (a - 2) *
      (a * (a - 1) * optBump ((Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1)) +
        (2 * a - 1) * ((m : ℝ) + 1)⁻¹ *
          deriv optBump ((Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1)) +
        ((m : ℝ) + 1)⁻¹ ^ 2 *
          iteratedDeriv 2 optBump
            ((Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1))) := by
  set s : ℝ := (m : ℝ) + 1
  set T : ℝ := (m : ℝ) + 2 - Real.log r₀
  set u : ℝ → ℝ := fun t ↦ (Real.log t + T) / s
  have hs_ne : s ≠ 0 := by dsimp [s]; positivity
  let g : ℝ → ℝ := fun t ↦ a * optBump (u t) + s⁻¹ * deriv optBump (u t)
  have hev : deriv (optRadialProfile a r₀ m) =ᶠ[𝓝 r] fun t ↦ t ^ (a - 1) * g t := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
    exact deriv_optRadialProfile_of_pos a r₀ m ht
  have hd_u : HasDerivAt u ((s * r)⁻¹) r := by
    convert ((Real.hasDerivAt_log hr.ne').add_const T).div_const s using 1
    field_simp [hs_ne, hr.ne']
  have hb_cd : ContDiff ℝ ∞ (optBump : ℝ → ℝ) := optBump.contDiff
  have hdb_diff : Differentiable ℝ (deriv (optBump : ℝ → ℝ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (hb_cd.of_le (by simp)) |>.2.2).differentiable
      one_ne_zero
  have hd_b0 : HasDerivAt (fun t ↦ optBump (u t)) (deriv optBump (u r) * (s * r)⁻¹) r :=
    (hb_cd.differentiable (by simp) _).hasDerivAt.comp r hd_u
  have hd_b1 : HasDerivAt (fun t ↦ deriv optBump (u t))
      (iteratedDeriv 2 optBump (u r) * (s * r)⁻¹) r := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdb_diff _).hasDerivAt.comp r hd_u
  have hd_g : HasDerivAt g
      (a * (deriv optBump (u r) * (s * r)⁻¹) +
        s⁻¹ * (iteratedDeriv 2 optBump (u r) * (s * r)⁻¹)) r :=
    (hd_b0.const_mul a).add (hd_b1.const_mul s⁻¹)
  have hd_p : HasDerivAt (fun t : ℝ ↦ t ^ (a - 1)) ((a - 1) * r ^ (a - 2)) r := by
    convert Real.hasDerivAt_rpow_const (x := r) (p := a - 1) (Or.inl hr.ne') using 1
    rw [show a - 1 - 1 = a - 2 by ring]
  have hd_prod := hd_p.fun_mul hd_g
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hd_prod.deriv]
  have hpow : r ^ (a - 1) = r * r ^ (a - 2) := by
    conv_lhs => rw [show a - 1 = 1 + (a - 2) by ring, Real.rpow_add hr, Real.rpow_one]
  rw [hpow]
  have hr_ne : r ≠ 0 := hr.ne'
  dsimp only [g]
  field_simp [hr_ne, hs_ne]
  ring

private lemma integral_Ioo_inv_mul_comp_optBump {r₀ : ℝ} (hr₀ : 0 < r₀) (m : ℕ)
    {Φ : ℝ → ℝ} (hΦ_ts : tsupport Φ ⊆ Icc (-1 / 2 : ℝ) (1 / 2)) :
    ∫ r in Ioo (0 : ℝ) r₀,
        r⁻¹ * Φ ((Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1)) =
      ((m : ℝ) + 1) * ∫ u : ℝ, Φ u := by
  set s : ℝ := (m : ℝ) + 1
  set T : ℝ := (m : ℝ) + 2 - Real.log r₀
  have hs : 0 < s := by dsimp [s]; positivity
  have hzero_ge : ∀ r, r₀ ≤ r → Φ ((Real.log r + T) / s) = 0 := by
    intro r hrr
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle := (hΦ_ts hmem).2
    have hlog : Real.log r₀ ≤ Real.log r := Real.log_le_log hr₀ hrr
    have hu_gt : 1 < (Real.log r + T) / s := by
      rw [lt_div_iff₀ hs]
      dsimp [T, s] at *
      linarith
    linarith
  have hIoo_eq : ∫ r in Ioo (0 : ℝ) r₀, r⁻¹ * Φ ((Real.log r + T) / s) =
      ∫ r in Ioi (0 : ℝ), r⁻¹ * Φ ((Real.log r + T) / s) := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun r (hr : r ∈ Ioo 0 r₀) ↦ hr.1) fun r (hr : r ∈ Ioi 0 \ Ioo 0 r₀) ↦ ?_).symm
    have hge : r₀ ≤ r := not_lt.mp fun hlt ↦ hr.2 ⟨hr.1, hlt⟩
    simp [hzero_ge r hge]
  rw [hIoo_eq, ← MeasureTheory.integral_comp_exp]
  have heq_exp : (fun x : ℝ ↦ Real.exp x • ((Real.exp x)⁻¹ * Φ ((Real.log (Real.exp x) + T) / s))) =
      fun x : ℝ ↦ (fun y : ℝ ↦ Φ (y / s)) (x + T) := by
    ext x
    rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos x).ne', one_mul, Real.log_exp]
  rw [heq_exp, integral_add_right_eq_self (fun y : ℝ ↦ Φ (y / s)) T,
    Measure.integral_comp_div Φ s, smul_eq_mul, abs_of_pos hs]

/-- Strict positivity of the weighted $L^2$-integral
$\int_0^{r_0} r^{\gamma + n - 5} |\mathrm{optRadialProfile}((4-\gamma-n)/2, r_0, m, r)|^2\,dr$
for every $r_0 > 0$, $n : \mathbb{N}$, $\gamma \in \mathbb{R}$, and $m : \mathbb{N}$. -/
theorem optRadialProfile_pos_norm_sq_integral {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) (γ : ℝ)
    (m : ℕ) :
    0 < ∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 5) *
      ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m r‖ ^ 2 := by
  set a : ℝ := (4 - γ - (n : ℝ)) / 2
  set s : ℝ := (m : ℝ) + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have heq : ∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 5) *
      ‖optRadialProfile a r₀ m r‖ ^ 2 =
      ∫ r in Ioo (0 : ℝ) r₀, r⁻¹ *
        (optBump ((Real.log r + ((m : ℝ) + 2 - Real.log r₀)) / ((m : ℝ) + 1))) ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_pos : 0 < r := hr.1
    rw [optRadialProfile_of_pos a r₀ m hr_pos, Real.norm_eq_abs, sq_abs, mul_pow]
    have hpow : r ^ (γ + (n : ℝ) - 5) * (r ^ a) ^ 2 = r⁻¹ := by
      rw [← Real.rpow_natCast (r ^ a) 2, ← Real.rpow_mul hr_pos.le, ← Real.rpow_add hr_pos,
        ← Real.rpow_neg_one]
      congr 1
      dsimp [a]
      ring
    rw [← mul_assoc, hpow]
  have hts : tsupport (fun u : ℝ ↦ (optBump u) ^ 2) ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
    rw [← tsupport_optBump_eq]
    exact closure_minimal (fun u hu ↦ subset_tsupport _ (by simpa using hu))
      (isClosed_tsupport (optBump : ℝ → ℝ))
  rw [heq, integral_Ioo_inv_mul_comp_optBump hr₀ m hts]
  exact mul_pos hs integral_optBump_sq_pos

/-- First-order scaling quotient limit for `optRadialProfile ((4 - γ - n) / 2) r₀ m`:
$\frac{\int_0^{r_0} r^{\gamma + n - 3} |f_m'(r)|^2\,dr}
{\int_0^{r_0} r^{\gamma + n - 5} |f_m(r)|^2\,dr} \to \frac{(4 - \gamma - n)^2}{4}$ as
$m \to \infty$. -/
theorem tendsto_optRadialProfile_first_quotient {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) (γ : ℝ) :
    Tendsto (fun m : ℕ ↦
      (∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 3) *
        ‖deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m) r‖ ^ 2) /
      (∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 5) *
        ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m r‖ ^ 2))
      atTop (𝓝 ((4 - γ - (n : ℝ)) ^ 2 / 4)) := by
  set a : ℝ := (4 - γ - (n : ℝ)) / 2
  let v₀ : ℝ → ℝ := optBump
  let v₁ : ℝ → ℝ := deriv optBump
  have hts₀ : tsupport v₀ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := le_of_eq tsupport_optBump_eq
  have hts₁ : tsupport v₁ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) :=
    Subset.trans tsupport_deriv_subset hts₀
  have hc₀ : Continuous v₀ := (optBump.contDiff (n := (⊤ : ℕ∞))).continuous
  have hc₁ : Continuous v₁ := (optBump.contDiff (n := 1)).continuous_deriv le_rfl
  have hs₀ : HasCompactSupport v₀ := optBump.hasCompactSupport
  have hs₁ : HasCompactSupport v₁ := optBump.hasCompactSupport.deriv
  have hi00 : Integrable (fun u : ℝ ↦ v₀ u ^ 2) :=
    ((continuous_pow 2).comp hc₀).integrable_of_hasCompactSupport <| by
      simpa only [Function.comp_def] using hs₀.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)
  have hi01 : Integrable (fun u : ℝ ↦ v₀ u * v₁ u) :=
    (hc₀.mul hc₁).integrable_of_hasCompactSupport hs₀.mul_right
  have hi11 : Integrable (fun u : ℝ ↦ v₁ u ^ 2) :=
    ((continuous_pow 2).comp hc₁).integrable_of_hasCompactSupport <| by
      simpa only [Function.comp_def] using hs₁.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)
  let I₀ := ∫ u : ℝ, v₀ u ^ 2
  let I₀₁ := ∫ u : ℝ, v₀ u * v₁ u
  let I₁₁ := ∫ u : ℝ, v₁ u ^ 2
  have hI₀_pos : 0 < I₀ := integral_optBump_sq_pos
  have hform (m : ℕ) :
      (∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 3) *
        ‖deriv (optRadialProfile a r₀ m) r‖ ^ 2) /
      (∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 5) *
        ‖optRadialProfile a r₀ m r‖ ^ 2) =
      a ^ 2 + (2 * a * ((m : ℝ) + 1)⁻¹ * I₀₁ + ((m : ℝ) + 1)⁻¹ ^ 2 * I₁₁) / I₀ := by
    set s : ℝ := (m : ℝ) + 1
    have hs : 0 < s := by dsimp [s]; positivity
    let Φ₀ : ℝ → ℝ := fun u ↦ v₀ u ^ 2
    let Φ₁ : ℝ → ℝ := fun u ↦ (a * v₀ u + s⁻¹ * v₁ u) ^ 2
    have htsΦ₀ : tsupport Φ₀ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [← tsupport_optBump_eq]
      exact closure_minimal (fun u hu ↦ subset_tsupport _ (by simpa [Φ₀] using hu))
        (isClosed_tsupport (optBump : ℝ → ℝ))
    have htsΦ₁ : tsupport Φ₁ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
      refine closure_minimal (fun u hu ↦ ?_) isClosed_Icc
      by_contra hnot
      have h0 : v₀ u = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hts₀ hm)
      have h1 : v₁ u = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hts₁ hm)
      apply hu
      simp [Φ₁, h0, h1]
    have hden : ∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 5) * ‖optRadialProfile a r₀ m r‖ ^ 2 =
        s * I₀ := by
      rw [← integral_Ioo_inv_mul_comp_optBump hr₀ m htsΦ₀]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [optRadialProfile_of_pos a r₀ m hr.1, Real.norm_eq_abs, sq_abs, mul_pow]
      have hpow : r ^ (γ + (n : ℝ) - 5) * (r ^ a) ^ 2 = r⁻¹ := by
        rw [← Real.rpow_natCast (r ^ a) 2, ← Real.rpow_mul hr.1.le, ← Real.rpow_add hr.1,
          ← Real.rpow_neg_one]
        congr 1; dsimp [a]; ring
      rw [← mul_assoc, hpow]
    have hnum : ∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 3) *
        ‖deriv (optRadialProfile a r₀ m) r‖ ^ 2 =
        s * (a ^ 2 * I₀ + 2 * a * s⁻¹ * I₀₁ + s⁻¹ ^ 2 * I₁₁) := by
      have hsub_num : ∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 3) *
          ‖deriv (optRadialProfile a r₀ m) r‖ ^ 2 =
          s * ∫ u : ℝ, Φ₁ u := by
        rw [← integral_Ioo_inv_mul_comp_optBump hr₀ m htsΦ₁]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [deriv_optRadialProfile_of_pos a r₀ m hr.1, Real.norm_eq_abs, sq_abs, mul_pow]
        have hpow : r ^ (γ + (n : ℝ) - 3) * (r ^ (a - 1)) ^ 2 = r⁻¹ := by
          rw [← Real.rpow_natCast (r ^ (a - 1)) 2, ← Real.rpow_mul hr.1.le, ← Real.rpow_add hr.1,
            ← Real.rpow_neg_one]
          congr 1; dsimp [a]; ring
        rw [← mul_assoc, hpow]
      have hsplit : ∫ u : ℝ, Φ₁ u = a ^ 2 * I₀ + 2 * a * s⁻¹ * I₀₁ + s⁻¹ ^ 2 * I₁₁ := by
        have hexp (u : ℝ) : Φ₁ u =
            (a ^ 2 * v₀ u ^ 2 + (2 * a * s⁻¹) * (v₀ u * v₁ u)) + s⁻¹ ^ 2 * v₁ u ^ 2 := by
          dsimp [Φ₁]; ring
        have hi_01 : Integrable (fun u ↦ a ^ 2 * v₀ u ^ 2 + (2 * a * s⁻¹) * (v₀ u * v₁ u)) :=
          (hi00.const_mul _).add (hi01.const_mul _)
        simp_rw [hexp]
        rw [integral_add hi_01 (hi11.const_mul _),
          integral_add (hi00.const_mul _) (hi01.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hsub_num, hsplit]
    rw [hnum, hden]
    field_simp [hs.ne', hI₀_pos.ne']
    ring
  simp_rw [hform]
  have hinv_t : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun m : ℕ ↦ a ^ 2 +
      (2 * a * ((m : ℝ) + 1)⁻¹ * I₀₁ + ((m : ℝ) + 1)⁻¹ ^ 2 * I₁₁) / I₀)
      atTop (𝓝 (a ^ 2 + (2 * a * 0 * I₀₁ + 0 ^ 2 * I₁₁) / I₀)) :=
    tendsto_const_nhds.add
      (((((tendsto_const_nhds.mul hinv_t).mul tendsto_const_nhds).add
        ((hinv_t.pow 2).mul tendsto_const_nhds))).div_const I₀)
  convert hlim using 2
  dsimp [a]
  ring

/-- Second-order scaling quotient limit for `optRadialProfile ((4 - γ - n) / 2) r₀ m`:
$\frac{\int_0^{r_0} r^{\gamma + n - 1} |f_m''(r)|^2\,dr}
{\int_0^{r_0} r^{\gamma + n - 5} |f_m(r)|^2\,dr} \to
\frac{(2 - \gamma - n)^2 (4 - \gamma - n)^2}{16}$ as $m \to \infty$. -/
theorem tendsto_optRadialProfile_second_quotient {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ) (γ : ℝ) :
    Tendsto (fun m : ℕ ↦
      (∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 1) *
        ‖iteratedDeriv 2 (optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m) r‖ ^ 2) /
      (∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 5) *
        ‖optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m r‖ ^ 2))
      atTop (𝓝 (((2 - γ - (n : ℝ)) ^ 2 * (4 - γ - (n : ℝ)) ^ 2) / 16)) := by
  set a : ℝ := (4 - γ - (n : ℝ)) / 2
  let v₀ : ℝ → ℝ := optBump
  let v₁ : ℝ → ℝ := deriv optBump
  let v₂ : ℝ → ℝ := iteratedDeriv 2 optBump
  have hts₀ : tsupport v₀ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := le_of_eq tsupport_optBump_eq
  have hts₁ : tsupport v₁ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) :=
    Subset.trans tsupport_deriv_subset hts₀
  have hts₂ : tsupport v₂ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
    simpa [v₂, iteratedDeriv_succ, iteratedDeriv_one] using
      Subset.trans tsupport_deriv_subset hts₁
  have hc₀ : Continuous v₀ := (optBump.contDiff (n := (⊤ : ℕ∞))).continuous
  have hc₁ : Continuous v₁ := (optBump.contDiff (n := 1)).continuous_deriv le_rfl
  have hc₂ : Continuous v₂ := (optBump.contDiff (n := 2)).continuous_iteratedDeriv 2 le_rfl
  have hs₀ : HasCompactSupport v₀ := optBump.hasCompactSupport
  have hs₁ : HasCompactSupport v₁ := optBump.hasCompactSupport.deriv
  have hs₂ : HasCompactSupport v₂ := by
    simpa [v₂, iteratedDeriv_succ, iteratedDeriv_one] using hs₁.deriv
  have hi00 : Integrable (fun u : ℝ ↦ v₀ u ^ 2) :=
    ((continuous_pow 2).comp hc₀).integrable_of_hasCompactSupport <| by
      simpa only [Function.comp_def] using hs₀.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)
  have hi11 : Integrable (fun u : ℝ ↦ v₁ u ^ 2) :=
    ((continuous_pow 2).comp hc₁).integrable_of_hasCompactSupport <| by
      simpa only [Function.comp_def] using hs₁.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)
  have hi22 : Integrable (fun u : ℝ ↦ v₂ u ^ 2) :=
    ((continuous_pow 2).comp hc₂).integrable_of_hasCompactSupport <| by
      simpa only [Function.comp_def] using hs₂.comp_left (g := fun y : ℝ ↦ y ^ 2) (by norm_num)
  have hi01 : Integrable (fun u : ℝ ↦ v₀ u * v₁ u) :=
    (hc₀.mul hc₁).integrable_of_hasCompactSupport hs₀.mul_right
  have hi02 : Integrable (fun u : ℝ ↦ v₀ u * v₂ u) :=
    (hc₀.mul hc₂).integrable_of_hasCompactSupport hs₀.mul_right
  have hi12 : Integrable (fun u : ℝ ↦ v₁ u * v₂ u) :=
    (hc₁.mul hc₂).integrable_of_hasCompactSupport hs₁.mul_right
  let I₀ := ∫ u : ℝ, v₀ u ^ 2
  let I₁₁ := ∫ u : ℝ, v₁ u ^ 2
  let I₂₂ := ∫ u : ℝ, v₂ u ^ 2
  let I₀₁ := ∫ u : ℝ, v₀ u * v₁ u
  let I₀₂ := ∫ u : ℝ, v₀ u * v₂ u
  let I₁₂ := ∫ u : ℝ, v₁ u * v₂ u
  have hI₀_pos : 0 < I₀ := integral_optBump_sq_pos
  let b₀ : ℝ := a * (a - 1)
  let b₁ : ℝ := 2 * a - 1
  have hform (m : ℕ) :
      (∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 1) *
        ‖iteratedDeriv 2 (optRadialProfile a r₀ m) r‖ ^ 2) /
      (∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 5) *
        ‖optRadialProfile a r₀ m r‖ ^ 2) =
      b₀ ^ 2 +
        (2 * b₀ * b₁ * ((m : ℝ) + 1)⁻¹ * I₀₁ +
          ((m : ℝ) + 1)⁻¹ ^ 2 * (b₁ ^ 2 * I₁₁ + 2 * b₀ * I₀₂) +
          2 * b₁ * ((m : ℝ) + 1)⁻¹ ^ 3 * I₁₂ +
          ((m : ℝ) + 1)⁻¹ ^ 4 * I₂₂) / I₀ := by
    set s : ℝ := (m : ℝ) + 1
    have hs : 0 < s := by dsimp [s]; positivity
    let Φ₀ : ℝ → ℝ := fun u ↦ v₀ u ^ 2
    let Φ₂ : ℝ → ℝ := fun u ↦ (b₀ * v₀ u + b₁ * s⁻¹ * v₁ u + s⁻¹ ^ 2 * v₂ u) ^ 2
    have htsΦ₀ : tsupport Φ₀ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
      rw [← tsupport_optBump_eq]
      exact closure_minimal (fun u hu ↦ subset_tsupport _ (by simpa [Φ₀] using hu))
        (isClosed_tsupport (optBump : ℝ → ℝ))
    have htsΦ₂ : tsupport Φ₂ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
      refine closure_minimal (fun u hu ↦ ?_) isClosed_Icc
      by_contra hnot
      have h0 : v₀ u = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hts₀ hm)
      have h1 : v₁ u = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hts₁ hm)
      have h2 : v₂ u = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hts₂ hm)
      apply hu
      simp [Φ₂, h0, h1, h2]
    have hden : ∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 5) * ‖optRadialProfile a r₀ m r‖ ^ 2 =
        s * I₀ := by
      rw [← integral_Ioo_inv_mul_comp_optBump hr₀ m htsΦ₀]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [optRadialProfile_of_pos a r₀ m hr.1, Real.norm_eq_abs, sq_abs, mul_pow]
      have hpow : r ^ (γ + (n : ℝ) - 5) * (r ^ a) ^ 2 = r⁻¹ := by
        rw [← Real.rpow_natCast (r ^ a) 2, ← Real.rpow_mul hr.1.le, ← Real.rpow_add hr.1,
          ← Real.rpow_neg_one]
        congr 1; dsimp [a]; ring
      rw [← mul_assoc, hpow]
    have hnum : ∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 1) *
        ‖iteratedDeriv 2 (optRadialProfile a r₀ m) r‖ ^ 2 =
        s * (b₀ ^ 2 * I₀ + 2 * b₀ * b₁ * s⁻¹ * I₀₁ + s⁻¹ ^ 2 * (b₁ ^ 2 * I₁₁ + 2 * b₀ * I₀₂) +
          2 * b₁ * s⁻¹ ^ 3 * I₁₂ + s⁻¹ ^ 4 * I₂₂) := by
      have hsub_num : ∫ r in Ioo (0 : ℝ) r₀, r ^ (γ + (n : ℝ) - 1) *
          ‖iteratedDeriv 2 (optRadialProfile a r₀ m) r‖ ^ 2 = s * ∫ u : ℝ, Φ₂ u := by
        rw [← integral_Ioo_inv_mul_comp_optBump hr₀ m htsΦ₂]
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
        rw [iteratedDeriv_two_optRadialProfile_of_pos a r₀ m hr.1, Real.norm_eq_abs, sq_abs,
          mul_pow]
        have hpow : r ^ (γ + (n : ℝ) - 1) * (r ^ (a - 2)) ^ 2 = r⁻¹ := by
          rw [← Real.rpow_natCast (r ^ (a - 2)) 2, ← Real.rpow_mul hr.1.le, ← Real.rpow_add hr.1,
            ← Real.rpow_neg_one]
          congr 1; dsimp [a]; ring
        rw [← mul_assoc, hpow]
      have hsplit : ∫ u : ℝ, Φ₂ u =
          b₀ ^ 2 * I₀ + 2 * b₀ * b₁ * s⁻¹ * I₀₁ + s⁻¹ ^ 2 * (b₁ ^ 2 * I₁₁ + 2 * b₀ * I₀₂) +
            2 * b₁ * s⁻¹ ^ 3 * I₁₂ + s⁻¹ ^ 4 * I₂₂ := by
        have hexp (u : ℝ) : Φ₂ u =
            (((b₀ ^ 2 * v₀ u ^ 2 + (2 * b₀ * b₁ * s⁻¹) * (v₀ u * v₁ u)) +
              ((s⁻¹ ^ 2 * b₁ ^ 2) * v₁ u ^ 2 + (s⁻¹ ^ 2 * (2 * b₀)) * (v₀ u * v₂ u))) +
            (2 * b₁ * s⁻¹ ^ 3) * (v₁ u * v₂ u)) +
            s⁻¹ ^ 4 * v₂ u ^ 2 := by
          dsimp [Φ₂]; ring
        have hi_a := hi00.const_mul (b₀ ^ 2)
        have hi_b := hi01.const_mul (2 * b₀ * b₁ * s⁻¹)
        have hi_c1 := hi11.const_mul (s⁻¹ ^ 2 * b₁ ^ 2)
        have hi_c2 := hi02.const_mul (s⁻¹ ^ 2 * (2 * b₀))
        have hi_d := hi12.const_mul (2 * b₁ * s⁻¹ ^ 3)
        have hi_e := hi22.const_mul (s⁻¹ ^ 4)
        have hi_ab : Integrable (fun u ↦
            b₀ ^ 2 * v₀ u ^ 2 + (2 * b₀ * b₁ * s⁻¹) * (v₀ u * v₁ u)) := hi_a.add hi_b
        have hi_cc : Integrable (fun u ↦
            (s⁻¹ ^ 2 * b₁ ^ 2) * v₁ u ^ 2 + (s⁻¹ ^ 2 * (2 * b₀)) * (v₀ u * v₂ u)) :=
          hi_c1.add hi_c2
        have hi_abcc : Integrable (fun u ↦
            (b₀ ^ 2 * v₀ u ^ 2 + (2 * b₀ * b₁ * s⁻¹) * (v₀ u * v₁ u)) +
            ((s⁻¹ ^ 2 * b₁ ^ 2) * v₁ u ^ 2 + (s⁻¹ ^ 2 * (2 * b₀)) * (v₀ u * v₂ u))) :=
          hi_ab.add hi_cc
        have hi_abcd : Integrable (fun u ↦
            ((b₀ ^ 2 * v₀ u ^ 2 + (2 * b₀ * b₁ * s⁻¹) * (v₀ u * v₁ u)) +
              ((s⁻¹ ^ 2 * b₁ ^ 2) * v₁ u ^ 2 + (s⁻¹ ^ 2 * (2 * b₀)) * (v₀ u * v₂ u))) +
            (2 * b₁ * s⁻¹ ^ 3) * (v₁ u * v₂ u)) :=
          hi_abcc.add hi_d
        simp_rw [hexp]
        rw [integral_add hi_abcd hi_e, integral_add hi_abcc hi_d, integral_add hi_ab hi_cc,
          integral_add hi_a hi_b, integral_add hi_c1 hi_c2,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul]
        dsimp only [I₀, I₁₁, I₂₂, I₀₁, I₀₂, I₁₂]
        ring
      rw [hsub_num, hsplit]
    rw [hnum, hden]
    field_simp [hs.ne', hI₀_pos.ne']
    ring
  simp_rw [hform]
  have hinv_t : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun m : ℕ ↦ b₀ ^ 2 +
      (2 * b₀ * b₁ * ((m : ℝ) + 1)⁻¹ * I₀₁ +
        ((m : ℝ) + 1)⁻¹ ^ 2 * (b₁ ^ 2 * I₁₁ + 2 * b₀ * I₀₂) +
        2 * b₁ * ((m : ℝ) + 1)⁻¹ ^ 3 * I₁₂ +
        ((m : ℝ) + 1)⁻¹ ^ 4 * I₂₂) / I₀)
      atTop (𝓝 (b₀ ^ 2 + (2 * b₀ * b₁ * 0 * I₀₁ + 0 ^ 2 * (b₁ ^ 2 * I₁₁ + 2 * b₀ * I₀₂) +
        2 * b₁ * 0 ^ 3 * I₁₂ + 0 ^ 4 * I₂₂) / I₀)) :=
    tendsto_const_nhds.add <| (((((tendsto_const_nhds.mul hinv_t).mul tendsto_const_nhds).add
      ((hinv_t.pow 2).mul tendsto_const_nhds)).add
      ((tendsto_const_nhds.mul (hinv_t.pow 3)).mul tendsto_const_nhds)).add
      ((hinv_t.pow 4).mul tendsto_const_nhds)).div_const I₀
  convert hlim using 2
  dsimp [b₀, a]
  ring

end RadialProfile

/-! ### Section 2: Single-mode test functions and mode collapse -/

section ModeTestFunctions

/-- Ambient homogeneous harmonic polynomial lift representing the `(j, ℓ)`-th orthonormal
spherical harmonic basis function `sphericalHarmonicModeBasis n j ℓ` for `1 ≤ n`. -/
def harmonicPolyOfMode (n j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    MvPolynomial (Fin n) ℝ :=
  if hn : 1 ≤ n then
    (mem_sphericalHarmonicSubmodule_iff.mp
      (sphericalHarmonicModeBasis_mem hn j ℓ)).choose
  else 0

private lemma harmonicPolyOfMode_mem {n : ℕ} (hn : 1 ≤ n) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    harmonicPolyOfMode n j ℓ ∈ harmonicSubmodule (Fin n) ℝ j ∧
      sphereEval (harmonicPolyOfMode n j ℓ) = sphericalHarmonicModeBasis n j ℓ := by
  rw [harmonicPolyOfMode, dite_eq_left hn]
  exact (mem_sphericalHarmonicSubmodule_iff.mp
    (sphericalHarmonicModeBasis_mem hn j ℓ)).choose_spec

/-- Single-mode smooth compactly supported test function in
$C_0^\infty(B_n(0; r_0) \setminus \{0\})$ defined in polar form by
`optTestFun n γ r₀ j ℓ m (r • θ) = optRadialProfile ((4 - γ - n) / 2) r₀ m r * φ_{j,ℓ}(θ)`. -/
def optTestFun (n : ℕ) (γ r₀ : ℝ) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (if x = 0 then 0
   else optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m ‖x‖ * ‖x‖ ^ (-(j : ℝ))) *
    MvPolynomial.eval x (harmonicPolyOfMode n j ℓ)

/-- Definitional unfolding of `optTestFun`. -/
theorem optTestFun_def (n : ℕ) (γ r₀ : ℝ) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    optTestFun n γ r₀ j ℓ m x =
      (if x = 0 then 0
       else optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m ‖x‖ * ‖x‖ ^ (-(j : ℝ))) *
        MvPolynomial.eval x (harmonicPolyOfMode n j ℓ) := rfl

/-- Polar factorization `optTestFun n γ r₀ j ℓ m (r • θ) = optRadialProfile ... r * φ_{j,ℓ}(θ)`
for `1 ≤ n`, `0 < r`, and `θ ∈ S^{n-1}`. -/
theorem optTestFun_smul_eq {n : ℕ} (hn : 1 ≤ n) (γ r₀ : ℝ) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ) {r : ℝ} (hr : 0 < r)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    optTestFun n γ r₀ j ℓ m (r • (θ : EuclideanSpace ℝ (Fin n))) =
      optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m r * sphericalHarmonicModeBasis n j ℓ θ := by
  let E := EuclideanSpace ℝ (Fin n)
  have hnorm : ‖r • (θ : E)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere θ, mul_one]
  have hx : r • (θ : E) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact hr.ne'
  have hunit : (⟨‖r • (θ : E)‖⁻¹ • (r • (θ : E)),
      mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)⟩ : Metric.sphere (0 : E) 1) = θ := by
    apply Subtype.ext
    dsimp only
    rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  obtain ⟨hmem, hsph⟩ := harmonicPolyOfMode_mem hn j ℓ
  have hhom : (harmonicPolyOfMode n j ℓ).IsHomogeneous j :=
    (mem_harmonicSubmodule_iff.mp hmem).1
  have hspheq : sphereEval (harmonicPolyOfMode n j ℓ)
      ⟨‖r • (θ : E)‖⁻¹ • (r • (θ : E)),
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hx)⟩ =
      sphereEval (harmonicPolyOfMode n j ℓ) θ :=
    congrArg (sphereEval (harmonicPolyOfMode n j ℓ)) hunit
  have heval : MvPolynomial.eval (fun i ↦ (r • (θ : E)) i) (harmonicPolyOfMode n j ℓ) =
      r ^ j * sphericalHarmonicModeBasis n j ℓ θ := by
    rw [hhom.eval_eq_norm_pow_mul_sphereEval hx, hspheq, hnorm, hsph]
  have hrj : r ^ (-(j : ℝ)) * (r : ℝ) ^ j = 1 := by
    rw [← Real.rpow_natCast r j, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  rw [optTestFun_def, ite_eq_right_iff.mpr fun h ↦ (hx h).elim, hnorm]
  change (optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m r * r ^ (-(j : ℝ))) *
      MvPolynomial.eval (fun i ↦ (r • (θ : E)) i) (harmonicPolyOfMode n j ℓ) = _
  rw [heval]
  calc optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m r * r ^ (-(j : ℝ)) *
        (r ^ j * sphericalHarmonicModeBasis n j ℓ θ)
      = optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m r * (r ^ (-(j : ℝ)) * r ^ j) *
          sphericalHarmonicModeBasis n j ℓ θ := by ring
    _ = optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m r *
          sphericalHarmonicModeBasis n j ℓ θ := by rw [hrj, mul_one]

/-- Global `ContDiff ℝ ∞` smoothness of `optTestFun n γ r₀ j ℓ m` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_optTestFun (n : ℕ) (γ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ) :
    ContDiff ℝ ∞ (optTestFun n γ r₀ j ℓ m) := by
  let E := EuclideanSpace ℝ (Fin n)
  set a : ℝ := (4 - γ - (n : ℝ)) / 2
  obtain ⟨lo, _, hlo, _, _, hzero⟩ := optRadialProfile_support_bounds a hr₀ m
  have hrad_cd := contDiff_optRadialProfile a hr₀ m
  have hpoly_cd : ContDiff ℝ ∞ (fun x : E ↦ MvPolynomial.eval x (harmonicPolyOfMode n j ℓ)) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
      (harmonicPolyOfMode n j ℓ)).contDiff
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < lo
  · have hev : optTestFun n γ r₀ j ℓ m =ᶠ[𝓝 x] 0 := by
      filter_upwards [(continuous_norm.isOpen_preimage (Iio lo) isOpen_Iio).mem_nhds hx]
        with y (hy : ‖y‖ < lo)
      change optTestFun n γ r₀ j ℓ m y = 0
      rw [optTestFun_def]
      by_cases hy0 : y = 0
      · simp [hy0]
      · have hzr : optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m ‖y‖ = 0 :=
          hzero ‖y‖ fun hm ↦ (not_le.mpr hm.1) hy.le
        rw [ite_eq_right_iff.mpr fun h ↦ (hy0 h).elim, hzr, zero_mul, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx; linarith
    have hev : optTestFun n γ r₀ j ℓ m =ᶠ[𝓝 x] fun y : E ↦
        (optRadialProfile a r₀ m ‖y‖ * ‖y‖ ^ (-(j : ℝ))) *
          MvPolynomial.eval y (harmonicPolyOfMode n j ℓ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx_ne] with y (hy : y ≠ 0)
      rw [optTestFun_def, ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
    have hnorm_cd : ContDiffAt ℝ ∞ (fun y : E ↦ ‖y‖) x := by
      simpa only [Function.comp_def, id_eq, Real.sqrt_sq (norm_nonneg _)] using
        (Real.contDiffAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx_ne))).comp x
          (contDiff_id.norm_sq ℝ).contDiffAt
    have hrpow_cd : ContDiffAt ℝ ∞ (fun y : E ↦ ‖y‖ ^ (-(j : ℝ))) x :=
      (Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.mpr hx_ne)).comp x hnorm_cd
    have hcomp_rad : ContDiffAt ℝ ∞ (fun y : E ↦ optRadialProfile a r₀ m ‖y‖) x :=
      hrad_cd.contDiffAt.comp x hnorm_cd
    exact ((hcomp_rad.mul hrpow_cd).mul hpoly_cd.contDiffAt).congr_of_eventuallyEq hev

/-- Compact support and support containment `tsupport ⊆ ball 0 r₀ ∩ {0}ᶜ` for `optTestFun`. -/
theorem hasCompactSupport_and_tsupport_optTestFun (n : ℕ) (γ : ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ) :
    HasCompactSupport (optTestFun n γ r₀ j ℓ m) ∧
      tsupport (optTestFun n γ r₀ j ℓ m) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₀ ∩ ({0}ᶜ) := by
  let E := EuclideanSpace ℝ (Fin n)
  set a : ℝ := (4 - γ - (n : ℝ)) / 2
  obtain ⟨lo, hi, hlo, _, hhi, hzero⟩ := optRadialProfile_support_bounds a hr₀ m
  have hsub : Function.support (optTestFun n γ r₀ j ℓ m) ⊆
      Metric.closedBall (0 : E) hi ∩ (Metric.ball (0 : E) lo)ᶜ := by
    intro x hx
    by_contra hnot
    apply hx
    rw [optTestFun_def]
    split_ifs with hx0
    · simp
    · have hnorm_out : ‖x‖ ∉ Ioo lo hi := by
        intro hm
        exact hnot ⟨mem_closedBall_zero_iff.mpr hm.2.le, fun hb ↦
          (not_lt.mpr hm.1.le) (mem_ball_zero_iff.mp hb)⟩
      rw [hzero ‖x‖ hnorm_out, zero_mul, zero_mul]
  have hclosed : IsClosed (Metric.closedBall (0 : E) hi ∩ (Metric.ball (0 : E) lo)ᶜ) :=
    isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have hcpt : IsCompact (Metric.closedBall (0 : E) hi ∩ (Metric.ball (0 : E) lo)ᶜ) :=
    isCompact_closedBall (0 : E) hi |>.inter_right isOpen_ball.isClosed_compl
  have hts : tsupport (optTestFun n γ r₀ j ℓ m) ⊆
      Metric.closedBall (0 : E) hi ∩ (Metric.ball (0 : E) lo)ᶜ :=
    hclosed.closure_subset_iff.mpr hsub
  refine ⟨HasCompactSupport.of_support_subset_isCompact hcpt hsub, hts.trans fun x hx ↦ ⟨?_, ?_⟩⟩
  · exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hx.1) hhi)
  · intro h0
    apply hx.2
    rw [h0]
    exact mem_ball_self hlo

/-- Exact spherical-harmonic mode collapse of `optTestFun n γ r₀ j ℓ m` for `1 ≤ n` and
`0 < r`. -/
theorem sphericalFourierMode_optTestFun {n : ℕ} (hn : 1 ≤ n) (γ r₀ : ℝ) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ) (j' : ℕ)
    (ℓ' : Fin (sphericalHarmonicMultiplicity n j')) {r : ℝ} (hr : 0 < r) :
    sphericalFourierMode n (optTestFun n γ r₀ j ℓ m) j' ℓ' r =
      if (⟨j', ℓ'⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) = ⟨j, ℓ⟩ then
        optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m r
      else 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  rw [sphericalFourierMode_def]
  have hpt : ∀ θ : S,
      RCLike.ofReal (sphericalHarmonicModeBasis n j' ℓ' θ) *
        optTestFun n γ r₀ j ℓ m (r • (θ : E)) =
      optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m r *
        (sphericalHarmonicModeBasis n j' ℓ' θ * sphericalHarmonicModeBasis n j ℓ θ) := by
    intro θ
    rw [optTestFun_smul_eq hn γ r₀ j ℓ m hr θ, RCLike.ofReal_real_eq_id, id_eq]
    ring
  simp_rw [hpt, integral_const_mul, integral_sphericalHarmonicModeBasis_mul hn j' j ℓ' ℓ]
  split_ifs <;> ring

/-- First-derivative mode collapse of `optTestFun n γ r₀ j ℓ m` for `1 ≤ n` and `0 < r`. -/
theorem deriv_sphericalFourierMode_optTestFun {n : ℕ} (hn : 1 ≤ n) (γ r₀ : ℝ) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ) (j' : ℕ)
    (ℓ' : Fin (sphericalHarmonicMultiplicity n j')) {r : ℝ} (hr : 0 < r) :
    deriv (sphericalFourierMode n (optTestFun n γ r₀ j ℓ m) j' ℓ') r =
      if (⟨j', ℓ'⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) = ⟨j, ℓ⟩ then
        deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m) r
      else 0 := by
  have hev : sphericalFourierMode n (optTestFun n γ r₀ j ℓ m) j' ℓ' =ᶠ[𝓝 r] fun t ↦
      if (⟨j', ℓ'⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) = ⟨j, ℓ⟩ then
        optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m t
      else 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
    exact sphericalFourierMode_optTestFun hn γ r₀ j ℓ m j' ℓ' ht
  rw [hev.deriv_eq]
  split_ifs <;> simp

/-- Second-derivative mode collapse of `optTestFun n γ r₀ j ℓ m` for `1 ≤ n` and `0 < r`. -/
theorem iteratedDeriv_two_sphericalFourierMode_optTestFun {n : ℕ} (hn : 1 ≤ n) (γ r₀ : ℝ) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (m : ℕ) (j' : ℕ)
    (ℓ' : Fin (sphericalHarmonicMultiplicity n j')) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv 2 (sphericalFourierMode n (optTestFun n γ r₀ j ℓ m) j' ℓ') r =
      if (⟨j', ℓ'⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) = ⟨j, ℓ⟩ then
        iteratedDeriv 2 (optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m) r
      else 0 := by
  have hev : deriv (sphericalFourierMode n (optTestFun n γ r₀ j ℓ m) j' ℓ') =ᶠ[𝓝 r] fun t ↦
      if (⟨j', ℓ'⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) = ⟨j, ℓ⟩ then
        deriv (optRadialProfile ((4 - γ - (n : ℝ)) / 2) r₀ m) t
      else 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
    exact deriv_sphericalFourierMode_optTestFun hn γ r₀ j ℓ m j' ℓ' ht
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  split_ifs
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
  · simp

end ModeTestFunctions

end Papers.arxiv_2407_05212
