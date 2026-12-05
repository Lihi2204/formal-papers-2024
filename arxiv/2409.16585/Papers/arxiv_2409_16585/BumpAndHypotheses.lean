module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reihaneh Malekian, Hao Xing, Arian Maleki,
   "Is Speckle Noise More Challenging to Mitigate Than Additive Noise?", arXiv:2409.16585,
   https://arxiv.org/abs/2409.16585, DOI: https://doi.org/10.1109/tit.2025.3578430. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.IntervalHolder
public import PaperLib.InformationTheory.Coding.BinaryGilbertVarshamov
public import Papers.arxiv_2409_16585.Model

/-!
# Basic Bump Functions, Grid Hypotheses, Projections, and Riemann-Sum Error

Tsybakov-style smooth bump constructions, rescaled grid bumps, Gilbert–Varshamov hypercube and
single-bump hypothesis families in `boundedHolderClass`, measurable finite-dimensional `L^2` and
`L^\infty` core-average projections, quantitative Riemann-sum integral approximations, and concrete
intended-domain non-vacuity witnesses (`β = 3 / 2`, `h_low = 1 / 4`, `L = 1`) from
`arXiv:2409.16585` (`ex_article_ReviewPhase2.tex`).

## Main declarations

* Basic bump & norms: `IsBasicFunction`, `isBasicFunction_def`, `isBasicFunction_iff`,
  `nonneg_of_isBasicFunction`, `scaledBasicBump`, `basicBump`, `isBasicFunction_scaledBasicBump`,
  `isBasicFunction_basicBump`, `smoothUnitBump_eq_exp_div`, `bumpSup`, `bumpL2NormSq`,
  `bumpCoreIntegral`, `bumpDerivSup`, `bumpSup_pos`, `abs_le_bumpSup`, `bumpL2NormSq_pos`,
  `bumpCoreIntegral_pos`, `integrable_abs_pow_of_isBasicFunction`,
  `integrable_abs_rpow_of_isBasicFunction`, `exists_scaledBasicBump_l2NormSq_lt`.
* Grid bumps & hypothesis families: `speckleDeltaL2`, `speckleDeltaL2_pos`, `speckleDeltaL2_rpow`,
  `bumpCenter`, `rescaledBump`, `rescaledBump_eq_zero_of_notMem`, `rescaledBump_nonneg`,
  `rescaledBump_le`, `rescaledBump_mul_eq_zero_of_ne`, `integral_sq_rescaledBump_on_unit`,
  `rescaledBump_mem_holderClass`, `rescaledBump_sq_mem_holderClass`, `hypercubePerturbedFn`,
  `hypercubePerturbedFn_mem_holderClass`, `hypercubePerturbedFn_mem_boundedHolderClass`,
  `hypercubePerturbedFn_sum_pow_sub_const_one`, `singleBumpHypothesis`,
  `singleBumpHypothesis_mem_boundedHolderClass`, `exists_gv_hypercube_family`.
* Measurable finite-dimensional projections: `coreInterval`, `coreAvgVec`,
  `measurable_coreAvgVec_clamp`, `dist_coreAvgVec_clamp_le_eLpNorm`,
  `dist_coreAvgVec_singleBump_ge`, `l2BumpProjection`, `measurable_l2BumpProjection_clamp`,
  `dist_sq_l2BumpProjection_clamp_le`, `dist_sq_l2BumpProjection_hypercube_ge`.
* Riemann-sum approximation: `riemannSum_rescaled_support_error`,
  `abs_deriv_pow_le_of_isBasicFunction`, `riemannSum_basicFunction_pow_error`,
  `riemannSum_rescaledBump_pow_error`.
* Non-vacuity witnesses: `isBasicFunction_basicBump_witness`, `hypercube_nonvacuity_witness`.

## Source correspondence & errata

`\label{def:basicfunction}`, `\label{eq:explicit construction of basic function}` (`L557–581`),
`\label{choice of delta}` (`L611–621`), `\label{f and f^2 holder}` (`L624–626`),
`\label{eq:g_def}` (`L645–647`), `\label{belonging}` (`L649–651`), `L653–654`,
`\label{eq:moments_f}` (`L806–822`), `L1124–1135`, `L1238–1244`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2409_16585

/-! ### 1. Basic Functions and Normalized Smooth Bumps -/
section BasicFunctions
open scoped ContDiff
/-- A `C^∞` bump `φ : ℝ → ℝ` supported in `(-1 / 2, 1 / 2)`, positive on `(-1 / 2, 1 / 2)`,
with `|φ^(holderOrder β + 1)(x)| ≤ L` everywhere. -/
def IsBasicFunction (β L : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ x, x ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → φ x = 0) ∧
    (∀ x, x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → 0 < φ x) ∧
    (∀ x, |iteratedDeriv (Real.holderOrder β + 1) φ x| ≤ L)
/-- Definitional unfolding of `IsBasicFunction`. -/
theorem isBasicFunction_def (β L : ℝ) (φ : ℝ → ℝ) : IsBasicFunction β L φ =
    (ContDiff ℝ ∞ φ ∧ (∀ x, x ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → φ x = 0) ∧
      (∀ x, x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → 0 < φ x) ∧
      (∀ x, |iteratedDeriv (Real.holderOrder β + 1) φ x| ≤ L)) := rfl
/-- Characterization of `IsBasicFunction`. -/
@[simp, grind =] theorem isBasicFunction_iff {β L : ℝ} {φ : ℝ → ℝ} : IsBasicFunction β L φ ↔
    ContDiff ℝ ∞ φ ∧ (∀ x, x ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → φ x = 0) ∧
      (∀ x, x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → 0 < φ x) ∧
      (∀ x, |iteratedDeriv (Real.holderOrder β + 1) φ x| ≤ L) := Iff.rfl
/-- Every basic function is nonnegative everywhere on `ℝ`. -/
theorem nonneg_of_isBasicFunction {β L : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L φ) (x : ℝ) : 0 ≤ φ x :=
  if hx : x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) then (hφ.2.2.1 x hx).le else (hφ.2.1 x hx).symm.le
/-- Monotonicity of `IsBasicFunction` in the derivative bound `L`. -/
theorem IsBasicFunction.mono_const {β L L' : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L φ) (hL : L ≤ L') : IsBasicFunction β L' φ :=
  ⟨hφ.1, hφ.2.1, hφ.2.2.1, fun x ↦ (hφ.2.2.2 x).trans hL⟩
private lemma iteratedDeriv_eq_zero_of_basic {β L : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L φ) (m : ℕ) {x : ℝ}
    (hx : x ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) : iteratedDeriv m φ x = 0 := by
  have hlt : ∀ z : ℝ, z < -1 / 2 → iteratedDeriv m φ z = 0 := fun z hz ↦ by
    have hev : φ =ᶠ[nhds z] 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hz) fun w hw ↦ hφ.2.1 w fun hw' ↦ hw'.1.not_gt hw
    simpa using hev.iteratedDeriv_eq m
  have hgt : ∀ z : ℝ, 1 / 2 < z → iteratedDeriv m φ z = 0 := fun z hz ↦ by
    have hev : φ =ᶠ[nhds z] 0 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz) fun w hw ↦ hφ.2.1 w fun hw' ↦ hw'.2.not_gt hw
    simpa using hev.iteratedDeriv_eq m
  have hcont : Continuous (iteratedDeriv m φ) := hφ.1.continuous_iteratedDeriv m (by simp)
  rcases not_and_or.mp hx with hx₁ | hx₂
  · rcases lt_or_eq_of_le (not_lt.mp hx₁) with h | rfl
    · exact hlt x h
    · exact tendsto_nhds_unique hcont.continuousAt.continuousWithinAt
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
          (hlt z (mem_Iio.mp hz)).symm))
  · rcases lt_or_eq_of_le (not_lt.mp hx₂) with h | rfl
    · exact hgt x h
    · exact tendsto_nhds_unique hcont.continuousAt.continuousWithinAt
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
          (hgt z (mem_Ioi.mp hz)).symm))
private lemma exists_ne_zero_iteratedDeriv_of_basic {β L : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L φ) (m : ℕ) :
    ∃ x ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2), iteratedDeriv m φ x ≠ 0 := by
  induction m with
  | zero => exact ⟨0, ⟨by norm_num, by norm_num⟩, by
      rw [iteratedDeriv_zero]; exact (hφ.2.2.1 0 ⟨by norm_num, by norm_num⟩).ne'⟩
  | succ m ih =>
    obtain ⟨x, hx, hne⟩ := ih; by_contra hzero; push Not at hzero
    have hderiv : ∀ z : ℝ, deriv (iteratedDeriv m φ) z = 0 := fun z ↦ by
      rw [← iteratedDeriv_succ]
      exact if hz : z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) then hzero z hz
        else iteratedDeriv_eq_zero_of_basic hφ (m + 1) hz
    have hdiff :=
      hφ.1.differentiable_iteratedDeriv m (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
    exact hne ((is_const_of_deriv_eq_zero hdiff hderiv x 1).trans
      (iteratedDeriv_eq_zero_of_basic hφ m (by norm_num)))
/-- Any `IsBasicFunction β L φ` forces `0 < L`. -/
theorem pos_const_of_isBasicFunction {β L : ℝ} {φ : ℝ → ℝ} (hφ : IsBasicFunction β L φ) : 0 < L :=
  let ⟨x, _, hne⟩ := exists_ne_zero_iteratedDeriv_of_basic hφ (Real.holderOrder β + 1)
  (abs_pos.mpr hne).trans_le (hφ.2.2.2 x)
/-- Scaled basic bump `Real.normalizedSmoothBump β L c`. -/
def scaledBasicBump (β L c : ℝ) (x : ℝ) : ℝ := Real.normalizedSmoothBump β L c x
/-- Definitional unfolding of `scaledBasicBump`. -/
theorem scaledBasicBump_def (β L c : ℝ) :
    scaledBasicBump β L c = Real.normalizedSmoothBump β L c := rfl
/-- Pointwise evaluation of `scaledBasicBump`. -/
@[simp, grind =] theorem scaledBasicBump_apply (β L c x : ℝ) :
    scaledBasicBump β L c x = Real.normalizedSmoothBump β L c x := rfl
/-- Unscaled basic bump function `scaledBasicBump β L 1` for `Σ(β, L / 2)`. -/
def basicBump (β L : ℝ) (x : ℝ) : ℝ := scaledBasicBump β L 1 x
/-- Definitional unfolding of `basicBump`. -/
theorem basicBump_def (β L : ℝ) : basicBump β L = scaledBasicBump β L 1 := rfl
/-- Pointwise evaluation of `basicBump`. -/
@[simp, grind =] theorem basicBump_apply (β L x : ℝ) :
    basicBump β L x = scaledBasicBump β L 1 x := rfl
/-- For `L > 0` and `c ∈ (0, 1]`, `scaledBasicBump β L c` is a basic function for `Σ(β, L / 2)`. -/
theorem isBasicFunction_scaledBasicBump {β L c : ℝ} (hL : 0 < L) (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    IsBasicFunction β (L / 2) (scaledBasicBump β L c) :=
  ⟨Real.contDiff_normalizedSmoothBump β L c,
    fun _ hx ↦ Real.normalizedSmoothBump_eq_zero_of_notMem β L c hx,
    fun _ hx ↦ Real.normalizedSmoothBump_pos_of_mem hL hc.1 hx, fun x ↦
    (Real.abs_iteratedDeriv_normalizedSmoothBump_le_mul (β := β) hL.le hc.1.le x).trans
      (mul_le_of_le_one_left (half_pos hL).le hc.2)⟩
/-- For `L > 0`, `basicBump β L` is a basic function for `Σ(β, L / 2)`. -/
theorem isBasicFunction_basicBump {β L : ℝ} (hL : 0 < L) :
    IsBasicFunction β (L / 2) (basicBump β L) :=
  isBasicFunction_scaledBasicBump hL ⟨zero_lt_one, le_rfl⟩
/-- Explicit formula `φ₀(x) = exp (4 / (4 x^2 - 1))` for `|x| < 1 / 2` and `0` otherwise. -/
theorem smoothUnitBump_eq_exp_div (x : ℝ) :
    Real.smoothUnitBump x = if |x| < 1 / 2 then Real.exp (4 / (4 * x ^ 2 - 1)) else 0 := by
  rw [Real.smoothUnitBump_apply]; split_ifs with hx
  · have hpos : 0 < 1 / 4 - x ^ 2 := sub_pos.mpr (by rw [← sq_abs]; nlinarith [abs_nonneg x])
    rw [expNegInvGlue]; simp only [not_le.mpr hpos, ↓reduceIte]; congr 1
    rw [← inv_neg, neg_sub, eq_div_iff (by linarith : 4 * x ^ 2 - 1 ≠ 0),
      inv_mul_eq_iff_eq_mul₀ (by linarith : x ^ 2 - 1 / 4 ≠ 0)]; ring
  · exact expNegInvGlue.zero_of_nonpos
      (sub_nonpos.mpr (by rw [← sq_abs]; nlinarith [not_lt.mp hx]))
/-- Supremum `φ^* = sup_{x ∈ [-1/2, 1/2]} φ(x)` of a bump function. -/
def bumpSup (φ : ℝ → ℝ) : ℝ := sSup (φ '' Set.Icc (-1 / 2 : ℝ) (1 / 2))
/-- Definitional unfolding of `bumpSup`. -/
theorem bumpSup_def (φ : ℝ → ℝ) : bumpSup φ = sSup (φ '' Set.Icc (-1 / 2 : ℝ) (1 / 2)) := rfl
/-- Squared `L^2(ℝ)` norm `∫ x, φ(x)^2 dx` of a bump function. -/
def bumpL2NormSq (φ : ℝ → ℝ) : ℝ := ∫ x : ℝ, φ x ^ 2
/-- Definitional unfolding of `bumpL2NormSq`. -/
theorem bumpL2NormSq_def (φ : ℝ → ℝ) : bumpL2NormSq φ = ∫ x : ℝ, φ x ^ 2 := rfl
/-- Core integral `∫_{[-1/4, 1/4]} φ(x) dx` of a bump function. -/
def bumpCoreIntegral (φ : ℝ → ℝ) : ℝ := ∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), φ x
/-- Definitional unfolding of `bumpCoreIntegral`. -/
theorem bumpCoreIntegral_def (φ : ℝ → ℝ) :
    bumpCoreIntegral φ = ∫ x in Set.Icc (-1 / 4 : ℝ) (1 / 4), φ x := rfl
/-- Supremum `sup_{x ∈ [-1/2, 1/2]} |φ'(x)|` of the first derivative of a bump function. -/
def bumpDerivSup (φ : ℝ → ℝ) : ℝ := sSup ((fun u ↦ |deriv φ u|) '' Set.Icc (-1 / 2 : ℝ) (1 / 2))
/-- Definitional unfolding of `bumpDerivSup`. -/
theorem bumpDerivSup_def (φ : ℝ → ℝ) :
    bumpDerivSup φ = sSup ((fun u ↦ |deriv φ u|) '' Set.Icc (-1 / 2 : ℝ) (1 / 2)) := rfl
/-- For any basic function `φ`, `0 < bumpSup φ`. -/
theorem bumpSup_pos {β L' : ℝ} {φ : ℝ → ℝ} (hφ : IsBasicFunction β L' φ) : 0 < bumpSup φ :=
  (hφ.2.2.1 0 ⟨by norm_num, by norm_num⟩).trans_le
    (le_csSup (isCompact_Icc.image hφ.1.continuous).bddAbove ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩)
/-- For any basic function `φ`, `|φ x| ≤ bumpSup φ` for all `x : ℝ`. -/
theorem abs_le_bumpSup {β L' : ℝ} {φ : ℝ → ℝ} (hφ : IsBasicFunction β L' φ) (x : ℝ) :
    |φ x| ≤ bumpSup φ := by
  rw [abs_of_nonneg (nonneg_of_isBasicFunction hφ x)]
  by_cases hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  · exact le_csSup (isCompact_Icc.image hφ.1.continuous).bddAbove ⟨x, hx, rfl⟩
  · rw [hφ.2.1 x fun h ↦ hx (Ioo_subset_Icc_self h)]; exact (bumpSup_pos hφ).le
/-- For any basic function `φ`, `0 < bumpDerivSup φ`. -/
theorem bumpDerivSup_pos {β L' : ℝ} {φ : ℝ → ℝ} (hφ : IsBasicFunction β L' φ) :
    0 < bumpDerivSup φ := by
  have hcont : Continuous (fun u ↦ |deriv φ u|) := (hφ.1.continuous_deriv (by simp)).abs
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_iteratedDeriv_of_basic hφ 1; rw [iteratedDeriv_one] at hne
  exact (abs_pos.mpr hne).trans_le (le_csSup (isCompact_Icc.image hcont).bddAbove
    ⟨x, Ioo_subset_Icc_self hx, rfl⟩)
/-- For any basic function `φ`, `|deriv φ u| ≤ bumpDerivSup φ` for all `u : ℝ`. -/
theorem abs_deriv_le_bumpDerivSup {β L' : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (u : ℝ) : |deriv φ u| ≤ bumpDerivSup φ := by
  have hcont : Continuous (fun v ↦ |deriv φ v|) := (hφ.1.continuous_deriv (by simp)).abs
  by_cases hu : u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)
  · exact le_csSup (isCompact_Icc.image hcont).bddAbove ⟨u, Ioo_subset_Icc_self hu, rfl⟩
  · have hz := iteratedDeriv_eq_zero_of_basic hφ 1 hu
    rw [iteratedDeriv_one] at hz; rw [hz, abs_zero]; exact (bumpDerivSup_pos hφ).le
private lemma hasCompactSupport_of_isBasicFunction_comp {β L' : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (g : ℝ → ℝ) (hg : g 0 = 0) :
    HasCompactSupport (fun x : ℝ ↦ g (φ x)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2))
    fun x hx ↦ by
      by_contra hnot
      exact hx (by dsimp only; rw [hφ.2.1 x fun h ↦ hnot (Ioo_subset_Icc_self h), hg])
/-- For any basic function `φ` and `r ≥ 1`, `x ↦ |φ x| ^ r` (`r : ℕ`) is integrable on `ℝ`. -/
theorem integrable_abs_pow_of_isBasicFunction {β L' : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) {r : ℕ} (hr : 1 ≤ r) : Integrable (fun x : ℝ ↦ |φ x| ^ r) :=
  (hφ.1.continuous.abs.pow r).integrable_of_hasCompactSupport
    (hasCompactSupport_of_isBasicFunction_comp hφ (fun t ↦ |t| ^ r)
      (by rw [abs_zero, zero_pow (by omega)]))
/-- For any basic function `φ` and `r ≥ 1`, `x ↦ φ x ^ r` (`r : ℕ`) is integrable on `ℝ`. -/
theorem integrable_pow_of_isBasicFunction {β L' : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) {r : ℕ} (hr : 1 ≤ r) : Integrable (fun x : ℝ ↦ φ x ^ r) :=
  (hφ.1.continuous.pow r).integrable_of_hasCompactSupport
    (hasCompactSupport_of_isBasicFunction_comp hφ (fun t ↦ t ^ r) (zero_pow (by omega)))
/-- For any basic function `φ` and real `r > 0`, `x ↦ |φ x| ^ r` is integrable on `ℝ`. -/
theorem integrable_abs_rpow_of_isBasicFunction {β L' r : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hr : 0 < r) : Integrable (fun x : ℝ ↦ |φ x| ^ r) :=
  (hφ.1.continuous.abs.rpow_const fun _ ↦ Or.inr hr.le).integrable_of_hasCompactSupport
    (hasCompactSupport_of_isBasicFunction_comp hφ (fun t ↦ |t| ^ r)
      (by rw [abs_zero, Real.zero_rpow hr.ne']))
/-- For any basic function `φ`, `0 < bumpL2NormSq φ`. -/
theorem bumpL2NormSq_pos {β L' : ℝ} {φ : ℝ → ℝ} (hφ : IsBasicFunction β L' φ) :
    0 < bumpL2NormSq φ :=
  have hpos : 0 < φ 0 := hφ.2.2.1 0 ⟨by norm_num, by norm_num⟩
  integral_pos_of_integrable_nonneg_ne_zero (hφ.1.continuous.pow 2)
    (integrable_pow_of_isBasicFunction hφ one_le_two) (fun x ↦ sq_nonneg (φ x)) (by positivity)
/-- For any basic function `φ`, `0 < bumpCoreIntegral φ`. -/
theorem bumpCoreIntegral_pos {β L' : ℝ} {φ : ℝ → ℝ} (hφ : IsBasicFunction β L' φ) :
    0 < bumpCoreIntegral φ := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by norm_num, by norm_num⟩ : (Set.Icc (-1 / 4 : ℝ) (1 / 4)).Nonempty)
    hφ.1.continuous.continuousOn
  have hx₀_pos : 0 < φ x₀ := hφ.2.2.1 x₀ ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
  have hfin : volume (Set.Icc (-1 / 4 : ℝ) (1 / 4)) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hle : ∫ _ in Set.Icc (-1 / 4 : ℝ) (1 / 4), φ x₀ ≤ bumpCoreIntegral φ :=
    setIntegral_mono_on (integrableOn_const hfin.ne)
      hφ.1.continuous.continuousOn.integrableOn_Icc measurableSet_Icc fun x hx ↦ hmin hx
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by norm_num)] at hle
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 4 - -1 / 4) hx₀_pos]
/-- For `L > 0` and `ε > 0`, there exists `c ∈ (0, 1]` such that
`bumpL2NormSq (scaledBasicBump β L c) < ε`. -/
theorem exists_scaledBasicBump_l2NormSq_lt {β L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ∃ c ∈ Set.Ioc (0 : ℝ) 1, bumpL2NormSq (scaledBasicBump β L c) < ε := by
  simpa only [bumpL2NormSq_def, scaledBasicBump_apply] using
    Real.exists_integral_sq_normalizedSmoothBump_lt (β := β) hL hε
end BasicFunctions

/-! ### 2. Grid Bumps, Hölder Regularity, and Hypothesis Families -/
section GridBumpsAndHypotheses
/-- Bandwidth parameter `δ_n = (max 1 (σ ^ 4) / n) ^ (1 / (2 * β + 1))` (`choice of delta`). -/
def speckleDeltaL2 (n : ℕ) (σ β : ℝ) : ℝ := (max 1 (σ ^ 4) / n) ^ (1 / (2 * β + 1))
/-- Definitional unfolding of `speckleDeltaL2`. -/
theorem speckleDeltaL2_def (n : ℕ) (σ β : ℝ) :
    speckleDeltaL2 n σ β = (max 1 (σ ^ 4) / n) ^ (1 / (2 * β + 1)) := rfl
/-- Pointwise evaluation of `speckleDeltaL2`. -/
@[simp, grind =] theorem speckleDeltaL2_apply (n : ℕ) (σ β : ℝ) :
    speckleDeltaL2 n σ β = (max 1 (σ ^ 4) / n) ^ (1 / (2 * β + 1)) := rfl
/-- Positivity of `speckleDeltaL2 n σ β` for `1 ≤ n`. -/
theorem speckleDeltaL2_pos {n : ℕ} (hn : 1 ≤ n) (σ β : ℝ) : 0 < speckleDeltaL2 n σ β :=
  Real.rpow_pos_of_pos (div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (Nat.cast_pos.mpr hn)) _
/-- Exact power relation `(speckleDeltaL2 n σ β) ^ (2 * β + 1) = max 1 (σ ^ 4) / n`. -/
theorem speckleDeltaL2_rpow {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    speckleDeltaL2 n σ β ^ (2 * β + 1) = max 1 (σ ^ 4) / n := by
  rw [speckleDeltaL2_apply, ← Real.rpow_mul (div_nonneg (by positivity) (Nat.cast_pos.mpr hn).le),
    one_div_mul_cancel (by linarith), Real.rpow_one]
/-- Zero-indexed grid bump center `b_j = (2 * j + 1) * δ / 2`. -/
def bumpCenter (δ : ℝ) (j : ℕ) : ℝ := (2 * (j : ℝ) + 1) * δ / 2
/-- Definitional unfolding of `bumpCenter`. -/
theorem bumpCenter_def (δ : ℝ) (j : ℕ) : bumpCenter δ j = (2 * (j : ℝ) + 1) * δ / 2 := rfl
/-- Pointwise evaluation of `bumpCenter`. -/
@[simp, grind =] theorem bumpCenter_apply (δ : ℝ) (j : ℕ) :
    bumpCenter δ j = (2 * (j : ℝ) + 1) * δ / 2 := rfl
/-- Rescaled grid bump function `f_{j, n}(x) = δ ^ β * φ ((x - bumpCenter δ j) / δ)`. -/
def rescaledBump (β δ : ℝ) (φ : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := δ ^ β * φ ((x - bumpCenter δ j) / δ)
/-- Definitional unfolding of `rescaledBump`. -/
theorem rescaledBump_def (β δ : ℝ) (φ : ℝ → ℝ) (j : ℕ) :
    rescaledBump β δ φ j = fun x ↦ δ ^ β * φ ((x - bumpCenter δ j) / δ) := rfl
/-- Pointwise evaluation of `rescaledBump`. -/
@[simp, grind =] theorem rescaledBump_apply (β δ : ℝ) (φ : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    rescaledBump β δ φ j x = δ ^ β * φ ((x - bumpCenter δ j) / δ) := rfl
private lemma continuous_rescaledBump {β L' : ℝ} {φ : ℝ → ℝ} (hφ : IsBasicFunction β L' φ)
    (δ : ℝ) (j : ℕ) : Continuous (rescaledBump β δ φ j) := by
  rw [rescaledBump_def]; exact continuous_const.mul
    (hφ.1.continuous.comp ((continuous_id.sub continuous_const).div_const δ))
private lemma div_sub_mem_Ioo_iff {δ b : ℝ} (hδ : 0 < δ) (x : ℝ) :
    (x - b) / δ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ↔ x ∈ Set.Ioo (b - δ / 2) (b + δ / 2) := by
  simp only [Set.mem_Ioo, lt_div_iff₀ hδ, div_lt_iff₀ hδ]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
private lemma div_sub_bumpCenter_mem_Ioo_iff {δ : ℝ} (hδ : 0 < δ) (j : ℕ) (x : ℝ) :
    (x - bumpCenter δ j) / δ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ↔
      x ∈ Set.Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) := by
  rw [div_sub_mem_Ioo_iff hδ x, bumpCenter_apply]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
/-- Distinct grid bump centers are at least `δ` apart when `0 ≤ δ`. -/
theorem abs_bumpCenter_sub_ge {δ : ℝ} (hδ : 0 ≤ δ) {j k : ℕ} (hjk : j ≠ k) :
    δ ≤ |bumpCenter δ j - bumpCenter δ k| := by
  have hsub : bumpCenter δ j - bumpCenter δ k = ((j : ℝ) - k) * δ := by
    simp only [bumpCenter_apply]; ring
  have hge1 : (1 : ℝ) ≤ |(j : ℝ) - k| := by
    rcases lt_or_gt_of_ne hjk with h | h
    · rw [abs_of_neg (by linarith [(by exact_mod_cast h : (j : ℝ) + 1 ≤ k)])]
      linarith [(by exact_mod_cast h : (j : ℝ) + 1 ≤ k)]
    · rw [abs_of_pos (by linarith [(by exact_mod_cast h : (k : ℝ) + 1 ≤ j)])]
      linarith [(by exact_mod_cast h : (k : ℝ) + 1 ≤ j)]
  rw [hsub, abs_mul, abs_of_nonneg hδ]; exact le_mul_of_one_le_left hδ hge1
/-- `rescaledBump β δ φ j x` vanishes outside `((j : ℝ) * δ, ((j : ℝ) + 1) * δ)`. -/
theorem rescaledBump_eq_zero_of_notMem {β L' δ : ℝ} {φ : ℝ → ℝ} (hφ : IsBasicFunction β L' φ)
    (hδ : 0 < δ) (j : ℕ) {x : ℝ} (hx : x ∉ Set.Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)) :
    rescaledBump β δ φ j x = 0 := by
  rw [rescaledBump_apply, hφ.2.1 _ ((div_sub_bumpCenter_mem_Ioo_iff hδ j x).not.mpr hx), mul_zero]
/-- `rescaledBump β δ φ j x` is nonnegative whenever `0 ≤ δ`. -/
theorem rescaledBump_nonneg {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 ≤ δ) (j : ℕ) (x : ℝ) : 0 ≤ rescaledBump β δ φ j x :=
  mul_nonneg (Real.rpow_nonneg hδ β) (nonneg_of_isBasicFunction hφ _)
/-- Uniform pointwise bound `rescaledBump β δ φ j x ≤ δ ^ β * bumpSup φ`. -/
theorem rescaledBump_le {β L' δ : ℝ} {φ : ℝ → ℝ} (hφ : IsBasicFunction β L' φ)
    (hδ : 0 ≤ δ) (j : ℕ) (x : ℝ) : rescaledBump β δ φ j x ≤ δ ^ β * bumpSup φ := by
  rw [rescaledBump_apply]; exact mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (abs_le_bumpSup hφ _)) (Real.rpow_nonneg hδ β)
/-- Disjointness of distinct rescaled grid bumps (`j ≠ k`). -/
theorem rescaledBump_mul_eq_zero_of_ne {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) {j k : ℕ} (hjk : j ≠ k) (x : ℝ) :
    rescaledBump β δ φ j x * rescaledBump β δ φ k x = 0 := by
  by_cases hj : x ∈ Set.Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ)
  · have hk : x ∉ Set.Ioo ((k : ℝ) * δ) (((k : ℝ) + 1) * δ) := fun hk ↦ by
      rcases lt_or_gt_of_ne hjk with h | h
      · linarith [hj.2, hk.1, mul_le_mul_of_nonneg_right (by exact_mod_cast h :
          (j : ℝ) + 1 ≤ k) hδ.le]
      · linarith [hk.2, hj.1, mul_le_mul_of_nonneg_right (by exact_mod_cast h :
          (k : ℝ) + 1 ≤ j) hδ.le]
    rw [rescaledBump_eq_zero_of_notMem hφ hδ k hk, mul_zero]
  · rw [rescaledBump_eq_zero_of_notMem hφ hδ j hj, zero_mul]
/-- Exact `L^2([0, 1])` norm squared of a rescaled bump contained in `[0, 1]`. -/
theorem integral_sq_rescaledBump_on_unit {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) {j : ℕ} (hj : (j : ℝ) * δ + δ ≤ 1) :
    ∫ x in Set.Icc (0 : ℝ) 1, rescaledBump β δ φ j x ^ 2 = δ ^ (2 * β + 1) * bumpL2NormSq φ := by
  have hj0 : 0 ≤ (j : ℝ) * δ := mul_nonneg (Nat.cast_nonneg j) hδ.le
  have hsub : Function.support (fun x ↦ rescaledBump β δ φ j x ^ 2) ⊆ Set.Ioc (0 : ℝ) 1 := by
    intro x hx
    have hne : rescaledBump β δ φ j x ≠ 0 := fun h0 ↦
      hx (by dsimp only; rw [h0, zero_pow two_ne_zero])
    have hxIoo : x ∈ Set.Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) := by
      by_contra hnot; exact hne (rescaledBump_eq_zero_of_notMem hφ hδ j hnot)
    exact ⟨hj0.trans_lt hxIoo.1, (hxIoo.2.trans_le (by linarith)).le⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_integral_of_support_subset hsub]
  have hfun : (fun x : ℝ ↦ rescaledBump β δ φ j x ^ 2) =
      fun x ↦ δ ^ (2 * β) * (fun u ↦ φ u ^ 2) ((x - bumpCenter δ j) / δ) := by
    ext x; rw [rescaledBump_apply, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le,
      Nat.cast_ofNat, mul_comm β 2]
  have hdiv : (fun x : ℝ ↦ φ ((x - bumpCenter δ j) / δ) ^ 2) =
      fun x ↦ (fun t ↦ φ (δ⁻¹ * t) ^ 2) (x - bumpCenter δ j) := by ext x; rw [div_eq_inv_mul]
  have hcomp : ∫ x : ℝ, (fun u ↦ φ u ^ 2) ((x - bumpCenter δ j) / δ) = δ * bumpL2NormSq φ := by
    rw [hdiv, integral_sub_right_eq_self (fun t ↦ φ (δ⁻¹ * t) ^ 2) (bumpCenter δ j),
      Measure.integral_comp_mul_left (fun t ↦ φ t ^ 2) δ⁻¹, inv_inv, abs_of_pos hδ,
      smul_eq_mul, bumpL2NormSq_def]
  rw [hfun, integral_const_mul, hcomp, ← mul_assoc, ← Real.rpow_add_one hδ.ne']
/-- **Grid bump Hölder regularity**: `rescaledBump β δ φ j ∈ holderClass β (L / 2)`. -/
theorem rescaledBump_mem_holderClass {β L δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β (L / 2) φ) (hβ : 0 < β) (hδ : 0 < δ) (j : ℕ) :
    rescaledBump β δ φ j ∈ holderClass β (L / 2) := by
  rw [mem_holderClass_iff, rescaledBump_def]
  exact Real.isBetaHolderOn_affine_comp hβ (hφ.1.of_le (by simp)) hφ.2.1 hφ.2.2.2 hδ
    zero_le_one (bumpCenter δ j)
/-- Uniform `holderClass` membership of `f ^ 2` for `1`-bounded `f ∈ holderClass β L`. -/
theorem exists_holderClass_sq {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ f : ℝ → ℝ, f ∈ holderClass β L →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ 1) → (fun x ↦ f x ^ 2) ∈ holderClass β C := by
  obtain ⟨C, hC, hmul⟩ := Real.exists_isBetaHolderOn_mul (a := 0) (b := 1) hβ hL zero_lt_one
  refine ⟨C, hC, fun f hf hbd ↦ ?_⟩; rw [mem_holderClass_iff] at hf ⊢
  simpa only [sq] using hmul f f hbd hbd hf hf
/-- Uniform Hölder bound on squared rescaled bumps bounded by `1` on `[0, 1]`. -/
theorem exists_rescaledBump_sq_mem_holderClass {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    ∃ C > 0, ∀ {δ : ℝ} {φ : ℝ → ℝ} {j : ℕ}, IsBasicFunction β (L / 2) φ → 0 < δ →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, rescaledBump β δ φ j x ≤ 1) →
      (fun x ↦ rescaledBump β δ φ j x ^ 2) ∈ holderClass β C := by
  obtain ⟨C, hC, hsq⟩ := exists_holderClass_sq hβ (half_pos hL)
  exact ⟨C, hC, fun {δ} {φ} {j} hφ hδ hbd ↦ hsq _ (rescaledBump_mem_holderClass hφ hβ hδ j)
    fun x hx ↦ (abs_of_nonneg (rescaledBump_nonneg hφ hδ.le j x)).symm ▸ hbd x hx⟩
/-- Pointwise Hölder bound on `rescaledBump β δ φ j ^ 2` when bounded by `1` on `[0, 1]`. -/
theorem rescaledBump_sq_mem_holderClass {β L δ : ℝ} {φ : ℝ → ℝ} {j : ℕ}
    (hφ : IsBasicFunction β (L / 2) φ) (hβ : 0 < β) (hδ : 0 < δ)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, rescaledBump β δ φ j x ≤ 1) :
    ∃ C > 0, (fun x ↦ rescaledBump β δ φ j x ^ 2) ∈ holderClass β C :=
  have ⟨C, hC, hmem⟩ := exists_rescaledBump_sq_mem_holderClass (β := β) (L := L) hβ
    (by linarith [pos_const_of_isBasicFunction hφ])
  ⟨C, hC, hmem hφ hδ hbd⟩
/-- Gilbert–Varshamov hypercube perturbation `g_ω(x) = 1 - ∑ j, (ω j) * rescaledBump β δ φ j x`. -/
def hypercubePerturbedFn (m : ℕ) (β δ : ℝ) (φ : ℝ → ℝ) (ω : Fin m → ZMod 2) (x : ℝ) : ℝ :=
  1 - ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x
/-- Definitional unfolding of `hypercubePerturbedFn`. -/
theorem hypercubePerturbedFn_def (m : ℕ) (β δ : ℝ) (φ : ℝ → ℝ) (ω : Fin m → ZMod 2) :
    hypercubePerturbedFn m β δ φ ω =
      fun x ↦ 1 - ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x := rfl
/-- Pointwise evaluation of `hypercubePerturbedFn`. -/
@[simp, grind =] theorem hypercubePerturbedFn_apply (m : ℕ) (β δ : ℝ) (φ : ℝ → ℝ)
    (ω : Fin m → ZMod 2) (x : ℝ) : hypercubePerturbedFn m β δ φ ω x =
      1 - ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x := rfl
/-- At `ω = 0`, `hypercubePerturbedFn` is the constant function `1`. -/
@[simp] theorem hypercubePerturbedFn_zero (m : ℕ) (β δ : ℝ) (φ : ℝ → ℝ) :
    hypercubePerturbedFn m β δ φ 0 = fun _ ↦ 1 := by ext x; simp [hypercubePerturbedFn_apply]
/-- Every hypercube perturbation `hypercubePerturbedFn m β δ φ ω` lies in `holderClass β L`. -/
theorem hypercubePerturbedFn_mem_holderClass {m : ℕ} {β L δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β (L / 2) φ) (hβ : 0 < β) (hδ : 0 < δ) (ω : Fin m → ZMod 2) :
    hypercubePerturbedFn m β δ φ ω ∈ holderClass β L := by
  rw [mem_holderClass_iff, hypercubePerturbedFn_def]
  have hsum := Real.isBetaHolderOn_sum_disjoint_support (β := β) (M := L / 2) (δ := δ)
    (a := 0) (b₀ := 1) hβ (hφ.1.of_le (by simp)) hφ.2.1 hφ.2.2.2 hδ zero_le_one
    (Finset.univ : Finset (Fin m)) (fun j ↦ if ω j = 0 then (0 : ℝ) else 1)
    (fun j ↦ bumpCenter δ j) (fun j _ ↦ by split_ifs <;> norm_num)
    (fun j _ j' _ hne ↦ abs_bumpCenter_sub_ge hδ.le (Fin.val_ne_of_ne hne))
  have hsum' : Real.IsBetaHolderOn β L 0 1
      (fun x ↦ ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x) := by
    simpa only [two_mul, add_halves, rescaledBump_apply] using hsum
  have hsub := (Real.isBetaHolderOn_const (β := β) (a := 0) (b := 1) le_rfl 1).sub hsum'
  rw [zero_add] at hsub; exact hsub
/-- **Bounded Hölder membership**: under `δ ^ β * bumpSup φ ≤ 1 - h_low`,
`hypercubePerturbedFn m β δ φ ω ∈ boundedHolderClass h_low β L`. -/
theorem hypercubePerturbedFn_mem_boundedHolderClass {m : ℕ} {h_low β L δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β (L / 2) φ) (hβ : 0 < β) (hδ : 0 < δ)
    (hsmall : δ ^ β * bumpSup φ ≤ 1 - h_low) (ω : Fin m → ZMod 2) :
    hypercubePerturbedFn m β δ φ ω ∈ boundedHolderClass h_low β L := by
  refine ⟨hypercubePerturbedFn_mem_holderClass hφ hβ hδ ω, fun x _ ↦ ?_⟩
  rw [hypercubePerturbedFn_apply]
  have hpos_prod : 0 < δ ^ β * bumpSup φ := mul_pos (Real.rpow_pos_of_pos hδ β) (bumpSup_pos hφ)
  have hsum_nn : 0 ≤ ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (by split_ifs <;> norm_num) (rescaledBump_nonneg hφ hδ.le j x)
  have hsum_le : ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x ≤
      δ ^ β * bumpSup φ := by
    by_cases hex : ∃ j₀ : Fin m, x ∈ Set.Ioo ((j₀ : ℝ) * δ) (((j₀ : ℝ) + 1) * δ)
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsingle : ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x =
          (if ω j₀ = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j₀ x :=
        Finset.sum_eq_single j₀ (fun j _ hne ↦ by
          have hj₀_pos : 0 < rescaledBump β δ φ j₀ x := by
            rw [rescaledBump_apply]; exact mul_pos (Real.rpow_pos_of_pos hδ β)
              (hφ.2.2.1 _ ((div_sub_bumpCenter_mem_Ioo_iff hδ j₀ x).mpr hj₀))
          rw [(mul_eq_zero.mp (rescaledBump_mul_eq_zero_of_ne hφ hδ (Fin.val_ne_of_ne hne)
            x)).resolve_right hj₀_pos.ne', mul_zero]) (fun h ↦ absurd (Finset.mem_univ j₀) h)
      rw [hsingle]
      exact (mul_le_of_le_one_left (rescaledBump_nonneg hφ hδ.le j₀ x)
        (by split_ifs <;> norm_num)).trans (rescaledBump_le hφ hδ.le j₀ x)
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ by
        rw [rescaledBump_eq_zero_of_notMem hφ hδ j (hex j), mul_zero]]
      exact hpos_prod.le
  exact ⟨by linarith, by linarith⟩
/-- Disjoint-support power identity for `1 - hypercubePerturbedFn`. -/
theorem hypercubePerturbedFn_sum_pow_sub_const_one {n m r : ℕ} {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) (hr : 1 ≤ r) (ω : Fin m → ZMod 2) :
    ∑ i : Fin n, (1 - hypercubePerturbedFn m β δ φ ω (gridPoint n i)) ^ r =
      ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) *
        ∑ i : Fin n, rescaledBump β δ φ j (gridPoint n i) ^ r := by
  have hpt : ∀ x : ℝ, (1 - hypercubePerturbedFn m β δ φ ω x) ^ r =
      ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x ^ r := by
    intro x; rw [hypercubePerturbedFn_apply, sub_sub_cancel]; have hr0 : r ≠ 0 := by omega
    by_cases hex : ∃ j₀ : Fin m, rescaledBump β δ φ j₀ x ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsingle : ∀ (f : Fin m → ℝ),
          (∀ j : Fin m, j ≠ j₀ → rescaledBump β δ φ j x = 0 → f j = 0) →
          ∑ j : Fin m, f j = f j₀ := fun f hf ↦ Finset.sum_eq_single j₀ (fun j _ hne ↦
            hf j hne ((mul_eq_zero.mp (rescaledBump_mul_eq_zero_of_ne hφ hδ
              (Fin.val_ne_of_ne hne) x)).resolve_right hj₀)) (fun h ↦ absurd (Finset.mem_univ j₀) h)
      rw [hsingle (fun j ↦ (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x)
          (fun j _ h0 ↦ by rw [h0, mul_zero]),
        hsingle (fun j ↦ (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x ^ r)
          (fun j _ h0 ↦ by rw [h0, zero_pow hr0, mul_zero]), mul_pow]
      congr 1; split_ifs <;> simp [zero_pow hr0]
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ by rw [hex j, mul_zero], zero_pow hr0,
        Finset.sum_eq_zero fun j _ ↦ by rw [hex j, zero_pow hr0, mul_zero]]
  simp_rw [hpt]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
/-- Single-bump `L^∞` hypothesis `f_{j, n}(x) = 1 - rescaledBump β δ φ j x`. -/
def singleBumpHypothesis (β δ : ℝ) (φ : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := 1 - rescaledBump β δ φ j x
/-- Definitional unfolding of `singleBumpHypothesis`. -/
theorem singleBumpHypothesis_def (β δ : ℝ) (φ : ℝ → ℝ) (j : ℕ) :
    singleBumpHypothesis β δ φ j = fun x ↦ 1 - rescaledBump β δ φ j x := rfl
/-- Pointwise evaluation of `singleBumpHypothesis`. -/
@[simp, grind =] theorem singleBumpHypothesis_apply (β δ : ℝ) (φ : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    singleBumpHypothesis β δ φ j x = 1 - rescaledBump β δ φ j x := rfl
/-- `singleBumpHypothesis β δ φ j` belongs to `boundedHolderClass h_low β L`. -/
theorem singleBumpHypothesis_mem_boundedHolderClass {h_low β L δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β (L / 2) φ) (hβ : 0 < β) (hδ : 0 < δ)
    (hsmall : δ ^ β * bumpSup φ ≤ 1 - h_low) (j : ℕ) :
    singleBumpHypothesis β δ φ j ∈ boundedHolderClass h_low β L := by
  have hL : 0 < L := by linarith [pos_const_of_isBasicFunction hφ]
  have hholder : singleBumpHypothesis β δ φ j ∈ holderClass β L := by
    rw [mem_holderClass_iff, singleBumpHypothesis_def]
    have hsub := (Real.isBetaHolderOn_const (β := β) (a := 0) (b := 1) le_rfl 1).sub
      ((mem_holderClass_iff.mp (rescaledBump_mem_holderClass hφ hβ hδ j)).mono_const
        (half_le_self hL.le))
    rw [zero_add] at hsub; exact hsub
  refine ⟨hholder, fun x _ ↦ ?_⟩; rw [singleBumpHypothesis_apply]
  exact ⟨by linarith [rescaledBump_le hφ hδ.le j x],
    by linarith [rescaledBump_nonneg hφ hδ.le j x]⟩
/-- Zero-augmented binary Gilbert–Varshamov family `ω : Fin (M + 1) → (Fin m → ZMod 2)` for
`8 ≤ m` with `ω 0 = 0`, `M ≥ 2`, `2 ^ (m / 8) ≤ M`, and relative weight/distance `≥ m / 16`. -/
theorem exists_gv_hypercube_family {m : ℕ} (hm : 8 ≤ m) :
    ∃ (M : ℕ) (ω : Fin (M + 1) → (Fin m → ZMod 2)),
      2 ≤ M ∧ (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (M : ℝ) ∧ ω 0 = 0 ∧
      (∀ j : Fin (M + 1), j ≠ 0 → (m : ℝ) / 16 ≤ (hammingNorm (ω j) : ℝ)) ∧
      (∀ j k : Fin (M + 1), j ≠ 0 → k ≠ 0 → j ≠ k →
        (m : ℝ) / 16 ≤ (hammingDist (ω j) (ω k) : ℝ)) := by
  obtain ⟨M, ω', hM2, hMcard, _, hnorm', hdist'⟩ :=
    InformationTheory.exists_binary_gilbert_varshamov_indexed_zmod_two_sixteenth hm
  refine ⟨M, Fin.cons 0 ω', hM2, hMcard, rfl, fun j hj ↦ ?_, fun j k hj hk hjk ↦ ?_⟩
  · cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ j' => simpa [Fin.cons_succ] using hnorm' j'
  · cases j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ j' => cases k using Fin.cases with
      | zero => exact absurd rfl hk
      | succ k' => simpa [Fin.cons_succ] using hdist' j' k' fun h ↦ hjk (congrArg Fin.succ h)
end GridBumpsAndHypotheses

/-! ### 3. Measurable Finite-Dimensional `L^∞` and `L^2` Projections -/
section Projections
/-- Core interval `[bumpCenter δ j - δ / 4, bumpCenter δ j + δ / 4]` of length `δ / 2`. -/
def coreInterval (δ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Icc (bumpCenter δ j - δ / 4) (bumpCenter δ j + δ / 4)
/-- Definitional unfolding of `coreInterval`. -/
theorem coreInterval_def (δ : ℝ) (j : ℕ) :
    coreInterval δ j = Set.Icc (bumpCenter δ j - δ / 4) (bumpCenter δ j + δ / 4) := rfl
private lemma coreInterval_subset_Ioo {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    coreInterval δ j ⊆ Set.Ioo ((j : ℝ) * δ) (((j : ℝ) + 1) * δ) := fun _ hx ↦ by
  rw [coreInterval_def] at hx; simp only [Set.mem_Icc, bumpCenter_apply] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
private lemma coreInterval_subset_Icc_unit {δ : ℝ} (hδ : 0 < δ) {j : ℕ}
    (hj : ((j : ℝ) + 1) * δ ≤ 1) : coreInterval δ j ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦
  ⟨(mul_nonneg (Nat.cast_nonneg j) hδ.le).trans (coreInterval_subset_Ioo hδ j hx).1.le,
    (coreInterval_subset_Ioo hδ j hx).2.le.trans hj⟩
private lemma volume_real_coreInterval {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    volume.real (coreInterval δ j) = δ / 2 := by
  rw [coreInterval_def, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  ring
/-- Core-average vector `j ↦ (δ / 2)⁻¹ * ∫ x in coreInterval δ j, f x` into `Fin m → ℝ`. -/
def coreAvgVec (m : ℕ) (δ : ℝ) (f : ℝ → ℝ) (j : Fin m) : ℝ :=
  (δ / 2)⁻¹ * ∫ x in coreInterval δ j, f x
/-- Definitional unfolding of `coreAvgVec`. -/
theorem coreAvgVec_def (m : ℕ) (δ : ℝ) (f : ℝ → ℝ) :
    coreAvgVec m δ f = fun j : Fin m ↦ (δ / 2)⁻¹ * ∫ x in coreInterval δ j, f x := rfl
/-- Pointwise evaluation of `coreAvgVec`. -/
@[simp, grind =] theorem coreAvgVec_apply (m : ℕ) (δ : ℝ) (f : ℝ → ℝ) (j : Fin m) :
    coreAvgVec m δ f j = (δ / 2)⁻¹ * ∫ x in coreInterval δ j, f x := rfl
/-- Measurability of the clamped core-average projection `y ↦ coreAvgVec m δ (clamp (νHat y))`. -/
theorem measurable_coreAvgVec_clamp {α : Type*} [MeasurableSpace α] (m : ℕ) (δ : ℝ)
    {νHat : α → ℝ → ℝ} (hν : Measurable (Function.uncurry νHat)) :
    Measurable fun y ↦ coreAvgVec m δ (fun x ↦ max 0 (min 1 (νHat y x))) :=
  measurable_pi_iff.mpr fun j ↦ Measurable.const_mul
    (((measurable_const.max (measurable_const.min hν)).stronglyMeasurable).integral_prod_right'
      (ν := volume.restrict (coreInterval δ j))).measurable _
private lemma abs_clamp_zero_one_sub_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (t : ℝ) :
    |max 0 (min 1 t) - y| ≤ |t - y| := by
  rcases le_or_gt t 0 with ht0 | h0t
  · rw [min_eq_right (ht0.trans (hy0.trans hy1)), max_eq_left ht0,
      abs_of_nonpos (sub_nonpos.mpr hy0), abs_of_nonpos (sub_nonpos.mpr (ht0.trans hy0))]; linarith
  · rcases le_or_gt t 1 with ht1 | h1t
    · rw [min_eq_right ht1, max_eq_right h0t.le]
    · rw [min_eq_left h1t.le, max_eq_right (hy0.trans hy1), abs_of_nonneg (sub_nonneg.mpr hy1),
        abs_of_nonneg (sub_nonneg.mpr (hy1.trans h1t.le))]; linarith
private lemma integrableOn_clamp_of_measurable {α : Type*} [MeasurableSpace α] {νHat : α → ℝ → ℝ}
    (hν : Measurable (Function.uncurry νHat)) (y : α) {s : Set ℝ} (hs : volume s < ⊤) :
    IntegrableOn (fun x ↦ max 0 (min 1 (νHat y x))) s :=
  have : Fact (volume s < ⊤) := ⟨hs⟩
  Integrable.of_bound (measurable_const.max (measurable_const.min
    (hν.comp measurable_prodMk_left))).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [le_max_left (0 : ℝ) (min 1 (νHat y x))],
        max_le zero_le_one (min_le_left _ _)⟩)
private lemma integrableOn_sub_unit_of_bounds {f : ℝ → ℝ} {s : Set ℝ} (hsub : s ⊆ Set.Icc (0 : ℝ) 1)
    (hs_meas : MeasurableSet s) (hs_fin : volume s < ⊤)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hf_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ 1) : IntegrableOn f s :=
  have : Fact (volume s < ⊤) := ⟨hs_fin⟩
  Integrable.of_bound (hf_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) 1
    ((ae_restrict_mem hs_meas).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_bd x (hsub hx)).1]; exact (hf_bd x (hsub hx)).2)
/-- `L^\infty([0, 1])` contraction of `coreAvgVec` under `[0, 1]`-clamping. -/
theorem dist_coreAvgVec_clamp_le_eLpNorm {α : Type*} [MeasurableSpace α] {m : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hmδ : (m : ℝ) * δ ≤ 1) {νHat : α → ℝ → ℝ}
    (hν : Measurable (Function.uncurry νHat)) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hf_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ 1) (y : α) :
    ENNReal.ofReal (dist (coreAvgVec m δ (fun x ↦ max 0 (min 1 (νHat y x))))
        (coreAvgVec m δ f)) ≤
      eLpNorm (fun x ↦ νHat y x - f x) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  let ν₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  set M := eLpNorm (fun x ↦ νHat y x - f x) ⊤ ν₀
  rcases eq_or_ne M ⊤ with hMtop | hMfin
  · rw [hMtop]; exact le_top
  · have hsub_meas : AEStronglyMeasurable (fun x ↦ νHat y x - f x) ν₀ :=
      (hν.comp measurable_prodMk_left).aestronglyMeasurable.sub hf_meas
    have hae_norm : ∀ᵐ x ∂ν₀, |νHat y x - f x| ≤ M.toReal := by
      have hae_e : ∀ᵐ x ∂ν₀, ‖νHat y x - f x‖ₑ ≤ M := by
        simpa only [M, eLpNorm_exponent_top hsub_meas, eLpNormEssSup_eq_essSup_eNorm] using
          ENNReal.ae_le_essSup (μ := ν₀) fun x ↦ ‖νHat y x - f x‖ₑ
      exact hae_e.mono fun x hx ↦
        (ENNReal.ofReal_le_iff_le_toReal hMfin).mp (Real.eNorm_eq_ofReal_abs _ ▸ hx)
    have hcoord : ∀ j : Fin m,
        |coreAvgVec m δ (fun x ↦ max 0 (min 1 (νHat y x))) j - coreAvgVec m δ f j| ≤
          M.toReal := fun j ↦ by
      have hsub := coreInterval_subset_Icc_unit hδ
        ((mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt : (j : ℝ) + 1 ≤ m) hδ.le).trans hmδ)
      have hvol_lt : volume (coreInterval δ j) < ⊤ := by
        rw [coreInterval_def, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
      have hfin_core : Fact (volume (coreInterval δ j) < ⊤) := ⟨hvol_lt⟩
      let g : ℝ → ℝ := fun x ↦ max 0 (min 1 (νHat y x))
      have hg_int := integrableOn_clamp_of_measurable hν y hvol_lt
      have hf_int := integrableOn_sub_unit_of_bounds hsub (measurableSet_Icc
        (a := bumpCenter δ j - δ / 4) (b := bumpCenter δ j + δ / 4)) hvol_lt hf_meas hf_bd
      have hae_sub : ∀ᵐ x ∂(volume.restrict (coreInterval δ j)), |g x - f x| ≤ M.toReal := by
        filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hae_norm,
          ae_restrict_mem (measurableSet_Icc (a := bumpCenter δ j - δ / 4)
            (b := bumpCenter δ j + δ / 4))] with x hx_n hx_m
        exact (abs_clamp_zero_one_sub_le (hf_bd x (hsub hx_m)).1 (hf_bd x (hsub hx_m)).2
          (νHat y x)).trans hx_n
      have hint_le : |∫ x in coreInterval δ j, (g x - f x)| ≤ (δ / 2) * M.toReal := calc
        |∫ x in coreInterval δ j, (g x - f x)| ≤ ∫ x in coreInterval δ j, |g x - f x| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ g x - f x)
        _ ≤ ∫ _ in coreInterval δ j, M.toReal :=
            integral_mono_ae (hg_int.sub hf_int).norm (integrable_const _) hae_sub
        _ = (δ / 2) * M.toReal := by
            rw [setIntegral_const, smul_eq_mul, volume_real_coreInterval hδ.le j]
      rw [coreAvgVec_apply, coreAvgVec_apply, ← mul_sub, ← integral_sub hg_int hf_int,
        abs_mul, abs_of_pos (inv_pos.mpr (half_pos hδ))]
      calc (δ / 2)⁻¹ * |∫ x in coreInterval δ j, (g x - f x)|
            ≤ (δ / 2)⁻¹ * ((δ / 2) * M.toReal) :=
              mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr (half_pos hδ)).le
        _ = M.toReal := by field_simp [hδ.ne']
    have hdist : dist (coreAvgVec m δ (fun x ↦ max 0 (min 1 (νHat y x)))) (coreAvgVec m δ f) ≤
        M.toReal := by
      rw [dist_eq_norm, pi_norm_le_iff_of_nonneg ENNReal.toReal_nonneg]
      exact fun j ↦ by simpa only [Pi.sub_apply, Real.norm_eq_abs] using hcoord j
    exact (ENNReal.ofReal_le_ofReal hdist).trans_eq (ENNReal.ofReal_toReal hMfin)
private lemma coreAvgVec_const_one {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (j : Fin m) :
    coreAvgVec m δ (fun _ ↦ 1) j = 1 := by
  rw [coreAvgVec_apply, setIntegral_const, smul_eq_mul, mul_one,
    volume_real_coreInterval hδ.le j, inv_mul_cancel₀ (half_pos hδ).ne']
private lemma coreAvgVec_rescaledBump_eq {m : ℕ} {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) (r j : Fin m) :
    coreAvgVec m δ (rescaledBump β δ φ r) j =
      if r = j then (2 * bumpCoreIntegral φ) * δ ^ β else 0 := by
  split_ifs with h
  · subst h; rw [coreAvgVec_apply, coreInterval_def, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : bumpCenter δ r - δ / 4 ≤
        bumpCenter δ r + δ / 4)]
    have hfun : (fun x ↦ rescaledBump β δ φ r x) =
        fun x ↦ δ ^ β * (fun t ↦ φ (t / δ)) (x - bumpCenter δ r) := rfl
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun t ↦ φ (t / δ)) (bumpCenter δ r),
      intervalIntegral.integral_comp_div φ hδ.ne',
      show (bumpCenter δ r - δ / 4 - bumpCenter δ r) / δ = -1 / 4 by field_simp [hδ.ne']; ring,
      show (bumpCenter δ r + δ / 4 - bumpCenter δ r) / δ = 1 / 4 by field_simp [hδ.ne']; ring,
      smul_eq_mul, intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4),
      ← integral_Icc_eq_integral_Ioc, ← bumpCoreIntegral_def]; field_simp [hδ.ne']
  · rw [coreAvgVec_apply]
    have hzero : ∫ x in coreInterval δ j, rescaledBump β δ φ r x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hj_pos : 0 < rescaledBump β δ φ j x := by
          rw [rescaledBump_apply]; exact mul_pos (Real.rpow_pos_of_pos hδ β)
            (hφ.2.2.1 _ ((div_sub_bumpCenter_mem_Ioo_iff hδ j x).mpr
              (coreInterval_subset_Ioo hδ j hx)))
        exact (mul_eq_zero.mp (rescaledBump_mul_eq_zero_of_ne hφ hδ (Fin.val_ne_of_ne h)
          x)).resolve_right hj_pos.ne'
    rw [hzero, mul_zero]
private lemma coreAvgVec_singleBumpHypothesis {m : ℕ} {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) (r j : Fin m) :
    coreAvgVec m δ (singleBumpHypothesis β δ φ r) j =
      1 - if r = j then (2 * bumpCoreIntegral φ) * δ ^ β else 0 := by
  have hvol : volume (coreInterval δ j) < ⊤ := by
    rw [coreInterval_def, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  rw [coreAvgVec_apply, show (fun x ↦ singleBumpHypothesis β δ φ r x) =
      fun x ↦ (1 : ℝ) - rescaledBump β δ φ r x from rfl,
    integral_sub (integrableOn_const hvol.ne)
      (continuous_rescaledBump hφ δ r).continuousOn.integrableOn_Icc,
    mul_sub, ← coreAvgVec_apply, ← coreAvgVec_apply, coreAvgVec_const_one hδ j,
    coreAvgVec_rescaledBump_eq hφ hδ r j]
/-- Core-average separation `(2 * bumpCoreIntegral φ) * δ ^ β` between single-bump hypotheses. -/
theorem dist_coreAvgVec_singleBump_ge {m : ℕ} {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) {ν : Fin (m + 1) → ℝ → ℝ}
    (hν0 : ν 0 = fun _ ↦ 1) (hνs : ∀ r : Fin m, ν r.succ = singleBumpHypothesis β δ φ r)
    {j k : Fin (m + 1)} (hjk : j ≠ k) :
    (2 * bumpCoreIntegral φ) * δ ^ β ≤ dist (coreAvgVec m δ (ν j)) (coreAvgVec m δ (ν k)) := by
  have hpos : 0 < (2 * bumpCoreIntegral φ) * δ ^ β :=
    mul_pos (mul_pos zero_lt_two (bumpCoreIntegral_pos hφ)) (Real.rpow_pos_of_pos hδ β)
  have coord_le : ∀ r : Fin m, |coreAvgVec m δ (ν j) r - coreAvgVec m δ (ν k) r| ≤
      dist (coreAvgVec m δ (ν j)) (coreAvgVec m δ (ν k)) := fun r ↦ by
    rw [dist_eq_norm]; simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm
      (coreAvgVec m δ (ν j) - coreAvgVec m δ (ν k)) r
  cases j using Fin.cases with
  | zero => cases k using Fin.cases with
    | zero => exact absurd rfl hjk
    | succ k' =>
      have hk := coord_le k'; rw [hν0, hνs k'] at hk ⊢
      rw [coreAvgVec_const_one hδ k', coreAvgVec_singleBumpHypothesis hφ hδ k' k'] at hk
      simpa [abs_of_pos hpos] using hk
  | succ j' => cases k using Fin.cases with
    | zero =>
      have hj := coord_le j'; rw [hν0, hνs j'] at hj ⊢
      rw [coreAvgVec_const_one hδ j', coreAvgVec_singleBumpHypothesis hφ hδ j' j'] at hj
      simpa [abs_of_pos hpos] using hj
    | succ k' =>
      have hne : j' ≠ k' := fun h ↦ hjk (congrArg Fin.succ h)
      have hj := coord_le j'; rw [hνs j', hνs k'] at hj ⊢
      rw [coreAvgVec_singleBumpHypothesis hφ hδ j' j',
        coreAvgVec_singleBumpHypothesis hφ hδ k' j'] at hj
      simpa [hne.symm, abs_of_pos hpos] using hj
/-- Orthonormal bump projection into `EuclideanSpace ℝ (Fin m)` for `L^2` lower bounds. -/
def l2BumpProjection (m : ℕ) (β δ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun r : Fin m ↦ (Real.sqrt (δ ^ (2 * β + 1) * bumpL2NormSq φ))⁻¹ *
    ∫ x in Set.Icc (0 : ℝ) 1, f x * rescaledBump β δ φ r x
/-- Definitional unfolding of `l2BumpProjection`. -/
theorem l2BumpProjection_def (m : ℕ) (β δ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ) :
    l2BumpProjection m β δ φ f = WithLp.toLp 2 fun r : Fin m ↦
      (Real.sqrt (δ ^ (2 * β + 1) * bumpL2NormSq φ))⁻¹ *
        ∫ x in Set.Icc (0 : ℝ) 1, f x * rescaledBump β δ φ r x := rfl
/-- Coordinate evaluation of `l2BumpProjection`. -/
@[simp, grind =] theorem l2BumpProjection_apply (m : ℕ) (β δ : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ)
    (r : Fin m) : l2BumpProjection m β δ φ f r =
      (Real.sqrt (δ ^ (2 * β + 1) * bumpL2NormSq φ))⁻¹ *
        ∫ x in Set.Icc (0 : ℝ) 1, f x * rescaledBump β δ φ r x := rfl
/-- Measurability of the clamped `l2BumpProjection` into `EuclideanSpace ℝ (Fin m)`. -/
theorem measurable_l2BumpProjection_clamp {α : Type*} [MeasurableSpace α] (m : ℕ) (β δ : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {νHat : α → ℝ → ℝ}
    (hν : Measurable (Function.uncurry νHat)) :
    Measurable fun y ↦ l2BumpProjection m β δ φ (fun x ↦ max 0 (min 1 (νHat y x))) := by
  have hpi : Measurable fun y (r : Fin m) ↦
      (Real.sqrt (δ ^ (2 * β + 1) * bumpL2NormSq φ))⁻¹ *
        ∫ x in Set.Icc (0 : ℝ) 1, max 0 (min 1 (νHat y x)) * rescaledBump β δ φ r x := by
    refine measurable_pi_iff.mpr fun r ↦ Measurable.const_mul ?_ _
    have hres : Measurable (rescaledBump β δ φ r) := by
      rw [rescaledBump_def]
      exact measurable_const.mul (hφ.comp ((measurable_id.sub_const _).div_const δ))
    exact (((measurable_const.max (measurable_const.min hν)).mul
      (hres.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Icc (0 : ℝ) 1))).measurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp hpi
private lemma integral_rescaledBump_mul_on_unit {m : ℕ} {β δ L' : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) (hmδ : (m : ℝ) * δ ≤ 1) (s r : Fin m) :
    ∫ x in Set.Icc (0 : ℝ) 1, rescaledBump β δ φ s x * rescaledBump β δ φ r x =
      if s = r then δ ^ (2 * β + 1) * bumpL2NormSq φ else 0 := by
  split_ifs with h
  · subst h
    have hr1 : (s : ℝ) * δ + δ ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast s.isLt : (s : ℝ) + 1 ≤ m) hδ.le]
    simpa only [sq] using integral_sq_rescaledBump_on_unit hφ hδ hr1
  · exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦
      rescaledBump_mul_eq_zero_of_ne hφ hδ (Fin.val_ne_of_ne h) x
private lemma bessel_sum_sq_le_integral_on_unit {m : ℕ} {e : Fin m → ℝ → ℝ} {h : ℝ → ℝ}
    (he_cont : ∀ r : Fin m, Continuous (e r))
    (he_diag : ∀ r : Fin m, ∫ x in Set.Icc (0 : ℝ) 1, e r x * e r x = 1)
    (he_off : ∀ r s : Fin m, r ≠ s → ∫ x in Set.Icc (0 : ℝ) 1, e r x * e s x = 0)
    (hh_sq : IntegrableOn (fun x ↦ h x ^ 2) (Set.Icc (0 : ℝ) 1))
    (hhe : ∀ r : Fin m, IntegrableOn (fun x ↦ h x * e r x) (Set.Icc (0 : ℝ) 1)) :
    ∑ r : Fin m, (∫ x in Set.Icc (0 : ℝ) 1, h x * e r x) ^ 2 ≤
      ∫ x in Set.Icc (0 : ℝ) 1, h x ^ 2 := by
  let c : Fin m → ℝ := fun r ↦ ∫ x in Set.Icc (0 : ℝ) 1, h x * e r x
  have he_rs : ∀ r s : Fin m, IntegrableOn (fun x ↦ c r * c s * (e r x * e s x))
      (Set.Icc (0 : ℝ) 1) := fun r s ↦
    (((he_cont r).mul (he_cont s)).continuousOn.integrableOn_Icc).congr_fun (fun _ _ ↦ rfl)
      measurableSet_Icc |>.const_mul _
  have hlin_int : IntegrableOn (fun x ↦ ∑ r : Fin m, c r * (h x * e r x)) (Set.Icc (0 : ℝ) 1) :=
    integrable_finsetSum _ fun r _ ↦ (hhe r).const_mul (c r)
  have hquad_int : IntegrableOn
      (fun x ↦ ∑ r : Fin m, ∑ s : Fin m, c r * c s * (e r x * e s x)) (Set.Icc (0 : ℝ) 1) :=
    integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ he_rs r s
  have h_nn : 0 ≤ ∫ x in Set.Icc (0 : ℝ) 1, (h x - ∑ r : Fin m, c r * e r x) ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _
  have hexpand : ∀ x : ℝ, (h x - ∑ r : Fin m, c r * e r x) ^ 2 =
      (h x ^ 2 - 2 * ∑ r : Fin m, c r * (h x * e r x)) +
        ∑ r : Fin m, ∑ s : Fin m, c r * c s * (e r x * e s x) := fun x ↦ by
    have hsq : (∑ r : Fin m, c r * e r x) ^ 2 =
        ∑ r : Fin m, ∑ s : Fin m, c r * c s * (e r x * e s x) := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hcr : h x * ∑ r : Fin m, c r * e r x = ∑ r : Fin m, c r * (h x * e r x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    linarith [show (h x - ∑ r : Fin m, c r * e r x) ^ 2 =
      h x ^ 2 - 2 * (h x * ∑ r : Fin m, c r * e r x) + (∑ r : Fin m, c r * e r x) ^ 2 by ring]
  have hsub_int : IntegrableOn (fun x ↦ h x ^ 2 - 2 * ∑ r : Fin m, c r * (h x * e r x))
      (Set.Icc (0 : ℝ) 1) := hh_sq.sub (hlin_int.const_mul 2)
  have hlin2 : IntegrableOn (fun x ↦ 2 * ∑ r : Fin m, c r * (h x * e r x))
      (Set.Icc (0 : ℝ) 1) := hlin_int.const_mul 2
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hexpand x,
    integral_add hsub_int hquad_int, integral_sub hh_sq hlin2, integral_const_mul,
    integral_finsetSum _ fun r _ ↦ (hhe r).const_mul (c r),
    integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ he_rs r s] at h_nn
  have hlin_val : ∑ r : Fin m, ∫ x in Set.Icc (0 : ℝ) 1, c r * (h x * e r x) =
      ∑ r : Fin m, c r ^ 2 := Finset.sum_congr rfl fun r _ ↦ by rw [integral_const_mul, sq]
  have hquad_val : ∑ r : Fin m, ∫ x in Set.Icc (0 : ℝ) 1,
      (∑ s : Fin m, c r * c s * (e r x * e s x)) = ∑ r : Fin m, c r ^ 2 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [integral_finsetSum _ fun s _ ↦ he_rs r s]
    exact (Finset.sum_eq_single r (fun s _ hsr ↦ by
      rw [integral_const_mul, he_off r s hsr.symm, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ r) h)).trans (by rw [integral_const_mul, he_diag r,
        mul_one, sq])
  rw [hlin_val, hquad_val] at h_nn; linarith
/-- Bessel inequality on `[0, 1]` for `l2BumpProjection` composed with `[0, 1]`-clamping. -/
theorem dist_sq_l2BumpProjection_clamp_le {α : Type*} [MeasurableSpace α] {m : ℕ} {β δ L' : ℝ}
    {φ : ℝ → ℝ} (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) (hmδ : (m : ℝ) * δ ≤ 1)
    {νHat : α → ℝ → ℝ} (hν : Measurable (Function.uncurry νHat))
    {f : ℝ → ℝ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hf_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ 1) (y : α) :
    ENNReal.ofReal (dist (l2BumpProjection m β δ φ (fun x ↦ max 0 (min 1 (νHat y x))))
        (l2BumpProjection m β δ φ f) ^ 2) ≤
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f x) ^ 2) := by
  have hvol_unit : volume (Set.Icc (0 : ℝ) 1) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hfin_unit : Fact (volume (Set.Icc (0 : ℝ) 1) < ⊤) := ⟨hvol_unit⟩
  let g : ℝ → ℝ := fun x ↦ max 0 (min 1 (νHat y x))
  let N2 : ℝ := δ ^ (2 * β + 1) * bumpL2NormSq φ
  have hN2_pos : 0 < N2 := mul_pos (Real.rpow_pos_of_pos hδ _) (bumpL2NormSq_pos hφ)
  let e : Fin m → ℝ → ℝ := fun r x ↦ (Real.sqrt N2)⁻¹ * rescaledBump β δ φ r x
  have he_cont : ∀ r : Fin m, Continuous (e r) := fun r ↦
    continuous_const.mul (continuous_rescaledBump hφ δ r)
  have he_prod : ∀ r s : Fin m, ∫ x in Set.Icc (0 : ℝ) 1, e r x * e s x =
      if r = s then 1 else 0 := fun r s ↦ by
    have hfun : (fun x ↦ e r x * e s x) =
        fun x ↦ N2⁻¹ * (rescaledBump β δ φ r x * rescaledBump β δ φ s x) := by
      ext x; dsimp only [e]; rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hN2_pos.le]
    rw [hfun, integral_const_mul, integral_rescaledBump_mul_on_unit hφ hδ hmδ r s]
    split_ifs
    · exact inv_mul_cancel₀ hN2_pos.ne'
    · exact mul_zero _
  have hg_int := integrableOn_clamp_of_measurable hν y hvol_unit
  have hf_int :=
    integrableOn_sub_unit_of_bounds Subset.rfl measurableSet_Icc hvol_unit hf_meas hf_bd
  let h : ℝ → ℝ := fun x ↦ g x - f x
  have hh_sq_int : IntegrableOn (fun x ↦ h x ^ 2) (Set.Icc (0 : ℝ) 1) :=
    Integrable.of_bound ((hg_int.aestronglyMeasurable.sub hf_meas).pow 2) 1
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
        have hg0 : 0 ≤ g x := le_max_left _ _
        have hg1 : g x ≤ 1 := max_le zero_le_one (min_le_left _ _)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [(hf_bd x hx).2],
          by linarith [(hf_bd x hx).1]⟩) 2).trans_eq (one_pow 2))
  have hb_mul : ∀ {u : ℝ → ℝ}, IntegrableOn u (Set.Icc (0 : ℝ) 1) → ∀ r : Fin m,
      IntegrableOn (fun x ↦ u x * e r x) (Set.Icc (0 : ℝ) 1) := fun hu r ↦
    hu.mul_bdd ((he_cont r).continuousOn.aestronglyMeasurable measurableSet_Icc)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (rescaledBump_nonneg hφ hδ.le r x))]
        exact mul_le_mul_of_nonneg_left (rescaledBump_le hφ hδ.le r x)
          (inv_nonneg.mpr (Real.sqrt_nonneg _)))
  have hhe_int : ∀ r : Fin m, IntegrableOn (fun x ↦ h x * e r x) (Set.Icc (0 : ℝ) 1) := fun r ↦
    ((hb_mul hg_int r).sub (hb_mul hf_int r)).congr (ae_of_all _ fun x ↦ by dsimp [h]; ring)
  have hdiff_c : ∀ r : Fin m, l2BumpProjection m β δ φ g r - l2BumpProjection m β δ φ f r =
      ∫ x in Set.Icc (0 : ℝ) 1, h x * e r x := fun r ↦ by
    have hmul_int : ∀ u : ℝ → ℝ, (Real.sqrt N2)⁻¹ * ∫ x in Set.Icc (0 : ℝ) 1,
        u x * rescaledBump β δ φ r x = ∫ x in Set.Icc (0 : ℝ) 1, u x * e r x := fun u ↦ by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by dsimp only [e]; ring
    rw [l2BumpProjection_apply, l2BumpProjection_apply, hmul_int g, hmul_int f,
      ← integral_sub (hb_mul hg_int r) (hb_mul hf_int r)]
    exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ by dsimp only [h]; ring
  have hdist_sq : dist (l2BumpProjection m β δ φ g) (l2BumpProjection m β δ φ f) ^ 2 =
      ∑ r : Fin m, (∫ x in Set.Icc (0 : ℝ) 1, h x * e r x) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Real.dist_eq, sq_abs, hdiff_c r]
  have hbessel := hdist_sq ▸ bessel_sum_sq_le_integral_on_unit he_cont
    (fun r ↦ by simpa using he_prod r r) (fun r s hrs ↦ by simpa [hrs] using he_prod r s)
    hh_sq_int hhe_int
  by_cases htop : ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - f x) ^ 2) = ⊤
  · rw [htop]; exact le_top
  · have hint_sq : IntegrableOn (fun x ↦ (νHat y x - f x) ^ 2) (Set.Icc (0 : ℝ) 1) :=
      (lintegral_ofReal_ne_top_iff_integrable
        (((hν.comp measurable_prodMk_left).aestronglyMeasurable.sub hf_meas).pow 2)
        (ae_of_all _ fun _ ↦ sq_nonneg _)).mp htop
    have hint_mono : ∫ x in Set.Icc (0 : ℝ) 1, h x ^ 2 ≤
        ∫ x in Set.Icc (0 : ℝ) 1, (νHat y x - f x) ^ 2 := by
      refine integral_mono_ae hh_sq_int hint_sq ((ae_restrict_mem measurableSet_Icc).mono
        fun x hx ↦ ?_)
      dsimp only; rw [← sq_abs, ← sq_abs (νHat y x - f x)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_clamp_zero_one_sub_le (hf_bd x hx).1 (hf_bd x hx).2 (νHat y x)) 2
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hbessel.trans hint_mono)
/-- Hypercube `L^2`-projection separation from Gilbert–Varshamov Hamming bounds. -/
theorem dist_sq_l2BumpProjection_hypercube_ge {M m : ℕ} {β δ L' : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) (hmδ : (m : ℝ) * δ ≤ 1)
    {ω : Fin (M + 1) → (Fin m → ZMod 2)} (hω0 : ω 0 = 0)
    (hnorm : ∀ j : Fin (M + 1), j ≠ 0 → (m : ℝ) / 16 ≤ (hammingNorm (ω j) : ℝ))
    (hdist : ∀ j k : Fin (M + 1), j ≠ 0 → k ≠ 0 → j ≠ k →
      (m : ℝ) / 16 ≤ (hammingDist (ω j) (ω k) : ℝ))
    {j k : Fin (M + 1)} (hjk : j ≠ k) :
    (m : ℝ) / 16 * δ ^ (2 * β + 1) * bumpL2NormSq φ ≤
      dist (l2BumpProjection m β δ φ (hypercubePerturbedFn m β δ φ (ω j)))
        (l2BumpProjection m β δ φ (hypercubePerturbedFn m β δ φ (ω k))) ^ 2 := by
  let N2 : ℝ := δ ^ (2 * β + 1) * bumpL2NormSq φ
  have hN2_pos : 0 < N2 := mul_pos (Real.rpow_pos_of_pos hδ _) (bumpL2NormSq_pos hφ)
  have hN_pos : 0 < Real.sqrt N2 := Real.sqrt_pos.mpr hN2_pos
  let ν : Fin (M + 1) → ℝ → ℝ := fun q ↦ hypercubePerturbedFn m β δ φ (ω q)
  have hint_res : ∀ q r : Fin m, IntegrableOn (fun x ↦ rescaledBump β δ φ q x *
      rescaledBump β δ φ r x) (Set.Icc (0 : ℝ) 1) := fun q r ↦
    ((continuous_rescaledBump hφ δ q).mul
      (continuous_rescaledBump hφ δ r)).continuousOn.integrableOn_Icc
  have hint_ν : ∀ q : Fin (M + 1), ∀ r : Fin m,
      IntegrableOn (fun x ↦ ν q x * rescaledBump β δ φ r x) (Set.Icc (0 : ℝ) 1) := fun q r ↦ by
    have hfun : (fun x ↦ ν q x * rescaledBump β δ φ r x) = fun x ↦
        rescaledBump β δ φ r x - ∑ s : Fin m, (if ω q s = 0 then (0 : ℝ) else 1) *
          (rescaledBump β δ φ s x * rescaledBump β δ φ r x) := by
      ext x; simp only [ν, hypercubePerturbedFn_apply, sub_mul, one_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hfun]
    exact (continuous_rescaledBump hφ δ r).continuousOn.integrableOn_Icc.sub
      (integrable_finsetSum _ fun s _ ↦ (hint_res s r).const_mul _)
  have hcoord : ∀ r : Fin m,
      l2BumpProjection m β δ φ (ν j) r - l2BumpProjection m β δ φ (ν k) r =
        ((if ω k r = 0 then (0 : ℝ) else 1) - (if ω j r = 0 then (0 : ℝ) else 1)) *
          Real.sqrt N2 := fun r ↦ by
    have hsub_fun : (fun x ↦ ν j x * rescaledBump β δ φ r x - ν k x * rescaledBump β δ φ r x) =
        fun x ↦ ∑ s : Fin m, ((if ω k s = 0 then (0 : ℝ) else 1) -
            (if ω j s = 0 then (0 : ℝ) else 1)) *
          (rescaledBump β δ φ s x * rescaledBump β δ φ r x) := by
      ext x; simp only [ν, hypercubePerturbedFn_apply, ← sub_mul, sub_sub_sub_cancel_left,
        ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [l2BumpProjection_apply, l2BumpProjection_apply, ← mul_sub,
      ← integral_sub (hint_ν j r) (hint_ν k r), hsub_fun,
      integral_finsetSum _ fun s _ ↦ (hint_res s r).const_mul _]
    have hsingle : ∑ s : Fin m, ∫ x in Set.Icc (0 : ℝ) 1,
        ((if ω k s = 0 then (0 : ℝ) else 1) - (if ω j s = 0 then (0 : ℝ) else 1)) *
          (rescaledBump β δ φ s x * rescaledBump β δ φ r x) =
        ((if ω k r = 0 then (0 : ℝ) else 1) - (if ω j r = 0 then (0 : ℝ) else 1)) * N2 := by
      simp_rw [integral_const_mul, integral_rescaledBump_mul_on_unit hφ hδ hmδ]
      simp [Finset.sum_ite_eq', N2]
    have hsqrt_eq : (Real.sqrt N2)⁻¹ * N2 = Real.sqrt N2 := by
      calc (Real.sqrt N2)⁻¹ * N2 = (Real.sqrt N2)⁻¹ * (Real.sqrt N2 * Real.sqrt N2) := by
            rw [Real.mul_self_sqrt hN2_pos.le]
        _ = Real.sqrt N2 := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
    change (Real.sqrt N2)⁻¹ * _ = _; rw [hsingle, mul_left_comm, hsqrt_eq]
  have hbit_sq : ∀ r : Fin m,
      (((if ω k r = 0 then (0 : ℝ) else 1) - (if ω j r = 0 then (0 : ℝ) else 1)) *
          Real.sqrt N2) ^ 2 = (if ω j r ≠ ω k r then (1 : ℝ) else 0) * N2 := fun r ↦ by
    rw [mul_pow, Real.sq_sqrt hN2_pos.le]; congr 1
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> [left; right] <;> rfl
    rcases hcases (ω j r) with hj | hj <;> rcases hcases (ω k r) with hk | hk <;> simp [hj, hk]
  have hdist_exact : dist (l2BumpProjection m β δ φ (ν j)) (l2BumpProjection m β δ φ (ν k)) ^ 2 =
      (hammingDist (ω j) (ω k) : ℝ) * N2 := by
    rw [EuclideanSpace.dist_sq_eq]
    have hsum : ∑ r : Fin m, dist (l2BumpProjection m β δ φ (ν j) r)
        (l2BumpProjection m β δ φ (ν k) r) ^ 2 =
        ∑ r : Fin m, (if ω j r ≠ ω k r then (1 : ℝ) else 0) * N2 :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Real.dist_eq, sq_abs, hcoord r, hbit_sq r]
    rw [hsum, ← Finset.sum_mul, hammingDist, Finset.card_filter]; push_cast; rfl
  have hham : (m : ℝ) / 16 ≤ (hammingDist (ω j) (ω k) : ℝ) := by
    by_cases hj0 : j = 0
    · subst hj0; rw [hω0, hammingDist_zero_left]; exact hnorm k hjk.symm
    · by_cases hk0 : k = 0
      · subst hk0; rw [hω0, hammingDist_zero_right]; exact hnorm j hj0
      · exact hdist j k hj0 hk0 hjk
  rw [hdist_exact, mul_assoc]; exact mul_le_mul_of_nonneg_right hham hN2_pos.le
end Projections

/-! ### 4. Quantitative Riemann-Sum Approximation Helper -/
section RiemannSum
private lemma card_filter_overlap_le {n : ℕ} {δ b : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ)
    (hnδ : 1 ≤ (n : ℝ) * δ) :
    ((Finset.univ.filter fun i : Fin n ↦
        b - δ / 2 < ((i : ℕ) + 1 : ℝ) / n ∧ (i : ℝ) / n < b + δ / 2).card : ℝ) ≤
      3 * ((n : ℝ) * δ) := by
  let S := Finset.univ.filter fun i : Fin n ↦
    b - δ / 2 < ((i : ℕ) + 1 : ℝ) / n ∧ (i : ℝ) / n < b + δ / 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hS : S.Nonempty
  · set i₀ := S.min' hS; set i₁ := S.max' hS
    have hi₀₁ : i₀.1 ≤ i₁.1 := S.min'_le i₁ (S.max'_mem hS)
    have hcard_nat : S.card ≤ i₁.1 - i₀.1 + 1 := by
      have hinj : S.card ≤ (Finset.Icc i₀.1 i₁.1).card := Finset.card_le_card_of_injOn Fin.val
        (fun i hi ↦ Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
      have hcard_icc : (Finset.Icc i₀.1 i₁.1).card = i₁.1 + 1 - i₀.1 := Nat.card_Icc _ _; omega
    have hcard_r : (S.card : ℝ) ≤ (i₁ : ℝ) - (i₀ : ℝ) + 1 := by
      have hcast : (S.card : ℝ) ≤ ((i₁.1 - i₀.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      rwa [Nat.cast_add, Nat.cast_sub hi₀₁, Nat.cast_one] at hcast
    have hlow : (n : ℝ) * (b - δ / 2) - 1 < (i₀ : ℝ) := by
      have h1 := (lt_div_iff₀ hn_pos).mp (Finset.mem_filter.mp (S.min'_mem hS)).2.1; linarith
    have hhigh : (i₁ : ℝ) < (n : ℝ) * (b + δ / 2) := by
      have h1 := (div_lt_iff₀ hn_pos).mp (Finset.mem_filter.mp (S.max'_mem hS)).2.2; linarith
    linarith
  · change (S.card : ℝ) ≤ 3 * ((n : ℝ) * δ)
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]; positivity
/-- Quantitative Riemann-sum approximation error for `C^1` functions supported in `(-1 / 2, 1 / 2)`
evaluated along `gridPoint n`. -/
theorem riemannSum_rescaled_support_error {n : ℕ} {δ b M_ψ : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : ∀ u, u ∉ Set.Ioo (-1 / 2 : ℝ) (1 / 2) → ψ u = 0)
    (hM : ∀ u, |deriv ψ u| ≤ M_ψ) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hb0 : 0 ≤ b - δ / 2) (hb1 : b + δ / 2 ≤ 1) (hnδ : 1 ≤ (n : ℝ) * δ) :
    |((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, ψ ((gridPoint n i - b) / δ) - ∫ u : ℝ, ψ u| ≤
      M_ψ * (3 / ((n : ℝ) * δ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_nn : 0 ≤ M_ψ := (abs_nonneg _).trans (hM 0)
  let g : ℝ → ℝ := fun x ↦ ψ ((x - b) / δ)
  have hg_cd : ContDiff ℝ 1 g := hψ.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hg_cont : Continuous g := hg_cd.continuous
  have hg_diff : Differentiable ℝ g := hg_cd.differentiable one_ne_zero
  have hg_deriv : ∀ x : ℝ, |deriv g x| ≤ M_ψ / δ := fun x ↦ by
    have haff : HasDerivAt (fun z ↦ (z - b) / δ) δ⁻¹ x := by
      simpa only [id_eq, sub_zero, one_div] using ((hasDerivAt_id x).sub_const b).div_const δ
    have hcomp : HasDerivAt g (deriv ψ ((x - b) / δ) * δ⁻¹) x :=
      (hψ.differentiable one_ne_zero ((x - b) / δ)).hasDerivAt.comp x haff
    rw [hcomp.deriv, abs_mul, abs_of_pos (inv_pos.mpr hδ), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hM _) hδ.le
  have hg_supp : ∀ x : ℝ, x ∉ Set.Ioo (b - δ / 2) (b + δ / 2) → g x = 0 := fun x hx ↦
    hsupp _ ((div_sub_mem_Ioo_iff hδ x).not.mpr hx)
  have hint_eq : ∫ u : ℝ, ψ u = δ⁻¹ * ∫ x in (0 : ℝ)..1, g x := by
    have hsub_supp : Function.support g ⊆ Set.Ioc (0 : ℝ) 1 := fun x hx ↦ by
      have hx_in : x ∈ Set.Ioo (b - δ / 2) (b + δ / 2) := by
        by_contra hnot; exact hx (hg_supp x hnot)
      exact ⟨hb0.trans_lt hx_in.1, (hx_in.2.trans_le hb1).le⟩
    rw [intervalIntegral.integral_eq_integral_of_support_subset hsub_supp]
    have hdiv : (fun x : ℝ ↦ ψ ((x - b) / δ)) = fun x ↦ (fun t ↦ ψ (δ⁻¹ * t)) (x - b) := by
      ext x; rw [div_eq_inv_mul]
    change ∫ u : ℝ, ψ u = δ⁻¹ * ∫ x : ℝ, ψ ((x - b) / δ)
    rw [hdiv, integral_sub_right_eq_self (fun t ↦ ψ (δ⁻¹ * t)) b,
      Measure.integral_comp_mul_left ψ δ⁻¹, inv_inv, abs_of_pos hδ, smul_eq_mul,
      inv_mul_cancel_left₀ hδ.ne']
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / n
  have hsum_adj : ∫ x in (0 : ℝ)..1, g x = ∑ i : Fin n, ∫ x in a i..a (i.1 + 1), g x := by
    rw [← show a 0 = 0 by simp [a], ← show a n = 1 by simp [a, div_self hn_pos.ne'],
      ← intervalIntegral.sum_integral_adjacent_intervals
      fun k _ ↦ hg_cont.intervalIntegrable (a k) (a (k + 1))]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in a k..a (k + 1), g x) n).symm
  have hlen : ∀ i : Fin n, a (i.1 + 1) - a i = (n : ℝ)⁻¹ := fun i ↦ by
    simp only [a, Nat.cast_add, Nat.cast_one]; field_simp [hn_pos.ne']; ring
  have hrew : ((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, ψ ((gridPoint n i - b) / δ) - ∫ u : ℝ, ψ u =
      δ⁻¹ * ∑ i : Fin n, ∫ x in a i..a (i.1 + 1), (g (gridPoint n i) - g x) := by
    have hpt_sum : ∑ i : Fin n, g (gridPoint n i) =
        ∑ i : Fin n, (n : ℝ) * ∫ _ in a i..a (i.1 + 1), g (gridPoint n i) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [intervalIntegral.integral_const, smul_eq_mul, hlen i, ← mul_assoc,
          mul_inv_cancel₀ hn_pos.ne', one_mul]
    have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, g (gridPoint n i) =
        ∑ i : Fin n, ∫ _ in a i..a (i.1 + 1), g (gridPoint n i) := by
      rw [hpt_sum, ← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have h2 : (∑ i : Fin n, ∫ _ in a i..a (i.1 + 1), g (gridPoint n i)) -
          (∑ i : Fin n, ∫ x in a i..a (i.1 + 1), g x) =
        ∑ i : Fin n, ∫ x in a i..a (i.1 + 1), (g (gridPoint n i) - g x) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦
        (intervalIntegral.integral_sub intervalIntegrable_const
          (hg_cont.intervalIntegrable _ _)).symm
    have h3 : ((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, ψ ((gridPoint n i - b) / δ) =
        δ⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, g (gridPoint n i)) := by
      rw [mul_inv, mul_comm (n : ℝ)⁻¹ δ⁻¹, mul_assoc]
    rw [h3, hint_eq, ← mul_sub, hsum_adj, h1, h2]
  let S := Finset.univ.filter fun i : Fin n ↦
    b - δ / 2 < ((i : ℕ) + 1 : ℝ) / n ∧ (i : ℝ) / n < b + δ / 2
  have ha_le : ∀ i : Fin n, a i ≤ a (i.1 + 1) := fun i ↦
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) hn_pos.le
  have hzero_off : ∀ i : Fin n, i ∉ S →
      ∫ x in a i..a (i.1 + 1), (g (gridPoint n i) - g x) = 0 := fun i hi ↦ by
    have hnot : ¬ (b - δ / 2 < ((i : ℕ) + 1 : ℝ) / n ∧ (i : ℝ) / n < b + δ / 2) :=
      fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun x hx ↦ ?_)
    rw [uIoc_of_le (ha_le i)] at hx
    rcases not_and_or.mp hnot with h1 | h2
    · have ha_le_b : a (i.1 + 1) ≤ b - δ / 2 := by
        simpa only [a, Nat.cast_add, Nat.cast_one] using not_lt.mp h1
      have hy_le : gridPoint n i ≤ b - δ / 2 := by rw [gridPoint_apply]; exact not_lt.mp h1
      rw [hg_supp _ (fun h ↦ h.1.not_ge hy_le), hg_supp _ (fun h ↦ h.1.not_ge (hx.2.trans ha_le_b)),
        sub_self]
    · have hy_ge : b + δ / 2 ≤ gridPoint n i := by
        rw [gridPoint_apply]; exact (not_lt.mp h2).trans
          (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
      rw [hg_supp _ (fun h ↦ h.2.not_ge hy_ge),
        hg_supp _ (fun h ↦ h.2.not_ge ((not_lt.mp h2).trans hx.1.le)), sub_self]
  have hterm_le : ∀ i : Fin n,
      |∫ x in a i..a (i.1 + 1), (g (gridPoint n i) - g x)| ≤ M_ψ / ((n : ℝ) ^ 2 * δ) := fun i ↦ by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x ↦ g (gridPoint n i) - g x) (a := a i) (b := a (i.1 + 1))
      (C := M_ψ / ((n : ℝ) * δ)) fun x hx ↦ by
        rw [uIoc_of_le (ha_le i)] at hx; rw [Real.norm_eq_abs]
        have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := g)
          (fun z _ ↦ hg_diff z) (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hg_deriv z)
          (Set.mem_univ x) (Set.mem_univ (gridPoint n i))
        rw [Real.norm_eq_abs] at hmv
        have hdist : |gridPoint n i - x| ≤ (n : ℝ)⁻¹ := by
          rw [show gridPoint n i = a (i.1 + 1) by simp [a, gridPoint_apply],
            abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1, hlen i]
        calc |g (gridPoint n i) - g x| ≤ (M_ψ / δ) * |gridPoint n i - x| := hmv
          _ ≤ (M_ψ / δ) * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hdist (div_nonneg hM_nn hδ.le)
          _ = M_ψ / ((n : ℝ) * δ) := by field_simp [hn_pos.ne', hδ.ne']
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ha_le i)), hlen i] at hnorm
    exact hnorm.trans_eq (by field_simp [hn_pos.ne', hδ.ne'])
  rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
  calc δ⁻¹ * |∑ i : Fin n, ∫ x in a i..a (i.1 + 1), (g (gridPoint n i) - g x)|
      = δ⁻¹ * |∑ i ∈ S, ∫ x in a i..a (i.1 + 1), (g (gridPoint n i) - g x)| := by
          congr 2; exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ hzero_off i hi).symm
    _ ≤ δ⁻¹ * ∑ i ∈ S, |∫ x in a i..a (i.1 + 1), (g (gridPoint n i) - g x)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hδ.le)
    _ ≤ δ⁻¹ * ∑ _ ∈ S, (M_ψ / ((n : ℝ) ^ 2 * δ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i) (inv_nonneg.mpr hδ.le)
    _ = δ⁻¹ * ((S.card : ℝ) * (M_ψ / ((n : ℝ) ^ 2 * δ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ δ⁻¹ * ((3 * ((n : ℝ) * δ)) * (M_ψ / ((n : ℝ) ^ 2 * δ))) := by
          gcongr; exact card_filter_overlap_le hn hδ hnδ
    _ = M_ψ * (3 / ((n : ℝ) * δ)) := by field_simp [hn_pos.ne', hδ.ne']
/-- `C^1` derivative bound for `φ ^ r` (`r : ℕ`) when `IsBasicFunction β L' φ`. -/
theorem abs_deriv_pow_le_of_isBasicFunction {β L' : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (r : ℕ) (u : ℝ) :
    |deriv (fun x ↦ φ x ^ r) u| ≤ (r : ℝ) * bumpSup φ ^ (r - 1) * bumpDerivSup φ := by
  have hd : HasDerivAt (fun x ↦ φ x ^ r) ((r : ℝ) * φ u ^ (r - 1) * deriv φ u) u :=
    (hφ.1.differentiable (by simp) u).hasDerivAt.pow r
  rw [hd.deriv, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg r), abs_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (abs_le_bumpSup hφ u) (r - 1)) (Nat.cast_nonneg r))
    (abs_deriv_le_bumpDerivSup hφ u) (abs_nonneg _)
    (mul_nonneg (Nat.cast_nonneg r) (pow_nonneg (bumpSup_pos hφ).le _))
/-- Riemann-sum approximation error specialized to `ψ = (φ ·) ^ r` for `1 ≤ r` and basic function
`φ`. -/
theorem riemannSum_basicFunction_pow_error {n r : ℕ} {β L' δ b : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hr : 1 ≤ r) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hb0 : 0 ≤ b - δ / 2) (hb1 : b + δ / 2 ≤ 1) (hnδ : 1 ≤ (n : ℝ) * δ) :
    |((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, φ ((gridPoint n i - b) / δ) ^ r - ∫ u : ℝ, φ u ^ r| ≤
      ((r : ℝ) * bumpSup φ ^ (r - 1) * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) :=
  riemannSum_rescaled_support_error ((hφ.1.pow r).of_le (by simp))
    (fun u hu ↦ by rw [hφ.2.1 u hu, zero_pow (by omega)])
    (abs_deriv_pow_le_of_isBasicFunction hφ r) hn hδ hb0 hb1 hnδ
/-- Grid-bump specialization of `riemannSum_basicFunction_pow_error` for `b = bumpCenter δ j`
when `(j : ℝ) * δ + δ ≤ 1`. -/
theorem riemannSum_rescaledBump_pow_error {n j r : ℕ} {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hr : 1 ≤ r) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hj : (j : ℝ) * δ + δ ≤ 1) (hnδ : 1 ≤ (n : ℝ) * δ) :
    |((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, φ ((gridPoint n i - bumpCenter δ j) / δ) ^ r -
        ∫ u : ℝ, φ u ^ r| ≤
      ((r : ℝ) * bumpSup φ ^ (r - 1) * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) :=
  riemannSum_basicFunction_pow_error hφ hr hn hδ
    (by rw [bumpCenter_apply]; nlinarith [Nat.cast_nonneg (α := ℝ) j, hδ])
    (by rw [bumpCenter_apply]; linarith) hnδ
end RiemannSum

/-! ### 5. Intended-Domain Non-Vacuity Witnesses (`β = 3/2`, `h_low = 1/4`, `L = 1`) -/
section Witnesses
/-- Non-vacuity witness: `basicBump (3 / 2) 1` is a basic function for `Σ(3 / 2, 1 / 2)`. -/
theorem isBasicFunction_basicBump_witness :
    IsBasicFunction (3 / 2) (1 / 2) (basicBump (3 / 2) 1) :=
  isBasicFunction_basicBump (by norm_num)
/-- Concrete non-vacuity witness at `β = 3 / 2`, `h_low = 1 / 4`, `L = 1`: exhibits `m = 8`,
`M = 2`, `δ > 0`, and `ω : Fin 3 → (Fin 8 → ZMod 2)` whose perturbed hypotheses belong to
`boundedHolderClass (1 / 4) (3 / 2) 1` and have strictly positive `L^2` and core-average
separations. -/
theorem hypercube_nonvacuity_witness :
    ∃ (m M : ℕ) (δ : ℝ) (ω : Fin (M + 1) → (Fin m → ZMod 2)),
      2 ≤ M ∧ 0 < δ ∧ (m : ℝ) * δ ≤ 1 ∧
      (∀ j : Fin (M + 1), hypercubePerturbedFn m (3 / 2) δ (basicBump (3 / 2) 1) (ω j) ∈
        boundedHolderClass (1 / 4) (3 / 2) 1) ∧
      (∀ j k : Fin (M + 1), j ≠ k → 0 < dist
        (l2BumpProjection m (3 / 2) δ (basicBump (3 / 2) 1)
          (hypercubePerturbedFn m (3 / 2) δ (basicBump (3 / 2) 1) (ω j)))
        (l2BumpProjection m (3 / 2) δ (basicBump (3 / 2) 1)
          (hypercubePerturbedFn m (3 / 2) δ (basicBump (3 / 2) 1) (ω k)))) ∧
      (∀ r : Fin m, singleBumpHypothesis (3 / 2) δ (basicBump (3 / 2) 1) r ∈
        boundedHolderClass (1 / 4) (3 / 2) 1) ∧
      (∀ j k : Fin (m + 1), j ≠ k →
        let ν : Fin (m + 1) → ℝ → ℝ := Fin.cons (fun _ ↦ 1)
          (fun r ↦ singleBumpHypothesis (3 / 2) δ (basicBump (3 / 2) 1) r)
        0 < dist (coreAvgVec m δ (ν j)) (coreAvgVec m δ (ν k))) := by
  let φ : ℝ → ℝ := basicBump (3 / 2) 1
  have hφ : IsBasicFunction (3 / 2) (1 / 2) φ := isBasicFunction_basicBump_witness
  have hsup_pos : 0 < bumpSup φ := bumpSup_pos hφ
  set δ : ℝ := min (1 / 8 : ℝ) ((3 / (4 * bumpSup φ)) ^ (2 / 3 : ℝ))
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos (by norm_num) (by positivity)) _)
  have h8δ : ((8 : ℕ) : ℝ) * δ ≤ 1 := by
    have hle : δ ≤ 1 / 8 := min_le_left _ _; norm_num; linarith
  have hδ_rpow : δ ^ (3 / 2 : ℝ) * bumpSup φ ≤ 1 - (1 / 4 : ℝ) := by
    have hp : δ ^ (3 / 2 : ℝ) ≤ ((3 / (4 * bumpSup φ)) ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by norm_num)
    rw [← Real.rpow_mul (div_pos (by norm_num) (by positivity)).le,
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one] at hp
    calc δ ^ (3 / 2 : ℝ) * bumpSup φ ≤ (3 / (4 * bumpSup φ)) * bumpSup φ :=
          mul_le_mul_of_nonneg_right hp hsup_pos.le
      _ = 1 - (1 / 4 : ℝ) := by field_simp [hsup_pos.ne']; ring
  let ω : Fin 3 → (Fin 8 → ZMod 2) := ![0, Pi.single 0 1, Pi.single 1 1]
  have hnorm_single : ∀ i : Fin 8, (8 : ℝ) / 16 ≤
      (hammingNorm (Pi.single i (1 : ZMod 2) : Fin 8 → ZMod 2) : ℝ) := fun i ↦ by
    have h1 : 1 ≤ hammingNorm (Pi.single i (1 : ZMod 2) : Fin 8 → ZMod 2) :=
      hammingNorm_pos_iff.mpr fun h0 ↦ by have hi := congrFun h0 i; simp at hi
    linarith [show (1 : ℝ) ≤ (hammingNorm (Pi.single i (1 : ZMod 2) : Fin 8 → ZMod 2) : ℝ) from
      by exact_mod_cast h1]
  have hnorm : ∀ j : Fin 3, j ≠ 0 → (8 : ℝ) / 16 ≤ (hammingNorm (ω j) : ℝ) := fun j hj ↦ by
    fin_cases j <;> [exact absurd rfl hj; exact hnorm_single 0; exact hnorm_single 1]
  have hdist : ∀ j k : Fin 3, j ≠ 0 → k ≠ 0 → j ≠ k →
      (8 : ℝ) / 16 ≤ (hammingDist (ω j) (ω k) : ℝ) := fun j k hj hk hjk ↦ by
    have hne : (Pi.single (0 : Fin 8) (1 : ZMod 2) : Fin 8 → ZMod 2) ≠ Pi.single 1 1 := by
      intro h; have h0 := congrFun h 0; simp at h0
    have hd12 : (8 : ℝ) / 16 ≤ (hammingDist (ω 1) (ω 2) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (hammingDist (ω 1) (ω 2) : ℝ) := by exact_mod_cast hammingDist_pos.mpr hne
      linarith
    have hd21 : (8 : ℝ) / 16 ≤ (hammingDist (ω 2) (ω 1) : ℝ) := by rwa [hammingDist_comm]
    fin_cases j <;> fin_cases k <;> try contradiction
    · exact hd12
    · exact hd21
  refine ⟨8, 2, δ, ω, le_rfl, hδ_pos, h8δ,
    fun j ↦ hypercubePerturbedFn_mem_boundedHolderClass (by simpa using hφ) (by norm_num) hδ_pos
      hδ_rpow (ω j),
    fun j k hjk ↦ ?_,
    fun r ↦ singleBumpHypothesis_mem_boundedHolderClass (by simpa using hφ) (by norm_num) hδ_pos
      hδ_rpow r,
    fun j k hjk ↦ ?_⟩
  · have hsep := dist_sq_l2BumpProjection_hypercube_ge hφ hδ_pos h8δ rfl hnorm hdist hjk
    have hlhs : 0 < ((8 : ℕ) : ℝ) / 16 * δ ^ (2 * (3 / 2 : ℝ) + 1) * bumpL2NormSq φ :=
      mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hδ_pos _)) (bumpL2NormSq_pos hφ)
    exact lt_of_le_of_ne dist_nonneg (sq_pos_iff.mp (hlhs.trans_le hsep)).symm
  · dsimp only
    exact (mul_pos (mul_pos zero_lt_two (bumpCoreIntegral_pos hφ))
      (Real.rpow_pos_of_pos hδ_pos _)).trans_le (dist_coreAvgVec_singleBump_ge hφ hδ_pos
      (ν := Fin.cons (fun _ ↦ 1) (fun r ↦ singleBumpHypothesis (3 / 2) δ φ r))
      rfl (fun r ↦ by simp [Fin.cons_succ]) hjk)
end Witnesses

end Papers.arxiv_2409_16585

end
