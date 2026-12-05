module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Padilla, Robert G. C. Smith,
   "Smoothed asymptotics: from number theory to QFT", arXiv:2401.10981 (v1),
   https://arxiv.org/abs/2401.10981. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Core Definitions for Smoothed Asymptotics and Eta Regularisation

This module defines the half-line Schwartz regulator predicates, Mellin moments $C_z[\eta]$,
enhanced regulators of order $z$ and $[r, s]$, and the logarithmic finite-part functional
$\gamma[\eta]$ used throughout `Papers.arxiv-2401.10981`, together with their integrability,
closure, rescaling, and `SchwartzMap ℝ ℝ` bridge lemmas.

## Main declarations

- `IsHalfLineSchwartz`, `IsRegulator`: smooth functions on $\mathbb{R}$ whose restrictions to
  $[0, \infty)$ have rapid decay of all derivatives, and normalized regulators with $\eta(0) = 1$.
- `isHalfLineSchwartz_of_schwartzMap`, `IsHalfLineSchwartz.exists_schwartzMap`: canonical two-way
  bridges with Mathlib's `SchwartzMap ℝ ℝ`.
- `mellinMoment`, `IsEnhancedOrder`, `IsEnhancedRange`: the Mellin moment
  $C_z[\eta] = \int_0^\infty x^z \eta(x)\,dx$ and enhanced regulator conditions.
- `gammaFinitePart`, `gammaFinitePart_scale`, `mellinMoment_scale`: the finite-part functional
  $\gamma[\eta] = -\int_0^\infty \eta'(x)\ln x\,dx$ and its scaling relations under
  $\eta_\lambda(x) = \eta(\lambda x)$.

## Source correspondence

- `QFT1PRDv1revised.tex` (`arXiv:2401.10981v1`):
  Section 2.2 (`\label{SectTaosmoothasymptotics}`, lines 237–324) and
  Section 3.1.1 (`\label{sec:ilis}`, equation `\eqref{gammanint}` and lines 490–495).

## Formalization Notes

None in the definitions themselves; Section 2.2 notes that regulators defined on $[0, \infty)$
with rapid decay agree on $[0, \infty)$ with restrictions of global Schwartz functions.
-/

public section

namespace Papers.arxiv_2401_10981

open MeasureTheory Filter Set Real Asymptotics
open scoped Topology ContDiff SchwartzMap

/-- A smooth function `η : ℝ → ℝ` has half-line Schwartz decay if every derivative decays faster
than every polynomial on `[0, ∞)`. -/
def IsHalfLineSchwartz (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ η ∧ ∀ k n : ℕ, ∃ C : ℝ, ∀ x ≥ 0, x ^ k * |iteratedDeriv n η x| ≤ C

theorem isHalfLineSchwartz_def (η : ℝ → ℝ) :
    IsHalfLineSchwartz η ↔
      ContDiff ℝ ∞ η ∧ ∀ k n : ℕ, ∃ C : ℝ, ∀ x ≥ 0, x ^ k * |iteratedDeriv n η x| ≤ C :=
  Iff.rfl

/-- A regulator is a half-line Schwartz function normalized by `η 0 = 1`. -/
def IsRegulator (η : ℝ → ℝ) : Prop :=
  IsHalfLineSchwartz η ∧ η 0 = 1

@[simp]
theorem isRegulator_iff (η : ℝ → ℝ) :
    IsRegulator η ↔ IsHalfLineSchwartz η ∧ η 0 = 1 :=
  Iff.rfl

/-- The `z`-th Mellin moment $C_z[\eta] = \int_0^\infty x^z \eta(x)\,dx$ of a regulator on the
positive real half-line. -/
@[expose] noncomputable def mellinMoment (z : ℕ) (η : ℝ → ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), x ^ z * η x

theorem mellinMoment_def (z : ℕ) (η : ℝ → ℝ) :
    mellinMoment z η = ∫ x in Ioi (0 : ℝ), x ^ z * η x :=
  rfl

/-- A regulator `η` is enhanced of order `z` when its `z`-th Mellin moment vanishes. -/
def IsEnhancedOrder (z : ℕ) (η : ℝ → ℝ) : Prop :=
  IsRegulator η ∧ mellinMoment z η = 0

@[simp]
theorem isEnhancedOrder_iff (z : ℕ) (η : ℝ → ℝ) :
    IsEnhancedOrder z η ↔ IsRegulator η ∧ mellinMoment z η = 0 :=
  Iff.rfl

/-- A regulator `η` is enhanced of order `[r, s]` when its Mellin moments vanish for all
`z ∈ [r, s]`. -/
def IsEnhancedRange (r s : ℕ) (η : ℝ → ℝ) : Prop :=
  IsRegulator η ∧ ∀ z ∈ Finset.Icc r s, mellinMoment z η = 0

@[simp]
theorem isEnhancedRange_iff (r s : ℕ) (η : ℝ → ℝ) :
    IsEnhancedRange r s η ↔ IsRegulator η ∧ ∀ z ∈ Finset.Icc r s, mellinMoment z η = 0 :=
  Iff.rfl

/-- The logarithmic finite-part functional $\gamma[\eta] = -\int_0^\infty \eta'(x)\ln x\,dx$. -/
@[expose] noncomputable def gammaFinitePart (η : ℝ → ℝ) : ℝ :=
  -∫ x in Ioi (0 : ℝ), deriv η x * Real.log x

theorem gammaFinitePart_def (η : ℝ → ℝ) :
    gammaFinitePart η = -∫ x in Ioi (0 : ℝ), deriv η x * Real.log x :=
  rfl

namespace IsHalfLineSchwartz

theorem contDiff {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (n : ℕ∞) :
    ContDiff ℝ n η :=
  hη.1.of_le (mod_cast le_top)

theorem contDiff_infty {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    ContDiff ℝ ∞ η :=
  hη.1

@[fun_prop]
theorem continuous {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) : Continuous η :=
  (hη.contDiff 0).continuous

@[fun_prop]
theorem differentiable {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) : Differentiable ℝ η :=
  (hη.contDiff 1).differentiable one_ne_zero

theorem decay {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ≥ 0, x ^ k * |iteratedDeriv n η x| ≤ C := by
  rcases hη.2 k n with ⟨C, hC⟩
  exact ⟨max C 1, by positivity, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩

theorem decay_val {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ≥ 0, x ^ k * |η x| ≤ C := by
  simpa using hη.decay k 0

theorem decay_deriv {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ≥ 0, x ^ k * |deriv η x| ≤ C := by
  simpa using hη.decay k 1

theorem tendsto_pow_mul_iteratedDeriv_atTop {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (k n : ℕ) :
    Tendsto (fun x ↦ x ^ k * iteratedDeriv n η x) atTop (𝓝 0) := by
  rcases hη.decay (k + 1) n with ⟨C, _, hbd⟩
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun x : ℝ ↦ C / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 ≤ x := by linarith
  have h1 := hbd x hx0
  rw [pow_succ', mul_assoc] at h1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
  have hxp : 0 < x := by linarith
  rw [le_div_iff₀ hxp, mul_comm (x ^ k * |iteratedDeriv n η x|) x, ← mul_assoc]
  linarith [h1]

theorem tendsto_iteratedDeriv_atTop {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (n : ℕ) :
    Tendsto (iteratedDeriv n η) atTop (𝓝 0) := by
  simpa using hη.tendsto_pow_mul_iteratedDeriv_atTop 0 n

theorem tendsto_atTop {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    Tendsto η atTop (𝓝 0) := by
  simpa using hη.tendsto_iteratedDeriv_atTop 0

theorem tendsto_deriv_atTop {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    Tendsto (deriv η) atTop (𝓝 0) := by
  simpa using hη.tendsto_iteratedDeriv_atTop 1

theorem integrableOn_pow_mul_iteratedDeriv {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η)
    (k n : ℕ) :
    IntegrableOn (fun x ↦ x ^ k * iteratedDeriv n η x) (Ioi (0 : ℝ)) := by
  rcases hη.decay (k + 2) n with ⟨C₂, _, hbd₂⟩
  have hcont : Continuous (fun x ↦ x ^ k * iteratedDeriv n η x) :=
    (continuous_pow k).mul ((hη.contDiff (n + 1)).continuous_iteratedDeriv n (by simp))
  have hIoc : IntegrableOn (fun x ↦ x ^ k * iteratedDeriv n η x) (Ioc (0 : ℝ) 1) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun x ↦ x ^ k * iteratedDeriv n η x) (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ C₂ * x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul C₂
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 ≤ x := by linarith
    have h2 := hbd₂ x hx0
    rw [pow_add, mul_assoc] at h2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 k)]
    have hxsq : (0 : ℝ) < x ^ 2 := by positivity
    rw [Real.rpow_neg hx0, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ hxsq]
    linarith [mul_comm (x ^ k * |iteratedDeriv n η x|) (x ^ 2)]
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact hIoc.union hIoi

theorem integrableOn_pow_mul {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (k : ℕ) :
    IntegrableOn (fun x ↦ x ^ k * η x) (Ioi (0 : ℝ)) := by
  simpa using hη.integrableOn_pow_mul_iteratedDeriv k 0

theorem integrableOn_Ioi {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    IntegrableOn η (Ioi (0 : ℝ)) := by
  simpa using hη.integrableOn_pow_mul 0

theorem integrableOn_deriv_mul_log {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    IntegrableOn (fun x ↦ deriv η x * Real.log x) (Ioi (0 : ℝ)) := by
  rcases hη.decay 0 1 with ⟨C₀, _, hbd₀⟩
  rcases hη.decay 3 1 with ⟨C₃, _, hbd₃⟩
  have hcont : ContinuousOn (fun x ↦ deriv η x * Real.log x) (Ioi (0 : ℝ)) :=
    ((hη.contDiff 2).continuous_deriv (by norm_num)).continuousOn.mul
      (continuousOn_log.mono fun x hx ↦ ne_of_gt hx)
  have hIoc : IntegrableOn (fun x ↦ deriv η x * Real.log x) (Ioc (0 : ℝ) 1) := by
    have hlog_int : IntegrableOn Real.log (Ioc (0 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log'
    have hdom : IntegrableOn (fun x : ℝ ↦ C₀ * (-Real.log x)) (Ioc (0 : ℝ) 1) :=
      hlog_int.neg.const_mul C₀
    refine hdom.mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hlog : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
    have hd : |deriv η x| ≤ C₀ := by simpa using hbd₀ x hx.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hlog]
    exact mul_le_mul_of_nonneg_right hd (by linarith)
  have hIoi : IntegrableOn (fun x ↦ deriv η x * Real.log x) (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ C₃ * x ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul C₃
    refine hdom.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : (1 : ℝ) < x := hx
    have hx0 : 0 ≤ x := by linarith
    have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hlog_le : Real.log x ≤ x := Real.log_le_self hx0
    have h3 : x ^ 3 * |deriv η x| ≤ C₃ := by simpa using hbd₃ x hx0
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlog_nonneg, Real.rpow_neg hx0, Real.rpow_two,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      |deriv η x| * Real.log x * x ^ 2 ≤ |deriv η x| * x * x ^ 2 := by gcongr
      _ = x ^ 3 * |deriv η x| := by ring
      _ ≤ C₃ := h3
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hIoc.union hIoi

theorem add {η₁ η₂ : ℝ → ℝ} (h₁ : IsHalfLineSchwartz η₁) (h₂ : IsHalfLineSchwartz η₂) :
    IsHalfLineSchwartz (η₁ + η₂) := by
  refine ⟨h₁.1.add h₂.1, fun k n ↦ ?_⟩
  rcases h₁.decay k n with ⟨C₁, _, hbd₁⟩
  rcases h₂.decay k n with ⟨C₂, _, hbd₂⟩
  refine ⟨C₁ + C₂, fun x hx ↦ ?_⟩
  have heq : iteratedDeriv n (η₁ + η₂) = iteratedDeriv n η₁ + iteratedDeriv n η₂ := by
    funext y
    exact iteratedDeriv_add ((h₁.contDiff n).contDiffAt) ((h₂.contDiff n).contDiffAt)
  rw [heq, Pi.add_apply]
  calc
    x ^ k * |iteratedDeriv n η₁ x + iteratedDeriv n η₂ x|
        ≤ x ^ k * (|iteratedDeriv n η₁ x| + |iteratedDeriv n η₂ x|) := by
          gcongr; exact abs_add_le _ _
    _ = x ^ k * |iteratedDeriv n η₁ x| + x ^ k * |iteratedDeriv n η₂ x| := by ring
    _ ≤ C₁ + C₂ := add_le_add (hbd₁ x hx) (hbd₂ x hx)

theorem smul {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (c : ℝ) :
    IsHalfLineSchwartz (fun x ↦ c * η x) := by
  refine ⟨contDiff_const.mul hη.1, fun k n ↦ ?_⟩
  rcases hη.decay k n with ⟨C, _, hbd⟩
  refine ⟨|c| * C, fun x hx ↦ ?_⟩
  have heq : iteratedDeriv n (fun x ↦ c * η x) x = c * iteratedDeriv n η x := by
    simp
  rw [heq, abs_mul]
  calc
    x ^ k * (|c| * |iteratedDeriv n η x|) = |c| * (x ^ k * |iteratedDeriv n η x|) := by ring
    _ ≤ |c| * C := mul_le_mul_of_nonneg_left (hbd x hx) (abs_nonneg c)

theorem neg {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    IsHalfLineSchwartz (-η) := by
  convert hη.smul (-1) using 1
  ext x
  simp

theorem sub {η₁ η₂ : ℝ → ℝ} (h₁ : IsHalfLineSchwartz η₁) (h₂ : IsHalfLineSchwartz η₂) :
    IsHalfLineSchwartz (η₁ - η₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem scale {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) {c : ℝ} (hc : 0 < c) :
    IsHalfLineSchwartz (fun x ↦ η (c * x)) := by
  refine ⟨hη.1.comp (contDiff_const.mul contDiff_id), fun k n ↦ ?_⟩
  rcases hη.decay k n with ⟨C, _, hbd⟩
  refine ⟨|c| ^ n / c ^ k * C, fun x hx ↦ ?_⟩
  have hcomp : iteratedDeriv n (fun y ↦ η (c * y)) x = c ^ n * iteratedDeriv n η (c * x) :=
    congrFun (iteratedDeriv_comp_const_mul (hη.contDiff n) c) x
  rw [hcomp, abs_mul, abs_pow]
  have hcx : 0 ≤ c * x := mul_nonneg hc.le hx
  have hc_pos : 0 < c ^ k := pow_pos hc k
  calc
    x ^ k * (|c| ^ n * |iteratedDeriv n η (c * x)|)
        = (|c| ^ n / c ^ k) * ((c * x) ^ k * |iteratedDeriv n η (c * x)|) := by
          rw [mul_pow]; field_simp
    _ ≤ (|c| ^ n / c ^ k) * C := mul_le_mul_of_nonneg_left (hbd (c * x) hcx) (by positivity)

private lemma contDiff_iteratedDeriv_infty {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m η) := by
  induction m with
  | zero => simpa using hη
  | succ m ih =>
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2

private lemma iteratedDeriv_add_eq {η : ℝ → ℝ} (n m : ℕ) :
    iteratedDeriv n (iteratedDeriv m η) = iteratedDeriv (n + m) η := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ, Nat.add_right_comm]

theorem iteratedDeriv_halfLineSchwartz {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (m : ℕ) :
    IsHalfLineSchwartz (iteratedDeriv m η) := by
  refine ⟨contDiff_iteratedDeriv_infty hη.1 m, fun k n ↦ ?_⟩
  rcases hη.decay k (n + m) with ⟨C, _, hbd⟩
  refine ⟨C, fun x hx ↦ ?_⟩
  rw [iteratedDeriv_add_eq]
  exact hbd x hx

theorem exists_schwartzMap {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    ∃ ψ : 𝓢(ℝ, ℝ), Set.EqOn η ψ (Ici (0 : ℝ)) := by
  let cut : ℝ → ℝ := fun x ↦ Real.smoothTransition (x + 1)
  have hcut_cd : ContDiff ℝ ∞ cut :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hcut_zero : ∀ x < -1, cut x = 0 := fun x hx ↦
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hcut_one : ∀ x ≥ 0, cut x = 1 := fun x hx ↦
    Real.smoothTransition.one_of_one_le (by linarith)
  let g : ℝ → ℝ := fun x ↦ cut x * η x
  have hg_cd : ContDiff ℝ ∞ g := hcut_cd.mul hη.1
  have hg_eq_zero : ∀ x < -1, g x = 0 := fun x hx ↦ by
    simp [g, hcut_zero x hx]
  have hg_eq_η : ∀ x ≥ 0, g x = η x := fun x hx ↦ by
    simp [g, hcut_one x hx]
  have hdecay : ∀ k n : ℕ, ∃ C : ℝ, ∀ x : ℝ, ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖ ≤ C := by
    intro k n
    rcases hη.decay k n with ⟨C₁, hC₁_pos, hbd₁⟩
    have hcd_n : ContDiff ℝ n g := hg_cd.of_le (mod_cast le_top)
    have hcont : Continuous (fun x : ℝ ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n g x‖) :=
      (continuous_norm.pow k).mul (hcd_n.continuous_iteratedFDeriv'.norm)
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 0)) hcont.continuousOn
    refine ⟨max C₁ (‖x₀‖ ^ k * ‖iteratedFDeriv ℝ n g x₀‖), fun x ↦ ?_⟩
    by_cases hx_neg : x < -1
    · have heqOn : EqOn g 0 (Iio (-1)) := fun y hy ↦ hg_eq_zero y hy
      have hderiv : iteratedFDeriv ℝ n g x = 0 := by
        have hw : iteratedFDerivWithin ℝ n g (Iio (-1)) x =
            iteratedFDerivWithin ℝ n (0 : ℝ → ℝ) (Iio (-1)) x :=
          iteratedFDerivWithin_congr heqOn hx_neg n
        rw [iteratedFDerivWithin_of_isOpen n isOpen_Iio hx_neg,
          iteratedFDerivWithin_of_isOpen n isOpen_Iio hx_neg] at hw
        simpa using hw
      rw [hderiv, norm_zero, mul_zero]
      exact le_max_of_le_left hC₁_pos.le
    · push Not at hx_neg
      by_cases hx_le0 : x ≤ 0
      · exact (hx₀ ⟨hx_neg, hx_le0⟩).trans (le_max_right _ _)
      · push Not at hx_le0
        have heqOn : EqOn g η (Ioi 0) := fun y hy ↦ hg_eq_η y hy.le
        have hderiv : iteratedFDeriv ℝ n g x = iteratedFDeriv ℝ n η x := by
          have hw : iteratedFDerivWithin ℝ n g (Ioi 0) x =
              iteratedFDerivWithin ℝ n η (Ioi 0) x :=
            iteratedFDerivWithin_congr heqOn hx_le0 n
          rwa [iteratedFDerivWithin_of_isOpen n isOpen_Ioi hx_le0,
            iteratedFDerivWithin_of_isOpen n isOpen_Ioi hx_le0] at hw
        rw [hderiv, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hx_le0.le]
        exact (hbd₁ x hx_le0.le).trans (le_max_left _ _)
  exact ⟨⟨g, hg_cd, hdecay⟩, fun x hx ↦ (hg_eq_η x hx).symm⟩

theorem of_eqOn_schwartzMap {η : ℝ → ℝ} (hcd : ContDiff ℝ ∞ η) (ψ : 𝓢(ℝ, ℝ))
    (heq : Set.EqOn η ψ (Ici (0 : ℝ))) : IsHalfLineSchwartz η := by
  refine ⟨hcd, fun k n ↦ ?_⟩
  rcases ψ.decay k n with ⟨C, _, hbd⟩
  refine ⟨C, fun x hx ↦ ?_⟩
  have hcd_n : ContDiffAt ℝ n η x := (hcd.of_le (mod_cast le_top)).contDiffAt
  have hderiv : iteratedDerivWithin n η (Ici 0) x = iteratedDerivWithin n ψ (Ici 0) x :=
    iteratedDerivWithin_congr heq hx
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd_n hx,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) (ψ.contDiffAt _) hx] at hderiv
  rw [hderiv]
  have h1 := hbd x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hx] at h1
  exact h1

theorem comp_pow_succ {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (z : ℕ) :
    IsHalfLineSchwartz (fun x ↦ η (x ^ (z + 1))) := by
  obtain ⟨ψ, hψ⟩ := hη.exists_schwartzMap
  let p : ℝ → ℝ := fun x ↦ x ^ (z + 1)
  have hp_tg : p.HasTemperateGrowth := Function.HasTemperateGrowth.id'.pow (z + 1)
  have hp_up : ∃ (k : ℕ) (C : ℝ), ∀ x : ℝ, ‖x‖ ≤ C * (1 + ‖p x‖) ^ k := by
    refine ⟨1, 1, fun x ↦ ?_⟩
    simp only [p, pow_one, one_mul, Real.norm_eq_abs, abs_pow]
    by_cases hx : |x| ≤ 1
    · linarith [pow_nonneg (abs_nonneg x) (z + 1)]
    · push Not at hx
      have hpow : |x| ≤ |x| ^ (z + 1) := le_self_pow₀ hx.le (Nat.succ_ne_zero z)
      linarith
  let ψcomp : 𝓢(ℝ, ℝ) := SchwartzMap.compCLM ℝ hp_tg hp_up ψ
  refine of_eqOn_schwartzMap (hη.1.comp (contDiff_id.pow (z + 1))) ψcomp (fun x hx ↦ ?_)
  have hx_nonneg : (0 : ℝ) ≤ x := hx
  have hpx_mem : p x ∈ Ici (0 : ℝ) := pow_nonneg hx_nonneg (z + 1)
  simpa [ψcomp, p, SchwartzMap.compCLM_apply] using hψ hpx_mem

theorem mul_pow {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (p : ℕ) :
    IsHalfLineSchwartz (fun x ↦ x ^ p * η x) := by
  obtain ⟨ψ, hψ⟩ := hη.exists_schwartzMap
  have hp_tg : (fun x : ℝ ↦ x ^ p).HasTemperateGrowth :=
    Function.HasTemperateGrowth.id'.pow p
  let ψmul : 𝓢(ℝ, ℝ) := SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x ^ p) ψ
  refine of_eqOn_schwartzMap ((contDiff_id.pow p).mul hη.1) ψmul (fun x hx ↦ ?_)
  simpa [ψmul, SchwartzMap.smulLeftCLM_apply_apply hp_tg, smul_eq_mul] using
    congrArg (x ^ p * ·) (hψ hx)

end IsHalfLineSchwartz

theorem isHalfLineSchwartz_of_schwartzMap (f : 𝓢(ℝ, ℝ)) :
    IsHalfLineSchwartz f :=
  IsHalfLineSchwartz.of_eqOn_schwartzMap (f.smooth _) f (fun _ _ ↦ rfl)

theorem isRegulator_of_schwartzMap (f : 𝓢(ℝ, ℝ)) (hf0 : f 0 = 1) :
    IsRegulator f :=
  ⟨IsHalfLineSchwartz.of_eqOn_schwartzMap (f.smooth _) f (fun _ _ ↦ rfl), hf0⟩

namespace IsRegulator

theorem scale {η : ℝ → ℝ} (hη : IsRegulator η) {c : ℝ} (hc : 0 < c) :
    IsRegulator (fun x ↦ η (c * x)) :=
  ⟨hη.1.scale hc, by simpa using hη.2⟩

theorem isHalfLineSchwartz {η : ℝ → ℝ} (hη : IsRegulator η) :
    IsHalfLineSchwartz η :=
  hη.1

theorem eval_zero {η : ℝ → ℝ} (hη : IsRegulator η) : η 0 = 1 :=
  hη.2

end IsRegulator

section MellinAndGamma

theorem mellinMoment_add (z : ℕ) {η₁ η₂ : ℝ → ℝ}
    (h₁ : IsHalfLineSchwartz η₁) (h₂ : IsHalfLineSchwartz η₂) :
    mellinMoment z (η₁ + η₂) = mellinMoment z η₁ + mellinMoment z η₂ := by
  simp only [mellinMoment_def, Pi.add_apply, mul_add]
  exact integral_add (h₁.integrableOn_pow_mul z) (h₂.integrableOn_pow_mul z)

theorem mellinMoment_sub (z : ℕ) {η₁ η₂ : ℝ → ℝ}
    (h₁ : IsHalfLineSchwartz η₁) (h₂ : IsHalfLineSchwartz η₂) :
    mellinMoment z (η₁ - η₂) = mellinMoment z η₁ - mellinMoment z η₂ := by
  simp only [mellinMoment_def, Pi.sub_apply, mul_sub]
  exact integral_sub (h₁.integrableOn_pow_mul z) (h₂.integrableOn_pow_mul z)

theorem mellinMoment_const_mul (z : ℕ) (c : ℝ) (η : ℝ → ℝ) :
    mellinMoment z (fun x ↦ c * η x) = c * mellinMoment z η := by
  simp only [mellinMoment_def]
  calc
    ∫ x in Ioi (0 : ℝ), x ^ z * (c * η x)
        = ∫ x in Ioi (0 : ℝ), c * (x ^ z * η x) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    _ = c * ∫ x in Ioi (0 : ℝ), x ^ z * η x := integral_const_mul _ _

/-- Rescaling identity for Mellin moments: $C_z[\eta_\lambda] = \lambda^{-(z+1)} C_z[\eta]$
for $\eta_\lambda(x) = \eta(\lambda x)$ and $\lambda > 0$. -/
theorem mellinMoment_scale (z : ℕ) (η : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    mellinMoment z (fun x ↦ η (c * x)) = c ^ (-(z + 1 : ℤ)) * mellinMoment z η := by
  rw [mellinMoment_def, mellinMoment_def]
  have hc0 : c ≠ 0 := hc.ne'
  have h1 : (∫ x in Ioi (0 : ℝ), x ^ z * η (c * x)) =
      c⁻¹ ^ z * ∫ x in Ioi (0 : ℝ), (c * x) ^ z * η (c * x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [mul_pow, inv_pow]
    simp [← mul_assoc, hc0]
  rw [h1, integral_comp_mul_left_Ioi (fun y ↦ y ^ z * η y) 0 hc, mul_zero, smul_eq_mul]
  have hpow : c⁻¹ ^ z * c⁻¹ = c ^ (-(z + 1 : ℤ)) := by
    rw [← pow_succ, inv_pow, ← zpow_natCast, ← zpow_neg]
    norm_cast
  calc
    c⁻¹ ^ z * (c⁻¹ * ∫ y in Ioi (0 : ℝ), y ^ z * η y)
        = (c⁻¹ ^ z * c⁻¹) * ∫ y in Ioi (0 : ℝ), y ^ z * η y := by ring
    _ = c ^ (-(z + 1 : ℤ)) * ∫ y in Ioi (0 : ℝ), y ^ z * η y := by rw [hpow]

theorem mellinMoment_scale' (z : ℕ) (η : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    mellinMoment z (fun x ↦ η (c * x)) = mellinMoment z η / c ^ (z + 1) := by
  rw [mellinMoment_scale z η hc, ← Nat.cast_add_one, zpow_neg, zpow_natCast, inv_mul_eq_div]

theorem mellin_ofReal_eq_mellinMoment (z : ℕ) (η : ℝ → ℝ) :
    mellin (fun x : ℝ ↦ (η x : ℂ)) (z + 1 : ℂ) = (mellinMoment z η : ℂ) := by
  rw [mellin, mellinMoment_def]
  have heq : (fun t : ℝ ↦ (t : ℂ) ^ ((z + 1 : ℂ) - 1) • (η t : ℂ)) =
      fun t : ℝ ↦ ((t ^ z * η t : ℝ) : ℂ) := by
    funext t
    rw [add_sub_cancel_right, smul_eq_mul, Complex.cpow_natCast, Complex.ofReal_mul,
      Complex.ofReal_pow]
  rw [heq]
  exact integral_ofReal

theorem hasMellin_ofReal (z : ℕ) {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    HasMellin (fun x : ℝ ↦ (η x : ℂ)) (z + 1 : ℂ) (mellinMoment z η : ℂ) := by
  refine ⟨?_, mellin_ofReal_eq_mellinMoment z η⟩
  rw [MellinConvergent]
  have heq : (fun t : ℝ ↦ (t : ℂ) ^ ((z + 1 : ℂ) - 1) • (η t : ℂ)) =
      fun t : ℝ ↦ ((t ^ z * η t : ℝ) : ℂ) := by
    funext t
    rw [add_sub_cancel_right, smul_eq_mul, Complex.cpow_natCast, Complex.ofReal_mul,
      Complex.ofReal_pow]
  rw [heq]
  exact (hη.integrableOn_pow_mul z).ofReal

theorem gammaFinitePart_add {η₁ η₂ : ℝ → ℝ}
    (h₁ : IsHalfLineSchwartz η₁) (h₂ : IsHalfLineSchwartz η₂) :
    gammaFinitePart (η₁ + η₂) = gammaFinitePart η₁ + gammaFinitePart η₂ := by
  simp only [gammaFinitePart_def]
  have hderiv : deriv (η₁ + η₂) = fun x ↦ deriv η₁ x + deriv η₂ x := by
    funext x
    exact deriv_add h₁.differentiable.differentiableAt h₂.differentiable.differentiableAt
  rw [hderiv]
  simp only [add_mul]
  rw [integral_add h₁.integrableOn_deriv_mul_log h₂.integrableOn_deriv_mul_log]
  ring

theorem gammaFinitePart_sub {η₁ η₂ : ℝ → ℝ}
    (h₁ : IsHalfLineSchwartz η₁) (h₂ : IsHalfLineSchwartz η₂) :
    gammaFinitePart (η₁ - η₂) = gammaFinitePart η₁ - gammaFinitePart η₂ := by
  simp only [gammaFinitePart_def]
  have hderiv : deriv (η₁ - η₂) = fun x ↦ deriv η₁ x - deriv η₂ x := by
    funext x
    exact deriv_sub h₁.differentiable.differentiableAt h₂.differentiable.differentiableAt
  rw [hderiv]
  simp only [sub_mul]
  rw [integral_sub h₁.integrableOn_deriv_mul_log h₂.integrableOn_deriv_mul_log]
  ring

theorem gammaFinitePart_const_mul {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) (c : ℝ) :
    gammaFinitePart (fun x ↦ c * η x) = c * gammaFinitePart η := by
  simp only [gammaFinitePart_def]
  have hderiv : deriv (fun x ↦ c * η x) = fun x ↦ c * deriv η x := by
    funext x
    exact deriv_const_mul c hη.differentiable.differentiableAt
  rw [hderiv]
  have : (∫ x in Ioi (0 : ℝ), c * deriv η x * Real.log x) =
      c * ∫ x in Ioi (0 : ℝ), deriv η x * Real.log x := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [this, neg_mul_eq_mul_neg]

private lemma integral_deriv_Ioi_eq_neg_eval_zero {η : ℝ → ℝ} (hη : IsHalfLineSchwartz η) :
    ∫ x in Ioi (0 : ℝ), deriv η x = -η 0 := by
  have hint : IntegrableOn (deriv η) (Ioi (0 : ℝ)) := by
    simpa using hη.integrableOn_pow_mul_iteratedDeriv 0 1
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (a := (0 : ℝ)) (f := η) (f' := deriv η) (m := 0)
    hη.continuous.continuousWithinAt
    (fun x _ ↦ hη.differentiable.differentiableAt.hasDerivAt)
    hint hη.tendsto_atTop
  linarith

/-- Rescaling identity for the logarithmic finite-part functional:
$\gamma[\eta_\lambda] = \gamma[\eta] - \ln\lambda$ for $\eta_\lambda(x) = \eta(\lambda x)$,
$\lambda > 0$, and any regulator $\eta$. -/
theorem gammaFinitePart_scale {η : ℝ → ℝ} (hη : IsRegulator η) {c : ℝ} (hc : 0 < c) :
    gammaFinitePart (fun x ↦ η (c * x)) = gammaFinitePart η - Real.log c := by
  rw [gammaFinitePart_def, gammaFinitePart_def]
  have hderiv : deriv (fun x ↦ η (c * x)) = fun x ↦ c * deriv η (c * x) := by
    funext x
    have hc_deriv : HasDerivAt (fun y ↦ c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hcomp := (hη.1.differentiable.differentiableAt.hasDerivAt.comp x hc_deriv).deriv
    change deriv (fun y ↦ η (c * y)) x = c * deriv η (c * x)
    simpa [Function.comp_def, mul_comm] using hcomp
  rw [hderiv]
  have hsub : (∫ x in Ioi (0 : ℝ), c * deriv η (c * x) * Real.log x) =
      ∫ y in Ioi (0 : ℝ), deriv η y * (Real.log y - Real.log c) := by
    have hcongr : (∫ x in Ioi (0 : ℝ), c * deriv η (c * x) * Real.log x) =
        ∫ x in Ioi (0 : ℝ), c * (deriv η (c * x) * (Real.log (c * x) - Real.log c)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      rw [Real.log_mul hc.ne' hx0.ne']
      ring
    rw [hcongr, integral_const_mul,
      integral_comp_mul_left_Ioi (fun y ↦ deriv η y * (Real.log y - Real.log c)) 0 hc,
      mul_zero, smul_eq_mul]
    field_simp [hc.ne']
  rw [hsub]
  have hint_deriv : IntegrableOn (deriv η) (Ioi (0 : ℝ)) := by
    simpa using hη.1.integrableOn_pow_mul_iteratedDeriv 0 1
  have hsplit : (∫ y in Ioi (0 : ℝ), deriv η y * (Real.log y - Real.log c)) =
      (∫ y in Ioi (0 : ℝ), deriv η y * Real.log y) -
        Real.log c * ∫ y in Ioi (0 : ℝ), deriv η y := by
    calc
      ∫ y in Ioi (0 : ℝ), deriv η y * (Real.log y - Real.log c)
          = ∫ y in Ioi (0 : ℝ), (deriv η y * Real.log y - Real.log c * deriv η y) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
      _ = (∫ y in Ioi (0 : ℝ), deriv η y * Real.log y) -
            ∫ y in Ioi (0 : ℝ), Real.log c * deriv η y :=
          integral_sub hη.1.integrableOn_deriv_mul_log (hint_deriv.const_mul _)
      _ = (∫ y in Ioi (0 : ℝ), deriv η y * Real.log y) -
            Real.log c * ∫ y in Ioi (0 : ℝ), deriv η y := by
          rw [integral_const_mul]
  rw [hsplit, integral_deriv_Ioi_eq_neg_eval_zero hη.1, hη.2]
  ring

end MellinAndGamma

end Papers.arxiv_2401_10981
