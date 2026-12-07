module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.DiscreteMonotonicity
public import Papers.arxiv_2403_02785.Monotonicity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Smooth Spatial Test Cutoffs and Sampled Relaxed-Control Convergence

This module provides the smooth $C^2$ spatial cutoff and spline approximation infrastructure plus
uniform optimal-control convergence on compact sets needed for Section 7.2 of `arXiv:2403.02785v2`
under standard Lean axioms:

1. **Smooth quintic cutoff & $C^2$ spline approximation**: `smoothSpatialCutoff`,
   `cutoffSmoothTestValue`, `cutoffSmoothTestValue_spec`, and `exists_contDiff_two_approx_on_box`.
2. **Sampled relaxed controls & uniform feedback convergence**:
   `exists_sampled_isRelaxedControlSelection`, `uniform_c2_step_expansion`,
   `tendsto_slMinimizer_to_feedback`, and `tendsto_relaxedControl_to_feedback`.
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory

/-! ### Section 1: Smooth Quintic Cutoff Extension and $C^2$ Spline Approximation -/

private noncomputable def quinticPoly0 (r : ℝ) : ℝ := 1 - 10 * r ^ 3 + 15 * r ^ 4 - 6 * r ^ 5
private noncomputable def quinticPoly1 (r : ℝ) : ℝ := -30 * r ^ 2 + 60 * r ^ 3 - 30 * r ^ 4
private noncomputable def quinticPoly2 (r : ℝ) : ℝ := -60 * r + 180 * r ^ 2 - 120 * r ^ 3
private noncomputable def quinticStep (r : ℝ) : ℝ :=
  if r ≤ 0 then 1 else if r < 1 then quinticPoly0 r else 0
private noncomputable def quinticStep1 (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r < 1 then quinticPoly1 r else 0
private noncomputable def quinticStep2 (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else if r < 1 then quinticPoly2 r else 0

private lemma hasDerivAt_quinticPoly0 (r : ℝ) : HasDerivAt quinticPoly0 (quinticPoly1 r) r := by
  have hd := (((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_pow 3 r).const_mul 10)).add
    ((hasDerivAt_pow 4 r).const_mul 15)).sub ((hasDerivAt_pow 5 r).const_mul 6)
  have heq : 0 - 10 * ((3 : ℝ) * r ^ (3 - 1)) + 15 * ((4 : ℝ) * r ^ (4 - 1)) -
      6 * ((5 : ℝ) * r ^ (5 - 1)) = quinticPoly1 r := by dsimp only [quinticPoly1]; ring
  simp only [Nat.cast_ofNat] at hd; rw [heq] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_quinticPoly1 (r : ℝ) : HasDerivAt quinticPoly1 (quinticPoly2 r) r := by
  have hd := (((hasDerivAt_pow 2 r).const_mul (-30)).add
    ((hasDerivAt_pow 3 r).const_mul 60)).sub ((hasDerivAt_pow 4 r).const_mul 30)
  have heq : -30 * ((2 : ℝ) * r ^ (2 - 1)) + 60 * ((3 : ℝ) * r ^ (3 - 1)) -
      30 * ((4 : ℝ) * r ^ (4 - 1)) = quinticPoly2 r := by dsimp only [quinticPoly2]; ring
  simp only [Nat.cast_ofNat] at hd; rw [heq] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_piecewise_unit {cL cR : ℝ} {P P' : ℝ → ℝ}
    (hP : ∀ r, HasDerivAt P (P' r) r) (hP0 : P 0 = cL) (hP1 : P 1 = cR)
    (hP'0 : P' 0 = 0) (hP'1 : P' 1 = 0) (r : ℝ) :
    HasDerivAt (fun y ↦ if y ≤ 0 then cL else if y < 1 then P y else cR)
      (if r ≤ 0 then 0 else if r < 1 then P' r else 0) r := by
  rcases lt_trichotomy r 0 with hr0 | rfl | hr_pos
  · simp only [hr0.le, ite_true]; refine (hasDerivAt_const r cL).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_id' continuous_const).mem_nhds hr0] with y (hy : y < 0)
    simp [hy.le]
  · simp only [le_refl, ite_true, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
      (by simpa [hP'0] using hP 0 : HasDerivAt P 0 0).isLittleO
    filter_upwards [(isOpen_lt continuous_id' continuous_const).mem_nhds zero_lt_one] with y hy
    simp only [one_mul, smul_zero, sub_zero, Real.norm_eq_abs, hP0]
    by_cases hy0 : y ≤ 0 <;> simp [hy0, (hy : y < 1)]
  · simp only [not_le.mpr hr_pos, ite_false]
    rcases lt_trichotomy r 1 with hr1 | rfl | hr_gt1
    · simp only [hr1, ite_true]; refine (hP r).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hr_pos, hr1⟩] with y hy; simp [not_le.mpr hy.1, hy.2]
    · simp only [show ¬ (1 : ℝ) ≤ 0 by norm_num, lt_irrefl, ite_false, hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
        (by simpa [hP'1] using hP 1 : HasDerivAt P 0 1).isLittleO
      filter_upwards [(isOpen_lt continuous_const continuous_id').mem_nhds zero_lt_one] with y hy
      simp only [one_mul, smul_zero, sub_zero, Real.norm_eq_abs, hP1, not_le.mpr (hy : 0 < y),
        ite_false]; split_ifs <;> simp
    · simp only [not_lt.mpr hr_gt1.le, ite_false]
      refine (hasDerivAt_const r cR).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_id').mem_nhds hr_gt1] with y hy
      simp [not_le.mpr (zero_lt_one.trans (hy : 1 < y)), not_lt.mpr (hy : 1 < y).le]

private lemma hasDerivAt_quinticStep (r : ℝ) : HasDerivAt quinticStep (quinticStep1 r) r :=
  hasDerivAt_piecewise_unit hasDerivAt_quinticPoly0 (by norm_num [quinticPoly0])
    (by norm_num [quinticPoly0]) (by norm_num [quinticPoly1]) (by norm_num [quinticPoly1]) r

private lemma hasDerivAt_quinticStep1 (r : ℝ) : HasDerivAt quinticStep1 (quinticStep2 r) r :=
  hasDerivAt_piecewise_unit hasDerivAt_quinticPoly1 (by norm_num [quinticPoly1])
    (by norm_num [quinticPoly1]) (by norm_num [quinticPoly2]) (by norm_num [quinticPoly2]) r

private lemma contDiff_two_quinticStep : ContDiff ℝ 2 quinticStep := by
  have hd1 : deriv quinticStep = quinticStep1 := funext fun r ↦ (hasDerivAt_quinticStep r).deriv
  have hd2 : deriv quinticStep1 = quinticStep2 := funext fun r ↦ (hasDerivAt_quinticStep1 r).deriv
  have hc2 : Continuous quinticStep2 := by
    have heq : quinticStep2 = fun r ↦ if r ≤ 0 then 0 else if r ≤ 1 then quinticPoly2 r else 0 := by
      ext r; dsimp only [quinticStep2]
      by_cases h0 : r ≤ 0; · simp [h0]
      by_cases h1 : r < 1; · simp [h0, h1, h1.le]
      by_cases h2 : r ≤ 1
      · have hr1 := le_antisymm h2 (not_lt.mp h1); subst hr1; norm_num [quinticPoly2]
      · simp [h0, h1, h2]
    rw [heq]; have hc_poly : Continuous quinticPoly2 := by unfold quinticPoly2; fun_prop
    refine Continuous.if_le continuous_const
      (Continuous.if_le hc_poly continuous_const continuous_id continuous_const
        fun r hr ↦ by subst hr; norm_num [quinticPoly2])
      continuous_id continuous_const fun r hr ↦ by subst hr; norm_num [quinticPoly2]
  have hc1_d1 : ContDiff ℝ 1 quinticStep1 :=
    contDiff_one_iff_deriv.mpr ⟨fun r ↦ (hasDerivAt_quinticStep1 r).differentiableAt, hd2 ▸ hc2⟩
  have hc1 : ContDiff ℝ 1 quinticStep := contDiff_one_iff_deriv.mpr
    ⟨fun r ↦ (hasDerivAt_quinticStep r).differentiableAt, hd1 ▸ hc1_d1.continuous⟩
  rw [show (2 : WithTop ℕ∞) = ((1 + 1 : ℕ) : WithTop ℕ∞) from rfl,
    contDiff_nat_succ_iff_contDiff_one_iteratedDeriv, iteratedDeriv_one, hd1]
  exact ⟨hc1, hc1_d1⟩

private lemma quinticStep_of_nonpos {r : ℝ} (hr : r ≤ 0) : quinticStep r = 1 := by
  simp [quinticStep, hr]

private lemma quinticStep_of_one_le {r : ℝ} (hr : 1 ≤ r) : quinticStep r = 0 := by
  simp [quinticStep, show ¬ r ≤ 0 by linarith, not_lt.mpr hr]

private lemma antitone_quinticStep : Antitone quinticStep := by
  refine antitone_of_deriv_nonpos (fun r ↦ (hasDerivAt_quinticStep r).differentiableAt) fun r ↦ ?_
  rw [(hasDerivAt_quinticStep r).deriv]; dsimp only [quinticStep1, quinticPoly1]
  split_ifs with h0 h1; · exact le_rfl
  · rw [show -30 * r ^ 2 + 60 * r ^ 3 - 30 * r ^ 4 = -30 * (r * (1 - r)) ^ 2 by ring]
    nlinarith [sq_nonneg (r * (1 - r))]
  · exact le_rfl

/-- Smooth compactly supported radial cutoff $\chi_B(x) = \sigma(x - B)\,\sigma(-x - B)$ of class
$C^2(\mathbb{R})$, equal to $1$ on $[-B, B]$ and $0$ outside $[-(B + 1), B + 1]$. -/
noncomputable def smoothSpatialCutoff (B x : ℝ) : ℝ := quinticStep (x - B) * quinticStep (-x - B)

/-- `smoothSpatialCutoff B` belongs to $C^2(\mathbb{R})$ for every `B : ℝ`. -/
theorem contDiff_two_smoothSpatialCutoff (B : ℝ) : ContDiff ℝ 2 (smoothSpatialCutoff B) :=
  (contDiff_two_quinticStep.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_two_quinticStep.comp (contDiff_id.neg.sub contDiff_const))

/-- On `[-B, B]`, `smoothSpatialCutoff B x = 1`. -/
theorem smoothSpatialCutoff_of_abs_le {B x : ℝ} (hx : |x| ≤ B) : smoothSpatialCutoff B x = 1 := by
  have hx' := abs_le.mp hx
  rw [smoothSpatialCutoff, quinticStep_of_nonpos (by linarith),
    quinticStep_of_nonpos (by linarith), mul_one]

/-- Outside `[-(B + 1), B + 1]`, `smoothSpatialCutoff B x = 0`. -/
theorem smoothSpatialCutoff_of_add_one_le_abs {B x : ℝ} (hx : B + 1 ≤ |x|) :
    smoothSpatialCutoff B x = 0 := by
  rw [smoothSpatialCutoff]; rcases le_abs.mp hx with hpos | hneg
  · rw [quinticStep_of_one_le (r := x - B) (by linarith), zero_mul]
  · rw [quinticStep_of_one_le (r := -x - B) (by linarith), mul_zero]

/-- Everywhere nonnegativity `0 ≤ smoothSpatialCutoff B x`. -/
theorem smoothSpatialCutoff_nonneg (B x : ℝ) : 0 ≤ smoothSpatialCutoff B x := by
  have hq : ∀ r : ℝ, 0 ≤ quinticStep r := fun r ↦ by
    rcases le_or_gt r 1 with hr | hr
    · exact (quinticStep_of_one_le le_rfl).symm.trans_le (antitone_quinticStep hr)
    · rw [quinticStep_of_one_le hr.le]
  exact mul_nonneg (hq _) (hq _)

/-- Integer-shift partition of unity on `[0, 1]` for `smoothSpatialCutoff 0`:
`smoothSpatialCutoff 0 (x - 1) + smoothSpatialCutoff 0 x = 1`. -/
theorem smoothSpatialCutoff_zero_add_sub_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    smoothSpatialCutoff 0 (x - 1) + smoothSpatialCutoff 0 x = 1 := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [zero_sub, smoothSpatialCutoff_of_add_one_le_abs (B := 0) (x := -1) (by norm_num),
      smoothSpatialCutoff_of_abs_le (B := 0) (x := 0) (by norm_num), zero_add]
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · rw [sub_self, smoothSpatialCutoff_of_abs_le (B := 0) (x := 0) (by norm_num),
      smoothSpatialCutoff_of_add_one_le_abs (B := 0) (x := 1) (by norm_num), add_zero]
  · simp only [smoothSpatialCutoff, sub_zero]
    rw [quinticStep_of_nonpos (by linarith : x - 1 ≤ 0), one_mul,
      quinticStep_of_nonpos (by linarith : -x ≤ 0), mul_one]
    simp only [quinticStep, show ¬ -(x - 1) ≤ 0 by linarith, show -(x - 1) < 1 by linarith,
      show ¬ x ≤ 0 by linarith, hx_lt1, ite_false, ite_true, quinticPoly0]
    ring

/-- Smooth spatial cutoff extension $\hat{u}(x, t) = \bar{u}(x) + \chi_B(x)(u_T(x, t) - \bar{u}(x))$
agreeing with `uT` on `[-B, B]` and with `uBar` outside `[-(B + 1), B + 1]`. -/
@[expose] noncomputable def cutoffSmoothTestValue (uBar : ℝ → ℝ) (B : ℝ) (uT : ℝ → ℝ → ℝ)
    (x t : ℝ) : ℝ :=
  uBar x + smoothSpatialCutoff B x * (uT x t - uBar x)

/-- Function-level unfolding of `cutoffSmoothTestValue`. -/
theorem cutoffSmoothTestValue_def (uBar : ℝ → ℝ) (B : ℝ) (uT : ℝ → ℝ → ℝ) :
    cutoffSmoothTestValue uBar B uT =
      fun x t ↦ uBar x + smoothSpatialCutoff B x * (uT x t - uBar x) := rfl

/-- Pointwise evaluation of `cutoffSmoothTestValue`. -/
@[simp, grind =] theorem cutoffSmoothTestValue_apply (uBar : ℝ → ℝ) (B : ℝ) (uT : ℝ → ℝ → ℝ)
    (x t : ℝ) : cutoffSmoothTestValue uBar B uT x t =
      uBar x + smoothSpatialCutoff B x * (uT x t - uBar x) := rfl

/-- A function vanishing identically for `|y| > R` has zero derivative for `|x| > R`. -/
theorem deriv_eq_zero_of_abs_gt {g : ℝ → ℝ} {R x : ℝ} (hg : ∀ y : ℝ, R < |y| → g y = 0)
    (hx : R < |x|) : deriv g x = 0 := by
  refine (Filter.EventuallyEq.deriv_eq ?_).trans (deriv_const x (0 : ℝ))
  filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
  exact hg y hy

private lemma hasFDerivAt_slice_x {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (x t : ℝ) : HasDerivAt (fun y ↦ f y t) (fderiv ℝ (Function.uncurry f) (x, t) (1, 0)) x := by
  change HasDerivAt (fun y ↦ Function.uncurry f (y, t)) _ x
  exact (hf.differentiable (by decide) (x, t)).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id' x).prodMk (hasDerivAt_const x t))

private lemma hasFDerivAt_slice_t {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (x t : ℝ) : HasDerivAt (fun s ↦ f x s) (fderiv ℝ (Function.uncurry f) (x, t) (0, 1)) t := by
  change HasDerivAt (fun s ↦ Function.uncurry f (x, s)) _ t
  exact (hf.differentiable (by decide) (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

/-- Spatial slice differentiability of a jointly $C^1$ spacetime function. -/
theorem hasDerivAt_slice_x {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (x t : ℝ) : HasDerivAt (fun y ↦ f y t) (deriv (fun y ↦ f y t) x) x := by
  have h := hasFDerivAt_slice_x hf x t; rwa [h.deriv]

/-- Temporal slice differentiability of a jointly $C^1$ spacetime function. -/
theorem hasDerivAt_slice_t {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (x t : ℝ) : HasDerivAt (fun s ↦ f x s) (deriv (fun s ↦ f x s) t) t := by
  have h := hasFDerivAt_slice_t hf x t; rwa [h.deriv]

/-- Joint continuity of the spatial derivative $\partial_x f$ of a $C^1$ spacetime function. -/
theorem partial_x_continuous_of_c1 {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry fun x t ↦ deriv (fun y ↦ f y t) x) := by
  rw [show (Function.uncurry fun x t ↦ deriv (fun y ↦ f y t) x) =
    fun z ↦ fderiv ℝ (Function.uncurry f) z (1, 0) from
    funext fun ⟨x, t⟩ ↦ (hasFDerivAt_slice_x hf x t).deriv]
  exact (hf.continuous_fderiv (by decide)).clm_apply continuous_const

/-- Joint $C^1$ regularity of $\partial_x w$ for any $C^2$ spacetime function `w`. -/
theorem partial_x_contDiff {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 2 (Function.uncurry w)) :
    ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (fun y ↦ w y t) x) := by
  rw [show (Function.uncurry fun x t ↦ deriv (fun y ↦ w y t) x) =
    fun z ↦ fderiv ℝ (Function.uncurry w) z (1, 0) from
    funext fun ⟨x, t⟩ ↦ (hasFDerivAt_slice_x (hw.of_le (by norm_cast)) x t).deriv]
  exact (hw.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

/-- Joint continuity of $\partial_{xx} w$ for any $C^2$ spacetime function `w`. -/
theorem partial_xx_continuous {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 2 (Function.uncurry w)) :
    Continuous (Function.uncurry fun x t ↦ iteratedDeriv 2 (fun y ↦ w y t) x) := by
  simpa [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] using
    partial_x_continuous_of_c1 (partial_x_contDiff hw)

/-- Joint $C^1$ regularity of $\partial_t w$ for any $C^2$ spacetime function `w`. -/
theorem partial_t_contDiff {w : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 2 (Function.uncurry w)) :
    ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (fun s ↦ w x s) t) := by
  rw [show (Function.uncurry fun x t ↦ deriv (fun s ↦ w x s) t) =
    fun z ↦ fderiv ℝ (Function.uncurry w) z (0, 1) from
    funext fun ⟨x, t⟩ ↦ (hasFDerivAt_slice_t (hw.of_le (by norm_cast)) x t).deriv]
  exact (hw.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

/-- Specification of `cutoffSmoothTestValue`: preserves `IsSmoothCompactTestTriple`, agrees with
`uT` on `[-B, B]`, leaves `continuousWeakPairing` unchanged against measures supported on
`[-(B - 1), B - 1] × [0, T]`, and yields uniform global bounds on $\partial_x \hat{u}$,
$\partial_{xx} \hat{u}$, and $\partial_t \hat{u}$ over $\mathbb{R} \times [0, T]$. -/
theorem cutoffSmoothTestValue_spec {mBar uBar : ℝ → ℝ} {T R_T C_uBar B : ℝ}
    {mT uT : ℝ → ℝ → ℝ} {ϖT : ℝ → ℝ} (hwT : IsSmoothCompactTestTriple mBar uBar T R_T mT uT ϖT)
    (huBar_c2 : ContDiff ℝ 2 uBar) (huBar_d1 : ∀ x : ℝ, |deriv uBar x| ≤ C_uBar)
    (huBar_d2 : ∀ x : ℝ, |iteratedDeriv 2 uBar x| ≤ C_uBar) (hB : R_T + 1 ≤ B) :
    let uHat := cutoffSmoothTestValue uBar B uT
    IsSmoothCompactTestTriple mBar uBar T R_T mT uHat ϖT ∧
    (∀ x : ℝ, |x| ≤ B → ∀ t : ℝ, uHat x t = uT x t) ∧
    (∀ (H : ℝ → ℝ → ℝ) (Q : ℝ → ℝ) (μ : Measure (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ),
      μ ((Set.Icc (-(B - 1)) (B - 1) ×ˢ Set.Icc 0 T)ᶜ) = 0 →
      continuousWeakPairing H Q T μ u ϖ mT uHat ϖT =
        continuousWeakPairing H Q T μ u ϖ mT uT ϖT) ∧
    (∃ M_glob ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |deriv (fun y ↦ uHat y t) x| ≤ M_glob ∧ |iteratedDeriv 2 (fun y ↦ uHat y t) x| ≤ M_glob ∧
      |deriv (fun s ↦ uHat x s) t| ≤ M_glob) := by
  intro uHat; have hC0 : 0 ≤ C_uBar := (abs_nonneg _).trans (huBar_d1 0)
  have huHat_c2 : ContDiff ℝ 2 (Function.uncurry uHat) :=
    (huBar_c2.comp contDiff_fst).add (((contDiff_two_smoothSpatialCutoff B).comp
      contDiff_fst).mul (hwT.2.2.2.1.sub (huBar_c2.comp contDiff_fst)))
  have huHat_on_B : ∀ x : ℝ, |x| ≤ B → ∀ t : ℝ, uHat x t = uT x t := fun x hx t ↦ by
    dsimp only [uHat]; rw [cutoffSmoothTestValue_apply, smoothSpatialCutoff_of_abs_le hx]; ring
  have huHat_out : ∀ x : ℝ, B + 1 ≤ |x| → ∀ t : ℝ, uHat x t = uBar x := fun x hx t ↦ by
    dsimp only [uHat]; rw [cutoffSmoothTestValue_apply, smoothSpatialCutoff_of_add_one_le_abs hx]
    ring
  have hwHat : IsSmoothCompactTestTriple mBar uBar T R_T mT uHat ϖT :=
    ⟨hwT.1, hwT.2.1, hwT.2.2.1, huHat_c2, hwT.2.2.2.2.1, hwT.2.2.2.2.2.1, fun x ↦ by
      dsimp only [uHat]; rw [cutoffSmoothTestValue_apply, hwT.2.2.2.2.2.2.1 x]; ring,
      hwT.2.2.2.2.2.2.2.1, hwT.2.2.2.2.2.2.2.2⟩
  have hux_lt : ∀ x : ℝ, |x| < B → ∀ t : ℝ,
      deriv (fun y ↦ uHat y t) x = deriv (fun y ↦ uT y t) x := fun x hx t ↦
    Filter.EventuallyEq.deriv_eq <| by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
      exact huHat_on_B y hy.le t
  have hhj_eq_lt : ∀ (H : ℝ → ℝ → ℝ) (x : ℝ), |x| < B → ∀ t : ℝ,
      continuousHJResidual H uHat ϖT x t = continuousHJResidual H uT ϖT x t := fun H x hx t ↦ by
    rw [continuousHJResidual_apply, continuousHJResidual_apply, hux_lt x hx t,
      funext (huHat_on_B x hx.le)]
  refine ⟨hwHat, huHat_on_B, fun H Q μ u ϖ hμ_supp ↦ ?_, ?_⟩
  · have hflux_eq : ∀ t y : ℝ, deriv (H y) (ϖT t + deriv (fun z ↦ uHat z t) y) * mT y t =
        deriv (H y) (ϖT t + deriv (fun z ↦ uT z t) y) * mT y t := fun t y ↦ by
      rcases lt_or_ge |y| B with hy | hy
      · rw [hux_lt y hy t]
      · rw [hwT.2.2.2.2.2.2.2.2 t y (by linarith), mul_zero, mul_zero]
    have hfp_eq : ∀ x t : ℝ,
        continuousFPResidual H mT uHat ϖT x t = continuousFPResidual H mT uT ϖT x t :=
      fun x t ↦ by rw [continuousFPResidual_apply, continuousFPResidual_apply, funext (hflux_eq t)]
    have hhj_m_eq : ∀ t x : ℝ, continuousHJResidual H uHat ϖT x t * mT x t =
        continuousHJResidual H uT ϖT x t * mT x t := fun t x ↦ by
      rcases lt_or_ge |x| B with hx | hx
      · rw [hhj_eq_lt H x hx t]
      · rw [hwT.2.2.2.2.2.2.2.2 t x (by linarith), mul_zero, mul_zero]
    have hfp_u_eq : ∀ t x : ℝ, continuousFPResidual H mT uHat ϖT x t * (uHat x t - u x t) =
        continuousFPResidual H mT uT ϖT x t * (uT x t - u x t) := fun t x ↦ by
      rw [hfp_eq x t]; rcases le_or_gt |x| R_T with hx | hx
      · rw [huHat_on_B x (by linarith) t]
      · rw [continuousFPResidual_apply, funext fun s ↦ hwT.2.2.2.2.2.2.2.2 s x hx, deriv_const,
          deriv_eq_zero_of_abs_gt (fun y hy ↦ by rw [hwT.2.2.2.2.2.2.2.2 t y hy, mul_zero]) hx,
          sub_self, zero_mul, zero_mul]
    have hμ_ae : ∀ᵐ z ∂μ,
        continuousHJResidual H uHat ϖT z.1 z.2 = continuousHJResidual H uT ϖT z.1 z.2 := by
      rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
      refine measure_mono_null (fun z hz ↦ ?_) hμ_supp; by_contra hmem
      exact hz (hhj_eq_lt H z.1 ((abs_le.mpr (not_not.mp hmem).1).trans_lt (by linarith)) z.2)
    rw [continuousWeakPairing_def, continuousWeakPairing_def, integral_congr_ae hμ_ae]
    simp_rw [hhj_m_eq, hfp_u_eq, continuousBalResidual_apply, funext (hflux_eq _)]
  · let K_loc : Set (ℝ × ℝ) := Set.Icc (-(B + 2)) (B + 2) ×ˢ Set.Icc 0 T
    have hKc : IsCompact K_loc := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M₁, hM₁⟩ :=
      hKc.exists_bound_of_continuousOn (partial_x_contDiff huHat_c2).continuous.continuousOn
    obtain ⟨M₂, hM₂⟩ :=
      hKc.exists_bound_of_continuousOn (partial_xx_continuous huHat_c2).continuousOn
    obtain ⟨M₃, hM₃⟩ :=
      hKc.exists_bound_of_continuousOn (partial_t_contDiff huHat_c2).continuous.continuousOn
    let M_glob : ℝ := max (max (max M₁ M₂) M₃) C_uBar
    refine ⟨M_glob, hC0.trans (le_max_right _ _), fun t ht x ↦ ?_⟩
    rcases le_or_gt |x| (B + 2) with hx | hx
    · have hm : (x, t) ∈ K_loc := ⟨abs_le.mp hx, ht⟩
      exact ⟨(by simpa [Real.norm_eq_abs] using hM₁ (x, t) hm : _ ≤ M₁).trans
          ((le_max_left M₁ M₂).trans ((le_max_left _ M₃).trans (le_max_left _ _))),
        (by simpa [Real.norm_eq_abs] using hM₂ (x, t) hm : _ ≤ M₂).trans
          ((le_max_right M₁ M₂).trans ((le_max_left _ M₃).trans (le_max_left _ _))),
        (by simpa [Real.norm_eq_abs] using hM₃ (x, t) hm : _ ≤ M₃).trans
          ((le_max_right _ M₃).trans (le_max_left _ _))⟩
    · have hx1 : B + 1 < |x| := by linarith
      have hd1 : ∀ y : ℝ, B + 1 < |y| → deriv (fun z ↦ uHat z t) y = deriv uBar y := fun y hy ↦
        Filter.EventuallyEq.deriv_eq <| by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
          exact huHat_out z hz.le t
      have hd2 : iteratedDeriv 2 (fun z ↦ uHat z t) x = iteratedDeriv 2 uBar x := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
          iteratedDeriv_succ, iteratedDeriv_one]
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx1] with y hy
        exact hd1 y hy
      rw [hd1 x hx1, hd2, funext (huHat_out x hx1.le), deriv_const t (uBar x), abs_zero]
      exact ⟨(huBar_d1 x).trans (le_max_right _ _), (huBar_d2 x).trans (le_max_right _ _),
        hC0.trans (le_max_right _ _)⟩

private noncomputable def quinticHat (z : ℝ) : ℝ := quinticStep (z - 1) - quinticStep z

private lemma contDiff_two_quinticHat : ContDiff ℝ 2 quinticHat :=
  (contDiff_two_quinticStep.comp (contDiff_id.sub contDiff_const)).sub contDiff_two_quinticStep

private lemma quinticHat_eq_zero_of_abs_ge {z : ℝ} (hz : 2 ≤ |z|) : quinticHat z = 0 := by
  unfold quinticHat; rcases le_abs.mp hz with hpos | hneg
  · rw [quinticStep_of_one_le (by linarith), quinticStep_of_one_le (by linarith), sub_self]
  · rw [quinticStep_of_nonpos (by linarith), quinticStep_of_nonpos (by linarith), sub_self]

private lemma sum_quinticHat_eq_one {P : ℕ} {z : ℝ} (hz_lo : -(P : ℝ) + 1 ≤ z)
    (hz_hi : z ≤ (P : ℝ) + 2) :
    ∑ k ∈ Finset.range (2 * P + 2), quinticHat (z - (-(P : ℤ) + (k : ℤ) : ℤ)) = 1 := by
  simp_rw [show ∀ k : ℕ, quinticHat (z - (-(P : ℤ) + (k : ℤ) : ℤ)) =
    quinticStep (z + (P : ℝ) - ((k + 1 : ℕ) : ℝ)) - quinticStep (z + (P : ℝ) - (k : ℝ)) from
    fun k ↦ by unfold quinticHat; push_cast; ring_nf]
  rw [Finset.sum_range_sub (fun k : ℕ ↦ quinticStep (z + (P : ℝ) - (k : ℝ))) (2 * P + 2)]
  push_cast; rw [quinticStep_of_nonpos (by linarith), quinticStep_of_one_le (by linarith), sub_zero]

/-- Smooth $C^2$ tensor-product quintic spline approximation on `[-B_x, B_x] × [0, T]` within `δ`
of any jointly continuous function `wLim`. -/
theorem exists_contDiff_two_approx_on_box {wLim : ℝ → ℝ → ℝ}
    (hw : Continuous (Function.uncurry wLim)) {B_x T δ : ℝ} (hδ : 0 < δ) :
    ∃ w_δ : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry w_δ) ∧
      ∀ x ∈ Set.Icc (-B_x) B_x, ∀ t ∈ Set.Icc 0 T, |w_δ x t - wLim x t| ≤ δ := by
  let K_big : Set (ℝ × ℝ) := Set.Icc (-(B_x + 2)) (B_x + 2) ×ˢ Set.Icc (-2) (T + 2)
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (s := K_big) hw.continuousOn) δ hδ
  let r : ℝ := min (η / 3) (1 / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le : 2 * r ≤ 1 := by linarith [min_le_right (η / 3) (1 / 2)]
  have hr_η : 2 * r < η := by linarith [min_le_left (η / 3) (1 / 2)]
  let P : ℕ := Nat.ceil ((max B_x T + 2) / r) + 2
  let node : ℕ → ℝ := fun k ↦ ((-(P : ℤ) + (k : ℤ) : ℤ) : ℝ) * r
  let φ : ℝ → ℕ → ℝ := fun z k ↦ quinticHat (z / r - (-(P : ℤ) + (k : ℤ) : ℤ))
  let S : Finset ℕ := Finset.range (2 * P + 2)
  let w_δ : ℝ → ℝ → ℝ := fun x t ↦ ∑ k₁ ∈ S, ∑ k₂ ∈ S, wLim (node k₁) (node k₂) * φ x k₁ * φ t k₂
  have hw_c2 : ContDiff ℝ 2 (Function.uncurry w_δ) :=
    ContDiff.sum fun _ _ ↦ ContDiff.sum fun _ _ ↦
      (contDiff_const.mul (contDiff_two_quinticHat.comp
        ((contDiff_fst.div_const r).sub contDiff_const))).mul
        (contDiff_two_quinticHat.comp ((contDiff_snd.div_const r).sub contDiff_const))
  refine ⟨w_δ, hw_c2, fun x hx t ht ↦ ?_⟩
  have hP_bd : (max B_x T + 2) / r ≤ (P : ℝ) - 2 := by
    have := Nat.le_ceil ((max B_x T + 2) / r); dsimp only [P]; push_cast; linarith
  have hx_lo : -(P : ℝ) + 1 ≤ x / r := by
    have h2 := div_le_div_of_nonneg_right
      (show -(max B_x T + 2) ≤ x by linarith [hx.1, le_max_left B_x T]) hr_pos.le
    rw [neg_div] at h2; linarith
  have hx_hi : x / r ≤ (P : ℝ) + 2 := (div_le_div_of_nonneg_right
    (show x ≤ max B_x T + 2 by linarith [hx.2, le_max_left B_x T]) hr_pos.le).trans (by linarith)
  have ht_lo : -(P : ℝ) + 1 ≤ t / r := by
    have hP0 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by dsimp [P]; omega : 2 ≤ P)
    linarith [div_nonneg ht.1 hr_pos.le]
  have ht_hi : t / r ≤ (P : ℝ) + 2 := (div_le_div_of_nonneg_right
    (show t ≤ max B_x T + 2 by linarith [ht.2, le_max_right B_x T]) hr_pos.le).trans (by linarith)
  have hsum_x : ∑ k ∈ S, φ x k = 1 := sum_quinticHat_eq_one hx_lo hx_hi
  have hsum_t : ∑ k ∈ S, φ t k = 1 := sum_quinticHat_eq_one ht_lo ht_hi
  have hdiff : w_δ x t - wLim x t =
      ∑ k₁ ∈ S, ∑ k₂ ∈ S, (wLim (node k₁) (node k₂) - wLim x t) * (φ x k₁ * φ t k₂) := by
    have h1 : wLim x t = ∑ k₁ ∈ S, ∑ k₂ ∈ S, wLim x t * φ x k₁ * φ t k₂ := by
      simp_rw [← Finset.mul_sum, hsum_t, mul_one, ← Finset.mul_sum, hsum_x, mul_one]
    dsimp only [w_δ]; conv_lhs => rhs; rw [h1]
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnode_dist : ∀ (z : ℝ) (k : ℕ), φ z k ≠ 0 → |z - node k| < 2 * r := fun z k hne ↦ by
    have hlt : |z / r - (-(P : ℤ) + (k : ℤ) : ℤ)| < 2 := by
      by_contra hge; exact hne (quinticHat_eq_zero_of_abs_ge (not_lt.mp hge))
    rw [show z - node k = (z / r - (-(P : ℤ) + (k : ℤ) : ℤ)) * r by
      dsimp [node]; field_simp [hr_pos.ne'], abs_mul, abs_of_pos hr_pos]
    exact mul_lt_mul_of_pos_right hlt hr_pos
  rw [hdiff]
  have hterm_le : ∀ k₁ ∈ S, ∀ k₂ ∈ S,
      |(wLim (node k₁) (node k₂) - wLim x t) * (φ x k₁ * φ t k₂)| ≤ δ * φ x k₁ * φ t k₂ := by
    intro k₁ _ k₂ _
    have hφ_nn : 0 ≤ φ x k₁ * φ t k₂ := mul_nonneg
      (sub_nonneg.mpr (antitone_quinticStep (by linarith)))
      (sub_nonneg.mpr (antitone_quinticStep (by linarith)))
    rcases eq_or_ne (φ x k₁ * φ t k₂) 0 with h0 | hne
    · rw [h0, mul_zero, abs_zero, mul_assoc, h0, mul_zero]
    · have hd₁ := hnode_dist x k₁ (left_ne_zero_of_mul hne)
      have hd₂ := hnode_dist t k₂ (right_ne_zero_of_mul hne)
      have hn_mem : (node k₁, node k₂) ∈ K_big := ⟨⟨by linarith [abs_lt.mp hd₁, hr_le, hx.1],
        by linarith [abs_lt.mp hd₁, hr_le, hx.2]⟩, ⟨by linarith [abs_lt.mp hd₂, hr_le, ht.1],
        by linarith [abs_lt.mp hd₂, hr_le, ht.2]⟩⟩
      have hdist : dist (node k₁, node k₂) (x, t) < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm (node k₁),
          abs_sub_comm (node k₂)]
        exact max_lt (hd₁.trans hr_η) (hd₂.trans hr_η)
      have hw_lt := hη (node k₁, node k₂) hn_mem (x, t)
        ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩ hdist
      rw [Real.dist_eq] at hw_lt; rw [abs_mul, abs_of_nonneg hφ_nn, mul_assoc]
      exact mul_le_mul_of_nonneg_right hw_lt.le hφ_nn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k₁ hk₁ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k₂ hk₂ ↦
      hterm_le k₁ hk₁ k₂ hk₂)).trans_eq ?_)
  simp_rw [← Finset.mul_sum, hsum_t, mul_one, ← Finset.mul_sum, hsum_x, mul_one]

/-! ### Section 2: Sampled Relaxed Controls and Uniform Feedback Convergence -/

/-- Any grid time `gridT h k` with `k ≤ N` lies in `[0, T]` when `N * h = T` and `0 < h`. -/
theorem gridT_mem_Icc {h T : ℝ} {N k : ℕ} (hh : 0 < h) (hNh : (N : ℝ) * h = T)
    (hk : k ≤ N) : gridT h k ∈ Set.Icc 0 T :=
  ⟨gridT_nonneg hh.le k, by
    rw [gridT_apply, ← hNh]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh.le⟩

/-- Spatial Lipschitz continuity at time `t ∈ [0, T]` from a uniform spatial derivative bound. -/
theorem slice_lip_of_deriv_bound {u : ℝ → ℝ → ℝ} {T M_ux : ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x₁ x₂ : ℝ) : |u x₁ t - u x₂ t| ≤ M_ux * |x₁ - x₂| := by
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := fun z ↦ u z t)
    (fun z _ ↦ (hasDerivAt_slice_x (hu.of_le (by norm_cast)) z t).differentiableAt)
    (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hu_dx t ht z) trivial trivial

/-- One-step temporal increment bound from a uniform temporal derivative bound on `ℝ × [0, T]`. -/
theorem slice_time_lip {f : ℝ → ℝ → ℝ} {T h M_ft : ℝ} {N k : ℕ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hh : 0 < h) (hNh : (N : ℝ) * h = T) (hk : k < N)
    (hft_bd : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun s ↦ f x s) t| ≤ M_ft) (x : ℝ) :
    |f x (gridT h (k + 1)) - f x (gridT h k)| ≤ M_ft * h := by
  set t₀ := gridT h k; set t₁ := gridT h (k + 1)
  have ht₀ := gridT_mem_Icc hh hNh hk.le
  have ht₁ := gridT_mem_Icc hh hNh (Nat.succ_le_of_lt hk)
  have ht_le : t₀ ≤ t₁ := by dsimp [t₀, t₁]; rw [gridT_succ]; linarith
  simpa [Real.norm_eq_abs, show t₁ - t₀ = h by dsimp [t₀, t₁]; rw [gridT_succ]; ring,
    abs_of_pos hh] using (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
      (f := fun s ↦ f x s) (fun s _ ↦ (hasDerivAt_slice_t hf x s).differentiableAt)
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hft_bd s ⟨ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩ x)
      ⟨le_rfl, ht_le⟩ ⟨ht_le, le_rfl⟩

/-- Joint $C^1$ regularity of the continuous velocity field $D_p H(x, \varpi(t) + u_x(x, t))$. -/
theorem flux_c1_and_cont {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ : ℝ} {u : ℝ → ℝ → ℝ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hϖ : ContDiff ℝ 1 ϖ)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (Function.uncurry fun x t ↦ deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x)) := by
  have heq : (Function.uncurry fun x t ↦ deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x)) =
      fun z : ℝ × ℝ ↦ -marginalCostInv l₀ (-(ϖ z.2 + deriv (fun y ↦ u y z.2) z.1)) := by
    ext ⟨x, t⟩; rw [Function.uncurry_apply_pair, hLeg.deriv_p]
  rw [heq]; exact (hLeg.1.contDiff_one_marginalCostInv.comp
    ((hϖ.comp contDiff_snd).add (partial_x_contDiff hu)).neg).neg

/-- Uniform feedback-control bound and discrete coercivity cutoff `R_α > 0` for sampled $C^2$
functions `u` with globally bounded spatial derivative on `[0, T]`. -/
theorem sampled_coercive_bound {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ T M_ux : ℝ}
    {u : ℝ → ℝ → ℝ} (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux) :
    ∃ R_α > 0, (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |-deriv (H x) (ϖ t + deriv (fun y ↦ u y t) x)| ≤ R_α) ∧
      ∀ {ρ h : ℝ} {N : ℕ}, 0 < ρ → 0 < h → (N : ℝ) * h = T → ∀ k < N, ∀ i : ℤ, ∀ α : ℝ,
        R_α < |α| → slObjective l₀ V ρ h (ϖ (gridT h k))
          (fun j ↦ u (gridX ρ j) (gridT h (k + 1))) i 0 <
            slObjective l₀ V ρ h (ϖ (gridT h k)) (fun j ↦ u (gridX ρ j) (gridT h (k + 1))) i α := by
  have hκ : 0 < κ := hLeg.1.2.1
  have hM_ux0 : 0 ≤ M_ux := (abs_nonneg _).trans (hu_dx 0 ⟨le_rfl, hT.le⟩ 0)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T)
    hϖ.continuous.continuousOn
  let C_ϖ : ℝ := max C₀ 0; have hC_ϖ0 : 0 ≤ C_ϖ := le_max_right _ _
  have hϖ_bd : ∀ t ∈ Set.Icc 0 T, |ϖ t| ≤ C_ϖ := fun t ht ↦
    (by simpa [Real.norm_eq_abs] using hC₀ t ht : |ϖ t| ≤ C₀).trans (le_max_left _ _)
  let Blin : ℝ := M_ux + |deriv l₀ 0| + C_ϖ
  let R_fb : ℝ := |marginalCostInv l₀ 0| + κ⁻¹ * (C_ϖ + M_ux)
  let R_α : ℝ := max ((2 * Blin + 2) / κ) R_fb
  have hR_pos : 0 < R_α := lt_of_lt_of_le (div_pos (by positivity) hκ) (le_max_left _ _)
  refine ⟨R_α, hR_pos, fun t ht x ↦ ?_, fun {ρ h N} hρ hh hNh k hk i α hα ↦ ?_⟩
  · rw [hLeg.deriv_p x _, neg_neg]
    have hlip := hLeg.1.lipschitzWith_marginalCostInv.dist_le_mul
      (-(ϖ t + deriv (fun y ↦ u y t) x)) 0
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hκ.le), Real.dist_eq, Real.dist_eq, sub_zero,
      abs_neg] at hlip
    have hp : |ϖ t + deriv (fun y ↦ u y t) x| ≤ C_ϖ + M_ux :=
      (abs_add_le _ _).trans (add_le_add (hϖ_bd t ht) (hu_dx t ht x))
    have htri := abs_sub_abs_le_abs_sub
      (marginalCostInv l₀ (-(ϖ t + deriv (fun y ↦ u y t) x))) (marginalCostInv l₀ 0)
    exact (show |marginalCostInv l₀ (-(ϖ t + deriv (fun y ↦ u y t) x))| ≤ R_fb by
      dsimp only [R_fb]; linarith [mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hκ.le)]).trans
      (le_max_right _ _)
  · have htk := gridT_mem_Icc hh hNh hk.le
    have htk1 := gridT_mem_Icc hh hNh (Nat.succ_le_of_lt hk)
    let uNext : ℤ → ℝ := fun j ↦ u (gridX ρ j) (gridT h (k + 1))
    have hp_diff := abs_p1Interp_sub_le_of_gridLipschitz hρ
      (fun i₁ i₂ ↦ slice_lip_of_deriv_bound hu hu_dx htk1 (gridX ρ i₁) (gridX ρ i₂))
      (charFoot ρ h i α) (gridX ρ i)
    rw [p1Interp_gridX hρ, charFoot_apply, add_sub_cancel_left, abs_mul, abs_of_pos hh] at hp_diff
    have hq := hLeg.1.quadratic_lower_bound α
    have hd0 : -(|deriv l₀ 0| * |α|) ≤ deriv l₀ 0 * α := by
      simpa only [abs_mul] using neg_abs_le (deriv l₀ 0 * α)
    have hw0 : -(C_ϖ * |α|) ≤ ϖ (gridT h k) * α := by
      have h1 : -(|ϖ (gridT h k)| * |α|) ≤ ϖ (gridT h k) * α := by
        simpa only [abs_mul] using neg_abs_le (ϖ (gridT h k) * α)
      nlinarith [hϖ_bd (gridT h k) htk, abs_nonneg α]
    have hl_lb : l₀ 0 + (κ / 2) * |α| ^ 2 - (|deriv l₀ 0| + C_ϖ) * |α| ≤
        l₀ α + ϖ (gridT h k) * α := by rw [sq_abs]; linarith
    have h2 : 2 * Blin + 2 < κ * |α| := by
      linarith [(div_lt_iff₀ hκ).mp (lt_of_le_of_lt (le_max_left _ _) hα)]
    have hpos_h : 0 < h * ((κ / 2) * |α| ^ 2 - Blin * |α|) :=
      mul_pos hh (by have := hR_pos.trans hα; nlinarith)
    have hp_lo := (abs_le.mp hp_diff).1
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hl_lb (V (gridX ρ i))) hh.le
    rw [slObjective_zero hρ, slObjective_apply, charFoot_apply]
    dsimp only [uNext, Blin] at hp_lo hpos_h ⊢; linarith

/-- Existence of canonical deterministic relaxed control selections with an `n`-independent
compact support bound `R_α` for grid samples of any $C^2$ function `u` with globally bounded
spatial derivative on `[0, T]`. -/
theorem exists_sampled_isRelaxedControlSelection {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux : ℝ} {u : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T) :
    ∃ R_α ≥ 0, ∀ n : ℕ,
      let uGrid := fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)
      let ϖGrid := fun k ↦ ϖ (gridT (h n) k)
      let αSel := fun k i ↦ slMinSelector l₀ V (ρ n) (h n) (ϖGrid k) (uGrid (k + 1)) i
      IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n) uGrid ϖGrid (diracControlSelection αSel) ∧
      ∀ k < N n, ∀ i : ℤ, |αSel k i| ≤ R_α := by
  obtain ⟨R_α, hR_pos, _, hcoerc⟩ := sampled_coercive_bound hLeg hu hϖ hT hu_dx
  refine ⟨R_α, hR_pos.le, fun n ↦ ?_⟩; intro uGrid ϖGrid αSel
  have hmin : ∀ k < N n, ∀ i : ℤ,
      αSel k i ∈ slMinimizerSet l₀ V (ρ n) (h n) (ϖGrid k) (uGrid (k + 1)) i := fun k hk i ↦
    (isLeast_slMinSelector_of_gridLipschitz hLeg.1 (hρ n) (hh n)
      (fun i₁ i₂ ↦ slice_lip_of_deriv_bound hu hu_dx
        (gridT_mem_Icc (hh n) (hNh n) (Nat.succ_le_of_lt hk)) _ _) i).1
  have hbd : ∀ k < N n, ∀ i : ℤ, |αSel k i| ≤ R_α := fun k hk i ↦ by
    by_contra hgt; linarith [mem_slMinimizerSet_iff.mp (hmin k hk i) 0,
      hcoerc (hρ n) (hh n) (hNh n) k hk i (αSel k i) (not_le.mp hgt)]
  exact ⟨isRelaxedControlSelection_dirac hR_pos.le hmin hbd fun _ _ i ↦
    isClosed_slMinimizerSet hLeg.1.continuous (hρ n) V (h n) _ _ i, hbd⟩

/-- Uniform $C^2$ discrete forward-time and interpolated-foot expansion on compact spatial sets
`|gridX (ρ n) i| ≤ K` and bounded controls `α ∈ [-R_b, R_b]`. -/
theorem uniform_c2_step_expansion {v : ℝ → ℝ → ℝ} {T K R_b : ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    (hv : ContDiff ℝ 2 (Function.uncurry v)) (hRb : 0 ≤ R_b)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ k < N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ K →
      (|(v (gridX (ρ n) i) (gridT (h n) (k + 1)) - v (gridX (ρ n) i) (gridT (h n) k)) / h n -
          deriv (fun s ↦ v (gridX (ρ n) i) s) (gridT (h n) k)| < ε) ∧
      ∀ α ∈ Set.Icc (-R_b) R_b,
        |(p1Interp (ρ n) (fun j ↦ v (gridX (ρ n) j) (gridT (h n) (k + 1)))
            (charFoot (ρ n) (h n) i α) - v (gridX (ρ n) i) (gridT (h n) (k + 1))) / h n -
          deriv (fun y ↦ v y (gridT (h n) k)) (gridX (ρ n) i) * α| < ε := by
  let R_box : ℝ := max K 0 + R_b + 3
  let K_box : Set (ℝ × ℝ) := Set.Icc (-R_box) R_box ×ˢ Set.Icc 0 T
  have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (partial_xx_continuous hv).continuousOn
  let M_xx : ℝ := max M₂ 0; have hM_xx0 : 0 ≤ M_xx := le_max_right _ _
  obtain ⟨δ_t, hδ_t, hmod_t⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (partial_t_contDiff hv).continuous.continuousOn)
    (ε / 2) (half_pos hε)
  obtain ⟨δ_x, hδ_x, hmod_x⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous (partial_x_contDiff hv).continuous.continuousOn)
    (ε / (2 * (R_b + 1))) (div_pos hε (by positivity))
  filter_upwards [(tendsto_order.mp hρ0).2 1 zero_lt_one,
    (tendsto_order.mp hh0).2 _ (lt_min zero_lt_one hδ_t),
    (tendsto_order.mp (by simpa using hh0.mul_const (R_b + 1))).2 δ_x hδ_x,
    (tendsto_order.mp (by simpa using hratio.const_mul ((1 / 4 : ℝ) * M_xx))).2 _ (half_pos hε)]
    with n hρ1 hh_lt hhx_lt hrat_lt k hk i hi_K
  have hh1 : h n < 1 := hh_lt.trans_le (min_le_left _ _)
  have hh_δt : h n < δ_t := hh_lt.trans_le (min_le_right _ _)
  set x₀ := gridX (ρ n) i; set t₀ := gridT (h n) k; set t₁ := gridT (h n) (k + 1)
  have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
  have ht₁ := gridT_mem_Icc (hh n) (hNh n) (Nat.succ_le_of_lt hk)
  have ht₁_eq : t₁ = t₀ + h n := gridT_succ (h n) k
  have hx₀_box : x₀ ∈ Set.Icc (-R_box) R_box := by
    dsimp only [R_box]; constructor <;> linarith [abs_le.mp hi_K, le_max_left K 0]
  refine ⟨?_, fun α hα ↦ ?_⟩
  · let g_t : ℝ → ℝ := fun s ↦ v x₀ s - deriv (fun r ↦ v x₀ r) t₀ * s
    have hg_diff : ∀ s ∈ Set.Icc t₀ t₁,
        HasDerivAt g_t (deriv (fun r ↦ v x₀ r) s - deriv (fun r ↦ v x₀ r) t₀) s := fun s _ ↦
      (hasDerivAt_slice_t (hv.of_le (by norm_cast)) x₀ s).sub
        (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul (deriv (fun r ↦ v x₀ r) t₀))
    have hg_bd : ∀ s ∈ Set.Icc t₀ t₁, ‖deriv g_t s‖ ≤ ε / 2 := fun s hs ↦ by
      rw [(hg_diff s hs).deriv, Real.norm_eq_abs]
      have hd : dist (x₀, s) (x₀, t₀) < δ_t := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _),
          abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2, ht₁_eq]
      have hlt := hmod_t (x₀, s) ⟨hx₀_box, ht₀.1.trans hs.1, hs.2.trans ht₁.2⟩ (x₀, t₀)
        ⟨hx₀_box, ht₀⟩ hd
      rw [Real.dist_eq] at hlt; exact hlt.le
    have hmvt := (convex_Icc t₀ t₁).norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hg_diff s hs).differentiableAt) hg_bd
      ⟨le_rfl, by linarith [hh n, ht₁_eq]⟩ ⟨by linarith [hh n, ht₁_eq], le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ht₁_eq, add_sub_cancel_left, abs_of_pos (hh n)] at hmvt
    have hgt_sub : (g_t (t₀ + h n) - g_t t₀) / h n =
        (v x₀ t₁ - v x₀ t₀) / h n - deriv (fun s ↦ v x₀ s) t₀ := by
      dsimp only [g_t]; rw [ht₁_eq]; field_simp [(hh n).ne']; ring
    have hdiv : |(v x₀ t₁ - v x₀ t₀) / h n - deriv (fun s ↦ v x₀ s) t₀| ≤ ε / 2 := by
      rw [← hgt_sub, abs_div, abs_of_pos (hh n)]; exact (div_le_iff₀ (hh n)).mpr hmvt
    linarith
  · set y₁ := charFoot (ρ n) (h n) i α
    have hy₁_sub : y₁ - x₀ = h n * α := by dsimp only [y₁, x₀]; rw [charFoot_apply]; ring
    have hy₁_dist : |y₁ - x₀| ≤ h n * R_b := by
      rw [hy₁_sub, abs_mul, abs_of_pos (hh n)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hα) (hh n).le
    have hf_c2 : ContDiff ℝ 2 (fun y ↦ v y t₁) := hv.comp (contDiff_id.prodMk contDiff_const)
    have hf1 : Differentiable ℝ (fun y ↦ v y t₁) :=
      fun y ↦ (hasDerivAt_slice_x (hv.of_le (by norm_cast)) y t₁).differentiableAt
    have hf2 : Differentiable ℝ (deriv fun y ↦ v y t₁) := by
      simpa [iteratedDeriv_one] using hf_c2.differentiable_iteratedDeriv 1 (by decide)
    have hcell_M : ∀ y ∈ Set.Icc (gridX (ρ n) ⌊y₁ / ρ n⌋) (gridX (ρ n) (⌊y₁ / ρ n⌋ + 1)),
        |deriv (deriv fun z ↦ v z t₁) y| ≤ M_xx := fun y hy ↦ by
      have hlo : y₁ - ρ n ≤ gridX (ρ n) ⌊y₁ / ρ n⌋ := by
        have := (div_lt_iff₀ (hρ n)).mp (Int.lt_floor_add_one (y₁ / ρ n))
        rw [gridX_apply]; linarith
      have hhi : gridX (ρ n) (⌊y₁ / ρ n⌋ + 1) ≤ y₁ + ρ n := by
        have := (le_div_iff₀ (hρ n)).mp (Int.floor_le (y₁ / ρ n))
        rw [gridX_apply, Int.cast_add, Int.cast_one]; linarith
      have hy_box : y ∈ Set.Icc (-R_box) R_box := by
        dsimp only [R_box]
        have hy₁_abs : |y₁| ≤ max K 0 + R_b := by
          have := abs_add_le x₀ (y₁ - x₀); rw [add_sub_cancel x₀ y₁] at this
          linarith [hi_K, le_max_left K 0, hy₁_dist, mul_le_of_le_one_left hRb hh1.le]
        constructor <;> linarith [abs_le.mp hy₁_abs, hy.1, hy.2, hlo, hhi, hρ1]
      rw [show deriv (deriv fun z ↦ v z t₁) y = iteratedDeriv 2 (fun z ↦ v z t₁) y by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
      have hb := hM₂ (y, t₁) ⟨hy_box, ht₁⟩; rw [Real.norm_eq_abs] at hb
      exact hb.trans (le_max_left _ _)
    have hp1_div :
        |(p1Interp (ρ n) (fun j ↦ v (gridX (ρ n) j) t₁) y₁ - v y₁ t₁) / h n| < ε / 2 := by
      rw [abs_div, abs_of_pos (hh n)]
      exact ((div_le_div_of_nonneg_right
        (abs_p1Interp_sub_le_c2_cell (hρ n) hM_xx0 hf1 hf2 y₁ hcell_M) (hh n).le).trans_eq
        (by ring)).trans_lt hrat_lt
    let g_x : ℝ → ℝ := fun z ↦ v z t₁ - deriv (fun y ↦ v y t₀) x₀ * z
    have hgx_diff : ∀ z, HasDerivAt g_x (deriv (fun y ↦ v y t₁) z - deriv (fun y ↦ v y t₀) x₀) z :=
      fun z ↦ (hasDerivAt_slice_x (hv.of_le (by norm_cast)) z t₁).sub
        (by simpa only [mul_one] using (hasDerivAt_id' z).const_mul (deriv (fun y ↦ v y t₀) x₀))
    have hgx_bd : ∀ z ∈ Set.Icc (min x₀ y₁) (max x₀ y₁), ‖deriv g_x z‖ ≤ ε / (2 * (R_b + 1)) := by
      intro z hz; rw [(hgx_diff z).deriv, Real.norm_eq_abs]
      have hz_dist : |z - x₀| ≤ h n * R_b := by
        rw [abs_le]; rcases le_total x₀ y₁ with hxy | hyx
        · simp only [min_eq_left hxy, max_eq_right hxy] at hz
          constructor <;> linarith [hz.1, hz.2, abs_le.mp hy₁_dist]
        · simp only [min_eq_right hyx, max_eq_left hyx] at hz
          constructor <;> linarith [hz.1, hz.2, abs_le.mp hy₁_dist]
      have hz_box : z ∈ Set.Icc (-R_box) R_box := by
        dsimp only [R_box]; constructor <;> linarith [abs_le.mp hi_K, le_max_left K 0,
          abs_le.mp hz_dist, mul_le_of_le_one_left hRb hh1.le]
      have hd : dist (z, t₁) (x₀, t₀) < δ_x := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, ht₁_eq, add_sub_cancel_left,
          abs_of_pos (hh n)]
        exact max_lt (by linarith [hz_dist, hh n, hhx_lt])
          (by linarith [mul_nonneg (hh n).le hRb, hhx_lt])
      have hlt := hmod_x (z, t₁) ⟨hz_box, ht₁⟩ (x₀, t₀) ⟨hx₀_box, ht₀⟩ hd
      rw [Real.dist_eq] at hlt; exact hlt.le
    have hmvt_x := (convex_Icc (min x₀ y₁) (max x₀ y₁)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hgx_diff z).differentiableAt) hgx_bd
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hy₁_sub, abs_mul, abs_of_pos (hh n)] at hmvt_x
    have hgx_sub : (g_x y₁ - g_x x₀) / h n =
        (v y₁ t₁ - v x₀ t₁) / h n - deriv (fun y ↦ v y t₀) x₀ * α := by
      dsimp only [g_x]; rw [show y₁ = x₀ + h n * α by linarith [hy₁_sub]]
      field_simp [(hh n).ne']; ring
    have hx_div : |(v y₁ t₁ - v x₀ t₁) / h n - deriv (fun y ↦ v y t₀) x₀ * α| < ε / 2 := by
      rw [← hgx_sub, abs_div, abs_of_pos (hh n)]
      exact (show |g_x y₁ - g_x x₀| / h n ≤ (ε / (2 * (R_b + 1))) * |α| from
        (div_le_iff₀ (hh n)).mpr (by linarith)).trans_lt (by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [abs_le.mpr hα])
    rw [show (p1Interp (ρ n) (fun j ↦ v (gridX (ρ n) j) t₁) y₁ - v x₀ t₁) / h n -
        deriv (fun y ↦ v y t₀) x₀ * α =
      (p1Interp (ρ n) (fun j ↦ v (gridX (ρ n) j) t₁) y₁ - v y₁ t₁) / h n +
        ((v y₁ t₁ - v x₀ t₁) / h n - deriv (fun y ↦ v y t₀) x₀ * α) by ring]
    exact (abs_add_le _ _).trans_lt ((add_lt_add hp1_div hx_div).trans_eq (add_halves ε))

/-- Uniform convergence on compact spatial sets `|gridX (ρ n) i| ≤ K` of every discrete optimal
control `α ∈ slMinimizerSet` to the continuous feedback control
`-deriv (H (gridX (ρ n) i)) (ϖ (gridT (h n) k) + u_x (gridX (ρ n) i, gridT (h n) k))`. -/
theorem tendsto_slMinimizer_to_feedback {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux K : ℝ} {u : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ k < N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ K →
      ∀ α : ℝ, slObjective l₀ V (ρ n) (h n) (ϖ (gridT (h n) k))
          (fun j ↦ u (gridX (ρ n) j) (gridT (h n) (k + 1))) i α =
        slStepOp l₀ V (ρ n) (h n) (ϖ (gridT (h n) k))
          (fun j ↦ u (gridX (ρ n) j) (gridT (h n) (k + 1))) i →
      |α - (-deriv (H (gridX (ρ n) i))
          (ϖ (gridT (h n) k) + deriv (fun y ↦ u y (gridT (h n) k)) (gridX (ρ n) i)))| < ε := by
  have hκ : 0 < κ := hLeg.1.2.1
  obtain ⟨R_α, hR_pos, hfb_bd, hcoerc⟩ := sampled_coercive_bound hLeg hu hϖ hT hu_dx
  let η : ℝ := (κ / 4) * ε ^ 2
  filter_upwards [uniform_c2_step_expansion hu hR_pos.le hρ hh hNh hρ0 hh0 hratio
    (by positivity : 0 < η)] with n hexp k hk i hi_K α hα_opt
  set x₀ := gridX (ρ n) i; set t₀ := gridT (h n) k; set t₁ := gridT (h n) (k + 1)
  set uNext : ℤ → ℝ := fun j ↦ u (gridX (ρ n) j) t₁
  set p₀ := ϖ t₀ + deriv (fun y ↦ u y t₀) x₀; set αStar := -deriv (H x₀) p₀
  have ht₀ := gridT_mem_Icc (hh n) (hNh n) hk.le
  have ht₁ := gridT_mem_Icc (hh n) (hNh n) (Nat.succ_le_of_lt hk)
  have hbdd := (slStepOp_bddBelow_and_nonempty_of_gridLipschitz (V := V) (ϖk := ϖ t₀) hLeg.1
    (hρ n) (hh n) (fun i₁ i₂ ↦ slice_lip_of_deriv_bound hu hu_dx ht₁ _ _) i).1
  have hmin : α ∈ slMinimizerSet l₀ V (ρ n) (h n) (ϖ t₀) uNext i :=
    mem_slMinimizerSet_iff_eq_slStepOp.mpr ⟨hbdd, hα_opt⟩
  have hα_bd : |α| ≤ R_α := by
    by_contra hgt; linarith [mem_slMinimizerSet_iff.mp hmin 0,
      hcoerc (hρ n) (hh n) (hNh n) k hk i α (not_le.mp hgt)]
  have he_α := (hexp k hk i hi_K).2 α (abs_le.mp hα_bd)
  have he_star := (hexp k hk i hi_K).2 αStar (abs_le.mp (hfb_bd t₀ ht₀ x₀))
  have hαStar_inv : αStar = marginalCostInv l₀ (-p₀) := by
    dsimp only [αStar]; rw [hLeg.deriv_p x₀ p₀, neg_neg]
  have hsc := hLeg.1.strong_convex_bound α αStar
  rw [hαStar_inv, hLeg.1.deriv_marginalCostInv (-p₀), ← hαStar_inv] at hsc
  have hdiv_le : (slObjective l₀ V (ρ n) (h n) (ϖ t₀) uNext i α -
      slObjective l₀ V (ρ n) (h n) (ϖ t₀) uNext i αStar) / h n ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mem_slMinimizerSet_iff.mp hmin αStar)) (hh n).le
  have hident : (slObjective l₀ V (ρ n) (h n) (ϖ t₀) uNext i α -
      slObjective l₀ V (ρ n) (h n) (ϖ t₀) uNext i αStar) / h n =
      ((p1Interp (ρ n) uNext (charFoot (ρ n) (h n) i α) - u x₀ t₁) / h n -
        deriv (fun y ↦ u y t₀) x₀ * α) -
      ((p1Interp (ρ n) uNext (charFoot (ρ n) (h n) i αStar) - u x₀ t₁) / h n -
        deriv (fun y ↦ u y t₀) x₀ * αStar) +
      (l₀ α - l₀ αStar + p₀ * (α - αStar)) := by
    rw [slObjective_apply, slObjective_apply]; dsimp only [p₀]; field_simp [(hh n).ne']; ring
  have hquad_lt : (κ / 2) * (α - αStar) ^ 2 < 2 * η := by
    linarith [(abs_lt.mp he_α).1, (abs_lt.mp he_star).2, hdiv_le, hident, hsc]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [sq_abs]; dsimp only [η] at hquad_lt; nlinarith)

/-- Integrability of any continuous function under a finite measure supported in `[-R_b, R_b]`. -/
theorem integrable_of_continuous_of_support {φ : ℝ → ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] {R_b : ℝ} (hφ : Continuous φ) (hsupp : μ (Set.Icc (-R_b) R_b)ᶜ = 0) :
    Integrable φ μ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-R_b) R_b)
    hφ.continuousOn
  refine Integrable.mono' (integrable_const M) hφ.aestronglyMeasurable ?_
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff]; refine measure_mono_null (fun a ha ↦ ?_) hsupp
  by_contra hmem; exact ha (hM a (not_not.mp hmem))

/-- Any relaxed control selection satisfies uniform compact support `[-R_α, R_α]` under coercivity
at cutoff `R_α`. -/
theorem relaxed_support_of_coercive {l₀ V ϖ : ℝ → ℝ} {R_α ρ h : ℝ} {N : ℕ}
    {u : ℝ → ℝ → ℝ} {μ : ℕ → ℤ → ProbabilityMeasure ℝ}
    (hcoerc : ∀ k < N, ∀ i : ℤ, ∀ α : ℝ, R_α < |α| →
      slObjective l₀ V ρ h (ϖ (gridT h k)) (fun j ↦ u (gridX ρ j) (gridT h (k + 1))) i 0 <
        slObjective l₀ V ρ h (ϖ (gridT h k)) (fun j ↦ u (gridX ρ j) (gridT h (k + 1))) i α)
    (hμ : IsRelaxedControlSelection l₀ V ρ h N (fun k i ↦ u (gridX ρ i) (gridT h k))
      (fun k ↦ ϖ (gridT h k)) μ) {k : ℕ} (hk : k < N) (i : ℤ) :
    ((μ k i : Measure ℝ) (Set.Icc (-R_α) R_α)ᶜ) = 0 := by
  refine measure_mono_null (fun α hα ↦ ?_) (hμ.1 k hk i); by_contra hmem
  linarith [mem_slMinimizerSet_iff.mp (not_not.mp hmem) 0,
    hcoerc k hk i α (not_le.mp fun hle ↦ hα (abs_le.mp hle))]

/-- Uniform $L^1$ and mean convergence on compact spatial sets of any relaxed control selection
`μSeq n ∈ ℳ[uGrid n]` to the continuous feedback control
$-D_p H(x^n_i, \varpi(t^n_k) + \partial_x u(x^n_i, t^n_k))$. -/
theorem tendsto_relaxedControl_to_feedback {l₀ V ϖ : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    {κ T M_ux K : ℝ} {u : ℝ → ℝ → ℝ} {ρ h : ℕ → ℝ} {N : ℕ → ℕ}
    {μSeq : ℕ → ℕ → ℤ → ProbabilityMeasure ℝ} (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) (hT : 0 < T)
    (hu_dx : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, |deriv (fun y ↦ u y t) x| ≤ M_ux)
    (hρ : ∀ n, 0 < ρ n) (hh : ∀ n, 0 < h n) (hNh : ∀ n, (N n : ℝ) * h n = T)
    (hρ0 : Filter.Tendsto ρ Filter.atTop (nhds 0)) (hh0 : Filter.Tendsto h Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun n ↦ (ρ n) ^ 2 / h n) Filter.atTop (nhds 0))
    (hμ : ∀ n, IsRelaxedControlSelection l₀ V (ρ n) (h n) (N n)
      (fun k i ↦ u (gridX (ρ n) i) (gridT (h n) k)) (fun k ↦ ϖ (gridT (h n) k)) (μSeq n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∀ k < N n, ∀ i : ℤ, |gridX (ρ n) i| ≤ K →
      let αStar := -deriv (H (gridX (ρ n) i))
        (ϖ (gridT (h n) k) + deriv (fun y ↦ u y (gridT (h n) k)) (gridX (ρ n) i))
      |(∫ α, α ∂(μSeq n k i : Measure ℝ)) - αStar| < ε ∧
        (∫ α, |α - αStar| ∂(μSeq n k i : Measure ℝ)) < ε := by
  filter_upwards [tendsto_slMinimizer_to_feedback hLeg hu hϖ hT hu_dx hρ hh hNh hρ0 hh0 hratio
    (half_pos hε)] with n hpt k hk i hi_K; intro αStar
  rcases (hμ n).2 with ⟨R_n, _, hsupp_n⟩
  have hint_id := integrable_of_continuous_of_support continuous_id' (hsupp_n k hk i)
  have hae_le : ∀ᵐ α ∂(μSeq n k i : Measure ℝ), |α - αStar| ≤ ε / 2 := by
    rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
    refine measure_mono_null (fun α hα ↦ ?_) ((hμ n).1 k hk i); by_contra hmem
    exact hα (hpt k hk i hi_K α (mem_slMinimizerSet_iff_eq_slStepOp.mp (not_not.mp hmem)).2).le
  have hl1_lt : (∫ α, |α - αStar| ∂(μSeq n k i : Measure ℝ)) < ε := by
    have hle : (∫ α, |α - αStar| ∂(μSeq n k i : Measure ℝ)) ≤ ε / 2 :=
      (integral_mono_ae (hint_id.sub (integrable_const αStar)).abs (integrable_const _)
        hae_le).trans_eq (by rw [integral_const]; simp [Measure.real])
    linarith
  have hmean_le : |(∫ α, α ∂(μSeq n k i : Measure ℝ)) - αStar| ≤
      ∫ α, |α - αStar| ∂(μSeq n k i : Measure ℝ) := by
    rw [show (∫ α, α ∂(μSeq n k i : Measure ℝ)) - αStar =
        ∫ α, (α - αStar) ∂(μSeq n k i : Measure ℝ) by
      rw [integral_sub hint_id (integrable_const αStar), integral_const]; simp [Measure.real]]
    exact abs_integral_le_integral_abs
  exact ⟨hmean_le.trans_lt hl1_lt, hl1_lt⟩

end Papers.arxiv_2403_02785
