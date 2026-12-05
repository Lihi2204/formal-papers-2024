module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Spherically Symmetric Einstein–Scalar-Field Equations: Core Definitions

Foundational definitions and function-space properties for the characteristic initial-value problem
of the spherically symmetric Einstein–scalar-field system in Bondi coordinates with slowly
particle-like decaying null infinity, placed inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- **Guarded radial average and division**: `radialAvg`, `radialAvg_def`, `radialAvg_zero`,
  `radialAvg_of_ne_zero`, `radialAvg_eq_integral_unit`, `radialAvg_eq_integral_unit_of_nonneg`,
  `continuousOn_radialAvg_Ici`, `hasDerivAt_radialAvg_of_pos`,
  `hasDerivWithinAt_radialAvg_eq_integral`, `hasDerivWithinAt_radialAvg_Ici`,
  `contDiffOn_radialAvg_Ici`, `radialAvg_const`, `radialAvg_neg`, `radialAvg_smul`,
  `radialAvg_add`, `radialAvg_sub`, `radialAvg_le_of_monotoneOn`, `divRadius`, `divRadius_def`,
  `divRadius_zero`, `divRadius_of_ne_zero`, `tendsto_divRadius_sub_radialAvg_zero`,
  `continuousOn_divRadius_sub_radialAvg_Ioi`, `continuousOn_divRadius_sub_radialAvg`.
- **Weighted spaces and scale-invariant initial norms**: `yPointwise`, `xPointwise`, `yNorm`,
  `xNorm`, `InSpaceY`, `InSpaceX`, `initSlicePointwise`, `initScaleNorm`, `initInfNorm`,
  `HasSmallInitData`, `yNorm_nonneg`, `xNorm_nonneg`, `initScaleNorm_nonneg`,
  `initInfNorm_nonneg`, `abs_apply_le_of_inSpaceY`, `abs_apply_le_of_inSpaceX`,
  `abs_derivWithin_le_of_inSpaceX`, `yNorm_le_xNorm`, `InSpaceX.inSpaceY`, `yNorm_add_le`,
  `xNorm_add_le`, `yNorm_smul`, `xNorm_smul`, `xNorm_comp_mul_eq_initScaleNorm`,
  `inSpaceX_comp_mul_of_bddAbove`.
- **Reduced system, linearized iteration, masses, and initial-data witness**:
  `incomingDeriv`, `metricIntegrand`, `metricG`, `metricQ`, `IsReducedESFSolution`,
  `IsFullReducedESFSolution`, `isFullReducedESFSolution_iff_of_canonical`, `IsLinearizedStep`,
  `IsLinearizedSeq`, `bondiMassAt`, `HasBondiMass`, `HasFinalBondiMass`, `bcMassAt`, `HasBCMass`,
  `HasFinalBCMass`, `hasBCMass_iff_hasBondiMass`, `metricG_pos`, `metricG_le_one`,
  `monotoneOn_metricG`, `metricQ_le_metricG`, `sampleInitialData`,
  `initInfNorm_sampleInitialData_pos`, `initInfNorm_sampleInitialData_lt`,
  `initInfNorm_sampleInitialData_mem_Ioo`, `hasSmallInitData_sampleInitialData`,
  `inSpaceX_sampleInitialData_comp_mul`.

## Source correspondence

Formalizes the definitions and function-space setup of Chuxiao Liu and Xiao Zhang,
*Spherically symmetric Einstein-scalar-field equations for slowly particle-like decaying null
infinity*, `sesf-lz241221-final.tex` (`arXiv:2404.19493v1`,
`CC0 1.0`): Section 1 (radial average, reduced system `\label{D}`, Bondi and
Bondi–Christodoulou masses, initial norm `\label{M}`), Section 2 (space $X$ and linearized
iteration `\label{l-1}`), and Section 3 (space $Y$ and mass equivalence).

-/

@[expose] public section

namespace Papers.arxiv_2404_19493

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval unitInterval

/-! ### Guarded radial integral average -/

/-- Guarded radial integral average `r⁻¹ ∫₀ʳ f(r') dr'`, taking value `f 0` at `r = 0`. -/
noncomputable def radialAvg (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r = 0 then f 0 else (∫ r' in (0 : ℝ)..r, f r') / r

/-- Unconditional defining equation for `radialAvg`. -/
theorem radialAvg_def (f : ℝ → ℝ) (r : ℝ) :
    radialAvg f r = if r = 0 then f 0 else (∫ r' in (0 : ℝ)..r, f r') / r := rfl

/-- At `r = 0`, `radialAvg f 0` evaluates to `f 0`. -/
@[simp, grind =]
theorem radialAvg_zero (f : ℝ → ℝ) : radialAvg f 0 = f 0 := by simp [radialAvg_def]

/-- For nonzero `r`, `radialAvg f r` equals `(∫ r' in 0..r, f r') / r`. -/
theorem radialAvg_of_ne_zero {f : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) :
    radialAvg f r = (∫ r' in (0 : ℝ)..r, f r') / r := by simp [radialAvg_def, hr]

/-- The radial average of a constant function is that constant everywhere. -/
theorem radialAvg_const (c r : ℝ) : radialAvg (fun _ ↦ c) r = c := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [radialAvg_of_ne_zero hr, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_div_cancel_left₀ c hr]

/-- Negation commutes with `radialAvg`. -/
theorem radialAvg_neg (f : ℝ → ℝ) (r : ℝ) : radialAvg (-f) r = -radialAvg f r := by
  by_cases hr : r = 0 <;> simp [radialAvg_def, hr, intervalIntegral.integral_neg, neg_div]

/-- Scalar multiplication commutes with `radialAvg`. -/
theorem radialAvg_smul (c : ℝ) (f : ℝ → ℝ) (r : ℝ) :
    radialAvg (c • f) r = c • radialAvg f r := by
  by_cases hr : r = 0 <;> simp [radialAvg_def, hr, smul_eq_mul, mul_div_assoc]

/-- Additivity of `radialAvg` for interval-integrable functions on `0..r`. -/
theorem radialAvg_add {f g : ℝ → ℝ} {r : ℝ}
    (hf : IntervalIntegrable f volume 0 r) (hg : IntervalIntegrable g volume 0 r) :
    radialAvg (f + g) r = radialAvg f r + radialAvg g r := by
  by_cases hr : r = 0 <;> simp [radialAvg_def, hr, intervalIntegral.integral_add hf hg, add_div]

/-- Subtractivity of `radialAvg` for interval-integrable functions on `0..r`. -/
theorem radialAvg_sub {f g : ℝ → ℝ} {r : ℝ}
    (hf : IntervalIntegrable f volume 0 r) (hg : IntervalIntegrable g volume 0 r) :
    radialAvg (f - g) r = radialAvg f r - radialAvg g r := by
  by_cases hr : r = 0 <;> simp [radialAvg_def, hr, intervalIntegral.integral_sub hf hg, sub_div]

/-- If `f` is monotone on `[0, ∞)`, then `radialAvg f r ≤ f r` for all `r ≥ 0`. -/
theorem radialAvg_le_of_monotoneOn {f : ℝ → ℝ} {r : ℝ}
    (hf : MonotoneOn f (Ici 0)) (hr : 0 ≤ r) : radialAvg f r ≤ f r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · rw [radialAvg_of_ne_zero hr_pos.ne']
    have hint : IntervalIntegrable f volume 0 r :=
      (hf.mono (by rw [uIcc_of_le hr]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hle := intervalIntegral.integral_mono_on hr hint intervalIntegrable_const
      fun _ hx ↦ hf hx.1 hr hx.2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hle
    exact (div_le_iff₀ hr_pos).mpr hle

/-- For `r > 0` and `f` continuous on `[0, r]`, `radialAvg f r = ∫ t in 0..1, f (t * r)`. -/
theorem radialAvg_eq_integral_unit {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Icc 0 r)) :
    radialAvg f r = ∫ t in (0 : ℝ)..1, f (t * r) := by
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..(t * r), f s
  have hmaps : MapsTo (fun t : ℝ ↦ t * r) (Icc 0 1) (Icc 0 r) := fun t ht ↦
    ⟨mul_nonneg ht.1 hr.le, mul_le_of_le_one_left hr.le ht.2⟩
  have hprim_cont : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (Icc 0 r) :=
    (intervalIntegral.continuousOn_primitive_Icc (μ := volume) hf.integrableOn_Icc).congr
      fun x hx ↦ by rw [intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc]
  have hF_cont : ContinuousOn F (Icc 0 1) :=
    hprim_cont.comp (continuous_id.mul continuous_const).continuousOn hmaps
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f (t * r) * r) t := by
    intro t ht
    have htr : t * r ∈ Ioo 0 r := ⟨mul_pos ht.1 hr, mul_lt_of_lt_one_left hr ht.2⟩
    have hsub : Icc 0 (t * r) ⊆ Icc 0 r :=
      Icc_subset_Icc_right (mul_le_of_le_one_left hr.le ht.2.le)
    simpa [F, Function.comp_def] using (intervalIntegral.integral_hasDerivAt_right
      ((hf.mono hsub).intervalIntegrable_of_Icc (mul_nonneg ht.1.le hr.le))
      ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo (t * r) htr)
      (hf.continuousAt (mem_of_superset (Ioo_mem_nhds htr.1 htr.2) Ioo_subset_Icc_self))).comp t
      ((hasDerivAt_id t).mul_const r)
  have hint_unit : IntervalIntegrable (fun t ↦ f (t * r) * r) volume 0 1 :=
    ((hf.comp (continuous_id.mul continuous_const).continuousOn hmaps).mul
      continuousOn_const).intervalIntegrable_of_Icc zero_le_one
  have ha : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (hF_cont 0 (left_mem_Icc.mpr zero_le_one)).mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        (Iic_mem_nhds zero_lt_one))) Ioc_subset_Icc_self))
  have hb : Tendsto F (𝓝[<] 1) (𝓝 (F 1)) :=
    (hF_cont 1 (right_mem_Icc.mpr zero_le_one)).mono_left (nhdsWithin_le_iff.mpr
      (mem_of_superset (inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds zero_lt_one))
        self_mem_nhdsWithin) fun _ hx ↦ ⟨hx.1, hx.2.le⟩))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv
    hint_unit ha hb
  simp only [F, one_mul, zero_mul, intervalIntegral.integral_same, sub_zero] at hftc
  rw [intervalIntegral.integral_mul_const] at hftc
  rw [radialAvg_of_ne_zero hr.ne', ← hftc, mul_div_cancel_right₀ _ hr.ne']

/-- For `r ≥ 0` and `f` continuous on `[0, r]`, `radialAvg f r = ∫ t in 0..1, f (t * r)`. -/
theorem radialAvg_eq_integral_unit_of_nonneg {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (Icc 0 r)) :
    radialAvg f r = ∫ t in (0 : ℝ)..1, f (t * r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · exact radialAvg_eq_integral_unit hr_pos hf

private lemma unitInterval_integral_eq {g : ℝ → ℝ} :
    (∫ t in (0 : ℝ)..1, g t) = ∫ t : unitInterval, g t := by
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← integral_subtype_comap measurableSet_Icc g]
  rfl

private lemma radialAvg_eqOn_unitInterval {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    EqOn (radialAvg f) (fun r ↦ ∫ t : unitInterval, (1 : ℝ) • f (r * t)) (Ici 0) := by
  intro r hr
  rw [radialAvg_eq_integral_unit_of_nonneg hr (hf.mono Icc_subset_Ici_self),
    unitInterval_integral_eq]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])

/-- If `f` is continuous on `[0, ∞)`, then `radialAvg f` is continuous on `[0, ∞)`. -/
theorem continuousOn_radialAvg_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (radialAvg f) (Ici 0) := by
  have hF : ContDiffOn ℝ (0 : ℕ∞) (fun p : ℝ × ℝ ↦ f (p.1 * p.2)) (Ici 0 ×ˢ Ici 0) :=
    contDiffOn_zero.mpr (hf.comp (continuous_fst.mul continuous_snd).continuousOn
      fun _ hp ↦ mul_nonneg hp.1 hp.2)
  have hc : ContDiffOn ℝ (0 : ℕ∞)
      (fun r ↦ ∫ t : unitInterval, (1 : ℝ) • f (r * t)) (Ici 0) :=
    (convex_Ici 0).contDiffOn_integral_smul_of_contDiffOn
      (integrable_const (μ := (volume : Measure unitInterval)) 1)
      continuous_subtype_val (uniqueDiffOn_Ici 0) ((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0))
      hF fun _ hr t ↦ ⟨hr, unitInterval.nonneg t⟩
  exact (contDiffOn_zero.mp hc).congr (radialAvg_eqOn_unitInterval hf)

/-- For `r > 0` and `f` continuous on `[0, ∞)`, `radialAvg f` has two-sided derivative
`(f r - radialAvg f r) / r` at `r`. -/
theorem hasDerivAt_radialAvg_of_pos {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Ici 0)) :
    HasDerivAt (radialAvg f) ((f r - radialAvg f r) / r) r := by
  have hprim : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f r) r :=
    intervalIntegral.integral_hasDerivAt_right
      ((hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le)
      ((hf.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).stronglyMeasurableAtFilter
        isOpen_Ioo r ⟨hr, lt_add_one r⟩)
      (hf.continuousAt (Ici_mem_nhds hr))
  have hdiv := hprim.div (hasDerivAt_id r) hr.ne'
  dsimp at hdiv
  have heq : (f r * r - (∫ s in (0 : ℝ)..r, f s) * 1) / r ^ 2 = (f r - radialAvg f r) / r := by
    rw [radialAvg_of_ne_zero hr.ne']; field_simp [hr.ne']
  rw [heq] at hdiv
  exact hdiv.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hr)
    fun _ hx ↦ radialAvg_of_ne_zero (ne_of_gt hx))

/-- Integral representation for the right-hand derivative of `radialAvg f` on `[0, ∞)`. -/
theorem hasDerivWithinAt_radialAvg_eq_integral {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hr : 0 ≤ r) :
    HasDerivWithinAt (radialAvg f)
      (∫ t in (0 : ℝ)..1, t * derivWithin f (Ici 0) (t * r)) (Ici 0) r := by
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f (p.1 * p.2)) (Ici 0 ×ˢ Ici 0) :=
    hf.comp ((contDiff_fst.mul contDiff_snd).of_le le_top).contDiffOn
      fun _ hp ↦ mul_nonneg hp.1 hp.2
  have hfd := (convex_Ici 0).hasFDerivWithinAt_integral_smul_of_contDiffOn
    (W := Ici 0 ×ˢ Ici 0) (F := fun p : ℝ × ℝ ↦ f (p.1 * p.2))
    (integrable_const (μ := (volume : Measure unitInterval)) 1)
    continuous_subtype_val ((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0)) hF
    (fun _ hx t ↦ ⟨hx, unitInterval.nonneg t⟩) hr (uniqueDiffOn_Ici 0 r hr)
  have hd := hfd.hasDerivWithinAt
  have hint_part : Integrable (fun t : unitInterval ↦ (1 : ℝ) •
      (fderivWithin ℝ (fun q : ℝ × ℝ ↦ f (q.1 * q.2))
        (Ici 0 ×ˢ Ici 0) (r, (t : ℝ))).comp (.inl ℝ ℝ ℝ)) := by
    refine TauCeti.integrable_smul_of_continuousOn
      (W := Ici 0 ×ˢ Ici 0) (F := fun p : ℝ × ℝ ↦
        (fderivWithin ℝ (fun q : ℝ × ℝ ↦ f (q.1 * q.2)) (Ici 0 ×ˢ Ici 0) p).comp (.inl ℝ ℝ ℝ))
      (integrable_const (μ := (volume : Measure unitInterval)) 1) continuous_subtype_val ?_
      (fun t ↦ ⟨hr, unitInterval.nonneg t⟩)
    exact (ContinuousLinearMap.precomp ℝ (.inl ℝ ℝ ℝ)).continuous.comp_continuousOn
      (hF.fderivWithin ((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0))
        (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
  have hint_fderiv : Integrable
      (fun t : unitInterval ↦ (1 : ℝ) • fderivWithin ℝ (fun x ↦ f (x * t)) (Ici 0) r) := by
    refine hint_part.congr (ae_of_all _ fun t ↦ ?_)
    have hmk : HasFDerivWithinAt (fun x : ℝ ↦ (x, (t : ℝ))) (.inl ℝ ℝ ℝ) (Ici 0) r :=
      (hasFDerivAt_prodMk_left r (t : ℝ)).hasFDerivWithinAt
    have hp_part := (hF.differentiableOn one_ne_zero (r, (t : ℝ))
      ⟨hr, unitInterval.nonneg t⟩).hasFDerivWithinAt.comp
      r hmk (fun x (hx : x ∈ Ici (0 : ℝ)) ↦
        (⟨hx, unitInterval.nonneg t⟩ : (x, (t : ℝ)) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
    have hfd' : fderivWithin ℝ (fun x ↦ f (x * (t : ℝ))) (Ici 0) r =
        (fderivWithin ℝ (fun p : ℝ × ℝ ↦ f (p.1 * p.2))
          (Ici 0 ×ˢ Ici 0) (r, (t : ℝ))).comp (.inl ℝ ℝ ℝ) :=
      hp_part.fderivWithin (uniqueDiffOn_Ici 0 r hr)
    dsimp only
    rw [hfd']
  rw [ContinuousLinearMap.integral_apply hint_fderiv] at hd
  have hderiv_eq : (∫ t : unitInterval,
      ((1 : ℝ) • fderivWithin ℝ (fun x ↦ f (x * t)) (Ici 0) r) 1) =
      ∫ t in (0 : ℝ)..1, t * derivWithin f (Ici 0) (t * r) := by
    rw [unitInterval_integral_eq]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hmul : HasDerivWithinAt (fun x ↦ x * (t : ℝ)) t (Ici 0) r := by
      simpa using ((hasDerivAt_id r).mul_const (t : ℝ)).hasDerivWithinAt
    have hf_tr : HasDerivWithinAt f (derivWithin f (Ici 0) (r * t)) (Ici 0) (r * t) :=
      (hf.differentiableOn one_ne_zero (r * t)
        (mul_nonneg hr (unitInterval.nonneg t))).hasDerivWithinAt
    have hcomp := hf_tr.comp r hmul fun x hx ↦ mul_nonneg hx (unitInterval.nonneg t)
    have hd' : derivWithin (fun x ↦ f (x * (t : ℝ))) (Ici 0) r =
        derivWithin f (Ici 0) (r * (t : ℝ)) * (t : ℝ) :=
      hcomp.derivWithin (uniqueDiffOn_Ici 0 r hr)
    simp only [one_smul, fderivWithin_derivWithin]
    rw [hd', mul_comm (t : ℝ) r, mul_comm]
  rw [hderiv_eq] at hd
  have heq := radialAvg_eqOn_unitInterval hf.continuousOn
  exact hd.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun _ hx ↦ heq hx) (heq hr)

/-- For `f` continuously differentiable on `[0, ∞)` and `r ≥ 0`, `radialAvg f` has derivative
within `[0, ∞)` at `r` equal to `derivWithin f (Ici 0) 0 / 2` at `r = 0` and
`(f r - radialAvg f r) / r` for `r > 0`. -/
theorem hasDerivWithinAt_radialAvg_Ici {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hr : 0 ≤ r) :
    HasDerivWithinAt (radialAvg f)
      (if r = 0 then derivWithin f (Ici 0) 0 / 2 else (f r - radialAvg f r) / r)
      (Ici 0) r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [↓reduceIte]
    have hd := hasDerivWithinAt_radialAvg_eq_integral hf le_rfl
    have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t * t / 2)
        (fun t _ ↦ by
          simpa [two_mul] using ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).div_const 2)
        (continuous_id.intervalIntegrable 0 1)
      norm_num at hftc; exact hftc
    have hint : (∫ t in (0 : ℝ)..1, t * derivWithin f (Ici 0) (t * 0)) =
        derivWithin f (Ici 0) 0 / 2 := by
      simp only [mul_zero, intervalIntegral.integral_mul_const, hid]; ring
    rwa [hint] at hd
  · simp only [hr_pos.ne', ↓reduceIte]
    exact (hasDerivAt_radialAvg_of_pos hr_pos hf.continuousOn).hasDerivWithinAt

/-- If `f` is continuously differentiable on `[0, ∞)`, then `radialAvg f` is `C¹` on `[0, ∞)`. -/
theorem contDiffOn_radialAvg_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    ContDiffOn ℝ 1 (radialAvg f) (Ici 0) := by
  have hF : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f (p.1 * p.2)) (Ici 0 ×ˢ Ici 0) :=
    hf.comp ((contDiff_fst.mul contDiff_snd).of_le le_top).contDiffOn
      fun _ hp ↦ mul_nonneg hp.1 hp.2
  have hc : ContDiffOn ℝ 1
      (fun r ↦ ∫ t : unitInterval, (1 : ℝ) • f (r * t)) (Ici 0) :=
    (convex_Ici 0).contDiffOn_integral_smul_of_contDiffOn
      (integrable_const (μ := (volume : Measure unitInterval)) 1)
      continuous_subtype_val (uniqueDiffOn_Ici 0) ((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0))
      hF fun _ hr t ↦ ⟨hr, unitInterval.nonneg t⟩
  exact hc.congr (radialAvg_eqOn_unitInterval hf.continuousOn)

/-! ### Guarded radial division -/

/-- Guarded radial division `f r / r`, returning `0` at `r = 0`. -/
noncomputable def divRadius (f : ℝ → ℝ) (r : ℝ) : ℝ := if r = 0 then 0 else f r / r

/-- Unconditional defining equation for `divRadius`. -/
theorem divRadius_def (f : ℝ → ℝ) (r : ℝ) :
    divRadius f r = if r = 0 then 0 else f r / r := rfl

/-- At `r = 0`, guarded radial division returns `0`. -/
@[simp, grind =]
theorem divRadius_zero (f : ℝ → ℝ) : divRadius f 0 = 0 := by simp [divRadius_def]

/-- For nonzero radius `r`, `divRadius f r` equals `f r / r`. -/
theorem divRadius_of_ne_zero {f : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) :
    divRadius f r = f r / r := by simp [divRadius_def, hr]

/-- As `r → 0⁺`, `(f r - radialAvg f r) / r` converges to `derivWithin f (Ici 0) 0 / 2`
whenever `f` is continuously differentiable on `[0, ∞)`. -/
theorem tendsto_divRadius_sub_radialAvg_zero {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    Tendsto (fun r ↦ divRadius (fun s ↦ f s - radialAvg f s) r)
      (𝓝[>] 0) (𝓝 (derivWithin f (Ici 0) 0 / 2)) := by
  have hsub := (hf.differentiableOn one_ne_zero 0 self_mem_Ici).hasDerivWithinAt.sub
    (by simpa using hasDerivWithinAt_radialAvg_Ici hf le_rfl)
  have hlim : derivWithin f (Ici 0) 0 - derivWithin f (Ici 0) 0 / 2 =
      derivWithin f (Ici 0) 0 / 2 := by ring
  rw [hlim, hasDerivWithinAt_iff_tendsto_slope] at hsub
  have hdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := ext fun x ↦ by simp [lt_iff_le_and_ne, eq_comm]
  rw [hdiff] at hsub
  exact hsub.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ by
    simp [slope_def_field, divRadius_of_ne_zero (ne_of_gt hr)])

/-- On `(0, ∞)`, `r ↦ divRadius (fun s ↦ f s - radialAvg f s) r` is continuous whenever `f` is
continuously differentiable on `[0, ∞)`. -/
theorem continuousOn_divRadius_sub_radialAvg_Ioi {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    ContinuousOn (fun r ↦ divRadius (fun s ↦ f s - radialAvg f s) r) (Ioi 0) :=
  (((hf.continuousOn.mono Ioi_subset_Ici_self).sub
    ((continuousOn_radialAvg_Ici hf.continuousOn).mono Ioi_subset_Ici_self)).div
    continuousOn_id fun _ hr ↦ ne_of_gt hr).congr fun _ hr ↦ divRadius_of_ne_zero (ne_of_gt hr)

/-- Extending `r ↦ divRadius (fun s ↦ f s - radialAvg f s) r` at `0` by its limit
`derivWithin f (Ici 0) 0 / 2` yields a continuous function on `[0, ∞)`. -/
theorem continuousOn_divRadius_sub_radialAvg {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0)) :
    ContinuousOn (Function.update (fun r ↦ divRadius (fun s ↦ f s - radialAvg f s) r)
      0 (derivWithin f (Ici 0) 0 / 2)) (Ici 0) := by
  set g : ℝ → ℝ := fun r ↦ divRadius (fun s ↦ f s - radialAvg f s) r
  intro r hr
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [← continuousWithinAt_sdiff_self]
    have hdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := ext fun x ↦ by simp [lt_iff_le_and_ne, eq_comm]
    rw [hdiff, ContinuousWithinAt, Function.update_self]
    exact (tendsto_divRadius_sub_radialAvg_zero hf).congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦
        (Function.update_of_ne (ne_of_gt hx) _ _).symm)
  · have hG_eq : Function.update g 0 (derivWithin f (Ici 0) 0 / 2) =ᶠ[𝓝 r] g :=
      eventually_of_mem (Ioi_mem_nhds hr_pos) fun _ hx ↦ Function.update_of_ne (ne_of_gt hx) _ _
    exact ((continuousOn_divRadius_sub_radialAvg_Ioi hf).continuousAt
      (Ioi_mem_nhds hr_pos)).congr hG_eq.symm |>.continuousWithinAt

/-! ### Weighted function spaces `Y` and `X` and initial scale-invariant norms -/

/-- Pointwise weighted amplitude `(1 + u + r) ^ ε * |h u r|` defining the space `Y`. -/
noncomputable def yPointwise (ε : ℝ) (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  (1 + u + r) ^ ε * |h u r|

/-- Unconditional defining equation for `yPointwise`. -/
theorem yPointwise_def (ε : ℝ) (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    yPointwise ε h u r = (1 + u + r) ^ ε * |h u r| := rfl

/-- Pointwise weighted `C¹` quantity defining the space `X`. -/
noncomputable def xPointwise (ε : ℝ) (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  (1 + u + r) ^ ε * |h u r| + (1 + u + r) ^ (1 + ε) * |derivWithin (h u) (Ici 0) r|

/-- Unconditional defining equation for `xPointwise`. -/
theorem xPointwise_def (ε : ℝ) (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    xPointwise ε h u r = (1 + u + r) ^ ε * |h u r| +
      (1 + u + r) ^ (1 + ε) * |derivWithin (h u) (Ici 0) r| := rfl

/-- Weighted supremum norm `‖h‖_Y` over `u ≥ 0, r ≥ 0`. -/
noncomputable def yNorm (ε : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  sSup { v | ∃ u ≥ 0, ∃ r ≥ 0, v = yPointwise ε h u r }

/-- Unconditional defining equation for `yNorm`. -/
theorem yNorm_def (ε : ℝ) (h : ℝ → ℝ → ℝ) :
    yNorm ε h = sSup { v | ∃ u ≥ 0, ∃ r ≥ 0, v = yPointwise ε h u r } := rfl

/-- Weighted `C¹` supremum norm `‖h‖_X` over `u ≥ 0, r ≥ 0`. -/
noncomputable def xNorm (ε : ℝ) (h : ℝ → ℝ → ℝ) : ℝ :=
  sSup { v | ∃ u ≥ 0, ∃ r ≥ 0, v = xPointwise ε h u r }

/-- Unconditional defining equation for `xNorm`. -/
theorem xNorm_def (ε : ℝ) (h : ℝ → ℝ → ℝ) :
    xNorm ε h = sSup { v | ∃ u ≥ 0, ∃ r ≥ 0, v = xPointwise ε h u r } := rfl

/-- Membership in the weighted continuous space `Y` on `[0, ∞) × [0, ∞)`. -/
def InSpaceY (ε : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ici 0) ∧
    BddAbove { v | ∃ u ≥ 0, ∃ r ≥ 0, v = yPointwise ε h u r }

/-- Unfolding equivalence for `InSpaceY`. -/
@[simp, grind =]
theorem inSpaceY_iff (ε : ℝ) (h : ℝ → ℝ → ℝ) :
    InSpaceY ε h ↔ ContinuousOn (Function.uncurry h) (Ici 0 ×ˢ Ici 0) ∧
      BddAbove { v | ∃ u ≥ 0, ∃ r ≥ 0, v = yPointwise ε h u r } := Iff.rfl

/-- Membership in the weighted `C¹` space `X` on `[0, ∞) × [0, ∞)`. -/
def InSpaceX (ε : ℝ) (h : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry h) (Ici 0 ×ˢ Ici 0) ∧
    BddAbove { v | ∃ u ≥ 0, ∃ r ≥ 0, v = xPointwise ε h u r }

/-- Unfolding equivalence for `InSpaceX`. -/
@[simp, grind =]
theorem inSpaceX_iff (ε : ℝ) (h : ℝ → ℝ → ℝ) :
    InSpaceX ε h ↔ ContDiffOn ℝ 1 (Function.uncurry h) (Ici 0 ×ˢ Ici 0) ∧
      BddAbove { v | ∃ u ≥ 0, ∃ r ≥ 0, v = xPointwise ε h u r } := Iff.rfl

/-- Scale-parameterized pointwise quantity for initial data `h0` at scale `b`. -/
noncomputable def initSlicePointwise (ε : ℝ) (h0 : ℝ → ℝ) (b r : ℝ) : ℝ :=
  (1 + r / b) ^ ε * |h0 r| + (1 + r / b) ^ (1 + ε) * |b * derivWithin h0 (Ici 0) r|

/-- Unconditional defining equation for `initSlicePointwise`. -/
theorem initSlicePointwise_def (ε : ℝ) (h0 : ℝ → ℝ) (b r : ℝ) :
    initSlicePointwise ε h0 b r = (1 + r / b) ^ ε * |h0 r| +
      (1 + r / b) ^ (1 + ε) * |b * derivWithin h0 (Ici 0) r| := rfl

/-- Scale-`b` supremum norm of initial data `h0`. -/
noncomputable def initScaleNorm (ε : ℝ) (h0 : ℝ → ℝ) (b : ℝ) : ℝ :=
  sSup { v | ∃ r ≥ 0, v = initSlicePointwise ε h0 b r }

/-- Unconditional defining equation for `initScaleNorm`. -/
theorem initScaleNorm_def (ε : ℝ) (h0 : ℝ → ℝ) (b : ℝ) :
    initScaleNorm ε h0 b = sSup { v | ∃ r ≥ 0, v = initSlicePointwise ε h0 b r } := rfl

/-- Scale-invariant initial norm `d₀ = inf_{b > 0} initScaleNorm ε h0 b`. -/
noncomputable def initInfNorm (ε : ℝ) (h0 : ℝ → ℝ) : ℝ :=
  sInf { v | ∃ b > 0, v = initScaleNorm ε h0 b }

/-- Unconditional defining equation for `initInfNorm`. -/
theorem initInfNorm_def (ε : ℝ) (h0 : ℝ → ℝ) :
    initInfNorm ε h0 = sInf { v | ∃ b > 0, v = initScaleNorm ε h0 b } := rfl

/-- Scale-invariant initial smallness `d₀ < δ`: there exists a positive scale `b > 0` at which
the weighted initial data is bounded above on `[0, ∞)` with scale-`b` norm strictly below `δ`.
Guarding boundedness prevents `Real.sSup` from totalizing an unbounded norm to `0`. -/
def HasSmallInitData (ε δ : ℝ) (h0 : ℝ → ℝ) : Prop :=
  ∃ b > 0, BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h0 b r } ∧ initScaleNorm ε h0 b < δ

/-- Unfolding equivalence for `HasSmallInitData`. -/
@[simp, grind =]
theorem hasSmallInitData_iff (ε δ : ℝ) (h0 : ℝ → ℝ) :
    HasSmallInitData ε δ h0 ↔
      ∃ b > 0, BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h0 b r } ∧
        initScaleNorm ε h0 b < δ := Iff.rfl

/-- Nonnegativity of `yPointwise` on `u ≥ 0, r ≥ 0`. -/
theorem yPointwise_nonneg {ε : ℝ} {h : ℝ → ℝ → ℝ} {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    0 ≤ yPointwise ε h u r :=
  mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)

/-- Nonnegativity of `xPointwise` on `u ≥ 0, r ≥ 0`. -/
theorem xPointwise_nonneg {ε : ℝ} {h : ℝ → ℝ → ℝ} {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    0 ≤ xPointwise ε h u r :=
  add_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))

/-- Nonnegativity of `initSlicePointwise` on `b ≥ 0, r ≥ 0`. -/
theorem initSlicePointwise_nonneg {ε : ℝ} {h0 : ℝ → ℝ} {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    0 ≤ initSlicePointwise ε h0 b r :=
  add_nonneg
    (mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg hr hb)) _) (abs_nonneg _))
    (mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg hr hb)) _) (abs_nonneg _))

private lemma sSup_nonneg_of_mem_nonneg {S : Set ℝ} {v₀ : ℝ} (hv₀ : v₀ ∈ S) (h0 : 0 ≤ v₀) :
    0 ≤ sSup S := by
  by_cases hbdd : BddAbove S
  · exact h0.trans (le_csSup hbdd hv₀)
  · simp [Real.sSup_of_not_bddAbove hbdd]

/-- Nonnegativity of `yNorm`. -/
theorem yNorm_nonneg (ε : ℝ) (h : ℝ → ℝ → ℝ) : 0 ≤ yNorm ε h :=
  sSup_nonneg_of_mem_nonneg ⟨0, le_rfl, 0, le_rfl, rfl⟩ (yPointwise_nonneg le_rfl le_rfl)

/-- Nonnegativity of `xNorm`. -/
theorem xNorm_nonneg (ε : ℝ) (h : ℝ → ℝ → ℝ) : 0 ≤ xNorm ε h :=
  sSup_nonneg_of_mem_nonneg ⟨0, le_rfl, 0, le_rfl, rfl⟩ (xPointwise_nonneg le_rfl le_rfl)

/-- Nonnegativity of `initScaleNorm` for `b ≥ 0`. -/
theorem initScaleNorm_nonneg (ε : ℝ) (h0 : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ initScaleNorm ε h0 b :=
  sSup_nonneg_of_mem_nonneg ⟨0, le_rfl, rfl⟩ (initSlicePointwise_nonneg hb le_rfl)

/-- Nonnegativity of `initInfNorm`. -/
theorem initInfNorm_nonneg (ε : ℝ) (h0 : ℝ → ℝ) : 0 ≤ initInfNorm ε h0 :=
  Real.sInf_nonneg fun _ ⟨_, hb, hv⟩ ↦ hv ▸ initScaleNorm_nonneg ε h0 hb.le

/-- `HasSmallInitData ε δ h0` implies `initInfNorm ε h0 < δ`. -/
theorem HasSmallInitData.initInfNorm_lt {ε δ : ℝ} {h0 : ℝ → ℝ}
    (h : HasSmallInitData ε δ h0) : initInfNorm ε h0 < δ := by
  obtain ⟨b, hb, _, hlt⟩ := h
  have hbdd : BddBelow { v | ∃ b' > 0, v = initScaleNorm ε h0 b' } :=
    ⟨0, fun _ ⟨_, hb', hv⟩ ↦ hv ▸ initScaleNorm_nonneg ε h0 hb'.le⟩
  exact (csInf_le hbdd ⟨b, hb, rfl⟩).trans_lt hlt

/-- Any `u`-slice (`u ≥ 0`) of a function in `X` is continuously differentiable on `[0, ∞)`. -/
theorem contDiffOn_slice_of_inSpaceX {ε : ℝ} {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h)
    {u : ℝ} (hu : 0 ≤ u) : ContDiffOn ℝ 1 (h u) (Ici 0) :=
  hh.1.comp ((contDiff_const.prodMk contDiff_id).of_le le_top).contDiffOn fun _ hr ↦ ⟨hu, hr⟩

/-- Pointwise decay bound on `|h u r|` for `h ∈ Y`. -/
theorem abs_apply_le_of_inSpaceY {ε : ℝ} {h : ℝ → ℝ → ℝ} (hh : InSpaceY ε h)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) : |h u r| ≤ yNorm ε h / (1 + u + r) ^ ε := by
  refine (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr ?_
  rw [mul_comm]
  exact le_csSup hh.2 ⟨u, hu, r, hr, rfl⟩

/-- Pointwise decay bound on `|h u r|` for `h ∈ X`. -/
theorem abs_apply_le_of_inSpaceX {ε : ℝ} {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) : |h u r| ≤ xNorm ε h / (1 + u + r) ^ ε := by
  refine (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr ?_
  rw [mul_comm]
  exact (le_add_of_nonneg_right
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))).trans
    (le_csSup hh.2 ⟨u, hu, r, hr, rfl⟩)

/-- Pointwise decay bound on `|derivWithin (h u) (Ici 0) r|` for `h ∈ X`. -/
theorem abs_derivWithin_le_of_inSpaceX {ε : ℝ} {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    |derivWithin (h u) (Ici 0) r| ≤ xNorm ε h / (1 + u + r) ^ (1 + ε) := by
  refine (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr ?_
  rw [mul_comm]
  exact (le_add_of_nonneg_left
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))).trans
    (le_csSup hh.2 ⟨u, hu, r, hr, rfl⟩)

/-- For `h ∈ X`, the `Y`-norm is bounded above by the `X`-norm. -/
theorem yNorm_le_xNorm {ε : ℝ} {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) :
    yNorm ε h ≤ xNorm ε h := by
  refine csSup_le ⟨yPointwise ε h 0 0, 0, le_rfl, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨u, hu, r, hr, rfl⟩
  exact (le_add_of_nonneg_right
    (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))).trans
    (le_csSup hh.2 ⟨u, hu, r, hr, rfl⟩)

/-- Every function in `X` belongs to `Y`. -/
theorem InSpaceX.inSpaceY {ε : ℝ} {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) : InSpaceY ε h :=
  ⟨hh.1.continuousOn, ⟨xNorm ε h, fun _ ⟨u, hu, r, hr, hv⟩ ↦ hv ▸
    (le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))).trans
      (le_csSup hh.2 ⟨u, hu, r, hr, rfl⟩)⟩⟩

/-- Triangle inequality for `yNorm` on `Y`. -/
theorem yNorm_add_le {ε : ℝ} {h₁ h₂ : ℝ → ℝ → ℝ}
    (hh₁ : InSpaceY ε h₁) (hh₂ : InSpaceY ε h₂) :
    yNorm ε (h₁ + h₂) ≤ yNorm ε h₁ + yNorm ε h₂ := by
  refine csSup_le ⟨yPointwise ε (h₁ + h₂) 0 0, 0, le_rfl, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨u, hu, r, hr, rfl⟩
  have htri : yPointwise ε (h₁ + h₂) u r ≤ yPointwise ε h₁ u r + yPointwise ε h₂ u r := by
    simp only [yPointwise_def, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.rpow_nonneg (by linarith) _)
  exact htri.trans (add_le_add (le_csSup hh₁.2 ⟨u, hu, r, hr, rfl⟩)
    (le_csSup hh₂.2 ⟨u, hu, r, hr, rfl⟩))

/-- Triangle inequality for `xNorm` on `X`. -/
theorem xNorm_add_le {ε : ℝ} {h₁ h₂ : ℝ → ℝ → ℝ}
    (hh₁ : InSpaceX ε h₁) (hh₂ : InSpaceX ε h₂) :
    xNorm ε (h₁ + h₂) ≤ xNorm ε h₁ + xNorm ε h₂ := by
  refine csSup_le ⟨xPointwise ε (h₁ + h₂) 0 0, 0, le_rfl, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨u, hu, r, hr, rfl⟩
  have hd₁ := (contDiffOn_slice_of_inSpaceX hh₁ hu).differentiableOn one_ne_zero r hr
  have hd₂ := (contDiffOn_slice_of_inSpaceX hh₂ hu).differentiableOn one_ne_zero r hr
  have htri : xPointwise ε (h₁ + h₂) u r ≤ xPointwise ε h₁ u r + xPointwise ε h₂ u r := by
    simp only [xPointwise_def, Pi.add_apply]
    rw [derivWithin_add hd₁ hd₂]
    have h1 := mul_le_mul_of_nonneg_left (abs_add_le (h₁ u r) (h₂ u r))
      (Real.rpow_nonneg (by linarith : 0 ≤ 1 + u + r) ε)
    have h2 := mul_le_mul_of_nonneg_left
      (abs_add_le (derivWithin (h₁ u) (Ici 0) r) (derivWithin (h₂ u) (Ici 0) r))
      (Real.rpow_nonneg (by linarith : 0 ≤ 1 + u + r) (1 + ε))
    linarith
  exact htri.trans (add_le_add (le_csSup hh₁.2 ⟨u, hu, r, hr, rfl⟩)
    (le_csSup hh₂.2 ⟨u, hu, r, hr, rfl⟩))

private lemma sSup_const_mul_set {S : Set ℝ} {c : ℝ} (hc : 0 ≤ c) :
    sSup { v | ∃ s ∈ S, v = c * s } = c * sSup S := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]
    by_cases hS : S.Nonempty
    · obtain ⟨s, hs⟩ := hS
      rw [show { v : ℝ | ∃ _ ∈ S, v = (0 : ℝ) } = {0} from
        ext fun _ ↦ ⟨fun ⟨_, _, hv⟩ ↦ hv, fun hv ↦ ⟨s, hs, hv⟩⟩, csSup_singleton]
    · rw [Set.not_nonempty_iff_eq_empty.mp hS]; simp
  · rw [show { v | ∃ s ∈ S, v = c * s } = (c * ·) '' S from
      ext fun _ ↦ ⟨fun ⟨s, hs, hv⟩ ↦ ⟨s, hs, hv.symm⟩, fun ⟨s, hs, hv⟩ ↦ ⟨s, hs, hv.symm⟩⟩]
    by_cases hS : S.Nonempty
    · by_cases hbdd : BddAbove S
      · exact ((OrderIso.mulLeft₀ c hc_pos).map_csSup' hS hbdd).symm
      · have hnot : ¬ BddAbove ((c * ·) '' S) := fun ⟨M, hM⟩ ↦
          hbdd ⟨M / c, fun s hs ↦ (le_div_iff₀' hc_pos).mpr (hM (mem_image_of_mem _ hs))⟩
        rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnot, mul_zero]
    · rw [Set.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Homogeneous scaling of `yNorm`. -/
theorem yNorm_smul (c ε : ℝ) (h : ℝ → ℝ → ℝ) : yNorm ε (c • h) = |c| * yNorm ε h := by
  rw [yNorm_def, yNorm_def]
  have hset : { v | ∃ u ≥ 0, ∃ r ≥ 0, v = yPointwise ε (c • h) u r } =
      { v | ∃ s ∈ { w | ∃ u ≥ 0, ∃ r ≥ 0, w = yPointwise ε h u r }, v = |c| * s } :=
    ext fun _ ↦ ⟨fun ⟨u, hu, r, hr, hv⟩ ↦ ⟨yPointwise ε h u r, ⟨u, hu, r, hr, rfl⟩,
      hv ▸ by simp [yPointwise_def, abs_mul, mul_left_comm]⟩,
      fun ⟨_, ⟨u, hu, r, hr, rfl⟩, hv⟩ ↦
        ⟨u, hu, r, hr, hv ▸ by simp [yPointwise_def, abs_mul, mul_left_comm]⟩⟩
  rw [hset, sSup_const_mul_set (abs_nonneg c)]

/-- Homogeneous scaling of `xNorm`. -/
theorem xNorm_smul (c ε : ℝ) (h : ℝ → ℝ → ℝ) : xNorm ε (c • h) = |c| * xNorm ε h := by
  rw [xNorm_def, xNorm_def]
  have hpt (u r : ℝ) : xPointwise ε (c • h) u r = |c| * xPointwise ε h u r := by
    have hd : derivWithin (c • h u) (Ici 0) r = c • derivWithin (h u) (Ici 0) r :=
      derivWithin_const_smul_field c (h u)
    simp only [xPointwise_def, Pi.smul_apply, hd, smul_eq_mul, abs_mul]; ring
  have hset : { v | ∃ u ≥ 0, ∃ r ≥ 0, v = xPointwise ε (c • h) u r } =
      { v | ∃ s ∈ { w | ∃ u ≥ 0, ∃ r ≥ 0, w = xPointwise ε h u r }, v = |c| * s } :=
    ext fun _ ↦ ⟨fun ⟨u, hu, r, hr, hv⟩ ↦ ⟨xPointwise ε h u r, ⟨u, hu, r, hr, rfl⟩,
      hv.trans (hpt u r)⟩, fun ⟨_, ⟨u, hu, r, hr, rfl⟩, hv⟩ ↦ ⟨u, hu, r, hr,
      hv.trans (hpt u r).symm⟩⟩
  rw [hset, sSup_const_mul_set (abs_nonneg c)]

private lemma xPointwise_comp_mul_set_eq {ε a : ℝ} {h0 : ℝ → ℝ}
    (ha : 0 < a) (hh0 : ContDiffOn ℝ 1 h0 (Ici 0)) :
    { v | ∃ u ≥ 0, ∃ r ≥ 0, v = xPointwise ε (fun u r ↦ h0 (a * (u + r))) u r } =
      { v | ∃ r ≥ 0, v = initSlicePointwise ε h0 a r } := by
  have hderiv_mul : ∀ u ≥ 0, ∀ r ≥ 0,
      derivWithin (fun r' ↦ h0 (a * (u + r'))) (Ici 0) r =
        a * derivWithin h0 (Ici 0) (a * (u + r)) := by
    intro u hu r hr
    have hg : HasDerivWithinAt (fun r' ↦ a * (u + r')) a (Ici 0) r := by
      simpa using ((hasDerivAt_id r).const_add u |>.const_mul a).hasDerivWithinAt
    have hf : HasDerivWithinAt h0 (derivWithin h0 (Ici 0) (a * (u + r)))
        (Ici 0) (a * (u + r)) :=
      (hh0.differentiableOn one_ne_zero _ (mul_nonneg ha.le (add_nonneg hu hr))).hasDerivWithinAt
    have hcomp := hf.comp r hg (fun r' (hr' : 0 ≤ r') ↦ mul_nonneg ha.le (add_nonneg hu hr'))
    have hd' : derivWithin (fun r' ↦ h0 (a * (u + r'))) (Ici 0) r =
        derivWithin h0 (Ici 0) (a * (u + r)) * a :=
      hcomp.derivWithin (uniqueDiffOn_Ici 0 r hr)
    rw [hd', mul_comm]
  ext v
  constructor
  · rintro ⟨u, hu, r, hr, rfl⟩
    refine ⟨a * (u + r), mul_nonneg ha.le (add_nonneg hu hr), ?_⟩
    have hscale : 1 + u + r = 1 + a * (u + r) / a := by field_simp [ha.ne']; ring
    simp only [xPointwise_def, initSlicePointwise_def, hderiv_mul u hu r hr, hscale]
  · rintro ⟨s, hs, rfl⟩
    refine ⟨0, le_rfl, s / a, div_nonneg hs ha.le, ?_⟩
    have has : a * (0 + s / a) = s := by rw [zero_add, mul_div_cancel₀ _ ha.ne']
    have hscale : 1 + 0 + s / a = 1 + s / a := by ring
    simp only [xPointwise_def, initSlicePointwise_def, hderiv_mul 0 le_rfl (s / a)
      (div_nonneg hs ha.le), has, hscale]

/-- Exact initial-rescaling identity: extending `r ↦ h0 (a * r)` to `(u, r) ↦ h0 (a * (u + r))`
has `X`-norm equal to `initScaleNorm ε h0 a`. -/
theorem xNorm_comp_mul_eq_initScaleNorm {ε a : ℝ} {h0 : ℝ → ℝ}
    (ha : 0 < a) (hh0 : ContDiffOn ℝ 1 h0 (Ici 0)) :
    xNorm ε (fun u r ↦ h0 (a * (u + r))) = initScaleNorm ε h0 a := by
  rw [xNorm_def, initScaleNorm_def, xPointwise_comp_mul_set_eq ha hh0]

/-- If `h0` is `C¹` on `[0, ∞)` and has bounded scale-`a` norm (`a > 0`), then
`(u, r) ↦ h0 (a * (u + r))` lies in `X`. -/
theorem inSpaceX_comp_mul_of_bddAbove {ε a : ℝ} {h0 : ℝ → ℝ}
    (ha : 0 < a) (hh0 : ContDiffOn ℝ 1 h0 (Ici 0))
    (hbdd : BddAbove { v | ∃ r ≥ 0, v = initSlicePointwise ε h0 a r }) :
    InSpaceX ε (fun u r ↦ h0 (a * (u + r))) := by
  refine ⟨?_, (xPointwise_comp_mul_set_eq ha hh0).symm ▸ hbdd⟩
  have hlin : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ a * (p.1 + p.2)) :=
    (contDiff_const.mul (contDiff_fst.add contDiff_snd)).of_le le_top
  exact hh0.comp hlin.contDiffOn fun p hp ↦ mul_nonneg ha.le (add_nonneg hp.1 hp.2)

/-! ### Reduced Einstein–scalar-field system, linearized iteration, and masses -/

/-- Directional derivative `D f = ∂_u f - (q / 2) ∂_r f` along incoming radial null rays. -/
noncomputable def incomingDeriv (q f : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  derivWithin (fun u' ↦ f u' r) (Ici 0) u - (q u r / 2) * derivWithin (f u) (Ici 0) r

/-- Unconditional defining equation for `incomingDeriv`. -/
theorem incomingDeriv_def (q f : ℝ → ℝ → ℝ) (u r : ℝ) :
    incomingDeriv q f u r =
      derivWithin (fun u' ↦ f u' r) (Ici 0) u - (q u r / 2) * derivWithin (f u) (Ici 0) r := rfl

/-- Integrand `(h - radialAvg h)² / r` appearing in the Bondi metric exponent. -/
noncomputable def metricIntegrand (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  divRadius (fun r' ↦ (h u r' - radialAvg (h u) r') ^ 2) r

/-- Unconditional defining equation for `metricIntegrand`. -/
theorem metricIntegrand_def (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    metricIntegrand h u r = divRadius (fun r' ↦ (h u r' - radialAvg (h u) r') ^ 2) r := rfl

/-- Bondi metric coefficient `g(u, r) = exp(-4π ∫_r^∞ ((h - \bar h)² / r') dr')`. -/
noncomputable def metricG (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  Real.exp (-4 * Real.pi * ∫ r' in Ioi r, metricIntegrand h u r')

/-- Unconditional defining equation for `metricG`. -/
theorem metricG_def (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    metricG h u r = Real.exp (-4 * Real.pi * ∫ r' in Ioi r, metricIntegrand h u r') := rfl

/-- Bondi metric coefficient `q(u, r) = \bar g(u, r)`. -/
noncomputable def metricQ (h : ℝ → ℝ → ℝ) (u r : ℝ) : ℝ :=
  radialAvg (metricG h u) r

/-- Unconditional defining equation for `metricQ`. -/
theorem metricQ_def (h : ℝ → ℝ → ℝ) (u r : ℝ) :
    metricQ h u r = radialAvg (metricG h u) r := rfl

/-- Classical solution predicate on `[0, ∞) × [0, ∞)` for the reduced spherically symmetric
Einstein–scalar-field system in terms of `h = ∂_r(r φ)`. -/
def IsReducedESFSolution (h : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry h) (Ici 0 ×ˢ Ici 0) ∧
    (∀ u ≥ 0, IntegrableOn (metricIntegrand h u) (Ioi 0)) ∧
    (∀ u ≥ 0, ∀ r ≥ 0,
      incomingDeriv (metricQ h) h u r =
        (divRadius (fun s ↦ metricG h u s - metricQ h u s) r / 2) *
          (h u r - radialAvg (h u) r))

/-- Unfolding equivalence for `IsReducedESFSolution`. -/
@[simp, grind =]
theorem isReducedESFSolution_iff (h : ℝ → ℝ → ℝ) :
    IsReducedESFSolution h ↔
      ContDiffOn ℝ 1 (Function.uncurry h) (Ici 0 ×ˢ Ici 0) ∧
        (∀ u ≥ 0, IntegrableOn (metricIntegrand h u) (Ioi 0)) ∧
        (∀ u ≥ 0, ∀ r ≥ 0,
          incomingDeriv (metricQ h) h u r =
            (divRadius (fun s ↦ metricG h u s - metricQ h u s) r / 2) *
              (h u r - radialAvg (h u) r)) := Iff.rfl

/-- Full four-field classical solution predicate `(φ, h, g, q)` on `[0, ∞) × [0, ∞)` for the
reduced spherically symmetric Einstein–scalar-field system. -/
def IsFullReducedESFSolution (φ h g q : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry h) (Ici 0 ×ˢ Ici 0) ∧
    (∀ u ≥ 0, Tendsto (fun r ↦ r * φ u r) (𝓝[>] 0) (𝓝 0)) ∧
    (∀ u ≥ 0, ∀ r ≥ 0, derivWithin (fun r' ↦ r' * φ u r') (Ici 0) r = h u r) ∧
    (∀ u ≥ 0, IntegrableOn (metricIntegrand h u) (Ioi 0) ∧
      ∀ r ≥ 0, g u r = metricG h u r) ∧
    (∀ u ≥ 0, ∀ r ≥ 0, q u r = radialAvg (g u) r) ∧
    (∀ u ≥ 0, ∀ r ≥ 0,
      incomingDeriv q h u r =
        (divRadius (fun s ↦ g u s - q u s) r / 2) * (h u r - radialAvg (h u) r))

/-- Unfolding equivalence for `IsFullReducedESFSolution`. -/
@[simp, grind =]
theorem isFullReducedESFSolution_iff (φ h g q : ℝ → ℝ → ℝ) :
    IsFullReducedESFSolution φ h g q ↔
      ContDiffOn ℝ 1 (Function.uncurry h) (Ici 0 ×ˢ Ici 0) ∧
        (∀ u ≥ 0, Tendsto (fun r ↦ r * φ u r) (𝓝[>] 0) (𝓝 0)) ∧
        (∀ u ≥ 0, ∀ r ≥ 0, derivWithin (fun r' ↦ r' * φ u r') (Ici 0) r = h u r) ∧
        (∀ u ≥ 0, IntegrableOn (metricIntegrand h u) (Ioi 0) ∧
          ∀ r ≥ 0, g u r = metricG h u r) ∧
        (∀ u ≥ 0, ∀ r ≥ 0, q u r = radialAvg (g u) r) ∧
        (∀ u ≥ 0, ∀ r ≥ 0,
          incomingDeriv q h u r =
            (divRadius (fun s ↦ g u s - q u s) r / 2) * (h u r - radialAvg (h u) r)) := Iff.rfl

/-- Equivalence between `IsReducedESFSolution h` and `IsFullReducedESFSolution` when
`φ u r = radialAvg (h u) r`, `g = metricG h`, and `q = metricQ h`. -/
theorem isFullReducedESFSolution_iff_of_canonical (h : ℝ → ℝ → ℝ) :
    IsFullReducedESFSolution (fun u r ↦ radialAvg (h u) r) h (metricG h) (metricQ h) ↔
      IsReducedESFSolution h := by
  refine ⟨fun ⟨hc, _, _, hg, _, hpde⟩ ↦ ⟨hc, fun u hu ↦ (hg u hu).1, hpde⟩, ?_⟩
  rintro ⟨hc, hint, hpde⟩
  refine ⟨hc, ?_, ?_, fun u hu ↦ ⟨hint u hu, fun _ _ ↦ rfl⟩, fun _ _ _ _ ↦ rfl, hpde⟩
  · intro u hu
    have hslice : ContinuousOn (h u) (Ici 0) :=
      hc.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hr ↦ ⟨hu, hr⟩
    have hmul : ContinuousWithinAt (fun r ↦ r * radialAvg (h u) r) (Ici 0) 0 :=
      continuousWithinAt_id.mul ((continuousOn_radialAvg_Ici hslice) 0 self_mem_Ici)
    simp only [ContinuousWithinAt, zero_mul] at hmul
    exact hmul.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  · intro u hu r hr
    have hslice : ContDiffOn ℝ 1 (h u) (Ici 0) :=
      hc.comp ((contDiff_const.prodMk contDiff_id).of_le le_top).contDiffOn
        fun _ hs ↦ ⟨hu, hs⟩
    have hid : HasDerivWithinAt (fun r' : ℝ ↦ r') 1 (Ici 0) r :=
      (hasDerivWithinAt_id r (Ici 0)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) rfl
    have hprod := hid.mul (hasDerivWithinAt_radialAvg_Ici hslice hr)
    have hval : 1 * radialAvg (h u) r +
        r * (if r = 0 then derivWithin (h u) (Ici 0) 0 / 2 else
          (h u r - radialAvg (h u) r) / r) = h u r := by
      by_cases hr0 : r = 0
      · subst hr0; simp
      · simp only [hr0, ↓reduceIte, one_mul, mul_div_cancel₀ _ hr0, add_sub_cancel]
    rw [hval] at hprod
    exact hprod.derivWithin (uniqueDiffOn_Ici 0 r hr)

/-- Single step of the linearized iteration: `hn1` solves the linear transport equation along the
incoming characteristics of `hn` with initial data `h₀` at `u = 0`. -/
def IsLinearizedStep (h₀ : ℝ → ℝ) (hn hn1 : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry hn1) (Ici 0 ×ˢ Ici 0) ∧
    (∀ r ≥ 0, hn1 0 r = h₀ r) ∧
    (∀ u ≥ 0, ∀ r ≥ 0,
      incomingDeriv (metricQ hn) hn1 u r -
        (divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2) * hn1 u r =
        -(divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2) *
          radialAvg (hn u) r)

/-- Unfolding equivalence for `IsLinearizedStep`. -/
@[simp, grind =]
theorem isLinearizedStep_iff (h₀ : ℝ → ℝ) (hn hn1 : ℝ → ℝ → ℝ) :
    IsLinearizedStep h₀ hn hn1 ↔
      ContDiffOn ℝ 1 (Function.uncurry hn1) (Ici 0 ×ˢ Ici 0) ∧
        (∀ r ≥ 0, hn1 0 r = h₀ r) ∧
        (∀ u ≥ 0, ∀ r ≥ 0,
          incomingDeriv (metricQ hn) hn1 u r -
            (divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2) * hn1 u r =
            -(divRadius (fun s ↦ metricG hn u s - metricQ hn u s) r / 2) *
              radialAvg (hn u) r) := Iff.rfl

/-- Sequence of linearized iteration solutions starting from initial data `h₀`. -/
def IsLinearizedSeq (h₀ : ℝ → ℝ) (seq : ℕ → ℝ → ℝ → ℝ) : Prop :=
  (∀ r ≥ 0, seq 0 0 r = h₀ r) ∧ ∀ n : ℕ, IsLinearizedStep h₀ (seq n) (seq (n + 1))

/-- Unfolding equivalence for `IsLinearizedSeq`. -/
@[simp, grind =]
theorem isLinearizedSeq_iff (h₀ : ℝ → ℝ) (seq : ℕ → ℝ → ℝ → ℝ) :
    IsLinearizedSeq h₀ seq ↔
      (∀ r ≥ 0, seq 0 0 r = h₀ r) ∧ ∀ n : ℕ, IsLinearizedStep h₀ (seq n) (seq (n + 1)) := Iff.rfl

/-- Bondi mass `M_B(u) = lim_{r → ∞} (r / 2)(1 - q(u, r))` at retarded time `u`. -/
noncomputable def bondiMassAt (h : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  limUnder atTop (fun r ↦ (r / 2) * (1 - metricQ h u r))

/-- Unconditional defining equation for `bondiMassAt`. -/
theorem bondiMassAt_def (h : ℝ → ℝ → ℝ) (u : ℝ) :
    bondiMassAt h u = limUnder atTop (fun r ↦ (r / 2) * (1 - metricQ h u r)) := rfl

/-- Predicate asserting that `h` has Bondi mass `m` at retarded time `u`. -/
def HasBondiMass (h : ℝ → ℝ → ℝ) (u m : ℝ) : Prop :=
  Tendsto (fun r ↦ (r / 2) * (1 - metricQ h u r)) atTop (𝓝 m)

/-- Unfolding equivalence for `HasBondiMass`. -/
@[simp, grind =]
theorem hasBondiMass_iff (h : ℝ → ℝ → ℝ) (u m : ℝ) :
    HasBondiMass h u m ↔ Tendsto (fun r ↦ (r / 2) * (1 - metricQ h u r)) atTop (𝓝 m) := Iff.rfl

/-- Predicate asserting that `h` has well-defined Bondi mass at all `u ≥ 0` converging to `m₁`. -/
def HasFinalBondiMass (h : ℝ → ℝ → ℝ) (m₁ : ℝ) : Prop :=
  (∀ u ≥ 0, ∃ m, HasBondiMass h u m) ∧ Tendsto (bondiMassAt h) atTop (𝓝 m₁)

/-- Unfolding equivalence for `HasFinalBondiMass`. -/
@[simp, grind =]
theorem hasFinalBondiMass_iff (h : ℝ → ℝ → ℝ) (m₁ : ℝ) :
    HasFinalBondiMass h m₁ ↔
      (∀ u ≥ 0, ∃ m, HasBondiMass h u m) ∧ Tendsto (bondiMassAt h) atTop (𝓝 m₁) := Iff.rfl

/-- Bondi–Christodoulou mass `M(u) = lim_{r → ∞} (r / 2)(1 - q(u, r) / g(u, r))`. -/
noncomputable def bcMassAt (h : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  limUnder atTop (fun r ↦ (r / 2) * (1 - metricQ h u r / metricG h u r))

/-- Unconditional defining equation for `bcMassAt`. -/
theorem bcMassAt_def (h : ℝ → ℝ → ℝ) (u : ℝ) :
    bcMassAt h u = limUnder atTop (fun r ↦ (r / 2) * (1 - metricQ h u r / metricG h u r)) := rfl

/-- Predicate asserting that `h` has Bondi–Christodoulou mass `m` at retarded time `u`. -/
def HasBCMass (h : ℝ → ℝ → ℝ) (u m : ℝ) : Prop :=
  Tendsto (fun r ↦ (r / 2) * (1 - metricQ h u r / metricG h u r)) atTop (𝓝 m)

/-- Unfolding equivalence for `HasBCMass`. -/
@[simp, grind =]
theorem hasBCMass_iff (h : ℝ → ℝ → ℝ) (u m : ℝ) :
    HasBCMass h u m ↔
      Tendsto (fun r ↦ (r / 2) * (1 - metricQ h u r / metricG h u r)) atTop (𝓝 m) := Iff.rfl

/-- Predicate asserting that `h` has well-defined Bondi–Christodoulou mass at all `u ≥ 0`
converging to `m₁` as `u → ∞`. -/
def HasFinalBCMass (h : ℝ → ℝ → ℝ) (m₁ : ℝ) : Prop :=
  (∀ u ≥ 0, ∃ m, HasBCMass h u m) ∧ Tendsto (bcMassAt h) atTop (𝓝 m₁)

/-- Unfolding equivalence for `HasFinalBCMass`. -/
@[simp, grind =]
theorem hasFinalBCMass_iff (h : ℝ → ℝ → ℝ) (m₁ : ℝ) :
    HasFinalBCMass h m₁ ↔
      (∀ u ≥ 0, ∃ m, HasBCMass h u m) ∧ Tendsto (bcMassAt h) atTop (𝓝 m₁) := Iff.rfl

/-- When `HasBondiMass h u m` holds, `bondiMassAt h u = m`. -/
theorem HasBondiMass.bondiMassAt_eq {h : ℝ → ℝ → ℝ} {u m : ℝ}
    (hm : HasBondiMass h u m) : bondiMassAt h u = m := hm.limUnder_eq

/-- When `HasBCMass h u m` holds, `bcMassAt h u = m`. -/
theorem HasBCMass.bcMassAt_eq {h : ℝ → ℝ → ℝ} {u m : ℝ}
    (hm : HasBCMass h u m) : bcMassAt h u = m := hm.limUnder_eq

/-- When `g(u, r) → 1` and `(r / 2)(1 - g(u, r)) → 0` as `r → ∞`, the Bondi–Christodoulou mass
equals the Bondi mass. -/
theorem hasBCMass_iff_hasBondiMass {h : ℝ → ℝ → ℝ} {u m : ℝ}
    (hg1 : Tendsto (metricG h u) atTop (𝓝 1))
    (hg0 : Tendsto (fun r ↦ (r / 2) * (1 - metricG h u r)) atTop (𝓝 0)) :
    HasBCMass h u m ↔ HasBondiMass h u m := by
  have hg_ne : ∀ᶠ r in atTop, metricG h u r ≠ 0 := hg1.eventually_ne one_ne_zero
  constructor
  · intro hbc
    have hcomb := (hg1.mul hbc).add hg0
    rw [one_mul, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hg_ne] with r hr
    field_simp [hr]; ring
  · intro hb
    have hcomb := (hg1.inv₀ one_ne_zero).mul (hb.sub hg0)
    rw [inv_one, one_mul, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hg_ne] with r hr
    field_simp [hr]; ring

/-- The Bondi metric coefficient `metricG` is strictly positive everywhere. -/
theorem metricG_pos (h : ℝ → ℝ → ℝ) (u r : ℝ) : 0 < metricG h u r := Real.exp_pos _

private lemma metricIntegrand_nonneg {h : ℝ → ℝ → ℝ} {u r : ℝ} (hr : 0 ≤ r) :
    0 ≤ metricIntegrand h u r := by
  by_cases hr0 : r = 0
  · subst hr0; simp [metricIntegrand]
  · rw [metricIntegrand, divRadius_of_ne_zero hr0]
    exact div_nonneg (sq_nonneg _) hr

/-- For `r ≥ 0`, `metricG h u r ≤ 1`. -/
theorem metricG_le_one (h : ℝ → ℝ → ℝ) (u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    metricG h u r ≤ 1 := by
  rw [metricG, Real.exp_le_one_iff]
  have hint_nonneg : 0 ≤ ∫ r' in Ioi r, metricIntegrand h u r' :=
    setIntegral_nonneg measurableSet_Ioi fun r' hr' ↦ metricIntegrand_nonneg (hr.trans hr'.le)
  nlinarith [Real.pi_pos]

/-- When `metricIntegrand h u` is integrable on `(0, ∞)`, `r ↦ metricG h u r` is monotone
increasing on `[0, ∞)`. -/
theorem monotoneOn_metricG {h : ℝ → ℝ → ℝ} {u : ℝ}
    (hint : IntegrableOn (metricIntegrand h u) (Ioi 0)) :
    MonotoneOn (metricG h u) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  rw [metricG, metricG, Real.exp_le_exp]
  have hmono := setIntegral_mono_set (hint.mono_set (Ioi_subset_Ioi hr₁))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hr' ↦
      metricIntegrand_nonneg (hr₁.trans hr'.le))
    (ae_of_all volume fun _ hx ↦ Ioi_subset_Ioi hle hx)
  nlinarith [Real.pi_pos]

/-- When `metricIntegrand h u` is integrable on `(0, ∞)`, `metricQ h u r ≤ metricG h u r` for all
`r ≥ 0`. -/
theorem metricQ_le_metricG {h : ℝ → ℝ → ℝ} {u r : ℝ}
    (hint : IntegrableOn (metricIntegrand h u) (Ioi 0)) (hr : 0 ≤ r) :
    metricQ h u r ≤ metricG h u r :=
  radialAvg_le_of_monotoneOn (monotoneOn_metricG hint) hr

/-! ### Concrete non-degenerate intended-domain initial-data witness -/

/-- Concrete algebraically decaying initial data `r ↦ η / (1 + r)²` on `[0, ∞)`. -/
noncomputable def sampleInitialData (η r : ℝ) : ℝ := η / (1 + r) ^ 2

/-- Unconditional defining equation for `sampleInitialData`. -/
theorem sampleInitialData_def (η r : ℝ) : sampleInitialData η r = η / (1 + r) ^ 2 := rfl

/-- `sampleInitialData η` is continuously differentiable on `[0, ∞)`. -/
theorem contDiffOn_sampleInitialData (η : ℝ) : ContDiffOn ℝ 1 (sampleInitialData η) (Ici 0) := by
  refine contDiffOn_const.div ?_ fun _ hr ↦ pow_ne_zero 2 (by linarith [mem_Ici.mp hr])
  exact ((contDiff_const.add contDiff_id).pow 2).of_le le_top |>.contDiffOn

/-- Derivative within `[0, ∞)` of `sampleInitialData η` at `r ≥ 0`. -/
theorem derivWithin_sampleInitialData (η : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    derivWithin (sampleInitialData η) (Ici 0) r = -2 * η / (1 + r) ^ 3 := by
  have h1r : 1 + r ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 r := (hasDerivAt_id r).const_add 1
  have hden : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 2) (2 * (1 + r)) r := by
    simpa [sq, two_mul] using h1.fun_mul h1
  have hdiv := (hasDerivAt_const r η).div hden (pow_ne_zero 2 h1r)
  have heq : (0 * (1 + r) ^ 2 - η * (2 * (1 + r))) / ((1 + r) ^ 2) ^ 2 =
      -2 * η / (1 + r) ^ 3 := by field_simp [h1r]; ring
  rw [heq] at hdiv
  exact hdiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 r hr)

private lemma sampleInitialData_slice_le_of_mul {ε η b c r : ℝ}
    (hη : 0 < η) (hb : 0 ≤ b) (hr : 0 ≤ r) (hc0 : 0 ≤ c)
    (hp0 : 0 ≤ ε) (hp2 : ε ≤ 2) (h1p3 : 1 + ε ≤ 3) (hdiv : 1 + r / b ≤ c * (1 + r)) :
    initSlicePointwise ε (sampleInitialData η) b r ≤ c ^ ε * η + c ^ (1 + ε) * (2 * b * η) := by
  have h1r : 1 ≤ 1 + r := by linarith
  have hrb : 0 ≤ 1 + r / b := add_nonneg zero_le_one (div_nonneg hr hb)
  have hpow1 : (1 + r / b) ^ ε ≤ c ^ ε * (1 + r) ^ 2 := by
    calc (1 + r / b) ^ ε ≤ (c * (1 + r)) ^ ε := Real.rpow_le_rpow hrb hdiv hp0
      _ = c ^ ε * (1 + r) ^ ε := Real.mul_rpow hc0 (by linarith)
      _ ≤ c ^ ε * (1 + r) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1r hp2) (by positivity)
      _ = c ^ ε * (1 + r) ^ 2 := by norm_num
  have hpow2 : (1 + r / b) ^ (1 + ε) ≤ c ^ (1 + ε) * (1 + r) ^ 3 := by
    calc (1 + r / b) ^ (1 + ε) ≤ (c * (1 + r)) ^ (1 + ε) := Real.rpow_le_rpow hrb hdiv (by linarith)
      _ = c ^ (1 + ε) * (1 + r) ^ (1 + ε) := Real.mul_rpow hc0 (by linarith)
      _ ≤ c ^ (1 + ε) * (1 + r) ^ (3 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1r h1p3) (by positivity)
      _ = c ^ (1 + ε) * (1 + r) ^ 3 := by norm_num
  have habs0 : |sampleInitialData η r| = η / (1 + r) ^ 2 := by
    rw [sampleInitialData_def, abs_of_pos (div_pos hη (by positivity))]
  have habs1 : |b * derivWithin (sampleInitialData η) (Ici 0) r| = 2 * b * η / (1 + r) ^ 3 := by
    rw [derivWithin_sampleInitialData η hr,
      show b * (-2 * η / (1 + r) ^ 3) = -(2 * b * η / (1 + r) ^ 3) from by ring,
      abs_neg, abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
  rw [initSlicePointwise_def, habs0, habs1]
  have ht1 : (1 + r / b) ^ ε * (η / (1 + r) ^ 2) ≤ c ^ ε * η := by
    calc (1 + r / b) ^ ε * (η / (1 + r) ^ 2)
        ≤ (c ^ ε * (1 + r) ^ 2) * (η / (1 + r) ^ 2) := by gcongr
      _ = c ^ ε * η := by field_simp
  have ht2 : (1 + r / b) ^ (1 + ε) * (2 * b * η / (1 + r) ^ 3) ≤ c ^ (1 + ε) * (2 * b * η) := by
    calc (1 + r / b) ^ (1 + ε) * (2 * b * η / (1 + r) ^ 3)
        ≤ (c ^ (1 + ε) * (1 + r) ^ 3) * (2 * b * η / (1 + r) ^ 3) := by gcongr
      _ = c ^ (1 + ε) * (2 * b * η) := by field_simp
  exact add_le_add ht1 ht2

private lemma sampleInitialData_slice_le {ε η b r : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (hb : 0 < b) (hr : 0 ≤ r) :
    initSlicePointwise ε (sampleInitialData η) b r ≤
      (1 + b⁻¹) ^ ε * η + (1 + b⁻¹) ^ (1 + ε) * (2 * b * η) := by
  refine sampleInitialData_slice_le_of_mul hη hb.le hr (by positivity) hε₀.le
    (by linarith) (by linarith) ?_
  have hdiff : (1 + b⁻¹) * (1 + r) - (1 + r / b) = b⁻¹ + r := by field_simp [hb.ne']; ring
  linarith [inv_pos.mpr hb]

/-- For `0 < ε < 1` and `η > 0`, `0 < initInfNorm ε (sampleInitialData η)`. -/
theorem initInfNorm_sampleInitialData_pos {ε η : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) :
    0 < initInfNorm ε (sampleInitialData η) := by
  refine hη.trans_le (le_csInf ⟨initScaleNorm ε (sampleInitialData η) 1, 1, zero_lt_one, rfl⟩ ?_)
  rintro _ ⟨b, hb, rfl⟩
  have hbdd : BddAbove { w | ∃ r ≥ 0, w = initSlicePointwise ε (sampleInitialData η) b r } :=
    ⟨(1 + b⁻¹) ^ ε * η + (1 + b⁻¹) ^ (1 + ε) * (2 * b * η),
      fun _ ⟨_, hr, hw⟩ ↦ hw ▸ sampleInitialData_slice_le hε₀ hε₁ hη hb hr⟩
  have h0 : η ≤ initSlicePointwise ε (sampleInitialData η) b 0 := by
    rw [initSlicePointwise_def, sampleInitialData_def, derivWithin_sampleInitialData η le_rfl]
    simp only [zero_div, add_zero, Real.one_rpow, pow_two, mul_one, div_one, one_mul, one_pow]
    rw [show b * (-2 * η) = -(2 * b * η) from by ring, abs_neg, abs_of_pos hη,
      abs_of_pos (by positivity)]
    linarith [mul_pos hb hη]
  exact h0.trans (le_csSup hbdd ⟨0, le_rfl, rfl⟩)

/-- For `0 < ε < 1` and `0 < η < δ / 3`, `initInfNorm ε (sampleInitialData η) < δ`. -/
theorem initInfNorm_sampleInitialData_lt {ε η δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη₀ : 0 < η) (hηδ : η < δ / 3) :
    initInfNorm ε (sampleInitialData η) < δ := by
  have hbdd : BddBelow { v | ∃ b > 0, v = initScaleNorm ε (sampleInitialData η) b } :=
    ⟨0, fun _ ⟨_, hb, hv⟩ ↦ hv ▸ initScaleNorm_nonneg ε (sampleInitialData η) hb.le⟩
  have hle1 : initInfNorm ε (sampleInitialData η) ≤ initScaleNorm ε (sampleInitialData η) 1 :=
    csInf_le hbdd ⟨1, zero_lt_one, rfl⟩
  have hs1 : initScaleNorm ε (sampleInitialData η) 1 ≤ 3 * η := by
    refine csSup_le ⟨initSlicePointwise ε (sampleInitialData η) 1 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hle := sampleInitialData_slice_le_of_mul hη₀ zero_le_one hr zero_le_one hε₀.le
      (by linarith) (by linarith) (by rw [div_one, one_mul])
    simp only [Real.one_rpow, one_mul, mul_one] at hle
    linarith
  linarith

/-- Joint non-vacuity and smallness witness: for `0 < ε < 1` and `0 < η < δ / 3`,
`0 < initInfNorm ε (sampleInitialData η) < δ`. -/
theorem initInfNorm_sampleInitialData_mem_Ioo {ε η δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη₀ : 0 < η) (hηδ : η < δ / 3) :
    0 < initInfNorm ε (sampleInitialData η) ∧ initInfNorm ε (sampleInitialData η) < δ :=
  ⟨initInfNorm_sampleInitialData_pos hε₀ hε₁ hη₀,
    initInfNorm_sampleInitialData_lt hε₀ hε₁ hη₀ hηδ⟩

/-- For `0 < ε < 1` and `0 < η < δ / 3`, `sampleInitialData η` satisfies `HasSmallInitData`. -/
theorem hasSmallInitData_sampleInitialData {ε η δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη₀ : 0 < η) (hηδ : η < δ / 3) :
    HasSmallInitData ε δ (sampleInitialData η) := by
  refine ⟨1, zero_lt_one,
    ⟨(1 + (1 : ℝ)⁻¹) ^ ε * η + (1 + (1 : ℝ)⁻¹) ^ (1 + ε) * (2 * 1 * η),
      fun _ ⟨_, hr, hv⟩ ↦ hv ▸ sampleInitialData_slice_le hε₀ hε₁ hη₀ zero_lt_one hr⟩, ?_⟩
  have hs1 : initScaleNorm ε (sampleInitialData η) 1 ≤ 3 * η := by
    refine csSup_le ⟨initSlicePointwise ε (sampleInitialData η) 1 0, 0, le_rfl, rfl⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    have hle := sampleInitialData_slice_le_of_mul hη₀ zero_le_one hr zero_le_one hε₀.le
      (by linarith) (by linarith) (by rw [div_one, one_mul])
    simp only [Real.one_rpow, one_mul, mul_one] at hle
    linarith
  linarith

/-- For any `a > 0`, `0 < ε < 1`, and `η > 0`, `(u, r) ↦ sampleInitialData η (a * (u + r))`
belongs to the weighted space `X`. -/
theorem inSpaceX_sampleInitialData_comp_mul {ε η a : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hη : 0 < η) (ha : 0 < a) :
    InSpaceX ε (fun u r ↦ sampleInitialData η (a * (u + r))) :=
  inSpaceX_comp_mul_of_bddAbove ha (contDiffOn_sampleInitialData η)
    ⟨(1 + a⁻¹) ^ ε * η + (1 + a⁻¹) ^ (1 + ε) * (2 * a * η),
      fun _ ⟨_, hr, hv⟩ ↦ hv ▸ sampleInitialData_slice_le hε₀ hε₁ hη ha hr⟩

end Papers.arxiv_2404_19493
