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

public import Papers.arxiv_2404_19493.IterationAndEquicontinuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Perturbation ODE and `A₁..A₄` Estimates for Radial Derivatives

Derives the characteristic perturbation ODE `\eqref{psiU}` and uniform bounds for `A₁`, `A₂`, and
`A₄` along the linearized iteration sequence inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `stepPerturbA1`, `stepPerturbA2`, `stepPerturbA3`, `stepPerturbA4`, `derivLipConstC9`
- `hasDerivAt_derivWithin_linearizedStep_along_char`,
  `derivWithin_linearizedStep_diff_char_integral`
- `abs_stepPerturbA1_le`, `abs_stepPerturbA2_le`, `abs_stepPerturbA4_le`,
  `continuousOn_stepPerturbSum`

## Source correspondence

Formalizes lines 711–795 (`\eqref{psi}`–`\eqref{psiU}`) in Section 3 of Chuxiao Liu and Xiao Zhang,
*Spherically symmetric Einstein-scalar-field equations for slowly particle-like decaying null
infinity*, `sesf-lz241221-final.tex` (`arXiv:2404.19493v1`,
`CC0 1.0`), under standard Lean axioms.

-/

public section

namespace Papers.arxiv_2404_19493

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

/-! ### Mean value helper and characteristic perturbation ODE (`\eqref{psiU}`) -/

/-- Mean value difference estimate on `[a, b]` from interior derivative bounds. -/
theorem abs_sub_le_of_continuousOn_of_hasDerivAt {f f' : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ r ∈ Ioo a b, HasDerivAt f (f' r) r) (hbd : ∀ r ∈ Ioo a b, |f' r| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hderiv
    have hdiff : 0 < b - a := sub_pos.mpr hlt
    rw [← div_mul_cancel₀ (f b - f a) hdiff.ne', abs_mul, abs_of_pos hdiff, ← hslope]
    exact mul_le_mul_of_nonneg_right (hbd c hc) hdiff.le

/-- Perturbation term `A₁` in `\eqref{psiU}`. -/
noncomputable def stepPerturbA1 (hn hn1 : ℝ → ℝ → ℝ) (u₁ r₁ r₂ u : ℝ) : ℝ :=
  derivWithin (hn1 u) (Ici 0) (incomingChar hn u₁ r₂ u) *
    (derivWithin (metricQ hn u) (Ici 0) (incomingChar hn u₁ r₁ u) -
      derivWithin (metricQ hn u) (Ici 0) (incomingChar hn u₁ r₂ u))

/-- Unconditional defining equation for `stepPerturbA1`. -/
theorem stepPerturbA1_def (hn hn1 : ℝ → ℝ → ℝ) (u₁ r₁ r₂ u : ℝ) :
    stepPerturbA1 hn hn1 u₁ r₁ r₂ u =
      derivWithin (hn1 u) (Ici 0) (incomingChar hn u₁ r₂ u) *
        (derivWithin (metricQ hn u) (Ici 0) (incomingChar hn u₁ r₁ u) -
          derivWithin (metricQ hn u) (Ici 0) (incomingChar hn u₁ r₂ u)) := by
  rw [stepPerturbA1]

/-- Perturbation term `A₂` in `\eqref{psiU}`. -/
noncomputable def stepPerturbA2 (hn hn1 : ℝ → ℝ → ℝ) (u₁ r₁ r₂ u : ℝ) : ℝ :=
  (1 / 2) * (metricQSecondDerivFormula hn u (incomingChar hn u₁ r₁ u) *
      (hn1 u (incomingChar hn u₁ r₁ u) - radialAvg (hn1 u) (incomingChar hn u₁ r₁ u)) -
    metricQSecondDerivFormula hn u (incomingChar hn u₁ r₂ u) *
      (hn1 u (incomingChar hn u₁ r₂ u) - radialAvg (hn1 u) (incomingChar hn u₁ r₂ u)))

/-- Unconditional defining equation for `stepPerturbA2`. -/
theorem stepPerturbA2_def (hn hn1 : ℝ → ℝ → ℝ) (u₁ r₁ r₂ u : ℝ) :
    stepPerturbA2 hn hn1 u₁ r₁ r₂ u =
      (1 / 2) * (metricQSecondDerivFormula hn u (incomingChar hn u₁ r₁ u) *
          (hn1 u (incomingChar hn u₁ r₁ u) - radialAvg (hn1 u) (incomingChar hn u₁ r₁ u)) -
        metricQSecondDerivFormula hn u (incomingChar hn u₁ r₂ u) *
          (hn1 u (incomingChar hn u₁ r₂ u) - radialAvg (hn1 u) (incomingChar hn u₁ r₂ u))) := by
  rw [stepPerturbA2]

/-- Perturbation term `A₃` in `\eqref{psiU}`. -/
noncomputable def stepPerturbA3 (hn hn1 : ℝ → ℝ → ℝ) (u₁ r₁ r₂ u : ℝ) : ℝ :=
  (1 / 2) * (metricQSecondDerivFormula hn u (incomingChar hn u₁ r₁ u) *
      (radialAvg (hn1 u) (incomingChar hn u₁ r₁ u) -
        radialAvg (hn u) (incomingChar hn u₁ r₁ u)) -
    metricQSecondDerivFormula hn u (incomingChar hn u₁ r₂ u) *
      (radialAvg (hn1 u) (incomingChar hn u₁ r₂ u) -
        radialAvg (hn u) (incomingChar hn u₁ r₂ u)))

/-- Unconditional defining equation for `stepPerturbA3`. -/
theorem stepPerturbA3_def (hn hn1 : ℝ → ℝ → ℝ) (u₁ r₁ r₂ u : ℝ) :
    stepPerturbA3 hn hn1 u₁ r₁ r₂ u =
      (1 / 2) * (metricQSecondDerivFormula hn u (incomingChar hn u₁ r₁ u) *
          (radialAvg (hn1 u) (incomingChar hn u₁ r₁ u) -
            radialAvg (hn u) (incomingChar hn u₁ r₁ u)) -
        metricQSecondDerivFormula hn u (incomingChar hn u₁ r₂ u) *
          (radialAvg (hn1 u) (incomingChar hn u₁ r₂ u) -
            radialAvg (hn u) (incomingChar hn u₁ r₂ u))) := by
  rw [stepPerturbA3]

/-- Perturbation term `A₄` in `\eqref{psiU}`. -/
noncomputable def stepPerturbA4 (hn : ℝ → ℝ → ℝ) (u₁ r₁ r₂ u : ℝ) : ℝ :=
  -(1 / 2) * (derivWithin (metricQ hn u) (Ici 0) (incomingChar hn u₁ r₁ u) *
      radialSlope hn u (incomingChar hn u₁ r₁ u) -
    derivWithin (metricQ hn u) (Ici 0) (incomingChar hn u₁ r₂ u) *
      radialSlope hn u (incomingChar hn u₁ r₂ u))

/-- Unconditional defining equation for `stepPerturbA4`. -/
theorem stepPerturbA4_def (hn : ℝ → ℝ → ℝ) (u₁ r₁ r₂ u : ℝ) :
    stepPerturbA4 hn u₁ r₁ r₂ u =
      -(1 / 2) * (derivWithin (metricQ hn u) (Ici 0) (incomingChar hn u₁ r₁ u) *
          radialSlope hn u (incomingChar hn u₁ r₁ u) -
        derivWithin (metricQ hn u) (Ici 0) (incomingChar hn u₁ r₂ u) *
          radialSlope hn u (incomingChar hn u₁ r₂ u)) := by
  rw [stepPerturbA4]

private lemma continuousOn_radialAvg_comp_char {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn h : ℝ → ℝ → ℝ} (hhn : InSpaceX ε h) (hh : InSpaceX ε hn) (u₁ r₁ : ℝ)
    (hr₁ : 0 ≤ r₁) :
    ContinuousOn (fun u ↦ radialAvg (hn u) (incomingChar h u₁ r₁ u)) (Icc 0 u₁) := by
  have hχ : Continuous (incomingChar h u₁ r₁) :=
    continuous_incomingChar_comp hε₀ hε₁ hhn continuous_const continuous_const continuous_id
  exact (continuousOn_radialAvg_slice hh).comp (continuous_id.prodMk hχ).continuousOn
    fun u hu ↦ ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr₁⟩

/-- Differentiability of `u ↦ ∂_r h_{n+1}(u, χ_n(u; r₁))` along an incoming characteristic. -/
theorem hasDerivAt_derivWithin_linearizedStep_along_char {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    {hn hn1 : ℝ → ℝ → ℝ} (hhn : InSpaceX ε hn) (hstep : IsLinearizedStep h₀ hn hn1)
    {u₁ r₁ : ℝ} (hr₁ : 0 ≤ r₁) :
    let χ := incomingChar hn u₁ r₁
    let g : ℝ → ℝ := fun u ↦ derivWithin (hn1 u) (Ici 0) (χ u)
    ContinuousOn g (Icc 0 u₁) ∧
      ∀ u ∈ Ioo 0 u₁, HasDerivAt g
        (2 * charCoeffP hn u (χ u) * g u + linearizedStepSourceF1 hn hn1 u (χ u)) u := by
  intro χ g
  have hχ_c : Continuous χ :=
    continuous_incomingChar_comp hε₀ hε₁ hhn continuous_const continuous_const continuous_id
  have hχ_mem : ∀ u ∈ Icc 0 u₁, (u, χ u) ∈ Ici 0 ×ˢ Ici 0 := fun u hu ↦
    ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr₁⟩
  have hg_cont : ContinuousOn g (Icc 0 u₁) := by
    have hdr_c : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (hn1 p.1) (Ici 0) p.2)
        (Ici 0 ×ˢ Ici 0) := by
      have hc1 := ((isLinearizedStep_iff _ _ _).mp hstep).1
      refine ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
        (hc1.fderivWithin ((uniqueDiffOn_Ici 0).prod (uniqueDiffOn_Ici 0))
          (by simp : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn).congr fun p hp ↦ ?_
      have hdf := (hc1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
      have h2 := (hdf.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2).hasFDerivWithinAt
        (fun r' (hr' : r' ∈ Ici 0) ↦ (⟨hp.1, hr'⟩ : (p.1, r') ∈ Ici 0 ×ˢ Ici 0))
          ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 p.2 hp.2)
      simpa [Function.comp_def, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.inr_apply] using h2
    exact hdr_c.comp (continuous_id.prodMk hχ_c).continuousOn hχ_mem
  refine ⟨hg_cont, fun u hu ↦ ?_⟩
  have hp_c : ContinuousOn (fun θ ↦ 2 * charCoeffP hn θ (χ θ)) (Icc 0 u₁) :=
    (continuousOn_const.mul (continuousOn_charCoeffP hε₀ hε₁ hhn)).comp
      (continuous_id.prodMk hχ_c).continuousOn hχ_mem
  have hF1_c : ContinuousOn (fun s ↦ linearizedStepSourceF1 hn hn1 s (χ s)) (Icc 0 u₁) := by
    have hmap : ContinuousOn (fun s ↦ (s, χ s)) (Icc 0 u₁) :=
      (continuous_id.prodMk hχ_c).continuousOn
    have hm := (continuousOn_metricQSecondDerivFormula hε₀ hε₁ hhn).comp hmap hχ_mem
    have hhn1 := ((isLinearizedStep_iff _ _ _).mp hstep).1.continuousOn.comp hmap hχ_mem
    have havg := continuousOn_radialAvg_comp_char hε₀ hε₁ hhn hhn u₁ r₁ hr₁
    have hcp := (continuousOn_charCoeffP hε₀ hε₁ hhn).comp hmap hχ_mem
    have hrsl := (continuousOn_radialSlope hhn).comp hmap hχ_mem
    exact (((continuousOn_const (c := (1 / 2 : ℝ))).mul hm).mul (hhn1.sub havg)).sub
      (hcp.mul hrsl) |>.congr fun _ _ ↦ by simp [linearizedStepSourceF1_def, uncurry, χ]
  let E : ℝ → ℝ := fun t ↦ Real.exp (∫ θ in (0 : ℝ)..t, 2 * charCoeffP hn θ (χ θ))
  have hE_c : ContinuousOn E (Icc 0 u₁) := by
    have hint_c : ContinuousOn (fun t ↦ ∫ θ in (0 : ℝ)..t, 2 * charCoeffP hn θ (χ θ))
        (Icc 0 u₁) := fun x hx ↦
      ((intervalIntegral.continuousOn_primitive_Icc (μ := volume) hp_c.integrableOn_Icc).congr
        fun y hy ↦ by
          rw [intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc]) x hx
    exact Real.continuous_exp.comp_continuousOn hint_c
  have hE_d : HasDerivAt E (2 * charCoeffP hn u (χ u) * E u) u := by
    have hint_d : HasDerivAt (fun t ↦ ∫ θ in (0 : ℝ)..t, 2 * charCoeffP hn θ (χ θ))
        (2 * charCoeffP hn u (χ u)) u :=
      intervalIntegral.integral_hasDerivAt_right
        ((hp_c.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc hu.1.le)
        ((hp_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
        (hp_c.continuousAt (Icc_mem_nhds hu.1 hu.2))
    simpa [E, mul_comm] using hint_d.exp
  let c₀ : ℝ := derivWithin h₀ (Ici 0) (χ 0)
  have hS_c : ContinuousOn (fun s ↦ linearizedStepSourceF1 hn hn1 s (χ s) / E s) (Icc 0 u₁) :=
    hF1_c.div hE_c fun _ _ ↦ (Real.exp_pos _).ne'
  have hI_d : HasDerivAt
      (fun t ↦ c₀ + ∫ s in (0 : ℝ)..t, linearizedStepSourceF1 hn hn1 s (χ s) / E s)
      (linearizedStepSourceF1 hn hn1 u (χ u) / E u) u := by
    have hint_d := intervalIntegral.integral_hasDerivAt_right
      ((hS_c.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc hu.1.le)
      ((hS_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hS_c.continuousAt (Icc_mem_nhds hu.1 hu.2))
    exact (hasDerivAt_const u c₀).add hint_d |>.congr_deriv (by simp)
  have heq : EqOn (fun t ↦ E t * (c₀ + ∫ s in (0 : ℝ)..t,
      linearizedStepSourceF1 hn hn1 s (χ s) / E s)) g (Icc 0 u₁) := by
    intro t ht
    have hχt := incomingChar_nonneg hε₀ hε₁ hhn ht.1 ht.2 hr₁
    have hrepr := derivWithin_linearizedStep_r_eq_integral hε₀ hε₁ hh₀ hhn hstep ht.1 hχt
    have hflow (θ : ℝ) :
        incomingChar hn t (incomingChar hn u₁ r₁ t) θ = incomingChar hn u₁ r₁ θ :=
      incomingChar_flow hε₀ hε₁ hhn u₁ r₁ t θ
    simp_rw [hflow] at hrepr
    have hE_ratio : ∀ s ∈ uIcc 0 t, E t / E s =
        Real.exp (∫ θ in s..t, 2 * charCoeffP hn θ (χ θ)) := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      dsimp only [E]; rw [← Real.exp_sub, Real.exp_eq_exp]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hp_c.mono (Icc_subset_Icc_right (hs.2.trans ht.2))).intervalIntegrable_of_Icc
          (μ := volume) hs.1)
        ((hp_c.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc (μ := volume) hs.2)
      linarith [hsp]
    dsimp only [g, χ]
    rw [hrepr, mul_add, mul_comm c₀ (E t), ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [← hE_ratio s hs]
    have hne : E s ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
  have hev : (fun t ↦ E t * (c₀ + ∫ s in (0 : ℝ)..t,
      linearizedStepSourceF1 hn hn1 s (χ s) / E s)) =ᶠ[𝓝 u] g :=
    eventually_of_mem (Icc_mem_nhds hu.1 hu.2) heq
  refine ((hE_d.mul hI_d).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hne : E u ≠ 0 := (Real.exp_pos _).ne'
  have hu_mem : u ∈ Icc 0 u₁ := Ioo_subset_Icc_self hu
  have hval : c₀ + ∫ s in (0 : ℝ)..u, linearizedStepSourceF1 hn hn1 s (χ s) / E s = g u / E u := by
    rw [← heq hu_mem]; field_simp [hne]
  rw [hval]; field_simp [hne]

/-- Exact characteristic integral formula for `∂_r h_{n+1}(u₁, r₁) - ∂_r h_{n+1}(u₁, r₂)` via
the perturbation terms `A₁ + A₂ + A₃ + A₄` (`\eqref{psiU}`). -/
theorem derivWithin_linearizedStep_diff_char_integral {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {h₀ : ℝ → ℝ} (hh₀ : ContDiffOn ℝ 1 h₀ (Ici 0))
    {hn hn1 : ℝ → ℝ → ℝ} (hhn : InSpaceX ε hn) (hstep : IsLinearizedStep h₀ hn hn1)
    {u₁ r₁ r₂ : ℝ} (hu₁ : 0 ≤ u₁) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    derivWithin (hn1 u₁) (Ici 0) r₁ - derivWithin (hn1 u₁) (Ici 0) r₂ =
      (derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₁ 0) -
          derivWithin h₀ (Ici 0) (incomingChar hn u₁ r₂ 0)) *
        Real.exp (∫ θ in (0 : ℝ)..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) +
      ∫ u in (0 : ℝ)..u₁,
        (stepPerturbA1 hn hn1 u₁ r₁ r₂ u + stepPerturbA2 hn hn1 u₁ r₁ r₂ u +
          stepPerturbA3 hn hn1 u₁ r₁ r₂ u + stepPerturbA4 hn u₁ r₁ r₂ u) *
        Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (incomingChar hn u₁ r₁ θ)) := by
  rcases eq_or_lt_of_le hu₁ with rfl | hu₁_pos
  · simp only [incomingChar_self, intervalIntegral.integral_same, Real.exp_zero, mul_one, add_zero]
    have h0 : EqOn (hn1 0) h₀ (Ici 0) := fun r hr ↦ ((isLinearizedStep_iff _ _ _).mp hstep).2.1 r hr
    rw [derivWithin_congr h0 (h0 hr₁), derivWithin_congr h0 (h0 hr₂)]
  · let χ₁ := incomingChar hn u₁ r₁; let χ₂ := incomingChar hn u₁ r₂
    let g₁ : ℝ → ℝ := fun u ↦ derivWithin (hn1 u) (Ici 0) (χ₁ u)
    let g₂ : ℝ → ℝ := fun u ↦ derivWithin (hn1 u) (Ici 0) (χ₂ u)
    let ψ : ℝ → ℝ := fun u ↦ g₁ u - g₂ u
    let E₁ : ℝ → ℝ := fun u ↦ Real.exp (∫ θ in (0 : ℝ)..u, 2 * charCoeffP hn θ (χ₁ θ))
    obtain ⟨hg1_c, hg1_d⟩ := hasDerivAt_derivWithin_linearizedStep_along_char hε₀ hε₁ hh₀ hhn
      hstep hr₁
    obtain ⟨hg2_c, hg2_d⟩ := hasDerivAt_derivWithin_linearizedStep_along_char hε₀ hε₁ hh₀ hhn
      hstep hr₂
    have hχ₁_c : Continuous χ₁ :=
      continuous_incomingChar_comp hε₀ hε₁ hhn continuous_const continuous_const continuous_id
    have hχ₁_mem : ∀ u ∈ Icc 0 u₁, (u, χ₁ u) ∈ Ici 0 ×ˢ Ici 0 := fun u hu ↦
      ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr₁⟩
    have hp_c : ContinuousOn (fun θ ↦ 2 * charCoeffP hn θ (χ₁ θ)) (Icc 0 u₁) :=
      (continuousOn_const.mul (continuousOn_charCoeffP hε₀ hε₁ hhn)).comp
        (continuous_id.prodMk hχ₁_c).continuousOn hχ₁_mem
    have hE_c : ContinuousOn E₁ (Icc 0 u₁) := by
      have hint_c : ContinuousOn (fun t ↦ ∫ θ in (0 : ℝ)..t, 2 * charCoeffP hn θ (χ₁ θ))
          (Icc 0 u₁) := fun x hx ↦
        ((intervalIntegral.continuousOn_primitive_Icc (μ := volume) hp_c.integrableOn_Icc).congr
          fun y hy ↦ by
            rw [intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc]) x hx
      exact Real.continuous_exp.comp_continuousOn hint_c
    let A : ℝ → ℝ := fun u ↦
      stepPerturbA1 hn hn1 u₁ r₁ r₂ u + stepPerturbA2 hn hn1 u₁ r₁ r₂ u +
        stepPerturbA3 hn hn1 u₁ r₁ r₂ u + stepPerturbA4 hn u₁ r₁ r₂ u
    have hA_eq : ∀ u ∈ Icc 0 u₁,
        2 * (charCoeffP hn u (χ₁ u) - charCoeffP hn u (χ₂ u)) * g₂ u +
          (linearizedStepSourceF1 hn hn1 u (χ₁ u) - linearizedStepSourceF1 hn hn1 u (χ₂ u)) =
        A u := fun u hu ↦ by
      have hχ₁ := incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr₁
      have hχ₂ := incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr₂
      have hc1 := charCoeffP_eq_derivWithin hε₀ hε₁ hhn hu.1 hχ₁
      have hc2 := charCoeffP_eq_derivWithin hε₀ hε₁ hhn hu.1 hχ₂
      simp only [A, stepPerturbA1, stepPerturbA2, stepPerturbA3, stepPerturbA4,
        linearizedStepSourceF1_def, g₂]
      rw [hc1, hc2]; ring
    have hΦ_d : ∀ u ∈ Ioo 0 u₁, HasDerivAt (fun t ↦ ψ t / E₁ t) (A u / E₁ u) u := fun u hu ↦ by
      have hψ_d := (hg1_d u hu).sub (hg2_d u hu)
      have hE_d : HasDerivAt E₁ (2 * charCoeffP hn u (χ₁ u) * E₁ u) u := by
        have hint_d := intervalIntegral.integral_hasDerivAt_right
          ((hp_c.mono (Icc_subset_Icc_right hu.2.le)).intervalIntegrable_of_Icc hu.1.le)
          ((hp_c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
          (hp_c.continuousAt (Icc_mem_nhds hu.1 hu.2))
        simpa [E₁, mul_comm] using hint_d.exp
      refine (hψ_d.div hE_d (Real.exp_pos _).ne').congr_deriv ?_
      have hne : E₁ u ≠ 0 := (Real.exp_pos _).ne'
      have heq := hA_eq u (Ioo_subset_Icc_self hu)
      dsimp only [ψ, g₁, g₂, χ₁, χ₂] at heq ⊢
      simp only [Pi.sub_apply]
      field_simp [hne]; linarith
    have hχ₂_c : Continuous χ₂ :=
      continuous_incomingChar_comp hε₀ hε₁ hhn continuous_const continuous_const continuous_id
    have hχ₂_mem : ∀ u ∈ Icc 0 u₁, (u, χ₂ u) ∈ Ici 0 ×ˢ Ici 0 := fun u hu ↦
      ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr₂⟩
    have hA_c : ContinuousOn A (Icc 0 u₁) := by
      have hcp₁ := (continuousOn_charCoeffP hε₀ hε₁ hhn).comp
        (continuous_id.prodMk hχ₁_c).continuousOn hχ₁_mem
      have hcp₂ := (continuousOn_charCoeffP hε₀ hε₁ hhn).comp
        (continuous_id.prodMk hχ₂_c).continuousOn hχ₂_mem
      have hF1_c (r' : ℝ) (hr' : 0 ≤ r') :
          ContinuousOn (fun u ↦ linearizedStepSourceF1 hn hn1 u (incomingChar hn u₁ r' u))
            (Icc 0 u₁) := by
        have hχ : Continuous (incomingChar hn u₁ r') :=
          continuous_incomingChar_comp hε₀ hε₁ hhn continuous_const continuous_const continuous_id
        have hmem : ∀ u ∈ Icc 0 u₁, (u, incomingChar hn u₁ r' u) ∈ Ici 0 ×ˢ Ici 0 := fun u hu ↦
          ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr'⟩
        have hmap : ContinuousOn (fun u ↦ (u, incomingChar hn u₁ r' u)) (Icc 0 u₁) :=
          (continuous_id.prodMk hχ).continuousOn
        have hm := (continuousOn_metricQSecondDerivFormula hε₀ hε₁ hhn).comp hmap hmem
        have hhn1 := ((isLinearizedStep_iff _ _ _).mp hstep).1.continuousOn.comp hmap hmem
        have havg := continuousOn_radialAvg_comp_char hε₀ hε₁ hhn hhn u₁ r' hr'
        have hcp := (continuousOn_charCoeffP hε₀ hε₁ hhn).comp hmap hmem
        have hrsl := (continuousOn_radialSlope hhn).comp hmap hmem
        exact (((continuousOn_const (c := (1 / 2 : ℝ))).mul hm).mul (hhn1.sub havg)).sub
          (hcp.mul hrsl) |>.congr fun _ _ ↦ by simp [linearizedStepSourceF1_def, uncurry]
      have hlhs_c : ContinuousOn (fun u ↦
          2 * (charCoeffP hn u (χ₁ u) - charCoeffP hn u (χ₂ u)) * g₂ u +
            (linearizedStepSourceF1 hn hn1 u (χ₁ u) - linearizedStepSourceF1 hn hn1 u (χ₂ u)))
          (Icc 0 u₁) :=
        ((continuousOn_const.mul (hcp₁.sub hcp₂)).mul hg2_c).add
          ((hF1_c r₁ hr₁).sub (hF1_c r₂ hr₂))
      exact hlhs_c.congr fun u hu ↦ (hA_eq u hu).symm
    have hΦ_c : ContinuousOn (fun t ↦ ψ t / E₁ t) (Icc 0 u₁) :=
      (hg1_c.sub hg2_c).div hE_c fun _ _ ↦ (Real.exp_pos _).ne'
    have hS_c : ContinuousOn (fun u ↦ A u / E₁ u) (Icc 0 u₁) :=
      hA_c.div hE_c fun _ _ ↦ (Real.exp_pos _).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu₁_pos hΦ_d
      (hS_c.intervalIntegrable_of_Icc hu₁_pos.le)
      ((hΦ_c 0 (left_mem_Icc.mpr hu₁_pos.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hu₁_pos) Ioo_subset_Icc_self)))
      ((hΦ_c u₁ (right_mem_Icc.mpr hu₁_pos.le)).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hu₁_pos) Ioo_subset_Icc_self)))
    have hE0 : E₁ 0 = 1 := by simp [E₁]
    have hψ1 : ψ u₁ = derivWithin (hn1 u₁) (Ici 0) r₁ - derivWithin (hn1 u₁) (Ici 0) r₂ := by
      simp [ψ, g₁, g₂, χ₁, χ₂, incomingChar_self]
    have hψ0 : ψ 0 = derivWithin h₀ (Ici 0) (χ₁ 0) - derivWithin h₀ (Ici 0) (χ₂ 0) := by
      have h0 : EqOn (hn1 0) h₀ (Ici 0) :=
        fun r hr ↦ ((isLinearizedStep_iff _ _ _).mp hstep).2.1 r hr
      dsimp only [ψ, g₁, g₂]
      rw [derivWithin_congr h0 (h0 (incomingChar_nonneg hε₀ hε₁ hhn le_rfl hu₁ hr₁)),
        derivWithin_congr h0 (h0 (incomingChar_nonneg hε₀ hε₁ hhn le_rfl hu₁ hr₂))]
    have hE_ratio : ∀ u ∈ uIcc 0 u₁, E₁ u₁ / E₁ u =
        Real.exp (∫ θ in u..u₁, 2 * charCoeffP hn θ (χ₁ θ)) := fun u hu ↦ by
      rw [uIcc_of_le hu₁] at hu
      dsimp only [E₁]; rw [← Real.exp_sub, Real.exp_eq_exp]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hp_c.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc (μ := volume) hu.1)
        ((hp_c.mono (Icc_subset_Icc_left hu.1)).intervalIntegrable_of_Icc (μ := volume) hu.2)
      linarith [hsp]
    have hne1 : E₁ u₁ ≠ 0 := (Real.exp_pos _).ne'
    have hmul : ψ u₁ = ψ 0 * E₁ u₁ + E₁ u₁ * ∫ u in (0 : ℝ)..u₁, A u / E₁ u := by
      dsimp only at hftc; rw [hE0, div_one] at hftc
      have h1 : ψ u₁ / E₁ u₁ = ψ 0 + ∫ u in (0 : ℝ)..u₁, A u / E₁ u := by linarith
      calc ψ u₁ = E₁ u₁ * (ψ u₁ / E₁ u₁) := by field_simp [hne1]
        _ = ψ 0 * E₁ u₁ + E₁ u₁ * ∫ u in (0 : ℝ)..u₁, A u / E₁ u := by rw [h1]; ring
    rw [← hψ1, hmul, hψ0, ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [← hE_ratio u hu]; dsimp only [A]; ring

/-- Joint continuity of the total perturbation sum `A₁ + A₂ + A₃ + A₄` on `[0, u₁]`. -/
theorem continuousOn_stepPerturbSum {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hn1 : ℝ → ℝ → ℝ} (hhn : InSpaceX ε hn) (hhn1 : InSpaceX ε hn1)
    {u₁ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    ContinuousOn (fun u ↦
      stepPerturbA1 hn hn1 u₁ r₁ r₂ u + stepPerturbA2 hn hn1 u₁ r₁ r₂ u +
        stepPerturbA3 hn hn1 u₁ r₁ r₂ u + stepPerturbA4 hn u₁ r₁ r₂ u) (Icc 0 u₁) := by
  have hχ₁_c : Continuous (incomingChar hn u₁ r₁) :=
    continuous_incomingChar_comp hε₀ hε₁ hhn continuous_const continuous_const continuous_id
  have hχ₂_c : Continuous (incomingChar hn u₁ r₂) :=
    continuous_incomingChar_comp hε₀ hε₁ hhn continuous_const continuous_const continuous_id
  have hχ₁_m : ∀ u ∈ Icc 0 u₁, (u, incomingChar hn u₁ r₁ u) ∈ Ici 0 ×ˢ Ici 0 := fun u hu ↦
    ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr₁⟩
  have hχ₂_m : ∀ u ∈ Icc 0 u₁, (u, incomingChar hn u₁ r₂ u) ∈ Ici 0 ×ˢ Ici 0 := fun u hu ↦
    ⟨hu.1, incomingChar_nonneg hε₀ hε₁ hhn hu.1 hu.2 hr₂⟩
  have ha1_c : ContinuousOn (stepPerturbA1 hn hn1 u₁ r₁ r₂) (Icc 0 u₁) := by
    have hdr2 := (continuousOn_derivWithin_slice hhn1).comp
      (continuous_id.prodMk hχ₂_c).continuousOn hχ₂_m
    have hq1 := (continuousOn_derivWithin_metricQ hε₀ hε₁ hhn).comp
      (continuous_id.prodMk hχ₁_c).continuousOn hχ₁_m
    have hq2 := (continuousOn_derivWithin_metricQ hε₀ hε₁ hhn).comp
      (continuous_id.prodMk hχ₂_c).continuousOn hχ₂_m
    exact hdr2.mul (hq1.sub hq2)
  have ha2_c : ContinuousOn (stepPerturbA2 hn hn1 u₁ r₁ r₂) (Icc 0 u₁) := by
    have hq2_1 := (continuousOn_metricQSecondDerivFormula hε₀ hε₁ hhn).comp
      (continuous_id.prodMk hχ₁_c).continuousOn hχ₁_m
    have hq2_2 := (continuousOn_metricQSecondDerivFormula hε₀ hε₁ hhn).comp
      (continuous_id.prodMk hχ₂_c).continuousOn hχ₂_m
    have h1_1 := hhn1.1.continuousOn.comp (continuous_id.prodMk hχ₁_c).continuousOn hχ₁_m
    have h1_2 := hhn1.1.continuousOn.comp (continuous_id.prodMk hχ₂_c).continuousOn hχ₂_m
    have ha1 := continuousOn_radialAvg_comp_char hε₀ hε₁ hhn hhn1 u₁ r₁ hr₁
    have ha2 := continuousOn_radialAvg_comp_char hε₀ hε₁ hhn hhn1 u₁ r₂ hr₂
    exact (continuousOn_const (c := (1 / 2 : ℝ))).mul
      ((hq2_1.mul (h1_1.sub ha1)).sub (hq2_2.mul (h1_2.sub ha2)))
  have ha3_c : ContinuousOn (stepPerturbA3 hn hn1 u₁ r₁ r₂) (Icc 0 u₁) := by
    have hq2_1 := (continuousOn_metricQSecondDerivFormula hε₀ hε₁ hhn).comp
      (continuous_id.prodMk hχ₁_c).continuousOn hχ₁_m
    have hq2_2 := (continuousOn_metricQSecondDerivFormula hε₀ hε₁ hhn).comp
      (continuous_id.prodMk hχ₂_c).continuousOn hχ₂_m
    have ha1_n1 := continuousOn_radialAvg_comp_char hε₀ hε₁ hhn hhn1 u₁ r₁ hr₁
    have ha1_n := continuousOn_radialAvg_comp_char hε₀ hε₁ hhn hhn u₁ r₁ hr₁
    have ha2_n1 := continuousOn_radialAvg_comp_char hε₀ hε₁ hhn hhn1 u₁ r₂ hr₂
    have ha2_n := continuousOn_radialAvg_comp_char hε₀ hε₁ hhn hhn u₁ r₂ hr₂
    exact (continuousOn_const (c := (1 / 2 : ℝ))).mul
      ((hq2_1.mul (ha1_n1.sub ha1_n)).sub (hq2_2.mul (ha2_n1.sub ha2_n)))
  have ha4_c : ContinuousOn (stepPerturbA4 hn u₁ r₁ r₂) (Icc 0 u₁) := by
    have hq1 := (continuousOn_derivWithin_metricQ hε₀ hε₁ hhn).comp
      (continuous_id.prodMk hχ₁_c).continuousOn hχ₁_m
    have hq2 := (continuousOn_derivWithin_metricQ hε₀ hε₁ hhn).comp
      (continuous_id.prodMk hχ₂_c).continuousOn hχ₂_m
    have hr1 := (continuousOn_radialSlope hhn).comp
      (continuous_id.prodMk hχ₁_c).continuousOn hχ₁_m
    have hr2 := (continuousOn_radialSlope hhn).comp
      (continuous_id.prodMk hχ₂_c).continuousOn hχ₂_m
    exact (continuousOn_const (c := -(1 / 2 : ℝ))).mul ((hq1.mul hr1).sub (hq2.mul hr2))
  exact ((ha1_c.add ha2_c).add ha3_c).add ha4_c

/-! ### Uniform decay bounds for `A₁`, `A₂`, and `A₄` -/

/-- Decay estimate for `|stepPerturbA1 hn hn1 u₁ r₁ r₂ u|`. -/
theorem abs_stepPerturbA1_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hn1 : ℝ → ℝ → ℝ} (hhn : InSpaceX ε hn) (hhn1 : InSpaceX ε hn1)
    (hxn : xNorm ε hn ≤ x) (hxn1 : xNorm ε hn1 ≤ x)
    {u₁ r₁ r₂ u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |stepPerturbA1 hn hn1 u₁ r₁ r₂ u| ≤
      charSepConst ε x * (2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * x ^ 3 /
        (1 + u) ^ (2 * ε + 1) * |r₂ - r₁| := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn
  have hc0 := (diffConstC_pos hε₀ hε₁).le; have hc1 := (diffConstC1_pos hε₀ hε₁).le
  have hχ₁ := incomingChar_nonneg hε₀ hε₁ hhn hu hu₁ hr₁
  have hχ₂ := incomingChar_nonneg hε₀ hε₁ hhn hu hu₁ hr₂
  have hu1 : 0 < 1 + u := by linarith
  have hdr_le : |derivWithin (hn1 u) (Ici 0) (incomingChar hn u₁ r₂ u)| ≤
      x / (1 + u) ^ (1 + ε) :=
    (abs_derivWithin_le_of_inSpaceX hhn1 hu hχ₂).trans
      (div_le_div₀ hx0 hxn1 (Real.rpow_pos_of_pos hu1 _)
        (Real.rpow_le_rpow hu1.le (by linarith) (by linarith)))
  have hsub : uIcc (incomingChar hn u₁ r₁ u) (incomingChar hn u₁ r₂ u) ⊆ Ici 0 :=
    fun _ hr' ↦ (le_inf hχ₁ hχ₂).trans hr'.1
  have hbd : ∀ r' ∈ uIcc (incomingChar hn u₁ r₁ u) (incomingChar hn u₁ r₂ u),
      ‖metricQSecondDerivFormula hn u r'‖ ≤
        (2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * x ^ 2 / (1 + u) ^ (2 * ε + 2) := by
    intro r' hr'
    have hr'0 := hsub hr'
    rw [Real.norm_eq_abs, ← (hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hhn hu hr'0).derivWithin
      (uniqueDiffOn_Ici 0 r' hr'0)]
    have h1 := abs_secondDeriv_metricQ_le hε₀ hε₁ hhn hu hr'0
    rw [← diffConstC1_eq_estC1, ← diffConstC_eq_estC] at h1
    have hxsq : xNorm ε hn ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε hn) hxn 2
    have hpow_ge : (1 + u) ^ (2 * ε + 2) ≤ (1 + u) ^ (2 * ε + 1) * (1 + u + r') := by
      rw [show 2 * ε + 2 = (2 * ε + 1) + 1 from by ring, Real.rpow_add hu1, Real.rpow_one]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr'0) (Real.rpow_nonneg hu1.le _)
    exact h1.trans (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hxsq (by positivity)) (by positivity) hpow_ge)
  have hmv := (convex_uIcc (incomingChar hn u₁ r₁ u) (incomingChar hn u₁ r₂ u)
    ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r' hr' ↦ (hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hhn hu (hsub hr')).mono hsub)
    hbd right_mem_uIcc left_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  have hsep := abs_incomingChar_sub_r1_le hε₀ hε₁ hhn hxn hu hu₁ hr₁ hr₂
  rw [abs_sub_comm (incomingChar hn u₁ r₂ u)] at hsep
  have hsep0 : 0 ≤ charSepConst ε x := zero_le_one.trans (one_le_charSepConst hε₀ hε₁ x)
  have hprod : |stepPerturbA1 hn hn1 u₁ r₁ r₂ u| ≤
      (x / (1 + u) ^ (1 + ε)) *
        (((2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * x ^ 2 / (1 + u) ^ (2 * ε + 2)) *
          (charSepConst ε x * |r₂ - r₁|)) := by
    rw [stepPerturbA1, abs_mul]
    exact mul_le_mul hdr_le (hmv.trans (mul_le_mul_of_nonneg_left hsep (by positivity)))
      (abs_nonneg _) (by positivity)
  refine hprod.trans ?_
  have hu_ge : (1 + u) ^ (2 * ε + 1) ≤ (1 + u) ^ (1 + ε) * (1 + u) ^ (2 * ε + 2) := by
    rw [← Real.rpow_add hu1]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hrew : (x / (1 + u) ^ (1 + ε)) *
      (((2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * x ^ 2 / (1 + u) ^ (2 * ε + 2)) *
        (charSepConst ε x * |r₂ - r₁|)) =
      charSepConst ε x * (2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * x ^ 3 /
        ((1 + u) ^ (1 + ε) * (1 + u) ^ (2 * ε + 2)) * |r₂ - r₁| := by
    ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hu1 _) hu_ge) (abs_nonneg _)

/-- Constant `c₉ = 10 c c₁ + 40 π c³ + 16 π² c⁵` controlling `stepPerturbA2`. -/
noncomputable def derivLipConstC9 (ε : ℝ) : ℝ :=
  10 * diffConstC ε * diffConstC1 ε + 40 * Real.pi * diffConstC ε ^ 3 +
    16 * Real.pi ^ 2 * diffConstC ε ^ 5

/-- Unconditional defining equation for `derivLipConstC9`. -/
theorem derivLipConstC9_def (ε : ℝ) :
    derivLipConstC9 ε =
      10 * diffConstC ε * diffConstC1 ε + 40 * Real.pi * diffConstC ε ^ 3 +
        16 * Real.pi ^ 2 * diffConstC ε ^ 5 := by
  rw [derivLipConstC9]

/-- Nonnegativity of `derivLipConstC9 ε` for `0 < ε < 1`. -/
theorem derivLipConstC9_nonneg {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    0 ≤ derivLipConstC9 ε := by
  have := (diffConstC_pos hε₀ hε₁).le; have := (diffConstC1_pos hε₀ hε₁).le
  rw [derivLipConstC9_def]; positivity

/-- Decay estimate for `|stepPerturbA2 hn hn1 u₁ r₁ r₂ u|`. -/
theorem abs_stepPerturbA2_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn hn1 : ℝ → ℝ → ℝ} (hhn : InSpaceX ε hn) (hhn1 : InSpaceX ε hn1)
    (hxn : xNorm ε hn ≤ x) (hxn1 : xNorm ε hn1 ≤ x)
    {u₁ r₁ r₂ u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |stepPerturbA2 hn hn1 u₁ r₁ r₂ u| ≤
      charSepConst ε x * derivLipConstC9 ε * (x ^ 3 + x ^ 5) /
        (1 + u) ^ (2 * ε + 1) * |r₂ - r₁| := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn
  have hc0 := (diffConstC_pos hε₀ hε₁).le; have hc1 := (diffConstC1_pos hε₀ hε₁).le
  have hc_ge : 1 ≤ diffConstC ε := by linarith [diffConstC_ge_twenty hε₀ hε₁]
  have hc9 := derivLipConstC9_nonneg hε₀ hε₁
  have hsep0 : 0 ≤ charSepConst ε x := zero_le_one.trans (one_le_charSepConst hε₀ hε₁ x)
  have hu1 : 0 < 1 + u := by linarith
  have h1_u : 1 ≤ 1 + u := by linarith
  have hχ₁ := incomingChar_nonneg hε₀ hε₁ hhn hu hu₁ hr₁
  have hχ₂ := incomingChar_nonneg hε₀ hε₁ hhn hu hu₁ hr₂
  let F₂ : ℝ → ℝ := fun r ↦ metricQSecondDerivFormula hn u r * (hn1 u r - radialAvg (hn1 u) r)
  let F₂' : ℝ → ℝ := fun r ↦
    metricQThirdDerivFormula hn u r * (hn1 u r - radialAvg (hn1 u) r) +
      metricQSecondDerivFormula hn u r *
        (derivWithin (hn1 u) (Ici 0) r - (hn1 u r - radialAvg (hn1 u) r) / r)
  have hslice := contDiffOn_slice_of_inSpaceX hhn1 hu
  have hF₂_c : ContinuousOn F₂ (Ici 0) :=
    ((continuousOn_metricQSecondDerivFormula hε₀ hε₁ hhn).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hr ↦ ⟨hu, hr⟩).mul
      (hslice.continuousOn.sub (continuousOn_radialAvg_Ici hslice.continuousOn))
  have hF₂_d : ∀ r ∈ Ioo (0 : ℝ) (max (incomingChar hn u₁ r₁ u) (incomingChar hn u₁ r₂ u) + 1),
      HasDerivAt F₂ (F₂' r) r := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have hq2 := hasDerivAt_metricQSecondDerivFormula hε₀ hε₁ hhn hu hr0
    have hh1 := (hslice.differentiableOn one_ne_zero r hr0.le).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds hr0)
    have havg := hasDerivAt_radialAvg_of_pos hr0 hslice.continuousOn
    exact hq2.mul (hh1.sub havg)
  let K3 := (6 * diffConstC1 ε + 32 * Real.pi * diffConstC ε ^ 2) * x ^ 2 +
    16 * Real.pi ^ 2 * diffConstC ε ^ 4 * x ^ 4
  have hK3_nn : 0 ≤ K3 := by dsimp [K3]; positivity
  have hF₂'_bd : ∀ r > (0 : ℝ),
      |F₂' r| ≤ 2 * derivLipConstC9 ε * (x ^ 3 + x ^ 5) / (1 + u) ^ (2 * ε + 1) := by
    intro r hr
    have hur : 0 < 1 + u + r := by linarith
    have ht1 : |metricQThirdDerivFormula hn u r * (hn1 u r - radialAvg (hn1 u) r)| ≤
        K3 * diffConstC ε * x / (1 + u) ^ (3 * ε + 2) := by
      have hq3 := abs_metricQThirdDerivFormula_le hε₀ hε₁ hhn hxn hu hr
      dsimp only at hq3
      obtain ⟨hd1, hd2⟩ := abs_sub_radialAvg_le_two_regime hε₀ hε₁ hhn1 hu hr.le
      rw [← diffConstC_eq_estC] at hd1 hd2
      rw [abs_mul]
      by_cases hru : r ≤ 1 + u
      · simp only [hru, ↓reduceIte] at hq3
        have hΔ : |hn1 u r - radialAvg (hn1 u) r| ≤
            diffConstC ε * x * r * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2 :=
          (hd1 hru).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxn1 hc0) hr.le)
            (Real.rpow_nonneg hu1.le _)) (by positivity))
        have hmul := mul_le_mul hq3 hΔ (abs_nonneg _) (by positivity)
        have hpow_ge : (1 + u) ^ (3 * ε + 2) * (1 + u) ^ (1 - ε) ≤
            (1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ 2 := by
          have ha : (1 + u) ^ (3 * ε + 2) * (1 + u) ^ (1 - ε) =
              (1 + u) ^ (2 * ε + 1) * (1 + u) ^ 2 := by
            rw [← Real.rpow_add hu1, ← Real.rpow_natCast (1 + u) 2, ← Real.rpow_add hu1]
            congr 1; push_cast; ring
          rw [ha]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu1.le (by linarith) 2)
            (Real.rpow_nonneg hu1.le _)
        refine hmul.trans ?_
        have hrew : K3 / (r * (1 + u) ^ (2 * ε + 1)) *
            (diffConstC ε * x * r * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2) =
            (K3 * diffConstC ε * x * (1 + u) ^ (1 - ε)) /
              ((1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ 2) := by
          field_simp [hr.ne']
        rw [hrew, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hu1 _)]
        calc K3 * diffConstC ε * x * (1 + u) ^ (1 - ε) * (1 + u) ^ (3 * ε + 2)
            = K3 * diffConstC ε * x * ((1 + u) ^ (3 * ε + 2) * (1 + u) ^ (1 - ε)) := by ring
          _ ≤ K3 * diffConstC ε * x * ((1 + u) ^ (2 * ε + 1) * (1 + u + r) ^ 2) := by gcongr
      · have hru_ge : 1 + u ≤ r := le_of_not_ge hru
        simp only [hru, ↓reduceIte] at hq3
        have hΔ : |hn1 u r - radialAvg (hn1 u) r| ≤ diffConstC ε * x / (1 + u) ^ ε := by
          have h1 := (hd2 hru_ge).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxn1 hc0) hr.le) (by positivity))
          have hpow_ge : r * (1 + u) ^ ε ≤ (1 + u + r) ^ (1 + ε) := by
            have ha : (1 + u) ^ ε ≤ (1 + u + r) ^ ε :=
              Real.rpow_le_rpow hu1.le (by linarith) hε₀.le
            calc r * (1 + u) ^ ε ≤ (1 + u + r) * (1 + u + r) ^ ε := by gcongr; linarith
              _ = (1 + u + r) ^ (1 : ℝ) * (1 + u + r) ^ ε := by rw [Real.rpow_one]
              _ = (1 + u + r) ^ (1 + ε) := by rw [← Real.rpow_add hur]
          refine h1.trans ?_
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hur _) (Real.rpow_pos_of_pos hu1 _)]
          calc diffConstC ε * x * r * (1 + u) ^ ε
              = diffConstC ε * x * (r * (1 + u) ^ ε) := by ring
            _ ≤ diffConstC ε * x * (1 + u + r) ^ (1 + ε) := by gcongr
        have hpow_sum : (1 + u) ^ (2 * ε + 2) * (1 + u) ^ ε = (1 + u) ^ (3 * ε + 2) := by
          rw [← Real.rpow_add hu1]; congr 1; ring
        refine (mul_le_mul hq3 hΔ (abs_nonneg _) (by positivity)).trans_eq ?_
        rw [div_mul_div_comm, hpow_sum]; ring
    have ht2 : |metricQSecondDerivFormula hn u r *
        (derivWithin (hn1 u) (Ici 0) r - (hn1 u r - radialAvg (hn1 u) r) / r)| ≤
        (2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * (1 + diffConstC ε) * x ^ 3 /
          (1 + u) ^ (3 * ε + 2) := by
      have hq2_eq : metricQSecondDerivFormula hn u r =
          derivWithin (fun s ↦ derivWithin (metricQ hn u) (Ici 0) s) (Ici 0) r :=
        ((hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hhn hu hr.le).derivWithin
          (uniqueDiffOn_Ici 0 r hr.le)).symm
      have hq2 : |metricQSecondDerivFormula hn u r| ≤
          (2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * x ^ 2 / (1 + u) ^ (2 * ε + 2) := by
        rw [hq2_eq]
        have h1 := abs_secondDeriv_metricQ_le hε₀ hε₁ hhn hu hr.le
        rw [← diffConstC1_eq_estC1, ← diffConstC_eq_estC] at h1
        have hxsq : xNorm ε hn ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε hn) hxn 2
        have hpow_ge : (1 + u) ^ (2 * ε + 2) ≤ (1 + u) ^ (2 * ε + 1) * (1 + u + r) := by
          rw [show 2 * ε + 2 = (2 * ε + 1) + 1 from by ring, Real.rpow_add hu1, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hu1.le _)
        exact h1.trans (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hxsq (by positivity)) (by positivity) hpow_ge)
      have hdr1 : |derivWithin (hn1 u) (Ici 0) r| ≤ x / (1 + u) ^ ε := by
        have h1 := (abs_derivWithin_le_of_inSpaceX hhn1 hu hr.le).trans
          (div_le_div_of_nonneg_right hxn1 (Real.rpow_nonneg hur.le _))
        have hp_le : (1 + u) ^ ε ≤ (1 + u + r) ^ (1 + ε) :=
          (Real.rpow_le_rpow_of_exponent_le h1_u (by linarith)).trans
            (Real.rpow_le_rpow hu1.le (by linarith) (by positivity))
        exact h1.trans (div_le_div_of_nonneg_left hx0 (Real.rpow_pos_of_pos hu1 _) hp_le)
      have hΔr : |(hn1 u r - radialAvg (hn1 u) r) / r| ≤ diffConstC ε * x / (1 + u) ^ ε := by
        rw [abs_div, abs_of_pos hr]
        have h1 := abs_sub_radialAvg_le hε₀ hε₁ hhn1 hu hr.le
        rw [← diffConstC_eq_estC] at h1
        have hp_le : (1 + u) ^ ε ≤ (1 + u + r) ^ (1 + ε) :=
          (Real.rpow_le_rpow_of_exponent_le h1_u (by linarith)).trans
            (Real.rpow_le_rpow hu1.le (by linarith) (by positivity))
        have h1' : |hn1 u r - radialAvg (hn1 u) r| ≤
            diffConstC ε * x * r / (1 + u + r) ^ (1 + ε) :=
          h1.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxn1 hc0) hr.le)
            (by positivity))
        exact ((div_le_div_of_nonneg_right h1' hr.le).trans_eq (by field_simp [hr.ne'])).trans
          (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hu1 _) hp_le)
      have hsum : |derivWithin (hn1 u) (Ici 0) r - (hn1 u r - radialAvg (hn1 u) r) / r| ≤
          (1 + diffConstC ε) * x / (1 + u) ^ ε :=
        (abs_sub _ _).trans ((add_le_add hdr1 hΔr).trans_eq (by ring))
      rw [abs_mul]
      have hpow_sum : (1 + u) ^ (2 * ε + 2) * (1 + u) ^ ε = (1 + u) ^ (3 * ε + 2) := by
        rw [← Real.rpow_add hu1]; congr 1; ring
      exact (mul_le_mul hq2 hsum (abs_nonneg _) (by positivity)).trans_eq
        (by rw [div_mul_div_comm, hpow_sum]; ring)
    have hcoeff : K3 * diffConstC ε * x +
        (2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * (1 + diffConstC ε) * x ^ 3 ≤
        2 * derivLipConstC9 ε * (x ^ 3 + x ^ 5) := by
      have hc2 : 1 + diffConstC ε ≤ 2 * diffConstC ε := by linarith
      have hnonneg : 0 ≤ 2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2 := by positivity
      have h_le : (2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) *
            (1 + diffConstC ε) * x ^ 3 ≤
          (4 * diffConstC ε * diffConstC1 ε + 8 * Real.pi * diffConstC ε ^ 3) * x ^ 3 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc2 hnonneg)
          (pow_nonneg hx0 3)).trans_eq (by ring)
      have h_eq : K3 * diffConstC ε * x +
          (4 * diffConstC ε * diffConstC1 ε + 8 * Real.pi * diffConstC ε ^ 3) * x ^ 3 =
          (10 * diffConstC ε * diffConstC1 ε + 40 * Real.pi * diffConstC ε ^ 3) * x ^ 3 +
            16 * Real.pi ^ 2 * diffConstC ε ^ 5 * x ^ 5 := by dsimp [K3]; ring
      have h_one : (10 * diffConstC ε * diffConstC1 ε + 40 * Real.pi * diffConstC ε ^ 3) * x ^ 3 +
          16 * Real.pi ^ 2 * diffConstC ε ^ 5 * x ^ 5 ≤
          derivLipConstC9 ε * (x ^ 3 + x ^ 5) := by
        rw [derivLipConstC9_def]
        have ha : 0 ≤ 16 * Real.pi ^ 2 * diffConstC ε ^ 5 * x ^ 3 := by positivity
        have hb : 0 ≤ (10 * diffConstC ε * diffConstC1 ε + 40 * Real.pi * diffConstC ε ^ 3) *
            x ^ 5 := by positivity
        linarith
      have h_two : derivLipConstC9 ε * (x ^ 3 + x ^ 5) ≤
          2 * derivLipConstC9 ε * (x ^ 3 + x ^ 5) := by
        have hx35 : 0 ≤ x ^ 3 + x ^ 5 := by positivity
        nlinarith [mul_nonneg hc9 hx35]
      exact (add_le_add le_rfl h_le).trans (h_eq.le.trans (h_one.trans h_two))
    have hpow_ge : (1 + u) ^ (2 * ε + 1) ≤ (1 + u) ^ (3 * ε + 2) :=
      Real.rpow_le_rpow_of_exponent_le h1_u (by linarith)
    refine ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans ?_
    rw [← add_div]
    exact (div_le_div_of_nonneg_right hcoeff (Real.rpow_nonneg hu1.le _)).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hu1 _) hpow_ge)
  have hmv : |F₂ (incomingChar hn u₁ r₁ u) - F₂ (incomingChar hn u₁ r₂ u)| ≤
      (2 * derivLipConstC9 ε * (x ^ 3 + x ^ 5) / (1 + u) ^ (2 * ε + 1)) *
        |incomingChar hn u₁ r₁ u - incomingChar hn u₁ r₂ u| := by
    wlog hle : incomingChar hn u₁ r₁ u ≤ incomingChar hn u₁ r₂ u
    · have hle' : incomingChar hn u₁ r₂ u ≤ incomingChar hn u₁ r₁ u := le_of_not_ge hle
      have hc : ContinuousOn F₂ (Icc (incomingChar hn u₁ r₂ u) (incomingChar hn u₁ r₁ u)) :=
        hF₂_c.mono fun _ hs ↦ hχ₂.trans hs.1
      have hd : ∀ r ∈ Ioo (incomingChar hn u₁ r₂ u) (incomingChar hn u₁ r₁ u),
          HasDerivAt F₂ (F₂' r) r := fun r hr ↦ hF₂_d r
        ⟨hχ₂.trans_lt hr.1, hr.2.trans_le ((le_max_left _ _).trans (by linarith))⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hle')]
      exact abs_sub_le_of_continuousOn_of_hasDerivAt hle' hc hd
        fun r hr ↦ hF₂'_bd r (hχ₂.trans_lt hr.1)
    · have hc : ContinuousOn F₂ (Icc (incomingChar hn u₁ r₁ u) (incomingChar hn u₁ r₂ u)) :=
        hF₂_c.mono fun _ hs ↦ hχ₁.trans hs.1
      have hd : ∀ r ∈ Ioo (incomingChar hn u₁ r₁ u) (incomingChar hn u₁ r₂ u),
          HasDerivAt F₂ (F₂' r) r := fun r hr ↦ hF₂_d r
        ⟨hχ₁.trans_lt hr.1, hr.2.trans_le ((le_max_right _ _).trans (by linarith))⟩
      rw [abs_sub_comm (F₂ _), abs_sub_comm (incomingChar hn u₁ r₁ u),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact abs_sub_le_of_continuousOn_of_hasDerivAt hle hc hd
        fun r hr ↦ hF₂'_bd r (hχ₁.trans_lt hr.1)
  have hsep := abs_incomingChar_sub_r1_le hε₀ hε₁ hhn hxn hu hu₁ hr₁ hr₂
  rw [abs_sub_comm (incomingChar hn u₁ r₂ u)] at hsep
  rw [stepPerturbA2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have h1 := mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left hsep (by positivity)))
    (by positivity : (0 : ℝ) ≤ 1 / 2)
  exact h1.trans_eq (by ring)

/-- Decay estimate for `|stepPerturbA4 hn u₁ r₁ r₂ u|`. -/
theorem abs_stepPerturbA4_le {ε x : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {hn : ℝ → ℝ → ℝ} (hhn : InSpaceX ε hn) (hxn : xNorm ε hn ≤ x)
    {u₁ r₁ r₂ u : ℝ} (hu : 0 ≤ u) (hu₁ : u ≤ u₁) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |stepPerturbA4 hn u₁ r₁ r₂ u| ≤
      charSepConst ε x * (3 * diffConstC ε * diffConstC1 ε + 2 * Real.pi * diffConstC ε ^ 4) *
        x ^ 3 / (1 + u) ^ (2 * ε + 1) * |r₂ - r₁| := by
  have hx0 : 0 ≤ x := (xNorm_nonneg ε hn).trans hxn
  have hc0 := (diffConstC_pos hε₀ hε₁).le; have hc1 := (diffConstC1_pos hε₀ hε₁).le
  have hc_ge : 1 ≤ diffConstC ε := by linarith [diffConstC_ge_twenty hε₀ hε₁]
  have hsep0 : 0 ≤ charSepConst ε x := zero_le_one.trans (one_le_charSepConst hε₀ hε₁ x)
  have hu1 : 0 < 1 + u := by linarith
  have h1_u : 1 ≤ 1 + u := by linarith
  have hχ₁ := incomingChar_nonneg hε₀ hε₁ hhn hu hu₁ hr₁
  have hχ₂ := incomingChar_nonneg hε₀ hε₁ hhn hu hu₁ hr₂
  let F₄ : ℝ → ℝ := fun r ↦ derivWithin (metricQ hn u) (Ici 0) r * radialSlope hn u r
  let F₄' : ℝ → ℝ := fun r ↦
    metricQSecondDerivFormula hn u r * ((hn u r - radialAvg (hn u) r) / r) +
      derivWithin (metricQ hn u) (Ici 0) r *
        ((derivWithin (hn u) (Ici 0) r * r - 2 * (hn u r - radialAvg (hn u) r)) / r ^ 2)
  have hslice := contDiffOn_slice_of_inSpaceX hhn hu
  have hF₄_c : ContinuousOn F₄ (Ici 0) :=
    ((continuousOn_derivWithin_metricQ hε₀ hε₁ hhn).comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hr ↦ ⟨hu, hr⟩).mul
      ((continuousOn_radialSlope hhn).comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ hr ↦ ⟨hu, hr⟩)
  have hF₄_d : ∀ r ∈ Ioo (0 : ℝ) (max (incomingChar hn u₁ r₁ u) (incomingChar hn u₁ r₂ u) + 1),
      HasDerivAt F₄ (F₄' r) r := fun r hr ↦ by
    have hr0 : 0 < r := hr.1
    have hqp_d : HasDerivAt (fun s ↦ derivWithin (metricQ hn u) (Ici 0) s)
        (metricQSecondDerivFormula hn u r) r :=
      (hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hhn hu hr0.le).hasDerivAt (Ici_mem_nhds hr0)
    have hh_d := (hslice.differentiableOn one_ne_zero r hr0.le).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds hr0)
    have havg_d := hasDerivAt_radialAvg_of_pos hr0 hslice.continuousOn
    have hq_d : HasDerivAt (fun s ↦ (hn u s - radialAvg (hn u) s) / s)
        ((derivWithin (hn u) (Ici 0) r * r - 2 * (hn u r - radialAvg (hn u) r)) / r ^ 2) r := by
      refine ((hh_d.fun_sub havg_d).fun_div (hasDerivAt_id' r) hr0.ne').congr_deriv ?_
      field_simp [hr0.ne']; ring
    have hev : (fun s ↦ derivWithin (metricQ hn u) (Ici 0) s *
        ((hn u s - radialAvg (hn u) s) / s)) =ᶠ[𝓝 r] F₄ := by
      filter_upwards [Ioi_mem_nhds hr0] with s (hs : 0 < s)
      have h1 := (hasDerivWithinAt_radialAvg_Ici hslice hs.le).derivWithin
        (uniqueDiffOn_Ici 0 s hs.le)
      have h2 := (hasDerivWithinAt_radialAvg_eq_integral hslice hs.le).derivWithin
        (uniqueDiffOn_Ici 0 s hs.le)
      simp only [hs.ne', ↓reduceIte] at h1
      rw [← radialSlope_def] at h2
      dsimp only [F₄]; rw [h2.symm.trans h1]
    exact (hqp_d.mul hq_d).congr_of_eventuallyEq hev.symm
  have hF₄'_bd : ∀ r > (0 : ℝ), |F₄' r| ≤
      (6 * diffConstC ε * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 4) * x ^ 3 /
        (1 + u) ^ (2 * ε + 1) := by
    intro r hr
    have hur : 0 < 1 + u + r := by linarith
    have ht1 : |metricQSecondDerivFormula hn u r * ((hn u r - radialAvg (hn u) r) / r)| ≤
        (2 * diffConstC ε * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 3) * x ^ 3 /
          (1 + u) ^ (3 * ε + 3) := by
      have hq2_eq : metricQSecondDerivFormula hn u r =
          derivWithin (fun s ↦ derivWithin (metricQ hn u) (Ici 0) s) (Ici 0) r :=
        ((hasDerivWithinAt_derivWithin_metricQ hε₀ hε₁ hhn hu hr.le).derivWithin
          (uniqueDiffOn_Ici 0 r hr.le)).symm
      have hq2 : |metricQSecondDerivFormula hn u r| ≤
          (2 * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 2) * x ^ 2 / (1 + u) ^ (2 * ε + 2) := by
        rw [hq2_eq]
        have h1 := abs_secondDeriv_metricQ_le hε₀ hε₁ hhn hu hr.le
        rw [← diffConstC1_eq_estC1, ← diffConstC_eq_estC] at h1
        have hxsq : xNorm ε hn ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε hn) hxn 2
        have hpow_ge : (1 + u) ^ (2 * ε + 2) ≤ (1 + u) ^ (2 * ε + 1) * (1 + u + r) := by
          rw [show 2 * ε + 2 = (2 * ε + 1) + 1 from by ring, Real.rpow_add hu1, Real.rpow_one]
          exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hu1.le _)
        exact h1.trans (div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hxsq (by positivity)) (by positivity) hpow_ge)
      have hΔr : |(hn u r - radialAvg (hn u) r) / r| ≤ diffConstC ε * x / (1 + u) ^ (1 + ε) := by
        rw [abs_div, abs_of_pos hr]
        have h1 := abs_sub_radialAvg_le hε₀ hε₁ hhn hu hr.le
        rw [← diffConstC_eq_estC] at h1
        have hp_le : (1 + u) ^ (1 + ε) ≤ (1 + u + r) ^ (1 + ε) :=
          Real.rpow_le_rpow hu1.le (by linarith) (by linarith)
        have h1' : |hn u r - radialAvg (hn u) r| ≤
            diffConstC ε * x * r / (1 + u + r) ^ (1 + ε) :=
          h1.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxn hc0) hr.le)
            (by positivity))
        exact ((div_le_div_of_nonneg_right h1' hr.le).trans_eq (by field_simp [hr.ne'])).trans
          (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hu1 _) hp_le)
      have hpow_sum : (1 + u) ^ (2 * ε + 2) * (1 + u) ^ (1 + ε) = (1 + u) ^ (3 * ε + 3) := by
        rw [← Real.rpow_add hu1]; congr 1; ring
      rw [abs_mul]
      exact (mul_le_mul hq2 hΔr (abs_nonneg _) (by positivity)).trans_eq
        (by rw [div_mul_div_comm, hpow_sum]; ring)
    have ht2 : |derivWithin (metricQ hn u) (Ici 0) r *
        ((derivWithin (hn u) (Ici 0) r * r - 2 * (hn u r - radialAvg (hn u) r)) / r ^ 2)| ≤
        (diffConstC1 ε + 2 * diffConstC ε * diffConstC1 ε) * x ^ 3 / (1 + u) ^ (3 * ε + 3) := by
      have hqp_eq : derivWithin (metricQ hn u) (Ici 0) r =
          (metricG hn u r - metricQ hn u r) / r := by
        rw [derivWithin_metricQ_eq_divRadius hε₀ hε₁ hhn hu hr.le, divRadius_of_ne_zero hr.ne']
      have hgq_nn : 0 ≤ metricG hn u r - metricQ hn u r :=
        sub_nonneg.mpr (metricQ_le_metricG
          (integrableOn_metricIntegrand_of_inSpaceX hε₀ hε₁ hhn hu) hr.le)
      obtain ⟨hgq1, hgq2⟩ := metricG_sub_metricQ_le_two_regime hε₀ hε₁ hhn hu hr.le
      obtain ⟨hr1, hr2⟩ := abs_sub_radialAvg_le_two_regime hε₀ hε₁ hhn hu hr.le
      rw [← diffConstC1_eq_estC1] at hgq1 hgq2; rw [← diffConstC_eq_estC] at hr1 hr2
      have hdr_h : |derivWithin (hn u) (Ici 0) r| ≤ x / (1 + u + r) ^ (1 + ε) :=
        (abs_derivWithin_le_of_inSpaceX hhn hu hr.le).trans
          (div_le_div_of_nonneg_right hxn (Real.rpow_nonneg hur.le _))
      have hxsq : xNorm ε hn ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (xNorm_nonneg ε hn) hxn 2
      have hrew_prod : derivWithin (metricQ hn u) (Ici 0) r *
          ((derivWithin (hn u) (Ici 0) r * r - 2 * (hn u r - radialAvg (hn u) r)) / r ^ 2) =
          ((metricG hn u r - metricQ hn u r) / r ^ 2) * derivWithin (hn u) (Ici 0) r -
            2 * ((metricG hn u r - metricQ hn u r) / r ^ 2) *
              ((hn u r - radialAvg (hn u) r) / r) := by
        rw [hqp_eq]; field_simp [hr.ne']
      rw [hrew_prod]
      by_cases hru : r ≤ 1 + u
      · have hgq_r2 : (metricG hn u r - metricQ hn u r) / r ^ 2 ≤
            diffConstC1 ε * x ^ 2 / ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3) :=
          (div_le_div_of_nonneg_right ((hgq1 hru).trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxsq hc1) (sq_nonneg r))
            (by positivity))) (sq_nonneg r)).trans_eq (by field_simp [hr.ne'])
        have hsub1 : |((metricG hn u r - metricQ hn u r) / r ^ 2) *
            derivWithin (hn u) (Ici 0) r| ≤ diffConstC1 ε * x ^ 3 / (1 + u) ^ (3 * ε + 3) := by
          rw [abs_mul, abs_of_nonneg (div_nonneg hgq_nn (sq_nonneg r))]
          have hpow_ge : (1 + u) ^ (3 * ε + 3) ≤
              (1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3 * (1 + u + r) ^ (1 + ε) := by
            have h3 : (1 + u) ^ (4 + ε) ≤ (1 + u + r) ^ 3 * (1 + u + r) ^ (1 + ε) := by
              have ha : (1 + u) ^ (3 : ℝ) ≤ (1 + u + r) ^ (3 : ℝ) :=
                Real.rpow_le_rpow hu1.le (by linarith) (by positivity)
              have hb : (1 + u) ^ (1 + ε) ≤ (1 + u + r) ^ (1 + ε) :=
                Real.rpow_le_rpow hu1.le (by linarith) (by positivity)
              calc (1 + u) ^ (4 + ε) = (1 + u) ^ (3 : ℝ) * (1 + u) ^ (1 + ε) := by
                    rw [← Real.rpow_add hu1]; congr 1; ring
                _ ≤ (1 + u + r) ^ (3 : ℝ) * (1 + u + r) ^ (1 + ε) := by gcongr
                _ = (1 + u + r) ^ 3 * (1 + u + r) ^ (1 + ε) := by norm_cast
            calc (1 + u) ^ (3 * ε + 3) = (1 + u) ^ (2 * ε - 1) * (1 + u) ^ (4 + ε) := by
                  rw [← Real.rpow_add hu1]; congr 1; ring
              _ ≤ (1 + u) ^ (2 * ε - 1) * ((1 + u + r) ^ 3 * (1 + u + r) ^ (1 + ε)) := by gcongr
              _ = _ := by ring
          refine (mul_le_mul hgq_r2 hdr_h (abs_nonneg _) (by positivity)).trans ?_
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hu1 _)]
          calc diffConstC1 ε * x ^ 2 * x * (1 + u) ^ (3 * ε + 3)
              = diffConstC1 ε * x ^ 3 * (1 + u) ^ (3 * ε + 3) := by ring
            _ ≤ diffConstC1 ε * x ^ 3 *
                ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3 * (1 + u + r) ^ (1 + ε)) := by gcongr
        have hsub2 : |2 * ((metricG hn u r - metricQ hn u r) / r ^ 2) *
            ((hn u r - radialAvg (hn u) r) / r)| ≤
            2 * diffConstC ε * diffConstC1 ε * x ^ 3 / (1 + u) ^ (3 * ε + 3) := by
          have hΔr : |(hn u r - radialAvg (hn u) r) / r| ≤
              diffConstC ε * x * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2 := by
            rw [abs_div, abs_of_pos hr]
            exact (div_le_div_of_nonneg_right ((hr1 hru).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hxn hc0) hr.le) (Real.rpow_nonneg hu1.le _))
              (by positivity))) hr.le).trans_eq (by field_simp [hr.ne'])
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (div_nonneg hgq_nn (sq_nonneg r))]
          have hpow_ge : (1 + u) ^ (3 * ε + 3) * (1 + u) ^ (1 - ε) ≤
              (1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3 * (1 + u + r) ^ 2 := by
            have ha : (1 + u) ^ 5 ≤ (1 + u + r) ^ 3 * (1 + u + r) ^ 2 := by
              rw [show (1 + u + r) ^ 3 * (1 + u + r) ^ 2 = (1 + u + r) ^ 5 by ring]
              exact pow_le_pow_left₀ hu1.le (by linarith) 5
            calc (1 + u) ^ (3 * ε + 3) * (1 + u) ^ (1 - ε)
                = (1 + u) ^ (2 * ε - 1) * (1 + u) ^ (5 : ℝ) := by
                  rw [← Real.rpow_add hu1, ← Real.rpow_add hu1]; congr 1; ring
              _ = (1 + u) ^ (2 * ε - 1) * (1 + u) ^ 5 := by norm_cast
              _ ≤ (1 + u) ^ (2 * ε - 1) * ((1 + u + r) ^ 3 * (1 + u + r) ^ 2) := by gcongr
              _ = _ := by ring
          refine (mul_le_mul (mul_le_mul_of_nonneg_left hgq_r2 zero_le_two) hΔr
            (abs_nonneg _) (by positivity)).trans ?_
          have hrew : 2 * (diffConstC1 ε * x ^ 2 / ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3)) *
              (diffConstC ε * x * (1 + u) ^ (1 - ε) / (1 + u + r) ^ 2) =
              (2 * (diffConstC1 ε * x ^ 2) * (diffConstC ε * x * (1 + u) ^ (1 - ε))) /
                ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3 * (1 + u + r) ^ 2) := by
            have hd1 : (1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3 ≠ 0 := by positivity
            have hd2 : (1 + u + r) ^ 2 ≠ 0 := by positivity
            field_simp [hd1, hd2]
          rw [hrew, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hu1 _)]
          calc 2 * (diffConstC1 ε * x ^ 2) * (diffConstC ε * x * (1 + u) ^ (1 - ε)) *
                (1 + u) ^ (3 * ε + 3)
              = 2 * diffConstC ε * diffConstC1 ε * x ^ 3 *
                  ((1 + u) ^ (3 * ε + 3) * (1 + u) ^ (1 - ε)) := by ring
            _ ≤ 2 * diffConstC ε * diffConstC1 ε * x ^ 3 *
                  ((1 + u) ^ (2 * ε - 1) * (1 + u + r) ^ 3 * (1 + u + r) ^ 2) := by gcongr
        exact (abs_sub _ _).trans ((add_le_add hsub1 hsub2).trans_eq (by ring))
      · have hru_ge : 1 + u ≤ r := le_of_not_ge hru
        have hgq_r2 : (metricG hn u r - metricQ hn u r) / r ^ 2 ≤
            diffConstC1 ε * x ^ 2 / ((1 + u) ^ (2 * ε + 1) * (1 + u + r)) := by
          have h1 : (metricG hn u r - metricQ hn u r) / r ^ 2 ≤
              diffConstC1 ε * x ^ 2 / (r * (1 + u) ^ (2 * ε) * (1 + u + r)) :=
            (div_le_div_of_nonneg_right ((hgq2 hru_ge).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxsq hc1) hr.le)
              (by positivity))) (sq_nonneg r)).trans_eq (by field_simp [hr.ne'])
          refine h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
          rw [Real.rpow_add hu1, Real.rpow_one]
          calc (1 + u) ^ (2 * ε) * (1 + u) * (1 + u + r)
              ≤ (1 + u) ^ (2 * ε) * r * (1 + u + r) := by gcongr
            _ = r * (1 + u) ^ (2 * ε) * (1 + u + r) := by ring
        have hsub1 : |((metricG hn u r - metricQ hn u r) / r ^ 2) *
            derivWithin (hn u) (Ici 0) r| ≤ diffConstC1 ε * x ^ 3 / (1 + u) ^ (3 * ε + 3) := by
          rw [abs_mul, abs_of_nonneg (div_nonneg hgq_nn (sq_nonneg r))]
          have hpow_ge : (1 + u) ^ (3 * ε + 3) ≤
              (1 + u) ^ (2 * ε + 1) * (1 + u + r) * (1 + u + r) ^ (1 + ε) := by
            have h2 : (1 + u) ^ (1 + ε) ≤ (1 + u + r) ^ (1 + ε) :=
              Real.rpow_le_rpow hu1.le (by linarith) (by positivity)
            calc (1 + u) ^ (3 * ε + 3)
                = (1 + u) ^ (2 * ε + 1) * (1 + u) ^ (1 : ℝ) * (1 + u) ^ (1 + ε) := by
                  rw [← Real.rpow_add hu1, ← Real.rpow_add hu1]; congr 1; ring
              _ = (1 + u) ^ (2 * ε + 1) * (1 + u) * (1 + u) ^ (1 + ε) := by rw [Real.rpow_one]
              _ ≤ (1 + u) ^ (2 * ε + 1) * (1 + u + r) * (1 + u + r) ^ (1 + ε) := by
                  gcongr; linarith
          refine (mul_le_mul hgq_r2 hdr_h (abs_nonneg _) (by positivity)).trans ?_
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hu1 _)]
          calc diffConstC1 ε * x ^ 2 * x * (1 + u) ^ (3 * ε + 3)
              = diffConstC1 ε * x ^ 3 * (1 + u) ^ (3 * ε + 3) := by ring
            _ ≤ diffConstC1 ε * x ^ 3 *
                ((1 + u) ^ (2 * ε + 1) * (1 + u + r) * (1 + u + r) ^ (1 + ε)) := by gcongr
        have hsub2 : |2 * ((metricG hn u r - metricQ hn u r) / r ^ 2) *
            ((hn u r - radialAvg (hn u) r) / r)| ≤
            2 * diffConstC ε * diffConstC1 ε * x ^ 3 / (1 + u) ^ (3 * ε + 3) := by
          have hΔr : |(hn u r - radialAvg (hn u) r) / r| ≤
              diffConstC ε * x / (1 + u + r) ^ (1 + ε) := by
            rw [abs_div, abs_of_pos hr]
            exact (div_le_div_of_nonneg_right ((hr2 hru_ge).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxn hc0) hr.le)
              (by positivity))) hr.le).trans_eq (by field_simp [hr.ne'])
          rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (div_nonneg hgq_nn (sq_nonneg r))]
          have hpow_ge : (1 + u) ^ (3 * ε + 3) ≤
              (1 + u) ^ (2 * ε + 1) * (1 + u + r) * (1 + u + r) ^ (1 + ε) := by
            have h2 : (1 + u) ^ (1 + ε) ≤ (1 + u + r) ^ (1 + ε) :=
              Real.rpow_le_rpow hu1.le (by linarith) (by positivity)
            calc (1 + u) ^ (3 * ε + 3)
                = (1 + u) ^ (2 * ε + 1) * (1 + u) ^ (1 : ℝ) * (1 + u) ^ (1 + ε) := by
                  rw [← Real.rpow_add hu1, ← Real.rpow_add hu1]; congr 1; ring
              _ = (1 + u) ^ (2 * ε + 1) * (1 + u) * (1 + u) ^ (1 + ε) := by rw [Real.rpow_one]
              _ ≤ (1 + u) ^ (2 * ε + 1) * (1 + u + r) * (1 + u + r) ^ (1 + ε) := by
                  gcongr; linarith
          refine (mul_le_mul (mul_le_mul_of_nonneg_left hgq_r2 zero_le_two) hΔr
            (abs_nonneg _) (by positivity)).trans ?_
          have hrew : 2 * (diffConstC1 ε * x ^ 2 / ((1 + u) ^ (2 * ε + 1) * (1 + u + r))) *
              (diffConstC ε * x / (1 + u + r) ^ (1 + ε)) =
              (2 * (diffConstC1 ε * x ^ 2) * (diffConstC ε * x)) /
                ((1 + u) ^ (2 * ε + 1) * (1 + u + r) * (1 + u + r) ^ (1 + ε)) := by
            have hd1 : (1 + u) ^ (2 * ε + 1) * (1 + u + r) ≠ 0 := by positivity
            have hd2 : (1 + u + r) ^ (1 + ε) ≠ 0 := by positivity
            field_simp [hd1, hd2]
          rw [hrew, div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hu1 _)]
          calc 2 * (diffConstC1 ε * x ^ 2) * (diffConstC ε * x) * (1 + u) ^ (3 * ε + 3)
              = 2 * diffConstC ε * diffConstC1 ε * x ^ 3 * (1 + u) ^ (3 * ε + 3) := by ring
            _ ≤ 2 * diffConstC ε * diffConstC1 ε * x ^ 3 *
                ((1 + u) ^ (2 * ε + 1) * (1 + u + r) * (1 + u + r) ^ (1 + ε)) := by gcongr
        exact (abs_sub _ _).trans ((add_le_add hsub1 hsub2).trans_eq (by ring))
    have hcoeff : 2 * diffConstC ε * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 3 +
        (diffConstC1 ε + 2 * diffConstC ε * diffConstC1 ε) ≤
        6 * diffConstC ε * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 4 := by
      have h1 : diffConstC1 ε ≤ 2 * diffConstC ε * diffConstC1 ε := by nlinarith [hc_ge, hc1]
      have h2 : 4 * Real.pi * diffConstC ε ^ 3 ≤ 4 * Real.pi * diffConstC ε ^ 4 := by
        have h3 : diffConstC ε ^ 3 ≤ diffConstC ε ^ 4 := by
          calc diffConstC ε ^ 3 = diffConstC ε ^ 3 * 1 := by ring
            _ ≤ diffConstC ε ^ 3 * diffConstC ε := by gcongr
            _ = diffConstC ε ^ 4 := by ring
        gcongr
      linarith
    have hpow_ge : (1 + u) ^ (2 * ε + 1) ≤ (1 + u) ^ (3 * ε + 3) :=
      Real.rpow_le_rpow_of_exponent_le h1_u (by linarith)
    refine ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans ?_
    rw [← add_div, ← add_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hx0 3))
      (Real.rpow_nonneg hu1.le _)).trans
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hu1 _) hpow_ge)
  have hmv : |F₄ (incomingChar hn u₁ r₁ u) - F₄ (incomingChar hn u₁ r₂ u)| ≤
      ((6 * diffConstC ε * diffConstC1 ε + 4 * Real.pi * diffConstC ε ^ 4) * x ^ 3 /
        (1 + u) ^ (2 * ε + 1)) * |incomingChar hn u₁ r₁ u - incomingChar hn u₁ r₂ u| := by
    wlog hle : incomingChar hn u₁ r₁ u ≤ incomingChar hn u₁ r₂ u
    · have hle' : incomingChar hn u₁ r₂ u ≤ incomingChar hn u₁ r₁ u := le_of_not_ge hle
      have hc : ContinuousOn F₄ (Icc (incomingChar hn u₁ r₂ u) (incomingChar hn u₁ r₁ u)) :=
        hF₄_c.mono fun _ hs ↦ hχ₂.trans hs.1
      have hd : ∀ r ∈ Ioo (incomingChar hn u₁ r₂ u) (incomingChar hn u₁ r₁ u),
          HasDerivAt F₄ (F₄' r) r := fun r hr ↦ hF₄_d r
        ⟨hχ₂.trans_lt hr.1, hr.2.trans_le ((le_max_left _ _).trans (by linarith))⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hle')]
      exact abs_sub_le_of_continuousOn_of_hasDerivAt hle' hc hd
        fun r hr ↦ hF₄'_bd r (hχ₂.trans_lt hr.1)
    · have hc : ContinuousOn F₄ (Icc (incomingChar hn u₁ r₁ u) (incomingChar hn u₁ r₂ u)) :=
        hF₄_c.mono fun _ hs ↦ hχ₁.trans hs.1
      have hd : ∀ r ∈ Ioo (incomingChar hn u₁ r₁ u) (incomingChar hn u₁ r₂ u),
          HasDerivAt F₄ (F₄' r) r := fun r hr ↦ hF₄_d r
        ⟨hχ₁.trans_lt hr.1, hr.2.trans_le ((le_max_right _ _).trans (by linarith))⟩
      rw [abs_sub_comm (F₄ _), abs_sub_comm (incomingChar hn u₁ r₁ u),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact abs_sub_le_of_continuousOn_of_hasDerivAt hle hc hd
        fun r hr ↦ hF₄'_bd r (hχ₁.trans_lt hr.1)
  have hsep := abs_incomingChar_sub_r1_le hε₀ hε₁ hhn hxn hu hu₁ hr₁ hr₂
  rw [abs_sub_comm (incomingChar hn u₁ r₂ u)] at hsep
  have hhalf : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [stepPerturbA4, abs_mul, hhalf]
  have h1 := mul_le_mul_of_nonneg_left (hmv.trans (mul_le_mul_of_nonneg_left hsep (by positivity)))
    (by positivity : (0 : ℝ) ≤ 1 / 2)
  exact h1.trans_eq (by ring)

end Papers.arxiv_2404_19493
