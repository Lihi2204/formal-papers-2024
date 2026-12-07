module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Tommaso Lorenzi, and
   Fiona R. Macfarlane, "Spatial segregation across travelling fronts in individual-based and
   continuum models for the growth of heterogeneous cell populations", arXiv:2412.08535v3 (source
   dated 2025-04-03), https://arxiv.org/abs/2412.08535v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08535.RearProfile

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rear Travelling-Wave Uniqueness and Wave-Speed Antitonicity

Characterization and uniqueness under standard Lean axioms of classical rear travelling-wave
profiles `IsRearTWProfile` on `(-∞, 0]` via phase-plane inversion, together with strict antitone
dependence of the rear interface pressure `p(0)` on the wave speed `c > 0`.

## Main declarations

- `IsRearTWProfile`, `isRearTWProfile_rearPressure`: classical rear boundary-value problem on
  `(-∞, 0]` and sufficiency of `shootingDefect α₁ μ₁ pbar G c p₀ = 0`.
- `eq_rearPressure_of_isRearTWProfile`: every solution of `IsRearTWProfile` has `p(0) ∈ (0, pbar)`,
  vanishes `shootingDefect`, and coincides with `rearPressure` on `(-∞, 0]`.
- `shootingDefect_zero_strictAnti_c`, `rearTWProfile_zero_strictAnti_c`: strict antitone
  dependence of `p(0)` on the wave speed `c > 0`.

## Source correspondence

Corresponds to `ArxivVersion.tex` (`arXiv:2412.08535v3`):
- Section 3 (`\label{sec:section4}`,
  Step 8 of `\label{th:theo1}`).
- Appendix B:
  monotonicity of `c ↦ p(0⁻)`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Real Set Topology
open scoped intervalIntegral

namespace Papers.arxiv_2412_08535

section GrowthHelpers

variable {pbar : ℝ} {G : ℝ → ℝ}

private lemma G_strictAntiOn_Ici (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) : StrictAntiOn G (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) hG_diff.continuousOn fun p hp ↦ by
    have hp_pos : 0 < p := by simpa [interior_Ici] using hp
    rw [((hG_diff p hp_pos.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hp_pos)).deriv]
    exact hG_deriv p hp_pos.le

private lemma G_pos_of_lt_pbar (hpbar : 0 < pbar) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) (hG_pbar : G pbar = 0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp_lt : p < pbar) : 0 < G p := by
  rw [← hG_pbar]; exact G_strictAntiOn_Ici hG_diff hG_deriv hp0 hpbar.le hp_lt

end GrowthHelpers

section TimeOfFlightHelpers

variable {α₁ μ₁ pbar c : ℝ} {G : ℝ → ℝ} {p₀ : ℝ}

private lemma continuousOn_div_rearFlux (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0) (hG_pbar : G pbar = 0) :
    ContinuousOn (fun u ↦ u / rearFlux α₁ μ₁ pbar G c u) (Ioo 0 pbar) :=
  continuousOn_id.div
    ((continuousOn_rearFlux hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar).mono Ioo_subset_Ioc_self)
    fun _ hu ↦ (rearFlux_pos hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hu).ne'

end TimeOfFlightHelpers

/-! ### 3. Rear Boundary-Value Problem, Uniqueness, and Speed Monotonicity -/

/-- Classical rear travelling-wave profile on `(-∞, 0]`: continuous and strictly antitone on
`(-∞, 0]` with `p(0) > 0`, asymptotic limit `p(-∞) = pbar`, interior ODE
`-c p'(z) - μ₁ (p p')'(z) = α₁ G(p(z)) p(z)` on `(-∞, 0)`, and interface flux slope
`p'(0⁻) = -c / μ₁`. -/
@[expose] def IsRearTWProfile (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c : ℝ) (p : ℝ → ℝ) : Prop :=
  ContinuousOn p (Iic 0) ∧ 0 < p 0 ∧ StrictAntiOn p (Iic 0) ∧
  Tendsto p atBot (𝓝 pbar) ∧
  (∀ z < 0, DifferentiableAt ℝ p z ∧
    DifferentiableAt ℝ (fun y ↦ p y * deriv p y) z ∧
    -c * deriv p z - μ₁ * deriv (fun y ↦ p y * deriv p y) z = α₁ * G (p z) * p z) ∧
  HasDerivWithinAt p (-c / μ₁) (Iic 0) 0

@[simp, grind =]
theorem isRearTWProfile_iff (α₁ μ₁ pbar : ℝ) (G : ℝ → ℝ) (c : ℝ) (p : ℝ → ℝ) :
    IsRearTWProfile α₁ μ₁ pbar G c p ↔
      ContinuousOn p (Iic 0) ∧ 0 < p 0 ∧ StrictAntiOn p (Iic 0) ∧
      Tendsto p atBot (𝓝 pbar) ∧
      (∀ z < 0, DifferentiableAt ℝ p z ∧
        DifferentiableAt ℝ (fun y ↦ p y * deriv p y) z ∧
        -c * deriv p z - μ₁ * deriv (fun y ↦ p y * deriv p y) z = α₁ * G (p z) * p z) ∧
      HasDerivWithinAt p (-c / μ₁) (Iic 0) 0 := by rfl

section RearBVPAndMonotonicity

variable {α₁ μ₁ pbar : ℝ} {G : ℝ → ℝ}

/-- When `p₀ ∈ (0, pbar)` solves `shootingDefect α₁ μ₁ pbar G c p₀ = 0`, `rearPressure ... p₀`
is a classical rear travelling-wave profile. -/
theorem isRearTWProfile_rearPressure (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    {c p₀ : ℝ} (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ p ∈ Ici 0, derivWithin G (Ici 0) p < 0)
    (hG_pbar : G pbar = 0) (hp₀ : p₀ ∈ Ioo 0 pbar)
    (hdef : shootingDefect α₁ μ₁ pbar G c p₀ = 0) :
    IsRearTWProfile α₁ μ₁ pbar G c (rearPressure α₁ μ₁ pbar G c p₀) :=
  ⟨(continuous_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀).continuousOn,
   by simpa using hp₀.1,
   strictAntiOn_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀,
   tendsto_rearPressure_atBot hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀,
   fun _ hz ↦ rearPressure_ode hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hz,
   hasDerivWithinAt_rearPressure_Iic_zero_of_shootingDefect_eq_zero
     hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp₀ hdef⟩

private lemma isRearTWProfile_range_and_deriv_neg (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁)
    (hpbar : 0 < pbar) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) {c : ℝ} {p : ℝ → ℝ} (hp : IsRearTWProfile α₁ μ₁ pbar G c p) :
    p 0 ∈ Ioo 0 pbar ∧ (∀ z < 0, p z ∈ Ioo (p 0) pbar) ∧ (∀ z < 0, deriv p z < 0) := by
  obtain ⟨_, hp0_pos, hp_anti, hp_bot, hp_ode, _⟩ := hp
  have hp_lt_pbar : ∀ z ≤ 0, p z < pbar := fun z hz ↦ by
    have hz1_le : z - 1 ≤ 0 := by linarith
    have hlt1 : p z < p (z - 1) := hp_anti hz1_le hz (by linarith)
    exact hlt1.trans_le <| ge_of_tendsto hp_bot <|
      eventually_of_mem (eventually_le_atBot (z - 1)) fun y hy ↦
        hp_anti.antitoneOn (hy.trans hz1_le) hz1_le hy
  have hp0_mem : p 0 ∈ Ioo 0 pbar := ⟨hp0_pos, hp_lt_pbar 0 le_rfl⟩
  have hpz_mem : ∀ z < 0, p z ∈ Ioo (p 0) pbar := fun z hz ↦
    ⟨hp_anti hz.le le_rfl hz, hp_lt_pbar z hz.le⟩
  have hderiv_nonpos : ∀ z < 0, deriv p z ≤ 0 := fun z hz ↦ by
    have hsl := (hp_ode z hz).1.hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono z (s := Iio z) fun _ hy ↦ hy.ne)
    refine le_of_tendsto (b := 0) hsl (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_)
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hp_anti (hy.trans hz).le hz.le hy).le) (sub_nonpos.mpr hy.le)
  refine ⟨hp0_mem, hpz_mem, fun z₀ hz₀ ↦ lt_of_le_of_ne (hderiv_nonpos z₀ hz₀) fun hzero ↦ ?_⟩
  let F : ℝ → ℝ := fun y ↦ p y * deriv p y
  have hFz₀ : F z₀ = 0 := by simp [F, hzero]
  have hdF := (hp_ode z₀ hz₀).2.1.hasDerivAt
  have hode₀ := (hp_ode z₀ hz₀).2.2
  rw [hzero, mul_zero, zero_sub] at hode₀
  have hpz₀_pos : 0 < p z₀ := hp0_pos.trans (hpz_mem z₀ hz₀).1
  have hGpz₀_pos := G_pos_of_lt_pbar hpbar hG_diff hG_deriv hG_pbar hpz₀_pos.le (hpz_mem z₀ hz₀).2
  have hdF_neg : deriv F z₀ < 0 := by
    have : 0 < α₁ * G (p z₀) * p z₀ := by positivity
    nlinarith
  have hsl := hdF.tendsto_slope.mono_left (nhdsWithin_mono z₀ (s := Iio z₀) fun _ hy ↦ hy.ne)
  obtain ⟨a, ha_lt, ha_sub⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.mp (hsl.eventually (Iio_mem_nhds hdF_neg))
  rw [mem_Iio] at ha_lt
  let y : ℝ := (a + z₀) / 2
  have hy_lt : y < z₀ := by dsimp [y]; linarith
  have hy_sl : slope F z₀ y < 0 := ha_sub ⟨by dsimp [y]; linarith, hy_lt⟩
  rw [slope_def_field, hFz₀, sub_zero] at hy_sl
  have hFy_pos : 0 < F y := lt_of_not_ge fun hle ↦ by
    linarith [div_nonneg_of_nonpos hle (sub_nonpos.mpr hy_lt.le)]
  have hy_neg : y < 0 := hy_lt.trans hz₀
  have hdy_pos := (mul_pos_iff_of_pos_left (hp0_pos.trans (hpz_mem y hy_neg).1)).mp hFy_pos
  linarith [hderiv_nonpos y hy_neg]

private lemma isRearTWProfile_flux_limits (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    {c : ℝ} (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) {p : ℝ → ℝ} (hp : IsRearTWProfile α₁ μ₁ pbar G c p) :
    Tendsto (deriv p) (𝓝[<] 0) (𝓝 (-c / μ₁)) ∧
      Tendsto (fun z ↦ -p z * deriv p z) atBot (𝓝 0) := by
  obtain ⟨hp0_mem, hpz_mem, hderiv_neg⟩ :=
    isRearTWProfile_range_and_deriv_neg hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hp
  obtain ⟨hp_cont, hp0_pos, _, hp_bot, hp_ode, hp_d0⟩ := hp
  let J : ℝ → ℝ := fun z ↦ c * p z + μ₁ * (p z * deriv p z)
  have hJ_deriv : ∀ z < 0, HasDerivAt J (-α₁ * G (p z) * p z) z := fun z hz ↦ by
    convert (((hp_ode z hz).1.hasDerivAt).const_mul c).add
      (((hp_ode z hz).2.1.hasDerivAt).const_mul μ₁) using 1
    linarith [(hp_ode z hz).2.2]
  have hJ_anti : StrictAntiOn J (Iio 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Iio 0)
      (fun z hz ↦ (hJ_deriv z hz).continuousAt.continuousWithinAt) fun z hz ↦ ?_
    have hz_neg : z < 0 := by simpa [interior_Iio] using hz
    rw [(hJ_deriv z hz_neg).deriv]
    have hpz_pos : 0 < p z := hp0_pos.trans (hpz_mem z hz_neg).1
    have hGp_pos := G_pos_of_lt_pbar hpbar hG_diff hG_deriv hG_pbar hpz_pos.le (hpz_mem z hz_neg).2
    linarith [mul_pos (mul_pos hα₁ hGp_pos) hpz_pos]
  have hG0_pos : 0 < G 0 := G_pos_of_lt_pbar hpbar hG_diff hG_deriv hG_pbar le_rfl hpbar
  let M : ℝ := α₁ * G 0 * pbar
  have hM_pos : 0 < M := by positivity
  have hJM_deriv : ∀ z < 0, HasDerivAt (fun y ↦ J y + M * y) (-α₁ * G (p z) * p z + M * 1) z :=
    fun z hz ↦ (hJ_deriv z hz).add ((hasDerivAt_id z).const_mul M)
  have hJM_mono : MonotoneOn (fun z ↦ J z + M * z) (Ioo (-1) 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-1) 0)
      (fun z hz ↦ (hJM_deriv z hz.2).continuousAt.continuousWithinAt)
      (fun z hz ↦ by
        have hz_oo : z ∈ Ioo (-1) 0 := by simpa [interior_Ioo] using hz
        exact (hJM_deriv z hz_oo.2).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
    have hz_oo : z ∈ Ioo (-1) 0 := by simpa [interior_Ioo] using hz
    rw [(hJM_deriv z hz_oo.2).deriv]
    have hpz_pos : 0 < p z := hp0_pos.trans (hpz_mem z hz_oo.2).1
    have hGp_le := (G_strictAntiOn_Ici hG_diff hG_deriv le_rfl hpz_pos.le hpz_pos).le
    have hGp_nn :=
      (G_pos_of_lt_pbar hpbar hG_diff hG_deriv hG_pbar hpz_pos.le (hpz_mem z hz_oo.2).2).le
    have hle1 : α₁ * G (p z) * p z ≤ α₁ * G 0 * pbar :=
      (mul_le_mul_of_nonneg_left (hpz_mem z hz_oo.2).2.le (mul_nonneg hα₁.le hGp_nn)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGp_le hα₁.le) hpbar.le)
    dsimp [M]; linarith
  have hJ_bdd_0 : BddBelow (J '' Ioo (-1 / 2) 0) := by
    refine ⟨J (-1 / 2) - M / 2, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hm := hJM_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith [hz.1], hz.2⟩ hz.1.le
    dsimp at hm; linarith [mul_neg_of_pos_of_neg hM_pos hz.2]
  let J₀ : ℝ := sInf (J '' Ioo (-1 / 2) 0)
  have hJ_tend_0 : Tendsto J (𝓝[<] 0) (𝓝 J₀) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 / 2 : ℝ) < 0)] with z hz
      exact ha.trans_le (csInf_le hJ_bdd_0 ⟨z, hz, rfl⟩)
    · have hne0 : (J '' Ioo (-1 / 2) 0).Nonempty := ⟨J (-1 / 4), -1 / 4, by norm_num, rfl⟩
      obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz₁_lt⟩ := exists_lt_of_csInf_lt hne0 hb
      filter_upwards [Ioo_mem_nhdsLT hz₁.2] with z hz
      exact (hJ_anti hz₁.2 hz.2 hz.1).trans hz₁_lt
  have hp_tend_0 : Tendsto p (𝓝[<] 0) (𝓝 (p 0)) :=
    (hp_cont 0 (le_rfl : (0 : ℝ) ≤ 0)).tendsto.mono_left (nhdsWithin_mono 0 Iio_subset_Iic_self)
  let L : ℝ := (J₀ - c * p 0) / (μ₁ * p 0)
  have hdp_tend_L : Tendsto (deriv p) (𝓝[<] 0) (𝓝 L) := by
    refine ((hJ_tend_0.sub (hp_tend_0.const_mul c)).div
      (hp_tend_0.const_mul μ₁) (mul_pos hμ₁ hp0_pos).ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hpz_ne : p z ≠ 0 := (hp0_pos.trans (hpz_mem z hz).1).ne'
    have hμ_ne : μ₁ ≠ 0 := hμ₁.ne'; dsimp [J]; field_simp; ring
  have hd_L : HasDerivWithinAt p L (Iic 0) 0 := hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun y hy ↦ (hp_ode y hy).1.differentiableWithinAt)
    ((hp_cont 0 (le_rfl : (0 : ℝ) ≤ 0)).mono Iio_subset_Iic_self) self_mem_nhdsWithin hdp_tend_L
  have hL_eq : L = -c / μ₁ :=
    (hd_L.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hp_d0.derivWithin (uniqueDiffWithinAt_Iic 0))
  have hJ_lt_cpbar : ∀ z < 0, J z < c * pbar := fun z hz ↦ by
    have hneg := mul_neg_of_pos_of_neg hμ₁
      (mul_neg_of_pos_of_neg (hp0_pos.trans (hpz_mem z hz).1) (hderiv_neg z hz))
    dsimp [J]; linarith [mul_lt_mul_of_pos_left (hpz_mem z hz).2 hc]
  have hJ_bdd_bot : BddAbove (J '' Iio 0) :=
    ⟨c * pbar, by rintro _ ⟨z, hz, rfl⟩; exact (hJ_lt_cpbar z hz).le⟩
  let J_bot : ℝ := sSup (J '' Iio 0)
  have hne_bot : (J '' Iio 0).Nonempty := ⟨J (-1), -1, by norm_num, rfl⟩
  have hJ_tend_bot : Tendsto J atBot (𝓝 J_bot) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨_, ⟨z₁, hz₁, rfl⟩, ha_lt⟩ := exists_lt_of_lt_csSup hne_bot ha
      filter_upwards [eventually_lt_atBot z₁] with z hz
      exact ha_lt.trans (hJ_anti (hz.trans hz₁) hz₁ hz)
    · filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
      exact (le_csSup hJ_bdd_bot ⟨z, hz, rfl⟩).trans_lt hb
  have hJ_bot_eq : J_bot = c * pbar := by
    refine le_antisymm
      (csSup_le hne_bot (by rintro _ ⟨z, hz, rfl⟩; exact (hJ_lt_cpbar z hz).le)) ?_
    by_contra hlt; push Not at hlt
    let ε : ℝ := (c * pbar - J_bot) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨z₀, hz₀_prop⟩ := eventually_atBot.mp
      ((eventually_lt_atBot (0 : ℝ)).and
        ((hp_bot.const_mul c).eventually (Ioi_mem_nhds (show c * pbar - ε < c * pbar by linarith))))
    have hz₀_lt : z₀ < 0 := (hz₀_prop z₀ le_rfl).1
    let δ : ℝ := ε / (μ₁ * pbar)
    have hδ_pos : 0 < δ := by positivity
    have hdp_le : ∀ z ≤ z₀, deriv p z ≤ -δ := fun z hz ↦ by
      have hz_neg : z < 0 := hz.trans_lt hz₀_lt
      have hJz_le : J z ≤ J_bot := le_csSup hJ_bdd_bot ⟨z, hz_neg, rfl⟩
      have hcpz_gt : c * pbar - ε < c * p z := (hz₀_prop z hz).2
      have hflux_le : μ₁ * (p z * deriv p z) ≤ -ε := by dsimp [J, ε] at hcpz_gt ⊢; linarith
      have hpz_pos : 0 < p z := hp0_pos.trans (hpz_mem z hz_neg).1
      have h1 : deriv p z ≤ -(ε / (μ₁ * p z)) := by
        rw [← neg_div, le_div_iff₀ (mul_pos hμ₁ hpz_pos)]; linarith
      have h2 := div_le_div_of_nonneg_left hε_pos.le (mul_pos hμ₁ hpz_pos)
        (mul_le_mul_of_nonneg_left (hpz_mem z hz_neg).2.le hμ₁.le)
      dsimp [δ]; linarith
    have hant_lin : AntitoneOn (fun z ↦ p z + δ * z) (Iic z₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic z₀)
        ((hp_cont.mono (Iic_subset_Iic.mpr hz₀_lt.le)).add (continuousOn_const.mul continuousOn_id))
        (fun z hz ↦ by
          have hz_lt : z < z₀ := by simpa [interior_Iic] using hz
          exact ((hp_ode z (hz_lt.trans hz₀_lt)).1.hasDerivAt.add
            ((hasDerivAt_id z).const_mul δ)).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
      have hz_lt : z < z₀ := by simpa [interior_Iic] using hz
      have hd : HasDerivAt (fun y ↦ p y + δ * y) (deriv p z + δ * 1) z :=
        (hp_ode z (hz_lt.trans hz₀_lt)).1.hasDerivAt.add ((hasDerivAt_id z).const_mul δ)
      rw [hd.deriv]; linarith [hdp_le z hz_lt.le]
    let z₁ : ℝ := z₀ - (pbar + 1) / δ
    have hz₁_le : z₁ ≤ z₀ := by dsimp [z₁]; linarith [show 0 < (pbar + 1) / δ by positivity]
    have hineq := hant_lin hz₁_le le_rfl hz₁_le; dsimp at hineq
    have hδ_mul : δ * (z₀ - z₁) = pbar + 1 := by dsimp [z₁]; field_simp [hδ_pos.ne']; ring
    linarith [hp0_pos.trans (hpz_mem z₀ hz₀_lt).1, (hpz_mem z₁ (hz₁_le.trans_lt hz₀_lt)).2]
  rw [hL_eq] at hdp_tend_L; rw [hJ_bot_eq] at hJ_tend_bot
  refine ⟨hdp_tend_L, ?_⟩
  have hflux_bot : Tendsto (fun z ↦ (c * p z - J z) / μ₁) atBot (𝓝 0) := by
    simpa [sub_self, zero_div] using ((hp_bot.const_mul c).sub hJ_tend_bot).div_const μ₁
  refine hflux_bot.congr' (eventually_of_mem (eventually_lt_atBot (0 : ℝ)) fun z _ ↦ ?_)
  have hμ_ne : μ₁ ≠ 0 := hμ₁.ne'; dsimp [J]; field_simp; ring

private lemma exists_right_inverse_of_strictAntiOn_Iic {p pbar : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Iic 0)) (hf_anti : StrictAntiOn f (Iic 0))
    (hf_bot : Tendsto f atBot (𝓝 pbar)) (hf0_lt : f 0 < pbar)
    (hf_lt_pbar : ∀ z < 0, f z ∈ Ioo (f 0) pbar)
    (hf_diff : ∀ z < 0, DifferentiableAt ℝ f z) (hf_deriv_neg : ∀ z < 0, deriv f z < 0)
    (hp_eq : p = f 0) :
    ∃ ψ : ℝ → ℝ, ψ p = 0 ∧ (∀ q ∈ Ico p pbar, ψ q ≤ 0 ∧ f (ψ q) = q) ∧
      (∀ z ≤ 0, ψ (f z) = z) ∧ (∀ q ∈ Ioo p pbar, ψ q < 0) ∧
      ContinuousOn ψ (Ico p pbar) ∧ Tendsto ψ (𝓝[<] pbar) atBot ∧
      (∀ q ∈ Ioo p pbar, HasDerivAt ψ (1 / deriv f (ψ q)) q) := by
  subst hp_eq
  have hf_surj : ∀ q ∈ Ico (f 0) pbar, ∃ z ∈ Iic (0 : ℝ), f z = q := fun q hq ↦ by
    obtain ⟨z₁, hz₁_prop⟩ := eventually_atBot.mp
      ((eventually_lt_atBot (0 : ℝ)).and (hf_bot.eventually (Ioi_mem_nhds hq.2)))
    obtain ⟨z, hz_Icc, hz_eq⟩ := intermediate_value_Icc' (hz₁_prop z₁ le_rfl).1.le
      (hf_cont.mono Icc_subset_Iic_self) ⟨hq.1, (hz₁_prop z₁ le_rfl).2.le⟩
    exact ⟨z, hz_Icc.2, hz_eq⟩
  let ψ : ℝ → ℝ := fun q ↦
    @dite _ (∃ z : ℝ, z ∈ Iic 0 ∧ f z = q) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ 0)
  have hψ_spec : ∀ q ∈ Ico (f 0) pbar, ψ q ≤ 0 ∧ f (ψ q) = q := fun q hq ↦ by
    obtain ⟨z, hz_le, hz_eq⟩ := hf_surj q hq
    have hex : ∃ z, z ∈ Iic 0 ∧ f z = q := ⟨z, hz_le, hz_eq⟩
    dsimp [ψ]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
  have hψ_left_inv : ∀ z ≤ 0, ψ (f z) = z := fun z hz ↦ by
    have hfz_Ico : f z ∈ Ico (f 0) pbar := by
      rcases eq_or_lt_of_le hz with rfl | hlt
      · exact ⟨le_rfl, hf0_lt⟩
      · exact ⟨(hf_lt_pbar z hlt).1.le, (hf_lt_pbar z hlt).2⟩
    exact hf_anti.injOn (hψ_spec (f z) hfz_Ico).1 hz (hψ_spec (f z) hfz_Ico).2
  have hψ_neg : ∀ q ∈ Ioo (f 0) pbar, ψ q < 0 := fun q hq ↦
    lt_of_le_of_ne (hψ_spec q ⟨hq.1.le, hq.2⟩).1 fun h0 ↦ by
      have heq := (hψ_spec q ⟨hq.1.le, hq.2⟩).2; rw [h0] at heq; linarith [hq.1]
  have hψ_cont : ContinuousOn ψ (Ico (f 0) pbar) := fun q₀ hq₀ ↦ by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have ha_le : a ≤ 0 := ha.le.trans (hψ_spec q₀ hq₀).1
      have hpa_gt : q₀ < f a := by
        rw [← (hψ_spec q₀ hq₀).2]; exact hf_anti ha_le (hψ_spec q₀ hq₀).1 ha
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hpa_gt)] with q hq_mem hq_lt
      rw [mem_Iio] at hq_lt; obtain ⟨hψq_le, hψq_eq⟩ := hψ_spec q hq_mem
      exact lt_of_not_ge fun hle ↦ by linarith [hf_anti.antitoneOn hψq_le ha_le hle]
    · by_cases hb0 : 0 < b
      · filter_upwards [self_mem_nhdsWithin] with q hq_mem
        exact (hψ_spec q hq_mem).1.trans_lt hb0
      · push Not at hb0
        have hpb_lt : f b < q₀ := by
          rw [← (hψ_spec q₀ hq₀).2]; exact hf_anti (hψ_spec q₀ hq₀).1 hb0 hb
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds hpb_lt)] with q hq_mem hq_gt
        rw [mem_Ioi] at hq_gt; obtain ⟨hψq_le, hψq_eq⟩ := hψ_spec q hq_mem
        exact lt_of_not_ge fun hge ↦ by linarith [hf_anti.antitoneOn hb0 hψq_le hge]
  have hψ_bot : Tendsto ψ (𝓝[<] pbar) atBot := by
    refine tendsto_atBot.mpr fun B ↦ ?_
    let z₁ : ℝ := min B (-1)
    have hz₁_neg : z₁ < 0 := (min_le_right B (-1)).trans_lt (by norm_num)
    have hpz₁ := hf_lt_pbar z₁ hz₁_neg
    filter_upwards [Ioo_mem_nhdsLT hpz₁.2] with q hq
    obtain ⟨hψq_le, hψq_eq⟩ := hψ_spec q ⟨(hpz₁.1.trans hq.1).le, hq.2⟩
    have hlt_z₁ : ψ q < z₁ := lt_of_not_ge fun hge ↦ by
      linarith [hf_anti.antitoneOn hz₁_neg.le hψq_le hge, hq.1]
    exact hlt_z₁.le.trans (min_le_left B (-1))
  refine ⟨ψ, hψ_left_inv 0 le_rfl, hψ_spec, hψ_left_inv, hψ_neg, hψ_cont, hψ_bot, fun q hq ↦ ?_⟩
  have hcat := (hψ_cont.mono Ioo_subset_Ico_self q hq).continuousAt (Ioo_mem_nhds hq.1 hq.2)
  have hψq_neg := hψ_neg q hq
  have hinv : ∀ᶠ u in 𝓝 q, f (ψ u) = u := by
    filter_upwards [Ioo_mem_nhds hq.1 hq.2] with u hu; exact (hψ_spec u ⟨hu.1.le, hu.2⟩).2
  simpa only [one_div] using HasDerivAt.of_local_left_inverse hcat
    (hf_diff (ψ q) hψq_neg).hasDerivAt (hf_deriv_neg (ψ q) hψq_neg).ne hinv

/-- **Uniqueness and characterization of rear travelling-wave profiles**: every solution `p` of
`IsRearTWProfile α₁ μ₁ pbar G c p` has `p 0 ∈ (0, pbar)`, vanishes the shooting defect
`shootingDefect α₁ μ₁ pbar G c (p 0) = 0`, and coincides with `rearPressure α₁ μ₁ pbar G c (p 0)`
throughout `(-∞, 0]`. -/
theorem eq_rearPressure_of_isRearTWProfile (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    {c : ℝ} (hc : 0 < c) (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) {p : ℝ → ℝ} (hp : IsRearTWProfile α₁ μ₁ pbar G c p) :
    p 0 ∈ Ioo 0 pbar ∧ shootingDefect α₁ μ₁ pbar G c (p 0) = 0 ∧
      EqOn p (rearPressure α₁ μ₁ pbar G c (p 0)) (Iic 0) := by
  obtain ⟨hp0_mem, hpz_mem, hderiv_neg⟩ :=
    isRearTWProfile_range_and_deriv_neg hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hp
  obtain ⟨hdp_left, hflux_bot⟩ :=
    isRearTWProfile_flux_limits hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp
  obtain ⟨hp_cont, hp0_pos, hp_anti, hp_bot, hp_ode, _⟩ := hp
  obtain ⟨ψ, hψ_p0, hψ_spec, hψ_left_inv, hψ_neg, hψ_cont, hψ_bot, hψ_deriv⟩ :=
    exists_right_inverse_of_strictAntiOn_Iic hp_cont hp_anti hp_bot hp0_mem.2 hpz_mem
      (fun z hz ↦ (hp_ode z hz).1) hderiv_neg rfl
  let W : ℝ → ℝ := fun q ↦
    if q ≤ p 0 then (c / μ₁) * p 0 else if q < pbar then -q * deriv p (ψ q) else 0
  have hW_p0 : W (p 0) = (c / μ₁) * p 0 := by simp [W]
  have hW_pbar : W pbar = 0 := by simp [W, not_le.mpr hp0_mem.2]
  have hW_Ioo : ∀ q ∈ Ioo (p 0) pbar, W q = -q * deriv p (ψ q) := fun q hq ↦ by
    simp [W, not_le.mpr hq.1, hq.2]
  have hW_pos : ∀ q ∈ Ico (p 0) pbar, 0 < W q := fun q hq ↦ by
    rcases eq_or_lt_of_le hq.1 with rfl | hlt
    · rw [hW_p0]; positivity
    · rw [hW_Ioo q ⟨hlt, hq.2⟩]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hp0_pos.trans hlt))
        (hderiv_neg (ψ q) (hψ_neg q ⟨hlt, hq.2⟩))
  have hW_deriv : ∀ q ∈ Ioo (p 0) pbar,
      HasDerivAt W (c / μ₁ - (α₁ / μ₁) * q ^ 2 * G q / W q) q := fun q hq ↦ by
    let F : ℝ → ℝ := fun y ↦ p y * deriv p y
    have hz_neg : ψ q < 0 := hψ_neg q hq
    have hpz_eq : p (ψ q) = q := (hψ_spec q ⟨hq.1.le, hq.2⟩).2
    have hdF : HasDerivAt F (deriv F (ψ q)) (ψ q) := (hp_ode (ψ q) hz_neg).2.1.hasDerivAt
    have hdF_val : deriv F (ψ q) = -(c / μ₁) * deriv p (ψ q) - (α₁ / μ₁) * G q * q := by
      have hode_z := (hp_ode (ψ q) hz_neg).2.2; rw [hpz_eq] at hode_z
      have hμ_ne : μ₁ ≠ 0 := hμ₁.ne'; field_simp; linarith
    have hcomp : HasDerivAt (fun u ↦ -F (ψ u)) (-(deriv F (ψ q) * (1 / deriv p (ψ q)))) q :=
      (HasDerivAt.comp q hdF (hψ_deriv q hq)).neg
    have hev : (fun u ↦ -F (ψ u)) =ᶠ[𝓝 q] W := by
      filter_upwards [Ioo_mem_nhds hq.1 hq.2] with u hu
      rw [hW_Ioo u hu]; dsimp [F]; rw [(hψ_spec u ⟨hu.1.le, hu.2⟩).2, neg_mul]
    refine (hcomp.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    have hdpz_ne : deriv p (ψ q) ≠ 0 := (hderiv_neg (ψ q) hz_neg).ne
    have hWq_ne : W q ≠ 0 := (hW_pos q ⟨hq.1.le, hq.2⟩).ne'
    have hq_ne : q ≠ 0 := (hp0_pos.trans hq.1).ne'
    have hdpz_val : deriv p (ψ q) = -W q / q := by rw [hW_Ioo q hq]; field_simp
    rw [hdF_val]
    calc -((-(c / μ₁) * deriv p (ψ q) - (α₁ / μ₁) * G q * q) * (1 / deriv p (ψ q)))
        = c / μ₁ + (α₁ / μ₁) * G q * q / (-W q / q) := by rw [← hdpz_val]; field_simp; ring
      _ = c / μ₁ - (α₁ / μ₁) * q ^ 2 * G q / W q := by field_simp; ring
  have hW_cont : ContinuousOn W (Icc (p 0) pbar) := fun q hq ↦ by
    rcases eq_or_lt_of_le hq.1 with rfl | hgt
    · have hψ_tend0 : Tendsto ψ (𝓝[>] (p 0)) (𝓝[<] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,
          eventually_of_mem (Ioo_mem_nhdsGT hp0_mem.2) fun u hu ↦ hψ_neg u hu⟩
        have hc0 := (hψ_cont (p 0) ⟨le_rfl, hp0_mem.2⟩).tendsto.mono_left
          (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hp0_mem.2) Ioo_subset_Ico_self))
        rwa [hψ_p0] at hc0
      have hlim_gt : Tendsto W (𝓝[>] (p 0)) (𝓝 (W (p 0))) := by
        rw [hW_p0]
        have hmul := (tendsto_id.neg.mono_left nhdsWithin_le_nhds).mul (hdp_left.comp hψ_tend0)
        rw [show -p 0 * (-c / μ₁) = (c / μ₁) * p 0 by ring] at hmul
        exact hmul.congr' (eventually_of_mem (Ioo_mem_nhdsGT hp0_mem.2) fun u hu ↦
          (hW_Ioo u hu).symm)
      have hnhds : 𝓝[Icc (p 0) pbar] (p 0) ≤ 𝓝[>] (p 0) ⊔ pure (p 0) := fun s hs ↦ by
        rw [mem_sup, mem_pure] at hs
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (mem_nhdsWithin_iff_eventually.mp hs.1)] with u hu_Icc hu_gt
        exact (eq_or_lt_of_le hu_Icc.1).elim (fun h ↦ h ▸ hs.2) fun h ↦ hu_gt h
      exact (tendsto_sup.mpr ⟨hlim_gt, tendsto_pure_nhds _ _⟩).mono_left hnhds
    · rcases eq_or_lt_of_le hq.2 with hqpbar | hlt
      · rw [hqpbar]
        have hlim_lt : Tendsto W (𝓝[<] pbar) (𝓝 (W pbar)) := by
          rw [hW_pbar]
          refine (hflux_bot.comp hψ_bot).congr'
            (eventually_of_mem (Ioo_mem_nhdsLT hp0_mem.2) fun u hu ↦ ?_)
          change -p (ψ u) * deriv p (ψ u) = W u
          rw [(hψ_spec u ⟨hu.1.le, hu.2⟩).2, hW_Ioo u hu]
        have hnhds : 𝓝[Icc (p 0) pbar] pbar ≤ 𝓝[<] pbar ⊔ pure pbar := fun s hs ↦ by
          rw [mem_sup, mem_pure] at hs
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (mem_nhdsWithin_iff_eventually.mp hs.1)] with u hu_Icc hu_lt
          exact (eq_or_lt_of_le hu_Icc.2).elim (fun h ↦ h ▸ hs.2) fun h ↦ hu_lt h
        exact (tendsto_sup.mpr ⟨hlim_lt, tendsto_pure_nhds _ _⟩).mono_left hnhds
      · exact (hW_deriv q ⟨hgt, hlt⟩).continuousAt.continuousWithinAt
  have hW_eq_rf := rearFlux_eq_on_Icc hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp0_mem
    hW_cont hW_pbar hW_pos hW_deriv
  have hdef_zero : shootingDefect α₁ μ₁ pbar G c (p 0) = 0 := by
    rw [shootingDefect_def, ← hW_eq_rf ⟨le_rfl, hp0_mem.2.le⟩, hW_p0, sub_self]
  refine ⟨hp0_mem, hdef_zero, fun z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz with rfl | hz_neg
  · simp
  · have hpz_oo := hpz_mem z hz_neg
    have htof_pz : rearTimeOfFlight α₁ μ₁ pbar G c (p 0) (p z) = -z := by
      rw [rearTimeOfFlight_def]
      have hd_negψ : ∀ q ∈ Ioo (p 0) (p z),
          HasDerivAt (fun u ↦ -ψ u) (q / rearFlux α₁ μ₁ pbar G c q) q := fun q hq ↦ by
        have hq_oo : q ∈ Ioo (p 0) pbar := ⟨hq.1, hq.2.trans hpz_oo.2⟩
        refine (hψ_deriv q hq_oo).neg.congr_deriv ?_
        have hrf_q : rearFlux α₁ μ₁ pbar G c q = -q * deriv p (ψ q) := by
          rw [← hW_eq_rf ⟨hq_oo.1.le, hq_oo.2.le⟩, hW_Ioo q hq_oo]
        have hq_ne : q ≠ 0 := (hp0_pos.trans hq_oo.1).ne'
        have hdp_ne : deriv p (ψ q) ≠ 0 := (hderiv_neg (ψ q) (hψ_neg q hq_oo)).ne
        rw [hrf_q]; field_simp
      have hint : IntervalIntegrable (fun q ↦ q / rearFlux α₁ μ₁ pbar G c q) volume (p 0) (p z) :=
        ((continuousOn_div_rearFlux hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar).mono
          (by rw [uIcc_of_le hpz_oo.1.le]; exact Icc_subset_Ioo hp0_mem.1 hpz_oo.2)
          ).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpz_oo.1.le
        (hψ_cont.mono (Icc_subset_Ico_right hpz_oo.2)).neg hd_negψ hint]
      simp [hψ_left_inv z hz, hψ_p0]
    exact (strictMonoOn_rearTimeOfFlight hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar
      hp0_mem).injOn ⟨hpz_oo.1.le, hpz_oo.2⟩
      (rearPressure_mem_Ico hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar hp0_mem hz)
      (htof_pz.trans (rearTimeOfFlight_rearPressure hα₁ hμ₁ hpbar hc hG_diff hG_deriv hG_pbar
        hp0_mem hz).symm)

/-- Roots of `shootingDefect α₁ μ₁ pbar G c` in `(0, pbar]` are strictly antitone in the wave
speed `c > 0`. -/
theorem shootingDefect_zero_strictAnti_c (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) {c₁ c₂ p₁ p₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    (hp₁ : p₁ ∈ Ioc 0 pbar) (hp₂ : p₂ ∈ Ioc 0 pbar)
    (hdef₁ : shootingDefect α₁ μ₁ pbar G c₁ p₁ = 0)
    (hdef₂ : shootingDefect α₁ μ₁ pbar G c₂ p₂ = 0) :
    p₂ < p₁ := by
  have hlt_c := shootingDefect_strictMono_c hα₁ hμ₁ hpbar hc₁ hc hp₁ hG_diff hG_deriv hG_pbar
  rw [hdef₁, ← hdef₂] at hlt_c
  by_contra hnot; push Not at hnot
  linarith [(shootingDefect_strictMono_p hα₁ hμ₁ hpbar (hc₁.trans hc)
    hG_diff hG_deriv hG_pbar).monotoneOn hp₁ hp₂ hnot]

/-- **Strict speed antitonicity of the rear interface pressure**: if `0 < c₁ < c₂` and `p₁, p₂`
solve the rear boundary-value problem at wave speeds `c₁, c₂`, then `p₂ 0 < p₁ 0`. -/
theorem rearTWProfile_zero_strictAnti_c (hα₁ : 0 < α₁) (hμ₁ : 0 < μ₁) (hpbar : 0 < pbar)
    (hG_diff : DifferentiableOn ℝ G (Ici 0))
    (hG_deriv : ∀ q ∈ Ici 0, derivWithin G (Ici 0) q < 0)
    (hG_pbar : G pbar = 0) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ < c₂)
    {p₁ p₂ : ℝ → ℝ} (hp₁ : IsRearTWProfile α₁ μ₁ pbar G c₁ p₁)
    (hp₂ : IsRearTWProfile α₁ μ₁ pbar G c₂ p₂) :
    p₂ 0 < p₁ 0 := by
  obtain ⟨hm₁, hd₁, _⟩ :=
    eq_rearPressure_of_isRearTWProfile hα₁ hμ₁ hpbar hc₁ hG_diff hG_deriv hG_pbar hp₁
  obtain ⟨hm₂, hd₂, _⟩ :=
    eq_rearPressure_of_isRearTWProfile hα₁ hμ₁ hpbar (hc₁.trans hc) hG_diff hG_deriv hG_pbar hp₂
  exact shootingDefect_zero_strictAnti_c hα₁ hμ₁ hpbar hG_diff hG_deriv hG_pbar hc₁ hc
    ⟨hm₁.1, hm₁.2.le⟩ ⟨hm₂.1, hm₂.2.le⟩ hd₁ hd₂

end RearBVPAndMonotonicity


end Papers.arxiv_2412_08535
