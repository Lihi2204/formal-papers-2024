module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devika Khurana, Sascha Desmettre, Evelyn Buckwar, "Exact simulation of the first-passage time of
SDEs to time-dependent thresholds", arXiv:2412.13060 (v1), https://arxiv.org/abs/2412.13060.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.BrownianMotion.MovingBoundary.Fortet
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2412_13060.AppendixABesselBridge

import PaperLib.Probability.StochasticCalculus.Girsanov
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Appendices A (Part II) & B: Killed Brownian / 3D Bessel Equivalence and Herrmann–Tanré Scheme

This module formalizes Proposition A.1 (exact killed 1D Brownian / 3D Bessel path-space radial
equivalence for constant and linear thresholds, together with a curved-boundary counterexample and
Wiener-space witness) and Appendix B (Herrmann–Tanré tilted-line step invariants and sign
counterexamples) from Khurana, Desmettre, and Buckwar (`arXiv:2412.13060v1`).

## Main declarations

* `Papers.«arxiv-2412.13060».lintegral_killed_below_threshold_eq_bessel3D`,
  `integral_killed_below_threshold_eq_bessel3D`,
  `lintegral_killed_below_linear_threshold_eq_bessel3D`,
  `integral_killed_below_linear_threshold_eq_bessel3D`,
  `curved_boundary_killed_ratio_ne_const`, `exists_gluedWiener_besselBridge3D_and_killed_witness`:
  killed Brownian / 3D Bessel equivalence for constant and linear thresholds, curved counterexample,
  and Wiener-space inhabitation witness.
* `Papers.«arxiv-2412.13060».htStepUpper`, `htStepLower`, `htStepUpper_pos_and_below`,
  `htStepLower_pos_and_above`, `htStepUpper_printed_sign_counterexample`,
  `htStepLower_initial_sign_negative`: Appendix B Herrmann–Tanré tilted-line step invariants and
  counterexamples.

## Source correspondence

* `arXiv:2412.13060v1`, Appendix A, Proposition A.1 (lines 773–775) and Appendix B (lines 777–806).

## Formalization notes

1. Appendix A, Proposition A.1 (lines 771–775): the untitled 3D Bessel bridge invariance holds for
   constant and linear moving thresholds `β(s) = a s + b` (where the Girsanov weight depends only
   on the terminal value `R_t`, `lintegral_killed_below_linear_threshold_eq_bessel3D`), but fails
   for curved thresholds with `β'' ≠ 0` (`curved_boundary_killed_ratio_ne_const`).
2. Appendix B, upper curvy threshold table (line 785): `r > ρ` with `ρ ≤ inf β'` omits the minus
   sign on `inf β'`; the required condition is `r > -inf β'`
   (`htStepUpper_printed_sign_counterexample`, repaired in `htStepUpper_pos_and_below`).
3. Appendix B, lower curvy threshold initialization (line 802): when `β 0 < 0`, setting `H = β 0`
   gives a negative initial distance (`htStepLower_initial_sign_negative`), whereas `-β 0 > 0`
   is the positive distance to the lower threshold.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set TauCeti
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_13060

/-! ### 1. Killed Brownian / 3D Bessel Path Equivalence and Curved Counterexample -/

section BesselKilledAppendixA

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Constant-threshold killed Brownian / 3D Bessel radial equivalence (`lintegral` form)**:
for a 1D Brownian motion `B` starting at `x₀ < b` and an independent 3D Brownian motion `W`, the
path-space law of the distance to the threshold `s ↦ b - (x₀ + B s)` killed upon hitting `b`
equals `(b - x₀)` times `bessel3D (b - x₀) W` weighted by `1 / R_t`. -/
theorem lintegral_killed_below_threshold_eq_bessel3D {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {W : Fin 3 → ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hW : IsIndepBrownian W P')
    (hB_cont : ∀ ω, Continuous (B · ω)) (hW_cont : ∀ i ω', Continuous (W i · ω'))
    {x₀ b : ℝ} (hxb : x₀ < b) {t : ℝ≥0} (ht : 0 < t)
    {F : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let γB : Ω → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω ↦
      ⟨fun s ↦ b - (x₀ + B s.1 ω),
        continuous_const.sub (continuous_const.add ((hB_cont ω).comp continuous_subtype_val))⟩
    let γR : Ω' → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω' ↦
      ⟨fun s ↦ bessel3D (b - x₀) W s.1 ω',
        (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩
    ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < b}.indicator (fun ω ↦ F (γB ω)) ω ∂P =
      ENNReal.ofReal (b - x₀) *
        ∫⁻ ω', F (γR ω') / ENNReal.ofReal (bessel3D (b - x₀) W t ω') ∂P' := by
  intro γB γR
  let B' : ℝ≥0 → Ω → ℝ := fun s ω ↦ -B s ω
  have hB' : IsBrownianReal B' P :=
    ⟨hB.toIsPreBrownianReal.neg, hB.cont.mono fun _ hc ↦ hc.neg⟩
  have hB'_cont (ω : Ω) : Continuous (B' · ω) := (hB_cont ω).neg
  have hmain := lintegral_killed_path_eq_bessel3D hB' hW hB'_cont hW_cont
    (sub_pos.mpr hxb) ht hF
  have hset : {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < b} =
      {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < (b - x₀) + B' s ω} := by
    ext ω; simp only [mem_ofPred_eq, B']
    exact forall₂_congr fun s _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hγ : ∀ ω, γB ω = ⟨fun s ↦ (b - x₀) + B' s.1 ω,
      continuous_const.add ((hB'_cont ω).comp continuous_subtype_val)⟩ := fun ω ↦ by
    ext s; simp only [γB, B', ContinuousMap.coe_mk]; ring
  rw [hset]
  simpa only [hγ] using hmain

/-- **Constant-threshold killed Brownian / 3D Bessel radial equivalence (Bochner-integral form)**
for a 1D Brownian motion `B` below a constant threshold `b > x₀`. -/
theorem integral_killed_below_threshold_eq_bessel3D {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {B : ℝ≥0 → Ω → ℝ} {W : Fin 3 → ℝ≥0 → Ω' → ℝ}
    (hB : IsBrownianReal B P) (hW : IsIndepBrownian W P')
    (hB_cont : ∀ ω, Continuous (B · ω)) (hW_cont : ∀ i ω', Continuous (W i · ω'))
    {x₀ b : ℝ} (hxb : x₀ < b) {t : ℝ≥0} (ht : 0 < t)
    {F : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ} (hF : Measurable F) (hF_nn : ∀ γ, 0 ≤ F γ)
    (hint : Integrable (fun ω' ↦
      F ⟨fun s ↦ bessel3D (b - x₀) W s.1 ω',
        (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩ /
      bessel3D (b - x₀) W t ω') P') :
    let γB : Ω → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω ↦
      ⟨fun s ↦ b - (x₀ + B s.1 ω),
        continuous_const.sub (continuous_const.add ((hB_cont ω).comp continuous_subtype_val))⟩
    let γR : Ω' → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω' ↦
      ⟨fun s ↦ bessel3D (b - x₀) W s.1 ω',
        (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩
    ∫ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < b}.indicator (fun ω ↦ F (γB ω)) ω ∂P =
      (b - x₀) * ∫ ω', F (γR ω') / bessel3D (b - x₀) W t ω' ∂P' := by
  intro γB γR
  let B' : ℝ≥0 → Ω → ℝ := fun s ω ↦ -B s ω
  have hB' : IsBrownianReal B' P :=
    ⟨hB.toIsPreBrownianReal.neg, hB.cont.mono fun _ hc ↦ hc.neg⟩
  have hB'_cont (ω : Ω) : Continuous (B' · ω) := (hB_cont ω).neg
  have hmain := integral_killed_path_eq_bessel3D hB' hW hB'_cont hW_cont
    (sub_pos.mpr hxb) ht hF hF_nn hint
  have hset : {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < b} =
      {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, 0 < (b - x₀) + B' s ω} := by
    ext ω; simp only [mem_ofPred_eq, B']
    exact forall₂_congr fun s _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hγ : ∀ ω, γB ω = ⟨fun s ↦ (b - x₀) + B' s.1 ω,
      continuous_const.add ((hB'_cont ω).comp continuous_subtype_val)⟩ := fun ω ↦ by
    ext s; simp only [γB, B', ContinuousMap.coe_mk]; ring
  rw [hset]
  simpa only [hγ] using hmain

/-- **Linear-moving-threshold killed Brownian / 3D Bessel radial equivalence (`lintegral` form)**:
for a filtered 1D Brownian motion `B` starting at `x₀ < b` and a linear moving threshold
`s ↦ a * s + b`, the path-space law of the boundary gap `s ↦ a * s + b - (x₀ + B s)` killed upon
hitting the linear threshold equals `(b - x₀)` times `bessel3D (b - x₀) W` weighted by the
terminal-only factor `exp (-a * (b - x₀) - (1 / 2) * a ^ 2 * t + a * R_t) / R_t`. -/
theorem lintegral_killed_below_linear_threshold_eq_bessel3D {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {W : Fin 3 → ℝ≥0 → Ω' → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hW : IsIndepBrownian W P')
    (hB_cont : ∀ ω, Continuous (B · ω)) (hW_cont : ∀ i ω', Continuous (W i · ω'))
    (a : ℝ) {x₀ b : ℝ} (hxb : x₀ < b) {t : ℝ≥0} (ht : 0 < t)
    {F : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ≥0∞} (hF : Measurable F) :
    let γB : Ω → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω ↦
      ⟨fun s ↦ a * (s.1 : ℝ) + b - (x₀ + B s.1 ω),
        ((continuous_const.mul (NNReal.continuous_coe.comp continuous_subtype_val)).add
          continuous_const).sub (continuous_const.add ((hB_cont ω).comp continuous_subtype_val))⟩
    let γR : Ω' → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω' ↦
      ⟨fun s ↦ bessel3D (b - x₀) W s.1 ω',
        (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩
    ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < a * (s : ℝ) + b}.indicator
        (fun ω ↦ F (γB ω)) ω ∂P =
      ENNReal.ofReal (b - x₀) * ∫⁻ ω',
        ENNReal.ofReal (Real.exp (-a * (b - x₀) - (1 / 2) * a ^ 2 * (t : ℝ) +
          a * bessel3D (b - x₀) W t ω')) * F (γR ω') /
          ENNReal.ofReal (bessel3D (b - x₀) W t ω') ∂P' := by
  intro γB γR
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hcB : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω) := .of_forall hB_cont
  let H : ℝ≥0 → Ω → ℝ := fun _ _ ↦ a
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  obtain ⟨_, _, _, _, hBQ⟩ := hB.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hcB hH_loc
    (T := t) (K := |a|) (fun _ _ _ ↦ le_rfl)
  let Ba := girsanovDrift B H t
  have hBa_eq (s : ℝ≥0) (ω : Ω) : Ba s ω = B s ω - a * ((min s t : ℝ≥0) : ℝ) := by
    dsimp only [Ba]
    rw [girsanovDrift_apply, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
      tsub_zero, ENNReal.coe_toReal, mul_comm]
  have hBa_cont (ω : Ω) : Continuous (Ba · ω) := by
    simp_rw [hBa_eq]
    exact (hB_cont ω).sub (continuous_const.mul
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  let tEnd : Icc (0 : ℝ≥0) t := ⟨t, bot_le, le_rfl⟩
  let Ftilt : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ≥0∞ := fun γ ↦
    ENNReal.ofReal (Real.exp (-a * (b - x₀) - (1 / 2) * a ^ 2 * (t : ℝ) + a * γ tEnd)) * F γ
  have hFtilt : Measurable Ftilt :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.add ((ContinuousMap.measurable_eval tEnd).const_mul a)))).mul hF
  have hconst := lintegral_killed_below_threshold_eq_bessel3D hBQ hW hBa_cont hW_cont hxb ht hFtilt
  have hlhs :
      ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < a * (s : ℝ) + b}.indicator
          (fun ω ↦ F (γB ω)) ω ∂P =
        ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + Ba s ω < b}.indicator
          (fun ω ↦ Ftilt ⟨fun s ↦ b - (x₀ + Ba s.1 ω),
            continuous_const.sub
              (continuous_const.add ((hBa_cont ω).comp continuous_subtype_val))⟩)
          ω ∂(girsanovMeasure P (hB.stochasticExp H) t) := by
    have hZ_meas : Measurable (fun ω ↦ ENNReal.ofReal (hB.stochasticExp H t ω)) :=
      ENNReal.measurable_ofReal.comp
        (((hB.stronglyAdapted_stochasticExp hH_loc.isStronglyPredictable t).mono
          (ℱ.le t)).measurable)
    rw [girsanovMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable P hZ_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine lintegral_congr_ae ?_
    filter_upwards [(hB.stochasticExp_const_indist hcB a).ae_eq_eval t] with ω hZω
    dsimp only [Pi.mul_apply]
    have hset_iff : (∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < a * (s : ℝ) + b) ↔
        ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + Ba s ω < b :=
      forall₂_congr fun s hs ↦ by
        rw [hBa_eq s ω, min_eq_left hs.2]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hγ_eq : γB ω = ⟨fun s ↦ b - (x₀ + Ba s.1 ω),
        continuous_const.sub
          (continuous_const.add ((hBa_cont ω).comp continuous_subtype_val))⟩ := by
      ext s; simp only [γB, ContinuousMap.coe_mk, hBa_eq s.1 ω, min_eq_left s.2.2]; ring
    by_cases hmem : ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < a * (s : ℝ) + b
    · rw [indicator_of_mem hmem, indicator_of_mem (hset_iff.mp hmem), ← hγ_eq]
      dsimp only [Ftilt, tEnd]
      have hγt : γB ω ⟨t, bot_le, le_rfl⟩ = a * (t : ℝ) + b - (x₀ + B t ω) := rfl
      have hprod : hB.stochasticExp H t ω *
          Real.exp (-a * (b - x₀) - (1 / 2) * a ^ 2 * (t : ℝ) +
            a * (a * (t : ℝ) + b - (x₀ + B t ω))) = 1 := by
        dsimp only [H]
        rw [hZω, exponentialMartingale_def, ← Real.exp_add]
        convert Real.exp_zero using 2; ring
      rw [hγt, ← mul_assoc, ← ENNReal.ofReal_mul (hB.stochasticExp_nonneg H t ω), hprod,
        ENNReal.ofReal_one, one_mul]
    · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hset_iff.mpr hmem), mul_zero]
  rw [hlhs, hconst]
  rfl

/-- **Linear-moving-threshold killed Brownian / 3D Bessel radial equivalence (Bochner form)**
for a filtered 1D Brownian motion `B` below `s ↦ a * s + b` (`x₀ < b`). -/
theorem integral_killed_below_linear_threshold_eq_bessel3D {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {W : Fin 3 → ℝ≥0 → Ω' → ℝ}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hW : IsIndepBrownian W P')
    (hB_cont : ∀ ω, Continuous (B · ω)) (hW_cont : ∀ i ω', Continuous (W i · ω'))
    (a : ℝ) {x₀ b : ℝ} (hxb : x₀ < b) {t : ℝ≥0} (ht : 0 < t)
    {F : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ} (hF : Measurable F) (hF_nn : ∀ γ, 0 ≤ F γ)
    (hint : Integrable (fun ω' ↦
      Real.exp (-a * (b - x₀) - (1 / 2) * a ^ 2 * (t : ℝ) + a * bessel3D (b - x₀) W t ω') *
        F ⟨fun s ↦ bessel3D (b - x₀) W s.1 ω',
          (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩ /
        bessel3D (b - x₀) W t ω') P') :
    let γB : Ω → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω ↦
      ⟨fun s ↦ a * (s.1 : ℝ) + b - (x₀ + B s.1 ω),
        ((continuous_const.mul (NNReal.continuous_coe.comp continuous_subtype_val)).add
          continuous_const).sub (continuous_const.add ((hB_cont ω).comp continuous_subtype_val))⟩
    let γR : Ω' → C(Icc (0 : ℝ≥0) t, ℝ) := fun ω' ↦
      ⟨fun s ↦ bessel3D (b - x₀) W s.1 ω',
        (continuous_bessel3D fun i ↦ hW_cont i ω').comp continuous_subtype_val⟩
    ∫ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < a * (s : ℝ) + b}.indicator
        (fun ω ↦ F (γB ω)) ω ∂P =
      (b - x₀) * ∫ ω', Real.exp (-a * (b - x₀) - (1 / 2) * a ^ 2 * (t : ℝ) +
          a * bessel3D (b - x₀) W t ω') * F (γR ω') / bessel3D (b - x₀) W t ω' ∂P' := by
  intro γB γR
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hcB : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω) := .of_forall hB_cont
  let H : ℝ≥0 → Ω → ℝ := fun _ _ ↦ a
  have hH_loc : LocallyBrownianIntegrable ℱ P H :=
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const
  obtain ⟨_, _, _, _, hBQ⟩ := hB.isFilteredPreBrownianReal_girsanovDrift_of_bdd_on_Ioc hcB hH_loc
    (T := t) (K := |a|) (fun _ _ _ ↦ le_rfl)
  let Ba := girsanovDrift B H t
  have hBa_eq (s : ℝ≥0) (ω : Ω) : Ba s ω = B s ω - a * ((min s t : ℝ≥0) : ℝ) := by
    dsimp only [Ba]
    rw [girsanovDrift_apply, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
      tsub_zero, ENNReal.coe_toReal, mul_comm]
  have hBa_cont (ω : Ω) : Continuous (Ba · ω) := by
    simp_rw [hBa_eq]
    exact (hB_cont ω).sub (continuous_const.mul
      (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))
  let tEnd : Icc (0 : ℝ≥0) t := ⟨t, bot_le, le_rfl⟩
  let Ftilt : C(Icc (0 : ℝ≥0) t, ℝ) → ℝ := fun γ ↦
    Real.exp (-a * (b - x₀) - (1 / 2) * a ^ 2 * (t : ℝ) + a * γ tEnd) * F γ
  have hFtilt_meas : Measurable Ftilt :=
    (Real.measurable_exp.comp
      (measurable_const.add ((ContinuousMap.measurable_eval tEnd).const_mul a))).mul hF
  have hFtilt_nn : ∀ γ, 0 ≤ Ftilt γ := fun γ ↦ mul_nonneg (Real.exp_pos _).le (hF_nn γ)
  have hconst := integral_killed_below_threshold_eq_bessel3D hBQ hW hBa_cont hW_cont hxb ht
    hFtilt_meas hFtilt_nn hint
  have hlhs :
      ∫ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < a * (s : ℝ) + b}.indicator
          (fun ω ↦ F (γB ω)) ω ∂P =
        ∫ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + Ba s ω < b}.indicator
          (fun ω ↦ Ftilt ⟨fun s ↦ b - (x₀ + Ba s.1 ω),
            continuous_const.sub
              (continuous_const.add ((hBa_cont ω).comp continuous_subtype_val))⟩)
          ω ∂(girsanovMeasure P (hB.stochasticExp H) t) := by
    have hZ_aem : AEMeasurable (hB.stochasticExp H t) P :=
      (((hB.stronglyAdapted_stochasticExp hH_loc.isStronglyPredictable t).mono
        (ℱ.le t)).measurable).aemeasurable
    have hset := setIntegral_girsanovMeasure_eq (P := P) (Z := hB.stochasticExp H) (T := t)
      hZ_aem (.of_forall fun ω ↦ hB.stochasticExp_nonneg H t ω) MeasurableSet.univ
      (fun ω ↦ {ω | ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + Ba s ω < b}.indicator
        (fun ω ↦ Ftilt ⟨fun s ↦ b - (x₀ + Ba s.1 ω),
          continuous_const.sub
            (continuous_const.add ((hBa_cont ω).comp continuous_subtype_val))⟩) ω)
    simp only [Measure.restrict_univ, smul_eq_mul] at hset
    rw [hset]
    refine integral_congr_ae ?_
    filter_upwards [(hB.stochasticExp_const_indist hcB a).ae_eq_eval t] with ω hZω
    have hset_iff : (∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < a * (s : ℝ) + b) ↔
        ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + Ba s ω < b :=
      forall₂_congr fun s hs ↦ by
        rw [hBa_eq s ω, min_eq_left hs.2]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hγ_eq : γB ω = ⟨fun s ↦ b - (x₀ + Ba s.1 ω),
        continuous_const.sub
          (continuous_const.add ((hBa_cont ω).comp continuous_subtype_val))⟩ := by
      ext s; simp only [γB, ContinuousMap.coe_mk, hBa_eq s.1 ω, min_eq_left s.2.2]; ring
    by_cases hmem : ∀ s ∈ Icc (0 : ℝ≥0) t, x₀ + B s ω < a * (s : ℝ) + b
    · rw [indicator_of_mem hmem, indicator_of_mem (hset_iff.mp hmem), ← hγ_eq]
      dsimp only [Ftilt, tEnd]
      have hγt : γB ω ⟨t, bot_le, le_rfl⟩ = a * (t : ℝ) + b - (x₀ + B t ω) := rfl
      have hprod : hB.stochasticExp H t ω *
          Real.exp (-a * (b - x₀) - (1 / 2) * a ^ 2 * (t : ℝ) +
            a * (a * (t : ℝ) + b - (x₀ + B t ω))) = 1 := by
        dsimp only [H]
        rw [hZω, exponentialMartingale_def, ← Real.exp_add]
        convert Real.exp_zero using 2; ring
      rw [hγt, ← mul_assoc, hprod, one_mul]
    · rw [indicator_of_notMem hmem, indicator_of_notMem (mt hset_iff.mpr hmem), mul_zero]
  rw [hlhs, hconst]
  rfl

/-- **Curved-boundary counterexample to untitled 3D Bessel bridge invariance**: on standard Wiener
space `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with `B = gluedWienerProcess` and constant
threshold `β₀ ≡ 1`, for every hitting-neighborhood tolerance `ε ∈ (0, 1)` on
`S_ε f = {ω | (∀ s ∈ [0, 1], B s ω < f s) ∧ f 1 - ε < B 1 ω}`, there exists a smooth concave
threshold `β` (`ContDiff ℝ ⊤ β`) sharing the endpoints `β 0 = 1 = β₀ 0` and `β 1 = 1 = β₀ 1` with
`∀ s, deriv (deriv β) s ≠ 0` such that the conditioned midpoint residual expectation
`(∫ ω in S_ε β, (β (1 / 2) - B (1 / 2) ω) ∂P) / P.real (S_ε β)` strictly exceeds both the
constant-threshold value and the midpoint expectation of `besselBridge3D 1 (β 0 - 0)` on
`piGluedWienerMeasure (Fin 3)`. -/
theorem curved_boundary_killed_ratio_ne_const :
    let Ω := ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := stdWienerInfinitePi
    let B : ℝ≥0 → Ω → ℝ := gluedWienerProcess
    let Ω' := Fin 3 → ℕ → C(unitInterval, ℝ)
    let P' : Measure Ω' := piGluedWienerMeasure (Fin 3)
    let W : Fin 3 → ℝ≥0 → Ω' → ℝ := piGluedWienerProcess (Fin 3)
    let S : ℝ → (ℝ → ℝ) → Set Ω :=
      fun ε f ↦ {ω | (∀ s ∈ Icc (0 : ℝ≥0) 1, B s ω < f (s : ℝ)) ∧ f 1 - ε < B 1 ω}
    let β₀ : ℝ → ℝ := fun _ ↦ 1
    ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ β : ℝ → ℝ,
      ContDiff ℝ ⊤ β ∧ β 0 = β₀ 0 ∧ β 1 = β₀ 1 ∧ (∀ s, deriv (deriv β) s ≠ 0) ∧
      0 < P.real (S ε β₀) ∧ 0 < P.real (S ε β) ∧
      Integrable (besselBridge3D 1 (β 0 - 0) W (1 / 2)) P' ∧
      (∫ ω in S ε β₀, (β₀ (1 / 2) - B (1 / 2) ω) ∂P) / P.real (S ε β₀) <
        (∫ ω in S ε β, (β (1 / 2) - B (1 / 2) ω) ∂P) / P.real (S ε β) ∧
      (∫ ω', besselBridge3D 1 (β 0 - 0) W (1 / 2) ω' ∂P') <
        (∫ ω in S ε β, (β (1 / 2) - B (1 / 2) ω) ∂P) / P.real (S ε β) := by
  intro Ω P B Ω' P' W S β₀ ε hε
  have hBM := isBrownianReal_gluedWienerProcess
  have hW := isIndepBrownian_piGluedWienerProcess (Fin 3)
  have : IsProbabilityMeasure P := (hBM.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have : IsProbabilityMeasure P' :=
    ((hW.coord_isBrownianReal 0).toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hS_meas {f : ℝ → ℝ} (hf : Continuous f) (hf0 : 0 < f 0) : MeasurableSet (S ε f) := by
    have heq : S ε f =
        {ω | ((1 : ℝ≥0) : WithTop ℝ≥0) < movingBoundaryPassageTime 0 f B ω} ∩
          {ω | f 1 - ε < B 1 ω} := by
      ext ω; simp only [S, mem_inter_iff, mem_ofPred_eq]
      refine and_congr ?_ Iff.rfl
      refine ⟨fun h ↦ lt_of_not_ge fun hle ↦ ?_, fun h s hs ↦ lt_of_not_ge fun hge ↦ ?_⟩
      · have hfin : movingBoundaryPassageTime 0 f B ω < ⊤ := hle.trans_lt (WithTop.coe_lt_top 1)
        have hspec := (movingBoundaryPassageTime_spec_of_lt_top (continuous_gluedWienerProcess ω)
          hf (gluedWienerProcess_zero ω) hf0.le hfin).1
        cases hτ : movingBoundaryPassageTime 0 f B ω with
        | top => exact (hfin.ne hτ).elim
        | coe u =>
          rw [hτ, WithTop.untopD_coe, zero_add] at hspec
          exact (h u ⟨bot_le, WithTop.coe_le_coe.mp (hτ ▸ hle)⟩).ne hspec
      · have hhit : movingBoundaryPassageTime 0 f B ω ≤ (s : WithTop ℝ≥0) := by
          rw [movingBoundaryPassageTime_def]
          exact hittingAfter_le_of_mem bot_le (by simp; linarith)
        exact h.not_ge (hhit.trans (WithTop.coe_le_coe.mpr hs.2))
    rw [heq]
    exact (measurableSet_lt measurable_const (measurable_movingBoundaryPassageTime
      measurable_gluedWienerProcess continuous_gluedWienerProcess hf)).inter
      (measurableSet_lt measurable_const (measurable_gluedWienerProcess 1))
  have hPS0_pos : 0 < P.real (S ε β₀) := by
    let B' : ℝ≥0 → Ω → ℝ := fun s ω ↦ -B s ω
    have hB' : IsBrownianReal B' P :=
      ⟨hBM.toIsPreBrownianReal.neg, .of_forall fun ω ↦ (continuous_gluedWienerProcess ω).neg⟩
    have hset : S ε β₀ = {ω | ∀ s ∈ Icc (0 : ℝ≥0) 1, 0 < 1 + B' s ω} ∩
        {ω | 1 + B' 1 ω ∈ Ioo (0 : ℝ) ε} := by
      ext ω
      simp only [S, β₀, B', mem_inter_iff, mem_ofPred_eq, mem_Ioo]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ by linarith [h1 s hs], by
        have h11 := h1 1 ⟨bot_le, le_rfl⟩; linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ by linarith [h1 s hs], by linarith⟩⟩
    have hstep := hB'.measure_killed_one_step (x := 1) zero_lt_one (t := 1) zero_lt_one
      (S := Ioo (0 : ℝ) ε) measurableSet_Ioo
    let δ : ℝ := (Real.sqrt (2 * Real.pi * 1))⁻¹ * Real.exp (-1) * (1 - Real.exp (-ε))
    have hexp_lt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hε.1)
    have hδ_pos : 0 < δ := mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
      (Real.exp_pos _)) (by linarith)
    have hlow : ENNReal.ofReal δ * ENNReal.ofReal (ε / 4) ≤ P (S ε β₀) := by
      rw [hset, hstep, NNReal.coe_one]
      calc ENNReal.ofReal δ * ENNReal.ofReal (ε / 4)
          = ∫⁻ _ in Icc (ε / 2) (3 * ε / 4), ENNReal.ofReal δ := by
              rw [setLIntegral_const, Real.volume_Icc]
              have hsub : 3 * ε / 4 - ε / 2 = ε / 4 := by ring
              rw [hsub]
        _ ≤ ∫⁻ y in Icc (ε / 2) (3 * ε / 4), ENNReal.ofReal (dirichletHalfLineKernel 1 1 y) := by
              refine setLIntegral_mono' measurableSet_Icc fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
              rw [dirichletHalfLineKernel_eq_heatKernel1D_mul_one_sub_exp zero_lt_one 1 y,
                heatKernel1D_of_pos zero_lt_one]
              have hy0 : 0 ≤ y := by linarith [hy.1, hε.1]
              have hy1 : y ≤ 1 := by linarith [hy.2, hε.2]
              have he1 : Real.exp (-1) ≤ Real.exp (-(y - 1) ^ 2 / (2 * 1)) :=
                Real.exp_le_exp.mpr (by nlinarith)
              have he2 : 1 - Real.exp (-ε) ≤ 1 - Real.exp (-2 * 1 * y / 1) := by
                linarith [Real.exp_le_exp.mpr (show -2 * 1 * y / 1 ≤ -ε by linarith [hy.1])]
              exact mul_le_mul (mul_le_mul_of_nonneg_left he1 (by positivity)) he2
                (by linarith) (by positivity)
        _ ≤ ∫⁻ y in Ioo (0 : ℝ) ε ∩ Ioi (0 : ℝ),
              ENNReal.ofReal (dirichletHalfLineKernel 1 1 y) := by
              refine lintegral_mono_set fun y hy ↦ ?_
              simp only [mem_Icc] at hy
              simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
              exact ⟨⟨by linarith [hy.1, hε.1], by linarith [hy.2, hε.1]⟩,
                by linarith [hy.1, hε.1]⟩
    have hP_pos : 0 < P (S ε β₀) :=
      lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ_pos).ne'
        (ENNReal.ofReal_pos.mpr (by linarith [hε.1])).ne') hlow
    exact ENNReal.toReal_pos hP_pos.ne' (measure_ne_top P _)
  have hBridge_int : Integrable (besselBridge3D 1 (1 - 0) W (1 / 2)) P' := by
    have hLi (i : Fin 3) : Integrable (brownianBridge 1 (W i) (1 / 2)) P' :=
      (memLp_brownianBridge (hW.coord_isBrownianReal i).toIsPreBrownianReal 1 (1 / 2)
        (by simp)).integrable one_le_two
    have hp0 : pinnedBrownianBridge 1 0 (1 - 0) (W 0) (1 / 2) =
        fun ω' ↦ (1 / 2 : ℝ) + brownianBridge 1 (W 0) (1 / 2) ω' := by
      ext ω'; rw [pinnedBrownianBridge_of_le zero_lt_one (by norm_num)]; push_cast; ring
    have haes : AEStronglyMeasurable (besselBridge3D 1 (1 - 0) W (1 / 2)) P' := by
      rw [show besselBridge3D 1 (1 - 0) W (1 / 2) = fun ω' ↦ Real.sqrt
          (((1 / 2 : ℝ) + brownianBridge 1 (W 0) (1 / 2) ω') ^ 2 +
            brownianBridge 1 (W 1) (1 / 2) ω' ^ 2 + brownianBridge 1 (W 2) (1 / 2) ω' ^ 2) by
        ext ω'; rw [besselBridge3D_apply, hp0]]
      exact Real.continuous_sqrt.comp_aestronglyMeasurable
        ((((aestronglyMeasurable_const.add (hLi 0).aestronglyMeasurable).pow 2).add
          ((hLi 1).aestronglyMeasurable.pow 2)).add ((hLi 2).aestronglyMeasurable.pow 2))
    refine ((((integrable_const (1 / 2 : ℝ)).add (hLi 0).norm).add (hLi 1).norm).add
      (hLi 2).norm).mono' haes (.of_forall fun ω' ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (besselBridge3D_nonneg _ _ _ _ _), besselBridge3D_apply]
    have h0 := congrFun hp0 ω'
    rw [h0]
    have hsqrt : Real.sqrt (((1 / 2 : ℝ) + brownianBridge 1 (W 0) (1 / 2) ω') ^ 2 +
          brownianBridge 1 (W 1) (1 / 2) ω' ^ 2 + brownianBridge 1 (W 2) (1 / 2) ω' ^ 2) ≤
        |(1 / 2 : ℝ) + brownianBridge 1 (W 0) (1 / 2) ω'| +
          |brownianBridge 1 (W 1) (1 / 2) ω'| + |brownianBridge 1 (W 2) (1 / 2) ω'| := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith [abs_nonneg ((1 / 2 : ℝ) + brownianBridge 1 (W 0) (1 / 2) ω'),
        abs_nonneg (brownianBridge 1 (W 1) (1 / 2) ω'),
        abs_nonneg (brownianBridge 1 (W 2) (1 / 2) ω'),
        sq_abs ((1 / 2 : ℝ) + brownianBridge 1 (W 0) (1 / 2) ω'),
        sq_abs (brownianBridge 1 (W 1) (1 / 2) ω'),
        sq_abs (brownianBridge 1 (W 2) (1 / 2) ω')]
    have habs0 : |(1 / 2 : ℝ) + brownianBridge 1 (W 0) (1 / 2) ω'| ≤
        (1 / 2 : ℝ) + |brownianBridge 1 (W 0) (1 / 2) ω'| := by
      simpa only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        abs_add_le (1 / 2 : ℝ) (brownianBridge 1 (W 0) (1 / 2) ω')
    simp only [Pi.add_apply, Real.norm_eq_abs]
    linarith
  let c₀ : ℝ := P.real (S ε β₀)
  let μ₀ : ℝ := (∫ ω in S ε β₀, (β₀ (1 / 2) - B (1 / 2) ω) ∂P) / c₀
  let μB : ℝ := ∫ ω', besselBridge3D 1 (1 - 0) W (1 / 2) ω' ∂P'
  let M : ℝ := 4 * (max (max μ₀ μB) 0 + 1) / c₀
  have hM_pos : 0 < M := by positivity
  let β : ℝ → ℝ := fun s ↦ 1 + M * s * (1 - s)
  have hβ_cd : ContDiff ℝ ⊤ β :=
    contDiff_const.add ((contDiff_const.mul contDiff_id).mul (contDiff_const.sub contDiff_id))
  have hβ0 : β 0 = 1 := by simp [β]
  have hβ1 : β 1 = 1 := by simp [β]
  have hdd (s : ℝ) : deriv (deriv β) s ≠ 0 := by
    have hd1 : deriv β = fun r ↦ M - 2 * M * r := funext fun r ↦ by
      have h : HasDerivAt (fun u : ℝ ↦ 1 + (M * u - M * u ^ 2)) (M - M * (2 * r)) r := by
        simpa using (((hasDerivAt_id r).const_mul M).sub
          (((hasDerivAt_pow 2 r).const_mul M))).const_add 1
      have hfun : β = fun u : ℝ ↦ 1 + (M * u - M * u ^ 2) := by ext u; dsimp [β]; ring
      rw [hfun, h.deriv]; ring
    have hd2 : HasDerivAt (fun r : ℝ ↦ M - 2 * M * r) (-2 * M) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * M)).const_sub M
    rw [hd1, hd2.deriv]; linarith
  have hsub : S ε β₀ ⊆ S ε β := fun ω ⟨h1, h2⟩ ↦ ⟨fun s hs ↦ by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
    have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast hs.2
    have hge : (1 : ℝ) ≤ β (s : ℝ) := by
      dsimp [β]
      linarith [mul_nonneg (mul_nonneg hM_pos.le hs0) (sub_nonneg.mpr hs1)]
    exact (h1 s hs).trans_le hge, by simpa [β₀, hβ1] using h2⟩
  have hPSβ_pos : 0 < P.real (S ε β) :=
    hPS0_pos.trans_le (measureReal_mono hsub (measure_ne_top P _))
  have hPSβ_le : P.real (S ε β) ≤ 1 := measureReal_le_one
  have hB_int : Integrable (B (1 / 2)) P :=
    ((hBM.toIsPreBrownianReal.hasLaw_eval (1 / 2)).memLp (memLp_id_gaussianReal 1)).integrable
      le_rfl
  have hf_int : Integrable (fun ω ↦ β (1 / 2) - B (1 / 2) ω) P :=
    (integrable_const _).sub hB_int
  have hhalf_mem : (1 / 2 : ℝ≥0) ∈ Icc (0 : ℝ≥0) 1 := ⟨bot_le, by norm_num⟩
  have hhalf_coe : (((1 / 2 : ℝ≥0) : ℝ)) = 1 / 2 := by push_cast; ring
  have hnn_on : ∀ᵐ ω ∂P.restrict (S ε β), 0 ≤ β (1 / 2) - B (1 / 2) ω :=
    (ae_restrict_mem (hS_meas hβ_cd.continuous (by rw [hβ0]; exact zero_lt_one))).mono
      fun ω hω ↦ by
        have := hω.1 (1 / 2) hhalf_mem
        rw [hhalf_coe] at this; linarith
  have hlow_int : max (max μ₀ μB) 0 + 1 ≤ ∫ ω in S ε β, (β (1 / 2) - B (1 / 2) ω) ∂P := by
    have h1 : ∫ ω in S ε β₀, (M / 4) ∂P ≤ ∫ ω in S ε β₀, (β (1 / 2) - B (1 / 2) ω) ∂P := by
      refine setIntegral_mono_on (integrable_const _).integrableOn hf_int.integrableOn
        (hS_meas continuous_const zero_lt_one) fun ω hω ↦ ?_
      have hb := hω.1 (1 / 2) hhalf_mem
      rw [hhalf_coe] at hb
      dsimp [β, β₀] at hb ⊢; linarith
    have h2 : ∫ ω in S ε β₀, (β (1 / 2) - B (1 / 2) ω) ∂P ≤
        ∫ ω in S ε β, (β (1 / 2) - B (1 / 2) ω) ∂P :=
      setIntegral_mono_set hf_int.integrableOn hnn_on (.of_forall hsub)
    have hconst_eval : ∫ _ in S ε β₀, (M / 4) ∂P = max (max μ₀ μB) 0 + 1 := by
      rw [setIntegral_const, smul_eq_mul]
      change c₀ * (M / 4) = max (max μ₀ μB) 0 + 1
      dsimp only [M, c₀]
      field_simp [hPS0_pos.ne']
    linarith
  have hdiv_ge : ∫ ω in S ε β, (β (1 / 2) - B (1 / 2) ω) ∂P ≤
      (∫ ω in S ε β, (β (1 / 2) - B (1 / 2) ω) ∂P) / P.real (S ε β) := by
    have hint_pos : 0 ≤ ∫ ω in S ε β, (β (1 / 2) - B (1 / 2) ω) ∂P := by
      linarith [le_max_right (max μ₀ μB) 0]
    exact le_div_iff₀ hPSβ_pos |>.mpr (by nlinarith)
  refine ⟨β, hβ_cd, hβ0, hβ1, hdd, hPS0_pos, hPSβ_pos, by rwa [hβ0], ?_, ?_⟩
  · exact (le_max_left μ₀ μB |>.trans (le_max_left _ 0)).trans_lt (by linarith)
  · rw [hβ0]
    exact (le_max_right μ₀ μB |>.trans (le_max_left _ 0)).trans_lt (by linarith)

/-- **Wiener-space inhabitation witness**: on `(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` and
its 3-fold product `(Fin 3 → ℕ → C(unitInterval, ℝ), piGluedWienerMeasure (Fin 3))`, both path
spaces are `[Nontrivial]`, `besselBridge3D` is continuous from `0` to `b - x₀`, and the constant
threshold killed-Brownian / 3D-Bessel radial equivalence holds for all `x₀ < b` and `0 < T`. -/
theorem exists_gluedWiener_besselBridge3D_and_killed_witness {x₀ b : ℝ} (hxb : x₀ < b)
    {T : ℝ≥0} (hT : 0 < T) :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      Nontrivial (Fin 3 → ℕ → C(unitInterval, ℝ)) ∧
      IsBrownianReal gluedWienerProcess stdWienerInfinitePi ∧
      IsIndepBrownian (piGluedWienerProcess (Fin 3)) (piGluedWienerMeasure (Fin 3)) ∧
      (∀ ω', besselBridge3D T (b - x₀) (piGluedWienerProcess (Fin 3)) 0 ω' = 0 ∧
        besselBridge3D T (b - x₀) (piGluedWienerProcess (Fin 3)) T ω' = b - x₀) ∧
      (∀ᵐ ω' ∂piGluedWienerMeasure (Fin 3),
        Continuous (fun s ↦ besselBridge3D T (b - x₀) (piGluedWienerProcess (Fin 3)) s ω')) ∧
      ∫⁻ ω, {ω | ∀ s ∈ Icc (0 : ℝ≥0) T, x₀ + gluedWienerProcess s ω < b}.indicator 1 ω
          ∂stdWienerInfinitePi =
        ENNReal.ofReal (b - x₀) *
          ∫⁻ ω', (ENNReal.ofReal (bessel3D (b - x₀) (piGluedWienerProcess (Fin 3)) T ω'))⁻¹
            ∂piGluedWienerMeasure (Fin 3) := by
  have hB := isBrownianReal_gluedWienerProcess
  have hW := isIndepBrownian_piGluedWienerProcess (Fin 3)
  refine ⟨inferInstance, inferInstance, hB, hW, fun ω' ↦ ⟨?_, ?_⟩,
    ae_continuous_besselBridge3D hW T (b - x₀), ?_⟩
  · exact besselBridge3D_zero_of_zero hT (b - x₀) fun i ↦ by
      rw [piGluedWienerProcess_apply, gluedWienerProcess_zero]
  · exact besselBridge3D_self_of_nonneg T (sub_pos.mpr hxb).le _ ω'
  · have hkill := lintegral_killed_below_threshold_eq_bessel3D hB hW
      continuous_gluedWienerProcess (fun i ω' ↦ continuous_gluedWienerProcess (ω' i))
      hxb hT (F := fun _ ↦ 1) measurable_const
    simpa only [← Pi.one_def, one_div] using hkill


end BesselKilledAppendixA

/-! ### 2. Herrmann–Tanré Iterative Approximation Scheme (Appendix B) -/

section HerrmannTanreAppendixB

/-- One step `(T, H) ↦ (T + g, β (T + g) - β T + r * g)` of the Herrmann–Tanré tilted-line
iteration for an upper curvy threshold (`β 0 > 0`). -/
def htStepUpper (β : ℝ → ℝ) (r T g : ℝ) : ℝ × ℝ :=
  (T + g, β (T + g) - β T + r * g)

/-- Definitional unfolding of `htStepUpper`. -/
theorem htStepUpper_def (β : ℝ → ℝ) (r T g : ℝ) :
    htStepUpper β r T g = (T + g, β (T + g) - β T + r * g) := rfl

/-- First coordinate of `htStepUpper`. -/
@[simp, grind =]
theorem htStepUpper_fst (β : ℝ → ℝ) (r T g : ℝ) : (htStepUpper β r T g).1 = T + g := rfl

/-- Second coordinate of `htStepUpper`. -/
@[simp, grind =]
theorem htStepUpper_snd (β : ℝ → ℝ) (r T g : ℝ) :
    (htStepUpper β r T g).2 = β (T + g) - β T + r * g := rfl

/-- One step `(T, H) ↦ (T + g, r * g + β T - β (T + g))` of the Herrmann–Tanré tilted-line
iteration for a lower curvy threshold (`β 0 < 0`). -/
def htStepLower (β : ℝ → ℝ) (r T g : ℝ) : ℝ × ℝ :=
  (T + g, r * g + β T - β (T + g))

/-- Definitional unfolding of `htStepLower`. -/
theorem htStepLower_def (β : ℝ → ℝ) (r T g : ℝ) :
    htStepLower β r T g = (T + g, r * g + β T - β (T + g)) := rfl

/-- First coordinate of `htStepLower`. -/
@[simp, grind =]
theorem htStepLower_fst (β : ℝ → ℝ) (r T g : ℝ) : (htStepLower β r T g).1 = T + g := rfl

/-- Second coordinate of `htStepLower`. -/
@[simp, grind =]
theorem htStepLower_snd (β : ℝ → ℝ) (r T g : ℝ) :
    (htStepLower β r T g).2 = r * g + β T - β (T + g) := rfl

/-- **Repaired positivity and domination invariant for the upper Herrmann–Tanré step**:
if `β` is differentiable and `∀ t ≥ 0, -r < deriv β t` (equivalently `r > -inf_{t ≥ 0} β'(t)`),
then for every `T ≥ 0` and `g > 0`:
(i) the updated vertical gap `(htStepUpper β r T g).2` is strictly positive, and
(ii) the tilted line `t ↦ β T - r * (t - T)` lies strictly below `β t` for all `t > T`. -/
theorem htStepUpper_pos_and_below {β : ℝ → ℝ} {r T g : ℝ} (hβ : Differentiable ℝ β)
    (hr : ∀ t ≥ 0, -r < deriv β t) (hT : 0 ≤ T) (hg : 0 < g) :
    0 < (htStepUpper β r T g).2 ∧ ∀ t > T, β T - r * (t - T) < β t := by
  have hbelow : ∀ t > T, β T - r * (t - T) < β t := fun t ht ↦ by
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope β ht hβ.continuous.continuousOn
      hβ.differentiableOn
    have hc_nonneg : 0 ≤ c := hT.trans hc.1.le
    have hgt : -r < (β t - β T) / (t - T) := hderiv ▸ hr c hc_nonneg
    have hmul := (lt_div_iff₀ (sub_pos.mpr ht)).mp hgt
    linarith
  refine ⟨?_, hbelow⟩
  rw [htStepUpper_snd]
  have h1 := hbelow (T + g) (by linarith)
  linarith

/-- **Positivity and domination invariant for the lower Herrmann–Tanré step**:
if `β` is differentiable and `∀ t ≥ 0, deriv β t < r` (equivalently `r > sup_{t ≥ 0} β'(t)`),
then for every `T ≥ 0` and `g > 0`:
(i) the updated vertical gap `(htStepLower β r T g).2` is strictly positive, and
(ii) the tilted line `t ↦ β T + r * (t - T)` lies strictly above `β t` for all `t > T`. -/
theorem htStepLower_pos_and_above {β : ℝ → ℝ} {r T g : ℝ} (hβ : Differentiable ℝ β)
    (hr : ∀ t ≥ 0, deriv β t < r) (hT : 0 ≤ T) (hg : 0 < g) :
    0 < (htStepLower β r T g).2 ∧ ∀ t > T, β t < β T + r * (t - T) := by
  have habove : ∀ t > T, β t < β T + r * (t - T) := fun t ht ↦ by
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope β ht hβ.continuous.continuousOn
      hβ.differentiableOn
    have hc_nonneg : 0 ≤ c := hT.trans hc.1.le
    have hlt : (β t - β T) / (t - T) < r := hderiv ▸ hr c hc_nonneg
    have hmul := (div_lt_iff₀ (sub_pos.mpr ht)).mp hlt
    linarith
  refine ⟨?_, habove⟩
  rw [htStepLower_snd]
  have h1 := habove (T + g) (by linarith)
  linarith

/-- **Counterexample to the unnegated slope condition `r > inf β'`**: for the strictly positive
smooth upper threshold `β(t) = exp (-t)`, one has `-1 ≤ deriv β t` for all `t ≥ 0` and
`-1 < 1 / 2`, yet at `r = 1 / 2`, `T = 0`, and `g = 1 / 2 > 0` the updated gap
`(htStepUpper β r T g).2` is strictly negative (`exp (-1 / 2) - 1 + 1 / 4 < 0`). -/
theorem htStepUpper_printed_sign_counterexample :
    let β : ℝ → ℝ := fun t ↦ Real.exp (-t)
    (0 < β 0) ∧ (∀ t ≥ 0, (-1 : ℝ) ≤ deriv β t) ∧ ((-1 : ℝ) < (1 / 2 : ℝ)) ∧
      (htStepUpper β (1 / 2) 0 (1 / 2)).2 < 0 := by
  intro β
  have hderiv : ∀ t : ℝ, deriv β t = -Real.exp (-t) := fun t ↦ by
    have h : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    change deriv (fun x : ℝ ↦ Real.exp (-x)) t = -Real.exp (-t)
    rw [h.deriv]; ring
  refine ⟨by simp [β], fun t ht ↦ ?_, by norm_num, ?_⟩
  · rw [hderiv t]
    have hle : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · rw [htStepUpper_snd]
    dsimp only [β]
    rw [zero_add, neg_zero, Real.exp_zero]
    have h1 : Real.exp (1 / 2 : ℝ) ≥ 1 + (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith

/-- **Lower-threshold initial-gap sign witness for `htStepLower`**: for the strictly increasing
smooth negative lower threshold `β(t) = -exp (-t)` (`β 0 = -1 < 0` and `0 < deriv β t ≤ 1` for all
`t ≥ 0`), `β 0` fails `ε < β 0` for every `ε > 0`, whereas the negated initial distance `-β 0 = 1`
is strictly positive and `htStepLower β 2 0 g` maintains a strictly positive vertical gap for all
`g > 0`. -/
theorem htStepLower_initial_sign_negative :
    let β : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    β 0 = -1 ∧ β 0 < 0 ∧ StrictMono β ∧
      (∀ t ≥ 0, 0 < deriv β t ∧ deriv β t ≤ 1) ∧
      (∀ ε > 0, ¬ (ε < β 0)) ∧ 0 < -β 0 ∧
      ∀ g > 0, 0 < (htStepLower β 2 0 g).2 := by
  intro β
  have hβ_diff : Differentiable ℝ β := (Real.differentiable_exp.comp differentiable_neg).neg
  have hderiv (t : ℝ) : deriv β t = Real.exp (-t) := by
    have h : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) * Real.exp (-x))
        ((-1 : ℝ) * (Real.exp (-t) * (-1))) t := (hasDerivAt_neg t).exp.const_mul (-1)
    have hfun : β = fun x : ℝ ↦ (-1 : ℝ) * Real.exp (-x) := funext fun x ↦ by dsimp [β]; ring
    rw [hfun, h.deriv]; ring
  have hmono : StrictMono β := fun s t hst ↦
    neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hst))
  have hd_bounds (t : ℝ) (ht : t ≥ 0) : 0 < deriv β t ∧ deriv β t ≤ 1 := by
    rw [hderiv t]
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  refine ⟨by simp [β], by simp [β], hmono, hd_bounds, fun ε hε ↦ by simp [β]; linarith,
    by simp [β], fun g hg ↦ ?_⟩
  exact (htStepLower_pos_and_above hβ_diff
    (fun t ht ↦ (hd_bounds t ht).2.trans_lt (by norm_num)) le_rfl hg).1

end HerrmannTanreAppendixB

end Papers.arxiv_2412_13060

end
