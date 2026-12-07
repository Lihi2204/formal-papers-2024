module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Makogin, Evgeny Spodarev, "A short
   memory condition for infinitely divisible random fields", arXiv:2407.09205 (v2),
   https://arxiv.org/abs/2407.09205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09205.MainTheorem
public import TauCeti.Probability.Distributions.Stable.LevyMeasure

import PaperLib.Probability.ParabolicSPDE.BesselMajorant
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Probability.Distributions.Stable.LevyKhintchine

/-!
# Symmetric `α`-Stable Moving Averages and Non-Degenerate Gaussian Witness

Formalization of the characteristic-function scale identity, Example 1 (symmetric `α`-stable moving
average random fields with `α ∈ (0, 2)` on `TauCeti.Probability.stableLevyMeasure α 0`), and a
concrete non-degenerate Gaussian moving average joint-satisfiability witness for Vitalii Makogin
and Evgeny Spodarev, *A short memory condition for infinitely divisible random fields*
(`arXiv:2407.09205v2`).

All results in this module are proved under standard Lean axioms.

## Main declarations

* `norm_charFun_zero_eq_exp_neg_sigmaSq`, `sigmaSq_eq_neg_log_norm_charFun_zero`,
  `radial_integral_eq_charFun_zero`: marginal characteristic-function identities
  `σ_f²(s) = -log ‖φ_{X(0)}(s)‖` and the rewritten radial integral.
* `isLevyMeasure_symmetricAlphaStable`, `levyExponent_symmetricAlphaStable`: Lévy-measure property
  and Lévy–Khintchine exponent `K(s) = |s|^α` of `TauCeti.Probability.stableLevyMeasure α 0`
  (`α ∈ (0, 2)`).
* `isLambdaIntegrable_symmetricAlphaStable_iff`, `isLambdaIntegrable_symmetricAlphaStable`,
  `sigmaSq_symmetricAlphaStable`, `sigma_symmetricAlphaStable`, `rho_symmetricAlphaStable`,
  `rhoTilde_symmetricAlphaStable`: Rajput–Rosiński `L^α` equivalence and `σ_f²`, `σ_f`, `ρ_t`,
  `ρ̃_t` formulas on `TauCeti.Probability.stableLevyMeasure α 0`.
* `rhoTilde_symmetricAlphaStable_zero`, `continuous_rhoTilde_symmetricAlphaStable`,
  `tendsto_rhoTilde_symmetricAlphaStable_cocompact`,
  `exists_sublevel_finite_volume_symmetricAlphaStable`, `integrable_radial_symmetricAlphaStable`,
  `integrable_rhoTilde_symmetricAlphaStable_iff`, `integral_rhoTilde_symmetricAlphaStable_eq`,
  `isShortRangeDependent_symmetricAlphaStable`: continuity, decay at infinity, finite-volume
  superlevel sets, radial integrability, Tonelli `L^{α/2}` equivalence, and SRD.
* `gaussianMovingAverageKernel`, `rhoTilde_gaussianMovingAverageKernel`,
  `exists_nondegenerate_idMovingAverage_srd`: concrete non-degenerate Gaussian moving average field
  jointly satisfying all hypotheses of the main theorem.

## Source correspondence

* `main.tex` (`arXiv:2407.09205v2`):
  * Section 3, Eq. (2) and Example 1 (Stable laws) — `sigmaSq_eq_neg_log_norm_charFun_zero`,
    `radial_integral_eq_charFun_zero`, `isLevyMeasure_symmetricAlphaStable`,
    `levyExponent_symmetricAlphaStable`, `sigmaSq_symmetricAlphaStable`, `rho_symmetricAlphaStable`,
    `rhoTilde_symmetricAlphaStable`, `exists_sublevel_finite_volume_symmetricAlphaStable`,
    `integrable_radial_symmetricAlphaStable`, `integrable_rhoTilde_symmetricAlphaStable_iff`,
    `isShortRangeDependent_symmetricAlphaStable`.
  * Section 3, Theorem 1 — `exists_nondegenerate_idMovingAverage_srd`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2407_09205

/-! ### Marginal characteristic-function scale representation -/

section CharFunRepresentation

/-- Norm of the marginal characteristic function at the origin:
`‖𝔼[exp(i s X(0))]‖ = exp(-σ_f²(s))`. -/
theorem norm_charFun_zero_eq_exp_neg_sigmaSq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {a₀ b₀ : ℝ} {ν₀ : Measure ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f) (s : ℝ) :
    ‖∫ ω, Complex.exp (Complex.I * ((s * X 0 ω : ℝ) : ℂ)) ∂P‖ =
      Real.exp (-sigmaSq a₀ b₀ ν₀ f s) := by
  rcases (isIDMovingAverage_def P X a₀ b₀ ν₀ f ▸ hX) with ⟨_, hν, hb, hf, _⟩
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      levyExponent a₀ b₀ ν₀ (s * f (-x))) volume := by
    simpa [zero_sub] using integrable_levyExponent_mul_shift hb hν hf 0 s
  rw [hX.charFun_eval 0 s]; simp only [zero_sub, Complex.norm_exp, Complex.neg_re]
  congr 2; rw [sigmaSq_def]; exact (Complex.reCLM.integral_comp_comm hint).symm

/-- Representation `σ_f²(s) = -log ‖𝔼[exp(i s X(0))]‖` for an ID moving average field. -/
theorem sigmaSq_eq_neg_log_norm_charFun_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {a₀ b₀ : ℝ} {ν₀ : Measure ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f) (s : ℝ) :
    sigmaSq a₀ b₀ ν₀ f s =
      -Real.log ‖∫ ω, Complex.exp (Complex.I * ((s * X 0 ω : ℝ) : ℂ)) ∂P‖ := by
  rw [norm_charFun_zero_eq_exp_neg_sigmaSq hX s, Real.log_exp, neg_neg]

/-- Rewriting the damped scale integral in terms of `φ_{X(0)}(s) = 𝔼[exp(i s X(0))]`. -/
theorem radial_integral_eq_charFun_zero {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {a₀ b₀ : ℝ} {ν₀ : Measure ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f) (r : ℝ) :
    (∫ s in Set.Ioi (0 : ℝ),
        sigma a₀ b₀ ν₀ f s / s * Real.exp (-(1 - r) * sigmaSq a₀ b₀ ν₀ f s)) =
      ∫ s in Set.Ioi (0 : ℝ),
        |Real.log ‖∫ ω, Complex.exp (Complex.I * ((s * X 0 ω : ℝ) : ℂ)) ∂P‖| ^ (1 / 2 : ℝ) / s *
          ‖∫ ω, Complex.exp (Complex.I * ((s * X 0 ω : ℝ) : ℂ)) ∂P‖ ^ (1 - r) := by
  rcases (isIDMovingAverage_def P X a₀ b₀ ν₀ f ▸ hX) with ⟨_, hν, hb, _, _⟩
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [norm_charFun_zero_eq_exp_neg_sigmaSq hX s, Real.log_exp, abs_neg,
    abs_of_nonneg (sigmaSq_nonneg a₀ hb hν f s), ← Real.sqrt_eq_rpow, ← sigma_def, ← Real.exp_mul]
  ring_nf

end CharFunRepresentation

/-! ### Normalized symmetric `α`-stable Lévy measure and cumulant exponent -/

section SymmetricAlphaStableMeasure

private lemma indicator_unitIcc_neg (z : ℝ) :
    (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) (-z) =
      (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) z := by
  have hmem : -z ∈ Set.Icc (-1 : ℝ) 1 ↔ z ∈ Set.Icc (-1 : ℝ) 1 := by
    simp only [Set.mem_Icc]
    exact ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  by_cases hz : z ∈ Set.Icc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]; rfl
  · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]

private lemma integrable_even_of_Ioi {g : ℝ → ℝ} (hg_even : ∀ y : ℝ, g (-y) = g y)
    (hint : IntegrableOn g (Set.Ioi (0 : ℝ)) volume) :
    Integrable g volume ∧ (∫ y : ℝ, g y) = 2 * ∫ y in Set.Ioi (0 : ℝ), g y := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume := Measure.measurePreserving_neg _
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext y; simp
  have hint_Iio : IntegrableOn g (Set.Iio (0 : ℝ)) volume := by
    refine ((hmp.integrableOn_comp_preimage hemb).mpr hint).congr_fun
      (fun y _ ↦ hg_even y) ?_ |> fun h ↦ by rwa [hpre] at h
    rw [hpre]; exact measurableSet_Iio
  have hint_Iic : IntegrableOn g (Set.Iic (0 : ℝ)) volume :=
    hint_Iio.congr_set_ae Iio_ae_eq_Iic.symm
  have huniv : Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = Set.univ := Iic_union_Ioi
  refine ⟨by rw [← integrableOn_univ, ← huniv]; exact hint_Iic.union hint, ?_⟩
  have heq_Iic : (∫ y in Set.Iic (0 : ℝ), g y) = ∫ y in Set.Ioi (0 : ℝ), g y := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic.symm]
    calc (∫ y in Set.Iio (0 : ℝ), g y)
        = ∫ y in (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ), g (-y) := by
          rw [hpre]; exact setIntegral_congr_fun measurableSet_Iio fun y _ ↦ (hg_even y).symm
      _ = ∫ y in Set.Ioi (0 : ℝ), g y := hmp.setIntegral_preimage_emb hemb g (Set.Ioi 0)
  rw [← setIntegral_univ, ← huniv,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iic hint, heq_Iic]; ring

private lemma integrableOn_comp_mul_left_Ioi {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Set.Ioi (0 : ℝ)) volume) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun y : ℝ ↦ φ (c * y)) (Set.Ioi (0 : ℝ)) volume := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hφ ⊢
  refine (hφ.comp_mul_left' hc.ne').congr (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  by_cases hy : y ∈ Set.Ioi (0 : ℝ)
  · have hcy : c * y ∈ Set.Ioi (0 : ℝ) := mul_pos hc hy
    rw [Set.indicator_of_mem hcy, Set.indicator_of_mem hy]
  · have hcy : c * y ∉ Set.Ioi (0 : ℝ) := fun h ↦ hy ((mul_pos_iff_of_pos_left hc).mp h)
    rw [Set.indicator_of_notMem hcy, Set.indicator_of_notMem hy]

private lemma setIntegral_Ioi_pos_of_Icc_lower {g : ℝ → ℝ}
    (hint : IntegrableOn g (Set.Ioi (0 : ℝ)) volume)
    (hnn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g u) {a b m : ℝ} (ha : 0 < a) (hab : a < b) (hm : 0 < m)
    (hle : ∀ u ∈ Set.Icc a b, m ≤ g u) :
    0 < ∫ u in Set.Ioi (0 : ℝ), g u := by
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ lt_of_lt_of_le ha hu.1
  have hvol_lt : volume (Set.Icc a b) < ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hconst : IntegrableOn (fun _ : ℝ ↦ m) (Set.Icc a b) volume :=
    integrableOn_const (hs := hvol_lt.ne)
  have hpos_sub : 0 < ∫ _ in Set.Icc a b, m := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    exact mul_pos (by linarith) hm
  exact hpos_sub.trans_le ((setIntegral_mono_on hconst (hint.mono_set hsub) measurableSet_Icc
    hle).trans (setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn) hsub.eventuallySubset))

private lemma integrableOn_min_sq_one_mul_rpow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn (fun u : ℝ ↦ min (u ^ 2) 1 * u ^ (-1 - α)) (Set.Ioi (0 : ℝ)) volume := by
  refine (ProbabilityTheory.integrableOn_Ioi_rpow_min (α := 1 - α) (β := -1 - α)
    (by linarith) (by linarith)).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
  dsimp only
  have hu_pos : 0 < u := hu
  by_cases h1 : u ^ 2 ≤ 1
  · rw [min_eq_left (Real.rpow_le_rpow_of_exponent_ge hu_pos (by nlinarith) (by linarith)),
      min_eq_left h1, ← Real.rpow_natCast u 2, ← Real.rpow_add hu_pos]
    congr 1; norm_num; ring
  · push Not at h1
    rw [min_eq_right (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)),
      min_eq_right h1.le, one_mul]

private lemma integral_stableLevyMeasure_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (α : ℝ) (g : ℝ → E) :
    (∫ y : ℝ, g y ∂stableLevyMeasure α 0) =
      ∫ y : ℝ, stableLevyDensity α 0 y • g y := by
  rw [stableLevyMeasure_def]
  have hmeas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (stableLevyDensity α 0 y)) :=
    ENNReal.measurable_ofReal.comp (measurable_stableLevyDensity_apply α 0)
  rw [integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (stableLevyDensity_nonneg α 0 y)])

private lemma stableLevyDensity_zero_neg (α y : ℝ) :
    stableLevyDensity α 0 (-y) = stableLevyDensity α 0 y := by
  simp

private lemma stableLevyDensity_zero_pos {α y : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hy : 0 < y) :
    stableLevyDensity α 0 y =
      (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi) * y ^ (-1 - α) := by
  rw [stableLevyDensity_of_ne_zero ⟨hα0, hα2⟩ (by simp) hy.ne']
  simp only [hy, ↓reduceIte, add_zero, mul_one, abs_of_pos hy]
  congr 2; ring

private lemma integral_scale_stableLevyMeasure_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hφ_int : IntegrableOn (fun w : ℝ ↦ φ w * w ^ (-1 - α)) (Set.Ioi (0 : ℝ)) volume) (u : ℝ) :
    (∫ y : ℝ, φ (|u| * |y|) ∂stableLevyMeasure α 0) =
      (2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi) *
        ∫ w in Set.Ioi (0 : ℝ), φ w * w ^ (-1 - α)) * |u| ^ α := by
  let cα : ℝ := Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi
  by_cases hu : u = 0
  · subst hu; simp [hφ0, Real.zero_rpow hα0.ne']
  · have hu_pos : 0 < |u| := abs_pos.mpr hu
    rw [integral_stableLevyMeasure_zero]
    let g : ℝ → ℝ := fun y ↦ stableLevyDensity α 0 y * φ (|u| * |y|)
    have hg_even : ∀ y : ℝ, g (-y) = g y := fun y ↦ by simp [g]
    have hg_Ioi_eq : ∀ y ∈ Set.Ioi (0 : ℝ),
        g y = (cα * |u| ^ (1 + α)) * (φ (|u| * y) * (|u| * y) ^ (-1 - α)) := fun y hy ↦ by
      have hy_pos : 0 < y := hy
      dsimp only [g]
      rw [stableLevyDensity_zero_pos hα0 hα2 hy_pos, abs_of_pos hy_pos,
        Real.mul_rpow hu_pos.le hy_pos.le]
      have hexp : |u| ^ (1 + α) * |u| ^ (-1 - α) = 1 := by rw [← Real.rpow_add hu_pos]; norm_num
      change cα * y ^ (-1 - α) * φ (|u| * y) = _
      calc cα * y ^ (-1 - α) * φ (|u| * y)
          = cα * (|u| ^ (1 + α) * |u| ^ (-1 - α)) * (y ^ (-1 - α) * φ (|u| * y)) := by
              rw [hexp, mul_one]; ring
        _ = (cα * |u| ^ (1 + α)) * (φ (|u| * y) * (|u| ^ (-1 - α) * y ^ (-1 - α))) := by ring
    have hg_Ioi : IntegrableOn g (Set.Ioi (0 : ℝ)) volume :=
      IntegrableOn.congr_fun ((integrableOn_comp_mul_left_Ioi hφ_int hu_pos).const_mul _)
        (fun y hy ↦ (hg_Ioi_eq y hy).symm) measurableSet_Ioi
    change (∫ y : ℝ, g y) = _
    rw [(integrable_even_of_Ioi hg_even hg_Ioi).2,
      setIntegral_congr_fun measurableSet_Ioi hg_Ioi_eq, integral_const_mul]
    have hchg := MeasureTheory.integral_comp_mul_left_Ioi
      (fun w : ℝ ↦ φ w * w ^ (-1 - α)) 0 hu_pos
    rw [mul_zero, smul_eq_mul] at hchg; rw [hchg]
    have hpow_inv : |u| ^ (1 + α) * |u|⁻¹ = |u| ^ α := by
      rw [← Real.rpow_neg_one |u|, ← Real.rpow_add hu_pos]; congr 1; ring
    calc 2 * ((cα * |u| ^ (1 + α)) * (|u|⁻¹ * ∫ x in Set.Ioi (0 : ℝ), φ x * x ^ (-1 - α)))
        = (2 * cα * ∫ x in Set.Ioi (0 : ℝ), φ x * x ^ (-1 - α)) * (|u| ^ (1 + α) * |u|⁻¹) := by
            ring
      _ = (2 * cα * ∫ w in Set.Ioi (0 : ℝ), φ w * w ^ (-1 - α)) * |u| ^ α := by rw [hpow_inv]

/-- `TauCeti.Probability.stableLevyMeasure α 0` is a Lévy measure on `ℝ` for every `α ∈ (0, 2)`. -/
theorem isLevyMeasure_symmetricAlphaStable {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IsLevyMeasure (stableLevyMeasure α 0) := by
  rw [isLevyMeasure_iff]
  refine ⟨measure_singleton 0, ?_⟩
  rw [stableLevyMeasure_def]
  have hmeas_d : Measurable (fun y : ℝ ↦ ENNReal.ofReal (stableLevyDensity α 0 y)) :=
    ENNReal.measurable_ofReal.comp (measurable_stableLevyDensity_apply α 0)
  have hmeas_g : Measurable (fun y : ℝ ↦ ENNReal.ofReal (min (‖y‖ ^ 2) 1)) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).min continuous_const).measurable
  rw [lintegral_withDensity_eq_lintegral_mul₀ hmeas_d.aemeasurable hmeas_g.aemeasurable]
  let h : ℝ → ℝ := fun y ↦ stableLevyDensity α 0 y * min (y ^ 2) 1
  have hh_Ioi : IntegrableOn h (Set.Ioi (0 : ℝ)) volume :=
    IntegrableOn.congr_fun
      ((integrableOn_min_sq_one_mul_rpow hα0 hα2).const_mul
        (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi))
      (fun u hu ↦ by
        dsimp only [h]
        rw [stableLevyDensity_zero_pos hα0 hα2 hu]; ring) measurableSet_Ioi
  have hh_int : Integrable h volume :=
    (integrable_even_of_Ioi (fun y ↦ by simp [h]) hh_Ioi).1
  have hprod_eq : (∫⁻ y : ℝ,
      (fun y ↦ ENNReal.ofReal (stableLevyDensity α 0 y)) y *
        ENNReal.ofReal (min (‖y‖ ^ 2) 1)) = ∫⁻ y : ℝ, ENNReal.ofReal (h y) :=
    lintegral_congr fun y ↦ by
      dsimp only [h]
      rw [Real.norm_eq_abs, sq_abs, ← ENNReal.ofReal_mul (stableLevyDensity_nonneg α 0 y)]
  rw [Pi.mul_def, hprod_eq]
  have hh_nn : ∀ y : ℝ, 0 ≤ h y := fun y ↦
    mul_nonneg (stableLevyDensity_nonneg α 0 y) (le_min (sq_nonneg y) zero_le_one)
  exact lt_of_le_of_lt (lintegral_mono fun y ↦ by rw [Real.eNorm_eq_ofReal (hh_nn y)]) hh_int.2

/-- Exact cumulant exponent `levyExponent 0 0 (stableLevyMeasure α 0) s = |s|^α` for
`α ∈ (0, 2)`. -/
theorem levyExponent_symmetricAlphaStable {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (s : ℝ) :
    levyExponent 0 0 (stableLevyMeasure α 0) s = ((|s| ^ α : ℝ) : ℂ) := by
  have hν := isLevyMeasure_symmetricAlphaStable hα0 hα2
  have heven_K : levyExponent 0 0 (stableLevyMeasure α 0) (-s) =
      levyExponent 0 0 (stableLevyMeasure α 0) s := by
    rw [levyExponent_def, levyExponent_def]
    simp only [mul_zero, Complex.ofReal_zero, neg_zero, zero_add, zero_sub, neg_inj]
    rw [integral_stableLevyMeasure_zero, integral_stableLevyMeasure_zero, ← integral_neg_eq_self]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
    rw [stableLevyDensity_zero_neg, indicator_unitIcc_neg, show -s * -y = s * y by ring]
  have him : (levyExponent 0 0 (stableLevyMeasure α 0) s).im = 0 := by
    have hconj := levyExponent_neg 0 0 (stableLevyMeasure α 0) s
    rw [heven_K, Complex.star_def] at hconj; exact Complex.conj_eq_iff_im.mp hconj.symm
  have hre : (levyExponent 0 0 (stableLevyMeasure α 0) s).re = |s| ^ α := by
    have hlk := congrArg Complex.re
      (integral_exp_sub_one_sub_sin_stableLevyMeasure ⟨hα0, hα2⟩ (by simp : |(0 : ℝ)| ≤ 1) s)
    rw [stableCharacteristicExponent_re hα0.ne' 0 s] at hlk
    have hre_int : (∫ y : ℝ, (Complex.exp (((s * y : ℝ) : ℂ) * Complex.I) - 1 -
          ((s * Real.sin y : ℝ) : ℂ) * Complex.I) ∂stableLevyMeasure α 0).re =
        -∫ y : ℝ, (1 - Real.cos (s * y)) ∂stableLevyMeasure α 0 := by
      have hint_c := integrable_exp_sub_one_sub_sin_stableLevyMeasure α 0 s
      rw [← RCLike.re_eq_complex_re, ← integral_re hint_c]
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [RCLike.re_to_complex, Complex.sub_re, Complex.sub_re,
        Complex.exp_ofReal_mul_I_re]
      simp
    rw [re_levyExponent_eq 0 0 hν s, mul_zero, zero_add]
    linarith
  exact Complex.ext (by simp [hre]) (by simp [him])

end SymmetricAlphaStableMeasure

/-! ### `Λ`-integrability, `σ_f²`, `σ_f`, `ρ_t`, and `ρ̃_t` for symmetric `α`-stable fields -/

section SymmetricAlphaStableCorrelation

private lemma integral_min_sq_one_mul_rpow_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < ∫ w in Set.Ioi (0 : ℝ), min (w ^ 2) 1 * w ^ (-1 - α) := by
  refine setIntegral_Ioi_pos_of_Icc_lower (integrableOn_min_sq_one_mul_rpow hα0 hα2)
    (fun w hw ↦ mul_nonneg (le_min (sq_nonneg w) zero_le_one)
      (Real.rpow_nonneg (le_of_lt hw) _))
    (a := 1) (b := 2) (m := (2 : ℝ) ^ (-1 - α))
    zero_lt_one one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) fun w hw ↦ ?_
  rw [min_eq_right (by nlinarith [hw.1] : 1 ≤ w ^ 2), one_mul]
  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one hw.1) hw.2 (by linarith)

/-- Rajput–Rosiński `Λ`-integrability characterization for symmetric `α`-stable random measures
(`α ∈ (0, 2)`): `f` is `Λ`-integrable iff `f` is measurable and `|f|^α` is integrable on `ℝ^d`. -/
theorem isLambdaIntegrable_symmetricAlphaStable_iff {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLambdaIntegrable 0 0 (stableLevyMeasure α 0) f ↔
      Measurable f ∧ Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume := by
  rw [isLambdaIntegrable_def]
  have hdrift_zero : ∀ u : ℝ,
      (∫ y : ℝ, ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) (y * u) -
        (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y) * y
        ∂stableLevyMeasure α 0) = 0 := fun u ↦ by
    rw [integral_stableLevyMeasure_zero]
    let g : ℝ → ℝ := fun y ↦ stableLevyDensity α 0 y *
      (((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) (y * u) -
        (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y) * y)
    change (∫ y : ℝ, g y) = 0
    have hodd : ∀ y : ℝ, g (-y) = -g y := fun y ↦ by
      dsimp only [g]
      rw [stableLevyDensity_zero_neg, neg_mul, indicator_unitIcc_neg, indicator_unitIcc_neg]
      ring
    have heq_neg : (∫ y : ℝ, g y) = -(∫ y : ℝ, g y) := by
      calc (∫ y : ℝ, g y) = ∫ y : ℝ, g (-y) := (integral_neg_eq_self g volume).symm
        _ = ∫ y : ℝ, -g y := integral_congr_ae (Filter.Eventually.of_forall hodd)
        _ = -(∫ y : ℝ, g y) := integral_neg g
    linarith
  let C : ℝ := 2 * (Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi) *
    ∫ w in Set.Ioi (0 : ℝ), min (w ^ 2) 1 * w ^ (-1 - α)
  have hC_pos : 0 < C :=
    mul_pos (mul_pos zero_lt_two (stableLevyDensity_coefficient_pos ⟨hα0, hα2⟩))
      (integral_min_sq_one_mul_rpow_pos hα0 hα2)
  have hjump_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y : ℝ, min (1 : ℝ) (y ^ 2 * (f x) ^ 2) ∂stableLevyMeasure α 0) =
      fun x : EuclideanSpace ℝ (Fin d) ↦ C * |f x| ^ α := by
    ext x
    rw [show (∫ y : ℝ, min (1 : ℝ) (y ^ 2 * (f x) ^ 2) ∂stableLevyMeasure α 0) =
        ∫ y : ℝ, min ((|f x| * |y|) ^ 2) 1 ∂stableLevyMeasure α 0 from
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        dsimp only; rw [min_comm, mul_pow, sq_abs, sq_abs, mul_comm])]
    exact integral_scale_stableLevyMeasure_zero hα0 hα2 (φ := fun w ↦ min (w ^ 2) 1)
      (by simp) (integrableOn_min_sq_one_mul_rpow hα0 hα2) (f x)
  constructor
  · rintro ⟨hf_meas, _, _, hf_jump⟩; rw [hjump_eq] at hf_jump
    refine ⟨hf_meas, (hf_jump.const_mul C⁻¹).congr (Filter.Eventually.of_forall fun x ↦ ?_)⟩
    dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
  · rintro ⟨hf_meas, hf_int⟩; refine ⟨hf_meas, ?_, ?_, ?_⟩
    · simp only [hdrift_zero, zero_add, abs_zero, mul_zero]; exact integrable_zero _ _ _
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      exact integrable_zero _ _ _
    · rw [hjump_eq]; exact hf_int.const_mul C

/-- Forward `Λ`-integrability criterion for symmetric `α`-stable random measures (`α ∈ (0, 2)`):
every measurable `f ∈ L^α(ℝ^d)` is `Λ`-integrable. -/
theorem isLambdaIntegrable_symmetricAlphaStable {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume) :
    IsLambdaIntegrable 0 0 (stableLevyMeasure α 0) f :=
  (isLambdaIntegrable_symmetricAlphaStable_iff hα0 hα2 f).mpr ⟨hf_meas, hf_int⟩

/-- Squared scale functional `σ_f²(s) = |s|^α ∫ |f(x)|^α dx` (`α ∈ (0, 2)`). -/
theorem sigmaSq_symmetricAlphaStable {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    sigmaSq 0 0 (stableLevyMeasure α 0) f s =
      |s| ^ α * ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α := by
  rw [sigmaSq_def, show (fun x : EuclideanSpace ℝ (Fin d) ↦
      (levyExponent 0 0 (stableLevyMeasure α 0) (s * f (-x))).re) =
      fun x ↦ |s| ^ α * |f (-x)| ^ α by
    ext x; rw [levyExponent_symmetricAlphaStable hα0 hα2, Complex.ofReal_re, abs_mul,
      Real.mul_rpow (abs_nonneg s) (abs_nonneg _)], integral_const_mul]
  exact congrArg _ (integral_neg_eq_self (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume)

/-- Scale functional `σ_f(s) = |s|^{α/2} √(∫ |f(x)|^α dx)` (`α ∈ (0, 2)`). -/
theorem sigma_symmetricAlphaStable {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    sigma 0 0 (stableLevyMeasure α 0) f s =
      |s| ^ (α / 2) * Real.sqrt (∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α) := by
  rw [sigma_def, sigmaSq_symmetricAlphaStable hα0 hα2 f s,
    Real.sqrt_mul (Real.rpow_nonneg (abs_nonneg s) α), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (abs_nonneg s)]; congr 2; ring

/-- Spectral correlation `ρ_t(s₁, s₂) = (∫ |f|^α)⁻¹ ∫ |f(t - x) f(-x)|^{α/2} dx` for `s₁, s₂ ≠ 0`
and `0 < ∫ |f|^α`. -/
theorem rho_symmetricAlphaStable {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)
    (t : EuclideanSpace ℝ (Fin d)) {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    rho 0 0 (stableLevyMeasure α 0) f t s₁ s₂ =
      (∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)⁻¹ *
        ∫ x : EuclideanSpace ℝ (Fin d), |f (t - x) * f (-x)| ^ (α / 2) := by
  rw [rho_def, sigma_symmetricAlphaStable hα0 hα2 f s₁, sigma_symmetricAlphaStable hα0 hα2 f s₂]
  have hs₁_pow : |s₁| ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hs₁) _).ne'
  have hs₂_pow : |s₂| ^ (α / 2) ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hs₂) _).ne'
  have hden : (|s₁| ^ (α / 2) * Real.sqrt (∫ x, |f x| ^ α)) *
      (|s₂| ^ (α / 2) * Real.sqrt (∫ x, |f x| ^ α)) =
      (|s₁| ^ (α / 2) * |s₂| ^ (α / 2)) * ∫ x, |f x| ^ α := by
    calc (|s₁| ^ (α / 2) * Real.sqrt (∫ x, |f x| ^ α)) *
          (|s₂| ^ (α / 2) * Real.sqrt (∫ x, |f x| ^ α))
        = (|s₁| ^ (α / 2) * |s₂| ^ (α / 2)) *
            (Real.sqrt (∫ x, |f x| ^ α) * Real.sqrt (∫ x, |f x| ^ α)) := by ring
      _ = (|s₁| ^ (α / 2) * |s₂| ^ (α / 2)) * ∫ x, |f x| ^ α := by
          rw [Real.mul_self_sqrt hf_pos.le]
  have hint_eq : (∫ x : EuclideanSpace ℝ (Fin d),
      Real.sqrt ((levyExponent 0 0 (stableLevyMeasure α 0) (s₁ * f (t - x))).re *
        (levyExponent 0 0 (stableLevyMeasure α 0) (s₂ * f (-x))).re)) =
      (|s₁| ^ (α / 2) * |s₂| ^ (α / 2)) *
        ∫ x : EuclideanSpace ℝ (Fin d), |f (t - x) * f (-x)| ^ (α / 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [levyExponent_symmetricAlphaStable hα0 hα2, levyExponent_symmetricAlphaStable hα0 hα2,
      Complex.ofReal_re, Complex.ofReal_re, ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      show α * (1 / 2 : ℝ) = α / 2 by ring,
      show |(s₁ * f (t - x))| * |(s₂ * f (-x))| = (|s₁| * |s₂|) * |f (t - x) * f (-x)| by
        simp only [abs_mul]; ring,
      Real.mul_rpow (mul_nonneg (abs_nonneg s₁) (abs_nonneg s₂)) (abs_nonneg _),
      Real.mul_rpow (abs_nonneg s₁) (abs_nonneg s₂)]
  rw [hden, hint_eq]; field_simp [hs₁_pow, hs₂_pow, hf_pos.ne']

/-- Supremum spectral correlation `ρ̃_t = (∫ |f|^α)⁻¹ ∫ |f(t - x) f(-x)|^{α/2} dx` (`α ∈ (0, 2)`,
`0 < ∫ |f|^α`). -/
theorem rhoTilde_symmetricAlphaStable {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)
    (t : EuclideanSpace ℝ (Fin d)) :
    rhoTilde 0 0 (stableLevyMeasure α 0) f t =
      (∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)⁻¹ *
        ∫ x : EuclideanSpace ℝ (Fin d), |f (t - x) * f (-x)| ^ (α / 2) := by
  rw [rhoTilde_def]
  let R : ℝ := (∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)⁻¹ *
    ∫ x : EuclideanSpace ℝ (Fin d), |f (t - x) * f (-x)| ^ (α / 2)
  have hR_nn : 0 ≤ R := mul_nonneg (inv_nonneg.mpr hf_pos.le)
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hle : ∀ p : ℝ × ℝ, rho 0 0 (stableLevyMeasure α 0) f t p.1 p.2 ≤ R := fun p ↦ by
    by_cases hp1 : p.1 = 0
    · rw [hp1, rho_zero_left]; exact hR_nn
    · by_cases hp2 : p.2 = 0
      · rw [hp2, rho_zero_right]; exact hR_nn
      · exact (rho_symmetricAlphaStable hα0 hα2 hf_pos t hp1 hp2).le
  exact le_antisymm (ciSup_le hle) (le_ciSup_of_le ⟨R, Set.forall_mem_range.mpr hle⟩ ((1 : ℝ), 1)
    (rho_symmetricAlphaStable hα0 hα2 hf_pos t one_ne_zero one_ne_zero).ge)

end SymmetricAlphaStableCorrelation

/-! ### Regularity, decay at infinity, Tonelli `L^{α/2}` equivalence, and SRD -/

section SymmetricAlphaStableSRD

/-- Value `ρ̃_0 = 1` at the origin for symmetric `α`-stable moving averages with `0 < ∫ |f|^α`. -/
theorem rhoTilde_symmetricAlphaStable_zero {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α) :
    rhoTilde 0 0 (stableLevyMeasure α 0) f 0 = 1 := by
  rw [rhoTilde_symmetricAlphaStable hα0 hα2 hf_pos 0,
    show (fun x : EuclideanSpace ℝ (Fin d) ↦ |f (0 - x) * f (-x)| ^ (α / 2)) =
      fun x ↦ |f (-x)| ^ α by
    ext x; rw [zero_sub, abs_mul, ← sq, ← Real.rpow_natCast |f (-x)| 2,
      ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring,
    integral_neg_eq_self (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume,
    inv_mul_cancel₀ hf_pos.ne']

private lemma memLp_sqrt_abs_rpow_neg {d : ℕ} {α : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (|f (-x)| ^ α)) 2 volume := by
  have hf_neg : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f (-x)| ^ α) volume := hf.comp_neg
  rw [memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf_neg.aestronglyMeasurable)]
  exact hf_neg.congr (Filter.Eventually.of_forall fun x ↦
    (Real.sq_sqrt (Real.rpow_nonneg (abs_nonneg _) _)).symm)

private lemma rhoTilde_eq_inner_translateLp {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume)
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)
    (t : EuclideanSpace ℝ (Fin d)) :
    let hg := memLp_sqrt_abs_rpow_neg hf
    let v := hg.toLp (fun x ↦ Real.sqrt (|f (-x)| ^ α))
    rhoTilde 0 0 (stableLevyMeasure α 0) f t =
      (∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)⁻¹ *
        ⟪Measure.translateLp volume 2 (-t) v, v⟫_ℝ := by
  intro hg v
  rw [rhoTilde_symmetricAlphaStable hα0 hα2 hf_pos t, L2.inner_def]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_translateLp_toLp (-t), hg.coeFn_toLp] with x hx₁ hx₂
  change |f (t - x) * f (-x)| ^ (α / 2) = v x * (Measure.translateLp volume 2 (-t) v) x
  rw [hx₁, hx₂]
  have harg : -(x + -t) = t - x := by abel
  simp only [harg]
  rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
    show α * (1 / 2 : ℝ) = α / 2 by ring, mul_comm]

/-- Continuity of `t ↦ ρ̃_t` on `ℝ^d` for symmetric `α`-stable moving averages with `f ∈ L^α(ℝ^d)`
and `0 < ∫ |f|^α`. -/
theorem continuous_rhoTilde_symmetricAlphaStable {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume)
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α) :
    Continuous (rhoTilde 0 0 (stableLevyMeasure α 0) f) := by
  let hg := memLp_sqrt_abs_rpow_neg hf
  let v := hg.toLp (fun x ↦ Real.sqrt (|f (-x)| ^ α))
  have hu_cont : Continuous (fun t : EuclideanSpace ℝ (Fin d) ↦
      Measure.translateLp volume 2 (-t) v) :=
    (Measure.continuous_translateLp (by simp : (2 : ℝ≥0∞) ≠ ∞) v).comp continuous_neg
  rw [funext (rhoTilde_eq_inner_translateLp hα0 hα2 hf hf_pos)]
  exact continuous_const.mul (Continuous.inner hu_cont continuous_const)

/-- Vanishing at infinity (`cocompact` filter) of `ρ̃_t` for symmetric `α`-stable moving averages
with `f ∈ L^α(ℝ^d)` and `0 < ∫ |f|^α`. -/
theorem tendsto_rhoTilde_symmetricAlphaStable_cocompact {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume)
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α) :
    Tendsto (rhoTilde 0 0 (stableLevyMeasure α 0) f)
      (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  let z0 : EuclideanSpace ℝ (Fin d) := 0
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ |f (-x)| ^ α
  have hh_int : Integrable h volume := hf.comp_neg
  have hh_nn : ∀ x, 0 ≤ h x := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sqrt (h x)
  let hg_lp := memLp_sqrt_abs_rpow_neg hf
  let v : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hg_lp.toLp g
  have hball_nm : ∀ R : ℝ, NullMeasurableSet (Metric.ball z0 R) volume :=
    fun _ ↦ measurableSet_ball.nullMeasurableSet
  let vR : ℝ → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun R ↦
    (hg_lp.indicator (hball_nm R)).toLp ((Metric.ball z0 R).indicator g)
  have hnorm_tendsto : Tendsto (fun R : ℝ ↦ ‖v - vR R‖) atTop (𝓝 0) := by
    have hsq_tendsto : Tendsto (fun R : ℝ ↦
        ∫ x : EuclideanSpace ℝ (Fin d), (Metric.ball z0 R)ᶜ.indicator h x) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) from (integral_zero _ _).symm]
      refine tendsto_integral_filter_of_dominated_convergence h
        (Filter.Eventually.of_forall fun R ↦
          hh_int.aestronglyMeasurable.indicator measurableSet_ball.compl)
        (Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun x ↦ ?_) hh_int ?_
      · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun y _ ↦ hh_nn y) x)]
        exact Set.indicator_le_self' (fun y _ ↦ hh_nn y) x
      · refine Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop ‖x‖] with R hR
        have hx_mem : x ∈ Metric.ball z0 R := by
          simpa [z0, Metric.mem_ball, dist_zero_right] using hR
        simp [hx_mem]
    refine ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hsq_tendsto).congr fun R ↦ ?_
    dsimp only [Function.comp_apply]
    have hnorm_sq : ‖v - vR R‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin d), (Metric.ball z0 R)ᶜ.indicator h x := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub v (vR R), hg_lp.coeFn_toLp,
        (hg_lp.indicator (hball_nm R)).coeFn_toLp] with x hx_sub hv hvR
      change ((v - vR R) x) * ((v - vR R) x) = _
      rw [hx_sub, Pi.sub_apply, hv, hvR]
      by_cases hx : x ∈ Metric.ball z0 R
      · simp [hx]
      · have hxc : x ∈ (Metric.ball z0 R)ᶜ := hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hxc, sub_zero]
        exact Real.mul_self_sqrt (hh_nn x)
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  let I : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α
  have herr_tendsto : Tendsto (fun R : ℝ ↦
      I⁻¹ * ((2 * ‖v‖ + ‖v - vR R‖) * ‖v - vR R‖)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.add hnorm_tendsto).mul hnorm_tendsto).const_mul I⁻¹
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp herr_tendsto) ε hε)
  let R : ℝ := max R₀ 1
  have hR_lt : I⁻¹ * ((2 * ‖v‖ + ‖v - vR R‖) * ‖v - vR R‖) < ε := by
    have hd := hR₀ R (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  refine Filter.mem_cocompact.mpr
    ⟨Metric.closedBall z0 (2 * R), isCompact_closedBall z0 (2 * R), fun t ht ↦ ?_⟩
  change dist (rhoTilde 0 0 (stableLevyMeasure α 0) f t) 0 < ε
  have ht_norm : 2 * R < ‖t‖ := by simpa [z0, Metric.mem_closedBall, dist_zero_right] using ht
  let τ := Measure.translateLp (F := ℝ) (volume : Measure (EuclideanSpace ℝ (Fin d))) 2 (-t)
  have hrho_eq : rhoTilde 0 0 (stableLevyMeasure α 0) f t = I⁻¹ * ⟪τ v, v⟫_ℝ :=
    rhoTilde_eq_inner_translateLp hα0 hα2 hf hf_pos t
  have hdisj : ⟪τ (vR R), vR R⟫_ℝ = 0 := by
    rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [(hg_lp.indicator (hball_nm R)).coeFn_translateLp_toLp (-t),
      (hg_lp.indicator (hball_nm R)).coeFn_toLp] with x hx₁ hx₂
    change (vR R) x * (τ (vR R)) x = 0; rw [hx₁, hx₂]
    by_cases hx : x ∈ Metric.ball z0 R
    · have hxt : x + -t ∉ Metric.ball z0 R := fun hmem ↦ by
        have hxR : ‖x‖ < R := by simpa [z0, Metric.mem_ball, dist_zero_right] using hx
        have hxtR : ‖x - t‖ < R := by
          simpa [z0, Metric.mem_ball, dist_zero_right, sub_eq_add_neg] using hmem
        have htri : ‖t‖ ≤ ‖x‖ + ‖x - t‖ := by
          calc ‖t‖ = ‖x - (x - t)‖ := by abel_nf
            _ ≤ ‖x‖ + ‖x - t‖ := norm_sub_le _ _
        linarith
      simp [hxt]
    · simp [hx]
  have hdecomp : ⟪τ v, v⟫_ℝ = ⟪τ (v - vR R), v⟫_ℝ + ⟪τ (vR R), v - vR R⟫_ℝ := by
    conv_lhs => rw [show τ v = τ (v - vR R) + τ (vR R) by rw [← map_add, sub_add_cancel]]
    rw [inner_add_left]; congr 1
    conv_lhs => rw [(sub_add_cancel v (vR R)).symm]
    rw [inner_add_right, hdisj, add_zero]
  have hinner_le : |⟪τ v, v⟫_ℝ| ≤ (2 * ‖v‖ + ‖v - vR R‖) * ‖v - vR R‖ := by
    rw [hdecomp]
    have h1 : |⟪τ (v - vR R), v⟫_ℝ| ≤ ‖v - vR R‖ * ‖v‖ :=
      (abs_real_inner_le_norm (τ (v - vR R)) v).trans_eq (by rw [τ.norm_map])
    have h2 : |⟪τ (vR R), v - vR R⟫_ℝ| ≤ ‖vR R‖ * ‖v - vR R‖ :=
      (abs_real_inner_le_norm (τ (vR R)) (v - vR R)).trans_eq (by rw [τ.norm_map])
    have hvR_le : ‖vR R‖ ≤ ‖v‖ + ‖v - vR R‖ := by
      calc ‖vR R‖ = ‖v - (v - vR R)‖ := by abel_nf
        _ ≤ ‖v‖ + ‖v - vR R‖ := norm_sub_le _ _
    nlinarith [abs_add_le ⟪τ (v - vR R), v⟫_ℝ ⟪τ (vR R), v - vR R⟫_ℝ, norm_nonneg (v - vR R)]
  rw [Real.dist_eq, sub_zero, hrho_eq, abs_mul, abs_of_pos (inv_pos.mpr hf_pos)]
  exact (mul_le_mul_of_nonneg_left hinner_le (inv_nonneg.mpr hf_pos.le)).trans_lt hR_lt

/-- Existence of a threshold `r ∈ (0, 1)` whose superlevel set `A_r^c = {t : r < ρ̃_t}` is a
neighborhood of the origin with finite Lebesgue measure. -/
theorem exists_sublevel_finite_volume_symmetricAlphaStable {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume)
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α) :
    ∃ r : ℝ, (0 < r ∧ r < 1) ∧
      volume (superlevelSet 0 0 (stableLevyMeasure α 0) f r) < ∞ ∧
      0 ∈ interior (superlevelSet 0 0 (stableLevyMeasure α 0) f r) := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp
      ((tendsto_rhoTilde_symmetricAlphaStable_cocompact hα0 hα2 hf hf_pos)
        (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    have hsup_sub : superlevelSet 0 0 (stableLevyMeasure α 0) f (1 / 2) ⊆ K := by
      intro t ht; rw [superlevelSet_def] at ht
      change 1 / 2 < rhoTilde 0 0 (stableLevyMeasure α 0) f t at ht
      by_contra htK
      have hlt : rhoTilde 0 0 (stableLevyMeasure α 0) f t < 1 / 2 := hK_sub htK
      linarith
    exact (measure_mono hsup_sub).trans_lt hK_comp.measure_lt_top
  · have hopen : IsOpen (superlevelSet 0 0 (stableLevyMeasure α 0) f (1 / 2)) := by
      rw [superlevelSet_def]
      exact isOpen_Ioi.preimage (continuous_rhoTilde_symmetricAlphaStable hα0 hα2 hf hf_pos)
    rw [hopen.interior_eq, superlevelSet_def]
    change (1 / 2 : ℝ) < rhoTilde 0 0 (stableLevyMeasure α 0) f 0
    rw [rhoTilde_symmetricAlphaStable_zero hα0 hα2 hf_pos]; norm_num

/-- Convergence of the damped radial scale integral for symmetric `α`-stable moving averages
(`α ∈ (0, 2)`, `r < 1`, `0 < ∫ |f|^α`). -/
theorem integrable_radial_symmetricAlphaStable {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {r : ℝ} (hr : r < 1) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α) :
    Integrable (fun s : ℝ ↦
      sigma 0 0 (stableLevyMeasure α 0) f s / s *
        Real.exp (-(1 - r) * sigmaSq 0 0 (stableLevyMeasure α 0) f s))
      (volume.restrict (Set.Ioi 0)) := by
  let I : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α
  have hbase : Integrable (fun s : ℝ ↦
      Real.sqrt I * (s ^ (α / 2 - 1) * Real.exp (-((1 - r) * I) * s ^ α)))
      (volume.restrict (Set.Ioi 0)) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) hα0
      (mul_pos (sub_pos.mpr hr) hf_pos)).const_mul (Real.sqrt I)
  refine hbase.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := hs
  rw [sigma_symmetricAlphaStable hα0 hα2 f s, sigmaSq_symmetricAlphaStable hα0 hα2 f s,
    abs_of_pos hs_pos]
  have hdiv : s ^ (α / 2) * Real.sqrt I / s = Real.sqrt I * s ^ (α / 2 - 1) := by
    rw [Real.rpow_sub hs_pos, Real.rpow_one]; ring
  change Real.sqrt I * (s ^ (α / 2 - 1) * Real.exp (-((1 - r) * I) * s ^ α)) =
    s ^ (α / 2) * Real.sqrt I / s * Real.exp (-(1 - r) * (s ^ α * I))
  rw [hdiv]; ring_nf

private lemma integrable_nonneg_iff_lintegral_lt_top {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {g : E → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) :
    Integrable g μ ↔ ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ∞ := by
  refine ⟨fun h ↦ lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) h.2,
    fun hlt ↦ ⟨hg_meas.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlt⟩⟩ <;>
    rw [Real.eNorm_eq_ofReal (hg_nn x)]

private lemma lintegral_rhoTilde_symmetricAlphaStable_eq {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume)
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α) :
    (∫⁻ t : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (rhoTilde 0 0 (stableLevyMeasure α 0) f t)) =
      ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)⁻¹ *
        (∫⁻ u : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (|f u| ^ (α / 2))) ^ 2 := by
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ |f u| ^ (α / 2)
  have hq_meas : Measurable q := (hf_meas.norm).pow_const _
  have hq_nn : ∀ u, 0 ≤ q u := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hprod_int : ∀ t : EuclideanSpace ℝ (Fin d),
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ q (t - x) * q (-x)) volume := fun t ↦ by
    refine (((hf.comp_sub_left t).add hf.comp_neg).div_const 2).mono'
      (((hq_meas.comp (measurable_const.sub measurable_id)).mul
        (hq_meas.comp measurable_neg)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hq_nn _) (hq_nn _))]
    dsimp only [Pi.add_apply, q]
    have hsq := sq_nonneg (|f (t - x)| ^ (α / 2) - |f (-x)| ^ (α / 2))
    have h1 : (|f (t - x)| ^ (α / 2)) ^ 2 = |f (t - x)| ^ α := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
    have h2 : (|f (-x)| ^ (α / 2)) ^ 2 = |f (-x)| ^ α := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
    linarith [sub_sq (|f (t - x)| ^ (α / 2)) (|f (-x)| ^ (α / 2))]
  have hpt_lintegral : ∀ t : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (rhoTilde 0 0 (stableLevyMeasure α 0) f t) =
        ENNReal.ofReal (∫ x, |f x| ^ α)⁻¹ *
          ∫⁻ x : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (q (t - x)) * ENNReal.ofReal (q (-x)) := fun t ↦ by
    rw [rhoTilde_symmetricAlphaStable hα0 hα2 hf_pos t,
      ENNReal.ofReal_mul (inv_nonneg.mpr hf_pos.le)]
    congr 1
    have heq : (∫ x : EuclideanSpace ℝ (Fin d), |f (t - x) * f (-x)| ^ (α / 2)) =
        ∫ x : EuclideanSpace ℝ (Fin d), q (t - x) * q (-x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only [q]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)])
    rw [heq, ofReal_integral_eq_lintegral_ofReal (hprod_int t)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (hq_nn _) (hq_nn _))]
    exact lintegral_congr fun _ ↦ ENNReal.ofReal_mul (hq_nn _)
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (q (p.1 - p.2)) * ENNReal.ofReal (q (-p.2))
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp (hq_meas.comp (measurable_fst.sub measurable_snd))).mul
      (ENNReal.measurable_ofReal.comp (hq_meas.comp measurable_snd.neg))
  simp_rw [hpt_lintegral]
  rw [lintegral_const_mul _ hF_meas.lintegral_prod_right']
  congr 1; rw [lintegral_lintegral_swap hF_meas.aemeasurable]; dsimp only [F]
  have hm1 : ∀ x : EuclideanSpace ℝ (Fin d),
      Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (q (t - x))) :=
    fun _ ↦ ENNReal.measurable_ofReal.comp (hq_meas.comp (measurable_id.sub measurable_const))
  have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (q (-x))) :=
    ENNReal.measurable_ofReal.comp (hq_meas.comp measurable_neg)
  have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫⁻ t : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (q (t - x)) * ENNReal.ofReal (q (-x))) =
        (∫⁻ u : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (q u)) *
          ENNReal.ofReal (q (-x)) := fun x ↦ by
    rw [lintegral_mul_const (ENNReal.ofReal (q (-x))) (hm1 x),
      lintegral_sub_right_eq_self (fun u : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (q u)) x]
  simp_rw [hinner]
  rw [lintegral_const_mul _ hm2,
    lintegral_neg_eq_self (fun u : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (q u)), sq]

/-- Tonelli `L^{α/2}` integrability characterization for symmetric `α`-stable moving averages
(`α ∈ (0, 2)`): for measurable `f ∈ L^α(ℝ^d)` with `0 < ∫ |f|^α`, `ρ̃` is integrable on `ℝ^d` if
and only if `|f|^{α/2}` is integrable on `ℝ^d`. -/
theorem integrable_rhoTilde_symmetricAlphaStable_iff {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume)
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α) :
    Integrable (rhoTilde 0 0 (stableLevyMeasure α 0) f) volume ↔
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ (α / 2)) volume := by
  have hν := isLevyMeasure_symmetricAlphaStable hα0 hα2
  have hlam := isLambdaIntegrable_symmetricAlphaStable hα0 hα2 hf_meas hf
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ |f u| ^ (α / 2)
  have hq_meas : Measurable q := (hf_meas.norm).pow_const _
  have hq_nn : ∀ u, 0 ≤ q u := fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let L : ℝ≥0∞ := ∫⁻ u : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (q u)
  have hL_ne_zero : L ≠ 0 := fun hL0 ↦ by
    have hae_zero := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hq_meas)).mp hL0
    have hf_ae_zero : (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) =ᵐ[volume] 0 := by
      filter_upwards [hae_zero] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      have hqx0 : q x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (hq_nn x)
      have hsq : |f x| ^ α = (q x) ^ 2 := by
        dsimp only [q]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
      rw [hsq, hqx0, sq, zero_mul]
    exact hf_pos.ne' (integral_eq_zero_of_ae hf_ae_zero)
  have hc_ne_zero : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hf_pos)
  rw [integrable_nonneg_iff_lintegral_lt_top (measurable_rhoTilde le_rfl hν hlam)
      (fun t ↦ rhoTilde_nonneg le_rfl hν hlam t),
    lintegral_rhoTilde_symmetricAlphaStable_eq hα0 hα2 hf_meas hf hf_pos,
    integrable_nonneg_iff_lintegral_lt_top hq_meas hq_nn]
  change ENNReal.ofReal (∫ x, |f x| ^ α)⁻¹ * L ^ 2 < ∞ ↔ L < ∞
  refine ⟨fun hlt ↦ ?_, fun hL_lt ↦ ?_⟩
  · by_contra hL_top
    rw [top_unique (not_lt.mp hL_top), sq, ENNReal.top_mul_top, ENNReal.mul_top hc_ne_zero] at hlt
    exact lt_irrefl ∞ hlt
  · rw [sq]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hL_lt hL_lt)

/-- Exact spatial integral `∫ ρ̃_t dt = (∫ |f|^α)⁻¹ (∫ |f|^{α/2})²` for symmetric `α`-stable
moving averages (`α ∈ (0, 2)`) with `f ∈ L^α(ℝ^d) ∩ L^{α/2}(ℝ^d)` and `0 < ∫ |f|^α`. -/
theorem integral_rhoTilde_symmetricAlphaStable_eq {d : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ α) volume)
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)
    (hf_half : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ (α / 2)) volume) :
    (∫ t : EuclideanSpace ℝ (Fin d), rhoTilde 0 0 (stableLevyMeasure α 0) f t) =
      (∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α)⁻¹ *
        (∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ (α / 2)) ^ 2 := by
  have hν := isLevyMeasure_symmetricAlphaStable hα0 hα2
  have hlam := isLambdaIntegrable_symmetricAlphaStable hα0 hα2 hf_meas hf
  have hq_nn : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ |f x| ^ (α / 2) :=
    fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun t ↦ rhoTilde_nonneg le_rfl hν hlam t)
      (measurable_rhoTilde le_rfl hν hlam).aestronglyMeasurable,
    lintegral_rhoTilde_symmetricAlphaStable_eq hα0 hα2 hf_meas hf hf_pos,
    ← ofReal_integral_eq_lintegral_ofReal hf_half (Filter.Eventually.of_forall hq_nn),
    sq, ← ENNReal.ofReal_mul (integral_nonneg hq_nn),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hf_pos.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hf_pos.le)
      (mul_nonneg (integral_nonneg hq_nn) (integral_nonneg hq_nn))), ← sq]

/-- Short-range dependence for measurable stationary symmetric `α`-stable moving average random
fields (`α ∈ (0, 2)`): if `f ∈ L^{α/2}(ℝ^d)`, then `X` is short-range dependent. -/
theorem isShortRangeDependent_symmetricAlphaStable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : IsIDMovingAverage P X 0 0 (stableLevyMeasure α 0) f)
    (hf_half : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ (α / 2)) volume) :
    IsShortRangeDependent P X := by
  have hlam := (isIDMovingAverage_def P X 0 0 (stableLevyMeasure α 0) f ▸ hX).2.2.2.1
  obtain ⟨hf_meas, hf_alpha⟩ :=
    (isLambdaIntegrable_symmetricAlphaStable_iff hα0 hα2 f).mp hlam
  by_cases hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α
  · obtain ⟨r, ⟨_, hr1⟩, hAc, _⟩ :=
      exists_sublevel_finite_volume_symmetricAlphaStable hα0 hα2 hf_alpha hf_pos
    exact isShortRangeDependent_of_idMovingAverage hX hr1 hAc
      (integrable_radial_symmetricAlphaStable hα0 hα2 hr1 hf_pos)
      ((integrable_rhoTilde_symmetricAlphaStable_iff hα0 hα2 hf_meas hf_alpha hf_pos).mpr hf_half)
  · have hI0 : (∫ x : EuclideanSpace ℝ (Fin d), |f x| ^ α) = 0 :=
      le_antisymm (not_lt.mp hf_pos) (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    have hsig0 : ∀ s : ℝ, sigma 0 0 (stableLevyMeasure α 0) f s = 0 := fun s ↦ by
      rw [sigma_symmetricAlphaStable hα0 hα2 f s, hI0, Real.sqrt_zero, mul_zero]
    have hrho0 : rhoTilde 0 0 (stableLevyMeasure α 0) f = 0 := by
      ext t; rw [Pi.zero_apply, rhoTilde_def]
      have h0 : ∀ p : ℝ × ℝ, rho 0 0 (stableLevyMeasure α 0) f t p.1 p.2 = 0 :=
        fun p ↦ by rw [rho_def, hsig0 p.1, zero_mul, inv_zero, zero_mul]
      simp_rw [h0]; exact ciSup_const
    refine isShortRangeDependent_of_idMovingAverage hX (r := 1 / 2) (by norm_num) ?_ ?_ ?_
    · have hsup_empty : superlevelSet 0 0 (stableLevyMeasure α 0) f (1 / 2) = ∅ := by
        ext t; rw [superlevelSet_def, hrho0]; change (1 / 2 : ℝ) < 0 ↔ False; norm_num
      rw [hsup_empty, measure_empty]; exact ENNReal.zero_lt_top
    · simp only [hsig0, zero_div, zero_mul]; exact integrable_zero _ _ _
    · rw [hrho0]; exact integrable_zero _ _ _

end SymmetricAlphaStableSRD

/-! ### Non-degenerate Gaussian moving average joint-satisfiability witness -/

section GaussianMovingAverageWitness

/-- Non-degenerate one-dimensional Gaussian moving average kernel `f(x) = exp(-x₀²)` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def gaussianMovingAverageKernel (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-(x 0) ^ 2)

/-- Unapplied definitional unfolding of `gaussianMovingAverageKernel`. -/
theorem gaussianMovingAverageKernel_def :
    gaussianMovingAverageKernel = fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(x 0) ^ 2) := by
  unfold gaussianMovingAverageKernel; rfl

/-- Pointwise evaluation of `gaussianMovingAverageKernel`. -/
@[simp]
theorem gaussianMovingAverageKernel_apply (x : EuclideanSpace ℝ (Fin 1)) :
    gaussianMovingAverageKernel x = Real.exp (-(x 0) ^ 2) := by
  unfold gaussianMovingAverageKernel; rfl

private lemma continuous_gaussianMovingAverageKernel :
    Continuous gaussianMovingAverageKernel := by
  rw [gaussianMovingAverageKernel_def]
  exact Real.continuous_exp.comp (((EuclideanSpace.proj (0 : Fin 1)).continuous.pow 2).neg)

private lemma measurePreserving_eval0 :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))

private lemma measurableEmbedding_eval0 :
    MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
  ((MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding).comp
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding

private lemma integrable_gaussianMovingAverageKernel_sq :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (gaussianMovingAverageKernel x) ^ 2) volume := by
  refine ((measurePreserving_eval0.integrable_comp_emb measurableEmbedding_eval0).mpr
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 2))).congr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  change Real.exp (-2 * (x 0) ^ 2) = gaussianMovingAverageKernel x ^ 2
  rw [gaussianMovingAverageKernel_apply, ← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma integrable_gaussianMovingAverageKernel_mul
    (t₁ t₂ : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      gaussianMovingAverageKernel (t₁ - x) * gaussianMovingAverageKernel (t₂ - x)) volume := by
  refine (((integrable_gaussianMovingAverageKernel_sq.comp_sub_left t₁).add
    (integrable_gaussianMovingAverageKernel_sq.comp_sub_left t₂)).div_const 2).mono'
    (((continuous_gaussianMovingAverageKernel.comp (continuous_const.sub continuous_id)).mul
      (continuous_gaussianMovingAverageKernel.comp
        (continuous_const.sub continuous_id))).measurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by simp only [gaussianMovingAverageKernel_apply]; positivity)]
  have hsq := sq_nonneg (gaussianMovingAverageKernel (t₁ - x) -
    gaussianMovingAverageKernel (t₂ - x))
  linarith [sub_sq (gaussianMovingAverageKernel (t₁ - x)) (gaussianMovingAverageKernel (t₂ - x))]

private lemma integral_gaussianMovingAverageKernel_mul (t₁ t₂ : EuclideanSpace ℝ (Fin 1)) :
    (∫ x : EuclideanSpace ℝ (Fin 1),
        gaussianMovingAverageKernel (t₁ - x) * gaussianMovingAverageKernel (t₂ - x)) =
      Real.sqrt (Real.pi / 2) * Real.exp (-(t₁ 0 - t₂ 0) ^ 2 / 2) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      gaussianMovingAverageKernel (t₁ - x) * gaussianMovingAverageKernel (t₂ - x)) =
      fun x ↦ Real.exp (-(t₁ 0 - t₂ 0) ^ 2 / 2) *
        Real.exp (-2 * (x 0 - (t₁ 0 + t₂ 0) / 2) ^ 2) := by
    ext x; simp only [gaussianMovingAverageKernel_apply, PiLp.sub_apply]
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul,
    measurePreserving_eval0.integral_comp measurableEmbedding_eval0
      (fun u : ℝ ↦ Real.exp (-2 * (u - (t₁ 0 + t₂ 0) / 2) ^ 2)),
    integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-2 * u ^ 2)) _,
    integral_gaussian 2, mul_comm]

private lemma levyExponent_pureGaussian (s : ℝ) :
    levyExponent 0 1 0 s = (((1 / 2 : ℝ) * s ^ 2 : ℝ) : ℂ) := by simp [levyExponent_def]

private lemma sigmaSq_gaussianMovingAverageKernel (s : ℝ) :
    sigmaSq 0 1 0 gaussianMovingAverageKernel s =
      (1 / 2 : ℝ) * Real.sqrt (Real.pi / 2) * s ^ 2 := by
  rw [sigmaSq_def]
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (levyExponent 0 1 0 (s * gaussianMovingAverageKernel (-x))).re) =
      fun x ↦ ((1 / 2 : ℝ) * s ^ 2) *
        (gaussianMovingAverageKernel (0 - x) * gaussianMovingAverageKernel (0 - x)) := by
    ext x; rw [levyExponent_pureGaussian, Complex.ofReal_re, zero_sub]; ring
  rw [heq, integral_const_mul, integral_gaussianMovingAverageKernel_mul 0 0]
  simp only [PiLp.zero_apply, sub_self, sq, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

private lemma sigma_gaussianMovingAverageKernel (s : ℝ) :
    sigma 0 1 0 gaussianMovingAverageKernel s =
      Real.sqrt ((1 / 2 : ℝ) * Real.sqrt (Real.pi / 2)) * |s| := by
  rw [sigma_def, sigmaSq_gaussianMovingAverageKernel,
    Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

/-- Exact closed-form supremum spectral correlation `ρ̃_t = exp(-t₀² / 2)` for the Gaussian moving
average kernel `gaussianMovingAverageKernel`. -/
theorem rhoTilde_gaussianMovingAverageKernel (t : EuclideanSpace ℝ (Fin 1)) :
    rhoTilde 0 1 0 gaussianMovingAverageKernel t = Real.exp (-(t 0) ^ 2 / 2) := by
  let c : ℝ := (1 / 2 : ℝ) * Real.sqrt (Real.pi / 2)
  have hc_pos : 0 < c := by positivity
  have hrho_nz : ∀ {s₁ s₂ : ℝ}, s₁ ≠ 0 → s₂ ≠ 0 →
      rho 0 1 0 gaussianMovingAverageKernel t s₁ s₂ = Real.exp (-(t 0) ^ 2 / 2) := by
    intro s₁ s₂ hs₁ hs₂
    rw [rho_def, sigma_gaussianMovingAverageKernel s₁, sigma_gaussianMovingAverageKernel s₂]
    have hden : (Real.sqrt c * |s₁|) * (Real.sqrt c * |s₂|) = c * (|s₁| * |s₂|) := by
      calc (Real.sqrt c * |s₁|) * (Real.sqrt c * |s₂|)
          = (Real.sqrt c * Real.sqrt c) * (|s₁| * |s₂|) := by ring
        _ = c * (|s₁| * |s₂|) := by rw [Real.mul_self_sqrt hc_pos.le]
    have hint : (∫ x : EuclideanSpace ℝ (Fin 1),
        Real.sqrt ((levyExponent 0 1 0 (s₁ * gaussianMovingAverageKernel (t - x))).re *
          (levyExponent 0 1 0 (s₂ * gaussianMovingAverageKernel (-x))).re)) =
        ((1 / 2 : ℝ) * (|s₁| * |s₂|)) *
          ∫ x : EuclideanSpace ℝ (Fin 1),
            gaussianMovingAverageKernel (t - x) * gaussianMovingAverageKernel (0 - x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [levyExponent_pureGaussian, levyExponent_pureGaussian, Complex.ofReal_re,
        Complex.ofReal_re, zero_sub]
      have hprod_sq : ((1 / 2 : ℝ) * (s₁ * gaussianMovingAverageKernel (t - x)) ^ 2) *
          ((1 / 2 : ℝ) * (s₂ * gaussianMovingAverageKernel (-x)) ^ 2) =
          ((1 / 2 : ℝ) * (|s₁| * |s₂|) *
            (gaussianMovingAverageKernel (t - x) * gaussianMovingAverageKernel (-x))) ^ 2 := by
        calc ((1 / 2 : ℝ) * (s₁ * gaussianMovingAverageKernel (t - x)) ^ 2) *
              ((1 / 2 : ℝ) * (s₂ * gaussianMovingAverageKernel (-x)) ^ 2)
            = (1 / 4 : ℝ) * s₁ ^ 2 * s₂ ^ 2 * gaussianMovingAverageKernel (t - x) ^ 2 *
                gaussianMovingAverageKernel (-x) ^ 2 := by ring
          _ = ((1 / 2 : ℝ) * (|s₁| * |s₂|) *
                (gaussianMovingAverageKernel (t - x) *
                  gaussianMovingAverageKernel (-x))) ^ 2 := by
                rw [← sq_abs s₁, ← sq_abs s₂]; ring
      rw [hprod_sq, Real.sqrt_sq (by simp only [gaussianMovingAverageKernel_apply]; positivity)]
    rw [hden, hint, integral_gaussianMovingAverageKernel_mul t 0]
    simp only [PiLp.zero_apply, sub_zero]
    have hs_ne : |s₁| * |s₂| ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hs₁) (abs_ne_zero.mpr hs₂)
    dsimp only [c] at hc_pos ⊢
    field_simp [hc_pos.ne', hs_ne]
  rw [rhoTilde_def]
  have hle : ∀ p : ℝ × ℝ,
      rho 0 1 0 gaussianMovingAverageKernel t p.1 p.2 ≤ Real.exp (-(t 0) ^ 2 / 2) := fun p ↦ by
    by_cases hp1 : p.1 = 0
    · rw [hp1, rho_zero_left]; positivity
    · by_cases hp2 : p.2 = 0
      · rw [hp2, rho_zero_right]; positivity
      · exact (hrho_nz hp1 hp2).le
  exact le_antisymm (ciSup_le hle)
    (le_ciSup_of_le ⟨Real.exp (-(t 0) ^ 2 / 2), Set.forall_mem_range.mpr hle⟩
      ((1 : ℝ), 1) (hrho_nz one_ne_zero one_ne_zero).ge)

private noncomputable def gaussCovMat (J : Finset (EuclideanSpace ℝ (Fin 1))) : Matrix J J ℝ :=
  fun i j ↦ ∫ x : EuclideanSpace ℝ (Fin 1),
    gaussianMovingAverageKernel (i.1 - x) * gaussianMovingAverageKernel (j.1 - x)

private lemma gaussCovMat_quadForm (J : Finset (EuclideanSpace ℝ (Fin 1))) (c : J → ℝ) :
    c ⬝ᵥ (gaussCovMat J).mulVec c =
      ∫ x : EuclideanSpace ℝ (Fin 1),
        (∑ i : J, c i * gaussianMovingAverageKernel (i.1 - x)) ^ 2 := by
  have hint_ij : ∀ i j : J, Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (c i * c j) * (gaussianMovingAverageKernel (i.1 - x) *
        gaussianMovingAverageKernel (j.1 - x))) volume :=
    fun i j ↦ (integrable_gaussianMovingAverageKernel_mul i.1 j.1).const_mul (c i * c j)
  have hint_j : ∀ i : J, Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ∑ j : J, (c i * c j) * (gaussianMovingAverageKernel (i.1 - x) *
        gaussianMovingAverageKernel (j.1 - x))) volume :=
    fun i ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j
  simp only [dotProduct, Matrix.mulVec, gaussCovMat]
  have hsum_eq : (∑ i : J, c i * ∑ j : J,
      (∫ x : EuclideanSpace ℝ (Fin 1),
        gaussianMovingAverageKernel (i.1 - x) * gaussianMovingAverageKernel (j.1 - x)) * c j) =
      ∫ x : EuclideanSpace ℝ (Fin 1), ∑ i : J, ∑ j : J,
        (c i * c j) * (gaussianMovingAverageKernel (i.1 - x) *
          gaussianMovingAverageKernel (j.1 - x)) := by
    rw [integral_finsetSum _ fun i _ ↦ hint_j i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, integral_finsetSum _ fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  rw [hsum_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma gaussCovMat_posSemidef (J : Finset (EuclideanSpace ℝ (Fin 1))) :
    (gaussCovMat J).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp only [Matrix.conjTranspose_apply, RCLike.star_def, conj_trivial,
      gaussCovMat]; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _),
    fun c ↦ ?_⟩
  change 0 ≤ c ⬝ᵥ (gaussCovMat J).mulVec c
  rw [gaussCovMat_quadForm J c]; exact integral_nonneg fun _ ↦ sq_nonneg _

private abbrev GaussFiber (_ : EuclideanSpace ℝ (Fin 1)) : Type := ℝ

private noncomputable def gaussFam (J : Finset (EuclideanSpace ℝ (Fin 1))) :
    Measure (∀ j : J, GaussFiber j.1) :=
  (multivariateGaussian 0 (gaussCovMat J)).map
    (MeasurableEquiv.toLp 2 (∀ j : J, GaussFiber j.1)).symm

private local instance instIsProbGaussFam (J : Finset (EuclideanSpace ℝ (Fin 1))) :
    IsProbabilityMeasure (gaussFam J) := ⟨by
  unfold gaussFam
  rw [Measure.map_apply (MeasurableEquiv.toLp 2 (∀ j : J, GaussFiber j.1)).symm.measurable
    MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma isProjectiveMeasureFamily_gaussFam :
    IsProjectiveMeasureFamily (α := GaussFiber) gaussFam := by
  classical
  intro I J hJI; unfold gaussFam
  let eI := (MeasurableEquiv.toLp 2 (∀ i : I, GaussFiber i.1)).symm
  let eJ := (MeasurableEquiv.toLp 2 (∀ j : J, GaussFiber j.1)).symm
  have hcomp : Finset.restrict₂ (π := GaussFiber) hJI ∘ eI =
      eJ ∘ EuclideanSpace.restrict₂ hJI := by ext y j; rfl
  rw [Measure.map_map (Finset.measurable_restrict₂ hJI) eI.measurable, hcomp,
    ← Measure.map_map eJ.measurable (EuclideanSpace.restrict₂ (𝕜 := ℝ) hJI).continuous.measurable,
    (measurePreserving_restrict₂_multivariateGaussian (gaussCovMat_posSemidef I) hJI).map_eq,
    show (0 : EuclideanSpace ℝ I).restrict₂ hJI = 0 from map_zero _,
    show (gaussCovMat I).submatrix (fun j : J ↦ ⟨j.1, hJI j.2⟩) (fun j : J ↦ ⟨j.1, hJI j.2⟩) =
      gaussCovMat J by ext i j; rfl]

private noncomputable def gaussProb : Measure (∀ t : EuclideanSpace ℝ (Fin 1), GaussFiber t) :=
  projectiveLimitExtension (α := GaussFiber) gaussFam isProjectiveMeasureFamily_gaussFam

private local instance instIsProbGaussProb : IsProbabilityMeasure gaussProb := by
  unfold gaussProb; infer_instance

private def gaussCoord (t : EuclideanSpace ℝ (Fin 1))
    (ω : ∀ s : EuclideanSpace ℝ (Fin 1), GaussFiber s) : ℝ := ω t

private lemma charFun_linear_comb_gaussCoord (n : ℕ)
    (t : Fin n → EuclideanSpace ℝ (Fin 1)) (s : Fin n → ℝ) :
    (∫ ω, Complex.exp (Complex.I * ((∑ j, s j * gaussCoord (t j) ω : ℝ) : ℂ)) ∂gaussProb) =
      Complex.exp (-∫ x : EuclideanSpace ℝ (Fin 1),
        levyExponent 0 1 0 (∑ j, s j * gaussianMovingAverageKernel (t j - x))) := by
  classical
  let J : Finset (EuclideanSpace ℝ (Fin 1)) := Finset.univ.image t
  let w : EuclideanSpace ℝ J :=
    WithLp.toLp 2 (fun u : J ↦ ∑ j : Fin n, if t j = u.1 then s j else 0)
  have hw_sum : ∀ g : J → ℝ, (∑ u : J, w u * g u) =
      ∑ j : Fin n, s j * g ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩ := fun g ↦ by
    calc (∑ u : J, w u * g u)
        = ∑ u : J, ∑ j : Fin n, (if t j = u.1 then s j * g u else 0) :=
          Finset.sum_congr rfl fun u _ ↦ by
            change (∑ j : Fin n, if t j = u.1 then s j else 0) * g u = _
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      _ = ∑ j : Fin n, ∑ u : J, (if t j = u.1 then s j * g u else 0) := Finset.sum_comm
      _ = ∑ j : Fin n, s j * g ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          let uj : J := ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩
          have hiff : ∀ u : J, (t j = u.1) ↔ (u = uj) := fun u ↦ by
            simpa [uj, eq_comm] using (Subtype.ext_iff (a1 := uj) (a2 := u)).symm
          simp_rw [hiff]; simp [uj]
  have hmap : gaussProb.map J.restrict = gaussFam J :=
    map_restrict_projectiveLimit (α := GaussFiber) gaussFam isProjectiveMeasureFamily_gaussFam J
  let φ_pi : (∀ u : J, GaussFiber u.1) → ℂ := fun z ↦
    Complex.exp (Complex.I *
      ((∑ j : Fin n, s j * z ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩ : ℝ) : ℂ))
  have hφ_pi_meas : Measurable φ_pi :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (measurable_pi_apply _))))
  have hint_step1 : (∫ ω, Complex.exp (Complex.I *
        ((∑ j, s j * gaussCoord (t j) ω : ℝ) : ℂ)) ∂gaussProb) =
      ∫ z : (∀ u : J, GaussFiber u.1), φ_pi z ∂(gaussFam J) := by
    rw [← hmap, integral_map J.measurable_restrict.aemeasurable hφ_pi_meas.aestronglyMeasurable]
    rfl
  have hint_step2 : (∫ z : (∀ u : J, GaussFiber u.1), φ_pi z ∂(gaussFam J)) =
      charFun (multivariateGaussian 0 (gaussCovMat J)) w := by
    unfold gaussFam
    rw [integral_map (MeasurableEquiv.toLp 2 (∀ u : J, GaussFiber u.1)).symm.measurable.aemeasurable
      hφ_pi_meas.aestronglyMeasurable, MeasureTheory.charFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [φ_pi, Function.comp_apply]
    have hinner : ⟪y, w⟫_ℝ = ∑ u : J, w u * y u := by simp [PiLp.inner_apply, mul_comm]
    rw [hinner, hw_sum (fun u : J ↦ y u), mul_comm _ Complex.I]; rfl
  rw [hint_step1, hint_step2, charFun_multivariateGaussian (gaussCovMat_posSemidef J) w,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, gaussCovMat_quadForm J w.ofLp]
  congr 1
  have hlin_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 2 : ℝ) * (∑ j : Fin n, s j * gaussianMovingAverageKernel (t j - x)) ^ 2) volume := by
    refine ((integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (integrable_gaussianMovingAverageKernel_mul (t i) (t j)).const_mul
          (s i * s j)).const_mul (1 / 2 : ℝ)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; congr 1; rw [sq, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad_eq : (∫ x : EuclideanSpace ℝ (Fin 1),
      (∑ i : J, w.ofLp i * gaussianMovingAverageKernel (i.1 - x)) ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin 1),
        (∑ j : Fin n, s j * gaussianMovingAverageKernel (t j - x)) ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; congr 1; exact hw_sum (fun u : J ↦ gaussianMovingAverageKernel (u.1 - x)))
  rw [hquad_eq]
  have hlevy_eq : (∫ x : EuclideanSpace ℝ (Fin 1),
      levyExponent 0 1 0 (∑ j : Fin n, s j * gaussianMovingAverageKernel (t j - x))) =
      (((1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 1),
        (∑ j : Fin n, s j * gaussianMovingAverageKernel (t j - x)) ^ 2 : ℝ) : ℂ) := by
    simp_rw [levyExponent_pureGaussian]; rw [← integral_const_mul]
    exact Complex.ofRealCLM.integral_comp_comm hlin_int
  rw [hlevy_eq]; push_cast; ring

private lemma isContinuousInMeasure_gaussCoord : IsContinuousInMeasure gaussProb gaussCoord := by
  rw [isContinuousInMeasure_iff]; intro t₀
  rw [isContinuousInMeasureAt_iff_norm]; intro ε hε
  let upper : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal ((Real.sqrt (Real.pi / 2) * (2 - 2 * Real.exp (-(t 0 - t₀ 0) ^ 2 / 2))) /
      ε ^ 2)
  have hupper_cont : Continuous upper := by
    refine ENNReal.continuous_ofReal.comp ?_
    have hc0 : Continuous (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous
    fun_prop
  have htend_upper : Tendsto upper (𝓝 t₀) (𝓝 0) := by simpa [upper] using hupper_cont.tendsto t₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ≥0∞))
    (f := fun t ↦ gaussProb {ω | ε ≤ ‖gaussCoord t ω - gaussCoord t₀ ω‖})
    tendsto_const_nhds htend_upper (fun _ ↦ zero_le) (fun t ↦ ?_)
  dsimp only; classical
  let J : Finset (EuclideanSpace ℝ (Fin 1)) := {t, t₀}
  let u : J := ⟨t, Finset.mem_insert_self t {t₀}⟩
  let u₀ : J := ⟨t₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self t₀)⟩
  let μJ : Measure (EuclideanSpace ℝ J) := multivariateGaussian 0 (gaussCovMat J)
  have hS := gaussCovMat_posSemidef J
  have hmap : gaussProb.map J.restrict = gaussFam J :=
    map_restrict_projectiveLimit (α := GaussFiber) gaussFam isProjectiveMeasureFamily_gaussFam J
  let S_pi : Set (∀ v : J, GaussFiber v.1) := {z | ε ≤ |z u - z u₀|}
  have hS_pi_meas : MeasurableSet S_pi :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((measurable_pi_apply u).sub (measurable_pi_apply u₀)))
  have hmeas_eq : gaussProb {ω | ε ≤ ‖gaussCoord t ω - gaussCoord t₀ ω‖} =
      μJ {y : EuclideanSpace ℝ J | ε ≤ |y u - y u₀|} := by
    have hpre : {ω | ε ≤ ‖gaussCoord t ω - gaussCoord t₀ ω‖} = J.restrict ⁻¹' S_pi := by
      ext ω; simp [S_pi, gaussCoord, Real.norm_eq_abs, u, u₀]
    rw [hpre, ← Measure.map_apply J.measurable_restrict hS_pi_meas, hmap]; unfold gaussFam
    rw [Measure.map_apply (MeasurableEquiv.toLp 2 (∀ v : J, GaussFiber v.1)).symm.measurable
      hS_pi_meas]; rfl
  rw [hmeas_eq]
  have hlp_u : MemLp (fun y : EuclideanSpace ℝ J ↦ y u) 2 μJ :=
    IsGaussian.memLp_dual μJ (EuclideanSpace.proj u) 2 (by simp)
  have hlp_u0 : MemLp (fun y : EuclideanSpace ℝ J ↦ y u₀) 2 μJ :=
    IsGaussian.memLp_dual μJ (EuclideanSpace.proj u₀) 2 (by simp)
  have hint_eval : ∀ v : J, (∫ y : EuclideanSpace ℝ J, y v ∂μJ) = 0 := fun v ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ J)) hS
      (i := v)
    have hid := integral_id_gaussianReal (μ := ((0 : EuclideanSpace ℝ J).ofLp v))
      (v := (gaussCovMat J v v).toNNReal)
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)] at hid
    simpa using hid
  have hint_diff : (∫ y : EuclideanSpace ℝ J, (y u - y u₀) ∂μJ) = 0 := by
    rw [integral_sub (hlp_u.integrable one_le_two) (hlp_u0.integrable one_le_two),
      hint_eval u, hint_eval u₀, sub_zero]
  have hvar : Var[(fun y : EuclideanSpace ℝ J ↦ y u) -
        (fun y : EuclideanSpace ℝ J ↦ y u₀); μJ] =
      Real.sqrt (Real.pi / 2) * (2 - 2 * Real.exp (-(t 0 - t₀ 0) ^ 2 / 2)) := by
    rw [variance_sub hlp_u hlp_u0, variance_eval_multivariateGaussian hS u,
      covariance_eval_multivariateGaussian hS u u₀, variance_eval_multivariateGaussian hS u₀]
    dsimp only [gaussCovMat, u, u₀]
    rw [integral_gaussianMovingAverageKernel_mul t t,
      integral_gaussianMovingAverageKernel_mul t t₀,
      integral_gaussianMovingAverageKernel_mul t₀ t₀]
    simp only [sub_self, sq, mul_zero, neg_zero, zero_div, Real.exp_zero, mul_one]; ring
  have hcheb := meas_ge_le_variance_div_sq (hlp_u.sub hlp_u0) hε
  simp only [Pi.sub_apply, hint_diff, sub_zero] at hcheb
  rwa [hvar] at hcheb

/-- Concrete non-degenerate joint-satisfiability witness for
`isShortRangeDependent_of_idMovingAverage`: there exists a probability space `(Ω, P)` and a
measurable stationary Gaussian moving average random field `X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ`
with kernel `gaussianMovingAverageKernel` (`a₀ = 0`, `b₀ = 1`, `ν₀ = 0`) that satisfies
`IsIDMovingAverage`, all three hypotheses of `isShortRangeDependent_of_idMovingAverage` at
`r = 1 / 2`, `IsShortRangeDependent P X`, and has a non-degenerate marginal law at the origin
(`𝔼[exp(i X(0))] ≠ 1`). -/
theorem exists_nondegenerate_idMovingAverage_srd :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ),
      IsIDMovingAverage P X 0 1 0 gaussianMovingAverageKernel ∧
      volume (superlevelSet 0 1 0 gaussianMovingAverageKernel (1 / 2)) < ∞ ∧
      Integrable (fun s : ℝ ↦
        sigma 0 1 0 gaussianMovingAverageKernel s / s *
          Real.exp (-(1 - 1 / 2) * sigmaSq 0 1 0 gaussianMovingAverageKernel s))
        (volume.restrict (Set.Ioi 0)) ∧
      Integrable (rhoTilde 0 1 0 gaussianMovingAverageKernel) volume ∧
      IsShortRangeDependent P X ∧
      gaussianMovingAverageKernel 0 = 1 ∧
      (∫ ω, Complex.exp (Complex.I * ((X 0 ω : ℝ) : ℂ)) ∂P) ≠ 1 := by
  obtain ⟨X, hX_meas, hmod⟩ := exists_measurable_modification_of_isContinuousInMeasure
    (d := 1) (P := gaussProb) (X := gaussCoord)
    (fun t ↦ (measurable_pi_apply t).aemeasurable) isContinuousInMeasure_gaussCoord
  have hX_eval_meas : ∀ t : EuclideanSpace ℝ (Fin 1), Measurable (X t) :=
    fun t ↦ hX_meas.comp measurable_prodMk_left
  have hae_fin : ∀ (n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin 1)),
      ∀ᵐ ω ∂gaussProb, ∀ j : Fin n, X (u j) ω = gaussCoord (u j) ω := fun n u ↦
    eventually_all.mpr fun j ↦ (hmod.ae_eq_eval (u j)).symm
  have hchar_X : ∀ (n : ℕ) (u : Fin n → EuclideanSpace ℝ (Fin 1)) (s : Fin n → ℝ),
      (∫ ω, Complex.exp (Complex.I * ((∑ j, s j * X (u j) ω : ℝ) : ℂ)) ∂gaussProb) =
        Complex.exp (-∫ x : EuclideanSpace ℝ (Fin 1),
          levyExponent 0 1 0 (∑ j, s j * gaussianMovingAverageKernel (u j - x))) := fun n u s ↦ by
    rw [← charFun_linear_comb_gaussCoord n u s]; refine integral_congr_ae ?_
    filter_upwards [hae_fin n u] with ω hω; simp_rw [hω]
  have hstat : IsMeasurableStationaryField gaussProb X := by
    rw [isMeasurableStationaryField_def]
    refine ⟨inferInstance, hX_meas, fun n t h ↦ ?_⟩
    let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
    let ν₁ : Measure (Fin n → ℝ) := Measure.map (fun ω (i : Fin n) ↦ X (t i + h) ω) gaussProb
    let ν₂ : Measure (Fin n → ℝ) := Measure.map (fun ω (i : Fin n) ↦ X (t i) ω) gaussProb
    have hm₁ : Measurable (fun ω (i : Fin n) ↦ X (t i + h) ω) :=
      Measurable.of_eval fun i ↦ hX_eval_meas (t i + h)
    have hm₂ : Measurable (fun ω (i : Fin n) ↦ X (t i) ω) :=
      Measurable.of_eval fun i ↦ hX_eval_meas (t i)
    have hfin₁ : IsFiniteMeasure (ν₁.map e) := ⟨by
      dsimp only [ν₁]
      rw [Measure.map_map e.measurable hm₁, Measure.map_apply (e.measurable.comp hm₁)
        MeasurableSet.univ, Set.preimage_univ, measure_univ]; exact ENNReal.one_lt_top⟩
    have hfin₂ : IsFiniteMeasure (ν₂.map e) := ⟨by
      dsimp only [ν₂]
      rw [Measure.map_map e.measurable hm₂, Measure.map_apply (e.measurable.comp hm₂)
        MeasurableSet.univ, Set.preimage_univ, measure_univ]; exact ENNReal.one_lt_top⟩
    have hmap_eq : ν₁.map e = ν₂.map e := by
      apply Measure.ext_of_charFun; ext v
      have hcf : ∀ (u : Fin n → EuclideanSpace ℝ (Fin 1))
          (hmu : Measurable (fun ω (i : Fin n) ↦ X (u i) ω)),
          charFun ((Measure.map (fun ω (i : Fin n) ↦ X (u i) ω) gaussProb).map e) v =
            Complex.exp (-∫ x : EuclideanSpace ℝ (Fin 1),
              levyExponent 0 1 0 (∑ j, v j * gaussianMovingAverageKernel (u j - x))) :=
        fun u hmu ↦ by
          rw [Measure.map_map e.measurable hmu, MeasureTheory.charFun_apply,
            integral_map (e.measurable.comp hmu).aemeasurable (by fun_prop),
            ← hchar_X n u (fun j ↦ v j)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only [Function.comp_apply]
          have hinner : ⟪e (fun i ↦ X (u i) ω), v⟫_ℝ = ∑ j : Fin n, v j * X (u j) ω := by
            simp [e, PiLp.inner_apply]
          rw [hinner, mul_comm _ Complex.I]
      rw [hcf (fun i ↦ t i + h) hm₁, hcf t hm₂]; congr 2
      have hshift : ∀ (j : Fin n) (x : EuclideanSpace ℝ (Fin 1)),
          t j + h - x = t j - (x - h) := fun _ _ ↦ by abel
      simp_rw [hshift]
      exact integral_sub_right_eq_self (fun y : EuclideanSpace ℝ (Fin 1) ↦
        levyExponent 0 1 0 (∑ j, v j * gaussianMovingAverageKernel (t j - y))) h
    calc ν₁ = (ν₁.map e).map e.symm := by
            rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
      _ = (ν₂.map e).map e.symm := by rw [hmap_eq]
      _ = ν₂ := by
            rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  have hν0 : IsLevyMeasure (0 : Measure ℝ) := by simp [isLevyMeasure_iff]
  have hlam : IsLambdaIntegrable 0 1 0 gaussianMovingAverageKernel := by
    rw [isLambdaIntegrable_def]
    refine ⟨continuous_gaussianMovingAverageKernel.measurable, ?_, ?_, ?_⟩
    · simp only [integral_zero_measure, add_zero, abs_zero, mul_zero]; exact integrable_zero _ _ _
    · simpa [one_pow, one_mul] using integrable_gaussianMovingAverageKernel_sq
    · simp only [integral_zero_measure]; exact integrable_zero _ _ _
  have hID : IsIDMovingAverage gaussProb X 0 1 0 gaussianMovingAverageKernel := by
    rw [isIDMovingAverage_def]; exact ⟨hstat, hν0, zero_le_one, hlam, hchar_X⟩
  have hAc : volume (superlevelSet 0 1 0 gaussianMovingAverageKernel (1 / 2)) < ∞ := by
    have hsub : superlevelSet 0 1 0 gaussianMovingAverageKernel (1 / 2) ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
      intro t ht; rw [superlevelSet_def] at ht
      change (1 / 2 : ℝ) < rhoTilde 0 1 0 gaussianMovingAverageKernel t at ht
      rw [rhoTilde_gaussianMovingAverageKernel] at ht
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hnorm : ‖t‖ = |t 0| := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      rw [hnorm] at hgt
      have hexp_lt : Real.exp (-(t 0) ^ 2 / 2) < Real.exp (-2) :=
        Real.exp_lt_exp.mpr (by nlinarith [sq_abs (t 0), abs_nonneg (t 0)])
      have hexp2_le : Real.exp (-2) ≤ 1 / 3 := by
        rw [Real.exp_neg]
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        exact ((inv_le_inv₀ (Real.exp_pos 2) (by positivity)).mpr h3).trans_eq (by ring)
      linarith
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hint_s : Integrable (fun s : ℝ ↦
      sigma 0 1 0 gaussianMovingAverageKernel s / s *
        Real.exp (-(1 - 1 / 2) * sigmaSq 0 1 0 gaussianMovingAverageKernel s))
      (volume.restrict (Set.Ioi 0)) := by
    let c : ℝ := (1 / 2 : ℝ) * Real.sqrt (Real.pi / 2)
    have hc_pos : 0 < c := by positivity
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)).const_mul
      (Real.sqrt c)).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := hs
    rw [sigma_gaussianMovingAverageKernel s, sigmaSq_gaussianMovingAverageKernel s,
      abs_of_pos hs_pos]; dsimp only [c]
    have hdiv : Real.sqrt ((1 / 2 : ℝ) * Real.sqrt (Real.pi / 2)) * s / s =
        Real.sqrt ((1 / 2 : ℝ) * Real.sqrt (Real.pi / 2)) := mul_div_cancel_right₀ _ hs_pos.ne'
    change Real.sqrt ((1 / 2 : ℝ) * Real.sqrt (Real.pi / 2)) *
        Real.exp (-((1 / 2 : ℝ) * Real.sqrt (Real.pi / 2) / 2) * s ^ 2) =
      Real.sqrt ((1 / 2 : ℝ) * Real.sqrt (Real.pi / 2)) * s / s *
        Real.exp (-(1 - 1 / 2) * ((1 / 2 : ℝ) * Real.sqrt (Real.pi / 2) * s ^ 2))
    rw [hdiv]; ring_nf
  have hint_rho : Integrable (rhoTilde 0 1 0 gaussianMovingAverageKernel) volume := by
    refine ((measurePreserving_eval0.integrable_comp_emb measurableEmbedding_eval0).mpr
      (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / 2))).congr
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply]; rw [rhoTilde_gaussianMovingAverageKernel t]; ring_nf
  have hSRD : IsShortRangeDependent gaussProb X :=
    isShortRangeDependent_of_idMovingAverage hID (by norm_num : (1 / 2 : ℝ) < 1)
      hAc hint_s hint_rho
  have hf0 : gaussianMovingAverageKernel 0 = 1 := by simp
  have hnondeg : (∫ ω, Complex.exp (Complex.I * ((X 0 ω : ℝ) : ℂ)) ∂gaussProb) ≠ 1 := fun heq1 ↦ by
    have hnorm := norm_charFun_zero_eq_exp_neg_sigmaSq hID 1
    simp only [one_mul] at hnorm
    rw [heq1, norm_one, sigmaSq_gaussianMovingAverageKernel 1, one_pow, mul_one] at hnorm
    have hlt : Real.exp (-((1 / 2 : ℝ) * Real.sqrt (Real.pi / 2))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    linarith
  exact ⟨∀ t : EuclideanSpace ℝ (Fin 1), GaussFiber t, inferInstance, gaussProb, X,
    hID, hAc, hint_s, hint_rho, hSRD, hf0, hnondeg⟩

end GaussianMovingAverageWitness

end Papers.arxiv_2407_09205
