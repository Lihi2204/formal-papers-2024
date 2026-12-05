module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.RandomVarianceMoments

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Boundary Continuity of `Z(α, d)` and Weak Convergence of `nvmLimitLaw`

Upper-boundary ($\alpha \uparrow 1$) and lower-boundary ($\alpha \downarrow 1 - 2d$) $L^2$ and
in-probability continuity $Z(\alpha, d) \xrightarrow{P} 1$, weak convergence of the normal
variance mixture limit law $\mathrm{nvmLimitLaw}\ \alpha\ d$ to $\mathcal{N}(0, 1)$ at both
boundaries, and concrete joint inhabitation witnesses for Ould-Haye and Philippe (2025)
(`arXiv:2409.09498`).

## Main declarations

- `Papers.«arxiv-2409.09498».tendsto_integral_sub_one_sq_randomVarianceZ_nhdsWithin_Iio`,
  `tendsto_measure_randomVarianceZ_sub_one_nhdsWithin_Iio`, and
  `tendsto_measure_canonicalRandomVarianceZ_sub_one_nhdsWithin_Iio`: $L^2$ and in-probability
  convergence $Z(\alpha, d) \xrightarrow{P} 1$ as $\alpha \uparrow 1$.
- `Papers.«arxiv-2409.09498».tendsto_integral_sub_one_sq_randomVarianceZ_nhdsWithin_Ioi`,
  `tendsto_measure_randomVarianceZ_sub_one_nhdsWithin_Ioi`, and
  `tendsto_measure_canonicalRandomVarianceZ_sub_one_nhdsWithin_Ioi`: $L^2$ and in-probability
  convergence $Z(\alpha, d) \xrightarrow{P} 1$ as $\alpha \downarrow 1 - 2d$.
- `Papers.«arxiv-2409.09498».tendsto_nvmLimitLaw_nhdsWithin_Iio` and
  `tendsto_nvmLimitLaw_nhdsWithin_Ioi`: weak convergence of $\mathrm{nvmLimitLaw}\ \alpha\ d$
  (as a `ProbabilityMeasure ℝ`) to `gaussianReal 0 1` as $\alpha \uparrow 1$ and as
  $\alpha \downarrow 1 - 2d$.
- `Papers.«arxiv-2409.09498».canonicalRandomVarianceZ_spec`: concrete joint inhabitation witness at
  $\alpha = 3 / 4$, $d = 1 / 4$.

## Source correspondence

In `subsampling.tex`:
- `\label{continuity}` in `\label{them1}` (iii) (and its proof on lines 737--832,
  `\label{int11}`, `\label{int22}`):
  `tendsto_integral_sub_one_sq_randomVarianceZ_nhdsWithin_Iio`,
  `tendsto_measure_randomVarianceZ_sub_one_nhdsWithin_Iio`,
  `tendsto_measure_canonicalRandomVarianceZ_sub_one_nhdsWithin_Iio`,
  `tendsto_integral_sub_one_sq_randomVarianceZ_nhdsWithin_Ioi`,
  `tendsto_measure_randomVarianceZ_sub_one_nhdsWithin_Ioi`, and
  `tendsto_measure_canonicalRandomVarianceZ_sub_one_nhdsWithin_Ioi`.
- Phase-diagram boundary continuity between `\label{clt1}` and `\label{clt11}` (lines 376--440):
  `tendsto_nvmLimitLaw_nhdsWithin_Iio` and `tendsto_nvmLimitLaw_nhdsWithin_Ioi`.

## Formalization notes

None in the declarations of this module (see `Papers.arxiv-2409.09498.RandomVarianceMoments` for
the intermediate moment constant in `\label{moments_problem}`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2409_09498

/-! ### Section 1: Boundary Continuity `Z(α, d) →^P 1` as `α ↑ 1` and `α ↓ 1 - 2d` -/

section BoundaryContinuity

private lemma continuousAt_Gamma_of_pos {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
  (Real.differentiableAt_Gamma fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt

private lemma integral_sub_one_sq_randomVarianceZ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α d : ℝ} (h : IsUnitAlphaStableSubordinator P L α)
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    ∫ ω, (randomVarianceZ L α d ω - 1) ^ 2 ∂P =
      (∫ ω, (randomVarianceZ L α d ω) ^ 2 ∂P) - 1 := by
  have hP := h.isProbabilityMeasure
  have h1 : Integrable (fun ω ↦ randomVarianceZ L α d ω) P := by
    simpa only [pow_one] using h.integrable_pow_randomVarianceZ hd1 hrα 1
  have h1_mul : Integrable (fun ω ↦ 2 * randomVarianceZ L α d ω) P := h1.const_mul 2
  have h2 := h.integrable_pow_randomVarianceZ hd1 hrα 2
  have hsub : Integrable (fun ω ↦ (randomVarianceZ L α d ω) ^ 2 - 2 * randomVarianceZ L α d ω) P :=
    h2.sub h1_mul
  have hexp : (fun ω ↦ (randomVarianceZ L α d ω - 1) ^ 2) =
      fun ω ↦ ((randomVarianceZ L α d ω) ^ 2 - 2 * randomVarianceZ L α d ω) + 1 := by
    ext ω; ring
  rw [hexp, integral_add hsub (integrable_const 1),
    integral_sub h2 h1_mul, integral_const_mul, integral_const, probReal_univ,
    one_smul, h.integral_randomVarianceZ hd1 hrα]
  ring

private lemma measure_randomVarianceZ_sub_one_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α d ε : ℝ} (h : IsUnitAlphaStableSubordinator P L α)
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) (hε : 0 < ε) :
    P {ω | ε ≤ |randomVarianceZ L α d ω - 1|} ≤
      ENNReal.ofReal (((∫ ω, (randomVarianceZ L α d ω) ^ 2 ∂P) - 1) / ε ^ 2) := by
  have hP := h.isProbabilityMeasure
  let A : Set Ω := {ω | ε ≤ |randomVarianceZ L α d ω - 1|}
  have hAm : MeasurableSet A :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((h.measurable_randomVarianceZ d).sub_const 1))
  have hint : Integrable (fun ω ↦ (randomVarianceZ L α d ω - 1) ^ 2) P := by
    have h1 : Integrable (fun ω ↦ 2 * randomVarianceZ L α d ω) P := by
      simpa only [pow_one] using (h.integrable_pow_randomVarianceZ hd1 hrα 1).const_mul 2
    have h2 := h.integrable_pow_randomVarianceZ hd1 hrα 2
    exact ((h2.sub h1).add (integrable_const 1)).congr
      (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hmul : ENNReal.ofReal (ε ^ 2) * P A ≤
      ENNReal.ofReal (∫ ω, (randomVarianceZ L α d ω - 1) ^ 2 ∂P) := by
    calc ENNReal.ofReal (ε ^ 2) * P A
      _ = ∫⁻ _ in A, ENNReal.ofReal (ε ^ 2) ∂P := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in A, ENNReal.ofReal ((randomVarianceZ L α d ω - 1) ^ 2) ∂P := by
          refine setLIntegral_mono' hAm fun ω hω ↦ ENNReal.ofReal_le_ofReal ?_
          rw [← sq_abs (randomVarianceZ L α d ω - 1)]
          exact pow_le_pow_left₀ hε.le hω 2
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((randomVarianceZ L α d ω - 1) ^ 2) ∂P :=
          lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (∫ ω, (randomVarianceZ L α d ω - 1) ^ 2 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε_ne : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hε2).ne'
  rw [← integral_sub_one_sq_randomVarianceZ h hd1 hrα,
    ENNReal.ofReal_div_of_pos hε2, ENNReal.le_div_iff_mul_le (Or.inl hε_ne)
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmul

/-- **Upper-boundary L² convergence (`α ↑ 1`)**: as `α → 1` from below, the centered second moment
`∫ ω, (Z(α, d) ω - 1)^2 ∂(P α)` tends to `0` uniformly over any family of unit-Laplace `α`-stable
subordinators. -/
theorem tendsto_integral_sub_one_sq_randomVarianceZ_nhdsWithin_Iio {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1 / 2)
    {Ω : ℝ → Type*} [∀ α, MeasurableSpace (Ω α)] (P : ∀ α, Measure (Ω α))
    (L : ∀ α, ℝ → Ω α → ℝ)
    (hL : ∀ᶠ α in 𝓝[<] (1 : ℝ), IsUnitAlphaStableSubordinator (P α) (L α) α) :
    Tendsto (fun α ↦ ∫ ω, (randomVarianceZ (L α) α d ω - 1) ^ 2 ∂P α) (𝓝[<] 1) (𝓝 0) := by
  let r : ℝ := 1 - 2 * d
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  let B (α : ℝ) : ℝ :=
    (α * Real.Gamma r / Real.Gamma (r / α)) ^ 2 *
      (Real.Gamma (2 * r / α) / (α * Real.Gamma (2 * r))) - 1
  have hB_lim : Tendsto B (𝓝 1) (𝓝 0) := by
    have hcont1 : ContinuousAt (fun α : ℝ ↦ r / α) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    have hcont2 : ContinuousAt (fun α : ℝ ↦ 2 * r / α) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    have hΓ1 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (r / α)) 1 :=
      (continuousAt_Gamma_of_pos (by simpa using hr0)).comp hcont1
    have hΓ2 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (2 * r / α)) 1 :=
      (continuousAt_Gamma_of_pos (by simp; linarith)).comp hcont2
    have hB_cont : ContinuousAt B 1 := by
      refine (((continuousAt_id.mul continuousAt_const).div hΓ1 ?_).pow 2 |>.mul
        (hΓ2.div (continuousAt_id.mul continuousAt_const) ?_)).sub continuousAt_const
      · simpa using (Real.Gamma_pos_of_pos hr0).ne'
      · simpa using (Real.Gamma_pos_of_pos (by linarith : 0 < 2 * r)).ne'
    have hB1 : B 1 = 0 := by
      dsimp only [B]
      have h1 : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr0).ne'
      have h2 : Real.Gamma (2 * r) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      rw [div_one, div_one, one_mul, one_mul, div_self h1, div_self h2]; ring
    simpa [hB1] using hB_cont.tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hB_lim.mono_left nhdsWithin_le_nhds) ?_ ?_
  · exact Eventually.of_forall fun α ↦ integral_nonneg fun _ ↦ sq_nonneg _
  · filter_upwards [hL, Ioo_mem_nhdsLT hr1] with α hα hα_mem
    rw [integral_sub_one_sq_randomVarianceZ hα hd1 hα_mem.1]
    have hle := hα.integral_pow_randomVarianceZ_le hd1 hα_mem.1 (k := 2) (by norm_num)
    simpa [B, r, Nat.cast_ofNat] using sub_le_sub_right hle 1

/-- **Upper-boundary continuity in probability (`α ↑ 1`)**: for `0 < d < 1/2` and any `ε > 0`,
`P α {ω | ε ≤ |Z(α, d) ω - 1|} → 0` as `α ↑ 1`. -/
theorem tendsto_measure_randomVarianceZ_sub_one_nhdsWithin_Iio {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1 / 2)
    {Ω : ℝ → Type*} [∀ α, MeasurableSpace (Ω α)] (P : ∀ α, Measure (Ω α))
    (L : ∀ α, ℝ → Ω α → ℝ)
    (hL : ∀ᶠ α in 𝓝[<] (1 : ℝ), IsUnitAlphaStableSubordinator (P α) (L α) α)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun α ↦ P α {ω | ε ≤ |randomVarianceZ (L α) α d ω - 1|}) (𝓝[<] 1) (𝓝 0) := by
  have hsq := tendsto_integral_sub_one_sq_randomVarianceZ_nhdsWithin_Iio hd0 hd1 P L hL
  have hdiv0 : Tendsto
      (fun α ↦ (∫ ω, (randomVarianceZ (L α) α d ω - 1) ^ 2 ∂P α) / ε ^ 2) (𝓝[<] 1) (𝓝 0) := by
    simpa using hsq.div_const (ε ^ 2)
  have hdiv : Tendsto (fun α ↦ ENNReal.ofReal
      ((∫ ω, (randomVarianceZ (L α) α d ω - 1) ^ 2 ∂P α) / ε ^ 2)) (𝓝[<] 1) (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hdiv0
    rwa [ENNReal.ofReal_zero] at hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hL, Ioo_mem_nhdsLT (by linarith : 1 - 2 * d < 1)] with α hα hα_mem
  rw [integral_sub_one_sq_randomVarianceZ hα hd1 hα_mem.1]
  exact measure_randomVarianceZ_sub_one_ge_le hα hd1 hα_mem.1 hε

/-- Canonical specialization of `α ↑ 1` continuity in probability for `canonicalRandomVarianceZ`. -/
theorem tendsto_measure_canonicalRandomVarianceZ_sub_one_nhdsWithin_Iio {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun α ↦ stableSubordinatorProb α {ω | ε ≤ |canonicalRandomVarianceZ α d ω - 1|})
      (𝓝[<] 1) (𝓝 0) := by
  refine tendsto_measure_randomVarianceZ_sub_one_nhdsWithin_Iio hd0 hd1
    stableSubordinatorProb stableSubordinator ?_ hε
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
  exact isUnitAlphaStableSubordinator_stableSubordinator hα.1 hα.2

private def incKer {Ω : Type*} (L : ℝ → Ω → ℝ) (r : ℝ) (p : ℝ × ℝ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (|L (max p.2 0) ω - L (max p.1 0) ω| ^ (-r))

private lemma measurable_incKer_uncurry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {α : ℝ} (h : IsUnitAlphaStableSubordinator P L α) (r : ℝ) :
    Measurable (uncurry (incKer L r)) :=
  ENNReal.measurable_ofReal.comp
    ((continuous_abs.measurable.comp
      ((h.measurable_uncurry.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).sub
        (h.measurable_uncurry.comp
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))).pow_const (-r))

private lemma measurable_incKer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {α : ℝ} (h : IsUnitAlphaStableSubordinator P L α) (r : ℝ) (p : ℝ × ℝ) :
    Measurable (incKer L r p) :=
  ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
    ((h.measurable_eval (le_max_right p.2 0)).sub
      (h.measurable_eval (le_max_right p.1 0)))).pow_const (-r))

private lemma measurable_incKer_left {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {α : ℝ} (h : IsUnitAlphaStableSubordinator P L α) (r : ℝ) (ω : Ω) :
    Measurable fun p : ℝ × ℝ ↦ incKer L r p ω := by
  have hm : Monotone fun t : ℝ ↦ L (max t 0) ω := fun a b hab ↦
    h.monotoneOn ω (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hL : Measurable fun t : ℝ ↦ L (max t 0) ω := hm.measurable
  exact ENNReal.measurable_ofReal.comp
    ((continuous_abs.measurable.comp
      ((hL.comp measurable_snd).sub (hL.comp measurable_fst))).pow_const (-r))

private lemma lintegral_incKer_upperTri {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {α r : ℝ} (h : IsUnitAlphaStableSubordinator P L α) (hr : 0 < r)
    {p : ℝ × ℝ} (hp : p ∈ upperTri) :
    ∫⁻ ω, incKer L r p ω ∂P =
      ENNReal.ofReal ((Real.Gamma (r / α) / (α * Real.Gamma r)) * (p.2 - p.1) ^ (-r / α)) := by
  have hp1 : 0 ≤ p.1 := hp.1.le; have hp2 : 0 ≤ p.2 := (hp.1.trans hp.2.1).le
  have heq : (fun ω ↦ incKer L r p ω) = fun ω ↦ ENNReal.ofReal (|L p.2 ω - L p.1 ω| ^ (-r)) := by
    ext ω; simp [incKer, max_eq_left hp1, max_eq_left hp2]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (h.integrable_abs_sub_rpow_neg hp1 hp2 hr)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    h.integral_abs_sub_rpow_neg hp1 hp2 hr, abs_of_pos (sub_pos.mpr hp.2.1), mul_comm]

private lemma lintegral_incKer_mul_disjoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {α : ℝ} (r : ℝ) (h : IsUnitAlphaStableSubordinator P L α)
    (p q : ℝ × ℝ) (hp : p ∈ upperTri) (hq : q ∈ upperTri) (hpq : p.2 ≤ q.1) :
    ∫⁻ ω, incKer L r p ω * incKer L r q ω ∂P =
      (∫⁻ ω, incKer L r p ω ∂P) * ∫⁻ ω, incKer L r q ω ∂P := by
  have hp1 : 0 ≤ p.1 := hp.1.le; have hp2 : 0 ≤ p.2 := (hp.1.trans hp.2.1).le
  have hq1 : 0 ≤ q.1 := hq.1.le; have hq2 : 0 ≤ q.2 := (hq.1.trans hq.2.1).le
  let τ : ℕ → ℝ≥0 := fun i ↦
    if i = 0 then Real.toNNReal p.1 else if i = 1 then Real.toNNReal p.2
    else if i = 2 then Real.toNNReal q.1 else Real.toNNReal q.2
  have hτ : Monotone τ := fun i j hij ↦ by
    dsimp only [τ]
    split_ifs <;>
      first | omega | exact le_rfl | exact Real.toNNReal_le_toNNReal (by linarith [hp.2.1, hq.2.1])
  let Δ (i : ℕ) (ω : Ω) : ℝ := L (τ (i + 1)) ω - L (τ i) ω
  have hind : Δ 0 ⟂ᵢ[P] Δ 2 :=
    (h.isLevyProcess.hasIndepIncrements.nat hτ).indepFun (by decide : (0 : ℕ) ≠ 2)
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|x| ^ (-r))
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const _)
  have hind' : incKer L r p ⟂ᵢ[P] incKer L r q := by
    refine (hind.comp hgm hgm).congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
    · change ENNReal.ofReal (|L (Real.toNNReal p.2 : ℝ) ω - L (Real.toNNReal p.1 : ℝ) ω| ^ (-r)) =
        ENNReal.ofReal (|L (max p.2 0) ω - L (max p.1 0) ω| ^ (-r))
      rw [Real.coe_toNNReal p.1 hp1, Real.coe_toNNReal p.2 hp2, max_eq_left hp1, max_eq_left hp2]
    · change ENNReal.ofReal (|L (Real.toNNReal q.2 : ℝ) ω - L (Real.toNNReal q.1 : ℝ) ω| ^ (-r)) =
        ENNReal.ofReal (|L (max q.2 0) ω - L (max q.1 0) ω| ^ (-r))
      rw [Real.coe_toNNReal q.1 hq1, Real.coe_toNNReal q.2 hq2, max_eq_left hq1, max_eq_left hq2]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (measurable_incKer h r p) (measurable_incKer h r q) hind'

private lemma lintegral_incKer_mul_nested_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {α r : ℝ} (h : IsUnitAlphaStableSubordinator P L α) (hr : 0 < r)
    {p q : ℝ × ℝ} (hp : p ∈ upperTri) (hq : q ∈ upperTri) (h1 : p.1 < q.1) (h2 : q.2 < p.2) :
    ∫⁻ ω, incKer L r p ω * incKer L r q ω ∂P ≤
      ENNReal.ofReal (((Real.Gamma (r / (2 * α)) / (α * Real.Gamma (r / 2))) ^ 2 *
          (Real.Gamma (r / α) / (α * Real.Gamma r))) *
        ((q.1 - p.1) ^ (-(r / α) / 2) * (q.2 - q.1) ^ (-(r / α)) *
          (p.2 - q.2) ^ (-(r / α) / 2))) := by
  have hp1 : 0 ≤ p.1 := hp.1.le; have hp2 : 0 ≤ p.2 := (hp.1.trans hp.2.1).le
  have hq1 : 0 ≤ q.1 := hq.1.le; have hq2 : 0 ≤ q.2 := (hq.1.trans hq.2.1).le
  let τ : ℕ → ℝ≥0 := fun i ↦
    if i = 0 then Real.toNNReal p.1 else if i = 1 then Real.toNNReal q.1
    else if i = 2 then Real.toNNReal q.2 else Real.toNNReal p.2
  have hτ : Monotone τ := fun i j hij ↦ by
    dsimp only [τ]
    split_ifs <;>
      first | omega | exact le_rfl | exact Real.toNNReal_le_toNNReal (by linarith [hq.2.1])
  let g : ℕ → ℝ → ℝ≥0∞ := fun i x ↦
    if i = 1 then ENNReal.ofReal (|x| ^ (-r)) else ENNReal.ofReal (|x| ^ (-(r / 2)))
  have hgm (i : ℕ) : Measurable (g i) := by
    dsimp only [g]
    split_ifs <;> exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const _)
  let X (i : ℕ) (ω : Ω) : ℝ≥0∞ := g i (L (τ (i + 1)) ω - L (τ i) ω)
  have hX_ind : iIndepFun X P := (h.isLevyProcess.hasIndepIncrements.nat hτ).comp g hgm
  have hX_meas (i : ℕ) : Measurable (X i) :=
    (hgm i).comp ((h.measurable_eval (τ (i + 1)).2).sub (h.measurable_eval (τ i).2))
  have hX0_eq (ω : Ω) : X 0 ω = ENNReal.ofReal (|L q.1 ω - L p.1 ω| ^ (-(r / 2))) := by
    change ENNReal.ofReal
        (|L (Real.toNNReal q.1 : ℝ) ω - L (Real.toNNReal p.1 : ℝ) ω| ^ (-(r / 2))) =
      ENNReal.ofReal (|L q.1 ω - L p.1 ω| ^ (-(r / 2)))
    rw [Real.coe_toNNReal p.1 hp1, Real.coe_toNNReal q.1 hq1]
  have hX1_eq (ω : Ω) : X 1 ω = ENNReal.ofReal (|L q.2 ω - L q.1 ω| ^ (-r)) := by
    change ENNReal.ofReal (|L (Real.toNNReal q.2 : ℝ) ω - L (Real.toNNReal q.1 : ℝ) ω| ^ (-r)) =
      ENNReal.ofReal (|L q.2 ω - L q.1 ω| ^ (-r))
    rw [Real.coe_toNNReal q.1 hq1, Real.coe_toNNReal q.2 hq2]
  have hX2_eq (ω : Ω) : X 2 ω = ENNReal.ofReal (|L p.2 ω - L q.2 ω| ^ (-(r / 2))) := by
    change ENNReal.ofReal
        (|L (Real.toNNReal p.2 : ℝ) ω - L (Real.toNNReal q.2 : ℝ) ω| ^ (-(r / 2))) =
      ENNReal.ofReal (|L p.2 ω - L q.2 ω| ^ (-(r / 2)))
    rw [Real.coe_toNNReal q.2 hq2, Real.coe_toNNReal p.2 hp2]
  have hae_le : ∀ᵐ ω ∂P, incKer L r p ω * incKer L r q ω ≤ ∏ i ∈ ({0, 1, 2} : Finset ℕ), X i ω := by
    filter_upwards [h.ae_pos_sub hp1 h1, h.ae_pos_sub hq1 hq.2.1, h.ae_pos_sub hq2 h2]
      with ω ha hb hc
    have hprod_pt : ∏ i ∈ ({0, 1, 2} : Finset ℕ), X i ω = X 0 ω * X 1 ω * X 2 ω := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
        mul_assoc]
    rw [hprod_pt, hX0_eq, hX1_eq, hX2_eq]
    dsimp only [incKer]
    simp only [max_eq_left hp1, max_eq_left hp2, max_eq_left hq1, max_eq_left hq2]
    let da := L q.1 ω - L p.1 ω; let db := L q.2 ω - L q.1 ω; let dc := L p.2 ω - L q.2 ω
    have hsum : L p.2 ω - L p.1 ω = da + db + dc := by dsimp [da, db, dc]; ring
    have hpos_sum : 0 < da + db + dc := add_pos (add_pos ha hb) hc
    have hsqrt : Real.sqrt (da * dc) ≤ da + db + dc :=
      Real.sqrt_le_iff.mpr ⟨hpos_sum.le, by nlinarith⟩
    have hrpow_le : (da + db + dc) ^ (-r) ≤ da ^ (-(r / 2)) * dc ^ (-(r / 2)) :=
      (Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr (mul_pos ha hc)) hsqrt
        (neg_nonpos.mpr hr.le)).trans_eq <| by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_nonneg ha.le hc.le),
          show (1 / 2 : ℝ) * (-r) = -(r / 2) by ring, Real.mul_rpow ha.le hc.le]
    change ENNReal.ofReal (|L p.2 ω - L p.1 ω| ^ (-r)) * ENNReal.ofReal (|db| ^ (-r)) ≤
      ENNReal.ofReal (|da| ^ (-(r / 2))) * ENNReal.ofReal (|db| ^ (-r)) *
        ENNReal.ofReal (|dc| ^ (-(r / 2)))
    rw [hsum, abs_of_pos hpos_sum, abs_of_pos ha, abs_of_pos hb, abs_of_pos hc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos_sum.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg hb.le _))]
    exact ENNReal.ofReal_le_ofReal <|
      (mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hb.le _)).trans_eq (by ring)
  have hprod_eq :=
    lintegral_prod_eq_prod_lintegral_of_indepFun ({0, 1, 2} : Finset ℕ) X hX_ind hX_meas
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    ← mul_assoc] at hprod_eq
  have hX0 : ∫⁻ ω, X 0 ω ∂P = ENNReal.ofReal
      ((Real.Gamma (r / (2 * α)) / (α * Real.Gamma (r / 2))) * (q.1 - p.1) ^ (-(r / α) / 2)) := by
    rw [lintegral_congr hX0_eq]
    have htri := lintegral_incKer_upperTri h (half_pos hr) (p := (p.1, q.1))
      ⟨hp.1, h1, hq.2.1.trans hq.2.2⟩
    simpa [incKer, max_eq_left hp1, max_eq_left hq1,
      show (r / 2) / α = r / (2 * α) by ring, show -(r / 2) / α = -(r / α) / 2 by ring] using htri
  have hX1 : ∫⁻ ω, X 1 ω ∂P = ENNReal.ofReal
      ((Real.Gamma (r / α) / (α * Real.Gamma r)) * (q.2 - q.1) ^ (-(r / α))) := by
    rw [lintegral_congr hX1_eq]
    simpa [incKer, max_eq_left hq1, max_eq_left hq2, neg_div] using
      lintegral_incKer_upperTri h hr hq
  have hX2 : ∫⁻ ω, X 2 ω ∂P = ENNReal.ofReal
      ((Real.Gamma (r / (2 * α)) / (α * Real.Gamma (r / 2))) * (p.2 - q.2) ^ (-(r / α) / 2)) := by
    rw [lintegral_congr hX2_eq]
    have htri := lintegral_incKer_upperTri h (half_pos hr) (p := (q.2, p.2))
      ⟨hq.1.trans hq.2.1, h2, hp.2.2⟩
    simpa [incKer, max_eq_left hq2, max_eq_left hp2,
      show (r / 2) / α = r / (2 * α) by ring, show -(r / 2) / α = -(r / α) / 2 by ring] using htri
  have hm_half_nn : 0 ≤ Real.Gamma (r / (2 * α)) / (α * Real.Gamma (r / 2)) :=
    div_nonneg (Real.Gamma_pos_of_pos (div_pos hr (mul_pos zero_lt_two h.alpha_pos))).le
      (mul_nonneg h.alpha_pos.le (Real.Gamma_pos_of_pos (half_pos hr)).le)
  have hm1_nn : 0 ≤ Real.Gamma (r / α) / (α * Real.Gamma r) :=
    div_nonneg (Real.Gamma_pos_of_pos (div_pos hr h.alpha_pos)).le
      (mul_nonneg h.alpha_pos.le (Real.Gamma_pos_of_pos hr).le)
  calc ∫⁻ ω, incKer L r p ω * incKer L r q ω ∂P
    _ ≤ ∫⁻ ω, ∏ i ∈ ({0, 1, 2} : Finset ℕ), X i ω ∂P := lintegral_mono_ae hae_le
    _ = (∫⁻ ω, X 0 ω ∂P) * (∫⁻ ω, X 1 ω ∂P) * ∫⁻ ω, X 2 ω ∂P := hprod_eq
    _ = _ := by
      rw [hX0, hX1, hX2,
        ← ENNReal.ofReal_mul (mul_nonneg hm_half_nn (Real.rpow_nonneg (sub_pos.mpr h1).le _)),
        ← ENNReal.ofReal_mul (mul_nonneg
          (mul_nonneg hm_half_nn (Real.rpow_nonneg (sub_pos.mpr h1).le _))
          (mul_nonneg hm1_nn (Real.rpow_nonneg (sub_pos.mpr hq.2.1).le _)))]
      congr 1; ring

private lemma lintegral_incKer_sub_overlap_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} {α r : ℝ} (h : IsUnitAlphaStableSubordinator P L α) (hr : 0 < r)
    {p q : ℝ × ℝ} (hp : p ∈ upperTri) (hq : q ∈ upperTri)
    (h1 : p.1 < q.1) (h2 : q.1 < p.2) (h3 : p.2 < q.2) :
    (∫⁻ ω, incKer L r p ω * incKer L r q ω ∂P) -
        (∫⁻ ω, incKer L r p ω ∂P) * (∫⁻ ω, incKer L r q ω ∂P) ≤
      ENNReal.ofReal ((Real.Gamma (r / α) / (α * Real.Gamma r)) ^ 2 *
        (((q.1 - p.1 + (p.2 - q.1) / 2) ^ (-(r / α)) *
            (q.2 - p.2 + (p.2 - q.1) / 2) ^ (-(r / α))) -
          ((p.2 - p.1) ^ (-(r / α)) * (q.2 - q.1) ^ (-(r / α))))) := by
  let u : ℝ := (q.1 + p.2) / 2
  have hu_gt : p.1 < u := by dsimp [u]; linarith
  have hu_lt : u < q.2 := by dsimp [u]; linarith
  have hp1 : 0 ≤ p.1 := hp.1.le; have hp2 : 0 ≤ p.2 := (hp.1.trans hp.2.1).le
  have hq1 : 0 ≤ q.1 := hq.1.le; have hq2 : 0 ≤ q.2 := (hq.1.trans hq.2.1).le
  have hu0 : 0 ≤ u := hp1.trans hu_gt.le; have hu1 : u < 1 := hu_lt.trans hq.2.2
  have hae_le : ∀ᵐ ω ∂P, incKer L r p ω * incKer L r q ω ≤
      incKer L r (p.1, u) ω * incKer L r (u, q.2) ω := by
    filter_upwards [h.ae_pos_sub hp1 hu_gt, h.ae_pos_sub hu0 hu_lt] with ω ha hb
    dsimp only [incKer]
    simp only [max_eq_left hp1, max_eq_left hp2, max_eq_left hq1, max_eq_left hq2, max_eq_left hu0]
    have hmon1 : L u ω - L p.1 ω ≤ L p.2 ω - L p.1 ω :=
      sub_le_sub_right (h.monotoneOn ω hu0 hp2 (by dsimp [u]; linarith)) _
    have hmon2 : L q.2 ω - L u ω ≤ L q.2 ω - L q.1 ω :=
      sub_le_sub_left (h.monotoneOn ω hq1 hu0 (by dsimp [u]; linarith)) _
    rw [abs_of_pos (ha.trans_le hmon1), abs_of_pos (hb.trans_le hmon2),
      abs_of_pos ha, abs_of_pos hb]
    exact mul_le_mul'
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ha hmon1 (neg_nonpos.mpr hr.le)))
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hb hmon2 (neg_nonpos.mpr hr.le)))
  have hdisj := lintegral_incKer_mul_disjoint r h (p.1, u) (u, q.2)
    ⟨hp.1, hu_gt, hu1⟩ ⟨hp.1.trans hu_gt, hu_lt, hq.2.2⟩ le_rfl
  have hm1_nn : 0 ≤ Real.Gamma (r / α) / (α * Real.Gamma r) :=
    div_nonneg (Real.Gamma_pos_of_pos (div_pos hr h.alpha_pos)).le
      (mul_nonneg h.alpha_pos.le (Real.Gamma_pos_of_pos hr).le)
  have hG_le : ∫⁻ ω, incKer L r p ω * incKer L r q ω ∂P ≤
      ENNReal.ofReal ((Real.Gamma (r / α) / (α * Real.Gamma r)) ^ 2 *
        ((q.1 - p.1 + (p.2 - q.1) / 2) ^ (-(r / α)) *
          (q.2 - p.2 + (p.2 - q.1) / 2) ^ (-(r / α)))) := by
    refine (lintegral_mono_ae hae_le).trans ?_
    rw [hdisj, lintegral_incKer_upperTri h hr (p := (p.1, u)) ⟨hp.1, hu_gt, hu1⟩,
      lintegral_incKer_upperTri h hr (p := (u, q.2)) ⟨hp.1.trans hu_gt, hu_lt, hq.2.2⟩,
      ← ENNReal.ofReal_mul (mul_nonneg hm1_nn (Real.rpow_nonneg (sub_pos.mpr hu_gt).le _)),
      show u - p.1 = q.1 - p.1 + (p.2 - q.1) / 2 by dsimp [u]; ring,
      show q.2 - u = q.2 - p.2 + (p.2 - q.1) / 2 by dsimp [u]; ring, show -r / α = -(r / α) by ring]
    exact le_of_eq (by congr 1; ring)
  have hM_eq : (∫⁻ ω, incKer L r p ω ∂P) * (∫⁻ ω, incKer L r q ω ∂P) =
      ENNReal.ofReal ((Real.Gamma (r / α) / (α * Real.Gamma r)) ^ 2 *
        ((p.2 - p.1) ^ (-(r / α)) * (q.2 - q.1) ^ (-(r / α)))) := by
    rw [lintegral_incKer_upperTri h hr hp, lintegral_incKer_upperTri h hr hq,
      ← ENNReal.ofReal_mul (mul_nonneg hm1_nn (Real.rpow_nonneg (sub_pos.mpr hp.2.1).le _)),
      show -r / α = -(r / α) by ring]
    congr 1; ring
  rw [hM_eq]
  refine (tsub_le_tsub_right hG_le _).trans ?_
  rw [← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg _) (mul_nonneg
    (Real.rpow_nonneg (sub_pos.mpr hp.2.1).le _) (Real.rpow_nonneg (sub_pos.mpr hq.2.1).le _))),
    mul_sub]

private def regionNest : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {z | 0 < z.1.1 ∧ z.1.1 < z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 < z.1.2 ∧ z.1.2 < 1}

private def regionOvl : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {z | 0 < z.1.1 ∧ z.1.1 < z.2.1 ∧ z.2.1 < z.1.2 ∧ z.1.2 < z.2.2 ∧ z.2.2 < 1}

private lemma measurableSet_regionNest : MeasurableSet regionNest := by
  have hm : regionNest = {z | (0 : ℝ) < z.1.1} ∩ ({z | z.1.1 < z.2.1} ∩
      ({z | z.2.1 < z.2.2} ∩ ({z | z.2.2 < z.1.2} ∩ {z | z.1.2 < (1 : ℝ)}))) := by
    ext z; simp [regionNest]
  rw [hm]
  exact (measurableSet_lt measurable_const (by fun_prop)).inter <|
    (measurableSet_lt (by fun_prop) (by fun_prop)).inter <|
      (measurableSet_lt (by fun_prop) (by fun_prop)).inter <|
        (measurableSet_lt (by fun_prop) (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) measurable_const)

private lemma measurableSet_regionOvl : MeasurableSet regionOvl := by
  have hm : regionOvl = {z | (0 : ℝ) < z.1.1} ∩ ({z | z.1.1 < z.2.1} ∩
      ({z | z.2.1 < z.1.2} ∩ ({z | z.1.2 < z.2.2} ∩ {z | z.2.2 < (1 : ℝ)}))) := by
    ext z; simp [regionOvl]
  rw [hm]
  exact (measurableSet_lt measurable_const (by fun_prop)).inter <|
    (measurableSet_lt (by fun_prop) (by fun_prop)).inter <|
      (measurableSet_lt (by fun_prop) (by fun_prop)).inter <|
        (measurableSet_lt (by fun_prop) (by fun_prop)).inter
          (measurableSet_lt (by fun_prop) measurable_const)

private lemma setLIntegral_regionNest_kernel_le {β : ℝ} (hβ1 : β < 1) :
    ∫⁻ z in regionNest, ENNReal.ofReal
        ((z.2.1 - z.1.1) ^ (-β / 2) * (z.2.2 - z.2.1) ^ (-β) * (z.1.2 - z.2.2) ^ (-β / 2)) ≤
      ENNReal.ofReal ((1 / (1 - β / 2)) ^ 2 * (1 / (1 - β))) := by
  have hβ2 : β / 2 < 1 := by linarith
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    ((z.2.1 - z.1.1) ^ (-β / 2) * (z.2.2 - z.2.1) ^ (-β) * (z.1.2 - z.2.2) ^ (-β / 2))
  have hfm : Measurable f := by fun_prop
  rw [← lintegral_indicator measurableSet_regionNest,
    lintegral_four_swap_nest (hfm.indicator measurableSet_regionNest)]
  let K (d1 d2 d3 : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (d1 ^ (-(β / 2))) * ENNReal.ofReal (d2 ^ (-β)) * ENNReal.ofReal (d3 ^ (-(β / 2)))
  refine (lintegral_ordered_four_le K (fun s1 t1 t2 s2 hn ↦ Set.indicator_of_notMem hn _)
    (fun s1 t1 t2 s2 hm ↦ ?_)).trans_eq ?_
  · rw [Set.indicator_of_mem hm]; dsimp only [f, K]
    rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hm.2.1).le _)
        (Real.rpow_nonneg (sub_pos.mpr hm.2.2.1).le _)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (sub_pos.mpr hm.2.1).le _), neg_div]
  · have hd3 (d1 d2 : ℝ) : ∫⁻ d3 in Ioo (0 : ℝ) 1, K d1 d2 d3 =
        (ENNReal.ofReal (d1 ^ (-(β / 2))) * ENNReal.ofReal (d2 ^ (-β))) *
          ENNReal.ofReal (1 / (1 - β / 2)) := by
      dsimp only [K]; rw [lintegral_const_mul _ (by fun_prop), setLIntegral_Ioo_rpow_neg hβ2]
    simp_rw [hd3]
    have hd2 (d1 : ℝ) : ∫⁻ d2 in Ioo (0 : ℝ) 1,
        (ENNReal.ofReal (d1 ^ (-(β / 2))) * ENNReal.ofReal (d2 ^ (-β))) *
          ENNReal.ofReal (1 / (1 - β / 2)) =
        ENNReal.ofReal (d1 ^ (-(β / 2))) *
          (ENNReal.ofReal (1 / (1 - β)) * ENNReal.ofReal (1 / (1 - β / 2))) := by
      rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
        setLIntegral_Ioo_rpow_neg hβ1, mul_assoc]
    simp_rw [hd2]
    rw [lintegral_mul_const _ (by fun_prop), setLIntegral_Ioo_rpow_neg hβ2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

private lemma setLIntegral_regionOvl_kernel_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫⁻ z in regionOvl, ENNReal.ofReal
        (((z.2.1 - z.1.1 + (z.1.2 - z.2.1) / 2) ^ (-β) *
            (z.2.2 - z.1.2 + (z.1.2 - z.2.1) / 2) ^ (-β)) -
          ((z.1.2 - z.1.1) ^ (-β) * (z.2.2 - z.2.1) ^ (-β))) ≤
      ENNReal.ofReal (2 / (1 - β)) := by
  let g3 (h1 h h2 : ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (h1 ^ (-β)) * ENNReal.ofReal ((h2 + h / 2) ^ (-β) - (h2 + h) ^ (-β)) +
      ENNReal.ofReal (h2 ^ (-β)) * ENNReal.ofReal ((h1 + h / 2) ^ (-β) - (h1 + h) ^ (-β))
  let f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal
    (((z.2.1 - z.1.1 + (z.1.2 - z.2.1) / 2) ^ (-β) *
        (z.2.2 - z.1.2 + (z.1.2 - z.2.1) / 2) ^ (-β)) -
      ((z.1.2 - z.1.1) ^ (-β) * (z.2.2 - z.2.1) ^ (-β)))
  have hfm : Measurable f := by fun_prop
  rw [← lintegral_indicator measurableSet_regionOvl,
    lintegral_four_swap_ovl (hfm.indicator measurableSet_regionOvl)]
  refine (lintegral_ordered_four_le g3 (fun s1 t1 s2 t2 hn ↦ Set.indicator_of_notMem hn _)
    (fun s1 t1 s2 t2 hm ↦ ?_)).trans ?_
  · rw [Set.indicator_of_mem hm]; dsimp only [f, g3]
    let h1 := t1 - s1; let h := s2 - t1; let h2 := t2 - s2
    have hh1 : 0 < h1 := sub_pos.mpr hm.2.1
    have hh : 0 < h := sub_pos.mpr hm.2.2.1
    have hh2 : 0 < h2 := sub_pos.mpr hm.2.2.2.1
    have ha1_le : (h1 + h / 2) ^ (-β) ≤ h1 ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hh1 (by linarith) (neg_nonpos.mpr hβ0.le)
    have hb2_le : (h2 + h) ^ (-β) ≤ h2 ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hh2 (by linarith) (neg_nonpos.mpr hβ0.le)
    have hsub1_nn : 0 ≤ (h2 + h / 2) ^ (-β) - (h2 + h) ^ (-β) := sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hβ0.le))
    have hsub2_nn : 0 ≤ (h1 + h / 2) ^ (-β) - (h1 + h) ^ (-β) := sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr hβ0.le))
    rw [show s2 - s1 = h1 + h by dsimp [h1, h]; ring, show t2 - t1 = h2 + h by dsimp [h2, h]; ring]
    have hreal : (h1 + h / 2) ^ (-β) * (h2 + h / 2) ^ (-β) -
        (h1 + h) ^ (-β) * (h2 + h) ^ (-β) ≤
        h1 ^ (-β) * ((h2 + h / 2) ^ (-β) - (h2 + h) ^ (-β)) +
          h2 ^ (-β) * ((h1 + h / 2) ^ (-β) - (h1 + h) ^ (-β)) := by
      calc (h1 + h / 2) ^ (-β) * (h2 + h / 2) ^ (-β) - (h1 + h) ^ (-β) * (h2 + h) ^ (-β)
        _ = (h1 + h / 2) ^ (-β) * ((h2 + h / 2) ^ (-β) - (h2 + h) ^ (-β)) +
              (h2 + h) ^ (-β) * ((h1 + h / 2) ^ (-β) - (h1 + h) ^ (-β)) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right ha1_le hsub1_nn)
              (mul_le_mul_of_nonneg_right hb2_le hsub2_nn)
    exact (ENNReal.ofReal_le_ofReal hreal).trans_eq (by
      rw [ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hh1.le _) hsub1_nn)
          (mul_nonneg (Real.rpow_nonneg hh2.le _) hsub2_nn),
        ENNReal.ofReal_mul (Real.rpow_nonneg hh1.le _),
        ENNReal.ofReal_mul (Real.rpow_nonneg hh2.le _)])
  · have hh2_le (h1 h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) :
        ∫⁻ h2 in Ioo (0 : ℝ) 1, g3 h1 h h2 ≤
          ENNReal.ofReal (h1 ^ (-β)) + ENNReal.ofReal (1 / (1 - β)) *
            ENNReal.ofReal ((h1 + h / 2) ^ (-β) - (h1 + h) ^ (-β)) := by
      dsimp only [g3]
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
        lintegral_mul_const _ (by fun_prop), setLIntegral_Ioo_rpow_neg hβ1]
      refine add_le_add ?_ le_rfl
      have hle := setLIntegral_Ioo_rpow_half_sub_le hβ0 hβ1 hh.1 hh.2
      exact (mul_le_mul_right hle _).trans_eq (by simp)
    have hswap : ∫⁻ h1 in Ioo (0 : ℝ) 1, ∫⁻ h in Ioo (0 : ℝ) 1, ∫⁻ h2 in Ioo (0 : ℝ) 1,
        g3 h1 h h2 ≤ ∫⁻ h in Ioo (0 : ℝ) 1, ∫⁻ h1 in Ioo (0 : ℝ) 1,
          (ENNReal.ofReal (h1 ^ (-β)) + ENNReal.ofReal (1 / (1 - β)) *
            ENNReal.ofReal ((h1 + h / 2) ^ (-β) - (h1 + h) ^ (-β))) :=
      (setLIntegral_mono' measurableSet_Ioo fun h1 _ ↦
        setLIntegral_mono' measurableSet_Ioo fun h hh ↦ hh2_le h1 h hh).trans_eq
        (lintegral_lintegral_swap (by fun_prop))
    refine hswap.trans ?_
    have hh_inner (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) :
        ∫⁻ h1 in Ioo (0 : ℝ) 1, (ENNReal.ofReal (h1 ^ (-β)) + ENNReal.ofReal (1 / (1 - β)) *
            ENNReal.ofReal ((h1 + h / 2) ^ (-β) - (h1 + h) ^ (-β))) ≤
          ENNReal.ofReal (2 / (1 - β)) := by
      rw [lintegral_add_left (by fun_prop), setLIntegral_Ioo_rpow_neg hβ1,
        lintegral_const_mul _ (by fun_prop)]
      have hle := setLIntegral_Ioo_rpow_half_sub_le hβ0 hβ1 hh.1 hh.2
      calc ENNReal.ofReal (1 / (1 - β)) + ENNReal.ofReal (1 / (1 - β)) *
            ∫⁻ a in Ioo (0 : ℝ) 1, ENNReal.ofReal ((a + h / 2) ^ (-β) - (a + h) ^ (-β))
        _ ≤ ENNReal.ofReal (1 / (1 - β)) + ENNReal.ofReal (1 / (1 - β)) * ENNReal.ofReal 1 :=
            add_le_add le_rfl (mul_le_mul_right hle _)
        _ = ENNReal.ofReal (2 / (1 - β)) := by
            rw [ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_add
              (div_nonneg zero_le_one (sub_pos.mpr hβ1).le)
              (div_nonneg zero_le_one (sub_pos.mpr hβ1).le)]
            congr 1; ring
    exact (setLIntegral_mono' measurableSet_Ioo hh_inner).trans_eq (by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one])

private lemma setLIntegral_lintegral_swap_upper {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} [SFinite P] {μ : Measure E} [SFinite μ] {S : Set E}
    {c : ℝ≥0∞} {f : Ω → E → ℝ≥0∞} (hf : Measurable (uncurry f)) :
    (∫⁻ ω, c * ∫⁻ z in S, f ω z ∂μ ∂P) = c * ∫⁻ z in S, ∫⁻ ω, f ω z ∂P ∂μ := by
  have h1 : ∀ ω, c * ∫⁻ z in S, f ω z ∂μ = ∫⁻ z in S, c * f ω z ∂μ := fun ω ↦
    (lintegral_const_mul _ (hf.comp (measurable_const.prodMk measurable_id))).symm
  have h2 : ∀ z, ∫⁻ ω, c * f ω z ∂P = c * ∫⁻ ω, f ω z ∂P := fun z ↦
    lintegral_const_mul _ (hf.comp (measurable_id.prodMk measurable_const))
  have hm_int : Measurable (fun z : E ↦ ∫⁻ ω, f ω z ∂P) := hf.lintegral_prod_left'
  rw [lintegral_congr h1, lintegral_lintegral_swap (measurable_const.mul hf).aemeasurable,
    lintegral_congr h2, lintegral_const_mul _ hm_int]

private lemma integral_sub_one_sq_randomVarianceZ_le_lower_G_M {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α d : ℝ} (h : IsUnitAlphaStableSubordinator P L α)
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    ∫⁻ ω, ENNReal.ofReal ((subordinatorDoubleIntegral L d ω) ^ 2) ∂P =
        4 * ∫⁻ z in upperTri ×ˢ upperTri,
          ∫⁻ ω, incKer L (1 - 2 * d) z.1 ω * incKer L (1 - 2 * d) z.2 ω ∂P ∧
      ENNReal.ofReal ((∫ ω, subordinatorDoubleIntegral L d ω ∂P) ^ 2) =
        4 * ∫⁻ z in upperTri ×ˢ upperTri,
          (∫⁻ ω, incKer L (1 - 2 * d) z.1 ω ∂P) * ∫⁻ ω, incKer L (1 - 2 * d) z.2 ω ∂P := by
  have hP := h.isProbabilityMeasure
  have hr : 0 < 1 - 2 * d := by linarith
  have hIm : Measurable fun p : ℝ × ℝ ↦ ∫⁻ ω, incKer L (1 - 2 * d) p ω ∂P :=
    (measurable_incKer_uncurry h (1 - 2 * d)).lintegral_prod_right'
  have hdbl_ae : ∀ᵐ ω ∂P, ENNReal.ofReal (subordinatorDoubleIntegral L d ω) =
      2 * ∫⁻ p in upperTri, incKer L (1 - 2 * d) p ω := by
    filter_upwards [h.ae_integrableOn_subordinatorDoubleIntegral hd1 hrα] with ω hω
    rw [subordinatorDoubleIntegral_def, ofReal_integral_eq_lintegral_ofReal hω
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    have heq_S : ∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ENNReal.ofReal (|L p.1 ω - L p.2 ω| ^ (2 * d - 1)) =
        ∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, incKer L (1 - 2 * d) p ω :=
      setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ by
        dsimp only [incKer]
        rw [max_eq_left hp.1.1, max_eq_left hp.2.1, abs_sub_comm,
          show -(1 - 2 * d) = 2 * d - 1 by ring]
    rw [heq_S, setLIntegral_unitSquare_eq_two_mul_upperTri
      (measurable_incKer_left h (1 - 2 * d) ω)
      (fun p ↦ by dsimp [incKer, Prod.swap]; rw [abs_sub_comm])]
  have hm_prod_ω : Measurable
      (uncurry fun (ω : Ω) (z : (ℝ × ℝ) × (ℝ × ℝ)) ↦
        incKer L (1 - 2 * d) z.1 ω * incKer L (1 - 2 * d) z.2 ω) :=
    ((measurable_incKer_uncurry h (1 - 2 * d)).comp
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul
      ((measurable_incKer_uncurry h (1 - 2 * d)).comp
        ((measurable_snd.comp measurable_snd).prodMk measurable_fst))
  refine ⟨?_, ?_⟩
  · have hsq_ae : ∀ᵐ ω ∂P, ENNReal.ofReal ((subordinatorDoubleIntegral L d ω) ^ 2) =
        4 * ∫⁻ z in upperTri ×ˢ upperTri,
          incKer L (1 - 2 * d) z.1 ω * incKer L (1 - 2 * d) z.2 ω := by
      filter_upwards [hdbl_ae] with ω hω
      rw [ENNReal.ofReal_pow (subordinatorDoubleIntegral_nonneg _ _ _) 2, hω, mul_pow,
        show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num,
        setLIntegral_upperTri_sq (measurable_incKer_left h (1 - 2 * d) ω)]
    rw [lintegral_congr_ae hsq_ae]
    exact setLIntegral_lintegral_swap_upper hm_prod_ω
  · have hint_dbl : Integrable (subordinatorDoubleIntegral L d) P := by
      have hc_ne : nvmNormConst α (1 - 2 * d) ≠ 0 := (nvmNormConst_pos hr hrα).ne'
      refine ((h.integrable_randomVarianceZ hd1 hrα).const_mul
        (nvmNormConst α (1 - 2 * d))⁻¹).congr (ae_of_all _ fun ω ↦ ?_)
      change (nvmNormConst α (1 - 2 * d))⁻¹ * randomVarianceZ L α d ω =
        subordinatorDoubleIntegral L d ω
      rw [randomVarianceZ_def, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul]
    have hm_inc_sw : Measurable (uncurry fun (ω : Ω) (p : ℝ × ℝ) ↦
        incKer L (1 - 2 * d) p ω) := by
      have heq : (uncurry fun (ω : Ω) (p : ℝ × ℝ) ↦ incKer L (1 - 2 * d) p ω) =
          uncurry (incKer L (1 - 2 * d)) ∘ Prod.swap := rfl
      rw [heq]
      exact (measurable_incKer_uncurry h (1 - 2 * d)).comp measurable_swap
    have h1 : ENNReal.ofReal (∫ ω, subordinatorDoubleIntegral L d ω ∂P) =
        2 * ∫⁻ p in upperTri, ∫⁻ ω, incKer L (1 - 2 * d) p ω ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_dbl
          (ae_of_all _ fun _ ↦ subordinatorDoubleIntegral_nonneg _ _ _),
        lintegral_congr_ae hdbl_ae]
      exact setLIntegral_lintegral_swap_upper hm_inc_sw
    rw [ENNReal.ofReal_pow (integral_nonneg fun _ ↦ subordinatorDoubleIntegral_nonneg _ _ _) 2,
      h1, mul_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num, setLIntegral_upperTri_sq hIm]

private lemma integral_sub_one_sq_randomVarianceZ_le_H {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α d : ℝ} (h : IsUnitAlphaStableSubordinator P L α)
    (hrα : 1 - 2 * d < α) (hr : 0 < 1 - 2 * d) :
    let r : ℝ := 1 - 2 * d; let β : ℝ := r / α
    let G (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ := ∫⁻ ω, incKer L r z.1 ω * incKer L r z.2 ω ∂P
    let M (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ := (∫⁻ ω, incKer L r z.1 ω ∂P) * ∫⁻ ω, incKer L r z.2 ω ∂P
    let cNest : ℝ := (Real.Gamma (r / (2 * α)) / (α * Real.Gamma (r / 2))) ^ 2 *
      (Real.Gamma (r / α) / (α * Real.Gamma r))
    let cOvl : ℝ := (Real.Gamma (r / α) / (α * Real.Gamma r)) ^ 2
    4 * ∫⁻ z in upperTri ×ˢ upperTri, (G z - M z) ≤
      ENNReal.ofReal (8 * (cNest * ((1 / (1 - β / 2)) ^ 2 * (1 / (1 - β))) +
        cOvl * (2 / (1 - β)))) := by
  have hP := h.isProbabilityMeasure
  let r : ℝ := 1 - 2 * d; let β : ℝ := r / α
  have hβ0 : 0 < β := div_pos hr h.alpha_pos
  have hβ1 : β < 1 := (div_lt_one h.alpha_pos).mpr hrα
  let G (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ := ∫⁻ ω, incKer L r z.1 ω * incKer L r z.2 ω ∂P
  let M (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ := (∫⁻ ω, incKer L r z.1 ω ∂P) * ∫⁻ ω, incKer L r z.2 ω ∂P
  let H (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ := G z - M z
  have hIm : Measurable fun p : ℝ × ℝ ↦ ∫⁻ ω, incKer L r p ω ∂P :=
    (measurable_incKer_uncurry h r).lintegral_prod_right'
  have hGm : Measurable G := Measurable.lintegral_prod_right'
    (((measurable_incKer_uncurry h r).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((measurable_incKer_uncurry h r).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hHm : Measurable H := hGm.sub ((hIm.comp measurable_fst).mul (hIm.comp measurable_snd))
  have hH_sym (z : (ℝ × ℝ) × (ℝ × ℝ)) : H z.swap = H z := by
    dsimp only [H, G, M, Prod.swap]
    rw [show (fun ω ↦ incKer L r z.2 ω * incKer L r z.1 ω) =
      fun ω ↦ incKer L r z.1 ω * incKer L r z.2 ω by ext ω; exact mul_comm _ _, mul_comm]
  have hswap_eq (R : Set ((ℝ × ℝ) × (ℝ × ℝ))) (hRm : MeasurableSet R) :
      ∫⁻ z in Prod.swap ⁻¹' R, H z = ∫⁻ z in R, H z := by
    have hm_sw : MeasurableSet (Prod.swap ⁻¹' R) := hRm.preimage measurable_swap
    rw [← lintegral_indicator hm_sw, Measure.volume_eq_prod,
      ← (Measure.measurePreserving_swap (μ := volume) (ν := volume)).lintegral_comp
        (hHm.indicator hm_sw),
      ← Measure.volume_eq_prod, ← lintegral_indicator hRm]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ R <;> simp [Set.indicator, hz, hH_sym z]
  have hH_split : ∫⁻ z in upperTri ×ˢ upperTri, H z ≤
      2 * (∫⁻ z in regionNest, H z) + 2 * ∫⁻ z in regionOvl, H z := by
    have hcover : ∀ᵐ z ∂volume, (upperTri ×ˢ upperTri).indicator H z ≤
          (regionNest ∪ Prod.swap ⁻¹' regionNest ∪
            (regionOvl ∪ Prod.swap ⁻¹' regionOvl)).indicator H z := by
      filter_upwards [compl_mem_ae_iff.mpr volume_eq_coord_zero] with z hz_neq
      by_cases hz : z ∈ upperTri ×ˢ upperTri
      · rw [Set.indicator_of_mem hz]
        rcases le_or_gt z.1.2 z.2.1 with hdisj1 | hgt1
        · have heq := lintegral_incKer_mul_disjoint r h z.1 z.2 hz.1 hz.2 hdisj1
          have h0 : H z = 0 := by dsimp [H, G, M]; rw [heq, tsub_self]
          rw [h0]; exact bot_le
        · rcases le_or_gt z.2.2 z.1.1 with hdisj2 | hgt2
          · have heq := lintegral_incKer_mul_disjoint r h z.2 z.1 hz.2 hz.1 hdisj2
            have h0 : H z = 0 := by
              rw [← hH_sym z]; dsimp [H, G, M, Prod.swap]; rw [heq, tsub_self]
            rw [h0]; exact bot_le
          · have hmem : z ∈ regionNest ∪ Prod.swap ⁻¹' regionNest ∪
                (regionOvl ∪ Prod.swap ⁻¹' regionOvl) := by
              rcases lt_or_gt_of_ne (fun he ↦ hz_neq (Or.inl he)) with hlt1 | hgt1'
              · rcases lt_or_gt_of_ne (fun he ↦ hz_neq (Or.inr he)) with hlt2 | hgt2'
                · exact Or.inr (Or.inl ⟨hz.1.1, hlt1, hgt1, hlt2, hz.2.2.2⟩)
                · exact Or.inl (Or.inl ⟨hz.1.1, hlt1, hz.2.2.1, hgt2', hz.1.2.2⟩)
              · rcases lt_or_gt_of_ne (fun he ↦ hz_neq (Or.inr he)) with hlt2 | hgt2'
                · exact Or.inl (Or.inr ⟨hz.2.1, hgt1', hz.1.2.1, hlt2, hz.2.2.2⟩)
                · exact Or.inr (Or.inr ⟨hz.2.1, hgt1', hgt2, hgt2', hz.1.2.2⟩)
            rw [Set.indicator_of_mem hmem]
      · simp [hz]
    have h1 : ∫⁻ z in upperTri ×ˢ upperTri, H z ≤
        ∫⁻ z in regionNest ∪ Prod.swap ⁻¹' regionNest ∪
          (regionOvl ∪ Prod.swap ⁻¹' regionOvl), H z := by
      rw [← lintegral_indicator (measurableSet_upperTri.prod measurableSet_upperTri),
        ← lintegral_indicator (((measurableSet_regionNest.union
          (measurableSet_regionNest.preimage measurable_swap)).union
          (measurableSet_regionOvl.union (measurableSet_regionOvl.preimage measurable_swap))))]
      exact lintegral_mono_ae hcover
    exact h1.trans <| (lintegral_union_le _ _ _).trans <|
      (add_le_add (lintegral_union_le _ _ _) (lintegral_union_le _ _ _)).trans_eq <| by
        rw [hswap_eq regionNest measurableSet_regionNest,
          hswap_eq regionOvl measurableSet_regionOvl, two_mul, two_mul]
  let cNest : ℝ := (Real.Gamma (r / (2 * α)) / (α * Real.Gamma (r / 2))) ^ 2 *
    (Real.Gamma (r / α) / (α * Real.Gamma r))
  have hcNest_nn : 0 ≤ cNest := mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.Gamma_pos_of_pos hβ0).le
      (mul_nonneg h.alpha_pos.le (Real.Gamma_pos_of_pos hr).le))
  let cOvl : ℝ := (Real.Gamma (r / α) / (α * Real.Gamma r)) ^ 2
  have hcOvl_nn : 0 ≤ cOvl := sq_nonneg _
  have hNest_le : ∫⁻ z in regionNest, H z ≤
      ENNReal.ofReal (cNest * ((1 / (1 - β / 2)) ^ 2 * (1 / (1 - β)))) := by
    have hpt : ∀ z ∈ regionNest, H z ≤ ENNReal.ofReal cNest * ENNReal.ofReal
        ((z.2.1 - z.1.1) ^ (-β / 2) * (z.2.2 - z.2.1) ^ (-β) * (z.1.2 - z.2.2) ^ (-β / 2)) := by
      intro z hz
      have hp : z.1 ∈ upperTri := ⟨hz.1, hz.2.1.trans (hz.2.2.1.trans hz.2.2.2.1), hz.2.2.2.2⟩
      have hq : z.2 ∈ upperTri := ⟨hz.1.trans hz.2.1, hz.2.2.1, hz.2.2.2.1.trans hz.2.2.2.2⟩
      exact (tsub_le_self.trans (lintegral_incKer_mul_nested_le h hr hp hq hz.2.1 hz.2.2.2.1)
        ).trans_eq (ENNReal.ofReal_mul hcNest_nn)
    refine (setLIntegral_mono' measurableSet_regionNest hpt).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    exact (mul_le_mul_right (setLIntegral_regionNest_kernel_le hβ1) _).trans_eq
      (ENNReal.ofReal_mul hcNest_nn).symm
  have hOvl_le : ∫⁻ z in regionOvl, H z ≤ ENNReal.ofReal (cOvl * (2 / (1 - β))) := by
    have hpt : ∀ z ∈ regionOvl, H z ≤ ENNReal.ofReal cOvl * ENNReal.ofReal
        (((z.2.1 - z.1.1 + (z.1.2 - z.2.1) / 2) ^ (-β) *
            (z.2.2 - z.1.2 + (z.1.2 - z.2.1) / 2) ^ (-β)) -
          ((z.1.2 - z.1.1) ^ (-β) * (z.2.2 - z.2.1) ^ (-β))) := by
      intro z hz
      have hp : z.1 ∈ upperTri := ⟨hz.1, hz.2.1.trans hz.2.2.1, hz.2.2.2.1.trans hz.2.2.2.2⟩
      have hq : z.2 ∈ upperTri := ⟨hz.1.trans hz.2.1, hz.2.2.1.trans hz.2.2.2.1, hz.2.2.2.2⟩
      exact (lintegral_incKer_sub_overlap_le h hr hp hq hz.2.1 hz.2.2.1 hz.2.2.2.1).trans_eq
        (ENNReal.ofReal_mul hcOvl_nn)
    refine (setLIntegral_mono' measurableSet_regionOvl hpt).trans ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    exact (mul_le_mul_right (setLIntegral_regionOvl_kernel_le hβ0 hβ1) _).trans_eq
      (ENNReal.ofReal_mul hcOvl_nn).symm
  let B_nest : ℝ := cNest * ((1 / (1 - β / 2)) ^ 2 * (1 / (1 - β)))
  let B_ovl : ℝ := cOvl * (2 / (1 - β))
  have hBn_nn : 0 ≤ B_nest := mul_nonneg hcNest_nn
    (mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (sub_pos.mpr hβ1).le))
  have hBo_nn : 0 ≤ B_ovl := mul_nonneg hcOvl_nn (div_nonneg zero_le_two (sub_pos.mpr hβ1).le)
  have hcomb :=
    hH_split.trans (add_le_add (mul_le_mul_right hNest_le 2) (mul_le_mul_right hOvl_le 2))
  refine (mul_le_mul_right hcomb 4).trans_eq ?_
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [h2, h4, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_add (mul_nonneg zero_le_two hBn_nn) (mul_nonneg zero_le_two hBo_nn),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma integral_sub_one_sq_randomVarianceZ_le_lower {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α d : ℝ} (h : IsUnitAlphaStableSubordinator P L α)
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    ∫ ω, (randomVarianceZ L α d ω - 1) ^ 2 ∂P ≤
      8 * nvmNormConst α (1 - 2 * d) ^ 2 *
        (((Real.Gamma ((1 - 2 * d) / (2 * α)) / (α * Real.Gamma ((1 - 2 * d) / 2))) ^ 2 *
            (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d)))) *
          ((1 / (1 - (1 - 2 * d) / (2 * α))) ^ 2 * (1 / (1 - (1 - 2 * d) / α))) +
          (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) ^ 2 *
            (2 / (1 - (1 - 2 * d) / α))) := by
  have hP := h.isProbabilityMeasure
  let r : ℝ := 1 - 2 * d; have hr : 0 < r := by linarith
  let β : ℝ := r / α; have hβ0 : 0 < β := div_pos hr h.alpha_pos
  have hβ1 : β < 1 := (div_lt_one h.alpha_pos).mpr hrα
  let G (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ := ∫⁻ ω, incKer L r z.1 ω * incKer L r z.2 ω ∂P
  let M (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ≥0∞ := (∫⁻ ω, incKer L r z.1 ω ∂P) * ∫⁻ ω, incKer L r z.2 ω ∂P
  have hIm : Measurable fun p : ℝ × ℝ ↦ ∫⁻ ω, incKer L r p ω ∂P :=
    (measurable_incKer_uncurry h r).lintegral_prod_right'
  have hMm : Measurable M := (hIm.comp measurable_fst).mul (hIm.comp measurable_snd)
  obtain ⟨hG_int, hM_int⟩ := integral_sub_one_sq_randomVarianceZ_le_lower_G_M h hd1 hrα
  have hH_le := integral_sub_one_sq_randomVarianceZ_le_H h hrα hr
  have hGM_le : ∫⁻ z in upperTri ×ˢ upperTri, G z ≤
      (∫⁻ z in upperTri ×ˢ upperTri, M z) + ∫⁻ z in upperTri ×ˢ upperTri, (G z - M z) := by
    rw [← lintegral_add_left hMm]
    refine lintegral_mono fun z ↦ ?_
    rcases le_total (M z) (G z) with hle | hle
    · rw [add_comm, tsub_add_cancel_of_le hle]
    · exact hle.trans le_self_add
  let cNest : ℝ := (Real.Gamma (r / (2 * α)) / (α * Real.Gamma (r / 2))) ^ 2 *
    (Real.Gamma (r / α) / (α * Real.Gamma r))
  have hcNest_nn : 0 ≤ cNest := mul_nonneg (sq_nonneg _)
    (div_nonneg (Real.Gamma_pos_of_pos hβ0).le
      (mul_nonneg h.alpha_pos.le (Real.Gamma_pos_of_pos hr).le))
  let cOvl : ℝ := (Real.Gamma (r / α) / (α * Real.Gamma r)) ^ 2
  let B_nest : ℝ := cNest * ((1 / (1 - β / 2)) ^ 2 * (1 / (1 - β)))
  let B_ovl : ℝ := cOvl * (2 / (1 - β))
  have hBn_nn : 0 ≤ B_nest := mul_nonneg hcNest_nn
    (mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (sub_pos.mpr hβ1).le))
  have hBo_nn : 0 ≤ B_ovl := mul_nonneg (sq_nonneg _) (div_nonneg zero_le_two (sub_pos.mpr hβ1).le)
  have hZ2_ofReal : ENNReal.ofReal (∫ ω, (randomVarianceZ L α d ω) ^ 2 ∂P) ≤
      ENNReal.ofReal (1 + 8 * nvmNormConst α r ^ 2 * (B_nest + B_ovl)) := by
    have hZ2_eq : ENNReal.ofReal (∫ ω, (randomVarianceZ L α d ω) ^ 2 ∂P) =
        ENNReal.ofReal (nvmNormConst α r ^ 2) * (4 * ∫⁻ z in upperTri ×ˢ upperTri, G z) := by
      rw [ofReal_integral_eq_lintegral_ofReal (h.integrable_pow_randomVarianceZ hd1 hrα 2)
        (ae_of_all _ fun ω ↦ sq_nonneg _)]
      have hcongr (ω : Ω) : ENNReal.ofReal ((randomVarianceZ L α d ω) ^ 2) =
          ENNReal.ofReal (nvmNormConst α r ^ 2) *
            ENNReal.ofReal ((subordinatorDoubleIntegral L d ω) ^ 2) := by
        rw [randomVarianceZ_def]
        change ENNReal.ofReal ((nvmNormConst α r * subordinatorDoubleIntegral L d ω) ^ 2) =
          ENNReal.ofReal (nvmNormConst α r ^ 2) *
            ENNReal.ofReal ((subordinatorDoubleIntegral L d ω) ^ 2)
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      have hm_dbl : Measurable fun ω ↦ ENNReal.ofReal (subordinatorDoubleIntegral L d ω ^ 2) :=
        ENNReal.measurable_ofReal.comp ((h.measurable_subordinatorDoubleIntegral d).pow_const 2)
      rw [lintegral_congr hcongr]
      have hconst_mul :
          ∫⁻ ω, ENNReal.ofReal (nvmNormConst α r ^ 2) *
              ENNReal.ofReal (subordinatorDoubleIntegral L d ω ^ 2) ∂P =
            ENNReal.ofReal (nvmNormConst α r ^ 2) *
              ∫⁻ ω, ENNReal.ofReal (subordinatorDoubleIntegral L d ω ^ 2) ∂P :=
        lintegral_const_mul _ hm_dbl
      rw [hconst_mul, hG_int]
    have h1_eq : ENNReal.ofReal (nvmNormConst α r ^ 2) *
        (4 * ∫⁻ z in upperTri ×ˢ upperTri, M z) = ENNReal.ofReal 1 := by
      have hmean_eq : ∫ ω, nvmNormConst α r * subordinatorDoubleIntegral L d ω ∂P =
          ∫ ω, randomVarianceZ L α d ω ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ (randomVarianceZ_def L α d ω).symm)
      rw [← hM_int, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, ← integral_const_mul,
        hmean_eq, h.integral_randomVarianceZ hd1 hrα, one_pow]
    rw [hZ2_eq]
    calc ENNReal.ofReal (nvmNormConst α r ^ 2) * (4 * ∫⁻ z in upperTri ×ˢ upperTri, G z)
      _ ≤ ENNReal.ofReal (nvmNormConst α r ^ 2) *
          (4 * ((∫⁻ z in upperTri ×ˢ upperTri, M z) +
            ∫⁻ z in upperTri ×ˢ upperTri, (G z - M z))) :=
          mul_le_mul_right (mul_le_mul_right hGM_le 4) _
      _ = ENNReal.ofReal 1 + ENNReal.ofReal (nvmNormConst α r ^ 2) *
          (4 * ∫⁻ z in upperTri ×ˢ upperTri, (G z - M z)) := by rw [mul_add, mul_add, h1_eq]
      _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (nvmNormConst α r ^ 2) *
          ENNReal.ofReal (8 * (B_nest + B_ovl)) := add_le_add le_rfl (mul_le_mul_right hH_le _)
      _ = ENNReal.ofReal (1 + 8 * nvmNormConst α r ^ 2 * (B_nest + B_ovl)) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add zero_le_one
            (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (add_nonneg hBn_nn hBo_nn)))]
          congr 1; ring
  have hZ2_real : ∫ ω, (randomVarianceZ L α d ω) ^ 2 ∂P ≤
      1 + 8 * nvmNormConst α r ^ 2 * (B_nest + B_ovl) :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_nonneg hBn_nn hBo_nn)))).mp
      hZ2_ofReal
  rw [integral_sub_one_sq_randomVarianceZ h hd1 hrα]
  have hgoal_eq : 8 * nvmNormConst α r ^ 2 * (B_nest + B_ovl) =
      8 * nvmNormConst α (1 - 2 * d) ^ 2 *
        (((Real.Gamma ((1 - 2 * d) / (2 * α)) / (α * Real.Gamma ((1 - 2 * d) / 2))) ^ 2 *
            (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d)))) *
          ((1 / (1 - (1 - 2 * d) / (2 * α))) ^ 2 * (1 / (1 - (1 - 2 * d) / α))) +
          (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) ^ 2 *
            (2 / (1 - (1 - 2 * d) / α))) := by
    dsimp only [B_nest, B_ovl, cNest, cOvl, β, r]
    rw [show (1 - 2 * d) / α / 2 = (1 - 2 * d) / (2 * α) by ring]
  linarith

/-- **Lower-boundary L² convergence (`α ↓ 1 - 2 * d`)**: as `α → 1 - 2 * d` from above, the
centered second moment `∫ ω, (Z(α, d) ω - 1)^2 ∂(P α)` tends to `0` uniformly over any family of
unit-Laplace `α`-stable subordinators. -/
theorem tendsto_integral_sub_one_sq_randomVarianceZ_nhdsWithin_Ioi {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1 / 2)
    {Ω : ℝ → Type*} [∀ α, MeasurableSpace (Ω α)] (P : ∀ α, Measure (Ω α))
    (L : ∀ α, ℝ → Ω α → ℝ)
    (hL : ∀ᶠ α in 𝓝[>] (1 - 2 * d), IsUnitAlphaStableSubordinator (P α) (L α) α) :
    Tendsto (fun α ↦ ∫ ω, (randomVarianceZ (L α) α d ω - 1) ^ 2 ∂P α)
      (𝓝[>] (1 - 2 * d)) (𝓝 0) := by
  let r : ℝ := 1 - 2 * d; have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  let B (α : ℝ) : ℝ :=
    8 * nvmNormConst α r * ((2 * α - r) * Real.Gamma r / (2 * Real.Gamma (r / α))) *
      (((Real.Gamma (r / (2 * α)) / (α * Real.Gamma (r / 2))) ^ 2 *
          (Real.Gamma (r / α) / (α * Real.Gamma r))) *
        (1 / (1 - r / (2 * α))) ^ 2 +
        2 * (Real.Gamma (r / α) / (α * Real.Gamma r)) ^ 2)
  have hB_cont : ContinuousAt B r := by
    have hc_nvm : ContinuousAt (fun α : ℝ ↦ nvmNormConst α r) r := by
      change ContinuousAt (fun α : ℝ ↦ (α - r) * (2 * α - r) * Real.Gamma r /
        (2 * α * Real.Gamma (r / α))) r
      refine ((((continuousAt_id.sub continuousAt_const).mul
        ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)).mul
        continuousAt_const).div
        ((continuousAt_const.mul continuousAt_id).mul
          ((continuousAt_Gamma_of_pos (by rw [div_self hr0.ne']; exact zero_lt_one)).comp
            (continuousAt_const.div continuousAt_id hr0.ne'))) ?_)
      rw [div_self hr0.ne', Real.Gamma_one, mul_one]; exact mul_ne_zero two_ne_zero hr0.ne'
    have hc_Γ1 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (r / α)) r :=
      (continuousAt_Gamma_of_pos (by rw [div_self hr0.ne']; exact zero_lt_one)).comp
        (continuousAt_const.div continuousAt_id hr0.ne')
    have hc_Γ2 : ContinuousAt (fun α : ℝ ↦ Real.Gamma (r / (2 * α))) r :=
      (continuousAt_Gamma_of_pos (by
        rw [show r / (2 * r) = 1 / 2 by field_simp [hr0.ne']]; norm_num)).comp
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero two_ne_zero hr0.ne'))
    have hne_Γr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr0).ne'
    have hne_Γr2 : Real.Gamma (r / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hr0)).ne'
    have hne_2Γ1 : 2 * Real.Gamma (r / r) ≠ 0 := by rw [div_self hr0.ne', Real.Gamma_one]; norm_num
    have hne_half : 1 - r / (2 * r) ≠ 0 := by
      rw [show r / (2 * r) = 1 / 2 by field_simp [hr0.ne']]; norm_num
    refine (((continuousAt_const.mul hc_nvm).mul
      ((((continuousAt_const.mul continuousAt_id).sub continuousAt_const).mul
        continuousAt_const).div (continuousAt_const.mul hc_Γ1) hne_2Γ1)).mul ?_)
    refine ((((hc_Γ2.div (continuousAt_id.mul continuousAt_const) (mul_ne_zero hr0.ne' hne_Γr2)
      ).pow 2).mul (hc_Γ1.div (continuousAt_id.mul continuousAt_const)
        (mul_ne_zero hr0.ne' hne_Γr))).mul
      ((continuousAt_const.div (continuousAt_const.sub
        (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
          (mul_ne_zero two_ne_zero hr0.ne'))) hne_half).pow 2)).add
      (continuousAt_const.mul ((hc_Γ1.div (continuousAt_id.mul continuousAt_const)
        (mul_ne_zero hr0.ne' hne_Γr)).pow 2))
  have hBr : B r = 0 := by
    dsimp only [B]; have h0 : nvmNormConst r r = 0 := by simp [nvmNormConst_def]
    simp [h0]
  have hB_lim : Tendsto B (𝓝[>] r) (𝓝 0) := by
    simpa [hBr] using hB_cont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hL, Ioo_mem_nhdsGT hr1] with α hα hα_mem
  refine (integral_sub_one_sq_randomVarianceZ_le_lower hα hd1 hα_mem.1).trans_eq ?_
  dsimp only [B, r]
  have h1rα : 1 - (1 - 2 * d) / α ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hα.alpha_pos).mpr hα_mem.1)).ne'
  have hnvm_div : nvmNormConst α (1 - 2 * d) / (1 - (1 - 2 * d) / α) =
      (2 * α - (1 - 2 * d)) * Real.Gamma (1 - 2 * d) / (2 * Real.Gamma ((1 - 2 * d) / α)) := by
    rw [nvmNormConst_def]
    have hΓ : Real.Gamma ((1 - 2 * d) / α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (div_pos hr0 hα.alpha_pos)).ne'
    have hsub_eq : 1 - (1 - 2 * d) / α = (α - (1 - 2 * d)) / α := by field_simp [hα.alpha_pos.ne']
    have har1 : α - (1 - 2 * d) ≠ 0 := by linarith [hα_mem.1]
    rw [hsub_eq]; field_simp [hα.alpha_pos.ne', hΓ, har1]
  calc 8 * nvmNormConst α (1 - 2 * d) ^ 2 *
        (((Real.Gamma ((1 - 2 * d) / (2 * α)) / (α * Real.Gamma ((1 - 2 * d) / 2))) ^ 2 *
            (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d)))) *
          ((1 / (1 - (1 - 2 * d) / (2 * α))) ^ 2 * (1 / (1 - (1 - 2 * d) / α))) +
          (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) ^ 2 *
            (2 / (1 - (1 - 2 * d) / α)))
    _ = 8 * nvmNormConst α (1 - 2 * d) * (nvmNormConst α (1 - 2 * d) / (1 - (1 - 2 * d) / α)) *
          (((Real.Gamma ((1 - 2 * d) / (2 * α)) / (α * Real.Gamma ((1 - 2 * d) / 2))) ^ 2 *
              (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d)))) *
            (1 / (1 - (1 - 2 * d) / (2 * α))) ^ 2 +
            2 * (Real.Gamma ((1 - 2 * d) / α) / (α * Real.Gamma (1 - 2 * d))) ^ 2) := by
        field_simp [h1rα]
    _ = _ := by rw [hnvm_div]

/-- **Lower-boundary continuity in probability (`α ↓ 1 - 2 * d`)**: for `0 < d < 1/2` and any
`ε > 0`, `P α {ω | ε ≤ |Z(α, d) ω - 1|} → 0` as `α ↓ 1 - 2 * d`. -/
theorem tendsto_measure_randomVarianceZ_sub_one_nhdsWithin_Ioi {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1 / 2)
    {Ω : ℝ → Type*} [∀ α, MeasurableSpace (Ω α)] (P : ∀ α, Measure (Ω α))
    (L : ∀ α, ℝ → Ω α → ℝ)
    (hL : ∀ᶠ α in 𝓝[>] (1 - 2 * d), IsUnitAlphaStableSubordinator (P α) (L α) α)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun α ↦ P α {ω | ε ≤ |randomVarianceZ (L α) α d ω - 1|}) (𝓝[>] (1 - 2 * d)) (𝓝 0) := by
  have hsq := tendsto_integral_sub_one_sq_randomVarianceZ_nhdsWithin_Ioi hd0 hd1 P L hL
  have hdiv0 : Tendsto (fun α ↦ (∫ ω, (randomVarianceZ (L α) α d ω - 1) ^ 2 ∂P α) / ε ^ 2)
      (𝓝[>] (1 - 2 * d)) (𝓝 0) := by simpa using hsq.div_const (ε ^ 2)
  have hdiv : Tendsto (fun α ↦ ENNReal.ofReal
      ((∫ ω, (randomVarianceZ (L α) α d ω - 1) ^ 2 ∂P α) / ε ^ 2)) (𝓝[>] (1 - 2 * d)) (𝓝 0) := by
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hdiv0
    rwa [ENNReal.ofReal_zero] at hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hL, Ioo_mem_nhdsGT (by linarith : 1 - 2 * d < 1)] with α hα hα_mem
  rw [integral_sub_one_sq_randomVarianceZ hα hd1 hα_mem.1]
  exact measure_randomVarianceZ_sub_one_ge_le hα hd1 hα_mem.1 hε

/-- Canonical specialization of `α ↓ 1 - 2 * d` continuity in probability for
`canonicalRandomVarianceZ`. -/
theorem tendsto_measure_canonicalRandomVarianceZ_sub_one_nhdsWithin_Ioi {d : ℝ}
    (hd0 : 0 < d) (hd1 : d < 1 / 2) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun α ↦ stableSubordinatorProb α {ω | ε ≤ |canonicalRandomVarianceZ α d ω - 1|})
      (𝓝[>] (1 - 2 * d)) (𝓝 0) := by
  refine tendsto_measure_randomVarianceZ_sub_one_nhdsWithin_Ioi hd0 hd1
    stableSubordinatorProb stableSubordinator ?_ hε
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 1 - 2 * d < 1)] with α hα
  exact isUnitAlphaStableSubordinator_stableSubordinator (by linarith [hα.1]) hα.2

private lemma tendsto_nvmLimitLaw_of_tendsto_measure_sub_one {d : ℝ} (hd1 : d < 1 / 2)
    {l : Filter ℝ} [l.IsCountablyGenerated] (h_int : l ≤ 𝓟 (Ioo (1 - 2 * d) 1))
    (hm : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun α ↦ stableSubordinatorProb α {ω | ε ≤ |canonicalRandomVarianceZ α d ω - 1|})
        l (𝓝 0)) :
    Tendsto (fun α : ℝ ↦ (nvmLimitLaw α d).toProbabilityMeasure)
      l (𝓝 (gaussianReal 0 1).toProbabilityMeasure) := by
  let Pα (α : ℝ) : Measure (Measure (ℝ × ℝ) × ℝ) :=
    (stableSubordinatorProb α).prod (gaussianReal 0 1)
  have hN_dist : TendstoInDistribution (fun (_ : ℝ) (p : Measure (ℝ × ℝ) × ℝ) ↦ p.2)
      l (id : ℝ → ℝ) Pα (gaussianReal 0 1) := by
    refine ⟨fun _ ↦ measurable_snd.aemeasurable, aemeasurable_id, ?_⟩
    have hmap (α : ℝ) : ((Pα α).map Prod.snd).toProbabilityMeasure =
        ((gaussianReal 0 1).map id).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective (by simp [Pα, Measure.map_snd_prod])
    simp_rw [Measure.toProbabilityMeasure] at hmap
    simp_rw [hmap]; exact tendsto_const_nhds
  let W (α : ℝ) (p : Measure (ℝ × ℝ) × ℝ) : ℝ := Real.sqrt (canonicalRandomVarianceZ α d p.1)
  have hW_aem (α : ℝ) : AEMeasurable (W α) (Pα α) :=
    (((measurable_canonicalRandomVarianceZ α d).comp measurable_fst).sqrt).aemeasurable
  have hWc (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun α : ℝ ↦ (Pα α).real {p | ε ≤ dist (W α p) (1 : ℝ)}) l (𝓝 0) := by
    have hreal : Tendsto (fun α : ℝ ↦
        (stableSubordinatorProb α).real {ω | ε ≤ |canonicalRandomVarianceZ α d ω - 1|})
        l (𝓝 0) := by
      simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hm ε hε)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hreal
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [le_principal_iff.mp h_int] with α hα
    let S : Set (Measure (ℝ × ℝ)) := {ω | ε ≤ |canonicalRandomVarianceZ α d ω - 1|}
    have hsub : {p : Measure (ℝ × ℝ) × ℝ | ε ≤ dist (W α p) 1} ⊆ S ×ˢ Set.univ := fun p hp ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true, S] at hp ⊢
      have hnn : 0 ≤ canonicalRandomVarianceZ α d p.1 := randomVarianceZ_nonneg _ hd1 hα.1 p.1
      have hpos : 1 ≤ Real.sqrt (canonicalRandomVarianceZ α d p.1) + 1 :=
        by linarith [Real.sqrt_nonneg (canonicalRandomVarianceZ α d p.1)]
      have hid : (Real.sqrt (canonicalRandomVarianceZ α d p.1) - 1) *
          (Real.sqrt (canonicalRandomVarianceZ α d p.1) + 1) =
          canonicalRandomVarianceZ α d p.1 - 1 := by
        nlinarith [Real.sq_sqrt hnn]
      have hsq : |Real.sqrt (canonicalRandomVarianceZ α d p.1) - 1| ≤
          |canonicalRandomVarianceZ α d p.1 - 1| := by
        calc |Real.sqrt (canonicalRandomVarianceZ α d p.1) - 1|
            ≤ |Real.sqrt (canonicalRandomVarianceZ α d p.1) - 1| *
                (Real.sqrt (canonicalRandomVarianceZ α d p.1) + 1) :=
              le_mul_of_one_le_right (abs_nonneg _) hpos
          _ = |Real.sqrt (canonicalRandomVarianceZ α d p.1) - 1| *
                |Real.sqrt (canonicalRandomVarianceZ α d p.1) + 1| := by
              rw [abs_of_pos (zero_lt_one.trans_le hpos)]
          _ = |canonicalRandomVarianceZ α d p.1 - 1| := by rw [← abs_mul, hid]
      exact hp.trans ((Real.dist_eq _ 1).le.trans hsq)
    refine (measureReal_mono hsub (measure_ne_top (Pα α) _)).trans_eq ?_
    dsimp only [Pα]
    rw [Measure.real, Measure.prod_prod, measure_univ, mul_one, Measure.real]
  have hprod := hN_dist.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun q : ℝ × ℝ ↦ q.2 * q.1) (by fun_prop) hW_aem hWc
  have hfn_eq (α : ℝ) : (⟨(Pα α).map fun ω ↦ W α ω * ω.2, inferInstance⟩ : ProbabilityMeasure ℝ) =
      (nvmLimitLaw α d).toProbabilityMeasure := rfl
  have hlim_eq : (⟨(gaussianReal 0 1).map fun ω' : ℝ ↦ 1 * id ω', inferInstance⟩ :
      ProbabilityMeasure ℝ) = (gaussianReal 0 1).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  simpa only [hfn_eq, hlim_eq] using hprod.tendsto

/-- Weak convergence of `nvmLimitLaw α d` (as a `ProbabilityMeasure ℝ`) to `gaussianReal 0 1`
as `α ↑ 1` (`0 < d < 1 / 2`). -/
theorem tendsto_nvmLimitLaw_nhdsWithin_Iio {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    Tendsto (fun α : ℝ ↦ (nvmLimitLaw α d).toProbabilityMeasure)
      (𝓝[<] 1) (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
  tendsto_nvmLimitLaw_of_tendsto_measure_sub_one hd1
    (le_principal_iff.mpr (Ioo_mem_nhdsLT (by linarith : 1 - 2 * d < 1)))
    fun _ hε ↦ tendsto_measure_canonicalRandomVarianceZ_sub_one_nhdsWithin_Iio hd0 hd1 hε

/-- Weak convergence of `nvmLimitLaw α d` (as a `ProbabilityMeasure ℝ`) to `gaussianReal 0 1`
as `α ↓ 1 - 2 * d` (`0 < d < 1 / 2`). -/
theorem tendsto_nvmLimitLaw_nhdsWithin_Ioi {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    Tendsto (fun α : ℝ ↦ (nvmLimitLaw α d).toProbabilityMeasure)
      (𝓝[>] (1 - 2 * d)) (𝓝 (gaussianReal 0 1).toProbabilityMeasure) :=
  tendsto_nvmLimitLaw_of_tendsto_measure_sub_one hd1
    (le_principal_iff.mpr (Ioo_mem_nhdsGT (by linarith : 1 - 2 * d < 1)))
    fun _ hε ↦ tendsto_measure_canonicalRandomVarianceZ_sub_one_nhdsWithin_Ioi hd0 hd1 hε

end BoundaryContinuity

/-! ### Section 3: Concrete Inhabitation Witnesses -/

section ConcreteWitnesses

/-- Concrete joint inhabitation witness at `α = 3 / 4`, `d = 1 / 4` (`1 - 2 * d = 1 / 2 < 3 / 4`)
verifying unit expectation, almost-sure positivity, Carleman divergence, and moment determinacy on
the canonical Poisson-random-measure unit-Laplace `(3 / 4)`-stable subordinator. -/
theorem canonicalRandomVarianceZ_spec :
    IsUnitAlphaStableSubordinator (stableSubordinatorProb (3 / 4))
      (stableSubordinator (3 / 4)) (3 / 4) ∧
    ∫ ω, canonicalRandomVarianceZ (3 / 4) (1 / 4) ω ∂stableSubordinatorProb (3 / 4) = 1 ∧
    (∀ᵐ ω ∂stableSubordinatorProb (3 / 4), 0 < canonicalRandomVarianceZ (3 / 4) (1 / 4) ω) ∧
    IsMomentDeterminate
      (⟨(stableSubordinatorProb (3 / 4)).map (canonicalRandomVarianceZ (3 / 4) (1 / 4)),
        (Measure.isProbabilityMeasure_map_iff
          (measurable_canonicalRandomVarianceZ (3 / 4) (1 / 4)).aemeasurable).mpr inferInstance⟩ :
        ProbabilityMeasure ℝ) ∧
    ¬ Summable (fun k : ℕ ↦
      (∫ ω, (canonicalRandomVarianceZ (3 / 4) (1 / 4) ω) ^ (k + 1)
        ∂stableSubordinatorProb (3 / 4)) ^ (-(1 : ℝ) / ((k : ℝ) + 1))) := by
  have hsub := isUnitAlphaStableSubordinator_stableSubordinator
    (α := 3 / 4) (by norm_num) (by norm_num)
  refine ⟨hsub, ?_, ?_, ?_, ?_⟩
  · simpa only [canonicalRandomVarianceZ_def] using
      hsub.integral_randomVarianceZ (d := 1 / 4) (by norm_num) (by norm_num)
  · simpa only [canonicalRandomVarianceZ_def] using
      hsub.ae_pos_randomVarianceZ (d := 1 / 4) (by norm_num) (by norm_num)
  · simpa only [canonicalRandomVarianceZ_def] using
      hsub.isMomentDeterminate_randomVarianceZ (d := 1 / 4)
        (by norm_num) (by norm_num)
  · simpa only [canonicalRandomVarianceZ_def] using
      hsub.not_summable_rpow_neg_integral_pow_randomVarianceZ (d := 1 / 4)
        (by norm_num) (by norm_num)

end ConcreteWitnesses

end Papers.arxiv_2409_09498
