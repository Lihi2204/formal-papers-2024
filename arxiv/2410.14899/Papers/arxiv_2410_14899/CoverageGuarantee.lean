module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongze Cai, Hansheng Jiang, Xiaocheng Li,
   "Out-of-distribution Robust Optimization", arXiv:2410.14899v3,
   https://arxiv.org/abs/2410.14899. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14899.WeightedConformal
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Out-of-Distribution Box Coverage Guarantees and Joint Witnesses

Complete proofs of the marginal coverage bound for the calibrated contextual box uncertainty set
under an exact bounded density ratio, its extension under density-ratio estimation error via total
variation distance, special-case reductions, and non-degenerate joint-hypothesis witnesses on
distinct 4-dimensional continuous distributions.

## Main declarations

- `Papers.arxiv_2410_14899.thm_cvg_alpha`: finite-sample OOD marginal coverage guarantee for
  calibrated box uncertainty sets under an exact bounded density ratio (`|ℙ(c_new ∈ U_α(z_new)) -
  α| ≤ 1 / (N + 1) * (w̄ / w̲)`).
- `Papers.arxiv_2410_14899.abs_measureReal_sub_le_tvDist_div_two`,
  `Papers.arxiv_2410_14899.tvDist_div_two_eq_iSup_abs_measureReal_sub`,
  `Papers.arxiv_2410_14899.abs_prod_measureReal_sub_le_tvDist_div_two`: normalized probabilistic
  total-variation event bound, supremum characterization, and product-measure shift bound.
- `Papers.arxiv_2410_14899.coro_guarantee`: finite-sample OOD marginal coverage guarantee under
  imperfect density-ratio estimation (`≤ 1 / (N + 1) * (w̄ / w̲) + tvDist Q Q̂ / 2`), alongside
  `coro_guarantee_exact_ratio` and `coro_guarantee_trivial_ratio`.
- `Papers.arxiv_2410_14899.exists_thm_cvg_alpha_witness`,
  `Papers.arxiv_2410_14899.exists_coro_guarantee_witness`: unconditional non-degenerate
  joint-hypothesis witnesses on distinct 4-dimensional Gaussian-mixture distributions.

## Source correspondence

From `main.tex` (`arXiv:2410.14899v3`):
- Theorem 1 (`main.tex:368-373`, restated `main.tex:994-999`, proof `main.tex:979-1061`):
  `thm_cvg_alpha`, `exists_thm_cvg_alpha_witness`.
- Corollary 1 (`main.tex:389-396`, remarks `main.tex:398`, proof `main.tex:1063-1079`):
  `coro_guarantee`, `coro_guarantee_exact_ratio`, `coro_guarantee_trivial_ratio`,
  `exists_coro_guarantee_witness`.
-/

public section

namespace Papers.arxiv_2410_14899

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. OOD Coverage Guarantee under Perfect Density Ratio -/

section ExactRatioCoverage

/-- Finite-sample OOD marginal coverage guarantee under an exact bounded density ratio: for
continuous Lebesgue-density training and test distributions `P` and `Q` on `(ι → ℝ) × (κ → ℝ)` with
strictly positive `p`, measurable predictors `fHat`, `hHat` (`hHat > 0`), bounded density ratio
`wHat = q / p` satisfying `IsUniformlyBoundedRatio wLo wHi wHat`, and target quantile `α ∈ (0, 1)`,
`|ℙ(c_new ∈ U_α(z_new)) - α| ≤ 1 / (N + 1) * (w̄ / w̲)`. -/
theorem thm_cvg_alpha {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {p q wHat : ((ι → ℝ) × (κ → ℝ)) → ℝ} {fHat hHat : (κ → ℝ) → (ι → ℝ)}
    {α wLo wHi : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ)
    (hp_pos : ∀ x, 0 < p x) (hp_meas : Measurable p)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_meas : Measurable q)
    (hP_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))))
    (hQ_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hf_meas : Measurable fHat) (hh_meas : Measurable hHat) (hh_pos : ∀ z k, 0 < hHat z k)
    (hw_exact : ∀ x, wHat x = densityRatio q p x)
    (hw_bdd : IsUniformlyBoundedRatio wLo wHi wHat) :
    let P := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
    let Q := volume.withDensity (fun x ↦ ENNReal.ofReal (q x))
    |((Measure.pi fun _ : Fin N ↦ P).prod Q).real
        {sample : (Fin N → (ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) |
          sample.2.1 ∈ oodBoxUncertaintySet α wHat fHat hHat sample.1 sample.2.2} - α| ≤
      (1 / ((N : ℝ) + 1)) * (wHi / wLo) := by
  intro P Q
  rcases isUniformlyBoundedRatio_iff.mp hw_bdd with ⟨hwLo, _, hwBdd⟩
  have hw_eq : wHat = fun x ↦ q x / p x :=
    funext fun x ↦ (hw_exact x).trans (densityRatio_apply q p x)
  have hwm : Measurable wHat := by
    rw [hw_eq]
    exact hq_meas.div hp_meas
  have hQ_eq_withDensity : Q = P.withDensity (fun x ↦ ENNReal.ofReal (wHat x)) := by
    ext A hA
    rw [withDensity_apply _ hA, withDensity_apply _ hA,
      setLIntegral_withDensity_eq_lintegral_mul₀ hp_meas.ennreal_ofReal.aemeasurable
        hwm.ennreal_ofReal.aemeasurable hA]
    refine setLIntegral_congr_fun hA fun x _ ↦ ?_
    dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hp_pos x).le, hw_exact x, densityRatio_apply,
      mul_div_cancel₀ _ (hp_pos x).ne']
  have hwInt1 : ∫ x, wHat x ∂P = 1 := by
    have hUniv : Q Set.univ = 1 := hQ_prob.measure_univ
    rw [hQ_eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hUniv
    have hint : Integrable wHat P := by
      refine Integrable.mono' (integrable_const wHi) hwm.aestronglyMeasurable ?_
      refine ae_of_all P fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (hwLo.trans_le (hwBdd x).1)]
      exact (hwBdd x).2
    have hnn : 0 ≤ᵐ[P] wHat := ae_of_all P fun x ↦ (hwLo.trans_le (hwBdd x).1).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hUniv
    have hIntPos : 0 ≤ ∫ x, wHat x ∂P :=
      integral_nonneg fun x ↦ (hwLo.trans_le (hwBdd x).1).le
    have h1 := congrArg ENNReal.toReal hUniv
    rwa [ENNReal.toReal_ofReal hIntPos, ENNReal.toReal_one] at h1
  have hs_nonneg : ∀ x : (ι → ℝ) × (κ → ℝ), 0 ≤ tildeEta fHat hHat x :=
    fun x ↦ tildeEta_nonneg x (hh_pos x.2)
  have hs_meas : Measurable (tildeEta fHat hHat) := by
    have hEq : tildeEta fHat hHat =
        Finset.univ.sup' (Finset.univ_nonempty (α := ι))
          (fun (k : ι) (x : (ι → ℝ) × (κ → ℝ)) ↦ |fHat x.2 k - x.1 k| / hHat x.2 k) := by
      ext x
      rw [tildeEta_eq_sup' x (hh_pos x.2), Finset.sup'_apply]
    rw [hEq]
    refine Finset.measurable_sup' (Finset.univ_nonempty (α := ι)) fun k _ ↦ ?_
    have hmNum : Measurable (fun x : (ι → ℝ) × (κ → ℝ) ↦ |fHat x.2 k - x.1 k|) :=
      continuous_abs.measurable.comp
        ((((measurable_pi_apply k).comp hf_meas).comp measurable_snd).sub
          ((measurable_pi_apply k).comp measurable_fst))
    exact hmNum.div (((measurable_pi_apply k).comp hh_meas).comp measurable_snd)
  have hatom : ∀ t : ℝ, P {x : (ι → ℝ) × (κ → ℝ) | tildeEta fHat hHat x = t} = 0 := by
    intro t
    have hMeasT : MeasurableSet {x : (ι → ℝ) × (κ → ℝ) | tildeEta fHat hHat x = t} :=
      hs_meas (measurableSet_singleton t)
    rw [withDensity_apply _ hMeasT, Measure.restrict_eq_zero.mpr
      (volume_tildeEta_eq_zero hf_meas hh_meas hh_pos t), lintegral_zero_measure]
  have hEventEq : {sample : (Fin N → (ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) |
      sample.2.1 ∈ oodBoxUncertaintySet α wHat fHat hHat sample.1 sample.2.2} =
      {sample | tildeEta fHat hHat sample.2 ≤
        weightedScoreQuantile α wHat (tildeEta fHat hHat) sample.1} := by
    ext sample
    simp only [Set.mem_ofPred_eq]
    rw [oodBoxUncertaintySet_def, mem_boxUncertaintySet_iff_tildeEta_le (hh_pos sample.2.2),
      conformalScale_eq_weightedScoreQuantile α wHat hh_pos sample.1]
  have _ := hq_nonneg
  rw [hEventEq, hQ_eq_withDensity]
  exact weighted_conformal_coverage_bound P hα0 hα1 N hw_bdd hwm hwInt1 hs_nonneg hs_meas hatom

end ExactRatioCoverage

/-! ### 2. Normalized Total Variation Distance and Imperfect-Ratio Coverage Bound -/

section ApproxRatioCoverage

/-- For any two probability measures `μ` and `ν` and measurable event `B`,
`|μ.real B - ν.real B| ≤ tvDist μ ν / 2`. -/
theorem abs_measureReal_sub_le_tvDist_div_two {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {B : Set X} (hB : MeasurableSet B) :
    |μ.real B - ν.real B| ≤ tvDist μ ν / 2 := by
  have hBound : ∀ (μ₁ ν₁ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁],
      μ₁.real B - ν₁.real B ≤ tvDist μ₁ ν₁ / 2 := by
    intro μ₁ ν₁ _ _
    have hc : etvDist μ₁ ν₁ ≤ 2 * ENNReal.ofReal (tvDist μ₁ ν₁ / 2) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
        mul_div_cancel₀ _ (by norm_num), ofReal_tvDist]
    have hle := (etvDist_le_two_mul_iff (by simp)).mp hc B hB
    have htop : ν₁ B + ENNReal.ofReal (tvDist μ₁ ν₁ / 2) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top ν₁ B, ENNReal.ofReal_ne_top⟩
    have hreal := ENNReal.toReal_mono htop hle
    rw [ENNReal.toReal_add (measure_ne_top ν₁ B) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg tvDist_nonneg (by norm_num))] at hreal
    simpa [measureReal_def] using sub_le_iff_le_add'.mpr hreal
  refine abs_le.mpr ⟨?_, hBound μ ν⟩
  have hSymm := hBound ν μ
  rw [tvDist_comm ν μ] at hSymm
  linarith

/-- Normalized total-variation identity `tvDist μ ν / 2 = ⨆ B, |μ.real B - ν.real B|` for
probability measures `μ` and `ν`. -/
theorem tvDist_div_two_eq_iSup_abs_measureReal_sub {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist μ ν / 2 = ⨆ (B : Set X) (_ : MeasurableSet B), |μ.real B - ν.real B| := by
  have hBdd : BddAbove (range fun B : Set X ↦ ⨆ (_ : MeasurableSet B), |μ.real B - ν.real B|) := by
    refine ⟨tvDist μ ν / 2, ?_⟩
    rintro _ ⟨B, rfl⟩
    by_cases hB : MeasurableSet B
    · simpa [ciSup_pos hB] using abs_measureReal_sub_le_tvDist_div_two μ ν hB
    · simp [hB, div_nonneg tvDist_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_antisymm
  · let S := ⨆ (B : Set X) (_ : MeasurableSet B), |μ.real B - ν.real B|
    have hS0 : 0 ≤ S := by
      simpa [ciSup_pos MeasurableSet.empty] using le_ciSup hBdd (∅ : Set X)
    have hle : etvDist μ ν ≤ 2 * ENNReal.ofReal S := by
      rw [etvDist_le_two_mul_iff (by simp)]
      intro A hA
      have hAbs : |μ.real A - ν.real A| ≤ S := by
        simpa [ciSup_pos hA] using le_ciSup hBdd A
      have hReal : μ.real A ≤ ν.real A + S := by linarith [(abs_le.mp hAbs).2]
      rw [← ofReal_measureReal (μ := μ) (s := A), ← ofReal_measureReal (μ := ν) (s := A),
        ← ENNReal.ofReal_add measureReal_nonneg hS0]
      exact ENNReal.ofReal_le_ofReal hReal
    rw [← ofReal_tvDist] at hle
    have hReal := ENNReal.toReal_mono (by finiteness) hle
    rw [ENNReal.toReal_ofReal tvDist_nonneg, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal hS0] at hReal
    linarith
  · refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · simpa [ciSup_pos hB] using abs_measureReal_sub_le_tvDist_div_two μ ν hB
    · simp [hB, div_nonneg tvDist_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Product-measure event shift bound: for any probability measure `piA` and probability measures
`Q` and `Q̂`, `|(piA.prod Q̂).real E - (piA.prod Q).real E| ≤ tvDist Q Q̂ / 2`. -/
theorem abs_prod_measureReal_sub_le_tvDist_div_two {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (piA : Measure A) [IsProbabilityMeasure piA]
    (Q Qhat : Measure B) [IsProbabilityMeasure Q] [IsProbabilityMeasure Qhat]
    {E : Set (A × B)} (hE : MeasurableSet E) :
    |(piA.prod Qhat).real E - (piA.prod Q).real E| ≤ tvDist Q Qhat / 2 := by
  let indE : A × B → ℝ := E.indicator 1
  have hIndMeas : Measurable indE := measurable_const.indicator hE
  have hIntQ : Integrable indE (piA.prod Q) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hIndMeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun p ↦ ?_
    by_cases hp : p ∈ E <;> simp [indE, hp]
  have hIntQhat : Integrable indE (piA.prod Qhat) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hIndMeas.aestronglyMeasurable ?_
    refine ae_of_all _ fun p ↦ ?_
    by_cases hp : p ∈ E <;> simp [indE, hp]
  have hSlice : ∀ a : A, ∀ μ : Measure B, [IsProbabilityMeasure μ] →
      (∫ b, indE (a, b) ∂μ) = μ.real (Prod.mk a ⁻¹' E) := by
    intro a μ _
    have hCompPt : ∀ b : B, indE (a, b) = (Prod.mk a ⁻¹' E).indicator (1 : B → ℝ) b := by
      intro b
      by_cases hb : (a, b) ∈ E
      · have hb' : b ∈ Prod.mk a ⁻¹' E := hb
        simp [indE, hb, hb']
      · have hb' : b ∉ Prod.mk a ⁻¹' E := hb
        simp [indE, hb, hb']
    simp_rw [hCompPt]
    exact integral_indicator_one (hE.preimage measurable_prodMk_left)
  rw [← integral_indicator_one hE, ← integral_indicator_one hE]
  change |(∫ p, indE p ∂(piA.prod Qhat)) - ∫ p, indE p ∂(piA.prod Q)| ≤ _
  rw [integral_prod _ hIntQhat, integral_prod _ hIntQ]
  have hSliceQhat := fun a ↦ hSlice a Qhat
  have hSliceQ := fun a ↦ hSlice a Q
  simp_rw [hSliceQhat, hSliceQ]
  have hIntSliceQhat : Integrable (fun a : A ↦ Qhat.real (Prod.mk a ⁻¹' E)) piA := by
    simpa [hSliceQhat] using hIntQhat.integral_prod_left
  have hIntSliceQ : Integrable (fun a : A ↦ Q.real (Prod.mk a ⁻¹' E)) piA := by
    simpa [hSliceQ] using hIntQ.integral_prod_left
  rw [← integral_sub hIntSliceQhat hIntSliceQ]
  calc |∫ a, (Qhat.real (Prod.mk a ⁻¹' E) - Q.real (Prod.mk a ⁻¹' E)) ∂piA|
      ≤ ∫ a, |Qhat.real (Prod.mk a ⁻¹' E) - Q.real (Prod.mk a ⁻¹' E)| ∂piA :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _ : A, (tvDist Q Qhat / 2) ∂piA := by
        refine integral_mono (hIntSliceQhat.sub hIntSliceQ).abs
          (integrable_const _) fun a ↦ ?_
        rw [abs_sub_comm]
        exact abs_measureReal_sub_le_tvDist_div_two Q Qhat (hE.preimage measurable_prodMk_left)
    _ = tvDist Q Qhat / 2 := by simp

private lemma measurableSet_oodBoxCoverageEvent {ι κ : Type*} [Finite ι] [Nonempty ι]
    {wHat : ((ι → ℝ) × (κ → ℝ)) → ℝ} {fHat hHat : (κ → ℝ) → (ι → ℝ)}
    {α wLo wHi : ℝ} (hα1 : α < 1) (N : ℕ)
    (hf_meas : Measurable fHat) (hh_meas : Measurable hHat) (hh_pos : ∀ z k, 0 < hHat z k)
    (hw_meas : Measurable wHat) (hw_bdd : IsUniformlyBoundedRatio wLo wHi wHat) :
    MeasurableSet {sample : (Fin N → (ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) |
      sample.2.1 ∈ oodBoxUncertaintySet α wHat fHat hHat sample.1 sample.2.2} := by
  cases nonempty_fintype ι
  rcases isUniformlyBoundedRatio_iff.mp hw_bdd with ⟨hwLo, _, hwBdd⟩
  have hs_meas : Measurable (tildeEta fHat hHat) := by
    have hEq : tildeEta fHat hHat =
        Finset.univ.sup' (Finset.univ_nonempty (α := ι))
          (fun (k : ι) (x : (ι → ℝ) × (κ → ℝ)) ↦ |fHat x.2 k - x.1 k| / hHat x.2 k) := by
      ext x
      rw [tildeEta_eq_sup' x (hh_pos x.2), Finset.sup'_apply]
    rw [hEq]
    refine Finset.measurable_sup' (Finset.univ_nonempty (α := ι)) fun k _ ↦ ?_
    have hmNum : Measurable (fun x : (ι → ℝ) × (κ → ℝ) ↦ |fHat x.2 k - x.1 k|) :=
      continuous_abs.measurable.comp
        ((((measurable_pi_apply k).comp hf_meas).comp measurable_snd).sub
          ((measurable_pi_apply k).comp measurable_fst))
    exact hmNum.div (((measurable_pi_apply k).comp hh_meas).comp measurable_snd)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hConst : ∀ cal : Fin 0 → (ι → ℝ) × (κ → ℝ),
        conformalScale α wHat fHat hHat cal =
          conformalScale α wHat fHat hHat (fun i ↦ Fin.elim0 i) :=
      fun cal ↦ congrArg (conformalScale α wHat fHat hHat) (Subsingleton.elim _ _)
    have hEq0 : {sample : (Fin 0 → (ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) |
        sample.2.1 ∈ oodBoxUncertaintySet α wHat fHat hHat sample.1 sample.2.2} =
        {sample | tildeEta fHat hHat sample.2 ≤
          conformalScale α wHat fHat hHat (fun i ↦ Fin.elim0 i)} := by
      ext sample
      simp only [Set.mem_ofPred_eq]
      rw [oodBoxUncertaintySet_def, mem_boxUncertaintySet_iff_tildeEta_le (hh_pos sample.2.2),
        hConst sample.1]
    rw [hEq0]
    exact measurableSet_le (hs_meas.comp measurable_snd) measurable_const
  · have hEqN : {sample : (Fin N → (ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) |
        sample.2.1 ∈ oodBoxUncertaintySet α wHat fHat hHat sample.1 sample.2.2} =
        {sample | tildeEta fHat hHat sample.2 ≤
          weightedScoreQuantile α wHat (tildeEta fHat hHat) sample.1} := by
      ext sample
      simp only [Set.mem_ofPred_eq]
      rw [oodBoxUncertaintySet_def, mem_boxUncertaintySet_iff_tildeEta_le (hh_pos sample.2.2),
        conformalScale_eq_weightedScoreQuantile α wHat hh_pos sample.1]
    rw [hEqN]
    exact measurableSet_le (hs_meas.comp measurable_snd)
      ((measurable_weightedScoreQuantile hα1.le hN
        (fun x ↦ hwLo.trans_le (hwBdd x).1)
        (fun x ↦ tildeEta_nonneg x (hh_pos x.2)) hw_meas hs_meas).comp measurable_fst)

/-- Finite-sample OOD marginal coverage guarantee under imperfect density-ratio estimation: under
`IsUniformlyBoundedRatio wLo wHi wHat`, the estimated test distribution `Q̂` with density
`approxTestDensity volume wHat p` is a probability distribution and
`|ℙ(c_new ∈ U_α(z_new)) - α| ≤ 1 / (N + 1) * (w̄ / w̲) + tvDist Q Q̂ / 2`. -/
theorem coro_guarantee {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {p q wHat : ((ι → ℝ) × (κ → ℝ)) → ℝ} {fHat hHat : (κ → ℝ) → (ι → ℝ)}
    {α wLo wHi : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ)
    (hp_pos : ∀ x, 0 < p x) (hp_meas : Measurable p)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_meas : Measurable q)
    (hP_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))))
    (hQ_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hf_meas : Measurable fHat) (hh_meas : Measurable hHat) (hh_pos : ∀ z k, 0 < hHat z k)
    (hw_meas : Measurable wHat) (hw_bdd : IsUniformlyBoundedRatio wLo wHi wHat) :
    let P := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
    let Q := volume.withDensity (fun x ↦ ENNReal.ofReal (q x))
    let Qhat := volume.withDensity (fun x ↦ ENNReal.ofReal (approxTestDensity volume wHat p x))
    |((Measure.pi fun _ : Fin N ↦ P).prod Q).real
        {sample : (Fin N → (ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) |
          sample.2.1 ∈ oodBoxUncertaintySet α wHat fHat hHat sample.1 sample.2.2} - α| ≤
      (1 / ((N : ℝ) + 1)) * (wHi / wLo) + tvDist Q Qhat / 2 := by
  intro P Q Qhat
  rcases isUniformlyBoundedRatio_iff.mp hw_bdd with ⟨hwLo, hwHi, hwBdd⟩
  have _ := hq_nonneg
  have _ := hq_meas
  have hQhat_eq : Qhat = approxTestMeasure P wHat :=
    (approxTestMeasure_withDensity_eq volume hw_meas (fun x ↦ (hp_pos x).le) hp_meas).symm
  have hQhat_prob : IsProbabilityMeasure Qhat := by
    rw [hQhat_eq]
    exact isProbabilityMeasure_approxTestMeasure P hw_bdd hw_meas
  have hZ_eq : ∫ y, wHat y * p y ∂(volume : Measure ((ι → ℝ) × (κ → ℝ))) = ∫ y, wHat y ∂P := by
    have hae : ∀ᵐ y ∂(volume : Measure ((ι → ℝ) × (κ → ℝ))), ENNReal.ofReal (p y) < ∞ :=
      ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal hae]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp_pos y).le, smul_eq_mul, mul_comm]
  have hZ_pos : 0 < ∫ y, wHat y * p y ∂(volume : Measure ((ι → ℝ) × (κ → ℝ))) := by
    rw [hZ_eq]
    have hint : Integrable wHat P := by
      refine Integrable.mono' (integrable_const wHi) hw_meas.aestronglyMeasurable ?_
      refine ae_of_all P fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (hwLo.trans_le (hwBdd x).1)]
      exact (hwBdd x).2
    have hle : (∫ _ : (ι → ℝ) × (κ → ℝ), wLo ∂P) ≤ ∫ y, wHat y ∂P :=
      integral_mono (integrable_const wLo) hint fun y ↦ (hwBdd y).1
    have hconst : (∫ _ : (ι → ℝ) × (κ → ℝ), wLo ∂P) = wLo := by simp
    linarith [hwLo]
  let Z : ℝ := ∫ y, wHat y * p y ∂(volume : Measure ((ι → ℝ) × (κ → ℝ)))
  let wNorm : ((ι → ℝ) × (κ → ℝ)) → ℝ := fun x ↦ Z⁻¹ * wHat x
  have hwNorm_bdd : IsUniformlyBoundedRatio (Z⁻¹ * wLo) (Z⁻¹ * wHi) wNorm :=
    isUniformlyBoundedRatio_iff.mpr
      ⟨mul_pos (inv_pos.mpr hZ_pos) hwLo, mul_pos (inv_pos.mpr hZ_pos) hwHi,
        fun x ↦ ⟨mul_le_mul_of_nonneg_left (hwBdd x).1 (inv_nonneg.mpr hZ_pos.le),
          mul_le_mul_of_nonneg_left (hwBdd x).2 (inv_nonneg.mpr hZ_pos.le)⟩⟩
  have hqHat_nonneg : ∀ x, 0 ≤ approxTestDensity volume wHat p x := fun x ↦ by
    rw [approxTestDensity_def]
    exact div_nonneg (mul_nonneg (hwLo.le.trans (hwBdd x).1) (hp_pos x).le) hZ_pos.le
  have hqHat_meas : Measurable (approxTestDensity volume wHat p) := by
    rw [funext fun x ↦ approxTestDensity_def volume wHat p x]
    exact (hw_meas.mul hp_meas).div_const Z
  have hwNorm_exact : ∀ x, wNorm x = densityRatio (approxTestDensity volume wHat p) p x := by
    intro x
    simp only [wNorm, densityRatio_apply, approxTestDensity_def, Z]
    field_simp [(hp_pos x).ne', hZ_pos.ne']
  have hThmQhat := thm_cvg_alpha hα0 hα1 N hp_pos hp_meas hqHat_nonneg hqHat_meas
    hP_prob hQhat_prob hf_meas hh_meas hh_pos hwNorm_exact hwNorm_bdd
  have hScaleInv : ∀ (cal : Fin N → (ι → ℝ) × (κ → ℝ)) (z : κ → ℝ),
      oodBoxUncertaintySet α wNorm fHat hHat cal z =
        oodBoxUncertaintySet α wHat fHat hHat cal z :=
    fun cal z ↦ oodBoxUncertaintySet_const_mul α (inv_pos.mpr hZ_pos) wHat fHat hHat cal z
  simp only [hScaleInv] at hThmQhat
  have hRatioEq : (Z⁻¹ * wHi) / (Z⁻¹ * wLo) = wHi / wLo :=
    mul_div_mul_left wHi wLo (inv_ne_zero hZ_pos.ne')
  rw [hRatioEq] at hThmQhat
  let Ev : Set ((Fin N → (ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ))) :=
    {sample | sample.2.1 ∈ oodBoxUncertaintySet α wHat fHat hHat sample.1 sample.2.2}
  have hEvMeas : MeasurableSet Ev :=
    measurableSet_oodBoxCoverageEvent hα1 N hf_meas hh_meas hh_pos hw_meas hw_bdd
  have hTV := abs_prod_measureReal_sub_le_tvDist_div_two
    (Measure.pi fun _ : Fin N ↦ P) Q Qhat hEvMeas
  have hTri : |((Measure.pi fun _ : Fin N ↦ P).prod Q).real Ev - α| ≤
      |((Measure.pi fun _ : Fin N ↦ P).prod Qhat).real Ev - α| +
        |((Measure.pi fun _ : Fin N ↦ P).prod Qhat).real Ev -
          ((Measure.pi fun _ : Fin N ↦ P).prod Q).real Ev| := by
    have := abs_sub_le (((Measure.pi fun _ : Fin N ↦ P).prod Q).real Ev)
      (((Measure.pi fun _ : Fin N ↦ P).prod Qhat).real Ev) α
    rwa [abs_sub_comm (((Measure.pi fun _ : Fin N ↦ P).prod Q).real Ev)
      (((Measure.pi fun _ : Fin N ↦ P).prod Qhat).real Ev), add_comm] at this
  exact hTri.trans (add_le_add hThmQhat hTV)

/-- When the estimated density ratio equals `q / p`, the induced distribution `Q̂` equals `Q` and
the total-variation error term `tvDist Q Q̂ / 2` vanishes. -/
theorem coro_guarantee_exact_ratio {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p q : X → ℝ} (hp_pos : ∀ x, 0 < p x) (hq_nonneg : ∀ x, 0 ≤ q x) (hq_meas : Measurable q)
    (hQ_prob : IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (q x)))) :
    let Q := μ.withDensity (fun x ↦ ENNReal.ofReal (q x))
    let Qhat := μ.withDensity
      (fun x ↦ ENNReal.ofReal (approxTestDensity μ (densityRatio q p) p x))
    Qhat = Q ∧ tvDist Q Qhat / 2 = 0 := by
  intro Q Qhat
  have hProd : (fun x ↦ densityRatio q p x * p x) = q := by
    ext x
    rw [densityRatio_apply, div_mul_cancel₀ _ (hp_pos x).ne']
  have hIntQ : ∫ y, q y ∂μ = 1 := by
    have hUniv := hQ_prob.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hUniv
    have hL : ∫⁻ y, ENNReal.ofReal (q y) ∂μ = 1 := hUniv
    have hint : Integrable q μ :=
      (lintegral_ofReal_ne_top_iff_integrable hq_meas.aestronglyMeasurable
        (ae_of_all μ hq_nonneg)).mp (hL ▸ ENNReal.one_ne_top)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all μ hq_nonneg)] at hL
    have h1 := congrArg ENNReal.toReal hL
    rwa [ENNReal.toReal_ofReal (integral_nonneg hq_nonneg), ENNReal.toReal_one] at h1
  have hDens : approxTestDensity μ (densityRatio q p) p = q := by
    ext x
    rw [approxTestDensity_def]
    simp_rw [show ∀ y, densityRatio q p y * p y = q y from congrFun hProd]
    rw [hIntQ, div_one]
  have hEq : Qhat = Q := by simp [Qhat, Q, hDens]
  exact ⟨hEq, by simp [hEq]⟩

/-- When the constant trivial density-ratio estimator `wHat ≡ 1` is used, `Q̂ = P` and the coverage
error bound reduces to `1 / (N + 1) + tvDist Q P / 2`. -/
theorem coro_guarantee_trivial_ratio {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {p q : ((ι → ℝ) × (κ → ℝ)) → ℝ} {fHat hHat : (κ → ℝ) → (ι → ℝ)}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (N : ℕ)
    (hp_pos : ∀ x, 0 < p x) (hp_meas : Measurable p)
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_meas : Measurable q)
    (hP_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))))
    (hQ_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))))
    (hf_meas : Measurable fHat) (hh_meas : Measurable hHat) (hh_pos : ∀ z k, 0 < hHat z k) :
    let P := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
    let Q := volume.withDensity (fun x ↦ ENNReal.ofReal (q x))
    |((Measure.pi fun _ : Fin N ↦ P).prod Q).real
        {sample : (Fin N → (ι → ℝ) × (κ → ℝ)) × ((ι → ℝ) × (κ → ℝ)) |
          sample.2.1 ∈ oodBoxUncertaintySet α (fun _ ↦ 1) fHat hHat sample.1 sample.2.2} - α| ≤
      1 / ((N : ℝ) + 1) + tvDist Q P / 2 := by
  intro P Q
  have hw1 : IsUniformlyBoundedRatio 1 1 (fun _ : (ι → ℝ) × (κ → ℝ) ↦ (1 : ℝ)) :=
    isUniformlyBoundedRatio_iff.mpr ⟨one_pos, one_pos, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
  have hCor := coro_guarantee hα0 hα1 N hp_pos hp_meas hq_nonneg hq_meas hP_prob hQ_prob
    hf_meas hh_meas hh_pos measurable_const hw1
  dsimp only at hCor
  have hQhatP : volume.withDensity
      (fun x ↦ ENNReal.ofReal (approxTestDensity volume (fun _ ↦ (1 : ℝ)) p x)) = P := by
    rw [← approxTestMeasure_withDensity_eq volume measurable_const (fun x ↦ (hp_pos x).le) hp_meas,
      approxTestMeasure_def]
    simp [P]
  simpa [hQhatP, P, Q] using hCor

end ApproxRatioCoverage

/-! ### 3. Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

private noncomputable def gaussian4DPDF (m : ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (gaussianPDFReal m 1 (x.1 0) * gaussianPDFReal m 1 (x.1 1)) *
    (gaussianPDFReal m 1 (x.2 0) * gaussianPDFReal m 1 (x.2 1))

private lemma gaussian4DPDF_pos (m : ℝ) (x : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    0 < gaussian4DPDF m x := by
  unfold gaussian4DPDF
  exact mul_pos
    (mul_pos (gaussianPDFReal_pos m 1 (x.1 0) one_ne_zero)
      (gaussianPDFReal_pos m 1 (x.1 1) one_ne_zero))
    (mul_pos (gaussianPDFReal_pos m 1 (x.2 0) one_ne_zero)
      (gaussianPDFReal_pos m 1 (x.2 1) one_ne_zero))

private lemma measurable_gaussian4DPDF (m : ℝ) : Measurable (gaussian4DPDF m) := by
  unfold gaussian4DPDF
  have hm1 : Measurable (gaussianPDFReal m 1) := measurable_gaussianPDFReal m 1
  exact ((hm1.comp ((measurable_pi_apply 0).comp measurable_fst)).mul
    (hm1.comp ((measurable_pi_apply 1).comp measurable_fst))).mul
    ((hm1.comp ((measurable_pi_apply 0).comp measurable_snd)).mul
      (hm1.comp ((measurable_pi_apply 1).comp measurable_snd)))

private lemma lintegral_gaussian2D_eq_one (m : ℝ) :
    ∫⁻ u : Fin 2 → ℝ,
      ENNReal.ofReal (gaussianPDFReal m 1 (u 0) * gaussianPDFReal m 1 (u 1)) ∂volume = 1 := by
  have hm1 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (gaussianPDFReal m 1 t)) :=
    (measurable_gaussianPDFReal m 1).ennreal_ofReal
  have hmp := measurePreserving_finTwoArrow (volume : Measure ℝ)
  have hCompPt : ∀ u : Fin 2 → ℝ,
      ENNReal.ofReal (gaussianPDFReal m 1 (u 0) * gaussianPDFReal m 1 (u 1)) =
        (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (gaussianPDFReal m 1 p.1) * ENNReal.ofReal (gaussianPDFReal m 1 p.2))
          (MeasurableEquiv.finTwoArrow (α := ℝ) u) := fun u ↦
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg m 1 (u 0))
  simp_rw [hCompPt]
  rw [show (volume : Measure (Fin 2 → ℝ)) = Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)
      from rfl,
    hmp.lintegral_comp (f := fun p : ℝ × ℝ ↦
      ENNReal.ofReal (gaussianPDFReal m 1 p.1) * ENNReal.ofReal (gaussianPDFReal m 1 p.2))
      ((hm1.comp measurable_fst).mul (hm1.comp measurable_snd)),
    lintegral_prod_mul hm1.aemeasurable hm1.aemeasurable]
  have h1 : ∫⁻ t : ℝ, ENNReal.ofReal (gaussianPDFReal m 1 t) ∂volume = 1 := by
    simpa [gaussianPDF] using lintegral_gaussianPDF_eq_one m (v := 1) one_ne_zero
  rw [h1, mul_one]

private lemma lintegral_gaussian4DPDF_eq_one (m : ℝ) :
    ∫⁻ x : (Fin 2 → ℝ) × (Fin 2 → ℝ), ENNReal.ofReal (gaussian4DPDF m x) ∂volume = 1 := by
  have hm2 : Measurable (fun u : Fin 2 → ℝ ↦
      ENNReal.ofReal (gaussianPDFReal m 1 (u 0) * gaussianPDFReal m 1 (u 1))) :=
    (((measurable_gaussianPDFReal m 1).comp (measurable_pi_apply 0)).mul
      ((measurable_gaussianPDFReal m 1).comp (measurable_pi_apply 1))).ennreal_ofReal
  have hSplit : ∀ x : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      ENNReal.ofReal (gaussian4DPDF m x) =
        ENNReal.ofReal (gaussianPDFReal m 1 (x.1 0) * gaussianPDFReal m 1 (x.1 1)) *
          ENNReal.ofReal (gaussianPDFReal m 1 (x.2 0) * gaussianPDFReal m 1 (x.2 1)) := by
    intro x
    unfold gaussian4DPDF
    exact ENNReal.ofReal_mul
      (mul_nonneg (gaussianPDFReal_nonneg m 1 _) (gaussianPDFReal_nonneg m 1 _))
  simp_rw [hSplit]
  change ∫⁻ x : (Fin 2 → ℝ) × (Fin 2 → ℝ), _ ∂((volume : Measure (Fin 2 → ℝ)).prod volume) = 1
  rw [lintegral_prod_mul hm2.aemeasurable hm2.aemeasurable, lintegral_gaussian2D_eq_one m, mul_one]

private lemma isProbabilityMeasure_gaussian4DMixture {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    IsProbabilityMeasure
      (volume.withDensity (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        ENNReal.ofReal (a * gaussian4DPDF 0 x + b * gaussian4DPDF 1 x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hLin : ∀ x : (Fin 2 → ℝ) × (Fin 2 → ℝ),
      ENNReal.ofReal (a * gaussian4DPDF 0 x + b * gaussian4DPDF 1 x) =
        ENNReal.ofReal a * ENNReal.ofReal (gaussian4DPDF 0 x) +
          ENNReal.ofReal b * ENNReal.ofReal (gaussian4DPDF 1 x) := by
    intro x
    have h0 := (gaussian4DPDF_pos 0 x).le
    have h1 := (gaussian4DPDF_pos 1 x).le
    rw [ENNReal.ofReal_add (mul_nonneg ha h0) (mul_nonneg hb h1),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  simp_rw [hLin]
  rw [lintegral_add_left
      ((measurable_gaussian4DPDF 0).ennreal_ofReal.const_mul _),
    lintegral_const_mul _ (measurable_gaussian4DPDF 0).ennreal_ofReal,
    lintegral_const_mul _ (measurable_gaussian4DPDF 1).ennreal_ofReal,
    lintegral_gaussian4DPDF_eq_one 0, lintegral_gaussian4DPDF_eq_one 1,
    mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private lemma gaussian4DPDF_one_lt_zero_at_origin :
    gaussian4DPDF 1 (0, 0) < gaussian4DPDF 0 (0, 0) := by
  have h1d : gaussianPDFReal 1 1 0 < gaussianPDFReal 0 1 0 := by
    simp only [gaussianPDFReal]
    have hexp : Real.exp (-((0 - 1 : ℝ) ^ 2) / (2 * (1 : ℝ≥0))) <
        Real.exp (-((0 - 0 : ℝ) ^ 2) / (2 * (1 : ℝ≥0))) := by
      apply Real.exp_lt_exp.mpr
      norm_num
    have hc : (0 : ℝ) < (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by positivity
    exact mul_lt_mul_of_pos_left hexp hc
  have hp1 : 0 < gaussianPDFReal 1 1 0 := gaussianPDFReal_pos 1 1 0 one_ne_zero
  unfold gaussian4DPDF
  dsimp only [Pi.zero_apply]
  have hSq : gaussianPDFReal 1 1 0 * gaussianPDFReal 1 1 0 <
      gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 0 :=
    mul_lt_mul'' h1d h1d hp1.le hp1.le
  exact mul_lt_mul'' hSq hSq (by positivity) (by positivity)

/-- Unconditional non-degenerate joint-hypothesis witness for `thm_cvg_alpha` on distinct smooth
4-dimensional Gaussian-mixture distributions (`n = 2`, `d = 2`, `N = 10`, `α = 4 / 5`,
`w̲ = 1 / 2`, `w̄ = 3 / 2`) with non-constant heteroscedastic predictors. -/
theorem exists_thm_cvg_alpha_witness :
    ∃ (p q wHat : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
      (fHat hHat : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      let P := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
      let Q := volume.withDensity (fun x ↦ ENNReal.ofReal (q x))
      (∀ x, 0 < p x) ∧ Measurable p ∧ (∀ x, 0 < q x) ∧ Measurable q ∧
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ p ≠ q ∧
      Measurable fHat ∧ Measurable hHat ∧ (∀ z k, 0 < hHat z k) ∧
      (∀ x, wHat x = densityRatio q p x) ∧
      IsUniformlyBoundedRatio (1 / 2) (3 / 2) wHat ∧
      |((Measure.pi fun _ : Fin 10 ↦ P).prod Q).real
          {sample | sample.2.1 ∈
            oodBoxUncertaintySet (4 / 5) wHat fHat hHat sample.1 sample.2.2} - 4 / 5| ≤
        3 / 11 := by
  let p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * gaussian4DPDF 0 x + (1 / 2 : ℝ) * gaussian4DPDF 1 x
  let q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
    fun x ↦ (1 / 4 : ℝ) * gaussian4DPDF 0 x + (3 / 4 : ℝ) * gaussian4DPDF 1 x
  let wHat : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ := densityRatio q p
  let fHat : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
  let hHat : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z k ↦ 1 + (z k) ^ 2
  have hp_pos : ∀ x, 0 < p x := fun x ↦ by
    have h0 := gaussian4DPDF_pos 0 x; have h1 := gaussian4DPDF_pos 1 x
    dsimp only [p]; positivity
  have hq_pos : ∀ x, 0 < q x := fun x ↦ by
    have h0 := gaussian4DPDF_pos 0 x; have h1 := gaussian4DPDF_pos 1 x
    dsimp only [q]; positivity
  have hp_meas : Measurable p :=
    ((measurable_gaussian4DPDF 0).const_mul _).add ((measurable_gaussian4DPDF 1).const_mul _)
  have hq_meas : Measurable q :=
    ((measurable_gaussian4DPDF 0).const_mul _).add ((measurable_gaussian4DPDF 1).const_mul _)
  have hP_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) :=
    isProbabilityMeasure_gaussian4DMixture (by norm_num) (by norm_num) (by norm_num)
  have hQ_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
    isProbabilityMeasure_gaussian4DMixture (by norm_num) (by norm_num) (by norm_num)
  have hp_ne_q : p ≠ q := by
    intro hEq
    have hAt0 := congrFun hEq (0, 0)
    have hlt := gaussian4DPDF_one_lt_zero_at_origin
    dsimp only [p, q] at hAt0
    linarith
  have hh_meas : Measurable hHat :=
    Measurable.of_eval fun k ↦ measurable_const.add ((measurable_pi_apply k).pow_const 2)
  have hh_pos : ∀ z k, 0 < hHat z k := fun z k ↦ by dsimp only [hHat]; positivity
  have hw_bdd : IsUniformlyBoundedRatio (1 / 2) (3 / 2) wHat := by
    refine isUniformlyBoundedRatio_iff.mpr ⟨by norm_num, by norm_num, fun x ↦ ?_⟩
    have h0 := gaussian4DPDF_pos 0 x; have h1 := gaussian4DPDF_pos 1 x
    have hpx := hp_pos x
    dsimp only [wHat]
    rw [densityRatio_apply]
    dsimp only [p, q] at hpx ⊢
    exact ⟨(le_div_iff₀ hpx).mpr (by linarith), (div_le_iff₀ hpx).mpr (by linarith)⟩
  have hCov := thm_cvg_alpha (α := 4 / 5) (by norm_num) (by norm_num) 10
    hp_pos hp_meas (fun x ↦ (hq_pos x).le) hq_meas hP_prob hQ_prob
    measurable_id hh_meas hh_pos (fun _ ↦ rfl) hw_bdd
  dsimp only at hCov
  have hCov' : |((Measure.pi fun _ : Fin 10 ↦
        volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).prod
        (volume.withDensity (fun x ↦ ENNReal.ofReal (q x)))).real
        {sample | sample.2.1 ∈
          oodBoxUncertaintySet (4 / 5) wHat fHat hHat sample.1 sample.2.2} - 4 / 5| ≤
      3 / 11 :=
    hCov.trans (by norm_num)
  exact ⟨p, q, wHat, fHat, hHat, hp_pos, hp_meas, hq_pos, hq_meas, hP_prob, hQ_prob,
    hp_ne_q, measurable_id, hh_meas, hh_pos, fun _ ↦ rfl, hw_bdd, hCov'⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `coro_guarantee` under imperfect
density-ratio estimation (`wHat ≠ densityRatio q p`) on 4-dimensional continuous distributions. -/
theorem exists_coro_guarantee_witness :
    ∃ (p q wHat : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
      (fHat hHat : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
      let P := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
      let Q := volume.withDensity (fun x ↦ ENNReal.ofReal (q x))
      let Qhat := volume.withDensity (fun x ↦ ENNReal.ofReal (approxTestDensity volume wHat p x))
      (∀ x, 0 < p x) ∧ Measurable p ∧ (∀ x, 0 < q x) ∧ Measurable q ∧
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ p ≠ q ∧ wHat ≠ densityRatio q p ∧
      Measurable fHat ∧ Measurable hHat ∧ (∀ z k, 0 < hHat z k) ∧
      Measurable wHat ∧ IsUniformlyBoundedRatio (2 / 3) (4 / 3) wHat ∧
      |((Measure.pi fun _ : Fin 10 ↦ P).prod Q).real
          {sample | sample.2.1 ∈
            oodBoxUncertaintySet (4 / 5) wHat fHat hHat sample.1 sample.2.2} - 4 / 5| ≤
        2 / 11 + tvDist Q Qhat / 2 := by
  let p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
    fun x ↦ (1 / 2 : ℝ) * gaussian4DPDF 0 x + (1 / 2 : ℝ) * gaussian4DPDF 1 x
  let q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
    fun x ↦ (1 / 4 : ℝ) * gaussian4DPDF 0 x + (3 / 4 : ℝ) * gaussian4DPDF 1 x
  let wHat : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ :=
    fun x ↦ max (2 / 3 : ℝ) (min (4 / 3 : ℝ) (1 + (x.2 0) / (1 + (x.2 0) ^ 2)))
  let fHat : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
  let hHat : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z k ↦ 1 + (z k) ^ 2
  have hp_pos : ∀ x, 0 < p x := fun x ↦ by
    have h0 := gaussian4DPDF_pos 0 x; have h1 := gaussian4DPDF_pos 1 x
    dsimp only [p]; positivity
  have hq_pos : ∀ x, 0 < q x := fun x ↦ by
    have h0 := gaussian4DPDF_pos 0 x; have h1 := gaussian4DPDF_pos 1 x
    dsimp only [q]; positivity
  have hp_meas : Measurable p :=
    ((measurable_gaussian4DPDF 0).const_mul _).add ((measurable_gaussian4DPDF 1).const_mul _)
  have hq_meas : Measurable q :=
    ((measurable_gaussian4DPDF 0).const_mul _).add ((measurable_gaussian4DPDF 1).const_mul _)
  have hP_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) :=
    isProbabilityMeasure_gaussian4DMixture (by norm_num) (by norm_num) (by norm_num)
  have hQ_prob : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (q x))) :=
    isProbabilityMeasure_gaussian4DMixture (by norm_num) (by norm_num) (by norm_num)
  have hlt0 := gaussian4DPDF_one_lt_zero_at_origin
  have hp_ne_q : p ≠ q := by
    intro hEq
    have hAt0 := congrFun hEq (0, 0)
    dsimp only [p, q] at hAt0
    linarith
  have hw_meas : Measurable wHat := by
    have hSub : Measurable (fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
        1 + (x.2 0) / (1 + (x.2 0) ^ 2)) :=
      measurable_const.add (((measurable_pi_apply 0).comp measurable_snd).div
        (measurable_const.add (((measurable_pi_apply 0).comp measurable_snd).pow_const 2)))
    exact measurable_const.max (measurable_const.min hSub)
  have hw_bdd : IsUniformlyBoundedRatio (2 / 3) (4 / 3) wHat :=
    isUniformlyBoundedRatio_max_min (by norm_num) (by norm_num) _
  have hw_ne : wHat ≠ densityRatio q p := by
    intro hEq
    have hAt0 := congrFun hEq (0, 0)
    have hw0 : wHat (0, 0) = 1 := by
      dsimp only [wHat, Pi.zero_apply]
      norm_num
    rw [hw0, densityRatio_apply] at hAt0
    have hqp0 : q (0, 0) = 1 * p (0, 0) :=
      (div_eq_iff (hp_pos (0, 0)).ne').mp hAt0.symm
    dsimp only [p, q] at hqp0
    linarith
  have hh_meas : Measurable hHat :=
    Measurable.of_eval fun k ↦ measurable_const.add ((measurable_pi_apply k).pow_const 2)
  have hh_pos : ∀ z k, 0 < hHat z k := fun z k ↦ by dsimp only [hHat]; positivity
  have hCor := coro_guarantee (α := 4 / 5) (by norm_num) (by norm_num) 10
    hp_pos hp_meas (fun x ↦ (hq_pos x).le) hq_meas hP_prob hQ_prob
    measurable_id hh_meas hh_pos hw_meas hw_bdd
  dsimp only at hCor
  have hCor' : |((Measure.pi fun _ : Fin 10 ↦
        volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).prod
        (volume.withDensity (fun x ↦ ENNReal.ofReal (q x)))).real
        {sample | sample.2.1 ∈
          oodBoxUncertaintySet (4 / 5) wHat fHat hHat sample.1 sample.2.2} - 4 / 5| ≤
      2 / 11 + tvDist (volume.withDensity (fun x ↦ ENNReal.ofReal (q x)))
        (volume.withDensity (fun x ↦ ENNReal.ofReal (approxTestDensity volume wHat p x))) / 2 :=
    hCor.trans (by norm_num)
  exact ⟨p, q, wHat, fHat, hHat, hp_pos, hp_meas, hq_pos, hq_meas, hP_prob, hQ_prob,
    hp_ne_q, hw_ne, measurable_id, hh_meas, hh_pos, hw_meas, hw_bdd, hCor'⟩

end Witnesses

end Papers.arxiv_2410_14899
