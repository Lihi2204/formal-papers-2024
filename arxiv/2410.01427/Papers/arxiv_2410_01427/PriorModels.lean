module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Regularized e-processes:
   Anytime valid inference with knowledge-based efficiency gains", arXiv:2410.01427 (v4),
   https://arxiv.org/abs/2410.01427, DOI: https://doi.org/10.3150/25-bej1939. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Statistics.Robust.Contamination
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_01427.Regularizer

import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Gaussian Surprise Contours, Non-Possibilistic Regularizers, and Moment/Tail Contours

Gaussian surprise possibility contours, finite universal regularizers, linear
$\varepsilon$-contamination credal models (`ProbabilityTheory.contaminationNeighborhood`), Walley
constant-odds-ratio regularizers, and moment and tail-probability possibility contours
(`arXiv:2410.01427v4`).

## Main declarations

- `Papers.arxiv_2410_01427.gaussianSurpriseContour`,
  `Papers.arxiv_2410_01427.probToPossContour_neg_sq_gaussianReal_eq`,
  `Papers.arxiv_2410_01427.probToPossContour_gaussianPDFReal_eq`.
- `Papers.arxiv_2410_01427.finiteUniversalRegularizer`,
  `Papers.arxiv_2410_01427.isRegularizer_finiteUniversalRegularizer`,
  `Papers.arxiv_2410_01427.iSup_lintegral_contaminationNeighborhood`,
  `Papers.arxiv_2410_01427.isRegularizer_contaminationNeighborhood_iff`,
  `Papers.arxiv_2410_01427.constOddsLowerProb`, `Papers.arxiv_2410_01427.constOddsUpperProb`,
  `Papers.arxiv_2410_01427.constOdds_ratio_eq_sq`,
  `Papers.arxiv_2410_01427.exists_bool_counterexample_constOdds_literal_denom`,
  `Papers.arxiv_2410_01427.existsUnique_constOdds_root`.
- `Papers.arxiv_2410_01427.momentPossContour`,
  `Papers.arxiv_2410_01427.momentCredal_subset_possCredalSet_momentPossContour`,
  `Papers.arxiv_2410_01427.tailPossContour`,
  `Papers.arxiv_2410_01427.mem_possCredalSet_tailPossContour_iff`.

## Source correspondence

Reference: `imeval.tex` (`arXiv:2410.01427v4`):
- `\label{SS:gains}`, `\label{re:prob.to.poss}`: `gaussianSurpriseContour`,
  `probToPossContour_neg_sq_gaussianReal_eq`, `probToPossContour_gaussianPDFReal_eq`.
- `\label{A:other}`: `finiteUniversalRegularizer`, `isRegularizer_finiteUniversalRegularizer`,
  `iSup_lintegral_contaminationNeighborhood`, `isRegularizer_contaminationNeighborhood_iff`,
  `constOddsLowerProb`, `constOddsUpperProb`, `constOdds_ratio_eq_sq`,
  `exists_bool_counterexample_constOdds_literal_denom`, `existsUnique_constOdds_root`.
- `\label{S:emp.efficiency}`: `momentPossContour`,
  `momentCredal_subset_possCredalSet_momentPossContour`, `tailPossContour`,
  `mem_possCredalSet_tailPossContour_iff`.

## Formalization notes

See `Papers/arxiv_2410_01427/README.md` (`## Formalization Notes`): Section 2.3 threshold-7
contour lower/upper probabilities, Appendix C Walley constant-odds-ratio upper-probability
denominator (`exists_bool_counterexample_constOdds_literal_denom` and `constOddsUpperProb`) and
off-support contamination ceiling (`exists_bool_counterexample_contamination_offSupport_bound`),
and Appendix E Markov moment contour weak-$L^1$ characterization and outer-envelope minimality.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_01427

/-! ### 5. Gaussian surprise contour, non-possibilistic regularizers, and moment/tail contours -/

section GaussianSurpriseAndAppendices

/-- **Gaussian surprise possibility contour**
`q_K(θ) = Real.regularizedUpperGamma (1 / 2) (θ ^ 2 / (2 * K))`. -/
noncomputable def gaussianSurpriseContour (K θ : ℝ) : ℝ :=
  Real.regularizedUpperGamma (1 / 2) (θ ^ 2 / (2 * K))
/-- Function-level unfolding of `gaussianSurpriseContour`. -/
theorem gaussianSurpriseContour_def (K : ℝ) :
    gaussianSurpriseContour K =
      fun θ ↦ Real.regularizedUpperGamma (1 / 2) (θ ^ 2 / (2 * K)) := by rfl
/-- Pointwise evaluation of `gaussianSurpriseContour`. -/
@[simp, grind =] theorem gaussianSurpriseContour_apply (K θ : ℝ) :
    gaussianSurpriseContour K θ = Real.regularizedUpperGamma (1 / 2) (θ ^ 2 / (2 * K)) := by rfl
/-- Normalization `gaussianSurpriseContour K 0 = 1`. -/
theorem gaussianSurpriseContour_zero (K : ℝ) : gaussianSurpriseContour K 0 = 1 := by
  rw [gaussianSurpriseContour_apply, zero_pow two_ne_zero, zero_div,
    Real.regularizedUpperGamma_zero_right (by norm_num)]
/-- Continuity of `gaussianSurpriseContour K`. -/
theorem continuous_gaussianSurpriseContour (K : ℝ) : Continuous (gaussianSurpriseContour K) :=
  (Real.continuous_regularizedUpperGamma (1 / 2)).comp ((continuous_pow 2).div_const (2 * K))
/-- Borel measurability of `gaussianSurpriseContour K`. -/
theorem measurable_gaussianSurpriseContour (K : ℝ) : Measurable (gaussianSurpriseContour K) :=
  (continuous_gaussianSurpriseContour K).measurable
/-- `gaussianSurpriseContour K` is a sub-possibility contour. -/
theorem isSubPossibilityContour_gaussianSurpriseContour (K : ℝ) :
    IsSubPossibilityContour (gaussianSurpriseContour K) := fun _ ↦
  ⟨Real.regularizedUpperGamma_nonneg _ _, Real.regularizedUpperGamma_le_one _ _⟩
/-- `gaussianSurpriseContour K` is a normalized possibility contour on `ℝ`. -/
theorem isNormalPossibilityContour_gaussianSurpriseContour (K : ℝ) :
    IsNormalPossibilityContour (gaussianSurpriseContour K) :=
  isNormalPossibilityContour_of_eq_one (isSubPossibilityContour_gaussianSurpriseContour K)
    (gaussianSurpriseContour_zero K)

/-- **Probability-to-Possibility Identity (`-y²` score)**: for `0 < K`, `gaussianSurpriseContour K`
equals `probToPossContour (gaussianReal 0 ⟨K, hK.le⟩) (fun y ↦ -y ^ 2)`. -/
theorem probToPossContour_neg_sq_gaussianReal_eq {K : ℝ} (hK : 0 < K) (θ : ℝ) :
    probToPossContour (gaussianReal 0 (⟨K, hK.le⟩ : ℝ≥0)) (fun y : ℝ ↦ -y ^ 2) θ =
      gaussianSurpriseContour K θ := by
  let v : ℝ≥0 := ⟨K, hK.le⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp hK.ne'
  have : IsProbabilityMeasure (gaussianReal 0 v) := instIsProbabilityMeasureGaussianReal 0 v
  change probToPossContour (gaussianReal 0 v) (fun y : ℝ ↦ -y ^ 2) θ = gaussianSurpriseContour K θ
  rw [probToPossContour_apply, gaussianSurpriseContour_apply]
  have hset : {y : ℝ | -y ^ 2 ≤ -θ ^ 2} = (Ioo (-|θ|) |θ|)ᶜ := by
    ext y; simp only [mem_ofPred_eq, neg_le_neg_iff, sq_le_sq, mem_compl_iff, mem_Ioo,
      ← abs_lt, not_lt]
  rw [hset, probReal_compl_eq_one_sub measurableSet_Ioo,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv
      (neg_le_self (abs_nonneg θ)) Subset.rfl Ioo_subset_Icc_self,
    TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  have hsimpl : ((|θ| - 0) / √(v : ℝ)) / √2 = |θ| / √(2 * K) := by
    change ((|θ| - 0) / √K) / √2 = |θ| / √(2 * K)
    rw [sub_zero, div_div, ← Real.sqrt_mul hK.le, mul_comm K 2]
  have hsimpl_neg : ((-|θ| - 0) / √(v : ℝ)) / √2 = -(|θ| / √(2 * K)) := by
    change ((-|θ| - 0) / √K) / √2 = -(|θ| / √(2 * K))
    rw [sub_zero, neg_div, neg_div, div_div, ← Real.sqrt_mul hK.le, mul_comm K 2]
  rw [hsimpl, hsimpl_neg, TauCeti.Real.erf_neg,
    show (1 + TauCeti.Real.erf (|θ| / √(2 * K))) / 2 -
        (1 + -TauCeti.Real.erf (|θ| / √(2 * K))) / 2 =
      TauCeti.Real.erf (|θ| / √(2 * K)) by ring,
    TauCeti.Real.erf_eq_regularizedGamma_half_sq (by positivity),
    div_pow, sq_abs, Real.sq_sqrt (by positivity : 0 ≤ 2 * K),
    Real.regularizedUpperGamma_eq_one_sub (by norm_num)]

/-- **Probability-to-Possibility Identity (Gaussian density score)**: for `0 < K`,
`gaussianSurpriseContour K` equals `probToPossContour (gaussianReal 0 ⟨K, hK.le⟩) (gaussianPDFReal
0 ⟨K, hK.le⟩)`. -/
theorem probToPossContour_gaussianPDFReal_eq {K : ℝ} (hK : 0 < K) (θ : ℝ) :
    probToPossContour (gaussianReal 0 (⟨K, hK.le⟩ : ℝ≥0))
      (gaussianPDFReal 0 (⟨K, hK.le⟩ : ℝ≥0)) θ = gaussianSurpriseContour K θ := by
  let v : ℝ≥0 := ⟨K, hK.le⟩
  rw [← probToPossContour_neg_sq_gaussianReal_eq hK θ, probToPossContour_apply,
    probToPossContour_apply]
  congr 1; ext y; simp only [mem_ofPred_eq]
  have h2K : (0 : ℝ) < 2 * (v : ℝ) := by change 0 < 2 * K; positivity
  have hpre : (0 : ℝ) < (√(2 * Real.pi * (v : ℝ)))⁻¹ := by
    change 0 < (√(2 * Real.pi * K))⁻¹; positivity
  change gaussianPDFReal 0 v y ≤ gaussianPDFReal 0 v θ ↔ -y ^ 2 ≤ -θ ^ 2
  rw [gaussianPDFReal_def]
  dsimp only
  rw [sub_zero, sub_zero, mul_le_mul_iff_right₀ hpre, Real.exp_le_exp,
    div_le_div_iff_of_pos_right h2K]

/-- `gaussianReal 0 ⟨K, hK.le⟩` lies in `possCredalSet (gaussianSurpriseContour K)`. -/
theorem gaussianReal_mem_possCredalSet_gaussianSurpriseContour {K : ℝ} (hK : 0 < K) :
    gaussianReal 0 (⟨K, hK.le⟩ : ℝ≥0) ∈ possCredalSet (gaussianSurpriseContour K) := by
  have : IsProbabilityMeasure (gaussianReal 0 (⟨K, hK.le⟩ : ℝ≥0)) :=
    instIsProbabilityMeasureGaussianReal 0 ⟨K, hK.le⟩
  have heq : gaussianSurpriseContour K =
      probToPossContour (gaussianReal 0 (⟨K, hK.le⟩ : ℝ≥0)) (fun y : ℝ ↦ -y ^ 2) :=
    funext fun θ ↦ (probToPossContour_neg_sq_gaussianReal_eq hK θ).symm
  rw [heq]
  exact mem_possCredalSet_probToPossContour (gaussianReal 0 (⟨K, hK.le⟩ : ℝ≥0))
    (measurable_id.pow_const 2).neg

/-- **Credal Minimality of `gaussianSurpriseContour K`** for `θ²`-antitone contours. -/
theorem possCredalSet_gaussianSurpriseContour_subset {K : ℝ} (hK : 0 < K) {q : ℝ → ℝ}
    (hcomon : ∀ θ₁ θ₂ : ℝ, θ₂ ^ 2 ≤ θ₁ ^ 2 → q θ₁ ≤ q θ₂) (hq : IsSubPossibilityContour q)
    (hmem : gaussianReal 0 (⟨K, hK.le⟩ : ℝ≥0) ∈ possCredalSet q) :
    possCredalSet (gaussianSurpriseContour K) ⊆ possCredalSet q := by
  have heq : gaussianSurpriseContour K =
      probToPossContour (gaussianReal 0 (⟨K, hK.le⟩ : ℝ≥0)) (fun y : ℝ ↦ -y ^ 2) :=
    funext fun θ ↦ (probToPossContour_neg_sq_gaussianReal_eq hK θ).symm
  rw [heq]
  exact possCredalSet_probToPossContour_subset (gaussianReal 0 (⟨K, hK.le⟩ : ℝ≥0))
    (measurable_id.pow_const 2).neg (fun θ₁ θ₂ h ↦ hcomon θ₁ θ₂ (neg_le_neg_iff.mp h)) hq hmem

section NonPossibilisticRegularizers
variable {Θ : Type*} [MeasurableSpace Θ]

/-- **Finite-`Θ` universal regularizer** `ρ_η(θ) = ENNReal.ofReal (η θ) / (⨆ Q ∈ 𝒬, Q {θ})`. -/
noncomputable def finiteUniversalRegularizer (𝒬 : Set (Measure Θ)) (η : Θ → ℝ) (θ : Θ) : ℝ≥0∞ :=
  ENNReal.ofReal (η θ) / (⨆ Q ∈ 𝒬, Q {θ})
/-- Function-level unfolding of `finiteUniversalRegularizer`. -/
theorem finiteUniversalRegularizer_def (𝒬 : Set (Measure Θ)) (η : Θ → ℝ) :
    finiteUniversalRegularizer 𝒬 η = fun θ ↦ ENNReal.ofReal (η θ) / (⨆ Q ∈ 𝒬, Q {θ}) := by rfl
/-- Pointwise evaluation of `finiteUniversalRegularizer`. -/
@[simp, grind =] theorem finiteUniversalRegularizer_apply (𝒬 : Set (Measure Θ)) (η : Θ → ℝ)
    (θ : Θ) : finiteUniversalRegularizer 𝒬 η θ = ENNReal.ofReal (η θ) / (⨆ Q ∈ 𝒬, Q {θ}) := by rfl

section FiniteCarrier
variable [Fintype Θ] [MeasurableSingletonClass Θ]

/-- On a finite measurable singleton space `Θ`, `finiteUniversalRegularizer 𝒬 η` is a valid
regularizer for any sub-probability mass function `η` (`0 ≤ η`, `∑ θ, η θ ≤ 1`). -/
theorem isRegularizer_finiteUniversalRegularizer (𝒬 : Set (Measure Θ)) {η : Θ → ℝ}
    (hη_nn : ∀ θ, 0 ≤ η θ) (hη_sum : ∑ θ, η θ ≤ 1) :
    IsRegularizer 𝒬 (finiteUniversalRegularizer 𝒬 η) := by
  rw [isRegularizer_iff]
  refine ⟨measurable_of_countable _, iSup₂_le fun Q hQ ↦ ?_⟩
  rw [lintegral_fintype]
  have hterm : ∀ θ : Θ, finiteUniversalRegularizer 𝒬 η θ * Q {θ} ≤ ENNReal.ofReal (η θ) := by
    intro θ; rw [finiteUniversalRegularizer_apply]
    let s : ℝ≥0∞ := ⨆ Q' ∈ 𝒬, Q' {θ}
    have hQs : Q {θ} ≤ s := le_biSup (fun Q' ↦ Q' {θ}) hQ
    rcases eq_or_ne (Q {θ}) 0 with h0 | hne0
    · simp [h0]
    · rcases eq_or_ne s ⊤ with htop | hne_top
      · simp [s, htop]
      · have hs0 : s ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hne0) hQs)
        exact (mul_le_mul_right hQs _).trans_eq (ENNReal.div_mul_cancel hs0 hne_top)
  calc ∑ θ : Θ, finiteUniversalRegularizer 𝒬 η θ * Q {θ}
      ≤ ∑ θ : Θ, ENNReal.ofReal (η θ) := Finset.sum_le_sum fun θ _ ↦ hterm θ
    _ = ENNReal.ofReal (∑ θ : Θ, η θ) := (ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ hη_nn θ).symm
    _ ≤ 1 := ENNReal.ofReal_le_one.mpr hη_sum
/-- Under a vacuous prior containing all point masses, `finiteUniversalRegularizer 𝒬 η ≤ 1`. -/
theorem finiteUniversalRegularizer_le_one_of_dirac_mem {𝒬 : Set (Measure Θ)}
    (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) (hdirac : ∀ θ, Measure.dirac θ ∈ 𝒬) {η : Θ → ℝ}
    (hη_nn : ∀ θ, 0 ≤ η θ) (hη_sum : ∑ θ, η θ ≤ 1) (θ : Θ) :
    finiteUniversalRegularizer 𝒬 η θ ≤ 1 :=
  ((isRegularizer_iff_le_one_of_dirac_mem hprob hdirac).mp
    (isRegularizer_finiteUniversalRegularizer 𝒬 hη_nn hη_sum)).2 θ
/-- On a singleton credal set `{Q₀}` of a finite space, `finiteUniversalRegularizer {Q₀} η` is
admissible when `∑ θ, η θ = 1` and `η` is supported on `{θ | Q₀ {θ} ≠ 0}`. -/
theorem isAdmissibleRegularizer_finiteUniversalRegularizer_singleton (Q₀ : Measure Θ)
    [IsFiniteMeasure Q₀] {η : Θ → ℝ} (hη_nn : ∀ θ, 0 ≤ η θ) (hη_sum : ∑ θ, η θ = 1)
    (hsupp : ∀ θ, η θ ≠ 0 → Q₀ {θ} ≠ 0) :
    IsAdmissibleRegularizer {Q₀} (finiteUniversalRegularizer {Q₀} η) := by
  rw [isAdmissibleRegularizer_iff]
  refine ⟨measurable_of_countable _, ?_⟩
  rw [iSup_singleton, lintegral_fintype]
  have hterm : ∀ θ : Θ,
      finiteUniversalRegularizer {Q₀} η θ * Q₀ {θ} = ENNReal.ofReal (η θ) := fun θ ↦ by
    rw [finiteUniversalRegularizer_apply, iSup_singleton]
    by_cases h0 : η θ = 0
    · simp [h0]
    · exact ENNReal.div_mul_cancel (hsupp θ h0) (measure_ne_top Q₀ {θ})
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ hη_nn θ, hη_sum, ENNReal.ofReal_one]

/-- **Singleton Credal Admissibility Characterization (`imeval.tex` App. C)**: on a finite
measurable singleton space `Θ`, every admissible regularizer `ρ` for `{Q₀}` coincides on
`{θ | Q₀ {θ} ≠ 0}` with `finiteUniversalRegularizer {Q₀} η` for the probability mass function
`η θ = (ρ θ * Q₀ {θ}).toReal`. -/
theorem exists_pmf_eq_of_isAdmissibleRegularizer_singleton {Q₀ : Measure Θ}
    [IsFiniteMeasure Q₀] {ρ : Θ → ℝ≥0∞} (hadm : IsAdmissibleRegularizer {Q₀} ρ) :
    ∃ η : Θ → ℝ, (∀ θ, 0 ≤ η θ) ∧ ∑ θ, η θ = 1 ∧
      ∀ θ, Q₀ {θ} ≠ 0 → finiteUniversalRegularizer {Q₀} η θ = ρ θ := by
  let η : Θ → ℝ := fun θ ↦ (ρ θ * Q₀ {θ}).toReal
  have hsum_enn : ∑ θ : Θ, ρ θ * Q₀ {θ} = 1 := by
    have h1 := hadm.iSup_lintegral_eq_one
    rwa [iSup_singleton, lintegral_fintype] at h1
  have hterm_ne_top : ∀ θ : Θ, ρ θ * Q₀ {θ} ≠ ⊤ := fun θ ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ θ)).trans_eq hsum_enn)
  refine ⟨η, fun _ ↦ ENNReal.toReal_nonneg, ?_, fun θ hQθ ↦ ?_⟩
  · have hsum_real := congrArg ENNReal.toReal hsum_enn
    rwa [ENNReal.toReal_sum (fun θ _ ↦ hterm_ne_top θ), ENNReal.toReal_one] at hsum_real
  · rw [finiteUniversalRegularizer_apply, iSup_singleton]
    dsimp only [η]
    rw [ENNReal.ofReal_toReal (hterm_ne_top θ)]
    have hρ_top : ρ θ ≠ ⊤ := fun htop ↦ hterm_ne_top θ (by rw [htop, ENNReal.top_mul hQθ])
    exact ENNReal.mul_div_cancel_right hQθ (measure_ne_top Q₀ {θ})

end FiniteCarrier

/-- **Upper Expectation of Huber's `ε`-Contamination Neighborhood**: for a probability measure
`Q_cen`, `ε ∈ [0, 1]`, and measurable `ρ : Θ → ℝ≥0∞`,
`⨆ Q ∈ contaminationNeighborhood ε Q_cen, ∫⁻ θ, ρ θ ∂Q =
  ENNReal.ofReal (1 - ε) * ∫⁻ θ, ρ θ ∂Q_cen + ENNReal.ofReal ε * ⨆ θ, ρ θ`. -/
theorem iSup_lintegral_contaminationNeighborhood (Q_cen : Measure Θ) [IsProbabilityMeasure Q_cen]
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) {ρ : Θ → ℝ≥0∞} (hρ : Measurable ρ) :
    (⨆ Q ∈ contaminationNeighborhood ε Q_cen, ∫⁻ θ, ρ θ ∂Q) =
      ENNReal.ofReal (1 - ε) * ∫⁻ θ, ρ θ ∂Q_cen + ENNReal.ofReal ε * ⨆ θ, ρ θ := by
  have : Nonempty Θ := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := Q_cen)
    rw [eq_empty_of_isEmpty (univ : Set Θ), measure_empty] at h1; exact zero_ne_one h1
  apply le_antisymm
  · refine iSup₂_le fun Q hQ ↦ ?_
    obtain ⟨_, P, hP, rfl⟩ := mem_contaminationNeighborhood_iff.mp hQ
    simp only [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    gcongr; exact (lintegral_mono fun θ ↦ le_iSup ρ θ).trans_eq (by simp)
  · have hpt : ∀ θ : Θ, ENNReal.ofReal (1 - ε) * ∫⁻ x, ρ x ∂Q_cen + ENNReal.ofReal ε * ρ θ ≤
        ⨆ Q ∈ contaminationNeighborhood ε Q_cen, ∫⁻ x, ρ x ∂Q := fun θ ↦ by
      let Qθ : Measure Θ :=
        ENNReal.ofReal (1 - ε) • Q_cen + ENNReal.ofReal ε • Measure.dirac θ
      have hprobQθ : IsProbabilityMeasure Qθ := ⟨by
        simp only [Qθ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε.2) hε.1, sub_add_cancel, ENNReal.ofReal_one]⟩
      have hmem : Qθ ∈ contaminationNeighborhood ε Q_cen :=
        mem_contaminationNeighborhood_iff.mpr ⟨hprobQθ, Measure.dirac θ, inferInstance, rfl⟩
      have heval : ∫⁻ x, ρ x ∂Qθ =
          ENNReal.ofReal (1 - ε) * ∫⁻ x, ρ x ∂Q_cen + ENNReal.ofReal ε * ρ θ := by
        simp [Qθ, lintegral_dirac' θ hρ]
      exact heval ▸ le_biSup (fun Q ↦ ∫⁻ x, ρ x ∂Q) hmem
    calc ENNReal.ofReal (1 - ε) * ∫⁻ x, ρ x ∂Q_cen + ENNReal.ofReal ε * ⨆ θ, ρ θ
        = ENNReal.ofReal (1 - ε) * ∫⁻ x, ρ x ∂Q_cen + ⨆ θ, ENNReal.ofReal ε * ρ θ := by
          rw [ENNReal.mul_iSup]
      _ = ⨆ θ, (ENNReal.ofReal (1 - ε) * ∫⁻ x, ρ x ∂Q_cen + ENNReal.ofReal ε * ρ θ) := by
          rw [ENNReal.add_iSup]
      _ ≤ ⨆ Q ∈ contaminationNeighborhood ε Q_cen, ∫⁻ x, ρ x ∂Q := iSup_le hpt
/-- Characterization of `IsRegularizer (contaminationNeighborhood ε Q_cen) ρ` for `ε ∈ [0, 1]`. -/
theorem isRegularizer_contaminationNeighborhood_iff (Q_cen : Measure Θ)
    [IsProbabilityMeasure Q_cen] {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) {ρ : Θ → ℝ≥0∞} :
    IsRegularizer (contaminationNeighborhood ε Q_cen) ρ ↔
      Measurable ρ ∧
        ENNReal.ofReal (1 - ε) * ∫⁻ θ, ρ θ ∂Q_cen + ENNReal.ofReal ε * ⨆ θ, ρ θ ≤ 1 := by
  rw [isRegularizer_iff]
  exact and_congr_right fun hm ↦ by rw [iSup_lintegral_contaminationNeighborhood Q_cen hε hm]

/-- **Sharp Off-Support Contamination Regularizer (`imeval.tex` App. C, line 1372)**: if `Q_cen`
is supported on `S` (`Q_cen Sᶜ = 0`) with `(Sᶜ).Nonempty`, `∫⁻ θ, ρ₀ θ ∂Q_cen = ENNReal.ofReal m`
(`0 ≤ m ≤ 1`), and `∀ θ ∈ S, ρ₀ θ ≤ ENNReal.ofReal ((1 - (1 - ε) * m) / ε)` for `ε ∈ (0, 1)`, then
setting `ρ = (1 - (1 - ε) * m) / ε` on `Sᶜ` yields an admissible regularizer for
`contaminationNeighborhood ε Q_cen`, whereas the literal expression `ε⁻¹ * (1 - ε) * m` fails at
`(ε, m) = (1 / 4, 1)` on `Bool`. -/
theorem exists_bool_counterexample_contamination_offSupport_bound :
    (∀ {S : Set Bool} {Q_cen : Measure Bool} [IsProbabilityMeasure Q_cen]
      {ε m : ℝ} {ρ₀ : Bool → ℝ≥0∞},
      Q_cen Sᶜ = 0 → Sᶜ.Nonempty → ε ∈ Ioo (0 : ℝ) 1 → m ∈ Icc (0 : ℝ) 1 →
      ∫⁻ θ, ρ₀ θ ∂Q_cen = ENNReal.ofReal m →
      (∀ θ ∈ S, ρ₀ θ ≤ ENNReal.ofReal ((1 - (1 - ε) * m) / ε)) →
      IsAdmissibleRegularizer (contaminationNeighborhood ε Q_cen)
        (fun θ ↦ S.indicator ρ₀ θ +
          Sᶜ.indicator (fun _ ↦ ENNReal.ofReal ((1 - (1 - ε) * m) / ε)) θ)) ∧
    (let Q_cen : Measure Bool := Measure.dirac true
     let ε : ℝ := 1 / 4
     let m : ℝ := 1
     let ρ_lit : Bool → ℝ≥0∞ := fun b ↦
       if b then 1 else ENNReal.ofReal (ε⁻¹ * (1 - ε) * m)
     IsProbabilityMeasure Q_cen ∧ Q_cen ({true} : Set Bool)ᶜ = 0 ∧
       ∫⁻ θ, ρ_lit θ ∂Q_cen = ENNReal.ofReal m ∧
       1 < (⨆ Q ∈ contaminationNeighborhood ε Q_cen, ∫⁻ θ, ρ_lit θ ∂Q) ∧
       ¬ IsRegularizer (contaminationNeighborhood ε Q_cen) ρ_lit) := by
  refine ⟨?_, ?_⟩
  · intro S Q_cen _ ε m ρ₀ hSc hSc_ne hε hm hint hbd
    let M : ℝ := (1 - (1 - ε) * m) / ε
    have hM_nn : 0 ≤ M := div_nonneg (by nlinarith [hε.1, hε.2, hm.1, hm.2]) hε.1.le
    let ρ : Bool → ℝ≥0∞ := fun θ ↦ S.indicator ρ₀ θ + Sᶜ.indicator (fun _ ↦ ENNReal.ofReal M) θ
    rw [isAdmissibleRegularizer_iff]
    refine ⟨measurable_of_countable _, ?_⟩
    rw [iSup_lintegral_contaminationNeighborhood Q_cen ⟨hε.1.le, hε.2.le⟩
      (measurable_of_countable _)]
    have hae : ρ =ᵐ[Q_cen] ρ₀ := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun θ hθ ↦ ?_) hSc
      by_contra hmem
      have hmemS : θ ∈ S := not_not.mp hmem
      have heq : ρ θ = ρ₀ θ := by
        dsimp only [ρ]
        rw [Set.indicator_of_mem hmemS, Set.indicator_of_notMem hmem, add_zero]
      exact hθ heq
    rw [lintegral_congr_ae hae, hint]
    obtain ⟨θ₀, hθ₀⟩ := hSc_ne
    have hθ₀_not : θ₀ ∉ S := hθ₀
    have hsup : (⨆ θ : Bool, ρ θ) = ENNReal.ofReal M := by
      refine le_antisymm (iSup_le fun θ ↦ ?_) ?_
      · by_cases h : θ ∈ S
        · have heq : ρ θ = ρ₀ θ := by
            dsimp only [ρ]
            rw [Set.indicator_of_mem h, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h),
              add_zero]
          exact heq ▸ hbd θ h
        · have heq : ρ θ = ENNReal.ofReal M := by
            simp [ρ, Set.indicator_of_notMem h, show θ ∈ Sᶜ from h]
          exact heq.le
      · have heq : ρ θ₀ = ENNReal.ofReal M := by
          simp [ρ, Set.indicator_of_notMem hθ₀_not, show θ₀ ∈ Sᶜ from hθ₀]
        exact heq ▸ le_iSup ρ θ₀
    rw [hsup, ← ENNReal.ofReal_mul (sub_nonneg.mpr hε.2.le), ← ENNReal.ofReal_mul hε.1.le,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hε.2.le) hm.1) (mul_nonneg hε.1.le hM_nn)]
    have hlin : (1 - ε) * m + ε * M = 1 := by
      dsimp only [M]; field_simp [hε.1.ne']; ring
    rw [hlin, ENNReal.ofReal_one]
  · dsimp only
    have hSc : (Measure.dirac true : Measure Bool) ({true} : Set Bool)ᶜ = 0 := by simp
    have hint : (∫⁻ θ : Bool, (if θ then (1 : ℝ≥0∞)
        else ENNReal.ofReal ((1 / 4 : ℝ)⁻¹ * (1 - 1 / 4) * 1)) ∂Measure.dirac true) =
        ENNReal.ofReal 1 := by simp
    have hsup_val : (⨆ Q ∈ contaminationNeighborhood (1 / 4) (Measure.dirac true),
        ∫⁻ θ : Bool, (if θ then (1 : ℝ≥0∞)
          else ENNReal.ofReal ((1 / 4 : ℝ)⁻¹ * (1 - 1 / 4) * 1)) ∂Q) =
        ENNReal.ofReal (3 / 2) := by
      rw [iSup_lintegral_contaminationNeighborhood (Measure.dirac true) ⟨by norm_num, by norm_num⟩
        (measurable_of_countable _), hint, iSup_bool_eq]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hmax : max 1 (ENNReal.ofReal ((1 / 4 : ℝ)⁻¹ * (1 - 1 / 4) * 1)) = ENNReal.ofReal 3 := by
        rw [show (1 / 4 : ℝ)⁻¹ * (1 - 1 / 4) * 1 = 3 by norm_num,
          max_eq_right (ENNReal.one_le_ofReal.mpr (by norm_num))]
      rw [hmax, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hgt1 : (1 : ℝ≥0∞) < ENNReal.ofReal (3 / 2) := ENNReal.one_lt_ofReal.mpr (by norm_num)
    refine ⟨inferInstance, hSc, hint, hsup_val ▸ hgt1, fun hreg ↦ ?_⟩
    exact not_lt_of_ge (hsup_val ▸ hreg.iSup_lintegral_le_one) hgt1
/-- **Walley constant-odds-ratio lower probability**
`underline Q(H) = (1 - τ) * Q_cen.real H / (1 - τ * Q_cen.real H)`. -/
noncomputable def constOddsLowerProb (Q_cen : Measure Θ) (τ : ℝ) (H : Set Θ) : ℝ :=
  (1 - τ) * Q_cen.real H / (1 - τ * Q_cen.real H)
/-- Function-level unfolding of `constOddsLowerProb`. -/
theorem constOddsLowerProb_def (Q_cen : Measure Θ) (τ : ℝ) :
    constOddsLowerProb Q_cen τ = fun H ↦ (1 - τ) * Q_cen.real H / (1 - τ * Q_cen.real H) := by rfl
/-- Pointwise evaluation of `constOddsLowerProb`. -/
@[simp, grind =] theorem constOddsLowerProb_apply (Q_cen : Measure Θ) (τ : ℝ) (H : Set Θ) :
    constOddsLowerProb Q_cen τ H = (1 - τ) * Q_cen.real H / (1 - τ * Q_cen.real H) := by rfl
/-- **Walley constant-odds-ratio upper probability**
`overline Q(H) = Q_cen.real H / (1 - τ * Q_cen.real Hᶜ)`. -/
noncomputable def constOddsUpperProb (Q_cen : Measure Θ) (τ : ℝ) (H : Set Θ) : ℝ :=
  Q_cen.real H / (1 - τ * Q_cen.real Hᶜ)
/-- Function-level unfolding of `constOddsUpperProb`. -/
theorem constOddsUpperProb_def (Q_cen : Measure Θ) (τ : ℝ) :
    constOddsUpperProb Q_cen τ = fun H ↦ Q_cen.real H / (1 - τ * Q_cen.real Hᶜ) := by rfl
/-- Pointwise evaluation of `constOddsUpperProb`. -/
@[simp, grind =] theorem constOddsUpperProb_apply (Q_cen : Measure Θ) (τ : ℝ) (H : Set Θ) :
    constOddsUpperProb Q_cen τ H = Q_cen.real H / (1 - τ * Q_cen.real Hᶜ) := by rfl

/-- **Refutation of Literal `1 - τ * Q_cen.real H` Upper-Probability Denominator**: on `Bool` with
`Q_cen {true} = 1 / 4` and `τ = 1 / 2 ∈ (0, 1)`, the literal expression
`u_lit S := Q_cen.real S / (1 - τ * Q_cen.real S)` printed in Appendix C (`imeval.tex` line 1375)
exceeds `1` on `Hᶜ`, violates complement conjugacy `constOddsLowerProb Q_cen τ H = 1 - u_lit Hᶜ`,
and violates both lower- and upper-odds identities on `imeval.tex` line 1377. -/
theorem exists_bool_counterexample_constOdds_literal_denom :
    ∃ (Q_cen : Measure Bool) (τ : ℝ) (H : Set Bool),
      IsProbabilityMeasure Q_cen ∧ τ ∈ Ioo (0 : ℝ) 1 ∧ MeasurableSet H ∧
      0 < Q_cen.real H ∧ 0 < Q_cen.real Hᶜ ∧
      (let u_lit := fun S : Set Bool ↦ Q_cen.real S / (1 - τ * Q_cen.real S)
       1 < u_lit Hᶜ ∧ constOddsLowerProb Q_cen τ H ≠ 1 - u_lit Hᶜ ∧
         constOddsLowerProb Q_cen τ H / u_lit Hᶜ ≠ (1 - τ) * Q_cen.real H / Q_cen.real Hᶜ ∧
         u_lit H / constOddsLowerProb Q_cen τ Hᶜ ≠ Q_cen.real H / ((1 - τ) * Q_cen.real Hᶜ)) := by
  let Q_cen : Measure Bool :=
    ENNReal.ofReal (1 / 4) • Measure.dirac true + ENNReal.ofReal (3 / 4) • Measure.dirac false
  have hprob : IsProbabilityMeasure Q_cen := ⟨by
    simp only [Q_cen, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hH : Q_cen.real ({true} : Set Bool) = 1 / 4 := by simp [Q_cen, Measure.real]
  have hHc : Q_cen.real ({true} : Set Bool)ᶜ = 3 / 4 := by
    have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
    rw [hc]; simp [Q_cen, Measure.real]; norm_num
  refine ⟨Q_cen, 1 / 2, {true}, hprob, ⟨by norm_num, by norm_num⟩, trivial,
    by linarith, by linarith, ?_⟩
  dsimp only
  rw [constOddsLowerProb_apply, constOddsLowerProb_apply, hH, hHc]
  norm_num

section ConstOddsProb
variable (Q_cen : Measure Θ) [IsProbabilityMeasure Q_cen]

/-- Complement conjugacy `constOddsLowerProb Q_cen τ H = 1 - constOddsUpperProb Q_cen τ Hᶜ`. -/
theorem constOddsLowerProb_eq_one_sub_constOddsUpperProb_compl {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    {H : Set Θ} (hH : MeasurableSet H) :
    constOddsLowerProb Q_cen τ H = 1 - constOddsUpperProb Q_cen τ Hᶜ := by
  rw [constOddsLowerProb_apply, constOddsUpperProb_apply, compl_compl, probReal_compl_eq_one_sub hH]
  have hden : 1 - τ * Q_cen.real H ≠ 0 := by
    nlinarith [hτ.1, hτ.2, (measureReal_le_one : Q_cen.real H ≤ 1)]
  field_simp [hden]; ring

/-- Lower odds formula `constOddsLowerProb Q_cen τ H / constOddsUpperProb Q_cen τ Hᶜ`. -/
theorem constOddsLowerProb_div_constOddsUpperProb_compl {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    {H : Set Θ} (hHc : 0 < Q_cen.real Hᶜ) :
    constOddsLowerProb Q_cen τ H / constOddsUpperProb Q_cen τ Hᶜ =
      (1 - τ) * Q_cen.real H / Q_cen.real Hᶜ := by
  rw [constOddsLowerProb_apply, constOddsUpperProb_apply, compl_compl]
  have hden : 1 - τ * Q_cen.real H ≠ 0 := by
    nlinarith [hτ.1, hτ.2, (measureReal_le_one : Q_cen.real H ≤ 1)]
  field_simp [hden, hHc.ne']

/-- Upper odds formula `constOddsUpperProb Q_cen τ H / constOddsLowerProb Q_cen τ Hᶜ`. -/
theorem constOddsUpperProb_div_constOddsLowerProb_compl {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    {H : Set Θ} (hHc : 0 < Q_cen.real Hᶜ) :
    constOddsUpperProb Q_cen τ H / constOddsLowerProb Q_cen τ Hᶜ =
      Q_cen.real H / ((1 - τ) * Q_cen.real Hᶜ) := by
  rw [constOddsUpperProb_apply, constOddsLowerProb_apply]
  have hden : 1 - τ * Q_cen.real Hᶜ ≠ 0 := by
    nlinarith [hτ.1, hτ.2, (measureReal_le_one : Q_cen.real Hᶜ ≤ 1)]
  field_simp [hden, (sub_ne_zero.mpr hτ.2.ne'), hHc.ne']

/-- **Constant Odds Ratio Identity**: for `τ ∈ (0, 1)`, `0 < Q_cen.real H`, and
`0 < Q_cen.real Hᶜ`, the ratio of lower odds to upper odds equals `(1 - τ) ^ 2`. -/
theorem constOdds_ratio_eq_sq {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {H : Set Θ}
    (hH : 0 < Q_cen.real H) (hHc : 0 < Q_cen.real Hᶜ) :
    (constOddsLowerProb Q_cen τ H / constOddsUpperProb Q_cen τ Hᶜ) /
      (constOddsUpperProb Q_cen τ H / constOddsLowerProb Q_cen τ Hᶜ) = (1 - τ) ^ 2 := by
  rw [constOddsLowerProb_div_constOddsUpperProb_compl Q_cen hτ hHc,
    constOddsUpperProb_div_constOddsLowerProb_compl Q_cen hτ hHc]
  field_simp [hH.ne', hHc.ne', (sub_ne_zero.mpr hτ.2.ne')]

/-- Strict antitonicity of Walley's constant-odds-ratio root function on `ℝ`. -/
theorem strictAnti_constOddsRootFun {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) {ρ : Θ → ℝ}
    (hρ : Integrable ρ Q_cen) :
    StrictAnti (fun x : ℝ ↦
      τ * (∫ θ, max (ρ θ - x) 0 ∂Q_cen) + (1 - τ) * ((∫ θ, ρ θ ∂Q_cen) - x)) := by
  intro x₁ x₂ hx
  have hint : ∀ x : ℝ, Integrable (fun θ ↦ max (ρ θ - x) 0) Q_cen := fun x ↦
    (hρ.sub (integrable_const x)).sup (integrable_const 0)
  have hmono : (∫ θ, max (ρ θ - x₂) 0 ∂Q_cen) ≤ ∫ θ, max (ρ θ - x₁) 0 ∂Q_cen :=
    integral_mono (hint x₂) (hint x₁) fun θ ↦ max_le_max_right 0 (sub_le_sub_left hx.le (ρ θ))
  linarith [mul_le_mul_of_nonneg_left hmono hτ0,
    mul_lt_mul_of_pos_left (sub_lt_sub_left hx (∫ θ, ρ θ ∂Q_cen)) (sub_pos.mpr hτ1)]

/-- **Existence and Uniqueness of Walley's Constant-Odds-Ratio Upper Expectation Root** for any
`Q_cen`-integrable `ρ : Θ → ℝ` and `τ ∈ (0, 1)`. -/
theorem existsUnique_constOdds_root {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {ρ : Θ → ℝ}
    (hρ : Integrable ρ Q_cen) :
    ∃! x : ℝ, τ * (∫ θ, max (ρ θ - x) 0 ∂Q_cen) + (1 - τ) * ((∫ θ, ρ θ ∂Q_cen) - x) = 0 := by
  let F : ℝ → ℝ := fun x ↦
    τ * (∫ θ, max (ρ θ - x) 0 ∂Q_cen) + (1 - τ) * ((∫ θ, ρ θ ∂Q_cen) - x)
  have hint : ∀ x : ℝ, Integrable (fun θ ↦ max (ρ θ - x) 0) Q_cen := fun x ↦
    (hρ.sub (integrable_const x)).sup (integrable_const 0)
  have hsanti : StrictAnti F := strictAnti_constOddsRootFun Q_cen hτ.1.le hτ.2 hρ
  have hlipsch : LipschitzWith 1 (fun x : ℝ ↦ ∫ θ, max (ρ θ - x) 0 ∂Q_cen) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← integral_sub (hint x₁) (hint x₂)]
    calc |∫ θ, (max (ρ θ - x₁) 0 - max (ρ θ - x₂) 0) ∂Q_cen|
        ≤ ∫ θ, |max (ρ θ - x₁) 0 - max (ρ θ - x₂) 0| ∂Q_cen := abs_integral_le_integral_abs
      _ ≤ ∫ _, |x₁ - x₂| ∂Q_cen := integral_mono ((hint x₁).sub (hint x₂)).abs
          (integrable_const _) fun θ ↦ by
            have h1 := abs_max_sub_max_le_max (ρ θ - x₁) 0 (ρ θ - x₂) 0
            rw [show (ρ θ - x₁) - (ρ θ - x₂) = -(x₁ - x₂) by ring, abs_neg, sub_self, abs_zero,
              max_eq_left (abs_nonneg (x₁ - x₂))] at h1
            exact h1
      _ = dist x₁ x₂ := by simp [Real.dist_eq]
  have hcont : Continuous F :=
    (continuous_const.mul hlipsch.continuous).add
      (continuous_const.mul (continuous_const.sub continuous_id))
  let m : ℝ := ∫ θ, ρ θ ∂Q_cen
  let C : ℝ := ∫ θ, max (ρ θ - m) 0 ∂Q_cen
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ le_max_right _ _
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  let b : ℝ := m + τ / (1 - τ) * C
  have hmb : m ≤ b := le_add_of_nonneg_right (mul_nonneg (div_nonneg hτ.1.le h1τ.le) hC_nn)
  have hFm : 0 ≤ F m := by
    simp only [F, m, sub_self, mul_zero, add_zero]; exact mul_nonneg hτ.1.le hC_nn
  have hFb : F b ≤ 0 := by
    have hleC : (∫ θ, max (ρ θ - b) 0 ∂Q_cen) ≤ C :=
      integral_mono (hint b) (hint m) fun θ ↦ max_le_max_right 0 (sub_le_sub_left hmb (ρ θ))
    have hcalc : (1 - τ) * (m - b) = -(τ * C) := by simp only [b]; field_simp [h1τ.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hleC hτ.1.le]
  obtain ⟨x₀, _, hx₀⟩ := intermediate_value_Icc' hmb hcont.continuousOn ⟨hFb, hFm⟩
  exact ⟨x₀, hx₀, fun _ hy ↦ hsanti.injective (hy.trans hx₀.symm)⟩

/-- **Walley Constant-Odds Root Recovery on Indicator Gambles (`imeval.tex` App. C, line 1380)**:
for `τ ∈ (0, 1)` and measurable `H : Set Θ`, `constOddsUpperProb Q_cen τ H` solves Walley's
root equation for `H.indicator 1`. -/
theorem constOddsRootFun_indicator_constOddsUpperProb {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    {H : Set Θ} (hH : MeasurableSet H) :
    τ * (∫ θ, max (H.indicator (1 : Θ → ℝ) θ - constOddsUpperProb Q_cen τ H) 0 ∂Q_cen) +
      (1 - τ) * ((∫ θ, H.indicator (1 : Θ → ℝ) θ ∂Q_cen) - constOddsUpperProb Q_cen τ H) = 0 := by
  let u : ℝ := constOddsUpperProb Q_cen τ H
  have hp_compl : Q_cen.real Hᶜ = 1 - Q_cen.real H := probReal_compl_eq_one_sub hH
  have hden_pos : 0 < 1 - τ * Q_cen.real Hᶜ := by
    nlinarith [hτ.1, hτ.2, (measureReal_le_one : Q_cen.real Hᶜ ≤ 1)]
  have hden_pos' : 0 < 1 - τ * (1 - Q_cen.real H) := hp_compl ▸ hden_pos
  have hu_nn : 0 ≤ u := by
    dsimp only [u]; rw [constOddsUpperProb_apply]; exact div_nonneg measureReal_nonneg hden_pos.le
  have hu_le1 : u ≤ 1 := by
    dsimp only [u]; rw [constOddsUpperProb_apply, hp_compl, div_le_one hden_pos']
    nlinarith [hτ.1, hτ.2, (measureReal_le_one : Q_cen.real H ≤ 1),
      (measureReal_nonneg : 0 ≤ Q_cen.real H)]
  have hpt : (fun θ : Θ ↦ max (H.indicator (1 : Θ → ℝ) θ - u) 0) =
      H.indicator (fun _ ↦ 1 - u) := by
    ext θ; by_cases hθ : θ ∈ H
    · simp [hθ, max_eq_left (sub_nonneg.mpr hu_le1)]
    · simp [hθ, max_eq_right (neg_nonpos.mpr hu_nn)]
  rw [hpt, integral_indicator_const _ hH, integral_indicator_one hH]
  simp only [smul_eq_mul]
  dsimp only [u]
  rw [constOddsUpperProb_apply, hp_compl]
  have hden_ne : 1 - τ * (1 - Q_cen.real H) ≠ 0 := hden_pos'.ne'
  field_simp [hden_ne]; ring

end ConstOddsProb
end NonPossibilisticRegularizers

/-- **First-moment Markov possibility contour** `q_K(θ) = 1` at `0` and `min 1 (K / |θ|)`
elsewhere. -/
noncomputable def momentPossContour (K θ : ℝ) : ℝ :=
  if θ = 0 then 1 else min 1 (K / |θ|)
/-- Function-level unfolding of `momentPossContour`. -/
theorem momentPossContour_def (K : ℝ) :
    momentPossContour K = fun θ ↦ if θ = 0 then 1 else min 1 (K / |θ|) := by rfl
/-- Pointwise evaluation of `momentPossContour`. -/
@[simp, grind =] theorem momentPossContour_apply (K θ : ℝ) :
    momentPossContour K θ = if θ = 0 then 1 else min 1 (K / |θ|) := by rfl
/-- Normalization `momentPossContour K 0 = 1`. -/
theorem momentPossContour_zero (K : ℝ) : momentPossContour K 0 = 1 := by
  simp [momentPossContour_apply]
/-- Borel measurability of `momentPossContour K`. -/
theorem measurable_momentPossContour (K : ℝ) : Measurable (momentPossContour K) :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_const.min (measurable_const.div continuous_abs.measurable))
/-- For `0 ≤ K`, `momentPossContour K` is a sub-possibility contour. -/
theorem isSubPossibilityContour_momentPossContour {K : ℝ} (hK : 0 ≤ K) :
    IsSubPossibilityContour (momentPossContour K) := fun θ ↦ by
  rw [momentPossContour_apply]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (div_nonneg hK (abs_nonneg θ)), min_le_left 1 _⟩
/-- For `0 ≤ K`, `momentPossContour K` is a normalized possibility contour on `ℝ`. -/
theorem isNormalPossibilityContour_momentPossContour {K : ℝ} (hK : 0 ≤ K) :
    IsNormalPossibilityContour (momentPossContour K) :=
  isNormalPossibilityContour_of_eq_one (isSubPossibilityContour_momentPossContour hK)
    (momentPossContour_zero K)
/-- **Markov Moment Credal Inclusion**: for `0 < K`, `{Q | IsProbabilityMeasure Q ∧ ∫ |θ| ∂Q ≤ K ∧
Integrable abs Q} ⊆ possCredalSet (momentPossContour K)`. -/
theorem momentCredal_subset_possCredalSet_momentPossContour {K : ℝ} (hK : 0 < K) :
    {Q : Measure ℝ | IsProbabilityMeasure Q ∧ (∫ θ, |θ| ∂Q) ≤ K ∧ Integrable abs Q} ⊆
      possCredalSet (momentPossContour K) := by
  rintro Q ⟨hprob, hmean, hint⟩
  rw [mem_possCredalSet_iff_sublevel (isSubPossibilityContour_momentPossContour hK.le)
    (measurable_momentPossContour K)]
  refine ⟨hprob, fun α hα ↦ ?_⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hlt1
  · exact measureReal_le_one
  · rcases eq_or_lt_of_le hα.1 with rfl | hpos
    · have hemp : {θ : ℝ | momentPossContour K θ ≤ 0} = ∅ := by
        ext θ; simp only [mem_ofPred_eq, momentPossContour_apply, mem_empty_iff_false, iff_false,
          not_le]
        split_ifs with h0
        · exact zero_lt_one
        · exact lt_min zero_lt_one (div_pos hK (abs_pos.mpr h0))
      rw [hemp, measureReal_empty]
    · have hE : IsEVariable (fun θ : ℝ ↦ |θ| / K) Q :=
        ⟨hint.div_const K, Eventually.of_forall fun θ ↦ div_nonneg (abs_nonneg θ) hK.le,
          integral_div K abs ▸ (div_le_one hK).mpr hmean⟩
      have hsub : {θ : ℝ | momentPossContour K θ ≤ α} ⊆ {θ : ℝ | 1 / α ≤ |θ| / K} := fun θ hθ ↦ by
        simp only [mem_ofPred_eq, momentPossContour_apply] at hθ ⊢
        split_ifs at hθ with h0
        · exact absurd hθ (not_le_of_gt hlt1)
        · have habs : 0 < |θ| := abs_pos.mpr h0
          have hdiv : K / |θ| ≤ α :=
            (min_cases (1 : ℝ) (K / |θ|)).elim
              (fun ⟨hm, _⟩ ↦ absurd (hm ▸ hθ) (not_le_of_gt hlt1)) (fun ⟨hm, _⟩ ↦ hm ▸ hθ)
          rwa [one_div_le hpos (div_pos habs hK), one_div_div]
      exact (measureReal_mono hsub).trans (hE.measureReal_one_div_le hpos)
/-- **Tail-bound possibility contour** `q_K(θ) = 1` for `|θ| ≤ 2 * K` and `K / 5` otherwise. -/
noncomputable def tailPossContour (K θ : ℝ) : ℝ :=
  if |θ| ≤ 2 * K then 1 else K / 5
/-- Function-level unfolding of `tailPossContour`. -/
theorem tailPossContour_def (K : ℝ) :
    tailPossContour K = fun θ ↦ if |θ| ≤ 2 * K then 1 else K / 5 := by rfl
/-- Pointwise evaluation of `tailPossContour`. -/
@[simp, grind =] theorem tailPossContour_apply (K θ : ℝ) :
    tailPossContour K θ = if |θ| ≤ 2 * K then 1 else K / 5 := by rfl
/-- For `0 ≤ K`, `tailPossContour K 0 = 1`. -/
theorem tailPossContour_zero {K : ℝ} (hK : 0 ≤ K) : tailPossContour K 0 = 1 := by
  simp [tailPossContour_apply, hK]
/-- Borel measurability of `tailPossContour K`. -/
theorem measurable_tailPossContour (K : ℝ) : Measurable (tailPossContour K) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_const
/-- For `K ∈ [0, 5]`, `tailPossContour K` is a sub-possibility contour. -/
theorem isSubPossibilityContour_tailPossContour {K : ℝ} (hK : K ∈ Icc (0 : ℝ) 5) :
    IsSubPossibilityContour (tailPossContour K) := fun θ ↦ by
  rw [tailPossContour_apply]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨by linarith [hK.1], by linarith [hK.2]⟩
/-- For `K ∈ [0, 5]`, `tailPossContour K` is a normalized possibility contour on `ℝ`. -/
theorem isNormalPossibilityContour_tailPossContour {K : ℝ} (hK : K ∈ Icc (0 : ℝ) 5) :
    IsNormalPossibilityContour (tailPossContour K) :=
  isNormalPossibilityContour_of_eq_one (isSubPossibilityContour_tailPossContour hK)
    (tailPossContour_zero hK.1)

/-- **Exact Credal Characterization of `tailPossContour K`**: for `K ∈ (0, 5]`, `Q ∈
possCredalSet (tailPossContour K) ↔ IsProbabilityMeasure Q ∧ Q.real {θ | 2 * K < |θ|} ≤ K / 5`. -/
theorem mem_possCredalSet_tailPossContour_iff {K : ℝ} (hK : K ∈ Ioc (0 : ℝ) 5) {Q : Measure ℝ} :
    Q ∈ possCredalSet (tailPossContour K) ↔
      IsProbabilityMeasure Q ∧ Q.real {θ : ℝ | 2 * K < |θ|} ≤ K / 5 := by
  have hsub := isSubPossibilityContour_tailPossContour ⟨hK.1.le, hK.2⟩
  refine ⟨fun hQ ↦ ⟨hQ.1, ?_⟩, fun ⟨hprob, htail⟩ ↦ ?_⟩
  · have hmeas : MeasurableSet {θ : ℝ | 2 * K < |θ|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    refine (hQ.2 _ hmeas).trans
      ((possUpperProb_le_iff hsub (div_nonneg hK.1.le (by norm_num))).mpr fun θ hθ ↦ ?_)
    rw [tailPossContour_apply, ite_eq_right (not_le_of_gt hθ)]
  · rw [mem_possCredalSet_iff_sublevel hsub (measurable_tailPossContour K)]
    refine ⟨hprob, fun α hα ↦ ?_⟩
    rcases eq_or_lt_of_le hα.2 with rfl | hlt1
    · exact measureReal_le_one
    · by_cases hKα : K / 5 ≤ α
      · have hset : {θ : ℝ | tailPossContour K θ ≤ α} ⊆ {θ : ℝ | 2 * K < |θ|} := fun θ hθ ↦ by
          simp only [mem_ofPred_eq, tailPossContour_apply] at hθ ⊢
          by_contra hle; push Not at hle; rw [ite_eq_left hle] at hθ; exact not_le_of_gt hlt1 hθ
        exact (measureReal_mono hset).trans (htail.trans hKα)
      · have hemp : {θ : ℝ | tailPossContour K θ ≤ α} = ∅ := by
          ext θ; simp only [mem_ofPred_eq, tailPossContour_apply, mem_empty_iff_false, iff_false,
            not_le]
          split_ifs
          · exact hlt1
          · exact not_le.mp hKα
        rw [hemp, measureReal_empty]; exact hα.1

/-- **Exact Weak-$L^1$ Credal Characterization of `momentPossContour K` (`imeval.tex` App. E)**:
for `0 < K`, `Q ∈ possCredalSet (momentPossContour K)` iff `Q` is a probability measure satisfying
the Markov tail bound `Q.real {θ | t ≤ |θ|} ≤ K / t` for every `t > K`. -/
theorem mem_possCredalSet_momentPossContour_iff {K : ℝ} (hK : 0 < K) {Q : Measure ℝ} :
    Q ∈ possCredalSet (momentPossContour K) ↔
      IsProbabilityMeasure Q ∧ ∀ t > K, Q.real {θ : ℝ | t ≤ |θ|} ≤ K / t := by
  have hsub := isSubPossibilityContour_momentPossContour hK.le
  rw [mem_possCredalSet_iff_sublevel hsub (measurable_momentPossContour K)]
  refine ⟨fun ⟨hprob, hα⟩ ↦ ⟨hprob, fun t ht ↦ ?_⟩, fun ⟨hprob, htail⟩ ↦ ⟨hprob, fun α hα ↦ ?_⟩⟩
  · have ht_pos : 0 < t := hK.trans ht
    have hKt : K / t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hK.le ht_pos.le, (div_le_one ht_pos).mpr ht.le⟩
    have hset : {θ : ℝ | t ≤ |θ|} ⊆ {θ : ℝ | momentPossContour K θ ≤ K / t} := fun θ hθ ↦ by
      have h0 : θ ≠ 0 := abs_pos.mp (ht_pos.trans_le hθ)
      simp only [mem_ofPred_eq, momentPossContour_apply, ite_eq_right h0]
      exact (min_le_right 1 _).trans (div_le_div_of_nonneg_left hK.le ht_pos hθ)
    exact (measureReal_mono hset).trans (hα (K / t) hKt)
  · rcases eq_or_lt_of_le hα.2 with rfl | hlt1
    · exact measureReal_le_one
    · rcases eq_or_lt_of_le hα.1 with rfl | hpos
      · have hemp : {θ : ℝ | momentPossContour K θ ≤ 0} = ∅ := by
          ext θ; simp only [mem_ofPred_eq, momentPossContour_apply, mem_empty_iff_false, iff_false,
            not_le]
          split_ifs with h0
          · exact zero_lt_one
          · exact lt_min zero_lt_one (div_pos hK (abs_pos.mpr h0))
        rw [hemp, measureReal_empty]
      · have ht_gt : K < K / α := (lt_div_iff₀ hpos).mpr (by nlinarith)
        have hset : {θ : ℝ | momentPossContour K θ ≤ α} ⊆ {θ : ℝ | K / α ≤ |θ|} := fun θ hθ ↦ by
          simp only [mem_ofPred_eq, momentPossContour_apply] at hθ ⊢
          split_ifs at hθ with h0
          · exact absurd hθ (not_le_of_gt hlt1)
          · have habs : 0 < |θ| := abs_pos.mpr h0
            have hdiv : K / |θ| ≤ α :=
              (min_cases (1 : ℝ) (K / |θ|)).elim
                (fun ⟨hm, _⟩ ↦ absurd (hm ▸ hθ) (not_le_of_gt hlt1)) (fun ⟨hm, _⟩ ↦ hm ▸ hθ)
            exact (div_le_iff₀ hpos).mpr
              (((div_le_iff₀ habs).mp hdiv).trans_eq (mul_comm α |θ|))
        have hsimp : K / (K / α) = α := div_div_cancel₀ hK.ne'
        exact (measureReal_mono hset).trans ((htail (K / α) ht_gt).trans_eq hsimp)

/-- **Strict Inclusion of First-Moment Credal Set inside `possCredalSet (momentPossContour K)`**:
for every `0 < K`, `Q = (1/2) δ_K + (1/2) δ_{2K}` belongs to
`possCredalSet (momentPossContour K)` while `∫ |θ| ∂Q = (3 / 2) * K > K`. -/
theorem exists_mem_possCredalSet_momentPossContour_gt_first_moment {K : ℝ} (hK : 0 < K) :
    ∃ Q : Measure ℝ, Q ∈ possCredalSet (momentPossContour K) ∧ Integrable abs Q ∧
      ∫ θ, |θ| ∂Q = 3 / 2 * K ∧ K < ∫ θ, |θ| ∂Q := by
  let Q : Measure ℝ :=
    ENNReal.ofReal (1 / 2) • Measure.dirac K + ENNReal.ofReal (1 / 2) • Measure.dirac (2 * K)
  have hprob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hmem : Q ∈ possCredalSet (momentPossContour K) := by
    rw [mem_possCredalSet_momentPossContour_iff hK]
    refine ⟨hprob, fun t ht ↦ ?_⟩
    have hK_not : K ∉ {θ : ℝ | t ≤ |θ|} := by
      simp only [mem_ofPred_eq, abs_of_pos hK, not_le]; exact ht
    by_cases h2K : t ≤ 2 * K
    · have h2K_mem : 2 * K ∈ {θ : ℝ | t ≤ |θ|} := by
        simp only [mem_ofPred_eq, abs_of_pos (by linarith : 0 < 2 * K)]; exact h2K
      have hQval : Q.real {θ : ℝ | t ≤ |θ|} = 1 / 2 := by
        have hmeas : MeasurableSet {θ : ℝ | t ≤ |θ|} :=
          measurableSet_le measurable_const continuous_abs.measurable
        simp [Q, Measure.real, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hK_not,
          Set.indicator_of_mem h2K_mem]
      rw [hQval, le_div_iff₀ (hK.trans ht)]; linarith
    · push Not at h2K
      have h2K_not : 2 * K ∉ {θ : ℝ | t ≤ |θ|} := by
        simp only [mem_ofPred_eq, abs_of_pos (by linarith : 0 < 2 * K), not_le]; exact h2K
      have hQval : Q.real {θ : ℝ | t ≤ |θ|} = 0 := by
        have hmeas : MeasurableSet {θ : ℝ | t ≤ |θ|} :=
          measurableSet_le measurable_const continuous_abs.measurable
        simp [Q, Measure.real, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem hK_not,
          Set.indicator_of_notMem h2K_not]
      rw [hQval]; exact div_nonneg hK.le (hK.trans ht).le
  have hne : ENNReal.ofReal (1 / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint : Integrable abs Q :=
    ((integrable_dirac (a := K) eNorm_lt_top).smul_measure hne).add_measure
      ((integrable_dirac (a := 2 * K) eNorm_lt_top).smul_measure hne)
  have hval : ∫ θ, |θ| ∂Q = 3 / 2 * K := by
    dsimp only [Q]
    rw [integral_add_measure ((integrable_dirac (a := K) eNorm_lt_top).smul_measure hne)
        ((integrable_dirac (a := 2 * K) eNorm_lt_top).smul_measure hne),
      integral_smul_measure, integral_smul_measure,
      integral_dirac' abs K continuous_abs.stronglyMeasurable,
      integral_dirac' abs (2 * K) continuous_abs.stronglyMeasurable]
    simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_eq_mul,
      abs_of_pos hK, abs_of_pos (by linarith : 0 < 2 * K)]
    ring
  exact ⟨Q, hmem, hint, hval, by linarith⟩

/-- **Tightest Possibilistic Outer-Envelope Optimality of `momentPossContour K` (Dubois–Prade)**:
for `0 < K`, any contour `q` whose credal set contains all probability measures with `∫ |θ| ∂Q ≤ K`
satisfies `momentPossContour K θ ≤ q θ` for every `θ : ℝ`. -/
theorem momentPossContour_le_of_momentCredal_subset {K : ℝ} (hK : 0 < K) {q : ℝ → ℝ}
    (hsub : {Q : Measure ℝ | IsProbabilityMeasure Q ∧ (∫ θ, |θ| ∂Q) ≤ K ∧ Integrable abs Q} ⊆
      possCredalSet q) (θ : ℝ) :
    momentPossContour K θ ≤ q θ := by
  rcases le_or_gt |θ| K with hle | hgt
  · have hmem : Measure.dirac θ ∈ possCredalSet q :=
      hsub ⟨inferInstance,
        by rw [integral_dirac' abs θ continuous_abs.stronglyMeasurable]; exact hle,
        integrable_dirac eNorm_lt_top⟩
    have h1 : (1 : ℝ) ≤ q θ := by
      have hdom := hmem.2 {θ} (measurableSet_singleton θ)
      simpa [Measure.real, possUpperProb_singleton] using hdom
    exact (isSubPossibilityContour_momentPossContour hK.le θ).2.trans h1
  · have h0 : θ ≠ 0 := abs_pos.mp (hK.trans hgt)
    let p : ℝ := K / |θ|
    have hp0 : 0 < p := div_pos hK (hK.trans hgt)
    have hp1 : p < 1 := (div_lt_one (hK.trans hgt)).mpr hgt
    let Q : Measure ℝ :=
      ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • Measure.dirac θ
    have hprob : IsProbabilityMeasure Q := ⟨by
      simp only [Q, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1.le) hp0.le, sub_add_cancel, ENNReal.ofReal_one]⟩
    have hne1 : ENNReal.ofReal (1 - p) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hne2 : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    have hint : Integrable abs Q :=
      ((integrable_dirac (a := 0) eNorm_lt_top).smul_measure hne1).add_measure
        ((integrable_dirac (a := θ) eNorm_lt_top).smul_measure hne2)
    have hmean : ∫ x, |x| ∂Q ≤ K := by
      dsimp only [Q]
      rw [integral_add_measure ((integrable_dirac (a := 0) eNorm_lt_top).smul_measure hne1)
          ((integrable_dirac (a := θ) eNorm_lt_top).smul_measure hne2),
        integral_smul_measure, integral_smul_measure,
        integral_dirac' abs 0 continuous_abs.stronglyMeasurable,
        integral_dirac' abs θ continuous_abs.stronglyMeasurable]
      simp only [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.le),
        ENNReal.toReal_ofReal hp0.le, smul_eq_mul, abs_zero, mul_zero, zero_add]
      dsimp only [p]
      rw [div_mul_cancel₀ _ (hK.trans hgt).ne']
    have hmem : Q ∈ possCredalSet q := hsub ⟨hprob, hmean, hint⟩
    have hdom := hmem.2 {θ} (measurableSet_singleton θ)
    have hQθ : Q.real {θ} = p := by
      have h0_not : (0 : ℝ) ∉ ({θ} : Set ℝ) := fun h ↦ h0 h.symm
      have hQ_enn : Q {θ} = ENNReal.ofReal p := by
        simp [Q, Measure.dirac_apply' _ (measurableSet_singleton θ),
          Set.indicator_of_notMem h0_not]
      rw [Measure.real, hQ_enn, ENNReal.toReal_ofReal hp0.le]
    rw [hQθ, possUpperProb_singleton] at hdom
    rw [momentPossContour_apply, ite_eq_right h0, min_eq_right hp1.le]
    exact hdom

/-- **Section 2.3 Exceedance-7 Possibility Contour (`imeval.tex` lines 298, 310, 333)**:
`q(θ) = 0.05 * 1(θ ≤ 7) + 1(θ > 7)` encoding 95% confidence that `Θ > 7`. -/
noncomputable def exceedanceSevenContour (θ : ℝ) : ℝ :=
  if θ ≤ 7 then 1 / 20 else 1
/-- Function-level unfolding of `exceedanceSevenContour`. -/
theorem exceedanceSevenContour_def :
    exceedanceSevenContour = fun θ : ℝ ↦ if θ ≤ 7 then 1 / 20 else 1 := by rfl
/-- Pointwise evaluation of `exceedanceSevenContour`. -/
@[simp, grind =] theorem exceedanceSevenContour_apply (θ : ℝ) :
    exceedanceSevenContour θ = if θ ≤ 7 then 1 / 20 else 1 := by rfl
/-- `exceedanceSevenContour` is a sub-possibility contour on `ℝ`. -/
theorem isSubPossibilityContour_exceedanceSevenContour :
    IsSubPossibilityContour exceedanceSevenContour := fun θ ↦ by
  rw [exceedanceSevenContour_apply]; split_ifs <;> constructor <;> norm_num
/-- `exceedanceSevenContour` is a normalized possibility contour on `ℝ`. -/
theorem isNormalPossibilityContour_exceedanceSevenContour :
    IsNormalPossibilityContour exceedanceSevenContour :=
  isNormalPossibilityContour_of_eq_one isSubPossibilityContour_exceedanceSevenContour (θ₀ := 8)
    (by norm_num [exceedanceSevenContour_apply])
/-- Exact upper and lower possibility evaluations for `exceedanceSevenContour` (`imeval.tex`
Sec. 2.3): `possLowerProb = 0` and `possUpperProb = 1 / 20` on nonempty `H ⊆ (-∞, 7]`,
`possUpperProb = 1` whenever `(H ∩ (7, ∞)).Nonempty`, `possLowerProb ((7, ∞)) = 19 / 20`, and
`possLowerProb ((8, ∞)) = 0`. -/
theorem exceedanceSevenContour_evaluations :
    (∀ {H : Set ℝ}, H ⊆ Iic 7 → possLowerProb exceedanceSevenContour H = 0) ∧
    (∀ {H : Set ℝ}, H ⊆ Iic 7 → H.Nonempty → possUpperProb exceedanceSevenContour H = 1 / 20) ∧
    (∀ {H : Set ℝ}, (H ∩ Ioi 7).Nonempty → possUpperProb exceedanceSevenContour H = 1) ∧
    possLowerProb exceedanceSevenContour (Ioi 7) = 19 / 20 ∧
    possLowerProb exceedanceSevenContour (Ioi 8) = 0 := by
  have hsub := isSubPossibilityContour_exceedanceSevenContour
  have hup_inter : ∀ {H : Set ℝ}, (H ∩ Ioi 7).Nonempty →
      possUpperProb exceedanceSevenContour H = 1 := fun {H} ⟨θ, hθH, hθ7⟩ ↦
    le_antisymm (possUpperProb_le_one hsub H) <| by
      have hle := le_possUpperProb_of_mem hsub hθH
      rw [exceedanceSevenContour_apply, ite_eq_right (not_le_of_gt hθ7)] at hle; exact hle
  have hup_iic : ∀ {H : Set ℝ}, H ⊆ Iic 7 → H.Nonempty →
      possUpperProb exceedanceSevenContour H = 1 / 20 := fun {H} hH ⟨θ, hθ⟩ ↦
    le_antisymm
      ((possUpperProb_le_iff hsub (by norm_num)).mpr fun x hx ↦ by
        rw [exceedanceSevenContour_apply, ite_eq_left (Set.mem_Iic.mp (hH hx))])
      (by
        have hle := le_possUpperProb_of_mem hsub hθ
        rw [exceedanceSevenContour_apply, ite_eq_left (Set.mem_Iic.mp (hH hθ))] at hle; exact hle)
  refine ⟨fun {H} hH ↦ ?_, hup_iic, hup_inter, ?_, ?_⟩
  · rw [possLowerProb_eq_one_sub_possUpperProb_compl]
    have h8 : (8 : ℝ) ∈ Hᶜ ∩ Ioi 7 :=
      ⟨fun h ↦ absurd (Set.mem_Iic.mp (hH h)) (by norm_num), by norm_num⟩
    rw [hup_inter ⟨8, h8⟩, sub_self]
  · rw [possLowerProb_eq_one_sub_possUpperProb_compl, compl_Ioi,
      hup_iic Subset.rfl ⟨7, le_rfl⟩]
    norm_num
  · rw [possLowerProb_eq_one_sub_possUpperProb_compl, compl_Ioi,
      hup_inter ⟨8, by norm_num, by norm_num⟩, sub_self]

end GaussianSurpriseAndAppendices


end Papers.arxiv_2410_01427
