module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario V. Wüthrich, "Auto-Calibration Tests
   for Discrete Finite Regression Functions", arXiv:2408.05993 (v1),
   https://arxiv.org/abs/2408.05993v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05993.ScoreCLT

import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Concentration–Lorenz Curves, Area Between the Curves, and Weighted Quadratic Test

Formalizes Section 3 of Mario V. Wüthrich, *Auto-Calibration Tests for Discrete Finite Regression
Functions* (`arXiv:2408.05993v1`):
1. Left-continuous generalized inverse `F_{π(X)}^{-1}(α)` (`Measure.quantile (P.map (π ∘ X)) α`)
   on discrete finite levels (`Manuscript.tex`, Section 3).
2. Evaluation of the CC–LC difference `U(α)` at cumulative probability thresholds `α_k` and
   its scaling `U^{(k)} = (𝔼[Y])⁻¹ T^{(k)}` under unbiasedness (`Manuscript.tex`, eq. (3.1)).
3. Algebraic decomposition of `√n U_n^{(k)}` into `√n (ȳ)⁻¹ T_n^{(k)}` and the mean-calibration
   correction term (`Manuscript.tex`, eq. (3.2)).
4. Exact integral formula for the unscaled area between the curves
   `ABC° = ∑_{k=1}^K p_k T^{(k)}`, summation by parts for `ABĈ_n°`, and its almost-sure
   convergence to `0` under auto-calibration (`Manuscript.tex`, lines 403–420), together with an
   explicit two-level counterexample documenting the index shift in `Manuscript.tex` line 407.
5. **Corollary 3.1 (`Manuscript.tex`, Corollary `\ref{corollary 3}`)**:
   `n V_n^2 ⇒ ∑_{k=1}^K (1 - α_{k-1}) p_k τ_k^2 χ_k^2` as `n → ∞`, where `χ_k^2` are i.i.d.
   `χ²(1)` random variables.

## Main declarations
- `Papers.arxiv_2408_05993.quantile_map_pi_eq_level`
- `Papers.arxiv_2408_05993.cclcDiff_eq_cclcLevelDiff_of_mem_Ioc`
- `Papers.arxiv_2408_05993.cclcDiff_cumProbSucc_eq_cclcLevelDiff`
- `Papers.arxiv_2408_05993.cclcLevelDiff_eq_inv_integral_mul_popAggScore`
- `Papers.arxiv_2408_05993.sqrt_mul_empCclcLevelDiff_eq`
- `Papers.arxiv_2408_05993.unscaledABC_eq_sum_levelProb_mul_popAggScore`
- `Papers.arxiv_2408_05993.empUnscaledABC_eq_sum_one_sub`
- `Papers.arxiv_2408_05993.tendsto_empUnscaledABC_ae_zero`
- `Papers.arxiv_2408_05993.tendstoInDistribution_mul_weightedScoreSqSum`
- `Papers.arxiv_2408_05993.erratum_abc_sum_discrepancy`

## Source correspondence
- `Manuscript.tex` (`arXiv:2408.05993v1`), Section 3 (lines
  327–446).

## Formalization Notes
- `Manuscript.tex` (line 407) writes `ABC° = ∑_{k=1}^{K-1} p_{k+1} T^{(k)}` rather than
  `∑_{k=1}^K p_k T^{(k)}`; see `unscaledABC_eq_sum_levelProb_mul_popAggScore`,
  `erratum_abc_sum_discrepancy`, and `README.md#formalization-notes`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_05993

public section

section QuantileAndCCLC

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω]

/-- Inclusive cumulative probability `α_k = ∑_{j ≤ k} p_j` (1-indexed `α_k` in `Manuscript.tex`). -/
noncomputable def cumProbSucc {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), levelProb P X π levels j

theorem cumProbSucc_eq_cumProb_add {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) :
    cumProbSucc P X π levels k = cumProb P X π levels k + levelProb P X π levels k := by
  rw [cumProbSucc, cumProb_def]
  have hsplit : Finset.univ.filter (fun j : Fin K ↦ j ≤ k) =
      insert k (Finset.univ.filter (fun j : Fin K ↦ j < k)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

theorem cumProb_lt_cumProbSucc {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (hp : ∀ k : Fin K, 0 < levelProb P X π levels k) (k : Fin K) :
    cumProb P X π levels k < cumProbSucc P X π levels k := by
  rw [cumProbSucc_eq_cumProb_add]
  linarith [hp k]

theorem cumProb_nonneg {K : ℕ} (P : Measure Ω) (X : Ω → 𝒳) (π : 𝒳 → ℝ)
    (levels : Fin K → ℝ) (k : Fin K) :
    0 ≤ cumProb P X π levels k :=
  Finset.sum_nonneg fun j _ ↦ levelProb_nonneg P X π levels j

variable [MeasurableSpace 𝒳]

theorem cumProbSucc_le_one {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels) (k : Fin K) :
    cumProbSucc P X π levels k ≤ 1 := by
  rw [← sum_levelProb_eq_one hπ hX hMono hRange, cumProbSucc]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ ↦ levelProb_nonneg P X π levels j)

/-- CDF of `P.map (π ∘ X)` at `x` equals `P.real (subLevelEvent X π x)`. -/
theorem cdf_map_pi_eq_measureReal_subLevelEvent {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X) (x : ℝ) :
    cdf (P.map (π ∘ X)) x = P.real (subLevelEvent X π x) := by
  rw [cdf_eq_real, Measure.real_def, Measure.map_apply (hπ.comp hX) measurableSet_Iic]
  rfl

/-- At `x < levels k`, `cdf (P.map (π ∘ X)) x ≤ cumProb P X π levels k`. -/
theorem cdf_map_pi_le_cumProb_of_lt {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels) {k : Fin K} {x : ℝ} (hx : x < levels k) :
    cdf (P.map (π ∘ X)) x ≤ cumProb P X π levels k := by
  rw [cdf_map_pi_eq_measureReal_subLevelEvent hπ hX x, cumProb_def]
  have hsub : subLevelEvent X π x ≤ᵐ[P]
      ⋃ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < k), levelEvent X π (levels j) := by
    filter_upwards [hRange] with ω hω
    intro hle
    rcases hω with ⟨j, hj⟩
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_levelEvent]
    refine ⟨j, ?_, hj.symm⟩
    have hjlt : levels j < levels k := by rw [hj]; exact lt_of_le_of_lt hle hx
    exact hMono.lt_iff_lt.mp hjlt
  have hdisj :
      ((Finset.univ.filter (fun j : Fin K ↦ j < k) : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
        (fun j ↦ levelEvent X π (levels j)) :=
    fun a _ b _ hab ↦ pairwiseDisjoint_levelEvent X π hMono hab
  have hmeas : ∀ j : Fin K, MeasurableSet (levelEvent X π (levels j)) :=
    fun j ↦ measurableSet_levelEvent hπ hX (levels j)
  have hle_m : P (subLevelEvent X π x) ≤
      P (⋃ j ∈ Finset.univ.filter (fun j : Fin K ↦ j < k), levelEvent X π (levels j)) :=
    measure_mono_ae hsub
  rw [measure_biUnion_finset hdisj (fun j _ ↦ hmeas j)] at hle_m
  simp_rw [levelProb_def, measureReal_def]
  rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P _)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P _) hle_m

/-- At `levels k ≤ x`, `cumProbSucc P X π levels k ≤ cdf (P.map (π ∘ X)) x`. -/
theorem cumProbSucc_le_cdf_map_pi_of_le {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ} (hMono : StrictMono levels) {k : Fin K} {x : ℝ} (hx : levels k ≤ x) :
    cumProbSucc P X π levels k ≤ cdf (P.map (π ∘ X)) x := by
  rw [cdf_map_pi_eq_measureReal_subLevelEvent hπ hX x, cumProbSucc]
  have hsub : (⋃ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), levelEvent X π (levels j)) ⊆
      subLevelEvent X π x := by
    intro ω hω
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_levelEvent] at hω
    rcases hω with ⟨j, hjk, hj⟩
    rw [mem_subLevelEvent, hj]
    exact le_trans (hMono.monotone hjk) hx
  have hdisj :
      ((Finset.univ.filter (fun j : Fin K ↦ j ≤ k) : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
        (fun j ↦ levelEvent X π (levels j)) :=
    fun a _ b _ hab ↦ pairwiseDisjoint_levelEvent X π hMono hab
  have hmeas : ∀ j : Fin K, MeasurableSet (levelEvent X π (levels j)) :=
    fun j ↦ measurableSet_levelEvent hπ hX (levels j)
  have hle_m : P (⋃ j ∈ Finset.univ.filter (fun j : Fin K ↦ j ≤ k), levelEvent X π (levels j)) ≤
      P (subLevelEvent X π x) :=
    measure_mono hsub
  rw [measure_biUnion_finset hdisj (fun j _ ↦ hmeas j)] at hle_m
  simp_rw [levelProb_def, measureReal_def]
  rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P _)]
  exact ENNReal.toReal_mono (measure_ne_top P _) hle_m

/-- **Left-continuous generalized inverse on discrete finite levels**:
for `α ∈ (α_{k-1}, α_k]`, `F_{π(X)}^{-1}(α) = π_k`. -/
theorem quantile_map_pi_eq_level {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels) {k : Fin K} {α : ℝ}
    (hα_lo : cumProb P X π levels k < α) (hα_hi : α ≤ cumProbSucc P X π levels k) :
    (P.map (π ∘ X)).quantile α = levels k := by
  rw [Measure.quantile_def]
  have hset : {x : ℝ | α ≤ cdf (P.map (π ∘ X)) x} = Set.Ici (levels k) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      have h1 := cdf_map_pi_le_cumProb_of_lt hπ hX hMono hRange hlt
      linarith
    · intro hx
      exact le_trans hα_hi (cumProbSucc_le_cdf_map_pi_of_le hπ hX hMono hx)
  rw [hset, csInf_Ici]

/-- **Piecewise constancy of the CC–LC difference** (`Manuscript.tex`, Section 3):
for `α ∈ (α_{k-1}, α_k]`, `U(α) = U^{(k)}`. -/
theorem cclcDiff_eq_cclcLevelDiff_of_mem_Ioc {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels) {k : Fin K} {α : ℝ}
    (hα : α ∈ Set.Ioc (cumProb P X π levels k) (cumProbSucc P X π levels k)) :
    cclcDiff P Y X π α = cclcLevelDiff P Y X π levels k := by
  rw [cclcDiff_def, cclcLevelDiff_def, quantile_map_pi_eq_level hπ hX hMono hRange hα.1 hα.2]

/-- **CC–LC evaluation at cumulative probabilities** (`Manuscript.tex`, eq. (3.1)):
`U(α_k) = U^{(k)}` for every `k : Fin K`. -/
theorem cclcDiff_cumProbSucc_eq_cclcLevelDiff {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k) (k : Fin K) :
    cclcDiff P Y X π (cumProbSucc P X π levels k) = cclcLevelDiff P Y X π levels k :=
  cclcDiff_eq_cclcLevelDiff_of_mem_Ioc hπ hX hMono hRange
    ⟨cumProb_lt_cumProbSucc P X π levels hp k, le_rfl⟩

/-- **Unbiased scaling identity** (`Manuscript.tex`, Section 3):
when `𝔼[π(X)] = 𝔼[Y]`, `U^{(k)} = (𝔼[Y])⁻¹ T^{(k)}`. -/
theorem cclcLevelDiff_eq_inv_integral_mul_popAggScore {K : ℕ} {P : Measure Ω}
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hπ : Measurable π) (hX : Measurable X)
    (hunbiased : ∫ ω, π (X ω) ∂P = ∫ ω, Y ω ∂P) (levels : Fin K → ℝ) (k : Fin K) :
    cclcLevelDiff P Y X π levels k = (∫ ω, Y ω ∂P)⁻¹ * popAggScore P Y X π levels k := by
  have hmeas : MeasurableSet (subLevelEvent X π (levels k)) :=
    measurableSet_subLevelEvent hπ hX (levels k)
  rw [cclcLevelDiff_def, popAggScore_def, integral_indicator hmeas, integral_indicator hmeas,
    hunbiased, ← integral_const_mul]
  refine setIntegral_congr_fun hmeas fun ω _ ↦ ?_
  ring

omit [MeasurableSpace Ω] [MeasurableSpace 𝒳] in
/-- **Algebraic decomposition of `√n U_n^{(k)}`** (`Manuscript.tex`, eq. (3.2)):
`√n U_n^{(k)} = √n (ȳ)⁻¹ T_n^{(k)} + √n (ȳ π̄)⁻¹ (π̄ - ȳ) n⁻¹ ∑_{i < n} π(X_i) 𝟏_{π(X_i) ≤ π_k}`
whenever `ȳ ≠ 0` and `π̄ ≠ 0`. -/
theorem sqrt_mul_empCclcLevelDiff_eq {K : ℕ} (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳)
    (π : 𝒳 → ℝ) (levels : Fin K → ℝ) (k : Fin K) (n : ℕ) (ω : Ω)
    (hy : sampleMean Y_seq n ω ≠ 0)
    (hpi : sampleMean (fun j ω' ↦ π (X_seq j ω')) n ω ≠ 0) :
    √(n : ℝ) * empCclcLevelDiff Y_seq X_seq π levels k n ω =
      √(n : ℝ) * (sampleMean Y_seq n ω)⁻¹ * empAggScore Y_seq X_seq π levels k n ω +
        √(n : ℝ) * ((sampleMean Y_seq n ω *
          sampleMean (fun j ω' ↦ π (X_seq j ω')) n ω)⁻¹ *
            (sampleMean (fun j ω' ↦ π (X_seq j ω')) n ω - sampleMean Y_seq n ω)) *
          ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (subLevelEvent (X_seq i) π (levels k)).indicator
              (fun ω' ↦ π (X_seq i ω')) ω) := by
  rw [empCclcLevelDiff_def, empAggScore_def]
  have hsum : ∑ i ∈ Finset.range n,
      (subLevelEvent (X_seq i) π (levels k)).indicator
        (fun ω' ↦ Y_seq i ω' / sampleMean Y_seq n ω' -
          π (X_seq i ω') / sampleMean (fun j ω'' ↦ π (X_seq j ω'')) n ω') ω =
      (sampleMean Y_seq n ω)⁻¹ *
        (∑ i ∈ Finset.range n,
          (subLevelEvent (X_seq i) π (levels k)).indicator
            (fun ω' ↦ Y_seq i ω' - π (X_seq i ω')) ω) +
      ((sampleMean Y_seq n ω * sampleMean (fun j ω' ↦ π (X_seq j ω')) n ω)⁻¹ *
        (sampleMean (fun j ω' ↦ π (X_seq j ω')) n ω - sampleMean Y_seq n ω)) *
        (∑ i ∈ Finset.range n,
          (subLevelEvent (X_seq i) π (levels k)).indicator
            (fun ω' ↦ π (X_seq i ω')) ω) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hmem : ω ∈ subLevelEvent (X_seq i) π (levels k)
    · simp only [Set.indicator_of_mem hmem]
      field_simp [hy, hpi]
      ring
    · simp [Set.indicator_of_notMem hmem]
  rw [hsum]
  ring

end QuantileAndCCLC

section UnscaledABCAndQuadraticTests

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]

private lemma ioc_unit_ae_eq_biUnion {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels) :
    Set.Ioc (0 : ℝ) 1 =ᵐ[volume]
      ⋃ k : Fin K, Set.Ioc (cumProb P X π levels k) (cumProbSucc P X π levels k) := by
  have hsum1 : ∑ k : Fin K, levelProb P X π levels k = 1 :=
    sum_levelProb_eq_one hπ hX hMono hRange
  have heq : Set.Ioc (0 : ℝ) 1 =
      ⋃ k : Fin K, Set.Ioc (cumProb P X π levels k) (cumProbSucc P X π levels k) := by
    ext α
    simp only [Set.mem_Ioc, Set.mem_iUnion]
    constructor
    · rintro ⟨h0, h1⟩
      have hK_ne : K ≠ 0 := by
        intro hK; subst hK; simp at hsum1
      have hex : ∃ k : Fin K, α ≤ cumProbSucc P X π levels k := by
        refine ⟨⟨K - 1, by omega⟩, ?_⟩
        have htop : cumProbSucc P X π levels ⟨K - 1, by omega⟩ = 1 := by
          rw [cumProbSucc, ← hsum1]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
          omega
        rwa [htop]
      let S : Finset (Fin K) :=
        Finset.univ.filter (fun k : Fin K ↦ α ≤ cumProbSucc P X π levels k)
      have hS_ne : S.Nonempty := by
        rcases hex with ⟨k, hk⟩
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      let k₀ : Fin K := S.min' hS_ne
      have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS_ne
      have hk₀_hi : α ≤ cumProbSucc P X π levels k₀ := (Finset.mem_filter.mp hk₀_mem).2
      refine ⟨k₀, ?_, hk₀_hi⟩
      by_cases hk₀_zero : (k₀ : ℕ) = 0
      · have h0' : k₀ = ⟨0, Nat.pos_of_ne_zero hK_ne⟩ := Fin.ext hk₀_zero
        rw [h0', cumProb_def, Finset.sum_eq_zero]
        · exact h0
        · intro j hj
          simp [Fin.lt_def] at hj
      · let k_prev : Fin K := ⟨(k₀ : ℕ) - 1, by omega⟩
        have hprev_lt : k_prev < k₀ := by
          simp only [k_prev, Fin.lt_def]
          omega
        have hnot_mem : k_prev ∉ S := fun hmem ↦
          not_lt.mpr (Finset.min'_le S k_prev hmem) hprev_lt
        have hprev_gt : cumProbSucc P X π levels k_prev < α := by
          by_contra hle
          push Not at hle
          exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k_prev, hle⟩)
        have hcum_eq : cumProb P X π levels k₀ = cumProbSucc P X π levels k_prev := by
          rw [cumProb_def, cumProbSucc]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, k_prev, Fin.lt_def, Fin.le_def]
          omega
        rwa [hcum_eq]
    · rintro ⟨k, hlo, hhi⟩
      exact ⟨lt_of_le_of_lt (cumProb_nonneg P X π levels k) hlo,
        le_trans hhi (cumProbSucc_le_one hπ hX hMono hRange k)⟩
  exact Filter.Eventually.of_forall fun α ↦ by rw [heq]

private lemma integrableOn_finset_biUnion_Ioc {ι : Type*} (t : Finset ι)
    (a b : ι → ℝ) (f : ℝ → ℝ)
    (hint : ∀ k ∈ t, IntegrableOn f (Set.Ioc (a k) (b k)) volume) :
    IntegrableOn f (⋃ k ∈ t, Set.Ioc (a k) (b k)) volume := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t' hj' ih' =>
    have hbi : (⋃ r ∈ insert j t', Set.Ioc (a r) (b r)) =
        Set.Ioc (a j) (b j) ∪ ⋃ r ∈ t', Set.Ioc (a r) (b r) := by ext x; simp
    rw [hbi]
    exact (hint j (Finset.mem_insert_self j t')).union
      (ih' (fun r hr ↦ hint r (Finset.mem_insert_of_mem hr)))

private lemma setIntegral_finset_biUnion_Ioc {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (f : ℝ → ℝ)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun k ↦ Set.Ioc (a k) (b k)))
    (hint : ∀ k ∈ s, IntegrableOn f (Set.Ioc (a k) (b k)) volume) :
    ∫ α in ⋃ k ∈ s, Set.Ioc (a k) (b k), f α = ∑ k ∈ s, ∫ α in Set.Ioc (a k) (b k), f α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s' hk ih =>
    have hdisj_union : Disjoint (Set.Ioc (a k) (b k)) (⋃ j ∈ s', Set.Ioc (a j) (b j)) := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact hdisj (Finset.mem_insert_self k s') (Finset.mem_insert_of_mem hj)
        (fun h ↦ hk (h ▸ hj))
    have hint_s : IntegrableOn f (⋃ j ∈ s', Set.Ioc (a j) (b j)) volume :=
      integrableOn_finset_biUnion_Ioc s' a b f fun j hj ↦ hint j (Finset.mem_insert_of_mem hj)
    have hmeas_s : MeasurableSet (⋃ j ∈ s', Set.Ioc (a j) (b j)) :=
      Finset.measurableSet_biUnion s' fun _ _ ↦ measurableSet_Ioc
    have hbi : (⋃ j ∈ insert k s', Set.Ioc (a j) (b j)) =
        Set.Ioc (a k) (b k) ∪ ⋃ j ∈ s', Set.Ioc (a j) (b j) := by ext x; simp
    rw [hbi, setIntegral_union hdisj_union hmeas_s
      (hint k (Finset.mem_insert_self k s')) hint_s, Finset.sum_insert hk,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert k s')))
        (fun j hj ↦ hint j (Finset.mem_insert_of_mem hj))]

/-- **Exact integral formula for `ABC°`** (`Manuscript.tex`, Section 3):
`ABC° = ∫_{α ∈ (0, 1]} 𝔼[(Y - π(X)) 𝟏_{π(X) ≤ F_{π(X)}^{-1}(α)}] dα = ∑_{k=1}^K p_k T^{(k)}`. -/
theorem unscaledABC_eq_sum_levelProb_mul_popAggScore {K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k) :
    unscaledABC P Y X π =
      ∑ k : Fin K, levelProb P X π levels k * popAggScore P Y X π levels k := by
  rw [unscaledABC_def, setIntegral_congr_set (ioc_unit_ae_eq_biUnion hπ hX hMono hRange)]
  have hdisj : ((Finset.univ : Finset (Fin K)) : Set (Fin K)).PairwiseDisjoint
      (fun k ↦ Set.Ioc (cumProb P X π levels k) (cumProbSucc P X π levels k)) := by
    intro j _ k _ hjk
    rw [Function.onFun, Set.disjoint_left]
    intro α hαj hαk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hle : cumProbSucc P X π levels j ≤ cumProb P X π levels k := by
        rw [cumProbSucc, cumProb_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            exact lt_of_le_of_lt hr hlt)
          (fun r _ _ ↦ levelProb_nonneg P X π levels r)
      linarith [hαj.2, hαk.1]
    · have hle : cumProbSucc P X π levels k ≤ cumProb P X π levels j := by
        rw [cumProbSucc, cumProb_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            exact lt_of_le_of_lt hr hgt)
          (fun r _ _ ↦ levelProb_nonneg P X π levels r)
      linarith [hαk.2, hαj.1]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      IntegrableOn
        (fun α ↦ ∫ ω, (subLevelEvent X π ((P.map (π ∘ X)).quantile α)).indicator
          (fun ω' ↦ Y ω' - π (X ω')) ω ∂P)
        (Set.Ioc (cumProb P X π levels k) (cumProbSucc P X π levels k)) volume := by
    intro k _
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne)
      (C := popAggScore P Y X π levels k)).congr_fun
      (fun α hα ↦ ?_) measurableSet_Ioc
    rw [quantile_map_pi_eq_level hπ hX hMono hRange hα.1 hα.2, popAggScore_def]
  have hunion_eq : (⋃ k : Fin K, Set.Ioc (cumProb P X π levels k) (cumProbSucc P X π levels k)) =
      ⋃ k ∈ (Finset.univ : Finset (Fin K)),
        Set.Ioc (cumProb P X π levels k) (cumProbSucc P X π levels k) := by ext α; simp
  rw [hunion_eq, setIntegral_finset_biUnion_Ioc Finset.univ _ _ _ hdisj hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcongr : ∫ α in Set.Ioc (cumProb P X π levels k) (cumProbSucc P X π levels k),
      ∫ ω, (subLevelEvent X π ((P.map (π ∘ X)).quantile α)).indicator
        (fun ω' ↦ Y ω' - π (X ω')) ω ∂P =
      ∫ _ in Set.Ioc (cumProb P X π levels k) (cumProbSucc P X π levels k),
        popAggScore P Y X π levels k := by
    refine setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ ?_
    rw [quantile_map_pi_eq_level hπ hX hMono hRange hα.1 hα.2, popAggScore_def]
  rw [hcongr, setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le
    (cumProb_lt_cumProbSucc P X π levels hp k).le, cumProbSucc_eq_cumProb_add,
    add_sub_cancel_left]

/-- **Discrete summation-by-parts identity for `ABĈ_n°`** (`Manuscript.tex`, lines 413–417):
`∑_{k=1}^{K-1} p_{k+1} T_n^{(k)} = ∑_{k=1}^{K-1} (1 - α_k) S_n^{(k)}`. -/
theorem empUnscaledABC_eq_sum_one_sub {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hπ : Measurable π) (hX : Measurable X)
    {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (Y_seq : ℕ → Ω → ℝ) (X_seq : ℕ → Ω → 𝒳) (n : ℕ) (ω : Ω)
    (hRange_seq : ∀ i, π (X_seq i ω) ∈ Set.range levels) :
    empUnscaledABC P X π levels Y_seq X_seq n ω =
      ∑ j : Fin (K - 1),
        (1 - cumProbSucc P X π levels ⟨(j : ℕ), by omega⟩) *
          empScore Y_seq X_seq π levels ⟨(j : ℕ), by omega⟩ n ω := by
  rw [empUnscaledABC_def]
  have hT (k : Fin (K - 1)) :
      empAggScore Y_seq X_seq π levels ⟨(k : ℕ), by omega⟩ n ω =
        ∑ j : Fin (K - 1),
          if j ≤ k then empScore Y_seq X_seq π levels ⟨(j : ℕ), by omega⟩ n ω else 0 := by
    have hvec := congrFun (congrArg WithLp.ofLp
      (empAggScoreVec_eq_cumSumMatrix_mulVec Y_seq X_seq π levels hMono n ω hRange_seq))
      ⟨(k : ℕ), by omega⟩
    simp only [empAggScoreVec_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      cumSumMatrix_apply, empScoreVec_apply, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter] at hvec
    rw [hvec, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun j hj ↦ (⟨(j : ℕ), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj
        omega⟩ : Fin (K - 1))) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj ⊢
      exact hj
    · intro a _ b _ hab
      exact Fin.ext (Fin.mk.inj hab)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hb
      refine ⟨⟨(b : ℕ), by omega⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      exact hb
    · intro j _; rfl
  simp_rw [hT, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  congr 1
  have hsum1 := sum_levelProb_eq_one hπ hX hMono hRange
  have hsplit : ∑ r : Fin K, levelProb P X π levels r =
      cumProbSucc P X π levels ⟨(j : ℕ), by omega⟩ +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (K - 1) ↦ j ≤ k),
          levelProb P X π levels ⟨(k : ℕ) + 1, by omega⟩ := by
    rw [cumProbSucc]
    have hbij :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (K - 1) ↦ j ≤ k),
          levelProb P X π levels ⟨(k : ℕ) + 1, by omega⟩ =
        ∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ (j : ℕ) < (r : ℕ)),
          levelProb P X π levels r := by
      refine Finset.sum_bij (fun k _ ↦ ⟨(k : ℕ) + 1, by omega⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk ⊢
        omega
      · intro a _ b _ hab
        exact Fin.ext (by have := Fin.mk.inj hab; omega)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨⟨(r : ℕ) - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
        omega
      · intro k _; rfl
    rw [hbij, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Fin.le_def,
        true_iff]
      omega
    · rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hr1 hr2
      omega
  linarith

/-- **Almost-sure convergence of `ABĈ_n°`** (`Manuscript.tex`, line 420):
under auto-calibration, `ABĈ_n° → 0` `ℙ`-almost surely as `n → ∞`. -/
theorem tendsto_empUnscaledABC_ae_zero {K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ} (hY : Integrable Y P) (hπ : Measurable π)
    (hX : Measurable X) (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ}
    (hMono : StrictMono levels) (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ empUnscaledABC P X π levels Y_seq X_seq n ω) Filter.atTop (nhds 0) := by
  have hall : ∀ k : Fin (K - 1), ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n ↦ empScore Y_seq X_seq π levels ⟨(k : ℕ), by omega⟩ n ω) Filter.atTop (nhds 0) :=
    fun k ↦ tendsto_empScore_ae_zero hY hπ hX hcal hindep hident levels ⟨(k : ℕ), by omega⟩
  rw [← ae_all_iff] at hall
  have h_ae_range := ae_forall_mem_range_of_identDistrib hπ hRange hident
  filter_upwards [hall, h_ae_range] with ω hω hω_range
  simp_rw [empUnscaledABC_eq_sum_one_sub hπ hX hMono hRange Y_seq X_seq _ ω hω_range]
  have hsum_tendsto : ∀ s : Finset (Fin (K - 1)), Filter.Tendsto
      (fun n ↦ ∑ k ∈ s, (1 - cumProbSucc P X π levels ⟨(k : ℕ), by omega⟩) *
        empScore Y_seq X_seq π levels ⟨(k : ℕ), by omega⟩ n ω)
      Filter.atTop (nhds 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      rw [← zero_add (0 : ℝ)]
      have hterm : Filter.Tendsto
          (fun n ↦ (1 - cumProbSucc P X π levels ⟨(k : ℕ), by omega⟩) *
            empScore Y_seq X_seq π levels ⟨(k : ℕ), by omega⟩ n ω)
          Filter.atTop (nhds 0) := by
        simpa using (hω k).const_mul (1 - cumProbSucc P X π levels ⟨(k : ℕ), by omega⟩)
      exact hterm.add ih
  exact hsum_tendsto Finset.univ

/-- **Corollary 3.1 (`Manuscript.tex`, Corollary `\ref{corollary 3}`)**:
Under auto-calibration of `π` for `(Y, X)`,
`n V_n^2 ⇒ ∑_{k=1}^K (1 - α_{k-1}) p_k τ_k^2 χ_k^2` as `n → ∞`,
where `(χ_k^2)_{k=1}^K` are i.i.d. `χ²(1)`-distributed random variables. -/
theorem tendstoInDistribution_mul_weightedScoreSqSum {K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : Ω → ℝ} {X : Ω → 𝒳} {π : 𝒳 → ℝ}
    (hY : MemLp Y 2 P) (hπ : Measurable π) (hX : Measurable X)
    (hcal : IsAutoCalibrated P Y X π) {levels : Fin K → ℝ} (hMono : StrictMono levels)
    (hRange : ∀ᵐ ω ∂P, π (X ω) ∈ Set.range levels)
    (hp : ∀ k : Fin K, 0 < levelProb P X π levels k)
    {Y_seq : ℕ → Ω → ℝ} {X_seq : ℕ → Ω → 𝒳}
    (hindep : iIndepFun (fun i ω ↦ (Y_seq i ω, X_seq i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Y_seq i ω, X_seq i ω)) (fun ω ↦ (Y ω, X ω)) P P)
    {χSq : Fin K → Ω' → ℝ}
    (hχ_indep : iIndepFun χSq P')
    (hχ_law : ∀ k : Fin K, HasLaw (χSq k) (TauCeti.Probability.chiSquaredMeasure 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ) * weightedScoreSqSum P X π levels Y_seq X_seq n ω)
      Filter.atTop
      (fun ω' ↦ ∑ k : Fin K,
        (1 - cumProb P X π levels k) *
          (levelProb P X π levels k * condVarLevel P Y X π levels k) * χSq k ω')
      (fun _ ↦ P) P' := by
  let σ : Fin K → ℝ := fun k ↦ √(levelProb P X π levels k * condVarLevel P Y X π levels k)
  let P_std : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K ↦ gaussianReal 0 1)
  have : IsProbabilityMeasure P_std := Measure.pi.instIsProbabilityMeasure _
  let Z_std : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K) :=
    fun η ↦ WithLp.toLp 2 (fun k ↦ σ k * η k)
  let g : EuclideanSpace ℝ (Fin K) → ℝ :=
    fun z ↦ ∑ k : Fin K, (1 - cumProb P X π levels k) * z k ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hclt := (tendstoInDistribution_sqrt_mul_empScoreVec hY hπ hX hcal hMono hRange hp
    hindep hident (hasLaw_stdGaussian_mul_score levels)).continuous_comp hg_cont
  have hpt (n : ℕ) (ω : Ω) :
      (n : ℝ) * weightedScoreSqSum P X π levels Y_seq X_seq n ω =
        g (√(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω) := by
    rw [weightedScoreSqSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [PiLp.smul_apply, empScoreVec_apply, smul_eq_mul, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have hlim_law : P_std.map (g ∘ Z_std) =
      P'.map (fun ω' ↦ ∑ k : Fin K,
        (1 - cumProb P X π levels k) *
          (levelProb P X π levels k * condVarLevel P Y X π levels k) * χSq k ω') := by
    let ψ : (Fin K → ℝ) → ℝ := fun y ↦ ∑ k : Fin K,
      (1 - cumProb P X π levels k) *
        (levelProb P X π levels k * condVarLevel P Y X π levels k) * y k
    have hψ_meas : Measurable ψ :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
    have h1 : g ∘ Z_std = ψ ∘ (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) := by
      ext η
      simp only [Function.comp_apply, g, Z_std, ψ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hσ_sq : σ k ^ 2 = levelProb P X π levels k * condVarLevel P Y X π levels k :=
        Real.sq_sqrt (mul_nonneg (levelProb_nonneg P X π levels k)
          (condVarLevel_nonneg P Y X π levels k))
      calc
        (1 - cumProb P X π levels k) * (σ k * η k) ^ 2
            = (1 - cumProb P X π levels k) * σ k ^ 2 * η k ^ 2 := by ring
        _ = (1 - cumProb P X π levels k) *
              (levelProb P X π levels k * condVarLevel P Y X π levels k) * η k ^ 2 := by
              rw [hσ_sq]
    have hsq1 : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
    have hsq_pi : P_std.map (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) =
        Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.chiSquaredMeasure 1) := by
      have hmap_pi : P_std.map (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) =
          Measure.pi (fun _ : Fin K ↦ (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 2)) :=
        Measure.pi_map_pi (fun _ : Fin K ↦ hsq1.aemeasurable)
      simp_rw [TauCeti.Probability.gaussianReal_map_sq] at hmap_pi
      exact hmap_pi
    have hχ_pi : P'.map (fun ω' k ↦ χSq k ω') =
        Measure.pi (fun _ : Fin K ↦ TauCeti.Probability.chiSquaredMeasure 1) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hχ_law k).aemeasurable)).mp hχ_indep]
      congr 1
      exact funext fun k ↦ (hχ_law k).map_eq
    have hsq_meas : Measurable (fun η : Fin K → ℝ ↦ fun k ↦ η k ^ 2) :=
      measurable_pi_iff.mpr fun k ↦ hsq1.comp (measurable_pi_apply k)
    have hχ_aemeas : AEMeasurable (fun ω' k ↦ χSq k ω') P' :=
      AEMeasurable.of_eval fun k ↦ (hχ_law k).aemeasurable
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hsq_meas.aemeasurable,
      hsq_pi, ← hχ_pi, AEMeasurable.map_map_of_aemeasurable hψ_meas.aemeasurable hχ_aemeas]
    rfl
  have hseq_fun :
      (fun (n : ℕ) ω ↦ (n : ℝ) * weightedScoreSqSum P X π levels Y_seq X_seq n ω) =
        fun (n : ℕ) ↦ g ∘ fun ω ↦ √(n : ℝ) • empScoreVec Y_seq X_seq π levels n ω :=
    funext fun n ↦ funext fun ω ↦ hpt n ω
  rw [hseq_fun]
  refine ⟨hclt.forall_aemeasurable,
    Finset.aemeasurable_fun_sum _ fun k _ ↦ (hχ_law k).aemeasurable.const_mul _, ?_⟩
  convert hclt.tendsto using 1
  exact congrArg nhds (Subtype.ext hlim_law.symm)

/-- **Counterexample to `Manuscript.tex` line 407 (`ABC°` summation index)**:
On a genuine two-level model (`K = 2`, `π_1 = 1 < π_2 = 2`, `p_1 = 1/3`, `p_2 = 2/3`, `Y > 0`,
`𝔼[Y] = 𝔼[π(X)] = 5/3`), the true unscaled area between the curves
`ABC° = ∫_0^1 𝔼[(Y - π(X)) 𝟏_{π(X) ≤ F_{π(X)}^{-1}(α)}] dα = ∑_{k=1}^2 p_k T^{(k)} = 2/9`,
whereas the formula `∑_{k=1}^{K-1} p_{k+1} T^{(k)}` printed in `Manuscript.tex` line 407
evaluates to `p_2 T^{(1)} = 4/9 ≠ 2/9`. -/
theorem erratum_abc_sum_discrepancy :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Ω → ℝ) (X : Ω → Bool) (π : Bool → ℝ) (levels : Fin 2 → ℝ),
      StrictMono levels ∧
      (∀ ω, 0 < Y ω) ∧
      (∫ ω, π (X ω) ∂P = ∫ ω, Y ω ∂P) ∧
      (∀ k : Fin 2, 0 < levelProb P X π levels k) ∧
      unscaledABC P Y X π = 2 / 9 ∧
      (∑ k : Fin (2 - 1),
        levelProb P X π levels ⟨(k : ℕ) + 1, by omega⟩ *
          popAggScore P Y X π levels ⟨(k : ℕ), by omega⟩) = 4 / 9 ∧
      unscaledABC P Y X π ≠
        ∑ k : Fin (2 - 1),
          levelProb P X π levels ⟨(k : ℕ) + 1, by omega⟩ *
            popAggScore P Y X π levels ⟨(k : ℕ), by omega⟩ := by
  let P : Measure Bool :=
    ENNReal.ofReal (1 / 3) • Measure.dirac false + ENNReal.ofReal (2 / 3) • Measure.dirac true
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  let Y : Bool → ℝ := fun b ↦ if b then 1 else 3
  let π : Bool → ℝ := fun b ↦ if b then 2 else 1
  let levels : Fin 2 → ℝ := ![1, 2]
  have hMono : StrictMono levels := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [levels]
  have hp0 : levelProb P id π levels 0 = 1 / 3 := by
    have hev : levelEvent id π (levels 0) = {false} := by
      ext b; cases b <;> simp [mem_levelEvent, π, levels]
    rw [levelProb_def, measureReal_def, hev]
    simp [P, Measure.dirac_apply']
  have hp1 : levelProb P id π levels 1 = 2 / 3 := by
    have hev : levelEvent id π (levels 1) = {true} := by
      ext b; cases b <;> simp [mem_levelEvent, π, levels]
    rw [levelProb_def, measureReal_def, hev]
    simp [P, Measure.dirac_apply', ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  have hp : ∀ k : Fin 2, 0 < levelProb P id π levels k := by
    intro k
    fin_cases k
    · simp only [Fin.zero_eta, hp0]; norm_num
    · simp only [Fin.mk_one, hp1]; norm_num
  have hRange : ∀ᵐ ω ∂P, π (id ω) ∈ Set.range levels :=
    Filter.Eventually.of_forall fun b ↦ by
      cases b
      · exact ⟨0, by simp [π, levels]⟩
      · exact ⟨1, by simp [π, levels]⟩
  have hT0 : popAggScore P Y id π levels 0 = 2 / 3 := by
    have hev : subLevelEvent id π (levels 0) = {false} := by
      ext b; cases b <;> simp [mem_subLevelEvent, π, levels]
    rw [popAggScore_def, hev, integral_indicator (measurableSet_singleton false),
      integral_singleton]
    simp [P, Y, π, measureReal_def, Measure.dirac_apply']
    norm_num
  have hT1 : popAggScore P Y id π levels 1 = 0 := by
    have hev : subLevelEvent id π (levels 1) = Set.univ := by
      ext b; cases b <;> simp [mem_subLevelEvent, π, levels]
    rw [popAggScore_def, hev, Set.indicator_univ, integral_fintype Integrable.of_finite]
    simp [P, Y, π, measureReal_def, Measure.dirac_apply',
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    norm_num
  have habc : unscaledABC P Y id π = 2 / 9 := by
    rw [unscaledABC_eq_sum_levelProb_mul_popAggScore (measurable_of_finite _)
      (measurable_of_finite _) hMono hRange hp, Fin.sum_univ_two, hp0, hp1, hT0, hT1]
    norm_num
  have herr : (∑ k : Fin (2 - 1),
      levelProb P id π levels ⟨(k : ℕ) + 1, by omega⟩ *
        popAggScore P Y id π levels ⟨(k : ℕ), by omega⟩) = 4 / 9 := by
    simp [hp1, hT0]
    norm_num
  refine ⟨Bool, inferInstance, P, hP_prob, Y, id, π, levels, hMono,
    fun b ↦ by cases b <;> simp [Y], ?_, hp, habc, herr, by linarith⟩
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp [P, Y, π, measureReal_def, Measure.dirac_apply',
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  norm_num

end UnscaledABCAndQuadraticTests

end

end Papers.arxiv_2408_05993
