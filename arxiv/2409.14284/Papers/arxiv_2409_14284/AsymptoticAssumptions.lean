module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Flood, Sayed Mostafa, "Survey Data
   Integration for Distribution Function Estimation", arXiv:2409.14284,
   https://arxiv.org/abs/2409.14284. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14284.Defs

/-!
# Asymptotic Assumptions and SRS Verification for Survey Data Integration

This module formalizes varying-space convergence in probability, stochastic boundedness, the
asymptotic regularity conditions (Assumptions 1--7 and the local regression modulus), and simple
random sampling without replacement verification of Assumption 2 from Section 3.2 and Appendix A of
Flood and Mostafa, *Survey Data Integration for Distribution Function Estimation*
(`arXiv:2409.14284`), under standard Lean axioms.

## Main declarations

* `TendstoInProb`, `tendstoInProb_const_iff_tendstoInMeasure`, `IsBigOInProb`,
  `tendsto_integral_sub_of_tendstoInProb`, `tendsto_variance_sub_of_tendstoInProb`.
* `HasSamplingFractionLimits`, `HasInclusionProbBounds`, `HasHTVarianceBound`,
  `hasInclusionProbBounds_of_map_eq_uniformSubsetMeasure`,
  `hasHTVarianceBound_of_map_eq_uniformSubsetMeasure`, `HasPositiveSelectionSeq`,
  `HasRootConsistentParam`, `HasAsymptoticIIDPseudoResiduals`, `HasSmoothPseudoCdfLimit`,
  `HasLocalPseudoCdfVariation`, `HasLocalRegressionModulus`,
  `hasLocalRegressionModulus_of_lipschitz_envelope`,
  `hasLocalRegressionModulus_of_continuous_of_bounded`.

## Source correspondence

Source file: `manuscript.tex`.

* `\label{asymp}`--`\label{a6}`: `HasSamplingFractionLimits`--`HasLocalPseudoCdfVariation`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_14284

/-! ### 1. Varying-Space Convergence in Probability and Stochastic Boundedness -/

section ProbabilityConvergence

/-- Equivalence between `f k → 0` and `∀ η > 0, ∀ᶠ k, f k < η` for eventually nonnegative
real sequences. -/
theorem tendsto_zero_iff_eventually_lt_of_nonneg {f : ℕ → ℝ} (hf : ∀ᶠ k in atTop, 0 ≤ f k) :
    Tendsto f atTop (nhds 0) ↔ ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, f k < η := by
  rw [Metric.tendsto_atTop]; refine ⟨fun h η hη ↦ ?_, fun h η hη ↦ ?_⟩
  · obtain ⟨K, hK⟩ := h η hη; filter_upwards [hf, eventually_ge_atTop K] with k hk0 hkK
    have hk := hK k hkK; rwa [Real.dist_eq, sub_zero, abs_of_nonneg hk0] at hk
  · obtain ⟨K, hK⟩ := eventually_atTop.mp (hf.and (h η hη)); refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hK k hk).1]; exact (hK k hk).2

variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]

/-- Convergence in probability along a sequence of measurable spaces `(Ω k, μ k)`. -/
def TendstoInProb {E : Type*} [PseudoMetricSpace E] (μ : (k : ℕ) → Measure (Ω k))
    (Z : (k : ℕ) → Ω k → E) (z₀ : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (μ k).real {ω | ε ≤ dist (Z k ω) z₀}) atTop (nhds 0)

/-- Definitional unfolding of `TendstoInProb`. -/
theorem tendstoInProb_def {E : Type*} [PseudoMetricSpace E] (μ : (k : ℕ) → Measure (Ω k))
    (Z : (k : ℕ) → Ω k → E) (z₀ : E) : TendstoInProb μ Z z₀ = (∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ (μ k).real {ω | ε ≤ dist (Z k ω) z₀}) atTop (nhds 0)) := rfl

/-- Characterization of `TendstoInProb`. -/
@[simp, grind =] theorem tendstoInProb_iff {E : Type*} [PseudoMetricSpace E]
    (μ : (k : ℕ) → Measure (Ω k)) (Z : (k : ℕ) → Ω k → E) (z₀ : E) : TendstoInProb μ Z z₀ ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun k ↦ (μ k).real {ω | ε ≤ dist (Z k ω) z₀}) atTop (nhds 0) :=
  Iff.rfl

/-- On a fixed finite measure space, `TendstoInProb` agrees with `MeasureTheory.TendstoInMeasure`
toward the constant limit `fun _ ↦ z₀`. -/
theorem tendstoInProb_const_iff_tendstoInMeasure {Ω₀ E : Type*} [MeasurableSpace Ω₀]
    [PseudoMetricSpace E] (μ₀ : Measure Ω₀) [IsFiniteMeasure μ₀] (Z : ℕ → Ω₀ → E) (z₀ : E) :
    TendstoInProb (fun _ ↦ μ₀) Z z₀ ↔
      MeasureTheory.TendstoInMeasure μ₀ Z atTop (fun _ ↦ z₀) := by
  rw [tendstoInProb_iff, MeasureTheory.tendstoInMeasure_iff_dist]
  refine forall₂_congr fun ε _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Measure.real, Function.comp_def, ENNReal.ofReal_toReal (measure_ne_top μ₀ _),
      ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  · simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- Sum of two sequences converging in probability converges in probability to the sum of limits. -/
theorem TendstoInProb.add {E : Type*} [SeminormedAddCommGroup E] {μ : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsFiniteMeasure (μ k)] {X Y : (k : ℕ) → Ω k → E} {x₀ y₀ : E}
    (hX : TendstoInProb μ X x₀) (hY : TendstoInProb μ Y y₀) :
    TendstoInProb μ (fun k ω ↦ X k ω + Y k ω) (x₀ + y₀) := by
  intro ε hε; refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hnot; linarith [dist_add_add_le (X k ω) (Y k ω) x₀ y₀, hnot.1, hnot.2]

/-- Negation preserves convergence in probability. -/
theorem TendstoInProb.neg {E : Type*} [SeminormedAddCommGroup E] {μ : (k : ℕ) → Measure (Ω k)}
    {X : (k : ℕ) → Ω k → E} {x₀ : E} (hX : TendstoInProb μ X x₀) :
    TendstoInProb μ (fun k ω ↦ -X k ω) (-x₀) := fun ε hε ↦ by simpa [dist_neg_neg] using hX ε hε

/-- Difference of two sequences converging in probability converges in probability. -/
theorem TendstoInProb.sub {E : Type*} [SeminormedAddCommGroup E] {μ : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsFiniteMeasure (μ k)] {X Y : (k : ℕ) → Ω k → E} {x₀ y₀ : E}
    (hX : TendstoInProb μ X x₀) (hY : TendstoInProb μ Y y₀) :
    TendstoInProb μ (fun k ω ↦ X k ω - Y k ω) (x₀ - y₀) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

/-- Left multiplication by a constant preserves convergence in probability. -/
theorem TendstoInProb.const_mul {E : Type*} [SeminormedRing E] {μ : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsFiniteMeasure (μ k)] {X : (k : ℕ) → Ω k → E} {x₀ : E} (c : E)
    (hX : TendstoInProb μ X x₀) : TendstoInProb μ (fun k ω ↦ c * X k ω) (c * x₀) := by
  intro ε hε; by_cases hc : ‖c‖ = 0
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    have hemp : {ω | ε ≤ dist (c * X k ω) (c * x₀)} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hle : dist (c * X k ω) (c * x₀) ≤ 0 := by
        rw [dist_eq_norm, ← mul_sub]
        exact (norm_mul_le c (X k ω - x₀)).trans_eq (by rw [hc, zero_mul])
      exact hle.trans_lt hε
    dsimp only; rw [hemp, measureReal_empty]
  · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) (hX (ε / ‖c‖) (div_pos hε hc_pos))
    refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [dist_eq_norm, ← mul_sub] at hω
    exact (div_le_iff₀' hc_pos).mpr ((hω.trans (norm_mul_le c (X k ω - x₀))).trans_eq
      (by rw [dist_eq_norm]))

/-- Composition with a function continuous at the limit preserves convergence in probability. -/
theorem TendstoInProb.continuousAt_comp {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {μ : (k : ℕ) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)] {Z : (k : ℕ) → Ω k → E}
    {z₀ : E} {f : E → F} (hf : ContinuousAt f z₀) (hZ : TendstoInProb μ Z z₀) :
    TendstoInProb μ (fun k ω ↦ f (Z k ω)) (f z₀) := by
  intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) (hZ δ hδ_pos)
  refine measureReal_mono fun ω hω ↦ ?_; simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt; exact (hδ hlt).not_ge hω

/-- Convergence of `L¹` norms to zero implies convergence in probability to zero. -/
theorem tendstoInProb_of_tendsto_integral_abs (μ : (k : ℕ) → Measure (Ω k))
    (Z : (k : ℕ) → Ω k → ℝ) (h_int : ∀ᶠ k in atTop, Integrable (Z k) (μ k))
    (h_tend : Tendsto (fun k ↦ ∫ ω, |Z k ω| ∂(μ k)) atTop (nhds 0)) : TendstoInProb μ Z 0 := by
  intro ε hε; refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h_tend.const_mul ε⁻¹) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [h_int] with k hk_int
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ abs_nonneg (Z k ω))
    hk_int.abs ε
  rw [show {ω | ε ≤ dist (Z k ω) 0} = {ω | ε ≤ |Z k ω|} by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Real.dist_eq, sub_zero]]
  exact (le_inv_mul_iff₀ hε).mpr (by simpa [mul_comm] using hmark)

/-- Uniformly bounded random variables converging in probability in difference have asymptotically
equal expectations across varying probability spaces `(Ω k, μ k)`. -/
theorem tendsto_integral_sub_of_tendstoInProb (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)] (X Y : (k : ℕ) → Ω k → ℝ)
    (hX_meas : ∀ k, AEStronglyMeasurable (X k) (μ k))
    (hY_meas : ∀ k, AEStronglyMeasurable (Y k) (μ k))
    (hbdd : ∃ C ≥ 0, ∀ᶠ k in atTop, ∀ ω, |X k ω| ≤ C ∧ |Y k ω| ≤ C)
    (hdiff : TendstoInProb μ (fun k ω ↦ X k ω - Y k ω) 0) :
    Tendsto (fun k ↦ (∫ ω, X k ω ∂(μ k)) - ∫ ω, Y k ω ∂(μ k)) atTop (nhds 0) := by
  obtain ⟨C, _, hC_ev⟩ := hbdd; rw [Metric.tendsto_atTop]; intro η hη
  have hprob_ev : ∀ᶠ k in atTop, 2 * C * (μ k).real {ω | η / 2 ≤ dist (X k ω - Y k ω) 0} < η / 2 :=
    (by simpa using (hdiff (η / 2) (half_pos hη)).const_mul (2 * C) : Tendsto
      (fun k ↦ 2 * C * (μ k).real {ω | η / 2 ≤ dist (X k ω - Y k ω) 0}) atTop (nhds 0)).eventually
      (gt_mem_nhds (half_pos hη))
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hC_ev.and hprob_ev); refine ⟨K, fun k hk ↦ ?_⟩
  obtain ⟨hCk, hpk⟩ := hK k hk
  have hInt (Z : Ω k → ℝ) (hm : AEStronglyMeasurable Z (μ k)) (hb : ∀ ω, |Z ω| ≤ C) :
      Integrable Z (μ k) := (integrable_const C).mono' hm (ae_of_all _ fun ω ↦ by
    simpa [Real.norm_eq_abs] using hb ω)
  have hX_int := hInt (X k) (hX_meas k) fun ω ↦ (hCk ω).1
  have hY_int := hInt (Y k) (hY_meas k) fun ω ↦ (hCk ω).2
  have hf_meas : AEStronglyMeasurable (fun ω ↦ X k ω - Y k ω) (μ k) := (hX_meas k).sub (hY_meas k)
  let g := hf_meas.mk (fun ω ↦ X k ω - Y k ω)
  have hg_ae : (fun ω ↦ X k ω - Y k ω) =ᵐ[μ k] g := hf_meas.ae_eq_mk
  let S : Set (Ω k) := {ω | η / 2 ≤ |g ω|}
  have hS_meas : MeasurableSet S :=
    (continuous_abs.measurable.comp hf_meas.stronglyMeasurable_mk.measurable) measurableSet_Ici
  have hS_real : (μ k).real S = (μ k).real {ω | η / 2 ≤ dist (X k ω - Y k ω) 0} := by
    refine (measureReal_congr ?_).symm; filter_upwards [hg_ae] with ω hω
    change η / 2 ≤ dist (X k ω - Y k ω) 0 ↔ η / 2 ≤ |g ω|; rw [Real.dist_eq, sub_zero, hω]
  have h_ae_le : ∀ᵐ ω ∂(μ k), |X k ω - Y k ω| ≤ S.indicator (fun _ ↦ 2 * C) ω + η / 2 := by
    filter_upwards [hg_ae] with ω hω; by_cases hmem : ω ∈ S
    · rw [Set.indicator_of_mem hmem]; have h1 := abs_le.mp (hCk ω).1
      have h2 := abs_le.mp (hCk ω).2
      have htri : |X k ω - Y k ω| ≤ 2 * C := abs_le.mpr ⟨by linarith, by linarith⟩; linarith
    · rw [Set.indicator_of_notMem hmem, zero_add]
      have hlt : |g ω| < η / 2 := not_le.mp hmem; rw [← hω] at hlt; exact hlt.le
  have hint_le : ∫ ω, |X k ω - Y k ω| ∂(μ k) ≤ 2 * C * (μ k).real S + η / 2 := by
    calc ∫ ω, |X k ω - Y k ω| ∂(μ k)
        ≤ ∫ ω, (S.indicator (fun _ ↦ 2 * C) ω + η / 2) ∂(μ k) := integral_mono_ae
          (hX_int.sub hY_int).abs (((integrable_const (2 * C)).indicator hS_meas).add
            (integrable_const (η / 2))) h_ae_le
      _ = 2 * C * (μ k).real S + η / 2 := by
          rw [integral_add ((integrable_const (2 * C)).indicator hS_meas) (integrable_const _),
            integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm _ (2 * C),
            integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h_sub_abs : |(∫ ω, X k ω ∂(μ k)) - ∫ ω, Y k ω ∂(μ k)| ≤ ∫ ω, |X k ω - Y k ω| ∂(μ k) := by
    rw [← integral_sub hX_int hY_int]; exact abs_integral_le_integral_abs
  rw [Real.dist_eq, sub_zero]; rw [hS_real] at hint_le; linarith

/-- Uniformly bounded random variables converging in probability in difference have asymptotically
equal variances across varying probability spaces `(Ω k, μ k)`. -/
theorem tendsto_variance_sub_of_tendstoInProb (μ : (k : ℕ) → Measure (Ω k))
    [∀ k, IsProbabilityMeasure (μ k)] (X Y : (k : ℕ) → Ω k → ℝ)
    (hX_meas : ∀ k, AEStronglyMeasurable (X k) (μ k))
    (hY_meas : ∀ k, AEStronglyMeasurable (Y k) (μ k))
    (hbdd : ∃ C ≥ 0, ∀ᶠ k in atTop, ∀ ω, |X k ω| ≤ C ∧ |Y k ω| ≤ C)
    (hdiff : TendstoInProb μ (fun k ω ↦ X k ω - Y k ω) 0) :
    Tendsto (fun k ↦ Var[X k; μ k] - Var[Y k; μ k]) atTop (nhds 0) := by
  obtain ⟨C, hC_nonneg, hC_ev⟩ := hbdd
  have hmean := tendsto_integral_sub_of_tendstoInProb μ X Y hX_meas hY_meas
    ⟨C, hC_nonneg, hC_ev⟩ hdiff
  have hsq_diff : TendstoInProb μ (fun k ω ↦ X k ω ^ 2 - Y k ω ^ 2) 0 := by
    intro ε hε; refine (tendsto_zero_iff_eventually_lt_of_nonneg (Eventually.of_forall fun _ ↦
      measureReal_nonneg)).mpr fun η hη ↦ ?_
    have hprob := ((tendsto_zero_iff_eventually_lt_of_nonneg (Eventually.of_forall fun _ ↦
      measureReal_nonneg)).mp (hdiff (ε / (2 * C + 1)) (by positivity))) η hη
    filter_upwards [hC_ev, hprob] with k hCk hpk
    refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hpk
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
    rw [show |X k ω ^ 2 - Y k ω ^ 2| = |X k ω - Y k ω| * |X k ω + Y k ω| by
      rw [← abs_mul]; congr 1; ring] at hω
    exact (div_le_iff₀ (by positivity : 0 < 2 * C + 1)).mpr (hω.trans (mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (by linarith [(hCk ω).1, (hCk ω).2])) (abs_nonneg _)))
  have hsq_mean := tendsto_integral_sub_of_tendstoInProb μ (fun k ω ↦ X k ω ^ 2)
    (fun k ω ↦ Y k ω ^ 2) (fun k ↦ (hX_meas k).pow 2) (fun k ↦ (hY_meas k).pow 2)
    ⟨C ^ 2, sq_nonneg C, hC_ev.mono fun k hCk ω ↦ by simp only [abs_pow]; exact
      ⟨pow_le_pow_left₀ (abs_nonneg _) (hCk ω).1 2, pow_le_pow_left₀ (abs_nonneg _) (hCk ω).2 2⟩⟩
    hsq_diff
  have hmean_sq : Tendsto (fun k ↦ (∫ ω, X k ω ∂(μ k)) ^ 2 - (∫ ω, Y k ω ∂(μ k)) ^ 2)
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hmean.abs.const_mul (2 * C))
    filter_upwards [hC_ev] with k hCk
    have hI (Z : Ω k → ℝ) (hZm : AEStronglyMeasurable Z (μ k)) (hZb : ∀ ω, |Z ω| ≤ C) :
        |∫ ω, Z ω ∂(μ k)| ≤ C := abs_integral_le_integral_abs.trans
      ((integral_mono ((integrable_const C).mono' hZm (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs] using hZb ω)).abs (integrable_const C) hZb).trans_eq (by simp))
    rw [Real.norm_eq_abs, show (∫ ω, X k ω ∂(μ k)) ^ 2 - (∫ ω, Y k ω ∂(μ k)) ^ 2 =
      ((∫ ω, X k ω ∂(μ k)) - ∫ ω, Y k ω ∂(μ k)) *
        ((∫ ω, X k ω ∂(μ k)) + ∫ ω, Y k ω ∂(μ k)) by ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (((abs_add_le _ _).trans (add_le_add
      (hI (X k) (hX_meas k) fun ω ↦ (hCk ω).1)
      (hI (Y k) (hY_meas k) fun ω ↦ (hCk ω).2))).trans_eq (two_mul C).symm) (abs_nonneg _)
  have h_eq : ∀ᶠ k in atTop, Var[X k; μ k] - Var[Y k; μ k] =
      ((∫ ω, X k ω ^ 2 ∂(μ k)) - ∫ ω, Y k ω ^ 2 ∂(μ k)) -
        ((∫ ω, X k ω ∂(μ k)) ^ 2 - (∫ ω, Y k ω ∂(μ k)) ^ 2) := by
    filter_upwards [hC_ev] with k hCk
    rw [variance_eq_sub (MemLp.of_bound (hX_meas k) C (ae_of_all _ fun ω ↦ by
      simpa [Real.norm_eq_abs] using (hCk ω).1)), variance_eq_sub (MemLp.of_bound (hY_meas k) C
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using (hCk ω).2))]; simp only [Pi.pow_apply]
    ring
  exact (by simpa using hsq_mean.sub hmean_sq : Tendsto (fun k ↦
    ((∫ ω, X k ω ^ 2 ∂(μ k)) - ∫ ω, Y k ω ^ 2 ∂(μ k)) -
      ((∫ ω, X k ω ∂(μ k)) ^ 2 - (∫ ω, Y k ω ∂(μ k)) ^ 2)) atTop (nhds 0)).congr'
    (h_eq.mono fun _ h ↦ h.symm)

/-- Stochastic boundedness `Z_k = O_P(r_k)` across varying spaces `(Ω k, μ k)`. -/
def IsBigOInProb {E : Type*} [SeminormedAddCommGroup E] (μ : (k : ℕ) → Measure (Ω k))
    (Z : (k : ℕ) → Ω k → E) (r : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop, (μ k).real {ω | M * r k < ‖Z k ω‖} < η

/-- Definitional unfolding of `IsBigOInProb`. -/
theorem isBigOInProb_def {E : Type*} [SeminormedAddCommGroup E] (μ : (k : ℕ) → Measure (Ω k))
    (Z : (k : ℕ) → Ω k → E) (r : ℕ → ℝ) : IsBigOInProb μ Z r = (∀ η : ℝ, 0 < η →
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop, (μ k).real {ω | M * r k < ‖Z k ω‖} < η) := rfl

/-- Characterization of `IsBigOInProb`. -/
@[simp, grind =] theorem isBigOInProb_iff {E : Type*} [SeminormedAddCommGroup E]
    (μ : (k : ℕ) → Measure (Ω k)) (Z : (k : ℕ) → Ω k → E) (r : ℕ → ℝ) :
    IsBigOInProb μ Z r ↔ ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ k in atTop, (μ k).real {ω | M * r k < ‖Z k ω‖} < η := Iff.rfl

/-- If `Z_k = O_P(r_k)` and `r_k → 0`, then `Z_k → 0` in probability. -/
theorem IsBigOInProb.tendstoInProb_zero {E : Type*} [SeminormedAddCommGroup E]
    {μ : (k : ℕ) → Measure (Ω k)} [∀ k, IsFiniteMeasure (μ k)] {Z : (k : ℕ) → Ω k → E}
    {r : ℕ → ℝ} (hZ : IsBigOInProb μ Z r) (hr : Tendsto r atTop (nhds 0)) :
    TendstoInProb μ Z 0 := by
  intro ε hε; refine (tendsto_zero_iff_eventually_lt_of_nonneg (Eventually.of_forall fun _ ↦
    measureReal_nonneg)).mpr fun η hη ↦ ?_
  obtain ⟨M, _, hM_ev⟩ := hZ η hη
  have hMr : ∀ᶠ k in atTop, M * r k < ε := (by simpa using hr.const_mul M :
    Tendsto (fun k ↦ M * r k) atTop (nhds 0)).eventually (gt_mem_nhds hε)
  filter_upwards [hM_ev, hMr] with k hk_prob hk_Mr
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hk_prob
  simp only [Set.mem_ofPred_eq, dist_zero_right] at hω ⊢; exact hk_Mr.trans_le hω

end ProbabilityConvergence

/-! ### 2. Asymptotic Assumptions, SRS Verification, and Local Regression Modulus -/

section AsymptoticAssumptions

section SamplingFraction
variable (U : ℕ → Type*) [∀ k, Fintype (U k)] (nA nB : ℕ → ℕ)

/-- Asymptotic sampling-fraction regime: population sizes diverge and sample fractions converge in
`(0, 1)`. -/
def HasSamplingFractionLimits : Prop :=
  Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) atTop atTop ∧ ∃ ηA ∈ Set.Ioo (0 : ℝ) 1,
    ∃ ηB ∈ Set.Ioo (0 : ℝ) 1, ∃ η ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun k ↦ (nA k : ℝ) / Fintype.card (U k)) atTop (nhds ηA) ∧
      Tendsto (fun k ↦ (nB k : ℝ) / Fintype.card (U k)) atTop (nhds ηB) ∧
      Tendsto (fun k ↦ ((nA k + nB k : ℕ) : ℝ) / Fintype.card (U k)) atTop (nhds η)

/-- Definitional unfolding of `HasSamplingFractionLimits`. -/
theorem hasSamplingFractionLimits_def : HasSamplingFractionLimits U nA nB =
    (Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) atTop atTop ∧ ∃ ηA ∈ Set.Ioo (0 : ℝ) 1,
      ∃ ηB ∈ Set.Ioo (0 : ℝ) 1, ∃ η ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun k ↦ (nA k : ℝ) / Fintype.card (U k)) atTop (nhds ηA) ∧
        Tendsto (fun k ↦ (nB k : ℝ) / Fintype.card (U k)) atTop (nhds ηB) ∧
        Tendsto (fun k ↦ ((nA k + nB k : ℕ) : ℝ) / Fintype.card (U k)) atTop (nhds η)) := rfl

/-- Characterization of `HasSamplingFractionLimits`. -/
@[simp, grind =] theorem hasSamplingFractionLimits_iff : HasSamplingFractionLimits U nA nB ↔
    Tendsto (fun k ↦ (Fintype.card (U k) : ℝ)) atTop atTop ∧ ∃ ηA ∈ Set.Ioo (0 : ℝ) 1,
      ∃ ηB ∈ Set.Ioo (0 : ℝ) 1, ∃ η ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun k ↦ (nA k : ℝ) / Fintype.card (U k)) atTop (nhds ηA) ∧
        Tendsto (fun k ↦ (nB k : ℝ) / Fintype.card (U k)) atTop (nhds ηB) ∧
        Tendsto (fun k ↦ ((nA k + nB k : ℕ) : ℝ) / Fintype.card (U k)) atTop (nhds η) := Iff.rfl

end SamplingFraction

/-- Under `HasSamplingFractionLimits`, the probability sample size `nA k` diverges to `+∞`. -/
theorem HasSamplingFractionLimits.tendsto_nA {U : ℕ → Type*} [∀ k, Fintype (U k)]
    {nA nB : ℕ → ℕ} (h : HasSamplingFractionLimits U nA nB) :
    Tendsto (fun k ↦ (nA k : ℝ)) atTop atTop := by
  obtain ⟨hN, ηA, hηA, _, _, _, _, hA, _, _⟩ := h
  exact (hA.pos_mul_atTop hηA.1 hN).congr'
    (hN.eventually_gt_atTop 0 |>.mono fun _ hk ↦ div_mul_cancel₀ _ hk.ne')

/-- Under `HasSamplingFractionLimits`, the nonprobability sample size `nB k` diverges to `+∞`. -/
theorem HasSamplingFractionLimits.tendsto_nB {U : ℕ → Type*} [∀ k, Fintype (U k)]
    {nA nB : ℕ → ℕ} (h : HasSamplingFractionLimits U nA nB) :
    Tendsto (fun k ↦ (nB k : ℝ)) atTop atTop := by
  obtain ⟨hN, _, _, ηB, hηB, _, _, _, hB, _⟩ := h
  exact (hB.pos_mul_atTop hηB.1 hN).congr'
    (hN.eventually_gt_atTop 0 |>.mono fun _ hk ↦ div_mul_cancel₀ _ hk.ne')

/-- Under `HasSamplingFractionLimits`, eventually `2 ≤ nB k` and `1 ≤ Fintype.card (U k)`. -/
theorem HasSamplingFractionLimits.eventually_two_le_nB_and_one_le_card {U : ℕ → Type*}
    [∀ k, Fintype (U k)] {nA nB : ℕ → ℕ} (h : HasSamplingFractionLimits U nA nB) :
    ∀ᶠ k in atTop, 2 ≤ nB k ∧ 1 ≤ Fintype.card (U k) := by
  filter_upwards [h.tendsto_nB.eventually_gt_atTop 1, h.1.eventually_gt_atTop 0] with k hkB hkN
  exact ⟨by exact_mod_cast hkB, by exact_mod_cast hkN⟩

/-- Eventual lower bounds on `nA`, `nB`, population size, and upper bounds on inverse sampling
fractions implied by `HasSamplingFractionLimits`. -/
theorem HasSamplingFractionLimits.exists_eventually_bounds {U : ℕ → Type*}
    [∀ k, Fintype (U k)] {nA nB : ℕ → ℕ} (h : HasSamplingFractionLimits U nA nB) :
    ∃ ηA > 0, ∃ ηB > 0, ∀ᶠ k in atTop, 1 ≤ nA k ∧ 2 ≤ nB k ∧ 1 ≤ Fintype.card (U k) ∧
      (Fintype.card (U k) : ℝ) / nA k ≤ 2 / ηA ∧ (Fintype.card (U k) : ℝ) / nB k ≤ 2 / ηB := by
  have ⟨_, ηA, hηA, ηB, hηB, _, _, hA, hB, _⟩ := h; refine ⟨ηA, hηA.1, ηB, hηB.1, ?_⟩
  filter_upwards [hA.eventually (lt_mem_nhds (half_lt_self hηA.1)),
    hB.eventually (lt_mem_nhds (half_lt_self hηB.1)), h.tendsto_nA.eventually_gt_atTop 0,
    h.eventually_two_le_nB_and_one_le_card] with k hkA hkB hknA ⟨hkB2, hkN1⟩
  have hN_pos : (0 : ℝ) < Fintype.card (U k) := Nat.cast_pos.mpr hkN1
  refine ⟨Nat.cast_pos.mp hknA, hkB2, hkN1, ?_, ?_⟩
  · rw [div_le_div_iff₀ hknA hηA.1]; linarith [(lt_div_iff₀ hN_pos).mp hkA]
  · rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < nB k) hηB.1]
    linarith [(lt_div_iff₀ hN_pos).mp hkB]

section DesignAssumptions
variable {U : ℕ → Type*} [∀ k, Fintype (U k)] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  (μ : (k : ℕ) → Measure (Ω k)) (A : (k : ℕ) → Ω k → Finset (U k)) (nA : ℕ → ℕ)

/-- Uniform first-order inclusion-probability scaling bounds `c₁ ≤ N * π_u / n_A ≤ c₂`. -/
def HasInclusionProbBounds : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∀ k (u : U k),
    c₁ ≤ (Fintype.card (U k) : ℝ) * inclusionProb (μ k) (A k) u / nA k ∧
    (Fintype.card (U k) : ℝ) * inclusionProb (μ k) (A k) u / nA k ≤ c₂

/-- Definitional unfolding of `HasInclusionProbBounds`. -/
theorem hasInclusionProbBounds_def : HasInclusionProbBounds μ A nA =
    (∃ c₁ > 0, ∃ c₂ > 0, ∀ k (u : U k),
      c₁ ≤ (Fintype.card (U k) : ℝ) * inclusionProb (μ k) (A k) u / nA k ∧
      (Fintype.card (U k) : ℝ) * inclusionProb (μ k) (A k) u / nA k ≤ c₂) := rfl

/-- Characterization of `HasInclusionProbBounds`. -/
@[simp, grind =] theorem hasInclusionProbBounds_iff : HasInclusionProbBounds μ A nA ↔
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k (u : U k),
      c₁ ≤ (Fintype.card (U k) : ℝ) * inclusionProb (μ k) (A k) u / nA k ∧
      (Fintype.card (U k) : ℝ) * inclusionProb (μ k) (A k) u / nA k ≤ c₂ := Iff.rfl

/-- Asymptotic Horvitz--Thompson mean variance bound for finite-population arrays with uniformly
bounded `(2 + δ)` moments. -/
def HasHTVarianceBound : Prop :=
  ∀ (Z : (k : ℕ) → U k → ℝ), (∃ δ : ℝ, 0 < δ ∧ ∃ M ≥ 0, ∀ k,
      (Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, |Z k u| ^ ((2 : ℝ) + δ) ≤ M) →
    ∃ c₃ > 0, ∀ k, ((Fintype.card (U k) : ℝ) ^ 2)⁻¹ * ∑ u : U k, ∑ v : U k,
      (jointInclusionProb (μ k) (A k) u v /
        (inclusionProb (μ k) (A k) u * inclusionProb (μ k) (A k) v) - 1) * Z k u * Z k v ≤
      c₃ / nA k

/-- Definitional unfolding of `HasHTVarianceBound`. -/
theorem hasHTVarianceBound_def : HasHTVarianceBound μ A nA =
    (∀ (Z : (k : ℕ) → U k → ℝ), (∃ δ : ℝ, 0 < δ ∧ ∃ M ≥ 0, ∀ k,
        (Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, |Z k u| ^ ((2 : ℝ) + δ) ≤ M) →
      ∃ c₃ > 0, ∀ k, ((Fintype.card (U k) : ℝ) ^ 2)⁻¹ * ∑ u : U k, ∑ v : U k,
        (jointInclusionProb (μ k) (A k) u v /
          (inclusionProb (μ k) (A k) u * inclusionProb (μ k) (A k) v) - 1) * Z k u * Z k v ≤
        c₃ / nA k) := rfl

/-- Characterization of `HasHTVarianceBound`. -/
@[simp, grind =] theorem hasHTVarianceBound_iff : HasHTVarianceBound μ A nA ↔
    ∀ (Z : (k : ℕ) → U k → ℝ), (∃ δ : ℝ, 0 < δ ∧ ∃ M ≥ 0, ∀ k,
        (Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, |Z k u| ^ ((2 : ℝ) + δ) ≤ M) →
      ∃ c₃ > 0, ∀ k, ((Fintype.card (U k) : ℝ) ^ 2)⁻¹ * ∑ u : U k, ∑ v : U k,
        (jointInclusionProb (μ k) (A k) u v /
          (inclusionProb (μ k) (A k) u * inclusionProb (μ k) (A k) v) - 1) * Z k u * Z k v ≤
        c₃ / nA k := Iff.rfl

end DesignAssumptions

/-- Measurability of a finite-set-valued random sample from element-membership measurability. -/
theorem measurable_finset_of_mem {Ω U : Type*} [MeasurableSpace Ω]
    {A : Ω → Finset U} (hA : ∀ u : U, MeasurableSet {ω | u ∈ A ω}) : Measurable A :=
  measurable_finset_iff.mpr fun u ↦ measurableSet_setOfPred.mp (hA u)

private lemma inclusionProb_eq_uniformSubsetMeasure {Ω U : Type*} [MeasurableSpace Ω] [Fintype U]
    {μ : Measure Ω} {A : Ω → Finset U} {q : ℕ}
    (hA : Measurable A) (hmap : μ.map A = uniformSubsetMeasure U q) (u : U) :
    inclusionProb μ A u = inclusionProb (uniformSubsetMeasure U q) id u := by
  rw [inclusionProb_def, inclusionProb_def]
  change μ.real (A ⁻¹' {s : Finset U | u ∈ s}) =
    (uniformSubsetMeasure U q).real {s : Finset U | u ∈ id s}
  rw [← map_measureReal_apply hA (measurableSet_mem_finset u), hmap]; rfl

/-- Simple random sampling without replacement satisfies `HasInclusionProbBounds` with
constants `c₁ = c₂ = 1`. -/
theorem hasInclusionProbBounds_of_map_eq_uniformSubsetMeasure {U : ℕ → Type*}
    [∀ k, Fintype (U k)] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k)) (A : (k : ℕ) → Ω k → Finset (U k)) (nA : ℕ → ℕ)
    (hA_meas : ∀ k u, MeasurableSet {ω | u ∈ A k ω})
    (hmap : ∀ k, (μ k).map (A k) = uniformSubsetMeasure (U k) (nA k))
    (hnA1 : ∀ k, 1 ≤ nA k) (hnAN : ∀ k, nA k ≤ Fintype.card (U k)) :
    HasInclusionProbBounds μ A nA := by
  refine ⟨1, one_pos, 1, one_pos, fun k u ↦ ?_⟩
  rw [inclusionProb_eq_uniformSubsetMeasure (measurable_finset_of_mem (hA_meas k)) (hmap k) u,
    inclusionProb_uniformSubsetMeasure (hnA1 k) (hnAN k) u]
  have hN_ne : (Fintype.card (U k) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := (hnA1 k).trans (hnAN k); omega)
  have hn_ne : (nA k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hnA1 k; omega)
  rw [show (Fintype.card (U k) : ℝ) * ((nA k : ℝ) / Fintype.card (U k)) / nA k = 1 by
    field_simp [hN_ne, hn_ne]]; exact ⟨le_rfl, le_rfl⟩

/-- Simple random sampling without replacement satisfies `HasHTVarianceBound`. -/
theorem hasHTVarianceBound_of_map_eq_uniformSubsetMeasure {U : ℕ → Type*}
    [∀ k, Fintype (U k)] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k)) (A : (k : ℕ) → Ω k → Finset (U k)) (nA : ℕ → ℕ)
    (hA_meas : ∀ k u, MeasurableSet {ω | u ∈ A k ω})
    (hmap : ∀ k, (μ k).map (A k) = uniformSubsetMeasure (U k) (nA k))
    (hU : ∀ k, 2 ≤ Fintype.card (U k)) (hnA1 : ∀ k, 1 ≤ nA k)
    (hnAN : ∀ k, nA k ≤ Fintype.card (U k)) : HasHTVarianceBound μ A nA := by
  intro Z ⟨δ, hδ, M, _, hZ⟩; refine ⟨1 + M, by linarith, fun k ↦ ?_⟩
  have hA : Measurable (A k) := measurable_finset_of_mem (hA_meas k)
  have hprob_unif := isProbabilityMeasure_uniformSubsetMeasure (U := U k) (hnAN k)
  have hprob_k : IsProbabilityMeasure (μ k) := ⟨by
    rw [← Set.preimage_univ (f := A k), ← Measure.map_apply hA MeasurableSet.univ,
      hmap k, measure_univ]⟩
  have hπ_eq (u : U k) : inclusionProb (μ k) (A k) u =
      inclusionProb (uniformSubsetMeasure (U k) (nA k)) id u :=
    inclusionProb_eq_uniformSubsetMeasure hA (hmap k) u
  have hN_pos : (0 : ℝ) < Fintype.card (U k) := Nat.cast_pos.mpr (by have := hU k; omega)
  have hnA_pos : (0 : ℝ) < nA k := Nat.cast_pos.mpr (by have := hnA1 k; omega)
  have hN1_pos : (0 : ℝ) < (Fintype.card (U k) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card (U k) := by exact_mod_cast hU k
    linarith
  have hπ_pos (u : U k) : 0 < inclusionProb (μ k) (A k) u := by
    rw [hπ_eq u, inclusionProb_uniformSubsetMeasure (hnA1 k) (hnAN k) u]; positivity
  let ht := horvitzThompsonEst (μ k) (A k) (Z k)
  let ht_unif := horvitzThompsonEst (uniformSubsetMeasure (U k) (nA k)) id (Z k)
  have hvar_map : Var[ht; μ k] = Var[ht_unif; uniformSubsetMeasure (U k) (nA k)] := by
    rw [show ht = ht_unif ∘ A k from funext fun ω ↦ by
      simp only [ht, ht_unif, Function.comp_apply, horvitzThompsonEst_def]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hπ_eq u], ← hmap k]
    exact (variance_map (hmap k ▸ (measurable_horvitzThompsonEst
      (fun ℓ ↦ measurableSet_mem_finset ℓ) (Z k)).aemeasurable) hA.aemeasurable).symm
  have hht_lp : MemLp ht 2 (μ k) := MemLp.of_bound
    (measurable_horvitzThompsonEst (hA_meas k) (Z k)).aestronglyMeasurable
    (∑ u : U k, |(inclusionProb (μ k) (A k) u)⁻¹ * Z k u|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp [ht]; rw [horvitzThompsonEst_def]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦
        abs_nonneg _))
  have hvar_eq : ∑ u : U k, ∑ v : U k, (jointInclusionProb (μ k) (A k) u v /
      (inclusionProb (μ k) (A k) u * inclusionProb (μ k) (A k) v) - 1) * Z k u * Z k v =
      Var[ht; μ k] := by
    rw [variance_eq_sub hht_lp, integral_horvitzThompsonEst (hA_meas k) fun u _ ↦ hπ_pos u]
    have hsq : (fun ω ↦ ht ω ^ 2) = fun ω ↦ ∑ u ∈ A k ω, ∑ v ∈ A k ω,
        ((inclusionProb (μ k) (A k) u)⁻¹ * Z k u * ((inclusionProb (μ k) (A k) v)⁻¹ * Z k v)) := by
      ext ω; simp only [ht, horvitzThompsonEst_def, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
    have hpi : (∑ u : U k, Z k u) ^ 2 = ∑ u : U k, ∑ v : U k, Z k u * Z k v := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
    change _ = (∫ ω, ht ω ^ 2 ∂(μ k)) - (∑ u : U k, Z k u) ^ 2
    rw [hsq, integral_double_sum_sample_eq (hA_meas k) _, hpi, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by field_simp [(hπ_pos u).ne', (hπ_pos v).ne']
  rw [hvar_eq, hvar_map,
    variance_horvitzThompsonEst_uniformSubsetMeasure (hU k) (hnA1 k) (hnAN k) (Z k)]
  have hratio_le : ((Fintype.card (U k) : ℝ) - nA k) / ((Fintype.card (U k) : ℝ) - 1) ≤ 1 := by
    have : (1 : ℝ) ≤ nA k := by exact_mod_cast hnA1 k
    rw [div_le_one hN1_pos]; linarith
  have hsum_sq_le : ∑ u : U k, Z k u ^ 2 ≤
      (Fintype.card (U k) : ℝ) + ∑ u : U k, |Z k u| ^ ((2 : ℝ) + δ) := by
    calc ∑ u : U k, Z k u ^ 2 ≤ ∑ u : U k, (1 + |Z k u| ^ ((2 : ℝ) + δ)) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_; rw [← sq_abs (Z k u)]
          rcases le_or_gt |Z k u| 1 with hle | hgt
          · linarith [(by nlinarith [abs_nonneg (Z k u)] : |Z k u| ^ 2 ≤ 1),
              Real.rpow_nonneg (abs_nonneg (Z k u)) ((2 : ℝ) + δ)]
          · have h2 : |Z k u| ^ (2 : ℝ) ≤ |Z k u| ^ ((2 : ℝ) + δ) :=
              Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
            rw [Real.rpow_two] at h2; linarith
      _ = (Fintype.card (U k) : ℝ) + ∑ u : U k, |Z k u| ^ ((2 : ℝ) + δ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have havg_sq_le : (Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, Z k u ^ 2 ≤ 1 + M := by
    have hm := mul_le_mul_of_nonneg_left hsum_sq_le (inv_nonneg.mpr hN_pos.le)
    rw [mul_add, inv_mul_cancel₀ hN_pos.ne'] at hm; linarith [hZ k]
  calc ((Fintype.card (U k) : ℝ) ^ 2)⁻¹ *
        ((((Fintype.card (U k) : ℝ) - nA k) / ((nA k : ℝ) * ((Fintype.card (U k) : ℝ) - 1))) *
          ((Fintype.card (U k) : ℝ) * ∑ u : U k, Z k u ^ 2 - (∑ u : U k, Z k u) ^ 2))
      ≤ ((Fintype.card (U k) : ℝ) ^ 2)⁻¹ *
          ((((Fintype.card (U k) : ℝ) - nA k) / ((nA k : ℝ) * ((Fintype.card (U k) : ℝ) - 1))) *
            ((Fintype.card (U k) : ℝ) * ∑ u : U k, Z k u ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (∑ u, Z k u)])
          (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hnAN k))
            (mul_nonneg hnA_pos.le hN1_pos.le))) (inv_nonneg.mpr (sq_nonneg _))
    _ = (((Fintype.card (U k) : ℝ) - nA k) / ((Fintype.card (U k) : ℝ) - 1)) *
          ((nA k : ℝ)⁻¹ * ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, Z k u ^ 2)) := by
        field_simp [hN_pos.ne', hnA_pos.ne', hN1_pos.ne']
    _ ≤ 1 * ((nA k : ℝ)⁻¹ * (1 + M)) := mul_le_mul hratio_le
        (mul_le_mul_of_nonneg_left havg_sq_le (inv_nonneg.mpr hnA_pos.le))
        (by positivity) zero_le_one
    _ = (1 + M) / nA k := by rw [one_mul, div_eq_inv_mul, mul_comm]

/-- Strict positivity of first-order inclusion probabilities for the nonprobability sample sequence
`B`. -/
def HasPositiveSelectionSeq {U : ℕ → Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k)) (B : (k : ℕ) → Ω k → Finset (U k)) : Prop :=
  ∀ k (u : U k), 0 < inclusionProb (μ k) (B k) u

/-- Definitional unfolding of `HasPositiveSelectionSeq`. -/
theorem hasPositiveSelectionSeq_def {U : ℕ → Type*} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k)) (B : (k : ℕ) → Ω k → Finset (U k)) :
    HasPositiveSelectionSeq μ B = (∀ k (u : U k), 0 < inclusionProb (μ k) (B k) u) := rfl

/-- Characterization of `HasPositiveSelectionSeq`. -/
@[simp, grind =] theorem hasPositiveSelectionSeq_iff {U : ℕ → Type*} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : (k : ℕ) → Measure (Ω k))
    (B : (k : ℕ) → Ω k → Finset (U k)) :
    HasPositiveSelectionSeq μ B ↔ ∀ k (u : U k), 0 < inclusionProb (μ k) (B k) u := Iff.rfl

section ParamConsistency
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {q : ℕ} (μ : (k : ℕ) → Measure (Ω k))
  (nB : ℕ → ℕ) (β_hat : (k : ℕ) → Ω k → EuclideanSpace ℝ (Fin q))
  (β_star : EuclideanSpace ℝ (Fin q)) (C_β : Set (EuclideanSpace ℝ (Fin q)))

/-- Root-`n_B` consistency of `β_hat` toward `β_star` inside a compact parameter set `C_β`. -/
def HasRootConsistentParam : Prop :=
  IsCompact C_β ∧ β_star ∈ C_β ∧
    IsBigOInProb μ (fun k ω ↦ β_hat k ω - β_star) (fun k ↦ (Real.sqrt (nB k : ℝ))⁻¹)

/-- Definitional unfolding of `HasRootConsistentParam`. -/
theorem hasRootConsistentParam_def : HasRootConsistentParam μ nB β_hat β_star C_β = (IsCompact C_β ∧
    β_star ∈ C_β ∧ IsBigOInProb μ (fun k ω ↦ β_hat k ω - β_star)
      (fun k ↦ (Real.sqrt (nB k : ℝ))⁻¹)) := rfl

/-- Characterization of `HasRootConsistentParam`. -/
@[simp, grind =] theorem hasRootConsistentParam_iff : HasRootConsistentParam μ nB β_hat β_star C_β ↔
    IsCompact C_β ∧ β_star ∈ C_β ∧ IsBigOInProb μ (fun k ω ↦ β_hat k ω - β_star)
      (fun k ↦ (Real.sqrt (nB k : ℝ))⁻¹) := Iff.rfl

end ParamConsistency

/-- Conditional on `(A, B)`, the pseudo-residuals in `B` have fixed sample size `nB` and are i.i.d.
with law `μ_ε_star` absolutely continuous with respect to Lebesgue measure. -/
def HasAsymptoticIIDPseudoResiduals {U : ℕ → Type*}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {p q : ℕ}
    (μ : (k : ℕ) → Measure (Ω k)) (A B : (k : ℕ) → Ω k → Finset (U k))
    (Y : (k : ℕ) → Ω k → U k → ℝ) (X : (k : ℕ) → U k → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (nB : ℕ → ℕ)
    (β_star : EuclideanSpace ℝ (Fin q)) (μ_ε_star : Measure ℝ) : Prop :=
  (∀ k ω, #(B k ω) = nB k) ∧ μ_ε_star ≪ volume ∧ ∀ k (sA sB : Finset (U k)),
    (μ k) {ω | A k ω = sA ∧ B k ω = sB} ≠ 0 →
      iIndepFun (fun (j : sB) ω ↦ modelResidual (Y k ω) (X k) m ν j.1 β_star)
        ((μ k)[| {ω | A k ω = sA ∧ B k ω = sB}]) ∧
      ∀ j : sB, HasLaw (fun ω ↦ modelResidual (Y k ω) (X k) m ν j.1 β_star) μ_ε_star
        ((μ k)[| {ω | A k ω = sA ∧ B k ω = sB}])

/-- Definitional unfolding of `HasAsymptoticIIDPseudoResiduals`. -/
theorem hasAsymptoticIIDPseudoResiduals_def {U : ℕ → Type*}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {p q : ℕ}
    (μ : (k : ℕ) → Measure (Ω k)) (A B : (k : ℕ) → Ω k → Finset (U k))
    (Y : (k : ℕ) → Ω k → U k → ℝ) (X : (k : ℕ) → U k → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (nB : ℕ → ℕ)
    (β_star : EuclideanSpace ℝ (Fin q)) (μ_ε_star : Measure ℝ) :
    HasAsymptoticIIDPseudoResiduals μ A B Y X m ν nB β_star μ_ε_star =
      ((∀ k ω, #(B k ω) = nB k) ∧ μ_ε_star ≪ volume ∧ ∀ k (sA sB : Finset (U k)),
        (μ k) {ω | A k ω = sA ∧ B k ω = sB} ≠ 0 →
          iIndepFun (fun (j : sB) ω ↦ modelResidual (Y k ω) (X k) m ν j.1 β_star)
            ((μ k)[| {ω | A k ω = sA ∧ B k ω = sB}]) ∧
          ∀ j : sB, HasLaw (fun ω ↦ modelResidual (Y k ω) (X k) m ν j.1 β_star) μ_ε_star
            ((μ k)[| {ω | A k ω = sA ∧ B k ω = sB}])) := rfl

/-- Characterization of `HasAsymptoticIIDPseudoResiduals`. -/
@[simp, grind =] theorem hasAsymptoticIIDPseudoResiduals_iff {U : ℕ → Type*}
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {p q : ℕ}
    (μ : (k : ℕ) → Measure (Ω k)) (A B : (k : ℕ) → Ω k → Finset (U k))
    (Y : (k : ℕ) → Ω k → U k → ℝ) (X : (k : ℕ) → U k → EuclideanSpace ℝ (Fin p))
    (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
    (ν : EuclideanSpace ℝ (Fin p) → ℝ) (nB : ℕ → ℕ)
    (β_star : EuclideanSpace ℝ (Fin q)) (μ_ε_star : Measure ℝ) :
    HasAsymptoticIIDPseudoResiduals μ A B Y X m ν nB β_star μ_ε_star ↔
      (∀ k ω, #(B k ω) = nB k) ∧ μ_ε_star ≪ volume ∧ ∀ k (sA sB : Finset (U k)),
        (μ k) {ω | A k ω = sA ∧ B k ω = sB} ≠ 0 →
          iIndepFun (fun (j : sB) ω ↦ modelResidual (Y k ω) (X k) m ν j.1 β_star)
            ((μ k)[| {ω | A k ω = sA ∧ B k ω = sB}]) ∧
          ∀ j : sB, HasLaw (fun ω ↦ modelResidual (Y k ω) (X k) m ν j.1 β_star) μ_ε_star
            ((μ k)[| {ω | A k ω = sA ∧ B k ω = sB}]) := Iff.rfl

section PseudoCdfAssumptions

variable {U : ℕ → Type*} [∀ k, Fintype (U k)] {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {p q : ℕ} (μ : (k : ℕ) → Measure (Ω k)) (Y : (k : ℕ) → Ω k → U k → ℝ)
  (X : (k : ℕ) → U k → EuclideanSpace ℝ (Fin p))
  (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
  (ν : EuclideanSpace ℝ (Fin p) → ℝ)

/-- Uniform convergence in probability of `popPseudoCdf` on `C_β` to a `C²`, uniformly continuous
limit `F_lim t` on a neighborhood of `C_β`. -/
def HasSmoothPseudoCdfLimit (C_β : Set (EuclideanSpace ℝ (Fin q)))
    (F_lim : ℝ → EuclideanSpace ℝ (Fin q) → ℝ) (t : ℝ) : Prop :=
  (∀ ε > 0, Tendsto (fun k ↦ (μ k).real {ω | ∃ β ∈ C_β,
      ε ≤ |popPseudoCdf (Y k ω) (X k) m ν β t - F_lim t β|}) atTop (nhds 0)) ∧
    ∃ V ∈ nhdsSet C_β, UniformContinuousOn (F_lim t) V ∧ ContDiffOn ℝ 2 (F_lim t) V

/-- Definitional unfolding of `HasSmoothPseudoCdfLimit`. -/
theorem hasSmoothPseudoCdfLimit_def (C_β : Set (EuclideanSpace ℝ (Fin q)))
    (F_lim : ℝ → EuclideanSpace ℝ (Fin q) → ℝ) (t : ℝ) :
    HasSmoothPseudoCdfLimit μ Y X m ν C_β F_lim t =
      ((∀ ε > 0, Tendsto (fun k ↦ (μ k).real {ω | ∃ β ∈ C_β,
          ε ≤ |popPseudoCdf (Y k ω) (X k) m ν β t - F_lim t β|}) atTop (nhds 0)) ∧
        ∃ V ∈ nhdsSet C_β, UniformContinuousOn (F_lim t) V ∧ ContDiffOn ℝ 2 (F_lim t) V) := rfl

/-- Characterization of `HasSmoothPseudoCdfLimit`. -/
@[simp, grind =] theorem hasSmoothPseudoCdfLimit_iff (C_β : Set (EuclideanSpace ℝ (Fin q)))
    (F_lim : ℝ → EuclideanSpace ℝ (Fin q) → ℝ) (t : ℝ) :
    HasSmoothPseudoCdfLimit μ Y X m ν C_β F_lim t ↔
      (∀ ε > 0, Tendsto (fun k ↦ (μ k).real {ω | ∃ β ∈ C_β,
          ε ≤ |popPseudoCdf (Y k ω) (X k) m ν β t - F_lim t β|}) atTop (nhds 0)) ∧
        ∃ V ∈ nhdsSet C_β, UniformContinuousOn (F_lim t) V ∧ ContDiffOn ℝ 2 (F_lim t) V := Iff.rfl

/-- Local fluctuation control for `popPseudoCdf` and residual indicators under deterministic
perturbations `β* + n_B^{-α} s` for `α ∈ (1/4, 1/2]` and compact `C_s`. -/
def HasLocalPseudoCdfVariation (nB : ℕ → ℕ) (β_star : EuclideanSpace ℝ (Fin q))
    (F_lim : ℝ → EuclideanSpace ℝ (Fin q) → ℝ) (t : ℝ) : Prop :=
  ∀ α ∈ Set.Ioc ((1 : ℝ) / 4) (1 / 2), ∀ C_s : Set (EuclideanSpace ℝ (Fin q)), IsCompact C_s →
    ∀ s ∈ C_s, TendstoInProb μ (fun k ω ↦ (nB k : ℝ) ^ α *
      |popPseudoCdf (Y k ω) (X k) m ν (β_star + ((nB k : ℝ) ^ (-α)) • s) t -
        popPseudoCdf (Y k ω) (X k) m ν β_star t -
        F_lim t (β_star + ((nB k : ℝ) ^ (-α)) • s) + F_lim t β_star|) 0 ∧
      ∃ C ≥ 0, ∀ᶠ k in atTop, ∫ ω, ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k,
        (Fintype.card (U k) : ℝ)⁻¹ * ∑ v : U k,
          |(if modelResidual (Y k ω) (X k) m ν v (β_star + ((nB k : ℝ) ^ (-α)) • s) ≤
              stdThreshold (X k) m ν u t (β_star + ((nB k : ℝ) ^ (-α)) • s) then (1 : ℝ) else 0) -
            (if modelResidual (Y k ω) (X k) m ν v β_star ≤ stdThreshold (X k) m ν u t β_star
              then 1 else 0)|) ∂(μ k) ≤ C * (nB k : ℝ) ^ (-α)

/-- Definitional unfolding of `HasLocalPseudoCdfVariation`. -/
theorem hasLocalPseudoCdfVariation_def (nB : ℕ → ℕ) (β_star : EuclideanSpace ℝ (Fin q))
    (F_lim : ℝ → EuclideanSpace ℝ (Fin q) → ℝ) (t : ℝ) :
    HasLocalPseudoCdfVariation μ Y X m ν nB β_star F_lim t =
      (∀ α ∈ Set.Ioc ((1 : ℝ) / 4) (1 / 2), ∀ C_s : Set (EuclideanSpace ℝ (Fin q)), IsCompact C_s →
        ∀ s ∈ C_s, TendstoInProb μ (fun k ω ↦ (nB k : ℝ) ^ α *
          |popPseudoCdf (Y k ω) (X k) m ν (β_star + ((nB k : ℝ) ^ (-α)) • s) t -
            popPseudoCdf (Y k ω) (X k) m ν β_star t -
            F_lim t (β_star + ((nB k : ℝ) ^ (-α)) • s) + F_lim t β_star|) 0 ∧
          ∃ C ≥ 0, ∀ᶠ k in atTop, ∫ ω, ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k,
            (Fintype.card (U k) : ℝ)⁻¹ * ∑ v : U k,
              |(if modelResidual (Y k ω) (X k) m ν v (β_star + ((nB k : ℝ) ^ (-α)) • s) ≤
                  stdThreshold (X k) m ν u t (β_star + ((nB k : ℝ) ^ (-α)) • s)
                  then (1 : ℝ) else 0) -
                (if modelResidual (Y k ω) (X k) m ν v β_star ≤ stdThreshold (X k) m ν u t β_star
                  then 1 else 0)|) ∂(μ k) ≤ C * (nB k : ℝ) ^ (-α)) := rfl

/-- Characterization of `HasLocalPseudoCdfVariation`. -/
@[simp, grind =] theorem hasLocalPseudoCdfVariation_iff (nB : ℕ → ℕ)
    (β_star : EuclideanSpace ℝ (Fin q)) (F_lim : ℝ → EuclideanSpace ℝ (Fin q) → ℝ) (t : ℝ) :
    HasLocalPseudoCdfVariation μ Y X m ν nB β_star F_lim t ↔
      ∀ α ∈ Set.Ioc ((1 : ℝ) / 4) (1 / 2), ∀ C_s : Set (EuclideanSpace ℝ (Fin q)), IsCompact C_s →
        ∀ s ∈ C_s, TendstoInProb μ (fun k ω ↦ (nB k : ℝ) ^ α *
          |popPseudoCdf (Y k ω) (X k) m ν (β_star + ((nB k : ℝ) ^ (-α)) • s) t -
            popPseudoCdf (Y k ω) (X k) m ν β_star t -
            F_lim t (β_star + ((nB k : ℝ) ^ (-α)) • s) + F_lim t β_star|) 0 ∧
          ∃ C ≥ 0, ∀ᶠ k in atTop, ∫ ω, ((Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k,
            (Fintype.card (U k) : ℝ)⁻¹ * ∑ v : U k,
              |(if modelResidual (Y k ω) (X k) m ν v (β_star + ((nB k : ℝ) ^ (-α)) • s) ≤
                  stdThreshold (X k) m ν u t (β_star + ((nB k : ℝ) ^ (-α)) • s)
                  then (1 : ℝ) else 0) -
                (if modelResidual (Y k ω) (X k) m ν v β_star ≤ stdThreshold (X k) m ν u t β_star
                  then 1 else 0)|) ∂(μ k) ≤ C * (nB k : ℝ) ^ (-α) := Iff.rfl

end PseudoCdfAssumptions

/-- Membership in `@Finset.filter U P (Classical.decPred _) Finset.univ`. -/
theorem mem_classical_filter_univ_iff {U : Type*} [Fintype U] (P : U → Prop) (u : U) :
    u ∈ @Finset.filter U P (Classical.decPred _) Finset.univ ↔ P u :=
  (@Finset.mem_filter U P (Classical.decPred _) Finset.univ u).trans (by simp)

private lemma classical_filter_univ_eq_empty_iff {U : Type*} [Fintype U] (P : U → Prop) :
    @Finset.filter U P (Classical.decPred _) Finset.univ = ∅ ↔ ∀ u : U, ¬ P u := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h u hu ↦ h u ((mem_classical_filter_univ_iff P u).mpr hu),
    fun h u hu ↦ h u ((mem_classical_filter_univ_iff P u).mp hu)⟩

section RegressionModulus
variable {U : ℕ → Type*} [∀ k, Fintype (U k)] {p q : ℕ}
  (X : (k : ℕ) → U k → EuclideanSpace ℝ (Fin p))
  (m : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → ℝ)
  (ν : EuclideanSpace ℝ (Fin p) → ℝ) (β_star : EuclideanSpace ℝ (Fin q))

/-- Local standardized regression modulus: for every exceptional fraction `ε > 0` and tolerance
`τ > 0`, there is `δ > 0` such that eventually at most an `ε`-fraction of the population has
`|(m(X_u; β) - m(X_u; β*)) / ν(X_u)| > τ` for some `β ∈ closedBall β* δ`. -/
def HasLocalRegressionModulus : Prop :=
  ∀ ε > 0, ∀ τ > 0, ∃ δ > 0, ∀ᶠ k in atTop,
    (#(@Finset.filter (U k) (fun u : U k ↦ ¬ ∀ β ∈ Metric.closedBall β_star δ,
        |(m (X k u) β - m (X k u) β_star) / ν (X k u)| ≤ τ)
      (Classical.decPred _) Finset.univ) : ℝ) / Fintype.card (U k) ≤ ε

/-- Definitional unfolding of `HasLocalRegressionModulus`. -/
theorem hasLocalRegressionModulus_def : HasLocalRegressionModulus X m ν β_star =
    (∀ ε > 0, ∀ τ > 0, ∃ δ > 0, ∀ᶠ k in atTop,
      (#(@Finset.filter (U k) (fun u : U k ↦ ¬ ∀ β ∈ Metric.closedBall β_star δ,
          |(m (X k u) β - m (X k u) β_star) / ν (X k u)| ≤ τ)
        (Classical.decPred _) Finset.univ) : ℝ) / Fintype.card (U k) ≤ ε) := rfl

/-- Characterization of `HasLocalRegressionModulus`. -/
@[simp, grind =] theorem hasLocalRegressionModulus_iff : HasLocalRegressionModulus X m ν β_star ↔
    ∀ ε > 0, ∀ τ > 0, ∃ δ > 0, ∀ᶠ k in atTop,
      (#(@Finset.filter (U k) (fun u : U k ↦ ¬ ∀ β ∈ Metric.closedBall β_star δ,
          |(m (X k u) β - m (X k u) β_star) / ν (X k u)| ≤ τ)
        (Classical.decPred _) Finset.univ) : ℝ) / Fintype.card (U k) ≤ ε := Iff.rfl

/-- An `L^1`-averaged local Lipschitz envelope around `β_star` implies
`HasLocalRegressionModulus`, covering linear and GLM models with unbounded covariates. -/
theorem hasLocalRegressionModulus_of_lipschitz_envelope
    (hLip : ∃ r₀ > 0, ∃ M_L ≥ 0, ∃ L : (k : ℕ) → U k → ℝ,
      (∀ k u, 0 ≤ L k u) ∧ (∀ k, (Fintype.card (U k) : ℝ)⁻¹ * ∑ u : U k, L k u ≤ M_L) ∧
      (∀ k u, ∀ β ∈ Metric.closedBall β_star r₀,
        |(m (X k u) β - m (X k u) β_star) / ν (X k u)| ≤ L k u * ‖β - β_star‖)) :
    HasLocalRegressionModulus X m ν β_star := by
  obtain ⟨r₀, hr₀, M_L, hM_L, L, hL_nonneg, hL_avg, hL_bound⟩ := hLip
  intro ε hε τ hτ; let δ := min r₀ (τ * ε / (M_L + 1))
  have hδ_pos : 0 < δ := lt_min hr₀ (by positivity)
  refine ⟨δ, hδ_pos, Eventually.of_forall fun k ↦ ?_⟩; by_cases hU : Fintype.card (U k) = 0
  · simp [hU, hε.le]
  · have hN_pos : (0 : ℝ) < Fintype.card (U k) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU)
    let bad := @Finset.filter (U k) (fun u : U k ↦ ¬ ∀ β ∈ Metric.closedBall β_star δ,
        |(m (X k u) β - m (X k u) β_star) / ν (X k u)| ≤ τ) (Classical.decPred _) Finset.univ
    have hbad_L : ∀ u ∈ bad, τ / δ ≤ L k u := fun u hu ↦ by
      have hnot := (mem_classical_filter_univ_iff _ u).mp hu; push Not at hnot
      obtain ⟨β, hβ_ball, hβ_gt⟩ := hnot
      have hdist : ‖β - β_star‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hβ_ball
      exact (div_le_iff₀ hδ_pos).mpr (hβ_gt.trans_le ((hL_bound k u β
        (Metric.closedBall_subset_closedBall (min_le_left _ _) hβ_ball)).trans
        (mul_le_mul_of_nonneg_left hdist (hL_nonneg k u)))).le
    have hfrac : (#bad : ℝ) / Fintype.card (U k) * (τ / δ) ≤ M_L := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
      have hsum : (#bad : ℝ) * (τ / δ) ≤ ∑ u : U k, L k u :=
        (by rw [Finset.sum_const, nsmul_eq_mul] : (#bad : ℝ) * (τ / δ) =
          ∑ _u ∈ bad, (τ / δ)).trans_le ((Finset.sum_le_sum hbad_L).trans
          (Finset.sum_le_univ_sum_of_nonneg fun u ↦ hL_nonneg k u))
      linarith [(inv_mul_le_iff₀ hN_pos).mp (hL_avg k)]
    have hM_mul : M_L * (δ / τ) ≤ ε := by
      have h1 : δ ≤ τ * ε / (M_L + 1) := min_le_right _ _
      have h2 : δ / τ ≤ ε / (M_L + 1) := (div_le_div_iff₀ hτ (by positivity)).mpr
        ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq
          (by field_simp [(by positivity : M_L + 1 ≠ 0)]))
      exact (mul_le_mul_of_nonneg_left h2 hM_L).trans
        (by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith)
    change (#bad : ℝ) / Fintype.card (U k) ≤ ε
    calc (#bad : ℝ) / Fintype.card (U k)
        = ((#bad : ℝ) / Fintype.card (U k) * (τ / δ)) * (δ / τ) := by
          field_simp [hτ.ne', hδ_pos.ne']
      _ ≤ M_L * (δ / τ) := mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ ≤ ε := hM_mul

/-- Continuity of `m` and `ν > 0` with uniformly bounded covariates implies
`HasLocalRegressionModulus`. -/
theorem hasLocalRegressionModulus_of_continuous_of_bounded
    (hm_cont : Continuous (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦ m z.1 z.2))
    (hν_cont : Continuous ν) (hν_pos : ∀ x, 0 < ν x)
    (hX_bdd : ∃ K ≥ 0, ∀ k u, ‖X k u‖ ≤ K) : HasLocalRegressionModulus X m ν β_star := by
  obtain ⟨K, _, hK⟩ := hX_bdd
  let g : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ :=
    fun z ↦ (m z.1 z.2 - m z.1 β_star) / ν z.1
  have hg_unif : UniformContinuousOn g (Metric.closedBall 0 K ×ˢ Metric.closedBall β_star 1) :=
    ((isCompact_closedBall 0 K).prod
      (isCompact_closedBall β_star 1)).uniformContinuousOn_of_continuous
      ((hm_cont.sub (hm_cont.comp (continuous_fst.prodMk continuous_const))).div
        (hν_cont.comp continuous_fst) fun z ↦ (hν_pos z.1).ne').continuousOn
  intro ε hε τ hτ; obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hg_unif τ hτ
  refine ⟨min 1 (δ₀ / 2), lt_min one_pos (half_pos hδ₀_pos), Eventually.of_forall fun k ↦ ?_⟩
  have hemp : @Finset.filter (U k) (fun u : U k ↦ ¬ ∀ β ∈ Metric.closedBall β_star (min 1 (δ₀ / 2)),
      |(m (X k u) β - m (X k u) β_star) / ν (X k u)| ≤ τ)
      (Classical.decPred _) Finset.univ = ∅ := by
    rw [classical_filter_univ_eq_empty_iff]; intro u hnot; apply hnot; intro β hβ
    have hx_mem : X k u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) K := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hK k u
    have hdist : dist (X k u, β) (X k u, β_star) < δ₀ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (Metric.mem_closedBall.mp hβ).trans_lt
        (by linarith [min_le_right 1 (δ₀ / 2), half_lt_self hδ₀_pos])
    have hdiff := hδ₀ (X k u, β) ⟨hx_mem, Metric.closedBall_subset_closedBall (min_le_left _ _) hβ⟩
      (X k u, β_star) ⟨hx_mem, Metric.mem_closedBall_self zero_le_one⟩ hdist
    have hg0 : g (X k u, β_star) = 0 := by simp [g]
    rw [hg0, Real.dist_eq, sub_zero] at hdiff; exact hdiff.le
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; exact hε.le

end RegressionModulus

end AsymptoticAssumptions

end Papers.arxiv_2409_14284
