module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Sanjeev Kulkarni, H. Vincent
   Poor, Taposh Banerjee, Vahid Tarokh, "Asymptotically Optimal Change Detection for
   Unnormalized Pre- and Post-Change Distributions", arXiv:2410.14615 (v1),
   https://arxiv.org/abs/2410.14615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2410_14615.Defs

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.StrongLaw

/-!
# Detection Delay Analysis for LPA-CUSUM

This module formalizes the detection-delay analysis of Algorithm 1 in Adibi et al.,
*Asymptotically Optimal Change Detection for Unnormalized Pre- and Post-Change Distributions*
(`arXiv:2410.14615v1`), under standard Lean axioms:

- Post-change mean identity `integral_lpaIncrement_postChange`, oracle sample-average variance
  bounds `variance_oracleAverage_eq`, `variance_oracleAverage_le`,
  `variance_avg_oracle_centered_le`, and the weak law of large numbers for post-change block sums
  `tendsto_prob_lpaPartialSum_div` (Appendix D, Lemma `lemma:delay`).
- Full first-order asymptotic equivalence for both Lorden's worst-case average detection delay
  `lpaCusum_wadd_asymptotic` and Pollak's conditional average detection delay
  `lpaCusum_cadd_asymptotic`, together with eventual finiteness `eventually_wadd_lpaCusum_ne_top`
  and `eventually_cadd_lpaCusum_ne_top` (§5.2 and Appendix D, Theorem `thm:delay`).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory InformationTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2410_14615

/-! ### Private probability and deterministic helpers -/

private lemma tendsto_measure_of_ae_eventually_notMem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {E : ℕ → Set Ω}
    (hE_meas : ∀ n, NullMeasurableSet (E n) μ)
    (hae : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ E n) :
    Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0) := by
  let A : ℕ → Set Ω := fun N ↦ ⋃ k ≥ N, E k
  have hA_meas : ∀ N, NullMeasurableSet (A N) μ := fun N ↦
    NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦ hE_meas k
  have hA_anti : Antitone A := fun m n hmn ω hω ↦ by
    simp only [A, mem_iUnion] at hω ⊢
    rcases hω with ⟨k, hkn, hk⟩
    exact ⟨k, hmn.trans hkn, hk⟩
  have hA_inter : μ (⋂ N, A N) = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
    simp only [A, mem_iInter, mem_iUnion] at hω
    intro hEv
    rcases eventually_atTop.mp hEv with ⟨N, hN⟩
    rcases hω N with ⟨k, hkN, hk⟩
    exact hN k hkN hk
  have hA_tendsto : Tendsto (fun N ↦ μ (A N)) atTop (𝓝 0) := by
    rw [← hA_inter]
    exact tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top μ (A 0)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA_tendsto
    (fun _ ↦ bot_le) (fun N ↦ measure_mono ?_)
  intro ω hω
  exact mem_iUnion₂.mpr ⟨N, le_rfl, hω⟩

private lemma tendsto_measure_of_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {l δ : ℝ} (hδ : 0 < δ)
    (hf_meas : ∀ k, AEMeasurable (f k) μ)
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f k ω) atTop (𝓝 l)) :
    Tendsto (fun k ↦ μ {ω | δ ≤ |f k ω - l|}) atTop (𝓝 0) := by
  refine tendsto_measure_of_ae_eventually_notMem (fun k ↦ ?_) ?_
  · have hm : AEMeasurable (fun ω ↦ |f k ω - l|) μ :=
      (continuous_abs.comp (continuous_sub_right l)).measurable.comp_aemeasurable (hf_meas k)
    exact hm.nullMeasurable measurableSet_Ici
  · filter_upwards [hae] with ω hω
    have hlt : ∀ᶠ k in atTop, |f k ω - l| < δ := by
      simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp hω δ hδ)
    exact hlt.mono fun k hk hle ↦ hk.not_ge hle

private lemma variance_sum_of_pairwise_indep {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ] {s : Finset ι} {f : ι → Ω → ℝ}
    (hindep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ⟂ᵢ[μ] f j)
    (hmem : ∀ i ∈ s, MemLp (f i) 2 μ) :
    Var[∑ i ∈ s, f i; μ] = ∑ i ∈ s, Var[f i; μ] := by
  classical
  rw [variance_sum' hmem]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact covariance_self (hmem i hi).aemeasurable
  · intro j hj hji
    exact (hindep i hi j hj hji.symm).covariance_eq_zero (hmem i hi) (hmem j hj)
  · intro hi'; exact absurd hi hi'

private lemma identDistrib_finset_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P₁ P₂ : @Measure Ω mΩ}
    {U V : ℕ → Ω → ℝ}
    (hU_indep : iIndepFun U P₁) (hV_indep : iIndepFun V P₂)
    (hident : ∀ j, IdentDistrib (U j) (V j) P₁ P₂) (k : ℕ) :
    IdentDistrib (fun ω ↦ ∑ j ∈ Finset.range k, U j ω)
      (fun ω ↦ ∑ j ∈ Finset.range k, V j ω) P₁ P₂ :=
  (IdentDistrib.pi hident hU_indep hV_indep).comp
    (Finset.measurable_sum (Finset.range k) fun j _ ↦ measurable_pi_apply j)

private lemma delayExcessENN_eq_tsum_ite (ν : ℕ) (x : ℕ∞) :
    (if (ν : ℕ∞) ≤ x then ENat.toENNReal (x - (ν : ℕ∞)) + 1 else 0) =
      ∑' m : ℕ, if ((ν + m : ℕ) : ℕ∞) ≤ x then (1 : ℝ≥0∞) else 0 := by
  cases x with
  | top =>
    simp only [le_top, ↓reduceIte, ENat.top_sub_natCast, ENat.toENNReal_top, top_add]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe n =>
    by_cases hνn : ν ≤ n
    · have hle : (ν : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hνn
      simp only [hle, ↓reduceIte, ← ENat.natCast_sub, ENat.toENNReal_coe]
      have hcast : ((n - ν : ℕ) : ℝ≥0∞) + 1 = ((n - ν + 1 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast, tsum_eq_sum (s := Finset.range (n - ν + 1))]
      · calc ((n - ν + 1 : ℕ) : ℝ≥0∞)
            = ∑ _m ∈ Finset.range (n - ν + 1), (1 : ℝ≥0∞) := by simp
          _ = ∑ m ∈ Finset.range (n - ν + 1),
                if ((ν + m : ℕ) : ℕ∞) ≤ (n : ℕ∞) then (1 : ℝ≥0∞) else 0 := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hle' : ((ν + m : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
                have := Finset.mem_range.mp hm
                exact_mod_cast (show ν + m ≤ n by omega)
              exact (ite_eq_left_iff.mpr fun h ↦ absurd hle' h).symm
      · intro m hm
        have hnot' : ¬ ((ν + m : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
          rw [Finset.mem_range] at hm
          intro h
          have : ν + m ≤ n := by exact_mod_cast h
          omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot'
    · have hnot : ¬ (ν : ℕ∞) ≤ (n : ℕ∞) := by
        intro h; exact hνn (by exact_mod_cast h)
      simp only [hnot, ↓reduceIte]
      symm
      refine tsum_eq_zero_iff.mpr fun m ↦ ?_
      have hnot' : ¬ ((ν + m : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by
        intro h; have : ν + m ≤ n := by exact_mod_cast h
        omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot'

private lemma delayExcessENN_eq_tsum_indicator {Ω : Type*} (ν : ℕ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    delayExcessENN ν τ ω =
      ∑' m : ℕ, ({ω' | ((ν + m : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator (1 : Ω → ℝ≥0∞) ω := by
  rw [delayExcessENN_apply]
  let x : ℕ∞ := τ ω
  trans ∑' m : ℕ, if ((ν + m : ℕ) : ℕ∞) ≤ x then (1 : ℝ≥0∞) else 0
  · exact delayExcessENN_eq_tsum_ite ν x
  · refine tsum_congr fun m ↦ ?_
    by_cases h : ((ν + m : ℕ) : WithTop ℕ) ≤ τ ω
    · rw [Set.indicator_of_mem h]
      exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc
    · rw [Set.indicator_of_notMem h]
      exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

private lemma natCast_le_toENNReal_sub_one {N : ℕ} {x : ℕ∞} (hx : (N : ℕ∞) < x) :
    (N : ℝ≥0∞) ≤ ENat.toENNReal (x - (1 : ℕ∞)) := by
  cases x with
  | top => simp
  | coe r =>
    have hr : N < r := Nat.cast_lt.mp hx
    change (N : ℝ≥0∞) ≤ ENat.toENNReal ((r : ℕ∞) - ((1 : ℕ) : ℕ∞))
    rw [← ENat.natCast_sub, ENat.toENNReal_coe]
    exact_mod_cast (show N ≤ r - 1 by omega)

private lemma cusumProcess_le_of_tendsto_avg {Ω : Type*} {Z : ℕ → Ω → ℝ} {ω : Ω} {μ ρ : ℝ}
    (hμ : 0 < μ) (hρ : 0 < ρ)
    (htend : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, Z j ω) / (n : ℝ)) atTop (𝓝 μ)) :
    ∀ᶠ N : ℕ in atTop, ∀ m ≤ N, cusumProcess Z m ω ≤ (μ + ρ) * (N : ℝ) := by
  let S : ℕ → ℝ := fun n ↦ ∑ j ∈ Finset.range n, Z j ω
  have hEv := Metric.tendsto_atTop.mp htend (ρ / 4) (by linarith)
  rcases hEv with ⟨M, hM⟩
  let C : ℝ := ∑ j ∈ Finset.range M, |S j - μ * (j : ℝ)|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbound : ∀ n : ℕ, |S n - μ * (n : ℝ)| ≤ C + (ρ / 4) * (n : ℝ) := by
    intro n
    by_cases hn : n < M
    · have hle : |S n - μ * (n : ℝ)| ≤ C :=
        Finset.single_le_sum (f := fun j ↦ |S j - μ * (j : ℝ)|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hn)
      have hnn : 0 ≤ (ρ / 4) * (n : ℝ) := by positivity
      linarith
    · push Not at hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [S]; linarith
      · have hdist := hM n hn
        rw [Real.dist_eq] at hdist
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        have hmul : |S n / (n : ℝ) - μ| * (n : ℝ) ≤ (ρ / 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hdist.le hn_pos.le
        have heq : |S n / (n : ℝ) - μ| * (n : ℝ) = |S n - μ * (n : ℝ)| := by
          calc |S n / (n : ℝ) - μ| * (n : ℝ)
              = |S n / (n : ℝ) - μ| * |(n : ℝ)| := by rw [abs_of_pos hn_pos]
            _ = |(S n / (n : ℝ) - μ) * (n : ℝ)| := (abs_mul _ _).symm
            _ = |S n - μ * (n : ℝ)| := by rw [sub_mul, div_mul_cancel₀ _ hn_pos.ne']
        rw [heq] at hmul
        linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * C / ρ)
  refine eventually_atTop.mpr ⟨N₀, fun N hN m hmN ↦ ?_⟩
  rw [cusumProcess_eq_sup'_sum_Ico]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hIco : ∑ j ∈ Finset.Ico k m, Z j ω = S m - S k := Finset.sum_Ico_eq_sub _ hkm
  rw [hIco]
  have hm_bd := abs_le.mp (hbound m)
  have hk_bd := abs_le.mp (hbound k)
  have hmN' : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmN
  have hkN' : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (hkm.trans hmN)
  have hC_le : 2 * C ≤ (ρ / 2) * (N : ℝ) := by
    have hN' : 4 * C / ρ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
    have := (div_lt_iff₀ hρ).mp hN'
    linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

private lemma integrable_and_integral_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} {f : ℕ → Ω → ℝ} :
    ∀ k : ℕ, (∀ j < k, Integrable (f j) μ) →
      Integrable (fun ω ↦ ∑ j ∈ Finset.range k, f j ω) μ ∧
      ∫ ω, (∑ j ∈ Finset.range k, f j ω) ∂μ = ∑ j ∈ Finset.range k, ∫ ω, f j ω ∂μ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ m ih =>
    intro hf
    obtain ⟨hint, heq⟩ := ih fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)
    have hfm : Integrable (f m) μ := hf m (Nat.lt_succ_self m)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_range_succ]
      exact hint.add hfm
    · simp_rw [Finset.sum_range_succ]
      rw [integral_add hint hfm, heq]

/-! ### Section 1: Post-change mean, oracle variance, and block-average WLLN (Appendix D) -/

section AppendixDelayLemma

variable {𝒳 Ω : Type*} [MeasurableSpace 𝒳] {mΩ : MeasurableSpace Ω}

/-- Under finite post-change KL divergence `klDiv P₁ P₀ ≠ ⊤` and `HasLaw (X n) P₁ Q`, the
unnormalized log-ratio `unnormalizedLogRatio p₀Tilde p₁Tilde ∘ X n` is `Q`-integrable. -/
theorem integrable_unnormalizedLogRatio_postChange {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hKL_ne_top : klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde) ≠ ⊤)
    {Q : @Measure Ω mΩ} {X : ℕ → Ω → 𝒳} {n : ℕ}
    (hX_law : HasLaw (X n) (normalizedMeasure μ p₁Tilde) Q) :
    Integrable (unnormalizedLogRatio p₀Tilde p₁Tilde ∘ X n) Q := by
  set P₀ := normalizedMeasure μ p₀Tilde
  set P₁ := normalizedMeasure μ p₁Tilde
  have : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_normalizedMeasure hp₀_int (hp₀_pos.mono fun _ h ↦ h.le) hZ₀
  have : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_normalizedMeasure hp₁_int (hp₁_pos.mono fun _ h ↦ h.le) hZ₁
  have hllr_int : Integrable (llr P₁ P₀) P₁ := (klDiv_ne_top_iff.mp hKL_ne_top).2
  have hrn := rnDeriv_normalizedMeasure hp₀_int.aemeasurable hp₁_int.aemeasurable hp₀_pos hZ₀
  have hP₁_ac : P₁ ≪ μ := normalizedMeasure_absolutelyContinuous μ p₁Tilde
  have hlog_eq : (fun x ↦ llr P₁ P₀ x + Real.log (partitionFn μ p₁Tilde / partitionFn μ p₀Tilde))
      =ᵐ[P₁] unnormalizedLogRatio p₀Tilde p₁Tilde := by
    filter_upwards [hP₁_ac hrn, hP₁_ac hp₀_pos, hP₁_ac hp₁_pos] with x hrx h0 h1
    have hpos : 0 ≤ normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x := by
      rw [normalizedDensity_apply, normalizedDensity_apply]
      exact (div_pos (div_pos h1 hZ₁) (div_pos h0 hZ₀)).le
    have hllr_x : llr P₁ P₀ x =
        Real.log (normalizedDensity μ p₁Tilde x / normalizedDensity μ p₀Tilde x) := by
      simp only [llr_def, P₀, P₁, hrx, ENNReal.toReal_ofReal hpos]
    rw [hllr_x, ← unnormalizedLogRatio_eq_normalized_add h0 h1 hZ₀ hZ₁]
  have hlog_int_P₁ : Integrable (unnormalizedLogRatio p₀Tilde p₁Tilde) P₁ :=
    (hllr_int.add (integrable_const _)).congr hlog_eq
  have hlog_asm : AEStronglyMeasurable (unnormalizedLogRatio p₀Tilde p₁Tilde) (Q.map (X n)) := by
    rw [hX_law.map_eq]
    exact hlog_int_P₁.aestronglyMeasurable
  exact (integrable_map_measure hlog_asm hX_law.aemeasurable).mp (by rwa [hX_law.map_eq])

/-- Under finite post-change KL divergence `klDiv P₁ P₀ ≠ ⊤`, `HasLaw (X n) P₁ Q`, and
integrable oracle draws `Y k n` (`k < i`), `lpaIncrement ... n` is `Q`-integrable. -/
theorem integrable_lpaIncrement_postChange {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hKL_ne_top : klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde) ≠ ⊤)
    {Q : @Measure Ω mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} (γ : ℝ) {i n : ℕ}
    (hX_law : HasLaw (X n) (normalizedMeasure μ p₁Tilde) Q)
    (hY_int : ∀ k < i, Integrable (Y k n) Q) :
    Integrable (lpaIncrement p₀Tilde p₁Tilde X Y γ i n) Q := by
  have hlog_int := integrable_unnormalizedLogRatio_postChange
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hKL_ne_top hX_law
  obtain ⟨hY_sum_int, _⟩ := integrable_and_integral_sum_range i hY_int
  have hY_avg_int : Integrable (oracleAverage Y i n) Q := by
    have hEq : oracleAverage Y i n = fun ω ↦ (∑ k ∈ Finset.range i, Y k n ω) / (i : ℝ) :=
      funext (oracleAverage_apply Y i n)
    rw [hEq]
    exact hY_sum_int.div_const (i : ℝ)
  have hinc_eq : lpaIncrement p₀Tilde p₁Tilde X Y γ i n =
      fun ω ↦ γ * (unnormalizedLogRatio p₀Tilde p₁Tilde ∘ X n) ω + γ * oracleAverage Y i n ω := by
    ext ω; simp [lpaIncrement_apply]
  rw [hinc_eq]
  exact (hlog_int.const_mul γ).add (hY_avg_int.const_mul γ)

/-- Post-change mean of a single LPA-CUSUM increment equals `γ * D_KL(P₁, P₀)`
(Appendix D, Lemma `lemma:delay`, eq. 35). -/
theorem integral_lpaIncrement_postChange {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q : @Measure Ω mΩ}
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i n : ℕ} (hi : 1 ≤ i)
    (hX_meas : AEMeasurable (X n) Q)
    (hX_law : Q.map (X n) = normalizedMeasure μ p₁Tilde)
    (hlog_int : Integrable (unnormalizedLogRatio p₀Tilde p₁Tilde ∘ X n) Q)
    (hY_int : ∀ k < i, Integrable (Y k n) Q)
    (hY_mean : ∀ k < i,
      ∫ ω, Y k n ω ∂Q = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) :
    ∫ ω, lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω ∂Q =
      γ * (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal := by
  set P₀ := normalizedMeasure μ p₀Tilde
  set P₁ := normalizedMeasure μ p₁Tilde
  have : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_normalizedMeasure hp₁_int (hp₁_pos.mono fun _ h ↦ h.le) hZ₁
  obtain ⟨hY_sum_int, hY_sum_eq⟩ := integrable_and_integral_sum_range i hY_int
  have hY_avg_int : Integrable (oracleAverage Y i n) Q := by
    have hEq : oracleAverage Y i n = fun ω ↦ (∑ k ∈ Finset.range i, Y k n ω) / (i : ℝ) :=
      funext (oracleAverage_apply Y i n)
    rw [hEq]
    exact hY_sum_int.div_const (i : ℝ)
  have hY_avg_mean : ∫ ω, oracleAverage Y i n ω ∂Q =
      Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde) := by
    simp_rw [oracleAverage_apply]
    rw [integral_div, hY_sum_eq]
    have hsum : ∑ k ∈ Finset.range i, ∫ ω, Y k n ω ∂Q =
        (i : ℝ) * Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde) := by
      rw [Finset.sum_congr rfl fun k hk ↦ hY_mean k (Finset.mem_range.mp hk)]
      simp
    rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have hlog_aem_μ : AEMeasurable (unnormalizedLogRatio p₀Tilde p₁Tilde) μ := by
    have heq : unnormalizedLogRatio p₀Tilde p₁Tilde =
        fun x ↦ Real.log (p₁Tilde x / p₀Tilde x) :=
      funext (unnormalizedLogRatio_apply p₀Tilde p₁Tilde)
    rw [heq]
    exact Real.measurable_log.comp_aemeasurable (hp₁_int.aemeasurable.div hp₀_int.aemeasurable)
  have hlog_asm : AEStronglyMeasurable (unnormalizedLogRatio p₀Tilde p₁Tilde) (Q.map (X n)) := by
    rw [hX_law]
    exact (hlog_aem_μ.mono_ac
      (normalizedMeasure_absolutelyContinuous μ p₁Tilde)).aestronglyMeasurable
  have hlog_int_P₁ : Integrable (unnormalizedLogRatio p₀Tilde p₁Tilde) P₁ := by
    rw [← hX_law]
    exact (integrable_map_measure hlog_asm hX_meas).mpr hlog_int
  have hlog_eq : ∫ ω, unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω) ∂Q =
      ∫ x, unnormalizedLogRatio p₀Tilde p₁Tilde x ∂P₁ := by
    rw [← hX_law]
    exact (integral_map hX_meas hlog_asm).symm
  have hKL : ∫ x, unnormalizedLogRatio p₀Tilde p₁Tilde x ∂P₁ +
      Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde) = (klDiv P₁ P₀).toReal := by
    rw [toReal_klDiv_normalizedMeasure hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁]
    have hconst : Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde) =
        ∫ _ : 𝒳, Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde) ∂P₁ := by simp
    rw [hconst, ← integral_add hlog_int_P₁ (integrable_const _)]
    refine integral_congr_ae ?_
    filter_upwards [normalizedMeasure_absolutelyContinuous μ p₁Tilde hp₀_pos,
      normalizedMeasure_absolutelyContinuous μ p₁Tilde hp₁_pos] with x hx0 hx1
    exact unnormalizedLogRatio_add_log_ratio_eq_normalized hx0 hx1 hZ₀ hZ₁
  have h1 : Integrable (fun ω ↦ γ * unnormalizedLogRatio p₀Tilde p₁Tilde (X n ω)) Q :=
    hlog_int.const_mul γ
  have h2 : Integrable (fun ω ↦ γ * oracleAverage Y i n ω) Q := hY_avg_int.const_mul γ
  simp_rw [lpaIncrement_apply]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hlog_eq, hY_avg_mean,
    ← mul_add, hKL]

/-- Exact variance of the `i`-sample oracle average `T_{i,n}` when the `i` oracle draws are
pairwise independent with common variance `σ^2`. -/
theorem variance_oracleAverage_eq {Q : @Measure Ω mΩ} [IsProbabilityMeasure Q]
    {Y : ℕ → ℕ → Ω → ℝ} {i n : ℕ} {σ : ℝ} (hi : 1 ≤ i)
    (hindep : Pairwise ((· ⟂ᵢ[Q] ·) on fun k : Fin i ↦ Y k n))
    (hmem : ∀ k < i, MemLp (Y k n) 2 Q)
    (hvar : ∀ k < i, Var[Y k n; Q] = σ ^ 2) :
    Var[oracleAverage Y i n; Q] = σ ^ 2 / (i : ℝ) := by
  have heq : oracleAverage Y i n =
      fun ω ↦ (i : ℝ)⁻¹ * (∑ k ∈ Finset.range i, Y k n ω) := by
    ext ω; rw [oracleAverage_apply, div_eq_inv_mul]
  rw [heq, variance_const_mul]
  have hsum_fn : (fun ω ↦ ∑ k ∈ Finset.range i, Y k n ω) = ∑ k ∈ Finset.range i, Y k n := by
    ext ω; simp
  rw [hsum_fn, variance_sum_of_pairwise_indep]
  · rw [Finset.sum_congr rfl fun k hk ↦ hvar k (Finset.mem_range.mp hk)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hi0]
  · intro j hj k hk hjk
    exact hindep (show (⟨j, Finset.mem_range.mp hj⟩ : Fin i) ≠ ⟨k, Finset.mem_range.mp hk⟩ by
      intro h; exact hjk (congrArg Fin.val h))
  · intro k hk; exact hmem k (Finset.mem_range.mp hk)

/-- Upper bound `Var[T_{i,n}] ≤ σ^2 / i` (and hence `≤ σ^2`) when the `i` oracle draws are
pairwise independent with variance at most `σ^2`. -/
theorem variance_oracleAverage_le {Q : @Measure Ω mΩ} [IsProbabilityMeasure Q]
    {Y : ℕ → ℕ → Ω → ℝ} {i n : ℕ} {σ : ℝ} (hi : 1 ≤ i)
    (hindep : Pairwise ((· ⟂ᵢ[Q] ·) on fun k : Fin i ↦ Y k n))
    (hmem : ∀ k < i, MemLp (Y k n) 2 Q)
    (hvar : ∀ k < i, Var[Y k n; Q] ≤ σ ^ 2) :
    Var[oracleAverage Y i n; Q] ≤ σ ^ 2 / (i : ℝ) := by
  have heq : oracleAverage Y i n =
      fun ω ↦ (i : ℝ)⁻¹ * (∑ k ∈ Finset.range i, Y k n ω) := by
    ext ω; rw [oracleAverage_apply, div_eq_inv_mul]
  rw [heq, variance_const_mul]
  have hsum_fn : (fun ω ↦ ∑ k ∈ Finset.range i, Y k n ω) = ∑ k ∈ Finset.range i, Y k n := by
    ext ω; simp
  rw [hsum_fn, variance_sum_of_pairwise_indep]
  · have hsum_le : ∑ k ∈ Finset.range i, Var[Y k n; Q] ≤ (i : ℝ) * σ ^ 2 := by
      calc ∑ k ∈ Finset.range i, Var[Y k n; Q]
          ≤ ∑ _k ∈ Finset.range i, σ ^ 2 :=
            Finset.sum_le_sum fun k hk ↦ hvar k (Finset.mem_range.mp hk)
        _ = (i : ℝ) * σ ^ 2 := by simp
    have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ((i : ℝ)⁻¹) ^ 2 * ∑ k ∈ Finset.range i, Var[Y k n; Q]
        ≤ ((i : ℝ)⁻¹) ^ 2 * ((i : ℝ) * σ ^ 2) := by
          gcongr
      _ = σ ^ 2 / (i : ℝ) := by field_simp [hi0]
  · intro j hj k hk hjk
    exact hindep (show (⟨j, Finset.mem_range.mp hj⟩ : Fin i) ≠ ⟨k, Finset.mem_range.mp hk⟩ by
      intro h; exact hjk (congrArg Fin.val h))
  · intro k hk; exact hmem k (Finset.mem_range.mp hk)

/-- Variance bound for the block average of centered oracle estimators
`Var[k⁻¹ ∑_{n=m}^{m+k-1} (T_{i,n} - c)] ≤ σ^2 / k` (Appendix D, eq. 37). -/
theorem variance_avg_oracle_centered_le {Q : @Measure Ω mΩ} [IsProbabilityMeasure Q]
    {Y : ℕ → ℕ → Ω → ℝ} {i m k : ℕ} {c σ : ℝ} (hk : 1 ≤ k)
    (hindep : Pairwise ((· ⟂ᵢ[Q] ·) on fun j : Fin k ↦ oracleAverage Y i (m + j)))
    (hmem : ∀ j < k, MemLp (oracleAverage Y i (m + j)) 2 Q)
    (hvar : ∀ j < k, Var[oracleAverage Y i (m + j); Q] ≤ σ ^ 2) :
    Var[fun ω ↦ (k : ℝ)⁻¹ * ∑ n ∈ Finset.Ico m (m + k), (oracleAverage Y i n ω - c); Q] ≤
      σ ^ 2 / (k : ℝ) := by
  let g : ℕ → Ω → ℝ := fun j ω ↦ oracleAverage Y i (m + j) ω - c
  have heq : (fun ω ↦ (k : ℝ)⁻¹ * ∑ n ∈ Finset.Ico m (m + k), (oracleAverage Y i n ω - c)) =
      fun ω ↦ (k : ℝ)⁻¹ * (∑ j ∈ Finset.range k, g j) ω := by
    ext ω
    simp only [Finset.sum_apply, g]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
  rw [heq, variance_const_mul, variance_sum_of_pairwise_indep]
  · have hsum_le : ∑ j ∈ Finset.range k, Var[g j; Q] ≤ (k : ℝ) * σ ^ 2 := by
      calc ∑ j ∈ Finset.range k, Var[g j; Q]
          = ∑ j ∈ Finset.range k, Var[oracleAverage Y i (m + j); Q] := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            exact variance_sub_const (hmem j (Finset.mem_range.mp hj)).aestronglyMeasurable c
        _ ≤ ∑ _j ∈ Finset.range k, σ ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ hvar j (Finset.mem_range.mp hj)
        _ = (k : ℝ) * σ ^ 2 := by simp
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc ((k : ℝ)⁻¹) ^ 2 * ∑ j ∈ Finset.range k, Var[g j; Q]
        ≤ ((k : ℝ)⁻¹) ^ 2 * ((k : ℝ) * σ ^ 2) := by gcongr
      _ = σ ^ 2 / (k : ℝ) := by field_simp [hk0]
  · intro a ha b hb hab
    have hpair : oracleAverage Y i (m + a) ⟂ᵢ[Q] oracleAverage Y i (m + b) :=
      hindep (show (⟨a, Finset.mem_range.mp ha⟩ : Fin k) ≠ ⟨b, Finset.mem_range.mp hb⟩ by
        intro h; exact hab (congrArg Fin.val h))
    exact hpair.comp (measurable_id.sub_const c) (measurable_id.sub_const c)
  · intro j hj
    exact (hmem j (Finset.mem_range.mp hj)).sub (memLp_const c)

private lemma tendsto_prob_lpaPartialSum_div_of_mean {P₀ P₁ : Measure 𝒳}
    {p₀Tilde p₁Tilde : 𝒳 → ℝ} {Q : @Measure Ω mΩ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ δ : ℝ} {i m : ℕ} (hδ : 0 < δ)
    (hW_int : Integrable (lpaIncrement p₀Tilde p₁Tilde X Y γ i m) Q)
    (hW_indep : Pairwise ((· ⟂ᵢ[Q] ·) on fun j : ℕ ↦
      lpaIncrement p₀Tilde p₁Tilde X Y γ i (m + j)))
    (hW_ident : ∀ j : ℕ, IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (m + j))
      (lpaIncrement p₀Tilde p₁Tilde X Y γ i m) Q Q)
    (hW_mean : ∫ ω, lpaIncrement p₀Tilde p₁Tilde X Y γ i m ω ∂Q = γ * (klDiv P₁ P₀).toReal) :
    Tendsto (fun k : ℕ ↦ Q {ω | δ ≤ |(k : ℝ)⁻¹ *
      lpaPartialSum p₀Tilde p₁Tilde X Y γ i m (m + k) ω - γ * (klDiv P₁ P₀).toReal|})
      atTop (𝓝 0) := by
  let W : ℕ → Ω → ℝ := fun j ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ i (m + j)
  have hW0_int : Integrable (W 0) Q := by simpa [W] using hW_int
  have hW_ident' : ∀ j : ℕ, IdentDistrib (W j) (W 0) Q Q := by simpa [W] using hW_ident
  have hW0_mean : ∫ ω, W 0 ω ∂Q = γ * (klDiv P₁ P₀).toReal := by
    change ∫ ω, lpaIncrement p₀Tilde p₁Tilde X Y γ i (m + 0) ω ∂Q = _
    rw [add_zero]
    exact hW_mean
  have hae : ∀ᵐ ω ∂Q, Tendsto (fun k : ℕ ↦ (∑ j ∈ Finset.range k, W j ω) / (k : ℝ))
      atTop (𝓝 (γ * (klDiv P₁ P₀).toReal)) := by
    have hlaw := strong_law_ae_real W hW0_int hW_indep hW_ident'
    rwa [hW0_mean] at hlaw
  have heq : ∀ (k : ℕ) (ω : Ω), (k : ℝ)⁻¹ * lpaPartialSum p₀Tilde p₁Tilde X Y γ i m (m + k) ω =
      (∑ j ∈ Finset.range k, W j ω) / (k : ℝ) := fun k ω ↦ by
    rw [lpaPartialSum_apply, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left, div_eq_inv_mul]
  simp_rw [heq]
  refine tendsto_measure_of_ae_tendsto hδ (fun k ↦ ?_) hae
  have hsum_aem : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range k, W j ω) Q := by
    have hfun : (fun ω ↦ ∑ j ∈ Finset.range k, W j ω) = ∑ j ∈ Finset.range k, W j := by
      ext ω; simp
    rw [hfun]
    exact Finset.aemeasurable_sum (Finset.range k) fun j _ ↦ (hW_ident' j).aemeasurable_fst
  exact hsum_aem.div_const (k : ℝ)

/-- Weak law of large numbers for post-change LPA-CUSUM block averages
`k⁻¹ Z_m^{m+k} → γ * D_KL(P₁, P₀)` in probability, derived directly from the unnormalized model
and `integral_lpaIncrement_postChange` (Appendix D, Lemma `lemma:delay`). -/
theorem tendsto_prob_lpaPartialSum_div {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    (hKL_ne_top : klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde) ≠ ⊤)
    {Q : @Measure Ω mΩ} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ δ : ℝ} {i m : ℕ} (hi : 1 ≤ i) (hδ : 0 < δ)
    (hX_law : HasLaw (X m) (normalizedMeasure μ p₁Tilde) Q)
    (hY_int : ∀ k < i, Integrable (Y k m) Q)
    (hY_mean : ∀ k < i,
      ∫ ω, Y k m ω ∂Q = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hW_indep : Pairwise ((· ⟂ᵢ[Q] ·) on fun j : ℕ ↦
      lpaIncrement p₀Tilde p₁Tilde X Y γ i (m + j)))
    (hW_ident : ∀ j : ℕ, IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (m + j))
      (lpaIncrement p₀Tilde p₁Tilde X Y γ i m) Q Q) :
    Tendsto (fun k : ℕ ↦ Q {ω | δ ≤ |(k : ℝ)⁻¹ *
      lpaPartialSum p₀Tilde p₁Tilde X Y γ i m (m + k) ω -
        γ * (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal|})
      atTop (𝓝 0) := by
  have hlog_int := integrable_unnormalizedLogRatio_postChange
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hKL_ne_top hX_law
  have hW_int := integrable_lpaIncrement_postChange
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hKL_ne_top γ hX_law hY_int
  have hW_mean := integral_lpaIncrement_postChange (γ := γ)
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hi hX_law.aemeasurable hX_law.map_eq
    hlog_int hY_int hY_mean
  exact tendsto_prob_lpaPartialSum_div_of_mean hδ hW_int hW_indep hW_ident hW_mean

end AppendixDelayLemma

/-! ### Section 2: Asymptotic detection delay (Theorem `thm:delay`) -/

section DelayAsymptotics

variable {𝒳 Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma block_events_bound {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i : ℕ}
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) inferInstance)
        (Q ν))
    {ν k t : ℕ} (hν : 1 ≤ ν) (b : ℝ) {A : Set Ω} (hA : MeasurableSet[ℱ (ν - 1)] A) :
    Q ν (A ∩ {ω | ((ν + t * k : ℕ) : WithTop ℕ) ≤
        lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b ω}) ≤
      Q ν A * (Q 1 {ω | lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 k ω < b}) ^ t := by
  let S : ℕ → Ω → ℝ := lpaIncrement p₀Tilde p₁Tilde X Y γ i
  let g : ℕ → Ω → ℝ := fun r ↦ S (ν - 1 + r)
  let I : ℕ → Finset ℕ := fun j ↦ Finset.Ico (j * k) ((j + 1) * k)
  let B : ℕ → Set Ω := fun j ↦
    {ω | lpaPartialSum p₀Tilde p₁Tilde X Y γ i (ν - 1 + j * k) (ν - 1 + (j + 1) * k) ω < b}
  have hsub : {ω | ((ν + t * k : ℕ) : WithTop ℕ) ≤
      lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b ω} ⊆ ⋂ j ∈ Finset.range t, B j := by
    intro ω hω
    simp only [mem_iInter, Finset.mem_range]
    intro j hj
    have hlt_nat : ν - 1 + (j + 1) * k < ν + t * k := by
      have hmul : (j + 1) * k ≤ t * k := Nat.mul_le_mul_right k hj
      omega
    have hlt_tau : ((ν - 1 + (j + 1) * k : ℕ) : WithTop ℕ) <
        lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b ω :=
      lt_of_lt_of_le (by exact_mod_cast hlt_nat) hω
    have hcusum : lpaCusumStat p₀Tilde p₁Tilde X Y γ i (ν - 1 + (j + 1) * k) ω < b := by
      rw [lpaCusumStat_def]
      rw [lpaCusumStoppingTime_def] at hlt_tau
      exact cusumProcess_lt_of_lt_cusumStoppingTime hlt_tau
    have hle : ν - 1 + j * k ≤ ν - 1 + (j + 1) * k := by
      have : j * k ≤ (j + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ j)
      omega
    exact lt_of_le_of_lt (lpaPartialSum_le_lpaCusumStat p₀Tilde p₁Tilde X Y γ i hle ω) hcusum
  have hB_eq : ∀ j : ℕ, B j = (fun ω ↦ ∑ r ∈ I j, g r ω) ⁻¹' Set.Iio b := fun j ↦ by
    ext ω
    simp only [B, I, g, S, mem_ofPred_eq, mem_preimage, mem_Iio, lpaPartialSum_apply]
    have hsum : ∑ n ∈ Finset.Ico (ν - 1 + j * k) (ν - 1 + (j + 1) * k), S n ω =
        ∑ r ∈ Finset.Ico (j * k) ((j + 1) * k), S (ν - 1 + r) ω := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
      have hsub1 : ν - 1 + (j + 1) * k - (ν - 1 + j * k) = (j + 1) * k - j * k := by omega
      rw [hsub1]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [add_assoc]
    rw [hsum]
  let mBlock : ℕ → MeasurableSpace Ω := fun j ↦
    ⨆ r ∈ (I j : Set ℕ), MeasurableSpace.comap (g r) inferInstance
  have hB_meas_block : ∀ j, MeasurableSet[mBlock j] (B j) := fun j ↦ by
    rw [hB_eq j]
    have hsum_meas : Measurable[mBlock j] (fun ω ↦ ∑ r ∈ I j, g r ω) := by
      refine Finset.measurable_sum (I j) fun r hr ↦ ?_
      exact (Measurable.of_comap_le le_rfl).mono
        (le_iSup₂ (f := fun r (_ : r ∈ (I j : Set ℕ)) ↦
          MeasurableSpace.comap (g r) inferInstance) r hr)
        le_rfl
    exact hsum_meas measurableSet_Iio
  have hpre_mul : Q ν (A ∩ ⋂ j ∈ Finset.range t, B j) =
      Q ν A * Q ν (⋂ j ∈ Finset.range t, B j) := by
    have hmBlock_le : ∀ j,
        mBlock j ≤ ⨆ r : ℕ, MeasurableSpace.comap (g r) inferInstance := fun j ↦
      iSup₂_le fun r _ ↦ le_iSup (fun r ↦ MeasurableSpace.comap (g r) inferInstance) r
    have hInter_meas :
        MeasurableSet[⨆ r : ℕ, MeasurableSpace.comap (g r) inferInstance]
          (⋂ j ∈ Finset.range t, B j) :=
      MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ hmBlock_le j _ (hB_meas_block j)
    exact (Indep_iff _ _ _).mp (hS_pre ν hν) _ _ hA hInter_meas
  have hcomap_le : ∀ r : ℕ, MeasurableSpace.comap (g r) inferInstance ≤ mΩ := fun r ↦
    ((hS_meas (ν - 1 + r)).mono (ℱ.le _)).measurable.comap_le
  have hInter_prod : ∀ n : ℕ,
      Q ν (⋂ j ∈ Finset.range n, B j) = ∏ j ∈ Finset.range n, Q ν (B j) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have hsplit : (⋂ j ∈ Finset.range (m + 1), B j) =
          (⋂ j ∈ Finset.range m, B j) ∩ B m := by
        ext ω
        simp only [mem_iInter, Finset.mem_range, mem_inter_iff, Nat.lt_succ_iff]
        constructor
        · intro h
          exact ⟨fun j hj ↦ h j (Nat.le_of_lt hj), h m le_rfl⟩
        · rintro ⟨h1, h2⟩ j hj
          rcases lt_or_eq_of_le hj with hlt | rfl
          · exact h1 j hlt
          · exact h2
      rw [hsplit, Finset.prod_range_succ, ← ih]
      have hdisj : Disjoint (Set.Iio (m * k)) (I m : Set ℕ) := by
        rw [Set.disjoint_left]
        intro r hr1 hr2
        simp only [Set.mem_Iio] at hr1
        simp only [I, Finset.mem_coe, Finset.mem_Ico] at hr2
        omega
      have hind : Indep (⨆ r ∈ Set.Iio (m * k), MeasurableSpace.comap (g r) inferInstance)
          (mBlock m) (Q ν) :=
        indep_iSup_of_disjoint hcomap_le (hS_indep ν hν) hdisj
      have hPre_meas :
          MeasurableSet[⨆ r ∈ Set.Iio (m * k), MeasurableSpace.comap (g r) inferInstance]
            (⋂ j ∈ Finset.range m, B j) := by
        refine MeasurableSet.biInter (Set.to_countable _) fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hle : mBlock j ≤
            ⨆ r ∈ Set.Iio (m * k), MeasurableSpace.comap (g r) inferInstance := by
          refine iSup₂_le fun r hr ↦ ?_
          simp only [I, Finset.mem_coe, Finset.mem_Ico] at hr
          have hr_lt : r < m * k := by
            have : (j + 1) * k ≤ m * k := Nat.mul_le_mul_right k hjm
            omega
          exact le_iSup₂ (f := fun r (_ : r ∈ Set.Iio (m * k)) ↦
            MeasurableSpace.comap (g r) inferInstance) r hr_lt
        exact hle _ (hB_meas_block j)
      exact (Indep_iff _ _ _).mp hind _ _ hPre_meas (hB_meas_block m)
  have hB_prob : ∀ j : ℕ,
      Q ν (B j) = Q 1 {ω | lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 k ω < b} := fun j ↦ by
    let U : ℕ → Ω → ℝ := fun r ↦ g (j * k + r)
    let V : ℕ → Ω → ℝ := fun r ↦ S r
    have hU_indep : iIndepFun U (Q ν) :=
      (hS_indep ν hν).precomp (fun a b hab ↦ Nat.add_left_cancel hab)
    have hV_indep : iIndepFun V (Q 1) := by
      simpa [V, S] using hS_indep 1 le_rfl
    have hUV_ident : ∀ r, IdentDistrib (U r) (V r) (Q ν) (Q 1) := fun r ↦
      (hS_ident ν hν (j * k + r)).trans (by simpa [V, S] using (hS_ident 1 le_rfl r).symm)
    have hsum_ident := identDistrib_finset_sum_range hU_indep hV_indep hUV_ident k
    have hLHS : B j = (fun ω ↦ ∑ r ∈ Finset.range k, U r ω) ⁻¹' Set.Iio b := by
      rw [hB_eq j]
      congr 1; ext ω
      simp only [I, U]
      rw [Finset.sum_Ico_eq_sum_range]
      have hsub_k : (j + 1) * k - j * k = k := by
        rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      rw [hsub_k]
    have hRHS : {ω | lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 k ω < b} =
        (fun ω ↦ ∑ r ∈ Finset.range k, V r ω) ⁻¹' Set.Iio b := by
      ext ω
      simp [V, S, lpaPartialSum_apply, Nat.Ico_zero_eq_range]
    rw [hLHS, hRHS]
    exact hsum_ident.measure_mem_eq measurableSet_Iio
  calc Q ν (A ∩ {ω | ((ν + t * k : ℕ) : WithTop ℕ) ≤
          lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b ω})
      ≤ Q ν (A ∩ ⋂ j ∈ Finset.range t, B j) :=
        measure_mono (Set.inter_subset_inter_right A hsub)
    _ = Q ν A * Q ν (⋂ j ∈ Finset.range t, B j) := hpre_mul
    _ = Q ν A * ∏ j ∈ Finset.range t, Q ν (B j) := by rw [hInter_prod t]
    _ = Q ν A * (Q 1 {ω | lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 k ω < b}) ^ t := by
        rw [Finset.prod_congr rfl fun j _ ↦ hB_prob j, Finset.prod_const, Finset.card_range]

/-- Non-asymptotic geometric upper bound on Lorden's `L_WADD(τ_b)` in terms of the single-block
tail probability `Q 1 {Z_0^k < b}` (Appendix D, eqs. 40–42). -/
theorem wadd_lpaCusum_le {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i : ℕ}
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) inferInstance)
        (Q ν))
    {k : ℕ} (hk : 1 ≤ k) (b : ℝ) :
    wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b) ≤
      (k : ℝ≥0∞) * (1 - Q 1 {ω | lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 k ω < b})⁻¹ := by
  set τ := lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i b
  set p := Q 1 {ω | lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 k ω < b}
  have hτ_stop : IsStoppingTime ℱ τ := by
    rw [show τ = cusumStoppingTime (lpaIncrement p₀Tilde p₁Tilde X Y γ i) b from
      lpaCusumStoppingTime_def ..]
    exact isStoppingTime_cusumStoppingTime hS_meas b
  rw [wadd_def]
  refine iSup₂_le fun ν hν ↦ condEssSup_le fun A hA ↦ ?_
  have hset_meas : ∀ m : ℕ, MeasurableSet {ω | ((ν + m : ℕ) : WithTop ℕ) ≤ τ ω} := fun m ↦ by
    have heq : {ω | ((ν + m : ℕ) : WithTop ℕ) ≤ τ ω} =
        {ω | τ ω ≤ ((ν + m - 1 : ℕ) : WithTop ℕ)}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, mem_compl_iff, not_le]
      cases h : τ ω with
      | top => simp
      | coe r =>
        change ((ν + m : ℕ) : WithTop ℕ) ≤ (r : WithTop ℕ) ↔
          ((ν + m - 1 : ℕ) : WithTop ℕ) < (r : WithTop ℕ)
        norm_cast; omega
    rw [heq]
    exact ℱ.le (ν + m - 1) _ (hτ_stop (ν + m - 1)).compl
  have htonelli : ∫⁻ ω in A, delayExcessENN ν τ ω ∂(Q ν) =
      ∑' m : ℕ, Q ν (A ∩ {ω | ((ν + m : ℕ) : WithTop ℕ) ≤ τ ω}) := by
    simp_rw [delayExcessENN_eq_tsum_indicator]
    have hmeas_ind : ∀ m : ℕ,
        AEMeasurable (({ω' | ((ν + m : ℕ) : WithTop ℕ) ≤ τ ω'}).indicator (1 : Ω → ℝ≥0∞))
          ((Q ν).restrict A) := fun m ↦ (measurable_const.indicator (hset_meas m)).aemeasurable
    rw [lintegral_tsum hmeas_ind]
    refine tsum_congr fun m ↦ ?_
    rw [lintegral_indicator (hset_meas m)]
    simp only [Pi.one_apply, setLIntegral_one]
    rw [Measure.restrict_apply (hset_meas m), Set.inter_comm]
  rw [htonelli]
  have hk_pos : 0 < k := hk
  let e : ℕ × Fin k ≃ ℕ :=
    { toFun := fun q ↦ q.1 * k + q.2.val
      invFun := fun m ↦ (m / k, ⟨m % k, Nat.mod_lt m hk_pos⟩)
      left_inv := fun ⟨t, ⟨r, hr⟩⟩ ↦ by
        ext
        · dsimp
          rw [mul_comm t k, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hr, add_zero]
        · dsimp
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      right_inv := fun m ↦ by
        dsimp
        rw [mul_comm, Nat.div_add_mod] }
  rw [← e.tsum_eq, tsum_prod']
  calc ∑' t : ℕ, ∑' r : Fin k,
        Q ν (A ∩ {ω | ((ν + (t * k + r.val) : ℕ) : WithTop ℕ) ≤ τ ω})
      ≤ ∑' t : ℕ, ∑' _r : Fin k, Q ν (A ∩ {ω | ((ν + t * k : ℕ) : WithTop ℕ) ≤ τ ω}) := by
        refine tsum_le_tsum fun t ↦ tsum_le_tsum fun r ↦ measure_mono ?_
        refine Set.inter_subset_inter_right A fun ω hω ↦ ?_
        have hle : ((ν + t * k : ℕ) : WithTop ℕ) ≤ ((ν + (t * k + r.val) : ℕ) : WithTop ℕ) := by
          exact_mod_cast Nat.add_le_add_left (Nat.le_add_right _ _) ν
        exact hle.trans hω
    _ = ∑' t : ℕ, (k : ℝ≥0∞) * Q ν (A ∩ {ω | ((ν + t * k : ℕ) : WithTop ℕ) ≤ τ ω}) := by
        refine tsum_congr fun t ↦ ?_
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑' t : ℕ, (k : ℝ≥0∞) * (Q ν A * p ^ t) := by
        refine tsum_le_tsum fun t ↦ mul_le_mul_right ?_ (k : ℝ≥0∞)
        exact block_events_bound hS_meas hS_indep hS_ident hS_pre hν b hA
    _ = ∑' t : ℕ, ((k : ℝ≥0∞) * Q ν A) * p ^ t := by
        refine tsum_congr fun t ↦ by ring
    _ = ((k : ℝ≥0∞) * Q ν A) * ∑' t : ℕ, p ^ t := ENNReal.tsum_mul_left
    _ = (k : ℝ≥0∞) * (1 - p)⁻¹ * Q ν A := by
        rw [ENNReal.tsum_geometric]; ring

variable [MeasurableSpace 𝒳]

private lemma wadd_limsup_le_of_mean {P₀ P₁ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i : ℕ}
    (hγ : 0 < γ) (hD : 0 < (klDiv P₁ P₀).toReal)
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) inferInstance)
        (Q ν))
    (hS_int : Integrable (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q 1))
    (hS_mean : ∫ ω, lpaIncrement p₀Tilde p₁Tilde X Y γ i 0 ω ∂(Q 1) = γ * (klDiv P₁ P₀).toReal)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h : ℝ in atTop,
      wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h)) ≠ ⊤ ∧
      (wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal /
        (Real.log h / (γ * (klDiv P₁ P₀).toReal)) ≤ 1 + η := by
  set Dγ : ℝ := γ * (klDiv P₁ P₀).toReal
  have hDγ : 0 < Dγ := mul_pos hγ hD
  have hcont : ContinuousAt (fun d : ℝ ↦ (1 - d)⁻¹ ^ 2 + d) 0 := by
    fun_prop (disch := norm_num)
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ (1 - δ)⁻¹ ^ 2 + δ < 1 + η := by
    have hnhds : ∀ᶠ d in 𝓝 (0 : ℝ), (1 - d)⁻¹ ^ 2 + d < 1 + η :=
      hcont.eventually (Iio_mem_nhds (by norm_num; linarith))
    rcases Metric.eventually_nhds_iff.mp hnhds with ⟨r, hr, hball⟩
    refine ⟨min (r / 2) (1 / 2), by positivity, by linarith [min_le_right (r / 2) (1 / 2)], ?_⟩
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  rcases hδ_ex with ⟨δ, hδ0, hδ1, hδ_lt⟩
  let kc : ℝ → ℕ := fun h ↦ ⌊Real.log h / (Dγ * (1 - δ))⌋₊ + 1
  have hkc_tendsto : Tendsto kc atTop atTop := by
    have hlog : Tendsto (fun h : ℝ ↦ Real.log h / (Dγ * (1 - δ))) atTop atTop :=
      Real.tendsto_log_atTop.atTop_div_const (mul_pos hDγ (sub_pos.mpr hδ1))
    exact (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp hlog)
  have hwlln : Tendsto (fun k : ℕ ↦ Q 1 {ω | δ * Dγ ≤ |(k : ℝ)⁻¹ *
      lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 (0 + k) ω - Dγ|}) atTop (𝓝 0) := by
    have h1_indep : Pairwise ((· ⟂ᵢ[Q 1] ·) on fun j : ℕ ↦
        lpaIncrement p₀Tilde p₁Tilde X Y γ i (0 + j)) := by
      intro a b hab
      simpa using (hS_indep 1 le_rfl).indepFun hab
    have h1_ident : ∀ j : ℕ, IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (0 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q 1) (Q 1) := by
      intro j; simpa using hS_ident 1 le_rfl j
    exact tendsto_prob_lpaPartialSum_div_of_mean (mul_pos hδ0 hDγ) hS_int h1_indep h1_ident hS_mean
  have htail_tendsto : Tendsto (fun h : ℝ ↦ Q 1 {ω | δ * Dγ ≤ |(kc h : ℝ)⁻¹ *
      lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 (kc h) ω - Dγ|}) atTop (𝓝 0) := by
    have h := hwlln.comp hkc_tendsto
    simpa only [Function.comp_def, zero_add] using h
  have htail_le : ∀ᶠ h : ℝ in atTop,
      Q 1 {ω | δ * Dγ ≤ |(kc h : ℝ)⁻¹ * lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 (kc h) ω - Dγ|} ≤
        ENNReal.ofReal δ := by
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ0
    exact (htail_tendsto.eventually (Iic_mem_nhds hpos))
  have hsmall_term : ∀ᶠ h : ℝ in atTop, Dγ / ((1 - δ) * Real.log h) ≤ δ := by
    have ht : Tendsto (fun h : ℝ ↦ Dγ / ((1 - δ) * Real.log h)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact Tendsto.const_mul_atTop (sub_pos.mpr hδ1) Real.tendsto_log_atTop
    exact ht.eventually (Iic_mem_nhds hδ0)
  have hgt1 : ∀ᶠ h : ℝ in atTop, (1 : ℝ) < h := eventually_gt_atTop 1
  filter_upwards [htail_le, hsmall_term, hgt1] with h htail hsmall hh1
  have hlog_pos : 0 < Real.log h := Real.log_pos hh1
  have hkc_pos : 1 ≤ kc h := Nat.le_add_left 1 _
  have hkc_gt : Real.log h / (Dγ * (1 - δ)) < (kc h : ℝ) := by
    simpa [kc] using Nat.lt_floor_add_one (Real.log h / (Dγ * (1 - δ)))
  have hp_le : Q 1 {ω | lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 (kc h) ω < Real.log h} ≤
      ENNReal.ofReal δ := by
    refine le_trans (measure_mono fun ω hω ↦ ?_) htail
    simp only [mem_ofPred_eq] at hω ⊢
    have hkc_rpos : (0 : ℝ) < (kc h : ℝ) := Nat.cast_pos.mpr hkc_pos
    have hprod : Real.log h < (kc h : ℝ) * (Dγ * (1 - δ)) :=
      (div_lt_iff₀ (mul_pos hDγ (sub_pos.mpr hδ1))).mp hkc_gt
    have hdiv : (kc h : ℝ)⁻¹ * lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 (kc h) ω <
        Dγ * (1 - δ) := by
      rw [inv_mul_lt_iff₀ hkc_rpos]
      exact lt_trans hω hprod
    have hsub : δ * Dγ < Dγ - (kc h : ℝ)⁻¹ *
        lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 (kc h) ω := by linarith
    exact le_trans hsub.le (by rw [abs_sub_comm]; exact le_abs_self _)
  have hwadd_le : wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h)) ≤
      ENNReal.ofReal ((kc h : ℝ) / (1 - δ)) := by
    calc wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))
        ≤ (kc h : ℝ≥0∞) *
            (1 - Q 1 {ω | lpaPartialSum p₀Tilde p₁Tilde X Y γ i 0 (kc h) ω < Real.log h})⁻¹ :=
          wadd_lpaCusum_le hS_meas hS_indep hS_ident hS_pre hkc_pos (Real.log h)
      _ ≤ (kc h : ℝ≥0∞) * (1 - ENNReal.ofReal δ)⁻¹ := by
          gcongr
      _ = ENNReal.ofReal ((kc h : ℝ) / (1 - δ)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hδ0.le,
            ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hδ1),
            ← ENNReal.ofReal_natCast (kc h),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), div_eq_mul_inv]
  have hwadd_ne_top : wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwadd_le
  refine ⟨hwadd_ne_top, ?_⟩
  have htoReal : (wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal ≤
      (kc h : ℝ) / (1 - δ) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hwadd_le
    rwa [ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hδ1).le)] at this
  have hkc_le : (kc h : ℝ) ≤ Real.log h / (Dγ * (1 - δ)) + 1 := by
    simp only [kc, Nat.cast_add, Nat.cast_one]
    gcongr
    exact Nat.floor_le (div_nonneg hlog_pos.le (mul_pos hDγ (sub_pos.mpr hδ1)).le)
  have hden_pos : 0 < Real.log h / Dγ := div_pos hlog_pos hDγ
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  calc (wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal /
          (Real.log h / Dγ)
      ≤ ((kc h : ℝ) / (1 - δ)) / (Real.log h / Dγ) := by gcongr
    _ ≤ ((Real.log h / (Dγ * (1 - δ)) + 1) / (1 - δ)) / (Real.log h / Dγ) := by gcongr
    _ = (1 - δ)⁻¹ ^ 2 + Dγ / ((1 - δ) * Real.log h) := by
        field_simp [hlog_pos.ne', hDγ.ne', h1mδ.ne']
    _ ≤ (1 - δ)⁻¹ ^ 2 + δ := by linarith
    _ ≤ 1 + η := hδ_lt.le

private lemma eventually_cadd_lpaCusum_ne_top_of_mean {P₀ P₁ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i : ℕ}
    (hγ : 0 < γ) (hD : 0 < (klDiv P₁ P₀).toReal)
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) inferInstance)
        (Q ν))
    (hS_int : Integrable (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q 1))
    (hS_mean : ∫ ω, lpaIncrement p₀Tilde p₁Tilde X Y γ i 0 ω ∂(Q 1) = γ * (klDiv P₁ P₀).toReal) :
    ∀ᶠ h : ℝ in atTop,
      cadd Q (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h)) ≠ ⊤ := by
  filter_upwards [wadd_limsup_le_of_mean hγ hD hS_meas hS_indep hS_ident hS_pre
    hS_int hS_mean one_pos] with h hfin
  have hstop : IsStoppingTime ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h)) := by
    rw [lpaCusumStoppingTime_def]
    exact isStoppingTime_cusumStoppingTime hS_meas (Real.log h)
  exact ne_top_of_le_ne_top hfin.1 (cadd_le_wadd hstop)

private lemma cadd_liminf_ge_of_mean {P₀ P₁ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i : ℕ}
    (hγ : 0 < γ) (hD : 0 < (klDiv P₁ P₀).toReal)
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) inferInstance)
        (Q ν))
    (hS_int : Integrable (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q 1))
    (hS_mean : ∫ ω, lpaIncrement p₀Tilde p₁Tilde X Y γ i 0 ω ∂(Q 1) = γ * (klDiv P₁ P₀).toReal)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ h : ℝ in atTop,
      1 - η ≤ (cadd Q (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal /
        (Real.log h / (γ * (klDiv P₁ P₀).toReal)) := by
  set Dγ : ℝ := γ * (klDiv P₁ P₀).toReal
  have hDγ : 0 < Dγ := mul_pos hγ hD
  let ε : ℝ := min (η / 3) (1 / 4)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε_half : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_one : ε < 1 := by linarith
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε_one
  have hε_prod : 1 - η ≤ (1 - 2 * ε) * (1 - ε) := by
    have hε3 : ε ≤ η / 3 := min_le_left _ _
    nlinarith
  let ρ : ℝ := ε * Dγ / (2 * (1 - ε))
  have hρ : 0 < ρ := by positivity
  let S : ℕ → Ω → ℝ := lpaIncrement p₀Tilde p₁Tilde X Y γ i
  have h1_indep : Pairwise ((· ⟂ᵢ[Q 1] ·) on S) := by
    intro a b hab
    simpa [S] using (hS_indep 1 le_rfl).indepFun hab
  have h1_ident : ∀ j : ℕ, IdentDistrib (S j) (S 0) (Q 1) (Q 1) := by
    intro j; simpa [S] using hS_ident 1 le_rfl j
  have hslln : ∀ᵐ ω ∂(Q 1),
      Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, S j ω) / (n : ℝ)) atTop (𝓝 Dγ) := by
    have h := strong_law_ae_real S hS_int h1_indep h1_ident
    rwa [show ∫ ω, S 0 ω ∂(Q 1) = Dγ from hS_mean] at h
  let E : ℕ → Set Ω := fun N ↦ {ω | ∃ m ≤ N, (Dγ + ρ) * (N : ℝ) < cusumProcess S m ω}
  have hE_meas : ∀ N, NullMeasurableSet (E N) (Q 1) := fun N ↦ by
    have heq : E N =
        ⋃ m ∈ Finset.range (N + 1), {ω | (Dγ + ρ) * (N : ℝ) < cusumProcess S m ω} := by
      ext ω
      simp only [E, mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
    rw [heq]
    refine (MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ ?_).nullMeasurableSet
    have hm : Measurable (cusumProcess S m) :=
      ((stronglyAdapted_cusumProcess hS_meas m).mono (ℱ.le m)).measurable
    exact measurableSet_lt measurable_const hm
  have hE_ae : ∀ᵐ ω ∂(Q 1), ∀ᶠ N in atTop, ω ∉ E N := by
    filter_upwards [hslln] with ω hω
    filter_upwards [cusumProcess_le_of_tendsto_avg hDγ hρ hω] with N hN hmem
    rcases hmem with ⟨m, hmN, hgt⟩
    exact hgt.not_ge (hN m hmN)
  have hE_tendsto : Tendsto (fun N ↦ Q 1 (E N)) atTop (𝓝 0) :=
    tendsto_measure_of_ae_eventually_notMem hE_meas hE_ae
  let N : ℝ → ℕ := fun h ↦ ⌊(1 - ε) * Real.log h / Dγ⌋₊
  have hN_tendsto : Tendsto N atTop atTop := by
    have h1 : Tendsto (fun h : ℝ ↦ (1 - ε) * Real.log h / Dγ) atTop atTop :=
      (Tendsto.const_mul_atTop h1mε Real.tendsto_log_atTop).atTop_div_const hDγ
    exact tendsto_nat_floor_atTop.comp h1
  have hEN_small : ∀ᶠ h : ℝ in atTop, Q 1 (E (N h)) ≤ ENNReal.ofReal ε :=
    (hE_tendsto.comp hN_tendsto).eventually (Iic_mem_nhds (ENNReal.ofReal_pos.mpr hε0))
  have hlog_large : ∀ᶠ h : ℝ in atTop, Dγ / ε ≤ Real.log h :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Dγ / ε))
  have hgt1 : ∀ᶠ h : ℝ in atTop, (1 : ℝ) < h := eventually_gt_atTop 1
  have hcadd_fin := eventually_cadd_lpaCusum_ne_top_of_mean hγ hD hS_meas hS_indep hS_ident hS_pre
    hS_int hS_mean
  filter_upwards [hEN_small, hlog_large, hgt1, hcadd_fin] with h hEN hlogL hh1 hcfin
  set τ := lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h)
  have hlog_pos : 0 < Real.log h := Real.log_pos hh1
  have hτ_ge1 : ∀ ω, (1 : WithTop ℕ) ≤ τ ω := fun ω ↦ by
    rw [show τ = cusumStoppingTime S (Real.log h) from lpaCusumStoppingTime_def ..]
    exact one_le_cusumStoppingTime hlog_pos ω
  have hle_sub : {ω | τ ω ≤ (N h : WithTop ℕ)} ⊆ E (N h) := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    rw [show τ = cusumStoppingTime S (Real.log h) from lpaCusumStoppingTime_def ..,
      cusumStoppingTime_le_iff] at hω
    rcases hω with ⟨m, hmN, hm_ge⟩
    refine ⟨m, hmN, lt_of_lt_of_le ?_ hm_ge⟩
    have hN_le : (N h : ℝ) ≤ (1 - ε) * Real.log h / Dγ :=
      Nat.floor_le (div_nonneg (mul_nonneg h1mε.le hlog_pos.le) hDγ.le)
    have hmul : (Dγ + ρ) * (N h : ℝ) ≤ (Dγ + ρ) * ((1 - ε) * Real.log h / Dγ) :=
      mul_le_mul_of_nonneg_left hN_le (by positivity)
    have hval : (Dγ + ρ) * ((1 - ε) * Real.log h / Dγ) = (1 - ε / 2) * Real.log h := by
      simp only [ρ]
      field_simp [hDγ.ne', h1mε.ne']
      ring
    rw [hval] at hmul
    nlinarith
  have hle_meas : MeasurableSet {ω | τ ω ≤ (N h : WithTop ℕ)} := by
    have hstop : IsStoppingTime ℱ τ := by
      rw [show τ = cusumStoppingTime S (Real.log h) from lpaCusumStoppingTime_def ..]
      exact isStoppingTime_cusumStoppingTime hS_meas (Real.log h)
    exact ℱ.le (N h) _ (hstop (N h))
  have hgt_eq : {ω | (N h : WithTop ℕ) < τ ω} = {ω | τ ω ≤ (N h : WithTop ℕ)}ᶜ := by
    ext ω; simp [not_le]
  have hprob_gt : ENNReal.ofReal (1 - ε) ≤ Q 1 {ω | (N h : WithTop ℕ) < τ ω} := by
    rw [hgt_eq, prob_compl_eq_one_sub hle_meas]
    have hle_ε : Q 1 {ω | τ ω ≤ (N h : WithTop ℕ)} ≤ ENNReal.ofReal ε :=
      (measure_mono hle_sub).trans hEN
    calc ENNReal.ofReal (1 - ε)
        = 1 - ENNReal.ofReal ε := by rw [ENNReal.ofReal_sub 1 hε0.le, ENNReal.ofReal_one]
      _ ≤ 1 - Q 1 {ω | τ ω ≤ (N h : WithTop ℕ)} := tsub_le_tsub_left hle_ε 1
  have hmarkov : (N h : ℝ≥0∞) * Q 1 {ω | (N h : WithTop ℕ) < τ ω} ≤ cadd Q τ := by
    calc (N h : ℝ≥0∞) * Q 1 {ω | (N h : WithTop ℕ) < τ ω}
        = ∫⁻ _ in {ω | (N h : WithTop ℕ) < τ ω}, (N h : ℝ≥0∞) ∂(Q 1) := by simp
      _ ≤ ∫⁻ ω in {ω | (N h : WithTop ℕ) < τ ω},
            ENat.toENNReal (τ ω - (1 : WithTop ℕ)) ∂(Q 1) := by
          refine setLIntegral_mono' (hgt_eq ▸ hle_meas.compl) fun ω hω ↦ ?_
          exact natCast_le_toENNReal_sub_one hω
      _ ≤ ∫⁻ ω, ENat.toENNReal (τ ω - (1 : WithTop ℕ)) ∂(Q 1) :=
          setLIntegral_le_lintegral _ _
      _ ≤ cadd Q τ := lintegral_sub_one_le_cadd hτ_ge1
  have hcadd_ge : ENNReal.ofReal ((N h : ℝ) * (1 - ε)) ≤ cadd Q τ := by
    calc ENNReal.ofReal ((N h : ℝ) * (1 - ε))
        = (N h : ℝ≥0∞) * ENNReal.ofReal (1 - ε) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ (N h : ℝ≥0∞) * Q 1 {ω | (N h : WithTop ℕ) < τ ω} := by gcongr
      _ ≤ cadd Q τ := hmarkov
  have htoReal : (N h : ℝ) * (1 - ε) ≤ (cadd Q τ).toReal := by
    have := ENNReal.toReal_mono hcfin hcadd_ge
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) h1mε.le)] at this
  have hN_ge : (1 - 2 * ε) * (Real.log h / Dγ) ≤ (N h : ℝ) := by
    have hfl : (1 - ε) * Real.log h / Dγ - 1 < (N h : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - ε) * Real.log h / Dγ)
      linarith
    have h1_le : 1 ≤ ε * (Real.log h / Dγ) := by
      have := (div_le_iff₀ hε0).mp hlogL
      have h2 : Dγ ≤ ε * Real.log h := by linarith
      rw [mul_div_assoc']
      exact (one_le_div hDγ).mpr h2
    have heq : (1 - ε) * Real.log h / Dγ = (1 - ε) * (Real.log h / Dγ) := by ring
    linarith
  have hden_pos : 0 < Real.log h / Dγ := div_pos hlog_pos hDγ
  calc 1 - η
      ≤ (1 - 2 * ε) * (1 - ε) := hε_prod
    _ = ((1 - 2 * ε) * (Real.log h / Dγ) * (1 - ε)) / (Real.log h / Dγ) := by
        field_simp [hden_pos.ne']
    _ ≤ ((N h : ℝ) * (1 - ε)) / (Real.log h / Dγ) := by gcongr
    _ ≤ (cadd Q τ).toReal / (Real.log h / Dγ) := by gcongr

private lemma klDiv_ne_top_of_toReal_pos {μ : Measure 𝒳} {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal) :
    klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde) ≠ ⊤ := by
  intro htop
  rw [htop, ENNReal.toReal_top] at hD
  exact lt_irrefl 0 hD

private lemma lpaIncrement_postChange_int_and_mean {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q : @Measure Ω mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} (γ : ℝ) {i n : ℕ} (hi : 1 ≤ i)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    (hX_law : HasLaw (X n) (normalizedMeasure μ p₁Tilde) Q)
    (hY_int : ∀ k < i, Integrable (Y k n) Q)
    (hY_mean : ∀ k < i,
      ∫ ω, Y k n ω ∂Q = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde)) :
    Integrable (lpaIncrement p₀Tilde p₁Tilde X Y γ i n) Q ∧
      ∫ ω, lpaIncrement p₀Tilde p₁Tilde X Y γ i n ω ∂Q =
        γ * (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal := by
  have hKL_ne_top := klDiv_ne_top_of_toReal_pos hD
  have hlog_int := integrable_unnormalizedLogRatio_postChange
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hKL_ne_top hX_law
  exact ⟨integrable_lpaIncrement_postChange
      hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hKL_ne_top γ hX_law hY_int,
    integral_lpaIncrement_postChange (γ := γ)
      hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ hi hX_law.aemeasurable hX_law.map_eq
      hlog_int hY_int hY_mean⟩

/-- Eventual finiteness of Lorden's `L_WADD(τ_{log h})` as `h → ∞`, derived directly from the
unnormalized model and `integral_lpaIncrement_postChange`. -/
theorem eventually_wadd_lpaCusum_ne_top {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i : ℕ}
    (hi : 1 ≤ i) (hγ : 0 < γ)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    (hX_law : HasLaw (X 0) (normalizedMeasure μ p₁Tilde) (Q 1))
    (hY_int : ∀ k < i, Integrable (Y k 0) (Q 1))
    (hY_mean : ∀ k < i,
      ∫ ω, Y k 0 ω ∂(Q 1) = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) inferInstance)
        (Q ν)) :
    ∀ᶠ h : ℝ in atTop,
      wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h)) ≠ ⊤ := by
  obtain ⟨hS_int, hS_mean⟩ := lpaIncrement_postChange_int_and_mean
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ γ hi hD hX_law hY_int hY_mean
  exact (wadd_limsup_le_of_mean hγ hD hS_meas hS_indep hS_ident hS_pre hS_int hS_mean one_pos).mono
    fun _ h ↦ h.1

/-- Eventual finiteness of Pollak's `L_CADD(τ_{log h})` as `h → ∞`, derived directly from the
unnormalized model and `integral_lpaIncrement_postChange`. -/
theorem eventually_cadd_lpaCusum_ne_top {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i : ℕ}
    (hi : 1 ≤ i) (hγ : 0 < γ)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    (hX_law : HasLaw (X 0) (normalizedMeasure μ p₁Tilde) (Q 1))
    (hY_int : ∀ k < i, Integrable (Y k 0) (Q 1))
    (hY_mean : ∀ k < i,
      ∫ ω, Y k 0 ω ∂(Q 1) = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) inferInstance)
        (Q ν)) :
    ∀ᶠ h : ℝ in atTop,
      cadd Q (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h)) ≠ ⊤ := by
  obtain ⟨hS_int, hS_mean⟩ := lpaIncrement_postChange_int_and_mean
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ γ hi hD hX_law hY_int hY_mean
  exact eventually_cadd_lpaCusum_ne_top_of_mean hγ hD hS_meas hS_indep hS_ident hS_pre hS_int
    hS_mean

/-- First-order asymptotic equivalence for Lorden's worst-case average detection delay
`L_WADD(τ_{log h}) ~ log h / (γ * D_KL(P₁, P₀))` as `h → ∞`, derived directly from the
unnormalized model and `integral_lpaIncrement_postChange` (§5.2, Theorem `thm:delay`). -/
theorem lpaCusum_wadd_asymptotic {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i : ℕ}
    (hi : 1 ≤ i) (hγ : 0 < γ)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    (hX_law : HasLaw (X 0) (normalizedMeasure μ p₁Tilde) (Q 1))
    (hY_int : ∀ k < i, Integrable (Y k 0) (Q 1))
    (hY_mean : ∀ k < i,
      ∫ ω, Y k 0 ω ∂(Q 1) = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) inferInstance)
        (Q ν)) :
    Tendsto (fun h : ℝ ↦
        (wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal /
          (Real.log h /
            (γ * (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)))
      atTop (𝓝 1) := by
  obtain ⟨hS_int, hS_mean⟩ := lpaIncrement_postChange_int_and_mean
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ γ hi hD hX_law hY_int hY_mean
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hup := wadd_limsup_le_of_mean hγ hD hS_meas hS_indep hS_ident hS_pre hS_int hS_mean
    (half_pos hε)
  have hlo := cadd_liminf_ge_of_mean hγ hD hS_meas hS_indep hS_ident hS_pre hS_int hS_mean
    (half_pos hε)
  filter_upwards [hup, hlo, eventually_gt_atTop (1 : ℝ)] with h ⟨hfin, hle⟩ hge hh1
  have hstop : IsStoppingTime ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h)) := by
    rw [lpaCusumStoppingTime_def]
    exact isStoppingTime_cusumStoppingTime hS_meas (Real.log h)
  have hcw : (cadd Q (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal ≤
      (wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal :=
    ENNReal.toReal_mono hfin (cadd_le_wadd hstop)
  have hden_pos : 0 < Real.log h /
      (γ * (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal) :=
    div_pos (Real.log_pos hh1) (mul_pos hγ hD)
  have hge' : 1 - ε / 2 ≤
      (wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal /
        (Real.log h /
          (γ * (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)) :=
    le_trans hge (div_le_div_of_nonneg_right hcw hden_pos.le)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- First-order asymptotic equivalence for Pollak's worst-case conditional average detection delay
`L_CADD(τ_{log h}) ~ log h / (γ * D_KL(P₁, P₀))` as `h → ∞`, derived directly from the
unnormalized model and `integral_lpaIncrement_postChange` (§5.2, Theorem `thm:delay`). -/
theorem lpaCusum_cadd_asymptotic {μ : Measure 𝒳} [SigmaFinite μ]
    {p₀Tilde p₁Tilde : 𝒳 → ℝ}
    (hp₀_int : Integrable p₀Tilde μ) (hp₁_int : Integrable p₁Tilde μ)
    (hp₀_pos : ∀ᵐ x ∂μ, 0 < p₀Tilde x) (hp₁_pos : ∀ᵐ x ∂μ, 0 < p₁Tilde x)
    (hZ₀ : 0 < partitionFn μ p₀Tilde) (hZ₁ : 0 < partitionFn μ p₁Tilde)
    {Q : ℕ → @Measure Ω mΩ} [∀ ν, IsProbabilityMeasure (Q ν)]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → 𝒳} {Y : ℕ → ℕ → Ω → ℝ} {γ : ℝ} {i : ℕ}
    (hi : 1 ≤ i) (hγ : 0 < γ)
    (hD : 0 < (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)
    (hX_law : HasLaw (X 0) (normalizedMeasure μ p₁Tilde) (Q 1))
    (hY_int : ∀ k < i, Integrable (Y k 0) (Q 1))
    (hY_mean : ∀ k < i,
      ∫ ω, Y k 0 ω ∂(Q 1) = Real.log (partitionFn μ p₀Tilde / partitionFn μ p₁Tilde))
    (hS_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (lpaIncrement p₀Tilde p₁Tilde X Y γ i n))
    (hS_indep : ∀ ν ≥ 1,
      iIndepFun (fun j : ℕ ↦ lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) (Q ν))
    (hS_ident : ∀ ν ≥ 1, ∀ j : ℕ,
      IdentDistrib (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j))
        (lpaIncrement p₀Tilde p₁Tilde X Y γ i 0) (Q ν) (Q 1))
    (hS_pre : ∀ ν ≥ 1,
      Indep (ℱ (ν - 1))
        (⨆ j : ℕ, MeasurableSpace.comap
          (lpaIncrement p₀Tilde p₁Tilde X Y γ i (ν - 1 + j)) inferInstance)
        (Q ν)) :
    Tendsto (fun h : ℝ ↦
        (cadd Q (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal /
          (Real.log h /
            (γ * (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)))
      atTop (𝓝 1) := by
  obtain ⟨hS_int, hS_mean⟩ := lpaIncrement_postChange_int_and_mean
    hp₀_int hp₁_int hp₀_pos hp₁_pos hZ₀ hZ₁ γ hi hD hX_law hY_int hY_mean
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hup := wadd_limsup_le_of_mean hγ hD hS_meas hS_indep hS_ident hS_pre hS_int hS_mean
    (half_pos hε)
  have hlo := cadd_liminf_ge_of_mean hγ hD hS_meas hS_indep hS_ident hS_pre hS_int hS_mean
    (half_pos hε)
  filter_upwards [hup, hlo, eventually_gt_atTop (1 : ℝ)] with h ⟨hfin, hle⟩ hge hh1
  have hstop : IsStoppingTime ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h)) := by
    rw [lpaCusumStoppingTime_def]
    exact isStoppingTime_cusumStoppingTime hS_meas (Real.log h)
  have hcw : (cadd Q (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal ≤
      (wadd Q ℱ (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal :=
    ENNReal.toReal_mono hfin (cadd_le_wadd hstop)
  have hden_pos : 0 < Real.log h /
      (γ * (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal) :=
    div_pos (Real.log_pos hh1) (mul_pos hγ hD)
  have hle' : (cadd Q (lpaCusumStoppingTime p₀Tilde p₁Tilde X Y γ i (Real.log h))).toReal /
        (Real.log h /
          (γ * (klDiv (normalizedMeasure μ p₁Tilde) (normalizedMeasure μ p₀Tilde)).toReal)) ≤
      1 + ε / 2 :=
    le_trans (div_le_div_of_nonneg_right hcw hden_pos.le) hle
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end DelayAsymptotics

end Papers.arxiv_2410_14615
