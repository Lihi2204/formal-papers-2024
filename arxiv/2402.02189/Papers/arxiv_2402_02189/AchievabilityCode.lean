module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Yue Wu, Cunqing Hua, "DoF Analysis
   for (M, N)-Channels through a Number-Filling Puzzle", arXiv:2402.02189 (v1),
   https://arxiv.org/abs/2402.02189. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02189.ChannelModel
public import Papers.arxiv_2402_02189.LinearDecoupling
public import Papers.arxiv_2402_02189.QAMCoding
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.Tactic

/-!
# Operational IA + QAM + Expurgation Block Code and Capacity-Region Achievability

This module constructs the operational blocklength-$T$ coding scheme `NetworkBlockCode` for
Section VI of `arXiv:2402.02189v1` over $n = \lfloor T / T_0 \rfloor$ independent length-$T_0$ IA
blocks, combining:

1. **Single-IA-block discrete erasure channel**: `iaBlockDemod`, `measurable_iaBlockDemod`,
   `iaBlockChannelProb`, and `sum_iaBlockChannelProb_ne_le`.
2. **$n$-block slicing**: `blockFadingSlice`, `blockNoiseSlice`, `blockSampleSlice`, and
   `measurePreserving_blockSampleSlice`.
3. **Operational coding and achievability**: `iaRateMatrix_mem_capacityRegion`.
-/

public section

namespace Papers.arxiv_2402_02189

open MeasureTheory Filter ProbabilityTheory InformationTheory
open scoped BigOperators Topology ENNReal

/-! ### 1. Single-IA-Block Discrete Erasure Channel & Single-Letter Error Bound -/

section SingleBlockChannel

/-- Single-IA-block demodulator: on `goodFadingSet`, applies `moorePenroseZFFilter` and
nearest-grid square QAM hard-decision demodulation `qamDemod`; outside `goodFadingSet`, outputs
an erasure `none`. -/
noncomputable def iaBlockDemod {K T₀ η L : ℕ} (hL : 0 < L) (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ) (p : Fin K)
    (s : SignalColIndex G p (K * K) η) (H₀ : Fin T₀ → Fin K → Fin K → ℂ)
    (Z₀ : Fin T₀ → Fin K → ℂ) (x : Fin (L * L)) : Option (Fin (L * L)) :=
  @ite _ (H₀ ∈ goodFadingSet N G ξ H_max R_zf (η := η)) (Classical.propDecidable _)
    (some (qamGridEquiv L (qamDemod L hL Δ (qamSymbol L Δ ((qamGridEquiv L).symm x) +
      dotProduct (moorePenroseZFFilter N G ξ H₀ p s) (fun t₀ ↦ Z₀ t₀ p))))) none

/-- Definitional unfolding of `iaBlockDemod`. -/
lemma iaBlockDemod_def {K T₀ η L : ℕ} (hL : 0 < L) (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ) (p : Fin K)
    (s : SignalColIndex G p (K * K) η) (H₀ : Fin T₀ → Fin K → Fin K → ℂ)
    (Z₀ : Fin T₀ → Fin K → ℂ) (x : Fin (L * L)) :
    iaBlockDemod hL N G ξ H_max R_zf Δ p s H₀ Z₀ x =
      @ite _ (H₀ ∈ goodFadingSet N G ξ H_max R_zf (η := η)) (Classical.propDecidable _)
        (some (qamGridEquiv L (qamDemod L hL Δ (qamSymbol L Δ ((qamGridEquiv L).symm x) +
          dotProduct (moorePenroseZFFilter N G ξ H₀ p s) (fun t₀ ↦ Z₀ t₀ p))))) none := by rfl

private lemma measurable_zfNoise {K T₀ η : ℕ} (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T₀ (maxSymbol G)) (p : Fin K) (s : SignalColIndex G p (K * K) η) :
    Measurable (fun hz : (Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ) ↦
      dotProduct (moorePenroseZFFilter N G ξ hz.1 p s) (fun t₀ ↦ hz.2 t₀ p)) := by
  simp only [dotProduct]
  refine Finset.measurable_sum _ fun t₀ _ ↦ Measurable.mul
    ((measurable_pi_apply t₀).comp
      ((measurable_moorePenroseZFFilter N G ξ p s).comp measurable_fst))
    ((measurable_pi_apply p).comp ((measurable_pi_apply t₀).comp measurable_snd))

/-- Measurability of `iaBlockDemod` in the single-block fading and noise pair `(H₀, Z₀)`. -/
theorem measurable_iaBlockDemod {K T₀ η L : ℕ} (hL : 0 < L) (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ) (p : Fin K)
    (s : SignalColIndex G p (K * K) η) (x : Fin (L * L)) :
    Measurable (fun hz : (Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ) ↦
      iaBlockDemod hL N G ξ H_max R_zf Δ p s hz.1 hz.2 x) := by
  classical
  have hgood := (measurableSet_goodFadingSet N G ξ H_max R_zf (η := η)).preimage
    (measurable_fst : Measurable (fun hz : (Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ) ↦
      hz.1))
  have hdemod : Measurable (fun hz : (Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ) ↦
      some (qamGridEquiv L (qamDemod L hL Δ (qamSymbol L Δ ((qamGridEquiv L).symm x) +
        dotProduct (moorePenroseZFFilter N G ξ hz.1 p s) (fun t₀ ↦ hz.2 t₀ p))))) :=
    Option.measurable_some.comp ((measurable_of_countable (qamGridEquiv L)).comp
      ((measurable_qamDemod L hL Δ).comp (measurable_const.add (measurable_zfNoise N G ξ p s))))
  simpa only [iaBlockDemod_def] using Measurable.ite hgood hdemod measurable_const

/-- Induced single-IA-block discrete erasure channel transition probability
$W_{p, s}(y \mid x)$ under `blockFadingMeasure K T₀ μ_re` and `blockNoiseMeasure K T₀`. -/
noncomputable def iaBlockChannelProb {K T₀ η L : ℕ} (hL : 0 < L)
    (N G : Matrix (Fin K) (Fin K) ℕ) (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ)
    (μ_re : Measure ℝ) (p : Fin K) (s : SignalColIndex G p (K * K) η) (x : Fin (L * L))
    (y : Option (Fin (L * L))) : ℝ :=
  ((blockFadingMeasure K T₀ μ_re).prod (blockNoiseMeasure K T₀)).real
    {hz | iaBlockDemod hL N G ξ H_max R_zf Δ p s hz.1 hz.2 x = y}

/-- Definitional unfolding of `iaBlockChannelProb`. -/
lemma iaBlockChannelProb_def {K T₀ η L : ℕ} (hL : 0 < L) (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ) (μ_re : Measure ℝ) (p : Fin K)
    (s : SignalColIndex G p (K * K) η) (x : Fin (L * L)) (y : Option (Fin (L * L))) :
    iaBlockChannelProb hL N G ξ H_max R_zf Δ μ_re p s x y =
      ((blockFadingMeasure K T₀ μ_re).prod (blockNoiseMeasure K T₀)).real
        {hz | iaBlockDemod hL N G ξ H_max R_zf Δ p s hz.1 hz.2 x = y} := by rfl

/-- Nonnegativity of `iaBlockChannelProb`. -/
theorem iaBlockChannelProb_nonneg {K T₀ η L : ℕ} (hL : 0 < L) (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ) (μ_re : Measure ℝ) (p : Fin K)
    (s : SignalColIndex G p (K * K) η) (x : Fin (L * L)) (y : Option (Fin (L * L))) :
    0 ≤ iaBlockChannelProb hL N G ξ H_max R_zf Δ μ_re p s x y := measureReal_nonneg

private lemma measurableSet_option_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (y : Option α) : MeasurableSet ({y} : Set (Option α)) := by
  cases y with
  | none => exact Option.measurableSet_none
  | some a =>
      have h : ({some a} : Set (Option α)) = some '' {a} := by ext z; simp
      exact h ▸ Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton a)

/-- The single-IA-block transition probabilities sum to `1` over `Option (Fin (L * L))`. -/
theorem sum_iaBlockChannelProb_eq_one {K T₀ η L : ℕ} (hL : 0 < L) (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ) {μ_re : Measure ℝ}
    [IsProbabilityMeasure μ_re] (p : Fin K) (s : SignalColIndex G p (K * K) η)
    (x : Fin (L * L)) :
    ∑ y : Option (Fin (L * L)), iaBlockChannelProb hL N G ξ H_max R_zf Δ μ_re p s x y = 1 := by
  let P := (blockFadingMeasure K T₀ μ_re).prod (blockNoiseMeasure K T₀)
  let S : Option (Fin (L * L)) → Set ((Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ)) :=
    fun y ↦ {hz | iaBlockDemod hL N G ξ H_max R_zf Δ p s hz.1 hz.2 x = y}
  have hdisj :
      ((Finset.univ : Finset (Option (Fin (L * L)))) : Set (Option (Fin (L * L)))).PairwiseDisjoint
        S := fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas : ∀ y ∈ (Finset.univ : Finset (Option (Fin (L * L)))), MeasurableSet (S y) :=
    fun y _ ↦ (measurable_iaBlockDemod hL N G ξ H_max R_zf Δ p s x)
      (measurableSet_option_singleton y)
  have huniv : (⋃ y ∈ (Finset.univ : Finset (Option (Fin (L * L)))), S y) = Set.univ := by
    ext hz; simp [S]
  have hsum := measureReal_biUnion_finset (μ := P) hdisj hmeas
  rw [huniv] at hsum; simp only [iaBlockChannelProb_def]; rw [← hsum]; simp [P, Measure.real]

/-- Single-letter error probability bound for `iaBlockChannelProb`: assuming `0 < Δ`, `0 ≤ R_zf`,
and `1 - δ ≤ (blockFadingMeasure K T₀ μ_re).real (goodFadingSet ...)`, the total error
probability `∑ y ≠ some x, W x y` is at most `δ + 4 * R_zf / Δ ^ 2`. -/
theorem sum_iaBlockChannelProb_ne_le {K T₀ η L : ℕ} (hL : 0 < L) (N G : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T₀ (maxSymbol G)) {H_max R_zf Δ δ : ℝ} (hΔ : 0 < Δ) (hR_zf : 0 ≤ R_zf)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re]
    (hgood : 1 - δ ≤ (blockFadingMeasure K T₀ μ_re).real
      (goodFadingSet N G ξ H_max R_zf (η := η)))
    (p : Fin K) (s : SignalColIndex G p (K * K) η) (x : Fin (L * L)) :
    ∑ y ∈ Finset.univ.filter (fun y : Option (Fin (L * L)) ↦ y ≠ some x),
      iaBlockChannelProb hL N G ξ H_max R_zf Δ μ_re p s x y ≤ δ + 4 * R_zf / Δ ^ 2 := by
  classical
  let μ_f := blockFadingMeasure K T₀ μ_re
  let μ_n := blockNoiseMeasure K T₀
  let P := μ_f.prod μ_n
  let good := goodFadingSet N G ξ H_max R_zf (η := η)
  let F : Finset (Option (Fin (L * L))) := Finset.univ.filter (fun y ↦ y ≠ some x)
  let S : Option (Fin (L * L)) → Set ((Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ)) :=
    fun y ↦ {hz | iaBlockDemod hL N G ξ H_max R_zf Δ p s hz.1 hz.2 x = y}
  have hdisj : (F : Set (Option (Fin (L * L)))).PairwiseDisjoint S :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have hmeas : ∀ y ∈ F, MeasurableSet (S y) := fun y _ ↦
    (measurable_iaBlockDemod hL N G ξ H_max R_zf Δ p s x) (measurableSet_option_singleton y)
  have hpart : (⋃ y ∈ F, S y) =
      {hz | iaBlockDemod hL N G ξ H_max R_zf Δ p s hz.1 hz.2 x ≠ some x} := by ext hz; simp [F, S]
  have hsum_eq : (∑ y ∈ F, iaBlockChannelProb hL N G ξ H_max R_zf Δ μ_re p s x y) =
      P.real {hz | iaBlockDemod hL N G ξ H_max R_zf Δ p s hz.1 hz.2 x ≠ some x} := by
    rw [← hpart]; exact (measureReal_biUnion_finset (μ := P) hdisj hmeas).symm
  let A : Set ((Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ)) := goodᶜ ×ˢ Set.univ
  let B : Set ((Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ)) :=
    {hz | hz.1 ∈ good ∧ (Δ / 2) ^ 2 ≤
      ‖dotProduct (moorePenroseZFFilter N G ξ hz.1 p s) (fun t₀ ↦ hz.2 t₀ p)‖ ^ 2}
  have hsub : {hz | iaBlockDemod hL N G ξ H_max R_zf Δ p s hz.1 hz.2 x ≠ some x} ⊆ A ∪ B := by
    intro ⟨H₀, Z₀⟩ hne
    by_cases hH : H₀ ∈ good
    · refine Or.inr ⟨hH, not_lt.mp fun hlt ↦ hne ?_⟩
      rw [iaBlockDemod_def, ite_eq_left hH, qamDemod_eq_of_norm_sq_lt L hL hΔ _ hlt,
        (qamGridEquiv L).apply_symm_apply]
    · exact Or.inl ⟨hH, Set.mem_univ Z₀⟩
  have hA_bound : P.real A ≤ δ := by
    have hA_meas : P A = μ_f goodᶜ := by
      rw [show P A = (μ_f.prod μ_n) (goodᶜ ×ˢ Set.univ) from rfl, Measure.prod_prod,
        measure_univ, mul_one]
    have hmeas_good : MeasurableSet good := measurableSet_goodFadingSet N G ξ H_max R_zf (η := η)
    have hA_real : P.real A = 1 - μ_f.real good := by
      rw [Measure.real, hA_meas, ← Measure.real, measureReal_compl hmeas_good]; simp [Measure.real]
    have hgood' : 1 - δ ≤ μ_f.real good := by dsimp only [good, μ_f]; exact hgood
    linarith
  have hB_meas : MeasurableSet B :=
    ((measurableSet_goodFadingSet N G ξ H_max R_zf (η := η)).preimage measurable_fst).inter
      (measurableSet_le measurable_const
        ((continuous_norm.pow 2).measurable.comp (measurable_zfNoise N G ξ p s)))
  have hB_bound : P.real B ≤ 4 * R_zf / Δ ^ 2 := by
    have h_slice : ∀ H₀ ∈ good, μ_n {Z₀ | (Δ / 2) ^ 2 ≤
        ‖dotProduct (moorePenroseZFFilter N G ξ H₀ p s) (fun t₀ ↦ Z₀ t₀ p)‖ ^ 2} ≤
        ENNReal.ofReal (4 * R_zf / Δ ^ 2) := fun H₀ hH₀ ↦ by
      dsimp only [good] at hH₀; rw [goodFadingSet_def] at hH₀
      let w := moorePenroseZFFilter N G ξ H₀ p s
      have h1 : (Δ / 2) ^ 2 * μ_n.real {Z₀ | (Δ / 2) ^ 2 ≤ ‖dotProduct w (fun t₀ ↦ Z₀ t₀ p)‖ ^ 2} ≤
          R_zf :=
        (mul_meas_ge_le_integral_of_nonneg (μ := μ_n) (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_norm_sq_dotProduct_blockNoise (K := K) (T := T₀) p w) ((Δ / 2) ^ 2)).trans
          ((integral_norm_sq_dotProduct_blockNoise (K := K) (T := T₀) p w) ▸ hH₀.2.2 p s)
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal
        (((le_div_iff₀' (by positivity : 0 < (Δ / 2) ^ 2)).mpr h1).trans_eq (by field_simp; ring))
    have hPB : P B ≤ ENNReal.ofReal (4 * R_zf / Δ ^ 2) := by
      rw [show P B = (μ_f.prod μ_n) B from rfl, Measure.prod_apply hB_meas]
      calc ∫⁻ H₀, μ_n (Prod.mk H₀ ⁻¹' B) ∂μ_f
          ≤ ∫⁻ _H₀, ENNReal.ofReal (4 * R_zf / Δ ^ 2) ∂μ_f := lintegral_mono fun H₀ ↦ by
            by_cases hH₀ : H₀ ∈ good
            · simpa [B, hH₀] using h_slice H₀ hH₀
            · have hempty : Prod.mk H₀ ⁻¹' B = ∅ := by ext Z₀; simp [B, hH₀]
              rw [hempty, measure_empty]; exact bot_le
        _ = ENNReal.ofReal (4 * R_zf / Δ ^ 2) := by rw [lintegral_const, measure_univ, mul_one]
    have hPB_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hPB
    rwa [ENNReal.toReal_ofReal (by positivity)] at hPB_real
  rw [hsum_eq]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le A B).trans (add_le_add hA_bound hB_bound))

end SingleBlockChannel

/-! ### 2. $n$-Block Slicing `MeasurePreserving` -/

section BlockSlicing

/-- Block-slicing index map sending block `b : Fin n` and slot `t₀ : Fin T₀` to `Fin T` when
`n * T₀ ≤ T`. -/
def blockSliceIndex {n T₀ T : ℕ} (hT : n * T₀ ≤ T) (b : Fin n) (t₀ : Fin T₀) : Fin T :=
  ⟨b.1 * T₀ + t₀.1, by nlinarith [b.2, t₀.2]⟩

/-- Definitional unfolding of `blockSliceIndex`. -/
lemma blockSliceIndex_def {n T₀ T : ℕ} (hT : n * T₀ ≤ T) (b : Fin n) (t₀ : Fin T₀) :
    blockSliceIndex hT b t₀ = ⟨b.1 * T₀ + t₀.1, by nlinarith [b.2, t₀.2]⟩ := by rfl

/-- Slicing a length-`T` fading tensor into `n` independent length-`T₀` IA blocks. -/
def blockFadingSlice {K n T₀ T : ℕ} (hT : n * T₀ ≤ T)
    (H : Fin T → Fin K → Fin K → ℂ) (b : Fin n) (t₀ : Fin T₀) : Fin K → Fin K → ℂ :=
  H (blockSliceIndex hT b t₀)

/-- Definitional unfolding of `blockFadingSlice`. -/
lemma blockFadingSlice_def {K n T₀ T : ℕ} (hT : n * T₀ ≤ T)
    (H : Fin T → Fin K → Fin K → ℂ) (b : Fin n) (t₀ : Fin T₀) :
    blockFadingSlice hT H b t₀ = H (blockSliceIndex hT b t₀) := by rfl

/-- Slicing a length-`T` noise tensor into `n` independent length-`T₀` IA blocks. -/
def blockNoiseSlice {K n T₀ T : ℕ} (hT : n * T₀ ≤ T)
    (Z : Fin T → Fin K → ℂ) (b : Fin n) (t₀ : Fin T₀) : Fin K → ℂ :=
  Z (blockSliceIndex hT b t₀)

/-- Definitional unfolding of `blockNoiseSlice`. -/
lemma blockNoiseSlice_def {K n T₀ T : ℕ} (hT : n * T₀ ≤ T)
    (Z : Fin T → Fin K → ℂ) (b : Fin n) (t₀ : Fin T₀) :
    blockNoiseSlice hT Z b t₀ = Z (blockSliceIndex hT b t₀) := by rfl

/-- Slicing a joint fading-and-noise realization into `n` independent length-`T₀` IA block pairs. -/
def blockSampleSlice {K n T₀ T : ℕ} (hT : n * T₀ ≤ T)
    (HZ : (Fin T → Fin K → Fin K → ℂ) × (Fin T → Fin K → ℂ)) (b : Fin n) :
    (Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ) :=
  (blockFadingSlice hT HZ.1 b, blockNoiseSlice hT HZ.2 b)

/-- Definitional unfolding of `blockSampleSlice`. -/
lemma blockSampleSlice_def {K n T₀ T : ℕ} (hT : n * T₀ ≤ T)
    (HZ : (Fin T → Fin K → Fin K → ℂ) × (Fin T → Fin K → ℂ)) (b : Fin n) :
    blockSampleSlice hT HZ b = (blockFadingSlice hT HZ.1 b, blockNoiseSlice hT HZ.2 b) := by rfl

private lemma blockSliceIndex_injective {n T₀ T : ℕ} (hT : n * T₀ ≤ T) :
    Function.Injective (fun bt : Fin n × Fin T₀ ↦ blockSliceIndex hT bt.1 bt.2) := by
  rintro ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h
  have hval : b₁.1 * T₀ + t₁.1 = b₂.1 * T₀ + t₂.1 := congrArg Fin.val h
  have hb : b₁.1 = b₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : b₁.1 + 1 ≤ b₂.1 := hlt; nlinarith [t₁.2, t₂.2]
    · have : b₂.1 + 1 ≤ b₁.1 := hgt; nlinarith [t₁.2, t₂.2]
  rw [hb] at hval
  exact Prod.ext (Fin.ext hb) (Fin.ext (Nat.add_left_cancel hval))

/-- Generic `MeasurePreserving` property for slicing a length-`T` i.i.d. product measure into
`n` independent length-`T₀` blocks when `n * T₀ ≤ T`. -/
theorem measurePreserving_pi_blockSlice {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n T₀ T : ℕ} (hT : n * T₀ ≤ T) :
    MeasurePreserving (fun (x : Fin T → α) (b : Fin n) (t₀ : Fin T₀) ↦ x (blockSliceIndex hT b t₀))
      (Measure.pi fun _ : Fin T ↦ ν) (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin T₀ ↦ ν)
        := by
  let e : (b : Fin n) × Fin T₀ ↪ Fin T :=
    ⟨fun p ↦ blockSliceIndex hT p.1 p.2, fun ⟨b₁, t₁⟩ ⟨b₂, t₂⟩ h ↦ by
      rcases Prod.ext_iff.mp (blockSliceIndex_injective hT (a₁ := (b₁, t₁)) (a₂ := (b₂, t₂)) h)
        with ⟨hb, ht⟩
      exact Sigma.ext hb (heq_of_eq ht)⟩
  exact (TauCeti.measurePreserving_piCurry (fun (_ : Fin n) (_ : Fin T₀) ↦ ν)).comp
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin T ↦ ν) e)

private lemma measurePreserving_piZip {n : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μA : Measure α) (μB : Measure β) [IsProbabilityMeasure μA] [IsProbabilityMeasure μB] :
    MeasurePreserving (fun p : (Fin n → α) × (Fin n → β) ↦ fun b : Fin n ↦ (p.1 b, p.2 b))
      ((Measure.pi fun _ : Fin n ↦ μA).prod (Measure.pi fun _ : Fin n ↦ μB))
      (Measure.pi fun _ : Fin n ↦ μA.prod μB) := by
  let zip : (Fin n → α) × (Fin n → β) → Fin n → α × β := fun p b ↦ (p.1 b, p.2 b)
  have hzip_meas : Measurable zip := measurable_pi_iff.mpr fun b ↦
    ((measurable_pi_apply b).comp measurable_fst).prodMk
      ((measurable_pi_apply b).comp measurable_snd)
  let fsA : μA.FiniteSpanningSetsIn {s | MeasurableSet s} :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ .univ, fun _ ↦ measure_lt_top μA _, Set.iUnion_const _⟩
  let fsB : μB.FiniteSpanningSetsIn {t | MeasurableSet t} :=
    ⟨fun _ ↦ Set.univ, fun _ ↦ .univ, fun _ ↦ measure_lt_top μB _, Set.iUnion_const _⟩
  refine ⟨hzip_meas, (Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_prod)
    (fun _ ↦ isPiSystem_prod) (fun _ ↦ fsA.prod fsB) fun s hs ↦ ?_).symm⟩
  choose u hu v hv huv using hs
  have hpre : zip ⁻¹' Set.univ.pi s = (Set.univ.pi u) ×ˢ (Set.univ.pi v) := by
    ext ⟨f, g⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, zip, ← huv]
    exact forall_and
  rw [Measure.map_apply hzip_meas (MeasurableSet.univ_pi fun b ↦ huv b ▸ (hu b).prod (hv b)),
    hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun b _ ↦ by rw [← huv b, Measure.prod_prod]

/-- Slicing `(blockFadingMeasure K T μ_re).prod (blockNoiseMeasure K T)` into `n` blocks of
length `T₀` is `MeasurePreserving` onto the `n`-fold i.i.d. product measure. -/
theorem measurePreserving_blockSampleSlice {K n T₀ T : ℕ} (hT : n * T₀ ≤ T)
    (μ_re : Measure ℝ) [IsProbabilityMeasure μ_re] :
    MeasurePreserving (blockSampleSlice (K := K) hT)
      ((blockFadingMeasure K T μ_re).prod (blockNoiseMeasure K T))
      (Measure.pi fun _ : Fin n ↦
        (blockFadingMeasure K T₀ μ_re).prod (blockNoiseMeasure K T₀)) := by
  have mpF : MeasurePreserving (blockFadingSlice hT)
      (blockFadingMeasure K T μ_re) (Measure.pi fun _ : Fin n ↦ blockFadingMeasure K T₀ μ_re) := by
    simp_rw [blockFadingMeasure_def]; exact measurePreserving_pi_blockSlice _ hT
  have mpN : MeasurePreserving (blockNoiseSlice hT)
      (blockNoiseMeasure K T) (Measure.pi fun _ : Fin n ↦ blockNoiseMeasure K T₀) := by
    simp_rw [blockNoiseMeasure_def]; exact measurePreserving_pi_blockSlice _ hT
  exact (measurePreserving_piZip (blockFadingMeasure K T₀ μ_re) (blockNoiseMeasure K T₀)).comp
    (mpF.prod mpN)

end BlockSlicing

/-! ### 3. Operational `NetworkBlockCode` and `capacityRegion` Membership -/

section OperationalAchievability

private lemma measurable_of_pi_option {n Q R : ℕ} (f : (Fin n → Option (Fin Q)) → Fin R) :
    Measurable f := by
  let _ : MeasurableSingletonClass (Option (Fin Q)) := ⟨measurableSet_option_singleton⟩
  exact measurable_of_countable f

private noncomputable def iaBlockObs {K T₀ T n η L : ℕ} (hL : 0 < L)
    (N G : Matrix (Fin K) (Fin K) ℕ) (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ)
    (hT : n * T₀ ≤ T) (p : Fin K) (s : SignalColIndex G p (K * K) η)
    (H : Fin T → Fin K → Fin K → ℂ) (Y_p : Fin T → ℂ) (b : Fin n) : Option (Fin (L * L)) :=
  let H₀ := blockFadingSlice hT H b
  let Y₀ : Fin T₀ → ℂ := fun t₀ ↦ Y_p (blockSliceIndex hT b t₀)
  @ite _ (H₀ ∈ goodFadingSet N G ξ H_max R_zf (η := η)) (Classical.propDecidable _)
    (some (qamGridEquiv L (qamDemod L hL Δ (dotProduct (moorePenroseZFFilter N G ξ H₀ p s) Y₀))))
    none

private lemma measurable_blockFadingSlice_at {K T₀ T n : ℕ} (hT : n * T₀ ≤ T) (b : Fin n) :
    Measurable (fun H : Fin T → Fin K → Fin K → ℂ ↦ blockFadingSlice hT H b) :=
  measurable_pi_iff.mpr fun t₀ ↦ measurable_pi_apply (blockSliceIndex hT b t₀)

private lemma measurable_iaBlockObs {K T₀ T n η L : ℕ} (hL : 0 < L)
    (N G : Matrix (Fin K) (Fin K) ℕ) (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ)
    (hT : n * T₀ ≤ T) (p : Fin K) (s : SignalColIndex G p (K * K) η) (b : Fin n) :
    Measurable (fun HY : (Fin T → Fin K → Fin K → ℂ) × (Fin T → ℂ) ↦
      iaBlockObs hL N G ξ H_max R_zf Δ hT p s HY.1 HY.2 b) := by
  classical
  have hH_sl : Measurable (fun HY : (Fin T → Fin K → Fin K → ℂ) × (Fin T → ℂ) ↦
      blockFadingSlice hT HY.1 b) := (measurable_blockFadingSlice_at hT b).comp measurable_fst
  have hgood := (measurableSet_goodFadingSet N G ξ H_max R_zf (η := η)).preimage hH_sl
  have hdot : Measurable (fun HY : (Fin T → Fin K → Fin K → ℂ) × (Fin T → ℂ) ↦
      dotProduct (moorePenroseZFFilter N G ξ (blockFadingSlice hT HY.1 b) p s)
        (fun t₀ ↦ HY.2 (blockSliceIndex hT b t₀))) := by
    simp only [dotProduct]
    refine Finset.measurable_sum _ fun t₀ _ ↦ Measurable.mul
      ((measurable_pi_apply t₀).comp ((measurable_moorePenroseZFFilter N G ξ p s).comp hH_sl))
      ((measurable_pi_apply (blockSliceIndex hT b t₀)).comp measurable_snd)
  have hdemod : Measurable (fun HY : (Fin T → Fin K → Fin K → ℂ) × (Fin T → ℂ) ↦
      some (qamGridEquiv L (qamDemod L hL Δ
        (dotProduct (moorePenroseZFFilter N G ξ (blockFadingSlice hT HY.1 b) p s)
          (fun t₀ ↦ HY.2 (blockSliceIndex hT b t₀)))))) :=
    Option.measurable_some.comp ((measurable_of_countable (qamGridEquiv L)).comp
      ((measurable_qamDemod L hL Δ).comp hdot))
  simpa only [iaBlockObs] using Measurable.ite hgood hdemod measurable_const

private noncomputable def iaBlockCode {K T₀ T n η L Ms : ℕ}
    {M G : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (hM : IsZeroOneMatrix M) (hG : IsValidPrecodingMatrix M G) (hT₀_pos : 0 < T₀)
    (hT : n * T₀ ≤ T) (hL : 0 < L) (N : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ) (hmc_pos : ∀ p q, 1 ≤ mc p q)
    (splitMsg : ∀ p q : Fin K, 0 < G p q → Fin (mc p q) → ((Fin (K * K) → Fin η) → Fin Ms))
    (joinMsg : ∀ p q : Fin K, 0 < G p q → ((Fin (K * K) → Fin η) → Fin Ms) → Fin (mc p q))
    (enc_s : ∀ p : Fin K, SignalColIndex G p (K * K) η → Fin Ms → Fin n → Fin (L * L))
    (dec_s : ∀ p : Fin K, SignalColIndex G p (K * K) η → (Fin n → Option (Fin (L * L))) → Fin Ms) :
    NetworkBlockCode K T M mc where
  enc q H a_q t :=
    if h : t.1 < n * T₀ then
      let b : Fin n := ⟨t.1 / T₀, Nat.div_lt_of_lt_mul (mul_comm n T₀ ▸ h)⟩
      let t₀ : Fin T₀ := ⟨t.1 % T₀, Nat.mod_lt t.1 hT₀_pos⟩
      let H₀ := blockFadingSlice hT H b
      @ite _ (H₀ ∈ goodFadingSet N G ξ H_max R_zf (η := η)) (Classical.propDecidable _)
        (let bSym : Fin K → Fin K → (Fin (K * K) → Fin η) → ℂ := fun p q' α ↦
          if q' = q then if hpq : 0 < G p q then
            qamSymbol L Δ ((qamGridEquiv L).symm
              (enc_s p ⟨⟨q, hpq⟩, α⟩ (splitMsg p q hpq (a_q p (hG.msg_eq_one_of_pos hM hpq)) α) b))
          else 0 else 0
        iaTransmitVec N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H₀ ξ) bSym q t₀) 0
    else 0
  enc_measurable q a_q := by
    classical
    refine measurable_pi_iff.mpr fun t ↦ ?_
    by_cases ht : t.1 < n * T₀
    · simp only [ht, ↓reduceDIte]
      let b : Fin n := ⟨t.1 / T₀, Nat.div_lt_of_lt_mul (mul_comm n T₀ ▸ ht)⟩
      let t₀ : Fin T₀ := ⟨t.1 % T₀, Nat.mod_lt t.1 hT₀_pos⟩
      let bSym : Fin K → Fin K → (Fin (K * K) → Fin η) → ℂ := fun p q' α ↦
        if q' = q then if hpq : 0 < G p q then
          qamSymbol L Δ ((qamGridEquiv L).symm
            (enc_s p ⟨⟨q, hpq⟩, α⟩ (splitMsg p q hpq (a_q p (hG.msg_eq_one_of_pos hM hpq)) α) b))
        else 0 else 0
      have hH_sl := measurable_blockFadingSlice_at (K := K) hT b
      have hgood := (measurableSet_goodFadingSet N G ξ H_max R_zf (η := η)).preimage hH_sl
      have htx : Measurable (fun H : Fin T → Fin K → Fin K → ℂ ↦
          iaTransmitVec N G (canonicalConflictEmbedding N G)
            (iaVarOfFadingSeed (blockFadingSlice hT H b) ξ) bSym q t₀) := by
        simp only [iaTransmitVec_def, Finset.sum_apply, Matrix.mulVec, dotProduct]
        refine Finset.measurable_sum _ fun p _ ↦ Finset.measurable_sum _ fun α _ ↦
          Measurable.mul_const ?_ _
        simp only [matrixU_apply, iaVarOfFadingSeed_def]
        refine Finset.measurable_prod _ fun v _ ↦ Measurable.pow_const ?_ _
        rcases v with ⟨r, q'⟩ | u <;> dsimp only
        · exact (measurable_pi_apply q').comp ((measurable_pi_apply r).comp
            ((measurable_pi_apply t₀).comp hH_sl))
        · exact measurable_const
      exact Measurable.ite hgood htx measurable_const
    · simp only [ht, ↓reduceDIte]; exact measurable_const
  dec p q H Y_p :=
    if hpq : 0 < G p q then
      joinMsg p q hpq fun α ↦
        dec_s p ⟨⟨q, hpq⟩, α⟩ (iaBlockObs hL N G ξ H_max R_zf Δ hT p ⟨⟨q, hpq⟩, α⟩ H Y_p)
    else ⟨0, hmc_pos p q⟩
  dec_measurable p q := by
    by_cases hpq : 0 < G p q
    · simp only [hpq, ↓reduceDIte]
      exact (measurable_of_countable (joinMsg p q hpq)).comp (measurable_pi_iff.mpr fun α ↦
        (measurable_of_pi_option _).comp (measurable_pi_iff.mpr fun b ↦
          measurable_iaBlockObs hL N G ξ H_max R_zf Δ hT p ⟨⟨q, hpq⟩, α⟩ b))
    · simp only [hpq, ↓reduceDIte]; exact measurable_const

private lemma satisfiesNetworkBlockPower_iaBlockCode {K T₀ T n η L Ms : ℕ}
    {M G : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ} [∀ p q, NeZero (mc p q)]
    (hM : IsZeroOneMatrix M) (hG : IsValidPrecodingMatrix M G) (hT₀_pos : 0 < T₀)
    (hT : n * T₀ ≤ T) (hT_pos : 1 ≤ T) (hL : 0 < L) (N : Matrix (Fin K) (Fin K) ℕ)
    (ξ : IASeed K T₀ (maxSymbol G)) {H_max R_zf Δ B_U P : ℝ} (hΔ : 0 < Δ)
    (hBU : ∀ H : Fin T₀ → Fin K → Fin K → ℂ, (∀ t p q, ‖H t p q‖ ^ 2 ≤ 2 * H_max ^ 2) →
      ∀ (q : Fin K) (t : Fin T₀),
        (∑ p ∈ Finset.univ.filter (fun p : Fin K ↦ 0 < G p q), ∑ α : Fin (K * K) → Fin η,
          ‖matrixU N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ)
            ⟨G p q, entry_lt_maxSymbol G p q⟩ t α‖ ^ 2) ≤ B_U)
    (hP_pow : 2 * B_U * (K : ℝ) * ((η ^ (K * K) : ℕ) : ℝ) * Δ ^ 2 * (L : ℝ) ^ 2 ≤ P)
    (hmc_pos : ∀ p q, 1 ≤ mc p q)
    (splitMsg : ∀ p q : Fin K, 0 < G p q → Fin (mc p q) → ((Fin (K * K) → Fin η) → Fin Ms))
    (joinMsg : ∀ p q : Fin K, 0 < G p q → ((Fin (K * K) → Fin η) → Fin Ms) → Fin (mc p q))
    (enc_s : ∀ p : Fin K, SignalColIndex G p (K * K) η → Fin Ms → Fin n → Fin (L * L))
    (dec_s : ∀ p : Fin K, SignalColIndex G p (K * K) η → (Fin n → Option (Fin (L * L))) → Fin Ms)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] (hP_nn : 0 ≤ P) :
    satisfiesNetworkBlockPower μ_re P
      (iaBlockCode hM hG hT₀_pos hT hL N ξ H_max R_zf Δ hmc_pos splitMsg joinMsg enc_s dec_s) := by
  classical
  let C := iaBlockCode hM hG hT₀_pos hT hL N ξ H_max R_zf Δ hmc_pos splitMsg joinMsg enc_s dec_s
  have hpt : ∀ (a : MsgTuple K mc) (H : Fin T → Fin K → Fin K → ℂ) (q : Fin K) (t : Fin T),
      ‖codeTxSignal C a H q t‖ ^ 2 ≤ P := fun a H q t ↦ by
    rw [codeTxSignal_def]; dsimp [C, iaBlockCode]
    by_cases ht : t.1 < n * T₀
    · simp only [ht, ↓reduceDIte]
      let b : Fin n := ⟨t.1 / T₀, Nat.div_lt_of_lt_mul (mul_comm n T₀ ▸ ht)⟩
      let t₀ : Fin T₀ := ⟨t.1 % T₀, Nat.mod_lt t.1 hT₀_pos⟩
      let H₀ := blockFadingSlice hT H b
      by_cases hgood : H₀ ∈ goodFadingSet N G ξ H_max R_zf (η := η)
      · rw [ite_eq_left hgood]
        let U : Fin K → (Fin (K * K) → Fin η) → ℂ := fun p α ↦
          matrixU N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H₀ ξ)
            ⟨G p q, entry_lt_maxSymbol G p q⟩ t₀ α
        let bS : Fin K → (Fin (K * K) → Fin η) → ℂ := fun p α ↦
          if hpq : 0 < G p q then qamSymbol L Δ ((qamGridEquiv L).symm
            (enc_s p ⟨⟨q, hpq⟩, α⟩ (splitMsg p q hpq (a p q) α) b)) else 0
        have hsum_eq :
            iaTransmitVec N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H₀ ξ)
              (fun p q' α ↦ if q' = q then bS p α else 0) q t₀ =
              ∑ p ∈ Finset.univ.filter (fun p : Fin K ↦ 0 < G p q),
                ∑ α : Fin (K * K) → Fin η, U p α * bS p α := by
          simp only [iaTransmitVec_def, Finset.sum_apply, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_; simp [U]
        rw [show (fun p q' α ↦ if q' = q then if hpq : 0 < G p q then qamSymbol L Δ
            ((qamGridEquiv L).symm (enc_s p ⟨⟨q, hpq⟩, α⟩ (splitMsg p q hpq (a p q) α) b))
            else 0 else 0) = fun p q' α ↦ if q' = q then bS p α else 0 from rfl, hsum_eq]
        let I := (Finset.univ.filter (fun p : Fin K ↦ 0 < G p q)) ×ˢ
          (Finset.univ : Finset (Fin (K * K) → Fin η))
        have hpair : (∑ p ∈ Finset.univ.filter (fun p : Fin K ↦ 0 < G p q),
            ∑ α : Fin (K * K) → Fin η, U p α * bS p α) =
            ∑ pα ∈ I, U pα.1 pα.2 * bS pα.1 pα.2 :=
          (Finset.sum_product (Finset.univ.filter (fun p : Fin K ↦ 0 < G p q))
            Finset.univ (fun pα ↦ U pα.1 pα.2 * bS pα.1 pα.2)).symm
        rw [hpair]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1 : ℝ))
          (fun pα ↦ ‖U pα.1 pα.2 * bS pα.1 pα.2‖)
        simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
        have hcard : (I.card : ℝ) ≤ (K : ℝ) * ((η ^ (K * K) : ℕ) : ℝ) := by
          exact_mod_cast (by
            rw [Finset.card_product]
            exact Nat.mul_le_mul ((Finset.card_filter_le _ _).trans (by simp)) (by simp) :
            I.card ≤ K * η ^ (K * K))
        have hbS_sq : ∀ pα : Fin K × (Fin (K * K) → Fin η),
            ‖bS pα.1 pα.2‖ ^ 2 ≤ 2 * Δ ^ 2 * (L : ℝ) ^ 2 := fun pα ↦ by
          dsimp [bS]; split_ifs
          · exact norm_sq_qamSymbol_le L hΔ.le _
          · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]; positivity
        rw [goodFadingSet_def] at hgood
        have hU_le : ∑ pα ∈ I, ‖U pα.1 pα.2‖ ^ 2 ≤ B_U := by
          rw [Finset.sum_product]; exact hBU H₀ hgood.1 q t₀
        have hterm_sum : ∑ pα ∈ I, ‖U pα.1 pα.2 * bS pα.1 pα.2‖ ^ 2 ≤
            B_U * (2 * Δ ^ 2 * (L : ℝ) ^ 2) := by
          calc ∑ pα ∈ I, ‖U pα.1 pα.2 * bS pα.1 pα.2‖ ^ 2
              ≤ ∑ pα ∈ I, ‖U pα.1 pα.2‖ ^ 2 * (2 * Δ ^ 2 * (L : ℝ) ^ 2) := by
                refine Finset.sum_le_sum fun pα _ ↦ ?_
                rw [norm_mul, mul_pow]
                exact mul_le_mul_of_nonneg_left (hbS_sq pα) (sq_nonneg _)
            _ = (∑ pα ∈ I, ‖U pα.1 pα.2‖ ^ 2) * (2 * Δ ^ 2 * (L : ℝ) ^ 2) := by rw [Finset.sum_mul]
            _ ≤ B_U * (2 * Δ ^ 2 * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hU_le (by positivity)
        calc ‖∑ pα ∈ I, U pα.1 pα.2 * bS pα.1 pα.2‖ ^ 2
            ≤ (∑ pα ∈ I, ‖U pα.1 pα.2 * bS pα.1 pα.2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ (I.card : ℝ) * ∑ pα ∈ I, ‖U pα.1 pα.2 * bS pα.1 pα.2‖ ^ 2 := hcs
          _ ≤ (K : ℝ) * ((η ^ (K * K) : ℕ) : ℝ) * (B_U * (2 * Δ ^ 2 * (L : ℝ) ^ 2)) :=
              mul_le_mul hcard hterm_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          _ = 2 * B_U * (K : ℝ) * ((η ^ (K * K) : ℕ) : ℝ) * Δ ^ 2 * (L : ℝ) ^ 2 := by ring
          _ ≤ P := hP_pow
      · rw [ite_eq_right hgood]; simp [hP_nn]
    · simp [ht, hP_nn]
  rw [satisfiesNetworkBlockPower_def]; intro q
  let μ_aH := (uniformMsgMeasure K mc).prod (blockFadingMeasure K T μ_re)
  refine ⟨fun t ↦ Integrable.of_bound ((continuous_norm.pow 2).measurable.comp
      ((measurable_pi_apply t).comp (measurable_codeTxSignal C q))).aestronglyMeasurable P
      (Eventually.of_forall fun aH ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt aH.1 aH.2 q t),
    ?_⟩
  have hT_pos_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  calc (1 / (T : ℝ)) * ∑ t : Fin T, ∫ aH, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 ∂μ_aH
      ≤ (1 / (T : ℝ)) * ∑ _t : Fin T, P := by
        gcongr with t
        calc ∫ aH, ‖codeTxSignal C aH.1 aH.2 q t‖ ^ 2 ∂μ_aH
            ≤ ∫ _aH, P ∂μ_aH := integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (integrable_const P) (Eventually.of_forall fun aH ↦ hpt aH.1 aH.2 q t)
          _ = P := by simp [μ_aH]
    _ = (1 / (T : ℝ)) * ((T : ℝ) * P) := by simp
    _ = P := by field_simp

private lemma iaBlockObs_eq_iaBlockDemod {K T₀ T n η L Ms : ℕ}
    {M N G : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ}
    (hM : IsZeroOneMatrix M) (hN : IsZeroOneMatrix N) (hMN : MatrixSub M N)
    (hG : IsValidPrecodingMatrix M G) (hT₀_pos : 0 < T₀) (hT : n * T₀ ≤ T) (hL : 0 < L)
    (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ) (hmc_pos : ∀ p q, 1 ≤ mc p q)
    (splitMsg : ∀ p q : Fin K, 0 < G p q → Fin (mc p q) → ((Fin (K * K) → Fin η) → Fin Ms))
    (joinMsg : ∀ p q : Fin K, 0 < G p q → ((Fin (K * K) → Fin η) → Fin Ms) → Fin (mc p q))
    (enc_s : ∀ p : Fin K, SignalColIndex G p (K * K) η → Fin Ms → Fin n → Fin (L * L))
    (dec_s : ∀ p : Fin K, SignalColIndex G p (K * K) η → (Fin n → Option (Fin (L * L))) → Fin Ms)
    (a : MsgTuple K mc) (H : Fin T → Fin K → Fin K → ℂ) (Z : Fin T → Fin K → ℂ)
    {p q : Fin K} (hpq : 0 < G p q) (α : Fin (K * K) → Fin η) (b : Fin n) :
    let C := iaBlockCode hM hG hT₀_pos hT hL N ξ H_max R_zf Δ hmc_pos splitMsg joinMsg enc_s dec_s
    let s : SignalColIndex G p (K * K) η := ⟨⟨q, hpq⟩, α⟩
    iaBlockObs hL N G ξ H_max R_zf Δ hT p s H (codeRxOutput N C a H Z p) b =
      iaBlockDemod hL N G ξ H_max R_zf Δ p s (blockFadingSlice hT H b) (blockNoiseSlice hT Z b)
        (enc_s p s (splitMsg p q hpq (a p q) α) b) := by
  classical
  intro C s
  let H₀ := blockFadingSlice hT H b; let Z₀ := blockNoiseSlice hT Z b
  by_cases hgood : H₀ ∈ goodFadingSet N G ξ H_max R_zf (η := η)
  · simp only [iaBlockObs, iaBlockDemod_def, H₀, ite_eq_left hgood]
    let bFull : Fin K → Fin K → (Fin (K * K) → Fin η) → ℂ := fun p' q' α' ↦
      if hpq' : 0 < G p' q' then qamSymbol L Δ ((qamGridEquiv L).symm
        (enc_s p' ⟨⟨q', hpq'⟩, α'⟩ (splitMsg p' q' hpq' (a p' q') α') b)) else 0
    have htx_eq : ∀ (q' : Fin K) (t₀ : Fin T₀), codeTxSignal C a H q' (blockSliceIndex hT b t₀) =
        iaTransmitVec N G (canonicalConflictEmbedding N G)
          (iaVarOfFadingSeed H₀ ξ) bFull q' t₀ := by
      intro q' t₀; let t := blockSliceIndex hT b t₀
      have ht_lt : (blockSliceIndex hT b t₀).1 < n * T₀ := by
        change b.1 * T₀ + t₀.1 < n * T₀; have hb1 : b.1 + 1 ≤ n := b.2; nlinarith [t₀.2]
      have hb_eq : (⟨t.1 / T₀, Nat.div_lt_of_lt_mul (mul_comm n T₀ ▸ ht_lt)⟩ : Fin n) = b := by
        ext; change (b.1 * T₀ + t₀.1) / T₀ = b.1
        rw [mul_comm b.1 T₀, Nat.mul_add_div hT₀_pos, Nat.div_eq_of_lt t₀.2, add_zero]
      have ht₀_eq : (⟨t.1 % T₀, Nat.mod_lt t.1 hT₀_pos⟩ : Fin T₀) = t₀ := by
        ext; change (b.1 * T₀ + t₀.1) % T₀ = t₀.1
        rw [mul_comm b.1 T₀, Nat.mul_add_mod, Nat.mod_eq_of_lt t₀.2]
      rw [codeTxSignal_def]; dsimp [C, iaBlockCode]; rw [dite_eq_left ht_lt]
      change (if blockFadingSlice hT H ⟨t.1 / T₀, _⟩ ∈ goodFadingSet N G ξ H_max R_zf (η := η)
          then iaTransmitVec N G (canonicalConflictEmbedding N G)
            (iaVarOfFadingSeed (blockFadingSlice hT H ⟨t.1 / T₀, _⟩) ξ) _ q' ⟨t.1 % T₀, _⟩
          else 0) = _
      rw [hb_eq, ht₀_eq, ite_eq_left hgood]
      simp only [H₀, iaTransmitVec_def, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun α' _ ↦ ?_; simp [bFull]
    have hrx_eq : (fun t₀ : Fin T₀ ↦ codeRxOutput N C a H Z p (blockSliceIndex hT b t₀)) =
        channelOutput N (fun r q' t₀ ↦ H₀ t₀ r q')
          (iaTransmitVec N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H₀ ξ) bFull)
          (fun r t₀ ↦ Z₀ t₀ r) p := by
      ext t₀; rw [codeRxOutput_def, codeRxSignal_def, channelOutput_def]
      congr 1; refine Finset.sum_congr rfl fun q' _ ↦ ?_; rw [htx_eq q' t₀]; rfl
    rw [goodFadingSet_def] at hgood
    rw [hrx_eq, moorePenroseZFFilter_decouple hN hMN hG (hgood.2.1 p) s bFull (fun r t₀ ↦ Z₀ t₀ r)]
    simp only [bFull, s, hpq, ↓reduceDIte]; rfl
  · simp only [iaBlockObs, iaBlockDemod_def, H₀, ite_eq_right hgood]

private lemma networkErrorProb_iaBlockCode_le {K T₀ T n η L Ms : ℕ}
    {M N G : Matrix (Fin K) (Fin K) ℕ} {mc : Fin K → Fin K → ℕ} [∀ p q, NeZero (mc p q)]
    (hM : IsZeroOneMatrix M) (hN : IsZeroOneMatrix N) (hMN : MatrixSub M N)
    (hG : IsValidPrecodingMatrix M G) (hT₀_pos : 0 < T₀) (hT : n * T₀ ≤ T) (hL : 0 < L)
    (ξ : IASeed K T₀ (maxSymbol G)) (H_max R_zf Δ : ℝ) (hmc_pos : ∀ p q, 1 ≤ mc p q)
    (hG_zero_card : ∀ p q, ¬ (0 < G p q) → mc p q = 1)
    (splitMsg : ∀ p q : Fin K, 0 < G p q → Fin (mc p q) → ((Fin (K * K) → Fin η) → Fin Ms))
    (joinMsg : ∀ p q : Fin K, 0 < G p q → ((Fin (K * K) → Fin η) → Fin Ms) → Fin (mc p q))
    (hjoin_left : ∀ p q hpq a, joinMsg p q hpq (splitMsg p q hpq a) = a)
    (enc_s : ∀ p : Fin K, SignalColIndex G p (K * K) η → Fin Ms → Fin n → Fin (L * L))
    (dec_s : ∀ p : Fin K, SignalColIndex G p (K * K) η → (Fin n → Option (Fin (L * L))) → Fin Ms)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] {errBound : ℝ} (herr_nn : 0 ≤ errBound)
    (hdec_s_err : ∀ (p : Fin K) (s : SignalColIndex G p (K * K) η) (m : Fin Ms),
      ∑ y ∈ Finset.univ.filter (fun y : Fin n → Option (Fin (L * L)) ↦ dec_s p s y ≠ m),
        (∏ b : Fin n, iaBlockChannelProb hL N G ξ H_max R_zf Δ μ_re p s (enc_s p s m b) (y b)) ≤
          errBound) :
    networkErrorProb M N μ_re
      (iaBlockCode hM hG hT₀_pos hT hL N ξ H_max R_zf Δ hmc_pos splitMsg joinMsg enc_s dec_s) ≤
        ((K * K * η ^ (K * K) : ℕ) : ℝ) * errBound := by
  classical
  let C := iaBlockCode hM hG hT₀_pos hT hL N ξ H_max R_zf Δ hmc_pos splitMsg joinMsg enc_s dec_s
  let P_joint := jointChannelMeasure K T mc μ_re
  let P_fz := (blockFadingMeasure K T μ_re).prod (blockNoiseMeasure K T)
  let P_fz₀ := (blockFadingMeasure K T₀ μ_re).prod (blockNoiseMeasure K T₀)
  let Q_pi : Measure (Fin n → (Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ)) :=
    Measure.pi fun _ : Fin n ↦ P_fz₀
  let E_idx : Fin K × Fin K × (Fin (K * K) → Fin η) → Set (ChannelSample K T mc) := fun pqα ↦
    {ω : ChannelSample K T mc | if hpq : 0 < G pqα.1 pqα.2.1 then
      let s : SignalColIndex G pqα.1 (K * K) η := ⟨⟨pqα.2.1, hpq⟩, pqα.2.2⟩
      dec_s pqα.1 s (iaBlockObs hL N G ξ H_max R_zf Δ hT pqα.1 s ω.2.1
        (codeRxOutput N C ω.1 ω.2.1 ω.2.2 pqα.1)) ≠
        splitMsg pqα.1 pqα.2.1 hpq (ω.1 pqα.1 pqα.2.1) pqα.2.2 else False}
  have hsub : {ω : ChannelSample K T mc | networkErrorEvent M N C ω} ⊆
      ⋃ pqα ∈ (Finset.univ : Finset (Fin K × Fin K × (Fin (K * K) → Fin η))), E_idx pqα := by
    intro ω hω; change networkErrorEvent M N C ω at hω; rw [networkErrorEvent_def] at hω
    rcases hω with ⟨p, q, _, hne⟩
    have hpq : 0 < G p q := by
      by_contra hnot; apply hne
      have h1 : mc p q = 1 := hG_zero_card p q hnot
      dsimp [C, iaBlockCode]; simp only [hnot, ↓reduceDIte]
      exact Fin.ext (by have hlt : (ω.1 p q).1 < mc p q := (ω.1 p q).2; omega)
    have hsplit_ne : (fun α ↦ dec_s p ⟨⟨q, hpq⟩, α⟩ (iaBlockObs hL N G ξ H_max R_zf Δ hT p
        ⟨⟨q, hpq⟩, α⟩ ω.2.1 (codeRxOutput N C ω.1 ω.2.1 ω.2.2 p))) ≠
          splitMsg p q hpq (ω.1 p q) := by
      intro heq; apply hne
      change (if hpq' : 0 < G p q then joinMsg p q hpq' fun α ↦ dec_s p ⟨⟨q, hpq'⟩, α⟩
        (iaBlockObs hL N G ξ H_max R_zf Δ hT p ⟨⟨q, hpq'⟩, α⟩ ω.2.1
          (codeRxOutput N C ω.1 ω.2.1 ω.2.2 p)) else ⟨0, hmc_pos p q⟩) = ω.1 p q
      rw [dite_eq_left hpq, heq, hjoin_left]
    have hex : ∃ α, dec_s p ⟨⟨q, hpq⟩, α⟩ (iaBlockObs hL N G ξ H_max R_zf Δ hT p ⟨⟨q, hpq⟩, α⟩
        ω.2.1 (codeRxOutput N C ω.1 ω.2.1 ω.2.2 p)) ≠ splitMsg p q hpq (ω.1 p q) α := by
      by_contra! hall; exact hsplit_ne (funext hall)
    rcases hex with ⟨α, hα⟩
    exact Set.mem_biUnion (Finset.mem_univ (p, q, α)) (by simp [E_idx, hpq, hα])
  have hE_bound : ∀ pqα : Fin K × Fin K × (Fin (K * K) →
    Fin η), P_joint.real (E_idx pqα) ≤ errBound := by
    rintro ⟨p, q, α⟩
    by_cases hpq : 0 < G p q
    · let s : SignalColIndex G p (K * K) η := ⟨⟨q, hpq⟩, α⟩
      have hE_meas : MeasurableSet (E_idx (p, q, α)) := by
        have hobs : Measurable (fun ω : ChannelSample K T mc ↦
            iaBlockObs hL N G ξ H_max R_zf Δ hT p s ω.2.1 (codeRxOutput N C ω.1 ω.2.1 ω.2.2 p)) :=
          measurable_pi_iff.mpr fun b ↦ (measurable_iaBlockObs hL N G ξ H_max R_zf Δ hT p s b).comp
            ((measurable_fst.comp measurable_snd).prodMk (measurable_pi_iff.mpr fun t ↦ by
              simp_rw [codeRxOutput_def]
              exact ((measurable_pi_apply t).comp ((measurable_codeRxSignal N C p).comp
                (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).add
                ((measurable_pi_apply p).comp
                  ((measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)))))
        have hLHS := (measurable_of_pi_option (dec_s p s)).comp hobs
        have hRHS : Measurable (fun ω : ChannelSample K T mc ↦ splitMsg p q hpq (ω.1 p q) α) :=
          (measurable_of_countable (fun a : MsgTuple K mc ↦ splitMsg p q hpq (a p q) α)).comp
            measurable_fst
        have hset : E_idx (p, q, α) = {ω : ChannelSample K T mc | dec_s p s (iaBlockObs hL N G ξ
            H_max R_zf Δ hT p s ω.2.1 (codeRxOutput N C ω.1 ω.2.1 ω.2.2 p)) ≠
            splitMsg p q hpq (ω.1 p q) α} := by ext ω; simp [E_idx, hpq, s]
        exact hset ▸ (measurableSet_eq_fun hLHS hRHS).compl
      have hslice_bound : ∀ a : MsgTuple K mc,
          P_fz (Prod.mk a ⁻¹' E_idx (p, q, α)) ≤ ENNReal.ofReal errBound := fun a ↦ by
        let m : Fin Ms := splitMsg p q hpq (a p q) α
        let F_err : Finset (Fin n → Option (Fin (L * L))) :=
          Finset.univ.filter (fun y ↦ dec_s p s y ≠ m)
        let E_pi : Set (Fin n → (Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ)) :=
          {hz' | dec_s p s (fun b ↦ iaBlockDemod hL N G ξ H_max R_zf Δ p s (hz' b).1 (hz' b).2
            (enc_s p s m b)) ≠ m}
        have hpre_eq : Prod.mk a ⁻¹' E_idx (p, q, α) = blockSampleSlice hT ⁻¹' E_pi := by
          ext ⟨H, Z⟩
          have hobs_eq : iaBlockObs hL N G ξ H_max R_zf Δ hT p s H (codeRxOutput N C a H Z p) =
              fun b ↦ iaBlockDemod hL N G ξ H_max R_zf Δ p s (blockFadingSlice hT H b)
                (blockNoiseSlice hT Z b) (enc_s p s m b) :=
            funext fun b ↦ iaBlockObs_eq_iaBlockDemod hM hN hMN hG hT₀_pos hT hL ξ H_max R_zf Δ
              hmc_pos splitMsg joinMsg enc_s dec_s a H Z hpq α b
          simp only [Set.mem_preimage, Set.mem_ofPred, E_idx, dite_eq_left hpq, E_pi,
            blockSampleSlice_def, m]
          change dec_s p s (iaBlockObs hL N G ξ H_max R_zf Δ hT p s H (codeRxOutput N C a H Z p)) ≠
            m ↔
            dec_s p s (fun b ↦ iaBlockDemod hL N G ξ H_max R_zf Δ p s (blockFadingSlice hT H b)
              (blockNoiseSlice hT Z b) (enc_s p s m b)) ≠ m
          rw [hobs_eq]
        let cyl : (Fin n → Option (Fin (L * L))) →
            Set (Fin n → (Fin T₀ → Fin K → Fin K → ℂ) × (Fin T₀ → Fin K → ℂ)) :=
          fun y ↦ Set.univ.pi fun b ↦
            {hz₀ | iaBlockDemod hL N G ξ H_max R_zf Δ p s hz₀.1 hz₀.2 (enc_s p s m b) = y b}
        have hE_pi_part : E_pi = ⋃ y ∈ F_err, cyl y := by
          ext hz'; simp only [E_pi, Set.mem_ofPred, Set.mem_iUnion, cyl, Set.mem_univ_pi]
          constructor
          · intro h; exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, fun _ ↦ rfl⟩
          · rintro ⟨y, hy, heq⟩; rw [Finset.mem_filter] at hy
            exact (show (fun b ↦ iaBlockDemod hL N G ξ H_max R_zf Δ p s
              (hz' b).1 (hz' b).2 (enc_s p s m b)) = y from funext heq) ▸ hy.2
        have hdisj_pi : (F_err : Set (Fin n → Option (Fin (L * L)))).PairwiseDisjoint cyl :=
          fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
            hne (funext fun b ↦ (h1 b (Set.mem_univ b)).symm.trans (h2 b (Set.mem_univ b)))
        have hmeas_cyl : ∀ y ∈ F_err, MeasurableSet (cyl y) :=
          fun y _ ↦ MeasurableSet.univ_pi fun b ↦
          (measurable_iaBlockDemod hL N G ξ H_max R_zf Δ p s (enc_s p s m b))
            (measurableSet_option_singleton (y b))
        have hQ_eq : Q_pi.real E_pi = ∑ y ∈ F_err, ∏ b : Fin n,
            iaBlockChannelProb hL N G ξ H_max R_zf Δ μ_re p s (enc_s p s m b) (y b) := by
          rw [hE_pi_part, measureReal_biUnion_finset (μ := Q_pi) hdisj_pi hmeas_cyl]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Measure.real, show Q_pi (cyl y) = ∏ b : Fin n, P_fz₀ {hz₀ | iaBlockDemod hL N G ξ
            H_max R_zf Δ p s hz₀.1 hz₀.2 (enc_s p s m b) = y b} from Measure.pi_pi _ _,
            ENNReal.toReal_prod]; rfl
        have hE_pi_meas := hE_pi_part ▸ Finset.measurableSet_biUnion F_err hmeas_cyl
        have hPfz_real : P_fz.real (Prod.mk a ⁻¹' E_idx (p, q, α)) = Q_pi.real E_pi := by
          rw [hpre_eq, Measure.real, Measure.real,
            (measurePreserving_blockSampleSlice (K := K) hT μ_re).measure_preimage
              hE_pi_meas.nullMeasurableSet]
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hPfz_real ▸ hQ_eq ▸ hdec_s_err p s m)
      have hP_le : P_joint (E_idx (p, q, α)) ≤ ENNReal.ofReal errBound := by
        rw [show P_joint = (uniformMsgMeasure K mc).prod P_fz from
            jointChannelMeasure_def K T mc μ_re, Measure.prod_apply hE_meas]
        calc ∫⁻ a, P_fz (Prod.mk a ⁻¹' E_idx (p, q, α)) ∂(uniformMsgMeasure K mc)
            ≤ ∫⁻ _a, ENNReal.ofReal errBound ∂(uniformMsgMeasure K mc) :=
              lintegral_mono hslice_bound
          _ = ENNReal.ofReal errBound := by rw [lintegral_const, measure_univ, mul_one]
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_le
      rwa [ENNReal.toReal_ofReal herr_nn] at hreal
    · have hempty : E_idx (p, q, α) = ∅ := by ext ω; simp [E_idx, hpq]
      rw [hempty, measureReal_empty]; exact herr_nn
  have htot_enn : P_joint {ω : ChannelSample K T mc | networkErrorEvent M N C ω} ≤
      ∑ pqα : Fin K × Fin K × (Fin (K * K) → Fin η), P_joint (E_idx pqα) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have htot_real : P_joint.real {ω : ChannelSample K T mc | networkErrorEvent M N C ω} ≤
      ∑ pqα : Fin K × Fin K × (Fin (K * K) → Fin η), P_joint.real (E_idx pqα) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun i _ ↦ measure_ne_top P_joint (E_idx i)) htot_enn
    rwa [ENNReal.toReal_sum fun i _ ↦ measure_ne_top P_joint _] at h1
  have hcard : (Finset.univ : Finset (Fin K × Fin K × (Fin (K * K) → Fin η))).card =
      K * K * η ^ (K * K) := by simp [Fintype.card_prod, mul_assoc]
  rw [networkErrorProb_def]
  calc P_joint.real {ω : ChannelSample K T mc | networkErrorEvent M N C ω}
      ≤ ∑ pqα : Fin K × Fin K × (Fin (K * K) → Fin η), P_joint.real (E_idx pqα) := htot_real
    _ ≤ ∑ _pqα : Fin K × Fin K × (Fin (K * K) → Fin η), errBound :=
        Finset.sum_le_sum fun pqα _ ↦ hE_bound pqα
    _ = ((K * K * η ^ (K * K) : ℕ) : ℝ) * errBound := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]

/-- Main operational achievability theorem for Section VI linear interference alignment with
bounded deterministic IA seed, Moore–Penrose zero-forcing, good-fading truncation, square QAM
modulation, and expurgated random coding: the uniform per-stream rate matrix supported on
`{(p, q) | 0 < G p q}` belongs to `capacityRegion M N μ_re P`. -/
theorem iaRateMatrix_mem_capacityRegion {K T₀ η L n₀ : ℕ} {M N G : Matrix (Fin K) (Fin K) ℕ}
    (hM : IsZeroOneMatrix M) (hN : IsZeroOneMatrix N) (hMN : MatrixSub M N)
    (hG : IsValidPrecodingMatrix M G) (hGpos : 0 < matrixL0Norm G) (hη : 1 ≤ η)
    (hT₀ : ∀ p : Fin K, rowL0Norm G p * η ^ (K * K) + gCount N G p * (η + 1) ^ (K * K) ≤ T₀)
    (ξ : IASeed K T₀ (maxSymbol G)) {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re]
    {H_max R_zf δ Δ B_U P R_link : ℝ} (hδ : 0 < δ) (hR_zf : 1 ≤ R_zf)
    (hgood : 1 - δ ≤ (blockFadingMeasure K T₀ μ_re).real (goodFadingSet N G ξ H_max R_zf (η := η)))
    (hΔ : 0 < Δ) (hq2 : 2 * (δ + 4 * R_zf / Δ ^ 2) ≤ 1) (hL2 : 2 ≤ L)
    (hBU : ∀ H : Fin T₀ → Fin K → Fin K → ℂ, (∀ t p q, ‖H t p q‖ ^ 2 ≤ 2 * H_max ^ 2) →
      ∀ (q : Fin K) (t : Fin T₀),
        (∑ p ∈ Finset.univ.filter (fun p : Fin K ↦ 0 < G p q), ∑ α : Fin (K * K) → Fin η,
          ‖matrixU N G (canonicalConflictEmbedding N G) (iaVarOfFadingSeed H ξ)
            ⟨G p q, entry_lt_maxSymbol G p q⟩ t α‖ ^ 2) ≤ B_U)
    (hP_pow : 2 * B_U * (K : ℝ) * ((η ^ (K * K) : ℕ) : ℝ) * Δ ^ 2 * (L : ℝ) ^ 2 ≤ P)
    (hR_link_nn : 0 ≤ R_link) (M_stream : ℕ → ℕ) (hn₀ : 1 ≤ n₀)
    (hM_stream_pos : ∀ n, n₀ ≤ n → 1 ≤ M_stream n)
    (hM_card_le : ∀ T, n₀ * T₀ ≤ T → ∀ p q, 0 < G p q →
      msgCard M (Matrix.of fun p q ↦ if 0 < G p q then R_link else 0) T p q ≤
        (M_stream (T / T₀)) ^ (η ^ (K * K)))
    (hErr_tendsto : Tendsto (fun n : ℕ ↦ (M_stream n : ℝ) * (2 : ℝ) ^ n *
        ((L * L : ℕ) : ℝ) ^ (-(1 - 2 * (δ + 4 * R_zf / Δ ^ 2)) * (n : ℝ))) atTop (nhds 0)) :
    (Matrix.of fun p q ↦ if 0 < G p q then R_link else 0) ∈ capacityRegion M N μ_re P := by
  let R : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun p q ↦ if 0 < G p q then R_link else 0
  have hT₀_pos : 0 < T₀ := by
    rw [matrixL0Norm_eq_sum_rowL0Norm,
      Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at hGpos
    rcases hGpos with ⟨p, _, hp_pos⟩
    exact lt_of_lt_of_le Nat.zero_lt_one
      ((le_add_right (Nat.mul_pos hp_pos (Nat.one_le_pow (K * K) η hη))).trans (hT₀ p))
  have hK_pos : 0 < K := by
    rw [matrixL0Norm_def, Finset.card_pos] at hGpos
    rcases hGpos with ⟨⟨p, _⟩, _⟩; exact Fin.pos p
  have hB_U_nn : 0 ≤ B_U := by
    have hle := hBU 0 (fun _ _ _ ↦ by
      simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity) ⟨0, hK_pos⟩ ⟨0, hT₀_pos⟩
    exact le_trans (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hle
  have hP_nn : 0 ≤ P := le_trans (by positivity) hP_pow
  rw [mem_capacityRegion_iff]
  refine ⟨fun p q ↦ by dsimp [R]; split_ifs <;> [exact hR_link_nn; exact le_rfl],
    fun p q hM0 ↦ by have hG0 : G p q = 0 := hG.1 p q hM0; simp [hG0], ?_⟩
  let q_err : ℝ := δ + 4 * R_zf / Δ ^ 2
  have hq_pos : 0 < q_err := by dsimp [q_err]; positivity
  have hL_pos : 0 < L := by omega
  have hQ2 : 2 ≤ L * L := by nlinarith
  let errBound : ℕ → ℝ := fun n ↦ 2 / (q_err ^ 2 * (n : ℝ)) +
    4 * (M_stream n : ℝ) * (2 : ℝ) ^ n * ((L * L : ℕ) : ℝ) ^ (-(1 - 2 * q_err) * (n : ℝ))
  let buildCode : ∀ T : ℕ, Σ' C : NetworkBlockCode K T M (msgCard M R T),
      (1 ≤ T → satisfiesNetworkBlockPower μ_re P C) ∧
      (n₀ * T₀ ≤ T → networkErrorProb M N μ_re C ≤
        ((K * K * η ^ (K * K) : ℕ) : ℝ) * errBound (T / T₀)) := fun T ↦ by
    by_cases hT_ge : n₀ * T₀ ≤ T
    · let n : ℕ := T / T₀
      have hn_ge : n₀ ≤ n := (Nat.le_div_iff_mul_le hT₀_pos).mpr hT_ge
      have hn : 1 ≤ n := le_trans hn₀ hn_ge
      have hT_slice : n * T₀ ≤ T := Nat.div_mul_le_self T T₀
      let Ms : ℕ := M_stream n
      have hMs : 1 ≤ Ms := hM_stream_pos n hn_ge
      let StreamTuple := (Fin (K * K) → Fin η) → Fin Ms
      let streamEquiv : StreamTuple ≃ Fin (Ms ^ (η ^ (K * K))) :=
        (Fintype.equivFin StreamTuple).trans (Fin.castOrderIso (by simp [StreamTuple])).toEquiv
      let splitMsg : ∀ p q : Fin K, 0 < G p q → Fin (msgCard M R T p q) → StreamTuple :=
        fun p q hpq a ↦ streamEquiv.symm (Fin.castLE (hM_card_le T hT_ge p q hpq) a)
      let joinMsg : ∀ p q : Fin K, 0 < G p q → StreamTuple → Fin (msgCard M R T p q) :=
        fun p q _ sTuple ↦
          if h : (streamEquiv sTuple).1 < msgCard M R T p q then ⟨(streamEquiv sTuple).1, h⟩
          else ⟨0, one_le_msgCard M R T p q⟩
      have hjoin_left : ∀ p q hpq a, joinMsg p q hpq (splitMsg p q hpq a) = a := fun p q hpq a ↦ by
        dsimp [joinMsg, splitMsg]; rw [streamEquiv.apply_symm_apply]
        simp only [Fin.val_castLE, a.2, ↓reduceDIte, Fin.eta]
      have hG_zero_card : ∀ p q, ¬ (0 < G p q) → msgCard M R T p q = 1 := fun p q hnot ↦ by
        have hR0 : R p q = 0 := by simp [R, hnot]
        rw [msgCard_def, hR0]; split_ifs <;> simp
      have hsingle : ∀ (p : Fin K) (s : SignalColIndex G p (K * K) η),
          ∃ (enc : Fin Ms → Fin n → Fin (L * L)) (dec : (Fin n → Option (Fin (L * L))) → Fin Ms),
            ∀ m : Fin Ms, ∑ y ∈ Finset.univ.filter (fun y ↦ dec y ≠ m),
              (∏ b : Fin n, iaBlockChannelProb hL_pos N G ξ H_max R_zf Δ μ_re p s
                (enc m b) (y b)) ≤ errBound n := fun p s ↦
        exists_maxErr_code_of_singleLetter_err hQ2 hn hMs
          (iaBlockChannelProb hL_pos N G ξ H_max R_zf Δ μ_re p s)
          (iaBlockChannelProb_nonneg hL_pos N G ξ H_max R_zf Δ μ_re p s)
          (sum_iaBlockChannelProb_eq_one hL_pos N G ξ H_max R_zf Δ p s)
          hq_pos hq2 (sum_iaBlockChannelProb_ne_le hL_pos N G ξ hΔ (by linarith) hgood p s)
      let enc_s : ∀ p s, Fin Ms → Fin n → Fin (L * L) := fun p s ↦ Classical.choose (hsingle p s)
      let dec_s : ∀ p s, (Fin n → Option (Fin (L * L))) → Fin Ms :=
        fun p s ↦ Classical.choose (Classical.choose_spec (hsingle p s))
      have hdec_s_err := fun p s ↦ Classical.choose_spec (Classical.choose_spec (hsingle p s))
      refine ⟨iaBlockCode hM hG hT₀_pos hT_slice hL_pos N ξ H_max R_zf Δ
          (one_le_msgCard M R T) splitMsg joinMsg enc_s dec_s,
        fun hT1 ↦ satisfiesNetworkBlockPower_iaBlockCode hM hG hT₀_pos hT_slice hT1 hL_pos N ξ hΔ
          hBU hP_pow (one_le_msgCard M R T) splitMsg joinMsg enc_s dec_s hP_nn,
        fun _ ↦ networkErrorProb_iaBlockCode_le hM hN hMN hG hT₀_pos hT_slice hL_pos ξ H_max R_zf Δ
          (one_le_msgCard M R T) hG_zero_card splitMsg joinMsg hjoin_left enc_s dec_s
          (by positivity) hdec_s_err⟩
    · let C0 : NetworkBlockCode K T M (msgCard M R T) :=
        { enc := fun _ _ _ ↦ 0, enc_measurable := fun _ _ ↦ measurable_const,
          dec := fun p q _ _ ↦ ⟨0, one_le_msgCard M R T p q⟩,
          dec_measurable := fun _ _ ↦ measurable_const }
      refine ⟨C0, fun _ ↦ ?_, fun h_abs ↦ absurd h_abs hT_ge⟩
      rw [satisfiesNetworkBlockPower_def]; intro q
      refine ⟨fun _ ↦ ?_, ?_⟩
      · simp only [codeTxSignal_def]; dsimp [C0]; exact integrable_const _
      · have h0 : ∀ t : Fin T, ∫ aH, ‖codeTxSignal C0 aH.1 aH.2 q t‖ ^ 2
            ∂((uniformMsgMeasure K (msgCard M R T)).prod (blockFadingMeasure K T μ_re)) = 0 :=
          fun t ↦ by simp [codeTxSignal_def, C0]
        simp only [h0, Finset.sum_const, nsmul_eq_mul, mul_zero]; exact hP_nn
  refine ⟨fun T ↦ (buildCode T).1, fun T hT1 ↦ (buildCode T).2.1 hT1, ?_⟩
  have herr_tendsto_n : Tendsto errBound atTop (nhds 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ 2 / (q_err ^ 2 * (n : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop (sq_pos_of_pos hq_pos) tendsto_natCast_atTop_atTop)
    have ht2 : Tendsto (fun n : ℕ ↦ 4 * ((M_stream n : ℝ) * (2 : ℝ) ^ n *
        ((L * L : ℕ) : ℝ) ^ (-(1 - 2 * q_err) * (n : ℝ)))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul hErr_tendsto
    simpa [errBound, mul_assoc] using ht1.add ht2
  have hupper : Tendsto (fun T : ℕ ↦ ((K * K * η ^ (K * K) : ℕ) : ℝ) * errBound (T / T₀))
      atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := ((K * K * η ^ (K * K) : ℕ) : ℝ))).mul
      (herr_tendsto_n.comp (Nat.tendsto_div_const_atTop hT₀_pos.ne'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun T ↦ networkErrorProb_nonneg M N μ_re (buildCode T).1) ?_
  filter_upwards [eventually_ge_atTop (n₀ * T₀)] with T hT_ge
  exact (buildCode T).2.2 hT_ge

end OperationalAchievability

end Papers.arxiv_2402_02189
