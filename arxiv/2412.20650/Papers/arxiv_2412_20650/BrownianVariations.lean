module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.LebesgueLocalization

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Brownian-Increment Spike Variations and Itô Covariance Decomposition

Stochastic and deterministic spike controls on `(a, b]`, their expectations and space-time energies,
and the exact Itô-isometry covariance + `O(√(t₁ - a))` drift remainder decomposition used in
Corollary 3.2 (`lines 509–535`) of Wencan Wang and Huanjun Zhang, *Indefinite linear quadratic
control of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`).

## Main declarations

- `Papers.arxiv_2412_20650.sgnInc`, `Papers.arxiv_2412_20650.spikeIoc`,
  `Papers.arxiv_2412_20650.detSpikeVal`, `Papers.arxiv_2412_20650.detSpikeIoc`.
- `Papers.arxiv_2412_20650.memProgressiveL2_spikeIoc`,
  `Papers.arxiv_2412_20650.memProgressiveL2_detSpikeIoc`,
  `Papers.arxiv_2412_20650.expectedProcess_spikeIoc`,
  `Papers.arxiv_2412_20650.expectedProcess_detSpikeIoc`,
  `Papers.arxiv_2412_20650.expectedTimeEnergy_spikeIoc`,
  `Papers.arxiv_2412_20650.expectedTimeEnergy_detSpikeIoc`.
- `Papers.arxiv_2412_20650.stochastic_spike_decompose`.

## Source correspondence & errata

- `main.tex` (`arXiv:2412.20650v1`): Section 3.1,
  `Corollary 3.2` (`lines 509–535`).
- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

section BrownianSpikes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n m d : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Rademacher sign of the Brownian increment `W a - W 0`, measurable wrt `ℱ a`. -/
@[expose] def sgnInc (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (ω : Ω) : ℝ :=
  if 0 < W a ω - W 0 ω then (1 : ℝ) else (-1 : ℝ)

/-- Definitional expansion of `sgnInc`. -/
theorem sgnInc_def (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (ω : Ω) :
    sgnInc W a ω = if 0 < W a ω - W 0 ω then (1 : ℝ) else (-1 : ℝ) := rfl

/-- `sgnInc W a` is `ℱ a`-strongly measurable. -/
theorem sgnInc_stronglyMeasurable (hW : IsFilteredPreBrownianReal ℱ W P) (a : ℝ≥0) :
    StronglyMeasurable[ℱ a] (sgnInc W a) := by
  have hsub : StronglyMeasurable[ℱ a] (fun ω ↦ W a ω - W 0 ω) :=
    (hW.adapted a).stronglyMeasurable.sub ((hW.adapted 0).stronglyMeasurable.mono (ℱ.mono bot_le))
  have hm : MeasurableSet[ℱ a] {ω | 0 < W a ω - W 0 ω} :=
    hsub.measurable (measurableSet_Ioi (a := (0 : ℝ)))
  exact StronglyMeasurable.ite hm stronglyMeasurable_const stronglyMeasurable_const

/-- Pointwise square of `sgnInc` equals `1`. -/
@[simp] theorem sgnInc_sq_eq_one (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (ω : Ω) :
    sgnInc W a ω ^ 2 = 1 := by
  dsimp only [sgnInc]; split_ifs <;> norm_num

/-- Pointwise norm of `sgnInc` equals `1`. -/
theorem sgnInc_norm_eq_one (W : ℝ≥0 → Ω → ℝ) (a : ℝ≥0) (ω : Ω) :
    ‖sgnInc W a ω‖ = 1 := by
  dsimp only [sgnInc]; split_ifs <;> norm_num

/-- `sgnInc W a` has zero expectation when `0 < a`. -/
theorem integral_sgnInc_eq_zero (hW : IsFilteredPreBrownianReal ℱ W P) {a : ℝ≥0} (ha : 0 < a) :
    ∫ ω, sgnInc W a ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦ W a ω - W 0 ω
  have hX : HasLaw X (gaussianReal 0 a) P := by
    change HasLaw (W a - W 0) (gaussianReal 0 a) P
    simpa only [NNReal.coe_zero, tsub_zero] using
      hW.toIsPreBrownianReal.hasLaw_sub_of_le (zero_le : (0 : ℝ≥0) ≤ a)
  have hneg : HasLaw (-X) (gaussianReal 0 a) P := by
    simpa only [neg_zero] using gaussianReal_neg hX
  let f : ℝ → ℝ := fun x ↦ if 0 < x then (1 : ℝ) else (-1 : ℝ)
  have hf_m : AEStronglyMeasurable f (gaussianReal 0 a) :=
    ((measurable_const.ite (measurableSet_Ioi (a := (0 : ℝ)))
      measurable_const).stronglyMeasurable).aestronglyMeasurable
  have heq : ∫ ω, sgnInc W a ω ∂P = ∫ ω, f (-X ω) ∂P :=
    (hX.integral_comp hf_m).trans (hneg.integral_comp hf_m).symm
  have h0_null : (gaussianReal 0 a) ({0} : Set ℝ) = 0 := by
    rw [gaussianReal_apply_eq_integral 0 ha.ne' {0},
      Measure.restrict_eq_zero.mpr (measure_singleton (0 : ℝ))]
    simp
  have hX0 : P {ω | X ω = 0} = 0 := by
    have hm : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton 0
    have hpre : X ⁻¹' {0} = {ω | X ω = 0} := rfl
    rw [← hpre, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hm, hX.map_eq, h0_null]
  have hsum_zero : (fun ω ↦ sgnInc W a ω + f (-X ω)) =ᵐ[P] 0 := by
    have hae : ∀ᵐ ω ∂P, X ω ≠ 0 := by
      rw [ae_iff]; simpa only [Classical.not_not] using hX0
    refine hae.mono fun ω hne ↦ ?_
    dsimp only [sgnInc, f, X, Pi.neg_apply, Pi.zero_apply]
    split_ifs <;> first | linarith | exact absurd (by linarith : W a ω - W 0 ω = 0) hne
  have hi1 : Integrable (sgnInc W a) P :=
    (integrable_const (1 : ℝ)).mono'
      ((sgnInc_stronglyMeasurable hW a).mono (ℱ.le a)).aestronglyMeasurable
      (.of_forall fun ω ↦ (sgnInc_norm_eq_one W a ω).le)
  have hi2 : Integrable (fun ω ↦ f (-X ω)) P :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_const.ite (measurableSet_Ioi (a := (0 : ℝ)))
        measurable_const).comp_aemeasurable hX.aemeasurable.neg).aestronglyMeasurable
      (.of_forall fun ω ↦ by dsimp only [f]; split_ifs <;> norm_num)
  have hadd : ∫ ω, sgnInc W a ω ∂P + ∫ ω, f (-X ω) ∂P = 0 := by
    rw [← integral_add hi1 hi2, integral_congr_ae hsum_zero]; simp
  linarith

/-- Normalized zero-mean Brownian-increment spike on `(a, b]` along direction `dir`. -/
@[expose] def spikeIoc {E : Type*} [Zero E] [SMul ℝ E] (W : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (dir : E)
    (t : ℝ≥0) (ω : Ω) : E :=
  if a < t ∧ t ≤ b then ((Real.sqrt ((b : ℝ) - a))⁻¹ * sgnInc W a ω) • dir else 0

/-- Definitional expansion of `spikeIoc`. -/
theorem spikeIoc_def {E : Type*} [Zero E] [SMul ℝ E] (W : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (dir : E)
    (t : ℝ≥0) (ω : Ω) :
    spikeIoc W a b dir t ω =
      if a < t ∧ t ≤ b then ((Real.sqrt ((b : ℝ) - a))⁻¹ * sgnInc W a ω) • dir else 0 := rfl

/-- Deterministic normalized `L²`-unit spike profile on `(a, b]` along direction `dir`. -/
@[expose] def detSpikeVal {E : Type*} [Zero E] [SMul ℝ E] (a b : ℝ≥0) (dir : E) (t : ℝ≥0) : E :=
  if a < t ∧ t ≤ b then (Real.sqrt ((b : ℝ) - a))⁻¹ • dir else 0

/-- Definitional expansion of `detSpikeVal`. -/
theorem detSpikeVal_def {E : Type*} [Zero E] [SMul ℝ E] (a b : ℝ≥0) (dir : E) (t : ℝ≥0) :
    detSpikeVal a b dir t =
      if a < t ∧ t ≤ b then (Real.sqrt ((b : ℝ) - a))⁻¹ • dir else 0 := rfl

/-- Deterministic normalized `L²`-unit spike process on `(a, b]` along direction `dir`. -/
@[expose] def detSpikeIoc {E : Type*} [Zero E] [SMul ℝ E] (a b : ℝ≥0) (dir : E)
    (t : ℝ≥0) (_ω : Ω) : E :=
  detSpikeVal a b dir t

/-- `spikeIoc` belongs to `MemProgressiveL2 ℱ P T`. -/
theorem memProgressiveL2_spikeIoc (hW : IsFilteredPreBrownianReal ℱ W P) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T a b : ℝ≥0} (dir : E) :
    MemProgressiveL2 ℱ P T (spikeIoc W a b dir) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hprog : IsProgMeasurableOn ℱ T (spikeIoc W a b dir) := fun t _ ↦ by
    by_cases hat : a < t
    · have hs : StronglyMeasurable[ℱ t] (sgnInc W a) :=
        (sgnInc_stronglyMeasurable hW a).mono (ℱ.mono hat.le)
      have hsc : StronglyMeasurable[Subtype.instMeasurableSpace.prod (ℱ t)]
          (fun p : Iic t × Ω ↦ ((Real.sqrt ((b : ℝ) - a))⁻¹ * sgnInc W a p.2) • dir) :=
        (stronglyMeasurable_const.mul (hs.comp_measurable measurable_snd)).smul
          stronglyMeasurable_const
      have hm : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
          {p : Iic t × Ω | a < p.1.1 ∧ p.1.1 ≤ b} :=
        (measurable_subtype_coe.comp measurable_fst) measurableSet_Ioc
      exact hsc.ite hm stronglyMeasurable_zero
    · have h0 : (fun p : Iic t × Ω ↦ spikeIoc W a b dir p.1.1 p.2) = 0 := by
        funext p; dsimp only [spikeIoc, Pi.zero_apply]
        simp [show ¬ (a < p.1.1 ∧ p.1.1 ≤ b) from fun h ↦ hat (h.1.trans_le p.1.2)]
      rw [h0]; exact stronglyMeasurable_zero
  refine ⟨hprog, MemLp.of_bound hprog.aestronglyMeasurable_prod
    (|(Real.sqrt ((b : ℝ) - a))⁻¹| * ‖dir‖) (.of_forall fun p ↦ ?_)⟩
  change ‖spikeIoc W a b dir p.1 p.2‖ ≤ |(Real.sqrt ((b : ℝ) - a))⁻¹| * ‖dir‖
  dsimp only [spikeIoc]; split_ifs
  · rw [norm_smul, norm_mul, Real.norm_eq_abs, sgnInc_norm_eq_one, mul_one]
  · rw [norm_zero]; positivity

/-- `detSpikeIoc` belongs to `MemProgressiveL2 ℱ P T`. -/
theorem memProgressiveL2_detSpikeIoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℱ : Filtration ℝ≥0 mΩ) [IsFiniteMeasure P] {T a b : ℝ≥0} (dir : E) :
    MemProgressiveL2 ℱ P T (detSpikeIoc (Ω := Ω) a b dir) := by
  have hprog : IsProgMeasurableOn ℱ T (detSpikeIoc (Ω := Ω) a b dir) := fun t _ ↦ by
    have hm : MeasurableSet[Subtype.instMeasurableSpace.prod (ℱ t)]
        {p : Iic t × Ω | a < p.1.1 ∧ p.1.1 ≤ b} :=
      (measurable_subtype_coe.comp measurable_fst) measurableSet_Ioc
    exact stronglyMeasurable_const.ite hm stronglyMeasurable_zero
  refine ⟨hprog, MemLp.of_bound hprog.aestronglyMeasurable_prod
    (|(Real.sqrt ((b : ℝ) - a))⁻¹| * ‖dir‖) (.of_forall fun p ↦ ?_)⟩
  change ‖detSpikeIoc (Ω := Ω) a b dir p.1 p.2‖ ≤ |(Real.sqrt ((b : ℝ) - a))⁻¹| * ‖dir‖
  dsimp only [detSpikeIoc, detSpikeVal]; split_ifs
  · rw [norm_smul, Real.norm_eq_abs]
  · rw [norm_zero]; positivity

/-- `expectedProcess` of `spikeIoc W a b dir` vanishes identically for `0 < a`. -/
theorem expectedProcess_spikeIoc (hW : IsFilteredPreBrownianReal ℱ W P) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ≥0} (ha : 0 < a)
    (dir : E) (t : ℝ≥0) :
    expectedProcess P (spikeIoc W a b dir) t = 0 := by
  rw [expectedProcess_apply]
  by_cases h : a < t ∧ t ≤ b
  · simp only [spikeIoc, h, and_self, ↓reduceIte]
    rw [integral_smul_const, integral_const_mul, integral_sgnInc_eq_zero hW ha, mul_zero,
      zero_smul]
  · simp [spikeIoc, h]

/-- `expectedProcess` of `detSpikeIoc a b dir` recovers `detSpikeVal a b dir`. -/
theorem expectedProcess_detSpikeIoc [IsProbabilityMeasure P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (a b : ℝ≥0) (dir : E)
    (t : ℝ≥0) :
    expectedProcess P (detSpikeIoc (Ω := Ω) a b dir) t = detSpikeVal a b dir t := by
  rw [expectedProcess_apply]; change ∫ (_ : Ω), detSpikeVal a b dir t ∂P = detSpikeVal a b dir t
  rw [integral_const, probReal_univ, one_smul]

/-- Space-time energy of `spikeIoc` equals `‖dir‖ ^ 2` when `a < b ≤ T`. -/
theorem expectedTimeEnergy_spikeIoc (hW : IsFilteredPreBrownianReal ℱ W P) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T a b : ℝ≥0} (hab : a < b) (hbT : b ≤ T)
    (dir : E) :
    expectedTimeEnergy P T (spikeIoc W a b dir) = ‖dir‖ ^ 2 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp_mem := memProgressiveL2_spikeIoc hW (T := T) (a := a) (b := b) dir
  have hint := integrable_norm_sq_prod hp_mem
  have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  rw [expectedTimeEnergy_def, integral_prod _ hint]
  have heq_t : ∀ t : ℝ≥0, ∫ ω, ‖spikeIoc W a b dir t ω‖ ^ 2 ∂P =
      if t ∈ Ioc a b then ((b : ℝ) - a)⁻¹ * ‖dir‖ ^ 2 else 0 := fun t ↦ by
    by_cases ht : a < t ∧ t ≤ b
    · have hpt : ∀ ω, ‖spikeIoc W a b dir t ω‖ ^ 2 = ((b : ℝ) - a)⁻¹ * ‖dir‖ ^ 2 := fun ω ↦ by
        simp only [spikeIoc, ht, and_self, ↓reduceIte, norm_smul, norm_mul, Real.norm_eq_abs,
          mul_pow, sq_abs, inv_pow, Real.sq_sqrt hba.le, sgnInc_sq_eq_one, mul_one]
      simp only [mem_Ioc, ht, and_self, ↓reduceIte, hpt, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    · simp [spikeIoc, ht]
  simp_rw [heq_t]; exact integral_indicator_Ioc_timeMeasure hab hbT (‖dir‖ ^ 2)

/-- Space-time energy of `detSpikeIoc` equals `‖dir‖ ^ 2` when `a < b ≤ T`. -/
theorem expectedTimeEnergy_detSpikeIoc [IsProbabilityMeasure P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T a b : ℝ≥0} (hab : a < b) (hbT : b ≤ T)
    (dir : E) :
    expectedTimeEnergy P T (detSpikeIoc (Ω := Ω) a b dir) = ‖dir‖ ^ 2 := by
  have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
  rw [expectedTimeEnergy_def]
  have hint := integrable_norm_sq_prod
    (memProgressiveL2_detSpikeIoc (⊤ : Filtration ℝ≥0 mΩ) (P := P) (T := T) (a := a) (b := b) dir)
  rw [integral_prod _ hint]
  have heq_t : ∀ t : ℝ≥0, ∫ ω, ‖detSpikeIoc (Ω := Ω) a b dir t ω‖ ^ 2 ∂P =
      if t ∈ Ioc a b then ((b : ℝ) - a)⁻¹ * ‖dir‖ ^ 2 else 0 := fun t ↦ by
    by_cases ht : a < t ∧ t ≤ b
    · have hpt : ∀ ω, ‖detSpikeIoc (Ω := Ω) a b dir t ω‖ ^ 2 = ((b : ℝ) - a)⁻¹ * ‖dir‖ ^ 2 :=
        fun ω ↦ by
          simp only [detSpikeIoc, detSpikeVal, ht, and_self, ↓reduceIte, norm_smul,
            Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hba.le]
      simp only [mem_Ioc, ht, and_self, ↓reduceIte, hpt, integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    · simp [detSpikeIoc, detSpikeVal, ht]
  simp_rw [heq_t]; exact integral_indicator_Ioc_timeMeasure hab hbT (‖dir‖ ^ 2)

private lemma memLp_fin_sum_single {d : ℕ} (f : Fin d → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i : Fin d, f i ω • EuclideanSpace.single i (1 : ℝ)) 2 P :=
  memLp_finsetSum Finset.univ fun i _ ↦
    (hf i).of_le_mul ((hf i).aestronglyMeasurable.smul_const (EuclideanSpace.single i (1 : ℝ)))
      (.of_forall fun ω ↦ by
        have he : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
        rw [norm_smul, he, mul_one, one_mul])

/-- Exact Itô-isometry covariance + `O(√(t₁ - a))` drift remainder decomposition for the forward
state driven by `(spikeIoc W a b udir, spikeIoc W a b vdir)`. -/
theorem stochastic_spike_decompose (hSW : IsStandardWienerFiltration ℱ W P) {T : ℝ≥0}
    {c : MeanFieldCoeffs n m} (hc : IsBoundedCoeffs T c) :
    ∃ K_X ≥ 0, ∃ C_err ≥ 0, ∀ {a b t₁ : ℝ≥0}, 0 < a → a < b → b ≤ t₁ → t₁ ≤ T →
      ∀ (udir : EuclideanSpace ℝ (Fin m)) (vdir : EuclideanSpace ℝ (Fin n)),
        let u₀ := spikeIoc W a b udir
        let v₀ := spikeIoc W a b vdir
        let X := forwardStateX hSW T c 0 u₀ v₀
        (∀ᵐ ω ∂P, ∀ t ∈ Icc 0 a, X t ω = 0) ∧
        (∀ t ≤ T, expectedProcess P X t = 0) ∧
        (∫ ω, (sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) ^ 2 ∂P + expectedTimeEnergy P T X +
            ∫ ω, ‖X T ω‖ ^ 2 ∂P ≤ K_X * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2)) ∧
        (∀ M : Matrix (Fin n) (Fin n) ℝ,
          |∫ ω, ⟪matVecMul M (X t₁ ω), X t₁ ω⟫_ℝ ∂P - ⟪matVecMul M vdir, vdir⟫_ℝ| ≤
            ‖M‖ * C_err * (Real.sqrt ((t₁ : ℝ) - a) + ((t₁ : ℝ) - a)) *
              (‖udir‖ ^ 2 + ‖vdir‖ ^ 2)) := by
  have := hSW.isProbabilityMeasure
  let hW := hSW.isFilteredPreBrownian
  obtain ⟨K_sde, hK_sde, hsde_bd⟩ := exists_sSup_bound_isForwardStateSol (ℱ := ℱ) (P := P) hc
  obtain ⟨cA, hcA0, hAe⟩ := hc.1.exists_ae_norm_le
  obtain ⟨cB, hcB0, hBe⟩ := hc.2.2.1.exists_ae_norm_le
  obtain ⟨cC, hcC0, hCe⟩ := hc.2.2.2.2.1.exists_ae_norm_le
  let C_d : ℝ := 3 * (cA ^ 2 * K_sde + cB ^ 2 + cC ^ 2) + 1
  let C_err : ℝ := 2 * Real.sqrt C_d + C_d
  refine ⟨K_sde, hK_sde.le, C_err, by positivity, fun {a b t₁} ha hab hbt₁ ht₁T udir vdir ↦ ?_⟩
  intro u₀ v₀ X
  have haT : a ≤ T := hab.le.trans (hbt₁.trans ht₁T)
  have hbT : b ≤ T := hbt₁.trans ht₁T
  have hat₁ : a ≤ t₁ := hab.le.trans hbt₁
  have hu₀ : MemProgressiveL2 ℱ P T u₀ := memProgressiveL2_spikeIoc hW udir
  have hv₀ : MemProgressiveL2 ℱ P T v₀ := memProgressiveL2_spikeIoc hW vdir
  have hX_sol := isForwardStateSol_forwardStateX hSW hc (memAtTimeL2_zero ℱ P 0) hu₀ hv₀
  have hX_zero_left : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 a, X t ω = 0 := by
    have hsol0 : IsForwardStateSol hW T c 0 0 0 0 :=
      IsForwardStateSol.zero hW hSW.ae_continuous T c
    exact hX_sol.ae_eq_on_Icc_of_eq_left hSW.ae_continuous haT hc hu₀ hv₀ hsol0 fun t ht ω ↦ by
      simp [u₀, v₀, spikeIoc, show ¬ a < t from not_lt.mpr ht]
  have hEX0 : ∀ t ≤ T, expectedProcess P X t = 0 := expectedProcess_eq_zero_of_zero_mean
    hSW.ae_continuous hc hu₀ (fun t _ ↦ expectedProcess_spikeIoc hW ha udir t)
    (fun t _ ↦ expectedProcess_spikeIoc hW ha vdir t) hX_sol
  have hEn : ∫ ω, (sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) ^ 2 ∂P + expectedTimeEnergy P T X +
      ∫ ω, ‖X T ω‖ ^ 2 ∂P ≤ K_sde * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) := by
    have h1 := hsde_bd hSW.ae_continuous hu₀ hv₀ hX_sol
    have hz0 : ∫ ω, ‖(0 : Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P = 0 := by simp
    rwa [hz0, zero_add, expectedTimeEnergy_spikeIoc hW hab hbT udir,
      expectedTimeEnergy_spikeIoc hW hab hbT vdir] at h1
  have hu₀_en : expectedTimeEnergy P T u₀ = ‖udir‖ ^ 2 :=
    expectedTimeEnergy_spikeIoc hW hab hbT udir
  have hv₀_en : expectedTimeEnergy P T v₀ = ‖vdir‖ ^ 2 :=
    expectedTimeEnergy_spikeIoc hW hab hbT vdir
  have hX_en : expectedTimeEnergy P T X ≤ K_sde * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) := by
    have hnn1 : 0 ≤ ∫ ω, (sSup ((fun t ↦ ‖X t ω‖) '' Icc 0 T)) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ ω, ‖X T ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  choose bᵢ σᵢ hbi hsi hid using fun i : Fin n ↦ hX_sol.2.2.2.2.2.2 i
  let I_b : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    ∑ i : Fin n, hW.itoIntegral (σᵢ i) b ω • EuclideanSpace.single i (1 : ℝ)
  let Err : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ X t₁ ω - I_b ω
  have hI_coord (i : Fin n) (ω : Ω) : (I_b ω).ofLp i = hW.itoIntegral (σᵢ i) b ω := by
    change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (I_b ω) = _
    dsimp only [I_b]; rw [map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [EuclideanSpace.single, hj])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [EuclideanSpace.single]
  have hI_lp : MemLp I_b 2 P :=
    memLp_fin_sum_single _ fun i ↦ hW.memLp_itoIntegral hSW.ae_continuous
      (hid i).brownianIntegrable_diffusion b
  have hXt₁_lp : MemLp (X t₁) 2 P := (hX_sol.1.memAtTimeL2 ht₁T).2
  have hErr_lp : MemLp Err 2 P := hXt₁_lp.sub hI_lp
  have hito_eq_b (i : Fin n) :
      hW.itoIntegral (σᵢ i) t₁ =ᵐ[P] hW.itoIntegral (σᵢ i) b := by
    have hdiff := hW.integral_sq_itoIntegral_sub hSW.ae_continuous
      (hid i).brownianIntegrable_diffusion hbt₁
    have ht1_eq : ∫ p, (σᵢ i p.1 p.2) ^ 2 ∂((timeMeasure t₁).prod P) =
        ∫ p, ((v₀ p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure t₁).prod P) := by
      refine integral_congr_ae ((hsi i).filter_mono (ae_mono (prod_timeMeasure_mono P ht₁T))
        |>.mono fun p hp ↦ ?_)
      simp only [Function.uncurry] at hp ⊢
      rw [hp]; simp [meanFieldSDEDiff_apply]
    have hb_eq : ∫ p, (σᵢ i p.1 p.2) ^ 2 ∂((timeMeasure b).prod P) =
        ∫ p, ((v₀ p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure b).prod P) := by
      refine integral_congr_ae ((hsi i).filter_mono (ae_mono (prod_timeMeasure_mono P hbT))
        |>.mono fun p hp ↦ ?_)
      simp only [Function.uncurry] at hp ⊢
      rw [hp]; simp [meanFieldSDEDiff_apply]
    have hsplit_eq : ∫ p, ((v₀ p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure t₁).prod P) =
        ∫ p, ((v₀ p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure b).prod P) := by
      have hint : Integrable (fun p : ℝ≥0 × Ω ↦ ((v₀ p.1 p.2).ofLp i) ^ 2)
          ((timeMeasure t₁).prod P) :=
        (memLp_coord (memProgressiveL2_mono_le ht₁T hv₀).2 i).integrable_sq
      have hsub := integral_add_compl ((measurableSet_Iic (a := b)).prod MeasurableSet.univ) hint
      have hpr1 : ((timeMeasure t₁).prod P).restrict (Iic b ×ˢ (univ : Set Ω)) =
          (timeMeasure b).prod P := by
        rw [← Measure.prod_restrict, timeMeasure_restrict_Iic_of_le hbt₁, Measure.restrict_univ]
      have hpr2 : ((timeMeasure t₁).prod P).restrict ((Iic b ×ˢ (univ : Set Ω))ᶜ) =
          ((timeMeasure t₁).prod P).restrict (Ioc b t₁ ×ˢ (univ : Set Ω)) := by
        rw [show (Iic b ×ˢ (univ : Set Ω))ᶜ = Ioi b ×ˢ (univ : Set Ω) by ext ⟨t, ω⟩; simp,
          ← Measure.prod_restrict, ← Measure.prod_restrict]
        congr 1; rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioc]; congr 1; ext t
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨⟨h1, h2⟩, bot_le.trans_lt h1, h2⟩,
          fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [hpr1, hpr2] at hsub
      have hzero : ∫ p in Ioc b t₁ ×ˢ univ, ((v₀ p.1 p.2).ofLp i) ^ 2
          ∂((timeMeasure t₁).prod P) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
        have hnot : ¬ (a < p.1 ∧ p.1 ≤ b) := fun h ↦ not_le.mpr hp.1.1 h.2
        simp [v₀, spikeIoc, hnot]
      linarith
    rw [ht1_eq, hb_eq, hsplit_eq, sub_self] at hdiff
    have hd_mem : MemLp (fun ω ↦ hW.itoIntegral (σᵢ i) t₁ ω - hW.itoIntegral (σᵢ i) b ω) 2 P :=
      (hW.memLp_itoIntegral hSW.ae_continuous (hid i).brownianIntegrable_diffusion t₁).sub
        (hW.memLp_itoIntegral hSW.ae_continuous (hid i).brownianIntegrable_diffusion b)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hd_mem.integrable_sq).mp hdiff
    exact hae0.mono fun ω hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hI_cov (M : Matrix (Fin n) (Fin n) ℝ) :
      ∫ ω, ⟪matVecMul M (I_b ω), I_b ω⟫_ℝ ∂P = ⟪matVecMul M vdir, vdir⟫_ℝ := by
    have hinner (ω : Ω) : ⟪matVecMul M (I_b ω), I_b ω⟫_ℝ =
        ∑ i : Fin n, ∑ j : Fin n, M i j * (hW.itoIntegral (σᵢ j) b ω *
          hW.itoIntegral (σᵢ i) b ω) := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [matVecMul_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
        hI_coord]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_ij (i j : Fin n) : Integrable (fun ω ↦ M i j *
        (hW.itoIntegral (σᵢ j) b ω * hW.itoIntegral (σᵢ i) b ω)) P :=
      ((hW.memLp_itoIntegral hSW.ae_continuous
          (hid j).brownianIntegrable_diffusion b).integrable_mul
        (hW.memLp_itoIntegral hSW.ae_continuous
          (hid i).brownianIntegrable_diffusion b)).const_mul _
    simp_rw [hinner]
    rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      hint_ij i j]
    have h_entry (i j : Fin n) : ∫ ω, M i j * (hW.itoIntegral (σᵢ j) b ω *
        hW.itoIntegral (σᵢ i) b ω) ∂P = M i j * (vdir.ofLp j * vdir.ofLp i) := by
      rw [integral_const_mul, hW.integral_mul_itoIntegral hSW.ae_continuous
        (hid j).brownianIntegrable_diffusion (hid i).brownianIntegrable_diffusion b]
      have hprod_eq : ∫ p, σᵢ j p.1 p.2 * σᵢ i p.1 p.2 ∂((timeMeasure b).prod P) =
          ∫ p, (v₀ p.1 p.2).ofLp j * (v₀ p.1 p.2).ofLp i ∂((timeMeasure b).prod P) := by
        refine integral_congr_ae ?_
        filter_upwards [(hsi j).filter_mono (ae_mono (prod_timeMeasure_mono P hbT)),
          (hsi i).filter_mono (ae_mono (prod_timeMeasure_mono P hbT))] with p hpj hpi
        simp only [Function.uncurry] at hpj hpi ⊢
        rw [hpj, hpi]; simp [meanFieldSDEDiff_apply]
      rw [hprod_eq]
      have h_mem_vj := memLp_coord (memProgressiveL2_mono_le hbT hv₀).2 j
      have h_mem_vi := memLp_coord (memProgressiveL2_mono_le hbT hv₀).2 i
      have h_int_vji : Integrable (fun p : ℝ≥0 × Ω ↦ (v₀ p.1 p.2).ofLp j * (v₀ p.1 p.2).ofLp i)
          ((timeMeasure b).prod P) :=
        (h_mem_vj.integrable_mul h_mem_vi).congr (.of_forall fun _ ↦ rfl)
      rw [integral_prod _ h_int_vji]
      have hba : (0 : ℝ) < (b : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)
      have ht_int (t : ℝ≥0) : ∫ ω, (v₀ t ω).ofLp j * (v₀ t ω).ofLp i ∂P =
          if t ∈ Ioc a b then ((b : ℝ) - a)⁻¹ * (vdir.ofLp j * vdir.ofLp i) else 0 := by
        by_cases ht : a < t ∧ t ≤ b
        · have heval (ω : Ω) : (v₀ t ω).ofLp j * (v₀ t ω).ofLp i =
              ((b : ℝ) - a)⁻¹ * (vdir.ofLp j * vdir.ofLp i) := by
            simp only [v₀, spikeIoc, ht, and_self, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
            have hsq : sgnInc W a ω * sgnInc W a ω = 1 := by
              simpa only [sq] using sgnInc_sq_eq_one W a ω
            have hrt : (Real.sqrt ((b : ℝ) - a))⁻¹ * (Real.sqrt ((b : ℝ) - a))⁻¹ =
                ((b : ℝ) - a)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt hba.le]
            calc ((Real.sqrt ((b : ℝ) - a))⁻¹ * sgnInc W a ω * vdir.ofLp j) *
                  ((Real.sqrt ((b : ℝ) - a))⁻¹ * sgnInc W a ω * vdir.ofLp i)
                = ((Real.sqrt ((b : ℝ) - a))⁻¹ * (Real.sqrt ((b : ℝ) - a))⁻¹) *
                    (sgnInc W a ω * sgnInc W a ω) * (vdir.ofLp j * vdir.ofLp i) := by ring
              _ = ((b : ℝ) - a)⁻¹ * (vdir.ofLp j * vdir.ofLp i) := by rw [hrt, hsq, mul_one]
          simp only [mem_Ioc, ht, and_self, ↓reduceIte, heval, integral_const, probReal_univ,
            smul_eq_mul, one_mul]
        · simp [v₀, spikeIoc, ht]
      simp_rw [ht_int]
      rw [integral_indicator_Ioc_timeMeasure hab le_rfl (vdir.ofLp j * vdir.ofLp i)]
    simp_rw [Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j,
      h_entry]
    symm; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [matVecMul_apply, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hErr_bd : ∫ ω, ‖Err ω‖ ^ 2 ∂P ≤ C_d * ((t₁ : ℝ) - a) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) := by
    let d_true : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) := fun t ω ↦
      matVecMul (c.A (t : ℝ)) (X t ω) + matVecMul (c.B (t : ℝ)) (u₀ t ω) +
        matVecMul (c.C (t : ℝ)) (v₀ t ω)
    have hd_prog : MemProgressiveL2 ℱ P T d_true :=
      ((hX_sol.1.memProgressiveL2.matVecMul hc.1).add (hu₀.matVecMul hc.2.2.1)).add
        (hv₀.matVecMul hc.2.2.2.2.1)
    have hdrift_norm_bd :
        ∫ p, ‖d_true p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) ≤ C_d * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) := by
      have hae_d : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P),
          ‖d_true p.1 p.2‖ ^ 2 ≤
            3 * (cA ^ 2 * ‖X p.1 p.2‖ ^ 2 + cB ^ 2 * ‖u₀ p.1 p.2‖ ^ 2 +
              cC ^ 2 * ‖v₀ p.1 p.2‖ ^ 2) := by
        have hmA := (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
          (ae_timeMeasure_of_ae_Icc hAe)
        have hmB := (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
          (ae_timeMeasure_of_ae_Icc hBe)
        have hmC := (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
          (ae_timeMeasure_of_ae_Icc hCe)
        filter_upwards [hmA, hmB, hmC] with p hA hB hC
        have htri : ‖d_true p.1 p.2‖ ≤
            cA * ‖X p.1 p.2‖ + cB * ‖u₀ p.1 p.2‖ + cC * ‖v₀ p.1 p.2‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
            ((norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))))
            ((norm_matVecMul_le _ _).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        refine hsq.trans ?_
        nlinarith [sq_nonneg (cA * ‖X p.1 p.2‖ - cB * ‖u₀ p.1 p.2‖),
          sq_nonneg (cA * ‖X p.1 p.2‖ - cC * ‖v₀ p.1 p.2‖),
          sq_nonneg (cB * ‖u₀ p.1 p.2‖ - cC * ‖v₀ p.1 p.2‖)]
      have iX := integrable_norm_sq_prod hX_sol.1.memProgressiveL2
      have iu := integrable_norm_sq_prod hu₀
      have iv := integrable_norm_sq_prod hv₀
      have idr := integrable_norm_sq_prod hd_prog
      have iX' : Integrable (fun p : ℝ≥0 × Ω ↦ cA ^ 2 * ‖X p.1 p.2‖ ^ 2)
          ((timeMeasure T).prod P) := iX.const_mul _
      have iu' : Integrable (fun p : ℝ≥0 × Ω ↦ cB ^ 2 * ‖u₀ p.1 p.2‖ ^ 2)
          ((timeMeasure T).prod P) := iu.const_mul _
      have iv' : Integrable (fun p : ℝ≥0 × Ω ↦ cC ^ 2 * ‖v₀ p.1 p.2‖ ^ 2)
          ((timeMeasure T).prod P) := iv.const_mul _
      have iXu' : Integrable (fun p : ℝ≥0 × Ω ↦
          cA ^ 2 * ‖X p.1 p.2‖ ^ 2 + cB ^ 2 * ‖u₀ p.1 p.2‖ ^ 2) ((timeMeasure T).prod P) :=
        iX'.add iu'
      have hrhs_int : Integrable (fun p : ℝ≥0 × Ω ↦ 3 * (cA ^ 2 * ‖X p.1 p.2‖ ^ 2 +
          cB ^ 2 * ‖u₀ p.1 p.2‖ ^ 2 + cC ^ 2 * ‖v₀ p.1 p.2‖ ^ 2)) ((timeMeasure T).prod P) :=
        (iXu'.add iv').const_mul 3
      refine (integral_mono_ae idr hrhs_int hae_d).trans ?_
      rw [integral_const_mul, integral_add iXu' iv', integral_add iX' iu',
        integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [← expectedTimeEnergy_apply, hu₀_en, hv₀_en]
      have hX_nn := expectedTimeEnergy_nonneg P T X
      dsimp only [C_d]; nlinarith [sq_nonneg cA, sq_nonneg cB, sq_nonneg cC, sq_nonneg ‖udir‖,
        sq_nonneg ‖vdir‖]
    have hcoord_sq (i : Fin n) : ∫ ω, ((Err ω).ofLp i) ^ 2 ∂P ≤
        ((t₁ : ℝ) - a) * ∫ p, ((d_true p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) := by
      have hm_prod := prod_timeMeasure_mono P ht₁T
      have hdt_mem : MemLp (fun p : ℝ≥0 × Ω ↦ (d_true p.1 p.2).ofLp i) 2
          ((timeMeasure t₁).prod P) :=
        (memLp_coord hd_prog.2 i).mono_measure hm_prod
      have hb_drift_eq :
          Function.uncurry (bᵢ i) =ᵐ[(timeMeasure t₁).prod P]
            fun p : ℝ≥0 × Ω ↦ (d_true p.1 p.2).ofLp i := by
        filter_upwards [(hbi i).filter_mono (ae_mono hm_prod),
          ae_prod_le_of_timeMeasure P t₁] with p hbp hpt
        dsimp only [Function.uncurry] at hbp ⊢
        rw [hbp, meanFieldSDEDrift_apply, forwardStateInhomog_apply,
          hEX0 p.1 (hpt.trans ht₁T), expectedProcess_spikeIoc hW ha udir p.1,
          expectedProcess_spikeIoc hW ha vdir p.1, matVecMul_zero, matVecMul_zero,
          matVecMul_zero, add_zero, add_zero, add_zero]
        exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp i)
          (by dsimp only [d_true, X]; abel)
      have hbi_mem : MemLp (Function.uncurry (bᵢ i)) 2 ((timeMeasure t₁).prod P) :=
        hdt_mem.ae_eq hb_drift_eq.symm
      have hbi_int := hbi_mem.integrable one_le_two
      have hdt_int := hdt_mem.integrable one_le_two
      have hdt2_int : Integrable (fun p : ℝ≥0 × Ω ↦ ((d_true p.1 p.2).ofLp i) ^ 2)
          ((timeMeasure t₁).prod P) := hdt_mem.integrable_sq
      have hdiff_int := (hbi_int.sub hdt_int).norm
      have hae_diff0 : ∀ᵐ ω ∂P,
          ∫ s, |bᵢ i s ω - (d_true s ω).ofLp i| ∂(timeMeasure t₁) = 0 := by
        simp_rw [← Real.norm_eq_abs]
        refine (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ integral_nonneg fun _ ↦
          norm_nonneg _) hdiff_int.integral_prod_right).mp ?_ |>.mono fun _ hω ↦
          le_antisymm hω.le (integral_nonneg fun _ ↦ norm_nonneg _)
        rw [← integral_prod_symm _ hdiff_int]
        have h0 : (fun p : ℝ≥0 × Ω ↦
            ‖(Function.uncurry (bᵢ i) - fun p : ℝ≥0 × Ω ↦ (d_true p.1 p.2).ofLp i) p‖) =ᵐ[
            (timeMeasure t₁).prod P] 0 := hb_drift_eq.mono fun p hp ↦ by
          dsimp only [Function.uncurry, Pi.sub_apply, Pi.zero_apply] at hp ⊢
          rw [hp, sub_self, norm_zero]
        rw [integral_congr_ae h0]; simp
      have hae_ω : ∀ᵐ ω ∂P, ((Err ω).ofLp i) ^ 2 ≤
          ((t₁ : ℝ) - a) * ∫ s, ((d_true s ω).ofLp i) ^ 2 ∂(timeMeasure t₁) := by
        filter_upwards [(hid i).ae_eq_decomp t₁, hito_eq_b i, hX_zero_left, hae_diff0,
          hbi_int.prod_left_ae, hdt_int.prod_left_ae, hdt2_int.prod_left_ae]
          with ω hdec hito hX0 hdiff hb1 hd1 hd2
        rw [min_eq_left ht₁T] at hdec
        have h0 : (0 : Ω → EuclideanSpace ℝ (Fin n)) ω = 0 := rfl
        have herr_eq : (Err ω).ofLp i = ∫ s, bᵢ i s ω ∂(timeMeasure t₁) := by
          rw [show (Err ω).ofLp i = (X t₁ ω).ofLp i - (I_b ω).ofLp i from rfl, hI_coord, hdec, h0,
            PiLp.zero_apply, zero_add, hito, add_sub_cancel_right]
        have hsub0 : ∫ s, (bᵢ i s ω - (d_true s ω).ofLp i) ∂(timeMeasure t₁) = 0 :=
          norm_eq_zero.mp (le_antisymm ((norm_integral_le_integral_norm _).trans_eq (by
            simpa only [Real.norm_eq_abs] using hdiff)) (norm_nonneg _))
        have hint_eq : ∫ s, bᵢ i s ω ∂(timeMeasure t₁) =
            ∫ s, (d_true s ω).ofLp i ∂(timeMeasure t₁) :=
          sub_eq_zero.mp ((integral_sub hb1 hd1).symm.trans hsub0)
        have hsplit := integral_add_compl (measurableSet_Iic (a := a)) hd1
        have hpr1 : (timeMeasure t₁).restrict (Iic a) = timeMeasure a :=
          timeMeasure_restrict_Iic_of_le hat₁
        have hpr2 : (timeMeasure t₁).restrict (Iic a)ᶜ = (timeMeasure t₁).restrict (Ioc a t₁) := by
          rw [show (Iic a)ᶜ = Ioi a by ext t; simp]
          rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioi,
            Measure.restrict_restrict measurableSet_Ioc]; congr 1; ext t
          exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨⟨h1, h2⟩, bot_le.trans_lt h1, h2⟩,
            fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [hpr1, hpr2] at hsplit
        have hleft0 : ∫ s, (d_true s ω).ofLp i ∂(timeMeasure a) = 0 := by
          have hae_0 : (fun s ↦ (d_true s ω).ofLp i) =ᵐ[timeMeasure a] 0 :=
            (ae_timeMeasure_mem_Ioc a).mono fun s hs ↦ by
              have hXs : X s ω = 0 := hX0 s ⟨hs.1.le, hs.2⟩
              have hus : u₀ s ω = 0 := by
                simp [u₀, spikeIoc, show ¬ a < s from not_lt.mpr hs.2]
              have hvs : v₀ s ω = 0 := by
                simp [v₀, spikeIoc, show ¬ a < s from not_lt.mpr hs.2]
              simp [d_true, hXs, hus, hvs]
          rw [integral_congr_ae hae_0]; simp
        have herr_Ioc : (Err ω).ofLp i =
            ∫ s in Ioc a t₁, (d_true s ω).ofLp i ∂(timeMeasure t₁) := by
          rw [herr_eq, hint_eq, ← hsplit, hleft0, zero_add]
        have hcs := sq_setIntegral_Ioc_real_le_of_integrable hat₁ le_rfl hd1.integrableOn
          hd2.integrableOn
        rw [← herr_Ioc] at hcs
        refine hcs.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hd2
          (.of_forall fun _ ↦ sq_nonneg _)) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hat₁)))
      have hi_err : Integrable (fun ω ↦ ((Err ω).ofLp i) ^ 2) P :=
        (memLp_coord hErr_lp i).integrable_sq
      have hi_rhs : Integrable (fun ω ↦ ((t₁ : ℝ) - a) *
          ∫ s, ((d_true s ω).ofLp i) ^ 2 ∂(timeMeasure t₁)) P :=
        hdt2_int.integral_prod_right.const_mul _
      refine (integral_mono_ae hi_err hi_rhs hae_ω).trans ?_
      rw [integral_const_mul, ← integral_prod_symm _ hdt2_int]
      exact mul_le_mul_of_nonneg_left (integral_mono_measure (prod_timeMeasure_mono P ht₁T)
        (.of_forall fun _ ↦ sq_nonneg _) (memLp_coord hd_prog.2 i).integrable_sq)
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hat₁))
    have hi_err_sum (i : Fin n) : Integrable (fun ω ↦ ((Err ω).ofLp i) ^ 2) P :=
      (memLp_coord hErr_lp i).integrable_sq
    have hi_dt_sum (i : Fin n) : Integrable (fun p : ℝ≥0 × Ω ↦ ((d_true p.1 p.2).ofLp i) ^ 2)
        ((timeMeasure T).prod P) :=
      (memLp_coord hd_prog.2 i).integrable_sq
    have hnorm_err : ∫ ω, ‖Err ω‖ ^ 2 ∂P = ∑ i : Fin n, ∫ ω, ((Err ω).ofLp i) ^ 2 ∂P := by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hi_err_sum i]
      exact integral_congr_ae (.of_forall fun ω ↦ EuclideanSpace.real_norm_sq_eq (Err ω))
    have hnorm_dt : ∫ p, ‖d_true p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) =
        ∑ i : Fin n, ∫ p, ((d_true p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) := by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hi_dt_sum i]
      exact integral_congr_ae (.of_forall fun p ↦ EuclideanSpace.real_norm_sq_eq (d_true p.1 p.2))
    rw [hnorm_err]
    calc ∑ i : Fin n, ∫ ω, ((Err ω).ofLp i) ^ 2 ∂P
        ≤ ∑ i : Fin n, ((t₁ : ℝ) - a) *
            ∫ p, ((d_true p.1 p.2).ofLp i) ^ 2 ∂((timeMeasure T).prod P) :=
          Finset.sum_le_sum fun i _ ↦ hcoord_sq i
      _ = ((t₁ : ℝ) - a) * ∫ p, ‖d_true p.1 p.2‖ ^ 2 ∂((timeMeasure T).prod P) := by
          rw [← Finset.mul_sum, ← hnorm_dt]
      _ ≤ ((t₁ : ℝ) - a) * (C_d * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hdrift_norm_bd (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hat₁))
      _ = C_d * ((t₁ : ℝ) - a) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) := by ring
  refine ⟨hX_zero_left, hEX0, hEn, fun M ↦ ?_⟩
  have hI_sq : ∫ ω, ‖I_b ω‖ ^ 2 ∂P = ‖vdir‖ ^ 2 := by
    simpa only [one_matVecMul, real_inner_self_eq_norm_sq] using
      hI_cov (1 : Matrix (Fin n) (Fin n) ℝ)
  have hX_split : (fun ω ↦ ⟪matVecMul M (X t₁ ω), X t₁ ω⟫_ℝ) =
      fun ω ↦ ⟪matVecMul M (I_b ω), I_b ω⟫_ℝ +
        (⟪matVecMul M (I_b ω), Err ω⟫_ℝ + ⟪matVecMul M (Err ω), I_b ω⟫_ℝ +
          ⟪matVecMul M (Err ω), Err ω⟫_ℝ) := by
    funext ω
    have hx : X t₁ ω = I_b ω + Err ω := by simp [Err]
    conv_lhs => rw [hx, matVecMul_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have iII : Integrable (fun ω ↦ ⟪matVecMul M (I_b ω), I_b ω⟫_ℝ) P :=
    (memLp_matVecMul M hI_lp).integrable_inner (𝕜 := ℝ) hI_lp
  have iIE : Integrable (fun ω ↦ ⟪matVecMul M (I_b ω), Err ω⟫_ℝ) P :=
    (memLp_matVecMul M hI_lp).integrable_inner (𝕜 := ℝ) hErr_lp
  have iEI : Integrable (fun ω ↦ ⟪matVecMul M (Err ω), I_b ω⟫_ℝ) P :=
    (memLp_matVecMul M hErr_lp).integrable_inner (𝕜 := ℝ) hI_lp
  have iEE : Integrable (fun ω ↦ ⟪matVecMul M (Err ω), Err ω⟫_ℝ) P :=
    (memLp_matVecMul M hErr_lp).integrable_inner (𝕜 := ℝ) hErr_lp
  have iIEEI : Integrable (fun ω ↦
      ⟪matVecMul M (I_b ω), Err ω⟫_ℝ + ⟪matVecMul M (Err ω), I_b ω⟫_ℝ) P := iIE.add iEI
  have iIEE : Integrable (fun ω ↦
      ⟪matVecMul M (I_b ω), Err ω⟫_ℝ + ⟪matVecMul M (Err ω), I_b ω⟫_ℝ +
        ⟪matVecMul M (Err ω), Err ω⟫_ℝ) P := iIEEI.add iEE
  rw [hX_split, integral_add iII iIEE, integral_add iIEEI iEE, integral_add iIE iEI,
    hI_cov M, add_sub_cancel_left]
  have hdt : (0 : ℝ) < (t₁ : ℝ) - a := sub_pos.mpr (NNReal.coe_lt_coe.mpr (hab.trans_le hbt₁))
  have hCd_pos : 0 < C_d := by dsimp only [C_d]; positivity
  let r : ℝ := Real.sqrt (C_d * ((t₁ : ℝ) - a))
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hCd_pos hdt)
  have hr_eq : r / 2 + (2 * r)⁻¹ * (C_d * ((t₁ : ℝ) - a)) =
      Real.sqrt C_d * Real.sqrt ((t₁ : ℝ) - a) := by
    have h1 : (C_d * ((t₁ : ℝ) - a)) = r ^ 2 := (Real.sq_sqrt (mul_pos hCd_pos hdt).le).symm
    rw [h1, show r / 2 + (2 * r)⁻¹ * r ^ 2 = r by field_simp [hr.ne']; ring]
    change Real.sqrt (C_d * ((t₁ : ℝ) - a)) = _
    rw [Real.sqrt_mul hCd_pos.le]
  have hcross_bnd : ∀ {f : Ω → ℝ},
      (∀ ω, ‖f ω‖ ≤ ‖M‖ * ((r / 2) * ‖I_b ω‖ ^ 2 + (2 * r)⁻¹ * ‖Err ω‖ ^ 2)) →
      Integrable f P → |∫ ω, f ω ∂P| ≤
        ‖M‖ * Real.sqrt C_d * Real.sqrt ((t₁ : ℝ) - a) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) := by
    intro f hpt hf_int
    have hrhs_int : Integrable (fun x ↦ ‖M‖ * ((r / 2) * ‖I_b x‖ ^ 2 +
        (2 * r)⁻¹ * ‖Err x‖ ^ 2)) P :=
      ((hI_lp.norm.integrable_sq.const_mul (r / 2)).add
        (hErr_lp.norm.integrable_sq.const_mul (2 * r)⁻¹)).const_mul ‖M‖
    refine (abs_integral_le_integral_abs.trans ((integral_mono hf_int.norm hrhs_int hpt).trans ?_))
    rw [integral_const_mul, integral_add (hI_lp.norm.integrable_sq.const_mul (r / 2))
      (hErr_lp.norm.integrable_sq.const_mul (2 * r)⁻¹), integral_const_mul, integral_const_mul,
      hI_sq]
    have h1 : (r / 2) * ‖vdir‖ ^ 2 + (2 * r)⁻¹ * ∫ ω, ‖Err ω‖ ^ 2 ∂P ≤
        (r / 2) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) +
          (2 * r)⁻¹ * (C_d * ((t₁ : ℝ) - a) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))
        (mul_le_mul_of_nonneg_left hErr_bd (by positivity))
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg M)).trans_eq ?_
    rw [show (r / 2) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) +
        (2 * r)⁻¹ * (C_d * ((t₁ : ℝ) - a) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2)) =
        (r / 2 + (2 * r)⁻¹ * (C_d * ((t₁ : ℝ) - a))) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) by ring,
      hr_eq]; ring
  have hpair_le (a₀ b₀ : ℝ) : a₀ * b₀ ≤ (r / 2) * a₀ ^ 2 + (2 * r)⁻¹ * b₀ ^ 2 := by
    have hsq : 0 ≤ (r * a₀ - b₀) ^ 2 := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left
      (show 2 * r * (a₀ * b₀) ≤ r ^ 2 * a₀ ^ 2 + b₀ ^ 2 by nlinarith)
      (show 0 ≤ (2 * r)⁻¹ by positivity)
    calc a₀ * b₀ = (2 * r)⁻¹ * (2 * r * (a₀ * b₀)) := by field_simp [hr.ne']
      _ ≤ (2 * r)⁻¹ * (r ^ 2 * a₀ ^ 2 + b₀ ^ 2) := hmul
      _ = (r / 2) * a₀ ^ 2 + (2 * r)⁻¹ * b₀ ^ 2 := by field_simp [hr.ne']
  have hcross_1 := hcross_bnd (fun ω ↦ by
    rw [Real.norm_eq_abs]; refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖matVecMul M (I_b ω)‖ * ‖Err ω‖
        ≤ (‖M‖ * ‖I_b ω‖) * ‖Err ω‖ :=
          mul_le_mul_of_nonneg_right (norm_matVecMul_le M (I_b ω)) (norm_nonneg _)
      _ = ‖M‖ * (‖I_b ω‖ * ‖Err ω‖) := mul_assoc _ _ _
      _ ≤ ‖M‖ * ((r / 2) * ‖I_b ω‖ ^ 2 + (2 * r)⁻¹ * ‖Err ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hpair_le _ _) (norm_nonneg M)) iIE
  have hcross_2 := hcross_bnd (fun ω ↦ by
    rw [Real.norm_eq_abs]; refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖matVecMul M (Err ω)‖ * ‖I_b ω‖
        ≤ (‖M‖ * ‖Err ω‖) * ‖I_b ω‖ :=
          mul_le_mul_of_nonneg_right (norm_matVecMul_le M (Err ω)) (norm_nonneg _)
      _ = ‖M‖ * (‖I_b ω‖ * ‖Err ω‖) := by ring
      _ ≤ ‖M‖ * ((r / 2) * ‖I_b ω‖ ^ 2 + (2 * r)⁻¹ * ‖Err ω‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hpair_le _ _) (norm_nonneg M)) iEI
  have hdiag : |∫ ω, ⟪matVecMul M (Err ω), Err ω⟫_ℝ ∂P| ≤
      ‖M‖ * C_d * ((t₁ : ℝ) - a) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) := by
    have hpt (ω : Ω) : ‖⟪matVecMul M (Err ω), Err ω⟫_ℝ‖ ≤ ‖M‖ * ‖Err ω‖ ^ 2 := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
        (norm_matVecMul_le M (Err ω)) (norm_nonneg _)).trans_eq (by ring))
    refine (abs_integral_le_integral_abs.trans ((integral_mono iEE.norm
      (hErr_lp.norm.integrable_sq.const_mul ‖M‖) hpt).trans ?_))
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hErr_bd (norm_nonneg M)).trans_eq (by ring)
  have hM0 : 0 ≤ ‖M‖ := norm_nonneg M
  have hE0 : 0 ≤ ‖udir‖ ^ 2 + ‖vdir‖ ^ 2 := by positivity
  have hslack : 0 ≤ ‖M‖ * (2 * Real.sqrt C_d * ((t₁ : ℝ) - a) +
      C_d * Real.sqrt ((t₁ : ℝ) - a)) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) := by positivity
  calc |∫ ω, ⟪matVecMul M (I_b ω), Err ω⟫_ℝ ∂P + ∫ ω, ⟪matVecMul M (Err ω), I_b ω⟫_ℝ ∂P +
          ∫ ω, ⟪matVecMul M (Err ω), Err ω⟫_ℝ ∂P|
      ≤ |∫ ω, ⟪matVecMul M (I_b ω), Err ω⟫_ℝ ∂P| +
          |∫ ω, ⟪matVecMul M (Err ω), I_b ω⟫_ℝ ∂P| +
          |∫ ω, ⟪matVecMul M (Err ω), Err ω⟫_ℝ ∂P| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ ‖M‖ * C_err * (Real.sqrt ((t₁ : ℝ) - a) + ((t₁ : ℝ) - a)) * (‖udir‖ ^ 2 + ‖vdir‖ ^ 2) := by
        dsimp only [C_err]; linarith

end BrownianSpikes

end Papers.arxiv_2412_20650

end
