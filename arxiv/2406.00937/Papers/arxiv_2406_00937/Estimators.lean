module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Stochastic
   Variance-Reduced Forward-Reflected-Backward Splitting Methods for Nonmonotone Generalized
   Equations", arXiv:2406.00937, https://arxiv.org/abs/2406.00937. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00937.Defs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Loopless-SVRG and SAGA Variance-Reduced Estimators

This module formalizes Section 2.2 and Appendix B.1–B.2 of Quoc Tran-Dinh (`arXiv:2406.00937`),
proving that the Loopless-SVRG and SAGA estimators satisfy Definition 2.1 (`IsUnbiasedVREstimator`)
under standard Lean axioms:

1. Measure-theoretic conditional uniform without-replacement mini-batch sampling
   (`IsCondUniformMiniBatch`) and conditional Bernoulli coin flips (`IsCondBernoulli`), yielding
   exact conditional expectation, without-replacement variance bounds, and single-index inclusion
   expectations via measure trimming.
2. The Loopless-SVRG estimator (`svrgEstimator`, `svrgSnapshotUpdate`, `svrgDelta`), Lemma 2.1
   (`lemma_2_1_svrg_estimator`), and Lemma B.1 (`lemma_B1_svrg_estimator_full`).
3. The SAGA estimator (`sagaEstimator`, `sagaTableUpdate`, `sagaDelta`), Lemma B.2
   (`lemma_B2_saga_estimator_full`), Lemma 2.2 (`lemma_2_2_saga_estimator`), and the coupled-batch
   repair (`lemma_saga_estimator_coupled`) requiring no independence between `x^{k+1}` and `B_k`.
-/

public section

namespace Papers.arxiv_2406_00937

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### Section 1: Conditional Uniform Mini-Batch and Conditional Bernoulli Sampling -/

section ConditionalSampling

variable {Ω E H : Type*}

private lemma stronglyMeasurable_finset_sum_fun {m : MeasurableSpace Ω} {ι : Type*}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (stronglyMeasurable_const (b := (0 : E)))
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma memLp_finset_sum_fun {mΩ : MeasurableSpace Ω} {ι : Type*}
    [NormedAddCommGroup E] {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integrable_finset_sum_fun {mΩ : MeasurableSpace Ω} {ι : Type*}
    [NormedAddCommGroup E] {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {mΩ : MeasurableSpace Ω} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma stronglyMeasurable_miniBatchAvg_const {m : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ} {X : Fin n → Ω → H}
    (hX : ∀ i, StronglyMeasurable[m] (X i)) (S : Finset (Fin n)) :
    StronglyMeasurable[m] (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) S) := by
  simp_rw [miniBatchAvg_def]
  exact (stronglyMeasurable_finset_sum_fun S fun i _ ↦ hX i).const_smul _

private lemma memLp_miniBatchAvg_const {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → H}
    (hX : ∀ i, MemLp (X i) 2 μ) (S : Finset (Fin n)) :
    MemLp (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) S) 2 μ := by
  simp_rw [miniBatchAvg_def]
  exact (memLp_finset_sum_fun S fun i _ ↦ hX i).const_smul _

private lemma integrable_miniBatchAvg_const {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → H}
    (hX : ∀ i, Integrable (X i) μ) (S : Finset (Fin n)) :
    Integrable (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) S) μ := by
  simp_rw [miniBatchAvg_def]
  exact (integrable_finset_sum_fun S fun i _ ↦ hX i).smul _

private lemma integral_restrict_eq_smul_of_cond_measure {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} (hm : m ≤ mΩ)
    {A : Set Ω} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ s : Set Ω, MeasurableSet[m] s → μ (s ∩ A) = ENNReal.ofReal c * μ s)
    {f : Ω → E} (hf : StronglyMeasurable[m] f) :
    ∫ ω in A, f ω ∂μ = c • ∫ ω, f ω ∂μ := by
  have htrim : (μ.restrict A).trim hm = ENNReal.ofReal c • μ.trim hm := by
    refine @Measure.ext Ω m _ _ fun s hs ↦ ?_
    rw [trim_measurableSet_eq hm hs, Measure.restrict_apply (hm s hs), hA s hs,
      smul_apply, smul_eq_mul, trim_measurableSet_eq hm hs]
  calc ∫ ω in A, f ω ∂μ
      = ∫ ω, f ω ∂((μ.restrict A).trim hm) := integral_trim hm hf
    _ = ∫ ω, f ω ∂(ENNReal.ofReal c • μ.trim hm) := by rw [htrim]
    _ = (ENNReal.ofReal c).toReal • ∫ ω, f ω ∂(μ.trim hm) := integral_smul_measure _ _
    _ = c • ∫ ω, f ω ∂μ := by rw [ENNReal.toReal_ofReal hc, ← integral_trim hm hf]

/-- A random mini-batch `B : Ω → Finset (Fin n)` of size `b` is conditionally uniform without
replacement given a sub-σ-algebra `m` under `μ` if `B ω ∈ powersetCard b Finset.univ` everywhere
and each size-`b` subset `B0` is `mΩ`-measurable with conditional probability `(n.choose b)⁻¹`
independent of `m`. -/
def IsCondUniformMiniBatch (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) {n : ℕ} (b : ℕ) (B : Ω → Finset (Fin n)) : Prop :=
  (∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b) ∧
  ∀ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
    MeasurableSet[mΩ] (B ⁻¹' {B0}) ∧
    ∀ s : Set Ω, MeasurableSet[m] s →
      μ (s ∩ B ⁻¹' {B0}) = ((Nat.choose n b : ENNReal)⁻¹) * μ s

/-- Definitional expansion of `IsCondUniformMiniBatch`. -/
theorem isCondUniformMiniBatch_def (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) {n : ℕ} (b : ℕ) (B : Ω → Finset (Fin n)) :
    IsCondUniformMiniBatch m μ b B ↔
      (∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b) ∧
      ∀ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
        MeasurableSet[mΩ] (B ⁻¹' {B0}) ∧
        ∀ s : Set Ω, MeasurableSet[m] s →
          μ (s ∩ B ⁻¹' {B0}) = ((Nat.choose n b : ENNReal)⁻¹) * μ s := by rfl

/-- Characterization of `IsCondUniformMiniBatch`. -/
@[simp]
theorem isCondUniformMiniBatch_iff {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n b : ℕ} {B : Ω → Finset (Fin n)} :
    IsCondUniformMiniBatch m μ b B ↔
      (∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b) ∧
      ∀ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
        MeasurableSet[mΩ] (B ⁻¹' {B0}) ∧
        ∀ s : Set Ω, MeasurableSet[m] s →
          μ (s ∩ B ⁻¹' {B0}) = ((Nat.choose n b : ENNReal)⁻¹) * μ s := by rfl

private lemma eq_sum_indicator_powersetCard [AddCommMonoid E] {n b : ℕ}
    {B : Ω → Finset (Fin n)}
    (hB : ∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (F : Finset (Fin n) → Ω → E) (ω : Ω) :
    F (B ω) ω = ∑ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      (B ⁻¹' {B0}).indicator (F B0) ω := by
  classical
  rw [Finset.sum_eq_single (B ω)]
  · simp [Set.indicator_of_mem]
  · intro B0 _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
  · intro hnot; exact (hnot (hB ω)).elim

private lemma ite_mem_eq_sum_indicator [AddCommMonoid E] {n b : ℕ}
    {B : Ω → Finset (Fin n)}
    (hB : ∀ ω, B ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    (i : Fin n) (f : Ω → E) :
    (fun ω ↦ if i ∈ B ω then f ω else 0) =
      fun ω ↦ ∑ B0 ∈ ((Finset.univ : Finset (Fin n)).powersetCard b).filter (i ∈ ·),
        (B ⁻¹' {B0}).indicator f ω := by
  classical
  ext ω
  by_cases hi : i ∈ B ω
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hi).elim, Finset.sum_eq_single (B ω)]
    · simp [Set.indicator_of_mem]
    · intro B0 _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hB ω, hi⟩)).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]
    symm
    refine Finset.sum_eq_zero fun B0 hB0 ↦ Set.indicator_of_notMem (fun h ↦ ?_) _
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h
    exact hi (h.symm ▸ (mem_filter.mp hB0).2)

/-- Set-integral factorization on `s ∩ B ⁻¹' {B0}` for a conditionally uniform mini-batch. -/
theorem IsCondUniformMiniBatch.setIntegral_inter_preimage {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} (hm : m ≤ mΩ) {n b : ℕ} (hbn : b ≤ n)
    {B : Ω → Finset (Fin n)} (hB : IsCondUniformMiniBatch m μ b B)
    {B0 : Finset (Fin n)} (hB0 : B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    {s : Set Ω} (hs : MeasurableSet[m] s) {f : Ω → E} (hf : StronglyMeasurable[m] f) :
    ∫ ω in s ∩ B ⁻¹' {B0}, f ω ∂μ = (Nat.choose n b : ℝ)⁻¹ • ∫ ω in s, f ω ∂μ := by
  have hpos : (0 : ℝ) < (Nat.choose n b : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have hA : ∀ t : Set Ω, MeasurableSet[m] t →
      μ (t ∩ B ⁻¹' {B0}) = ENNReal.ofReal (Nat.choose n b : ℝ)⁻¹ * μ t := fun t ht ↦ by
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]; exact (hB.2 B0 hB0).2 t ht
  have h1 := integral_restrict_eq_smul_of_cond_measure hm (inv_nonneg.mpr hpos.le) hA
    (hf.indicator hs)
  rwa [integral_indicator (hm s hs), Measure.restrict_restrict (hm s hs),
    integral_indicator (hm s hs)] at h1

/-- Total-integral factorization on `B ⁻¹' {B0}` for a conditionally uniform mini-batch. -/
theorem IsCondUniformMiniBatch.integral_preimage {m mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} (hm : m ≤ mΩ) {n b : ℕ} (hbn : b ≤ n)
    {B : Ω → Finset (Fin n)} (hB : IsCondUniformMiniBatch m μ b B)
    {B0 : Finset (Fin n)} (hB0 : B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b)
    {f : Ω → E} (hf : StronglyMeasurable[m] f) :
    ∫ ω in B ⁻¹' {B0}, f ω ∂μ = (Nat.choose n b : ℝ)⁻¹ • ∫ ω, f ω ∂μ := by
  simpa only [Set.univ_inter, Measure.restrict_univ] using
    hB.setIntegral_inter_preimage hm hbn hB0 MeasurableSet.univ hf

/-- Square-integrability of `miniBatchAvg (X · ω) (B ω)` whenever each `X i` is in $L^2$. -/
theorem IsCondUniformMiniBatch.memLp_miniBatchAvg {m mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {μ : Measure Ω} {n b : ℕ} {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B) {X : Fin n → Ω → H} (hX : ∀ i : Fin n, MemLp (X i) 2 μ) :
    MemLp (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) (B ω)) 2 μ := by
  simp_rw [eq_sum_indicator_powersetCard hB.1 (fun B0 ω ↦ miniBatchAvg (fun i ↦ X i ω) B0)]
  exact memLp_finset_sum_fun _ fun B0 hB0 ↦
    (memLp_miniBatchAvg_const hX B0).indicator (hB.2 B0 hB0).1.nullMeasurableSet

/-- Square-integrability of the centered mini-batch error. -/
theorem IsCondUniformMiniBatch.memLp_miniBatchAvg_sub {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure Ω} {n b : ℕ} {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B) {X : Fin n → Ω → H} (hX : ∀ i : Fin n, MemLp (X i) 2 μ) :
    MemLp (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) (B ω) -
      miniBatchAvg (fun i ↦ X i ω) Finset.univ) 2 μ :=
  (hB.memLp_miniBatchAvg hX).sub (memLp_miniBatchAvg_const hX Finset.univ)

/-- Integrability of `miniBatchAvg (X · ω) (B ω)` whenever each `X i` is integrable. -/
theorem IsCondUniformMiniBatch.integrable_miniBatchAvg {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] {μ : Measure Ω} {n b : ℕ} {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B) {X : Fin n → Ω → H}
    (hX : ∀ i : Fin n, Integrable (X i) μ) :
    Integrable (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) (B ω)) μ := by
  simp_rw [eq_sum_indicator_powersetCard hB.1 (fun B0 ω ↦ miniBatchAvg (fun i ↦ X i ω) B0)]
  exact integrable_finset_sum_fun _ fun B0 hB0 ↦
    (integrable_miniBatchAvg_const hX B0).indicator (hB.2 B0 hB0).1

/-- **Conditional expectation of a uniform without-replacement mini-batch average**:
`μ[miniBatchAvg (X ·) B | m] =ᵐ[μ] miniBatchAvg (X ·) univ`. -/
theorem IsCondUniformMiniBatch.condExp_miniBatchAvg {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B) {X : Fin n → Ω → H}
    (hX_sm : ∀ i : Fin n, StronglyMeasurable[m] (X i)) (hX_int : ∀ i : Fin n, Integrable (X i) μ) :
    μ[fun ω ↦ miniBatchAvg (fun i ↦ X i ω) (B ω) | m] =ᵐ[μ]
      fun ω ↦ miniBatchAvg (fun i ↦ X i ω) Finset.univ := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hB.integrable_miniBatchAvg hX_int)
    (fun s _ _ ↦ (integrable_miniBatchAvg_const hX_int Finset.univ).integrableOn) ?_
    (stronglyMeasurable_miniBatchAvg_const hX_sm Finset.univ).aestronglyMeasurable
  intro s hs _
  have hbn' : b ≤ #(Finset.univ : Finset (Fin n)) := by simpa using hbn
  have hsum_int : ∀ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
      IntegrableOn ((B ⁻¹' {B0}).indicator (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) B0)) s μ :=
    fun B0 hB0 ↦ ((integrable_miniBatchAvg_const hX_int B0).indicator (hB.2 B0 hB0).1).integrableOn
  calc ∫ ω in s, miniBatchAvg (fun i ↦ X i ω) Finset.univ ∂μ
      = ∫ ω in s, (Nat.choose n b : ℝ)⁻¹ •
          ∑ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
            miniBatchAvg (fun i ↦ X i ω) B0 ∂μ := by
        refine setIntegral_congr_fun (hm s hs) fun ω _ ↦ ?_
        simpa only [Finset.card_univ, Fintype.card_fin] using
          (miniBatchAvg_powersetCard_eq (S := Finset.univ) hb1 hbn' (fun i ↦ X i ω)).symm
    _ = ∑ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          (Nat.choose n b : ℝ)⁻¹ • ∫ ω in s, miniBatchAvg (fun i ↦ X i ω) B0 ∂μ := by
        rw [integral_smul, integral_finset_sum_fun _ fun B0 _ ↦
          (integrable_miniBatchAvg_const hX_int B0).integrableOn, Finset.smul_sum]
    _ = ∑ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          ∫ ω in s ∩ B ⁻¹' {B0}, miniBatchAvg (fun i ↦ X i ω) B0 ∂μ :=
        Finset.sum_congr rfl fun B0 hB0 ↦
          (hB.setIntegral_inter_preimage hm hbn hB0 hs
            (stronglyMeasurable_miniBatchAvg_const hX_sm B0)).symm
    _ = ∑ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
          ∫ ω in s, (B ⁻¹' {B0}).indicator (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) B0) ω ∂μ :=
        Finset.sum_congr rfl fun B0 hB0 ↦ (setIntegral_indicator (hB.2 B0 hB0).1).symm
    _ = ∫ ω in s, miniBatchAvg (fun i ↦ X i ω) (B ω) ∂μ := by
        rw [← integral_finset_sum_fun _ hsum_int]
        simp_rw [← eq_sum_indicator_powersetCard hB.1 (fun B0 ω ↦ miniBatchAvg (fun i ↦ X i ω) B0)]

/-- Centered form of `condExp_miniBatchAvg`:
`μ[miniBatchAvg (X ·) B - miniBatchAvg (X ·) univ | m] =ᵐ[μ] 0`. -/
theorem IsCondUniformMiniBatch.condExp_miniBatchAvg_sub_eq_zero {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B)
    {X : Fin n → Ω → H} (hX_sm : ∀ i : Fin n, StronglyMeasurable[m] (X i))
    (hX_int : ∀ i : Fin n, Integrable (X i) μ) :
    μ[fun ω ↦ miniBatchAvg (fun i ↦ X i ω) (B ω) -
      miniBatchAvg (fun i ↦ X i ω) Finset.univ | m] =ᵐ[μ] 0 := by
  have havg_sm := stronglyMeasurable_miniBatchAvg_const hX_sm Finset.univ
  have havg_int := integrable_miniBatchAvg_const hX_int Finset.univ
  have hsub := condExp_sub (hB.integrable_miniBatchAvg hX_int) havg_int m
  have hce1 := hB.condExp_miniBatchAvg hm hb1 hbn hX_sm hX_int
  have hce2 := condExp_of_stronglyMeasurable hm havg_sm havg_int
  change μ[(fun ω ↦ miniBatchAvg (fun i ↦ X i ω) (B ω)) -
    (fun ω ↦ miniBatchAvg (fun i ↦ X i ω) Finset.univ) | m] =ᵐ[μ] 0
  filter_upwards [hsub, hce1] with ω hs hc
  rw [hs, Pi.sub_apply, hc, hce2, sub_self, Pi.zero_apply]

/-- **Without-replacement mini-batch variance bound**:
$\mathbb{E}[\|\bar{X}_B - \bar{X}\|^2] \le \frac{1}{nb}\sum_i \mathbb{E}[\|X_i\|^2]
  - \frac{1}{b}\mathbb{E}[\|\bar{X}\|^2]$. -/
theorem IsCondUniformMiniBatch.integral_norm_miniBatchAvg_sub_sq_le {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure Ω} (hm : m ≤ mΩ)
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B)
    {X : Fin n → Ω → H} (hX_sm : ∀ i : Fin n, StronglyMeasurable[m] (X i))
    (hX_L2 : ∀ i : Fin n, MemLp (X i) 2 μ) :
    ∫ ω, ‖miniBatchAvg (fun i ↦ X i ω) (B ω) -
        miniBatchAvg (fun i ↦ X i ω) Finset.univ‖ ^ 2 ∂μ ≤
      ((n : ℝ) * (b : ℝ))⁻¹ * (∑ i : Fin n, ∫ ω, ‖X i ω‖ ^ 2 ∂μ) -
        (b : ℝ)⁻¹ * ∫ ω, ‖miniBatchAvg (fun i ↦ X i ω) Finset.univ‖ ^ 2 ∂μ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hb1.trans hbn)
  have hbn' : b ≤ #(Finset.univ : Finset (Fin n)) := by simpa using hbn
  let D : Finset (Fin n) → Ω → ℝ := fun S ω ↦
    ‖miniBatchAvg (fun i ↦ X i ω) S - miniBatchAvg (fun i ↦ X i ω) Finset.univ‖ ^ 2
  have hD_sm : ∀ S, StronglyMeasurable[m] (D S) := fun S ↦
    ((stronglyMeasurable_miniBatchAvg_const hX_sm S).sub
      (stronglyMeasurable_miniBatchAvg_const hX_sm Finset.univ)).norm.pow 2
  have hD_int : ∀ S, Integrable (D S) μ := fun S ↦
    ((memLp_miniBatchAvg_const hX_L2 S).sub
      (memLp_miniBatchAvg_const hX_L2 Finset.univ)).norm.integrable_sq
  have hXi_int : ∀ i : Fin n, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ :=
    fun i ↦ (hX_L2 i).norm.integrable_sq
  have hbar_int : Integrable (fun ω ↦ ‖miniBatchAvg (fun i ↦ X i ω) Finset.univ‖ ^ 2) μ :=
    (memLp_miniBatchAvg_const hX_L2 Finset.univ).norm.integrable_sq
  have hstep1 : ∫ ω, D (B ω) ω ∂μ =
      ∫ ω, (Nat.choose n b : ℝ)⁻¹ *
        ∑ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b, D B0 ω ∂μ := by
    calc ∫ ω, D (B ω) ω ∂μ
        = ∑ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
            ∫ ω, (B ⁻¹' {B0}).indicator (D B0) ω ∂μ := by
          simp_rw [eq_sum_indicator_powersetCard hB.1 D]
          exact integral_finset_sum_fun _ fun B0 hB0 ↦ (hD_int B0).indicator (hB.2 B0 hB0).1
      _ = ∑ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
            (Nat.choose n b : ℝ)⁻¹ * ∫ ω, D B0 ω ∂μ :=
          Finset.sum_congr rfl fun B0 hB0 ↦ by
            rw [integral_indicator (hB.2 B0 hB0).1]
            simpa only [smul_eq_mul] using hB.integral_preimage hm hbn hB0 (hD_sm B0)
      _ = ∫ ω, (Nat.choose n b : ℝ)⁻¹ *
            ∑ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b, D B0 ω ∂μ := by
          rw [← Finset.mul_sum, integral_const_mul, integral_finset_sum_fun _ fun B0 _ ↦ hD_int B0]
  have hint_lhs : Integrable (fun ω ↦ (Nat.choose n b : ℝ)⁻¹ *
      ∑ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b, D B0 ω) μ :=
    (integrable_finset_sum_fun _ fun B0 _ ↦ hD_int B0).const_mul _
  have hint_r1 : Integrable (fun ω ↦ ((n : ℝ) * (b : ℝ))⁻¹ * ∑ i : Fin n, ‖X i ω‖ ^ 2) μ :=
    (integrable_finset_sum_fun _ fun i _ ↦ hXi_int i).const_mul _
  have hint_r2 : Integrable (fun ω ↦
      (b : ℝ)⁻¹ * ‖miniBatchAvg (fun i ↦ X i ω) Finset.univ‖ ^ 2) μ := hbar_int.const_mul _
  have hint_rhs : Integrable (fun ω ↦
      ((n : ℝ) * (b : ℝ))⁻¹ * (∑ i : Fin n, ‖X i ω‖ ^ 2) -
        (b : ℝ)⁻¹ * ‖miniBatchAvg (fun i ↦ X i ω) Finset.univ‖ ^ 2) μ := hint_r1.sub hint_r2
  change ∫ ω, D (B ω) ω ∂μ ≤ _
  rw [hstep1]
  have hmono := integral_mono hint_lhs hint_rhs fun ω ↦ by
    have hvar := inv_choose_mul_sum_powersetCard_norm_miniBatchAvg_sub_sq_le
      (S := Finset.univ) hb1 hbn' (fun i ↦ X i ω)
    have hpyth := sum_norm_sub_miniBatchAvg_sq_eq (Finset.univ : Finset (Fin n)) (fun i ↦ X i ω)
    simp only [Finset.card_univ, Fintype.card_fin] at hvar hpyth
    rw [hpyth] at hvar
    refine hvar.trans_eq ?_
    field_simp [hn_pos.ne']
  refine hmono.trans_eq ?_
  rw [integral_sub hint_r1 hint_r2, integral_const_mul, integral_const_mul,
    integral_finset_sum_fun _ fun i _ ↦ hXi_int i]

/-- Integrability of `if i ∈ B ω then f ω else 0` for a conditionally uniform mini-batch `B`. -/
theorem IsCondUniformMiniBatch.integrable_ite_mem {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n b : ℕ} {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B) (i : Fin n)
    {f : Ω → ℝ} (hf_int : Integrable f μ) :
    Integrable (fun ω ↦ if i ∈ B ω then f ω else 0) μ := by
  classical
  rw [ite_mem_eq_sum_indicator hB.1 i f]
  exact integrable_finset_sum_fun _ fun B0 hB0 ↦
    hf_int.indicator (hB.2 B0 (Finset.mem_filter.mp hB0).1).1

/-- Integrability of `if i ∉ B ω then f ω else 0` for a conditionally uniform mini-batch `B`. -/
theorem IsCondUniformMiniBatch.integrable_ite_not_mem {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {n b : ℕ} {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B) (i : Fin n)
    {f : Ω → ℝ} (hf_int : Integrable f μ) :
    Integrable (fun ω ↦ if i ∉ B ω then f ω else 0) μ := by
  have heq : (fun ω ↦ if i ∉ B ω then f ω else 0) =
      fun ω ↦ f ω - if i ∈ B ω then f ω else 0 := by
    ext ω; by_cases hi : i ∈ B ω <;> simp [hi]
  rw [heq]; exact hf_int.sub (hB.integrable_ite_mem i hf_int)

/-- Single-index membership integration:
`∫ ω, (if i ∈ B ω then f ω else 0) ∂μ = (b / n) * ∫ ω, f ω ∂μ`. -/
theorem IsCondUniformMiniBatch.integral_ite_mem {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ mΩ)
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B) (i : Fin n)
    {f : Ω → ℝ} (hf_sm : StronglyMeasurable[m] f) (hf_int : Integrable f μ) :
    ∫ ω, (if i ∈ B ω then f ω else 0) ∂μ = ((b : ℝ) / (n : ℝ)) * ∫ ω, f ω ∂μ := by
  classical
  let S := ((Finset.univ : Finset (Fin n)).powersetCard b).filter (i ∈ ·)
  have hcard : #S = Nat.choose (n - 1) (b - 1) := by
    have hfilt : S = ((Finset.univ : Finset (Fin n)).powersetCard b).filter ({i} ⊆ ·) := by
      ext B0; simp [S, Finset.singleton_subset_iff]
    rw [hfilt, Finset.card_filter_powersetCard_subset {i} Finset.univ b
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ i)) (by simpa),
      Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
  have hchoose : n * Nat.choose (n - 1) (b - 1) = b * Nat.choose n b := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (b - 1)
    rw [Nat.sub_add_cancel (hb1.trans hbn), Nat.sub_add_cancel hb1] at h; linarith
  have hchooseR : (n : ℝ) * (Nat.choose (n - 1) (b - 1) : ℝ) =
      (b : ℝ) * (Nat.choose n b : ℝ) := by exact_mod_cast hchoose
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_ne : (Nat.choose n b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hbn).ne'
  calc ∫ ω, (if i ∈ B ω then f ω else 0) ∂μ
      = ∑ B0 ∈ S, ∫ ω, (B ⁻¹' {B0}).indicator f ω ∂μ := by
        rw [ite_mem_eq_sum_indicator hB.1 i f, integral_finset_sum_fun _ fun B0 hB0 ↦
          hf_int.indicator (hB.2 B0 (Finset.mem_filter.mp hB0).1).1]
    _ = ∑ B0 ∈ S, (Nat.choose n b : ℝ)⁻¹ * ∫ ω, f ω ∂μ :=
        Finset.sum_congr rfl fun B0 hB0 ↦ by
          rw [integral_indicator (hB.2 B0 (Finset.mem_filter.mp hB0).1).1]
          simpa only [smul_eq_mul] using
            hB.integral_preimage hm hbn (Finset.mem_filter.mp hB0).1 hf_sm
    _ = ((b : ℝ) / (n : ℝ)) * ∫ ω, f ω ∂μ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hcard]
        congr 1; field_simp [hn_ne, hch_ne]; linarith

/-- Single-index non-membership integration:
`∫ ω, (if i ∉ B ω then f ω else 0) ∂μ = (1 - b / n) * ∫ ω, f ω ∂μ`. -/
theorem IsCondUniformMiniBatch.integral_ite_not_mem {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ mΩ)
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B) (i : Fin n)
    {f : Ω → ℝ} (hf_sm : StronglyMeasurable[m] f) (hf_int : Integrable f μ) :
    ∫ ω, (if i ∉ B ω then f ω else 0) ∂μ = (1 - (b : ℝ) / (n : ℝ)) * ∫ ω, f ω ∂μ := by
  have heq : (fun ω ↦ if i ∉ B ω then f ω else 0) =
      fun ω ↦ f ω - if i ∈ B ω then f ω else 0 := by
    ext ω; by_cases hi : i ∈ B ω <;> simp [hi]
  rw [heq, integral_sub hf_int (hB.integrable_ite_mem i hf_int),
    hB.integral_ite_mem hm hb1 hbn i hf_sm hf_int]; ring

/-- Two-branch conditional integration on `i ∈ B ω`:
`∫ ω, (if i ∈ B ω then f ω else g ω) ∂μ = (b / n) * ∫ f + (1 - b / n) * ∫ g`. -/
theorem IsCondUniformMiniBatch.integral_ite_mem_else {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ mΩ)
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {B : Ω → Finset (Fin n)}
    (hB : IsCondUniformMiniBatch m μ b B) (i : Fin n)
    {f g : Ω → ℝ} (hf_sm : StronglyMeasurable[m] f) (hg_sm : StronglyMeasurable[m] g)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) :
    ∫ ω, (if i ∈ B ω then f ω else g ω) ∂μ =
      ((b : ℝ) / (n : ℝ)) * ∫ ω, f ω ∂μ + (1 - (b : ℝ) / (n : ℝ)) * ∫ ω, g ω ∂μ := by
  have heq : (fun ω ↦ if i ∈ B ω then f ω else g ω) =
      fun ω ↦ (if i ∈ B ω then f ω else 0) + (if i ∉ B ω then g ω else 0) := by
    ext ω; by_cases hi : i ∈ B ω <;> simp [hi]
  rw [heq, integral_add (hB.integrable_ite_mem i hf_int) (hB.integrable_ite_not_mem i hg_int),
    hB.integral_ite_mem hm hb1 hbn i hf_sm hf_int,
    hB.integral_ite_not_mem hm hb1 hbn i hg_sm hg_int]

/-- A Boolean random variable `ξ : Ω → Bool` is conditionally Bernoulli(`p`) given a sub-σ-algebra
`m` under `μ` if `p ∈ [0, 1]`, `{ξ = true}` is `mΩ`-measurable, and `ξ` has conditional
probabilities `p` and `1 - p` independent of `m`. -/
def IsCondBernoulli (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (p : ℝ) (ξ : Ω → Bool) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ MeasurableSet[mΩ] (ξ ⁻¹' {true}) ∧
  ∀ s : Set Ω, MeasurableSet[m] s →
    μ (s ∩ ξ ⁻¹' {true}) = ENNReal.ofReal p * μ s ∧
    μ (s ∩ ξ ⁻¹' {false}) = ENNReal.ofReal (1 - p) * μ s

/-- Definitional expansion of `IsCondBernoulli`. -/
theorem isCondBernoulli_def (m : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (p : ℝ) (ξ : Ω → Bool) :
    IsCondBernoulli m μ p ξ ↔
      0 ≤ p ∧ p ≤ 1 ∧ MeasurableSet[mΩ] (ξ ⁻¹' {true}) ∧
      ∀ s : Set Ω, MeasurableSet[m] s →
        μ (s ∩ ξ ⁻¹' {true}) = ENNReal.ofReal p * μ s ∧
        μ (s ∩ ξ ⁻¹' {false}) = ENNReal.ofReal (1 - p) * μ s := by rfl

/-- Characterization of `IsCondBernoulli`. -/
@[simp]
theorem isCondBernoulli_iff {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {p : ℝ} {ξ : Ω → Bool} :
    IsCondBernoulli m μ p ξ ↔
      0 ≤ p ∧ p ≤ 1 ∧ MeasurableSet[mΩ] (ξ ⁻¹' {true}) ∧
      ∀ s : Set Ω, MeasurableSet[m] s →
        μ (s ∩ ξ ⁻¹' {true}) = ENNReal.ofReal p * μ s ∧
        μ (s ∩ ξ ⁻¹' {false}) = ENNReal.ofReal (1 - p) * μ s := by rfl

/-- Conditional Bernoulli integration of a two-branch expression:
`∫ ω, (if ξ ω then f ω else g ω) ∂μ = p * ∫ f + (1 - p) * ∫ g`. -/
theorem IsCondBernoulli.integral_ite {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ mΩ) {p : ℝ} {ξ : Ω → Bool} (hξ : IsCondBernoulli m μ p ξ)
    {f g : Ω → ℝ} (hf_sm : StronglyMeasurable[m] f) (hg_sm : StronglyMeasurable[m] g)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ) :
    ∫ ω, (if ξ ω then f ω else g ω) ∂μ =
      p * ∫ ω, f ω ∂μ + (1 - p) * ∫ ω, g ω ∂μ := by
  have hfalse_meas : MeasurableSet (ξ ⁻¹' {false}) := by
    have : ξ ⁻¹' {false} = (ξ ⁻¹' {true})ᶜ := by ext ω; cases h : ξ ω <;> simp [h]
    rw [this]; exact hξ.2.2.1.compl
  have heq : (fun ω ↦ if ξ ω then f ω else g ω) =
      fun ω ↦ (ξ ⁻¹' {true}).indicator f ω + (ξ ⁻¹' {false}).indicator g ω := by
    ext ω; cases h : ξ ω <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [heq, integral_add (hf_int.indicator hξ.2.2.1) (hg_int.indicator hfalse_meas),
    integral_indicator hξ.2.2.1, integral_indicator hfalse_meas]
  have h1 : ∫ ω in ξ ⁻¹' {true}, f ω ∂μ = p * ∫ ω, f ω ∂μ := by
    simpa only [smul_eq_mul] using integral_restrict_eq_smul_of_cond_measure hm hξ.1
      (fun s hs ↦ (hξ.2.2.2 s hs).1) hf_sm
  have h2 : ∫ ω in ξ ⁻¹' {false}, g ω ∂μ = (1 - p) * ∫ ω, g ω ∂μ := by
    simpa only [smul_eq_mul] using integral_restrict_eq_smul_of_cond_measure hm
      (by linarith [hξ.2.1]) (fun s hs ↦ (hξ.2.2.2 s hs).2) hg_sm
  rw [h1, h2]

end ConditionalSampling

/-! ### Shared Recursion Helpers for SVRG and SAGA -/

section SharedHelpers

variable {Ω H : Type*}

private lemma stronglyMeasurable_seqPrev_of_filtration {mΩ : MeasurableSpace Ω}
    [TopologicalSpace H] {ℱ : Filtration ℕ mΩ} {n : ℕ} {G : Fin n → H → H} {x : ℕ → Ω → H}
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω))) (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℱ k] (fun ω ↦ G i (seqPrev x k ω)) := by
  cases k with
  | zero => simp_rw [seqPrev_zero]; exact hGx_sm 0 i
  | succ k => simp_rw [seqPrev_succ]; exact (hGx_sm k i).mono (ℱ.mono (Nat.le_succ k))

private lemma memLp_seqPrev {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    {μ : Measure Ω} {n : ℕ} {G : Fin n → H → H} {x : ℕ → Ω → H}
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) (k : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ G i (seqPrev x k ω)) 2 μ := by
  cases k with
  | zero => simp_rw [seqPrev_zero]; exact hGx_L2 0 i
  | succ k => simp_rw [seqPrev_succ]; exact hGx_L2 k i

private lemma norm_vr_step_sq_le [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b1 b2 : H) (γ : ℝ) {c : ℝ} (hc : 0 < c) :
    ‖a + (b1 + (-γ) • b2)‖ ^ 2 ≤
      (1 + c) * ‖a‖ ^ 2 + (2 * (1 + c) / c) * ‖b1‖ ^ 2 +
        (2 * (1 + c) * γ ^ 2 / c) * ‖b2‖ ^ 2 := by
  have h1 := norm_add_sq_le_young a (b1 + (-γ) • b2) hc
  have h2 := norm_add_sq_le_two_mul b1 ((-γ) • b2)
  have h3 : ‖(-γ) • b2‖ ^ 2 = γ ^ 2 * ‖b2‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith : (0 : ℝ) ≤ 1 + c) hc.le)
  calc ‖a + (b1 + (-γ) • b2)‖ ^ 2
      ≤ (1 + c) * ‖a‖ ^ 2 + ((1 + c) / c) * ‖b1 + (-γ) • b2‖ ^ 2 := h1
    _ ≤ (1 + c) * ‖a‖ ^ 2 +
          ((1 + c) / c) * (2 * ‖b1‖ ^ 2 + 2 * (γ ^ 2 * ‖b2‖ ^ 2)) := by linarith
    _ = (1 + c) * ‖a‖ ^ 2 + (2 * (1 + c) / c) * ‖b1‖ ^ 2 +
          (2 * (1 + c) * γ ^ 2 / c) * ‖b2‖ ^ 2 := by ring

private lemma integral_norm_vr_step_sq_le {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure Ω}
    {n : ℕ} {G : Fin n → H → H} (γ : ℝ) {c : ℝ} (hc : 0 < c)
    {x : ℕ → Ω → H} (hGx_L2 : ∀ m j, MemLp (fun ω ↦ G j (x m ω)) 2 μ)
    (k : ℕ) (i : Fin n) {Z : Ω → H} (hZ_L2 : MemLp Z 2 μ) :
    ∫ ω, ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • Z ω‖ ^ 2 ∂μ ≤
      (1 + c) * ∫ ω, ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • Z ω‖ ^ 2 ∂μ +
      (2 * (1 + c) / c) * ∫ ω, ‖G i (x (k + 1) ω) - G i (x k ω)‖ ^ 2 ∂μ +
      (2 * (1 + c) * γ ^ 2 / c) * ∫ ω, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2 ∂μ := by
  let fA : Ω → ℝ := fun ω ↦
    (1 + c) * ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • Z ω‖ ^ 2
  let fE : Ω → ℝ := fun ω ↦ (2 * (1 + c) / c) * ‖G i (x (k + 1) ω) - G i (x k ω)‖ ^ 2
  let fF : Ω → ℝ := fun ω ↦
    (2 * (1 + c) * γ ^ 2 / c) * ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2
  have hA : Integrable fA μ :=
    ((((hGx_L2 k i).sub ((memLp_seqPrev hGx_L2 k i).const_smul γ)).sub
      (hZ_L2.const_smul (1 - γ))).norm.integrable_sq).const_mul _
  have hE : Integrable fE μ :=
    (((hGx_L2 (k + 1) i).sub (hGx_L2 k i)).norm.integrable_sq).const_mul _
  have hF : Integrable fF μ :=
    (((hGx_L2 k i).sub (memLp_seqPrev hGx_L2 k i)).norm.integrable_sq).const_mul _
  have hAE : Integrable (fun ω ↦ fA ω + fE ω) μ := hA.add hE
  have hAEF : Integrable (fun ω ↦ fA ω + fE ω + fF ω) μ := hAE.add hF
  have hL : Integrable (fun ω ↦
      ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • Z ω‖ ^ 2) μ :=
    (((hGx_L2 (k + 1) i).sub ((hGx_L2 k i).const_smul γ)).sub
      (hZ_L2.const_smul (1 - γ))).norm.integrable_sq
  have hmono := integral_mono hL hAEF fun ω ↦ by
    have hid : G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • Z ω =
        (G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • Z ω) +
        ((G i (x (k + 1) ω) - G i (x k ω)) +
          (-γ) • (G i (x k ω) - G i (seqPrev x k ω))) := by module
    rw [hid]; exact norm_vr_step_sq_le _ _ _ γ hc
  refine hmono.trans_eq ?_
  rw [integral_add hAE hF, integral_add hA hE]
  simp only [fA, fE, fF, integral_const_mul]

private lemma vr_term_sm {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {G : Fin n → H → H} {x : ℕ → Ω → H} (γ : ℝ)
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    {Z : ℕ → Fin n → Ω → H} (hZ_sm : ∀ k i, StronglyMeasurable[ℱ k] (Z k i)) (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℱ k]
      (fun ω ↦ G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • Z k i ω) :=
  ((hGx_sm k i).sub ((stronglyMeasurable_seqPrev_of_filtration hGx_sm k i).const_smul γ)).sub
    ((hZ_sm k i).const_smul (1 - γ))

private lemma vr_term_L2 {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure Ω} {n : ℕ} {G : Fin n → H → H} {x : ℕ → Ω → H} (γ : ℝ)
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ)
    {Z : ℕ → Fin n → Ω → H} (hZ_L2 : ∀ k i, MemLp (Z k i) 2 μ) (k : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • Z k i ω) 2 μ :=
  ((hGx_L2 k i).sub ((memLp_seqPrev hGx_L2 k i).const_smul γ)).sub ((hZ_L2 k i).const_smul (1 - γ))

private lemma isUnbiasedVREstimator_mono_C {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {n : ℕ} {G : Fin n → H → H} {γ : ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {x Stilde : ℕ → Ω → H} {ρ C Chat C' Chat' : ℝ} {Δ : ℕ → ℝ}
    (h : IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ)
    (hC : C ≤ C') (hChat : Chat ≤ Chat') :
    IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C' Chat' Δ :=
  { hρ_pos := h.hρ_pos, hρ_le := h.hρ_le
    hC_nonneg := h.hC_nonneg.trans hC, hChat_nonneg := h.hChat_nonneg.trans hChat
    hΔ_nonneg := h.hΔ_nonneg, hErr_L2 := h.hErr_L2
    hunbiased := h.hunbiased, hvar := h.hvar
    hrec := fun k ↦ by
      have hUk := avgSqIncrement_nonneg G x μ k
      have hUp : 0 ≤ realSeqPrev (avgSqIncrement G x μ) k := by
        cases k with
        | zero => simp
        | succ k => rw [realSeqPrev_succ]; exact avgSqIncrement_nonneg G x μ k
      nlinarith [h.hrec k, mul_le_mul_of_nonneg_right hC hUk,
        mul_le_mul_of_nonneg_right hChat hUp] }

end SharedHelpers

/-! ### Section 2: Loopless-SVRG Estimator (Lemmas 2.1 and B.1) -/

section SVRG

variable {Ω H : Type*}

/-- The Loopless-SVRG estimator (`eq:SVRG_estimator`) for $S_\gamma^k$:
$\widetilde{S}_\gamma^k = (1 - \gamma)(G w^k - G_{\mathcal{B}_k} w^k)
  + G_{\mathcal{B}_k} x^k - \gamma G_{\mathcal{B}_k} x^{k-1}$. -/
noncomputable def svrgEstimator [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x w : ℕ → Ω → H) (B : ℕ → Ω → Finset (Fin n))
    (k : ℕ) (ω : Ω) : H :=
  (1 - γ) • (finiteSumOp G (w k ω) - miniBatchAvg (fun i ↦ G i (w k ω)) (B k ω)) +
    miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
    γ • miniBatchAvg (fun i ↦ G i (seqPrev x k ω)) (B k ω)

/-- Definitional expansion of `svrgEstimator`. -/
theorem svrgEstimator_def [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x w : ℕ → Ω → H) (B : ℕ → Ω → Finset (Fin n)) :
    svrgEstimator G γ x w B = fun k ω ↦
      (1 - γ) • (finiteSumOp G (w k ω) - miniBatchAvg (fun i ↦ G i (w k ω)) (B k ω)) +
        miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
        γ • miniBatchAvg (fun i ↦ G i (seqPrev x k ω)) (B k ω) := by rfl

/-- Pointwise evaluation of `svrgEstimator`. -/
@[simp]
theorem svrgEstimator_apply [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x w : ℕ → Ω → H) (B : ℕ → Ω → Finset (Fin n))
    (k : ℕ) (ω : Ω) :
    svrgEstimator G γ x w B k ω =
      (1 - γ) • (finiteSumOp G (w k ω) - miniBatchAvg (fun i ↦ G i (w k ω)) (B k ω)) +
        miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
        γ • miniBatchAvg (fun i ↦ G i (seqPrev x k ω)) (B k ω) := by rfl

/-- At `k = 0`, when `w 0 = x 0`, the Loopless-SVRG estimator equals $(1 - \gamma) G x^0$. -/
theorem svrgEstimator_zero [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x w : ℕ → Ω → H) (B : ℕ → Ω → Finset (Fin n))
    (ω : Ω) (hw0 : w 0 ω = x 0 ω) :
    svrgEstimator G γ x w B 0 ω = (1 - γ) • finiteSumOp G (x 0 ω) := by
  rw [svrgEstimator_apply, seqPrev_zero, hw0]; module

/-- Snapshot update rule (`eq:SG_estimator_w`) for Loopless-SVRG. -/
def svrgSnapshotUpdate (x w : ℕ → Ω → H) (ξ : ℕ → Ω → Bool) : Prop :=
  (∀ ω, w 0 ω = x 0 ω) ∧ ∀ k ω, w (k + 1) ω = if ξ k ω then x k ω else w k ω

/-- Definitional expansion of `svrgSnapshotUpdate`. -/
theorem svrgSnapshotUpdate_def (x w : ℕ → Ω → H) (ξ : ℕ → Ω → Bool) :
    svrgSnapshotUpdate x w ξ ↔
      (∀ ω, w 0 ω = x 0 ω) ∧ ∀ k ω, w (k + 1) ω = if ξ k ω then x k ω else w k ω := by rfl

/-- Characterization of `svrgSnapshotUpdate`. -/
@[simp]
theorem svrgSnapshotUpdate_iff {x w : ℕ → Ω → H} {ξ : ℕ → Ω → Bool} :
    svrgSnapshotUpdate x w ξ ↔
      (∀ ω, w 0 ω = x 0 ω) ∧ ∀ k ω, w (k + 1) ω = if ξ k ω then x k ω else w k ω := by rfl

/-- Variance-control sequence (`eq:Deltak_quantity_full`) for Loopless-SVRG. -/
noncomputable def svrgDelta {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H] [Module ℝ H]
    {n : ℕ} (G : Fin n → H → H) (γ : ℝ) (x w : ℕ → Ω → H) (b : ℕ) (μ : Measure Ω) (k : ℕ) : ℝ :=
  ((n : ℝ) * (b : ℝ))⁻¹ *
    ∑ i : Fin n, ∫ ω, ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • G i (w k ω)‖ ^ 2 ∂μ

/-- Definitional expansion of `svrgDelta`. -/
theorem svrgDelta_def {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x w : ℕ → Ω → H) (b : ℕ) (μ : Measure Ω) :
    svrgDelta G γ x w b μ = fun k ↦ ((n : ℝ) * (b : ℝ))⁻¹ * ∑ i : Fin n,
      ∫ ω, ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • G i (w k ω)‖ ^ 2 ∂μ := by rfl

/-- Pointwise evaluation of `svrgDelta`. -/
@[simp]
theorem svrgDelta_apply {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x w : ℕ → Ω → H) (b : ℕ) (μ : Measure Ω) (k : ℕ) :
    svrgDelta G γ x w b μ k = ((n : ℝ) * (b : ℝ))⁻¹ * ∑ i : Fin n,
      ∫ ω, ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • G i (w k ω)‖ ^ 2 ∂μ := by rfl

/-- Nonnegativity of `svrgDelta`. -/
theorem svrgDelta_nonneg {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x w : ℕ → Ω → H) (b : ℕ) (μ : Measure Ω) (k : ℕ) :
    0 ≤ svrgDelta G γ x w b μ k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- At `k = 0`, when `w 0 = x 0`, `svrgDelta` equals `0`. -/
theorem svrgDelta_zero {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x w : ℕ → Ω → H) (b : ℕ) (μ : Measure Ω)
    (hw0 : ∀ ω, w 0 ω = x 0 ω) :
    svrgDelta G γ x w b μ 0 = 0 := by
  rw [svrgDelta_apply]
  have hzero : ∀ i ω, G i (x 0 ω) - γ • G i (seqPrev x 0 ω) - (1 - γ) • G i (w 0 ω) = 0 := by
    intro i ω; rw [seqPrev_zero, hw0 ω]; module
  simp_rw [hzero]; simp

/-- Pointwise error identity for the Loopless-SVRG estimator. -/
theorem svrgEstimator_sub_frq_eq [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x w : ℕ → Ω → H) (B : ℕ → Ω → Finset (Fin n))
    (k : ℕ) (ω : Ω) :
    svrgEstimator G γ x w B k ω - frq (finiteSumOp G) γ x k ω =
      miniBatchAvg (fun i ↦ G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • G i (w k ω))
        (B k ω) -
      miniBatchAvg (fun i ↦ G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • G i (w k ω))
        Finset.univ := by
  simp only [svrgEstimator_apply, frq_apply, miniBatchAvg_sub, miniBatchAvg_smul,
    ← finiteSumOp_eq_miniBatchAvg]; module

private lemma memLp_svrg_snapshot {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    {μ : Measure Ω} {n : ℕ} {G : Fin n → H → H} {x w : ℕ → Ω → H} {ξ : ℕ → Ω → Bool}
    (hw : svrgSnapshotUpdate x w ξ) (hξ_meas : ∀ k, MeasurableSet (ξ k ⁻¹' {true}))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) (k : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ G i (w k ω)) 2 μ := by
  induction k with
  | zero =>
    have heq : (fun ω ↦ G i (w 0 ω)) = fun ω ↦ G i (x 0 ω) := funext fun ω ↦ by rw [hw.1 ω]
    rw [heq]; exact hGx_L2 0 i
  | succ k ih =>
    have hfalse_meas : MeasurableSet (ξ k ⁻¹' {false}) := by
      have : ξ k ⁻¹' {false} = (ξ k ⁻¹' {true})ᶜ := by ext ω; cases h : ξ k ω <;> simp [h]
      rw [this]; exact (hξ_meas k).compl
    have heq : (fun ω ↦ G i (w (k + 1) ω)) =
        (ξ k ⁻¹' {true}).indicator (fun ω ↦ G i (x k ω)) +
        (ξ k ⁻¹' {false}).indicator (fun ω ↦ G i (w k ω)) := by
      ext ω; rw [Pi.add_apply, hw.2 k ω]
      cases h : ξ k ω <;> simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [heq]
    exact ((hGx_L2 k i).indicator (hξ_meas k).nullMeasurableSet).add
      (ih.indicator hfalse_meas.nullMeasurableSet)

/-- Unbiasedness of the Loopless-SVRG estimator (line 1 of `eq:SVRG_variance`). -/
theorem svrgEstimator_condExp_sub_eq_zero {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {G : Fin n → H → H} (γ : ℝ) {ℱ : Filtration ℕ mΩ}
    {x w : ℕ → Ω → H} {B : ℕ → Ω → Finset (Fin n)}
    (hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ b (B k))
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    (hGw_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (w k ω)))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ)
    (hGw_L2 : ∀ k i, MemLp (fun ω ↦ G i (w k ω)) 2 μ) (k : ℕ) :
    μ[fun ω ↦ svrgEstimator G γ x w B k ω - frq (finiteSumOp G) γ x k ω | ℱ k] =ᵐ[μ] 0 := by
  simp_rw [svrgEstimator_sub_frq_eq G γ x w B k]
  exact (hB k).condExp_miniBatchAvg_sub_eq_zero (ℱ.le k) hb1 hbn
    (vr_term_sm γ hGx_sm (Z := fun m i ω ↦ G i (w m ω)) hGw_sm k)
    (fun i ↦ (vr_term_L2 γ hGx_L2 (Z := fun m i ω ↦ G i (w m ω)) hGw_L2 k i).integrable one_le_two)

/-- Sharp variance bound for the Loopless-SVRG estimator (line 2 of `eq:SVRG_variance`). -/
theorem svrgEstimator_variance_le_sharp {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure Ω} {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {G : Fin n → H → H} (γ : ℝ) {ℱ : Filtration ℕ mΩ}
    {x w : ℕ → Ω → H} {B : ℕ → Ω → Finset (Fin n)}
    (hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ b (B k))
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    (hGw_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (w k ω)))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ)
    (hGw_L2 : ∀ k i, MemLp (fun ω ↦ G i (w k ω)) 2 μ) (k : ℕ) :
    ∫ ω, ‖svrgEstimator G γ x w B k ω - frq (finiteSumOp G) γ x k ω‖ ^ 2 ∂μ ≤
      svrgDelta G γ x w b μ k - (b : ℝ)⁻¹ * ∫ ω, ‖finiteSumOp G (x k ω) -
        γ • finiteSumOp G (seqPrev x k ω) - (1 - γ) • finiteSumOp G (w k ω)‖ ^ 2 ∂μ := by
  have hbar : ∀ ω, miniBatchAvg (fun i ↦ G i (x k ω) - γ • G i (seqPrev x k ω) -
      (1 - γ) • G i (w k ω)) Finset.univ = finiteSumOp G (x k ω) -
      γ • finiteSumOp G (seqPrev x k ω) - (1 - γ) • finiteSumOp G (w k ω) := fun ω ↦ by
    simp only [miniBatchAvg_sub, miniBatchAvg_smul, ← finiteSumOp_eq_miniBatchAvg]
  simp_rw [svrgEstimator_sub_frq_eq G γ x w B k]
  simpa only [svrgDelta_apply, hbar] using
    (hB k).integral_norm_miniBatchAvg_sub_sq_le (ℱ.le k) hb1 hbn
      (vr_term_sm γ hGx_sm (Z := fun m i ω ↦ G i (w m ω)) hGw_sm k)
      (vr_term_L2 γ hGx_L2 (Z := fun m i ω ↦ G i (w m ω)) hGw_L2 k)

/-- Variance-reduction recurrence for `svrgDelta` (line 3 of `eq:SVRG_variance`). -/
theorem svrgDelta_recurrence {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure Ω} {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {G : Fin n → H → H} (γ : ℝ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ k, 𝒢 k ≤ mΩ)
    {x w : ℕ → Ω → H} {ξ : ℕ → Ω → Bool}
    (hξ : ∀ k, IsCondBernoulli (𝒢 k) μ p (ξ k)) (hw : svrgSnapshotUpdate x w ξ)
    (hGx_next_sm : ∀ k i, StronglyMeasurable[𝒢 k] (fun ω ↦ G i (x (k + 1) ω)))
    (hGx_sm : ∀ k i, StronglyMeasurable[𝒢 k] (fun ω ↦ G i (x k ω)))
    (hGw_sm : ∀ k i, StronglyMeasurable[𝒢 k] (fun ω ↦ G i (w k ω)))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) (k : ℕ) :
    svrgDelta G γ x w b μ k ≤
      (1 - p / 2) * realSeqPrev (svrgDelta G γ x w b μ) k +
        ((4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p)) * avgSqIncrement G x μ k +
        (2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p)) *
          realSeqPrev (avgSqIncrement G x μ) k := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hb1.trans hbn)
  have hGw_L2 : ∀ m i, MemLp (fun ω ↦ G i (w m ω)) 2 μ :=
    fun m i ↦ memLp_svrg_snapshot hw (fun j ↦ (hξ j).2.2.1) hGx_L2 m i
  cases k with
  | zero =>
    rw [svrgDelta_zero G γ x w b μ hw.1, realSeqPrev_zero, avgSqIncrement_zero, realSeqPrev_zero]
    simp
  | succ k =>
    simp only [realSeqPrev_succ]
    have hsplit_i : ∀ i : Fin n,
        ∫ ω, ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • G i (w (k + 1) ω)‖ ^ 2 ∂μ =
          p * ∫ ω, ‖G i (x (k + 1) ω) - G i (x k ω)‖ ^ 2 ∂μ +
          (1 - p) * ∫ ω, ‖G i (x (k + 1) ω) - γ • G i (x k ω) -
            (1 - γ) • G i (w k ω)‖ ^ 2 ∂μ := fun i ↦ by
      have hite :
          (fun ω ↦ ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • G i (w (k + 1) ω)‖ ^ 2) =
          fun ω ↦ if ξ k ω then ‖G i (x (k + 1) ω) - G i (x k ω)‖ ^ 2
            else ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • G i (w k ω)‖ ^ 2 := by
        ext ω; rw [hw.2 k ω]
        cases ξ k ω
        · simp
        · simp only [↓reduceIte]; congr 2; module
      rw [hite]
      exact (hξ k).integral_ite (h𝒢 k)
        (((hGx_next_sm k i).sub (hGx_sm k i)).norm.pow 2)
        ((((hGx_next_sm k i).sub ((hGx_sm k i).const_smul γ)).sub
          ((hGw_sm k i).const_smul (1 - γ))).norm.pow 2)
        ((hGx_L2 (k + 1) i).sub (hGx_L2 k i)).norm.integrable_sq
        ((((hGx_L2 (k + 1) i).sub ((hGx_L2 k i).const_smul γ)).sub
          ((hGw_L2 k i).const_smul (1 - γ))).norm.integrable_sq)
    rcases eq_or_lt_of_le hp1 with rfl | hp_lt
    · have hΔ : svrgDelta G γ x w b μ (k + 1) = (b : ℝ)⁻¹ * avgSqIncrement G x μ (k + 1) := by
        rw [svrgDelta_apply, avgSqIncrement_apply]
        simp only [seqPrev_succ, hsplit_i, one_mul, sub_self, zero_mul, add_zero]; ring
      have h1 : (4 - 6 * (1 : ℝ) + 3 * (1 : ℝ) ^ 2) / ((b : ℝ) * 1) = (b : ℝ)⁻¹ := by
        field_simp [hb_pos.ne']; ring
      have h2 : 2 * γ ^ 2 * (2 - 3 * (1 : ℝ) + (1 : ℝ) ^ 2) / ((b : ℝ) * 1) = 0 := by ring
      rw [hΔ, h1, h2, zero_mul, add_zero]
      linarith [mul_nonneg (show (0 : ℝ) ≤ 1 - 1 / 2 by norm_num) (svrgDelta_nonneg G γ x w b μ k)]
    · have h1p : 0 < 1 - p := by linarith
      let c : ℝ := p / (2 * (1 - p))
      have hc : 0 < c := by positivity
      have hc1 : (1 - p) * (1 + c) = 1 - p / 2 := by dsimp only [c]; field_simp [h1p.ne']; ring
      have hc2 : p + (1 - p) * (2 * (1 + c) / c) = (4 - 6 * p + 3 * p ^ 2) / p := by
        dsimp only [c]; field_simp [hp0.ne', h1p.ne']; ring
      have hc3 : (1 - p) * (2 * (1 + c) * γ ^ 2 / c) = 2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / p := by
        dsimp only [c]; field_simp [hp0.ne', h1p.ne']; ring
      have hterm_i : ∀ i : Fin n,
          ∫ ω, ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • G i (w (k + 1) ω)‖ ^ 2 ∂μ ≤
            (1 - p / 2) * ∫ ω, ‖G i (x k ω) - γ • G i (seqPrev x k ω) -
              (1 - γ) • G i (w k ω)‖ ^ 2 ∂μ +
            ((4 - 6 * p + 3 * p ^ 2) / p) * ∫ ω, ‖G i (x (k + 1) ω) - G i (x k ω)‖ ^ 2 ∂μ +
            (2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / p) *
              ∫ ω, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2 ∂μ := fun i ↦ by
        rw [hsplit_i i]
        have hle := mul_le_mul_of_nonneg_left
          (integral_norm_vr_step_sq_le γ hc hGx_L2 k i (hGw_L2 k i)) h1p.le
        rw [← hc1, ← hc2, ← hc3]; linarith
      rw [svrgDelta_apply, svrgDelta_apply, avgSqIncrement_apply, avgSqIncrement_apply]
      simp only [seqPrev_succ]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_i i
      refine (mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ ((n : ℝ) * b)⁻¹)).trans_eq
        ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      field_simp [hn_pos.ne', hb_pos.ne', hp0.ne']

/-- **Lemma 2.1 (`le:SVGR_estimator`)**: the Loopless-SVRG estimator satisfies Definition 2.1
(`IsUnbiasedVREstimator`) with $\Delta_k$ given by `svrgDelta`, $\rho = \mathbf{p}/2$,
$C = \frac{4 - 6\mathbf{p} + 3\mathbf{p}^2}{b\mathbf{p}}$, and
$\hat{C} = \frac{2\gamma^2(2 - 3\mathbf{p} + \mathbf{p}^2)}{b\mathbf{p}}$. -/
theorem lemma_2_1_svrg_estimator {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {G : Fin n → H → H} (γ : ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    (hℱ𝒢 : ∀ k, ℱ k ≤ 𝒢 k) (h𝒢 : ∀ k, 𝒢 k ≤ mΩ)
    {x w : ℕ → Ω → H} {B : ℕ → Ω → Finset (Fin n)} {ξ : ℕ → Ω → Bool}
    (hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ b (B k))
    (hξ : ∀ k, IsCondBernoulli (𝒢 k) μ p (ξ k)) (hw : svrgSnapshotUpdate x w ξ)
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    (hGw_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (w k ω)))
    (hGx_next_sm : ∀ k i, StronglyMeasurable[𝒢 k] (fun ω ↦ G i (x (k + 1) ω)))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) :
    IsUnbiasedVREstimator G γ ℱ μ x (svrgEstimator G γ x w B) (p / 2)
      ((4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p))
      (2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p)) (svrgDelta G γ x w b μ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hGw_L2 : ∀ k i, MemLp (fun ω ↦ G i (w k ω)) 2 μ :=
    fun k i ↦ memLp_svrg_snapshot hw (fun j ↦ (hξ j).2.2.1) hGx_L2 k i
  exact
    { hρ_pos := by linarith, hρ_le := by linarith
      hC_nonneg := div_nonneg (by nlinarith [sq_nonneg (p - 1)]) (by positivity)
      hChat_nonneg := div_nonneg
        (by rw [show 2 - 3 * p + p ^ 2 = (2 - p) * (1 - p) by ring]
            exact mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith)))
        (by positivity)
      hΔ_nonneg := svrgDelta_nonneg G γ x w b μ
      hErr_L2 := fun k ↦ by
        simp_rw [svrgEstimator_sub_frq_eq G γ x w B k]
        exact (hB k).memLp_miniBatchAvg_sub
          (vr_term_L2 γ hGx_L2 (Z := fun m i ω ↦ G i (w m ω)) hGw_L2 k)
      hunbiased := svrgEstimator_condExp_sub_eq_zero hb1 hbn γ hB hGx_sm hGw_sm hGx_L2 hGw_L2
      hvar := fun k ↦ by
        have h := svrgEstimator_variance_le_sharp hb1 hbn γ hB hGx_sm hGw_sm hGx_L2 hGw_L2 k
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ)⁻¹)
          (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖finiteSumOp G (x k ω) -
            γ • finiteSumOp G (seqPrev x k ω) - (1 - γ) • finiteSumOp G (w k ω)‖)]
      hrec := svrgDelta_recurrence hb1 hbn γ hp0 hp1 h𝒢 hξ hw hGx_next_sm
        (fun k i ↦ (hGx_sm k i).mono (hℱ𝒢 k)) (fun k i ↦ (hGw_sm k i).mono (hℱ𝒢 k)) hGx_L2 }

/-- **Lemma B.1 (`le:SVGR_estimator_full`)**: full three-line variance characterization
`eq:SVRG_variance` together with the `IsUnbiasedVREstimator` instance using the appendix constant
$\hat{C} = \frac{4\gamma^2(2 - 3\mathbf{p} + \mathbf{p}^2)}{b\mathbf{p}}$. -/
theorem lemma_B1_svrg_estimator_full {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {G : Fin n → H → H} (γ : ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    (hℱ𝒢 : ∀ k, ℱ k ≤ 𝒢 k) (h𝒢 : ∀ k, 𝒢 k ≤ mΩ)
    {x w : ℕ → Ω → H} {B : ℕ → Ω → Finset (Fin n)} {ξ : ℕ → Ω → Bool}
    (hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ b (B k))
    (hξ : ∀ k, IsCondBernoulli (𝒢 k) μ p (ξ k)) (hw : svrgSnapshotUpdate x w ξ)
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    (hGw_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (w k ω)))
    (hGx_next_sm : ∀ k i, StronglyMeasurable[𝒢 k] (fun ω ↦ G i (x (k + 1) ω)))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) :
    (∀ k, μ[fun ω ↦ svrgEstimator G γ x w B k ω - frq (finiteSumOp G) γ x k ω | ℱ k] =ᵐ[μ] 0) ∧
    (∀ k, ∫ ω, ‖svrgEstimator G γ x w B k ω - frq (finiteSumOp G) γ x k ω‖ ^ 2 ∂μ ≤
      svrgDelta G γ x w b μ k - (b : ℝ)⁻¹ * ∫ ω, ‖finiteSumOp G (x k ω) -
        γ • finiteSumOp G (seqPrev x k ω) - (1 - γ) • finiteSumOp G (w k ω)‖ ^ 2 ∂μ) ∧
    (∀ k, svrgDelta G γ x w b μ k ≤
      (1 - p / 2) * realSeqPrev (svrgDelta G γ x w b μ) k +
        ((4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p)) * avgSqIncrement G x μ k +
        (2 * γ ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p)) *
          realSeqPrev (avgSqIncrement G x μ) k) ∧
    IsUnbiasedVREstimator G γ ℱ μ x (svrgEstimator G γ x w B) (p / 2)
      ((4 - 6 * p + 3 * p ^ 2) / ((b : ℝ) * p))
      (4 * γ ^ 2 * (2 - 3 * p + p ^ 2) / ((b : ℝ) * p)) (svrgDelta G γ x w b μ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hGw_L2 : ∀ k i, MemLp (fun ω ↦ G i (w k ω)) 2 μ :=
    fun k i ↦ memLp_svrg_snapshot hw (fun j ↦ (hξ j).2.2.1) hGx_L2 k i
  have h21 := lemma_2_1_svrg_estimator hb1 hbn γ hp0 hp1 hℱ𝒢 h𝒢 hB hξ hw hGx_sm hGw_sm
    hGx_next_sm hGx_L2
  have hfac : 0 ≤ 2 - 3 * p + p ^ 2 := by
    rw [show 2 - 3 * p + p ^ 2 = (2 - p) * (1 - p) by ring]
    exact mul_nonneg (by linarith) (by linarith)
  exact ⟨h21.hunbiased,
    svrgEstimator_variance_le_sharp hb1 hbn γ hB hGx_sm hGw_sm hGx_L2 hGw_L2, h21.hrec,
    isUnbiasedVREstimator_mono_C h21 le_rfl
      (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg γ]) (by positivity))⟩

end SVRG

/-! ### Section 3: SAGA Estimator (Lemmas 2.2, B.2, and Coupled-Batch Repair) -/

section SAGA

variable {Ω H : Type*}

/-- The SAGA estimator (`eq:SAGA_estimator`) for $S_\gamma^k$:
$\widetilde{S}_\gamma^k = G_{\mathcal{B}_k} x^k - \gamma G_{\mathcal{B}_k} x^{k-1}
  - (1 - \gamma) \hat{G}_{\mathcal{B}_k}^k + \frac{1 - \gamma}{n}\sum_{i=1}^n \hat{G}_i^k$. -/
noncomputable def sagaEstimator [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x : ℕ → Ω → H) (table : ℕ → Fin n → Ω → H)
    (B : ℕ → Ω → Finset (Fin n)) (k : ℕ) (ω : Ω) : H :=
  miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
    γ • miniBatchAvg (fun i ↦ G i (seqPrev x k ω)) (B k ω) -
    (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) (B k ω) +
    (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) Finset.univ

/-- Definitional expansion of `sagaEstimator`. -/
theorem sagaEstimator_def [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x : ℕ → Ω → H) (table : ℕ → Fin n → Ω → H)
    (B : ℕ → Ω → Finset (Fin n)) :
    sagaEstimator G γ x table B = fun k ω ↦
      miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
        γ • miniBatchAvg (fun i ↦ G i (seqPrev x k ω)) (B k ω) -
        (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) (B k ω) +
        (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) Finset.univ := by rfl

/-- Pointwise evaluation of `sagaEstimator`. -/
@[simp]
theorem sagaEstimator_apply [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x : ℕ → Ω → H) (table : ℕ → Fin n → Ω → H)
    (B : ℕ → Ω → Finset (Fin n)) (k : ℕ) (ω : Ω) :
    sagaEstimator G γ x table B k ω =
      miniBatchAvg (fun i ↦ G i (x k ω)) (B k ω) -
        γ • miniBatchAvg (fun i ↦ G i (seqPrev x k ω)) (B k ω) -
        (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) (B k ω) +
        (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) Finset.univ := by rfl

/-- At `k = 0`, when `table 0 i = G i (x 0)`, the SAGA estimator equals $(1 - \gamma) G x^0$. -/
theorem sagaEstimator_zero [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x : ℕ → Ω → H) (table : ℕ → Fin n → Ω → H)
    (B : ℕ → Ω → Finset (Fin n)) (ω : Ω) (ht0 : ∀ i, table 0 i ω = G i (x 0 ω)) :
    sagaEstimator G γ x table B 0 ω = (1 - γ) • finiteSumOp G (x 0 ω) := by
  rw [sagaEstimator_apply, seqPrev_zero, finiteSumOp_eq_miniBatchAvg]
  have htab : (fun i ↦ table 0 i ω) = fun i ↦ G i (x 0 ω) := funext ht0
  rw [htab]; module

/-- Table update rule (`eq:SAGA_ref_points`) for SAGA. -/
def sagaTableUpdate {n : ℕ} (G : Fin n → H → H) (x : ℕ → Ω → H)
    (table : ℕ → Fin n → Ω → H) (Bupdate : ℕ → Ω → Finset (Fin n)) : Prop :=
  (∀ i ω, table 0 i ω = G i (x 0 ω)) ∧
  ∀ k i ω, table (k + 1) i ω = if i ∈ Bupdate k ω then G i (x k ω) else table k i ω

/-- Definitional expansion of `sagaTableUpdate`. -/
theorem sagaTableUpdate_def {n : ℕ} (G : Fin n → H → H) (x : ℕ → Ω → H)
    (table : ℕ → Fin n → Ω → H) (Bupdate : ℕ → Ω → Finset (Fin n)) :
    sagaTableUpdate G x table Bupdate ↔
      (∀ i ω, table 0 i ω = G i (x 0 ω)) ∧
      ∀ k i ω, table (k + 1) i ω = if i ∈ Bupdate k ω then G i (x k ω) else table k i ω := by rfl

/-- Characterization of `sagaTableUpdate`. -/
@[simp]
theorem sagaTableUpdate_iff {n : ℕ} {G : Fin n → H → H} {x : ℕ → Ω → H}
    {table : ℕ → Fin n → Ω → H} {Bupdate : ℕ → Ω → Finset (Fin n)} :
    sagaTableUpdate G x table Bupdate ↔
      (∀ i ω, table 0 i ω = G i (x 0 ω)) ∧
      ∀ k i ω, table (k + 1) i ω = if i ∈ Bupdate k ω then G i (x k ω) else table k i ω := by rfl

/-- Variance-control sequence (`eq:Deltak_hat_quantity_full`) for SAGA. -/
noncomputable def sagaDelta {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H] [Module ℝ H]
    {n : ℕ} (G : Fin n → H → H) (γ : ℝ) (x : ℕ → Ω → H) (table : ℕ → Fin n → Ω → H)
    (b : ℕ) (μ : Measure Ω) (k : ℕ) : ℝ :=
  ((n : ℝ) * (b : ℝ))⁻¹ *
    ∑ i : Fin n, ∫ ω, ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • table k i ω‖ ^ 2 ∂μ

/-- Definitional expansion of `sagaDelta`. -/
theorem sagaDelta_def {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x : ℕ → Ω → H) (table : ℕ → Fin n → Ω → H)
    (b : ℕ) (μ : Measure Ω) :
    sagaDelta G γ x table b μ = fun k ↦ ((n : ℝ) * (b : ℝ))⁻¹ * ∑ i : Fin n,
      ∫ ω, ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • table k i ω‖ ^ 2 ∂μ := by rfl

/-- Pointwise evaluation of `sagaDelta`. -/
@[simp]
theorem sagaDelta_apply {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x : ℕ → Ω → H) (table : ℕ → Fin n → Ω → H)
    (b : ℕ) (μ : Measure Ω) (k : ℕ) :
    sagaDelta G γ x table b μ k = ((n : ℝ) * (b : ℝ))⁻¹ * ∑ i : Fin n,
      ∫ ω, ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • table k i ω‖ ^ 2 ∂μ := by rfl

/-- Nonnegativity of `sagaDelta`. -/
theorem sagaDelta_nonneg {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x : ℕ → Ω → H) (table : ℕ → Fin n → Ω → H)
    (b : ℕ) (μ : Measure Ω) (k : ℕ) :
    0 ≤ sagaDelta G γ x table b μ k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)

/-- At `k = 0`, when `table 0 i = G i (x 0)`, `sagaDelta` equals `0`. -/
theorem sagaDelta_zero {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x : ℕ → Ω → H) (table : ℕ → Fin n → Ω → H)
    (b : ℕ) (μ : Measure Ω) (ht0 : ∀ i ω, table 0 i ω = G i (x 0 ω)) :
    sagaDelta G γ x table b μ 0 = 0 := by
  rw [sagaDelta_apply]
  have hzero : ∀ i ω, G i (x 0 ω) - γ • G i (seqPrev x 0 ω) - (1 - γ) • table 0 i ω = 0 := by
    intro i ω; rw [seqPrev_zero, ht0 i ω]; module
  simp_rw [hzero]; simp

/-- Pointwise error identity for the SAGA estimator. -/
theorem sagaEstimator_sub_frq_eq [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (γ : ℝ) (x : ℕ → Ω → H) (table : ℕ → Fin n → Ω → H)
    (B : ℕ → Ω → Finset (Fin n)) (k : ℕ) (ω : Ω) :
    sagaEstimator G γ x table B k ω - frq (finiteSumOp G) γ x k ω =
      miniBatchAvg (fun i ↦ G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • table k i ω)
        (B k ω) -
      miniBatchAvg (fun i ↦ G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • table k i ω)
        Finset.univ := by
  simp only [sagaEstimator_apply, frq_apply, miniBatchAvg_sub, miniBatchAvg_smul,
    ← finiteSumOp_eq_miniBatchAvg]; module

private lemma memLp_saga_table {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    {μ : Measure Ω} {n b : ℕ} {G : Fin n → H → H} {x : ℕ → Ω → H}
    {table : ℕ → Fin n → Ω → H} {Bupdate : ℕ → Ω → Finset (Fin n)}
    (htab : sagaTableUpdate G x table Bupdate)
    (hB_meas : ∀ k, (∀ ω, Bupdate k ω ∈ (Finset.univ : Finset (Fin n)).powersetCard b) ∧
      ∀ B0 ∈ (Finset.univ : Finset (Fin n)).powersetCard b,
        MeasurableSet (Bupdate k ⁻¹' {B0}))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) (k : ℕ) (i : Fin n) :
    MemLp (table k i) 2 μ := by
  classical
  induction k with
  | zero =>
    have heq : table 0 i = fun ω ↦ G i (x 0 ω) := funext fun ω ↦ htab.1 i ω
    rw [heq]; exact hGx_L2 0 i
  | succ k ih =>
    have hmem_meas : MeasurableSet {ω | i ∈ Bupdate k ω} := by
      have heq : {ω | i ∈ Bupdate k ω} =
          ⋃ B0 ∈ ((Finset.univ : Finset (Fin n)).powersetCard b).filter (i ∈ ·),
            Bupdate k ⁻¹' {B0} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
          Set.mem_singleton_iff, Finset.mem_filter]
        exact ⟨fun hi ↦ ⟨Bupdate k ω, ⟨(hB_meas k).1 ω, hi⟩, rfl⟩,
          fun ⟨_, ⟨_, hi⟩, h⟩ ↦ h ▸ hi⟩
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun B0 hB0 ↦
        (hB_meas k).2 B0 (Finset.mem_filter.mp hB0).1
    have heq : table (k + 1) i =
        {ω | i ∈ Bupdate k ω}.indicator (fun ω ↦ G i (x k ω)) +
        {ω | i ∈ Bupdate k ω}ᶜ.indicator (table k i) := by
      ext ω; rw [Pi.add_apply, htab.2 k i ω]
      by_cases hi : i ∈ Bupdate k ω <;>
        simp [hi, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [heq]
    exact ((hGx_L2 k i).indicator hmem_meas.nullMeasurableSet).add
      (ih.indicator hmem_meas.compl.nullMeasurableSet)

/-- Unbiasedness of the SAGA estimator (line 1 of `eq:SAGA_variance`). -/
theorem sagaEstimator_condExp_sub_eq_zero {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {G : Fin n → H → H} (γ : ℝ) {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → H} {table : ℕ → Fin n → Ω → H} {B : ℕ → Ω → Finset (Fin n)}
    (hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ b (B k))
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    (htab_sm : ∀ k i, StronglyMeasurable[ℱ k] (table k i))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ)
    (htab_L2 : ∀ k i, MemLp (table k i) 2 μ) (k : ℕ) :
    μ[fun ω ↦ sagaEstimator G γ x table B k ω - frq (finiteSumOp G) γ x k ω | ℱ k] =ᵐ[μ] 0 := by
  simp_rw [sagaEstimator_sub_frq_eq G γ x table B k]
  exact (hB k).condExp_miniBatchAvg_sub_eq_zero (ℱ.le k) hb1 hbn
    (vr_term_sm γ hGx_sm htab_sm k)
    (fun i ↦ (vr_term_L2 γ hGx_L2 htab_L2 k i).integrable one_le_two)

/-- Sharp variance bound for the SAGA estimator (line 2 of `eq:SAGA_variance`). -/
theorem sagaEstimator_variance_le_sharp {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure Ω} {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {G : Fin n → H → H} (γ : ℝ) {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → H} {table : ℕ → Fin n → Ω → H} {B : ℕ → Ω → Finset (Fin n)}
    (hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ b (B k))
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    (htab_sm : ∀ k i, StronglyMeasurable[ℱ k] (table k i))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ)
    (htab_L2 : ∀ k i, MemLp (table k i) 2 μ) (k : ℕ) :
    ∫ ω, ‖sagaEstimator G γ x table B k ω - frq (finiteSumOp G) γ x k ω‖ ^ 2 ∂μ ≤
      sagaDelta G γ x table b μ k - (b : ℝ)⁻¹ * ∫ ω, ‖finiteSumOp G (x k ω) -
        γ • finiteSumOp G (seqPrev x k ω) -
          (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) Finset.univ‖ ^ 2 ∂μ := by
  have hbar : ∀ ω,
      miniBatchAvg (fun i ↦ G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • table k i ω)
        Finset.univ =
      finiteSumOp G (x k ω) - γ • finiteSumOp G (seqPrev x k ω) -
        (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) Finset.univ := fun ω ↦ by
    simp only [miniBatchAvg_sub, miniBatchAvg_smul, ← finiteSumOp_eq_miniBatchAvg]
  simp_rw [sagaEstimator_sub_frq_eq G γ x table B k]
  simpa only [sagaDelta_apply, hbar] using
    (hB k).integral_norm_miniBatchAvg_sub_sq_le (ℱ.le k) hb1 hbn
      (vr_term_sm γ hGx_sm htab_sm k) (vr_term_L2 γ hGx_L2 htab_L2 k)

/-- Variance-reduction recurrence for `sagaDelta` under a decoupled table-update mini-batch
`Bupdate` conditionally uniform given `𝒢 k` (line 3 of `eq:SAGA_variance`). -/
theorem sagaDelta_recurrence {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure Ω} {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {G : Fin n → H → H} (γ : ℝ) {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢 : ∀ k, 𝒢 k ≤ mΩ)
    {x : ℕ → Ω → H} {table : ℕ → Fin n → Ω → H} {Bupdate : ℕ → Ω → Finset (Fin n)}
    (hBupd : ∀ k, IsCondUniformMiniBatch (𝒢 k) μ b (Bupdate k))
    (htab : sagaTableUpdate G x table Bupdate)
    (hGx_next_sm : ∀ k i, StronglyMeasurable[𝒢 k] (fun ω ↦ G i (x (k + 1) ω)))
    (hGx_sm : ∀ k i, StronglyMeasurable[𝒢 k] (fun ω ↦ G i (x k ω)))
    (htab_sm : ∀ k i, StronglyMeasurable[𝒢 k] (table k i))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) (k : ℕ) :
    sagaDelta G γ x table b μ k ≤
      (1 - (b : ℝ) / (2 * (n : ℝ))) * realSeqPrev (sagaDelta G γ x table b μ) k +
        ((2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
          ((n : ℝ) * (b : ℝ) ^ 2)) * avgSqIncrement G x μ k +
        (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 /
          ((n : ℝ) * (b : ℝ) ^ 2)) * realSeqPrev (avgSqIncrement G x μ) k := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hb1.trans hbn)
  have h1bn : 0 ≤ 1 - (b : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]; exact Nat.cast_le.mpr hbn
  have htab_L2 : ∀ m i, MemLp (table m i) 2 μ := fun m i ↦ memLp_saga_table htab
    (fun j ↦ ⟨(hBupd j).1, fun B0 hB0 ↦ ((hBupd j).2 B0 hB0).1⟩) hGx_L2 m i
  cases k with
  | zero =>
    rw [sagaDelta_zero G γ x table b μ htab.1, realSeqPrev_zero, avgSqIncrement_zero,
      realSeqPrev_zero]; simp
  | succ k =>
    simp only [realSeqPrev_succ]
    let c : ℝ := (b : ℝ) / (2 * (n : ℝ))
    have hc : 0 < c := by positivity
    have hsplit_i : ∀ i : Fin n,
        ∫ ω, ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • table (k + 1) i ω‖ ^ 2 ∂μ =
          ((b : ℝ) / (n : ℝ)) * ∫ ω, ‖G i (x (k + 1) ω) - G i (x k ω)‖ ^ 2 ∂μ +
          (1 - (b : ℝ) / (n : ℝ)) *
            ∫ ω, ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • table k i ω‖ ^ 2 ∂μ := by
      intro i
      have hite :
          (fun ω ↦ ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • table (k + 1) i ω‖ ^ 2) =
          fun ω ↦ if i ∈ Bupdate k ω then ‖G i (x (k + 1) ω) - G i (x k ω)‖ ^ 2
            else ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • table k i ω‖ ^ 2 := by
        ext ω; rw [htab.2 k i ω]
        by_cases hi : i ∈ Bupdate k ω
        · simp only [hi, ↓reduceIte]; congr 2; module
        · simp [hi]
      rw [hite]
      exact (hBupd k).integral_ite_mem_else (h𝒢 k) hb1 hbn i
        (((hGx_next_sm k i).sub (hGx_sm k i)).norm.pow 2)
        ((((hGx_next_sm k i).sub ((hGx_sm k i).const_smul γ)).sub
          ((htab_sm k i).const_smul (1 - γ))).norm.pow 2)
        ((hGx_L2 (k + 1) i).sub (hGx_L2 k i)).norm.integrable_sq
        ((((hGx_L2 (k + 1) i).sub ((hGx_L2 k i).const_smul γ)).sub
          ((htab_L2 k i).const_smul (1 - γ))).norm.integrable_sq)
    have hc1 : (1 - (b : ℝ) / (n : ℝ)) * (1 + c) ≤ 1 - (b : ℝ) / (2 * (n : ℝ)) := by
      have hexp : (1 - (b : ℝ) / (n : ℝ)) * (1 + c) =
          1 - (b : ℝ) / (2 * (n : ℝ)) - (b : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2) := by
        dsimp only [c]; field_simp [hn_pos.ne']; ring
      rw [hexp]; linarith [show (0 : ℝ) ≤ (b : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2) by positivity]
    have hc2 : (b : ℝ) / (n : ℝ) + (1 - (b : ℝ) / (n : ℝ)) * (2 * (1 + c) / c) =
        (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
          ((n : ℝ) * (b : ℝ)) := by
      dsimp only [c]; field_simp [hn_pos.ne', hb_pos.ne']; ring
    have hc3 : (1 - (b : ℝ) / (n : ℝ)) * (2 * (1 + c) * γ ^ 2 / c) =
        2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 / ((n : ℝ) * (b : ℝ)) := by
      dsimp only [c]; field_simp [hn_pos.ne', hb_pos.ne']
    have hterm_i : ∀ i : Fin n,
        ∫ ω, ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • table (k + 1) i ω‖ ^ 2 ∂μ ≤
          (1 - (b : ℝ) / (2 * (n : ℝ))) * ∫ ω, ‖G i (x k ω) - γ • G i (seqPrev x k ω) -
            (1 - γ) • table k i ω‖ ^ 2 ∂μ +
          ((2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
            ((n : ℝ) * (b : ℝ))) * ∫ ω, ‖G i (x (k + 1) ω) - G i (x k ω)‖ ^ 2 ∂μ +
          (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 /
            ((n : ℝ) * (b : ℝ))) * ∫ ω, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2 ∂μ := fun i ↦ by
      rw [hsplit_i i]
      have hle := mul_le_mul_of_nonneg_left
        (integral_norm_vr_step_sq_le γ hc hGx_L2 k i (htab_L2 k i)) h1bn
      have hA_le := mul_le_mul_of_nonneg_right hc1 (integral_nonneg (μ := μ) fun ω ↦
        sq_nonneg ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • table k i ω‖)
      rw [← hc2, ← hc3]; linarith
    rw [sagaDelta_apply, sagaDelta_apply, avgSqIncrement_apply, avgSqIncrement_apply]
    simp only [seqPrev_succ]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_i i)
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) * b)⁻¹)).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; field_simp [hn_pos.ne', hb_pos.ne']

/-- **Lemma B.2 (`le:SAGA_estimator_full`)**: full three-line variance characterization
`eq:SAGA_variance` and `IsUnbiasedVREstimator` instance for the SAGA estimator under decoupled
table updates (`Bupdate k` conditionally uniform given `𝒢 k`), with $\rho = \frac{b}{2n}$,
$C = \frac{2(n - b)(2n + b) + b^2}{nb^2}$, and
$\hat{C} = \frac{2(n - b)(2n + b)\gamma^2}{nb^2}$. -/
theorem lemma_B2_saga_estimator_full {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {G : Fin n → H → H} (γ : ℝ)
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} (hℱ𝒢 : ∀ k, ℱ k ≤ 𝒢 k) (h𝒢 : ∀ k, 𝒢 k ≤ mΩ)
    {x : ℕ → Ω → H} {table : ℕ → Fin n → Ω → H} {B Bupdate : ℕ → Ω → Finset (Fin n)}
    (hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ b (B k))
    (hBupd : ∀ k, IsCondUniformMiniBatch (𝒢 k) μ b (Bupdate k))
    (htab : sagaTableUpdate G x table Bupdate)
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    (htab_sm : ∀ k i, StronglyMeasurable[ℱ k] (table k i))
    (hGx_next_sm : ∀ k i, StronglyMeasurable[𝒢 k] (fun ω ↦ G i (x (k + 1) ω)))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) :
    (∀ k, μ[fun ω ↦ sagaEstimator G γ x table B k ω - frq (finiteSumOp G) γ x k ω | ℱ k] =ᵐ[μ] 0) ∧
    (∀ k, ∫ ω, ‖sagaEstimator G γ x table B k ω - frq (finiteSumOp G) γ x k ω‖ ^ 2 ∂μ ≤
      sagaDelta G γ x table b μ k - (b : ℝ)⁻¹ * ∫ ω, ‖finiteSumOp G (x k ω) -
        γ • finiteSumOp G (seqPrev x k ω) -
          (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) Finset.univ‖ ^ 2 ∂μ) ∧
    (∀ k, sagaDelta G γ x table b μ k ≤
      (1 - (b : ℝ) / (2 * (n : ℝ))) * realSeqPrev (sagaDelta G γ x table b μ) k +
        ((2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) /
          ((n : ℝ) * (b : ℝ) ^ 2)) * avgSqIncrement G x μ k +
        (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 /
          ((n : ℝ) * (b : ℝ) ^ 2)) * realSeqPrev (avgSqIncrement G x μ) k) ∧
    IsUnbiasedVREstimator G γ ℱ μ x (sagaEstimator G γ x table B) ((b : ℝ) / (2 * (n : ℝ)))
      ((2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) / ((n : ℝ) * (b : ℝ) ^ 2))
      (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 / ((n : ℝ) * (b : ℝ) ^ 2))
      (sagaDelta G γ x table b μ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hb1.trans hbn)
  have hbnR : (b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hbn
  have hnb : 0 ≤ (n : ℝ) - (b : ℝ) := by linarith
  have htab_L2 : ∀ k i, MemLp (table k i) 2 μ := fun k i ↦ memLp_saga_table htab
    (fun j ↦ ⟨(hBupd j).1, fun B0 hB0 ↦ ((hBupd j).2 B0 hB0).1⟩) hGx_L2 k i
  have hunb := sagaEstimator_condExp_sub_eq_zero hb1 hbn γ hB hGx_sm htab_sm hGx_L2 htab_L2
  have hsharp := sagaEstimator_variance_le_sharp hb1 hbn γ hB hGx_sm htab_sm hGx_L2 htab_L2
  have hrec := sagaDelta_recurrence hb1 hbn γ h𝒢 hBupd htab hGx_next_sm
    (fun k i ↦ (hGx_sm k i).mono (hℱ𝒢 k)) (fun k i ↦ (htab_sm k i).mono (hℱ𝒢 k)) hGx_L2
  refine ⟨hunb, hsharp, hrec,
    { hρ_pos := by positivity, hρ_le := by rw [div_le_one (by positivity)]; linarith
      hC_nonneg := by positivity, hChat_nonneg := by positivity
      hΔ_nonneg := sagaDelta_nonneg G γ x table b μ
      hErr_L2 := fun k ↦ by
        simp_rw [sagaEstimator_sub_frq_eq G γ x table B k]
        exact (hB k).memLp_miniBatchAvg_sub (vr_term_L2 γ hGx_L2 htab_L2 k)
      hunbiased := hunb, hrec := hrec
      hvar := fun k ↦ by
        have h := hsharp k
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ)⁻¹)
          (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖finiteSumOp G (x k ω) -
            γ • finiteSumOp G (seqPrev x k ω) -
            (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) Finset.univ‖)] }⟩

/-- **Lemma 2.2 (`le:SAGA_estimator`)**: corollary of Lemma B.2 with the main-text constants
$C = \frac{2(n - b)(2n + b) + b^2}{nb}$ and
$\hat{C} = \frac{2(n - b)(2n + b)\gamma^2}{nb}$. -/
theorem lemma_2_2_saga_estimator {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {G : Fin n → H → H} (γ : ℝ)
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω} (hℱ𝒢 : ∀ k, ℱ k ≤ 𝒢 k) (h𝒢 : ∀ k, 𝒢 k ≤ mΩ)
    {x : ℕ → Ω → H} {table : ℕ → Fin n → Ω → H} {B Bupdate : ℕ → Ω → Finset (Fin n)}
    (hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ b (B k))
    (hBupd : ∀ k, IsCondUniformMiniBatch (𝒢 k) μ b (Bupdate k))
    (htab : sagaTableUpdate G x table Bupdate)
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    (htab_sm : ∀ k i, StronglyMeasurable[ℱ k] (table k i))
    (hGx_next_sm : ∀ k i, StronglyMeasurable[𝒢 k] (fun ω ↦ G i (x (k + 1) ω)))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) :
    IsUnbiasedVREstimator G γ ℱ μ x (sagaEstimator G γ x table B) ((b : ℝ) / (2 * (n : ℝ)))
      ((2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) + (b : ℝ) ^ 2) / ((n : ℝ) * (b : ℝ)))
      (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 / ((n : ℝ) * (b : ℝ)))
      (sagaDelta G γ x table b μ) := by
  have hb1R : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb1
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hb1.trans hbn)
  have hnb : 0 ≤ (n : ℝ) - (b : ℝ) := by linarith [Nat.cast_le (α := ℝ).mpr hbn]
  have hnb_le : (n : ℝ) * (b : ℝ) ≤ (n : ℝ) * (b : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hn_pos.le
  exact isUnbiasedVREstimator_mono_C
    (lemma_B2_saga_estimator_full hb1 hbn γ hℱ𝒢 h𝒢 hB hBupd htab hGx_sm htab_sm
      hGx_next_sm hGx_L2).2.2.2
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hnb_le)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hnb_le)

/-- **Coupled-batch SAGA recurrence**: when the table update uses the same mini-batch `B k` that
determines `x^{k+1}` (requiring no independence between `x^{k+1}` and `B k`), `sagaDelta`
satisfies the recurrence with $\rho = \frac{b}{2n}$, $C = \frac{4n + 2b}{b^2}$, and
$\hat{C} = \frac{2(n - b)(2n + b)\gamma^2}{nb^2}$. -/
theorem sagaDelta_recurrence_coupled {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure Ω} {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {G : Fin n → H → H} (γ : ℝ) {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → H} {table : ℕ → Fin n → Ω → H} {B : ℕ → Ω → Finset (Fin n)}
    (hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ b (B k)) (htab : sagaTableUpdate G x table B)
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    (htab_sm : ∀ k i, StronglyMeasurable[ℱ k] (table k i))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) (k : ℕ) :
    sagaDelta G γ x table b μ k ≤
      (1 - (b : ℝ) / (2 * (n : ℝ))) * realSeqPrev (sagaDelta G γ x table b μ) k +
        ((4 * (n : ℝ) + 2 * (b : ℝ)) / (b : ℝ) ^ 2) * avgSqIncrement G x μ k +
        (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 /
          ((n : ℝ) * (b : ℝ) ^ 2)) * realSeqPrev (avgSqIncrement G x μ) k := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hb1.trans hbn)
  have htab_L2 : ∀ m i, MemLp (table m i) 2 μ := fun m i ↦ memLp_saga_table htab
    (fun j ↦ ⟨(hB j).1, fun B0 hB0 ↦ ((hB j).2 B0 hB0).1⟩) hGx_L2 m i
  cases k with
  | zero =>
    rw [sagaDelta_zero G γ x table b μ htab.1, realSeqPrev_zero, avgSqIncrement_zero,
      realSeqPrev_zero]; simp
  | succ k =>
    simp only [realSeqPrev_succ]
    let c : ℝ := (b : ℝ) / (2 * (n : ℝ))
    have hc : 0 < c := by positivity
    have hcoeff_ge_one : 1 ≤ 2 * (1 + c) / c := by rw [le_div_iff₀ hc]; linarith
    have hc1 : (1 + c) * (1 - (b : ℝ) / (n : ℝ)) ≤ 1 - (b : ℝ) / (2 * (n : ℝ)) := by
      have hexp : (1 + c) * (1 - (b : ℝ) / (n : ℝ)) =
          1 - (b : ℝ) / (2 * (n : ℝ)) - (b : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2) := by
        dsimp only [c]; field_simp [hn_pos.ne']; ring
      rw [hexp]; linarith [show (0 : ℝ) ≤ (b : ℝ) ^ 2 / (2 * (n : ℝ) ^ 2) by positivity]
    have hc2 : 2 * (1 + c) / c = (4 * (n : ℝ) + 2 * (b : ℝ)) / (b : ℝ) := by
      dsimp only [c]; field_simp [hn_pos.ne', hb_pos.ne']; ring
    have hc3 : (2 * (1 + c) * γ ^ 2 / c) * (1 - (b : ℝ) / (n : ℝ)) =
        2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 / ((n : ℝ) * (b : ℝ)) := by
      dsimp only [c]; field_simp [hn_pos.ne', hb_pos.ne']
    have hterm_i : ∀ i : Fin n,
        ∫ ω, ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • table (k + 1) i ω‖ ^ 2 ∂μ ≤
          (1 - (b : ℝ) / (2 * (n : ℝ))) * ∫ ω, ‖G i (x k ω) - γ • G i (seqPrev x k ω) -
            (1 - γ) • table k i ω‖ ^ 2 ∂μ +
          ((4 * (n : ℝ) + 2 * (b : ℝ)) / (b : ℝ)) *
            ∫ ω, ‖G i (x (k + 1) ω) - G i (x k ω)‖ ^ 2 ∂μ +
          (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 /
            ((n : ℝ) * (b : ℝ))) * ∫ ω, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2 ∂μ := fun i ↦ by
      let A : Ω → ℝ := fun ω ↦ ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • table k i ω‖ ^ 2
      let E : Ω → ℝ := fun ω ↦ ‖G i (x (k + 1) ω) - G i (x k ω)‖ ^ 2
      let F : Ω → ℝ := fun ω ↦ ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2
      have hA_sm : StronglyMeasurable[ℱ k] A := (vr_term_sm γ hGx_sm htab_sm k i).norm.pow 2
      have hF_sm : StronglyMeasurable[ℱ k] F :=
        ((hGx_sm k i).sub (stronglyMeasurable_seqPrev_of_filtration hGx_sm k i)).norm.pow 2
      have hA_int : Integrable A μ := (vr_term_L2 γ hGx_L2 htab_L2 k i).norm.integrable_sq
      have hE_int : Integrable E μ := ((hGx_L2 (k + 1) i).sub (hGx_L2 k i)).norm.integrable_sq
      have hF_int : Integrable F μ :=
        ((hGx_L2 k i).sub (memLp_seqPrev hGx_L2 k i)).norm.integrable_sq
      have hL_int : Integrable (fun ω ↦ ‖G i (x (k + 1) ω) - γ • G i (x k ω) -
          (1 - γ) • table (k + 1) i ω‖ ^ 2) μ :=
        (((hGx_L2 (k + 1) i).sub ((hGx_L2 k i).const_smul γ)).sub
          ((htab_L2 (k + 1) i).const_smul (1 - γ))).norm.integrable_sq
      let fA : Ω → ℝ := fun ω ↦ (1 + c) * (if i ∉ B k ω then A ω else 0)
      let fE : Ω → ℝ := fun ω ↦ (2 * (1 + c) / c) * E ω
      let fF : Ω → ℝ := fun ω ↦ (2 * (1 + c) * γ ^ 2 / c) * (if i ∉ B k ω then F ω else 0)
      have hfA : Integrable fA μ := ((hB k).integrable_ite_not_mem i hA_int).const_mul _
      have hfE : Integrable fE μ := hE_int.const_mul _
      have hfF : Integrable fF μ := ((hB k).integrable_ite_not_mem i hF_int).const_mul _
      have hpt : ∀ ω, ‖G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • table (k + 1) i ω‖ ^ 2 ≤
          fA ω + fE ω + fF ω := fun ω ↦ by
        simp only [fA, fE, fF]; rw [htab.2 k i ω]
        by_cases hi : i ∈ B k ω
        · simp only [hi, ↓reduceIte, not_true_eq_false, mul_zero, zero_add, add_zero]
          rw [show G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • G i (x k ω) =
            G i (x (k + 1) ω) - G i (x k ω) by module]
          nlinarith [show (0 : ℝ) ≤ E ω from sq_nonneg _]
        · simp only [hi, ↓reduceIte, not_false_eq_true]
          rw [show G i (x (k + 1) ω) - γ • G i (x k ω) - (1 - γ) • table k i ω =
            (G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • table k i ω) +
            ((G i (x (k + 1) ω) - G i (x k ω)) +
              (-γ) • (G i (x k ω) - G i (seqPrev x k ω))) by module]
          exact norm_vr_step_sq_le _ _ _ γ hc
      have hfAE : Integrable (fun ω ↦ fA ω + fE ω) μ := hfA.add hfE
      have hmono := integral_mono hL_int (hfAE.add hfF) hpt
      rw [show (fun x ↦ ((fun ω ↦ fA ω + fE ω) + fF) x) = fun x ↦ fA x + fE x + fF x from rfl,
        integral_add hfAE hfF, integral_add hfA hfE] at hmono
      simp only [fA, fE, fF, integral_const_mul,
        (hB k).integral_ite_not_mem (ℱ.le k) hb1 hbn i hA_sm hA_int,
        (hB k).integral_ite_not_mem (ℱ.le k) hb1 hbn i hF_sm hF_int] at hmono
      have hA_le := mul_le_mul_of_nonneg_right hc1 (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg
        ‖G i (x k ω) - γ • G i (seqPrev x k ω) - (1 - γ) • table k i ω‖)
      rw [← hc2, ← hc3]; linarith
    rw [sagaDelta_apply, sagaDelta_apply, avgSqIncrement_apply, avgSqIncrement_apply]
    simp only [seqPrev_succ]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_i i)
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) * b)⁻¹)).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; field_simp [hn_pos.ne', hb_pos.ne']

/-- **Coupled-batch SAGA estimator repair (`lemma_saga_estimator_coupled`)**: when the SAGA table
is updated using the same mini-batch `B k` that forms $\widetilde{S}_\gamma^k$ (so `x^{k+1}` may
depend arbitrarily on `B k`), the estimator satisfies Definition 2.1 (`IsUnbiasedVREstimator`)
with $\rho = \frac{b}{2n}$, $C = \frac{4n + 2b}{b^2}$, and
$\hat{C} = \frac{2(n - b)(2n + b)\gamma^2}{nb^2}$. -/
theorem lemma_saga_estimator_coupled {mΩ : MeasurableSpace Ω} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : Measure Ω} [IsFiniteMeasure μ]
    {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) {G : Fin n → H → H} (γ : ℝ) {ℱ : Filtration ℕ mΩ}
    {x : ℕ → Ω → H} {table : ℕ → Fin n → Ω → H} {B : ℕ → Ω → Finset (Fin n)}
    (hB : ∀ k, IsCondUniformMiniBatch (ℱ k) μ b (B k)) (htab : sagaTableUpdate G x table B)
    (hGx_sm : ∀ k i, StronglyMeasurable[ℱ k] (fun ω ↦ G i (x k ω)))
    (htab_sm : ∀ k i, StronglyMeasurable[ℱ k] (table k i))
    (hGx_L2 : ∀ k i, MemLp (fun ω ↦ G i (x k ω)) 2 μ) :
    IsUnbiasedVREstimator G γ ℱ μ x (sagaEstimator G γ x table B) ((b : ℝ) / (2 * (n : ℝ)))
      ((4 * (n : ℝ) + 2 * (b : ℝ)) / (b : ℝ) ^ 2)
      (2 * ((n : ℝ) - (b : ℝ)) * (2 * (n : ℝ) + (b : ℝ)) * γ ^ 2 / ((n : ℝ) * (b : ℝ) ^ 2))
      (sagaDelta G γ x table b μ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hb1.trans hbn)
  have hbnR : (b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hbn
  have hnb : 0 ≤ (n : ℝ) - (b : ℝ) := by linarith
  have htab_L2 : ∀ k i, MemLp (table k i) 2 μ := fun k i ↦ memLp_saga_table htab
    (fun j ↦ ⟨(hB j).1, fun B0 hB0 ↦ ((hB j).2 B0 hB0).1⟩) hGx_L2 k i
  exact
    { hρ_pos := by positivity, hρ_le := by rw [div_le_one (by positivity)]; linarith
      hC_nonneg := by positivity, hChat_nonneg := by positivity
      hΔ_nonneg := sagaDelta_nonneg G γ x table b μ
      hErr_L2 := fun k ↦ by
        simp_rw [sagaEstimator_sub_frq_eq G γ x table B k]
        exact (hB k).memLp_miniBatchAvg_sub (vr_term_L2 γ hGx_L2 htab_L2 k)
      hunbiased := sagaEstimator_condExp_sub_eq_zero hb1 hbn γ hB hGx_sm htab_sm hGx_L2 htab_L2
      hvar := fun k ↦ by
        have h := sagaEstimator_variance_le_sharp hb1 hbn γ hB hGx_sm htab_sm hGx_L2 htab_L2 k
        linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (b : ℝ)⁻¹)
          (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖finiteSumOp G (x k ω) -
            γ • finiteSumOp G (seqPrev x k ω) -
            (1 - γ) • miniBatchAvg (fun i ↦ table k i ω) Finset.univ‖)]
      hrec := sagaDelta_recurrence_coupled hb1 hbn γ hB htab hGx_sm htab_sm hGx_L2 }

end SAGA

end Papers.arxiv_2406_00937
