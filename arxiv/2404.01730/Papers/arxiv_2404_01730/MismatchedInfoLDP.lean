module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Qiping Yang, Salman Salamatian, Ziteng
   Sun, Ananda Theertha Suresh, Ahmad Beirami, "Asymptotics of Language Model Alignment",
   arXiv:2404.01730 (v1), https://arxiv.org/abs/2404.01730. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01730.MemorylessTypes
public import TauCeti.Probability.LargeDeviations.Contraction

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Large Deviation Principle for Mismatched Information

Formalization of Section 4.2 Definition 7 and Appendix B Theorem 3 (`thm:mismatched-LDP`) of
Yang, Salamatian, Sun, Suresh, and Beirami (arXiv:2404.01730v1):

- Equivalence between the sequential real-valued Large Deviation Principle (Definition 7) and
  `TauCeti.Probability.HasLDP` with a `TauCeti.Probability.IsGoodRateFunction` at speed
  `((n + 1 : ℝ≥0))⁻¹`.
- Continuity, strict antitonicity, endpoint asymptotics (`β → ±∞`), unique inverse `β(t)`, and
  variational Pythagorean identity for the tilted cross-entropy `β ↦ H(T(q, p, β) ‖ q)`.
- Identification of the mismatched information rate function `mismatchedInfoRate` as the Sanov
  contraction rate `TauCeti.Probability.contractedRate` under empirical cross-entropy, yielding
  goodness and the full LDP for mismatched information (Theorem 3) via Sanov's theorem and the
  contraction principle.

## Main declarations

- `Papers.arxiv_2404_01730.SatisfiesSeqRealLDP`,
  `Papers.arxiv_2404_01730.satisfiesSeqRealLDP_iff`,
  `Papers.arxiv_2404_01730.SatisfiesSeqRealLDP.borel_bounds`,
  `Papers.arxiv_2404_01730.satisfiesSeqRealLDP_of_borel_bounds`
- `Papers.arxiv_2404_01730.continuous_crossEntropy_mismatchedTilt`,
  `Papers.arxiv_2404_01730.antitone_crossEntropy_mismatchedTilt`,
  `Papers.arxiv_2404_01730.strictAnti_crossEntropy_mismatchedTiltOfFullSupport`,
  `Papers.arxiv_2404_01730.strictAnti_crossEntropy_mismatchedTilt`,
  `Papers.arxiv_2404_01730.tendsto_mismatchedTilt_atTop`,
  `Papers.arxiv_2404_01730.tendsto_mismatchedTilt_atBot`,
  `Papers.arxiv_2404_01730.tendsto_crossEntropy_mismatchedTilt_atTop`,
  `Papers.arxiv_2404_01730.tendsto_crossEntropy_mismatchedTilt_atBot`,
  `Papers.arxiv_2404_01730.existsUnique_crossEntropy_tiltParameter`,
  `Papers.arxiv_2404_01730.pythagorean_realKL_mismatchedTilt`,
  `Papers.arxiv_2404_01730.crossEntropyTiltParam`
- `Papers.arxiv_2404_01730.crossEntropyOfProbMeasure`,
  `Papers.arxiv_2404_01730.mismatchedInfoRateOfFullSupport`,
  `Papers.arxiv_2404_01730.mismatchedInfoRate`,
  `Papers.arxiv_2404_01730.mismatchedInfoRate_eq_contractedRate`,
  `Papers.arxiv_2404_01730.isGoodRateFunction_mismatchedInfoRate`,
  `Papers.arxiv_2404_01730.mismatched_information_ldp`,
  `Papers.arxiv_2404_01730.mismatched_information_seqLDP`

## Source correspondence

- `main.tex` (arXiv:2404.01730v1):
  - Definition 7 (LDP, L574–582): `SatisfiesSeqRealLDP`, `satisfiesSeqRealLDP_iff`,
    `SatisfiesSeqRealLDP.borel_bounds`, `satisfiesSeqRealLDP_of_borel_bounds`.
  - Figure 1 vertex asymptotics (L559–566):
    `tendsto_mismatchedTilt_atTop`, `tendsto_mismatchedTilt_atBot`.
  - Theorem 3 (mismatched information LDP, L1182–1273):
    `continuous_crossEntropy_mismatchedTilt`, `strictAnti_crossEntropy_mismatchedTilt`,
    `tendsto_crossEntropy_mismatchedTilt_atTop`, `tendsto_crossEntropy_mismatchedTilt_atBot`,
    `existsUnique_crossEntropy_tiltParameter`, `pythagorean_realKL_mismatchedTilt`,
    `mismatchedInfoRate`, `mismatchedInfoRate_eq_contractedRate`,
    `isGoodRateFunction_mismatchedInfoRate`, `mismatched_information_ldp`.

## Formalization notes

None.
-/

public section

open Filter Topology MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2404_01730

/-! ### 1. Definition 7: Sequential real-valued Large Deviation Principle -/

section Definition7

/-- Definition 7 (`main.tex:574-582`): a sequence of real-valued random variables
`{Y_n : n ∈ ℕ}` under probability measures `P_n` satisfies the Large Deviation Principle with good
rate function `J : ℝ → ℝ≥0∞` at speed `1 / (n + 1)` if `J` is lower semicontinuous with compact
sublevel sets and the pushforward laws `(P n).map (Y n)` satisfy `TauCeti.Probability.HasLDP`. -/
def SatisfiesSeqRealLDP {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ℝ) (J : ℝ → ℝ≥0∞) : Prop :=
  TauCeti.Probability.IsGoodRateFunction J ∧
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n ↦ (P n).map (Y n)) J

/-- Unfolding characterization of `SatisfiesSeqRealLDP` into lower semicontinuity, compact
sublevel sets, open lower bounds, and closed upper bounds. -/
lemma satisfiesSeqRealLDP_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (Y : ∀ n, Ω n → ℝ) (J : ℝ → ℝ≥0∞) :
    SatisfiesSeqRealLDP P Y J ↔
      LowerSemicontinuous J ∧
      (∀ α : ℝ≥0∞, α ≠ ∞ → IsCompact {t : ℝ | J t ≤ α}) ∧
      (∀ G : Set ℝ, IsOpen G →
        -((⨅ t ∈ G, J t : ℝ≥0∞) : EReal) ≤
          liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
            ENNReal.log ((P n).map (Y n) G)) atTop) ∧
      (∀ F : Set ℝ, IsClosed F →
        limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log ((P n).map (Y n) F)) atTop ≤
          -((⨅ t ∈ F, J t : ℝ≥0∞) : EReal)) := by
  refine ⟨fun ⟨hG, hL⟩ ↦ ⟨hG.1, hG.2, hL.2, hL.3⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, ⟨h1, h3, h4⟩⟩⟩

/-- Borel-set large deviation sandwich (`main.tex:576-580`): for any Borel set `B : Set ℝ`,
`-inf_{t ∈ interior B} J(t) ≤ liminf (n + 1)⁻¹ log P(Y_n ∈ B)` and
`limsup (n + 1)⁻¹ log P(Y_n ∈ B) ≤ -inf_{t ∈ closure B} J(t)`. -/
theorem SatisfiesSeqRealLDP.borel_bounds {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {Y : ∀ n, Ω n → ℝ} {J : ℝ → ℝ≥0∞}
    (h : SatisfiesSeqRealLDP P Y J) (hY : ∀ n, Measurable (Y n))
    {B : Set ℝ} (hB : MeasurableSet B) :
    -((⨅ t ∈ interior B, J t : ℝ≥0∞) : EReal) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((P n) (Y n ⁻¹' B))) atTop ∧
    limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
      ENNReal.log ((P n) (Y n ⁻¹' B))) atTop ≤
      -((⨅ t ∈ closure B, J t : ℝ≥0∞) : EReal) := by
  have hspd : ∀ n : ℕ, (0 : EReal) ≤ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) :=
    fun n ↦ EReal.coe_nonneg.mpr (((n + 1 : ℝ≥0))⁻¹).coe_nonneg
  refine ⟨?_, ?_⟩
  · refine (h.2.lower_bound (interior B) isOpen_interior).trans (liminf_le_liminf ?_)
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hle : (P n).map (Y n) (interior B) ≤ (P n) (Y n ⁻¹' B) := by
      rw [← Measure.map_apply (hY n) hB]
      exact measure_mono interior_subset
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle) (hspd n)
  · refine (limsup_le_limsup ?_).trans (h.2.upper_bound (closure B) isClosed_closure)
    refine Filter.Eventually.of_forall fun n ↦ ?_
    have hle : (P n) (Y n ⁻¹' B) ≤ (P n).map (Y n) (closure B) := by
      rw [← Measure.map_apply (hY n) hB]
      exact measure_mono subset_closure
    exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle) (hspd n)

/-- Converse of `SatisfiesSeqRealLDP.borel_bounds`: lower semicontinuity, compact sublevel sets,
and the Borel-set sandwich (`main.tex:576-580`) imply `SatisfiesSeqRealLDP`. -/
theorem satisfiesSeqRealLDP_of_borel_bounds {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {Y : ∀ n, Ω n → ℝ} (hY : ∀ n, Measurable (Y n))
    {J : ℝ → ℝ≥0∞} (hlsc : LowerSemicontinuous J)
    (hcomp : ∀ α : ℝ≥0∞, α ≠ ∞ → IsCompact {t : ℝ | J t ≤ α})
    (hborel : ∀ B : Set ℝ, MeasurableSet B →
      -((⨅ t ∈ interior B, J t : ℝ≥0∞) : EReal) ≤
        liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log ((P n) (Y n ⁻¹' B))) atTop ∧
      limsup (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log ((P n) (Y n ⁻¹' B))) atTop ≤
        -((⨅ t ∈ closure B, J t : ℝ≥0∞) : EReal)) :
    SatisfiesSeqRealLDP P Y J := by
  refine ⟨⟨hlsc, hcomp⟩, ⟨hlsc, fun G hG ↦ ?_, fun F hF ↦ ?_⟩⟩
  · have hG' := (hborel G hG.measurableSet).1
    rw [hG.interior_eq] at hG'
    simpa only [Measure.map_apply (hY _) hG.measurableSet] using hG'
  · have hF' := (hborel F hF.measurableSet).2
    rw [hF.closure_eq] at hF'
    simpa only [Measure.map_apply (hY _) hF.measurableSet] using hF'

end Definition7

/-! ### 2. Tilt cross-entropy monotonicity, asymptotics, inverse, and Pythagorean identity -/

section TiltCrossEntropyProperties

/-- Unique maximizer index of `q : PMF (Fin K)` under `InSimplexInterior`. -/
noncomputable def qArgmax {K : ℕ} [NeZero K] {ζ : ℝ} {q : PMF (Fin K)}
    (hq : InSimplexInterior ζ q) : Fin K :=
  Classical.choose hq.existsUnique_argmax

/-- Definitional unfolding of `qArgmax`. -/
lemma qArgmax_def {K : ℕ} [NeZero K] {ζ : ℝ} {q : PMF (Fin K)}
    (hq : InSimplexInterior ζ q) :
    qArgmax hq = Classical.choose hq.existsUnique_argmax := by
  unfold qArgmax; exact (rfl : Classical.choose hq.existsUnique_argmax = _)

/-- Specification of `qArgmax hq`. -/
lemma qArgmax_spec {K : ℕ} [NeZero K] {ζ : ℝ} {q : PMF (Fin K)}
    (hq : InSimplexInterior ζ q) (k : Fin K) (hk : k ≠ qArgmax hq) :
    (q k).toReal < (q (qArgmax hq)).toReal :=
  (Classical.choose_spec hq.existsUnique_argmax).1 k hk

/-- Unique minimizer index of `q : PMF (Fin K)` under `InSimplexInterior`. -/
noncomputable def qArgmin {K : ℕ} [NeZero K] {ζ : ℝ} {q : PMF (Fin K)}
    (hq : InSimplexInterior ζ q) : Fin K :=
  Classical.choose hq.existsUnique_argmin

/-- Definitional unfolding of `qArgmin`. -/
lemma qArgmin_def {K : ℕ} [NeZero K] {ζ : ℝ} {q : PMF (Fin K)}
    (hq : InSimplexInterior ζ q) :
    qArgmin hq = Classical.choose hq.existsUnique_argmin := by
  unfold qArgmin; exact (rfl : Classical.choose hq.existsUnique_argmin = _)

/-- Specification of `qArgmin hq`. -/
lemma qArgmin_spec {K : ℕ} [NeZero K] {ζ : ℝ} {q : PMF (Fin K)}
    (hq : InSimplexInterior ζ q) (k : Fin K) (hk : k ≠ qArgmin hq) :
    (q (qArgmin hq)).toReal < (q k).toReal :=
  (Classical.choose_spec hq.existsUnique_argmin).1 k hk

/-- Endpoint cross-entropy ordering `-log q(kmax) ≤ -log q(kmin)`. -/
lemma neg_log_qArgmax_le_qArgmin {K : ℕ} [NeZero K] {ζ : ℝ} {q : PMF (Fin K)}
    (hq : InSimplexInterior ζ q) :
    -Real.log (q (qArgmax hq)).toReal ≤ -Real.log (q (qArgmin hq)).toReal := by
  rcases eq_or_ne (qArgmin hq) (qArgmax hq) with heq | hne
  · rw [heq]
  · exact (neg_lt_neg (Real.log_lt_log (hq.apply_toReal_pos (qArgmin hq))
      (qArgmax_spec hq (qArgmin hq) hne))).le

/-- Cross-entropy of a Dirac distribution `PMF.pure y₀` against `q`. -/
lemma realCrossEntropy_pure {Y : Type*} [Fintype Y] (y₀ : Y) (q : PMF Y) :
    realCrossEntropy (PMF.pure y₀) q = -Real.log (q y₀).toReal := by
  classical
  rw [realCrossEntropy_def, Finset.sum_eq_single y₀]
  · simp [PMF.pure_apply]
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · intro h; exact (h (Finset.mem_univ y₀)).elim

/-- KL divergence of a Dirac distribution `PMF.pure y₀` against `p`. -/
lemma realKL_pure {Y : Type*} [Fintype Y] (y₀ : Y) (p : PMF Y) :
    realKL (PMF.pure y₀) p = -Real.log (p y₀).toReal := by
  classical
  rw [realKL_def, Finset.sum_eq_single y₀]
  · simp [PMF.pure_apply, Real.log_inv]
  · intro y _ hy; simp [PMF.pure_apply, hy]
  · intro h; exact (h (Finset.mem_univ y₀)).elim

private lemma continuous_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_filter {ι : Type*} {l : Filter ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_mismatchedTilt_apply {Y : Type*} [Fintype Y] [Nonempty Y]
    {p q : PMF Y} (hp : ∀ y : Y, p y ≠ 0) (hq : ∀ y : Y, q y ≠ 0) (y : Y) :
    Continuous (fun β : ℝ ↦ (mismatchedTilt hp hq β y).toReal) := by
  have hZ_cont : Continuous (fun β : ℝ ↦ mismatchedTiltZ q p β) := by
    simp_rw [mismatchedTiltZ_def]
    exact continuous_finset_sum Finset.univ _ fun z _ ↦
      continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl
        (ENNReal.toReal_pos (hq z) (q.apply_ne_top z)).ne')
  have hnum_cont : Continuous (fun β : ℝ ↦ (p y).toReal * (q y).toReal ^ β) :=
    continuous_const.mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl
      (ENNReal.toReal_pos (hq y) (q.apply_ne_top y)).ne')
  simp_rw [mismatchedTilt_apply]
  exact hnum_cont.div hZ_cont fun β ↦ (mismatchedTiltZ_pos hp hq β).ne'

/-- Continuity of `β ↦ H(T(q, p, β) ‖ q)` on `ℝ`. -/
theorem continuous_crossEntropy_mismatchedTilt {K : ℕ} [NeZero K] {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0) :
    Continuous (fun β : ℝ ↦ realCrossEntropy (mismatchedTilt hp hq β) q) := by
  simp_rw [realCrossEntropy_def]
  exact continuous_finset_sum Finset.univ _ fun k _ ↦
    (continuous_mismatchedTilt_apply hp hq k).mul continuous_const

/-- Antitonicity of `β ↦ H(T(q, p, β) ‖ q)` on `ℝ`:
`(β₂ - β₁) * (H(T(q, p, β₁) ‖ q) - H(T(q, p, β₂) ‖ q)) =
D_KL(T(q, p, β₁) ‖ T(q, p, β₂)) + D_KL(T(q, p, β₂) ‖ T(q, p, β₁)) ≥ 0`. -/
theorem antitone_crossEntropy_mismatchedTilt {K : ℕ} [NeZero K] {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0) :
    Antitone (fun β : ℝ ↦ realCrossEntropy (mismatchedTilt hp hq β) q) := by
  intro β₁ β₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · obtain ⟨ϕ₁, hϕ₁⟩ : ∃ ϕ₁, ϕ₁ = mismatchedTilt hp hq β₁ := ⟨_, rfl⟩
    obtain ⟨ϕ₂, hϕ₂⟩ : ∃ ϕ₂, ϕ₂ = mismatchedTilt hp hq β₂ := ⟨_, rfl⟩
    have h1 := realKL_of_ratio_pow (ψ := ϕ₁) (ϕ := ϕ₂) hp hq β₂
      (mismatchedTiltZ q p β₂) (mismatchedTiltZ_pos hp hq β₂)
      (fun k ↦ hϕ₂ ▸ mismatchedTilt_apply hp hq β₂ k)
    have h2 := realKL_of_ratio_pow (ψ := ϕ₂) (ϕ := ϕ₁) hp hq β₁
      (mismatchedTiltZ q p β₁) (mismatchedTiltZ_pos hp hq β₁)
      (fun k ↦ hϕ₁ ▸ mismatchedTilt_apply hp hq β₁ k)
    have hnn₁ : 0 ≤ realKL ϕ₁ ϕ₂ := realKL_nonneg fun k _ ↦
      (ϕ₂.mem_support_iff k).2 (hϕ₂ ▸ mismatchedTilt_apply_ne_zero hp hq β₂ k)
    have hnn₂ : 0 ≤ realKL ϕ₂ ϕ₁ := realKL_nonneg fun k _ ↦
      (ϕ₁.mem_support_iff k).2 (hϕ₁ ▸ mismatchedTilt_apply_ne_zero hp hq β₁ k)
    have hprod : 0 ≤ (β₂ - β₁) * (realCrossEntropy ϕ₁ q - realCrossEntropy ϕ₂ q) := by
      linarith
    have hdiff : 0 ≤ realCrossEntropy ϕ₁ q - realCrossEntropy ϕ₂ q :=
      nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlt)
    dsimp only
    rw [← hϕ₁, ← hϕ₂]
    linarith

/-- Strict antitonicity of `β ↦ H(T(q, p, β) ‖ q)` on `ℝ` whenever `q` takes at least two
distinct values and `p, q` have full support. -/
theorem strictAnti_crossEntropy_mismatchedTiltOfFullSupport {K : ℕ} [NeZero K]
    {p q : PMF (Fin K)} (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0)
    (hq_nc : ∃ k₁ k₂ : Fin K, q k₁ ≠ q k₂) :
    StrictAnti (fun β : ℝ ↦ realCrossEntropy (mismatchedTilt hp hq β) q) := by
  intro β₁ β₂ hlt
  obtain ⟨ϕ₁, hϕ₁⟩ : ∃ ϕ₁, ϕ₁ = mismatchedTilt hp hq β₁ := ⟨_, rfl⟩
  obtain ⟨ϕ₂, hϕ₂⟩ : ∃ ϕ₂, ϕ₂ = mismatchedTilt hp hq β₂ := ⟨_, rfl⟩
  have h1 := realKL_of_ratio_pow (ψ := ϕ₁) (ϕ := ϕ₂) hp hq β₂
    (mismatchedTiltZ q p β₂) (mismatchedTiltZ_pos hp hq β₂)
    (fun k ↦ hϕ₂ ▸ mismatchedTilt_apply hp hq β₂ k)
  have h2 := realKL_of_ratio_pow (ψ := ϕ₂) (ϕ := ϕ₁) hp hq β₁
    (mismatchedTiltZ q p β₁) (mismatchedTiltZ_pos hp hq β₁)
    (fun k ↦ hϕ₁ ▸ mismatchedTilt_apply hp hq β₁ k)
  have hne_pmf : ϕ₁ ≠ ϕ₂ := by
    intro heq
    have h_ratio : ∀ k : Fin K, (q k).toReal ^ (β₁ - β₂) =
        mismatchedTiltZ q p β₁ / mismatchedTiltZ q p β₂ := fun k ↦ by
      have hk := congrArg (fun μ : PMF (Fin K) ↦ (μ k).toReal) heq
      rw [hϕ₁, hϕ₂, mismatchedTilt_apply, mismatchedTilt_apply] at hk
      have hp_pos : 0 < (p k).toReal := ENNReal.toReal_pos (hp k) (p.apply_ne_top k)
      have hq_pos : 0 < (q k).toReal := ENNReal.toReal_pos (hq k) (q.apply_ne_top k)
      have hZ1 : 0 < mismatchedTiltZ q p β₁ := mismatchedTiltZ_pos hp hq β₁
      have hZ2 : 0 < mismatchedTiltZ q p β₂ := mismatchedTiltZ_pos hp hq β₂
      rw [Real.rpow_sub hq_pos]
      field_simp [hp_pos.ne', hZ1.ne', hZ2.ne'] at hk ⊢
      linarith
    obtain ⟨k₁, k₂, hq12⟩ := hq_nc
    have hq_eq : (q k₁).toReal ^ (β₁ - β₂) = (q k₂).toReal ^ (β₁ - β₂) := by
      rw [h_ratio k₁, h_ratio k₂]
    have hq1_pos : 0 < (q k₁).toReal := ENNReal.toReal_pos (hq k₁) (q.apply_ne_top k₁)
    have hq2_pos : 0 < (q k₂).toReal := ENNReal.toReal_pos (hq k₂) (q.apply_ne_top k₂)
    have h_base := (Real.rpow_left_inj hq1_pos.le hq2_pos.le (sub_ne_zero.mpr hlt.ne)).mp hq_eq
    exact hq12 ((ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top k₁) (q.apply_ne_top k₂)).mp h_base)
  have hsub : ϕ₁.support ⊆ ϕ₂.support := fun k _ ↦
    (ϕ₂.mem_support_iff k).2 (hϕ₂ ▸ mismatchedTilt_apply_ne_zero hp hq β₂ k)
  have hpos₁ : 0 < realKL ϕ₁ ϕ₂ := lt_of_le_of_ne (realKL_nonneg hsub)
    (fun h0 ↦ hne_pmf ((realKL_eq_zero_iff hsub).mp h0.symm))
  have hnn₂ : 0 ≤ realKL ϕ₂ ϕ₁ := realKL_nonneg fun k _ ↦
    (ϕ₁.mem_support_iff k).2 (hϕ₁ ▸ mismatchedTilt_apply_ne_zero hp hq β₁ k)
  have hprod : 0 < (β₂ - β₁) * (realCrossEntropy ϕ₁ q - realCrossEntropy ϕ₂ q) := by
    linarith
  have hdiff : 0 < realCrossEntropy ϕ₁ q - realCrossEntropy ϕ₂ q :=
    pos_of_mul_pos_right hprod (sub_nonneg.mpr hlt.le)
  dsimp only
  rw [← hϕ₁, ← hϕ₂]
  linarith

/-- Strict antitonicity of `β ↦ H(T(q, p, β) ‖ q)` on `ℝ` under `InSimplexInterior` for
`2 ≤ K`. -/
theorem strictAnti_crossEntropy_mismatchedTilt {K : ℕ} [NeZero K] (hK : 2 ≤ K) {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) :
    StrictAnti (fun β : ℝ ↦
      realCrossEntropy (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero β) q) := by
  refine strictAnti_crossEntropy_mismatchedTiltOfFullSupport hp.apply_ne_zero hq.apply_ne_zero ?_
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, hq.pairwise_ne _ _ ?_⟩
  simp [Fin.ext_iff]

/-- Pointwise convergence `T(q, p, β)(k) → δ_{kmax}(k)` as `β → +∞` (`fig:simplex`). -/
theorem tendsto_mismatchedTilt_atTop {K : ℕ} [NeZero K] {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    (k : Fin K) :
    Tendsto (fun β : ℝ ↦ (mismatchedTilt hp hq β k).toReal) atTop
      (𝓝 ((PMF.pure kmax k).toReal)) := by
  classical
  have hqmax_pos : 0 < (q kmax).toReal := ENNReal.toReal_pos (hq kmax) (q.apply_ne_top kmax)
  have hpmax_pos : 0 < (p kmax).toReal := ENNReal.toReal_pos (hp kmax) (p.apply_ne_top kmax)
  have hZ_div : Tendsto (fun β : ℝ ↦ mismatchedTiltZ q p β / (q kmax).toReal ^ β) atTop
      (𝓝 (p kmax).toReal) := by
    have hterm : ∀ z : Fin K, Tendsto (fun β : ℝ ↦ ((p z).toReal * (q z).toReal ^ β) /
        (q kmax).toReal ^ β) atTop (𝓝 (if z = kmax then (p kmax).toReal else 0)) := by
      intro z
      by_cases hzy : z = kmax
      · subst hzy
        simp only [↓reduceIte]
        have hconst : (fun β : ℝ ↦ (p z).toReal * (q z).toReal ^ β / (q z).toReal ^ β) =
            fun _ : ℝ ↦ (p z).toReal :=
          funext fun β ↦ mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hqmax_pos β).ne'
        rw [hconst]
        exact tendsto_const_nhds
      · simp only [hzy, ↓reduceIte]
        have hq_pos : 0 < (q z).toReal := ENNReal.toReal_pos (hq z) (q.apply_ne_top z)
        have hpow : Tendsto (fun β : ℝ ↦ ((q z).toReal / (q kmax).toReal) ^ β) atTop (𝓝 0) :=
          tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_nonneg hq_pos.le hqmax_pos.le])
            ((div_lt_one hqmax_pos).2 (hkmax z hzy))
        have hrew : (fun β : ℝ ↦ ((p z).toReal * (q z).toReal ^ β) / (q kmax).toReal ^ β) =
            fun β : ℝ ↦ (p z).toReal * ((q z).toReal / (q kmax).toReal) ^ β := by
          ext β; rw [mul_div_assoc, Real.div_rpow hq_pos.le hqmax_pos.le]
        rw [hrew]
        simpa using tendsto_const_nhds.mul hpow
    have hsum := tendsto_finset_sum_filter Finset.univ _ _ fun z _ ↦ hterm z
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    simpa [mismatchedTiltZ_def, Finset.sum_div] using hsum
  by_cases hk : k = kmax
  · subst hk
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
    have hrew : (fun β : ℝ ↦ (mismatchedTilt hp hq β k).toReal) =
        fun β : ℝ ↦ (p k).toReal / (mismatchedTiltZ q p β / (q k).toReal ^ β) := by
      ext β; rw [mismatchedTilt_apply]
      field_simp [(Real.rpow_pos_of_pos hqmax_pos β).ne']
    rw [hrew]
    have hdiv_lim : Tendsto
        (fun β : ℝ ↦ (p k).toReal / (mismatchedTiltZ q p β / (q k).toReal ^ β))
        atTop (𝓝 ((p k).toReal / (p k).toReal)) :=
      tendsto_const_nhds.div hZ_div hpmax_pos.ne'
    rwa [div_self hpmax_pos.ne'] at hdiv_lim
  · simp only [PMF.pure_apply, hk, ↓reduceIte, ENNReal.toReal_zero]
    have hq_pos : 0 < (q k).toReal := ENNReal.toReal_pos (hq k) (q.apply_ne_top k)
    have hpow : Tendsto (fun β : ℝ ↦ ((q k).toReal / (q kmax).toReal) ^ β) atTop (𝓝 0) :=
      tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_nonneg hq_pos.le hqmax_pos.le])
        ((div_lt_one hqmax_pos).2 (hkmax k hk))
    have hrew : (fun β : ℝ ↦ (mismatchedTilt hp hq β k).toReal) =
        fun β : ℝ ↦ ((p k).toReal * ((q k).toReal / (q kmax).toReal) ^ β) /
          (mismatchedTiltZ q p β / (q kmax).toReal ^ β) := by
      ext β; rw [mismatchedTilt_apply, Real.div_rpow hq_pos.le hqmax_pos.le]
      field_simp [(Real.rpow_pos_of_pos hqmax_pos β).ne']
    rw [hrew]
    have hlim0 : Tendsto (fun β : ℝ ↦ ((p k).toReal * ((q k).toReal / (q kmax).toReal) ^ β) /
        (mismatchedTiltZ q p β / (q kmax).toReal ^ β)) atTop
        (𝓝 (((p k).toReal * 0) / (p kmax).toReal)) :=
      (tendsto_const_nhds.mul hpow).div hZ_div hpmax_pos.ne'
    rwa [mul_zero, zero_div] at hlim0

/-- Pointwise convergence `T(q, p, β)(k) → δ_{kmin}(k)` as `β → -∞`. -/
theorem tendsto_mismatchedTilt_atBot {K : ℕ} [NeZero K] {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0)
    (kmin : Fin K) (hkmin : ∀ k : Fin K, k ≠ kmin → (q kmin).toReal < (q k).toReal)
    (k : Fin K) :
    Tendsto (fun β : ℝ ↦ (mismatchedTilt hp hq β k).toReal) atBot
      (𝓝 ((PMF.pure kmin k).toReal)) := by
  classical
  have hqmin_pos : 0 < (q kmin).toReal := ENNReal.toReal_pos (hq kmin) (q.apply_ne_top kmin)
  have hpmin_pos : 0 < (p kmin).toReal := ENNReal.toReal_pos (hp kmin) (p.apply_ne_top kmin)
  have hZ_div : Tendsto (fun β : ℝ ↦ mismatchedTiltZ q p β / (q kmin).toReal ^ β) atBot
      (𝓝 (p kmin).toReal) := by
    have hterm : ∀ z : Fin K, Tendsto (fun β : ℝ ↦ ((p z).toReal * (q z).toReal ^ β) /
        (q kmin).toReal ^ β) atBot (𝓝 (if z = kmin then (p kmin).toReal else 0)) := by
      intro z
      by_cases hzy : z = kmin
      · subst hzy
        simp only [↓reduceIte]
        have hconst : (fun β : ℝ ↦ (p z).toReal * (q z).toReal ^ β / (q z).toReal ^ β) =
            fun _ : ℝ ↦ (p z).toReal :=
          funext fun β ↦ mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hqmin_pos β).ne'
        rw [hconst]
        exact tendsto_const_nhds
      · simp only [hzy, ↓reduceIte]
        have hq_pos : 0 < (q z).toReal := ENNReal.toReal_pos (hq z) (q.apply_ne_top z)
        have hpow : Tendsto (fun β : ℝ ↦ ((q kmin).toReal / (q z).toReal) ^ (-β)) atBot (𝓝 0) :=
          (tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_nonneg hqmin_pos.le hq_pos.le])
            ((div_lt_one hq_pos).2 (hkmin z hzy))).comp tendsto_neg_atBot_atTop
        have hrew : (fun β : ℝ ↦ ((p z).toReal * (q z).toReal ^ β) / (q kmin).toReal ^ β) =
            fun β : ℝ ↦ (p z).toReal * ((q kmin).toReal / (q z).toReal) ^ (-β) := by
          ext β
          rw [mul_div_assoc, ← Real.div_rpow hq_pos.le hqmin_pos.le,
            ← inv_div (q kmin).toReal (q z).toReal,
            Real.inv_rpow (div_nonneg hqmin_pos.le hq_pos.le),
            ← Real.rpow_neg (div_nonneg hqmin_pos.le hq_pos.le)]
        rw [hrew]
        simpa using tendsto_const_nhds.mul hpow
    have hsum := tendsto_finset_sum_filter Finset.univ _ _ fun z _ ↦ hterm z
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    simpa [mismatchedTiltZ_def, Finset.sum_div] using hsum
  by_cases hk : k = kmin
  · subst hk
    simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one]
    have hrew : (fun β : ℝ ↦ (mismatchedTilt hp hq β k).toReal) =
        fun β : ℝ ↦ (p k).toReal / (mismatchedTiltZ q p β / (q k).toReal ^ β) := by
      ext β; rw [mismatchedTilt_apply]
      field_simp [(Real.rpow_pos_of_pos hqmin_pos β).ne']
    rw [hrew]
    have hdiv_lim : Tendsto
        (fun β : ℝ ↦ (p k).toReal / (mismatchedTiltZ q p β / (q k).toReal ^ β))
        atBot (𝓝 ((p k).toReal / (p k).toReal)) :=
      tendsto_const_nhds.div hZ_div hpmin_pos.ne'
    rwa [div_self hpmin_pos.ne'] at hdiv_lim
  · simp only [PMF.pure_apply, hk, ↓reduceIte, ENNReal.toReal_zero]
    have hq_pos : 0 < (q k).toReal := ENNReal.toReal_pos (hq k) (q.apply_ne_top k)
    have hpow : Tendsto (fun β : ℝ ↦ ((q kmin).toReal / (q k).toReal) ^ (-β)) atBot (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_nonneg hqmin_pos.le hq_pos.le])
        ((div_lt_one hq_pos).2 (hkmin k hk))).comp tendsto_neg_atBot_atTop
    have hrew : (fun β : ℝ ↦ (mismatchedTilt hp hq β k).toReal) =
        fun β : ℝ ↦ ((p k).toReal * ((q kmin).toReal / (q k).toReal) ^ (-β)) /
          (mismatchedTiltZ q p β / (q kmin).toReal ^ β) := by
      ext β
      rw [mismatchedTilt_apply, Real.div_rpow hqmin_pos.le hq_pos.le,
        Real.rpow_neg hqmin_pos.le, Real.rpow_neg hq_pos.le]
      field_simp [(Real.rpow_pos_of_pos hqmin_pos β).ne',
        (Real.rpow_pos_of_pos hq_pos β).ne']
    rw [hrew]
    have hlim0 : Tendsto (fun β : ℝ ↦ ((p k).toReal * ((q kmin).toReal / (q k).toReal) ^ (-β)) /
        (mismatchedTiltZ q p β / (q kmin).toReal ^ β)) atBot
        (𝓝 (((p k).toReal * 0) / (p kmin).toReal)) :=
      (tendsto_const_nhds.mul hpow).div hZ_div hpmin_pos.ne'
    rwa [mul_zero, zero_div] at hlim0

/-- Asymptotic limit `lim_{β → +∞} H(T(q, p, β) ‖ q) = -log q(kmax)`. -/
theorem tendsto_crossEntropy_mismatchedTilt_atTop {K : ℕ} [NeZero K] {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal) :
    Tendsto (fun β : ℝ ↦ realCrossEntropy (mismatchedTilt hp hq β) q) atTop
      (𝓝 (-Real.log (q kmax).toReal)) := by
  rw [← realCrossEntropy_pure kmax q]
  simp_rw [realCrossEntropy_def]
  exact tendsto_finset_sum_filter Finset.univ _ _ fun k _ ↦
    (tendsto_mismatchedTilt_atTop hp hq kmax hkmax k).mul tendsto_const_nhds

/-- Asymptotic limit `lim_{β → -∞} H(T(q, p, β) ‖ q) = -log q(kmin)`. -/
theorem tendsto_crossEntropy_mismatchedTilt_atBot {K : ℕ} [NeZero K] {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0)
    (kmin : Fin K) (hkmin : ∀ k : Fin K, k ≠ kmin → (q kmin).toReal < (q k).toReal) :
    Tendsto (fun β : ℝ ↦ realCrossEntropy (mismatchedTilt hp hq β) q) atBot
      (𝓝 (-Real.log (q kmin).toReal)) := by
  rw [← realCrossEntropy_pure kmin q]
  simp_rw [realCrossEntropy_def]
  exact tendsto_finset_sum_filter Finset.univ _ _ fun k _ ↦
    (tendsto_mismatchedTilt_atBot hp hq kmin hkmin k).mul tendsto_const_nhds

/-- Existence and uniqueness of `β(t) ∈ ℝ` solving `H(T(q, p, β) ‖ q) = t` for every
`t ∈ (-log q(kmax), -log q(kmin))`. -/
theorem existsUnique_crossEntropy_tiltParameter {K : ℕ} [NeZero K] {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    (kmin : Fin K) (hkmin : ∀ k : Fin K, k ≠ kmin → (q kmin).toReal < (q k).toReal)
    {t : ℝ} (ht_lo : -Real.log (q kmax).toReal < t) (ht_hi : t < -Real.log (q kmin).toReal) :
    ∃! β : ℝ, realCrossEntropy (mismatchedTilt hp hq β) q = t := by
  have hk_ne : kmin ≠ kmax := by rintro rfl; linarith
  have hq_nc : ∃ k₁ k₂ : Fin K, q k₁ ≠ q k₂ := ⟨kmin, kmax, fun heq ↦ by
    have h1 := hkmax kmin hk_ne; rw [heq] at h1; exact lt_irrefl _ h1⟩
  have hstrict := strictAnti_crossEntropy_mismatchedTiltOfFullSupport hp hq hq_nc
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    ((tendsto_crossEntropy_mismatchedTilt_atTop hp hq kmax hkmax).eventually (Iio_mem_nhds ht_lo))
  obtain ⟨A, hA⟩ := Filter.eventually_atBot.mp
    ((tendsto_crossEntropy_mismatchedTilt_atBot hp hq kmin hkmin).eventually (Ioi_mem_nhds ht_hi))
  have hmem : t ∈ Set.Icc (realCrossEntropy (mismatchedTilt hp hq (max A B)) q)
      (realCrossEntropy (mismatchedTilt hp hq (min A B)) q) :=
    ⟨(hB (max A B) (le_max_right A B)).le, (hA (min A B) (min_le_left A B)).le⟩
  obtain ⟨β, _, hβ_eq⟩ := intermediate_value_Icc' (min_le_max : min A B ≤ max A B)
    (continuous_crossEntropy_mismatchedTilt hp hq).continuousOn hmem
  exact ⟨β, hβ_eq, fun β' hβ' ↦ hstrict.injective (hβ'.trans hβ_eq.symm)⟩

/-- Variational Pythagorean identity (`main.tex:1258`): whenever `H(ν ‖ q) = H(T(q, p, β) ‖ q)`,
`D_KL(ν ‖ p) = D_KL(ν ‖ T(q, p, β)) + D_KL(T(q, p, β) ‖ p)`. -/
theorem pythagorean_realKL_mismatchedTilt {K : ℕ} [NeZero K] {p q ν : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0) (β : ℝ)
    (hce : realCrossEntropy ν q = realCrossEntropy (mismatchedTilt hp hq β) q) :
    realKL ν p = realKL ν (mismatchedTilt hp hq β) + realKL (mismatchedTilt hp hq β) p := by
  have hid := realKL_of_ratio_pow (ψ := ν) (ϕ := mismatchedTilt hp hq β) hp hq β
    (mismatchedTiltZ q p β) (mismatchedTiltZ_pos hp hq β) (mismatchedTilt_apply hp hq β)
  rw [hce, sub_self, mul_zero, add_zero] at hid
  linarith

/-- The unique tilt parameter `β(t)` solving `H(T(q, p, β) ‖ q) = t` on
`(-log q(kmax), -log q(kmin))` (extended by `0` outside). -/
noncomputable def crossEntropyTiltParam {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : InSimplexInterior ζ q) (t : ℝ) : ℝ := by
  classical
  exact if ht : t ∈ Set.Ioo (-Real.log (q (qArgmax hq)).toReal)
      (-Real.log (q (qArgmin hq)).toReal) then
    Classical.choose (existsUnique_crossEntropy_tiltParameter hp hq.apply_ne_zero
      (qArgmax hq) (qArgmax_spec hq) (qArgmin hq) (qArgmin_spec hq) ht.1 ht.2)
  else 0

/-- Specification of `crossEntropyTiltParam` on `(-log q(kmax), -log q(kmin))`. -/
lemma crossEntropyTiltParam_spec {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : InSimplexInterior ζ q) {t : ℝ}
    (ht_lo : -Real.log (q (qArgmax hq)).toReal < t)
    (ht_hi : t < -Real.log (q (qArgmin hq)).toReal) :
    realCrossEntropy (mismatchedTilt hp hq.apply_ne_zero
      (crossEntropyTiltParam hp hq t)) q = t := by
  classical
  have ht : t ∈ Set.Ioo (-Real.log (q (qArgmax hq)).toReal)
      (-Real.log (q (qArgmin hq)).toReal) := ⟨ht_lo, ht_hi⟩
  unfold crossEntropyTiltParam
  simp only [ht, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_crossEntropy_tiltParameter hp hq.apply_ne_zero
    (qArgmax hq) (qArgmax_spec hq) (qArgmin hq) (qArgmin_spec hq) ht.1 ht.2)).1

/-- Uniqueness of `crossEntropyTiltParam`: any `β` solving `H(T(q, p, β) ‖ q) = t` on
`(-log q(kmax), -log q(kmin))` equals `crossEntropyTiltParam hp hq t`. -/
lemma crossEntropyTiltParam_unique {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : InSimplexInterior ζ q) {t β : ℝ}
    (ht_lo : -Real.log (q (qArgmax hq)).toReal < t)
    (ht_hi : t < -Real.log (q (qArgmin hq)).toReal)
    (hβ : realCrossEntropy (mismatchedTilt hp hq.apply_ne_zero β) q = t) :
    β = crossEntropyTiltParam hp hq t := by
  have hu := (Classical.choose_spec (existsUnique_crossEntropy_tiltParameter hp hq.apply_ne_zero
    (qArgmax hq) (qArgmax_spec hq) (qArgmin hq) (qArgmin_spec hq) ht_lo ht_hi)).2
  exact (hu β hβ).trans (hu _ (crossEntropyTiltParam_spec hp hq ht_lo ht_hi)).symm

end TiltCrossEntropyProperties

/-! ### 3. Mismatched information rate and Theorem 3 (`thm:mismatched-LDP`) -/

section MismatchedInformationLDP

/-- Empirical cross-entropy functional `F_q(ν) = ∑_k -ν({k}) log q(k)` on
`ProbabilityMeasure (Fin K)`. -/
noncomputable def crossEntropyOfProbMeasure {K : ℕ} (q : PMF (Fin K))
    (ν : ProbabilityMeasure (Fin K)) : ℝ :=
  ∑ k : Fin K, -((ν : Measure (Fin K)).real {k}) * Real.log (q k).toReal

/-- Pointwise evaluation of `crossEntropyOfProbMeasure`. -/
@[simp, grind =]
lemma crossEntropyOfProbMeasure_apply {K : ℕ} (q : PMF (Fin K))
    (ν : ProbabilityMeasure (Fin K)) :
    crossEntropyOfProbMeasure q ν =
      ∑ k : Fin K, -((ν : Measure (Fin K)).real {k}) * Real.log (q k).toReal := by
  unfold crossEntropyOfProbMeasure; rfl

private lemma continuous_probMeasure_real_singleton {K : ℕ} (k : Fin K) :
    Continuous (fun ν : ProbabilityMeasure (Fin K) ↦ (ν : Measure (Fin K)).real {k}) := by
  classical
  rw [continuous_iff_continuousAt]
  intro ν
  let f : BoundedContinuousFunction (Fin K) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (fun j : Fin K ↦ if j = k then (1 : ℝ) else 0) 1 (fun j ↦ by split_ifs <;> norm_num)
  have hlim : Tendsto (fun ρ : ProbabilityMeasure (Fin K) ↦ ∫ j, f j ∂(ρ : Measure (Fin K)))
      (𝓝 ν) (𝓝 (∫ j, f j ∂(ν : Measure (Fin K)))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) f
  have heval : ∀ ρ : ProbabilityMeasure (Fin K),
      ∫ j, f j ∂(ρ : Measure (Fin K)) = (ρ : Measure (Fin K)).real {k} := by
    intro ρ
    rw [integral_fintype (μ := (ρ : Measure (Fin K))) Integrable.of_finite,
      Finset.sum_eq_single k]
    · dsimp only [f]
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
      simp only [↓reduceIte, smul_eq_mul, mul_one]
    · intro j _ hjk
      dsimp only [f]
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
      simp [hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [heval] at hlim
  exact hlim

/-- Continuity of `crossEntropyOfProbMeasure q` on `ProbabilityMeasure (Fin K)`. -/
lemma continuous_crossEntropyOfProbMeasure {K : ℕ} (q : PMF (Fin K)) :
    Continuous (crossEntropyOfProbMeasure q) := by
  have hfn : crossEntropyOfProbMeasure q =
      fun ν : ProbabilityMeasure (Fin K) ↦
        ∑ k : Fin K, -((ν : Measure (Fin K)).real {k}) * Real.log (q k).toReal :=
    funext (crossEntropyOfProbMeasure_apply q)
  rw [hfn]
  have hsum : ∀ s : Finset (Fin K), Continuous
      (fun ν : ProbabilityMeasure (Fin K) ↦
        ∑ k ∈ s, -((ν : Measure (Fin K)).real {k}) * Real.log (q k).toReal) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert k s hks ih =>
      simp_rw [Finset.sum_insert hks]
      exact (Continuous.mul (Continuous.neg (continuous_probMeasure_real_singleton k))
        continuous_const).add ih
  exact hsum Finset.univ

/-- Mismatched information rate function `J_0(t)` for full-support `p` and interior `q`. -/
noncomputable def mismatchedInfoRateOfFullSupport {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : ∀ k : Fin K, p k ≠ 0) (hq : InSimplexInterior ζ q) (t : ℝ) :
    ℝ≥0∞ :=
  if t ∈ Set.Ioo (-Real.log (q (qArgmax hq)).toReal) (-Real.log (q (qArgmin hq)).toReal) then
    ENNReal.ofReal
      (realKL (mismatchedTilt hp hq.apply_ne_zero (crossEntropyTiltParam hp hq t)) p)
  else if t = -Real.log (q (qArgmax hq)).toReal then
    ENNReal.ofReal (-Real.log (p (qArgmax hq)).toReal)
  else if t = -Real.log (q (qArgmin hq)).toReal then
    ENNReal.ofReal (-Real.log (p (qArgmin hq)).toReal)
  else
    ⊤

/-- Definitional unfolding of `mismatchedInfoRateOfFullSupport`. -/
lemma mismatchedInfoRateOfFullSupport_def {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : ∀ k : Fin K, p k ≠ 0) (hq : InSimplexInterior ζ q) (t : ℝ) :
    mismatchedInfoRateOfFullSupport hp hq t =
      if t ∈ Set.Ioo (-Real.log (q (qArgmax hq)).toReal) (-Real.log (q (qArgmin hq)).toReal) then
        ENNReal.ofReal
          (realKL (mismatchedTilt hp hq.apply_ne_zero (crossEntropyTiltParam hp hq t)) p)
      else if t = -Real.log (q (qArgmax hq)).toReal then
        ENNReal.ofReal (-Real.log (p (qArgmax hq)).toReal)
      else if t = -Real.log (q (qArgmin hq)).toReal then
        ENNReal.ofReal (-Real.log (p (qArgmin hq)).toReal)
      else
        ⊤ := by
  unfold mismatchedInfoRateOfFullSupport
  exact (rfl : (if t ∈ Set.Ioo (-Real.log (q (qArgmax hq)).toReal)
      (-Real.log (q (qArgmin hq)).toReal) then
      ENNReal.ofReal
        (realKL (mismatchedTilt hp hq.apply_ne_zero (crossEntropyTiltParam hp hq t)) p)
    else if t = -Real.log (q (qArgmax hq)).toReal then
      ENNReal.ofReal (-Real.log (p (qArgmax hq)).toReal)
    else if t = -Real.log (q (qArgmin hq)).toReal then
      ENNReal.ofReal (-Real.log (p (qArgmin hq)).toReal)
    else ⊤) = _)

/-- Mismatched information rate function `J_0(t)` (`eq:J-delta-info`, `main.tex:1186`) under
`hp : InSimplexInterior ζ p` and `hq : InSimplexInterior ζ q`. -/
noncomputable def mismatchedInfoRate {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (t : ℝ) : ℝ≥0∞ :=
  mismatchedInfoRateOfFullSupport hp.apply_ne_zero hq t

/-- Unfolding of `mismatchedInfoRate` in terms of `mismatchedInfoRateOfFullSupport`. -/
lemma mismatchedInfoRate_def {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (t : ℝ) :
    mismatchedInfoRate hp hq t = mismatchedInfoRateOfFullSupport hp.apply_ne_zero hq t := by
  unfold mismatchedInfoRate
  exact (rfl : mismatchedInfoRateOfFullSupport hp.apply_ne_zero hq t = _)

/-- Conversion from `ProbabilityMeasure (Fin K)` to `PMF (Fin K)`. -/
noncomputable def probMeasureToPMF {K : ℕ} (ν : ProbabilityMeasure (Fin K)) :
    PMF (Fin K) :=
  PMF.ofFintype (fun k : Fin K ↦ (ν : Measure (Fin K)) {k}) <| by
    have hsum : ∑ k : Fin K, (ν : Measure (Fin K)) {k} = (ν : Measure (Fin K)) Set.univ := by
      rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
      congr 1; ext k; simp
    rw [hsum, measure_univ]

/-- Pointwise mass of `probMeasureToPMF ν`. -/
@[simp, grind =]
lemma probMeasureToPMF_apply_toReal {K : ℕ} (ν : ProbabilityMeasure (Fin K)) (k : Fin K) :
    (probMeasureToPMF ν k).toReal = (ν : Measure (Fin K)).real {k} := by
  unfold probMeasureToPMF
  rw [PMF.ofFintype_apply, measureReal_def]

/-- Cross-entropy compatibility with `probMeasureToPMF`. -/
lemma crossEntropy_probMeasureToPMF {K : ℕ} (q : PMF (Fin K))
    (ν : ProbabilityMeasure (Fin K)) :
    realCrossEntropy (probMeasureToPMF ν) q = crossEntropyOfProbMeasure q ν := by
  rw [realCrossEntropy_def, crossEntropyOfProbMeasure_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probMeasureToPMF_apply_toReal]; ring

/-- Sanov rate of `p` evaluated at `ν : ProbabilityMeasure (Fin K)`. -/
lemma sanovRate_pmf_eq_ofReal_realKL {K : ℕ} {p : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (ν : ProbabilityMeasure (Fin K)) :
    TauCeti.Probability.sanovRate p.toMeasure.toProbabilityMeasure ν =
      ENNReal.ofReal (realKL (probMeasureToPMF ν) p) := by
  rw [TauCeti.Probability.sanovRate_def, Measure.coe_toProbabilityMeasure]
  have hp' : ∀ k : Fin K, p.toMeasure {k} ≠ 0 := fun k ↦ by
    rw [p.toMeasure_apply_singleton k (measurableSet_singleton k)]; exact hp k
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hp']
  congr 1
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right, realKL_def,
    probMeasureToPMF_apply_toReal, p.toMeasure_apply_singleton _ (measurableSet_singleton _)]

/-- `crossEntropyOfProbMeasure` evaluated at `ϕ.toMeasure.toProbabilityMeasure`. -/
lemma crossEntropyOfProbMeasure_pmf {K : ℕ} (ϕ q : PMF (Fin K)) :
    crossEntropyOfProbMeasure q ϕ.toMeasure.toProbabilityMeasure = realCrossEntropy ϕ q := by
  rw [crossEntropyOfProbMeasure_apply, realCrossEntropy_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.coe_toProbabilityMeasure, measureReal_def,
    ϕ.toMeasure_apply_singleton k (measurableSet_singleton k)]; ring

/-- Left inverse `probMeasureToPMF ϕ.toMeasure.toProbabilityMeasure = ϕ`. -/
lemma probMeasureToPMF_toProbabilityMeasure {K : ℕ} (ϕ : PMF (Fin K)) :
    probMeasureToPMF ϕ.toMeasure.toProbabilityMeasure = ϕ := by
  ext k
  unfold probMeasureToPMF
  rw [PMF.ofFintype_apply, Measure.coe_toProbabilityMeasure,
    ϕ.toMeasure_apply_singleton k (measurableSet_singleton k)]

/-- Sanov rate between two `PMF (Fin K)` distributions. -/
lemma sanovRate_pmf_pmf {K : ℕ} {p : PMF (Fin K)} (hp : ∀ k : Fin K, p k ≠ 0)
    (ϕ : PMF (Fin K)) :
    TauCeti.Probability.sanovRate p.toMeasure.toProbabilityMeasure
      ϕ.toMeasure.toProbabilityMeasure = ENNReal.ofReal (realKL ϕ p) := by
  rw [sanovRate_pmf_eq_ofReal_realKL hp, probMeasureToPMF_toProbabilityMeasure]

/-- Range bound `crossEntropyOfProbMeasure q ν ∈ [-log q(kmax), -log q(kmin)]`. -/
lemma crossEntropyOfProbMeasure_mem_Icc {K : ℕ} [NeZero K] {ζ : ℝ}
    {q : PMF (Fin K)} (hq : InSimplexInterior ζ q) (ν : ProbabilityMeasure (Fin K)) :
    crossEntropyOfProbMeasure q ν ∈
      Set.Icc (-Real.log (q (qArgmax hq)).toReal) (-Real.log (q (qArgmin hq)).toReal) := by
  have hsum1 : ∑ k : Fin K, (ν : Measure (Fin K)).real {k} = 1 := by
    have h1 := (probMeasureToPMF ν).sum_toReal_eq_one
    simp_rw [probMeasureToPMF_apply_toReal] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · calc -Real.log (q (qArgmax hq)).toReal
        = (∑ k : Fin K, (ν : Measure (Fin K)).real {k}) *
            (-Real.log (q (qArgmax hq)).toReal) := by rw [hsum1, one_mul]
      _ = ∑ k : Fin K, (ν : Measure (Fin K)).real {k} * (-Real.log (q (qArgmax hq)).toReal) :=
          Finset.sum_mul ..
      _ ≤ ∑ k : Fin K, -((ν : Measure (Fin K)).real {k}) * Real.log (q k).toReal := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle : -Real.log (q (qArgmax hq)).toReal ≤ -Real.log (q k).toReal := by
            rcases eq_or_ne k (qArgmax hq) with rfl | hne
            · exact le_rfl
            · exact neg_le_neg (Real.log_le_log (hq.apply_toReal_pos k)
                (qArgmax_spec hq k hne).le)
          nlinarith [measureReal_nonneg (μ := (ν : Measure (Fin K))) (s := {k})]
  · calc ∑ k : Fin K, -((ν : Measure (Fin K)).real {k}) * Real.log (q k).toReal
        ≤ ∑ k : Fin K, (ν : Measure (Fin K)).real {k} * (-Real.log (q (qArgmin hq)).toReal) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle : -Real.log (q k).toReal ≤ -Real.log (q (qArgmin hq)).toReal := by
            rcases eq_or_ne k (qArgmin hq) with rfl | hne
            · exact le_rfl
            · exact neg_le_neg (Real.log_le_log (hq.apply_toReal_pos (qArgmin hq))
                (qArgmin_spec hq k hne).le)
          nlinarith [measureReal_nonneg (μ := (ν : Measure (Fin K))) (s := {k})]
      _ = (∑ k : Fin K, (ν : Measure (Fin K)).real {k}) *
            (-Real.log (q (qArgmin hq)).toReal) := (Finset.sum_mul ..).symm
      _ = -Real.log (q (qArgmin hq)).toReal := by rw [hsum1, one_mul]

private lemma eq_dirac_of_crossEntropy_eq_endpoint {K : ℕ}
    (q : PMF (Fin K)) (k₀ : Fin K)
    (hk₀ : ∀ k : Fin K, k ≠ k₀ → -Real.log (q k₀).toReal ≠ -Real.log (q k).toReal)
    (hsign : (∀ k : Fin K, 0 ≤ (-Real.log (q k).toReal) - (-Real.log (q k₀).toReal)) ∨
      (∀ k : Fin K, (-Real.log (q k).toReal) - (-Real.log (q k₀).toReal) ≤ 0))
    {ν : ProbabilityMeasure (Fin K)}
    (hce : crossEntropyOfProbMeasure q ν = -Real.log (q k₀).toReal) :
    ν = (PMF.pure k₀).toMeasure.toProbabilityMeasure := by
  classical
  have hsum1 : ∑ k : Fin K, (ν : Measure (Fin K)).real {k} = 1 := by
    have h1 := (probMeasureToPMF ν).sum_toReal_eq_one
    simp_rw [probMeasureToPMF_apply_toReal] at h1
    exact h1
  have hdiff_sum : ∑ k : Fin K,
      (ν : Measure (Fin K)).real {k} * ((-Real.log (q k).toReal) - (-Real.log (q k₀).toReal)) =
      0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
    have hce' : ∑ k : Fin K, (ν : Measure (Fin K)).real {k} * (-Real.log (q k).toReal) =
        -Real.log (q k₀).toReal := by
      simpa [crossEntropyOfProbMeasure_apply, neg_mul] using hce
    linarith
  have hzero_other : ∀ k : Fin K, k ≠ k₀ → (ν : Measure (Fin K)) {k} = 0 := by
    intro k hk
    have hne_diff : (-Real.log (q k).toReal) - (-Real.log (q k₀).toReal) ≠ 0 :=
      sub_ne_zero.mpr (hk₀ k hk).symm
    have hprod0 : (ν : Measure (Fin K)).real {k} *
        ((-Real.log (q k).toReal) - (-Real.log (q k₀).toReal)) = 0 := by
      rcases hsign with hpos | hneg
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          mul_nonneg measureReal_nonneg (hpos j)).mp hdiff_sum k (Finset.mem_univ k)
      · have hneg_sum : ∑ j : Fin K, -((ν : Measure (Fin K)).real {j} *
            ((-Real.log (q j).toReal) - (-Real.log (q k₀).toReal))) = 0 := by
          rw [Finset.sum_neg_distrib, hdiff_sum, neg_zero]
        have hneg_k := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
          nlinarith [measureReal_nonneg (μ := (ν : Measure (Fin K))) (s := {j}), hneg j]).mp
          hneg_sum k (Finset.mem_univ k)
        linarith
    have hreal0 : (ν : Measure (Fin K)).real {k} = 0 :=
      (mul_eq_zero.mp hprod0).resolve_right hne_diff
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top _ _)
  have hk₀_one : (ν : Measure (Fin K)) {k₀} = 1 := by
    have huniv : (ν : Measure (Fin K)) Set.univ = 1 := measure_univ
    have hbi : (ν : Measure (Fin K)) Set.univ = ∑ k : Fin K, (ν : Measure (Fin K)) {k} := by
      rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _)]
      congr 1; ext j; simp
    rw [hbi, Finset.sum_eq_single k₀ (fun j _ hj ↦ hzero_other j hj)
      (fun h ↦ (h (Finset.mem_univ k₀)).elim)] at huniv
    exact huniv
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.coe_toProbabilityMeasure,
    (PMF.pure k₀).toMeasure_apply_singleton k (measurableSet_singleton k)]
  by_cases hk : k = k₀
  · subst hk; simp [hk₀_one]
  · simp [hk, hzero_other k hk]

/-- Identification of `mismatchedInfoRateOfFullSupport` with the Sanov contraction rate
`TauCeti.Probability.contractedRate (crossEntropyOfProbMeasure q) (sanovRate μ_p)`
(`main.tex:1243-1264`). -/
theorem mismatchedInfoRateOfFullSupport_eq_contractedRate {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : ∀ k : Fin K, p k ≠ 0) (hq : InSimplexInterior ζ q) :
    mismatchedInfoRateOfFullSupport hp hq =
      TauCeti.Probability.contractedRate (crossEntropyOfProbMeasure q)
        (TauCeti.Probability.sanovRate p.toMeasure.toProbabilityMeasure) := by
  ext t
  set μ_p := p.toMeasure.toProbabilityMeasure
  rw [TauCeti.Probability.contractedRate_apply]
  unfold mismatchedInfoRateOfFullSupport
  split_ifs with ht_ioo ht_max ht_min
  · refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun ν (hν : crossEntropyOfProbMeasure q ν = t) ↦ ?_
      rw [sanovRate_pmf_eq_ofReal_realKL hp ν]
      apply ENNReal.ofReal_le_ofReal
      set β := crossEntropyTiltParam hp hq t
      obtain ⟨ϕ, hϕ⟩ : ∃ ϕ, ϕ = mismatchedTilt hp hq.apply_ne_zero β := ⟨_, rfl⟩
      have hce_eq : realCrossEntropy (probMeasureToPMF ν) q = realCrossEntropy ϕ q := by
        rw [crossEntropy_probMeasureToPMF, hν, hϕ,
          crossEntropyTiltParam_spec hp hq ht_ioo.1 ht_ioo.2]
      have hpyth := pythagorean_realKL_mismatchedTilt hp hq.apply_ne_zero β (hϕ ▸ hce_eq)
      have hnn : 0 ≤ realKL (probMeasureToPMF ν) ϕ := realKL_nonneg fun k _ ↦
        (ϕ.mem_support_iff k).2 (hϕ ▸ mismatchedTilt_apply_ne_zero hp hq.apply_ne_zero β k)
      rw [← hϕ] at hpyth ⊢
      linarith
    · set β := crossEntropyTiltParam hp hq t
      obtain ⟨ϕ, hϕ⟩ : ∃ ϕ, ϕ = mismatchedTilt hp hq.apply_ne_zero β := ⟨_, rfl⟩
      have hmem : ϕ.toMeasure.toProbabilityMeasure ∈
          (crossEntropyOfProbMeasure q) ⁻¹' {t} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        rw [crossEntropyOfProbMeasure_pmf, hϕ, crossEntropyTiltParam_spec hp hq ht_ioo.1 ht_ioo.2]
      rw [← hϕ]
      exact (biInf_le (fun ν ↦ TauCeti.Probability.sanovRate μ_p ν) hmem).trans_eq
        (sanovRate_pmf_pmf hp ϕ)
  · rw [ht_max]
    have hdirac : (crossEntropyOfProbMeasure q) ⁻¹' {-Real.log (q (qArgmax hq)).toReal} =
        {(PMF.pure (qArgmax hq)).toMeasure.toProbabilityMeasure} := by
      ext ν
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hce ↦ eq_dirac_of_crossEntropy_eq_endpoint q (qArgmax hq)
        (fun k hk heq ↦ by
          have h_eq := Real.log_injOn_pos (hq.apply_toReal_pos (qArgmax hq))
            (hq.apply_toReal_pos k) (neg_inj.mp heq)
          exact hq.pairwise_ne k (qArgmax hq) hk
            ((ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top k)
              (q.apply_ne_top (qArgmax hq))).mp h_eq.symm))
        (Or.inl fun k ↦ by
          rcases eq_or_ne k (qArgmax hq) with h_eq | hne
          · rw [h_eq, sub_self]
          · exact sub_nonneg.mpr (neg_le_neg (Real.log_le_log (hq.apply_toReal_pos k)
              (qArgmax_spec hq k hne).le))) hce,
        fun h ↦ by subst h; rw [crossEntropyOfProbMeasure_pmf, realCrossEntropy_pure]⟩
    rw [hdirac, iInf_singleton, sanovRate_pmf_pmf hp (PMF.pure (qArgmax hq)), realKL_pure]
  · rw [ht_min]
    have hdirac : (crossEntropyOfProbMeasure q) ⁻¹' {-Real.log (q (qArgmin hq)).toReal} =
        {(PMF.pure (qArgmin hq)).toMeasure.toProbabilityMeasure} := by
      ext ν
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      refine ⟨fun hce ↦ eq_dirac_of_crossEntropy_eq_endpoint q (qArgmin hq)
        (fun k hk heq ↦ by
          have h_eq := Real.log_injOn_pos (hq.apply_toReal_pos (qArgmin hq))
            (hq.apply_toReal_pos k) (neg_inj.mp heq)
          exact hq.pairwise_ne k (qArgmin hq) hk
            ((ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top k)
              (q.apply_ne_top (qArgmin hq))).mp h_eq.symm))
        (Or.inr fun k ↦ by
          rcases eq_or_ne k (qArgmin hq) with h_eq | hne
          · rw [h_eq, sub_self]
          · exact sub_nonpos.mpr (neg_le_neg (Real.log_le_log (hq.apply_toReal_pos (qArgmin hq))
              (qArgmin_spec hq k hne).le))) hce,
        fun h ↦ by subst h; rw [crossEntropyOfProbMeasure_pmf, realCrossEntropy_pure]⟩
    rw [hdirac, iInf_singleton, sanovRate_pmf_pmf hp (PMF.pure (qArgmin hq)), realKL_pure]
  · have hempty : (crossEntropyOfProbMeasure q) ⁻¹' {t} = ∅ := by
      ext ν
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hce
      have hmem := crossEntropyOfProbMeasure_mem_Icc hq ν
      rw [hce] at hmem
      rcases eq_or_lt_of_le hmem.1 with h1 | h1
      · exact ht_max h1.symm
      · rcases eq_or_lt_of_le hmem.2 with h2 | h2
        · exact ht_min h2
        · exact ht_ioo ⟨h1, h2⟩
    rw [hempty, iInf_emptyset]

/-- Identification of `mismatchedInfoRate` with the Sanov contraction rate
`TauCeti.Probability.contractedRate (crossEntropyOfProbMeasure q) (sanovRate μ_p)`. -/
theorem mismatchedInfoRate_eq_contractedRate {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) :
    mismatchedInfoRate hp hq =
      TauCeti.Probability.contractedRate (crossEntropyOfProbMeasure q)
        (TauCeti.Probability.sanovRate p.toMeasure.toProbabilityMeasure) :=
  mismatchedInfoRateOfFullSupport_eq_contractedRate hp.apply_ne_zero hq

/-- Goodness of `mismatchedInfoRateOfFullSupport` via contraction of `sanovRate`. -/
theorem isGoodRateFunction_mismatchedInfoRateOfFullSupport {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : ∀ k : Fin K, p k ≠ 0) (hq : InSimplexInterior ζ q) :
    TauCeti.Probability.IsGoodRateFunction (mismatchedInfoRateOfFullSupport hp hq) := by
  rw [mismatchedInfoRateOfFullSupport_eq_contractedRate hp hq]
  exact (TauCeti.Probability.isGoodRateFunction_sanovRate
    p.toMeasure.toProbabilityMeasure).contractedRate (continuous_crossEntropyOfProbMeasure q)

/-- Goodness of `mismatchedInfoRate` (`IsGoodRateFunction`). -/
theorem isGoodRateFunction_mismatchedInfoRate {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) :
    TauCeti.Probability.IsGoodRateFunction (mismatchedInfoRate hp hq) :=
  isGoodRateFunction_mismatchedInfoRateOfFullSupport hp.apply_ne_zero hq

/-- Product measure `(pmfPi m p).toMeasure` equals `Measure.pi (fun _ ↦ p.toMeasure)`. -/
lemma pmfPi_toMeasure_eq_pi {K : ℕ} (m : ℕ) (p : PMF (Fin K)) :
    (pmfPi m p).toMeasure = Measure.pi fun _ : Fin m ↦ p.toMeasure := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [(pmfPi m p).toMeasure_apply_singleton y (measurableSet_singleton y), pmfPi_apply]
  have hsing : ({y} : Set (Fin m → Fin K)) = Set.univ.pi fun i : Fin m ↦ {y i} := by
    ext z; simp [funext_iff]
  rw [hsing, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [p.toMeasure_apply_singleton (y i) (measurableSet_singleton (y i))]

/-- `crossEntropyOfProbMeasure q` on `empiricalMeasureOfFintype y` equals normalized
negative log-likelihood `-Real.log (pmfPi (n + 1) q y).toReal / (n + 1)`. -/
lemma crossEntropyOfProbMeasure_empiricalMeasureOfFintype {K n : ℕ}
    {q : PMF (Fin K)} (hq : ∀ k : Fin K, q k ≠ 0) (y : Fin (n + 1) → Fin K) :
    crossEntropyOfProbMeasure q (TauCeti.Probability.empiricalMeasureOfFintype y) =
      -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ) := by
  classical
  have hm : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have hid := neg_log_pmfPi_div_eq_crossEntropy_seqType hm hq y
  push_cast at hid
  rw [hid, crossEntropyOfProbMeasure_apply, realCrossEntropy_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hreal : (TauCeti.Probability.empiricalMeasureOfFintype y : Measure (Fin K)).real {k} =
      (seqType hm y k).toReal := by
    rw [measureReal_def,
      TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton k),
      Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      seqType_apply]
    have hsum : ∑ i : Fin (n + 1), ({k} : Set (Fin K)).indicator (1 : Fin K → ℝ≥0∞) (y i) =
        ((Finset.univ.filter fun i : Fin (n + 1) ↦ y i = k).card : ℝ≥0∞) := by
      simp_rw [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
      rw [Finset.sum_boole]
    rw [hsum, ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
    ring
  rw [hreal]; ring

private lemma map_infinitePi_empiricalMeasure_eq_map_pmfPi {K : ℕ} (p : PMF (Fin K)) (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ (p.toMeasure.toProbabilityMeasure : Measure (Fin K))).map
      (fun ω : ℕ → Fin K ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ ω k) n) =
      (pmfPi (n + 1) p).toMeasure.map TauCeti.Probability.empiricalMeasureOfFintype := by
  let μ_p := p.toMeasure.toProbabilityMeasure
  let P := Measure.infinitePi fun _ : ℕ ↦ (μ_p : Measure (Fin K))
  have hind : iIndepFun (fun (k : ℕ) (ω : ℕ → Fin K) ↦ ω k) P :=
    iIndepFun_infinitePi (X := fun _ (b : Fin K) ↦ b) fun _ ↦ measurable_id
  have hX : ∀ k : ℕ, HasLaw (fun ω : ℕ → Fin K ↦ ω k) (μ_p : Measure (Fin K)) P :=
    fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (μ_p : Measure (Fin K))) k).hasLaw
  have h_eq : (fun ω : ℕ → Fin K ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ ω k) n) =
      TauCeti.Probability.empiricalMeasureOfFintype ∘ fun ω (i : Fin (n + 1)) ↦ ω i :=
    funext fun ω ↦ ProbabilityMeasure.toMeasure_injective <| by
      rw [TauCeti.Probability.empiricalMeasure_toMeasure, Function.comp_apply,
        TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
      exact (Fin.sum_univ_eq_sum_range
        (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (ω i)) (n + 1)).symm
  have hpi := (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hX i
  rw [h_eq, ← AEMeasurable.map_map_of_aemeasurable
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.aemeasurable hpi.aemeasurable,
    hpi.map_eq, Measure.coe_toProbabilityMeasure, pmfPi_toMeasure_eq_pi]

/-- Theorem 3 (`thm:mismatched-LDP`, `main.tex:1182-1273`) for full-support `p` and interior `q`:
the normalized log-likelihood `-log q^{n+1}(Y^{n+1}) / (n + 1)` under `p^{n+1}` satisfies the
Large Deviation Principle with good rate function `mismatchedInfoRateOfFullSupport hp hq`. -/
theorem mismatched_information_ldp_ofFullSupport {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : ∀ k : Fin K, p k ≠ 0) (hq : InSimplexInterior ζ q) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ (pmfPi (n + 1) p).toMeasure.map
        (fun y : Fin (n + 1) → Fin K ↦ -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ)))
      (mismatchedInfoRateOfFullSupport hp hq) := by
  let μ_p := p.toMeasure.toProbabilityMeasure
  let P := Measure.infinitePi fun _ : ℕ ↦ (μ_p : Measure (Fin K))
  have hsanov := TauCeti.Probability.hasLDP_empiricalMeasure (P := P)
    (X := fun (k : ℕ) (ω : ℕ → Fin K) ↦ ω k) (μ := μ_p)
    (iIndepFun_infinitePi (X := fun _ (b : Fin K) ↦ b) fun _ ↦ measurable_id)
    (fun k ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (μ_p : Measure (Fin K))) k).hasLaw)
  have hmap := hsanov.map (TauCeti.Probability.isGoodRateFunction_sanovRate μ_p)
    (continuous_crossEntropyOfProbMeasure q)
  rw [← mismatchedInfoRateOfFullSupport_eq_contractedRate hp hq] at hmap
  have heq_law : ∀ n : ℕ,
      (P.map (fun ω : ℕ → Fin K ↦ TauCeti.Probability.empiricalMeasure (fun k ↦ ω k) n)).map
        (crossEntropyOfProbMeasure q) =
      (pmfPi (n + 1) p).toMeasure.map
        (fun y : Fin (n + 1) → Fin K ↦ -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ)) := by
    intro n
    rw [map_infinitePi_empiricalMeasure_eq_map_pmfPi p n,
      Measure.map_map (continuous_crossEntropyOfProbMeasure q).measurable
        TauCeti.Probability.measurable_empiricalMeasureOfFintype]
    congr 1; ext y; exact crossEntropyOfProbMeasure_empiricalMeasureOfFintype hq.apply_ne_zero y
  simpa only [heq_law] using hmap

/-- Theorem 3 (`thm:mismatched-LDP`, `main.tex:1182-1273`): under `InSimplexInterior` for `p`
and `q`, `-log q^{n+1}(Y^{n+1}) / (n + 1)` under `p^{n+1}` satisfies the Large Deviation
Principle with good rate function `mismatchedInfoRate hp hq`. -/
theorem mismatched_information_ldp {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) :
    TauCeti.Probability.HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0))⁻¹)
      (fun n : ℕ ↦ (pmfPi (n + 1) p).toMeasure.map
        (fun y : Fin (n + 1) → Fin K ↦ -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ)))
      (mismatchedInfoRate hp hq) :=
  mismatched_information_ldp_ofFullSupport hp.apply_ne_zero hq

/-- Sequential Definition 7 form of Theorem 3 (`thm:mismatched-LDP`). -/
theorem mismatched_information_seqLDP {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) :
    SatisfiesSeqRealLDP (fun n : ℕ ↦ (pmfPi (n + 1) p).toMeasure)
      (fun (n : ℕ) (y : Fin (n + 1) → Fin K) ↦ -Real.log (pmfPi (n + 1) q y).toReal / (n + 1 : ℝ))
      (mismatchedInfoRate hp hq) :=
  ⟨isGoodRateFunction_mismatchedInfoRate hp hq, mismatched_information_ldp hp hq⟩

end MismatchedInformationLDP

end Papers.arxiv_2404_01730
