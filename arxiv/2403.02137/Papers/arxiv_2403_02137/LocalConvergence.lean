module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.LocalMetric
public import Papers.arxiv_2403_02137.PairAndWeakCounts
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Local Convergence in Probability, Survival Probabilities, and Random Digraph Setup

This module defines the probabilistic convergence infrastructure, measurability bridges for random
digraphs, forward-backward local convergence in probability and weak convergence, survival
probabilities, and the almost-local giant and locally tree-like conditions of `arXiv:2403.02137v1`:

1. **Convergence in probability and `o_{k, P}`**:
   `TendstoInProb` (`MeasureTheory.TendstoInMeasure`), closure lemmas, dominated convergence
   (`integral_tendsto_of_tendstoInProb`), `markov_prob_ge_le`, and `IsLittleOInProbK`
   (Notation 3.1).
2. **Random digraph measurability and uniform-root empirical measures**:
   `IsRandomDigraph`, `measurable_of_isRandomDigraph`, `empiricalLocalMean`, `empiricalBallProp`,
   `uniformFinMeasure`, and `empiricalRootMeasure`.
3. **Measurable sets on `RootedDigraphSpace` and local convergence modes**:
   `largeInOutSet`, `infInOutSet`, `survivalProb` (`\zeta`), `truncSurvivalProb` (`\zeta_{\ge k}`),
   `TendstoFBLocalInProb` (Definition 2.3, eq. 1.6), `TendstoFBLocalWeak` (eq. 1.5),
   `AlmostLocalGiantCond` (eq. 1.9), and `IsLocallyTreeLike` (Definition 1.7).

## Main declarations

- `Papers.«arxiv-2403.02137».TendstoInProb`, `Papers.«arxiv-2403.02137».IsLittleOInProbK`
- `Papers.«arxiv-2403.02137».IsRandomDigraph`, `Papers.«arxiv-2403.02137».empiricalLocalMean`,
  `Papers.«arxiv-2403.02137».empiricalBallProp`, `Papers.«arxiv-2403.02137».empiricalRootMeasure`
- `Papers.«arxiv-2403.02137».TendstoFBLocalInProb`, `Papers.«arxiv-2403.02137».TendstoFBLocalWeak`,
  `Papers.«arxiv-2403.02137».survivalProb`, `Papers.«arxiv-2403.02137».truncSurvivalProb`,
  `Papers.«arxiv-2403.02137».AlmostLocalGiantCond`, `Papers.«arxiv-2403.02137».IsLocallyTreeLike`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - Eq. `(eq: local weak convergence)`, `(eq: local convergence in probability)` (lines 294-302):
    `TendstoFBLocalWeak`, `TendstoFBLocalInProb`, `empiricalBallProp`.
  - Eq. `(eq: condition for giant)` (lines 326-336): `AlmostLocalGiantCond`,
    `almostLocalGiantCond_iff_oneWay`.
  - Definition 1.7 (Locally tree-like digraphs, lines 426-428): `IsLocallyTreeLike`.
  - Definition 2.3 (lines 505-512): `TendstoFBLocalInProb`.
  - Notation 3.1 (lines 609-612): `IsLittleOInProbK`.
-/

public section

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2403_02137

section ConvergenceInProbability

/-- Convergence in probability `X_n \to_{\mathbb{P}} Y` on `(Ω, P)` formalized via Mathlib's
canonical `MeasureTheory.TendstoInMeasure`. -/
def TendstoInProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  MeasureTheory.TendstoInMeasure P X Filter.atTop Y

lemma tendstoInProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) :
    TendstoInProb P X Y ↔ MeasureTheory.TendstoInMeasure P X Filter.atTop Y := by rfl

theorem tendstoInProb_iff_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} :
    TendstoInProb P X Y ↔
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω - Y ω|}) atTop (𝓝 0) := by
  rw [tendstoInProb_def, MeasureTheory.tendstoInMeasure_iff_measureReal_dist]
  simp only [Real.dist_eq]

theorem tendstoInProb_iff_measureReal_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} :
    TendstoInProb P X Y ↔
      ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε < |X n ω - Y ω|}) atTop (𝓝 0) := by
  rw [tendstoInProb_iff_measureReal]
  constructor <;> intro h ε hε
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ MeasureTheory.measureReal_nonneg) (fun n ↦ ?_)
    exact MeasureTheory.measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (half_pos hε))
      (fun _ ↦ MeasureTheory.measureReal_nonneg) (fun n ↦ ?_)
    exact MeasureTheory.measureReal_mono fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith

theorem TendstoInProb.prob_sub_ge_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (h : TendstoInProb P X Y)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ X n ω - Y ω}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInProb_iff_measureReal.mp h ε hε) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  exact measureReal_mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.trans (le_abs_self _)

theorem TendstoInProb.prob_sub_le_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (h : TendstoInProb P X Y)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | X n ω ≤ Y ω - ε}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInProb_iff_measureReal.mp h ε hε) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  exact measureReal_mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith)

theorem TendstoInProb.prob_ge_add_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (h : TendstoInProb P X Y)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | Y ω + ε ≤ X n ω}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.prob_sub_ge_tendsto_zero hε) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  exact measureReal_mono fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; linarith

theorem tendstoInProb_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (c : ℝ) :
    TendstoInProb P (fun _ _ ↦ c) (fun _ ↦ c) := by
  rw [tendstoInProb_def, MeasureTheory.tendstoInMeasure_iff_dist]
  intro ε hε
  have h0 : {x : Ω | ε ≤ (0 : ℝ)} = ∅ := by ext x; simp [hε]
  simp [dist_self, h0]

theorem tendstoInProb_of_tendsto_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {u : ℕ → ℝ} {c : ℝ} (hu : Tendsto u atTop (𝓝 c)) :
    TendstoInProb P (fun n _ ↦ u n) (fun _ ↦ c) := by
  rw [tendstoInProb_def, MeasureTheory.tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu ε hε
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hlt : dist (u n) c < ε := hN n hn
  have heq : {x : Ω | ε ≤ dist (u n) c} = ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hlt
  simp [heq]

theorem TendstoInProb.congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X X' : ℕ → Ω → ℝ} {Y Y' : Ω → ℝ} (hX : ∀ n, X n =ᵐ[P] X' n) (hY : Y =ᵐ[P] Y')
    (h : TendstoInProb P X Y) : TendstoInProb P X' Y' :=
  MeasureTheory.TendstoInMeasure.congr hX hY h

theorem TendstoInProb.add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : ℕ → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : TendstoInProb P X₁ Y₁) (h₂ : TendstoInProb P X₂ Y₂) :
    TendstoInProb P (fun n ω ↦ X₁ n ω + X₂ n ω) (fun ω ↦ Y₁ ω + Y₂ ω) := by
  rw [tendstoInProb_iff_measureReal] at h₁ h₂ ⊢
  intro ε hε
  have hsum : Tendsto (fun n ↦ P.real {ω | ε / 2 ≤ |X₁ n ω - Y₁ ω|} +
      P.real {ω | ε / 2 ≤ |X₂ n ω - Y₂ ω|}) atTop (𝓝 (0 + 0)) :=
    (h₁ (ε / 2) (half_pos hε)).add (h₂ (ε / 2) (half_pos hε))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hsub : {ω | ε ≤ |X₁ n ω + X₂ n ω - (Y₁ ω + Y₂ ω)|} ⊆
      {ω | ε / 2 ≤ |X₁ n ω - Y₁ ω|} ∪ {ω | ε / 2 ≤ |X₂ n ω - Y₂ ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have htri : |X₁ n ω + X₂ n ω - (Y₁ ω + Y₂ ω)| ≤ |X₁ n ω - Y₁ ω| + |X₂ n ω - Y₂ ω| := by
      simpa [add_sub_add_comm] using abs_add_le (X₁ n ω - Y₁ ω) (X₂ n ω - Y₂ ω)
    linarith [hω]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

theorem TendstoInProb.neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (h : TendstoInProb P X Y) :
    TendstoInProb P (fun n ω ↦ -X n ω) (fun ω ↦ -Y ω) := by
  rw [tendstoInProb_iff_measureReal] at h ⊢
  intro ε hε
  simpa only [neg_sub_neg, abs_sub_comm] using h ε hε

theorem TendstoInProb.sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : ℕ → Ω → ℝ} {Y₁ Y₂ : Ω → ℝ}
    (h₁ : TendstoInProb P X₁ Y₁) (h₂ : TendstoInProb P X₂ Y₂) :
    TendstoInProb P (fun n ω ↦ X₁ n ω - X₂ n ω) (fun ω ↦ Y₁ ω - Y₂ ω) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem TendstoInProb.const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (c : ℝ) (h : TendstoInProb P X Y) :
    TendstoInProb P (fun n ω ↦ c * X n ω) (fun ω ↦ c * Y ω) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using tendstoInProb_const P 0
  · rw [tendstoInProb_iff_measureReal] at h ⊢
    intro ε hε
    have hcpos : 0 < |c| := abs_pos.mpr hc
    simpa [← mul_sub, abs_mul, div_le_iff₀' hcpos] using h (ε / |c|) (div_pos hε hcpos)

theorem TendstoInProb.squeeze {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A X B : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (hAX : ∀ᶠ n in atTop, ∀ ω, A n ω ≤ X n ω)
    (hXB : ∀ᶠ n in atTop, ∀ ω, X n ω ≤ B n ω)
    (hA : TendstoInProb P A L) (hB : TendstoInProb P B L) :
    TendstoInProb P X L := by
  rw [tendstoInProb_iff_measureReal] at hA hB ⊢
  intro ε hε
  have hsum : Tendsto (fun n ↦ P.real {ω | ε ≤ |A n ω - L ω|} + P.real {ω | ε ≤ |B n ω - L ω|})
      atTop (𝓝 0) := by simpa using (hA ε hε).add (hB ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hAX, hXB] with n h1 h2
  have hsub : {ω | ε ≤ |X n ω - L ω|} ⊆
      {ω | ε ≤ |A n ω - L ω|} ∪ {ω | ε ≤ |B n ω - L ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have ha := abs_lt.mp hnot.1
    have hb := abs_lt.mp hnot.2
    have hx : |X n ω - L ω| < ε := abs_lt.mpr ⟨by linarith [h1 ω], by linarith [h2 ω]⟩
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

theorem TendstoInProb.sq_of_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hX : ∀ n ω, |X n ω| ≤ C) (hY : ∀ ω, |Y ω| ≤ C) (h : TendstoInProb P X Y) :
    TendstoInProb P (fun n ω ↦ (X n ω) ^ 2) (fun ω ↦ (Y ω) ^ 2) := by
  rw [tendstoInProb_iff_measureReal] at h ⊢
  intro ε hε
  have hC1 : 0 < 2 * C + 1 := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ε / (2 * C + 1)) (div_pos hε hC1)) (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hdiff : |(X n ω) ^ 2 - (Y ω) ^ 2| = |X n ω + Y ω| * |X n ω - Y ω| := by
    rw [sq_sub_sq, abs_mul, mul_comm]
  have hsum : |X n ω + Y ω| ≤ 2 * C + 1 :=
    (abs_add_le (X n ω) (Y ω)).trans (by linarith [hX n ω, hY ω])
  have hmul : |X n ω + Y ω| * |X n ω - Y ω| ≤ (2 * C + 1) * |X n ω - Y ω| :=
    mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  exact (div_le_iff₀' hC1).mpr (hω.trans (hdiff ▸ hmul))

theorem ae_abs_le_of_tendstoInProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {C : ℝ} (h : TendstoInProb P X Y)
    (hX : ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ C) : ∀ᵐ ω ∂P, |Y ω| ≤ C := by
  obtain ⟨ns, -, hns⟩ := h.exists_seq_tendsto_ae
  have hnsX : ∀ᵐ ω ∂P, ∀ i, |X (ns i) ω| ≤ C := ae_all_iff.mpr fun i ↦ hX (ns i)
  filter_upwards [hns, hnsX] with ω hω1 hω2
  exact le_of_tendsto hω1.abs (Eventually.of_forall hω2)

/-- Dominated convergence for bounded sequences converging in probability on a finite measure space.
-/
theorem integral_tendsto_of_tendstoInProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hXm : ∀ n, AEStronglyMeasurable (X n) P) (hYm : AEStronglyMeasurable Y P)
    (hX : ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ C) (h : TendstoInProb P X Y) :
    Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) := by
  have hY : ∀ᵐ ω ∂P, |Y ω| ≤ C := ae_abs_le_of_tendstoInProb h hX
  have hXint : ∀ n, Integrable (X n) P := fun n ↦
    Integrable.of_bound (hXm n) C (by simpa [Real.norm_eq_abs] using hX n)
  have hYint : Integrable Y P :=
    Integrable.of_bound hYm C (by simpa [Real.norm_eq_abs] using hY)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := P.real Set.univ + 1
  have hM : 0 < M := by linarith [measureReal_nonneg (μ := P) (s := Set.univ)]
  let δ : ℝ := ε / (2 * M)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hprob : Tendsto (fun n ↦ P.real {ω | δ ≤ |X n ω - Y ω|}) atTop (𝓝 0) :=
    tendstoInProb_iff_measureReal.mp h δ hδ
  have hC1 : 0 < 2 * C + 1 := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hprob (ε / (2 * (2 * C + 1))) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_lt : P.real {ω | δ ≤ |X n ω - Y ω|} < ε / (2 * (2 * C + 1)) := by
    have h1 := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1
  let A : Set Ω := {ω | δ ≤ |X n ω - Y ω|}
  let S : Set Ω := toMeasurable P A
  have hSm : MeasurableSet S := measurableSet_toMeasurable P A
  have hAS : A ⊆ S := subset_toMeasurable P A
  have hPS : P.real S = P.real A := by simp only [Measure.real, S, measure_toMeasurable]
  have hbound : ∀ᵐ ω ∂P, |X n ω - Y ω| ≤ δ + S.indicator (fun _ ↦ 2 * C + 1) ω := by
    filter_upwards [hX n, hY] with ω hx hy
    by_cases hω : ω ∈ S
    · have hle : |X n ω - Y ω| ≤ 2 * C + 1 :=
        (abs_sub (X n ω) (Y ω)).trans (by linarith)
      simp only [Set.indicator_of_mem hω]
      linarith
    · have hnotA : ω ∉ A := fun ha ↦ hω (hAS ha)
      simp only [A, Set.mem_ofPred_eq, not_le] at hnotA
      simp only [Set.indicator_of_notMem hω, add_zero]
      exact hnotA.le
  have hInt1 : Integrable (fun _ : Ω ↦ δ) P := integrable_const δ
  have hInt2 : Integrable (S.indicator (fun _ ↦ 2 * C + 1)) P :=
    Integrable.indicator (integrable_const (2 * C + 1)) hSm
  have hdist : dist (∫ ω, X n ω ∂P) (∫ ω, Y ω ∂P) ≤
      ∫ ω, |X n ω - Y ω| ∂P := by
    rw [Real.dist_eq, ← integral_sub (hXint n) hYint]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ X n ω - Y ω)
  have hle_rhs : ∫ ω, |X n ω - Y ω| ∂P ≤
      ∫ ω, (δ + S.indicator (fun _ ↦ 2 * C + 1) ω) ∂P :=
    integral_mono_ae ((hXint n).sub hYint).abs (hInt1.add hInt2) hbound
  have hcalc : ∫ ω, (δ + S.indicator (fun _ ↦ 2 * C + 1) ω) ∂P =
      δ * P.real Set.univ + (2 * C + 1) * P.real S := by
    rw [integral_add hInt1 hInt2, integral_const, smul_eq_mul, mul_comm _ δ,
      integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_comm _ (2 * C + 1)]
  have h1 : δ * P.real Set.univ < ε / 2 := by
    have hpu : P.real Set.univ < M := by linarith
    calc δ * P.real Set.univ < δ * M := mul_lt_mul_of_pos_left hpu hδ
      _ = ε / 2 := by simp [δ]; field_simp
  have h2 : (2 * C + 1) * P.real S < ε / 2 := by
    rw [hPS]
    calc (2 * C + 1) * P.real A < (2 * C + 1) * (ε / (2 * (2 * C + 1))) :=
          mul_lt_mul_of_pos_left hn_lt hC1
      _ = ε / 2 := by field_simp
  linarith [hdist.trans hle_rhs, hcalc]

/-- Markov inequality in `P.real`: for nonnegative integrable `X`,
`c * P.real {ω | c ≤ X ω} ≤ ∫ ω, X ω ∂P`. -/
theorem markov_prob_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (hXint : Integrable X P) {c : ℝ} (_hc : 0 ≤ c) :
    c * P.real {ω | c ≤ X ω} ≤ ∫ ω, X ω ∂P :=
  mul_meas_ge_le_integral_of_nonneg hX0 hXint c

/-- Notation 3.1 (`notation: probability convergence`): `X_{n, k} = o_{k, \mathbb{P}}(X_n)` when
`lim_{k → ∞} limsup_{n → ∞} \mathbb{P}(|X_{n, k}| > ε |X_n|) = 0` for all `ε > 0`. -/
def IsLittleOInProbK {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X_nk : ℕ → ℕ → Ω → ℝ) (X_n : ℕ → Ω → ℝ) : Prop :=
  ∀ ε > 0, Tendsto
    (fun k ↦ limsup (fun n ↦ P.real {ω | ε * |X_n n ω| < |X_nk n k ω|}) atTop)
    atTop (𝓝 0)

lemma isLittleOInProbK_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X_nk : ℕ → ℕ → Ω → ℝ) (X_n : ℕ → Ω → ℝ) :
    IsLittleOInProbK P X_nk X_n ↔
      ∀ ε > 0, Tendsto
        (fun k ↦ limsup (fun n ↦ P.real {ω | ε * |X_n n ω| < |X_nk n k ω|}) atTop)
        atTop (𝓝 0) := by rfl

theorem isLittleOInProbK_of_tendstoInProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℕ → ℕ → Ω → ℝ} {L_k : ℕ → Ω → ℝ} {L : Ω → ℝ}
    (hX : ∀ k, TendstoInProb P (fun n ω ↦ X n k ω) (L_k k))
    (hL : TendstoInProb P L_k L) :
    IsLittleOInProbK P (fun n k ω ↦ X n k ω - L ω) (fun _ _ ↦ 1) := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  rw [tendstoInProb_iff_measureReal] at hL
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hL (ε / 2) (half_pos hε)) (δ / 2) (half_pos hδ)
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : P.real {ω | ε / 2 ≤ |L_k k ω - L ω|} < δ / 2 := by
    have hk' := hK k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hk'
  have hXk := Metric.tendsto_atTop.mp
    ((tendstoInProb_iff_measureReal.mp (hX k)) (ε / 2) (half_pos hε)) (δ / 4) (by positivity)
  obtain ⟨N, hN⟩ := hXk
  have hle_ev : ∀ᶠ n in atTop, P.real {ω | ε * |(1 : ℝ)| < |X n k ω - L ω|} ≤
      δ / 4 + P.real {ω | ε / 2 ≤ |L_k k ω - L ω|} := by
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hn' : P.real {ω | ε / 2 ≤ |X n k ω - L_k k ω|} < δ / 4 := by
      have hnt := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hnt
    have hsub : {ω | ε * |(1 : ℝ)| < |X n k ω - L ω|} ⊆
        {ω | ε / 2 ≤ |X n k ω - L_k k ω|} ∪ {ω | ε / 2 ≤ |L_k k ω - L ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have htri : |X n k ω - L ω| ≤ |X n k ω - L_k k ω| + |L_k k ω - L ω| :=
        abs_sub_le (X n k ω) (L_k k ω) (L ω)
      linarith
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun n ↦ P.real {ω | ε * |(1 : ℝ)| < |X n k ω - L ω|}) :=
    ⟨0, fun a ha ↦ by
      obtain ⟨n, hn⟩ := (eventually_map.mp ha).exists
      exact measureReal_nonneg.trans hn⟩
  have hlim_le : limsup (fun n ↦ P.real {ω | ε * |(1 : ℝ)| < |X n k ω - L ω|}) atTop ≤
      δ / 4 + P.real {ω | ε / 2 ≤ |L_k k ω - L ω|} :=
    limsup_le_of_le hcob hle_ev
  have hlim_nonneg : 0 ≤ limsup (fun n ↦ P.real {ω | ε * |(1 : ℝ)| < |X n k ω - L ω|}) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg)
      ⟨P.real Set.univ, eventually_map.mpr (Eventually.of_forall fun _ ↦
        measureReal_mono (Set.subset_univ _))⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlim_nonneg]
  have hsum_lt : δ / 4 + P.real {ω | ε / 2 ≤ |L_k k ω - L ω|} < δ := by linarith
  exact hlim_le.trans_lt hsum_lt

end ConvergenceInProbability

section RandomDigraphAndMeasures

/-- Measurability condition for a random digraph on `Fin n`: every arc indicator
`{ω | (G ω).Adj u v}` is measurable. -/
def IsRandomDigraph {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (G : Ω → Digraph (Fin n)) : Prop :=
  ∀ u v : Fin n, MeasurableSet {ω : Ω | (G ω).Adj u v}

lemma isRandomDigraph_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (G : Ω → Digraph (Fin n)) :
    IsRandomDigraph G ↔ ∀ u v : Fin n, MeasurableSet {ω : Ω | (G ω).Adj u v} := by rfl

/-- Any function of a random digraph on `Fin n` is measurable (factoring through the finite
Boolean adjacency matrix). -/
theorem measurable_of_isRandomDigraph {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {n : ℕ} {G : Ω → Digraph (Fin n)} (hG : IsRandomDigraph G) (F : Digraph (Fin n) → β) :
    Measurable (fun ω ↦ F (G ω)) := by
  classical
  let code : Ω → (Fin n → Fin n → Bool) := fun ω u v ↦ decide ((G ω).Adj u v)
  have hcode : Measurable code := by
    refine measurable_pi_iff.mpr fun u ↦ measurable_pi_iff.mpr fun v ↦ ?_
    intro s _
    have htrue : (fun ω ↦ code ω u v) ⁻¹' {true} = {ω | (G ω).Adj u v} := by
      ext ω; simp [code]
    have hfalse : (fun ω ↦ code ω u v) ⁻¹' {false} = {ω | (G ω).Adj u v}ᶜ := by
      ext ω; simp [code]
    have heq : (fun ω ↦ code ω u v) ⁻¹' s =
        ⋃ b ∈ s, (fun ω ↦ code ω u v) ⁻¹' {b} := by
      ext ω; simp
    rw [heq]
    refine MeasurableSet.biUnion (Set.toFinite s).countable fun b _ ↦ ?_
    cases b
    · simpa only [htrue, hfalse] using (hG u v).compl
    · simpa only [htrue, hfalse] using hG u v
  let decode : (Fin n → Fin n → Bool) → β := fun A ↦ F ⟨fun u v ↦ A u v = true⟩
  have hdecode : Measurable decode := Measurable.of_discrete
  have hcomp : (fun ω ↦ F (G ω)) = decode ∘ code := by
    ext ω
    dsimp only [Function.comp_apply, decode, code]
    congr 1
    ext u v
    simp
  rw [hcomp]
  exact hdecode.comp hcode

theorem measurable_finToRootedDigraphSpace_of_isRandomDigraph {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {G : Ω → Digraph (Fin n)} (hG : IsRandomDigraph G) (v : Fin n) :
    Measurable (fun ω ↦ finToRootedDigraphSpace (G ω) v) :=
  measurable_of_isRandomDigraph hG fun D ↦ finToRootedDigraphSpace D v

/-- Empirical average `n⁻¹ ∑_{v ∈ V(D)} f(D, v)` of a function `f` on `RootedDigraphSpace` at a
uniformly chosen vertex of a finite digraph `D` (`0` when `n = 0`). -/
noncomputable def empiricalLocalMean {n : ℕ} (D : Digraph (Fin n))
    (f : RootedDigraphSpace → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ v : Fin n, f (finToRootedDigraphSpace D v)

lemma empiricalLocalMean_def {n : ℕ} (D : Digraph (Fin n)) (f : RootedDigraphSpace → ℝ) :
    empiricalLocalMean D f = (n : ℝ)⁻¹ * ∑ v : Fin n, f (finToRootedDigraphSpace D v) := by rfl

theorem empiricalLocalMean_congr {n : ℕ} (D : Digraph (Fin n)) {f g : RootedDigraphSpace → ℝ}
    (h : ∀ x, f x = g x) : empiricalLocalMean D f = empiricalLocalMean D g := by
  simp [empiricalLocalMean_def, h]

/-- Empirical proportion `n⁻¹ ∑_{v ∈ V(D)} 1_{B_r(D, v) ≅ H}` of vertices whose `r`-ball has
class `H` (`eq: local convergence in probability`, eq. 1.6). -/
noncomputable def empiricalBallProp {n : ℕ} (D : Digraph (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) : ℝ := by
  classical
  exact (n : ℝ)⁻¹ *
    ∑ v : Fin n, if ballClass r hr (finToRootedDigraphSpace D v) = H then (1 : ℝ) else 0

lemma empiricalBallProp_def {n : ℕ} (D : Digraph (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) :
    empiricalBallProp D r hr H = (n : ℝ)⁻¹ *
      ∑ v : Fin n, by
        classical
        exact if ballClass r hr (finToRootedDigraphSpace D v) = H then (1 : ℝ) else 0 := by
  classical
  rfl

theorem empiricalBallProp_nonneg {n : ℕ} (D : Digraph (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) : 0 ≤ empiricalBallProp D r hr H := by
  classical
  rw [empiricalBallProp_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ ?_)
  split_ifs <;> norm_num

theorem empiricalBallProp_le_one {n : ℕ} (D : Digraph (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) : empiricalBallProp D r hr H ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalBallProp_def]
  · rw [empiricalBallProp_def]
    have hsum : (∑ v : Fin n,
        if ballClass r hr (finToRootedDigraphSpace D v) = H then (1 : ℝ) else 0) ≤ n := by
      calc (∑ v : Fin n,
          if ballClass r hr (finToRootedDigraphSpace D v) = H then (1 : ℝ) else 0)
          ≤ ∑ _v : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = n := by simp
    calc (n : ℝ)⁻¹ * ∑ v : Fin n,
          (if ballClass r hr (finToRootedDigraphSpace D v) = H then (1 : ℝ) else 0)
        ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')

theorem empiricalLocalMean_abs_le {n : ℕ} (D : Digraph (Fin n)) (f : RootedDigraphSpace → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) : |empiricalLocalMean D f| ≤ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalLocalMean_def, hC]
  · rw [empiricalLocalMean_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hsum : |∑ v : Fin n, f (finToRootedDigraphSpace D v)| ≤ (n : ℝ) * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun v _ ↦ hf (finToRootedDigraphSpace D v)).trans_eq (by simp)
    calc (n : ℝ)⁻¹ * |∑ v : Fin n, f (finToRootedDigraphSpace D v)|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * C) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = C := by field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Uniform probability measure on `Fin n` (`n ≠ 0`). -/
noncomputable def uniformFinMeasure (n : ℕ) [NeZero n] : Measure (Fin n) :=
  (PMF.ofFintype (fun _ : Fin n ↦ ((n : ℝ≥0∞)⁻¹)) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n))
      (ENNReal.natCast_ne_top n))).toMeasure

instance instIsProbabilityMeasureUniformFinMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (uniformFinMeasure n) := by
  unfold uniformFinMeasure
  infer_instance

theorem integral_uniformFinMeasure {n : ℕ} [NeZero n] (g : Fin n → ℝ) :
    ∫ v : Fin n, g v ∂uniformFinMeasure n = (n : ℝ)⁻¹ * ∑ v : Fin n, g v := by
  rw [uniformFinMeasure, PMF.integral_eq_sum]
  simp only [PMF.ofFintype_apply, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Empirical uniform-root probability measure `\mathbb{E}_n[\delta_{(D, o_n)}]` on
`RootedDigraphSpace` for a finite digraph `D` on `Fin n` (`n ≠ 0`). -/
noncomputable def empiricalRootMeasure {n : ℕ} [NeZero n] (D : Digraph (Fin n)) :
    ProbabilityMeasure RootedDigraphSpace :=
  ((uniformFinMeasure n).map (finToRootedDigraphSpace D)).toProbabilityMeasure

theorem integral_empiricalRootMeasure {n : ℕ} [NeZero n] (D : Digraph (Fin n))
    (f : RootedDigraphSpace → ℝ) :
    ∫ x, f x ∂(empiricalRootMeasure D : Measure RootedDigraphSpace) = empiricalLocalMean D f := by
  classical
  let φ : Fin n → RootedDigraphSpace := finToRootedDigraphSpace D
  let ν : Measure (Fin n) := uniformFinMeasure n
  have hm : Measurable φ := Measurable.of_discrete
  let s : Set RootedDigraphSpace := Set.range φ
  have hs_fin : s.Finite := Set.finite_range φ
  have hs_meas : MeasurableSet s := hs_fin.measurableSet
  have hcomp_null : (ν.map φ) sᶜ = 0 := by
    rw [Measure.map_apply hm hs_meas.compl]
    have hempty : φ ⁻¹' sᶜ = ∅ := by ext v; simp [s]
    simp [hempty]
  let g : RootedDigraphSpace → ℝ := fun x ↦
    ∑ y ∈ hs_fin.toFinset, ({y} : Set RootedDigraphSpace).indicator (fun _ ↦ f y) x
  have hg_meas : StronglyMeasurable g := by
    change StronglyMeasurable (fun x ↦ ∑ y ∈ hs_fin.toFinset,
      ({y} : Set RootedDigraphSpace).indicator (fun _ ↦ f y) x)
    induction hs_fin.toFinset using Finset.induction_on with
    | empty => simp [stronglyMeasurable_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (stronglyMeasurable_const.indicator (measurableSet_singleton a)).add ih
  have hfg : f =ᵐ[ν.map φ] g := by
    rw [EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hcomp_null
    by_contra hxs
    rw [Set.mem_compl_iff, not_not] at hxs
    have hx_mem : x ∈ hs_fin.toFinset := hs_fin.mem_toFinset.mpr hxs
    have hgx : g x = f x := by
      dsimp only [g]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [Set.indicator_of_notMem, hyx.symm]
      · intro hnot
        exact absurd hx_mem hnot
    exact hx hgx.symm
  have hfm : AEStronglyMeasurable f (ν.map φ) := hg_meas.aestronglyMeasurable.congr hfg.symm
  change ∫ x, f x ∂((ν.map φ).toProbabilityMeasure : Measure RootedDigraphSpace) =
    empiricalLocalMean D f
  rw [Measure.coe_toProbabilityMeasure, integral_map hm.aemeasurable hfm]
  exact integral_uniformFinMeasure (fun v ↦ f (φ v))

end RandomDigraphAndMeasures

section LocalConvergenceModes

/-- Set `{\, x : |\mathscr{C}^-_o| \ge k \land |\mathscr{C}^+_o| \ge k \,\}` on
`RootedDigraphSpace`. -/
def largeInOutSet (k : ℕ) : Set RootedDigraphSpace :=
  {x : RootedDigraphSpace |
    (k : ℕ∞) ≤ inCompENatCardSpace x ∧ (k : ℕ∞) ≤ outCompENatCardSpace x}

lemma largeInOutSet_def (k : ℕ) :
    largeInOutSet k = {x : RootedDigraphSpace |
      (k : ℕ∞) ≤ inCompENatCardSpace x ∧ (k : ℕ∞) ≤ outCompENatCardSpace x} := by rfl

@[simp, grind =]
theorem mem_largeInOutSet_iff {k : ℕ} {x : RootedDigraphSpace} :
    x ∈ largeInOutSet k ↔
      (k : ℕ∞) ≤ inCompENatCardSpace x ∧ (k : ℕ∞) ≤ outCompENatCardSpace x := by rfl

/-- Infinite survival event `{\, x : |\mathscr{C}^-_o| = \infty \land |\mathscr{C}^+_o| = \infty
\,\}` on `RootedDigraphSpace`. -/
def infInOutSet : Set RootedDigraphSpace :=
  {x : RootedDigraphSpace | inCompENatCardSpace x = ⊤ ∧ outCompENatCardSpace x = ⊤}

lemma infInOutSet_def :
    infInOutSet =
      {x : RootedDigraphSpace | inCompENatCardSpace x = ⊤ ∧ outCompENatCardSpace x = ⊤} := by rfl

@[simp, grind =]
theorem mem_infInOutSet_iff {x : RootedDigraphSpace} :
    x ∈ infInOutSet ↔ inCompENatCardSpace x = ⊤ ∧ outCompENatCardSpace x = ⊤ := by rfl

theorem antitone_largeInOutSet : Antitone largeInOutSet := by
  intro j k hjk x hx
  simp only [mem_largeInOutSet_iff] at hx ⊢
  exact ⟨(Nat.cast_le.mpr hjk).trans hx.1, (Nat.cast_le.mpr hjk).trans hx.2⟩

theorem infInOutSet_eq_iInter : infInOutSet = ⋂ k : ℕ, largeInOutSet k := by
  ext x
  simp only [mem_infInOutSet_iff, Set.mem_iInter, mem_largeInOutSet_iff, ENat.eq_top_iff_forall_ge]
  exact ⟨fun ⟨h1, h2⟩ k ↦ ⟨h1 k, h2 k⟩, fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩⟩

/-- Any `{0, 1}`-valued indicator of a set factoring through `ballClass r hr` is continuous on
`RootedDigraphSpace`. -/
theorem continuous_indicator_of_ballClass {r : ℕ} (hr : 1 ≤ r) (S : Set RootedDigraphSpace)
    (hS : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → (x ∈ S ↔ y ∈ S)) :
    Continuous (S.indicator (fun _ ↦ (1 : ℝ))) := by
  classical
  refine localConstContinuous hr (S.indicator (fun _ ↦ (1 : ℝ))) fun x y hxy ↦ ?_
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ((hS x y hxy).mp hx)]
  · simp [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (fun hy ↦ hx ((hS x y hxy).mpr hy))]

/-- Any predicate factoring through `ballClass r hr` defines a clopen (hence Borel measurable) set
in `RootedDigraphSpace`. -/
theorem measurableSet_of_ballClass {r : ℕ} (hr : 1 ≤ r) {s : Set RootedDigraphSpace}
    (hs : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → (x ∈ s ↔ y ∈ s)) :
    MeasurableSet s := by
  have hc : Continuous (s.indicator (fun _ ↦ (1 : ℝ))) :=
    continuous_indicator_of_ballClass hr s hs
  have hpre : s = (s.indicator (fun _ ↦ (1 : ℝ))) ⁻¹' {1} := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hpre]
  exact (measurableSet_singleton (1 : ℝ)).preimage hc.measurable

/-- Canonical `BoundedContinuousFunction` representing the `{0, 1}` indicator of a
`ballClass`-invariant subset `S`. -/
noncomputable def localConstIndicatorBCF {r : ℕ} (hr : 1 ≤ r) (S : Set RootedDigraphSpace)
    (hS : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → (x ∈ S ↔ y ∈ S)) :
    RootedDigraphSpace →ᵇ ℝ := by
  classical
  exact localConstBCF hr (S.indicator (fun _ ↦ (1 : ℝ)))
    (fun x y hxy ↦ by
      by_cases hx : x ∈ S
      · simp [Set.indicator_of_mem hx, Set.indicator_of_mem ((hS x y hxy).mp hx)]
      · simp [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (fun hy ↦ hx ((hS x y hxy).mpr hy))])
    1 (fun x ↦ by
      by_cases hx : x ∈ S
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx])

@[simp]
theorem localConstIndicatorBCF_apply {r : ℕ} (hr : 1 ≤ r) (S : Set RootedDigraphSpace)
    (hS : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → (x ∈ S ↔ y ∈ S))
    (x : RootedDigraphSpace) :
    localConstIndicatorBCF hr S hS x = S.indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  simp [localConstIndicatorBCF]

theorem mem_largeInOutSet_iff_of_ballClass_eq {k r : ℕ} (hr : 1 ≤ r) (hkr : k ≤ r)
    {x y : RootedDigraphSpace} (h : ballClass r hr x = ballClass r hr y) :
    x ∈ largeInOutSet k ↔ y ∈ largeInOutSet k := by
  simp only [mem_largeInOutSet_iff, inCompENatCard_ge_iff_of_ballClass_eq hr hkr h,
    outCompENatCard_ge_iff_of_ballClass_eq hr hkr h]

theorem measurableSet_largeInOutSet (k : ℕ) : MeasurableSet (largeInOutSet k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have huniv : largeInOutSet 0 = Set.univ := by ext x; simp
    rw [huniv]; exact MeasurableSet.univ
  · exact measurableSet_of_ballClass hk fun _ _ h ↦
      mem_largeInOutSet_iff_of_ballClass_eq hk le_rfl h

theorem measurableSet_infInOutSet : MeasurableSet infInOutSet := by
  rw [infInOutSet_eq_iInter]
  exact MeasurableSet.iInter measurableSet_largeInOutSet

/-- Truncated survival probability `\zeta_{\ge k} = \mu(|\mathscr{C}^-_o| \ge k,
|\mathscr{C}^+_o| \ge k)`. -/
noncomputable def truncSurvivalProb (μ : ProbabilityMeasure RootedDigraphSpace) (k : ℕ) : ℝ :=
  (μ : Measure RootedDigraphSpace).real (largeInOutSet k)

lemma truncSurvivalProb_def (μ : ProbabilityMeasure RootedDigraphSpace) (k : ℕ) :
    truncSurvivalProb μ k = (μ : Measure RootedDigraphSpace).real (largeInOutSet k) := by rfl

/-- Survival probability `\zeta = \mu(|\mathscr{C}^-_o| = |\mathscr{C}^+_o| = \infty)`. -/
noncomputable def survivalProb (μ : ProbabilityMeasure RootedDigraphSpace) : ℝ :=
  (μ : Measure RootedDigraphSpace).real infInOutSet

lemma survivalProb_def (μ : ProbabilityMeasure RootedDigraphSpace) :
    survivalProb μ = (μ : Measure RootedDigraphSpace).real infInOutSet := by rfl

theorem truncSurvivalProb_nonneg (μ : ProbabilityMeasure RootedDigraphSpace) (k : ℕ) :
    0 ≤ truncSurvivalProb μ k := measureReal_nonneg

theorem truncSurvivalProb_le_one (μ : ProbabilityMeasure RootedDigraphSpace) (k : ℕ) :
    truncSurvivalProb μ k ≤ 1 := by
  rw [truncSurvivalProb_def]
  exact measureReal_le_one

theorem survivalProb_nonneg (μ : ProbabilityMeasure RootedDigraphSpace) :
    0 ≤ survivalProb μ := measureReal_nonneg

theorem survivalProb_le_one (μ : ProbabilityMeasure RootedDigraphSpace) :
    survivalProb μ ≤ 1 := by
  rw [survivalProb_def]
  exact measureReal_le_one

theorem antitone_truncSurvivalProb (μ : ProbabilityMeasure RootedDigraphSpace) :
    Antitone (truncSurvivalProb μ) :=
  fun _ _ h ↦ measureReal_mono (antitone_largeInOutSet h)

theorem survivalProb_le_truncSurvivalProb (μ : ProbabilityMeasure RootedDigraphSpace) (k : ℕ) :
    survivalProb μ ≤ truncSurvivalProb μ k := by
  rw [survivalProb_def, truncSurvivalProb_def, infInOutSet_eq_iInter]
  exact measureReal_mono (Set.iInter_subset _ k)

theorem tendsto_truncSurvivalProb (μ : ProbabilityMeasure RootedDigraphSpace) :
    Tendsto (truncSurvivalProb μ) atTop (𝓝 (survivalProb μ)) := by
  rw [survivalProb_def, infInOutSet_eq_iInter]
  have hmeas : Tendsto (fun k ↦ (μ : Measure RootedDigraphSpace) (largeInOutSet k)) atTop
      (𝓝 ((μ : Measure RootedDigraphSpace) (⋂ k, largeInOutSet k))) :=
    MeasureTheory.tendsto_measure_iInter_atTop
      (fun k ↦ (measurableSet_largeInOutSet k).nullMeasurableSet)
      antitone_largeInOutSet ⟨0, measure_ne_top _ _⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeas

theorem truncSurvivalProb_compl (μ : ProbabilityMeasure RootedDigraphSpace) (k : ℕ) :
    (μ : Measure RootedDigraphSpace).real (largeInOutSet k)ᶜ = 1 - truncSurvivalProb μ k := by
  rw [truncSurvivalProb_def, measureReal_compl (measurableSet_largeInOutSet k),
    probReal_univ]

theorem survivalProb_compl (μ : ProbabilityMeasure RootedDigraphSpace) :
    (μ : Measure RootedDigraphSpace).real infInOutSetᶜ = 1 - survivalProb μ := by
  rw [survivalProb_def, measureReal_compl measurableSet_infInOutSet, probReal_univ]

/-- Forward-backward local convergence in probability of a sequence of random digraphs `(G_n)` to
`(G, o) \sim \mu` (Definition 2.3). -/
def TendstoFBLocalInProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) (μ : ProbabilityMeasure RootedDigraphSpace) : Prop :=
  ∀ f : RootedDigraphSpace →ᵇ ℝ,
    TendstoInProb P (fun n ω ↦ empiricalLocalMean (G n ω) f)
      (fun _ ↦ ∫ x, f x ∂(μ : Measure RootedDigraphSpace))

lemma tendstoFBLocalInProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) (μ : ProbabilityMeasure RootedDigraphSpace) :
    TendstoFBLocalInProb P G μ ↔
      ∀ f : RootedDigraphSpace →ᵇ ℝ,
        TendstoInProb P (fun n ω ↦ empiricalLocalMean (G n ω) f)
          (fun _ ↦ ∫ x, f x ∂(μ : Measure RootedDigraphSpace)) := by rfl

/-- Forward-backward local weak convergence of `(G_n)` to `(G, o) \sim \mu` (eq. 1.5). -/
def TendstoFBLocalWeak {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) (μ : ProbabilityMeasure RootedDigraphSpace) : Prop :=
  ∀ f : RootedDigraphSpace →ᵇ ℝ,
    Tendsto (fun n ↦ ∫ ω, empiricalLocalMean (G n ω) f ∂P) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure RootedDigraphSpace)))

lemma tendstoFBLocalWeak_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) (μ : ProbabilityMeasure RootedDigraphSpace) :
    TendstoFBLocalWeak P G μ ↔
      ∀ f : RootedDigraphSpace →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ ω, empiricalLocalMean (G n ω) f ∂P) atTop
          (𝓝 (∫ x, f x ∂(μ : Measure RootedDigraphSpace))) := by rfl

/-- Forward-backward local convergence in probability implies forward-backward local weak
convergence (`integral_tendsto_of_tendstoInProb`). -/
theorem TendstoFBLocalInProb.toWeak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) : TendstoFBLocalWeak P G μ := by
  intro f
  let C : ℝ := ‖f‖
  have hC : 0 ≤ C := norm_nonneg f
  have hXm : ∀ n, AEStronglyMeasurable (fun ω ↦ empiricalLocalMean (G n ω) f) P := fun n ↦
    (measurable_of_isRandomDigraph (hGm n) fun D ↦ empiricalLocalMean D f).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ ω ∂P, |empiricalLocalMean (G n ω) f| ≤ C := fun n ↦
    Eventually.of_forall fun ω ↦
      empiricalLocalMean_abs_le (G n ω) f hC fun x ↦ by
        simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have hint := integral_tendsto_of_tendstoInProb hC hXm aestronglyMeasurable_const hbound (hconv f)
  simpa using hint

/-- Local convergence in probability implies convergence in probability of the empirical mean of any
bounded `ballClass r hr`-invariant observable. -/
theorem TendstoFBLocalInProb.tendstoInProb_of_ballClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : (n : ℕ) → Ω → Digraph (Fin n)}
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    {r : ℕ} (hr : 1 ≤ r) (f : RootedDigraphSpace → ℝ)
    (hf : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → f x = f y)
    (C : ℝ) (hC : ∀ x : RootedDigraphSpace, |f x| ≤ C) :
    TendstoInProb P (fun n ω ↦ empiricalLocalMean (G n ω) f)
      (fun _ ↦ ∫ x, f x ∂(μ : Measure RootedDigraphSpace)) := by
  exact (hconv (localConstBCF hr f hf C hC)).congr
    (fun n ↦ Eventually.of_forall fun ω ↦
      empiricalLocalMean_congr (G n ω) (localConstBCF_apply hr f hf C hC))
    (Eventually.of_forall fun _ ↦
      integral_congr_ae (Eventually.of_forall (localConstBCF_apply hr f hf C hC)))

/-- Local convergence in probability implies convergence in probability of the empirical proportion
of any `ballClass r hr`-invariant subset `S` (`eq: local convergence in probability`). -/
theorem TendstoFBLocalInProb.tendstoInProb_indicator_of_ballClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : (n : ℕ) → Ω → Digraph (Fin n)}
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    {r : ℕ} (hr : 1 ≤ r) (S : Set RootedDigraphSpace)
    (hS : ∀ x y : RootedDigraphSpace, ballClass r hr x = ballClass r hr y → (x ∈ S ↔ y ∈ S)) :
    TendstoInProb P
      (fun n ω ↦ empiricalLocalMean (G n ω) (S.indicator (fun _ ↦ (1 : ℝ))))
      (fun _ ↦ (μ : Measure RootedDigraphSpace).real S) := by
  have hmeas : MeasurableSet S := measurableSet_of_ballClass hr hS
  have hint : ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(μ : Measure RootedDigraphSpace) =
      (μ : Measure RootedDigraphSpace).real S := by
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  rw [← hint]
  exact (hconv (localConstIndicatorBCF hr S hS)).congr
    (fun n ↦ Eventually.of_forall fun ω ↦
      empiricalLocalMean_congr (G n ω) (localConstIndicatorBCF_apply hr S hS))
    (Eventually.of_forall fun _ ↦
      integral_congr_ae (Eventually.of_forall (localConstIndicatorBCF_apply hr S hS)))

/-- Ball-proportion convergence (`eq: local convergence in probability`, eq. 1.6). -/
theorem TendstoFBLocalInProb.empiricalBallProp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : (n : ℕ) → Ω → Digraph (Fin n)} {μ : ProbabilityMeasure RootedDigraphSpace}
    (hconv : TendstoFBLocalInProb P G μ) (r : ℕ) (hr : 1 ≤ r) (H : RootedDigraphSpace) :
    TendstoInProb P (fun n ω ↦ empiricalBallProp (G n ω) r hr H)
      (fun _ ↦ (μ : Measure RootedDigraphSpace).real {x | ballClass r hr x = H}) := by
  have h1 := hconv.tendstoInProb_indicator_of_ballClass hr {x | ballClass r hr x = H}
    fun _ _ hxy ↦ by simp [hxy]
  refine h1.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
  classical
  simp [empiricalBallProp_def, empiricalLocalMean_def, Set.indicator_apply]

/-- Normalized count `Z_{\ge k}(G_n) / n` converges in probability to `\zeta_{\ge k}` under
forward-backward local convergence in probability (`Section 3`). -/
theorem TendstoFBLocalInProb.largeInOutProp_tendstoInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : (n : ℕ) → Ω → Digraph (Fin n)}
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ) (k : ℕ) :
    TendstoInProb P
      (fun n ω ↦ (largeInOutCount (G n ω) k : ℝ) / (n : ℝ))
      (fun _ ↦ truncSurvivalProb μ k) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hfn : ∀ (n : ℕ) (D : Digraph (Fin n)),
        (largeInOutCount D 0 : ℝ) / (n : ℝ) = if n = 0 then 0 else 1 := by
      intro n D
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp [largeInOutCount_zero, Fintype.card_fin, hn.ne']
    have hz : truncSurvivalProb μ 0 = 1 := by
      have huniv : largeInOutSet 0 = Set.univ := by ext x; simp
      rw [truncSurvivalProb_def, huniv, probReal_univ]
    rw [hz]
    have hconst : TendstoInProb P (fun n _ ↦ if n = 0 then (0 : ℝ) else 1) (fun _ ↦ 1) := by
      refine tendstoInProb_of_tendsto_const P ?_
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
      simp [Nat.ne_of_gt (Nat.succ_le_iff.mp hn)]
    refine hconst.congr (fun n ↦ Eventually.of_forall fun ω ↦ (hfn n (G n ω)).symm)
      EventuallyEq.rfl
  · have h1 := hconv.tendstoInProb_indicator_of_ballClass hk (largeInOutSet k)
      fun _ _ h ↦ mem_largeInOutSet_iff_of_ballClass_eq hk le_rfl h
    refine h1.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [empiricalLocalMean_def, div_eq_inv_mul]
    congr 1
    rw [largeInOutCount_eq_sum_ite]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [Set.indicator_apply, mem_largeInOutSet_iff, finToRootedDigraphSpace_def,
      ← natCast_inCompCard_eq_inCompENatCard, ← natCast_outCompCard_eq_outCompENatCard]

/-- Almost-local strong giant condition (`eq: condition for giant`, eq. 1.9):
`\lim_{k \to \infty} \limsup_{n \to \infty} n^{-2} \mathbb{E}[N_n^k] = 0`. -/
def AlmostLocalGiantCond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) : Prop :=
  Tendsto
    (fun k ↦ limsup (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P) atTop)
    atTop (𝓝 0)

lemma almostLocalGiantCond_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) :
    AlmostLocalGiantCond P G ↔ Tendsto
      (fun k ↦ limsup
        (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P) atTop)
      atTop (𝓝 0) := by rfl

/-- Asymmetric pair-count condition (`eq: number of vertices with large out and in components
version 2`, Remark 1.5) using `N_n^k(2)`. -/
def OneWayAlmostLocalGiantCond {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) : Prop :=
  Tendsto
    (fun k ↦ limsup
      (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (oneWayLargePairCount (G n ω) k : ℝ) ∂P) atTop)
    atTop (𝓝 0)

lemma oneWayAlmostLocalGiantCond_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) :
    OneWayAlmostLocalGiantCond P G ↔ Tendsto
      (fun k ↦ limsup
        (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (oneWayLargePairCount (G n ω) k : ℝ) ∂P) atTop)
      atTop (𝓝 0) := by rfl

/-- **Remark 1.5** (`lem: relation between two counts`): `AlmostLocalGiantCond P G` is equivalent
to `OneWayAlmostLocalGiantCond P G`. -/
theorem almostLocalGiantCond_iff_oneWay {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) :
    AlmostLocalGiantCond P G ↔ OneWayAlmostLocalGiantCond P G := by
  let a : ℕ → ℕ → ℝ := fun k n ↦
    ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P
  let b : ℕ → ℕ → ℝ := fun k n ↦
    ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (oneWayLargePairCount (G n ω) k : ℝ) ∂P
  have ha_nonneg : ∀ k n, 0 ≤ a k n := fun k n ↦
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  have hb_nonneg : ∀ k n, 0 ≤ b k n := fun k n ↦
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  have ha_le : ∀ k n, a k n ≤ 1 := fun k n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a]
    · have hint : ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P ≤ (n : ℝ) ^ 2 := by
        calc ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P
            ≤ ∫ _ : Ω, (n : ℝ) ^ 2 ∂P := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
                (integrable_const _) (Eventually.of_forall fun ω ↦ ?_)
              have hle := largePairCount_le_card_sq (G n ω) k
              rw [Fintype.card_fin] at hle
              dsimp only
              exact_mod_cast hle
          _ = (n : ℝ) ^ 2 := by simp
      calc ((n : ℝ) ^ 2)⁻¹ * ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P
          ≤ ((n : ℝ) ^ 2)⁻¹ * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr (sq_nonneg _))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hn.ne'))
  have hcomp : ∀ k n, b k n ≤ a k n ∧ a k n ≤ 2 * b k n := fun k n ↦ by
    have hIntN : Integrable (fun ω ↦ (largePairCount (G n ω) k : ℝ)) P := by
      refine Integrable.of_bound
        (measurable_of_isRandomDigraph (hGm n)
          fun D ↦ (largePairCount D k : ℝ)).aestronglyMeasurable
        ((n : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
      have hle := largePairCount_le_card_sq (G n ω) k
      rw [Fintype.card_fin] at hle
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hle
    have hIntOne : Integrable (fun ω ↦ (oneWayLargePairCount (G n ω) k : ℝ)) P := by
      refine Integrable.of_bound
        (measurable_of_isRandomDigraph (hGm n)
          fun D ↦ (oneWayLargePairCount D k : ℝ)).aestronglyMeasurable
        ((n : ℝ) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
      have hle := (oneWayLargePairCount_le_and_le_two_mul (G n ω) k).1.trans
        (largePairCount_le_card_sq (G n ω) k)
      rw [Fintype.card_fin] at hle
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hle
    have hI1 : ∫ ω, (oneWayLargePairCount (G n ω) k : ℝ) ∂P ≤
        ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P :=
      integral_mono hIntOne hIntN fun ω ↦ by
        exact_mod_cast (oneWayLargePairCount_le_and_le_two_mul (G n ω) k).1
    have hI2 : ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P ≤
        2 * ∫ ω, (oneWayLargePairCount (G n ω) k : ℝ) ∂P := by
      calc ∫ ω, (largePairCount (G n ω) k : ℝ) ∂P
          ≤ ∫ ω, (2 : ℝ) * (oneWayLargePairCount (G n ω) k : ℝ) ∂P :=
            integral_mono hIntN (hIntOne.const_mul 2) fun ω ↦ by
              exact_mod_cast (oneWayLargePairCount_le_and_le_two_mul (G n ω) k).2
        _ = 2 * ∫ ω, (oneWayLargePairCount (G n ω) k : ℝ) ∂P := integral_const_mul 2 _
    constructor
    · exact mul_le_mul_of_nonneg_left hI1 (inv_nonneg.mpr (sq_nonneg _))
    · calc a k n ≤ ((n : ℝ) ^ 2)⁻¹ * (2 * ∫ ω, (oneWayLargePairCount (G n ω) k : ℝ) ∂P) :=
            mul_le_mul_of_nonneg_left hI2 (inv_nonneg.mpr (sq_nonneg _))
        _ = 2 * b k n := by ring
  have hlim_le : ∀ k, limsup (b k) atTop ≤ limsup (a k) atTop ∧
      limsup (a k) atTop ≤ 2 * limsup (b k) atTop := fun k ↦ by
    have hbb_bdd : IsBoundedUnder (· ≤ ·) atTop (b k) :=
      Filter.isBoundedUnder_of ⟨1, fun n ↦ (hcomp k n).1.trans (ha_le k n)⟩
    have haa_bdd : IsBoundedUnder (· ≤ ·) atTop (a k) :=
      Filter.isBoundedUnder_of ⟨1, ha_le k⟩
    have hbb_cob : IsCoboundedUnder (· ≤ ·) atTop (b k) :=
      ⟨0, fun x hx ↦ by
        obtain ⟨n, hn⟩ := (eventually_map.mp hx).exists
        exact (hb_nonneg k n).trans hn⟩
    have haa_cob : IsCoboundedUnder (· ≤ ·) atTop (a k) :=
      ⟨0, fun x hx ↦ by
        obtain ⟨n, hn⟩ := (eventually_map.mp hx).exists
        exact (ha_nonneg k n).trans hn⟩
    have h2b_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ 2 * b k n) :=
      Filter.isBoundedUnder_of ⟨2, fun n ↦ by linarith [(hcomp k n).1.trans (ha_le k n)]⟩
    have h2b_cob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ 2 * b k n) :=
      ⟨0, fun x hx ↦ by
        obtain ⟨n, hn⟩ := (eventually_map.mp hx).exists
        exact (mul_nonneg zero_le_two (hb_nonneg k n)).trans hn⟩
    have h1 : limsup (b k) atTop ≤ limsup (a k) atTop :=
      limsup_le_limsup (Eventually.of_forall fun n ↦ (hcomp k n).1) hbb_cob haa_bdd
    have h2 : limsup (a k) atTop ≤ limsup (fun n : ℕ ↦ 2 * b k n) atTop :=
      limsup_le_limsup (Eventually.of_forall fun n ↦ (hcomp k n).2) haa_cob h2b_bdd
    have hmul : limsup (fun n : ℕ ↦ 2 * b k n) atTop ≤ 2 * limsup (b k) atTop := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hev := eventually_lt_add_pos_of_limsup_le hbb_bdd le_rfl (half_pos (half_pos hε))
      have hle_ep : limsup (fun n : ℕ ↦ 2 * b k n) atTop ≤ 2 * limsup (b k) atTop + ε / 2 := by
        refine limsup_le_of_le h2b_cob ?_
        filter_upwards [hev] with n hn
        linarith
      linarith
    exact ⟨h1, h2.trans hmul⟩
  have ha_nonneg_lim : ∀ k, 0 ≤ limsup (a k) atTop := fun k ↦
    le_limsup_of_frequently_le (Frequently.of_forall (ha_nonneg k))
      (Filter.isBoundedUnder_of ⟨1, ha_le k⟩)
  have hb_nonneg_lim : ∀ k, 0 ≤ limsup (b k) atTop := fun k ↦
    le_limsup_of_frequently_le (Frequently.of_forall (hb_nonneg k))
      (Filter.isBoundedUnder_of ⟨1, fun n ↦ (hcomp k n).1.trans (ha_le k n)⟩)
  constructor
  · intro ha
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha hb_nonneg_lim ?_
    exact fun k ↦ (hlim_le k).1
  · intro hb
    have h2 : Tendsto (fun k ↦ 2 * limsup (b k) atTop) atTop (𝓝 0) := by
      simpa using hb.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 ha_nonneg_lim ?_
    exact fun k ↦ (hlim_le k).2

/-- Acyclicity of the `r`-ball (`1 ≤ r`) lifted to `RootedDigraphSpace`. -/
def IsFBBallAcyclic (r : ℕ) (hr : 1 ≤ r) (x : RootedDigraphSpace) : Prop :=
  IsAcyclicSpace (ballClass r hr x)

theorem isFBBallAcyclic_of_ballClass_eq {r : ℕ} (hr : 1 ≤ r) {x y : RootedDigraphSpace}
    (h : ballClass r hr x = ballClass r hr y) :
    IsFBBallAcyclic r hr x ↔ IsFBBallAcyclic r hr y := by
  rw [IsFBBallAcyclic, IsFBBallAcyclic, h]

theorem isAcyclicSpace_iff_forall_isFBBallAcyclic (x : RootedDigraphSpace) :
    IsAcyclicSpace x ↔ ∀ r : ℕ, IsFBBallAcyclic (r + 1) (Nat.succ_pos r) x := by
  obtain ⟨g, rfl⟩ := exists_toRootedDigraphSpace x
  obtain ⟨eg⟩ :=
    isPointedDigraphIso_iff.mp (isFBConnected_toPointedIso_fbReachDigraph g.root_fbConnected)
  have hL : IsAcyclicSpace (toRootedDigraphSpace g.digraph g.root g.root_ballFinite) ↔
      g.digraph.IsAcyclic := by
    rw [isAcyclicSpace_toRootedDigraphSpace_iff]
    exact eg.toIso.isAcyclic_iff
  have hR : ∀ r : ℕ,
      IsFBBallAcyclic (r + 1) (Nat.succ_pos r)
          (toRootedDigraphSpace g.digraph g.root g.root_ballFinite) ↔
        (fbBallDigraph g.digraph g.root (r + 1)).IsAcyclic := fun r ↦ by
    rw [IsFBBallAcyclic, ballClass_toRootedDigraphSpace, isAcyclicSpace_toRootedDigraphSpace_iff]
    obtain ⟨eb⟩ := isPointedDigraphIso_iff.mp (isFBConnected_toPointedIso_fbReachDigraph
      (isFBConnected_fbBallDigraph g.digraph g.root (Nat.succ_pos r)))
    exact eb.toIso.isAcyclic_iff
  simp_rw [hL, hR]
  constructor
  · intro h r
    exact h.induce _
  · intro h
    rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
    intro v p
    obtain ⟨r₀, hr₀⟩ := g.root_fbConnected.exists_ball v
    let R := r₀ + p.length + 1
    have hp : ∀ y ∈ p.vertices, y ∈ fbBallSet g.digraph g.root R := by
      intro y hy
      rw [mem_fbBallSet_iff, min_lt_iff] at hr₀ ⊢
      have hy1 := arrowWalk_edist_end_le_length p hy
      have hy2 := arrowWalk_edist_start_le_length p hy
      rcases hr₀ with h1 | h2
      · left
        have htri : g.digraph.edist y g.root ≤
            g.digraph.edist y v + g.digraph.edist v g.root :=
          g.digraph.edist_triangle y v g.root
        have hsum : g.digraph.edist y v + g.digraph.edist v g.root <
            ((p.length : ℕ∞) + (r₀ : ℕ∞)) :=
          WithTop.add_lt_add_of_le_of_lt
            (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy1) hy1 h1
        have hlt : (p.length : ℕ∞) + (r₀ : ℕ∞) < ((R : ℕ) : ℕ∞) := by
          norm_cast; omega
        exact htri.trans_lt (hsum.trans hlt)
      · right
        have htri : g.digraph.edist g.root y ≤
            g.digraph.edist g.root v + g.digraph.edist v y :=
          g.digraph.edist_triangle g.root v y
        have hsum : g.digraph.edist g.root v + g.digraph.edist v y <
            ((r₀ : ℕ∞) + (p.length : ℕ∞)) :=
          WithTop.add_lt_add_of_lt_of_le
            (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hy2) h2 hy2
        have hlt : (r₀ : ℕ∞) + (p.length : ℕ∞) < ((R : ℕ) : ℕ∞) := by
          norm_cast; omega
        exact htri.trans_lt (hsum.trans hlt)
    have hR := h (r₀ + p.length)
    rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero] at hR
    have hlen := hR ⟨v, hp v (start_mem_arrowWalk_vertices p)⟩ (liftArrowWalkInduce p hp)
    rw [length_liftArrowWalkInduce] at hlen
    exact hlen

theorem measurableSet_isAcyclicSpace :
    MeasurableSet {x : RootedDigraphSpace | IsAcyclicSpace x} := by
  have heq : {x : RootedDigraphSpace | IsAcyclicSpace x} =
      ⋂ r : ℕ, {x : RootedDigraphSpace | IsFBBallAcyclic (r + 1) (Nat.succ_pos r) x} := by
    ext x
    simp [isAcyclicSpace_iff_forall_isFBBallAcyclic]
  rw [heq]
  exact MeasurableSet.iInter fun r ↦
    measurableSet_of_ballClass (Nat.succ_pos r) fun _ _ h ↦
      isFBBallAcyclic_of_ballClass_eq _ h

/-- Locally tree-like random digraph sequence (`Definition 1.7`): `(G_n)` converges locally in
probability in the forward-backward sense to `(G, o) \sim \mu` which is almost surely acyclic
(every vertex has singleton SCC). -/
def IsLocallyTreeLike {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) (μ : ProbabilityMeasure RootedDigraphSpace) : Prop :=
  TendstoFBLocalInProb P G μ ∧
    (μ : Measure RootedDigraphSpace) {x : RootedDigraphSpace | IsAcyclicSpace x} = 1

lemma isLocallyTreeLike_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : (n : ℕ) → Ω → Digraph (Fin n)) (μ : ProbabilityMeasure RootedDigraphSpace) :
    IsLocallyTreeLike P G μ ↔ TendstoFBLocalInProb P G μ ∧
      (μ : Measure RootedDigraphSpace) {x : RootedDigraphSpace | IsAcyclicSpace x} = 1 := by rfl

theorem isLocallyTreeLike_iff_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : (n : ℕ) → Ω → Digraph (Fin n)} {μ : ProbabilityMeasure RootedDigraphSpace} :
    IsLocallyTreeLike P G μ ↔
      TendstoFBLocalInProb P G μ ∧ ∀ᵐ x ∂(μ : Measure RootedDigraphSpace), IsAcyclicSpace x := by
  rw [isLocallyTreeLike_def, ← MeasureTheory.prob_compl_eq_zero_iff measurableSet_isAcyclicSpace,
    MeasureTheory.ae_iff]
  rfl

end LocalConvergenceModes

end Papers.arxiv_2403_02137
