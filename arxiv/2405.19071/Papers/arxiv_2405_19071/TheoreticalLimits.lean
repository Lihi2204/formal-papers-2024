module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "Computational bounds on randomized algorithms for online bin stretching",
   arXiv:2405.19071 (v1), https://arxiv.org/abs/2405.19071. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Theoretical Limits of Countable Mixtures of Deterministic Strategies

This module formalizes under standard Lean axioms the game-theoretic separation results of Lhomme,
Catusse, and Brauner (`arXiv:2405.19071v1`) showing that randomized strategies cannot in general be
approximated by finite or countable mixtures of deterministic strategies, even when the payoff
function is bounded in `[0, 1]`.

## Main declarations

* `Papers.arxiv_2405_19071.FiniteMixedStrategy`,
  `Papers.arxiv_2405_19071.IsInFiniteMixtureClass`,
  `Papers.arxiv_2405_19071.CountableMixedStrategy`,
  `Papers.arxiv_2405_19071.IsCountablySupportedStrategy`, and
  `Papers.arxiv_2405_19071.isCountablySupportedStrategy_iff_exists_countableMixedStrategy`:
  finite mixtures $\mathcal{M}_k$, countable mixtures of deterministic strategies, countably
  supported probability measures, and their equivalence on spaces with measurable singletons.
* `Papers.arxiv_2405_19071.unboundedGuessPayoff`,
  `Papers.arxiv_2405_19071.exists_pos_gt_unboundedGuessPayoff`,
  `Papers.arxiv_2405_19071.iSup_lintegral_unboundedGuessPayoff_pos_eq_top`,
  `Papers.arxiv_2405_19071.exists_pos_not_integrable_or_gt_integral_unboundedGuessPayoff`, and
  `Papers.arxiv_2405_19071.integral_exponentialPDFReal_mul_unboundedGuessPayoff_le`:
  the proximity-guessing payoff $|x - y|^{-1/2}$ ($x \neq y$), worst-case $+\infty$ for pure and
  countably-supported strategies on $(0, \infty)$, and the uniform $2\sqrt{\pi}$ upper bound for
  the unit-rate exponential strategy `ProbabilityTheory.expMeasure 1`.
* `Papers.arxiv_2405_19071.DigitMove`, `Papers.arxiv_2405_19071.digitSeqEquiv`,
  `Papers.arxiv_2405_19071.insertMoveAt`, `Papers.arxiv_2405_19071.boundedGuessPayoff`,
  `Papers.arxiv_2405_19071.tsum_boundedGuessPayoff_self_eq_one`,
  `Papers.arxiv_2405_19071.exists_integral_boundedGuessPayoff_eq_one_of_countablySupported`,
  `Papers.arxiv_2405_19071.uniformDigitMeasure`, `Papers.arxiv_2405_19071.guessSlotProb`,
  `Papers.arxiv_2405_19071.guessSlotProb_eq_zero`,
  `Papers.arxiv_2405_19071.integral_boundedGuessPayoff_uniformDigitMeasure`, and
  `Papers.arxiv_2405_19071.bounded_game_countable_vs_behavioral_separation`:
  the bounded $\{0, 1\}$ digit-sequence guessing game on $\{0, \dots, 9\}^{\mathbb{N}}$ separating
  countable mixtures (worst-case $1$) from the i.i.d. uniform digit strategy (expected payoff $0$).

## Source correspondence

* Section 4.4 (`\subsection{A theoretical limit of the computational approach}`, lines 930–978 of
  `source_2.tex`): finite/countable mixtures (lines 932–933),
  first game example on $(0, \infty)$ (lines 934–938), and second game example on
  $\{0, \dots, 9\}^{\mathbb{N}}$ (lines 941–977).

## Formalization Notes

None identified in Section 4.4.
-/

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Papers.arxiv_2405_19071

/-! ### Finite and Countable Mixtures of Deterministic Strategies -/

/-- A mixed strategy belonging to the finite mixture class $\mathcal{M}_k$, represented by `k`
deterministic strategies in `X` together with nonnegative probability weights summing to `1`. -/
structure FiniteMixedStrategy (X : Type*) (k : ℕ) where
  /-- The `k` deterministic strategies combined by the finite mixture. -/
  pure : Fin k → X
  /-- Probability weight assigned to each deterministic strategy. -/
  weight : Fin k → ℝ
  /-- Every probability weight is nonnegative. -/
  weight_nonneg : ∀ i : Fin k, 0 ≤ weight i
  /-- The probability weights sum to `1`. -/
  sum_weight : ∑ i : Fin k, weight i = 1

/-- Any inhabited `FiniteMixedStrategy X k` forces `0 < k`. -/
theorem FiniteMixedStrategy.pos {X : Type*} {k : ℕ} (σ : FiniteMixedStrategy X k) : 0 < k := by
  by_contra hk
  rcases Nat.eq_zero_of_not_pos hk with rfl
  have h := σ.sum_weight
  simp at h

/-- Uniform mixture over `k` deterministic strategies for `k ≠ 0`. -/
noncomputable def FiniteMixedStrategy.uniform {X : Type*} {k : ℕ} [NeZero k]
    (pure : Fin k → X) : FiniteMixedStrategy X k where
  pure := pure
  weight := fun _ ↦ (k : ℝ)⁻¹
  weight_nonneg := fun _ ↦ by positivity
  sum_weight := by simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_ne_zero.mpr (NeZero.ne k)]

/-- The probability measure on `X` induced by a finite mixture of `k` deterministic strategies. -/
noncomputable def FiniteMixedStrategy.toMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    (σ : FiniteMixedStrategy X k) : Measure X :=
  ∑ i : Fin k, ENNReal.ofReal (σ.weight i) • Measure.dirac (σ.pure i)

theorem FiniteMixedStrategy.toMeasure_def {X : Type*} [MeasurableSpace X] {k : ℕ}
    (σ : FiniteMixedStrategy X k) :
    σ.toMeasure = ∑ i : Fin k, ENNReal.ofReal (σ.weight i) • Measure.dirac (σ.pure i) := rfl

instance FiniteMixedStrategy.instIsProbabilityMeasure {X : Type*} [MeasurableSpace X] {k : ℕ}
    (σ : FiniteMixedStrategy X k) : IsProbabilityMeasure σ.toMeasure where
  measure_univ := by
    rw [FiniteMixedStrategy.toMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ .univ,
      tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply' _ .univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ σ.weight_nonneg i), σ.sum_weight,
      ENNReal.ofReal_one]

/-- Membership of a measure on `X` in the finite mixture class $\mathcal{M}_k$ of mixtures of `k`
deterministic strategies. -/
def IsInFiniteMixtureClass {X : Type*} [MeasurableSpace X] (k : ℕ) (μ : Measure X) : Prop :=
  ∃ σ : FiniteMixedStrategy X k, σ.toMeasure = μ

theorem isInFiniteMixtureClass_def {X : Type*} [MeasurableSpace X] (k : ℕ) (μ : Measure X) :
    IsInFiniteMixtureClass k μ ↔ ∃ σ : FiniteMixedStrategy X k, σ.toMeasure = μ := Iff.rfl

/-- A mixed strategy defined as a probability distribution over a countable sequence of
deterministic strategies in `X`. -/
structure CountableMixedStrategy (X : Type*) where
  /-- The countable sequence of deterministic strategies. -/
  pure : ℕ → X
  /-- Probability weight assigned to each deterministic strategy in the sequence. -/
  weight : ℕ → ℝ
  /-- Every probability weight is nonnegative. -/
  weight_nonneg : ∀ n : ℕ, 0 ≤ weight n
  /-- The sequence of probability weights is summable. -/
  summable_weight : Summable weight
  /-- The probability weights sum to `1`. -/
  tsum_weight : ∑' n : ℕ, weight n = 1

/-- Degenerate countable mixed strategy concentrating mass `1` on a single deterministic move. -/
def CountableMixedStrategy.single {X : Type*} (x : X) : CountableMixedStrategy X where
  pure := fun _ ↦ x
  weight := fun n ↦ if n = 0 then 1 else 0
  weight_nonneg := fun n ↦ by split_ifs <;> norm_num
  summable_weight := summable_of_ne_finset_zero (s := {0}) (fun n hn ↦ by simp at hn; simp [hn])
  tsum_weight := by rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp

/-- Countable mixed strategy assigning geometric weights `2^{-(n+1)}` to any sequence of moves. -/
noncomputable def CountableMixedStrategy.geometric {X : Type*} (pure : ℕ → X) :
    CountableMixedStrategy X where
  pure := pure
  weight := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  weight_nonneg := fun _ ↦ by positivity
  summable_weight := by simpa [pow_succ'] using (summable_geometric_two.mul_left (1 / 2 : ℝ))
  tsum_weight := by
    have h : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
      funext (fun _ ↦ by ring)
    rw [h, tsum_mul_left, tsum_geometric_two]; norm_num

/-- Every finite mixed strategy in $\mathcal{M}_k$ embeds canonically as a countable mixed
strategy padded by zero weights past index `k`. -/
def FiniteMixedStrategy.toCountable {X : Type*} {k : ℕ}
    (σ : FiniteMixedStrategy X k) : CountableMixedStrategy X where
  pure := fun n ↦ if h : n < k then σ.pure ⟨n, h⟩ else σ.pure ⟨0, σ.pos⟩
  weight := fun n ↦ if h : n < k then σ.weight ⟨n, h⟩ else 0
  weight_nonneg := fun n ↦ by split_ifs with h; exacts [σ.weight_nonneg ⟨n, h⟩, le_rfl]
  summable_weight :=
    summable_of_ne_finset_zero (s := Finset.range k) (fun _ hn ↦
      dite_eq_right (Finset.mem_range.not.mp hn))
  tsum_weight := by
    rw [tsum_eq_sum (s := Finset.range k) (fun _ hn ↦
      dite_eq_right (Finset.mem_range.not.mp hn)), ← Fin.sum_univ_eq_sum_range, ← σ.sum_weight]
    exact Finset.sum_congr rfl (fun i _ ↦ dite_eq_left i.2)

/-- Every countable mixed strategy has at least one index with strictly positive weight. -/
theorem CountableMixedStrategy.exists_weight_pos {X : Type*} (σ : CountableMixedStrategy X) :
    ∃ n : ℕ, 0 < σ.weight n := by
  by_contra h
  push Not at h
  have hzero : ∀ n : ℕ, σ.weight n = 0 := fun n ↦ le_antisymm (h n) (σ.weight_nonneg n)
  linarith [σ.tsum_weight, (by simp [hzero] : ∑' n : ℕ, σ.weight n = 0)]

/-- The probability measure on `X` induced by a countable mixed strategy. -/
noncomputable def CountableMixedStrategy.toMeasure {X : Type*} [MeasurableSpace X]
    (σ : CountableMixedStrategy X) : Measure X :=
  Measure.sum (fun n : ℕ ↦ ENNReal.ofReal (σ.weight n) • Measure.dirac (σ.pure n))

theorem CountableMixedStrategy.toMeasure_def {X : Type*} [MeasurableSpace X]
    (σ : CountableMixedStrategy X) :
    σ.toMeasure =
      Measure.sum (fun n : ℕ ↦ ENNReal.ofReal (σ.weight n) • Measure.dirac (σ.pure n)) := rfl

@[simp, grind =]
theorem CountableMixedStrategy.toMeasure_apply {X : Type*} [MeasurableSpace X]
    (σ : CountableMixedStrategy X) {s : Set X} (hs : MeasurableSet s) :
    σ.toMeasure s = ∑' n : ℕ, ENNReal.ofReal (σ.weight n) * s.indicator 1 (σ.pure n) := by
  rw [CountableMixedStrategy.toMeasure_def, Measure.sum_apply _ hs]
  simp [Measure.dirac_apply' _ hs]

instance CountableMixedStrategy.instIsProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (σ : CountableMixedStrategy X) : IsProbabilityMeasure σ.toMeasure where
  measure_univ := by
    rw [σ.toMeasure_apply .univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg σ.weight_nonneg σ.summable_weight, σ.tsum_weight,
      ENNReal.ofReal_one]

/-- Embedding a finite mixed strategy into `CountableMixedStrategy` preserves its measure. -/
@[simp, grind =]
theorem FiniteMixedStrategy.toMeasure_toCountable {X : Type*} [MeasurableSpace X] {k : ℕ}
    (σ : FiniteMixedStrategy X k) : σ.toCountable.toMeasure = σ.toMeasure := by
  ext s hs
  rw [CountableMixedStrategy.toMeasure_apply _ hs]
  trans ∑ i : Fin k, ENNReal.ofReal (σ.weight i) * s.indicator 1 (σ.pure i)
  · rw [tsum_eq_sum (s := Finset.range k) (fun n hn ↦ by
      dsimp only [FiniteMixedStrategy.toCountable]
      rw [dite_eq_right (Finset.mem_range.not.mp hn), ENNReal.ofReal_zero, zero_mul]),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    dsimp only [FiniteMixedStrategy.toCountable]
    rw [dite_eq_left i.2, dite_eq_left i.2]
  · rw [FiniteMixedStrategy.toMeasure_def, ← Measure.sum_fintype, Measure.sum_apply _ hs,
      tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]

/-- Lebesgue integral against the measure induced by a countable mixed strategy. -/
theorem CountableMixedStrategy.lintegral_toMeasure {X : Type*} [MeasurableSpace X]
    (σ : CountableMixedStrategy X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂σ.toMeasure = ∑' n : ℕ, ENNReal.ofReal (σ.weight n) * g (σ.pure n) := by
  rw [CountableMixedStrategy.toMeasure_def, lintegral_sum_measure]
  exact tsum_congr (fun n ↦ by rw [lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul])

/-- A probability measure `μ` on `X` represents a countably-supported randomized strategy when it
assigns full mass (`μ Sᶜ = 0`) to some countable subset `S ⊆ X`. -/
def IsCountablySupportedStrategy {X : Type*} [MeasurableSpace X] (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ S : Set X, S.Countable ∧ μ Sᶜ = 0

theorem isCountablySupportedStrategy_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    IsCountablySupportedStrategy μ ↔
      IsProbabilityMeasure μ ∧ ∃ S : Set X, S.Countable ∧ μ Sᶜ = 0 := Iff.rfl

/-- Every `CountableMixedStrategy` on a space with measurable singletons induces a
countably-supported probability measure concentrated on `Set.range σ.pure`. -/
theorem CountableMixedStrategy.isCountablySupportedStrategy {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (σ : CountableMixedStrategy X) :
    IsCountablySupportedStrategy σ.toMeasure := by
  refine ⟨inferInstance, Set.range σ.pure, Set.countable_range σ.pure, ?_⟩
  rw [CountableMixedStrategy.toMeasure_def, Measure.sum_apply_eq_zero]
  intro n
  rw [smul_apply, Measure.dirac_apply, Set.indicator_of_notMem (by simp), smul_eq_mul, mul_zero]

/-- Every measure in $\mathcal{M}_k$ on a space with measurable singletons is countably
supported. -/
theorem IsInFiniteMixtureClass.isCountablySupportedStrategy {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {k : ℕ} {μ : Measure X} (hμ : IsInFiniteMixtureClass k μ) :
    IsCountablySupportedStrategy μ := by
  rcases hμ with ⟨σ, rfl⟩
  exact σ.toMeasure_toCountable ▸ σ.toCountable.isCountablySupportedStrategy

/-- If `μ` is a countably-supported probability measure also assigning zero mass to `Tᶜ`, then
there exists `x₀ ∈ T` with strictly positive singleton mass `0 < μ {x₀}`. -/
theorem IsCountablySupportedStrategy.exists_mem_singleton_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : IsCountablySupportedStrategy μ) {T : Set X} (hT : μ Tᶜ = 0) :
    ∃ x₀ ∈ T, 0 < μ {x₀} := by
  rcases hμ with ⟨hprob, S, hS_count, hS_compl⟩
  have hST_count : (S ∩ T).Countable := hS_count.mono Set.inter_subset_left
  have hST_compl : μ (S ∩ T)ᶜ = 0 := Set.compl_inter S T ▸ measure_union_null hS_compl hT
  by_contra hzero
  push Not at hzero
  have hS_zero : μ (S ∩ T) = 0 :=
    measure_mono_null (fun x hx ↦ Set.mem_biUnion hx rfl)
      ((measure_biUnion_null_iff hST_count).mpr (fun x hx ↦ le_bot_iff.mp (hzero x hx.2)))
  have huniv : 1 ≤ μ (S ∩ T) + μ (S ∩ T)ᶜ := by
    rw [← measure_univ (μ := μ), ← Set.union_compl_self (S ∩ T)]
    exact measure_union_le (S ∩ T) (S ∩ T)ᶜ
  rw [hS_zero, hST_compl, zero_add] at huniv
  exact absurd huniv (by simp)

/-- Any countably-supported probability measure on `X` admits a point `x₀` with `0 < μ {x₀}`. -/
theorem IsCountablySupportedStrategy.exists_singleton_pos {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : IsCountablySupportedStrategy μ) : ∃ x₀ : X, 0 < μ {x₀} := by
  obtain ⟨x₀, _, hx₀⟩ := hμ.exists_mem_singleton_pos (T := Set.univ) (by simp)
  exact ⟨x₀, hx₀⟩

/-- On any measurable space with measurable singletons, a measure is a countably-supported
probability strategy if and only if it arises from an explicit `CountableMixedStrategy`. -/
theorem isCountablySupportedStrategy_iff_exists_countableMixedStrategy {X : Type*}
    [MeasurableSpace X] [MeasurableSingletonClass X] (μ : Measure X) :
    IsCountablySupportedStrategy μ ↔ ∃ σ : CountableMixedStrategy X, σ.toMeasure = μ := by
  refine ⟨fun hμ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ σ.isCountablySupportedStrategy⟩
  classical
  rcases hμ with ⟨hprob, S, hS_count, hS_compl⟩
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne; simp only [Set.compl_empty, measure_univ] at hS_compl
    exact one_ne_zero hS_compl
  obtain ⟨f, hf_range⟩ := hS_count.exists_eq_range hS_ne
  let firstHit : ℕ → Prop := fun n ↦ ∀ m < n, f m ≠ f n
  have hmemS : ∀ n : ℕ, f n ∈ S := fun n ↦ hf_range ▸ ⟨n, rfl⟩
  have hex_n : ∀ s : S, ∃ n : ℕ, f n = s.1 := fun s ↦ hf_range.symm ▸ s.2
  let e : {n : ℕ // firstHit n} ≃ S :=
    { toFun := fun n ↦ ⟨f n.1, hmemS n.1⟩
      invFun := fun s ↦ ⟨Nat.find (hex_n s),
        fun m hm h_eq ↦ Nat.find_min (hex_n s) hm (h_eq.trans (Nat.find_spec (hex_n s)))⟩
      left_inv := fun ⟨n, hn⟩ ↦ Subtype.ext <|
        (lt_or_eq_of_le (Nat.find_min' (hex_n ⟨f n, hmemS n⟩) rfl)).resolve_left
          (fun hlt ↦ hn _ hlt (Nat.find_spec (hex_n ⟨f n, hmemS n⟩)))
      right_inv := fun s ↦ Subtype.ext (Nat.find_spec (hex_n s)) }
  let wENN : ℕ → ℝ≥0∞ := fun n ↦ if firstHit n then μ {f n} else 0
  have hw_ne_top : ∀ n : ℕ, wENN n ≠ ⊤ := fun n ↦ by
    dsimp only [wENN]; split_ifs; exacts [measure_ne_top μ {f n}, ENNReal.zero_ne_top]
  have hμ_eq_sum : ∀ A : Set X, MeasurableSet A →
      μ A = ∑' n : ℕ, wENN n * A.indicator 1 (f n) := by
    intro A hA
    have hdiff : μ (A \ S) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl (s := A) (t := S)) hS_compl
    have hsplit : μ A = μ (A ∩ S) := by
      have h := measure_inter_add_sdiff A hS_count.measurableSet (μ := μ)
      rw [hdiff, add_zero] at h; exact h.symm
    have : Countable S := hS_count.to_subtype
    have h_union : A ∩ S = ⋃ s : S, if s.1 ∈ A then ({s.1} : Set X) else ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Subtype.exists]
      refine ⟨fun ⟨hxA, hxS⟩ ↦ ⟨x, hxS, by simp [hxA]⟩, fun ⟨y, hyS, hy⟩ ↦ ?_⟩
      by_cases hyA : y ∈ A
      · simp only [hyA, ↓reduceIte, Set.mem_singleton_iff] at hy; exact hy ▸ ⟨hyA, hyS⟩
      · simp [hyA] at hy
    rw [hsplit, h_union, measure_iUnion]
    · trans ∑' s : S, (if s.1 ∈ A then μ {s.1} else 0)
      · exact tsum_congr (fun s ↦ by split_ifs <;> simp)
      · rw [← e.tsum_eq]
        change (∑' c : ↑{n : ℕ | firstHit n}, if f c.1 ∈ A then μ {f c.1} else 0) = _
        rw [tsum_subtype (s := {n : ℕ | firstHit n}) (fun n ↦ if f n ∈ A then μ {f n} else 0)]
        refine tsum_congr (fun n ↦ ?_)
        by_cases h1 : firstHit n <;> by_cases h2 : f n ∈ A <;> simp [Set.indicator, wENN, h1, h2]
    · intro i j hij; simp only [Function.onFun]
      split_ifs with hi hj
      · exact Set.disjoint_singleton.mpr (fun hval ↦ hij (Subtype.ext hval))
      all_goals simp
    · intro s; split_ifs; exacts [measurableSet_singleton s.1, .empty]
  have htsum_wENN : ∑' n : ℕ, wENN n = 1 := by
    simpa using (hμ_eq_sum Set.univ .univ).symm.trans measure_univ
  have hsum_ne_top : (∑' n : ℕ, wENN n) ≠ ⊤ := htsum_wENN ▸ ENNReal.one_ne_top
  refine ⟨⟨f, fun n ↦ (wENN n).toReal, fun _ ↦ ENNReal.toReal_nonneg,
    ENNReal.summable_toReal hsum_ne_top, by
      rw [← ENNReal.tsum_toReal_eq hw_ne_top, htsum_wENN, ENNReal.toReal_one]⟩, ?_⟩
  ext A hA
  rw [CountableMixedStrategy.toMeasure_apply _ hA, hμ_eq_sum A hA]
  exact tsum_congr (fun n ↦ by dsimp only; rw [ENNReal.ofReal_toReal (hw_ne_top n)])

/-- Any probability measure whose singletons all have measure `0` is not countably supported. -/
theorem not_isCountablySupportedStrategy_of_singleton_eq_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hsingle : ∀ x : X, μ {x} = 0) : ¬ IsCountablySupportedStrategy μ := by
  intro hμ
  obtain ⟨x₀, hx₀⟩ := hμ.exists_singleton_pos
  exact lt_irrefl 0 (hsingle x₀ ▸ hx₀)

/-! ### Unbounded Guessing Game on Positive Reals -/

/-- The unbounded proximity-guessing payoff $f(x, y) = |x - y|^{-1/2}$ for $x \neq y$ and $0$ on
the diagonal $x = y$. -/
noncomputable def unboundedGuessPayoff (x y : ℝ) : ℝ :=
  if x ≠ y then 1 / Real.sqrt |x - y| else 0

theorem unboundedGuessPayoff_def (x y : ℝ) :
    unboundedGuessPayoff x y = if x ≠ y then 1 / Real.sqrt |x - y| else 0 := rfl

@[simp, grind =]
theorem unboundedGuessPayoff_self (x : ℝ) : unboundedGuessPayoff x x = 0 := by
  simp [unboundedGuessPayoff]

theorem unboundedGuessPayoff_of_ne {x y : ℝ} (h : x ≠ y) :
    unboundedGuessPayoff x y = 1 / Real.sqrt |x - y| := by simp [unboundedGuessPayoff, h]

@[simp]
theorem unboundedGuessPayoff_nonneg (x y : ℝ) : 0 ≤ unboundedGuessPayoff x y := by
  rw [unboundedGuessPayoff_def]; split_ifs; exacts [by positivity, le_rfl]

theorem unboundedGuessPayoff_symm (x y : ℝ) :
    unboundedGuessPayoff x y = unboundedGuessPayoff y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [unboundedGuessPayoff_of_ne h, unboundedGuessPayoff_of_ne (Ne.symm h), abs_sub_comm]

@[fun_prop]
theorem measurable_unboundedGuessPayoff_uncurry :
    Measurable (Function.uncurry unboundedGuessPayoff) :=
  Measurable.ite isClosed_diagonal.isOpen_compl.measurableSet (by fun_prop) measurable_const

@[fun_prop]
theorem measurable_unboundedGuessPayoff_left (y : ℝ) :
    Measurable (fun x : ℝ ↦ unboundedGuessPayoff x y) :=
  measurable_unboundedGuessPayoff_uncurry.comp (measurable_id.prodMk measurable_const)

@[fun_prop]
theorem measurable_unboundedGuessPayoff_right (x : ℝ) :
    Measurable (fun y : ℝ ↦ unboundedGuessPayoff x y) :=
  measurable_unboundedGuessPayoff_uncurry.comp (measurable_const.prodMk measurable_id)

/-- Against any deterministic move `x ≥ 0` (in particular any `x > 0`), the adversary can pick a
positive real `y > 0` achieving an arbitrarily large payoff `> B`. -/
theorem exists_pos_gt_unboundedGuessPayoff {x : ℝ} (hx : 0 ≤ x) (B : ℝ) :
    ∃ y : ℝ, 0 < y ∧ B < unboundedGuessPayoff x y := by
  let M : ℝ := max B 1 + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := 1 / M ^ 2
  have hδ_pos : 0 < δ := by positivity
  refine ⟨x + δ, by linarith, ?_⟩
  rw [unboundedGuessPayoff_of_ne (by linarith),
    show x - (x + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
  dsimp only [δ]
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hM_pos.le, one_div_one_div]
  linarith [le_max_left B 1]

/-- In `ℝ≥0∞`, every deterministic positive-real move `x > 0` has worst-case payoff `⊤` (`+∞`)
over positive-real adversary responses `y > 0`. -/
theorem iSup_unboundedGuessPayoff_pos_eq_top {x : ℝ} (hx : 0 < x) :
    (⨆ y : {y : ℝ // 0 < y}, ENNReal.ofReal (unboundedGuessPayoff x y.1)) = ⊤ := by
  rw [iSup_eq_top]
  intro b hb_lt_top
  obtain ⟨y, hy_pos, hyB⟩ := exists_pos_gt_unboundedGuessPayoff hx.le (b.toReal + 1)
  refine ⟨⟨y, hy_pos⟩, ?_⟩
  rw [(ENNReal.ofReal_toReal hb_lt_top.ne).symm]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hyB)).mpr (by linarith)

/-- Against any countably-supported probability strategy `μ` on `(0, ∞)` (`μ (Set.Ioi 0)ᶜ = 0`),
for every `B : ℝ` there exists `y > 0` whose `ℝ≥0∞` expected payoff exceeds `ENNReal.ofReal B`. -/
theorem exists_pos_lintegral_unboundedGuessPayoff_gt {μ : Measure ℝ}
    (hμ : IsCountablySupportedStrategy μ) (hpos : μ (Set.Ioi 0)ᶜ = 0) (B : ℝ) :
    ∃ y : ℝ, 0 < y ∧ ENNReal.ofReal B < ∫⁻ x, ENNReal.ofReal (unboundedGuessPayoff x y) ∂μ := by
  obtain ⟨x₀, hx₀_pos, hμ_x₀⟩ := hμ.exists_mem_singleton_pos hpos
  have hx₀_ne_top : μ {x₀} ≠ ⊤ := by rcases hμ with ⟨_, _⟩; exact measure_ne_top μ {x₀}
  let p₀ : ℝ := (μ {x₀}).toReal
  have hp₀_pos : 0 < p₀ := ENNReal.toReal_pos hμ_x₀.ne' hx₀_ne_top
  let M : ℝ := (max B 1 + 1) / p₀
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := 1 / M ^ 2
  have hδ_pos : 0 < δ := by positivity
  let y : ℝ := x₀ + δ
  refine ⟨y, by linarith [Set.mem_Ioi.mp hx₀_pos], ?_⟩
  have hval : unboundedGuessPayoff x₀ y = M := by
    rw [unboundedGuessPayoff_of_ne (by dsimp only [y]; linarith)]
    dsimp only [y]; rw [show x₀ - (x₀ + δ) = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    dsimp only [δ]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hM_pos.le]
    exact one_div_one_div M
  have hpoint_le :
      ENNReal.ofReal M * μ {x₀} ≤ ∫⁻ x, ENNReal.ofReal (unboundedGuessPayoff x y) ∂μ := by
    calc ENNReal.ofReal M * μ {x₀}
      _ = ∫⁻ x in ({x₀} : Set ℝ), ENNReal.ofReal (unboundedGuessPayoff x y) ∂μ := by
          rw [setLIntegral_congr_fun (measurableSet_singleton x₀)
            (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx, hval]), setLIntegral_const]
      _ ≤ ∫⁻ x, ENNReal.ofReal (unboundedGuessPayoff x y) ∂μ := setLIntegral_le_lintegral _ _
  have hprod : ENNReal.ofReal (max B 1 + 1) = ENNReal.ofReal M * μ {x₀} := by
    rw [(ENNReal.ofReal_toReal hx₀_ne_top).symm, ← ENNReal.ofReal_mul hM_pos.le]
    exact congrArg ENNReal.ofReal (div_mul_cancel₀ _ hp₀_pos.ne').symm
  exact lt_of_lt_of_le (hprod ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    (by linarith [le_max_left B 1])) hpoint_le

/-- Every countably-supported randomized strategy on `(0, ∞)` has worst-case expected payoff `⊤`
(`+∞`) over positive-real adversary responses `y > 0`. -/
theorem iSup_lintegral_unboundedGuessPayoff_pos_eq_top {μ : Measure ℝ}
    (hμ : IsCountablySupportedStrategy μ) (hpos : μ (Set.Ioi 0)ᶜ = 0) :
    (⨆ y : {y : ℝ // 0 < y},
      ∫⁻ x, ENNReal.ofReal (unboundedGuessPayoff x y.1) ∂μ) = ⊤ := by
  rw [iSup_eq_top]; intro b hb_lt_top
  obtain ⟨y, hy_pos, hyB⟩ := exists_pos_lintegral_unboundedGuessPayoff_gt hμ hpos (b.toReal + 1)
  exact ⟨⟨y, hy_pos⟩, (ENNReal.ofReal_toReal hb_lt_top.ne).symm ▸
    lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)) hyB⟩

/-- Real-valued Bochner-integral formulation of countable-mixture unboundedness (explicitly
guarding non-integrability): for any countably-supported strategy `μ` on `(0, ∞)` and `B : ℝ`,
there exists `y > 0` such that either `x ↦ unboundedGuessPayoff x y` is not `μ`-integrable or its
Bochner integral strictly exceeds `B`. -/
theorem exists_pos_not_integrable_or_gt_integral_unboundedGuessPayoff {μ : Measure ℝ}
    (hμ : IsCountablySupportedStrategy μ) (hpos : μ (Set.Ioi 0)ᶜ = 0) (B : ℝ) :
    ∃ y : ℝ, 0 < y ∧
      (¬ Integrable (fun x ↦ unboundedGuessPayoff x y) μ ∨
        B < ∫ x, unboundedGuessPayoff x y ∂μ) := by
  obtain ⟨y, hy_pos, hyB⟩ := exists_pos_lintegral_unboundedGuessPayoff_gt hμ hpos (max B 0)
  refine ⟨y, hy_pos, ?_⟩
  by_cases hint : Integrable (fun x ↦ unboundedGuessPayoff x y) μ
  · right
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all μ (fun x ↦ unboundedGuessPayoff_nonneg x y))] at hyB
    have hint_pos : 0 < ∫ x, unboundedGuessPayoff x y ∂μ := by
      by_contra hnp; push Not at hnp; exact not_lt_zero (ENNReal.ofReal_eq_zero.mpr hnp ▸ hyB)
    exact lt_of_le_of_lt (le_max_left B 0) ((ENNReal.ofReal_lt_ofReal_iff hint_pos).mp hyB)
  · exact Or.inl hint

/-- Sequence-weight formulation of countable-mixture unboundedness over positive reals: for any
`σ : CountableMixedStrategy ℝ` with `∀ n, 0 < σ.pure n` and `B : ℝ`, there exists `y > 0` such
that either the weighted payoff series diverges to `+∞` or its sum exceeds `B`. -/
theorem CountableMixedStrategy.exists_pos_not_summable_or_gt_tsum_unboundedGuessPayoff
    (σ : CountableMixedStrategy ℝ) (hpos : ∀ n : ℕ, 0 < σ.pure n) (B : ℝ) :
    ∃ y : ℝ, 0 < y ∧
      (¬ Summable (fun n : ℕ ↦ σ.weight n * unboundedGuessPayoff (σ.pure n) y) ∨
        B < ∑' n : ℕ, σ.weight n * unboundedGuessPayoff (σ.pure n) y) := by
  have hsupp_pos : σ.toMeasure (Set.Ioi 0)ᶜ = 0 := by
    rw [CountableMixedStrategy.toMeasure_def, Measure.sum_apply_eq_zero]; intro n
    rw [smul_apply, Measure.dirac_apply' _ measurableSet_Ioi.compl,
      Set.indicator_of_notMem (by simp [hpos n]), smul_eq_mul, mul_zero]
  obtain ⟨y, hy_pos, hyB⟩ :=
    exists_pos_lintegral_unboundedGuessPayoff_gt σ.isCountablySupportedStrategy hsupp_pos (max B 0)
  refine ⟨y, hy_pos, ?_⟩
  by_cases hsum : Summable (fun n : ℕ ↦ σ.weight n * unboundedGuessPayoff (σ.pure n) y)
  · right
    have hterm_nn : ∀ n : ℕ, 0 ≤ σ.weight n * unboundedGuessPayoff (σ.pure n) y :=
      fun n ↦ mul_nonneg (σ.weight_nonneg n) (unboundedGuessPayoff_nonneg _ _)
    rw [σ.lintegral_toMeasure (by fun_prop),
      (tsum_congr (fun n ↦ (ENNReal.ofReal_mul (σ.weight_nonneg n)).symm)).trans
        (ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum).symm] at hyB
    have htsum_pos : 0 < ∑' n : ℕ, σ.weight n * unboundedGuessPayoff (σ.pure n) y := by
      by_contra hnp; push Not at hnp; exact not_lt_zero (ENNReal.ofReal_eq_zero.mpr hnp ▸ hyB)
    exact lt_of_le_of_lt (le_max_left B 0) ((ENNReal.ofReal_lt_ofReal_iff htsum_pos).mp hyB)
  · exact Or.inl hsum

/-! ### Exponential Strategy Upper Bound `2 * √π` -/

private theorem integrableOn_exp_neg_div_sqrt_Ioi :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / Real.sqrt u) (Set.Ioi 0) := by
  refine (Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < 1 / 2)).congr_fun
    (fun u hu ↦ ?_) measurableSet_Ioi
  have hu_pos : 0 < u := hu
  dsimp only
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hu_pos.le,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

private theorem setIntegral_exp_neg_div_sqrt_Ioi :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) / Real.sqrt u = Real.sqrt Real.pi := by
  rw [← Real.Gamma_one_half_eq, Real.Gamma_eq_integral (by positivity : (0 : ℝ) < 1 / 2)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ ?_)
  have hu_pos : 0 < u := hu
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hu_pos.le,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

private theorem integrableOn_and_integral_le_Ioi_of_pos {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * unboundedGuessPayoff x y) (Set.Ioi y) ∧
      ∫ x in Set.Ioi y, Real.exp (-x) * unboundedGuessPayoff x y ≤ Real.sqrt Real.pi := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x) * unboundedGuessPayoff x y
  let τ : ℝ → ℝ := fun u ↦ u + y
  have himg : τ '' Set.Ioi (0 : ℝ) = Set.Ioi y := by
    ext x; simp only [τ, Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ by linarith, fun hx ↦ ⟨x - y, by linarith, by ring⟩⟩
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt τ 1 (Set.Ioi 0) u := fun u _ ↦
    (((hasDerivAt_id u).add (hasDerivAt_const u y)).congr_deriv (add_zero 1)).hasDerivWithinAt
  have hinj : Set.InjOn τ (Set.Ioi 0) := fun _ _ _ _ h ↦ add_right_cancel h
  have hcongr_pull : ∀ u ∈ Set.Ioi (0 : ℝ),
      |(1 : ℝ)| • g (τ u) = Real.exp (-y) * (Real.exp (-u) / Real.sqrt u) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hne : u + y ≠ y := by linarith
    simp only [abs_one, one_smul, g, τ, unboundedGuessPayoff_of_ne hne]
    rw [show u + y - y = u by ring, abs_of_pos hu_pos,
      show -(u + y) = -y + -u by ring, Real.exp_add]; ring
  have hmul : IntegrableOn (fun u ↦ Real.exp (-y) * (Real.exp (-u) / Real.sqrt u)) (Set.Ioi 0) :=
    integrableOn_exp_neg_div_sqrt_Ioi.const_mul (Real.exp (-y))
  have hint_Ioi : IntegrableOn g (Set.Ioi y) := by
    rw [← himg]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj g).mpr
      (hmul.congr_fun (fun u hu ↦ (hcongr_pull u hu).symm) measurableSet_Ioi)
  refine ⟨hint_Ioi, ?_⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g,
    setIntegral_congr_fun measurableSet_Ioi hcongr_pull, integral_const_mul,
    setIntegral_exp_neg_div_sqrt_Ioi]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))

private theorem integrableOn_and_integral_le_Ioo_of_pos {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * unboundedGuessPayoff x y) (Set.Ioo 0 y) ∧
      ∫ x in Set.Ioo 0 y, Real.exp (-x) * unboundedGuessPayoff x y ≤ Real.sqrt Real.pi := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x) * unboundedGuessPayoff x y
  let r : ℝ := Real.sqrt y
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hy
  have hr_sq : r ^ 2 = y := Real.sq_sqrt hy.le
  let φ : ℝ → ℝ := fun t ↦ y - t ^ 2
  have himg : φ '' Set.Ioo 0 r = Set.Ioo 0 y := by
    ext x; simp only [φ, Set.mem_image, Set.mem_Ioo]
    refine ⟨?_, fun ⟨hx0, hxy⟩ ↦ ⟨Real.sqrt (y - x),
      ⟨Real.sqrt_pos.mpr (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith)⟩,
      by rw [Real.sq_sqrt (by linarith)]; ring⟩⟩
    rintro ⟨t, ⟨ht0, htr⟩, rfl⟩
    have ht_sq_lt : t ^ 2 < y := hr_sq ▸ sq_lt_sq.mpr
      (by rw [abs_of_pos ht0, abs_of_pos hr_pos]; exact htr)
    exact ⟨by linarith, by linarith [sq_pos_of_pos ht0]⟩
  have hderiv : ∀ t ∈ Set.Ioo 0 r, HasDerivWithinAt φ (-2 * t) (Set.Ioo 0 r) t := fun t _ ↦
    (((hasDerivAt_const t y).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring)).hasDerivWithinAt
  have hinj : Set.InjOn φ (Set.Ioo 0 r) := fun t₁ ht₁ t₂ ht₂ hφ ↦
    (sq_eq_sq₀ ht₁.1.le ht₂.1.le).mp (by dsimp only [φ] at hφ; linarith)
  have hcongr_pull : ∀ t ∈ Set.Ioo 0 r, |-2 * t| • g (φ t) = 2 * Real.exp (-(y - t ^ 2)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hne : y - t ^ 2 ≠ y := by nlinarith [sq_pos_of_pos ht0]
    have habs_deriv : |-2 * t| = 2 * t := by
      rw [show -2 * t = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity)]
    have habs_diff : |(y - t ^ 2) - y| = t ^ 2 := by
      rw [show y - t ^ 2 - y = -(t ^ 2) by ring, abs_neg, abs_of_pos (sq_pos_of_pos ht0)]
    simp only [smul_eq_mul, habs_deriv, g, φ]
    rw [unboundedGuessPayoff_of_ne hne, habs_diff, Real.sqrt_sq ht0.le]; field_simp [ht0.ne']
  have hint_smooth : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-(y - t ^ 2))) (Set.Ioo 0 r) :=
    (by fun_prop : Continuous (fun t : ℝ ↦ 2 * Real.exp (-(y - t ^ 2)))).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hint_Ioo : IntegrableOn g (Set.Ioo 0 y) := by
    rw [← himg]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj g).mpr
      (hint_smooth.congr_fun (fun t ht ↦ (hcongr_pull t ht).symm) measurableSet_Ioo)
  refine ⟨hint_Ioo, ?_⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g,
    setIntegral_congr_fun measurableSet_Ioo hcongr_pull]
  have hint_dom : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-1 * (r - t) ^ 2)) (Set.Ioo 0 r) :=
    (by fun_prop : Continuous (fun t : ℝ ↦ 2 * Real.exp (-1 * (r - t) ^ 2)))
      |>.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hstep1 : ∫ t in Set.Ioo 0 r, 2 * Real.exp (-(y - t ^ 2)) ≤
      ∫ t in Set.Ioo 0 r, 2 * Real.exp (-1 * (r - t) ^ 2) := by
    refine setIntegral_mono_on hint_smooth hint_dom measurableSet_Ioo (fun t ht ↦ ?_)
    have hquad : (r - t) ^ 2 ≤ y - t ^ 2 := by rw [← hr_sq]; nlinarith [ht.1, ht.2]
    linarith [Real.exp_le_exp.mpr (show -(y - t ^ 2) ≤ -1 * (r - t) ^ 2 by linarith)]
  let ψ : ℝ → ℝ := fun u ↦ r - u
  have himg_ψ : ψ '' Set.Ioo 0 r = Set.Ioo 0 r := by
    ext t; simp only [ψ, Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨u, ⟨hu0, hur⟩, htu⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨ht0, htr⟩ ↦ ⟨r - t, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hderiv_ψ : ∀ u ∈ Set.Ioo 0 r, HasDerivWithinAt ψ (-1) (Set.Ioo 0 r) u := fun u _ ↦
    (((hasDerivAt_const u r).sub (hasDerivAt_id u)).congr_deriv (by ring)).hasDerivWithinAt
  have hinj_ψ : Set.InjOn ψ (Set.Ioo 0 r) := fun _ _ _ _ h ↦ by dsimp only [ψ] at h; linarith
  have hflip : ∫ t in Set.Ioo 0 r, 2 * Real.exp (-1 * (r - t) ^ 2) =
      ∫ u in Set.Ioo 0 r, 2 * Real.exp (-1 * u ^ 2) := by
    conv_lhs => rw [← himg_ψ]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_ψ hinj_ψ]
    exact setIntegral_congr_fun measurableSet_Ioo (fun u _ ↦ by simp [ψ])
  have hstep2 : ∫ u in Set.Ioo 0 r, 2 * Real.exp (-1 * u ^ 2) ≤
      ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-1 * u ^ 2) :=
    setIntegral_mono_set ((integrable_exp_neg_mul_sq zero_lt_one).integrableOn.const_mul 2)
      (ae_of_all _ (fun _ ↦ by positivity))
      (Eventually.of_forall (fun _ (hu : _ ∈ Set.Ioo 0 r) ↦ hu.1))
  have hgauss_val : ∫ u in Set.Ioi (0 : ℝ), 2 * Real.exp (-1 * u ^ 2) = Real.sqrt Real.pi := by
    rw [integral_const_mul, integral_gaussian_Ioi 1, div_one]; ring
  linarith

/-- For every adversary choice `y : ℝ`, `x ↦ exp (-x) * unboundedGuessPayoff x y` is Lebesgue
integrable on `(0, ∞)` and its integral is at most `2 * √π`. -/
theorem integrableOn_and_setIntegral_exp_neg_mul_unboundedGuessPayoff_le (y : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * unboundedGuessPayoff x y) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * unboundedGuessPayoff x y ≤
        2 * Real.sqrt Real.pi := by
  rcases le_or_gt y 0 with hy | hy
  · have hbound : ∀ x ∈ Set.Ioi (0 : ℝ),
        Real.exp (-x) * unboundedGuessPayoff x y ≤ Real.exp (-x) / Real.sqrt x := by
      intro x hx
      have hx_pos : 0 < x := hx
      rw [unboundedGuessPayoff_of_ne (by linarith)]
      have hdiv : 1 / Real.sqrt |x - y| ≤ 1 / Real.sqrt x :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hx_pos)
          (Real.sqrt_le_sqrt (by rw [abs_of_pos (by linarith)]; linarith))
      calc Real.exp (-x) * (1 / Real.sqrt |x - y|)
        _ ≤ Real.exp (-x) * (1 / Real.sqrt x) := mul_le_mul_of_nonneg_left hdiv (Real.exp_nonneg _)
        _ = Real.exp (-x) / Real.sqrt x := by ring
    have hint :
        IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * unboundedGuessPayoff x y) (Set.Ioi 0) := by
      refine integrableOn_exp_neg_div_sqrt_Ioi.mono'
        (Measurable.mul (by fun_prop) (measurable_unboundedGuessPayoff_left y)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun x hx ↦ ?_)))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (unboundedGuessPayoff_nonneg x y))]
      exact hbound x hx
    refine ⟨hint, ?_⟩
    have hle1 := setIntegral_mono_on hint integrableOn_exp_neg_div_sqrt_Ioi measurableSet_Ioi hbound
    rw [setIntegral_exp_neg_div_sqrt_Ioi] at hle1; linarith [Real.sqrt_nonneg Real.pi]
  · obtain ⟨hint_Ioo, hle_Ioo⟩ := integrableOn_and_integral_le_Ioo_of_pos hy
    obtain ⟨hint_Ioi, hle_Ioi⟩ := integrableOn_and_integral_le_Ioi_of_pos hy
    have hint_Ioc :
        IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * unboundedGuessPayoff x y) (Set.Ioc 0 y) :=
      (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint_Ioo
    refine ⟨Set.Ioc_union_Ioi_eq_Ioi hy.le ▸ hint_Ioc.union hint_Ioi, ?_⟩
    rw [← Set.Ioc_union_Ioi_eq_Ioi hy.le,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Ioc hint_Ioi,
      integral_Ioc_eq_integral_Ioo]; linarith

/-- The unit-rate exponential strategy `expMeasure 1` is concentrated on `(0, ∞)`. -/
theorem expMeasure_one_compl_Ioi_zero :
    ProbabilityTheory.expMeasure 1 (Set.Ioi (0 : ℝ))ᶜ = 0 := by
  rw [show (Set.Ioi (0 : ℝ))ᶜ = Set.Iio 0 ∪ {0} by ext x; simp [le_iff_lt_or_eq]]
  refine measure_union_null ?_ ?_
  · rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
      withDensity_apply _ measurableSet_Iio]
    exact ProbabilityTheory.lintegral_gammaPDF_of_nonpos le_rfl
  · rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
      withDensity_apply _ (measurableSet_singleton 0)]
    simp [(by simp : (volume : Measure ℝ).restrict {0} = 0)]

/-- The unit-rate exponential strategy `expMeasure 1` is not countably supported. -/
theorem not_isCountablySupportedStrategy_expMeasure_one :
    ¬ IsCountablySupportedStrategy (ProbabilityTheory.expMeasure 1) := by
  refine not_isCountablySupportedStrategy_of_singleton_eq_zero (fun x ↦ ?_)
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    withDensity_apply _ (measurableSet_singleton x)]
  simp [(by simp : (volume : Measure ℝ).restrict {x} = 0)]

private theorem exponentialPDFReal_one_mul_ae_eq_indicator (y : ℝ) :
    (fun x : ℝ ↦ ProbabilityTheory.exponentialPDFReal 1 x * unboundedGuessPayoff x y) =ᵐ[volume]
      (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ Real.exp (-x) * unboundedGuessPayoff x y) := by
  have h0 : ({0} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by simp [mem_ae_iff]
  filter_upwards [h0] with x hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · simp [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
      not_le.mpr hlt, show x ∉ Set.Ioi (0 : ℝ) by simp [hlt.le]]
  · exact False.elim (hx rfl)
  · simp [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal, hgt.le,
      show x ∈ Set.Ioi (0 : ℝ) from hgt]

/-- For every `y : ℝ`, `x ↦ exponentialPDFReal 1 x * unboundedGuessPayoff x y` is integrable. -/
theorem integrable_exponentialPDFReal_mul_unboundedGuessPayoff (y : ℝ) :
    Integrable
      (fun x : ℝ ↦ ProbabilityTheory.exponentialPDFReal 1 x * unboundedGuessPayoff x y) :=
  ((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_and_setIntegral_exp_neg_mul_unboundedGuessPayoff_le y).1).congr
    (exponentialPDFReal_one_mul_ae_eq_indicator y).symm

/-- For every `y : ℝ`, `x ↦ unboundedGuessPayoff x y` is integrable against `expMeasure 1`. -/
theorem integrable_unboundedGuessPayoff_expMeasure (y : ℝ) :
    Integrable (fun x : ℝ ↦ unboundedGuessPayoff x y) (ProbabilityTheory.expMeasure 1) := by
  have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 1) :=
    (ProbabilityTheory.measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    integrable_withDensity_iff_integrable_smul' hmeas (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  refine (integrable_exponentialPDFReal_mul_unboundedGuessPayoff y).congr (ae_of_all _ (fun x ↦ ?_))
  dsimp only [ProbabilityTheory.gammaPDF, ProbabilityTheory.exponentialPDFReal, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (ProbabilityTheory.gammaPDFReal_nonneg zero_lt_one zero_lt_one x)]

/-- Exact equality between the expectation against `expMeasure 1` and the density integral. -/
theorem integral_unboundedGuessPayoff_expMeasure_eq (y : ℝ) :
    ∫ x, unboundedGuessPayoff x y ∂(ProbabilityTheory.expMeasure 1) =
      ∫ x : ℝ, ProbabilityTheory.exponentialPDFReal 1 x * unboundedGuessPayoff x y := by
  have hmeas : Measurable (ProbabilityTheory.gammaPDF 1 1) :=
    (ProbabilityTheory.measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [ProbabilityTheory.expMeasure, ProbabilityTheory.gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all _ (fun _ ↦ ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (ae_of_all _ (fun x ↦ ?_))
  dsimp only [ProbabilityTheory.gammaPDF, ProbabilityTheory.exponentialPDFReal, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (ProbabilityTheory.gammaPDFReal_nonneg zero_lt_one zero_lt_one x)]

/-- For every `y : ℝ`, the density integral of `unboundedGuessPayoff` under `exponentialPDFReal 1`
is bounded above by `2 * √π`. -/
theorem integral_exponentialPDFReal_mul_unboundedGuessPayoff_le (y : ℝ) :
    ∫ x : ℝ, ProbabilityTheory.exponentialPDFReal 1 x * unboundedGuessPayoff x y ≤
      2 * Real.sqrt Real.pi := by
  rw [integral_congr_ae (exponentialPDFReal_one_mul_ae_eq_indicator y),
    integral_indicator measurableSet_Ioi]
  exact (integrableOn_and_setIntegral_exp_neg_mul_unboundedGuessPayoff_le y).2

/-- For every `y : ℝ`, the expected payoff of `expMeasure 1` is at most `2 * √π`. -/
theorem integral_unboundedGuessPayoff_expMeasure_le (y : ℝ) :
    ∫ x, unboundedGuessPayoff x y ∂(ProbabilityTheory.expMeasure 1) ≤ 2 * Real.sqrt Real.pi :=
  integral_unboundedGuessPayoff_expMeasure_eq y ▸
    integral_exponentialPDFReal_mul_unboundedGuessPayoff_le y

/-- `ℝ≥0∞` expectation bound for `expMeasure 1`: at most `ENNReal.ofReal (2 * √π)`. -/
theorem lintegral_unboundedGuessPayoff_expMeasure_le (y : ℝ) :
    ∫⁻ x, ENNReal.ofReal (unboundedGuessPayoff x y) ∂(ProbabilityTheory.expMeasure 1) ≤
      ENNReal.ofReal (2 * Real.sqrt Real.pi) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_unboundedGuessPayoff_expMeasure y)
    (ae_of_all _ (fun x ↦ unboundedGuessPayoff_nonneg x y))]
  exact ENNReal.ofReal_le_ofReal (integral_unboundedGuessPayoff_expMeasure_le y)

/-! ### Bounded `{0, 1}` Guessing Game on Infinite Digit Sequences -/

/-- A move in the infinite digit-sequence game: an infinite sequence of decimal digits `Fin 10`. -/
abbrev DigitMove : Type := ℕ → Fin 10

/-- Constructive bijection `(ℕ → DigitMove) ≃ DigitMove` via currying and `Nat.pairEquiv`. -/
def digitSeqEquiv : (ℕ → DigitMove) ≃ DigitMove :=
  (Equiv.curry ℕ ℕ (Fin 10)).symm.trans (Equiv.arrowCongr Nat.pairEquiv (Equiv.refl (Fin 10)))

/-- Existence of a bijection between `ℕ → DigitMove` and `DigitMove`. -/
theorem nonempty_digitSeq_equiv : Nonempty ((ℕ → DigitMove) ≃ DigitMove) := ⟨digitSeqEquiv⟩

/-- Inserts a move `x` at index `k` into `z : ℕ → DigitMove`, shifting indices `≥ k` by one. -/
def insertMoveAt (z : ℕ → DigitMove) (k : ℕ) (x : DigitMove) : ℕ → DigitMove :=
  fun n ↦ if n < k then z n else if n = k then x else z (n - 1)

theorem insertMoveAt_def (z : ℕ → DigitMove) (k : ℕ) (x : DigitMove) (n : ℕ) :
    insertMoveAt z k x n = if n < k then z n else if n = k then x else z (n - 1) := rfl

@[simp, grind =]
theorem insertMoveAt_self (z : ℕ → DigitMove) (k : ℕ) (x : DigitMove) :
    insertMoveAt z k x k = x := by simp [insertMoveAt]

theorem insertMoveAt_of_lt (z : ℕ → DigitMove) {n k : ℕ} (h : n < k) (x : DigitMove) :
    insertMoveAt z k x n = z n := by simp [insertMoveAt, h]

theorem insertMoveAt_of_gt (z : ℕ → DigitMove) {n k : ℕ} (h : k < n) (x : DigitMove) :
    insertMoveAt z k x n = z (n - 1) := by simp [insertMoveAt, not_lt.mpr h.le, h.ne']

/-- Deletes index `k` from `w : ℕ → DigitMove`, shifting entries after `k` left by one slot. -/
def removeMoveAt (w : ℕ → DigitMove) (k : ℕ) : ℕ → DigitMove :=
  fun n ↦ if n < k then w n else w (n + 1)

theorem removeMoveAt_def (w : ℕ → DigitMove) (k n : ℕ) :
    removeMoveAt w k n = if n < k then w n else w (n + 1) := rfl

/-- Reinserting `w k` at index `k` into `removeMoveAt w k` recovers `w`. -/
@[simp, grind =]
theorem insertMoveAt_removeMoveAt (w : ℕ → DigitMove) (k : ℕ) :
    insertMoveAt (removeMoveAt w k) k (w k) = w := by
  ext n; rcases lt_trichotomy n k with hlt | rfl | hgt
  · simp [insertMoveAt, removeMoveAt, hlt]
  · simp [insertMoveAt]
  · simp [insertMoveAt, removeMoveAt, not_lt.mpr hgt.le, hgt.ne',
      show ¬ n - 1 < k by omega, show n - 1 + 1 = n by omega]

/-- Completion at slot `k` satisfies `b (insertMoveAt z k x) = y` iff `x = b.symm y k`. -/
theorem exists_insertMoveAt_eq_iff (b : (ℕ → DigitMove) ≃ DigitMove) (x y : DigitMove) (k : ℕ) :
    (∃ z : ℕ → DigitMove, b (insertMoveAt z k x) = y) ↔ x = b.symm y k := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hx ↦
    ⟨removeMoveAt (b.symm y) k, by rw [hx, insertMoveAt_removeMoveAt, b.apply_symm_apply]⟩⟩
  simpa using congr_fun (b.injective (hz.trans (b.apply_symm_apply y).symm)) k

/-- The event `{x | ∃ z, b (insertMoveAt z k x) = y}` is the singleton `{b.symm y k}`. -/
theorem setOf_exists_insertMoveAt_eq (b : (ℕ → DigitMove) ≃ DigitMove) (y : DigitMove) (k : ℕ) :
    {x : DigitMove | ∃ z : ℕ → DigitMove, b (insertMoveAt z k x) = y} = {b.symm y k} := by
  ext x; simp [exists_insertMoveAt_eq_iff]

/-- Bounded `{0, 1}` countable-guessing payoff parameterized by `b : (ℕ → DigitMove) ≃ DigitMove`:
equals `1` if the adversary's decoded sequence contains `x` at some slot `k`, and `0` otherwise. -/
noncomputable def boundedGuessPayoff (b : (ℕ → DigitMove) ≃ DigitMove) (x y : DigitMove) : ℝ := by
  classical
  exact if ∃ (z : ℕ → DigitMove) (k : ℕ), b (insertMoveAt z k x) = y then 1 else 0

theorem boundedGuessPayoff_def (b : (ℕ → DigitMove) ≃ DigitMove) (x y : DigitMove) :
    boundedGuessPayoff b x y =
      have _ := Classical.propDecidable
      if ∃ (z : ℕ → DigitMove) (k : ℕ), b (insertMoveAt z k x) = y then 1 else 0 := rfl

/-- Equivalence characterizing `boundedGuessPayoff b x y = 1` via `Set.range (b.symm y)`. -/
theorem boundedGuessPayoff_eq_one_iff (b : (ℕ → DigitMove) ≃ DigitMove) (x y : DigitMove) :
    boundedGuessPayoff b x y = 1 ↔ x ∈ Set.range (b.symm y) := by
  classical
  have hex : (∃ (z : ℕ → DigitMove) (k : ℕ), b (insertMoveAt z k x) = y) ↔
      x ∈ Set.range (b.symm y) :=
    ⟨fun ⟨z, k, hz⟩ ↦ ⟨k, ((exists_insertMoveAt_eq_iff b x y k).mp ⟨z, hz⟩).symm⟩,
      fun ⟨k, hk⟩ ↦ let ⟨z, hz⟩ := (exists_insertMoveAt_eq_iff b x y k).mpr hk.symm; ⟨z, k, hz⟩⟩
  dsimp only [boundedGuessPayoff]
  split_ifs with h
  · exact iff_of_true rfl (hex.mp h)
  · exact iff_of_false zero_ne_one (fun hmem ↦ h (hex.mpr hmem))

theorem boundedGuessPayoff_eq_indicator (b : (ℕ → DigitMove) ≃ DigitMove) (x y : DigitMove) :
    boundedGuessPayoff b x y = (Set.range (b.symm y)).indicator 1 x := by
  by_cases hx : x ∈ Set.range (b.symm y)
  · rw [(boundedGuessPayoff_eq_one_iff b x y).mpr hx, Set.indicator_of_mem hx, Pi.one_apply]
  · classical
    have hnot : ¬ ∃ (z : ℕ → DigitMove) (k : ℕ), b (insertMoveAt z k x) = y := fun ⟨z, k, hz⟩ ↦
      hx ⟨k, ((exists_insertMoveAt_eq_iff b x y k).mp ⟨z, hz⟩).symm⟩
    dsimp only [boundedGuessPayoff]
    rw [ite_eq_right hnot, Set.indicator_of_notMem hx]

@[simp]
theorem boundedGuessPayoff_nonneg (b : (ℕ → DigitMove) ≃ DigitMove) (x y : DigitMove) :
    0 ≤ boundedGuessPayoff b x y := by
  rw [boundedGuessPayoff_eq_indicator]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

@[simp]
theorem boundedGuessPayoff_le_one (b : (ℕ → DigitMove) ≃ DigitMove) (x y : DigitMove) :
    boundedGuessPayoff b x y ≤ 1 := by
  rw [boundedGuessPayoff_eq_indicator]; by_cases hx : x ∈ Set.range (b.symm y) <;> simp [hx]

/-- For every `y` and bijection `b`, `x ↦ boundedGuessPayoff b x y` is measurable on `DigitMove`. -/
@[fun_prop]
theorem measurable_boundedGuessPayoff_left (b : (ℕ → DigitMove) ≃ DigitMove) (y : DigitMove) :
    Measurable (fun x : DigitMove ↦ boundedGuessPayoff b x y) := by
  rw [funext (fun x ↦ boundedGuessPayoff_eq_indicator b x y)]
  exact measurable_const.indicator (Set.countable_range (b.symm y)).measurableSet

/-- Under any finite measure `μ` on `DigitMove`, `x ↦ boundedGuessPayoff b x y` is integrable. -/
theorem integrable_boundedGuessPayoff_left (b : (ℕ → DigitMove) ≃ DigitMove) (y : DigitMove)
    (μ : Measure DigitMove) [IsFiniteMeasure μ] :
    Integrable (fun x : DigitMove ↦ boundedGuessPayoff b x y) μ :=
  Integrable.of_bound (measurable_boundedGuessPayoff_left b y).aestronglyMeasurable 1
    (ae_of_all μ (fun x ↦ by
      rw [Real.norm_of_nonneg (boundedGuessPayoff_nonneg b x y)]
      exact boundedGuessPayoff_le_one b x y))

/-- For any probability measure `μ` on `DigitMove`, `y ↦ ∫ x, boundedGuessPayoff b x y ∂μ` is
bounded above by `1`. -/
theorem bddAbove_range_integral_boundedGuessPayoff (b : (ℕ → DigitMove) ≃ DigitMove)
    (μ : Measure DigitMove) [IsProbabilityMeasure μ] :
    BddAbove (Set.range (fun y : DigitMove ↦ ∫ x, boundedGuessPayoff b x y ∂μ)) := by
  refine ⟨1, ?_⟩; rintro _ ⟨y, rfl⟩
  calc ∫ x, boundedGuessPayoff b x y ∂μ
    _ ≤ ∫ _ : DigitMove, (1 : ℝ) ∂μ :=
        integral_mono_ae (integrable_boundedGuessPayoff_left b y μ) (integrable_const 1)
          (ae_of_all μ (fun x ↦ boundedGuessPayoff_le_one b x y))
    _ = 1 := by simp

/-- Against any deterministic move `x : DigitMove`, `y = b (fun _ ↦ x)` achieves payoff `1`. -/
theorem exists_boundedGuessPayoff_eq_one (b : (ℕ → DigitMove) ≃ DigitMove) (x : DigitMove) :
    ∃ y : DigitMove, boundedGuessPayoff b x y = 1 :=
  ⟨b (fun _ ↦ x), by rw [boundedGuessPayoff_eq_one_iff, b.symm_apply_apply]; exact ⟨0, rfl⟩⟩

/-- Every deterministic strategy `x : DigitMove` has worst-case payoff `1`. -/
theorem iSup_boundedGuessPayoff_eq_one (b : (ℕ → DigitMove) ≃ DigitMove) (x : DigitMove) :
    (⨆ y : DigitMove, boundedGuessPayoff b x y) = 1 := by
  have hbdd : BddAbove (Set.range (fun y : DigitMove ↦ boundedGuessPayoff b x y)) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact boundedGuessPayoff_le_one b x y⟩
  obtain ⟨y₀, hy₀⟩ := exists_boundedGuessPayoff_eq_one b x
  exact le_antisymm (ciSup_le (fun y ↦ boundedGuessPayoff_le_one b x y)) (hy₀ ▸ le_ciSup hbdd y₀)

/-- For any sequence `x : ℕ → DigitMove`, `y = b x` gives `boundedGuessPayoff b (x i) (b x) = 1`
for every index `i : ℕ`. -/
@[simp]
theorem boundedGuessPayoff_self_seq (b : (ℕ → DigitMove) ≃ DigitMove)
    (x : ℕ → DigitMove) (i : ℕ) : boundedGuessPayoff b (x i) (b x) = 1 := by
  rw [boundedGuessPayoff_eq_one_iff, b.symm_apply_apply]; exact ⟨i, rfl⟩

/-- Against any `σ : CountableMixedStrategy DigitMove`, the adversary move `y = b σ.pure` makes the
weighted payoff series summable with exact expected payoff `1`. -/
theorem tsum_boundedGuessPayoff_self_eq_one (b : (ℕ → DigitMove) ≃ DigitMove)
    (σ : CountableMixedStrategy DigitMove) :
    Summable (fun i : ℕ ↦ σ.weight i * boundedGuessPayoff b (σ.pure i) (b σ.pure)) ∧
      ∑' i : ℕ, σ.weight i * boundedGuessPayoff b (σ.pure i) (b σ.pure) = 1 := by
  simp only [boundedGuessPayoff_self_seq, mul_one]; exact ⟨σ.summable_weight, σ.tsum_weight⟩

/-- Bochner-integral form: `b σ.pure` achieves expected payoff `1` against `σ.toMeasure`. -/
@[simp]
theorem integral_boundedGuessPayoff_toMeasure_self (b : (ℕ → DigitMove) ≃ DigitMove)
    (σ : CountableMixedStrategy DigitMove) :
    ∫ x, boundedGuessPayoff b x (b σ.pure) ∂σ.toMeasure = 1 := by
  have hlin := ofReal_integral_eq_lintegral_ofReal
    (integrable_boundedGuessPayoff_left b (b σ.pure) σ.toMeasure)
    (ae_of_all _ (fun x ↦ boundedGuessPayoff_nonneg b x (b σ.pure)))
  rw [σ.lintegral_toMeasure (by fun_prop)] at hlin
  simp only [boundedGuessPayoff_self_seq, ENNReal.ofReal_one, mul_one] at hlin
  rw [← ENNReal.ofReal_tsum_of_nonneg σ.weight_nonneg σ.summable_weight, σ.tsum_weight] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (fun x ↦ boundedGuessPayoff_nonneg b x (b σ.pure))) zero_le_one).mp hlin

/-- Against any countably-supported probability measure `μ` on `DigitMove`, there exists an
adversary move `y : DigitMove` achieving expected payoff `1`. -/
theorem exists_integral_boundedGuessPayoff_eq_one_of_countablySupported
    (b : (ℕ → DigitMove) ≃ DigitMove) {μ : Measure DigitMove}
    (hμ : IsCountablySupportedStrategy μ) :
    ∃ y : DigitMove, ∫ x, boundedGuessPayoff b x y ∂μ = 1 := by
  obtain ⟨σ, rfl⟩ := (isCountablySupportedStrategy_iff_exists_countableMixedStrategy μ).mp hμ
  exact ⟨b σ.pure, integral_boundedGuessPayoff_toMeasure_self b σ⟩

/-- Every countably-supported probability strategy `μ` on `DigitMove` has worst-case expected
payoff `1`. -/
theorem iSup_integral_boundedGuessPayoff_of_countablySupported
    (b : (ℕ → DigitMove) ≃ DigitMove) {μ : Measure DigitMove}
    (hμ : IsCountablySupportedStrategy μ) :
    (⨆ y : DigitMove, ∫ x, boundedGuessPayoff b x y ∂μ) = 1 := by
  have _ : IsProbabilityMeasure μ := hμ.1
  obtain ⟨y₀, hy₀⟩ := exists_integral_boundedGuessPayoff_eq_one_of_countablySupported b hμ
  refine le_antisymm (ciSup_le (fun y ↦ ?_))
    (hy₀ ▸ le_ciSup (bddAbove_range_integral_boundedGuessPayoff b μ) y₀)
  calc ∫ x, boundedGuessPayoff b x y ∂μ
    _ ≤ ∫ _ : DigitMove, (1 : ℝ) ∂μ :=
        integral_mono_ae (integrable_boundedGuessPayoff_left b y μ) (integrable_const 1)
          (ae_of_all μ (fun x ↦ boundedGuessPayoff_le_one b x y))
    _ = 1 := by simp

/-- Against any finite mixture `σ : FiniteMixedStrategy DigitMove k` in $\mathcal{M}_k$, there
exists an adversary move `y : DigitMove` achieving finite-sum expected payoff `1`. -/
theorem FiniteMixedStrategy.exists_sum_boundedGuessPayoff_eq_one {k : ℕ}
    (b : (ℕ → DigitMove) ≃ DigitMove) (σ : FiniteMixedStrategy DigitMove k) :
    ∃ y : DigitMove, ∑ i : Fin k, σ.weight i * boundedGuessPayoff b (σ.pure i) y = 1 := by
  refine ⟨b σ.toCountable.pure, ?_⟩
  have hhit : ∀ i : Fin k, boundedGuessPayoff b (σ.pure i) (b σ.toCountable.pure) = 1 := by
    intro i
    have hpure : σ.toCountable.pure i.1 = σ.pure i := by
      dsimp only [FiniteMixedStrategy.toCountable]; rw [dite_eq_left i.2]
    exact hpure ▸ boundedGuessPayoff_self_seq b σ.toCountable.pure i.1
  simp [hhit, σ.sum_weight]

/-! ### Uniform Behavioral Digit Strategy and Zero Expected Payoff -/

/-- Uniform probability distribution on a single decimal digit `Fin 10`. -/
noncomputable def uniformDigit : Measure (Fin 10) := ProbabilityTheory.uniformOn Set.univ

instance instIsProbabilityMeasureUniformDigit : IsProbabilityMeasure uniformDigit :=
  ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

@[simp, grind =]
theorem uniformDigit_singleton (d : Fin 10) : uniformDigit {d} = (1 / 10 : ℝ≥0∞) := by
  rw [uniformDigit, ProbabilityTheory.uniformOn_univ]; simp

/-- Behavioral randomized strategy on `DigitMove = ℕ → Fin 10` picking each digit independently
and uniformly in `{0, ..., 9}`. -/
noncomputable def uniformDigitMeasure : Measure DigitMove :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformDigit)

instance instIsProbabilityMeasureUniformDigitMeasure :
    IsProbabilityMeasure uniformDigitMeasure := by
  dsimp only [uniformDigitMeasure]; infer_instance

/-- Every single infinite digit sequence `x : DigitMove` has `uniformDigitMeasure` equal to `0`. -/
@[simp, grind =]
theorem uniformDigitMeasure_singleton (x : DigitMove) : uniformDigitMeasure {x} = 0 := by
  have hbound : ∀ N : ℕ, uniformDigitMeasure {x} ≤ (1 / 10 : ℝ≥0∞) ^ N := by
    intro N
    let cyl : Set DigitMove := Set.pi (Finset.range N) (fun n ↦ ({x n} : Set (Fin 10)))
    have hsub : ({x} : Set DigitMove) ⊆ cyl := fun z hz n _ ↦ Set.mem_singleton_iff.mp hz ▸ rfl
    calc uniformDigitMeasure {x}
      _ ≤ uniformDigitMeasure cyl := measure_mono hsub
      _ = ∏ n ∈ Finset.range N, uniformDigit {x n} :=
          Measure.infinitePi_pi _ (fun n _ ↦ measurableSet_singleton (x n))
      _ = (1 / 10 : ℝ≥0∞) ^ N := by simp
  have htend : Tendsto (fun N : ℕ ↦ (1 / 10 : ℝ≥0∞) ^ N) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (one_div (10 : ℝ≥0∞) ▸
      ENNReal.inv_lt_one.mpr (by norm_num))
  exact le_bot_iff.mp (ge_of_tendsto' htend hbound)

/-- The behavioral uniform digit strategy is not supported on any countable set of strategies. -/
theorem not_isCountablySupportedStrategy_uniformDigitMeasure :
    ¬ IsCountablySupportedStrategy uniformDigitMeasure :=
  not_isCountablySupportedStrategy_of_singleton_eq_zero uniformDigitMeasure_singleton

/-- Probability $P_k$ under `uniformDigitMeasure` that `x` matches slot `k` of `b.symm y`. -/
noncomputable def guessSlotProb (b : (ℕ → DigitMove) ≃ DigitMove)
    (y : DigitMove) (k : ℕ) : ℝ≥0∞ :=
  uniformDigitMeasure {x : DigitMove | ∃ z : ℕ → DigitMove, b (insertMoveAt z k x) = y}

theorem guessSlotProb_def (b : (ℕ → DigitMove) ≃ DigitMove) (y : DigitMove) (k : ℕ) :
    guessSlotProb b y k =
      uniformDigitMeasure {x : DigitMove | ∃ z : ℕ → DigitMove, b (insertMoveAt z k x) = y} := rfl

/-- Subadditivity bound $\mathbb{E}_x[f(x, y)] \le \sum_{k \in \mathbb{N}} P_k$ in `ℝ≥0∞`. -/
theorem lintegral_boundedGuessPayoff_le_tsum_guessSlotProb
    (b : (ℕ → DigitMove) ≃ DigitMove) (y : DigitMove) :
    ∫⁻ x, ENNReal.ofReal (boundedGuessPayoff b x y) ∂uniformDigitMeasure ≤
      ∑' k : ℕ, guessSlotProb b y k := by
  have heq : (fun x : DigitMove ↦ ENNReal.ofReal (boundedGuessPayoff b x y)) =
      (Set.range (b.symm y)).indicator 1 := by
    ext x; rw [boundedGuessPayoff_eq_indicator]
    by_cases hx : x ∈ Set.range (b.symm y) <;> simp [hx]
  rw [heq, lintegral_indicator_one (Set.countable_range (b.symm y)).measurableSet]
  have hunion : Set.range (b.symm y) =
      ⋃ k : ℕ, {x : DigitMove | ∃ z : ℕ → DigitMove, b (insertMoveAt z k x) = y} := by
    simp_rw [setOf_exists_insertMoveAt_eq]; ext x; simp [eq_comm]
  exact hunion ▸ measure_iUnion_le _

/-- Every slot-match probability $P_k$ equals `0`. -/
@[simp, grind =]
theorem guessSlotProb_eq_zero (b : (ℕ → DigitMove) ≃ DigitMove) (y : DigitMove) (k : ℕ) :
    guessSlotProb b y k = 0 := by
  rw [guessSlotProb_def, setOf_exists_insertMoveAt_eq, uniformDigitMeasure_singleton]

/-- Real-valued subadditivity bound `∫ x, f(x, y) ∂uniformDigitMeasure ≤ ∑' k, (P_k).toReal`. -/
theorem integral_boundedGuessPayoff_le_tsum_guessSlotProb
    (b : (ℕ → DigitMove) ≃ DigitMove) (y : DigitMove) :
    ∫ x, boundedGuessPayoff b x y ∂uniformDigitMeasure ≤
      ∑' k : ℕ, (guessSlotProb b y k).toReal := by
  have hlin : ENNReal.ofReal (∫ x, boundedGuessPayoff b x y ∂uniformDigitMeasure) ≤
      ∑' k : ℕ, guessSlotProb b y k := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (integrable_boundedGuessPayoff_left b y uniformDigitMeasure)
      (ae_of_all _ (fun x ↦ boundedGuessPayoff_nonneg b x y))]
    exact lintegral_boundedGuessPayoff_le_tsum_guessSlotProb b y
  simp only [guessSlotProb_eq_zero, tsum_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlin
  simpa using hlin

/-- Under `uniformDigitMeasure`, the expected payoff against every adversary move `y` is `0`. -/
@[simp]
theorem integral_boundedGuessPayoff_uniformDigitMeasure
    (b : (ℕ → DigitMove) ≃ DigitMove) (y : DigitMove) :
    ∫ x, boundedGuessPayoff b x y ∂uniformDigitMeasure = 0 :=
  le_antisymm (by simpa using integral_boundedGuessPayoff_le_tsum_guessSlotProb b y)
    (integral_nonneg (fun x ↦ boundedGuessPayoff_nonneg b x y))

/-- Under `uniformDigitMeasure`, the worst-case expected payoff over `y : DigitMove` is `0`. -/
theorem iSup_integral_boundedGuessPayoff_uniformDigitMeasure (b : (ℕ → DigitMove) ≃ DigitMove) :
    (⨆ y : DigitMove, ∫ x, boundedGuessPayoff b x y ∂uniformDigitMeasure) = 0 := by simp

/-- Complete separation theorem for bounded `[0, 1]` games on `DigitMove` instantiated at the
constructive bijection `digitSeqEquiv`:
1. The payoff lies in `[0, 1]` everywhere;
2. Every deterministic strategy `x` has worst-case payoff `1`;
3. Every countably-supported mixed strategy `μ` (including $\mathcal{M}_k$ and geometric countable
   mixtures) has worst-case expected payoff `1`;
4. The behavioral probability strategy `uniformDigitMeasure` achieves expected payoff `0` against
   every adversary move `y`. -/
theorem bounded_game_countable_vs_behavioral_separation :
    (∀ x y : DigitMove,
      0 ≤ boundedGuessPayoff digitSeqEquiv x y ∧ boundedGuessPayoff digitSeqEquiv x y ≤ 1) ∧
    (∀ x : DigitMove, (⨆ y : DigitMove, boundedGuessPayoff digitSeqEquiv x y) = 1) ∧
    (∀ μ : Measure DigitMove, IsCountablySupportedStrategy μ →
      (⨆ y : DigitMove, ∫ x, boundedGuessPayoff digitSeqEquiv x y ∂μ) = 1) ∧
    (IsProbabilityMeasure uniformDigitMeasure ∧
      ∀ y : DigitMove, ∫ x, boundedGuessPayoff digitSeqEquiv x y ∂uniformDigitMeasure = 0) :=
  ⟨fun x y ↦ ⟨boundedGuessPayoff_nonneg digitSeqEquiv x y,
      boundedGuessPayoff_le_one digitSeqEquiv x y⟩,
    iSup_boundedGuessPayoff_eq_one digitSeqEquiv,
    fun _ hμ ↦ iSup_integral_boundedGuessPayoff_of_countablySupported digitSeqEquiv hμ,
    ⟨inferInstance, integral_boundedGuessPayoff_uniformDigitMeasure digitSeqEquiv⟩⟩

end Papers.arxiv_2405_19071
