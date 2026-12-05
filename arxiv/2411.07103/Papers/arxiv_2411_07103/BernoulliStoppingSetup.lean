module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakaria Derbazi, "On a connection between
   total positivity and Bernoulli stopping problems", arXiv:2411.07103,
   https://arxiv.org/abs/2411.07103. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07103.EmbeddedMarkovChain
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Bernoulli Stopping Problem Setup and Existence Conditions

This module formalizes Sections 1 and 3.1 (existence) of Zakaria Derbazi, *"On a connection
between total positivity and Bernoulli stopping problems"* (`arXiv:2411.07103`), defining
independent Bernoulli trial sequences, the natural trial filtration, the random reward process,
the continuation payoff sequence, the myopic stopping rule, monotonicity, and the existence
conditions `(A1)` and `(A2)`.

## Main declarations

- `Papers.arxiv_2411_07103.IsBernoulliTrials`: independent `{0, 1}`-valued Bernoulli trials
  `(X_k)_{k ≥ 1}` with success profile `p_k = P(X_k = 1) ∈ [0, 1]`.
- `Papers.arxiv_2411_07103.bernoulliFiltration`: natural filtration `(ℱ_n)_{n ≥ 0}` generated
  by `X_1, ..., X_n`.
- `Papers.arxiv_2411_07103.bernoulliReward`: random reward process `Y : WithTop ℕ → Ω → ℝ`
  with `Y_0 = 0`, `Y_k = X_k f_k` (`k ≥ 1`), and `Y_∞ = f_∞`.
- `Papers.arxiv_2411_07103.stoppedBernoulliReward`: stopped payoff `Y_{τ(ω)}(ω)` for a
  stopping rule `τ : Ω → WithTop ℕ`.
- `Papers.arxiv_2411_07103.continuationPayoff`: continuation payoff sequence
  `g_k = ∑_{j ≥ k + 1} P(k, j) f_j`, satisfying
  `g_{k - 1} = p_k f_k + (1 - p_k) g_k` (`continuationPayoff_pred_eq`).
- `Papers.arxiv_2411_07103.myopicRule`: one-step lookahead stopping time
  `τ = inf {k ≥ 1 | X_k = 1 ∧ g_k ≤ f_k}`, proven to be an
  `ℱ`-stopping time (`isStoppingTime_myopicRule`).
- `Papers.arxiv_2411_07103.IsMonotoneBernoulliProblem`: persistence of `g_k ≤ f_k` across
  subsequent trials.
- `Papers.arxiv_2411_07103.thm_existence`: existence conditions `(A1)` and `(A2)`.

## Source correspondence

- `myopic_20251225.tex:45-58`: `IsBernoulliTrials`, `bernoulliFiltration`, `bernoulliReward`,
  `stoppedBernoulliReward`, `myopicRule`, `isStoppingTime_myopicRule`.
- `myopic_20251225.tex:276-302`: `thm_existence`.
- `myopic_20251225.tex:422-432`: `continuationPayoff`,
  `continuationPayoff_pred_eq`, `continuationPayoff_le_pred_iff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2411_07103

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

/-! ### Section 1: Bernoulli trials, filtration, rewards, and myopic rule -/

section Setup

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- A sequence `X : ℕ → Ω → ℝ` of random variables on `(Ω, m0, μ)` is a sequence of independent
Bernoulli trials with success profile `p : ℕ → ℝ` (`p k = P(X_k = 1)` for `k ≥ 1`) if each `X k`
(`k ≥ 1`) is measurable and `{0, 1}`-valued, `(X (k + 1))_{k ≥ 0}` is mutually independent under
`μ`, and `μ.real {ω | X k ω = 1} = p k` with `0 ≤ p k ≤ 1`. -/
def IsBernoulliTrials (μ : Measure Ω) (p : ℕ → ℝ) (X : ℕ → Ω → ℝ) : Prop :=
  (∀ k ≥ 1, Measurable (X k)) ∧
  (∀ k ≥ 1, ∀ ω, X k ω = 0 ∨ X k ω = 1) ∧
  iIndepFun (fun k : ℕ ↦ X (k + 1)) μ ∧
  (∀ k ≥ 1, μ.real {ω | X k ω = 1} = p k) ∧
  (∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)

/-- Definitional unfolding of `IsBernoulliTrials`. -/
theorem isBernoulliTrials_def (μ : Measure Ω) (p : ℕ → ℝ) (X : ℕ → Ω → ℝ) :
    IsBernoulliTrials μ p X =
      ((∀ k ≥ 1, Measurable (X k)) ∧
      (∀ k ≥ 1, ∀ ω, X k ω = 0 ∨ X k ω = 1) ∧
      iIndepFun (fun k : ℕ ↦ X (k + 1)) μ ∧
      (∀ k ≥ 1, μ.real {ω | X k ω = 1} = p k) ∧
      (∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)) := by
  unfold IsBernoulliTrials
  rfl

/-- Equivalence characterizing `IsBernoulliTrials`. -/
@[simp]
theorem isBernoulliTrials_iff {μ : Measure Ω} {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} :
    IsBernoulliTrials μ p X ↔
      (∀ k ≥ 1, Measurable (X k)) ∧
      (∀ k ≥ 1, ∀ ω, X k ω = 0 ∨ X k ω = 1) ∧
      iIndepFun (fun k : ℕ ↦ X (k + 1)) μ ∧
      (∀ k ≥ 1, μ.real {ω | X k ω = 1} = p k) ∧
      (∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) := by
  unfold IsBernoulliTrials
  exact Iff.rfl

/-- Measurability of trial `X k` (`k ≥ 1`). -/
theorem IsBernoulliTrials.measurable {μ : Measure Ω} {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) {k : ℕ} (hk : 1 ≤ k) : Measurable (X k) :=
  hX.1 k hk

/-- `{0, 1}`-valuedness of trial `X k` (`k ≥ 1`). -/
theorem IsBernoulliTrials.zero_or_one {μ : Measure Ω} {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    X k ω = 0 ∨ X k ω = 1 :=
  hX.2.1 k hk ω

/-- Mutual independence of `(X (k + 1))_{k ≥ 0}` under `μ`. -/
theorem IsBernoulliTrials.iIndepFun {μ : Measure Ω} {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) : iIndepFun (fun k : ℕ ↦ X (k + 1)) μ :=
  hX.2.2.1

/-- Success probability `μ.real {ω | X k ω = 1} = p k` for `k ≥ 1`. -/
theorem IsBernoulliTrials.prob_eq_one {μ : Measure Ω} {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) {k : ℕ} (hk : 1 ≤ k) :
    μ.real {ω | X k ω = 1} = p k :=
  hX.2.2.2.1 k hk

/-- Bounds `0 ≤ p k ≤ 1` for `k ≥ 1`. -/
theorem IsBernoulliTrials.prob_mem_Icc {μ : Measure Ω} {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ p k ∧ p k ≤ 1 :=
  hX.2.2.2.2 k hk

/-- Pointwise nonnegativity `0 ≤ X k ω` for `k ≥ 1`. -/
theorem IsBernoulliTrials.nonneg {μ : Measure Ω} {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    0 ≤ X k ω := by
  rcases hX.zero_or_one hk ω with h0 | h1
  · linarith
  · linarith

/-- Pointwise bound `|X k ω| ≤ 1` for `k ≥ 1`. -/
theorem IsBernoulliTrials.abs_le_one {μ : Measure Ω} {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    |X k ω| ≤ 1 := by
  rcases hX.zero_or_one hk ω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Expectation `∫ ω, X k ω ∂μ = p k` on a probability space for `k ≥ 1`. -/
theorem IsBernoulliTrials.integral_eq {μ : Measure Ω}
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, X k ω ∂μ = p k := by
  have hmeas : MeasurableSet {ω : Ω | X k ω = 1} :=
    (hX.measurable hk) (measurableSet_singleton 1)
  have heq : X k = {ω : Ω | X k ω = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    rcases hX.zero_or_one hk ω with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [heq, integral_indicator_const 1 hmeas, smul_eq_mul, mul_one, hX.prob_eq_one hk]

/-- Natural filtration `(ℱ_n)_{n ≥ 0}` generated by the first `n` Bernoulli trials
`X 1, ..., X n`, with `ℱ_0 = ⊥`. -/
def bernoulliFiltration (X : ℕ → Ω → ℝ) (hX : ∀ k ≥ 1, Measurable (X k)) :
    Filtration ℕ m0 where
  seq n := ⨆ (k : ℕ) (_ : 1 ≤ k ∧ k ≤ n), MeasurableSpace.comap (X k) inferInstance
  mono' _ _ hij := iSup₂_mono' fun k hk ↦ ⟨k, ⟨hk.1, hk.2.trans hij⟩, le_rfl⟩
  le' _ := iSup₂_le fun k hk ↦ (hX k hk.1).comap_le

/-- Evaluation of `bernoulliFiltration` at index `n`. -/
@[simp]
theorem bernoulliFiltration_apply (X : ℕ → Ω → ℝ) (hX : ∀ k ≥ 1, Measurable (X k)) (n : ℕ) :
    bernoulliFiltration X hX n =
      ⨆ (k : ℕ) (_ : 1 ≤ k ∧ k ≤ n), MeasurableSpace.comap (X k) inferInstance := by
  unfold bernoulliFiltration
  rfl

/-- At `n = 0`, `bernoulliFiltration` is the trivial σ-algebra `⊥`. -/
theorem bernoulliFiltration_zero (X : ℕ → Ω → ℝ) (hX : ∀ k ≥ 1, Measurable (X k)) :
    bernoulliFiltration X hX 0 = ⊥ := by
  rw [bernoulliFiltration_apply]
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) bot_le
  omega

/-- Every trial `X k` with `1 ≤ k ≤ n` is measurable with respect to
`bernoulliFiltration X hX n`. -/
theorem measurable_bernoulliFiltration {X : ℕ → Ω → ℝ} (hX : ∀ k ≥ 1, Measurable (X k))
    {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Measurable[bernoulliFiltration X hX n] (X k) := by
  rw [bernoulliFiltration_apply]
  exact measurable_iff_comap_le.mpr (le_iSup₂
    (f := fun j (_ : 1 ≤ j ∧ j ≤ n) ↦ MeasurableSpace.comap (X j) inferInstance)
    k ⟨hk1, hkn⟩)

/-- Trial `X (n + 1)` is independent of `bernoulliFiltration X hX n`. -/
theorem indep_comap_bernoulliFiltration {μ : Measure Ω} {p : ℕ → ℝ} {X : ℕ → Ω → ℝ}
    (hX : IsBernoulliTrials μ p X) (n : ℕ) :
    Indep (MeasurableSpace.comap (X (n + 1)) inferInstance)
      (bernoulliFiltration X (fun _ hk ↦ hX.measurable hk) n) μ := by
  have hind : iIndep (fun j : ℕ ↦ MeasurableSpace.comap (X (j + 1)) inferInstance) μ :=
    hX.iIndepFun
  have hle : ∀ j : ℕ, MeasurableSpace.comap (X (j + 1)) inferInstance ≤ m0 :=
    fun j ↦ (hX.measurable (by omega)).comap_le
  have hdisj : Disjoint ({n} : Set ℕ) {j : ℕ | j < n} :=
    Set.disjoint_singleton_left.mpr (lt_irrefl n)
  have h_eq : bernoulliFiltration X (fun _ hk ↦ hX.measurable hk) n =
      ⨆ j ∈ {j : ℕ | j < n}, MeasurableSpace.comap (X (j + 1)) inferInstance := by
    rw [bernoulliFiltration_apply]
    apply le_antisymm
    · refine iSup₂_le fun k hk ↦ ?_
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact le_iSup₂
        (f := fun r (_ : r < n) ↦ MeasurableSpace.comap (X (r + 1)) inferInstance)
        j (show j < n by omega)
    · refine iSup₂_le fun j hj ↦ ?_
      have hjn : j < n := hj
      exact le_iSup₂
        (f := fun k (_ : 1 ≤ k ∧ k ≤ n) ↦ MeasurableSpace.comap (X k) inferInstance)
        (j + 1) ⟨by omega, by omega⟩
  rw [h_eq]
  simpa using indep_iSup_of_disjoint hle hind hdisj

/-- Random reward process `Y : WithTop ℕ → Ω → ℝ` of a Bernoulli stopping problem:
`Y 0 ω = 0`, `Y (k + 1) ω = X (k + 1) ω * f (k + 1)` for `k ≥ 0`, and `Y ⊤ ω = fInf`. -/
def bernoulliReward (X : ℕ → Ω → ℝ) (f : ℕ → ℝ) (fInf : ℝ) : WithTop ℕ → Ω → ℝ
  | some 0 => fun _ ↦ 0
  | some (k + 1) => fun ω ↦ X (k + 1) ω * f (k + 1)
  | none => fun _ ↦ fInf

/-- Definitional unfolding of `bernoulliReward`. -/
theorem bernoulliReward_def (X : ℕ → Ω → ℝ) (f : ℕ → ℝ) (fInf : ℝ) (n : WithTop ℕ) (ω : Ω) :
    bernoulliReward X f fInf n ω =
      match (n : Option ℕ) with
      | some 0 => 0
      | some (k + 1) => X (k + 1) ω * f (k + 1)
      | none => fInf := by
  unfold bernoulliReward
  cases n with
  | top => rfl
  | coe m => cases m <;> rfl

/-- Evaluation of `bernoulliReward` at any finite date `(k : WithTop ℕ)`. -/
@[simp]
theorem bernoulliReward_coe (X : ℕ → Ω → ℝ) (f : ℕ → ℝ) (fInf : ℝ) (k : ℕ) (ω : Ω) :
    bernoulliReward X f fInf (k : WithTop ℕ) ω = if k = 0 then 0 else X k ω * f k := by
  unfold bernoulliReward
  cases k <;> rfl

/-- Evaluation of `bernoulliReward` at the absorbing state `⊤`. -/
@[simp]
theorem bernoulliReward_top (X : ℕ → Ω → ℝ) (f : ℕ → ℝ) (fInf : ℝ) (ω : Ω) :
    bernoulliReward X f fInf ⊤ ω = fInf := by
  unfold bernoulliReward
  rfl

/-- Evaluation of `bernoulliReward` at any positive index `k ≥ 1`. -/
theorem bernoulliReward_coe_of_pos (X : ℕ → Ω → ℝ) (f : ℕ → ℝ) (fInf : ℝ) {k : ℕ} (hk : 1 ≤ k)
    (ω : Ω) : bernoulliReward X f fInf (k : WithTop ℕ) ω = X k ω * f k := by
  rw [bernoulliReward_coe, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- The discrete-time slice `n ↦ bernoulliReward X f fInf (n : WithTop ℕ)` is strongly adapted to
`bernoulliFiltration X hX`. -/
theorem stronglyAdapted_bernoulliReward {X : ℕ → Ω → ℝ} (hX : ∀ k ≥ 1, Measurable (X k))
    (f : ℕ → ℝ) (fInf : ℝ) :
    StronglyAdapted (bernoulliFiltration X hX)
      (fun n ω ↦ bernoulliReward X f fInf (n : WithTop ℕ) ω) := by
  intro n
  cases n with
  | zero =>
    simp only [bernoulliReward_coe, ↓reduceIte]
    exact stronglyMeasurable_const
  | succ k =>
    simp only [bernoulliReward_coe, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact ((measurable_bernoulliFiltration hX (by omega) le_rfl).mul_const (f (k + 1)))
      |>.stronglyMeasurable

/-- At every finite date `n : ℕ`, `bernoulliReward X f fInf (n : WithTop ℕ)` is integrable. -/
theorem integrable_bernoulliReward_nat {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X) (f : ℕ → ℝ) (fInf : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ bernoulliReward X f fInf (n : WithTop ℕ) ω) μ := by
  cases n with
  | zero =>
    simp only [bernoulliReward_coe, ↓reduceIte]
    exact integrable_const 0
  | succ k =>
    simp only [bernoulliReward_coe, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    refine Integrable.mono' (integrable_const |f (k + 1)|)
      ((hX.measurable (by omega)).mul_const _).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    calc
      |X (k + 1) ω| * |f (k + 1)| ≤ 1 * |f (k + 1)| :=
        mul_le_mul_of_nonneg_right (hX.abs_le_one (by omega) ω) (abs_nonneg _)
      _ = |f (k + 1)| := one_mul _

/-- Stopped payoff `Y_{τ(ω)}(ω)` for a stopping rule `τ : Ω → WithTop ℕ`. -/
def stoppedBernoulliReward (Y : WithTop ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ :=
  Y (τ ω) ω

/-- Definitional unfolding of `stoppedBernoulliReward`. -/
theorem stoppedBernoulliReward_def (Y : WithTop ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    stoppedBernoulliReward Y τ ω = Y (τ ω) ω := by
  unfold stoppedBernoulliReward
  rfl

/-- Pointwise evaluation of `stoppedBernoulliReward`. -/
@[simp]
theorem stoppedBernoulliReward_apply (Y : WithTop ℕ → Ω → ℝ) (τ : Ω → WithTop ℕ) (ω : Ω) :
    stoppedBernoulliReward Y τ ω = Y (τ ω) ω := by
  unfold stoppedBernoulliReward
  rfl

/-- Whenever `τ ω ≠ ⊤`, `stoppedBernoulliReward Y τ ω` coincides with `MeasureTheory.stoppedValue`
applied to the discrete-time restriction `n ↦ Y (n : WithTop ℕ)`. -/
theorem stoppedBernoulliReward_eq_stoppedValue (Y : WithTop ℕ → Ω → ℝ) {τ : Ω → WithTop ℕ}
    {ω : Ω} (hτ : τ ω ≠ ⊤) :
    stoppedBernoulliReward Y τ ω =
      stoppedValue (fun (n : ℕ) ω' ↦ Y (n : WithTop ℕ) ω') τ ω := by
  cases h : τ ω with
  | top => exact absurd h hτ
  | coe k =>
    rw [stoppedBernoulliReward_apply, stoppedValue, h]
    rfl

/-- Expected continuation payoff sequence `g_k = ∑_{j ≥ k + 1} P(k, j) f_j` obtained by skipping
the first `k` trials and stopping at the first subsequent success. -/
noncomputable def continuationPayoff (p f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) * f (k + 1 + j)

/-- Definitional unfolding of `continuationPayoff`. -/
theorem continuationPayoff_def (p f : ℕ → ℝ) (k : ℕ) :
    continuationPayoff p f k =
      ∑' j : ℕ,
        embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) * f (k + 1 + j) := by
  unfold continuationPayoff
  rfl

/-- Summability of the series defining `continuationPayoff p f k` for bounded `f`. -/
theorem summable_continuationPayoff {p f : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    {M : ℝ} (hf : ∀ k ≥ 1, |f k| ≤ M) (k : ℕ) :
    Summable (fun j : ℕ ↦
      embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) * f (k + 1 + j)) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf 1 le_rfl)
  have hsum_nat : Summable (fun b : ℕ ↦ embeddedTransition p (k : WithTop ℕ) (b : WithTop ℕ)) :=
    (hasSum_embeddedTransition_nat hp k).summable
  have hsum_shift :
      Summable (fun j : ℕ ↦ embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ)) :=
    hsum_nat.comp_injective fun _ _ h ↦ by omega
  refine Summable.of_norm_bounded (hsum_shift.mul_right M) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (embeddedTransition_nonneg hp _ _)]
  exact mul_le_mul_of_nonneg_left (hf (k + 1 + j) (by omega)) (embeddedTransition_nonneg hp _ _)

/-- `continuationPayoff p f k` equals the sum over all `j : ℕ` of
`P(k, j) * (if j = 0 then 0 else f j)`. -/
theorem continuationPayoff_eq_tsum_nat {p f : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) (k : ℕ) :
    continuationPayoff p f k =
      ∑' j : ℕ,
        embeddedTransition p (k : WithTop ℕ) (j : WithTop ℕ) * (if j = 0 then 0 else f j) := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hsum := summable_continuationPayoff hp hf k
  let g : ℕ → ℝ := fun j ↦
    embeddedTransition p (k : WithTop ℕ) (j : WithTop ℕ) * (if j = 0 then 0 else f j)
  have hshift : (fun m : ℕ ↦ g (m + (k + 1))) = fun m : ℕ ↦
      embeddedTransition p (k : WithTop ℕ) ((k + 1 + m : ℕ) : WithTop ℕ) * f (k + 1 + m) := by
    ext m
    have hidx : m + (k + 1) = k + 1 + m := by omega
    simp only [g, hidx, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and, ↓reduceIte]
  have hzero : ∀ j < k + 1, g j = 0 := by
    intro j hj
    simp [g, embeddedTransition_coe_coe, show ¬ k < j by omega]
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff (k + 1), hshift]
    exact hsum
  rw [← hg_sum.sum_add_tsum_nat_add (k + 1), Finset.sum_eq_zero fun j hj ↦
    hzero j (Finset.mem_range.mp hj), zero_add, hshift, continuationPayoff_def]

/-- Nonnegativity of `continuationPayoff` for nonnegative rewards `f`. -/
theorem continuationPayoff_nonneg {p f : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (hf : ∀ k ≥ 1, 0 ≤ f k) (k : ℕ) : 0 ≤ continuationPayoff p f k := by
  rw [continuationPayoff_def]
  exact tsum_nonneg fun j ↦
    mul_nonneg (embeddedTransition_nonneg hp _ _) (hf (k + 1 + j) (by omega))

/-- Uniform upper bound `|continuationPayoff p f k| ≤ M` when `|f j| ≤ M` for all `j ≥ 1`. -/
theorem continuationPayoff_le_bound {p f : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    {M : ℝ} (hf : ∀ k ≥ 1, |f k| ≤ M) (k : ℕ) : |continuationPayoff p f k| ≤ M := by
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf 1 le_rfl)
  have hsum_nat := hasSum_embeddedTransition_nat hp k
  have hsum_shift :
      Summable (fun j : ℕ ↦
        embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ)) :=
    hsum_nat.summable.comp_injective fun _ _ h ↦ by omega
  rw [continuationPayoff_def]
  calc
    |∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
        f (k + 1 + j)| ≤
        ∑' j : ℕ, |embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) *
          f (k + 1 + j)| :=
      norm_tsum_le_tsum_norm (summable_continuationPayoff hp hf k).norm
    _ ≤ ∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) * M := by
      refine Summable.tsum_le_tsum (fun j ↦ ?_)
        (summable_continuationPayoff hp hf k).norm (hsum_shift.mul_right M)
      rw [abs_mul, abs_of_nonneg (embeddedTransition_nonneg hp _ _)]
      exact mul_le_mul_of_nonneg_left (hf (k + 1 + j) (by omega))
        (embeddedTransition_nonneg hp _ _)
    _ = (∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ)) * M :=
      tsum_mul_right
    _ ≤ (∑' b : ℕ, embeddedTransition p (k : WithTop ℕ) (b : WithTop ℕ)) * M := by
      refine mul_le_mul_of_nonneg_right ?_ hM
      have hsplit := hsum_nat.summable.sum_add_tsum_nat_add (k + 1)
      have hhead_nn : 0 ≤ ∑ b ∈ Finset.range (k + 1),
          embeddedTransition p (k : WithTop ℕ) (b : WithTop ℕ) :=
        Finset.sum_nonneg fun b _ ↦ embeddedTransition_nonneg hp _ _
      have htail_eq :
          (∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((j + (k + 1) : ℕ) : WithTop ℕ)) =
            ∑' j : ℕ, embeddedTransition p (k : WithTop ℕ) ((k + 1 + j : ℕ) : WithTop ℕ) := by
        congr 1
        ext j
        have hidx : j + (k + 1) = k + 1 + j := by omega
        rw [hidx]
      linarith
    _ = (1 - embeddedTransition p (k : WithTop ℕ) ⊤) * M := by rw [hsum_nat.tsum_eq]
    _ ≤ 1 * M :=
      mul_le_mul_of_nonneg_right (by linarith [embeddedTransition_nonneg hp (k : WithTop ℕ) ⊤]) hM
    _ = M := one_mul M

/-- Backward recurrence linking `continuationPayoff` and `f`:
`g_{k - 1} = p_k f_k + (1 - p_k) g_k` for all `k ≥ 1`. -/
theorem continuationPayoff_pred_eq {p f : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    continuationPayoff p f (k - 1) = p k * f k + (1 - p k) * continuationPayoff p f k := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hsum0 := summable_continuationPayoff hp hf (k - 1)
  conv_lhs => rw [continuationPayoff_def, hsum0.tsum_eq_zero_add]
  rw [continuationPayoff_def]
  have hhead : embeddedTransition p ((k - 1 : ℕ) : WithTop ℕ) (((k - 1) + 1 + 0 : ℕ) : WithTop ℕ) *
      f ((k - 1) + 1 + 0) = p k * f k := by
    have hk_eq : (k - 1) + 1 + 0 = k := by omega
    rw [hk_eq, embeddedTransition_coe_coe, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    have hemp : Finset.Ioo (k - 1) k = ∅ := by
      ext i
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    simp [hemp]
  have htail : ∀ m : ℕ,
      embeddedTransition p ((k - 1 : ℕ) : WithTop ℕ) (((k - 1) + 1 + (m + 1) : ℕ) : WithTop ℕ) *
        f ((k - 1) + 1 + (m + 1)) =
      (1 - p k) *
        (embeddedTransition p (k : WithTop ℕ) ((k + 1 + m : ℕ) : WithTop ℕ) * f (k + 1 + m)) := by
    intro m
    have hk_eq : (k - 1) + 1 + (m + 1) = k + 1 + m := by omega
    rw [hk_eq, embeddedTransition_coe_coe, embeddedTransition_coe_coe,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
    have hins : Finset.Ioo (k - 1) (k + 1 + m) = insert k (Finset.Ioo k (k + 1 + m)) := by
      ext i
      simp only [Finset.mem_Ioo, Finset.mem_insert]
      omega
    have hnotmem : k ∉ Finset.Ioo k (k + 1 + m) := by simp
    rw [hins, Finset.prod_insert hnotmem]
    ring
  simp_rw [htail]
  rw [hhead, tsum_mul_left]

/-- Equivalence: when `p_k > 0`, `g_k ≤ g_{k - 1}` if and
only if `g_k ≤ f_k`. -/
theorem continuationPayoff_le_pred_iff {p f : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1)
    (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) {k : ℕ} (hk : 1 ≤ k) (hpk : 0 < p k) :
    continuationPayoff p f k ≤ continuationPayoff p f (k - 1) ↔
      continuationPayoff p f k ≤ f k := by
  rw [continuationPayoff_pred_eq hp hf_bdd hk]
  constructor <;> intro h <;> nlinarith

/-- Myopic (one-step lookahead) stopping rule:
`τ(ω) = inf { k ≥ 1 | X_k(ω) = 1 ∧ g_k ≤ f_k }` in `WithTop ℕ` (`⊤` when the set is empty). -/
noncomputable def myopicRule (X : ℕ → Ω → ℝ) (f g : ℕ → ℝ) (ω : Ω) : WithTop ℕ :=
  ⨅ (k : ℕ) (_ : 1 ≤ k ∧ X k ω = 1 ∧ g k ≤ f k), ((k : ℕ) : WithTop ℕ)

/-- Definitional unfolding of `myopicRule`. -/
theorem myopicRule_def (X : ℕ → Ω → ℝ) (f g : ℕ → ℝ) (ω : Ω) :
    myopicRule X f g ω =
      ⨅ (k : ℕ) (_ : 1 ≤ k ∧ X k ω = 1 ∧ g k ≤ f k), ((k : ℕ) : WithTop ℕ) := by
  unfold myopicRule
  rfl

/-- `myopicRule` always satisfies `1 ≤ myopicRule X f g ω`. -/
theorem one_le_myopicRule (X : ℕ → Ω → ℝ) (f g : ℕ → ℝ) (ω : Ω) :
    (1 : WithTop ℕ) ≤ myopicRule X f g ω := by
  rw [myopicRule_def]
  refine le_iInf₂ fun k hk ↦ ?_
  exact WithTop.coe_le_coe.mpr hk.1

/-- Sublevel characterization of `myopicRule` at any finite date `n : ℕ`. -/
theorem myopicRule_le_coe_iff (X : ℕ → Ω → ℝ) (f g : ℕ → ℝ) (ω : Ω) (n : ℕ) :
    myopicRule X f g ω ≤ (n : WithTop ℕ) ↔
      ∃ k ∈ Finset.Icc 1 n, X k ω = 1 ∧ g k ≤ f k := by
  constructor
  · intro hle
    by_contra! hno
    have hge : ((n + 1 : ℕ) : WithTop ℕ) ≤ myopicRule X f g ω := by
      rw [myopicRule_def]
      refine le_iInf₂ fun k hk ↦ ?_
      have hgt_nat : n + 1 ≤ k := by
        by_contra! hkn
        exact not_le_of_gt (hno k (Finset.mem_Icc.mpr ⟨hk.1, Nat.lt_succ_iff.mp hkn⟩) hk.2.1)
          hk.2.2
      exact WithTop.coe_le_coe.mpr hgt_nat
    exact not_lt_of_ge (hle.trans' hge) (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))
  · rintro ⟨k, hk, hXk, hgk⟩
    rw [Finset.mem_Icc] at hk
    rw [myopicRule_def]
    exact (iInf₂_le
      (f := fun j (_ : 1 ≤ j ∧ X j ω = 1 ∧ g j ≤ f j) ↦ ((j : ℕ) : WithTop ℕ))
      k ⟨hk.1, hXk, hgk⟩).trans (WithTop.coe_le_coe.mpr hk.2)

/-- `myopicRule X f g` is an `ℱ`-stopping time with respect to `bernoulliFiltration X hX`. -/
theorem isStoppingTime_myopicRule {X : ℕ → Ω → ℝ} (hX : ∀ k ≥ 1, Measurable (X k))
    (f g : ℕ → ℝ) :
    IsStoppingTime (bernoulliFiltration X hX) (myopicRule X f g) := by
  intro n
  let : MeasurableSpace Ω := bernoulliFiltration X hX n
  change MeasurableSet {ω : Ω | myopicRule X f g ω ≤ (n : WithTop ℕ)}
  have heq : {ω : Ω | myopicRule X f g ω ≤ (n : WithTop ℕ)} =
      ⋃ k ∈ (Finset.Icc 1 n).filter (fun k ↦ g k ≤ f k), {ω : Ω | X k ω = 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, myopicRule_le_coe_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_Icc, exists_prop]
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      exact ⟨k, ⟨hk, h2⟩, h1⟩
    · rintro ⟨k, ⟨hk, h2⟩, h1⟩
      exact ⟨k, hk, h1, h2⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
  have hk_icc := (Finset.mem_filter.mp hk).1
  rw [Finset.mem_Icc] at hk_icc
  exact measurable_bernoulliFiltration hX hk_icc.1 hk_icc.2 (measurableSet_singleton 1)

/-- Monotonicity condition for a Bernoulli stopping problem: once `g k ≤ f k` holds at a trial
`k ≥ 1`, it persists at trial `k + 1` (`g (k + 1) ≤ f (k + 1)`). -/
def IsMonotoneBernoulliProblem (f g : ℕ → ℝ) : Prop :=
  ∀ k ≥ 1, g k ≤ f k → g (k + 1) ≤ f (k + 1)

/-- Definitional unfolding of `IsMonotoneBernoulliProblem`. -/
theorem isMonotoneBernoulliProblem_def (f g : ℕ → ℝ) :
    IsMonotoneBernoulliProblem f g = (∀ k ≥ 1, g k ≤ f k → g (k + 1) ≤ f (k + 1)) := by
  unfold IsMonotoneBernoulliProblem
  rfl

/-- Equivalence characterizing `IsMonotoneBernoulliProblem`. -/
@[simp]
theorem isMonotoneBernoulliProblem_iff {f g : ℕ → ℝ} :
    IsMonotoneBernoulliProblem f g ↔ ∀ k ≥ 1, g k ≤ f k → g (k + 1) ≤ f (k + 1) := by
  unfold IsMonotoneBernoulliProblem
  exact Iff.rfl

/-- Constructs `IsMonotoneBernoulliProblem` when `0 < p k` for all `k ≥ 1`. -/
theorem IsMonotoneBernoulliProblem.of_pos {p f g : ℕ → ℝ} (hp : ∀ k ≥ 1, 0 < p k)
    (h : ∀ k ≥ 1, 0 < p k → g k ≤ f k → g (k + 1) ≤ f (k + 1)) :
    IsMonotoneBernoulliProblem f g :=
  fun k hk hgk ↦ h k hk (hp k hk) hgk

/-- Propagates `g k ≤ f k` forward to all `j ≥ k`. -/
theorem IsMonotoneBernoulliProblem.le_of_le {f g : ℕ → ℝ} (hmono : IsMonotoneBernoulliProblem f g)
    {k j : ℕ} (hk : 1 ≤ k) (hkj : k ≤ j) (hgk : g k ≤ f k) : g j ≤ f j := by
  induction j, hkj using Nat.le_induction with
  | base => exact hgk
  | succ m hkm ih => exact hmono m (hk.trans hkm) ih

end Setup

/-! ### Section 2: Existence conditions -/

section Existence

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma summable_abs_mul_of_cases {p f : ℕ → ℝ} {fInf : ℝ}
    (hp : ∀ k ≥ 1, 0 ≤ p k ∧ p k ≤ 1) {M : ℝ} (hf : ∀ k ≥ 1, |f k| ≤ M)
    (hcase : Summable (fun k : ℕ ↦ |f (k + 1)|) ∨ Summable (fun k : ℕ ↦ p (k + 1)) ∨
      (Summable (fun k : ℕ ↦ |f (k + 1)| * p (k + 1)) ∧
        Filter.limsup (fun k : ℕ ↦ |f (k + 1)|) Filter.atTop ≤ fInf)) :
    Summable (fun k : ℕ ↦ |f (k + 1)| * p (k + 1)) := by
  rcases hcase with h1 | h2 | h3
  · refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (abs_nonneg _) (hp (k + 1) (by omega)).1)
      (fun k ↦ mul_le_of_le_one_right (abs_nonneg _) (hp (k + 1) (by omega)).2) h1
  · have hM : 0 ≤ M := le_trans (abs_nonneg _) (hf 1 le_rfl)
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (abs_nonneg _) (hp (k + 1) (by omega)).1)
      (fun k ↦ mul_le_mul_of_nonneg_right (hf (k + 1) (by omega)) (hp (k + 1) (by omega)).1)
      (h2.mul_left M)
  · exact h3.1

private lemma ae_summable_and_integrable_trial_abs {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X)
    (hsum : Summable (fun k : ℕ ↦ |f (k + 1)| * p (k + 1))) :
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ X (k + 1) ω * |f (k + 1)|)) ∧
    Integrable (fun ω ↦ ∑' k : ℕ, X (k + 1) ω * |f (k + 1)|) μ := by
  have hmeas : ∀ k : ℕ, Measurable (fun ω ↦ X (k + 1) ω * |f (k + 1)|) :=
    fun k ↦ (hX.measurable (by omega)).mul_const _
  have hnonneg : ∀ k : ℕ, ∀ ω, 0 ≤ X (k + 1) ω * |f (k + 1)| :=
    fun k ω ↦ mul_nonneg (hX.nonneg (by omega) ω) (abs_nonneg _)
  have hint : ∀ k : ℕ, Integrable (fun ω ↦ X (k + 1) ω * |f (k + 1)|) μ := by
    intro k
    refine Integrable.mono' (integrable_const |f (k + 1)|) (hmeas k).aestronglyMeasurable
      (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg k ω)]
    have hX1 : X (k + 1) ω ≤ 1 := by
      rcases hX.zero_or_one (k := k + 1) (by omega) ω with h0 | h1 <;> linarith
    exact mul_le_of_le_one_left (abs_nonneg _) hX1
  have hint_eq : ∀ k : ℕ, ∫ ω, X (k + 1) ω * |f (k + 1)| ∂μ = |f (k + 1)| * p (k + 1) := by
    intro k
    rw [integral_mul_const, hX.integral_eq (by omega), mul_comm]
  let S_enn : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℕ, ENNReal.ofReal (X (k + 1) ω * |f (k + 1)|)
  have hS_meas : Measurable S_enn :=
    Measurable.tsum fun k ↦ (hmeas k).ennreal_ofReal
  have hlint_S : ∫⁻ ω, S_enn ω ∂μ < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hmeas k).ennreal_ofReal.aemeasurable]
    have hterm : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (X (k + 1) ω * |f (k + 1)|) ∂μ =
        ENNReal.ofReal (|f (k + 1)| * p (k + 1)) := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal (hint k) (ae_of_all μ (hnonneg k)), hint_eq k]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (abs_nonneg _) (hX.prob_mem_Icc (by omega)).1) hsum]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂μ, S_enn ω ≠ ⊤ :=
    (ae_lt_top hS_meas hlint_S.ne).mono fun _ h ↦ h.ne
  have hae_sum : ∀ᵐ ω ∂μ, Summable (fun k : ℕ ↦ X (k + 1) ω * |f (k + 1)|) := by
    filter_upwards [hae_fin] with ω hω
    exact ENNReal.summable_toReal hω |>.congr fun k ↦ ENNReal.toReal_ofReal (hnonneg k ω)
  have hint_sum : Integrable (fun ω ↦ ∑' k : ℕ, X (k + 1) ω * |f (k + 1)|) μ := by
    refine ⟨(Measurable.tsum hmeas).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) hlint_S
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (tsum_nonneg fun k ↦ hnonneg k ω)]
    by_cases hs : Summable (fun k : ℕ ↦ X (k + 1) ω * |f (k + 1)|)
    · rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hnonneg k ω) hs]
    · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
      exact bot_le
  exact ⟨hae_sum, hint_sum⟩

private lemma integrable_iSup_abs_bernoulliReward {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X) {fInf : ℝ} (hfInf : 0 ≤ fInf)
    (hsum : Summable (fun k : ℕ ↦ |f (k + 1)| * p (k + 1))) :
    Integrable (fun ω ↦ ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω|) μ := by
  obtain ⟨hae_sum, hint_sum⟩ := ae_summable_and_integrable_trial_abs hX hsum
  have hmeas : Measurable (fun ω ↦ ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω|) := by
    refine Measurable.iSup fun n ↦ ?_
    cases n with
    | top =>
      unfold bernoulliReward
      exact (measurable_const : Measurable fun _ : Ω ↦ |fInf|)
    | coe m =>
      cases m with
      | zero =>
        unfold bernoulliReward
        exact (measurable_const : Measurable fun _ : Ω ↦ |(0 : ℝ)|)
      | succ k =>
        unfold bernoulliReward
        exact ((hX.measurable (by omega)).mul_const _).norm
  refine Integrable.mono' ((integrable_const fInf).add hint_sum) hmeas.aestronglyMeasurable ?_
  filter_upwards [hae_sum] with ω hω
  have hS_nonneg : 0 ≤ ∑' k : ℕ, X (k + 1) ω * |f (k + 1)| :=
    tsum_nonneg fun k ↦ mul_nonneg (hX.nonneg (by omega) ω) (abs_nonneg _)
  have hbdd : BddAbove (Set.range fun n : WithTop ℕ ↦ |bernoulliReward X f fInf n ω|) := by
    refine ⟨fInf + ∑' k : ℕ, X (k + 1) ω * |f (k + 1)|, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    cases n with
    | top =>
      unfold bernoulliReward
      rw [abs_of_nonneg hfInf]
      linarith
    | coe m =>
      cases m with
      | zero =>
        unfold bernoulliReward
        rw [abs_zero]
        linarith
      | succ k =>
        unfold bernoulliReward
        have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        rw [abs_mul, abs_of_nonneg (hX.nonneg hk1 ω)]
        have hle := hω.le_tsum k (fun j _ ↦ mul_nonneg (hX.nonneg (by omega) ω) (abs_nonneg _))
        linarith
  have hnonneg_sup : 0 ≤ ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω| := by
    have h0 : |bernoulliReward X f fInf (0 : WithTop ℕ) ω| ≤
        ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω| :=
      le_ciSup hbdd (0 : WithTop ℕ)
    have hzero : |bernoulliReward X f fInf (0 : WithTop ℕ) ω| = 0 := by
      unfold bernoulliReward
      exact abs_zero
    exact hzero ▸ h0
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg_sup]
  refine ciSup_le fun n ↦ ?_
  cases n with
  | top =>
    unfold bernoulliReward
    rw [abs_of_nonneg hfInf, Pi.add_apply]
    linarith
  | coe m =>
    cases m with
    | zero =>
      unfold bernoulliReward
      rw [abs_zero, Pi.add_apply]
      linarith
    | succ k =>
      unfold bernoulliReward
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      rw [abs_mul, abs_of_nonneg (hX.nonneg hk1 ω), Pi.add_apply]
      have hle := hω.le_tsum k (fun j _ ↦ mul_nonneg (hX.nonneg (by omega) ω) (abs_nonneg _))
      linarith

private lemma ae_eventually_trial_zero_of_summable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {X : ℕ → Ω → ℝ} (hX : IsBernoulliTrials μ p X)
    (hp_sum : Summable (fun k : ℕ ↦ p (k + 1))) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in Filter.atTop, X (k + 1) ω = 0 := by
  let E : ℕ → Set Ω := fun k ↦ {ω | X (k + 1) ω = 1}
  have hsum_E : (∑' k : ℕ, μ (E k)) ≠ ⊤ := by
    have hterm : ∀ k : ℕ, μ (E k) = ENNReal.ofReal (p (k + 1)) := by
      intro k
      rw [← hX.prob_eq_one (by omega), Measure.real,
        ENNReal.ofReal_toReal (measure_ne_top μ (E k))]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hX.prob_mem_Icc (by omega)).1) hp_sum]
    exact ENNReal.ofReal_ne_top
  have hbc : μ (Filter.limsup E Filter.atTop) = 0 :=
    measure_limsup_atTop_eq_zero hsum_E
  have hae : ∀ᵐ ω ∂μ, ω ∉ Filter.limsup E Filter.atTop :=
    compl_mem_ae_iff.mpr hbc
  filter_upwards [hae] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion,
    Set.mem_ofPred_eq, not_forall, not_exists, E] at hω
  obtain ⟨N, hN⟩ := hω
  rw [Filter.eventually_atTop]
  refine ⟨N, fun k hk ↦ ?_⟩
  rcases hX.zero_or_one (k := k + 1) (by omega) ω with h0 | h1
  · exact h0
  · exact absurd h1 (hN k hk)

/-- Existence Theorem: for independent Bernoulli trials `X` with
profile `p`, bounded rewards `f`, and `fInf ≥ 0`, if either (i) `∑ |f_k| < ∞`,
(ii) `∑ p_k < ∞`, or (iii) `∑ |f_k| p_k < ∞` and `limsup_{k → ∞} |f_k| ≤ fInf`, then both
integrability `(A1)` of `sup_n |Y_n|` and asymptotic upper bound `(A2)`
`limsup_{k → ∞} Y_k ≤ fInf` a.s. hold. -/
theorem thm_existence {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p f : ℕ → ℝ} {X : ℕ → Ω → ℝ} {fInf : ℝ}
    (hX : IsBernoulliTrials μ p X) (hf_bdd : ∃ M : ℝ, ∀ k ≥ 1, |f k| ≤ M) (hfInf : 0 ≤ fInf)
    (hcase : Summable (fun k : ℕ ↦ |f (k + 1)|) ∨ Summable (fun k : ℕ ↦ p (k + 1)) ∨
      (Summable (fun k : ℕ ↦ |f (k + 1)| * p (k + 1)) ∧
        Filter.limsup (fun k : ℕ ↦ |f (k + 1)|) Filter.atTop ≤ fInf)) :
    Integrable (fun ω ↦ ⨆ n : WithTop ℕ, |bernoulliReward X f fInf n ω|) μ ∧
      ∀ᵐ ω ∂μ,
        Filter.limsup (fun k : ℕ ↦ bernoulliReward X f fInf (k : WithTop ℕ) ω) Filter.atTop ≤
          fInf := by
  obtain ⟨M, hf⟩ := hf_bdd
  have hsum := summable_abs_mul_of_cases (fun k hk ↦ hX.prob_mem_Icc hk) hf hcase
  refine ⟨integrable_iSup_abs_bernoulliReward hX hfInf hsum, ?_⟩
  rcases hcase with hf_sum | hp_sum | ⟨_, hlimsup_f⟩
  · refine ae_of_all μ fun ω ↦ ?_
    have h_bdd : IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun k : ℕ ↦ bernoulliReward X f fInf ((k + 1 : ℕ) : WithTop ℕ) ω) := by
      exists -max M 0
      refine Filter.Eventually.of_forall (f := Filter.atTop) fun k ↦ ?_
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      change -max M 0 ≤ bernoulliReward X f fInf ((k + 1 : ℕ) : WithTop ℕ) ω
      rw [bernoulliReward_coe_of_pos X f fInf hk1 ω]
      rcases hX.zero_or_one hk1 ω with h0 | h1
      · simp [h0, le_max_right M 0]
      · simp only [h1, one_mul]
        linarith [hf (k + 1) hk1, le_max_left M 0, neg_abs_le (f (k + 1))]
    have h_cobdd : IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun k : ℕ ↦ bernoulliReward X f fInf ((k + 1 : ℕ) : WithTop ℕ) ω) :=
      h_bdd.isCoboundedUnder_le
    have hlim_zero : Filter.limsup
        (fun k : ℕ ↦ bernoulliReward X f fInf (k : WithTop ℕ) ω) Filter.atTop ≤ 0 := by
      rw [← Filter.limsup_nat_add (fun k : ℕ ↦ bernoulliReward X f fInf (k : WithTop ℕ) ω) 1]
      by_contra! hgt
      obtain ⟨c, hc1, hc2⟩ := exists_between hgt
      have hle_c : Filter.limsup
          (fun k : ℕ ↦ bernoulliReward X f fInf ((k + 1 : ℕ) : WithTop ℕ) ω) Filter.atTop ≤ c := by
        refine Filter.limsup_le_of_le h_cobdd ?_
        have hev : ∀ᶠ k : ℕ in Filter.atTop, |f (k + 1)| < c :=
          (tendsto_order.mp hf_sum.tendsto_atTop_zero).2 c hc1
        filter_upwards [hev] with k hk
        have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        rw [bernoulliReward_coe_of_pos X f fInf hk1 ω]
        calc
          X (k + 1) ω * f (k + 1) ≤ |X (k + 1) ω * f (k + 1)| := le_abs_self _
          _ = |X (k + 1) ω| * |f (k + 1)| := abs_mul _ _
          _ ≤ 1 * |f (k + 1)| := mul_le_mul_of_nonneg_right (hX.abs_le_one hk1 ω) (abs_nonneg _)
          _ = |f (k + 1)| := one_mul _
          _ ≤ c := hk.le
      exact not_lt_of_ge hle_c hc2
    exact hlim_zero.trans hfInf
  · filter_upwards [ae_eventually_trial_zero_of_summable hX hp_sum] with ω hω
    have hlim_zero : Filter.limsup
        (fun k : ℕ ↦ bernoulliReward X f fInf (k : WithTop ℕ) ω) Filter.atTop ≤ 0 := by
      rw [← Filter.limsup_nat_add (fun k : ℕ ↦ bernoulliReward X f fInf (k : WithTop ℕ) ω) 1]
      have hev : (fun k : ℕ ↦ bernoulliReward X f fInf ((k + 1 : ℕ) : WithTop ℕ) ω) =ᶠ[Filter.atTop]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hω] with k hk
        rw [bernoulliReward_coe_of_pos X f fInf (Nat.succ_le_succ (Nat.zero_le k)) ω, hk,
          zero_mul]
      rw [Filter.limsup_congr hev, Filter.limsup_const]
    exact hlim_zero.trans hfInf
  · refine ae_of_all μ fun ω ↦ ?_
    have h_bdd : IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun k : ℕ ↦ bernoulliReward X f fInf ((k + 1 : ℕ) : WithTop ℕ) ω) := by
      exists -max M 0
      refine Filter.Eventually.of_forall (f := Filter.atTop) fun k ↦ ?_
      have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      change -max M 0 ≤ bernoulliReward X f fInf ((k + 1 : ℕ) : WithTop ℕ) ω
      rw [bernoulliReward_coe_of_pos X f fInf hk1 ω]
      rcases hX.zero_or_one hk1 ω with h0 | h1
      · simp [h0, le_max_right M 0]
      · simp only [h1, one_mul]
        linarith [hf (k + 1) hk1, le_max_left M 0, neg_abs_le (f (k + 1))]
    have h_cobdd : IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun k : ℕ ↦ bernoulliReward X f fInf ((k + 1 : ℕ) : WithTop ℕ) ω) :=
      h_bdd.isCoboundedUnder_le
    have h_f_bdd : IsBoundedUnder (· ≤ ·) Filter.atTop (fun k : ℕ ↦ |f (k + 1)|) := by
      exists max M 0
      refine Filter.Eventually.of_forall (f := Filter.atTop) fun k ↦ ?_
      change |f (k + 1)| ≤ max M 0
      exact (hf (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).trans (le_max_left M 0)
    rw [← Filter.limsup_nat_add (fun k : ℕ ↦ bernoulliReward X f fInf (k : WithTop ℕ) ω) 1]
    have hle_lim : Filter.limsup
        (fun k : ℕ ↦ bernoulliReward X f fInf ((k + 1 : ℕ) : WithTop ℕ) ω) Filter.atTop ≤
        Filter.limsup (fun k : ℕ ↦ |f (k + 1)|) Filter.atTop := by
      by_contra! hgt
      obtain ⟨c, hc1, hc2⟩ := exists_between hgt
      have hle_c : Filter.limsup
          (fun k : ℕ ↦ bernoulliReward X f fInf ((k + 1 : ℕ) : WithTop ℕ) ω) Filter.atTop ≤ c := by
        refine Filter.limsup_le_of_le h_cobdd ?_
        have hev : ∀ᶠ k : ℕ in Filter.atTop, |f (k + 1)| < c :=
          Filter.eventually_lt_of_limsup_lt hc1 h_f_bdd
        filter_upwards [hev] with k hk
        have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        rw [bernoulliReward_coe_of_pos X f fInf hk1 ω]
        calc
          X (k + 1) ω * f (k + 1) ≤ |X (k + 1) ω * f (k + 1)| := le_abs_self _
          _ = |X (k + 1) ω| * |f (k + 1)| := abs_mul _ _
          _ ≤ 1 * |f (k + 1)| := mul_le_mul_of_nonneg_right (hX.abs_le_one hk1 ω) (abs_nonneg _)
          _ = |f (k + 1)| := one_mul _
          _ ≤ c := hk.le
      exact not_lt_of_ge hle_c hc2
    exact hle_lim.trans hlimsup_f

end Existence

end

end Papers.arxiv_2411_07103
