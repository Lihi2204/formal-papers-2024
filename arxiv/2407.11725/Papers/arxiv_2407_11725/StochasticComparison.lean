module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Christensen, "Revisiting the Langlie
   procedure", arXiv:2407.11725v1 (2024-07-16), https://arxiv.org/abs/2407.11725v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Papers.arxiv_2407_11725.LanglieDesign
public import Papers.arxiv_2407_11725.ReflectedWalk
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.StochasticOrder

/-!
# Usual Stochastic Order, Sign-Flipped Couplings, and Running-Maximum Comparison

This module formalizes Section 3 (Definition 3.1, Lemma 3.1, and Lemma 3.2) of Dennis Christensen,
"Revisiting the Langlie procedure" (`arXiv:2407.11725v1`), together with the unified sign-flipped
coupling on `uniformSeqMeasure` and the tail-clamping non-boundedness theorem for binary
conditional processes.

## Main declarations

1. **Usual stochastic order and equality in law** (Definition 3.1):
   - `Papers.arxiv_2407_11725.StochasticLe`: usual stochastic order `X ≤_st Y` via reversed
     sublevel probabilities `μ₂.real {ω | Y ω ≤ x} ≤ μ₁.real {ω | X ω ≤ x}` for all `x : ℝ`, with
     `stochasticLe_def`, `stochasticLe_iff`, `stochasticLe_iff_cdf_le`,
     `stochasticLe_iff_isStochasticallyDominated`, `stochasticLe_of_ae_le`, `StochasticLe.refl`,
     `StochasticLe.trans`, and `StochasticLe.trans_eqInLaw`.
   - `Papers.arxiv_2407_11725.EqInLaw`: equality in law `X =_st Y` defined symmetrically via
     `StochasticLe`, with `eqInLaw_def`, `eqInLaw_iff`, `eqInLaw_iff_forall_le`, `EqInLaw.refl`,
     `EqInLaw.symm`, `EqInLaw.trans`, `EqInLaw.trans_stochasticLe`, and `EqInLaw.of_map_eq`.
2. **Running maximum and boundedness transfer** (Lemma 3.2):
   - `Papers.arxiv_2407_11725.runningMax`: cumulative running maximum `max {A 1 ω, ..., A n ω}`
     (with `runningMax 0 ω = A 1 ω`), with `runningMax_def`, `runningMax_one`, `runningMax_succ`,
     `le_runningMax`, `runningMax_mono`, `runningMax_le_iff`, `runningMax_congr`, and
     `measurable_runningMax`.
   - `Papers.arxiv_2407_11725.prob_bddAbove_le_of_runningMax_stochasticLe`,
     `Papers.arxiv_2407_11725.probReal_bddAbove_le_of_runningMax_stochasticLe`,
     `Papers.arxiv_2407_11725.prob_bounded_le_of_runningMax_stochasticLe`, and
     `Papers.arxiv_2407_11725.probReal_bounded_le_of_runningMax_stochasticLe`: comparison of
     boundedness probabilities from running-maximum stochastic dominance via measure continuity.
3. **Path-law uniqueness, sign-flipped coupling, Lemma 3.1, and tail-clamping non-boundedness**:
   - `Papers.arxiv_2407_11725.condProbSet` and `Papers.arxiv_2407_11725.mem_condProbSet_iff`: set
     of binary-prefix conditional success probabilities.
   - `Papers.arxiv_2407_11725.IsBinaryConditionalProcess.pathLaw_eq`: uniqueness of the shifted
     path law `(Y 1, Y 2, ...)` from `(f₁, fSucc)`.
   - `Papers.arxiv_2407_11725.coupledY`, `Papers.arxiv_2407_11725.coupledS`,
     `Papers.arxiv_2407_11725.coupledZ`, `Papers.arxiv_2407_11725.coupledB`,
     `Papers.arxiv_2407_11725.isReflectedRandomWalk_coupled`, and
     `Papers.arxiv_2407_11725.coupledB_le_abs_coupledS`: unified sign-flipped coupling on
     `(ℕ → ℝ, uniformSeqMeasure)` realizing a reflected random walk dominated everywhere by `|S_n|`.
   - `Papers.arxiv_2407_11725.stochasticLe_runningMax_of_isBinaryConditionalProcess`: Lemma 3.1,
     running-maximum stochastic comparison between a reflected random walk and `|S_n|`.
   - `Papers.arxiv_2407_11725.prob_bounded_and_tail_condProb_eq_zero`: zero probability that a
     binary conditional process simultaneously satisfies tail bounds `p ≤ fSucc n ≤ 1 - p` and has
     bounded partial sums `|S_n|`.

## Source correspondence

* `main.tex`:
  * Definition 3.1: `Papers.arxiv_2407_11725.StochasticLe`, `Papers.arxiv_2407_11725.EqInLaw`.
  * Lemma 3.1:
    `Papers.arxiv_2407_11725.condProbSet`,
    `Papers.arxiv_2407_11725.stochasticLe_runningMax_of_isBinaryConditionalProcess`.
  * Lemma 3.2:
    `Papers.arxiv_2407_11725.prob_bddAbove_le_of_runningMax_stochasticLe`,
    `Papers.arxiv_2407_11725.prob_bounded_le_of_runningMax_stochasticLe`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2407_11725

/-! ### 1. Usual Stochastic Order and Equality in Law -/

section StochasticOrder

/-- Usual stochastic order `X ≤_st Y` between real-valued random variables `X` under `μ₁` and `Y`
under `μ₂`: `μ₂.real {ω | Y ω ≤ x} ≤ μ₁.real {ω | X ω ≤ x}` for every `x : ℝ`. -/
def StochasticLe {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (X : Ω₁ → ℝ) (μ₂ : Measure Ω₂) (Y : Ω₂ → ℝ) : Prop :=
  ∀ x : ℝ, μ₂.real {ω | Y ω ≤ x} ≤ μ₁.real {ω | X ω ≤ x}

/-- Definitional unfolding of `Papers.arxiv_2407_11725.StochasticLe`. -/
theorem stochasticLe_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (X : Ω₁ → ℝ) (μ₂ : Measure Ω₂) (Y : Ω₂ → ℝ) :
    StochasticLe μ₁ X μ₂ Y ↔ ∀ x : ℝ, μ₂.real {ω | Y ω ≤ x} ≤ μ₁.real {ω | X ω ≤ x} :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2407_11725.StochasticLe`. -/
@[simp, grind =]
theorem stochasticLe_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (X : Ω₁ → ℝ) (μ₂ : Measure Ω₂) (Y : Ω₂ → ℝ) :
    StochasticLe μ₁ X μ₂ Y ↔ ∀ x : ℝ, μ₂.real {ω | Y ω ≤ x} ≤ μ₁.real {ω | X ω ≤ x} :=
  Iff.rfl

/-- Equality in law `X =_st Y` between real-valued random variables `X` under `μ₁` and `Y` under
`μ₂`, defined by mutual usual stochastic ordering `StochasticLe μ₁ X μ₂ Y ∧ StochasticLe μ₂ Y μ₁ X`.
-/
def EqInLaw {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (X : Ω₁ → ℝ) (μ₂ : Measure Ω₂) (Y : Ω₂ → ℝ) : Prop :=
  StochasticLe μ₁ X μ₂ Y ∧ StochasticLe μ₂ Y μ₁ X

/-- Definitional unfolding of `Papers.arxiv_2407_11725.EqInLaw`. -/
theorem eqInLaw_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (X : Ω₁ → ℝ) (μ₂ : Measure Ω₂) (Y : Ω₂ → ℝ) :
    EqInLaw μ₁ X μ₂ Y ↔ StochasticLe μ₁ X μ₂ Y ∧ StochasticLe μ₂ Y μ₁ X :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2407_11725.EqInLaw` by bidirectional sublevel
inequalities. -/
@[simp, grind =]
theorem eqInLaw_iff {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (X : Ω₁ → ℝ) (μ₂ : Measure Ω₂) (Y : Ω₂ → ℝ) :
    EqInLaw μ₁ X μ₂ Y ↔
      (∀ x : ℝ, μ₂.real {ω | Y ω ≤ x} ≤ μ₁.real {ω | X ω ≤ x}) ∧
        (∀ x : ℝ, μ₁.real {ω | X ω ≤ x} ≤ μ₂.real {ω | Y ω ≤ x}) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2407_11725.EqInLaw` by equality of sublevel
probabilities. -/
theorem eqInLaw_iff_forall_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (X : Ω₁ → ℝ) (μ₂ : Measure Ω₂) (Y : Ω₂ → ℝ) :
    EqInLaw μ₁ X μ₂ Y ↔ ∀ x : ℝ, μ₁.real {ω | X ω ≤ x} = μ₂.real {ω | Y ω ≤ x} := by
  rw [eqInLaw_iff]
  exact ⟨fun ⟨h₁, h₂⟩ x ↦ le_antisymm (h₂ x) (h₁ x),
    fun h ↦ ⟨fun x ↦ (h x).ge, fun x ↦ (h x).le⟩⟩

/-- Reflexivity of `Papers.arxiv_2407_11725.StochasticLe`. -/
theorem StochasticLe.refl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    StochasticLe μ X μ X := fun _ ↦ le_rfl

/-- Transitivity of `Papers.arxiv_2407_11725.StochasticLe`. -/
theorem StochasticLe.trans {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₃] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {Z : Ω₃ → ℝ}
    (h₁ : StochasticLe μ₁ X μ₂ Y) (h₂ : StochasticLe μ₂ Y μ₃ Z) :
    StochasticLe μ₁ X μ₃ Z := fun x ↦ (h₂ x).trans (h₁ x)

/-- Reflexivity of `Papers.arxiv_2407_11725.EqInLaw`. -/
theorem EqInLaw.refl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) :
    EqInLaw μ X μ X := ⟨StochasticLe.refl μ X, StochasticLe.refl μ X⟩

/-- Symmetry of `Papers.arxiv_2407_11725.EqInLaw`. -/
theorem EqInLaw.symm {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    (h : EqInLaw μ₁ X μ₂ Y) : EqInLaw μ₂ Y μ₁ X := ⟨h.2, h.1⟩

/-- Transitivity of `Papers.arxiv_2407_11725.EqInLaw`. -/
theorem EqInLaw.trans {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₃] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {Z : Ω₃ → ℝ}
    (h₁ : EqInLaw μ₁ X μ₂ Y) (h₂ : EqInLaw μ₂ Y μ₃ Z) :
    EqInLaw μ₁ X μ₃ Z := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Right composition of `Papers.arxiv_2407_11725.StochasticLe` with
`Papers.arxiv_2407_11725.EqInLaw`. -/
theorem StochasticLe.trans_eqInLaw {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₃] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {Z : Ω₃ → ℝ}
    (h₁ : StochasticLe μ₁ X μ₂ Y) (h₂ : EqInLaw μ₂ Y μ₃ Z) :
    StochasticLe μ₁ X μ₃ Z := h₁.trans h₂.1

/-- Left composition of `Papers.arxiv_2407_11725.EqInLaw` with
`Papers.arxiv_2407_11725.StochasticLe`. -/
theorem EqInLaw.trans_stochasticLe {Ω₁ Ω₂ Ω₃ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace Ω₃] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} {Z : Ω₃ → ℝ}
    (h₁ : EqInLaw μ₁ X μ₂ Y) (h₂ : StochasticLe μ₂ Y μ₃ Z) :
    StochasticLe μ₁ X μ₃ Z := h₁.1.trans h₂

/-- Measurable random variables with equal pushforward distributions are equal in law. -/
theorem EqInLaw.of_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (h : μ₁.map X = μ₂.map Y) :
    EqInLaw μ₁ X μ₂ Y := by
  rw [eqInLaw_iff_forall_le]
  intro x
  change μ₁.real (X ⁻¹' Set.Iic x) = μ₂.real (Y ⁻¹' Set.Iic x)
  rw [← map_measureReal_apply hX measurableSet_Iic, ← map_measureReal_apply hY measurableSet_Iic, h]

/-- For measurable real random variables on probability spaces, `StochasticLe` is equivalent to
reversed pointwise comparison of their pushforward cumulative distribution functions. -/
theorem stochasticLe_iff_cdf_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    StochasticLe μ₁ X μ₂ Y ↔ ∀ x : ℝ, cdf (μ₂.map Y) x ≤ cdf (μ₁.map X) x := by
  have _ : IsProbabilityMeasure (μ₁.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ₂.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  rw [stochasticLe_iff]
  refine forall_congr' fun x ↦ ?_
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hX measurableSet_Iic,
    map_measureReal_apply hY measurableSet_Iic]
  rfl

/-- For measurable real random variables on probability spaces, `StochasticLe` is equivalent to
`IsStochasticallyDominated` between their pushforward distributions on `ℝ`. -/
theorem stochasticLe_iff_isStochasticallyDominated {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    (hX : Measurable X) (hY : Measurable Y) :
    StochasticLe μ₁ X μ₂ Y ↔ IsStochasticallyDominated (μ₁.map X) (μ₂.map Y) := by
  have _ : IsProbabilityMeasure (μ₁.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ₂.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  rw [stochasticLe_iff_cdf_le hX hY, isStochasticallyDominated_iff_cdf_le]

/-- Almost-everywhere inequality `X ≤ Y` on a probability space implies `StochasticLe P X P Y`. -/
theorem stochasticLe_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (h : ∀ᵐ ω ∂P, X ω ≤ Y ω) :
    StochasticLe P X P Y := by
  rw [stochasticLe_iff_cdf_le hX hY]
  have hLawX : HasLaw X (P.map X) P := ⟨hX.aemeasurable, rfl⟩
  have hLawY : HasLaw Y (P.map Y) P := ⟨hY.aemeasurable, rfl⟩
  exact fun x ↦ hLawX.cdf_le_of_ae_le hLawY h x

end StochasticOrder

/-! ### 2. Running Maximum and Boundedness Comparison -/

section RunningMax

/-- Running maximum `max {A 1 ω, ..., A n ω}` of a `1`-indexed real process `A`, returning `A 1 ω`
when `n = 0`. -/
def runningMax {Ω : Type*} (A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.Icc 1 (max 1 n)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 n⟩⟩ fun k ↦ A k ω

/-- Definitional unfolding of `Papers.arxiv_2407_11725.runningMax`. -/
theorem runningMax_def {Ω : Type*} (A : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    runningMax A n ω =
      (Finset.Icc 1 (max 1 n)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 n⟩⟩
        fun k ↦ A k ω :=
  rfl

/-- At `n = 1`, `runningMax A 1 ω = A 1 ω`. -/
theorem runningMax_one {Ω : Type*} (A : ℕ → Ω → ℝ) (ω : Ω) :
    runningMax A 1 ω = A 1 ω := by
  simp [runningMax_def]

/-- Pointwise lower bound `A k ω ≤ runningMax A n ω` whenever `1 ≤ k ≤ n`. -/
theorem le_runningMax {Ω : Type*} (A : ℕ → Ω → ℝ) {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    A k ω ≤ runningMax A n ω :=
  Finset.le_sup' (fun j ↦ A j ω) (Finset.mem_Icc.mpr ⟨hk1, hkn.trans (le_max_right 1 n)⟩)

/-- Monotonicity of `runningMax A n ω` in the time index `n`. -/
theorem runningMax_mono {Ω : Type*} (A : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    runningMax A m ω ≤ runningMax A n ω := by
  rw [runningMax_def, runningMax_def]
  exact Finset.sup'_mono (fun k ↦ A k ω) (Finset.Icc_subset_Icc_right (max_le_max_left 1 hmn))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left 1 m⟩⟩

/-- Sublevel equivalence for `runningMax` when `1 ≤ n`: `runningMax A n ω ≤ M` holds if and only
if `A k ω ≤ M` for all `k ∈ {1, ..., n}`. -/
theorem runningMax_le_iff {Ω : Type*} (A : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) (M : ℝ) :
    runningMax A n ω ≤ M ↔ ∀ k ∈ Finset.Icc 1 n, A k ω ≤ M :=
  ⟨fun h k hk ↦ (le_runningMax A (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 ω).trans h,
    fun h ↦ by
      rw [runningMax_def]
      exact Finset.sup'_le _ _ fun k hk ↦
        h k (by simpa [Finset.mem_Icc, max_eq_right hn] using hk)⟩

/-- Step-one recursion `runningMax A (n + 1) ω = max (runningMax A n ω) (A (n + 1) ω)` for
`1 ≤ n`. -/
theorem runningMax_succ {Ω : Type*} (A : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    runningMax A (n + 1) ω = max (runningMax A n ω) (A (n + 1) ω) := by
  refine le_antisymm ?_ ?_
  · rw [runningMax_le_iff A (by omega) ω]
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hkn) with hlt | rfl
    · exact (le_runningMax A hk1 (Nat.lt_succ_iff.mp hlt) ω).trans (le_max_left _ _)
    · exact le_max_right _ _
  · exact max_le (runningMax_mono A (Nat.le_succ n) ω) (le_runningMax A (by omega) le_rfl ω)

/-- Congruence of `runningMax` on `{1, ..., max 1 n}`. -/
theorem runningMax_congr {Ω₁ Ω₂ : Type*} {A₁ : ℕ → Ω₁ → ℝ} {A₂ : ℕ → Ω₂ → ℝ} {n : ℕ}
    {ω₁ : Ω₁} {ω₂ : Ω₂} (h : ∀ k ∈ Finset.Icc 1 (max 1 n), A₁ k ω₁ = A₂ k ω₂) :
    runningMax A₁ n ω₁ = runningMax A₂ n ω₂ := by
  rw [runningMax_def, runningMax_def]
  exact Finset.sup'_congr _ rfl h

/-- Measurability of `runningMax A n` when every coordinate `A k` for `1 ≤ k ≤ max 1 n` is
measurable. -/
theorem measurable_runningMax {Ω : Type*} [MeasurableSpace Ω] {A : ℕ → Ω → ℝ} (n : ℕ)
    (hA : ∀ k ∈ Finset.Icc 1 (max 1 n), Measurable (A k)) :
    Measurable (runningMax A n) := by
  have hge : ∀ m : ℕ, 1 ≤ m → (∀ k ∈ Finset.Icc 1 m, Measurable (A k)) →
      Measurable (runningMax A m) := by
    intro m hm hAm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [show runningMax A 1 = A 1 from funext (runningMax_one A)]
      exact hAm 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    | succ k hk ih =>
      rw [show runningMax A (k + 1) = fun ω ↦ max (runningMax A k ω) (A (k + 1) ω) from
        funext (runningMax_succ A hk)]
      refine (ih fun j hj ↦ hAm j (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ k)⟩)).max ?_
      exact hAm (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  by_cases hn : 1 ≤ n
  · exact hge n hn (by simpa [max_eq_right hn] using hA)
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [show runningMax A 0 = runningMax A 1 from by ext ω; simp [runningMax_def]]
    exact hge 1 le_rfl (by simpa using hA)

private lemma setOf_bddAbove_eq_iUnion_V {Ω : Type*} (A : ℕ → Ω → ℝ) :
    {ω | ∃ M : ℝ, ∀ n ≥ 1, A n ω ≤ M} =
      ⋃ m : ℕ, ⋂ n : ℕ, {ω | runningMax A (n + 1) ω ≤ (m : ℝ)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨m, hm⟩ := exists_nat_ge M
    exact ⟨m, fun n ↦ (runningMax_le_iff A (Nat.succ_pos n) ω (m : ℝ)).mpr fun k hk ↦
      (hM k (Finset.mem_Icc.mp hk).1).trans hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact (le_runningMax A hn le_rfl ω).trans (hm k)

/-- Boundedness-above probability comparison from running-maximum stochastic dominance: if the
running maxima of `B` are stochastically smaller than those of `A`, then `A` is bounded above
with no larger probability than `B`. -/
theorem prob_bddAbove_le_of_runningMax_stochasticLe {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {A : ℕ → Ω₁ → ℝ} {B : ℕ → Ω₂ → ℝ}
    (hA_meas : ∀ n ≥ 1, Measurable (A n)) (hB_meas : ∀ n ≥ 1, Measurable (B n))
    (h_st : ∀ n ≥ 1, StochasticLe P₂ (runningMax B n) P₁ (runningMax A n)) :
    P₁ {ω | ∃ M : ℝ, ∀ n ≥ 1, A n ω ≤ M} ≤ P₂ {ω | ∃ M : ℝ, ∀ n ≥ 1, B n ω ≤ M} := by
  let VA : ℕ → Set Ω₁ := fun m ↦ ⋂ n : ℕ, {ω | runningMax A (n + 1) ω ≤ (m : ℝ)}
  let VB : ℕ → Set Ω₂ := fun m ↦ ⋂ n : ℕ, {ω | runningMax B (n + 1) ω ≤ (m : ℝ)}
  have hVA_mono : Monotone VA := fun _ _ h12 _ hω ↦ Set.mem_iInter.mpr fun n ↦ by
    have hle : runningMax A (n + 1) _ ≤ _ := Set.mem_iInter.mp hω n
    exact hle.trans (Nat.cast_le.mpr h12)
  have hVB_mono : Monotone VB := fun _ _ h12 _ hω ↦ Set.mem_iInter.mpr fun n ↦ by
    have hle : runningMax B (n + 1) _ ≤ _ := Set.mem_iInter.mp hω n
    exact hle.trans (Nat.cast_le.mpr h12)
  rw [setOf_bddAbove_eq_iUnion_V A, setOf_bddAbove_eq_iUnion_V B]
  refine le_of_tendsto_of_tendsto (tendsto_measure_iUnion_atTop hVA_mono)
    (tendsto_measure_iUnion_atTop hVB_mono) (Eventually.of_forall fun m ↦ ?_)
  have hmA : ∀ n : ℕ, NullMeasurableSet {ω | runningMax A (n + 1) ω ≤ (m : ℝ)} P₁ := fun n ↦
    ((measurable_runningMax (n + 1) fun k hk ↦
      hA_meas k (Finset.mem_Icc.mp hk).1) measurableSet_Iic).nullMeasurableSet
  have hmB : ∀ n : ℕ, NullMeasurableSet {ω | runningMax B (n + 1) ω ≤ (m : ℝ)} P₂ := fun n ↦
    ((measurable_runningMax (n + 1) fun k hk ↦
      hB_meas k (Finset.mem_Icc.mp hk).1) measurableSet_Iic).nullMeasurableSet
  have haA : Antitone fun n : ℕ ↦ {ω | runningMax A (n + 1) ω ≤ (m : ℝ)} := fun _ _ h12 ω hω ↦
    (runningMax_mono A (Nat.succ_le_succ h12) ω).trans hω
  have haB : Antitone fun n : ℕ ↦ {ω | runningMax B (n + 1) ω ≤ (m : ℝ)} := fun _ _ h12 ω hω ↦
    (runningMax_mono B (Nat.succ_le_succ h12) ω).trans hω
  refine le_of_tendsto_of_tendsto (tendsto_measure_iInter_atTop hmA haA ⟨0, measure_ne_top P₁ _⟩)
    (tendsto_measure_iInter_atTop hmB haB ⟨0, measure_ne_top P₂ _⟩)
    (Eventually.of_forall fun n ↦ ?_)
  have hreal := (stochasticLe_iff _ _ _ _).mp (h_st (n + 1) (Nat.succ_pos n)) (m : ℝ)
  rw [measureReal_def, measureReal_def] at hreal
  exact (ENNReal.toReal_le_toReal (measure_ne_top P₁ _) (measure_ne_top P₂ _)).mp hreal

/-- Real-valued boundedness-above probability comparison from running-maximum stochastic dominance.
-/
theorem probReal_bddAbove_le_of_runningMax_stochasticLe {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {A : ℕ → Ω₁ → ℝ} {B : ℕ → Ω₂ → ℝ}
    (hA_meas : ∀ n ≥ 1, Measurable (A n)) (hB_meas : ∀ n ≥ 1, Measurable (B n))
    (h_st : ∀ n ≥ 1, StochasticLe P₂ (runningMax B n) P₁ (runningMax A n)) :
    P₁.real {ω | ∃ M : ℝ, ∀ n ≥ 1, A n ω ≤ M} ≤ P₂.real {ω | ∃ M : ℝ, ∀ n ≥ 1, B n ω ≤ M} :=
  ENNReal.toReal_mono (measure_ne_top P₂ _)
    (prob_bddAbove_le_of_runningMax_stochasticLe hA_meas hB_meas h_st)

private lemma setOf_bounded_eq_bddAbove {Ω : Type*} {C : ℕ → Ω → ℝ}
    (hC : ∀ n ≥ 1, ∀ ω, 0 ≤ C n ω) :
    {ω | ∃ M : ℝ, ∀ n ≥ 1, |C n ω| ≤ M} = {ω | ∃ M : ℝ, ∀ n ≥ 1, C n ω ≤ M} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun n hn ↦ (le_abs_self (C n ω)).trans (hM n hn)⟩,
    fun ⟨M, hM⟩ ↦ ⟨M, fun n hn ↦ ?_⟩⟩
  rw [abs_of_nonneg (hC n hn ω)]
  exact hM n hn

/-- Boundedness probability comparison for nonnegative processes from running-maximum stochastic
dominance. -/
theorem prob_bounded_le_of_runningMax_stochasticLe {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {A : ℕ → Ω₁ → ℝ} {B : ℕ → Ω₂ → ℝ}
    (hA_meas : ∀ n ≥ 1, Measurable (A n)) (hB_meas : ∀ n ≥ 1, Measurable (B n))
    (hA_nonneg : ∀ n ≥ 1, ∀ ω, 0 ≤ A n ω) (hB_nonneg : ∀ n ≥ 1, ∀ ω, 0 ≤ B n ω)
    (h_st : ∀ n ≥ 1, StochasticLe P₂ (runningMax B n) P₁ (runningMax A n)) :
    P₁ {ω | ∃ M : ℝ, ∀ n ≥ 1, |A n ω| ≤ M} ≤ P₂ {ω | ∃ M : ℝ, ∀ n ≥ 1, |B n ω| ≤ M} := by
  rw [setOf_bounded_eq_bddAbove hA_nonneg, setOf_bounded_eq_bddAbove hB_nonneg]
  exact prob_bddAbove_le_of_runningMax_stochasticLe hA_meas hB_meas h_st

/-- Real-valued boundedness probability comparison for nonnegative processes from running-maximum
stochastic dominance. -/
theorem probReal_bounded_le_of_runningMax_stochasticLe {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {A : ℕ → Ω₁ → ℝ} {B : ℕ → Ω₂ → ℝ}
    (hA_meas : ∀ n ≥ 1, Measurable (A n)) (hB_meas : ∀ n ≥ 1, Measurable (B n))
    (hA_nonneg : ∀ n ≥ 1, ∀ ω, 0 ≤ A n ω) (hB_nonneg : ∀ n ≥ 1, ∀ ω, 0 ≤ B n ω)
    (h_st : ∀ n ≥ 1, StochasticLe P₂ (runningMax B n) P₁ (runningMax A n)) :
    P₁.real {ω | ∃ M : ℝ, ∀ n ≥ 1, |A n ω| ≤ M} ≤
      P₂.real {ω | ∃ M : ℝ, ∀ n ≥ 1, |B n ω| ≤ M} :=
  ENNReal.toReal_mono (measure_ne_top P₂ _)
    (prob_bounded_le_of_runningMax_stochasticLe hA_meas hB_meas hA_nonneg hB_nonneg h_st)

end RunningMax

/-! ### 3. Conditional Probability Set, Path-Law Uniqueness, and Sign-Flipped Coupling -/

section SignFlippedCoupling

/-- The set of all conditional success probabilities `(f₁, fSucc n y)` attained over binary
prefixes `y ∈ {-1, 1}^{n + 1}`. -/
def condProbSet (f₁ : ℝ) (fSucc : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ) : Set ℝ :=
  {f₁} ∪ ⋃ n : ℕ, {s | ∃ y : Fin (n + 1) → ℝ, (∀ i, y i = 1 ∨ y i = -1) ∧ s = fSucc n y}

/-- Definitional unfolding of `Papers.arxiv_2407_11725.condProbSet`. -/
theorem condProbSet_def (f₁ : ℝ) (fSucc : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ) :
    condProbSet f₁ fSucc =
      {f₁} ∪ ⋃ n : ℕ, {s | ∃ y : Fin (n + 1) → ℝ, (∀ i, y i = 1 ∨ y i = -1) ∧ s = fSucc n y} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2407_11725.condProbSet`. -/
@[simp, grind =]
theorem mem_condProbSet_iff {f₁ : ℝ} {fSucc : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ} {s : ℝ} :
    s ∈ condProbSet f₁ fSucc ↔
      s = f₁ ∨ ∃ (n : ℕ) (y : Fin (n + 1) → ℝ), (∀ i, y i = 1 ∨ y i = -1) ∧ s = fSucc n y := by
  simp [condProbSet_def]

/-- Uniqueness of the full shifted path law `(Y 1, Y 2, ...)` for two binary conditional
processes sharing `(f₁, fSucc)`. -/
theorem IsBinaryConditionalProcess.pathLaw_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y₁ : ℕ → Ω₁ → ℝ} {Y₂ : ℕ → Ω₂ → ℝ} {f₁ : ℝ} {fSucc : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ}
    (h₁ : IsBinaryConditionalProcess P₁ Y₁ f₁ fSucc)
    (h₂ : IsBinaryConditionalProcess P₂ Y₂ f₁ fSucc) :
    P₁.map (fun ω n ↦ Y₁ (n + 1) ω) = P₂.map (fun ω n ↦ Y₂ (n + 1) ω) := by
  have hm₁ : Measurable (fun ω n ↦ Y₁ (n + 1) ω) :=
    measurable_pi_iff.mpr fun n ↦ h₁.1 (n + 1) (by omega)
  have hm₂ : Measurable (fun ω n ↦ Y₂ (n + 1) ω) :=
    measurable_pi_iff.mpr fun n ↦ h₂.1 (n + 1) (by omega)
  have _ : IsProbabilityMeasure (P₁.map (fun ω n ↦ Y₁ (n + 1) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm₁.aemeasurable).mpr inferInstance
  refine measure_eq_of_prefixProj_map_eq fun n ↦ ?_
  rw [Measure.map_map (measurable_prefixProj n) hm₁,
    Measure.map_map (measurable_prefixProj n) hm₂]
  have hc₁ : prefixProj ℝ n ∘ (fun ω k ↦ Y₁ (k + 1) ω) =
      fun ω (i : Fin n) ↦ Y₁ (i.1 + 1) ω :=
    funext fun ω ↦ funext fun i ↦ prefixProj_apply n (fun k ↦ Y₁ (k + 1) ω) i
  have hc₂ : prefixProj ℝ n ∘ (fun ω k ↦ Y₂ (k + 1) ω) =
      fun ω (i : Fin n) ↦ Y₂ (i.1 + 1) ω :=
    funext fun ω ↦ funext fun i ↦ prefixProj_apply n (fun k ↦ Y₂ (k + 1) ω) i
  rw [hc₁, hc₂]
  exact h₁.prefixLaw_eq h₂ n

/-- Coupled `±1`-valued binary outcome sequence on `ℕ → ℝ` driven by predictable thresholds
`(h₀, hSucc)`. -/
noncomputable def coupledY (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | 1, u => if u 1 ≤ h₀ then 1 else -1
  | n + 2, u => if u (n + 2) ≤ hSucc n u then 1 else -1

/-- Value of `Papers.arxiv_2407_11725.coupledY` at `n = 0`. -/
@[simp]
theorem coupledY_zero (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (u : ℕ → ℝ) :
    coupledY h₀ hSucc 0 u = 0 := by rw [coupledY]

/-- Value of `Papers.arxiv_2407_11725.coupledY` at `n = 1`. -/
@[simp]
theorem coupledY_one (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (u : ℕ → ℝ) :
    coupledY h₀ hSucc 1 u = if u 1 ≤ h₀ then 1 else -1 := by rw [coupledY]

/-- Value of `Papers.arxiv_2407_11725.coupledY` at `n + 2`. -/
@[simp]
theorem coupledY_succ (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (u : ℕ → ℝ) :
    coupledY h₀ hSucc (n + 2) u = if u (n + 2) ≤ hSucc n u then 1 else -1 := by rw [coupledY]

/-- Cumulative sum process `∑_{k=1}^n coupledY h₀ hSucc k u` of the coupled binary outcomes. -/
noncomputable def coupledS (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (u : ℕ → ℝ) : ℝ :=
  cumSum (fun k ↦ coupledY h₀ hSucc k u) n

/-- Definitional unfolding of `Papers.arxiv_2407_11725.coupledS`. -/
theorem coupledS_def (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (u : ℕ → ℝ) :
    coupledS h₀ hSucc n u = cumSum (fun k ↦ coupledY h₀ hSucc k u) n := rfl

/-- Value of `Papers.arxiv_2407_11725.coupledS` at `n = 0`. -/
@[simp]
theorem coupledS_zero (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (u : ℕ → ℝ) :
    coupledS h₀ hSucc 0 u = 0 := by rw [coupledS_def, cumSum_zero]

/-- Value of `Papers.arxiv_2407_11725.coupledS` at `n = 1`. -/
theorem coupledS_one (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (u : ℕ → ℝ) :
    coupledS h₀ hSucc 1 u = coupledY h₀ hSucc 1 u := by rw [coupledS_def, cumSum_one]

/-- Step-one recursion `coupledS h₀ hSucc (n + 1) u = coupledS h₀ hSucc n u +
coupledY h₀ hSucc (n + 1) u`. -/
theorem coupledS_succ (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (u : ℕ → ℝ) :
    coupledS h₀ hSucc (n + 1) u = coupledS h₀ hSucc n u + coupledY h₀ hSucc (n + 1) u := by
  rw [coupledS_def, cumSum_succ, coupledS_def]

/-- Sign-flipped coupled increment process `Z` with parameter `p`, aligned with `u (n + 2) ≤ p`
when `coupledS (n + 1) u ≥ 0` and with `1 - p < u (n + 2)` when `coupledS (n + 1) u < 0`. -/
noncomputable def coupledZ (p h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | 1, u => if u 1 ≤ p then 1 else -1
  | n + 2, u =>
    if 0 ≤ coupledS h₀ hSucc (n + 1) u then
      if u (n + 2) ≤ p then 1 else -1
    else
      if 1 - p < u (n + 2) then 1 else -1

/-- Value of `Papers.arxiv_2407_11725.coupledZ` at `n = 0`. -/
@[simp]
theorem coupledZ_zero (p h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (u : ℕ → ℝ) :
    coupledZ p h₀ hSucc 0 u = 0 := by rw [coupledZ]

/-- Value of `Papers.arxiv_2407_11725.coupledZ` at `n = 1`. -/
@[simp]
theorem coupledZ_one (p h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (u : ℕ → ℝ) :
    coupledZ p h₀ hSucc 1 u = if u 1 ≤ p then 1 else -1 := by rw [coupledZ]

/-- Value of `Papers.arxiv_2407_11725.coupledZ` at `n + 2`. -/
@[simp]
theorem coupledZ_succ (p h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (u : ℕ → ℝ) :
    coupledZ p h₀ hSucc (n + 2) u =
      if 0 ≤ coupledS h₀ hSucc (n + 1) u then
        if u (n + 2) ≤ p then 1 else -1
      else
        if 1 - p < u (n + 2) then 1 else -1 := by rw [coupledZ]

/-- Reflected random walk process `B` driven by `coupledZ p h₀ hSucc`. -/
noncomputable def coupledB (p h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, u => |coupledB p h₀ hSucc (n + 1) u + coupledZ p h₀ hSucc (n + 2) u|

/-- Value of `Papers.arxiv_2407_11725.coupledB` at `n = 0`. -/
@[simp]
theorem coupledB_zero (p h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (u : ℕ → ℝ) :
    coupledB p h₀ hSucc 0 u = 0 := by rw [coupledB]

/-- Value of `Papers.arxiv_2407_11725.coupledB` at `n = 1`. -/
@[simp]
theorem coupledB_one (p h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (u : ℕ → ℝ) :
    coupledB p h₀ hSucc 1 u = 1 := by rw [coupledB]

/-- Value of `Papers.arxiv_2407_11725.coupledB` at `n + 2`. -/
@[simp]
theorem coupledB_succ (p h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ) (n : ℕ) (u : ℕ → ℝ) :
    coupledB p h₀ hSucc (n + 2) u =
      |coupledB p h₀ hSucc (n + 1) u + coupledZ p h₀ hSucc (n + 2) u| := by rw [coupledB]

private lemma measurable_ite_le_block {k n : ℕ} (hkn : k ≤ n) {f : (ℕ → ℝ) → ℝ}
    (hf : Measurable[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) (Set.Iic n)] f) :
    Measurable[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) (Set.Iic n)]
      fun u ↦ if u k ≤ f u then (1 : ℝ) else -1 :=
  Measurable.ite
    (((measurable_blockSigma_of_mem (Z := fun j (u : ℕ → ℝ) ↦ u j)
      (Set.mem_Iic.mpr hkn)).prodMk hf) measurableSet_le')
    measurable_const measurable_const

private lemma measurable_coupledY_block (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ)
    (hhSucc : ∀ n, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n)) :
    ∀ n : ℕ, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic n)] (coupledY h₀ hSucc n)
  | 0 => by
    rw [show coupledY h₀ hSucc 0 = fun _ ↦ 0 from funext (coupledY_zero h₀ hSucc)]
    exact measurable_const
  | 1 => by
    rw [show coupledY h₀ hSucc 1 = fun u ↦ if u 1 ≤ h₀ then 1 else -1 from
      funext (coupledY_one h₀ hSucc)]
    exact measurable_ite_le_block le_rfl measurable_const
  | n + 2 => by
    rw [show coupledY h₀ hSucc (n + 2) = fun u ↦ if u (n + 2) ≤ hSucc n u then 1 else -1 from
      funext (coupledY_succ h₀ hSucc n)]
    exact measurable_ite_le_block le_rfl
      ((hhSucc n).mono (blockSigma_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ (n + 1)))) le_rfl)

private lemma measurable_coupledS_block (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ)
    (hhSucc : ∀ n, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n)) :
    ∀ n : ℕ, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic n)] (coupledS h₀ hSucc n)
  | 0 => by
    rw [show coupledS h₀ hSucc 0 = fun _ ↦ 0 from funext (coupledS_zero h₀ hSucc)]
    exact measurable_const
  | n + 1 => by
    rw [show coupledS h₀ hSucc (n + 1) =
        fun u ↦ coupledS h₀ hSucc n u + coupledY h₀ hSucc (n + 1) u from
      funext (coupledS_succ h₀ hSucc n)]
    have hprev := (measurable_coupledS_block h₀ hSucc hhSucc n).mono
      (blockSigma_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ n))) le_rfl
    exact hprev.add (measurable_coupledY_block h₀ hSucc hhSucc (n + 1))

private lemma measurable_coupledZ_block (p h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ)
    (hhSucc : ∀ n, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n)) :
    ∀ n : ℕ, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic n)] (coupledZ p h₀ hSucc n)
  | 0 => by
    rw [show coupledZ p h₀ hSucc 0 = fun _ ↦ 0 from funext (coupledZ_zero p h₀ hSucc)]
    exact measurable_const
  | 1 => by
    rw [show coupledZ p h₀ hSucc 1 = fun u ↦ if u 1 ≤ p then 1 else -1 from
      funext (coupledZ_one p h₀ hSucc)]
    exact measurable_ite_le_block le_rfl measurable_const
  | n + 2 => by
    rw [show coupledZ p h₀ hSucc (n + 2) = fun u ↦
      if 0 ≤ coupledS h₀ hSucc (n + 1) u then
        if u (n + 2) ≤ p then 1 else -1
      else
        if 1 - p < u (n + 2) then 1 else -1 from funext (coupledZ_succ p h₀ hSucc n)]
    have hu : Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 2))]
        (fun u : ℕ → ℝ ↦ u (n + 2)) :=
      measurable_blockSigma_of_mem (Z := fun k (u : ℕ → ℝ) ↦ u k) (Set.mem_Iic.mpr le_rfl)
    have hS : Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 2))]
        (coupledS h₀ hSucc (n + 1)) :=
      (measurable_coupledS_block h₀ hSucc hhSucc (n + 1)).mono
        (blockSigma_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ (n + 1)))) le_rfl
    have hc2 : Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 2))]
        (fun u : ℕ → ℝ ↦ if 1 - p < u (n + 2) then (1 : ℝ) else -1) :=
      Measurable.ite
        ((measurable_const.prodMk hu) (isOpen_lt continuous_fst continuous_snd).measurableSet)
        measurable_const measurable_const
    exact Measurable.ite ((measurable_const.prodMk hS) measurableSet_le')
      (measurable_ite_le_block le_rfl measurable_const) hc2

private lemma coupledZ_eq_one_or_neg_one (p h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (u : ℕ → ℝ) :
    coupledZ p h₀ hSucc n u = 1 ∨ coupledZ p h₀ hSucc n u = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero => rw [Nat.zero_add, coupledZ_one]; split_ifs <;> simp
  | succ k => rw [Nat.add_assoc, coupledZ_succ]; split_ifs <;> simp

private lemma coupledZ_block_inter_eq_one {p h₀ : ℝ} {hSucc : ℕ → (ℕ → ℝ) → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhSucc : ∀ n, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n))
    (k : ℕ) {A : Set (ℕ → ℝ)}
    (hA : MeasurableSet[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) (Set.Iic (k + 1))] A) :
    uniformSeqMeasure (A ∩ {u | coupledZ p h₀ hSucc (k + 2) u = 1}) =
      uniformSeqMeasure A * ENNReal.ofReal p := by
  have hind_coord : iIndepFun (fun j (u : ℕ → ℝ) ↦ u j) uniformSeqMeasure := by
    rw [uniformSeqMeasure_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hind : Indep (blockSigma (fun j (u : ℕ → ℝ) ↦ u j) (Set.Iic (k + 1)))
      (blockSigma (fun j (u : ℕ → ℝ) ↦ u j) {k + 2}) uniformSeqMeasure := by
    refine indep_blockSigma_of_disjoint hind_coord measurable_pi_apply ?_
    rw [Set.disjoint_singleton_right]; simp
  have hS_meas : Measurable[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) (Set.Iic (k + 1))]
      (coupledS h₀ hSucc (k + 1)) :=
    measurable_coupledS_block h₀ hSucc hhSucc (k + 1)
  let A₁ : Set (ℕ → ℝ) := A ∩ {u | 0 ≤ coupledS h₀ hSucc (k + 1) u}
  let A₂ : Set (ℕ → ℝ) := A ∩ {u | coupledS h₀ hSucc (k + 1) u < 0}
  let B₁ : Set (ℕ → ℝ) := {u | u (k + 2) ≤ p}
  let B₂ : Set (ℕ → ℝ) := {u | 1 - p < u (k + 2)}
  have hA₁_m : MeasurableSet[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) (Set.Iic (k + 1))] A₁ :=
    hA.inter ((measurable_const.prodMk hS_meas) measurableSet_le')
  have hA₂_m : MeasurableSet[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) (Set.Iic (k + 1))] A₂ :=
    hA.inter ((hS_meas.prodMk measurable_const)
      (isOpen_lt continuous_fst continuous_snd).measurableSet)
  have hu_next : Measurable[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) {k + 2}]
      (fun u : ℕ → ℝ ↦ u (k + 2)) :=
    measurable_blockSigma_of_mem (Z := fun j (u : ℕ → ℝ) ↦ u j) rfl
  have hB₁_m : MeasurableSet[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) {k + 2}] B₁ :=
    (hu_next.prodMk measurable_const) measurableSet_le'
  have hB₂_m : MeasurableSet[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) {k + 2}] B₂ :=
    (measurable_const.prodMk hu_next) (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hA₂_amb : MeasurableSet A₂ :=
    blockSigma_le (Set.Iic (k + 1)) (fun j _ ↦ measurable_pi_apply j) A₂ hA₂_m
  have hB₂_amb : MeasurableSet B₂ :=
    blockSigma_le {k + 2} (fun j _ ↦ measurable_pi_apply j) B₂ hB₂_m
  have hdisj_A : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro u h1 h2
    exact not_lt_of_ge (Set.mem_ofPred_eq.mp h1.2) (Set.mem_ofPred_eq.mp h2.2)
  have hunion_A : A₁ ∪ A₂ = A := by
    ext u; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, A₁, A₂]
    exact ⟨by rintro (h | h) <;> exact h.1, fun hu ↦
      (le_or_gt 0 (coupledS h₀ hSucc (k + 1) u)).imp (fun h ↦ ⟨hu, h⟩) (fun h ↦ ⟨hu, h⟩)⟩
  have hinter_eq :
      A ∩ {u | coupledZ p h₀ hSucc (k + 2) u = 1} = (A₁ ∩ B₁) ∪ (A₂ ∩ B₂) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, coupledZ_succ,
      A₁, A₂, B₁, B₂]
    constructor
    · rintro ⟨huA, hZ⟩
      by_cases hs : 0 ≤ coupledS h₀ hSucc (k + 1) u
      · rw [ite_eq_left hs] at hZ
        refine Or.inl ⟨⟨huA, hs⟩, ?_⟩
        by_contra hnot; rw [ite_eq_right hnot] at hZ; norm_num at hZ
      · rw [ite_eq_right hs] at hZ
        refine Or.inr ⟨⟨huA, lt_of_not_ge hs⟩, ?_⟩
        by_contra hnot; rw [ite_eq_right hnot] at hZ; norm_num at hZ
    · rintro (⟨⟨huA, hs⟩, hle⟩ | ⟨⟨huA, hs⟩, hlt⟩)
      · exact ⟨huA, by rw [ite_eq_left hs, ite_eq_left hle]⟩
      · exact ⟨huA, by rw [ite_eq_right (not_le_of_gt hs), ite_eq_left hlt]⟩
  have hB₁_val : uniformSeqMeasure B₁ = ENNReal.ofReal p := by
    change uniformSeqMeasure ((fun u : ℕ → ℝ ↦ u (k + 2)) ⁻¹' Set.Iic p) = ENNReal.ofReal p
    rw [← ofReal_measureReal, ← map_measureReal_apply (measurable_pi_apply (k + 2))
      measurableSet_Iic, uniformSeqMeasure_def, Measure.infinitePi_map_eval,
      measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hp0, hp1⟩]
  have hB₂_val : uniformSeqMeasure B₂ = ENNReal.ofReal p := by
    have heq : B₂ = ((fun u : ℕ → ℝ ↦ u (k + 2)) ⁻¹' Set.Iic (1 - p))ᶜ := by
      ext u; simp [B₂]
    have hIic : uniformSeqMeasure ((fun u : ℕ → ℝ ↦ u (k + 2)) ⁻¹' Set.Iic (1 - p)) =
        ENNReal.ofReal (1 - p) := by
      rw [← ofReal_measureReal, ← map_measureReal_apply (measurable_pi_apply (k + 2))
        measurableSet_Iic, uniformSeqMeasure_def, Measure.infinitePi_map_eval,
        measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨by linarith, by linarith⟩]
    rw [heq, measure_compl ((measurable_pi_apply (k + 2)) measurableSet_Iic) (measure_ne_top _ _),
      measure_univ, hIic, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by linarith)]
    ring_nf
  have hunion_m : uniformSeqMeasure ((A₁ ∩ B₁) ∪ (A₂ ∩ B₂)) =
      uniformSeqMeasure (A₁ ∩ B₁) + uniformSeqMeasure (A₂ ∩ B₂) :=
    measure_union (hdisj_A.mono Set.inter_subset_left Set.inter_subset_left)
      (hA₂_amb.inter hB₂_amb)
  have hunion_mA : uniformSeqMeasure (A₁ ∪ A₂) = uniformSeqMeasure A₁ + uniformSeqMeasure A₂ :=
    measure_union hdisj_A hA₂_amb
  rw [hinter_eq, hunion_m, (Indep_iff _ _ _).mp hind A₁ B₁ hA₁_m hB₁_m,
    (Indep_iff _ _ _).mp hind A₂ B₂ hA₂_m hB₂_m, hB₁_val, hB₂_val, ← add_mul, ← hunion_mA,
    hunion_A]

private lemma coupledZ_block_inter_eq_neg_one {p h₀ : ℝ} {hSucc : ℕ → (ℕ → ℝ) → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhSucc : ∀ n, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n))
    (k : ℕ) {A : Set (ℕ → ℝ)}
    (hA : MeasurableSet[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) (Set.Iic (k + 1))] A) :
    uniformSeqMeasure (A ∩ {u | coupledZ p h₀ hSucc (k + 2) u = -1}) =
      uniformSeqMeasure A * ENNReal.ofReal (1 - p) := by
  have hA_amb : MeasurableSet A :=
    blockSigma_le (Set.Iic (k + 1)) (fun j _ ↦ measurable_pi_apply j) A hA
  have hZ_meas : Measurable (coupledZ p h₀ hSucc (k + 2)) :=
    (measurable_coupledZ_block p h₀ hSucc hhSucc (k + 2)).mono
      (blockSigma_le _ fun j _ ↦ measurable_pi_apply j) le_rfl
  have hdisj : Disjoint (A ∩ {u | coupledZ p h₀ hSucc (k + 2) u = 1})
      (A ∩ {u | coupledZ p h₀ hSucc (k + 2) u = -1}) := by
    rw [Set.disjoint_left]
    intro u h1 h2
    have e1 : coupledZ p h₀ hSucc (k + 2) u = 1 := h1.2
    have e2 : coupledZ p h₀ hSucc (k + 2) u = -1 := h2.2
    linarith
  have hunion : (A ∩ {u | coupledZ p h₀ hSucc (k + 2) u = 1}) ∪
      (A ∩ {u | coupledZ p h₀ hSucc (k + 2) u = -1}) = A := by
    ext u; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨by rintro (h | h) <;> exact h.1, fun huA ↦
      (coupledZ_eq_one_or_neg_one p h₀ hSucc (by omega) u).imp
        (fun h ↦ ⟨huA, h⟩) (fun h ↦ ⟨huA, h⟩)⟩
  have hadd : uniformSeqMeasure A =
      uniformSeqMeasure (A ∩ {u | coupledZ p h₀ hSucc (k + 2) u = 1}) +
        uniformSeqMeasure (A ∩ {u | coupledZ p h₀ hSucc (k + 2) u = -1}) := by
    have hu := measure_union (μ := uniformSeqMeasure) hdisj
      (hA_amb.inter (hZ_meas (measurableSet_singleton (-1))))
    rwa [hunion] at hu
  have hsum_p : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]
  have h1_val := coupledZ_block_inter_eq_one hp0 hp1 hhSucc k hA (h₀ := h₀)
  have htot : uniformSeqMeasure A =
      uniformSeqMeasure A * ENNReal.ofReal p + uniformSeqMeasure A * ENNReal.ofReal (1 - p) := by
    rw [← mul_add, hsum_p, mul_one]
  rw [h1_val] at hadd
  have hfin : uniformSeqMeasure A * ENNReal.ofReal p ≠ ⊤ := by
    rw [← h1_val]; exact measure_ne_top _ _
  exact (ENNReal.add_right_inj hfin).mp (hadd.symm.trans htot)

private lemma coupledZ_prob_eq_one {p h₀ : ℝ} {hSucc : ℕ → (ℕ → ℝ) → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhSucc : ∀ n, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n))
    {n : ℕ} (hn : 1 ≤ n) :
    uniformSeqMeasure {u | coupledZ p h₀ hSucc n u = 1} = ENNReal.ofReal p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero =>
    have heq : {u : ℕ → ℝ | coupledZ p h₀ hSucc (0 + 1) u = 1} =
        (fun u : ℕ → ℝ ↦ u 1) ⁻¹' Set.Iic p := by
      ext u
      simp only [Nat.zero_add, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, coupledZ_one]
      split_ifs with h <;> simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
    rw [heq, ← ofReal_measureReal, ← map_measureReal_apply (measurable_pi_apply 1)
      measurableSet_Iic, uniformSeqMeasure_def, Measure.infinitePi_map_eval,
      measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hp0, hp1⟩]
  | succ k =>
    have huniv := coupledZ_block_inter_eq_one (p := p) (h₀ := h₀) hp0 hp1 hhSucc k
      (A := Set.univ) MeasurableSet.univ
    simpa only [Set.univ_inter, measure_univ, one_mul, Nat.add_assoc] using huniv

private lemma coupledZ_prob_eq_neg_one {p h₀ : ℝ} {hSucc : ℕ → (ℕ → ℝ) → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhSucc : ∀ n, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n))
    {n : ℕ} (hn : 1 ≤ n) :
    uniformSeqMeasure {u | coupledZ p h₀ hSucc n u = -1} = ENNReal.ofReal (1 - p) := by
  have hZ_meas : Measurable (coupledZ p h₀ hSucc n) :=
    (measurable_coupledZ_block p h₀ hSucc hhSucc n).mono
      (blockSigma_le _ fun j _ ↦ measurable_pi_apply j) le_rfl
  have hm1 : MeasurableSet {u | coupledZ p h₀ hSucc n u = 1} :=
    hZ_meas (measurableSet_singleton 1)
  have hcompl : {u | coupledZ p h₀ hSucc n u = -1} = {u | coupledZ p h₀ hSucc n u = 1}ᶜ := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rcases coupledZ_eq_one_or_neg_one p h₀ hSucc hn u with h | h
    · simp [h]; norm_num
    · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]
  rw [hcompl, measure_compl hm1 (measure_ne_top _ _), measure_univ,
    coupledZ_prob_eq_one hp0 hp1 hhSucc hn, ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp0]

private lemma preimage_cases_of_pm_one {Ω : Type*} {Z : Ω → ℝ} (hZ : ∀ ω, Z ω = 1 ∨ Z ω = -1)
    (S : Set ℝ) :
    ((1 : ℝ) ∈ S ∧ (-1 : ℝ) ∈ S ∧ Z ⁻¹' S = Set.univ) ∨
    ((1 : ℝ) ∈ S ∧ (-1 : ℝ) ∉ S ∧ Z ⁻¹' S = {ω | Z ω = 1}) ∨
    ((1 : ℝ) ∉ S ∧ (-1 : ℝ) ∈ S ∧ Z ⁻¹' S = {ω | Z ω = -1}) ∨
    ((1 : ℝ) ∉ S ∧ (-1 : ℝ) ∉ S ∧ Z ⁻¹' S = ∅) := by
  by_cases h1 : (1 : ℝ) ∈ S <;> by_cases hm1 : (-1 : ℝ) ∈ S
  · refine Or.inl ⟨h1, hm1, Set.eq_univ_of_forall fun ω ↦ ?_⟩
    rcases hZ ω with h | h <;> simp [h, h1, hm1]
  · refine Or.inr (Or.inl ⟨h1, hm1, Set.ext fun ω ↦ ?_⟩)
    rcases hZ ω with h | h <;> simp [h, h1, hm1, show (-1 : ℝ) ≠ 1 by norm_num]
  · refine Or.inr (Or.inr (Or.inl ⟨h1, hm1, Set.ext fun ω ↦ ?_⟩))
    rcases hZ ω with h | h <;> simp [h, h1, hm1, show (1 : ℝ) ≠ -1 by norm_num]
  · refine Or.inr (Or.inr (Or.inr ⟨h1, hm1, Set.eq_empty_of_forall_notMem fun ω ↦ ?_⟩))
    rcases hZ ω with h | h <;> simp [h, h1, hm1]

private lemma measurableSet_preimage_block_of_pm_one {Ω : Type*} (m : MeasurableSpace Ω)
    {Z : Ω → ℝ} (hm : Measurable[m] Z) (hZ : ∀ ω, Z ω = 1 ∨ Z ω = -1) (S : Set ℝ) :
    MeasurableSet[m] (Z ⁻¹' S) := by
  rcases preimage_cases_of_pm_one hZ S with
    ⟨_, _, hpre⟩ | ⟨_, _, hpre⟩ | ⟨_, _, hpre⟩ | ⟨_, _, hpre⟩
  · rw [hpre]; exact @MeasurableSet.univ Ω m
  · rw [hpre]; exact hm (measurableSet_singleton 1)
  · rw [hpre]; exact hm (measurableSet_singleton (-1))
  · rw [hpre]; exact @MeasurableSet.empty Ω m

private lemma coupledZ_prefix_cylinder {p h₀ : ℝ} {hSucc : ℕ → (ℕ → ℝ) → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhSucc : ∀ n, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n))
    (E : ℕ → Set ℝ) :
    ∀ n : ℕ,
      uniformSeqMeasure {u | ∀ i < n, coupledZ p h₀ hSucc (i + 1) u ∈ E i} =
        ∏ i ∈ Finset.range n,
          uniformSeqMeasure ((fun u ↦ coupledZ p h₀ hSucc (i + 1) u) ⁻¹' E i)
  | 0 => by simp
  | 1 => by simp only [Finset.prod_range_one, Nat.lt_one_iff, forall_eq]; rfl
  | k + 2 => by
    let A : Set (ℕ → ℝ) := {u | ∀ i < k + 1, coupledZ p h₀ hSucc (i + 1) u ∈ E i}
    have hA_m : MeasurableSet[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) (Set.Iic (k + 1))] A := by
      have heq : A = ⋂ i ∈ Finset.range (k + 1),
          {u : ℕ → ℝ | coupledZ p h₀ hSucc (i + 1) u ∈ E i} := by
        ext u; simp [A, Finset.mem_range]
      rw [heq]
      refine MeasurableSet.biInter (Finset.range (k + 1)).countable_toSet fun i hi ↦ ?_
      have hZi : Measurable[blockSigma (fun j (u : ℕ → ℝ) ↦ u j) (Set.Iic (k + 1))]
          (coupledZ p h₀ hSucc (i + 1)) :=
        (measurable_coupledZ_block p h₀ hSucc hhSucc (i + 1)).mono
          (blockSigma_mono (Set.Iic_subset_Iic.mpr (Finset.mem_range.mp hi))) le_rfl
      exact measurableSet_preimage_block_of_pm_one _ hZi
        (coupledZ_eq_one_or_neg_one p h₀ hSucc (n := i + 1) (Nat.succ_pos i)) (E i)
    have hsplit : {u | ∀ i < k + 2, coupledZ p h₀ hSucc (i + 1) u ∈ E i} =
        A ∩ {u | coupledZ p h₀ hSucc (k + 2) u ∈ E (k + 1)} := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, A]
      exact ⟨fun h ↦ ⟨fun i hi ↦ h i (by omega), h (k + 1) (by omega)⟩,
        fun ⟨h1, h2⟩ i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h1 i) (fun h ↦ h ▸ h2)⟩
    have ih := coupledZ_prefix_cylinder (h₀ := h₀) hp0 hp1 hhSucc E (k + 1)
    rw [hsplit, Finset.prod_range_succ, ← ih]
    change uniformSeqMeasure (A ∩ (coupledZ p h₀ hSucc (k + 2)) ⁻¹' E (k + 1)) =
      uniformSeqMeasure A * uniformSeqMeasure ((coupledZ p h₀ hSucc (k + 2)) ⁻¹' E (k + 1))
    rcases preimage_cases_of_pm_one
        (coupledZ_eq_one_or_neg_one p h₀ hSucc (n := k + 2) (Nat.succ_pos _)) (E (k + 1)) with
        ⟨_, _, hpre⟩ | ⟨_, _, hpre⟩ | ⟨_, _, hpre⟩ | ⟨_, _, hpre⟩ <;> rw [hpre]
    · rw [Set.inter_univ, measure_univ, mul_one]
    · exact (coupledZ_block_inter_eq_one hp0 hp1 hhSucc k hA_m).trans
        (congrArg (uniformSeqMeasure A * ·) (coupledZ_prob_eq_one hp0 hp1 hhSucc (by omega)).symm)
    · exact (coupledZ_block_inter_eq_neg_one hp0 hp1 hhSucc k hA_m).trans
        (congrArg (uniformSeqMeasure A * ·)
          (coupledZ_prob_eq_neg_one hp0 hp1 hhSucc (by omega)).symm)
    · rw [Set.inter_empty, measure_empty, mul_zero]

/-- For `p ∈ [0, 1]` and any predictable threshold family `(h₀, hSucc)`, `(coupledB, coupledZ)`
forms a reflected random walk with parameter `p` on `(ℕ → ℝ, uniformSeqMeasure)`. -/
theorem isReflectedRandomWalk_coupled {p h₀ : ℝ} {hSucc : ℕ → (ℕ → ℝ) → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hhSucc : ∀ n, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n)) :
    IsReflectedRandomWalk p uniformSeqMeasure
      (coupledB p h₀ hSucc) (coupledZ p h₀ hSucc) := by
  have hZ_meas : ∀ n : ℕ, Measurable (coupledZ p h₀ hSucc n) := fun n ↦
    (measurable_coupledZ_block p h₀ hSucc hhSucc n).mono
      (blockSigma_le _ fun k _ ↦ measurable_pi_apply k) le_rfl
  have hB_meas : ∀ n : ℕ, Measurable (coupledB p h₀ hSucc n) := fun n ↦ by
    induction n using Nat.twoStepInduction with
    | zero =>
      rw [show coupledB p h₀ hSucc 0 = fun _ ↦ 0 from funext (coupledB_zero p h₀ hSucc)]
      exact measurable_const
    | one =>
      rw [show coupledB p h₀ hSucc 1 = fun _ ↦ 1 from funext (coupledB_one p h₀ hSucc)]
      exact measurable_const
    | more k _ ih =>
      rw [show coupledB p h₀ hSucc (k + 2) = fun u ↦
        |coupledB p h₀ hSucc (k + 1) u + coupledZ p h₀ hSucc (k + 2) u| from
        funext (coupledB_succ p h₀ hSucc k)]
      exact continuous_abs.measurable.comp (ih.add (hZ_meas (k + 2)))
  have hZ_indep : iIndepFun (fun n : ℕ ↦ coupledZ p h₀ hSucc (n + 1)) uniformSeqMeasure := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ hZ_meas (n + 1))]
    refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
    have hmap_Z : Measurable (fun u (k : ℕ) ↦ coupledZ p h₀ hSucc (k + 1) u) :=
      measurable_pi_iff.mpr fun k ↦ hZ_meas (k + 1)
    rw [Measure.map_apply hmap_Z (.pi s.countable_toSet fun i _ ↦ ht i)]
    let N : ℕ := s.sup id + 1
    let E : ℕ → Set ℝ := fun i ↦ if i ∈ s then t i else Set.univ
    have hpre : (fun u (k : ℕ) ↦ coupledZ p h₀ hSucc (k + 1) u) ⁻¹' Set.pi (↑s) t =
        {u | ∀ i < N, coupledZ p h₀ hSucc (i + 1) u ∈ E i} := by
      ext u; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_ofPred_eq, E]
      refine ⟨fun h i _ ↦ by split_ifs with his; exacts [h i his, Set.mem_univ _],
        fun h i his ↦ by simpa [his] using h i (Nat.lt_succ_of_le (Finset.le_sup (f := id) his))⟩
    rw [hpre, coupledZ_prefix_cylinder hp0 hp1 hhSucc E N, ← Finset.prod_subset fun i his ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) his))]
    · refine Finset.prod_congr rfl fun i his ↦ ?_
      rw [Measure.map_apply (hZ_meas (i + 1)) (ht i)]; simp [E, his]
    · intro i _ hnot; simp [E, hnot]
  refine ⟨fun n _ ↦ hZ_meas n, fun n _ ↦ hB_meas n,
    fun n hn u ↦ coupledZ_eq_one_or_neg_one p h₀ hSucc hn u, hZ_indep, fun n hn ↦ ?_,
    fun _ ↦ rfl, fun n hn u ↦ ?_⟩
  · rw [measureReal_def, coupledZ_prob_eq_one hp0 hp1 hhSucc hn, ENNReal.toReal_ofReal hp0]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact coupledB_succ p h₀ hSucc m u

private lemma coupledY_eq_one_or_neg_one (h₀ : ℝ) (hSucc : ℕ → (ℕ → ℝ) → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (u : ℕ → ℝ) :
    coupledY h₀ hSucc n u = 1 ∨ coupledY h₀ hSucc n u = -1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero => rw [Nat.zero_add, coupledY_one]; split_ifs <;> simp
  | succ k => rw [Nat.add_assoc, coupledY_succ]; split_ifs <;> simp

private lemma coupledB_coupledS_invariant {p h₀ : ℝ} {hSucc : ℕ → (ℕ → ℝ) → ℝ}
    (hSucc_ge : ∀ n u, p ≤ hSucc n u) (hSucc_le : ∀ n u, hSucc n u ≤ 1 - p) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ u : ℕ → ℝ,
      ∃ (b : ℕ) (s : ℤ),
        coupledB p h₀ hSucc n u = (b : ℝ) ∧
        coupledS h₀ hSucc n u = (s : ℝ) ∧
        (b : ℤ) ≤ |s| ∧
        (b : ℤ) % 2 = |s| % 2
  | 0, hn, _ => absurd hn (by omega)
  | 1, _, u => by
    rw [coupledB_one, coupledS_one]
    rcases coupledY_eq_one_or_neg_one h₀ hSucc le_rfl u with hy | hy
    · exact ⟨1, 1, by simp, by simp [hy], by norm_num, by norm_num⟩
    · exact ⟨1, -1, by simp, by simp [hy], by norm_num, by norm_num⟩
  | n + 2, _, u => by
    obtain ⟨b, s, hb, hs, hbs, hpar⟩ := coupledB_coupledS_invariant hSucc_ge hSucc_le
      (n := n + 1) (by omega) u
    have hZ_branch :
        ∃ z y : ℤ, (z = 1 ∨ z = -1) ∧ (y = 1 ∨ y = -1) ∧
          coupledZ p h₀ hSucc (n + 2) u = (z : ℝ) ∧
          coupledY h₀ hSucc (n + 2) u = (y : ℝ) ∧
          ((0 ≤ s ∧ z ≤ y) ∨ (s < 0 ∧ z ≤ -y)) := by
      have hge := hSucc_ge n u; have hle := hSucc_le n u
      by_cases hs0 : 0 ≤ s
      · have hsR : 0 ≤ coupledS h₀ hSucc (n + 1) u := by rw [hs]; exact_mod_cast hs0
        rw [coupledZ_succ, ite_eq_left hsR, coupledY_succ]
        by_cases hu_p : u (n + 2) ≤ p
        · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simp [hu_p], by simp [hu_p.trans hge],
            Or.inl ⟨hs0, le_rfl⟩⟩
        · by_cases hu_h : u (n + 2) ≤ hSucc n u
          · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by simp [hu_p], by simp [hu_h],
              Or.inl ⟨hs0, by norm_num⟩⟩
          · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by simp [hu_p], by simp [hu_h],
              Or.inl ⟨hs0, le_rfl⟩⟩
      · have hs_lt : s < 0 := lt_of_not_ge hs0
        have hsR : ¬ 0 ≤ coupledS h₀ hSucc (n + 1) u := by
          rw [hs]; exact not_le_of_gt (by exact_mod_cast hs_lt)
        rw [coupledZ_succ, ite_eq_right hsR, coupledY_succ]
        by_cases hu_p : 1 - p < u (n + 2)
        · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by simp [hu_p],
            by simp [not_le_of_gt (hle.trans_lt hu_p)], Or.inr ⟨hs_lt, le_rfl⟩⟩
        · by_cases hu_h : u (n + 2) ≤ hSucc n u
          · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by simp [hu_p], by simp [hu_h],
              Or.inr ⟨hs_lt, le_rfl⟩⟩
          · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by simp [hu_p], by simp [hu_h],
              Or.inr ⟨hs_lt, by norm_num⟩⟩
    obtain ⟨z, y, hz_pm, hy_pm, hz_eq, hy_eq, hord⟩ := hZ_branch
    refine ⟨((b : ℤ) + z).natAbs, s + y, ?_, ?_, ?_, ?_⟩
    · rw [coupledB_succ, hb, hz_eq]
      rw [← Int.cast_natCast ((b : ℤ) + z).natAbs, Int.natCast_natAbs, Int.cast_abs,
        Int.cast_add, Int.cast_natCast]
    · rw [coupledS_succ, hs, hy_eq]; push_cast; rfl
    · rw [Int.natCast_natAbs]
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · simp only [Nat.cast_zero, zero_add]
        have hz1 : |z| = 1 := by rcases hz_pm with rfl | rfl <;> norm_num
        rw [hz1]
        rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
        · rw [abs_of_neg hs_neg] at hpar
          rcases hy_pm with rfl | rfl <;>
            [rw [abs_of_nonpos (by omega)]; rw [abs_of_nonpos (by omega)]] <;> omega
        · rcases hy_pm with rfl | rfl <;> norm_num
        · rw [abs_of_pos hs_pos] at hpar
          rcases hy_pm with rfl | rfl <;>
            [rw [abs_of_nonneg (by omega)]; rw [abs_of_nonneg (by omega)]] <;> omega
      · rw [abs_of_nonneg (by rcases hz_pm with rfl | rfl <;> omega)]
        rcases hord with ⟨hs0, hzy⟩ | ⟨hs0, hzy⟩
        · rw [abs_of_nonneg hs0] at hbs
          rw [abs_of_nonneg (by rcases hy_pm with rfl | rfl <;> omega)]
          omega
        · rw [abs_of_neg hs0] at hbs
          rw [abs_of_nonpos (by rcases hy_pm with rfl | rfl <;> omega)]
          omega
    · rw [Int.natCast_natAbs]
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · simp only [Nat.cast_zero, zero_add]
        have hz1 : |z| = 1 := by rcases hz_pm with rfl | rfl <;> norm_num
        rw [hz1]
        rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
        · rw [abs_of_neg hs_neg] at hpar
          rcases hy_pm with rfl | rfl <;>
            [rw [abs_of_nonpos (by omega)]; rw [abs_of_nonpos (by omega)]] <;> omega
        · rcases hy_pm with rfl | rfl <;> norm_num
        · rw [abs_of_pos hs_pos] at hpar
          rcases hy_pm with rfl | rfl <;>
            [rw [abs_of_nonneg (by omega)]; rw [abs_of_nonneg (by omega)]] <;> omega
      · rw [abs_of_nonneg (by rcases hz_pm with rfl | rfl <;> omega)]
        rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
        · rw [abs_of_neg hs_neg] at hbs hpar
          rcases hy_pm with rfl | rfl <;>
            [rw [abs_of_nonpos (by omega)]; rw [abs_of_nonpos (by omega)]] <;> omega
        · exfalso; rw [abs_zero] at hbs; omega
        · rw [abs_of_pos hs_pos] at hbs hpar
          rcases hy_pm with rfl | rfl <;>
            [rw [abs_of_nonneg (by omega)]; rw [abs_of_nonneg (by omega)]] <;> omega

/-- Everywhere domination `coupledB p h₀ hSucc n u ≤ |coupledS h₀ hSucc n u|` for all `n ≥ 1`
whenever `p ≤ hSucc n u ≤ 1 - p` everywhere. -/
theorem coupledB_le_abs_coupledS {p h₀ : ℝ} {hSucc : ℕ → (ℕ → ℝ) → ℝ}
    (hSucc_ge : ∀ n u, p ≤ hSucc n u) (hSucc_le : ∀ n u, hSucc n u ≤ 1 - p)
    {n : ℕ} (hn : 1 ≤ n) (u : ℕ → ℝ) :
    coupledB p h₀ hSucc n u ≤ |coupledS h₀ hSucc n u| := by
  obtain ⟨b, s, hb, hs, hbs, _⟩ := coupledB_coupledS_invariant hSucc_ge hSucc_le hn u
  rw [hb, hs]; exact_mod_cast hbs

private lemma measurable_seqBinaryProcess_block' (f₁ : ℝ)
    (fSucc : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ) (hfSucc : ∀ n, Measurable (fSucc n)) :
    ∀ n : ℕ, Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic n)]
      (seqBinaryProcess f₁ fSucc n)
  | 0 => by
    rw [show seqBinaryProcess f₁ fSucc 0 = fun _ ↦ 0 from funext (seqBinaryProcess_zero f₁ fSucc)]
    exact measurable_const
  | 1 => by
    rw [show seqBinaryProcess f₁ fSucc 1 = fun u ↦ if u 1 ≤ f₁ then 1 else -1 from
      funext (seqBinaryProcess_one f₁ fSucc)]
    exact measurable_ite_le_block le_rfl measurable_const
  | n + 2 => by
    rw [show seqBinaryProcess f₁ fSucc (n + 2) = fun u ↦
      if u (n + 2) ≤ fSucc n (fun i : Fin (n + 1) ↦ seqBinaryProcess f₁ fSucc (i.1 + 1) u) then
        1
      else -1 from funext (seqBinaryProcess_succ f₁ fSucc n)]
    let m := blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 2))
    have hvec : Measurable[m] (fun (u : ℕ → ℝ) (i : Fin (n + 1)) ↦
        seqBinaryProcess f₁ fSucc (i.1 + 1) u) :=
      @measurable_pi_iff _ _ _ m _ (fun (u : ℕ → ℝ) (i : Fin (n + 1)) ↦
        seqBinaryProcess f₁ fSucc (i.1 + 1) u) |>.mpr fun i ↦
        (measurable_seqBinaryProcess_block' f₁ fSucc hfSucc (i.1 + 1)).mono
          (blockSigma_mono (Set.Iic_subset_Iic.mpr (Nat.add_lt_add_right i.isLt 1).le)) le_rfl
    exact measurable_ite_le_block le_rfl ((hfSucc n).comp hvec)

private lemma isBinaryConditionalProcess_clamp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {f₁ : ℝ}
    {fSucc : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ}
    (hY : IsBinaryConditionalProcess P Y f₁ fSucc) {a b : ℝ}
    (h_sub : ∀ (n : ℕ) (y : Fin (n + 1) → ℝ), (∀ i, y i = 1 ∨ y i = -1) →
      P.real {ω | ∀ i : Fin (n + 1), Y (i.1 + 1) ω = y i} ≠ 0 → fSucc n y ∈ Set.Icc a b) :
    IsBinaryConditionalProcess P Y f₁ (fun n y ↦ max a (min b (fSucc n y))) := by
  let g : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ := fun n y ↦ max a (min b (fSucc n y))
  refine isBinaryConditionalProcess_of_cylinder hY.1 hY.2.1 hY.2.2.1
    (fun n ↦ measurable_const.max (measurable_const.min (hY.2.2.2.1 n))) fun n y hy ↦ ?_
  let C : Set Ω := {ω | ∀ i : Fin (n + 1), Y (i.1 + 1) ω = y i}
  by_cases hC : P.real C = 0
  · have h0 : P.real (C ∩ {ω | Y (n + 2) ω = 1}) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_left).trans_eq hC) measureReal_nonneg
    rw [h0, hC, mul_zero]
  · have hmem := h_sub n y hy hC
    have hgeq : g n y = fSucc n y := by
      rw [show g n y = max a (min b (fSucc n y)) from rfl, min_eq_right hmem.2,
        max_eq_right hmem.1]
    change P.real (C ∩ {ω | Y (n + 2) ω = 1}) = g n y * P.real C
    rw [hgeq]
    exact hY.cylinder_succ_real_eq n y

private lemma isBinaryConditionalProcess_clamp01 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {f₁ : ℝ}
    {fSucc : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ}
    (hY : IsBinaryConditionalProcess P Y f₁ fSucc) :
    IsBinaryConditionalProcess P Y f₁ (fun n y ↦ max 0 (min 1 (fSucc n y))) := by
  refine isBinaryConditionalProcess_clamp hY fun n y _ hC ↦ ?_
  have hpos : 0 < P.real {ω | ∀ i : Fin (n + 1), Y (i.1 + 1) ω = y i} :=
    lt_of_le_of_ne measureReal_nonneg (Ne.symm hC)
  have hf0 : 0 ≤ fSucc n y := nonneg_of_mul_nonneg_left
    (by rw [← hY.cylinder_succ_real_eq n y]; exact measureReal_nonneg) hpos
  have hf1 : fSucc n y ≤ 1 := by
    have h := nonneg_of_mul_nonneg_left
      (by rw [← hY.cylinder_succ_neg_one_real_eq n y]; exact measureReal_nonneg) hpos
    linarith
  exact ⟨hf0, hf1⟩

private lemma prefixMax_comp_eq {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (fun ω ↦ runningMax
        (fun k _ ↦ if h : 1 ≤ k ∧ k ≤ n then X ((⟨k - 1, by omega⟩ : Fin n).1 + 1) ω else 0)
        n ()) =
      runningMax X n := by
  ext ω
  refine runningMax_congr fun k hk ↦ ?_
  have hk_le : k ≤ n := by simpa [max_eq_right hn] using (Finset.mem_Icc.mp hk).2
  have hk_mem : 1 ≤ k ∧ k ≤ n := ⟨(Finset.mem_Icc.mp hk).1, hk_le⟩
  simp [hk_mem]

private lemma eqInLaw_runningMax_of_prefixLaw_eq {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {X₁ : ℕ → Ω₁ → ℝ} {X₂ : ℕ → Ω₂ → ℝ}
    (hX₁ : ∀ n ≥ 1, Measurable (X₁ n)) (hX₂ : ∀ n ≥ 1, Measurable (X₂ n))
    {n : ℕ} (hn : 1 ≤ n)
    (hpre : P₁.map (fun ω (i : Fin n) ↦ X₁ (i.1 + 1) ω) =
      P₂.map (fun ω (i : Fin n) ↦ X₂ (i.1 + 1) ω)) :
    EqInLaw P₁ (runningMax X₁ n) P₂ (runningMax X₂ n) := by
  let g : (Fin n → ℝ) → ℝ := fun v ↦
    runningMax (fun k _ ↦ if h : 1 ≤ k ∧ k ≤ n then v ⟨k - 1, by omega⟩ else 0) n ()
  have hg_meas : Measurable g := by
    change Measurable (runningMax
      (fun k (v : Fin n → ℝ) ↦ if h : 1 ≤ k ∧ k ≤ n then v ⟨k - 1, by omega⟩ else 0) n)
    refine measurable_runningMax n fun k hk ↦ ?_
    have hk_le : k ≤ n := by simpa [max_eq_right hn] using (Finset.mem_Icc.mp hk).2
    have hk_mem : 1 ≤ k ∧ k ≤ n := ⟨(Finset.mem_Icc.mp hk).1, hk_le⟩
    rw [show (fun v : Fin n → ℝ ↦ if h : 1 ≤ k ∧ k ≤ n then v ⟨k - 1, by omega⟩ else 0) =
      fun v ↦ v ⟨k - 1, by omega⟩ from by ext v; simp [hk_mem]]
    exact measurable_pi_apply (⟨k - 1, by omega⟩ : Fin n)
  have hmap : P₁.map (fun ω ↦ g (fun i : Fin n ↦ X₁ (i.1 + 1) ω)) =
      P₂.map (fun ω ↦ g (fun i : Fin n ↦ X₂ (i.1 + 1) ω)) := by
    change P₁.map (g ∘ fun ω (i : Fin n) ↦ X₁ (i.1 + 1) ω) =
      P₂.map (g ∘ fun ω (i : Fin n) ↦ X₂ (i.1 + 1) ω)
    rw [← Measure.map_map hg_meas (measurable_pi_iff.mpr fun i ↦ hX₁ _ (by omega)),
      ← Measure.map_map hg_meas (measurable_pi_iff.mpr fun i ↦ hX₂ _ (by omega)), hpre]
  rw [prefixMax_comp_eq X₁ hn, prefixMax_comp_eq X₂ hn] at hmap
  exact EqInLaw.of_map_eq
    (measurable_runningMax n fun k hk ↦ hX₁ k (Finset.mem_Icc.mp hk).1)
    (measurable_runningMax n fun k hk ↦ hX₂ k (Finset.mem_Icc.mp hk).1) hmap

private lemma seqBinaryProcess_eq_coupledY_of_clamp {f₁ : ℝ}
    {fSucc : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ} (p : ℝ) :
    ∀ k u,
      coupledY f₁ (fun n u ↦
        max p (min (1 - p) (fSucc n (fun i : Fin (n + 1) ↦
          seqBinaryProcess f₁ (fun m y ↦ max p (min (1 - p) (fSucc m y))) (i.1 + 1) u)))) k u =
      seqBinaryProcess f₁ (fun m y ↦ max p (min (1 - p) (fSucc m y))) k u
  | 0, u => by simp
  | 1, u => by simp [seqBinaryProcess_one]
  | n + 2, u => by rw [coupledY_succ, seqBinaryProcess_succ]

/-- Running-maximum stochastic comparison (Lemma 3.1): if all conditional success probabilities of
a binary conditional process `(Y, P)` lie in `[p, 1 - p]` with `0 < p < 1 / 2`, then the running
maxima of any reflected random walk `(B, P')` with upward step probability `p` are stochastically
dominated by the running maxima of `|S_n|`. -/
theorem stochasticLe_runningMax_of_isBinaryConditionalProcess {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω₁} {P' : Measure Ω₂}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {Y : ℕ → Ω₁ → ℝ} {f₁ : ℝ} {fSucc : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ}
    (hY : IsBinaryConditionalProcess P Y f₁ fSucc) {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2)
    (hs : ∀ s ∈ condProbSet f₁ fSucc, p ≤ s ∧ p ≤ 1 - s)
    {B Z : ℕ → Ω₂ → ℝ} (hB : IsReflectedRandomWalk p P' B Z) :
    ∀ n ≥ 1, StochasticLe P' (runningMax B n) P
      (runningMax (fun k ω ↦ |cumSum (fun j ↦ Y j ω) k|) n) := by
  have hp_le_one : p ≤ 1 := by linarith
  have hp_le_one_sub : p ≤ 1 - p := by linarith
  let fSuccC : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ := fun n y ↦ max p (min (1 - p) (fSucc n y))
  have hf₁_bnd := hs f₁ (mem_condProbSet_iff.mpr (Or.inl rfl))
  have hf₁_Icc : f₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le.trans hf₁_bnd.1, by linarith [hf₁_bnd.2]⟩
  have hfSuccC_meas : ∀ n : ℕ, Measurable (fSuccC n) := fun n ↦
    measurable_const.max (measurable_const.min (hY.2.2.2.1 n))
  have hfSuccC_Icc : ∀ (n : ℕ) (y : Fin (n + 1) → ℝ), fSuccC n y ∈ Set.Icc (0 : ℝ) 1 :=
    fun n y ↦ ⟨hp0.le.trans (le_max_left _ _), (max_le hp_le_one_sub (min_le_left _ _)).trans
      (by linarith)⟩
  have hY_clamp : IsBinaryConditionalProcess P Y f₁ fSuccC :=
    isBinaryConditionalProcess_clamp hY fun n y hy _ ↦ by
      have hmem := hs (fSucc n y) (mem_condProbSet_iff.mpr (Or.inr ⟨n, y, hy, rfl⟩))
      exact ⟨hmem.1, by linarith [hmem.2]⟩
  let tildeY := seqBinaryProcess f₁ fSuccC
  have htildeY : IsBinaryConditionalProcess uniformSeqMeasure tildeY f₁ fSuccC :=
    isBinaryConditionalProcess_seqBinaryProcess hf₁_Icc hfSuccC_meas hfSuccC_Icc
  let hSucc : ℕ → (ℕ → ℝ) → ℝ := fun n u ↦ fSuccC n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u)
  have hhSucc_meas : ∀ n : ℕ,
      Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n) := fun n ↦
    (hfSuccC_meas n).comp
      (@measurable_pi_iff _ _ _ (blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))) _ _ |>.mpr
        fun i ↦ (measurable_seqBinaryProcess_block' f₁ fSuccC hfSuccC_meas (i.1 + 1)).mono
          (blockSigma_mono (Set.Iic_subset_Iic.mpr i.isLt)) le_rfl)
  have hcB : IsReflectedRandomWalk p uniformSeqMeasure
      (coupledB p f₁ hSucc) (coupledZ p f₁ hSucc) :=
    isReflectedRandomWalk_coupled hp0.le hp_le_one hhSucc_meas
  intro n hn
  have hEqB : EqInLaw P' (runningMax B n) uniformSeqMeasure (runningMax (coupledB p f₁ hSucc) n) :=
    eqInLaw_runningMax_of_prefixLaw_eq (fun _ hn ↦ hB.measurable_B hn)
      (fun _ hn ↦ hcB.measurable_B hn) hn
      (by simpa only [prefixLaw_def, blockLaw_def] using hB.prefixLaw_eq hcB n)
  have hEqA : EqInLaw uniformSeqMeasure
      (runningMax (fun k u ↦ |cumSum (fun j ↦ tildeY j u) k|) n)
      P (runningMax (fun k ω ↦ |cumSum (fun j ↦ Y j ω) k|) n) := by
    let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun v i ↦
      |cumSum (fun j ↦ if h : 1 ≤ j ∧ j ≤ n then v ⟨j - 1, by omega⟩ else 0) (i.1 + 1)|
    have hφ : Measurable φ := measurable_pi_iff.mpr fun i ↦
      continuous_abs.measurable.comp (measurable_cumSum _ fun j hj ↦ by
        have hj_mem : 1 ≤ j ∧ j ≤ n :=
          ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans i.isLt⟩
        rw [show (fun v : Fin n → ℝ ↦ if h : 1 ≤ j ∧ j ≤ n then v ⟨j - 1, by omega⟩ else 0) =
          fun v ↦ v ⟨j - 1, by omega⟩ from by ext v; simp [hj_mem]]
        exact measurable_pi_apply (⟨j - 1, by omega⟩ : Fin n))
    have hpre := htildeY.map_prefix_comp_eq hY_clamp hφ
    have hcomp₁ : (fun u ↦ φ (fun i : Fin n ↦ tildeY (i.1 + 1) u)) =
        fun u (i : Fin n) ↦ |cumSum (fun j ↦ tildeY j u) (i.1 + 1)| := by
      ext u i; refine congrArg abs (cumSum_congr fun j hj ↦ ?_)
      have hj_mem : 1 ≤ j ∧ j ≤ n :=
        ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans i.isLt⟩
      simp [hj_mem, Nat.sub_add_cancel hj_mem.1]
    have hcomp₂ : (fun ω ↦ φ (fun i : Fin n ↦ Y (i.1 + 1) ω)) =
        fun ω (i : Fin n) ↦ |cumSum (fun j ↦ Y j ω) (i.1 + 1)| := by
      ext ω i; refine congrArg abs (cumSum_congr fun j hj ↦ ?_)
      have hj_mem : 1 ≤ j ∧ j ≤ n :=
        ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans i.isLt⟩
      simp [hj_mem, Nat.sub_add_cancel hj_mem.1]
    rw [hcomp₁, hcomp₂] at hpre
    exact eqInLaw_runningMax_of_prefixLaw_eq
      (fun k hk ↦ continuous_abs.measurable.comp
        (measurable_cumSum k fun j hj ↦ htildeY.1 j (Finset.mem_Icc.mp hj).1))
      (fun k hk ↦ continuous_abs.measurable.comp
        (measurable_cumSum k fun j hj ↦ hY.1 j (Finset.mem_Icc.mp hj).1)) hn hpre
  have hB_meas : Measurable (runningMax (coupledB p f₁ hSucc) n) :=
    measurable_runningMax n fun k hk ↦ hcB.measurable_B (Finset.mem_Icc.mp hk).1
  have hS_meas : Measurable (runningMax (fun k u ↦ |cumSum (fun j ↦ tildeY j u) k|) n) :=
    measurable_runningMax n fun k hk ↦
      continuous_abs.measurable.comp (measurable_cumSum k fun j hj ↦
        htildeY.1 j (Finset.mem_Icc.mp hj).1)
  have hpt : ∀ u : ℕ → ℝ,
      runningMax (coupledB p f₁ hSucc) n u ≤
        runningMax (fun k u ↦ |cumSum (fun j ↦ tildeY j u) k|) n u := by
    have hhSucc_ge : ∀ m u, p ≤ hSucc m u := fun _ _ ↦ le_max_left _ _
    have hhSucc_le : ∀ m u, hSucc m u ≤ 1 - p := fun _ _ ↦
      max_le hp_le_one_sub (min_le_left _ _)
    intro u; rw [runningMax_le_iff _ hn]; intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hle := coupledB_le_abs_coupledS (h₀ := f₁) hhSucc_ge hhSucc_le hk1 u
    rw [coupledS_def, cumSum_congr fun j _ ↦ seqBinaryProcess_eq_coupledY_of_clamp p j u] at hle
    exact hle.trans (le_runningMax (fun k u ↦ |cumSum (fun j ↦ tildeY j u) k|) hk1
      (Finset.mem_Icc.mp hk).2 u)
  exact hEqB.trans_stochasticLe
    ((stochasticLe_of_ae_le hB_meas hS_meas (Eventually.of_forall hpt)).trans_eqInLaw hEqA)

private lemma cumSum_eq_sum_range (y : ℕ → ℝ) :
    ∀ n : ℕ, cumSum y n = ∑ i ∈ Finset.range n, y (i + 1)
  | 0 => by simp [cumSum_zero]
  | n + 1 => by rw [cumSum_succ, cumSum_eq_sum_range y n, Finset.sum_range_succ]

private lemma mem_Icc_clamp01_iff {p r : ℝ} (hp0 : 0 < p) :
    (p ≤ max 0 (min 1 r) ∧ max 0 (min 1 r) ≤ 1 - p) ↔ (p ≤ r ∧ r ≤ 1 - p) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hmin_pos : 0 < min 1 r := by
      rcases lt_max_iff.mp (hp0.trans_le h1) with h0 | hmin
      · exact absurd h0 (lt_irrefl 0)
      · exact hmin
    rw [max_eq_right hmin_pos.le] at h1 h2
    have hr_lt : r < 1 := by
      by_contra hge; push Not at hge; rw [min_eq_left hge] at h2; linarith
    rw [min_eq_right hr_lt.le] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [min_eq_right (h2.trans (by linarith)), max_eq_right (hp0.le.trans h1)]
    exact ⟨h1, h2⟩

private lemma measurableSet_tail_condProb_and_bdd (N : ℕ) (p : ℝ)
    (g : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ) (hg : ∀ n : ℕ, Measurable (g n)) :
    MeasurableSet
      ({x : ℕ → ℝ | ∀ n ≥ N, p ≤ g n (fun i : Fin (n + 1) ↦ x i.1) ∧
          g n (fun i : Fin (n + 1) ↦ x i.1) ≤ 1 - p} ∩
        {x : ℕ → ℝ | ∃ M : ℝ, ∀ n ≥ 1, |∑ i ∈ Finset.range n, x i| ≤ M}) := by
  have h1 : MeasurableSet {x : ℕ → ℝ | ∀ n ≥ N,
      p ≤ g n (fun i : Fin (n + 1) ↦ x i.1) ∧ g n (fun i : Fin (n + 1) ↦ x i.1) ≤ 1 - p} := by
    rw [show {x : ℕ → ℝ | ∀ n ≥ N, p ≤ g n (fun i : Fin (n + 1) ↦ x i.1) ∧
        g n (fun i : Fin (n + 1) ↦ x i.1) ≤ 1 - p} =
      ⋂ n ≥ N, (fun x : ℕ → ℝ ↦ g n (fun i : Fin (n + 1) ↦ x i.1)) ⁻¹' Set.Icc p (1 - p) from by
        ext x; simp]
    exact MeasurableSet.biInter (Set.to_countable _) fun n _ ↦
      ((hg n).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)) measurableSet_Icc
  have h2 : MeasurableSet {x : ℕ → ℝ | ∃ M : ℝ, ∀ n ≥ 1, |∑ i ∈ Finset.range n, x i| ≤ M} := by
    rw [show {x : ℕ → ℝ | ∃ M : ℝ, ∀ n ≥ 1, |∑ i ∈ Finset.range n, x i| ≤ M} =
      ⋃ m : ℕ, ⋂ n ≥ 1, {x : ℕ → ℝ | |∑ i ∈ Finset.range n, x i| ≤ (m : ℝ)} from by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
        exact ⟨fun ⟨M, hM⟩ ↦ let ⟨m, hm⟩ := exists_nat_ge M; ⟨m, fun n hn ↦ (hM n hn).trans hm⟩,
          fun ⟨m, hm⟩ ↦ ⟨m, hm⟩⟩]
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ ?_
    exact (continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)) measurableSet_Iic
  exact h1.inter h2

/-- Tail-clamping non-boundedness theorem: for any binary conditional process `(Y, P)` and any
threshold `N : ℕ` and `0 < p < 1 / 2`, the event that `fSucc n (Y 1, ..., Y (n + 1)) ∈ [p, 1 - p]`
for all `n ≥ N` while the cumulative sums `(cumSum Y n)` remain bounded has probability `0`. -/
theorem prob_bounded_and_tail_condProb_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {f₁ : ℝ}
    {fSucc : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ}
    (hY : IsBinaryConditionalProcess P Y f₁ fSucc) (N : ℕ) {p : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    P ({ω | ∀ n ≥ N,
          p ≤ fSucc n (fun i : Fin (n + 1) ↦ Y (i.1 + 1) ω) ∧
            fSucc n (fun i : Fin (n + 1) ↦ Y (i.1 + 1) ω) ≤ 1 - p} ∩
        {ω | ∃ M : ℝ, ∀ n ≥ 1, |cumSum (fun k ↦ Y k ω) n| ≤ M}) = 0 := by
  let fSucc01 : ∀ n : ℕ, (Fin (n + 1) → ℝ) → ℝ := fun n y ↦ max 0 (min 1 (fSucc n y))
  have hfSucc01_meas : ∀ n : ℕ, Measurable (fSucc01 n) := fun n ↦
    measurable_const.max (measurable_const.min (hY.2.2.2.1 n))
  have hf₁_Icc : f₁ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hY.2.2.1]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hY01 : IsBinaryConditionalProcess P Y f₁ fSucc01 := isBinaryConditionalProcess_clamp01 hY
  let tildeY := seqBinaryProcess f₁ fSucc01
  have htildeY : IsBinaryConditionalProcess uniformSeqMeasure tildeY f₁ fSucc01 :=
    isBinaryConditionalProcess_seqBinaryProcess hf₁_Icc hfSucc01_meas
      fun n y ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let hSucc : ℕ → (ℕ → ℝ) → ℝ := fun n u ↦
    if n < N then 1 / 2
    else if p ≤ fSucc01 n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u) ∧
        fSucc01 n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u) ≤ 1 - p then
      fSucc01 n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u)
    else 1 / 2
  have hhSucc_meas : ∀ n : ℕ,
      Measurable[blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))] (hSucc n) := by
    intro n
    let m := blockSigma (fun k (u : ℕ → ℝ) ↦ u k) (Set.Iic (n + 1))
    have hf_m : Measurable[m] (fun u ↦ fSucc01 n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u)) :=
      (hfSucc01_meas n).comp (@measurable_pi_iff _ _ _ m _ _ |>.mpr fun i ↦
        (measurable_seqBinaryProcess_block' f₁ fSucc01 hfSucc01_meas (i.1 + 1)).mono
          (blockSigma_mono (Set.Iic_subset_Iic.mpr i.isLt)) le_rfl)
    by_cases hn : n < N
    · rw [show hSucc n = fun _ ↦ 1 / 2 from funext fun u ↦ by simp [hSucc, hn]]
      exact measurable_const
    · rw [show hSucc n = fun u ↦
          if p ≤ fSucc01 n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u) ∧
              fSucc01 n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u) ≤ 1 - p then
            fSucc01 n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u)
          else 1 / 2 from funext fun u ↦ by simp [hSucc, hn]]
      exact Measurable.ite (((measurable_const.prodMk hf_m) measurableSet_le').inter
        ((hf_m.prodMk measurable_const) measurableSet_le')) hf_m measurable_const
  have hhSucc_ge : ∀ n u, p ≤ hSucc n u := fun n u ↦ by
    dsimp only [hSucc]; split_ifs with hn hcond <;> [linarith; exact hcond.1; linarith]
  have hhSucc_le : ∀ n u, hSucc n u ≤ 1 - p := fun n u ↦ by
    dsimp only [hSucc]; split_ifs with hn hcond <;> [linarith; exact hcond.2; linarith]
  have hcB : IsReflectedRandomWalk p uniformSeqMeasure
      (coupledB p (1 / 2) hSucc) (coupledZ p (1 / 2) hSucc) :=
    isReflectedRandomWalk_coupled hp0.le (by linarith) hhSucc_meas
  let tildeE : Set (ℕ → ℝ) := {u | ∀ n ≥ N,
    p ≤ fSucc01 n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u) ∧
      fSucc01 n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u) ≤ 1 - p}
  let tildeBdd : Set (ℕ → ℝ) := {u | ∃ M : ℝ, ∀ n ≥ 1, |cumSum (fun k ↦ tildeY k u) n| ≤ M}
  have htilde_null : uniformSeqMeasure (tildeE ∩ tildeBdd) = 0 := by
    refine measure_mono_null (t := {u | ∃ M : ℝ, ∀ n ≥ 1, |coupledB p (1 / 2) hSucc n u| ≤ M})
      ?_ (hcB.prob_bounded_eq_zero hp0 hp12)
    rintro u ⟨huE, M, huM⟩
    have hY_tail : ∀ k ≥ N + 2, coupledY (1 / 2) hSucc k u = tildeY k u := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      let n : ℕ := m + N
      have hnN : N ≤ n := Nat.le_add_left N m
      have hh_eq : hSucc n u = fSucc01 n (fun i : Fin (n + 1) ↦ tildeY (i.1 + 1) u) := by
        dsimp only [hSucc]; rw [ite_eq_right (not_lt_of_ge hnN), ite_eq_left (huE n hnN)]
      rw [show m + (N + 2) = n + 2 by omega, coupledY_succ, hh_eq]
      exact (seqBinaryProcess_succ f₁ fSucc01 n u).symm
    have hS_diff : ∀ k : ℕ,
        |coupledS (1 / 2) hSucc k u - cumSum (fun j ↦ tildeY j u) k| ≤ 2 * ((N : ℝ) + 1) := by
      intro k
      rw [coupledS_def, cumSum_def, cumSum_def, ← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.Icc 1 k, (coupledY (1 / 2) hSucc j u - tildeY j u)|
          ≤ ∑ j ∈ Finset.Icc 1 k, |coupledY (1 / 2) hSucc j u - tildeY j u| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 (N + 1), |coupledY (1 / 2) hSucc j u - tildeY j u| := by
            by_cases hk : k ≤ N + 1
            · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hk)
                fun _ _ _ ↦ abs_nonneg _
            · rw [Finset.sum_subset_zero_on_sdiff
                (Finset.Icc_subset_Icc_right (lt_of_not_ge hk).le)]
              · intro j hj
                simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hj
                rw [hY_tail j (by omega), sub_self, abs_zero]
              · intro _ _; rfl
        _ ≤ ∑ _j ∈ Finset.Icc 1 (N + 1), (2 : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hc_abs : |coupledY (1 / 2) hSucc j u| = 1 := by
              rcases coupledY_eq_one_or_neg_one (1 / 2) hSucc hj1 u with h | h <;>
                [rw [h]; rw [h]] <;> norm_num
            have ht_abs : |tildeY j u| = 1 := by
              rcases htildeY.2.1 j hj1 u with h | h <;> [rw [h]; rw [h]] <;> norm_num
            linarith [abs_sub (coupledY (1 / 2) hSucc j u) (tildeY j u)]
        _ = 2 * ((N : ℝ) + 1) := by
            simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            push_cast; ring
    refine ⟨M + 2 * ((N : ℝ) + 1), fun n hn ↦ ?_⟩
    rw [abs_of_nonneg (hcB.nonneg hn u)]
    have htri := abs_add_le (cumSum (fun j ↦ tildeY j u) n)
      (coupledS (1 / 2) hSucc n u - cumSum (fun j ↦ tildeY j u) n)
    simp only [add_sub_cancel] at htri
    exact (coupledB_le_abs_coupledS (h₀ := 1 / 2) hhSucc_ge hhSucc_le hn u).trans
      (htri.trans (add_le_add (huM n hn) (hS_diff n)))
  let A_path : Set (ℕ → ℝ) :=
    {x | ∀ n ≥ N, p ≤ fSucc01 n (fun i : Fin (n + 1) ↦ x i.1) ∧
        fSucc01 n (fun i : Fin (n + 1) ↦ x i.1) ≤ 1 - p} ∩
      {x | ∃ M : ℝ, ∀ n ≥ 1, |∑ i ∈ Finset.range n, x i| ≤ M}
  have hA_meas : MeasurableSet A_path :=
    measurableSet_tail_condProb_and_bdd N p fSucc01 hfSucc01_meas
  let φ : Ω → ℕ → ℝ := fun ω k ↦ Y (k + 1) ω
  let ψ : (ℕ → ℝ) → ℕ → ℝ := fun u k ↦ tildeY (k + 1) u
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun k ↦ hY.1 (k + 1) (by omega)
  have hψ_meas : Measurable ψ := measurable_pi_iff.mpr fun k ↦ htildeY.1 (k + 1) (by omega)
  have hpre_φ : φ ⁻¹' A_path =
      {ω | ∀ n ≥ N,
          p ≤ fSucc n (fun i : Fin (n + 1) ↦ Y (i.1 + 1) ω) ∧
            fSucc n (fun i : Fin (n + 1) ↦ Y (i.1 + 1) ω) ≤ 1 - p} ∩
        {ω | ∃ M : ℝ, ∀ n ≥ 1, |cumSum (fun k ↦ Y k ω) n| ≤ M} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, A_path, φ,
      ← cumSum_eq_sum_range (fun k ↦ Y k ω)]
    exact and_congr_left' (forall₂_congr fun n _ ↦ mem_Icc_clamp01_iff hp0)
  have hpre_ψ : ψ ⁻¹' A_path = tildeE ∩ tildeBdd := by
    ext u
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, A_path, ψ,
      tildeE, tildeBdd, ← cumSum_eq_sum_range (fun k ↦ tildeY k u)]
  rw [← hpre_φ, ← Measure.map_apply hφ_meas hA_meas, hY01.pathLaw_eq htildeY,
    Measure.map_apply hψ_meas hA_meas, hpre_ψ, htilde_null]

end SignFlippedCoupling

end Papers.arxiv_2407_11725
