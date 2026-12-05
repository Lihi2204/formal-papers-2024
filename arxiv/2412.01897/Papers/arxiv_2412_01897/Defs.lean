module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Gallego, "Hilbert space separability
   and the Einstein-Podolsky-Rosen state", arXiv:2412.01897 (v1),
   https://arxiv.org/abs/2412.01897. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.HilbertTensorProduct
public import PaperLib.Analysis.InnerProductSpace.OperatorMeasure
public import PaperLib.Analysis.InnerProductSpace.WeylRepresentation
public import PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive

/-!
# Definitions for Hilbert Space Separability and the Einstein-Podolsky-Rosen State

This module defines the quantum prepare-and-measure strategies, singleton and metric-ball Born
guessing probabilities, trace-class mixed-state guessing probabilities, and bipartite tensor-product
Einstein-Podolsky-Rosen (EPR) states studied in `arXiv:2412.01897v1`, using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_01897.PrepareAndMeasureStrategy`: a prepare-and-measure strategy on a
  measurable input/outcome space `X` acting on a complex Hilbert space `H`, consisting of unit
  preparations `prep : X → H` (`‖prep x‖ = 1`) and a positive operator-valued measure
  `povm : InnerProductSpace.PositiveOperatorMeasure X H`.
* `Papers.arxiv_2412_01897.PrepareAndMeasureStrategy.outcomeProb`: the conditional Born
  probability `Pr(y ∈ S | ψ_x) = Re ⟪ψ_x, E(S) ψ_x⟫_ℂ`.
* `Papers.arxiv_2412_01897.PrepareAndMeasureStrategy.guessingProb`: the exact singleton guessing
  probability `g(x) = Pr(y = x | ψ_x)` when singletons in `X` are measurable.
* `Papers.arxiv_2412_01897.PrepareAndMeasureStrategy.ballGuessingProb`: the `ε`-ball guessing
  probability `g_ε(x) = Pr(y ∈ B_ε(x) | ψ_x)` on a metric space `X` with measurable open balls.
* `Papers.arxiv_2412_01897.mixedGuessingProb`,
  `Papers.arxiv_2412_01897.mixedGuessingProb_traceClassRankOne`: the mixed-state singleton
  guessing probability `g(x) = Re Tr(E({x}) ρ_x)` on `TauCeti.TraceClassEnd H` (interoperating with
  `TauCeti.IsDensityState`) and its agreement with `guessingProb` on rank-one pure states.
* `Papers.arxiv_2412_01897.IsEPRStateAt`, `Papers.arxiv_2412_01897.IsEPRState`: nonzero
  bipartite vectors `ψ ∈ HilbertTensorProduct ℂ H_A H_B` satisfying the Weyl canonical commutation
  relation eigenvalue equations `(W_A(a, 0) ⊗ W_B(a, 0)) ψ = e^{i a x} ψ` and
  `(W_A(0, b) ⊗ W_B(0, -b)) ψ = e^{i b p} ψ` for all `a, b : ℝ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2412.01897v1`):
* Prepare-and-measure scenario, `Pr(y ∈ S | ψ_x)`, and `g(x)` (`main.tex:71-88`, Figure `fig`):
  `PrepareAndMeasureStrategy`, `PrepareAndMeasureStrategy.outcomeProb`,
  `PrepareAndMeasureStrategy.guessingProb`.
* Mixed-state guessing probability `g(x) = tr(E({x}) ρ_x)` (`main.tex:105`, Footnote 2):
  `mixedGuessingProb`, `mixedGuessingProb_traceClassRankOne` (with density states modeled by
  `TauCeti.IsDensityState`).
* Finite-accuracy metric guessing probability `g_ε(x)` (`main.tex:118`):
  `PrepareAndMeasureStrategy.ballGuessingProb`.
* Bipartite EPR state conditions `(i)` and `(ii)` (`main.tex:125-136`, labels `condii`, `condiii`):
  `IsEPRStateAt`, `IsEPRState`.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_01897

open InnerProductSpace MeasureTheory
open scoped InnerProductSpace

/-! ### Section 1 Definitions: Prepare-and-Measure Strategies and Guessing Probabilities -/

/-- A quantum prepare-and-measure strategy on a measurable space `X` over a complex Hilbert space
`H`: Alice encodes each input `x : X` into a unit state vector `prep x : H` (`‖prep x‖ = 1`), and
Bob measures the received system using a positive operator-valued measure `povm` with outcomes in
`X`. -/
@[ext]
structure PrepareAndMeasureStrategy (X : Type*) [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Alice's state preparation map `x ↦ ψ_x`. -/
  prep : X → H
  /-- Every prepared state vector `ψ_x` has unit norm. -/
  norm_prep : ∀ x : X, ‖prep x‖ = 1
  /-- Bob's positive operator-valued measurement on `(X, Σ)`. -/
  povm : PositiveOperatorMeasure X H

section PrepareAndMeasure

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace PrepareAndMeasureStrategy

/-- The conditional Born probability `Pr(y ∈ S | ψ_x) = Re ⟪ψ_x, E(S) ψ_x⟫_ℂ` that Bob's outcome
lies in a measurable set `S` when Alice prepares `ψ_x`. -/
def outcomeProb (S : PrepareAndMeasureStrategy X H) (x : X) (A : Set X) (hA : MeasurableSet A) :
    ℝ :=
  Complex.re ⟪S.prep x, S.povm.toFun A hA (S.prep x)⟫_ℂ

theorem outcomeProb_def (S : PrepareAndMeasureStrategy X H) (x : X) (A : Set X)
    (hA : MeasurableSet A) :
    S.outcomeProb x A hA = Complex.re ⟪S.prep x, S.povm.toFun A hA (S.prep x)⟫_ℂ := by
  rw [outcomeProb]

@[simp]
theorem outcomeProb_apply (S : PrepareAndMeasureStrategy X H) (x : X) (A : Set X)
    (hA : MeasurableSet A) :
    S.outcomeProb x A hA =
      ((S.povm.probMeasure (S.prep x) (S.norm_prep x) : Measure X) A).toReal := by
  rw [outcomeProb]
  exact S.povm.inner_apply_re_eq (S.prep x) (S.norm_prep x) A hA

/-- Complex-valued Born expectation identity `⟪ψ_x, E(A) ψ_x⟫_ℂ = (Pr(y ∈ A | ψ_x) : ℂ)`. -/
theorem inner_povm_prep_eq_outcomeProb (S : PrepareAndMeasureStrategy X H) (x : X) (A : Set X)
    (hA : MeasurableSet A) :
    ⟪S.prep x, S.povm.toFun A hA (S.prep x)⟫_ℂ = (S.outcomeProb x A hA : ℂ) := by
  rw [outcomeProb_apply, S.povm.inner_apply_eq (S.prep x) (S.norm_prep x) A hA]

/-- Every outcome probability lies in `[0, 1]`: lower bound `0 ≤ Pr(y ∈ A | ψ_x)`. -/
theorem outcomeProb_nonneg (S : PrepareAndMeasureStrategy X H) (x : X) (A : Set X)
    (hA : MeasurableSet A) :
    0 ≤ S.outcomeProb x A hA := by
  rw [outcomeProb]
  exact S.povm.inner_apply_re_nonneg (S.prep x) (S.norm_prep x) A hA

/-- Every outcome probability lies in `[0, 1]`: upper bound `Pr(y ∈ A | ψ_x) ≤ 1`. -/
theorem outcomeProb_le_one (S : PrepareAndMeasureStrategy X H) (x : X) (A : Set X)
    (hA : MeasurableSet A) :
    S.outcomeProb x A hA ≤ 1 := by
  rw [outcomeProb]
  exact S.povm.inner_apply_re_le_one (S.prep x) (S.norm_prep x) A hA

/-- The exact singleton guessing probability `g(x) = Pr(y = x | ψ_x) = Re ⟪ψ_x, E({x}) ψ_x⟫_ℂ`
when all singletons `{x}` in `X` are measurable. -/
def guessingProb (S : PrepareAndMeasureStrategy X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) (x : X) : ℝ :=
  S.outcomeProb x {x} (hsingleton x)

theorem guessingProb_def (S : PrepareAndMeasureStrategy X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) :
    S.guessingProb hsingleton = fun x ↦ S.outcomeProb x {x} (hsingleton x) := by
  ext x
  rw [guessingProb]

@[simp]
theorem guessingProb_apply (S : PrepareAndMeasureStrategy X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) (x : X) :
    S.guessingProb hsingleton x =
      Complex.re ⟪S.prep x, S.povm.toFun {x} (hsingleton x) (S.prep x)⟫_ℂ := by
  rw [guessingProb, outcomeProb]

/-- Complex-valued form of the singleton guessing probability:
`⟪ψ_x, E({x}) ψ_x⟫_ℂ = (g(x) : ℂ)`. -/
theorem inner_povm_singleton_eq_guessingProb (S : PrepareAndMeasureStrategy X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) (x : X) :
    ⟪S.prep x, S.povm.toFun {x} (hsingleton x) (S.prep x)⟫_ℂ =
      (S.guessingProb hsingleton x : ℂ) := by
  rw [guessingProb]
  exact S.inner_povm_prep_eq_outcomeProb x {x} (hsingleton x)

/-- Nonnegativity `0 ≤ g(x)` of the singleton guessing probability. -/
theorem guessingProb_nonneg (S : PrepareAndMeasureStrategy X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) (x : X) :
    0 ≤ S.guessingProb hsingleton x := by
  rw [guessingProb]
  exact S.outcomeProb_nonneg x {x} (hsingleton x)

/-- Upper bound `g(x) ≤ 1` on the singleton guessing probability. -/
theorem guessingProb_le_one (S : PrepareAndMeasureStrategy X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) (x : X) :
    S.guessingProb hsingleton x ≤ 1 := by
  rw [guessingProb]
  exact S.outcomeProb_le_one x {x} (hsingleton x)

/-- The finite-accuracy `ε`-ball guessing probability
`g_ε(x) = Pr(y ∈ B_ε(x) | ψ_x) = Re ⟪ψ_x, E(B_ε(x)) ψ_x⟫_ℂ` on a metric space `X` whose open
sets are measurable. -/
def ballGuessingProb {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (S : PrepareAndMeasureStrategy Y H) (ε : ℝ) (x : Y) : ℝ :=
  S.outcomeProb x (Metric.ball x ε) measurableSet_ball

theorem ballGuessingProb_def {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (S : PrepareAndMeasureStrategy Y H) (ε : ℝ) :
    S.ballGuessingProb ε = fun x ↦ S.outcomeProb x (Metric.ball x ε) measurableSet_ball := by
  ext x
  rw [ballGuessingProb]

@[simp]
theorem ballGuessingProb_apply {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (S : PrepareAndMeasureStrategy Y H) (ε : ℝ) (x : Y) :
    S.ballGuessingProb ε x =
      Complex.re ⟪S.prep x, S.povm.toFun (Metric.ball x ε) measurableSet_ball (S.prep x)⟫_ℂ := by
  rw [ballGuessingProb, outcomeProb]

/-- Complex-valued form of `g_ε(x)`:
`⟪ψ_x, E(B_ε(x)) ψ_x⟫_ℂ = (g_ε(x) : ℂ)`. -/
theorem inner_povm_ball_eq_ballGuessingProb {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (S : PrepareAndMeasureStrategy Y H) (ε : ℝ) (x : Y) :
    ⟪S.prep x, S.povm.toFun (Metric.ball x ε) measurableSet_ball (S.prep x)⟫_ℂ =
      (S.ballGuessingProb ε x : ℂ) := by
  rw [ballGuessingProb]
  exact S.inner_povm_prep_eq_outcomeProb x (Metric.ball x ε) measurableSet_ball

/-- Nonnegativity `0 ≤ g_ε(x)` of the `ε`-ball guessing probability. -/
theorem ballGuessingProb_nonneg {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (S : PrepareAndMeasureStrategy Y H) (ε : ℝ) (x : Y) :
    0 ≤ S.ballGuessingProb ε x := by
  rw [ballGuessingProb]
  exact S.outcomeProb_nonneg x (Metric.ball x ε) measurableSet_ball

/-- Upper bound `g_ε(x) ≤ 1` on the `ε`-ball guessing probability. -/
theorem ballGuessingProb_le_one {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (S : PrepareAndMeasureStrategy Y H) (ε : ℝ) (x : Y) :
    S.ballGuessingProb ε x ≤ 1 := by
  rw [ballGuessingProb]
  exact S.outcomeProb_le_one x (Metric.ball x ε) measurableSet_ball

end PrepareAndMeasureStrategy

/-! ### Trace-Class Mixed Guessing Probability -/

/-- The mixed-state singleton guessing probability `g(x) = Re Tr(E({x}) ρ_x)` for an arbitrary
family of trace-class preparations `ρ : X → TauCeti.TraceClassEnd H` and POVM `E`. -/
def mixedGuessingProb (E : PositiveOperatorMeasure X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X))
    (ρ : X → PaperLib.OperatorIdeal.TraceClassEnd H) (x : X) : ℝ :=
  Complex.re
    (TauCeti.traceClassTraceCLM ℂ H
      (PaperLib.OperatorIdeal.mulLeftCLM (E.toFun {x} (hsingleton x)) (ρ x)))

theorem mixedGuessingProb_def (E : PositiveOperatorMeasure X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X))
    (ρ : X → PaperLib.OperatorIdeal.TraceClassEnd H) :
    mixedGuessingProb E hsingleton ρ = fun x ↦
      Complex.re
        (TauCeti.traceClassTraceCLM ℂ H
          (PaperLib.OperatorIdeal.mulLeftCLM (E.toFun {x} (hsingleton x)) (ρ x))) := by
  ext x
  rw [mixedGuessingProb]

@[simp]
theorem mixedGuessingProb_apply (E : PositiveOperatorMeasure X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X))
    (ρ : X → PaperLib.OperatorIdeal.TraceClassEnd H) (x : X) :
    mixedGuessingProb E hsingleton ρ x =
      Complex.re
        (TauCeti.traceClassTraceCLM ℂ H
          (PaperLib.OperatorIdeal.mulLeftCLM (E.toFun {x} (hsingleton x)) (ρ x))) := by
  rw [mixedGuessingProb]

/-- On pure rank-one density operators `ρ_x = |ψ_x⟩⟨ψ_x|`, `mixedGuessingProb` coincides with the
pure-state `guessingProb`. -/
theorem mixedGuessingProb_traceClassRankOne (S : PrepareAndMeasureStrategy X H)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) (x : X) :
    mixedGuessingProb S.povm hsingleton
        (fun y ↦ PaperLib.OperatorIdeal.traceClassRankOne (S.prep y) (S.prep y)) x =
      S.guessingProb hsingleton x := by
  rw [mixedGuessingProb_apply, PrepareAndMeasureStrategy.guessingProb_apply]
  have hmul :
      PaperLib.OperatorIdeal.mulLeftCLM (S.povm.toFun {x} (hsingleton x))
          (PaperLib.OperatorIdeal.traceClassRankOne (S.prep x) (S.prep x)) =
        PaperLib.OperatorIdeal.traceClassRankOne
          (S.povm.toFun {x} (hsingleton x) (S.prep x)) (S.prep x) := by
    apply TauCeti.OperatorGauge.Carrier.ext
    rw [PaperLib.OperatorIdeal.toContinuousLinearMap_mulLeftCLM,
      PaperLib.OperatorIdeal.toContinuousLinearMap_traceClassRankOne,
      PaperLib.OperatorIdeal.toContinuousLinearMap_traceClassRankOne]
    ext v
    simp [InnerProductSpace.rankOne_apply]
  rw [hmul, PaperLib.OperatorIdeal.traceClassTraceCLM_traceClassRankOne]

end PrepareAndMeasure

/-! ### Section 2 Definitions: Bipartite Einstein-Podolsky-Rosen States -/

section EPRState

variable {H_A H_B : Type*}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [CompleteSpace H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [CompleteSpace H_B]

/-- A vector `ψ ∈ HilbertTensorProduct ℂ H_A H_B` is an **Einstein-Podolsky-Rosen (EPR) state**
with total-position eigenvalue `x : ℝ` and relative-momentum eigenvalue `p : ℝ` (with respect to
local Weyl CCR representations `W_A` on `H_A` and `W_B` on `H_B`) if `ψ ≠ 0` and:
1. `(W_A(a, 0) ⊗ W_B(a, 0)) ψ = e^{i a x} ψ` for all `a : ℝ`;
2. `(W_A(0, b) ⊗ W_B(0, -b)) ψ = e^{i b p} ψ` for all `b : ℝ`. -/
def IsEPRStateAt (W_A : WeylRepresentation H_A) (W_B : WeylRepresentation H_B)
    (x p : ℝ) (ψ : HilbertTensorProduct ℂ H_A H_B) : Prop :=
  ψ ≠ 0 ∧
    (∀ a : ℝ,
      HilbertTensorProduct.map (W_A (a, 0)) (W_B (a, 0)) ψ =
        Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) • ψ) ∧
    (∀ b : ℝ,
      HilbertTensorProduct.map (W_A (0, b)) (W_B (0, -b)) ψ =
        Complex.exp (Complex.I * (b : ℂ) * (p : ℂ)) • ψ)

theorem isEPRStateAt_def (W_A : WeylRepresentation H_A) (W_B : WeylRepresentation H_B)
    (x p : ℝ) (ψ : HilbertTensorProduct ℂ H_A H_B) :
    IsEPRStateAt W_A W_B x p ψ =
      (ψ ≠ 0 ∧
        (∀ a : ℝ,
          HilbertTensorProduct.map (W_A (a, 0)) (W_B (a, 0)) ψ =
            Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) • ψ) ∧
        (∀ b : ℝ,
          HilbertTensorProduct.map (W_A (0, b)) (W_B (0, -b)) ψ =
            Complex.exp (Complex.I * (b : ℂ) * (p : ℂ)) • ψ)) := by
  rw [IsEPRStateAt]

@[simp]
theorem isEPRStateAt_iff {W_A : WeylRepresentation H_A} {W_B : WeylRepresentation H_B}
    {x p : ℝ} {ψ : HilbertTensorProduct ℂ H_A H_B} :
    IsEPRStateAt W_A W_B x p ψ ↔
      ψ ≠ 0 ∧
        (∀ a : ℝ,
          HilbertTensorProduct.map (W_A (a, 0)) (W_B (a, 0)) ψ =
            Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) • ψ) ∧
        (∀ b : ℝ,
          HilbertTensorProduct.map (W_A (0, b)) (W_B (0, -b)) ψ =
            Complex.exp (Complex.I * (b : ℂ) * (p : ℂ)) • ψ) := by
  rw [IsEPRStateAt]

/-- A vector `ψ ∈ HilbertTensorProduct ℂ H_A H_B` is an **EPR state** (in the tensor-product
representation of `W_A` and `W_B`) if there exist `x, p : ℝ` such that `IsEPRStateAt W_A W_B x p ψ`
holds. -/
def IsEPRState (W_A : WeylRepresentation H_A) (W_B : WeylRepresentation H_B)
    (ψ : HilbertTensorProduct ℂ H_A H_B) : Prop :=
  ∃ x p : ℝ, IsEPRStateAt W_A W_B x p ψ

theorem isEPRState_def (W_A : WeylRepresentation H_A) (W_B : WeylRepresentation H_B)
    (ψ : HilbertTensorProduct ℂ H_A H_B) :
    IsEPRState W_A W_B ψ = ∃ x p : ℝ, IsEPRStateAt W_A W_B x p ψ := by
  rw [IsEPRState]

@[simp]
theorem isEPRState_iff {W_A : WeylRepresentation H_A} {W_B : WeylRepresentation H_B}
    {ψ : HilbertTensorProduct ℂ H_A H_B} :
    IsEPRState W_A W_B ψ ↔ ∃ x p : ℝ, IsEPRStateAt W_A W_B x p ψ := by
  rw [IsEPRState]

end EPRState

end Papers.arxiv_2412_01897
