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

public import PaperLib.Topology.BMetricSpace.Lipschitz
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2412_01897.Defs

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Order.Zorn
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Prepare-and-Measure Test of Hilbert Space Separability

This module formalizes Section 1 of `arXiv:2412.01897v1`, establishing the prepare-and-measure
operational test distinguishing separable from non-separable complex Hilbert spaces, its
trace-class mixed-state extension, its specialization to finite tensor powers, Fock spaces, and
continuum-dimensional spin-chain bases, and its finite-accuracy metric-ball analysis together with
both positive separated-set bounds and counterexamples to the unqualified non-separable metric
claim in the source text, using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_01897.countable_povm_singleton_ne_zero`,
  `Papers.arxiv_2412_01897.countable_guessingProb_ne_zero`: on any separable Hilbert space `H`,
  both `{x | E({x}) ≠ 0}` and `{x | g(x) ≠ 0}` are countable.
* `Papers.arxiv_2412_01897.l2Strategy`,
  `Papers.arxiv_2412_01897.l2Strategy_guessingProb_eq_one`,
  `Papers.arxiv_2412_01897.not_separableSpace_l2_of_not_countable`: explicit prepare-and-measure
  strategy on `lp (fun _ : X ↦ ℂ) 2` achieving `g(x) = 1` identically, and non-separability when
  `X` is uncountable.
* `Papers.arxiv_2412_01897.hilbert_separability_test`,
  `Papers.arxiv_2412_01897.hilbert_separability_test_real`: the main separability test theorem
  and its intended-domain instantiation on `X = ℝ`.
* `Papers.arxiv_2412_01897.countable_mixedGuessingProb_ne_zero`,
  `Papers.arxiv_2412_01897.not_forall_mixedGuessingProb_eq_one_of_separableSpace`,
  `Papers.arxiv_2412_01897.exists_densityOperator_mixedGuessingProb_eq_one_l2`: trace-class
  mixed-state extension of the separability test.
* `Papers.arxiv_2412_01897.countable_guessingProb_hilbertTensorPower`,
  `Papers.arxiv_2412_01897.countable_guessingProb_fockSpace`,
  `Papers.arxiv_2412_01897.continuum_basis_unit_guessing`,
  `Papers.arxiv_2412_01897.continuum_spinChain_unit_guessing_real`: finite tensor power and
  completed Fock space countability bounds versus continuum-cardinality spin-chain unit guessing.
* `Papers.arxiv_2412_01897.exists_ballGuessingProb_eq_one_of_separableSpace`: on any nonempty
  separable metric space `X`, `g_ε ≡ 1` is attained on `lp (fun _ : ℕ ↦ ℂ) 2` for every `ε > 0`.
* `Papers.arxiv_2412_01897.countable_ballGuessingProb_ne_zero_of_separated`,
  `Papers.arxiv_2412_01897.exists_uncountable_separated_of_not_separableSpace`,
  `Papers.arxiv_2412_01897.not_forall_ballGuessingProb_eq_one_of_not_separableSpace`,
  `Papers.arxiv_2412_01897.countable_ballGuessingProb_discreteMetric_of_le_one`,
  `Papers.arxiv_2412_01897.countable_ballGuessingProb_discreteReal_of_le_one`,
  `Papers.arxiv_2412_01897.not_separableSpace_lp_infty_nat`,
  `Papers.arxiv_2412_01897.not_forall_ballGuessingProb_eq_one_lp_infty_nat`: positive
  `2ε`-separated countability and Zorn non-separable witness theorems, together with the discrete
  `ℝ` and `ℓ^∞(ℕ)` examples.
* `Papers.arxiv_2412_01897.counterexample_ballGuessingProb_large_eps_discreteReal`,
  `Papers.arxiv_2412_01897.counterexample_ballGuessingProb_all_eps_prod`,
  `Papers.arxiv_2412_01897.counterexample_ballGuessingProb_all_eps_lp_infty_nat`: counterexamples
  showing that unqualified non-separability of `(X, d)` does not force `{g_ε ≠ 0}` to be
  countable either at large radius `ε = 2` on `BMetric.DiscreteMetric ℝ`, or at arbitrary `ε > 0`
  on `ℝ × BMetric.DiscreteMetric ℝ` or on Footnote 3's `lp (fun _ : ℕ ↦ ℂ) ⊤`.

## Source correspondence

Corresponds to Section 1 of `main.tex` (`arXiv:2412.01897v1`):
* Theorem 1 (`thm:test`, `main.tex:89-106`): `countable_povm_singleton_ne_zero`,
  `countable_guessingProb_ne_zero`, `l2Strategy`, `l2Strategy_guessingProb_eq_one`,
  `not_separableSpace_l2_of_not_countable`, `hilbert_separability_test`,
  `hilbert_separability_test_real`.
* Footnote 2 (`main.tex:105`): `countable_mixedGuessingProb_ne_zero`,
  `not_forall_mixedGuessingProb_eq_one_of_separableSpace`,
  `exists_densityOperator_mixedGuessingProb_eq_one_l2`.
* Finite tensor powers, Fock space, and infinite spin chains (`main.tex:109`):
  `countable_guessingProb_hilbertTensorPower`, `countable_guessingProb_fockSpace`,
  `continuum_basis_unit_guessing`, `continuum_spinChain_unit_guessing_real`.
* Finite-accuracy metric-ball robustness and Footnote 3 (`main.tex:118`):
  `exists_ballGuessingProb_eq_one_of_separableSpace`,
  `countable_ballGuessingProb_ne_zero_of_separated`,
  `exists_uncountable_separated_of_not_separableSpace`,
  `not_forall_ballGuessingProb_eq_one_of_not_separableSpace`,
  `countable_ballGuessingProb_discreteMetric_of_le_one`,
  `countable_ballGuessingProb_discreteReal_of_le_one`,
  `not_separableSpace_lp_infty_nat`, `not_forall_ballGuessingProb_eq_one_lp_infty_nat`.

## Formalization Notes

In `main.tex:118` (`arXiv:2412.01897v1`), the closing discussion states without qualification on
`ε > 0` or the local geometry of `(X, d)` that whenever a metric space `(X, d)` is not separable,
every strategy on a separable Hilbert space satisfies `g_ε = 0` except possibly on a countable
subset. While `{y ∈ Y | g_ε(y) ≠ 0}` is always countable on any `2ε`-separated subset `Y ⊆ X`
(`countable_ballGuessingProb_ne_zero_of_separated`) and every non-separable metric space admits
some `ε > 0` and an uncountable `2ε`-separated subset `Y` preventing `g_ε ≡ 1`
(`exists_uncountable_separated_of_not_separableSpace`,
`not_forall_ballGuessingProb_eq_one_of_not_separableSpace`), global countability of
`{x ∈ X | g_ε(x) ≠ 0}` on all of `X` fails whenever `X` contains an uncountable open `ε`-ball:
1. On Footnote 3's bounded discrete metric space `BMetric.DiscreteMetric ℝ`, taking `ε = 2 > 0`
   gives `B_2(x) = X` for all `x`, so a strategy on `lp (fun _ : ℕ ↦ ℂ) 2` achieves `g_2(x) = 1`
   on all uncountably many points (`counterexample_ballGuessingProb_large_eps_discreteReal`).
2. On the product metric space `ℝ × BMetric.DiscreteMetric ℝ`, which is non-separable, for every
   `ε > 0` simultaneously a strategy on `lp (fun _ : ℕ ↦ ℂ) 2` achieves `g_ε = 1` on the
   uncountable open interval slice `(-ε, ε) × {0}` (`counterexample_ballGuessingProb_all_eps_prod`).
3. Even on Footnote 3's non-separable sequence space `lp (fun _ : ℕ ↦ ℂ) ⊤`, although `g_ε ≡ 1`
   fails for every `ε > 0` (`not_forall_ballGuessingProb_eq_one_lp_infty_nat`), for every `ε > 0`
   simultaneously a point-mass strategy at `0` on `lp (fun _ : ℕ ↦ ℂ) 2` achieves `g_ε = 1` on the
   uncountable open ball `B_ε(0)` (`counterexample_ballGuessingProb_all_eps_lp_infty_nat`).
See `README.md#formalization-notes`.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_01897

open Cardinal InnerProductSpace MeasureTheory
open scoped Cardinal ENNReal Function InnerProductSpace

/-! ### Theorem 1: Separability Test for Exact Singleton Guessing -/

section ExactSeparabilityTest

/-- On a separable complex Hilbert space `H`, for any positive operator-valued measure `E` on a
measurable space `X` with measurable singletons, at most countably many points `x : X` have
`E({x}) ≠ 0`. -/
theorem countable_povm_singleton_ne_zero
    {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X))
    (E : PositiveOperatorMeasure X H) :
    {x : X | E.toFun {x} (hsingleton x) ≠ 0}.Countable :=
  E.countable_singleton_ne_zero hsingleton

/-- On a separable complex Hilbert space `H`, every prepare-and-measure strategy `S` satisfies
`g(x) = 0` outside a countable subset of `X`. -/
theorem countable_guessingProb_ne_zero
    {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X))
    (S : PrepareAndMeasureStrategy X H) :
    {x : X | S.guessingProb hsingleton x ≠ 0}.Countable := by
  refine (countable_povm_singleton_ne_zero hsingleton S.povm).mono ?_
  intro x hx hzero
  apply hx
  rw [PrepareAndMeasureStrategy.guessingProb_apply, hzero]
  simp

/-- On an uncountable measurable space `X` with measurable singletons, no prepare-and-measure
strategy on a separable Hilbert space `H` can achieve unit guessing probability `g(x) = 1` for all
`x : X`. -/
theorem not_forall_guessingProb_eq_one_of_separableSpace
    {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (huncount : ¬ Countable X) (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X))
    (S : PrepareAndMeasureStrategy X H) :
    ¬ ∀ x : X, S.guessingProb hsingleton x = 1 := by
  intro hall
  apply huncount
  rw [← Set.countable_univ_iff]
  refine (countable_guessingProb_ne_zero hsingleton S).mono fun x _ ↦ ?_
  rw [Set.mem_ofPred_eq, hall x]
  exact one_ne_zero

/-- Explicit prepare-and-measure strategy on `lp (fun _ : X ↦ ℂ) 2` in which Alice prepares the
canonical orthonormal basis vector `δ_x` (`(default : HilbertBasis X ℂ _) x`) and Bob measures the
canonical Hilbert-basis projection-valued measure. -/
def l2Strategy (X : Type*) [MeasurableSpace X] :
    PrepareAndMeasureStrategy X (lp (fun _ : X ↦ ℂ) 2) where
  prep x := (default : HilbertBasis X ℂ (lp (fun _ : X ↦ ℂ) 2)) x
  norm_prep x := (default : HilbertBasis X ℂ (lp (fun _ : X ↦ ℂ) 2)).orthonormal.norm_eq_one x
  povm := (default : HilbertBasis X ℂ (lp (fun _ : X ↦ ℂ) 2)).positiveOperatorMeasure

/-- Definitional expansion of `l2Strategy X`. -/
theorem l2Strategy_def (X : Type*) [MeasurableSpace X] :
    l2Strategy X =
      { prep := fun x ↦ (default : HilbertBasis X ℂ (lp (fun _ : X ↦ ℂ) 2)) x
        norm_prep := fun x ↦
          (default : HilbertBasis X ℂ (lp (fun _ : X ↦ ℂ) 2)).orthonormal.norm_eq_one x
        povm := (default : HilbertBasis X ℂ (lp (fun _ : X ↦ ℂ) 2)).positiveOperatorMeasure } := by
  rw [l2Strategy]

/-- Alice's state preparation in `l2Strategy X` at `x` is the `x`-th canonical basis vector. -/
@[simp]
theorem l2Strategy_prep {X : Type*} [MeasurableSpace X] (x : X) :
    (l2Strategy X).prep x = (default : HilbertBasis X ℂ (lp (fun _ : X ↦ ℂ) 2)) x := by
  rw [l2Strategy_def]

/-- Bob's positive operator-valued measure in `l2Strategy X` is the canonical basis POVM. -/
@[simp]
theorem l2Strategy_povm (X : Type*) [MeasurableSpace X] :
    (l2Strategy X).povm =
      (default : HilbertBasis X ℂ (lp (fun _ : X ↦ ℂ) 2)).positiveOperatorMeasure := by
  rw [l2Strategy_def]

/-- The canonical strategy `l2Strategy X` on `lp (fun _ : X ↦ ℂ) 2` achieves unit guessing
probability `g(x) = 1` identically for all `x : X`. -/
theorem l2Strategy_guessingProb_eq_one
    {X : Type*} [MeasurableSpace X]
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) (x : X) :
    (l2Strategy X).guessingProb hsingleton x = 1 := by
  rw [PrepareAndMeasureStrategy.guessingProb_apply, l2Strategy_prep, l2Strategy_povm,
    HilbertBasis.inner_positiveOperatorMeasure_apply_basis_of_mem _ (hsingleton x)
      (Set.mem_singleton x), Complex.one_re]

/-- When `X` is uncountable, the Hilbert space `lp (fun _ : X ↦ ℂ) 2` is not separable. -/
theorem not_separableSpace_l2_of_not_countable {X : Type*} (huncount : ¬ Countable X) :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : X ↦ ℂ) 2) :=
  lp.not_separableSpace_of_not_countable huncount

/-- Operational test of Hilbert space separability: on any uncountable measurable space `X` whose
singletons are measurable, every prepare-and-measure strategy on a separable Hilbert space `H` has
`g(x) = 0` outside a countable subset (and hence cannot achieve `g ≡ 1`), whereas the non-separable
Hilbert space `lp (fun _ : X ↦ ℂ) 2` attains `g(x) = 1` for every `x : X` via `l2Strategy X`. -/
theorem hilbert_separability_test
    {X : Type*} [MeasurableSpace X]
    (huncount : ¬ Countable X)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) :
    (∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (S : PrepareAndMeasureStrategy X H),
        {x : X | S.guessingProb hsingleton x ≠ 0}.Countable ∧
          ¬ ∀ x : X, S.guessingProb hsingleton x = 1) ∧
      (¬ TopologicalSpace.SeparableSpace (lp (fun _ : X ↦ ℂ) 2) ∧
        ∀ x : X, (l2Strategy X).guessingProb hsingleton x = 1) :=
  ⟨fun _ _ _ _ _ S ↦
    ⟨countable_guessingProb_ne_zero hsingleton S,
      not_forall_guessingProb_eq_one_of_separableSpace huncount hsingleton S⟩,
    not_separableSpace_l2_of_not_countable huncount,
    l2Strategy_guessingProb_eq_one hsingleton⟩

/-- Concrete intended-domain instantiation of the Hilbert space separability test on `X = ℝ` with
its Borel `σ`-algebra, contrasting the separable Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` with the
non-separable Hilbert space `lp (fun _ : ℝ ↦ ℂ) 2`. -/
theorem hilbert_separability_test_real :
    ¬ Countable ℝ ∧
      (∀ x : ℝ, MeasurableSet ({x} : Set ℝ)) ∧
      TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      (∀ S : PrepareAndMeasureStrategy ℝ (lp (fun _ : ℕ ↦ ℂ) 2),
        {x : ℝ | S.guessingProb (fun y ↦ measurableSet_singleton (x := y)) x ≠ 0}.Countable ∧
          ¬ ∀ x : ℝ, S.guessingProb (fun y ↦ measurableSet_singleton (x := y)) x = 1) ∧
      ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℝ ↦ ℂ) 2) ∧
      ∀ x : ℝ, (l2Strategy ℝ).guessingProb (fun y ↦ measurableSet_singleton (x := y)) x = 1 := by
  have huncount : ¬ Countable ℝ := not_countable
  have hsing : ∀ x : ℝ, MeasurableSet ({x} : Set ℝ) := fun x ↦ measurableSet_singleton (x := x)
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  refine ⟨huncount, hsing, hsep, fun S ↦ ?_, not_separableSpace_l2_of_not_countable huncount,
    l2Strategy_guessingProb_eq_one hsing⟩
  exact ⟨countable_guessingProb_ne_zero hsing S,
    not_forall_guessingProb_eq_one_of_separableSpace huncount hsing S⟩

end ExactSeparabilityTest

/-! ### Footnote 2: Trace-Class Mixed-State Extension -/

section MixedStateExtension

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Mixed-state extension of the separability test: on a separable complex Hilbert space `H`, for
any positive operator-valued measure `E` and any family of trace-class preparations
`ρ : X → PaperLib.OperatorIdeal.TraceClassEnd H`, the set
`{x : X | mixedGuessingProb E hsingleton ρ x ≠ 0}` is countable because
`{g ≠ 0} ⊆ {E({x}) ≠ 0}`. -/
theorem countable_mixedGuessingProb_ne_zero [TopologicalSpace.SeparableSpace H]
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X))
    (E : PositiveOperatorMeasure X H) (ρ : X → PaperLib.OperatorIdeal.TraceClassEnd H) :
    {x : X | mixedGuessingProb E hsingleton ρ x ≠ 0}.Countable := by
  refine (countable_povm_singleton_ne_zero hsingleton E).mono ?_
  intro x hx hzero
  apply hx
  have hmul : PaperLib.OperatorIdeal.mulLeftCLM (0 : H →L[ℂ] H) (ρ x) = 0 := by
    apply TauCeti.OperatorGauge.Carrier.ext
    simp
  rw [mixedGuessingProb_apply, hzero, hmul, map_zero, Complex.zero_re]

/-- On an uncountable measurable space `X` with measurable singletons and a separable Hilbert space
`H`, no POVM `E` and family of quantum density states
`ρ : X → PaperLib.OperatorIdeal.TraceClassEnd H` satisfying `PaperLib.OperatorIdeal.IsDensityState`
can achieve unit mixed-state guessing probability `mixedGuessingProb E hsingleton ρ x = 1` for all
`x : X`. -/
theorem not_forall_mixedGuessingProb_eq_one_of_separableSpace [TopologicalSpace.SeparableSpace H]
    (huncount : ¬ Countable X) (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X))
    (E : PositiveOperatorMeasure X H) :
    ¬ ∃ ρ : X → PaperLib.OperatorIdeal.TraceClassEnd H,
        (∀ x : X, PaperLib.OperatorIdeal.IsDensityState (ρ x)) ∧
          ∀ x : X, mixedGuessingProb E hsingleton ρ x = 1 := by
  rintro ⟨ρ, _, hall⟩
  apply huncount
  rw [← Set.countable_univ_iff]
  refine (countable_mixedGuessingProb_ne_zero hsingleton E ρ).mono fun x _ ↦ ?_
  rw [Set.mem_ofPred_eq, hall x]
  exact one_ne_zero

/-- On `lp (fun _ : X ↦ ℂ) 2`, pure rank-one density states satisfy
`PaperLib.OperatorIdeal.IsDensityState` and attain `mixedGuessingProb = 1` identically for all
`x : X`. -/
theorem exists_densityOperator_mixedGuessingProb_eq_one_l2
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) :
    ∃ (E : PositiveOperatorMeasure X (lp (fun _ : X ↦ ℂ) 2))
      (ρ : X → PaperLib.OperatorIdeal.TraceClassEnd (lp (fun _ : X ↦ ℂ) 2)),
      (∀ x : X, PaperLib.OperatorIdeal.IsDensityState (ρ x)) ∧
        ∀ x : X, mixedGuessingProb E hsingleton ρ x = 1 := by
  refine ⟨(l2Strategy X).povm,
    fun x ↦ PaperLib.OperatorIdeal.traceClassRankOne
      ((l2Strategy X).prep x) ((l2Strategy X).prep x),
    fun x ↦ PaperLib.OperatorIdeal.isDensityState_traceClassRankOne
      ((l2Strategy X).norm_prep x), fun x ↦ ?_⟩
  rw [mixedGuessingProb_traceClassRankOne (l2Strategy X) hsingleton x,
    l2Strategy_guessingProb_eq_one hsingleton x]

end MixedStateExtension

/-! ### Finite Tensor Powers, Fock Space, and Continuum Spin-Chain Bases -/

section SpinChainCardinality

universe u v w

/-- If `H` is a separable complex Hilbert space, then for every `n : ℕ` the `n`-fold Hilbert tensor
power `HilbertTensorPower ℂ H n` is separable, so every prepare-and-measure strategy on `n`
particles has `{x | g(x) ≠ 0}` countable. -/
theorem countable_guessingProb_hilbertTensorPower
    {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H] (n : ℕ)
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X))
    (S : PrepareAndMeasureStrategy X (HilbertTensorPower ℂ H n)) :
    {x : X | S.guessingProb hsingleton x ≠ 0}.Countable :=
  countable_guessingProb_ne_zero hsingleton S

/-- If `H` is a separable complex Hilbert space, then the completed Hilbert Fock space
`lp (fun n : ℕ ↦ HilbertTensorPower ℂ H n) 2` is separable, so every prepare-and-measure strategy
on the Fock space has `{x | g(x) ≠ 0}` countable. -/
theorem countable_guessingProb_fockSpace
    {X : Type*} [MeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [TopologicalSpace.SeparableSpace H]
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X))
    (S : PrepareAndMeasureStrategy X (lp (fun n : ℕ ↦ HilbertTensorPower ℂ H n) 2)) :
    {x : X | S.guessingProb hsingleton x ≠ 0}.Countable := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun n : ℕ ↦ HilbertTensorPower ℂ H n) 2) :=
    HilbertTensorPower.separableSpace_lp ℂ H
  exact countable_guessingProb_ne_zero hsingleton S

/-- Reindex `ℓ²(ι, ℂ)` along an equivalence `e : ι ≃ κ`. -/
private def l2CongrLeft {ι κ : Type*} (e : ι ≃ κ) :
    lp (fun _ : ι ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : κ ↦ ℂ) 2 where
  toFun f := ⟨fun k ↦ f (e.symm k), by
    change Memℓp (fun k ↦ f (e.symm k)) 2
    rw [memℓp_gen_iff (by norm_num)]
    exact e.symm.summable_iff.mpr (f.2.summable (by norm_num))⟩
  invFun g := ⟨fun i ↦ g (e i), by
    change Memℓp (fun i ↦ g (e i)) 2
    rw [memℓp_gen_iff (by norm_num)]
    exact e.summable_iff.mpr (g.2.summable (by norm_num))⟩
  left_inv f := by
    ext i
    exact congrArg (fun j ↦ f j) (e.symm_apply_apply i)
  right_inv g := by
    ext k
    exact congrArg (fun j ↦ g j) (e.apply_symm_apply k)
  map_add' _ _ := by
    ext k
    rfl
  map_smul' _ _ := by
    ext k
    rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    exact e.symm.tsum_eq (fun i ↦ ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

/-- Reindex a Hilbert basis along an equivalence of index types. -/
private def reindexHilbertBasis {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : HilbertBasis ι ℂ H) (e : ι ≃ κ) : HilbertBasis κ ℂ H :=
  HilbertBasis.ofRepr (b.repr.trans (l2CongrLeft e))

/-- If a complex Hilbert space `H_inf` admits a Hilbert basis indexed by a continuum-cardinality
type `#ι = 𝔠` and the input space satisfies `#X = 𝔠` with measurable singletons, then `H_inf` is
not separable and translating the basis strategy along a bijection `ι ≃ X` yields a
prepare-and-measure strategy on `H_inf` achieving `g(x) = 1` for every `x : X`. -/
theorem continuum_basis_unit_guessing
    {X : Type u} [MeasurableSpace X]
    {ι : Type v} {H_inf : Type w} [NormedAddCommGroup H_inf] [InnerProductSpace ℂ H_inf]
    [CompleteSpace H_inf]
    (b : HilbertBasis ι ℂ H_inf)
    (hι : #ι = Cardinal.continuum.{v}) (hX : #X = Cardinal.continuum.{u})
    (hsingleton : ∀ x : X, MeasurableSet ({x} : Set X)) :
    ¬ TopologicalSpace.SeparableSpace H_inf ∧
      ∃ S : PrepareAndMeasureStrategy X H_inf,
        ∀ x : X, S.guessingProb hsingleton x = 1 := by
  have huncount_ι : ¬ Countable ι := by
    rw [← Cardinal.mk_le_aleph0_iff, hι, not_le]
    exact Cardinal.aleph0_lt_continuum
  have hnot_sep : ¬ TopologicalSpace.SeparableSpace H_inf := fun hsep ↦
    huncount_ι b.countable_of_separableSpace
  have hcard : Cardinal.lift.{u, v} (#ι) = Cardinal.lift.{v, u} (#X) := by
    rw [hι, hX, Cardinal.lift_continuum, Cardinal.lift_continuum]
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp hcard
  let bX : HilbertBasis X ℂ H_inf := reindexHilbertBasis b e
  refine ⟨hnot_sep, ⟨{
    prep := fun x ↦ bX x
    norm_prep := fun x ↦ bX.orthonormal.norm_eq_one x
    povm := bX.positiveOperatorMeasure }, fun x ↦ ?_⟩⟩
  rw [PrepareAndMeasureStrategy.guessingProb_apply,
    bX.inner_positiveOperatorMeasure_apply_basis_of_mem (hsingleton x) (Set.mem_singleton x),
    Complex.one_re]

/-- Concrete infinite spin-1/2 chain instantiation on `X = ℝ` and
`H_inf = lp (fun _ : ℕ → Bool ↦ ℂ) 2`, whose canonical spin-configuration basis `ℕ → Bool` has
cardinality `2 ^ ℵ₀ = 𝔠`: `H_inf` is non-separable and admits a prepare-and-measure strategy on `ℝ`
achieving `g(x) = 1` for all `x : ℝ`. -/
theorem continuum_spinChain_unit_guessing_real :
    #(ℕ → Bool) = 𝔠 ∧
      ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ → Bool ↦ ℂ) 2) ∧
      ∃ S : PrepareAndMeasureStrategy ℝ (lp (fun _ : ℕ → Bool ↦ ℂ) 2),
        ∀ x : ℝ, S.guessingProb (fun y : ℝ ↦ measurableSet_singleton (x := y)) x = 1 := by
  have hspin : #(ℕ → Bool) = 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool, Cardinal.lift_uzero,
      Cardinal.lift_uzero, Cardinal.two_power_aleph0]
  have hres := continuum_basis_unit_guessing
    (default : HilbertBasis (ℕ → Bool) ℂ (lp (fun _ : ℕ → Bool ↦ ℂ) 2))
    hspin Cardinal.mk_real (fun y : ℝ ↦ measurableSet_singleton (x := y))
  exact ⟨hspin, hres.1, hres.2⟩

end SpinChainCardinality

/-! ### Finite-Accuracy Metric-Ball Robustness: Separable Metric Spaces -/

section SeparableMetricBall

/-- If `(X, d)` is a nonempty separable metric space with `OpensMeasurableSpace X` (in particular
any nonempty separable Borel metric space such as `ℝ`), then for every accuracy `ε > 0` there
exists a prepare-and-measure strategy on the separable Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`
achieving `g_ε(x) = 1` identically for all `x : X`. -/
theorem exists_ballGuessingProb_eq_one_of_separableSpace
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : PrepareAndMeasureStrategy X (lp (fun _ : ℕ ↦ ℂ) 2),
      ∀ x : X, S.ballGuessingProb ε x = 1 := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨d₀, hd₀_ball, hd₀_mem⟩ :=
    hD_dense.inter_open_nonempty (Metric.ball x₀ ε) Metric.isOpen_ball
      ⟨x₀, Metric.mem_ball_self hε⟩
  have hD_ne : D.Nonempty := ⟨d₀, hd₀_mem⟩
  obtain ⟨f₀, hf₀_surj⟩ := hD_cnt.exists_surjective hD_ne
  let f : ℕ → X := fun n ↦ (f₀ n).1
  have hex_nat : ∀ x : X, ∃ n : ℕ, f n ∈ Metric.ball x ε := by
    intro x
    obtain ⟨y, hy_ball, hy_D⟩ :=
      hD_dense.inter_open_nonempty (Metric.ball x ε) Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self hε⟩
    obtain ⟨n, hn⟩ := hf₀_surj ⟨y, hy_D⟩
    refine ⟨n, ?_⟩
    change (f₀ n).1 ∈ Metric.ball x ε
    rwa [hn]
  choose idx hidx using hex_nat
  let _ : MeasurableSpace ℕ := ⊤
  have hf_meas : Measurable f := fun _ _ ↦ trivial
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
  let E : PositiveOperatorMeasure X (lp (fun _ : ℕ ↦ ℂ) 2) :=
    b.positiveOperatorMeasure.map f hf_meas
  refine ⟨{
    prep := fun x ↦ b (idx x)
    norm_prep := fun x ↦ b.orthonormal.norm_eq_one (idx x)
    povm := E }, fun x ↦ ?_⟩
  rw [PrepareAndMeasureStrategy.ballGuessingProb_apply]
  have hmem : idx x ∈ f ⁻¹' Metric.ball x ε := hidx x
  change Complex.re
      ⟪b (idx x), (b.positiveOperatorMeasure.map f hf_meas).toFun
        (Metric.ball x ε) measurableSet_ball (b (idx x))⟫_ℂ = 1
  rw [PositiveOperatorMeasure.map_apply,
    b.inner_positiveOperatorMeasure_apply_basis_of_mem (hf_meas measurableSet_ball) hmem,
    Complex.one_re]

/-- Concrete instantiation on `X = ℝ`: for every `ε > 0`, a prepare-and-measure strategy on the
separable Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` achieves `g_ε(x) = 1` for every `x : ℝ`. -/
theorem exists_ballGuessingProb_eq_one_real {ε : ℝ} (hε : 0 < ε) :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ S : PrepareAndMeasureStrategy ℝ (lp (fun _ : ℕ ↦ ℂ) 2),
        ∀ x : ℝ, S.ballGuessingProb ε x = 1 :=
  ⟨lp.separableSpace ENNReal.ofNat_ne_top,
    exists_ballGuessingProb_eq_one_of_separableSpace hε⟩

end SeparableMetricBall

/-! ### Finite-Accuracy Metric-Ball Robustness: Non-Separable Metric Spaces & Footnote 3 -/

section NonSeparableMetricBall

/-- On any metric space `X` with `OpensMeasurableSpace X` and any separable Hilbert space `H`, for
every `ε > 0` and every `2 * ε`-separated subset `Y ⊆ X`, at most countably many points `y ∈ Y`
have `S.ballGuessingProb ε y ≠ 0`. -/
theorem countable_ballGuessingProb_ne_zero_of_separated
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (S : PrepareAndMeasureStrategy X H) {ε : ℝ} (hε : 0 < ε)
    (Y : Set X) (hY : Y.Pairwise fun x y ↦ 2 * ε ≤ dist x y) :
    {y ∈ Y | S.ballGuessingProb ε y ≠ 0}.Countable := by
  have hf_disj : Pairwise (Disjoint on fun y : Y ↦ Metric.ball y.1 ε) := by
    intro y₁ y₂ hne
    rw [Function.onFun]
    let r : NNReal := ⟨ε, hε.le⟩
    have hr : (r : ℝ) = ε := rfl
    have hof : (r : ℝ≥0∞) = ENNReal.ofReal ε := (ENNReal.ofReal_eq_coe_nnreal hε.le).symm
    rw [← hr, ← Metric.eball_coe, ← Metric.eball_coe]
    refine Metric.eball_disjoint ?_
    rw [edist_dist, hof, ← ENNReal.ofReal_add hε.le hε.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← two_mul]
    exact hY y₁.2 y₂.2 (Subtype.coe_ne_coe.mpr hne)
  have hcnt := S.povm.countable_apply_ne_zero_of_pairwiseDisjoint
    (fun y : Y ↦ Metric.ball y.1 ε) (fun _ ↦ measurableSet_ball) hf_disj
  refine (hcnt.image Subtype.val).mono fun y hy ↦
    (Set.mem_image _ _ _).mpr ⟨⟨y, hy.1⟩, fun hzero ↦ hy.2 (by
      rw [PrepareAndMeasureStrategy.ballGuessingProb_apply, hzero]
      simp), rfl⟩

/-- By Zorn's lemma, every metric space `X` and `δ > 0` admits a `δ`-separated subset `Y ⊆ X` that
is `δ`-dense (`∀ x : X, ∃ y ∈ Y, dist x y < δ`). -/
private lemma exists_separated_dense_subset {X : Type*} [MetricSpace X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : Set X, (Y.Pairwise fun x y ↦ δ ≤ dist x y) ∧ ∀ x : X, ∃ y ∈ Y, dist x y < δ := by
  let P : Set (Set X) := {Y : Set X | Y.Pairwise fun x y ↦ δ ≤ dist x y}
  obtain ⟨Y, hY_max⟩ := zorn_subset P fun C hC_sub hC_chain ↦ by
    refine ⟨⋃₀ C, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    intro x hx y hy hxy
    obtain ⟨A, hAC, hxA⟩ := Set.mem_sUnion.mp hx
    obtain ⟨B, hBC, hyB⟩ := Set.mem_sUnion.mp hy
    rcases hC_chain.total hAC hBC with hAB | hBA
    · exact hC_sub hBC (hAB hxA) hyB hxy
    · exact hC_sub hAC hxA (hBA hyB) hxy
  refine ⟨Y, hY_max.prop, fun x ↦ ?_⟩
  by_contra! hfar
  by_cases hxY : x ∈ Y
  · have hself : δ ≤ dist x x := hfar x hxY
    rw [dist_self] at hself
    linarith
  · have hins : insert x Y ∈ P := by
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | haY
      · rcases Set.mem_insert_iff.mp hb with rfl | hbY
        · exact False.elim (hab rfl)
        · exact hfar b hbY
      · rcases Set.mem_insert_iff.mp hb with rfl | hbY
        · rw [dist_comm]
          exact hfar a haY
        · exact hY_max.prop haY hbY hab
    have heq : Y = insert x Y := hY_max.eq_of_subset hins (Set.subset_insert x Y)
    exact hxY (heq.symm ▸ Set.mem_insert x Y)

/-- Every non-separable metric space `X` admits some accuracy `ε > 0` and an uncountable
`2 * ε`-separated subset `Y ⊆ X`. -/
theorem exists_uncountable_separated_of_not_separableSpace
    {X : Type*} [MetricSpace X] (hX : ¬ TopologicalSpace.SeparableSpace X) :
    ∃ (ε : ℝ) (Y : Set X), 0 < ε ∧ ¬ Y.Countable ∧ Y.Pairwise fun x y ↦ 2 * ε ≤ dist x y := by
  choose Y hY_sep hY_cov using fun n : ℕ ↦
    exists_separated_dense_subset (X := X) (δ := 1 / ((n : ℝ) + 1)) (by positivity)
  by_contra hnone
  have hall_cnt : ∀ (ε : ℝ) (Z : Set X), 0 < ε →
      (Z.Pairwise fun x y ↦ 2 * ε ≤ dist x y) → Z.Countable := by
    intro ε Z hε hZ
    by_contra hZ_unc
    exact hnone ⟨ε, Z, hε, hZ_unc, hZ⟩
  apply hX
  refine ⟨⋃ n : ℕ, Y n, Set.countable_iUnion fun n ↦ ?_, ?_⟩
  · have hε : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    refine hall_cnt (1 / (2 * ((n : ℝ) + 1))) (Y n) hε ?_
    intro x hx y hy hxy
    have h2 : 2 * (1 / (2 * ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) := by
      field_simp
    rw [h2]
    exact hY_sep n hx hy hxy
  · rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    obtain ⟨y, hy, hdist⟩ := hY_cov n x
    refine ⟨y, ?_, Set.mem_iUnion.mpr ⟨n, hy⟩⟩
    rw [Metric.mem_ball, dist_comm]
    exact hdist.trans hn

/-- In any non-separable metric space `X` with `OpensMeasurableSpace X`, there exists an accuracy
`ε > 0` such that on every separable Hilbert space `H` and for every prepare-and-measure strategy
`S : PrepareAndMeasureStrategy X H`, `S` cannot attain `g_ε(x) = 1` for all `x : X`. -/
theorem not_forall_ballGuessingProb_eq_one_of_not_separableSpace
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (hX : ¬ TopologicalSpace.SeparableSpace X) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (S : PrepareAndMeasureStrategy X H),
        ¬ ∀ x : X, S.ballGuessingProb ε x = 1 := by
  obtain ⟨ε, Y, hε, hY_unc, hY_sep⟩ := exists_uncountable_separated_of_not_separableSpace hX
  refine ⟨ε, hε, fun H _ _ _ _ S hall ↦ hY_unc ?_⟩
  refine (countable_ballGuessingProb_ne_zero_of_separated S hε Y hY_sep).mono fun y hy ↦ ?_
  refine ⟨hy, ?_⟩
  rw [hall y]
  exact one_ne_zero

/-- Borel measurable space on `BMetric.DiscreteMetric α` (scoped to this paper's namespace so
`BMetric.DiscreteMetric ℝ` and `ℝ × BMetric.DiscreteMetric ℝ` carry canonical Borel `σ`-algebras
without polluting global instances). -/
scoped instance instMeasurableSpaceDiscreteMetric (α : Type*) :
    MeasurableSpace (BMetric.DiscreteMetric α) :=
  borel (BMetric.DiscreteMetric α)

/-- Canonical Borel space witness on `BMetric.DiscreteMetric α` (scoped to this paper's
namespace). -/
scoped instance instBorelSpaceDiscreteMetric (α : Type*) :
    BorelSpace (BMetric.DiscreteMetric α) :=
  ⟨rfl⟩

/-- Borel measurable space on `lp (fun _ : ℕ ↦ ℂ) ⊤` (scoped to this paper's namespace). -/
scoped instance instMeasurableSpaceLpInftyNat :
    MeasurableSpace (lp (fun _ : ℕ ↦ ℂ) ⊤) :=
  borel (lp (fun _ : ℕ ↦ ℂ) ⊤)

/-- Canonical Borel space witness on `lp (fun _ : ℕ ↦ ℂ) ⊤` (scoped to this paper's namespace). -/
scoped instance instBorelSpaceLpInftyNat :
    BorelSpace (lp (fun _ : ℕ ↦ ℂ) ⊤) :=
  ⟨rfl⟩

/-- An uncountable discrete metric space `BMetric.DiscreteMetric α` is not separable. -/
theorem not_separableSpace_discreteMetric {α : Type*} (huncount : ¬ Countable α) :
    ¬ TopologicalSpace.SeparableSpace (BMetric.DiscreteMetric α) := by
  intro hsep
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense
    (BMetric.DiscreteMetric α)
  have hD_univ : D = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    obtain ⟨y, hy_open, hy_D⟩ :=
      hD_dense.inter_open_nonempty {x} (isOpen_discrete {x}) ⟨x, Set.mem_singleton x⟩
    rwa [Set.mem_singleton_iff.mp hy_open] at hy_D
  have hcnt_disc : Countable (BMetric.DiscreteMetric α) :=
    Set.countable_univ_iff.mp (hD_univ ▸ hD_cnt)
  exact huncount (BMetric.DiscreteMetric.toDiscrete (X := α)).injective.countable

/-- On any uncountable discrete metric space `BMetric.DiscreteMetric α`, the space is not separable
and for every `0 < ε ≤ 1` (in particular for `0 < ε ≤ 1 / 2`) every strategy on a separable Hilbert
space `H` has `{x | S.ballGuessingProb ε x ≠ 0}` countable on all of `BMetric.DiscreteMetric α`. -/
theorem countable_ballGuessingProb_discreteMetric_of_le_one
    {α : Type*} (huncount : ¬ Countable α)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (S : PrepareAndMeasureStrategy (BMetric.DiscreteMetric α) H)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ¬ TopologicalSpace.SeparableSpace (BMetric.DiscreteMetric α) ∧
      {x : BMetric.DiscreteMetric α | S.ballGuessingProb ε x ≠ 0}.Countable := by
  refine ⟨not_separableSpace_discreteMetric huncount, ?_⟩
  have hsing : ∀ x : BMetric.DiscreteMetric α, MeasurableSet ({x} : Set _) :=
    fun x ↦ (isOpen_discrete {x}).measurableSet
  have hball_eq : ∀ x : BMetric.DiscreteMetric α, Metric.ball x ε = {x} := by
    intro x
    ext y
    simp only [Metric.mem_ball, Set.mem_singleton_iff, BMetric.dist_discreteMetric]
    by_cases hyx : y = x
    · simp [hyx, hε_pos]
    · have hne : BMetric.DiscreteMetric.toDiscrete.symm y ≠
          BMetric.DiscreteMetric.toDiscrete.symm x :=
        BMetric.DiscreteMetric.toDiscrete.symm.injective.ne hyx
      rw [BMetric.discreteDist_of_ne hne]
      exact ⟨fun hlt ↦ False.elim ((not_lt_of_ge hε_le) hlt), fun h ↦ False.elim (hyx h)⟩
  refine (countable_povm_singleton_ne_zero hsing S.povm).mono ?_
  intro x hx hzero
  apply hx
  rw [PrepareAndMeasureStrategy.ballGuessingProb_apply]
  have hcongr :
      S.povm.toFun (Metric.ball x ε) measurableSet_ball = S.povm.toFun {x} (hsing x) := by
    congr 1
    exact hball_eq x
  rw [hcongr, hzero]
  simp

/-- Discrete real metric example: `BMetric.DiscreteMetric ℝ` is not separable, and for every
`0 < ε ≤ 1` every strategy on a separable Hilbert space `H` has
`{x | S.ballGuessingProb ε x ≠ 0}` countable. -/
theorem countable_ballGuessingProb_discreteReal_of_le_one :
    ¬ TopologicalSpace.SeparableSpace (BMetric.DiscreteMetric ℝ) ∧
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H]
        (S : PrepareAndMeasureStrategy (BMetric.DiscreteMetric ℝ) H)
        {ε : ℝ}, 0 < ε → ε ≤ 1 →
        {x : BMetric.DiscreteMetric ℝ | S.ballGuessingProb ε x ≠ 0}.Countable :=
  ⟨not_separableSpace_discreteMetric not_countable,
    fun _ _ _ _ _ S {_} hε_pos hε_le ↦
      (countable_ballGuessingProb_discreteMetric_of_le_one not_countable S hε_pos hε_le).2⟩

/-- Binary indicator embedding `(ℕ → Bool) → lp (fun _ : ℕ ↦ ℂ) ⊤` mapping a Boolean sequence `s`
to `n ↦ if s n then 1 else 0`. -/
private def boolSeqToLpInfty (s : ℕ → Bool) : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  ⟨fun n ↦ if s n then 1 else 0, by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases h : s n = true <;> simp [h]⟩

private lemma dist_boolSeqToLpInfty_ge_one {s t : ℕ → Bool} (hne : s ≠ t) :
    1 ≤ dist (boolSeqToLpInfty s) (boolSeqToLpInfty t) := by
  obtain ⟨n, hn⟩ := Function.ne_iff.mp hne
  rw [dist_eq_norm]
  calc (1 : ℝ)
      = ‖(boolSeqToLpInfty s - boolSeqToLpInfty t) n‖ := by
        change 1 = ‖(if s n then (1 : ℂ) else 0) - (if t n then 1 else 0)‖
        cases hs : s n <;> cases ht : t n
        · exact False.elim (hn (hs.trans ht.symm))
        · simp
        · simp
        · exact False.elim (hn (hs.trans ht.symm))
    _ ≤ ‖boolSeqToLpInfty s - boolSeqToLpInfty t‖ :=
        lp.norm_apply_le_norm ENNReal.top_ne_zero _ n

/-- Bounded sequence space example: `lp (fun _ : ℕ ↦ ℂ) ⊤` is not separable, and for every
`0 < ε ≤ 1 / 2` the binary-sequence family `Set.range boolSeqToLpInfty` is an uncountable
`2 * ε`-separated subset on which any strategy on a separable Hilbert space has at most countably
many points with `g_ε ≠ 0` (hence `¬ ∀ x, S.ballGuessingProb ε x = 1`). -/
theorem not_separableSpace_lp_infty_nat :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) ⊤) ∧
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H]
        (S : PrepareAndMeasureStrategy (lp (fun _ : ℕ ↦ ℂ) ⊤) H)
        {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        ¬ ∀ x : lp (fun _ : ℕ ↦ ℂ) ⊤, S.ballGuessingProb ε x = 1 := by
  have hinj : Function.Injective boolSeqToLpInfty := by
    intro s t hst
    by_contra hne
    have h1 := dist_boolSeqToLpInfty_ge_one hne
    rw [hst, dist_self] at h1
    linarith
  have huncount_bool : ¬ Countable (ℕ → Bool) := by
    rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool,
      Cardinal.lift_uzero, Cardinal.lift_uzero, Cardinal.two_power_aleph0, not_le]
    exact Cardinal.aleph0_lt_continuum
  have huncount_range : ¬ (Set.range boolSeqToLpInfty).Countable := by
    intro hcnt
    have hsub : Countable ↥(Set.range boolSeqToLpInfty) := hcnt.to_subtype
    have hinj_rf : Function.Injective (Set.rangeFactorization boolSeqToLpInfty) := by
      intro a b hab
      exact hinj (congrArg Subtype.val hab)
    exact huncount_bool hinj_rf.countable
  have hsep_one : (Set.range boolSeqToLpInfty).Pairwise fun x y ↦ 1 ≤ dist x y := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
    exact dist_boolSeqToLpInfty_ge_one (fun hst ↦ hne (congrArg boolSeqToLpInfty hst))
  have hnot_sep : ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) ⊤) := by
    intro hsep
    apply huncount_range
    rw [← Set.countable_coe_iff]
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun y : Set.range boolSeqToLpInfty ↦ Metric.ball y.1 (1 / 2)) ?_
      (fun _ ↦ Metric.isOpen_ball) (fun y ↦ ⟨y.1, Metric.mem_ball_self (by norm_num)⟩)
    intro y₁ y₂ hne
    rw [Function.onFun]
    refine Metric.ball_disjoint_ball ?_
    have h1 := hsep_one y₁.2 y₂.2 (Subtype.coe_ne_coe.mpr hne)
    linarith
  refine ⟨hnot_sep, fun H _ _ _ _ S {ε} hε hε_half hall ↦ huncount_range ?_⟩
  have hsep_2eps : (Set.range boolSeqToLpInfty).Pairwise fun x y ↦ 2 * ε ≤ dist x y := by
    intro x hx y hy hxy
    linarith [hsep_one hx hy hxy]
  refine (countable_ballGuessingProb_ne_zero_of_separated S hε _ hsep_2eps).mono fun y hy ↦ ?_
  refine ⟨hy, ?_⟩
  rw [hall y]
  exact one_ne_zero

private lemma boolSeqToLpInfty_norm_le_one (s : ℕ → Bool) : ‖boolSeqToLpInfty s‖ ≤ 1 := by
  refine lp.norm_le_of_forall_le (by norm_num) fun n ↦ ?_
  change ‖if s n then (1 : ℂ) else 0‖ ≤ 1
  cases h : s n <;> simp

private lemma boolSeqToLpInfty_injective : Function.Injective boolSeqToLpInfty := by
  intro s t hst
  by_contra hne
  have h1 := dist_boolSeqToLpInfty_ge_one hne
  rw [hst, dist_self] at h1
  linarith

private lemma uncountable_boolSeq : ¬ Countable (ℕ → Bool) := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool,
    Cardinal.lift_uzero, Cardinal.lift_uzero, Cardinal.two_power_aleph0, not_le]
  exact Cardinal.aleph0_lt_continuum

/-- On `lp (fun _ : ℕ ↦ ℂ) ⊤`, `g_ε ≡ 1` fails on every separable Hilbert space `H` for every
accuracy `ε > 0` (by scaling `boolSeqToLpInfty` by `2 * ε`). -/
theorem not_forall_ballGuessingProb_eq_one_lp_infty_nat
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (S : PrepareAndMeasureStrategy (lp (fun _ : ℕ ↦ ℂ) ⊤) H)
    {ε : ℝ} (hε : 0 < ε) :
    ¬ ∀ x : lp (fun _ : ℕ ↦ ℂ) ⊤, S.ballGuessingProb ε x = 1 := by
  intro hall
  let f : (ℕ → Bool) → lp (fun _ : ℕ ↦ ℂ) ⊤ :=
    fun s ↦ ((2 * ε : ℝ) : ℂ) • boolSeqToLpInfty s
  have h2ε_ne : ((2 * ε : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hinj : Function.Injective f := fun s t hst ↦
    boolSeqToLpInfty_injective (smul_right_injective _ h2ε_ne hst)
  have huncount_range : ¬ (Set.range f).Countable := fun hcnt ↦ by
    have _ : Countable ↥(Set.range f) := hcnt.to_subtype
    exact uncountable_boolSeq (Function.Injective.countable
      (fun a b (hab : Set.rangeFactorization f a = Set.rangeFactorization f b) ↦
        hinj (congrArg Subtype.val hab)))
  have hsep : (Set.range f).Pairwise fun x y ↦ 2 * ε ≤ dist x y := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hne
    have hst : s ≠ t := fun h ↦ hne (congrArg f h)
    calc 2 * ε
        = (2 * ε) * 1 := (mul_one _).symm
      _ ≤ (2 * ε) * dist (boolSeqToLpInfty s) (boolSeqToLpInfty t) :=
          mul_le_mul_of_nonneg_left (dist_boolSeqToLpInfty_ge_one hst) (by linarith)
      _ = ‖((2 * ε : ℝ) : ℂ)‖ * ‖boolSeqToLpInfty s - boolSeqToLpInfty t‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), dist_eq_norm]
      _ = dist (f s) (f t) := by
          rw [← norm_smul, smul_sub, dist_eq_norm]
  refine huncount_range ((countable_ballGuessingProb_ne_zero_of_separated S hε _ hsep).mono ?_)
  intro y hy
  exact ⟨hy, by rw [hall y]; exact one_ne_zero⟩

end NonSeparableMetricBall

/-! ### Source Discrepancy Counterexamples for Unqualified Non-Separable `g_ε` Claim -/

section SourceDiscrepancyCounterexamples

/-- Point-mass positive operator-valued measure concentrated at `x₀ : X`, assigning the identity
operator `1` when `x₀ ∈ S` and `0` when `x₀ ∉ S`, with Born probability measure `Measure.dirac x₀`
on every unit vector. -/
private def diracPOVM {X : Type*} [MeasurableSpace X] (x₀ : X)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    PositiveOperatorMeasure X H where
  toFun S _ := by
    classical
    exact if x₀ ∈ S then ContinuousLinearMap.id ℂ H else 0
  probMeasure _ _ := ⟨Measure.dirac x₀, inferInstance⟩
  inner_apply_eq ψ hψ S hS := by
    classical
    change ⟪ψ, (if x₀ ∈ S then ContinuousLinearMap.id ℂ H else 0) ψ⟫_ℂ =
      ((Measure.dirac x₀ S).toReal : ℂ)
    rw [Measure.dirac_apply' x₀ hS]
    by_cases hx : x₀ ∈ S
    · simp [hx, inner_self_eq_norm_sq_to_K, hψ]
    · simp [hx]

/-- Constant-state point-mass strategy on `lp (fun _ : ℕ ↦ ℂ) 2` concentrating Bob's outcome at
`x₀ : X`. -/
private def diracStrategy {X : Type*} [MeasurableSpace X] (x₀ : X) :
    PrepareAndMeasureStrategy X (lp (fun _ : ℕ ↦ ℂ) 2) where
  prep _ := (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) 0
  norm_prep _ := (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).orthonormal.norm_eq_one 0
  povm := diracPOVM x₀ (lp (fun _ : ℕ ↦ ℂ) 2)

private lemma diracStrategy_ballGuessingProb_eq_one {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (x₀ x : X) {ε : ℝ}
    (hx : x₀ ∈ Metric.ball x ε) :
    (diracStrategy x₀).ballGuessingProb ε x = 1 := by
  classical
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) 0
  have he₀ : ‖e₀‖ = 1 :=
    (default : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)).orthonormal.norm_eq_one 0
  rw [PrepareAndMeasureStrategy.ballGuessingProb_apply]
  change Complex.re
      ⟪e₀, (if x₀ ∈ Metric.ball x ε then ContinuousLinearMap.id ℂ _ else 0) e₀⟫_ℂ = 1
  rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hx), ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K, he₀]
  norm_num

/-- Large-radius discrete metric counterexample (`ε = 2` on `BMetric.DiscreteMetric ℝ`): on the
non-separable Borel metric space `BMetric.DiscreteMetric ℝ` (where `dist x y ≤ 1` for all `x, y`),
taking `ε = 2 > 0` yields a strategy on the separable Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` with
`g_2(x) = 1` for all `x`, so `{x | g_2(x) ≠ 0} = Set.univ` is uncountable. -/
theorem counterexample_ballGuessingProb_large_eps_discreteReal :
    ¬ TopologicalSpace.SeparableSpace (BMetric.DiscreteMetric ℝ) ∧
      TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      (0 : ℝ) < 2 ∧
      ∃ S : PrepareAndMeasureStrategy (BMetric.DiscreteMetric ℝ) (lp (fun _ : ℕ ↦ ℂ) 2),
        (∀ x : BMetric.DiscreteMetric ℝ, S.ballGuessingProb 2 x = 1) ∧
          ¬ {x : BMetric.DiscreteMetric ℝ | S.ballGuessingProb 2 x ≠ 0}.Countable := by
  have hsep_l2 : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  let x₀ : BMetric.DiscreteMetric ℝ := BMetric.DiscreteMetric.toDiscrete 0
  let S := diracStrategy x₀
  have hnot_sep : ¬ TopologicalSpace.SeparableSpace (BMetric.DiscreteMetric ℝ) :=
    not_separableSpace_discreteMetric not_countable
  have hall : ∀ x : BMetric.DiscreteMetric ℝ, S.ballGuessingProb 2 x = 1 := by
    intro x
    apply diracStrategy_ballGuessingProb_eq_one
    rw [Metric.mem_ball, BMetric.dist_discreteMetric]
    by_cases h : BMetric.DiscreteMetric.toDiscrete.symm x₀ =
        BMetric.DiscreteMetric.toDiscrete.symm x
    · rw [h, BMetric.discreteDist_self]
      norm_num
    · rw [BMetric.discreteDist_of_ne h]
      norm_num
  refine ⟨hnot_sep, hsep_l2, zero_lt_two, S, hall, ?_⟩
  intro hcnt
  have huniv : {x : BMetric.DiscreteMetric ℝ | S.ballGuessingProb 2 x ≠ 0} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hall x]
    exact one_ne_zero
  have hcnt_disc : Countable (BMetric.DiscreteMetric ℝ) :=
    Set.countable_univ_iff.mp (huniv ▸ hcnt)
  exact not_countable (BMetric.DiscreteMetric.toDiscrete (X := ℝ)).injective.countable

/-- Small-radius product metric counterexample (every `ε > 0` simultaneously): on the product
metric space `ℝ × BMetric.DiscreteMetric ℝ` (equipped with the product `σ`-algebra, which satisfies
`OpensMeasurableSpace` because `ℝ` is second-countable), the metric space is non-separable, yet for
every `ε > 0` there exists a prepare-and-measure strategy on the separable Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2` such that `{p | S.ballGuessingProb ε p ≠ 0}` is uncountable (containing the
open interval slice `(-ε, ε) × {0}` on which `g_ε = 1`). -/
theorem counterexample_ballGuessingProb_all_eps_prod :
    ¬ TopologicalSpace.SeparableSpace (ℝ × BMetric.DiscreteMetric ℝ) ∧
      TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ S : PrepareAndMeasureStrategy (ℝ × BMetric.DiscreteMetric ℝ) (lp (fun _ : ℕ ↦ ℂ) 2),
        ∀ ε : ℝ, 0 < ε →
          ¬ {p : ℝ × BMetric.DiscreteMetric ℝ | S.ballGuessingProb ε p ≠ 0}.Countable := by
  have hsep_l2 : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  let z₀ : BMetric.DiscreteMetric ℝ := BMetric.DiscreteMetric.toDiscrete 0
  let p₀ : ℝ × BMetric.DiscreteMetric ℝ := (0, z₀)
  let S := diracStrategy p₀
  have hnot_sep_disc : ¬ TopologicalSpace.SeparableSpace (BMetric.DiscreteMetric ℝ) :=
    not_separableSpace_discreteMetric not_countable
  have hnot_sep_prod : ¬ TopologicalSpace.SeparableSpace (ℝ × BMetric.DiscreteMetric ℝ) := by
    intro hsep
    exact hnot_sep_disc
      ((Prod.snd_surjective (α := ℝ) (β := BMetric.DiscreteMetric ℝ)).denseRange.separableSpace
        continuous_snd)
  refine ⟨hnot_sep_prod, hsep_l2, S, fun ε hε hcnt ↦ ?_⟩
  have hIoo_unc : ¬ (Set.Ioo (-ε) ε).Countable := by
    rw [Cardinal.Real.Ioo_countable_iff, not_le]
    linarith
  apply hIoo_unc
  have himg : Set.Ioo (-ε) ε ⊆ Prod.fst '' {p : ℝ × BMetric.DiscreteMetric ℝ |
      S.ballGuessingProb ε p ≠ 0} := by
    intro t ht
    refine ⟨(t, z₀), ?_, rfl⟩
    rw [Set.mem_ofPred_eq, diracStrategy_ballGuessingProb_eq_one p₀ (t, z₀)]
    · exact one_ne_zero
    · rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      rw [Real.dist_eq, zero_sub, abs_neg, abs_lt]
      exact ht
  exact (hcnt.image Prod.fst).mono himg

/-- Footnote 3 sequence-space counterexample (every `ε > 0` simultaneously): even on the
non-separable space `lp (fun _ : ℕ ↦ ℂ) ⊤` (which contains no separable open balls), a single
point-mass strategy at `0` on the separable Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2` yields
`g_ε(x) = 1` on the entire uncountable open ball `Metric.ball 0 ε` for every `ε > 0`. -/
theorem counterexample_ballGuessingProb_all_eps_lp_infty_nat :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) ⊤) ∧
      TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ S : PrepareAndMeasureStrategy (lp (fun _ : ℕ ↦ ℂ) ⊤) (lp (fun _ : ℕ ↦ ℂ) 2),
        ∀ ε : ℝ, 0 < ε →
          ¬ {x : lp (fun _ : ℕ ↦ ℂ) ⊤ | S.ballGuessingProb ε x ≠ 0}.Countable := by
  have hnot_sep := not_separableSpace_lp_infty_nat.{0}.1
  have hsep_l2 : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  let S : PrepareAndMeasureStrategy (lp (fun _ : ℕ ↦ ℂ) ⊤) (lp (fun _ : ℕ ↦ ℂ) 2) :=
    diracStrategy (0 : lp (fun _ : ℕ ↦ ℂ) ⊤)
  refine ⟨hnot_sep, hsep_l2, S, fun ε hε hcnt ↦ ?_⟩
  let g : (ℕ → Bool) → lp (fun _ : ℕ ↦ ℂ) ⊤ :=
    fun s ↦ ((ε / 2 : ℝ) : ℂ) • boolSeqToLpInfty s
  have hhalf_ne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hinj : Function.Injective g := fun s t hst ↦
    boolSeqToLpInfty_injective (smul_right_injective _ hhalf_ne hst)
  have hsub : Set.range g ⊆ {x : lp (fun _ : ℕ ↦ ℂ) ⊤ | S.ballGuessingProb ε x ≠ 0} := by
    rintro _ ⟨s, rfl⟩
    rw [Set.mem_ofPred_eq, diracStrategy_ballGuessingProb_eq_one 0 (g s)]
    · exact one_ne_zero
    · rw [Metric.mem_ball, dist_zero_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      have hle : (ε / 2) * ‖boolSeqToLpInfty s‖ ≤ (ε / 2) * 1 :=
        mul_le_mul_of_nonneg_left (boolSeqToLpInfty_norm_le_one s) (by linarith)
      linarith
  have hrange_cnt : (Set.range g).Countable := hcnt.mono hsub
  have _ : Countable ↥(Set.range g) := hrange_cnt.to_subtype
  exact uncountable_boolSeq (Function.Injective.countable
    (fun a b (hab : Set.rangeFactorization g a = Set.rangeFactorization g b) ↦
      hinj (congrArg Subtype.val hab)))

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2412_01897
