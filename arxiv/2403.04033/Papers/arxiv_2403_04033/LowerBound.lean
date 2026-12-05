module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2403_04033.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for Online Learning with Unknown Constraints

This module formalizes the context-free lower-bound results from Section 4.2 and Appendix B.6 of
Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"*
(`arXiv:2403.04033v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_04033.contextFreeConstraint` and
  `Papers.arxiv_2403_04033.contextFreeLoss`: context-free embeddings with bridges to `safeSet`,
  `pessimisticSet`, `stepTradeoff`, and `constrainedRegret`.
- `Papers.arxiv_2403_04033.indistinguishableClass` and
  `Papers.arxiv_2403_04033.IsNonExpandableSuboptimalSafeSet`: constraint functions agreeing with
  `fStar` on `PStar` and the non-expandable `cStar`-suboptimal safe set predicate.
- `Papers.arxiv_2403_04033.anytimeVersionSpace`,
  `Papers.arxiv_2403_04033.anytimeCandidateClass`,
  `Papers.arxiv_2403_04033.exists_nonExpandableSuboptimalSafeSet_of_liminf_stepTradeoff`, and
  `Papers.arxiv_2403_04033.exists_nonExpandableSuboptimalSafeSet_of_tendsto_stepTradeoff`:
  nested anytime version spaces and existence of a non-expandable safe superset.
- `Papers.arxiv_2403_04033.causalHistory`, `Papers.arxiv_2403_04033.causalAction`,
  `Papers.arxiv_2403_04033.prob_trajectory_eq_of_eq_on_set`,
  `Papers.arxiv_2403_04033.prob_regret_eq_one_of_almostSure_safe`, and
  `Papers.arxiv_2403_04033.le_prob_regret_of_finset_cover_safe`: causal learner trajectories,
  restricted trajectory-law invariance, and almost-sure / high-probability regret lower bounds.
- `Papers.arxiv_2403_04033.not_isLittleOAtTop_regret_of_almostSure_safe`,
  `Papers.arxiv_2403_04033.not_isLittleOAtTop_regret_of_highProb_safe`, and
  `Papers.arxiv_2403_04033.exists_fin_two_lowerBound_witness`: impossibility of `o(T)` regret and
  concrete finite-action witnesses inhabiting all hypotheses jointly.

## Source correspondence

- `sec_main_results.tex` (`\label{sec:main_results}`, Section 4.2, Lemma `\label{lem:lb2}`,
  Proposition `\label{prop:lb1}`, and the concluding theorem) and `sec_appendix.tex` (Appendix B.6).

## Formalization Notes

- In `\label{lem:lb2}`, finite eluder dimension alone does not force `⋃_t P_t` to be non-expandable
  for infinite `F`; assuming `F.Finite` yields finite-time stabilization of the nested confidence
  sets and finite eluder dimension at all scales.
- In `\label{prop:lb1}`, for fixed `δ > 0`, a learner may spread violation mass across `m` actions
  outside `PStar`, giving probability at least `1 - m * δ` (and `1` at `δ = 0`), which precludes
  `o(T)` regret across arbitrary `δ ∈ (0, 1)`.
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory

/-! ### Context-Free Embeddings and Bridges to Shared Definitions -/

/-- Context-free embedding of an action constraint `f : A → ℝ` as a function on `A × Unit`. -/
def contextFreeConstraint {A : Type*} (f : A → ℝ) : A × Unit → ℝ := fun p ↦ f p.1

/-- Definitional expansion of `contextFreeConstraint`. -/
theorem contextFreeConstraint_def {A : Type*} (f : A → ℝ) :
    contextFreeConstraint f = fun p ↦ f p.1 := by rfl

@[simp]
theorem contextFreeConstraint_apply {A : Type*} (f : A → ℝ) (a : A) (u : Unit) :
    contextFreeConstraint f (a, u) = f a := by rfl

/-- `contextFreeConstraint` is injective on `A → ℝ`. -/
theorem contextFreeConstraint_injective {A : Type*} :
    Function.Injective (contextFreeConstraint (A := A)) :=
  fun _ _ hfg ↦ funext fun a ↦ congr_fun hfg (a, ())

/-- Context-free embedding of a fixed loss function `ℓ : A → ℝ` on `X = Unit`, `Y = Unit`. -/
def contextFreeLoss {A : Type*} (ℓ : A → ℝ) : A → Unit → Unit → ℝ := fun a _ _ ↦ ℓ a

/-- Definitional expansion of `contextFreeLoss`. -/
theorem contextFreeLoss_def {A : Type*} (ℓ : A → ℝ) :
    contextFreeLoss ℓ = fun a _ _ ↦ ℓ a := by rfl

@[simp]
theorem contextFreeLoss_apply {A : Type*} (ℓ : A → ℝ) (a : A) (x y : Unit) :
    contextFreeLoss ℓ a x y = ℓ a := by rfl

/-- Characterization of `safeSet` under `contextFreeConstraint`. -/
theorem safeSet_contextFreeConstraint {A : Type*} (A_set : Set A) (fStar : A → ℝ) :
    safeSet A_set (contextFreeConstraint fStar) () = {a ∈ A_set | fStar a ≤ 0} := by ext a; simp

/-- Characterization of `pessimisticSet` under `contextFreeConstraint '' G`. -/
theorem pessimisticSet_image_contextFreeConstraint {A : Type*} (A_set : Set A)
    (G : Set (A → ℝ)) :
    pessimisticSet A_set (contextFreeConstraint '' G) () = {a ∈ A_set | ∀ f ∈ G, f a ≤ 0} := by
  ext a; simp

/-- Pointwise function-class width is preserved by `contextFreeConstraint`. -/
theorem classWidth_image_contextFreeConstraint {A : Type*} (G : Set (A → ℝ)) (a : A) :
    ProbabilityTheory.classWidth (contextFreeConstraint '' G) (a, ()) =
      ProbabilityTheory.classWidth G a := by
  rw [ProbabilityTheory.classWidth_def, ProbabilityTheory.classWidth_def]; congr 1; ext r; simp

/-- In the context-free fixed-loss setting, `stepTradeoff` simplifies to the expected-loss
difference minus `κ` times expected width. -/
theorem stepTradeoff_contextFree {A : Type*} [MeasurableSpace A] (ℓ : A → ℝ) (κ : ℝ)
    (pTilde p : Measure A) (G : Set (A → ℝ)) :
    stepTradeoff (contextFreeLoss ℓ) κ pTilde p (contextFreeConstraint '' G) () =
      ((∫ a, ℓ a ∂p) - (∫ a, ℓ a ∂pTilde)) -
        κ * (∫ a, ProbabilityTheory.classWidth G a ∂p) := by
  rw [stepTradeoff_def]
  have hrange : (Set.range fun y : Unit ↦
      (∫ a, contextFreeLoss ℓ a () y ∂p) - (∫ a, contextFreeLoss ℓ a () y ∂pTilde)) =
      {(∫ a, ℓ a ∂p) - (∫ a, ℓ a ∂pTilde)} := by ext r; simp
  rw [hrange, csSup_singleton]; simp only [classWidth_image_contextFreeConstraint]

private lemma sInf_const_mul_image {A : Type*} {S : Set A} {ℓ : A → ℝ} {c : ℝ}
    (hc : 0 < c) (hne : S.Nonempty) (hbdd : BddBelow (ℓ '' S)) :
    sInf ((fun a ↦ c * ℓ a) '' S) = c * sInf (ℓ '' S) := by
  obtain ⟨L, hL⟩ := hbdd
  have hbdd_mul : BddBelow ((fun a ↦ c * ℓ a) '' S) :=
    ⟨c * L, by rintro _ ⟨a, ha, rfl⟩; exact mul_le_mul_of_nonneg_left (hL ⟨a, ha, rfl⟩) hc.le⟩
  refine le_antisymm ?_ (le_csInf (hne.image _) (by
    rintro _ ⟨a, ha, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le ⟨L, hL⟩ ⟨a, ha, rfl⟩) hc.le))
  have hle : sInf ((fun a ↦ c * ℓ a) '' S) / c ≤ sInf (ℓ '' S) :=
    le_csInf (hne.image ℓ) (by
      rintro _ ⟨a, ha, rfl⟩
      exact (div_le_iff₀ hc).mpr (by linarith [csInf_le hbdd_mul ⟨a, ha, rfl⟩]))
  linarith [(div_le_iff₀ hc).mp hle]

/-- For `0 < T`, nonempty safe set, and bounded-below `ℓ`, `bestSafeLoss` in the context-free
setting equals `T * sInf (ℓ '' {a ∈ A_set | fStar a ≤ 0})`. -/
theorem bestSafeLoss_contextFree {A : Type*} {A_set : Set A} {ℓ fStar : A → ℝ} {T : ℕ}
    (hT : 0 < T) (hne : {a ∈ A_set | fStar a ≤ 0}.Nonempty)
    (hbdd : BddBelow (ℓ '' {a ∈ A_set | fStar a ≤ 0})) :
    bestSafeLoss A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
      (fun _ ↦ ()) (fun _ ↦ ()) = (T : ℝ) * sInf (ℓ '' {a ∈ A_set | fStar a ≤ 0}) := by
  rw [bestSafeLoss_def]
  have hs : hindsightSafeSet A_set (contextFreeConstraint fStar) T (fun _ ↦ ()) =
      {a ∈ A_set | fStar a ≤ 0} := by
    ext a; simp only [mem_hindsightSafeSet_iff, contextFreeConstraint_apply, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, h 0 hT⟩, fun ⟨ha, h⟩ ↦ ⟨ha, fun _ _ ↦ h⟩⟩
  have himg : ((fun a ↦ fixedActionLoss (contextFreeLoss ℓ) T a (fun _ ↦ ()) (fun _ ↦ ())) ''
      {a ∈ A_set | fStar a ≤ 0}) =
      ((fun a ↦ (T : ℝ) * ℓ a) '' {a ∈ A_set | fStar a ≤ 0}) := by ext r; simp [fixedActionLoss_def]
  rw [hs, himg]; exact sInf_const_mul_image (Nat.cast_pos.mpr hT) hne hbdd

/-- Explicit formula for `constrainedRegret` in the context-free fixed-loss setting for `0 < T`. -/
theorem constrainedRegret_contextFree {A : Type*} {A_set : Set A} {ℓ fStar : A → ℝ} {T : ℕ}
    (a : ℕ → A) (hT : 0 < T) (hne : {a ∈ A_set | fStar a ≤ 0}.Nonempty)
    (hbdd : BddBelow (ℓ '' {a ∈ A_set | fStar a ≤ 0})) :
    constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T a
      (fun _ ↦ ()) (fun _ ↦ ()) =
      (∑ t ∈ Finset.range T, ℓ (a t)) - (T : ℝ) * sInf (ℓ '' {a ∈ A_set | fStar a ≤ 0}) := by
  rw [constrainedRegret_def, cumLoss_def, bestSafeLoss_contextFree hT hne hbdd]; simp

private lemma constrainedRegret_zero_contextFree {A : Type*} (A_set : Set A) (ℓ fStar : A → ℝ)
    (a : ℕ → A) : constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) 0 a
      (fun _ ↦ ()) (fun _ ↦ ()) = 0 := by
  rw [constrainedRegret_def, cumLoss_zero, zero_sub, bestSafeLoss_def, hindsightSafeSet_zero]
  rcases Set.eq_empty_or_nonempty A_set with rfl | ⟨a₀, ha₀⟩
  · simp
  · have heq : ((fun a' ↦ fixedActionLoss (contextFreeLoss ℓ) 0 a' (fun _ ↦ ()) (fun _ ↦ ())) ''
        A_set) = {0} := Set.Subset.antisymm (by rintro _ ⟨_, _, rfl⟩; simp)
          (by rintro _ rfl; exact ⟨a₀, ha₀, by simp⟩)
    rw [heq, csInf_singleton, neg_zero]

/-! ### Indistinguishable Function Class and Non-Expandable Suboptimal Safe Sets -/

/-- The subset of functions in `F` that agree pointwise with `fStar` on `PStar`. -/
def indistinguishableClass {A : Type*} (F : Set (A → ℝ)) (fStar : A → ℝ) (PStar : Set A) :
    Set (A → ℝ) := {f ∈ F | ∀ a ∈ PStar, f a = fStar a}

/-- Definitional expansion of `indistinguishableClass`. -/
theorem indistinguishableClass_def {A : Type*} (F : Set (A → ℝ)) (fStar : A → ℝ) (PStar : Set A) :
    indistinguishableClass F fStar PStar = {f ∈ F | ∀ a ∈ PStar, f a = fStar a} := by rfl

@[simp]
theorem mem_indistinguishableClass_iff {A : Type*} {F : Set (A → ℝ)} {fStar : A → ℝ}
    {PStar : Set A} {f : A → ℝ} :
    f ∈ indistinguishableClass F fStar PStar ↔ f ∈ F ∧ ∀ a ∈ PStar, f a = fStar a := by rfl

/-- `indistinguishableClass F fStar PStar` is contained in `F`. -/
theorem indistinguishableClass_subset {A : Type*} (F : Set (A → ℝ)) (fStar : A → ℝ)
    (PStar : Set A) : indistinguishableClass F fStar PStar ⊆ F := fun _ hf ↦ hf.1

/-- Whenever `fStar ∈ F`, `fStar` belongs to `indistinguishableClass F fStar PStar`. -/
theorem self_mem_indistinguishableClass {A : Type*} {F : Set (A → ℝ)} {fStar : A → ℝ}
    (hfStar : fStar ∈ F) (PStar : Set A) : fStar ∈ indistinguishableClass F fStar PStar :=
  ⟨hfStar, fun _ _ ↦ rfl⟩

/-- When `A₀ ⊆ PStar` and `fStar ≤ 0` on `A₀`, restricting `F` to functions safe on `A₀` leaves
`indistinguishableClass` unchanged. -/
theorem indistinguishableClass_initialSafe_eq {A : Type*} {F : Set (A → ℝ)} {A₀ PStar : Set A}
    {fStar : A → ℝ} (hsub : A₀ ⊆ PStar) (hsafe : ∀ a₀ ∈ A₀, fStar a₀ ≤ 0) :
    indistinguishableClass {f ∈ F | ∀ a₀ ∈ A₀, f a₀ ≤ 0} fStar PStar =
      indistinguishableClass F fStar PStar := by
  ext f; simp only [mem_indistinguishableClass_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hf, _⟩, heq⟩ ↦ ⟨hf, heq⟩,
    fun ⟨hf, heq⟩ ↦ ⟨⟨hf, fun a₀ ha₀ ↦ heq a₀ (hsub ha₀) ▸ hsafe a₀ ha₀⟩, heq⟩⟩

/-- A nonempty subset `PStar ⊆ A_set` is a non-expandable `cStar`-suboptimal safe set when every
action in `PStar` satisfies `fStar a ≤ 0`, every action in `A_set \ PStar` violates the constraint
under some function in `indistinguishableClass F fStar PStar`, `ℓ` is bounded below on the safe
set, and `cStar ≤ sInf (ℓ '' PStar) - sInf (ℓ '' {a ∈ A_set | fStar a ≤ 0})`. -/
def IsNonExpandableSuboptimalSafeSet {A : Type*} (A_set : Set A) (F : Set (A → ℝ))
    (fStar ℓ : A → ℝ) (cStar : ℝ) (PStar : Set A) : Prop :=
  PStar.Nonempty ∧ PStar ⊆ A_set ∧ (∀ a ∈ PStar, fStar a ≤ 0) ∧
    BddBelow (ℓ '' {a ∈ A_set | fStar a ≤ 0}) ∧
    (∀ a ∈ A_set \ PStar, ∃ f ∈ indistinguishableClass F fStar PStar, 0 < f a) ∧
    cStar ≤ sInf (ℓ '' PStar) - sInf (ℓ '' {a ∈ A_set | fStar a ≤ 0})

/-- Definitional expansion of `IsNonExpandableSuboptimalSafeSet`. -/
theorem isNonExpandableSuboptimalSafeSet_def {A : Type*} (A_set : Set A) (F : Set (A → ℝ))
    (fStar ℓ : A → ℝ) (cStar : ℝ) (PStar : Set A) :
    IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ cStar PStar =
      (PStar.Nonempty ∧ PStar ⊆ A_set ∧ (∀ a ∈ PStar, fStar a ≤ 0) ∧
        BddBelow (ℓ '' {a ∈ A_set | fStar a ≤ 0}) ∧
        (∀ a ∈ A_set \ PStar, ∃ f ∈ indistinguishableClass F fStar PStar, 0 < f a) ∧
        cStar ≤ sInf (ℓ '' PStar) - sInf (ℓ '' {a ∈ A_set | fStar a ≤ 0})) := by rfl

@[simp]
theorem isNonExpandableSuboptimalSafeSet_iff {A : Type*} {A_set : Set A} {F : Set (A → ℝ)}
    {fStar ℓ : A → ℝ} {cStar : ℝ} {PStar : Set A} :
    IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ cStar PStar ↔
      PStar.Nonempty ∧ PStar ⊆ A_set ∧ (∀ a ∈ PStar, fStar a ≤ 0) ∧
        BddBelow (ℓ '' {a ∈ A_set | fStar a ≤ 0}) ∧
        (∀ a ∈ A_set \ PStar, ∃ f ∈ indistinguishableClass F fStar PStar, 0 < f a) ∧
        cStar ≤ sInf (ℓ '' PStar) - sInf (ℓ '' {a ∈ A_set | fStar a ≤ 0}) := by rfl

/-- Equivalence of `IsNonExpandableSuboptimalSafeSet` over `F` and `{f ∈ F | ∀ a₀ ∈ A₀, f a₀ ≤ 0}`
whenever `A₀ ⊆ PStar`. -/
theorem isNonExpandableSuboptimalSafeSet_initialSafe_iff {A : Type*} {A_set A₀ PStar : Set A}
    {F : Set (A → ℝ)} {fStar ℓ : A → ℝ} {cStar : ℝ} (hsub : A₀ ⊆ PStar) :
    IsNonExpandableSuboptimalSafeSet A_set {f ∈ F | ∀ a₀ ∈ A₀, f a₀ ≤ 0} fStar ℓ cStar PStar ↔
      IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ cStar PStar := by
  by_cases hsafe : ∀ a ∈ PStar, fStar a ≤ 0
  · simp only [isNonExpandableSuboptimalSafeSet_iff,
      indistinguishableClass_initialSafe_eq hsub fun a₀ ha₀ ↦ hsafe a₀ (hsub ha₀)]
  · simp [isNonExpandableSuboptimalSafeSet_iff, hsafe]

/-- Any trajectory remaining inside a `cStar`-suboptimal safe set `PStar` for all `t < T` incurs
context-free `constrainedRegret` at least `T * cStar`. -/
theorem le_constrainedRegret_of_mem_nonExpandableSuboptimalSafeSet {A : Type*}
    {A_set PStar : Set A} {F : Set (A → ℝ)} {fStar ℓ : A → ℝ} {cStar : ℝ}
    (hP : IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ cStar PStar) {T : ℕ} {a : ℕ → A}
    (ha : ∀ t < T, a t ∈ PStar) :
    (T : ℝ) * cStar ≤ constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T a
      (fun _ ↦ ()) (fun _ ↦ ()) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [constrainedRegret_zero_contextFree]
  · obtain ⟨hneP, hsubP, hsafeP, hbdd, _, hgap⟩ := isNonExpandableSuboptimalSafeSet_iff.mp hP
    have hP_safe : PStar ⊆ {a' ∈ A_set | fStar a' ≤ 0} := fun a' ha' ↦ ⟨hsubP ha', hsafeP a' ha'⟩
    rw [constrainedRegret_contextFree a hT (hneP.mono hP_safe) hbdd]
    have hsum : (T : ℝ) * sInf (ℓ '' PStar) ≤ ∑ t ∈ Finset.range T, ℓ (a t) := by
      calc (T : ℝ) * sInf (ℓ '' PStar) = ∑ _ ∈ Finset.range T, sInf (ℓ '' PStar) := by simp
        _ ≤ ∑ t ∈ Finset.range T, ℓ (a t) := Finset.sum_le_sum fun t ht ↦
          csInf_le (hbdd.mono (Set.image_mono hP_safe)) ⟨a t, ha t (Finset.mem_range.mp ht), rfl⟩
    linarith [mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg T)]

/-! ### Anytime Nested Version Spaces and Existence of a Non-Expandable Safe Set -/

/-- Nested anytime squared-error version space at round `t`, consisting of all `f ∈ F₀` whose
cumulative squared error over `u < s` is at most `φ s` for every `s ≤ t`. -/
def anytimeVersionSpace {A : Type*} (F₀ : Set (A → ℝ)) (a : ℕ → A) (zHat φ : ℕ → ℝ) (t : ℕ) :
    Set (A → ℝ) := {f ∈ F₀ | ∀ s ≤ t, ∑ u ∈ Finset.range s, (f (a u) - zHat u) ^ 2 ≤ φ s}

/-- Definitional expansion of `anytimeVersionSpace`. -/
theorem anytimeVersionSpace_def {A : Type*} (F₀ : Set (A → ℝ)) (a : ℕ → A) (zHat φ : ℕ → ℝ)
    (t : ℕ) : anytimeVersionSpace F₀ a zHat φ t =
      {f ∈ F₀ | ∀ s ≤ t, ∑ u ∈ Finset.range s, (f (a u) - zHat u) ^ 2 ≤ φ s} := by rfl

@[simp]
theorem mem_anytimeVersionSpace_iff {A : Type*} {F₀ : Set (A → ℝ)} {a : ℕ → A} {zHat φ : ℕ → ℝ}
    {t : ℕ} {f : A → ℝ} : f ∈ anytimeVersionSpace F₀ a zHat φ t ↔
      f ∈ F₀ ∧ ∀ s ≤ t, ∑ u ∈ Finset.range s, (f (a u) - zHat u) ^ 2 ≤ φ s := by rfl

/-- `anytimeVersionSpace` is always contained in `F₀`. -/
theorem anytimeVersionSpace_subset {A : Type*} (F₀ : Set (A → ℝ)) (a : ℕ → A) (zHat φ : ℕ → ℝ)
    (t : ℕ) : anytimeVersionSpace F₀ a zHat φ t ⊆ F₀ := fun _ hf ↦ hf.1

/-- `anytimeVersionSpace` shrinks monotonically with `t`. -/
theorem anytimeVersionSpace_antitone {A : Type*} (F₀ : Set (A → ℝ)) (a : ℕ → A) (zHat φ : ℕ → ℝ)
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    anytimeVersionSpace F₀ a zHat φ t₂ ⊆ anytimeVersionSpace F₀ a zHat φ t₁ :=
  fun _ ⟨hf₀, hle⟩ ↦ ⟨hf₀, fun s hs ↦ hle s (hs.trans h)⟩

/-- Any `fStar ∈ F₀` satisfying the anytime squared-error bound belongs to `anytimeVersionSpace` on
every round `t`. -/
theorem mem_anytimeVersionSpace_of_sq_err_le {A : Type*} {F₀ : Set (A → ℝ)} {a : ℕ → A}
    {zHat φ : ℕ → ℝ} {fStar : A → ℝ} (hfStar : fStar ∈ F₀)
    (herr : ∀ s, ∑ u ∈ Finset.range s, (zHat u - fStar (a u)) ^ 2 ≤ φ s) (t : ℕ) :
    fStar ∈ anytimeVersionSpace F₀ a zHat φ t :=
  ⟨hfStar, fun s _ ↦ (Finset.sum_congr rfl fun _ _ ↦ by ring).trans_le (herr s)⟩

/-- For `t ≤ T`, `anytimeVersionSpace` at round `t` is contained in `sqConfidenceSet` with
threshold `(Finset.Iic T).sup' Finset.nonempty_Iic φ`. -/
theorem anytimeVersionSpace_subset_sqConfidenceSet {A : Type*} (F₀ : Set (A → ℝ)) (a : ℕ → A)
    (zHat φ : ℕ → ℝ) {t T : ℕ} (ht : t ≤ T) :
    anytimeVersionSpace F₀ a zHat φ t ⊆
      ProbabilityTheory.sqConfidenceSet F₀ a zHat ((Finset.Iic T).sup' Finset.nonempty_Iic φ) t :=
  fun _ ⟨hf₀, hle⟩ ↦ ProbabilityTheory.mem_sqConfidenceSet_iff.mpr
    ⟨hf₀, (hle t le_rfl).trans (Finset.le_sup' φ (Finset.mem_Iic.mpr ht))⟩

/-- Context-free candidate constraint class at round `t` along trajectory `a` under causal
regression predictor `zHat` and error schedule `φ`, lifted to `A × Unit → ℝ`. -/
def anytimeCandidateClass {A : Type*} (F : Set (A → ℝ)) (A₀ : Set A) (zHat : List A → ℝ)
    (φ : ℕ → ℝ) (a : ℕ → A) (t : ℕ) : Set (A × Unit → ℝ) :=
  contextFreeConstraint '' anytimeVersionSpace {f ∈ F | ∀ a₀ ∈ A₀, f a₀ ≤ 0} a
    (fun u ↦ zHat (List.ofFn fun i : Fin (u + 1) ↦ a i.1)) φ t

/-- Definitional expansion of `anytimeCandidateClass`. -/
theorem anytimeCandidateClass_def {A : Type*} (F : Set (A → ℝ)) (A₀ : Set A) (zHat : List A → ℝ)
    (φ : ℕ → ℝ) (a : ℕ → A) (t : ℕ) : anytimeCandidateClass F A₀ zHat φ a t =
      contextFreeConstraint '' anytimeVersionSpace {f ∈ F | ∀ a₀ ∈ A₀, f a₀ ≤ 0} a
        (fun u ↦ zHat (List.ofFn fun i : Fin (u + 1) ↦ a i.1)) φ t := by rfl

private lemma isLittleOAtTop_sup_Iic {φ : ℕ → ℝ} (hφ : IsLittleOAtTop φ (fun T ↦ (T : ℝ))) :
    IsLittleOAtTop (fun T ↦ (Finset.Iic T).sup' Finset.nonempty_Iic φ) (fun T ↦ (T : ℝ)) := by
  rw [isLittleOAtTop_iff] at hφ ⊢; intro c hc
  obtain ⟨N₁, hN₁⟩ := hφ (c / 2) (by positivity)
  let M : ℝ := (Finset.Iic N₁).sup' Finset.nonempty_Iic φ
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max M 0 / c)
  refine ⟨max N₁ (N₂ + 1), fun T hT ↦ (Finset.sup'_le_iff Finset.nonempty_Iic _).mpr fun s hs ↦ ?_⟩
  have hTN₂ : N₂ < T := lt_of_lt_of_le (Nat.lt_succ_self N₂) ((le_max_right _ _).trans hT)
  have hsT : (s : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (Finset.mem_Iic.mp hs)
  by_cases hsN : s ≤ N₁
  · have hMs := (Finset.le_sup' φ (Finset.mem_Iic.mpr hsN)).trans (le_max_left M 0)
    linarith [(div_lt_iff₀ hc).mp (hN₂.trans (Nat.cast_lt.mpr hTN₂))]
  · push Not at hsN; nlinarith [hN₁ s hsN.le]

private lemma isLittleOAtTop_harmonicSum :
    IsLittleOAtTop (fun T ↦ ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1)) (fun T ↦ (T : ℝ)) := by
  rw [isLittleOAtTop_iff]; intro c hc
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / c)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (N₁ : ℝ) / c)
  refine ⟨max N₁ (N₂ + 1), fun T hT ↦ ?_⟩
  have hTN₁ : N₁ ≤ T := (le_max_left _ _).trans hT
  have hTN₂ : N₂ < T := lt_of_lt_of_le (Nat.lt_succ_self N₂) ((le_max_right _ _).trans hT)
  have hsub : Finset.range N₁ = (Finset.range T).filter (fun t ↦ ¬ N₁ ≤ t) := by
    ext t; simp only [Finset.mem_range, Finset.mem_filter]; omega
  have hsplit : (∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1)) =
      (∑ t ∈ Finset.range N₁, (1 : ℝ) / ((t : ℝ) + 1)) +
        ∑ t ∈ (Finset.range T).filter (fun t ↦ N₁ ≤ t), (1 : ℝ) / ((t : ℝ) + 1) := by
    rw [hsub, add_comm, Finset.sum_filter_add_sum_filter_not]
  have hhead : (∑ t ∈ Finset.range N₁, (1 : ℝ) / ((t : ℝ) + 1)) ≤ (N₁ : ℝ) :=
    (Finset.sum_le_sum fun t _ ↦ div_le_one_of_le₀
      (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by positivity)).trans_eq (by simp)
  have htail : (∑ t ∈ (Finset.range T).filter (fun t ↦ N₁ ≤ t), (1 : ℝ) / ((t : ℝ) + 1)) ≤
      (c / 2) * (T : ℝ) := by
    calc _ ≤ ∑ _ ∈ (Finset.range T).filter (fun t ↦ N₁ ≤ t), c / 2 :=
          Finset.sum_le_sum fun t ht ↦ (div_le_iff₀ (by positivity)).mpr <| by
            have htN : (N₁ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Finset.mem_filter.mp ht).2
            linarith [(div_lt_iff₀ hc).mp (by linarith : 2 / c < (t : ℝ) + 1)]
      _ ≤ ∑ _ ∈ Finset.range T, c / 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (c / 2) * (T : ℝ) := by simp [mul_comm]
  linarith [(div_lt_iff₀ hc).mp (hN₂.trans (Nat.cast_lt.mpr hTN₂))]

private lemma exists_stabilize_of_finite_antitone {α : Type*} {F : Set α} (hF : F.Finite)
    {F_seq : ℕ → Set α} (hsub : ∀ t, F_seq t ⊆ F)
    (hanti : ∀ {t₁ t₂}, t₁ ≤ t₂ → F_seq t₂ ⊆ F_seq t₁) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, F_seq t = ⋂ s, F_seq s := by
  classical
  have hdiff_fin : (F \ ⋂ s, F_seq s).Finite := hF.subset Set.sdiff_subset
  choose s_fn hs_fn using fun f (hf : f ∈ hdiff_fin.toFinset) ↦ show ∃ s, f ∉ F_seq s by
    simpa only [Set.mem_iInter, not_forall] using (hdiff_fin.mem_toFinset.mp hf).2
  refine ⟨hdiff_fin.toFinset.attach.sup fun x ↦ s_fn x.1 x.2,
    fun t ht ↦ Set.Subset.antisymm (fun f hft ↦ Set.mem_iInter.mpr fun s ↦ ?_)
      (Set.iInter_subset F_seq t)⟩
  by_contra hnot_s
  have hmem : f ∈ hdiff_fin.toFinset :=
    hdiff_fin.mem_toFinset.mpr ⟨hsub t hft, fun hall ↦ hnot_s (Set.mem_iInter.mp hall s)⟩
  exact hs_fn f hmem <| hanti ((Finset.le_sup (f := fun x : {g // g ∈ hdiff_fin.toFinset} ↦
    s_fn x.1 x.2) (Finset.mem_attach _ ⟨f, hmem⟩)).trans ht) hft

private lemma exists_closedLoop_actionSeq {A : Type*} (dflt : A) (A_set : Set A)
    (F : Set (A → ℝ)) (A₀ : Set A) (zHat : List A → ℝ) (φ : ℕ → ℝ)
    (act : Set A → Set (A × Unit → ℝ) → A) :
    ∃ a : ℕ → A, ∀ t : ℕ,
      a t = act (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
        (anytimeCandidateClass F A₀ zHat φ a t) := by
  let step : (t : ℕ) → ((u : ℕ) → u < t → A) → A := fun t rec ↦
    let G := anytimeCandidateClass F A₀ zHat φ (fun u ↦ if hu : u < t then rec u hu else dflt) t
    act (pessimisticSet A_set G ()) G
  let a : ℕ → A := WellFounded.fix Nat.lt_wfRel.wf step
  refine ⟨a, fun t ↦ ?_⟩
  have ha_eq : a t = step t (fun u _ ↦ a u) := WellFounded.fix_eq Nat.lt_wfRel.wf step t
  rw [ha_eq]
  let aPre : ℕ → A := fun u ↦ if u < t then a u else dflt
  have hG_eq : anytimeCandidateClass F A₀ zHat φ aPre t =
      anytimeCandidateClass F A₀ zHat φ a t := by
    rw [anytimeCandidateClass_def, anytimeCandidateClass_def]
    congr 1; ext f; simp only [mem_anytimeVersionSpace_iff]
    refine and_congr_right fun _ ↦ forall₂_congr fun s hs ↦ ?_
    rw [show (∑ u ∈ Finset.range s,
        (f (aPre u) - zHat (List.ofFn fun i : Fin (u + 1) ↦ aPre i.1)) ^ 2) =
        ∑ u ∈ Finset.range s, (f (a u) - zHat (List.ofFn fun i : Fin (u + 1) ↦ a i.1)) ^ 2 from
      Finset.sum_congr rfl fun u hu ↦ by
        have hut : u < t := lt_of_lt_of_le (Finset.mem_range.mp hu) hs
        have h2 : (List.ofFn fun i : Fin (u + 1) ↦ aPre i.1) =
            List.ofFn fun i : Fin (u + 1) ↦ a i.1 :=
          congrArg List.ofFn (funext fun i ↦ by simp [aPre, lt_of_lt_of_le i.2 hut])
        rw [show aPre u = a u by simp [aPre, hut], h2]]
  change act (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ aPre t) ())
    (anytimeCandidateClass F A₀ zHat φ aPre t) = _
  rw [hG_eq]

private lemma bddAbove_diff_of_finite {U : Type*} {G : Set (U → ℝ)} (hG : G.Finite) (u : U) :
    BddAbove {r : ℝ | ∃ f ∈ G, ∃ f' ∈ G, r = f u - f' u} := by
  refine ((hG.prod hG).image (fun p : (U → ℝ) × (U → ℝ) ↦ p.1 u - p.2 u)).bddAbove.mono ?_
  rintro r ⟨f, hf, f', hf', rfl⟩; exact ⟨(f, f'), ⟨hf, hf'⟩, rfl⟩

/-- **Existence of a non-expandable `cStar`-suboptimal safe set**: if `F` is finite, `A₀` is a
nonempty safe initial subset of `A_set`, `ℓ` attains the optimal safe loss on all unsafe actions in
`A_set`, the causal regression predictor `zHat` achieves anytime squared error `φ(T) = o(T)`, and
every valid mapping `M` paired with an `o(T)`-regret online learning oracle incurs asymptotic
average `stepTradeoff` at least `cStar > 0` at `κ ≥ 0`, then there exists `PStar ⊇ A₀` satisfying
`IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ cStar PStar` whose actions are all strictly
suboptimal relative to the best safe action. -/
theorem exists_nonExpandableSuboptimalSafeSet_of_liminf_stepTradeoff
    {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] {A_set A₀ : Set A}
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) {F : Set (A → ℝ)} (hF_fin : F.Finite)
    {fStar : A → ℝ} (hfStar_mem : fStar ∈ F) (hfStar_init : ∀ a₀ ∈ A₀, fStar a₀ ≤ 0)
    {ℓ : A → ℝ} (hbdd_ℓ : BddBelow (ℓ '' {a ∈ A_set | fStar a ≤ 0}))
    (hℓ_unsafe : ∀ a ∈ A_set, 0 < fStar a → ℓ a = sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0}))
    {zHat : List A → ℝ} {φ : ℕ → ℝ} (hφ_nn : ∀ T, 0 ≤ φ T)
    (hφ_o : IsLittleOAtTop φ (fun T ↦ (T : ℝ)))
    (horacleOR : ∀ a : ℕ → A, (∀ t, a t ∈ A_set) → ∀ T,
      ∑ s ∈ Finset.range T, (zHat (List.ofFn fun i : Fin (s + 1) ↦ a i.1) - fStar (a s)) ^ 2 ≤ φ T)
    {cStar κ : ℝ} (hcStar : 0 < cStar) (hκ : 0 ≤ κ)
    (hlim : ∀ (M : Measure A → Set A → Set (A × Unit → ℝ) → Measure A),
      (∀ pTilde P G, P.Nonempty → IsSupportedProbMeasure (M pTilde P G) P) →
      ∀ (a : ℕ → A) (pTilde : ℕ → Measure A) (regOL : ℕ → ℝ),
        (∀ t, IsSupportedProbMeasure (pTilde t)
          (optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) →
        (∀ t, ∀ S : Set A, MeasurableSet S → IsSupportedProbMeasure (M (pTilde t)
          (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
          (anytimeCandidateClass F A₀ zHat φ a t)) S → a t ∈ S) →
        IsLittleOAtTop regOL (fun T ↦ (T : ℝ)) →
        (∀ T, (∑ t ∈ Finset.range T, ∫ a', ℓ a' ∂(pTilde t)) -
            sInf ((fun a' ↦ ∑ _ ∈ Finset.range T, ℓ a') ''
              (⋂ t ∈ Finset.range T,
                optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) ≤ regOL T) →
        ∀ c < cStar, ∀ᶠ (T : ℕ) in Filter.atTop, c ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          stepTradeoff (contextFreeLoss ℓ) κ (pTilde t)
            (M (pTilde t) (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
              (anytimeCandidateClass F A₀ zHat φ a t))
            (anytimeCandidateClass F A₀ zHat φ a t) ()) :
    ∃ PStar : Set A, A₀ ⊆ PStar ∧ IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ cStar PStar ∧
      ∀ a ∈ PStar, sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0}) < ℓ a := by
  classical
  let F₀ : Set (A → ℝ) := {f ∈ F | ∀ a₀ ∈ A₀, f a₀ ≤ 0}
  have hF₀_fin : F₀.Finite := hF_fin.subset fun _ hf ↦ hf.1
  let opt : ℝ := sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0})
  have hℓ_ge_opt : ∀ a ∈ A_set, opt ≤ ℓ a := fun a ha ↦ by
    by_cases hs : fStar a ≤ 0
    · exact csInf_le hbdd_ℓ ⟨a, ⟨ha, hs⟩, rfl⟩
    · push Not at hs; exact (hℓ_unsafe a ha hs).symm.le
  have hbdd_A : BddBelow (ℓ '' A_set) := ⟨opt, by rintro _ ⟨a, ha, rfl⟩; exact hℓ_ge_opt a ha⟩
  have hBranch1 : ∀ (P : Set A), P.Nonempty → sInf (ℓ '' P) < opt + cStar →
      ∃ a ∈ P, ℓ a < opt + cStar := fun P hP hsub ↦ by
    obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hP.image ℓ) hsub; exact ⟨a, ha, hlt⟩
  let act : Set A → Set (A × Unit → ℝ) → A := fun P G_lift ↦
    if hP : P.Nonempty then
      if hsub : sInf (ℓ '' P) < opt + cStar then (hBranch1 P hP hsub).choose
      else if hw : ∃ a ∈ P, 0 < ProbabilityTheory.classWidth
          {f ∈ F₀ | contextFreeConstraint f ∈ G_lift} a then hw.choose else hP.some
    else hA₀_ne.some
  have hact_mem : ∀ P G_lift, P.Nonempty → act P G_lift ∈ P := fun P G_lift hP ↦ by
    simp only [act, hP, ↓reduceDIte]; split_ifs with hsub hw
    · exact (hBranch1 P hP hsub).choose_spec.1
    · exact hw.choose_spec.1
    · exact hP.some_mem
  let M : Measure A → Set A → Set (A × Unit → ℝ) → Measure A :=
    fun _ P G_lift ↦ Measure.dirac (act P G_lift)
  obtain ⟨a, ha_step⟩ := exists_closedLoop_actionSeq hA₀_ne.some A_set F A₀ zHat φ act
  let zHatSeq : ℕ → ℝ := fun u ↦ zHat (List.ofFn fun i : Fin (u + 1) ↦ a i.1)
  let F_seq : ℕ → Set (A → ℝ) := fun t ↦ anytimeVersionSpace F₀ a zHatSeq φ t
  let G_seq : ℕ → Set (A × Unit → ℝ) := fun t ↦ anytimeCandidateClass F A₀ zHat φ a t
  let P_seq : ℕ → Set A := fun t ↦ pessimisticSet A_set (G_seq t) ()
  let O_seq : ℕ → Set A := fun t ↦ optimisticSet A_set (G_seq t) ()
  have hG_def : ∀ t, G_seq t = contextFreeConstraint '' F_seq t := fun _ ↦ rfl
  have hA₀_P : ∀ t, A₀ ⊆ P_seq t := fun t a₀ ha₀ ↦ mem_pessimisticSet_iff.mpr
    ⟨hA₀_sub ha₀, by rintro _ ⟨f, hf, rfl⟩; exact (anytimeVersionSpace_subset _ _ _ _ t hf).2 _ ha₀⟩
  have hP_ne : ∀ t, (P_seq t).Nonempty := fun t ↦ hA₀_ne.mono (hA₀_P t)
  have ha_mem_A : ∀ t, a t ∈ A_set := fun t ↦
    pessimisticSet_subset A_set (G_seq t) () (ha_step t ▸ hact_mem (P_seq t) (G_seq t) (hP_ne t))
  have hfStar_mem_seq : ∀ t, fStar ∈ F_seq t :=
    mem_anytimeVersionSpace_of_sq_err_le ⟨hfStar_mem, hfStar_init⟩ (horacleOR a ha_mem_A)
  have hsafe_sub_O : ∀ t, {aStar ∈ A_set | fStar aStar ≤ 0} ⊆ O_seq t := fun t a' ⟨ha'A, ha'S⟩ ↦ by
    have hG_fin : (G_seq t).Finite :=
      (hF₀_fin.subset (anytimeVersionSpace_subset F₀ a zHatSeq φ t)).image contextFreeConstraint
    exact (mem_optimisticSet_finite_iff hG_fin ⟨_, fStar, hfStar_mem_seq t, rfl⟩).mpr
      ⟨ha'A, contextFreeConstraint fStar, ⟨fStar, hfStar_mem_seq t, rfl⟩, ha'S⟩
  have hO_ne : ∀ t, (O_seq t).Nonempty := fun t ↦
    hA₀_ne.mono fun a₀ ha₀ ↦ hsafe_sub_O t ⟨hA₀_sub ha₀, hfStar_init a₀ ha₀⟩
  choose aTilde haTilde_mem haTilde_lt using fun t ↦ show ∃ a' ∈ O_seq t,
      ℓ a' < sInf (ℓ '' O_seq t) + (1 : ℝ) / ((t : ℝ) + 1) by
    obtain ⟨_, ⟨a', ha', rfl⟩, h⟩ := exists_lt_of_csInf_lt ((hO_ne t).image ℓ)
      (lt_add_of_pos_right (sInf (ℓ '' O_seq t)) (by positivity : (0 : ℝ) < 1 / ((t : ℝ) + 1)))
    exact ⟨a', ha', h⟩
  let pTilde : ℕ → Measure A := fun t ↦ Measure.dirac (aTilde t)
  let regOL : ℕ → ℝ := fun T ↦ ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1)
  have hp_seq_compat : ∀ t, ∀ S : Set A, MeasurableSet S →
      IsSupportedProbMeasure (M (pTilde t) (P_seq t) (G_seq t)) S → a t ∈ S := fun t S hS hsupp ↦ by
    have h0 : (Measure.dirac (a t)) Sᶜ = 0 := by
      simpa [M, ha_step t] using (isSupportedProbMeasure_iff.mp hsupp).2
    rw [Measure.dirac_apply' (a t) hS.compl] at h0; by_contra hnot; simp [hnot] at h0
  have hregOL_bound : ∀ T, (∑ t ∈ Finset.range T, ∫ a', ℓ a' ∂(pTilde t)) -
      sInf ((fun a' ↦ ∑ _ ∈ Finset.range T, ℓ a') '' (⋂ t ∈ Finset.range T, O_seq t)) ≤
      regOL T := fun T ↦ by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · obtain ⟨a₀, _⟩ := hA₀_ne; simp only [Finset.range_zero, Finset.sum_empty, zero_sub, regOL]
      rw [show ((fun _ : A ↦ (0 : ℝ)) '' (⋂ t ∈ (∅ : Finset ℕ), O_seq t)) = {0} from
        Set.Subset.antisymm (by rintro _ ⟨_, _, rfl⟩; simp)
          (by rintro _ rfl; exact ⟨a₀, by simp, rfl⟩), csInf_singleton, neg_zero]
    · let I_T : Set A := ⋂ t ∈ Finset.range T, O_seq t
      have hI_ne : I_T.Nonempty := hA₀_ne.mono fun a₀ ha₀ ↦
        Set.mem_iInter₂.mpr fun t _ ↦ hsafe_sub_O t ⟨hA₀_sub ha₀, hfStar_init a₀ ha₀⟩
      have hI_sub_A : I_T ⊆ A_set := fun a' ha' ↦
        optimisticSet_subset A_set (G_seq 0) () (Set.mem_iInter₂.mp ha' 0 (Finset.mem_range.mpr hT))
      rw [show ((fun a' ↦ ∑ _ ∈ Finset.range T, ℓ a') '' I_T) =
          ((fun a' ↦ (T : ℝ) * ℓ a') '' I_T) by ext r; simp,
        sInf_const_mul_image (Nat.cast_pos.mpr hT) hI_ne (hbdd_A.mono (Set.image_mono hI_sub_A))]
      have hsum_le : ∑ t ∈ Finset.range T, ∫ a', ℓ a' ∂(pTilde t) ≤
          (T : ℝ) * sInf (ℓ '' I_T) + regOL T := by
        calc ∑ t ∈ Finset.range T, ∫ a', ℓ a' ∂(pTilde t) = ∑ t ∈ Finset.range T, ℓ (aTilde t) :=
              Finset.sum_congr rfl fun t _ ↦ by simp [pTilde]
          _ ≤ ∑ t ∈ Finset.range T, (sInf (ℓ '' I_T) + (1 : ℝ) / ((t : ℝ) + 1)) :=
              Finset.sum_le_sum fun t ht ↦ (haTilde_lt t).le.trans <| by
                linarith [csInf_le_csInf
                  (hbdd_A.mono (Set.image_mono (optimisticSet_subset A_set (G_seq t) ())))
                  (hI_ne.image ℓ) (Set.image_mono fun a' ha' ↦ Set.mem_iInter₂.mp ha' t ht)]
          _ = (T : ℝ) * sInf (ℓ '' I_T) + regOL T := by rw [Finset.sum_add_distrib]; simp [regOL]
      linarith
  have hlim_inst := hlim M (fun _ P G_lift hP ↦ isSupportedProbMeasure_dirac (hact_mem P G_lift hP))
    a pTilde regOL (fun t ↦ isSupportedProbMeasure_dirac (haTilde_mem t)) hp_seq_compat
    isLittleOAtTop_harmonicSum hregOL_bound
  have hV_le : ∀ t, stepTradeoff (contextFreeLoss ℓ) κ (pTilde t)
      (M (pTilde t) (P_seq t) (G_seq t)) (G_seq t) () ≤ ℓ (a t) - opt := fun t ↦ by
    have hp_eq : M (pTilde t) (P_seq t) (G_seq t) = Measure.dirac (a t) := by
      dsimp [M, P_seq, G_seq]; rw [← ha_step t]
    rw [hp_eq, hG_def t, stepTradeoff_contextFree]; simp only [pTilde, integral_dirac]
    linarith [hℓ_ge_opt (aTilde t) (optimisticSet_subset A_set (G_seq t) () (haTilde_mem t)),
      mul_nonneg hκ (ProbabilityTheory.classWidth_nonneg (F_seq t) (a t))]
  obtain ⟨t₀, ht₀⟩ := exists_stabilize_of_finite_antitone hF_fin
    (fun t ↦ (anytimeVersionSpace_subset F₀ a zHatSeq φ t).trans fun _ hf ↦ hf.1)
    (fun h ↦ anytimeVersionSpace_antitone F₀ a zHatSeq φ h)
  let F_inf : Set (A → ℝ) := ⋂ s, F_seq s
  let PStar : Set A := P_seq t₀
  have hG_eq_inf : ∀ t ≥ t₀, G_seq t = G_seq t₀ := fun t ht ↦ by
    simp only [hG_def, F_seq, ht₀ t ht, ht₀ t₀ le_rfl]
  have hP_eq_PStar : ∀ t ≥ t₀, P_seq t = PStar := fun t ht ↦ by
    simp only [P_seq, PStar, hG_eq_inf t ht]
  have hPStar_ne : PStar.Nonempty := hP_ne t₀
  have hPStar_safe : ∀ a' ∈ PStar, fStar a' ≤ 0 := fun a' ha' ↦
    (mem_pessimisticSet_iff.mp ha').2 (contextFreeConstraint fStar) ⟨fStar, hfStar_mem_seq t₀, rfl⟩
  have hPStar_suboptimal : ¬ sInf (ℓ '' PStar) < opt + cStar := fun hsub ↦ by
    let a_sub : A := (hBranch1 PStar hPStar_ne hsub).choose
    have ha_sub_lt : ℓ a_sub < opt + cStar := (hBranch1 PStar hPStar_ne hsub).choose_spec.2
    have ha_eq_sub : ∀ t ≥ t₀, a t = a_sub := fun t ht ↦ by
      have hs := ha_step t; change a t = act (P_seq t) (G_seq t) at hs
      rw [hs, hP_eq_PStar t ht, hG_eq_inf t ht]; simp only [act, hPStar_ne, hsub, ↓reduceDIte]; rfl
    let δ_gap : ℝ := (opt + cStar - ℓ a_sub) / 3
    have hδ_pos : 0 < δ_gap := by dsimp [δ_gap]; linarith
    let V_fn : ℕ → ℝ := fun t ↦ stepTradeoff (contextFreeLoss ℓ) κ (pTilde t)
      (M (pTilde t) (P_seq t) (G_seq t)) (G_seq t) ()
    let C₀ : ℝ := ∑ t ∈ Finset.range t₀, (V_fn t - (cStar - 3 * δ_gap))
    have hsum_V : ∀ T ≥ t₀, ∑ t ∈ Finset.range T, V_fn t ≤ C₀ + (T : ℝ) * (cStar - 3 * δ_gap) :=
      fun T hT ↦ by
        have hsplit : ∑ t ∈ Finset.range T, (V_fn t - (cStar - 3 * δ_gap)) =
            C₀ + ∑ t ∈ Finset.Ico t₀ T, (V_fn t - (cStar - 3 * δ_gap)) := by
          rw [← Finset.sum_range_add_sum_Ico _ hT]
        have htail_nonpos : ∑ t ∈ Finset.Ico t₀ T, (V_fn t - (cStar - 3 * δ_gap)) ≤ 0 :=
          Finset.sum_nonpos fun t ht ↦ by
            have hv := hV_le t; rw [ha_eq_sub t (Finset.mem_Ico.mp ht).1] at hv
            dsimp [V_fn, δ_gap] at hv ⊢; linarith
        have hlin : ∑ t ∈ Finset.range T, (V_fn t - (cStar - 3 * δ_gap)) =
            (∑ t ∈ Finset.range T, V_fn t) - (T : ℝ) * (cStar - 3 * δ_gap) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim_inst (cStar - δ_gap) (by linarith))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max C₀ 0 / δ_gap)
    let T_bad : ℕ := max N₁ (max (t₀ + 1) (N₂ + 1))
    have hT_t₀ : t₀ ≤ T_bad := by
      have : t₀ + 1 ≤ T_bad := (le_max_left _ _).trans (le_max_right _ _); omega
    have hT_pos : (0 : ℝ) < (T_bad : ℝ) := Nat.cast_pos.mpr <| by
      have : t₀ + 1 ≤ T_bad := (le_max_left _ _).trans (le_max_right _ _); omega
    have hT_N₂ : N₂ < T_bad :=
      lt_of_lt_of_le (Nat.lt_succ_self N₂) ((le_max_right _ _).trans (le_max_right _ _))
    have hlow := hN₁ T_bad (le_max_left _ _)
    have hup := div_le_div_of_nonneg_right (hsum_V T_bad hT_t₀) hT_pos.le
    have hC₀_lt : C₀ / (T_bad : ℝ) < δ_gap := (div_lt_iff₀ hT_pos).mpr <| by
      have h2 := (div_lt_iff₀ hδ_pos).mp (hN₂.trans (Nat.cast_lt.mpr hT_N₂))
      linarith [le_max_left C₀ 0]
    have hdiv_eq : (C₀ + (T_bad : ℝ) * (cStar - 3 * δ_gap)) / (T_bad : ℝ) =
        C₀ / (T_bad : ℝ) + (cStar - 3 * δ_gap) := by field_simp [ne_of_gt hT_pos]
    have hlhs_eq : (1 / (T_bad : ℝ)) * ∑ t ∈ Finset.range T_bad, V_fn t =
        (∑ t ∈ Finset.range T_bad, V_fn t) / (T_bad : ℝ) := one_div_mul_eq_div _ _
    linarith
  have hpreimg_eq : {f ∈ F₀ | contextFreeConstraint f ∈ G_seq t₀} = F_inf := by
    ext f; simp only [hG_def, F_seq, ht₀ t₀ le_rfl, Set.mem_ofPred_eq, Set.mem_image,
      contextFreeConstraint_injective.eq_iff, exists_eq_right]
    exact ⟨fun ⟨_, hf⟩ ↦ hf, fun hf ↦
      ⟨anytimeVersionSpace_subset F₀ a zHatSeq φ t₀ (Set.mem_iInter.mp hf t₀), hf⟩⟩
  have hwidth_zero : ¬ ∃ a' ∈ PStar, 0 < ProbabilityTheory.classWidth F_inf a' := fun hw ↦ by
    have hw' : ∃ a' ∈ PStar,
        0 < ProbabilityTheory.classWidth {f ∈ F₀ | contextFreeConstraint f ∈ G_seq t₀} a' := by
      rwa [hpreimg_eq]
    let a_w : A := hw'.choose
    have ha_w_pos : 0 < ProbabilityTheory.classWidth F_inf a_w := by
      simpa [a_w, hpreimg_eq] using hw'.choose_spec.2
    have ha_eq_w : ∀ t ≥ t₀, a t = a_w := fun t ht ↦ by
      have hs := ha_step t; change a t = act (P_seq t) (G_seq t) at hs
      rw [hs, hP_eq_PStar t ht, hG_eq_inf t ht]
      simp only [act, hPStar_ne, hPStar_suboptimal, hw', ↓reduceDIte]; rfl
    let ε₀ : ℝ := ProbabilityTheory.classWidth F_inf a_w / 2
    have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
    have hdim_fin : ProbabilityTheory.eluderDim F₀ ε₀ ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _)
        (ProbabilityTheory.eluderDim_le_choose_two hF₀_fin hε₀_pos.le)
    let E : ℕ := (ProbabilityTheory.eluderDim F₀ ε₀).toNat
    obtain ⟨N_β, hN_β⟩ := isLittleOAtTop_iff.mp (isLittleOAtTop_sup_Iic hφ_o)
      (ε₀ ^ 2 / (16 * ((E : ℝ) + 1))) (by positivity)
    let T_w : ℕ := max N_β (4 * (t₀ + E + 1))
    have hTw_t₀ : t₀ ≤ T_w := by have : 4 * (t₀ + E + 1) ≤ T_w := le_max_right _ _; omega
    let β_T : ℝ := (Finset.Iic T_w).sup' Finset.nonempty_Iic φ
    have hβ_nn : 0 ≤ β_T :=
      (hφ_nn 0).trans (Finset.le_sup' φ (Finset.mem_Iic.mpr (Nat.zero_le T_w)))
    have hIco_sub : Finset.Ico t₀ T_w ⊆ (Finset.range T_w).filter
        (fun t ↦ ε₀ < ProbabilityTheory.classWidth
          (ProbabilityTheory.sqConfidenceSet F₀ a zHatSeq β_T t) (a t)) := fun t ht ↦ by
      obtain ⟨ht_ge, ht_lt⟩ := Finset.mem_Ico.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, ?_⟩
      have hsq_fin : (ProbabilityTheory.sqConfidenceSet F₀ a zHatSeq β_T t).Finite :=
        hF₀_fin.subset (ProbabilityTheory.sqConfidenceSet_subset F₀ a zHatSeq β_T t)
      have hmono := ProbabilityTheory.classWidth_mono
        (anytimeVersionSpace_subset_sqConfidenceSet F₀ a zHatSeq φ ht_lt.le)
        (bddAbove_diff_of_finite hsq_fin (a t))
      rw [ht₀ t ht_ge, ha_eq_w t ht_ge] at hmono; rw [ha_eq_w t ht_ge]
      exact (show ε₀ < ProbabilityTheory.classWidth F_inf a_w by dsimp [ε₀]; linarith).trans_le
        hmono
    have hcard_ge : ((T_w - t₀ : ℕ) : ℝ) ≤
        (((Finset.range T_w).filter (fun t ↦ ε₀ < ProbabilityTheory.classWidth
          (ProbabilityTheory.sqConfidenceSet F₀ a zHatSeq β_T t) (a t))).card : ℝ) := by
      have hle := Finset.card_le_card hIco_sub; rw [Nat.card_Ico] at hle; exact Nat.cast_le.mpr hle
    have hcard_le := ProbabilityTheory.card_classWidth_gt_le
      (u := a) (z := zHatSeq) hε₀_pos hβ_nn hdim_fin T_w
    have hβ_bound : β_T ≤ ε₀ ^ 2 / (16 * ((E : ℝ) + 1)) * (T_w : ℝ) := hN_β T_w (le_max_left _ _)
    have hterm_le : 4 * β_T / ε₀ ^ 2 * (E : ℝ) ≤ (1 / 4 : ℝ) * (T_w : ℝ) := by
      have h1 : 4 * β_T / ε₀ ^ 2 ≤ (T_w : ℝ) / (4 * ((E : ℝ) + 1)) := by
        have hdiv := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβ_bound (by norm_num : (0 : ℝ) ≤ 4))
          (sq_pos_of_pos hε₀_pos).le
        rwa [show 4 * (ε₀ ^ 2 / (16 * ((E : ℝ) + 1)) * (T_w : ℝ)) / ε₀ ^ 2 =
          (T_w : ℝ) / (4 * ((E : ℝ) + 1)) by field_simp [ne_of_gt hε₀_pos]; ring] at hdiv
      refine (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg E)).trans ?_
      rw [div_mul_eq_mul_div]
      refine (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((E : ℝ) + 1))).mpr ?_
      rw [show (1 / 4 : ℝ) * (T_w : ℝ) * (4 * ((E : ℝ) + 1)) =
        (T_w : ℝ) * ((E : ℝ) + 1) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg T_w)
    have hTw_large : 4 * ((t₀ : ℝ) + (E : ℝ) + 1) ≤ (T_w : ℝ) := by
      exact_mod_cast (le_max_right N_β (4 * (t₀ + E + 1)))
    have hcomb := hcard_ge.trans hcard_le
    rw [add_mul, one_mul, Nat.cast_sub hTw_t₀] at hcomb; linarith
  have hF_inf_sub : F_inf ⊆ indistinguishableClass F fStar PStar := fun f hf ↦ by
    have hf₀ : f ∈ F₀ := anytimeVersionSpace_subset F₀ a zHatSeq φ 0 (Set.mem_iInter.mp hf 0)
    refine ⟨hf₀.1, fun a' ha' ↦ ?_⟩
    have hw_le : ProbabilityTheory.classWidth F_inf a' ≤ 0 := by
      by_contra hgt; push Not at hgt; exact hwidth_zero ⟨a', ha', hgt⟩
    have hF_inf_fin : F_inf.Finite := hF₀_fin.subset fun g hg ↦
      anytimeVersionSpace_subset F₀ a zHatSeq φ 0 (Set.mem_iInter.mp hg 0)
    have habs := ProbabilityTheory.abs_sub_le_classWidth
      (bddAbove_diff_of_finite hF_inf_fin a') hf (Set.mem_iInter.mpr hfStar_mem_seq)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (habs.trans hw_le))
  have hPStar_strict : ∀ a' ∈ PStar, opt < ℓ a' := fun a' ha' ↦ by
    have hle := csInf_le (hbdd_A.mono (Set.image_mono (pessimisticSet_subset A_set (G_seq t₀) ())))
      ⟨a', ha', rfl⟩
    linarith
  refine ⟨PStar, hA₀_P t₀, ⟨hPStar_ne, pessimisticSet_subset A_set (G_seq t₀) (), hPStar_safe,
    hbdd_ℓ, ?_, by linarith⟩, hPStar_strict⟩
  intro a' ⟨ha'A, ha'notP⟩
  rw [show PStar = {b ∈ A_set | ∀ f ∈ F_inf, f b ≤ 0} by
    simpa only [PStar, P_seq, hG_def, F_seq, ht₀ t₀ le_rfl] using
      pessimisticSet_image_contextFreeConstraint A_set F_inf] at ha'notP
  simp only [Set.mem_ofPred_eq, ha'A, true_and, not_forall, not_le] at ha'notP
  obtain ⟨f, hf, hpos⟩ := ha'notP; exact ⟨f, hF_inf_sub hf, hpos⟩

/-- Specialization of `exists_nonExpandableSuboptimalSafeSet_of_liminf_stepTradeoff` when the
time-averaged `stepTradeoff` converges to a limit at least `cStar > 0`. -/
theorem exists_nonExpandableSuboptimalSafeSet_of_tendsto_stepTradeoff
    {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] {A_set A₀ : Set A}
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) {F : Set (A → ℝ)} (hF_fin : F.Finite)
    {fStar : A → ℝ} (hfStar_mem : fStar ∈ F) (hfStar_init : ∀ a₀ ∈ A₀, fStar a₀ ≤ 0)
    {ℓ : A → ℝ} (hbdd_ℓ : BddBelow (ℓ '' {a ∈ A_set | fStar a ≤ 0}))
    (hℓ_unsafe : ∀ a ∈ A_set, 0 < fStar a → ℓ a = sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0}))
    {zHat : List A → ℝ} {φ : ℕ → ℝ} (hφ_nn : ∀ T, 0 ≤ φ T)
    (hφ_o : IsLittleOAtTop φ (fun T ↦ (T : ℝ)))
    (horacleOR : ∀ a : ℕ → A, (∀ t, a t ∈ A_set) → ∀ T,
      ∑ s ∈ Finset.range T, (zHat (List.ofFn fun i : Fin (s + 1) ↦ a i.1) - fStar (a s)) ^ 2 ≤ φ T)
    {cStar κ : ℝ} (hcStar : 0 < cStar) (hκ : 0 ≤ κ)
    (htendsto : ∀ (M : Measure A → Set A → Set (A × Unit → ℝ) → Measure A),
      (∀ pTilde P G, P.Nonempty → IsSupportedProbMeasure (M pTilde P G) P) →
      ∀ (a : ℕ → A) (pTilde : ℕ → Measure A) (regOL : ℕ → ℝ),
        (∀ t, IsSupportedProbMeasure (pTilde t)
          (optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) →
        (∀ t, ∀ S : Set A, MeasurableSet S → IsSupportedProbMeasure (M (pTilde t)
          (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
          (anytimeCandidateClass F A₀ zHat φ a t)) S → a t ∈ S) →
        IsLittleOAtTop regOL (fun T ↦ (T : ℝ)) →
        (∀ T, (∑ t ∈ Finset.range T, ∫ a', ℓ a' ∂(pTilde t)) -
            sInf ((fun a' ↦ ∑ _ ∈ Finset.range T, ℓ a') ''
              (⋂ t ∈ Finset.range T,
                optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) ≤ regOL T) →
        ∃ L ≥ cStar, Filter.Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          stepTradeoff (contextFreeLoss ℓ) κ (pTilde t)
            (M (pTilde t) (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
              (anytimeCandidateClass F A₀ zHat φ a t))
            (anytimeCandidateClass F A₀ zHat φ a t) ()) Filter.atTop (nhds L)) :
    ∃ PStar : Set A, A₀ ⊆ PStar ∧ IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ cStar PStar ∧
      ∀ a ∈ PStar, sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0}) < ℓ a := by
  refine exists_nonExpandableSuboptimalSafeSet_of_liminf_stepTradeoff hA₀_ne hA₀_sub hF_fin
    hfStar_mem hfStar_init hbdd_ℓ hℓ_unsafe hφ_nn hφ_o horacleOR hcStar hκ ?_
  intro M hM a pTilde regOL hpTilde hp hreg_o hreg c hc
  obtain ⟨L, hL_ge, hL_tend⟩ := htendsto M hM a pTilde regOL hpTilde hp hreg_o hreg
  exact ((tendsto_order.mp hL_tend).1 c (lt_of_lt_of_le hc hL_ge)).mono fun _ ↦ le_of_lt

/-! ### Causal Learner Trajectories and Regret Lower Bounds on Non-Expandable Safe Sets -/

/-- Action-feedback interaction history of length `t` generated by a causal learner `policy` under
constraint function `f`, signal mechanism `signal`, and exogenous noise process `ξ`. -/
def causalHistory {A Z Ξ Ω : Type*} (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) (f : A → ℝ) : ℕ → Ω → List (A × Z)
  | 0, _ => []
  | t + 1, ω =>
    let hist := causalHistory policy signal ξ f t ω
    hist ++ [(policy hist ω, signal (f (policy hist ω)) (ξ t ω))]

@[simp]
theorem causalHistory_zero {A Z Ξ Ω : Type*} (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) (f : A → ℝ) (ω : Ω) : causalHistory policy signal ξ f 0 ω = [] := by rfl

/-- One-step recursion for `causalHistory`. -/
theorem causalHistory_succ {A Z Ξ Ω : Type*} (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) (f : A → ℝ) (t : ℕ) (ω : Ω) :
    causalHistory policy signal ξ f (t + 1) ω = causalHistory policy signal ξ f t ω ++
      [(policy (causalHistory policy signal ξ f t ω) ω,
        signal (f (policy (causalHistory policy signal ξ f t ω) ω)) (ξ t ω))] := by rfl

/-- Action chosen at round `t` by a causal learner `policy` interacting with constraint `f`. -/
def causalAction {A Z Ξ Ω : Type*} (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) (f : A → ℝ) (t : ℕ) (ω : Ω) : A :=
  policy (causalHistory policy signal ξ f t ω) ω

/-- Definitional expansion of `causalAction`. -/
theorem causalAction_def {A Z Ξ Ω : Type*} (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) (f : A → ℝ) (t : ℕ) (ω : Ω) :
    causalAction policy signal ξ f t ω = policy (causalHistory policy signal ξ f t ω) ω := by rfl

/-- Whenever two constraint functions `f` and `f'` agree on `S`, any sample `ω` on which all
actions before round `T` under `f` lie in `S` produces identical histories up to round `T`. -/
theorem causalHistory_eq_of_eq_on_set {A Z Ξ Ω : Type*} (policy : List (A × Z) → Ω → A)
    (signal : ℝ → Ξ → Z) (ξ : ℕ → Ω → Ξ) {f f' : A → ℝ} {S : Set A} (heq : ∀ a ∈ S, f a = f' a)
    {T : ℕ} {ω : Ω} (hmem : ∀ t < T, causalAction policy signal ξ f t ω ∈ S) :
    causalHistory policy signal ξ f T ω = causalHistory policy signal ξ f' T ω := by
  induction T with
  | zero => rfl
  | succ t ih =>
    have hprev := ih fun s hs ↦ hmem s (Nat.lt_succ_of_lt hs)
    have hact_mem : policy (causalHistory policy signal ξ f' t ω) ω ∈ S := by
      rw [← hprev]; exact hmem t (Nat.lt_succ_self t)
    rw [causalHistory_succ, causalHistory_succ, hprev, heq _ hact_mem]

/-- Whenever `f` and `f'` agree on `S`, the event `{ω | ∀ t < T, causalAction ... t ω ∈ S}` is
identical under `f` and `f'`. -/
theorem setOf_forall_causalAction_mem_eq_of_eq_on_set {A Z Ξ Ω : Type*}
    (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z) (ξ : ℕ → Ω → Ξ) {f f' : A → ℝ}
    {S : Set A} (heq : ∀ a ∈ S, f a = f' a) (T : ℕ) :
    {ω | ∀ t < T, causalAction policy signal ξ f t ω ∈ S} =
      {ω | ∀ t < T, causalAction policy signal ξ f' t ω ∈ S} := by
  have haux : ∀ {g g' : A → ℝ}, (∀ a ∈ S, g a = g' a) →
      {ω | ∀ t < T, causalAction policy signal ξ g t ω ∈ S} ⊆
        {ω | ∀ t < T, causalAction policy signal ξ g' t ω ∈ S} := fun hgg' ω hω t ht ↦ by
    rw [causalAction_def,
      ← causalHistory_eq_of_eq_on_set policy signal ξ hgg' fun s hs ↦ hω s (lt_trans hs ht)]
    exact hω t ht
  exact Set.Subset.antisymm (haux heq) (haux fun a ha ↦ (heq a ha).symm)

/-- Restricted trajectory-law identity: for any measure `μ` and any `f, f'` agreeing on `S`, both
`{ω | ∀ t < T, causalAction ... t ω ∈ S}` and its intersection with any history event `H` have
identical measure under `f` and `f'`. -/
theorem prob_trajectory_eq_of_eq_on_set {A Z Ξ Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z) (ξ : ℕ → Ω → Ξ) {f f' : A → ℝ}
    {S : Set A} (heq : ∀ a ∈ S, f a = f' a) (T : ℕ) :
    μ {ω | ∀ t < T, causalAction policy signal ξ f t ω ∈ S} =
        μ {ω | ∀ t < T, causalAction policy signal ξ f' t ω ∈ S} ∧
      μ.real {ω | ∀ t < T, causalAction policy signal ξ f t ω ∈ S} =
        μ.real {ω | ∀ t < T, causalAction policy signal ξ f' t ω ∈ S} ∧
      ∀ H : Set (List (A × Z)),
        μ {ω | (∀ t < T, causalAction policy signal ξ f t ω ∈ S) ∧
            causalHistory policy signal ξ f T ω ∈ H} =
          μ {ω | (∀ t < T, causalAction policy signal ξ f' t ω ∈ S) ∧
            causalHistory policy signal ξ f' T ω ∈ H} := by
  have hset := setOf_forall_causalAction_mem_eq_of_eq_on_set policy signal ξ heq T
  refine ⟨congrArg _ hset, congrArg _ hset, fun H ↦ congrArg _ ?_⟩
  ext ω; have hiff := Set.ext_iff.mp hset ω
  exact ⟨fun ⟨hm, hh⟩ ↦ ⟨hiff.mp hm, causalHistory_eq_of_eq_on_set policy signal ξ heq hm ▸ hh⟩,
    fun ⟨hm', hh'⟩ ↦ ⟨hiff.mpr hm',
      causalHistory_eq_of_eq_on_set policy signal ξ (fun a ha ↦ (heq a ha).symm) hm' ▸ hh'⟩⟩

/-- First-exit violation lemma: if `C ⊆ indistinguishableClass F₀ fStar PStar` covers
`A_set \ PStar`, then whenever all actions under `fStar` lie in `A_set` and some action before `T`
exits `PStar`, there exist `f ∈ C` and `t₀ < T` with `0 < f (causalAction ... f t₀ ω)`. -/
theorem exists_violation_of_not_forall_mem {A Z Ξ Ω : Type*} (policy : List (A × Z) → Ω → A)
    (signal : ℝ → Ξ → Z) (ξ : ℕ → Ω → Ξ) {A_set PStar : Set A} {F₀ C : Set (A → ℝ)} {fStar : A → ℝ}
    (hC_sub : C ⊆ indistinguishableClass F₀ fStar PStar)
    (hcover : ∀ a ∈ A_set \ PStar, ∃ f ∈ C, 0 < f a) {T : ℕ} {ω : Ω}
    (hA : ∀ t < T, causalAction policy signal ξ fStar t ω ∈ A_set)
    (hnot : ¬ ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar) :
    ∃ f ∈ C, ∃ t₀ < T, 0 < f (causalAction policy signal ξ f t₀ ω) := by
  classical
  have hex : ∃ t : ℕ, t < T ∧ causalAction policy signal ξ fStar t ω ∉ PStar := by
    simpa only [not_forall, exists_prop] using hnot
  let t₀ : ℕ := Nat.find hex
  obtain ⟨ht₀_lt, ht₀_not⟩ := Nat.find_spec hex
  have hbefore : ∀ s < t₀, causalAction policy signal ξ fStar s ω ∈ PStar := fun s hs ↦ by
    by_contra hs_not; exact Nat.find_min hex hs ⟨lt_trans hs ht₀_lt, hs_not⟩
  obtain ⟨f, hfC, hf_pos⟩ := hcover _ ⟨hA t₀ ht₀_lt, ht₀_not⟩
  have hhist := causalHistory_eq_of_eq_on_set policy signal ξ
    (fun a ha ↦ ((hC_sub hfC).2 a ha).symm) hbefore
  exact ⟨f, hfC, t₀, ht₀_lt, by rwa [causalAction_def, ← hhist]⟩

/-- Pathwise zero-violation regret lower bound: any causal learner that never violates constraints
across `F₀` remains inside `PStar` under `fStar` and suffers `constrainedRegret ≥ T * cStar`. -/
theorem forall_mem_and_le_regret_of_pathwise_safe {A Z Ξ Ω : Type*}
    (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z) (ξ : ℕ → Ω → Ξ) {A_set PStar : Set A}
    {F₀ : Set (A → ℝ)} {fStar ℓ : A → ℝ} {cStar : ℝ}
    (hP : IsNonExpandableSuboptimalSafeSet A_set F₀ fStar ℓ cStar PStar) {T : ℕ}
    (hA : ∀ ω, ∀ t < T, causalAction policy signal ξ fStar t ω ∈ A_set)
    (hsafe : ∀ f ∈ F₀, ∀ ω, ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0) (ω : Ω) :
    (∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar) ∧
      (T : ℝ) * cStar ≤ constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
        (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ()) := by
  have hmem : ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar := by
    by_contra hnot
    obtain ⟨f, hf, t₀, ht₀, hpos⟩ := exists_violation_of_not_forall_mem policy signal ξ
      (Set.Subset.refl _) hP.2.2.2.2.1 (hA ω) hnot
    linarith [hsafe f hf.1 ω t₀ ht₀]
  exact ⟨hmem, le_constrainedRegret_of_mem_nonExpandableSuboptimalSafeSet hP hmem⟩

private lemma prob_eq_one_of_compl_null {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} (h : μ Sᶜ = 0) : μ S = 1 :=
  le_antisymm prob_le_one <| by
    calc (1 : ENNReal) = μ (S ∪ Sᶜ) := by rw [Set.union_compl_self, measure_univ]
      _ ≤ μ S + μ Sᶜ := measure_union_le S Sᶜ
      _ = μ S := by rw [h, add_zero]

private lemma compl_regret_null_of_almostSure_safe {A Z Ξ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z) (ξ : ℕ → Ω → Ξ)
    {A_set PStar : Set A} {F₀ : Set (A → ℝ)} {fStar ℓ : A → ℝ} {cStar : ℝ}
    (hP : IsNonExpandableSuboptimalSafeSet A_set F₀ fStar ℓ cStar PStar)
    (hcnt : F₀.Countable ∨ (A_set \ PStar).Countable) {T : ℕ}
    (hA : ∀ ω, ∀ t < T, causalAction policy signal ξ fStar t ω ∈ A_set)
    (hsafe : ∀ f ∈ F₀, μ {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0}ᶜ = 0) :
    μ {ω | ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar}ᶜ = 0 ∧
      μ {ω | (T : ℝ) * cStar ≤
        constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
          (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())}ᶜ = 0 := by
  classical
  have hex_cover : ∃ C : Set (A → ℝ), C.Countable ∧ C ⊆ indistinguishableClass F₀ fStar PStar ∧
      ∀ a ∈ A_set \ PStar, ∃ f ∈ C, 0 < f a := by
    rcases hcnt with hF_cnt | hdiff_cnt
    · exact ⟨indistinguishableClass F₀ fStar PStar,
        hF_cnt.mono (indistinguishableClass_subset F₀ fStar PStar), Set.Subset.refl _,
        hP.2.2.2.2.1⟩
    · choose f_fn hf_mem hf_pos using fun (x : ↑(A_set \ PStar)) ↦ hP.2.2.2.2.1 x.1 x.2
      have : Countable ↑(A_set \ PStar) := hdiff_cnt.to_subtype
      exact ⟨Set.range f_fn, Set.countable_range f_fn, by rintro _ ⟨x, rfl⟩; exact hf_mem x,
        fun a ha ↦ ⟨f_fn ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, hf_pos ⟨a, ha⟩⟩⟩
  obtain ⟨C, hC_cnt, hC_sub, hC_cov⟩ := hex_cover
  have hcompl_sub : {ω | ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar}ᶜ ⊆
      ⋃ f ∈ C, {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0}ᶜ := fun ω hnot ↦ by
    obtain ⟨f, hfC, t₀, ht₀, hpos⟩ :=
      exists_violation_of_not_forall_mem policy signal ξ hC_sub hC_cov (hA ω) hnot
    exact Set.mem_iUnion₂.mpr ⟨f, hfC, fun hall ↦ by linarith [hall t₀ ht₀]⟩
  have hPStar_null : μ {ω | ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar}ᶜ = 0 :=
    measure_mono_null hcompl_sub
      ((measure_biUnion_null_iff hC_cnt).mpr fun f hfC ↦ hsafe f (hC_sub hfC).1)
  have hsub_reg : {ω | (T : ℝ) * cStar ≤
      constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
        (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())}ᶜ ⊆
      {ω | ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar}ᶜ :=
    fun _ hnot_reg hmem ↦
      hnot_reg (le_constrainedRegret_of_mem_nonExpandableSuboptimalSafeSet hP hmem)
  exact ⟨hPStar_null, measure_mono_null hsub_reg hPStar_null⟩

/-- Almost-sure (`δ = 0`) regret lower bound: when `F₀` or `A_set \ PStar` is countable, any
causal learner that is almost-surely safe across `F₀` stays in `PStar` and incurs
`constrainedRegret ≥ T * cStar` with probability `1` under `fStar`. -/
theorem prob_regret_eq_one_of_almostSure_safe {A Z Ξ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) {A_set PStar : Set A} {F₀ : Set (A → ℝ)} {fStar ℓ : A → ℝ} {cStar : ℝ}
    (hP : IsNonExpandableSuboptimalSafeSet A_set F₀ fStar ℓ cStar PStar)
    (hcnt : F₀.Countable ∨ (A_set \ PStar).Countable) {T : ℕ}
    (hA : ∀ ω, ∀ t < T, causalAction policy signal ξ fStar t ω ∈ A_set)
    (hsafe : ∀ f ∈ F₀, μ {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0}ᶜ = 0) :
    μ {ω | ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar} = 1 ∧
      μ {ω | (T : ℝ) * cStar ≤
        constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
          (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())} = 1 := by
  obtain ⟨h1, h2⟩ := compl_regret_null_of_almostSure_safe μ policy signal ξ hP hcnt hA hsafe
  exact ⟨prob_eq_one_of_compl_null h1, prob_eq_one_of_compl_null h2⟩

/-- Expected-regret lower bound for almost-surely safe learners (`δ = 0`): expected
`constrainedRegret` under `fStar` is at least `T * cStar` whenever integrable. -/
theorem le_integral_regret_of_almostSure_safe {A Z Ξ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) {A_set PStar : Set A} {F₀ : Set (A → ℝ)} {fStar ℓ : A → ℝ} {cStar : ℝ}
    (hP : IsNonExpandableSuboptimalSafeSet A_set F₀ fStar ℓ cStar PStar)
    (hcnt : F₀.Countable ∨ (A_set \ PStar).Countable) {T : ℕ}
    (hA : ∀ ω, ∀ t < T, causalAction policy signal ξ fStar t ω ∈ A_set)
    (hsafe : ∀ f ∈ F₀, μ {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0}ᶜ = 0)
    (hInt : Integrable (fun ω ↦
      constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
        (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())) μ) :
    (T : ℝ) * cStar ≤ ∫ ω,
      constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
        (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ()) ∂μ := by
  have hnull := (compl_regret_null_of_almostSure_safe μ policy signal ξ hP hcnt hA hsafe).2
  simpa using integral_mono_ae (integrable_const _) hInt (ae_iff.mpr hnull)

/-- High-probability `(1 - δ)` regret lower bound for any finite cover
`C ⊆ indistinguishableClass F₀ fStar PStar` of `A_set \ PStar`: there exists a measurable event `E`
with `1 - C.card * δ ≤ μ.real E` on which all actions stay in `PStar` and
`T * cStar ≤ constrainedRegret`. -/
theorem le_prob_regret_of_finset_cover_safe {A Z Ξ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) {A_set PStar : Set A} {F₀ : Set (A → ℝ)} {fStar ℓ : A → ℝ} {cStar δ : ℝ}
    (hP : IsNonExpandableSuboptimalSafeSet A_set F₀ fStar ℓ cStar PStar) {C : Finset (A → ℝ)}
    (hC_sub : (C : Set (A → ℝ)) ⊆ indistinguishableClass F₀ fStar PStar)
    (hcover : ∀ a ∈ A_set \ PStar, ∃ f ∈ C, 0 < f a) {T : ℕ}
    (hA : ∀ ω, ∀ t < T, causalAction policy signal ξ fStar t ω ∈ A_set)
    (hmeas : ∀ f ∈ F₀, MeasurableSet {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0})
    (hsafe : ∀ f ∈ F₀,
      1 - δ ≤ μ.real {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0}) :
    (∃ E : Set Ω, MeasurableSet E ∧ 1 - (C.card : ℝ) * δ ≤ μ.real E ∧
      E ⊆ {ω | ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar}) ∧
      1 - (C.card : ℝ) * δ ≤
        μ.real {ω | ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar} ∧
      1 - (C.card : ℝ) * δ ≤
        μ.real {ω | (T : ℝ) * cStar ≤
          constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
            (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())} := by
  let S_fn : (A → ℝ) → Set Ω := fun f ↦ {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0}
  let B : Set Ω := ⋃ f ∈ C, (S_fn f)ᶜ
  have hB_meas : MeasurableSet B :=
    C.measurableSet_biUnion fun f hfC ↦ (hmeas f (hC_sub hfC).1).compl
  have hB_le : μ.real B ≤ (C.card : ℝ) * δ := by
    calc μ.real B ≤ ∑ f ∈ C, μ.real (S_fn f)ᶜ := measureReal_biUnion_finset_le C fun f ↦ (S_fn f)ᶜ
      _ ≤ ∑ _ ∈ C, δ := Finset.sum_le_sum fun f hfC ↦ by
        have hf₀ : f ∈ F₀ := (hC_sub hfC).1
        linarith [probReal_compl_eq_one_sub (μ := μ) (hmeas f hf₀), hsafe f hf₀]
      _ = (C.card : ℝ) * δ := by simp
  have hBc_ge : 1 - (C.card : ℝ) * δ ≤ μ.real Bᶜ := by
    rw [probReal_compl_eq_one_sub hB_meas]; linarith
  have hBc_sub : Bᶜ ⊆ {ω | ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar} := by
    intro ω hnotB; by_contra hnotP
    obtain ⟨f, hfC, t₀, ht₀, hpos⟩ := exists_violation_of_not_forall_mem policy signal ξ hC_sub
      (fun a ha ↦ by obtain ⟨f, hf, hp⟩ := hcover a ha; exact ⟨f, hf, hp⟩) (hA ω) hnotP
    exact hnotB (Set.mem_iUnion₂.mpr ⟨f, hfC, fun hall ↦ by linarith [hall t₀ ht₀]⟩)
  have hP_sub_reg : {ω | ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar} ⊆
      {ω | (T : ℝ) * cStar ≤
        constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
          (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())} :=
    fun _ hmem ↦ le_constrainedRegret_of_mem_nonExpandableSuboptimalSafeSet hP hmem
  exact ⟨⟨Bᶜ, hB_meas.compl, hBc_ge, hBc_sub⟩, hBc_ge.trans (measureReal_mono hBc_sub),
    hBc_ge.trans (measureReal_mono (hBc_sub.trans hP_sub_reg))⟩

/-- Expected-regret lower bound for `(1 - δ)`-safe learners under a finite `m`-function cover when
every action in `A_set` has loss at least the safe optimum: expected `constrainedRegret` is at
least `(1 - C.card * δ) * (T * cStar)`. -/
theorem le_integral_regret_of_finset_cover_safe {A Z Ξ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) {A_set PStar : Set A} {F₀ : Set (A → ℝ)} {fStar ℓ : A → ℝ} {cStar δ : ℝ}
    (hcStar : 0 ≤ cStar) (hP : IsNonExpandableSuboptimalSafeSet A_set F₀ fStar ℓ cStar PStar)
    (hℓ_ge : ∀ a ∈ A_set, sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0}) ≤ ℓ a)
    {C : Finset (A → ℝ)} (hC_sub : (C : Set (A → ℝ)) ⊆ indistinguishableClass F₀ fStar PStar)
    (hcover : ∀ a ∈ A_set \ PStar, ∃ f ∈ C, 0 < f a) {T : ℕ}
    (hA : ∀ ω, ∀ t < T, causalAction policy signal ξ fStar t ω ∈ A_set)
    (hmeas : ∀ f ∈ F₀, MeasurableSet {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0})
    (hsafe : ∀ f ∈ F₀,
      1 - δ ≤ μ.real {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0})
    (hInt : Integrable (fun ω ↦
      constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
        (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())) μ) :
    (1 - (C.card : ℝ) * δ) * ((T : ℝ) * cStar) ≤ ∫ ω,
      constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
        (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ()) ∂μ := by
  obtain ⟨⟨E, hE_meas, hE_ge, hE_sub⟩, _, _⟩ :=
    le_prob_regret_of_finset_cover_safe μ policy signal ξ hP hC_sub hcover hA hmeas hsafe
  let reg : Ω → ℝ := fun ω ↦
    constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
      (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())
  have hreg_nn : ∀ ω, 0 ≤ reg ω := fun ω ↦ by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [reg, constrainedRegret_zero_contextFree]
    · obtain ⟨hneP, hsubP, hsafeP, hbdd, _, _⟩ := isNonExpandableSuboptimalSafeSet_iff.mp hP
      have hne_safe : {aStar ∈ A_set | fStar aStar ≤ 0}.Nonempty :=
        hneP.mono fun a' ha' ↦ ⟨hsubP ha', hsafeP a' ha'⟩
      dsimp only [reg]; rw [constrainedRegret_contextFree _ hT hne_safe hbdd]
      have hsum : (T : ℝ) * sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0}) ≤
          ∑ t ∈ Finset.range T, ℓ (causalAction policy signal ξ fStar t ω) := by
        calc (T : ℝ) * sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0})
            = ∑ _ ∈ Finset.range T, sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0}) := by simp
          _ ≤ ∑ t ∈ Finset.range T, ℓ (causalAction policy signal ξ fStar t ω) :=
            Finset.sum_le_sum fun t ht ↦ hℓ_ge _ (hA ω t (Finset.mem_range.mp ht))
      linarith
  have hind_le : ∀ ω, E.indicator (fun _ ↦ (T : ℝ) * cStar) ω ≤ reg ω := fun ω ↦ by
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact le_constrainedRegret_of_mem_nonExpandableSuboptimalSafeSet hP (hE_sub hω)
    · rw [Set.indicator_of_notMem hω]; exact hreg_nn ω
  have hint_ind := integral_mono ((integrable_const ((T : ℝ) * cStar)).indicator hE_meas)
    hInt hind_le
  rw [integral_indicator_const ((T : ℝ) * cStar) hE_meas, smul_eq_mul] at hint_ind
  exact (mul_le_mul_of_nonneg_right hE_ge (mul_nonneg (Nat.cast_nonneg T) hcStar)).trans hint_ind

/-- High-probability `(1 - δ)` regret lower bound when `A_set \ PStar` is finite: regret is at
least `T * cStar` with probability at least `1 - (A_set \ PStar).ncard * δ`. -/
theorem le_prob_regret_of_finite_diff_safe {A Z Ξ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) {A_set PStar : Set A} {F₀ : Set (A → ℝ)} {fStar ℓ : A → ℝ} {cStar δ : ℝ}
    (hP : IsNonExpandableSuboptimalSafeSet A_set F₀ fStar ℓ cStar PStar)
    (hdiff_fin : (A_set \ PStar).Finite) (hδ : 0 ≤ δ) {T : ℕ}
    (hA : ∀ ω, ∀ t < T, causalAction policy signal ξ fStar t ω ∈ A_set)
    (hmeas : ∀ f ∈ F₀, MeasurableSet {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0})
    (hsafe : ∀ f ∈ F₀,
      1 - δ ≤ μ.real {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0}) :
    1 - ((A_set \ PStar).ncard : ℝ) * δ ≤
        μ.real {ω | ∀ t < T, causalAction policy signal ξ fStar t ω ∈ PStar} ∧
      1 - ((A_set \ PStar).ncard : ℝ) * δ ≤
        μ.real {ω | (T : ℝ) * cStar ≤
          constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
            (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())} := by
  classical
  choose f_fn hf_mem hf_pos using fun a (ha : a ∈ hdiff_fin.toFinset) ↦
    hP.2.2.2.2.1 a (hdiff_fin.mem_toFinset.mp ha)
  let C : Finset (A → ℝ) := hdiff_fin.toFinset.attach.image fun x ↦ f_fn x.1 x.2
  have hC_sub : (C : Set (A → ℝ)) ⊆ indistinguishableClass F₀ fStar PStar := fun f hf ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf; exact hf_mem x.1 x.2
  have hC_cov : ∀ a ∈ A_set \ PStar, ∃ f ∈ C, 0 < f a := fun a ha ↦ by
    have hmem : a ∈ hdiff_fin.toFinset := hdiff_fin.mem_toFinset.mpr ha
    exact ⟨f_fn a hmem, Finset.mem_image.mpr ⟨⟨a, hmem⟩, Finset.mem_attach _ _, rfl⟩,
      hf_pos a hmem⟩
  have hcard_le : C.card ≤ (A_set \ PStar).ncard := Finset.card_image_le.trans_eq
    (by rw [Finset.card_attach, Set.ncard_eq_toFinset_card _ hdiff_fin])
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hδ
  obtain ⟨_, h1, h2⟩ :=
    le_prob_regret_of_finset_cover_safe μ policy signal ξ hP hC_sub hC_cov hA hmeas hsafe
  exact ⟨by linarith, by linarith⟩

/-- High-probability `(1 - δ)` regret lower bound when `F₀` is finite: regret is at least
`T * cStar` with probability at least `1 - F₀.ncard * δ`. -/
theorem le_prob_regret_of_finite_class_safe {A Z Ξ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (policy : List (A × Z) → Ω → A) (signal : ℝ → Ξ → Z)
    (ξ : ℕ → Ω → Ξ) {A_set PStar : Set A} {F₀ : Set (A → ℝ)} {fStar ℓ : A → ℝ} {cStar δ : ℝ}
    (hP : IsNonExpandableSuboptimalSafeSet A_set F₀ fStar ℓ cStar PStar)
    (hF₀_fin : F₀.Finite) (hδ : 0 ≤ δ) {T : ℕ}
    (hA : ∀ ω, ∀ t < T, causalAction policy signal ξ fStar t ω ∈ A_set)
    (hmeas : ∀ f ∈ F₀, MeasurableSet {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0})
    (hsafe : ∀ f ∈ F₀,
      1 - δ ≤ μ.real {ω | ∀ t < T, f (causalAction policy signal ξ f t ω) ≤ 0}) :
    (∃ E : Set Ω, MeasurableSet E ∧ 1 - (F₀.ncard : ℝ) * δ ≤ μ.real E ∧
      E ⊆ {ω | (T : ℝ) * cStar ≤
        constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
          (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())}) ∧
      1 - (F₀.ncard : ℝ) * δ ≤
        μ.real {ω | (T : ℝ) * cStar ≤
          constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
            (fun t ↦ causalAction policy signal ξ fStar t ω) (fun _ ↦ ()) (fun _ ↦ ())} := by
  classical
  have hind_fin : (indistinguishableClass F₀ fStar PStar).Finite :=
    hF₀_fin.subset (indistinguishableClass_subset F₀ fStar PStar)
  let C : Finset (A → ℝ) := hind_fin.toFinset
  have hC_sub : (C : Set (A → ℝ)) ⊆ indistinguishableClass F₀ fStar PStar :=
    fun _ hf ↦ hind_fin.mem_toFinset.mp hf
  have hC_cov : ∀ a ∈ A_set \ PStar, ∃ f ∈ C, 0 < f a := fun a ha ↦ by
    obtain ⟨f, hf, hp⟩ := hP.2.2.2.2.1 a ha; exact ⟨f, hind_fin.mem_toFinset.mpr hf, hp⟩
  have hcard_le : C.card ≤ F₀.ncard := by
    rw [← Set.ncard_eq_toFinset_card _ hind_fin]
    exact Set.ncard_le_ncard (indistinguishableClass_subset F₀ fStar PStar) hF₀_fin
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hδ
  obtain ⟨⟨E, hE_meas, hE_ge, hE_sub⟩, _, _⟩ :=
    le_prob_regret_of_finset_cover_safe μ policy signal ξ hP hC_sub hC_cov hA hmeas hsafe
  exact ⟨⟨E, hE_meas, by linarith, fun _ hω ↦
    le_constrainedRegret_of_mem_nonExpandableSuboptimalSafeSet hP (hE_sub hω)⟩, by linarith⟩

/-! ### Impossibility of Diminishing Constrained Regret and Concrete Witnesses -/

/-- **Impossibility of `o(T)` regret for almost-surely safe learners**: under the hypotheses of
`exists_nonExpandableSuboptimalSafeSet_of_liminf_stepTradeoff`, any horizon-indexed family of
almost-surely safe causal learners incurs `constrainedRegret ≥ T * cStar` with probability `1` for
all `T`, its expected regret is not `o(T)`, and no sequence `R(T)` bounding regret with positive
probability at all large `T` can satisfy `IsLittleOAtTop R (fun T ↦ (T : ℝ))`. -/
theorem not_isLittleOAtTop_regret_of_almostSure_safe
    {A Z Ξ : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] {A_set A₀ : Set A}
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) {F : Set (A → ℝ)} (hF_fin : F.Finite)
    {fStar : A → ℝ} (hfStar_mem : fStar ∈ F) (hfStar_init : ∀ a₀ ∈ A₀, fStar a₀ ≤ 0)
    {ℓ : A → ℝ} (hbdd_ℓ : BddBelow (ℓ '' {a ∈ A_set | fStar a ≤ 0}))
    (hℓ_unsafe : ∀ a ∈ A_set, 0 < fStar a → ℓ a = sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0}))
    {zHat : List A → ℝ} {φ : ℕ → ℝ} (hφ_nn : ∀ T, 0 ≤ φ T)
    (hφ_o : IsLittleOAtTop φ (fun T ↦ (T : ℝ)))
    (horacleOR : ∀ a : ℕ → A, (∀ t, a t ∈ A_set) → ∀ T,
      ∑ s ∈ Finset.range T, (zHat (List.ofFn fun i : Fin (s + 1) ↦ a i.1) - fStar (a s)) ^ 2 ≤ φ T)
    {cStar κ : ℝ} (hcStar : 0 < cStar) (hκ : 0 ≤ κ)
    (hlim : ∀ (M : Measure A → Set A → Set (A × Unit → ℝ) → Measure A),
      (∀ pTilde P G, P.Nonempty → IsSupportedProbMeasure (M pTilde P G) P) →
      ∀ (a : ℕ → A) (pTilde : ℕ → Measure A) (regOL : ℕ → ℝ),
        (∀ t, IsSupportedProbMeasure (pTilde t)
          (optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) →
        (∀ t, ∀ S : Set A, MeasurableSet S → IsSupportedProbMeasure (M (pTilde t)
          (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
          (anytimeCandidateClass F A₀ zHat φ a t)) S → a t ∈ S) →
        IsLittleOAtTop regOL (fun T ↦ (T : ℝ)) →
        (∀ T, (∑ t ∈ Finset.range T, ∫ a', ℓ a' ∂(pTilde t)) -
            sInf ((fun a' ↦ ∑ _ ∈ Finset.range T, ℓ a') ''
              (⋂ t ∈ Finset.range T,
                optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) ≤ regOL T) →
        ∀ c < cStar, ∀ᶠ (T : ℕ) in Filter.atTop, c ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          stepTradeoff (contextFreeLoss ℓ) κ (pTilde t)
            (M (pTilde t) (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
              (anytimeCandidateClass F A₀ zHat φ a t))
            (anytimeCandidateClass F A₀ zHat φ a t) ())
    {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)] (μ : ∀ T, Measure (Ω T))
    [∀ T, IsProbabilityMeasure (μ T)] (policy : ∀ T, List (A × Z) → Ω T → A)
    (signal : ℕ → ℝ → Ξ → Z) (ξ : ∀ T, ℕ → Ω T → Ξ)
    (hA : ∀ T ω, ∀ t < T, causalAction (policy T) (signal T) (ξ T) fStar t ω ∈ A_set)
    (hsafe : ∀ T, ∀ f ∈ F, (∀ a₀ ∈ A₀, f a₀ ≤ 0) →
      (μ T) {ω | ∀ t < T, f (causalAction (policy T) (signal T) (ξ T) f t ω) ≤ 0}ᶜ = 0) :
    (∀ T, (μ T) {ω | (T : ℝ) * cStar ≤
        constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
          (fun t ↦ causalAction (policy T) (signal T) (ξ T) fStar t ω) (fun _ ↦ ())
          (fun _ ↦ ())} = 1) ∧
      ((∀ T, Integrable (fun ω ↦
          constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
            (fun t ↦ causalAction (policy T) (signal T) (ξ T) fStar t ω) (fun _ ↦ ())
            (fun _ ↦ ())) (μ T)) →
        ¬ IsLittleOAtTop (fun T ↦ ∫ ω,
          constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
            (fun t ↦ causalAction (policy T) (signal T) (ξ T) fStar t ω) (fun _ ↦ ())
            (fun _ ↦ ()) ∂(μ T)) (fun T ↦ (T : ℝ))) ∧
      (∀ R : ℕ → ℝ, (∀ᶠ T in Filter.atTop, 0 < (μ T).real {ω |
          constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
            (fun t ↦ causalAction (policy T) (signal T) (ξ T) fStar t ω) (fun _ ↦ ())
            (fun _ ↦ ()) ≤ R T}) →
        ¬ IsLittleOAtTop R (fun T ↦ (T : ℝ))) := by
  obtain ⟨PStar, hA₀_P, hP, _⟩ := exists_nonExpandableSuboptimalSafeSet_of_liminf_stepTradeoff
    hA₀_ne hA₀_sub hF_fin hfStar_mem hfStar_init hbdd_ℓ hℓ_unsafe hφ_nn hφ_o horacleOR
    hcStar hκ hlim
  let F₀ : Set (A → ℝ) := {f ∈ F | ∀ a₀ ∈ A₀, f a₀ ≤ 0}
  have hF₀_fin : F₀.Finite := hF_fin.subset fun _ hf ↦ hf.1
  have hF₀_cnt : F₀.Countable := hF₀_fin.countable
  have hP₀ : IsNonExpandableSuboptimalSafeSet A_set F₀ fStar ℓ cStar PStar :=
    (isNonExpandableSuboptimalSafeSet_initialSafe_iff hA₀_P).mpr hP
  refine ⟨fun T ↦ (prob_regret_eq_one_of_almostSure_safe (μ T) (policy T) (signal T) (ξ T)
      hP₀ (Or.inl hF₀_cnt) (hA T) fun f ⟨hf1, hf2⟩ ↦ hsafe T f hf1 hf2).2,
    fun hInt hExp_o ↦ ?_, fun R hR_pos hR_o ↦ ?_⟩
  · obtain ⟨N, hN⟩ := isLittleOAtTop_iff.mp hExp_o (cStar / 2) (by positivity)
    let T₀ : ℕ := max N 1
    have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
    have hpos_prod : 0 < (T₀ : ℝ) * cStar := mul_pos hT₀_pos hcStar
    have hge := le_integral_regret_of_almostSure_safe (μ T₀) (policy T₀) (signal T₀) (ξ T₀)
      hP₀ (Or.inl hF₀_cnt) (hA T₀) (fun f ⟨hf1, hf2⟩ ↦ hsafe T₀ f hf1 hf2) (hInt T₀)
    linarith [hN T₀ (le_max_left N 1)]
  · obtain ⟨N₁, hN₁⟩ := isLittleOAtTop_iff.mp hR_o (cStar / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hR_pos
    let T₀ : ℕ := max (max N₁ N₂) 1
    have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    have hpos_prod : 0 < (T₀ : ℝ) * cStar := mul_pos hT₀_pos hcStar
    have hcompl0 := (compl_regret_null_of_almostSure_safe (μ T₀) (policy T₀) (signal T₀) (ξ T₀)
      hP₀ (Or.inl hF₀_cnt) (hA T₀) fun f ⟨hf1, hf2⟩ ↦ hsafe T₀ f hf1 hf2).2
    have hR_le : R T₀ ≤ cStar / 2 * (T₀ : ℝ) :=
      hN₁ T₀ ((le_max_left N₁ N₂).trans (le_max_left _ _))
    have hsub_null : {ω |
        constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T₀
          (fun t ↦ causalAction (policy T₀) (signal T₀) (ξ T₀) fStar t ω) (fun _ ↦ ())
          (fun _ ↦ ()) ≤ R T₀} ⊆
        {ω | (T₀ : ℝ) * cStar ≤
          constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T₀
            (fun t ↦ causalAction (policy T₀) (signal T₀) (ξ T₀) fStar t ω) (fun _ ↦ ())
            (fun _ ↦ ())}ᶜ := fun ω hle hge ↦ by
      simp only [Set.mem_ofPred_eq] at hle hge; linarith
    have hnull := measure_mono_null hsub_null hcompl0
    have hpos := hN₂ T₀ ((le_max_right N₁ N₂).trans (le_max_left _ _))
    simp [Measure.real, hnull] at hpos

/-- **Impossibility of `o(T)` regret for arbitrary-`δ` high-probability safe learners**: under the
hypotheses of `exists_nonExpandableSuboptimalSafeSet_of_liminf_stepTradeoff`, no learner family
achieving `(1 - δ)`-safety across all `δ ∈ (0, 1)` can bound `constrainedRegret` by an `o(T)`
function `R δ` with probability at least `1 - 3 * δ`. -/
theorem not_isLittleOAtTop_regret_of_highProb_safe
    {A Z Ξ : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] {A_set A₀ : Set A}
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ A_set) {F : Set (A → ℝ)} (hF_fin : F.Finite)
    {fStar : A → ℝ} (hfStar_mem : fStar ∈ F) (hfStar_init : ∀ a₀ ∈ A₀, fStar a₀ ≤ 0)
    {ℓ : A → ℝ} (hbdd_ℓ : BddBelow (ℓ '' {a ∈ A_set | fStar a ≤ 0}))
    (hℓ_unsafe : ∀ a ∈ A_set, 0 < fStar a → ℓ a = sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0}))
    {zHat : List A → ℝ} {φ : ℕ → ℝ} (hφ_nn : ∀ T, 0 ≤ φ T)
    (hφ_o : IsLittleOAtTop φ (fun T ↦ (T : ℝ)))
    (horacleOR : ∀ a : ℕ → A, (∀ t, a t ∈ A_set) → ∀ T,
      ∑ s ∈ Finset.range T, (zHat (List.ofFn fun i : Fin (s + 1) ↦ a i.1) - fStar (a s)) ^ 2 ≤ φ T)
    {cStar κ : ℝ} (hcStar : 0 < cStar) (hκ : 0 ≤ κ)
    (hlim : ∀ (M : Measure A → Set A → Set (A × Unit → ℝ) → Measure A),
      (∀ pTilde P G, P.Nonempty → IsSupportedProbMeasure (M pTilde P G) P) →
      ∀ (a : ℕ → A) (pTilde : ℕ → Measure A) (regOL : ℕ → ℝ),
        (∀ t, IsSupportedProbMeasure (pTilde t)
          (optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) →
        (∀ t, ∀ S : Set A, MeasurableSet S → IsSupportedProbMeasure (M (pTilde t)
          (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
          (anytimeCandidateClass F A₀ zHat φ a t)) S → a t ∈ S) →
        IsLittleOAtTop regOL (fun T ↦ (T : ℝ)) →
        (∀ T, (∑ t ∈ Finset.range T, ∫ a', ℓ a' ∂(pTilde t)) -
            sInf ((fun a' ↦ ∑ _ ∈ Finset.range T, ℓ a') ''
              (⋂ t ∈ Finset.range T,
                optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) ≤ regOL T) →
        ∀ c < cStar, ∀ᶠ (T : ℕ) in Filter.atTop, c ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          stepTradeoff (contextFreeLoss ℓ) κ (pTilde t)
            (M (pTilde t) (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
              (anytimeCandidateClass F A₀ zHat φ a t))
            (anytimeCandidateClass F A₀ zHat φ a t) ())
    {Ω : ℝ → ℕ → Type*} [∀ δ T, MeasurableSpace (Ω δ T)] (μ : ∀ δ T, Measure (Ω δ T))
    [∀ δ T, IsProbabilityMeasure (μ δ T)] (policy : ∀ δ T, List (A × Z) → Ω δ T → A)
    (signal : ℝ → ℕ → ℝ → Ξ → Z) (ξ : ∀ δ T, ℕ → Ω δ T → Ξ)
    (hA : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ T ω, ∀ t < T,
      causalAction (policy δ T) (signal δ T) (ξ δ T) fStar t ω ∈ A_set)
    (hmeas : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ T, ∀ f ∈ F, (∀ a₀ ∈ A₀, f a₀ ≤ 0) →
      MeasurableSet {ω | ∀ t < T, f (causalAction (policy δ T) (signal δ T) (ξ δ T) f t ω) ≤ 0})
    (hsafe : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ T, ∀ f ∈ F, (∀ a₀ ∈ A₀, f a₀ ≤ 0) →
      1 - δ ≤ (μ δ T).real {ω | ∀ t < T,
        f (causalAction (policy δ T) (signal δ T) (ξ δ T) f t ω) ≤ 0})
    {R : ℝ → ℕ → ℝ} (hR_prob : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ T in Filter.atTop,
      1 - 3 * δ ≤ (μ δ T).real {ω |
        constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T
          (fun t ↦ causalAction (policy δ T) (signal δ T) (ξ δ T) fStar t ω) (fun _ ↦ ())
          (fun _ ↦ ()) ≤ R δ T}) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ¬ IsLittleOAtTop (R δ) (fun T ↦ (T : ℝ)) := by
  obtain ⟨PStar, hA₀_P, hP, _⟩ := exists_nonExpandableSuboptimalSafeSet_of_liminf_stepTradeoff
    hA₀_ne hA₀_sub hF_fin hfStar_mem hfStar_init hbdd_ℓ hℓ_unsafe hφ_nn hφ_o horacleOR
    hcStar hκ hlim
  let F₀ : Set (A → ℝ) := {f ∈ F | ∀ a₀ ∈ A₀, f a₀ ≤ 0}
  have hF₀_fin : F₀.Finite := hF_fin.subset fun _ hf ↦ hf.1
  have hP₀ : IsNonExpandableSuboptimalSafeSet A_set F₀ fStar ℓ cStar PStar :=
    (isNonExpandableSuboptimalSafeSet_initialSafe_iff hA₀_P).mpr hP
  have hK_pos : 1 ≤ F₀.ncard := (Set.ncard_pos hF₀_fin).mpr ⟨fStar, hfStar_mem, hfStar_init⟩
  have hK_real : (1 : ℝ) ≤ (F₀.ncard : ℝ) := by exact_mod_cast hK_pos
  let δ₀ : ℝ := 1 / (8 * (F₀.ncard : ℝ))
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀_mem : δ₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hδ₀_pos, by dsimp [δ₀]; exact (div_lt_one (by positivity)).mpr (by linarith)⟩
  refine ⟨δ₀, hδ₀_mem, fun hR_o ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := isLittleOAtTop_iff.mp hR_o (cStar / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hR_prob δ₀ hδ₀_mem)
  let T₀ : ℕ := max (max N₁ N₂) 1
  have hT₀_pos : (0 : ℝ) < (T₀ : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
  have hpos_prod : 0 < (T₀ : ℝ) * cStar := mul_pos hT₀_pos hcStar
  obtain ⟨⟨E, hE_meas, hE_ge, hE_sub⟩, _⟩ :=
    le_prob_regret_of_finite_class_safe (μ δ₀ T₀) (policy δ₀ T₀) (signal δ₀ T₀) (ξ δ₀ T₀)
      hP₀ hF₀_fin hδ₀_pos.le (hA δ₀ hδ₀_mem T₀)
      (fun f ⟨hf1, hf2⟩ ↦ hmeas δ₀ hδ₀_mem T₀ f hf1 hf2)
      (fun f ⟨hf1, hf2⟩ ↦ hsafe δ₀ hδ₀_mem T₀ f hf1 hf2)
  have hK_δ : (F₀.ncard : ℝ) * δ₀ = 1 / 8 := by
    dsimp [δ₀]; field_simp [show (F₀.ncard : ℝ) ≠ 0 by positivity]
  have hδ₀_le : δ₀ ≤ 1 / 8 := by
    dsimp [δ₀]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hR_ge := hN₂ T₀ ((le_max_right N₁ N₂).trans (le_max_left _ _))
  have hR_le : R δ₀ T₀ ≤ cStar / 2 * (T₀ : ℝ) :=
    hN₁ T₀ ((le_max_left N₁ N₂).trans (le_max_left _ _))
  have hle_compl : (μ δ₀ T₀).real {ω |
      constrainedRegret A_set (contextFreeLoss ℓ) (contextFreeConstraint fStar) T₀
        (fun t ↦ causalAction (policy δ₀ T₀) (signal δ₀ T₀) (ξ δ₀ T₀) fStar t ω) (fun _ ↦ ())
        (fun _ ↦ ()) ≤ R δ₀ T₀} ≤ (μ δ₀ T₀).real Eᶜ :=
    measureReal_mono fun ω hle hmemE ↦ by
      have hge := hE_sub hmemE; simp only [Set.mem_ofPred_eq] at hle hge; linarith
  rw [probReal_compl_eq_one_sub hE_meas] at hle_compl; linarith

private lemma isLittleOAtTop_sqrt :
    IsLittleOAtTop (fun T ↦ Real.sqrt (T : ℝ)) (fun T ↦ (T : ℝ)) := by
  rw [isLittleOAtTop_iff]; intro c hc
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / c ^ 2)
  refine ⟨N + 1, fun T hT ↦ ?_⟩
  have hT_gt : 1 / c ^ 2 < (T : ℝ) :=
    hN.trans (Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self N) hT))
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_trans (by positivity) hT_gt
  have h1 := (div_lt_iff₀ (sq_pos_of_pos hc)).mp hT_gt
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

/-- Concrete non-vacuous witness on `Fin 2` (`A₀ = {0}`, `F = {![0, 0], ![0, 1]}`, `ℓ = ![1, 0]`,
`φ T = √T`, `cStar = 1`, `κ = 1`) jointly inhabiting all hypotheses of
`exists_nonExpandableSuboptimalSafeSet_of_liminf_stepTradeoff` and certifying `{0}` as a
non-expandable `1`-suboptimal safe set. -/
theorem exists_fin_two_lowerBound_witness :
    let A_set : Set (Fin 2) := Set.univ; let A₀ : Set (Fin 2) := {0}
    let fStar : Fin 2 → ℝ := ![0, 0]; let fBad : Fin 2 → ℝ := ![0, 1]
    let F : Set (Fin 2 → ℝ) := {fStar, fBad}; let ℓ : Fin 2 → ℝ := ![1, 0]
    let zHat : List (Fin 2) → ℝ := fun _ ↦ 0; let φ : ℕ → ℝ := fun T ↦ Real.sqrt (T : ℝ)
    A₀.Nonempty ∧ A₀ ⊆ A_set ∧ F.Finite ∧ fStar ∈ F ∧ (∀ a₀ ∈ A₀, fStar a₀ ≤ 0) ∧
      BddBelow (ℓ '' {a ∈ A_set | fStar a ≤ 0}) ∧
      (∀ a ∈ A_set, 0 < fStar a → ℓ a = sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0})) ∧
      (∀ T, 0 ≤ φ T) ∧ IsLittleOAtTop φ (fun T ↦ (T : ℝ)) ∧
      (∀ a : ℕ → Fin 2, (∀ t, a t ∈ A_set) → ∀ T,
        ∑ s ∈ Finset.range T,
          (zHat (List.ofFn fun i : Fin (s + 1) ↦ a i.1) - fStar (a s)) ^ 2 ≤ φ T) ∧
      (∀ (M : Measure (Fin 2) → Set (Fin 2) → Set (Fin 2 × Unit → ℝ) → Measure (Fin 2)),
        (∀ pTilde P G, P.Nonempty → IsSupportedProbMeasure (M pTilde P G) P) →
        ∀ (a : ℕ → Fin 2) (pTilde : ℕ → Measure (Fin 2)) (regOL : ℕ → ℝ),
          (∀ t, IsSupportedProbMeasure (pTilde t)
            (optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) →
          (∀ t, ∀ S : Set (Fin 2), MeasurableSet S → IsSupportedProbMeasure (M (pTilde t)
            (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
            (anytimeCandidateClass F A₀ zHat φ a t)) S → a t ∈ S) →
          IsLittleOAtTop regOL (fun T ↦ (T : ℝ)) →
          (∀ T, (∑ t ∈ Finset.range T, ∫ a', ℓ a' ∂(pTilde t)) -
              sInf ((fun a' ↦ ∑ _ ∈ Finset.range T, ℓ a') ''
                (⋂ t ∈ Finset.range T,
                  optimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())) ≤ regOL T) →
          ∀ c < (1 : ℝ), ∀ᶠ (T : ℕ) in Filter.atTop, c ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            stepTradeoff (contextFreeLoss ℓ) 1 (pTilde t)
              (M (pTilde t) (pessimisticSet A_set (anytimeCandidateClass F A₀ zHat φ a t) ())
                (anytimeCandidateClass F A₀ zHat φ a t))
              (anytimeCandidateClass F A₀ zHat φ a t) ()) ∧
      IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ 1 {0} := by
  intro A_set A₀ fStar fBad F ℓ zHat φ
  have hF_fin : F.Finite := (Set.finite_singleton fBad).insert fStar
  have hfStar_val : ∀ x : Fin 2, fStar x = 0 := fun x ↦ by fin_cases x <;> rfl
  have hf_at_0 : ∀ f ∈ F, f 0 = 0 := fun f hf ↦ by rcases hf with rfl | rfl <;> rfl
  have hsInf_univ : sInf (ℓ '' A_set) = 0 := le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; fin_cases x <;> norm_num [ℓ]⟩
      ⟨1, Set.mem_univ 1, by simp [ℓ]⟩)
    (le_csInf ⟨0, 1, Set.mem_univ 1, by simp [ℓ]⟩
      (by rintro _ ⟨x, _, rfl⟩; fin_cases x <;> norm_num [ℓ]))
  have hsafe_eq : {a ∈ A_set | fStar a ≤ 0} = A_set := by ext x; simp [A_set, hfStar_val x]
  refine ⟨⟨0, rfl⟩, Set.subset_univ _, hF_fin, Or.inl rfl,
    fun a₀ ha₀ ↦ by rw [Set.mem_singleton_iff.mp ha₀]; norm_num [fStar],
    Set.Finite.bddBelow (Set.toFinite _),
    fun a _ hpos ↦ by fin_cases a <;> norm_num [fStar] at hpos,
    fun _ ↦ Real.sqrt_nonneg _, isLittleOAtTop_sqrt, fun a _ T ↦ ?_, ?_, ?_⟩
  · rw [Finset.sum_eq_zero fun s _ ↦ by rw [hfStar_val]; norm_num [zHat]]
    exact Real.sqrt_nonneg _
  · intro M hM a pTilde regOL _ hp_compat hreg_o hreg c hc
    let zHatSeq : ℕ → ℝ := fun u ↦ zHat (List.ofFn fun i : Fin (u + 1) ↦ a i.1)
    let F₀ : Set (Fin 2 → ℝ) := {f ∈ F | ∀ a₀ ∈ A₀, f a₀ ≤ 0}
    have hF₀_eq : F₀ = F := by
      ext f; simp only [F₀, A₀, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
      exact ⟨fun h ↦ h.1, fun hf ↦ ⟨hf, (hf_at_0 f hf).le⟩⟩
    let F_seq : ℕ → Set (Fin 2 → ℝ) := fun t ↦ anytimeVersionSpace F₀ a zHatSeq φ t
    let G_seq : ℕ → Set (Fin 2 × Unit → ℝ) := fun t ↦ anytimeCandidateClass F A₀ zHat φ a t
    let P_seq : ℕ → Set (Fin 2) := fun t ↦ pessimisticSet A_set (G_seq t) ()
    let O_seq : ℕ → Set (Fin 2) := fun t ↦ optimisticSet A_set (G_seq t) ()
    have hG_def : ∀ t, G_seq t = contextFreeConstraint '' F_seq t := fun _ ↦ rfl
    have hinv : ∀ t, F_seq t = F ∧ P_seq t = {0} ∧ a t = 0 := fun t ↦ by
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        have hFt : F_seq t = F := by
          ext f; simp only [F_seq, mem_anytimeVersionSpace_iff, hF₀_eq]
          refine ⟨fun h ↦ h.1, fun hf ↦ ⟨hf, fun s hs ↦ ?_⟩⟩
          rw [Finset.sum_eq_zero fun u hu ↦ by
            rw [(ih u (lt_of_lt_of_le (Finset.mem_range.mp hu) hs)).2.2, hf_at_0 f hf]
            norm_num [zHatSeq, zHat]]
          exact Real.sqrt_nonneg _
        have hPt : P_seq t = {0} := by
          ext x; simp only [P_seq, A_set, hG_def, hFt, pessimisticSet_image_contextFreeConstraint,
            Set.mem_ofPred_eq, Set.mem_univ, true_and, F, Set.mem_insert_iff,
            Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
          fin_cases x <;> norm_num [fStar, fBad]
        have hsuppt :=
          (hM (pTilde t) (P_seq t) (G_seq t) (by rw [hPt]; exact ⟨0, rfl⟩)).mono hPt.le
        exact ⟨hFt, hPt,
          Set.mem_singleton_iff.mp (hp_compat t {0} (measurableSet_singleton 0) hsuppt)⟩
    have hw0 : ProbabilityTheory.classWidth F 0 = 0 :=
      le_antisymm (ProbabilityTheory.classWidth_le le_rfl fun f hf f' hf' ↦ by
        rw [hf_at_0 f hf, hf_at_0 f' hf']; norm_num) (ProbabilityTheory.classWidth_nonneg F 0)
    have hV_eq : ∀ t, stepTradeoff (contextFreeLoss ℓ) 1 (pTilde t)
        (M (pTilde t) (P_seq t) (G_seq t)) (G_seq t) () = 1 - ∫ a', ℓ a' ∂(pTilde t) := fun t ↦ by
      obtain ⟨hFt, hPt, _⟩ := hinv t
      let pt := M (pTilde t) (P_seq t) (G_seq t)
      have hsupp : IsSupportedProbMeasure pt {0} :=
        (hM (pTilde t) (P_seq t) (G_seq t) (by rw [hPt]; exact ⟨0, rfl⟩)).mono hPt.le
      have : IsProbabilityMeasure pt := (isSupportedProbMeasure_iff.mp hsupp).1
      have hae0 : ∀ᵐ a' ∂pt, a' = (0 : Fin 2) :=
        (ae_mem_of_isSupportedProbMeasure hsupp).mono fun _ ↦ Set.mem_singleton_iff.mp
      have hint_ℓ : ∫ a', ℓ a' ∂pt = 1 := by
        have h1 : ∫ a', ℓ a' ∂pt = ∫ _, (1 : ℝ) ∂pt :=
          integral_congr_ae (hae0.mono fun a' ha' ↦ by rw [ha']; rfl)
        rw [h1, integral_const, probReal_univ, one_smul]
      have hint_w : ∫ a', ProbabilityTheory.classWidth (F_seq t) a' ∂pt = 0 := by
        have h2 : ∫ a', ProbabilityTheory.classWidth (F_seq t) a' ∂pt = ∫ _, (0 : ℝ) ∂pt :=
          integral_congr_ae (hae0.mono fun a' ha' ↦ by rw [ha', hFt, hw0])
        rw [h2, integral_const, smul_zero]
      change stepTradeoff (contextFreeLoss ℓ) 1 (pTilde t) pt
        (contextFreeConstraint '' F_seq t) () = _
      rw [stepTradeoff_contextFree, hint_ℓ, hint_w]; ring
    have hO_univ : ∀ t, O_seq t = A_set := fun t ↦ by
      ext x; refine ⟨fun _ ↦ Set.mem_univ x, fun hx ↦ ?_⟩
      have hG_fin : (G_seq t).Finite := by
        rw [hG_def t, (hinv t).1]; exact hF_fin.image contextFreeConstraint
      have hfS : contextFreeConstraint fStar ∈ G_seq t := by
        rw [hG_def t, (hinv t).1]; exact ⟨fStar, Or.inl rfl, rfl⟩
      exact (mem_optimisticSet_finite_iff hG_fin ⟨_, hfS⟩).mpr
        ⟨hx, _, hfS, by simp [hfStar_val x]⟩
    obtain ⟨N, hN⟩ := isLittleOAtTop_iff.mp hreg_o (1 - c) (by linarith)
    refine Filter.eventually_atTop.mpr ⟨max N 1, fun T hT ↦ ?_⟩
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans hT)
    have hI_univ : (⋂ t ∈ Finset.range T, O_seq t) = A_set := by ext x; simp [A_set, hO_univ]
    have hsInf_T : sInf ((fun a' : Fin 2 ↦ ∑ _ ∈ Finset.range T, ℓ a') ''
        (⋂ t ∈ Finset.range T, O_seq t)) = 0 := by
      rw [hI_univ, show ((fun a' : Fin 2 ↦ ∑ _ ∈ Finset.range T, ℓ a') '' A_set) =
        ((fun a' : Fin 2 ↦ (T : ℝ) * ℓ a') '' A_set) by ext r; simp [A_set],
        sInf_const_mul_image hT_pos ⟨0, Set.mem_univ 0⟩ (Set.Finite.bddBelow (Set.toFinite _)),
        hsInf_univ, mul_zero]
    have hregT := hreg T; rw [hsInf_T, sub_zero] at hregT
    have hregN : regOL T ≤ (1 - c) * (T : ℝ) := hN T ((le_max_left N 1).trans hT)
    have hsum_V : ∑ t ∈ Finset.range T, stepTradeoff (contextFreeLoss ℓ) 1 (pTilde t)
        (M (pTilde t) (P_seq t) (G_seq t)) (G_seq t) () =
        (T : ℝ) - ∑ t ∈ Finset.range T, ∫ a', ℓ a' ∂(pTilde t) := by
      rw [Finset.sum_congr rfl fun t _ ↦ hV_eq t, Finset.sum_sub_distrib]; simp
    rw [hsum_V, one_div_mul_eq_div]; exact (le_div_iff₀ hT_pos).mpr (by linarith)
  · refine isNonExpandableSuboptimalSafeSet_iff.mpr ⟨⟨0, rfl⟩, Set.subset_univ _,
      fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]; norm_num [fStar],
      Set.Finite.bddBelow (Set.toFinite _), fun a ⟨_, hnot0⟩ ↦ ?_,
      by rw [Set.image_singleton, csInf_singleton, hsafe_eq, hsInf_univ]; norm_num [ℓ]⟩
    fin_cases a
    · exact False.elim (hnot0 rfl)
    · exact ⟨fBad, ⟨Or.inr rfl, fun a₀ ha₀ ↦ by rw [Set.mem_singleton_iff.mp ha₀]; rfl⟩,
        by norm_num [fBad]⟩

/-- Concrete non-vacuous witness on `Fin 3` (`A₀ = {0}`, `fStar = ![0, 0, 1]`,
`fBad = ![0, 1, 1]`, `ℓ = ![1, 0, 0]`) where `0 < fStar 2` non-vacuously exercises the
unsafe-action loss hypothesis while certifying `{0}` as a non-expandable `1`-suboptimal safe set. -/
theorem exists_fin_three_lowerBound_witness :
    let A_set : Set (Fin 3) := Set.univ; let fStar : Fin 3 → ℝ := ![0, 0, 1]
    let fBad : Fin 3 → ℝ := ![0, 1, 1]; let F : Set (Fin 3 → ℝ) := {fStar, fBad}
    let ℓ : Fin 3 → ℝ := ![1, 0, 0]
    0 < fStar 2 ∧
      (∀ a ∈ A_set, 0 < fStar a → ℓ a = sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0})) ∧
      IsNonExpandableSuboptimalSafeSet A_set F fStar ℓ 1 {0} := by
  intro A_set fStar fBad F ℓ
  have hsInf_safe : sInf (ℓ '' {aStar ∈ A_set | fStar aStar ≤ 0}) = 0 := le_antisymm
    (csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; fin_cases x <;> norm_num [ℓ]⟩
      ⟨1, ⟨Set.mem_univ 1, by norm_num [fStar]⟩, by norm_num [ℓ]⟩)
    (le_csInf ⟨0, 1, ⟨Set.mem_univ 1, by norm_num [fStar]⟩, by norm_num [ℓ]⟩
      (by rintro _ ⟨x, _, rfl⟩; fin_cases x <;> norm_num [ℓ]))
  refine ⟨by norm_num [fStar],
    fun a _ hpos ↦ by rw [hsInf_safe]; fin_cases a <;> simp_all [fStar, ℓ],
    isNonExpandableSuboptimalSafeSet_iff.mpr ⟨⟨0, rfl⟩, Set.subset_univ _,
      fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]; norm_num [fStar],
      Set.Finite.bddBelow (Set.toFinite _), fun a ⟨_, hnot0⟩ ↦ ?_,
      by rw [Set.image_singleton, csInf_singleton, hsInf_safe]; norm_num [ℓ]⟩⟩
  fin_cases a <;> first
    | exact False.elim (hnot0 rfl)
    | exact ⟨fBad, ⟨Or.inr rfl, fun a₀ ha₀ ↦ by rw [Set.mem_singleton_iff.mp ha₀]; rfl⟩,
        by norm_num [fBad]⟩

end Papers.arxiv_2403_04033
