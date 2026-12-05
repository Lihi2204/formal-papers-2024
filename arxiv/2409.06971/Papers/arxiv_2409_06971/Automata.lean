module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Carolina Haase, Stefan
   Hoffmann, Mikhail Volkov, "Winning Strategies for the Synchronization Game on Subclasses of
   Finite Automata", arXiv:2409.06971, https://arxiv.org/abs/2409.06971, DOI:
   https://doi.org/10.4204/EPTCS.407.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.FLTS.Basic
public import Cslib.Foundations.Semantics.FLTS.SyncTrace
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Opposites
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2409_06971.Semigroup

import Mathlib.Tactic.Basic

/-! # DFAs, Transition Monoids, Synchronization, and the Synchronization Game

This module formalizes Section 2.1 and the game-theoretic framework of Sections 1 and 3 of
Fernau, Haase, Hoffmann, and Volkov, *Winning Strategies for the Synchronization Game on Subclasses
of Finite Automata* (`arXiv:2409.06971`, DOI `10.4204/EPTCS.407.6`).

Complete deterministic finite automata `(Q, α)` without initial or final states are represented
directly by the canonical upstream carrier `Cslib.FLTS Q α` (`Cslib.Foundations.Semantics.FLTS`),
with word action `Cslib.FLTS.mtr`, reset words `Cslib.FLTS.IsSyncTrace`, and synchronizing DFAs
`Cslib.FLTS.HasSyncTrace`. Right-acting state transformations live in `(Function.End Q)ᵐᵒᵖ` so
that `τ_u * τ_v = τ_(u ++ v)` matches the semigroup multiplication convention of the paper.

## Main definitions

* `letterTransformation`, `wordTransformation`: transformations induced by letters and words in
  `(Function.End Q)ᵐᵒᵖ`.
* `transitionMonoid` (Definition 1, `def:transmonoid`), `transitionSemigroup`: the transition
  monoid and transition semigroup of a DFA.
* `IsConstTransformation`: constant state transformations.
* `IsDSAutomaton`: a DFA whose transition monoid belongs to `DS`.
* `playWord`, `AliceWinningStrategy`, `BobWinningStrategy`, `IsAAutomaton`, `tokensAfter`:
  formalization of the two-player synchronization game and its token-set semantics.

## Main results

* `mem_transitionMonoid_iff_exists_word`: elements of the transition monoid are precisely word
  transformations.
* `hasSyncTrace_iff_of_transitionMonoid_eq`: synchronization depends only on the transition monoid.
* `hasSyncTrace_iff_semigroupKernel_const` (Lemma 1, `lem:kernel`): a DFA is synchronizing iff the
  kernel of its transition monoid consists of constant transformations.
* `isSyncTrace_iff_tokensAfter_card_eq_one`, `not_isSyncTrace_iff_two_le_tokensAfter_card`:
  equivalence between reset words and the single-token winning condition on nonempty state sets.
-/

public section

namespace Papers.arxiv_2409_06971

universe u v

/-! ### Transition Monoids and Synchronization (Section 2.1) -/

section TransitionMonoid

variable {Q : Type u} {α : Type v}

/-- The right-acting transformation `τ_a : q ↦ q · a` induced by a single letter `a`. -/
def letterTransformation (A : Cslib.FLTS Q α) (a : α) : (Function.End Q)ᵐᵒᵖ :=
  MulOpposite.op (fun q ↦ A.tr q a)

/-- The right-acting transformation `τ_w : q ↦ q · w` induced by a word `w`. -/
def wordTransformation (A : Cslib.FLTS Q α) (w : List α) : (Function.End Q)ᵐᵒᵖ :=
  MulOpposite.op (fun q ↦ A.mtr q w)

/-- Unwrapping `letterTransformation`. -/
@[simp]
theorem letterTransformation_unop (A : Cslib.FLTS Q α) (a : α) (q : Q) :
    (letterTransformation A a).unop q = A.tr q a := by rfl

/-- Unwrapping `wordTransformation`. -/
@[simp]
theorem wordTransformation_unop (A : Cslib.FLTS Q α) (w : List α) (q : Q) :
    (wordTransformation A w).unop q = A.mtr q w := by rfl

/-- The empty word induces the identity transformation. -/
@[simp]
theorem wordTransformation_nil (A : Cslib.FLTS Q α) :
    wordTransformation A [] = 1 := by
  apply MulOpposite.unop_injective
  funext q
  rfl

/-- A singleton word `[a]` induces `letterTransformation A a`. -/
@[simp]
theorem wordTransformation_singleton (A : Cslib.FLTS Q α) (a : α) :
    wordTransformation A [a] = letterTransformation A a := by
  apply MulOpposite.unop_injective
  funext q
  rfl

/-- Word concatenation corresponds to multiplication in `(Function.End Q)ᵐᵒᵖ`. -/
theorem wordTransformation_append (A : Cslib.FLTS Q α) (u v : List α) :
    wordTransformation A (u ++ v) = wordTransformation A u * wordTransformation A v := by
  apply MulOpposite.unop_injective
  funext q
  change A.mtr q (u ++ v) = A.mtr (A.mtr q u) v
  exact Cslib.FLTS.mtr_append_eq

/-- Prepending a letter multiplies on the left by `letterTransformation`. -/
theorem wordTransformation_cons (A : Cslib.FLTS Q α) (a : α) (w : List α) :
    wordTransformation A (a :: w) = letterTransformation A a * wordTransformation A w := by
  rw [← List.singleton_append, wordTransformation_append, wordTransformation_singleton]

/-- Appending a letter multiplies on the right by `letterTransformation`. -/
theorem wordTransformation_concat (A : Cslib.FLTS Q α) (w : List α) (a : α) :
    wordTransformation A (w ++ [a]) = wordTransformation A w * letterTransformation A a := by
  rw [wordTransformation_append, wordTransformation_singleton]

/-- **Definition 1 (`def:transmonoid`)**: The transition monoid `T(A)` of a DFA `A`, defined as the
submonoid of `(Function.End Q)ᵐᵒᵖ` generated by `{τ_a | a ∈ α}`. -/
def transitionMonoid (A : Cslib.FLTS Q α) : Submonoid (Function.End Q)ᵐᵒᵖ :=
  Submonoid.closure (Set.range (letterTransformation A))

/-- The transition semigroup `S(A)` of a DFA `A`, defined as the subsemigroup of
`(Function.End Q)ᵐᵒᵖ` generated by `{τ_a | a ∈ α}` (transformations of nonempty words). -/
def transitionSemigroup (A : Cslib.FLTS Q α) : Subsemigroup (Function.End Q)ᵐᵒᵖ :=
  Subsemigroup.closure (Set.range (letterTransformation A))

/-- A submonoid contains `transitionMonoid A` iff it contains every `letterTransformation A a`. -/
theorem transitionMonoid_le_iff (A : Cslib.FLTS Q α) {M : Submonoid (Function.End Q)ᵐᵒᵖ} :
    transitionMonoid A ≤ M ↔ ∀ a : α, letterTransformation A a ∈ M := by
  simp [transitionMonoid, Submonoid.closure_le, Set.range_subset_iff]

/-- Induction principle on elements of `transitionMonoid A`. -/
theorem transitionMonoid_induction (A : Cslib.FLTS Q α)
    {p : (Function.End Q)ᵐᵒᵖ → Prop}
    (letter : ∀ a : α, p (letterTransformation A a))
    (one : p 1)
    (mul : ∀ x y, p x → p y → p (x * y))
    {τ : (Function.End Q)ᵐᵒᵖ} (hτ : τ ∈ transitionMonoid A) : p τ := by
  refine Submonoid.closure_induction (motive := fun x _ ↦ p x) ?_ one (fun _ _ _ _ ↦ mul _ _) hτ
  rintro _ ⟨a, rfl⟩
  exact letter a

/-- Every letter transformation belongs to the transition monoid. -/
theorem letterTransformation_mem_transitionMonoid (A : Cslib.FLTS Q α) (a : α) :
    letterTransformation A a ∈ transitionMonoid A :=
  Submonoid.subset_closure ⟨a, rfl⟩

/-- Every letter transformation belongs to the transition semigroup. -/
theorem letterTransformation_mem_transitionSemigroup (A : Cslib.FLTS Q α) (a : α) :
    letterTransformation A a ∈ transitionSemigroup A :=
  Subsemigroup.subset_closure ⟨a, rfl⟩

/-- Every word transformation belongs to the transition monoid. -/
theorem wordTransformation_mem_transitionMonoid (A : Cslib.FLTS Q α) (w : List α) :
    wordTransformation A w ∈ transitionMonoid A := by
  induction w with
  | nil =>
    rw [wordTransformation_nil]
    exact (transitionMonoid A).one_mem
  | cons a w ih =>
    rw [wordTransformation_cons]
    exact (transitionMonoid A).mul_mem (letterTransformation_mem_transitionMonoid A a) ih

/-- Every nonempty word transformation belongs to the transition semigroup. -/
theorem wordTransformation_mem_transitionSemigroup (A : Cslib.FLTS Q α) {w : List α}
    (hw : w ≠ []) : wordTransformation A w ∈ transitionSemigroup A := by
  induction w with
  | nil => exact absurd rfl hw
  | cons a w ih =>
    cases w with
    | nil =>
      rw [wordTransformation_singleton]
      exact letterTransformation_mem_transitionSemigroup A a
    | cons b w' =>
      rw [wordTransformation_cons]
      exact (transitionSemigroup A).mul_mem
        (letterTransformation_mem_transitionSemigroup A a) (ih (List.cons_ne_nil b w'))

/-- Elements of `transitionMonoid A` are precisely the transformations `wordTransformation A w`. -/
theorem mem_transitionMonoid_iff_exists_word (A : Cslib.FLTS Q α) {τ : (Function.End Q)ᵐᵒᵖ} :
    τ ∈ transitionMonoid A ↔ ∃ w : List α, wordTransformation A w = τ := by
  constructor
  · intro hτ
    refine Submonoid.closure_induction
      (motive := fun x _ ↦ ∃ w : List α, wordTransformation A w = x) ?_ ?_ ?_ hτ
    · rintro _ ⟨a, rfl⟩
      exact ⟨[a], wordTransformation_singleton A a⟩
    · exact ⟨[], wordTransformation_nil A⟩
    · rintro _ _ _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u ++ v, wordTransformation_append A u v⟩
  · rintro ⟨w, rfl⟩
    exact wordTransformation_mem_transitionMonoid A w

/-- Elements of `transitionSemigroup A` are precisely transformations of nonempty words. -/
theorem mem_transitionSemigroup_iff_exists_nonempty_word (A : Cslib.FLTS Q α)
    {τ : (Function.End Q)ᵐᵒᵖ} :
    τ ∈ transitionSemigroup A ↔ ∃ w : List α, w ≠ [] ∧ wordTransformation A w = τ := by
  constructor
  · intro hτ
    refine Subsemigroup.closure_induction
      (p := fun x _ ↦ ∃ w : List α, w ≠ [] ∧ wordTransformation A w = x) ?_ ?_ hτ
    · rintro _ ⟨a, rfl⟩
      exact ⟨[a], List.cons_ne_nil a [], wordTransformation_singleton A a⟩
    · rintro _ _ _ _ ⟨u, hu, rfl⟩ ⟨v, _, rfl⟩
      exact ⟨u ++ v, List.append_ne_nil_of_left_ne_nil hu v, wordTransformation_append A u v⟩
  · rintro ⟨w, hw, rfl⟩
    exact wordTransformation_mem_transitionSemigroup A hw

/-- The transition semigroup is contained in the transition monoid. -/
theorem transitionSemigroup_subset_transitionMonoid (A : Cslib.FLTS Q α) :
    (transitionSemigroup A : Set (Function.End Q)ᵐᵒᵖ) ⊆ (transitionMonoid A : Set _) := by
  intro τ hτ
  obtain ⟨w, _, rfl⟩ := (mem_transitionSemigroup_iff_exists_nonempty_word A).mp hτ
  exact wordTransformation_mem_transitionMonoid A w

/-- A right-acting transformation `τ` is constant if all states map to the same state. -/
def IsConstTransformation (τ : (Function.End Q)ᵐᵒᵖ) : Prop :=
  ∀ q₁ q₂ : Q, τ.unop q₁ = τ.unop q₂

/-- Characterization of `IsConstTransformation`. -/
theorem isConstTransformation_iff {τ : (Function.End Q)ᵐᵒᵖ} :
    IsConstTransformation τ ↔ ∀ q₁ q₂ : Q, τ.unop q₁ = τ.unop q₂ := by
  rfl

/-- On a nonempty state set, `IsConstTransformation τ` is equivalent to having a constant value
`q₀` (i.e., `Q τ = {q₀}`). -/
theorem isConstTransformation_iff_exists [Nonempty Q] {τ : (Function.End Q)ᵐᵒᵖ} :
    IsConstTransformation τ ↔ ∃ q₀ : Q, ∀ q : Q, τ.unop q = q₀ := by
  constructor
  · intro h
    obtain ⟨q₁⟩ := ‹Nonempty Q›
    exact ⟨τ.unop q₁, fun q ↦ h q q₁⟩
  · rintro ⟨q₀, hq₀⟩ q₁ q₂
    rw [hq₀ q₁, hq₀ q₂]

/-- A word `w` is a reset word iff `wordTransformation A w` is constant. -/
theorem isConstTransformation_wordTransformation_iff (A : Cslib.FLTS Q α) (w : List α) :
    IsConstTransformation (wordTransformation A w) ↔ A.IsSyncTrace w := by
  rfl

/-- Equation (1) (`eq:rightzero`): every constant transformation is a right zero in
`(Function.End Q)ᵐᵒᵖ`. -/
theorem mul_const_eq {τ ζ : (Function.End Q)ᵐᵒᵖ} (hζ : IsConstTransformation ζ) :
    τ * ζ = ζ := by
  apply MulOpposite.unop_injective
  funext q
  exact hζ (τ.unop q) q

/-- Multiplying a constant transformation on the right by any transformation yields a constant
transformation. -/
theorem IsConstTransformation.mul_right {ζ : (Function.End Q)ᵐᵒᵖ} (hζ : IsConstTransformation ζ)
    (τ : (Function.End Q)ᵐᵒᵖ) : IsConstTransformation (ζ * τ) := by
  intro q₁ q₂
  change τ.unop (ζ.unop q₁) = τ.unop (ζ.unop q₂)
  rw [hζ q₁ q₂]

/-- Extending a reset word on the right preserves synchronization. -/
theorem isSyncTrace_append_right (A : Cslib.FLTS Q α) {u : List α} (hu : A.IsSyncTrace u)
    (v : List α) : A.IsSyncTrace (u ++ v) := by
  intro q₁ q₂
  rw [Cslib.FLTS.mtr_append_eq, Cslib.FLTS.mtr_append_eq, hu q₁ q₂]

/-- Extending a reset word on the left preserves synchronization. -/
theorem isSyncTrace_append_left (A : Cslib.FLTS Q α) (u : List α) {v : List α}
    (hv : A.IsSyncTrace v) : A.IsSyncTrace (u ++ v) := by
  intro q₁ q₂
  rw [Cslib.FLTS.mtr_append_eq, Cslib.FLTS.mtr_append_eq]
  exact hv (A.mtr q₁ u) (A.mtr q₂ u)

/-- A DFA is synchronizing iff its transition monoid contains a constant transformation. -/
theorem hasSyncTrace_iff_exists_const_mem_transitionMonoid (A : Cslib.FLTS Q α) :
    A.HasSyncTrace ↔ ∃ ζ ∈ transitionMonoid A, IsConstTransformation ζ := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨wordTransformation A w, wordTransformation_mem_transitionMonoid A w, hw⟩
  · rintro ⟨ζ, hζ_mem, hζ_const⟩
    obtain ⟨w, rfl⟩ := (mem_transitionMonoid_iff_exists_word A).mp hζ_mem
    exact ⟨w, hζ_const⟩

/-- Synchronization is a property of the transition monoid alone: two DFAs on the same state set
with equal transition monoids are simultaneously synchronizing or non-synchronizing. -/
theorem hasSyncTrace_iff_of_transitionMonoid_eq {α' : Type*} (A : Cslib.FLTS Q α)
    (A' : Cslib.FLTS Q α') (heq : transitionMonoid A = transitionMonoid A') :
    A.HasSyncTrace ↔ A'.HasSyncTrace := by
  rw [hasSyncTrace_iff_exists_const_mem_transitionMonoid,
    hasSyncTrace_iff_exists_const_mem_transitionMonoid, heq]

/-- For a synchronizing DFA, the kernel of its transition monoid equals the set of constant
transformations in `transitionMonoid A`. -/
theorem semigroupKernel_transitionMonoid_eq_const (A : Cslib.FLTS Q α) (hsync : A.HasSyncTrace) :
    semigroupKernel (transitionMonoid A) =
      {ζ : transitionMonoid A | IsConstTransformation ζ.1} := by
  let C : Set (transitionMonoid A) := {ζ : transitionMonoid A | IsConstTransformation ζ.1}
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_const⟩ :=
    (hasSyncTrace_iff_exists_const_mem_transitionMonoid A).mp hsync
  have hC_ideal : IsSemigroupIdeal C := by
    refine ⟨⟨⟨ζ₀, hζ₀_mem⟩, hζ₀_const⟩, ?_, ?_⟩
    · intro τ ζ hζ
      change IsConstTransformation (τ.1 * ζ.1)
      rw [mul_const_eq hζ]
      exact hζ
    · intro τ ζ hζ
      exact hζ.mul_right τ.1
  have hC_min : ∀ I : Set (transitionMonoid A), IsSemigroupIdeal I → C ⊆ I := by
    intro I hI ζ hζ
    obtain ⟨x, hx⟩ := hI.nonempty
    have heq : x * ζ = ζ := Subtype.ext (mul_const_eq hζ)
    rw [← heq]
    exact hI.mul_mem_right ζ x hx
  exact (eq_semigroupKernel_of_isSemigroupIdeal hC_ideal hC_min).symm

/-- **Lemma 1 (`lem:kernel`)**: A DFA with finite state set is synchronizing if and only if the
kernel of its transition monoid consists of constant transformations. -/
theorem hasSyncTrace_iff_semigroupKernel_const [Finite Q] (A : Cslib.FLTS Q α) :
    A.HasSyncTrace ↔
      ∀ ζ ∈ semigroupKernel (transitionMonoid A), IsConstTransformation ζ.1 := by
  constructor
  · intro hsync ζ hζ
    rw [semigroupKernel_transitionMonoid_eq_const A hsync] at hζ
    exact hζ
  · intro hconst
    have : Finite (Function.End Q)ᵐᵒᵖ :=
      Finite.of_equiv (Q → Q) MulOpposite.opEquiv
    have : Nonempty (transitionMonoid A) := ⟨1⟩
    obtain ⟨ζ, hζ⟩ := (isSemigroupIdeal_semigroupKernel (S := transitionMonoid A)).nonempty
    exact (hasSyncTrace_iff_exists_const_mem_transitionMonoid A).mpr
      ⟨ζ.1, ζ.2, hconst ζ hζ⟩

/-- A DFA is a DS-automaton if its transition monoid belongs to `DS` (its regular `D`-classes
form subsemigroups). -/
def IsDSAutomaton (A : Cslib.FLTS Q α) : Prop :=
  IsDS (transitionMonoid A)

/-- Characterization of `IsDSAutomaton`. -/
theorem isDSAutomaton_iff (A : Cslib.FLTS Q α) :
    IsDSAutomaton A ↔ IsDS (transitionMonoid A) := by
  rfl

end TransitionMonoid

/-! ### The Synchronization Game and A-Automata (Sections 1 & 3) -/

section SyncGame

variable {Q : Type u} {α : Type v}

/-- The word of length `n` produced by alternating moves of Alice (`σA`, on even indices
`0, 2, 4, ...`) and Bob (`σB`, on odd indices `1, 3, 5, ...`). -/
def playWord (σA σB : List α → α) : ℕ → List α
  | 0 => []
  | n + 1 =>
    let w := playWord σA σB n
    w ++ [if n % 2 = 0 then σA w else σB w]

/-- At step `0`, the played word is empty. -/
@[simp]
theorem playWord_zero (σA σB : List α → α) : playWord σA σB 0 = [] := by rfl

/-- Step `n + 1` appends one letter according to whose turn it is. -/
theorem playWord_succ (σA σB : List α → α) (n : ℕ) :
    playWord σA σB (n + 1) =
      playWord σA σB n ++ [if n % 2 = 0 then σA (playWord σA σB n) else σB (playWord σA σB n)] := by
  rfl

/-- The length of `playWord σA σB n` is `n`. -/
@[simp]
theorem playWord_length (σA σB : List α → α) (n : ℕ) :
    (playWord σA σB n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [playWord_succ, ih]

/-- Alice's move at step `2 * t + 1`. -/
theorem playWord_two_mul_add_one (σA σB : List α → α) (t : ℕ) :
    playWord σA σB (2 * t + 1) =
      playWord σA σB (2 * t) ++ [σA (playWord σA σB (2 * t))] := by
  simp [playWord_succ]

/-- Bob's reply at step `2 * t + 2`. -/
theorem playWord_two_mul_add_two (σA σB : List α → α) (t : ℕ) :
    playWord σA σB (2 * t + 2) =
      playWord σA σB (2 * t) ++
        [σA (playWord σA σB (2 * t)),
         σB (playWord σA σB (2 * t) ++ [σA (playWord σA σB (2 * t))])] := by
  calc
    playWord σA σB (2 * t + 2)
        = playWord σA σB (2 * t + 1) ++ [σB (playWord σA σB (2 * t + 1))] := by
          simp [playWord_succ]
    _ = (playWord σA σB (2 * t) ++ [σA (playWord σA σB (2 * t))]) ++
          [σB (playWord σA σB (2 * t) ++ [σA (playWord σA σB (2 * t))])] := by
          rw [playWord_two_mul_add_one]
    _ = _ := by simp [List.append_assoc]

/-- `σA` is a winning strategy for Alice (Synchronizer) in the synchronization game on `A` if
against every strategy `σB` for Bob, some finite prefix of the play is a reset word. -/
def AliceWinningStrategy (A : Cslib.FLTS Q α) (σA : List α → α) : Prop :=
  ∀ σB : List α → α, ∃ n : ℕ, A.IsSyncTrace (playWord σA σB n)

/-- Characterization of `AliceWinningStrategy`. -/
theorem aliceWinningStrategy_iff (A : Cslib.FLTS Q α) (σA : List α → α) :
    AliceWinningStrategy A σA ↔ ∀ σB : List α → α, ∃ n : ℕ, A.IsSyncTrace (playWord σA σB n) := by
  rfl

/-- `σB` is a winning strategy for Bob (Desynchronizer) in the synchronization game on `A` if
against every strategy `σA` for Alice, no finite prefix of the play is ever a reset word. -/
def BobWinningStrategy (A : Cslib.FLTS Q α) (σB : List α → α) : Prop :=
  ∀ σA : List α → α, ∀ n : ℕ, ¬ A.IsSyncTrace (playWord σA σB n)

/-- Characterization of `BobWinningStrategy`. -/
theorem bobWinningStrategy_iff (A : Cslib.FLTS Q α) (σB : List α → α) :
    BobWinningStrategy A σB ↔ ∀ σA : List α → α, ∀ n : ℕ, ¬ A.IsSyncTrace (playWord σA σB n) := by
  rfl

/-- A DFA is an A-automaton if Alice can guarantee synchronization in the synchronization game
(either trivially before any move when `[]` is already a reset word, or via a winning strategy). -/
def IsAAutomaton (A : Cslib.FLTS Q α) : Prop :=
  A.IsSyncTrace [] ∨ ∃ σA : List α → α, AliceWinningStrategy A σA

/-- Characterization of `IsAAutomaton`. -/
theorem isAAutomaton_iff (A : Cslib.FLTS Q α) :
    IsAAutomaton A ↔ A.IsSyncTrace [] ∨ ∃ σA : List α → α, AliceWinningStrategy A σA := by
  rfl

/-- On a nonempty alphabet, `IsAAutomaton A` is equivalent to the existence of a winning strategy
`σA : List α → α` for Alice. -/
theorem isAAutomaton_iff_exists_winningStrategy [Nonempty α] (A : Cslib.FLTS Q α) :
    IsAAutomaton A ↔ ∃ σA : List α → α, AliceWinningStrategy A σA := by
  constructor
  · rintro (h0 | ⟨σA, hσA⟩)
    · obtain ⟨a₀⟩ := ‹Nonempty α›
      exact ⟨fun _ ↦ a₀, fun _ ↦ ⟨0, h0⟩⟩
    · exact ⟨σA, hσA⟩
  · exact Or.inr

/-- Alice and Bob cannot both win the synchronization game on the same DFA. -/
theorem not_isAAutomaton_of_bobWinningStrategy {A : Cslib.FLTS Q α} {σB : List α → α}
    (hB : BobWinningStrategy A σB) : ¬ IsAAutomaton A := by
  rintro (h0 | ⟨σA, hA⟩)
  · exact hB (fun _ ↦ σB []) 0 h0
  · obtain ⟨n, hn⟩ := hA σB
    exact hB σA n hn

/-- Every A-automaton is synchronizing. -/
theorem IsAAutomaton.hasSyncTrace {A : Cslib.FLTS Q α} (hA : IsAAutomaton A) :
    A.HasSyncTrace := by
  rcases hA with h0 | ⟨σA, hσA⟩
  · exact ⟨[], h0⟩
  · obtain ⟨n, hn⟩ := hσA σA
    exact ⟨playWord σA σA n, hn⟩

/-- If `A` has at least two states and is synchronizing, its input alphabet must be nonempty. -/
theorem nonempty_alphabet_of_hasSyncTrace [Nontrivial Q] {A : Cslib.FLTS Q α}
    (hsync : A.HasSyncTrace) : Nonempty α := by
  obtain ⟨w, hw⟩ := hsync
  cases w with
  | nil =>
    obtain ⟨q₁, q₂, hne⟩ := exists_pair_ne Q
    exact absurd (hw q₁ q₂) hne
  | cons a _ => exact ⟨a⟩

/-- The set of states holding a token after playing word `w`, starting with a token on every
state in `Q` (Section 3). -/
def tokensAfter (A : Cslib.FLTS Q α) (w : List α) : Set Q :=
  Set.range (fun q ↦ A.mtr q w)

/-- Initially, every state holds a token. -/
@[simp]
theorem tokensAfter_nil (A : Cslib.FLTS Q α) :
    tokensAfter A [] = Set.univ := by
  ext q
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨q, rfl⟩⟩

/-- Playing letter `a` slides all tokens along `a`-edges and merges collisions. -/
theorem tokensAfter_concat (A : Cslib.FLTS Q α) (w : List α) (a : α) :
    tokensAfter A (w ++ [a]) = (fun q ↦ A.tr q a) '' tokensAfter A w := by
  ext q
  simp only [tokensAfter, Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨q₀, rfl⟩
    exact ⟨A.mtr q₀ w, ⟨q₀, rfl⟩, Cslib.FLTS.mtr_concat_eq.symm⟩
  · rintro ⟨q₁, ⟨q₀, rfl⟩, rfl⟩
    exact ⟨q₀, Cslib.FLTS.mtr_concat_eq⟩

/-- A word `w` is a reset word iff at most one token remains in `tokensAfter A w`. -/
theorem isSyncTrace_iff_tokensAfter_subsingleton (A : Cslib.FLTS Q α) (w : List α) :
    A.IsSyncTrace w ↔ (tokensAfter A w).Subsingleton := by
  constructor
  · rintro hw _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩
    exact hw q₁ q₂
  · intro h q₁ q₂
    exact h ⟨q₁, rfl⟩ ⟨q₂, rfl⟩

/-- On a finite nonempty state set, `w` is a reset word iff exactly one token remains. -/
theorem isSyncTrace_iff_tokensAfter_card_eq_one [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Cslib.FLTS Q α) (w : List α) :
    A.IsSyncTrace w ↔ (Finset.univ.image (fun q ↦ A.mtr q w)).card = 1 := by
  rw [Finset.card_eq_one]
  constructor
  · intro hw
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    refine ⟨A.mtr q₀ w, ?_⟩
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨q', hq'⟩ ↦ hq' ▸ hw q' q₀, fun hq ↦ ⟨q₀, hq.symm⟩⟩
  · rintro ⟨r, hr⟩ q₁ q₂
    have h1 : A.mtr q₁ w ∈ ({r} : Finset Q) := hr ▸ Finset.mem_image_of_mem _ (Finset.mem_univ q₁)
    have h2 : A.mtr q₂ w ∈ ({r} : Finset Q) := hr ▸ Finset.mem_image_of_mem _ (Finset.mem_univ q₂)
    rw [Finset.mem_singleton] at h1 h2
    exact h1.trans h2.symm

/-- On a finite nonempty state set, `w` fails to synchronize `A` iff at least two tokens remain. -/
theorem not_isSyncTrace_iff_two_le_tokensAfter_card [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : Cslib.FLTS Q α) (w : List α) :
    ¬ A.IsSyncTrace w ↔ 2 ≤ (Finset.univ.image (fun q ↦ A.mtr q w)).card := by
  rw [isSyncTrace_iff_tokensAfter_card_eq_one]
  have hpos : 0 < (Finset.univ.image (fun q ↦ A.mtr q w)).card :=
    Finset.card_pos.mpr (Finset.univ_nonempty.image _)
  omega

end SyncGame

end Papers.arxiv_2409_06971
