module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fernando Casas Torres, "Completely
   Reachable Almost Group Automata", arXiv:2409.19172, https://arxiv.org/abs/2409.19172.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.FLTS.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.OrderOfElement

/-!
# Completely Reachable Almost Group Automata: Core Definitions

Core definitions and basic API for `arXiv:2409.19172` (*Completely Reachable Almost Group
Automata* by David Fernando Casas Torres, Section 2).

An automaton $\mathcal{A} = \langle Q, \Sigma, \delta \rangle$ is represented canonically by
`Cslib.FLTS Q α` (`tr : Q → Σ → Q` and extended word action `mtr : Q → List α → Q`). Permutation
groups, blocks of imprimitivity, stabilizers, and normal cores reuse `Equiv.Perm Q`,
`MulAction.IsBlock`, `MulAction.IsTrivialBlock`, `MulAction.IsPreprimitive`,
`MulAction.stabilizer`, and `Subgroup.normalCore` from Mathlib.

## Main definitions

- `wordAct`, `setAct`, `IsReachable`, `IsSynchronizing`, `IsCompletelyReachable`: word and subset
  actions and reachability notions on `Cslib.FLTS Q α`.
- `exclSet`, `defect`, `duplSet`, `collSet`, `IsWordInvariant`, `IsLetterInvariant`: excluded,
  duplicated, and collapsed sets, defect, and invariance.
- `IsNonTrivialBlock`, `IsImprimitivitySystem`, `blockSystemCore`, `blockCore`,
  `ActsTransitivelyOn`: permutation-group imprimitivity systems and cores.
- `AlmostPermAutomaton`, `AlmostPermAutomaton.toFLTS`, `AlmostPermAutomaton.permGroup`,
  `AlmostPermAutomaton.exclState`, `AlmostPermAutomaton.duplState`,
  `AlmostPermAutomaton.IsAlmostGroup`, `AlmostPermAutomaton.IsStandardized`: almost-permutation
  and standardized almost-group automata.

## Main results

- `defect_eq_sum_fiber_pred`: excess preimage counting formula relating defect to duplicated states.
- `defect_one_unique_excl_dupl_coll`: for a defect-1 map, excluded and duplicated sets are
  disjoint singletons and the collapsed set has cardinality `2`.
- `AlmostPermAutomaton.mem_permGroup_iff_exists_word`: elements of the generated permutation group
  are precisely the actions of words over `α₀`.
- `AlmostPermAutomaton.exists_standardized_equiv`: standardization preserves complete reachability
  (Section 2).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2409_19172

section GeneralAutomaton

variable {Q : Type*} {α : Type*}

/-- Action of a word `w : List Σ` on a state `q : Q` in an automaton `A : Cslib.FLTS Q Σ`. -/
def wordAct (A : Cslib.FLTS Q α) (w : List α) (q : Q) : Q :=
  A.mtr q w

@[simp]
theorem wordAct_nil (A : Cslib.FLTS Q α) (q : Q) : wordAct A [] q = q := by
  rfl

@[simp]
theorem wordAct_singleton (A : Cslib.FLTS Q α) (a : α) (q : Q) :
    wordAct A [a] q = A.tr q a := by
  rfl

theorem wordAct_append (A : Cslib.FLTS Q α) (u v : List α) (q : Q) :
    wordAct A (u ++ v) q = wordAct A v (wordAct A u q) :=
  Cslib.FLTS.mtr_append_eq

theorem wordAct_concat (A : Cslib.FLTS Q α) (u : List α) (a : α) (q : Q) :
    wordAct A (u ++ [a]) q = A.tr (wordAct A u q) a :=
  Cslib.FLTS.mtr_concat_eq

theorem wordAct_cons (A : Cslib.FLTS Q α) (a : α) (u : List α) (q : Q) :
    wordAct A (a :: u) q = wordAct A u (A.tr q a) := by
  rfl

/-- Image of a subset `P : Set Q` under the action of a word `w : List α`. -/
def setAct (A : Cslib.FLTS Q α) (P : Set Q) (w : List α) : Set Q :=
  wordAct A w '' P

theorem setAct_eq_image (A : Cslib.FLTS Q α) (P : Set Q) (w : List α) :
    setAct A P w = wordAct A w '' P := by
  rfl

theorem mem_setAct_iff (A : Cslib.FLTS Q α) (P : Set Q) (w : List α) (q : Q) :
    q ∈ setAct A P w ↔ ∃ p ∈ P, wordAct A w p = q := by
  rfl

@[simp]
theorem setAct_nil (A : Cslib.FLTS Q α) (P : Set Q) : setAct A P [] = P := by
  simp [setAct]

theorem setAct_append (A : Cslib.FLTS Q α) (P : Set Q) (u v : List α) :
    setAct A P (u ++ v) = setAct A (setAct A P u) v := by
  ext q
  simp only [setAct, Set.mem_image, exists_exists_and_eq_and, wordAct_append]

theorem setAct_concat (A : Cslib.FLTS Q α) (P : Set Q) (u : List α) (a : α) :
    setAct A P (u ++ [a]) = (fun q ↦ A.tr q a) '' setAct A P u := by
  rw [setAct_append]
  rfl

theorem setAct_univ (A : Cslib.FLTS Q α) (w : List α) :
    setAct A Set.univ w = Set.range (wordAct A w) := by
  simp [setAct]

theorem setAct_mono (A : Cslib.FLTS Q α) {P₁ P₂ : Set Q} (h : P₁ ⊆ P₂) (w : List α) :
    setAct A P₁ w ⊆ setAct A P₂ w :=
  Set.image_mono h

/-- A subset `P ⊆ Q` is reachable in `A` if `P = Q · w` for some word `w`. -/
def IsReachable (A : Cslib.FLTS Q α) (P : Set Q) : Prop :=
  ∃ w : List α, setAct A Set.univ w = P

theorem isReachable_iff (A : Cslib.FLTS Q α) (P : Set Q) :
    IsReachable A P ↔ ∃ w : List α, setAct A Set.univ w = P := by
  rfl

/-- An automaton `A` is synchronizing if some singleton `{q}` is reachable. -/
def IsSynchronizing (A : Cslib.FLTS Q α) : Prop :=
  ∃ q : Q, IsReachable A {q}

theorem isSynchronizing_iff (A : Cslib.FLTS Q α) :
    IsSynchronizing A ↔ ∃ q : Q, IsReachable A {q} := by
  rfl

/-- An automaton `A` is completely reachable if every non-empty subset of states is reachable. -/
def IsCompletelyReachable (A : Cslib.FLTS Q α) : Prop :=
  ∀ P : Set Q, P.Nonempty → IsReachable A P

theorem isCompletelyReachable_iff (A : Cslib.FLTS Q α) :
    IsCompletelyReachable A ↔ ∀ P : Set Q, P.Nonempty → IsReachable A P := by
  rfl

/-- The excluded set `excl(w)` of a word `w`: states with no preimage under `w`. -/
def exclSet (A : Cslib.FLTS Q α) (w : List α) : Set Q :=
  (Set.range (wordAct A w))ᶜ

theorem exclSet_eq_compl_range (A : Cslib.FLTS Q α) (w : List α) :
    exclSet A w = (Set.range (wordAct A w))ᶜ := by
  rfl

theorem mem_exclSet_iff (A : Cslib.FLTS Q α) (w : List α) (q : Q) :
    q ∈ exclSet A w ↔ ∀ p : Q, wordAct A w p ≠ q := by
  simp [exclSet, Set.mem_range]

theorem compl_exclSet (A : Cslib.FLTS Q α) (w : List α) :
    (exclSet A w)ᶜ = setAct A Set.univ w := by
  rw [exclSet, compl_compl, setAct_univ]

/-- The defect of a word `w` is the cardinality of its excluded set. -/
noncomputable def defect (A : Cslib.FLTS Q α) (w : List α) : ℕ :=
  (exclSet A w).ncard

theorem defect_eq_ncard (A : Cslib.FLTS Q α) (w : List α) :
    defect A w = (exclSet A w).ncard := by
  rfl

/-- The duplicated set `dupl(w)` of a word `w`: states with at least two preimages under `w`. -/
def duplSet (A : Cslib.FLTS Q α) (w : List α) : Set Q :=
  {q : Q | ∃ p₁ p₂ : Q, p₁ ≠ p₂ ∧ wordAct A w p₁ = q ∧ wordAct A w p₂ = q}

theorem mem_duplSet_iff (A : Cslib.FLTS Q α) (w : List α) (q : Q) :
    q ∈ duplSet A w ↔ ∃ p₁ p₂ : Q, p₁ ≠ p₂ ∧ wordAct A w p₁ = q ∧ wordAct A w p₂ = q := by
  rfl

theorem duplSet_subset_range (A : Cslib.FLTS Q α) (w : List α) :
    duplSet A w ⊆ Set.range (wordAct A w) := by
  rintro q ⟨p₁, _, _, hp₁, _⟩
  exact ⟨p₁, hp₁⟩

theorem disjoint_exclSet_duplSet (A : Cslib.FLTS Q α) (w : List α) :
    Disjoint (exclSet A w) (duplSet A w) := by
  rw [Set.disjoint_left]
  intro q hqex hqdu
  exact hqex (duplSet_subset_range A w hqdu)

/-- The collapsed set `coll(w)` of a word `w`: states whose image lies in `dupl(w)`. -/
def collSet (A : Cslib.FLTS Q α) (w : List α) : Set Q :=
  {p : Q | wordAct A w p ∈ duplSet A w}

theorem mem_collSet_iff (A : Cslib.FLTS Q α) (w : List α) (p : Q) :
    p ∈ collSet A w ↔ ∃ p' : Q, p' ≠ p ∧ wordAct A w p' = wordAct A w p := by
  constructor
  · rintro ⟨p₁, p₂, hne, h1, h2⟩
    by_cases hp : p₁ = p
    · exact ⟨p₂, by rwa [← hp, ne_comm], h2.trans h1.symm ▸ by rw [hp]⟩
    · exact ⟨p₁, hp, h1⟩
  · rintro ⟨p', hne, heq⟩
    exact ⟨p', p, hne, heq, rfl⟩

/-- A subset `P ⊆ Q` is invariant under a word `w` if `P · w ⊆ P`. -/
def IsWordInvariant (A : Cslib.FLTS Q α) (w : List α) (P : Set Q) : Prop :=
  setAct A P w ⊆ P

theorem isWordInvariant_iff (A : Cslib.FLTS Q α) (w : List α) (P : Set Q) :
    IsWordInvariant A w P ↔ setAct A P w ⊆ P := by
  rfl

/-- A subset `P ⊆ Q` is invariant under a letter `a` if `P · a ⊆ P`. -/
def IsLetterInvariant (A : Cslib.FLTS Q α) (a : α) (P : Set Q) : Prop :=
  (fun q ↦ A.tr q a) '' P ⊆ P

theorem isLetterInvariant_iff (A : Cslib.FLTS Q α) (a : α) (P : Set Q) :
    IsLetterInvariant A a P ↔ (fun q ↦ A.tr q a) '' P ⊆ P := by
  rfl

theorem isLetterInvariant_iff_isWordInvariant (A : Cslib.FLTS Q α) (a : α) (P : Set Q) :
    IsLetterInvariant A a P ↔ IsWordInvariant A [a] P := by
  rfl

theorem exclSet_append_subset (A : Cslib.FLTS Q α) (u v : List α) :
    exclSet A (u ++ v) ⊆ wordAct A v '' exclSet A u ∪ exclSet A v := by
  intro q hq
  by_cases hqv : q ∈ Set.range (wordAct A v)
  · left
    obtain ⟨x, rfl⟩ := hqv
    refine ⟨x, ?_, rfl⟩
    intro hx
    obtain ⟨p, rfl⟩ := hx
    exact hq ⟨p, wordAct_append A u v p⟩
  · right
    exact hqv

theorem duplSet_image_subset_duplSet_append (A : Cslib.FLTS Q α) (u v : List α) :
    wordAct A v '' duplSet A u ⊆ duplSet A (u ++ v) := by
  rintro _ ⟨q, ⟨p₁, p₂, hne, h1, h2⟩, rfl⟩
  exact ⟨p₁, p₂, hne, by rw [wordAct_append, h1], by rw [wordAct_append, h2]⟩

theorem exclSet_append_of_bijective (A : Cslib.FLTS Q α) (u v : List α)
    (hv : Function.Bijective (wordAct A v)) :
    exclSet A (u ++ v) = wordAct A v '' exclSet A u := by
  ext q
  constructor
  · intro hq
    obtain ⟨x, rfl⟩ := hv.surjective q
    refine ⟨x, ?_, rfl⟩
    intro ⟨p, hp⟩
    exact hq ⟨p, by rw [wordAct_append, hp]⟩
  · rintro ⟨x, hx, rfl⟩ ⟨p, hp⟩
    rw [wordAct_append] at hp
    exact hx ⟨p, hv.injective hp⟩

theorem duplSet_append_of_bijective (A : Cslib.FLTS Q α) (u v : List α)
    (hv : Function.Bijective (wordAct A v)) :
    duplSet A (u ++ v) = wordAct A v '' duplSet A u := by
  ext q
  constructor
  · rintro ⟨p₁, p₂, hne, h1, h2⟩
    rw [wordAct_append] at h1 h2
    refine ⟨wordAct A u p₁, ⟨p₁, p₂, hne, rfl, hv.injective (h2.trans h1.symm)⟩, h1⟩
  · exact fun h ↦ duplSet_image_subset_duplSet_append A u v h

theorem defect_append_of_bijective (A : Cslib.FLTS Q α) (u v : List α)
    (hv : Function.Bijective (wordAct A v)) :
    defect A (u ++ v) = defect A u := by
  rw [defect, exclSet_append_of_bijective A u v hv, Set.ncard_image_of_injective _ hv.injective,
    defect]

theorem exclSet_append_of_surjective_left (A : Cslib.FLTS Q α) (u v : List α)
    (hu : Function.Surjective (wordAct A u)) :
    exclSet A (u ++ v) = exclSet A v := by
  ext q
  simp only [exclSet, Set.mem_compl_iff, Set.mem_range, wordAct_append]
  constructor
  · rintro h ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := hu x
    exact h ⟨p, rfl⟩
  · rintro h ⟨p, rfl⟩
    exact h ⟨wordAct A u p, rfl⟩

theorem duplSet_append_of_bijective_left (A : Cslib.FLTS Q α) (u v : List α)
    (hu : Function.Bijective (wordAct A u)) :
    duplSet A (u ++ v) = duplSet A v := by
  ext q
  simp only [duplSet, Set.mem_ofPred_eq, wordAct_append]
  constructor
  · rintro ⟨p₁, p₂, hne, h1, h2⟩
    exact ⟨wordAct A u p₁, wordAct A u p₂, fun heq ↦ hne (hu.injective heq), h1, h2⟩
  · rintro ⟨x₁, x₂, hne, h1, h2⟩
    obtain ⟨p₁, rfl⟩ := hu.surjective x₁
    obtain ⟨p₂, rfl⟩ := hu.surjective x₂
    exact ⟨p₁, p₂, fun heq ↦ hne (congrArg _ heq), h1, h2⟩

theorem defect_le_defect_append [Finite Q] (A : Cslib.FLTS Q α) (u v : List α) :
    defect A u ≤ defect A (u ++ v) := by
  classical
  have := Fintype.ofFinite Q
  have h1 : (Set.range (wordAct A (u ++ v))).ncard ≤ (Set.range (wordAct A u)).ncard := by
    have hsub : Set.range (wordAct A (u ++ v)) = wordAct A v '' Set.range (wordAct A u) := by
      ext q
      simp [wordAct_append]
    rw [hsub]
    exact Set.ncard_image_le (Set.toFinite _)
  have h2 := Set.ncard_add_ncard_compl (Set.range (wordAct A u))
  have h3 := Set.ncard_add_ncard_compl (Set.range (wordAct A (u ++ v)))
  simp only [defect, exclSet]
  omega

theorem defect_append_le_add [Finite Q] (A : Cslib.FLTS Q α) (u v : List α) :
    defect A (u ++ v) ≤ defect A u + defect A v := by
  have hsub := exclSet_append_subset A u v
  calc
    defect A (u ++ v) = (exclSet A (u ++ v)).ncard := rfl
    _ ≤ (wordAct A v '' exclSet A u ∪ exclSet A v).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (wordAct A v '' exclSet A u).ncard + (exclSet A v).ncard :=
      Set.ncard_union_le _ _
    _ ≤ (exclSet A u).ncard + (exclSet A v).ncard :=
      Nat.add_le_add_right (Set.ncard_image_le (Set.toFinite _)) _

/-- Excess preimage counting formula for any map `f : Q → Q` on a finite type `Q`:
the sum of `|f⁻¹(z)| - 1` over `z ∈ range f` equals `|(range f)ᶜ|`. -/
theorem ncard_compl_range_eq_sum_fiber_pred [Fintype Q] [DecidableEq Q] (f : Q → Q) :
    (Set.range f)ᶜ.ncard =
      ∑ z ∈ Finset.univ.image f, ((Finset.univ.filter fun p ↦ f p = z).card - 1) := by
  have hrange : (Set.range f).toFinset = Finset.univ.image f := by
    ext z; simp
  have hcard_range : (Set.range f).ncard = (Finset.univ.image f).card := by
    rw [Set.ncard_eq_toFinset_card', hrange]
  have hsum_card : ∑ z ∈ Finset.univ.image f, (Finset.univ.filter fun p ↦ f p = z).card =
      Fintype.card Q := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have hpos : ∀ z ∈ Finset.univ.image f,
      1 ≤ (Finset.univ.filter fun p ↦ f p = z).card := by
    intro z hz
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.card_pos.mpr ⟨p, by simp⟩
  have hsum_pred :
      (∑ z ∈ Finset.univ.image f, ((Finset.univ.filter fun p ↦ f p = z).card - 1)) +
        (Finset.univ.image f).card = Fintype.card Q := by
    have h1 :
        ∑ z ∈ Finset.univ.image f, ((Finset.univ.filter fun p ↦ f p = z).card - 1 + 1) =
          ∑ z ∈ Finset.univ.image f, (Finset.univ.filter fun p ↦ f p = z).card := by
      refine Finset.sum_congr rfl fun z hz ↦ Nat.sub_add_cancel (hpos z hz)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hcompl := Set.ncard_add_ncard_compl (Set.range f)
  rw [Nat.card_eq_fintype_card, hcard_range] at hcompl
  omega

/-- Any map of defect 1 on a finite set has a unique excluded state, a unique duplicated state
(distinct from the excluded state), and a collapsed set of cardinality 2. -/
theorem defect_one_structure [Finite Q] {f : Q → Q} (hf : (Set.range f)ᶜ.ncard = 1) :
    ∃ e d : Q, e ≠ d ∧
      (Set.range f)ᶜ = {e} ∧
      {q : Q | ∃ p₁ p₂ : Q, p₁ ≠ p₂ ∧ f p₁ = q ∧ f p₂ = q} = {d} ∧
      (f ⁻¹' {d}).ncard = 2 := by
  classical
  have := Fintype.ofFinite Q
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp hf
  have hsum := ncard_compl_range_eq_sum_fiber_pred f
  rw [hf] at hsum
  have hpos_exists : ∃ d ∈ Finset.univ.image f,
      0 < (Finset.univ.filter fun p ↦ f p = d).card - 1 := by
    by_contra hno
    push Not at hno
    have hzero :
        ∑ z ∈ Finset.univ.image f, ((Finset.univ.filter fun p ↦ f p = z).card - 1) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ Nat.eq_zero_of_le_zero (hno z hz)
    omega
  obtain ⟨d, hd_mem, hd_pos⟩ := hpos_exists
  have hd_eq : (Finset.univ.filter fun p ↦ f p = d).card - 1 = 1 := by
    have hle : (Finset.univ.filter fun p ↦ f p = d).card - 1 ≤ 1 := by
      have := Finset.single_le_sum (f := fun z ↦ (Finset.univ.filter fun p ↦ f p = z).card - 1)
        (fun _ _ ↦ Nat.zero_le _) hd_mem
      omega
    omega
  have hother : ∀ z ∈ Finset.univ.image f, z ≠ d →
      (Finset.univ.filter fun p ↦ f p = z).card - 1 = 0 := by
    intro z hz hne
    have htwo :
        ((Finset.univ.filter fun p ↦ f p = d).card - 1) +
          ((Finset.univ.filter fun p ↦ f p = z).card - 1) ≤ 1 := by
      have hsub : ({d, z} : Finset Q) ⊆ Finset.univ.image f := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun z ↦ (Finset.univ.filter fun p ↦ f p = z).card - 1) hsub
        (fun _ _ _ ↦ Nat.zero_le _)
      rw [Finset.sum_pair hne.symm] at this
      omega
    omega
  have hd_card : (Finset.univ.filter fun p ↦ f p = d).card = 2 := by omega
  have he_ne_d : e ≠ d := by
    intro h
    subst h
    have he_not : e ∉ Set.range f := by
      have : e ∈ (Set.range f)ᶜ := by rw [he]; exact Set.mem_singleton e
      exact this
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hd_mem
    exact he_not ⟨p, hp⟩
  refine ⟨e, d, he_ne_d, he, ?_, ?_⟩
  · ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p₁, p₂, hne, h1, h2⟩
      have hq_mem : q ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨p₁, Finset.mem_univ _, h1⟩
      have hge2 : 2 ≤ (Finset.univ.filter fun p ↦ f p = q).card := by
        have hsub : ({p₁, p₂} : Finset Q) ⊆ Finset.univ.filter fun p ↦ f p = q := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [h1, h2]
        simpa [Finset.card_pair hne] using Finset.card_le_card hsub
      by_contra hqd
      have := hother q hq_mem hqd
      omega
    · rintro rfl
      have h1lt : 1 < (Finset.univ.filter fun p ↦ f p = q).card := by omega
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1lt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact ⟨p₁, p₂, hne, hp₁, hp₂⟩
  · have hpre : (f ⁻¹' {d}).toFinset = Finset.univ.filter fun p ↦ f p = d := by
      ext p; simp
    rw [Set.ncard_eq_toFinset_card', hpre, hd_card]

theorem defect_one_word_structure [Finite Q] (A : Cslib.FLTS Q α) {w : List α}
    (hw : defect A w = 1) :
    ∃ e d : Q, e ≠ d ∧ exclSet A w = {e} ∧ duplSet A w = {d} ∧ (collSet A w).ncard = 2 := by
  obtain ⟨e, d, hne, he, hd, hcard⟩ := defect_one_structure hw
  refine ⟨e, d, hne, he, hd, ?_⟩
  have hcoll : collSet A w = wordAct A w ⁻¹' {d} := by
    ext p
    have hd' : duplSet A w = {d} := hd
    simp [collSet, hd']
  rw [hcoll]
  exact hcard

theorem defect_eq_zero_iff_bijective [Finite Q] (A : Cslib.FLTS Q α) (w : List α) :
    defect A w = 0 ↔ Function.Bijective (wordAct A w) := by
  have h1 : defect A w = 0 ↔ exclSet A w = ∅ := Set.ncard_eq_zero (Set.toFinite _)
  rw [h1, exclSet, Set.compl_empty_iff, Set.range_eq_univ]
  exact Finite.surjective_iff_bijective (f := wordAct A w)

theorem duplSet_nonempty_of_defect_pos [Finite Q] (A : Cslib.FLTS Q α) {w : List α}
    (hw : 0 < defect A w) : (duplSet A w).Nonempty := by
  classical
  have := Fintype.ofFinite Q
  have hsum := ncard_compl_range_eq_sum_fiber_pred (wordAct A w)
  change defect A w = _ at hsum
  have hex : ∃ z ∈ Finset.univ.image (wordAct A w),
      0 < (Finset.univ.filter fun p ↦ wordAct A w p = z).card - 1 := by
    by_contra hno
    push Not at hno
    have hzero :
        ∑ z ∈ Finset.univ.image (wordAct A w),
          ((Finset.univ.filter fun p ↦ wordAct A w p = z).card - 1) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ Nat.eq_zero_of_le_zero (hno z hz)
    omega
  obtain ⟨z, _, hz⟩ := hex
  have h1lt : 1 < (Finset.univ.filter fun p ↦ wordAct A w p = z).card := by omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h1lt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
  exact ⟨z, p₁, p₂, hne, hp₁, hp₂⟩

end GeneralAutomaton

section ImprimitivityDefs

variable {Q : Type*}

/-- A non-trivial block of imprimitivity of `G ≤ S_Q`: a non-empty `G`-block that is neither a
singleton nor the full state set `Set.univ`. -/
def IsNonTrivialBlock (G : Subgroup (Equiv.Perm Q)) (B : Set Q) : Prop :=
  B.Nonempty ∧ MulAction.IsBlock G B ∧ ¬ MulAction.IsTrivialBlock B

theorem isNonTrivialBlock_iff {G : Subgroup (Equiv.Perm Q)} {B : Set Q} :
    IsNonTrivialBlock G B ↔
      B.Nonempty ∧ MulAction.IsBlock G B ∧ ¬ B.Subsingleton ∧ B ≠ Set.univ := by
  simp [IsNonTrivialBlock, MulAction.IsTrivialBlock, not_or]

theorem IsNonTrivialBlock.compl_nonempty {G : Subgroup (Equiv.Perm Q)} {B : Set Q}
    (hB : IsNonTrivialBlock G B) : Bᶜ.Nonempty := by
  rw [Set.nonempty_compl]
  exact (isNonTrivialBlock_iff.mp hB).2.2.2

theorem IsNonTrivialBlock.two_le_ncard [Finite Q] {G : Subgroup (Equiv.Perm Q)} {B : Set Q}
    (hB : IsNonTrivialBlock G B) : 2 ≤ B.ncard := by
  have hnsub := (isNonTrivialBlock_iff.mp hB).2.2.1
  rw [Set.not_subsingleton_iff] at hnsub
  obtain ⟨x, hx, y, hy, hne⟩ := hnsub
  have hsub : ({x, y} : Set Q) ⊆ B := by
    rintro z (rfl | rfl) <;> assumption
  have hcard := Set.ncard_le_ncard hsub (Set.toFinite B)
  rwa [Set.ncard_pair hne] at hcard

/-- A system of imprimitivity of `G ≤ S_Q` over `Q` is a `G`-invariant partition of `Q`
(equivalently, for transitive `G`, the `G`-orbit of a non-empty block). -/
def IsImprimitivitySystem (G : Subgroup (Equiv.Perm Q)) (ℬ : Set (Set Q)) : Prop :=
  Setoid.IsPartition ℬ ∧ ∀ g : G, ∀ B ∈ ℬ, g • B ∈ ℬ

theorem isImprimitivitySystem_iff {G : Subgroup (Equiv.Perm Q)} {ℬ : Set (Set Q)} :
    IsImprimitivitySystem G ℬ ↔ Setoid.IsPartition ℬ ∧ ∀ g : G, ∀ B ∈ ℬ, g • B ∈ ℬ := by
  rfl

theorem IsImprimitivitySystem.isPartition {G : Subgroup (Equiv.Perm Q)} {ℬ : Set (Set Q)}
    (hℬ : IsImprimitivitySystem G ℬ) : Setoid.IsPartition ℬ :=
  hℬ.1

theorem IsImprimitivitySystem.smul_mem {G : Subgroup (Equiv.Perm Q)} {ℬ : Set (Set Q)}
    (hℬ : IsImprimitivitySystem G ℬ) (g : G) {B : Set Q} (hB : B ∈ ℬ) : g • B ∈ ℬ :=
  hℬ.2 g B hB

theorem IsImprimitivitySystem.isBlock {G : Subgroup (Equiv.Perm Q)} {ℬ : Set (Set Q)}
    (hℬ : IsImprimitivitySystem G ℬ) {B : Set Q} (hB : B ∈ ℬ) : MulAction.IsBlock G B := by
  rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
  intro g
  have hgB : g • B ∈ ℬ := hℬ.2 g B hB
  by_cases heq : g • B = B
  · exact Or.inl heq
  · right
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have huniq := hℬ.1.2 x
    obtain ⟨C, ⟨hCℬ, hxC⟩, hCuniq⟩ := huniq
    have h1 : g • B = C := hCuniq (g • B) ⟨hgB, hx1⟩
    have h2 : B = C := hCuniq B ⟨hB, hx2⟩
    exact heq (h1.trans h2.symm)

theorem IsImprimitivitySystem.isBlockSystem {G : Subgroup (Equiv.Perm Q)} {ℬ : Set (Set Q)}
    (hℬ : IsImprimitivitySystem G ℬ) : MulAction.IsBlockSystem G ℬ :=
  ⟨hℬ.1, fun _ hB ↦ hℬ.isBlock hB⟩

theorem IsImprimitivitySystem.eq_orbit {G : Subgroup (Equiv.Perm Q)} [MulAction.IsPretransitive G Q]
    {ℬ : Set (Set Q)} (hℬ : IsImprimitivitySystem G ℬ) {B : Set Q} (hB : B ∈ ℬ) :
    ℬ = MulAction.orbit G B := by
  ext C
  constructor
  · intro hC
    have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hℬ.1.1 (h ▸ hB)
    have hCne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hℬ.1.1 (h ▸ hC)
    obtain ⟨b, hb⟩ := hBne
    obtain ⟨c, hc⟩ := hCne
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G b c
    refine ⟨g, ?_⟩
    have hgB : g • B ∈ ℬ := hℬ.2 g B hB
    have hc_mem : c ∈ g • B := ⟨b, hb, hg⟩
    obtain ⟨D, _, hDuniq⟩ := hℬ.1.2 c
    exact (hDuniq (g • B) ⟨hgB, hc_mem⟩).trans (hDuniq C ⟨hC, hc⟩).symm
  · rintro ⟨g, rfl⟩
    exact hℬ.2 g B hB

theorem isImprimitivitySystem_orbit {G : Subgroup (Equiv.Perm Q)} [MulAction.IsPretransitive G Q]
    {B : Set Q} (hB : MulAction.IsBlock G B) (hBne : B.Nonempty) :
    IsImprimitivitySystem G (MulAction.orbit G B) := by
  refine ⟨(hB.isBlockSystem hBne).1, ?_⟩
  rintro g _ ⟨h, rfl⟩
  exact ⟨g * h, by simp [mul_smul]⟩

/-- Definition 1 (`def:core system of impr`): the core `Cr(ℬ)` of an imprimitivity system `ℬ` is
the intersection of all setwise stabilizers `St_G(B)` for `B ∈ ℬ`. -/
def blockSystemCore (G : Subgroup (Equiv.Perm Q)) (ℬ : Set (Set Q)) : Subgroup G :=
  ⨅ B ∈ ℬ, MulAction.stabilizer G B

theorem mem_blockSystemCore_iff {G : Subgroup (Equiv.Perm Q)} {ℬ : Set (Set Q)} {g : G} :
    g ∈ blockSystemCore G ℬ ↔ ∀ B ∈ ℬ, g ∈ MulAction.stabilizer G B := by
  simp [blockSystemCore]

/-- The core `Cr(B)` of a block `B`, defined as the normal core of `St_G(B)` in `G`. -/
def blockCore (G : Subgroup (Equiv.Perm Q)) (B : Set Q) : Subgroup G :=
  (MulAction.stabilizer G B).normalCore

theorem blockCore_eq_normalCore (G : Subgroup (Equiv.Perm Q)) (B : Set Q) :
    blockCore G B = (MulAction.stabilizer G B).normalCore := by
  rfl

/-- A subgroup `H ≤ G` acts transitively on a subset `B ⊆ Q` if for all `p, q ∈ B` there is
`h ∈ H` with `h • p = q`. -/
def ActsTransitivelyOn {G : Subgroup (Equiv.Perm Q)} (H : Subgroup G) (B : Set Q) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, ∃ h ∈ H, h • p = q

theorem actsTransitivelyOn_iff {G : Subgroup (Equiv.Perm Q)} {H : Subgroup G} {B : Set Q} :
    ActsTransitivelyOn H B ↔ ∀ p ∈ B, ∀ q ∈ B, ∃ h ∈ H, h • p = q := by
  rfl

end ImprimitivityDefs

section AlmostPermAutomaton

/-- An almost-permutation automaton `A = ⟨Q, α₀ ∪ {a}⟩`: every letter in `α₀` acts as a
permutation of the finite state set `Q`, and the distinguished letter `a` has defect 1. -/
@[ext]
structure AlmostPermAutomaton (Q : Type*) (α₀ : Type*) [Finite Q] where
  /-- Permutation action of each letter in `α₀`. -/
  permLetter : α₀ → Equiv.Perm Q
  /-- Action of the distinguished defect-1 letter `a`. -/
  defectLetter : Q → Q
  /-- The distinguished letter `a` has defect 1. -/
  defect_eq_one : (Set.range defectLetter)ᶜ.ncard = 1

namespace AlmostPermAutomaton

variable {Q : Type*} {α₀ : Type*} [Finite Q] (A : AlmostPermAutomaton Q α₀)

/-- View `A` as a `Cslib.FLTS` over the alphabet `Option α₀`, where `none` is the defect-1 letter
`a` and `some b` is the permutation letter `b ∈ α₀`. -/
def toFLTS : Cslib.FLTS Q (Option α₀) where
  tr q
    | none => A.defectLetter q
    | some b => A.permLetter b q

@[simp]
theorem toFLTS_tr_none (q : Q) : A.toFLTS.tr q none = A.defectLetter q := by rfl

@[simp]
theorem toFLTS_tr_some (b : α₀) (q : Q) : A.toFLTS.tr q (some b) = A.permLetter b q := by rfl

/-- The permutation group `G = ⟨α₀⟩ ≤ S_Q` generated by the permutation letters of `A`. -/
def permGroup : Subgroup (Equiv.Perm Q) :=
  Subgroup.closure (Set.range A.permLetter)

theorem permGroup_eq_closure : A.permGroup = Subgroup.closure (Set.range A.permLetter) := by
  rfl

theorem permLetter_mem_permGroup (b : α₀) : A.permLetter b ∈ A.permGroup :=
  Subgroup.subset_closure ⟨b, rfl⟩

/-- An almost-permutation automaton is an almost-group automaton if `G = ⟨α₀⟩` is transitive. -/
def IsAlmostGroup : Prop :=
  MulAction.IsPretransitive A.permGroup Q

theorem isAlmostGroup_iff : A.IsAlmostGroup ↔ MulAction.IsPretransitive A.permGroup Q := by
  rfl

theorem isLetterInvariant_none_iff (P : Set Q) :
    IsLetterInvariant A.toFLTS none P ↔ A.defectLetter '' P ⊆ P := by
  rfl

/-- The unique excluded state `e = excl(a)` of the defect-1 letter `a`. -/
noncomputable def exclState : Q :=
  (defect_one_structure A.defect_eq_one).choose

/-- The unique duplicated state `d = dupl(a)` of the defect-1 letter `a`. -/
noncomputable def duplState : Q :=
  (defect_one_structure A.defect_eq_one).choose_spec.choose

theorem exclState_ne_duplState : A.exclState ≠ A.duplState :=
  (defect_one_structure A.defect_eq_one).choose_spec.choose_spec.1

theorem compl_range_defectLetter : (Set.range A.defectLetter)ᶜ = {A.exclState} :=
  (defect_one_structure A.defect_eq_one).choose_spec.choose_spec.2.1

theorem exclSet_defectLetter : exclSet A.toFLTS [none] = {A.exclState} := by
  exact A.compl_range_defectLetter

theorem duplSet_defectLetter : duplSet A.toFLTS [none] = {A.duplState} :=
  (defect_one_structure A.defect_eq_one).choose_spec.choose_spec.2.2.1

theorem ncard_collSet_defectLetter : (collSet A.toFLTS [none]).ncard = 2 := by
  have h : collSet A.toFLTS [none] = A.defectLetter ⁻¹' {A.duplState} := by
    ext p
    simp [collSet, A.duplSet_defectLetter]
  rw [h]
  exact (defect_one_structure A.defect_eq_one).choose_spec.choose_spec.2.2.2

theorem exclState_notMem_range : A.exclState ∉ Set.range A.defectLetter := by
  have h : A.exclState ∈ (Set.range A.defectLetter)ᶜ := by
    rw [A.compl_range_defectLetter]
    exact Set.mem_singleton _
  exact h

theorem mem_range_defectLetter_iff (q : Q) : q ∈ Set.range A.defectLetter ↔ q ≠ A.exclState := by
  rw [← Set.notMem_compl_iff, A.compl_range_defectLetter, Set.mem_singleton_iff]

theorem defect_defectLetter : defect A.toFLTS [none] = 1 :=
  A.defect_eq_one

theorem nontrivial_state (A : AlmostPermAutomaton Q α₀) : Nontrivial Q :=
  ⟨⟨A.exclState, A.duplState, A.exclState_ne_duplState⟩⟩

theorem nonempty_state (A : AlmostPermAutomaton Q α₀) : Nonempty Q :=
  ⟨A.exclState⟩

/-- An almost-permutation automaton is standardized if `e ∈ coll(a)`, equivalently `e · a = d`. -/
def IsStandardized : Prop :=
  A.exclState ∈ collSet A.toFLTS [none]

theorem isStandardized_iff : A.IsStandardized ↔ A.defectLetter A.exclState = A.duplState := by
  simp [IsStandardized, collSet, A.duplSet_defectLetter]

/-- Every permutation word `u : List α₀` acts as an element of `A.permGroup`. -/
def permOfWord (u : List α₀) : Equiv.Perm Q :=
  u.foldl (fun g b ↦ A.permLetter b * g) 1

theorem permOfWord_apply (u : List α₀) (q : Q) :
    wordAct A.toFLTS (u.map some) q = A.permOfWord u q := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    simp only [List.map_cons, wordAct_cons, toFLTS_tr_some, ih, permOfWord, List.foldl_cons,
      mul_one]
    have hfold : ∀ (l : List α₀) (g : Equiv.Perm Q),
        l.foldl (fun acc c ↦ A.permLetter c * acc) g =
          l.foldl (fun acc c ↦ A.permLetter c * acc) 1 * g := by
      intro l
      induction l with
      | nil => intro g; simp
      | cons c l ihl =>
        intro g
        simp only [List.foldl_cons, mul_one]
        rw [ihl (A.permLetter c * g), ihl (A.permLetter c), mul_assoc]
    rw [hfold u (A.permLetter b)]
    rfl

theorem permOfWord_mem_permGroup (u : List α₀) : A.permOfWord u ∈ A.permGroup := by
  have hfold : ∀ (l : List α₀) (g : Equiv.Perm Q), g ∈ A.permGroup →
      l.foldl (fun acc c ↦ A.permLetter c * acc) g ∈ A.permGroup := by
    intro l
    induction l with
    | nil => intro g hg; exact hg
    | cons c l ihl =>
      intro g hg
      exact ihl _ (A.permGroup.mul_mem (Subgroup.subset_closure ⟨c, rfl⟩) hg)
  exact hfold u 1 A.permGroup.one_mem

theorem permOfWord_append (u v : List α₀) :
    A.permOfWord (u ++ v) = A.permOfWord v * A.permOfWord u := by
  ext q
  rw [← A.permOfWord_apply, List.map_append, wordAct_append, Equiv.Perm.mul_apply,
    A.permOfWord_apply, A.permOfWord_apply]

/-- Every element `g ∈ A.permGroup` is realized as the word action of some permutation word
`u.map some`. -/
theorem exists_word_of_mem_permGroup {g : Equiv.Perm Q} (hg : g ∈ A.permGroup) :
    ∃ u : List α₀, ∀ q : Q, wordAct A.toFLTS (u.map some) q = g q := by
  let S : Subgroup (Equiv.Perm Q) :=
    { carrier := {σ : Equiv.Perm Q | ∃ u : List α₀, A.permOfWord u = σ}
      one_mem' := ⟨[], rfl⟩
      mul_mem' := by
        rintro σ₁ σ₂ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
        exact ⟨u₂ ++ u₁, A.permOfWord_append u₂ u₁⟩
      inv_mem' := by
        rintro σ ⟨u, rfl⟩
        have hfin : IsOfFinOrder (A.permOfWord u) := isOfFinOrder_of_finite _
        have hpow : ∀ n : ℕ, ∃ v : List α₀, A.permOfWord v = (A.permOfWord u) ^ n := by
          intro n
          induction n with
          | zero => exact ⟨[], rfl⟩
          | succ n ihn =>
            obtain ⟨v, hv⟩ := ihn
            exact ⟨u ++ v, by rw [A.permOfWord_append, hv, pow_succ]⟩
        have hpos : 0 < orderOf (A.permOfWord u) := hfin.orderOf_pos
        obtain ⟨v, hv⟩ := hpow (orderOf (A.permOfWord u) - 1)
        refine ⟨v, ?_⟩
        rw [hv]
        have hmul : (A.permOfWord u) ^ (orderOf (A.permOfWord u) - 1) * A.permOfWord u = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        exact eq_inv_of_mul_eq_one_left hmul }
  have hle : A.permGroup ≤ S := by
    rw [permGroup, Subgroup.closure_le]
    rintro _ ⟨b, rfl⟩
    exact ⟨[b], by simp [permOfWord]⟩
  obtain ⟨u, hu⟩ := hle hg
  exact ⟨u, fun q ↦ by rw [A.permOfWord_apply, hu]⟩

theorem mem_permGroup_iff_exists_word (g : Equiv.Perm Q) :
    g ∈ A.permGroup ↔ ∃ u : List α₀, ∀ q : Q, wordAct A.toFLTS (u.map some) q = g q := by
  refine ⟨A.exists_word_of_mem_permGroup, ?_⟩
  rintro ⟨u, hu⟩
  have heq : g = A.permOfWord u := by
    ext q
    rw [← A.permOfWord_apply, hu]
  rw [heq]
  exact A.permOfWord_mem_permGroup u

/-- Every word `w` either consists solely of permutation letters (defect 0) or splits at its last
occurrence of `none` as `u ++ [none] ++ s.map some`. -/
theorem word_cases_last_defectLetter (w : List (Option α₀)) :
    (∃ s : List α₀, w = s.map some) ∨
      ∃ (u : List (Option α₀)) (s : List α₀), w = u ++ [none] ++ s.map some := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl ⟨[], rfl⟩
  | append_singleton w x ih =>
    cases x with
    | none =>
      exact Or.inr ⟨w, [], by simp⟩
    | some b =>
      rcases ih with ⟨s, rfl⟩ | ⟨u, s, rfl⟩
      · exact Or.inl ⟨s ++ [b], by simp⟩
      · exact Or.inr ⟨u, s ++ [b], by simp [List.append_assoc]⟩

theorem exclSet_concat_defectLetter_mem (u : List (Option α₀)) :
    A.exclState ∈ exclSet A.toFLTS (u ++ [none]) := by
  intro ⟨p, hp⟩
  rw [wordAct_concat, toFLTS_tr_none] at hp
  exact A.exclState_notMem_range ⟨wordAct A.toFLTS u p, hp⟩

/-- Pre-composing the defect-1 letter `a` with a permutation `σ ∈ G` yields an almost-permutation
automaton with the same permutation group, same excluded state, and identical reachability. -/
def standardizeWith (σ : Equiv.Perm Q) : AlmostPermAutomaton Q α₀ where
  permLetter := A.permLetter
  defectLetter := fun q ↦ A.defectLetter (σ q)
  defect_eq_one := by
    have hrange : Set.range (fun q ↦ A.defectLetter (σ q)) = Set.range A.defectLetter := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩; exact ⟨σ q, rfl⟩
      · rintro ⟨q, rfl⟩; exact ⟨σ.symm q, by simp⟩
    rw [hrange]
    exact A.defect_eq_one

theorem standardizeWith_permGroup (σ : Equiv.Perm Q) :
    (A.standardizeWith σ).permGroup = A.permGroup := by
  rfl

theorem standardizeWith_exclState (σ : Equiv.Perm Q) :
    (A.standardizeWith σ).exclState = A.exclState := by
  have h1 := (A.standardizeWith σ).compl_range_defectLetter
  have hrange : Set.range (A.standardizeWith σ).defectLetter = Set.range A.defectLetter := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨σ q, rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨σ.symm q, by simp [standardizeWith]⟩
  rw [hrange, A.compl_range_defectLetter] at h1
  exact Set.singleton_eq_singleton_iff.mp h1.symm

theorem standardizeWith_isReachable_iff {σ : Equiv.Perm Q} (hσ : σ ∈ A.permGroup) (P : Set Q) :
    IsReachable (A.standardizeWith σ).toFLTS P ↔ IsReachable A.toFLTS P := by
  obtain ⟨uσ, huσ⟩ := A.exists_word_of_mem_permGroup hσ
  obtain ⟨uσinv, huσinv⟩ := A.exists_word_of_mem_permGroup (A.permGroup.inv_mem hσ)
  have hsim1 : ∀ w : List (Option α₀), ∃ w' : List (Option α₀),
      ∀ q, wordAct (A.standardizeWith σ).toFLTS w q = wordAct A.toFLTS w' q := by
    intro w
    induction w with
    | nil => exact ⟨[], fun _ ↦ rfl⟩
    | cons x w ih =>
      obtain ⟨w', hw'⟩ := ih
      cases x with
      | none =>
        refine ⟨uσ.map some ++ [none] ++ w', fun q ↦ ?_⟩
        rw [wordAct_cons, toFLTS_tr_none, hw', wordAct_append, wordAct_concat, huσ]
        rfl
      | some b =>
        refine ⟨some b :: w', fun q ↦ ?_⟩
        rw [wordAct_cons, wordAct_cons, hw']
        rfl
  have hsim2 : ∀ w : List (Option α₀), ∃ w' : List (Option α₀),
      ∀ q, wordAct A.toFLTS w q = wordAct (A.standardizeWith σ).toFLTS w' q := by
    intro w
    induction w with
    | nil => exact ⟨[], fun _ ↦ rfl⟩
    | cons x w ih =>
      obtain ⟨w', hw'⟩ := ih
      cases x with
      | none =>
        refine ⟨uσinv.map some ++ [none] ++ w', fun q ↦ ?_⟩
        rw [wordAct_cons, toFLTS_tr_none, hw', wordAct_append, wordAct_concat]
        have hsame : ∀ (l : List α₀) (x : Q),
            wordAct (A.standardizeWith σ).toFLTS (l.map some) x =
              wordAct A.toFLTS (l.map some) x := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons b l ihl => intro x; exact ihl (A.permLetter b x)
        rw [hsame uσinv q, huσinv q, toFLTS_tr_none]
        simp [standardizeWith]
      | some b =>
        refine ⟨some b :: w', fun q ↦ ?_⟩
        rw [wordAct_cons, wordAct_cons, hw']
        rfl
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨w', hw'⟩ := hsim1 w
    refine ⟨w', ?_⟩
    simp only [setAct, funext hw']
  · rintro ⟨w, rfl⟩
    obtain ⟨w', hw'⟩ := hsim2 w
    refine ⟨w', ?_⟩
    simp only [setAct, funext hw']

/-- Standardization remark (Section 2): every almost-group automaton admits a standardized
almost-group automaton with the same permutation group, the same excluded state, and the exact
same complete reachability property. -/
theorem exists_standardized_equiv (hG : A.IsAlmostGroup) :
    ∃ σ ∈ A.permGroup,
      (A.standardizeWith σ).IsAlmostGroup ∧
      (A.standardizeWith σ).IsStandardized ∧
      (A.standardizeWith σ).exclState = A.exclState ∧
      (IsCompletelyReachable (A.standardizeWith σ).toFLTS ↔ IsCompletelyReachable A.toFLTS) := by
  have hcoll_ne : (collSet A.toFLTS [none]).Nonempty := by
    have hpos : 0 < (collSet A.toFLTS [none]).ncard := by
      rw [A.ncard_collSet_defectLetter]; omega
    exact Set.nonempty_of_ncard_ne_zero hpos.ne'
  obtain ⟨r, hr⟩ := hcoll_ne
  obtain ⟨⟨σ, hσ⟩, hσe⟩ := hG.exists_smul_eq A.exclState r
  refine ⟨σ, hσ, hG, ?_, A.standardizeWith_exclState σ, ?_⟩
  · rw [IsStandardized, A.standardizeWith_exclState σ, mem_collSet_iff]
    rw [mem_collSet_iff] at hr
    obtain ⟨r', hr'ne, hr'eq⟩ := hr
    refine ⟨σ⁻¹ r', ?_, ?_⟩
    · intro heq
      apply hr'ne
      have : σ A.exclState = r' := by rw [← heq]; simp
      exact this.symm.trans hσe
    · simp only [wordAct_singleton, toFLTS_tr_none, standardizeWith]
      rw [Equiv.Perm.inv_def, σ.apply_symm_apply, show σ A.exclState = r from hσe]
      exact hr'eq
  · exact forall₂_congr fun P _ ↦ A.standardizeWith_isReachable_iff hσ P

end AlmostPermAutomaton

end AlmostPermAutomaton

end Papers.arxiv_2409_19172
