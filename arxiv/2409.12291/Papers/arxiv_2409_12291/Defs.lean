module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The operator
   of relative complementation", arXiv:2409.12291, https://arxiv.org/abs/2409.12291. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Concept
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.Sublattice

/-!
# Core Definitions for the Operator of Relative Complementation

This module defines the complementation operators $x^+$, $A^+$ on bounded lattices, the relative
complementation operators $x^{ab}$, $A^{ab}$ on closed intervals $[a, b]$ of arbitrary lattices,
relative complementation of lattices, the induced complement sets $\overline{x}_{ab}$ and
$\widehat{x}_{ab}$, closed subsets $\mathrm{Cl}([a, b])$, and the set-level order relations
$\le_1$ and $=_1$.

## Main declarations

- `Papers.arxiv_2409_12291.complElem`, `Papers.arxiv_2409_12291.complSet`: the complement
  sets $x^+$ and $A^+$ of an element and a subset in a bounded lattice.
- `Papers.arxiv_2409_12291.relComplElem`, `Papers.arxiv_2409_12291.relComplSet`: the relative
  complement sets $x^{ab}$ and $A^{ab}$ in an interval $[a, b]$ of a lattice.
- `Papers.arxiv_2409_12291.IsRelativelyComplemented`: predicate stating that every element of
  every non-empty interval $[a, b]$ has at least one relative complement in $[a, b]$.
- `Papers.arxiv_2409_12291.setSup`, `Papers.arxiv_2409_12291.setInf`,
  `Papers.arxiv_2409_12291.upperInduced`, `Papers.arxiv_2409_12291.lowerInduced`: elementwise
  subset joins/meets and the induced sets $\overline{x}_{ab} = (x^+ \vee \{a\}) \wedge \{b\}$ and
  $\widehat{x}_{ab} = (x^+ \wedge \{b\}) \vee \{a\}$.
- `Papers.arxiv_2409_12291.IsClosedInInterval`, `Papers.arxiv_2409_12291.ClosedIntervalSet`:
  closed subsets $A \subseteq [a, b]$ satisfying $(A^{ab})^{ab} = A$.
- `Papers.arxiv_2409_12291.setLeOne`, `Papers.arxiv_2409_12291.setEqOne`: the set order
  relations $A \le_1 B$ and $A =_1 B$.

## Source correspondence

From `main.tex` (`arXiv:2409.12291`):

- Section 1 (Introduction, lines 76–90): `complElem`, `complSet`, `relComplElem`, `relComplSet`,
  `IsRelativelyComplemented`, `isRelativelyComplemented_iff_forall_nonempty`.
- Section 2 (Complemented lattices, lines 96–105): `setSup`, `setInf`, `upperInduced`,
  `lowerInduced`.
- Section 3 (Properties of the operator $^{ab}$, lines 215–231, 271): `IsClosedInInterval`,
  `ClosedIntervalSet`, `setLeOne`, `setEqOne`.
-/

@[expose] public section

namespace Papers.arxiv_2409_12291

section Complements

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The set $x^+ = \{y \in L \mid x \vee y = 1 \text{ and } x \wedge y = 0\}$ of all complements of
$x$ in a bounded lattice $L$. -/
def complElem (x : L) : Set L :=
  {y : L | IsCompl x y}

/-- Unfolding lemma for `complElem`. -/
lemma complElem_def (x : L) : complElem x = {y : L | IsCompl x y} := rfl

/-- Membership characterization for `complElem`. -/
@[simp, grind =]
lemma mem_complElem_iff {x y : L} : y ∈ complElem x ↔ x ⊔ y = ⊤ ∧ x ⊓ y = ⊥ := by
  simp [complElem, isCompl_iff, disjoint_iff, codisjoint_iff, and_comm]

/-- A bounded lattice is complemented if and only if $x^+$ is nonempty for every $x \in L$. -/
theorem complementedLattice_iff_forall_complElem_nonempty :
    ComplementedLattice L ↔ ∀ x : L, (complElem x).Nonempty :=
  ⟨fun ⟨h⟩ x ↦ h x, fun h ↦ ⟨h⟩⟩

/-- The set $A^+ = \{y \in L \mid x \vee y = 1 \text{ and } x \wedge y = 0 \text{ for all }
x \in A\}$ of simultaneous complements of all elements of $A \subseteq L$. -/
def complSet (A : Set L) : Set L :=
  {y : L | ∀ x ∈ A, IsCompl x y}

/-- Unfolding lemma for `complSet`. -/
lemma complSet_def (A : Set L) : complSet A = {y : L | ∀ x ∈ A, IsCompl x y} := rfl

/-- Membership characterization for `complSet`. -/
@[simp, grind =]
lemma mem_complSet_iff {A : Set L} {y : L} :
    y ∈ complSet A ↔ ∀ x ∈ A, x ⊔ y = ⊤ ∧ x ⊓ y = ⊥ := by
  simp [complSet, isCompl_iff, disjoint_iff, codisjoint_iff, and_comm]

/-- On singletons, `complSet {x}` coincides with `complElem x`. -/
@[simp]
lemma complSet_singleton (x : L) : complSet ({x} : Set L) = complElem x := by
  ext y; simp

end Complements

section RelativeComplements

variable {L : Type*} [Lattice L]

/-- The set $x^{ab} = \{y \in [a, b] \mid x \vee y = b \text{ and } x \wedge y = a\}$ of all
relative complements of $x$ in the interval $[a, b]$. -/
def relComplElem (a b x : L) : Set L :=
  {y ∈ Set.Icc a b | x ⊔ y = b ∧ x ⊓ y = a}

/-- Unfolding lemma for `relComplElem`. -/
lemma relComplElem_def (a b x : L) :
    relComplElem a b x = {y ∈ Set.Icc a b | x ⊔ y = b ∧ x ⊓ y = a} := rfl

/-- Membership characterization for `relComplElem`. -/
@[simp, grind =]
lemma mem_relComplElem_iff {a b x y : L} :
    y ∈ relComplElem a b x ↔ y ∈ Set.Icc a b ∧ x ⊔ y = b ∧ x ⊓ y = a := Iff.rfl

/-- Symmetry of relative complementation: $y \in x^{ab} \iff x \in y^{ab}$. -/
lemma mem_relComplElem_comm {a b x y : L} :
    y ∈ relComplElem a b x ↔ x ∈ relComplElem a b y := by
  constructor
  · rintro ⟨_, hsup, hinf⟩
    refine ⟨⟨hinf ▸ inf_le_left, hsup ▸ le_sup_left⟩, ?_, ?_⟩
    · rwa [sup_comm]
    · rwa [inf_comm]
  · rintro ⟨_, hsup, hinf⟩
    refine ⟨⟨hinf ▸ inf_le_left, hsup ▸ le_sup_left⟩, ?_, ?_⟩
    · rwa [sup_comm]
    · rwa [inf_comm]

/-- Every element of $x^{ab}$ lies in $[a, b]$. -/
lemma relComplElem_subset_Icc (a b x : L) : relComplElem a b x ⊆ Set.Icc a b :=
  fun _ hy ↦ hy.1

/-- The set $A^{ab} = \{y \in [a, b] \mid x \vee y = b \text{ and } x \wedge y = a \text{ for all }
x \in A\}$ of simultaneous relative complements in $[a, b]$ of all elements of $A$. -/
def relComplSet (a b : L) (A : Set L) : Set L :=
  {y ∈ Set.Icc a b | ∀ x ∈ A, x ⊔ y = b ∧ x ⊓ y = a}

/-- Unfolding lemma for `relComplSet`. -/
lemma relComplSet_def (a b : L) (A : Set L) :
    relComplSet a b A = {y ∈ Set.Icc a b | ∀ x ∈ A, x ⊔ y = b ∧ x ⊓ y = a} := rfl

/-- Membership characterization for `relComplSet`. -/
@[simp, grind =]
lemma mem_relComplSet_iff {a b : L} {A : Set L} {y : L} :
    y ∈ relComplSet a b A ↔ y ∈ Set.Icc a b ∧ ∀ x ∈ A, x ⊔ y = b ∧ x ⊓ y = a := Iff.rfl

/-- Every element of $A^{ab}$ lies in $[a, b]$. -/
lemma relComplSet_subset_Icc (a b : L) (A : Set L) : relComplSet a b A ⊆ Set.Icc a b :=
  fun _ hy ↦ hy.1

/-- On singletons, `relComplSet a b {x}` coincides with `relComplElem a b x`. -/
@[simp]
lemma relComplSet_singleton (a b x : L) : relComplSet a b ({x} : Set L) = relComplElem a b x := by
  ext y; simp

/-- The relative complement of the empty set in $[a, b]$ is the whole interval $[a, b]$. -/
@[simp]
lemma relComplSet_empty (a b : L) : relComplSet a b (∅ : Set L) = Set.Icc a b := by
  ext y; simp

end RelativeComplements

section RelativelyComplementedClass

variable (L : Type*) [Lattice L]

/-- A lattice $L$ is *relatively complemented* if for every $a, b \in L$ with $a \le b$, every
element $c \in [a, b]$ has at least one relative complement in $[a, b]$. -/
def IsRelativelyComplemented : Prop :=
  ∀ a b : L, a ≤ b → ∀ c ∈ Set.Icc a b, ∃ d ∈ Set.Icc a b, c ⊔ d = b ∧ c ⊓ d = a

/-- Unfolding lemma for `IsRelativelyComplemented`. -/
lemma isRelativelyComplemented_def :
    IsRelativelyComplemented L ↔
      ∀ a b : L, a ≤ b → ∀ c ∈ Set.Icc a b, ∃ d ∈ Set.Icc a b, c ⊔ d = b ∧ c ⊓ d = a := Iff.rfl

/-- A lattice $L$ is relatively complemented if and only if $x^{ab} \ne \emptyset$ for all
$a \le b$ and all $x \in [a, b]$. -/
theorem isRelativelyComplemented_iff_forall_nonempty :
    IsRelativelyComplemented L ↔
      ∀ a b : L, a ≤ b → ∀ x ∈ Set.Icc a b, (relComplElem a b x).Nonempty :=
  Iff.rfl

/-- A lattice $L$ is relatively complemented if and only if every closed interval $[a, b]$ with
$a \le b$ is a complemented lattice. -/
theorem isRelativelyComplemented_iff_forall_complementedLattice_Icc :
    IsRelativelyComplemented L ↔
      ∀ (a b : L) [Fact (a ≤ b)], ComplementedLattice (Set.Icc a b) := by
  constructor
  · intro h a b hab
    refine ⟨fun ⟨c, hc⟩ ↦ ?_⟩
    obtain ⟨d, hd, hsup, hinf⟩ := h a b hab.out c hc
    exact ⟨⟨d, hd⟩, Set.Icc.isCompl_iff.mpr ⟨hinf, hsup⟩⟩
  · intro h a b hab c hc
    have : Fact (a ≤ b) := ⟨hab⟩
    obtain ⟨⟨d, hd⟩, hcompl⟩ := (h a b).exists_isCompl ⟨c, hc⟩
    obtain ⟨hinf, hsup⟩ := Set.Icc.isCompl_iff.mp hcompl
    exact ⟨d, hd, hsup, hinf⟩

end RelativelyComplementedClass

section SetOperationsAndInduced

variable {L : Type*} [Lattice L]

/-- Elementwise join $A \vee B = \{x \vee y \mid x \in A, y \in B\}$ of two subsets of a lattice. -/
def setSup (A B : Set L) : Set L :=
  {z : L | ∃ x ∈ A, ∃ y ∈ B, x ⊔ y = z}

/-- Unfolding lemma for `setSup`. -/
lemma setSup_def (A B : Set L) : setSup A B = {z : L | ∃ x ∈ A, ∃ y ∈ B, x ⊔ y = z} := rfl

/-- Membership characterization for `setSup`. -/
@[simp, grind =]
lemma mem_setSup_iff {A B : Set L} {z : L} :
    z ∈ setSup A B ↔ ∃ x ∈ A, ∃ y ∈ B, x ⊔ y = z := Iff.rfl

/-- Elementwise meet $A \wedge B = \{x \wedge y \mid x \in A, y \in B\}$ of two subsets of a
lattice. -/
def setInf (A B : Set L) : Set L :=
  {z : L | ∃ x ∈ A, ∃ y ∈ B, x ⊓ y = z}

/-- Unfolding lemma for `setInf`. -/
lemma setInf_def (A B : Set L) : setInf A B = {z : L | ∃ x ∈ A, ∃ y ∈ B, x ⊓ y = z} := rfl

/-- Membership characterization for `setInf`. -/
@[simp, grind =]
lemma mem_setInf_iff {A B : Set L} {z : L} :
    z ∈ setInf A B ↔ ∃ x ∈ A, ∃ y ∈ B, x ⊓ y = z := Iff.rfl

/-- The upper induced set $\overline{x}_{ab} = (x^+ \vee \{a\}) \wedge \{b\}$ in a bounded
lattice. -/
def upperInduced [BoundedOrder L] (a b x : L) : Set L :=
  setInf (setSup (complElem x) {a}) {b}

/-- Unfolding lemma for `upperInduced`. -/
lemma upperInduced_def [BoundedOrder L] (a b x : L) :
    upperInduced a b x = setInf (setSup (complElem x) {a}) {b} := rfl

/-- Membership characterization for `upperInduced`. -/
@[simp, grind =]
lemma mem_upperInduced_iff [BoundedOrder L] {a b x v : L} :
    v ∈ upperInduced a b x ↔ ∃ u ∈ complElem x, (u ⊔ a) ⊓ b = v := by
  simp [upperInduced]

/-- The lower induced set $\widehat{x}_{ab} = (x^+ \wedge \{b\}) \vee \{a\}$ in a bounded
lattice. -/
def lowerInduced [BoundedOrder L] (a b x : L) : Set L :=
  setSup (setInf (complElem x) {b}) {a}

/-- Unfolding lemma for `lowerInduced`. -/
lemma lowerInduced_def [BoundedOrder L] (a b x : L) :
    lowerInduced a b x = setSup (setInf (complElem x) {b}) {a} := rfl

/-- Membership characterization for `lowerInduced`. -/
@[simp, grind =]
lemma mem_lowerInduced_iff [BoundedOrder L] {a b x v : L} :
    v ∈ lowerInduced a b x ↔ ∃ u ∈ complElem x, (u ⊓ b) ⊔ a = v := by
  simp [lowerInduced]

end SetOperationsAndInduced

section ClosedAndSetOrder

variable {L : Type*} [Lattice L]

/-- A subset $A \subseteq [a, b]$ is *closed* with respect to $^{ab}$ if $(A^{ab})^{ab} = A$. -/
def IsClosedInInterval (a b : L) (A : Set L) : Prop :=
  A ⊆ Set.Icc a b ∧ relComplSet a b (relComplSet a b A) = A

/-- Unfolding lemma for `IsClosedInInterval`. -/
lemma isClosedInInterval_def (a b : L) (A : Set L) :
    IsClosedInInterval a b A ↔ A ⊆ Set.Icc a b ∧ relComplSet a b (relComplSet a b A) = A := Iff.rfl

/-- The type $\mathrm{Cl}([a, b])$ of all closed subsets of the interval $[a, b]$. -/
@[ext]
structure ClosedIntervalSet (a b : L) where
  /-- The underlying subset of $L$. -/
  carrier : Set L
  /-- The subset lies in $[a, b]$. -/
  subset_Icc' : carrier ⊆ Set.Icc a b
  /-- Double relative complementation fixes `carrier`. -/
  closed' : relComplSet a b (relComplSet a b carrier) = carrier

/-- `SetLike` instance for `ClosedIntervalSet a b`. -/
instance instSetLikeClosedIntervalSet (a b : L) : SetLike (ClosedIntervalSet a b) L where
  coe A := A.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Membership in `ClosedIntervalSet` reduces to membership in `carrier`. -/
@[simp]
lemma mem_closedIntervalSet_carrier {a b : L} {A : ClosedIntervalSet a b} {x : L} :
    x ∈ A.carrier ↔ x ∈ A := Iff.rfl

/-- Every `ClosedIntervalSet a b` is a subset of $[a, b]$. -/
lemma ClosedIntervalSet.subset_Icc {a b : L} (A : ClosedIntervalSet a b) :
    (A : Set L) ⊆ Set.Icc a b := A.subset_Icc'

/-- Every `ClosedIntervalSet a b` satisfies $(A^{ab})^{ab} = A$. -/
@[simp]
lemma ClosedIntervalSet.relComplSet_relComplSet {a b : L} (A : ClosedIntervalSet a b) :
    relComplSet a b (relComplSet a b (A : Set L)) = (A : Set L) := A.closed'

/-- The relation $A \le_1 B$ on subsets of a preorder: every $x \in A$ lies below some $y \in B$. -/
def setLeOne {P : Type*} [Preorder P] (A B : Set P) : Prop :=
  ∀ x ∈ A, ∃ y ∈ B, x ≤ y

/-- Unfolding lemma for `setLeOne`. -/
lemma setLeOne_def {P : Type*} [Preorder P] (A B : Set P) :
    setLeOne A B ↔ ∀ x ∈ A, ∃ y ∈ B, x ≤ y := Iff.rfl

/-- Reflexivity of `setLeOne`. -/
lemma setLeOne_refl {P : Type*} [Preorder P] (A : Set P) : setLeOne A A :=
  fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- Transitivity of `setLeOne`. -/
lemma setLeOne_trans {P : Type*} [Preorder P] {A B C : Set P}
    (hAB : setLeOne A B) (hBC : setLeOne B C) : setLeOne A C := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hAB x hx
  obtain ⟨z, hz, hyz⟩ := hBC y hy
  exact ⟨z, hz, hxy.trans hyz⟩

/-- Inclusion implies `setLeOne`. -/
lemma setLeOne_of_subset {P : Type*} [Preorder P] {A B : Set P} (h : A ⊆ B) : setLeOne A B :=
  fun x hx ↦ ⟨x, h hx, le_rfl⟩

/-- The equivalence relation $A =_1 B \iff A \le_1 B \wedge B \le_1 A$. -/
def setEqOne {P : Type*} [Preorder P] (A B : Set P) : Prop :=
  setLeOne A B ∧ setLeOne B A

/-- Unfolding lemma for `setEqOne`. -/
lemma setEqOne_def {P : Type*} [Preorder P] (A B : Set P) :
    setEqOne A B ↔ setLeOne A B ∧ setLeOne B A := Iff.rfl

end ClosedAndSetOrder

end Papers.arxiv_2409_12291
