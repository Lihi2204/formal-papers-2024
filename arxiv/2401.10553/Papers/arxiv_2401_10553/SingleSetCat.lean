module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Malbos, Tanguy Massacrier, Georg
   Struth, "Single-set cubical categories and their formalisation with a proof assistant
   (extended version)", arXiv:2401.10553 (v3), https://arxiv.org/abs/2401.10553. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Data.Set.Lattice.Indexed
public import PaperLib.CategoryTheory.OmegaCategory.Defs

import Mathlib.Data.Fin.Basic

/-!
# Single-Set Categories, Catoids, and Bridge to Street One-Categories

This module formalizes the foundation of single-set categories from Malbos, Massacrier, and Struth
(`arXiv:2401.10553v3`, Sections 2.1 and 4.2):

1. **Multioperations and Catoids**: `Multimagma`, `Multisemigroup`, `StOp`, `StMultimagma`, and
   `Catoid`, capturing multioperational composition `mcomp : S → S → Set S` and face maps
   `face : Bool → S → S` (`false` = source $\delta^-$, `true` = target $\delta^+$).
2. **Single-Set Categories**: `SingleSetCat` adds right locality and functionality, yielding the
   composability predicate `Composable` ($\Delta$) and guarded partial composition `comp` ($\circ$),
   morphisms `SingleSetCat.Morphism`, the category `SingleSetCat.Obj`, and basic algebraic laws
   (stability, fixed-point coincidence, boundary preservation, partial associativity, and unit
   laws).
3. **Street One-Category Equivalence**: `SingleSetCat.equivStreetOneCat` establishes a canonical
   equivalence `SingleSetCat S ≃ CategoryTheory.StreetOneCat S` (reversing composition order
   between diagrammatic `δ⁺ x = δ⁻ y` and categorical `src a = tgt b`), together with functor
   correspondence `isStreetOneFunctor_iff_morphism`.

## Main declarations

- `Multimagma`, `Multisemigroup`, `StOp`, `StMultimagma`, `Catoid`, `SingleSetCat`
- `SingleSetCat.Composable`, `SingleSetCat.comp`, `SingleSetCat.IsId`
- `SingleSetCat.Morphism`, `SingleSetCat.Obj`, `SingleSetCat.equivStreetOneCat`
- `SingleSetCat.exists_nontrivial_singleSetCat`

## Source correspondence

Compiled source `formal_arXiv_ExtendedVersion_V1.tex`
(`arXiv:2401.10553v3`):

- Section 2.1: `\label{SSS:SingleSetOneCategories}`, fixed points $\Scal^\delta$.
- Section 4.2: `multimagma`, `multisemigroup`, `st_op`, `st_multimagma`,
  `catoid`, `single_set_category`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10553

universe u v w

/-- A multimagma on a carrier `S`: a binary multioperation `mcomp : S → S → Set S` ($x \odot y$).
-/
@[ext]
structure Multimagma (S : Type u) where
  /-- Multioperational binary product $x \odot y \subseteq S$. -/
  mcomp : S → S → Set S

namespace Multimagma

/-- Pointwise set extension $X \odot Y = \bigcup_{x \in X, y \in Y} x \odot y$. -/
def setMcomp {S : Type u} (M : Multimagma S) (X Y : Set S) : Set S :=
  ⋃ x ∈ X, ⋃ y ∈ Y, M.mcomp x y

/-- Two elements $x, y$ are composable ($\Delta(x, y)$) when $x \odot y$ is nonempty. -/
def Composable {S : Type u} (M : Multimagma S) (x y : S) : Prop :=
  (M.mcomp x y).Nonempty

lemma setMcomp_def {S : Type u} (M : Multimagma S) (X Y : Set S) :
    M.setMcomp X Y = ⋃ x ∈ X, ⋃ y ∈ Y, M.mcomp x y := rfl

@[simp, grind =]
lemma mem_setMcomp_iff {S : Type u} (M : Multimagma S) (X Y : Set S) (z : S) :
    z ∈ M.setMcomp X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, z ∈ M.mcomp x y := by
  simp [setMcomp]

@[simp, grind =]
lemma composable_iff_nonempty {S : Type u} (M : Multimagma S) (x y : S) :
    M.Composable x y ↔ (M.mcomp x y).Nonempty := Iff.rfl

@[simp]
lemma setMcomp_singleton_left {S : Type u} (M : Multimagma S) (x : S) (Y : Set S) :
    M.setMcomp {x} Y = ⋃ y ∈ Y, M.mcomp x y := by
  ext z
  simp

@[simp]
lemma setMcomp_singleton_right {S : Type u} (M : Multimagma S) (X : Set S) (z : S) :
    M.setMcomp X {z} = ⋃ x ∈ X, M.mcomp x z := by
  ext w
  simp

end Multimagma

/-- A multisemigroup: a multimagma whose multioperation satisfies setwise associativity
$\{x\} \odot (y \odot z) = (x \odot y) \odot \{z\}$. -/
@[ext]
structure Multisemigroup (S : Type u) extends Multimagma S where
  /-- Associativity of the lifted set multioperation:
  $\{x\} \odot (y \odot z) = (x \odot y) \odot \{z\}$. -/
  mcomp_assoc' : ∀ x y z : S,
    toMultimagma.setMcomp {x} (mcomp y z) = toMultimagma.setMcomp (mcomp x y) {z}

/-- An endomorphism pair of source (`false`, $\delta^-$) and target (`true`, $\delta^+$) face
maps. -/
@[ext]
structure StOp (S : Type u) where
  /-- Face maps $\delta^\alpha : S \to S$ indexed by `Bool` (`false` = $-$, `true` = $+$). -/
  face : Bool → S → S

namespace StOp

/-- Source map $\delta^- : S \to S$. -/
abbrev src {S : Type u} (F : StOp S) (x : S) : S := F.face false x

/-- Target map $\delta^+ : S \to S$. -/
abbrev tgt {S : Type u} (F : StOp S) (x : S) : S := F.face true x

end StOp

/-- A source-target multimagma satisfying left locality
($x \odot y \neq \varnothing \implies \delta^+ x = \delta^- y$) and unit absorption
($\delta^- x \odot x = \{x\}$ and $x \odot \delta^+ x = \{x\}$). -/
@[ext]
structure StMultimagma (S : Type u) extends Multimagma S, StOp S where
  /-- Left locality: composability implies target-source matching ($\delta^+ x = \delta^- y$). -/
  dst' : ∀ {x y : S}, (mcomp x y).Nonempty → face true x = face false y
  /-- Left unit absorption: $\delta^- x \odot x = \{x\}$. -/
  src_absorb' : ∀ x : S, mcomp (face false x) x = {x}
  /-- Right unit absorption: $x \odot \delta^+ x = \{x\}$. -/
  tgt_absorb' : ∀ x : S, mcomp x (face true x) = {x}

/-- A catoid: a source-target multimagma whose multioperation is associative. -/
@[ext]
structure Catoid (S : Type u) extends StMultimagma S where
  /-- Associativity of the lifted set multioperation:
  $\{x\} \odot (y \odot z) = (x \odot y) \odot \{z\}$. -/
  mcomp_assoc' : ∀ x y z : S,
    toMultimagma.setMcomp {x} (mcomp y z) = toMultimagma.setMcomp (mcomp x y) {z}

/-- Forgetful projection from a `Catoid` to its underlying `Multisemigroup`. -/
def Catoid.toMultisemigroup {S : Type u} (C : Catoid S) : Multisemigroup S where
  toMultimagma := C.toMultimagma
  mcomp_assoc' := C.mcomp_assoc'

/-- A single-set category: a catoid satisfying right locality
($\delta^+ x = \delta^- y \implies x \odot y \neq \varnothing$) and functionality
($|x \odot y| \le 1$). -/
@[ext]
structure SingleSetCat (S : Type u) extends Catoid S where
  /-- Right locality: matching boundaries imply composability. -/
  locality_right' : ∀ {x y : S}, face true x = face false y → (mcomp x y).Nonempty
  /-- Functionality: the multioperation is at most single-valued. -/
  functional' : ∀ {x y z w : S}, z ∈ mcomp x y → w ∈ mcomp x y → z = w

namespace SingleSetCat

variable {S : Type u} (C : SingleSetCat S)

/-- Source map $\delta^- : S \to S$. -/
abbrev src (x : S) : S := C.face false x

/-- Target map $\delta^+ : S \to S$. -/
abbrev tgt (x : S) : S := C.face true x

/-- Composability predicate $\Delta(x, y)$ holding iff $x \odot y$ is nonempty. -/
abbrev Composable (x y : S) : Prop := C.toMultimagma.Composable x y

/-- Partial composition $x \circ y$ defined whenever $\Delta(x, y)$ holds. -/
noncomputable def comp (x y : S) (h : C.Composable x y) : S := h.choose

lemma comp_def (x y : S) (h : C.Composable x y) : C.comp x y h = h.choose := rfl

lemma comp_mem {x y : S} (h : C.Composable x y) : C.comp x y h ∈ C.mcomp x y :=
  h.choose_spec

lemma eq_comp_of_mem {x y z : S} (hz : z ∈ C.mcomp x y) :
    z = C.comp x y ⟨z, hz⟩ :=
  C.functional' hz (C.comp_mem ⟨z, hz⟩)

lemma comp_eq_of_mem {x y z : S} (h : C.Composable x y) (hz : z ∈ C.mcomp x y) :
    C.comp x y h = z :=
  C.functional' (C.comp_mem h) hz

lemma comp_congr {x y : S} (h₁ h₂ : C.Composable x y) :
    C.comp x y h₁ = C.comp x y h₂ := rfl

lemma comp_congr_cells {x₁ x₂ y₁ y₂ : S} (hx : x₁ = x₂) (hy : y₁ = y₂)
    (h₁ : C.Composable x₁ y₁) (h₂ : C.Composable x₂ y₂) :
    C.comp x₁ y₁ h₁ = C.comp x₂ y₂ h₂ := by
  subst hx hy
  rfl

lemma mcomp_eq_singleton {x y : S} (h : C.Composable x y) :
    C.mcomp x y = {C.comp x y h} := by
  ext z
  exact ⟨fun hz ↦ C.functional' hz (C.comp_mem h), fun hz ↦ hz ▸ C.comp_mem h⟩

lemma mcomp_eq_empty {x y : S} (h : ¬ C.Composable x y) :
    C.mcomp x y = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp h

/-- Locality equivalence: $\Delta(x, y) \iff \delta^+ x = \delta^- y$. -/
lemma composable_iff (x y : S) : C.Composable x y ↔ C.face true x = C.face false y :=
  ⟨fun h ↦ C.dst' h, fun h ↦ C.locality_right' h⟩

lemma composable_src (x : S) : C.Composable (C.face false x) x := by
  change (C.mcomp (C.face false x) x).Nonempty
  rw [C.src_absorb' x]
  exact Set.singleton_nonempty x

lemma composable_tgt (x : S) : C.Composable x (C.face true x) := by
  change (C.mcomp x (C.face true x)).Nonempty
  rw [C.tgt_absorb' x]
  exact Set.singleton_nonempty x

/-- Left unit law $\delta^- x \circ x = x$ for partial composition. -/
@[simp]
lemma src_comp (x : S) (h : C.Composable (C.face false x) x := C.composable_src x) :
    C.comp (C.face false x) x h = x := by
  apply C.comp_eq_of_mem h
  rw [C.src_absorb' x]
  rfl

/-- Right unit law $x \circ \delta^+ x = x$ for partial composition. -/
@[simp]
lemma comp_tgt (x : S) (h : C.Composable x (C.face true x) := C.composable_tgt x) :
    C.comp x (C.face true x) h = x := by
  apply C.comp_eq_of_mem h
  rw [C.tgt_absorb' x]
  rfl

private lemma tgt_src_eq (x : S) : C.face true (C.face false x) = C.face false x :=
  (C.composable_iff (C.face false x) x).mp (C.composable_src x)

private lemma src_tgt_eq (x : S) : C.face false (C.face true x) = C.face true x :=
  ((C.composable_iff x (C.face true x)).mp (C.composable_tgt x)).symm

private lemma src_src_eq (x : S) : C.face false (C.face false x) = C.face false x := by
  have hmem : x ∈ C.toMultimagma.setMcomp
      (C.mcomp (C.face false (C.face false x)) (C.face false x)) {x} := by
    rw [Multimagma.mem_setMcomp_iff]
    refine ⟨C.face false x, ?_, x, rfl, ?_⟩
    · rw [C.src_absorb' (C.face false x)]; rfl
    · rw [C.src_absorb' x]; rfl
  rw [← C.mcomp_assoc', Multimagma.mem_setMcomp_iff] at hmem
  rcases hmem with ⟨_, rfl, z, _, hz⟩
  have hdst : C.face true (C.face false (C.face false x)) = C.face false z :=
    C.dst' ⟨x, hz⟩
  rw [C.tgt_src_eq] at hdst
  have hz_eq : z = x := by
    have : z ∈ C.mcomp (C.face false x) x := by assumption
    rw [C.src_absorb' x] at this
    exact this
  rw [hz_eq] at hdst
  exact hdst

private lemma tgt_tgt_eq (x : S) : C.face true (C.face true x) = C.face true x := by
  have hmem : x ∈ C.toMultimagma.setMcomp
      {x} (C.mcomp (C.face true x) (C.face true (C.face true x))) := by
    rw [Multimagma.mem_setMcomp_iff]
    refine ⟨x, rfl, C.face true x, ?_, ?_⟩
    · rw [C.tgt_absorb' (C.face true x)]; rfl
    · rw [C.tgt_absorb' x]; rfl
  rw [C.mcomp_assoc', Multimagma.mem_setMcomp_iff] at hmem
  rcases hmem with ⟨z, hz, _, rfl, hzx⟩
  have hdst : C.face true z = C.face false (C.face true (C.face true x)) :=
    C.dst' ⟨x, hzx⟩
  rw [C.src_tgt_eq] at hdst
  have hz_eq : z = x := by
    rw [C.tgt_absorb' x] at hz
    exact hz
  rw [hz_eq] at hdst
  exact hdst.symm

/-- Stability of face maps: $\delta^\alpha (\delta^\beta x) = \delta^\beta x$. -/
@[simp]
lemma face_face (α β : Bool) (x : S) :
    C.face α (C.face β x) = C.face β x := by
  cases α <;> cases β
  · exact C.src_src_eq x
  · exact C.src_tgt_eq x
  · exact C.tgt_src_eq x
  · exact C.tgt_tgt_eq x

/-- Coincidence of fixed points of $\delta^-$ and $\delta^+$: $\delta^- x = x \iff \delta^+ x = x$.
-/
lemma src_eq_self_iff_tgt_eq_self (x : S) :
    C.face false x = x ↔ C.face true x = x :=
  ⟨fun h ↦ by simpa [h] using C.face_face true false x,
   fun h ↦ by simpa [h] using C.face_face false true x⟩

/-- An element $x \in \Scal^\delta$ is an identity cell when $\delta^- x = x$. -/
def IsId (x : S) : Prop := C.face false x = x

@[simp, grind =]
lemma isId_iff (x : S) : C.IsId x ↔ C.face false x = x := Iff.rfl

lemma isId_iff_face (α : Bool) (x : S) : C.IsId x ↔ C.face α x = x := by
  cases α
  · rfl
  · exact C.src_eq_self_iff_tgt_eq_self x

lemma isId_face (α : Bool) (x : S) : C.IsId (C.face α x) :=
  C.face_face false α x

/-- Source of a partial composite: $\delta^-(x \circ y) = \delta^- x$. -/
@[simp]
lemma face_comp_left {x y : S} (h : C.Composable x y) :
    C.face false (C.comp x y h) = C.face false x := by
  have hmem : C.comp x y h ∈
      C.toMultimagma.setMcomp (C.mcomp (C.face false x) x) {y} := by
    rw [Multimagma.mem_setMcomp_iff]
    refine ⟨x, ?_, y, rfl, C.comp_mem h⟩
    rw [C.src_absorb' x]; rfl
  rw [← C.mcomp_assoc' (C.face false x) x y, Multimagma.mem_setMcomp_iff] at hmem
  rcases hmem with ⟨_, rfl, z, hz, hcz⟩
  obtain rfl : z = C.comp x y h := (C.comp_eq_of_mem h hz).symm
  have hne : (C.mcomp (C.face false x) (C.comp x y h)).Nonempty := ⟨_, hcz⟩
  simpa only [C.face_face true false x] using (C.dst' hne).symm

/-- Target of a partial composite: $\delta^+(x \circ y) = \delta^+ y$. -/
@[simp]
lemma face_comp_right {x y : S} (h : C.Composable x y) :
    C.face true (C.comp x y h) = C.face true y := by
  have hmem : C.comp x y h ∈
      C.toMultimagma.setMcomp {x} (C.mcomp y (C.face true y)) := by
    rw [Multimagma.mem_setMcomp_iff]
    refine ⟨x, rfl, y, ?_, C.comp_mem h⟩
    rw [C.tgt_absorb' y]; rfl
  rw [C.mcomp_assoc' x y (C.face true y), Multimagma.mem_setMcomp_iff] at hmem
  rcases hmem with ⟨z, hz, _, rfl, hcz⟩
  obtain rfl : z = C.comp x y h := (C.comp_eq_of_mem h hz).symm
  have hne : (C.mcomp (C.comp x y h) (C.face true y)).Nonempty := ⟨_, hcz⟩
  simpa only [C.face_face false true y] using C.dst' hne

/-- Definedness associativity: $\Delta(x, y \circ z) \land \Delta(y, z) \iff
\Delta(x, y) \land \Delta(x \circ y, z)$. -/
lemma composable_assoc_iff (x y z : S) :
    (∃ hyz : C.Composable y z, C.Composable x (C.comp y z hyz)) ↔
      (∃ hxy : C.Composable x y, C.Composable (C.comp x y hxy) z) := by
  constructor
  · rintro ⟨hyz, hx⟩
    have hleft := C.face_comp_left hyz
    have hxy : C.Composable x y := by
      rw [C.composable_iff] at hx ⊢
      rwa [hleft] at hx
    refine ⟨hxy, ?_⟩
    rw [C.composable_iff, C.face_comp_right hxy]
    exact (C.composable_iff y z).mp hyz
  · rintro ⟨hxy, hz⟩
    have hright := C.face_comp_right hxy
    have hyz : C.Composable y z := by
      rw [C.composable_iff] at hz ⊢
      rwa [hright] at hz
    refine ⟨hyz, ?_⟩
    rw [C.composable_iff, C.face_comp_left hyz]
    exact (C.composable_iff x y).mp hxy

/-- Associativity of partial composition: $x \circ (y \circ z) = (x \circ y) \circ z$. -/
lemma comp_assoc {x y z : S} (hxy : C.Composable x y) (hyz : C.Composable y z)
    (hx_yz : C.Composable x (C.comp y z hyz) := by
      rw [C.composable_iff, C.face_comp_left hyz]; exact (C.composable_iff x y).mp hxy)
    (hxy_z : C.Composable (C.comp x y hxy) z := by
      rw [C.composable_iff, C.face_comp_right hxy]; exact (C.composable_iff y z).mp hyz) :
    C.comp x (C.comp y z hyz) hx_yz = C.comp (C.comp x y hxy) z hxy_z := by
  have hmem : C.comp x (C.comp y z hyz) hx_yz ∈
      C.toMultimagma.setMcomp {x} (C.mcomp y z) := by
    rw [Multimagma.mem_setMcomp_iff]
    exact ⟨x, rfl, C.comp y z hyz, C.comp_mem hyz, C.comp_mem hx_yz⟩
  rw [C.mcomp_assoc' x y z, Multimagma.mem_setMcomp_iff] at hmem
  rcases hmem with ⟨w, hw, z', hz', hmem'⟩
  obtain rfl : z' = z := hz'
  obtain rfl : w = C.comp x y hxy := (C.comp_eq_of_mem hxy hw).symm
  exact C.functional' hmem' (C.comp_mem hxy_z)

/-- Left composition with an identity cell leaves the right factor unchanged. -/
lemma comp_eq_of_isId_left {u x : S} (hu : C.IsId u) (h : C.Composable u x) :
    C.comp u x h = x := by
  have hu' : C.face false x = u := by
    rw [← (C.composable_iff u x).mp h, (C.isId_iff_face true u).mp hu]
  subst hu'
  exact C.src_comp x h

/-- Right composition with an identity cell leaves the left factor unchanged. -/
lemma comp_eq_of_isId_right {x v : S} (hv : C.IsId v) (h : C.Composable x v) :
    C.comp x v h = x := by
  have hv' : C.face true x = v := by
    rw [(C.composable_iff x v).mp h, hv]
  subst hv'
  exact C.comp_tgt x h

/-- Two composable identity cells are equal. -/
lemma eq_of_isId_composable {u v : S} (hu : C.IsId u) (hv : C.IsId v)
    (h : C.Composable u v) : u = v := by
  rw [← (C.isId_iff_face true u).mp hu, (C.composable_iff u v).mp h, hv]

/-- Recovery of the multioperation from partial composition ($x \odot y$ is $\{x \circ y\}$ when
composable and $\varnothing$ otherwise). -/
lemma mcomp_eq_ite (x y : S) [Decidable (C.Composable x y)] :
    C.mcomp x y = if C.Composable x y then
      {z | ∃ h : C.Composable x y, z = C.comp x y h} else ∅ := by
  split_ifs with h
  · rw [C.mcomp_eq_singleton h]
    ext z
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨h, hz⟩, fun ⟨_, hz⟩ ↦ hz⟩
  · exact C.mcomp_eq_empty h

/-- Constructing a `SingleSetCat` from face maps `face : Bool → S → S`, guarded partial
composition `compOf`, and the classical partial-category axioms (Section 2.1). -/
noncomputable def ofPartial {S : Type u} (face : Bool → S → S)
    (compOf : ∀ x y : S, face true x = face false y → S)
    (hface : ∀ α β x, face α (face β x) = face β x)
    (hsrc_comp : ∀ (x y : S) (h : face true x = face false y),
      face false (compOf x y h) = face false x)
    (htgt_comp : ∀ (x y : S) (h : face true x = face false y),
      face true (compOf x y h) = face true y)
    (hunit_left : ∀ x : S, compOf (face false x) x (hface true false x) = x)
    (hunit_right : ∀ x : S, compOf x (face true x) (hface false true x).symm = x)
    (hassoc : ∀ (x y z : S) (hxy : face true x = face false y)
      (hyz : face true y = face false z)
      (hx_yz : face true x = face false (compOf y z hyz))
      (hxy_z : face true (compOf x y hxy) = face false z),
      compOf x (compOf y z hyz) hx_yz = compOf (compOf x y hxy) z hxy_z) :
    SingleSetCat S where
  mcomp x y := { z | ∃ h : face true x = face false y, z = compOf x y h }
  face := face
  dst' := by rintro x y ⟨z, h, rfl⟩; exact h
  src_absorb' x := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, rfl⟩; exact hunit_left x
    · intro hzx; rw [hzx]; exact ⟨hface true false x, (hunit_left x).symm⟩
  tgt_absorb' x := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, rfl⟩; exact hunit_right x
    · intro hzx; rw [hzx]; exact ⟨(hface false true x).symm, (hunit_right x).symm⟩
  mcomp_assoc' x y z := by
    ext w
    simp only [Multimagma.mem_setMcomp_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x', hx', u, ⟨hyz, rfl⟩, ⟨hx_yz, rfl⟩⟩
      cases hx'
      have hxy : face true x = face false y := by rw [← hsrc_comp y z hyz]; exact hx_yz
      refine ⟨compOf x y hxy, ⟨hxy, rfl⟩, z, rfl, ?_, ?_⟩
      · rw [htgt_comp x y hxy]; exact hyz
      · exact hassoc x y z hxy hyz hx_yz _
    · rintro ⟨u, ⟨hxy, rfl⟩, z', hz', ⟨hxy_z, rfl⟩⟩
      cases hz'
      have hyz : face true y = face false z := by rw [← htgt_comp x y hxy]; exact hxy_z
      refine ⟨x, rfl, compOf y z hyz, ⟨hyz, rfl⟩, ?_, ?_⟩
      · rw [hsrc_comp y z hyz]; exact hxy
      · exact (hassoc x y z hxy hyz _ hxy_z).symm
  locality_right' h := ⟨compOf _ _ h, h, rfl⟩
  functional' := by rintro x y z w ⟨_, rfl⟩ ⟨_, rfl⟩; rfl

lemma ofPartial_comp {S : Type u} (face : Bool → S → S)
    (compOf : ∀ x y : S, face true x = face false y → S)
    (hface : ∀ α β x, face α (face β x) = face β x)
    (hsrc_comp : ∀ (x y : S) (h : face true x = face false y),
      face false (compOf x y h) = face false x)
    (htgt_comp : ∀ (x y : S) (h : face true x = face false y),
      face true (compOf x y h) = face true y)
    (hunit_left : ∀ x : S, compOf (face false x) x (hface true false x) = x)
    (hunit_right : ∀ x : S, compOf x (face true x) (hface false true x).symm = x)
    (hassoc : ∀ (x y z : S) (hxy : face true x = face false y)
      (hyz : face true y = face false z)
      (hx_yz : face true x = face false (compOf y z hyz))
      (hxy_z : face true (compOf x y hxy) = face false z),
      compOf x (compOf y z hyz) hx_yz = compOf (compOf x y hxy) z hxy_z)
    (x y : S) (h : face true x = face false y)
    (hc : (ofPartial face compOf hface hsrc_comp htgt_comp hunit_left hunit_right
      hassoc).Composable x y) :
    (ofPartial face compOf hface hsrc_comp htgt_comp hunit_left hunit_right hassoc).comp x y hc =
      compOf x y h :=
  comp_eq_of_mem _ hc ⟨h, rfl⟩

/-- Morphism (functor) between single-set categories `C` and `D`. -/
@[ext]
structure Morphism {S : Type u} {T : Type v} (C : SingleSetCat S) (D : SingleSetCat T) where
  /-- Underlying function on cells. -/
  toFun : S → T
  /-- Preservation of face maps: $f(\delta^\alpha x) = {\delta'}^\alpha (f(x))$. -/
  map_face' : ∀ (α : Bool) (x : S), toFun (C.face α x) = D.face α (toFun x)
  /-- Preservation of partial composition on composable pairs. -/
  map_comp' : ∀ {x y : S} (h : C.Composable x y)
    (h' : D.Composable (toFun x) (toFun y)),
    toFun (C.comp x y h) = D.comp (toFun x) (toFun y) h'

namespace Morphism

variable {S : Type u} {T : Type v} {W : Type w}
  {C : SingleSetCat S} {D : SingleSetCat T} {E : SingleSetCat W}

lemma map_face (f : Morphism C D) (α : Bool) (x : S) :
    f.toFun (C.face α x) = D.face α (f.toFun x) := f.map_face' α x

lemma map_composable (f : Morphism C D) {x y : S} (h : C.Composable x y) :
    D.Composable (f.toFun x) (f.toFun y) := by
  rw [D.composable_iff, ← f.map_face, ← f.map_face]
  exact congrArg f.toFun ((C.composable_iff x y).mp h)

lemma map_comp (f : Morphism C D) {x y : S} (h : C.Composable x y)
    (h' : D.Composable (f.toFun x) (f.toFun y) := f.map_composable h) :
    f.toFun (C.comp x y h) = D.comp (f.toFun x) (f.toFun y) h' :=
  f.map_comp' h h'

lemma map_mem_mcomp (f : Morphism C D) {x y z : S} (hz : z ∈ C.mcomp x y) :
    f.toFun z ∈ D.mcomp (f.toFun x) (f.toFun y) := by
  have h : C.Composable x y := ⟨z, hz⟩
  rw [C.eq_comp_of_mem hz, f.map_comp h]
  exact D.comp_mem _

/-- Identity morphism on a single-set category. -/
def id (C : SingleSetCat S) : Morphism C C where
  toFun x := x
  map_face' _ _ := rfl
  map_comp' _ _ := rfl

/-- Composition of morphisms of single-set categories. -/
def comp (g : Morphism D E) (f : Morphism C D) : Morphism C E where
  toFun := g.toFun ∘ f.toFun
  map_face' α x := by simp only [Function.comp_apply, f.map_face, g.map_face]
  map_comp' {x y} h h' := by
    simp only [Function.comp_apply]
    have h₁ : D.Composable (f.toFun x) (f.toFun y) := f.map_composable h
    rw [f.map_comp h h₁, g.map_comp h₁ h']

end Morphism

/-- Bundled object of the category of single-set categories. -/
structure Obj : Type (u + 1) where
  /-- Underlying set of cells. -/
  Carrier : Type u
  /-- Single-set category structure on `Carrier`. -/
  str : SingleSetCat Carrier

instance : CategoryTheory.Category Obj.{u} where
  Hom A B := Morphism A.str B.str
  id A := Morphism.id A.str
  comp f g := Morphism.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-! ### Bridge to `CategoryTheory.StreetOneCat` -/

/-- Converts a single-set category `C` (diagrammatic order $\delta^+ x = \delta^- y$) into a
`CategoryTheory.StreetOneCat` (categorical order `src a = tgt b`, reversing composition order). -/
noncomputable def toStreetOneCat (C : SingleSetCat S) : CategoryTheory.StreetOneCat S where
  src := C.face false
  tgt := C.face true
  comp a b h := C.comp b a ((C.composable_iff b a).mpr h.symm)
  src_src := C.face_face false false
  tgt_src := C.face_face true false
  tgt_tgt := C.face_face true true
  src_tgt := C.face_face false true
  src_comp h := C.face_comp_left ((C.composable_iff _ _).mpr h.symm)
  tgt_comp_eq h := C.face_comp_right ((C.composable_iff _ _).mpr h.symm)
  comp_right_id {_ v} hv _ := C.comp_eq_of_isId_left ((C.isId_iff_face true v).mpr hv) _
  comp_left_id {_ _} hu _ := C.comp_eq_of_isId_right hu _
  comp_assoc' hab hbc _ _ :=
    (C.comp_assoc ((C.composable_iff _ _).mpr hbc.symm)
      ((C.composable_iff _ _).mpr hab.symm) _ _).symm

/-- Converts a `CategoryTheory.StreetOneCat` into a `SingleSetCat` by reversing composition
order. -/
noncomputable def ofStreetOneCat (D : CategoryTheory.StreetOneCat S) : SingleSetCat S :=
  ofPartial (fun α x ↦ if α then D.tgt x else D.src x)
    (fun x y h ↦ D.comp y x h.symm)
    (fun α β x ↦ by cases α <;> cases β <;> simp)
    (fun x y h ↦ by simp [D.src_comp h.symm])
    (fun x y h ↦ by simp [D.tgt_comp_eq h.symm])
    (fun x ↦ D.comp_eq_of_isZeroCell (D.isZeroCell_src x) (D.tgt_src x).symm)
    (fun x ↦ D.left_comp_eq_of_isZeroCell (D.isZeroCell_tgt x) (D.src_tgt x))
    (fun x y z hxy hyz hx_yz hxy_z ↦ by
      simp only [ite_true] at hxy hyz hx_yz hxy_z ⊢
      exact (D.comp_assoc hyz.symm hxy.symm).symm)

lemma toStreetOneCat_ofStreetOneCat (D : CategoryTheory.StreetOneCat S) :
    toStreetOneCat (ofStreetOneCat D) = D := by
  refine CategoryTheory.StreetOneCat.ext (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
  intro a b h₁ _
  exact ofPartial_comp _ _ _ _ _ _ _ _ b a h₁.symm _

lemma ofStreetOneCat_toStreetOneCat (C : SingleSetCat S) :
    ofStreetOneCat (toStreetOneCat C) = C := by
  ext x y z
  · simp only [ofStreetOneCat, ofPartial, toStreetOneCat, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, rfl⟩
      exact C.comp_mem _
    · intro hz
      refine ⟨(C.composable_iff x y).mp ⟨z, hz⟩, ?_⟩
      exact (C.comp_eq_of_mem ⟨z, hz⟩ hz).symm
  · cases x <;> rfl

/-- Canonical equivalence between `SingleSetCat S` and `CategoryTheory.StreetOneCat S`. -/
noncomputable def equivStreetOneCat (S : Type u) :
    SingleSetCat S ≃ CategoryTheory.StreetOneCat S where
  toFun := toStreetOneCat
  invFun := ofStreetOneCat
  left_inv := ofStreetOneCat_toStreetOneCat
  right_inv := toStreetOneCat_ofStreetOneCat

/-- A function is a `SingleSetCat.Morphism` wrt `C` and `D` iff it is an
`IsStreetOneFunctor` wrt `toStreetOneCat C` and `toStreetOneCat D`. -/
lemma isStreetOneFunctor_iff_morphism {S T : Type u} (C : SingleSetCat S) (D : SingleSetCat T)
    (f : S → T) :
    CategoryTheory.IsStreetOneFunctor (toStreetOneCat C) (toStreetOneCat D) f ↔
      ∃ m : Morphism C D, m.toFun = f := by
  rw [CategoryTheory.isStreetOneFunctor_iff]
  constructor
  · rintro ⟨hs, ht, hc⟩
    refine ⟨⟨f, fun α x ↦ Bool.rec (hs x) (ht x) α, fun {x y} h h' ↦ ?_⟩, rfl⟩
    have hyx : (toStreetOneCat C).src y = (toStreetOneCat C).tgt x :=
      ((C.composable_iff x y).mp h).symm
    obtain ⟨h'', heq⟩ := hc y x hyx
    exact heq
  · rintro ⟨m, rfl⟩
    refine ⟨m.map_face false, m.map_face true, fun a b h ↦ ?_⟩
    have hba : C.Composable b a := (C.composable_iff b a).mpr h.symm
    have hba' : D.Composable (m.toFun b) (m.toFun a) := m.map_composable hba
    exact ⟨((D.composable_iff _ _).mp hba').symm, m.map_comp hba hba'⟩

private def walkingArrowFace (α : Bool) (a : Fin 3) : Fin 3 :=
  if α then (match a with | 0 => 0 | 1 => 1 | 2 => 1)
  else (match a with | 0 => 0 | 1 => 1 | 2 => 0)

private def walkingArrowComp (a b : Fin 3)
    (_h : walkingArrowFace true a = walkingArrowFace false b) : Fin 3 :=
  if a = 0 then b else a

private noncomputable def walkingArrowSingleSetCat : SingleSetCat (Fin 3) :=
  ofPartial walkingArrowFace walkingArrowComp
    (by decide)
    (fun x y h ↦ by revert x y h; decide)
    (fun x y h ↦ by revert x y h; decide)
    (by decide)
    (by decide)
    (fun x y z hab hbc ha_bc hab_c ↦ by revert x y z hab hbc ha_bc hab_c; decide)

/-- Non-vacuity witness: there exists a nontrivial single-set category with both identity cells
and non-identity cells. -/
lemma exists_nontrivial_singleSetCat :
    ∃ (S : Type) (_ : Nontrivial S) (C : SingleSetCat S) (x y : S) (_ : C.IsId x),
      ¬ C.IsId y := by
  refine ⟨Fin 3, ⟨0, 1, by decide⟩, walkingArrowSingleSetCat, 0, 2, rfl, ?_⟩
  rw [isId_iff]
  decide

end SingleSetCat

end Papers.arxiv_2401_10553
