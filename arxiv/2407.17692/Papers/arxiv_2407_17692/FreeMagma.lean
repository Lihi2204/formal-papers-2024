module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Free
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Free Magmas, Gradations, and Minimal Generating Sets

This module formalizes the first part of Section 2 of Carles Cardó,
*Arithmetic and $k$-maximality of the cyclic free magma* (`arXiv:2407.17692v1`) under standard
Lean axioms, establishing additive magma gradations, minimal generating sets, homogeneous length
slices, quotient presentations, and generator bijections of `FreeAddMagma`.

## Main declarations

- `Papers.arxiv_2407_17692.AddMagma.IsGradation`, `Papers.arxiv_2407_17692.AddMagma.IsGraded`
- `Papers.arxiv_2407_17692.AddSubsemigroup.IsMinGeneratingSet`,
  `Papers.arxiv_2407_17692.AddSubsemigroup.isMinGeneratingSet_iff_forall_notMem_closure_diff`
- `Papers.arxiv_2407_17692.AddMagma.IsFree`, `Papers.arxiv_2407_17692.Equiv.freeAddMagmaCongr`,
  `Papers.arxiv_2407_17692.FreeAddMagma.addEquivToEquiv`,
  `Papers.arxiv_2407_17692.FreeAddMagma.nonempty_addEquiv_iff`
- `Papers.arxiv_2407_17692.FreeAddMagma.setOf_length_eq_one`,
  `Papers.arxiv_2407_17692.FreeAddMagma.setOf_length_eq_of_one_lt`,
  `Papers.arxiv_2407_17692.FreeAddMagma.length_of`,
  `Papers.arxiv_2407_17692.FreeAddMagma.length_add`,
  `Papers.arxiv_2407_17692.FreeAddMagma.isGradation_length`
- `Papers.arxiv_2407_17692.FreeAddMagma.eq_range_of_of_closure_eq_top_of_isMinGeneratingSet`,
  `Papers.arxiv_2407_17692.FreeAddMagma.quotientKerEquivOfSurjective`,
  `Papers.arxiv_2407_17692.FreeAddMagma.quotientKerLiftIdEquiv`

## Source correspondence

- `\label{DefMagma}`: `AddMagma.IsGradation`, `AddMagma.IsGraded`,
  `AddSubsemigroup.IsMinGeneratingSet`.
- `\label{FreeMagma}`: `AddMagma.IsFree`, `FreeAddMagma.setOf_length_eq_one`,
  `FreeAddMagma.setOf_length_eq_of_one_lt`, `FreeAddMagma.isGradation_length`,
  `FreeAddMagma.eq_range_of_of_closure_eq_top_of_isMinGeneratingSet`,
  `FreeAddMagma.quotientKerLiftIdEquiv`, `FreeAddMagma.nonempty_addEquiv_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17692

open scoped Pointwise

universe u v

/-! ### Part 1: Gradations and minimal generating sets -/

namespace AddMagma

section Gradation

variable {M : Type*} {N : Type*} [Add M] [Add N]

/-- A gradation of an additive magma `M` is a strictly positive length function `ℓ : M → ℕ`
satisfying `ℓ (x + y) = ℓ x + ℓ y`. -/
def IsGradation (ℓ : M → ℕ) : Prop :=
  (∀ x, 0 < ℓ x) ∧ ∀ x y, ℓ (x + y) = ℓ x + ℓ y

theorem isGradation_def (ℓ : M → ℕ) :
    IsGradation ℓ = ((∀ x, 0 < ℓ x) ∧ ∀ x y, ℓ (x + y) = ℓ x + ℓ y) := rfl

@[simp, grind =]
theorem isGradation_iff {ℓ : M → ℕ} :
    IsGradation ℓ ↔ (∀ x, 0 < ℓ x) ∧ ∀ x y, ℓ (x + y) = ℓ x + ℓ y := Iff.rfl

/-- Every element has strictly positive value under a gradation. -/
theorem IsGradation.pos {ℓ : M → ℕ} (h : IsGradation ℓ) (x : M) : 0 < ℓ x := h.1 x

/-- A gradation is additive with respect to magma addition. -/
theorem IsGradation.map_add {ℓ : M → ℕ} (h : IsGradation ℓ) (x y : M) :
    ℓ (x + y) = ℓ x + ℓ y := h.2 x y

/-- The gradation of a left summand is strictly smaller than that of the sum. -/
theorem IsGradation.lt_add_left {ℓ : M → ℕ} (h : IsGradation ℓ) (x y : M) :
    ℓ x < ℓ (x + y) := by
  rw [h.map_add]
  exact Nat.lt_add_of_pos_right (h.pos y)

/-- The gradation of a right summand is strictly smaller than that of the sum. -/
theorem IsGradation.lt_add_right {ℓ : M → ℕ} (h : IsGradation ℓ) (x y : M) :
    ℓ y < ℓ (x + y) := by
  rw [h.map_add]
  exact Nat.lt_add_of_pos_left (h.pos x)

/-- Pulling a gradation back along an additive magma homomorphism yields a gradation. -/
theorem IsGradation.comp_addHom {ℓ : M → ℕ} (h : IsGradation ℓ) (f : N →ₙ+ M) :
    IsGradation (ℓ ∘ f) :=
  ⟨fun x ↦ h.pos (f x), fun x y ↦ by simp [Function.comp_apply, h.map_add]⟩

/-- Pulling a gradation back along an additive equivalence yields a gradation. -/
theorem IsGradation.comp_addEquiv {ℓ : M → ℕ} (h : IsGradation ℓ) (e : N ≃+ M) :
    IsGradation (ℓ ∘ e) :=
  h.comp_addHom e.toAddHom

/-- Restricting a gradation to an additive submagma yields a gradation on the submagma. -/
theorem IsGradation.restrict {ℓ : M → ℕ} (h : IsGradation ℓ) (S : AddSubsemigroup M) :
    IsGradation (fun x : S ↦ ℓ x) :=
  h.comp_addHom (AddMemClass.subtype S)

/-- Pointwise sum of gradations on `M` and `N` is a gradation on `M × N`. -/
theorem IsGradation.prod {ℓ₁ : M → ℕ} {ℓ₂ : N → ℕ} (h₁ : IsGradation ℓ₁) (h₂ : IsGradation ℓ₂) :
    IsGradation (fun p : M × N ↦ ℓ₁ p.1 + ℓ₂ p.2) :=
  ⟨fun p ↦ Nat.add_pos_left (h₁.pos p.1) (ℓ₂ p.2), fun p q ↦ by
    simp [h₁.map_add, h₂.map_add, Nat.add_add_add_comm]⟩

end Gradation

/-- An additive magma `M` is graded if it admits a gradation `ℓ : M → ℕ`. -/
class IsGraded (M : Type*) [Add M] : Prop where
  /-- Existence of a gradation on `M`. -/
  exists_isGradation : ∃ ℓ : M → ℕ, IsGradation ℓ

theorem isGraded_def (M : Type*) [Add M] : IsGraded M ↔ ∃ ℓ : M → ℕ, IsGradation ℓ :=
  ⟨fun h ↦ h.exists_isGradation, fun h ↦ ⟨h⟩⟩

section IsGradedAPI

variable {M : Type*} {N : Type*} [Add M] [Add N]

theorem isGraded_iff : IsGraded M ↔ ∃ ℓ : M → ℕ, IsGradation ℓ := isGraded_def M

/-- Pulling back `IsGraded` along any additive magma homomorphism. -/
theorem IsGraded.of_addHom [IsGraded M] (f : N →ₙ+ M) : IsGraded N := by
  obtain ⟨ℓ, hℓ⟩ := IsGraded.exists_isGradation (M := M)
  exact ⟨ℓ ∘ f, hℓ.comp_addHom f⟩

/-- Transferring `IsGraded` across an additive equivalence. -/
theorem IsGraded.of_addEquiv [IsGraded M] (e : M ≃+ N) : IsGraded N :=
  IsGraded.of_addHom e.symm.toAddHom

/-- Every submagma of a graded magma is graded. -/
instance instIsGradedSubtype [IsGraded M] (S : AddSubsemigroup M) : IsGraded S :=
  IsGraded.of_addHom (AddMemClass.subtype S)

/-- Every empty magma is vacuously graded. -/
instance instIsGradedOfIsEmpty [IsEmpty M] : IsGraded M :=
  ⟨⟨fun x ↦ IsEmpty.elim ‹IsEmpty M› x, fun x ↦ IsEmpty.elim ‹IsEmpty M› x,
    fun x ↦ IsEmpty.elim ‹IsEmpty M› x⟩⟩

/-- Direct products of graded magmas are graded. -/
instance instIsGradedProd [IsGraded M] [IsGraded N] : IsGraded (M × N) := by
  obtain ⟨ℓ₁, h₁⟩ := IsGraded.exists_isGradation (M := M)
  obtain ⟨ℓ₂, h₂⟩ := IsGraded.exists_isGradation (M := N)
  exact ⟨_, h₁.prod h₂⟩

/-- A magma containing an idempotent element `x + x = x` cannot be graded. -/
theorem not_isGraded_of_add_eq_self {x : M} (hx : x + x = x) : ¬ IsGraded M := by
  rintro ⟨ℓ, hpos, hadd⟩
  have h1 := hpos x
  have h2 := hadd x x
  rw [hx] at h2
  omega

end IsGradedAPI

end AddMagma

/-- Additive equivalences preserve `AddMagma.IsGraded`. -/
theorem AddEquiv.isGraded_iff {M N : Type*} [Add M] [Add N] (e : M ≃+ N) :
    AddMagma.IsGraded M ↔ AddMagma.IsGraded N :=
  ⟨fun _ ↦ AddMagma.IsGraded.of_addEquiv e, fun _ ↦ AddMagma.IsGraded.of_addEquiv e.symm⟩

namespace AddSubsemigroup
open _root_.AddSubsemigroup

variable {M : Type*} [Add M]

/-- An element belongs to `AddSubsemigroup.closure s` if and only if it belongs to `s` or
is the sum of two elements of `AddSubsemigroup.closure s`. -/
theorem mem_closure_iff_mem_or_exists_add {s : Set M} {z : M} :
    z ∈ closure s ↔ z ∈ s ∨ ∃ x ∈ closure s, ∃ y ∈ closure s, z = x + y := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · induction hz using closure_induction with
    | mem x hx => exact Or.inl hx
    | add x y hx hy _ _ => exact Or.inr ⟨x, hx, y, hy, rfl⟩
  · rintro (hz | ⟨x, hx, y, hy, rfl⟩)
    · exact subset_closure hz
    · exact add_mem hx hy

/-- A subset `X : Set M` is a minimal generating set if every proper subset `Y ⊂ X` generates a
strictly smaller submagma `closure Y < closure X`. -/
def IsMinGeneratingSet (X : Set M) : Prop :=
  ∀ ⦃Y : Set M⦄, Y ⊂ X → closure Y < closure X

theorem isMinGeneratingSet_def (X : Set M) :
    IsMinGeneratingSet X = ∀ ⦃Y : Set M⦄, Y ⊂ X → closure Y < closure X := rfl

theorem isMinGeneratingSet_iff {X : Set M} :
    IsMinGeneratingSet X ↔ ∀ ⦃Y : Set M⦄, Y ⊂ X → closure Y < closure X := Iff.rfl

/-- Irredundancy characterization: `X` is a minimal generating set if and only if no element
`x ∈ X` belongs to the submagma generated by `X \ {x}`. -/
theorem isMinGeneratingSet_iff_forall_notMem_closure_diff {X : Set M} :
    IsMinGeneratingSet X ↔ ∀ x ∈ X, x ∉ closure (X \ {x}) := by
  refine ⟨fun h x hx hxmem ↦ ?_, fun h Y hYX ↦ ?_⟩
  · have hssub : X \ {x} ⊂ X := ⟨Set.sdiff_subset, fun hsub ↦ (hsub hx).2 rfl⟩
    have hlt : closure (X \ {x}) < closure X := h hssub
    refine hlt.not_ge (closure_le.mpr fun y hy ↦ ?_)
    by_cases hyx : y = x
    · exact hyx ▸ hxmem
    · exact subset_closure ⟨hy, hyx⟩
  · obtain ⟨x, hxX, hxY⟩ := Set.exists_of_ssubset hYX
    refine lt_of_le_of_ne (closure_mono hYX.subset) fun heq ↦ ?_
    have hxcl : x ∈ closure Y := heq.symm ▸ subset_closure hxX
    exact h x hxX (closure_mono (Set.subset_sdiff_singleton hYX.subset hxY) hxcl)

/-- The empty set is vacuously a minimal generating set. -/
@[simp]
theorem isMinGeneratingSet_empty : IsMinGeneratingSet (∅ : Set M) := by
  intro _ hY
  obtain ⟨_, hx, _⟩ := Set.exists_of_ssubset hY
  exact hx.elim

/-- Every singleton subset is a minimal generating set. -/
@[simp]
theorem isMinGeneratingSet_singleton (x : M) : IsMinGeneratingSet ({x} : Set M) := by
  rw [isMinGeneratingSet_iff_forall_notMem_closure_diff]
  rintro y rfl
  simp [notMem_bot]

end AddSubsemigroup

/-! ### Part 2: Free additive magmas and universal/folklore properties -/

namespace FreeAddMagma
open _root_.FreeAddMagma

section Injectivity

variable {X : Type u}

private def fstAux : FreeAddMagma X → FreeAddMagma X
  | of a => of a
  | x + _ => x

private def sndAux : FreeAddMagma X → FreeAddMagma X
  | of a => of a
  | _ + y => y

private def getOfOr (d : X) : FreeAddMagma X → X
  | of a => a
  | _ + _ => d

/-- `FreeAddMagma.of` is injective. -/
theorem of_injective : Function.Injective (of (α := X)) :=
  fun a _ h ↦ congrArg (getOfOr a) h

theorem of_inj {a b : X} : of a = of b ↔ a = b := of_injective.eq_iff
attribute [scoped simp, scoped grind =] of_inj

theorem of_ne_add (a : X) (x y : FreeAddMagma X) : of a ≠ x + y := by
  intro h
  have hlen := congrArg length h
  have hx := length_pos x
  have hy := length_pos y
  change 1 = x.length + y.length at hlen
  omega
attribute [scoped simp] of_ne_add

theorem add_ne_of (x y : FreeAddMagma X) (a : X) : x + y ≠ of a := (of_ne_add a x y).symm
attribute [scoped simp] add_ne_of

theorem add_inj {x y x' y' : FreeAddMagma X} : x + y = x' + y' ↔ x = x' ∧ y = y' :=
  ⟨fun h ↦ ⟨congrArg fstAux h, congrArg sndAux h⟩, fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩
attribute [scoped simp, scoped grind =] add_inj

theorem length_of (a : X) : (of a).length = 1 := rfl
attribute [scoped simp] length_of

theorem length_add (x y : FreeAddMagma X) : (x + y).length = x.length + y.length := rfl
attribute [scoped simp] length_add

/-- An element of `FreeAddMagma X` is indecomposable if and only if it lies in the range of `of`. -/
theorem forall_ne_add_iff_mem_range_of {z : FreeAddMagma X} :
    (∀ x y : FreeAddMagma X, z ≠ x + y) ↔ z ∈ Set.range (of (α := X)) := by
  cases z with
  | of a => exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ x y ↦ of_ne_add a x y⟩
  | add u v => exact ⟨fun h ↦ (h u v rfl).elim, fun ⟨a, ha⟩ ↦ (of_ne_add a u v ha).elim⟩

end Injectivity

end FreeAddMagma

namespace AddMagma

/-- An additive magma `M` is free if it is isomorphic to `FreeAddMagma X` for some type `X`. -/
class IsFree (M : Type u) [Add M] : Prop where
  /-- Existence of a generating type `X` and an additive isomorphism `FreeAddMagma X ≃+ M`. -/
  exists_addEquiv : ∃ X : Type u, Nonempty (FreeAddMagma X ≃+ M)

theorem isFree_def (M : Type u) [Add M] :
    IsFree M ↔ ∃ X : Type u, Nonempty (FreeAddMagma X ≃+ M) :=
  ⟨fun h ↦ h.exists_addEquiv, fun h ↦ ⟨h⟩⟩

theorem isFree_iff {M : Type u} [Add M] :
    IsFree M ↔ ∃ X : Type u, Nonempty (FreeAddMagma X ≃+ M) := isFree_def M

end AddMagma

/-- A bijection `X ≃ Y` induces an additive isomorphism `FreeAddMagma X ≃+ FreeAddMagma Y`. -/
def Equiv.freeAddMagmaCongr {X : Type u} {Y : Type v} (e : X ≃ Y) :
    FreeAddMagma X ≃+ FreeAddMagma Y where
  toFun := FreeAddMagma.map e
  invFun := FreeAddMagma.map e.symm
  left_inv x := by
    induction x with
    | ih1 a => simp
    | ih2 u v ihu ihv => simp [map_add, ihu, ihv]
  right_inv y := by
    induction y with
    | ih1 b => simp
    | ih2 u v ihu ihv => simp [map_add, ihu, ihv]
  map_add' := map_add (FreeAddMagma.map e)

@[simp]
theorem Equiv.freeAddMagmaCongr_of {X : Type u} {Y : Type v} (e : X ≃ Y) (x : X) :
    Equiv.freeAddMagmaCongr e (FreeAddMagma.of x) = FreeAddMagma.of (e x) := rfl

@[simp]
theorem Equiv.freeAddMagmaCongr_symm {X : Type u} {Y : Type v} (e : X ≃ Y) :
    (Equiv.freeAddMagmaCongr e).symm = Equiv.freeAddMagmaCongr e.symm := rfl

/-- Every `FreeAddMagma X` is a free additive magma. -/
instance FreeAddMagma.instIsFree (X : Type u) : AddMagma.IsFree (FreeAddMagma X) :=
  ⟨⟨X, ⟨AddEquiv.refl (FreeAddMagma X)⟩⟩⟩

/-- Transferring `AddMagma.IsFree` across an additive equivalence. -/
theorem AddMagma.IsFree.of_addEquiv {M : Type u} {N : Type v} [Add M] [Add N]
    [AddMagma.IsFree M] (e : M ≃+ N) : AddMagma.IsFree N := by
  obtain ⟨X, ⟨f⟩⟩ := AddMagma.IsFree.exists_addEquiv (M := M)
  let g : X → N := fun x ↦ e (f (_root_.FreeAddMagma.of x))
  have hg : Function.Injective g :=
    e.injective.comp (f.injective.comp FreeAddMagma.of_injective)
  exact ⟨⟨Set.range g,
    ⟨(Equiv.freeAddMagmaCongr (Equiv.ofInjective g hg).symm).trans (f.trans e)⟩⟩⟩

/-- Additive equivalences preserve `AddMagma.IsFree`. -/
theorem AddEquiv.isFree_iff {M : Type u} {N : Type v} [Add M] [Add N] (e : M ≃+ N) :
    AddMagma.IsFree M ↔ AddMagma.IsFree N :=
  ⟨fun _ ↦ AddMagma.IsFree.of_addEquiv e, fun _ ↦ AddMagma.IsFree.of_addEquiv e.symm⟩

namespace FreeAddMagma
open _root_.FreeAddMagma

section HomogeneousPartition

variable {X : Type u}

/-- The elements of length `1` in `FreeAddMagma X` are precisely the generators `of x`. -/
theorem setOf_length_eq_one (X : Type u) :
    {x : FreeAddMagma X | x.length = 1} = Set.range (of (α := X)) := by
  ext z
  rw [Set.mem_ofPred_eq]
  refine FreeAddMagma.recOnAdd z (fun a ↦ by simp) fun x y _ _ ↦ ?_
  have hx := length_pos x
  have hy := length_pos y
  simp only [length_add, Set.mem_range, of_ne_add, exists_false, iff_false]
  omega

/-- Homogeneous length decomposition of `FreeAddMagma X` for `1 < n`. -/
theorem setOf_length_eq_of_one_lt {n : ℕ} (hn : 1 < n) :
    {x : FreeAddMagma X | x.length = n} =
      ⋃ k ∈ Finset.Ico 1 n,
        {x : FreeAddMagma X | x.length = k} + {x : FreeAddMagma X | x.length = n - k} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico, Set.mem_add]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · revert hz
    refine FreeAddMagma.recOnAdd z (fun a hz ↦ ?_) fun x y _ _ hz ↦ ?_
    · simp only [length_of] at hz
      omega
    · have hx := length_pos x
      have hy := length_pos y
      simp only [length_add] at hz
      exact ⟨x.length, ⟨hx, by omega⟩, x, rfl, y, by omega, rfl⟩
  · rintro ⟨k, ⟨hk1, hkn⟩, x, hx, y, hy, rfl⟩
    rw [length_add, hx, hy]
    omega

/-- The homogeneous length slices of `FreeAddMagma X` are pairwise disjoint. -/
theorem pairwiseDisjoint_setOf_length_eq (X : Type u) :
    (Set.univ : Set ℕ).PairwiseDisjoint (fun n ↦ {x : FreeAddMagma X | x.length = n}) :=
  fun _ _ _ _ hmn ↦ Set.disjoint_left.mpr fun _ hxm hxn ↦ hmn (hxm.symm.trans hxn)

/-- `FreeAddMagma X` is the union of its positive homogeneous length slices. -/
theorem biUnion_setOf_length_eq (X : Type u) :
    ⋃ n ∈ {n : ℕ | 1 ≤ n}, {x : FreeAddMagma X | x.length = n} = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨x.length, length_pos x, rfl⟩

/-- `FreeAddMagma.length` is a gradation on `FreeAddMagma X`. -/
theorem isGradation_length : AddMagma.IsGradation (length (α := X)) := ⟨length_pos, length_add⟩

/-- Every free additive magma is graded by length. -/
instance instIsGraded (X : Type u) : AddMagma.IsGraded (FreeAddMagma X) :=
  ⟨⟨length, isGradation_length⟩⟩

end HomogeneousPartition

section GeneratorsAndQuotients

variable {X : Type u}

theorem of_mem_closure_iff {s : Set (FreeAddMagma X)} {a : X} :
    of a ∈ AddSubsemigroup.closure s ↔ of a ∈ s := by
  rw [AddSubsemigroup.mem_closure_iff_mem_or_exists_add]
  simp
attribute [scoped simp] of_mem_closure_iff

/-- The image of `FreeAddMagma.of` generates the whole free magma `⊤`. -/
theorem closure_range_of (X : Type u) :
    AddSubsemigroup.closure (Set.range (of (α := X))) = ⊤ :=
  eq_top_iff.mpr fun x _ ↦
    FreeAddMagma.recOnAdd x (fun a ↦ AddSubsemigroup.subset_closure ⟨a, rfl⟩)
      fun _ _ ihu ihv ↦ add_mem ihu ihv
attribute [scoped simp] closure_range_of

/-- `Set.range FreeAddMagma.of` is a minimal generating set of `FreeAddMagma X`. -/
theorem isMinGeneratingSet_range_of (X : Type u) :
    AddSubsemigroup.IsMinGeneratingSet (Set.range (of (α := X))) := by
  rw [AddSubsemigroup.isMinGeneratingSet_iff_forall_notMem_closure_diff]
  rintro _ ⟨a, rfl⟩
  rw [of_mem_closure_iff]
  simp

/-- Every generating set of `FreeAddMagma X` contains `Set.range FreeAddMagma.of`. -/
theorem range_of_subset_of_closure_eq_top {S : Set (FreeAddMagma X)}
    (hS : AddSubsemigroup.closure S = ⊤) : Set.range (of (α := X)) ⊆ S := by
  rintro _ ⟨a, rfl⟩
  rw [← of_mem_closure_iff, hS]
  exact AddSubsemigroup.mem_top _

/-- `Set.range FreeAddMagma.of` is the unique minimal generating set of `FreeAddMagma X`. -/
theorem eq_range_of_of_closure_eq_top_of_isMinGeneratingSet {S : Set (FreeAddMagma X)}
    (hS : AddSubsemigroup.closure S = ⊤) (hmin : AddSubsemigroup.IsMinGeneratingSet S) :
    S = Set.range (of (α := X)) := by
  have hsub := range_of_subset_of_closure_eq_top hS
  by_contra hne
  have hlt := hmin (lt_of_le_of_ne hsub (Ne.symm hne))
  rw [closure_range_of, hS] at hlt
  exact lt_irrefl _ hlt

/-- First isomorphism theorem for free magmas: if `FreeAddMagma.lift f` is surjective, the
quotient of `FreeAddMagma X` by `AddCon.ker (FreeAddMagma.lift f)` is isomorphic to `M`. -/
noncomputable def quotientKerEquivOfSurjective {M : Type v} [Add M] (f : X → M)
    (hf : Function.Surjective (lift f)) :
    (AddCon.ker (lift f)).Quotient ≃+ M :=
  let φ : (AddCon.ker (lift f)).Quotient →ₙ+ M :=
    { toFun := fun q ↦ AddCon.liftOn q (lift f) fun _ _ h ↦ h
      map_add' := fun q₁ q₂ ↦ AddCon.induction_on₂ q₁ q₂ fun x y ↦ map_add (lift f) x y }
  AddEquiv.ofBijective φ (by
    refine ⟨fun q₁ q₂ ↦ AddCon.induction_on₂ q₁ q₂ fun _ _ h ↦ (AddCon.eq _).mpr h, fun m ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hf m
    exact ⟨x, rfl⟩)

/-- Every additive magma `M` is isomorphic to the quotient of `FreeAddMagma M` by the kernel
congruence of `FreeAddMagma.lift id`. -/
def quotientKerLiftIdEquiv {M : Type u} [Add M] :
    (AddCon.ker (lift (id : M → M))).Quotient ≃+ M where
  toFun q := AddCon.liftOn q (lift (id : M → M)) fun _ _ h ↦ h
  invFun m := (of m : (AddCon.ker (lift (id : M → M))).Quotient)
  left_inv q := AddCon.induction_on q fun _ ↦ (AddCon.eq _).mpr rfl
  right_inv _ := rfl
  map_add' q₁ q₂ := AddCon.induction_on₂ q₁ q₂ fun x y ↦ map_add (lift (id : M → M)) x y

@[simp]
theorem quotientKerLiftIdEquiv_coe {M : Type u} [Add M] (x : FreeAddMagma M) :
    quotientKerLiftIdEquiv (x : (AddCon.ker (lift (id : M → M))).Quotient) =
      lift (id : M → M) x := rfl

@[simp]
theorem quotientKerLiftIdEquiv_symm_apply {M : Type u} [Add M] (m : M) :
    quotientKerLiftIdEquiv.symm m = (of m : (AddCon.ker (lift (id : M → M))).Quotient) := rfl

/-- Given an additive magma homomorphism `f : FreeAddMagma X →ₙ+ FreeAddMagma Y` sending every
generator to an indecomposable element, extract the induced map `X → Y` on generators. -/
def addHomToGeneratorMap {X : Type u} {Y : Type v} (f : FreeAddMagma X →ₙ+ FreeAddMagma Y)
    (hf : ∀ (x : X) (u v : FreeAddMagma Y), f (of x) ≠ u + v) (x : X) : Y :=
  match h : f (of x) with
  | of y => y
  | u + v => (hf x u v h).elim

@[simp]
theorem of_addHomToGeneratorMap {X : Type u} {Y : Type v}
    (f : FreeAddMagma X →ₙ+ FreeAddMagma Y)
    (hf : ∀ (x : X) (u v : FreeAddMagma Y), f (of x) ≠ u + v) (x : X) :
    of (addHomToGeneratorMap f hf x) = f (of x) := by
  dsimp only [addHomToGeneratorMap]
  split
  · rename_i y hy
    exact hy.symm
  · rename_i u v heq
    exact (hf x u v heq).elim

/-- An additive isomorphism `FreeAddMagma X ≃+ FreeAddMagma Y` restricts on indecomposable
elements to a bijection `X ≃ Y`. -/
def addEquivToEquiv {X : Type u} {Y : Type v} (e : FreeAddMagma X ≃+ FreeAddMagma Y) : X ≃ Y where
  toFun := addHomToGeneratorMap e.toAddHom fun x u v h ↦
    of_ne_add x (e.symm u) (e.symm v) (by simpa [map_add] using (congrArg e.symm h).symm)
  invFun := addHomToGeneratorMap e.symm.toAddHom fun y u v h ↦
    of_ne_add y (e u) (e v) (by simpa [map_add] using congrArg e h)
  left_inv x := of_injective (by simp)
  right_inv y := of_injective (by simp)

@[simp]
theorem of_addEquivToEquiv {X : Type u} {Y : Type v}
    (e : FreeAddMagma X ≃+ FreeAddMagma Y) (x : X) :
    of (addEquivToEquiv e x) = e (of x) :=
  of_addHomToGeneratorMap _ _ x

/-- Two free additive magmas `FreeAddMagma X` and `FreeAddMagma Y` are isomorphic if and only if
their generating types `X` and `Y` are in bijection. -/
theorem nonempty_addEquiv_iff {X Y : Type u} :
    Nonempty (FreeAddMagma X ≃+ FreeAddMagma Y) ↔ Nonempty (X ≃ Y) :=
  ⟨fun ⟨e⟩ ↦ ⟨addEquivToEquiv e⟩, fun ⟨e⟩ ↦ ⟨Equiv.freeAddMagmaCongr e⟩⟩

end GeneratorsAndQuotients

end FreeAddMagma


end Papers.arxiv_2407_17692
