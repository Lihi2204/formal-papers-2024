module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and
   posets", arXiv:2404.13361, https://arxiv.org/abs/2404.13361, DOI:
   https://doi.org/10.1007/s11083-025-09696-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Atoms
public import Mathlib.Order.Closure
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Heyting.Basic
public import PaperLib.Order.Ortholattice.Basic

/-!
# Core Definitions for Induced Orthogonality and Pseudocomplemented Posets

This module defines the fundamental constructions for Chajda, Kolařík, and Länger,
*Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and posets*
(`arXiv:2404.13361`):

1. **Induced orthogonality and polars**: On any partial order with bottom `α`, orthogonality is
   given by `Disjoint x y` (which coincides with `x ⊓ y = ⊥` in meet-semilattices with `0` and
   with `IsGLB {x, y} ⊥` in general posets). The orthogonal polar `orthoPolar A`, singleton polar
   `elemPolar a`, closure operator `orthoClosure α`, and complete ortholattice
   `OrthogonalityClosed α` ($\mathbf{Cl}(\mathbf{S})$) are constructed.
2. **Pseudocomplemented posets and skeletons**: The typeclass `IsPseudocomplemented P` captures
   posets with `⊥` and `ᶜ` satisfying `y ≤ xᶜ ↔ Disjoint x y` (equivalent to `xᶜ` being the
   greatest element `y` whose meet with `x` exists and equals `⊥`), together with the skeleton
   subtype `Skeleton P` ($P^* = \{x^* \mid x \in P\}$).

## Main declarations

- `Papers.arxiv_2404_13361.orthoPolar`, `Papers.arxiv_2404_13361.elemPolar`,
  `Papers.arxiv_2404_13361.orthoClosure`, `Papers.arxiv_2404_13361.OrthogonalityClosed`:
  orthogonal polars, double-orthogonal closure, and the complete ortholattice of closed subsets.
- `Papers.arxiv_2404_13361.IsPseudocomplemented`: mixin for pseudocomplemented posets,
  semilattices, and lattices, with instance `instIsPseudocomplementedOfHeytingAlgebra`.
- `Papers.arxiv_2404_13361.Skeleton`: the subtype $P^*$ of pseudocomplements.

## Source correspondence

- `main.tex`, Sections 2–3 (`L86-128`, `L306-331`).

## Formalization Notes

None in this core-definitions module; see `Semilattices.lean`, `PseudocomplementedPosets.lean`, and
`README.md#formalization-notes` for compiled statement discrepancies.
-/

public section

namespace Papers.arxiv_2404_13361

section Orthogonality

variable {α : Type*} [PartialOrder α] [OrderBot α]

/-- Orthogonality in a poset with `⊥` is `Disjoint x y`, i.e., `0` is the greatest lower bound of
`{x, y}` (which specializes to `x ⊓ y = ⊥` in a meet-semilattice with `0`). -/
theorem disjoint_iff_isGLB_pair_bot {x y : α} : Disjoint x y ↔ IsGLB ({x, y} : Set α) ⊥ := by
  refine ⟨fun h ↦ ⟨?_, fun z hz ↦ ?_⟩, fun h z hzx hzy ↦ ?_⟩
  · rintro z (rfl | rfl) <;> exact bot_le
  · exact h (hz (Set.mem_insert x {y})) (hz (Set.mem_insert_of_mem x rfl))
  · exact h.2 (by rintro w (rfl | rfl) <;> assumption)

/-- The orthogonal polar `A^\perp = {x | ∀ y ∈ A, Disjoint x y}` of a subset `A : Set α`. -/
def orthoPolar (A : Set α) : Set α :=
  {x : α | ∀ y ∈ A, Disjoint x y}

/-- Definitional unfolding of `orthoPolar`. -/
lemma orthoPolar_def (A : Set α) : orthoPolar A = {x : α | ∀ y ∈ A, Disjoint x y} := by
  rfl

/-- Membership characterization for `orthoPolar`. -/
@[simp, grind =]
lemma mem_orthoPolar_iff {A : Set α} {x : α} : x ∈ orthoPolar A ↔ ∀ y ∈ A, Disjoint x y := by
  rfl

/-- Singleton orthogonal polar `a^\perp = {a}^\perp = {x | Disjoint x a}`. -/
def elemPolar (a : α) : Set α :=
  orthoPolar {a}

/-- Definitional unfolding of `elemPolar`. -/
lemma elemPolar_def (a : α) : elemPolar a = orthoPolar {a} := by
  rfl

/-- Membership characterization for `elemPolar`. -/
@[simp, grind =]
lemma mem_elemPolar_iff {a x : α} : x ∈ elemPolar a ↔ Disjoint x a := by
  simp [elemPolar_def]

/-- `⊥` belongs to `orthoPolar A` for every subset `A`. -/
lemma bot_mem_orthoPolar (A : Set α) : (⊥ : α) ∈ orthoPolar A := by
  rw [mem_orthoPolar_iff]
  exact fun _ _ ↦ disjoint_bot_left

/-- `orthoPolar` is antitone with respect to set inclusion. -/
theorem orthoPolar_antitone : Antitone (orthoPolar : Set α → Set α) := by
  intro _ _ hsub _ hx
  rw [mem_orthoPolar_iff] at hx ⊢
  exact fun y hy ↦ hx y (hsub hy)

/-- The polar of `∅` is `Set.univ`. -/
@[simp]
lemma orthoPolar_empty : orthoPolar (∅ : Set α) = Set.univ := by
  ext x
  simp

/-- The polar of `Set.univ` is `{⊥}`. -/
@[simp]
lemma orthoPolar_univ : orthoPolar (Set.univ : Set α) = {⊥} := by
  ext x
  simp only [mem_orthoPolar_iff, Set.mem_univ, forall_true_left, Set.mem_singleton_iff]
  exact ⟨fun h ↦ disjoint_self.mp (h x), fun h y ↦ h ▸ disjoint_bot_left⟩

/-- The polar of `{⊥}` is `Set.univ`. -/
@[simp]
lemma orthoPolar_singleton_bot : orthoPolar ({⊥} : Set α) = Set.univ := by
  ext x
  simp

/-- `elemPolar ⊥ = Set.univ`. -/
@[simp]
lemma elemPolar_bot : elemPolar (⊥ : α) = Set.univ :=
  orthoPolar_singleton_bot

/-- Every subset `A` is contained in its double orthogonal polar `orthoPolar (orthoPolar A)`. -/
theorem subset_orthoPolar_orthoPolar (A : Set α) : A ⊆ orthoPolar (orthoPolar A) := by
  intro _ hx _ hy
  rw [mem_orthoPolar_iff] at hy
  exact (hy _ hx).symm

/-- Triple polar identity: `orthoPolar (orthoPolar (orthoPolar A)) = orthoPolar A`. -/
@[simp]
theorem orthoPolar_orthoPolar_orthoPolar (A : Set α) :
    orthoPolar (orthoPolar (orthoPolar A)) = orthoPolar A :=
  Set.Subset.antisymm
    (orthoPolar_antitone (subset_orthoPolar_orthoPolar A))
    (subset_orthoPolar_orthoPolar (orthoPolar A))

/-- Polars turn arbitrary unions into intersections. -/
theorem orthoPolar_iUnion {ι : Sort*} (A : ι → Set α) :
    orthoPolar (⋃ i, A i) = ⋂ i, orthoPolar (A i) := by
  ext x
  simp only [mem_orthoPolar_iff, Set.mem_iUnion, Set.mem_iInter, forall_exists_index]
  exact ⟨fun h i y hy ↦ h y i hy, fun h y i hy ↦ h i y hy⟩

/-- Polars turn `Set.sUnion` into `Set.sInter` of polars. -/
theorem orthoPolar_sUnion (S : Set (Set α)) :
    orthoPolar (⋃₀ S) = ⋂ A ∈ S, orthoPolar A := by
  ext x
  simp only [mem_orthoPolar_iff, Set.mem_sUnion, Set.mem_iInter, forall_exists_index, and_imp]
  exact ⟨fun h A hA y hy ↦ h y A hA hy, fun h y A hA hy ↦ h A hA y hy⟩

/-- Every polar `orthoPolar A` is the intersection of singleton polars `elemPolar x` for `x ∈ A`. -/
theorem orthoPolar_eq_iInter_elemPolar (A : Set α) :
    orthoPolar A = ⋂ x ∈ A, elemPolar x := by
  ext y
  simp

/-- For any subset `A`, `A ∩ orthoPolar A ⊆ {⊥}`. -/
theorem inter_orthoPolar_subset_singleton_bot (A : Set α) :
    A ∩ orthoPolar A ⊆ {⊥} := by
  rintro x ⟨hxA, hxP⟩
  rw [mem_orthoPolar_iff] at hxP
  exact Set.mem_singleton_iff.mpr (disjoint_self.mp (hxP x hxA))

/-- If `⊥ ∈ A`, then `A ∩ orthoPolar A = {⊥}`. -/
theorem inter_orthoPolar_eq_singleton_bot_of_bot_mem {A : Set α} (hbot : (⊥ : α) ∈ A) :
    A ∩ orthoPolar A = {⊥} :=
  Set.Subset.antisymm (inter_orthoPolar_subset_singleton_bot A)
    (Set.singleton_subset_iff.mpr ⟨hbot, bot_mem_orthoPolar A⟩)

/-- `elemPolar ⊤ = {⊥}` when `α` is a bounded order. -/
@[simp]
lemma elemPolar_top {β : Type*} [PartialOrder β] [BoundedOrder β] :
    elemPolar (⊤ : β) = {⊥} := by
  ext x
  simp

variable (α) in
/-- The double-orthogonal closure operator `A ↦ orthoPolar (orthoPolar A)` on `Set α`. -/
def orthoClosure : ClosureOperator (Set α) :=
  ClosureOperator.mk'
    (fun A ↦ orthoPolar (orthoPolar A))
    (fun _ _ h ↦ orthoPolar_antitone (orthoPolar_antitone h))
    subset_orthoPolar_orthoPolar
    (fun A ↦ (orthoPolar_orthoPolar_orthoPolar (orthoPolar A)).subset)

/-- Definitional unfolding of `orthoClosure`. -/
lemma orthoClosure_def :
    ⇑(orthoClosure α) = fun A : Set α ↦ orthoPolar (orthoPolar A) := by
  rfl

/-- Evaluation formula for `orthoClosure`. -/
@[simp, grind =]
lemma orthoClosure_apply (A : Set α) :
    orthoClosure α A = orthoPolar (orthoPolar A) := by
  rfl

/-- A set is closed under `orthoClosure α` iff `orthoPolar (orthoPolar A) = A`. -/
lemma isClosed_orthoClosure_iff {A : Set α} :
    (orthoClosure α).IsClosed A ↔ orthoPolar (orthoPolar A) = A := by
  rw [ClosureOperator.isClosed_iff]
  exact Iff.rfl

/-- A set `A` is closed iff `A = orthoPolar B` for some `B`. -/
theorem isClosed_iff_exists_orthoPolar {A : Set α} :
    (orthoClosure α).IsClosed A ↔ ∃ B : Set α, orthoPolar B = A := by
  rw [isClosed_orthoClosure_iff]
  exact ⟨fun h ↦ ⟨orthoPolar A, h⟩, fun ⟨B, hB⟩ ↦ hB ▸ orthoPolar_orthoPolar_orthoPolar B⟩

/-- Every polar `orthoPolar B` is closed. -/
@[simp]
theorem isClosed_orthoPolar (B : Set α) : (orthoClosure α).IsClosed (orthoPolar B) :=
  isClosed_orthoClosure_iff.mpr (orthoPolar_orthoPolar_orthoPolar B)

/-- Every singleton polar `elemPolar a` is closed. -/
@[simp]
theorem isClosed_elemPolar (a : α) : (orthoClosure α).IsClosed (elemPolar a) :=
  isClosed_orthoPolar {a}

/-- Every closed subset contains `⊥`. -/
theorem bot_mem_of_isClosed {A : Set α} (hA : (orthoClosure α).IsClosed A) : (⊥ : α) ∈ A := by
  rw [← isClosed_orthoClosure_iff.mp hA]
  exact bot_mem_orthoPolar _

/-- Every closed subset satisfies `A ∩ orthoPolar A = {⊥}`. -/
theorem inter_orthoPolar_eq_singleton_bot_of_isClosed {A : Set α}
    (hA : (orthoClosure α).IsClosed A) : A ∩ orthoPolar A = {⊥} :=
  inter_orthoPolar_eq_singleton_bot_of_bot_mem (bot_mem_of_isClosed hA)

/-- Closed subsets are closed under arbitrary intersections. -/
theorem isClosed_sInter {S : Set (Set α)} (hS : ∀ A ∈ S, (orthoClosure α).IsClosed A) :
    (orthoClosure α).IsClosed (⋂₀ S) :=
  (orthoClosure α).sInf_isClosed hS

variable (α) in
/-- The lattice $\mathbf{Cl}(\alpha)$ of subsets of `α` closed under double orthogonality. -/
structure OrthogonalityClosed where
  /-- Underlying subset of `α`. -/
  carrier : Set α
  /-- Closure condition `A^{\perp\perp} = A`. -/
  isClosed' : (orthoClosure α).IsClosed carrier

namespace OrthogonalityClosed

/-- `SetLike` instance for `OrthogonalityClosed α`. -/
instance instSetLike : SetLike (OrthogonalityClosed α) α where
  coe A := A.carrier
  coe_injective A B h := by
    cases A
    cases B
    congr

/-- Extensionality for `OrthogonalityClosed α`. -/
@[ext]
theorem ext {A B : OrthogonalityClosed α} (h : (A : Set α) = B) : A = B :=
  SetLike.coe_injective h

/-- Membership characterization for `OrthogonalityClosed α`. -/
lemma mem_coe {A : OrthogonalityClosed α} {x : α} : x ∈ (A : Set α) ↔ x ∈ A :=
  Iff.rfl

/-- Carrier of `OrthogonalityClosed α` equals its coercion to `Set α`. -/
@[simp]
lemma carrier_eq_coe (A : OrthogonalityClosed α) : A.carrier = (A : Set α) := by
  rfl

/-- Every `A : OrthogonalityClosed α` satisfies `(orthoClosure α).IsClosed (A : Set α)`. -/
theorem isClosed (A : OrthogonalityClosed α) : (orthoClosure α).IsClosed (A : Set α) :=
  A.isClosed'

/-- Every `A : OrthogonalityClosed α` contains `⊥`. -/
@[simp]
theorem bot_mem (A : OrthogonalityClosed α) : (⊥ : α) ∈ A :=
  bot_mem_of_isClosed A.isClosed

/-- Canonical embedding of `orthoPolar B` as an element of `OrthogonalityClosed α`. -/
def ofOrthoPolar (B : Set α) : OrthogonalityClosed α :=
  ⟨orthoPolar B, isClosed_orthoPolar B⟩

/-- Underlying set of `ofOrthoPolar B`. -/
@[simp, norm_cast]
lemma coe_ofOrthoPolar (B : Set α) : (ofOrthoPolar B : Set α) = orthoPolar B := by
  rfl

/-- Canonical embedding of `elemPolar a` as an element of `OrthogonalityClosed α`. -/
def ofElemPolar (a : α) : OrthogonalityClosed α :=
  ⟨elemPolar a, isClosed_elemPolar a⟩

/-- Underlying set of `ofElemPolar a`. -/
@[simp, norm_cast]
lemma coe_ofElemPolar (a : α) : (ofElemPolar a : Set α) = elemPolar a := by
  rfl

/-- Double-orthogonal closure sends any subset `A : Set α` to `OrthogonalityClosed α`. -/
def closure (A : Set α) : OrthogonalityClosed α :=
  ⟨orthoClosure α A, (orthoClosure α).isClosed_closure A⟩

/-- Underlying set of `closure A`. -/
@[simp, norm_cast]
lemma coe_closure (A : Set α) : (closure A : Set α) = orthoPolar (orthoPolar A) := by
  rfl

/-- Complete lattice structure on `OrthogonalityClosed α` with `sSup S = (⋃ A ∈ S, A)^{\perp\perp}`
and `sInf S = ⋂ A ∈ S, A`. -/
instance instCompleteLattice : CompleteLattice (OrthogonalityClosed α) where
  le A B := (A : Set α) ⊆ B
  lt A B := (A : Set α) ⊂ B
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := ext (Set.Subset.antisymm h₁ h₂)
  bot := ⟨{⊥}, by rw [← orthoPolar_univ]; exact isClosed_orthoPolar _⟩
  bot_le := fun A x hx ↦ by
    change x ∈ ({⊥} : Set α) at hx
    rw [Set.mem_singleton_iff.mp hx]
    exact A.bot_mem
  top := ⟨Set.univ, by rw [← orthoPolar_empty]; exact isClosed_orthoPolar _⟩
  le_top := fun _ _ _ ↦ trivial
  sup A B := closure ((A : Set α) ∪ B)
  le_sup_left := fun A B ↦ by
    rw [coe_closure]
    exact Set.Subset.trans Set.subset_union_left (subset_orthoPolar_orthoPolar _)
  le_sup_right := fun A B ↦ by
    rw [coe_closure]
    exact Set.Subset.trans Set.subset_union_right (subset_orthoPolar_orthoPolar _)
  sup_le := fun A B C hAC hBC ↦ by
    rw [coe_closure, ← isClosed_orthoClosure_iff.mp C.isClosed]
    exact orthoPolar_antitone (orthoPolar_antitone (Set.union_subset hAC hBC))
  inf A B := ⟨(A : Set α) ∩ B, by
    rw [← Set.sInter_pair]
    exact isClosed_sInter (by
      rintro X (rfl | rfl)
      · exact A.isClosed
      · exact B.isClosed)⟩
  inf_le_left := fun _ _ ↦ Set.inter_subset_left
  inf_le_right := fun _ _ ↦ Set.inter_subset_right
  le_inf := fun _ _ _ hCA hCB ↦ Set.subset_inter hCA hCB
  sSup S := closure (⋃ A ∈ S, (A : Set α))
  isLUB_sSup S :=
    ⟨fun A hA ↦ by
      change (A : Set α) ⊆ (closure (⋃ B ∈ S, (B : Set α)) : Set α)
      rw [coe_closure]
      exact (Set.subset_biUnion_of_mem hA).trans (subset_orthoPolar_orthoPolar _),
    fun C hC ↦ by
      change (closure (⋃ A ∈ S, (A : Set α)) : Set α) ⊆ C
      rw [coe_closure, ← isClosed_orthoClosure_iff.mp C.isClosed]
      exact orthoPolar_antitone
        (orthoPolar_antitone (Set.iUnion₂_subset fun _ hA ↦ hC hA))⟩
  sInf S := ⟨⋂ A ∈ S, (A : Set α), by
    have hs : (⋂ A ∈ S, (A : Set α)) = ⋂₀ (((↑) : OrthogonalityClosed α → Set α) '' S) := by
      ext x
      simp
    rw [hs]
    refine isClosed_sInter ?_
    rintro _ ⟨A, _, rfl⟩
    exact A.isClosed⟩
  isGLB_sInf S := ⟨fun _ hA ↦ Set.biInter_subset_of_mem hA,
    fun _ hC ↦ Set.subset_iInter₂ fun _ hA ↦ hC hA⟩

/-- Coercion to `Set α` preserves and reflects `≤`. -/
@[simp, norm_cast]
lemma coe_le_coe {A B : OrthogonalityClosed α} : (A : Set α) ≤ B ↔ A ≤ B := by
  rfl

/-- Coercion to `Set α` preserves and reflects `<`. -/
@[simp, norm_cast]
lemma coe_lt_coe {A B : OrthogonalityClosed α} : (A : Set α) < B ↔ A < B := by
  rfl

/-- Underlying set of `⊥ : OrthogonalityClosed α` is `{⊥}`. -/
@[simp, norm_cast]
lemma coe_bot : ((⊥ : OrthogonalityClosed α) : Set α) = {⊥} := by
  rfl

/-- Underlying set of `⊤ : OrthogonalityClosed α` is `Set.univ`. -/
@[simp, norm_cast]
lemma coe_top : ((⊤ : OrthogonalityClosed α) : Set α) = Set.univ := by
  rfl

/-- Underlying set of `A ⊔ B` in `OrthogonalityClosed α`. -/
@[simp, norm_cast]
lemma coe_sup (A B : OrthogonalityClosed α) :
    ((A ⊔ B : OrthogonalityClosed α) : Set α) = orthoPolar (orthoPolar ((A : Set α) ∪ B)) := by
  rfl

/-- Underlying set of `A ⊓ B` in `OrthogonalityClosed α` is `(A : Set α) ∩ B`. -/
@[simp, norm_cast]
lemma coe_inf (A B : OrthogonalityClosed α) :
    ((A ⊓ B : OrthogonalityClosed α) : Set α) = (A : Set α) ∩ B := by
  rfl

/-- Underlying set of `sSup S` in `OrthogonalityClosed α`. -/
@[simp, norm_cast]
lemma coe_sSup (S : Set (OrthogonalityClosed α)) :
    ((sSup S : OrthogonalityClosed α) : Set α) =
      orthoPolar (orthoPolar (⋃ A ∈ S, (A : Set α))) := by
  rfl

/-- Underlying set of `sInf S` in `OrthogonalityClosed α` is `⋂ A ∈ S, (A : Set α)`. -/
@[simp, norm_cast]
lemma coe_sInf (S : Set (OrthogonalityClosed α)) :
    ((sInf S : OrthogonalityClosed α) : Set α) = ⋂ A ∈ S, (A : Set α) := by
  rfl

/-- Underlying set of `⨆ i, A i` in `OrthogonalityClosed α`. -/
@[simp, norm_cast]
lemma coe_iSup {ι : Sort*} (A : ι → OrthogonalityClosed α) :
    ((⨆ i, A i : OrthogonalityClosed α) : Set α) =
      orthoPolar (orthoPolar (⋃ i, (A i : Set α))) := by
  change ((sSup (Set.range A) : OrthogonalityClosed α) : Set α) = _
  rw [coe_sSup]
  simp only [Set.mem_range, Set.iUnion_exists, Set.iUnion_iUnion_eq']

/-- Underlying set of `⨅ i, A i` in `OrthogonalityClosed α` is `⋂ i, (A i : Set α)`. -/
@[simp, norm_cast]
lemma coe_iInf {ι : Sort*} (A : ι → OrthogonalityClosed α) :
    ((⨅ i, A i : OrthogonalityClosed α) : Set α) = ⋂ i, (A i : Set α) := by
  change ((sInf (Set.range A) : OrthogonalityClosed α) : Set α) = _
  rw [coe_sInf]
  simp only [Set.mem_range, Set.iInter_exists, Set.iInter_iInter_eq']

/-- Orthocomplementation `A ↦ A^\perp` on `OrthogonalityClosed α`. -/
instance instCompl : Compl (OrthogonalityClosed α) where
  compl A := ofOrthoPolar A

/-- Underlying set of `Aᶜ` in `OrthogonalityClosed α` is `orthoPolar (A : Set α)`. -/
@[simp, norm_cast]
lemma coe_compl (A : OrthogonalityClosed α) :
    ((Aᶜ : OrthogonalityClosed α) : Set α) = orthoPolar (A : Set α) := by
  rfl

/-- `OrthogonalityClosed α` is an `Ortholattice`. -/
instance instOrtholattice : Ortholattice (OrthogonalityClosed α) where
  compl_compl A := ext (by rw [coe_compl, coe_compl]; exact isClosed_orthoClosure_iff.mp A.isClosed)
  compl_anti {_ _} h := by
    rw [← coe_le_coe, coe_compl, coe_compl]
    exact orthoPolar_antitone h
  inf_compl_eq_bot A :=
    ext (by
      rw [coe_inf, coe_compl, coe_bot]
      exact inter_orthoPolar_eq_singleton_bot_of_isClosed A.isClosed)
  sup_compl_eq_top A := ext <| by
    rw [coe_sup, coe_compl, coe_top]
    have h : orthoPolar ((A : Set α) ∪ orthoPolar A) = {⊥} := by
      rw [Set.union_eq_iUnion, orthoPolar_iUnion]
      ext z
      simp only [Set.mem_iInter, Bool.forall_bool, Bool.cond_false, Bool.cond_true,
        mem_orthoPolar_iff, Set.mem_singleton_iff]
      constructor
      · intro ⟨hzP, hzA⟩
        have hz' : z ∈ (A : Set α) ∩ orthoPolar A :=
          ⟨(isClosed_orthoClosure_iff.mp A.isClosed) ▸ hzP, hzA⟩
        exact Set.mem_singleton_iff.mp
          (inter_orthoPolar_eq_singleton_bot_of_isClosed A.isClosed ▸ hz')
      · rintro rfl
        exact ⟨fun _ _ ↦ disjoint_bot_left, fun _ _ ↦ disjoint_bot_left⟩
    rw [h, orthoPolar_singleton_bot]

/-- `OrthogonalityClosed α` is a `CompleteOrtholattice`. -/
instance instCompleteOrtholattice : CompleteOrtholattice (OrthogonalityClosed α) where
  __ := instCompleteLattice
  __ := instOrtholattice

end OrthogonalityClosed

end Orthogonality

section Pseudocomplemented

/-- A poset with bottom `⊥` and unary operation `ᶜ` is **pseudocomplemented** if for each
`x : P`, `xᶜ` is the greatest element `y` disjoint from `x`, i.e., `y ≤ xᶜ ↔ Disjoint x y`. -/
class IsPseudocomplemented (P : Type*) [PartialOrder P] [OrderBot P] [Compl P] : Prop where
  /-- Universal property of the pseudocomplement `xᶜ`. -/
  le_compl_iff_disjoint : ∀ x y : P, y ≤ xᶜ ↔ Disjoint x y

section PartialOrder

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P]

/-- Characterization of `IsPseudocomplemented`: `xᶜ` is the greatest element `y` such that
`x ∧ y` exists and equals `⊥`. -/
theorem isPseudocomplemented_iff_isGreatest_isGLB_bot (Q : Type*) [PartialOrder Q] [OrderBot Q]
    [Compl Q] :
    IsPseudocomplemented Q ↔ ∀ x : Q, IsGreatest {y : Q | IsGLB ({x, y} : Set Q) ⊥} xᶜ := by
  constructor
  · intro h x
    refine ⟨disjoint_iff_isGLB_pair_bot.mp ((h.le_compl_iff_disjoint x xᶜ).mp le_rfl),
      fun y hy ↦ (h.le_compl_iff_disjoint x y).mpr (disjoint_iff_isGLB_pair_bot.mpr hy)⟩
  · intro h
    refine ⟨fun x y ↦ ⟨fun hy ↦ ?_, fun hy ↦ (h x).2 (disjoint_iff_isGLB_pair_bot.mp hy)⟩⟩
    exact (disjoint_iff_isGLB_pair_bot.mpr (h x).1).mono_right hy

/-- Galois characterization of pseudocomplementation. -/
@[simp]
theorem le_compl_iff_disjoint {x y : P} : y ≤ xᶜ ↔ Disjoint x y :=
  IsPseudocomplemented.le_compl_iff_disjoint x y

/-- Symmetry of `x ≤ yᶜ`. -/
theorem le_compl_comm {x y : P} : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [le_compl_iff_disjoint, disjoint_comm, ← le_compl_iff_disjoint]

/-- Every element `x` is disjoint from its pseudocomplement `xᶜ`. -/
theorem disjoint_compl_right (x : P) : Disjoint x xᶜ :=
  le_compl_iff_disjoint.mp le_rfl

/-- Every pseudocomplement `xᶜ` is disjoint from `x`. -/
theorem disjoint_compl_left (x : P) : Disjoint xᶜ x :=
  (disjoint_compl_right x).symm

/-- Pseudocomplementation is antitone. -/
theorem compl_antitone : Antitone (Compl.compl : P → P) :=
  fun _ _ hxy ↦ le_compl_iff_disjoint.mpr ((disjoint_compl_right _).mono_left hxy)

/-- Double pseudocomplementation is extensive: `x ≤ xᶜᶜ`. -/
theorem le_compl_compl (x : P) : x ≤ xᶜᶜ :=
  le_compl_iff_disjoint.mpr (disjoint_compl_left x)

/-- Triple pseudocomplement identity: `xᶜᶜᶜ = xᶜ`. -/
@[simp]
theorem compl_compl_compl (x : P) : xᶜᶜᶜ = xᶜ :=
  le_antisymm (compl_antitone (le_compl_compl x)) (le_compl_compl xᶜ)

/-- `⊥ᶜ` is a top element of any pseudocomplemented poset with `⊥`. -/
theorem isTop_compl_bot : IsTop (⊥ᶜ : P) :=
  fun _ ↦ le_compl_iff_disjoint.mpr disjoint_bot_left

/-- Double pseudocomplement of `⊥` is `⊥` (without requiring `[BoundedOrder P]`). -/
@[simp]
theorem compl_compl_bot : (⊥ : P)ᶜᶜ = ⊥ :=
  le_bot_iff.mp ((disjoint_compl_right (⊥ : P)ᶜ) (isTop_compl_bot _) le_rfl)

/-- `⊥ᶜ = ⊤` when `P` is a bounded order. -/
@[simp]
theorem compl_bot {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Compl Q]
    [IsPseudocomplemented Q] : (⊥ : Q)ᶜ = ⊤ :=
  isTop_compl_bot.eq_top

/-- `⊤ᶜ = ⊥` when `P` is a bounded order. -/
@[simp]
theorem compl_top {Q : Type*} [PartialOrder Q] [BoundedOrder Q] [Compl Q]
    [IsPseudocomplemented Q] : (⊤ : Q)ᶜ = ⊥ :=
  disjoint_top.mp (disjoint_compl_left (⊤ : Q))

/-- Singleton polar in a pseudocomplemented poset equals the principal ideal `(xᶜ]`. -/
theorem elemPolar_eq_Iic_compl (x : P) : elemPolar x = Set.Iic xᶜ := by
  ext y
  rw [mem_elemPolar_iff, Set.mem_Iic, disjoint_comm, le_compl_iff_disjoint]

end PartialOrder

section SemilatticeInf

variable {S : Type*} [SemilatticeInf S] [OrderBot S] [Compl S]

/-- In a meet-semilattice with `0`, `y ≤ xᶜ ↔ x ⊓ y = ⊥` characterizes `IsPseudocomplemented`. -/
theorem isPseudocomplemented_iff_le_compl_iff_inf_eq_bot :
    IsPseudocomplemented S ↔ ∀ x y : S, y ≤ xᶜ ↔ x ⊓ y = ⊥ :=
  ⟨fun h x y ↦ (h.le_compl_iff_disjoint x y).trans disjoint_iff,
    fun h ↦ ⟨fun x y ↦ (h x y).trans disjoint_iff.symm⟩⟩

/-- In a pseudocomplemented meet-semilattice, `y ≤ xᶜ ↔ x ⊓ y = ⊥`. -/
theorem le_compl_iff_inf_eq_bot [IsPseudocomplemented S] {x y : S} :
    y ≤ xᶜ ↔ x ⊓ y = ⊥ :=
  le_compl_iff_disjoint.trans disjoint_iff

/-- In a pseudocomplemented meet-semilattice, `x ⊓ xᶜ = ⊥`. -/
@[simp]
theorem inf_compl_eq_bot [IsPseudocomplemented S] (x : S) : x ⊓ xᶜ = ⊥ :=
  disjoint_iff.mp (disjoint_compl_right x)

/-- In a pseudocomplemented meet-semilattice, `xᶜ ⊓ x = ⊥`. -/
@[simp]
theorem compl_inf_eq_bot [IsPseudocomplemented S] (x : S) : xᶜ ⊓ x = ⊥ :=
  disjoint_iff.mp (disjoint_compl_left x)

end SemilatticeInf

/-- Every `HeytingAlgebra` (in particular every `BooleanAlgebra` and `TopologicalSpace.Opens α`)
is pseudocomplemented. -/
instance instIsPseudocomplementedOfHeytingAlgebra {H : Type*} [HeytingAlgebra H] :
    IsPseudocomplemented H where
  le_compl_iff_disjoint _ _ := le_compl_iff_disjoint_right.trans disjoint_comm

variable (P : Type*) in
/-- The skeleton $P^* = \{x^* \mid x \in P\}$ of pseudocomplements in a type with `Compl`. -/
structure Skeleton [Compl P] where
  /-- Underlying element of `P`. -/
  val : P
  /-- Witness that `val` is a pseudocomplement. -/
  exists_compl' : ∃ y : P, yᶜ = val

namespace Skeleton

variable {P : Type*}

/-- Underlying element coercion map `Skeleton P → P`. -/
@[coe]
def coeVal [Compl P] (x : Skeleton P) : P :=
  x.val

/-- Definitional unfolding of `Skeleton.coeVal`. -/
lemma coeVal_def [Compl P] (x : Skeleton P) : coeVal x = x.val := by
  rfl

/-- Coercion from `Skeleton P` to `P`. -/
instance [Compl P] : CoeOut (Skeleton P) P where
  coe := coeVal

/-- Coercion of `⟨x, hx⟩ : Skeleton P` is `x`. -/
@[simp]
lemma coe_mk [Compl P] {x : P} {hx : ∃ y : P, yᶜ = x} :
    ((⟨x, hx⟩ : Skeleton P) : P) = x := by
  rfl

/-- `Skeleton.val` is injective. -/
theorem coe_injective [Compl P] :
    Function.Injective ((↑) : Skeleton P → P) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  change _ = _ at h
  cases h
  rfl

/-- Extensionality for `Skeleton P`. -/
@[ext]
theorem ext [Compl P] {x y : Skeleton P} (h : (x : P) = y) : x = y :=
  coe_injective h

/-- Coercion equality lemma for `Skeleton P`. -/
@[simp, norm_cast]
theorem coe_inj [Compl P] {x y : Skeleton P} : (x : P) = y ↔ x = y :=
  coe_injective.eq_iff

/-- Membership in the range of pseudocomplements is equivalent to `xᶜᶜ = x`. -/
theorem exists_compl_eq_iff_compl_compl_eq [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] {x : P} : (∃ y : P, yᶜ = x) ↔ xᶜᶜ = x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ compl_compl_compl y, fun h ↦ ⟨xᶜ, h⟩⟩

/-- Every element of `Skeleton P` satisfies `xᶜᶜ = x`. -/
@[simp]
theorem coe_compl_compl [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] (x : Skeleton P) : (x : P)ᶜᶜ = x :=
  exists_compl_eq_iff_compl_compl_eq.mp x.exists_compl'

/-- Partial order on `Skeleton P` induced from `P`. -/
instance instPartialOrder [PartialOrder P] [Compl P] :
    PartialOrder (Skeleton P) :=
  PartialOrder.lift ((↑) : Skeleton P → P) coe_injective

/-- Coercion `Skeleton P → P` preserves and reflects `≤`. -/
@[simp, norm_cast]
lemma coe_le_coe [PartialOrder P] [Compl P] {x y : Skeleton P} :
    (x : P) ≤ y ↔ x ≤ y := by
  rfl

/-- Coercion `Skeleton P → P` preserves and reflects `<`. -/
@[simp, norm_cast]
lemma coe_lt_coe [PartialOrder P] [Compl P] {x y : Skeleton P} :
    (x : P) < y ↔ x < y := by
  rfl

/-- Well-foundedness of `>` (ACC) transfers from `P` to `Skeleton P`. -/
instance instWellFoundedGT [PartialOrder P] [Compl P] [WellFoundedGT P] :
    WellFoundedGT (Skeleton P) :=
  Subrelation.wf (fun {_ _} h ↦ coe_lt_coe.mpr h)
    (InvImage.wf ((↑) : Skeleton P → P) wellFounded_gt)

/-- Embed an element `x : P` into `Skeleton P` as `xᶜ`. -/
def ofCompl [Compl P] (x : P) : Skeleton P :=
  ⟨xᶜ, x, rfl⟩

/-- Value of `ofCompl x`. -/
@[simp, norm_cast]
lemma coe_ofCompl [Compl P] (x : P) : (ofCompl x : P) = xᶜ := by
  rfl

/-- `Compl` instance on `Skeleton P` inherited from `P`. -/
instance instCompl [Compl P] : Compl (Skeleton P) where
  compl x := ofCompl (x : P)

/-- Value of `xᶜ` in `Skeleton P`. -/
@[simp, norm_cast]
lemma coe_compl [Compl P] (x : Skeleton P) : ((xᶜ : Skeleton P) : P) = (x : P)ᶜ := by
  rfl

/-- Bounded order instance on `Skeleton P` for any pseudocomplemented poset with `⊥`
(the top element of `Skeleton P` is `⊥ᶜ`). -/
instance instBoundedOrder [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] : BoundedOrder (Skeleton P) where
  bot := ⟨⊥, ⊥ᶜ, compl_compl_bot⟩
  bot_le _ := coe_le_coe.mp (by rw [coe_mk]; exact bot_le)
  top := ⟨⊥ᶜ, ⊥, rfl⟩
  le_top _ := coe_le_coe.mp (by rw [coe_mk]; exact isTop_compl_bot _)

/-- Value of `⊥` in `Skeleton P`. -/
@[simp, norm_cast]
lemma coe_bot [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P] :
    ((⊥ : Skeleton P) : P) = ⊥ := by
  rfl

/-- Value of `⊤` in `Skeleton P` is `⊥ᶜ`. -/
@[simp, norm_cast]
lemma coe_top_eq_compl_bot [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P] :
    ((⊤ : Skeleton P) : P) = ⊥ᶜ := by
  rfl

/-- Value of `⊤` in `Skeleton P` when `P` is a bounded order. -/
lemma coe_top [PartialOrder P] [BoundedOrder P] [Compl P] [IsPseudocomplemented P] :
    ((⊤ : Skeleton P) : P) = ⊤ :=
  coe_top_eq_compl_bot.trans compl_bot

/-- Double complement on `Skeleton P` is the identity. -/
@[simp]
theorem compl_compl [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P]
    (x : Skeleton P) : xᶜᶜ = x :=
  ext (by simp)

/-- Complementation on `Skeleton P` is antitone. -/
theorem compl_antitone [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P] :
    Antitone (Compl.compl : Skeleton P → Skeleton P) :=
  fun _ _ h ↦ coe_le_coe.mp
    (by simpa using Papers.arxiv_2404_13361.compl_antitone (coe_le_coe.mpr h))

end Skeleton

end Pseudocomplemented

end Papers.arxiv_2404_13361
