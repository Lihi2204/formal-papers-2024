module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Improved approximation ratio
   for covering pliable set families", arXiv:2404.00683, https://arxiv.org/abs/2404.00683.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00683.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

/-!
# Hollow chains in laminar witness families

This module formalizes Definition `d:chain` (`main.tex:436-443`) and Section 3 (Lemmas
`l:contra`, `l:long-core`, `l:a`, and `l:main`, `main.tex:499-645`) of Zeev Nutov,
*"Improved approximation ratio for covering pliable set families"* (`arXiv:2404.00683`),
together with the resulting bound of at most `5` on the core-coverage contribution of any
hollow chain.

## Main definitions

* `Papers.arxiv_2404_00683.augmentedFamily`: the augmented laminar family
  $\mathcal{L} \cup \{V\}$.
* `Papers.arxiv_2404_00683.IsLaminarChild`, `Papers.arxiv_2404_00683.laminarChildren`:
  the parent-child relation in a laminar family.
* `Papers.arxiv_2404_00683.OwnsCore`, `Papers.arxiv_2404_00683.IsHollow`,
  `Papers.arxiv_2404_00683.HollowChain`: core ownership, hollow sets, and hollow chains
  (Definition `d:chain`, `main.tex:436-443`).
* `Papers.arxiv_2404_00683.coreCoverCount`: the number of cores covered by a single edge.

## Main results

* `Papers.arxiv_2404_00683.not_mem_of_subset_sdiff_uniqueChild_of_isHollow`:
  Lemma `l:contra` (`main.tex:566-568`).
* `Papers.arxiv_2404_00683.HollowChain.crosses_of_nonempty_inter_sdiff`:
  Lemma `l:long-core` (`main.tex:576-579`).
* `Papers.arxiv_2404_00683.HollowChain.length_eq_of_mem_coreUnion_left` and
  `Papers.arxiv_2404_00683.HollowChain.length_le_add_one_of_mem_coreUnion_right`:
  Lemma `l:a` (`main.tex:605-615`).
* `Papers.arxiv_2404_00683.HollowChain.main_structure`: Lemma `l:main` (`main.tex:499-510`).
* `Papers.arxiv_2404_00683.HollowChain.sum_coreCoverCount_le_five`: every hollow chain
  contributes at most `5` to $\sum_{C \in \mathcal{C}} d_I(C)$.
-/

public section

namespace Papers.arxiv_2404_00683

open Finset

section PureLaminarChild

variable {V : Type*}

/-- `A` is a child of `S` in a set family `M` if `A, S ∈ M`, `A ⊂ S`, and no `T ∈ M` lies
strictly between `A` and `S` (`main.tex:432`). -/
def IsLaminarChild (M : Finset (Finset V)) (S A : Finset V) : Prop :=
  A ∈ M ∧ S ∈ M ∧ A ⊂ S ∧ ∀ T ∈ M, A ⊂ T → T ⊆ S → T = S

/-- Characterization of `IsLaminarChild`. -/
theorem isLaminarChild_iff {M : Finset (Finset V)} {S A : Finset V} :
    IsLaminarChild M S A ↔ A ∈ M ∧ S ∈ M ∧ A ⊂ S ∧ ∀ T ∈ M, A ⊂ T → T ⊆ S → T = S := Iff.rfl

/-- A child belongs to `M`. -/
theorem IsLaminarChild.mem_child {M : Finset (Finset V)} {S A : Finset V}
    (h : IsLaminarChild M S A) : A ∈ M := h.1

/-- The parent belongs to `M`. -/
theorem IsLaminarChild.mem_parent {M : Finset (Finset V)} {S A : Finset V}
    (h : IsLaminarChild M S A) : S ∈ M := h.2.1

/-- A child is strictly contained in its parent. -/
theorem IsLaminarChild.ssubset {M : Finset (Finset V)} {S A : Finset V}
    (h : IsLaminarChild M S A) : A ⊂ S := h.2.2.1

/-- The finite set of children of `S` in a set family `M`. -/
noncomputable def laminarChildren (M : Finset (Finset V)) (S : Finset V) : Finset (Finset V) := by
  classical
  exact M.filter fun A ↦ IsLaminarChild M S A

/-- Membership in `laminarChildren M S`. -/
theorem mem_laminarChildren {M : Finset (Finset V)} {S A : Finset V} :
    A ∈ laminarChildren M S ↔ IsLaminarChild M S A := by
  classical
  simp only [laminarChildren, mem_filter, isLaminarChild_iff]
  tauto

/-- Every strict subset `T ⊂ S` in a finite family `M` is contained in some child `A` of `S`. -/
theorem exists_child_superset {M : Finset (Finset V)} {S T : Finset V}
    (hS : S ∈ M) (hT : T ∈ M) (hsub : T ⊂ S) :
    ∃ A, IsLaminarChild M S A ∧ T ⊆ A := by
  classical
  let P : Finset (Finset V) := M.filter fun U ↦ T ⊆ U ∧ U ⊂ S
  have hPne : P.Nonempty := ⟨T, mem_filter.mpr ⟨hT, Subset.rfl, hsub⟩⟩
  obtain ⟨A, hAP, hAmax⟩ := exists_max_image P Finset.card hPne
  have hAM : A ∈ M := (mem_filter.mp hAP).1
  have hTA : T ⊆ A := (mem_filter.mp hAP).2.1
  have hAS : A ⊂ S := (mem_filter.mp hAP).2.2
  refine ⟨A, ⟨hAM, hS, hAS, fun U hUM hAU hUS ↦ ?_⟩, hTA⟩
  by_contra hUne
  have hUS_ssub : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hUS, hUne⟩
  have hUP : U ∈ P := mem_filter.mpr ⟨hUM, hTA.trans hAU.subset, hUS_ssub⟩
  have hle := hAmax U hUP
  have hlt := card_lt_card hAU
  omega

/-- Definition `d:chain` (`main.tex:437`): `S ∈ M` owns a core `C` if `S` is the
inclusion-minimal member of `M` containing `C` (equivalently, contained in every member of `M`
containing `C`). -/
def OwnsCore (M : Finset (Finset V)) (S C : Finset V) : Prop :=
  S ∈ M ∧ C ⊆ S ∧ ∀ T ∈ M, C ⊆ T → S ⊆ T

/-- Characterization of `OwnsCore`. -/
theorem ownsCore_iff {M : Finset (Finset V)} {S C : Finset V} :
    OwnsCore M S C ↔ S ∈ M ∧ C ⊆ S ∧ ∀ T ∈ M, C ⊆ T → S ⊆ T := Iff.rfl

/-- The owner of a core belongs to `M`. -/
theorem OwnsCore.mem {M : Finset (Finset V)} {S C : Finset V} (h : OwnsCore M S C) : S ∈ M := h.1

/-- The owner of a core contains the core. -/
theorem OwnsCore.subset {M : Finset (Finset V)} {S C : Finset V} (h : OwnsCore M S C) : C ⊆ S :=
  h.2.1

/-- In a laminar family `M`, owning a nonempty set `C` is equivalent to being an
inclusion-minimal member of `M` containing `C`. -/
theorem IsLaminar.ownsCore_iff_minimal {M : Finset (Finset V)} (hM : IsLaminar M)
    {S C : Finset V} (hCne : C.Nonempty) :
    OwnsCore M S C ↔ S ∈ M ∧ C ⊆ S ∧ ∀ T ∈ M, C ⊆ T → T ⊆ S → T = S := by
  constructor
  · rintro ⟨hSM, hCS, hmin⟩
    exact ⟨hSM, hCS, fun T hTM hCT hTS ↦ Subset.antisymm hTS (hmin T hTM hCT)⟩
  · rintro ⟨hSM, hCS, hmin⟩
    refine ⟨hSM, hCS, fun T hTM hCT ↦ ?_⟩
    rcases Finset.nestedOrDisjoint_def.mp (hM.nestedOrDisjoint hSM hTM) with hST | hTS | hdisj
    · exact hST
    · exact (hmin T hTM hCT hTS) ▸ Subset.rfl
    · obtain ⟨v, hv⟩ := hCne
      exact absurd (hCT hv) (disjoint_left.mp hdisj (hCS hv))

end PureLaminarChild

section HollowDef

variable {V : Type*} [DecidableEq V]

/-- Definition `d:chain` (`main.tex:438`): a set `S ∈ M` is hollow (with respect to `F`) if it
owns no core in `cores F`. -/
def IsHollow (F M : Finset (Finset V)) (S : Finset V) : Prop :=
  S ∈ M ∧ ∀ C ∈ cores F, ¬OwnsCore M S C

/-- Characterization of `IsHollow`. -/
theorem isHollow_iff {F M : Finset (Finset V)} {S : Finset V} :
    IsHollow F M S ↔ S ∈ M ∧ ∀ C ∈ cores F, ¬OwnsCore M S C := Iff.rfl

/-- A hollow set owns no core in `cores F`. -/
theorem IsHollow.not_ownsCore {F M : Finset (Finset V)} {S : Finset V} (h : IsHollow F M S)
    {C : Finset V} (hC : C ∈ cores F) : ¬OwnsCore M S C := h.2 C hC

end HollowDef

section LaminarTreeFintype

variable {V : Type*} [Fintype V]

/-- Every nonempty proper set `A ∈ M` in a laminar family `M` containing `Finset.univ`
has a unique parent `S ∈ M` such that `IsLaminarChild M S A`. -/
theorem IsLaminar.existsUnique_parent {M : Finset (Finset V)} (hM : IsLaminar M)
    (huniv : Finset.univ ∈ M) {A : Finset V} (hA : A ∈ M)
    (hAne_empty : A.Nonempty) (hAne : A ≠ Finset.univ) :
    ∃! S, IsLaminarChild M S A := by
  classical
  let P : Finset (Finset V) := M.filter fun S ↦ A ⊂ S
  have hPne : P.Nonempty :=
    ⟨Finset.univ, mem_filter.mpr ⟨huniv, Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ A, hAne⟩⟩⟩
  obtain ⟨S, hSP, hSmin⟩ := exists_min_image P Finset.card hPne
  have hSM : S ∈ M := (mem_filter.mp hSP).1
  have hAS : A ⊂ S := (mem_filter.mp hSP).2
  have hchild : IsLaminarChild M S A := by
    refine ⟨hA, hSM, hAS, fun T hTM hAT hTS ↦ ?_⟩
    have hTP : T ∈ P := mem_filter.mpr ⟨hTM, hAT⟩
    exact eq_of_subset_of_card_le hTS (hSmin T hTP)
  refine ⟨S, hchild, fun S' hchild' ↦ ?_⟩
  rcases Finset.nestedOrDisjoint_def.mp (hM.nestedOrDisjoint hSM hchild'.2.1) with
    hSS' | hS'S | hdisj
  · exact (hchild'.2.2.2 S hSM hAS hSS').symm
  · exact hchild.2.2.2 S' hchild'.2.1 hchild'.2.2.1 hS'S
  · obtain ⟨v, hv⟩ := hAne_empty
    exact absurd (hchild'.2.2.1.subset hv) (disjoint_left.mp hdisj (hAS.subset hv))

/-- In a laminar family `M` containing `Finset.univ`, every nonempty set `C` is owned by a
unique set `S ∈ M`. -/
theorem IsLaminar.existsUnique_owner {M : Finset (Finset V)} (hM : IsLaminar M)
    (huniv : Finset.univ ∈ M) {C : Finset V} (hCne : C.Nonempty) :
    ∃! S, OwnsCore M S C := by
  classical
  let P : Finset (Finset V) := M.filter fun T ↦ C ⊆ T
  have hPne : P.Nonempty := ⟨Finset.univ, mem_filter.mpr ⟨huniv, subset_univ C⟩⟩
  obtain ⟨S, hSP, hSmin⟩ := exists_min_image P Finset.card hPne
  have hSM : S ∈ M := (mem_filter.mp hSP).1
  have hCS : C ⊆ S := (mem_filter.mp hSP).2
  have howns : OwnsCore M S C := by
    rw [hM.ownsCore_iff_minimal hCne]
    refine ⟨hSM, hCS, fun T hTM hCT hTS ↦ ?_⟩
    exact eq_of_subset_of_card_le hTS (hSmin T (mem_filter.mpr ⟨hTM, hCT⟩))
  refine ⟨S, howns, fun S' howns' ↦ Subset.antisymm (howns'.2.2 S hSM hCS) (howns.2.2 S' howns'.1
    howns'.2.1)⟩

end LaminarTreeFintype

section LaminarTreeBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Augment a laminar family `L` with the full vertex set `Finset.univ` (`main.tex:430`). -/
def augmentedFamily (L : Finset (Finset V)) : Finset (Finset V) :=
  insert Finset.univ L

/-- Membership in `augmentedFamily L`. -/
theorem mem_augmentedFamily {L : Finset (Finset V)} {S : Finset V} :
    S ∈ augmentedFamily L ↔ S = Finset.univ ∨ S ∈ L := by
  simp [augmentedFamily]

/-- `Finset.univ` belongs to `augmentedFamily L`. -/
theorem univ_mem_augmentedFamily (L : Finset (Finset V)) :
    Finset.univ ∈ augmentedFamily L :=
  mem_insert_self _ _

/-- `L` is a subset of `augmentedFamily L`. -/
theorem subset_augmentedFamily (L : Finset (Finset V)) :
    L ⊆ augmentedFamily L :=
  subset_insert _ _

/-- Augmenting a laminar family with `Finset.univ` preserves laminarity. -/
theorem IsLaminar.augmented {L : Finset (Finset V)} (hL : IsLaminar L) :
    IsLaminar (augmentedFamily L) := by
  rw [isLaminar_iff]
  intro A hA B hB
  rw [mem_augmentedFamily] at hA hB
  rcases hA with rfl | hA <;> rcases hB with rfl | hB
  · exact Finset.NestedOrDisjoint.of_subset Subset.rfl
  · exact Finset.NestedOrDisjoint.of_superset (subset_univ B)
  · exact Finset.NestedOrDisjoint.of_subset (subset_univ A)
  · exact hL.nestedOrDisjoint hA hB

/-- Every hollow set `S ∈ L ⊆ F` in a laminar family `M = augmentedFamily L` (with `∅ ∉ F`)
has at least one child in `M` (equivalently, no leaf of `L` is hollow). -/
theorem exists_child_of_isHollow_mem {F L : Finset (Finset V)} (hLsub : L ⊆ F)
    (hlam : IsLaminar L) (hempty : (∅ : Finset V) ∉ F) {S : Finset V}
    (hSL : S ∈ L) (hhol : IsHollow F (augmentedFamily L) S) :
    ∃ A, IsLaminarChild (augmentedFamily L) S A := by
  have hSF : S ∈ F := hLsub hSL
  obtain ⟨C, hC, hCS⟩ := exists_core_subset hSF
  have hCne : C.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ cores_subset F hC)
  obtain ⟨SC, hSCowns, -⟩ :=
    hlam.augmented.existsUnique_owner (univ_mem_augmentedFamily L) hCne
  have hSCsub : SC ⊆ S := hSCowns.2.2 S (subset_augmentedFamily L hSL) hCS
  have hSCne : SC ≠ S := fun h ↦ hhol.2 C hC (h ▸ hSCowns)
  have hSCssub : SC ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hSCsub, hSCne⟩
  obtain ⟨A, hAchild, -⟩ := exists_child_superset (subset_augmentedFamily L hSL) hSCowns.1 hSCssub
  exact ⟨A, hAchild⟩

/-- Lemma `l:contra` (`main.tex:566-568`): if `A` is the unique child of a hollow set `S` in
`augmentedFamily L`, then `S \ A` contains no set in `F`. -/
theorem not_mem_of_subset_sdiff_uniqueChild_of_isHollow {F L : Finset (Finset V)}
    (hlam : IsLaminar L) (hempty : (∅ : Finset V) ∉ F)
    {S A : Finset V} (hhol : IsHollow F (augmentedFamily L) S)
    (huniq : ∀ T, IsLaminarChild (augmentedFamily L) S T ↔ T = A)
    {B : Finset V} (hBsub : B ⊆ S \ A) : B ∉ F := by
  intro hBF
  obtain ⟨C, hC, hCB⟩ := exists_core_subset hBF
  have hCsub_sdiff : C ⊆ S \ A := hCB.trans hBsub
  have hCsub_S : C ⊆ S := hCsub_sdiff.trans sdiff_subset
  have hCne : C.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ cores_subset F hC)
  obtain ⟨SC, hSCowns, -⟩ :=
    hlam.augmented.existsUnique_owner (univ_mem_augmentedFamily L) hCne
  have hSCsub : SC ⊆ S := hSCowns.2.2 S hhol.1 hCsub_S
  have hSCne : SC ≠ S := fun h ↦ hhol.2 C hC (h ▸ hSCowns)
  have hSCssub : SC ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hSCsub, hSCne⟩
  obtain ⟨A', hA'child, hSCA'⟩ := exists_child_superset hhol.1 hSCowns.1 hSCssub
  have hA'eq : A' = A := (huniq A').mp hA'child
  have hCsub_A : C ⊆ A := hSCowns.2.1.trans (hA'eq ▸ hSCA')
  obtain ⟨v, hv⟩ := hCne
  exact (mem_sdiff.mp (hCsub_sdiff hv)).2 (hCsub_A hv)

/-- Definition `d:chain` (`main.tex:439-443`): a hollow chain `(S_0, S_1, ..., S_ℓ)` of length
`ℓ` in a laminar family `L` with respect to `F`. -/
structure HollowChain (F L : Finset (Finset V)) where
  /-- Length `ℓ` of the chain. -/
  len : ℕ
  /-- The sequence of sets `S_0, S_1, ..., S_ℓ`. -/
  sets : Fin (len + 1) → Finset V
  /-- Every set in the chain belongs to `L`. -/
  mem_L : ∀ i, sets i ∈ L
  /-- The top set `S_ℓ` is not `V`. -/
  ne_univ : sets (Fin.last len) ≠ Finset.univ
  /-- Each set `S_1, ..., S_ℓ` is hollow in `augmentedFamily L`. -/
  isHollow_succ : ∀ i : Fin len, IsHollow F (augmentedFamily L) (sets i.succ)
  /-- Each `S_{i-1}` is the unique child of `S_i` in `augmentedFamily L`. -/
  unique_child : ∀ i : Fin len, ∀ A,
    IsLaminarChild (augmentedFamily L) (sets i.succ) A ↔ A = sets i.castSucc

namespace HollowChain

/-- Consecutive sets in a hollow chain are strictly nested. -/
theorem ssubset_succ {F L : Finset (Finset V)} (hc : HollowChain F L) (i : Fin hc.len) :
    hc.sets i.castSucc ⊂ hc.sets i.succ :=
  ((hc.unique_child i (hc.sets i.castSucc)).mpr rfl).2.2.1

/-- Strictly increasing indices in a hollow chain yield strictly nested sets. -/
theorem ssubset_of_lt {F L : Finset (Finset V)} (hc : HollowChain F L)
    {i j : Fin (hc.len + 1)} (h : i < j) : hc.sets i ⊂ hc.sets j := by
  induction hj : j.val generalizing j with
  | zero =>
    have : i.val < j.val := h
    omega
  | succ k ih =>
    have hk : k < hc.len := by omega
    let kFin : Fin hc.len := ⟨k, hk⟩
    have hj_eq : j = kFin.succ := Fin.ext hj
    rw [hj_eq]
    by_cases hik : i.val = k
    · have hi_eq : i = kFin.castSucc := Fin.ext hik
      rw [hi_eq]
      exact hc.ssubset_succ kFin
    · have hilt : i < kFin.castSucc := by
        change i.val < k
        have : i.val < j.val := h
        omega
      exact (ih hilt rfl).trans (hc.ssubset_succ kFin)

/-- Monotonicity of sets along a hollow chain. -/
theorem subset_of_le {F L : Finset (Finset V)} (hc : HollowChain F L)
    {i j : Fin (hc.len + 1)} (h : i ≤ j) : hc.sets i ⊆ hc.sets j := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Subset.rfl
  · exact (hc.ssubset_of_lt hlt).subset

/-- Distinct indices in a hollow chain correspond to distinct sets. -/
theorem sets_injective {F L : Finset (Finset V)} (hc : HollowChain F L) :
    Function.Injective hc.sets := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd hij (hc.ssubset_of_lt hlt).ne
  · exact heq
  · exact absurd hij.symm (hc.ssubset_of_lt hgt).ne

/-- Every descendant `T ∈ augmentedFamily L` of `S_k` either lies in `{S_1, ..., S_k}` or is
contained in `S_0`. -/
theorem subset_base_or_eq_succ {F L : Finset (Finset V)} (hc : HollowChain F L)
    {k : Fin (hc.len + 1)} {T : Finset V} (hTM : T ∈ augmentedFamily L)
    (hTsub : T ⊆ hc.sets k) :
    T ⊆ hc.sets 0 ∨ ∃ j : Fin hc.len, T = hc.sets j.succ := by
  induction hk : k.val generalizing k with
  | zero =>
    have hk0 : k = 0 := Fin.ext hk
    exact Or.inl (hk0 ▸ hTsub)
  | succ m ih =>
    have hm : m < hc.len := by omega
    let mFin : Fin hc.len := ⟨m, hm⟩
    have hk_eq : k = mFin.succ := Fin.ext hk
    rw [hk_eq] at hTsub
    by_cases hTeq : T = hc.sets mFin.succ
    · exact Or.inr ⟨mFin, hTeq⟩
    · have hTssub : T ⊂ hc.sets mFin.succ := Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, hTeq⟩
      obtain ⟨A, hAchild, hTA⟩ :=
        exists_child_superset (subset_augmentedFamily L (hc.mem_L mFin.succ)) hTM hTssub
      have hAeq : A = hc.sets mFin.castSucc := (hc.unique_child mFin A).mp hAchild
      exact ih (hAeq ▸ hTA) rfl

/-- Lemma `l:long-core` (`main.tex:576-579`): for a hollow chain `(S_0, ..., S_ℓ)` in a pliable
family `F` (with `L ⊆ F` and `V ∉ F`), if `C ∈ cores F` and `1 ≤ i ≤ ℓ` satisfy
`((C ∩ S_i) \ S_0).Nonempty`, then `C` and `S_i` cross. -/
theorem crosses_of_nonempty_inter_sdiff {F L : Finset (Finset V)} (hc : HollowChain F L)
    (hF : IsPliable F) (hLsub : L ⊆ F) (hlam : IsLaminar L)
    (huniv : (Finset.univ : Finset V) ∉ F)
    {C : Finset V} (hC : C ∈ cores F) (i : Fin hc.len)
    (hne : ((C ∩ hc.sets i.succ) \ hc.sets 0).Nonempty) :
    Finset.Crosses C (hc.sets i.succ) := by
  rw [Finset.crosses_iff]
  obtain ⟨v₀, hv₀⟩ := hne
  rw [mem_sdiff, mem_inter] at hv₀
  have h1 : (C ∩ hc.sets i.succ).Nonempty := ⟨v₀, mem_inter.mpr hv₀.1⟩
  -- Show `C \ S_i` is nonempty: otherwise `C ⊆ S_i`, so its owner lies in `S_0` or `{S_1,...,S_ℓ}`
  have h2 : (C \ hc.sets i.succ).Nonempty := by
    by_contra hnot
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hnot
    have hCne : C.Nonempty := ⟨v₀, hv₀.1.1⟩
    obtain ⟨SC, hSCowns, -⟩ :=
      hlam.augmented.existsUnique_owner (univ_mem_augmentedFamily L) hCne
    have hSCsub : SC ⊆ hc.sets i.succ :=
      hSCowns.2.2 _ (subset_augmentedFamily L (hc.mem_L i.succ)) hnot
    rcases hc.subset_base_or_eq_succ hSCowns.1 hSCsub with hSC0 | ⟨j, hSCj⟩
    · exact hv₀.2 (hSC0 (hSCowns.2.1 hv₀.1.1))
    · exact (hc.isHollow_succ j).2 C hC (hSCj ▸ hSCowns)
  -- Show `S_i \ C` is nonempty: `S_0 ⊆ S_i` and `S_0 ⊄ C` (since `C` is a core and `C ≠ S_0`)
  have h3 : (hc.sets i.succ \ C).Nonempty := by
    have hnot_sub : ¬hc.sets 0 ⊆ C := by
      intro h0C
      have h0F : hc.sets 0 ∈ F := hLsub (hc.mem_L 0)
      have heq : hc.sets 0 = C := (mem_cores.mp hC).2 (hc.sets 0) h0F h0C
      exact hv₀.2 (heq.symm ▸ hv₀.1.1)
    rw [subset_iff] at hnot_sub
    push Not at hnot_sub
    obtain ⟨w, hw0, hwC⟩ := hnot_sub
    have h0le : (0 : Fin (hc.len + 1)) ≤ i.succ := Fin.zero_le _
    exact ⟨w, mem_sdiff.mpr ⟨hc.subset_of_le h0le hw0, hwC⟩⟩
  -- Show `(C ∪ S_i)ᶜ` is nonempty: by Lemma `l:CS`, `S_i ∪ C ∈ F` and `univ ∉ F`
  have h4 : (Cᶜ ∩ (hc.sets i.succ)ᶜ).Nonempty := by
    have hSiF : hc.sets i.succ ∈ F := hLsub (hc.mem_L i.succ)
    rcases hF.core_subset_or_disjoint_or_diff_union hSiF hC with hsub | hdisj | ⟨_, hunion⟩
    · obtain ⟨u, hu⟩ := h2
      exact absurd (hsub (mem_sdiff.mp hu).1) (mem_sdiff.mp hu).2
    · exact absurd hv₀.1.2 (disjoint_left.mp hdisj hv₀.1.1)
    · have hne_univ : hc.sets i.succ ∪ C ≠ Finset.univ := fun h ↦ huniv (h ▸ hunion)
      have hex : ∃ u : V, u ∉ hc.sets i.succ ∪ C := by
        by_contra h
        push Not at h
        exact hne_univ (eq_univ_iff_forall.mpr h)
      obtain ⟨u, hu⟩ := hex
      rw [mem_union] at hu
      push Not at hu
      exact ⟨u, mem_inter.mpr ⟨mem_compl.mpr hu.2, mem_compl.mpr hu.1⟩⟩
  exact ⟨h1, h2, h3, h4⟩

end HollowChain

end LaminarTreeBasics

section HollowChainEndpoints

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Every witness set `S` for `e` has unique endpoints `(a, b)` with `a ∈ S`, `b ∉ S`, and
`ends e = s(a, b)`. -/
theorem IsWitnessSet.existsUnique_endpoints {ends : E → Sym2 V} {I : Finset E} {e : E}
    {S : Finset V} (h : IsWitnessSet ends I e S) :
    ∃! p : V × V, p.1 ∈ S ∧ p.2 ∉ S ∧ ends e = s(p.1, p.2) := by
  obtain ⟨_, a, ha, b, hb, hab⟩ := mem_cutEdges_iff_exists.mp h.mem_cutEdges
  refine ⟨(a, b), ⟨ha, hb, hab⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hb', hab'⟩
  have hsym := Sym2.eq_iff.mp (hab'.symm.trans hab)
  rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd ha' hb

/-- Number of cores in `cores F` covered by an edge `e`. -/
def coreCoverCount (ends : E → Sym2 V) (F : Finset (Finset V)) (e : E) : ℕ :=
  ((cores F).filter fun C ↦ e ∈ Cslib.Multigraph.edgeCut ends C).card

/-- `coreCoverCount` equals the number of cores whose cut contains `e`. -/
theorem coreCoverCount_eq_card (ends : E → Sym2 V) (F : Finset (Finset V)) (e : E) :
    coreCoverCount ends F e =
      ((cores F).filter fun C ↦ e ∈ Cslib.Multigraph.edgeCut ends C).card := by rfl

/-- Double counting: $\sum_{C \in \mathcal{C}} d_I(C) = \sum_{e \in I} \mathrm{coreCoverCount}(e)$.
-/
theorem sum_cutDeg_cores_eq_sum_coreCoverCount (ends : E → Sym2 V) (F : Finset (Finset V))
    (I : Finset E) :
    ∑ C ∈ cores F, cutDeg ends I C = ∑ e ∈ I, coreCoverCount ends F e := by
  have h1 : ∀ C ∈ cores F,
      cutDeg ends I C = ∑ e ∈ I, if e ∈ Cslib.Multigraph.edgeCut ends C then 1 else 0 := by
    intro C _
    rw [cutDeg_eq_card, cutEdges_eq_inter, ← sum_filter, Finset.card_eq_sum_ones]
    congr 1
  have h2 : ∀ e ∈ I,
      coreCoverCount ends F e =
        ∑ C ∈ cores F, if e ∈ Cslib.Multigraph.edgeCut ends C then 1 else 0 := by
    intro e _
    rw [coreCoverCount, ← sum_filter, Finset.card_eq_sum_ones]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]

omit [DecidableEq E] in
/-- If an edge `e` with endpoints `s(u, v)` covers some core `C ∈ cores F`, then at least one
endpoint lies in `coreUnion F`, and when `F` is pliable no single core contains both `u` and `v`. -/
theorem endpoints_of_covers_core {ends : E → Sym2 V} {F : Finset (Finset V)} (hF : IsPliable F)
    {e : E} {u v : V} (he : ends e = s(u, v))
    (hcov : ∃ C ∈ cores F, e ∈ Cslib.Multigraph.edgeCut ends C) :
    (u ∈ coreUnion F ∨ v ∈ coreUnion F) ∧ ∀ C ∈ cores F, ¬(u ∈ C ∧ v ∈ C) := by
  obtain ⟨C₀, hC₀, heC₀⟩ := hcov
  rw [mem_edgeCut_of_ends_eq he] at heC₀
  constructor
  · rcases heC₀ with ⟨hu, _⟩ | ⟨hv, _⟩
    · exact Or.inl (mem_coreUnion.mpr ⟨C₀, hC₀, hu⟩)
    · exact Or.inr (mem_coreUnion.mpr ⟨C₀, hC₀, hv⟩)
  · intro C hC ⟨huC, hvC⟩
    have hdisj := hF.pairwiseDisjoint_cores
    rcases heC₀ with ⟨hu₀, hv₀⟩ | ⟨hv₀, hu₀⟩
    · have hne : C ≠ C₀ := fun h ↦ hv₀ (h ▸ hvC)
      exact disjoint_left.mp (hdisj hC hC₀ hne) huC hu₀
    · have hne : C ≠ C₀ := fun h ↦ hu₀ (h ▸ huC)
      exact disjoint_left.mp (hdisj hC hC₀ hne) hvC hv₀

/-- For a pliable family `F`, an edge `e` with endpoints `s(u, v)` covers at most
`1_{u ∈ U} + 1_{v ∈ U}` cores. -/
theorem coreCoverCount_le_indicator_sum {ends : E → Sym2 V} {F : Finset (Finset V)}
    (hF : IsPliable F) {e : E} {u v : V} (he : ends e = s(u, v)) :
    coreCoverCount ends F e ≤
      (if u ∈ coreUnion F then 1 else 0) + (if v ∈ coreUnion F then 1 else 0) := by
  let S : Finset (Finset V) := (cores F).filter fun C ↦ e ∈ Cslib.Multigraph.edgeCut ends C
  let Su : Finset (Finset V) := (cores F).filter fun C ↦ u ∈ C
  let Sv : Finset (Finset V) := (cores F).filter fun C ↦ v ∈ C
  have hsub : S ⊆ Su ∪ Sv := by
    intro C hC
    rw [mem_filter] at hC
    rw [mem_edgeCut_of_ends_eq he] at hC
    rw [mem_union, mem_filter, mem_filter]
    rcases hC.2 with ⟨hu, _⟩ | ⟨hv, _⟩
    · exact Or.inl ⟨hC.1, hu⟩
    · exact Or.inr ⟨hC.1, hv⟩
  have hcard_one : ∀ w : V, ((cores F).filter fun C ↦ w ∈ C).card ≤
      if w ∈ coreUnion F then 1 else 0 := by
    intro w
    by_cases hw : w ∈ coreUnion F
    · simp only [hw, ↓reduceIte, card_le_one]
      intro C₁ h₁ C₂ h₂
      rw [mem_filter] at h₁ h₂
      by_contra hne
      exact disjoint_left.mp (hF.pairwiseDisjoint_cores h₁.1 h₂.1 hne) h₁.2 h₂.2
    · simp only [hw, ↓reduceIte, Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
      intro C hC
      rw [mem_filter] at hC
      exact hw (mem_coreUnion.mpr ⟨C, hC.1, hC.2⟩)
  calc
    coreCoverCount ends F e = S.card := rfl
    _ ≤ (Su ∪ Sv).card := card_le_card hsub
    _ ≤ Su.card + Sv.card := card_union_le Su Sv
    _ ≤ (if u ∈ coreUnion F then 1 else 0) + (if v ∈ coreUnion F then 1 else 0) :=
      Nat.add_le_add (hcard_one u) (hcard_one v)

namespace HollowChain

/-- Witness-edge specification for a hollow chain `(S_0, ..., S_ℓ)` (`main.tex:441-442`):
`e i` is the unique edge in `I` covering `S_i`, with endpoints `a i ∈ S_i` and `b i ∉ S_i`. -/
def HasWitnessEdges (ends : E → Sym2 V) (I : Finset E) {F L : Finset (Finset V)}
    (hc : HollowChain F L) (e : Fin (hc.len + 1) → E)
    (a b : Fin (hc.len + 1) → V) : Prop :=
  ∀ i, IsWitnessSet ends I (e i) (hc.sets i) ∧
    a i ∈ hc.sets i ∧ b i ∉ hc.sets i ∧ ends (e i) = s(a i, b i)

/-- Extract the witness-set property at index `i` from `HasWitnessEdges`. -/
theorem HasWitnessEdges.isWitnessSet {ends : E → Sym2 V} {I : Finset E} {F L : Finset (Finset V)}
    {hc : HollowChain F L} {e : Fin (hc.len + 1) → E} {a b : Fin (hc.len + 1) → V}
    (hw : hc.HasWitnessEdges ends I e a b) (i : Fin (hc.len + 1)) :
    IsWitnessSet ends I (e i) (hc.sets i) := (hw i).1

/-- Every hollow chain in a witness family `L` for `I` has witness edges and endpoints. -/
theorem exists_hasWitnessEdges {ends : E → Sym2 V} {F L : Finset (Finset V)} {I : Finset E}
    (hL : IsWitnessFamily ends F I L) (hc : HollowChain F L) :
    ∃ (e : Fin (hc.len + 1) → E) (a b : Fin (hc.len + 1) → V),
      hc.HasWitnessEdges ends I e a b := by
  classical
  have hex : ∀ i : Fin (hc.len + 1), ∃ (ei : E) (ai bi : V),
      IsWitnessSet ends I ei (hc.sets i) ∧
      ai ∈ hc.sets i ∧ bi ∉ hc.sets i ∧ ends ei = s(ai, bi) := by
    intro i
    obtain ⟨ei, ⟨_, hei⟩, -⟩ := hL.existsUnique_edge (hc.mem_L i)
    obtain ⟨⟨ai, bi⟩, ⟨hai, hbi, hab⟩, -⟩ := hei.existsUnique_endpoints
    exact ⟨ei, ai, bi, hei, hai, hbi, hab⟩
  choose e a b hab using hex
  exact ⟨e, a, b, hab⟩

/-- Distinct indices in a hollow chain have distinct witness edges. -/
theorem witnessEdges_injective {ends : E → Sym2 V} {F L : Finset (Finset V)} {I : Finset E}
    {hc : HollowChain F L} {e : Fin (hc.len + 1) → E} {a b : Fin (hc.len + 1) → V}
    (hL : IsWitnessFamily ends F I L) (hw : hc.HasWitnessEdges ends I e a b) :
    Function.Injective e := by
  intro i j hij
  have hi := (hw i).1
  have hj := (hw j).1
  rw [hij] at hi
  exact hc.sets_injective (hL.eq_of_isWitnessSet (hc.mem_L i) (hc.mem_L j) hi hj)

/-- For `1 ≤ k ≤ ℓ`, the inner endpoint `a_k` lies in `S_k \ S_{k-1}`. -/
theorem endIn_mem_sdiff {ends : E → Sym2 V} {F L : Finset (Finset V)} {I : Finset E}
    {hc : HollowChain F L} {e : Fin (hc.len + 1) → E} {a b : Fin (hc.len + 1) → V}
    (hL : IsWitnessFamily ends F I L) (hw : hc.HasWitnessEdges ends I e a b) (i : Fin hc.len) :
    a i.succ ∈ hc.sets i.succ \ hc.sets i.castSucc := by
  refine mem_sdiff.mpr ⟨(hw i.succ).2.1, fun ha_prev ↦ ?_⟩
  have he_ne : e i.succ ≠ e i.castSucc := fun h ↦ by
    have := hc.witnessEdges_injective hL hw h
    exact (Fin.castSucc_lt_succ (i := i)).ne' this
  have heI : e i.succ ∈ I := (mem_cutEdges.mp (hw i.succ).1.mem_cutEdges).1
  have hb_not_prev : b i.succ ∉ hc.sets i.castSucc := fun hb ↦
    (hw i.succ).2.2.1 ((hc.ssubset_succ i).subset hb)
  have he_cut : e i.succ ∈ Cslib.Multigraph.edgeCut ends (hc.sets i.castSucc) :=
    (mem_edgeCut_of_ends_eq (hw i.succ).2.2.2).mpr (Or.inl ⟨ha_prev, hb_not_prev⟩)
  exact he_ne ((hw i.castSucc).1.eq_of_mem_cutEdges (mem_cutEdges.mpr ⟨heI, he_cut⟩))

/-- For `0 ≤ k < ℓ`, the outer endpoint `b_k` lies in `S_{k+1} \ S_k`. -/
theorem endOut_mem_sdiff {ends : E → Sym2 V} {F L : Finset (Finset V)} {I : Finset E}
    {hc : HollowChain F L} {e : Fin (hc.len + 1) → E} {a b : Fin (hc.len + 1) → V}
    (hL : IsWitnessFamily ends F I L) (hw : hc.HasWitnessEdges ends I e a b) (i : Fin hc.len) :
    b i.castSucc ∈ hc.sets i.succ \ hc.sets i.castSucc := by
  refine mem_sdiff.mpr ⟨?_, (hw i.castSucc).2.2.1⟩
  by_contra hb_not_next
  have he_ne : e i.castSucc ≠ e i.succ := fun h ↦ by
    have := hc.witnessEdges_injective hL hw h
    exact (Fin.castSucc_lt_succ (i := i)).ne this
  have heI : e i.castSucc ∈ I := (mem_cutEdges.mp (hw i.castSucc).1.mem_cutEdges).1
  have ha_next : a i.castSucc ∈ hc.sets i.succ :=
    (hc.ssubset_succ i).subset (hw i.castSucc).2.1
  have he_cut : e i.castSucc ∈ Cslib.Multigraph.edgeCut ends (hc.sets i.succ) :=
    (mem_edgeCut_of_ends_eq (hw i.castSucc).2.2.2).mpr (Or.inl ⟨ha_next, hb_not_next⟩)
  exact he_ne ((hw i.succ).1.eq_of_mem_cutEdges (mem_cutEdges.mpr ⟨heI, he_cut⟩))

/-- Lemma `l:a`(i) (`main.tex:605-609`): if `a_i ∈ U` for some `1 ≤ i ≤ ℓ`, then `ℓ = i`. -/
theorem length_eq_of_mem_coreUnion_left {ends : E → Sym2 V} {F L : Finset (Finset V)}
    {I : Finset E} {hc : HollowChain F L} {e : Fin (hc.len + 1) → E}
    {a b : Fin (hc.len + 1) → V}
    (hF : IsGammaPliable ends F) (hI : IsCover ends F I)
    (hL : IsWitnessFamily ends F I L) (hlam : IsLaminar L)
    (hcov_core : ∀ x ∈ I, ∃ C ∈ cores F, x ∈ Cslib.Multigraph.edgeCut ends C)
    (hw : hc.HasWitnessEdges ends I e a b)
    (i : Fin (hc.len + 1)) (hi1 : 1 ≤ i.val) (hai : a i ∈ coreUnion F) :
    hc.len = i.val := by
  by_contra hne
  have hilt : i.val < hc.len := by omega
  let iPred : Fin hc.len := ⟨i.val - 1, by omega⟩
  have hi_eq : i = iPred.succ := Fin.ext (by dsimp [iPred]; omega)
  let iFin : Fin hc.len := ⟨i.val, hilt⟩
  have hi_cast : i = iFin.castSucc := Fin.ext rfl
  obtain ⟨C, hC, haiC⟩ := mem_coreUnion.mp hai
  -- `a_i ∈ S_i \ S_{i-1} ⊆ S_i \ S_0 ⊆ S_{i+1} \ S_0`
  have hai_sdiff : a i ∈ hc.sets i \ hc.sets iPred.castSucc := by
    rw [hi_eq]
    exact hc.endIn_mem_sdiff hL hw iPred
  have hai_not0 : a i ∉ hc.sets 0 := fun h0 ↦
    (mem_sdiff.mp hai_sdiff).2 (hc.subset_of_le (Fin.zero_le _) h0)
  have hne_i : ((C ∩ hc.sets iPred.succ) \ hc.sets 0).Nonempty :=
    ⟨a i, mem_sdiff.mpr ⟨mem_inter.mpr ⟨haiC, hi_eq ▸ (hw i).2.1⟩, hai_not0⟩⟩
  have hne_i1 : ((C ∩ hc.sets iFin.succ) \ hc.sets 0).Nonempty := by
    have hai_next : a i ∈ hc.sets iFin.succ :=
      (hc.ssubset_succ iFin).subset (hi_cast ▸ (hw i).2.1)
    exact ⟨a i, mem_sdiff.mpr ⟨mem_inter.mpr ⟨haiC, hai_next⟩, hai_not0⟩⟩
  have hcr_i : Finset.Crosses C (hc.sets i) := by
    rw [hi_eq]
    exact hc.crosses_of_nonempty_inter_sdiff hF.isPliable hL.subset hlam
      hI.notMem_univ hC iPred hne_i
  have hcr_i1 : Finset.Crosses C (hc.sets iFin.succ) :=
    hc.crosses_of_nonempty_inter_sdiff hF.isPliable hL.subset hlam hI.notMem_univ
      hC iFin hne_i1
  -- `b_i ∈ S_{i+1} \ S_i` and `b_i ∉ C`
  have hbi_sdiff : b i ∈ hc.sets iFin.succ \ hc.sets i := by
    rw [hi_cast]
    exact hc.endOut_mem_sdiff hL hw iFin
  have heiI : e i ∈ I := (mem_cutEdges.mp (hw i).1.mem_cutEdges).1
  have hbi_notC : b i ∉ C := fun hbiC ↦
    (endpoints_of_covers_core hF.isPliable (hw i).2.2.2 (hcov_core (e i) heiI)).2 C hC
      ⟨haiC, hbiC⟩
  have hbi_rem : b i ∈ hc.sets iFin.succ \ (hc.sets i ∪ C) := by
    rw [mem_sdiff, mem_union]
    exact ⟨(mem_sdiff.mp hbi_sdiff).1, not_or.mpr ⟨(mem_sdiff.mp hbi_sdiff).2, hbi_notC⟩⟩
  have hrem_ne : hc.sets iFin.succ \ (hc.sets i ∪ C) ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨b i, hbi_rem⟩
  have hssub : hc.sets i ⊂ hc.sets iFin.succ := by
    rw [hi_cast]
    exact hc.ssubset_succ iFin
  rcases hF.hasPropertyGamma.apply_self (hL.subset (hc.mem_L i)) (hL.subset (hc.mem_L iFin.succ))
      hssub hC hcr_i hcr_i1 with hemp | hmemF
  · exact hrem_ne hemp
  · have hsub_sdiff : hc.sets iFin.succ \ (hc.sets i ∪ C) ⊆ hc.sets iFin.succ \ hc.sets i := by
      intro x hx
      rw [mem_sdiff, mem_union] at hx
      exact mem_sdiff.mpr ⟨hx.1, (not_or.mp hx.2).1⟩
    have huniq : ∀ T, IsLaminarChild (augmentedFamily L) (hc.sets iFin.succ) T ↔ T = hc.sets i := by
      rw [hi_cast]
      exact hc.unique_child iFin
    exact not_mem_of_subset_sdiff_uniqueChild_of_isHollow hlam hI.notMem_empty
      (hc.isHollow_succ iFin) huniq hsub_sdiff hmemF

/-- Lemma `l:a`(ii) (`main.tex:611-614`): if `b_{i-1} ∈ U` for some `1 ≤ i` (with `i - 1 ≤ ℓ`),
then `ℓ ≤ i + 1`, and whenever `ℓ = i + 1`, the vertices `b_{i-1}, b_i, a_{i+1}` all belong to
the same core in `cores F`. -/
theorem length_le_add_one_of_mem_coreUnion_right {ends : E → Sym2 V} {F L : Finset (Finset V)}
    {I : Finset E} {hc : HollowChain F L} {e : Fin (hc.len + 1) → E}
    {a b : Fin (hc.len + 1) → V}
    (hF : IsGammaPliable ends F) (hI : IsCover ends F I)
    (hL : IsWitnessFamily ends F I L) (hlam : IsLaminar L)
    (hcov_core : ∀ x ∈ I, ∃ C ∈ cores F, x ∈ Cslib.Multigraph.edgeCut ends C)
    (hw : hc.HasWitnessEdges ends I e a b)
    (i : ℕ) (hi1 : 1 ≤ i) (hi_pred : i - 1 ≤ hc.len)
    (hb : b ⟨i - 1, by omega⟩ ∈ coreUnion F) :
    hc.len ≤ i + 1 ∧
      ∀ (h_eq : hc.len = i + 1),
        ∃ C ∈ cores F,
          b ⟨i - 1, by omega⟩ ∈ C ∧
          b ⟨i, by omega⟩ ∈ C ∧
          a ⟨i + 1, by omega⟩ ∈ C := by
  -- First show that if `i + 1 ≤ hc.len`, then `b_{i-1}, b_i, a_{i+1}` lie in a common core `C`,
  -- and consequently `hc.len = i + 1` by part (i).
  have hstep : ∀ (h_le : i + 1 ≤ hc.len),
      hc.len = i + 1 ∧ ∃ C ∈ cores F,
        b ⟨i - 1, by omega⟩ ∈ C ∧ b ⟨i, by omega⟩ ∈ C ∧ a ⟨i + 1, by omega⟩ ∈ C := by
    intro h_le
    let iPred : Fin hc.len := ⟨i - 1, by omega⟩
    let iFin : Fin hc.len := ⟨i, by omega⟩
    have hi_succ : iPred.succ = iFin.castSucc := Fin.ext (by dsimp [iPred, iFin]; omega)
    obtain ⟨C, hC, hbC⟩ := mem_coreUnion.mp hb
    have hb_sdiff : b iPred.castSucc ∈ hc.sets iPred.succ \ hc.sets iPred.castSucc :=
      hc.endOut_mem_sdiff hL hw iPred
    have hb_not0 : b iPred.castSucc ∉ hc.sets 0 := fun h0 ↦
      (mem_sdiff.mp hb_sdiff).2 (hc.subset_of_le (Fin.zero_le _) h0)
    have hne_i : ((C ∩ hc.sets iPred.succ) \ hc.sets 0).Nonempty :=
      ⟨b iPred.castSucc, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hbC, (mem_sdiff.mp hb_sdiff).1⟩, hb_not0⟩⟩
    have hne_i1 : ((C ∩ hc.sets iFin.succ) \ hc.sets 0).Nonempty := by
      have hb_in_i1 : b iPred.castSucc ∈ hc.sets iFin.succ :=
        (hc.ssubset_succ iFin).subset (hi_succ ▸ (mem_sdiff.mp hb_sdiff).1)
      exact ⟨b iPred.castSucc, mem_sdiff.mpr ⟨mem_inter.mpr ⟨hbC, hb_in_i1⟩, hb_not0⟩⟩
    have hcr_i : Finset.Crosses C (hc.sets iFin.castSucc) := by
      rw [← hi_succ]
      exact hc.crosses_of_nonempty_inter_sdiff hF.isPliable hL.subset hlam
        hI.notMem_univ hC iPred hne_i
    have hcr_i1 : Finset.Crosses C (hc.sets iFin.succ) :=
      hc.crosses_of_nonempty_inter_sdiff hF.isPliable hL.subset hlam hI.notMem_univ
        hC iFin hne_i1
    -- Any `x ∈ S_{i+1} \ S_i` must lie in `C`, else `S_{i+1} \ (S_i ∪ C)` is nonempty hence in `F`
    have hmust_mem_C : ∀ x ∈ hc.sets iFin.succ \ hc.sets iFin.castSucc, x ∈ C := by
      intro x hx
      by_contra hxC
      have hx_rem : x ∈ hc.sets iFin.succ \ (hc.sets iFin.castSucc ∪ C) := by
        rw [mem_sdiff, mem_union]
        exact ⟨(mem_sdiff.mp hx).1, not_or.mpr ⟨(mem_sdiff.mp hx).2, hxC⟩⟩
      have hrem_ne : hc.sets iFin.succ \ (hc.sets iFin.castSucc ∪ C) ≠ ∅ :=
        nonempty_iff_ne_empty.mp ⟨x, hx_rem⟩
      rcases hF.hasPropertyGamma.apply_self (hL.subset (hc.mem_L iFin.castSucc))
          (hL.subset (hc.mem_L iFin.succ)) (hc.ssubset_succ iFin) hC hcr_i hcr_i1 with
          hemp | hmemF
      · exact hrem_ne hemp
      · have hsub_sdiff : hc.sets iFin.succ \ (hc.sets iFin.castSucc ∪ C) ⊆
            hc.sets iFin.succ \ hc.sets iFin.castSucc := by
          intro y hy
          rw [mem_sdiff, mem_union] at hy
          exact mem_sdiff.mpr ⟨hy.1, (not_or.mp hy.2).1⟩
        exact not_mem_of_subset_sdiff_uniqueChild_of_isHollow hlam hI.notMem_empty
          (hc.isHollow_succ iFin) (hc.unique_child iFin) hsub_sdiff hmemF
    have hbi_C : b iFin.castSucc ∈ C := hmust_mem_C _ (hc.endOut_mem_sdiff hL hw iFin)
    have ha1_C : a iFin.succ ∈ C := hmust_mem_C _ (hc.endIn_mem_sdiff hL hw iFin)
    have ha1_U : a iFin.succ ∈ coreUnion F := mem_coreUnion.mpr ⟨C, hC, ha1_C⟩
    have hlen_eq : hc.len = (iFin.succ).val :=
      hc.length_eq_of_mem_coreUnion_left hF hI hL hlam hcov_core hw iFin.succ
        (by dsimp [iFin]; omega) ha1_U
    exact ⟨hlen_eq, C, hC, hbC, hbi_C, ha1_C⟩
  constructor
  · by_contra hgt
    have hle : i + 1 ≤ hc.len := by omega
    have heq := (hstep hle).1
    omega
  · intro heq
    exact (hstep (by omega)).2

/-- Lemma `l:main` (`main.tex:499-510`): for any nontrivial hollow chain `(S_0, ..., S_ℓ)`
(`1 ≤ ℓ`) in a laminar witness family `L` for an inclusion-minimal cover `I` of a
$\gamma$-pliable family `F` where every edge in `I` covers some core:
`ℓ ≤ 3`, and properties (a), (b), and (c) hold. -/
theorem main_structure {ends : E → Sym2 V} {F L : Finset (Finset V)} {I : Finset E}
    {hc : HollowChain F L} {e : Fin (hc.len + 1) → E} {a b : Fin (hc.len + 1) → V}
    (hF : IsGammaPliable ends F) (hI : IsCover ends F I)
    (hL : IsWitnessFamily ends F I L) (hlam : IsLaminar L)
    (hcov_core : ∀ x ∈ I, ∃ C ∈ cores F, x ∈ Cslib.Multigraph.edgeCut ends C)
    (hw : hc.HasWitnessEdges ends I e a b) (hℓ : 1 ≤ hc.len) :
    hc.len ≤ 3 ∧
    (a ⟨1, by omega⟩ ∈ coreUnion F → hc.len = 1) ∧
    (b ⟨0, by omega⟩ ∈ coreUnion F →
      hc.len ≤ 2 ∧ ∀ (h2 : hc.len = 2),
        a ⟨1, by omega⟩ ∉ coreUnion F ∧
        ∃ C ∈ cores F, b ⟨0, by omega⟩ ∈ C ∧ b ⟨1, by omega⟩ ∈ C ∧ a ⟨2, by omega⟩ ∈ C) ∧
    (b ⟨1, by omega⟩ ∈ coreUnion F →
      hc.len ≤ 3 ∧ ∀ (h3 : hc.len = 3),
        a ⟨1, by omega⟩ ∉ coreUnion F ∧
        b ⟨0, by omega⟩ ∉ coreUnion F ∧
        a ⟨2, by omega⟩ ∉ coreUnion F ∧
        ∃ C ∈ cores F, b ⟨1, by omega⟩ ∈ C ∧ b ⟨2, by omega⟩ ∈ C ∧ a ⟨3, by omega⟩ ∈ C) := by
  have ha : a ⟨1, by omega⟩ ∈ coreUnion F → hc.len = 1 := fun ha1 ↦
    hc.length_eq_of_mem_coreUnion_left hF hI hL hlam hcov_core hw ⟨1, by omega⟩ le_rfl ha1
  have hb : b ⟨0, by omega⟩ ∈ coreUnion F →
      hc.len ≤ 2 ∧ ∀ (h2 : hc.len = 2),
        a ⟨1, by omega⟩ ∉ coreUnion F ∧
        ∃ C ∈ cores F, b ⟨0, by omega⟩ ∈ C ∧ b ⟨1, by omega⟩ ∈ C ∧ a ⟨2, by omega⟩ ∈ C := by
    intro hb0
    have h := hc.length_le_add_one_of_mem_coreUnion_right hF hI hL hlam hcov_core hw 1 le_rfl
      (by omega) hb0
    refine ⟨h.1, fun h2 ↦ ⟨fun ha1 ↦ by have := ha ha1; omega, h.2 h2⟩⟩
  have hc_part : b ⟨1, by omega⟩ ∈ coreUnion F →
      hc.len ≤ 3 ∧ ∀ (h3 : hc.len = 3),
        a ⟨1, by omega⟩ ∉ coreUnion F ∧
        b ⟨0, by omega⟩ ∉ coreUnion F ∧
        a ⟨2, by omega⟩ ∉ coreUnion F ∧
        ∃ C ∈ cores F, b ⟨1, by omega⟩ ∈ C ∧ b ⟨2, by omega⟩ ∈ C ∧ a ⟨3, by omega⟩ ∈ C := by
    intro hb1
    have h := hc.length_le_add_one_of_mem_coreUnion_right hF hI hL hlam hcov_core hw 2 (by omega)
      (by omega) hb1
    refine ⟨h.1, fun h3 ↦ ⟨fun ha1 ↦ by have := ha ha1; omega,
      fun hb0 ↦ by have := (hb hb0).1; omega,
      fun ha2 ↦ by
        have hlen2 : hc.len = 2 :=
          hc.length_eq_of_mem_coreUnion_left hF hI hL hlam hcov_core hw ⟨2, by omega⟩
            (by dsimp; omega) ha2
        omega,
      h.2 h3⟩⟩
  have hle3 : hc.len ≤ 3 := by
    have he1I : e ⟨1, by omega⟩ ∈ I := (mem_cutEdges.mp (hw ⟨1, by omega⟩).1.mem_cutEdges).1
    rcases (endpoints_of_covers_core hF.isPliable (hw ⟨1, by omega⟩).2.2.2
        (hcov_core (e ⟨1, by omega⟩) he1I)).1 with ha1 | hb1
    · have := ha ha1
      omega
    · exact (hc_part hb1).1
  exact ⟨hle3, ha, hb, hc_part⟩

/-- Corollary of Lemma `l:main` (`main.tex:524-525`): every hollow chain `(S_0, ..., S_ℓ)`
(including `ℓ = 0`) contributes at most `5` to $\sum_{C \in \mathcal{C}} d_I(C)$. -/
theorem sum_coreCoverCount_le_five {ends : E → Sym2 V} {F L : Finset (Finset V)} {I : Finset E}
    {hc : HollowChain F L} {e : Fin (hc.len + 1) → E} {a b : Fin (hc.len + 1) → V}
    (hF : IsGammaPliable ends F) (hI : IsCover ends F I)
    (hL : IsWitnessFamily ends F I L) (hlam : IsLaminar L)
    (hcov_core : ∀ x ∈ I, ∃ C ∈ cores F, x ∈ Cslib.Multigraph.edgeCut ends C)
    (hw : hc.HasWitnessEdges ends I e a b) :
    ∑ i : Fin (hc.len + 1), coreCoverCount ends F (e i) ≤ 5 := by
  have hbound : ∀ i : Fin (hc.len + 1),
      coreCoverCount ends F (e i) ≤
        (if a i ∈ coreUnion F then 1 else 0) + (if b i ∈ coreUnion F then 1 else 0) :=
    fun i ↦ coreCoverCount_le_indicator_sum hF.isPliable (hw i).2.2.2
  have hle2 : ∀ i : Fin (hc.len + 1), coreCoverCount ends F (e i) ≤ 2 := by
    intro i
    have h := hbound i
    split_ifs at h <;> omega
  by_cases h0 : hc.len = 0
  · calc
      ∑ i : Fin (hc.len + 1), coreCoverCount ends F (e i)
          ≤ ∑ _i : Fin (hc.len + 1), 2 := Finset.sum_le_sum fun i _ ↦ hle2 i
      _ = (hc.len + 1) * 2 := by simp
      _ ≤ 5 := by omega
  have hℓ : 1 ≤ hc.len := by omega
  have hmain := hc.main_structure hF hI hL hlam hcov_core hw hℓ
  have hlen_cases : hc.len = 1 ∨ hc.len = 2 ∨ hc.len = 3 := by omega
  rcases hlen_cases with h1 | h2 | h3
  · -- `ℓ = 1`: 2 edges, each contributes ≤ 2, total ≤ 4 ≤ 5
    calc
      ∑ i : Fin (hc.len + 1), coreCoverCount ends F (e i)
          ≤ ∑ _i : Fin (hc.len + 1), 2 := Finset.sum_le_sum fun i _ ↦ hle2 i
      _ = (hc.len + 1) * 2 := by simp
      _ ≤ 5 := by omega
  · -- `ℓ = 2`: `a_1 ∉ U`, so edge `1` contributes ≤ 1, edges `0, 2` contribute ≤ 2, total ≤ 5
    have ha1 : a ⟨1, by omega⟩ ∉ coreUnion F := fun h ↦ by
      have := hmain.2.1 h
      omega
    have h0_le : coreCoverCount ends F (e ⟨0, by omega⟩) ≤ 2 := hle2 ⟨0, by omega⟩
    have h1_le : coreCoverCount ends F (e ⟨1, by omega⟩) ≤ 1 := by
      have h := hbound ⟨1, by omega⟩
      simp only [ha1, ↓reduceIte, zero_add] at h
      split_ifs at h <;> omega
    have h2_le : coreCoverCount ends F (e ⟨2, by omega⟩) ≤ 2 := hle2 ⟨2, by omega⟩
    have hsum_eq :
        ∑ i : Fin (hc.len + 1), coreCoverCount ends F (e i) =
          coreCoverCount ends F (e ⟨0, by omega⟩) +
          coreCoverCount ends F (e ⟨1, by omega⟩) +
          coreCoverCount ends F (e ⟨2, by omega⟩) := by
      let f : Fin 3 → ℕ := fun j ↦ coreCoverCount ends F (e ⟨j.val, by omega⟩)
      have hre : ∑ i : Fin (hc.len + 1), coreCoverCount ends F (e i) = ∑ j : Fin 3, f j := by
        refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ ?_
        dsimp [f, finCongr]
      rw [hre, Fin.sum_univ_three]
      rfl
    omega
  · -- `ℓ = 3`: `b_0, a_1, a_2 ∉ U`, so edges `0, 1, 2` each contribute ≤ 1 and edge `3` ≤ 2
    have ha1 : a ⟨1, by omega⟩ ∉ coreUnion F := fun h ↦ by
      have := hmain.2.1 h
      omega
    have he1I : e ⟨1, by omega⟩ ∈ I := (mem_cutEdges.mp (hw ⟨1, by omega⟩).1.mem_cutEdges).1
    have hb1 : b ⟨1, by omega⟩ ∈ coreUnion F := by
      rcases (endpoints_of_covers_core hF.isPliable (hw ⟨1, by omega⟩).2.2.2
          (hcov_core (e ⟨1, by omega⟩) he1I)).1 with h | h
      · exact absurd h ha1
      · exact h
    obtain ⟨_, hb0, ha2, _⟩ := (hmain.2.2.2 hb1).2 h3
    have h0_le : coreCoverCount ends F (e ⟨0, by omega⟩) ≤ 1 := by
      have h := hbound ⟨0, by omega⟩
      simp only [hb0, ↓reduceIte, add_zero] at h
      split_ifs at h <;> omega
    have h1_le : coreCoverCount ends F (e ⟨1, by omega⟩) ≤ 1 := by
      have h := hbound ⟨1, by omega⟩
      simp only [ha1, ↓reduceIte, zero_add] at h
      split_ifs at h <;> omega
    have h2_le : coreCoverCount ends F (e ⟨2, by omega⟩) ≤ 1 := by
      have h := hbound ⟨2, by omega⟩
      simp only [ha2, ↓reduceIte, zero_add] at h
      split_ifs at h <;> omega
    have h3_le : coreCoverCount ends F (e ⟨3, by omega⟩) ≤ 2 := hle2 ⟨3, by omega⟩
    have hsum_eq :
        ∑ i : Fin (hc.len + 1), coreCoverCount ends F (e i) =
          coreCoverCount ends F (e ⟨0, by omega⟩) +
          coreCoverCount ends F (e ⟨1, by omega⟩) +
          coreCoverCount ends F (e ⟨2, by omega⟩) +
          coreCoverCount ends F (e ⟨3, by omega⟩) := by
      let f : Fin 4 → ℕ := fun j ↦ coreCoverCount ends F (e ⟨j.val, by omega⟩)
      have hre : ∑ i : Fin (hc.len + 1), coreCoverCount ends F (e i) = ∑ j : Fin 4, f j := by
        refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i ↦ ?_
        dsimp [f, finCongr]
      rw [hre, Fin.sum_univ_four]
      rfl
    omega

end HollowChain

end HollowChainEndpoints

end Papers.arxiv_2404_00683
