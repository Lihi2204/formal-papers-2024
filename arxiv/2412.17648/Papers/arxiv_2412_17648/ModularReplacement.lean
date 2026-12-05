module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tithi Dwary and K. V. Krishna,
"Characterization of Word-Representable Graphs using Modular Decomposition",
arXiv:2412.17648v1, https://arxiv.org/abs/2412.17648v1. Original paper copyright (c) 2024
Tithi Dwary and K. V. Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2412_17648/README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products

/-!
# Strong Modules, Maximal Modular Partitions, and Vertex-Module Replacement

This module develops overlapping, strong, and maximal graph modules, Habib--Paul's existence and
uniqueness of maximal modular partitions on finite nontrivial graphs, the vertex-module replacement
operation $G_a[M]$ (`Papers.arxiv_2412_17648.replaceWithModule`), wheel-graph replacement
identities, and stepwise iterative reconstruction of Gallai substitutions `Q.subst H` and
lexicographic products `G.lexProd G'` for the formalization of Dwary and Krishna
(`arXiv:2412.17648v1`).

## Main declarations

* **Overlapping, strong, and maximal modules and maximal modular partitions**:
  `Papers.arxiv_2412_17648.ModulesOverlap`,
  `Papers.arxiv_2412_17648.not_modulesOverlap_iff`,
  `Papers.arxiv_2412_17648.IsStrongModule`,
  `Papers.arxiv_2412_17648.IsMaximalModule`,
  `Papers.arxiv_2412_17648.IsMaximalStrongModule`,
  `Papers.arxiv_2412_17648.IsMaximalStrongModule.eq_of_nonempty_inter`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition`,
  `Papers.arxiv_2412_17648.existsUnique_isMaximalStrongModule_mem`,
  `Papers.arxiv_2412_17648.isMaximalModularPartition_maximalStrongModule`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition.range_eq`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition.nontrivial`,
  `Papers.arxiv_2412_17648.not_isPrimeGraph_implies_nontrivial`.
* **Vertex-module replacement $G_a[M]$**:
  `Papers.arxiv_2412_17648.replaceWithModule`,
  `Papers.arxiv_2412_17648.isModule_replaceWithModule_inr`,
  `Papers.arxiv_2412_17648.Embedding.replaceWithModuleInr`,
  `Papers.arxiv_2412_17648.Embedding.replaceWithModuleCompl`,
  `Papers.arxiv_2412_17648.Embedding.replaceWithModuleBase`,
  `Papers.arxiv_2412_17648.replaceWithModuleUniqueLeftIso`,
  `Papers.arxiv_2412_17648.Embedding.joinUnitReplaceWithModule`,
  `Papers.arxiv_2412_17648.joinUnitNeighborInduceIso`,
  `Papers.arxiv_2412_17648.IsModule.induceInsertComplReplaceIso`,
  `Papers.arxiv_2412_17648.Connected.replaceWithModule_of_nontrivial`,
  `Papers.arxiv_2412_17648.Connected.replaceWithModule`,
  `Papers.arxiv_2412_17648.Connected.of_replaceWithModule`,
  `Papers.arxiv_2412_17648.completeGraphTwoReplaceIsoWheel`.
* **Iterative reconstruction of `Q.subst H` and `G.lexProd G'`**:
  `Papers.arxiv_2412_17648.Iso.lexProdSubst`,
  `Papers.arxiv_2412_17648.PartialFiber`,
  `Papers.arxiv_2412_17648.partialFiberGraph`,
  `Papers.arxiv_2412_17648.partialSubstEmptyIso`,
  `Papers.arxiv_2412_17648.partialSubstUnivIso`,
  `Papers.arxiv_2412_17648.partialSubstInsertIso`,
  `Papers.arxiv_2412_17648.nontrivial_sigma_partialFiber`,
  `Papers.arxiv_2412_17648.Connected.subst_of_nontrivial`,
  `Papers.arxiv_2412_17648.Connected.subst_partialFiberGraph`,
  `Papers.arxiv_2412_17648.IsModularPartition.connected_modularQuotient`.

## Source correspondence

* Section 1 preliminaries (`arXiv:2412.17648v1`, overlapping, strong, and maximal modules and
  unique maximal modular partitions):
  `Papers.arxiv_2412_17648.ModulesOverlap`,
  `Papers.arxiv_2412_17648.IsStrongModule`,
  `Papers.arxiv_2412_17648.IsMaximalModule`,
  `Papers.arxiv_2412_17648.IsMaximalStrongModule`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition`,
  `Papers.arxiv_2412_17648.isMaximalModularPartition_maximalStrongModule`,
  `Papers.arxiv_2412_17648.IsMaximalModularPartition.range_eq`.
* Remark 1 and Remark 3 (`arXiv:2412.17648v1`, reconstructing modular substitutions and
  lexicographic products via vertex-module replacements):
  `Papers.arxiv_2412_17648.Iso.lexProdSubst`,
  `Papers.arxiv_2412_17648.partialSubstEmptyIso`,
  `Papers.arxiv_2412_17648.partialSubstUnivIso`,
  `Papers.arxiv_2412_17648.partialSubstInsertIso`.
* Section 2 and Figure 1 (`arXiv:2412.17648v1`, definition of $G_a[M]$, induced-neighborhood
  bridge in Theorem 4 and Lemma 1, and $K_2$ replacement yielding $W_n$):
  `Papers.arxiv_2412_17648.replaceWithModule`,
  `Papers.arxiv_2412_17648.Embedding.joinUnitReplaceWithModule`,
  `Papers.arxiv_2412_17648.joinUnitNeighborInduceIso`,
  `Papers.arxiv_2412_17648.IsModule.induceInsertComplReplaceIso`,
  `Papers.arxiv_2412_17648.completeGraphTwoReplaceIsoWheel`.
-/

@[expose] public section

namespace Papers.arxiv_2412_17648

open SimpleGraph

/-! ### 1. Overlapping, strong, and maximal modules and maximal modular partitions -/

section StrongAndMaximalModules

variable {I V : Type*} {G : SimpleGraph V}

/-- Two vertex subsets `M` and `M'` *overlap* if their intersection `M ∩ M'` and both relative
complements `M \ M'` and `M' \ M` are nonempty. -/
def ModulesOverlap (M M' : Set V) : Prop :=
  (M ∩ M').Nonempty ∧ (M \ M').Nonempty ∧ (M' \ M).Nonempty

/-- Definitional unfolding of `ModulesOverlap`. -/
theorem modulesOverlap_def (M M' : Set V) :
    ModulesOverlap M M' = ((M ∩ M').Nonempty ∧ (M \ M').Nonempty ∧ (M' \ M).Nonempty) := rfl

/-- Equivalence unfolding `ModulesOverlap`. -/
@[grind =] theorem modulesOverlap_iff {M M' : Set V} :
    ModulesOverlap M M' ↔ (M ∩ M').Nonempty ∧ (M \ M').Nonempty ∧ (M' \ M).Nonempty := Iff.rfl

/-- Symmetry of `ModulesOverlap`. -/
theorem ModulesOverlap.symm {M M' : Set V} (h : ModulesOverlap M M') : ModulesOverlap M' M :=
  ⟨Set.inter_comm M M' ▸ h.1, h.2.2, h.2.1⟩

/-- Commutativity of `ModulesOverlap`. -/
theorem modulesOverlap_comm {M M' : Set V} : ModulesOverlap M M' ↔ ModulesOverlap M' M :=
  ⟨ModulesOverlap.symm, ModulesOverlap.symm⟩

/-- No set overlaps with itself. -/
@[simp] theorem not_modulesOverlap_self (M : Set V) : ¬ ModulesOverlap M M :=
  fun ⟨_, ⟨_, h⟩, _⟩ ↦ h.2 h.1

/-- Two sets fail to overlap if and only if they are disjoint or one is contained in the other. -/
theorem not_modulesOverlap_iff {M M' : Set V} :
    ¬ ModulesOverlap M M' ↔ Disjoint M M' ∨ M ⊆ M' ∨ M' ⊆ M := by
  rw [modulesOverlap_iff, not_and_or, not_and_or, Set.not_nonempty_iff_eq_empty,
    Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty,
    ← Set.disjoint_iff_inter_eq_empty, Set.sdiff_eq_empty, Set.sdiff_eq_empty]

/-- A subset `M : Set V` is a *strong module* of `G` if `M` is a module of `G` that does not
overlap with any module of `G`. -/
def IsStrongModule (G : SimpleGraph V) (M : Set V) : Prop :=
  G.IsModule M ∧ ∀ M' : Set V, G.IsModule M' → ¬ ModulesOverlap M M'

/-- Definitional unfolding of `IsStrongModule`. -/
theorem isStrongModule_def (G : SimpleGraph V) (M : Set V) :
    IsStrongModule G M = (G.IsModule M ∧ ∀ M' : Set V, G.IsModule M' → ¬ ModulesOverlap M M') :=
  rfl

/-- Equivalence unfolding `IsStrongModule`. -/
@[grind =] theorem isStrongModule_iff {M : Set V} :
    IsStrongModule G M ↔ G.IsModule M ∧ ∀ M' : Set V, G.IsModule M' → ¬ ModulesOverlap M M' :=
  Iff.rfl

/-- Every strong module of `G` is a module of `G`. -/
theorem IsStrongModule.isModule {M : Set V} (hM : IsStrongModule G M) : G.IsModule M := hM.1

/-- A strong module `M` does not overlap with any module `M'` of `G`. -/
theorem IsStrongModule.not_modulesOverlap {M M' : Set V} (hM : IsStrongModule G M)
    (hM' : G.IsModule M') : ¬ ModulesOverlap M M' :=
  hM.2 M' hM'

/-- For a strong module `M` and any module `M'` of `G`, either `M` and `M'` are disjoint, `M ⊆ M'`,
or `M' ⊆ M`. -/
theorem IsStrongModule.disjoint_or_subset_or_superset {M M' : Set V} (hM : IsStrongModule G M)
    (hM' : G.IsModule M') : Disjoint M M' ∨ M ⊆ M' ∨ M' ⊆ M :=
  not_modulesOverlap_iff.mp (hM.not_modulesOverlap hM')

/-- Every singleton `{v}` is a strong module of `G`. -/
@[simp] theorem isStrongModule_singleton (G : SimpleGraph V) (v : V) : IsStrongModule G {v} :=
  ⟨isModule_singleton G v, fun _ _ ⟨⟨_, hx, hxM'⟩, ⟨_, hy, hyM'⟩, _⟩ ↦
    hyM' ((Set.mem_singleton_iff.mp hy).trans (Set.mem_singleton_iff.mp hx).symm ▸ hxM')⟩

/-- The full vertex set `Set.univ` is a strong module of `G`. -/
@[simp] theorem isStrongModule_univ (G : SimpleGraph V) : IsStrongModule G Set.univ :=
  ⟨isModule_univ G, fun _ _ ⟨_, _, _, _, h⟩ ↦ h (Set.mem_univ _)⟩

/-- The empty set `∅` is a strong module of `G`. -/
@[simp] theorem isStrongModule_empty (G : SimpleGraph V) : IsStrongModule G ∅ :=
  ⟨isModule_empty G, fun _ _ ⟨⟨_, h, _⟩, _, _⟩ ↦ h⟩

/-- Strong modules of `Gᶜ` coincide with strong modules of `G`. -/
@[simp] theorem isStrongModule_compl {M : Set V} :
    IsStrongModule Gᶜ M ↔ IsStrongModule G M := by
  simp only [isStrongModule_iff, isModule_compl]

/-- A subset `M : Set V` is a *maximal module* of `G` if `M` is a proper module (`M ≠ Set.univ`)
that is not strictly contained in any proper module of `G`. -/
def IsMaximalModule (G : SimpleGraph V) (M : Set V) : Prop :=
  G.IsModule M ∧ M ≠ Set.univ ∧ ∀ M' : Set V, G.IsModule M' → M' ≠ Set.univ → ¬ (M ⊂ M')

/-- Definitional unfolding of `IsMaximalModule`. -/
theorem isMaximalModule_def (G : SimpleGraph V) (M : Set V) :
    IsMaximalModule G M =
      (G.IsModule M ∧ M ≠ Set.univ ∧
        ∀ M' : Set V, G.IsModule M' → M' ≠ Set.univ → ¬ (M ⊂ M')) := rfl

/-- Equivalence unfolding `IsMaximalModule`. -/
@[grind =] theorem isMaximalModule_iff {M : Set V} :
    IsMaximalModule G M ↔
      G.IsModule M ∧ M ≠ Set.univ ∧
        ∀ M' : Set V, G.IsModule M' → M' ≠ Set.univ → ¬ (M ⊂ M') := Iff.rfl

/-- Every maximal module of `G` is a module of `G`. -/
theorem IsMaximalModule.isModule {M : Set V} (hM : IsMaximalModule G M) : G.IsModule M := hM.1

/-- Every maximal module of `G` is proper (`M ≠ Set.univ`). -/
theorem IsMaximalModule.ne_univ {M : Set V} (hM : IsMaximalModule G M) : M ≠ Set.univ := hM.2.1

/-- A subset `M : Set V` is a *maximal strong module* of `G` if `M` is nonempty, proper
(`M ≠ Set.univ`), strong, and not strictly contained in any proper strong module of `G`. -/
def IsMaximalStrongModule (G : SimpleGraph V) (M : Set V) : Prop :=
  M.Nonempty ∧ M ≠ Set.univ ∧ IsStrongModule G M ∧
    ∀ M' : Set V, IsStrongModule G M' → M' ≠ Set.univ → ¬ (M ⊂ M')

/-- Definitional unfolding of `IsMaximalStrongModule`. -/
theorem isMaximalStrongModule_def (G : SimpleGraph V) (M : Set V) :
    IsMaximalStrongModule G M =
      (M.Nonempty ∧ M ≠ Set.univ ∧ IsStrongModule G M ∧
        ∀ M' : Set V, IsStrongModule G M' → M' ≠ Set.univ → ¬ (M ⊂ M')) := rfl

/-- Equivalence unfolding `IsMaximalStrongModule`. -/
@[grind =] theorem isMaximalStrongModule_iff {M : Set V} :
    IsMaximalStrongModule G M ↔
      M.Nonempty ∧ M ≠ Set.univ ∧ IsStrongModule G M ∧
        ∀ M' : Set V, IsStrongModule G M' → M' ≠ Set.univ → ¬ (M ⊂ M') := Iff.rfl

/-- Every maximal strong module is nonempty. -/
theorem IsMaximalStrongModule.nonempty {M : Set V} (hM : IsMaximalStrongModule G M) :
    M.Nonempty := hM.1

/-- Every maximal strong module is proper (`M ≠ Set.univ`). -/
theorem IsMaximalStrongModule.ne_univ {M : Set V} (hM : IsMaximalStrongModule G M) :
    M ≠ Set.univ := hM.2.1

/-- Every maximal strong module is a strong module. -/
theorem IsMaximalStrongModule.isStrongModule {M : Set V} (hM : IsMaximalStrongModule G M) :
    IsStrongModule G M := hM.2.2.1

/-- Every maximal strong module is a module of `G`. -/
theorem IsMaximalStrongModule.isModule {M : Set V} (hM : IsMaximalStrongModule G M) :
    G.IsModule M := hM.isStrongModule.isModule

/-- Maximality among proper strong modules. -/
theorem IsMaximalStrongModule.not_ssubset {M : Set V} (hM : IsMaximalStrongModule G M)
    (M' : Set V) (hM' : IsStrongModule G M') (hne : M' ≠ Set.univ) : ¬ (M ⊂ M') :=
  hM.2.2.2 M' hM' hne

/-- Any nonempty maximal module that is also strong is a maximal strong module. -/
theorem IsMaximalModule.isMaximalStrongModule {M : Set V} (hM : IsMaximalModule G M)
    (hne : M.Nonempty) (hstr : IsStrongModule G M) : IsMaximalStrongModule G M :=
  ⟨hne, hM.ne_univ, hstr, fun M' hM' hne' ↦ hM.2.2 M' hM'.isModule hne'⟩

/-- Maximal strong modules of `Gᶜ` coincide with maximal strong modules of `G`. -/
@[simp] theorem isMaximalStrongModule_compl {M : Set V} :
    IsMaximalStrongModule Gᶜ M ↔ IsMaximalStrongModule G M := by
  simp only [isMaximalStrongModule_iff, isStrongModule_compl]

/-- Intersecting maximal strong modules of `G` are equal. -/
theorem IsMaximalStrongModule.eq_of_nonempty_inter {M M' : Set V}
    (hM : IsMaximalStrongModule G M) (hM' : IsMaximalStrongModule G M')
    (hinter : (M ∩ M').Nonempty) : M = M' := by
  rcases hM.isStrongModule.disjoint_or_subset_or_superset hM'.isModule with hdisj | hsub | hsup
  · exact (Set.not_disjoint_iff_nonempty_inter.mpr hinter hdisj).elim
  · exact hsub.eq_or_ssubset.resolve_right (hM.not_ssubset M' hM'.isStrongModule hM'.ne_univ)
  · exact (hsup.eq_or_ssubset.resolve_right
      (hM'.not_ssubset M hM.isStrongModule hM.ne_univ)).symm

/-- Distinct maximal strong modules of `G` are disjoint. -/
theorem IsMaximalStrongModule.disjoint_of_ne {M M' : Set V}
    (hM : IsMaximalStrongModule G M) (hM' : IsMaximalStrongModule G M') (hne : M ≠ M') :
    Disjoint M M' := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne_empty
  exact hne (hM.eq_of_nonempty_inter hM' (Set.nonempty_iff_ne_empty.mpr hne_empty))

/-- An indexed family `P : I → Set V` is a *maximal modular partition* of `G` if `P` is a modular
partition of `G` and every part `P i` is a maximal strong module of `G`. -/
def IsMaximalModularPartition (G : SimpleGraph V) (P : I → Set V) : Prop :=
  G.IsModularPartition P ∧ ∀ i : I, IsMaximalStrongModule G (P i)

/-- Definitional unfolding of `IsMaximalModularPartition`. -/
theorem isMaximalModularPartition_def (G : SimpleGraph V) (P : I → Set V) :
    IsMaximalModularPartition G P =
      (G.IsModularPartition P ∧ ∀ i : I, IsMaximalStrongModule G (P i)) := rfl

/-- Equivalence unfolding `IsMaximalModularPartition`. -/
@[grind =] theorem isMaximalModularPartition_iff {P : I → Set V} :
    IsMaximalModularPartition G P ↔
      G.IsModularPartition P ∧ ∀ i : I, IsMaximalStrongModule G (P i) := Iff.rfl

/-- Every maximal modular partition is a modular partition. -/
theorem IsMaximalModularPartition.isModularPartition {P : I → Set V}
    (hP : IsMaximalModularPartition G P) : G.IsModularPartition P := hP.1

/-- Every part of a maximal modular partition is a maximal strong module. -/
theorem IsMaximalModularPartition.isMaximalStrongModule {P : I → Set V}
    (hP : IsMaximalModularPartition G P) (i : I) : IsMaximalStrongModule G (P i) := hP.2 i

/-- Maximal modular partitions of `Gᶜ` coincide with maximal modular partitions of `G`. -/
@[simp] theorem isMaximalModularPartition_compl {P : I → Set V} :
    IsMaximalModularPartition Gᶜ P ↔ IsMaximalModularPartition G P := by
  simp only [isMaximalModularPartition_iff, isModularPartition_compl, isMaximalStrongModule_compl]

/-- In a finite nontrivial graph `G`, every vertex `v : V` belongs to a unique maximal strong
module of `G`. -/
theorem existsUnique_isMaximalStrongModule_mem [Finite V] [Nontrivial V] (G : SimpleGraph V)
    (v : V) : ∃! M : Set V, IsMaximalStrongModule G M ∧ v ∈ M := by
  let S : Set (Set V) := {M : Set V | v ∈ M ∧ M ≠ Set.univ ∧ IsStrongModule G M}
  have hsing_ne : ({v} : Set V) ≠ Set.univ := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact fun huniv ↦ hw (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ w))
  have hS_ne : S.Nonempty := ⟨{v}, rfl, hsing_ne, isStrongModule_singleton G v⟩
  obtain ⟨M, ⟨hvM, hM_ne, hM_str⟩, hmax⟩ := S.toFinite.exists_maximal hS_ne
  have hM_max : IsMaximalStrongModule G M := by
    refine ⟨⟨v, hvM⟩, hM_ne, hM_str, fun M' hM'_str hM'_ne hss ↦ ?_⟩
    have hM'S : M' ∈ S := ⟨hss.1 hvM, hM'_ne, hM'_str⟩
    exact hss.2 (hmax hM'S hss.1)
  exact ⟨M, ⟨hM_max, hvM⟩, fun M' ⟨hM'_max, hvM'⟩ ↦
    hM'_max.eq_of_nonempty_inter hM_max ⟨v, hvM', hvM⟩⟩

/-- Habib--Paul's canonical maximal modular partition: on any finite nontrivial graph `G`, the
subtype `{M : Set V // IsMaximalStrongModule G M}` of maximal strong modules partitions `V`. -/
theorem isMaximalModularPartition_maximalStrongModule [Finite V] [Nontrivial V]
    (G : SimpleGraph V) :
    IsMaximalModularPartition G
      (Subtype.val : {M : Set V // IsMaximalStrongModule G M} → Set V) := by
  refine ⟨⟨fun i ↦ i.2.nonempty,
    fun i j hij ↦ i.2.disjoint_of_ne j.2 (Subtype.coe_ne_coe.mpr hij), ?_,
    fun i ↦ i.2.isModule⟩, fun i ↦ i.2⟩
  refine Set.eq_univ_of_forall fun v ↦ ?_
  obtain ⟨M, ⟨hM, hvM⟩, _⟩ := existsUnique_isMaximalStrongModule_mem G v
  exact Set.mem_iUnion.mpr ⟨⟨M, hM⟩, hvM⟩

/-- Uniqueness of the maximal modular partition: for any maximal modular partition `P` of `G`, the
set of parts `Set.range P` equals `{M : Set V | IsMaximalStrongModule G M}`. -/
theorem IsMaximalModularPartition.range_eq {P : I → Set V} (hP : IsMaximalModularPartition G P) :
    Set.range P = {M : Set V | IsMaximalStrongModule G M} := by
  ext M
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ hP.isMaximalStrongModule i, fun hM ↦ ?_⟩
  obtain ⟨v, hvM⟩ := hM.nonempty
  obtain ⟨i, hvPi, _⟩ := hP.isModularPartition.exists_unique_mem v
  exact ⟨i, (hP.isMaximalStrongModule i).eq_of_nonempty_inter hM ⟨v, hvPi, hvM⟩⟩

/-- On a nonempty vertex type `V`, the index type `I` of any maximal modular partition
`P : I → Set V` is nontrivial (`|I| ≥ 2`). -/
theorem IsMaximalModularPartition.nontrivial [Nonempty V] {P : I → Set V}
    (hP : IsMaximalModularPartition G P) : Nontrivial I := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨i₀, hv₀, _⟩ := hP.isModularPartition.exists_unique_mem v₀
  have hnot_univ : ¬ ∀ v : V, v ∈ P i₀ :=
    fun hall ↦ (hP.isMaximalStrongModule i₀).ne_univ (Set.eq_univ_of_forall hall)
  push Not at hnot_univ
  obtain ⟨v₁, hv₁⟩ := hnot_univ
  obtain ⟨i₁, hv₁', _⟩ := hP.isModularPartition.exists_unique_mem v₁
  exact ⟨⟨i₀, i₁, fun h ↦ hv₁ (h ▸ hv₁')⟩⟩

/-- Every decomposable (non-prime) graph lives on a nontrivial vertex type (`|V| ≥ 2`). -/
theorem not_isPrimeGraph_implies_nontrivial (h : ¬ G.IsPrimeGraph) : Nontrivial V := by
  rw [← not_subsingleton_iff_nontrivial]
  exact fun hsub ↦ h (isPrimeGraph_of_subsingleton G)

end StrongAndMaximalModules

/-! ### 2. Vertex-module replacement `G_a[M]` (`replaceWithModule`) -/

section ReplaceWithModule

variable {V V' : Type*}

/-- *Vertex-module replacement* `replaceWithModule G a M` (denoted $G_a[M]$ in
`arXiv:2412.17648v1`): replaces vertex `a : V` of `G` with the graph `M : SimpleGraph V'` on
`{v : V // v ≠ a} ⊕ V'`, retaining edges of `G` outside `a`, retaining edges of `M`, and joining
`b : V'` to `c ≠ a` whenever `G.Adj c a`. -/
def replaceWithModule (G : SimpleGraph V) (a : V) (M : SimpleGraph V') :
    SimpleGraph ({v : V // v ≠ a} ⊕ V') where
  Adj
    | .inl u, .inl v => G.Adj u.1 v.1
    | .inr b₁, .inr b₂ => M.Adj b₁ b₂
    | .inl c, .inr _ => G.Adj c.1 a
    | .inr _, .inl c => G.Adj a c.1
  symm.symm
    | .inl _, .inl _ | .inl _, .inr _ | .inr _, .inl _ => G.adj_symm
    | .inr _, .inr _ => M.adj_symm
  loopless.irrefl | .inl u => G.loopless.irrefl u.1 | .inr b => M.loopless.irrefl b

/-- Definitional unfolding of adjacency in `replaceWithModule`. -/
theorem replaceWithModule_def (G : SimpleGraph V) (a : V) (M : SimpleGraph V') :
    (replaceWithModule G a M).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u.1 v.1
      | .inr b₁, .inr b₂ => M.Adj b₁ b₂
      | .inl c, .inr _ => G.Adj c.1 a
      | .inr _, .inl c => G.Adj a c.1 := rfl

@[simp, grind =] theorem replaceWithModule_adj_inl_inl {G : SimpleGraph V} {a : V}
    {M : SimpleGraph V'} {u v : {v : V // v ≠ a}} :
    (replaceWithModule G a M).Adj (.inl u) (.inl v) ↔ G.Adj u.1 v.1 := Iff.rfl
@[simp, grind =] theorem replaceWithModule_adj_inr_inr {G : SimpleGraph V} {a : V}
    {M : SimpleGraph V'} {b₁ b₂ : V'} :
    (replaceWithModule G a M).Adj (.inr b₁) (.inr b₂) ↔ M.Adj b₁ b₂ := Iff.rfl
@[simp, grind =] theorem replaceWithModule_adj_inl_inr {G : SimpleGraph V} {a : V}
    {M : SimpleGraph V'} {c : {v : V // v ≠ a}} {b : V'} :
    (replaceWithModule G a M).Adj (.inl c) (.inr b) ↔ G.Adj c.1 a := Iff.rfl
@[simp, grind =] theorem replaceWithModule_adj_inr_inl {G : SimpleGraph V} {a : V}
    {M : SimpleGraph V'} {b : V'} {c : {v : V // v ≠ a}} :
    (replaceWithModule G a M).Adj (.inr b) (.inl c) ↔ G.Adj a c.1 := Iff.rfl

/-- Decidability of adjacency in `replaceWithModule G a M` from decidability of `G.Adj` and
`M.Adj`. -/
instance instDecidableRelReplaceWithModuleAdj (G : SimpleGraph V) (a : V) (M : SimpleGraph V')
    [DecidableRel G.Adj] [DecidableRel M.Adj] :
    DecidableRel (replaceWithModule G a M).Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u.1 v.1
  | .inr b₁, .inr b₂ => ‹DecidableRel M.Adj› b₁ b₂
  | .inl c, .inr _ => ‹DecidableRel G.Adj› c.1 a
  | .inr _, .inl c => ‹DecidableRel G.Adj› a c.1

/-- The inserted vertex set `Set.range Sum.inr` is always a module of `replaceWithModule G a M`. -/
@[simp] theorem isModule_replaceWithModule_inr (G : SimpleGraph V) (a : V) (M : SimpleGraph V') :
    (replaceWithModule G a M).IsModule (Set.range Sum.inr)
  | .inl _, _, _, _, ⟨_, rfl⟩, ⟨_, rfl⟩ => Iff.rfl
  | .inr b, hx, _, _, _, _ => (hx ⟨b, rfl⟩).elim

/-- Canonical induced graph embedding of the module `M` into `replaceWithModule G a M`. -/
def Embedding.replaceWithModuleInr (G : SimpleGraph V) (a : V) (M : SimpleGraph V') :
    M ↪g replaceWithModule G a M where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

@[simp] theorem Embedding.replaceWithModuleInr_apply (G : SimpleGraph V) (a : V)
    (M : SimpleGraph V') (b : V') :
    Embedding.replaceWithModuleInr G a M b = Sum.inr b := rfl

/-- Canonical induced graph embedding of `G.induce {v : V | v ≠ a}` into
`replaceWithModule G a M`. -/
def Embedding.replaceWithModuleCompl (G : SimpleGraph V) (a : V) (M : SimpleGraph V') :
    G.induce {v : V | v ≠ a} ↪g replaceWithModule G a M where
  toFun u := Sum.inl ⟨u.1, u.2⟩
  inj' _ _ h := Subtype.ext (congrArg Subtype.val (Sum.inl.inj h))
  map_rel_iff' := Iff.rfl

@[simp] theorem Embedding.replaceWithModuleCompl_apply (G : SimpleGraph V) (a : V)
    (M : SimpleGraph V') (u : {v : V | v ≠ a}) :
    Embedding.replaceWithModuleCompl G a M u = Sum.inl ⟨u.1, u.2⟩ := rfl

/-- Selecting any vertex `b₀ : V'` of `M` embeds the base graph `G` as an induced subgraph into
`replaceWithModule G a M` by mapping `a ↦ .inr b₀` and `v ≠ a ↦ .inl ⟨v, hv⟩`. -/
noncomputable def Embedding.replaceWithModuleBase (G : SimpleGraph V) (a : V) (M : SimpleGraph V')
    (b₀ : V') : G ↪g replaceWithModule G a M where
  toFun v := @dite _ (v = a) (Classical.propDecidable (v = a))
    (fun _ ↦ Sum.inr b₀) (fun hv ↦ Sum.inl ⟨v, hv⟩)
  inj' u v h := by
    by_cases hu : u = a <;> by_cases hv : v = a
    · exact hu.trans hv.symm
    · subst hu
      simp only [↓reduceDIte, hv] at h
      exact (Sum.inl_ne_inr h.symm).elim
    · subst hv
      simp only [↓reduceDIte, hu] at h
      exact (Sum.inl_ne_inr h).elim
    · simp only [↓reduceDIte, hu, hv] at h
      exact congrArg Subtype.val (Sum.inl.inj h)
  map_rel_iff' {u v} := by
    change (replaceWithModule G a M).Adj
        (@dite _ (u = a) (Classical.propDecidable _)
          (fun _ ↦ Sum.inr b₀) (fun hu ↦ Sum.inl ⟨u, hu⟩))
        (@dite _ (v = a) (Classical.propDecidable _)
          (fun _ ↦ Sum.inr b₀) (fun hv ↦ Sum.inl ⟨v, hv⟩))
        ↔ G.Adj u v
    by_cases hu : u = a <;> by_cases hv : v = a
    · subst hu; subst hv; simp
    · subst hu; simp [hv]
    · subst hv; simp [hu]
    · simp [hu, hv]

@[simp] theorem Embedding.replaceWithModuleBase_apply_self (G : SimpleGraph V) (a : V)
    (M : SimpleGraph V') (b₀ : V') :
    Embedding.replaceWithModuleBase G a M b₀ a = Sum.inr b₀ := by
  change @dite _ (a = a) (Classical.propDecidable _) _ _ = Sum.inr b₀
  simp

theorem Embedding.replaceWithModuleBase_apply_of_ne (G : SimpleGraph V) {a v : V}
    (M : SimpleGraph V') (b₀ : V') (hv : v ≠ a) :
    Embedding.replaceWithModuleBase G a M b₀ v = Sum.inl ⟨v, hv⟩ := by
  change @dite ({v : V // v ≠ a} ⊕ V') (v = a) (Classical.propDecidable _) _ _ = Sum.inl ⟨v, hv⟩
  simp [hv]

/-- When `V` has a unique vertex, replacing `a : V` with `M` yields a graph canonically isomorphic
to `M`. -/
def replaceWithModuleUniqueLeftIso [Unique V] (G : SimpleGraph V) (a : V) (M : SimpleGraph V') :
    replaceWithModule G a M ≃g M where
  toFun
    | .inl u => (u.2 (Subsingleton.elim u.1 a)).elim
    | .inr b => b
  invFun := Sum.inr
  left_inv
    | .inl u => (u.2 (Subsingleton.elim u.1 a)).elim
    | .inr _ => rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with u | b₁
    · exact (u.2 (Subsingleton.elim u.1 a)).elim
    · rcases y with v | b₂
      · exact (v.2 (Subsingleton.elim v.1 a)).elim
      · exact Iff.rfl

@[simp] theorem replaceWithModuleUniqueLeftIso_apply_inr [Unique V] (G : SimpleGraph V) (a : V)
    (M : SimpleGraph V') (b : V') :
    replaceWithModuleUniqueLeftIso G a M (.inr b) = b := rfl

@[simp] theorem replaceWithModuleUniqueLeftIso_symm_apply [Unique V] (G : SimpleGraph V) (a : V)
    (M : SimpleGraph V') (b : V') :
    (replaceWithModuleUniqueLeftIso G a M).symm b = .inr b := rfl

/-- When `b : V` is adjacent to `a` in `G`, the apex join `(⊥ : SimpleGraph Unit).join M` embeds
as an induced subgraph into `replaceWithModule G a M` via `.inl () ↦ .inl ⟨b, hab.ne⟩` and
`.inr x ↦ .inr x`. -/
def Embedding.joinUnitReplaceWithModule {G : SimpleGraph V} {a b : V} (hab : G.Adj b a)
    (M : SimpleGraph V') : (⊥ : SimpleGraph Unit).join M ↪g replaceWithModule G a M where
  toFun
    | .inl () => .inl ⟨b, hab.ne⟩
    | .inr x => .inr x
  inj' x y h := by
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
    · rfl
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inl_ne_inr h.symm).elim
    · exact congrArg Sum.inr (Sum.inr.inj h)
  map_rel_iff' {x y} := by
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
    · dsimp [Function.Embedding.coeFn_mk]; simp
    · dsimp [Function.Embedding.coeFn_mk]; exact iff_of_true hab trivial
    · dsimp [Function.Embedding.coeFn_mk]; exact iff_of_true hab.symm trivial
    · rfl

@[simp] theorem Embedding.joinUnitReplaceWithModule_apply_inl {G : SimpleGraph V} {a b : V}
    (hab : G.Adj b a) (M : SimpleGraph V') :
    Embedding.joinUnitReplaceWithModule hab M (.inl ()) = .inl ⟨b, hab.ne⟩ := rfl

@[simp] theorem Embedding.joinUnitReplaceWithModule_apply_inr {G : SimpleGraph V} {a b : V}
    (hab : G.Adj b a) (M : SimpleGraph V') (x : V') :
    Embedding.joinUnitReplaceWithModule hab M (.inr x) = .inr x := rfl

/-- In the apex join `(⊥ : SimpleGraph Unit).join M`, the subgraph induced on the open neighborhood
of the apex `.inl ()` is canonically isomorphic to `M`. -/
def joinUnitNeighborInduceIso (M : SimpleGraph V') :
    ((⊥ : SimpleGraph Unit).join M).induce
      (((⊥ : SimpleGraph Unit).join M).neighborSet (.inl ())) ≃g M where
  toFun z := match z with
    | ⟨.inl (), hz⟩ => False.elim hz
    | ⟨.inr x, _⟩ => x
  invFun x := ⟨.inr x, trivial⟩
  left_inv
    | ⟨.inl (), hz⟩ => False.elim hz
    | ⟨.inr _, _⟩ => rfl
  right_inv _ := rfl
  map_rel_iff' {z₁ z₂} := by
    rcases z₁ with ⟨⟨⟩ | x, hz₁⟩
    · exact False.elim hz₁
    · rcases z₂ with ⟨⟨⟩ | y, hz₂⟩
      · exact False.elim hz₂
      · exact Iff.rfl

@[simp] theorem joinUnitNeighborInduceIso_apply_inr (M : SimpleGraph V') (x : V')
    (hx : (.inr x : Unit ⊕ V') ∈ ((⊥ : SimpleGraph Unit).join M).neighborSet (.inl ())) :
    joinUnitNeighborInduceIso M ⟨.inr x, hx⟩ = x := rfl

@[simp] theorem joinUnitNeighborInduceIso_symm_apply (M : SimpleGraph V') (x : V') :
    ((joinUnitNeighborInduceIso M).symm x : Unit ⊕ V') = .inr x := rfl

/-- Collapsing a nonempty module `S` of `G` to a representative `u₀ ∈ S` via
`G.induce (insert u₀ Sᶜ)` and then replacing `⟨u₀, _⟩` with `G.induce S` reconstructs `G`
(Lemma 1 in `arXiv:2412.17648v1`). -/
noncomputable def IsModule.induceInsertComplReplaceIso {G : SimpleGraph V} {S : Set V}
    (hS : G.IsModule S) {u₀ : V} (hu₀ : u₀ ∈ S) :
    replaceWithModule (G.induce (insert u₀ Sᶜ))
      ⟨u₀, Set.mem_insert u₀ Sᶜ⟩ (G.induce S) ≃g G :=
  let _ : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
  { toFun | .inl u => u.1.1 | .inr b => b.1
    invFun := fun v ↦
      if hv : v ∈ S then .inr ⟨v, hv⟩
      else .inl ⟨⟨v, Set.mem_insert_of_mem u₀ hv⟩, fun h ↦ by
        have hv_eq : v = u₀ := congrArg Subtype.val h
        exact hv (hv_eq.symm ▸ hu₀)⟩
    left_inv := fun x ↦ by
      rcases x with ⟨⟨v, hv_ins⟩, hne⟩ | ⟨v, hvS⟩
      · have hvS : v ∉ S := hv_ins.resolve_left (fun h ↦ hne (Subtype.ext h))
        simp [hvS]
      · simp [hvS]
    right_inv := fun _ ↦ by dsimp only; split_ifs <;> rfl
    map_rel_iff' := fun {x y} ↦ by
      rcases x with ⟨⟨u, hu_ins⟩, hu_ne⟩ | ⟨u, huS⟩ <;>
        rcases y with ⟨⟨v, hv_ins⟩, hv_ne⟩ | ⟨v, hvS⟩
      · exact Iff.rfl
      · exact hS.adj_iff (hu_ins.resolve_left (fun h ↦ hu_ne (Subtype.ext h))) hvS hu₀
      · exact hS.adj_iff_left (hv_ins.resolve_left (fun h ↦ hv_ne (Subtype.ext h))) huS hu₀
      · exact Iff.rfl }

@[simp] theorem IsModule.induceInsertComplReplaceIso_apply_inl {G : SimpleGraph V} {S : Set V}
    (hS : G.IsModule S) {u₀ : V} (hu₀ : u₀ ∈ S)
    (u : {v : (insert u₀ Sᶜ : Set V) // v ≠ ⟨u₀, Set.mem_insert u₀ Sᶜ⟩}) :
    IsModule.induceInsertComplReplaceIso hS hu₀ (.inl u) = u.1.1 := rfl

@[simp] theorem IsModule.induceInsertComplReplaceIso_apply_inr {G : SimpleGraph V} {S : Set V}
    (hS : G.IsModule S) {u₀ : V} (hu₀ : u₀ ∈ S) (b : S) :
    IsModule.induceInsertComplReplaceIso hS hu₀ (.inr b) = b.1 := rfl

/-- If `G` is connected on a nontrivial vertex type `V` and `V'` is nonempty, then
`replaceWithModule G a M` is connected for every graph `M` on `V'`. -/
protected theorem Connected.replaceWithModule_of_nontrivial [Nontrivial V] [Nonempty V']
    {G : SimpleGraph V} (hG : G.Connected) (a : V) (M : SimpleGraph V') :
    (replaceWithModule G a M).Connected := by
  obtain ⟨b₀⟩ := ‹Nonempty V'›
  have : Nonempty ({v : V // v ≠ a} ⊕ V') := ⟨.inr b₀⟩
  let f := Embedding.replaceWithModuleBase G a M b₀
  have hf_a : f a = .inr b₀ := Embedding.replaceWithModuleBase_apply_self G a M b₀
  have hreach_base : ∀ v : V, (replaceWithModule G a M).Reachable (.inr b₀) (f v) := fun v ↦ by
    obtain ⟨p⟩ := hG.preconnected a v; exact hf_a ▸ ⟨p.map f.toHom⟩
  obtain ⟨v₁, hv₁⟩ := exists_ne a
  obtain ⟨p₁⟩ := hG.preconnected a v₁
  have hex_nbr : ∃ c : {v : V // v ≠ a}, G.Adj a c.1 := by
    cases p₁ with
    | nil => exact (hv₁.symm rfl).elim
    | @cons _ c _ hadj _ => exact ⟨⟨c, (G.ne_of_adj hadj).symm⟩, hadj⟩
  obtain ⟨c, hac⟩ := hex_nbr
  have hreach_all : ∀ x : {v : V // v ≠ a} ⊕ V',
      (replaceWithModule G a M).Reachable (.inr b₀) x := by
    rintro (u | b)
    · simpa only [f, Embedding.replaceWithModuleBase_apply_of_ne G M b₀ u.2] using hreach_base u.1
    · have h1 : (replaceWithModule G a M).Adj (.inr b₀) (.inl c) := hac
      have h2 : (replaceWithModule G a M).Adj (.inl c) (.inr b) := hac.symm
      exact h1.reachable.trans h2.reachable
  exact ⟨fun x y ↦ (hreach_all x).symm.trans (hreach_all y)⟩

/-- If `G` and `M` are connected graphs, then `replaceWithModule G a M` is connected. -/
protected theorem Connected.replaceWithModule {G : SimpleGraph V} {M : SimpleGraph V'}
    (hG : G.Connected) (hM : M.Connected) (a : V) :
    (replaceWithModule G a M).Connected := by
  have : Nonempty V' := hM.nonempty
  rcases subsingleton_or_nontrivial V with hsub | hntriv
  · let _ : Unique V := ⟨⟨a⟩, fun v ↦ Subsingleton.elim v a⟩
    exact (replaceWithModuleUniqueLeftIso G a M).connected_iff.mpr hM
  · exact Connected.replaceWithModule_of_nontrivial hG a M

/-- Conversely, if `replaceWithModule G a M` is connected and `V'` is nonempty, then the base graph
`G` is connected. -/
protected theorem Connected.of_replaceWithModule [Nonempty V'] {G : SimpleGraph V} {a : V}
    {M : SimpleGraph V'} (h : (replaceWithModule G a M).Connected) : G.Connected := by
  obtain ⟨b₀⟩ := ‹Nonempty V'›
  have : Nonempty V := ⟨a⟩
  let proj : {v : V // v ≠ a} ⊕ V' → V | .inl u => u.1 | .inr _ => a
  have hstep : ∀ {x y : {v : V // v ≠ a} ⊕ V'},
      (replaceWithModule G a M).Adj x y → G.Reachable (proj x) (proj y) := by
    rintro (u | _) (v | _) hadj
    · exact Adj.reachable hadj
    · exact Adj.reachable hadj
    · exact Adj.reachable hadj
    · exact Reachable.refl a
  have hwalk : ∀ {x y : {v : V // v ≠ a} ⊕ V'},
      (replaceWithModule G a M).Walk x y → G.Reachable (proj x) (proj y) := by
    intro _ _ p; induction p with
    | nil => exact Reachable.refl _
    | cons hadj _ ih => exact (hstep hadj).trans ih
  let lift : V → {v : V // v ≠ a} ⊕ V' := Embedding.replaceWithModuleBase G a M b₀
  have hproj_lift : ∀ v : V, proj (lift v) = v := fun v ↦ by
    by_cases hv : v = a
    · subst hv; simp [lift, proj]
    · simp [lift, Embedding.replaceWithModuleBase_apply_of_ne G M b₀ hv, proj]
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := h.preconnected (lift u) (lift v)
  simpa only [hproj_lift] using hwalk p

/-- Replacing vertex `0` of the `2`-vertex complete graph `⊤ : SimpleGraph (Fin 2)` with the cycle
`cycleGraph n` produces a graph canonically isomorphic to `wheelGraph n` (Figure 1 in
`arXiv:2412.17648v1`). -/
def completeGraphTwoReplaceIsoWheel (n : ℕ) :
    replaceWithModule (⊤ : SimpleGraph (Fin 2)) 0 (cycleGraph n) ≃g wheelGraph n where
  toFun | .inl _ => none | .inr i => some i
  invFun | none => .inl ⟨1, by decide⟩ | some i => .inr i
  left_inv
    | .inl ⟨v, hv⟩ => by
      fin_cases v
      · exact (hv rfl).elim
      · exact congrArg Sum.inl (Subtype.ext rfl)
    | .inr _ => rfl
  right_inv | none => rfl | some _ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨u, hu⟩ | i <;> rcases y with ⟨v, hv⟩ | j
    · fin_cases u
      · exact (hu rfl).elim
      · fin_cases v
        · exact (hv rfl).elim
        · simp
    · fin_cases u
      · exact (hu rfl).elim
      · simp
    · fin_cases v
      · exact (hv rfl).elim
      · simp
    · exact Iff.rfl

@[simp] theorem completeGraphTwoReplaceIsoWheel_apply_inl (n : ℕ) (u : {v : Fin 2 // v ≠ 0}) :
    completeGraphTwoReplaceIsoWheel n (.inl u) = none := rfl
@[simp] theorem completeGraphTwoReplaceIsoWheel_apply_inr (n : ℕ) (i : Fin n) :
    completeGraphTwoReplaceIsoWheel n (.inr i) = some i := rfl
@[simp] theorem completeGraphTwoReplaceIsoWheel_symm_apply_none (n : ℕ) :
    (completeGraphTwoReplaceIsoWheel n).symm none = .inl ⟨1, by decide⟩ := rfl
@[simp] theorem completeGraphTwoReplaceIsoWheel_symm_apply_some (n : ℕ) (i : Fin n) :
    (completeGraphTwoReplaceIsoWheel n).symm (some i) = .inr i := rfl

end ReplaceWithModule

/-! ### 3. Iterative vertex replacement reconstructing `Q.subst H` and `G.lexProd G'` -/

section IterativeReconstruction

variable {I V V' : Type*} {W : I → Type*}

/-- Canonical isomorphism identifying the lexicographic product `G.lexProd G'` with the constant
fiber substitution `G.subst (fun _ ↦ G')` (Remark 3 in `arXiv:2412.17648v1`). -/
def Iso.lexProdSubst (G : SimpleGraph V) (G' : SimpleGraph V') :
    G.lexProd G' ≃g G.subst (fun _ ↦ G') where
  toEquiv := (Equiv.sigmaEquivProd V V').symm
  map_rel_iff' {x y} := by
    rcases x with ⟨u₁, w₁⟩
    rcases y with ⟨u₂, w₂⟩
    rcases eq_or_ne u₁ u₂ with rfl | hne
    · simp
    · simp [subst_adj_mk_of_ne hne, hne]

@[simp] theorem Iso.lexProdSubst_apply (G : SimpleGraph V) (G' : SimpleGraph V') (p : V × V') :
    Iso.lexProdSubst G G' p = ⟨p.1, p.2⟩ := rfl

@[simp] theorem Iso.lexProdSubst_symm_apply (G : SimpleGraph V) (G' : SimpleGraph V')
    (x : Σ _ : V, V') :
    (Iso.lexProdSubst G G').symm x = (x.1, x.2) := rfl

/-- Vertex fiber at `i : I` for partial substitution over `S : Set I`: a single placeholder point
when `i ∉ S`, and the fiber `W i` when `i ∈ S`. -/
abbrev PartialFiber (W : I → Type*) (S : Set I) (i : I) : Type _ :=
  Subtype (fun _ : Unit ↦ i ∉ S) ⊕ Subtype (fun _ : W i ↦ i ∈ S)

/-- Fiber graph at `i : I` for partial substitution over `S : Set I`: edgeless on the placeholder
when `i ∉ S`, and isomorphic to `H i` when `i ∈ S`. -/
def partialFiberGraph (H : ∀ i, SimpleGraph (W i)) (S : Set I) (i : I) :
    SimpleGraph (PartialFiber W S i) where
  Adj
    | Sum.inr u, Sum.inr v => (H i).Adj u.1 v.1
    | Sum.inl _, _ | _, Sum.inl _ => False
  symm.symm
    | Sum.inr _, Sum.inr _ => (H i).adj_symm
    | Sum.inl _, Sum.inl _ | Sum.inl _, Sum.inr _ | Sum.inr _, Sum.inl _ => id
  loopless.irrefl
    | Sum.inl _ => id
    | Sum.inr u => (H i).loopless.irrefl u.1

/-- Definitional unfolding of adjacency in `partialFiberGraph`. -/
theorem partialFiberGraph_def (H : ∀ i, SimpleGraph (W i)) (S : Set I) (i : I) :
    (partialFiberGraph H S i).Adj = fun x y ↦ match x, y with
      | Sum.inr u, Sum.inr v => (H i).Adj u.1 v.1
      | Sum.inl _, _ | _, Sum.inl _ => False := rfl

@[simp, grind =] theorem partialFiberGraph_adj_inr_inr {H : ∀ i, SimpleGraph (W i)} {S : Set I}
    {i : I} {u v : Subtype (fun _ : W i ↦ i ∈ S)} :
    (partialFiberGraph H S i).Adj (Sum.inr u) (Sum.inr v) ↔ (H i).Adj u.1 v.1 := Iff.rfl

@[simp] theorem partialFiberGraph_adj_inl_left {H : ∀ i, SimpleGraph (W i)} {S : Set I} {i : I}
    (u : Subtype (fun _ : Unit ↦ i ∉ S)) (y : PartialFiber W S i) :
    ¬ (partialFiberGraph H S i).Adj (Sum.inl u) y := id

@[simp] theorem partialFiberGraph_adj_inl_right {H : ∀ i, SimpleGraph (W i)} {S : Set I} {i : I}
    (x : PartialFiber W S i) (v : Subtype (fun _ : Unit ↦ i ∉ S)) :
    ¬ (partialFiberGraph H S i).Adj x (Sum.inl v) := by
  cases x <;> exact id

/-- At `S = ∅`, the partial substitution `Q.subst (partialFiberGraph H ∅)` is canonically
isomorphic to the base graph `Q`. -/
def partialSubstEmptyIso (Q : SimpleGraph I) (H : ∀ i, SimpleGraph (W i)) :
    Q.subst (partialFiberGraph H ∅) ≃g Q where
  toFun x := x.1
  invFun i := ⟨i, Sum.inl ⟨(), Set.notMem_empty i⟩⟩
  left_inv
    | ⟨_, Sum.inl ⟨(), _⟩⟩ => rfl
    | ⟨_, Sum.inr ⟨_, h⟩⟩ => nomatch h
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i, ⟨⟨⟩, _⟩ | ⟨_, h⟩⟩
    · rcases y with ⟨j, ⟨⟨⟩, _⟩ | ⟨_, h⟩⟩
      · rcases eq_or_ne i j with rfl | hij
        · simp
        · exact (subst_adj_mk_of_ne hij).symm
      · nomatch h
    · nomatch h

@[simp] theorem partialSubstEmptyIso_apply (Q : SimpleGraph I) (H : ∀ i, SimpleGraph (W i))
    (x : Σ i, PartialFiber W ∅ i) :
    partialSubstEmptyIso Q H x = x.1 := rfl

@[simp] theorem partialSubstEmptyIso_symm_apply (Q : SimpleGraph I) (H : ∀ i, SimpleGraph (W i))
    (i : I) :
    (partialSubstEmptyIso Q H).symm i = ⟨i, Sum.inl ⟨(), Set.notMem_empty i⟩⟩ := rfl

/-- At `S = Set.univ`, the partial substitution `Q.subst (partialFiberGraph H Set.univ)` is
canonically isomorphic to the full substitution `Q.subst H`. -/
def partialSubstUnivIso (Q : SimpleGraph I) (H : ∀ i, SimpleGraph (W i)) :
    Q.subst (partialFiberGraph H Set.univ) ≃g Q.subst H where
  toFun
    | ⟨i, Sum.inl ⟨(), h⟩⟩ => (h (Set.mem_univ i)).elim
    | ⟨i, Sum.inr ⟨w, _⟩⟩ => ⟨i, w⟩
  invFun x := ⟨x.1, Sum.inr ⟨x.2, Set.mem_univ x.1⟩⟩
  left_inv
    | ⟨i, Sum.inl ⟨(), h⟩⟩ => (h (Set.mem_univ i)).elim
    | ⟨_, Sum.inr ⟨_, _⟩⟩ => rfl
  right_inv | ⟨_, _⟩ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i, ⟨⟨⟩, hi⟩ | ⟨u, _⟩⟩
    · exact (hi (Set.mem_univ i)).elim
    · rcases y with ⟨j, ⟨⟨⟩, hj⟩ | ⟨v, _⟩⟩
      · exact (hj (Set.mem_univ j)).elim
      · rcases eq_or_ne i j with rfl | hij
        · dsimp only [Equiv.coe_fn_mk]
          rw [subst_adj, subst_adj]
          simp
        · exact (subst_adj_mk_of_ne (Q := Q) (H := H) hij).trans
            (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H Set.univ) hij).symm

@[simp] theorem partialSubstUnivIso_apply_inr (Q : SimpleGraph I) (H : ∀ i, SimpleGraph (W i))
    (i : I) (w : W i) (hi : i ∈ (Set.univ : Set I)) :
    partialSubstUnivIso Q H ⟨i, Sum.inr ⟨w, hi⟩⟩ = ⟨i, w⟩ := rfl

@[simp] theorem partialSubstUnivIso_symm_apply (Q : SimpleGraph I) (H : ∀ i, SimpleGraph (W i))
    (x : Σ i, W i) :
    (partialSubstUnivIso Q H).symm x = ⟨x.1, Sum.inr ⟨x.2, Set.mem_univ x.1⟩⟩ := rfl

/-- Any vertex in `Σ i, PartialFiber W S i` distinct from the placeholder `⟨a, Sum.inl ⟨(), ha⟩⟩`
at `a ∉ S` lies over a base index `i ≠ a`. -/
theorem partialSubstInsert_fst_ne {S : Set I} {a : I} (ha : a ∉ S)
    (u : {x : Σ i, PartialFiber W S i // x ≠ ⟨a, Sum.inl ⟨(), ha⟩⟩}) : u.1.1 ≠ a := by
  rintro h
  rcases u with ⟨⟨i, ⟨⟨⟩, hiS⟩ | ⟨_, hiS⟩⟩, hne⟩
  · dsimp only at h
    subst h
    exact hne rfl
  · dsimp only at h
    subst h
    exact ha hiS

/-- Single-step replacement isomorphism (Remark 1 in `arXiv:2412.17648v1`): for `a ∉ S`,
replacing the placeholder vertex `⟨a, Sum.inl ⟨(), ha⟩⟩` in `Q.subst (partialFiberGraph H S)` with
the module `H a` produces `Q.subst (partialFiberGraph H (insert a S))`. -/
noncomputable def partialSubstInsertIso (Q : SimpleGraph I) (H : ∀ i, SimpleGraph (W i))
    {S : Set I} {a : I} (ha : a ∉ S) :
    replaceWithModule (Q.subst (partialFiberGraph H S)) ⟨a, Sum.inl ⟨(), ha⟩⟩ (H a) ≃g
      Q.subst (partialFiberGraph H (insert a S)) :=
  let _ : DecidableEq I := Classical.decEq I
  { toFun := fun x ↦ match x with
      | .inr w => ⟨a, Sum.inr ⟨w, Set.mem_insert a S⟩⟩
      | .inl u =>
        have hia : u.1.1 ≠ a := partialSubstInsert_fst_ne ha u
        match u with
        | ⟨⟨i, Sum.inl ⟨(), hiS⟩⟩, _⟩ =>
          ⟨i, Sum.inl ⟨(), fun h ↦ (Set.mem_insert_iff.mp h).elim hia hiS⟩⟩
        | ⟨⟨i, Sum.inr ⟨w, hiS⟩⟩, _⟩ =>
          ⟨i, Sum.inr ⟨w, Set.mem_insert_of_mem a hiS⟩⟩
    invFun := fun y ↦ match y with
      | ⟨i, Sum.inl ⟨(), hi_ins⟩⟩ =>
        have hia : i ≠ a := fun h ↦ hi_ins (h ▸ Set.mem_insert a S)
        have hiS : i ∉ S := fun h ↦ hi_ins (Set.mem_insert_of_mem a h)
        .inl ⟨⟨i, Sum.inl ⟨(), hiS⟩⟩, fun h ↦ hia (congrArg Sigma.fst h)⟩
      | ⟨i, Sum.inr ⟨w, hi_ins⟩⟩ =>
        if hia : i = a then
          .inr (hia ▸ w)
        else
          .inl ⟨⟨i, Sum.inr ⟨w, (Set.mem_insert_iff.mp hi_ins).resolve_left hia⟩⟩,
            fun h ↦ hia (congrArg Sigma.fst h)⟩
    left_inv := fun x ↦ by
      rcases x with u | w
      · have hia : u.1.1 ≠ a := partialSubstInsert_fst_ne ha u
        rcases u with ⟨⟨i, ⟨⟨⟩, hiS⟩ | ⟨w, hiS⟩⟩, hne⟩
        · rfl
        · dsimp only at hia ⊢
          simp [hia]
      · simp
    right_inv := fun y ↦ by
      rcases y with ⟨i, ⟨⟨⟩, hi_ins⟩ | ⟨w, hi_ins⟩⟩
      · rfl
      · by_cases hia : i = a
        · subst hia
          simp
        · simp [hia]
    map_rel_iff' := fun {x y} ↦ by
      rcases x with u | w₁ <;> rcases y with v | w₂
      · have hua : u.1.1 ≠ a := partialSubstInsert_fst_ne ha u
        have hva : v.1.1 ≠ a := partialSubstInsert_fst_ne ha v
        rcases u with ⟨⟨i, ⟨⟨⟩, hiS⟩ | ⟨u₀, hiS⟩⟩, hu_ne⟩ <;>
          rcases v with ⟨⟨j, ⟨⟨⟩, hjS⟩ | ⟨v₀, hjS⟩⟩, hv_ne⟩
        · rcases eq_or_ne i j with rfl | hij
          · simp
          · exact (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H (insert a S)) hij).trans
              (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H S) hij).symm
        · rcases eq_or_ne i j with rfl | hij
          · exact (hiS hjS).elim
          · exact (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H (insert a S)) hij).trans
              (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H S) hij).symm
        · rcases eq_or_ne i j with rfl | hij
          · exact (hjS hiS).elim
          · exact (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H (insert a S)) hij).trans
              (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H S) hij).symm
        · rcases eq_or_ne i j with rfl | hij
          · dsimp only [Equiv.coe_fn_mk]
            rw [replaceWithModule_adj_inl_inl, subst_adj, subst_adj]
            simp
          · exact (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H (insert a S)) hij).trans
              (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H S) hij).symm
      · have hua : u.1.1 ≠ a := partialSubstInsert_fst_ne ha u
        rcases u with ⟨⟨i, ⟨⟨⟩, _⟩ | ⟨_, _⟩⟩, _⟩ <;>
          exact (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H (insert a S)) hua).trans
            (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H S) hua).symm
      · have hva : v.1.1 ≠ a := partialSubstInsert_fst_ne ha v
        rcases v with ⟨⟨j, ⟨⟨⟩, _⟩ | ⟨_, _⟩⟩, _⟩ <;>
          exact (subst_adj_mk_of_ne (Q := Q)
              (H := partialFiberGraph H (insert a S)) hva.symm).trans
            (subst_adj_mk_of_ne (Q := Q) (H := partialFiberGraph H S) hva.symm).symm
      · exact subst_adj_mk_same (Q := Q) (H := partialFiberGraph H (insert a S)) }

@[simp] theorem partialSubstInsertIso_apply_inr (Q : SimpleGraph I) (H : ∀ i, SimpleGraph (W i))
    {S : Set I} {a : I} (ha : a ∉ S) (w : W a) :
    partialSubstInsertIso Q H ha (.inr w) = ⟨a, Sum.inr ⟨w, Set.mem_insert a S⟩⟩ := rfl

private lemma nonempty_partialFiber (hW : ∀ i, Nonempty (W i)) (S : Set I) (i : I) :
    Nonempty (PartialFiber W S i) := by
  by_cases hi : i ∈ S
  · exact ⟨Sum.inr ⟨(hW i).some, hi⟩⟩
  · exact ⟨Sum.inl ⟨(), hi⟩⟩

/-- When `I` is nontrivial and every fiber `W i` is nonempty, the vertex type
`Σ i, PartialFiber W S i` is nontrivial for every `S : Set I`. -/
theorem nontrivial_sigma_partialFiber [Nontrivial I] (hW : ∀ i, Nonempty (W i)) (S : Set I) :
    Nontrivial (Σ i, PartialFiber W S i) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  obtain ⟨pi⟩ := nonempty_partialFiber hW S i
  obtain ⟨pj⟩ := nonempty_partialFiber hW S j
  exact ⟨⟨⟨i, pi⟩, ⟨j, pj⟩, fun h ↦ hij (congrArg Sigma.fst h)⟩⟩

/-- If `Q` is connected on a nontrivial index type `I` and every fiber `W i` is nonempty, then
`Q.subst H` is connected for any fiber graphs `H`. -/
protected theorem Connected.subst_of_nontrivial [Nontrivial I] (hW : ∀ i, Nonempty (W i))
    {Q : SimpleGraph I} (hQ : Q.Connected) (H : ∀ i, SimpleGraph (W i)) :
    (Q.subst H).Connected := by
  obtain ⟨i₀⟩ := hQ.nonempty
  have : Nonempty (Σ i, W i) := ⟨⟨i₀, (hW i₀).some⟩⟩
  let base : Q ↪g Q.subst H :=
    { toFun := fun i ↦ ⟨i, (hW i).some⟩
      inj' := fun _ _ h ↦ congrArg Sigma.fst h
      map_rel_iff' := fun {i j} ↦ by
        rcases eq_or_ne i j with rfl | hij
        · simp
        · exact subst_adj_mk_of_ne hij }
  have hbase : ∀ i j : I, (Q.subst H).Reachable (base i) (base j) := fun i j ↦ by
    obtain ⟨p⟩ := hQ.preconnected i j
    exact ⟨p.map base.toHom⟩
  have hfiber : ∀ (i : I) (u : W i), (Q.subst H).Reachable (base i) ⟨i, u⟩ := fun i u ↦ by
    obtain ⟨j, hij⟩ := exists_ne i
    obtain ⟨p⟩ := hQ.preconnected i j
    cases p with
    | nil => exact (hij.symm rfl).elim
    | @cons _ k _ hadj _ =>
      have hik : i ≠ k := Q.ne_of_adj hadj
      have h1 : (Q.subst H).Adj (base i) (base k) := (subst_adj_mk_of_ne hik).mpr hadj
      have h2 : (Q.subst H).Adj (base k) ⟨i, u⟩ := (subst_adj_mk_of_ne hik.symm).mpr hadj.symm
      exact h1.reachable.trans h2.reachable
  exact ⟨fun x y ↦ (hfiber x.1 x.2).symm.trans ((hbase x.1 y.1).trans (hfiber y.1 y.2))⟩

/-- At every step `S : Set I` of iterative fiber replacement over a connected nontrivial base graph
`Q`, the intermediate graph `Q.subst (partialFiberGraph H S)` is connected. -/
protected theorem Connected.subst_partialFiberGraph [Nontrivial I] (hW : ∀ i, Nonempty (W i))
    {Q : SimpleGraph I} (hQ : Q.Connected) (H : ∀ i, SimpleGraph (W i)) (S : Set I) :
    (Q.subst (partialFiberGraph H S)).Connected :=
  Connected.subst_of_nontrivial (nonempty_partialFiber hW S) hQ (partialFiberGraph H S)

/-- For any modular partition `P : I → Set V` of a connected graph `G`, the modular quotient
`G.modularQuotient P` is connected. -/
theorem IsModularPartition.connected_modularQuotient {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) (hG : G.Connected) :
    (G.modularQuotient P).Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  obtain ⟨i₀, _, _⟩ := hP.exists_unique_mem v₀
  have : Nonempty I := ⟨i₀⟩
  let idx : V → I := fun v ↦ (hP.substIso.symm v).1
  have hstep : ∀ {u v : V}, G.Adj u v → (G.modularQuotient P).Reachable (idx u) (idx v) := by
    intro u v hadj
    rcases eq_or_ne (idx u) (idx v) with heq | hne
    · exact heq ▸ Reachable.refl (idx u)
    · exact Adj.reachable ⟨hne, u, hP.substIso_symm_mem u, v, hP.substIso_symm_mem v, hadj⟩
  have hwalk : ∀ {u v : V}, G.Walk u v → (G.modularQuotient P).Reachable (idx u) (idx v) := by
    intro u v p
    induction p with
    | nil => exact Reachable.refl _
    | cons hadj _ ih => exact (hstep hadj).trans ih
  refine ⟨fun i j ↦ ?_⟩
  obtain ⟨u, hu⟩ := hP.nonempty i
  obtain ⟨v, hv⟩ := hP.nonempty j
  have hui : idx u = i := hP.eq_of_mem (hP.substIso_symm_mem u) hu
  have hvj : idx v = j := hP.eq_of_mem (hP.substIso_symm_mem v) hv
  obtain ⟨p⟩ := hG.preconnected u v
  exact hui ▸ hvj ▸ hwalk p

/-- When the index type `I` of a modular partition `P : I → Set V` is nontrivial, `G` is connected
if and only if `G.modularQuotient P` is connected. -/
theorem IsModularPartition.connected_iff [Nontrivial I] {G : SimpleGraph V} {P : I → Set V}
    (hP : G.IsModularPartition P) :
    G.Connected ↔ (G.modularQuotient P).Connected :=
  ⟨IsModularPartition.connected_modularQuotient hP, fun hQ ↦
    hP.substIso.connected_iff.mp
      (Connected.subst_of_nontrivial (fun i ↦ (hP.nonempty i).to_subtype) hQ
        (fun i ↦ G.induce (P i)))⟩

end IterativeReconstruction

end Papers.arxiv_2412_17648
