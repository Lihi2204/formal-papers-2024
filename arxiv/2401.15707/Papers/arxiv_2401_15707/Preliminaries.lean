module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Shumyatsky, "On profinite groups
   admitting a word with only few values", arXiv:2401.15707v2, https://arxiv.org/abs/2401.15707v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Profinite.StrongConciseness
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.Perm.Fin

/-!
# Preliminaries for Strong Conciseness Modulo the Second Verbal Subgroup

This module introduces the conciseness and strong-conciseness predicates for group-words in
abstract and profinite group classes, proves the normality of `[G, g]` together with the
alternating-group counterexample showing that the subset phrasing of the Section 2 commutator
normality remark requires subgroups, and witnesses that the FC-center `Group.fcCenter G` of an
FC-generated profinite group need not be closed.

## Main declarations

* `Group.IsConciseIn`, `Group.isConciseIn_def`, `Group.isConciseIn_iff`,
  `Group.IsConciseIn.mono`, `Group.IsConcise`, `Group.isConcise_def`, `Group.isConcise_iff`,
  `Group.IsConcise.isConciseIn`: conciseness of group-words in classes of abstract groups.
* `ProfiniteGrp.IsConciseIn`, `ProfiniteGrp.isConciseIn_def`, `ProfiniteGrp.isConciseIn_iff`,
  `ProfiniteGrp.IsConciseIn.mono`, `ProfiniteGrp.IsConcise`, `ProfiniteGrp.isConcise_def`,
  `ProfiniteGrp.isConcise_iff`, `ProfiniteGrp.IsConcise.isConciseIn`: conciseness of group-words
  in classes of profinite groups.
* `ProfiniteGrp.IsStronglyConciseIn`, `ProfiniteGrp.isStronglyConciseIn_def`,
  `ProfiniteGrp.isStronglyConciseIn_iff`, `ProfiniteGrp.IsStronglyConciseIn.mono`,
  `ProfiniteGrp.IsStronglyConciseIn.isConciseIn`, `ProfiniteGrp.IsStronglyConcise`,
  `ProfiniteGrp.isStronglyConcise_def`, `ProfiniteGrp.isStronglyConcise_iff`,
  `ProfiniteGrp.IsStronglyConcise.isStronglyConciseIn`,
  `ProfiniteGrp.IsStronglyConcise.isConcise`: strong conciseness of group-words in classes of
  profinite groups.
* `Subgroup.normal_commutator_top_zpowers`, `Subgroup.normal_closure_commutatorElement_right`,
  `Subgroup.not_normal_closure_commutator_subsets_alternatingFinFour`: normality of `[G, g]` and
  the `A₄` counterexample to normality of `[X, Y]` in `⟨X, Y⟩` for arbitrary subsets `X, Y`.
* `ProfiniteGrp.not_isClosed_fcCenter_nat_fun_perm_fin_three`: infinite non-abelian FC-generated
  profinite group `ℕ → S₃` whose FC-center is dense yet not closed.

## Source correspondence

* `main.tex` (`arXiv:2401.15707`, Sections 1--2):
  - Section 1, ll. 31--33: `Group.IsConciseIn`, `Group.IsConcise` (with `FreeGroup.evalWord` and
    `Group.verbalSubgroup` from `PaperLib.GroupTheory.MarkedGroup.Word`).
  - Section 1, ll. 35--37: `ProfiniteGrp.IsConciseIn`, `ProfiniteGrp.IsConcise`,
    `ProfiniteGrp.IsStronglyConciseIn`, `ProfiniteGrp.IsStronglyConcise` (with
    `Group.closedVerbalSubgroup` from `PaperLib.GroupTheory.Profinite.StrongConciseness` and
    `ProfiniteGrp.continuum_le_mk_of_infinite` from
    `PaperLib.GroupTheory.Profinite.FCGenerated`).
  - Section 2, l. 49: `Subgroup.not_normal_closure_commutator_subsets_alternatingFinFour`
    (counterexample for arbitrary subsets), `Subgroup.normal_subgroupOf_commutator_sup` (repaired
    statement for subgroups), and `Subgroup.normal_commutator_top_zpowers` /
    `Subgroup.normal_closure_commutatorElement_right` (case `[G, g]` used in the paper).
  - Section 2, l. 53: `ProfiniteGrp.not_isClosed_fcCenter_nat_fun_perm_fin_three`.
  - Section 2, `\label{fc}` (Lemma 2.1, ll. 55--61): `Group.IsFCGroup.isLocallyFinite_commutator`,
    `Group.IsFCGroup.finite_commutator_zpowers`, `Group.IsFCGroup.finite_normalClosure_singleton`
    (re-exported from `PaperLib.GroupTheory.Profinite.FCGenerated`).
  - Section 2, l. 63 and `\label{fcgen}` (Lemma 2.2, ll. 65--72): `ProfiniteGrp.IsFCGenerated`,
    `ProfiniteGrp.IsFCGenerated.finite_commutator_zpowers`,
    `ProfiniteGrp.IsFCGenerated.finite_topologicalClosure_commutator_zpowers`,
    `ProfiniteGrp.IsFCGenerated.finite_normalClosure_singleton`,
    `ProfiniteGrp.IsFCGenerated.finite_topologicalClosure_normalClosure_singleton` (re-exported from
    `PaperLib.GroupTheory.Profinite.FCGenerated`).
  - Section 2, `\label{klopsch}` (Proposition 2.3, ll. 76--78):
    `TopologicalSpace.IsNowhereLocallyConstant.continuum_le_mk_range` and
    `TopologicalSpace.IsNowhereLocallyConstant.continuum_le_mk_range_profinite` (re-exported from
    `PaperLib.Topology.Compactness.NowhereLocallyConstant`).
  - Section 2, `\label{fcword}` (Lemma 2.4, ll. 81--83):
    `ProfiniteGrp.mem_fcCenter_of_mk_conjugatesOf_lt_continuum` (re-exported from
    `PaperLib.GroupTheory.Profinite.FCGenerated`).
-/

@[expose] public section

open Cardinal
open scoped commutatorElement

namespace Papers.arxiv_2401_15707

/-! ### 1. Conciseness in Classes of Abstract Groups -/

namespace Group

section Conciseness

/-- A word `w : FreeGroup α` is **concise in a class `C` of abstract groups** if for every group
`G` satisfying `C G` in which `w` takes only finitely many values, the abstract verbal subgroup
`Group.verbalSubgroup G {w}` is finite. -/
def IsConciseIn.{u, v} {α : Type v}
    (C : ∀ (G : Type u), [Group G] → Prop) (w : FreeGroup α) : Prop :=
  ∀ (G : Type u) [Group G], C G →
    (Set.range (FreeGroup.evalWord w : (α → G) → G)).Finite →
    Finite ↥(_root_.Group.verbalSubgroup G {w})

/-- Definitional unfolding of `Group.IsConciseIn`. -/
theorem isConciseIn_def.{u, v} {α : Type v}
    (C : ∀ (G : Type u), [Group G] → Prop) (w : FreeGroup α) :
    IsConciseIn.{u, v} C w =
      (∀ (G : Type u) [Group G], C G →
        (Set.range (FreeGroup.evalWord w : (α → G) → G)).Finite →
        Finite ↥(_root_.Group.verbalSubgroup G {w})) :=
  rfl

/-- Equivalence characterization of `Group.IsConciseIn`. -/
@[simp, grind =]
theorem isConciseIn_iff.{u, v} {α : Type v}
    {C : ∀ (G : Type u), [Group G] → Prop} {w : FreeGroup α} :
    IsConciseIn.{u, v} C w ↔
      ∀ (G : Type u) [Group G], C G →
        (Set.range (FreeGroup.evalWord w : (α → G) → G)).Finite →
        Finite ↥(_root_.Group.verbalSubgroup G {w}) :=
  Iff.rfl

/-- Conciseness in a class of abstract groups passes to every subclass. -/
theorem IsConciseIn.mono.{u, v} {α : Type v}
    {C₁ C₂ : ∀ (G : Type u), [Group G] → Prop} {w : FreeGroup α}
    (hC : ∀ (G : Type u) [Group G], C₁ G → C₂ G)
    (hw : IsConciseIn.{u, v} C₂ w) : IsConciseIn.{u, v} C₁ w :=
  fun G _ hG hfin ↦ hw G (hC G hG) hfin

/-- A word `w : FreeGroup α` is **concise** (in the class of all abstract groups) if whenever `w`
takes only finitely many values in a group `G`, the abstract verbal subgroup
`Group.verbalSubgroup G {w}` is finite. -/
def IsConcise.{u, v} {α : Type v} (w : FreeGroup α) : Prop :=
  IsConciseIn.{u, v} (fun _ _ ↦ True) w

/-- Definitional unfolding of `Group.IsConcise`. -/
theorem isConcise_def.{u, v} {α : Type v} (w : FreeGroup α) :
    IsConcise.{u, v} w = IsConciseIn.{u, v} (fun _ _ ↦ True) w :=
  rfl

/-- Equivalence characterization of `Group.IsConcise`. -/
@[simp, grind =]
theorem isConcise_iff.{u, v} {α : Type v} {w : FreeGroup α} :
    IsConcise.{u, v} w ↔
      ∀ (G : Type u) [Group G],
        (Set.range (FreeGroup.evalWord w : (α → G) → G)).Finite →
        Finite ↥(_root_.Group.verbalSubgroup G {w}) := by
  rw [isConcise_def, isConciseIn_iff]
  exact ⟨fun h G _ hfin ↦ h G trivial hfin, fun h G _ _ hfin ↦ h G hfin⟩

/-- Every concise word is concise in every class `C` of abstract groups. -/
theorem IsConcise.isConciseIn.{u, v} {α : Type v}
    {C : ∀ (G : Type u), [Group G] → Prop} {w : FreeGroup α}
    (hw : IsConcise.{u, v} w) : IsConciseIn.{u, v} C w :=
  IsConciseIn.mono (fun _ _ _ ↦ trivial) hw

end Conciseness

end Group

/-! ### 2. Conciseness and Strong Conciseness in Classes of Profinite Groups -/

namespace ProfiniteGrp

section Conciseness

/-- A word `w : FreeGroup α` is **concise in a class `C` of profinite groups** if for every
profinite group `G` satisfying `C G` in which `w` takes only finitely many values, the closed
verbal subgroup `Group.closedVerbalSubgroup G {w}` is finite. -/
def IsConciseIn.{u, v} {α : Type v}
    (C : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop)
    (w : FreeGroup α) : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G],
    C G →
    (Set.range (FreeGroup.evalWord w : (α → G) → G)).Finite →
    Finite ↥(_root_.Group.closedVerbalSubgroup G {w})

/-- Definitional unfolding of `ProfiniteGrp.IsConciseIn`. -/
theorem isConciseIn_def.{u, v} {α : Type v}
    (C : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop)
    (w : FreeGroup α) :
    IsConciseIn.{u, v} C w =
      (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [TotallyDisconnectedSpace G],
        C G →
        (Set.range (FreeGroup.evalWord w : (α → G) → G)).Finite →
        Finite ↥(_root_.Group.closedVerbalSubgroup G {w})) :=
  rfl

/-- Equivalence characterization of `ProfiniteGrp.IsConciseIn`. -/
@[simp, grind =]
theorem isConciseIn_iff.{u, v} {α : Type v}
    {C : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop}
    {w : FreeGroup α} :
    IsConciseIn.{u, v} C w ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [TotallyDisconnectedSpace G],
        C G →
        (Set.range (FreeGroup.evalWord w : (α → G) → G)).Finite →
        Finite ↥(_root_.Group.closedVerbalSubgroup G {w}) :=
  Iff.rfl

/-- Conciseness in a class of profinite groups passes to every subclass. -/
theorem IsConciseIn.mono.{u, v} {α : Type v}
    {C₁ C₂ : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop}
    {w : FreeGroup α}
    (hC : ∀ (G : Type u) [Group G] [TopologicalSpace G], C₁ G → C₂ G)
    (hw : IsConciseIn.{u, v} C₂ w) : IsConciseIn.{u, v} C₁ w :=
  fun G _ _ _ _ _ hG hfin ↦ hw G (hC G hG) hfin

/-- A word `w : FreeGroup α` is **concise in profinite groups** if whenever `w` takes only
finitely many values in a profinite group `G`, the closed verbal subgroup
`Group.closedVerbalSubgroup G {w}` is finite. -/
def IsConcise.{u, v} {α : Type v} (w : FreeGroup α) : Prop :=
  IsConciseIn.{u, v} (fun _ _ _ ↦ True) w

/-- Definitional unfolding of `ProfiniteGrp.IsConcise`. -/
theorem isConcise_def.{u, v} {α : Type v} (w : FreeGroup α) :
    IsConcise.{u, v} w = IsConciseIn.{u, v} (fun _ _ _ ↦ True) w :=
  rfl

/-- Equivalence characterization of `ProfiniteGrp.IsConcise`. -/
@[simp, grind =]
theorem isConcise_iff.{u, v} {α : Type v} {w : FreeGroup α} :
    IsConcise.{u, v} w ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [TotallyDisconnectedSpace G],
        (Set.range (FreeGroup.evalWord w : (α → G) → G)).Finite →
        Finite ↥(_root_.Group.closedVerbalSubgroup G {w}) := by
  rw [isConcise_def, isConciseIn_iff]
  exact ⟨fun h G _ _ _ _ _ hfin ↦ h G trivial hfin, fun h G _ _ _ _ _ _ hfin ↦ h G hfin⟩

/-- Every word concise in profinite groups is concise in every class `C` of profinite groups. -/
theorem IsConcise.isConciseIn.{u, v} {α : Type v}
    {C : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop}
    {w : FreeGroup α} (hw : IsConcise.{u, v} w) : IsConciseIn.{u, v} C w :=
  IsConciseIn.mono (fun _ _ _ _ ↦ trivial) hw

/-- A word `w : FreeGroup α` is **strongly concise in a class `C` of profinite groups** if for
every profinite group `G` satisfying `C G` in which `w` takes strictly fewer than `𝔠` values, the
closed verbal subgroup `Group.closedVerbalSubgroup G {w}` is finite. -/
def IsStronglyConciseIn.{u, v} {α : Type v}
    (C : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop)
    (w : FreeGroup α) : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G],
    C G →
    #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠 →
    Finite ↥(_root_.Group.closedVerbalSubgroup G {w})

/-- Definitional unfolding of `ProfiniteGrp.IsStronglyConciseIn`. -/
theorem isStronglyConciseIn_def.{u, v} {α : Type v}
    (C : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop)
    (w : FreeGroup α) :
    IsStronglyConciseIn.{u, v} C w =
      (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [TotallyDisconnectedSpace G],
        C G →
        #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠 →
        Finite ↥(_root_.Group.closedVerbalSubgroup G {w})) :=
  rfl

/-- Equivalence characterization of `ProfiniteGrp.IsStronglyConciseIn`. -/
@[simp, grind =]
theorem isStronglyConciseIn_iff.{u, v} {α : Type v}
    {C : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop}
    {w : FreeGroup α} :
    IsStronglyConciseIn.{u, v} C w ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [TotallyDisconnectedSpace G],
        C G →
        #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠 →
        Finite ↥(_root_.Group.closedVerbalSubgroup G {w}) :=
  Iff.rfl

/-- Strong conciseness in a class of profinite groups passes to every subclass. -/
theorem IsStronglyConciseIn.mono.{u, v} {α : Type v}
    {C₁ C₂ : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop}
    {w : FreeGroup α}
    (hC : ∀ (G : Type u) [Group G] [TopologicalSpace G], C₁ G → C₂ G)
    (hw : IsStronglyConciseIn.{u, v} C₂ w) : IsStronglyConciseIn.{u, v} C₁ w :=
  fun G _ _ _ _ _ hG hlt ↦ hw G (hC G hG) hlt

/-- Every word strongly concise in a class `C` of profinite groups is concise in `C`. -/
theorem IsStronglyConciseIn.isConciseIn.{u, v} {α : Type v}
    {C : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop}
    {w : FreeGroup α} (hw : IsStronglyConciseIn.{u, v} C w) : IsConciseIn.{u, v} C w := by
  intro G _ _ _ _ _ hG hfin
  exact hw G hG ((Cardinal.mk_lt_aleph0_iff.mpr hfin.to_subtype).trans Cardinal.aleph0_lt_continuum)

/-- A word `w : FreeGroup α` is **strongly concise in profinite groups** if whenever `w` takes
strictly fewer than `𝔠` values in a profinite group `G`, the closed verbal subgroup
`Group.closedVerbalSubgroup G {w}` is finite. -/
def IsStronglyConcise.{u, v} {α : Type v} (w : FreeGroup α) : Prop :=
  IsStronglyConciseIn.{u, v} (fun _ _ _ ↦ True) w

/-- Definitional unfolding of `ProfiniteGrp.IsStronglyConcise`. -/
theorem isStronglyConcise_def.{u, v} {α : Type v} (w : FreeGroup α) :
    IsStronglyConcise.{u, v} w = IsStronglyConciseIn.{u, v} (fun _ _ _ ↦ True) w :=
  rfl

/-- Equivalence characterization of `ProfiniteGrp.IsStronglyConcise`. -/
@[simp, grind =]
theorem isStronglyConcise_iff.{u, v} {α : Type v} {w : FreeGroup α} :
    IsStronglyConcise.{u, v} w ↔
      ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [CompactSpace G] [TotallyDisconnectedSpace G],
        #(Set.range (FreeGroup.evalWord w : (α → G) → G)) < 𝔠 →
        Finite ↥(_root_.Group.closedVerbalSubgroup G {w}) := by
  rw [isStronglyConcise_def, isStronglyConciseIn_iff]
  exact ⟨fun h G _ _ _ _ _ hlt ↦ h G trivial hlt, fun h G _ _ _ _ _ _ hlt ↦ h G hlt⟩

/-- Every word strongly concise in profinite groups is strongly concise in every class `C` of
profinite groups. -/
theorem IsStronglyConcise.isStronglyConciseIn.{u, v} {α : Type v}
    {C : ∀ (G : Type u), [Group G] → [TopologicalSpace G] → Prop}
    {w : FreeGroup α} (hw : IsStronglyConcise.{u, v} w) : IsStronglyConciseIn.{u, v} C w :=
  IsStronglyConciseIn.mono (fun _ _ _ _ ↦ trivial) hw

/-- Every word strongly concise in profinite groups is concise in profinite groups. -/
theorem IsStronglyConcise.isConcise.{u, v} {α : Type v} {w : FreeGroup α}
    (hw : IsStronglyConcise.{u, v} w) : IsConcise.{u, v} w :=
  IsStronglyConciseIn.isConciseIn hw

end Conciseness

end ProfiniteGrp

/-! ### 3. Commutator Normality Remark and Subset Counterexample -/

namespace Subgroup

section CommutatorRemark

open _root_.Subgroup

/-- In any group `G`, the commutator subgroup `⁅(⊤ : Subgroup G), Subgroup.zpowers g⁆` is
normal in `G`. -/
theorem normal_commutator_top_zpowers {G : Type*} [Group G] (g : G) :
    (⁅(⊤ : _root_.Subgroup G), zpowers g⁆).Normal := by
  have hsub : (⁅(⊤ : _root_.Subgroup G), zpowers g⁆.subgroupOf (⊤ ⊔ zpowers g)).Normal :=
    normal_subgroupOf_commutator_sup ⊤ (zpowers g)
  refine ⟨fun n hn c ↦ ?_⟩
  have hmem : (⟨n, mem_sup_left (mem_top n)⟩ : ↥((⊤ : _root_.Subgroup G) ⊔ zpowers g)) ∈
      ⁅(⊤ : _root_.Subgroup G), zpowers g⁆.subgroupOf (⊤ ⊔ zpowers g) := hn
  exact hsub.conj_mem _ hmem ⟨c, mem_sup_left (mem_top c)⟩

/-- In any group `G`, the subgroup generated by all simple commutators `{⁅x, g⁆ | x : G}` is
normal in `G`. -/
theorem normal_closure_commutatorElement_right {G : Type*} [Group G] (g : G) :
    (closure {y : G | ∃ x : G, ⁅x, g⁆ = y}).Normal := by
  rw [closure_commutatorElement_right_eq g]
  exact normal_commutator_top_zpowers g

/-- Counterexample showing that for arbitrary subsets `X, Y` of a group `G` (rather than
subgroups), the subgroup generated by `{⁅x, y⁆ | x ∈ X, y ∈ Y}` need not be normal in
`Subgroup.closure (X ∪ Y)`. Witnessed in the alternating group `A₄` with `X = {(0 1)(2 3)}` and
`Y = {(0 1 2)}`. -/
theorem not_normal_closure_commutator_subsets_alternatingFinFour :
    ∃ (X Y : Set (alternatingGroup (Fin 4))), X.Nonempty ∧ Y.Nonempty ∧
      ¬ (closure {z : alternatingGroup (Fin 4) | ∃ x ∈ X, ∃ y ∈ Y, ⁅x, y⁆ = z}
          |>.subgroupOf (closure (X ∪ Y))).Normal := by
  let aPerm : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  let bPerm : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have ha_mem : aPerm ∈ alternatingGroup (Fin 4) := by
    change Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
    rfl
  have hb_mem : bPerm ∈ alternatingGroup (Fin 4) := by
    change Equiv.Perm.sign (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) = 1
    rw [map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
    rfl
  let a : alternatingGroup (Fin 4) := ⟨aPerm, ha_mem⟩
  let b : alternatingGroup (Fin 4) := ⟨bPerm, hb_mem⟩
  refine ⟨{a}, {b}, Set.singleton_nonempty a, Set.singleton_nonempty b, fun hnorm ↦ ?_⟩
  let S : Set (alternatingGroup (Fin 4)) :=
    {z | ∃ x ∈ ({a} : Set _), ∃ y ∈ ({b} : Set _), ⁅x, y⁆ = z}
  have hS : S = {⁅a, b⁆} := by
    ext z
    simp [S]
  have hcomm_val :
      ((⁅a, b⁆ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) = ⁅aPerm, bPerm⁆ :=
    _root_.map_commutatorElement (alternatingGroup (Fin 4)).subtype a b
  have hcomm_eq : ⁅aPerm, bPerm⁆ = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 := by
    ext i
    rw [commutatorElement_def]
    simp only [aPerm, bPerm, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.coe_mul, Function.comp_apply]
    fin_cases i <;> decide
  have hinv : ⁅a, b⁆ * ⁅a, b⁆ = 1 := by
    apply Subtype.ext
    rw [_root_.Subgroup.coe_mul, _root_.Subgroup.coe_one, hcomm_val, hcomm_eq]
    ext i
    simp only [Equiv.Perm.coe_mul, Equiv.Perm.coe_one, Function.comp_apply, id_eq]
    fin_cases i <;> decide
  have hcl_sub : (closure S : Set (alternatingGroup (Fin 4))) ⊆ {1, ⁅a, b⁆} := by
    intro z hz
    rw [hS] at hz
    induction hz using closure_induction with
    | mem x hx =>
      exact Or.inr (Set.mem_singleton_iff.mp hx)
    | one =>
      exact Or.inl rfl
    | mul x y _ _ hx hy =>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact Or.inl (mul_one 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl hinv
    | inv x _ hx =>
      rcases hx with rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr (inv_eq_of_mul_eq_one_right hinv)
  have hba_mem : b ∈ closure (({a} : Set (alternatingGroup (Fin 4))) ∪ {b}) :=
    subset_closure (Or.inr rfl)
  have ha_cl : a ∈ closure (({a} : Set (alternatingGroup (Fin 4))) ∪ {b}) :=
    subset_closure (Or.inl rfl)
  have hcomm_cl : ⁅a, b⁆ ∈ closure (({a} : Set (alternatingGroup (Fin 4))) ∪ {b}) := by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha_cl hba_mem) (inv_mem ha_cl)) (inv_mem hba_mem)
  have hconj_mem : b * ⁅a, b⁆ * b⁻¹ ∈ closure S := by
    have hmem : (⟨⁅a, b⁆, hcomm_cl⟩ : ↥(closure (({a} : Set _) ∪ {b}))) ∈
        (closure S).subgroupOf (closure (({a} : Set _) ∪ {b})) :=
      subset_closure ⟨a, rfl, b, rfl, rfl⟩
    exact hnorm.conj_mem _ hmem ⟨b, hba_mem⟩
  have hconj_val :
      ((b * ⁅a, b⁆ * b⁻¹ : alternatingGroup (Fin 4)) : Equiv.Perm (Fin 4)) =
        bPerm * ⁅aPerm, bPerm⁆ * bPerm⁻¹ := by
    simp only [_root_.Subgroup.coe_mul, _root_.Subgroup.coe_inv, hcomm_val]
    rfl
  have hconj0 : (bPerm * ⁅aPerm, bPerm⁆ * bPerm⁻¹) (0 : Fin 4) = 1 := by
    rw [hcomm_eq]
    simp only [bPerm, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.coe_mul, Function.comp_apply]
    decide
  rcases hcl_sub hconj_mem with h1 | h2
  · have h1' : bPerm * ⁅aPerm, bPerm⁆ * bPerm⁻¹ = 1 := by
      rw [← hconj_val, h1, _root_.Subgroup.coe_one]
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) h1'
    rw [hconj0, Equiv.Perm.one_apply] at h0
    exact (by decide : (1 : Fin 4) ≠ 0) h0
  · have h2' : bPerm * ⁅aPerm, bPerm⁆ * bPerm⁻¹ = ⁅aPerm, bPerm⁆ := by
      rw [← hconj_val, h2, hcomm_val]
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ σ 0) h2'
    rw [hconj0, hcomm_eq] at h0
    revert h0
    decide

end CommutatorRemark

end Subgroup

/-! ### 4. Non-Closedness of the FC-Center in Profinite Groups -/

namespace ProfiniteGrp

section NonClosedFC

open _root_.ProfiniteGrp

/-- In an infinite FC-generated profinite group, the FC-center `Group.fcCenter G` need not be
closed. Witnessed by the countable direct product `ℕ → S₃`, whose FC-center is dense yet misses
the constant sequence `fun _ ↦ Equiv.swap 0 1`. -/
theorem not_isClosed_fcCenter_nat_fun_perm_fin_three :
    let S3 := _root_.ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Equiv.Perm (Fin 3)))
    let G := ∀ _ : ℕ, ↥S3
    Infinite G ∧ IsFCGenerated G ∧ ¬ IsClosed (_root_.Group.fcCenter G : Set G) := by
  intro S3 G
  obtain ⟨hinf, -, hfc⟩ := isFCGenerated_nat_fun_perm_fin_three
  refine ⟨hinf, hfc, fun hclosed ↦ ?_⟩
  let s01 : ↥S3 := Equiv.swap (0 : Fin 3) 1
  let s12 : ↥S3 := Equiv.swap (1 : Fin 3) 2
  have hs12_inv : s12⁻¹ = s12 := Equiv.swap_inv (1 : Fin 3) 2
  let x : G := fun _ ↦ s01
  let c : ℕ → G := fun m k ↦ if k = m then s12 else 1
  have hc_inv : ∀ m : ℕ, (c m)⁻¹ = c m := fun m ↦ by
    funext k
    change (c m k)⁻¹ = c m k
    dsimp only [c]
    split_ifs
    · exact hs12_inv
    · exact inv_one
  let y : ℕ → G := fun m ↦ c m * x * (c m)⁻¹
  have hy_self : ∀ m : ℕ, y m m = s12 * s01 * s12 := fun m ↦ by
    change c m m * x m * (c m)⁻¹ m = s12 * s01 * s12
    rw [hc_inv m]
    simp [c, x]
  have hy_ne : ∀ {m k : ℕ}, k ≠ m → y m k = s01 := fun {m k} hkm ↦ by
    change c m k * x k * (c m)⁻¹ k = s01
    rw [hc_inv m]
    simp [c, x, hkm]
  have hconj_ne : s12 * s01 * s12 ≠ s01 := fun h ↦ by
    have h0 := Equiv.Perm.ext_iff.mp h 0
    revert h0
    decide
  have hy_inj : Function.Injective y := fun m₁ m₂ h ↦ by
    by_contra hne
    have hm₁ := congrFun h m₁
    rw [hy_self m₁, hy_ne hne] at hm₁
    exact hconj_ne hm₁
  have hinf_conj : (conjugatesOf x).Infinite := by
    have hrange : (Set.range y).Infinite := Set.infinite_range_of_injective hy_inj
    exact hrange.mono (by rintro _ ⟨m, rfl⟩; exact isConj_iff.mpr ⟨c m, rfl⟩)
  have hx_not_fc : x ∉ _root_.Group.fcCenter G :=
    fun hx ↦ hinf_conj (_root_.Group.mem_fcCenter_iff.mp hx)
  have htop : (_root_.Group.fcCenter G : Set G) = Set.univ := by
    rw [← hclosed.closure_eq]
    exact hfc.dense_fcCenter.closure_eq
  have hx_mem : x ∈ (_root_.Group.fcCenter G : Set G) := by
    rw [htop]
    exact Set.mem_univ x
  exact hx_not_fc hx_mem

end NonClosedFC

end ProfiniteGrp

end Papers.arxiv_2401_15707
