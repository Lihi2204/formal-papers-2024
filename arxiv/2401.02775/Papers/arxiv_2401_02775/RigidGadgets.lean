/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas D. H. Coleman, Isaac K. Dilley,
   "Every group-embeddable monoid arises as the bimorphism monoid of some graph",
   arXiv:2401.02775, https://arxiv.org/abs/2401.02775, DOI: https://doi.org/10.5070/c64264240.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bimorphism

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Rigid and Bimorphism-Rigid Tree Gadgets of Arbitrary Cardinality

This module formalizes de Groot's countably-stepped rigid tree gadgets and their bimorphism
properties as developed in the bottom-layer gadget section of Coleman and Dilley, *Every
group-embeddable monoid arises as the bimorphism monoid of some graph* (`arXiv:2401.02775`).

Given an index carrier `α : Type u` and a step-branching assignment `c : List α → Set α`, we
define valid finite index sequences (`Papers.arxiv_2401_02775.IsDeGrootSeq`), the gadget vertex
type
(`Papers.arxiv_2401_02775.DeGrootVert`) with distinguished leaf `p`
(`Papers.arxiv_2401_02775.deGrootLeafP`) and adjacent
root `q` (`Papers.arxiv_2401_02775.deGrootRootQ`), and the undirected gadget graph
(`Papers.arxiv_2401_02775.deGrootGraph`). Every such gadget is a tree whose complement of `p`
induces a
connected subgraph, and under the distinct-positive-cardinal branching condition
(`Papers.arxiv_2401_02775.IsDeGrootBranching`) the gadget has `p` as its unique vertex of
neighborhood
cardinality `1`, is rigid, and is bimorphism-rigid.

Using transfinite aleph cardinals and well-ordered recursion in `Type u` with zero universe bump,
we then construct both single gadgets of arbitrarily large branching cardinality
(`Papers.arxiv_2401_02775.GadgetCarrier`, `Papers.arxiv_2401_02775.gadgetBranching`) and indexed
families of pairwise
non-isomorphic, pairwise distinct-cardinality, rigid and bimorphism-rigid tree gadgets
(`Papers.arxiv_2401_02775.deGrootFamilyGraph`) above any cardinal threshold `κ₀ : Cardinal.{u}`
over any index
type `I : Type u`, culminating in de Groot's cardinal family theorem
(`Papers.arxiv_2401_02775.exists_family_rigid_simpleGraph`).

## Main declarations

- **General de Groot tree gadgets**:
  `Papers.arxiv_2401_02775.IsDeGrootSeq`, `Papers.arxiv_2401_02775.isDeGrootSeq_nil`,
  `Papers.arxiv_2401_02775.isDeGrootSeq_snoc_iff`,
  `Papers.arxiv_2401_02775.isDeGrootSeq_singleton_iff`,
  `Papers.arxiv_2401_02775.DeGrootVert`, `Papers.arxiv_2401_02775.deGrootLeafP`,
  `Papers.arxiv_2401_02775.deGrootRootQ`,
  `Papers.arxiv_2401_02775.deGrootStepVert`, `Papers.arxiv_2401_02775.deGrootLeafP_ne_rootQ`,
  `Papers.arxiv_2401_02775.deGrootRootQ_ne_leafP`,
  `Papers.arxiv_2401_02775.deGrootStepVert_ne_leafP`,
  `Papers.arxiv_2401_02775.deGrootLeafP_ne_stepVert`,
  `Papers.arxiv_2401_02775.deGrootStepVert_nil`,
  `Papers.arxiv_2401_02775.deGrootStepVert_injective`, `Papers.arxiv_2401_02775.DeGrootStep`,
  `Papers.arxiv_2401_02775.deGrootGraph`,
  `Papers.arxiv_2401_02775.deGrootGraph_adj_leafP_iff`,
  `Papers.arxiv_2401_02775.deGrootGraph_adj_iff_leafP`,
  `Papers.arxiv_2401_02775.deGrootGraph_adj_leafP_rootQ`,
  `Papers.arxiv_2401_02775.neighborSet_deGrootLeafP`,
  `Papers.arxiv_2401_02775.neighborSetDeGrootRootQEquiv`,
  `Papers.arxiv_2401_02775.card_neighborSet_deGrootLeafP`,
  `Papers.arxiv_2401_02775.card_neighborSet_deGrootRootQ`,
  `Papers.arxiv_2401_02775.card_neighborSet_deGrootStepVert`,
  `Papers.arxiv_2401_02775.connected_induce_compl_deGrootLeafP`,
  `Papers.arxiv_2401_02775.connected_deGrootGraph`,
  `Papers.arxiv_2401_02775.isAcyclic_deGrootGraph`,
  `Papers.arxiv_2401_02775.isTree_deGrootGraph`.
- **Branching validity, rigidity, sharpness, and bimorphism equivalence**:
  `Papers.arxiv_2401_02775.one_add_card_eq_one_add_card_iff`,
  `Papers.arxiv_2401_02775.IsDeGrootBranching`,
  `Papers.arxiv_2401_02775.isDeGrootBranching_iff`,
  `Papers.arxiv_2401_02775.IsDeGrootBranching.card_nil_pos`,
  `Papers.arxiv_2401_02775.IsDeGrootBranching.card_pos`,
  `Papers.arxiv_2401_02775.IsDeGrootBranching.card_ne_of_length_eq`,
  `Papers.arxiv_2401_02775.IsDeGrootBranching.card_ne_nil`,
  `Papers.arxiv_2401_02775.card_neighborSet_deGrootGraph_eq_one_iff`,
  `Papers.arxiv_2401_02775.isRigid_deGrootGraph`,
  `Papers.arxiv_2401_02775.deGrootGraphBiHomEquivIso`,
  `Papers.arxiv_2401_02775.deGrootGraph_bimorphismEquiv_iff_nonempty_iso`,
  `Papers.arxiv_2401_02775.isBimorphismRigid_deGrootGraph`,
  `Papers.arxiv_2401_02775.not_exists_injective_hom_deGrootGraph_of_card_ne`,
  `Papers.arxiv_2401_02775.not_isDeGrootBranching_empty`,
  `Papers.arxiv_2401_02775.not_isRigid_deGrootGraph_empty`,
  `Papers.arxiv_2401_02775.not_isBimorphismRigid_deGrootGraph_empty`.
- **Explicit transfinite gadgets and indexed gadget families in `Type u`**:
  `Papers.arxiv_2401_02775.GadgetCarrier`, `Papers.arxiv_2401_02775.gadgetBranching`,
  `Papers.arxiv_2401_02775.isDeGrootBranching_gadgetBranching`,
  `Papers.arxiv_2401_02775.lt_card_gadgetBranching`,
  `Papers.arxiv_2401_02775.lt_card_neighborSet_gadgetBranching_of_ne_leafP`,
  `Papers.arxiv_2401_02775.lt_card_deGrootVert_compl_leafP_gadgetBranching`,
  `Papers.arxiv_2401_02775.lt_card_deGrootVert_gadgetBranching`,
  `Papers.arxiv_2401_02775.deGrootFamilyBound`,
  `Papers.arxiv_2401_02775.deGrootFamilyBound_eq`,
  `Papers.arxiv_2401_02775.le_deGrootFamilyBound`,
  `Papers.arxiv_2401_02775.DeGrootFamilyCarrier`,
  `Papers.arxiv_2401_02775.deGrootFamilyBranching`,
  `Papers.arxiv_2401_02775.DeGrootFamilyVert`, `Papers.arxiv_2401_02775.deGrootFamilyGraph`,
  `Papers.arxiv_2401_02775.deGrootFamilyLeafP`, `Papers.arxiv_2401_02775.deGrootFamilyRootQ`,
  `Papers.arxiv_2401_02775.isDeGrootBranching_deGrootFamilyBranching`,
  `Papers.arxiv_2401_02775.isTree_deGrootFamilyGraph`,
  `Papers.arxiv_2401_02775.connected_deGrootFamilyGraph`,
  `Papers.arxiv_2401_02775.isAcyclic_deGrootFamilyGraph`,
  `Papers.arxiv_2401_02775.isRigid_deGrootFamilyGraph`,
  `Papers.arxiv_2401_02775.isBimorphismRigid_deGrootFamilyGraph`,
  `Papers.arxiv_2401_02775.aut_deGrootFamilyGraph_apply`,
  `Papers.arxiv_2401_02775.biHom_deGrootFamilyGraph_self_apply`,
  `Papers.arxiv_2401_02775.bimorphism_deGrootFamilyGraph_apply`,
  `Papers.arxiv_2401_02775.connected_induce_compl_deGrootFamilyLeafP`,
  `Papers.arxiv_2401_02775.deGrootFamilyLeafP_ne_rootQ`,
  `Papers.arxiv_2401_02775.deGrootFamilyRootQ_ne_leafP`,
  `Papers.arxiv_2401_02775.deGrootFamilyGraph_adj_leafP_rootQ`,
  `Papers.arxiv_2401_02775.deGrootFamilyGraph_adj_leafP_iff`,
  `Papers.arxiv_2401_02775.deGrootFamilyGraph_adj_iff_leafP`,
  `Papers.arxiv_2401_02775.neighborSet_deGrootFamilyLeafP`,
  `Papers.arxiv_2401_02775.card_neighborSet_deGrootFamilyLeafP`,
  `Papers.arxiv_2401_02775.card_neighborSet_deGrootFamilyGraph_eq_one_iff`,
  `Papers.arxiv_2401_02775.lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP`,
  `Papers.arxiv_2401_02775.bound_lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP`,
  `Papers.arxiv_2401_02775.aleph0_lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP`,
  `Papers.arxiv_2401_02775.infinite_neighborSet_deGrootFamilyGraph_of_ne_leafP`,
  `Papers.arxiv_2401_02775.lt_card_neighborSet_deGrootFamilyRootQ`,
  `Papers.arxiv_2401_02775.lt_card_deGrootFamilyVert_compl_leafP`,
  `Papers.arxiv_2401_02775.lt_card_deGrootFamilyVert`,
  `Papers.arxiv_2401_02775.bound_lt_card_deGrootFamilyVert`,
  `Papers.arxiv_2401_02775.card_deGrootFamilyVert_lt_of_wellOrderingRel`,
  `Papers.arxiv_2401_02775.card_deGrootFamilyVert_injective`,
  `Papers.arxiv_2401_02775.card_deGrootFamilyVert_eq_iff`,
  `Papers.arxiv_2401_02775.wellOrderingRel_or_eq_of_injective_deGrootFamilyVert`,
  `Papers.arxiv_2401_02775.eq_of_biHom_deGrootFamilyGraph`,
  `Papers.arxiv_2401_02775.eq_of_iso_deGrootFamilyGraph`,
  `Papers.arxiv_2401_02775.nonempty_iso_deGrootFamilyGraph_iff`,
  `Papers.arxiv_2401_02775.bimorphismEquiv_deGrootFamilyGraph_iff`,
  `Papers.arxiv_2401_02775.nonempty_biHom_deGrootFamilyGraph_iff`,
  `Papers.arxiv_2401_02775.not_exists_injective_hom_deGrootFamilyGraph_of_ne`,
  `Papers.arxiv_2401_02775.exists_family_rigid_simpleGraph`.

## Source correspondence

Corresponds to `main.tex` (lines 356–545):
- `\label{brigid}` (lines 362–379) and structural properties (lines 381, 512):
  `Papers.arxiv_2401_02775.IsDeGrootSeq`, `Papers.arxiv_2401_02775.DeGrootVert`,
  `Papers.arxiv_2401_02775.deGrootLeafP`,
  `Papers.arxiv_2401_02775.deGrootRootQ`, `Papers.arxiv_2401_02775.deGrootGraph`,
  `Papers.arxiv_2401_02775.IsDeGrootBranching`,
  `Papers.arxiv_2401_02775.card_neighborSet_deGrootGraph_eq_one_iff`,
  `Papers.arxiv_2401_02775.isTree_deGrootGraph`,
  `Papers.arxiv_2401_02775.isRigid_deGrootGraph`,
  `Papers.arxiv_2401_02775.exists_family_rigid_simpleGraph`.
- `\label{nonbieq}` (lines 516–529):
  - Part (a): `Papers.arxiv_2401_02775.deGrootGraph_bimorphismEquiv_iff_nonempty_iso`,
    `Papers.arxiv_2401_02775.bimorphismEquiv_deGrootFamilyGraph_iff`,
    `Papers.arxiv_2401_02775.isBimorphismRigid_deGrootGraph`,
    `Papers.arxiv_2401_02775.isBimorphismRigid_deGrootFamilyGraph`.
  - Part (b): `SimpleGraph.not_exists_injective_hom_of_card_ne` (from
    `PaperLib.Combinatorics.Papers.arxiv_2401_02775.Bimorphism`),
    `Papers.arxiv_2401_02775.not_exists_injective_hom_deGrootGraph_of_card_ne`,
    `Papers.arxiv_2401_02775.not_exists_injective_hom_deGrootFamilyGraph_of_ne`.
- Unlabelled tree bimorphism remark (line 532): `SimpleGraph.IsTree.bimorphismMulEquivAut` (from
  `PaperLib.Combinatorics.Papers.arxiv_2401_02775.Bimorphism`).
- Indexed large-cardinal gadget family for `\label{cayley}` (line 540):
  `Papers.arxiv_2401_02775.deGrootFamilyGraph`, `Papers.arxiv_2401_02775.deGrootFamilyLeafP`,
  `Papers.arxiv_2401_02775.deGrootFamilyRootQ`,
  `Papers.arxiv_2401_02775.lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP`,
  `Papers.arxiv_2401_02775.card_deGrootFamilyVert_injective`,
  `Papers.arxiv_2401_02775.nonempty_iso_deGrootFamilyGraph_iff`.

## Formalization Notes

None.-/

public section

universe u

namespace Papers.arxiv_2401_02775

open SimpleGraph

open Cardinal

/-! ### 1. General de Groot Tree Gadgets -/

section GeneralGadget

variable {α β : Type u}

/-- Valid finite index sequences for a step-branching assignment `c : List α → Set α`: the empty
sequence `[]` represents the root `q`, and `s ++ [a]` is valid whenever `s` is valid and
`a ∈ c s`. -/
inductive IsDeGrootSeq (c : List α → Set α) : List α → Prop
  | nil : IsDeGrootSeq c []
  | snoc {s : List α} {a : α} : IsDeGrootSeq c s → a ∈ c s → IsDeGrootSeq c (s ++ [a])

@[simp] theorem isDeGrootSeq_nil (c : List α → Set α) : IsDeGrootSeq c [] := .nil

private lemma snoc_eq_snoc_iff {s₁ s₂ : List α} {a₁ a₂ : α} :
    s₁ ++ [a₁] = s₂ ++ [a₂] ↔ s₁ = s₂ ∧ a₁ = a₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, ha⟩ ↦ by rw [hs, ha]⟩
  have hlen : s₁.length = s₂.length := by
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    omega
  obtain ⟨rfl, hlast⟩ := List.append_inj h hlen
  exact ⟨rfl, (List.cons.inj hlast).1⟩

private lemma IsDeGrootSeq.eq_nil_or_snoc {c : List α → Set α} {s : List α}
    (hs : IsDeGrootSeq c s) :
    s = [] ∨ ∃ (s₀ : List α) (a : α), IsDeGrootSeq c s₀ ∧ a ∈ c s₀ ∧ s = s₀ ++ [a] := by
  cases hs with
  | nil => exact Or.inl rfl
  | @snoc s₀ a hs₀ ha => exact Or.inr ⟨s₀, a, hs₀, ha, rfl⟩

/-- Appending `a` to `s` yields a valid de Groot sequence iff `s` is valid and `a ∈ c s`. -/
@[simp, grind =]
theorem isDeGrootSeq_snoc_iff {c : List α → Set α} {s : List α} {a : α} :
    IsDeGrootSeq c (s ++ [a]) ↔ IsDeGrootSeq c s ∧ a ∈ c s := by
  refine ⟨fun h ↦ ?_, fun ⟨hs, ha⟩ ↦ hs.snoc ha⟩
  rcases h.eq_nil_or_snoc with habs | ⟨s', a', hs', ha', heq⟩
  · have hlen := congrArg List.length habs
    simp at hlen
  · obtain ⟨rfl, rfl⟩ := snoc_eq_snoc_iff.mp heq
    exact ⟨hs', ha'⟩

/-- A singleton `[a]` is a valid de Groot sequence iff `a ∈ c []`. -/
@[simp, grind =]
theorem isDeGrootSeq_singleton_iff {c : List α → Set α} {a : α} :
    IsDeGrootSeq c [a] ↔ a ∈ c [] := by
  simpa using isDeGrootSeq_snoc_iff (c := c) (s := []) (a := a)

/-- Vertex type of de Groot's tree gadget for a branching assignment `c : List α → Set α`:
`Sum.inl PUnit.unit` is the distinguished degree-`1` leaf `p`, and `Sum.inr ⟨s, hs⟩` is the step
vertex `q_s` (with `s = []` giving the root `q`). -/
@[expose] def DeGrootVert (c : List α → Set α) : Type u :=
  PUnit.{u + 1} ⊕ {s : List α // IsDeGrootSeq c s}

/-- The distinguished degree-`1` leaf vertex `p` of `DeGrootVert c`. -/
@[expose] def deGrootLeafP (c : List α → Set α) : DeGrootVert c := Sum.inl PUnit.unit

lemma deGrootLeafP_def (c : List α → Set α) : deGrootLeafP c = Sum.inl PUnit.unit := rfl

/-- The distinguished root vertex `q` adjacent to `deGrootLeafP c` in `DeGrootVert c`. -/
@[expose] def deGrootRootQ (c : List α → Set α) : DeGrootVert c := Sum.inr ⟨[], .nil⟩

lemma deGrootRootQ_def (c : List α → Set α) : deGrootRootQ c = Sum.inr ⟨[], .nil⟩ := rfl

/-- The vertex `q_s` corresponding to a valid sequence `s` in `DeGrootVert c`. -/
@[expose] def deGrootStepVert (c : List α → Set α) (s : List α) (hs : IsDeGrootSeq c s) :
    DeGrootVert c :=
  Sum.inr ⟨s, hs⟩

lemma deGrootStepVert_def (c : List α → Set α) (s : List α) (hs : IsDeGrootSeq c s) :
    deGrootStepVert c s hs = Sum.inr ⟨s, hs⟩ := rfl

private lemma deGrootVert_cases {c : List α → Set α} {motive : DeGrootVert c → Prop}
    (hP : motive (deGrootLeafP c))
    (hStep : ∀ (s : List α) (hs : IsDeGrootSeq c s), motive (deGrootStepVert c s hs))
    (v : DeGrootVert c) : motive v := by
  rcases v with ⟨⟩ | ⟨s, hs⟩
  · exact hP
  · exact hStep s hs

/-- `DeGrootVert c` is nonempty, inhabited by `deGrootLeafP c`. -/
instance instNonemptyDeGrootVert (c : List α → Set α) : Nonempty (DeGrootVert c) :=
  ⟨deGrootLeafP c⟩

@[simp] theorem deGrootLeafP_ne_rootQ (c : List α → Set α) : deGrootLeafP c ≠ deGrootRootQ c := by
  rintro ⟨⟩

@[simp] theorem deGrootRootQ_ne_leafP (c : List α → Set α) : deGrootRootQ c ≠ deGrootLeafP c := by
  rintro ⟨⟩

@[simp] theorem deGrootStepVert_ne_leafP (c : List α → Set α) (s : List α)
    (hs : IsDeGrootSeq c s) : deGrootStepVert c s hs ≠ deGrootLeafP c := by
  rintro ⟨⟩

@[simp] theorem deGrootLeafP_ne_stepVert (c : List α → Set α) (s : List α)
    (hs : IsDeGrootSeq c s) : deGrootLeafP c ≠ deGrootStepVert c s hs := by
  rintro ⟨⟩

@[simp, grind =] theorem deGrootStepVert_nil (c : List α → Set α) :
    deGrootStepVert c [] .nil = deGrootRootQ c := rfl

/-- Two step vertices `deGrootStepVert c s₁ hs₁` and `deGrootStepVert c s₂ hs₂` are equal iff
their underlying sequences `s₁` and `s₂` are equal. -/
@[simp, grind =]
theorem deGrootStepVert_injective {c : List α → Set α} {s₁ s₂ : List α}
    {hs₁ : IsDeGrootSeq c s₁} {hs₂ : IsDeGrootSeq c s₂} :
    deGrootStepVert c s₁ hs₁ = deGrootStepVert c s₂ hs₂ ↔ s₁ = s₂ :=
  ⟨fun h ↦ congrArg Subtype.val (Sum.inr.inj h), fun h ↦ by subst h; rfl⟩

/-- Directed parent-to-child step relation in `DeGrootVert c`: from `p` to `q`, and from `q_s` to
`q_{s ++ [a]}` for each `a ∈ c s`. -/
@[expose] def DeGrootStep (c : List α → Set α) : DeGrootVert c → DeGrootVert c → Prop
  | .inl _, .inr ⟨s, _⟩ => s = []
  | .inr ⟨s, _⟩, .inr ⟨t, _⟩ => ∃ a ∈ c s, t = s ++ [a]
  | _, .inl _ => False

@[simp, grind =] lemma deGrootStep_leafP_stepVert (c : List α → Set α) (s : List α)
    (hs : IsDeGrootSeq c s) :
    DeGrootStep c (deGrootLeafP c) (deGrootStepVert c s hs) ↔ s = [] := Iff.rfl

@[simp, grind =] lemma deGrootStep_stepVert_stepVert (c : List α → Set α) (s t : List α)
    (hs : IsDeGrootSeq c s) (ht : IsDeGrootSeq c t) :
    DeGrootStep c (deGrootStepVert c s hs) (deGrootStepVert c t ht) ↔
      ∃ a ∈ c s, t = s ++ [a] := Iff.rfl

@[simp] lemma not_deGrootStep_leafP (c : List α → Set α) (v : DeGrootVert c) :
    ¬ DeGrootStep c v (deGrootLeafP c) := by
  induction v using deGrootVert_cases <;> exact id

private def deGrootDepth {c : List α → Set α} : DeGrootVert c → ℕ
  | .inl _ => 0
  | .inr ⟨s, _⟩ => s.length + 1

private lemma deGrootDepth_eq_succ_of_step {c : List α → Set α} {u v : DeGrootVert c} :
    DeGrootStep c u v → deGrootDepth v = deGrootDepth u + 1 := by
  induction u using deGrootVert_cases <;> induction v using deGrootVert_cases
  · exact False.elim
  · intro h
    rw [deGrootStep_leafP_stepVert] at h
    simp [deGrootStepVert, deGrootLeafP, deGrootDepth, h]
  · exact False.elim
  · rintro ⟨a, _, heq⟩
    simp [deGrootStepVert, deGrootDepth, heq]

private lemma deGrootStep_left_unique {c : List α → Set α} {u₁ u₂ v : DeGrootVert c} :
    DeGrootStep c u₁ v → DeGrootStep c u₂ v → u₁ = u₂ := by
  induction v using deGrootVert_cases with
  | hP =>
    exact fun h₁ ↦ False.elim (not_deGrootStep_leafP c u₁ h₁)
  | hStep t ht =>
    induction u₁ using deGrootVert_cases <;> induction u₂ using deGrootVert_cases
    · exact fun _ _ ↦ rfl
    · intro h₁ h₂
      rw [deGrootStep_leafP_stepVert] at h₁
      rcases h₂ with ⟨_, _, habs⟩
      have hlen := congrArg List.length (h₁.symm.trans habs)
      simp at hlen
    · intro h₁ h₂
      rw [deGrootStep_leafP_stepVert] at h₂
      rcases h₁ with ⟨_, _, habs⟩
      have hlen := congrArg List.length (h₂.symm.trans habs)
      simp at hlen
    · rintro ⟨_, _, h₁⟩ ⟨_, _, h₂⟩
      obtain ⟨rfl, _⟩ := snoc_eq_snoc_iff.mp (h₁.symm.trans h₂)
      rfl

/-- De Groot's countably-stepped undirected tree gadget associated with a step-branching
assignment `c : List α → Set α`, formed by symmetrizing `DeGrootStep c`. -/
@[expose] def deGrootGraph (c : List α → Set α) : SimpleGraph (DeGrootVert c) where
  Adj u v := DeGrootStep c u v ∨ DeGrootStep c v u
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with h | h <;>
      · have hd := deGrootDepth_eq_succ_of_step h
        omega⟩

lemma deGrootGraph_def (c : List α → Set α) (u v : DeGrootVert c) :
    (deGrootGraph c).Adj u v = (DeGrootStep c u v ∨ DeGrootStep c v u) := rfl

@[grind =] lemma deGrootGraph_adj (c : List α → Set α) (u v : DeGrootVert c) :
    (deGrootGraph c).Adj u v ↔ DeGrootStep c u v ∨ DeGrootStep c v u := Iff.rfl

/-- In `deGrootGraph c`, the leaf `deGrootLeafP c` is adjacent to `v` iff `v = deGrootRootQ c`. -/
@[simp, grind =]
theorem deGrootGraph_adj_leafP_iff (c : List α → Set α) (v : DeGrootVert c) :
    (deGrootGraph c).Adj (deGrootLeafP c) v ↔ v = deGrootRootQ c := by
  induction v using deGrootVert_cases with
  | hP => simp
  | hStep s hs =>
    simp only [deGrootGraph_adj, deGrootStep_leafP_stepVert, not_deGrootStep_leafP, or_false,
      ← deGrootStepVert_nil, deGrootStepVert_injective]

/-- Symmetric adjacency characterization for `deGrootLeafP c`. -/
@[simp, grind =]
theorem deGrootGraph_adj_iff_leafP (c : List α → Set α) (v : DeGrootVert c) :
    (deGrootGraph c).Adj v (deGrootLeafP c) ↔ v = deGrootRootQ c := by
  rw [adj_comm, deGrootGraph_adj_leafP_iff]

/-- `deGrootLeafP c` and `deGrootRootQ c` are adjacent in `deGrootGraph c`. -/
theorem deGrootGraph_adj_leafP_rootQ (c : List α → Set α) :
    (deGrootGraph c).Adj (deGrootLeafP c) (deGrootRootQ c) :=
  (deGrootGraph_adj_leafP_iff c _).mpr rfl

/-- The neighborhood of `deGrootLeafP c` in `deGrootGraph c` is the singleton `{deGrootRootQ c}`. -/
@[simp, grind =]
theorem neighborSet_deGrootLeafP (c : List α → Set α) :
    (deGrootGraph c).neighborSet (deGrootLeafP c) = {deGrootRootQ c} := by
  ext v
  simp [mem_neighborSet]

/-- The neighborhood of `deGrootLeafP c` in `deGrootGraph c` has cardinality `1`. -/
@[grind =]
theorem card_neighborSet_deGrootLeafP (c : List α → Set α) :
    #((deGrootGraph c).neighborSet (deGrootLeafP c)) = 1 := by
  rw [neighborSet_deGrootLeafP, Cardinal.mk_singleton]

/-- Explicit equivalence between the neighborhood of `deGrootRootQ c` in `deGrootGraph c` and
`PUnit.{u + 1} ⊕ c []`, sending `deGrootLeafP c` to `Sum.inl PUnit.unit` and each child `q_{[a]}`
to `Sum.inr ⟨a, ha⟩`. -/
noncomputable def neighborSetDeGrootRootQEquiv (c : List α → Set α) :
    (deGrootGraph c).neighborSet (deGrootRootQ c) ≃ PUnit.{u + 1} ⊕ c [] :=
  (Equiv.ofBijective
    (fun x : PUnit.{u + 1} ⊕ c [] ↦
      match x with
      | .inl _ => ⟨deGrootLeafP c, (deGrootGraph_adj_iff_leafP c _).mpr rfl⟩
      | .inr ⟨a, ha⟩ =>
        ⟨deGrootStepVert c [a] (IsDeGrootSeq.nil.snoc ha), Or.inl ⟨a, ha, rfl⟩⟩)
    ⟨by
      rintro (⟨⟩ | ⟨a₁, ha₁⟩) (⟨⟩ | ⟨a₂, ha₂⟩) h
      · rfl
      · exact False.elim (deGrootLeafP_ne_stepVert c _ _ (congrArg Subtype.val h))
      · exact False.elim (deGrootStepVert_ne_leafP c _ _ (congrArg Subtype.val h))
      · have hs : [a₁] = [a₂] := deGrootStepVert_injective.mp (congrArg Subtype.val h)
        exact congrArg Sum.inr (Subtype.ext (List.cons.inj hs).1),
     by
      rintro ⟨v, hv⟩
      rw [mem_neighborSet] at hv
      induction v using deGrootVert_cases with
      | hP => exact ⟨.inl PUnit.unit, rfl⟩
      | hStep s hs =>
        rw [← deGrootStepVert_nil, deGrootGraph_adj, deGrootStep_stepVert_stepVert,
          deGrootStep_stepVert_stepVert] at hv
        rcases hv with ⟨a, ha, rfl⟩ | ⟨a, _, habs⟩
        · exact ⟨.inr ⟨a, ha⟩, rfl⟩
        · have hlen := congrArg List.length habs
          simp at hlen⟩).symm

/-- The neighborhood of `deGrootRootQ c` in `deGrootGraph c` has cardinality `1 + #(c [])`. -/
theorem card_neighborSet_deGrootRootQ (c : List α → Set α) :
    #((deGrootGraph c).neighborSet (deGrootRootQ c)) = 1 + #(c []) := by
  rw [Cardinal.mk_congr (neighborSetDeGrootRootQEquiv c), Cardinal.mk_sum, Cardinal.mk_punit,
    Cardinal.lift_one, Cardinal.lift_id]

private noncomputable def neighborSetDeGrootSnocEquiv (c : List α → Set α) {s₀ : List α} {b : α}
    (hs₀ : IsDeGrootSeq c s₀) (hb : b ∈ c s₀) :
    (deGrootGraph c).neighborSet (deGrootStepVert c (s₀ ++ [b]) (hs₀.snoc hb)) ≃
      PUnit.{u + 1} ⊕ c (s₀ ++ [b]) :=
  (Equiv.ofBijective
    (fun x : PUnit.{u + 1} ⊕ c (s₀ ++ [b]) ↦
      match x with
      | .inl _ => ⟨deGrootStepVert c s₀ hs₀, Or.inr ⟨b, hb, rfl⟩⟩
      | .inr ⟨a, ha⟩ =>
        ⟨deGrootStepVert c ((s₀ ++ [b]) ++ [a]) ((hs₀.snoc hb).snoc ha),
          Or.inl ⟨a, ha, rfl⟩⟩)
    ⟨by
      rintro (⟨⟩ | ⟨a₁, ha₁⟩) (⟨⟩ | ⟨a₂, ha₂⟩) h
      · rfl
      · exfalso
        have hlen := congrArg List.length (deGrootStepVert_injective.mp (congrArg Subtype.val h))
        simp at hlen
      · exfalso
        have hlen := congrArg List.length (deGrootStepVert_injective.mp (congrArg Subtype.val h))
        simp at hlen
      · obtain ⟨_, rfl⟩ :=
          snoc_eq_snoc_iff.mp (deGrootStepVert_injective.mp (congrArg Subtype.val h))
        rfl,
     by
      rintro ⟨v, hv⟩
      rw [mem_neighborSet] at hv
      induction v using deGrootVert_cases with
      | hP =>
        rw [deGrootGraph_adj_iff_leafP, ← deGrootStepVert_nil, deGrootStepVert_injective] at hv
        have hlen := congrArg List.length hv
        simp at hlen
      | hStep t ht =>
        rw [deGrootGraph_adj, deGrootStep_stepVert_stepVert,
          deGrootStep_stepVert_stepVert] at hv
        rcases hv with ⟨a, ha, rfl⟩ | ⟨b', _, heq⟩
        · exact ⟨.inr ⟨a, ha⟩, rfl⟩
        · obtain ⟨rfl, rfl⟩ := snoc_eq_snoc_iff.mp heq.symm
          exact ⟨.inl PUnit.unit, rfl⟩⟩).symm

/-- Every step vertex `deGrootStepVert c s hs` in `deGrootGraph c` (including `s = []`) has
neighborhood cardinality `1 + #(c s)`. -/
theorem card_neighborSet_deGrootStepVert (c : List α → Set α) (s : List α)
    (hs : IsDeGrootSeq c s) :
    #((deGrootGraph c).neighborSet (deGrootStepVert c s hs)) = 1 + #(c s) := by
  cases hs with
  | nil => exact card_neighborSet_deGrootRootQ c
  | snoc hs₀ hb =>
    rw [Cardinal.mk_congr (neighborSetDeGrootSnocEquiv c hs₀ hb), Cardinal.mk_sum,
      Cardinal.mk_punit, Cardinal.lift_one, Cardinal.lift_id]

private lemma reachable_induce_compl_leafP_rootQ (c : List α → Set α) (s : List α)
    (hs : IsDeGrootSeq c s) :
    ((deGrootGraph c).induce {v : DeGrootVert c | v ≠ deGrootLeafP c}).Reachable
      ⟨deGrootRootQ c, deGrootRootQ_ne_leafP c⟩
      ⟨deGrootStepVert c s hs, deGrootStepVert_ne_leafP c s hs⟩ := by
  induction hs with
  | nil => exact Reachable.rfl
  | @snoc s₀ a hs₀ ha ih =>
    refine ih.trans (Adj.reachable ?_)
    rw [induce_adj]
    exact Or.inl ⟨a, ha, rfl⟩

/-- Deleting `deGrootLeafP c` from `deGrootGraph c` yields a connected induced subgraph on
`{v : DeGrootVert c | v ≠ deGrootLeafP c}`. -/
theorem connected_induce_compl_deGrootLeafP (c : List α → Set α) :
    ((deGrootGraph c).induce {v : DeGrootVert c | v ≠ deGrootLeafP c}).Connected where
  preconnected := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    induction u using deGrootVert_cases with
    | hP => exact False.elim (hu rfl)
    | hStep s₁ hs₁ =>
      induction v using deGrootVert_cases with
      | hP => exact False.elim (hv rfl)
      | hStep s₂ hs₂ =>
        exact (reachable_induce_compl_leafP_rootQ c s₁ hs₁).symm.trans
          (reachable_induce_compl_leafP_rootQ c s₂ hs₂)
  nonempty := ⟨⟨deGrootRootQ c, deGrootRootQ_ne_leafP c⟩⟩

private lemma reachable_deGrootRootQ (c : List α → Set α) (s : List α) (hs : IsDeGrootSeq c s) :
    (deGrootGraph c).Reachable (deGrootRootQ c) (deGrootStepVert c s hs) := by
  induction hs with
  | nil => exact Reachable.rfl
  | @snoc s₀ a hs₀ ha ih => exact ih.trans (Adj.reachable (Or.inl ⟨a, ha, rfl⟩))

private lemma reachable_deGrootLeafP (c : List α → Set α) (v : DeGrootVert c) :
    (deGrootGraph c).Reachable (deGrootLeafP c) v := by
  induction v using deGrootVert_cases with
  | hP => exact Reachable.rfl
  | hStep s hs =>
    exact (deGrootGraph_adj_leafP_rootQ c).reachable.trans (reachable_deGrootRootQ c s hs)

/-- `deGrootGraph c` is connected for every branching assignment `c : List α → Set α`. -/
theorem connected_deGrootGraph (c : List α → Set α) : (deGrootGraph c).Connected where
  preconnected u v := (reachable_deGrootLeafP c u).symm.trans (reachable_deGrootLeafP c v)
  nonempty := ⟨deGrootLeafP c⟩

/-- `deGrootGraph c` is acyclic for every branching assignment `c : List α → Set α`. -/
theorem isAcyclic_deGrootGraph (c : List α → Set α) : (deGrootGraph c).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq deGrootDepth fun v u w hvu hvw hu hw ↦ ?_
  have hstep_u : DeGrootStep c u v := by
    rcases hvu with h | h
    · have hd := deGrootDepth_eq_succ_of_step h; omega
    · exact h
  have hstep_w : DeGrootStep c w v := by
    rcases hvw with h | h
    · have hd := deGrootDepth_eq_succ_of_step h; omega
    · exact h
  exact deGrootStep_left_unique hstep_u hstep_w

/-- `deGrootGraph c` is a tree for every branching assignment `c : List α → Set α`. -/
theorem isTree_deGrootGraph (c : List α → Set α) : (deGrootGraph c).IsTree :=
  ⟨connected_deGrootGraph c, isAcyclic_deGrootGraph c⟩

end GeneralGadget

/-! ### 2. Branching Validity, Rigidity, Sharpness, and Bimorphism Equivalence -/

section RigidityAndBimorphism

variable {α β : Type u}

/-- Adding `1` on the left of a cardinal is injective (`1 + κ = 1 + μ ↔ κ = μ`). -/
theorem one_add_card_eq_one_add_card_iff {κ μ : Cardinal.{u}} :
    1 + κ = 1 + μ ↔ κ = μ :=
  ⟨fun h ↦ Cardinal.eq_of_add_eq_add_left h Cardinal.one_lt_aleph0, fun h ↦ h ▸ rfl⟩

/-- Validity predicate for de Groot's branching construction:
1. Every valid sequence `s` has a positive cardinal of children `0 < #(c s)` (so Step 1 has
   `0 < #(c [])` and no branch terminates at finite depth);
2. Distinct valid sequences of the same length receive distinct branching cardinals;
3. Every nonempty valid sequence receives a branching cardinal distinct from `#(c [])`. -/
@[expose] def IsDeGrootBranching (c : List α → Set α) : Prop :=
  (∀ s, IsDeGrootSeq c s → 0 < #(c s)) ∧
    (∀ ⦃s₁ s₂⦄, IsDeGrootSeq c s₁ → IsDeGrootSeq c s₂ →
      s₁.length = s₂.length → s₁ ≠ s₂ → #(c s₁) ≠ #(c s₂)) ∧
    (∀ ⦃s⦄, IsDeGrootSeq c s → s ≠ [] → #(c s) ≠ #(c []))

lemma isDeGrootBranching_def (c : List α → Set α) :
    IsDeGrootBranching c =
      ((∀ s, IsDeGrootSeq c s → 0 < #(c s)) ∧
        (∀ ⦃s₁ s₂⦄, IsDeGrootSeq c s₁ → IsDeGrootSeq c s₂ →
          s₁.length = s₂.length → s₁ ≠ s₂ → #(c s₁) ≠ #(c s₂)) ∧
        (∀ ⦃s⦄, IsDeGrootSeq c s → s ≠ [] → #(c s) ≠ #(c []))) := rfl

@[grind =]
theorem isDeGrootBranching_iff (c : List α → Set α) :
    IsDeGrootBranching c ↔
      (∀ s, IsDeGrootSeq c s → 0 < #(c s)) ∧
        (∀ ⦃s₁ s₂⦄, IsDeGrootSeq c s₁ → IsDeGrootSeq c s₂ →
          s₁.length = s₂.length → s₁ ≠ s₂ → #(c s₁) ≠ #(c s₂)) ∧
        (∀ ⦃s⦄, IsDeGrootSeq c s → s ≠ [] → #(c s) ≠ #(c [])) := Iff.rfl

/-- Under `IsDeGrootBranching c`, the root branching cardinal `#(c [])` is positive. -/
theorem IsDeGrootBranching.card_nil_pos {c : List α → Set α} (hc : IsDeGrootBranching c) :
    0 < #(c []) :=
  hc.1 [] .nil

/-- Under `IsDeGrootBranching c`, every valid sequence `s` has `0 < #(c s)`. -/
theorem IsDeGrootBranching.card_pos {c : List α → Set α} (hc : IsDeGrootBranching c)
    {s : List α} (hs : IsDeGrootSeq c s) : 0 < #(c s) :=
  hc.1 s hs

/-- Under `IsDeGrootBranching c`, distinct valid sequences of equal length have distinct
branching cardinals. -/
theorem IsDeGrootBranching.card_ne_of_length_eq {c : List α → Set α} (hc : IsDeGrootBranching c)
    {s₁ s₂ : List α} (hs₁ : IsDeGrootSeq c s₁) (hs₂ : IsDeGrootSeq c s₂)
    (hlen : s₁.length = s₂.length) (hne : s₁ ≠ s₂) : #(c s₁) ≠ #(c s₂) :=
  hc.2.1 hs₁ hs₂ hlen hne

/-- Under `IsDeGrootBranching c`, every nonempty valid sequence `s` satisfies `#(c s) ≠ #(c [])`. -/
theorem IsDeGrootBranching.card_ne_nil {c : List α → Set α} (hc : IsDeGrootBranching c)
    {s : List α} (hs : IsDeGrootSeq c s) (hne : s ≠ []) : #(c s) ≠ #(c []) :=
  hc.2.2 hs hne

/-- Under `IsDeGrootBranching c`, `deGrootLeafP c` is the unique vertex of `deGrootGraph c` whose
neighborhood has cardinality `1`. -/
@[grind =]
theorem card_neighborSet_deGrootGraph_eq_one_iff {c : List α → Set α} (hc : IsDeGrootBranching c)
    (v : DeGrootVert c) :
    #((deGrootGraph c).neighborSet v) = 1 ↔ v = deGrootLeafP c := by
  refine ⟨fun hcard ↦ ?_, fun hv ↦ hv ▸ card_neighborSet_deGrootLeafP c⟩
  induction v using deGrootVert_cases with
  | hP => rfl
  | hStep s hs =>
    exfalso
    rw [card_neighborSet_deGrootStepVert] at hcard
    have hzero : #(c s) = 0 :=
      one_add_card_eq_one_add_card_iff.mp (hcard.trans (add_zero 1).symm)
    exact (hc.card_pos hs).ne' hzero

private lemma aut_card_neighborSet_eq {V : Type u} {G : SimpleGraph V} (φ : G ≃g G) (v : V) :
    #(G.neighborSet (φ v)) = #(G.neighborSet v) :=
  le_antisymm ((φ.symm.toBiHom.card_neighborSet_le (φ v)).trans_eq (by simp))
    (φ.toBiHom.card_neighborSet_le v)

private lemma aut_deGrootGraph_fix {c : List α → Set α} (hc : IsDeGrootBranching c)
    (φ : deGrootGraph c ≃g deGrootGraph c) : ∀ v : DeGrootVert c, φ v = v := by
  have hp : φ (deGrootLeafP c) = deGrootLeafP c := by
    rw [← card_neighborSet_deGrootGraph_eq_one_iff hc, aut_card_neighborSet_eq,
      card_neighborSet_deGrootLeafP]
  have hq : φ (deGrootRootQ c) = deGrootRootQ c := by
    have hadj : (deGrootGraph c).Adj (φ (deGrootLeafP c)) (φ (deGrootRootQ c)) :=
      φ.map_adj_iff.mpr (deGrootGraph_adj_leafP_rootQ c)
    rwa [hp, deGrootGraph_adj_leafP_iff] at hadj
  have hstep : ∀ (n : ℕ) (s : List α) (hs : IsDeGrootSeq c s),
      s.length = n → φ (deGrootStepVert c s hs) = deGrootStepVert c s hs := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro s hs hlen
      rcases hs.eq_nil_or_snoc with rfl | ⟨s₀, a, hs₀, ha, rfl⟩
      · exact hq
      · have hlt₀ : s₀.length < n := by
          simp only [List.length_append, List.length_singleton] at hlen
          omega
        have hfix₀ : φ (deGrootStepVert c s₀ hs₀) = deGrootStepVert c s₀ hs₀ :=
          ih s₀.length hlt₀ s₀ hs₀ rfl
        have hadj : (deGrootGraph c).Adj (deGrootStepVert c s₀ hs₀)
            (φ (deGrootStepVert c (s₀ ++ [a]) (hs₀.snoc ha))) := by
          rw [← hfix₀]
          exact φ.map_adj_iff.mpr (Or.inl ⟨a, ha, rfl⟩)
        have hchild : ∃ (b : α) (hb : b ∈ c s₀),
            φ (deGrootStepVert c (s₀ ++ [a]) (hs₀.snoc ha)) =
              deGrootStepVert c (s₀ ++ [b]) (hs₀.snoc hb) := by
          generalize hw : φ (deGrootStepVert c (s₀ ++ [a]) (hs₀.snoc ha)) = w at hadj
          induction w using deGrootVert_cases with
          | hP =>
            exfalso
            exact deGrootStepVert_ne_leafP c _ _ (φ.injective (hw.trans hp.symm))
          | hStep t ht =>
            rw [deGrootGraph_adj, deGrootStep_stepVert_stepVert,
              deGrootStep_stepVert_stepVert] at hadj
            rcases hadj with ⟨b, hb, rfl⟩ | ⟨b, _, hparent⟩
            · exact ⟨b, hb, rfl⟩
            · exfalso
              have hlt_t : t.length < n := by
                rw [hparent, List.length_append, List.length_singleton] at hlt₀
                omega
              have hfix_t : φ (deGrootStepVert c t ht) = deGrootStepVert c t ht :=
                ih t.length hlt_t t ht rfl
              have hseq := deGrootStepVert_injective.mp (φ.injective (hw.trans hfix_t.symm))
              have hl := congrArg List.length hseq
              rw [hparent] at hl
              simp only [List.length_append, List.length_singleton] at hl
              omega
        obtain ⟨b, hb, hφ⟩ := hchild
        have hcard : #((deGrootGraph c).neighborSet
            (deGrootStepVert c (s₀ ++ [b]) (hs₀.snoc hb))) =
            #((deGrootGraph c).neighborSet
              (deGrootStepVert c (s₀ ++ [a]) (hs₀.snoc ha))) := by
          rw [← hφ, aut_card_neighborSet_eq]
        rw [card_neighborSet_deGrootStepVert, card_neighborSet_deGrootStepVert,
          one_add_card_eq_one_add_card_iff] at hcard
        have hab : s₀ ++ [a] = s₀ ++ [b] := by
          by_contra hne
          exact hc.card_ne_of_length_eq (hs₀.snoc ha) (hs₀.snoc hb)
            (by simp) hne hcard.symm
        obtain ⟨_, rfl⟩ := snoc_eq_snoc_iff.mp hab
        exact hφ
  intro v
  induction v using deGrootVert_cases with
  | hP => exact hp
  | hStep s hs => exact hstep s.length s hs rfl

/-- Under `IsDeGrootBranching c`, de Groot's tree gadget `deGrootGraph c` is rigid
(`Subsingleton (deGrootGraph c ≃g deGrootGraph c)`). -/
theorem isRigid_deGrootGraph {c : List α → Set α} (hc : IsDeGrootBranching c) :
    (deGrootGraph c).IsRigid :=
  (isRigid_iff_forall_eq_one _).mpr fun φ ↦ RelIso.ext (aut_deGrootGraph_fix hc φ)

/-- Bijective graph homomorphisms between any two de Groot gadgets `deGrootGraph c₁` and
`deGrootGraph c₂` coincide canonically with graph isomorphisms. -/
@[expose] def deGrootGraphBiHomEquivIso (c₁ : List α → Set α) (c₂ : List β → Set β) :
    (deGrootGraph c₁).BiHom (deGrootGraph c₂) ≃ (deGrootGraph c₁ ≃g deGrootGraph c₂) :=
  (isTree_deGrootGraph c₁).biHomEquivIso (isTree_deGrootGraph c₂)

@[simp, grind =] lemma deGrootGraphBiHomEquivIso_apply (c₁ : List α → Set α) (c₂ : List β → Set β)
    (α' : (deGrootGraph c₁).BiHom (deGrootGraph c₂)) (v : DeGrootVert c₁) :
    deGrootGraphBiHomEquivIso c₁ c₂ α' v = α' v := rfl

@[simp, grind =] lemma deGrootGraphBiHomEquivIso_symm_apply (c₁ : List α → Set α)
    (c₂ : List β → Set β) (φ : deGrootGraph c₁ ≃g deGrootGraph c₂) (v : DeGrootVert c₁) :
    (deGrootGraphBiHomEquivIso c₁ c₂).symm φ v = φ v := rfl

/-- Any two de Groot gadgets `deGrootGraph c₁` and `deGrootGraph c₂` are bimorphism-equivalent if
and only if they are isomorphic. -/
theorem deGrootGraph_bimorphismEquiv_iff_nonempty_iso (c₁ : List α → Set α)
    (c₂ : List β → Set β) :
    (deGrootGraph c₁).BimorphismEquiv (deGrootGraph c₂) ↔
      Nonempty (deGrootGraph c₁ ≃g deGrootGraph c₂) :=
  (isTree_deGrootGraph c₁).bimorphismEquiv_iff_nonempty_iso (isTree_deGrootGraph c₂)

/-- Under `IsDeGrootBranching c`, de Groot's tree gadget `deGrootGraph c` is bimorphism-rigid
(`Subsingleton (deGrootGraph c).Bimorphism`). -/
theorem isBimorphismRigid_deGrootGraph {c : List α → Set α} (hc : IsDeGrootBranching c) :
    (deGrootGraph c).IsBimorphismRigid :=
  (isTree_deGrootGraph c).isBimorphismRigid_iff_isRigid.mpr (isRigid_deGrootGraph hc)

/-- If two de Groot gadgets have distinct vertex cardinalities, there is no pair of mutual
injective graph homomorphisms between them. -/
theorem not_exists_injective_hom_deGrootGraph_of_card_ne {c₁ : List α → Set α}
    {c₂ : List β → Set β} (hne : #(DeGrootVert c₁) ≠ #(DeGrootVert c₂)) :
    ¬ ∃ (f : deGrootGraph c₁ →g deGrootGraph c₂) (g : deGrootGraph c₂ →g deGrootGraph c₁),
        Function.Injective f ∧ Function.Injective g :=
  not_exists_injective_hom_of_card_ne hne

/-- The empty branching assignment `fun _ ↦ ∅` fails `IsDeGrootBranching`. -/
theorem not_isDeGrootBranching_empty (α : Type u) :
    ¬ IsDeGrootBranching (fun _ : List α ↦ (∅ : Set α)) := by
  intro hc
  have hpos := hc.card_nil_pos
  simp at hpos

private def deGrootEmptySwapFun (α : Type u) :
    DeGrootVert (fun _ : List α ↦ (∅ : Set α)) →
      DeGrootVert (fun _ : List α ↦ (∅ : Set α))
  | .inl _ => deGrootRootQ _
  | .inr _ => deGrootLeafP _

private def deGrootEmptySwapIso (α : Type u) :
    deGrootGraph (fun _ : List α ↦ (∅ : Set α)) ≃g
      deGrootGraph (fun _ : List α ↦ (∅ : Set α)) where
  toFun := deGrootEmptySwapFun α
  invFun := deGrootEmptySwapFun α
  left_inv v := by
    induction v using deGrootVert_cases with
    | hP => rfl
    | hStep s hs =>
      rcases hs.eq_nil_or_snoc with rfl | ⟨_, _, _, ha, _⟩
      · rfl
      · exact False.elim ha
  right_inv v := by
    induction v using deGrootVert_cases with
    | hP => rfl
    | hStep s hs =>
      rcases hs.eq_nil_or_snoc with rfl | ⟨_, _, _, ha, _⟩
      · rfl
      · exact False.elim ha
  map_rel_iff' {u v} := by
    induction u using deGrootVert_cases <;> induction v using deGrootVert_cases
    · change (deGrootGraph _).Adj (deGrootRootQ _) (deGrootRootQ _) ↔
        (deGrootGraph _).Adj (deGrootLeafP _) (deGrootLeafP _)
      simp
    · rename_i s₂ hs₂
      rcases hs₂.eq_nil_or_snoc with rfl | ⟨_, _, _, ha, _⟩
      · change (deGrootGraph _).Adj (deGrootRootQ _) (deGrootLeafP _) ↔
          (deGrootGraph _).Adj (deGrootLeafP _) (deGrootRootQ _)
        exact ⟨Adj.symm, Adj.symm⟩
      · exact False.elim ha
    · rename_i s₁ hs₁
      rcases hs₁.eq_nil_or_snoc with rfl | ⟨_, _, _, ha, _⟩
      · change (deGrootGraph _).Adj (deGrootLeafP _) (deGrootRootQ _) ↔
          (deGrootGraph _).Adj (deGrootRootQ _) (deGrootLeafP _)
        exact ⟨Adj.symm, Adj.symm⟩
      · exact False.elim ha
    · rename_i s₁ hs₁ s₂ hs₂
      rcases hs₁.eq_nil_or_snoc with rfl | ⟨_, _, _, ha, _⟩
      · rcases hs₂.eq_nil_or_snoc with rfl | ⟨_, _, _, ha, _⟩
        · change (deGrootGraph _).Adj (deGrootLeafP _) (deGrootLeafP _) ↔
            (deGrootGraph _).Adj (deGrootRootQ _) (deGrootRootQ _)
          simp
        · exact False.elim ha
      · exact False.elim ha

/-- Without `IsDeGrootBranching`, the two-vertex tree `deGrootGraph (fun _ ↦ ∅)` admits an
automorphism swapping `deGrootLeafP` and `deGrootRootQ`, establishing sharpness of the branching
hypothesis in `isRigid_deGrootGraph`. -/
theorem not_isRigid_deGrootGraph_empty (α : Type u) :
    ¬ (deGrootGraph (fun _ : List α ↦ (∅ : Set α))).IsRigid := by
  rw [isRigid_iff_forall_eq_one]
  intro h
  have hp := DFunLike.congr_fun (h (deGrootEmptySwapIso α)) (deGrootLeafP _)
  exact deGrootRootQ_ne_leafP _ hp

/-- Without `IsDeGrootBranching`, `deGrootGraph (fun _ ↦ ∅)` is not bimorphism-rigid, establishing
sharpness of the branching hypothesis in `isBimorphismRigid_deGrootGraph`. -/
theorem not_isBimorphismRigid_deGrootGraph_empty (α : Type u) :
    ¬ (deGrootGraph (fun _ : List α ↦ (∅ : Set α))).IsBimorphismRigid := by
  rw [(isTree_deGrootGraph _).isBimorphismRigid_iff_isRigid]
  exact not_isRigid_deGrootGraph_empty α

end RigidityAndBimorphism

/-! ### 3. Explicit Transfinite Gadgets and Indexed Families in `Type u` -/

section TransfiniteGadgets

private noncomputable def gadgetBaseOrd (κ : Cardinal.{u}) : Ordinal.{u} :=
  (max κ ℵ₀).ord + 1

private lemma lt_aleph_gadgetBaseOrd (κ : Cardinal.{u}) :
    max κ ℵ₀ < Cardinal.aleph (gadgetBaseOrd κ) :=
  (Cardinal.le_aleph_ord (max κ ℵ₀)).trans_lt
    (Cardinal.aleph_lt_aleph.mpr (Order.lt_succ (max κ ℵ₀).ord))

private noncomputable def gadgetStage (κ : Cardinal.{u}) :
    ℕ → Σ L : Type u, (L → Cardinal.{u})
  | 0 => ⟨PUnit.{u + 1}, fun _ ↦ Cardinal.aleph (gadgetBaseOrd κ)⟩
  | n + 1 =>
    let L := (gadgetStage κ n).1
    let b := (gadgetStage κ n).2
    let L' : Type u := Σ x : L, (b x).out
    ⟨L', fun y ↦
      Cardinal.aleph ((gadgetBaseOrd κ + 1) + Ordinal.typein (WellOrderingRel (α := L')) y)⟩

private abbrev GadgetLevel (κ : Cardinal.{u}) (n : ℕ) : Type u := (gadgetStage κ n).1

private noncomputable abbrev gadgetCard (κ : Cardinal.{u}) (n : ℕ) :
    GadgetLevel κ n → Cardinal.{u} :=
  (gadgetStage κ n).2

private lemma gadgetBaseOrd_lt_step (κ : Cardinal.{u}) (n : ℕ) (y : GadgetLevel κ (n + 1)) :
    Cardinal.aleph (gadgetBaseOrd κ) < gadgetCard κ (n + 1) y := by
  change Cardinal.aleph (gadgetBaseOrd κ) < Cardinal.aleph ((gadgetBaseOrd κ + 1) + _)
  rw [Cardinal.aleph_lt_aleph]
  exact (Order.lt_succ (gadgetBaseOrd κ)).trans_le le_self_add

private lemma lt_gadgetCard (κ : Cardinal.{u}) :
    ∀ (n : ℕ) (x : GadgetLevel κ n), max κ ℵ₀ < gadgetCard κ n x
  | 0, _ => lt_aleph_gadgetBaseOrd κ
  | n + 1, y => (lt_aleph_gadgetBaseOrd κ).trans (gadgetBaseOrd_lt_step κ n y)

/-- Carrier type in `Type u` for an explicit de Groot gadget whose branching cardinals all
strictly exceed `max κ ℵ₀`. -/
def GadgetCarrier (κ : Cardinal.{u}) : Type u := Σ n : ℕ, GadgetLevel κ (n + 1)

private noncomputable def seqOfGadgetLevel {κ : Cardinal.{u}} :
    ∀ {n : ℕ}, GadgetLevel κ n → List (GadgetCarrier κ)
  | 0, _ => []
  | n + 1, y => seqOfGadgetLevel y.1 ++ [⟨n, y⟩]

private lemma length_seqOfGadgetLevel {κ : Cardinal.{u}} :
    ∀ {n : ℕ} (x : GadgetLevel κ n), (seqOfGadgetLevel x).length = n
  | 0, _ => rfl
  | n + 1, y => by
    rw [seqOfGadgetLevel, List.length_append, length_seqOfGadgetLevel y.1]
    rfl

private lemma seqOfGadgetLevel_eq_iff {κ : Cardinal.{u}} {n₁ n₂ : ℕ}
    {x₁ : GadgetLevel κ n₁} {x₂ : GadgetLevel κ n₂}
    (h : seqOfGadgetLevel x₁ = seqOfGadgetLevel x₂) :
    n₁ = n₂ ∧ HEq x₁ x₂ := by
  have hn : n₁ = n₂ := by
    rw [← length_seqOfGadgetLevel x₁, ← length_seqOfGadgetLevel x₂, h]
  subst hn
  refine ⟨rfl, heq_of_eq ?_⟩
  cases n₁ with
  | zero =>
    cases x₁; cases x₂; rfl
  | succ m =>
    simp only [seqOfGadgetLevel] at h
    obtain ⟨_, hlast⟩ := snoc_eq_snoc_iff.mp h
    exact eq_of_heq (Sigma.mk.inj hlast).2

/-- Explicit step-branching assignment on `GadgetCarrier κ` assigning `ℵ_{θ₀}` children to `[]`
and `ℵ_{(θ₀ + 1) + typein(y)}` children to the unique valid sequence encoding node `y`. -/
noncomputable def gadgetBranching (κ : Cardinal.{u}) (s : List (GadgetCarrier κ)) :
    Set (GadgetCarrier κ) :=
  {a | ∃ (n : ℕ) (x : GadgetLevel κ n) (u : (gadgetCard κ n x).out),
    seqOfGadgetLevel x = s ∧ a = ⟨n, ⟨x, u⟩⟩}

private lemma isDeGrootSeq_seqOfGadgetLevel (κ : Cardinal.{u}) :
    ∀ {n : ℕ} (x : GadgetLevel κ n), IsDeGrootSeq (gadgetBranching κ) (seqOfGadgetLevel x)
  | 0, _ => .nil
  | n + 1, ⟨x, u⟩ => (isDeGrootSeq_seqOfGadgetLevel κ x).snoc ⟨n, x, u, rfl, rfl⟩

private lemma isDeGrootSeq_gadgetBranching_iff (κ : Cardinal.{u}) (s : List (GadgetCarrier κ)) :
    IsDeGrootSeq (gadgetBranching κ) s ↔
      ∃ (n : ℕ) (x : GadgetLevel κ n), seqOfGadgetLevel x = s := by
  refine ⟨fun hs ↦ ?_, fun ⟨_, x, hx⟩ ↦ hx ▸ isDeGrootSeq_seqOfGadgetLevel κ x⟩
  induction hs with
  | nil => exact ⟨0, PUnit.unit, rfl⟩
  | snoc _ ha =>
    rcases ha with ⟨n, x, u, rfl, rfl⟩
    exact ⟨n + 1, ⟨x, u⟩, rfl⟩

private noncomputable def gadgetBranchingEquivOut (κ : Cardinal.{u}) (n : ℕ)
    (x : GadgetLevel κ n) :
    gadgetBranching κ (seqOfGadgetLevel x) ≃ (gadgetCard κ n x).out :=
  (Equiv.ofBijective
    (fun u : (gadgetCard κ n x).out ↦
      (⟨⟨n, ⟨x, u⟩⟩, ⟨n, x, u, rfl, rfl⟩⟩ : gadgetBranching κ (seqOfGadgetLevel x)))
    ⟨fun u₁ u₂ h ↦ by
      have hy : (⟨x, u₁⟩ : GadgetLevel κ (n + 1)) = ⟨x, u₂⟩ :=
        eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
      exact eq_of_heq (Sigma.mk.inj hy).2,
     by
      rintro ⟨a, m, x', u', hx', rfl⟩
      obtain ⟨hmn, hx_eq⟩ := seqOfGadgetLevel_eq_iff hx'
      subst hmn
      cases eq_of_heq hx_eq
      exact ⟨u', rfl⟩⟩).symm

private lemma card_gadgetBranching_seqOfGadgetLevel (κ : Cardinal.{u}) (n : ℕ)
    (x : GadgetLevel κ n) :
    #(gadgetBranching κ (seqOfGadgetLevel x)) = gadgetCard κ n x := by
  rw [Cardinal.mk_congr (gadgetBranchingEquivOut κ n x), Cardinal.mk_out]

/-- Every valid sequence `s` of `gadgetBranching κ` has branching cardinality strictly greater
than `max κ ℵ₀`. -/
theorem lt_card_gadgetBranching (κ : Cardinal.{u}) {s : List (GadgetCarrier κ)}
    (hs : IsDeGrootSeq (gadgetBranching κ) s) :
    max κ ℵ₀ < #(gadgetBranching κ s) := by
  obtain ⟨n, x, rfl⟩ := (isDeGrootSeq_gadgetBranching_iff κ s).mp hs
  rw [card_gadgetBranching_seqOfGadgetLevel]
  exact lt_gadgetCard κ n x

/-- `gadgetBranching κ` satisfies de Groot's branching conditions `IsDeGrootBranching`. -/
theorem isDeGrootBranching_gadgetBranching (κ : Cardinal.{u}) :
    IsDeGrootBranching (gadgetBranching κ) := by
  refine ⟨fun s hs ↦ pos_iff_ne_zero.mpr ?_, fun s₁ s₂ hs₁ hs₂ hlen hne ↦ ?_,
    fun s hs hne ↦ ?_⟩
  · exact ((Cardinal.aleph0_pos.trans_le (le_max_right κ ℵ₀)).trans
      (lt_card_gadgetBranching κ hs)).ne'
  · obtain ⟨n₁, x₁, rfl⟩ := (isDeGrootSeq_gadgetBranching_iff κ s₁).mp hs₁
    obtain ⟨n₂, x₂, rfl⟩ := (isDeGrootSeq_gadgetBranching_iff κ s₂).mp hs₂
    rw [length_seqOfGadgetLevel, length_seqOfGadgetLevel] at hlen
    subst hlen
    cases n₁ with
    | zero =>
      cases x₁; cases x₂
      exact False.elim (hne rfl)
    | succ m =>
      rw [card_gadgetBranching_seqOfGadgetLevel, card_gadgetBranching_seqOfGadgetLevel]
      intro hcard
      have hne_x : x₁ ≠ x₂ := fun hx ↦ hne (hx ▸ rfl)
      have hord := Cardinal.aleph.injective hcard
      have htypein := (OrderEmbedding.addLeft (gadgetBaseOrd κ + 1)).injective hord
      exact hne_x ((@Ordinal.typein _ _ WellOrderingRel.isWellOrder).injective htypein)
  · obtain ⟨n, x, rfl⟩ := (isDeGrootSeq_gadgetBranching_iff κ s).mp hs
    cases n with
    | zero => exact False.elim (hne rfl)
    | succ m =>
      let z0 : GadgetLevel κ 0 := PUnit.unit
      have hnil : #(gadgetBranching κ []) = gadgetCard κ 0 z0 :=
        card_gadgetBranching_seqOfGadgetLevel κ 0 z0
      rw [card_gadgetBranching_seqOfGadgetLevel, hnil]
      exact (gadgetBaseOrd_lt_step κ m x).ne'

/-- In `deGrootGraph (gadgetBranching κ)`, every vertex other than `deGrootLeafP` has neighborhood
cardinality strictly greater than `max κ ℵ₀`. -/
theorem lt_card_neighborSet_gadgetBranching_of_ne_leafP (κ : Cardinal.{u})
    {v : DeGrootVert (gadgetBranching κ)} (hv : v ≠ deGrootLeafP (gadgetBranching κ)) :
    max κ ℵ₀ < #((deGrootGraph (gadgetBranching κ)).neighborSet v) := by
  induction v using deGrootVert_cases with
  | hP => exact False.elim (hv rfl)
  | hStep s hs =>
    rw [card_neighborSet_deGrootStepVert]
    exact (lt_card_gadgetBranching κ hs).trans_le le_add_self

/-- The complement of `deGrootLeafP` in `DeGrootVert (gadgetBranching κ)` has cardinality strictly
greater than `max κ ℵ₀`. -/
theorem lt_card_deGrootVert_compl_leafP_gadgetBranching (κ : Cardinal.{u}) :
    max κ ℵ₀ <
      #({v : DeGrootVert (gadgetBranching κ) // v ≠ deGrootLeafP (gadgetBranching κ)}) := by
  refine (lt_card_gadgetBranching κ (s := []) .nil).trans_le ?_
  refine Cardinal.mk_le_of_injective
    (f := fun a : gadgetBranching κ [] ↦
      ⟨deGrootStepVert (gadgetBranching κ) [a.1] (IsDeGrootSeq.nil.snoc a.2),
        deGrootStepVert_ne_leafP _ _ _⟩) ?_
  intro a₁ a₂ h
  have hs := deGrootStepVert_injective.mp (congrArg Subtype.val h)
  exact Subtype.ext (List.cons.inj hs).1

/-- `DeGrootVert (gadgetBranching κ)` has cardinality strictly greater than `max κ ℵ₀`. -/
theorem lt_card_deGrootVert_gadgetBranching (κ : Cardinal.{u}) :
    max κ ℵ₀ < #(DeGrootVert (gadgetBranching κ)) :=
  (lt_card_deGrootVert_compl_leafP_gadgetBranching κ).trans_le (Cardinal.mk_subtype_le _)

private noncomputable def deGrootFamilyBoundStep (κ₀ : Cardinal.{u}) (I : Type u)
    (i : I) (rec : ∀ j : I, WellOrderingRel j i → Cardinal.{u}) : Cardinal.{u} :=
  max κ₀ (⨆ j : {j : I // WellOrderingRel j i}, #(DeGrootVert (gadgetBranching (rec j.1 j.2))))

/-- Transfinite cardinal threshold along `WellOrderingRel` on `I`, ensuring both `κ₀ ≤ bound i`
and `#(DeGrootFamilyVert κ₀ I j) < #(DeGrootFamilyVert κ₀ I i)` whenever
`WellOrderingRel j i`. -/
noncomputable def deGrootFamilyBound (κ₀ : Cardinal.{u}) (I : Type u) : I → Cardinal.{u} :=
  WellFounded.fix WellOrderingRel.isWellOrder.wf (deGrootFamilyBoundStep κ₀ I)

/-- Well-founded unfolding equation for `deGrootFamilyBound`. -/
theorem deGrootFamilyBound_eq (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    deGrootFamilyBound κ₀ I i =
      max κ₀ (⨆ j : {j : I // WellOrderingRel j i},
        #(DeGrootVert (gadgetBranching (deGrootFamilyBound κ₀ I j.1)))) :=
  WellFounded.fix_eq WellOrderingRel.isWellOrder.wf (deGrootFamilyBoundStep κ₀ I) i

/-- Every member of `deGrootFamilyBound κ₀ I` is at least `κ₀`. -/
theorem le_deGrootFamilyBound (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    κ₀ ≤ deGrootFamilyBound κ₀ I i := by
  rw [deGrootFamilyBound_eq]
  exact le_max_left _ _

/-- Index carrier in `Type u` for the `i`-th gadget in the transfinite de Groot family over `I`
with lower cardinal bound `κ₀`. -/
@[expose] def DeGrootFamilyCarrier (κ₀ : Cardinal.{u}) (I : Type u) (i : I) : Type u :=
  GadgetCarrier (deGrootFamilyBound κ₀ I i)

lemma deGrootFamilyCarrier_def (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    DeGrootFamilyCarrier κ₀ I i = GadgetCarrier (deGrootFamilyBound κ₀ I i) := rfl

/-- Step-branching assignment for the `i`-th gadget in the transfinite de Groot family over `I`
with lower cardinal bound `κ₀`. -/
@[expose] noncomputable def deGrootFamilyBranching (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    List (DeGrootFamilyCarrier κ₀ I i) → Set (DeGrootFamilyCarrier κ₀ I i) :=
  gadgetBranching (deGrootFamilyBound κ₀ I i)

lemma deGrootFamilyBranching_def (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    deGrootFamilyBranching κ₀ I i = gadgetBranching (deGrootFamilyBound κ₀ I i) := rfl

/-- Vertex type in `Type u` of the `i`-th gadget in the transfinite de Groot family over `I`
with lower cardinal bound `κ₀`. -/
@[expose] def DeGrootFamilyVert (κ₀ : Cardinal.{u}) (I : Type u) (i : I) : Type u :=
  DeGrootVert (deGrootFamilyBranching κ₀ I i)

lemma deGrootFamilyVert_def (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    DeGrootFamilyVert κ₀ I i = DeGrootVert (deGrootFamilyBranching κ₀ I i) := rfl

/-- Simple graph of the `i`-th gadget in the transfinite de Groot family over `I` with lower
cardinal bound `κ₀`. -/
@[expose] noncomputable def deGrootFamilyGraph (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    SimpleGraph (DeGrootFamilyVert κ₀ I i) :=
  deGrootGraph (deGrootFamilyBranching κ₀ I i)

lemma deGrootFamilyGraph_def (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    deGrootFamilyGraph κ₀ I i = deGrootGraph (deGrootFamilyBranching κ₀ I i) := rfl

/-- Distinguished degree-`1` leaf vertex `p_i` in `DeGrootFamilyVert κ₀ I i`. -/
@[expose] noncomputable def deGrootFamilyLeafP (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    DeGrootFamilyVert κ₀ I i :=
  deGrootLeafP (deGrootFamilyBranching κ₀ I i)

lemma deGrootFamilyLeafP_def (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    deGrootFamilyLeafP κ₀ I i = deGrootLeafP (deGrootFamilyBranching κ₀ I i) := rfl

/-- Distinguished root vertex `q_i` adjacent to `deGrootFamilyLeafP κ₀ I i` in
`DeGrootFamilyVert κ₀ I i`. -/
@[expose] noncomputable def deGrootFamilyRootQ (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    DeGrootFamilyVert κ₀ I i :=
  deGrootRootQ (deGrootFamilyBranching κ₀ I i)

lemma deGrootFamilyRootQ_def (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    deGrootFamilyRootQ κ₀ I i = deGrootRootQ (deGrootFamilyBranching κ₀ I i) := rfl

/-- `DeGrootFamilyVert κ₀ I i` is nonempty. -/
instance instNonemptyDeGrootFamilyVert (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    Nonempty (DeGrootFamilyVert κ₀ I i) :=
  ⟨deGrootFamilyLeafP κ₀ I i⟩

/-- Every branching assignment `deGrootFamilyBranching κ₀ I i` satisfies `IsDeGrootBranching`. -/
theorem isDeGrootBranching_deGrootFamilyBranching (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    IsDeGrootBranching (deGrootFamilyBranching κ₀ I i) :=
  isDeGrootBranching_gadgetBranching (deGrootFamilyBound κ₀ I i)

/-- Every gadget `deGrootFamilyGraph κ₀ I i` is a tree. -/
theorem isTree_deGrootFamilyGraph (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    (deGrootFamilyGraph κ₀ I i).IsTree :=
  isTree_deGrootGraph (deGrootFamilyBranching κ₀ I i)

/-- Every gadget `deGrootFamilyGraph κ₀ I i` is connected. -/
theorem connected_deGrootFamilyGraph (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    (deGrootFamilyGraph κ₀ I i).Connected :=
  connected_deGrootGraph (deGrootFamilyBranching κ₀ I i)

/-- Every gadget `deGrootFamilyGraph κ₀ I i` is acyclic. -/
theorem isAcyclic_deGrootFamilyGraph (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    (deGrootFamilyGraph κ₀ I i).IsAcyclic :=
  isAcyclic_deGrootGraph (deGrootFamilyBranching κ₀ I i)

/-- Every gadget `deGrootFamilyGraph κ₀ I i` is rigid. -/
theorem isRigid_deGrootFamilyGraph (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    (deGrootFamilyGraph κ₀ I i).IsRigid :=
  isRigid_deGrootGraph (isDeGrootBranching_deGrootFamilyBranching κ₀ I i)

/-- Every gadget `deGrootFamilyGraph κ₀ I i` is bimorphism-rigid. -/
theorem isBimorphismRigid_deGrootFamilyGraph (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    (deGrootFamilyGraph κ₀ I i).IsBimorphismRigid :=
  isBimorphismRigid_deGrootGraph (isDeGrootBranching_deGrootFamilyBranching κ₀ I i)

/-- Every automorphism of `deGrootFamilyGraph κ₀ I i` fixes every vertex. -/
@[simp, grind =]
theorem aut_deGrootFamilyGraph_apply {κ₀ : Cardinal.{u}} {I : Type u} {i : I}
    (φ : deGrootFamilyGraph κ₀ I i ≃g deGrootFamilyGraph κ₀ I i)
    (v : DeGrootFamilyVert κ₀ I i) : φ v = v := by
  have h1 : φ = 1 := (isRigid_iff_forall_eq_one _).mp (isRigid_deGrootFamilyGraph κ₀ I i) φ
  exact DFunLike.congr_fun h1 v

/-- Every bijective graph endomorphism of `deGrootFamilyGraph κ₀ I i` fixes every vertex. -/
@[simp, grind =]
theorem biHom_deGrootFamilyGraph_self_apply {κ₀ : Cardinal.{u}} {I : Type u} {i : I}
    (α' : (deGrootFamilyGraph κ₀ I i).BiHom (deGrootFamilyGraph κ₀ I i))
    (v : DeGrootFamilyVert κ₀ I i) : α' v = v := by
  have h1 : (⟨α'⟩ : (deGrootFamilyGraph κ₀ I i).Bimorphism) = 1 :=
    (isBimorphismRigid_iff_forall_eq_one _).mp (isBimorphismRigid_deGrootFamilyGraph κ₀ I i) ⟨α'⟩
  exact DFunLike.congr_fun h1 v

/-- Every bimorphism of `deGrootFamilyGraph κ₀ I i` fixes every vertex. -/
@[simp, grind =]
theorem bimorphism_deGrootFamilyGraph_apply {κ₀ : Cardinal.{u}} {I : Type u} {i : I}
    (β' : (deGrootFamilyGraph κ₀ I i).Bimorphism) (v : DeGrootFamilyVert κ₀ I i) : β' v = v :=
  biHom_deGrootFamilyGraph_self_apply β'.toBiHom v

/-- Deleting `deGrootFamilyLeafP κ₀ I i` from `deGrootFamilyGraph κ₀ I i` leaves a connected
induced subgraph. -/
theorem connected_induce_compl_deGrootFamilyLeafP (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    ((deGrootFamilyGraph κ₀ I i).induce
      {v : DeGrootFamilyVert κ₀ I i | v ≠ deGrootFamilyLeafP κ₀ I i}).Connected :=
  connected_induce_compl_deGrootLeafP (deGrootFamilyBranching κ₀ I i)

@[simp] theorem deGrootFamilyLeafP_ne_rootQ (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    deGrootFamilyLeafP κ₀ I i ≠ deGrootFamilyRootQ κ₀ I i :=
  deGrootLeafP_ne_rootQ (deGrootFamilyBranching κ₀ I i)

@[simp] theorem deGrootFamilyRootQ_ne_leafP (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    deGrootFamilyRootQ κ₀ I i ≠ deGrootFamilyLeafP κ₀ I i :=
  deGrootRootQ_ne_leafP (deGrootFamilyBranching κ₀ I i)

/-- `deGrootFamilyLeafP κ₀ I i` and `deGrootFamilyRootQ κ₀ I i` are adjacent in
`deGrootFamilyGraph κ₀ I i`. -/
theorem deGrootFamilyGraph_adj_leafP_rootQ (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    (deGrootFamilyGraph κ₀ I i).Adj (deGrootFamilyLeafP κ₀ I i) (deGrootFamilyRootQ κ₀ I i) :=
  deGrootGraph_adj_leafP_rootQ (deGrootFamilyBranching κ₀ I i)

/-- `deGrootFamilyLeafP κ₀ I i` is adjacent in `deGrootFamilyGraph κ₀ I i` only to
`deGrootFamilyRootQ κ₀ I i`. -/
@[simp, grind =]
theorem deGrootFamilyGraph_adj_leafP_iff (κ₀ : Cardinal.{u}) (I : Type u) (i : I)
    (v : DeGrootFamilyVert κ₀ I i) :
    (deGrootFamilyGraph κ₀ I i).Adj (deGrootFamilyLeafP κ₀ I i) v ↔
      v = deGrootFamilyRootQ κ₀ I i :=
  deGrootGraph_adj_leafP_iff (deGrootFamilyBranching κ₀ I i) v

/-- Symmetric adjacency characterization for `deGrootFamilyLeafP κ₀ I i`. -/
@[simp, grind =]
theorem deGrootFamilyGraph_adj_iff_leafP (κ₀ : Cardinal.{u}) (I : Type u) (i : I)
    (v : DeGrootFamilyVert κ₀ I i) :
    (deGrootFamilyGraph κ₀ I i).Adj v (deGrootFamilyLeafP κ₀ I i) ↔
      v = deGrootFamilyRootQ κ₀ I i :=
  deGrootGraph_adj_iff_leafP (deGrootFamilyBranching κ₀ I i) v

/-- The neighborhood of `deGrootFamilyLeafP κ₀ I i` is `{deGrootFamilyRootQ κ₀ I i}`. -/
@[simp, grind =]
theorem neighborSet_deGrootFamilyLeafP (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    (deGrootFamilyGraph κ₀ I i).neighborSet (deGrootFamilyLeafP κ₀ I i) =
      {deGrootFamilyRootQ κ₀ I i} :=
  neighborSet_deGrootLeafP (deGrootFamilyBranching κ₀ I i)

/-- `deGrootFamilyLeafP κ₀ I i` has neighborhood cardinality `1`. -/
@[grind =]
theorem card_neighborSet_deGrootFamilyLeafP (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    #((deGrootFamilyGraph κ₀ I i).neighborSet (deGrootFamilyLeafP κ₀ I i)) = 1 :=
  card_neighborSet_deGrootLeafP (deGrootFamilyBranching κ₀ I i)

/-- `deGrootFamilyLeafP κ₀ I i` is the unique vertex of `deGrootFamilyGraph κ₀ I i` with
neighborhood cardinality `1`. -/
@[simp, grind =]
theorem card_neighborSet_deGrootFamilyGraph_eq_one_iff (κ₀ : Cardinal.{u}) (I : Type u) (i : I)
    (v : DeGrootFamilyVert κ₀ I i) :
    #((deGrootFamilyGraph κ₀ I i).neighborSet v) = 1 ↔ v = deGrootFamilyLeafP κ₀ I i :=
  card_neighborSet_deGrootGraph_eq_one_iff (isDeGrootBranching_deGrootFamilyBranching κ₀ I i) v

/-- Every vertex `v ≠ deGrootFamilyLeafP κ₀ I i` in `deGrootFamilyGraph κ₀ I i` has neighborhood
cardinality strictly greater than `max κ₀ ℵ₀`. -/
theorem lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP {κ₀ : Cardinal.{u}} {I : Type u}
    {i : I} {v : DeGrootFamilyVert κ₀ I i} (hv : v ≠ deGrootFamilyLeafP κ₀ I i) :
    max κ₀ ℵ₀ < #((deGrootFamilyGraph κ₀ I i).neighborSet v) :=
  (max_le_max_right ℵ₀ (le_deGrootFamilyBound κ₀ I i)).trans_lt
    (lt_card_neighborSet_gadgetBranching_of_ne_leafP (deGrootFamilyBound κ₀ I i) hv)

/-- Every vertex `v ≠ deGrootFamilyLeafP κ₀ I i` in `deGrootFamilyGraph κ₀ I i` has neighborhood
cardinality strictly greater than `κ₀`. -/
theorem bound_lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP {κ₀ : Cardinal.{u}}
    {I : Type u} {i : I} {v : DeGrootFamilyVert κ₀ I i} (hv : v ≠ deGrootFamilyLeafP κ₀ I i) :
    κ₀ < #((deGrootFamilyGraph κ₀ I i).neighborSet v) :=
  (le_max_left κ₀ ℵ₀).trans_lt (lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP hv)

/-- Every vertex `v ≠ deGrootFamilyLeafP κ₀ I i` in `deGrootFamilyGraph κ₀ I i` has uncountable
neighborhood cardinality (`ℵ₀ < #(...)`). -/
theorem aleph0_lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP {κ₀ : Cardinal.{u}}
    {I : Type u} {i : I} {v : DeGrootFamilyVert κ₀ I i} (hv : v ≠ deGrootFamilyLeafP κ₀ I i) :
    ℵ₀ < #((deGrootFamilyGraph κ₀ I i).neighborSet v) :=
  (le_max_right κ₀ ℵ₀).trans_lt (lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP hv)

/-- Every vertex `v ≠ deGrootFamilyLeafP κ₀ I i` in `deGrootFamilyGraph κ₀ I i` has an infinite
neighborhood. -/
theorem infinite_neighborSet_deGrootFamilyGraph_of_ne_leafP {κ₀ : Cardinal.{u}} {I : Type u}
    {i : I} {v : DeGrootFamilyVert κ₀ I i} (hv : v ≠ deGrootFamilyLeafP κ₀ I i) :
    ((deGrootFamilyGraph κ₀ I i).neighborSet v).Infinite := by
  rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff]
  exact (aleph0_lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP hv).le

/-- The root `deGrootFamilyRootQ κ₀ I i` has neighborhood cardinality strictly greater than
`max κ₀ ℵ₀`. -/
theorem lt_card_neighborSet_deGrootFamilyRootQ (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    max κ₀ ℵ₀ < #((deGrootFamilyGraph κ₀ I i).neighborSet (deGrootFamilyRootQ κ₀ I i)) :=
  lt_card_neighborSet_deGrootFamilyGraph_of_ne_leafP (deGrootFamilyRootQ_ne_leafP κ₀ I i)

/-- The complement `{v : DeGrootFamilyVert κ₀ I i // v ≠ deGrootFamilyLeafP κ₀ I i}` has
cardinality strictly greater than `max κ₀ ℵ₀`. -/
theorem lt_card_deGrootFamilyVert_compl_leafP (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    max κ₀ ℵ₀ <
      #({v : DeGrootFamilyVert κ₀ I i // v ≠ deGrootFamilyLeafP κ₀ I i}) :=
  (max_le_max_right ℵ₀ (le_deGrootFamilyBound κ₀ I i)).trans_lt
    (lt_card_deGrootVert_compl_leafP_gadgetBranching (deGrootFamilyBound κ₀ I i))

/-- `DeGrootFamilyVert κ₀ I i` has cardinality strictly greater than `max κ₀ ℵ₀`. -/
theorem lt_card_deGrootFamilyVert (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    max κ₀ ℵ₀ < #(DeGrootFamilyVert κ₀ I i) :=
  (lt_card_deGrootFamilyVert_compl_leafP κ₀ I i).trans_le (Cardinal.mk_subtype_le _)

/-- `DeGrootFamilyVert κ₀ I i` has cardinality strictly greater than `κ₀`. -/
theorem bound_lt_card_deGrootFamilyVert (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    κ₀ < #(DeGrootFamilyVert κ₀ I i) :=
  (le_max_left κ₀ ℵ₀).trans_lt (lt_card_deGrootFamilyVert κ₀ I i)

/-- `DeGrootFamilyVert κ₀ I i` is infinite. -/
instance instInfiniteDeGrootFamilyVert (κ₀ : Cardinal.{u}) (I : Type u) (i : I) :
    Infinite (DeGrootFamilyVert κ₀ I i) :=
  Cardinal.aleph0_le_mk_iff.mp
    (((le_max_right κ₀ ℵ₀).trans_lt (lt_card_deGrootFamilyVert κ₀ I i)).le)

/-- Vertex cardinalities `#(DeGrootFamilyVert κ₀ I ·)` are strictly increasing along
`WellOrderingRel` on `I`. -/
theorem card_deGrootFamilyVert_lt_of_wellOrderingRel {κ₀ : Cardinal.{u}} {I : Type u} {j i : I}
    (hji : WellOrderingRel j i) :
    #(DeGrootFamilyVert κ₀ I j) < #(DeGrootFamilyVert κ₀ I i) := by
  have hle : #(DeGrootFamilyVert κ₀ I j) ≤ deGrootFamilyBound κ₀ I i := by
    rw [deGrootFamilyBound_eq]
    refine le_trans ?_ (le_max_right _ _)
    exact le_ciSup Cardinal.bddAbove_of_small (⟨j, hji⟩ : {x : I // WellOrderingRel x i})
  exact hle.trans_lt
    ((le_max_left _ ℵ₀).trans_lt
      (lt_card_deGrootVert_gadgetBranching (deGrootFamilyBound κ₀ I i)))

/-- Distinct indices `i ≠ j` in `I` produce gadgets with distinct vertex cardinalities
`#(DeGrootFamilyVert κ₀ I i) ≠ #(DeGrootFamilyVert κ₀ I j)`. -/
theorem card_deGrootFamilyVert_injective (κ₀ : Cardinal.{u}) (I : Type u) :
    Function.Injective (fun i : I ↦ #(DeGrootFamilyVert κ₀ I i)) := by
  intro i j heq
  rcases trichotomous_of WellOrderingRel i j with hij | rfl | hji
  · exact False.elim ((card_deGrootFamilyVert_lt_of_wellOrderingRel hij).ne heq)
  · rfl
  · exact False.elim ((card_deGrootFamilyVert_lt_of_wellOrderingRel hji).ne heq.symm)

@[simp, grind =]
theorem card_deGrootFamilyVert_eq_iff (κ₀ : Cardinal.{u}) (I : Type u) (i j : I) :
    #(DeGrootFamilyVert κ₀ I i) = #(DeGrootFamilyVert κ₀ I j) ↔ i = j :=
  (card_deGrootFamilyVert_injective κ₀ I).eq_iff

/-- Any injection from `DeGrootFamilyVert κ₀ I i` into `DeGrootFamilyVert κ₀ I j` forces
`WellOrderingRel i j ∨ i = j`. -/
theorem wellOrderingRel_or_eq_of_injective_deGrootFamilyVert {κ₀ : Cardinal.{u}} {I : Type u}
    {i j : I} {f : DeGrootFamilyVert κ₀ I i → DeGrootFamilyVert κ₀ I j}
    (hf : Function.Injective f) : WellOrderingRel i j ∨ i = j := by
  have hle : #(DeGrootFamilyVert κ₀ I i) ≤ #(DeGrootFamilyVert κ₀ I j) :=
    Cardinal.mk_le_of_injective hf
  rcases trichotomous_of WellOrderingRel i j with hij | rfl | hji
  · exact Or.inl hij
  · exact Or.inr rfl
  · exact False.elim ((card_deGrootFamilyVert_lt_of_wellOrderingRel hji).not_ge hle)

/-- Any bijective graph homomorphism between `deGrootFamilyGraph κ₀ I i` and
`deGrootFamilyGraph κ₀ I j` forces `i = j`. -/
theorem eq_of_biHom_deGrootFamilyGraph {κ₀ : Cardinal.{u}} {I : Type u} {i j : I}
    (α' : (deGrootFamilyGraph κ₀ I i).BiHom (deGrootFamilyGraph κ₀ I j)) : i = j :=
  card_deGrootFamilyVert_injective κ₀ I (Cardinal.mk_congr α'.toEquiv)

/-- Any graph isomorphism between `deGrootFamilyGraph κ₀ I i` and `deGrootFamilyGraph κ₀ I j`
forces `i = j`. -/
theorem eq_of_iso_deGrootFamilyGraph {κ₀ : Cardinal.{u}} {I : Type u} {i j : I}
    (e : deGrootFamilyGraph κ₀ I i ≃g deGrootFamilyGraph κ₀ I j) : i = j :=
  eq_of_biHom_deGrootFamilyGraph e.toBiHom

/-- Two gadgets in `deGrootFamilyGraph κ₀ I` are isomorphic iff their indices are equal. -/
@[simp, grind =]
theorem nonempty_iso_deGrootFamilyGraph_iff (κ₀ : Cardinal.{u}) (I : Type u) (i j : I) :
    Nonempty (deGrootFamilyGraph κ₀ I i ≃g deGrootFamilyGraph κ₀ I j) ↔ i = j :=
  ⟨fun ⟨e⟩ ↦ eq_of_iso_deGrootFamilyGraph e, fun h ↦ h ▸ ⟨Iso.refl⟩⟩

/-- Two gadgets in `deGrootFamilyGraph κ₀ I` are bimorphism-equivalent iff their indices are
equal. -/
@[grind =]
theorem bimorphismEquiv_deGrootFamilyGraph_iff (κ₀ : Cardinal.{u}) (I : Type u) (i j : I) :
    (deGrootFamilyGraph κ₀ I i).BimorphismEquiv (deGrootFamilyGraph κ₀ I j) ↔ i = j :=
  ⟨fun ⟨⟨α'⟩, _⟩ ↦ eq_of_biHom_deGrootFamilyGraph α', fun h ↦ h ▸ BimorphismEquiv.refl _⟩

/-- There exists a bijective graph homomorphism from `deGrootFamilyGraph κ₀ I i` to
`deGrootFamilyGraph κ₀ I j` iff `i = j`. -/
@[simp, grind =]
theorem nonempty_biHom_deGrootFamilyGraph_iff (κ₀ : Cardinal.{u}) (I : Type u) (i j : I) :
    Nonempty ((deGrootFamilyGraph κ₀ I i).BiHom (deGrootFamilyGraph κ₀ I j)) ↔ i = j :=
  ⟨fun ⟨α'⟩ ↦ eq_of_biHom_deGrootFamilyGraph α', fun h ↦ h ▸ ⟨BiHom.refl _⟩⟩

/-- For distinct indices `i ≠ j`, there is no pair of mutual injective graph homomorphisms
between `deGrootFamilyGraph κ₀ I i` and `deGrootFamilyGraph κ₀ I j`. -/
theorem not_exists_injective_hom_deGrootFamilyGraph_of_ne {κ₀ : Cardinal.{u}} {I : Type u}
    {i j : I} (hne : i ≠ j) :
    ¬ ∃ (f : deGrootFamilyGraph κ₀ I i →g deGrootFamilyGraph κ₀ I j)
        (g : deGrootFamilyGraph κ₀ I j →g deGrootFamilyGraph κ₀ I i),
        Function.Injective f ∧ Function.Injective g :=
  not_exists_injective_hom_of_card_ne ((card_deGrootFamilyVert_injective κ₀ I).ne hne)

/-- **De Groot's rigid graph family theorem**: for every cardinal `m : Cardinal.{u}`, there exists
a family of `m` pairwise non-isomorphic simple graphs in `Type u` each of which is both rigid and
bimorphism-rigid. -/
theorem exists_family_rigid_simpleGraph (m : Cardinal.{u}) :
    ∃ (V : m.out → Type u) (G : ∀ i : m.out, SimpleGraph (V i)),
      (∀ i, (G i).IsRigid ∧ (G i).IsBimorphismRigid) ∧
        ∀ i j, Nonempty (G i ≃g G j) ↔ i = j :=
  ⟨DeGrootFamilyVert 0 m.out, deGrootFamilyGraph 0 m.out,
    fun i ↦ ⟨isRigid_deGrootFamilyGraph 0 m.out i, isBimorphismRigid_deGrootFamilyGraph 0 m.out i⟩,
    nonempty_iso_deGrootFamilyGraph_iff 0 m.out⟩

end TransfiniteGadgets

end Papers.arxiv_2401_02775
