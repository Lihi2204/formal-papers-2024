module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiranmoy Pal, Sarojini Mohapatra, "Quantum
   pair state transfer on isomorphic branches", arXiv:2402.07078,
   https://arxiv.org/abs/2402.07078, DOI: https://doi.org/10.1016/j.laa.2026.03.026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07078.IsomorphicBranches
public import Papers.arxiv_2402_07078.Periodicity
public import PaperLib.Combinatorics.SpectralGraph.PathSpectrum
public import PaperLib.Combinatorics.SpectralGraph.PathPGST
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.ZMod.Basic

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases

/-!
# Section 3 Branch-Family Applications

This module formalizes all Section 3 branch-family constructions, examples, and non-existence
results from Hiranmoy Pal and Sarojini Mohapatra, *Quantum pair state transfer on isomorphic
branches* (`arXiv:2402.07078`, lines 291–356), proved under standard Lean axioms.

## Main declarations

- **Path `P_5` and middle-vertex attachment**:
  `isIsomorphicBranches_pathGraph_two_pathGraph_five`,
  `hasPerfectPairStateTransferAt_pathGraph_five`, `attachMidPathFive`,
  `isIsomorphicBranches_attachMidPathFive`, `hasPerfectPairStateTransferAt_attachMidPathFive`,
  `isTree_attachMidPathFive_pathGraph`, `infinite_card_isTree_hasPerfectPairStateTransfer`,
  `connected_attachMidPathFive_cycleGraph`, `card_edgeFinset_attachMidPathFive_cycleGraph`,
  `mem_range_inr_of_mem_support_isCycle_attachMidPathFive`,
  `infinite_card_unicyclic_hasPerfectPairStateTransfer`.
- **12-vertex example**: `fig2Graph`,
  `isIsomorphicBranches_pathGraph_two_fig2Graph`, `hasPerfectPairStateTransferAt_fig2Graph`,
  `isIsomorphicBranches_pathGraph_four_fig2Graph`, `hasPrettyGoodPairStateTransfer_fig2Graph`,
  `not_hasPerfectPairStateTransfer_fig2Graph_one_three`.
- **Complete graphs and `K_n \ disjoint C_4`'s**:
  `not_hasPrettyGoodPairStateTransfer_completeGraph`, `completeGraphMinusFourCycles`,
  `hasPerfectPairStateTransferAt_completeGraphMinusFourCycles`.
- **Cayley family `Cay(Z_{4m} × Z_4, S)`**: `cayleyBranchSet`,
  `isIsomorphicBranches_cycleGraph_four_cayley`, `hasPerfectPairStateTransferAt_cayley_zmod`.
- **Sedentary obstruction in `K_n` and `K_n + K_1 + K_n`**:
  `isSedentaryVertex_completeGraph`, `not_hasPerfectPairStateTransfer_completeJoinApexComplete`.

## Source correspondence

Corresponds to `QPST_on_isomrphic_branches.tex`, Section 3,
lines 291–356 (Figure 1 `\label{fig1}`, Corollary on infinite trees and unicyclic graphs,
Figure 2 `\label{2Fig_2}`, Corollaries on `K_n \ disjoint C_4`'s and `Cay(Z_{4m} × Z_4, S)`,
sedentariness of `K_n`, and non-existence of PPST in `K_n + K_1 + K_n`).

## Formalization notes

None.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2402_07078

/-! ### 1. Path `P_5`, Middle-Vertex Attachment (`fig1`), Trees, and Unicyclic Graphs -/

section AttachMidPathFive

/-- The two end edges `{0, 1}` and `{4, 3}` are isomorphic `P_2` branches of `P_5`. -/
theorem isIsomorphicBranches_pathGraph_two_pathGraph_five :
    IsIsomorphicBranches (SimpleGraph.pathGraph 2) (SimpleGraph.pathGraph 5)
      ![0, 1] ![4, 3] := by
  rw [isIsomorphicBranches_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y hy₁ hy₂
    have hy2 : y = 2 := by
      have h0 := hy₁ 0; have h1 := hy₁ 1; have h3 := hy₂ 1; have h4 := hy₂ 0
      fin_cases y <;> simp_all
    subst hy2
    fin_cases x <;> decide

/-- `P_5` exhibits PPST between `(0, 4)` and `(1, 3)` at time `π / 2`. -/
theorem hasPerfectPairStateTransferAt_pathGraph_five :
    HasPerfectPairStateTransferAt (SimpleGraph.pathGraph 5) 0 4 1 3 (Real.pi / 2) :=
  isIsomorphicBranches_pathGraph_two_pathGraph_five.hasPerfectPairStateTransferAt
    SimpleGraph.hasPerfectStateTransferAt_pathGraph_two

/-- Attaching `P_5` at its middle vertex `u` to vertex `v₀` of `H : SimpleGraph V`.
Here `Sum.inl 0, Sum.inl 1` and `Sum.inl 2, Sum.inl 3` represent `a, b` and `c, d` in Figure 1,
while `Sum.inr v₀` represents `u`. -/
def attachMidPathFive {V : Type*} (H : SimpleGraph V) (v₀ : V) :
    SimpleGraph (Fin 4 ⊕ V) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inl j =>
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
    | Sum.inl i, Sum.inr w => (i = 1 ∨ i = 3) ∧ w = v₀
    | Sum.inr w, Sum.inl j => w = v₀ ∧ (j = 1 ∨ j = 3)
    | Sum.inr u, Sum.inr w => H.Adj u w
  symm := ⟨fun x y h ↦ by
    rcases x with i | u <;> rcases y with j | w
    · rcases h with h | h | h | h <;> simp [h]
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | u
    · fin_cases i <;> simp at h
    · exact H.loopless.irrefl u h⟩

theorem attachMidPathFive_def {V : Type*} (H : SimpleGraph V) (v₀ : V) :
    (attachMidPathFive H v₀).Adj = fun x y ↦ match x, y with
      | Sum.inl i, Sum.inl j =>
          (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      | Sum.inl i, Sum.inr w => (i = 1 ∨ i = 3) ∧ w = v₀
      | Sum.inr w, Sum.inl j => w = v₀ ∧ (j = 1 ∨ j = 3)
      | Sum.inr u, Sum.inr w => H.Adj u w := by rfl

@[simp, grind =]
theorem attachMidPathFive_adj_inl_inl {V : Type*} (H : SimpleGraph V) (v₀ : V)
    (i j : Fin 4) :
    (attachMidPathFive H v₀).Adj (Sum.inl i) (Sum.inl j) ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := Iff.rfl

@[simp, grind =]
theorem attachMidPathFive_adj_inl_inr {V : Type*} (H : SimpleGraph V) (v₀ : V) (i : Fin 4)
    (w : V) :
    (attachMidPathFive H v₀).Adj (Sum.inl i) (Sum.inr w) ↔ (i = 1 ∨ i = 3) ∧ w = v₀ :=
  Iff.rfl

@[simp, grind =]
theorem attachMidPathFive_adj_inr_inl {V : Type*} (H : SimpleGraph V) (v₀ : V) (w : V)
    (j : Fin 4) :
    (attachMidPathFive H v₀).Adj (Sum.inr w) (Sum.inl j) ↔ w = v₀ ∧ (j = 1 ∨ j = 3) :=
  Iff.rfl

@[simp, grind =]
theorem attachMidPathFive_adj_inr_inr {V : Type*} (H : SimpleGraph V) (v₀ : V) (u w : V) :
    (attachMidPathFive H v₀).Adj (Sum.inr u) (Sum.inr w) ↔ H.Adj u w := Iff.rfl

instance instDecidableRelAttachMidPathFiveAdj {V : Type*} (H : SimpleGraph V) (v₀ : V)
    [DecidableEq V] [DecidableRel H.Adj] : DecidableRel (attachMidPathFive H v₀).Adj
  | Sum.inl i, Sum.inl j => decidable_of_iff
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
      (attachMidPathFive_adj_inl_inl H v₀ i j).symm
  | Sum.inl i, Sum.inr w => decidable_of_iff
      ((i = 1 ∨ i = 3) ∧ w = v₀) (attachMidPathFive_adj_inl_inr H v₀ i w).symm
  | Sum.inr w, Sum.inl j => decidable_of_iff
      (w = v₀ ∧ (j = 1 ∨ j = 3)) (attachMidPathFive_adj_inr_inl H v₀ w j).symm
  | Sum.inr u, Sum.inr w => decidable_of_iff
      (H.Adj u w) (attachMidPathFive_adj_inr_inr H v₀ u w).symm

/-- `P_2` embeds via `{inl 0, inl 1}` and `{inl 2, inl 3}` as isomorphic branches of
`attachMidPathFive H v₀`. -/
theorem isIsomorphicBranches_attachMidPathFive {V : Type*} (H : SimpleGraph V) (v₀ : V) :
    IsIsomorphicBranches (SimpleGraph.pathGraph 2) (attachMidPathFive H v₀)
      ![Sum.inl 0, Sum.inl 1] ![Sum.inl 2, Sum.inl 3] := by
  rw [isIsomorphicBranches_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
  · intro x y; fin_cases x <;> fin_cases y <;> simp
  · intro x y; fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj]
  · intro x y; fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj]
  · intro x y; fin_cases x <;> fin_cases y <;> simp
  · intro x y hy₁ hy₂
    rcases y with i | w
    · have h0 := hy₁ 0; have h1 := hy₁ 1; have h2 := hy₂ 0; have h3 := hy₂ 1
      fin_cases i <;> simp_all
    · fin_cases x <;> simp

/-- PPST in `attachMidPathFive H v₀` between `(inl 0, inl 2)` and `(inl 1, inl 3)` at `π/2`. -/
theorem hasPerfectPairStateTransferAt_attachMidPathFive {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v₀ : V) :
    HasPerfectPairStateTransferAt (attachMidPathFive H v₀)
      (Sum.inl 0) (Sum.inl 2) (Sum.inl 1) (Sum.inl 3) (Real.pi / 2) :=
  (isIsomorphicBranches_attachMidPathFive H v₀).hasPerfectPairStateTransferAt
    SimpleGraph.hasPerfectStateTransferAt_pathGraph_two

private def attachMidInrHom {V : Type*} (H : SimpleGraph V) (v₀ : V) :
    H →g attachMidPathFive H v₀ where
  toFun := Sum.inr
  map_rel' h := h

private lemma connected_attachMidPathFive_of_connected {V : Type*} {H : SimpleGraph V} {v₀ : V}
    (hH : H.Connected) : (attachMidPathFive H v₀).Connected := by
  have hreach (x : Fin 4 ⊕ V) : (attachMidPathFive H v₀).Reachable x (Sum.inr v₀) := by
    have h1 : (attachMidPathFive H v₀).Adj (Sum.inl 1) (Sum.inr v₀) := by simp
    have h0 : (attachMidPathFive H v₀).Adj (Sum.inl 0) (Sum.inl 1) := by simp
    have h3 : (attachMidPathFive H v₀).Adj (Sum.inl 3) (Sum.inr v₀) := by simp
    have h2 : (attachMidPathFive H v₀).Adj (Sum.inl 2) (Sum.inl 3) := by simp
    rcases x with i | w
    · fin_cases i
      · exact h0.reachable.trans h1.reachable
      · exact h1.reachable
      · exact h2.reachable.trans h3.reachable
      · exact h3.reachable
    · exact (hH w v₀).map (attachMidInrHom H v₀)
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

/-- Every cycle walk in `attachMidPathFive H v₀` has support contained in `Set.range Sum.inr`. -/
theorem mem_range_inr_of_mem_support_isCycle_attachMidPathFive {V : Type*} (H : SimpleGraph V)
    (v₀ : V) {u : Fin 4 ⊕ V} {c : (attachMidPathFive H v₀).Walk u u} (hc : c.IsCycle)
    {w : Fin 4 ⊕ V} (hw : w ∈ c.support) : w ∈ Set.range Sum.inr := by
  classical
  have not_mem_deg_one (a b : Fin 4 ⊕ V)
      (ha : ∀ x, (attachMidPathFive H v₀).Adj a x → x = b) : a ∉ c.support := by
    intro hmem
    set c' := c.rotate a hmem
    have hc' := hc.rotate hmem
    exact hc'.snd_ne_penultimate
      ((ha _ (c'.adj_snd hc'.not_nil)).trans (ha _ (c'.adj_penultimate hc'.not_nil).symm).symm)
  have h0 : Sum.inl 0 ∉ c.support := not_mem_deg_one (Sum.inl 0) (Sum.inl 1) fun x hx ↦ by
    rcases x with j | z
    · fin_cases j <;> simp at hx; rfl
    · simp at hx
  have h2 : Sum.inl 2 ∉ c.support := not_mem_deg_one (Sum.inl 2) (Sum.inl 3) fun x hx ↦ by
    rcases x with j | z
    · fin_cases j <;> simp at hx; rfl
    · simp at hx
  have not_mem_deg_two (a b d : Fin 4 ⊕ V)
      (ha : ∀ x, (attachMidPathFive H v₀).Adj a x → x = b ∨ x = d) (hb : b ∉ c.support) :
      a ∉ c.support := by
    intro hmem
    set c' := c.rotate a hmem
    have hc' := hc.rotate hmem
    have hsnd_mem : c'.snd ∈ c.support := (c.mem_support_rotate_iff a hmem).mp
      (List.mem_of_mem_tail (c'.snd_mem_tail_support hc'.not_nil))
    have hpen_mem : c'.penultimate ∈ c.support := (c.mem_support_rotate_iff a hmem).mp
      (List.dropLast_subset _ (c'.penultimate_mem_dropLast_support hc'.not_nil))
    rcases ha _ (c'.adj_snd hc'.not_nil) with h1 | h1 <;>
      rcases ha _ (c'.adj_penultimate hc'.not_nil).symm with h2' | h2'
    · exact absurd (h1 ▸ hsnd_mem) hb
    · exact absurd (h1 ▸ hsnd_mem) hb
    · exact absurd (h2' ▸ hpen_mem) hb
    · exact hc'.snd_ne_penultimate (h1.trans h2'.symm)
  rcases w with i | z
  · fin_cases i
    · exact absurd hw h0
    · exact absurd hw (not_mem_deg_two (Sum.inl 1) (Sum.inl 0) (Sum.inr v₀) (fun x hx ↦ by
        rcases x with j | z
        · left; fin_cases j <;> simp at hx; rfl
        · right; simp at hx; simp [hx]) h0)
    · exact absurd hw h2
    · exact absurd hw (not_mem_deg_two (Sum.inl 3) (Sum.inl 2) (Sum.inr v₀) (fun x hx ↦ by
        rcases x with j | z
        · left; fin_cases j <;> simp at hx; rfl
        · right; simp at hx; simp [hx]) h2)
  · exact ⟨z, rfl⟩

private def liftAttachMidWalk {V : Type*} {H : SimpleGraph V} {v₀ : V} :
    ∀ {x y : V} (p : (attachMidPathFive H v₀).Walk (Sum.inr x) (Sum.inr y)),
      (∀ w ∈ p.support, w ∈ Set.range Sum.inr) → H.Walk x y
  | _, _, .nil, _ => .nil
  | _, _, .cons (v := Sum.inl i) _ q, hsupp =>
      False.elim <| by
        obtain ⟨z, hz⟩ := hsupp (Sum.inl i) (List.mem_cons_of_mem _ q.start_mem_support)
        cases hz
  | _, _, .cons (v := Sum.inr z) hadj q, hsupp =>
      .cons (show H.Adj _ z from hadj)
        (liftAttachMidWalk q fun w hw ↦ hsupp w (List.mem_cons_of_mem _ hw))

private lemma support_liftAttachMidWalk {V : Type*} {H : SimpleGraph V} {v₀ : V} :
    ∀ {x y : V} (p : (attachMidPathFive H v₀).Walk (Sum.inr x) (Sum.inr y))
      (hsupp : ∀ w ∈ p.support, w ∈ Set.range Sum.inr),
      (liftAttachMidWalk p hsupp).support.map Sum.inr = p.support
  | _, _, .nil, _ => by simp [liftAttachMidWalk]
  | _, _, .cons (v := Sum.inl i) _ q, hsupp =>
      False.elim <| by
        obtain ⟨z, hz⟩ := hsupp (Sum.inl i) (List.mem_cons_of_mem _ q.start_mem_support)
        cases hz
  | _, _, .cons (v := Sum.inr z) hadj q, hsupp => by
      simp [liftAttachMidWalk, support_liftAttachMidWalk q]

private lemma edges_liftAttachMidWalk {V : Type*} {H : SimpleGraph V} {v₀ : V} :
    ∀ {x y : V} (p : (attachMidPathFive H v₀).Walk (Sum.inr x) (Sum.inr y))
      (hsupp : ∀ w ∈ p.support, w ∈ Set.range Sum.inr),
      (liftAttachMidWalk p hsupp).edges.map (Sym2.map Sum.inr) = p.edges
  | _, _, .nil, _ => by simp [liftAttachMidWalk]
  | _, _, .cons (v := Sum.inl i) _ q, hsupp =>
      False.elim <| by
        obtain ⟨z, hz⟩ := hsupp (Sum.inl i) (List.mem_cons_of_mem _ q.start_mem_support)
        cases hz
  | _, _, .cons (v := Sum.inr z) hadj q, hsupp => by
      simp [liftAttachMidWalk, edges_liftAttachMidWalk q]

private lemma isAcyclic_attachMidPathFive_of_isAcyclic {V : Type*} {H : SimpleGraph V} {v₀ : V}
    (hH : H.IsAcyclic) : (attachMidPathFive H v₀).IsAcyclic := by
  intro u c hc
  obtain ⟨u', hu'⟩ := mem_range_inr_of_mem_support_isCycle_attachMidPathFive H v₀ hc
    (SimpleGraph.Walk.start_mem_support c)
  subst hu'
  have hsupp : ∀ w ∈ c.support, w ∈ Set.range Sum.inr :=
    fun w hw ↦ mem_range_inr_of_mem_support_isCycle_attachMidPathFive H v₀ hc hw
  have htrail : (liftAttachMidWalk c hsupp).IsTrail := by
    rw [SimpleGraph.Walk.isTrail_def]
    have hnodup := hc.edges_nodup
    rw [← edges_liftAttachMidWalk c hsupp] at hnodup
    exact hnodup.of_map _
  have hne : liftAttachMidWalk c hsupp ≠ .nil := by
    intro h0
    have hlen := congrArg List.length (support_liftAttachMidWalk c hsupp)
    rw [h0, SimpleGraph.Walk.support_nil] at hlen
    simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hlen
    have h3 := hc.three_le_length
    have hc_len := c.length_support
    omega
  have hnodup_supp : (liftAttachMidWalk c hsupp).support.tail.Nodup := by
    have hs := hc.support_nodup
    rw [← support_liftAttachMidWalk c hsupp, ← List.map_tail] at hs
    exact hs.of_map _
  exact hH (liftAttachMidWalk c hsupp) ⟨⟨htrail, hne⟩, hnodup_supp⟩

/-- Attaching `P_5` at its middle vertex to vertex `0` of `P_{k+1}` produces a tree. -/
theorem isTree_attachMidPathFive_pathGraph (k : ℕ) :
    (attachMidPathFive (SimpleGraph.pathGraph (k + 1)) 0).IsTree :=
  have htree := SimpleGraph.isTree_pathGraph_add_one k
  ⟨connected_attachMidPathFive_of_connected htree.connected,
    isAcyclic_attachMidPathFive_of_isAcyclic htree.isAcyclic⟩

/-- **Corollary (trees)**: there are infinitely many trees exhibiting PPST. -/
theorem infinite_card_isTree_hasPerfectPairStateTransfer :
    Set.Infinite {n : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.IsTree ∧ ∃ a b c d, HasPerfectPairStateTransfer G a b c d} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  refine ⟨Fintype.card (Fin 4 ⊕ Fin (N + 1)), ?_, ?_⟩
  · refine ⟨Fin 4 ⊕ Fin (N + 1), inferInstance, inferInstance,
      attachMidPathFive (SimpleGraph.pathGraph (N + 1)) 0, inferInstance, rfl,
      isTree_attachMidPathFive_pathGraph N, Sum.inl 0, Sum.inl 2, Sum.inl 1, Sum.inl 3, ?_⟩
    rw [hasPerfectPairStateTransfer_def]
    exact ⟨Real.pi / 2, hasPerfectPairStateTransferAt_attachMidPathFive _ 0⟩
  · simp; omega

/-- Attaching `P_5` at its middle vertex to `C_{k+3}` gives a connected graph. -/
theorem connected_attachMidPathFive_cycleGraph (k : ℕ) :
    (attachMidPathFive (SimpleGraph.cycleGraph (k + 3)) 0).Connected :=
  connected_attachMidPathFive_of_connected SimpleGraph.connected_cycleGraph_add_one

private lemma card_edgeFinset_attachMidPathFive {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v₀ : V) :
    (attachMidPathFive H v₀).edgeFinset.card = H.edgeFinset.card + 4 := by
  let G := attachMidPathFive H v₀
  have hdeg_inl0 : G.degree (Sum.inl 0) = 1 := by
    have hnf : G.neighborFinset (Sum.inl 0) = {Sum.inl 1} := by
      ext (j | w) <;> simp [G]
    rw [SimpleGraph.degree, hnf, Finset.card_singleton]
  have hdeg_inl1 : G.degree (Sum.inl 1) = 2 := by
    have hnf : G.neighborFinset (Sum.inl 1) = {Sum.inl 0, Sum.inr v₀} := by
      ext (j | w) <;> simp [G, eq_comm]
    rw [SimpleGraph.degree, hnf, Finset.card_pair (by simp)]
  have hdeg_inl2 : G.degree (Sum.inl 2) = 1 := by
    have hnf : G.neighborFinset (Sum.inl 2) = {Sum.inl 3} := by
      ext (j | w) <;> simp [G]
    rw [SimpleGraph.degree, hnf, Finset.card_singleton]
  have hdeg_inl3 : G.degree (Sum.inl 3) = 2 := by
    have hnf : G.neighborFinset (Sum.inl 3) = {Sum.inl 2, Sum.inr v₀} := by
      ext (j | w) <;> simp [G, eq_comm]
    rw [SimpleGraph.degree, hnf, Finset.card_pair (by simp)]
  have hdeg_inr (w : V) :
      G.degree (Sum.inr w) = H.degree w + if w = v₀ then 2 else 0 := by
    let f : V ↪ Fin 4 ⊕ V := ⟨Sum.inr, Sum.inr_injective⟩
    by_cases hw : w = v₀
    · have hmap : G.neighborFinset (Sum.inr w) =
          (H.neighborFinset w).map f ∪ {Sum.inl 1, Sum.inl 3} := by
        ext (j | u)
        · simp only [Finset.mem_union, Finset.mem_map, f, Function.Embedding.coeFn_mk,
            SimpleGraph.mem_neighborFinset, attachMidPathFive_adj_inr_inl, reduceCtorEq,
            and_false, exists_false, false_or, Finset.mem_insert, Finset.mem_singleton, G]
          fin_cases j <;> simp [hw]
        · simp [f, G]
      have hdisj : Disjoint ((H.neighborFinset w).map f) {Sum.inl 1, Sum.inl 3} := by
        rw [Finset.disjoint_left]; intro x hx
        rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩; simp
      rw [SimpleGraph.degree, hmap, Finset.card_union_of_disjoint hdisj, Finset.card_map,
        Finset.card_pair (by simp)]
      simp only [hw, ↓reduceIte]; rfl
    · have hmap : G.neighborFinset (Sum.inr w) = (H.neighborFinset w).map f := by
        ext (j | u) <;> simp [f, G, hw]
      rw [SimpleGraph.degree, hmap, Finset.card_map]
      simp only [hw, ↓reduceIte, add_zero]; rfl
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hsumH := H.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, Fin.sum_univ_four, hdeg_inl0, hdeg_inl1, hdeg_inl2, hdeg_inl3]
    at hsum
  simp_rw [hdeg_inr] at hsum
  rw [Finset.sum_add_distrib] at hsum
  have hite : ∑ w : V, (if w = v₀ then 2 else 0) = 2 := by simp
  rw [hite, hsumH] at hsum
  dsimp [G] at hsum
  omega

/-- Attaching `P_5` at its middle vertex to `C_{k+3}` has `|V|` edges (`n = k + 7`). -/
theorem card_edgeFinset_attachMidPathFive_cycleGraph (k : ℕ) :
    (attachMidPathFive (SimpleGraph.cycleGraph (k + 3)) 0).edgeFinset.card =
      Fintype.card (Fin 4 ⊕ Fin (k + 3)) := by
  have hcyc : (SimpleGraph.cycleGraph (k + 3)).edgeFinset.card = k + 3 := by
    have h2 := (SimpleGraph.cycleGraph (k + 3)).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : Fin (k + 3), (SimpleGraph.cycleGraph (k + 3)).degree v = 2 :=
      fun _ ↦ SimpleGraph.cycleGraph_degree_three_le
    simp_rw [hdeg] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  rw [card_edgeFinset_attachMidPathFive, hcyc]
  simp; omega

/-- **Corollary (unicyclic graphs)**: there are infinitely many connected unicyclic graphs
exhibiting PPST. -/
theorem infinite_card_unicyclic_hasPerfectPairStateTransfer :
    Set.Infinite {n : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n ∧ G.Connected ∧ G.edgeFinset.card = Fintype.card V ∧
        ∃ a b c d, HasPerfectPairStateTransfer G a b c d} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  refine ⟨Fintype.card (Fin 4 ⊕ Fin (N + 3)), ?_, ?_⟩
  · refine ⟨Fin 4 ⊕ Fin (N + 3), inferInstance, inferInstance,
      attachMidPathFive (SimpleGraph.cycleGraph (N + 3)) 0, inferInstance, rfl,
      connected_attachMidPathFive_cycleGraph N, card_edgeFinset_attachMidPathFive_cycleGraph N,
      Sum.inl 0, Sum.inl 2, Sum.inl 1, Sum.inl 3, ?_⟩
    rw [hasPerfectPairStateTransfer_def]
    exact ⟨Real.pi / 2, hasPerfectPairStateTransferAt_attachMidPathFive _ 0⟩
  · simp; omega

end AttachMidPathFive

/-! ### 2. 12-Vertex Graph Exhibiting Both PPST and Pair-PGST Without PPST (`2Fig_2`) -/

section Fig2Graph

/-- The 12-vertex graph of Figure 2 (`\label{2Fig_2}`, 1-indexed `1..12` mapped to `0..11`). -/
def fig2Graph : SimpleGraph (Fin 12) where
  Adj u v :=
    let a := min u.1 v.1
    let b := max u.1 v.1
    ((a == 0 && b == 1) || (a == 0 && b == 3) || (a == 0 && b == 4) ||
     (a == 1 && b == 2) || (a == 1 && b == 4) || (a == 1 && b == 5) ||
     (a == 1 && b == 6) || (a == 2 && b == 3) || (a == 2 && b == 5) ||
     (a == 3 && b == 4) || (a == 3 && b == 5) || (a == 3 && b == 9) ||
     (a == 6 && b == 7) || (a == 7 && b == 8) || (a == 9 && b == 10) ||
     (a == 10 && b == 11)) = true
  symm := ⟨fun u v h ↦ by simpa [Nat.min_comm, Nat.max_comm] using h⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

theorem fig2Graph_def :
    fig2Graph.Adj = fun u v : Fin 12 ↦
      let a := min u.1 v.1
      let b := max u.1 v.1
      ((a == 0 && b == 1) || (a == 0 && b == 3) || (a == 0 && b == 4) ||
       (a == 1 && b == 2) || (a == 1 && b == 4) || (a == 1 && b == 5) ||
       (a == 1 && b == 6) || (a == 2 && b == 3) || (a == 2 && b == 5) ||
       (a == 3 && b == 4) || (a == 3 && b == 5) || (a == 3 && b == 9) ||
       (a == 6 && b == 7) || (a == 7 && b == 8) || (a == 9 && b == 10) ||
       (a == 10 && b == 11)) = true := by rfl

@[simp, grind =]
theorem fig2Graph_adj (u v : Fin 12) :
    fig2Graph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 3), s(0, 4), s(1, 2), s(1, 4), s(1, 5), s(1, 6), s(2, 3),
        s(2, 5), s(3, 4), s(3, 5), s(3, 9), s(6, 7), s(7, 8), s(9, 10), s(10, 11)} :
          Finset (Sym2 (Fin 12))) := by
  rw [fig2Graph_def]; revert u v; decide

instance instDecidableRelFig2GraphAdj : DecidableRel fig2Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig2Graph_adj u v).symm

/-- In `fig2Graph`, `{0, 4}` and `{2, 5}` form isomorphic `P_2` branches. -/
theorem isIsomorphicBranches_pathGraph_two_fig2Graph :
    IsIsomorphicBranches (SimpleGraph.pathGraph 2) fig2Graph ![0, 4] ![2, 5] := by
  rw [isIsomorphicBranches_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y hy₁ hy₂
    have h1 := hy₁ 0; have h2 := hy₁ 1; have h3 := hy₂ 0; have h4 := hy₂ 1
    fin_cases x <;> fin_cases y <;> simp_all

/-- `fig2Graph` admits PPST between `(0, 2)` and `(4, 5)` at time `π / 2`. -/
theorem hasPerfectPairStateTransferAt_fig2Graph :
    HasPerfectPairStateTransferAt fig2Graph 0 2 4 5 (Real.pi / 2) :=
  isIsomorphicBranches_pathGraph_two_fig2Graph.hasPerfectPairStateTransferAt
    SimpleGraph.hasPerfectStateTransferAt_pathGraph_two

/-- In `fig2Graph`, `{8, 7, 6, 1}` and `{11, 10, 9, 3}` form isomorphic `P_4` branches. -/
theorem isIsomorphicBranches_pathGraph_four_fig2Graph :
    IsIsomorphicBranches (SimpleGraph.pathGraph 4) fig2Graph ![8, 7, 6, 1] ![11, 10, 9, 3] := by
  rw [isIsomorphicBranches_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
  · intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> decide
  · intro x y hy₁ hy₂
    have h0 := hy₁ 0; have h1 := hy₁ 1; have h2 := hy₁ 2; have h3 := hy₁ 3
    have h4 := hy₂ 0; have h5 := hy₂ 1; have h6 := hy₂ 2; have h7 := hy₂ 3
    fin_cases x <;> fin_cases y <;> simp_all

/-- `fig2Graph` admits pair-PGST between `(1, 3)` and `(8, 11)`. -/
theorem hasPrettyGoodPairStateTransfer_fig2Graph :
    HasPrettyGoodPairStateTransfer fig2Graph 1 3 8 11 :=
  isIsomorphicBranches_pathGraph_four_fig2Graph.hasPrettyGoodPairStateTransfer
    SimpleGraph.hasPrettyGoodStateTransfer_pathGraph_four_zero_three.symm

/-- `fig2Graph` has no PPST from `(1, 3)` to any pair `(c, d)`, because `P_4` has no PST. -/
theorem not_hasPerfectPairStateTransfer_fig2Graph_one_three (c d : Fin 12) :
    ¬ HasPerfectPairStateTransfer fig2Graph 1 3 c d := by
  intro hppst
  rw [hasPerfectPairStateTransfer_iff_exists_pos] at hppst
  obtain ⟨τ, hτ, hppstAt⟩ := hppst
  rw [hasPerfectPairStateTransferAt_def] at hppstAt
  obtain ⟨hlin, γ, hmul⟩ := hppstAt
  have hpgst : HasPrettyGoodPairStateTransfer fig2Graph 1 3 c d := by
    rw [hasPrettyGoodPairStateTransfer_def]
    refine ⟨γ, fun _ ↦ τ, ?_⟩
    rw [hasPrettyGoodPairStateTransferWith_def]
    exact ⟨hlin, by simp [hmul]⟩
  let ι₁ : Fin 4 → Fin 12 := ![8, 7, 6, 1]
  let ι₂ : Fin 4 → Fin 12 := ![11, 10, 9, 3]
  have hbr : IsIsomorphicBranches (SimpleGraph.pathGraph 4) fig2Graph ι₁ ι₂ :=
    isIsomorphicBranches_pathGraph_four_fig2Graph
  have hpgst3 : HasPrettyGoodPairStateTransfer fig2Graph (ι₁ 3) (ι₂ 3) c d := hpgst
  obtain ⟨b, hcases, hpgst_b, _⟩ := hbr.exists_hasPrettyGoodStateTransfer_of_pair hpgst3
  have hb_ne : (3 : Fin 4) ≠ b := by
    rintro rfl
    rw [hasPrettyGoodPairStateTransfer_def] at hpgst_b
    obtain ⟨_, _, hpgst_w⟩ := hpgst_b
    rw [hasPrettyGoodPairStateTransferWith_def, areLinearlyIndependentPairs_def] at hpgst_w
    exact hpgst_w.1.2.2 rfl
  obtain ⟨α, hcd⟩ : ∃ α : ℂ, (pairDiffVec c d : Fin 12 → ℂ) = α • pairDiffVec (ι₁ b) (ι₂ b) := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by rw [pairDiffVec_swap, neg_one_smul]⟩
  let B : Matrix (Fin 12) (Fin 4) ℂ := (branchAntiMatrix ι₁ ι₂).map Complex.ofRealHom
  have hBB : Bᵀ * B = 1 := by
    have hreal := congrArg (Matrix.map · Complex.ofRealHom)
      (transpose_branchAntiMatrix_mul_self (V := Fin 12) hbr.inj₁ hbr.inj₂ hbr.disj)
    rw [Matrix.map_mul, Matrix.transpose_map] at hreal
    ext i j
    simpa [B, Matrix.one_apply] using congrFun (congrFun hreal i) j
  have hinv_sqrt : (Real.sqrt 2 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast; field_simp [hsqrt]
  have heq : Bᵀ *ᵥ (fig2Graph.quantumWalk τ *ᵥ pairDiffVec (ι₁ 3) (ι₂ 3)) =
      Bᵀ *ᵥ ((γ * α) • pairDiffVec (ι₁ b) (ι₂ b)) := by
    change Bᵀ *ᵥ (fig2Graph.quantumWalk τ *ᵥ pairDiffVec 1 3) = _
    rw [hmul, hcd, smul_smul]
  rw [hbr.quantumWalk_mulVec_pairDiffVec τ 3, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBB,
    Matrix.one_mulVec, pairDiffVec_eq_sqrt_two_smul_branchAntiMatrix_mulVec hbr.disj,
    smul_comm (γ * α), Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hBB,
    Matrix.one_mulVec] at heq
  have heq2 := congrArg (((1 / Real.sqrt 2 : ℝ) : ℂ) • ·) heq
  rw [smul_smul, smul_comm ((1 / Real.sqrt 2 : ℝ) : ℂ) (Real.sqrt 2 : ℂ), smul_smul,
    mul_comm ((1 / Real.sqrt 2 : ℝ) : ℂ) (Real.sqrt 2 : ℂ), hinv_sqrt, one_smul, one_smul] at heq2
  have hpst : (SimpleGraph.pathGraph 4).HasPerfectStateTransfer 3 b := by
    rw [SimpleGraph.hasPerfectStateTransfer_def]
    refine ⟨τ, ?_⟩
    rw [SimpleGraph.hasPerfectStateTransferAt_iff_exists_mulVec]
    exact ⟨hb_ne, hτ, γ * α, heq2⟩
  exact SimpleGraph.not_hasPerfectStateTransfer_pathGraph_four 3 b hpst

end Fig2Graph

/-! ### 3. Complete Graphs `K_n` and `K_n \ disjoint C_4`'s -/

section CompleteGraphs

/-- No complete graph admits pretty good pair state transfer. -/
theorem not_hasPrettyGoodPairStateTransfer_completeGraph {V : Type*} [Fintype V] [DecidableEq V]
    (a b c d : V) : ¬ HasPrettyGoodPairStateTransfer (SimpleGraph.completeGraph V) a b c d := by
  intro h
  have hcp := h
  rw [hasPrettyGoodPairStateTransfer_def] at hcp
  obtain ⟨γ, t, hpgst⟩ := hcp
  have hpgst_w :
      HasWeightedPairPGSTWith ((SimpleGraph.completeGraph V).adjMatrix ℝ) a b c d γ t :=
    (hasPrettyGoodPairStateTransferWith_iff_weighted _ a b c d γ t).mp hpgst
  have hγ : ‖γ‖ = 1 :=
    hpgst_w.norm_phase_eq_one (SimpleGraph.completeGraph V).isSymm_adjMatrix
  rw [hasPrettyGoodPairStateTransferWith_def, areLinearlyIndependentPairs_def] at hpgst
  obtain ⟨⟨hab, hcd, hne⟩, htend⟩ := hpgst
  by_cases hinter : ({a, b} : Set V) ∩ {c, d} = ∅
  · let φ : SimpleGraph.completeGraph V ≃g SimpleGraph.completeGraph V :=
      SimpleGraph.Iso.completeGraph (Equiv.swap a b)
    have hca : c ≠ a := fun h1 ↦ (Set.ext_iff.mp hinter c).mp ⟨by simp [h1], by simp⟩
    have hcb : c ≠ b := fun h1 ↦ (Set.ext_iff.mp hinter c).mp ⟨by simp [h1], by simp⟩
    have hda : d ≠ a := fun h1 ↦ (Set.ext_iff.mp hinter d).mp ⟨by simp [h1], by simp⟩
    have hdb : d ≠ b := fun h1 ↦ (Set.ext_iff.mp hinter d).mp ⟨by simp [h1], by simp⟩
    have hmap_w := hpgst_w.map_aut (isWeightAut_adjMatrix _ φ)
    rw [hasWeightedPairPGSTWith_def] at hmap_w
    have hmap := hmap_w.2
    have hφa : φ.toEquiv a = b := Equiv.swap_apply_left a b
    have hφb : φ.toEquiv b = a := Equiv.swap_apply_right a b
    have hφc : φ.toEquiv c = c := Equiv.swap_apply_of_ne_of_ne hca hcb
    have hφd : φ.toEquiv d = d := Equiv.swap_apply_of_ne_of_ne hda hdb
    rw [hφa, hφb, hφc, hφd] at hmap
    rw [hasWeightedPairPGSTWith_def] at hpgst_w
    have hneg : Filter.Tendsto (fun k ↦
        ((SimpleGraph.completeGraph V).adjMatrix ℝ).quantumWalk (t k) *ᵥ pairDiffVec b a)
        Filter.atTop (𝓝 ((-γ) • pairDiffVec c d)) := by
      simpa [pairDiffVec_swap a b, Matrix.mulVec_neg, neg_smul] using hpgst_w.2.neg
    have heq := tendsto_nhds_unique hmap hneg
    have hzero : (2 * γ) • (pairDiffVec c d : V → ℂ) = 0 := by
      have hs := sub_eq_zero.mpr heq
      rw [neg_smul, sub_neg_eq_add, ← add_smul, ← two_mul] at hs
      exact hs
    rcases smul_eq_zero.mp hzero with h2γ | hvec
    · rw [(mul_eq_zero.mp h2γ).resolve_left two_ne_zero, norm_zero] at hγ
      exact zero_ne_one hγ
    · exact pairDiffVec_ne_zero hcd hvec
  · obtain ⟨w, hw1, hw2⟩ := Set.nonempty_iff_ne_empty.mpr hinter
    have hw_ab : w = a ∨ w = b := by simpa using hw1
    have hw_cd : w = c ∨ w = d := by simpa using hw2
    have hcase {x y v : V}
        (hxyv : HasPrettyGoodPairStateTransfer (SimpleGraph.completeGraph V) x y x v) :
        False := by
      have hxyv' := hxyv
      rw [hasPrettyGoodPairStateTransfer_def] at hxyv'
      obtain ⟨_, _, hxyv_w⟩ := hxyv'
      rw [hasPrettyGoodPairStateTransferWith_def, areLinearlyIndependentPairs_def] at hxyv_w
      obtain ⟨hxy, hxv, hne'⟩ := hxyv_w.1
      have hyv : y ≠ v := fun h1 ↦ hne' (by simp [h1])
      let ψ : SimpleGraph.completeGraph V ≃g SimpleGraph.completeGraph V :=
        SimpleGraph.Iso.completeGraph (Equiv.swap x y)
      have hψ_fix : ({ψ x, ψ v} : Set V) = {x, v} := by
        refine (hxyv.aut_pair_set_eq_iff ψ).mp ?_
        change ({Equiv.swap x y x, Equiv.swap x y y} : Set V) = {x, y}
        simp [Set.pair_comm]
      have hψx : ψ x = y := Equiv.swap_apply_left x y
      have hψv : ψ v = v := Equiv.swap_apply_of_ne_of_ne hxv.symm hyv.symm
      rw [hψx, hψv] at hψ_fix
      have hin : x ∈ ({y, v} : Set V) := by rw [hψ_fix]; exact Set.mem_insert x _
      rcases hin with hxy' | hxv'
      · exact hxy hxy'
      · exact hxv hxv'
    rcases hw_ab with hwa | hwb <;> rcases hw_cd with hwc | hwd
    · have heq : a = c := hwa.symm.trans hwc
      rw [← heq] at h; exact hcase h
    · have heq : a = d := hwa.symm.trans hwd
      have h' := h.swap_right; rw [← heq] at h'; exact hcase h'
    · have heq : b = c := hwb.symm.trans hwc
      have h' := h.swap_left; rw [← heq] at h'; exact hcase h'
    · have heq : b = d := hwb.symm.trans hwd
      have h' := h.swap_left.swap_right; rw [← heq] at h'; exact hcase h'

/-- Complete graph on `V` with the edges of a finset `cycles` of embedded 4-cycles removed. -/
def completeGraphMinusFourCycles (V : Type*) (cycles : Finset (Fin 4 ↪ V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ¬ ∃ e ∈ cycles, ∃ i j : Fin 4,
    (SimpleGraph.cycleGraph 4).Adj i j ∧ e i = u ∧ e j = v
  symm := ⟨fun _ _ ⟨hne, hno⟩ ↦
    ⟨hne.symm, fun ⟨e, he, i, j, hadj, hi, hj⟩ ↦ hno ⟨e, he, j, i, hadj.symm, hj, hi⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem completeGraphMinusFourCycles_def (V : Type*) (cycles : Finset (Fin 4 ↪ V)) :
    (completeGraphMinusFourCycles V cycles).Adj = fun u v ↦
      u ≠ v ∧ ¬ ∃ e ∈ cycles, ∃ i j : Fin 4,
        (SimpleGraph.cycleGraph 4).Adj i j ∧ e i = u ∧ e j = v := by rfl

@[simp, grind =]
theorem completeGraphMinusFourCycles_adj {V : Type*} (cycles : Finset (Fin 4 ↪ V))
    (u v : V) :
    (completeGraphMinusFourCycles V cycles).Adj u v ↔
      u ≠ v ∧ ¬ ∃ e ∈ cycles, ∃ i j : Fin 4,
        (SimpleGraph.cycleGraph 4).Adj i j ∧ e i = u ∧ e j = v := Iff.rfl

instance instDecidableRelCompleteGraphMinusFourCyclesAdj {V : Type*} [DecidableEq V]
    (cycles : Finset (Fin 4 ↪ V)) :
    DecidableRel (completeGraphMinusFourCycles V cycles).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ ¬ ∃ e ∈ cycles, ∃ i j : Fin 4,
      (SimpleGraph.cycleGraph 4).Adj i j ∧ e i = u ∧ e j = v)
    (completeGraphMinusFourCycles_adj cycles u v).symm

/-- **Corollary (removing disjoint `C_4`'s from `K_n`, `n ≥ 5`)**: every non-adjacent pair of
distinct vertices admits PPST at time `π / 2`. (The PPST property holds even without
`5 ≤ Fintype.card V`; see `connected_completeGraphMinusFourCycles` for connectivity when
`5 ≤ Fintype.card V`.) -/
theorem hasPerfectPairStateTransferAt_completeGraphMinusFourCycles
    {V : Type*} [Fintype V] [DecidableEq V] (cycles : Finset (Fin 4 ↪ V))
    (hdisj : ∀ e₁ ∈ cycles, ∀ e₂ ∈ cycles, e₁ ≠ e₂ →
      Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂))
    {a b : V} (hab : a ≠ b) (hnadj : ¬ (completeGraphMinusFourCycles V cycles).Adj a b) :
    ∃ c d : V, HasPerfectPairStateTransferAt (completeGraphMinusFourCycles V cycles) a b c d
      (Real.pi / 2) := by
  rw [completeGraphMinusFourCycles_adj, not_and, not_not] at hnadj
  obtain ⟨e, he, i, j, hadj, ha, hb⟩ := hnadj hab
  have hfin4 : ∀ r s : Fin 4, (SimpleGraph.cycleGraph 4).Adj r s →
      r ≠ r + 2 ∧ s ≠ s + 2 ∧ r ≠ s ∧ r ≠ s + 2 ∧ r + 2 ≠ s ∧ r + 2 ≠ s + 2 ∧
        ¬ (SimpleGraph.cycleGraph 4).Adj r (r + 2) ∧
        ¬ (SimpleGraph.cycleGraph 4).Adj s (s + 2) ∧
        (SimpleGraph.cycleGraph 4).Adj r (s + 2) ∧
        (SimpleGraph.cycleGraph 4).Adj (r + 2) s ∧
        (SimpleGraph.cycleGraph 4).Adj (r + 2) (s + 2) ∧
        ∀ k : Fin 4, k = r ∨ k = r + 2 ∨ k = s ∨ k = s + 2 := by
    intro r s hrs; fin_cases r <;> fin_cases s <;> revert hrs <;> decide
  obtain ⟨hi2, hj2, hij, hij2, hi2j, hi2j2, hn_ii2, hn_jj2, h_ij2, h_i2j, h_i2j2, hcover⟩ :=
    hfin4 i j hadj
  let G := completeGraphMinusFourCycles V cycles
  let ι₁ : Fin 2 → V := ![e i, e (i + 2)]
  let ι₂ : Fin 2 → V := ![e j, e (j + 2)]
  have cycle_eq {e' : Fin 4 ↪ V} (he' : e' ∈ cycles) {k₁ k₂ : Fin 4}
      (heq : e' k₁ = e k₂) : e' = e := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj e' he' e he hne)
      (Finset.mem_image_of_mem e' (Finset.mem_univ k₁))
      (heq ▸ Finset.mem_image_of_mem e (Finset.mem_univ k₂))
  have hno_same (u v : V) (e' : Fin 4 ↪ V) (he' : e' ∈ cycles)
      (hu : ∃ k, u = e k) (hv : v ∉ Finset.univ.image e) :
      ¬ ∃ r s : Fin 4, (SimpleGraph.cycleGraph 4).Adj r s ∧ e' r = u ∧ e' s = v := by
    rintro ⟨r, s, _, hur, hvs⟩
    obtain ⟨k, hk⟩ := hu
    have heq := cycle_eq he' (hur.trans hk)
    rw [heq] at hvs
    exact hv (hvs ▸ Finset.mem_image_of_mem e (Finset.mem_univ s))
  have hadj_antipodal (r : Fin 4) (hn : ¬ (SimpleGraph.cycleGraph 4).Adj r (r + 2))
      (hr2 : r ≠ r + 2) : G.Adj (e r) (e (r + 2)) := by
    rw [completeGraphMinusFourCycles_adj]
    refine ⟨e.injective.ne hr2, fun ⟨e', he', r', s', hadj', hr', hs'⟩ ↦ ?_⟩
    have heq := cycle_eq he' hr'
    rw [heq] at hr' hs'
    rw [e.injective hr', e.injective hs'] at hadj'
    exact hn hadj'
  have hbr : IsIsomorphicBranches (SimpleGraph.pathGraph 2) G ι₁ ι₂ := by
    rw [isIsomorphicBranches_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy; fin_cases x <;> fin_cases y
      exacts [rfl, absurd (e.injective hxy) hi2, absurd (e.injective hxy).symm hi2, rfl]
    · intro x y hxy; fin_cases x <;> fin_cases y
      exacts [rfl, absurd (e.injective hxy) hj2, absurd (e.injective hxy).symm hj2, rfl]
    · intro x y hxy; fin_cases x <;> fin_cases y
      · exact hij (e.injective hxy)
      · exact hij2 (e.injective hxy)
      · exact hi2j (e.injective hxy)
      · exact hi2j2 (e.injective hxy)
    · intro x y
      have hG : G.Adj (e i) (e (i + 2)) := hadj_antipodal i hn_ii2 hi2
      fin_cases x <;> fin_cases y <;> simp [ι₁, SimpleGraph.pathGraph_adj, hG, hG.symm]
    · intro x y
      have hG : G.Adj (e j) (e (j + 2)) := hadj_antipodal j hn_jj2 hj2
      fin_cases x <;> fin_cases y <;> simp [ι₂, SimpleGraph.pathGraph_adj, hG, hG.symm]
    · intro x y hadjxy
      rw [completeGraphMinusFourCycles_adj] at hadjxy
      apply hadjxy.2
      fin_cases x <;> fin_cases y
      · exact ⟨e, he, i, j, hadj, rfl, rfl⟩
      · exact ⟨e, he, i, j + 2, h_ij2, rfl, rfl⟩
      · exact ⟨e, he, i + 2, j, h_i2j, rfl, rfl⟩
      · exact ⟨e, he, i + 2, j + 2, h_i2j2, rfl, rfl⟩
    · intro x y hy₁ hy₂
      have hy_not : y ∉ Finset.univ.image e := by
        intro hy_mem
        rw [Finset.mem_image] at hy_mem
        obtain ⟨k, _, rfl⟩ := hy_mem
        rcases hcover k with rfl | rfl | rfl | rfl
        · exact hy₁ 0 rfl
        · exact hy₁ 1 rfl
        · exact hy₂ 0 rfl
        · exact hy₂ 1 rfl
      have hadj_out (z : V) (hz : ∃ k, z = e k) : G.Adj z y := by
        rw [completeGraphMinusFourCycles_adj]
        refine ⟨fun heq ↦ hy_not (heq ▸ hz.elim fun k hk ↦ hk ▸ Finset.mem_image_of_mem e
          (Finset.mem_univ k)), fun ⟨e', he', r', s', hadj', hr', hs'⟩ ↦
            hno_same z y e' he' hz hy_not ⟨r', s', hadj', hr', hs'⟩⟩
      have h1 : G.Adj (ι₁ x) y := hadj_out _ (by fin_cases x <;> exact ⟨_, rfl⟩)
      have h2 : G.Adj (ι₂ x) y := hadj_out _ (by fin_cases x <;> exact ⟨_, rfl⟩)
      exact iff_of_true h1 h2
  refine ⟨e (i + 2), e (j + 2), ?_⟩
  rw [← ha, ← hb]
  exact hbr.hasPerfectPairStateTransferAt SimpleGraph.hasPerfectStateTransferAt_pathGraph_two

/-- When `5 ≤ Fintype.card V` and the removed 4-cycles are pairwise vertex-disjoint,
`completeGraphMinusFourCycles V cycles` remains connected. -/
theorem connected_completeGraphMinusFourCycles {V : Type*} [Fintype V] [DecidableEq V]
    (cycles : Finset (Fin 4 ↪ V)) (hcard : 5 ≤ Fintype.card V)
    (hdisj : ∀ e₁ ∈ cycles, ∀ e₂ ∈ cycles, e₁ ≠ e₂ →
      Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)) :
    (completeGraphMinusFourCycles V cycles).Connected := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let G := completeGraphMinusFourCycles V cycles
  have hreach (u v : V) : G.Reachable u v := by
    by_cases huv : u = v
    · subst huv; rfl
    · by_cases hadj : G.Adj u v
      · exact hadj.reachable
      · rw [completeGraphMinusFourCycles_adj, not_and, not_not] at hadj
        obtain ⟨e, he, i, j, _, hu, hv⟩ := hadj huv
        have hlt : (Finset.univ.image e).card < Fintype.card V :=
          lt_of_le_of_lt Finset.card_image_le (by simp; omega)
        obtain ⟨w, hw⟩ : ∃ w : V, w ∉ Finset.univ.image e := by
          by_contra hnot; push Not at hnot
          have heq : Finset.univ.image e = Finset.univ := Finset.eq_univ_iff_forall.mpr hnot
          rw [heq, Finset.card_univ] at hlt
          exact lt_irrefl _ hlt
        have hadj_w (z : V) (hz : ∃ k, z = e k) : G.Adj z w := by
          rw [completeGraphMinusFourCycles_adj]
          refine ⟨fun heq ↦ hw (heq ▸ hz.elim fun k hk ↦ hk ▸ Finset.mem_image_of_mem e
            (Finset.mem_univ k)), ?_⟩
          rintro ⟨e', he', r', s', _, hr', hs'⟩
          obtain ⟨k, hk⟩ := hz
          have heq : e' = e := by
            by_contra hne'
            exact Finset.disjoint_left.mp (hdisj e' he' e he hne')
              (Finset.mem_image_of_mem e' (Finset.mem_univ r'))
              (hr'.trans hk ▸ Finset.mem_image_of_mem e (Finset.mem_univ k))
          rw [heq] at hs'
          exact hw (hs' ▸ Finset.mem_image_of_mem e (Finset.mem_univ s'))
        exact (hadj_w u ⟨i, hu.symm⟩).reachable.trans (hadj_w v ⟨j, hv.symm⟩).symm.reachable
  exact ⟨hreach⟩

end CompleteGraphs

/-! ### 4. Cayley Graph Family `Cay(Z_{4m} × Z_4, S)` -/

section CayleyBranchFamily

/-- Connection set `S = {(0, ±1), (±1, 0), (±1, 2), (±m, 0)} ⊆ ZMod (4 * m) × ZMod 4`. -/
def cayleyBranchSet (m : ℕ) : Set (ZMod (4 * m) × ZMod 4) :=
  {(0, 1), (0, -1), (1, 0), (-1, 0), (1, 2), (-1, 2),
    ((m : ZMod (4 * m)), 0), (-(m : ZMod (4 * m)), 0)}

theorem cayleyBranchSet_def (m : ℕ) :
    cayleyBranchSet m =
      {(0, 1), (0, -1), (1, 0), (-1, 0), (1, 2), (-1, 2),
        ((m : ZMod (4 * m)), 0), (-(m : ZMod (4 * m)), 0)} := by rfl

@[simp, grind =]
theorem mem_cayleyBranchSet_iff (m : ℕ) (x : ZMod (4 * m) × ZMod 4) :
    x ∈ cayleyBranchSet m ↔
      x = (0, 1) ∨ x = (0, -1) ∨ x = (1, 0) ∨ x = (-1, 0) ∨
        x = (1, 2) ∨ x = (-1, 2) ∨
        x = ((m : ZMod (4 * m)), 0) ∨ x = (-(m : ZMod (4 * m)), 0) := by
  simp [cayleyBranchSet_def]

instance instDecidablePredMemCayleyBranchSet (m : ℕ) :
    DecidablePred (· ∈ cayleyBranchSet m) := fun x ↦
  decidable_of_iff _ (mem_cayleyBranchSet_iff m x).symm

private lemma neg_mem_cayleyBranchSet_iff (m : ℕ) (x : ZMod (4 * m) × ZMod 4) :
    -x ∈ cayleyBranchSet m ↔ x ∈ cayleyBranchSet m := by
  have h2 : -(2 : ZMod 4) = 2 := by decide
  rw [mem_cayleyBranchSet_iff, mem_cayleyBranchSet_iff]
  rcases x with ⟨a, b⟩
  constructor <;> rintro (h | h | h | h | h | h | h | h) <;>
    simp only [Prod.neg_mk, Prod.mk.injEq, neg_eq_iff_eq_neg] at h <;>
    rcases h with ⟨ha, hb⟩ <;> subst ha <;> subst hb <;>
    simp [h2]

private lemma zmod_mul_m_ne_one {m : ℕ} (hm : 1 < m) (a : ℤ) :
    ((a * (m : ℤ) : ℤ) : ZMod (4 * m)) ≠ 1 := by
  intro h
  have hsub : (((a * (m : ℤ) - 1 : ℤ)) : ZMod (4 * m)) = 0 := by
    push_cast at h ⊢; rw [h, sub_self]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hsub
  have hdvd : (m : ℤ) ∣ a * (m : ℤ) - 1 := dvd_trans ⟨4, by push_cast; ring⟩ hsub
  have hm1 : (m : ℤ) ∣ 1 := by
    simpa using dvd_sub (dvd_mul_left (m : ℤ) a) hdvd
  have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hm1
  omega

private lemma zmod_mul_m_ne_neg_one {m : ℕ} (hm : 1 < m) (a : ℤ) :
    ((a * (m : ℤ) : ℤ) : ZMod (4 * m)) ≠ -1 := by
  intro h
  have hneg : ((((-a) * (m : ℤ) : ℤ)) : ZMod (4 * m)) = 1 := by
    push_cast at h ⊢; linear_combination -h
  exact zmod_mul_m_ne_one hm (-a) hneg

private lemma zmod_nat_mul_m_inj {m : ℕ} (hm : 1 < m) {r s : Fin 4}
    (h : ((r.1 : ZMod (4 * m)) * (m : ZMod (4 * m))) =
      ((s.1 : ZMod (4 * m)) * (m : ZMod (4 * m)))) : r = s := by
  have h0 : ((((r.1 : ℤ) - (s.1 : ℤ)) * (m : ℤ) : ℤ) : ZMod (4 * m)) = 0 := by
    push_cast; linear_combination h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hdvd : (4 : ℤ) ∣ (r.1 : ℤ) - (s.1 : ℤ) := by
    rcases h0 with ⟨k, hk⟩
    push_cast at hk
    refine ⟨k, mul_right_cancel₀ (by omega : (m : ℤ) ≠ 0) (by linarith)⟩
  have hr := r.2; have hs := s.2
  have hrs : (r.1 : ℤ) = (s.1 : ℤ) := by
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    linarith
  exact Fin.ext (by omega)

private lemma cayley_add_adj_iff (m : ℕ) (u v : ZMod (4 * m) × ZMod 4) :
    (SimpleGraph.addCayley (cayleyBranchSet m)).Adj u v ↔
      u ≠ v ∧ v - u ∈ cayleyBranchSet m := by
  rw [SimpleGraph.addCayley_adj]
  refine and_congr_right fun _ ↦ ?_
  have h1 : -u + v = v - u := by abel
  have h2 : -v + u = -(v - u) := by abel
  rw [h1, h2, neg_mem_cayleyBranchSet_iff, or_self]

private lemma cayley_coset_adj_iff {m : ℕ} (hm : 1 < m) (j : ZMod (4 * m)) (l : ZMod 4)
    (r s : Fin 4) :
    (SimpleGraph.addCayley (cayleyBranchSet m)).Adj
        (j + (r.1 : ZMod (4 * m)) * (m : ZMod (4 * m)), l)
        (j + (s.1 : ZMod (4 * m)) * (m : ZMod (4 * m)), l) ↔
      (SimpleGraph.cycleGraph 4).Adj r s := by
  have hm_ne0 : (m : ZMod (4 * m)) ≠ 0 := by
    intro h0
    have hz : ((1 * (m : ℤ) : ℤ) : ZMod (4 * m)) = 0 := by push_cast; simpa using h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    have hle := Int.le_of_dvd (by omega) hz
    omega
  have hc4_diff : (SimpleGraph.cycleGraph 4).Adj r s ↔
      ((s.1 : ZMod (4 * m)) - (r.1 : ZMod (4 * m))) * (m : ZMod (4 * m)) =
        (m : ZMod (4 * m)) ∨
      ((s.1 : ZMod (4 * m)) - (r.1 : ZMod (4 * m))) * (m : ZMod (4 * m)) =
        -(m : ZMod (4 * m)) := by
    have hstep : (SimpleGraph.cycleGraph 4).Adj r s ↔
        (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) ∨ (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) ∨
        (r = 2 ∧ s = 3) ∨ (r = 3 ∧ s = 2) ∨ (r = 3 ∧ s = 0) ∨ (r = 0 ∧ s = 3) := by
      revert r s; decide
    have h3 : (3 : ZMod (4 * m)) * (m : ZMod (4 * m)) = -(m : ZMod (4 * m)) := by
      have hz : ((4 * (m : ℤ) : ℤ) : ZMod (4 * m)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨1, by push_cast; ring⟩
      push_cast at hz; linear_combination hz
    have h2 : (2 : ZMod (4 * m)) * (m : ZMod (4 * m)) ≠ (m : ZMod (4 * m)) ∧
        (2 : ZMod (4 * m)) * (m : ZMod (4 * m)) ≠ -(m : ZMod (4 * m)) := by
      refine ⟨fun h ↦ hm_ne0 (by linear_combination h), fun h ↦ ?_⟩
      have hz : ((3 * (m : ℤ) : ℤ) : ZMod (4 * m)) = 0 := by push_cast; linear_combination h
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
      have hle := Int.le_of_dvd (by omega) hz
      omega
    have hm2 : -(2 * (m : ZMod (4 * m))) ≠ (m : ZMod (4 * m)) ∧
        -(2 * (m : ZMod (4 * m))) ≠ -(m : ZMod (4 * m)) :=
      ⟨fun h ↦ h2.2 (by linear_combination -h), fun h ↦ h2.1 (by linear_combination -h)⟩
    have hdiff2 : (3 : ZMod (4 * m)) - 1 = 2 ∧ (1 : ZMod (4 * m)) - 3 = -2 :=
      ⟨by ring, by ring⟩
    have hdiff1 : (2 : ZMod (4 * m)) - 1 = 1 ∧ (3 : ZMod (4 * m)) - 2 = 1 ∧
        (1 : ZMod (4 * m)) - 2 = -1 ∧ (2 : ZMod (4 * m)) - 3 = -1 :=
      ⟨by ring, by ring, by ring, by ring⟩
    rw [hstep]
    fin_cases r <;> fin_cases s <;>
      simp [hm_ne0, hm_ne0.symm, h2, h3, hm2, hdiff2, hdiff1]
  rw [cayley_add_adj_iff]
  have hsub : (j + (s.1 : ZMod (4 * m)) * m, l) - (j + (r.1 : ZMod (4 * m)) * m, l) =
      (((s.1 : ZMod (4 * m)) - (r.1 : ZMod (4 * m))) * (m : ZMod (4 * m)), 0) := by
    ext <;> simp; ring
  rw [hsub, mem_cayleyBranchSet_iff]
  constructor
  · rintro ⟨_, hmem⟩
    rcases hmem with h | h | h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h
    · exact absurd h.2.symm (by decide)
    · exact absurd h.2.symm (by decide)
    · exact absurd (by push_cast; simpa using h.1) (zmod_mul_m_ne_one hm ((s.1 : ℤ) - r.1))
    · exact absurd (by push_cast; simpa using h.1)
        (zmod_mul_m_ne_neg_one hm ((s.1 : ℤ) - r.1))
    · exact absurd h.2.symm (by decide)
    · exact absurd h.2.symm (by decide)
    · exact hc4_diff.mpr (Or.inl h.1)
    · exact hc4_diff.mpr (Or.inr h.1)
  · intro hrs
    refine ⟨fun heq ↦ ?_, ?_⟩
    · have hrs_eq := zmod_nat_mul_m_inj hm (add_left_cancel (Prod.mk.inj heq).1)
      subst hrs_eq
      exact (SimpleGraph.cycleGraph 4).loopless.irrefl r hrs
    · rcases hc4_diff.mp hrs with h | h
      · right; right; right; right; right; right; left; exact Prod.ext h rfl
      · right; right; right; right; right; right; right; exact Prod.ext h rfl

/-- For `1 < m`, each pair of parallel `C_4` cosets at `(j, k)` and `(j, k + 2)` forms isomorphic
branches of `Cay(Z_{4m} × Z_4, S)`. -/
theorem isIsomorphicBranches_cycleGraph_four_cayley {m : ℕ} (hm : 1 < m) (j : ZMod (4 * m))
    (k : ZMod 4) :
    IsIsomorphicBranches (SimpleGraph.cycleGraph 4)
      (SimpleGraph.addCayley (cayleyBranchSet m))
      (fun r : Fin 4 ↦ (j + (r.1 : ZMod (4 * m)) * (m : ZMod (4 * m)), k))
      (fun r : Fin 4 ↦ (j + (r.1 : ZMod (4 * m)) * (m : ZMod (4 * m)), k + 2)) := by
  let ι₁ : Fin 4 → ZMod (4 * m) × ZMod 4 :=
    fun r ↦ (j + (r.1 : ZMod (4 * m)) * (m : ZMod (4 * m)), k)
  let ι₂ : Fin 4 → ZMod (4 * m) × ZMod 4 :=
    fun r ↦ (j + (r.1 : ZMod (4 * m)) * (m : ZMod (4 * m)), k + 2)
  have h2_z4 : (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ -1 := by decide
  rw [isIsomorphicBranches_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r s hrs; exact zmod_nat_mul_m_inj hm (add_left_cancel (Prod.mk.inj hrs).1)
  · intro r s hrs; exact zmod_nat_mul_m_inj hm (add_left_cancel (Prod.mk.inj hrs).1)
  · intro r s hrs
    have hsnd : k + 0 = k + 2 := (add_zero k).trans (Prod.mk.inj hrs).2
    exact h2_z4.1 (add_left_cancel hsnd).symm
  · intro r s; exact cayley_coset_adj_iff hm j k r s
  · intro r s; exact cayley_coset_adj_iff hm j (k + 2) r s
  · intro r s hadj
    rw [cayley_add_adj_iff] at hadj
    have hsub : ι₂ s - ι₁ r =
        (((s.1 : ZMod (4 * m)) - (r.1 : ZMod (4 * m))) * (m : ZMod (4 * m)), (2 : ZMod 4)) := by
      ext <;> simp [ι₁, ι₂]; ring
    rw [hsub, mem_cayleyBranchSet_iff] at hadj
    rcases hadj.2 with h | h | h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h
    · exact h2_z4.2.1 h.2
    · exact h2_z4.2.2 h.2
    · exact h2_z4.1 h.2
    · exact h2_z4.1 h.2
    · exact zmod_mul_m_ne_one hm ((s.1 : ℤ) - r.1) (by push_cast; simpa using h.1)
    · exact zmod_mul_m_ne_neg_one hm ((s.1 : ℤ) - r.1) (by push_cast; simpa using h.1)
    · exact h2_z4.1 h.2
    · exact h2_z4.1 h.2
  · rintro r ⟨x, l⟩ hy₁ hy₂
    rw [cayley_add_adj_iff, cayley_add_adj_iff]
    refine and_congr (iff_of_true (hy₁ r).symm (hy₂ r).symm) ?_
    set δ₁ : ZMod (4 * m) := x - (j + (r.1 : ZMod (4 * m)) * (m : ZMod (4 * m)))
    set δ₂ : ZMod 4 := l - k
    have hsub1 : (x, l) - ι₁ r = (δ₁, δ₂) := rfl
    have hsub2 : (x, l) - ι₂ r = (δ₁, δ₂ + 2) := by
      ext
      · rfl
      · simp only [Prod.snd_sub, ι₂, δ₂]
        have h2eq : (2 : ZMod 4) + 2 = 0 := by decide
        linear_combination -h2eq
    rw [hsub1, hsub2]
    have hnot_m (hl : l = k ∨ l = k + 2) :
        δ₁ ≠ (m : ZMod (4 * m)) ∧ δ₁ ≠ -(m : ZMod (4 * m)) := by
      have hstep (a : ℤ) (ha : δ₁ = (a * (m : ℤ) : ℤ)) :
          ∃ s : Fin 4, x = j + (s.1 : ZMod (4 * m)) * (m : ZMod (4 * m)) := by
        have hx : x = j + (((r.1 : ℤ) + a : ℤ) * (m : ℤ) : ℤ) := by
          have ha' : x - (j + (r.1 : ZMod (4 * m)) * m) = (a : ZMod (4 * m)) * m := by
            simpa [δ₁] using ha
          push_cast; linear_combination ha'
        let q := (((r.1 : ℤ) + a) % 4).toNat
        have hq4 : q < 4 := by
          have hmod := Int.emod_lt_of_pos ((r.1 : ℤ) + a) (by decide : (0 : ℤ) < 4)
          have hnn := Int.emod_nonneg ((r.1 : ℤ) + a) (by decide : (4 : ℤ) ≠ 0)
          omega
        refine ⟨⟨q, hq4⟩, ?_⟩
        have hdiv : (4 : ℤ) ∣ (((r.1 : ℤ) + a) - (q : ℤ)) := by
          have hnn := Int.emod_nonneg ((r.1 : ℤ) + a) (by decide : (4 : ℤ) ≠ 0)
          rw [Int.ofNat_toNat, max_eq_left hnn]
          exact ⟨((r.1 : ℤ) + a) / 4,
            by have := Int.mul_ediv_add_emod ((r.1 : ℤ) + a) 4; linarith⟩
        rcases hdiv with ⟨t, ht⟩
        have hz : ((4 * (m : ℤ) : ℤ) : ZMod (4 * m)) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨1, by push_cast; ring⟩
        have hdiff : ((((r.1 : ℤ) + a : ℤ) * (m : ℤ) : ℤ) : ZMod (4 * m)) =
            (q : ZMod (4 * m)) * (m : ZMod (4 * m)) := by
          have h1 : (((r.1 : ℤ) + a) - (q : ℤ)) * (m : ℤ) = t * (4 * (m : ℤ)) := by
            rw [ht]; ring
          have h2 := congrArg (Int.cast (R := ZMod (4 * m))) h1
          push_cast at h2 hz ⊢
          rw [hz, mul_zero] at h2
          linear_combination h2
        rw [hx, hdiff]
      refine ⟨fun hm_eq ↦ ?_, fun hnm_eq ↦ ?_⟩
      · obtain ⟨s, hs⟩ := hstep 1 (by simpa using hm_eq)
        rcases hl with rfl | rfl
        · exact hy₁ s (Prod.ext hs rfl)
        · exact hy₂ s (Prod.ext hs rfl)
      · obtain ⟨s, hs⟩ := hstep (-1) (by simpa using hnm_eq)
        rcases hl with rfl | rfl
        · exact hy₁ s (Prod.ext hs rfl)
        · exact hy₂ s (Prod.ext hs rfl)
    have hz4 : ((0 : ZMod 4) ≠ 1) ∧ ((0 : ZMod 4) ≠ -1) ∧ ((0 : ZMod 4) ≠ 2) ∧
        ((1 : ZMod 4) ≠ 0) ∧ ((1 : ZMod 4) ≠ -1) ∧ ((1 : ZMod 4) ≠ 2) ∧
        ((2 : ZMod 4) ≠ 0) ∧ ((2 : ZMod 4) ≠ 1) ∧ ((2 : ZMod 4) ≠ -1) ∧
        ((-1 : ZMod 4) ≠ 0) ∧ ((-1 : ZMod 4) ≠ 1) ∧ ((-1 : ZMod 4) ≠ 2) ∧
        ((0 : ZMod 4) + 2 = 2) ∧ ((1 : ZMod 4) + 2 = -1) ∧
        ((2 : ZMod 4) + 2 = 0) ∧ ((-1 : ZMod 4) + 2 = 1) := by decide
    have hd_cases : ∀ d : ZMod 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = -1 := by
      intro d; fin_cases d
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr <| Or.inr <| Or.inr <| by exact (by decide : (3 : ZMod 4) = -1)
    rcases hd_cases δ₂ with hd | hd | hd | hd
    · obtain ⟨hnm, hnneg⟩ := hnot_m (Or.inl (sub_eq_zero.mp hd))
      rw [hd, mem_cayleyBranchSet_iff, mem_cayleyBranchSet_iff]
      simp [hz4, hnm, hnneg]
    · rw [hd, mem_cayleyBranchSet_iff, mem_cayleyBranchSet_iff]
      simp [hz4]
    · obtain ⟨hnm, hnneg⟩ := hnot_m (Or.inr ((eq_add_of_sub_eq hd).trans (add_comm _ _)))
      rw [hd, mem_cayleyBranchSet_iff, mem_cayleyBranchSet_iff]
      simp [hz4, hnm, hnneg]
    · rw [hd, mem_cayleyBranchSet_iff, mem_cayleyBranchSet_iff]
      simp [hz4]

/-- **Corollary (Cayley family)**: for `1 < m`, `Cay(Z_{4m} × Z_4, S)` exhibits PPST between
`((j, k), (j, k + 2))` and `((j + 2m, k), (j + 2m, k + 2))` at time `π / 2`. -/
theorem hasPerfectPairStateTransferAt_cayley_zmod (m : ℕ) [NeZero (4 * m)] (hm : 1 < m)
    (j : ZMod (4 * m)) (k : ZMod 4) :
    HasPerfectPairStateTransferAt (SimpleGraph.addCayley (cayleyBranchSet m))
      (j, k) (j, k + 2)
      (j + 2 * (m : ZMod (4 * m)), k) (j + 2 * (m : ZMod (4 * m)), k + 2) (Real.pi / 2) := by
  have hppst := (isIsomorphicBranches_cycleGraph_four_cayley hm j k).hasPerfectPairStateTransferAt
    SimpleGraph.hasPerfectStateTransferAt_cycleGraph_four_zero_two
  simpa using hppst

end CayleyBranchFamily

/-! ### 5. Sedentary Vertices in `K_n` and Non-Existence of PPST in `K_n + K_1 + K_n` -/

section SedentaryAndJoinApex

/-- Every vertex in `K_n` (`n ≥ 3`) is `(1 - 2 / n)`-sedentary. -/
theorem isSedentaryVertex_completeGraph {n : ℕ} (hn : 3 ≤ n) (a : Fin n) :
    IsSedentaryVertex (SimpleGraph.completeGraph (Fin n)) a (1 - 2 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hC_pos : 0 < 1 - 2 / (n : ℝ) := by
    rw [sub_pos, div_lt_one hn_pos]
    exact_mod_cast (by omega : 2 < n)
  have hC_le : 1 - 2 / (n : ℝ) ≤ 1 := by rw [sub_le_self_iff]; positivity
  rw [isSedentaryVertex_def]
  refine ⟨hC_pos, hC_le, fun t _ ↦ ?_⟩
  let G := SimpleGraph.completeGraph (Fin n)
  let v₁ : Fin n → ℝ := fun _ ↦ 1
  let v₂ : Fin n → ℝ := fun i ↦ if i = a then (n : ℝ) - 1 else -1
  have hv₁ : G.adjMatrix ℝ *ᵥ v₁ = ((n : ℝ) - 1) • v₁ := by
    ext i
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    have hnf : G.neighborFinset i = Finset.univ.erase i := by ext j; simp [G, ne_comm]
    rw [hnf, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [v₁, Pi.smul_apply, smul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsum_v₂ : ∑ j : Fin n, v₂ j = 0 := by
    rw [← Finset.add_sum_erase Finset.univ v₂ (Finset.mem_univ a)]
    have hcongr : ∑ j ∈ Finset.univ.erase a, v₂ j = ∑ _ ∈ Finset.univ.erase a, (-1 : ℝ) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [v₂, Finset.ne_of_mem_erase hj]
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    simp [v₂]
  have hv₂ : G.adjMatrix ℝ *ᵥ v₂ = (-1 : ℝ) • v₂ := by
    ext i
    rw [SimpleGraph.adjMatrix_mulVec_apply]
    have hnf : G.neighborFinset i = Finset.univ.erase i := by ext j; simp [G, ne_comm]
    rw [hnf, Finset.sum_erase_eq_sub (Finset.mem_univ i), hsum_v₂, zero_sub]; simp
  have hw₁ := G.quantumWalk_mulVec_of_adjMatrix_mulVec hv₁ t
  have hw₂ := G.quantumWalk_mulVec_of_adjMatrix_mulVec hv₂ t
  have hadd : (fun u : Fin n ↦ (v₁ u : ℂ)) + (fun u : Fin n ↦ (v₂ u : ℂ)) =
      (n : ℂ) • (Pi.single a 1 : Fin n → ℂ) := by
    ext u; by_cases hu : u = a <;> simp [v₁, v₂, hu]
  have hmul : G.quantumWalk t *ᵥ ((n : ℂ) • (Pi.single a 1 : Fin n → ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (((n : ℝ) - 1 : ℝ) : ℂ)) • (fun u ↦ (v₁ u : ℂ)) +
        Complex.exp (Complex.I * (t : ℂ) * ((-1 : ℝ) : ℂ)) • (fun u ↦ (v₂ u : ℂ)) := by
    rw [← hadd, Matrix.mulVec_add, hw₁, hw₂]
  have ha_eq := congrFun hmul a
  simp only [Matrix.mulVec_smul, Pi.smul_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Pi.add_apply, smul_eq_mul, v₁, v₂, ↓reduceIte, Complex.ofReal_one, mul_one,
    Complex.ofReal_sub, Complex.ofReal_natCast] at ha_eq
  have hnorm_exp (r : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ) * (r : ℂ))‖ = 1 := by
    rw [show Complex.I * (t : ℂ) * (r : ℂ) = ((t * r : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hm1_norm : ‖((n : ℂ) - 1)‖ = (n : ℝ) - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg]
    linarith [show (3 : ℝ) ≤ n from by exact_mod_cast hn]
  have htri : ‖Complex.exp (Complex.I * (t : ℂ) * ((-1 : ℝ) : ℂ)) * ((n : ℂ) - 1)‖ ≤
      ‖Complex.exp (Complex.I * (t : ℂ) * ((n : ℂ) - 1)) +
          Complex.exp (Complex.I * (t : ℂ) * ((-1 : ℝ) : ℂ)) * ((n : ℂ) - 1)‖ +
        ‖-Complex.exp (Complex.I * (t : ℂ) * ((n : ℂ) - 1))‖ := by
    simpa [add_assoc, add_neg_cancel, add_zero] using norm_add_le
      (Complex.exp (Complex.I * (t : ℂ) * ((n : ℂ) - 1)) +
        Complex.exp (Complex.I * (t : ℂ) * ((-1 : ℝ) : ℂ)) * ((n : ℂ) - 1))
      (-Complex.exp (Complex.I * (t : ℂ) * ((n : ℂ) - 1)))
  have hsum_norm :
      ‖Complex.exp (Complex.I * (t : ℂ) * ((n : ℂ) - 1)) +
        Complex.exp (Complex.I * (t : ℂ) * ((-1 : ℝ) : ℂ)) * ((n : ℂ) - 1)‖ =
        (n : ℝ) * ‖G.quantumWalk t a a‖ := by
    rw [← ha_eq, norm_mul, Complex.norm_natCast]
  rw [norm_mul, hnorm_exp (-1), one_mul, hm1_norm, hsum_norm, norm_neg,
    show (n : ℂ) - 1 = (((n : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
    hnorm_exp ((n : ℝ) - 1)] at htri
  have hle : (n : ℝ) - 2 ≤ (n : ℝ) * ‖G.quantumWalk t a a‖ := by linarith
  have hdiv := div_le_div_of_nonneg_right hle hn_pos.le
  rw [sub_div, div_self hn_pos.ne', mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
  exact hdiv

private lemma mem_pairEigenvalueSupport_of_mulVec_of_dotProduct_ne_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} {θ : ℝ} {z : V → ℝ}
    (hz : G.adjMatrix ℝ *ᵥ z = θ • z) (hdot : z ⬝ᵥ (pairDiffVec a b : V → ℝ) ≠ 0) :
    θ ∈ pairEigenvalueSupport G a b := by
  rw [mem_pairEigenvalueSupport_iff]
  intro h0
  have hcontra : (G.spectralProj θ *ᵥ (pairDiffVec a b : V → ℝ)) ⬝ᵥ z = 0 := by
    rw [h0, zero_dotProduct]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← G.spectralProj_transpose θ,
    Matrix.vecMul_transpose, G.spectralProj_mulVec_eq_self hz] at hcontra
  exact hdot hcontra

/-- Non-existence of PPST in `K_n + K_1 + K_n` (`n ≥ 3`) for all vertex pairs. -/
theorem not_hasPerfectPairStateTransfer_completeJoinApexComplete {n : ℕ} (hn : 3 ≤ n)
    (a b c d : (Fin n ⊕ Fin n) ⊕ Unit) :
    ¬ HasPerfectPairStateTransfer
      (((SimpleGraph.completeGraph (Fin n)) ⊕g (SimpleGraph.completeGraph (Fin n))).join
        (⊤ : SimpleGraph Unit)) a b c d := by
  let G := ((SimpleGraph.completeGraph (Fin n)) ⊕g (SimpleGraph.completeGraph (Fin n))).join
    (⊤ : SimpleGraph Unit)
  let swapIso : G ≃g G :=
    SimpleGraph.Iso.joinCongr SimpleGraph.Iso.sumComm (SimpleGraph.Iso.refl)
  have same_left_contra : ∀ {i j : Fin n} {c' d' : (Fin n ⊕ Fin n) ⊕ Unit},
      HasPerfectPairStateTransfer G (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) c' d' →
        False := by
    intro i j c' d' hppst
    rw [hasPerfectPairStateTransfer_def] at hppst
    obtain ⟨τ, hppstAt⟩ := hppst
    rw [hasPerfectPairStateTransferAt_def, areLinearlyIndependentPairs_def] at hppstAt
    obtain ⟨hlin, γ, hmul⟩ := hppstAt
    have hij : i ≠ j := fun h ↦ hlin.1 (by simp [h])
    have heig : G.adjMatrix ℝ *ᵥ (pairDiffVec (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))) =
        (-1 : ℝ) • pairDiffVec (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) := by
      ext w
      rw [pairDiffVec_def, Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      simp only [Pi.sub_apply, Matrix.col_apply, SimpleGraph.adjMatrix_apply,
        Pi.smul_apply, smul_eq_mul]
      rcases w with (x | x) | ⟨⟩
      · by_cases hxi : x = i <;> by_cases hxj : x = j <;>
          simp [G, hxi, hxj, hij, hij.symm, SimpleGraph.join_adj_inl]
      · simp [G, SimpleGraph.join_adj_inl]
      · simp [G, SimpleGraph.join_adj_inr_inl]
    have hw := G.quantumWalk_mulVec_of_adjMatrix_mulVec heig τ
    have hcast : (fun u ↦ ((pairDiffVec (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) :
        (Fin n ⊕ Fin n) ⊕ Unit → ℝ) u : ℂ)) =
        pairDiffVec (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) := by
      ext u; simp [pairDiffVec_apply, apply_ite Complex.ofReal]
    rw [hcast, hmul] at hw
    obtain ⟨lam0, hlam0, hhw⟩ : ∃ lam0 : ℂ, lam0 ≠ 0 ∧
        γ • pairDiffVec c' d' =
          lam0 • pairDiffVec (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) :=
      ⟨_, Complex.exp_ne_zero _, hw⟩
    have hw' := congrArg (lam0⁻¹ • ·) hhw.symm
    rw [smul_smul, inv_mul_cancel₀ hlam0, one_smul, smul_smul] at hw'
    rcases (pairDiffVec_eq_smul_iff hlin.1 hlin.2.1 _).mp hw' with
      ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact hlin.2.2 rfl
    · exact hlin.2.2 (Set.pair_comm _ _)
  have opp_contra : ∀ {i j : Fin n} {c' d' : (Fin n ⊕ Fin n) ⊕ Unit},
      HasPerfectPairStateTransfer G (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr j)) c' d' →
        False := by
    intro i j c' d' hppst
    let ι₁ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun x ↦ Sum.inl (Sum.inl x)
    let ι₂ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun x ↦ Sum.inl (Sum.inr (Equiv.swap i j x))
    have hbr : IsIsomorphicBranches (SimpleGraph.completeGraph (Fin n)) G ι₁ ι₂ := by
      rw [isIsomorphicBranches_def]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x y hxy; exact Sum.inl.inj (Sum.inl.inj hxy)
      · intro x y hxy; exact (Equiv.swap i j).injective (Sum.inr.inj (Sum.inl.inj hxy))
      · intro x y hxy; cases Sum.inl.inj hxy
      · intro x y; simp [ι₁, G, SimpleGraph.join_adj_inl]
      · intro x y; simp [ι₂, G, SimpleGraph.join_adj_inl, (Equiv.swap i j).injective.ne_iff]
      · intro x y; simp [ι₁, ι₂, G, SimpleGraph.join_adj_inl]
      · intro x w hw₁ hw₂
        rcases w with (z | z) | ⟨⟩
        · exact absurd rfl (hw₁ z)
        · exact absurd (by simp [ι₂]) (hw₂ ((Equiv.swap i j).symm z))
        · simp [ι₁, ι₂, G, SimpleGraph.join_adj_inl_inr]
    have hno := hbr.not_hasPrettyGoodPairStateTransfer_of_sedentary
      (isSedentaryVertex_completeGraph hn i) c' d'
    have heq2 : ι₂ i = Sum.inl (Sum.inr j) := by simp [ι₂]
    rw [heq2] at hno
    exact hno hppst.hasPrettyGoodPairStateTransfer
  have apex_contra : ∀ {i : Fin n} {c' d' : (Fin n ⊕ Fin n) ⊕ Unit},
      HasPerfectPairStateTransfer G (Sum.inr ()) (Sum.inl (Sum.inl i)) c' d' → False := by
    intro i c' d' hppst
    obtain ⟨τ, _, hper⟩ := (isPairPeriodic_iff_exists_pos G _ _).mp hppst.isPairPeriodic
    let D : ℕ := n ^ 2 + 6 * n + 1
    let s : ℝ := Real.sqrt (D : ℝ)
    have hs_sq : s ^ 2 = (n : ℝ) ^ 2 + 6 * (n : ℝ) + 1 := by
      rw [Real.sq_sqrt (by positivity)]; simp [D]
    let θ₀ : ℝ := (n : ℝ) - 1
    let θ₁ : ℝ := ((n : ℝ) - 1 + s) / 2
    let θ₂ : ℝ := ((n : ℝ) - 1 - s) / 2
    let z₀ : (Fin n ⊕ Fin n) ⊕ Unit → ℝ := fun w ↦ match w with
      | Sum.inl (Sum.inl _) => 1
      | Sum.inl (Sum.inr _) => -1
      | Sum.inr () => 0
    let eigVec (θ : ℝ) : (Fin n ⊕ Fin n) ⊕ Unit → ℝ := fun w ↦ match w with
      | Sum.inl _ => 1
      | Sum.inr () => θ - ((n : ℝ) - 1)
    let f₁ : Fin n ↪ (Fin n ⊕ Fin n) ⊕ Unit :=
      ⟨fun y ↦ Sum.inl (Sum.inl y), fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)⟩
    let f₂ : Fin n ↪ (Fin n ⊕ Fin n) ⊕ Unit :=
      ⟨fun y ↦ Sum.inl (Sum.inr y), fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)⟩
    have hf₁ (y : Fin n) : f₁ y = Sum.inl (Sum.inl y) := rfl
    have hf₂ (y : Fin n) : f₂ y = Sum.inl (Sum.inr y) := rfl
    have hG_deg_sum_inl_l (x : Fin n) (f : (Fin n ⊕ Fin n) ⊕ Unit → ℝ) :
        ∑ u ∈ G.neighborFinset (Sum.inl (Sum.inl x)), f u =
          f (Sum.inr ()) + ∑ y ∈ Finset.univ.erase x, f (Sum.inl (Sum.inl y)) := by
      have hnf : G.neighborFinset (Sum.inl (Sum.inl x)) =
          insert (Sum.inr ()) ((Finset.univ.erase x).map f₁) := by
        ext u; rcases u with (y | y) | ⟨⟩ <;>
          simp [G, SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inl_inr, hf₁, ne_comm]
      rw [hnf, Finset.sum_insert (by simp [hf₁]), Finset.sum_map]; rfl
    have hG_deg_sum_inl_r (x : Fin n) (f : (Fin n ⊕ Fin n) ⊕ Unit → ℝ) :
        ∑ u ∈ G.neighborFinset (Sum.inl (Sum.inr x)), f u =
          f (Sum.inr ()) + ∑ y ∈ Finset.univ.erase x, f (Sum.inl (Sum.inr y)) := by
      have hnf : G.neighborFinset (Sum.inl (Sum.inr x)) =
          insert (Sum.inr ()) ((Finset.univ.erase x).map f₂) := by
        ext u; rcases u with (y | y) | ⟨⟩ <;>
          simp [G, SimpleGraph.join_adj_inl, SimpleGraph.join_adj_inl_inr, hf₂, ne_comm]
      rw [hnf, Finset.sum_insert (by simp [hf₂]), Finset.sum_map]; rfl
    have hG_deg_sum_inr (f : (Fin n ⊕ Fin n) ⊕ Unit → ℝ) :
        ∑ u ∈ G.neighborFinset (Sum.inr ()), f u =
          (∑ y : Fin n, f (Sum.inl (Sum.inl y))) + (∑ y : Fin n, f (Sum.inl (Sum.inr y))) := by
      have hnf : G.neighborFinset (Sum.inr ()) =
          (Finset.univ.map f₁) ∪ (Finset.univ.map f₂) := by
        ext u; rcases u with (y | y) | ⟨⟩ <;>
          simp [G, SimpleGraph.join_adj_inr_inl, hf₁, hf₂]
      have hdisj : Disjoint (Finset.univ.map f₁) (Finset.univ.map f₂) := by
        rw [Finset.disjoint_left]; simp [hf₁, hf₂]
      rw [hnf, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; rfl
    have heig₀ : G.adjMatrix ℝ *ᵥ z₀ = θ₀ • z₀ := by
      ext w
      rw [SimpleGraph.adjMatrix_mulVec_apply]
      rcases w with (x | x) | ⟨⟩
      · rw [hG_deg_sum_inl_l]
        simp only [z₀, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, zero_add, Pi.smul_apply,
          smul_eq_mul, θ₀]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      · rw [hG_deg_sum_inl_r]
        simp only [z₀, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add, Pi.smul_apply,
          smul_eq_mul, θ₀]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      · rw [hG_deg_sum_inr]; simp [z₀]
    have heig_quad {θ : ℝ} (hquad : θ * (θ - ((n : ℝ) - 1)) = 2 * (n : ℝ)) :
        G.adjMatrix ℝ *ᵥ eigVec θ = θ • eigVec θ := by
      ext w
      rw [SimpleGraph.adjMatrix_mulVec_apply]
      rcases w with (x | x) | ⟨⟩
      · rw [hG_deg_sum_inl_l]
        simp only [eigVec, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Pi.smul_apply, smul_eq_mul]
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      · rw [hG_deg_sum_inl_r]
        simp only [eigVec, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Pi.smul_apply, smul_eq_mul]
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
      · rw [hG_deg_sum_inr]
        simp only [eigVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one, Pi.smul_apply, smul_eq_mul]
        linarith
    have hq₁ : θ₁ * (θ₁ - ((n : ℝ) - 1)) = 2 * (n : ℝ) := by
      dsimp [θ₁]; linear_combination (1 / 4 : ℝ) * hs_sq
    have hq₂ : θ₂ * (θ₂ - ((n : ℝ) - 1)) = 2 * (n : ℝ) := by
      dsimp [θ₂]; linear_combination (1 / 4 : ℝ) * hs_sq
    have hdot (f : (Fin n ⊕ Fin n) ⊕ Unit → ℝ) :
        f ⬝ᵥ (pairDiffVec (Sum.inr ()) (Sum.inl (Sum.inl i)) : _ → ℝ) =
          f (Sum.inr ()) - f (Sum.inl (Sum.inl i)) := by
      rw [pairDiffVec_def, dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one]
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hmem₀ : θ₀ ∈ pairEigenvalueSupport G (Sum.inr ()) (Sum.inl (Sum.inl i)) :=
      mem_pairEigenvalueSupport_of_mulVec_of_dotProduct_ne_zero G heig₀ <| by rw [hdot]; simp [z₀]
    have hmem₁ : θ₁ ∈ pairEigenvalueSupport G (Sum.inr ()) (Sum.inl (Sum.inl i)) :=
      mem_pairEigenvalueSupport_of_mulVec_of_dotProduct_ne_zero G (heig_quad hq₁) <| by
        rw [hdot]; simp only [eigVec]; intro h; rw [show θ₁ = n by linarith] at hq₁; linarith
    have hmem₂ : θ₂ ∈ pairEigenvalueSupport G (Sum.inr ()) (Sum.inl (Sum.inl i)) :=
      mem_pairEigenvalueSupport_of_mulVec_of_dotProduct_ne_zero G (heig_quad hq₂) <| by
        rw [hdot]; simp only [eigVec]; intro h; rw [show θ₂ = n by linarith] at hq₂; linarith
    have hs_gt : (n : ℝ) - 1 < s := by
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hsq_gt : ((n : ℝ) - 1) ^ 2 < s ^ 2 := by rw [hs_sq]; nlinarith
      nlinarith
    have hθ₁_ne_θ₀ : θ₁ ≠ θ₀ := by dsimp [θ₁, θ₀]; linarith
    obtain ⟨q, hq⟩ := hper.ratio_mem_range_ratCast hmem₁ hmem₂ hmem₁ hmem₀ hθ₁_ne_θ₀
    have hq_eq : (θ₁ - θ₂) / (θ₁ - θ₀) = 2 * s / (s - ((n : ℝ) - 1)) := by
      dsimp [θ₁, θ₂, θ₀]
      rw [show ((n : ℝ) - 1 + s) / 2 - ((n : ℝ) - 1 - s) / 2 = s by ring,
        show ((n : ℝ) - 1 + s) / 2 - ((n : ℝ) - 1) = (s - ((n : ℝ) - 1)) / 2 by ring,
        div_div_eq_mul_div, mul_comm]
    rw [hq_eq] at hq
    have hden_ne : s - ((n : ℝ) - 1) ≠ 0 := by linarith
    have hq_mul : (q : ℝ) * (s - ((n : ℝ) - 1)) = 2 * s := by rw [hq, div_mul_cancel₀ _ hden_ne]
    have hq_ne2 : q ≠ 2 := fun hq2 ↦ by
      rw [hq2] at hq_mul; push_cast at hq_mul; linarith
    have hq_ne2_r : (q : ℝ) - 2 ≠ 0 := fun h0 ↦ hq_ne2 (by exact_mod_cast sub_eq_zero.mp h0)
    have hs_rat : s = (((q * ((n : ℚ) - 1) / (q - 2) : ℚ) : ℝ)) := by
      push_cast; rw [eq_div_iff hq_ne2_r]; linarith
    have hirr : Irrational s := by
      rw [irrational_sqrt_natCast_iff]
      rintro ⟨m, hm⟩; rw [← sq] at hm
      have hlo : (n + 2) ^ 2 < D := by dsimp [D]; nlinarith
      have hhi : D < (n + 3) ^ 2 := by dsimp [D]; nlinarith
      rw [hm] at hlo hhi
      have h1 : n + 2 < m := by nlinarith
      have h2 : m < n + 3 := by nlinarith
      omega
    exact hirr ⟨q * ((n : ℚ) - 1) / (q - 2), hs_rat.symm⟩
  intro hppst
  rcases a with (i | i) | ⟨⟩ <;> rcases b with (j | j) | ⟨⟩
  · exact same_left_contra hppst
  · exact opp_contra hppst
  · exact apex_contra hppst.swap_left
  · exact opp_contra hppst.swap_left
  · have hmap := hppst.map_aut swapIso
    change HasPerfectPairStateTransfer G (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j)) _ _ at hmap
    exact same_left_contra hmap
  · have hmap := hppst.swap_left.map_aut swapIso
    change HasPerfectPairStateTransfer G (Sum.inr ()) (Sum.inl (Sum.inl i)) _ _ at hmap
    exact apex_contra hmap
  · exact apex_contra hppst
  · have hmap := hppst.map_aut swapIso
    change HasPerfectPairStateTransfer G (Sum.inr ()) (Sum.inl (Sum.inl j)) _ _ at hmap
    exact apex_contra hmap
  · rw [hasPerfectPairStateTransfer_def] at hppst
    obtain ⟨_, hppstAt⟩ := hppst
    rw [hasPerfectPairStateTransferAt_def, areLinearlyIndependentPairs_def] at hppstAt
    exact hppstAt.1.1 rfl

end SedentaryAndJoinApex

end Papers.arxiv_2402_07078
