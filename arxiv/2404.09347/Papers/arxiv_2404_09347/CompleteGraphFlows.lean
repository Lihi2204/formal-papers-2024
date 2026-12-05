module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "Matroid variant of
   Matiyasevich formula and its application", arXiv:2404.09347,
   https://arxiv.org/abs/2404.09347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09347.GraphicMatiyasevich

import Papers.arxiv_2404_09347.TutteConvolution
import TauCeti.Combinatorics.Graph.Connectivity.Bond

/-!
# Complete-Graph Flow Polynomials, Integer-Partition Expansion, and Major Coefficients

This module formalizes the complete-graph applications in Section 2.1 (Theorem 3, Corollary 2, and
the worked example $F_{K_5}$) and the complete-graph cocircuit bound in Section 3.4 of E. Yu.
Lerner, *Matroid variant of Matiyasevich formula and its application* (`arXiv:2404.09347`), in
Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_09347.finpartitionInternalEdges`,
  `Papers.arxiv_2404_09347.finpartitionInternalEdges_def`,
  `Papers.arxiv_2404_09347.finpartitionInternalEdges_ncard`,
  `Papers.arxiv_2404_09347.finpartitionInternalEdges_bijOn_isFlat`,
  `Papers.arxiv_2404_09347.graphChromaticPoly_completeGraph_contract`,
  `Papers.arxiv_2404_09347.completeGraph_flowPoly_mul_X_pow`,
  `Papers.arxiv_2404_09347.completeGraph_flowPoly_eval`: flat parametrization
  of $K_n$ by `Finpartition`, falling-factorial chromatic polynomial of contracted $K_n$,
  and the Faà di Bruno integer-partition expansion of $F_{K_n}$.
- `Papers.arxiv_2404_09347.completeGraph_three_flowPoly_ne_printedFaaCoeff`,
  `Papers.arxiv_2404_09347.completeGraph_three_inverse_matiyasevich_ne_printed`:
  counterexamples on $K_3$ to using the un-inverted product $\lambda! \times |\lambda|!$ in the
  complete-graph partition sum and to using $(q - 1)^{|E| - |A|}$ in the inverse Matiyasevich
  formula.
- `Papers.arxiv_2404_09347.completeGraph_isCocircuit_ncard_ge`,
  `Papers.arxiv_2404_09347.completeGraph_flowPoly_major_coeff`,
  `Papers.arxiv_2404_09347.completeGraph_flowPoly_natDegree`,
  `Papers.arxiv_2404_09347.completeGraph_five_flowPoly`,
  `Papers.arxiv_2404_09347.completeGraph_five_flowPoly_coeff_four_ne_choose_three`: minimum bond
  size $n - 1$ of $K_n$, leading $n - 2$ alternating binomial coefficients and degree
  $(n - 1)(n - 2)/2$ of $F_{K_n}$ for $n > 2$, closed form of $F_{K_5}$, and counterexample on
  $K_5$ to the printed final binomial index $\binom{N}{n - 2}$.

## Source correspondence

In `main.tex`:

- Section 2.1, Theorem 3 (`\label{Ffullgraph}`, lines 238–253):
  `finpartitionInternalEdges`, `finpartitionInternalEdges_def`,
  `finpartitionInternalEdges_ncard`, `finpartitionInternalEdges_bijOn_isFlat`,
  `graphChromaticPoly_completeGraph_contract`, `completeGraph_flowPoly_mul_X_pow`,
  `completeGraph_flowPoly_eval`, `completeGraph_three_flowPoly_ne_printedFaaCoeff`.
- Section 2.1, line 199: `completeGraph_three_inverse_matiyasevich_ne_printed`.
- Section 2.1, Corollary 2 (`\label{concl2}`, lines 255–277) and Section 3.4, line 537:
  `completeGraph_isCocircuit_ncard_ge`, `completeGraph_flowPoly_major_coeff`,
  `completeGraph_flowPoly_natDegree`, `completeGraph_five_flowPoly`,
  `completeGraph_five_flowPoly_coeff_four_ne_choose_three`.

## Formalization Notes

- Section 2.1, line 199 (`arXiv:2404.09347`): the inverse Matiyasevich formula writes
  $(q - 1)^{|E| - |A|}$ in place of $(-1)^{|E| - |A|}$ when specializing formula `\label{one}` to
  $M = M_G$. On $G = K_3$ at $q = 3$, the left-hand side equals $-1/4$ while the printed right-hand
  side evaluates to $107/4$ (`completeGraph_three_inverse_matiyasevich_ne_printed`).
- Section 2.1, line 227 and equation `\label{f1}` on line 244 (`arXiv:2404.09347`): substituting
  the printed un-inverted product $\lambda! \times |\lambda|!$ (`printedFaaCoeff`) into `\label{f1}`
  for $K_3$ at $x = 2$ yields $2$ instead of $F_{K_3}(2) = 1$
  (`completeGraph_three_flowPoly_ne_printedFaaCoeff`).
- Section 2.1, Corollary 2 (`\label{concl2}`, line 259, `arXiv:2404.09347`): the final displayed
  term among the $n - 2$ major powers of $F_{K_n}(x)$ writes $(-1)^{n - 3} \binom{N}{n - 2}
  x^{N' - n + 3}$ instead of $(-1)^{n - 3} \binom{N}{n - 3} x^{N' - n + 3}$. On $K_5$ ($n = 5$,
  $N = 10$, $N' = 6$), the coefficient of $x^4$ is $45 = \binom{10}{2}$, as shown in the paper's
  own line 277 calculation, rather than $\binom{10}{3} = 120$
  (`completeGraph_five_flowPoly_coeff_four_ne_choose_three`); repaired in
  `completeGraph_flowPoly_major_coeff`.
-/

@[expose] public section

open Finset Function Polynomial Set
open scoped Graph Matroid Set.Notation

namespace Papers.arxiv_2404_09347

/-! ### 1. Complete-Graph Flow Polynomial and Partition Expansion -/

section CompleteGraphFlow

private theorem mem_internalEdges_of_isLink {α β : Type*} {G : Graph α β} {P : Set (Set α)}
    {e : β} {x y : α} (hxy : G.IsLink e x y) :
    e ∈ internalEdges G P ↔ ∃ B ∈ P, x ∈ B ∧ y ∈ B := by
  rw [internalEdges_def, Set.mem_sep_iff, and_iff_right hxy.edge_mem]
  refine ⟨fun ⟨B, hB, hinc⟩ ↦ ⟨B, hB, hinc x hxy.inc_left, hinc y hxy.inc_right⟩,
    fun ⟨B, hB, hxB, hyB⟩ ↦ ⟨B, hB, fun u hu ↦ ?_⟩⟩
  rcases hu.eq_or_eq_of_isLink hxy with rfl | rfl <;> assumption

private theorem mem_block_of_reachable_restrict_internalEdges {α β : Type*} {G : Graph α β}
    {P : Set (Set α)} (hdisj : P.PairwiseDisjoint id) {B : Set α} (hBP : B ∈ P) {x y : α}
    (hr : (G.restrict (internalEdges G P)).Reachable x y) (hxB : x ∈ B) : y ∈ B := by
  obtain ⟨-, ⟨w⟩⟩ := Graph.reachable_def.mp hr
  clear hr
  induction w with
  | nil => exact hxB
  | @cons a b _ f hf _ ih =>
    rw [Graph.restrict_isLink] at hf
    obtain ⟨hf_int, hfab⟩ := hf
    obtain ⟨B', hB'P, haB', hbB'⟩ := (mem_internalEdges_of_isLink hfab).mp hf_int
    have hEq : B = B' := hdisj.eq hBP hB'P (Set.not_disjoint_iff.mpr ⟨a, hxB, haB'⟩)
    have hbB : b ∈ B := hEq ▸ hbB'
    exact ih hbB

private theorem mem_cycleMatroid_closure_iff {α β : Type*} (G : Graph α β) (A : Set β) (e : β) :
    e ∈ G.cycleMatroid.closure A ↔ ∃ x y, G.IsLink e x y ∧ (G.restrict A).Reachable x y := by
  by_cases heA : e ∈ A
  · refine ⟨fun hecl ↦ ?_, fun ⟨x, y, hxy, _⟩ ↦
      G.cycleMatroid.mem_closure_of_mem' heA (G.cycleMatroid_ground.symm ▸ hxy.edge_mem)⟩
    have heE : e ∈ E(G) := G.cycleMatroid_ground ▸ G.cycleMatroid.mem_ground_of_mem_closure hecl
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heE
    exact ⟨x, y, hxy, Graph.IsLink.reachable (e := e) (by simp [heA, hxy])⟩
  · have hloop : e ∈ G.cycleMatroid.closure A ↔ (G.cycleMatroid ／ A).IsLoop e := by
      rw [Matroid.contract_isLoop_iff_mem_closure, and_iff_left heA]
    rw [hloop, ← G.cycleMatroid_contractEdges A,
      (G.contractEdges A).cycleMatroid_isLoop_iff_exists_isLoopAt]
    simp_rw [← Graph.isLink_self_iff, G.contractEdges_isLink A e]
    refine ⟨fun ⟨_, x, y, hxy, _, hxu, hyu⟩ ↦ ⟨x, y, hxy,
      (G.contractProj_eq_iff_reachable_restrict hxy.left_mem).mp (hxu.trans hyu.symm)⟩,
      fun ⟨x, y, hxy, hr⟩ ↦ ⟨G.contractProj A x, x, y, hxy, heA, rfl,
        ((G.contractProj_eq_iff_reachable_restrict hxy.left_mem).mpr hr).symm⟩⟩

/-- The set of internal edges in `completeGraph n` associated with a finite set partition `P` of
`Finset.univ : Finset (Fin n)`. -/
def finpartitionInternalEdges (n : ℕ) (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Set (Sym2 (Fin n)) :=
  internalEdges (completeGraph n)
    ((fun B : Finset (Fin n) ↦ (B : Set (Fin n))) '' (P.parts : Set (Finset (Fin n))))

/-- Unfolding characterization of `finpartitionInternalEdges`. -/
theorem finpartitionInternalEdges_def (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    finpartitionInternalEdges n P =
      internalEdges (completeGraph n)
        ((fun B : Finset (Fin n) ↦ (B : Set (Fin n))) '' (P.parts : Set (Finset (Fin n)))) :=
  rfl

private theorem completeGraph_isLink_iff {n : ℕ} {e : Sym2 (Fin n)} {x y : Fin n} :
    (completeGraph n).IsLink e x y ↔ e = s(x, y) ∧ x ≠ y := by
  rw [completeGraph_def, Graph.ofSimpleGraph_isLink]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, by simpa using h⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, by simpa using h⟩

private theorem mem_finpartitionInternalEdges_iff {n : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin n))} {e : Sym2 (Fin n)} :
    e ∈ finpartitionInternalEdges n P ↔
      ∃ B ∈ P.parts, ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ e = s(x, y) := by
  rw [finpartitionInternalEdges_def]
  constructor
  · intro he
    obtain ⟨x, y, hxy⟩ := (completeGraph n).exists_isLink_of_mem_edgeSet he.1
    obtain ⟨_, ⟨B, hBP, rfl⟩, hxB, hyB⟩ := (mem_internalEdges_of_isLink hxy).mp he
    obtain ⟨he_eq, hne⟩ := completeGraph_isLink_iff.mp hxy
    exact ⟨B, hBP, x, hxB, y, hyB, hne, he_eq⟩
  · rintro ⟨B, hBP, x, hxB, y, hyB, hne, rfl⟩
    have hxy : (completeGraph n).IsLink s(x, y) x y := completeGraph_isLink_iff.mpr ⟨rfl, hne⟩
    exact (mem_internalEdges_of_isLink hxy).mpr ⟨(B : Set (Fin n)), ⟨B, hBP, rfl⟩, hxB, hyB⟩

/-- The number of internal edges in `completeGraph n` within the blocks of `P` equals
`partEdgeSum (finpartitionShape P)`. -/
@[simp]
theorem finpartitionInternalEdges_ncard (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    (finpartitionInternalEdges n P).ncard = partEdgeSum (finpartitionShape P) := by
  classical
  let blockFinset : Finset (Fin n) → Finset (Sym2 (Fin n)) := fun B ↦
    (⊤ : SimpleGraph B).edgeFinset.map
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hmem_block : ∀ (B : Finset (Fin n)) (e : Sym2 (Fin n)),
      e ∈ blockFinset B ↔ ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ e = s(x, y) := fun B e ↦ by
    simp only [blockFinset, Finset.mem_map, SimpleGraph.mem_edgeFinset, Embedding.coeFn_mk]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with | _ a b => ?_
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at he'
      exact ⟨a.1, a.2, b.1, b.2, fun h ↦ he' (Subtype.ext h), rfl⟩
    · rintro ⟨x, hx, y, hy, hne, rfl⟩
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
      exact fun h ↦ hne (congrArg Subtype.val h)
  have hcoe : ((P.parts.biUnion blockFinset : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) =
      finpartitionInternalEdges n P := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_biUnion, hmem_block, mem_finpartitionInternalEdges_iff]
  have hdisj : (P.parts : Set (Finset (Fin n))).PairwiseDisjoint blockFinset := by
    intro B₁ hB₁ B₂ hB₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    obtain ⟨x₁, hx₁, y₁, _, _, rfl⟩ := (hmem_block B₁ e).mp he₁
    obtain ⟨x₂, hx₂, y₂, hy₂, _, heq⟩ := (hmem_block B₂ s(x₁, y₁)).mp he₂
    have hx₁B₂ : x₁ ∈ B₂ := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    exact Finset.disjoint_left.mp (P.disjoint hB₁ hB₂ hne) hx₁ hx₁B₂
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_biUnion hdisj, partEdgeSum_finpartitionShape]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  simp only [blockFinset, Finset.card_map, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_coe, Nat.choose_two_right]

private def finpartitionToSetPartition (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) : Set (Set (Fin n)) :=
  (fun B : Finset (Fin n) ↦ (B : Set (Fin n))) '' (P.parts : Set (Finset (Fin n)))

private theorem completeGraph_induce_connected {n : ℕ} {S : Set (Fin n)} (hS : S.Nonempty) :
    ((completeGraph n).induce S).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨by simpa using hS, fun x y hx hy ↦ ?_⟩
  have hxS : x ∈ S := by simpa using hx
  have hyS : y ∈ S := by simpa using hy
  rcases eq_or_ne x y with rfl | hne
  · exact Graph.Reachable.refl hx
  · exact Graph.IsLink.reachable (e := s(x, y))
      ((Graph.induce_isLink _ _ _ _ _).mpr
        ⟨completeGraph_isLink_iff.mpr ⟨rfl, hne⟩, hxS, hyS⟩)

private theorem finpartitionToSetPartition_bijOn (n : ℕ) :
    Set.BijOn (finpartitionToSetPartition n) Set.univ
      {Q : Set (Set (Fin n)) | IsConnectedVertexPartition (completeGraph n) Q} := by
  classical
  refine ⟨fun P _ ↦ ?_, fun P₁ _ P₂ _ hEq ↦ ?_, fun Q hQ ↦ ?_⟩
  · refine (isConnectedVertexPartition_def (completeGraph n)
      (finpartitionToSetPartition n P)).mpr ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨B, hBP, hB0⟩
      have hBbot : B = ⊥ := Finset.coe_eq_empty.mp hB0
      exact P.bot_notMem (hBbot ▸ hBP)
    · ext x
      simp only [finpartitionToSetPartition, Set.mem_sUnion, Set.mem_image, Finset.mem_coe,
        exists_exists_and_eq_and, completeGraph_def, Graph.vertexSet_ofSimpleGraph, Set.mem_univ,
        iff_true]
      exact P.exists_mem (Finset.mem_univ x)
    · rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
      exact Finset.disjoint_coe.mpr
        (P.disjoint hB₁ hB₂ fun h ↦ hne (congrArg (fun D : Finset (Fin n) ↦ (D : Set (Fin n))) h))
    · rintro _ ⟨B, hBP, rfl⟩
      exact completeGraph_induce_connected (Finset.coe_nonempty.mpr (P.nonempty_of_mem_parts hBP))
  · ext B
    have hmem : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
        B ∈ P.parts ↔ (B : Set (Fin n)) ∈ finpartitionToSetPartition n P := fun P ↦ by
      simp [finpartitionToSetPartition]
    rw [hmem P₁, hEq, ← hmem P₂]
  · obtain ⟨hQ_empty, hQ_union, hQ_disj, _⟩ :=
      (isConnectedVertexPartition_def (completeGraph n) Q).mp hQ
    rw [completeGraph_def, Graph.vertexSet_ofSimpleGraph] at hQ_union
    let parts : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun B : Finset (Fin n) ↦ (B : Set (Fin n)) ∈ Q
    let P : Finpartition (Finset.univ : Finset (Fin n)) :=
      { parts := parts
        supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ hB₁ B₂ hB₂ hne ↦
          Finset.disjoint_coe.mp (hQ_disj (Finset.mem_filter.mp hB₁).2
            (Finset.mem_filter.mp hB₂).2
            (fun h ↦ hne (Finset.coe_injective h)))
        sup_parts := by
          ext x
          simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true]
          have hxU : x ∈ ⋃₀ Q := hQ_union.symm ▸ Set.mem_univ x
          obtain ⟨S, hSQ, hxS⟩ := Set.mem_sUnion.mp hxU
          refine ⟨S.toFinite.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            S.toFinite.mem_toFinset.mpr hxS⟩
          rwa [S.toFinite.coe_toFinset]
        bot_notMem := fun hbot ↦ by
          have hmem := (Finset.mem_filter.mp hbot).2
          exact hQ_empty (by simpa using hmem) }
    refine ⟨P, Set.mem_univ P, ?_⟩
    ext S
    simp only [finpartitionToSetPartition, P, parts, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨B, hBQ, hBS⟩ ↦ hBS ▸ hBQ,
      fun hSQ ↦ ⟨S.toFinite.toFinset, by rwa [S.toFinite.coe_toFinset], S.toFinite.coe_toFinset⟩⟩

/-- Sending `P : Finpartition (Finset.univ : Finset (Fin n))` to `finpartitionInternalEdges n P`
bijects `Set.univ` onto the flats of `(completeGraph n).cycleMatroid`. -/
theorem finpartitionInternalEdges_bijOn_isFlat (n : ℕ) :
    Set.BijOn (finpartitionInternalEdges n) Set.univ
      {A : Set (Sym2 (Fin n)) | (completeGraph n).cycleMatroid.IsFlat A} :=
  (internalEdges_bijOn_isFlat (completeGraph n)).comp (finpartitionToSetPartition_bijOn n)

private theorem completeGraph_contractProj_eq_iff {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (x y : Fin n) :
    (completeGraph n).contractProj (finpartitionInternalEdges n P) x =
      (completeGraph n).contractProj (finpartitionInternalEdges n P) y ↔
      P.part x = P.part y := by
  have hxV : x ∈ V(completeGraph n) := by simp [completeGraph_def]
  rw [(completeGraph n).contractProj_eq_iff_reachable_restrict hxV]
  constructor
  · intro hr
    have hdisj := ((finpartitionToSetPartition_bijOn n).mapsTo (Set.mem_univ P)).2.2.1
    have hxB : x ∈ (P.part x : Set (Fin n)) := P.mem_part (Finset.mem_univ x)
    have hBP : (P.part x : Set (Fin n)) ∈ finpartitionToSetPartition n P :=
      ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x), rfl⟩
    have hyB : y ∈ P.part x :=
      mem_block_of_reachable_restrict_internalEdges hdisj hBP hr hxB
    exact (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ x)) hyB).symm
  · intro hpart
    rcases eq_or_ne x y with rfl | hne
    · exact Graph.Reachable.refl (by simpa using hxV)
    · have hxB : x ∈ P.part x := P.mem_part (Finset.mem_univ x)
      have hyB : y ∈ P.part x := hpart ▸ P.mem_part (Finset.mem_univ y)
      have he : s(x, y) ∈ finpartitionInternalEdges n P :=
        mem_finpartitionInternalEdges_iff.mpr
          ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x), x, hxB, y, hyB, hne, rfl⟩
      exact Graph.IsLink.reachable (e := s(x, y))
        (by rw [Graph.restrict_isLink]; exact ⟨he, completeGraph_isLink_iff.mpr ⟨rfl, hne⟩⟩)

/-- Contracting the internal block edges `finpartitionInternalEdges n P` in `completeGraph n` yields
a multigraph whose chromatic polynomial is the falling factorial of degree `P.parts.card`. -/
theorem graphChromaticPoly_completeGraph_contract (n : ℕ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    graphChromaticPoly ((completeGraph n).contractEdges (finpartitionInternalEdges n P)) =
      ∏ i ∈ Finset.range P.parts.card, (Polynomial.X - (i : Polynomial ℤ)) := by
  rw [← graphChromaticPoly_completeGraph P.parts.card]
  let A := finpartitionInternalEdges n P
  let H := (completeGraph n).contractEdges A
  have _ : Finite V(H) := by
    rw [Graph.vertexSet_contractEdges]
    exact ((Set.toFinite V(completeGraph n)).image _).to_subtype
  have _ : Finite (Sym2 (Fin n)) := Finite.of_surjective
    (fun p : Fin n × Fin n ↦ s(p.1, p.2)) fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(completeGraph n) := Subtype.finite
  have _ : Finite E(completeGraph P.parts.card) := by
    have _ : Finite (Sym2 (Fin P.parts.card)) := Finite.of_surjective
      (fun p : Fin P.parts.card × Fin P.parts.card ↦ s(p.1, p.2))
      fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
    exact Subtype.finite
  have _ : Finite V(completeGraph P.parts.card) := by
    rw [completeGraph_def, Graph.vertexSet_ofSimpleGraph]; infer_instance
  have hu_mem : ∀ u : V(H),
      u.1 ∈ (completeGraph n).contractProj A '' V(completeGraph n) := fun u ↦ by
    simpa only [H, Graph.vertexSet_contractEdges] using u.2
  let chooseVert (u : V(H)) : Fin n := (hu_mem u).choose
  have hchooseVert (u : V(H)) :
      (completeGraph n).contractProj A (chooseVert u) = u.1 :=
    (hu_mem u).choose_spec.2
  let vEquivParts : V(H) ≃ P.parts :=
    { toFun := fun u ↦ ⟨P.part (chooseVert u), P.part_mem.mpr (Finset.mem_univ _)⟩
      invFun := fun B ↦
        let x := (P.nonempty_of_mem_parts B.2).choose
        ⟨(completeGraph n).contractProj A x, by
          rw [Graph.vertexSet_contractEdges]
          exact Set.mem_image_of_mem _ (by simp [completeGraph_def])⟩
      left_inv := fun u ↦ by
        apply Subtype.ext
        rw [← hchooseVert u]
        let x :=
          (P.nonempty_of_mem_parts (P.part_mem.mpr (Finset.mem_univ (chooseVert u)))).choose
        have hx : x ∈ P.part (chooseVert u) :=
          (P.nonempty_of_mem_parts
            (P.part_mem.mpr (Finset.mem_univ (chooseVert u)))).choose_spec
        exact (completeGraph_contractProj_eq_iff P x (chooseVert u)).mpr
          (P.part_eq_of_mem (P.part_mem.mpr (Finset.mem_univ (chooseVert u))) hx)
      right_inv := fun B ↦ by
        let x := (P.nonempty_of_mem_parts B.2).choose
        have hx : x ∈ B.1 := (P.nonempty_of_mem_parts B.2).choose_spec
        let u : V(H) := ⟨(completeGraph n).contractProj A x, by
          rw [Graph.vertexSet_contractEdges]
          exact Set.mem_image_of_mem _ (by simp [completeGraph_def])⟩
        have hpart : P.part (chooseVert u) = P.part x :=
          (completeGraph_contractProj_eq_iff P (chooseVert u) x).mp (hchooseVert u)
        apply Subtype.ext
        dsimp only
        rw [hpart]
        exact P.part_eq_of_mem B.2 hx }
  let eFin : P.parts ≃ Fin P.parts.card := Fintype.equivFinOfCardEq (Fintype.card_coe P.parts)
  let vEquivK : V(H) ≃ V(completeGraph P.parts.card) :=
    vEquivParts.trans
      { toFun := fun i ↦ ⟨eFin i, by simp [completeGraph_def]⟩
        invFun := fun v ↦ eFin.symm v.1
        left_inv := fun i ↦ eFin.symm_apply_apply i
        right_inv := fun v ↦ Subtype.ext (eFin.apply_symm_apply v.1) }
  have hadjH : ∀ u v : V(H), (∃ e, H.IsLink e u.1 v.1) ↔ u ≠ v := fun u v ↦ by
    constructor
    · rintro ⟨e, he⟩ rfl
      obtain ⟨x, y, hxy, heA, hxu, hyv⟩ := (Graph.contractEdges_isLink _ _ _ _ _).mp he
      have hpart : P.part x = P.part y :=
        (completeGraph_contractProj_eq_iff P x y).mp (hxu.trans hyv.symm)
      obtain ⟨he_eq, hne⟩ := completeGraph_isLink_iff.mp hxy
      refine heA (mem_finpartitionInternalEdges_iff.mpr
        ⟨P.part x, P.part_mem.mpr (Finset.mem_univ x), x, P.mem_part (Finset.mem_univ x),
          y, hpart ▸ P.mem_part (Finset.mem_univ y), hne, he_eq⟩)
    · intro huv
      obtain ⟨x, _, hxu⟩ := hu_mem u
      obtain ⟨y, _, hyv⟩ := hu_mem v
      have hproj_ne : (completeGraph n).contractProj A x ≠ (completeGraph n).contractProj A y :=
        fun hEq ↦ huv (Subtype.ext (hxu.symm.trans (hEq.trans hyv)))
      have hxy_ne : x ≠ y := fun hEq ↦ hproj_ne (congrArg _ hEq)
      have hpart_ne : P.part x ≠ P.part y := mt (completeGraph_contractProj_eq_iff P x y).mpr
        hproj_ne
      have heA : s(x, y) ∉ A := by
        intro hmem
        obtain ⟨B, hBP, x', hx', y', hy', _, heq⟩ := mem_finpartitionInternalEdges_iff.mp hmem
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpart_ne ((P.part_eq_of_mem hBP hx').trans (P.part_eq_of_mem hBP hy').symm)
        · exact hpart_ne ((P.part_eq_of_mem hBP hy').trans (P.part_eq_of_mem hBP hx').symm)
      exact ⟨s(x, y), (Graph.contractEdges_isLink _ _ _ _ _).mpr
        ⟨x, y, completeGraph_isLink_iff.mpr ⟨rfl, hxy_ne⟩, heA, hxu, hyv⟩⟩
  have hadjK : ∀ u v : V(completeGraph P.parts.card),
      (∃ e, (completeGraph P.parts.card).IsLink e u.1 v.1) ↔ u ≠ v := fun u v ↦ by
    refine ⟨fun ⟨e, he⟩ hEq ↦ (completeGraph_isLink_iff.mp he).2 (congrArg Subtype.val hEq),
      fun huv ↦ ⟨s(u.1, v.1),
        completeGraph_isLink_iff.mpr ⟨rfl, fun hEq ↦ huv (Subtype.ext hEq)⟩⟩⟩
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono ?_
  rintro _ ⟨q, rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [eval_graphChromaticPoly_natCast H q,
    eval_graphChromaticPoly_natCast (completeGraph P.parts.card) q]
  congr 1
  refine Nat.card_congr
    { toFun := fun ⟨c, hc⟩ ↦ ⟨c ∘ vEquivK.symm,
        (isProperVertexColoring_def _ _).mpr fun e u v hlink ↦ by
          have huv : u ≠ v := (hadjK u v).mp ⟨e, hlink⟩
          obtain ⟨e', he'⟩ := (hadjH (vEquivK.symm u) (vEquivK.symm v)).mpr
            (vEquivK.symm.injective.ne huv)
          exact (isProperVertexColoring_def _ _).mp hc he'⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c ∘ vEquivK,
        (isProperVertexColoring_def _ _).mpr fun e u v hlink ↦ by
          have huv : u ≠ v := (hadjH u v).mp ⟨e, hlink⟩
          obtain ⟨e', he'⟩ := (hadjK (vEquivK u) (vEquivK v)).mpr (vEquivK.injective.ne huv)
          exact (isProperVertexColoring_def _ _).mp hc he'⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (funext fun u ↦ congrArg c (vEquivK.symm_apply_apply u))
      right_inv := fun ⟨c, _⟩ ↦
        Subtype.ext (funext fun u ↦ congrArg c (vEquivK.apply_symm_apply u)) }

private def partitionCardFinEquiv (n : ℕ) : (Fintype.card (Fin n)).Partition ≃ n.Partition where
  toFun lam :=
    { parts := lam.parts
      parts_pos := lam.parts_pos
      parts_sum := lam.parts_sum.trans (Fintype.card_fin n) }
  invFun lam :=
    { parts := lam.parts
      parts_pos := lam.parts_pos
      parts_sum := lam.parts_sum.trans (Fintype.card_fin n).symm }
  left_inv _ := Nat.Partition.ext rfl
  right_inv _ := Nat.Partition.ext rfl

/-- **Complete-Graph Flow Polynomial Expansion** (polynomial form in $\mathbb{Z}[X]$):
$$X^n F_{K_n}(X) = (-1)^{\binom{n}{2}} \sum_{\lambda \vdash n}
  f(\lambda)\,(1 - X)^{s(\lambda)} \prod_{i=0}^{\ell(\lambda)-1} (X - i).$$ -/
theorem completeGraph_flowPoly_mul_X_pow (n : ℕ) :
    Polynomial.X ^ n * graphFlowPoly (completeGraph n) =
      (-1 : Polynomial ℤ) ^ (n * (n - 1) / 2) *
        ∑ lam : n.Partition,
          (faaDiBrunoCoeff lam : Polynomial ℤ) * (1 - Polynomial.X) ^ partEdgeSum lam *
            ∏ i ∈ Finset.range (partLength lam), (Polynomial.X - (i : Polynomial ℤ)) := by
  have _ : Finite (Sym2 (Fin n)) := Finite.of_surjective
    (fun p : Fin n × Fin n ↦ s(p.1, p.2)) fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(completeGraph n) := Subtype.finite
  have _ : Finite V(completeGraph n) := by
    rw [completeGraph_def, Graph.vertexSet_ofSimpleGraph]; infer_instance
  have hth2 := graphFlowPoly_mul_X_pow_eq_finsum_connectedPartition (completeGraph n)
  rw [vertexSet_completeGraph_ncard, edgeSet_completeGraph_ncard] at hth2
  rw [hth2]
  congr 1
  rw [← finsum_mem_eq_of_bijOn (finpartitionToSetPartition n) (finpartitionToSetPartition_bijOn n)
    fun _ _ ↦ rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]
  have hterm : ∀ P : Finpartition (Finset.univ : Finset (Fin n)),
      (1 - Polynomial.X) ^
          (internalEdges (completeGraph n) (finpartitionToSetPartition n P)).ncard *
        graphChromaticPoly ((completeGraph n).contractEdges
          (internalEdges (completeGraph n) (finpartitionToSetPartition n P))) =
      (1 - Polynomial.X) ^ partEdgeSum (partitionCardFinEquiv n (finpartitionShape P)) *
        ∏ i ∈ Finset.range (partLength (partitionCardFinEquiv n (finpartitionShape P))),
          (Polynomial.X - (i : Polynomial ℤ)) := fun P ↦ by
    change (1 - Polynomial.X) ^ (finpartitionInternalEdges n P).ncard *
        graphChromaticPoly ((completeGraph n).contractEdges (finpartitionInternalEdges n P)) = _
    rw [finpartitionInternalEdges_ncard, graphChromaticPoly_completeGraph_contract]
    simp [partEdgeSum_def, partLength_def, partitionCardFinEquiv]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
      partitionCardFinEquiv n (finpartitionShape P))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have hconst : ∀ P ∈ Finset.univ.filter
      (fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        partitionCardFinEquiv n (finpartitionShape P) = lam),
      (1 - Polynomial.X) ^ partEdgeSum (partitionCardFinEquiv n (finpartitionShape P)) *
        (∏ i ∈ Finset.range (partLength (partitionCardFinEquiv n (finpartitionShape P))),
          (Polynomial.X - (i : Polynomial ℤ))) =
      (1 - Polynomial.X) ^ partEdgeSum lam *
        ∏ i ∈ Finset.range (partLength lam), (Polynomial.X - (i : Polynomial ℤ)) :=
    fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 2
  have hfilt : (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
      partitionCardFinEquiv n (finpartitionShape P) = lam) =
      Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin n)) ↦
        finpartitionShape P = (partitionCardFinEquiv n).symm lam := by
    ext P; simp [← (partitionCardFinEquiv n).eq_symm_apply]
  rw [hfilt, card_finpartition_with_shape]
  have hfaa : faaDiBrunoCoeff ((partitionCardFinEquiv n).symm lam) = faaDiBrunoCoeff lam := by
    simp [faaDiBrunoCoeff_def, partFactProd_def, multFactProd_def, partitionCardFinEquiv,
      Fintype.card_fin]
  rw [hfaa]

/-- **Complete-Graph Flow Polynomial Expansion** (field-evaluation division form): for any `n : ℕ`,
field `K`, and `x ≠ 0`,
$$F_{K_n}(x) = \frac{(-1)^{\binom{n}{2}}}{x^n} \sum_{\lambda \vdash n}
  f(\lambda)\,(1 - x)^{s(\lambda)} \prod_{i=0}^{\ell(\lambda)-1} (x - i).$$ -/
theorem completeGraph_flowPoly_eval (n : ℕ) {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    (graphFlowPoly (completeGraph n)).eval₂ (algebraMap ℤ K) x =
      (-1 : K) ^ (n * (n - 1) / 2) / x ^ n *
        ∑ lam : n.Partition,
          (faaDiBrunoCoeff lam : K) * (1 - x) ^ partEdgeSum lam *
            ∏ i ∈ Finset.range (partLength lam), (x - (i : K)) := by
  let ev := Polynomial.eval₂RingHom (algebraMap ℤ K) x
  have hpoly := congrArg ev (completeGraph_flowPoly_mul_X_pow n)
  simp only [map_mul, map_pow, map_neg, map_one, map_sub, map_natCast, map_sum, map_prod] at hpoly
  simp only [ev, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at hpoly
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero n hx), mul_comm]
  exact hpoly

/-! ### 2. Sharpness Counterexamples on $K_3$ -/

private def mkListPartition (n : ℕ) (L : List ℕ) (hpos : ∀ k ∈ L, 0 < k) (hsum : L.sum = n) :
    n.Partition where
  parts := (L : Multiset ℕ)
  parts_pos {i} hi := hpos i (Multiset.mem_coe.mp hi)
  parts_sum := by rw [Multiset.sum_coe, hsum]

private theorem mkListPartition_stats {n : ℕ} (L : List ℕ) (hpos : ∀ k ∈ L, 0 < k)
    (hsum : L.sum = n) :
    partLength (mkListPartition n L hpos hsum) = L.length ∧
      partEdgeSum (mkListPartition n L hpos hsum) = (L.map fun k ↦ k * (k - 1) / 2).sum ∧
      partFactProd (mkListPartition n L hpos hsum) = (L.map Nat.factorial).prod ∧
      multFactProd (mkListPartition n L hpos hsum) =
        ∏ i ∈ Finset.Icc 1 n, (L.count i).factorial := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partLength_def]; exact Multiset.coe_card L
  · rw [partEdgeSum_def]; simp [mkListPartition]
  · rw [partFactProd_def]; simp [mkListPartition]
  · rw [multFactProd_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [mkListPartition]

private theorem mkListPartition_faa {n : ℕ} (L : List ℕ) (hpos : ∀ k ∈ L, 0 < k)
    (hsum : L.sum = n) :
    faaDiBrunoCoeff (mkListPartition n L hpos hsum) =
      n.factorial / ((L.map Nat.factorial).prod *
        ∏ i ∈ Finset.Icc 1 n, (L.count i).factorial) := by
  obtain ⟨_, _, hf, hm⟩ := mkListPartition_stats L hpos hsum
  rw [faaDiBrunoCoeff_def, hf, hm]

private theorem mkListPartition_printed {n : ℕ} (L : List ℕ) (hpos : ∀ k ∈ L, 0 < k)
    (hsum : L.sum = n) :
    printedFaaCoeff (mkListPartition n L hpos hsum) =
      (L.map Nat.factorial).prod * ∏ i ∈ Finset.Icc 1 n, (L.count i).factorial := by
  obtain ⟨_, _, hf, hm⟩ := mkListPartition_stats L hpos hsum
  rw [printedFaaCoeff_def, hf, hm]

private theorem partition_parts_eq_sum_replicate {n : ℕ} (p : n.Partition) :
    p.parts = ∑ i ∈ Finset.Icc 1 n, Multiset.replicate (p.parts.count i) i ∧
      ∑ i ∈ Finset.Icc 1 n, p.parts.count i * i = n := by
  have hsub : p.parts.toFinset ⊆ Finset.Icc 1 n := fun i hi ↦
    Finset.mem_Icc.mpr ⟨p.parts_pos (Multiset.mem_toFinset.mp hi),
      p.le_of_mem_parts (Multiset.mem_toFinset.mp hi)⟩
  have h1 : p.parts = ∑ i ∈ Finset.Icc 1 n, Multiset.replicate (p.parts.count i) i := by
    refine Multiset.ext.mpr fun m ↦ ?_
    rw [Multiset.count_sum']
    by_cases hm : m ∈ Finset.Icc 1 n
    · rw [Finset.sum_eq_single m
        (fun i _ him ↦ by simp [Multiset.count_replicate, him])
        (fun hnot ↦ (hnot hm).elim), Multiset.count_replicate_self]
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        have him : i ≠ m := fun hEq ↦ hm (hEq ▸ hi)
        simp [Multiset.count_replicate, him]]
      exact Multiset.count_eq_zero.mpr fun hmem ↦ hm (hsub (Multiset.mem_toFinset.mpr hmem))
  refine ⟨h1, ?_⟩
  have hsum : (∑ i ∈ Finset.Icc 1 n, Multiset.replicate (p.parts.count i) i).sum = n :=
    (congrArg Multiset.sum h1).symm.trans p.parts_sum
  rw [Multiset.sum_sum] at hsum
  simpa [Multiset.sum_replicate, smul_eq_mul] using hsum

private abbrev part3_1 : (3 : ℕ).Partition := mkListPartition 3 [3] (by decide) (by decide)
private abbrev part3_2 : (3 : ℕ).Partition := mkListPartition 3 [2, 1] (by decide) (by decide)
private abbrev part3_3 : (3 : ℕ).Partition := mkListPartition 3 [1, 1, 1] (by decide) (by decide)

private theorem univ_partition_three :
    (Finset.univ : Finset (3 : ℕ).Partition) = {part3_1, part3_2, part3_3} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨hrep, hsum⟩ := partition_parts_eq_sum_replicate p
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc] at hrep hsum
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton] at hrep hsum
  set c₁ := p.parts.count 1; set c₂ := p.parts.count 2; set c₃ := p.parts.count 3
  have hc₃ : c₃ ≤ 1 := by omega
  have hc₂ : c₂ ≤ 1 := by omega
  interval_cases c₃ <;> interval_cases c₂
  all_goals try omega
  · have hc₁ : c₁ = 3 := by omega
    right; right; apply Nat.Partition.ext; rw [hrep, hc₁]; decide
  · have hc₁ : c₁ = 1 := by omega
    right; left; apply Nat.Partition.ext; rw [hrep, hc₁]; decide
  · have hc₁ : c₁ = 0 := by omega
    left; apply Nat.Partition.ext; rw [hrep, hc₁]; decide

private theorem completeGraph_three_flowPoly :
    graphFlowPoly (completeGraph 3) = Polynomial.X - 1 := by
  have hp := completeGraph_flowPoly_mul_X_pow 3
  rw [univ_partition_three,
    Finset.sum_insert (by decide : part3_1 ∉ ({part3_2, part3_3} : Finset _)),
    Finset.sum_insert (by decide : part3_2 ∉ ({part3_3} : Finset _)),
    Finset.sum_singleton] at hp
  simp only [mkListPartition_faa, (mkListPartition_stats _ _ _).1,
    (mkListPartition_stats _ _ _).2.1] at hp
  have hf1 : (3 : ℕ).factorial / (([3].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 3, ([3].count i).factorial) = 1 := by decide
  have hf2 : (3 : ℕ).factorial / (([2, 1].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 3, ([2, 1].count i).factorial) = 3 := by decide
  have hf3 : (3 : ℕ).factorial / (([1, 1, 1].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 3, ([1, 1, 1].count i).factorial) = 1 := by decide
  rw [hf1, hf2, hf3] at hp
  simp only [List.map, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    sub_zero, one_mul] at hp
  have hmul : Polynomial.X ^ 3 * graphFlowPoly (completeGraph 3) =
      Polynomial.X ^ 3 * (Polynomial.X - 1) := by linear_combination hp
  exact mul_left_cancel₀ (pow_ne_zero 3 Polynomial.X_ne_zero) hmul

/-- Counterexample on $K_3$ at $x = 2$: evaluating $F_{K_3}(2)$ yields `1`, whereas replacing
`faaDiBrunoCoeff` by `printedFaaCoeff` ($\lambda! \times |\lambda|!$) in the complete-graph
partition sum yields `2 ≠ 1`. -/
theorem completeGraph_three_flowPoly_ne_printedFaaCoeff :
    (graphFlowPoly (completeGraph 3)).eval₂ (algebraMap ℤ ℚ) 2 ≠
      (-1 : ℚ) ^ (3 * (3 - 1) / 2) / (2 : ℚ) ^ 3 *
        ∑ lam : (3 : ℕ).Partition,
          (printedFaaCoeff lam : ℚ) * (1 - (2 : ℚ)) ^ partEdgeSum lam *
            ∏ i ∈ Finset.range (partLength lam), ((2 : ℚ) - (i : ℚ)) := by
  have hlhs : (graphFlowPoly (completeGraph 3)).eval₂ (algebraMap ℤ ℚ) 2 = 1 := by
    rw [completeGraph_three_flowPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_one]; norm_num
  rw [hlhs, univ_partition_three,
    Finset.sum_insert (by decide : part3_1 ∉ ({part3_2, part3_3} : Finset _)),
    Finset.sum_insert (by decide : part3_2 ∉ ({part3_3} : Finset _)),
    Finset.sum_singleton]
  simp only [mkListPartition_printed, (mkListPartition_stats _ _ _).1,
    (mkListPartition_stats _ _ _).2.1]
  have hp1 : ([3].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 3, ([3].count i).factorial = 6 := by decide
  have hp2 : ([2, 1].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 3, ([2, 1].count i).factorial = 2 := by decide
  rw [hp1, hp2]
  simp only [List.map, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

private theorem completeGraph_three_cycleMatroid_rk {A : Set (Sym2 (Fin 3))}
    (hAE : A ⊆ E(completeGraph 3)) :
    (completeGraph 3).cycleMatroid.rk A = min 2 A.ncard := by
  have _ : Finite (Sym2 (Fin 3)) := Finite.of_surjective
    (fun p : Fin 3 × Fin 3 ↦ s(p.1, p.2)) fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(completeGraph 3) := Subtype.finite
  have _ : Finite V(completeGraph 3) := by
    rw [completeGraph_def, Graph.vertexSet_ofSimpleGraph]; infer_instance
  have hEcard : E(completeGraph 3).ncard = 3 := edgeSet_completeGraph_ncard 3
  have hAle : A.ncard ≤ 3 := (Set.ncard_le_ncard hAE (Set.toFinite _)).trans_eq hEcard
  have hrank : (completeGraph 3).cycleMatroid.rank = 2 := by
    have hconn : (completeGraph 3).Connected := by
      rw [← Graph.induce_vertexSet (completeGraph 3)]
      exact completeGraph_induce_connected (by simp [completeGraph_def])
    have hrk := (completeGraph 3).cycleMatroid_rank_add_componentCount
    rw [Graph.componentCount_eq_one_iff.mpr hconn, vertexSet_completeGraph_ncard] at hrk
    omega
  interval_cases hcard : A.ncard
  · rw [(Set.ncard_eq_zero (Set.toFinite A)).mp hcard, Matroid.rk_empty]; rfl
  · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp hcard
    have heE : e ∈ E(completeGraph 3) := hAE (Set.mem_singleton e)
    have hnotLoop : ¬ (completeGraph 3).cycleMatroid.IsLoop e := by
      rw [Graph.cycleMatroid_isLoop_iff_exists_isLoopAt]
      rintro ⟨z, hz⟩; exact (completeGraph_isLink_iff.mp hz).2 rfl
    have hind : (completeGraph 3).cycleMatroid.Indep {e} :=
      Matroid.indep_singleton.mpr (Matroid.isNonloop_of_not_isLoop
        ((completeGraph 3).cycleMatroid_ground.symm ▸ heE) hnotLoop)
    rw [hind.rk_eq_ncard, Set.ncard_singleton]; rfl
  · have hsdiff : (E(completeGraph 3) \ A).ncard = 1 := by
      have h := Set.ncard_sdiff_add_ncard_of_subset hAE (Set.toFinite _); omega
    obtain ⟨e, he_sdiff⟩ := Set.ncard_eq_one.mp hsdiff
    have heE : e ∈ E(completeGraph 3) := by
      have hmem : e ∈ E(completeGraph 3) \ A := he_sdiff.symm ▸ Set.mem_singleton e
      exact hmem.1
    obtain ⟨x, y, hxy⟩ := (completeGraph 3).exists_isLink_of_mem_edgeSet heE
    obtain ⟨rfl, hxy_ne⟩ := completeGraph_isLink_iff.mp hxy
    let z : Fin 3 := -(x + y)
    have hzx : z ≠ x ∧ z ≠ y := by
      dsimp only [z]; fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy_ne | decide
    have hxzA : s(x, z) ∈ A := by
      by_contra hnot
      have hin : s(x, z) ∈ E(completeGraph 3) \ A :=
        ⟨(completeGraph_isLink_iff.mpr ⟨rfl, hzx.1.symm⟩).edge_mem, hnot⟩
      have hEq : s(x, z) = s(x, y) := Set.mem_singleton_iff.mp (he_sdiff ▸ hin)
      rcases Sym2.eq_iff.mp hEq with ⟨_, hz⟩ | ⟨hz, _⟩
      exacts [hzx.2 hz, hxy_ne hz]
    have hzyA : s(z, y) ∈ A := by
      by_contra hnot
      have hin : s(z, y) ∈ E(completeGraph 3) \ A :=
        ⟨(completeGraph_isLink_iff.mpr ⟨rfl, hzx.2⟩).edge_mem, hnot⟩
      have hEq : s(z, y) = s(x, y) := Set.mem_singleton_iff.mp (he_sdiff ▸ hin)
      rcases Sym2.eq_iff.mp hEq with ⟨hz, _⟩ | ⟨_, hz⟩
      exacts [hzx.1 hz, hxy_ne hz.symm]
    have hr : ((completeGraph 3).restrict A).Reachable x y :=
      (Graph.IsLink.reachable (e := s(x, z))
        (by
          rw [Graph.restrict_isLink]
          exact ⟨hxzA, completeGraph_isLink_iff.mpr ⟨rfl, hzx.1.symm⟩⟩)).trans
        (Graph.IsLink.reachable (e := s(z, y))
          (by
            rw [Graph.restrict_isLink]
            exact ⟨hzyA, completeGraph_isLink_iff.mpr ⟨rfl, hzx.2⟩⟩))
    have he_cl : s(x, y) ∈ (completeGraph 3).cycleMatroid.closure A :=
      (mem_cycleMatroid_closure_iff (completeGraph 3) A s(x, y)).mpr
        ⟨x, y, completeGraph_isLink_iff.mpr ⟨rfl, hxy_ne⟩, hr⟩
    have hins : insert s(x, y) A = E(completeGraph 3) := by
      rw [← Set.union_singleton, ← he_sdiff, Set.union_comm, Set.sdiff_union_of_subset hAE]
    have hrk_ins : (completeGraph 3).cycleMatroid.rk (insert s(x, y) A) =
        (completeGraph 3).cycleMatroid.rk A := by
      rw [← Matroid.rk_closure_eq, Matroid.closure_insert_eq_of_mem_closure he_cl,
        Matroid.rk_closure_eq]
    rw [hins, ← (completeGraph 3).cycleMatroid_ground, Matroid.rk_ground, hrank] at hrk_ins
    omega
  · have hEq : A = E(completeGraph 3) :=
      Set.eq_of_subset_of_ncard_le hAE (by omega) (Set.toFinite _)
    rw [hEq, ← (completeGraph 3).cycleMatroid_ground, Matroid.rk_ground, hrank]
    decide

/-- Counterexample on $K_3$ at $q = 3$ to writing $(q - 1)^{|E| - |A|}$ in place of
$(-1)^{|E| - |A|}$ in the inverse Matiyasevich formula: the left-hand side equals `-1 / 4`, whereas
the printed right-hand side evaluates to `107 / 4`. -/
theorem completeGraph_three_inverse_matiyasevich_ne_printed :
    (graphFlowPoly (completeGraph 3)).eval₂ (algebraMap ℤ ℚ) 3 *
        zetaZ (3 : ℚ) (-1) ^ E(completeGraph 3).ncard ≠
      ∑ᶠ A ∈ 𝒫 E(completeGraph 3),
        ((3 : ℚ) - 1) ^ (E(completeGraph 3).ncard - A.ncard) *
          ((graphChromaticPoly (edgeInducedSubgraph (completeGraph 3) A)).eval₂
            (algebraMap ℤ ℚ) 3 / (3 : ℚ) ^ V(edgeInducedSubgraph (completeGraph 3) A).ncard) *
          zetaZ (3 : ℚ) 1 ^ A.ncard := by
  classical
  have _ : Finite (Sym2 (Fin 3)) := Finite.of_surjective
    (fun p : Fin 3 × Fin 3 ↦ s(p.1, p.2)) fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(completeGraph 3) := Subtype.finite
  have _ : Finite V(completeGraph 3) := by
    rw [completeGraph_def, Graph.vertexSet_ofSimpleGraph]; infer_instance
  let M := (completeGraph 3).cycleMatroid
  have hMfin : M.Finite := inferInstance
  let E₀ : Finset (Sym2 (Fin 3)) := M.ground_finite.toFinset
  have hE₀_coe : (E₀ : Set (Sym2 (Fin 3))) = E(completeGraph 3) :=
    M.ground_finite.coe_toFinset.trans (completeGraph 3).cycleMatroid_ground
  have hE₀_card : E₀.card = 3 := by
    rw [← Set.ncard_coe_finset, hE₀_coe, edgeSet_completeGraph_ncard]
  have hlhs : (graphFlowPoly (completeGraph 3)).eval₂ (algebraMap ℤ ℚ) 3 *
      zetaZ (3 : ℚ) (-1) ^ E(completeGraph 3).ncard = -1 / 4 := by
    rw [completeGraph_three_flowPoly, edgeSet_completeGraph_ncard, zetaZ_neg_one_eq,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one]; norm_num
  have hrhs : (∑ᶠ A ∈ 𝒫 E(completeGraph 3),
      ((3 : ℚ) - 1) ^ (E(completeGraph 3).ncard - A.ncard) *
        ((graphChromaticPoly (edgeInducedSubgraph (completeGraph 3) A)).eval₂
          (algebraMap ℤ ℚ) 3 / (3 : ℚ) ^ V(edgeInducedSubgraph (completeGraph 3) A).ncard) *
        zetaZ (3 : ℚ) 1 ^ A.ncard) = 107 / 4 := by
    have hbij : Set.BijOn (fun s : Finset (Sym2 (Fin 3)) ↦ (s : Set (Sym2 (Fin 3))))
        (E₀.powerset : Set (Finset (Sym2 (Fin 3)))) (𝒫 E(completeGraph 3)) :=
      ⟨fun s hs ↦ hE₀_coe ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hs),
        Finset.coe_injective.injOn,
        fun A hAE ↦ ⟨(Set.toFinite A).toFinset, Finset.mem_coe.mpr (Finset.mem_powerset.mpr
          (Finset.coe_subset.mp (by rw [(Set.toFinite A).coe_toFinset, hE₀_coe]; exact hAE))),
          (Set.toFinite A).coe_toFinset⟩⟩
    rw [← finsum_mem_eq_of_bijOn _ hbij (fun _ _ ↦ rfl), finsum_mem_coe_finset]
    have hz1 : zetaZ (3 : ℚ) 1 = 3 / 2 := by
      rw [zetaZ_one_eq (by norm_num : (3 : ℚ) ≠ 0)]; norm_num
    have heach : ∀ A ∈ E₀.powerset,
        ((3 : ℚ) - 1) ^ (E(completeGraph 3).ncard - (A : Set (Sym2 (Fin 3))).ncard) *
          ((graphChromaticPoly
              (edgeInducedSubgraph (completeGraph 3) (A : Set (Sym2 (Fin 3))))).eval₂
            (algebraMap ℤ ℚ) 3 /
            (3 : ℚ) ^ V(edgeInducedSubgraph (completeGraph 3) (A : Set (Sym2 (Fin 3)))).ncard) *
          zetaZ (3 : ℚ) 1 ^ (A : Set (Sym2 (Fin 3))).ncard =
        ∑ B ∈ A.powerset, (-1 : ℚ) ^ B.card * ((3 : ℚ) ^ min 2 B.card)⁻¹ *
          ((2 : ℚ) ^ (3 - A.card) * (3 / 2 : ℚ) ^ A.card) := fun A hAE ↦ by
      have hAE_set : (A : Set (Sym2 (Fin 3))) ⊆ E(completeGraph 3) :=
        hE₀_coe ▸ Finset.coe_subset.mpr (Finset.mem_powerset.mp hAE)
      have hrk_add := cycleMatroid_rk_add_componentCount_edgeInducedSubgraph hAE_set
      have hdiv : (graphChromaticPoly
            (edgeInducedSubgraph (completeGraph 3) (A : Set (Sym2 (Fin 3))))).eval₂
          (algebraMap ℤ ℚ) 3 /
          (3 : ℚ) ^ V(edgeInducedSubgraph (completeGraph 3) (A : Set (Sym2 (Fin 3)))).ncard =
          (M ↾ (A : Set (Sym2 (Fin 3)))).charPoly.eval₂ (algebraMap ℤ ℚ) 3 /
            (3 : ℚ) ^ M.rk (A : Set (Sym2 (Fin 3))) := by
        rw [graphChromaticPoly_edgeInducedSubgraph hAE_set, Polynomial.eval₂_mul,
          Polynomial.eval₂_X_pow, ← hrk_add, add_comm, pow_add,
          mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (3 : ℚ) ≠ 0))]
      have _ : (M ↾ (A : Set (Sym2 (Fin 3)))).Finite := ⟨A.finite_toSet⟩
      have hbijA : Set.BijOn (fun s : Finset (Sym2 (Fin 3)) ↦ (s : Set (Sym2 (Fin 3))))
          (A.powerset : Set (Finset (Sym2 (Fin 3)))) (𝒫 (M ↾ (A : Set (Sym2 (Fin 3)))).E) := by
        rw [Matroid.restrict_ground_eq]
        exact ⟨fun s hs ↦ Finset.coe_subset.mpr (Finset.mem_powerset.mp hs),
          Finset.coe_injective.injOn,
          fun B hBA ↦ ⟨(A.finite_toSet.subset hBA).toFinset,
            Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.coe_subset.mp
              (by rwa [(A.finite_toSet.subset hBA).coe_toFinset]))),
            (A.finite_toSet.subset hBA).coe_toFinset⟩⟩
      have hevR : (M ↾ (A : Set (Sym2 (Fin 3)))).charPoly.eval₂ (algebraMap ℤ ℚ) 3 =
          ∑ B ∈ A.powerset, (-1 : ℚ) ^ B.card *
            (3 : ℚ) ^ (M.rk (A : Set (Sym2 (Fin 3))) - M.rk (B : Set (Sym2 (Fin 3)))) := by
        rw [charPoly_eq_finsum_powerset_ground,
          ← finsum_mem_eq_of_bijOn _ hbijA (fun _ _ ↦ rfl), finsum_mem_coe_finset]
        change (Polynomial.eval₂RingHom (algebraMap ℤ ℚ) 3) _ = _
        rw [map_sum]
        have hrkR : (M ↾ (A : Set (Sym2 (Fin 3)))).rank = M.rk (A : Set (Sym2 (Fin 3))) := by
          rw [← Matroid.rk_ground, Matroid.restrict_ground_eq,
            Matroid.restrict_rk_eq _ Set.Subset.rfl]
        refine Finset.sum_congr rfl fun B hBA ↦ ?_
        have hBA_set : (B : Set (Sym2 (Fin 3))) ⊆ (A : Set (Sym2 (Fin 3))) :=
          Finset.coe_subset.mpr (Finset.mem_powerset.mp hBA)
        rw [Set.ncard_coe_finset, hrkR, Matroid.restrict_rk_eq _ hBA_set]
        simp
      rw [hdiv, hevR, edgeSet_completeGraph_ncard, Set.ncard_coe_finset, hz1, div_eq_mul_inv,
        Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun B hBA ↦ ?_
      have hBA_set : (B : Set (Sym2 (Fin 3))) ⊆ (A : Set (Sym2 (Fin 3))) :=
        Finset.coe_subset.mpr (Finset.mem_powerset.mp hBA)
      rw [pow_sub₀ (3 : ℚ) (by norm_num) (M.rk_mono hBA_set),
        completeGraph_three_cycleMatroid_rk (hBA_set.trans hAE_set), Set.ncard_coe_finset]
      have hcancel : (3 : ℚ) ^ M.rk (A : Set (Sym2 (Fin 3))) *
          ((3 : ℚ) ^ M.rk (A : Set (Sym2 (Fin 3))))⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
      have h3m1 : (3 : ℚ) - 1 = 2 := by norm_num
      have h32 : 3 * (3 - 1) / 2 = 3 := by norm_num
      rw [h3m1, h32]
      linear_combination (-1 : ℚ) ^ B.card * ((3 : ℚ) ^ min 2 B.card)⁻¹ *
        ((2 : ℚ) ^ (3 - A.card) * (3 / 2 : ℚ) ^ A.card) * hcancel
    rw [Finset.sum_congr rfl heach, Finset.sum_sigma']
    have hswap : (∑ p ∈ E₀.powerset.sigma (fun A ↦ A.powerset),
        (-1 : ℚ) ^ p.2.card * ((3 : ℚ) ^ min 2 p.2.card)⁻¹ *
          ((2 : ℚ) ^ (3 - p.1.card) * (3 / 2 : ℚ) ^ p.1.card)) =
        ∑ B ∈ E₀.powerset, ∑ C ∈ (E₀ \ B).powerset,
          (-1 : ℚ) ^ B.card * ((3 : ℚ) ^ min 2 B.card)⁻¹ * (3 / 2 : ℚ) ^ B.card *
            ((3 / 2 : ℚ) ^ C.card * (2 : ℚ) ^ ((E₀ \ B).card - C.card)) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij'
        (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩) (fun q _ ↦ ⟨q.1 ∪ q.2, q.1⟩)
        (fun p hp ↦ by
          obtain ⟨hAE, hBA⟩ := Finset.mem_sigma.mp hp
          rw [Finset.mem_powerset] at hAE hBA
          exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (hBA.trans hAE),
            Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hAE Finset.Subset.rfl)⟩)
        (fun q hq ↦ by
          obtain ⟨hBE, hCE⟩ := Finset.mem_sigma.mp hq
          rw [Finset.mem_powerset] at hBE hCE
          exact Finset.mem_sigma.mpr
            ⟨Finset.mem_powerset.mpr (Finset.union_subset hBE (hCE.trans Finset.sdiff_subset)),
             Finset.mem_powerset.mpr Finset.subset_union_left⟩)
        (fun p hp ↦ Sigma.mk.inj_iff.mpr
          ⟨Finset.union_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_sigma.mp hp).2),
           heq_of_eq rfl⟩)
        (fun q hq ↦ Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Finset.union_sdiff_cancel_left
          (Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp (Finset.mem_sigma.mp hq).2)))⟩)
        (fun p hp ↦ by
          obtain ⟨hAE, hBA⟩ := Finset.mem_sigma.mp hp
          rw [Finset.mem_powerset] at hAE hBA
          have h1 := Finset.card_sdiff_of_subset (hBA.trans hAE)
          have h2 := Finset.card_sdiff_of_subset hBA
          have h3 := Finset.card_le_card hAE
          have h4 := Finset.card_le_card hBA
          have hsub_card : 3 - p.1.card = (E₀ \ p.2).card - (p.1 \ p.2).card := by omega
          have hadd_card : p.1.card = p.2.card + (p.1 \ p.2).card := by omega
          rw [hsub_card, hadd_card, pow_add]; ring)
    rw [hswap]
    have hcollapse : ∀ B ∈ E₀.powerset,
        (∑ C ∈ (E₀ \ B).powerset,
          (-1 : ℚ) ^ B.card * ((3 : ℚ) ^ min 2 B.card)⁻¹ * (3 / 2 : ℚ) ^ B.card *
            ((3 / 2 : ℚ) ^ C.card * (2 : ℚ) ^ ((E₀ \ B).card - C.card))) =
        (-1 : ℚ) ^ B.card * ((3 : ℚ) ^ min 2 B.card)⁻¹ * (3 / 2 : ℚ) ^ B.card *
          (7 / 2 : ℚ) ^ (3 - B.card) := fun B hBE ↦ by
      rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow (3 / 2 : ℚ) (2 : ℚ) (E₀ \ B),
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hBE), hE₀_card]; norm_num
    rw [Finset.sum_congr rfl hcollapse,
      ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 4)
        (fun B hB ↦ Finset.mem_range.mpr (by
          have := Finset.card_le_card (Finset.mem_powerset.mp hB); omega))]
    have hfib : ∀ k ∈ Finset.range 4,
        (∑ B ∈ E₀.powerset.filter (fun s ↦ s.card = k),
          (-1 : ℚ) ^ B.card * ((3 : ℚ) ^ min 2 B.card)⁻¹ * (3 / 2 : ℚ) ^ B.card *
            (7 / 2 : ℚ) ^ (3 - B.card)) =
        ((Nat.choose 3 k : ℕ) : ℚ) * ((-1 : ℚ) ^ k * ((3 : ℚ) ^ min 2 k)⁻¹ * (3 / 2 : ℚ) ^ k *
          (7 / 2 : ℚ) ^ (3 - k)) := fun k _ ↦ by
      have hfilt : E₀.powerset.filter (fun s ↦ s.card = k) = E₀.powersetCard k := by
        ext s; simp [Finset.mem_powersetCard]
      have hconst : ∀ B ∈ E₀.powersetCard k,
          (-1 : ℚ) ^ B.card * ((3 : ℚ) ^ min 2 B.card)⁻¹ * (3 / 2 : ℚ) ^ B.card *
            (7 / 2 : ℚ) ^ (3 - B.card) =
          (-1 : ℚ) ^ k * ((3 : ℚ) ^ min 2 k)⁻¹ * (3 / 2 : ℚ) ^ k * (7 / 2 : ℚ) ^ (3 - k) :=
        fun B hB ↦ by rw [(Finset.mem_powersetCard.mp hB).2]
      rw [hfilt, Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        hE₀_card, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hfib]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    have hc0 : Nat.choose 3 0 = 1 := rfl
    have hc1 : Nat.choose 3 1 = 3 := rfl
    have hc2 : Nat.choose 3 2 = 3 := rfl
    have hc3 : Nat.choose 3 3 = 1 := rfl
    rw [hc0, hc1, hc2, hc3]; norm_num
  rw [hlhs, hrhs]; norm_num

end CompleteGraphFlow

/-! ### 3. Complete-Graph Cocircuit Bound, Major Coefficients, and $F_{K_5}$ -/

section MajorCoefficients

private theorem completeGraph_connected {n : ℕ} (hn : 1 ≤ n) : (completeGraph n).Connected := by
  have hne : (Set.univ : Set (Fin n)).Nonempty := ⟨⟨0, hn⟩, Set.mem_univ _⟩
  rw [← Graph.induce_vertexSet (completeGraph n)]
  exact completeGraph_induce_connected (by simpa [completeGraph_def] using hne)

/-- Every cocircuit (bond) of `(completeGraph n).cycleMatroid` for `2 ≤ n` has cardinality at least
`n - 1`. -/
theorem completeGraph_isCocircuit_ncard_ge {n : ℕ} (hn : 2 ≤ n) {C : Set (Sym2 (Fin n))}
    (hC : (completeGraph n).cycleMatroid.IsCocircuit C) :
    n - 1 ≤ C.ncard := by
  classical
  have hbond : (completeGraph n).IsBond C := (completeGraph n).cycleMatroid_isCocircuit_iff.mp hC
  obtain ⟨S₀, rfl⟩ := Graph.isEdgeCut_iff.mp hbond.isEdgeCut
  let S : Set (Fin n) := V(completeGraph n) ∩ S₀
  have hcut_eq : (completeGraph n).edgeCut S = (completeGraph n).edgeCut S₀ := by
    ext e
    simp only [Graph.mem_edgeCut_iff, S, Set.mem_inter_iff]
    exact ⟨fun ⟨x, y, hxy, ⟨_, hxS⟩, hy⟩ ↦ ⟨x, y, hxy, hxS, fun hyS ↦ hy ⟨hxy.right_mem, hyS⟩⟩,
      fun ⟨x, y, hxy, hxS, hyS⟩ ↦ ⟨x, y, hxy, ⟨hxy.left_mem, hxS⟩, fun h ↦ hyS h.2⟩⟩
  rw [← hcut_eq] at hbond ⊢
  have hconn : (completeGraph n).Connected := completeGraph_connected (Nat.one_le_of_lt hn)
  obtain ⟨hSc, hCc⟩ := (hconn.isBond_edgeCut_iff Set.inter_subset_left).mp hbond
  let A : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ x ∈ S)
  let B : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ x ∉ S)
  have hAB_sum : A.card + B.card = n := by
    dsimp only [A, B]
    rw [Finset.card_filter_add_card_filter_not]
    exact Fintype.card_fin n
  obtain ⟨u, huS⟩ := hSc.nonempty
  obtain ⟨w, _, hwS⟩ := hCc.nonempty
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩⟩
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwS⟩⟩
  let f : Fin n × Fin n → Sym2 (Fin n) := fun p ↦ s(p.1, p.2)
  have hinj : Set.InjOn f ((A ×ˢ B : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
    rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
    have hx₁ : x₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have hy₂ : y₂ ∉ S := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, (hy₂ hx₁).elim]
  have hsub : f '' ((A ×ˢ B : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) ⊆
      (completeGraph n).edgeCut S := by
    rintro _ ⟨⟨x, y⟩, hp, rfl⟩
    have hx : x ∈ S := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hy : y ∉ S := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    exact Graph.mem_edgeCut_iff.mpr
      ⟨x, y, completeGraph_isLink_iff.mpr ⟨rfl, fun h ↦ hy (h ▸ hx)⟩, hx, hy⟩
  have _ : Finite (Sym2 (Fin n)) := Finite.of_surjective f
    fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have hcard_le : A.card * B.card ≤ ((completeGraph n).edgeCut S).ncard := by
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [hinj.ncard_image, Set.ncard_coe_finset, Finset.card_product] at h1
  obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le' hA_pos
  obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' hB_pos
  rw [ha', hb'] at hAB_sum hcard_le
  have hn_sub : n - 1 = a' + b' + 1 := by omega
  rw [hn_sub]; nlinarith

private theorem completeGraph_bondMatroid_rank {n : ℕ} (hn : 1 ≤ n) :
    (completeGraph n).bondMatroid.rank = (n - 1) * (n - 2) / 2 := by
  have _ : Finite (Sym2 (Fin n)) := Finite.of_surjective
    (fun p : Fin n × Fin n ↦ s(p.1, p.2)) fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(completeGraph n) := Subtype.finite
  have _ : Finite V(completeGraph n) := by
    rw [completeGraph_def, Graph.vertexSet_ofSimpleGraph]; infer_instance
  have hc : (completeGraph n).componentCount = 1 :=
    Graph.componentCount_eq_one_iff.mpr (completeGraph_connected hn)
  have hrk := (completeGraph n).cycleMatroid_rank_add_componentCount
  rw [hc, vertexSet_completeGraph_ncard] at hrk
  have hdual := (completeGraph n).cycleMatroid.rank_add_dual_rank
  rw [← Graph.bondMatroid_def, (completeGraph n).cycleMatroid_ground,
    edgeSet_completeGraph_ncard] at hdual
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases m with _ | k
  · omega
  · have hev1 : 2 * ((k + 1 + 1) * (k + 1 + 1 - 1) / 2) = (k + 1 + 1) * (k + 1 + 1 - 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (k + 1 + 1))
    have hev2 : 2 * ((k + 1 + 1 - 1) * (k + 1 + 1 - 2) / 2) =
        (k + 1 + 1 - 1) * (k + 1 + 1 - 2) := by
      have hsub : k + 1 + 1 - 2 = (k + 1 + 1 - 1) - 1 := rfl
      rw [hsub]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (k + 1 + 1 - 1))
    have h1 : k + 1 + 1 - 1 = k + 1 := rfl
    have h2 : k + 1 + 1 - 2 = k := rfl
    rw [h2] at hev2
    rw [h1] at hev1 hev2 hdual
    rw [h1, h2]
    have hmul : 2 * (completeGraph (k + 1 + 1)).bondMatroid.rank = 2 * ((k + 1) * k / 2) := by
      nlinarith
    omega

/-- **Major Coefficients of $F_{K_n}$**: for `2 < n` and `j < n - 2`, the coefficient of
$X^{(n-1)(n-2)/2 - j}$ in `graphFlowPoly (completeGraph n)` equals $(-1)^j \binom{n(n-1)/2}{j}$. -/
theorem completeGraph_flowPoly_major_coeff {n j : ℕ} (hn : 2 < n) (hj : j < n - 2) :
    (graphFlowPoly (completeGraph n)).coeff ((n - 1) * (n - 2) / 2 - j) =
      (-1 : ℤ) ^ j * ((n * (n - 1) / 2).choose j : ℤ) := by
  have _ : Finite (Sym2 (Fin n)) := Finite.of_surjective
    (fun p : Fin n × Fin n ↦ s(p.1, p.2)) fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(completeGraph n) := Subtype.finite
  have hcocirc : ∀ C, (completeGraph n).cycleMatroid.IsCocircuit C → n - 1 ≤ C.ncard :=
    fun _ hC ↦ completeGraph_isCocircuit_ncard_ge (Nat.le_of_lt hn) hC
  have hrk : (completeGraph n).bondMatroid.rank = (n - 1) * (n - 2) / 2 :=
    completeGraph_bondMatroid_rank (Nat.one_le_of_lt (Nat.le_of_lt hn))
  have hjr : j ≤ (completeGraph n).cycleMatroid✶.rank := by
    rw [← Graph.bondMatroid_def, hrk]
    have hev : 2 * ((n - 1) * (n - 2) / 2) = (n - 1) * (n - 2) := by
      have hsub : n - 2 = (n - 1) - 1 := rfl
      rw [hsub]; exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (n - 1))
    have hge : 2 * (n - 2) ≤ (n - 1) * (n - 2) := Nat.mul_le_mul_right (n - 2) (by omega)
    omega
  have hpascal := charPoly_dual_coeff_eq_choose_of_cocircuit_card_ge
    (M := (completeGraph n).cycleMatroid) hcocirc (k := j) (by omega) hjr
  rw [← Graph.bondMatroid_def, ← graphFlowPoly_def, hrk, (completeGraph n).cycleMatroid_ground,
    edgeSet_completeGraph_ncard] at hpascal
  calc (graphFlowPoly (completeGraph n)).coeff ((n - 1) * (n - 2) / 2 - j)
      = (-1 : ℤ) ^ j * ((-1 : ℤ) ^ j *
          (graphFlowPoly (completeGraph n)).coeff ((n - 1) * (n - 2) / 2 - j)) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
    _ = (-1 : ℤ) ^ j * ((n * (n - 1) / 2).choose j : ℤ) := by rw [hpascal]

/-- For `2 < n`, the degree of `graphFlowPoly (completeGraph n)` is `(n - 1) * (n - 2) / 2`. -/
theorem completeGraph_flowPoly_natDegree {n : ℕ} (hn : 2 < n) :
    (graphFlowPoly (completeGraph n)).natDegree = (n - 1) * (n - 2) / 2 := by
  have _ : Finite (Sym2 (Fin n)) := Finite.of_surjective
    (fun p : Fin n × Fin n ↦ s(p.1, p.2)) fun z ↦ Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z
  have _ : Finite E(completeGraph n) := Subtype.finite
  apply le_antisymm
  · rw [graphFlowPoly_def, charPoly_eq_finsum_powerset_ground,
      finsum_mem_eq_finite_toFinset_sum _ (completeGraph n).bondMatroid.ground_finite.powerset,
      ← completeGraph_bondMatroid_rank (by omega : 1 ≤ n)]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun A _ ↦ ?_
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hdeg_sign : ((-1 : Polynomial ℤ) ^ A.ncard).natDegree = 0 := by
      have hc : (-1 : Polynomial ℤ) ^ A.ncard = Polynomial.C ((-1 : ℤ) ^ A.ncard) := by
        rw [map_pow, map_neg, map_one]
      rw [hc, Polynomial.natDegree_C]
    rw [hdeg_sign, zero_add, Polynomial.natDegree_X_pow]
    exact Nat.sub_le _ _
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    have hc0 := completeGraph_flowPoly_major_coeff hn (j := 0) (by omega)
    rw [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hc0
    rw [hc0]; exact one_ne_zero

private abbrev part5_1 : (5 : ℕ).Partition := mkListPartition 5 [5] (by decide) (by decide)
private abbrev part5_2 : (5 : ℕ).Partition := mkListPartition 5 [4, 1] (by decide) (by decide)
private abbrev part5_3 : (5 : ℕ).Partition := mkListPartition 5 [3, 2] (by decide) (by decide)
private abbrev part5_4 : (5 : ℕ).Partition := mkListPartition 5 [3, 1, 1] (by decide) (by decide)
private abbrev part5_5 : (5 : ℕ).Partition := mkListPartition 5 [2, 2, 1] (by decide) (by decide)
private abbrev part5_6 : (5 : ℕ).Partition := mkListPartition 5 [2, 1, 1, 1] (by decide) (by decide)
private abbrev part5_7 : (5 : ℕ).Partition :=
  mkListPartition 5 [1, 1, 1, 1, 1] (by decide) (by decide)

private theorem univ_partition_five :
    (Finset.univ : Finset (5 : ℕ).Partition) =
      {part5_1, part5_2, part5_3, part5_4, part5_5, part5_6, part5_7} := by
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  obtain ⟨hrep, hsum⟩ := partition_parts_eq_sum_replicate p
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc] at hrep hsum
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton] at hrep hsum
  set c₁ := p.parts.count 1; set c₂ := p.parts.count 2; set c₃ := p.parts.count 3
  set c₄ := p.parts.count 4; set c₅ := p.parts.count 5
  have hc₅ : c₅ ≤ 1 := by omega
  have hc₄ : c₄ ≤ 1 := by omega
  have hc₃ : c₃ ≤ 1 := by omega
  have hc₂ : c₂ ≤ 2 := by omega
  interval_cases c₅ <;> interval_cases c₄ <;> interval_cases c₃ <;> interval_cases c₂
  all_goals try omega
  · have hc₁ : c₁ = 5 := by omega
    right; right; right; right; right; right; apply Nat.Partition.ext; rw [hrep, hc₁]; decide
  · have hc₁ : c₁ = 3 := by omega
    right; right; right; right; right; left; apply Nat.Partition.ext; rw [hrep, hc₁]; decide
  · have hc₁ : c₁ = 1 := by omega
    right; right; right; right; left; apply Nat.Partition.ext; rw [hrep, hc₁]; decide
  · have hc₁ : c₁ = 2 := by omega
    right; right; right; left; apply Nat.Partition.ext; rw [hrep, hc₁]; decide
  · have hc₁ : c₁ = 0 := by omega
    right; right; left; apply Nat.Partition.ext; rw [hrep, hc₁]; decide
  · have hc₁ : c₁ = 1 := by omega
    right; left; apply Nat.Partition.ext; rw [hrep, hc₁]; decide
  · have hc₁ : c₁ = 0 := by omega
    left; apply Nat.Partition.ext; rw [hrep, hc₁]; decide

/-- Explicit closed form of the flow polynomial of $K_5$:
$$F_{K_5}(X) = X^6 - 10 X^5 + 45 X^4 - 115 X^3 + 175 X^2 - 147 X + 51.$$ -/
theorem completeGraph_five_flowPoly :
    graphFlowPoly (completeGraph 5) =
      Polynomial.X ^ 6 - 10 * Polynomial.X ^ 5 + 45 * Polynomial.X ^ 4 -
        115 * Polynomial.X ^ 3 + 175 * Polynomial.X ^ 2 - 147 * Polynomial.X + 51 := by
  have hp := completeGraph_flowPoly_mul_X_pow 5
  rw [univ_partition_five,
    Finset.sum_insert
      (by decide : part5_1 ∉ ({part5_2, part5_3, part5_4, part5_5, part5_6, part5_7} : Finset _)),
    Finset.sum_insert
      (by decide : part5_2 ∉ ({part5_3, part5_4, part5_5, part5_6, part5_7} : Finset _)),
    Finset.sum_insert (by decide : part5_3 ∉ ({part5_4, part5_5, part5_6, part5_7} : Finset _)),
    Finset.sum_insert (by decide : part5_4 ∉ ({part5_5, part5_6, part5_7} : Finset _)),
    Finset.sum_insert (by decide : part5_5 ∉ ({part5_6, part5_7} : Finset _)),
    Finset.sum_insert (by decide : part5_6 ∉ ({part5_7} : Finset _)), Finset.sum_singleton] at hp
  simp only [mkListPartition_faa, (mkListPartition_stats _ _ _).1,
    (mkListPartition_stats _ _ _).2.1] at hp
  have hf1 : (5 : ℕ).factorial / (([5].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 5, ([5].count i).factorial) = 1 := by decide
  have hf2 : (5 : ℕ).factorial / (([4, 1].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 5, ([4, 1].count i).factorial) = 5 := by decide
  have hf3 : (5 : ℕ).factorial / (([3, 2].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 5, ([3, 2].count i).factorial) = 10 := by decide
  have hf4 : (5 : ℕ).factorial / (([3, 1, 1].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 5, ([3, 1, 1].count i).factorial) = 10 := by decide
  have hf5 : (5 : ℕ).factorial / (([2, 2, 1].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 5, ([2, 2, 1].count i).factorial) = 15 := by decide
  have hf6 : (5 : ℕ).factorial / (([2, 1, 1, 1].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 5, ([2, 1, 1, 1].count i).factorial) = 10 := by decide
  have hf7 : (5 : ℕ).factorial / (([1, 1, 1, 1, 1].map Nat.factorial).prod *
      ∏ i ∈ Finset.Icc 1 5, ([1, 1, 1, 1, 1].count i).factorial) = 1 := by decide
  rw [hf1, hf2, hf3, hf4, hf5, hf6, hf7] at hp
  simp only [List.map, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
    Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    sub_zero, one_mul] at hp
  have hmul : Polynomial.X ^ 5 * graphFlowPoly (completeGraph 5) =
      Polynomial.X ^ 5 * (Polynomial.X ^ 6 - 10 * Polynomial.X ^ 5 + 45 * Polynomial.X ^ 4 -
        115 * Polynomial.X ^ 3 + 175 * Polynomial.X ^ 2 - 147 * Polynomial.X + 51) := by
    linear_combination hp
  exact mul_left_cancel₀ (pow_ne_zero 5 Polynomial.X_ne_zero) hmul

/-- Counterexample on $K_5$ to writing $\binom{N}{n - 2}$ instead of $\binom{N}{n - 3}$ for the
$(n - 2)$-th major coefficient of $F_{K_n}$: on $K_5$ ($n = 5$, $N = 10$), the coefficient of
$X^4$ is $45 = \binom{10}{2}$, not $\binom{10}{3} = 120$. -/
theorem completeGraph_five_flowPoly_coeff_four_ne_choose_three :
    (graphFlowPoly (completeGraph 5)).coeff 4 ≠
      (-1 : ℤ) ^ (5 - 3) * (((5 * 4 / 2 : ℕ).choose (5 - 2)) : ℤ) := by
  have hc4 := completeGraph_flowPoly_major_coeff (n := 5) (j := 2) (by omega) (by omega)
  have hch2 : (5 * 4 / 2 : ℕ).choose 2 = 45 := by decide
  have hch3 : (5 * 4 / 2 : ℕ).choose (5 - 2) = 120 := by decide
  have hdeg : (5 - 1) * (5 - 2) / 2 - 2 = 4 := rfl
  rw [hdeg, hch2] at hc4; rw [hc4, hch3]; norm_num

end MajorCoefficients

end Papers.arxiv_2404_09347
