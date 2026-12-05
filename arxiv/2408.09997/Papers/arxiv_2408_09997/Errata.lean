module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Forbidden paths and
   cycles in the undirected underlying graph of a 2-quasi best match graph", arXiv:2408.09997v1,
   https://arxiv.org/abs/2408.09997v1, DOI: https://doi.org/10.13140/RG.2.2.17623.69282. Original
   paper copyright (c) 2022 Annachiara Korchmaros (arXiv posting 2024), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09997.ForbiddenInduced
public import Papers.arxiv_2408_09997.TreeWitnesses

import Mathlib.Tactic.FinCases

/-!
# Source Discrepancy Witnesses and Sharp Repairs

Formal verification of the mathematical discrepancy in Corollary `cor:un2BMG-cograph` and the
vertex-index discrepancy in the 7-vertex Example of Section 3 of Annachiara Korchmaros, *Forbidden
paths and cycles in the undirected underlying graph of a 2-quasi best match graph*
(`arXiv:2408.09997v1`), together with exact sharp repairs proved under standard Lean axioms:

1. **Counterexample to Corollary `cor:un2BMG-cograph` (`manuscript.tex:246-249`)**:
   - The paper asserts that every `2-BMG` has a cograph (`P₄`-free) inclusive underlying
     undirected graph.
   - `p5ab` on `Fin 5` is a sink-free `2-qBMG` (`isTwoBMG_p5ab`), explained as a `2-BMG` by the
     rooted phylogenetic tree `p5Tree` (`isExplainedByTwoBMG_p5ab`), whose inclusive underlying
     simple graph `pathGraph 5` contains an induced `P₄` and is therefore not a cograph
     (`not_isCograph_p5ab`, `exists_isTwoBMG_not_isCograph`).
   - Exact structural obstruction: restricting `p5ab` to `S₄ = {0, 1, 2, 3}` produces an induced
     subdigraph isomorphic to `p4_4` (`nonempty_iso_p5ab_induce_p4_4`), which does have a sink at
     `3` (`isSink_p5ab_induce_three`, hence `¬ IsTwoBMG (p5ab.induce {0, 1, 2, 3})`), whereas
     the arc `3 → 4` prevents `3` from being a sink in `p5ab`.
2. **Three sharp repairs of Corollary `cor:un2BMG-cograph`**:
   - **Four-vertex `2-BMG`s (`IsTwoBMG.isCograph_of_card_le_four`)**: every `2-BMG` on at most
     four vertices has a cograph underlying graph.
   - **Sink-free induced `P₄` obstruction (`IsTwoQBMG.not_exists_sinkFree_induced_pathGraph_four`,
     `IsTwoQBMG.isCograph_of_forall_induce_not_isSink`)**: no `2-qBMG` contains a sink-free
     induced `P₄`, so a `2-qBMG` whose every induced `P₄` subdigraph is sink-free (in particular,
     every hereditary `2-BMG`) has a cograph underlying graph.
   - **Reciprocal `2-BMG`s (`IsReciprocalTwoBMG.isCograph_verified`,
     `exists_isTwoBMG_not_isReciprocalTwoBMG`)**: every reciprocal `2-BMG` has a cograph
     underlying graph, and `p5ab` witnesses that reciprocal `2-BMG`s form a proper subclass of
     `2-BMG`s.
3. **7-vertex Example index discrepancy (`manuscript.tex:232-234`)**:
   - The induced subdigraph of `sevenVertexExample` on `{0, 1, 2, 3, 4}` (`{v₁..v₅}`) is
     isomorphic to the 4-arc digraph `p5a` (`nonempty_iso_sevenVertexExample_induce_first_five_p5a`)
     and not to the 5-arc digraph `p5a1` (`not_iso_sevenVertexExample_induce_first_five_p5a1`),
     whereas `{0, 1, 2, 3, 6}` induces `p5a1` (`nonempty_iso_induce_sevenVertexExample_p5a1`).
   - Replacing `(4, 3)` by `(3, 4)` and adding `(0, 1)` gives `sevenVertexExampleRepaired`, which is
     a `2-qBMG` (`isTwoQBMG_sevenVertexExampleRepaired`) whose induced subdigraph on
     `{0, 1, 2, 3, 4}` is isomorphic to `p5a1`
     (`nonempty_iso_sevenVertexExampleRepaired_induce_first_five_p5a1`).

## Main declarations

- `Papers.arxiv_2408_09997.not_isCograph_p5ab`
- `Papers.arxiv_2408_09997.isTwoBMG_and_not_isCograph_p5ab`
- `Papers.arxiv_2408_09997.exists_isTwoBMG_not_isCograph`
- `Papers.arxiv_2408_09997.nonempty_iso_p5ab_induce_p4_4`
- `Papers.arxiv_2408_09997.isSink_p5ab_induce_three`
- `Papers.arxiv_2408_09997.not_isTwoBMG_p5ab_induce_first_four`
- `Papers.arxiv_2408_09997.IsTwoBMG.isCograph_of_card_le_four`
- `Papers.arxiv_2408_09997.IsTwoQBMG.not_exists_sinkFree_induced_pathGraph_four`
- `Papers.arxiv_2408_09997.IsTwoQBMG.isCograph_of_forall_induce_not_isSink`
- `Papers.arxiv_2408_09997.IsReciprocalTwoBMG.isCograph_verified`
- `Papers.arxiv_2408_09997.exists_isTwoBMG_not_isReciprocalTwoBMG`
- `Papers.arxiv_2408_09997.nonempty_iso_sevenVertexExample_induce_first_five_p5a`
- `Papers.arxiv_2408_09997.not_iso_sevenVertexExample_induce_first_five_p5a1`
- `Papers.arxiv_2408_09997.sevenVertexExampleRepaired`
- `Papers.arxiv_2408_09997.isTwoQBMG_sevenVertexExampleRepaired`
- `Papers.arxiv_2408_09997.nonempty_iso_sevenVertexExampleRepaired_induce_first_five_p5a1`

## Source correspondence

- `manuscript.tex` (`arXiv:2408.09997v1`):
  - Section 3, Corollary  and preceding sentence (lines 246–249).
  - Section 3, 7-vertex Example (lines 232–234).

## Formalization Notes

See `README.md#formalization-notes` for the complete statement-level analysis and sharp repairs.
-/

public section

namespace Papers.arxiv_2408_09997

open Finset Function SimpleGraph

private theorem p5a_eq_p5Representative_zero : p5a = p5Representative 0 := by
  ext u v; simp [p5Representative_adj]

private theorem p5a1_eq_p5Representative_three : p5a1 = p5Representative 3 := by
  ext u v; simp [p5Representative_adj]

private theorem p5ab_eq_p5Representative_five : p5ab = p5Representative 5 := by
  ext u v; simp [p5Representative_adj]

/-! ### 1. Counterexample to Corollary `cor:un2BMG-cograph` (`p5ab`) -/

section CounterexampleToCographCorollary

/-- The inclusive underlying simple graph of `p5ab` is `pathGraph 5`, which is not a cograph. -/
theorem not_isCograph_p5ab : ¬ p5ab.toSimpleGraphInclusive.IsCograph := by
  rw [p5ab_eq_p5Representative_five, p5Representative_toSimpleGraphInclusive 5]
  exact not_isCograph_pathGraph_five

/-- `p5ab` is a `2-BMG`, is explained as a `2-BMG` by `(p5Tree, 0, p5ParityColoring)`, and has a
non-cograph underlying simple graph. -/
theorem isTwoBMG_and_not_isCograph_p5ab :
    IsTwoBMG p5ab ∧ IsExplainedByTwoBMG p5ab ∧ ¬ p5ab.toSimpleGraphInclusive.IsCograph :=
  ⟨isTwoBMG_p5ab, isExplainedByTwoBMG_p5ab, not_isCograph_p5ab⟩

/-- There exists a 5-vertex `2-BMG` explained by a rooted phylogenetic tree whose inclusive
underlying undirected graph is not a cograph (`p5ab` on `Fin 5`). -/
theorem exists_isTwoBMG_not_isCograph :
    ∃ D : Digraph (Fin 5),
      IsTwoBMG D ∧ IsExplainedByTwoBMG D ∧ ¬ D.toSimpleGraphInclusive.IsCograph :=
  ⟨p5ab, isTwoBMG_and_not_isCograph_p5ab⟩

private def firstFourEquiv : Fin 4 ≃ ({0, 1, 2, 3} : Set (Fin 5)) where
  toFun
    | 0 => ⟨1, by simp⟩
    | 1 => ⟨0, by simp⟩
    | 2 => ⟨3, by simp⟩
    | 3 => ⟨2, by simp⟩
  invFun x :=
    if x.1 = 1 then 0 else if x.1 = 0 then 1 else if x.1 = 3 then 2 else 3
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    ext
    have hx := x.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h <;> simp [h]

/-- Restricting `p5ab` to the induced `P₄` subset `{0, 1, 2, 3}` produces a subdigraph isomorphic
to `p4_4` (via `0 ↦ 1, 1 ↦ 0, 2 ↦ 3, 3 ↦ 2`). -/
theorem nonempty_iso_p5ab_induce_p4_4 :
    Nonempty ((p5ab.induce ({0, 1, 2, 3} : Set (Fin 5))).Iso p4_4) := by
  have h : p4_4.Iso (p5ab.induce ({0, 1, 2, 3} : Set (Fin 5))) :=
    { toEquiv := firstFourEquiv
      map_rel_iff' := fun {i j} ↦ by
        rw [Digraph.induce_adj]
        fin_cases i <;> fin_cases j <;> simp [firstFourEquiv] }
  exact ⟨h.symm⟩

/-- Within the induced subdigraph `p5ab.induce {0, 1, 2, 3}`, vertex `3` is a sink (its only
out-neighbor `4` in `p5ab` lies outside `{0, 1, 2, 3}`). -/
theorem isSink_p5ab_induce_three :
    (p5ab.induce ({0, 1, 2, 3} : Set (Fin 5))).IsSink ⟨3, by simp⟩ := by
  rw [Digraph.isSink_iff]
  rintro ⟨w, hw⟩ hadj
  rw [Digraph.induce_adj, p5ab_adj] at hadj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp at hadj

/-- Consequently, `p5ab.induce {0, 1, 2, 3}` is not a `2-BMG`, even though `p5ab` itself is a
`2-BMG` (whose arc `3 → 4` removes the sink at `3`). -/
theorem not_isTwoBMG_p5ab_induce_first_four :
    ¬ IsTwoBMG (p5ab.induce ({0, 1, 2, 3} : Set (Fin 5))) := fun h ↦
  h.not_isSink ⟨3, by simp⟩ isSink_p5ab_induce_three

end CounterexampleToCographCorollary

/-! ### 2. Three Sharp Repairs of Corollary `cor:un2BMG-cograph` -/

section SharpRepairs

/-- **Sharp Repair 1 (at most 4 vertices)**: every `2-BMG` on at most four vertices has a cograph
inclusive underlying undirected graph. -/
theorem IsTwoBMG.isCograph_of_card_le_four {V : Type*} [Finite V] {D : Digraph V}
    (hD : IsTwoBMG D) (hcard : Nat.card V ≤ 4) : D.toSimpleGraphInclusive.IsCograph := by
  rw [SimpleGraph.isCograph_iff_not_hasInducedPath_four]
  intro hP4
  have hle : 4 ≤ Nat.card V := hP4.le_card
  have heq : Nat.card V = 4 := le_antisymm hcard hle
  obtain ⟨f⟩ := hP4
  cases nonempty_fintype V
  have hf_bij : Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨f.injective, ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, heq]
  let e : pathGraph 4 ≃g D.toSimpleGraphInclusive :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := f.map_rel_iff' }
  obtain ⟨v, hv⟩ := exists_isSink_of_isTwoQBMG_of_iso_pathGraph_four hD.isTwoQBMG ⟨e.symm⟩
  exact hD.not_isSink v hv

/-- **Sharp Repair 2 (sink-free induced `P₄` obstruction)**: no `2-qBMG` (in particular, no
`2-BMG`) contains a sink-free induced subdigraph whose underlying simple graph is `pathGraph 4`. -/
theorem IsTwoQBMG.not_exists_sinkFree_induced_pathGraph_four {V : Type*} {D : Digraph V}
    (hD : IsTwoQBMG D) :
    ¬ ∃ S : Set V, Nonempty ((D.induce S).toSimpleGraphInclusive ≃g pathGraph 4) ∧
      ∀ v : S, ¬ (D.induce S).IsSink v := by
  rintro ⟨S, hP4, hnosink⟩
  obtain ⟨v, hv⟩ := exists_isSink_of_isTwoQBMG_of_iso_pathGraph_four (hD.induce S) hP4
  exact hnosink v hv

/-- **Sharp Repair 2 (hereditary sink-free `P₄` corollary)**: a `2-qBMG` whose every induced `P₄`
subdigraph is sink-free (in particular, every hereditary `2-BMG`) has a cograph inclusive underlying
undirected graph. -/
theorem IsTwoQBMG.isCograph_of_forall_induce_not_isSink {V : Type*} {D : Digraph V}
    (hD : IsTwoQBMG D)
    (hsf : ∀ S : Set V, Nonempty ((D.induce S).toSimpleGraphInclusive ≃g pathGraph 4) →
      ∀ v : S, ¬ (D.induce S).IsSink v) :
    D.toSimpleGraphInclusive.IsCograph := by
  rw [SimpleGraph.isCograph_iff_not_hasInducedPath_four]
  rintro ⟨f⟩
  let S : Set V := Set.range f
  have hP4 : Nonempty ((D.induce S).toSimpleGraphInclusive ≃g pathGraph 4) := by
    rw [toSimpleGraphInclusive_induce]
    exact ⟨f.isoInduceRange.symm⟩
  exact hD.not_exists_sinkFree_induced_pathGraph_four ⟨S, hP4, hsf S hP4⟩

/-- **Sharp Repair 3 (reciprocal `2-BMG`s)**: every reciprocal `2-BMG` has a cograph inclusive
underlying undirected graph. -/
theorem IsReciprocalTwoBMG.isCograph_verified {V : Type*} {D : Digraph V}
    (h : IsReciprocalTwoBMG D) : D.toSimpleGraphInclusive.IsCograph :=
  h.isCograph

/-- Strict containment separating Repair 3 from general `2-BMG`s: `p5ab` is a tree-explained
`2-BMG` that is not reciprocal (since `2 → 1` is asymmetric). -/
theorem exists_isTwoBMG_not_isReciprocalTwoBMG :
    ∃ D : Digraph (Fin 5), IsTwoBMG D ∧ IsExplainedByTwoBMG D ∧ ¬ IsReciprocalTwoBMG D := by
  refine ⟨p5ab, isTwoBMG_p5ab, isExplainedByTwoBMG_p5ab, fun hrec ↦ ?_⟩
  have h12 : p5ab.Adj 1 2 := hrec.isSymmetric (by simp [p5ab_adj])
  simp [p5ab_adj] at h12

end SharpRepairs

/-! ### 3. Seven-Vertex Example Index Discrepancy and Repaired Digraph -/

section SevenVertexDiscrepancy

private def firstFiveRevEquiv : Fin 5 ≃ ({0, 1, 2, 3, 4} : Set (Fin 7)) where
  toFun
    | 0 => ⟨4, by simp⟩
    | 1 => ⟨3, by simp⟩
    | 2 => ⟨2, by simp⟩
    | 3 => ⟨1, by simp⟩
    | 4 => ⟨0, by simp⟩
  invFun x :=
    if x.1 = 4 then 0 else if x.1 = 3 then 1 else if x.1 = 2 then 2 else
      if x.1 = 1 then 3 else 4
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    ext
    have hx := x.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h | h <;> simp [h]

/-- In `sevenVertexExample`, the induced subdigraph on the first five vertices
`{0, 1, 2, 3, 4}` (`{v₁, v₂, v₃, v₄, v₅}`) is isomorphic to the 4-arc digraph `p5a`. -/
theorem nonempty_iso_sevenVertexExample_induce_first_five_p5a :
    Nonempty ((sevenVertexExample.induce ({0, 1, 2, 3, 4} : Set (Fin 7))).Iso p5a) := by
  have h : p5a.Iso (sevenVertexExample.induce ({0, 1, 2, 3, 4} : Set (Fin 7))) :=
    { toEquiv := firstFiveRevEquiv
      map_rel_iff' := fun {i j} ↦ by
        rw [Digraph.induce_adj]
        fin_cases i <;> fin_cases j <;> simp [firstFiveRevEquiv] }
  exact ⟨h.symm⟩

/-- Consequently, `sevenVertexExample.induce {0, 1, 2, 3, 4}` is not isomorphic to `p5a1`
(rather, `{0, 1, 2, 3, 6}` induces `p5a1`). -/
theorem not_iso_sevenVertexExample_induce_first_five_p5a1 :
    ¬ Nonempty ((sevenVertexExample.induce ({0, 1, 2, 3, 4} : Set (Fin 7))).Iso p5a1) := by
  rintro ⟨φ⟩
  obtain ⟨ψ⟩ := nonempty_iso_sevenVertexExample_induce_first_five_p5a
  have hcomp : (p5Representative 0).Iso (p5Representative 3) := by
    rw [← p5a_eq_p5Representative_zero, ← p5a1_eq_p5Representative_three]
    exact ψ.symm.trans φ
  exact not_iso_p5Representative (i := 0) (j := 3) (by decide) ⟨hcomp⟩

/-- Repaired 7-vertex digraph obtaining `p5a1` directly on `{0, 1, 2, 3, 4}` by reversing `(4, 3)`
to `(3, 4)` and adding `(0, 1)`. -/
def sevenVertexExampleRepaired : Digraph (Fin 7) where
  Adj u v :=
    (u = 3 ∧ v = 4) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨
      (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 6) ∨ (u = 0 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨
      (u = 5 ∧ v = 0) ∨ (u = 6 ∧ v = 3)

theorem sevenVertexExampleRepaired_def :
    sevenVertexExampleRepaired = ⟨fun u v ↦
      (u = 3 ∧ v = 4) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨
        (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 6) ∨ (u = 0 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨
        (u = 5 ∧ v = 0) ∨ (u = 6 ∧ v = 3)⟩ := by rfl

@[simp, grind =]
theorem sevenVertexExampleRepaired_adj (u v : Fin 7) :
    sevenVertexExampleRepaired.Adj u v ↔
      (u = 3 ∧ v = 4) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨
        (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 6) ∨ (u = 0 ∧ v = 5) ∨ (u = 2 ∧ v = 5) ∨
        (u = 5 ∧ v = 0) ∨ (u = 6 ∧ v = 3) := by rfl

/-- Decidability of adjacency for `sevenVertexExampleRepaired`. -/
instance instDecidableRelSevenVertexExampleRepairedAdj :
    DecidableRel sevenVertexExampleRepaired.Adj :=
  fun u v ↦ decidable_of_iff _ (sevenVertexExampleRepaired_adj u v).symm

/-- `sevenVertexExampleRepaired` is a `2-qBMG`. -/
theorem isTwoQBMG_sevenVertexExampleRepaired : IsTwoQBMG sevenVertexExampleRepaired := by
  refine isTwoQBMG_of_bool_coloring (fun v : Fin 7 ↦ decide (v.1 % 2 = 0)) ?_ ?_ ?_ ?_
  · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  · intro u t w v hut htw hvw
    rcases hut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      revert w v htw hvw <;> decide
  · intro u v w t huv hvw hwt
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      revert w t hvw hwt <;> decide
  · intro u v w huw hvw
    rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      revert v hvw <;> decide

private def firstFiveEquiv : Fin 5 ≃ ({0, 1, 2, 3, 4} : Set (Fin 7)) where
  toFun i := ⟨⟨i.1, by omega⟩, by fin_cases i <;> decide⟩
  invFun x := ⟨x.1.1, by
    have hx := x.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with h | h | h | h | h <;> rw [h] <;> decide⟩
  left_inv i := by ext; rfl
  right_inv x := by ext; rfl

/-- The induced subdigraph of `sevenVertexExampleRepaired` on `{0, 1, 2, 3, 4}` (`{v₁..v₅}`) is
isomorphic to `p5a1`. -/
theorem nonempty_iso_sevenVertexExampleRepaired_induce_first_five_p5a1 :
    Nonempty ((sevenVertexExampleRepaired.induce ({0, 1, 2, 3, 4} : Set (Fin 7))).Iso p5a1) := by
  have h : p5a1.Iso (sevenVertexExampleRepaired.induce ({0, 1, 2, 3, 4} : Set (Fin 7))) :=
    { toEquiv := firstFiveEquiv
      map_rel_iff' := fun {i j} ↦ by
        rw [Digraph.induce_adj]
        change sevenVertexExampleRepaired.Adj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ ↔ p5a1.Adj i j
        fin_cases i <;> fin_cases j <;> decide }
  exact ⟨h.symm⟩

end SevenVertexDiscrepancy

end Papers.arxiv_2408_09997
