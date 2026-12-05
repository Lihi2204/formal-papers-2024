module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme Ramos, Diogo Poças, Sérgio
   Pequito, "Distributed Graph Augmentation Protocols to Achieve Strong Connectivity in
   Multi-Agent Networks", arXiv:2411.06880v1, https://arxiv.org/abs/2411.06880v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06880.Basic

/-!
# Pedagogical Examples for Distributed Graph Augmentation

This module formalizes Section 4.1 of Ramos, Poças, and Pequito, *"Distributed Graph Augmentation
Protocols to Achieve Strong Connectivity in Multi-Agent Networks"* (`arXiv:2411.06880v1`), in Lean
with standard Lean axioms, building on `Papers.arxiv_2411_06880.Basic`:

1. **Running example (`Fin 6`, Figure 1)**:
   one-round update `runningStep1Graph := runningGraph.insertArc 5 0` verifying tightness of
   `(5, 0)` (1-based `(6, 1)`), reduction of `sourceSCCCount`, `targetSCCCount`, and
   `augmentationNumber` from `2` to `1`, sequential tightness of `[(5, 0), (1, 3)]`, and
   optimality of `runningAugSet`.
2. **Illustrative example 1 (`Fin 10`, Figure 2 and `exp1_D.tex`)**:
   the 14-arc weakly connected digraph `exp1Graph` (`exp1Network`) with `sourceSCCCount = 3`
   (`{0}`, `{2}`, `{8, 9}`), `targetSCCCount = 2` (`{3}`, `{1, 5, 6, 7}`), mixed SCC `{4}`, and
   `augmentationNumber = 3`, together with the sequential tight augmentation
   `exp1AugSet = {(3, 0), (1, 2), (0, 8)}` (where `(0, 8)` merges the original source `{0}`—turned
   into the unique target after two rounds—with `{8, 9}`).
3. **Illustrative example 2 (`Fin 14`, Figure 3 and `exp3_A.tex`)**:
   the 22-arc weakly connected digraph `exp2Graph` (`exp2Network`) with `sourceSCCCount = 3`
   (`{0, 1}`, `{2, 3}`, `{4, 5, 6, 7}`), `targetSCCCount = 2` (`{8, 9, 10}`, `{11, 12, 13}`), and
   `augmentationNumber = 3`, verifying optimality of the TikZ augmentation
   `exp2TikzAugSet = {(11, 4), (8, 2), (4, 0)}` and refuting the caption variant
   `exp2CaptionAugSet = {(8, 0), (11, 4), (4, 0)}`.

## Main declarations

- `Papers.arxiv_2411_06880.runningStep1Graph`,
  `Papers.arxiv_2411_06880.runningGraph_isTightEdge_5_0`,
  `Papers.arxiv_2411_06880.runningStep1Graph_sourceSCCCount`,
  `Papers.arxiv_2411_06880.runningStep1Graph_targetSCCCount`,
  `Papers.arxiv_2411_06880.runningStep1Graph_augmentationNumber`,
  `Papers.arxiv_2411_06880.runningAugSet`,
  `Papers.arxiv_2411_06880.runningGraph_isSequentialTightList`,
  `Papers.arxiv_2411_06880.runningAugSet_isMCDAPSolution`
- `Papers.arxiv_2411_06880.exp1Arcs`, `Papers.arxiv_2411_06880.exp1Graph`,
  `Papers.arxiv_2411_06880.exp1Network`, `Papers.arxiv_2411_06880.exp1Graph_isWeaklyConnected`,
  `Papers.arxiv_2411_06880.exp1Graph_sourceSCCCount`,
  `Papers.arxiv_2411_06880.exp1Graph_targetSCCCount`,
  `Papers.arxiv_2411_06880.exp1Graph_augmentationNumber`,
  `Papers.arxiv_2411_06880.exp1AugSet`, `Papers.arxiv_2411_06880.exp1AugSet_isMCDAPSolution`,
  `Papers.arxiv_2411_06880.exp1Graph_isSequentialTightList`
- `Papers.arxiv_2411_06880.exp2Arcs`, `Papers.arxiv_2411_06880.exp2Graph`,
  `Papers.arxiv_2411_06880.exp2Network`, `Papers.arxiv_2411_06880.exp2Graph_isWeaklyConnected`,
  `Papers.arxiv_2411_06880.exp2Graph_sourceSCCCount`,
  `Papers.arxiv_2411_06880.exp2Graph_targetSCCCount`,
  `Papers.arxiv_2411_06880.exp2Graph_augmentationNumber`,
  `Papers.arxiv_2411_06880.exp2TikzAugSet`,
  `Papers.arxiv_2411_06880.exp2TikzAugSet_isMCDAPSolution`,
  `Papers.arxiv_2411_06880.exp2CaptionAugSet`,
  `Papers.arxiv_2411_06880.exp2CaptionAugSet_not_isAugmentingArcSet`,
  `Papers.arxiv_2411_06880.exp2CaptionAugSet_not_isMCDAPSolution`

## Source correspondence

- `root.tex`:
  - Section 4.1, Figure 1 (Running Example), lines 686–713, 827–855, 1083–1141:
    `runningStep1Graph`, `runningGraph_isTightEdge_5_0`, `runningStep1Graph_sourceSCCCount`,
    `runningStep1Graph_targetSCCCount`, `runningStep1Graph_augmentationNumber`, `runningAugSet`,
    `runningGraph_isSequentialTightList`, `runningAugSet_isMCDAPSolution`.
  - Section 4.1, Figure 2 (Illustrative Example 1) and `exp1_D.tex` lines 24–42:
    `exp1Arcs`, `exp1Graph`, `exp1Network`, `exp1Graph_isWeaklyConnected`,
    `exp1Graph_sourceSCCCount`, `exp1Graph_targetSCCCount`, `exp1Graph_augmentationNumber`,
    `exp1AugSet`, `exp1AugSet_isMCDAPSolution`, `exp1Graph_isSequentialTightList`.
  - Section 4.1, Figure 3 (Illustrative Example 2) and `exp3_A.tex` lines 27–53:
    `exp2Arcs`, `exp2Graph`, `exp2Network`, `exp2Graph_isWeaklyConnected`,
    `exp2Graph_sourceSCCCount`, `exp2Graph_targetSCCCount`, `exp2Graph_augmentationNumber`,
    `exp2TikzAugSet`, `exp2TikzAugSet_isMCDAPSolution`, `exp2CaptionAugSet`,
    `exp2CaptionAugSet_not_isAugmentingArcSet`, `exp2CaptionAugSet_not_isMCDAPSolution`
    (see `README.md#formalization-notes`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2411_06880

section Helpers

private lemma card_scc_subtype_eq {V : Type*} {D : Digraph V} {P : D.SCC → Prop}
    {k : ℕ} (ι : Fin k → V) (hinj : Function.Injective (fun i ↦ D.toSCC (ι i)))
    (hmem : ∀ i, P (D.toSCC (ι i)))
    (hcov : ∀ v, P (D.toSCC v) → ∃ i, D.toSCC v = D.toSCC (ι i)) :
    Nat.card {C : D.SCC // P C} = k := by
  have hbij : Function.Bijective
      (fun i : Fin k ↦ (⟨D.toSCC (ι i), hmem i⟩ : {C : D.SCC // P C})) :=
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨C, hC⟩ ↦ by
      obtain ⟨v, hv⟩ := D.toSCC_surjective C
      obtain ⟨i, hi⟩ := hcov v (hv ▸ hC)
      exact ⟨i, Subtype.ext (hi.symm.trans hv)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

private lemma isSource_of_closed_adj {V : Type*} {D : Digraph V} {S : Set V}
    (hstrong : ∀ u ∈ S, ∀ w ∈ S, ReflTransGen D.Adj u w)
    (hclosed : ∀ v ∈ S, ∀ u : V, D.Adj u v → u ∈ S) {v : V} (hv : v ∈ S) :
    (D.toSCC v).carrier = S ∧ (D.toSCC v).IsSource := by
  have hrev := Digraph.isSink_of_closed_adj (D := D.reverse) (S := S)
    (fun u hu w hw ↦ Digraph.reflTransGen_reverse_iff.mpr (hstrong w hw u hu))
    (fun u hu w huw ↦ hclosed u hu w huw) hv
  have hcar : (D.toSCC v).carrier = S := by
    have h := Digraph.carrier_sccReverseEquiv D (D.reverse.toSCC v)
    rw [Digraph.sccReverseEquiv_toSCC] at h
    exact h.trans hrev.1
  exact ⟨hcar, (Digraph.SCC.isSink_reverse_iff_isSource (D.reverse.toSCC v)).mp hrev.2⟩

private lemma isStrictSource_of_carrier_adj {V : Type*} {D : Digraph V} {S : Set V} {u v w : V}
    (hcar : (D.toSCC u).carrier = S) (hsrc : (D.toSCC u).IsSource)
    (hv : v ∈ S) (hvw : D.Adj v w) (hw : w ∉ S) :
    (D.toSCC u).IsStrictSource := by
  refine ⟨hsrc, fun hsink ↦ hw ?_⟩
  rw [← hcar]
  exact hsink.mem_carrier_of_adj (hcar ▸ hv) hvw

private lemma isStrictSink_of_carrier_adj {V : Type*} {D : Digraph V} {S : Set V} {u v w : V}
    (hcar : (D.toSCC v).carrier = S) (hsink : (D.toSCC v).IsSink)
    (hu : u ∈ S) (hwu : D.Adj w u) (hw : w ∉ S) :
    (D.toSCC v).IsStrictSink := by
  refine ⟨hsink, fun hsrc ↦ hw ?_⟩
  rw [← hcar]
  exact hsrc.mem_carrier_of_adj (hcar ▸ hu) hwu

private lemma not_isSource_of_source_carrier {V : Type*} {D : Digraph V} {S : Set V} {s x : V}
    (hcar : (D.toSCC s).carrier = S)
    (hsx : ReflTransGen D.Adj s x) (hx : x ∉ S) : ¬ (D.toSCC x).IsSource := by
  intro hxsrc
  have hs_mem : s ∈ (D.toSCC x).carrier := hxsrc.mem_carrier_of_reflTransGen rfl hsx
  have hx_mem : x ∈ (D.toSCC s).carrier := (hs_mem.symm : D.toSCC x = D.toSCC s) ▸ rfl
  exact hx (hcar ▸ hx_mem)

private lemma not_isSink_of_sink_carrier {V : Type*} {D : Digraph V} {T : Set V} {t x : V}
    (hcar : (D.toSCC t).carrier = T)
    (hxt : ReflTransGen D.Adj x t) (hx : x ∉ T) : ¬ (D.toSCC x).IsSink := by
  intro hxsink
  have ht_mem : t ∈ (D.toSCC x).carrier := hxsink.mem_carrier_of_reflTransGen rfl hxt
  have hx_mem : x ∈ (D.toSCC t).carrier := (ht_mem.symm : D.toSCC x = D.toSCC t) ▸ rfl
  exact hx (hcar ▸ hx_mem)

private lemma toSCC_eq_of_mem {V : Type*} {D : Digraph V} {S : Set V} {y : V} (x : V)
    (hcar : (D.toSCC y).carrier = S) (hx : x ∈ S) : D.toSCC x = D.toSCC y := by
  rw [← hcar] at hx; exact hx

private lemma toSCC_ne_of_mem {V : Type*} {D : Digraph V} {S : Set V} {x : V} (y : V)
    (hcar : (D.toSCC x).carrier = S) (hy : y ∉ S) : D.toSCC x ≠ D.toSCC y := by
  intro h; apply hy; rw [← hcar]; exact h.symm

private lemma closed_out_of_list {n : ℕ} {D : Digraph (Fin n)}
    {arcs : List (Fin n × Fin n)} (hadj : ∀ u v, D.Adj u v ↔ (u, v) ∈ arcs)
    {S : List (Fin n)}
    (h : arcs.all (fun e ↦ !(decide (e.1 ∈ S)) || decide (e.2 ∈ S)) = true) :
    ∀ u ∈ {x : Fin n | x ∈ S}, ∀ w : Fin n, D.Adj u w → w ∈ {x : Fin n | x ∈ S} := by
  intro u hu w huw
  have hmem := (List.all_eq_true.mp h) (u, w) ((hadj u w).mp huw)
  have hu_mem : u ∈ S := hu
  simpa [hu_mem] using hmem

private lemma closed_in_of_list {n : ℕ} {D : Digraph (Fin n)}
    {arcs : List (Fin n × Fin n)} (hadj : ∀ u v, D.Adj u v ↔ (u, v) ∈ arcs)
    {S : List (Fin n)}
    (h : arcs.all (fun e ↦ !(decide (e.2 ∈ S)) || decide (e.1 ∈ S)) = true) :
    ∀ v ∈ {x : Fin n | x ∈ S}, ∀ u : Fin n, D.Adj u v → u ∈ {x : Fin n | x ∈ S} := by
  intro v hv u huv
  have hmem := (List.all_eq_true.mp h) (u, v) ((hadj u v).mp huv)
  have hv_mem : v ∈ S := hv
  simpa [hv_mem] using hmem

private lemma incl_reach_of_adj {V : Type*} {D : Digraph V} {u v : V}
    (hne : u ≠ v) (h : D.Adj u v) : D.toSimpleGraphInclusive.Reachable u v :=
  SimpleGraph.Adj.reachable ⟨hne, .inl h⟩

private lemma strong_singleton {V : Type*} {D : Digraph V} (a : V) :
    ∀ u ∈ {x : V | x ∈ [a]}, ∀ w ∈ {x : V | x ∈ [a]}, ReflTransGen D.Adj u w := by
  intro u hu w hw
  simp only [Set.mem_ofPred_eq, List.mem_singleton] at hu hw
  subst hu hw
  exact .refl

private lemma strong_pair {V : Type*} {D : Digraph V} {a b : V}
    (hab : D.Adj a b) (hba : D.Adj b a) :
    ∀ u ∈ {x : V | x ∈ [a, b]}, ∀ w ∈ {x : V | x ∈ [a, b]}, ReflTransGen D.Adj u w := by
  intro u hu w hw
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hu hw
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  exacts [.refl, .single hab, .single hba, .refl]

private lemma strong_cycle3 {V : Type*} {D : Digraph V} {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hca : D.Adj c a) :
    ∀ u ∈ {x : V | x ∈ [a, b, c]}, ∀ w ∈ {x : V | x ∈ [a, b, c]}, ReflTransGen D.Adj u w := by
  have hto : ∀ u ∈ {x : V | x ∈ [a, b, c]}, ReflTransGen D.Adj u a := fun u hu ↦ by
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    exacts [.refl, (ReflTransGen.single hbc).tail hca, .single hca]
  have hfrom : ∀ w ∈ {x : V | x ∈ [a, b, c]}, ReflTransGen D.Adj a w := fun w hw ↦ by
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [.refl, .single hab, (ReflTransGen.single hab).tail hbc]
  exact fun u hu w hw ↦ (hto u hu).trans (hfrom w hw)

end Helpers

section RunningExample

private def runningArcList : List (Fin 6 × Fin 6) :=
  [(0, 1), (1, 2), (2, 1), (3, 4), (4, 3), (4, 5), (0, 5)]

private lemma runningGraph_adj_list (u v : Fin 6) :
    runningGraph.Adj u v ↔ (u, v) ∈ runningArcList := by
  rw [runningGraph_adj]
  simp [runningArcList, Prod.mk.injEq]

/-- The digraph obtained after round 1 of the running example by inserting the arc `(5, 0)`
(corresponding to `(6, 1)` in 1-based indexing). -/
def runningStep1Graph : Digraph (Fin 6) :=
  runningGraph.insertArc 5 0

/-- Adjacency characterization for `runningStep1Graph`. -/
@[simp, grind =] theorem runningStep1Graph_adj (u v : Fin 6) :
    runningStep1Graph.Adj u v ↔ runningGraph.Adj u v ∨ (u = 5 ∧ v = 0) := .rfl

/-- Decidable adjacency instance for `runningStep1Graph`. -/
instance instDecidableRelRunningStep1GraphAdj : DecidableRel runningStep1Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (runningGraph.Adj u v ∨ (u = 5 ∧ v = 0)))

private def runningStep1ArcList : List (Fin 6 × Fin 6) :=
  (5, 0) :: runningArcList

private lemma runningStep1Graph_adj_list (u v : Fin 6) :
    runningStep1Graph.Adj u v ↔ (u, v) ∈ runningStep1ArcList := by
  rw [runningStep1Graph_adj, runningGraph_adj_list]
  simp [runningStep1ArcList, Prod.mk.injEq, or_comm]

/-- Weak connectivity of `runningStep1Graph`. -/
theorem runningStep1Graph_isWeaklyConnected : runningStep1Graph.IsWeaklyConnected :=
  Digraph.isWeaklyConnected_insertArc runningGraph_isWeaklyConnected 5 0

private lemma runningGraph_scc0_strict :
    (runningGraph.toSCC 0).carrier = {x : Fin 6 | x ∈ [(0 : Fin 6)]} ∧
      (runningGraph.toSCC 0).IsStrictSource := by
  have h0 := isSource_of_closed_adj (strong_singleton (0 : Fin 6))
    (closed_in_of_list runningGraph_adj_list (by decide)) (v := 0) (by decide)
  exact ⟨h0.1, isStrictSource_of_carrier_adj h0.1 h0.2 (by decide)
    (by simp : runningGraph.Adj 0 1) (by decide)⟩

private lemma runningGraph_scc3_strict :
    (runningGraph.toSCC 3).carrier = {x : Fin 6 | x ∈ [(3 : Fin 6), 4]} ∧
      (runningGraph.toSCC 3).IsStrictSource := by
  have h3 := isSource_of_closed_adj
    (strong_pair (by simp : runningGraph.Adj 3 4) (by simp : runningGraph.Adj 4 3))
    (closed_in_of_list runningGraph_adj_list (by decide)) (v := 3) (by decide)
  exact ⟨h3.1, isStrictSource_of_carrier_adj h3.1 h3.2 (by decide)
    (by simp : runningGraph.Adj 4 5) (by decide)⟩

private lemma runningGraph_scc5_strict :
    (runningGraph.toSCC 5).carrier = {x : Fin 6 | x ∈ [(5 : Fin 6)]} ∧
      (runningGraph.toSCC 5).IsStrictSink := by
  have h5 := Digraph.isSink_of_closed_adj (strong_singleton (5 : Fin 6))
    (closed_out_of_list runningGraph_adj_list (by decide)) (v := 5) (by decide)
  exact ⟨h5.1, isStrictSink_of_carrier_adj h5.1 h5.2 (by decide)
    (by simp : runningGraph.Adj 4 5) (by decide)⟩

private lemma runningGraph_scc1_strict :
    (runningGraph.toSCC 1).carrier = {x : Fin 6 | x ∈ [(1 : Fin 6), 2]} ∧
      (runningGraph.toSCC 1).IsStrictSink := by
  have h1 := Digraph.isSink_of_closed_adj
    (strong_pair (by simp : runningGraph.Adj 1 2) (by simp : runningGraph.Adj 2 1))
    (closed_out_of_list runningGraph_adj_list (by decide)) (v := 1) (by decide)
  exact ⟨h1.1, isStrictSink_of_carrier_adj h1.1 h1.2 (by decide)
    (by simp : runningGraph.Adj 0 1) (by decide)⟩

/-- In the running example, `runningGraph` has `2` strict source SCCs (`{0}` and `{3, 4}`). -/
theorem runningGraph_sourceSCCCount : runningGraph.sourceSCCCount = 2 := by
  rw [Digraph.sourceSCCCount_def]
  refine card_scc_subtype_eq ![0, 3] ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (toSCC_ne_of_mem 3 runningGraph_scc0_strict.1 (by decide) h).elim
    · exact (toSCC_ne_of_mem 3 runningGraph_scc0_strict.1 (by decide) h.symm).elim
    · rfl
  · intro i; fin_cases i
    exacts [runningGraph_scc0_strict.2, runningGraph_scc3_strict.2]
  · intro v hv
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact (hv.2 runningGraph_scc1_strict.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 2 runningGraph_scc1_strict.1
        (by decide)).symm ▸ runningGraph_scc1_strict.2.1)).elim
    · exact ⟨1, rfl⟩
    · exact ⟨1, toSCC_eq_of_mem 4 runningGraph_scc3_strict.1 (by decide)⟩
    · exact (hv.2 runningGraph_scc5_strict.2.1).elim

/-- In the running example, `runningGraph` has `2` strict sink SCCs (`{5}` and `{1, 2}`). -/
theorem runningGraph_targetSCCCount : runningGraph.targetSCCCount = 2 := by
  rw [Digraph.targetSCCCount_def]
  refine card_scc_subtype_eq ![5, 1] ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (toSCC_ne_of_mem 1 runningGraph_scc5_strict.1 (by decide) h).elim
    · exact (toSCC_ne_of_mem 1 runningGraph_scc5_strict.1 (by decide) h.symm).elim
    · rfl
  · intro i; fin_cases i
    exacts [runningGraph_scc5_strict.2, runningGraph_scc1_strict.2]
  · intro v hv
    fin_cases v
    · exact (hv.2 runningGraph_scc0_strict.2.1).elim
    · exact ⟨1, rfl⟩
    · exact ⟨1, toSCC_eq_of_mem 2 runningGraph_scc1_strict.1 (by decide)⟩
    · exact (hv.2 runningGraph_scc3_strict.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 4 runningGraph_scc3_strict.1
        (by decide)).symm ▸ runningGraph_scc3_strict.2.1)).elim
    · exact ⟨0, rfl⟩

/-- The edge `(5, 0)` (1-based `(6, 1)`) inserted in round 1 of the running example is tight for
`runningGraph`. -/
theorem runningGraph_isTightEdge_5_0 : isTightEdge runningGraph 5 0 := by
  refine ⟨by simp, runningGraph_scc0_strict.2, runningGraph_scc5_strict.2, ?_, ?_⟩
  · refine .inr ⟨3, runningGraph_scc3_strict.2, ?_, ?_⟩
    · exact (toSCC_ne_of_mem 3 runningGraph_scc0_strict.1 (by decide)).symm
    · exact (ReflTransGen.single (by simp : runningGraph.Adj 3 4)).tail
        (by simp : runningGraph.Adj 4 5)
  · refine .inr ⟨1, runningGraph_scc1_strict.2, ?_, ?_⟩
    · exact (toSCC_ne_of_mem 1 runningGraph_scc5_strict.1 (by decide)).symm
    · exact ReflTransGen.single (by simp : runningGraph.Adj 0 1)

private lemma runningStep1Graph_scc3_strict :
    (runningStep1Graph.toSCC 3).carrier = {x : Fin 6 | x ∈ [(3 : Fin 6), 4]} ∧
      (runningStep1Graph.toSCC 3).IsStrictSource := by
  have h3 := isSource_of_closed_adj
    (strong_pair (by simp : runningStep1Graph.Adj 3 4)
      (by simp : runningStep1Graph.Adj 4 3))
    (closed_in_of_list runningStep1Graph_adj_list (by decide)) (v := 3) (by decide)
  exact ⟨h3.1, isStrictSource_of_carrier_adj h3.1 h3.2 (by decide)
    (by simp : runningStep1Graph.Adj 4 5) (by decide)⟩

private lemma runningStep1Graph_scc1_strict :
    (runningStep1Graph.toSCC 1).carrier = {x : Fin 6 | x ∈ [(1 : Fin 6), 2]} ∧
      (runningStep1Graph.toSCC 1).IsStrictSink := by
  have h1 := Digraph.isSink_of_closed_adj
    (strong_pair (by simp : runningStep1Graph.Adj 1 2)
      (by simp : runningStep1Graph.Adj 2 1))
    (closed_out_of_list runningStep1Graph_adj_list (by decide)) (v := 1) (by decide)
  exact ⟨h1.1, isStrictSink_of_carrier_adj h1.1 h1.2 (by decide)
    (by simp : runningStep1Graph.Adj 0 1) (by decide)⟩

/-- After inserting `(5, 0)`, `runningStep1Graph` has `1` strict source SCC (`{3, 4}`). -/
theorem runningStep1Graph_sourceSCCCount : runningStep1Graph.sourceSCCCount = 1 := by
  rw [Digraph.sourceSCCCount_def]
  refine card_scc_subtype_eq ![3] (fun i j _ ↦ Subsingleton.elim i j)
    (fun i ↦ by fin_cases i; exact runningStep1Graph_scc3_strict.2) ?_
  intro v hv
  have h35 : ReflTransGen runningStep1Graph.Adj 3 5 :=
    (ReflTransGen.single (by simp : runningStep1Graph.Adj 3 4)).tail
      (by simp : runningStep1Graph.Adj 4 5)
  have h30 : ReflTransGen runningStep1Graph.Adj 3 0 :=
    h35.tail (by simp : runningStep1Graph.Adj 5 0)
  fin_cases v
  · exact (not_isSource_of_source_carrier runningStep1Graph_scc3_strict.1
      h30 (by decide) hv.1).elim
  · exact (hv.2 runningStep1Graph_scc1_strict.2.1).elim
  · exact (hv.2 ((toSCC_eq_of_mem 2 runningStep1Graph_scc1_strict.1
      (by decide)).symm ▸ runningStep1Graph_scc1_strict.2.1)).elim
  · exact ⟨0, rfl⟩
  · exact ⟨0, toSCC_eq_of_mem 4 runningStep1Graph_scc3_strict.1 (by decide)⟩
  · exact (not_isSource_of_source_carrier runningStep1Graph_scc3_strict.1
      h35 (by decide) hv.1).elim

/-- After inserting `(5, 0)`, `runningStep1Graph` has `1` strict sink SCC (`{1, 2}`). -/
theorem runningStep1Graph_targetSCCCount : runningStep1Graph.targetSCCCount = 1 := by
  rw [Digraph.targetSCCCount_def]
  refine card_scc_subtype_eq ![1] (fun i j _ ↦ Subsingleton.elim i j)
    (fun i ↦ by fin_cases i; exact runningStep1Graph_scc1_strict.2) ?_
  intro v hv
  have h01 : ReflTransGen runningStep1Graph.Adj 0 1 :=
    ReflTransGen.single (by simp : runningStep1Graph.Adj 0 1)
  have h51 : ReflTransGen runningStep1Graph.Adj 5 1 :=
    ReflTransGen.head (by simp : runningStep1Graph.Adj 5 0) h01
  fin_cases v
  · exact (not_isSink_of_sink_carrier runningStep1Graph_scc1_strict.1
      h01 (by decide) hv.1).elim
  · exact ⟨0, rfl⟩
  · exact ⟨0, toSCC_eq_of_mem 2 runningStep1Graph_scc1_strict.1 (by decide)⟩
  · exact (hv.2 runningStep1Graph_scc3_strict.2.1).elim
  · exact (hv.2 ((toSCC_eq_of_mem 4 runningStep1Graph_scc3_strict.1
      (by decide)).symm ▸ runningStep1Graph_scc3_strict.2.1)).elim
  · exact (not_isSink_of_sink_carrier runningStep1Graph_scc1_strict.1
      h51 (by decide) hv.1).elim

/-- After inserting `(5, 0)`, `runningStep1Graph` has augmentation number `1`. -/
theorem runningStep1Graph_augmentationNumber : runningStep1Graph.augmentationNumber = 1 := by
  rw [Digraph.augmentationNumber_def, runningStep1Graph_sourceSCCCount,
    runningStep1Graph_targetSCCCount]
  rfl

/-- The two-edge augmenting arc set `{(5, 0), (1, 3)}` (1-based `{(6, 1), (2, 4)}`) computed for
the running example. -/
def runningAugSet : Finset (Fin 6 × Fin 6) := {(5, 0), (1, 3)}

/-- The ordered list `[(5, 0), (1, 3)]` (1-based `[(6, 1), (2, 4)]`) is sequentially tight for
`runningGraph`. -/
theorem runningGraph_isSequentialTightList :
    runningGraph.IsSequentialTightList [(5, 0), (1, 3)] := by
  rw [Digraph.isSequentialTightList_cons]
  refine ⟨runningGraph_isTightEdge_5_0, ?_⟩
  rw [Digraph.isSequentialTightList_cons]
  refine ⟨?_, trivial⟩
  change runningStep1Graph.IsTightArc 1 3
  exact ⟨by simp, runningStep1Graph_scc3_strict.2, runningStep1Graph_scc1_strict.2,
    .inl runningStep1Graph_sourceSCCCount, .inl runningStep1Graph_targetSCCCount⟩

/-- The set `runningAugSet` is a valid MCDAP solution for `runningGraph`. -/
theorem runningAugSet_isMCDAPSolution : isMCDAPSolution runningGraph runningAugSet :=
  runningNetwork_mcdap_solution.1

end RunningExample

section IllustrativeExample1

/-- Ordered list of the 14 black directed arcs of Illustrative Example 1 (`Fin 10`). -/
def exp1ArcList : List (Fin 10 × Fin 10) :=
  [(0, 4), (0, 5), (1, 6), (1, 7), (2, 4), (4, 3), (5, 1), (6, 5), (7, 1), (8, 1), (8, 3),
    (8, 9), (9, 5), (9, 8)]

/-- The 14 black directed arcs of Illustrative Example 1 (`Fin 10`, where `i` represents agent
`i + 1`). -/
def exp1Arcs : Finset (Fin 10 × Fin 10) :=
  exp1ArcList.toFinset

/-- The 10-vertex digraph of Illustrative Example 1, indexed 0-based on `Fin 10`. -/
def exp1Graph : Digraph (Fin 10) where
  Adj u v := (u, v) ∈ exp1ArcList

private lemma exp1Graph_adj_list (u v : Fin 10) :
    exp1Graph.Adj u v ↔ (u, v) ∈ exp1ArcList := .rfl

/-- Adjacency characterization for `exp1Graph`. -/
@[simp, grind =] theorem exp1Graph_adj (u v : Fin 10) :
    exp1Graph.Adj u v ↔ (u, v) ∈ exp1Arcs :=
  List.mem_toFinset.symm

/-- Arc-set equality for `exp1Graph`. -/
theorem exp1Graph_eq_ofArcSet :
    exp1Graph = Digraph.ofArcSet (exp1Arcs : Set (Fin 10 × Fin 10)) := by
  ext u v; simp [Digraph.ofArcSet_adj]

/-- Decidable adjacency instance for `exp1Graph`. -/
instance instDecidableRelExp1GraphAdj : DecidableRel exp1Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u, v) ∈ exp1ArcList))

/-- The digraph `exp1Graph` is weakly connected. -/
theorem exp1Graph_isWeaklyConnected : exp1Graph.IsWeaklyConnected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ x : Fin 10, exp1Graph.toSimpleGraphInclusive.Reachable x 0 := by
    have h04 := incl_reach_of_adj (D := exp1Graph) (u := 0) (v := 4) (by decide) (by decide)
    have h24 := incl_reach_of_adj (D := exp1Graph) (u := 2) (v := 4) (by decide) (by decide)
    have h43 := incl_reach_of_adj (D := exp1Graph) (u := 4) (v := 3) (by decide) (by decide)
    have h05 := incl_reach_of_adj (D := exp1Graph) (u := 0) (v := 5) (by decide) (by decide)
    have h51 := incl_reach_of_adj (D := exp1Graph) (u := 5) (v := 1) (by decide) (by decide)
    have h65 := incl_reach_of_adj (D := exp1Graph) (u := 6) (v := 5) (by decide) (by decide)
    have h17 := incl_reach_of_adj (D := exp1Graph) (u := 1) (v := 7) (by decide) (by decide)
    have h81 := incl_reach_of_adj (D := exp1Graph) (u := 8) (v := 1) (by decide) (by decide)
    have h95 := incl_reach_of_adj (D := exp1Graph) (u := 9) (v := 5) (by decide) (by decide)
    intro x
    fin_cases x
    · exact .rfl
    · exact h51.symm.trans h05.symm
    · exact h24.trans h04.symm
    · exact h43.symm.trans h04.symm
    · exact h04.symm
    · exact h05.symm
    · exact h65.trans h05.symm
    · exact h17.symm.trans (h51.symm.trans h05.symm)
    · exact h81.trans (h51.symm.trans h05.symm)
    · exact h95.trans h05.symm
  exact (h0 u).trans (h0 v).symm

/-- Non-degenerate instantiation of `DistributedNetwork` on Illustrative Example 1 (`Fin 10`). -/
def exp1Network : DistributedNetwork (Fin 10) where
  graph := exp1Graph
  weaklyConnected := exp1Graph_isWeaklyConnected

private lemma exp1Graph_scc0_strict :
    (exp1Graph.toSCC 0).carrier = {x : Fin 10 | x ∈ [(0 : Fin 10)]} ∧
      (exp1Graph.toSCC 0).IsStrictSource := by
  have h0 := isSource_of_closed_adj (strong_singleton (0 : Fin 10))
    (closed_in_of_list exp1Graph_adj_list (by decide)) (v := 0) (by decide)
  exact ⟨h0.1, isStrictSource_of_carrier_adj h0.1 h0.2 (by decide)
    (by decide : exp1Graph.Adj 0 4) (by decide)⟩

private lemma exp1Graph_scc2_strict :
    (exp1Graph.toSCC 2).carrier = {x : Fin 10 | x ∈ [(2 : Fin 10)]} ∧
      (exp1Graph.toSCC 2).IsStrictSource := by
  have h2 := isSource_of_closed_adj (strong_singleton (2 : Fin 10))
    (closed_in_of_list exp1Graph_adj_list (by decide)) (v := 2) (by decide)
  exact ⟨h2.1, isStrictSource_of_carrier_adj h2.1 h2.2 (by decide)
    (by decide : exp1Graph.Adj 2 4) (by decide)⟩

private lemma exp1Graph_scc8_strict :
    (exp1Graph.toSCC 8).carrier = {x : Fin 10 | x ∈ [(8 : Fin 10), 9]} ∧
      (exp1Graph.toSCC 8).IsStrictSource := by
  have h8 := isSource_of_closed_adj
    (strong_pair (by decide : exp1Graph.Adj 8 9) (by decide : exp1Graph.Adj 9 8))
    (closed_in_of_list exp1Graph_adj_list (by decide)) (v := 8) (by decide)
  exact ⟨h8.1, isStrictSource_of_carrier_adj h8.1 h8.2 (by decide)
    (by decide : exp1Graph.Adj 8 1) (by decide)⟩

private lemma exp1Graph_scc3_strict :
    (exp1Graph.toSCC 3).carrier = {x : Fin 10 | x ∈ [(3 : Fin 10)]} ∧
      (exp1Graph.toSCC 3).IsStrictSink := by
  have h3 := Digraph.isSink_of_closed_adj (strong_singleton (3 : Fin 10))
    (closed_out_of_list exp1Graph_adj_list (by decide)) (v := 3) (by decide)
  exact ⟨h3.1, isStrictSink_of_carrier_adj h3.1 h3.2 (by decide)
    (by decide : exp1Graph.Adj 4 3) (by decide)⟩

private lemma exp1Graph_scc1_strict :
    (exp1Graph.toSCC 1).carrier = {x : Fin 10 | x ∈ [(1 : Fin 10), 5, 6, 7]} ∧
      (exp1Graph.toSCC 1).IsStrictSink := by
  have h16 : exp1Graph.Adj 1 6 := by decide
  have h65 : exp1Graph.Adj 6 5 := by decide
  have h51 : exp1Graph.Adj 5 1 := by decide
  have h17 : exp1Graph.Adj 1 7 := by decide
  have h71 : exp1Graph.Adj 7 1 := by decide
  have hto1 : ∀ u ∈ {x : Fin 10 | x ∈ [(1 : Fin 10), 5, 6, 7]},
      ReflTransGen exp1Graph.Adj u 1 := by
    intro u hu
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact .refl
    · exact .single h51
    · exact (ReflTransGen.single h65).tail h51
    · exact .single h71
  have hfrom1 : ∀ w ∈ {x : Fin 10 | x ∈ [(1 : Fin 10), 5, 6, 7]},
      ReflTransGen exp1Graph.Adj 1 w := by
    intro w hw
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact .refl
    · exact (ReflTransGen.single h16).tail h65
    · exact .single h16
    · exact .single h17
  have h1 := Digraph.isSink_of_closed_adj
    (fun u hu w hw ↦ (hto1 u hu).trans (hfrom1 w hw))
    (closed_out_of_list exp1Graph_adj_list (by decide)) (v := 1) (by decide)
  exact ⟨h1.1, isStrictSink_of_carrier_adj h1.1 h1.2 (by decide)
    (by decide : exp1Graph.Adj 0 5) (by decide)⟩

/-- In `exp1Graph`, the singleton `{4}` (1-based `{5}`) is a mixed SCC (`m`-SCC). -/
theorem exp1Graph_scc4_isMixed :
    (exp1Graph.toSCC 4).carrier = {4} ∧ (exp1Graph.toSCC 4).IsMixed := by
  have hnsrc : ¬ (exp1Graph.toSCC 4).IsSource :=
    not_isSource_of_source_carrier exp1Graph_scc0_strict.1
      (.single (by decide : exp1Graph.Adj 0 4)) (by decide)
  have hnsink : ¬ (exp1Graph.toSCC 4).IsSink :=
    not_isSink_of_sink_carrier exp1Graph_scc3_strict.1
      (.single (by decide : exp1Graph.Adj 4 3)) (by decide)
  refine ⟨?_, hnsrc, hnsink⟩
  ext w
  simp only [Digraph.SCC.mem_carrier, Digraph.toSCC_eq_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hw4, h4w⟩ ↦ ?_, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩
  rcases ReflTransGen.cases_head h4w with rfl | ⟨y, h4y, hyw⟩
  · rfl
  · have hy3 : y = 3 := by
      have hy_mem : (4, y) ∈ exp1ArcList := h4y
      fin_cases y <;> simp_all [exp1ArcList]
    subst hy3
    have hw3 : w ∈ (exp1Graph.toSCC 3).carrier :=
      exp1Graph_scc3_strict.2.1.mem_carrier_of_reflTransGen rfl hyw
    rw [exp1Graph_scc3_strict.1] at hw3
    have hw_eq : w = 3 := by simpa using hw3
    subst hw_eq
    have h34 : (4 : Fin 10) ∈ (exp1Graph.toSCC 3).carrier :=
      exp1Graph_scc3_strict.2.1.mem_carrier_of_reflTransGen rfl hw4
    rw [exp1Graph_scc3_strict.1] at h34
    exact absurd h34 (by decide)

/-- `exp1Graph` has `3` strict source SCCs (`{0}`, `{2}`, and `{8, 9}`). -/
theorem exp1Graph_sourceSCCCount : exp1Graph.sourceSCCCount = 3 := by
  rw [Digraph.sourceSCCCount_def]
  refine card_scc_subtype_eq ![0, 2, 8] ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (toSCC_ne_of_mem 2 exp1Graph_scc0_strict.1 (by decide) h).elim
    · exact (toSCC_ne_of_mem 8 exp1Graph_scc0_strict.1 (by decide) h).elim
    · exact (toSCC_ne_of_mem 2 exp1Graph_scc0_strict.1 (by decide) h.symm).elim
    · rfl
    · exact (toSCC_ne_of_mem 8 exp1Graph_scc2_strict.1 (by decide) h).elim
    · exact (toSCC_ne_of_mem 8 exp1Graph_scc0_strict.1 (by decide) h.symm).elim
    · exact (toSCC_ne_of_mem 8 exp1Graph_scc2_strict.1 (by decide) h.symm).elim
    · rfl
  · intro i; fin_cases i
    exacts [exp1Graph_scc0_strict.2, exp1Graph_scc2_strict.2, exp1Graph_scc8_strict.2]
  · intro v hv
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact (hv.2 exp1Graph_scc1_strict.2.1).elim
    · exact ⟨1, rfl⟩
    · exact (hv.2 exp1Graph_scc3_strict.2.1).elim
    · exact (exp1Graph_scc4_isMixed.2.1 hv.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 5 exp1Graph_scc1_strict.1
        (by decide)).symm ▸ exp1Graph_scc1_strict.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 6 exp1Graph_scc1_strict.1
        (by decide)).symm ▸ exp1Graph_scc1_strict.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 7 exp1Graph_scc1_strict.1
        (by decide)).symm ▸ exp1Graph_scc1_strict.2.1)).elim
    · exact ⟨2, rfl⟩
    · exact ⟨2, toSCC_eq_of_mem 9 exp1Graph_scc8_strict.1 (by decide)⟩

/-- `exp1Graph` has `2` strict sink SCCs (`{3}` and `{1, 5, 6, 7}`). -/
theorem exp1Graph_targetSCCCount : exp1Graph.targetSCCCount = 2 := by
  rw [Digraph.targetSCCCount_def]
  refine card_scc_subtype_eq ![3, 1] ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (toSCC_ne_of_mem 1 exp1Graph_scc3_strict.1 (by decide) h).elim
    · exact (toSCC_ne_of_mem 1 exp1Graph_scc3_strict.1 (by decide) h.symm).elim
    · rfl
  · intro i; fin_cases i
    exacts [exp1Graph_scc3_strict.2, exp1Graph_scc1_strict.2]
  · intro v hv
    fin_cases v
    · exact (hv.2 exp1Graph_scc0_strict.2.1).elim
    · exact ⟨1, rfl⟩
    · exact (hv.2 exp1Graph_scc2_strict.2.1).elim
    · exact ⟨0, rfl⟩
    · exact (exp1Graph_scc4_isMixed.2.2 hv.1).elim
    · exact ⟨1, toSCC_eq_of_mem 5 exp1Graph_scc1_strict.1 (by decide)⟩
    · exact ⟨1, toSCC_eq_of_mem 6 exp1Graph_scc1_strict.1 (by decide)⟩
    · exact ⟨1, toSCC_eq_of_mem 7 exp1Graph_scc1_strict.1 (by decide)⟩
    · exact (hv.2 exp1Graph_scc8_strict.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 9 exp1Graph_scc8_strict.1
        (by decide)).symm ▸ exp1Graph_scc8_strict.2.1)).elim

/-- `exp1Graph` has augmentation number `3`. -/
theorem exp1Graph_augmentationNumber : exp1Graph.augmentationNumber = 3 := by
  rw [Digraph.augmentationNumber_def, exp1Graph_sourceSCCCount, exp1Graph_targetSCCCount]
  rfl

/-- The three-edge augmenting arc set `{(3, 0), (1, 2), (0, 8)}` (1-based `{(4, 1), (2, 3),
(1, 9)}`) for Illustrative Example 1. -/
def exp1AugSet : Finset (Fin 10 × Fin 10) := {(3, 0), (1, 2), (0, 8)}

/-- The set `exp1AugSet` is a valid MCDAP solution for `exp1Graph`. -/
theorem exp1AugSet_isMCDAPSolution : isMCDAPSolution exp1Graph exp1AugSet := by
  rw [isMCDAPSolution_iff, Digraph.isMinAugmentation_iff_card_eq_augmentationNumber
    exp1Graph_isWeaklyConnected]
  refine ⟨?_, ?_⟩
  · let D' := exp1Graph ⊔ Digraph.ofArcSet (exp1AugSet : Set (Fin 10 × Fin 10))
    have h04 : D'.Adj 0 4 := .inl (by decide)
    have h43 : D'.Adj 4 3 := .inl (by decide)
    have h05 : D'.Adj 0 5 := .inl (by decide)
    have h51 : D'.Adj 5 1 := .inl (by decide)
    have h16 : D'.Adj 1 6 := .inl (by decide)
    have h17 : D'.Adj 1 7 := .inl (by decide)
    have h65 : D'.Adj 6 5 := .inl (by decide)
    have h71 : D'.Adj 7 1 := .inl (by decide)
    have h24 : D'.Adj 2 4 := .inl (by decide)
    have h83 : D'.Adj 8 3 := .inl (by decide)
    have h89 : D'.Adj 8 9 := .inl (by decide)
    have h98 : D'.Adj 9 8 := .inl (by decide)
    have h30 : D'.Adj 3 0 := .inr (by simp [exp1AugSet])
    have h12 : D'.Adj 1 2 := .inr (by simp [exp1AugSet])
    have h08 : D'.Adj 0 8 := .inr (by simp [exp1AugSet])
    have hto0 : ∀ x : Fin 10, ReflTransGen D'.Adj x 0 := fun x ↦ by
      fin_cases x
      · exact .refl
      · exact (((ReflTransGen.single h12).tail h24).tail h43).tail h30
      · exact ((ReflTransGen.single h24).tail h43).tail h30
      · exact .single h30
      · exact (ReflTransGen.single h43).tail h30
      · exact ((((ReflTransGen.single h51).tail h12).tail h24).tail h43).tail h30
      · exact (((((ReflTransGen.single h65).tail h51).tail h12).tail h24).tail h43).tail h30
      · exact ((((ReflTransGen.single h71).tail h12).tail h24).tail h43).tail h30
      · exact (ReflTransGen.single h83).tail h30
      · exact ((ReflTransGen.single h98).tail h83).tail h30
    have hfrom0 : ∀ y : Fin 10, ReflTransGen D'.Adj 0 y := fun y ↦ by
      fin_cases y
      · exact .refl
      · exact (ReflTransGen.single h05).tail h51
      · exact ((ReflTransGen.single h05).tail h51).tail h12
      · exact (ReflTransGen.single h04).tail h43
      · exact .single h04
      · exact .single h05
      · exact ((ReflTransGen.single h05).tail h51).tail h16
      · exact ((ReflTransGen.single h05).tail h51).tail h17
      · exact .single h08
      · exact (ReflTransGen.single h08).tail h89
    exact fun u v ↦ (hto0 u).trans (hfrom0 v)
  · rw [exp1Graph_augmentationNumber]; decide

/-- The ordered list `[(3, 0), (1, 2), (0, 8)]` is sequentially tight for `exp1Graph`: in round 1
`(3, 0)` merges `{0, 3, 4}` into a mixed SCC, in round 2 `(1, 2)` merges `{1, 5, 6, 7}` with `{2}`
into the unique target SCC `{0..7}`, and in round 3 `(0, 8)` connects `0` (originally in a source
SCC) to the remaining source SCC `{8, 9}`. -/
theorem exp1Graph_isSequentialTightList :
    exp1Graph.IsSequentialTightList [(3, 0), (1, 2), (0, 8)] := by
  let G₁ := exp1Graph.insertArc 3 0
  let G₂ := G₁.insertArc 1 2
  let A₁ : List (Fin 10 × Fin 10) := (3, 0) :: exp1ArcList
  let A₂ : List (Fin 10 × Fin 10) := (1, 2) :: A₁
  have hA₁ : ∀ u v : Fin 10, G₁.Adj u v ↔ (u, v) ∈ A₁ := fun u v ↦ by
    rw [Digraph.insertArc_adj, exp1Graph_adj_list]
    simp [A₁, Prod.mk.injEq, or_comm]
  have hA₂ : ∀ u v : Fin 10, G₂.Adj u v ↔ (u, v) ∈ A₂ := fun u v ↦ by
    rw [Digraph.insertArc_adj, hA₁]
    simp [A₂, Prod.mk.injEq, or_comm]
  have hG₁_scc2 : (G₁.toSCC 2).carrier = {x : Fin 10 | x ∈ [(2 : Fin 10)]} ∧
      (G₁.toSCC 2).IsStrictSource := by
    have h2 := isSource_of_closed_adj (strong_singleton (2 : Fin 10))
      (closed_in_of_list hA₁ (by decide)) (v := 2) (by decide)
    exact ⟨h2.1, isStrictSource_of_carrier_adj h2.1 h2.2 (by decide)
      ((hA₁ 2 4).mpr (by decide)) (by decide)⟩
  have hG₁_scc8 : (G₁.toSCC 8).carrier = {x : Fin 10 | x ∈ [(8 : Fin 10), 9]} ∧
      (G₁.toSCC 8).IsStrictSource := by
    have h8 := isSource_of_closed_adj
      (strong_pair ((hA₁ 8 9).mpr (by decide)) ((hA₁ 9 8).mpr (by decide)))
      (closed_in_of_list hA₁ (by decide)) (v := 8) (by decide)
    exact ⟨h8.1, isStrictSource_of_carrier_adj h8.1 h8.2 (by decide)
      ((hA₁ 8 1).mpr (by decide)) (by decide)⟩
  have hG₁_scc1 : (G₁.toSCC 1).carrier = {x : Fin 10 | x ∈ [(1 : Fin 10), 5, 6, 7]} ∧
      (G₁.toSCC 1).IsStrictSink := by
    have h16 : G₁.Adj 1 6 := (hA₁ 1 6).mpr (by decide)
    have h65 : G₁.Adj 6 5 := (hA₁ 6 5).mpr (by decide)
    have h51 : G₁.Adj 5 1 := (hA₁ 5 1).mpr (by decide)
    have h17 : G₁.Adj 1 7 := (hA₁ 1 7).mpr (by decide)
    have h71 : G₁.Adj 7 1 := (hA₁ 7 1).mpr (by decide)
    have hto1 : ∀ u ∈ {x : Fin 10 | x ∈ [(1 : Fin 10), 5, 6, 7]},
        ReflTransGen G₁.Adj u 1 := fun u hu ↦ by
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl
      exacts [.refl, .single h51, (ReflTransGen.single h65).tail h51, .single h71]
    have hfrom1 : ∀ w ∈ {x : Fin 10 | x ∈ [(1 : Fin 10), 5, 6, 7]},
        ReflTransGen G₁.Adj 1 w := fun w hw ↦ by
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl
      exacts [.refl, (ReflTransGen.single h16).tail h65, .single h16, .single h17]
    have h1 := Digraph.isSink_of_closed_adj (fun u hu w hw ↦ (hto1 u hu).trans (hfrom1 w hw))
      (closed_out_of_list hA₁ (by decide)) (v := 1) (by decide)
    exact ⟨h1.1, isStrictSink_of_carrier_adj h1.1 h1.2 (by decide)
      ((hA₁ 0 5).mpr (by decide)) (by decide)⟩
  have hG₁_beta : G₁.targetSCCCount = 1 := by
    rw [Digraph.targetSCCCount_def]
    refine card_scc_subtype_eq ![1] (fun i j _ ↦ Subsingleton.elim i j)
      (fun i ↦ by fin_cases i; exact hG₁_scc1.2) ?_
    intro v hv
    have h05 : G₁.Adj 0 5 := (hA₁ 0 5).mpr (by decide)
    have h51 : G₁.Adj 5 1 := (hA₁ 5 1).mpr (by decide)
    have h30 : G₁.Adj 3 0 := (hA₁ 3 0).mpr (by decide)
    have h43 : G₁.Adj 4 3 := (hA₁ 4 3).mpr (by decide)
    have h0_1 : ReflTransGen G₁.Adj 0 1 := (ReflTransGen.single h05).tail h51
    fin_cases v
    · exact (not_isSink_of_sink_carrier hG₁_scc1.1 h0_1 (by decide) hv.1).elim
    · exact ⟨0, rfl⟩
    · exact (hv.2 hG₁_scc2.2.1).elim
    · exact (not_isSink_of_sink_carrier hG₁_scc1.1
        (ReflTransGen.head h30 h0_1) (by decide) hv.1).elim
    · exact (not_isSink_of_sink_carrier hG₁_scc1.1
        (ReflTransGen.head h43 (ReflTransGen.head h30 h0_1)) (by decide) hv.1).elim
    · exact ⟨0, toSCC_eq_of_mem 5 hG₁_scc1.1 (by decide)⟩
    · exact ⟨0, toSCC_eq_of_mem 6 hG₁_scc1.1 (by decide)⟩
    · exact ⟨0, toSCC_eq_of_mem 7 hG₁_scc1.1 (by decide)⟩
    · exact (hv.2 hG₁_scc8.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 9 hG₁_scc8.1
        (by decide)).symm ▸ hG₁_scc8.2.1)).elim
  have ht1 : exp1Graph.IsTightArc 3 0 := by
    refine ⟨by decide, exp1Graph_scc0_strict.2, exp1Graph_scc3_strict.2, ?_, ?_⟩
    · refine .inr ⟨8, exp1Graph_scc8_strict.2, ?_, .single (by decide : exp1Graph.Adj 8 3)⟩
      exact (toSCC_ne_of_mem 8 exp1Graph_scc0_strict.1 (by decide)).symm
    · refine .inr ⟨1, exp1Graph_scc1_strict.2, ?_, ?_⟩
      · exact (toSCC_ne_of_mem 1 exp1Graph_scc3_strict.1 (by decide)).symm
      · exact (ReflTransGen.single (by decide : exp1Graph.Adj 0 5)).tail
          (by decide : exp1Graph.Adj 5 1)
  have ht2 : G₁.IsTightArc 1 2 := by
    refine ⟨fun h ↦ by simp [hA₁, A₁, exp1ArcList] at h, hG₁_scc2.2, hG₁_scc1.2,
      ?_, .inl hG₁_beta⟩
    refine .inr ⟨8, hG₁_scc8.2, ?_, .single ((hA₁ 8 1).mpr (by decide))⟩
    exact (toSCC_ne_of_mem 8 hG₁_scc2.1 (by decide)).symm
  have hG₂_scc8 : (G₂.toSCC 8).carrier = {x : Fin 10 | x ∈ [(8 : Fin 10), 9]} ∧
      (G₂.toSCC 8).IsStrictSource := by
    have h8 := isSource_of_closed_adj
      (strong_pair ((hA₂ 8 9).mpr (by decide)) ((hA₂ 9 8).mpr (by decide)))
      (closed_in_of_list hA₂ (by decide)) (v := 8) (by decide)
    exact ⟨h8.1, isStrictSource_of_carrier_adj h8.1 h8.2 (by decide)
      ((hA₂ 8 1).mpr (by decide)) (by decide)⟩
  have hG₂_scc0 : (G₂.toSCC 0).carrier =
      {x : Fin 10 | x ∈ [(0 : Fin 10), 1, 2, 3, 4, 5, 6, 7]} ∧ (G₂.toSCC 0).IsStrictSink := by
    have h04 : G₂.Adj 0 4 := (hA₂ 0 4).mpr (by decide)
    have h43 : G₂.Adj 4 3 := (hA₂ 4 3).mpr (by decide)
    have h30 : G₂.Adj 3 0 := (hA₂ 3 0).mpr (by decide)
    have h24 : G₂.Adj 2 4 := (hA₂ 2 4).mpr (by decide)
    have h12 : G₂.Adj 1 2 := (hA₂ 1 2).mpr (by decide)
    have h51 : G₂.Adj 5 1 := (hA₂ 5 1).mpr (by decide)
    have h65 : G₂.Adj 6 5 := (hA₂ 6 5).mpr (by decide)
    have h71 : G₂.Adj 7 1 := (hA₂ 7 1).mpr (by decide)
    have h05 : G₂.Adj 0 5 := (hA₂ 0 5).mpr (by decide)
    have h16 : G₂.Adj 1 6 := (hA₂ 1 6).mpr (by decide)
    have h17 : G₂.Adj 1 7 := (hA₂ 1 7).mpr (by decide)
    have hto0 : ∀ u ∈ {x : Fin 10 | x ∈ [(0 : Fin 10), 1, 2, 3, 4, 5, 6, 7]},
        ReflTransGen G₂.Adj u 0 := fun u hu ↦ by
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact (((ReflTransGen.single h12).tail h24).tail h43).tail h30
      · exact ((ReflTransGen.single h24).tail h43).tail h30
      · exact .single h30
      · exact (ReflTransGen.single h43).tail h30
      · exact ((((ReflTransGen.single h51).tail h12).tail h24).tail h43).tail h30
      · exact (((((ReflTransGen.single h65).tail h51).tail h12).tail h24).tail h43).tail h30
      · exact ((((ReflTransGen.single h71).tail h12).tail h24).tail h43).tail h30
    have hfrom0 : ∀ w ∈ {x : Fin 10 | x ∈ [(0 : Fin 10), 1, 2, 3, 4, 5, 6, 7]},
        ReflTransGen G₂.Adj 0 w := fun w hw ↦ by
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
        or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .refl
      · exact (ReflTransGen.single h05).tail h51
      · exact ((ReflTransGen.single h05).tail h51).tail h12
      · exact (ReflTransGen.single h04).tail h43
      · exact .single h04
      · exact .single h05
      · exact ((ReflTransGen.single h05).tail h51).tail h16
      · exact ((ReflTransGen.single h05).tail h51).tail h17
    have h0 := Digraph.isSink_of_closed_adj (fun u hu w hw ↦ (hto0 u hu).trans (hfrom0 w hw))
      (closed_out_of_list hA₂ (by decide)) (v := 0) (by decide)
    exact ⟨h0.1, isStrictSink_of_carrier_adj h0.1 h0.2 (by decide)
      ((hA₂ 8 1).mpr (by decide)) (by decide)⟩
  have hG₂_alpha : G₂.sourceSCCCount = 1 := by
    rw [Digraph.sourceSCCCount_def]
    refine card_scc_subtype_eq ![8] (fun i j _ ↦ Subsingleton.elim i j)
      (fun i ↦ by fin_cases i; exact hG₂_scc8.2) ?_
    intro v hv
    fin_cases v
    · exact (hv.2 hG₂_scc0.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 1 hG₂_scc0.1 (by decide)).symm ▸ hG₂_scc0.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 2 hG₂_scc0.1 (by decide)).symm ▸ hG₂_scc0.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 3 hG₂_scc0.1 (by decide)).symm ▸ hG₂_scc0.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 4 hG₂_scc0.1 (by decide)).symm ▸ hG₂_scc0.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 5 hG₂_scc0.1 (by decide)).symm ▸ hG₂_scc0.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 6 hG₂_scc0.1 (by decide)).symm ▸ hG₂_scc0.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 7 hG₂_scc0.1 (by decide)).symm ▸ hG₂_scc0.2.1)).elim
    · exact ⟨0, rfl⟩
    · exact ⟨0, toSCC_eq_of_mem 9 hG₂_scc8.1 (by decide)⟩
  have hG₂_beta : G₂.targetSCCCount = 1 := by
    rw [Digraph.targetSCCCount_def]
    refine card_scc_subtype_eq ![0] (fun i j _ ↦ Subsingleton.elim i j)
      (fun i ↦ by fin_cases i; exact hG₂_scc0.2) ?_
    intro v hv
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨0, toSCC_eq_of_mem 1 hG₂_scc0.1 (by decide)⟩
    · exact ⟨0, toSCC_eq_of_mem 2 hG₂_scc0.1 (by decide)⟩
    · exact ⟨0, toSCC_eq_of_mem 3 hG₂_scc0.1 (by decide)⟩
    · exact ⟨0, toSCC_eq_of_mem 4 hG₂_scc0.1 (by decide)⟩
    · exact ⟨0, toSCC_eq_of_mem 5 hG₂_scc0.1 (by decide)⟩
    · exact ⟨0, toSCC_eq_of_mem 6 hG₂_scc0.1 (by decide)⟩
    · exact ⟨0, toSCC_eq_of_mem 7 hG₂_scc0.1 (by decide)⟩
    · exact (hv.2 hG₂_scc8.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 9 hG₂_scc8.1 (by decide)).symm ▸ hG₂_scc8.2.1)).elim
  have ht3 : G₂.IsTightArc 0 8 :=
    ⟨fun h ↦ by simp [hA₂, A₂, A₁, exp1ArcList] at h, hG₂_scc8.2, hG₂_scc0.2,
      .inl hG₂_alpha, .inl hG₂_beta⟩
  rw [Digraph.isSequentialTightList_cons]
  refine ⟨ht1, ?_⟩
  rw [Digraph.isSequentialTightList_cons]
  refine ⟨ht2, ?_⟩
  rw [Digraph.isSequentialTightList_cons]
  exact ⟨ht3, trivial⟩

end IllustrativeExample1

section IllustrativeExample2

/-- Ordered list of the 22 black directed arcs of Illustrative Example 2 (`Fin 14`). -/
def exp2ArcList : List (Fin 14 × Fin 14) :=
  [(0, 1), (1, 0), (2, 3), (3, 2), (4, 5), (4, 6), (4, 7), (5, 4), (5, 7), (6, 5), (7, 5),
    (7, 6), (8, 9), (9, 10), (10, 8), (11, 13), (12, 11), (13, 12), (0, 10), (3, 9), (3, 12),
    (7, 12)]

/-- The 22 black directed arcs of Illustrative Example 2 (`Fin 14`, where `i` represents agent
`i + 1`). -/
def exp2Arcs : Finset (Fin 14 × Fin 14) :=
  exp2ArcList.toFinset

/-- The 14-vertex digraph of Illustrative Example 2, indexed 0-based on `Fin 14`. -/
def exp2Graph : Digraph (Fin 14) where
  Adj u v := (u, v) ∈ exp2ArcList

private lemma exp2Graph_adj_list (u v : Fin 14) :
    exp2Graph.Adj u v ↔ (u, v) ∈ exp2ArcList := .rfl

/-- Adjacency characterization for `exp2Graph`. -/
@[simp, grind =] theorem exp2Graph_adj (u v : Fin 14) :
    exp2Graph.Adj u v ↔ (u, v) ∈ exp2Arcs :=
  List.mem_toFinset.symm

/-- Arc-set equality for `exp2Graph`. -/
theorem exp2Graph_eq_ofArcSet :
    exp2Graph = Digraph.ofArcSet (exp2Arcs : Set (Fin 14 × Fin 14)) := by
  ext u v; simp [Digraph.ofArcSet_adj]

/-- Decidable adjacency instance for `exp2Graph`. -/
instance instDecidableRelExp2GraphAdj : DecidableRel exp2Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u, v) ∈ exp2ArcList))

/-- The digraph `exp2Graph` is weakly connected. -/
theorem exp2Graph_isWeaklyConnected : exp2Graph.IsWeaklyConnected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ x : Fin 14, exp2Graph.toSimpleGraphInclusive.Reachable x 0 := by
    have h01 := incl_reach_of_adj (D := exp2Graph) (u := 0) (v := 1) (by decide) (by decide)
    have h010 := incl_reach_of_adj (D := exp2Graph) (u := 0) (v := 10) (by decide) (by decide)
    have h910 := incl_reach_of_adj (D := exp2Graph) (u := 9) (v := 10) (by decide) (by decide)
    have h108 := incl_reach_of_adj (D := exp2Graph) (u := 10) (v := 8) (by decide) (by decide)
    have h39 := incl_reach_of_adj (D := exp2Graph) (u := 3) (v := 9) (by decide) (by decide)
    have h23 := incl_reach_of_adj (D := exp2Graph) (u := 2) (v := 3) (by decide) (by decide)
    have h312 := incl_reach_of_adj (D := exp2Graph) (u := 3) (v := 12) (by decide) (by decide)
    have h1211 := incl_reach_of_adj (D := exp2Graph) (u := 12) (v := 11) (by decide) (by decide)
    have h1312 := incl_reach_of_adj (D := exp2Graph) (u := 13) (v := 12) (by decide) (by decide)
    have h712 := incl_reach_of_adj (D := exp2Graph) (u := 7) (v := 12) (by decide) (by decide)
    have h47 := incl_reach_of_adj (D := exp2Graph) (u := 4) (v := 7) (by decide) (by decide)
    have h57 := incl_reach_of_adj (D := exp2Graph) (u := 5) (v := 7) (by decide) (by decide)
    have h76 := incl_reach_of_adj (D := exp2Graph) (u := 7) (v := 6) (by decide) (by decide)
    have h9_0 : exp2Graph.toSimpleGraphInclusive.Reachable 9 0 := h910.trans h010.symm
    have h3_0 : exp2Graph.toSimpleGraphInclusive.Reachable 3 0 := h39.trans h9_0
    have h12_0 : exp2Graph.toSimpleGraphInclusive.Reachable 12 0 := h312.symm.trans h3_0
    have h7_0 : exp2Graph.toSimpleGraphInclusive.Reachable 7 0 := h712.trans h12_0
    intro x
    fin_cases x
    · exact .rfl
    · exact h01.symm
    · exact h23.trans h3_0
    · exact h3_0
    · exact h47.trans h7_0
    · exact h57.trans h7_0
    · exact h76.symm.trans h7_0
    · exact h7_0
    · exact h108.symm.trans h010.symm
    · exact h9_0
    · exact h010.symm
    · exact h1211.symm.trans h12_0
    · exact h12_0
    · exact h1312.trans h12_0
  exact (h0 u).trans (h0 v).symm

/-- Non-degenerate instantiation of `DistributedNetwork` on Illustrative Example 2 (`Fin 14`). -/
def exp2Network : DistributedNetwork (Fin 14) where
  graph := exp2Graph
  weaklyConnected := exp2Graph_isWeaklyConnected

private lemma exp2Graph_scc0_strict :
    (exp2Graph.toSCC 0).carrier = {x : Fin 14 | x ∈ [(0 : Fin 14), 1]} ∧
      (exp2Graph.toSCC 0).IsStrictSource := by
  have h0 := isSource_of_closed_adj
    (strong_pair (by decide : exp2Graph.Adj 0 1) (by decide : exp2Graph.Adj 1 0))
    (closed_in_of_list exp2Graph_adj_list (by decide)) (v := 0) (by decide)
  exact ⟨h0.1, isStrictSource_of_carrier_adj h0.1 h0.2 (by decide)
    (by decide : exp2Graph.Adj 0 10) (by decide)⟩

private lemma exp2Graph_scc2_strict :
    (exp2Graph.toSCC 2).carrier = {x : Fin 14 | x ∈ [(2 : Fin 14), 3]} ∧
      (exp2Graph.toSCC 2).IsStrictSource := by
  have h2 := isSource_of_closed_adj
    (strong_pair (by decide : exp2Graph.Adj 2 3) (by decide : exp2Graph.Adj 3 2))
    (closed_in_of_list exp2Graph_adj_list (by decide)) (v := 2) (by decide)
  exact ⟨h2.1, isStrictSource_of_carrier_adj h2.1 h2.2 (by decide)
    (by decide : exp2Graph.Adj 3 9) (by decide)⟩

private lemma exp2Graph_scc4_strict :
    (exp2Graph.toSCC 4).carrier = {x : Fin 14 | x ∈ [(4 : Fin 14), 5, 6, 7]} ∧
      (exp2Graph.toSCC 4).IsStrictSource := by
  have h45 : exp2Graph.Adj 4 5 := by decide
  have h46 : exp2Graph.Adj 4 6 := by decide
  have h47 : exp2Graph.Adj 4 7 := by decide
  have h54 : exp2Graph.Adj 5 4 := by decide
  have h65 : exp2Graph.Adj 6 5 := by decide
  have h75 : exp2Graph.Adj 7 5 := by decide
  have hto4 : ∀ u ∈ {x : Fin 14 | x ∈ [(4 : Fin 14), 5, 6, 7]},
      ReflTransGen exp2Graph.Adj u 4 := fun u hu ↦ by
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [.refl, .single h54, (ReflTransGen.single h65).tail h54,
      (ReflTransGen.single h75).tail h54]
  have hfrom4 : ∀ w ∈ {x : Fin 14 | x ∈ [(4 : Fin 14), 5, 6, 7]},
      ReflTransGen exp2Graph.Adj 4 w := fun w hw ↦ by
    simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [.refl, .single h45, .single h46, .single h47]
  have h4 := isSource_of_closed_adj (fun u hu w hw ↦ (hto4 u hu).trans (hfrom4 w hw))
    (closed_in_of_list exp2Graph_adj_list (by decide)) (v := 4) (by decide)
  exact ⟨h4.1, isStrictSource_of_carrier_adj h4.1 h4.2 (by decide)
    (by decide : exp2Graph.Adj 7 12) (by decide)⟩

private lemma exp2Graph_scc8_strict :
    (exp2Graph.toSCC 8).carrier = {x : Fin 14 | x ∈ [(8 : Fin 14), 9, 10]} ∧
      (exp2Graph.toSCC 8).IsStrictSink := by
  have h8 := Digraph.isSink_of_closed_adj
    (strong_cycle3 (by decide : exp2Graph.Adj 8 9) (by decide : exp2Graph.Adj 9 10)
      (by decide : exp2Graph.Adj 10 8))
    (closed_out_of_list exp2Graph_adj_list (by decide)) (v := 8) (by decide)
  exact ⟨h8.1, isStrictSink_of_carrier_adj h8.1 h8.2 (by decide)
    (by decide : exp2Graph.Adj 0 10) (by decide)⟩

private lemma exp2Graph_scc11_strict :
    (exp2Graph.toSCC 11).carrier = {x : Fin 14 | x ∈ [(11 : Fin 14), 13, 12]} ∧
      (exp2Graph.toSCC 11).IsStrictSink := by
  have h11 := Digraph.isSink_of_closed_adj
    (strong_cycle3 (by decide : exp2Graph.Adj 11 13) (by decide : exp2Graph.Adj 13 12)
      (by decide : exp2Graph.Adj 12 11))
    (closed_out_of_list exp2Graph_adj_list (by decide)) (v := 11) (by decide)
  exact ⟨h11.1, isStrictSink_of_carrier_adj h11.1 h11.2 (by decide)
    (by decide : exp2Graph.Adj 3 12) (by decide)⟩

/-- `exp2Graph` has `3` strict source SCCs (`{0, 1}`, `{2, 3}`, and `{4, 5, 6, 7}`). -/
theorem exp2Graph_sourceSCCCount : exp2Graph.sourceSCCCount = 3 := by
  rw [Digraph.sourceSCCCount_def]
  refine card_scc_subtype_eq ![0, 2, 4] ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (toSCC_ne_of_mem 2 exp2Graph_scc0_strict.1 (by decide) h).elim
    · exact (toSCC_ne_of_mem 4 exp2Graph_scc0_strict.1 (by decide) h).elim
    · exact (toSCC_ne_of_mem 2 exp2Graph_scc0_strict.1 (by decide) h.symm).elim
    · rfl
    · exact (toSCC_ne_of_mem 4 exp2Graph_scc2_strict.1 (by decide) h).elim
    · exact (toSCC_ne_of_mem 4 exp2Graph_scc0_strict.1 (by decide) h.symm).elim
    · exact (toSCC_ne_of_mem 4 exp2Graph_scc2_strict.1 (by decide) h.symm).elim
    · rfl
  · intro i; fin_cases i
    exacts [exp2Graph_scc0_strict.2, exp2Graph_scc2_strict.2, exp2Graph_scc4_strict.2]
  · intro v hv
    fin_cases v
    · exact ⟨0, rfl⟩
    · exact ⟨0, toSCC_eq_of_mem 1 exp2Graph_scc0_strict.1 (by decide)⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, toSCC_eq_of_mem 3 exp2Graph_scc2_strict.1 (by decide)⟩
    · exact ⟨2, rfl⟩
    · exact ⟨2, toSCC_eq_of_mem 5 exp2Graph_scc4_strict.1 (by decide)⟩
    · exact ⟨2, toSCC_eq_of_mem 6 exp2Graph_scc4_strict.1 (by decide)⟩
    · exact ⟨2, toSCC_eq_of_mem 7 exp2Graph_scc4_strict.1 (by decide)⟩
    · exact (hv.2 exp2Graph_scc8_strict.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 9 exp2Graph_scc8_strict.1
        (by decide)).symm ▸ exp2Graph_scc8_strict.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 10 exp2Graph_scc8_strict.1
        (by decide)).symm ▸ exp2Graph_scc8_strict.2.1)).elim
    · exact (hv.2 exp2Graph_scc11_strict.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 12 exp2Graph_scc11_strict.1
        (by decide)).symm ▸ exp2Graph_scc11_strict.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 13 exp2Graph_scc11_strict.1
        (by decide)).symm ▸ exp2Graph_scc11_strict.2.1)).elim

/-- `exp2Graph` has `2` strict sink SCCs (`{8, 9, 10}` and `{11, 12, 13}`). -/
theorem exp2Graph_targetSCCCount : exp2Graph.targetSCCCount = 2 := by
  rw [Digraph.targetSCCCount_def]
  refine card_scc_subtype_eq ![8, 11] ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (toSCC_ne_of_mem 11 exp2Graph_scc8_strict.1 (by decide) h).elim
    · exact (toSCC_ne_of_mem 11 exp2Graph_scc8_strict.1 (by decide) h.symm).elim
    · rfl
  · intro i; fin_cases i
    exacts [exp2Graph_scc8_strict.2, exp2Graph_scc11_strict.2]
  · intro v hv
    fin_cases v
    · exact (hv.2 exp2Graph_scc0_strict.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 1 exp2Graph_scc0_strict.1
        (by decide)).symm ▸ exp2Graph_scc0_strict.2.1)).elim
    · exact (hv.2 exp2Graph_scc2_strict.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 3 exp2Graph_scc2_strict.1
        (by decide)).symm ▸ exp2Graph_scc2_strict.2.1)).elim
    · exact (hv.2 exp2Graph_scc4_strict.2.1).elim
    · exact (hv.2 ((toSCC_eq_of_mem 5 exp2Graph_scc4_strict.1
        (by decide)).symm ▸ exp2Graph_scc4_strict.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 6 exp2Graph_scc4_strict.1
        (by decide)).symm ▸ exp2Graph_scc4_strict.2.1)).elim
    · exact (hv.2 ((toSCC_eq_of_mem 7 exp2Graph_scc4_strict.1
        (by decide)).symm ▸ exp2Graph_scc4_strict.2.1)).elim
    · exact ⟨0, rfl⟩
    · exact ⟨0, toSCC_eq_of_mem 9 exp2Graph_scc8_strict.1 (by decide)⟩
    · exact ⟨0, toSCC_eq_of_mem 10 exp2Graph_scc8_strict.1 (by decide)⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, toSCC_eq_of_mem 12 exp2Graph_scc11_strict.1 (by decide)⟩
    · exact ⟨1, toSCC_eq_of_mem 13 exp2Graph_scc11_strict.1 (by decide)⟩

/-- `exp2Graph` has augmentation number `3`. -/
theorem exp2Graph_augmentationNumber : exp2Graph.augmentationNumber = 3 := by
  rw [Digraph.augmentationNumber_def, exp2Graph_sourceSCCCount, exp2Graph_targetSCCCount]
  rfl

/-- The three-edge augmenting arc set `{(11, 4), (8, 2), (4, 0)}` (1-based `{(12, 5), (9, 3),
(5, 1)}`) for Illustrative Example 2. -/
def exp2TikzAugSet : Finset (Fin 14 × Fin 14) := {(11, 4), (8, 2), (4, 0)}

/-- The set `exp2TikzAugSet` is a valid MCDAP solution for `exp2Graph`. -/
theorem exp2TikzAugSet_isMCDAPSolution : isMCDAPSolution exp2Graph exp2TikzAugSet := by
  rw [isMCDAPSolution_iff, Digraph.isMinAugmentation_iff_card_eq_augmentationNumber
    exp2Graph_isWeaklyConnected]
  refine ⟨?_, ?_⟩
  · let D' := exp2Graph ⊔ Digraph.ofArcSet (exp2TikzAugSet : Set (Fin 14 × Fin 14))
    have h01 : D'.Adj 0 1 := .inl (by decide)
    have h10 : D'.Adj 1 0 := .inl (by decide)
    have h23 : D'.Adj 2 3 := .inl (by decide)
    have h45 : D'.Adj 4 5 := .inl (by decide)
    have h46 : D'.Adj 4 6 := .inl (by decide)
    have h47 : D'.Adj 4 7 := .inl (by decide)
    have h54 : D'.Adj 5 4 := .inl (by decide)
    have h65 : D'.Adj 6 5 := .inl (by decide)
    have h75 : D'.Adj 7 5 := .inl (by decide)
    have h89 : D'.Adj 8 9 := .inl (by decide)
    have h910 : D'.Adj 9 10 := .inl (by decide)
    have h108 : D'.Adj 10 8 := .inl (by decide)
    have h1113 : D'.Adj 11 13 := .inl (by decide)
    have h1211 : D'.Adj 12 11 := .inl (by decide)
    have h1312 : D'.Adj 13 12 := .inl (by decide)
    have h010 : D'.Adj 0 10 := .inl (by decide)
    have h312 : D'.Adj 3 12 := .inl (by decide)
    have h114 : D'.Adj 11 4 := .inr (by simp [exp2TikzAugSet])
    have h82 : D'.Adj 8 2 := .inr (by simp [exp2TikzAugSet])
    have h40 : D'.Adj 4 0 := .inr (by simp [exp2TikzAugSet])
    have h0_8 : ReflTransGen D'.Adj 0 8 := (ReflTransGen.single h010).tail h108
    have h0_2 : ReflTransGen D'.Adj 0 2 := h0_8.tail h82
    have h0_11 : ReflTransGen D'.Adj 0 11 := ((h0_2.tail h23).tail h312).tail h1211
    have h0_4 : ReflTransGen D'.Adj 0 4 := h0_11.tail h114
    have h11_0 : ReflTransGen D'.Adj 11 0 := (ReflTransGen.single h114).tail h40
    have h3_0 : ReflTransGen D'.Adj 3 0 := ((ReflTransGen.single h312).tail h1211).trans h11_0
    have h8_0 : ReflTransGen D'.Adj 8 0 := ((ReflTransGen.single h82).tail h23).trans h3_0
    have hto0 : ∀ x : Fin 14, ReflTransGen D'.Adj x 0 := fun x ↦ by
      fin_cases x
      · exact .refl
      · exact .single h10
      · exact (ReflTransGen.single h23).trans h3_0
      · exact h3_0
      · exact .single h40
      · exact (ReflTransGen.single h54).tail h40
      · exact ((ReflTransGen.single h65).tail h54).tail h40
      · exact ((ReflTransGen.single h75).tail h54).tail h40
      · exact h8_0
      · exact ((ReflTransGen.single h910).tail h108).trans h8_0
      · exact (ReflTransGen.single h108).trans h8_0
      · exact h11_0
      · exact (ReflTransGen.single h1211).trans h11_0
      · exact ((ReflTransGen.single h1312).tail h1211).trans h11_0
    have hfrom0 : ∀ y : Fin 14, ReflTransGen D'.Adj 0 y := fun y ↦ by
      fin_cases y
      · exact .refl
      · exact .single h01
      · exact h0_2
      · exact h0_2.tail h23
      · exact h0_4
      · exact h0_4.tail h45
      · exact h0_4.tail h46
      · exact h0_4.tail h47
      · exact h0_8
      · exact h0_8.tail h89
      · exact .single h010
      · exact h0_11
      · exact (h0_2.tail h23).tail h312
      · exact h0_11.tail h1113
    exact fun u v ↦ (hto0 u).trans (hfrom0 v)
  · rw [exp2Graph_augmentationNumber]; decide

/-- The three-edge set `{(8, 0), (11, 4), (4, 0)}` (1-based `{(9, 1), (12, 5), (5, 1)}`) from the
figure caption variant of Illustrative Example 2. -/
def exp2CaptionAugSet : Finset (Fin 14 × Fin 14) := {(8, 0), (11, 4), (4, 0)}

/-- The caption arc set `exp2CaptionAugSet` fails to augment `exp2Graph` into a strongly
connected digraph because no arc enters the strict source SCC `{2, 3}` (1-based `{3, 4}`). -/
theorem exp2CaptionAugSet_not_isAugmentingArcSet :
    ¬ exp2Graph.IsAugmentingArcSet (exp2CaptionAugSet : Set (Fin 14 × Fin 14)) := by
  intro haug
  let D' := exp2Graph ⊔ Digraph.ofArcSet (exp2CaptionAugSet : Set (Fin 14 × Fin 14))
  let S : List (Fin 14) := [2, 3]
  let capList : List (Fin 14 × Fin 14) := [(8, 0), (11, 4), (4, 0)]
  have hclosed_arc : ∀ u v : Fin 14, exp2Graph.Adj u v → v ∈ S → u ∈ S :=
    fun u v huv hv ↦ closed_in_of_list exp2Graph_adj_list (by decide) v hv u huv
  have hclosed_cap : ∀ u v : Fin 14, (u, v) ∈ capList → v ∈ S → u ∈ S := by
    have hall : capList.all (fun e ↦ !(decide (e.2 ∈ S)) || decide (e.1 ∈ S)) = true := by
      decide
    intro u v huv hv
    have hmem := (List.all_eq_true.mp hall) (u, v) huv
    simpa [hv] using hmem
  have hclosed : ∀ u v : Fin 14, D'.Adj u v → v ∈ S → u ∈ S := by
    intro u v huv hv
    rcases huv with h1 | h2
    · exact hclosed_arc u v h1 hv
    · apply hclosed_cap u v _ hv
      simpa [exp2CaptionAugSet, capList, Prod.mk.injEq] using h2
  have hreach : ∀ u v : Fin 14, ReflTransGen D'.Adj u v → v ∈ S → u ∈ S := by
    intro u v huv hv
    induction huv using ReflTransGen.head_induction_on with
    | refl => exact hv
    | head hxy _ ih => exact hclosed _ _ hxy ih
  have h0S : (0 : Fin 14) ∈ S := hreach 0 2 (haug 0 2) (by decide)
  exact absurd h0S (by decide)

/-- Consequently, `exp2CaptionAugSet` is not an MCDAP solution for `exp2Graph`. -/
theorem exp2CaptionAugSet_not_isMCDAPSolution :
    ¬ isMCDAPSolution exp2Graph exp2CaptionAugSet :=
  fun h ↦ exp2CaptionAugSet_not_isAugmentingArcSet h.1

end IllustrativeExample2

end Papers.arxiv_2411_06880
