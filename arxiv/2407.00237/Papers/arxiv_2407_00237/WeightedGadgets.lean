module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.StraightLineSubdiv

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Planar Weighted Mimicking Templates, Subdivision, and Exact DFS Evaluation

This module establishes the planar gadget template and weighted-digraph subdivision infrastructure
used in `Lemma lem:par_mim_net` (`main.tex:899-907`):

* Nine explicit straight-line planar templates (`TemplateId`) certified on `addCliqueAndApexFin` via
  `intStraightDrawingValid`.
* Weighted digraphs on `Fin n` with `ZMod 2` arc weights, their parity-preserving subdivision
  `subdivideWeighted` (subdividing each weight-`0` arc into a length-`2` path), and preservation
  of `TerminalsOnCommonFaceStraight`.
* Exact equivalence between `parityConfigOf (subdivideWeighted arcs)` and a kernel-executable
  bitmask DFS evaluator `dfsWeighted`.

## Main definitions

* `Papers.arxiv_2407_00237.TemplateId`: the 9 straight-line planar gadget templates.
* `Papers.arxiv_2407_00237.subdivideWeighted`: unweighted digraph obtained by subdividing every
  weight-`0` arc of a `ZMod 2`-weighted arc list.
* `Papers.arxiv_2407_00237.WeightedChain`: inductive weighted directed walk relation.
* `Papers.arxiv_2407_00237.dfsWeighted`, `Papers.arxiv_2407_00237.evalWeightedDir`,
  `Papers.arxiv_2407_00237.evalWeightedViaRaw`: executable simple-path parity DFS on `Fin n`.

## Main results

* `Papers.arxiv_2407_00237.templateId_terminalsOnCommonFaceStraight`: all 9 templates have
  certified straight-line drawings with terminals `{0, 1, 2}` on a common face.
* `Papers.arxiv_2407_00237.terminalsOnCommonFaceStraight_subdivideWeighted`: subdividing any
  weighted digraph fitting in a template preserves `TerminalsOnCommonFaceStraight`.
* `Papers.arxiv_2407_00237.mem_parityConfigOf_subdivideWeighted_dir_iff` and
  `Papers.arxiv_2407_00237.mem_parityConfigOf_subdivideWeighted_via_iff`: exact equivalence with
  `dfsWeighted`.
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

/-! ### 1. The 9 Straight-Line Planar Gadget Templates -/

section PlanarTemplates

/-- The 9 straight-line planar base templates (each on `3 ≤ n ≤ 8` vertices with terminals
`{0, 1, 2}` on the outer face) supporting all 43 canonical mimicking gadgets. -/
inductive TemplateId where
  | t3
  | t4
  | t5_0
  | t5_1
  | t5_2
  | t6a
  | t7b
  | t7c
  | t8sym
  deriving DecidableEq, Repr

/-- Number of base vertices in each planar template. -/
@[expose] def TemplateId.n : TemplateId → ℕ
  | .t3 => 3
  | .t4 => 4
  | .t5_0 => 5
  | .t5_1 => 5
  | .t5_2 => 5
  | .t6a => 6
  | .t7b => 7
  | .t7c => 7
  | .t8sym => 8

/-- Every template has at least `3` vertices (terminals `0, 1, 2`). -/
theorem TemplateId.three_le (T : TemplateId) : 3 ≤ T.n := by
  cases T <;> decide

/-- Canonical terminal `i : Fin 3` inside `Fin T.n`. -/
@[expose] def termFin (T : TemplateId) (i : Fin 3) : Fin T.n :=
  ⟨i.val, lt_of_lt_of_le i.isLt T.three_le⟩

theorem termFin_val (T : TemplateId) (i : Fin 3) : (termFin T i).val = i.val := rfl

/-- Undirected edge list of each planar template. -/
@[expose] def TemplateId.edgePairs : TemplateId → List (ℕ × ℕ)
  | .t3 => [(0, 1), (1, 2), (2, 0)]
  | .t4 => [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]
  | .t5_0 => [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3), (3, 4), (1, 4), (2, 4)]
  | .t5_1 => [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3), (3, 4), (0, 4), (2, 4)]
  | .t5_2 => [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3), (3, 4), (0, 4), (1, 4)]
  | .t6a =>
      [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
       (0, 3), (0, 5), (1, 3), (1, 4), (2, 4), (2, 5)]
  | .t7b =>
      [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
       (0, 3), (0, 5), (1, 3), (1, 4), (2, 4), (2, 5), (3, 6), (4, 6), (5, 6)]
  | .t7c =>
      [(0, 1), (1, 2), (2, 0), (0, 4), (0, 6), (1, 3), (1, 5), (1, 6),
       (2, 4), (2, 5), (3, 5), (3, 6), (4, 5), (4, 6)]
  | .t8sym =>
      [(0, 3), (1, 4), (0, 5), (1, 6), (2, 5), (2, 6), (3, 5), (4, 6), (5, 6),
       (3, 7), (4, 7), (5, 7), (6, 7), (0, 7), (1, 7), (0, 1), (0, 2), (1, 2)]

/-- Underlying `SimpleGraph (Fin T.n)` of a planar template. -/
@[expose] def TemplateId.graph (T : TemplateId) : SimpleGraph (Fin T.n) where
  Adj u v := u ≠ v ∧ ((u.val, v.val) ∈ T.edgePairs ∨ (v.val, u.val) ∈ T.edgePairs)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance (T : TemplateId) : DecidableRel T.graph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val, v.val) ∈ T.edgePairs ∨
    (v.val, u.val) ∈ T.edgePairs)))

/-- Integer x-coordinates for `addCliqueAndApexFin T.graph 0 1 2` (apex at `Fin.last T.n`). -/
@[expose] def TemplateId.px : (T : TemplateId) → Fin (T.n + 1) → ℤ
  | .t3, i => #[0, -12, 12, 0][i.val]!
  | .t4, i => #[0, -12, 12, 0, 0][i.val]!
  | .t5_0, i => #[0, -12, 12, 0, 0, 0][i.val]!
  | .t5_1, i => #[0, -12, 12, 0, 4, 0][i.val]!
  | .t5_2, i => #[0, -12, 12, 0, -4, 0][i.val]!
  | .t6a, i => #[0, -12, 12, -3, 0, 3, 0][i.val]!
  | .t7b, i => #[0, -12, 12, -3, 0, 3, 0, 0][i.val]!
  | .t7c, i => #[0, -12, 12, -4, 3, 1, -2, 0][i.val]!
  | .t8sym, i => #[-12, 12, 0, -5, 5, -3, 3, 0, 0][i.val]!

/-- Integer y-coordinates for `addCliqueAndApexFin T.graph 0 1 2` (apex at `Fin.last T.n`). -/
@[expose] def TemplateId.py : (T : TemplateId) → Fin (T.n + 1) → ℤ
  | .t3, i => #[10, -8, -8, 20][i.val]!
  | .t4, i => #[10, -8, -8, -2, 20][i.val]!
  | .t5_0, i => #[10, -8, -8, 0, -4, 20][i.val]!
  | .t5_1, i => #[10, -8, -8, -2, 0, 20][i.val]!
  | .t5_2, i => #[10, -8, -8, -2, 0, 20][i.val]!
  | .t6a, i => #[10, -8, -8, 0, -5, 0, 20][i.val]!
  | .t7b, i => #[10, -8, -8, 0, -5, 0, -2, 20][i.val]!
  | .t7c, i => #[10, -8, -8, -4, 0, -4, 0, 20][i.val]!
  | .t8sym, i => #[-8, -8, 10, -1, -1, 3, 3, -3, 20][i.val]!

private lemma templateId_cert_t3 :
    intStraightDrawingValid
      (addCliqueAndApexFin TemplateId.t3.graph (termFin .t3 0) (termFin .t3 1) (termFin .t3 2))
      TemplateId.t3.px TemplateId.t3.py = true := by decide

private lemma templateId_cert_t4 :
    intStraightDrawingValid
      (addCliqueAndApexFin TemplateId.t4.graph (termFin .t4 0) (termFin .t4 1) (termFin .t4 2))
      TemplateId.t4.px TemplateId.t4.py = true := by decide

private lemma templateId_cert_t5_0 :
    intStraightDrawingValid
      (addCliqueAndApexFin TemplateId.t5_0.graph (termFin .t5_0 0) (termFin .t5_0 1)
        (termFin .t5_0 2))
      TemplateId.t5_0.px TemplateId.t5_0.py = true := by decide

private lemma templateId_cert_t5_1 :
    intStraightDrawingValid
      (addCliqueAndApexFin TemplateId.t5_1.graph (termFin .t5_1 0) (termFin .t5_1 1)
        (termFin .t5_1 2))
      TemplateId.t5_1.px TemplateId.t5_1.py = true := by decide

private lemma templateId_cert_t5_2 :
    intStraightDrawingValid
      (addCliqueAndApexFin TemplateId.t5_2.graph (termFin .t5_2 0) (termFin .t5_2 1)
        (termFin .t5_2 2))
      TemplateId.t5_2.px TemplateId.t5_2.py = true := by decide

private lemma templateId_cert_t6a :
    intStraightDrawingValid
      (addCliqueAndApexFin TemplateId.t6a.graph (termFin .t6a 0) (termFin .t6a 1) (termFin .t6a 2))
      TemplateId.t6a.px TemplateId.t6a.py = true := by decide

private lemma templateId_cert_t7b :
    intStraightDrawingValid
      (addCliqueAndApexFin TemplateId.t7b.graph (termFin .t7b 0) (termFin .t7b 1) (termFin .t7b 2))
      TemplateId.t7b.px TemplateId.t7b.py = true := by decide

private lemma templateId_cert_t7c :
    intStraightDrawingValid
      (addCliqueAndApexFin TemplateId.t7c.graph (termFin .t7c 0) (termFin .t7c 1) (termFin .t7c 2))
      TemplateId.t7c.px TemplateId.t7c.py = true := by decide

private lemma templateId_cert_t8sym :
    intStraightDrawingValid
      (addCliqueAndApexFin TemplateId.t8sym.graph (termFin .t8sym 0) (termFin .t8sym 1)
        (termFin .t8sym 2))
      TemplateId.t8sym.px TemplateId.t8sym.py = true := by decide

/-- All 9 base templates admit straight-line planar drawings of `addCliqueAndApex` with terminals
`{0, 1, 2}` on a common face. -/
theorem templateId_terminalsOnCommonFaceStraight (T : TemplateId) :
    TerminalsOnCommonFaceStraight T.graph (termFin T 0) (termFin T 1) (termFin T 2) := by
  cases T with
  | t3 =>
      exact terminalsOnCommonFaceStraight_of_intStraightDrawingValid _ _ _ _ _ _ templateId_cert_t3
  | t4 =>
      exact terminalsOnCommonFaceStraight_of_intStraightDrawingValid _ _ _ _ _ _ templateId_cert_t4
  | t5_0 =>
      exact terminalsOnCommonFaceStraight_of_intStraightDrawingValid
        _ _ _ _ _ _ templateId_cert_t5_0
  | t5_1 =>
      exact terminalsOnCommonFaceStraight_of_intStraightDrawingValid
        _ _ _ _ _ _ templateId_cert_t5_1
  | t5_2 =>
      exact terminalsOnCommonFaceStraight_of_intStraightDrawingValid
        _ _ _ _ _ _ templateId_cert_t5_2
  | t6a =>
      exact terminalsOnCommonFaceStraight_of_intStraightDrawingValid
        _ _ _ _ _ _ templateId_cert_t6a
  | t7b =>
      exact terminalsOnCommonFaceStraight_of_intStraightDrawingValid
        _ _ _ _ _ _ templateId_cert_t7b
  | t7c =>
      exact terminalsOnCommonFaceStraight_of_intStraightDrawingValid
        _ _ _ _ _ _ templateId_cert_t7c
  | t8sym =>
      exact terminalsOnCommonFaceStraight_of_intStraightDrawingValid
        _ _ _ _ _ _ templateId_cert_t8sym

/-- Permuting the three terminals preserves `TerminalsOnCommonFaceStraight`. -/
theorem TerminalsOnCommonFaceStraight.of_perm {V : Type*} {G : SimpleGraph V} {v : Fin 3 → V}
    (σ : Equiv.Perm (Fin 3))
    (hG : TerminalsOnCommonFaceStraight G (v 0) (v 1) (v 2)) :
    TerminalsOnCommonFaceStraight G (v (σ 0)) (v (σ 1)) (v (σ 2)) := by
  obtain ⟨ν, hν⟩ := hG
  have hmem : ∀ u : V, (u = v (σ 0) ∨ u = v (σ 1) ∨ u = v (σ 2)) ↔
      (u = v 0 ∨ u = v 1 ∨ u = v 2) := by
    intro u
    constructor
    · rintro (rfl | rfl | rfl)
      · generalize σ 0 = j; fin_cases j <;> simp
      · generalize σ 1 = j; fin_cases j <;> simp
      · generalize σ 2 = j; fin_cases j <;> simp
    · rintro (rfl | rfl | rfl)
      · have h0 : v (σ (σ.symm 0)) = v 0 := congrArg v (σ.apply_symm_apply 0)
        generalize σ.symm 0 = j at h0
        fin_cases j <;> simp [← h0]
      · have h1 : v (σ (σ.symm 1)) = v 1 := congrArg v (σ.apply_symm_apply 1)
        generalize σ.symm 1 = j at h1
        fin_cases j <;> simp [← h1]
      · have h2 : v (σ (σ.symm 2)) = v 2 := congrArg v (σ.apply_symm_apply 2)
        generalize σ.symm 2 = j at h2
        fin_cases j <;> simp [← h2]
  have hle : addCliqueAndApex G (v (σ 0)) (v (σ 1)) (v (σ 2)) ≤
      addCliqueAndApex G (v 0) (v 1) (v 2) := by
    rintro (_ | a) (_ | b) hab
    · exact hab
    · exact (hmem b).mp hab
    · exact (hmem a).mp hab
    · refine ⟨hab.1, ?_⟩
      rcases hab.2 with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨(hmem a).mp h1, (hmem b).mp h2⟩
  exact ⟨ν, hν.mono hle⟩

end PlanarTemplates

/-! ### 2. Weighted Digraphs, Subdivision, `WeightedChain`, and DFS Evaluation -/

section WeightedDigraphs

/-- Weight-`0` arcs filtered from a `ZMod 2`-weighted arc list on `Fin n`. -/
@[expose] def evenArcs {n : ℕ} (arcs : List (Fin n × Fin n × ZMod 2)) :
    List (Fin n × Fin n × ZMod 2) :=
  arcs.filter (fun a ↦ decide (a.2.2 = 0))

theorem evenArcs_eq_filter {n : ℕ} (arcs : List (Fin n × Fin n × ZMod 2)) :
    evenArcs arcs = arcs.filter (fun a ↦ decide (a.2.2 = 0)) := rfl

/-- Unweighted digraph obtained from a `ZMod 2`-weighted arc list on `Fin n` by keeping weight-`1`
arcs as direct edges and subdividing each weight-`0` arc into a length-`2` directed path through a
fresh vertex `Sum.inr k`. -/
@[expose] def subdivideWeighted {n : ℕ} (arcs : List (Fin n × Fin n × ZMod 2)) :
    Digraph (Fin n ⊕ Fin (evenArcs arcs).length) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => (u, v, (1 : ZMod 2)) ∈ arcs
    | Sum.inl u, Sum.inr k => ((evenArcs arcs)[k]).1 = u
    | Sum.inr k, Sum.inl v => ((evenArcs arcs)[k]).2.1 = v
    | Sum.inr _, Sum.inr _ => False

/-- Any weighted digraph whose arcs lie on edges of `addCliqueAndApex T.graph` subdivides into a
digraph satisfying `TerminalsOnCommonFaceStraight`. -/
theorem terminalsOnCommonFaceStraight_subdivideWeighted (T : TemplateId)
    (arcs : List (Fin T.n × Fin T.n × ZMod 2))
    (hvalid : ∀ a ∈ arcs, a.1 ≠ a.2.1 ∧
      (addCliqueAndApex T.graph (termFin T 0) (termFin T 1) (termFin T 2)).Adj
        (some a.1) (some a.2.1)) :
    TerminalsOnCommonFaceStraight (underlyingGraph (subdivideWeighted arcs))
      (Sum.inl (termFin T 0)) (Sum.inl (termFin T 1)) (Sum.inl (termFin T 2)) := by
  let pairs : List (Fin T.n × Fin T.n) := (evenArcs arcs).map (fun a ↦ (a.1, a.2.1))
  have hlen : pairs.length = (evenArcs arcs).length := by simp [pairs]
  have hpairs : ∀ p ∈ pairs,
      (addCliqueAndApex T.graph (termFin T 0) (termFin T 1) (termFin T 2)).Adj
        (some p.1) (some p.2) := by
    intro p hp
    simp only [pairs, List.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have ha' : a ∈ arcs := (List.mem_filter.mp ha).1
    exact (hvalid a ha').2
  have hbase := terminalsOnCommonFaceStraight_addParallelSubdivList
    (templateId_terminalsOnCommonFaceStraight T) pairs hpairs
  obtain ⟨ν, hν⟩ := hbase
  let emb : Fin T.n ⊕ Fin (evenArcs arcs).length ≃ Fin T.n ⊕ Fin pairs.length :=
    Equiv.sumCongr (Equiv.refl _) (finCongr hlen.symm)
  let H := (addCliqueAndApex (addParallelSubdivList T.graph pairs)
    (Sum.inl (termFin T 0)) (Sum.inl (termFin T 1)) (Sum.inl (termFin T 2))).comap
      (Equiv.optionCongr emb)
  have hH : IsStraightLineDrawing H (ν ∘ Equiv.optionCongr emb) := by
    let eiso : addCliqueAndApex (addParallelSubdivList T.graph pairs)
        (Sum.inl (termFin T 0)) (Sum.inl (termFin T 1)) (Sum.inl (termFin T 2)) ≃g H :=
      { toEquiv := (Equiv.optionCongr emb).symm
        map_rel_iff' := fun {a b} ↦ by simp [H] }
    exact hν.of_iso eiso
  have hle : addCliqueAndApex (underlyingGraph (subdivideWeighted arcs))
      (Sum.inl (termFin T 0)) (Sum.inl (termFin T 1)) (Sum.inl (termFin T 2)) ≤ H := by
    rintro (_ | a | k) (_ | b | l) hab
    · exact absurd hab (by simp)
    · simpa [H, addCliqueAndApex_adj_none_some, emb] using hab
    · exfalso; simp [addCliqueAndApex_adj_none_some] at hab
    · simpa [H, addCliqueAndApex_adj_some_none, emb] using hab
    · simp only [H, SimpleGraph.comap_adj, Equiv.optionCongr_apply, Option.map_some, emb,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, addCliqueAndApex_adj_some_some,
        addParallelSubdivList_adj_inl_inl]
      rcases hab with ⟨hne, (⟨_, h1 | h2⟩ | hcl)⟩
      · have hv := (hvalid (a, b, 1) h1).2
        rw [addCliqueAndApex_adj_some_some] at hv
        refine ⟨fun h ↦ hne (congrArg Sum.inl (Sum.inl.inj h)), ?_⟩
        rcases hv.2 with hg | hcl'
        · exact Or.inl hg
        · exact Or.inr (by simpa using hcl')
      · have hv := (hvalid (b, a, 1) h2).2.symm
        rw [addCliqueAndApex_adj_some_some] at hv
        refine ⟨fun h ↦ hne (congrArg Sum.inl (Sum.inl.inj h)), ?_⟩
        rcases hv.2 with hg | hcl'
        · exact Or.inl hg
        · exact Or.inr (by simpa using hcl')
      · refine ⟨fun h ↦ hne (congrArg Sum.inl (Sum.inl.inj h)), Or.inr ?_⟩
        simpa using hcl
    · simp only [H, SimpleGraph.comap_adj, Equiv.optionCongr_apply, Option.map_some, emb,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        addCliqueAndApex_adj_some_some, addParallelSubdivList_adj_inl_inr]
      refine ⟨by simp, Or.inl ?_⟩
      have hget : pairs[finCongr hlen.symm l] = ((evenArcs arcs)[l].1, (evenArcs arcs)[l].2.1) := by
        simp [pairs]
      rw [hget]
      rcases hab with ⟨_, ⟨_, h1 | h2⟩ | hcl⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
      · exfalso; simp at hcl
    · exfalso; simp [addCliqueAndApex_adj_some_none] at hab
    · simp only [H, SimpleGraph.comap_adj, Equiv.optionCongr_apply, Option.map_some, emb,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply,
        addCliqueAndApex_adj_some_some, addParallelSubdivList_adj_inr_inl]
      refine ⟨by simp, Or.inl ?_⟩
      have hget : pairs[finCongr hlen.symm k] = ((evenArcs arcs)[k].1, (evenArcs arcs)[k].2.1) := by
        simp [pairs]
      rw [hget]
      rcases hab with ⟨_, ⟨_, h1 | h2⟩ | hcl⟩
      · exact Or.inr h1.symm
      · exact Or.inl h2.symm
      · exfalso; simp at hcl
    · exfalso
      rcases hab with ⟨_, ⟨_, h1 | h2⟩ | hcl⟩
      · exact h1
      · exact h2
      · simp at hcl
  exact ⟨_, hH.mono hle⟩

/-- Inductive weighted directed walk relation on `Fin n` with total `ZMod 2` weight. -/
inductive WeightedChain {n : ℕ} (arcs : List (Fin n × Fin n × ZMod 2)) :
    List (Fin n) → ZMod 2 → Prop
  | single (u : Fin n) : WeightedChain arcs [u] 0
  | cons {u v : Fin n} {w : ZMod 2} {L : List (Fin n)} {p : ZMod 2}
      (ha : (u, v, w) ∈ arcs) (hrest : WeightedChain arcs (v :: L) p) :
      WeightedChain arcs (u :: v :: L) (w + p)

/-- In `ZMod 2`, adding an element to itself gives `0`. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- Case split on `ZMod 2`. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

/-- Double gauge cancellation in `ZMod 2`. -/
theorem zmod2_cancel2 (p a b : ZMod 2) : p + a + b + a + b = p := by
  revert p a b; decide

/-- Symmetric double gauge cancellation in `ZMod 2`. -/
theorem zmod2_cancel2_swap (p a b : ZMod 2) : p + a + b + b + a = p := by
  revert p a b; decide

private lemma expand_weightedChain {n : ℕ} {arcs : List (Fin n × Fin n × ZMod 2)}
    {P : List (Fin n)} {p : ZMod 2} (hnd : P.Nodup) (hc : WeightedChain arcs P p) :
    ∃ Q : List (Fin n ⊕ Fin (evenArcs arcs).length),
      Q.Nodup ∧
      (∀ u, P.head? = some u → Q.head? = some (Sum.inl u)) ∧
      (∀ v, P.getLast? = some v → Q.getLast? = some (Sum.inl v)) ∧
      Q.IsChain (subdivideWeighted arcs).Adj ∧
      pathParity Q = p ∧
      (∀ x : Fin n, Sum.inl x ∈ Q ↔ x ∈ P) ∧
      (∀ k : Fin (evenArcs arcs).length, Sum.inr k ∈ Q → ((evenArcs arcs)[k]).1 ∈ P ∧
        P.getLast? ≠ some ((evenArcs arcs)[k]).1) := by
  induction hc with
  | single u =>
    refine ⟨[Sum.inl u], List.nodup_singleton _, fun _ h ↦ by simpa using h,
      fun _ h ↦ by simpa using h, List.isChain_singleton _, by simp [pathParity_eq_length],
      fun x ↦ by simp, fun k hk ↦ by simp at hk⟩
  | @cons u v w L p ha hrest ih =>
    have hnd_rest : (v :: L).Nodup := (List.nodup_cons.mp hnd).2
    have hu_not_rest : u ∉ v :: L := (List.nodup_cons.mp hnd).1
    obtain ⟨Q, hQnd, hQhead, hQlast, hQchain, hQpar, hQinl, hQinr⟩ := ih hnd_rest
    have hQhd : Q.head? = some (Sum.inl v) := hQhead v rfl
    rcases Q with _ | ⟨q0, Qt⟩
    · simp at hQhd
    simp only [List.head?_cons, Option.some.injEq] at hQhd
    subst hQhd
    have hu_not_Q : Sum.inl u ∉ Sum.inl v :: Qt := fun h ↦ hu_not_rest ((hQinl u).mp h)
    rcases zmod2_cases w with rfl | rfl
    · have ha_ev : (u, v, (0 : ZMod 2)) ∈ evenArcs arcs := by
        simp [evenArcs, ha]
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ha_ev
      let k : Fin (evenArcs arcs).length := ⟨idx, hidx⟩
      have hk1 : (evenArcs arcs)[k.val].1 = u := by simp [k, hget]
      have hk2 : (evenArcs arcs)[k.val].2.1 = v := by simp [k, hget]
      have hk_not_Q : Sum.inr k ∉ Sum.inl v :: Qt := by
        intro hkQ
        have ⟨hmem, _⟩ := hQinr k hkQ
        exact hu_not_rest (hk1 ▸ hmem)
      refine ⟨Sum.inl u :: Sum.inr k :: Sum.inl v :: Qt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.nodup_cons, List.nodup_cons]
        refine ⟨by simp [hu_not_Q], hk_not_Q, hQnd⟩
      · intro a ha'; simpa using ha'
      · intro b hb'
        have hb'' : (v :: L).getLast? = some b := by simpa using hb'
        simpa using hQlast b hb''
      · exact List.IsChain.cons_cons hk1 (List.IsChain.cons_cons hk2 hQchain)
      · have hlen : (Sum.inl u :: Sum.inr k :: Sum.inl v :: Qt).length =
            (Sum.inl v :: Qt).length + 2 := by simp
        simp only [pathParity_eq_length, hlen]
        have h1 : (Sum.inl v :: Qt).length + 2 - 1 = (Sum.inl v :: Qt).length - 1 + 2 := by
          simp
        rw [h1, Nat.cast_add, show ((2 : ℕ) : ZMod 2) = 0 by decide, add_zero, zero_add]
        exact hQpar
      · intro x
        simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or, hQinl]
      · intro k' hk'
        simp only [List.mem_cons, reduceCtorEq, Sum.inr.injEq, false_or] at hk'
        rcases hk' with rfl | hkQ
        · refine ⟨by simp only [List.mem_cons]; exact Or.inl hk1, ?_⟩
          intro hlast
          have hlast' : (u :: v :: L).getLast? = some u := by
            simpa only [Fin.getElem_fin, hk1] using hlast
          have hvL : (v :: L).getLast? = some u := by simpa using hlast'
          exact hu_not_rest (List.mem_of_getLast? hvL)
        · obtain ⟨hm, hnl⟩ := hQinr k' (List.mem_cons_of_mem _ hkQ)
          exact ⟨List.mem_cons_of_mem u hm, by simpa using hnl⟩
    · refine ⟨Sum.inl u :: Sum.inl v :: Qt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨hu_not_Q, hQnd⟩
      · intro a ha'; simpa using ha'
      · intro b hb'
        have hb'' : (v :: L).getLast? = some b := by simpa using hb'
        simpa using hQlast b hb''
      · exact List.IsChain.cons_cons ha hQchain
      · simp only [pathParity_eq_length, List.length_cons, Nat.add_sub_cancel] at hQpar ⊢
        rw [Nat.cast_add, Nat.cast_one, add_comm, hQpar]
      · intro x
        simp only [List.mem_cons, Sum.inl.injEq, hQinl]
      · intro k' hk'
        simp only [List.mem_cons, reduceCtorEq, false_or] at hk'
        obtain ⟨hm, hnl⟩ := hQinr k' (List.mem_cons_of_mem _ hk')
        exact ⟨List.mem_cons_of_mem u hm, by simpa using hnl⟩

private lemma compress_subdivide_chain {n : ℕ} {arcs : List (Fin n × Fin n × ZMod 2)}
    (Q : List (Fin n ⊕ Fin (evenArcs arcs).length)) (u v : Fin n)
    (hQ : (subdivideWeighted arcs).IsDipath (Sum.inl u) (Sum.inl v) Q) :
    ∃ P : List (Fin n), P.Nodup ∧ P.head? = some u ∧ P.getLast? = some v ∧
      WeightedChain arcs P (pathParity Q) ∧ (∀ x : Fin n, x ∈ P ↔ Sum.inl x ∈ Q) := by
  induction hlen : Q.length using Nat.strong_induction_on generalizing Q u with
  | ind m ih =>
    rcases Q with _ | ⟨q0, Qt⟩
    · have := hQ.2.1; simp at this
    have hq0 : q0 = Sum.inl u := by simpa using hQ.2.1
    subst hq0
    rcases Qt with _ | ⟨q1, Qt1⟩
    · have hv : u = v := by simpa using hQ.2.2.1
      subst hv
      exact ⟨[u], List.nodup_singleton _, rfl, rfl, WeightedChain.single u, fun x ↦ by simp⟩
    · have hnd1 : (Sum.inl u :: q1 :: Qt1).Nodup := hQ.1
      have hch1 : (Sum.inl u :: q1 :: Qt1).IsChain (subdivideWeighted arcs).Adj := hQ.2.2.2
      have hadj01 : (subdivideWeighted arcs).Adj (Sum.inl u) q1 :=
        (List.isChain_cons_cons.mp hch1).1
      have hch_rest : (q1 :: Qt1).IsChain (subdivideWeighted arcs).Adj :=
        (List.isChain_cons_cons.mp hch1).2
      rcases q1 with w | k
      · have hQ' : (subdivideWeighted arcs).IsDipath (Sum.inl w) (Sum.inl v) (Sum.inl w :: Qt1) :=
          ⟨(List.nodup_cons.mp hnd1).2, rfl, by simpa using hQ.2.2.1, hch_rest⟩
        obtain ⟨P, hPnd, hPhd, hPlast, hPc, hPmem⟩ :=
          ih (Sum.inl w :: Qt1).length (by simp [← hlen]) (Sum.inl w :: Qt1) w hQ' rfl
        rcases P with _ | ⟨p0, Pt⟩
        · simp at hPhd
        simp only [List.head?_cons, Option.some.injEq] at hPhd
        subst p0
        have hu_not_P : u ∉ w :: Pt := fun h ↦
          (List.nodup_cons.mp hnd1).1 ((hPmem u).mp h)
        refine ⟨u :: w :: Pt, List.nodup_cons.mpr ⟨hu_not_P, hPnd⟩, rfl,
          by simpa using hPlast, ?_, fun x ↦ by simp [hPmem]⟩
        have hpar : pathParity (Sum.inl u :: Sum.inl w :: Qt1) =
            1 + pathParity (Sum.inl w :: Qt1) := by
          simp only [pathParity_eq_length, List.length_cons, Nat.add_sub_cancel]
          rw [Nat.cast_add, Nat.cast_one, add_comm]
        rw [hpar]
        exact WeightedChain.cons hadj01 hPc
      · rcases Qt1 with _ | ⟨q2, Qt2⟩
        · exfalso; have := hQ.2.2.1; simp at this
        have hadj12 : (subdivideWeighted arcs).Adj (Sum.inr k) q2 :=
          (List.isChain_cons_cons.mp hch_rest).1
        rcases q2 with w | k2
        · have hch2 : (Sum.inl w :: Qt2).IsChain (subdivideWeighted arcs).Adj :=
            (List.isChain_cons_cons.mp hch_rest).2
          have hnd2 : (Sum.inl w :: Qt2).Nodup :=
            (List.nodup_cons.mp (List.nodup_cons.mp hnd1).2).2
          have hQ' : (subdivideWeighted arcs).IsDipath (Sum.inl w) (Sum.inl v)
              (Sum.inl w :: Qt2) :=
            ⟨hnd2, rfl, by simpa using hQ.2.2.1, hch2⟩
          obtain ⟨P, hPnd, hPhd, hPlast, hPc, hPmem⟩ :=
            ih (Sum.inl w :: Qt2).length (by simp [← hlen]) (Sum.inl w :: Qt2) w hQ' rfl
          rcases P with _ | ⟨p0, Pt⟩
          · simp at hPhd
          simp only [List.head?_cons, Option.some.injEq] at hPhd
          subst p0
          have hu_not_P : u ∉ w :: Pt := fun h ↦ by
            have hin : Sum.inl u ∈ Sum.inl w :: Qt2 := (hPmem u).mp h
            exact (List.nodup_cons.mp hnd1).1 (List.mem_cons_of_mem _ hin)
          have ha_mem : (u, w, (0 : ZMod 2)) ∈ arcs := by
            have hev := List.getElem_mem k.isLt
            have hfilt := List.mem_filter.mp hev
            have hwt : ((evenArcs arcs)[k]).2.2 = 0 := by simpa using hfilt.2
            have heq : (evenArcs arcs)[k] = (u, w, (0 : ZMod 2)) := by
              ext
              · exact congrArg Fin.val hadj01
              · exact congrArg Fin.val hadj12
              · exact hwt
            exact heq ▸ hfilt.1
          refine ⟨u :: w :: Pt, List.nodup_cons.mpr ⟨hu_not_P, hPnd⟩, rfl,
            by simpa using hPlast, ?_, fun x ↦ by simp [hPmem]⟩
          have hpar : pathParity (Sum.inl u :: Sum.inr k :: Sum.inl w :: Qt2) =
              0 + pathParity (Sum.inl w :: Qt2) := by
            simp only [pathParity_eq_length, List.length_cons, Nat.add_sub_cancel, zero_add]
            have h1 : Qt2.length + 1 + 1 = Qt2.length + 2 := by omega
            rw [h1, Nat.cast_add, show ((2 : ℕ) : ZMod 2) = 0 by decide, add_zero]
          rw [hpar]
          exact WeightedChain.cons ha_mem hPc
        · exact absurd hadj12 (by simp [subdivideWeighted])

/-- Exact equivalence between `WeightedChain` simple paths on `Fin n` and dipaths in
`subdivideWeighted arcs`, simultaneously preserving avoided and required vertices. -/
theorem weightedPath_iff_subdivide_dipath {n : ℕ} (arcs : List (Fin n × Fin n × ZMod 2))
    (u v : Fin n) (p : ZMod 2) (avoid need : Option (Fin n)) :
    (∃ P : List (Fin n), P.Nodup ∧ P.head? = some u ∧ P.getLast? = some v ∧
      (∀ k, avoid = some k → k ∉ P) ∧ (∀ k, need = some k → k ∈ P) ∧
      WeightedChain arcs P p) ↔
    (∃ Q, (subdivideWeighted arcs).IsDipath (Sum.inl u) (Sum.inl v) Q ∧
      (∀ k, avoid = some k → Sum.inl k ∉ Q) ∧ (∀ k, need = some k → Sum.inl k ∈ Q) ∧
      pathParity Q = p) := by
  constructor
  · rintro ⟨P, hnd, hhd, hlast, hav, hne, hc⟩
    obtain ⟨Q, hQnd, hQhd, hQlast, hQch, hQpar, hQinl, _⟩ := expand_weightedChain hnd hc
    exact ⟨Q, ⟨hQnd, hQhd u hhd, hQlast v hlast, hQch⟩,
      fun k hk hmem ↦ hav k hk ((hQinl k).mp hmem),
      fun k hk ↦ (hQinl k).mpr (hne k hk), hQpar⟩
  · rintro ⟨Q, hQ, hav, hne, hpar⟩
    obtain ⟨P, hPnd, hPhd, hPlast, hPc, hPmem⟩ := compress_subdivide_chain Q u v hQ
    exact ⟨P, hPnd, hPhd, hPlast,
      fun k hk hmem ↦ hav k hk ((hPmem k).mp hmem),
      fun k hk ↦ (hPmem k).mpr (hne k hk), hpar ▸ hPc⟩

/-- Executable bitmask DFS deciding whether a `ZMod 2`-weighted arc list on `Fin n` has a simple
directed path from `u` to `target` of weight `par`, avoiding vertices in bitmask `avoid`, visiting
`need` (if `some k` and `seen = false`), using at most `fuel` edges, and avoiding `vis` on all
vertices after `u`. -/
@[expose] def dfsWeighted {n : ℕ} (arcs : List (Fin n × Fin n × ZMod 2))
    (target : Fin n) (avoid : ℕ) (need : Option (Fin n)) :
    ℕ → ℕ → Fin n → Bool → ZMod 2 → Bool
  | fuel, vis, u, seen, par =>
    if u == target then
      decide (par = 0) && (seen || need.isNone)
    else match fuel with
      | 0 => false
      | fuel' + 1 =>
        arcs.any (fun a ↦
          (a.1 == u) &&
          ((vis &&& (1 <<< a.2.1.val)) == 0) &&
          ((avoid &&& (1 <<< a.2.1.val)) == 0) &&
          dfsWeighted arcs target avoid need fuel'
            (vis ||| (1 <<< a.2.1.val)) a.2.1
            (seen || (need == some a.2.1)) (par + a.2.2))

private lemma bit_or_shift_testBit (mask a b : ℕ) :
    (mask ||| (1 <<< a)).testBit b = (mask.testBit b || decide (a = b)) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : b < a
  · have hne : a ≠ b := by omega
    have hge : ¬ a ≤ b := by omega
    simp [hge, hne]
  · have hge : a ≤ b := Nat.le_of_not_lt h
    simp only [hge, decide_true, Bool.true_and]
    by_cases heq : a = b
    · subst heq; simp
    · have hpos : b - a ≠ 0 := by omega
      have htb : Nat.testBit 1 (b - a) = false := by
        cases hba : b - a with
        | zero => exact absurd hba hpos
        | succ m => simp [Nat.testBit_succ]
      simp [heq, htb]

private lemma testBit_one_shiftLeft_iff (a b : ℕ) :
    (1 <<< a).testBit b = decide (a = b) := by
  have h := bit_or_shift_testBit 0 a b
  simpa using h

private lemma bit_and_shift_eq_zero_iff (mask k : ℕ) :
    (mask &&& (1 <<< k)) == 0 ↔ mask.testBit k = false := by
  simp only [beq_iff_eq]
  constructor
  · intro h
    have htb := congrArg (fun x ↦ x.testBit k) h
    rw [Nat.testBit_and, testBit_one_shiftLeft_iff] at htb
    simpa using htb
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, testBit_one_shiftLeft_iff, Nat.zero_testBit]
    by_cases hkj : k = j
    · subst hkj; simp [h]
    · simp [hkj]

private lemma dfsWeighted_eq_true_iff {n : ℕ} (arcs : List (Fin n × Fin n × ZMod 2))
    (target : Fin n) (avoid : ℕ) (need : Option (Fin n)) :
    ∀ (fuel vis : ℕ) (u : Fin n) (seen : Bool) (par : ZMod 2),
      vis.testBit u.val = true →
      (dfsWeighted arcs target avoid need fuel vis u seen par = true ↔
        ∃ P : List (Fin n), P.Nodup ∧ P.length ≤ fuel + 1 ∧
          P.head? = some u ∧ P.getLast? = some target ∧
          (∀ w ∈ P.tail, vis.testBit w.val = false ∧ avoid.testBit w.val = false) ∧
          (∀ k, need = some k → seen = true ∨ k ∈ P.tail) ∧
          WeightedChain arcs P par) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis u seen par Hvis
    simp only [dfsWeighted]
    by_cases hut : u = target
    · subst hut
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨rfl, hs⟩
        refine ⟨[u], List.nodup_singleton _, by simp, rfl, rfl, fun w hw ↦ by simp at hw, ?_,
          WeightedChain.single u⟩
        intro k hk
        rcases hs with h1 | h2
        · exact Or.inl h1
        · rw [hk] at h2; simp at h2
      · rintro ⟨P, _, hlen, hhd, _, _, hneed, hwc⟩
        rcases P with _ | ⟨p0, Pt⟩
        · simp at hhd
        rcases Pt with _ | ⟨p1, Pt1⟩
        · cases hwc
          refine ⟨rfl, ?_⟩
          cases hne : need with
          | none => exact Or.inr rfl
          | some k =>
            rcases hneed k hne with hs | hk
            · exact Or.inl hs
            · simp at hk
        · simp at hlen
    · have hne : (u == target) = false := beq_false_of_ne hut
      simp only [hne, Bool.false_eq_true, ↓reduceIte, false_iff, not_exists]
      intro P ⟨_, hlen, hhd, hlast, _, _, _⟩
      rcases P with _ | ⟨p0, Pt⟩
      · simp at hhd
      rcases Pt with _ | ⟨p1, Pt1⟩
      · simp only [List.head?_cons, Option.some.injEq] at hhd
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact hut (hhd.symm.trans hlast)
      · simp at hlen
  | succ fuel' ih =>
    intro vis u seen par Hvis
    simp only [dfsWeighted]
    by_cases hut : u = target
    · subst hut
      simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      constructor
      · rintro ⟨rfl, hs⟩
        refine ⟨[u], List.nodup_singleton _, by simp, rfl, rfl, fun w hw ↦ by simp at hw, ?_,
          WeightedChain.single u⟩
        intro k hk
        rcases hs with h1 | h2
        · exact Or.inl h1
        · rw [hk] at h2; simp at h2
      · rintro ⟨P, hnd, _, hhd, hlast, _, hneed, hwc⟩
        rcases P with _ | ⟨p0, Pt⟩
        · simp at hhd
        simp only [List.head?_cons, Option.some.injEq] at hhd
        subst p0
        rcases Pt with _ | ⟨p1, Pt1⟩
        · cases hwc
          refine ⟨rfl, ?_⟩
          cases hne : need with
          | none => exact Or.inr rfl
          | some k =>
            rcases hneed k hne with hs | hk
            · exact Or.inl hs
            · simp at hk
        · exfalso
          have hlast' : (p1 :: Pt1).getLast? = some u := by simpa using hlast
          exact (List.nodup_cons.mp hnd).1 (List.mem_of_getLast? hlast')
    · have hne : (u == target) = false := beq_false_of_ne hut
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.and_eq_true]
      constructor
      · rintro ⟨⟨a1, a2, aw⟩, ha_mem, ⟨⟨⟨ha1, hv2⟩, hav2⟩, hrec⟩⟩
        have ha1' : a1 = u := by simpa using ha1
        subst a1
        have hv2' : vis.testBit a2.val = false := (bit_and_shift_eq_zero_iff vis a2.val).mp hv2
        have hav2' : avoid.testBit a2.val = false :=
          (bit_and_shift_eq_zero_iff avoid a2.val).mp hav2
        have hvis' : (vis ||| (1 <<< a2.val)).testBit a2.val = true := by
          rw [bit_or_shift_testBit]; simp
        obtain ⟨P, hPnd, hPlen, hPhd, hPlast, hPvis, hPneed, hPwc⟩ :=
          (ih (vis ||| (1 <<< a2.val)) a2 (seen || (need == some a2)) (par + aw) hvis').mp hrec
        rcases P with _ | ⟨p0, Pt⟩
        · simp at hPhd
        simp only [List.head?_cons, Option.some.injEq] at hPhd
        subst p0
        have hu_not_P : u ∉ a2 :: Pt := by
          intro hmem
          simp only [List.mem_cons] at hmem
          rcases hmem with heq | hPt
          · rw [heq] at Hvis; rw [Hvis] at hv2'; cases hv2'
          · have h1 := (hPvis u hPt).1
            rw [bit_or_shift_testBit, Hvis] at h1
            simp at h1
        refine ⟨u :: a2 :: Pt, List.nodup_cons.mpr ⟨hu_not_P, hPnd⟩, by simpa using hPlen, rfl,
          by simpa using hPlast, ?_, ?_, ?_⟩
        · intro w hw
          simp only [List.tail_cons, List.mem_cons] at hw
          rcases hw with rfl | hPt
          · exact ⟨hv2', hav2'⟩
          · have ⟨h1, h2⟩ := hPvis w hPt
            rw [bit_or_shift_testBit, Bool.or_eq_false_iff] at h1
            exact ⟨h1.1, h2⟩
        · intro k hk
          rcases hPneed k hk with hs | hPt
          · rw [Bool.or_eq_true] at hs
            rcases hs with h1 | h2
            · exact Or.inl h1
            · rw [hk] at h2
              have heq : k = a2 := by simpa using h2
              exact Or.inr (by simp [heq])
          · exact Or.inr (List.mem_cons_of_mem _ hPt)
        · have hsum : aw + (par + aw) = par := by
            rw [add_comm par aw, ← add_assoc, zmod2_add_self, zero_add]
          exact hsum ▸ WeightedChain.cons ha_mem hPwc
      · rintro ⟨P, hPnd, hPlen, hPhd, hPlast, hPvis, hPneed, hPwc⟩
        cases hPwc with
        | single x =>
          simp only [List.head?_cons, Option.some.injEq] at hPhd
          simp only [List.getLast?_singleton, Option.some.injEq] at hPlast
          exact absurd (hPhd.symm.trans hPlast) hut
        | @cons a1 a2 aw L p' ha_mem hrest =>
          simp only [List.head?_cons, Option.some.injEq] at hPhd
          subst a1
          have hnd_rest : (a2 :: L).Nodup := (List.nodup_cons.mp hPnd).2
          have ha2_not_L : a2 ∉ L := (List.nodup_cons.mp hnd_rest).1
          have ⟨hvis_a2, hav_a2⟩ := hPvis a2 (by simp)
          have hvis' : (vis ||| (1 <<< a2.val)).testBit a2.val = true := by
            rw [bit_or_shift_testBit]; simp
          refine ⟨(u, a2, aw), ha_mem, ⟨⟨⟨beq_self_eq_true _, ?_⟩, ?_⟩, ?_⟩⟩
          · exact (bit_and_shift_eq_zero_iff vis a2.val).mpr hvis_a2
          · exact (bit_and_shift_eq_zero_iff avoid a2.val).mpr hav_a2
          · rw [ih (vis ||| (1 <<< a2.val)) a2 (seen || (need == some a2)) (aw + p' + aw) hvis']
            refine ⟨a2 :: L, hnd_rest, by simpa using hPlen, rfl, by simpa using hPlast, ?_, ?_, ?_⟩
            · intro w hw
              have ⟨h1, h2⟩ := hPvis w (List.mem_cons_of_mem _ hw)
              refine ⟨?_, h2⟩
              rw [bit_or_shift_testBit, h1, Bool.false_or, decide_eq_false_iff_not]
              intro heq
              exact ha2_not_L ((Fin.ext heq) ▸ hw)
            · intro k hk
              rcases hPneed k hk with hs | hmem
              · exact Or.inl (by simp [hs])
              · simp only [List.tail_cons, List.mem_cons] at hmem
                rcases hmem with rfl | hL
                · exact Or.inl (by simp [hk])
                · exact Or.inr hL
            · have hsum : aw + p' + aw = p' := by
                rw [add_comm aw p', add_assoc, zmod2_add_self, add_zero]
              rwa [hsum]

/-- Executable evaluator for `dir i j` of `subdivideWeighted arcs` (`3 ≤ n`). -/
@[expose] def evalWeightedDir {n : ℕ} (hn : 3 ≤ n) (arcs : List (Fin n × Fin n × ZMod 2))
    (i j : Fin 3) (p : ZMod 2) : Bool :=
  if i == j then false
  else
    let ti : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
    let tj : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hn⟩
    let tk : Fin n := ⟨(thirdFin3 i j).val, lt_of_lt_of_le (thirdFin3 i j).isLt hn⟩
    dfsWeighted arcs tj (1 <<< tk.val) none n (1 <<< ti.val) ti false p

/-- Executable evaluator for `HasViaPathRaw i k j` of `subdivideWeighted arcs` (`3 ≤ n`). -/
@[expose] def evalWeightedViaRaw {n : ℕ} (hn : 3 ≤ n) (arcs : List (Fin n × Fin n × ZMod 2))
    (i k j : Fin 3) (p : ZMod 2) : Bool :=
  if i == j || i == k || j == k then false
  else
    let ti : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
    let tk : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
    let tj : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hn⟩
    dfsWeighted arcs tj 0 (some tk) n (1 <<< ti.val) ti false p

/-- Exact equivalence between `parityConfigOf (subdivideWeighted arcs)` `dir` entries and
`evalWeightedDir`. -/
theorem mem_parityConfigOf_subdivideWeighted_dir_iff {n : ℕ} (hn : 3 ≤ n)
    (arcs : List (Fin n × Fin n × ZMod 2)) (i j : Fin 3) (p : ZMod 2) :
    p ∈ (parityConfigOf (subdivideWeighted arcs)
        (fun t ↦ Sum.inl ⟨t.val, lt_of_lt_of_le t.isLt hn⟩)).dir i j ↔
      evalWeightedDir hn arcs i j p = true := by
  let v : Fin 3 → Fin n ⊕ Fin (evenArcs arcs).length :=
    fun t ↦ Sum.inl ⟨t.val, lt_of_lt_of_le t.isLt hn⟩
  have hv : Function.Injective v := fun a b h ↦ by
    have h1 : (⟨a.val, lt_of_lt_of_le a.isLt hn⟩ : Fin n) = ⟨b.val, lt_of_lt_of_le b.isLt hn⟩ :=
      Sum.inl.inj h
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1)
  change p ∈ (parityConfigOf (subdivideWeighted arcs) v).dir i j ↔ _
  by_cases hij : i = j
  · subst hij
    simp [(parityConfigOf (subdivideWeighted arcs) v).dir_diag i, evalWeightedDir]
  · rw [mem_parityConfigOf_dir _ _ hij]
    simp only [evalWeightedDir, beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte]
    let ti : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
    let tj : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hn⟩
    let tk : Fin n := ⟨(thirdFin3 i j).val, lt_of_lt_of_le (thirdFin3 i j).isLt hn⟩
    have hvis : (1 <<< ti.val).testBit ti.val = true := by
      rw [testBit_one_shiftLeft_iff]; simp
    change HasDirPath (subdivideWeighted arcs) v i j p ↔
      dfsWeighted arcs tj (1 <<< tk.val) none n (1 <<< ti.val) ti false p = true
    rw [dfsWeighted_eq_true_iff arcs tj (1 <<< tk.val) none n (1 <<< ti.val) ti false p hvis]
    constructor
    · rintro ⟨_, Q, hQ, hpar⟩
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hv h).symm)] at hQ
      have hQ' : ∃ Q', (subdivideWeighted arcs).IsDipath (Sum.inl ti) (Sum.inl tj) Q' ∧
          (∀ k, some tk = some k → Sum.inl k ∉ Q') ∧ (∀ k, none = some k → Sum.inl k ∈ Q') ∧
          pathParity Q' = p :=
        ⟨Q, hQ.1, (fun k hk ↦ by cases hk; exact hQ.2), (fun _ hk ↦ by cases hk), hpar⟩
      obtain ⟨P, hPnd, hPhd, hPlast, hPav, _, hPwc⟩ :=
        (weightedPath_iff_subdivide_dipath arcs ti tj p (some tk) none).mpr hQ'
      refine ⟨P, hPnd, ?_, hPhd, hPlast, ?_, (fun _ hk ↦ by cases hk), hPwc⟩
      · have hle : P.length ≤ Fintype.card (Fin n) := hPnd.length_le_card
        simp only [Fintype.card_fin] at hle
        omega
      · intro w hw
        have hne_i : ti ≠ w := by
          intro heq
          rcases P with _ | ⟨p0, Pt⟩
          · simp at hPhd
          simp only [List.head?_cons, Option.some.injEq] at hPhd
          subst hPhd
          exact (List.nodup_cons.mp hPnd).1 (heq ▸ hw)
        have hne_k : tk ≠ w := fun heq ↦
          hPav tk rfl (heq ▸ List.mem_of_mem_tail hw)
        rw [testBit_one_shiftLeft_iff, testBit_one_shiftLeft_iff]
        simp only [decide_eq_false_iff_not]
        exact ⟨fun h ↦ hne_i (Fin.ext h), fun h ↦ hne_k (Fin.ext h)⟩
    · rintro ⟨P, hPnd, _, hPhd, hPlast, hPvis, _, hPwc⟩
      have hPav : ∀ k, some tk = some k → k ∉ P := by
        intro k hk hmem
        cases hk
        rcases P with _ | ⟨p0, Pt⟩
        · simp at hPhd
        simp only [List.head?_cons, Option.some.injEq] at hPhd
        subst hPhd
        simp only [List.mem_cons] at hmem
        rcases hmem with h1 | h2
        · exact (thirdFin3_ne hij).1 (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h1))
        · have htk := (hPvis tk h2).2
          rw [testBit_one_shiftLeft_iff] at htk
          simp at htk
      obtain ⟨Q, hQ, hQav, _, hQpar⟩ :=
        (weightedPath_iff_subdivide_dipath arcs ti tj p (some tk) none).mp
          ⟨P, hPnd, hPhd, hPlast, hPav, (fun _ hk ↦ by cases hk), hPwc⟩
      refine ⟨hij, Q, ?_, hQpar⟩
      rw [isDipath_deleteVertex_iff (fun h ↦ (thirdFin3_ne hij).1 (hv h).symm)]
      exact ⟨hQ, hQav tk rfl⟩

/-- Exact equivalence between `parityConfigOf (subdivideWeighted arcs)` `via` entries and
`evalWeightedViaRaw` minus `evalWeightedDir`. -/
theorem mem_parityConfigOf_subdivideWeighted_via_iff {n : ℕ} (hn : 3 ≤ n)
    (arcs : List (Fin n × Fin n × ZMod 2)) (i k j : Fin 3) (p : ZMod 2) :
    p ∈ (parityConfigOf (subdivideWeighted arcs)
        (fun t ↦ Sum.inl ⟨t.val, lt_of_lt_of_le t.isLt hn⟩)).via i k j ↔
      (evalWeightedViaRaw hn arcs i k j p = true ∧ evalWeightedDir hn arcs i j p = false) := by
  let v : Fin 3 → Fin n ⊕ Fin (evenArcs arcs).length :=
    fun t ↦ Sum.inl ⟨t.val, lt_of_lt_of_le t.isLt hn⟩
  change p ∈ (parityConfigOf (subdivideWeighted arcs) v).via i k j ↔ _
  by_cases hnd : i = j ∨ i = k ∨ j = k
  · have hcond : (i == j || i == k || j == k) = true := by
      rcases hnd with rfl | rfl | rfl <;> simp
    rw [(parityConfigOf (subdivideWeighted arcs) v).via_non_distinct i k j hnd]
    simp [evalWeightedViaRaw, hcond]
  · push Not at hnd
    obtain ⟨hij, hik, hjk⟩ := hnd
    rw [mem_parityConfigOf_via _ _ hij hik hjk]
    have hdir_iff : HasDirPath (subdivideWeighted arcs) v i j p ↔
        evalWeightedDir hn arcs i j p = true := by
      rw [← mem_parityConfigOf_dir _ _ hij]
      exact mem_parityConfigOf_subdivideWeighted_dir_iff hn arcs i j p
    have hcond : (i == j || i == k || j == k) = false := by
      simp [beq_false_of_ne hij, beq_false_of_ne hik, beq_false_of_ne hjk]
    simp only [evalWeightedViaRaw, hcond, Bool.false_eq_true, ↓reduceIte]
    let ti : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
    let tk : Fin n := ⟨k.val, lt_of_lt_of_le k.isLt hn⟩
    let tj : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hn⟩
    have hvis : (1 <<< ti.val).testBit ti.val = true := by
      rw [testBit_one_shiftLeft_iff]; simp
    have hraw_iff : HasViaPathRaw (subdivideWeighted arcs) v i k j p ↔
        dfsWeighted arcs tj 0 (some tk) n (1 <<< ti.val) ti false p = true := by
      rw [dfsWeighted_eq_true_iff arcs tj 0 (some tk) n (1 <<< ti.val) ti false p hvis]
      constructor
      · rintro ⟨_, _, _, Q, hQ, hkQ, hpar⟩
        have hQ' : ∃ Q', (subdivideWeighted arcs).IsDipath (Sum.inl ti) (Sum.inl tj) Q' ∧
            (∀ x, none = some x → Sum.inl x ∉ Q') ∧
            (∀ x, some tk = some x → Sum.inl x ∈ Q') ∧ pathParity Q' = p :=
          ⟨Q, hQ, (fun _ hx ↦ by cases hx), (fun x hx ↦ by cases hx; exact hkQ), hpar⟩
        obtain ⟨P, hPnd, hPhd, hPlast, _, hPne, hPwc⟩ :=
          (weightedPath_iff_subdivide_dipath arcs ti tj p none (some tk)).mpr hQ'
        refine ⟨P, hPnd, ?_, hPhd, hPlast, ?_, ?_, hPwc⟩
        · have hle : P.length ≤ Fintype.card (Fin n) := hPnd.length_le_card
          simp only [Fintype.card_fin] at hle
          omega
        · intro w hw
          have hne_i : ti ≠ w := by
            intro heq
            rcases P with _ | ⟨p0, Pt⟩
            · simp at hPhd
            simp only [List.head?_cons, Option.some.injEq] at hPhd
            subst hPhd
            exact (List.nodup_cons.mp hPnd).1 (heq ▸ hw)
          rw [testBit_one_shiftLeft_iff, Nat.zero_testBit]
          exact ⟨decide_eq_false (fun h ↦ hne_i (Fin.ext h)), rfl⟩
        · intro x hx
          cases hx
          right
          rcases P with _ | ⟨p0, Pt⟩
          · simp at hPhd
          simp only [List.head?_cons, Option.some.injEq] at hPhd
          subst hPhd
          have hkmem := hPne tk rfl
          simp only [List.mem_cons] at hkmem
          rcases hkmem with h1 | h2
          · exact absurd
              (Fin.ext (show i.val = k.val from congrArg (Fin.val : Fin n → ℕ) h1.symm)) hik
          · exact h2
      · rintro ⟨P, hPnd, _, hPhd, hPlast, _, hPneed, hPwc⟩
        have hPne : ∀ x, some tk = some x → x ∈ P := by
          intro x hx
          cases hx
          rcases hPneed tk rfl with h1 | h2
          · cases h1
          · exact List.mem_of_mem_tail h2
        obtain ⟨Q, hQ, _, hQne, hQpar⟩ :=
          (weightedPath_iff_subdivide_dipath arcs ti tj p none (some tk)).mp
            ⟨P, hPnd, hPhd, hPlast, (fun _ hx ↦ by cases hx), hPne, hPwc⟩
        exact ⟨hij, hik, hjk, Q, hQ, hQne tk rfl, hQpar⟩
    change HasViaPathRaw (subdivideWeighted arcs) v i k j p ∧
        ¬ HasDirPath (subdivideWeighted arcs) v i j p ↔
      dfsWeighted arcs tj 0 (some tk) n (1 <<< ti.val) ti false p = true ∧
        evalWeightedDir hn arcs i j p = false
    rw [hraw_iff, hdir_iff]
    simp

end WeightedDigraphs

end Papers.arxiv_2407_00237
