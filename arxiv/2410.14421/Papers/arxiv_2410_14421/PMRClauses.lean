module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.PMRReduction
import Mathlib.Data.List.GetD

/-!
# Clause Semantics and Structural Properties of `buildPMRInst`

This module establishes the structural and logical foundations for `PMRHardness.lean`:

* `edgeClauses_length_le`, `edgeClauses_clause_props`, `edgeClauses_iff`: exact equivalence
  between `g.graph.Legal (reverse s e)` and satisfaction of some clause in `edgeClauses g e`.
* `pmrIdleFn`, `pmrIdleMatching_getElem`, `pmrIdleMatching_isPerfectMatching`,
  `buildPMRInst_valid`: closed-form idle matching semantics and `PMRInstance.Valid` certificate.
* Arithmetic injectivity/disjointness lemmas for `{0}`, `cycle(e, r)`, `guard(e, ci)`, and
  `rot(e, ci)`, together with the exact edge characterization `mem_buildPMRInst_edges_iff`.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.Complexity
open Cslib.Complexity.NCL

/-! ### Edge-Reversal Clause Bounds and Exact NCL Semantics -/

private theorem mergeClause_length_le (l0 l1 : List (ℕ × Bool)) :
    (mergeClause l0 l1).length ≤ 1 := by
  rw [mergeClause_eq]; split_ifs <;> simp

private theorem mergeClause_mem_props {l0 l1 cl : List (ℕ × Bool)}
    (h0 : (l0.map Prod.fst).Nodup) (h1 : (l1.map Prod.fst).Nodup)
    (hcl : cl ∈ mergeClause l0 l1) :
    cl.length ≤ l0.length + l1.length ∧
      (cl.map Prod.fst).Nodup ∧
      ∀ lit ∈ cl, lit ∈ l0 ∨ lit ∈ l1 := by
  rw [mergeClause_eq] at hcl
  split_ifs at hcl with hc
  · simp at hcl
  · simp only [List.mem_singleton] at hcl; subst hcl
    let f := fun b : ℕ × Bool => !(l0.any fun a => decide (a.1 = b.1))
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add_left (List.length_filter_le _ _) _
    · rw [List.map_append, List.nodup_append]
      refine ⟨h0, ?_, ?_⟩
      · exact (List.Sublist.map Prod.fst (List.filter_sublist (l := l1) (p := f))).nodup h1
      · intro x hx0 y hy1 hEq
        subst hEq
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx0
        obtain ⟨b, hb, hba⟩ := List.mem_map.1 hy1
        have hfb : f b = true := (List.mem_filter.1 hb).2
        dsimp only [f] at hfb
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hfb
        exact hfb a ha hba.symm
    · intro lit hlit
      rcases List.mem_append.1 hlit with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_filter.1 h).1

private theorem mergeClause_sat_iff {l0 l1 : List (ℕ × Bool)} {P : ℕ × Bool → Prop}
    (hFunc : ∀ e b1 b2, P (e, b1) → P (e, b2) → b1 = b2) :
    (∃ cl ∈ mergeClause l0 l1, ∀ lit ∈ cl, P lit) ↔
      (∀ lit ∈ l0, P lit) ∧ (∀ lit ∈ l1, P lit) := by
  rw [mergeClause_eq]
  constructor
  · rintro ⟨cl, hcl, hsat⟩
    split_ifs at hcl with hc
    · simp at hcl
    · simp only [List.mem_singleton] at hcl; subst hcl
      have hNoContra : ∀ a ∈ l0, ∀ b ∈ l1, a.1 = b.1 → a.2 = b.2 := by
        intro a ha b hb h1
        by_contra h2
        apply hc
        rw [List.any_eq_true]
        refine ⟨a, ha, List.any_eq_true.2 ⟨b, hb, ?_⟩⟩
        simp [h1, h2]
      refine ⟨fun a ha => hsat a (List.mem_append_left _ ha), fun b hb => ?_⟩
      by_cases hex : ∃ a ∈ l0, a.1 = b.1
      · obtain ⟨a, ha, h1⟩ := hex
        have h2 := hNoContra a ha b hb h1
        have hEq : b = a := Prod.ext h1.symm h2.symm
        rw [hEq]; exact hsat a (List.mem_append_left _ ha)
      · refine hsat b (List.mem_append_right _ (List.mem_filter.2 ⟨hb, ?_⟩))
        simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
        intro a ha h1; exact hex ⟨a, ha, h1⟩
  · rintro ⟨h0, h1⟩
    have hnc : (l0.any fun a => l1.any fun b => decide (a.1 = b.1) && !(decide (a.2 = b.2))) =
        false := by
      rw [List.any_eq_false]
      intro a ha
      rw [Bool.not_eq_true, List.any_eq_false]
      intro b hb
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        not_and, not_not]
      intro h12
      exact hFunc a.1 a.2 b.2 (h0 a ha) (by rw [h12]; exact h1 b hb)
    rw [ite_eq_right (by simp [hnc])]
    refine ⟨_, List.mem_singleton_self _, fun lit hlit => ?_⟩
    rcases List.mem_append.1 hlit with h | h
    · exact h0 lit h
    · exact h1 lit (List.mem_filter.1 h).1

/-- `vertexEdgeClauses` produces at most `4` clauses. -/
theorem vertexEdgeClauses_length_le (g : AndOrGraph) (v e : ℕ) (d : Bool) :
    (vertexEdgeClauses g v e d).length ≤ 4 := by
  rw [vertexEdgeClauses_eq]
  rw [List.length_flatMap]
  have hle : ∀ x ∈ masks2.map (fun m =>
      (if (g.vertices.getD v ⟨[], 0⟩).minInflow ≤
          portLoopWeight g ((otherPorts (g.vertices.getD v ⟨[], 0⟩) e d).getD 0 ⟨⟨0, false⟩, 0⟩) +
          portLoopWeight g ((otherPorts (g.vertices.getD v ⟨[], 0⟩) e d).getD 1 ⟨⟨0, false⟩, 0⟩) +
          portSelWeight g m.1
            ((otherPorts (g.vertices.getD v ⟨[], 0⟩) e d).getD 0 ⟨⟨0, false⟩, 0⟩) +
          portSelWeight g m.2
            ((otherPorts (g.vertices.getD v ⟨[], 0⟩) e d).getD 1 ⟨⟨0, false⟩, 0⟩) then
        mergeClause
          (portLit g m.1 ((otherPorts (g.vertices.getD v ⟨[], 0⟩) e d).getD 0 ⟨⟨0, false⟩, 0⟩))
          (portLit g m.2 ((otherPorts (g.vertices.getD v ⟨[], 0⟩) e d).getD 1 ⟨⟨0, false⟩, 0⟩))
      else []).length), x ≤ 1 := by
    intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
    split_ifs
    · exact mergeClause_length_le _ _
    · simp
  have hsum := List.sum_le_length_nsmul _ 1 hle
  simp only [List.length_map, smul_eq_mul, mul_one, masks2_eq,
    List.length_cons, List.length_nil] at hsum
  exact hsum

/-- `edgeClauses` produces at most `16` clauses for any edge. -/
theorem edgeClauses_length_le (g : AndOrGraph) (e : ℕ) : (edgeClauses g e).length ≤ 16 := by
  rw [edgeClauses_eq]
  split_ifs
  · simp
  · rw [List.length_flatMap]
    have h0 := vertexEdgeClauses_length_le g (nclEndOfDir g e false) e false
    have h1 := vertexEdgeClauses_length_le g (nclEndOfDir g e true) e true
    have hle : ∀ x ∈ (vertexEdgeClauses g (nclEndOfDir g e false) e false).map
        (fun l0 => ((vertexEdgeClauses g (nclEndOfDir g e true) e true).flatMap
          (fun l1 => mergeClause l0 l1)).length),
        x ≤ 4 := by
      intro x hx
      obtain ⟨l0, _, rfl⟩ := List.mem_map.1 hx
      rw [List.length_flatMap]
      have hinner : ∀ y ∈ (vertexEdgeClauses g (nclEndOfDir g e true) e true).map
          (fun l1 => (mergeClause l0 l1).length), y ≤ 1 := by
        intro y hy
        obtain ⟨l1, _, rfl⟩ := List.mem_map.1 hy
        exact mergeClause_length_le l0 l1
      have hsum1 := List.sum_le_length_nsmul _ 1 hinner
      simp only [List.length_map, smul_eq_mul, mul_one] at hsum1
      exact hsum1.trans h1
    have hsum := List.sum_le_length_nsmul _ 4 hle
    simp only [List.length_map, smul_eq_mul] at hsum
    have h16 : (vertexEdgeClauses g (nclEndOfDir g e false) e false).length * 4 ≤ 4 * 4 :=
      Nat.mul_le_mul_right 4 h0
    have hfin := hsum.trans h16
    simpa only [List.length_map] using hfin

/-- Helper: in a valid `AndOrGraph`, removing port `(e, d)` from its unique host vertex `v_d`
(when `e` is non-loop) leaves exactly `2` ports `[r0, r1]` such that `[p0, p1, p2]` is a
permutation of `[⟨⟨e, d⟩, w⟩, r0, r1]` and neither `r0` nor `r1` has edge `e`. -/
private theorem otherPorts_nonLoop_decomp {g : AndOrGraph} (hv : g.Valid) {e : ℕ}
    (he : e < g.edgeCount) (hNL : nclIsLoop g e = false) (d : Bool) :
    let v := nclEndOfDir g e d
    ∃ (hvlt : v < g.vertices.length) (w : ℕ) (r0 r1 : WeightedPort ℕ),
      otherPorts g.vertices[v] e d = [r0, r1] ∧
      g.vertices[v].ports.Perm [⟨⟨e, d⟩, w⟩, r0, r1] ∧
      r0.port.edge ≠ e ∧ r1.port.edge ≠ e ∧
      r0.port.edge < g.edgeCount ∧ r1.port.edge < g.edgeCount := by
  dsimp only
  obtain ⟨hvlt, w, hmem, huniq⟩ := nclEndOfDir_spec hv he d
  have hMap : g.vertices[nclEndOfDir g e d] = (g.graph ⟨nclEndOfDir g e d, hvlt⟩).map Fin.val := by
    have := congrFun (AndOrGraph.graph_map_val g hv.1) ⟨nclEndOfDir g e d, hvlt⟩
    simpa [ConstraintGraph.map] using this.symm
  have hLen3 : g.vertices[nclEndOfDir g e d].ports.length = 3 := by
    rw [hMap, Vertex.map]; simp [(hv.2.1 ⟨nclEndOfDir g e d, hvlt⟩).shape.1]
  have hneEnd : nclEndOfDir g e false ≠ nclEndOfDir g e true := by
    intro hEq; simp [nclIsLoop_eq, hEq] at hNL
  -- No port in `g.vertices[v].ports` can have `(e, !d)` because `e` is not a self-loop.
  have hNoOpp : ∀ p ∈ g.vertices[nclEndOfDir g e d].ports, p.port ≠ ⟨e, !d⟩ := by
    intro p hp hEq
    obtain ⟨_, _, _, huOpp⟩ := nclEndOfDir_spec hv he (!d)
    have hp' : (⟨⟨e, !d⟩, p.weight⟩ : WeightedPort ℕ) ∈ g.vertices[nclEndOfDir g e d].ports := by
      cases p with | mk port wt =>
        dsimp only at hEq; subst hEq; exact hp
    have hSame := (huOpp ⟨nclEndOfDir g e d, hvlt⟩ p.weight hp').1
    cases d
    · simp only [Bool.not_false] at hSame; exact hneEnd hSame
    · simp only [Bool.not_true] at hSame; exact hneEnd hSame.symm
  -- Also `(e, d)` occurs at most once in `g.vertices[v].ports` (from `WellFormed` multiset).
  have hCount1 : (g.vertices[nclEndOfDir g e d].ports.countP
      fun p => decide (p.port.edge = e) && decide (p.port.dir = d)) = 1 := by
    obtain ⟨hBnd, _, weight, hMult⟩ := hv
    have hMapP := AndOrGraph.graph_portMultiset g hBnd
    have hPred : ∀ p : WeightedPort ℕ,
        (decide (p.port.edge = e) && decide (p.port.dir = d)) = decide (p.port = ⟨e, d⟩) := by
      intro ⟨⟨pe, pd⟩, _⟩; simp [Port.mk.injEq]
    simp_rw [hPred]
    have hpos : 1 ≤ g.vertices[nclEndOfDir g e d].ports.countP fun p => decide (p.port = ⟨e, d⟩) :=
      List.countP_pos_iff.2 ⟨_, hmem, by simp⟩
    have hAllSum : (∑ i : Fin g.vertices.length,
        (g.vertices[i.val].ports.countP fun p => decide (p.port = ⟨e, d⟩))) = 1 := by
      have h1 : ∀ i : Fin g.vertices.length,
          (g.vertices[i.val].ports.countP fun p => decide (p.port = ⟨e, d⟩)) =
            ((↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ)).filter
              fun p => p.port = ⟨e, d⟩).card := fun i => by
        rw [Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
      simp_rw [h1]
      have hSumV : (∑ i : Fin g.vertices.length,
          (↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ))) =
          Multiset.map (WeightedPort.map Fin.val) g.graph.portMultiset := by
        rw [hMapP, ← ConstraintGraph.portMultiset_get]; rfl
      let F : Multiset (WeightedPort ℕ) →+ Multiset (WeightedPort ℕ) :=
        { toFun := Multiset.filter fun p => p.port = ⟨e, d⟩
          map_zero' := Multiset.filter_zero _
          map_add' := Multiset.filter_add _ }
      have h2 : (∑ i : Fin g.vertices.length,
          ((↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ)).filter
            fun p => p.port = ⟨e, d⟩)) = {⟨⟨e, d⟩, weight ⟨e, he⟩⟩} := by
        have hF : (∑ i : Fin g.vertices.length,
            ((↑g.vertices[i.val].ports : Multiset (WeightedPort ℕ)).filter
              fun p => p.port = ⟨e, d⟩)) =
            F (Multiset.map (WeightedPort.map Fin.val) g.graph.portMultiset) := by
          rw [← hSumV, map_sum]; rfl
        rw [hF, hMult, ← Multiset.coe_mapAddMonoidHom, map_sum, map_sum]
        simp_rw [Multiset.coe_mapAddMonoidHom]
        have hterm (x : Fin g.edgeCount) :
            F (Multiset.map (WeightedPort.map Fin.val)
              ({⟨⟨x, false⟩, weight x⟩} + {⟨⟨x, true⟩, weight x⟩})) =
              if x = ⟨e, he⟩ then {⟨⟨e, d⟩, weight ⟨e, he⟩⟩} else 0 := by
          change Multiset.filter (fun p => p.port = ⟨e, d⟩)
              (Multiset.map (WeightedPort.map Fin.val)
                ({⟨⟨x, false⟩, weight x⟩} + {⟨⟨x, true⟩, weight x⟩})) = _
          rw [Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton,
            Multiset.filter_add, Multiset.filter_singleton, Multiset.filter_singleton]
          simp only [WeightedPort.map, Port.map, Port.mk.injEq]
          by_cases hxe : x = ⟨e, he⟩
          · subst hxe; cases d <;> simp
          · have hne : x.val ≠ e := fun h => hxe (Fin.ext h)
            simp [hxe, hne]
        simp_rw [hterm]
        rw [Finset.sum_ite_eq']
        simp
      have := congrArg Multiset.card h2
      simpa [Multiset.card_sum] using this
    have hle :
        g.vertices[nclEndOfDir g e d].ports.countP (fun p => decide (p.port = ⟨e, d⟩)) ≤ 1 := by
      rw [← hAllSum]
      exact Finset.single_le_sum
        (f := fun i : Fin g.vertices.length =>
          g.vertices[i.val].ports.countP fun p => decide (p.port = ⟨e, d⟩))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨nclEndOfDir g e d, hvlt⟩)
    omega
  rcases hps : g.vertices[nclEndOfDir g e d].ports with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;>
    simp [hps] at hLen3
  rw [hps] at hmem hCount1 hNoOpp
  have hBndPort : ∀ p ∈ [a0, a1, a2], p.port.edge < g.edgeCount := fun p hp =>
    hv.1 _ (List.getElem_mem hvlt) p (by rw [hps]; exact hp)
  have hEqOfMatch : ∀ p ∈ [a0, a1, a2],
      (decide (p.port.edge = e) && decide (p.port.dir = d)) = true → p = ⟨⟨e, d⟩, w⟩ := by
    intro ⟨⟨pe, pd⟩, pw⟩ hp hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨hpe, hpd⟩
    have hp' : (⟨⟨e, d⟩, pw⟩ : WeightedPort ℕ) ∈ g.vertices[nclEndOfDir g e d].ports := by
      rw [hps, ← hpe, ← hpd]; exact hp
    have hw := (huniq ⟨nclEndOfDir g e d, hvlt⟩ pw hp').2
    rw [hpe, hpd, hw]
  have hNeEdge : ∀ p ∈ [a0, a1, a2],
      (decide (p.port.edge = e) && decide (p.port.dir = d)) = false → p.port.edge ≠ e := by
    intro ⟨⟨pe, pd⟩, pw⟩ hp hf hEq
    dsimp only at hf hEq
    rw [hEq] at hf
    cases d <;> cases pd
    · simp at hf
    · exact hNoOpp ⟨⟨pe, true⟩, pw⟩ hp (by simp [hEq])
    · exact hNoOpp ⟨⟨pe, false⟩, pw⟩ hp (by simp [hEq])
    · simp at hf
  simp only [List.countP_cons, List.countP_nil] at hCount1
  cases c0 : decide (a0.port.edge = e) && decide (a0.port.dir = d) <;>
    cases c1 : decide (a1.port.edge = e) && decide (a1.port.dir = d) <;>
    cases c2 : decide (a2.port.edge = e) && decide (a2.port.dir = d) <;>
    simp only [c0, c1, c2, ↓reduceIte, Bool.false_eq_true] at hCount1
  · omega
  · have ha2 := hEqOfMatch a2 (by simp) c2
    refine ⟨hvlt, w, a0, a1, ?_, ?_, hNeEdge a0 (by simp) c0, hNeEdge a1 (by simp) c1,
      hBndPort a0 (by simp), hBndPort a1 (by simp)⟩
    · rw [otherPorts_eq, hps]
      simp only [List.filter_cons, List.filter_nil, c0, c1, c2]; rfl
    · rw [hps, ← ha2]
      exact (List.Perm.cons a0 (List.Perm.swap a2 a1 [])).trans (List.Perm.swap a2 a0 [a1])
  · have ha1 := hEqOfMatch a1 (by simp) c1
    refine ⟨hvlt, w, a0, a2, ?_, ?_, hNeEdge a0 (by simp) c0, hNeEdge a2 (by simp) c2,
      hBndPort a0 (by simp), hBndPort a2 (by simp)⟩
    · rw [otherPorts_eq, hps]
      simp only [List.filter_cons, List.filter_nil, c0, c1, c2]; rfl
    · rw [hps, ← ha1]; exact List.Perm.swap a1 a0 [a2]
  · omega
  · have ha0 := hEqOfMatch a0 (by simp) c0
    refine ⟨hvlt, w, a1, a2, ?_, ?_, hNeEdge a1 (by simp) c1, hNeEdge a2 (by simp) c2,
      hBndPort a1 (by simp), hBndPort a2 (by simp)⟩
    · rw [otherPorts_eq, hps]
      simp only [List.filter_cons, List.filter_nil, c0, c1, c2]; rfl
    · rw [hps, ← ha0]
  · omega
  · omega
  · omega

/-- Every clause in `edgeClauses g e` has length `≤ 4`, pairwise distinct edge indices, and only
references non-loop edges `< edgeCount` distinct from `e`. -/
theorem edgeClauses_clause_props {g : AndOrGraph} (hv : g.Valid) {e : ℕ} (he : e < g.edgeCount)
    {cl : List (ℕ × Bool)} (hcl : cl ∈ edgeClauses g e) :
    cl.length ≤ 4 ∧ (cl.map Prod.fst).Nodup ∧
      ∀ lit ∈ cl, lit.1 < g.edgeCount ∧ lit.1 ≠ e ∧ nclIsLoop g lit.1 = false := by
  rw [edgeClauses_eq] at hcl
  split_ifs at hcl with hL
  · simp only [List.mem_singleton] at hcl; subst hcl; simp
  · have hNL : nclIsLoop g e = false := by cases h : nclIsLoop g e <;> simp_all
    have hVert (d : Bool) (c : List (ℕ × Bool))
        (hc : c ∈ vertexEdgeClauses g (nclEndOfDir g e d) e d) :
        c.length ≤ 2 ∧ (c.map Prod.fst).Nodup ∧
          ∀ lit ∈ c, lit.1 < g.edgeCount ∧ lit.1 ≠ e ∧ nclIsLoop g lit.1 = false := by
      obtain ⟨hvlt, _, r0, r1, hRem, _, hne0, hne1, hlt0, hlt1⟩ :=
        otherPorts_nonLoop_decomp hv he hNL d
      simp only [vertexEdgeClauses_eq, List.getD_eq_getElem _ _ hvlt, hRem] at hc
      obtain ⟨m, _, hcm⟩ := List.mem_flatMap.1 hc
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hcm
      split_ifs at hcm with hle
      · have hLitProp (sel : Bool) (p : WeightedPort ℕ) (hlt : p.port.edge < g.edgeCount)
            (hne : p.port.edge ≠ e) :
            (portLit g sel p).length ≤ 1 ∧ ((portLit g sel p).map Prod.fst).Nodup ∧
              ∀ lit ∈ portLit g sel p,
                lit.1 < g.edgeCount ∧ lit.1 ≠ e ∧ nclIsLoop g lit.1 = false := by
          rw [portLit_eq]
          split_ifs with hs
          · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
            refine ⟨by simp, by simp, fun lit hlit => ?_⟩
            simp only [List.mem_singleton] at hlit; subst hlit
            exact ⟨hlt, hne, hs.2⟩
          · simp
        obtain ⟨hl0, hnd0, hp0⟩ := hLitProp m.1 r0 hlt0 hne0
        obtain ⟨hl1, hnd1, hp1⟩ := hLitProp m.2 r1 hlt1 hne1
        obtain ⟨hmLen, hmNd, hmSub⟩ := mergeClause_mem_props hnd0 hnd1 hcm
        refine ⟨by omega, hmNd, fun lit hlit => ?_⟩
        rcases hmSub lit hlit with h | h
        · exact hp0 lit h
        · exact hp1 lit h
      · simp at hcm
    obtain ⟨l0, hl0, hcl1⟩ := List.mem_flatMap.1 hcl
    obtain ⟨l1, hl1, hcl2⟩ := List.mem_flatMap.1 hcl1
    obtain ⟨hlen0, hnd0, hprop0⟩ := hVert false l0 hl0
    obtain ⟨hlen1, hnd1, hprop1⟩ := hVert true l1 hl1
    obtain ⟨hmLen, hmNd, hmSub⟩ := mergeClause_mem_props hnd0 hnd1 hcl2
    refine ⟨by omega, hmNd, fun lit hlit => ?_⟩
    rcases hmSub lit hlit with h | h
    · exact hprop0 lit h
    · exact hprop1 lit h

/-- Helper: vertex `v_d = nclEndOfDir g e d` is satisfied without port `(e, d)` under config `s`
iff some clause in `vertexEdgeClauses g v_d e d` is satisfied by `s`. -/
private theorem vertexEdgeClauses_iff {g : AndOrGraph} (hv : g.Valid) {e : ℕ}
    (he : e < g.edgeCount) (hNL : nclIsLoop g e = false) (d : Bool)
    (s : Fin g.edgeCount → Bool) :
    let v := nclEndOfDir g e d
    let hvlt := (nclEndOfDir_spec hv he d).choose
    ((g.graph ⟨v, hvlt⟩).minInflow ≤ (g.graph ⟨v, hvlt⟩).inflow
      (Function.update s ⟨e, he⟩ (!d))) ↔
      ∃ c ∈ vertexEdgeClauses g v e d,
        ∀ lit ∈ c, ∃ h : lit.1 < g.edgeCount, s ⟨lit.1, h⟩ = lit.2 := by
  dsimp only
  obtain ⟨hvlt, w, r0, r1, hRem, hPerm, hne0, hne1, hlt0, hlt1⟩ :=
    otherPorts_nonLoop_decomp hv he hNL d
  let v : Fin g.vertices.length := ⟨nclEndOfDir g e d, hvlt⟩
  let s' : Fin g.edgeCount → Bool := Function.update s ⟨e, he⟩ (!d)
  let sel (c : Fin g.edgeCount → Bool) (p : WeightedPort ℕ) : Bool :=
    if h : p.port.edge < g.edgeCount then decide (c ⟨p.port.edge, h⟩ = p.port.dir) else false
  -- Compute `(g.graph v).inflow s'` via `ncl_inflow_eq_decomp` and the permutation `hPerm`.
  have hInflow : (g.graph v).inflow s' =
      portLoopWeight g r0 + portLoopWeight g r1 +
      portSelWeight g (sel s r0) r0 + portSelWeight g (sel s r1) r1 := by
    have hdec := ncl_inflow_eq_decomp hv v s'
    dsimp only at hdec
    have hLen3 : g.vertices[v.val].ports.length = 3 := by
      simpa using hPerm.length_eq
    rcases hps : g.vertices[v.val].ports with _ | ⟨q0, _ | ⟨q1, _ | ⟨q2, _ | _⟩⟩⟩ <;>
      simp [hps] at hLen3
    rw [hps] at hdec hPerm
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hdec
    have hSumPerm (f : WeightedPort ℕ → ℕ) :
        f q0 + f q1 + f q2 = f ⟨⟨e, d⟩, w⟩ + f r0 + f r1 := by
      have h := (hPerm.map f).sum_eq
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h
      omega
    have hLoopE : portLoopWeight g ⟨⟨e, d⟩, w⟩ = 0 := by simp [portLoopWeight_eq, hNL]
    have hSelE : portSelWeight g (sel s' ⟨⟨e, d⟩, w⟩) ⟨⟨e, d⟩, w⟩ = 0 := by
      simp [portSelWeight_eq, sel, he, s', Function.update_self]
    have hSelSame (p : WeightedPort ℕ) (hne : p.port.edge ≠ e) :
        sel s' p = sel s p := by
      dsimp only [sel]
      by_cases hlt : p.port.edge < g.edgeCount
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        have hneF : (⟨p.port.edge, hlt⟩ : Fin g.edgeCount) ≠ ⟨e, he⟩ :=
          fun h => hne (congrArg Fin.val h)
        simp [s', Function.update_of_ne hneF]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
    have hL := hSumPerm (portLoopWeight g)
    have hS := hSumPerm (fun p => portSelWeight g (sel s' p) p)
    have hdec' : (g.graph v).inflow s' =
        portLoopWeight g q0 + portLoopWeight g q1 + portLoopWeight g q2 +
        portSelWeight g (sel s' q0) q0 + portSelWeight g (sel s' q1) q1 +
        portSelWeight g (sel s' q2) q2 := hdec
    rw [hdec', hL, Nat.add_assoc, Nat.add_assoc]
    have hS' : portSelWeight g (sel s' q0) q0 + portSelWeight g (sel s' q1) q1 +
        portSelWeight g (sel s' q2) q2 =
        portSelWeight g (sel s r0) r0 + portSelWeight g (sel s r1) r1 := by
      rw [hS, hSelE, hSelSame r0 hne0, hSelSame r1 hne1, Nat.zero_add]
    omega
  have hMinEq : (g.graph v).minInflow = g.vertices[v.val].minInflow := by
    have hMap : g.vertices[v.val] = (g.graph v).map Fin.val := by
      have := congrFun (AndOrGraph.graph_map_val g hv.1) v
      simpa [ConstraintGraph.map] using this.symm
    change (g.graph v).minInflow = g.vertices[v.val].minInflow
    rw [hMap]; rfl
  change (g.graph v).minInflow ≤ (g.graph v).inflow s' ↔ _
  rw [hInflow, hMinEq]
  simp only [vertexEdgeClauses_eq, List.getD_eq_getElem _ _ hvlt, hRem,
    List.getD_cons_zero, List.getD_cons_succ]
  have hFunc : ∀ (e' : ℕ) (b1 b2 : Bool),
      (∃ h : e' < g.edgeCount, s ⟨e', h⟩ = b1) →
      (∃ h : e' < g.edgeCount, s ⟨e', h⟩ = b2) → b1 = b2 := by
    rintro e' b1 b2 ⟨h1, rfl⟩ ⟨_, rfl⟩; rfl
  constructor
  · intro hle
    let m : Bool × Bool := (sel s r0, sel s r1)
    have hmMem : m ∈ masks2 := by
      cases hs0 : sel s r0 <;> cases hs1 : sel s r1 <;> simp [m, masks2_eq, hs0, hs1]
    have hOk (p : WeightedPort ℕ) (hlt : p.port.edge < g.edgeCount) (lit : ℕ × Bool)
        (h : lit ∈ portLit g (sel s p) p) :
        ∃ h' : lit.1 < g.edgeCount, s ⟨lit.1, h'⟩ = lit.2 := by
      rw [portLit_eq] at h
      split_ifs at h with hc
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        simp only [List.mem_singleton] at h; subst h
        have hsel : sel s p = true := hc.1
        dsimp only [sel] at hsel
        rw [dite_eq_left hlt, decide_eq_true_eq] at hsel
        exact ⟨hlt, hsel⟩
      · simp at h
    obtain ⟨cl, hclMem, hclSat⟩ := (mergeClause_sat_iff (P := fun lit =>
      ∃ h : lit.1 < g.edgeCount, s ⟨lit.1, h⟩ = lit.2) hFunc).2
        ⟨hOk r0 hlt0, hOk r1 hlt1⟩
    refine ⟨cl, List.mem_flatMap.2 ⟨m, hmMem, ?_⟩, hclSat⟩
    dsimp only [m]
    rw [ite_eq_left hle]
    exact hclMem
  · rintro ⟨c, hc, hsat⟩
    obtain ⟨m, _, hcm⟩ := List.mem_flatMap.1 hc
    split_ifs at hcm with hle
    · obtain ⟨hsat0, hsat1⟩ := (mergeClause_sat_iff (P := fun lit =>
          ∃ h : lit.1 < g.edgeCount, s ⟨lit.1, h⟩ = lit.2) hFunc).1 ⟨c, hcm, hsat⟩
      have hLe (b : Bool) (p : WeightedPort ℕ) (hlt : p.port.edge < g.edgeCount)
          (hsub : ∀ lit ∈ portLit g b p, ∃ h' : lit.1 < g.edgeCount, s ⟨lit.1, h'⟩ = lit.2) :
          portSelWeight g b p ≤ portSelWeight g (sel s p) p := by
        simp_rw [portSelWeight_eq]
        by_cases hcond : b = true ∧ nclIsLoop g p.port.edge = false
        · obtain ⟨rfl, hNLp⟩ := hcond
          have hin : (p.port.edge, p.port.dir) ∈ portLit g true p := by
            rw [portLit_eq, hNLp]; simp
          obtain ⟨_, hEq⟩ := hsub _ hin
          have hselT : sel s p = true := by
            dsimp only [sel]; rw [dite_eq_left hlt, decide_eq_true_eq]; exact hEq
          rw [hselT, hNLp]
        · have hbf : (b && !nclIsLoop g p.port.edge) = false := by
            cases hb : b <;> cases hl : nclIsLoop g p.port.edge <;> simp_all
          rw [hbf]; simp
      have h0 := hLe m.1 r0 hlt0 hsat0
      have h1 := hLe m.2 r1 hlt1 hsat1
      dsimp only [v]
      omega
    · simp at hcm

/-- Exact equivalence: from a legal NCL configuration `s`, reversing edge `e` yields a legal
configuration iff some clause in `edgeClauses g e` is satisfied by `s`. -/
theorem edgeClauses_iff {g : AndOrGraph} (hv : g.Valid) {s : Fin g.edgeCount → Bool}
    (hLeg : g.graph.Legal s) (e : Fin g.edgeCount) :
    g.graph.Legal (reverse s e) ↔
      ∃ cl ∈ edgeClauses g e.val,
        ∀ lit ∈ cl, ∃ h : lit.1 < g.edgeCount, s ⟨lit.1, h⟩ = lit.2 := by
  rw [edgeClauses_eq]
  by_cases hLoop : nclIsLoop g e.val = true
  · rw [ite_eq_left hLoop]
    have hLegRev : g.graph.Legal (reverse s e) := by
      intro v
      have hSame : (g.graph v).inflow (reverse s e) = (g.graph v).inflow s := by
        rw [ncl_inflow_eq_decomp hv v, ncl_inflow_eq_decomp hv v]
        have hP (p : WeightedPort ℕ) :
            portSelWeight g (if h : p.port.edge < g.edgeCount then
              decide (reverse s e ⟨p.port.edge, h⟩ = p.port.dir) else false) p =
            portSelWeight g (if h : p.port.edge < g.edgeCount then
              decide (s ⟨p.port.edge, h⟩ = p.port.dir) else false) p := by
          by_cases hpe : p.port.edge = e.val
          · simp [portSelWeight_eq, hpe, hLoop]
          · simp only [portSelWeight_eq]
            by_cases hlt : p.port.edge < g.edgeCount
            · have hne : (⟨p.port.edge, hlt⟩ : Fin g.edgeCount) ≠ e :=
                fun h => hpe (congrArg Fin.val h)
              simp [hlt, reverse, Function.update_of_ne hne]
            · simp [hlt]
        rw [hP, hP, hP]
      change (g.graph v).minInflow ≤ _; rw [hSame]; exact hLeg v
    exact ⟨fun _ => ⟨[], by simp, by simp⟩, fun _ => hLegRev⟩
  · have hNL : nclIsLoop g e.val = false := by cases h : nclIsLoop g e.val <;> simp_all
    rw [ite_eq_right hLoop]
    have h0 := vertexEdgeClauses_iff hv e.isLt hNL false s
    have h1 := vertexEdgeClauses_iff hv e.isLt hNL true s
    dsimp only at h0 h1
    let v0 : Fin g.vertices.length :=
      ⟨nclEndOfDir g e.val false, (nclEndOfDir_spec hv e.isLt false).choose⟩
    let v1 : Fin g.vertices.length :=
      ⟨nclEndOfDir g e.val true, (nclEndOfDir_spec hv e.isLt true).choose⟩
    -- Non-endpoint vertices have unchanged inflow under `reverse s e`.
    have hOther (v : Fin g.vertices.length) (hne0 : v ≠ v0) (hne1 : v ≠ v1) :
        (g.graph v).inflow (reverse s e) = (g.graph v).inflow s := by
      rw [ncl_inflow_eq_decomp hv v, ncl_inflow_eq_decomp hv v]
      have hP (k : ℕ) (hk : k < 3) :
          let p := g.vertices[v.val].ports.getD k ⟨⟨0, false⟩, 0⟩
          portSelWeight g (if h : p.port.edge < g.edgeCount then
            decide (reverse s e ⟨p.port.edge, h⟩ = p.port.dir) else false) p =
          portSelWeight g (if h : p.port.edge < g.edgeCount then
            decide (s ⟨p.port.edge, h⟩ = p.port.dir) else false) p := by
        intro p
        have hLen3 : g.vertices[v.val].ports.length = 3 := by
          have hMap : g.vertices[v.val] = (g.graph v).map Fin.val := by
            have := congrFun (AndOrGraph.graph_map_val g hv.1) v
            simpa [ConstraintGraph.map] using this.symm
          rw [hMap, Vertex.map]; simp [(hv.2.1 v).shape.1]
        have hpMem : p ∈ g.vertices[v.val].ports := by
          dsimp only [p]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        have hpeNe : p.port.edge ≠ e.val := by
          intro hEq
          obtain ⟨_, _, _, hu⟩ := nclEndOfDir_spec hv e.isLt p.port.dir
          have hp' :
              (⟨⟨e.val, p.port.dir⟩, p.weight⟩ : WeightedPort ℕ) ∈ g.vertices[v.val].ports := by
            have hEqP : (⟨⟨e.val, p.port.dir⟩, p.weight⟩ : WeightedPort ℕ) = p := by
              rw [← hEq]
            exact hEqP ▸ hpMem
          have hvEq := (hu v p.weight hp').1
          cases hd : p.port.dir
          · exact hne0 (Fin.ext (by rw [hvEq, hd]))
          · exact hne1 (Fin.ext (by rw [hvEq, hd]))
        simp only [portSelWeight_eq]
        by_cases hlt : p.port.edge < g.edgeCount
        · have hne : (⟨p.port.edge, hlt⟩ : Fin g.edgeCount) ≠ e :=
            fun h => hpeNe (congrArg Fin.val h)
          simp [hlt, reverse, Function.update_of_ne hne]
        · simp [hlt]
      have hp0 := hP 0 (by omega)
      have hp1 := hP 1 (by omega)
      have hp2 := hP 2 (by omega)
      dsimp only at hp0 hp1 hp2
      rw [hp0, hp1, hp2]
    -- Reversing `e` toward `v_d` never decreases `v_d`'s inflow.
    have hGain (d : Bool) (hsd : s e = !d) :
        (g.graph ⟨nclEndOfDir g e.val d, (nclEndOfDir_spec hv e.isLt d).choose⟩).inflow s ≤
        (g.graph ⟨nclEndOfDir g e.val d, (nclEndOfDir_spec hv e.isLt d).choose⟩).inflow
          (reverse s e) := by
      let vd : Fin g.vertices.length :=
        ⟨nclEndOfDir g e.val d, (nclEndOfDir_spec hv e.isLt d).choose⟩
      rw [ncl_inflow_eq_decomp hv vd, ncl_inflow_eq_decomp hv vd]
      have hP (k : ℕ) (hk : k < 3) :
          let p := g.vertices[vd.val].ports.getD k ⟨⟨0, false⟩, 0⟩
          portSelWeight g (if h : p.port.edge < g.edgeCount then
            decide (s ⟨p.port.edge, h⟩ = p.port.dir) else false) p ≤
          portSelWeight g (if h : p.port.edge < g.edgeCount then
            decide (reverse s e ⟨p.port.edge, h⟩ = p.port.dir) else false) p := by
        intro p
        by_cases hpe : p.port.edge = e.val
        · have hLen3 : g.vertices[vd.val].ports.length = 3 := by
            have hMap : g.vertices[vd.val] = (g.graph vd).map Fin.val := by
              have := congrFun (AndOrGraph.graph_map_val g hv.1) vd
              simpa [ConstraintGraph.map] using this.symm
            rw [hMap, Vertex.map]; simp [(hv.2.1 vd).shape.1]
          have hpMem : p ∈ g.vertices[vd.val].ports := by
            dsimp only [p]; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
          have hpd : p.port.dir = d := by
            by_contra hneD
            have hpd' : p.port.dir = !d := by cases hd : d <;> cases hpd'' : p.port.dir <;> simp_all
            obtain ⟨_, _, _, hu⟩ := nclEndOfDir_spec hv e.isLt (!d)
            have hp' : (⟨⟨e.val, !d⟩, p.weight⟩ : WeightedPort ℕ) ∈ g.vertices[vd.val].ports := by
              have hEqP : (⟨⟨e.val, !d⟩, p.weight⟩ : WeightedPort ℕ) = p := by
                rw [← hpe, ← hpd']
              exact hEqP ▸ hpMem
            have hSame := (hu vd p.weight hp').1
            have hneEnd : nclEndOfDir g e.val false ≠ nclEndOfDir g e.val true := by
              intro hEq; simp [nclIsLoop_eq, hEq] at hNL
            dsimp only [vd] at hSame
            cases d
            · exact hneEnd hSame
            · exact hneEnd hSame.symm
          have hlt : p.port.edge < g.edgeCount := hpe ▸ e.isLt
          have hFeq : (⟨p.port.edge, hlt⟩ : Fin g.edgeCount) = e := Fin.ext hpe
          simp only [portSelWeight_eq, hlt, ↓reduceDIte, hFeq, hpd, hsd, reverse,
            Function.update_self, Bool.not_not]
          cases d <;> simp [hpe, hNL]
        · simp only [portSelWeight_eq]
          by_cases hlt : p.port.edge < g.edgeCount
          · have hne : (⟨p.port.edge, hlt⟩ : Fin g.edgeCount) ≠ e :=
              fun h => hpe (congrArg Fin.val h)
            simp [hlt, reverse, Function.update_of_ne hne]
          · simp [hlt]
      have hp0 := hP 0 (by omega)
      have hp1 := hP 1 (by omega)
      have hp2 := hP 2 (by omega)
      dsimp only [vd] at hp0 hp1 hp2 ⊢
      omega
    -- Rewrite the RHS Cartesian product as conjunction of `v0` and `v1` clause satisfaction.
    have hFunc : ∀ (e' : ℕ) (b1 b2 : Bool),
        (∃ h : e' < g.edgeCount, s ⟨e', h⟩ = b1) →
        (∃ h : e' < g.edgeCount, s ⟨e', h⟩ = b2) → b1 = b2 := by
      rintro e' b1 b2 ⟨h1, rfl⟩ ⟨_, rfl⟩; rfl
    have hCart : (∃ cl ∈ (vertexEdgeClauses g (nclEndOfDir g e.val false) e.val false).flatMap
          (fun l0 => (vertexEdgeClauses g (nclEndOfDir g e.val true) e.val true).flatMap
            (fun l1 => mergeClause l0 l1)),
          ∀ lit ∈ cl, ∃ h : lit.1 < g.edgeCount, s ⟨lit.1, h⟩ = lit.2) ↔
        (∃ c0 ∈ vertexEdgeClauses g (nclEndOfDir g e.val false) e.val false,
          ∀ lit ∈ c0, ∃ h : lit.1 < g.edgeCount, s ⟨lit.1, h⟩ = lit.2) ∧
        (∃ c1 ∈ vertexEdgeClauses g (nclEndOfDir g e.val true) e.val true,
          ∀ lit ∈ c1, ∃ h : lit.1 < g.edgeCount, s ⟨lit.1, h⟩ = lit.2) := by
      constructor
      · rintro ⟨cl, hcl, hsat⟩
        obtain ⟨l0, hl0, hcl1⟩ := List.mem_flatMap.1 hcl
        obtain ⟨l1, hl1, hcl2⟩ := List.mem_flatMap.1 hcl1
        obtain ⟨hs0, hs1⟩ := (mergeClause_sat_iff (P := fun lit =>
          ∃ h : lit.1 < g.edgeCount, s ⟨lit.1, h⟩ = lit.2) hFunc).1 ⟨cl, hcl2, hsat⟩
        exact ⟨⟨l0, hl0, hs0⟩, ⟨l1, hl1, hs1⟩⟩
      · rintro ⟨⟨l0, hl0, hs0⟩, ⟨l1, hl1, hs1⟩⟩
        obtain ⟨cl, hclMem, hclSat⟩ := (mergeClause_sat_iff (P := fun lit =>
          ∃ h : lit.1 < g.edgeCount, s ⟨lit.1, h⟩ = lit.2) hFunc).2 ⟨hs0, hs1⟩
        exact ⟨cl, List.mem_flatMap.2 ⟨l0, hl0, List.mem_flatMap.2 ⟨l1, hl1, hclMem⟩⟩, hclSat⟩
    rw [hCart, ← h0, ← h1]
    cases hs : s e
    · have hUpdT : Function.update s e (!false) = reverse s e := by
        unfold reverse; simp [hs]
      have hUpdF : Function.update s e (!true) = s := by
        funext j; by_cases hje : j = e
        · subst hje; simp [hs]
        · rw [Function.update_of_ne hje]
      rw [hUpdT, hUpdF]
      constructor
      · intro hLegR; exact ⟨hLegR v0, hLeg v1⟩
      · rintro ⟨hv0, _⟩ v
        by_cases hv0Eq : v = v0
        · exact hv0Eq ▸ hv0
        · by_cases hv1Eq : v = v1
          · exact hv1Eq ▸ (hLeg v1).trans (hGain true (by simp [hs]))
          · change (g.graph v).minInflow ≤ _; rw [hOther v hv0Eq hv1Eq]; exact hLeg v
    · have hUpdT : Function.update s e (!false) = s := by
        funext j; by_cases hje : j = e
        · subst hje; simp [hs]
        · rw [Function.update_of_ne hje]
      have hUpdF : Function.update s e (!true) = reverse s e := by
        unfold reverse; simp [hs]
      rw [hUpdT, hUpdF]
      constructor
      · intro hLegR; exact ⟨hLeg v0, hLegR v1⟩
      · rintro ⟨_, hv1⟩ v
        by_cases hv0Eq : v = v0
        · exact hv0Eq ▸ (hLeg v0).trans (hGain false (by simp [hs]))
        · by_cases hv1Eq : v = v1
          · exact hv1Eq ▸ hv1
          · change (g.graph v).minInflow ≤ _; rw [hOther v hv0Eq hv1Eq]; exact hLeg v

/-! ### Closed-Form Idle Matching, Validity, and Vertex Disjointness -/

/-- Closed-form permutation function corresponding to `pmrIdleMatching ne bits`. -/
@[expose] def pmrIdleFn (ne : ℕ) (s : Fin ne → Bool) (a : ℕ) : ℕ :=
  let L := pmrCycleLen ne
  if ha0 : a = 0 then 0
  else if h : a < 1 + ne * L then
    let e := (a - 1) / L
    let r := (a - 1) % L
    have he : e < ne := by
      have hL : 0 < L := by dsimp only [L]; rw [pmrCycleLen_eq]; omega
      have hmul : a - 1 < ne * L := by
        dsimp only [L] at h ⊢; omega
      exact (Nat.div_lt_iff_lt_mul hL).2 hmul
    if s ⟨e, he⟩ then pmrBase ne e + (if r + 1 < L then r + 1 else 0)
    else a
  else a

/-- Expansion lemma for `pmrIdleFn`. -/
theorem pmrIdleFn_eq (ne : ℕ) (s : Fin ne → Bool) (a : ℕ) :
    pmrIdleFn ne s a =
      let L := pmrCycleLen ne
      if ha0 : a = 0 then 0
      else if h : a < 1 + ne * L then
        let e := (a - 1) / L
        let r := (a - 1) % L
        have he : e < ne := by
          have hL : 0 < L := by dsimp only [L]; rw [pmrCycleLen_eq]; omega
          have hmul : a - 1 < ne * L := by
            dsimp only [L] at h ⊢; omega
          exact (Nat.div_lt_iff_lt_mul hL).2 hmul
        if s ⟨e, he⟩ then pmrBase ne e + (if r + 1 < L then r + 1 else 0)
        else a
      else a := rfl

/-- Length of `pmrIdleMatching ne bits`. -/
theorem pmrIdleMatching_length (ne : ℕ) (bits : List Bool) :
    (pmrIdleMatching ne bits).length = pmrNumVerts ne := by
  rw [pmrIdleMatching_eq, pmrNumVerts_eq]
  dsimp only
  rw [List.length_append, List.length_cons, List.length_flatMap, List.length_map, List.length_range]
  have hmap : ((List.range ne).map fun e =>
      ((List.range (pmrCycleLen ne)).map fun r =>
        if bits.getD e false then pmrBase ne e + if r + 1 < pmrCycleLen ne then r + 1 else 0
        else pmrBase ne e + r).length) = List.replicate ne (pmrCycleLen ne) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

/-- Helper: indexing into a uniform-length `flatMap` over `List.range n`. -/
private theorem flatMap_range_getElem_uniform {α : Type*} (n L : ℕ) (f : ℕ → List α)
    (hf : ∀ i < n, (f i).length = L) (k : ℕ) (hk : k < n * L) :
    ((List.range n).flatMap f)[k]'(by
      rw [List.length_flatMap]
      have : ((List.range n).map (fun i => (f i).length)) = List.replicate n L :=
        List.ext_getElem (by simp) fun i h1 _ => by simp [hf i (by simpa using h1)]
      rw [this, List.sum_replicate, smul_eq_mul]; exact hk) =
    (f (k / L))[k % L]'(by
      have hL : 0 < L := by
        rcases Nat.eq_zero_or_pos L with rfl | hpos
        · simp at hk
        · exact hpos
      rw [hf (k / L) ((Nat.div_lt_iff_lt_mul hL).2 hk)]
      exact Nat.mod_lt k hL) := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    have hL : 0 < L := by
      rcases Nat.eq_zero_or_pos L with rfl | hpos
      · simp at hk
      · exact hpos
    have hsplit : (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]
    have hlen : ((List.range n).flatMap f).length = n * L := by
      rw [List.length_flatMap]
      have : ((List.range n).map (fun i => (f i).length)) = List.replicate n L :=
        List.ext_getElem (by simp) fun i h1 _ => by simp [hf i (by simp at h1; omega)]
      rw [this, List.sum_replicate, smul_eq_mul]
    simp_rw [hsplit]
    by_cases hkn : k < n * L
    · rw [List.getElem_append_left (by omega)]
      exact ih (fun i hi => hf i (by omega)) k hkn
    · rw [List.getElem_append_right (by omega)]
      have hdiv : k / L = n := by
        have h1 : n ≤ k / L := (Nat.le_div_iff_mul_le hL).2 (by omega)
        have h2 : k / L < n + 1 := (Nat.div_lt_iff_lt_mul hL).2 hk
        omega
      have hmod : k - n * L = k % L := by
        have h := Nat.div_add_mod k L
        rw [hdiv] at h
        have hc : L * n = n * L := Nat.mul_comm L n
        omega
      simp only [hlen, hdiv, hmod]

/-- Pointwise evaluation of `pmrIdleMatching ne bits` equals `pmrIdleFn`. -/
theorem pmrIdleMatching_getElem (ne : ℕ) (bits : List Bool) (a : ℕ)
    (ha : a < (pmrIdleMatching ne bits).length) :
    (pmrIdleMatching ne bits)[a] = pmrIdleFn ne (fun e => bits.getD e.val false) a := by
  have haN : a < pmrNumVerts ne := pmrIdleMatching_length ne bits ▸ ha
  simp only [pmrIdleMatching_eq]; unfold pmrIdleFn
  dsimp only
  cases a with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    have hCycLen : ((List.range ne).flatMap fun e =>
        (List.range (pmrCycleLen ne)).map fun r =>
          if bits.getD e false then pmrBase ne e + if r + 1 < pmrCycleLen ne then r + 1 else 0
          else pmrBase ne e + r).length = ne * pmrCycleLen ne := by
      rw [List.length_flatMap]
      have : ((List.range ne).map fun e =>
          ((List.range (pmrCycleLen ne)).map fun r =>
            if bits.getD e false then pmrBase ne e + if r + 1 < pmrCycleLen ne then r + 1 else 0
            else pmrBase ne e + r).length) = List.replicate ne (pmrCycleLen ne) :=
        List.ext_getElem (by simp) fun i _ _ => by simp
      rw [this, List.sum_replicate, smul_eq_mul]
    simp only [List.cons_append, List.getElem_cons_succ]
    by_cases hk : k + 1 < 1 + ne * pmrCycleLen ne
    · rw [dite_eq_left hk, List.getElem_append_left (by omega)]
      rw [flatMap_range_getElem_uniform ne (pmrCycleLen ne)
        (fun e => (List.range (pmrCycleLen ne)).map fun r =>
          if bits.getD e false then pmrBase ne e + if r + 1 < pmrCycleLen ne then r + 1 else 0
          else pmrBase ne e + r)
        (fun _ _ => by simp) k (by omega)]
      simp only [List.getElem_map, List.getElem_range]
      have hL : 0 < pmrCycleLen ne := by rw [pmrCycleLen_eq]; omega
      have hdiv := Nat.div_add_mod k (pmrCycleLen ne)
      by_cases hdir : bits.getD (k / pmrCycleLen ne) false = true
      · change (if bits.getD (k / pmrCycleLen ne) false = true then _ else _) =
          if bits.getD (k / pmrCycleLen ne) false = true then _ else _
        rw [ite_eq_left hdir, ite_eq_left hdir]
      · change (if bits.getD (k / pmrCycleLen ne) false = true then _ else _) =
          if bits.getD (k / pmrCycleLen ne) false = true then _ else _
        rw [ite_eq_right hdir, ite_eq_right hdir]
        rw [pmrBase_eq]; rw [Nat.mul_comm] at hdiv; omega
    · rw [dite_eq_right hk, List.getElem_append_right (by omega)]
      simp only [hCycLen, List.getElem_map, List.getElem_range]
      omega

/-- Every vertex index `a < pmrNumVerts ne` lies in exactly one of the four disjoint zones:
`0`, cycle `C_e` (`1 ≤ a < 1 + ne * L`), guard `pmrGuard ne e ci`, or rotator `pmrRot ne e ci`. -/
theorem pmrCycleLen_pos (ne : ℕ) : 3 ≤ pmrCycleLen ne := by rw [pmrCycleLen_eq]; omega

theorem pmrBase_add_lt_numVerts {ne e r : ℕ} (he : e < ne) (hr : r < pmrCycleLen ne) :
    pmrBase ne e + r < pmrNumVerts ne := by
  rw [pmrBase_eq, pmrNumVerts_eq]
  have hmul : (e + 1) * pmrCycleLen ne ≤ ne * pmrCycleLen ne := Nat.mul_le_mul_right _ he
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

theorem pmrGuard_lt_numVerts {ne e ci : ℕ} (he : e < ne) (hci : ci < 16) :
    pmrGuard ne e ci < pmrNumVerts ne := by
  rw [pmrGuard_eq, pmrNumVerts_eq]; omega

theorem pmrRot_lt_numVerts {ne e ci : ℕ} (he : e < ne) (hci : ci < 16) :
    pmrRot ne e ci < pmrNumVerts ne := by
  rw [pmrRot_eq, pmrNumVerts_eq]; omega

theorem pmrLitPos_bounds {ne e ci k : ℕ} (he : e < ne) (hci : ci < 16) (hk : k < 4) :
    2 ≤ pmrLitPos e ci k ∧ pmrLitPos e ci k + 2 < pmrCycleLen ne := by
  rw [pmrLitPos_eq, pmrCycleLen_eq]; omega

theorem pmrBase_add_inj {ne e1 r1 e2 r2 : ℕ}
    (hr1 : r1 < pmrCycleLen ne) (hr2 : r2 < pmrCycleLen ne)
    (h : pmrBase ne e1 + r1 = pmrBase ne e2 + r2) : e1 = e2 ∧ r1 = r2 := by
  rw [pmrBase_eq, pmrBase_eq] at h
  have h1 : e1 * pmrCycleLen ne + r1 = e2 * pmrCycleLen ne + r2 := by omega
  have hL : 0 < pmrCycleLen ne := by rw [pmrCycleLen_eq]; omega
  have heq1 : (e1 * pmrCycleLen ne + r1) / pmrCycleLen ne = e1 := by
    rw [Nat.mul_comm e1, Nat.mul_add_div hL, Nat.div_eq_of_lt hr1, Nat.add_zero]
  have heq2 : (e2 * pmrCycleLen ne + r2) / pmrCycleLen ne = e2 := by
    rw [Nat.mul_comm e2, Nat.mul_add_div hL, Nat.div_eq_of_lt hr2, Nat.add_zero]
  have he : e1 = e2 := by rw [← heq1, h1, heq2]
  exact ⟨he, by subst he; omega⟩

theorem pmrGuard_inj {ne e1 ci1 e2 ci2 : ℕ} (h1 : ci1 < 16) (h2 : ci2 < 16)
    (h : pmrGuard ne e1 ci1 = pmrGuard ne e2 ci2) : e1 = e2 ∧ ci1 = ci2 := by
  simp_rw [pmrGuard_eq] at h; omega

theorem pmrRot_inj {ne e1 ci1 e2 ci2 : ℕ} (h1 : ci1 < 16) (h2 : ci2 < 16)
    (h : pmrRot ne e1 ci1 = pmrRot ne e2 ci2) : e1 = e2 ∧ ci1 = ci2 := by
  simp_rw [pmrRot_eq] at h; omega

theorem pmrLitPos_mod3 (e ci k : ℕ) : pmrLitPos e ci k % 3 = 2 := by
  rw [pmrLitPos_eq]; omega

theorem pmrLitPos_inj {e1 ci1 k1 e2 ci2 k2 : ℕ}
    (hc1 : ci1 < 16) (hc2 : ci2 < 16) (hk1 : k1 < 4) (hk2 : k2 < 4)
    (h : pmrLitPos e1 ci1 k1 = pmrLitPos e2 ci2 k2) : e1 = e2 ∧ ci1 = ci2 ∧ k1 = k2 := by
  simp_rw [pmrLitPos_eq] at h; omega

theorem pmrLitPos_near_inj {e1 ci1 k1 e2 ci2 k2 d1 d2 : ℕ}
    (hc1 : ci1 < 16) (hc2 : ci2 < 16) (hk1 : k1 < 4) (hk2 : k2 < 4)
    (hd1 : d1 ≤ 1) (hd2 : d2 ≤ 1)
    (h : pmrLitPos e1 ci1 k1 + d1 = pmrLitPos e2 ci2 k2 + d2) :
    e1 = e2 ∧ ci1 = ci2 ∧ k1 = k2 ∧ d1 = d2 := by
  simp_rw [pmrLitPos_eq] at h; omega

/-- Exact edge membership characterization for `buildPMRInst x`. -/
theorem mem_buildPMRInst_edges_iff (x : AndOrNCL.Instance) (a b : ℕ) :
    (a, b) ∈ (buildPMRInst x).edges ↔
      (a = 0 ∧ b = 0) ∨
      (∃ e < x.initial.length, a = 0 ∧ b = pmrBase x.initial.length e) ∨
      (∃ e < x.initial.length,
        (a = pmrBase x.initial.length e ∨
          a = pmrBase x.initial.length e + (pmrCycleLen x.initial.length - 1)) ∧ b = 0) ∨
      (∃ e < x.initial.length, ∃ r < pmrCycleLen x.initial.length,
        a = pmrBase x.initial.length e + r ∧
        (b = pmrBase x.initial.length e + r ∨
          b = pmrBase x.initial.length e +
            if r + 1 < pmrCycleLen x.initial.length then r + 1 else 0)) ∨
      (∃ e < x.initial.length, ∃ ci < 16,
        (a = pmrGuard x.initial.length e ci ∧ b = pmrGuard x.initial.length e ci) ∨
        (a = pmrRot x.initial.length e ci ∧ b = pmrRot x.initial.length e ci)) ∨
      (∃ e < x.initial.length, ∃ ci < (edgeClauses x.graph e).length, ci < 16 ∧
        ((∃ r < pmrCycleLen x.initial.length,
            a = pmrBase x.initial.length e + r ∧ b = pmrRot x.initial.length e ci) ∨
          (a, b) ∈ pmrChainEdges (pmrBase x.initial.length e) (pmrCycleLen x.initial.length)
            (pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])))) := by
  rw [buildPMRInst_eq]
  dsimp only
  rw [List.cons_append]
  simp only [List.mem_cons, Prod.mk.injEq, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨e, he, hcyc⟩ | ⟨e, he, ci, hci, hslot⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · rw [pmrCycleEdges_eq] at hcyc
      simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_range] at hcyc
      rcases hcyc with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨r, hr, hpair⟩
      · exact Or.inr (Or.inl ⟨e, he, rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨e, he, Or.inl rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨e, he, Or.inr rfl, rfl⟩))
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, r, hr, rfl, Or.inl rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, r, hr, rfl, Or.inr rfl⟩)))
    · rw [pmrClauseSlotEdges_eq] at hslot
      dsimp only at hslot
      split_ifs at hslot with hlt
      · simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at hslot
        rcases hslot with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hch) | ⟨r, hr, hrot⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, ci, hci, Or.inl ⟨rfl, rfl⟩⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, ci, hci, Or.inr ⟨rfl, rfl⟩⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, ci, hlt, hci, Or.inr hch⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨e, he, ci, hlt, hci, Or.inl ⟨r, hr, hrot.1.symm, hrot.2.symm⟩⟩))))
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hslot
        rcases hslot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, ci, hci, Or.inl ⟨rfl, rfl⟩⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, ci, hci, Or.inr ⟨rfl, rfl⟩⟩))))
  · rintro (⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩ | ⟨e, he, h1 | h1, rfl⟩ |
      ⟨e, he, r, hr, rfl, h2 | h2⟩ | ⟨e, he, ci, hci, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨e, he, ci, hlt, hci, ⟨r, hr, rfl, rfl⟩ | hch⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨e, he, by simp [pmrCycleEdges_eq]⟩)
    · exact Or.inr (Or.inl ⟨e, he, by simp [pmrCycleEdges_eq, h1]⟩)
    · exact Or.inr (Or.inl ⟨e, he, by simp [pmrCycleEdges_eq, h1]⟩)
    · refine Or.inr (Or.inl ⟨e, he, ?_⟩)
      rw [pmrCycleEdges_eq, List.mem_append]; right
      exact List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, by simp [h2]⟩
    · refine Or.inr (Or.inl ⟨e, he, ?_⟩)
      rw [pmrCycleEdges_eq, List.mem_append]; right
      exact List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, by simp [h2]⟩
    · refine Or.inr (Or.inr ⟨e, he, ci, hci, ?_⟩)
      rw [pmrClauseSlotEdges_eq]; dsimp only; split_ifs <;> simp
    · refine Or.inr (Or.inr ⟨e, he, ci, hci, ?_⟩)
      rw [pmrClauseSlotEdges_eq]; dsimp only; split_ifs <;> simp
    · refine Or.inr (Or.inr ⟨e, he, ci, hci, ?_⟩)
      rw [pmrClauseSlotEdges_eq]; dsimp only; rw [ite_eq_left hlt]
      rw [List.mem_append]; right
      exact List.mem_map.2 ⟨r, List.mem_range.2 hr, rfl⟩
    · refine Or.inr (Or.inr ⟨e, he, ci, hci, ?_⟩)
      rw [pmrClauseSlotEdges_eq]; dsimp only; rw [ite_eq_left hlt]
      rw [List.mem_append]; left; rw [List.mem_append]; right; exact hch

/-- `pmrIdleMatching` is a perfect matching of `buildPMRInst x` for any bit list `bits`. -/
theorem pmrIdleMatching_isPerfectMatching (x : AndOrNCL.Instance) (bits : List Bool) :
    (buildPMRInst x).IsPerfectMatching (pmrIdleMatching x.initial.length bits) := by
  let ne := x.initial.length
  let L := pmrCycleLen ne
  have hLen := pmrIdleMatching_length ne bits
  rw [PMRInstance.isPerfectMatching_iff, PMRInstance.perm_range_iff_length_and_forall_mem]
  refine ⟨⟨hLen, fun j hj => ?_⟩, fun i hi => ?_⟩
  · have hjN : j < pmrNumVerts ne := hj
    -- Construct the unique preimage `a < pmrNumVerts ne` such that `pmrIdleMatching[a] = j`.
    have hPre : ∃ a, ∃ ha : a < (pmrIdleMatching ne bits).length,
        (pmrIdleMatching ne bits)[a] = j := by
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨0, by rw [hLen, pmrNumVerts_eq]; omega, ?_⟩
        rw [pmrIdleMatching_getElem]; simp [pmrIdleFn]
      · by_cases hjC : j < 1 + ne * L
        · have hLpos : 0 < L := by dsimp only [L]; rw [pmrCycleLen_eq]; omega
          let e := (j - 1) / L
          let r := (j - 1) % L
          have he : e < ne := (Nat.div_lt_iff_lt_mul hLpos).2 (by omega)
          have hr : r < L := Nat.mod_lt _ hLpos
          have hjEq : j = pmrBase ne e + r := by
            rw [pmrBase_eq]; dsimp only [e, r, L]
            have h := Nat.div_add_mod (j - 1) (pmrCycleLen ne)
            have hmul : pmrCycleLen ne * ((j - 1) / pmrCycleLen ne) =
                ((j - 1) / pmrCycleLen ne) * pmrCycleLen ne := Nat.mul_comm _ _
            omega
          by_cases hdir : bits.getD e false = true
          · let rPrev := if r = 0 then L - 1 else r - 1
            have hrP : rPrev < L := by dsimp only [rPrev]; split_ifs <;> omega
            let a := pmrBase ne e + rPrev
            have haN : a < pmrNumVerts ne := pmrBase_add_lt_numVerts he hrP
            refine ⟨a, hLen ▸ haN, ?_⟩
            rw [pmrIdleMatching_getElem]
            have haPos : a ≠ 0 := by dsimp only [a]; rw [pmrBase_eq]; omega
            have haLt : a < 1 + ne * L := by
              dsimp only [a]; rw [pmrBase_eq]
              have hmul : (e + 1) * L ≤ ne * L := Nat.mul_le_mul_right _ he
              rw [Nat.add_mul, Nat.one_mul] at hmul
              dsimp only [L] at hmul hrP ⊢; omega
            unfold pmrIdleFn
            dsimp only
            rw [dite_eq_right haPos, dite_eq_left haLt]
            have hdiv : (a - 1) / pmrCycleLen ne = e := by
              dsimp only [a]; rw [pmrBase_eq]
              rw [show 1 + e * pmrCycleLen ne + rPrev - 1 = pmrCycleLen ne * e + rPrev by
                rw [Nat.mul_comm]; omega, Nat.mul_add_div hLpos, Nat.div_eq_of_lt hrP, Nat.add_zero]
            have hmod : (a - 1) % pmrCycleLen ne = rPrev := by
              dsimp only [a]; rw [pmrBase_eq]
              rw [show 1 + e * pmrCycleLen ne + rPrev - 1 = pmrCycleLen ne * e + rPrev by
                rw [Nat.mul_comm]; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hrP]
            change (if bits.getD ((a - 1) / pmrCycleLen ne) false = true then
              pmrBase ne ((a - 1) / pmrCycleLen ne) +
                (if (a - 1) % pmrCycleLen ne + 1 < pmrCycleLen ne then
                  (a - 1) % pmrCycleLen ne + 1 else 0) else a) = j
            rw [hdiv, hmod, ite_eq_left hdir, hjEq]
            dsimp only [rPrev]
            split_ifs <;> omega
          · refine ⟨j, hLen ▸ hjN, ?_⟩
            rw [pmrIdleMatching_getElem]
            unfold pmrIdleFn
            dsimp only
            rw [dite_eq_right hj0, dite_eq_left hjC]
            change (if bits.getD ((j - 1) / pmrCycleLen ne) false = true then _ else j) = j
            rw [ite_eq_right hdir]
        · refine ⟨j, hLen ▸ hjN, ?_⟩
          rw [pmrIdleMatching_getElem]
          unfold pmrIdleFn
          rw [dite_eq_right hj0, dite_eq_right hjC]
    obtain ⟨a, ha, rfl⟩ := hPre
    exact List.getElem_mem ha
  · rw [pmrIdleMatching_getElem ne bits i hi, mem_buildPMRInst_edges_iff]
    have hiN : i < pmrNumVerts ne := hLen ▸ hi
    unfold pmrIdleFn
    by_cases hi0 : i = 0
    · rw [dite_eq_left hi0]; exact Or.inl ⟨hi0, rfl⟩
    · rw [dite_eq_right hi0]
      by_cases hiC : i < 1 + ne * L
      · rw [dite_eq_left hiC]
        have hLpos : 0 < L := by dsimp only [L]; rw [pmrCycleLen_eq]; omega
        let e := (i - 1) / L
        let r := (i - 1) % L
        have he : e < ne := (Nat.div_lt_iff_lt_mul hLpos).2 (by omega)
        have hr : r < L := Nat.mod_lt _ hLpos
        have hiEq : i = pmrBase ne e + r := by
          rw [pmrBase_eq]; dsimp only [e, r, L]
          have h := Nat.div_add_mod (i - 1) (pmrCycleLen ne)
          have hmul : pmrCycleLen ne * ((i - 1) / pmrCycleLen ne) =
              ((i - 1) / pmrCycleLen ne) * pmrCycleLen ne := Nat.mul_comm _ _
          omega
        right; right; right; left
        refine ⟨e, he, r, hr, hiEq, ?_⟩
        by_cases hdir : bits.getD ((i - 1) / pmrCycleLen ne) false = true
        · change (if bits.getD ((i - 1) / pmrCycleLen ne) false = true then _ else _) = _ ∨
            (if bits.getD ((i - 1) / pmrCycleLen ne) false = true then _ else _) = _
          rw [ite_eq_left hdir]; exact Or.inr rfl
        · change (if bits.getD ((i - 1) / pmrCycleLen ne) false = true then _ else _) = _ ∨
            (if bits.getD ((i - 1) / pmrCycleLen ne) false = true then _ else _) = _
          rw [ite_eq_right hdir]; exact Or.inl hiEq
      · rw [dite_eq_right hiC]
        right; right; right; right; left
        by_cases hiG : i < 1 + ne * pmrCycleLen ne + 16 * ne
        · let t := i - (1 + ne * pmrCycleLen ne)
          have ht : t < 16 * ne := by dsimp only [t, L] at hiC ⊢; omega
          refine ⟨t / 16, by omega, t % 16, by omega, Or.inl ?_⟩
          have hiEq : i = pmrGuard ne (t / 16) (t % 16) := by
            rw [pmrGuard_eq]; dsimp only [t, L] at hiC ⊢; omega
          exact ⟨hiEq, hiEq⟩
        · let t := i - (1 + ne * pmrCycleLen ne + 16 * ne)
          have ht : t < 16 * ne := by
            rw [pmrNumVerts_eq] at hiN; dsimp only [t, L] at hiN ⊢; omega
          refine ⟨t / 16, by omega, t % 16, by omega, Or.inr ?_⟩
          have hiEq : i = pmrRot ne (t / 16) (t % 16) := by
            rw [pmrRot_eq]; dsimp only [t, L] at hiG ⊢; omega
          exact ⟨hiEq, hiEq⟩

/-- Structural validity of `buildPMRInst x` on any valid legal `AndOrNCL.Instance`. -/
theorem buildPMRInst_valid (x : AndOrNCL.Instance) (hx : checkNCLConfigInput x = true) :
    (buildPMRInst x).Valid := by
  obtain ⟨hv, hlen1, _, _, _⟩ := (checkNCLConfigInput_eq_true_iff x).1 hx
  refine ⟨fun ⟨a, b⟩ hab => ?_, pmrIdleMatching_isPerfectMatching x x.initial,
    pmrIdleMatching_isPerfectMatching x x.target⟩
  rw [mem_buildPMRInst_edges_iff] at hab
  change a < pmrNumVerts x.initial.length ∧ b < pmrNumVerts x.initial.length
  let ne := x.initial.length
  let L := pmrCycleLen ne
  have h0N : 0 < pmrNumVerts ne := by rw [pmrNumVerts_eq]; omega
  have hL3 := pmrCycleLen_pos ne
  rcases hab with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl | rfl, rfl⟩ |
      ⟨e, he, r, hr, rfl, rfl | rfl⟩ | ⟨e, he, ci, hci, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨e, he, ci, hlt, hci, ⟨r, hr, rfl, rfl⟩ | hch⟩
  · exact ⟨h0N, h0N⟩
  · exact ⟨h0N, by simpa using pmrBase_add_lt_numVerts he (show 0 < L by omega)⟩
  · exact ⟨by simpa using pmrBase_add_lt_numVerts he (show 0 < L by omega), h0N⟩
  · exact ⟨pmrBase_add_lt_numVerts he (show L - 1 < L by omega), h0N⟩
  · exact ⟨pmrBase_add_lt_numVerts he hr, pmrBase_add_lt_numVerts he hr⟩
  · exact ⟨pmrBase_add_lt_numVerts he hr,
      pmrBase_add_lt_numVerts he (by split_ifs <;> omega)⟩
  · exact ⟨pmrGuard_lt_numVerts he hci, pmrGuard_lt_numVerts he hci⟩
  · exact ⟨pmrRot_lt_numVerts he hci, pmrRot_lt_numVerts he hci⟩
  · exact ⟨pmrBase_add_lt_numVerts he hr, pmrRot_lt_numVerts he hci⟩
  · -- All vertices in `pmrClausePQs` are `< pmrNumVerts ne`.
    have heC : e < x.graph.edgeCount := by omega
    let cl := (edgeClauses x.graph e).getD ci []
    have hclMem : cl ∈ edgeClauses x.graph e := by
      dsimp only [cl]; rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    obtain ⟨hclLen, _, hclProp⟩ := edgeClauses_clause_props hv heC hclMem
    have hpqBnd : ∀ pq ∈ pmrClausePQs ne e ci cl,
        pq.1 < pmrNumVerts ne ∧ pq.2 < pmrNumVerts ne := by
      intro pq hpq
      rw [pmrClausePQs_eq] at hpq
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
        List.not_mem_nil, or_false] at hpq
      rcases hpq with (rfl | ⟨k, hk, rfl⟩) | rfl
      · exact ⟨pmrGuard_lt_numVerts he hci, pmrGuard_lt_numVerts he hci⟩
      · have hlitMem : cl.getD k (0, false) ∈ cl := by
          rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
        have hlitLt : (cl.getD k (0, false)).1 < ne := by
          have := (hclProp _ hlitMem).1; omega
        have hPosB := pmrLitPos_bounds (ne := ne) he hci (by omega : k < 4)
        refine ⟨pmrBase_add_lt_numVerts hlitLt (by omega), ?_⟩
        split_ifs
        · rw [Nat.add_assoc]; exact pmrBase_add_lt_numVerts hlitLt (by omega)
        · exact pmrBase_add_lt_numVerts hlitLt (by omega)
      · exact ⟨pmrRot_lt_numVerts he hci, pmrRot_lt_numVerts he hci⟩
    rw [pmrChainEdges_eq] at hch
    obtain ⟨r, hrZip, hrMem⟩ := List.mem_flatMap.1 hch
    have hr1 : r.1 ∈ 0 :: (pmrClausePQs ne e ci cl).map Prod.snd := List.of_mem_zip hrZip |>.1
    have hr2 : r.2 ∈ pmrClausePQs ne e ci cl := List.of_mem_zip hrZip |>.2
    have hr1Lt : r.1 < pmrNumVerts ne := by
      rcases List.mem_cons.1 hr1 with h | h
      · exact h ▸ h0N
      · obtain ⟨pq, hpq, hEq⟩ := List.mem_map.1 h; rw [← hEq]; exact (hpqBnd pq hpq).2
    have hr2Lt := hpqBnd r.2 hr2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrMem
    rcases hrMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hr2Lt.1, hr1Lt⟩
    · exact ⟨by simpa using pmrBase_add_lt_numVerts he (show 0 < L by omega), hr2Lt.2⟩
    · exact ⟨pmrBase_add_lt_numVerts he (show L - 1 < L by omega), hr2Lt.2⟩

end Papers.arxiv_2410_14421
