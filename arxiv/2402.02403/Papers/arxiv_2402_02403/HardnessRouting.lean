module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.HardnessRoutingGadget
public import Papers.arxiv_2402_02403.HardnessRoutingForward

import CslibFrontier.Logics.Propositional.CNF.Compact.Relabel
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of Token Swapping / Routing (Lemma 10)

This module completes the proof of **Lemma 10** (`lem:routing_npc` in Appendix A of
arXiv:2402.02403, originally Banerjee–Richards 2017):

* `polyTimeReducible_threeSATThree_routingDecisionFixed`: for every fixed `k ≥ 3`,
  `ThreeSATThree` reduces in polynomial time to `RoutingDecisionFixed k` via
  `threeSATThreeToRouting k`.
* `routingDecisionFixed_npComplete`: for every fixed `k ≥ 3`, `RoutingDecisionFixed k` is
  NP-complete (`Cslib.Complexity.NPComplete encRoutingFixedInstance (RoutingDecisionFixed k)`).
* `routingDecision_npComplete`: `RoutingDecision` (with `k ≥ 3` part of the input) is
  NP-complete (`Cslib.Complexity.NPComplete encRoutingInstance RoutingDecision`).
-/

public section

namespace Papers.arxiv_2402_02403

open Cslib.Complexity Cslib.Logic.PL SimpleGraph

/-! ### Converse Direction: `RoutingDecisionFixed k → ThreeSATThree` -/

/-- Every edge in `tailEdges k ψ` has first endpoint mod-10 in `{1, 3, 7, 8}` and second endpoint
mod-10 in `{7, 8}`. -/
private theorem tailEdges_mod10 {k : ℕ} {ψ : CNF ℕ} {a b : ℕ} (he : (a, b) ∈ tailEdges k ψ) :
    (a % 10 = 1 ∨ a % 10 = 3 ∨ a % 10 = 7 ∨ a % 10 = 8) ∧ (b % 10 = 7 ∨ b % 10 = 8) := by
  by_cases hk3 : k ≤ 3
  · rw [tailEdges_of_le hk3] at he; cases he
  · rw [tailEdges_of_gt (by omega)] at he
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
      List.mem_range] at he
    rcases he with ⟨_, _, h | ⟨_, _, h⟩⟩ | ⟨_, _, h | ⟨_, _, h⟩⟩ <;>
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simp [vVarSrc_mod10, vVarTail_mod10, vClSrc_mod10, vClTail_mod10]

/-- Every edge of `gadgetEdges k ψ` changes `distAnchor k` by at most `1`. -/
theorem distAnchor_adj_bound {k : ℕ} (hk : 3 ≤ k) {ψ : CNF ℕ} {a b : ℕ}
    (hadj : (gadgetInstance k ψ).graph.toSimpleGraph.Adj a b) :
    distAnchor k b ≤ distAnchor k a + 1 ∧ distAnchor k a ≤ distAnchor k b + 1 := by
  have hedge : ∀ e ∈ gadgetEdges k ψ,
      distAnchor k e.2 ≤ distAnchor k e.1 + 1 ∧ distAnchor k e.1 ≤ distAnchor k e.2 + 1 := by
    intro e he
    rw [mem_gadgetEdges_iff] at he
    rcases he with hc | ht | hb
    · rw [mem_coreEdges_iff] at hc
      rcases hc with ⟨x, _, h⟩ | ⟨o, _, h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [distAnchor_of_mod10_in (by simp only [vVarTgt_mod10, vLit_mod10]; omega)
              (by simp only [vVarTgt_mod10, vLit_mod10]; omega),
            distAnchor_of_mod10_in (by simp only [vVarSrc_mod10, vLit_mod10]; omega)
              (by simp only [vVarSrc_mod10, vLit_mod10]; omega)]
          omega
      · split_ifs at h <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;>
          · rw [distAnchor_of_mod10_in
                (by simp only [vClTgt_mod10, vClMid_mod10, vLit_mod10]; omega)
                (by simp only [vClTgt_mod10, vClMid_mod10, vLit_mod10]; omega),
              distAnchor_of_mod10_in
                (by simp only [vClSrc_mod10, vClMid_mod10, vLit_mod10]; omega)
                (by simp only [vClSrc_mod10, vClMid_mod10, vLit_mod10]; omega)]
            omega
    · have hm := tailEdges_mod10 (a := e.1) (b := e.2) ht
      rw [distAnchor_of_mod10_in (by omega) (by omega),
        distAnchor_of_mod10_in (by omega) (by omega)]
      omega
    · rw [mem_bridgeEdges_iff] at hb
      rcases hb with ⟨u, hu, rfl | ⟨s, hs, rfl⟩ | rfl⟩
      · have hmod := coreTailVerts_mod10 hu
        rw [distAnchor_of_mod10_in hmod.1 hmod.2, distAnchor_vBridge (by omega)]; omega
      · rw [distAnchor_vBridge (by omega), distAnchor_vBridge (by omega)]; omega
      · rw [distAnchor_vBridge le_rfl, distAnchor_vAnchor]; omega
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj, gadgetInstance_graph_edges] at hadj
  rcases hadj.2 with h | h
  · exact hedge (a, b) h
  · exact (hedge (b, a) h).symm

/-- Every edge of `gadgetEdges k ψ` not touching `vAnchor` changes `layerHeight k` by at most `1`
(and bridge edges change `layerHeight k` by `0`). -/
theorem layerHeight_adj_bound {k : ℕ} (hk : 3 ≤ k) {ψ : CNF ℕ}
    {a b : ℕ} (hadj : (gadgetInstance k ψ).graph.toSimpleGraph.Adj a b)
    (ha0 : a ≠ vAnchor) (hb0 : b ≠ vAnchor) :
    layerHeight k b ≤ layerHeight k a + 1 ∧ layerHeight k a ≤ layerHeight k b + 1 := by
  have hedge : ∀ e ∈ gadgetEdges k ψ, e.1 ≠ vAnchor → e.2 ≠ vAnchor →
      layerHeight k e.2 ≤ layerHeight k e.1 + 1 ∧ layerHeight k e.1 ≤ layerHeight k e.2 + 1 := by
    intro e he h1 h2
    rw [mem_gadgetEdges_iff] at he
    rcases he with hc | ht | hb
    · rw [mem_coreEdges_iff] at hc
      rcases hc with ⟨x, _, h⟩ | ⟨o, _, h⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [layerHeight_vVarSrc, layerHeight_vVarTgt, layerHeight_vLit] <;> omega
      · split_ifs at h <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;>
            simp [layerHeight_vClSrc, layerHeight_vClTgt, layerHeight_vLit, layerHeight_vClMid]
          omega
    · by_cases hk3 : k ≤ 3
      · rw [tailEdges_of_le hk3] at ht; cases ht
      · rw [tailEdges_of_gt (by omega)] at ht
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
          List.mem_range] at ht
        rcases ht with ⟨x, _, rfl | ⟨s, hs, rfl⟩⟩ | ⟨j, _, rfl | ⟨s, hs, rfl⟩⟩
        · rw [layerHeight_vVarSrc, layerHeight_vVarTail (by omega)]; omega
        · rw [layerHeight_vVarTail (by omega), layerHeight_vVarTail (by omega)]; omega
        · rw [layerHeight_vClSrc, layerHeight_vClTail (by omega)]; omega
        · rw [layerHeight_vClTail (by omega), layerHeight_vClTail (by omega)]; omega
    · rw [mem_bridgeEdges_iff] at hb
      rcases hb with ⟨u, hu, rfl | ⟨s, hs, rfl⟩ | rfl⟩
      · have hmod := coreTailVerts_mod10 hu
        dsimp only
        rw [layerHeight_vBridge (by omega), layerHeight_of_mod10_ne_nine (by omega)]; omega
      · rw [layerHeight_vBridge (by omega), layerHeight_vBridge (by omega)]; omega
      · exact absurd rfl h2
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj, gadgetInstance_graph_edges] at hadj
  rcases hadj.2 with h | h
  · exact hedge (a, b) h ha0 hb0
  · exact (hedge (b, a) h hb0 ha0).symm

/-- Every `+1` `layerHeight` step in the gadget graph (away from `vAnchor`) is either a forward
core edge or a reversed tail edge. -/
private theorem gadget_step_up_mem {k : ℕ} (hk : 3 ≤ k) {ψ : CNF ℕ} {a b : ℕ}
    (hadj : (gadgetInstance k ψ).graph.toSimpleGraph.Adj a b)
    (ha0 : a ≠ vAnchor) (hb0 : b ≠ vAnchor)
    (hup : layerHeight k b = layerHeight k a + 1) :
    (a, b) ∈ coreEdges ψ ∨ (b, a) ∈ tailEdges k ψ := by
  have hcore_up : ∀ e ∈ coreEdges ψ, layerHeight k e.2 = layerHeight k e.1 + 1 := by
    intro e he
    rw [mem_coreEdges_iff] at he
    rcases he with ⟨x, _, h⟩ | ⟨o, _, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [layerHeight_vVarSrc, layerHeight_vVarTgt, layerHeight_vLit]
    · split_ifs at h <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;>
          simp [layerHeight_vClSrc, layerHeight_vClTgt, layerHeight_vLit, layerHeight_vClMid]
  have htail_down : ∀ e ∈ tailEdges k ψ, layerHeight k e.1 = layerHeight k e.2 + 1 := by
    intro e he
    by_cases hk3 : k ≤ 3
    · rw [tailEdges_of_le hk3] at he; cases he
    · rw [tailEdges_of_gt (by omega)] at he
      simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
        List.mem_range] at he
      rcases he with ⟨x, _, rfl | ⟨s, hs, rfl⟩⟩ | ⟨j, _, rfl | ⟨s, hs, rfl⟩⟩
      · rw [layerHeight_vVarSrc, layerHeight_vVarTail (by omega)]; omega
      · rw [layerHeight_vVarTail (by omega), layerHeight_vVarTail (by omega)]; omega
      · rw [layerHeight_vClSrc, layerHeight_vClTail (by omega)]; omega
      · rw [layerHeight_vClTail (by omega), layerHeight_vClTail (by omega)]; omega
  have hbr_eq : ∀ e ∈ bridgeEdges k ψ, e.1 ≠ vAnchor → e.2 ≠ vAnchor →
      layerHeight k e.1 = layerHeight k e.2 := by
    intro e he h1 h2
    rw [mem_bridgeEdges_iff] at he
    rcases he with ⟨u, hu, rfl | ⟨s, hs, rfl⟩ | rfl⟩
    · have hmod := coreTailVerts_mod10 hu
      rw [layerHeight_of_mod10_ne_nine (by omega), layerHeight_vBridge (by omega)]
    · rw [layerHeight_vBridge (by omega), layerHeight_vBridge (by omega)]
    · exact absurd rfl h2
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj, gadgetInstance_graph_edges] at hadj
  rcases hadj.2 with h | h
  · rw [mem_gadgetEdges_iff] at h
    rcases h with hc | ht | hb
    · exact Or.inl hc
    · exfalso; have := htail_down (a, b) ht; dsimp at this; omega
    · exfalso; have := hbr_eq (a, b) hb ha0 hb0; dsimp at this; omega
  · rw [mem_gadgetEdges_iff] at h
    rcases h with hc | ht | hb
    · exfalso; have := hcore_up (b, a) hc; dsimp at this; omega
    · exact Or.inr ht
    · exfalso; have := hbr_eq (b, a) hb hb0 ha0; dsimp at this; omega

private theorem converse_threeSATThree {k : ℕ} (hk : 3 ≤ k) {φ : CNF ℕ}
    (hmem : threeSATThreeToRouting k φ ∈ RoutingDecisionFixed k) :
    φ ∈ ThreeSATThree := by
  classical
  have hsyn : threeSATThreeSyntaxCheck φ = true := by
    by_contra hnot
    have hf : threeSATThreeSyntaxCheck φ = false := Bool.eq_false_iff.mpr hnot
    rw [threeSATThreeToRouting_of_not_syntaxCheck hf] at hmem
    exact noRoutingInstance_not_mem k hmem
  rw [threeSATThreeToRouting_of_syntaxCheck hsyn] at hmem
  rcases mem_routingDecisionFixed_iff.mp hmem with ⟨hconn, hperm, hdist⟩
  rw [threeSATThreeSyntaxCheck_eq_true_iff] at hsyn
  have hwφ : ∀ c ∈ φ, c.length ≤ 3 := fun c hc ↦ (hsyn.1 c hc).2
  have hoφ : ∀ v, φ.vars.count v ≤ 3 := fun v ↦ by
    by_cases hv : v ∈ φ.vars
    · exact hsyn.2 v hv
    · rw [List.count_eq_zero.mpr hv]; exact Nat.zero_le 3
  let ψ := φ.compact
  have hwψ : ∀ c ∈ ψ, c.length ≤ 3 := by
    intro c hc
    have hmap := CNF.map_length_compact φ
    have hm : c.length ∈ φ.map List.length := by
      rw [← hmap]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
    rcases List.mem_map.mp hm with ⟨c₀, hc₀, hlen⟩
    rw [← hlen]; exact hwφ c₀ hc₀
  have hvars_lt : ∀ v ∈ ψ.vars, v < ψ.vars.length := by
    intro v hv
    have h1 := CNF.mem_vars_compact_lt φ hv
    simpa [ψ, CNF.compact, CNF.vars_relabel] using h1
  refine ⟨hwφ, hoφ, (CNF.satisfiable_compact φ).mp ?_⟩
  let G := (gadgetInstance k ψ).graph
  obtain ⟨p, hp_len, hp_perm⟩ :=
    exists_protocol_eq_routingDist_of_connected hconn
      (permToEquiv G (gadgetInstance k ψ).perm hperm)
  have hp_le : p.length ≤ k := hp_len.trans_le hdist
  -- Trajectory `pos t v = (p.take t).perm v`.
  let pos (t : ℕ) (v : {v // v ∈ G.vertices}) : {v // v ∈ G.vertices} :=
    RoutingProtocol.perm (p.take t) v
  have hpos_step : ∀ (t : ℕ) (ht : t < p.length) (v : {v // v ∈ G.vertices}),
      pos (t + 1) v = p[t].perm (pos t v) := by
    intro t ht v
    simp only [pos, List.take_succ_eq_append_getElem ht, RoutingProtocol.perm_append,
      RoutingProtocol.perm_cons, RoutingProtocol.perm_nil, one_mul, Equiv.Perm.mul_apply]
  have hpos_da : ∀ (t : ℕ), t ≤ p.length → ∀ (v : {v // v ∈ G.vertices}),
      distAnchor k v.1 ≤ distAnchor k (pos t v).1 + t := by
    intro t
    induction t with
    | zero => intro _ v; simp [pos]
    | succ t ih =>
      intro ht v
      have h1 := ih (by omega) v
      rw [hpos_step t (by omega) v]
      by_cases hfix : p[t].perm (pos t v) = pos t v
      · rw [hfix]; omega
      · have hadj : G.toSimpleGraph.Adj (pos t v).1 (p[t].perm (pos t v)).1 :=
          Cslib.Complexity.Graph.induced_adj.mp (p[t].adj_of_ne (pos t v) hfix)
        have h2 := (distAnchor_adj_bound hk hadj).2
        omega
  have hpos_ne_anc : ∀ (v : {v // v ∈ G.vertices}), distAnchor k v.1 = k + 1 →
      ∀ t ≤ p.length, (pos t v).1 ≠ vAnchor := by
    intro v hda t ht hEq
    have h1 := hpos_da t ht v
    rw [hda, hEq, distAnchor_vAnchor] at h1
    omega
  have hpos_lh : ∀ (v : {v // v ∈ G.vertices}), distAnchor k v.1 = k + 1 →
      ∀ t ≤ p.length, layerHeight k (pos t v).1 ≤ layerHeight k v.1 + t := by
    intro v hda t
    induction t with
    | zero => intro _; simp [pos]
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      rw [hpos_step t (by omega) v]
      by_cases hfix : p[t].perm (pos t v) = pos t v
      · rw [hfix]; omega
      · have hadj : G.toSimpleGraph.Adj (pos t v).1 (p[t].perm (pos t v)).1 :=
          Cslib.Complexity.Graph.induced_adj.mp (p[t].adj_of_ne (pos t v) hfix)
        have h2 := (layerHeight_adj_bound hk hadj
          (hpos_ne_anc v hda t (by omega))
          (by rw [← hpos_step t (by omega) v]; exact hpos_ne_anc v hda (t + 1) ht)).1
        omega
  -- Any pebble going from `layerHeight = 0` (`distAnchor = k + 1`) to `layerHeight = k` in
  -- `≤ k` rounds must advance `layerHeight` by strictly `+1` at every round `0 ≤ t < k`.
  have htight : ∀ (v : {v // v ∈ G.vertices}),
      distAnchor k v.1 = k + 1 →
      layerHeight k v.1 = 0 →
      layerHeight k (pos p.length v).1 = k →
      p.length = k ∧
      ∀ t < k, ((pos t v).1, (pos (t + 1) v).1) ∈ coreEdges ψ ∨
        ((pos (t + 1) v).1, (pos t v).1) ∈ tailEdges k ψ := by
    intro v hda hlh0 hlhk
    have hlen_ge : k ≤ p.length := by
      have := hpos_lh v hda p.length le_rfl
      omega
    have hplen : p.length = k := by omega
    refine ⟨hplen, fun t ht ↦ ?_⟩
    have hstep_le : ∀ s ≤ k, layerHeight k (pos s v).1 ≤ s := fun s hs ↦ by
      have := hpos_lh v hda s (by omega); omega
    have hstep_ge : ∀ s ≤ k, s ≤ layerHeight k (pos s v).1 := by
      intro s hs
      have hrem : ∀ d ≤ k - s,
          layerHeight k (pos (s + d) v).1 ≤ layerHeight k (pos s v).1 + d := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have h1 := ih (by omega)
          have hst : s + (d + 1) = (s + d) + 1 := by omega
          rw [hst, hpos_step (s + d) (by omega) v]
          by_cases hfix : p[s + d].perm (pos (s + d) v) = pos (s + d) v
          · rw [hfix]; omega
          · have hadj : G.toSimpleGraph.Adj (pos (s + d) v).1 (p[s + d].perm (pos (s + d) v)).1 :=
              Cslib.Complexity.Graph.induced_adj.mp (p[s + d].adj_of_ne _ hfix)
            have h2 := (layerHeight_adj_bound hk hadj
              (hpos_ne_anc v hda (s + d) (by omega))
              (by rw [← hpos_step (s + d) (by omega) v]
                  exact hpos_ne_anc v hda (s + d + 1) (by omega))).1
            omega
      have hfull := hrem (k - s) le_rfl
      have hsk : s + (k - s) = p.length := by omega
      rw [hsk, hlhk] at hfull
      omega
    have hlh_t : layerHeight k (pos t v).1 = t :=
      le_antisymm (hstep_le t (by omega)) (hstep_ge t (by omega))
    have hlh_t1 : layerHeight k (pos (t + 1) v).1 = t + 1 :=
      le_antisymm (hstep_le (t + 1) (by omega)) (hstep_ge (t + 1) (by omega))
    have hne : pos (t + 1) v ≠ pos t v := fun h ↦ by
      have := congrArg (fun w : {v // v ∈ G.vertices} ↦ layerHeight k w.1) h; omega
    have hadj : G.toSimpleGraph.Adj (pos t v).1 (pos (t + 1) v).1 := by
      rw [hpos_step t (by omega) v] at hne ⊢
      exact Cslib.Complexity.Graph.induced_adj.mp (p[t].adj_of_ne (pos t v) hne)
    exact gadget_step_up_mem hk hadj
      (hpos_ne_anc v hda t (by omega)) (hpos_ne_anc v hda (t + 1) (by omega)) (by omega)
  -- Tail descent helpers: for any tight trajectory starting at `varTailHead k x` or
  -- `clTailHead k j`, at round `k - 3` it is at `vVarSrc x` or `vClSrc j`!
  have htail_var_step : ∀ {x s b : ℕ}, 1 ≤ s → s ≤ k - 3 →
      (vVarTail k x s, b) ∈ coreEdges ψ ∨ (b, vVarTail k x s) ∈ tailEdges k ψ →
      b = if s = 1 then vVarSrc x else vVarTail k x (s - 1) := by
    intro x s b hs1 hsk h
    rcases h with hc | ht
    · exfalso
      rw [mem_coreEdges_iff] at hc
      rcases hc with ⟨x', _, he⟩ | ⟨o, _, he⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h | h | h | h | h | h <;>
        · have hm := congrArg (· % 10) (Prod.mk.inj h).1
          simp only [vVarTail_mod10, vVarSrc_mod10, vLit_mod10] at hm; omega
      · split_ifs at he <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h <;>
          · have hm := congrArg (· % 10) (Prod.mk.inj h).1
            simp only [vVarTail_mod10, vClSrc_mod10, vLit_mod10, vClMid_mod10] at hm; omega
    · by_cases hk3 : k ≤ 3
      · rw [tailEdges_of_le hk3] at ht; cases ht
      · rw [tailEdges_of_gt (by omega)] at ht
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
          List.mem_range] at ht
        rcases ht with ⟨x', _, h1 | ⟨s', hs', h1⟩⟩ | ⟨j', _, h1 | ⟨s', hs', h1⟩⟩
        · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
          have ⟨hx, hs_eq⟩ := vVarTail_inj (by omega) (by omega) h2.symm
          simp [hx, hs_eq]
        · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
          have ⟨hx, hs_eq⟩ := vVarTail_inj (by omega) (by omega) h2
          have hne1 : s ≠ 1 := by omega
          simp only [hne1, ite_false]
          rw [hx]; congr 1; omega
        · have hm := congrArg (· % 10) (Prod.mk.inj h1).2
          simp only [vClTail_mod10, vVarTail_mod10] at hm; omega
        · have hm := congrArg (· % 10) (Prod.mk.inj h1).2
          simp only [vClTail_mod10, vVarTail_mod10] at hm; omega
  have htail_cl_step : ∀ {j s b : ℕ}, 1 ≤ s → s ≤ k - 3 →
      (vClTail k j s, b) ∈ coreEdges ψ ∨ (b, vClTail k j s) ∈ tailEdges k ψ →
      b = if s = 1 then vClSrc j else vClTail k j (s - 1) := by
    intro j s b hs1 hsk h
    rcases h with hc | ht
    · exfalso
      rw [mem_coreEdges_iff] at hc
      rcases hc with ⟨x', _, he⟩ | ⟨o, _, he⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h | h | h | h | h | h <;>
        · have hm := congrArg (· % 10) (Prod.mk.inj h).1
          simp only [vClTail_mod10, vVarSrc_mod10, vLit_mod10] at hm; omega
      · split_ifs at he <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h <;>
          · have hm := congrArg (· % 10) (Prod.mk.inj h).1
            simp only [vClTail_mod10, vClSrc_mod10, vLit_mod10, vClMid_mod10] at hm; omega
    · by_cases hk3 : k ≤ 3
      · rw [tailEdges_of_le hk3] at ht; cases ht
      · rw [tailEdges_of_gt (by omega)] at ht
        simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
          List.mem_range] at ht
        rcases ht with ⟨x', _, h1 | ⟨s', hs', h1⟩⟩ | ⟨j', _, h1 | ⟨s', hs', h1⟩⟩
        · have hm := congrArg (· % 10) (Prod.mk.inj h1).2
          simp only [vVarTail_mod10, vClTail_mod10] at hm; omega
        · have hm := congrArg (· % 10) (Prod.mk.inj h1).2
          simp only [vVarTail_mod10, vClTail_mod10] at hm; omega
        · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
          have ⟨hj, hs_eq⟩ := vClTail_inj (by omega) (by omega) h2.symm
          simp [hj, hs_eq]
        · rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
          have ⟨hj, hs_eq⟩ := vClTail_inj (by omega) (by omega) h2
          have hne1 : s ≠ 1 := by omega
          simp only [hne1, ite_false]
          rw [hj]; congr 1; omega
  -- Helper: membership of `varTailHead k x` and `clTailHead k j` in `G.vertices`.
  have hvarHead_mem : ∀ x ∈ activeVars ψ, varTailHead k x ∈ G.vertices := by
    intro x hx
    refine mem_gadgetVerts_of_coreTail ?_
    by_cases hk3 : k ≤ 3
    · rw [varTailHead_of_le hk3]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hx, by simp⟩))
    · rw [varTailHead_of_gt (by omega)]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨x, hx, List.mem_map.mpr ⟨k - 4, List.mem_range.mpr (by omega),
          congrArg (vVarTail k x) (by omega)⟩⟩))
  have hclHead_mem : ∀ j < ψ.length, clTailHead k j ∈ G.vertices := by
    intro j hj
    refine mem_gadgetVerts_of_coreTail ?_
    by_cases hk3 : k ≤ 3
    · rw [clTailHead_of_le hk3]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨j, List.mem_range.mpr hj, by simp⟩))
    · rw [clTailHead_of_gt (by omega)]
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨k - 4, List.mem_range.mpr (by omega),
          congrArg (vClTail k j) (by omega)⟩⟩))
  -- For every active variable `x`, its pebble passes through `vLit x b_x 0` at `t = k - 2`
  -- and `vLit x b_x 1` at `t = k - 1` for a unique polarity `b_x`.
  have hvar_trace : ∀ x (hx : x ∈ activeVars ψ),
      ∃ b_x : Bool,
        (pos (k - 2) ⟨varTailHead k x, hvarHead_mem x hx⟩).1 = vLit x b_x 0 ∧
        (pos (k - 1) ⟨varTailHead k x, hvarHead_mem x hx⟩).1 = vLit x b_x 1 := by
    intro x hx
    let v0 : {v // v ∈ G.vertices} := ⟨varTailHead k x, hvarHead_mem x hx⟩
    have hda : distAnchor k v0.1 = k + 1 := by
      dsimp only [v0]
      by_cases hk3 : k ≤ 3
      · rw [varTailHead_of_le hk3]
        exact distAnchor_of_mod10_in (by rw [vVarSrc_mod10]) (by rw [vVarSrc_mod10]; omega)
      · rw [varTailHead_of_gt (by omega)]
        exact distAnchor_of_mod10_in (by rw [vVarTail_mod10]; omega) (by rw [vVarTail_mod10]; omega)
    have hlh0 : layerHeight k v0.1 = 0 := by
      dsimp only [v0]
      by_cases hk3 : k ≤ 3
      · rw [varTailHead_of_le hk3, layerHeight_vVarSrc]; omega
      · rw [varTailHead_of_gt (by omega), layerHeight_vVarTail (by omega)]; omega
    have hpos_end : (pos p.length v0).1 = vVarTgt x := by
      have htake : p.take p.length = p := List.take_length
      simp only [pos, htake, hp_perm]
      have hpe := permToEquiv_gadgetInstance hk ψ hperm v0
      change (permToEquiv (gadgetInstance k ψ).graph (gadgetInstance k ψ).perm hperm v0 : ℕ) = _
      rw [hpe]
      exact targetPermFun_req_fst hk
        (mem_gadgetReqs_iff.mpr (Or.inl ⟨x, hx, rfl⟩))
    have hlhk : layerHeight k (pos p.length v0).1 = k := by
      rw [hpos_end, layerHeight_vVarTgt]; omega
    obtain ⟨hplen, hstep⟩ := htight v0 hda hlh0 hlhk
    have htail_pos : ∀ t ≤ k - 3,
        (pos t v0).1 = if t = k - 3 then vVarSrc x else vVarTail k x (k - 3 - t) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [pos, List.take_zero, RoutingProtocol.perm_nil, Equiv.Perm.coe_one, id_eq, v0,
          Nat.sub_zero]
        by_cases hk3 : k ≤ 3
        · rw [varTailHead_of_le hk3, ite_eq_left (by omega)]
        · rw [varTailHead_of_gt (by omega), ite_eq_right (by omega)]
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hne : t ≠ k - 3 := by omega
        rw [ite_eq_right hne] at hprev
        have hs := hstep t (by omega)
        rw [hprev] at hs
        have hnext := htail_var_step (by omega) (by omega) hs
        by_cases hlast : t + 1 = k - 3
        · have hs1 : k - 3 - t = 1 := by omega
          simpa [hlast, hs1] using hnext
        · have hsne : k - 3 - t ≠ 1 := by omega
          have hsub : k - 3 - t - 1 = k - 3 - (t + 1) := by omega
          simpa [hlast, hsne, hsub] using hnext
    have hsrc : (pos (k - 3) v0).1 = vVarSrc x := by simpa using htail_pos (k - 3) le_rfl
    have he1 := hstep (k - 3) (by omega)
    have he2 := hstep (k - 2) (by omega)
    have he3 := hstep (k - 1) (by omega)
    have hk2 : k - 3 + 1 = k - 2 := by omega
    have hk1 : k - 2 + 1 = k - 1 := by omega
    have hk0 : k - 1 + 1 = k := by omega
    have hpos_k : (pos k v0).1 = vVarTgt x := by rw [← hplen]; exact hpos_end
    rw [hsrc, hk2] at he1
    rw [hk1] at he2
    rw [hk0, hpos_k] at he3
    -- From `he1`: `(pos (k - 2) v0).1 = vLit x b_x 0` for some `b_x : Bool`.
    rcases he1 with hc1 | ht1
    · have hlit1 : ∃ b_x : Bool, (pos (k - 2) v0).1 = vLit x b_x 0 := by
        rw [mem_coreEdges_iff] at hc1
        rcases hc1 with ⟨x', _, he⟩ | ⟨o, _, he⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h | h | h | h
          · rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact ⟨false, vVarSrc_inj h1 ▸ h2⟩
          · have hm := congrArg (· % 10) (Prod.mk.inj h).1
            simp only [vLit_mod10, vVarSrc_mod10] at hm; omega
          · have hm := congrArg (· % 10) (Prod.mk.inj h).1
            simp only [vLit_mod10, vVarSrc_mod10] at hm; omega
          · rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact ⟨true, vVarSrc_inj h1 ▸ h2⟩
          · have hm := congrArg (· % 10) (Prod.mk.inj h).1
            simp only [vLit_mod10, vVarSrc_mod10] at hm; omega
          · have hm := congrArg (· % 10) (Prod.mk.inj h).1
            simp only [vLit_mod10, vVarSrc_mod10] at hm; omega
        · exfalso
          split_ifs at he <;>
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h | h <;>
            · have hm := congrArg (· % 10) (Prod.mk.inj h).1
              simp only [vClSrc_mod10, vLit_mod10, vClMid_mod10, vVarSrc_mod10] at hm; omega
      rcases hlit1 with ⟨b_x, hb_x⟩
      refine ⟨b_x, hb_x, ?_⟩
      -- From `he3`: `(pos (k - 1) v0).1 = vLit x b_y 1` for some `b_y`.
      rcases he3 with hc3 | ht3
      · have hlit3 : ∃ b_y : Bool, (pos (k - 1) v0).1 = vLit x b_y 1 := by
          rw [mem_coreEdges_iff] at hc3
          rcases hc3 with ⟨x', _, he⟩ | ⟨o, _, he⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with h | h | h | h | h | h
            · have hm := congrArg (· % 10) (Prod.mk.inj h).2
              simp only [vLit_mod10, vVarTgt_mod10] at hm; omega
            · have hm := congrArg (· % 10) (Prod.mk.inj h).2
              simp only [vLit_mod10, vVarTgt_mod10] at hm; omega
            · rcases Prod.mk.inj h with ⟨h1, h2⟩
              exact ⟨false, vVarTgt_inj h2 ▸ h1⟩
            · have hm := congrArg (· % 10) (Prod.mk.inj h).2
              simp only [vLit_mod10, vVarTgt_mod10] at hm; omega
            · have hm := congrArg (· % 10) (Prod.mk.inj h).2
              simp only [vLit_mod10, vVarTgt_mod10] at hm; omega
            · rcases Prod.mk.inj h with ⟨h1, h2⟩
              exact ⟨true, vVarTgt_inj h2 ▸ h1⟩
          · exfalso
            split_ifs at he <;>
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with h | h | h <;>
              · have hm := congrArg (· % 10) (Prod.mk.inj h).2
                simp only [vClTgt_mod10, vLit_mod10, vClMid_mod10, vVarTgt_mod10] at hm; omega
        rcases hlit3 with ⟨b_y, hb_y⟩
        rw [hb_x, hb_y] at he2
        -- From `he2`: `(vLit x b_x 0, vLit x b_y 1) ∈ coreEdges ψ`, forcing `b_y = b_x`.
        rcases he2 with hc2 | ht2
        · have hbe : b_y = b_x := by
            rw [mem_coreEdges_iff] at hc2
            rcases hc2 with ⟨x', _, he⟩ | ⟨o, _, he⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he with h | h | h | h | h | h
              · have hm := congrArg (· % 10) (Prod.mk.inj h).1
                simp only [vVarSrc_mod10, vLit_mod10] at hm; omega
              · rcases Prod.mk.inj h with ⟨h1, h2⟩
                exact (vLit_inj (by omega) (by omega) h2).2.1.trans
                  (vLit_inj (by omega) (by omega) h1).2.1.symm
              · have hm := congrArg (· % 10) (Prod.mk.inj h).2
                simp only [vVarTgt_mod10, vLit_mod10] at hm; omega
              · have hm := congrArg (· % 10) (Prod.mk.inj h).1
                simp only [vVarSrc_mod10, vLit_mod10] at hm; omega
              · rcases Prod.mk.inj h with ⟨h1, h2⟩
                exact (vLit_inj (by omega) (by omega) h2).2.1.trans
                  (vLit_inj (by omega) (by omega) h1).2.1.symm
              · have hm := congrArg (· % 10) (Prod.mk.inj h).2
                simp only [vVarTgt_mod10, vLit_mod10] at hm; omega
            · exfalso
              split_ifs at he <;>
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                rcases he with h | h | h <;>
                · rcases Prod.mk.inj h with ⟨h1, h2⟩
                  have hm1 := congrArg (· % 10) h1
                  have hm2 := congrArg (· % 10) h2
                  simp only [vClSrc_mod10, vClTgt_mod10, vClMid_mod10, vLit_mod10] at hm1 hm2
                  omega
          rw [hb_y, hbe]
        · exfalso
          have hm := (tailEdges_mod10 ht2).2
          rw [vLit_mod10] at hm; omega
      · exfalso
        have hm := (tailEdges_mod10 ht3).1
        rw [vVarTgt_mod10] at hm; omega
    · exfalso
      have hm := (tailEdges_mod10 ht1).2
      rw [vVarSrc_mod10] at hm; omega
  -- Define truth assignment `σ`: opposite of the polarity used by `x`'s pebble on active vars,
  -- and pure polarity `hasLit ψ x true` on pure vars!
  let σ : ℕ → Bool := fun x ↦
    if hx : x ∈ activeVars ψ then !(hvar_trace x hx).choose
    else hasLit ψ x true
  refine ⟨σ, (CNF.eval_eq_true_iff σ ψ).mpr fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
  let v0 : {v // v ∈ G.vertices} := ⟨clTailHead k j, hclHead_mem j hj⟩
  have hda : distAnchor k v0.1 = k + 1 := by
    dsimp only [v0]
    by_cases hk3 : k ≤ 3
    · rw [clTailHead_of_le hk3]
      exact distAnchor_of_mod10_in (by rw [vClSrc_mod10]; omega) (by rw [vClSrc_mod10]; omega)
    · rw [clTailHead_of_gt (by omega)]
      exact distAnchor_of_mod10_in (by rw [vClTail_mod10]; omega) (by rw [vClTail_mod10])
  have hlh0 : layerHeight k v0.1 = 0 := by
    dsimp only [v0]
    by_cases hk3 : k ≤ 3
    · rw [clTailHead_of_le hk3, layerHeight_vClSrc]; omega
    · rw [clTailHead_of_gt (by omega), layerHeight_vClTail (by omega)]; omega
  have hpos_end : (pos p.length v0).1 = vClTgt j := by
    have htake : p.take p.length = p := List.take_length
    simp only [pos, htake, hp_perm]
    have hpe := permToEquiv_gadgetInstance hk ψ hperm v0
    change (permToEquiv (gadgetInstance k ψ).graph (gadgetInstance k ψ).perm hperm v0 : ℕ) = _
    rw [hpe]
    exact targetPermFun_req_fst hk
      (mem_gadgetReqs_iff.mpr (Or.inr ⟨j, hj, rfl⟩))
  have hlhk : layerHeight k (pos p.length v0).1 = k := by
    rw [hpos_end, layerHeight_vClTgt]; omega
  obtain ⟨hplen, hstep⟩ := htight v0 hda hlh0 hlhk
  have htail_pos : ∀ t ≤ k - 3,
      (pos t v0).1 = if t = k - 3 then vClSrc j else vClTail k j (k - 3 - t) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pos, List.take_zero, RoutingProtocol.perm_nil, Equiv.Perm.coe_one, id_eq, v0,
        Nat.sub_zero]
      by_cases hk3 : k ≤ 3
      · rw [clTailHead_of_le hk3, ite_eq_left (by omega)]
      · rw [clTailHead_of_gt (by omega), ite_eq_right (by omega)]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hne : t ≠ k - 3 := by omega
      rw [ite_eq_right hne] at hprev
      have hs := hstep t (by omega)
      rw [hprev] at hs
      have hnext := htail_cl_step (by omega) (by omega) hs
      by_cases hlast : t + 1 = k - 3
      · have hs1 : k - 3 - t = 1 := by omega
        simpa [hlast, hs1] using hnext
      · have hsne : k - 3 - t ≠ 1 := by omega
        have hsub : k - 3 - t - 1 = k - 3 - (t + 1) := by omega
        simpa [hlast, hsne, hsub] using hnext
  have hsrc : (pos (k - 3) v0).1 = vClSrc j := by simpa using htail_pos (k - 3) le_rfl
  have he1 := hstep (k - 3) (by omega)
  have he2 := hstep (k - 2) (by omega)
  have hk2 : k - 3 + 1 = k - 2 := by omega
  have hk1 : k - 2 + 1 = k - 1 := by omega
  rw [hsrc, hk2] at he1
  rw [hk1] at he2
  -- Helper: from a pure literal `(x, b)` in `ψ[j]`, `Clause.eval σ ψ[j] = true`.
  have hpure_sat : ∀ {idx x : ℕ} {b : Bool}, ((j, idx), (x, b)) ∈ allOccs ψ →
      isNonPure ψ x = false → ψ[j].eval σ = true := by
    intro idx x b hocc hpure
    rcases mem_allOccs_iff.mp hocc with ⟨_, hidx, hget⟩
    have hx_not_act : x ∉ activeVars ψ := fun h ↦ by
      have := (List.mem_filter.mp h).2; simp [hpure] at this
    have hhas : hasLit ψ x b = true :=
      hasLit_eq_true_iff.mpr ⟨ψ[j], List.getElem_mem hj, hget ▸ List.getElem_mem hidx⟩
    have hσx : σ x = b := by
      simp only [σ, dite_eq_right hx_not_act]
      cases b
      · by_contra hne
        have ht : hasLit ψ x true = true := Bool.eq_true_of_not_eq_false hne
        have hnp : isNonPure ψ x = true := isNonPure_eq_true_iff.mpr ⟨ht, hhas⟩
        exact Bool.false_ne_true (hpure.symm.trans hnp)
      · exact hhas
    rw [Clause.eval_eq_true_iff]
    exact ⟨(x, b), hget ▸ List.getElem_mem hidx, by simp [hσx]⟩
  -- Helper: from an active literal `(x, b)` whose vertex at round `r` (`k - 2` or `k - 1`) is
  -- visited by `v0`, injectivity of `pos r` forces `σ x = b`, hence `Clause.eval σ ψ[j] = true`!
  have hact_sat : ∀ {idx x : ℕ} {b : Bool}, ((j, idx), (x, b)) ∈ allOccs ψ →
      isNonPure ψ x = true →
      ((pos (k - 2) v0).1 = vLit x b 0 ∨ (pos (k - 1) v0).1 = vLit x b 1) →
      ψ[j].eval σ = true := by
    intro idx x b hocc hnp hhit
    rcases mem_allOccs_iff.mp hocc with ⟨_, hidx, hget⟩
    have hx_mem : x ∈ activeVars ψ := by
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (hvars_lt x ?_), hnp⟩
      rw [← map_var_allOccs ψ]
      exact List.mem_map.mpr ⟨((j, idx), (x, b)), hocc, rfl⟩
    let vx : {v // v ∈ G.vertices} := ⟨varTailHead k x, hvarHead_mem x hx_mem⟩
    have hv_ne : vx ≠ v0 := fun h ↦ by
      have hval := congrArg (fun w : {v // v ∈ G.vertices} ↦ w.1 % 10) h
      dsimp only [vx, v0] at hval
      by_cases hk3 : k ≤ 3
      · rw [varTailHead_of_le hk3, clTailHead_of_le hk3, vVarSrc_mod10, vClSrc_mod10] at hval
        omega
      · rw [varTailHead_of_gt (by omega), clTailHead_of_gt (by omega), vVarTail_mod10,
          vClTail_mod10] at hval
        omega
    have hbx := (hvar_trace x hx_mem).choose_spec
    have hne_b : (hvar_trace x hx_mem).choose ≠ b := by
      intro heq
      rcases hhit with h0 | h1
      · have hpos_eq : pos (k - 2) vx = pos (k - 2) v0 :=
          Subtype.ext (hbx.1.trans (by rw [heq]; exact h0.symm))
        exact hv_ne ((RoutingProtocol.perm (p.take (k - 2))).injective hpos_eq)
      · have hpos_eq : pos (k - 1) vx = pos (k - 1) v0 :=
          Subtype.ext (hbx.2.trans (by rw [heq]; exact h1.symm))
        exact hv_ne ((RoutingProtocol.perm (p.take (k - 1))).injective hpos_eq)
    have hσx : σ x = b := by
      simp only [σ, dite_eq_left hx_mem]
      cases hc : (hvar_trace x hx_mem).choose <;> rw [hc] at hne_b <;> cases b
      · exact absurd rfl hne_b
      · rfl
      · rfl
      · exact absurd rfl hne_b
    rw [Clause.eval_eq_true_iff]
    exact ⟨(x, b), hget ▸ List.getElem_mem hidx, by simp [hσx]⟩
  -- Inspect `he1 : (vClSrc j, (pos (k - 2) v0).1) ∈ coreEdges ψ ∨ ...`!
  rcases he1 with hc1 | ht1
  · rw [mem_coreEdges_iff] at hc1
    rcases hc1 with ⟨x', _, he⟩ | ⟨⟨⟨j', idx'⟩, ⟨x', b'⟩⟩, hocc, he⟩
    · exfalso
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | h | h | h | h | h <;>
      · have hm := congrArg (· % 10) (Prod.mk.inj h).1
        simp only [vVarSrc_mod10, vLit_mod10, vClSrc_mod10] at hm; omega
    · by_cases hnp : isNonPure ψ x' = false
      · have hnot : (!isNonPure ψ x') = true := by simp [hnp]
        simp only [hnot, ite_true, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with h | h | h
        · have hj' : j' = j := vClSrc_inj (Prod.mk.inj h).1.symm
          subst hj'
          exact hpure_sat hocc hnp
        · exfalso; have hm := congrArg (· % 10) (Prod.mk.inj h).1
          simp only [vClMid_mod10, vClSrc_mod10] at hm; omega
        · exfalso; have hm := congrArg (· % 10) (Prod.mk.inj h).1
          simp only [vClMid_mod10, vClSrc_mod10] at hm; omega
      · have hnp_t : isNonPure ψ x' = true := Bool.eq_true_of_not_eq_false hnp
        have hnot : (!isNonPure ψ x') = false := by simp [hnp_t]
        simp only [hnot, Bool.false_eq_true, ite_false] at he
        by_cases hsl : occSlot ψ j' idx' x' b' = 0
        · simp only [hsl, ite_true, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h
          · rcases Prod.mk.inj h with ⟨h1, h2⟩
            have hj' : j' = j := vClSrc_inj h1.symm
            subst hj'
            exact hact_sat hocc hnp_t (Or.inl h2)
          · exfalso; have hm := congrArg (· % 10) (Prod.mk.inj h).1
            simp only [vLit_mod10, vClSrc_mod10] at hm; omega
          · exfalso; have hm := congrArg (· % 10) (Prod.mk.inj h).1
            simp only [vClMid_mod10, vClSrc_mod10] at hm; omega
        · simp only [hsl, ite_false, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h | h
          · rcases Prod.mk.inj h with ⟨h1, h2⟩
            have hj' : j' = j := vClSrc_inj h1.symm
            subst hj'
            have hidx_lt : idx' < 3 := by
              rcases mem_allOccs_iff.mp hocc with ⟨_, hi', _⟩
              exact lt_of_lt_of_le hi' (hwψ ψ[j'] (List.getElem_mem hj))
            -- Now inspect `he2` from `vClMid 0 j' idx'`!
            rw [h2] at he2
            rcases he2 with hc2 | ht2
            · rw [mem_coreEdges_iff] at hc2
              rcases hc2 with ⟨x'', _, he'⟩ | ⟨⟨⟨j'', idx''⟩, ⟨x'', b''⟩⟩, hocc'', he'⟩
              · exfalso
                simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                rcases he' with h' | h' | h' | h' | h' | h' <;>
                · have hm := congrArg (· % 10) (Prod.mk.inj h').1
                  simp only [vVarSrc_mod10, vLit_mod10, vClMid_mod10] at hm; omega
              · have hidx''_lt : idx'' < 3 := by
                  rcases mem_allOccs_iff.mp hocc'' with ⟨hj'', hi'', _⟩
                  exact lt_of_lt_of_le hi'' (hwψ ψ[j''] (List.getElem_mem hj''))
                by_cases hnp'' : isNonPure ψ x'' = false
                · have hnot'' : (!isNonPure ψ x'') = true := by simp [hnp'']
                  simp only [hnot'', ite_true, List.mem_cons, List.not_mem_nil, or_false] at he'
                  rcases he' with h' | h' | h'
                  · exfalso; have hm := congrArg (· % 10) (Prod.mk.inj h').1
                    simp only [vClSrc_mod10, vClMid_mod10] at hm; omega
                  · have hj_eq : j'' = j' :=
                      (vClMid_inj (l₁ := 0) (l₂ := 0) (by omega) (by omega) hidx_lt hidx''_lt
                        (Prod.mk.inj h').1).2.1.symm
                    subst hj_eq
                    exact hpure_sat hocc'' hnp''
                  · exfalso
                    have h := (vClMid_inj (l₁ := 0) (l₂ := 1) (by omega) (by omega)
                      hidx_lt hidx''_lt (Prod.mk.inj h').1).1
                    omega
                · have hnp''_t : isNonPure ψ x'' = true := Bool.eq_true_of_not_eq_false hnp''
                  have hnot'' : (!isNonPure ψ x'') = false := by simp [hnp''_t]
                  simp only [hnot'', Bool.false_eq_true, ite_false] at he'
                  by_cases hsl'' : occSlot ψ j'' idx'' x'' b'' = 0
                  · exfalso
                    simp only [hsl'', ite_true, List.mem_cons, List.not_mem_nil, or_false] at he'
                    rcases he' with h' | h' | h'
                    · have hm := congrArg (· % 10) (Prod.mk.inj h').1
                      simp only [vClSrc_mod10, vClMid_mod10] at hm; omega
                    · have hm := congrArg (· % 10) (Prod.mk.inj h').1
                      simp only [vLit_mod10, vClMid_mod10] at hm; omega
                    · have h := (vClMid_inj (l₁ := 0) (l₂ := 1) (by omega) (by omega)
                        hidx_lt hidx''_lt (Prod.mk.inj h').1).1
                      omega
                  · simp only [hsl'', ite_false, List.mem_cons, List.not_mem_nil, or_false] at he'
                    rcases he' with h' | h' | h'
                    · exfalso; have hm := congrArg (· % 10) (Prod.mk.inj h').1
                      simp only [vClSrc_mod10, vClMid_mod10] at hm; omega
                    · rcases Prod.mk.inj h' with ⟨h1', h2'⟩
                      have hj_eq : j'' = j' :=
                        (vClMid_inj (l₁ := 0) (l₂ := 0) (by omega) (by omega)
                          hidx_lt hidx''_lt h1').2.1.symm
                      subst hj_eq
                      exact hact_sat hocc'' hnp''_t (Or.inr h2')
                    · exfalso; have hm := congrArg (· % 10) (Prod.mk.inj h').1
                      simp only [vLit_mod10, vClMid_mod10] at hm; omega
            · exfalso
              have hm := (tailEdges_mod10 ht2).2
              rw [vClMid_mod10] at hm; omega
          · exfalso; have hm := congrArg (· % 10) (Prod.mk.inj h).1
            simp only [vClMid_mod10, vClSrc_mod10] at hm; omega
          · exfalso; have hm := congrArg (· % 10) (Prod.mk.inj h).1
            simp only [vLit_mod10, vClSrc_mod10] at hm; omega
  · exfalso
    have hm := (tailEdges_mod10 ht1).2
    rw [vClSrc_mod10] at hm; omega

/-! ### Headline Theorems: Lemma 10 (`lem:routing_npc`) -/

/-- For every fixed `k ≥ 3`, `ThreeSATThree` reduces in polynomial time to
`RoutingDecisionFixed k`. -/
theorem polyTimeReducible_threeSATThree_routingDecisionFixed {k : ℕ} (hk : 3 ≤ k) :
    PolyTimeReducible encCNF encRoutingFixedInstance ThreeSATThree (RoutingDecisionFixed k) :=
  ⟨threeSATThreeToRouting k, computableInPolyTime_threeSATThreeToRouting k,
    fun _ ↦ ⟨forward_threeSATThree hk, converse_threeSATThree hk⟩⟩

/-- **Lemma 10** (`lem:routing_npc` of arXiv:2402.02403, fixed-`k` form): for every fixed `k ≥ 3`,
deciding whether `rt(G, π) ≤ k` on a connected graph `G` is NP-complete. -/
theorem routingDecisionFixed_npComplete {k : ℕ} (hk : 3 ≤ k) :
    NPComplete encRoutingFixedInstance (RoutingDecisionFixed k) :=
  ⟨routingDecisionFixed_mem_NP hk,
    ThreeSATThree_npHard.trans (polyTimeReducible_threeSATThree_routingDecisionFixed hk)⟩

/-- **Lemma 10** (`lem:routing_npc` of arXiv:2402.02403, general form): deciding whether
`rt(G, π) ≤ k` for a connected graph `G`, permutation `π`, and integer `k ≥ 3` is NP-complete. -/
theorem routingDecision_npComplete :
    NPComplete encRoutingInstance RoutingDecision :=
  ⟨routingDecision_mem_NP,
    (routingDecisionFixed_npComplete (k := 3) le_rfl).2.trans
      (polyTimeReducible_routingDecisionFixed_routingDecision (k := 3) le_rfl)⟩

end Papers.arxiv_2402_02403
