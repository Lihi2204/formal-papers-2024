module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Bordihn, Helena Schulz,
   "Determinism in Multi-Soliton Automata", arXiv:2409.06969, https://arxiv.org/abs/2409.06969,
   DOI: https://doi.org/10.4204/EPTCS.407.4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06969.Invariants
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Strong Determinism of Tree Soliton Graphs (Proposition 4)

This module proves Proposition 4 (`prop:tree`, `main.tex:720-732`) of Bordihn and Schulz,
*Determinism in Multi-Soliton Automata* (`arXiv:2409.06969`): every soliton graph whose underlying
simple graph `(N, E)` is acyclic (in particular, a tree) is strongly deterministic.

The proof shows that in any total configuration trail on an acyclic graph, the non-backtracking
condition (`def:configTrail` item 2(c)(v)) forces every soliton `i` to traverse a simple path
(`SimpleGraph.Path`) from `(b.symbol i).1` to `(b.symbol i).2`. By acyclicity
(`SimpleGraph.IsAcyclic.subsingleton_path`), this path is unique, which uniquely determines every
position map, the trail length, and (via `IsWeightUpdate.unique`) every weighted graph along the
trail.

## Main results

- `Papers.arxiv_2409_06969.totalConfigTrail_unique_of_isAcyclic`: uniqueness of total
  configuration trails on any acyclic weighted graph.
- `Papers.arxiv_2409_06969.stronglyDeterministic_of_isTree`: Proposition 4 — every soliton graph
  whose underlying graph is a tree is strongly deterministic.
-/

public section

namespace Papers.arxiv_2409_06969

private theorem walk_getVert_concat {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) (k : ℕ) :
    (p.concat h).getVert k = if k ≤ p.length then p.getVert k else w := by
  induction p generalizing k with
  | nil =>
    cases k with
    | zero => simp [SimpleGraph.Walk.concat]
    | succ k => simp [SimpleGraph.Walk.concat]
  | cons hadj p ih =>
    cases k with
    | zero => simp [SimpleGraph.Walk.concat]
    | succ k =>
      simp only [SimpleGraph.Walk.concat, SimpleGraph.Walk.cons_append,
        SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.length_cons, Nat.succ_le_succ_iff]
      exact ih h k

private theorem walk_penultimate_eq_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.penultimate = p.getVert (p.length - 1) := by
  rfl

/-- In any total configuration trail on an acyclic graph, each soliton `i` waits until its arrival
time `b.arrivalTime i`, then follows a simple path `p : G.graph.Path (b.symbol i).1 (b.symbol i).2`
of length `≥ 1`, and then stays in `.wait 0` until the end of the trail. -/
private theorem soliton_path_of_isAcyclic {N : Type*} {G : WeightedGraph N}
    (hAcyc : G.graph.IsAcyclic) {b : Burst (N × N)} (hb : IsBurstFor G b)
    {C : List (Configuration N b.length)} (hC : IsConfigTrail G b C) (hTot : IsTotalTrail C)
    (i : Fin b.length) :
    ∃ (p : G.graph.Path (b.symbol i).1 (b.symbol i).2),
      1 ≤ p.val.length ∧
      b.arrivalTime i + p.val.length + 1 < C.length ∧
      (∀ t (ht : t < C.length),
        (C[t]'ht).pos i =
          if t < b.arrivalTime i then .wait (b.arrivalTime i - t)
          else if t ≤ b.arrivalTime i + p.val.length then
            .node (p.val.getVert (t - b.arrivalTime i))
          else .wait 0) := by
  rcases (isTotalTrail_iff C).mp hTot with ⟨hne, hfin⟩
  have hClast : (C[C.length - 1]'(by have := hC.nonempty; omega)).pos i = .wait 0 := by
    have hlast_eq : C[C.length - 1]'(by have := hC.nonempty; omega) = C.getLast hne :=
      (List.getLast_eq_getElem hne).symm
    rw [hlast_eq]
    exact (isFinalPosMap_iff _).mp hfin i
  set a := b.arrivalTime i
  set s := (b.symbol i).1
  set e := (b.symbol i).2
  -- Step 1: Wait countdown for `t < a`.
  have hwait : ∀ t (ht : t < C.length), t < a → (C[t]'ht).pos i = .wait (a - t) := by
    intro t
    induction t with
    | zero =>
      intro ht h0
      rw [hC.init]
      change initialPosMap b i = .wait (a - 0)
      rw [initialPosMap_eq]
      simp [show a ≠ 0 by omega, a]
    | succ t ih =>
      intro ht hlt
      have hprev := ih (by omega) (by omega)
      have hpot := (isPotentialSuccessor_iff G b _ _).mp
        (hC.potentialSuccessor_step ht (Nat.succ_pos t)) i
      simp only [Nat.add_sub_cancel] at hpot
      rw [hprev] at hpot
      have hsub : a - t = (a - t - 2) + 2 := by omega
      rw [hsub] at hpot
      dsimp only at hpot
      have hsub2 : a - t - 2 + 1 = a - (t + 1) := by omega
      rw [hsub2] at hpot
      exact hpot
  -- Therefore `a < C.length` and `C[a].pos i = .node s`.
  have ha_lt : a < C.length := by
    by_contra hge
    have hlast_lt : C.length - 1 < a := by have := hC.nonempty; omega
    have hw := hwait (C.length - 1) (by have := hC.nonempty; omega) hlast_lt
    rw [hClast] at hw
    have := SolitonPos.wait.inj hw
    omega
  have hCa : (C[a]'ha_lt).pos i = .node s := by
    by_cases ha0 : a = 0
    · have h0 : C[a]'ha_lt = C[0]'hC.nonempty := by simp only [ha0]
      rw [h0, hC.init]
      change initialPosMap b i = .node s
      rw [initialPosMap_eq]
      simp [a, ha0, s]
    · have hprev := hwait (a - 1) (by omega) (by omega)
      have hpot := (isPotentialSuccessor_iff G b _ _).mp
        (hC.potentialSuccessor_step ha_lt (by omega)) i
      rw [hprev, show a - (a - 1) = 1 by omega] at hpot
      exact hpot
  -- Since `C[a].pos i = .node s ≠ .wait 0 = C[C.length - 1].pos i`, we have `a + 1 < C.length`.
  have ha1_lt : a + 1 < C.length := by
    by_contra hge
    have ha_last : a = C.length - 1 := by omega
    have hEq : C[a]'ha_lt = C[C.length - 1]'(by omega) := by simp only [ha_last]
    rw [hEq, hClast] at hCa
    cases hCa
  -- Step 2: At `a + 1`, soliton `i` must move to a node (Condition 2(b) or 2(c)(ii)).
  have ha1_node : ∃ u₁, (C[a + 1]'ha1_lt).pos i = .node u₁ := by
    by_cases ha0 : a = 0
    · have h1lt : 1 < C.length := by omega
      have hC0 : (C[0]'hC.nonempty).pos i = .node s := by
        simpa only [ha0] using hCa
      obtain ⟨u₁, hu₁⟩ := (hC.step_one h1lt).2.1 i s hC0
      refine ⟨u₁, ?_⟩
      simpa only [ha0, Nat.zero_add] using hu₁
    · have hstep := hC.step_ge_two (a + 1) ha1_lt (by omega)
      have hw1 : (C[a + 1 - 2]'(by omega)).pos i = .wait 1 := by
        have hsub : a + 1 - 2 = a - 1 := by omega
        have := hwait (a - 1) (by omega) (by omega)
        rw [show a - (a - 1) = 1 by omega] at this
        simpa only [hsub] using this
      have hnode_a : (C[a + 1 - 1]'(by omega)).pos i = .node s := by
        simpa only [Nat.add_sub_cancel] using hCa
      have hex_s : G.IsExterior s := ((isBurstFor_iff G b).mp hb i).1
      exact hstep.2.2.1 i s hnode_a hex_s hw1
  -- Step 3: Find the first exit step `a + L + 1` where soliton `i` hits `.wait 0`.
  have hex_exit : ∃ r, ∃ hr : a + r < C.length, (C[a + r]'hr).pos i = .wait 0 :=
    ⟨C.length - 1 - a, by omega, by
      have hidx : a + (C.length - 1 - a) = C.length - 1 := by omega
      simpa only [hidx] using hClast⟩
  classical
  set rExit := Nat.find hex_exit
  obtain ⟨hrExit_lt, hrExit_w0⟩ := Nat.find_spec hex_exit
  have hrExit_ge2 : 2 ≤ rExit := by
    by_contra hlt
    by_cases hr0 : rExit = 0
    · have h0 : a + rExit = a := by omega
      have hEq : C[a + rExit]'hrExit_lt = C[a]'ha_lt := by simp only [h0]
      rw [hEq, hCa] at hrExit_w0; cases hrExit_w0
    · have hr1 : rExit = 1 := by omega
      have h1 : a + rExit = a + 1 := by omega
      have hEq : C[a + rExit]'hrExit_lt = C[a + 1]'ha1_lt := by simp only [h1]
      rw [hEq] at hrExit_w0
      rcases ha1_node with ⟨u₁, hu₁⟩
      rw [hu₁] at hrExit_w0; cases hrExit_w0
  set L := rExit - 1
  have hL1 : 1 ≤ L := by omega
  have hrExit_eq : rExit = L + 1 := by omega
  -- For `0 ≤ r ≤ L`, `C[a + r].pos i` is a `.node _`.
  have hnode_le : ∀ r (hr : r ≤ L), ∃ u, (C[a + r]'(by omega)).pos i = .node u := by
    intro r
    induction r with
    | zero => intro _; exact ⟨s, by simpa only [Nat.add_zero] using hCa⟩
    | succ r ih =>
      intro hr
      obtain ⟨u, hu⟩ := ih (by omega)
      have hpot := (isPotentialSuccessor_iff G b _ _).mp
        (hC.potentialSuccessor_step (j := a + r + 1) (by omega) (by omega)) i
      simp only [Nat.add_sub_cancel] at hpot
      rw [hu] at hpot
      rcases hpot with ⟨w, _, hw⟩ | ⟨_, hw0⟩
      · exact ⟨w, by simpa only [Nat.add_assoc] using hw⟩
      · exfalso
        exact Nat.find_min hex_exit (by omega : r + 1 < rExit)
          ⟨by omega, by simpa only [Nat.add_assoc] using hw0⟩
  choose v hv using hnode_le
  -- After exit (`a + L < t < C.length`), soliton `i` stays at `.wait 0`.
  have hwait_after : ∀ t (ht : t < C.length), a + L < t → (C[t]'ht).pos i = .wait 0 := by
    intro t
    induction t with
    | zero => intro _ hlt; omega
    | succ t ih =>
      intro ht hlt
      by_cases heq : t + 1 = a + rExit
      · simpa only [heq] using hrExit_w0
      · have hprev := ih (by omega) (by omega)
        have hpot := (isPotentialSuccessor_iff G b _ _).mp
          (hC.potentialSuccessor_step ht (Nat.succ_pos t)) i
        simp only [Nat.add_sub_cancel] at hpot
        rw [hprev] at hpot
        exact hpot
  have hv0 : v 0 (Nat.zero_le L) = s := by
    have h0 := hv 0 (Nat.zero_le L)
    simp only [Nat.add_zero] at h0
    exact SolitonPos.node.inj (h0.symm.trans hCa)
  have hvL : v L le_rfl = e := by
    have hpot := (isPotentialSuccessor_iff G b _ _).mp
      (hC.potentialSuccessor_step (j := a + rExit) hrExit_lt (by omega)) i
    have hsub : a + rExit - 1 = a + L := by omega
    have hprev : (C[a + rExit - 1]'(by omega)).pos i = .node (v L le_rfl) := by
      simpa only [hsub] using hv L le_rfl
    rw [hprev, hrExit_w0] at hpot
    rcases hpot with ⟨_, _, hcon⟩ | ⟨heq, _⟩
    · cases hcon
    · exact heq
  have hv_adj : ∀ r (hr : r < L), G.graph.Adj (v r (by omega)) (v (r + 1) (by omega)) := by
    intro r hr
    have hpot := hC.potentialSuccessor_step (j := a + (r + 1)) (by omega) (by omega)
    have hsub : a + (r + 1) - 1 = a + r := by omega
    have h1 : (C[a + (r + 1) - 1]'(by omega)).pos i = .node (v r (by omega)) := by
      simpa only [hsub] using hv r (by omega)
    exact hpot.adj_of_node_node h1 (hv (r + 1) (by omega))
  have hv_noback : ∀ r (hr : r + 2 ≤ L), v (r + 2) hr ≠ v r (by omega) := by
    intro r hr heq
    have hstep := hC.step_ge_two (a + (r + 2)) (by omega) (by omega)
    have hne := (hstep.2.2.2.2.2.1 i (by rw [hv (r + 2) hr]; intro h; cases h)).2
    have hsub2 : a + (r + 2) - 2 = a + r := by omega
    have h0 : (C[a + (r + 2) - 2]'(by omega)).pos i = .node (v r (by omega)) := by
      simpa only [hsub2] using hv r (by omega)
    rw [hv (r + 2) hr, h0, heq] at hne
    exact hne rfl
  -- Step 4: Build simple path `walkAt r` from `s` to `v r` for all `r ≤ L`.
  have hbuild : ∀ r (hr : r ≤ L),
      ∃ p : G.graph.Path s (v r hr),
        p.val.length = r ∧ ∀ k (hk : k ≤ r), p.val.getVert k = v k (by omega) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨⟨SimpleGraph.Walk.nil.copy rfl hv0.symm, by simp⟩,
        by simp, fun k hk ↦ ?_⟩
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      simp [hv0]
    | succ r ih =>
      intro hr
      obtain ⟨p, hplen, hpget⟩ := ih (by omega)
      have hadj := hv_adj r (by omega)
      have hnotmem : v (r + 1) hr ∉ p.val.support := by
        intro hsupp
        have hpen := hAcyc.eq_penultimate_of_adj_end p.property hadj hsupp
        rw [walk_penultimate_eq_getVert, hplen] at hpen
        by_cases hr0 : r = 0
        · subst hr0
          rw [hpget 0 le_rfl] at hpen
          exact hadj.ne hpen.symm
        · rw [hpget (r - 1) (by omega)] at hpen
          have hnb := hv_noback (r - 1) (by omega)
          have hidx : r - 1 + 2 = r + 1 := by omega
          have heq : v (r - 1 + 2) (by omega) = v (r - 1) (by omega) := by
            simpa only [hidx] using hpen
          exact hnb heq
      refine ⟨⟨p.val.concat hadj, p.property.concat hnotmem hadj⟩,
        by rw [SimpleGraph.Walk.length_concat, hplen], fun k hk ↦ ?_⟩
      rw [walk_getVert_concat, hplen]
      split_ifs with hkle
      · exact hpget k hkle
      · have hkeq : k = r + 1 := by omega
        subst hkeq; rfl
  obtain ⟨p, hplen, hpget⟩ := hbuild L le_rfl
  refine ⟨⟨p.val.copy rfl hvL, by simp [p.property]⟩, by simp [hplen, hL1], by simp [hplen]; omega,
    fun t ht ↦ ?_⟩
  simp only [SimpleGraph.Walk.length_copy, hplen, SimpleGraph.Walk.getVert_copy]
  split_ifs with h1 h2
  · exact hwait t ht h1
  · have hr : t - a ≤ L := by omega
    have hidx : a + (t - a) = t := by omega
    rw [hpget (t - a) hr]
    simpa only [hidx] using hv (t - a) hr
  · exact hwait_after t ht (by omega)

/-- On any acyclic weighted graph `G`, any valid burst `b` admits at most one total configuration
trail. -/
public theorem totalConfigTrail_unique_of_isAcyclic {N : Type*} {G : WeightedGraph N}
    (hAcyc : G.graph.IsAcyclic) {b : Burst (N × N)} (hb : IsBurstFor G b)
    {C₁ C₂ : List (Configuration N b.length)}
    (hC₁ : IsConfigTrail G b C₁) (hTot₁ : IsTotalTrail C₁)
    (hC₂ : IsConfigTrail G b C₂) (hTot₂ : IsTotalTrail C₂) :
    C₁ = C₂ := by
  have hpos_eq : ∀ t (ht₁ : t < C₁.length) (ht₂ : t < C₂.length),
      (C₁[t]'ht₁).pos = (C₂[t]'ht₂).pos := by
    intro t ht₁ ht₂
    funext i
    obtain ⟨p₁, _, _, hpos₁⟩ := soliton_path_of_isAcyclic hAcyc hb hC₁ hTot₁ i
    obtain ⟨p₂, _, _, hpos₂⟩ := soliton_path_of_isAcyclic hAcyc hb hC₂ hTot₂ i
    have hp_eq : p₁ = p₂ := (hAcyc.subsingleton_path _ _).elim p₁ p₂
    rw [hpos₁ t ht₁, hpos₂ t ht₂, hp_eq]
  have hlen_ge3 : ∀ {C : List (Configuration N b.length)},
      IsConfigTrail G b C → IsTotalTrail C → 3 ≤ C.length := by
    intro C hC hTot
    obtain ⟨p, hp1, hlt, _⟩ := soliton_path_of_isAcyclic hAcyc hb hC hTot ⟨0, b.length_pos⟩
    omega
  have hlen_eq : C₁.length = C₂.length := by
    have hge1 := hlen_ge3 hC₁ hTot₁
    have hge2 := hlen_ge3 hC₂ hTot₂
    rcases (isTotalTrail_iff C₁).mp hTot₁ with ⟨hne₁, hfin₁⟩
    rcases (isTotalTrail_iff C₂).mp hTot₂ with ⟨hne₂, hfin₂⟩
    by_contra hne_len
    rcases lt_or_gt_of_ne hne_len with hlt | hgt
    · have hnotfin := (hC₂.step_ge_two C₁.length hlt (by omega)).1
      have hlast : (C₁[C₁.length - 1]'(by omega)).pos = (C₁.getLast hne₁).pos := by
        rw [List.getLast_eq_getElem]
      rw [← hpos_eq (C₁.length - 1) (by omega) (by omega), hlast] at hnotfin
      exact hnotfin hfin₁
    · have hnotfin := (hC₁.step_ge_two C₂.length hgt (by omega)).1
      have hlast : (C₂[C₂.length - 1]'(by omega)).pos = (C₂.getLast hne₂).pos := by
        rw [List.getLast_eq_getElem]
      rw [hpos_eq (C₂.length - 1) (by omega) (by omega), hlast] at hnotfin
      exact hnotfin hfin₂
  have hgraph_eq : ∀ t (ht₁ : t < C₁.length) (ht₂ : t < C₂.length),
      (C₁[t]'ht₁).graph = (C₂[t]'ht₂).graph := by
    intro t
    induction t with
    | zero =>
      intro ht₁ ht₂
      rw [hC₁.init, hC₂.init]
    | succ t ih =>
      intro ht₁ ht₂
      have hupd₁ := hC₁.weightUpdate_step ht₁ (Nat.succ_pos t)
      have hupd₂ := hC₂.weightUpdate_step ht₂ (Nat.succ_pos t)
      simp only [Nat.add_sub_cancel] at hupd₁ hupd₂
      rw [ih (by omega) (by omega), hpos_eq t (by omega) (by omega), hpos_eq (t + 1) ht₁ ht₂]
        at hupd₁
      exact hupd₁.unique hupd₂
  exact List.ext_getElem hlen_eq fun t ht₁ ht₂ ↦
    Configuration.ext (hgraph_eq t ht₁ ht₂) (hpos_eq t ht₁ ht₂)

/-- Every soliton graph whose underlying simple graph `(N, E)` is acyclic is strongly
deterministic. -/
public theorem stronglyDeterministic_of_isAcyclic {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) (hAcyc : G.graph.IsAcyclic) : G.IsStronglyDeterministic := by
  rw [WeightedGraph.isStronglyDeterministic_iff]
  intro B hB
  rw [automatonIsStronglyDeterministic_iff]
  intro G' hG' b hb C₁ C₂ hC₁ hC₂
  have hgraph : G'.graph = G.graph := graph_eq_of_mem_states hG hB hG'
  have hAcyc' : G'.graph.IsAcyclic := hgraph.symm ▸ hAcyc
  have hb' : IsBurstFor G' b :=
    (isBurstFor_of_graph_eq hgraph).mpr ((isBurstSetFor_iff G B).mp hB b hb)
  exact totalConfigTrail_unique_of_isAcyclic hAcyc' hb'
    ((isTotalLegalConfigTrail_iff _ _ _).mp hC₁).1
    ((isTotalLegalConfigTrail_iff _ _ _).mp hC₁).2.2
    ((isTotalLegalConfigTrail_iff _ _ _).mp hC₂).1
    ((isTotalLegalConfigTrail_iff _ _ _).mp hC₂).2.2

/-- **Proposition 4** (`prop:tree`, `main.tex:720-732`): Every soliton graph whose underlying
simple graph `(N, E)` is a tree is strongly deterministic. -/
public theorem stronglyDeterministic_of_isTree {N : Type*} {G : WeightedGraph N}
    (hG : G.IsSolitonGraph) (hTree : G.graph.IsTree) : G.IsStronglyDeterministic :=
  stronglyDeterministic_of_isAcyclic hG hTree.isAcyclic

end Papers.arxiv_2409_06969

end
