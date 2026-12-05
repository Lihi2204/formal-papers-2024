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

public import Papers.arxiv_2409_06969.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat

/-!
# Soliton Graph Preservation and Finiteness Invariants

This module proves the fundamental structural invariants of configuration trails and multi-soliton
automata from Bordihn and Schulz, *Determinism in Multi-Soliton Automata* (`arXiv:2409.06969`,
Section 2):

## Main results

* `isSolitonGraph_of_mem_result`: Every weighted graph produced by a total legal configuration trail
  from a soliton graph is again a soliton graph (`main.tex:412`).
* `isSolitonGraph_of_mem_states` and `graph_eq_of_mem_states`: Every state in `states G B` shares
  the underlying graph of `G` and is a soliton graph.
* `finite_states`: The state set `states G B` of a soliton graph is finite (`main.tex:446`).
* `degreeOfNondeterminism_eq_iff`: Exact characterization of `degreeOfNondeterminism G B = g`.
-/

public section

namespace Papers.arxiv_2409_06969

/-- A soliton at an interior node `v` always came from an adjacent node in the previous step. -/
private theorem prev_node_of_interior {N : Type*} {G : WeightedGraph N} {b : Burst (N × N)}
    {C : List (Configuration N b.length)} (hb : IsBurstFor G b) (hC : IsConfigTrail G b C)
    {j : ℕ} (hj : j < C.length) {i : Fin b.length} {v : N}
    (hint : G.IsInterior v) (hv : (C[j]'hj).pos i = .node v) :
    ∃ (hj1 : 1 ≤ j) (u : N), G.graph.Adj u v ∧ (C[j - 1]'(by omega)).pos i = .node u := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exfalso
    rw [hC.init] at hv
    obtain ⟨_, hsym⟩ := (initialPosMap_eq_node_iff b i v).mp hv
    rw [← hsym] at hint
    exact G.not_isExterior_and_isInterior _ ⟨((isBurstFor_iff G b).mp hb i).1, hint⟩
  · refine ⟨hjpos, ?_⟩
    have hp := (isPotentialSuccessor_iff G b _ _).mp (hC.potentialSuccessor_step hj hjpos) i
    cases hprev : (C[j - 1]'(by omega)).pos i with
    | wait t =>
      cases t with
      | zero =>
        rw [hprev] at hp
        rw [hv] at hp
        cases hp
      | succ t' =>
        cases t' with
        | zero =>
          rw [hprev] at hp
          rw [hv] at hp
          cases hp
          exact False.elim
            (G.not_isExterior_and_isInterior _ ⟨((isBurstFor_iff G b).mp hb i).1, hint⟩)
        | succ t'' =>
          rw [hprev] at hp
          rw [hv] at hp
          cases hp
    | node u =>
      exact ⟨u, (hC.potentialSuccessor_step hj hjpos).adj_of_node_node hprev hv, rfl⟩

/-- A soliton at an interior node `v` moves to an adjacent node in the next step. -/
private theorem next_node_of_interior {N : Type*} {G : WeightedGraph N} {b : Burst (N × N)}
    {C : List (Configuration N b.length)} (hb : IsBurstFor G b) (hC : IsConfigTrail G b C)
    {j : ℕ} (hj : j + 1 < C.length) {i : Fin b.length} {v : N}
    (hint : G.IsInterior v) (hv : (C[j]'(Nat.lt_of_succ_lt hj)).pos i = .node v) :
    ∃ w : N, G.graph.Adj v w ∧ (C[j + 1]'hj).pos i = .node w := by
  have hp := (isPotentialSuccessor_iff G b _ _).mp
    (hC.potentialSuccessor_step hj (Nat.succ_pos j)) i
  simp only [Nat.add_sub_cancel] at hp
  rw [hv] at hp
  rcases hp with ⟨w, hadj, hw⟩ | ⟨heq, _⟩
  · exact ⟨w, hadj, hw⟩
  · exfalso
    subst heq
    exact G.not_isExterior_and_isInterior _ ⟨((isBurstFor_iff G b).mp hb i).2, hint⟩

/-- Incoming signed weight contribution of soliton `i` at interior node `v` at step `j`. -/
private def incomingDelta {N : Type*} [DecidableEq N] {m : ℕ}
    (C : List (Configuration N m)) (v : N) (j : ℕ) (hj : j < C.length) (i : Fin m) : ℤ :=
  if (C[j]'hj).pos i = .node v then
    match j with
    | 0 => 0
    | t + 1 =>
      match (C[t]'(Nat.lt_of_succ_lt hj)).pos i with
      | .node u => (3 : ℤ) - 2 * ((C[t]'(Nat.lt_of_succ_lt hj)).graph.weight u v : ℤ)
      | .wait _ => 0
  else 0

/-- Step invariant for the total weight of an interior node `v` along a legal configuration
trail. -/
private theorem interior_nodeWeight_invariant {N : Type*} [Finite N] [DecidableEq N]
    {G : WeightedGraph N} {b : Burst (N × N)} {C : List (Configuration N b.length)}
    (hb : IsBurstFor G b) (hC : IsConfigTrail G b C) (hleg : IsLegalTrail G C)
    {v : N} (hint : G.IsInterior v) :
    ∀ (j : ℕ) (hj : j < C.length),
      ((C[j]'hj).graph.nodeWeight v : ℤ) =
        (G.nodeWeight v : ℤ) + ∑ i : Fin b.length, incomingDelta C v j hj i := by
  classical
  have := Fintype.ofFinite N
  intro j
  induction j with
  | zero =>
    intro hj
    have h0 : ∀ i : Fin b.length, incomingDelta C v 0 hj i = 0 := by
      intro i
      simp [incomingDelta]
    simp only [h0, Finset.sum_const_zero, add_zero]
    rw [hC.init]
  | succ t ih =>
    intro hj
    have ht : t < C.length := Nat.lt_of_succ_lt hj
    have hupd := (isWeightUpdate_iff _ _ _ _).mp (hC.weightUpdate_step hj (Nat.succ_pos t))
    simp only [Nat.add_sub_cancel] at hupd
    have hgraph_t : (C[t]'ht).graph.graph = G.graph := hC.graph_eq ht
    have hbin_t := (WeightedGraph.isBinaryWeighted_iff _).mp (hC.isBinaryWeighted ht)
    have hleg_step := (isLegalTrail_iff G C).mp hleg (t + 1) hj (Nat.succ_pos t)
    simp only [Nat.add_sub_cancel] at hleg_step
    have hdiff :
        ((C[t + 1]'hj).graph.nodeWeight v : ℤ) - ((C[t]'ht).graph.nodeWeight v : ℤ) =
          ∑ u : N,
            if (∃ i : Fin b.length,
                ((C[t]'ht).pos i = .node v ∧ (C[t + 1]'hj).pos i = .node u) ∨
                ((C[t]'ht).pos i = .node u ∧ (C[t + 1]'hj).pos i = .node v)) ∧
                G.graph.Adj v u
            then (3 : ℤ) - 2 * ((C[t]'ht).graph.weight v u : ℤ)
            else 0 := by
      rw [(C[t + 1]'hj).graph.nodeWeight_eq_sum v, (C[t]'ht).graph.nodeWeight_eq_sum v]
      push_cast
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro u _
      have hwu := hupd.2 v u
      rw [hgraph_t] at hwu
      split_ifs with hcond
      · have hle : (C[t]'ht).graph.weight v u ≤ 3 := by
          have h12 := hbin_t v u (hgraph_t.symm ▸ hcond.2)
          rcases h12 with h1 | h2 <;> omega
        rw [hwu.1 hcond]
        omega
      · rw [hwu.2 hcond, sub_self]
    have hsol_step :
        ∀ i : Fin b.length,
          incomingDelta C v (t + 1) hj i - incomingDelta C v t ht i =
            ∑ u : N,
              if (((C[t]'ht).pos i = .node v ∧ (C[t + 1]'hj).pos i = .node u) ∨
                  ((C[t]'ht).pos i = .node u ∧ (C[t + 1]'hj).pos i = .node v)) ∧
                  G.graph.Adj v u
              then (3 : ℤ) - 2 * ((C[t]'ht).graph.weight v u : ℤ)
              else 0 := by
      intro i
      by_cases hnow : (C[t]'ht).pos i = .node v
      · obtain ⟨w, hvw, hnext⟩ := next_node_of_interior hb hC hj hint hnow
        obtain ⟨ht1, u', hu'v, hprev⟩ := prev_node_of_interior hb hC ht hint hnow
        have hne_v : (C[t + 1]'hj).pos i ≠ .node v := by
          rw [hnext]
          intro heq
          cases heq
          exact G.graph.loopless.irrefl v hvw
        have hstep2 := hC.step_ge_two (t + 1) hj (by omega)
        simp only [Nat.add_sub_cancel] at hstep2
        have hwt_ne : (C[t - 1]'(by omega)).graph.weight u' v ≠ (C[t]'ht).graph.weight v w :=
          hstep2.2.2.2.2.1 i u' v w hprev hnow hint hnext
        have htm1 : t - 1 < C.length := by omega
        have hwt_bin1 : (C[t - 1]'htm1).graph.weight u' v = 1 ∨
            (C[t - 1]'htm1).graph.weight u' v = 2 :=
          (WeightedGraph.isBinaryWeighted_iff _).mp (hC.isBinaryWeighted htm1)
            u' v ((hC.graph_eq htm1).symm ▸ hu'v)
        have hwt_bin2 : (C[t]'ht).graph.weight v w = 1 ∨ (C[t]'ht).graph.weight v w = 2 :=
          hbin_t v w (hgraph_t.symm ▸ hvw)
        have hsum_single :
            (∑ u : N,
              if (((C[t]'ht).pos i = .node v ∧ (C[t + 1]'hj).pos i = .node u) ∨
                  ((C[t]'ht).pos i = .node u ∧ (C[t + 1]'hj).pos i = .node v)) ∧
                  G.graph.Adj v u
              then (3 : ℤ) - 2 * ((C[t]'ht).graph.weight v u : ℤ)
              else 0) = (3 : ℤ) - 2 * ((C[t]'ht).graph.weight v w : ℤ) := by
          rw [Finset.sum_eq_single w]
          · simp [hnow, hnext, hvw]
          · intro u _ huw
            refine ite_eq_right_iff.mpr fun hcond ↦ ?_
            exfalso
            rcases hcond with ⟨⟨_, hu⟩ | ⟨_, hvv⟩, _⟩
            · rw [hnext] at hu
              cases hu
              exact huw rfl
            · exact hne_v hvv
          · intro hmem
            exact absurd (Finset.mem_univ w) hmem
        rw [hsum_single]
        have hinc_next : incomingDelta C v (t + 1) hj i = 0 := by
          simp [incomingDelta, hne_v]
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht1)
        have hprev' : (C[t']'(Nat.lt_of_succ_lt ht)).pos i = .node u' := by simpa using hprev
        have hwt_ne' :
            (C[t']'(Nat.lt_of_succ_lt ht)).graph.weight u' v ≠ (C[t' + 1]'ht).graph.weight v w := by
          simpa using hwt_ne
        have hwt_bin1' : (C[t']'(Nat.lt_of_succ_lt ht)).graph.weight u' v = 1 ∨
            (C[t']'(Nat.lt_of_succ_lt ht)).graph.weight u' v = 2 := by
          simpa using hwt_bin1
        have hwt_bin2' : (C[t' + 1]'ht).graph.weight v w = 1 ∨
            (C[t' + 1]'ht).graph.weight v w = 2 := by
          simpa using hwt_bin2
        have hinc_curr : incomingDelta C v (t' + 1) ht i =
            (3 : ℤ) - 2 * ((C[t']'(Nat.lt_of_succ_lt ht)).graph.weight u' v : ℤ) := by
          simp [incomingDelta, hnow, hprev']
        rw [hinc_next, hinc_curr]
        rcases hwt_bin1' with h1 | h1 <;> rcases hwt_bin2' with h2 | h2 <;>
          simp only [h1, h2] at hwt_ne' ⊢ <;> omega
      · by_cases hnext : (C[t + 1]'hj).pos i = .node v
        · obtain ⟨_, u₀, hu₀v, hprev⟩ := prev_node_of_interior hb hC hj hint hnext
          simp only [Nat.add_sub_cancel] at hprev
          have hsum_single :
              (∑ u : N,
                if (((C[t]'ht).pos i = .node v ∧ (C[t + 1]'hj).pos i = .node u) ∨
                    ((C[t]'ht).pos i = .node u ∧ (C[t + 1]'hj).pos i = .node v)) ∧
                    G.graph.Adj v u
                then (3 : ℤ) - 2 * ((C[t]'ht).graph.weight v u : ℤ)
                else 0) = (3 : ℤ) - 2 * ((C[t]'ht).graph.weight v u₀ : ℤ) := by
            rw [Finset.sum_eq_single u₀]
            · simp [hprev, hnext, hu₀v.symm]
            · intro u _ huu₀
              refine ite_eq_right_iff.mpr fun hcond ↦ ?_
              exfalso
              rcases hcond with ⟨⟨hvv, _⟩ | ⟨hu, _⟩, _⟩
              · exact hnow hvv
              · rw [hprev] at hu
                cases hu
                exact huu₀ rfl
            · intro hmem
              exact absurd (Finset.mem_univ u₀) hmem
          rw [hsum_single]
          have hinc_curr : incomingDelta C v t ht i = 0 := by
            simp [incomingDelta, hnow]
          have hinc_next : incomingDelta C v (t + 1) hj i =
              (3 : ℤ) - 2 * ((C[t]'ht).graph.weight u₀ v : ℤ) := by
            simp [incomingDelta, hnext, hprev]
          rw [hinc_next, hinc_curr, sub_zero, (C[t]'ht).graph.weight_symm u₀ v]
        · have hinc_curr : incomingDelta C v t ht i = 0 := by simp [incomingDelta, hnow]
          have hinc_next : incomingDelta C v (t + 1) hj i = 0 := by simp [incomingDelta, hnext]
          rw [hinc_next, hinc_curr, sub_self]
          symm
          apply Finset.sum_eq_zero
          intro u _
          refine ite_eq_right_iff.mpr fun hcond ↦ ?_
          exfalso
          rcases hcond with ⟨⟨h1, _⟩ | ⟨_, h2⟩, _⟩
          · exact hnow h1
          · exact hnext h2
    have hswap :
        (∑ i : Fin b.length, (incomingDelta C v (t + 1) hj i - incomingDelta C v t ht i)) =
          ((C[t + 1]'hj).graph.nodeWeight v : ℤ) - ((C[t]'ht).graph.nodeWeight v : ℤ) := by
      simp_rw [hsol_step]
      rw [Finset.sum_comm, hdiff]
      apply Finset.sum_congr rfl
      intro u _
      by_cases hcond :
          (∃ i : Fin b.length,
            ((C[t]'ht).pos i = .node v ∧ (C[t + 1]'hj).pos i = .node u) ∨
            ((C[t]'ht).pos i = .node u ∧ (C[t + 1]'hj).pos i = .node v)) ∧
            G.graph.Adj v u
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        rcases hcond with ⟨⟨i₀, hi₀⟩, hvu⟩
        rw [Finset.sum_eq_single i₀]
        · exact ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hi₀, hvu⟩ h)
        · intro i _ hne
          refine ite_eq_right_iff.mpr fun hi ↦ ?_
          exfalso
          rcases hi₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact hleg_step.1 i i₀ v hne h3 h1 (h4.trans h2.symm)
          · rcases hleg_step.2 i₀ i v u h1 h3 hvu with hne1 | hne2
            · exact hne1 h2
            · exact hne2 h4
          · rcases hleg_step.2 i i₀ v u h3 h1 hvu with hne1 | hne2
            · exact hne1 h4
            · exact hne2 h2
          · exact hleg_step.1 i i₀ u hne h3 h1 (h4.trans h2.symm)
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        apply Finset.sum_eq_zero
        intro i _
        refine ite_eq_right_iff.mpr fun hi ↦ ?_
        exact absurd ⟨⟨i, hi.1⟩, hi.2⟩ hcond
    rw [Finset.sum_sub_distrib] at hswap
    have iht := ih ht
    omega

/-- Every weighted graph in `result G b` is again a soliton graph (`main.tex:412`). -/
public theorem isSolitonGraph_of_mem_result {N : Type*} {G G' : WeightedGraph N}
    {b : Burst (N × N)} (hG : G.IsSolitonGraph) (hb : IsBurstFor G b) (hG' : G' ∈ result G b) :
    G'.IsSolitonGraph := by
  classical
  have := hG.finite_nodes
  rcases (mem_result_iff G G' b).mp hG' with ⟨C, htot, hne, hlast⟩
  rcases (isTotalLegalConfigTrail_iff G b C).mp htot with ⟨hC, hleg, hfin_ex⟩
  rcases (isTotalTrail_iff C).mp hfin_ex with ⟨_, hfin⟩
  have hlen : 0 < C.length := hC.nonempty
  have hlast_idx : C[C.length - 1]'(by omega) = C.getLast hne := by
    rw [List.getLast_eq_getElem]
  have hgraph_eq : G'.graph = G.graph := by
    rw [← hlast, ← hlast_idx]
    exact hC.graph_eq (by omega)
  have hdeg_eq : ∀ n, G'.nodeDegree n = G.nodeDegree n :=
    WeightedGraph.nodeDegree_of_graph_eq hgraph_eq
  have hbin : G'.IsBinaryWeighted := by
    rw [← hlast, ← hlast_idx]
    exact hC.isBinaryWeighted (by omega)
  refine {
    finite_nodes := hG.finite_nodes
    nonempty_nodes := hG.nonempty_nodes
    degree_bounds := fun n ↦ by rw [hdeg_eq]; exact hG.degree_bounds n
    exterior_weight := fun n hex ↦ by
      obtain ⟨v, hadj⟩ := hG.exists_adj n
      have hadj' : G'.graph.Adj n v := hgraph_eq.symm ▸ hadj
      rw [G'.nodeWeight_of_isExterior hex hadj']
      exact (WeightedGraph.isBinaryWeighted_iff _).mp hbin n v hadj'
    interior_weight := fun n hint ↦ by
      have hint' : G.IsInterior n := (WeightedGraph.isInterior_of_graph_eq hgraph_eq).mp hint
      have hinv := interior_nodeWeight_invariant hb hC hleg hint' (C.length - 1) (by omega)
      have hzero : ∀ i : Fin b.length, incomingDelta C n (C.length - 1) (by omega) i = 0 := by
        intro i
        have hpi : (C[C.length - 1]'(by omega)).pos i = .wait 0 := by
          rw [hlast_idx]
          exact (isFinalPosMap_iff _).mp hfin i
        simp [incomingDelta, hpi]
      simp only [hzero, Finset.sum_const_zero, add_zero] at hinv
      have hwt : (C[C.length - 1]'(by omega)).graph.nodeWeight n = G.nodeWeight n := by omega
      rw [hdeg_eq, ← hlast, ← hlast_idx, hwt]
      exact hG.interior_weight n hint'
    component_has_exterior := fun c ↦ by
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ u =>
        obtain ⟨e, hecomp, hex⟩ := hG.component_has_exterior (G.graph.connectedComponentMk u)
        refine ⟨e, ?_, (WeightedGraph.isExterior_of_graph_eq hgraph_eq).mpr hex⟩
        rw [SimpleGraph.ConnectedComponent.eq] at hecomp ⊢
        simpa [hgraph_eq] using hecomp
  }

/-- Every state in `states G B` has the same underlying graph `G.graph` and is a soliton graph. -/
public theorem isSolitonGraph_and_graph_eq_of_mem_states {N : Type*} {G G' : WeightedGraph N}
    {B : Set (Burst (N × N))} (hG : G.IsSolitonGraph) (hB : IsBurstSetFor G B)
    (hG' : G' ∈ states G B) : G'.IsSolitonGraph ∧ G'.graph = G.graph := by
  refine states_induction (P := fun H ↦ H.IsSolitonGraph ∧ H.graph = G.graph) ⟨hG, rfl⟩ ?_ hG'
  rintro G₀ ⟨hG₀sol, hG₀gr⟩ b hb G₁ hmem
  have hb₀ : IsBurstFor G₀ b :=
    (isBurstFor_of_graph_eq hG₀gr).mpr ((isBurstSetFor_iff G B).mp hB b hb)
  have hsol₁ : G₁.IsSolitonGraph := isSolitonGraph_of_mem_result hG₀sol hb₀ hmem
  rcases (mem_result_iff G₀ G₁ b).mp hmem with ⟨C, htot, hne, hlast⟩
  have hC := ((isTotalLegalConfigTrail_iff G₀ b C).mp htot).1
  have hlen : 0 < C.length := hC.nonempty
  have hgr₁ : G₁.graph = G₀.graph := by
    rw [← hlast, List.getLast_eq_getElem]
    exact hC.graph_eq (by omega)
  exact ⟨hsol₁, hgr₁.trans hG₀gr⟩

/-- Every reachable state `G' ∈ states G B` is a soliton graph. -/
public theorem isSolitonGraph_of_mem_states {N : Type*} {G G' : WeightedGraph N}
    {B : Set (Burst (N × N))} (hG : G.IsSolitonGraph) (hB : IsBurstSetFor G B)
    (hG' : G' ∈ states G B) : G'.IsSolitonGraph :=
  (isSolitonGraph_and_graph_eq_of_mem_states hG hB hG').1

/-- Every reachable state `G' ∈ states G B` has the same underlying graph `G.graph`. -/
public theorem graph_eq_of_mem_states {N : Type*} {G G' : WeightedGraph N}
    {B : Set (Burst (N × N))} (hG : G.IsSolitonGraph) (hB : IsBurstSetFor G B)
    (hG' : G' ∈ states G B) : G'.graph = G.graph :=
  (isSolitonGraph_and_graph_eq_of_mem_states hG hB hG').2

/-- The set of binary-weighted graphs with fixed underlying graph `G.graph` is finite when `N` is
finite. -/
public theorem finite_same_graph_binary {N : Type*} (G : WeightedGraph N) [Finite N] :
    ({G' : WeightedGraph N | G'.graph = G.graph ∧ G'.IsBinaryWeighted}).Finite := by
  classical
  have := Fintype.ofFinite N
  let S : Set (WeightedGraph N) := {G' | G'.graph = G.graph ∧ G'.IsBinaryWeighted}
  let φ : S → (N → N → Fin 3) := fun ⟨G', _, hbin⟩ u v ↦
    ⟨G'.weight u v, by
      by_cases hadj : G'.graph.Adj u v
      · rcases (WeightedGraph.isBinaryWeighted_iff _).mp hbin u v hadj with h1 | h2 <;> omega
      · rw [G'.weight_of_not_adj hadj]; omega⟩
  have hinj : Function.Injective φ := by
    rintro ⟨G₁, hgr₁, _⟩ ⟨G₂, hgr₂, _⟩ heq
    apply Subtype.ext
    apply WeightedGraph.ext (hgr₁.trans hgr₂.symm)
    funext u v
    have := congrFun (congrFun heq u) v
    exact congrArg Fin.val this
  exact Set.finite_coe_iff.mp (Finite.of_injective φ hinj)

/-- Every `result G b` is finite when `N` is finite. -/
public theorem finite_result {N : Type*} (G : WeightedGraph N) [Finite N] (b : Burst (N × N)) :
    (result G b).Finite := by
  refine (finite_same_graph_binary G).subset ?_
  intro G' hmem
  rcases (mem_result_iff G G' b).mp hmem with ⟨C, htot, hne, hlast⟩
  have hC := ((isTotalLegalConfigTrail_iff G b C).mp htot).1
  have hlen : 0 < C.length := hC.nonempty
  rw [← hlast, List.getLast_eq_getElem]
  exact ⟨hC.graph_eq (by omega), hC.isBinaryWeighted (by omega)⟩

/-- The state set `states G B` of a soliton graph is finite (`main.tex:446`). -/
public theorem finite_states {N : Type*} (G : WeightedGraph N) (B : Set (Burst (N × N)))
    (hG : G.IsSolitonGraph) (hB : IsBurstSetFor G B) : (states G B).Finite := by
  have := hG.finite_nodes
  refine (finite_same_graph_binary G).subset ?_
  intro G' hG'
  obtain ⟨hsol', hgr'⟩ := isSolitonGraph_and_graph_eq_of_mem_states hG hB hG'
  exact ⟨hgr', hsol'.isBinaryWeighted⟩

/-- Characterization of `degreeOfNondeterminism G B = g` for a soliton graph `G`. -/
public theorem degreeOfNondeterminism_eq_iff {N : Type*} {G : WeightedGraph N}
    {B : Set (Burst (N × N))} (hG : G.IsSolitonGraph) (hB : IsBurstSetFor G B)
    {g : ℕ} (hg : 1 ≤ g) :
    degreeOfNondeterminism G B = g ↔
      (∀ G' ∈ states G B, ∀ b ∈ B, (result G' b).ncard ≤ g) ∧
      (∀ g', 1 ≤ g' → (∀ G' ∈ states G B, ∀ b ∈ B, (result G' b).ncard ≤ g') → g ≤ g') := by
  have := hG.finite_nodes
  let S : Set ℕ := {k | 1 ≤ k ∧ ∀ G' ∈ states G B, ∀ b ∈ B, (result G' b).ncard ≤ k}
  have hS_ne : S.Nonempty := by
    let U := {H : WeightedGraph N | H.graph = G.graph ∧ H.IsBinaryWeighted}
    have hUfin : U.Finite := finite_same_graph_binary G
    refine ⟨max 1 U.ncard, le_max_left _ _, fun G' hG' b _ ↦ ?_⟩
    have hgr' : G'.graph = G.graph := graph_eq_of_mem_states hG hB hG'
    have hsub : result G' b ⊆ U := by
      intro H hmem
      rcases (mem_result_iff G' H b).mp hmem with ⟨C, htot, hne, hlast⟩
      have hC := ((isTotalLegalConfigTrail_iff G' b C).mp htot).1
      have hlen : 0 < C.length := hC.nonempty
      rw [← hlast, List.getLast_eq_getElem]
      exact ⟨(hC.graph_eq (by omega)).trans hgr', hC.isBinaryWeighted (by omega)⟩
    exact (Set.ncard_le_ncard hsub hUfin).trans (le_max_right _ _)
  rw [degreeOfNondeterminism_eq_sInf]
  change sInf S = g ↔ _
  constructor
  · intro heq
    have hmem : g ∈ S := heq ▸ Nat.sInf_mem hS_ne
    exact ⟨hmem.2, fun g' hg' hbound ↦ heq ▸ Nat.sInf_le ⟨hg', hbound⟩⟩
  · rintro ⟨hbound, hmin⟩
    exact le_antisymm (Nat.sInf_le ⟨hg, hbound⟩)
      (hmin (sInf S) (Nat.sInf_mem hS_ne).1 (Nat.sInf_mem hS_ne).2)

end Papers.arxiv_2409_06969

end
