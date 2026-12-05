module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Allocation of
   Indivisible Items with a Common Preference Graph: Minimizing Total Dissatisfaction",
   arXiv:2402.00921, https://arxiv.org/abs/2402.00921. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.Programs
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Papers.arxiv_2402_00921.Defs
public import Papers.arxiv_2402_00921.Preliminaries
public import Papers.arxiv_2402_00921.OutTree
import CslibFrontier.Algorithms.WordRAM.DFS.CSR
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# Linear-Time Word-RAM Algorithms (Theorem 8 and Observation 12)

Formalizes the linear-time Word-RAM algorithms (`Cslib.WordRAM`, `.standard` basis on CSR
graphs `Cslib.Algorithms.WordRAM.DFS.Graph`) from `arXiv:2402.00921`:

## Main definitions

* `Papers.arxiv_2402_00921.csrDigraph`: directed graph on `Fin G.n` associated to a CSR graph
  `G : Cslib.Algorithms.WordRAM.DFS.Graph`.
* `Papers.arxiv_2402_00921.twoAgentWords`, `twoAgentCode`, `twoAgentProgram`,
  `twoAgentOptVal`, `twoAgentOptCode`, `twoAgentOptProgram`: linear-time `O(|V| + |A|)` Word-RAM
  solvers for `k = 2` agents (**Theorem `th:2agents`**, Theorem 8).
* `Papers.arxiv_2402_00921.encodeCSRK`, `wordBoundK`: CSR-plus-`k` input encoding for
  variable-`k` Word-RAM solvers.
* `Papers.arxiv_2402_00921.outTreeBFSWords`, `outTreeBFSCode`, `outTreeBFSProgram`: linear-time
  `O(|V| + |A|)` (hence `O(|V|)` on out-trees) Word-RAM BFS solver for **Observation
  `th:same-tree-const-MINSUM`** (Observation 12).

## Main results

* `Papers.arxiv_2402_00921.isPolytree_csr_m_eq_pred`,
  `Papers.arxiv_2402_00921.isPolyforest_csr_m_le_n`: arc-count bounds `G.m + 1 = G.n` on
  simple polytrees and `G.m ≤ G.n` on simple polyforests, converting `O(|V| + |A|)` to `O(|V|)`.
* `Papers.arxiv_2402_00921.computesListInTime_twoAgentProgram`,
  `Papers.arxiv_2402_00921.computesInTime_twoAgentOptProgram`,
  `Papers.arxiv_2402_00921.twoAgentWords_decode_isOptimal`: **Theorem `th:2agents`** on the
  Word RAM in `≤ 16 * (G.n + G.m + 1)` / `≤ 28 * (G.n + G.m + 1)` instructions.
* `Papers.arxiv_2402_00921.computesListInTime_outTreeBFSProgram`,
  `Papers.arxiv_2402_00921.outTreeBFSWords_eq_outTreeAllocation`: **Observation
  `th:same-tree-const-MINSUM`** on the Word RAM in `≤ 64 * (G.n + G.m + 1)` instructions
  (`≤ 128 * (G.n + 1)` on out-trees).

## References

* N. Chiarelli, C. Dallard, A. Darmann, S. Lendl, M. Milanič, P. Muršič, U. Pferschy,
  *Allocation of Indivisible Items with a Common Preference Graph: Minimizing Total
  Dissatisfaction*, arXiv:2402.00921, Sections 3–4.
-/

namespace Papers.arxiv_2402_00921

open Relation Cslib.WordRAM Cslib.Algorithms.WordRAM.DFS Cslib.Algorithms.WordRAM.DFS.Reg

/-! ### Register aliases (free slots in the 28-register DFS layout) -/

private abbrev rM : Fin 28 := ⟨2, by decide⟩
private abbrev rK : Fin 28 := ⟨4, by decide⟩
private abbrev rAux : Fin 28 := ⟨5, by decide⟩

public section

/-! ### CSR graph bridge and tree/forest arc-count bounds -/

/-- Digraph on `Fin G.n` represented by a CSR graph `G : Cslib.Algorithms.WordRAM.DFS.Graph`. -/
def csrDigraph (G : Cslib.Algorithms.WordRAM.DFS.Graph) : Digraph (Fin G.n) where
  Adj u v := v ∈ G.adj u

theorem csrDigraph_adj (G : Cslib.Algorithms.WordRAM.DFS.Graph) (u v : Fin G.n) :
    (csrDigraph G).Adj u v ↔ v ∈ G.adj u := by rfl

theorem isSource_csrDigraph_iff (G : Cslib.Algorithms.WordRAM.DFS.Graph) (v : Fin G.n) :
    IsSource (csrDigraph G) v ↔ ∀ u : Fin G.n, v ∉ G.adj u := by
  rw [isSource_iff]; rfl

/-- `csrOffset adj u` equals the sum of out-degrees over vertices with index `< u`. -/
theorem csrOffset_eq_sum (N : ℕ) (adj : Fin N → List (Fin N)) (u : ℕ) (hu : u ≤ N) :
    csrOffset adj u = ∑ i : Fin N, if i.val < u then (adj i).length else 0 := by
  induction u with
  | zero => simp [csrOffset_zero]
  | succ u ih =>
    rw [csrOffset_succ adj (by omega), ih (by omega)]
    let uFin : Fin N := ⟨u, by omega⟩
    have hterm : ∀ i : Fin N,
        (if i.val < u + 1 then (adj i).length else 0) =
        (if i.val < u then (adj i).length else 0) +
        (if i = uFin then (adj i).length else 0) := by
      intro i
      by_cases h1 : i.val < u
      · have hne : i ≠ uFin := fun h => by have := congrArg Fin.val h; dsimp [uFin] at this; omega
        simp [h1, show i.val < u + 1 by omega, hne]
      · by_cases h2 : i = uFin
        · subst h2; simp [uFin]
        · have hgt : ¬ i.val < u + 1 := by
            intro hlt; exact h2 (Fin.ext (by dsimp [uFin]; omega))
          simp [h1, h2, hgt]
    have hsplit : (∑ i : Fin N, if i.val < u + 1 then (adj i).length else 0) =
        (∑ i : Fin N, if i.val < u then (adj i).length else 0) + (adj uFin).length := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    exact hsplit.symm

theorem csr_m_eq_sum_length (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    G.m = ∑ u : Fin G.n, (G.adj u).length := by
  have h := csrOffset_eq_sum G.n G.adj G.n le_rfl
  simpa [Cslib.Algorithms.WordRAM.DFS.Graph.m] using h

/-- Every flat CSR edge index `i < G.m` decomposes uniquely as `csrOffset G.adj u + k` with
`k < (G.adj u).length`. -/
theorem exists_csr_index_of_lt_m (G : Cslib.Algorithms.WordRAM.DFS.Graph) {i : ℕ} (hi : i < G.m) :
    ∃ (u : Fin G.n) (k : ℕ), k < (G.adj u).length ∧ csrOffset G.adj u.val + k = i := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ G.n), i < csrOffset G.adj r →
      ∃ (u : Fin G.n) (k : ℕ), k < (G.adj u).length ∧ csrOffset G.adj u.val + k = i from
    h G.n le_rfl hi
  intro r
  induction r with
  | zero => intro _ h0; simp [csrOffset_zero] at h0
  | succ r ih =>
    intro hr hlt
    by_cases hprev : i < csrOffset G.adj r
    · exact ih (by omega) hprev
    · refine ⟨⟨r, by omega⟩, i - csrOffset G.adj r, ?_, by dsimp only; omega⟩
      have hsucc := csrOffset_succ G.adj (by omega : r < G.n)
      omega

/-- On any simple CSR polytree (`0 < G.n`), the arc count satisfies `G.m + 1 = G.n`. -/
theorem isPolytree_csr_m_eq_pred (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hnodup : ∀ u : Fin G.n, (G.adj u).Nodup) (hT : IsPolytree (csrDigraph G)) :
    G.m + 1 = G.n := by
  classical
  have hdag := hT.isDAG
  have htree := hT.isTree
  have hedge := htree.card_edgeFinset
  rw [Fintype.card_fin] at hedge
  let arcs : Finset (Fin G.n × Fin G.n) := Finset.univ.filter fun p => p.2 ∈ G.adj p.1
  have harcs_card : arcs.card = G.m := by
    rw [csr_m_eq_sum_length]
    let pairEmb (u : Fin G.n) : Fin G.n ↪ Fin G.n × Fin G.n :=
      ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩
    have hbi : arcs =
        Finset.univ.biUnion fun u : Fin G.n => (G.adj u).toFinset.map (pairEmb u) := by
      ext ⟨u, v⟩
      simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, List.mem_toFinset, pairEmb]
      exact ⟨fun h => ⟨u, v, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_map, List.toFinset_card_of_nodup (hnodup u)]
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, pairEmb] at hp1 hp2
      obtain ⟨_, -, rfl⟩ := hp1
      obtain ⟨_, -, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  have hbij : arcs.card = (underlying (csrDigraph G)).edgeFinset.card := by
    refine Finset.card_nbij (fun p => s(p.1, p.2)) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      (fun e he => ?_)
    · rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, underlying_adj]
      have hadj : (csrDigraph G).Adj p.1 p.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      exact ⟨hdag.ne_of_adj hadj, Or.inl hadj⟩
    · have h1 : (csrDigraph G).Adj p₁.1 p₁.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have h2 : (csrDigraph G).Adj p₂.1 p₂.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exfalso
        exact (isDAG_iff.mp hdag) p₁.1
          (TransGen.tail (TransGen.single h1) (ha ▸ hb ▸ h2))
    · induction e using Sym2.ind with
      | _ u v =>
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          underlying_adj] at he
        rcases he.2 with huv | hvu
        · exact ⟨(u, v), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩), rfl⟩
        · exact ⟨(v, u), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩),
            Sym2.eq_swap⟩
  omega

/-- On any simple CSR polyforest, the arc count satisfies `G.m ≤ G.n`. -/
theorem isPolyforest_csr_m_le_n (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hnodup : ∀ u : Fin G.n, (G.adj u).Nodup) (hF : IsPolyforest (csrDigraph G)) :
    G.m ≤ G.n := by
  classical
  have hdag := hF.isDAG
  have hacyc := hF.isAcyclic
  let H := underlying (csrDigraph G)
  have : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun c => by
      obtain ⟨v, rfl⟩ := c.exists_rep; exact ⟨v, rfl⟩
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let arcs : Finset (Fin G.n × Fin G.n) := Finset.univ.filter fun p => p.2 ∈ G.adj p.1
  have harcs_card : arcs.card = G.m := by
    rw [csr_m_eq_sum_length]
    let pairEmb (u : Fin G.n) : Fin G.n ↪ Fin G.n × Fin G.n :=
      ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩
    have hbi : arcs =
        Finset.univ.biUnion fun u : Fin G.n => (G.adj u).toFinset.map (pairEmb u) := by
      ext ⟨u, v⟩
      simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, List.mem_toFinset, pairEmb]
      exact ⟨fun h => ⟨u, v, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h⟩
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_map, List.toFinset_card_of_nodup (hnodup u)]
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map, pairEmb] at hp1 hp2
      obtain ⟨_, -, rfl⟩ := hp1
      obtain ⟨_, -, heq⟩ := hp2
      exact hne (Prod.mk.inj heq).1.symm
  have hbij : arcs.card = H.edgeFinset.card := by
    refine Finset.card_nbij (fun p => s(p.1, p.2)) (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      (fun e he => ?_)
    · rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, underlying_adj]
      have hadj : (csrDigraph G).Adj p.1 p.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      exact ⟨hdag.ne_of_adj hadj, Or.inl hadj⟩
    · have h1 : (csrDigraph G).Adj p₁.1 p₁.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
      have h2 : (csrDigraph G).Adj p₂.1 p₂.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exfalso
        exact (isDAG_iff.mp hdag) p₁.1 (TransGen.tail (TransGen.single h1) (ha ▸ hb ▸ h2))
    · induction e using Sym2.ind with
      | _ u v =>
        rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          underlying_adj] at he
        rcases he.2 with huv | hvu
        · exact ⟨(u, v), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩), rfl⟩
        · exact ⟨(v, u), Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩),
            Sym2.eq_swap⟩
  have hcomp_edges : H.edgeFinset.card ≤ Fintype.card (Fin G.n) := by
    have hpart : H.edgeFinset = Finset.univ.biUnion fun c : H.ConnectedComponent =>
        (H.induce {v : Fin G.n | H.connectedComponentMk v = c}).edgeFinset.map
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro huv
          refine ⟨H.connectedComponentMk u, s(⟨u, rfl⟩, ⟨v, ?_⟩), ?_, rfl⟩
          · exact (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)).symm
          · exact huv
        · rintro ⟨c, e', he', heq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            change s(a.1, b.1) = s(u, v) at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
    have hcard_le : H.edgeFinset.card ≤ ∑ c : H.ConnectedComponent,
        (H.induce {v : Fin G.n | H.connectedComponentMk v = c}).edgeFinset.card := by
      rw [hpart]
      refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [Finset.card_map]
    have htree_c : ∀ c : H.ConnectedComponent,
        (H.induce {v : Fin G.n | H.connectedComponentMk v = c}).edgeFinset.card ≤
          Fintype.card ↑{v : Fin G.n | H.connectedComponentMk v = c} := by
      intro c
      let Sc : Set (Fin G.n) := {v : Fin G.n | H.connectedComponentMk v = c}
      let Hc := H.induce Sc
      have hconn : Hc.Connected := by
        obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
        have : Nonempty Sc := ⟨⟨v₀, hv₀⟩⟩
        refine SimpleGraph.Connected.mk fun a b => ?_
        have hreach : H.Reachable a.1 b.1 :=
          SimpleGraph.ConnectedComponent.exact (a.2.trans b.2.symm)
        obtain ⟨w⟩ := hreach
        refine ⟨w.induce Sc fun x hx => ?_⟩
        have hax : H.Reachable a.1 x := ⟨w.takeUntil x hx⟩
        exact (SimpleGraph.ConnectedComponent.sound hax).symm.trans a.2
      have hacyc_c : Hc.IsAcyclic := by
        intro u p hp
        let emb : Hc ↪g H :=
          { toFun := Subtype.val
            inj' := Subtype.val_injective
            map_rel_iff' := fun {_ _} => Iff.rfl }
        have hmap : (p.map emb.toHom).IsCycle := by
          rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨⟨?_⟩, ?_, ?_⟩
          · rw [SimpleGraph.Walk.edges_map]
            exact hp.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
          · intro hnil
            exact hp.not_nil ((SimpleGraph.Walk.nil_map_iff emb.toHom).mp
              (hnil ▸ SimpleGraph.Walk.Nil.nil))
          · rw [SimpleGraph.Walk.support_map, ← List.map_tail]
            exact hp.support_nodup.map Subtype.val_injective
        exact hacyc (p.map emb.toHom) hmap
      have hcard_eq := (SimpleGraph.IsTree.mk hconn hacyc_c).card_edgeFinset
      dsimp only [Hc, Sc] at hcard_eq
      omega
    have hsum_v : (∑ c : H.ConnectedComponent,
        Fintype.card ↑{v : Fin G.n | H.connectedComponentMk v = c}) = Fintype.card (Fin G.n) := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun x => x.2.1
          invFun := fun v => ⟨H.connectedComponentMk v, ⟨v, rfl⟩⟩
          left_inv := fun ⟨c, ⟨v, hv⟩⟩ => by subst hv; rfl
          right_inv := fun _ => rfl }
    exact hcard_le.trans ((Finset.sum_le_sum fun c _ => htree_c c).trans_eq hsum_v)
  rw [Fintype.card_fin] at hcomp_edges
  omega

/-! ### Theorem 8 (`th:2agents`): `O(|V| + |A|)` Word-RAM solver for `k = 2` -/

/-- Output list for Theorem 8: assigns `0` to every source of `csrDigraph G` and `1` to every
non-source. -/
@[expose] def twoAgentWords (G : Cslib.Algorithms.WordRAM.DFS.Graph) : List ℕ :=
  (List.finRange G.n).map fun v =>
    if (List.finRange G.n).any (fun u => decide (v ∈ G.adj u)) then 1 else 0

theorem length_twoAgentWords (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    (twoAgentWords G).length = G.n := by
  simp [twoAgentWords]

/-- Optimal total dissatisfaction for `k = 2` on a DAG: the number of sources of `csrDigraph G`. -/
@[expose] def twoAgentOptVal (G : Cslib.Algorithms.WordRAM.DFS.Graph) : ℕ :=
  (List.finRange G.n).countP fun v =>
    !((List.finRange G.n).any fun u => decide (v ∈ G.adj u))

theorem twoAgentWords_getElem_eq_zero_iff (G : Cslib.Algorithms.WordRAM.DFS.Graph) (v : Fin G.n) :
    (twoAgentWords G)[v.val]'(by simp [twoAgentWords]) = 0 ↔ IsSource (csrDigraph G) v := by
  simp only [twoAgentWords, List.getElem_map, List.getElem_finRange, isSource_csrDigraph_iff]
  constructor
  · intro h u hu
    have hyes : (List.finRange G.n).any (fun x => decide (v ∈ G.adj x)) = true :=
      List.any_eq_true.mpr ⟨u, List.mem_finRange u, decide_eq_true hu⟩
    simp [hyes] at h
  · intro hno
    have hfalse : (List.finRange G.n).any (fun x => decide (v ∈ G.adj x)) = false :=
      List.any_eq_false.mpr fun u _ => by simpa using hno u
    simp [hfalse]

theorem twoAgentWords_getElem_eq_one_iff (G : Cslib.Algorithms.WordRAM.DFS.Graph) (v : Fin G.n) :
    (twoAgentWords G)[v.val]'(by simp [twoAgentWords]) = 1 ↔ ¬ IsSource (csrDigraph G) v := by
  simp only [twoAgentWords, List.getElem_map, List.getElem_finRange, isSource_csrDigraph_iff]
  constructor
  · intro h hno
    have hfalse : (List.finRange G.n).any (fun x => decide (v ∈ G.adj x)) = false :=
      List.any_eq_false.mpr fun u _ => by simpa using hno u
    simp [hfalse] at h
  · intro h
    push Not at h
    obtain ⟨u, hu⟩ := h
    have hyes : (List.finRange G.n).any (fun x => decide (v ∈ G.adj x)) = true :=
      List.any_eq_true.mpr ⟨u, List.mem_finRange u, decide_eq_true hu⟩
    simp [hyes]

theorem twoAgentOptVal_eq_card_sources (G : Cslib.Algorithms.WordRAM.DFS.Graph) :
    twoAgentOptVal G = (sources (csrDigraph G)).card := by
  classical
  unfold twoAgentOptVal
  rw [List.countP_eq_length_filter]
  have hcard : (sources (csrDigraph G)).card =
      ((List.finRange G.n).filter fun v =>
        !((List.finRange G.n).any fun u => decide (v ∈ G.adj u))).toFinset.card := by
    congr 1
    ext v
    simp only [mem_sources, isSource_csrDigraph_iff, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, true_and, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq,
      forall_true_left]
  rw [hcard, List.toFinset_card_of_nodup ((List.nodup_finRange G.n).filter _)]

/-- Decoding `twoAgentWords G` yields a good and optimal 2-agent allocation on every finite DAG
`csrDigraph G` (**Theorem `th:2agents`**). -/
theorem twoAgentWords_decode_isOptimal (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hG : IsDAG (csrDigraph G)) :
    let π : Allocation (Fin G.n) (Fin 2) :=
      Allocation.ofLabeling fun v =>
        if (twoAgentWords G)[v.val]'(by simp [twoAgentWords]) = 0 then some 0 else some 1
    IsGood (csrDigraph G) π ∧ IsOptimal (csrDigraph G) π := by
  classical
  dsimp only
  set π : Allocation (Fin G.n) (Fin 2) :=
    Allocation.ofLabeling fun v =>
      if (twoAgentWords G)[v.val]'(by simp [twoAgentWords]) = 0 then some 0 else some 1
  have hgood : IsGood (csrDigraph G) π := by
    rw [isGood_iff_card_dominatingAgents]
    intro v
    by_cases hs : IsSource (csrDigraph G) v
    · have hpred : predClosed (csrDigraph G) v = {v} := by
        ext u
        simp only [mem_predClosed, Finset.mem_singleton]
        constructor
        · intro h
          rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | htr
          · rfl
          · cases htr with
            | single e => exact ((isSource_iff.mp hs) u e).elim
            | tail _ e => exact ((isSource_iff.mp hs) _ e).elim
        · rintro rfl; exact ReflTransGen.refl
      have hdom : dominatingAgents (csrDigraph G) π v = {0} := by
        ext i
        simp only [mem_dominatingAgents, agentDominates_iff_predClosed, hpred,
          Finset.mem_singleton, exists_eq_left, π, Allocation.toLabeling_ofLabeling,
          twoAgentWords_getElem_eq_zero_iff, hs, ↓reduceIte, Option.some.injEq]
        exact eq_comm
      rw [hpred, hdom, Finset.card_singleton, Finset.card_singleton, Fintype.card_fin]
      rfl
    · obtain ⟨s, hs_src, hsv⟩ := hG.exists_source_reaching v
      have hdom : dominatingAgents (csrDigraph G) π v = Finset.univ := by
        ext i
        simp only [Finset.mem_univ, iff_true, mem_dominatingAgents, agentDominates_iff_predClosed,
          π, Allocation.toLabeling_ofLabeling, twoAgentWords_getElem_eq_zero_iff]
        fin_cases i
        · exact ⟨s, (mem_predClosed _).mpr hsv, by simp [hs_src]⟩
        · exact ⟨v, self_mem_predClosed _ v, by simp [hs]⟩
      have hne : s ≠ v := fun h => hs (h ▸ hs_src)
      have htwo : 2 ≤ (predClosed (csrDigraph G) v).card := by
        have hsub : ({s, v} : Finset (Fin G.n)) ⊆ predClosed (csrDigraph G) v := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact (mem_predClosed _).mpr hsv
          · exact self_mem_predClosed _ x
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_pair hne] at hcard
        exact hcard
      rw [hdom, Finset.card_univ, Fintype.card_fin]
      omega
  exact ⟨hgood, hgood.isOptimal⟩

theorem twoAgentOptVal_eq_optDissatisfaction (G : Cslib.Algorithms.WordRAM.DFS.Graph)
    (hG : IsDAG (csrDigraph G)) :
    twoAgentOptVal G = optDissatisfaction (Fin 2) (csrDigraph G) := by
  rw [twoAgentOptVal_eq_card_sources, twoAgent_optDissatisfaction_eq_card_sources (csrDigraph G) hG]

private def twoAgentSetup : Code .standard 28 := ram[
  cZero ← #0; cOne ← #1; cThree ← #3;
  nVerts ← *cOne; addr ← cOne + cOne; rM ← *addr;
  offB ← cThree; edgeB ← offB + nVerts; edgeB ← edgeB + cOne;
  outReg ← edgeB + rM; *outReg ← nVerts; iReg ← cZero ]

private def twoAgentZeroBody : Code .standard 28 := ram[
  addr ← outReg + cOne; addr ← addr + iReg; *addr ← cZero; iReg ← iReg + cOne ]

private def twoAgentScanBody : Code .standard 28 := ram[
  addr ← edgeB + iReg; vReg ← *addr;
  addr ← outReg + cOne; addr ← addr + vReg; *addr ← cOne;
  iReg ← iReg + cOne ]

/-- Linear-time `O(|V| + |A|)` Word-RAM code computing `twoAgentWords G` at `outReg`. -/
def twoAgentCode : Code .standard 28 :=
  twoAgentSetup.seq
    ((Code.loop (.lt iReg nVerts) twoAgentZeroBody).seq
      ((ram[ iReg ← cZero ]).seq
        (Code.loop (.lt iReg rM) twoAgentScanBody)))

/-- Flat linear-time Word-RAM program for Theorem 8 returning the optimal 2-agent allocation. -/
def twoAgentProgram : Program .standard 28 := twoAgentCode.program outReg

private def twoAgentCountBody : Code .standard 28 := ram[
  addr ← outReg + cOne; addr ← addr + iReg; vReg ← *addr ]
  |>.seq (Code.branch (.eq vReg cZero) (ram[ pReg ← pReg + cOne ]) (ram[ vReg ← vReg ]))
  |>.seq (ram[ iReg ← iReg + cOne ])

/-- Linear-time `O(|V| + |A|)` Word-RAM code computing `twoAgentOptVal G` in register `pReg`. -/
def twoAgentOptCode : Code .standard 28 :=
  twoAgentCode.seq
    ((ram[ pReg ← cZero; iReg ← cZero ]).seq
      (Code.loop (.lt iReg nVerts) twoAgentCountBody))

/-- Flat linear-time Word-RAM program for Theorem 8 returning `optDissatisfaction G 2`. -/
def twoAgentOptProgram : Program .standard 28 := twoAgentOptCode.program pReg

theorem not_readsWidth_twoAgentProgram : ¬ twoAgentProgram.ReadsWidth :=
  Code.not_readsWidth_program (c := twoAgentCode) (by decide +kernel) outReg

theorem isRandFree_twoAgentProgram : twoAgentProgram.IsRandFree :=
  Code.isRandFree_program.2 (by decide +kernel)

theorem not_readsWidth_twoAgentOptProgram : ¬ twoAgentOptProgram.ReadsWidth :=
  Code.not_readsWidth_program (c := twoAgentOptCode) (by decide +kernel) pReg

theorem isRandFree_twoAgentOptProgram : twoAgentOptProgram.IsRandFree :=
  Code.isRandFree_program.2 (by decide +kernel)

/-- Correctness and linear-time bound (`≤ 20 * (G.n + G.m + 1) - 1` instructions) for
`twoAgentCode`. -/
theorem twoAgentCode_spec (G : Cslib.Algorithms.WordRAM.DFS.Graph) {w : ℕ}
    (hfit : Fits w G.wordBound) :
    ∃ y, ExecWithin w twoAgentCode (Data.init G.encodeCSR) y (20 * (G.n + G.m + 1) - 1) ∧
      outputList y.mem (y.regs outReg) = twoAgentWords G ∧
      Fits w (y.regs outReg + (twoAgentWords G).length) ∧
      y.regs cZero = 0 ∧ y.regs cOne = 1 ∧ y.regs nVerts = G.n ∧
      y.regs outReg = kEdgeAddr 3 G.n + G.m ∧
      (∀ v : Fin G.n,
        y.mem (kEdgeAddr 3 G.n + G.m + 1 + v.val) =
          (twoAgentWords G)[v.val]'(by simp [twoAgentWords])) := by
  have hm1 : (Data.init G.encodeCSR : Data 28).mem 1 = G.n := rfl
  have hm2 : (Data.init G.encodeCSR : Data 28).mem 2 = G.m := rfl
  set E := kEdgeAddr 3 G.n with hE_def
  set P := E + G.m with hP_def
  have hfitP : Fits w (P + G.n + 2) := hfit.of_le (by
    rw [hP_def, hE_def]; simp only [kEdgeAddr, Cslib.Algorithms.WordRAM.DFS.Graph.wordBound]; omega)
  -- Phase 1: setup
  obtain ⟨s₁, hs₁_ex, hs₁_r0, hs₁_r1, hs₁_n, hs₁_m, hs₁_e, hs₁_out, hs₁_i, hs₁_mem⟩ :
      ∃ s₁, ExecWithin w twoAgentSetup (Data.init G.encodeCSR) s₁ 12 ∧
        s₁.regs cZero = 0 ∧ s₁.regs cOne = 1 ∧ s₁.regs nVerts = G.n ∧ s₁.regs rM = G.m ∧
        s₁.regs edgeB = E ∧ s₁.regs outReg = P ∧ s₁.regs iReg = 0 ∧
        s₁.mem = Function.update (Data.init G.encodeCSR : Data 28).mem P G.n := by
    unfold twoAgentSetup
    wram_exec [Data.init_regs, hm1, hm2]
    · refine ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, ?_, ?_, by wram_simp, ?_⟩
      · wram_simp [hE_def, kEdgeAddr]
      · wram_simp [hP_def, hE_def, kEdgeAddr]
      · funext a; simp only [Data.set_mem, Data.set_mem_apply, Data.write_mem]
        have hEq : 3 + G.n + 1 + G.m = P := by rw [hP_def, hE_def]; simp [kEdgeAddr]
        rw [hEq]
    all_goals exact hfitP.of_le (by rw [hP_def, hE_def]; simp [kEdgeAddr]; omega)
  -- Phase 2: zero `P + 1 .. P + G.n`
  let PZero (k : ℕ) (x : Data 28) : Prop :=
    x.regs cZero = 0 ∧ x.regs cOne = 1 ∧ x.regs nVerts = G.n ∧ x.regs rM = G.m ∧
    x.regs edgeB = E ∧ x.regs outReg = P ∧
    x.mem P = G.n ∧
    (∀ j < k, x.mem (P + 1 + j) = 0) ∧
    (∀ a, a < P → x.mem a = (Data.init G.encodeCSR : Data 28).mem a)
  obtain ⟨s₂, hs₂_ex, hs₂_P, -⟩ := ExecWithin.loop_count (w := w) (body := twoAgentZeroBody)
    (T := 4) (index := iReg) (limit := nVerts) PZero
    (fun y hy => hy.2.2.1)
    (fun y hy hlt => by
      obtain ⟨h0, h1, hn, hm, he, hout, hmp, hz, hlow⟩ := hy
      unfold twoAgentZeroBody
      wram_exec [h0, h1, hout]
      · refine ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [hn], by wram_simp [hm],
          by wram_simp [he], by wram_simp [hout], ?_, ?_, ?_⟩, by wram_simp⟩
        · simp only [Data.set_mem, Data.set_mem_apply,
          Data.write_mem]; rw [Function.update_of_ne (by omega), hmp]
        · intro j hj; simp only [Data.set_mem, Data.set_mem_apply, Data.write_mem]
          by_cases hjk : j = y.regs iReg
          · subst hjk; exact Function.update_self _ _ _
          · rw [Function.update_of_ne (by omega)]; exact hz j (by omega)
        · intro a ha; simp only [Data.set_mem, Data.set_mem_apply, Data.write_mem]
          rw [Function.update_of_ne (by omega)]; exact hlow a ha)
    (x := s₁) (by omega)
    ⟨hs₁_r0, hs₁_r1, hs₁_n, hs₁_m, hs₁_e, hs₁_out, by rw [hs₁_mem, Function.update_self],
      fun j hj => by omega,
      fun a ha => by rw [hs₁_mem, Function.update_of_ne (by omega)]⟩
  -- Reset `iReg := 0`
  let s₃ := s₂.set iReg 0
  have hs₃_ex : ExecWithin (B := .standard) w (ram[ iReg ← cZero ]) s₂ s₃ 1 := by
    wram_exec [hs₂_P.1]
  -- Phase 3: scan all `G.m` edges at `E + 0 .. E + G.m - 1`
  have hcsr := G.csrAt_init
  have hedge_val : ∀ i < G.m, ∃ v : Fin G.n,
      (Data.init G.encodeCSR : Data 28).mem (E + i) = v.val ∧ ∃ u : Fin G.n, v ∈ G.adj u := by
    intro i hi
    obtain ⟨u, k, hk, hik⟩ := exists_csr_index_of_lt_m G hi
    refine ⟨(G.adj u)[k], ?_, u, List.getElem_mem hk⟩
    have hm := hcsr.2 u k hk
    rw [← hik, ← Nat.add_assoc]
    simpa [E] using hm
  let PScan (k : ℕ) (x : Data 28) : Prop :=
    x.regs cZero = 0 ∧ x.regs cOne = 1 ∧ x.regs nVerts = G.n ∧ x.regs rM = G.m ∧
    x.regs edgeB = E ∧ x.regs outReg = P ∧
    x.mem P = G.n ∧
    (∀ v : Fin G.n, x.mem (P + 1 + v.val) =
      if ∃ i < k, (Data.init G.encodeCSR : Data 28).mem (E + i) = v.val then 1 else 0) ∧
    (∀ a, a < P → x.mem a = (Data.init G.encodeCSR : Data 28).mem a)
  obtain ⟨y, hy_ex, hy_P, -⟩ := ExecWithin.loop_count (w := w) (body := twoAgentScanBody)
    (T := 6) (index := iReg) (limit := rM) PScan
    (fun z hz => hz.2.2.2.1)
    (fun z hz hlt => by
      obtain ⟨h0, h1, hn, hm, he, hout, hmp, hmark, hlow⟩ := hz
      obtain ⟨v₀, hv₀_mem, -⟩ := hedge_val (z.regs iReg) hlt
      have hz_edge : z.mem (E + z.regs iReg) = v₀.val := by
        rw [hlow _ (by omega), hv₀_mem]
      have hv0_lt := v₀.isLt
      unfold twoAgentScanBody
      wram_exec [h1, he, hout, hz_edge]
      · refine ⟨⟨by wram_simp [h0], by wram_simp [h1], by wram_simp [hn], by wram_simp [hm],
          by wram_simp [he], by wram_simp [hout], ?_, ?_, ?_⟩, by wram_simp⟩
        · simp only [Data.set_mem, Data.set_mem_apply,
          Data.write_mem]; rw [Function.update_of_ne (by omega), hmp]
        · intro v; simp only [Data.set_mem, Data.set_mem_apply, Data.write_mem]
          by_cases hvv : v = v₀
          · subst hvv
            rw [Function.update_self]
            have hex : ∃ i < z.regs iReg + 1,
                (Data.init G.encodeCSR : Data 28).mem (E + i) = v.val :=
              ⟨z.regs iReg, by omega, hv₀_mem⟩
            simp only [hex, ↓reduceIte]
          · have hne : P + 1 + v.val ≠ P + 1 + v₀.val := fun h => hvv (Fin.ext (by omega))
            rw [Function.update_of_ne hne, hmark v]
            have hiff : (∃ i < z.regs iReg + 1,
                (Data.init G.encodeCSR : Data 28).mem (E + i) = v.val) ↔
                (∃ i < z.regs iReg,
                (Data.init G.encodeCSR : Data 28).mem (E + i) = v.val) := by
              constructor
              · rintro ⟨i, hi, him⟩
                by_cases hil : i = z.regs iReg
                · subst hil; exfalso; exact hvv (Fin.ext (by omega))
                · exact ⟨i, by omega, him⟩
              · rintro ⟨i, hi, him⟩; exact ⟨i, by omega, him⟩
            simp only [hiff]
        · intro a ha; simp only [Data.set_mem, Data.set_mem_apply,
          Data.write_mem]; rw [Function.update_of_ne (by omega)]; exact hlow a ha)
    (x := s₃) (by simp [s₃])
    ⟨by wram_simp [s₃, hs₂_P.1], by wram_simp [s₃, hs₂_P.2.1],
      by wram_simp [s₃, hs₂_P.2.2.1], by wram_simp [s₃, hs₂_P.2.2.2.1],
      by wram_simp [s₃, hs₂_P.2.2.2.2.1], by wram_simp [s₃, hs₂_P.2.2.2.2.2.1],
      by simpa [s₃] using hs₂_P.2.2.2.2.2.2.1,
      fun v => by simp [s₃, hs₂_P.2.2.2.2.2.2.2.1 v.val v.isLt],
      fun a ha => by simpa [s₃] using hs₂_P.2.2.2.2.2.2.2.2 a ha⟩
  have hmark_final : ∀ v : Fin G.n,
      y.mem (P + 1 + v.val) = (twoAgentWords G)[v.val]'(by simp [twoAgentWords]) := by
    intro v
    rw [hy_P.2.2.2.2.2.2.2.1 v]
    have hiff : (∃ i < G.m, (Data.init G.encodeCSR : Data 28).mem (E + i) = v.val) ↔
        ¬ IsSource (csrDigraph G) v := by
      rw [isSource_csrDigraph_iff]; push Not
      constructor
      · rintro ⟨i, hi, him⟩
        obtain ⟨v', hv'_mem, u, hu⟩ := hedge_val i hi
        have hvv : v' = v := Fin.ext (hv'_mem.symm.trans him)
        exact ⟨u, hvv ▸ hu⟩
      · rintro ⟨u, hu⟩
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hu
        refine ⟨csrOffset G.adj u.val + k, ?_, ?_⟩
        · have h1 := csrOffset_succ G.adj u.isLt
          simp only [Fin.eta] at h1
          have h2 := csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
          unfold Cslib.Algorithms.WordRAM.DFS.Graph.m; omega
        · rw [← Nat.add_assoc]
          have hm := hcsr.2 u k hk
          simpa [E, hget] using hm
    by_cases hsrc : IsSource (csrDigraph G) v
    · have hno : ¬ ∃ i < G.m, (Data.init G.encodeCSR : Data 28).mem (E + i) = v.val :=
        fun h => hiff.mp h hsrc
      simp only [hno, ↓reduceIte]
      exact ((twoAgentWords_getElem_eq_zero_iff G v).mpr hsrc).symm
    · have hyes := hiff.mpr hsrc
      simp only [hyes, ↓reduceIte]
      exact ((twoAgentWords_getElem_eq_one_iff G v).mpr hsrc).symm
  have hlen : (twoAgentWords G).length = G.n := by simp [twoAgentWords]
  have hex_total : ExecWithin w twoAgentCode (Data.init G.encodeCSR) y
      (20 * (G.n + G.m + 1) - 1) := by
    have h1 := hs₁_ex.seq (hs₂_ex.seq (hs₃_ex.seq hy_ex))
    have hs1i : s₁.regs iReg = 0 := hs₁_i
    have hs3i : s₃.regs iReg = 0 := by wram_simp [s₃]
    rw [hs1i, hs3i] at h1
    exact h1.mono (by omega)
  refine ⟨y, hex_total, ?_, ?_, hy_P.1, hy_P.2.1, hy_P.2.2.1, hy_P.2.2.2.2.2.1, hmark_final⟩
  · rw [hy_P.2.2.2.2.2.1, outputList_eq_iff]
    refine ⟨by rw [hy_P.2.2.2.2.2.2.1, hlen], fun i => ?_⟩
    have hi : i.val < G.n := by simpa [hlen] using i.isLt
    exact hmark_final ⟨i.val, hi⟩
  · rw [hy_P.2.2.2.2.2.1, hlen]
    exact hfitP.of_le (by omega)

/-- **Theorem `th:2agents` (linear-time allocation on Word RAM)**: `twoAgentProgram` computes the
optimal 2-agent allocation `twoAgentWords G` in `20 * (G.n + G.m + 1)` instructions
(`O(|V| + |A|)`). -/
theorem computesListInTime_twoAgentProgram :
    twoAgentProgram.ComputesListInTime (fun _ G => G.encodeCSR)
      (fun G _ => 20 * (G.n + G.m + 1)) (fun G w => Fits w G.wordBound) twoAgentWords := by
  intro G w hfit _
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hylist, hyfit, -⟩ := twoAgentCode_spec G hfit
  exact ⟨steps + 1, hylist ▸ hexec.executesList outReg (by rwa [hylist]), by dsimp only; omega⟩

/-- **Theorem `th:2agents` (linear-time optimal dissatisfaction value on Word RAM)**:
`twoAgentOptProgram` computes `twoAgentOptVal G` (`= optDissatisfaction (Fin 2) (csrDigraph G)` on
DAGs) in `32 * (G.n + G.m + 1)` instructions (`O(|V| + |A|)`). -/
theorem computesInTime_twoAgentOptProgram :
    twoAgentOptProgram.ComputesInTime (fun _ G => G.encodeCSR)
      (fun G _ => 32 * (G.n + G.m + 1)) (fun G w => Fits w G.wordBound) twoAgentOptVal := by
  have hbase : twoAgentOptProgram.ComputesInTime (fun _ G => G.encodeCSR)
      (fun G _ => (32 * (G.n + G.m + 1) - 1) + 1)
      (fun G w => Fits w G.wordBound) twoAgentOptVal := by
    refine Code.computesInTime_program twoAgentOptCode pReg ?_
    intro G w hfit _
    obtain ⟨s₁, hs₁_ex, -, -, hs₁_0, hs₁_1, hs₁_n, hs₁_out, hs₁_mark⟩ := twoAgentCode_spec G hfit
    set P := kEdgeAddr 3 G.n + G.m
    have hfitP : Fits w (P + G.n + 2) := hfit.of_le (by
      simp only [P, kEdgeAddr, Cslib.Algorithms.WordRAM.DFS.Graph.wordBound]; omega)
    let s₂ := (s₁.set pReg 0).set iReg 0
    have hs₂_ex : ExecWithin (B := .standard) w (ram[ pReg ← cZero; iReg ← cZero ]) s₁ s₂ 2 := by
      wram_exec [hs₁_0]
    let PCount (k : ℕ) (x : Data 28) : Prop :=
      x.regs cZero = 0 ∧ x.regs cOne = 1 ∧ x.regs nVerts = G.n ∧ x.regs outReg = P ∧
      x.regs pReg = ((List.finRange G.n).take k).countP (fun v =>
        !((List.finRange G.n).any fun u => decide (v ∈ G.adj u))) ∧
      (∀ v : Fin G.n,
        x.mem (P + 1 + v.val) = (twoAgentWords G)[v.val]'(by simp [twoAgentWords]))
    obtain ⟨y, hy_ex, hy_P, -⟩ := ExecWithin.loop_count (w := w) (body := twoAgentCountBody)
      (T := 7) (index := iReg) (limit := nVerts) PCount
      (fun z hz => hz.2.2.1)
      (fun z hz hlt => by
        obtain ⟨h0, h1, hn, hout, hp, hmark⟩ := hz
        let v₀ : Fin G.n := ⟨z.regs iReg, hlt⟩
        have hmv : z.mem (P + 1 + z.regs iReg) =
            (twoAgentWords G)[v₀.val]'(by simp [twoAgentWords]) := hmark v₀
        have htake : (List.finRange G.n).take (z.regs iReg + 1) =
            (List.finRange G.n).take (z.regs iReg) ++ [v₀] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp [v₀]
        have hcnt_le : z.regs pReg ≤ G.n := by
          rw [hp]
          exact (List.countP_le_length).trans (by simp)
        let z₁ := ((z.set addr (P + 1)).set addr (P + 1 + z.regs iReg)).set vReg
          (z.mem (P + 1 + z.regs iReg))
        have hz₁_ex : ExecWithin (B := .standard) w
            (ram[ addr ← outReg + cOne; addr ← addr + iReg; vReg ← *addr ]) z z₁ 3 := by
          wram_exec [h1, hout]
        have hz₁_v : z₁.regs vReg = (twoAgentWords G)[v₀.val]'(by simp [twoAgentWords]) := by
          wram_simp [z₁, hmv]
        by_cases hsrc : IsSource (csrDigraph G) v₀
        · have hv0_zero : (twoAgentWords G)[v₀.val]'(by simp [twoAgentWords]) = 0 :=
            (twoAgentWords_getElem_eq_zero_iff G v₀).mpr hsrc
          have hcond : (Cond.eq vReg cZero).Holds z₁ := by
            rw [Cond.holds_eq, hz₁_v, hv0_zero]; wram_simp [z₁, h0]
          let z₂ := z₁.set pReg (z.regs pReg + 1)
          have hz₂_ex : ExecWithin (B := .standard) w (ram[ pReg ← pReg + cOne ]) z₁ z₂ 1 := by
            wram_exec [z₁, h1]
          let z₃ := z₂.set iReg (z.regs iReg + 1)
          have hz₃_ex : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) z₂ z₃ 1 := by
            wram_exec [z₂, z₁, h1]
          have hpred_true : (!((List.finRange G.n).any fun u => decide (v₀ ∈ G.adj u))) = true := by
            rw [Bool.not_eq_true', List.any_eq_false]
            intro u _
            simpa using (isSource_csrDigraph_iff G v₀).mp hsrc u
          refine ⟨z₃, ((hz₁_ex.seq (hz₂_ex.branch_pos hcond)).seq hz₃_ex).mono (by omega),
            ⟨by wram_simp [z₃, z₂, z₁, h0], by wram_simp [z₃, z₂, z₁, h1],
              by wram_simp [z₃, z₂, z₁, hn], by wram_simp [z₃, z₂, z₁, hout], ?_,
              fun v => by simpa [z₃, z₂, z₁] using hmark v⟩, by wram_simp [z₃, z₂, z₁]⟩
          simp only [htake, List.countP_append, List.countP_singleton, hpred_true, ↓reduceIte]
          wram_simp [z₃, z₂, hp]
        · have hv0_one : (twoAgentWords G)[v₀.val]'(by simp [twoAgentWords]) = 1 :=
            (twoAgentWords_getElem_eq_one_iff G v₀).mpr hsrc
          have hcond : ¬ (Cond.eq vReg cZero).Holds z₁ := by
            rw [Cond.holds_eq, hz₁_v, hv0_one]; wram_simp [z₁, h0]
          let z₂ := z₁.set vReg (z₁.regs vReg)
          have hz₂_ex : ExecWithin (B := .standard) w (ram[ vReg ← vReg ]) z₁ z₂ 1 := by
            wram_exec
          let z₃ := z₂.set iReg (z.regs iReg + 1)
          have hz₃_ex : ExecWithin (B := .standard) w (ram[ iReg ← iReg + cOne ]) z₂ z₃ 1 := by
            wram_exec [z₂, z₁, h1]
          have hpred_false :
              (!((List.finRange G.n).any fun u => decide (v₀ ∈ G.adj u))) = false := by
            rw [Bool.not_eq_false', List.any_eq_true]
            rw [isSource_csrDigraph_iff] at hsrc; push Not at hsrc
            obtain ⟨u, hu⟩ := hsrc; exact ⟨u, List.mem_finRange u, decide_eq_true hu⟩
          refine ⟨z₃, ((hz₁_ex.seq (hz₂_ex.branch_neg hcond)).seq hz₃_ex).mono (by omega),
            ⟨by wram_simp [z₃, z₂, z₁, h0], by wram_simp [z₃, z₂, z₁, h1],
              by wram_simp [z₃, z₂, z₁, hn], by wram_simp [z₃, z₂, z₁, hout], ?_,
              fun v => by simpa [z₃, z₂, z₁] using hmark v⟩, by wram_simp [z₃, z₂, z₁]⟩
          simp only [htake, List.countP_append, List.countP_singleton, hpred_false,
            Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          wram_simp [z₃, z₂, z₁, hp])
      (x := s₂) (by simp [s₂])
      ⟨by wram_simp [s₂, hs₁_0], by wram_simp [s₂, hs₁_1], by wram_simp [s₂, hs₁_n],
        by wram_simp [s₂, hs₁_out], by wram_simp [s₂]; simp,
        fun v => by simpa [s₂] using hs₁_mark v⟩
    have htake_all : (List.finRange G.n).take G.n = List.finRange G.n :=
      List.take_of_length_le (by simp)
    have hex_all := hs₁_ex.seq (hs₂_ex.seq hy_ex)
    have hs2i : s₂.regs iReg = 0 := by wram_simp [s₂]
    rw [hs2i] at hex_all
    refine ⟨y, hex_all.mono (by omega), ?_⟩
    rw [hy_P.2.2.2.2.1, htake_all]; rfl
  intro G w hfit hinf
  obtain ⟨steps, hex, hle⟩ := hbase G w hfit hinf
  exact ⟨steps, hex, by dsimp only at hle ⊢; omega⟩

/-! ### CSR-with-`k` input encoding and Observation 12 (`th:same-tree-const-MINSUM`) -/

/-- CSR input encoding prepended with the agent count `k` (`[k, n, m, off 0, …, off n] ++ arcs`).
Places the CSR offset array at `kOffAddr 4` and edges at `kEdgeAddr 4 G.n`, leaving address `1`
unchanged for `k` and allowing `transposeCSRCode` at `wb = 4`. -/
@[expose] def encodeCSRK (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) : List ℕ :=
  p.2 :: p.1.encodeCSR

theorem encodeCSRK_eq_cons (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) :
    encodeCSRK p = p.2 :: p.1.encodeCSR := rfl

/-- Linear word-size envelope for `(G, k)` covering CSR input, transpose, and scratch arrays. -/
@[expose] def wordBoundK (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) : ℕ :=
  32 * (p.1.n + p.1.m + p.2 + 2)

theorem fits_of_fits_wordBoundK {p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ} {w B : ℕ}
    (hfit : Fits w (wordBoundK p)) (hB : B ≤ 32 * (p.1.n + p.1.m + p.2 + 2)) : Fits w B :=
  hfit.of_le hB

theorem csrAt_initK (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) :
    CSRAt p.1.adj (kOffAddr 4) (kEdgeAddr 4 p.1.n)
      (Data.init (encodeCSRK p) : Data 28).mem := by
  have hbase := p.1.csrAt_init
  have hshift : ∀ a : ℕ,
      (Data.init (encodeCSRK p) : Data 28).mem (a + 1) =
        if a = 0 then p.2 else (Data.init p.1.encodeCSR : Data 28).mem a := by
    intro a
    cases a with
    | zero => simp [encodeCSRK, Data.init_mem_succ]
    | succ a' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [Data.init_mem_succ, Data.init_mem_succ]
      simp [encodeCSRK]
  refine ⟨fun u hu => ?_, fun u k hk => ?_⟩
  · have h1 := hbase.1 u hu
    have hEq : kOffAddr 4 + u = (kOffAddr 3 + u) + 1 := by simp [kOffAddr]; omega
    rw [hEq, hshift]
    simp only [kOffAddr, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte]
    exact h1
  · have h2 := hbase.2 u k hk
    have hEq : kEdgeAddr 4 p.1.n + csrOffset p.1.adj u.val + k =
        (kEdgeAddr 3 p.1.n + csrOffset p.1.adj u.val + k) + 1 := by
      simp [kEdgeAddr]; omega
    rw [hEq, hshift]
    simp only [kEdgeAddr, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceIte]
    exact h2

theorem inputFits_encodeCSRK (p : Cslib.Algorithms.WordRAM.DFS.Graph × ℕ) {w : ℕ}
    (hfit : Fits w (wordBoundK p)) :
    InputFits w (encodeCSRK p) := by
  have hbase := p.1.inputFits_encodeCSR (hfit.of_le (by
    simp only [Cslib.Algorithms.WordRAM.DFS.Graph.wordBound, wordBoundK]; omega))
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [encodeCSRK, List.length_cons]
    have h1 := hbase.1
    -- `encodeCSR.length = 2 + (n + 1) + m ≤ wordBoundK p - 1`
    have hlen : p.1.encodeCSR.length + 1 ≤ wordBoundK p := by
      have : ((List.finRange p.1.n).flatMap fun u => (p.1.adj u).map Fin.val).length = p.1.m := by
        rw [List.length_flatMap]
        simp [Cslib.Algorithms.WordRAM.DFS.Graph.m, csrOffset_eq_outDegreeSum,
          Cslib.Algorithms.Lean.DFS.outDegreeSum]
      simp only [Cslib.Algorithms.WordRAM.DFS.Graph.encodeCSR, List.length_cons,
        List.length_append, List.length_map, List.length_range, this, wordBoundK]
      omega
    exact hfit.of_le hlen
  · simp only [encodeCSRK, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact hfit.of_le (by simp [wordBoundK]; omega)
    · exact hbase.2 v hv'


end

end Papers.arxiv_2402_00921
