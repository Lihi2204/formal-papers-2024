module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Goh, "The Overlap Gap Property limits
   limit swapping in the QAOA", arXiv:2404.06087, https://arxiv.org/abs/2404.06087, DOI:
   https://doi.org/10.2478/qic-2025-0018. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06087.LocallyTreelike

import CslibFrontier.Probability.PMF.Event
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Configuration Model and Residual Stub-Matching Primitives

This module develops the deterministic and permutation-counting primitives used by
`RegularTreelike.lean` for **Lemma 4.5** (`main.tex:452-460`) and **Lemma 4.6**
(`main.tex:462-487`):

- `card_pBallVerts_le_of_maxDeg`: under maximum degree `≤ D`, `|(pBallVerts H v l)| ≤ (qD + 1)^l`.
- `emptyHypergraph`, `isTreelikeAt_emptyHypergraph`: empty `q`-uniform hypergraph and its local
  treelikeness at every vertex and radius.
- `not_isTreelikeAt_base_of_old_cycle`: a short Berge cycle of base edges forces non-treelikeness
  in the base hypergraph.
- `stubOwner`, `configBlock`, `configBlocksHypergraph`, `residualConfigHypergraph`,
  `configModelHypergraph`: residual configuration-model edge addition and `D`-regular configuration
  model (`configModelPMF`).
- `perm_prob_disjoint_pairs_in_blocks`: exact factorial bound `≤ (4q / R)^t` for `t` pairwise
  disjoint stub pairs to land in matching size-`q` blocks of a uniform permutation of `Fin R`.
-/

open TauCeti Cslib.Probability.PMF
open scoped BigOperators NNReal ENNReal

namespace Papers.arxiv_2404_06087

public section

/-! ### Bounded-degree ball cardinality and empty hypergraph -/

/-- **Ball-size upper bound under bounded maximum degree**: if every vertex of `H` has degree
at most `D`, then `|(pBallVerts H v l)| ≤ (q * D + 1) ^ l`. -/
theorem card_pBallVerts_le_of_maxDeg {n q D : ℕ} (H : UniformHypergraph q (Fin n))
    (hdeg : ∀ u : Fin n, vertexDegree H u ≤ D) (v : Fin n) (l : ℕ) :
    (pBallVerts H v l).card ≤ (q * D + 1) ^ l := by
  induction l with
  | zero =>
    have hsub : pBallVerts H v 0 ⊆ {v} := by
      intro w hw
      rw [mem_pBallVerts_iff, hypergraphDist_eq_edist] at hw
      have h0 : H.toHypergraph.primalGraph.edist v w = 0 := le_antisymm hw bot_le
      have heq : v = w := SimpleGraph.edist_eq_zero_iff.mp h0
      simp [heq]
    calc (pBallVerts H v 0).card ≤ ({v} : Finset (Fin n)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton v
      _ = (q * D + 1) ^ 0 := by simp
  | succ l ih =>
    classical
    have hsub : pBallVerts H v (l + 1) ⊆
        pBallVerts H v l ∪
          (pBallVerts H v l).biUnion (fun u ↦ (H.edges.filter (u ∈ ·)).biUnion id) := by
      intro w hw
      rw [mem_pBallVerts_iff] at hw
      by_cases hle : hypergraphDist H v w ≤ (l : ℕ∞)
      · exact Finset.mem_union_left _ ((mem_pBallVerts_iff H v w l).mpr hle)
      · refine Finset.mem_union_right _ ?_
        have hw' : H.toHypergraph.primalGraph.edist v w ≤ ((l + 1 : ℕ) : ℕ∞) := by
          rwa [← hypergraphDist_eq_edist]
        have hne : H.toHypergraph.primalGraph.edist v w ≠ ⊤ :=
          ne_top_of_le_ne_top WithTop.coe_ne_top hw'
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
        have hplen : p.length = l + 1 := by
          have h1 : (p.length : ℕ∞) ≤ ((l + 1 : ℕ) : ℕ∞) := hp.trans_le hw'
          have h2 : ¬ ((p.length : ℕ∞) ≤ (l : ℕ∞)) := fun hc ↦ hle (by
            rw [hypergraphDist_eq_edist, ← hp]; exact hc)
          have h1' : p.length ≤ l + 1 := by exact_mod_cast h1
          have h2' : ¬ p.length ≤ l := fun hc ↦ h2 (by exact_mod_cast hc)
          omega
        cases hrev : p.reverse with
        | nil =>
          have := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
          omega
        | @cons _ u _ hadj q' =>
          have hqlen : q'.length = l := by
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
            omega
          have huBall : u ∈ pBallVerts H v l := by
            rw [mem_pBallVerts_iff, hypergraphDist_eq_edist]
            exact (SimpleGraph.edist_le q'.reverse).trans (by simp [hqlen])
          have hadj' := hadj
          obtain ⟨_, eSet, heSet, hwe, hue⟩ := hadj'
          obtain ⟨e, heH, rfl⟩ : ∃ e ∈ H.edges, (e : Set (Fin n)) = eSet := by
            rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at heSet
            rcases heSet with ⟨e, he, rfl⟩
            exact ⟨e, he, rfl⟩
          rw [Finset.mem_biUnion]
          refine ⟨u, huBall, Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heH, hue⟩, hwe⟩⟩
    have hcard_step :
        ((pBallVerts H v l).biUnion (fun u ↦ (H.edges.filter (u ∈ ·)).biUnion id)).card ≤
          (pBallVerts H v l).card * (q * D) := by
      calc ((pBallVerts H v l).biUnion (fun u ↦ (H.edges.filter (u ∈ ·)).biUnion id)).card
          ≤ ∑ u ∈ pBallVerts H v l, ((H.edges.filter (u ∈ ·)).biUnion id).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ u ∈ pBallVerts H v l, (q * D) := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            calc ((H.edges.filter (u ∈ ·)).biUnion id).card
                ≤ ∑ e ∈ H.edges.filter (u ∈ ·), e.card := Finset.card_biUnion_le
              _ = ∑ _e ∈ H.edges.filter (u ∈ ·), q :=
                  Finset.sum_congr rfl fun e he ↦ H.edge_card e (Finset.mem_filter.mp he).1
              _ = (H.edges.filter (u ∈ ·)).card * q := by rw [Finset.sum_const, smul_eq_mul]
              _ = vertexDegree H u * q := by rw [vertexDegree_eq_card_filter]
              _ ≤ D * q := Nat.mul_le_mul_right q (hdeg u)
              _ = q * D := mul_comm D q
        _ = (pBallVerts H v l).card * (q * D) := by rw [Finset.sum_const, smul_eq_mul]
    calc (pBallVerts H v (l + 1)).card
        ≤ (pBallVerts H v l ∪
            (pBallVerts H v l).biUnion (fun u ↦ (H.edges.filter (u ∈ ·)).biUnion id)).card :=
          Finset.card_le_card hsub
      _ ≤ (pBallVerts H v l).card +
            ((pBallVerts H v l).biUnion (fun u ↦ (H.edges.filter (u ∈ ·)).biUnion id)).card :=
          Finset.card_union_le _ _
      _ ≤ (pBallVerts H v l).card + (pBallVerts H v l).card * (q * D) :=
          Nat.add_le_add_left hcard_step _
      _ = (pBallVerts H v l).card * (q * D + 1) := by ring
      _ ≤ (q * D + 1) ^ l * (q * D + 1) := Nat.mul_le_mul_right _ ih
      _ = (q * D + 1) ^ (l + 1) := by rw [pow_succ]

/-- The empty `q`-uniform hypergraph on `Fin n`. -/
def emptyHypergraph (n q : ℕ) : UniformHypergraph q (Fin n) where
  edges := ∅
  edge_card := fun _ h ↦ False.elim (Finset.notMem_empty _ h)

/-- Every vertex has degree `0` in `emptyHypergraph n q`. -/
theorem vertexDegree_emptyHypergraph (n q : ℕ) (v : Fin n) :
    vertexDegree (emptyHypergraph n q) v = 0 := by
  simp [vertexDegree_eq_card_filter, emptyHypergraph]

/-- Every vertex has a treelike `l`-neighbourhood in `emptyHypergraph n q`. -/
theorem isTreelikeAt_emptyHypergraph (n q : ℕ) (v : Fin n) (l : ℕ) :
    IsTreelikeAt (emptyHypergraph n q) v l := by
  rw [isTreelikeAt_iff, isSubHypertree_iff]
  have hE : pBallInducedEdges (emptyHypergraph n q) v l = ∅ := by
    ext e
    simp [mem_pBallInducedEdges_iff, emptyHypergraph]
  have hS : pBallVerts (emptyHypergraph n q) v l = {v} := by
    ext w
    simp only [mem_pBallVerts_iff, Finset.mem_singleton]
    constructor
    · intro hw
      by_contra hne
      have hne_top : (emptyHypergraph n q).toHypergraph.primalGraph.edist v w ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (by rwa [← hypergraphDist_eq_edist])
      obtain ⟨p, _⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
      cases p with
      | nil => exact hne rfl
      | @cons _ u _ hadj _ =>
        obtain ⟨_, eSet, heSet, _, _⟩ := hadj
        rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at heSet
        rcases heSet with ⟨e, he, _⟩
        exact Finset.notMem_empty e he
    · rintro rfl
      rw [hypergraphDist_self]
      exact bot_le
  refine ⟨by rw [hE]; exact Finset.empty_subset _, fun e he ↦ by rw [hE] at he; simp at he, ?_⟩
  refine ⟨?_, ?_⟩
  · have : Nonempty ({u : Fin n // u ∈ pBallVerts (emptyHypergraph n q) v l} ⊕
        {e : Finset (Fin n) // e ∈ pBallInducedEdges (emptyHypergraph n q) v l}) :=
      ⟨Sum.inl ⟨v, self_mem_pBallVerts _ v l⟩⟩
    refine SimpleGraph.Connected.mk fun x y ↦ ?_
    rcases x with ⟨x, hx⟩ | ⟨e, he⟩
    · rcases y with ⟨y, hy⟩ | ⟨f, hf⟩
      · have hx' : x = v := Finset.mem_singleton.mp (hS ▸ hx)
        have hy' : y = v := Finset.mem_singleton.mp (hS ▸ hy)
        have hxy : (⟨x, hx⟩ : {u : Fin n // u ∈ pBallVerts (emptyHypergraph n q) v l}) =
            ⟨y, hy⟩ := Subtype.ext (hx'.trans hy'.symm)
        rw [hxy]
      · rw [hE] at hf; exact False.elim (Finset.notMem_empty _ hf)
    · rw [hE] at he; exact False.elim (Finset.notMem_empty _ he)
  · intro x c hc
    cases c with
    | nil => exact hc.not_nil .nil
    | @cons _ y _ hadj _ =>
      rcases x with x | ⟨e, he⟩
      · rcases y with y | ⟨f, hf⟩
        · exact subLeviGraph_not_adj_inl_inl x y hadj
        · rw [hE] at hf; exact False.elim (Finset.notMem_empty _ hf)
      · rw [hE] at he; exact False.elim (Finset.notMem_empty _ he)

/-! ### Berge cycles force non-treelikeness in the base hypergraph -/

private def cycleTailWalk {V : Type*} (G : SimpleGraph V) (m : ℕ) (hm : 3 ≤ m)
    (cyc : Fin m → V)
    (hadj : ∀ t : Fin m, G.Adj (cyc t) (cyc ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    (k : ℕ) → k ≤ m - 2 → G.Walk (cyc ⟨m - 1 - k, by omega⟩) (cyc ⟨0, by omega⟩)
  | 0, _ =>
    have hstep := hadj ⟨m - 1, by omega⟩
    have hmod : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    SimpleGraph.Walk.cons (by simpa [hmod] using hstep) .nil
  | k + 1, hk =>
    have hstep := hadj ⟨m - 1 - (k + 1), by omega⟩
    have hmod : (m - 1 - (k + 1) + 1) % m = m - 1 - k := by
      rw [show m - 1 - (k + 1) + 1 = m - 1 - k by omega, Nat.mod_eq_of_lt (by omega)]
    SimpleGraph.Walk.cons (by simpa [hmod] using hstep) (cycleTailWalk G m hm cyc hadj k (by omega))

private lemma not_isAcyclic_of_cycle_seq {V : Type*} (G : SimpleGraph V) (m : ℕ) (hm : 3 ≤ m)
    (cyc : Fin m → V) (hinj : Function.Injective cyc)
    (hadj : ∀ t : Fin m, G.Adj (cyc t) (cyc ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    ¬ G.IsAcyclic := by
  have hpWalk_supp : ∀ (k : ℕ) (hk : k ≤ m - 2) (x : V),
      x ∈ (cycleTailWalk G m hm cyc hadj k hk).support →
        x = cyc ⟨0, by omega⟩ ∨ ∃ j : Fin m, m - 1 - k ≤ j.1 ∧ x = cyc j := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      simp only [cycleTailWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inr ⟨⟨m - 1, by omega⟩, by dsimp only; omega, rfl⟩
      · exact Or.inl rfl
    | succ k ih =>
      intro hk x hx
      simp only [cycleTailWalk, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact Or.inr ⟨⟨m - 1 - (k + 1), by omega⟩, by dsimp only; omega, rfl⟩
      · rcases ih (by omega) x hx' with h0 | ⟨j, hj, rfl⟩
        · exact Or.inl h0
        · exact Or.inr ⟨j, by omega, rfl⟩
  have hpWalk_nodup : ∀ (k : ℕ) (hk : k ≤ m - 2),
      (cycleTailWalk G m hm cyc hadj k hk).support.Nodup := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [cycleTailWalk, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_false_eq_true, and_true]
      intro heq
      have := congrArg Fin.val (hinj heq)
      dsimp only at this; omega
    | succ k ih =>
      intro hk
      simp only [cycleTailWalk, SimpleGraph.Walk.support_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih (by omega)⟩
      rcases hpWalk_supp k (by omega) _ hmem with h0 | ⟨j, hj, heq⟩
      · have := congrArg Fin.val (hinj h0)
        dsimp only at this; omega
      · have := congrArg Fin.val (hinj heq)
        dsimp only at this; omega
  have hpWalk_edges : ∀ (k : ℕ) (hk : k ≤ m - 2),
      s(cyc ⟨0, by omega⟩, cyc ⟨1, by omega⟩) ∉ (cycleTailWalk G m hm cyc hadj k hk).edges := by
    intro k
    induction k with
    | zero =>
      intro _ hmem
      simp only [cycleTailWalk, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_singleton, Sym2.eq_iff] at hmem
      rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := congrArg Fin.val (hinj h1); dsimp only at this; omega
      · have := congrArg Fin.val (hinj h2); dsimp only at this; omega
    | succ k ih =>
      intro hk hmem
      simp only [cycleTailWalk, SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem
      rcases hmem with heq | hrest
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val (hinj h1); dsimp only at this; omega
        · have := congrArg Fin.val (hinj h1); dsimp only at this; omega
      · exact ih (by omega) hrest
  let p := cycleTailWalk G m hm cyc hadj (m - 2) (le_refl _)
  have h1eq : m - 1 - (m - 2) = 1 := by omega
  have h01 : G.Adj (cyc ⟨0, by omega⟩) (cyc ⟨m - 1 - (m - 2), by omega⟩) := by
    have hstep := hadj ⟨0, by omega⟩
    have hmod : (0 + 1) % m = m - 1 - (m - 2) := by
      rw [h1eq]; exact Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using hstep
  have hcyc : (SimpleGraph.Walk.cons h01 p).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨SimpleGraph.Walk.IsPath.mk' (hpWalk_nodup (m - 2) (le_refl _)), ?_⟩
    simpa [h1eq] using hpWalk_edges (m - 2) (le_refl _)
  intro hacyc
  exact hacyc (SimpleGraph.Walk.cons h01 p) hcyc

/-- If a hypergraph contains a simple Berge cycle of length `2 ≤ k ≤ 2 * l + 1` whose edges all
belong to a base hypergraph `H₀`, then the starting vertex `u 0` is not treelike at radius
`2 * l + 1` in `H₀`. -/
theorem not_isTreelikeAt_base_of_old_cycle {n q : ℕ}
    {H₀ : UniformHypergraph q (Fin n)} {l k : ℕ} (hk2 : 2 ≤ k) (hk_le : k ≤ 2 * l + 1)
    {u : Fin k → Fin n} {g : Fin k → Finset (Fin n)}
    (hu_inj : Function.Injective u) (hg_inj : Function.Injective g)
    (hg_base : ∀ i : Fin k, g i ∈ H₀.edges)
    (hinc : ∀ i : Fin k, u i ∈ g i ∧ u ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ ∈ g i) :
    ¬ IsTreelikeAt H₀ (u ⟨0, by omega⟩) (2 * l + 1) := by
  let u₀ := u ⟨0, by omega⟩
  have hdist_u : ∀ (j : ℕ) (hj : j < k), hypergraphDist H₀ u₀ (u ⟨j, hj⟩) ≤ (j : ℕ∞) := by
    intro j
    induction j with
    | zero =>
      intro _; simp [u₀]
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep : hypergraphDist H₀ (u ⟨j, by omega⟩) (u ⟨j + 1, hj⟩) ≤ 1 := by
        have hi := hinc ⟨j, by omega⟩
        have hmod : (j + 1) % k = j + 1 := Nat.mod_eq_of_lt hj
        have h2 : u ⟨j + 1, hj⟩ ∈ g ⟨j, by omega⟩ := by simpa [hmod] using hi.2
        exact hypergraphDist_le_one_of_mem_edge (hg_base ⟨j, by omega⟩) hi.1 h2
      calc hypergraphDist H₀ u₀ (u ⟨j + 1, hj⟩)
          ≤ hypergraphDist H₀ u₀ (u ⟨j, by omega⟩) +
              hypergraphDist H₀ (u ⟨j, by omega⟩) (u ⟨j + 1, hj⟩) := hypergraphDist_triangle _ _ _ _
        _ ≤ (j : ℕ∞) + 1 := add_le_add hprev hstep
        _ = ((j + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hu_ball : ∀ i : Fin k, u i ∈ pBallVerts H₀ u₀ (2 * l + 1) := by
    intro i
    rw [mem_pBallVerts_iff]
    exact (hdist_u i.1 i.2).trans (by exact_mod_cast (by have := i.2; omega : i.1 ≤ 2 * l + 1))
  have hg_ball : ∀ i : Fin k, g i ∈ pBallInducedEdges H₀ u₀ (2 * l + 1) := by
    intro i
    refine mem_pBallInducedEdges_of_dist_lt H₀ u₀ (2 * l + 1) (hg_base i) (hinc i).1 ?_
    have hi : i.1 < 2 * l + 1 := by have := i.2; omega
    exact (hdist_u i.1 i.2).trans_lt (Nat.cast_lt.mpr hi)
  intro htree
  rw [isTreelikeAt_iff, isSubHypertree_iff] at htree
  let S := pBallVerts H₀ u₀ (2 * l + 1)
  let E := pBallInducedEdges H₀ u₀ (2 * l + 1)
  let cyc : Fin (2 * k) → ({w : Fin n // w ∈ S} ⊕ {f : Finset (Fin n) // f ∈ E}) := fun t ↦
    if t.1 % 2 = 0 then Sum.inl ⟨u ⟨t.1 / 2, by have := t.2; omega⟩, hu_ball _⟩
    else Sum.inr ⟨g ⟨t.1 / 2, by have := t.2; omega⟩, hg_ball _⟩
  have hcyc_inj : Function.Injective cyc := by
    intro t₁ t₂ heq
    apply Fin.ext
    by_cases h1 : t₁.1 % 2 = 0 <;> by_cases h2 : t₂.1 % 2 = 0
    · simp only [cyc, h1, h2, ↓reduceIte] at heq
      have := congrArg Fin.val (hu_inj (congrArg Subtype.val (Sum.inl.inj heq)))
      dsimp only at this; omega
    · simp only [cyc, h1, h2, ↓reduceIte] at heq; cases heq
    · simp only [cyc, h1, h2, ↓reduceIte] at heq; cases heq
    · simp only [cyc, h1, h2, ↓reduceIte] at heq
      have := congrArg Fin.val (hg_inj (congrArg Subtype.val (Sum.inr.inj heq)))
      dsimp only at this; omega
  have hcyc_adj : ∀ t : Fin (2 * k),
      (subLeviGraph S E).Adj (cyc t) (cyc ⟨(t.1 + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩) := by
    intro t
    have ht := t.2
    by_cases hpar : t.1 % 2 = 0
    · have hmod : (t.1 + 1) % (2 * k) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [cyc, hpar, hmod, show ¬((t.1 + 1) % 2 = 0) by omega, ↓reduceIte]
      rw [subLeviGraph_adj_inl_inr]
      have hdiv : (t.1 + 1) / 2 = t.1 / 2 := by omega
      simpa [hdiv] using (hinc ⟨t.1 / 2, by omega⟩).1
    · have hmod_par : ((t.1 + 1) % (2 * k)) % 2 = 0 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)]; omega
      simp only [cyc, hpar, hmod_par, ↓reduceIte]
      rw [subLeviGraph_adj_inr_inl]
      have hdiv : ((t.1 + 1) % (2 * k)) / 2 = (t.1 / 2 + 1) % k := by
        by_cases hlt : t.1 + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : t.1 / 2 + 1 < k)]; omega
        · rw [show t.1 + 1 = 2 * k by omega, Nat.mod_self,
            show t.1 / 2 + 1 = k by omega, Nat.mod_self]
      simpa [hdiv] using (hinc ⟨t.1 / 2, by omega⟩).2
  exact not_isAcyclic_of_cycle_seq (subLeviGraph S E) (2 * k) (by omega) cyc hcyc_inj hcyc_adj
    htree.2.2.2

/-! ### Residual configuration model and regular configuration model -/

/-- Canonical stub-ownership map assigning `r v` stubs in `Fin (∑ v, r v)` to each vertex `v`. -/
noncomputable def stubOwner {n : ℕ} (r : Fin n → ℕ) : Fin (∑ v : Fin n, r v) → Fin n :=
  fun h ↦ ((Fintype.equivFinOfCardEq
    (by simp : Fintype.card (Σ v : Fin n, Fin (r v)) = ∑ v : Fin n, r v)).symm h).1

/-- Each vertex `v` owns exactly `r v` stubs under `stubOwner r`. -/
theorem card_stubOwner {n : ℕ} (r : Fin n → ℕ) (v : Fin n) :
    (Finset.univ.filter (fun h : Fin (∑ w : Fin n, r w) ↦ stubOwner r h = v)).card = r v := by
  let e : (Σ w : Fin n, Fin (r w)) ≃ Fin (∑ w : Fin n, r w) :=
    Fintype.equivFinOfCardEq (by simp)
  have hbij :
      (Finset.univ : Finset (Fin (r v))).card =
        (Finset.univ.filter (fun h : Fin (∑ w : Fin n, r w) ↦ stubOwner r h = v)).card := by
    refine Finset.card_bij (fun (j : Fin (r v)) _ ↦ e ⟨v, j⟩) (fun j _ ↦ ?_)
      (fun j₁ _ j₂ _ heq ↦ ?_) (fun h hh ↦ ?_)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact congrArg Sigma.fst (e.symm_apply_apply ⟨v, j⟩)
    · have hsig : (⟨v, j₁⟩ : Σ w : Fin n, Fin (r w)) = ⟨v, j₂⟩ := e.injective heq
      simpa using hsig
    · have hv : (e.symm h).1 = v := (Finset.mem_filter.mp hh).2
      cases hs : e.symm h with
      | mk w j =>
        rw [hs] at hv
        dsimp only at hv
        subst hv
        exact ⟨j, Finset.mem_univ _, by rw [← hs, e.apply_symm_apply]⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- The `b`-th size-`q` block of stubs formed by permutation `σ : Equiv.Perm (Fin R)` under
stub-ownership map `owner : Fin R → Fin n`. -/
def configBlock {n q R : ℕ} (owner : Fin R → Fin n) (σ : Equiv.Perm (Fin R))
    (b : Fin (R / q)) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin q ↦
    owner (σ ⟨b.1 * q + j.1, by
      have hb := b.2; have hj := j.2
      have hle : (b.1 + 1) * q ≤ (R / q) * q := Nat.mul_le_mul_right q hb
      have hmul : (R / q) * q ≤ R := Nat.div_mul_le_self R q
      nlinarith⟩)

/-- The `q`-uniform hypergraph consisting of all simple (cardinality-`q`) blocks of `σ`. -/
def configBlocksHypergraph {n q R : ℕ} (owner : Fin R → Fin n)
    (σ : Equiv.Perm (Fin R)) : UniformHypergraph q (Fin n) where
  edges := (Finset.univ.image (configBlock (q := q) owner σ)).filter (fun e ↦ e.card = q)
  edge_card := fun _ he ↦ (Finset.mem_filter.mp he).2

/-- Membership characterization of `configBlock`. -/
theorem mem_configBlock_iff {n q R : ℕ} (owner : Fin R → Fin n) (σ : Equiv.Perm (Fin R))
    (b : Fin (R / q)) (v : Fin n) :
    v ∈ configBlock (q := q) owner σ b ↔
      ∃ j : Fin q, owner (σ ⟨b.1 * q + j.1, by
        have hb := b.2; have hj := j.2
        have hle : (b.1 + 1) * q ≤ (R / q) * q := Nat.mul_le_mul_right q hb
        have hmul : (R / q) * q ≤ R := Nat.div_mul_le_self R q
        nlinarith⟩) = v := by
  simp [configBlock]

/-- Edge set of `configBlocksHypergraph`. -/
theorem configBlocksHypergraph_edges {n q R : ℕ} (owner : Fin R → Fin n)
    (σ : Equiv.Perm (Fin R)) :
    (configBlocksHypergraph (q := q) owner σ).edges =
      (Finset.univ.image (configBlock (q := q) owner σ)).filter (fun e ↦ e.card = q) := by rfl

/-- The hypergraph obtained by adding the simple configuration blocks of `σ` to base hypergraph
`H₀` (Step 2 of the regularization procedure, `main.tex:380, 452-460`). -/
def residualConfigHypergraph {n q R : ℕ} (H₀ : UniformHypergraph q (Fin n))
    (owner : Fin R → Fin n) (σ : Equiv.Perm (Fin R)) : UniformHypergraph q (Fin n) where
  edges := H₀.edges ∪ (configBlocksHypergraph (q := q) owner σ).edges
  edge_card := fun e he ↦ by
    rcases Finset.mem_union.mp he with h1 | h2
    · exact H₀.edge_card e h1
    · exact (configBlocksHypergraph (q := q) owner σ).edge_card e h2

/-- Edge set of `residualConfigHypergraph`. -/
theorem residualConfigHypergraph_edges {n q R : ℕ} (H₀ : UniformHypergraph q (Fin n))
    (owner : Fin R → Fin n) (σ : Equiv.Perm (Fin R)) :
    (residualConfigHypergraph H₀ owner σ).edges =
      H₀.edges ∪ (configBlocksHypergraph (q := q) owner σ).edges := by rfl

/-- The Bollobás `D`-regular `q`-uniform configuration-model hypergraph on `Fin n` associated to a
half-edge permutation `σ : Equiv.Perm (Fin (n * D))` (`main.tex:126, 462-487`). -/
def configModelHypergraph {n q D : ℕ} (σ : Equiv.Perm (Fin (n * D))) :
    UniformHypergraph q (Fin n) :=
  configBlocksHypergraph (q := q) halfEdgeVertex σ

/-- `configModelHypergraph σ` coincides with `residualConfigHypergraph (emptyHypergraph n q)
halfEdgeVertex σ`. -/
theorem configModelHypergraph_eq_residualConfigHypergraph {n q D : ℕ}
    (σ : Equiv.Perm (Fin (n * D))) :
    configModelHypergraph (q := q) σ =
      residualConfigHypergraph (emptyHypergraph n q) halfEdgeVertex σ := by
  ext e
  simp [configModelHypergraph, residualConfigHypergraph, emptyHypergraph]

/-- Each vertex `v` has degree in `configBlocksHypergraph owner σ` at most the number of stubs
owned by `v`. -/
theorem vertexDegree_configBlocksHypergraph_le {n q R : ℕ} (hq : 1 ≤ q)
    (owner : Fin R → Fin n) (σ : Equiv.Perm (Fin R)) (v : Fin n) :
    vertexDegree (configBlocksHypergraph (q := q) owner σ) v ≤
      (Finset.univ.filter (fun h : Fin R ↦ owner h = v)).card := by
  classical
  rw [vertexDegree_eq_card_filter]
  rcases Nat.eq_zero_or_pos R with rfl | hR_pos
  · have hemp : (configBlocksHypergraph (q := q) owner σ).edges = ∅ := by
      ext e
      simp only [configBlocksHypergraph, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨b, _⟩
      exact Fin.elim0 (b.cast (Nat.zero_div q))
    rw [hemp]; simp
  have hslot : ∀ e ∈ (configBlocksHypergraph (q := q) owner σ).edges.filter (v ∈ ·),
      ∃ b : Fin (R / q), ∃ j : Fin q,
        configBlock (q := q) owner σ b = e ∧
        owner (σ ⟨b.1 * q + j.1, by
          have hb := b.2; have hj := j.2
          have hle : (b.1 + 1) * q ≤ (R / q) * q := Nat.mul_le_mul_right q hb
          have hmul : (R / q) * q ≤ R := Nat.div_mul_le_self R q
          nlinarith⟩) = v := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, hv⟩
    rcases Finset.mem_filter.mp heE with ⟨himg, _⟩
    rcases Finset.mem_image.mp himg with ⟨b, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, _, hj⟩
    exact ⟨b, j, rfl, hj⟩
  let pickStub : ∀ e, e ∈ (configBlocksHypergraph (q := q) owner σ).edges.filter (v ∈ ·) → Fin R :=
    fun e he ↦
      let b := Classical.choose (hslot e he)
      let j := Classical.choose (Classical.choose_spec (hslot e he))
      σ ⟨b.1 * q + j.1, by
        have hb := b.2; have hj := j.2
        have hle : (b.1 + 1) * q ≤ (R / q) * q := Nat.mul_le_mul_right q hb
        have hmul : (R / q) * q ≤ R := Nat.div_mul_le_self R q
        nlinarith⟩
  refine Finset.card_le_card_of_injOn
    (fun e ↦ if he : e ∈ (configBlocksHypergraph (q := q) owner σ).edges.filter (v ∈ ·)
      then pickStub e he else ⟨0, hR_pos⟩) ?_ ?_
  · intro e he
    simp only [Finset.mem_coe] at he ⊢
    simp only [he, ↓reduceDIte, pickStub, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Classical.choose_spec (Classical.choose_spec (hslot e he))).2
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Finset.mem_coe] at he₁ he₂
    simp only [he₁, he₂, ↓reduceDIte, pickStub] at heq
    let b₁ := Classical.choose (hslot e₁ he₁)
    let j₁ := Classical.choose (Classical.choose_spec (hslot e₁ he₁))
    let b₂ := Classical.choose (hslot e₂ he₂)
    let j₂ := Classical.choose (Classical.choose_spec (hslot e₂ he₂))
    have hidx : b₁.1 * q + j₁.1 = b₂.1 * q + j₂.1 :=
      congrArg Fin.val (σ.injective heq)
    have hb_eq : b₁ = b₂ := by
      apply Fin.ext
      have h1 : (b₁.1 * q + j₁.1) / q = b₁.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₁.2, add_zero]
      have h2 : (b₂.1 * q + j₂.1) / q = b₂.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j₂.2, add_zero]
      rw [← h1, ← h2, hidx]
    have hspec₁ : configBlock (q := q) owner σ b₁ = e₁ :=
      (Classical.choose_spec (Classical.choose_spec (hslot e₁ he₁))).1
    have hspec₂ : configBlock (q := q) owner σ b₂ = e₂ :=
      (Classical.choose_spec (Classical.choose_spec (hslot e₂ he₂))).1
    exact hspec₁.symm.trans ((congrArg (configBlock (q := q) owner σ) hb_eq).trans hspec₂)

/-- Vertex degrees in `residualConfigHypergraph H₀ owner σ` are bounded by the base degree plus
the number of residual stubs owned by `v`. -/
theorem vertexDegree_residualConfigHypergraph_le {n q R : ℕ} (hq : 1 ≤ q)
    (H₀ : UniformHypergraph q (Fin n)) (owner : Fin R → Fin n) (σ : Equiv.Perm (Fin R))
    (v : Fin n) :
    vertexDegree (residualConfigHypergraph H₀ owner σ) v ≤
      vertexDegree H₀ v + (Finset.univ.filter (fun h : Fin R ↦ owner h = v)).card := by
  classical
  have h1 : vertexDegree (residualConfigHypergraph H₀ owner σ) v ≤
      vertexDegree H₀ v + vertexDegree (configBlocksHypergraph (q := q) owner σ) v := by
    simp only [vertexDegree_eq_card_filter, residualConfigHypergraph, Finset.filter_union]
    exact Finset.card_union_le _ _
  exact h1.trans (Nat.add_le_add_left (vertexDegree_configBlocksHypergraph_le hq owner σ v) _)

/-! ### Exact factorial probability bound for disjoint stub pairs in configuration blocks -/

/-- Exact permutation-counting upper bound: if `s : Fin m → Fin R` is injective and `f : Fin m →
Fin R` is any target tuple, at most `(R - m)!` permutations `τ : Equiv.Perm (Fin R)` satisfy
`∀ k, τ (s k) = f k`. -/
private lemma card_perm_agree_le {R m : ℕ} (s : Fin m → Fin R) (hs : Function.Injective s)
    (f : Fin m → Fin R) :
    (Finset.univ.filter (fun τ : Equiv.Perm (Fin R) ↦ ∀ k : Fin m, τ (s k) = f k)).card ≤
      Nat.factorial (R - m) := by
  classical
  let A := Finset.univ.filter (fun τ : Equiv.Perm (Fin R) ↦ ∀ k : Fin m, τ (s k) = f k)
  by_cases hne : A.Nonempty
  · obtain ⟨τ₀, hτ₀⟩ := hne
    have hτ₀_eq : ∀ k : Fin m, τ₀ (s k) = f k := (Finset.mem_filter.mp hτ₀).2
    let S : Finset (Fin R) := Finset.univ.image s
    have hScard : S.card = m := by
      rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin]
    have hcomp_card : Fintype.card {x : Fin R // x ∉ S} = R - m := by
      have h1 : Fintype.card {x : Fin R // x ∉ S} = (Finset.univ.filter (· ∉ S)).card := by
        rw [Fintype.card_subtype]
      rw [h1, Finset.filter_not,
        Finset.card_sdiff_of_subset (by intro x _; exact Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]
      have hfilt : (Finset.univ.filter (· ∈ S)) = S := by ext x; simp
      rw [hfilt, hScard]
    have hfix : ∀ τ ∈ A, ∀ x : Fin R, x ∈ S → (τ₀.symm * τ) x = x := by
      intro τ hτ x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, (Finset.mem_filter.mp hτ).2 k,
        ← hτ₀_eq k, Equiv.symm_apply_apply]
    have hpres : ∀ τ ∈ A, ∀ x : Fin R, (τ₀.symm * τ) x ∉ S ↔ x ∉ S := by
      intro τ hτ x
      constructor
      · intro hnot hx
        exact hnot (by rw [hfix τ hτ x hx]; exact hx)
      · intro hx hmem
        have hfx := hfix τ hτ ((τ₀.symm * τ) x) hmem
        have h1 : (τ₀.symm * τ) ((τ₀.symm * τ) x) = (τ₀.symm * τ) x := hfx
        have h2 : (τ₀.symm * τ) x = x := (τ₀.symm * τ).injective h1
        rw [h2] at hmem
        exact hx hmem
    let toSub : ∀ τ : Equiv.Perm (Fin R), τ ∈ A → Equiv.Perm {x : Fin R // x ∉ S} := fun τ hτ ↦
      { toFun := fun x ↦ ⟨(τ₀.symm * τ) x.1, (hpres τ hτ x.1).mpr x.2⟩
        invFun := fun x ↦ ⟨(τ₀.symm * τ).symm x.1, by
          intro hmem
          have h1 := hfix τ hτ ((τ₀.symm * τ).symm x.1) hmem
          rw [Equiv.apply_symm_apply] at h1
          exact x.2 (h1 ▸ hmem)⟩
        left_inv := fun x ↦ Subtype.ext ((τ₀.symm * τ).symm_apply_apply x.1)
        right_inv := fun x ↦ Subtype.ext ((τ₀.symm * τ).apply_symm_apply x.1) }
    have hinj : Set.InjOn (fun τ ↦ if h : τ ∈ A then toSub τ h else 1) (A : Set _) := by
      intro τ₁ h₁ τ₂ h₂ heq
      simp only [Finset.mem_coe] at h₁ h₂
      simp only [h₁, h₂, ↓reduceDIte] at heq
      have hmul : τ₀.symm * τ₁ = τ₀.symm * τ₂ := by
        ext x
        by_cases hx : x ∈ S
        · rw [hfix τ₁ h₁ x hx, hfix τ₂ h₂ x hx]
        · have hsub := Equiv.congr_fun heq ⟨x, hx⟩
          dsimp only [toSub, Equiv.coe_fn_mk] at hsub
          exact congrArg Fin.val (Subtype.mk.inj hsub)
      exact mul_left_cancel hmul
    calc A.card ≤ (Finset.univ : Finset (Equiv.Perm {x : Fin R // x ∉ S})).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = Fintype.card (Equiv.Perm {x : Fin R // x ∉ S}) := Finset.card_univ
      _ = Nat.factorial (Fintype.card {x : Fin R // x ∉ S}) := Fintype.card_perm
      _ = Nat.factorial (R - m) := by rw [hcomp_card]
  · change A.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Elementary falling-factorial lower bound: if `4 * t ≤ R`, then
`((R : ℝ) / 2) ^ (2 * t) * ((R - 2 * t)! : ℝ) ≤ (R! : ℝ)`. -/
private lemma falling_factorial_ge_half_pow {R m : ℕ} (hm : 2 * m ≤ R) :
    ((R : ℝ) / 2) ^ m * (Nat.factorial (R - m) : ℝ) ≤ (Nat.factorial R : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : 2 * k ≤ R := by omega
    have hprev := ih hk
    have hsub : R - k = (R - (k + 1)) + 1 := by omega
    have hfac : (Nat.factorial (R - k) : ℝ) =
        ((R - k : ℕ) : ℝ) * (Nat.factorial (R - (k + 1)) : ℝ) := by
      conv_lhs => rw [hsub, Nat.factorial_succ]
      have hsubR : ((R - k : ℕ) : ℝ) = ((R - (k + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast hsub
      push_cast; rw [hsubR]
    have hge : (R : ℝ) / 2 ≤ ((R - k : ℕ) : ℝ) := by
      have : R ≤ 2 * (R - k) := by omega
      have hR : (R : ℝ) ≤ 2 * ((R - k : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    calc ((R : ℝ) / 2) ^ (k + 1) * (Nat.factorial (R - (k + 1)) : ℝ)
        = ((R : ℝ) / 2) ^ k * (((R : ℝ) / 2) * (Nat.factorial (R - (k + 1)) : ℝ)) := by
          rw [pow_succ]; ring
      _ ≤ ((R : ℝ) / 2) ^ k * (((R - k : ℕ) : ℝ) * (Nat.factorial (R - (k + 1)) : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hge (by positivity)) (by positivity)
      _ = ((R : ℝ) / 2) ^ k * (Nat.factorial (R - k) : ℝ) := by rw [← hfac]
      _ ≤ (Nat.factorial R : ℝ) := hprev

/-- **Configuration-model stub-pair probability bound**: if `2 ≤ q`, `4 * t ≤ R`, and
`s : Fin (2 * t) → Fin R` is injective, then under `uniformOfFintype (Equiv.Perm (Fin R))`, the
probability that every pair `(s (2*i), s (2*i+1))` lands in the same valid `q`-block of `σ` is at
most `(4 * q / R) ^ t`. -/
theorem perm_prob_disjoint_pairs_in_blocks {q R t : ℕ} (hq : 1 ≤ q) (hR : 4 * t ≤ R)
    (s : Fin (2 * t) → Fin R) (hs : Function.Injective s) :
    ((uniformOfFintype (Equiv.Perm (Fin R))).toOuterMeasure
      {σ : Equiv.Perm (Fin R) |
        ∀ i : Fin t,
          (σ.symm (s ⟨2 * i.1, by have := i.2; omega⟩)).1 / q =
            (σ.symm (s ⟨2 * i.1 + 1, by have := i.2; omega⟩)).1 / q ∧
          (σ.symm (s ⟨2 * i.1, by have := i.2; omega⟩)).1 / q < R / q}).toReal ≤
      (4 * (q : ℝ) / (R : ℝ)) ^ t := by
  classical
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [pow_zero]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by rw [ENNReal.ofReal_one]; exact toOuterMeasure_le_one _ _)
  have hR_pos : 0 < R := by omega
  let μ := uniformOfFintype (Equiv.Perm (Fin R))
  let E_σ : Set (Equiv.Perm (Fin R)) :=
    {σ | ∀ i : Fin t,
      (σ.symm (s ⟨2 * i.1, by have := i.2; omega⟩)).1 / q =
        (σ.symm (s ⟨2 * i.1 + 1, by have := i.2; omega⟩)).1 / q ∧
      (σ.symm (s ⟨2 * i.1, by have := i.2; omega⟩)).1 / q < R / q}
  let E_τ : Finset (Equiv.Perm (Fin R)) := Finset.univ.filter fun τ ↦
    ∀ i : Fin t,
      (τ (s ⟨2 * i.1, by have := i.2; omega⟩)).1 / q =
        (τ (s ⟨2 * i.1 + 1, by have := i.2; omega⟩)).1 / q ∧
      (τ (s ⟨2 * i.1, by have := i.2; omega⟩)).1 / q < R / q
  -- Replace `σ ↦ σ.symm` via bijection
  have hcard_eq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin R) ↦ σ ∈ E_σ)).card =
      E_τ.card := by
    refine Finset.card_bij (fun σ _ ↦ σ.symm) (fun σ hσ ↦ ?_)
      (fun _ _ _ _ h ↦ Equiv.symm_bijective.injective h) (fun τ hτ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_σ, E_τ, Set.mem_ofPred_eq] at hσ ⊢
      exact hσ
    · refine ⟨τ.symm, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_σ, E_τ, Set.mem_ofPred_eq] at hτ ⊢
      simpa using hτ
  -- Express `(μ.toOuterMeasure E_σ).toReal = E_τ.card / R!`
  have hprob_eq : (μ.toOuterMeasure E_σ).toReal = (E_τ.card : ℝ) / (Nat.factorial R : ℝ) := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    have hpt : ∀ σ : Equiv.Perm (Fin R), (μ σ).toReal = 1 / (Nat.factorial R : ℝ) := by
      intro σ
      simp only [μ, uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_perm, Fintype.card_fin, one_div]
    simp_rw [hpt]
    rw [← Finset.mul_sum, Finset.sum_boole, hcard_eq]
    ring
  rw [hprob_eq]
  -- Parameterize the image tuple `τ ∘ s` by `Code := Fin t → Fin (R / q) × Fin q × Fin q`
  let Code := Fin t → Fin (R / q) × Fin q × Fin q
  let decode : Code → Fin (2 * t) → Fin R := fun c k ↦
    let i : Fin t := ⟨k.1 / 2, by have := k.2; omega⟩
    let b := (c i).1
    let j := if k.1 % 2 = 0 then (c i).2.1 else (c i).2.2
    ⟨b.1 * q + j.1, by
      have hb := b.2; have hj := j.2
      have hle : (b.1 + 1) * q ≤ (R / q) * q := Nat.mul_le_mul_right q hb
      have hmul : (R / q) * q ≤ R := Nat.div_mul_le_self R q
      nlinarith⟩
  have hcover : E_τ ⊆ Finset.univ.biUnion (fun c : Code ↦
      Finset.univ.filter (fun τ : Equiv.Perm (Fin R) ↦
        ∀ k : Fin (2 * t), τ (s k) = decode c k)) := by
    intro τ hτ
    have hτ' := (Finset.mem_filter.mp hτ).2
    let c : Code := fun i ↦
      (⟨(τ (s ⟨2 * i.1, by have := i.2; omega⟩)).1 / q, (hτ' i).2⟩,
       ⟨(τ (s ⟨2 * i.1, by have := i.2; omega⟩)).1 % q, Nat.mod_lt _ (by omega)⟩,
       ⟨(τ (s ⟨2 * i.1 + 1, by have := i.2; omega⟩)).1 % q, Nat.mod_lt _ (by omega)⟩)
    rw [Finset.mem_biUnion]
    refine ⟨c, Finset.mem_univ c, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, fun k ↦ ?_⟩⟩
    apply Fin.ext
    simp only [decode, c]
    by_cases hpar : k.1 % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have hk_eq : (⟨2 * (k.1 / 2), by have := k.2; omega⟩ : Fin (2 * t)) = k :=
        Fin.ext (by dsimp only; omega)
      rw [hk_eq, mul_comm]
      exact (Nat.div_add_mod _ q).symm
    · simp only [hpar, ↓reduceIte]
      have hk_eq : (⟨2 * (k.1 / 2) + 1, by have := k.2; omega⟩ : Fin (2 * t)) = k :=
        Fin.ext (by dsimp only; omega)
      rw [(hτ' ⟨k.1 / 2, by have := k.2; omega⟩).1, hk_eq, mul_comm]
      exact (Nat.div_add_mod _ q).symm
  have hE_card : E_τ.card ≤ ((R / q) * q * q) ^ t * Nat.factorial (R - 2 * t) := by
    calc E_τ.card
        ≤ (Finset.univ.biUnion (fun c : Code ↦
            Finset.univ.filter (fun τ : Equiv.Perm (Fin R) ↦
              ∀ k : Fin (2 * t), τ (s k) = decode c k))).card := Finset.card_le_card hcover
      _ ≤ ∑ c : Code, (Finset.univ.filter (fun τ : Equiv.Perm (Fin R) ↦
            ∀ k : Fin (2 * t), τ (s k) = decode c k)).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : Code, Nat.factorial (R - 2 * t) :=
          Finset.sum_le_sum fun c _ ↦ card_perm_agree_le s hs (decode c)
      _ = Fintype.card Code * Nat.factorial (R - 2 * t) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = ((R / q) * q * q) ^ t * Nat.factorial (R - 2 * t) := by
          simp only [Code, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin,
            Finset.prod_const, Finset.card_univ, mul_assoc]
  have hcode_le : ((R / q) * q * q : ℕ) ≤ R * q :=
    Nat.mul_le_mul_right q (Nat.div_mul_le_self R q)
  have hE_cardR : (E_τ.card : ℝ) ≤ ((R : ℝ) * (q : ℝ)) ^ t * (Nat.factorial (R - 2 * t) : ℝ) := by
    have h1 : E_τ.card ≤ (R * q) ^ t * Nat.factorial (R - 2 * t) :=
      hE_card.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcode_le t))
    exact_mod_cast h1
  have hff : ((R : ℝ) / 2) ^ (2 * t) * (Nat.factorial (R - 2 * t) : ℝ) ≤ (Nat.factorial R : ℝ) :=
    falling_factorial_ge_half_pow (by omega)
  have hfac_pos : (0 : ℝ) < (Nat.factorial R : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos R)
  have hff_pos : (0 : ℝ) < ((R : ℝ) / 2) ^ (2 * t) * (Nat.factorial (R - 2 * t) : ℝ) := by
    have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR_pos
    have hf' : (0 : ℝ) < (Nat.factorial (R - 2 * t) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    positivity
  rw [div_le_iff₀ hfac_pos]
  calc (E_τ.card : ℝ)
      ≤ ((R : ℝ) * (q : ℝ)) ^ t * (Nat.factorial (R - 2 * t) : ℝ) := hE_cardR
    _ = (4 * (q : ℝ) / (R : ℝ)) ^ t *
          (((R : ℝ) / 2) ^ (2 * t) * (Nat.factorial (R - 2 * t) : ℝ)) := by
        have hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
        rw [pow_mul, show ((R : ℝ) / 2) ^ 2 = (R : ℝ) ^ 2 / 4 by ring, ← mul_assoc, ← mul_pow]
        congr 2
        field_simp [hRne]
    _ ≤ (4 * (q : ℝ) / (R : ℝ)) ^ t * (Nat.factorial R : ℝ) :=
        mul_le_mul_of_nonneg_left hff (by positivity)


end

end Papers.arxiv_2404_06087
