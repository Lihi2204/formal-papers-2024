module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Ellis Hershkowitz, Richard Z Huang,
   "Simple Length-Constrained Minimum Spanning Trees", arXiv:2410.08170,
   https://arxiv.org/abs/2410.08170. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.BFSTree
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import CslibFrontier.Probability.PMF.Map
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions and Algorithm 1 for Length-Constrained MST

This module formalizes the length-constrained minimum spanning tree problem, $h$-length-constrained
distances $d^{(h)}(u, v)$ and shortest paths $P_h(u, v)$, rooted shortest-path (BFS) trees, and
Algorithm 1 from Sections 1–2 of Hershkowitz and Huang,
*Simple Length-Constrained Minimum Spanning Trees* (`arXiv:2410.08170`).

## Main definitions

* `Papers.arxiv_2410_08170.walkWeight`: total edge weight along a walk.
* `Papers.arxiv_2410_08170.IsLengthConstrainedSpanningTree`: a spanning tree of diameter at most
  `h`.
* `Papers.arxiv_2410_08170.optWeight`: optimal weight `OPT_h` of a length-constrained spanning
  tree.
* `Papers.arxiv_2410_08170.hopDist`, `Papers.arxiv_2410_08170.minHopWalkGraph`: $h$-hop
  distance $d^{(h)}(u, v)$ and the edge subgraph of a realizing $h$-length walk $P_h(u, v)$.
* `Papers.arxiv_2410_08170.bfsForest`: canonical rooted shortest-path tree/forest of a graph.
* `Papers.arxiv_2410_08170.RoundState`, `Papers.arxiv_2410_08170.bernoulliPMF`,
  `Papers.arxiv_2410_08170.sampleActivePMF`, `Papers.arxiv_2410_08170.mergeStep`,
  `Papers.arxiv_2410_08170.algStarsRoundsPMF`, `Papers.arxiv_2410_08170.algStarsPMF`:
  Algorithm 1.
* `Papers.arxiv_2410_08170.algStarsAmplifiedPMF`: independent-trial amplification of Algorithm 1.
-/

public section

namespace Papers.arxiv_2410_08170

open SimpleGraph
open scoped NNReal ENNReal

section ProblemDefs

variable {V : Type*}

/-- Total edge weight of a walk `p` under an edge-weight function `w : Sym2 V → ℝ`. -/
def walkWeight {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.edges.map w).sum

@[simp]
lemma walkWeight_nil {G : SimpleGraph V} (w : Sym2 V → ℝ) (u : V) :
    walkWeight w (Walk.nil : G.Walk u u) = 0 := by
  simp [walkWeight]

@[simp]
lemma walkWeight_cons {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v x : V}
    (h : G.Adj u v) (p : G.Walk v x) :
    walkWeight w (Walk.cons h p) = w s(u, v) + walkWeight w p := by
  simp [walkWeight]

lemma walkWeight_append {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v x : V}
    (p : G.Walk u v) (q : G.Walk v x) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  simp [walkWeight, Walk.edges_append]

lemma walkWeight_copy {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkWeight w (p.copy hu hv) = walkWeight w p := by
  subst hu hv
  rfl

lemma walkWeight_mapLe {G H : SimpleGraph V} (hle : G ≤ H) (w : Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) :
    walkWeight w (p.mapLe hle) = walkWeight w p := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    simp only [Walk.mapLe, Walk.map_cons, walkWeight_cons]
    exact congrArg (w s(_, _) + ·) ih

lemma walkWeight_nonneg {G : SimpleGraph V} {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    {u v : V} (p : G.Walk u v) : 0 ≤ walkWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [walkWeight_cons]
    exact add_nonneg (hw _) ih

lemma walkWeight_bypass_le [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) {u v : V} (p : G.Walk u v) :
    walkWeight w p.bypass ≤ walkWeight w p := by
  unfold walkWeight
  have hsub : p.bypass.edges.Sublist p.edges := Walk.edges_bypass_sublist_edges p
  have hmap : (p.bypass.edges.map w).Sublist (p.edges.map w) := hsub.map w
  exact hmap.sum_le_sum fun a ha => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
    exact hw e

/-- The subgraph of `G` formed by the edges traversed by a walk `p`. -/
def walkGraph {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet p.edgeSet

lemma walkGraph_le {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkGraph p ≤ G := by
  intro x y hxy
  rw [walkGraph, SimpleGraph.fromEdgeSet_adj] at hxy
  exact p.edges_subset_edgeSet hxy.1

lemma edgeSet_walkGraph {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (walkGraph p).edgeSet = p.edgeSet := by
  rw [walkGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  constructor
  · exact fun h => h.1
  · intro he
    exact ⟨he, fun hd => G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he) hd⟩

lemma edist_walkGraph_le {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    (walkGraph p).edist u v ≤ p.length := by
  let q : (walkGraph p).Walk u v := p.transfer (walkGraph p) fun e he => by
    rw [edgeSet_walkGraph]
    exact he
  have hlen : q.length = p.length := Walk.length_transfer p _
  exact (SimpleGraph.edist_le q).trans (by rw [hlen])

lemma edgeWeightSum_mono [Finite V] {H₁ H₂ : SimpleGraph V} (hle : H₁ ≤ H₂)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    H₁.edgeWeightSum w ≤ H₂.edgeWeightSum w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hw e)
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono hle he

lemma edgeWeightSum_nonneg [Finite V] (H : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) : 0 ≤ H.edgeWeightSum w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  exact Finset.sum_nonneg fun e _ => hw e

lemma edgeWeightSum_sup_le [Finite V] (H₁ H₂ : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) :
    (H₁ ⊔ H₂).edgeWeightSum w ≤ H₁.edgeWeightSum w + H₂.edgeWeightSum w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset,
    SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  have hsub : (H₁ ⊔ H₂).edgeFinset = H₁.edgeFinset ∪ H₂.edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [hsub]
  have h1 := Finset.sum_union_inter (s₁ := H₁.edgeFinset) (s₂ := H₂.edgeFinset) (f := w)
  have h2 : 0 ≤ ∑ e ∈ H₁.edgeFinset ∩ H₂.edgeFinset, w e :=
    Finset.sum_nonneg fun e _ => hw e
  linarith

lemma edgeWeightSum_bot [Finite V] (w : Sym2 V → ℝ) :
    (⊥ : SimpleGraph V).edgeWeightSum w = 0 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  simp

lemma edgeWeightSum_walkGraph_le [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e, 0 ≤ w e) {u v : V} (p : G.Walk u v) :
    (walkGraph p).edgeWeightSum w ≤ walkWeight w p := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
  have hsub : (walkGraph p).edgeFinset ⊆ p.edges.toFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset, edgeSet_walkGraph, Walk.mem_edgeSet] at he
    exact List.mem_toFinset.mpr he
  calc
    ∑ e ∈ (walkGraph p).edgeFinset, w e
      ≤ ∑ e ∈ p.edges.toFinset, w e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hw e)
    _ ≤ (p.edges.map w).sum := by
        induction p.edges with
        | nil => simp
        | cons a l ih =>
          simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
          by_cases ha : a ∈ l.toFinset
          · rw [Finset.insert_eq_of_mem ha]
            linarith [hw a]
          · rw [Finset.sum_insert ha]
            linarith

private lemma finite_csInf_mem {S : Set ℝ} (hfin : S.Finite) (hne : S.Nonempty) :
    sInf S ∈ S := by
  classical
  have hne' : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image hfin.toFinset id hne'
  have hmS : m ∈ S := hfin.mem_toFinset.mp hm
  have hleast : IsLeast S m :=
    ⟨hmS, fun x hx => hmin x (hfin.mem_toFinset.mpr hx)⟩
  rw [hleast.csInf_eq]
  exact hmS

/-- A spanning tree `T` of `G` satisfying the diameter constraint `T.ediam ≤ h`. -/
def IsLengthConstrainedSpanningTree (G : SimpleGraph V) (h : ℕ) (T : SimpleGraph V) : Prop :=
  G.IsSpanningTree T ∧ T.ediam ≤ h

lemma isLengthConstrainedSpanningTree_iff {G T : SimpleGraph V} {h : ℕ} :
    IsLengthConstrainedSpanningTree G h T ↔ G.IsSpanningTree T ∧ T.ediam ≤ h := Iff.rfl

lemma IsLengthConstrainedSpanningTree.isSpanningTree {G T : SimpleGraph V} {h : ℕ}
    (hT : IsLengthConstrainedSpanningTree G h T) : G.IsSpanningTree T := hT.1

lemma IsLengthConstrainedSpanningTree.le {G T : SimpleGraph V} {h : ℕ}
    (hT : IsLengthConstrainedSpanningTree G h T) : T ≤ G := hT.1.1

lemma IsLengthConstrainedSpanningTree.isTree {G T : SimpleGraph V} {h : ℕ}
    (hT : IsLengthConstrainedSpanningTree G h T) : T.IsTree := hT.1.2

lemma IsLengthConstrainedSpanningTree.ediam_le {G T : SimpleGraph V} {h : ℕ}
    (hT : IsLengthConstrainedSpanningTree G h T) : T.ediam ≤ h := hT.2

/-- Existence of at least one spanning tree of `G` with diameter at most `h`. -/
def HasLengthConstrainedSpanningTree (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∃ T : SimpleGraph V, IsLengthConstrainedSpanningTree G h T

lemma IsLengthConstrainedSpanningTree.has {G T : SimpleGraph V} {h : ℕ}
    (hT : IsLengthConstrainedSpanningTree G h T) : HasLengthConstrainedSpanningTree G h :=
  ⟨T, hT⟩

lemma HasLengthConstrainedSpanningTree.edist_le {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) (u v : V) :
    G.edist u v ≤ h := by
  obtain ⟨T, ⟨hTle, _⟩, hTdiam⟩ := hG
  exact (SimpleGraph.edist_anti hTle).trans ((SimpleGraph.edist_le_ediam).trans hTdiam)

/-- The optimal weight `OPT_h` of a spanning tree of `G` with diameter at most `h`. -/
noncomputable def optWeight (G : SimpleGraph V) (w : Sym2 V → ℝ) (h : ℕ) : ℝ :=
  sInf ((fun T => T.edgeWeightSum w) ''
    { T : SimpleGraph V | IsLengthConstrainedSpanningTree G h T })

lemma exists_optSpanningTree [Finite V] {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) (w : Sym2 V → ℝ) :
    ∃ T : SimpleGraph V, IsLengthConstrainedSpanningTree G h T ∧
      T.edgeWeightSum w = optWeight G w h := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Set ℝ :=
    (fun T : SimpleGraph V => T.edgeWeightSum w) ''
      { T : SimpleGraph V | IsLengthConstrainedSpanningTree G h T }
  have hSfin : S.Finite := (Set.toFinite _).image _
  have hSne : S.Nonempty := by
    obtain ⟨T, hT⟩ := hG
    exact ⟨T.edgeWeightSum w, T, hT, rfl⟩
  obtain ⟨T, hT, hTw⟩ := finite_csInf_mem hSfin hSne
  exact ⟨T, hT, hTw⟩

lemma optWeight_le [Finite V] {G : SimpleGraph V} {h : ℕ} (w : Sym2 V → ℝ)
    {T : SimpleGraph V} (hT : IsLengthConstrainedSpanningTree G h T) :
    optWeight G w h ≤ T.edgeWeightSum w := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hSfin :
      ((fun T : SimpleGraph V => T.edgeWeightSum w) ''
        { T : SimpleGraph V | IsLengthConstrainedSpanningTree G h T }).Finite :=
    (Set.toFinite _).image _
  exact csInf_le hSfin.bddBelow ⟨T, hT, rfl⟩

lemma optWeight_nonneg [Finite V] {G : SimpleGraph V} {h : ℕ}
    (hG : HasLengthConstrainedSpanningTree G h) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    0 ≤ optWeight G w h := by
  obtain ⟨T, _, hTw⟩ := exists_optSpanningTree hG w
  rw [← hTw]
  exact edgeWeightSum_nonneg T hw

/-- Set of weights of all walks in `G` from `u` to `v` of length at most `h`. -/
def hopWalkWeights (G : SimpleGraph V) (w : Sym2 V → ℝ) (h : ℕ) (u v : V) : Set ℝ :=
  { c : ℝ | ∃ p : G.Walk u v, p.length ≤ h ∧ walkWeight w p = c }

private lemma finite_lists_le_length [Finite V] (m : ℕ) :
    Set.Finite { l : List V | l.length ≤ m } := by
  induction m with
  | zero =>
    refine Set.Finite.subset (Set.finite_singleton []) ?_
    intro l hl
    simp only [Set.mem_ofPred_eq, Nat.le_zero, List.length_eq_zero_iff] at hl
    exact hl
  | succ m ih =>
    have hsub : { l : List V | l.length ≤ m + 1 } ⊆
        { l : List V | l.length ≤ m } ∪
          (fun p : V × List V => p.1 :: p.2) '' (Set.univ ×ˢ { l : List V | l.length ≤ m }) := by
      intro l hl
      cases l with
      | nil => exact Or.inl (by simp)
      | cons a tl =>
        simp only [Set.mem_ofPred_eq, List.length_cons, Nat.add_le_add_iff_right] at hl
        exact Or.inr ⟨(a, tl), ⟨Set.mem_univ a, hl⟩, rfl⟩
    exact (ih.union ((Set.finite_univ.prod ih).image _)).subset hsub

lemma finite_hopWalkWeights [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (h : ℕ) (u v : V) :
    (hopWalkWeights G w h u v).Finite := by
  classical
  let f : List V → ℝ := fun l =>
    ((l.zip l.tail).map fun p => w s(p.1, p.2)).sum
  have hsub : hopWalkWeights G w h u v ⊆ f '' { l : List V | l.length ≤ h + 1 } := by
    rintro c ⟨p, hlen, rfl⟩
    refine ⟨p.support, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, Walk.length_support]
      omega
    · simp only [f, walkWeight]
      congr 1
      clear hlen
      induction p with
      | nil => simp
      | cons hadj p ih =>
        cases p with
        | nil => simp
        | cons hadj' q =>
          simp only [Walk.support_cons, List.tail_cons, List.zip_cons_cons, List.map_cons,
            Walk.edges_cons] at ih ⊢
          exact congrArg (w s(_, _) :: ·) ih
  exact ((finite_lists_le_length (V := V) (h + 1)).image f).subset hsub

/-- The $h$-length-constrained distance $d^{(h)}(u, v)$ in `(G, w)`. -/
noncomputable def hopDist (G : SimpleGraph V) (w : Sym2 V → ℝ) (h : ℕ) (u v : V) : ℝ :=
  sInf (hopWalkWeights G w h u v)

lemma exists_minHopWalk [Finite V] {G : SimpleGraph V} {h : ℕ} {u v : V}
    (hreach : G.edist u v ≤ h) (w : Sym2 V → ℝ) :
    ∃ p : G.Walk u v, p.length ≤ h ∧ walkWeight w p = hopDist G w h u v := by
  have hne_top : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top h) hreach
  obtain ⟨q, hq⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
  have hqlen : q.length ≤ h := by
    have : (q.length : ℕ∞) ≤ (h : ℕ∞) := hq.symm ▸ hreach
    exact_mod_cast this
  have hne : (hopWalkWeights G w h u v).Nonempty := ⟨walkWeight w q, q, hqlen, rfl⟩
  exact finite_csInf_mem (finite_hopWalkWeights G w h u v) hne

lemma hopDist_le_walkWeight [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) {h : ℕ}
    {u v : V} (p : G.Walk u v) (hlen : p.length ≤ h) :
    hopDist G w h u v ≤ walkWeight w p :=
  csInf_le (finite_hopWalkWeights G w h u v).bddBelow ⟨p, hlen, rfl⟩

lemma hopDist_self [Finite V] (G : SimpleGraph V) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (h : ℕ) (u : V) : hopDist G w h u u = 0 := by
  apply le_antisymm
  · simpa using hopDist_le_walkWeight G w (Walk.nil : G.Walk u u) (Nat.zero_le h)
  · refine le_csInf ⟨0, Walk.nil, Nat.zero_le h, by simp⟩ ?_
    rintro c ⟨p, _, rfl⟩
    exact walkWeight_nonneg hw p

/-- A canonical minimum-weight $h$-length walk subgraph $P_h(u, v)$ in `G`. -/
noncomputable def minHopWalkGraph [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (h : ℕ)
    (u v : V) : SimpleGraph V := by
  classical
  exact if hreach : G.edist u v ≤ h then
    walkGraph (exists_minHopWalk hreach w).choose
  else ⊥

lemma minHopWalkGraph_le [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (h : ℕ) (u v : V) :
    minHopWalkGraph G w h u v ≤ G := by
  classical
  unfold minHopWalkGraph
  split_ifs with hreach
  · exact walkGraph_le _
  · exact bot_le

lemma edist_minHopWalkGraph_le [Finite V] {G : SimpleGraph V} {h : ℕ} {u v : V}
    (hreach : G.edist u v ≤ h) (w : Sym2 V → ℝ) :
    (minHopWalkGraph G w h u v).edist u v ≤ h := by
  classical
  unfold minHopWalkGraph
  rw [dite_eq_left hreach]
  have hspec := (exists_minHopWalk hreach w).choose_spec
  exact (edist_walkGraph_le _).trans (by exact_mod_cast hspec.1)

lemma edgeWeightSum_minHopWalkGraph_le [Finite V] {G : SimpleGraph V} {h : ℕ} {u v : V}
    (hreach : G.edist u v ≤ h) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (minHopWalkGraph G w h u v).edgeWeightSum w ≤ hopDist G w h u v := by
  classical
  unfold minHopWalkGraph
  rw [dite_eq_left hreach]
  have hspec := (exists_minHopWalk hreach w).choose_spec
  exact (edgeWeightSum_walkGraph_le hw _).trans (le_of_eq hspec.2)

end ProblemDefs

section BFSTree

variable {V : Type*}

private lemma exists_bfsParent {H : SimpleGraph V} {r v : V}
    (hreach : H.Reachable r v) (hne : v ≠ r) :
    ∃ p : V, H.Adj p v ∧ H.dist r p + 1 = H.dist r v := by
  have hpos : 0 < H.dist r v := hreach.pos_dist_of_ne hne.symm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hed : H.edist r v = (k + 1 : ℕ) := by
    rw [← hreach.coe_dist_eq_edist, hk]
  obtain ⟨p, hadj, hp⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed
  have hpreach : H.Reachable r p := SimpleGraph.reachable_of_edist_ne_top (by rw [hp]; simp)
  have hpdist : H.dist r p = k := by
    have h1 : (H.dist r p : ℕ∞) = (k : ℕ∞) := by rw [hpreach.coe_dist_eq_edist, hp]
    exact_mod_cast h1
  exact ⟨p, hadj, by omega⟩

/-- Parent pointer for a canonical BFS shortest-path forest of `H` rooted at `r`. -/
noncomputable def bfsParent (H : SimpleGraph V) (r v : V) : V := by
  classical
  exact if h : H.Reachable r v ∧ v ≠ r then (exists_bfsParent h.1 h.2).choose else r

lemma bfsParent_adj {H : SimpleGraph V} {r v : V} (hreach : H.Reachable r v) (hne : v ≠ r) :
    H.Adj (bfsParent H r v) v := by
  classical
  unfold bfsParent
  have hcond : H.Reachable r v ∧ v ≠ r := ⟨hreach, hne⟩
  rw [dite_eq_left hcond]
  exact (exists_bfsParent hreach hne).choose_spec.1

lemma dist_bfsParent_add_one {H : SimpleGraph V} {r v : V} (hreach : H.Reachable r v)
    (hne : v ≠ r) :
    H.dist r (bfsParent H r v) + 1 = H.dist r v := by
  classical
  unfold bfsParent
  have hcond : H.Reachable r v ∧ v ≠ r := ⟨hreach, hne⟩
  rw [dite_eq_left hcond]
  exact (exists_bfsParent hreach hne).choose_spec.2

/-- A canonical BFS shortest-path forest of `H` rooted at `r` (a spanning BFS tree when `H` is
connected). -/
noncomputable def bfsForest (H : SimpleGraph V) (r : V) : SimpleGraph V where
  Adj x y :=
    (H.Reachable r x ∧ x ≠ r ∧ bfsParent H r x = y) ∨
    (H.Reachable r y ∧ y ≠ r ∧ bfsParent H r y = x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    rintro x (⟨hr, hne, heq⟩ | ⟨hr, hne, heq⟩)
    · have hadj := bfsParent_adj hr hne
      rw [heq] at hadj
      exact H.ne_of_adj hadj rfl
    · have hadj := bfsParent_adj hr hne
      rw [heq] at hadj
      exact H.ne_of_adj hadj rfl⟩

lemma bfsForest_le (H : SimpleGraph V) (r : V) : bfsForest H r ≤ H := by
  rintro x y (⟨hr, hne, rfl⟩ | ⟨hr, hne, rfl⟩)
  · exact (bfsParent_adj hr hne).symm
  · exact bfsParent_adj hr hne

lemma edgeWeightSum_bfsForest_le [Finite V] (H : SimpleGraph V) (r : V)
    {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (bfsForest H r).edgeWeightSum w ≤ H.edgeWeightSum w :=
  edgeWeightSum_mono (bfsForest_le H r) hw

lemma bfsForest_edist_eq {H : SimpleGraph V} {r v : V} (hreach : H.Reachable r v) :
    (bfsForest H r).edist r v = H.edist r v := by
  apply le_antisymm
  · rw [← hreach.coe_dist_eq_edist]
    suffices ∀ d : ℕ, ∀ x : V, H.Reachable r x → H.dist r x = d →
        (bfsForest H r).edist r x ≤ d from this (H.dist r v) v hreach rfl
    intro d
    induction d with
    | zero =>
      intro x hxr hdx
      have hxeq : x = r := (hxr.dist_eq_zero_iff.mp hdx).symm
      subst hxeq
      simp
    | succ d ih =>
      intro x hxr hdx
      have hne : x ≠ r := by
        intro heq
        subst heq
        simp at hdx
      have hadjH : H.Adj (bfsParent H r x) x := bfsParent_adj hxr hne
      have hdistp : H.dist r (bfsParent H r x) = d := by
        have := dist_bfsParent_add_one hxr hne
        omega
      have hpr : H.Reachable r (bfsParent H r x) :=
        hxr.trans (Reachable.symm ⟨hadjH.toWalk⟩)
      have hstep : (bfsForest H r).Adj (bfsParent H r x) x :=
        Or.inr ⟨hxr, hne, rfl⟩
      have h1 : (bfsForest H r).edist r (bfsParent H r x) ≤ d := ih _ hpr hdistp
      calc
        (bfsForest H r).edist r x
          ≤ (bfsForest H r).edist r (bfsParent H r x) +
              (bfsForest H r).edist (bfsParent H r x) x :=
            SimpleGraph.edist_triangle
        _ ≤ (d : ℕ∞) + 1 := by
            gcongr
            exact SimpleGraph.edist_le hstep.toWalk
        _ = ((d + 1 : ℕ) : ℕ∞) := by norm_cast
  · exact SimpleGraph.edist_anti (bfsForest_le H r)

lemma isAcyclic_bfsForest (H : SimpleGraph V) (r : V) : (bfsForest H r).IsAcyclic := by
  classical
  intro v c hc
  have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image c.support.toFinset (H.dist r) hne
  have hu_supp : u ∈ c.support := List.mem_toFinset.mp hu_mem
  let c' : (bfsForest H r).Walk u u := c.rotate u hu_supp
  have hc' : c'.IsCycle := hc.rotate hu_supp
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  have hsupp_sub : ∀ x ∈ c'.support, H.dist r x ≤ H.dist r u := fun x hx => by
    have hx' : x ∈ c.support := (Walk.mem_support_rotate_iff c u hu_supp).mp hx
    exact hu_max x (List.mem_toFinset.mpr hx')
  cases hce : c' with
  | nil => simp [hce] at hlen3
  | @cons _ a _ hadj_ua rest =>
    cases hre : rest with
    | nil => simp [hce, hre] at hlen3
    | cons _ _ =>
      obtain ⟨b, q, hadj_bu, hq_eq⟩ := Walk.exists_cons_eq_concat hadj_ua rest
      have ha_supp : a ∈ c'.support := by
        rw [hce]
        simp
      have hb_supp : b ∈ c'.support := by
        rw [hce, hq_eq]
        simp [Walk.support_concat]
      have ha_le : H.dist r a ≤ H.dist r u := hsupp_sub a ha_supp
      have hb_le : H.dist r b ≤ H.dist r u := hsupp_sub b hb_supp
      have ha_par : bfsParent H r u = a := by
        rcases hadj_ua with ⟨_, _, h⟩ | ⟨hra, hnea, hpa⟩
        · exact h
        · have hlt := dist_bfsParent_add_one hra hnea
          rw [hpa] at hlt
          omega
      have hb_par : bfsParent H r u = b := by
        rcases hadj_bu.symm with ⟨_, _, h⟩ | ⟨hrb, hneb, hpb⟩
        · exact h
        · have hlt := dist_bfsParent_add_one hrb hneb
          rw [hpb] at hlt
          omega
      have hab : a = b := ha_par.symm.trans hb_par
      have hnd : c'.support.tail.Nodup := hc'.support_nodup
      rw [hce] at hnd
      simp only [Walk.support_cons, List.tail_cons] at hnd
      cases hq_cases : q with
      | nil =>
        have hlen1 : (Walk.cons hadj_ua rest).length = 1 := by
          rw [hq_eq, hq_cases]; rfl
        rw [hce] at hlen3
        omega
      | @cons _ a' _ hadj_ua' q' =>
        have ha_eq : a' = a := by
          have hpair := congrArg (fun p : (bfsForest H r).Walk u u => p.snd)
            (hq_eq.trans (by rw [hq_cases]))
          simpa using hpair.symm
        subst ha_eq
        have hrest_eq : rest = q'.concat hadj_bu := by
          have hpair := hq_eq.trans (by rw [hq_cases])
          rw [Walk.concat_cons] at hpair
          exact eq_of_heq (Walk.cons.inj hpair).2
        rw [hrest_eq] at hnd
        rw [Walk.support_concat] at hnd
        cases hq' : q' with
        | nil =>
          have hlen2 : c'.length = 2 := by
            rw [hce, hq_eq, hq_cases, hq']; rfl
          omega
        | cons _ q'' =>
          have hb_mem : b ∈ (q''.concat hadj_bu).support := by
            rw [Walk.support_concat]
            simp [Walk.end_mem_support]
          rw [hq', Walk.support_cons, List.cons_append, List.nodup_cons] at hnd
          have hb_in : b ∈ q''.support ++ [u] := by
            rw [← Walk.support_concat]
            exact hb_mem
          exact hnd.1 (hab ▸ hb_in)

lemma isBFSTree_bfsForest {H : SimpleGraph V} (hconn : H.Connected) (r : V) :
    H.IsBFSTree (bfsForest H r) r := by
  have htree_conn : (bfsForest H r).Connected := by
    have : Nonempty V := hconn.nonempty
    refine SimpleGraph.Connected.mk fun u v => ?_
    have hu : (bfsForest H r).Reachable r u :=
      SimpleGraph.reachable_of_edist_ne_top (by
        rw [bfsForest_edist_eq (hconn r u)]
        exact SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn r u))
    have hv : (bfsForest H r).Reachable r v :=
      SimpleGraph.reachable_of_edist_ne_top (by
        rw [bfsForest_edist_eq (hconn r v)]
        exact SimpleGraph.edist_ne_top_iff_reachable.mpr (hconn r v))
    exact hu.symm.trans hv
  refine ⟨⟨htree_conn, isAcyclic_bfsForest H r⟩, bfsForest_le H r, fun u => ?_⟩
  have h1 := bfsForest_edist_eq (H := H) (r := r) (v := u) (hconn r u)
  rw [← (htree_conn r u).coe_dist_eq_edist, ← (hconn r u).coe_dist_eq_edist] at h1
  exact_mod_cast h1

lemma isSpanningTree_bfsForest {G H : SimpleGraph V} (hHG : H ≤ G) (hconn : H.Connected) (r : V) :
    G.IsSpanningTree (bfsForest H r) :=
  ⟨(bfsForest_le H r).trans hHG, (isBFSTree_bfsForest hconn r).isTree⟩

lemma ediam_bfsForest_le {H : SimpleGraph V} (hconn : H.Connected) (r : V) :
    (bfsForest H r).ediam ≤ 2 * H.eccent r := by
  calc
    (bfsForest H r).ediam ≤ 2 * (bfsForest H r).eccent r :=
      SimpleGraph.ediam_le_two_mul_eccent r
    _ = 2 * H.eccent r := by
      congr 1
      simp only [SimpleGraph.eccent_def]
      congr 1
      ext v
      exact bfsForest_edist_eq (hconn r v)

end BFSTree

section Bernoulli

/-- A Bernoulli distribution on `Bool` returning `true` with probability `p` and `false` with
probability `1 - p`. -/
noncomputable def bernoulliPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])

@[simp]
lemma bernoulliPMF_true (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp true = (p : ℝ≥0∞) := by
  simp [bernoulliPMF]

@[simp]
lemma bernoulliPMF_false (p : ℝ≥0) (hp : p ≤ 1) :
    bernoulliPMF p hp false = ((1 - p : ℝ≥0) : ℝ≥0∞) := by
  simp [bernoulliPMF]

lemma bernoulliPMF_true_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliPMF p hp true).toReal = (p : ℝ) := by
  simp

lemma bernoulliPMF_false_toReal (p : ℝ≥0) (hp : p ≤ 1) :
    (bernoulliPMF p hp false).toReal = 1 - (p : ℝ) := by
  simp only [bernoulliPMF_false, ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]

end Bernoulli

section Algorithm1

/-- State maintained between rounds of Algorithm 1: the partial subgraph `T_i` and active set
`S_i`. -/
@[ext]
structure RoundState (V : Type*) where
  /-- Current partial subgraph `T_i`. -/
  subgraph : SimpleGraph V
  /-- Current active vertex set `S_i`. -/
  active : Finset V

instance instFiniteRoundState {V : Type*} [Finite V] : Finite (RoundState V) :=
  Finite.of_injective (fun st : RoundState V => (st.subgraph, st.active)) fun s₁ s₂ h => by
    cases s₁
    cases s₂
    cases h
    rfl

/-- Sampling distribution for one round of Algorithm 1: the root `r` is always retained, and every
other vertex in `S` is retained independently with probability `p`. -/
noncomputable def sampleActivePMF {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (p : ℝ≥0) (hp : p ≤ 1) (S : Finset V) : PMF (Finset V) :=
  (Cslib.Probability.PMF.pi (fun _ : V => bernoulliPMF p hp)).map fun coins =>
    insert r (S.filter fun v => coins v = true)

/-- Pushforward characterization of `sampleActivePMF` in terms of independent Bernoulli coins. -/
lemma sampleActivePMF_eq_map {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (p : ℝ≥0) (hp : p ≤ 1) (S : Finset V) :
    sampleActivePMF r p hp S =
      (Cslib.Probability.PMF.pi (fun _ : V => bernoulliPMF p hp)).map fun coins =>
        insert r (S.filter fun v => coins v = true) := by rfl

lemma mem_support_sampleActivePMF_root {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (p : ℝ≥0) (hp : p ≤ 1) (S S' : Finset V)
    (hS' : S' ∈ (sampleActivePMF r p hp S).support) : r ∈ S' := by
  rw [sampleActivePMF, PMF.mem_support_map_iff] at hS'
  obtain ⟨coins, _, rfl⟩ := hS'
  exact Finset.mem_insert_self r _

lemma mem_support_sampleActivePMF_subset {V : Type*} [Fintype V] [DecidableEq V]
    {r : V} {p : ℝ≥0} {hp : p ≤ 1} {S S' : Finset V}
    (hr : r ∈ S) (hS' : S' ∈ (sampleActivePMF r p hp S).support) : S' ⊆ S := by
  rw [sampleActivePMF, PMF.mem_support_map_iff] at hS'
  obtain ⟨coins, _, rfl⟩ := hS'
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv'
  · exact hr
  · exact (Finset.mem_filter.mp hv').1

/-- Deterministic merging step parameterized by a path-subgraph chooser `pathGraph` and a nearest
sampled vertex chooser `nearest`. -/
def mergeStepWith {V : Type*} [DecidableEq V] (pathGraph : V → V → SimpleGraph V)
    (nearest : Finset V → V → V) (T : SimpleGraph V) (Sprev Scurr : Finset V) : SimpleGraph V :=
  T ⊔ (Sprev \ Scurr).sup (fun u => pathGraph u (nearest Scurr u))

lemma le_mergeStepWith {V : Type*} [DecidableEq V] (pathGraph : V → V → SimpleGraph V)
    (nearest : Finset V → V → V) (T : SimpleGraph V) (Sprev Scurr : Finset V) :
    T ≤ mergeStepWith pathGraph nearest T Sprev Scurr :=
  le_sup_left

lemma pathGraph_le_mergeStepWith {V : Type*} [DecidableEq V] (pathGraph : V → V → SimpleGraph V)
    (nearest : Finset V → V → V) (T : SimpleGraph V) (Sprev Scurr : Finset V) {u : V}
    (hu : u ∈ Sprev \ Scurr) :
    pathGraph u (nearest Scurr u) ≤ mergeStepWith pathGraph nearest T Sprev Scurr :=
  (Finset.le_sup (f := fun x => pathGraph x (nearest Scurr x)) hu).trans le_sup_right

lemma mergeStepWith_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {pathGraph : V → V → SimpleGraph V} {nearest : Finset V → V → V} {T : SimpleGraph V}
    {Sprev Scurr : Finset V} (hT : T ≤ G) (hP : ∀ u v, pathGraph u v ≤ G) :
    mergeStepWith pathGraph nearest T Sprev Scurr ≤ G :=
  sup_le hT (Finset.sup_le fun u _ => hP u _)

lemma mergeStepWith_adj_iff {V : Type*} [DecidableEq V] (pathGraph : V → V → SimpleGraph V)
    (nearest : Finset V → V → V) (T : SimpleGraph V) (Sprev Scurr : Finset V) (u v : V) :
    (mergeStepWith pathGraph nearest T Sprev Scurr).Adj u v ↔
      T.Adj u v ∨ ∃ x ∈ Sprev \ Scurr, (pathGraph x (nearest Scurr x)).Adj u v := by
  have hsup : ∀ (s : Finset V) (f : V → SimpleGraph V),
      (s.sup f).Adj u v ↔ ∃ x ∈ s, (f x).Adj u v := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sup_insert, SimpleGraph.sup_adj, Finset.mem_insert, exists_eq_or_imp, ih]
  simp only [mergeStepWith, SimpleGraph.sup_adj, hsup]

lemma edgeWeightSum_mergeStepWith_sub_le {V : Type*} [Finite V] [DecidableEq V]
    (pathGraph : V → V → SimpleGraph V) (nearest : Finset V → V → V)
    (T : SimpleGraph V) (Sprev Scurr : Finset V) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (mergeStepWith pathGraph nearest T Sprev Scurr).edgeWeightSum w - T.edgeWeightSum w ≤
      ∑ u ∈ Sprev \ Scurr, (pathGraph u (nearest Scurr u)).edgeWeightSum w := by
  have h1 : (mergeStepWith pathGraph nearest T Sprev Scurr).edgeWeightSum w ≤
      T.edgeWeightSum w +
        ((Sprev \ Scurr).sup (fun u => pathGraph u (nearest Scurr u))).edgeWeightSum w :=
    edgeWeightSum_sup_le _ _ hw
  have h2 : ∀ s : Finset V,
      (s.sup (fun u => pathGraph u (nearest Scurr u))).edgeWeightSum w ≤
        ∑ u ∈ s, (pathGraph u (nearest Scurr u)).edgeWeightSum w := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty, Finset.sum_empty, edgeWeightSum_bot]
    | @insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      exact (edgeWeightSum_sup_le _ _ hw).trans (by linarith)
  linarith [h2 (Sprev \ Scurr)]

/-- Canonical nearest sampled vertex `argmin_{v ∈ S} d^{(h)}(u, v)`. -/
noncomputable def nearestSampled {V : Type*} (G : SimpleGraph V) (w : Sym2 V → ℝ) (h : ℕ)
    (S : Finset V) (u : V) : V := by
  classical
  exact if hS : S.Nonempty then
    (Finset.exists_min_image S (fun v => hopDist G w h u v) hS).choose
  else u

lemma nearestSampled_mem {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {h : ℕ} {S : Finset V}
    (hS : S.Nonempty) (u : V) :
    nearestSampled G w h S u ∈ S := by
  classical
  unfold nearestSampled
  rw [dite_eq_left hS]
  exact (Finset.exists_min_image S (fun v => hopDist G w h u v) hS).choose_spec.1

lemma hopDist_nearestSampled_le {V : Type*} {G : SimpleGraph V} {w : Sym2 V → ℝ} {h : ℕ}
    {S : Finset V} (hS : S.Nonempty) (u : V) {v : V} (hv : v ∈ S) :
    hopDist G w h u (nearestSampled G w h S u) ≤ hopDist G w h u v := by
  classical
  unfold nearestSampled
  rw [dite_eq_left hS]
  exact (Finset.exists_min_image S (fun v => hopDist G w h u v) hS).choose_spec.2 v hv

/-- Canonical merging step of Algorithm 1: adds `P_h(u, v*)` for each unsampled vertex `u`. -/
noncomputable def mergeStep {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (h : ℕ) (T : SimpleGraph V) (Sprev Scurr : Finset V) : SimpleGraph V :=
  mergeStepWith (minHopWalkGraph G w h) (nearestSampled G w h) T Sprev Scurr

/-- Characterization of `mergeStep` as `mergeStepWith` on canonical `minHopWalkGraph` and
`nearestSampled`. -/
lemma mergeStep_eq {V : Type*} [Finite V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (h : ℕ) (T : SimpleGraph V) (Sprev Scurr : Finset V) :
    mergeStep G w h T Sprev Scurr =
      mergeStepWith (minHopWalkGraph G w h) (nearestSampled G w h) T Sprev Scurr := by rfl

/-- One parameterized round of Algorithm 1: samples `S_i ⊆ S_{i-1}` and updates `T_i`. -/
noncomputable def algStarsRoundWithPMF {V : Type*} [Fintype V] [DecidableEq V]
    (pathGraph : V → V → SimpleGraph V) (nearest : Finset V → V → V) (r : V)
    (p : ℝ≥0) (hp : p ≤ 1) (st : RoundState V) : PMF (RoundState V) :=
  (sampleActivePMF r p hp st.active).map fun Scurr =>
    ⟨mergeStepWith pathGraph nearest st.subgraph st.active Scurr, Scurr⟩

/-- Pushforward characterization of one round of Algorithm 1. -/
lemma algStarsRoundWithPMF_eq_map {V : Type*} [Fintype V] [DecidableEq V]
    (pathGraph : V → V → SimpleGraph V) (nearest : Finset V → V → V) (r : V)
    (p : ℝ≥0) (hp : p ≤ 1) (st : RoundState V) :
    algStarsRoundWithPMF pathGraph nearest r p hp st =
      (sampleActivePMF r p hp st.active).map fun Scurr =>
        ⟨mergeStepWith pathGraph nearest st.subgraph st.active Scurr, Scurr⟩ := by rfl

/-- `R` rounds of Algorithm 1 parameterized by path and nearest-vertex choosers. -/
noncomputable def algStarsRoundsWithPMF {V : Type*} [Fintype V] [DecidableEq V]
    (pathGraph : V → V → SimpleGraph V) (nearest : Finset V → V → V) (r : V)
    (p : ℝ≥0) (hp : p ≤ 1) : ℕ → PMF (RoundState V)
  | 0 => PMF.pure ⟨⊥, Finset.univ⟩
  | R + 1 => (algStarsRoundsWithPMF pathGraph nearest r p hp R).bind
      (algStarsRoundWithPMF pathGraph nearest r p hp)

@[simp]
lemma algStarsRoundsWithPMF_zero {V : Type*} [Fintype V] [DecidableEq V]
    (pathGraph : V → V → SimpleGraph V) (nearest : Finset V → V → V) (r : V)
    (p : ℝ≥0) (hp : p ≤ 1) :
    algStarsRoundsWithPMF pathGraph nearest r p hp 0 = PMF.pure ⟨⊥, Finset.univ⟩ := by rfl

@[simp]
lemma algStarsRoundsWithPMF_succ {V : Type*} [Fintype V] [DecidableEq V]
    (pathGraph : V → V → SimpleGraph V) (nearest : Finset V → V → V) (r : V)
    (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) :
    algStarsRoundsWithPMF pathGraph nearest r p hp (R + 1) =
      (algStarsRoundsWithPMF pathGraph nearest r p hp R).bind
        (algStarsRoundWithPMF pathGraph nearest r p hp) := by rfl

/-- Final output distribution of Algorithm 1 parameterized by choosers and shortest-path tree
construction `spt`. -/
noncomputable def algStarsWithPMF {V : Type*} [Fintype V] [DecidableEq V]
    (pathGraph : V → V → SimpleGraph V) (nearest : Finset V → V → V)
    (spt : SimpleGraph V → SimpleGraph V) (r : V) (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) :
    PMF (SimpleGraph V) :=
  (algStarsRoundsWithPMF pathGraph nearest r p hp R).map fun st => spt st.subgraph

/-- Pushforward characterization of `algStarsWithPMF`. -/
lemma algStarsWithPMF_eq_map {V : Type*} [Fintype V] [DecidableEq V]
    (pathGraph : V → V → SimpleGraph V) (nearest : Finset V → V → V)
    (spt : SimpleGraph V → SimpleGraph V) (r : V) (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) :
    algStarsWithPMF pathGraph nearest spt r p hp R =
      (algStarsRoundsWithPMF pathGraph nearest r p hp R).map fun st => spt st.subgraph := by rfl

/-- `R` rounds of Algorithm 1 returning the distribution over `(T_R, S_R)`. -/
noncomputable def algStarsRoundsPMF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (h : ℕ)
    (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) : PMF (RoundState V) :=
  algStarsRoundsWithPMF (minHopWalkGraph G w h) (nearestSampled G w h) r p hp R

/-- Characterization of `algStarsRoundsPMF` via `algStarsRoundsWithPMF`. -/
lemma algStarsRoundsPMF_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (h : ℕ)
    (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) :
    algStarsRoundsPMF G w r h p hp R =
      algStarsRoundsWithPMF (minHopWalkGraph G w h) (nearestSampled G w h) r p hp R := by rfl

/-- Output distribution of Algorithm 1: runs `R` rounds and returns a
shortest-paths tree of `T_R` rooted at `r`. -/
noncomputable def algStarsPMF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (h : ℕ)
    (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) : PMF (SimpleGraph V) :=
  algStarsWithPMF (minHopWalkGraph G w h) (nearestSampled G w h) (fun H => bfsForest H r)
    r p hp R

/-- Characterization of `algStarsPMF` via `algStarsWithPMF`. -/
lemma algStarsPMF_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (h : ℕ)
    (p : ℝ≥0) (hp : p ≤ 1) (R : ℕ) :
    algStarsPMF G w r h p hp R =
      algStarsWithPMF (minHopWalkGraph G w h) (nearestSampled G w h) (fun H => bfsForest H r)
        r p hp R := by rfl

/-- Number of rounds `⌈3 / ε⌉` prescribed in Algorithm 1. -/
noncomputable def algStarsRoundCount (ε : ℝ) : ℕ :=
  Nat.ceil (3 / ε)

lemma algStarsRoundCount_ge (ε : ℝ) : 3 / ε ≤ (algStarsRoundCount ε : ℝ) :=
  Nat.le_ceil (3 / ε)

lemma algStarsRoundCount_lt {ε : ℝ} (hε : 0 < ε) :
    (algStarsRoundCount ε : ℝ) < 3 / ε + 1 :=
  Nat.ceil_lt_add_one (by positivity)

/-- Sampling probability `n ^ (-ε)` prescribed in Algorithm 1. -/
noncomputable def algStarsProb (V : Type*) [Fintype V] (ε : ℝ) : ℝ≥0 :=
  ⟨(Fintype.card V : ℝ) ^ (-ε), Real.rpow_nonneg (Nat.cast_nonneg _) _⟩

@[simp]
lemma algStarsProb_coe (V : Type*) [Fintype V] (ε : ℝ) :
    (algStarsProb V ε : ℝ) = (Fintype.card V : ℝ) ^ (-ε) := by rfl

lemma algStarsProb_le_one {V : Type*} [Fintype V] (r : V) {ε : ℝ} (hε : 0 ≤ ε) :
    algStarsProb V ε ≤ 1 := by
  change (Fintype.card V : ℝ) ^ (-ε) ≤ 1
  have : Nonempty V := ⟨r⟩
  have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hε)

lemma algStarsProb_pos {V : Type*} [Fintype V] (r : V) (ε : ℝ) :
    (0 : ℝ) < (algStarsProb V ε : ℝ) := by
  change (0 : ℝ) < (Fintype.card V : ℝ) ^ (-ε)
  have : Nonempty V := ⟨r⟩
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  exact Real.rpow_pos_of_pos hpos (-ε)

/-- Pick the minimum-weight feasible output among a tuple of `k` independent runs of Algorithm 1.
A run is considered feasible when `st.active = {r}` (which implies `bfsForest st.subgraph r` is a
spanning tree of diameter at most `2 * R * h`). -/
noncomputable def bestFeasibleTree {V : Type*} [DecidableEq V] (w : Sym2 V → ℝ) (r : V) (k : ℕ)
    (runs : Fin k → RoundState V) : SimpleGraph V := by
  classical
  let valid : Finset (Fin k) := Finset.univ.filter fun j => (runs j).active = {r}
  exact if hv : valid.Nonempty then
    bfsForest (runs (Finset.exists_min_image valid
      (fun j => (bfsForest (runs j).subgraph r).edgeWeightSum w) hv).choose).subgraph r
  else
    ⊥

/-- If some run `j` in `runs` has `(runs j).active = {r}`, then `bestFeasibleTree` selects some
feasible run `j₀` whose tree weight is at most that of `j`. -/
lemma exists_bestFeasibleTree_eq {V : Type*} [DecidableEq V] (w : Sym2 V → ℝ) (r : V) (k : ℕ)
    (runs : Fin k → RoundState V) {j : Fin k} (hj : (runs j).active = {r}) :
    ∃ j₀ : Fin k, (runs j₀).active = {r} ∧
      bestFeasibleTree w r k runs = bfsForest (runs j₀).subgraph r ∧
      (bfsForest (runs j₀).subgraph r).edgeWeightSum w ≤
        (bfsForest (runs j).subgraph r).edgeWeightSum w := by
  classical
  let valid : Finset (Fin k) := Finset.univ.filter fun i => (runs i).active = {r}
  have hjv : j ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hv : valid.Nonempty := ⟨j, hjv⟩
  let j₀ : Fin k :=
    (Finset.exists_min_image valid
      (fun i => (bfsForest (runs i).subgraph r).edgeWeightSum w) hv).choose
  have hj₀_spec :=
    (Finset.exists_min_image valid
      (fun i => (bfsForest (runs i).subgraph r).edgeWeightSum w) hv).choose_spec
  refine ⟨j₀, (Finset.mem_filter.mp hj₀_spec.1).2, ?_, hj₀_spec.2 j hjv⟩
  unfold bestFeasibleTree
  exact dite_eq_left hv

/-- Amplified Algorithm 1: executes `k` independent runs of `R` rounds and returns the
minimum-weight feasible spanning tree found (for Theorem 1.1). -/
noncomputable def algStarsAmplifiedPMF {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (h : ℕ)
    (p : ℝ≥0) (hp : p ≤ 1) (R k : ℕ) : PMF (SimpleGraph V) :=
  (Cslib.Probability.PMF.pi (fun _ : Fin k => algStarsRoundsPMF G w r h p hp R)).map
    (bestFeasibleTree w r k)

/-- Pushforward characterization of `algStarsAmplifiedPMF`. -/
lemma algStarsAmplifiedPMF_eq_map {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (h : ℕ)
    (p : ℝ≥0) (hp : p ≤ 1) (R k : ℕ) :
    algStarsAmplifiedPMF G w r h p hp R k =
      (Cslib.Probability.PMF.pi (fun _ : Fin k => algStarsRoundsPMF G w r h p hp R)).map
        (bestFeasibleTree w r k) := by rfl

end Algorithm1

end Papers.arxiv_2410_08170
