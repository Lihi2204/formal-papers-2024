module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Girão, Eoin Hurley, "Embedding
   induced trees in sparse expanding graphs", arXiv:2406.04260,
   https://arxiv.org/abs/2406.04260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04260.CriticalDensity
public import Papers.arxiv_2406_04260.Defs
public import Papers.arxiv_2406_04260.Orientation
public import Papers.arxiv_2406_04260.RandomEscapeWay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SimpleGraph.Degeneracy

/-!
# Pre-Emptive Greedy Algorithm for Embedding Induced Trees

This module formalizes the main embedding theorems of Girão and Hurley (`arXiv:2406.04260`) via
the Pre-Emptive Greedy Algorithm, proved entirely under standard Lean axioms:

1. `exists_induced_tree_of_minDegree_maxDegree_avgDegree`: a parameterized form of the pre-emptive
   greedy embedding theorem. Given a finite nonempty graph $G$ of maximum degree at most
   $\Delta_G$ in which every subgraph on at most $k$ vertices has average degree at most $12/5$,
   and a spanning subgraph $J \le G$ of minimum degree at least $d_{\min}$, every tree $T$ on $n$
   vertices of maximum degree at most $\Delta$ embeds into $G$ as an induced subgraph using only
   edges of $J$, whenever a reservation parameter $d_{\mathrm{pick}}$ satisfies
   $100 \Delta \le d_{\mathrm{pick}}$, $d_{\mathrm{pick}} + 103 \le d_{\min}$,
   $5 \cdot 10^7 \log(\max(\Delta_G, 1)) + 100 \le d_{\mathrm{pick}}$, and
   $2 (d_{\mathrm{pick}} + 2) n \le k$.
2. `thm_main_simplev2`: the spanning-subgraph induced tree embedding theorem for
   $d_{\min} = 10^7 \Delta$, $\Delta_G \le \exp(\Delta / 10^9)$, and
   $k = (10^7 \Delta + 1) n$.
3. `thm_main_simp`: the single-graph specialization ($J = G$) of `thm_main_simplev2`.
4. `exists_nontrivial_main_simplev2_witness`: a non-vacuity witness showing the hypotheses of
   `thm_main_simplev2` and `thm_main_simp` are inhabited on a graph with edges.
-/

public section

namespace Papers.arxiv_2406_04260

open SimpleGraph Digraph Finset

/-! ### 1. Auxiliary Sparse-Graph and Available-Neighbour Bounds -/

section SparseHelpers

variable {V : Type*}

private lemma hasBoundedSubgraphAvgDeg_induce {G : SimpleGraph V} {k : ℕ} {M : ℝ}
    (havg : HasBoundedSubgraphAvgDeg G k M) (s : Set V) :
    HasBoundedSubgraphAvgDeg (G.induce s) k M := by
  classical
  rw [hasBoundedSubgraphAvgDeg_def] at havg ⊢
  intro S hSk _
  let emb : G.induce s ↪g G := SimpleGraph.Embedding.induce s
  have hmap := SimpleGraph.inducedAverageDegree_map_embedding emb S
  rw [← hmap]
  exact havg (S.map emb.toEmbedding) (by simpa using hSk)

private lemma maxAverageDegree_induce_le_of_hasBoundedSubgraphAvgDeg {G : SimpleGraph V}
    {k : ℕ} {M : ℝ} (hM : 0 ≤ M) (havg : HasBoundedSubgraphAvgDeg G k M)
    (A : Finset V) (hAk : A.card ≤ k) :
    (G.induce (A : Set V)).maxAverageDegree ≤ M := by
  classical
  rw [SimpleGraph.maxAverageDegree_le_iff hM]
  intro S _
  have hSk : S.card ≤ k := by
    have hle : S.card ≤ Fintype.card (A : Set V) := Finset.card_le_univ S
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at hle
    exact hle.trans hAk
  have hind := hasBoundedSubgraphAvgDeg_induce havg (A : Set V)
  rw [hasBoundedSubgraphAvgDeg_def] at hind
  exact hind S hSk

private lemma card_commonNeighbors_le_three [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (havg : HasBoundedSubgraphAvgDeg G k (12 / 5)) (hk : 6 ≤ k)
    {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 3 := by
  classical
  rw [hasBoundedSubgraphAvgDeg_def] at havg
  by_contra hgt
  have hge4 : 4 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hge4
  have huU : u ∉ U := fun hu ↦
    G.loopless.irrefl u
      ((SimpleGraph.mem_neighborFinset G u u).mp (Finset.mem_inter.mp (hUsub hu)).1)
  have hvU : v ∉ U := fun hv ↦
    G.loopless.irrefl v
      ((SimpleGraph.mem_neighborFinset G v v).mp (Finset.mem_inter.mp (hUsub hv)).2)
  have hu_ins : u ∉ insert v U := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨huv, huU⟩
  let S : Finset V := insert u (insert v U)
  have hScard : S.card = 6 := by
    rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hvU, hUcard]
  have hSavg : G.inducedAverageDegree S ≤ 12 / 5 := havg S (by omega)
  rw [SimpleGraph.inducedAverageDegree_def] at hSavg
  have hu_deg : 4 ≤ (S.filter (G.Adj u)).card := by
    rw [← hUcard]
    refine Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
    · exact (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_inter.mp (hUsub hw)).1
  have hv_deg : 4 ≤ (S.filter (G.Adj v)).card := by
    rw [← hUcard]
    refine Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)
    · exact (SimpleGraph.mem_neighborFinset G v w).mp (Finset.mem_inter.mp (hUsub hw)).2
  have hw_deg : ∀ w ∈ U, 2 ≤ (S.filter (G.Adj w)).card := by
    intro w hw
    have hsub : ({u, v} : Finset V) ⊆ S.filter (G.Adj w) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self x _,
          ((SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_inter.mp (hUsub hw)).1).symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self x _),
          ((SimpleGraph.mem_neighborFinset G x w).mp (Finset.mem_inter.mp (hUsub hw)).2).symm⟩
    have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    exact hpair ▸ Finset.card_le_card hsub
  have hsum_ge : 16 ≤ ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    rw [Finset.sum_insert hu_ins, Finset.sum_insert hvU]
    have hUsum : 8 ≤ ∑ w ∈ U, (S.filter (G.Adj w)).card := by
      calc 8 = ∑ _w ∈ U, 2 := by simp [hUcard]
        _ ≤ ∑ w ∈ U, (S.filter (G.Adj w)).card := Finset.sum_le_sum hw_deg
    omega
  have hsum_ge_real : (16 : ℝ) ≤ ∑ x ∈ S, ((S.filter (G.Adj x)).card : ℝ) := by
    exact_mod_cast hsum_ge
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by simp [hScard]
  have hsum_le : (∑ x ∈ S, ((S.filter (G.Adj x)).card : ℝ)) ≤ (12 / 5 : ℝ) * (S.card : ℝ) :=
    (div_le_iff₀ hSpos).mp hSavg
  have hScard_real : (S.card : ℝ) = 6 := by exact_mod_cast hScard
  linarith

private lemma exists_indep_subset_neighborFinset [Fintype V] {G J : SimpleGraph V}
    [DecidableRel J.Adj] {k Δ : ℕ} {r : V}
    (havg : HasBoundedSubgraphAvgDeg G k (12 / 5))
    (hdeg : 4 * Δ ≤ J.degree r) (hk : 4 * Δ ≤ k) :
    ∃ R₀ : Finset V, R₀ ⊆ J.neighborFinset r ∧ Δ ≤ R₀.card ∧
      ∀ x ∈ R₀, ∀ y ∈ R₀, ¬ G.Adj x y := by
  classical
  have hcard_nb : 4 * Δ ≤ (J.neighborFinset r).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq hcard_nb
  have hmad : (G.induce (S₀ : Set V)).maxAverageDegree ≤ 3 :=
    (maxAverageDegree_induce_le_of_hasBoundedSubgraphAvgDeg (by norm_num) havg S₀
      (by omega)).trans (by norm_num)
  have hdeg3 : (G.induce (S₀ : Set V)).IsDegenerate 3 :=
    SimpleGraph.isDegenerate_of_maxAverageDegree_le hmad
  have hcol : (G.induce (S₀ : Set V)).Colorable 4 := hdeg3.colorable_of_finite
  obtain ⟨c⟩ := hcol
  have hsum : ∑ a : Fin 4, (Finset.univ.filter fun x : (S₀ : Set V) ↦ c x = a).card = 4 * Δ := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ (c x))]
    simp only [Finset.card_univ, Finset.coe_sort_coe, Fintype.card_coe, hS₀card]
  have hex : ∃ a : Fin 4, Δ ≤ (Finset.univ.filter fun x : (S₀ : Set V) ↦ c x = a).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ a : Fin 4, (Finset.univ.filter fun x : (S₀ : Set V) ↦ c x = a).card <
        ∑ _a : Fin 4, Δ :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun a _ ↦ hall a)
    rw [hsum] at hlt
    simp at hlt
  obtain ⟨a, ha⟩ := hex
  let R₀' : Finset (S₀ : Set V) := Finset.univ.filter fun x : (S₀ : Set V) ↦ c x = a
  let R₀ : Finset V := R₀'.image Subtype.val
  refine ⟨R₀, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨x', _, rfl⟩
    exact hS₀sub x'.2
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact ha
  · intro x hx y hy hGxy
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    have hcx : c x' = a := (Finset.mem_filter.mp hx').2
    have hcy : c y' = a := (Finset.mem_filter.mp hy').2
    have hne : c x' ≠ c y' := c.valid hGxy
    exact hne (hcx.trans hcy.symm)

private lemma ncard_criticalSet_lt_two_mul [Finite V] {G : SimpleGraph V}
    {k : ℕ} {X : Finset V}
    (havg : HasBoundedSubgraphAvgDeg G k (12 / 5))
    (hconn : (G.induce (X : Set V)).Connected)
    (hk : 202 * X.card ≤ k) :
    (criticalSet G 100 (X : Set V)).ncard < 2 * X.card := by
  classical
  rw [hasBoundedSubgraphAvgDeg_def] at havg
  by_contra hge
  have hbig : 2 * X.card ≤ (criticalSet G 100 (X : Set V)).ncard := by omega
  obtain ⟨S, _, hScard, hSavg⟩ :=
    exists_dense_subgraph_of_ncard_criticalSet_ge_two_mul (d := 100) (by omega) hconn hbig
  have hle : G.inducedAverageDegree S ≤ 12 / 5 := havg S (hScard.trans (by omega))
  norm_num at hSavg
  linarith

private lemma criticalSet_singleton_eq [Finite V] {G : SimpleGraph V}
    {k : ℕ} (havg : HasBoundedSubgraphAvgDeg G k (12 / 5)) (hk : 202 ≤ k) (r : V) :
    criticalSet G 100 ({r} : Set V) = {r} := by
  have hconn : (G.induce (({r} : Finset V) : Set V)).Connected := by
    have : Nonempty (({r} : Finset V) : Set V) := ⟨⟨r, by simp⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha : a.1 = r := Finset.mem_singleton.mp a.2
    have hb : b.1 = r := Finset.mem_singleton.mp b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    rw [hab]
  have hlt := ncard_criticalSet_lt_two_mul havg hconn (by simpa using hk)
  simp only [Finset.coe_singleton, Finset.card_singleton, mul_one] at hlt
  have hsub : ({r} : Set V) ⊆ criticalSet G 100 ({r} : Set V) := subset_criticalSet G 100 {r}
  have hcard_le : (criticalSet G 100 ({r} : Set V)).ncard ≤ ({r} : Set V).ncard := by
    rw [Set.ncard_singleton]
    omega
  exact (Set.eq_of_subset_of_ncard_le hsub hcard_le (Set.toFinite _)).symm

private lemma prop_critical_bounds_availNeighborsIn [Fintype V] {G J : SimpleGraph V}
    [DecidableRel J.Adj] {d : ℕ} {X : Set V} {B : Digraph V}
    (hJG : J ≤ G) (hB : IsEscapeWay G B) (hvOut : vOut B ⊆ criticalSet G d X)
    {v : V} (hv : v ∉ criticalSet G d X) :
    J.degree v < (availNeighborsIn G J (closureK G B) v).ncard + d := by
  classical
  let avail := (J.neighborFinset v).filter (· ∈ availNeighbors G (closureK G B) v)
  let blocked := (G.neighborFinset v).filter (WithinDistTwoWithout G v (criticalSet G d X))
  have hBG : B ≤ G.toDigraph := (isEscapeWay_iff.mp hB).1
  have hsub : J.neighborFinset v ⊆ avail ∪ blocked := by
    intro u hu
    rw [Finset.mem_union]
    by_cases ha : u ∈ availNeighbors G (closureK G B) v
    · exact Or.inl (Finset.mem_filter.mpr ⟨hu, ha⟩)
    · have hGvu : G.Adj v u := hJG ((SimpleGraph.mem_neighborFinset J v u).mp hu)
      refine Or.inr (Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hGvu, ?_⟩)
      exact withinDistTwoWithout_of_not_mem_availNeighbors_closureK hBG hvOut hv hGvu ha
  have hdeg : J.degree v ≤ avail.card + blocked.card := by
    calc J.degree v = (J.neighborFinset v).card := rfl
      _ ≤ (avail ∪ blocked).card := Finset.card_le_card hsub
      _ ≤ avail.card + blocked.card := Finset.card_union_le avail blocked
  have hlt : blocked.card < d := not_mem_criticalSet_card_blocked_lt hv
  have havail_eq : (availNeighborsIn G J (closureK G B) v).ncard = avail.card := by
    rw [← Set.ncard_coe_finset avail]
    congr 1
    ext u
    simp [avail, mem_availNeighborsIn_iff, SimpleGraph.mem_neighborFinset, and_comm]
  omega

private lemma degree_induce_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [Fintype s] [DecidableRel (G.induce s).Adj] (v : s) :
    (G.induce s).degree v ≤ G.degree v.1 := by
  classical
  have hsub : ((G.induce s).neighborFinset v).image Subtype.val ⊆ G.neighborFinset v.1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hu' ⊢
    exact hu'
  calc (G.induce s).degree v = ((G.induce s).neighborFinset v).card := rfl
    _ = (((G.induce s).neighborFinset v).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (G.neighborFinset v.1).card := Finset.card_le_card hsub
    _ = G.degree v.1 := rfl

end SparseHelpers

/-! ### 2. Rooted Tree Orientation Helpers -/

section TreeOrientationHelpers

variable {W V : Type*}

private lemma exists_parent_of_not_nil {T : SimpleGraph W} {DT : Digraph W} {u v : W} :
    ∀ (p : T.Walk u v), ¬ p.Nil → WalkForward DT p → ∃ x : W, DT.Adj x v
  | .nil, hnil, _ => (hnil .nil).elim
  | .cons h .nil, _, hwf => ⟨_, ((walkForward_cons DT h .nil).mp hwf).1⟩
  | .cons h (.cons h' q), _, hwf =>
    exists_parent_of_not_nil (.cons h' q) (by simp) (((walkForward_cons DT h _).mp hwf).2)

private lemma exists_parent_of_ne_root {T : SimpleGraph W} {DT : Digraph W} {rT : W}
    (hconn : T.Connected) (hDT : DT.IsOrientationOf T)
    (hDT_sub : ∀ w : W, (DT.inNeighborSet w).Subsingleton)
    (hDT_root : DT.inNeighborSet rT = ∅) {w : W} (hw : w ≠ rT) :
    ∃ p : W, DT.Adj p w := by
  classical
  obtain ⟨q⟩ := hconn rT w
  let p := q.toPath
  have hwf : WalkForward DT p.1 :=
    walkForward_of_isPath_of_inNeighborSet_eq_empty hDT hDT_sub hDT_root p.1 p.2
  have hnn : ¬ p.1.Nil := fun hnil ↦
    hw (Walk.eq_of_length_eq_zero (Walk.length_eq_zero_iff.mpr hnil)).symm
  exact exists_parent_of_not_nil p.1 hnn hwf

private lemma exists_frontier_arc_of_walkForward {T : SimpleGraph W} {DT : Digraph W}
    {S : Finset W} {u v : W} (p : T.Walk u v) (hu : u ∈ S) (hv : v ∉ S)
    (hwf : WalkForward DT p) :
    ∃ x y : W, x ∈ S ∧ y ∉ S ∧ DT.Adj x y := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b c hab q ih =>
    have hwf_cons := (walkForward_cons DT hab q).mp hwf
    by_cases hb : b ∈ S
    · exact ih hb hv hwf_cons.2
    · exact ⟨a, b, hu, hb, hwf_cons.1⟩

private lemma exists_frontier_arc [Fintype W] {T : SimpleGraph W} {DT : Digraph W} {rT : W}
    (hconn : T.Connected) (hDT : DT.IsOrientationOf T)
    (hDT_sub : ∀ w : W, (DT.inNeighborSet w).Subsingleton)
    (hDT_root : DT.inNeighborSet rT = ∅)
    {S : Finset W} (hrT : rT ∈ S) (hlt : S.card < Fintype.card W) :
    ∃ x y : W, x ∈ S ∧ y ∉ S ∧ DT.Adj x y := by
  classical
  have hne : S ≠ Finset.univ := fun h ↦ by rw [h, Finset.card_univ] at hlt; omega
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, w₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨q⟩ := hconn rT w₀
  let p := q.toPath
  have hwf : WalkForward DT p.1 :=
    walkForward_of_isPath_of_inNeighborSet_eq_empty hDT hDT_sub hDT_root p.1 p.2
  exact exists_frontier_arc_of_walkForward p.1 hrT hw₀ hwf

private lemma walk_reachable_image_of_walkForward [DecidableEq V] {T : SimpleGraph W}
    {DT : Digraph W} {G₀ : SimpleGraph V} {X : Finset W} {emb : W → V}
    (hclosed : ∀ u v, DT.Adj u v → v ∈ X → u ∈ X)
    (hmap : ∀ u v, DT.Adj u v → v ∈ X → G₀.Adj (emb u) (emb v))
    {u v : W} (p : T.Walk u v) (hwf : WalkForward DT p) (hv : v ∈ X) :
    ∃ hu : u ∈ X,
      (G₀.induce ((X.image emb) : Set V)).Reachable
        ⟨emb u, Finset.mem_image_of_mem emb hu⟩
        ⟨emb v, Finset.mem_image_of_mem emb hv⟩ := by
  induction p with
  | nil => exact ⟨hv, SimpleGraph.Reachable.refl _⟩
  | @cons a b c hab q ih =>
    have hwf_cons := (walkForward_cons DT hab q).mp hwf
    obtain ⟨hb, hreach⟩ := ih hwf_cons.2 hv
    have ha : a ∈ X := hclosed a b hwf_cons.1 hb
    have hadj : (G₀.induce ((X.image emb) : Set V)).Adj
        ⟨emb a, Finset.mem_image_of_mem emb ha⟩
        ⟨emb b, Finset.mem_image_of_mem emb hb⟩ := hmap a b hwf_cons.1 hb
    exact ⟨ha, hadj.reachable.trans hreach⟩

private lemma connected_image_of_parent_closed [DecidableEq V] {T : SimpleGraph W}
    {DT : Digraph W} {G₀ : SimpleGraph V} {rT : W} {X : Finset W} {emb : W → V}
    (hconn : T.Connected) (hDT : DT.IsOrientationOf T)
    (hDT_sub : ∀ w : W, (DT.inNeighborSet w).Subsingleton)
    (hDT_root : DT.inNeighborSet rT = ∅)
    (hrT : rT ∈ X)
    (hclosed : ∀ u v, DT.Adj u v → v ∈ X → u ∈ X)
    (hmap : ∀ u v, DT.Adj u v → v ∈ X → G₀.Adj (emb u) (emb v)) :
    (G₀.induce ((X.image emb) : Set V)).Connected := by
  classical
  have hne : Nonempty ((X.image emb) : Set V) :=
    ⟨⟨emb rT, Finset.mem_image_of_mem emb hrT⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  have hfrom_root : ∀ z : ((X.image emb) : Set V),
      (G₀.induce ((X.image emb) : Set V)).Reachable
        ⟨emb rT, Finset.mem_image_of_mem emb hrT⟩ z := by
    intro z
    rcases Finset.mem_image.mp z.2 with ⟨w, hwX, hwz⟩
    obtain ⟨q⟩ := hconn rT w
    let p := q.toPath
    have hwf : WalkForward DT p.1 :=
      walkForward_of_isPath_of_inNeighborSet_eq_empty hDT hDT_sub hDT_root p.1 p.2
    obtain ⟨_, hreach⟩ := walk_reachable_image_of_walkForward hclosed hmap p.1 hwf hwX
    have hz_eq : (⟨emb w, Finset.mem_image_of_mem emb hwX⟩ : ((X.image emb) : Set V)) = z :=
      Subtype.ext hwz
    exact hz_eq ▸ hreach
  exact (hfrom_root a).symm.trans (hfrom_root b)

end TreeOrientationHelpers

/-! ### 3. Escape-Way Extension Step -/

section EscapeWayExtension

variable {V₀ : Type*}

private lemma extend_escapeWay_step [Fintype V₀] {G₀ J₀ : SimpleGraph V₀}
    [DecidableRel G₀.Adj] [DecidableRel J₀.Adj] {r₀ : V₀}
    {Δ Δ_G d_min d_pick k n : ℕ}
    (hJ₀G₀ : J₀ ≤ G₀)
    (hΔ_G : ∀ v : V₀, G₀.degree v ≤ Δ_G)
    (hJ₀_min : ∀ v : V₀, v ≠ r₀ → d_min - 3 ≤ J₀.degree v)
    (havg : HasBoundedSubgraphAvgDeg G₀ k (12 / 5))
    (hpick_Δ : 100 * Δ ≤ d_pick)
    (hpick_min : d_pick + 103 ≤ d_min)
    (hpick_log : (5 * 10 ^ 7 : ℝ) * Real.log (max (Δ_G : ℝ) 1) + 100 ≤ (d_pick : ℝ))
    (hk : 2 * (d_pick + 2) * n ≤ k)
    {X₀ X₁ : Finset V₀} {B : Digraph V₀}
    (hX₀_sub : X₀ ⊆ X₁) (hr₀_X₀ : r₀ ∈ X₀) (hX₁_card : X₁.card ≤ n)
    (hX₁_conn : (G₀.induce (X₁ : Set V₀)).Connected)
    (hB_esc : IsEscapeWay G₀ B) (hB_J : B ≤ J₀.toDigraph)
    (hB_root_in : B.inNeighborSet r₀ = ∅)
    (hB_root_out : ∀ w : V₀, G₀.Adj r₀ w → B.Adj r₀ w)
    (hB_vOut : vOut B ⊆ criticalSet G₀ 100 (X₀ : Set V₀))
    (hB_deg : ∀ v : V₀, v ∈ criticalSet G₀ 100 (X₀ : Set V₀) → Δ ≤ B.outDegree v) :
    ∃ B' : Digraph V₀,
      B ≤ B' ∧
      IsEscapeWay G₀ B' ∧
      B' ≤ J₀.toDigraph ∧
      B'.inNeighborSet r₀ = ∅ ∧
      (∀ w : V₀, G₀.Adj r₀ w → B'.Adj r₀ w) ∧
      vOut B' ⊆ criticalSet G₀ 100 (X₁ : Set V₀) ∧
      (∀ v : V₀, v ∈ criticalSet G₀ 100 (X₁ : Set V₀) → Δ ≤ B'.outDegree v) := by
  classical
  set C₀ : Set V₀ := criticalSet G₀ 100 (X₀ : Set V₀)
  set C₁ : Set V₀ := criticalSet G₀ 100 (X₁ : Set V₀)
  have hC₀_sub : C₀ ⊆ C₁ := criticalSet_mono G₀ 100 (Finset.coe_subset.mpr hX₀_sub)
  set C_star : Finset V₀ := Finset.univ.filter fun v : V₀ ↦ v ∈ C₁ ∧ v ∉ C₀
  by_cases hne : C_star.Nonempty
  · have hd_pick_ge_100 : 100 ≤ d_pick := by
      have hlog_nonneg : 0 ≤ Real.log (max (Δ_G : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
      have h100_real : (100 : ℝ) ≤ (d_pick : ℝ) := by linarith
      exact_mod_cast h100_real
    have hk_202 : 202 * X₁.card ≤ k := by
      have h1 : 202 * X₁.card ≤ 2 * (d_pick + 2) * n := by
        calc 202 * X₁.card ≤ 202 * n := Nat.mul_le_mul_left 202 hX₁_card
          _ ≤ 2 * (d_pick + 2) * n := Nat.mul_le_mul_right n (by omega)
      exact h1.trans hk
    have hC₁_lt : C₁.ncard < 2 * X₁.card := ncard_criticalSet_lt_two_mul havg hX₁_conn hk_202
    have hCstar_card : C_star.card ≤ 2 * n := by
      have hsub : (C_star : Set V₀) ⊆ C₁ := fun v hv ↦ (Finset.mem_filter.mp hv).2.1
      have hle : C_star.card ≤ C₁.ncard := by
        rw [← Set.ncard_coe_finset C_star]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    have hr₀_C₀ : r₀ ∈ C₀ := subset_criticalSet G₀ 100 (X₀ : Set V₀) hr₀_X₀
    have hex_A : ∀ v ∈ C_star, ∃ A : Finset V₀,
        A.card = d_pick ∧ (A : Set V₀) ⊆ availNeighborsIn G₀ J₀ (closureK G₀ B) v := by
      intro v hv
      have hv_not_C₀ : v ∉ C₀ := (Finset.mem_filter.mp hv).2.2
      have hvr₀ : v ≠ r₀ := fun h ↦ hv_not_C₀ (h ▸ hr₀_C₀)
      have hJdeg : d_min - 3 ≤ J₀.degree v := hJ₀_min v hvr₀
      have havail_lt := prop_critical_bounds_availNeighborsIn hJ₀G₀ hB_esc hB_vOut hv_not_C₀
      let S_av : Finset V₀ :=
        Finset.univ.filter fun u : V₀ ↦ u ∈ availNeighborsIn G₀ J₀ (closureK G₀ B) v
      have hS_av_card : S_av.card = (availNeighborsIn G₀ J₀ (closureK G₀ B) v).ncard := by
        rw [← Set.ncard_coe_finset S_av]
        congr 1
        ext u
        simp [S_av]
      have hge : d_pick ≤ S_av.card := by omega
      obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hge
      refine ⟨A, hAcard, fun u hu ↦ (Finset.mem_filter.mp (hAsub hu)).2⟩
    let A : V₀ → Finset V₀ := fun v ↦
      if hv : v ∈ C_star then (hex_A v hv).choose else ∅
    have hA_card : ∀ v ∈ C_star, (A v).card = d_pick := by
      intro v hv
      simp only [A, hv, ↓reduceDIte]
      exact (hex_A v hv).choose_spec.1
    have hA_sub : ∀ v ∈ C_star, (A v : Set V₀) ⊆ availNeighborsIn G₀ J₀ (closureK G₀ B) v := by
      intro v hv
      simp only [A, hv, ↓reduceDIte]
      exact (hex_A v hv).choose_spec.2
    let Core : Finset V₀ := C_star ∪ C_star.biUnion A
    let BlockedC : Finset V₀ :=
      C_star.filter fun u ↦ ∃ w : V₀, w ∉ C_star ∧ (closureK G₀ B).Adj w u
    let wit : V₀ → V₀ := fun u ↦
      if hu : ∃ w : V₀, w ∉ C_star ∧ (closureK G₀ B).Adj w u then hu.choose else r₀
    have hwit_spec : ∀ u ∈ C_star, (∃ w : V₀, w ∉ C_star ∧ (closureK G₀ B).Adj w u) →
        wit u ∉ C_star ∧ (closureK G₀ B).Adj (wit u) u ∧ wit u ∈ BlockedC.image wit := by
      intro u hu hex
      refine ⟨?_, ?_, ?_⟩
      · simp only [wit, hex, ↓reduceDIte]; exact hex.choose_spec.1
      · simp only [wit, hex, ↓reduceDIte]; exact hex.choose_spec.2
      · exact Finset.mem_image_of_mem wit (Finset.mem_filter.mpr ⟨hu, hex⟩)
    let W_extra : Finset V₀ := BlockedC.image wit
    let C_plus : Finset V₀ := Core ∪ W_extra
    have hCplus_card : C_plus.card ≤ k := by
      have hCore_card : Core.card ≤ (d_pick + 1) * C_star.card := by
        have hbi : (C_star.biUnion A).card ≤ d_pick * C_star.card := by
          calc (C_star.biUnion A).card ≤ ∑ v ∈ C_star, (A v).card := Finset.card_biUnion_le
            _ = ∑ _v ∈ C_star, d_pick := Finset.sum_congr rfl fun v hv ↦ hA_card v hv
            _ = C_star.card * d_pick := by simp
            _ = d_pick * C_star.card := mul_comm _ _
        have hun := Finset.card_union_le C_star (C_star.biUnion A)
        nlinarith
      have hW_card : W_extra.card ≤ C_star.card :=
        Finset.card_image_le.trans (Finset.card_filter_le _ _)
      have hCplus_le : C_plus.card ≤ (d_pick + 2) * C_star.card := by
        have hun := Finset.card_union_le Core W_extra
        nlinarith
      calc C_plus.card ≤ (d_pick + 2) * C_star.card := hCplus_le
        _ ≤ (d_pick + 2) * (2 * n) := Nat.mul_le_mul_left _ hCstar_card
        _ = 2 * (d_pick + 2) * n := by ring
        _ ≤ k := hk
    let F : SimpleGraph (C_plus : Set V₀) := G₀.induce (C_plus : Set V₀)
    let J_sub : SimpleGraph (C_plus : Set V₀) :=
      { Adj := fun a b ↦ J₀.Adj a.1 b.1 ∧ a.1 ∈ Core ∧ b.1 ∈ Core
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun a h ↦ J₀.loopless.irrefl a.1 h.1⟩ }
    let H_sub : Digraph (C_plus : Set V₀) := (closureK G₀ B).induce (C_plus : Set V₀)
    have hJF : J_sub ≤ F := fun _ _ h ↦ hJ₀G₀ h.1
    have hHF : H_sub ≤ F.toDigraph :=
      fun _ _ h ↦ closureK_le_toDigraph (isEscapeWay_iff.mp hB_esc).1 (Digraph.induce_adj.mp h)
    have hHori : H_sub.IsOriented := hB_esc.isOriented_closureK.induce _
    have hFΔ : ∀ v : (C_plus : Set V₀), F.degree v ≤ Δ_G :=
      fun v ↦ (degree_induce_le G₀ (C_plus : Set V₀) v).trans (hΔ_G v.1)
    have hFmad : F.maxAverageDegree ≤ 3 :=
      (maxAverageDegree_induce_le_of_hasBoundedSubgraphAvgDeg (by norm_num) havg C_plus
        hCplus_card).trans (by norm_num)
    obtain ⟨I, hI_esc, hI_Jsub, hI_ag, hI_deg, _⟩ :=
      exists_escapeWay_agreesWith_sharp hJF hHF hHori hFΔ hFmad
    let I_lift : Digraph V₀ :=
      ⟨fun a b ↦ ∃ (ha : a ∈ C_plus) (hb : b ∈ C_plus), I.Adj ⟨a, ha⟩ ⟨b, hb⟩⟩
    let I' : Digraph V₀ :=
      ⟨fun a b ↦ ∃ (ha : a ∈ C_plus) (hb : b ∈ C_plus), a ∈ C_star ∧ I.Adj ⟨a, ha⟩ ⟨b, hb⟩⟩
    have hI'_le_lift : I' ≤ I_lift := fun _ _ ⟨ha, hb, _, hI⟩ ↦ ⟨ha, hb, hI⟩
    have hIlift_esc : IsEscapeWay G₀ I_lift := by
      rw [isEscapeWay_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro a b ⟨ha, hb, hI⟩
        exact (isEscapeWay_iff.mp hI_esc).1 hI
      · rintro a b ⟨ha, hb, hI1⟩ ⟨_, _, hI2⟩
        exact (isEscapeWay_iff.mp hI_esc).2.1 hI1 hI2
      · rintro b a₁ ⟨ha₁, hb, h1⟩ a₂ ⟨ha₂, _, h2⟩
        exact congrArg Subtype.val ((isEscapeWay_iff.mp hI_esc).2.2.1 ⟨b, hb⟩ h1 h2)
      · intro a b haIn hbIn hGab
        rcases mem_vIn_iff.mp haIn with ⟨pa, hpa, ha, hIpa⟩
        rcases mem_vIn_iff.mp hbIn with ⟨pb, hpb, hb, hIpb⟩
        have haI : (⟨a, ha⟩ : (C_plus : Set V₀)) ∈ vIn I := mem_vIn_iff.mpr ⟨⟨pa, hpa⟩, hIpa⟩
        have hbI : (⟨b, hb⟩ : (C_plus : Set V₀)) ∈ vIn I := mem_vIn_iff.mpr ⟨⟨pb, hpb⟩, hIpb⟩
        rcases (isEscapeWay_iff.mp hI_esc).2.2.2 haI hbI hGab with h | h
        · exact Or.inl ⟨ha, hb, h⟩
        · exact Or.inr ⟨hb, ha, h⟩
    have hI'_esc : IsEscapeWay G₀ I' := hIlift_esc.anti hI'_le_lift
    have hI'_J : I' ≤ J₀.toDigraph := fun _ _ ⟨_, _, _, hI⟩ ↦ (hI_Jsub hI).1
    have hI'_avail : ∀ v : V₀, I'.outNeighborSet v ⊆ availNeighbors G₀ (closureK G₀ B) v := by
      intro v u hvu
      rcases hvu with ⟨hv, hu, hv_star, hIvu⟩
      have hJvu : J_sub.Adj ⟨v, hv⟩ ⟨u, hu⟩ := hI_Jsub hIvu
      have hu_core : u ∈ Core := hJvu.2.2
      rw [mem_availNeighbors_iff]
      refine ⟨hJ₀G₀ hJvu.1, ?_, ?_⟩
      · intro w hwv hKwu
        have hI_in_eq : ∀ (hw : w ∈ C_plus), False := by
          intro hw
          have hHwu : H_sub.Adj ⟨w, hw⟩ ⟨u, hu⟩ := Digraph.induce_adj.mpr hKwu
          have hEq := (agreesWith_iff.mp hI_ag).1 ⟨u, hu⟩
            (mem_vIn_iff.mpr ⟨⟨w, hw⟩, hHwu⟩) (mem_vIn_iff.mpr ⟨⟨v, hv⟩, hIvu⟩)
          have hIwu : I.Adj ⟨w, hw⟩ ⟨u, hu⟩ := by
            have : (⟨w, hw⟩ : (C_plus : Set V₀)) ∈ H_sub.inNeighborSet ⟨u, hu⟩ := hHwu
            rwa [hEq] at this
          have hwv_sub : (⟨w, hw⟩ : (C_plus : Set V₀)) = ⟨v, hv⟩ :=
            (isEscapeWay_iff.mp hI_esc).2.2.1 ⟨u, hu⟩ hIwu hIvu
          exact hwv (congrArg Subtype.val hwv_sub)
        rcases Finset.mem_union.mp hu_core with hu_star | hu_bi
        · by_cases hw_star : w ∈ C_star
          · exact hI_in_eq (Finset.mem_union_left _ (Finset.mem_union_left _ hw_star))
          · obtain ⟨hwit_not, hwit_K, hwit_mem⟩ := hwit_spec u hu_star ⟨w, hw_star, hKwu⟩
            have hwit_plus : wit u ∈ C_plus := Finset.mem_union_right _ hwit_mem
            have hH_wit : H_sub.Adj ⟨wit u, hwit_plus⟩ ⟨u, hu⟩ := Digraph.induce_adj.mpr hwit_K
            have hEq := (agreesWith_iff.mp hI_ag).1 ⟨u, hu⟩
              (mem_vIn_iff.mpr ⟨⟨wit u, hwit_plus⟩, hH_wit⟩) (mem_vIn_iff.mpr ⟨⟨v, hv⟩, hIvu⟩)
            have hI_wit : I.Adj ⟨wit u, hwit_plus⟩ ⟨u, hu⟩ := by
              have : (⟨wit u, hwit_plus⟩ : (C_plus : Set V₀)) ∈ H_sub.inNeighborSet ⟨u, hu⟩ :=
                hH_wit
              rwa [hEq] at this
            have hsub_eq : (⟨wit u, hwit_plus⟩ : (C_plus : Set V₀)) = ⟨v, hv⟩ :=
              (isEscapeWay_iff.mp hI_esc).2.2.1 ⟨u, hu⟩ hI_wit hIvu
            have hval : wit u = v := congrArg Subtype.val hsub_eq
            exact hwit_not (hval ▸ hv_star)
        · rcases Finset.mem_biUnion.mp hu_bi with ⟨v', hv'_star, hu_Av'⟩
          have hu_av' := (mem_availNeighborsIn_iff.mp (hA_sub v' hv'_star hu_Av')).1
          have hwv' : w = v' := by
            by_contra hne'
            exact (mem_availNeighbors_iff.mp hu_av').2.1 w hne' hKwu
          subst hwv'
          exact hI_in_eq (Finset.mem_union_left _ (Finset.mem_union_left _ hv'_star))
      · intro hKuv
        exact (agreesWith_iff.mp hI_ag).2 (x := ⟨u, hu⟩) (y := ⟨v, hv⟩)
          (Digraph.induce_adj.mpr hKuv) hIvu
    let B' : Digraph V₀ := B ⊔ I'
    have hB'_esc : IsEscapeWay G₀ B' :=
      (isEscapeWay_sup_iff_outNeighborSet_subset_availNeighbors hB_esc hI'_esc).mpr hI'_avail
    have hB'_root_in : B'.inNeighborSet r₀ = ∅ := by
      ext v
      simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
      rintro (hBvr | hIvr)
      · have : v ∈ (∅ : Set V₀) := hB_root_in ▸ hBvr
        exact this
      · have hav := mem_availNeighbors_iff.mp (hI'_avail v hIvr)
        have hGrv : G₀.Adj r₀ v := hav.1.symm
        exact hav.2.2 (le_closureK G₀ B (hB_root_out v hGrv))
    have hB'_vOut : vOut B' ⊆ C₁ := by
      intro v hv
      rcases mem_vOut_iff.mp hv with ⟨u, hBvu | hIvu⟩
      · exact hC₀_sub (hB_vOut (mem_vOut_iff.mpr ⟨u, hBvu⟩))
      · rcases hIvu with ⟨_, _, hv_star, _⟩
        exact (Finset.mem_filter.mp hv_star).2.1
    have hB'_deg : ∀ v : V₀, v ∈ C₁ → Δ ≤ B'.outDegree v := by
      intro v hvC₁
      by_cases hvC₀ : v ∈ C₀
      · exact (hB_deg v hvC₀).trans (Digraph.outDegree_mono le_sup_left v)
      · have hv_star : v ∈ C_star := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvC₁, hvC₀⟩
        have hv_core : v ∈ Core := Finset.mem_union_left _ hv_star
        have hv_plus : v ∈ C_plus := Finset.mem_union_left _ hv_core
        let v' : (C_plus : Set V₀) := ⟨v, hv_plus⟩
        have hAv_sub : ∀ u ∈ A v,
            ∃ hu : u ∈ C_plus,
              (⟨u, hu⟩ : (C_plus : Set V₀)) ∈ availNeighborsIn F J_sub H_sub v' := by
          intro u hu
          have hu_core : u ∈ Core :=
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv_star, hu⟩)
          have hu_plus : u ∈ C_plus := Finset.mem_union_left _ hu_core
          refine ⟨hu_plus, ?_⟩
          have hu_av := mem_availNeighborsIn_iff.mp (hA_sub v hv_star hu)
          have hu_av1 := mem_availNeighbors_iff.mp hu_av.1
          rw [mem_availNeighborsIn_iff, mem_availNeighbors_iff]
          refine ⟨⟨hu_av1.1,
            fun w' hw' hH ↦ hu_av1.2.1 w'.1 (fun h ↦ hw' (Subtype.ext h))
              (Digraph.induce_adj.mp hH),
            fun hH ↦ hu_av1.2.2 (Digraph.induce_adj.mp hH)⟩,
            ⟨hu_av.2, hv_core, hu_core⟩⟩
        have hcard_av : d_pick ≤ (availNeighborsIn F J_sub H_sub v').ncard := by
          let S_im : Finset (C_plus : Set V₀) :=
            (A v).attach.image fun u ↦ ⟨u.1, (hAv_sub u.1 u.2).1⟩
          have hS_im_sub : (S_im : Set (C_plus : Set V₀)) ⊆ availNeighborsIn F J_sub H_sub v' := by
            intro x hx
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, _, rfl⟩
            exact (hAv_sub u.1 u.2).2
          have hS_im_card : S_im.card = d_pick := by
            rw [Finset.card_image_of_injective]
            · rw [Finset.card_attach, hA_card v hv_star]
            · intro a b h
              exact Subtype.ext (Subtype.mk.inj h)
          calc d_pick = S_im.card := hS_im_card.symm
            _ = (S_im : Set (C_plus : Set V₀)).ncard := (Set.ncard_coe_finset S_im).symm
            _ ≤ (availNeighborsIn F J_sub H_sub v').ncard :=
                Set.ncard_le_ncard hS_im_sub (Set.toFinite _)
        have hthresh : 5 * 10 ^ 7 * Real.log (max (Δ_G : ℝ) 1) + 100 ≤
            ((availNeighborsIn F J_sub H_sub v').ncard : ℝ) :=
          hpick_log.trans (by exact_mod_cast hcard_av)
        have hI_out_real := hI_deg v' hthresh
        have hΔ_real : (Δ : ℝ) ≤ (I.outDegree v' : ℝ) := by
          have h1 : (100 : ℝ) * (Δ : ℝ) ≤ (d_pick : ℝ) := by exact_mod_cast hpick_Δ
          have h2 : (d_pick : ℝ) ≤ ((availNeighborsIn F J_sub H_sub v').ncard : ℝ) := by
            exact_mod_cast hcard_av
          linarith
        have hI_out : Δ ≤ I.outDegree v' := by exact_mod_cast hΔ_real
        have hI_le_I' : I.outDegree v' ≤ I'.outDegree v := by
          rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
          have hsub : (Finset.univ.filter fun u' : (C_plus : Set V₀) ↦ I.Adj v' u').image
              Subtype.val ⊆ Finset.univ.filter fun u : V₀ ↦ I'.Adj v u := by
            intro u hu
            rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ⟨hv_plus, u'.2, hv_star, (Finset.mem_filter.mp hu').2⟩⟩
          calc (Finset.univ.filter fun u' : (C_plus : Set V₀) ↦ I.Adj v' u').card
              = ((Finset.univ.filter fun u' : (C_plus : Set V₀) ↦ I.Adj v' u').image
                  Subtype.val).card :=
                (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (Finset.univ.filter fun u : V₀ ↦ I'.Adj v u).card := Finset.card_le_card hsub
        exact (hI_out.trans hI_le_I').trans (Digraph.outDegree_mono le_sup_right v)
    exact ⟨B', le_sup_left, hB'_esc, sup_le hB_J hI'_J, hB'_root_in,
      fun w hw ↦ Or.inl (hB_root_out w hw), hB'_vOut, hB'_deg⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hC₁_eq : C₁ = C₀ := by
      apply Set.Subset.antisymm _ hC₀_sub
      intro v hvC₁
      by_contra hvC₀
      have hv_mem : v ∈ C_star := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvC₁, hvC₀⟩
      rw [hne] at hv_mem
      exact Finset.notMem_empty v hv_mem
    refine ⟨B, le_rfl, hB_esc, hB_J, hB_root_in, hB_root_out, ?_, ?_⟩
    · rw [hC₁_eq]; exact hB_vOut
    · rw [hC₁_eq]; exact hB_deg

end EscapeWayExtension

/-! ### 4. Parameterized and Literal Main Embedding Theorems -/

section MainTheorems

variable {V : Type*}

private lemma containsInducedIn_of_maxDegree_zero [Nonempty V] {G J : SimpleGraph V}
    {W : Type*} [Fintype W] {T : SimpleGraph W} [DecidableRel T.Adj]
    (hTree : T.IsTree) (hT0 : ∀ w : W, T.degree w ≤ 0) :
    ContainsInducedIn J G T := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hno_adj : ∀ u v : W, ¬ T.Adj u v := by
    intro u v huv
    have hpos : 0 < T.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset T u v).mpr huv⟩
    have := hT0 u
    omega
  have hsub : Subsingleton W := ⟨fun u v ↦ by
    obtain ⟨p⟩ := hTree.1 u v
    cases p with
    | nil => rfl
    | @cons _ w _ huw _ => exact (hno_adj u w huw).elim⟩
  let f : T ↪g G :=
    { toFun := fun _ ↦ v₀
      inj' := fun u v _ ↦ hsub.elim u v
      map_rel_iff' := by
        intro u v
        exact ⟨fun h ↦ (G.loopless.irrefl v₀ h).elim, fun h ↦ (hno_adj u v h).elim⟩ }
  rw [containsInducedIn_def]
  exact ⟨f, fun u v huv ↦ (hno_adj u v huv).elim⟩

/-- Parameterized Pre-Emptive Greedy Embedding Theorem: given a finite nonempty graph $G$ of
maximum degree at most $\Delta_G$ in which every subgraph on at most $k$ vertices has average
degree at most $12/5$, and a spanning subgraph $J \le G$ of minimum degree at least $d_{\min}$,
every tree $T$ on $n$ vertices of maximum degree at most $\Delta$ embeds into $G$ as an induced
subgraph using only edges of $J$, provided there is a reservation parameter $d_{\mathrm{pick}}$
satisfying $100 \Delta \le d_{\mathrm{pick}}$, $d_{\mathrm{pick}} + 103 \le d_{\min}$,
$5 \cdot 10^7 \log(\max(\Delta_G, 1)) + 100 \le d_{\mathrm{pick}}$, and
$2 (d_{\mathrm{pick}} + 2) n \le k$. -/
theorem exists_induced_tree_of_minDegree_maxDegree_avgDegree
    [Fintype V] [Nonempty V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {Δ Δ_G d_min d_pick k n : ℕ}
    (hJG : J ≤ G)
    (hΔ_G : ∀ v : V, G.degree v ≤ Δ_G)
    (hJ_min : ∀ v : V, d_min ≤ J.degree v)
    (havg : HasBoundedSubgraphAvgDeg G k (12 / 5))
    (hpick_Δ : 100 * Δ ≤ d_pick)
    (hpick_min : d_pick + 103 ≤ d_min)
    (hpick_log : (5 * 10 ^ 7 : ℝ) * Real.log (max (Δ_G : ℝ) 1) + 100 ≤ (d_pick : ℝ))
    (hk : 2 * (d_pick + 2) * n ≤ k)
    {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (hTree : T.IsTree) (hcard : Fintype.card W = n)
    (hTΔ : ∀ w : W, T.degree w ≤ Δ) :
    ContainsInducedIn J G T := by
  classical
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    exact containsInducedIn_of_maxDegree_zero hTree hTΔ
  have hΔ_pos : 1 ≤ Δ := by omega
  obtain ⟨rT⟩ := hTree.1.nonempty
  have hn_pos : 1 ≤ n := by
    rw [← hcard]
    exact Fintype.card_pos_iff.mpr ⟨rT⟩
  have hd_pick_ge_100 : 100 ≤ d_pick := by
    have hlog_nonneg : 0 ≤ Real.log (max (Δ_G : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
    have h100_real : (100 : ℝ) ≤ (d_pick : ℝ) := by linarith
    exact_mod_cast h100_real
  have hk_ge_202 : 202 ≤ k := by
    have h1 : 202 ≤ 2 * (d_pick + 2) * n := by nlinarith
    exact h1.trans hk
  have hk_ge_6 : 6 ≤ k := by omega
  have h4Δ_dmin : 4 * Δ ≤ d_min := by omega
  have h4Δ_k : 4 * Δ ≤ k := by
    have h1 : 4 * Δ ≤ 2 * (d_pick + 2) * n := by nlinarith
    exact h1.trans hk
  -- Step 1: Prepare the root vertex `r` and its independent neighbourhood `R₀`
  obtain ⟨r⟩ := ‹Nonempty V›
  obtain ⟨R₀, hR₀_sub, hR₀_card, hR₀_indep⟩ :=
    exists_indep_subset_neighborFinset havg (h4Δ_dmin.trans (hJ_min r)) h4Δ_k
  let U₀ : Finset V := Finset.univ \ (G.neighborFinset r \ R₀)
  let V₀ := (U₀ : Set V)
  let G₀ : SimpleGraph V₀ := G.induce V₀
  let J₀ : SimpleGraph V₀ := J.induce V₀
  have hr_mem : r ∈ U₀ := by
    simp only [U₀, Finset.mem_sdiff, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset,
      not_and, not_not]
    intro hrr
    exact (G.loopless.irrefl r hrr).elim
  let r₀ : V₀ := ⟨r, hr_mem⟩
  have hJ₀G₀ : J₀ ≤ G₀ := fun _ _ h ↦ hJG h
  have hG₀_Δ : ∀ v : V₀, G₀.degree v ≤ Δ_G :=
    fun v ↦ (degree_induce_le G V₀ v).trans (hΔ_G v.1)
  have hG₀_avg : HasBoundedSubgraphAvgDeg G₀ k (12 / 5) := hasBoundedSubgraphAvgDeg_induce havg V₀
  have hG₀_r_iff : ∀ u : V₀, G₀.Adj r₀ u ↔ u.1 ∈ R₀ := by
    intro u
    constructor
    · intro hru
      have huU : u.1 ∈ U₀ := u.2
      simp only [U₀, Finset.mem_sdiff, Finset.mem_univ, true_and, not_and, not_not] at huU
      exact huU ((SimpleGraph.mem_neighborFinset G r u.1).mpr hru)
    · intro huR
      exact hJG ((SimpleGraph.mem_neighborFinset J r u.1).mp (hR₀_sub huR))
  have hJ₀_min : ∀ v : V₀, v ≠ r₀ → d_min - 3 ≤ J₀.degree v := by
    intro v hvr
    have hvr_val : v.1 ≠ r := fun h ↦ hvr (Subtype.ext h)
    let comm : Finset V := G.neighborFinset r ∩ G.neighborFinset v.1
    have hcomm_le : comm.card ≤ 3 := card_commonNeighbors_le_three havg hk_ge_6 hvr_val.symm
    have hsub : J.neighborFinset v.1 ⊆ (J₀.neighborFinset v).image Subtype.val ∪ comm := by
      intro w hw
      rw [Finset.mem_union]
      by_cases hwU : w ∈ U₀
      · left
        refine Finset.mem_image.mpr ⟨⟨w, hwU⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hw
      · right
        simp only [U₀, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hwU
        have hGrw : G.Adj r w := (SimpleGraph.mem_neighborFinset G r w).mp hwU.1
        have hGvw : G.Adj v.1 w := hJG ((SimpleGraph.mem_neighborFinset J v.1 w).mp hw)
        exact Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G r w).mpr hGrw,
            (SimpleGraph.mem_neighborFinset G v.1 w).mpr hGvw⟩
    have hcard_le : (J.neighborFinset v.1).card ≤ J₀.degree v + comm.card := by
      calc (J.neighborFinset v.1).card
          ≤ ((J₀.neighborFinset v).image Subtype.val ∪ comm).card := Finset.card_le_card hsub
        _ ≤ ((J₀.neighborFinset v).image Subtype.val).card + comm.card := Finset.card_union_le _ _
        _ = (J₀.neighborFinset v).card + comm.card := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective]
        _ = J₀.degree v + comm.card := rfl
    have hJdeg : d_min ≤ (J.neighborFinset v.1).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hJ_min v.1
    omega
  -- Initial escape-way B₁ at the root r₀
  let B₁ : Digraph V₀ := ⟨fun u v ↦ u = r₀ ∧ G₀.Adj r₀ v⟩
  have hB₁_J : B₁ ≤ J₀.toDigraph := by
    rintro u v ⟨rfl, hrv⟩
    have hvR : v.1 ∈ R₀ := (hG₀_r_iff v).mp hrv
    exact (SimpleGraph.mem_neighborFinset J r v.1).mp (hR₀_sub hvR)
  have hB₁_esc : IsEscapeWay G₀ B₁ := by
    rw [isEscapeWay_iff]
    refine ⟨hB₁_J.trans (fun _ _ h ↦ hJ₀G₀ h), ?_, ?_, ?_⟩
    · rintro u v ⟨rfl, hrv⟩ ⟨rfl, _⟩
      exact G₀.loopless.irrefl r₀ hrv
    · rintro v u₁ ⟨rfl, _⟩ u₂ ⟨rfl, _⟩
      rfl
    · intro x y hx hy hGxy
      rcases mem_vIn_iff.mp hx with ⟨_, rfl, hrx⟩
      rcases mem_vIn_iff.mp hy with ⟨_, rfl, hry⟩
      exact (hR₀_indep x.1 ((hG₀_r_iff x).mp hrx) y.1 ((hG₀_r_iff y).mp hry) hGxy).elim
  have hB₁_root_in : B₁.inNeighborSet r₀ = ∅ := by
    ext u
    simp only [Digraph.mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hrr⟩
    exact G₀.loopless.irrefl r₀ hrr
  have hB₁_root_out : ∀ w : V₀, G₀.Adj r₀ w → B₁.Adj r₀ w := fun _ hw ↦ ⟨rfl, hw⟩
  have hB₁_outDeg : Δ ≤ B₁.outDegree r₀ := by
    rw [Digraph.outDegree_eq_card_filter]
    have hR₀_U₀ : ∀ u ∈ R₀, u ∈ U₀ := by
      intro u hu
      simp [U₀, hu]
    let R₀_lift : Finset V₀ := R₀.attach.image fun u ↦ ⟨u.1, hR₀_U₀ u.1 u.2⟩
    have hsub : R₀_lift ⊆ Finset.univ.filter fun w : V₀ ↦ B₁.Adj r₀ w := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, (hG₀_r_iff _).mpr u.2⟩⟩
    have hR₀_lift_card : R₀_lift.card = R₀.card := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_attach
      · intro a b h
        exact Subtype.ext (congrArg (Subtype.val : V₀ → V) h)
    exact hR₀_card.trans (hR₀_lift_card ▸ Finset.card_le_card hsub)
  have hcrit_r₀ : criticalSet G₀ 100 ({r₀} : Set V₀) = {r₀} :=
    criticalSet_singleton_eq hG₀_avg hk_ge_202 r₀
  -- Step 2: Orient the target tree T away from rT
  obtain ⟨DT, hDT, hDT_sub, hDT_root⟩ := exists_orientation_of_isTree_root hTree rT
  -- Step 3: Inductive pre-emptive greedy construction of embedded subtrees of size m = 1, ..., n
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∃ (S X : Finset W) (emb : W → V₀) (B : Digraph V₀),
        S.card = m ∧
        rT ∈ S ∧
        (∀ u v, DT.Adj u v → v ∈ S → u ∈ S) ∧
        rT ∈ X ∧
        X ⊆ S ∧
        (∀ u v, DT.Adj u v → v ∈ X → u ∈ X) ∧
        emb rT = r₀ ∧
        Set.InjOn emb (S : Set W) ∧
        (∀ u v, DT.Adj u v → v ∈ S → u ∈ X) ∧
        IsEscapeWay G₀ B ∧
        B ≤ J₀.toDigraph ∧
        B.inNeighborSet r₀ = ∅ ∧
        (∀ w : V₀, G₀.Adj r₀ w → B.Adj r₀ w) ∧
        (∀ u v, DT.Adj u v → v ∈ S → B.Adj (emb u) (emb v)) ∧
        vOut B ⊆ criticalSet G₀ 100 ((X.image emb) : Set V₀) ∧
        (∀ v : V₀, v ∈ criticalSet G₀ 100 ((X.image emb) : Set V₀) → Δ ≤ B.outDegree v) := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨{rT}, {rT}, fun _ ↦ r₀, B₁, by simp, Finset.mem_singleton_self rT, ?_,
          Finset.mem_singleton_self rT, Finset.Subset.rfl, ?_, rfl, ?_, ?_,
          hB₁_esc, hB₁_J, hB₁_root_in, hB₁_root_out, ?_, ?_, ?_⟩
        · intro u v huv hv
          rw [Finset.mem_singleton] at hv
          subst hv
          have : u ∈ (∅ : Set W) := hDT_root ▸ huv
          exact this.elim
        · intro u v huv hv
          rw [Finset.mem_singleton] at hv
          subst hv
          have : u ∈ (∅ : Set W) := hDT_root ▸ huv
          exact this.elim
        · intro a ha b hb _
          rw [Finset.mem_coe, Finset.mem_singleton] at ha hb
          exact ha.trans hb.symm
        · intro u v huv hv
          rw [Finset.mem_singleton] at hv
          subst hv
          have : u ∈ (∅ : Set W) := hDT_root ▸ huv
          exact this.elim
        · intro u v huv hv
          rw [Finset.mem_singleton] at hv
          subst hv
          have : u ∈ (∅ : Set W) := hDT_root ▸ huv
          exact this.elim
        · simp only [Finset.image_singleton, Finset.coe_singleton, hcrit_r₀]
          intro v hv
          rcases mem_vOut_iff.mp hv with ⟨w, rfl, _⟩
          exact Set.mem_singleton r₀
        · simp only [Finset.image_singleton, Finset.coe_singleton, hcrit_r₀]
          intro v hv
          rw [Set.mem_singleton_iff] at hv
          subst hv
          exact hB₁_outDeg
      · have hm_ge : 1 ≤ m := by omega
        obtain ⟨S, X, emb, B, hScard, hrT_S, hS_cl, hrT_X, hXS, hX_cl,
          hroot_emb, hinj, hX_nonleaf, hB_esc, hB_J, hB_root_in, hB_root_out,
          hB_tree, hB_vOut, hB_deg⟩ := ih hm_ge (by omega)
        have hS_lt : S.card < Fintype.card W := by omega
        obtain ⟨x, y, hxS, hyS, hDT_xy⟩ :=
          exists_frontier_arc hTree.1 hDT hDT_sub hDT_root hrT_S hS_lt
        let X' : Finset W := insert x X
        have hX'_sub_S : X' ⊆ S := Finset.insert_subset hxS hXS
        have hX'_cl : ∀ u v, DT.Adj u v → v ∈ X' → u ∈ X' := by
          intro u v huv hvX'
          rcases Finset.mem_insert.mp hvX' with rfl | hvX
          · exact Finset.mem_insert_of_mem (hX_nonleaf u v huv hxS)
          · exact Finset.mem_insert_of_mem (hX_cl u v huv hvX)
        have hX'_img_conn : (G₀.induce ((X'.image emb) : Set V₀)).Connected := by
          refine connected_image_of_parent_closed hTree.1 hDT hDT_sub hDT_root
            (Finset.mem_insert_of_mem hrT_X) hX'_cl ?_
          intro u v huv hvX'
          exact (isEscapeWay_iff.mp hB_esc).1 (hB_tree u v huv (hX'_sub_S hvX'))
        have hX'_img_card : (X'.image emb).card ≤ n := by
          calc (X'.image emb).card ≤ X'.card := Finset.card_image_le
            _ ≤ S.card := Finset.card_le_card hX'_sub_S
            _ ≤ n := by omega
        have hr₀_Ximg : r₀ ∈ X.image emb := by
          rw [← hroot_emb]
          exact Finset.mem_image_of_mem emb hrT_X
        obtain ⟨B', hBB', hB'_esc, hB'_J, hB'_root_in, hB'_root_out, hB'_vOut, hB'_deg⟩ :=
          extend_escapeWay_step hJ₀G₀ hG₀_Δ hJ₀_min hG₀_avg hpick_Δ hpick_min hpick_log hk
            (Finset.image_subset_image (Finset.subset_insert x X)) hr₀_Ximg
            hX'_img_card hX'_img_conn hB_esc hB_J hB_root_in hB_root_out hB_vOut hB_deg
        have hembx_crit : emb x ∈ criticalSet G₀ 100 ((X'.image emb) : Set V₀) :=
          subset_criticalSet G₀ 100 _ (Finset.mem_image_of_mem emb (Finset.mem_insert_self x X))
        have hB'_out_x : Δ ≤ B'.outDegree (emb x) := hB'_deg (emb x) hembx_crit
        -- Find an unused out-neighbour w of emb x in B' not in S.image emb
        let outB' : Finset V₀ := Finset.univ.filter fun w : V₀ ↦ B'.Adj (emb x) w
        have houtB'_card : Δ ≤ outB'.card := by
          simpa [outB', Digraph.outDegree_eq_card_filter] using hB'_out_x
        let used : Finset W := S.filter fun z ↦ B'.Adj (emb x) (emb z)
        have hused_sub : used ⊆ (T.neighborFinset x).erase y := by
          intro z hz
          have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
          have hB'xz : B'.Adj (emb x) (emb z) := (Finset.mem_filter.mp hz).2
          have hzy : z ≠ y := fun h ↦ hyS (h ▸ hzS)
          have hzrT : z ≠ rT := by
            intro h
            subst h
            rw [hroot_emb] at hB'xz
            have : emb x ∈ (∅ : Set V₀) := hB'_root_in ▸ hB'xz
            exact this
          obtain ⟨p, hDT_pz⟩ := exists_parent_of_ne_root hTree.1 hDT hDT_sub hDT_root hzrT
          have hpS : p ∈ S := hS_cl p z hDT_pz hzS
          have hB'pz : B'.Adj (emb p) (emb z) := hBB' (hB_tree p z hDT_pz hzS)
          have hemp_eq : emb p = emb x :=
            (isEscapeWay_iff.mp hB'_esc).2.2.1 (emb z) hB'pz hB'xz
          have hpx : p = x := hinj hpS hxS hemp_eq
          subst hpx
          exact Finset.mem_erase.mpr
            ⟨hzy, (SimpleGraph.mem_neighborFinset T p z).mpr (hDT.adj_of_adj hDT_pz)⟩
        have hy_mem_nb : y ∈ T.neighborFinset x :=
          (SimpleGraph.mem_neighborFinset T x y).mpr (hDT.adj_of_adj hDT_xy)
        have hused_lt : used.card < Δ := by
          have h1 : used.card ≤ ((T.neighborFinset x).erase y).card := Finset.card_le_card hused_sub
          have h2 : ((T.neighborFinset x).erase y).card = (T.neighborFinset x).card - 1 :=
            Finset.card_erase_of_mem hy_mem_nb
          have h3 : 1 ≤ (T.neighborFinset x).card := Finset.card_pos.mpr ⟨y, hy_mem_nb⟩
          have h4 : (T.neighborFinset x).card ≤ Δ := by
            simpa [SimpleGraph.card_neighborFinset_eq_degree] using hTΔ x
          omega
        have hused_img_lt : (outB' ∩ S.image emb).card < outB'.card := by
          have hsub_inter : outB' ∩ S.image emb ⊆ used.image emb := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hw_out, hw_im⟩
            rcases Finset.mem_image.mp hw_im with ⟨z, hzS, rfl⟩
            exact Finset.mem_image_of_mem emb
              (Finset.mem_filter.mpr ⟨hzS, (Finset.mem_filter.mp hw_out).2⟩)
          have hle : (outB' ∩ S.image emb).card ≤ used.card :=
            (Finset.card_le_card hsub_inter).trans Finset.card_image_le
          omega
        have hex_w : ∃ w : V₀, w ∈ outB' ∧ w ∉ S.image emb := by
          by_contra hall
          push Not at hall
          have hsub_all : outB' ⊆ outB' ∩ S.image emb :=
            fun w hw ↦ Finset.mem_inter.mpr ⟨hw, hall w hw⟩
          have hle := Finset.card_le_card hsub_all
          omega
        obtain ⟨w, hw_out, hw_not_im⟩ := hex_w
        have hB'xw : B'.Adj (emb x) w := (Finset.mem_filter.mp hw_out).2
        let S' : Finset W := insert y S
        let emb' : W → V₀ := Function.update emb y w
        have hemb'_self : emb' y = w := Function.update_self y w emb
        have hemb'_eq : ∀ z ∈ S, emb' z = emb z := by
          intro z hz
          have hzy : z ≠ y := fun h ↦ hyS (h ▸ hz)
          exact Function.update_of_ne hzy w emb
        have hX'_img_eq : X'.image emb' = X'.image emb := by
          ext v
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨z, hzX', rfl⟩
            exact ⟨z, hzX', (hemb'_eq z (hX'_sub_S hzX')).symm⟩
          · rintro ⟨z, hzX', rfl⟩
            exact ⟨z, hzX', hemb'_eq z (hX'_sub_S hzX')⟩
        refine ⟨S', X', emb', B', ?_, Finset.mem_insert_of_mem hrT_S, ?_,
          Finset.mem_insert_of_mem hrT_X, hX'_sub_S.trans (Finset.subset_insert y S), hX'_cl,
          ?_, ?_, ?_, hB'_esc, hB'_J, hB'_root_in, hB'_root_out, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hyS, hScard]
        · intro u v huv hvS'
          rcases Finset.mem_insert.mp hvS' with rfl | hvS
          · have hux : u = x := hDT_sub v huv hDT_xy
            exact Finset.mem_insert_of_mem (hux ▸ hxS)
          · exact Finset.mem_insert_of_mem (hS_cl u v huv hvS)
        · rw [hemb'_eq rT hrT_S, hroot_emb]
        · intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_insert] at ha hb
          rcases ha with rfl | haS
          · rcases hb with rfl | hbS
            · rfl
            · rw [hemb'_self, hemb'_eq b hbS] at hab
              exact (hw_not_im (hab ▸ Finset.mem_image_of_mem emb hbS)).elim
          · rcases hb with rfl | hbS
            · rw [hemb'_eq a haS, hemb'_self] at hab
              exact (hw_not_im (hab.symm ▸ Finset.mem_image_of_mem emb haS)).elim
            · rw [hemb'_eq a haS, hemb'_eq b hbS] at hab
              exact hinj haS hbS hab
        · intro u v huv hvS'
          rcases Finset.mem_insert.mp hvS' with rfl | hvS
          · have hux : u = x := hDT_sub v huv hDT_xy
            exact hux ▸ Finset.mem_insert_self x X
          · exact Finset.mem_insert_of_mem (hX_nonleaf u v huv hvS)
        · intro u v huv hvS'
          rcases Finset.mem_insert.mp hvS' with rfl | hvS
          · have hux : u = x := hDT_sub v huv hDT_xy
            subst hux
            rw [hemb'_eq u hxS, hemb'_self]
            exact hB'xw
          · have huS : u ∈ S := hS_cl u v huv hvS
            rw [hemb'_eq u huS, hemb'_eq v hvS]
            exact hBB' (hB_tree u v huv hvS)
        · rw [hX'_img_eq]; exact hB'_vOut
        · rw [hX'_img_eq]; exact hB'_deg
  -- Step 4: Extract the full embedding at m = n and verify inducedness
  obtain ⟨S, _, emb, B, hScard, _, _, _, _, _, hroot_emb, hinj, _, hB_esc, hB_J,
    _, hB_root_out, hB_tree, _, _⟩ := hind n hn_pos le_rfl
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    hinj (by simp [hS_univ]) (by simp [hS_univ]) hab
  have hB_tree_all : ∀ u v : W, DT.Adj u v → B.Adj (emb u) (emb v) :=
    fun u v huv ↦ hB_tree u v huv (by simp [hS_univ])
  have hJ_map : ∀ u v : W, T.Adj u v → J₀.Adj (emb u) (emb v) := by
    intro u v huv
    rcases hDT.adj_or_adj_of_adj huv with h | h
    · exact hB_J (hB_tree_all u v h)
    · exact (hB_J (hB_tree_all v u h)).symm
  have hG_back : ∀ u v : W, G₀.Adj (emb u) (emb v) → T.Adj u v := by
    intro u v hGuv
    have huv_ne : u ≠ v := fun h ↦ G₀.loopless.irrefl (emb u) (h ▸ hGuv)
    by_cases hu : u = rT
    · subst hu
      have hvr : v ≠ u := huv_ne.symm
      obtain ⟨p, hDT_pv⟩ := exists_parent_of_ne_root hTree.1 hDT hDT_sub hDT_root hvr
      have hB_pv : B.Adj (emb p) (emb v) := hB_tree_all p v hDT_pv
      rw [hroot_emb] at hGuv
      have hB_rv : B.Adj r₀ (emb v) := hB_root_out (emb v) hGuv
      have hpu : p = u := hemb_inj ((isEscapeWay_iff.mp hB_esc).2.2.1 (emb v) hB_pv
        (hroot_emb ▸ hB_rv))
      exact hDT.adj_of_adj (hpu ▸ hDT_pv)
    · by_cases hv : v = rT
      · subst hv
        obtain ⟨p, hDT_pu⟩ := exists_parent_of_ne_root hTree.1 hDT hDT_sub hDT_root hu
        have hB_pu : B.Adj (emb p) (emb u) := hB_tree_all p u hDT_pu
        rw [hroot_emb] at hGuv
        have hB_ru : B.Adj r₀ (emb u) := hB_root_out (emb u) hGuv.symm
        have hpv : p = v := hemb_inj ((isEscapeWay_iff.mp hB_esc).2.2.1 (emb u) hB_pu
          (hroot_emb ▸ hB_ru))
        exact (hDT.adj_of_adj (hpv ▸ hDT_pu)).symm
      · obtain ⟨pu, hDT_pu⟩ := exists_parent_of_ne_root hTree.1 hDT hDT_sub hDT_root hu
        obtain ⟨pv, hDT_pv⟩ := exists_parent_of_ne_root hTree.1 hDT hDT_sub hDT_root hv
        have hu_in : emb u ∈ vIn B := mem_vIn_iff.mpr ⟨emb pu, hB_tree_all pu u hDT_pu⟩
        have hv_in : emb v ∈ vIn B := mem_vIn_iff.mpr ⟨emb pv, hB_tree_all pv v hDT_pv⟩
        rcases (isEscapeWay_iff.mp hB_esc).2.2.2 hu_in hv_in hGuv with hBuv | hBvu
        · have hupv : u = pv :=
            hemb_inj ((isEscapeWay_iff.mp hB_esc).2.2.1 (emb v) hBuv (hB_tree_all pv v hDT_pv))
          exact hDT.adj_of_adj (hupv ▸ hDT_pv)
        · have hvpu : v = pu :=
            hemb_inj ((isEscapeWay_iff.mp hB_esc).2.2.1 (emb u) hBvu (hB_tree_all pu u hDT_pu))
          exact (hDT.adj_of_adj (hvpu ▸ hDT_pu)).symm
  let f₀ : T ↪g G₀ :=
    { toFun := emb
      inj' := hemb_inj
      map_rel_iff' := ⟨fun h ↦ hG_back _ _ h, fun h ↦ hJ₀G₀ (hJ_map _ _ h)⟩ }
  rw [containsInducedIn_def]
  refine ⟨(SimpleGraph.Embedding.induce V₀).comp f₀, fun u v huv ↦ hJ_map u v huv⟩

/-- Main spanning-subgraph induced tree embedding theorem: if $G$ is a finite nonempty graph of
maximum degree at most $\exp(\Delta / 10^9)$ in which every subgraph on at most
$(10^7 \Delta + 1) n$ vertices has average degree at most $12/5$, and $J \le G$ is a spanning
subgraph of minimum degree at least $10^7 \Delta$, then $J$ contains every tree $T$ on $n$
vertices of maximum degree at most $\Delta$ as an induced subgraph of $G$. -/
theorem thm_main_simplev2 [Fintype V] [Nonempty V] {G J : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel J.Adj] {Δ n : ℕ}
    (hJG : J ≤ G)
    (hmax : ∀ v : V, (G.degree v : ℝ) ≤ Real.exp ((Δ : ℝ) / 10 ^ 9))
    (havg : HasBoundedSubgraphAvgDeg G ((10 ^ 7 * Δ + 1) * n) (12 / 5))
    (hmin : ∀ v : V, 10 ^ 7 * Δ ≤ J.degree v)
    {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (hTree : T.IsTree) (hcard : Fintype.card W = n)
    (hTΔ : ∀ w : W, T.degree w ≤ Δ) :
    ContainsInducedIn J G T := by
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    exact containsInducedIn_of_maxDegree_zero hTree hTΔ
  have hΔ_pos : 1 ≤ Δ := by omega
  have hΔ_real : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
  let Δ_G : ℕ := G.maxDegree
  have hΔ_G_le : ∀ v : V, G.degree v ≤ Δ_G := fun v ↦ G.degree_le_maxDegree v
  have hΔ_G_exp : (Δ_G : ℝ) ≤ Real.exp ((Δ : ℝ) / 10 ^ 9) := by
    obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
    rw [show Δ_G = G.degree v₀ from hv₀]
    exact hmax v₀
  have hexp_ge_one : (1 : ℝ) ≤ Real.exp ((Δ : ℝ) / 10 ^ 9) :=
    Real.one_le_exp (by positivity)
  have hlog_le : Real.log (max (Δ_G : ℝ) 1) ≤ (Δ : ℝ) / 10 ^ 9 := by
    have hmax_le : max (Δ_G : ℝ) 1 ≤ Real.exp ((Δ : ℝ) / 10 ^ 9) :=
      max_le hΔ_G_exp hexp_ge_one
    calc Real.log (max (Δ_G : ℝ) 1)
        ≤ Real.log (Real.exp ((Δ : ℝ) / 10 ^ 9)) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hmax_le
      _ = (Δ : ℝ) / 10 ^ 9 := Real.log_exp _
  have hpick_log : (5 * 10 ^ 7 : ℝ) * Real.log (max (Δ_G : ℝ) 1) + 100 ≤
      ((4 * 10 ^ 6 * Δ : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hk : 2 * (4 * 10 ^ 6 * Δ + 2) * n ≤ (10 ^ 7 * Δ + 1) * n := by
    apply Nat.mul_le_mul_right n
    omega
  exact exists_induced_tree_of_minDegree_maxDegree_avgDegree hJG hΔ_G_le hmin havg
    (d_pick := 4 * 10 ^ 6 * Δ) (by omega) (by omega) hpick_log hk T hTree hcard hTΔ

/-- Single-graph main induced tree embedding theorem: if $G$ is a finite nonempty graph of minimum
degree at least $10^7 \Delta$ and maximum degree at most $\exp(\Delta / 10^9)$ such that every
subgraph on at most $(10^7 \Delta + 1) n$ vertices has average degree at most $12/5$, then $G$
contains every tree $T$ on $n$ vertices of maximum degree at most $\Delta$ as an induced
subgraph. -/
theorem thm_main_simp [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ n : ℕ}
    (hmin : ∀ v : V, 10 ^ 7 * Δ ≤ G.degree v)
    (hmax : ∀ v : V, (G.degree v : ℝ) ≤ Real.exp ((Δ : ℝ) / 10 ^ 9))
    (havg : HasBoundedSubgraphAvgDeg G ((10 ^ 7 * Δ + 1) * n) (12 / 5))
    {W : Type*} [Fintype W] (T : SimpleGraph W) [DecidableRel T.Adj]
    (hTree : T.IsTree) (hcard : Fintype.card W = n)
    (hTΔ : ∀ w : W, T.degree w ≤ Δ) :
    Nonempty (T ↪g G) :=
  containsInducedIn_self_iff.mp (thm_main_simplev2 le_rfl hmax havg hmin T hTree hcard hTΔ)

end MainTheorems

end Papers.arxiv_2406_04260
