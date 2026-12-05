module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCEDFPTExec
public import Papers.arxiv_2404_10023.UCEDFPTLeafSmall
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial & Common-Neighbor Recovery for Dense `UCED` (`arXiv:2404.10023`, §5.4)

This module proves the deterministic combinatorial core for Theorem `\ref{UCED on dense graphs}`
(subexponential `UCED` on everywhere-`α`-dense graphs), replacing the refuted `d`-way cut
subroutine (documented in `SourceNotes.lean`) with an unconditional common-neighbor recovery lemma:

1. `checkColoringList`: executable verifier checking whether a vertex coloring `cols : List ℕ`
   defines a spanning `c`-uniform cluster subgraph of a normalized graph `G` with at most `k`
   deleted edges, together with exact soundness and completeness (`checkColoringList_sound` and
   `hasUCEDSolution_exists_coloring`).
2. `decodeDigits` / `encodeDigits`: base-`b` digit iteration avoiding exponentiation inside the
   decoder, with exact inversion `decodeDigits_encodeDigits` and range bound `encodeDigits_lt_pow`.
3. `dense_large_regime_complete`: for any everywhere-`(1/q)`-dense normalized graph `G` with
   `7 * q * s ≤ n` (`s = Nat.sqrt k + 1`), every `k`-edge `UCED` solution has clique size
   `c > 6 * s`, `d = n / c < 2 * q`, high-degree set `L = {v | deg(v) ≥ c - 1 + s}` of size
   `|L| < 2 * s`, and on `W = V \ L` two vertices belong to the same solution clique iff
   `u = v ∨ |N_W(u) ∩ N_W(v)| ≥ 2 * s`. Hence `checkLargeCandidate` recovers the exact solution
   within `(2 * q) ^ (2 * s)` assignments to `L`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity SimpleGraph Finset

/-! ### Section 1: Vertex Coloring Verifier for Normalized Graphs -/

/-- Verify whether `cols` (a list of length `n = G.vertices.length`) defines a spanning
`c`-uniform cluster subgraph of `G` with at most `k` deleted edges (assuming
`G.vertices = List.range n`). -/
@[expose] def checkColoringList (G : Graph) (k : ℕ) (cols : List ℕ) : Bool :=
  let n := G.vertices.length
  if n == 0 then true
  else
    let c0 := cols.getD 0 0
    let c := ((List.range n).filter fun i => cols.getD i 0 == c0).length
    (cols.length == n) && decide (1 ≤ c) && decide (c ∣ n) &&
    ((List.range n).all fun i =>
      ((List.range n).filter fun j => cols.getD j 0 == cols.getD i 0).length == c) &&
    ((List.range n).all fun i =>
      (List.range n).all fun j =>
        (i == j) || (cols.getD i 0 != cols.getD j 0) || G.adjBool i j) &&
    decide (edgeCountNat G - (n / c) * (c * (c - 1) / 2) ≤ k)

theorem checkColoringList_def (G : Graph) (k : ℕ) (cols : List ℕ) :
    checkColoringList G k cols =
      let n := G.vertices.length
      if n == 0 then true
      else
        let c0 := cols.getD 0 0
        let c := ((List.range n).filter fun i => cols.getD i 0 == c0).length
        (cols.length == n) && decide (1 ≤ c) && decide (c ∣ n) &&
        ((List.range n).all fun i =>
          ((List.range n).filter fun j => cols.getD j 0 == cols.getD i 0).length == c) &&
        ((List.range n).all fun i =>
          (List.range n).all fun j =>
            (i == j) || (cols.getD i 0 != cols.getD j 0) || G.adjBool i j) &&
        decide (edgeCountNat G - (n / c) * (c * (c - 1) / 2) ≤ k) := rfl

private theorem uniformCluster_edgeCard_of_regular {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {c : ℕ}
    (hdeg : ∀ v : V, H.degree v + 1 = c) :
    2 * H.edgeFinset.card = Fintype.card V * (c - 1) := by
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hval : ∀ v : V, H.degree v = c - 1 := fun v => by have := hdeg v; omega
  simp_rw [hval, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

private theorem half_prod_eq_div {n c : ℕ} (hc : 1 ≤ c) (hdvd : c ∣ n) {m : ℕ}
    (h2m : 2 * m = n * (c - 1)) :
    m = (n / c) * (c * (c - 1) / 2) := by
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : n / c = q := by rw [hq, Nat.mul_div_right _ (by omega)]
  have heven : 2 ∣ c * (c - 1) := (Nat.even_mul_pred_self c).two_dvd
  obtain ⟨t, ht⟩ := heven
  rw [hdiv, ht, Nat.mul_div_right _ (by omega)]
  have h2 : 2 * m = 2 * (q * t) := by
    have h3 : n * (c - 1) = q * (c * (c - 1)) := by rw [hq]; ring
    rw [h2m, h3, ht]; ring
  omega

/-- Soundness of `checkColoringList` on any graph with `G.vertices = List.range n`. -/
theorem checkColoringList_sound {G : Graph} {n k : ℕ} {cols : List ℕ}
    (hV : G.vertices = List.range n) (hok : checkColoringList G k cols = true) :
    HasUCEDSolution G.induced k := by
  classical
  have hnd : G.vertices.Nodup := by rw [hV]; exact List.nodup_range
  have hlenV : G.vertices.length = n := by rw [hV, List.length_range]
  unfold checkColoringList at hok
  rw [hlenV] at hok
  by_cases hn0 : n = 0
  · refine ⟨∅, by simp, by simp, ?_⟩
    rw [isUniformClusterGraph_iff_cluster_and_regular]
    have hempty : ∀ u : {v // v ∈ G.vertices}, False := fun u => by
      have hu : u.1 ∈ List.range n := hV ▸ u.2
      rw [hn0] at hu
      exact List.not_mem_nil hu
    exact ⟨isClusterGraph_iff_adj_trans.mpr fun u => (hempty u).elim, fun u => (hempty u).elim⟩
  · have hbeq : ¬ ((n == 0) = true) := by simp [hn0]
    rw [ite_eq_right hbeq] at hok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, bne_iff_ne, Graph.adjBool_eq_true_iff] at hok
    rcases hok with ⟨⟨⟨⟨⟨hclen, hc1⟩, hcdvd⟩, hsizes⟩, hadj⟩, hcost⟩
    set c := ((List.range n).filter fun i => cols.getD i 0 == cols.getD 0 0).length
    let H : SimpleGraph {v // v ∈ G.vertices} :=
      { Adj := fun u v => u ≠ v ∧ cols.getD u.1 0 = cols.getD v.1 0
        symm := ⟨fun _ _ ⟨hne, heq⟩ => ⟨hne.symm, heq.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩ }
    have hHle : H ≤ G.induced := by
      intro u v ⟨hne, heq⟩
      have hu : u.1 < n := List.mem_range.mp (hV ▸ u.2)
      have hv : v.1 < n := List.mem_range.mp (hV ▸ v.2)
      have hne' : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
      rcases hadj u.1 hu v.1 hv with (h1 | h2) | h3
      · exact absurd h1 hne'
      · exact absurd heq h2
      · exact h3
    have hdegH : ∀ u : {v // v ∈ G.vertices}, H.degree u + 1 = c := by
      intro u
      have hu : u.1 < n := List.mem_range.mp (hV ▸ u.2)
      have hsize_u : ((List.range n).filter fun j => cols.getD j 0 == cols.getD u.1 0).length = c :=
        hsizes u.1 hu
      have hcard_eq : (insert u (H.neighborFinset u)).card = c := by
        rw [← hsize_u, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          rw [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
          refine ⟨List.mem_range.mp (hV ▸ x.2), ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · rfl
          · exact ((SimpleGraph.mem_neighborFinset H u x).mp hx').2.symm
        · intro a _ b _ h; exact Subtype.ext h
        · intro j hj
          rw [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hj
          refine ⟨⟨j, hV ▸ List.mem_range.mpr hj.1⟩, ?_, rfl⟩
          by_cases hju : j = u.1
          · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hju))
          · refine Finset.mem_insert.mpr (Or.inr ?_)
            rw [SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => hju (congrArg Subtype.val h).symm, hj.2.symm⟩
      rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]
        at hcard_eq
      exact hcard_eq
    have huni : IsUniformClusterGraph H := by
      rw [isUniformClusterGraph_iff_cluster_and_regular]
      refine ⟨isClusterGraph_iff_adj_trans.mpr fun x y z hxz ⟨_, hxy⟩ ⟨_, hyz⟩ =>
        ⟨hxz, hxy.trans hyz⟩, fun u v => by have := hdegH u; have := hdegH v; omega⟩
    have hcardV : Fintype.card {v // v ∈ G.vertices} = n := by
      rw [card_vertices_eq_length hnd, hlenV]
    have h2H := uniformCluster_edgeCard_of_regular hdegH
    rw [hcardV] at h2H
    have hHcard : H.edgeFinset.card = (n / c) * (c * (c - 1) / 2) :=
      half_prod_eq_div hc1 hcdvd h2H
    have hHsub : H.edgeFinset ⊆ G.induced.edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ u v => exact G.induced.mem_edgeFinset.mpr (hHle (H.mem_edgeFinset.mp he))
    let F : Finset (Sym2 {v // v ∈ G.vertices}) := G.induced.edgeFinset \ H.edgeFinset
    refine ⟨F, fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1, ?_, ?_⟩
    · have hm := edgeCountNat_eq_card_edgeFinset hnd
      have hsdiff := Finset.card_sdiff_add_card_eq_card hHsub
      rw [← hm, hHcard] at hsdiff
      change (G.induced.edgeFinset \ H.edgeFinset).card ≤ k
      omega
    · have hdel : G.induced.deleteEdges (F : Set (Sym2 {v // v ∈ G.vertices})) = H := by
        ext u v
        simp only [SimpleGraph.deleteEdges_adj, F, Finset.coe_sdiff, Set.mem_sdiff,
          Finset.mem_coe, SimpleGraph.mem_edgeFinset]
        exact ⟨fun ⟨hG, hnot⟩ => by by_contra hH; exact hnot ⟨hG, hH⟩,
          fun hH => ⟨hHle hH, fun ⟨_, h⟩ => h hH⟩⟩
      rwa [hdel]

/-- Completeness of `checkColoringList` on any normalized graph `G` with
`G.vertices = List.range n`. -/
theorem hasUCEDSolution_exists_coloring {G : Graph} {n k : ℕ}
    (hV : G.vertices = List.range n) (hsol : HasUCEDSolution G.induced k) :
    ∃ cols : List ℕ, cols.length = n ∧ (∀ x ∈ cols, x < n) ∧
      checkColoringList G k cols = true := by
  classical
  have hnd : G.vertices.Nodup := by rw [hV]; exact List.nodup_range
  have hlenV : G.vertices.length = n := by rw [hV, List.length_range]
  by_cases hn0 : n = 0
  · refine ⟨[], by simp [hn0], fun _ h => absurd h List.not_mem_nil, ?_⟩
    simp [checkColoringList, hlenV, hn0]
  · rcases hsol with ⟨F, hFsub, hFcard, huni⟩
    let H := G.induced.deleteEdges (F : Set (Sym2 {v // v ∈ G.vertices}))
    have hHle : H ≤ G.induced := fun _ _ h => (SimpleGraph.deleteEdges_adj.mp h).1
    have hcl_reg := isUniformClusterGraph_iff_cluster_and_regular.mp huni
    have htrans := isClusterGraph_iff_adj_trans.mp hcl_reg.1
    have h0mem : 0 ∈ G.vertices := hV ▸ List.mem_range.mpr (by omega)
    let v0 : {v // v ∈ G.vertices} := ⟨0, h0mem⟩
    let c := H.degree v0 + 1
    have hc1 : 1 ≤ c := by omega
    have hdegH : ∀ v : {w // w ∈ G.vertices}, H.degree v + 1 = c := fun v => by
      dsimp only [c]; rw [hcl_reg.2 v v0]
    let cliqueOf : {v // v ∈ G.vertices} → Finset ℕ := fun u =>
      (insert u (H.neighborFinset u)).image Subtype.val
    have hclq_ne : ∀ u, (cliqueOf u).Nonempty := fun u =>
      ⟨u.1, Finset.mem_image.mpr ⟨u, Finset.mem_insert_self _ _, rfl⟩⟩
    let colOf : ℕ → ℕ := fun i =>
      if hi : i < n then (cliqueOf ⟨i, hV ▸ List.mem_range.mpr hi⟩).min' (hclq_ne _) else 0
    let cols : List ℕ := (List.range n).map colOf
    have hgetD : ∀ i, i < n → cols.getD i 0 = colOf i := by
      intro i hi
      simp [cols, List.getD_eq_getElem?_getD, hi]
    have hcol_lt : ∀ i, i < n → colOf i < n := by
      intro i hi
      dsimp only [colOf]
      rw [dite_eq_left hi]
      have hmem := Finset.min'_mem (cliqueOf ⟨i, hV ▸ List.mem_range.mpr hi⟩) (hclq_ne _)
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hmem
      rw [← hw]
      exact List.mem_range.mp (hV ▸ w.2)
    have hclq_eq : ∀ u v : {w // w ∈ G.vertices},
        (u = v ∨ H.Adj u v) → cliqueOf u = cliqueOf v := by
      intro u v huv
      dsimp only [cliqueOf]
      congr 1
      ext x
      simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      rcases huv with rfl | huv
      · exact Iff.rfl
      · constructor
        · rintro (rfl | hux)
          · exact Or.inr huv.symm
          · by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr (htrans v u x (Ne.symm hxv) huv.symm hux)
        · rintro (rfl | hvx)
          · exact Or.inr huv
          · by_cases hxu : x = u
            · exact Or.inl hxu
            · exact Or.inr (htrans u v x (Ne.symm hxu) huv hvx)
    have hcol_iff : ∀ u v : {w // w ∈ G.vertices},
        colOf u.1 = colOf v.1 ↔ (u = v ∨ H.Adj u v) := by
      intro u v
      have hu : u.1 < n := List.mem_range.mp (hV ▸ u.2)
      have hv : v.1 < n := List.mem_range.mp (hV ▸ v.2)
      constructor
      · intro heq
        dsimp only [colOf] at heq
        rw [dite_eq_left hu, dite_eq_left hv] at heq
        set m := (cliqueOf u).min' (hclq_ne u)
        have hm_u : m ∈ cliqueOf u := Finset.min'_mem _ _
        have hm_v : m ∈ cliqueOf v := heq ▸ Finset.min'_mem _ _
        obtain ⟨wu, hwu, hwu_val⟩ := Finset.mem_image.mp hm_u
        obtain ⟨wv, hwv, hwv_val⟩ := Finset.mem_image.mp hm_v
        have hweq : wu = wv := Subtype.ext (hwu_val.trans hwv_val.symm)
        subst hweq
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hwu hwv
        rcases hwu with rfl | huw <;> rcases hwv with rfl | hvw
        · exact Or.inl rfl
        · exact Or.inr hvw.symm
        · exact Or.inr huw
        · by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr (htrans u wu v huv huw hvw.symm)
      · intro huv
        dsimp only [colOf]
        rw [dite_eq_left hu, dite_eq_left hv]
        have heq := hclq_eq u v huv
        simp_rw [heq]
    refine ⟨cols, by simp [cols], ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact hcol_lt i (List.mem_range.mp hi)
    · have hclass_len : ∀ i, i < n →
          ((List.range n).filter fun j => cols.getD j 0 == cols.getD i 0).length = c := by
        intro i hi
        let u : {w // w ∈ G.vertices} := ⟨i, hV ▸ List.mem_range.mpr hi⟩
        have hcard_u : (insert u (H.neighborFinset u)).card = c := by
          rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]
          exact hdegH u
        rw [← hcard_u, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine (Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_).symm
        · intro x hx
          have hx_lt : x.1 < n := List.mem_range.mp (hV ▸ x.2)
          rw [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
            hgetD x.1 hx_lt, hgetD i hi]
          refine ⟨hx_lt, (hcol_iff x u).mpr ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr ((SimpleGraph.mem_neighborFinset H u x).mp hx').symm
        · intro a _ b _ h; exact Subtype.ext h
        · intro j hj
          rw [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hj
          rw [hgetD j hj.1, hgetD i hi] at hj
          let w : {w // w ∈ G.vertices} := ⟨j, hV ▸ List.mem_range.mpr hj.1⟩
          refine ⟨w, ?_, rfl⟩
          rcases (hcol_iff w u).mp hj.2 with hwu | hwu
          · exact Finset.mem_insert.mpr (Or.inl hwu)
          · exact Finset.mem_insert.mpr
              (Or.inr ((SimpleGraph.mem_neighborFinset H u w).mpr hwu.symm))
      have hc0_eq : ((List.range n).filter fun i => cols.getD i 0 == cols.getD 0 0).length = c :=
        hclass_len 0 (by omega)
      have hcardV : Fintype.card {v // v ∈ G.vertices} = n := by
        rw [card_vertices_eq_length hnd, hlenV]
      have hdvd : c ∣ n := by
        have hspan : HasSpanningUniformCluster G.induced c := by
          refine ⟨H, hHle, huni, fun v => ?_⟩
          refine ⟨insert v (H.neighborFinset v), Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree]
            exact hdegH v
          · intro x hx y hy hxy
            simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx hy
            rcases hx with rfl | hxv <;> rcases hy with rfl | hyv
            · exact absurd rfl hxy
            · exact hyv
            · exact hxv.symm
            · exact htrans x v y hxy hxv.symm hyv
          · intro x hx y hxy
            simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx ⊢
            rcases hx with rfl | hxv
            · exact Or.inr hxy
            · by_cases hyv : y = v
              · exact Or.inl hyv
              · exact Or.inr (htrans v x y (Ne.symm hyv) hxv hxy)
        rw [← hcardV]
        exact hasSpanningUniformCluster_dvd hspan
      have h2H := uniformCluster_edgeCard_of_regular hdegH
      rw [hcardV] at h2H
      have hHcard : H.edgeFinset.card = (n / c) * (c * (c - 1) / 2) :=
        half_prod_eq_div hc1 hdvd h2H
      have hcost : edgeCountNat G - (n / c) * (c * (c - 1) / 2) ≤ k := by
        have hm := edgeCountNat_eq_card_edgeFinset hnd
        have hFdisj : Disjoint F H.edgeFinset := by
          rw [Finset.disjoint_left]; intro e he1 he2
          induction e using Sym2.ind with
          | _ u v =>
            exact (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.mem_edgeFinset.mp he2)).2 he1
        have hFunion : F ∪ H.edgeFinset = G.induced.edgeFinset := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, H,
              SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe]
            exact ⟨fun h => h.elim (fun h1 => hFsub h1) (fun h2 => h2.1),
              fun hG => if hF : s(u, v) ∈ F then Or.inl hF else Or.inr ⟨hG, hF⟩⟩
        have htot := Finset.card_union_of_disjoint hFdisj
        rw [hFunion, ← hm, hHcard] at htot
        omega
      unfold checkColoringList
      rw [hlenV]
      have hbeq : ¬ ((n == 0) = true) := by simp [hn0]
      rw [ite_eq_right hbeq]
      simp only [hc0_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, Bool.or_eq_true, bne_iff_ne, Graph.adjBool_eq_true_iff]
      refine ⟨⟨⟨⟨⟨by simp [cols], hc1⟩, hdvd⟩, fun i hi => hclass_len i hi⟩, ?_⟩, hcost⟩
      intro i hi j hj
      by_cases hij : i = j
      · exact Or.inl (Or.inl hij)
      · by_cases hceq : cols.getD i 0 = cols.getD j 0
        · right
          rw [hgetD i hi, hgetD j hj] at hceq
          rcases (hcol_iff ⟨i, hV ▸ List.mem_range.mpr hi⟩ ⟨j, hV ▸ List.mem_range.mpr hj⟩).mp
              hceq with heq | hadj
          · exact absurd (congrArg Subtype.val heq) hij
          · exact hHle hadj
        · exact Or.inl (Or.inr hceq)

/-! ### Section 2: Base-`b` Digit Encoding and Decoding -/

/-- One step of base-`b` digit decoding: `(q, acc) ↦ (q / b, (q % b) :: acc)`. -/
@[expose] def decodeDigitsStep (b : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  (st.1 / b, (st.1 % b) :: st.2)

theorem decodeDigitsStep_def (b : ℕ) (st : ℕ × List ℕ) :
    decodeDigitsStep b st = (st.1 / b, (st.1 % b) :: st.2) := rfl

/-- Decode `len` base-`b` digits from `idx` (most-significant digit first). -/
@[expose] def decodeDigits (b len idx : ℕ) : List ℕ :=
  ((decodeDigitsStep b)^[len] (idx, [])).2

/-- Encode a list of base-`b` digits (most-significant digit first) into a natural number. -/
@[expose] def encodeDigits (b : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => acc * b + d) 0

private theorem decodeDigitsStep_encodeDigits (b : ℕ) (hb : 1 ≤ b) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < b) (acc : List ℕ) :
    (decodeDigitsStep b)^[ds.length] (encodeDigits b ds, acc) = (0, ds ++ acc) := by
  induction ds using List.reverseRecOn generalizing acc with
  | nil => simp [encodeDigits]
  | append_singleton init d ih =>
    have hinit : ∀ x ∈ init, x < b := fun x hx => hds x (List.mem_append_left _ hx)
    have hd : d < b := hds d (List.mem_append_right _ (List.mem_singleton_self d))
    have henc : encodeDigits b (init ++ [d]) = encodeDigits b init * b + d := by
      simp [encodeDigits]
    have hdiv : (encodeDigits b init * b + d) / b = encodeDigits b init := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd, add_zero]
    have hmod : (encodeDigits b init * b + d) % b = d := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
    rw [List.length_append, List.length_singleton, Function.iterate_succ_apply, henc]
    change (decodeDigitsStep b)^[init.length]
      ((encodeDigits b init * b + d) / b, ((encodeDigits b init * b + d) % b) :: acc) =
      (0, (init ++ [d]) ++ acc)
    rw [hdiv, hmod, ih hinit (d :: acc)]
    simp [List.append_assoc]

theorem decodeDigits_encodeDigits {b : ℕ} (hb : 1 ≤ b) {ds : List ℕ} (hds : ∀ d ∈ ds, d < b) :
    decodeDigits b ds.length (encodeDigits b ds) = ds := by
  unfold decodeDigits
  rw [decodeDigitsStep_encodeDigits b hb ds hds [], List.append_nil]

theorem encodeDigits_lt_pow {b : ℕ} {ds : List ℕ} (hds : ∀ d ∈ ds, d < b) :
    encodeDigits b ds < b ^ ds.length := by
  induction ds using List.reverseRecOn with
  | nil => simp [encodeDigits]
  | append_singleton init d ih =>
    have hinit : ∀ x ∈ init, x < b := fun x hx => hds x (List.mem_append_left _ hx)
    have hd : d < b := hds d (List.mem_append_right _ (List.mem_singleton_self d))
    have hlt := ih hinit
    have henc : encodeDigits b (init ++ [d]) = encodeDigits b init * b + d := by
      simp [encodeDigits]
    rw [henc, List.length_append, List.length_singleton, pow_succ]
    have hmul : encodeDigits b init * b + b ≤ b ^ init.length * b := by
      have : encodeDigits b init + 1 ≤ b ^ init.length := hlt
      calc encodeDigits b init * b + b = (encodeDigits b init + 1) * b := by ring
        _ ≤ b ^ init.length * b := Nat.mul_le_mul_right b this
    omega

/-! ### Section 3: Deterministic Common-Neighbor Recovery for Large Dense Graphs -/

/-- Low-degree vertices `W = {v ∈ V | deg(v) < c - 1 + s}`. -/
@[expose] def denseLowVerts (G : Graph) (c s : ℕ) : List ℕ :=
  G.vertices.filter fun v => decide (degreeNat G v < c - 1 + s)

/-- High-degree vertices `L = {v ∈ V | deg(v) ≥ c - 1 + s}`. -/
@[expose] def denseHighVerts (G : Graph) (c s : ℕ) : List ℕ :=
  G.vertices.filter fun v => decide (c - 1 + s ≤ degreeNat G v)

/-- Common-neighbor equivalence test on `W`: `u = v ∨ |N_W(u) ∩ N_W(v)| ≥ 2 * s`. -/
@[expose] def denseSameClique (G : Graph) (W : List ℕ) (s u v : ℕ) : Bool :=
  (u == v) || decide (2 * s ≤ (W.filter fun w => G.adjBool u w && G.adjBool v w).length)

/-- Canonical minimum representatives of the `denseSameClique` classes on `W`. -/
@[expose] def denseReps (G : Graph) (W : List ℕ) (s : ℕ) : List ℕ :=
  W.filter fun u => W.all fun w => !denseSameClique G W s u w || decide (u ≤ w)

/-- First index `i < L.length` with `p L[i] = true` (or `0` if none). -/
@[expose] def listIndexOf (L : List ℕ) (p : ℕ → Bool) : ℕ :=
  ((List.range L.length).filter fun i => p (L.getD i 0)).headD 0

/-- Candidate vertex coloring in the large regime built from common-neighbor classes on `W` and
base-`d` assignment `idx` on `L`. -/
@[expose] def buildLargeColoring (G : Graph) (c s idx : ℕ) : List ℕ :=
  let n := G.vertices.length
  let d := n / c
  let W := denseLowVerts G c s
  let L := denseHighVerts G c s
  let reps := denseReps G W s
  let gDigits := decodeDigits d L.length idx
  (List.range n).map fun v =>
    if degreeNat G v < c - 1 + s then
      listIndexOf reps (fun r => denseSameClique G W s r v)
    else
      gDigits.getD (listIndexOf L (fun u => u == v)) 0

theorem buildLargeColoring_def (G : Graph) (c s idx : ℕ) :
    buildLargeColoring G c s idx =
      (let n := G.vertices.length
       let d := n / c
       let W := denseLowVerts G c s
       let L := denseHighVerts G c s
       let reps := denseReps G W s
       let gDigits := decodeDigits d L.length idx
       (List.range n).map fun v =>
         if degreeNat G v < c - 1 + s then
           listIndexOf reps (fun r => denseSameClique G W s r v)
         else
           gDigits.getD (listIndexOf L (fun u => u == v)) 0) := rfl

/-- Large-regime candidate test for clique size `c` and assignment index `idx`. -/
@[expose] def checkLargeCandidate (G : Graph) (k c s idx : ℕ) : Bool :=
  let n := G.vertices.length
  decide (1 ≤ c) && decide (c ∣ n) && checkColoringList G k (buildLargeColoring G c s idx)

theorem checkLargeCandidate_sound {G : Graph} {n k c s idx : ℕ}
    (hV : G.vertices = List.range n) (hok : checkLargeCandidate G k c s idx = true) :
    HasUCEDSolution G.induced k := by
  unfold checkLargeCandidate at hok
  simp only [Bool.and_eq_true] at hok
  exact checkColoringList_sound hV hok.2

private theorem listIndexOf_eq_of_unique {L : List ℕ} {p : ℕ → Bool} {i : ℕ}
    (hi : i < L.length) (hpi : p (L.getD i 0) = true)
    (huniq : ∀ j, j < L.length → p (L.getD j 0) = true → j = i) :
    listIndexOf L p = i := by
  unfold listIndexOf
  have hmem : i ∈ (List.range L.length).filter (fun j => p (L.getD j 0)) := by
    simp only [List.mem_filter, List.mem_range]; exact ⟨hi, hpi⟩
  cases h : (List.range L.length).filter (fun j => p (L.getD j 0)) with
  | nil => rw [h] at hmem; exact absurd hmem List.not_mem_nil
  | cons a rest =>
    have ha : a ∈ (List.range L.length).filter (fun j => p (L.getD j 0)) := by
      rw [h]; exact List.mem_cons_self ..
    simp only [List.mem_filter, List.mem_range] at ha
    simp only [List.headD_cons]
    exact huniq a ha.1 ha.2

private theorem sum_degree_sdiff_eq_twice_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : Finset (Sym2 V)}
    (hFsub : (F : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∑ v : V, (G.degree v - (G.deleteEdges (F : Set (Sym2 V))).degree v) = 2 * F.card := by
  classical
  let H := G.deleteEdges (F : Set (Sym2 V))
  have hle : ∀ v : V, H.degree v ≤ G.degree v := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun w hw => (SimpleGraph.mem_neighborFinset G v w).mpr
      (SimpleGraph.deleteEdges_adj.mp ((SimpleGraph.mem_neighborFinset H v w).mp hw)).1
  have hadd : ∑ v : V, (G.degree v - H.degree v) + ∑ v : V, H.degree v = ∑ v : V, G.degree v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (hle v)
  have hG := G.sum_degrees_eq_twice_card_edges
  have hH := H.sum_degrees_eq_twice_card_edges
  have hdisj : Disjoint F H.edgeFinset := by
    rw [Finset.disjoint_left]; intro e he1 he2
    induction e using Sym2.ind with
    | _ u v =>
      exact (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.mem_edgeFinset.mp he2)).2 he1
  have hunion : F ∪ H.edgeFinset = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, H,
        SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun h => h.elim (fun h1 => hFsub h1) (fun h2 => h2.1),
        fun hG' => if hF : s(u, v) ∈ F then Or.inl hF else Or.inr ⟨hG', hF⟩⟩
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion] at htot
  rw [hG, hH] at hadd
  have hres : ∑ v : V, (G.degree v - H.degree v) = 2 * F.card := by omega
  convert hres

/-- **Large-regime common-neighbor recovery (`arXiv:2404.10023`, §5.4)**:
If `G` is a normalized everywhere-`(1/q)`-dense graph with `7 * q * s ≤ n` (`s = Nat.sqrt k + 1`)
and `HasUCEDSolution G.induced k`, then there exist `c ∈ [1, n]` and `idx < (2 * q) ^ (2 * s)`
such that `checkLargeCandidate G k c s idx = true`. -/
theorem dense_large_regime_complete {G : Graph} {n k q : ℕ}
    (hV : G.vertices = List.range n) (hq : 1 ≤ q)
    (hdense : ∀ v : {w // w ∈ G.vertices}, n ≤ q * G.induced.degree v)
    (hlarge : 7 * q * (Nat.sqrt k + 1) ≤ n)
    (hsol : HasUCEDSolution G.induced k) :
    ∃ c idx : ℕ, 1 ≤ c ∧ c ≤ n ∧ idx < (2 * q) ^ (2 * (Nat.sqrt k + 1)) ∧
      checkLargeCandidate G k c (Nat.sqrt k + 1) idx = true := by
  classical
  set s := Nat.sqrt k + 1
  have hs1 : 1 ≤ s := by omega
  have hks : k < s * s := by
    have := Nat.lt_succ_sqrt k
    dsimp only [s]; nlinarith
  have hnd : G.vertices.Nodup := by rw [hV]; exact List.nodup_range
  have hlenV : G.vertices.length = n := by rw [hV, List.length_range]
  have hcardV : Fintype.card {w // w ∈ G.vertices} = n := by
    rw [card_vertices_eq_length hnd, hlenV]
  have hn_pos : 0 < n := by
    have : 7 * 1 * 1 ≤ 7 * q * s := by nlinarith
    omega
  rcases hsol with ⟨F, hFsub, hFcard, huni⟩
  let H := G.induced.deleteEdges (F : Set (Sym2 {w // w ∈ G.vertices}))
  have hHle : H ≤ G.induced := fun _ _ h => (SimpleGraph.deleteEdges_adj.mp h).1
  have hcl_reg := isUniformClusterGraph_iff_cluster_and_regular.mp huni
  have htrans := isClusterGraph_iff_adj_trans.mp hcl_reg.1
  let v0 : {w // w ∈ G.vertices} := ⟨0, hV ▸ List.mem_range.mpr hn_pos⟩
  let c := H.degree v0 + 1
  have hc1 : 1 ≤ c := by omega
  have hdegH : ∀ v : {w // w ∈ G.vertices}, H.degree v = c - 1 := fun v => by
    change (G.induced.deleteEdges (F : Set _)).degree v =
      (G.induced.deleteEdges (F : Set _)).degree v0 + 1 - 1
    rw [hcl_reg.2 v v0]
    omega
  have hsumF : ∑ v : {w // w ∈ G.vertices}, (G.induced.degree v - H.degree v) = 2 * F.card :=
    sum_degree_sdiff_eq_twice_card hFsub
  -- Step 1: Prove `n < q * (c + s)`, hence `6 * s < c` and `d = n / c < 2 * q`.
  have hn_lt_qcs : n < q * (c + s) := by
    by_contra hge
    push Not at hge
    have hdv : ∀ v : {w // w ∈ G.vertices}, s ≤ G.induced.degree v - H.degree v := by
      intro v
      have hdv1 := hdense v
      have hdv2 := hdegH v
      have hmul : q * s ≤ q * (G.induced.degree v - H.degree v) := by
        have hle : H.degree v ≤ G.induced.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun w hw => (SimpleGraph.mem_neighborFinset G.induced v w).mpr
            (hHle ((SimpleGraph.mem_neighborFinset H v w).mp hw))
        rw [Nat.mul_sub_left_distrib, hdv2]
        have : q * (c - 1) + q * s ≤ q * (c + s) := by
          have : c - 1 + s ≤ c + s := by omega
          nlinarith
        omega
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hsum_ge : n * s ≤ ∑ v : {w // w ∈ G.vertices}, (G.induced.degree v - H.degree v) := by
      calc n * s = ∑ _v : {w // w ∈ G.vertices}, s := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardV]
        _ ≤ ∑ v : {w // w ∈ G.vertices}, (G.induced.degree v - H.degree v) :=
            Finset.sum_le_sum fun v _ => hdv v
    have h7 : 7 * (s * s) ≤ n * s := by
      have : 7 * s ≤ 7 * q * s := by nlinarith
      nlinarith
    rw [hsumF] at hsum_ge
    nlinarith
  have hc_gt : 6 * s < c := by
    have h1 : q * (7 * s) < q * (c + s) := by nlinarith
    have h2 : 7 * s < c + s := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hdvd : c ∣ n := by
    have hspan : HasSpanningUniformCluster G.induced c := by
      refine ⟨H, hHle, huni, fun v => ?_⟩
      refine ⟨insert v (H.neighborFinset v), Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree,
          hdegH v]; omega
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx hy
        rcases hx with rfl | hxv <;> rcases hy with rfl | hyv
        · exact absurd rfl hxy
        · exact hyv
        · exact hxv.symm
        · exact htrans x v y hxy hxv.symm hyv
      · intro x hx y hxy
        simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx ⊢
        rcases hx with rfl | hxv
        · exact Or.inr hxy
        · by_cases hyv : y = v
          · exact Or.inl hyv
          · exact Or.inr (htrans v x y (Ne.symm hyv) hxv hxy)
    rw [← hcardV]
    exact hasSpanningUniformCluster_dvd hspan
  have hcle : c ≤ n := Nat.le_of_dvd hn_pos hdvd
  set d := n / c
  have hdc : d * c = n := Nat.div_mul_cancel hdvd
  have hd1 : 1 ≤ d := by
    by_contra h0
    push Not at h0
    have hd0 : d = 0 := Nat.lt_one_iff.mp h0
    rw [hd0, zero_mul] at hdc
    omega
  have hd_lt : d < 2 * q := by
    have h1 : d * c < q * (c + s) := by omega
    have h2 : q * (c + s) < (2 * q) * c := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right (lt_trans h1 h2)
  -- Step 2: Size of `L = denseHighVerts G c s` is `< 2 * s`.
  set W := denseLowVerts G c s
  set L := denseHighVerts G c s
  let Lset : Finset {w // w ∈ G.vertices} :=
    Finset.univ.filter fun v => c - 1 + s ≤ G.induced.degree v
  have hdegNat : ∀ v : {w // w ∈ G.vertices}, degreeNat G v.1 = G.induced.degree v :=
    fun v => degreeNat_eq_degree G v
  have hLcard_eq : L.length = Lset.card := by
    change (G.vertices.filter fun v => decide (c - 1 + s ≤ degreeNat G v)).length = Lset.card
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    refine (Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_).symm
    · intro v hv
      simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨v.2, (hdegNat v).symm ▸ hv⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro u hu
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
      exact ⟨⟨u, hu.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdegNat ⟨u, hu.1⟩) ▸ hu.2⟩, rfl⟩
  have hLlt : L.length < 2 * s := by
    have hsumL : Lset.card * s ≤ ∑ v ∈ Lset, (G.induced.degree v - H.degree v) := by
      calc Lset.card * s = ∑ _v ∈ Lset, s := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ Lset, (G.induced.degree v - H.degree v) := Finset.sum_le_sum fun v hv => by
            have h1 := (Finset.mem_filter.mp hv).2
            have h2 := hdegH v
            omega
    have hsub_sum : ∑ v ∈ Lset, (G.induced.degree v - H.degree v) ≤
        ∑ v : {w // w ∈ G.vertices}, (G.induced.degree v - H.degree v) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [hLcard_eq]
    have hmul : Lset.card * s < (2 * s) * s := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Step 3: Common-neighbor recovery on `W`.
  have hmemW : ∀ u : ℕ, u ∈ W ↔ ∃ hu : u ∈ G.vertices, G.induced.degree ⟨u, hu⟩ < c - 1 + s := by
    intro u
    simp only [W, denseLowVerts, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨hu, h⟩ => ⟨hu, (hdegNat ⟨u, hu⟩) ▸ h⟩,
      fun ⟨hu, h⟩ => ⟨hu, (hdegNat ⟨u, hu⟩).symm ▸ h⟩⟩
  have hrel_iff : ∀ u v : {w // w ∈ G.vertices},
      u.1 ∈ W → v.1 ∈ W →
      (denseSameClique G W s u.1 v.1 = true ↔ (u = v ∨ H.Adj u v)) := by
    intro u v huW hvW
    have hdu : G.induced.degree u < c - 1 + s := by
      obtain ⟨hu', h⟩ := (hmemW u.1).mp huW; exact h
    have hdv : G.induced.degree v < c - 1 + s := by
      obtain ⟨hv', h⟩ := (hmemW v.1).mp hvW; exact h
    have hcn_card : (W.filter fun w => G.adjBool u.1 w && G.adjBool v.1 w).length =
        (Finset.univ.filter fun w : {x // x ∈ G.vertices} =>
          w ∉ Lset ∧ G.induced.Adj u w ∧ G.induced.Adj v w).card := by
      change ((G.vertices.filter fun z => decide (degreeNat G z < c - 1 + s)).filter
        fun w => G.adjBool u.1 w && G.adjBool v.1 w).length = _
      rw [← List.toFinset_card_of_nodup ((hnd.filter _).filter _)]
      refine (Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_).symm
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Lset, not_le] at hw
        rw [List.mem_toFinset, List.mem_filter]
        refine ⟨(hmemW w.1).mpr ⟨w.2, hw.1⟩, ?_⟩
        simp only [Bool.and_eq_true, Graph.adjBool_eq_true_iff]
        exact ⟨hw.2.1, hw.2.2⟩
      · intro a _ b _ h; exact Subtype.ext h
      · intro w hw
        rw [List.mem_toFinset, List.mem_filter] at hw
        obtain ⟨hwV, hdw⟩ := (hmemW w).mp hw.1
        simp only [Bool.and_eq_true, Graph.adjBool_eq_true_iff] at hw
        refine ⟨⟨w, hwV⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Lset, not_le]
        exact ⟨hdw, hw.2.1, hw.2.2⟩
    unfold denseSameClique
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, hcn_card]
    constructor
    · rintro (huv | hge)
      · exact Or.inl (Subtype.ext huv)
      · by_cases huv : u = v
        · exact Or.inl huv
        · right
          by_contra hnotH
          let Cu := insert u (H.neighborFinset u)
          let Cv := insert v (H.neighborFinset v)
          have hdisjC : Disjoint Cu Cv := by
            rw [Finset.disjoint_left]; intro w hwu hwv
            simp only [Cu, Cv, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hwu hwv
            rcases hwu with rfl | huw <;> rcases hwv with rfl | hvw
            · exact huv rfl
            · exact hnotH hvw.symm
            · exact hnotH huw
            · exact hnotH (htrans u w v huv huw hvw.symm)
          have hout_u : (G.induced.neighborFinset u \ Cu).card < s := by
            have hsub : H.neighborFinset u ⊆ G.induced.neighborFinset u := fun w hw =>
              (SimpleGraph.mem_neighborFinset G.induced u w).mpr
                (hHle ((SimpleGraph.mem_neighborFinset H u w).mp hw))
            have hle1 : (G.induced.neighborFinset u \ Cu).card ≤
                (G.induced.neighborFinset u \ H.neighborFinset u).card :=
              Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _))
            have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
            rw [SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree, hdegH u] at hsdiff
            omega
          have hout_v : (G.induced.neighborFinset v \ Cv).card < s := by
            have hsub : H.neighborFinset v ⊆ G.induced.neighborFinset v := fun w hw =>
              (SimpleGraph.mem_neighborFinset G.induced v w).mpr
                (hHle ((SimpleGraph.mem_neighborFinset H v w).mp hw))
            have hle1 : (G.induced.neighborFinset v \ Cv).card ≤
                (G.induced.neighborFinset v \ H.neighborFinset v).card :=
              Finset.card_le_card (Finset.sdiff_subset_sdiff Subset.rfl (Finset.subset_insert _ _))
            have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
            rw [SimpleGraph.card_neighborFinset_eq_degree,
              SimpleGraph.card_neighborFinset_eq_degree, hdegH v] at hsdiff
            omega
          have hsub_union :
              (Finset.univ.filter fun w : {x // x ∈ G.vertices} =>
                w ∉ Lset ∧ G.induced.Adj u w ∧ G.induced.Adj v w) ⊆
              (G.induced.neighborFinset u \ Cu) ∪ (G.induced.neighborFinset v \ Cv) := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            by_cases hwu : w ∈ Cu
            · have hwv : w ∉ Cv := Finset.disjoint_left.mp hdisjC hwu
              exact Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G.induced v w).mpr hw.2.2,
                  hwv⟩)
            · exact Finset.mem_union_left _
                (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G.induced u w).mpr hw.2.1,
                  hwu⟩)
          have hle_tot := (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
          omega
    · rintro (rfl | huv)
      · exact Or.inl rfl
      · right
        let Cu := insert u (H.neighborFinset u)
        have hCu_card : Cu.card = c := by
          rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree,
            hdegH u]; omega
        have hsub : (Cu \ Lset) \ ({u, v} : Finset _) ⊆
            (Finset.univ.filter fun w : {x // x ∈ G.vertices} =>
              w ∉ Lset ∧ G.induced.Adj u w ∧ G.induced.Adj v w) := by
          intro w hw
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
          obtain ⟨⟨hwC, hwL⟩, hwu_ne, hwv_ne⟩ := hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hwL, ?_, ?_⟩
          · rcases Finset.mem_insert.mp hwC with rfl | huw
            · exact absurd rfl hwu_ne
            · exact hHle ((SimpleGraph.mem_neighborFinset H u w).mp huw)
          · rcases Finset.mem_insert.mp hwC with rfl | huw
            · exact absurd rfl hwu_ne
            · exact hHle (htrans v u w (Ne.symm hwv_ne) huv.symm
                ((SimpleGraph.mem_neighborFinset H u w).mp huw))
        have h1 : Cu.card - Lset.card ≤ (Cu \ Lset).card := by
          have := Finset.card_sdiff_add_card_inter Cu Lset
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Cu) (s₂ := Lset))
          omega
        have h2 : (Cu \ Lset).card - 2 ≤ ((Cu \ Lset) \ ({u, v} : Finset _)).card := by
          have := Finset.card_sdiff_add_card_inter (Cu \ Lset) ({u, v} : Finset _)
          have hpair : ({u, v} : Finset {w // w ∈ G.vertices}).card ≤ 2 := Finset.card_le_two
          have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Cu \ Lset) (s₂ := {u, v}))
          omega
        have h3 := Finset.card_le_card hsub
        omega
  -- Step 4: Canonical clique representatives `reps = denseReps G W s`.
  set reps := denseReps G W s
  have hreps_nodup : reps.Nodup := (hnd.filter _).filter _
  have hL_nodup : L.Nodup := hnd.filter _
  have hclq_low_nonempty : ∀ v : {w // w ∈ G.vertices},
      ∃ r : {w // w ∈ G.vertices}, r.1 ∈ W ∧ (r = v ∨ H.Adj r v) := by
    intro v
    let Cv := insert v (H.neighborFinset v)
    have hCv_card : Cv.card = c := by
      rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree,
        hdegH v]; omega
    have hdiff_pos : 0 < (Cv \ Lset).card := by
      have := Finset.card_sdiff_add_card_inter Cv Lset
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := Cv) (s₂ := Lset))
      omega
    obtain ⟨r, hr⟩ := Finset.card_pos.mp hdiff_pos
    obtain ⟨hrC, hrL⟩ := Finset.mem_sdiff.mp hr
    have hrW : r.1 ∈ W := (hmemW r.1).mpr ⟨r.2, by
      simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hrL; exact hrL⟩
    refine ⟨r, hrW, ?_⟩
    rcases Finset.mem_insert.mp hrC with rfl | hvr
    · exact Or.inl rfl
    · exact Or.inr ((SimpleGraph.mem_neighborFinset H v r).mp hvr).symm
  have hmem_reps : ∀ r : ℕ, r ∈ reps ↔
      ∃ hr : r ∈ G.vertices, r ∈ W ∧
        ∀ w : {x // x ∈ G.vertices}, w.1 ∈ W → (⟨r, hr⟩ = w ∨ H.Adj ⟨r, hr⟩ w) → r ≤ w.1 := by
    intro r
    simp only [reps, denseReps, List.mem_filter, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨hrW, hall⟩
      obtain ⟨hrV, _⟩ := (hmemW r).mp hrW
      refine ⟨hrV, hrW, fun w hwW hsame => ?_⟩
      rcases hall w.1 hwW with hfalse | hle
      · exfalso
        have htrue := (hrel_iff ⟨r, hrV⟩ w hrW hwW).mpr hsame
        rw [htrue] at hfalse; cases hfalse
      · exact hle
    · rintro ⟨hrV, hrW, hmin⟩
      refine ⟨hrW, fun w hwW => ?_⟩
      obtain ⟨hwV, _⟩ := (hmemW w).mp hwW
      by_cases hrel : denseSameClique G W s r w = true
      · exact Or.inr (hmin ⟨w, hwV⟩ hwW ((hrel_iff ⟨r, hrV⟩ ⟨w, hwV⟩ hrW hwW).mp hrel))
      · exact Or.inl (Bool.eq_false_iff.mpr hrel)
  have hex_uniq_rep : ∀ v : {w // w ∈ G.vertices},
      ∃! i : ℕ, i < reps.length ∧
        ∃ hr : reps.getD i 0 ∈ G.vertices,
          ⟨reps.getD i 0, hr⟩ = v ∨ H.Adj ⟨reps.getD i 0, hr⟩ v := by
    intro v
    let S : Finset ℕ := ((insert v (H.neighborFinset v)) \ Lset).image Subtype.val
    have hSne : S.Nonempty := by
      obtain ⟨r, hrW, hrv⟩ := hclq_low_nonempty v
      refine ⟨r.1, Finset.mem_image.mpr ⟨r, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩⟩
      · rcases hrv with rfl | hrv
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset H v r).mpr hrv.symm)
      · intro hrL
        have h1 : c - 1 + s ≤ G.induced.degree r := (Finset.mem_filter.mp hrL).2
        obtain ⟨hrV, h2⟩ := (hmemW r.1).mp hrW
        have h2' : G.induced.degree r < c - 1 + s := h2
        omega
    let m := S.min' hSne
    obtain ⟨rm, hrmS, hrm_val⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    obtain ⟨hrmC, hrmL⟩ := Finset.mem_sdiff.mp hrmS
    have hrmW : rm.1 ∈ W := (hmemW rm.1).mpr ⟨rm.2, by
      simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hrmL; exact hrmL⟩
    have hrm_rel : rm = v ∨ H.Adj rm v := by
      rcases Finset.mem_insert.mp hrmC with rfl | hvr
      · exact Or.inl rfl
      · exact Or.inr ((SimpleGraph.mem_neighborFinset H v rm).mp hvr).symm
    have hrm_in_reps : rm.1 ∈ reps := by
      refine (hmem_reps rm.1).mpr ⟨rm.2, hrmW, fun w hwW hrw => ?_⟩
      have hw_in_S : w.1 ∈ S := by
        refine Finset.mem_image.mpr ⟨w, Finset.mem_sdiff.mpr ⟨?_, ?_⟩, rfl⟩
        · have hwv : w = v ∨ H.Adj w v := by
            rcases hrm_rel with rfl | h1 <;> rcases hrw with rfl | h2
            · exact Or.inl rfl
            · exact Or.inr h2.symm
            · exact Or.inr h1
            · by_cases hwv' : w = v
              · exact Or.inl hwv'
              · exact Or.inr (htrans w rm v hwv' h2.symm h1)
          rcases hwv with rfl | hwv
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset H v w).mpr hwv.symm)
        · intro hwL
          have h1 : c - 1 + s ≤ G.induced.degree w := (Finset.mem_filter.mp hwL).2
          obtain ⟨_, h2⟩ := (hmemW w.1).mp hwW
          have h2' : G.induced.degree w < c - 1 + s := h2
          omega
      change rm.1 ≤ w.1
      rw [hrm_val]
      exact Finset.min'_le S w.1 hw_in_S
    obtain ⟨i, hi, hget_i⟩ := List.getElem_of_mem hrm_in_reps
    have hgetD_i : reps.getD i 0 = rm.1 := by
      simp [List.getD_eq_getElem?_getD, hi, hget_i]
    refine ⟨i, ⟨hi, hgetD_i ▸ rm.2, by
      have hsub : (⟨reps.getD i 0, hgetD_i ▸ rm.2⟩ : {w // w ∈ G.vertices}) = rm :=
        Subtype.ext hgetD_i
      rwa [hsub]⟩, ?_⟩
    rintro j ⟨hj, hrj, hrelj⟩
    have hgetD_j : reps.getD j 0 = reps[j] := by
      simp [List.getD_eq_getElem?_getD, hj]
    have hmem_j : reps.getD j 0 ∈ reps := hgetD_j ▸ List.getElem_mem hj
    obtain ⟨hrj', hrjW, hrjMin⟩ := (hmem_reps _).mp hmem_j
    let rj : {w // w ∈ G.vertices} := ⟨reps.getD j 0, hrj⟩
    have hrm_rj : rm = rj ∨ H.Adj rm rj := by
      rcases hrm_rel with rfl | h1 <;> rcases hrelj with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr h2.symm
      · exact Or.inr h1
      · by_cases heq : rm = rj
        · exact Or.inl heq
        · exact Or.inr (htrans rm v rj heq h1 h2.symm)
    have hle1 : rm.1 ≤ rj.1 := by
      obtain ⟨_, _, hrmMin⟩ := (hmem_reps rm.1).mp hrm_in_reps
      exact hrmMin rj hrjW hrm_rj
    have hle2 : rj.1 ≤ rm.1 :=
      hrjMin rm hrmW (hrm_rj.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm))
    have hval_eq : reps[j] = reps[i] := by
      have heq_val : rj.1 = rm.1 := le_antisymm hle2 hle1
      have : reps[j] = rj.1 := hgetD_j.symm
      rw [this, heq_val, ← hget_i]
    exact (List.Nodup.getElem_inj_iff hreps_nodup).mp hval_eq
  -- Compute `reps.length = d` by double counting vertices across the `reps.length` cliques!
  have hreps_len : reps.length = d := by
    let repIdx : {w // w ∈ G.vertices} → Fin reps.length := fun v =>
      ⟨Classical.choose (hex_uniq_rep v), (Classical.choose_spec (hex_uniq_rep v)).1.1⟩
    have hfiber : ∀ i : Fin reps.length,
        (Finset.univ.filter fun v : {w // w ∈ G.vertices} => repIdx v = i).card = c := by
      intro i
      have hgetD_i : reps.getD i.1 0 = reps[i.1] := by
        simp [List.getD_eq_getElem?_getD]
      obtain ⟨hriV, _, _⟩ := (hmem_reps (reps.getD i.1 0)).mp (hgetD_i ▸ List.getElem_mem i.2)
      let ri : {w // w ∈ G.vertices} := ⟨reps.getD i.1 0, hriV⟩
      have hset : (Finset.univ.filter fun v : {w // w ∈ G.vertices} => repIdx v = i) =
          insert ri (H.neighborFinset ri) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          SimpleGraph.mem_neighborFinset]
        constructor
        · intro h
          have hspec := (Classical.choose_spec (hex_uniq_rep v)).1.2
          have hci : Classical.choose (hex_uniq_rep v) = i.1 := congrArg Fin.val h
          obtain ⟨hrv, hrel⟩ := hspec
          have hrv_eq : (⟨reps.getD (Classical.choose (hex_uniq_rep v)) 0, hrv⟩ :
              {w // w ∈ G.vertices}) = ri :=
            Subtype.ext (congrArg (fun k => reps.getD k 0) hci)
          have hrel' : ri = v ∨ H.Adj ri v := by
            rcases hrel with h1 | h1
            · exact Or.inl (hrv_eq.symm.trans h1)
            · exact Or.inr (hrv_eq ▸ h1)
          exact hrel'.elim (fun e => Or.inl e.symm) (fun e => Or.inr e)
        · intro h
          apply Fin.ext
          have huniq := (Classical.choose_spec (hex_uniq_rep v)).2
          exact (huniq i.1 ⟨i.2, hriV, h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e)⟩).symm
      rw [hset, Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree,
        hdegH ri]
      omega
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := repIdx) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    rw [hcardV] at hsum
    have : reps.length * c = d * c := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  -- Step 5: Construct the assignment `gList` on `L` and encode it as `idx < (2 * q) ^ (2 * s)`.
  let repIdxNat : ℕ → ℕ := fun v =>
    if hv : v ∈ G.vertices then Classical.choose (hex_uniq_rep ⟨v, hv⟩) else 0
  have hrepIdx_lt : ∀ v ∈ G.vertices, repIdxNat v < d := by
    intro v hv
    dsimp only [repIdxNat]; rw [dite_eq_left hv, ← hreps_len]
    exact (Classical.choose_spec (hex_uniq_rep ⟨v, hv⟩)).1.1
  let gList : List ℕ := L.map repIdxNat
  have hgList_lt : ∀ x ∈ gList, x < d := by
    intro x hx
    obtain ⟨u, huL, rfl⟩ := List.mem_map.mp hx
    exact hrepIdx_lt u (List.mem_filter.mp huL).1
  let idx := encodeDigits d gList
  have hidx_lt : idx < (2 * q) ^ (2 * s) := by
    have h1 := encodeDigits_lt_pow hgList_lt
    have hlen_g : gList.length = L.length := List.length_map ..
    have h2 : d ^ gList.length ≤ (2 * q) ^ gList.length :=
      Nat.pow_le_pow_left (by omega) _
    have h3 : (2 * q) ^ gList.length ≤ (2 * q) ^ (2 * s) :=
      Nat.pow_le_pow_right (by omega) (by rw [hlen_g]; omega)
    exact lt_of_lt_of_le h1 (le_trans h2 h3)
  have hbuild_eq : buildLargeColoring G c s idx = (List.range n).map repIdxNat := by
    unfold buildLargeColoring
    dsimp only
    rw [hlenV]
    have hdec : decodeDigits d (denseHighVerts G c s).length idx = gList := by
      have hlen_g : gList.length = L.length := List.length_map ..
      change decodeDigits d L.length idx = gList
      rw [← hlen_g]
      exact decodeDigits_encodeDigits hd1 hgList_lt
    rw [hdec]
    refine List.map_congr_left fun v hv => ?_
    have hvG : v ∈ G.vertices := hV ▸ hv
    let vv : {w // w ∈ G.vertices} := ⟨v, hvG⟩
    have hspec := Classical.choose_spec (hex_uniq_rep vv)
    set ci := Classical.choose (hex_uniq_rep vv)
    have hci_eq : repIdxNat v = ci := by dsimp only [repIdxNat]; rw [dite_eq_left hvG]
    rw [hci_eq]
    by_cases hlow : degreeNat G v < c - 1 + s
    · rw [ite_eq_left hlow]
      have hvW : v ∈ W := (hmemW v).mpr ⟨hvG, (hdegNat vv) ▸ hlow⟩
      refine listIndexOf_eq_of_unique hspec.1.1 ?_ ?_
      · obtain ⟨hrV, hrel⟩ := hspec.1.2
        have hgetD_ci : reps.getD ci 0 = reps[ci] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hspec.1.1]; rfl
        have hmem_ci : reps.getD ci 0 ∈ reps := by
          rw [hgetD_ci]; exact List.getElem_mem hspec.1.1
        obtain ⟨_, hrW, _⟩ := (hmem_reps _).mp hmem_ci
        exact (hrel_iff ⟨reps.getD ci 0, hrV⟩ vv hrW hvW).mpr hrel
      · intro j hj htrue
        have hj' : j < reps.length := hj
        have hgetD_j : reps.getD j 0 = reps[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
        have hmem_j : reps.getD j 0 ∈ reps := by
          rw [hgetD_j]; exact List.getElem_mem hj'
        obtain ⟨hrV, hrW, _⟩ := (hmem_reps _).mp hmem_j
        exact hspec.2 j ⟨hj', hrV, (hrel_iff ⟨reps.getD j 0, hrV⟩ vv hrW hvW).mp htrue⟩
    · rw [ite_eq_right hlow]
      have hvL : v ∈ L := by
        simp only [L, denseHighVerts, List.mem_filter, decide_eq_true_eq]
        exact ⟨hvG, by omega⟩
      obtain ⟨pos, hpos, hLpos⟩ := List.getElem_of_mem hvL
      have hLgetD : L.getD pos 0 = v := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos]; exact hLpos
      have hidx_pos : listIndexOf L (fun u => u == v) = pos := by
        refine listIndexOf_eq_of_unique hpos
          (by rw [hLgetD]; exact beq_self_eq_true v) ?_
        intro j hj hjeq
        simp only [beq_iff_eq] at hjeq
        have hj' : j < L.length := hj
        have hLj : L[j] = L[pos] := by
          have : L.getD j 0 = L[j] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
          rw [← this, hjeq, hLpos]
        exact (List.Nodup.getElem_inj_iff hL_nodup).mp hLj
      rw [hidx_pos]
      have hpos' : pos < gList.length := by simp [gList, hpos]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos']
      simp [gList, hLpos, hci_eq]
  refine ⟨c, idx, hc1, hcle, hidx_lt, ?_⟩
  unfold checkLargeCandidate
  rw [hlenV, hbuild_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hc1, hdvd⟩, ?_⟩
  let cols := (List.range n).map repIdxNat
  have hgetD : ∀ i, i < n → cols.getD i 0 = repIdxNat i := fun i hi => by
    simp [cols, List.getD_eq_getElem?_getD, hi]
  have hrep_iff : ∀ u v : {w // w ∈ G.vertices},
      repIdxNat u.1 = repIdxNat v.1 ↔ (u = v ∨ H.Adj u v) := by
    intro u v
    dsimp only [repIdxNat]
    rw [dite_eq_left u.2, dite_eq_left v.2]
    set iu := Classical.choose (hex_uniq_rep u)
    set iv := Classical.choose (hex_uniq_rep v)
    have hu := (Classical.choose_spec (hex_uniq_rep u)).1
    have hv := (Classical.choose_spec (hex_uniq_rep v)).1
    constructor
    · intro heq
      obtain ⟨hru, hrelu⟩ := hu.2
      obtain ⟨hrv, hrelv⟩ := hv.2
      let ru : {w // w ∈ G.vertices} := ⟨reps.getD iu 0, hru⟩
      let rv : {w // w ∈ G.vertices} := ⟨reps.getD iv 0, hrv⟩
      have hsame_r : ru = rv := Subtype.ext (by dsimp only [ru, rv]; rw [heq])
      have hrelu' : rv = u ∨ H.Adj rv u := by
        rcases hrelu with h1 | h1
        · exact Or.inl (hsame_r.symm.trans h1)
        · exact Or.inr (hsame_r ▸ h1)
      rcases hrelu' with h1 | h1 <;> rcases hrelv with h2 | h2
      · exact Or.inl (h1.symm.trans h2)
      · exact Or.inr (h1 ▸ h2)
      · exact Or.inr (h2 ▸ h1.symm)
      · by_cases huv : u = v
        · exact Or.inl huv
        · exact Or.inr (htrans u rv v huv h1.symm h2)
    · intro huv
      obtain ⟨hru, hrelu⟩ := hu.2
      have hrelv : (⟨reps.getD iu 0, hru⟩ : {w // w ∈ G.vertices}) = v ∨
          H.Adj ⟨reps.getD iu 0, hru⟩ v := by
        rcases hrelu with h1 | h1 <;> rcases huv with rfl | h2
        · exact Or.inl h1
        · exact Or.inr (h1 ▸ h2)
        · exact Or.inr h1
        · by_cases heq : (⟨reps.getD iu 0, hru⟩ : {w // w ∈ G.vertices}) = v
          · exact Or.inl heq
          · exact Or.inr (htrans _ u v heq h1 h2)
      exact (Classical.choose_spec (hex_uniq_rep v)).2 iu ⟨hu.1, hru, hrelv⟩
  have hclass_len : ∀ i, i < n →
      ((List.range n).filter fun j => cols.getD j 0 == cols.getD i 0).length = c := by
    intro i hi
    let u : {w // w ∈ G.vertices} := ⟨i, hV ▸ List.mem_range.mpr hi⟩
    have hcard_u : (insert u (H.neighborFinset u)).card = c := by
      rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree,
        hdegH u]; omega
    rw [← hcard_u, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine (Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_).symm
    · intro x hx
      have hx_lt : x.1 < n := List.mem_range.mp (hV ▸ x.2)
      rw [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
        hgetD x.1 hx_lt, hgetD i hi]
      refine ⟨hx_lt, (hrep_iff x u).mpr ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr ((SimpleGraph.mem_neighborFinset H u x).mp hx').symm
    · intro a _ b _ h; exact Subtype.ext h
    · intro j hj
      rw [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hj
      rw [hgetD j hj.1, hgetD i hi] at hj
      let w : {w // w ∈ G.vertices} := ⟨j, hV ▸ List.mem_range.mpr hj.1⟩
      refine ⟨w, ?_, rfl⟩
      rcases (hrep_iff w u).mp hj.2 with hwu | hwu
      · exact Finset.mem_insert.mpr (Or.inl hwu)
      · exact Finset.mem_insert.mpr (Or.inr ((SimpleGraph.mem_neighborFinset H u w).mpr hwu.symm))
  have hc0_eq : ((List.range n).filter fun i => cols.getD i 0 == cols.getD 0 0).length = c :=
    hclass_len 0 hn_pos
  have hdegH1 : ∀ v : {w // w ∈ G.vertices}, H.degree v + 1 = c := fun v => by
    have := hdegH v; omega
  have h2H := uniformCluster_edgeCard_of_regular hdegH1
  rw [hcardV] at h2H
  have hHcard : H.edgeFinset.card = (n / c) * (c * (c - 1) / 2) :=
    half_prod_eq_div hc1 hdvd h2H
  have hcost : edgeCountNat G - (n / c) * (c * (c - 1) / 2) ≤ k := by
    have hm := edgeCountNat_eq_card_edgeFinset hnd
    have hFdisj : Disjoint F H.edgeFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        exact (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.mem_edgeFinset.mp he2)).2 he1
    have hFunion : F ∪ H.edgeFinset = G.induced.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, H,
          SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe]
        exact ⟨fun h => h.elim (fun h1 => hFsub h1) (fun h2 => h2.1),
          fun hG => if hF : s(u, v) ∈ F then Or.inl hF else Or.inr ⟨hG, hF⟩⟩
    have htot := Finset.card_union_of_disjoint hFdisj
    rw [hFunion, ← hm, hHcard] at htot
    omega
  change checkColoringList G k cols = true
  unfold checkColoringList
  rw [hlenV]
  have hbeq : ¬ ((n == 0) = true) := by simp [Nat.ne_of_gt hn_pos]
  rw [ite_eq_right hbeq]
  simp only [hc0_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, Graph.adjBool_eq_true_iff]
  refine ⟨⟨⟨⟨⟨by simp [cols], hc1⟩, hdvd⟩, fun i hi => hclass_len i hi⟩, ?_⟩, hcost⟩
  intro i hi j hj
  by_cases hij : i = j
  · exact Or.inl (Or.inl hij)
  · by_cases hceq : cols.getD i 0 = cols.getD j 0
    · right
      rw [hgetD i hi, hgetD j hj] at hceq
      rcases (hrep_iff ⟨i, hV ▸ List.mem_range.mpr hi⟩ ⟨j, hV ▸ List.mem_range.mpr hj⟩).mp
          hceq with heq | hadj
      · exact absurd (congrArg Subtype.val heq) hij
      · exact hHle hadj
    · exact Or.inl (Or.inr hceq)

end Papers.arxiv_2404_10023
