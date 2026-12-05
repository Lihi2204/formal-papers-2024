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

public import Papers.arxiv_2402_02403.ClusterCompile

import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full Characterization of Depth Overhead (Lemma 2, Theorem 5, Theorem 6)

This module formalizes the core compilation characterization of arXiv:2402.02403:

* `maxMatchingSize`: the maximum matching size `ν(G)` via `SimpleGraph.Subgraph.IsMatching`.
* `depthOverhead_le_by_matching` (**Lemma 2**, `lem:ub-by-matching`): for any connected `n`-vertex
  graph `G` (`2 ≤ n`), `doh(G) ≤ 4 * rt(G) * n / ν(G)`.
* `depthOverhead_le` (**Theorem 5**, `thm:depthoverhead_ub`): for any connected `n`-vertex graph
  `G` (`2 ≤ n`), `doh(G) ≤ 44 * rt(G)`.
* `depthOverhead_ge` (**Theorem 6**, `thm:depthoverhead_lb`): for any connected `n`-vertex graph
  `G`, `rt(G) / 2 ≤ doh(G)`.
* `depthOverhead_theta_routingNumber` (Eq. `eq:doh-rt`): combined `Θ(rt(G))` characterization
  `rt(G) / 2 ≤ doh(G) ≤ 44 * rt(G)` for every connected graph `G` with `2 ≤ n`.
* `characterization_nonvacuous_witness`: unconditional non-degenerate witness on `P₄`.
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset LayeredCircuit

/-! ### Lemma 2 (`lem:ub-by-matching`) -/

/-- The maximum matching size `ν(G)` of a finite graph `G`: the maximum number of pairwise-disjoint
edges in a matching of `G` (via Mathlib's `SimpleGraph.Subgraph.IsMatching`). -/
noncomputable def maxMatchingSize {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ Set.ncard M.verts = 2 * k}

/-- Every `MatchingStep G` induces a matching of size `m.support.ncard / 2 ≤ maxMatchingSize G`. -/
theorem matchingStep_half_card_le_maxMatchingSize {n : ℕ} {G : SimpleGraph (Fin n)}
    (m : MatchingStep G) :
    Set.ncard m.support / 2 ≤ maxMatchingSize G := by
  classical
  let suppFin : Finset (Fin n) := Finset.univ.filter fun x ↦ m.perm x ≠ x
  have hsupp_eq : (suppFin : Set (Fin n)) = m.support := by
    ext x
    simp [suppFin, MatchingStep.mem_support_iff]
  have hncard_eq : Set.ncard m.support = suppFin.card := by
    rw [← hsupp_eq, Set.ncard_coe_finset]
  have heven : 2 * (suppFin.card / 2) = suppFin.card := by
    have haux : ∀ (s : Finset (Fin n)), (∀ x ∈ s, m.perm x ∈ s ∧ m.perm x ≠ x) →
        Even s.card := by
      intro s
      induction s using Finset.strongInduction with
      | H s ih =>
        intro hs
        by_cases he : s = ∅
        · simp [he]
        · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
          obtain ⟨hmx, hne⟩ := hs x hx
          let s' := (s.erase x).erase (m.perm x)
          have hsub : s' ⊂ s := by
            refine Finset.ssubset_iff_subset_ne.mpr
              ⟨(Finset.erase_subset _ _).trans (Finset.erase_subset _ _), fun heq ↦ ?_⟩
            have : x ∈ s' := heq ▸ hx
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp this).2).1 rfl
          have hs' : ∀ y ∈ s', m.perm y ∈ s' ∧ m.perm y ≠ y := by
            intro y hy
            have hy1 := Finset.mem_erase.mp hy
            have hy2 := Finset.mem_erase.mp hy1.2
            obtain ⟨hmy, hne_y⟩ := hs y hy2.2
            refine ⟨Finset.mem_erase.mpr ⟨fun h ↦ hy2.1 (m.perm.injective h),
              Finset.mem_erase.mpr ⟨fun h ↦ hy1.1 (by rw [← h, m.perm_perm]), hmy⟩⟩, hne_y⟩
          have hcard : s.card = s'.card + 2 := by
            have hmx' : m.perm x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, hmx⟩
            have h1 : s'.card + 1 = (s.erase x).card := Finset.card_erase_add_one hmx'
            have h2 : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hx
            omega
          obtain ⟨r, hr⟩ := ih s' hsub hs'
          exact ⟨r + 1, by omega⟩
    have hev := haux suppFin fun x hx ↦ by
      have hne : m.perm x ≠ x := (Finset.mem_filter.mp hx).2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hne⟩
      rw [m.perm_perm]
      exact hne.symm
    rcases hev with ⟨r, hr⟩
    omega
  have hbdd : BddAbove {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ Set.ncard M.verts = 2 * k} := by
    refine ⟨n, ?_⟩
    rintro k ⟨M, _, hcard⟩
    have hle : Set.ncard M.verts ≤ n := by
      have : Set.ncard M.verts ≤ Set.ncard (Set.univ : Set (Fin n)) :=
        Set.ncard_le_ncard (Set.subset_univ _)
      simpa using this
    omega
  rw [hncard_eq]
  refine le_csSup hbdd ⟨m.toSubgraph, m.toSubgraph_isMatching, ?_⟩
  rw [m.toSubgraph_verts, hncard_eq]
  exact heven.symm

/-- For any connected graph `G` on `n ≥ 2` vertices, `1 ≤ maxMatchingSize G` and
`2 * maxMatchingSize G ≤ n`. -/
theorem one_le_maxMatchingSize_of_connected {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hn : 2 ≤ n) :
    1 ≤ maxMatchingSize G ∧ 2 * maxMatchingSize G ≤ n := by
  have hex_edge : ∃ u v : Fin n, G.Adj u v := by
    obtain ⟨w⟩ := hG ⟨0, by omega⟩ ⟨1, by omega⟩
    cases w with
    | cons h _ => exact ⟨_, _, h⟩
  obtain ⟨u, v, hadj⟩ := hex_edge
  let m : MatchingStep G := MatchingStep.swap hadj
  have h1 : 1 ≤ Set.ncard m.support / 2 := by
    have hsupp : m.support = ({u, v} : Finset (Fin n)) := by
      ext x
      rw [MatchingStep.mem_support_iff]
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, m,
        MatchingStep.swap_perm]
      by_cases hxu : x = u
      · subst hxu; simp [hadj.ne.symm]
      · by_cases hxv : x = v
        · subst hxv; simp [hadj.ne]
        · simp [hxu, hxv, Equiv.swap_apply_of_ne_of_ne hxu hxv]
    rw [hsupp, Set.ncard_coe_finset, Finset.card_pair hadj.ne]
  have hle_n : 2 * maxMatchingSize G ≤ n := by
    have hne : {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ Set.ncard M.verts = 2 * k}.Nonempty :=
      ⟨0, ⊥, ⟨(fun _ hv ↦ nomatch hv), by simp⟩⟩
    have hbdd : BddAbove {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ Set.ncard M.verts = 2 * k} := by
      refine ⟨n, ?_⟩
      rintro k ⟨M, _, hcard⟩
      have : Set.ncard M.verts ≤ n := by
        simpa using Set.ncard_le_ncard (Set.subset_univ M.verts)
      omega
    obtain ⟨M, _, hcard⟩ := Nat.sSup_mem hne hbdd
    change Set.ncard M.verts = 2 * maxMatchingSize G at hcard
    have hle : Set.ncard M.verts ≤ n := by
      simpa using Set.ncard_le_ncard (Set.subset_univ M.verts)
    omega
  exact ⟨h1.trans (matchingStep_half_card_le_maxMatchingSize m), hle_n⟩

/-- **Lemma 2** (`lem:ub-by-matching` of arXiv:2402.02403): for any connected `n`-vertex graph `G`
(`2 ≤ n`) with maximum matching size `ν = maxMatchingSize G`,
`doh(G) ≤ 4 * rt(G) * n / ν`. -/
theorem depthOverhead_le_by_matching {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hn : 2 ≤ n) :
    depthOverhead G ≤ 4 * (routingNumber G : ℝ) * (n : ℝ) / (maxMatchingSize G : ℝ) := by
  classical
  obtain ⟨hν_pos, h2ν_le⟩ := one_le_maxMatchingSize_of_connected hG hn
  have hrt1 : 1 ≤ routingNumber G := one_le_routingNumber_of_connected hG hn
  have hne : {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ Set.ncard M.verts = 2 * k}.Nonempty :=
    ⟨0, ⊥, ⟨(fun _ hv ↦ nomatch hv), by simp⟩⟩
  have hbdd : BddAbove {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ Set.ncard M.verts = 2 * k} := by
    refine ⟨n, ?_⟩
    rintro k ⟨M, _, hcard⟩
    have : Set.ncard M.verts ≤ n := by
      simpa using Set.ncard_le_ncard (Set.subset_univ M.verts)
    omega
  obtain ⟨M, hM, hMcard⟩ := Nat.sSup_mem hne hbdd
  change Set.ncard M.verts = 2 * maxMatchingSize G at hMcard
  let m : MatchingStep G := (MatchingStep.equivSubgraphMatching (G := G)).symm ⟨M, hM⟩
  have hm_supp : Set.ncard m.support = 2 * maxMatchingSize G := by
    have hverts : m.toSubgraph.verts = M.verts := by
      have h := (MatchingStep.equivSubgraphMatching (G := G)).apply_symm_apply ⟨M, hM⟩
      have h1 : m.toSubgraph = M :=
        (MatchingStep.equivSubgraphMatching_apply_val m).symm.trans (congrArg Subtype.val h)
      exact congrArg SimpleGraph.Subgraph.verts h1
    rw [← m.toSubgraph_verts, hverts, hMcard]
  let us := (List.finRange n).filter fun u ↦ decide (u < m.perm u)
  let clusters : List (Finset (Fin n)) := us.map fun u ↦ {u, m.perm u}
  have hdisj : clusters.Pairwise Disjoint := by
    rw [List.pairwise_map]
    refine ((List.nodup_finRange n).filter _).imp_of_mem ?_
    intro u v hu hv huv
    have hult : u < m.perm u := of_decide_eq_true (List.mem_filter.mp hu).2
    have hvlt : v < m.perm v := of_decide_eq_true (List.mem_filter.mp hv).2
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hxv
    rcases hxu with hx1 | hx1 <;> rcases hxv with hx2 | hx2
    · exact huv (hx1.symm.trans hx2)
    · have h1 : u = m.perm v := hx1.symm.trans hx2
      have h2 : v = m.perm u := by rw [h1, m.perm_perm]
      omega
    · have h1 : v = m.perm u := hx2.symm.trans hx1
      have h2 : u = m.perm v := by rw [h1, m.perm_perm]
      omega
    · exact huv (m.perm.injective (hx1.symm.trans hx2))
  have hclust_ed1 : ∀ U ∈ clusters, (G.induce (U : Set (Fin n))).ediam ≤ 1 := by
    intro U hU
    rcases List.mem_map.mp hU with ⟨u, hu, rfl⟩
    have hlt : u < m.perm u := of_decide_eq_true (List.mem_filter.mp hu).2
    have hadj : G.Adj u (m.perm u) := m.adj_of_ne u (ne_of_gt hlt)
    refine SimpleGraph.ediam_le_of_edist_le fun a b ↦ ?_
    rcases Finset.mem_insert.mp a.2 with ha | ha <;>
    rcases Finset.mem_insert.mp b.2 with hb | hb
    · have : a = b := Subtype.ext (ha.trans hb.symm)
      simp [this]
    · have hb' : b.1 = m.perm u := Finset.mem_singleton.mp hb
      have hab : (G.induce (({u, m.perm u} : Finset (Fin n)) : Set (Fin n))).Adj a b := by
        change G.Adj a.1 b.1; rw [ha, hb']; exact hadj
      exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons hab .nil)).trans (by simp)
    · have ha' : a.1 = m.perm u := Finset.mem_singleton.mp ha
      have hab : (G.induce (({u, m.perm u} : Finset (Fin n)) : Set (Fin n))).Adj a b := by
        change G.Adj a.1 b.1; rw [ha', hb]; exact hadj.symm
      exact (SimpleGraph.edist_le (SimpleGraph.Walk.cons hab .nil)).trans (by simp)
    · have ha' : a.1 = m.perm u := Finset.mem_singleton.mp ha
      have hb' : b.1 = m.perm u := Finset.mem_singleton.mp hb
      have : a = b := Subtype.ext (ha'.trans hb'.symm)
      simp [this]
  have hclust_card : ∀ U ∈ clusters, U.card = 2 := by
    intro U hU
    rcases List.mem_map.mp hU with ⟨u, hu, rfl⟩
    have hlt : u < m.perm u := of_decide_eq_true (List.mem_filter.mp hu).2
    exact Finset.card_pair (ne_of_lt hlt)
  have htot_eq : (clusters.map fun U ↦ U.card / 2).sum = maxMatchingSize G := by
    have hunion : (unionList clusters : Set (Fin n)) = m.support := by
      ext x
      rw [Finset.mem_coe, mem_unionList, MatchingStep.mem_support_iff]
      simp only [clusters, List.mem_map, us, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨u, hult, rfl⟩, hx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ne_of_gt hult
        · rw [m.perm_perm]; exact ne_of_lt hult
      · intro hne
        rcases lt_or_gt_of_ne hne with hgt | hlt
        · refine ⟨{m.perm x, m.perm (m.perm x)}, ⟨m.perm x, ?_, rfl⟩, ?_⟩
          · rw [m.perm_perm]; exact hgt
          · simp [m.perm_perm]
        · exact ⟨{x, m.perm x}, ⟨x, hlt, rfl⟩, by simp⟩
    have hsum_card : ∀ l : List (Finset (Fin n)), l.Pairwise Disjoint →
        (l.map Finset.card).sum = (unionList l).card := by
      intro l hpw
      induction l with
      | nil => simp
      | cons U Us ih =>
        rcases List.pairwise_cons.mp hpw with ⟨hU, hUs⟩
        have hd : Disjoint U (unionList Us) := by
          rw [Finset.disjoint_left]
          intro x hxU hxUs
          obtain ⟨V, hV, hxV⟩ := mem_unionList.mp hxUs
          exact Finset.disjoint_left.mp (hU V hV) hxU hxV
        simp only [List.map_cons, List.sum_cons, unionList_cons,
          Finset.card_union_of_disjoint hd, ih hUs]
    have hcard_eq : (clusters.map Finset.card).sum = 2 * clusters.length := by
      have : clusters.map Finset.card = clusters.map (fun _ ↦ 2) :=
        List.map_congr_left hclust_card
      rw [this, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    have hhalf_eq : (clusters.map fun U ↦ U.card / 2).sum = clusters.length := by
      have : (clusters.map fun U ↦ U.card / 2) = clusters.map (fun _ ↦ 1) :=
        List.map_congr_left fun U hU ↦ by rw [hclust_card U hU]
      rw [this, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    have h2 : 2 * clusters.length = 2 * maxMatchingSize G := by
      rw [← hcard_eq, hsum_card clusters hdisj, ← Set.ncard_coe_finset, hunion, hm_supp]
    omega
  refine depthOverhead_le_of_forall <|
    depthOverheadCircuit_le_of_layer_bound
      (4 * (routingNumber G : ℝ) * (n : ℝ) / (maxMatchingSize G : ℝ)) fun L ↦ ?_
  obtain ⟨C', hd, hcomp, hsim⟩ := compile_layer_via_clusters hG clusters hdisj
    (fun U hU ↦ (hclust_ed1 U hU).trans (by norm_num))
    1 (fun U hU ↦ by simp [hclust_ed1 U hU])
    1 (fun U hU ↦ by rw [hclust_card U hU])
    (by omega) L
  refine ⟨C', ?_, hcomp, hsim⟩
  set ν := maxMatchingSize G
  set rt := routingNumber G
  set k :=
    (L.nonSwapGates.filter fun g ↦ match g with | .two _ _ _ _ => true | _ => false).length
  have hk_le : 2 * k ≤ n := by
    have := twoGates_length_le_half L
    change k * 2 ≤ n at this
    omega
  have hnb_le : (k + ν - 1) / ν * ν ≤ n := by
    have hdm := Nat.div_mul_le_self (k + ν - 1) ν
    omega
  have hν_pos_r : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr hν_pos
  have h1 : depth C' ≤ 1 + (k + ν - 1) / ν * (rt + 1) + rt := by
    rw [htot_eq] at hd
    have hd' : depth C' ≤ 1 + (k + ν - 1) / ν * (rt + 1 * 1) + rt := hd
    simpa only [mul_one] using hd'
  have hdep_nat : depth C' * ν ≤ 4 * rt * n := by
    have h2 : (1 + rt) * ν ≤ rt * n := by
      have : (1 + rt) * ν ≤ (2 * rt) * ν := Nat.mul_le_mul_right ν (by omega)
      nlinarith
    have h3 : (k + ν - 1) / ν * (rt + 1) * ν ≤ 2 * rt * n := by
      calc (k + ν - 1) / ν * (rt + 1) * ν
          = ((k + ν - 1) / ν * ν) * (rt + 1) := by ring
        _ ≤ n * (2 * rt) := Nat.mul_le_mul hnb_le (by omega)
        _ = 2 * rt * n := by ring
    nlinarith
  rw [le_div_iff₀ hν_pos_r]
  exact_mod_cast hdep_nat

/-! ### Theorem 5 (`thm:depthoverhead_ub`) -/

/-- Every positive-depth circuit on a connected `n`-vertex graph (`2 ≤ n`) compiles with depth
overhead at most `44 * rt(G)`. -/
theorem depthOverheadCircuit_le_44 {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hn : 2 ≤ n) :
    ∀ C : LayeredCircuit n,
      0 < depth C → depthOverheadCircuit G C ≤ 44 * (routingNumber G : ℝ) := by
  classical
  have hpart := graphPartition_spec G hG hn
  dsimp only at hpart
  obtain ⟨_, _, hW_disj, hW'_disj, hcov, hW_mem, hW'_mem, _⟩ := hpart
  set W := (graphPartitionTimed G).ret.1
  set W' := (graphPartitionTimed G).ret.2
  have hrt1 : 1 ≤ routingNumber G := one_le_routingNumber_of_connected hG hn
  have hchoose : ∃ clusters : List (Finset (Fin n)),
      clusters.Pairwise Disjoint ∧
      n ≤ 4 * (unionList clusters).card ∧
      ∀ U ∈ clusters,
        2 ≤ U.card ∧ U.card ≤ 4 * routingNumber G ∧ (G.induce (U : Set (Fin n))).ediam ≤ 2 := by
    by_cases hle : (unionList W').card ≤ (unionList W).card
    · exact ⟨W, hW_disj, by omega, hW_mem⟩
    · exact ⟨W', hW'_disj, by omega, hW'_mem⟩
  obtain ⟨clusters, hdisj, hcov4, hmem⟩ := hchoose
  have hsum_card : ∀ l : List (Finset (Fin n)), l.Pairwise Disjoint →
      (l.map Finset.card).sum = (unionList l).card := by
    intro l hpw
    induction l with
    | nil => simp
    | cons U Us ih =>
      rcases List.pairwise_cons.mp hpw with ⟨hU, hUs⟩
      have hd : Disjoint U (unionList Us) := by
        rw [Finset.disjoint_left]
        intro x hxU hxUs
        obtain ⟨V, hV, hxV⟩ := mem_unionList.mp hxUs
        exact Finset.disjoint_left.mp (hU V hV) hxU hxV
      simp only [List.map_cons, List.sum_cons, unionList_cons,
        Finset.card_union_of_disjoint hd, ih hUs]
  have h3cap : (unionList clusters).card ≤ 3 * (clusters.map fun U ↦ U.card / 2).sum := by
    rw [← hsum_card clusters hdisj]
    have haux : ∀ l : List (Finset (Fin n)), (∀ U ∈ l, 2 ≤ U.card) →
        (l.map Finset.card).sum ≤ 3 * (l.map fun U ↦ U.card / 2).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons U Us ih =>
        simp only [List.map_cons, List.sum_cons]
        have hU2 : 2 ≤ U.card := hl U List.mem_cons_self
        have hU3 : U.card ≤ 3 * (U.card / 2) := by omega
        have hUs := ih fun V hV ↦ hl V (List.mem_cons_of_mem _ hV)
        omega
    exact haux clusters fun U hU ↦ (hmem U hU).1
  set totalCap := (clusters.map fun U ↦ U.card / 2).sum
  have h12cap : n ≤ 12 * totalCap := by omega
  have htot_pos : 0 < totalCap := by omega
  refine depthOverheadCircuit_le_of_layer_bound (44 * (routingNumber G : ℝ)) fun L ↦ ?_
  obtain ⟨C', hd, hcomp, hsim⟩ := compile_layer_via_clusters hG clusters hdisj
    (fun U hU ↦ (hmem U hU).2.2)
    3 (fun U _ ↦ by split_ifs <;> omega)
    (2 * routingNumber G) (fun U hU ↦ by have := (hmem U hU).2.1; omega)
    htot_pos L
  refine ⟨C', ?_, hcomp, hsim⟩
  set k :=
    (L.nonSwapGates.filter fun g ↦ match g with | .two _ _ _ _ => true | _ => false).length
  have hk_le : 2 * k ≤ n := by
    have := twoGates_length_le_half L
    change k * 2 ≤ n at this
    omega
  have hk_6cap : k ≤ 6 * totalCap := by omega
  have hnb_le6 : (k + totalCap - 1) / totalCap ≤ 6 := by
    have hlt : k + totalCap - 1 < 7 * totalCap := by omega
    have hdiv : (k + totalCap - 1) / totalCap < 7 := (Nat.div_lt_iff_lt_mul htot_pos).mpr hlt
    omega
  have hdep_nat : depth C' ≤ 44 * routingNumber G := by
    have hhd :
        depth C' ≤ 1 + (k + totalCap - 1) / totalCap *
          (routingNumber G + 3 * (2 * routingNumber G)) + routingNumber G := hd
    have hbatch_le :
        (k + totalCap - 1) / totalCap * (routingNumber G + 3 * (2 * routingNumber G)) ≤
          6 * (7 * routingNumber G) := by
      have : routingNumber G + 3 * (2 * routingNumber G) = 7 * routingNumber G := by ring
      rw [this]
      exact Nat.mul_le_mul_right _ hnb_le6
    omega
  exact_mod_cast hdep_nat

/-- **Theorem 5** (`thm:depthoverhead_ub` of arXiv:2402.02403): for any connected `n`-vertex graph
`G` (`2 ≤ n`), `doh(G) ≤ 44 * rt(G)` (hence `doh(G) = O(rt(G))`). -/
theorem depthOverhead_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 2 ≤ n) :
    depthOverhead G ≤ 44 * (routingNumber G : ℝ) :=
  depthOverhead_le_of_forall (depthOverheadCircuit_le_44 hG hn)

/-! ### Theorem 6 (`thm:depthoverhead_lb`) and Full Characterization (Eq. `eq:doh-rt`) -/

/-- **Theorem 6** (`thm:depthoverhead_lb` of arXiv:2402.02403): for any connected `n`-vertex graph
`G`, `rt(G) / 2 ≤ doh(G)` (hence `doh(G) = Ω(rt(G))`). -/
theorem depthOverhead_ge {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    (routingNumber G : ℝ) / 2 ≤ depthOverhead G := by
  obtain ⟨π, hπ⟩ := exists_perm_routingDist_eq_routingNumber G
  obtain ⟨σ₁, σ₂, h₁, h₂, hmul⟩ := exists_involution_mul_involution π
  let Cstar : LayeredCircuit n := [ofInvolution σ₂ h₂, ofInvolution σ₁ h₁]
  have hCstar_sw : IsSwapCircuit Cstar :=
    isSwapCircuit_cons.mpr ⟨ofInvolution_isSwapLayer σ₂ h₂,
      isSwapCircuit_cons.mpr ⟨ofInvolution_isSwapLayer σ₁ h₁, isSwapCircuit_nil⟩⟩
  have hCstar_sp : swapPerm Cstar = π := by
    simp [Cstar, swapPerm_cons, ofInvolution_swapPerm, hmul]
  have hCstar_depth : depth Cstar = 2 := by simp [Cstar]
  have hmin : minCompliantDepth G Cstar = routingNumber G := by
    rw [minCompliantDepth_swapCircuit_eq_routingDist hCstar_sw, hCstar_sp, hπ]
  have hdoh_eq : depthOverheadCircuit G Cstar = (routingNumber G : ℝ) / 2 := by
    rw [depthOverheadCircuit_eq, hmin, hCstar_depth]
    norm_num
  rw [← hdoh_eq]
  by_cases hn2 : 2 ≤ n
  · exact le_depthOverhead_of_circuit (by omega) (depthOverheadCircuit_le_44 hG hn2)
  · refine le_depthOverhead_of_circuit (by omega) (B := 1) fun C hpos ↦ ?_
    have hcp : IsCompliant G C :=
      isCompliant_of_forall fun L _ ↦ Layer.IsCompliant.of_forall fun g _ ↦ by
        cases g with
        | single _ _ => simp
        | two _ p q hne => exfalso; omega
        | swap p q hne => exfalso; omega
    have hminC : (minCompliantDepth G C : ℝ) ≤ (depth C : ℝ) :=
      Nat.cast_le.mpr (minCompliantDepth_le hcp (SwapEquiv.refl C))
    have hdpos : (0 : ℝ) < (depth C : ℝ) := Nat.cast_pos.mpr hpos
    rw [depthOverheadCircuit_eq]
    exact (div_le_one hdpos).mpr hminC

/-- **Full Characterization (Eq. `eq:doh-rt`, Theorems 5 and 6)**: for every connected `n`-vertex
constraint graph `G` with `2 ≤ n`, `rt(G) / 2 ≤ doh(G) ≤ 44 * rt(G)`. -/
theorem depthOverhead_theta_routingNumber {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hn : 2 ≤ n) :
    (routingNumber G : ℝ) / 2 ≤ depthOverhead G ∧
      depthOverhead G ≤ 44 * (routingNumber G : ℝ) :=
  ⟨depthOverhead_ge hG, depthOverhead_le hG hn⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness (`P₄`) -/

/-- Non-degenerate witness on `P₄` verifying that the hypotheses of Lemma 2, Lemma 4, Theorem 5,
and Theorem 6 are jointly satisfiable on a nontrivial graph with `n = 4`, `ν(P₄) ≥ 2`, and
`rt(P₄) ≥ 1`. -/
theorem characterization_nonvacuous_witness :
    (pathGraph 4).Connected ∧
    2 ≤ (4 : ℕ) ∧
    1 ≤ routingNumber (pathGraph 4) ∧
    2 ≤ maxMatchingSize (pathGraph 4) ∧
    (routingNumber (pathGraph 4) : ℝ) / 2 ≤ depthOverhead (pathGraph 4) ∧
    depthOverhead (pathGraph 4) ≤ 44 * (routingNumber (pathGraph 4) : ℝ) := by
  have hconn : (pathGraph 4).Connected := by
    have h01 : (pathGraph 4).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
    have h12 : (pathGraph 4).Adj 1 2 := by simp [SimpleGraph.pathGraph_adj]
    have h23 : (pathGraph 4).Adj 2 3 := by simp [SimpleGraph.pathGraph_adj]
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h0 : ∀ k : Fin 4, (pathGraph 4).Reachable 0 k := by
      intro k
      fin_cases k
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact (h0 u).symm.trans (h0 v)
  have hrt1 : 1 ≤ routingNumber (pathGraph 4) := one_le_routingNumber_of_connected hconn (by omega)
  let m : MatchingStep (pathGraph 4) :=
    { perm := Equiv.swap 0 1 * Equiv.swap 2 3
      mul_self := by ext x; fin_cases x <;> decide
      adj_of_ne := by
        intro v _
        fin_cases v <;> simp [SimpleGraph.pathGraph_adj, Equiv.swap_apply_def] }
  have hm2 : 2 ≤ maxMatchingSize (pathGraph 4) := by
    have hsupp : m.support = (Set.univ : Set (Fin 4)) := by
      ext x
      rw [MatchingStep.mem_support_iff]
      simp only [Set.mem_univ, iff_true, m]
      fin_cases x <;> decide
    have hle := matchingStep_half_card_le_maxMatchingSize m
    rw [hsupp] at hle
    simpa using hle
  obtain ⟨hlb, hub⟩ := depthOverhead_theta_routingNumber hconn (by omega)
  exact ⟨hconn, by omega, hrt1, hm2, hlb, hub⟩

end Papers.arxiv_2402_02403
