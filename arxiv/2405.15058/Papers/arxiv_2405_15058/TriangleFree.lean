module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Sonwabile Mafunda,
   Sufiyan Mallu, "Remoteness of graphs with given size and connectivity constraints",
   arXiv:2405.15058, https://arxiv.org/abs/2405.15058, DOI:
   https://doi.org/10.1016/j.disc.2025.114451. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Remoteness.ClassicBounds
public import PaperLib.Combinatorics.SimpleGraph.Remoteness.SeqSum
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Maximum Remoteness of Triangle-Free Graphs with Given Order and Size

This module formalizes Section 5 of Peter Dankelmann, Sonwabile Mafunda, and Sufiyan Mallu,
*"Remoteness of graphs with given size and connectivity constraints"* (`arXiv:2405.15058v1`),
proving the sharp upper bound on vertex transmission and remoteness for connected triangle-free
graphs of given order and size and constructing the extremal bipartite sequential sums `BPK_{n,m}`.

## Main declarations

- **Theorem 5.1**: `two_mul_transmission_triangleFree_le`, `remoteness_le_of_triangleFree_card`,
  `remoteness_le_of_triangleFree`, `remoteness_le_of_triangleFree_of_le`.
- **Example 5.2 (`BPK_{n,m}` and sharpness)**: `bpkParamT`, `bpkParamF`, `bpkBlocks`, `bpkGraph`,
  `dist_seqSum_bot`, `card_bpkGraph_verts`, `bpkGraph_connected`, `bpkGraph_isBipartite`,
  `bpkGraph_cliqueFree_three`, `card_edgeFinset_bpkGraph`, `bpkLeftVertex`,
  `transmission_bpkGraph_leftVertex`, `two_mul_transmission_bpkGraph_leftVertex`,
  `remoteness_bpkGraph`, `exists_bipartite_remoteness_eq`, `bpk_param_boundary_two_one`.

## Source correspondence

Section 5 (`\label{bipartite}`, `main.tex` lines 884–972) of
`arXiv:2405.15058v1`: Theorem 5.1 (`\label{th:rem-bi-G}`,
lines 893–939) and Example 5.2 (`\label{Eqn1}`, lines 945–972).

## Formalization Notes

None. (At `(n, m) = (2, 1)`, `bpkParamT 2 1 = 4` gives `n - t + 1 = -1` as recorded in
`bpk_param_boundary_two_one`; `3 ≤ n` is realized by `bpkGraph n m` and `(2, 1)` by `P_2`.)
-/

public section

namespace Papers.arxiv_2405_15058

open SimpleGraph

/-! ### 1. Theorem 5.1: Upper Bound for Connected Triangle-Free Graphs -/

private lemma exists_shortest_isPath {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) : ∃ p : G.Walk u v, p.IsPath ∧ p.length = G.dist u v := by
  classical
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist u v
  exact ⟨q.bypass, q.bypass_isPath, le_antisymm (q.length_bypass_le_length.trans_eq hq) (dist_le _)⟩

private lemma not_mem_support_of_length_le_dist {V : Type*} {G : SimpleGraph V} {v a b : V}
    (hab : b ≠ a) {p : G.Walk v a} (hp : p.length ≤ G.dist v b) : b ∉ p.support := fun hb ↦ by
  classical
  have hsp := congrArg Walk.length (p.take_spec hb); rw [Walk.length_append] at hsp
  have := dist_le (p.takeUntil b hb)
  have : (p.dropUntil b hb).length ≠ 0 := fun h0 ↦ hab (Walk.eq_of_length_eq_zero h0)
  omega

private lemma exists_cycle_lt_dist_of_disjoint_endpoints {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) {v u w : V} (hadj : G.Adj u w)
    {Pu : G.Walk v u} (hPu_path : Pu.IsPath) (hPu_len : Pu.length = G.dist v u)
    {Q : G.Walk v w} (hQ_path : Q.IsPath) (huQ : u ∉ Q.support) (hwPu : w ∉ Pu.support) :
    ∃ (x : V) (c : G.Walk x x), c.IsCycle ∧ G.dist v x < G.dist v u := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  have hPu_pref : ∀ {z : V} (hz : z ∈ Pu.support), (Pu.takeUntil z hz).length = G.dist v z := by
    intro z hz
    have hsp := congrArg Walk.length (Pu.take_spec hz); rw [Walk.length_append] at hsp
    have := dist_le (Pu.takeUntil z hz); have := dist_le (Pu.dropUntil z hz)
    have := hG.dist_triangle (u := v) (v := z) (w := u); omega
  let I : Finset V := Finset.univ.filter fun z : V ↦ z ∈ Pu.support ∧ z ∈ Q.support
  obtain ⟨x, hxI, hxmax⟩ := Finset.exists_max_image I (G.dist v)
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, Pu.start_mem_support, Q.start_mem_support⟩⟩
  obtain ⟨-, hxPu, hxQ⟩ := Finset.mem_filter.mp hxI
  let A : G.Walk x u := Pu.dropUntil x hxPu
  let B : G.Walk x w := Q.dropUntil x hxQ
  have hA_ne0 : A.length ≠ 0 := fun h0 ↦ huQ (Walk.eq_of_length_eq_zero h0 ▸ hxQ)
  have hdist_lt : G.dist v x < G.dist v u := by
    have hsp := congrArg Walk.length (Pu.take_spec hxPu); rw [Walk.length_append] at hsp
    change (Pu.takeUntil x hxPu).length + A.length = Pu.length at hsp
    have := hPu_pref hxPu; omega
  have hAB_inter : ∀ {y : V}, y ∈ A.support → y ∈ B.support → y = x := fun {y} hyA hyB ↦ by
    have hyPu := (Pu.isSubwalk_dropUntil hxPu).support_subset hyA
    have hyQ := (Q.isSubwalk_dropUntil hxQ).support_subset hyB
    have := hxmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyPu, hyQ⟩)
    have hAsp := congrArg Walk.length (A.take_spec hyA); rw [Walk.length_append] at hAsp
    have hPusp := congrArg Walk.length (Pu.take_spec hxPu); rw [Walk.length_append] at hPusp
    change (Pu.takeUntil x hxPu).length + A.length = Pu.length at hPusp
    have := hG.dist_triangle (u := v) (v := y) (w := u); have := dist_le (A.dropUntil y hyA)
    have hlen0 : (A.takeUntil y hyA).length = 0 := by have := hPu_pref hxPu; omega
    exact (Walk.eq_of_length_eq_zero hlen0).symm
  have hBA_path : (B.reverse.append A).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    have hAsup : A.support = x :: A.support.tail := (Walk.cons_tail_support A).symm
    obtain ⟨hx_not_tail, htail_nodup⟩ :=
      List.nodup_cons.mp (hAsup ▸ (hPu_path.dropUntil hxPu).support_nodup)
    refine ⟨(hQ_path.dropUntil hxQ).reverse.support_nodup, htail_nodup,
      fun y hyB hyAtail ↦ hx_not_tail ?_⟩
    have hyB' : y ∈ B.support := List.mem_reverse.mp (B.support_reverse ▸ hyB)
    exact hAB_inter (hAsup ▸ List.mem_cons_of_mem x hyAtail) hyB' ▸ hyAtail
  have hne_edge : s(u, w) ∉ (B.reverse.append A).edges := by
    rw [Walk.edges_append, List.mem_append, not_or]
    refine ⟨fun heB ↦ huQ ((Q.isSubwalk_dropUntil hxQ).support_subset ?_), fun heA ↦
      hwPu ((Pu.isSubwalk_dropUntil hxPu).support_subset
        (Walk.fst_mem_support_of_mem_edges A (Sym2.eq_swap ▸ heA)))⟩
    exact List.mem_reverse.mp (B.support_reverse ▸ Walk.fst_mem_support_of_mem_edges _ heB)
  let c₀ : G.Walk u u := Walk.cons hadj (B.reverse.append A)
  have hc₀ : c₀.IsCycle := (Walk.cons_isCycle_iff _ hadj).mpr ⟨hBA_path, hne_edge⟩
  have hxc₀ : x ∈ c₀.support :=
    List.mem_cons_of_mem u ((Walk.mem_support_append_iff _ _).mpr (Or.inr A.start_mem_support))
  exact ⟨x, c₀.rotate x hxc₀, hc₀.rotate hxc₀, hdist_lt⟩

private lemma two_mul_transmission_triangleFree_le_aux {V : Type*} [Fintype V] (v : V) :
    ∀ (m : ℕ) {G : SimpleGraph V} [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.Connected → G.CliqueFree 3 →
      2 * G.transmission v + 4 * m ≤ (Fintype.card V + 4) * (Fintype.card V - 1) := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ hm hG htf
    by_cases hacyc : G.IsAcyclic
    · have hcard : m + 1 = Fintype.card V := hm ▸ (⟨hG, hacyc⟩ : G.IsTree).card_edgeFinset
      have hzel := hG.two_mul_transmission_le_mul_sub_one v
      have hle : 2 * G.transmission v + 4 * m ≤
          Fintype.card V * (Fintype.card V - 1) + 4 * (Fintype.card V - 1) := by omega
      exact hle.trans_eq (by ring)
    · let _ : DecidableEq V := Classical.decEq V
      let _ : DecidablePred (fun u : V ↦ ∃ c : G.Walk u u, c.IsCycle) := Classical.decPred _
      obtain ⟨u₀, c₀, hc₀⟩ : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
        unfold SimpleGraph.IsAcyclic at hacyc; push Not at hacyc; exact hacyc
      let S : Finset V := Finset.univ.filter fun u : V ↦ ∃ c : G.Walk u u, c.IsCycle
      obtain ⟨u, huS, humin⟩ := Finset.exists_min_image S (G.dist v)
        ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, c₀, hc₀⟩⟩
      obtain ⟨-, c, hc⟩ := Finset.mem_filter.mp huS
      have hclen : 3 ≤ c.length := hc.three_le_length
      cases c with
      | nil => simp at hclen
      | @cons _ w _ hadj tail =>
        have hw_c : w ∈ (Walk.cons hadj tail).support := by simp
        have hdu_le_dw : G.dist v u ≤ G.dist v w :=
          humin w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, _, hc.rotate hw_c⟩)
        have hdw_le : G.dist v w ≤ G.dist v u + 1 := by
          have htri := hG.dist_triangle (u := v) (v := u) (w := w)
          rwa [dist_eq_one_iff_adj.mpr hadj] at htri
        obtain ⟨Pu, hPu_path, hPu_len⟩ := exists_shortest_isPath hG v u
        have hwPu : w ∉ Pu.support := not_mem_support_of_length_le_dist hadj.ne.symm (by omega)
        have hdist_vw : G.dist v u + 1 = G.dist v w := by
          by_contra hne_d
          obtain ⟨Pw, hPw_path, hPw_len⟩ := exists_shortest_isPath hG v w
          have huPw : u ∉ Pw.support := not_mem_support_of_length_le_dist hadj.ne (by omega)
          obtain ⟨z, cz, hcz, _⟩ := exists_cycle_lt_dist_of_disjoint_endpoints
            hG hadj hPu_path hPu_len hPw_path huPw hwPu
          exact absurd (humin z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, cz, hcz⟩)) (by omega)
        let G' : SimpleGraph V := G.deleteEdges {s(u, w)}
        have hle_G' : G' ≤ G := deleteEdges_le _
        have hnot_bridge : ¬ G.IsBridge s(u, w) := by
          rw [isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr hadj)]
          exact fun hfor ↦ hfor (Walk.cons hadj tail) hc (by simp)
        have hG'_conn : G'.Connected :=
          hG.preconnected.connected_deleteEdges_of_not_isBridge hnot_bridge
        have hm' : G'.edgeFinset.card = m - 1 ∧ 1 ≤ m := by
          have hmem : s(u, w) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
          have heq_ef : G'.edgeFinset = G.edgeFinset.erase s(u, w) := by
            ext e; simp [G', Finset.mem_erase, and_comm]
          have := Finset.card_pos.mpr ⟨s(u, w), hmem⟩
          rw [heq_ef, Finset.card_erase_of_mem hmem]; omega
        obtain ⟨P₁, hP₁_path, hP₁_len⟩ := exists_shortest_isPath hG'_conn v w
        have huP₁ : u ∈ P₁.support := by
          by_contra hu_not
          let Q₁ : G.Walk v w := P₁.map (Hom.ofLE hle_G')
          have hQ₁_sup : Q₁.support = P₁.support := by simp [Q₁]
          obtain ⟨x, cx, hcx, _⟩ := exists_cycle_lt_dist_of_disjoint_endpoints hG hadj hPu_path
            hPu_len (Walk.IsPath.mk' (hQ₁_sup ▸ hP₁_path.support_nodup)) (hQ₁_sup ▸ hu_not) hwPu
          exact absurd (humin x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, cx, hcx⟩)) (by omega)
        have hP₁_sp := congrArg Walk.length (P₁.take_spec huP₁); rw [Walk.length_append] at hP₁_sp
        have hvu_le : G.dist v u ≤ (P₁.takeUntil u huP₁).length :=
          ((hG'_conn v u).dist_anti hle_G').trans (dist_le _)
        let Q_uw : G'.Walk u w := P₁.dropUntil u huP₁
        have huw_three : 3 ≤ Q_uw.length := by
          have hne0 : Q_uw.length ≠ 0 := fun h0 ↦ hadj.ne (Walk.eq_of_length_eq_zero h0)
          have hne1 : Q_uw.length ≠ 1 := fun h1 ↦ by
            have hadj' : G'.Adj u w := dist_eq_one_iff_adj.mp
              (le_antisymm ((dist_le Q_uw).trans_eq h1) (hG'_conn.pos_dist_of_ne hadj.ne))
            exact (deleteEdges_adj.mp hadj').2 (Set.mem_singleton _)
          have hne2 : Q_uw.length ≠ 2 := fun h2 ↦ by
            let z : V := Q_uw.getVert 1
            have h1 : G'.Adj u z := by
              simpa [z, Walk.getVert_zero] using Q_uw.adj_getVert_succ (i := 0) (by omega)
            have h2' : G'.Adj z w := by
              have hw : Q_uw.getVert 2 = w := by rw [← h2]; exact Q_uw.getVert_length
              simpa [z, hw] using Q_uw.adj_getVert_succ (i := 1) (by omega)
            exact htf {u, z, w} (is3Clique_triple_iff.mpr ⟨hle_G' h1, hadj, hle_G' h2'⟩)
          omega
        have htr_drop : G.transmission v + 2 ≤ G'.transmission v := by
          rw [SimpleGraph.transmission_def, SimpleGraph.transmission_def,
            ← Finset.add_sum_erase Finset.univ (G.dist v) (Finset.mem_univ w),
            ← Finset.add_sum_erase Finset.univ (G'.dist v) (Finset.mem_univ w)]
          have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ.erase w) ↦
            (hG'_conn v x).dist_anti hle_G'
          change (P₁.takeUntil u huP₁).length + Q_uw.length = P₁.length at hP₁_sp; omega
        have := ih (m - 1) (by omega) hm'.1 hG'_conn (htf.anti hle_G'); omega

/-- **Division-free transmission bound for triangle-free graphs** (`arXiv:2405.15058v1`, Equation
(5) in Theorem 5.1): `2 * G.transmission v + 4 * |E(G)| ≤ (|V| + 4) * (|V| - 1)`. -/
theorem two_mul_transmission_triangleFree_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (htf : G.CliqueFree 3) (v : V) :
    2 * G.transmission v + 4 * G.edgeFinset.card ≤
      (Fintype.card V + 4) * (Fintype.card V - 1) :=
  two_mul_transmission_triangleFree_le_aux v G.edgeFinset.card rfl hG htf

/-- **Theorem 5.1** (`arXiv:2405.15058v1`, graph edge-count form): every connected triangle-free
finite simple graph `G` on `|V| ≥ 2` satisfies `ρ(G) ≤ |V| / 2 + 2 - 2 * |E(G)| / (|V| - 1)`. -/
theorem remoteness_le_of_triangleFree_card {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htf : G.CliqueFree 3) :
    G.remoteness ≤ (Fintype.card V : ℝ) / 2 + 2 -
      2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  rw [SimpleGraph.remoteness_le_iff]; intro v; rw [SimpleGraph.avgDist_def]
  have hcast : ((2 * G.transmission v + 4 * G.edgeFinset.card : ℕ) : ℝ) ≤
      (((Fintype.card V + 4) * (Fintype.card V - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (two_mul_transmission_triangleFree_le hG htf v)
  push_cast [Fintype.card_pos] at hcast
  have hden : (0 : ℝ) < (Fintype.card V : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card (α := V))
  have hgoal_eq : (Fintype.card V : ℝ) / 2 + 2 -
      2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) =
      (((Fintype.card V : ℝ) + 4) * ((Fintype.card V : ℝ) - 1) - 4 * (G.edgeFinset.card : ℝ)) /
        (2 * ((Fintype.card V : ℝ) - 1)) := by field_simp [hden.ne']; ring
  rw [hgoal_eq, div_le_div_iff₀ hden (mul_pos zero_lt_two hden)]; nlinarith

/-- **Theorem 5.1** (`arXiv:2405.15058v1`, exact edge-size form): connected triangle-free `G` with
`G.edgeFinset.card = m` satisfies `ρ(G) ≤ |V| / 2 + 2 - 2 * m / (|V| - 1)`. -/
theorem remoteness_le_of_triangleFree {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htf : G.CliqueFree 3)
    {m : ℕ} (hm : G.edgeFinset.card = m) :
    G.remoteness ≤ (Fintype.card V : ℝ) / 2 + 2 - 2 * (m : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  simpa [hm] using remoteness_le_of_triangleFree_card hG htf

/-- **Theorem 5.1** (`arXiv:2405.15058v1`, lower-bounded size form): connected triangle-free `G`
with `m ≤ G.edgeFinset.card` satisfies `ρ(G) ≤ |V| / 2 + 2 - 2 * m / (|V| - 1)`. -/
theorem remoteness_le_of_triangleFree_of_le {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (htf : G.CliqueFree 3)
    {m : ℕ} (hm : m ≤ G.edgeFinset.card) :
    G.remoteness ≤ (Fintype.card V : ℝ) / 2 + 2 - 2 * (m : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hcard := remoteness_le_of_triangleFree_card hG htf
  have hden : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := V))
  have hm_real : (m : ℝ) ≤ G.edgeFinset.card := Nat.cast_le.mpr hm
  have := div_le_div_of_nonneg_right (show 2 * (m : ℝ) ≤ 2 * G.edgeFinset.card by linarith) hden
  linarith

/-! ### 2. Example 5.2: Extremal Bipartite Sequential Sums `BPK_{n,m}` and Sharpness -/

private lemma even_odd_div_identities (k : ℕ) :
    (2 * k) ^ 2 / 4 = k ^ 2 ∧ (2 * k + 1) ^ 2 / 4 = k ^ 2 + k ∧
      (2 * k + 1 + 1) ^ 2 / 4 = (k + 1) ^ 2 ∧
      2 * k / 2 = k ∧ (2 * k + 1) / 2 = k ∧ (2 * k + 1 + 1) / 2 = k + 1 := by
  refine ⟨?_, ?_, ?_, Nat.mul_div_right k (by omega), ?_, ?_⟩
  · rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_div_right _ (by omega)]
  · rw [show (2 * k + 1) ^ 2 = 1 + 4 * (k ^ 2 + k) by ring,
      Nat.add_mul_div_left _ _ (by omega)]; simp
  · rw [show (2 * k + 1 + 1) ^ 2 = 4 * (k + 1) ^ 2 by ring, Nat.mul_div_right _ (by omega)]
  · rw [show 2 * k + 1 = 1 + 2 * k by ring, Nat.add_mul_div_left _ _ (by omega)]; simp
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.mul_div_right _ (by omega)]

private abbrev bpkPred (n m t : ℕ) : Prop :=
  1 ≤ t ∧ (m : ℤ) - (n : ℤ) ≤ ((t ^ 2 / 4 : ℕ) : ℤ) - (t : ℤ) - 1

private lemma exists_bpkParamT (n m : ℕ) : ∃ t : ℕ, bpkPred n m t := by
  refine ⟨2 * m + 6, by omega, ?_⟩
  rw [show 2 * m + 6 = 2 * (m + 3) by ring, (even_odd_div_identities (m + 3)).1]
  push_cast; nlinarith

/-- The parameter `t ≥ 1` of `BPK_{n,m}` in Example 5.2 (`arXiv:2405.15058v1`), defined as the
smallest positive integer satisfying `m - n ≤ ⌊t² / 4⌋ - t - 1`. -/
def bpkParamT (n m : ℕ) : ℕ :=
  @Nat.find (bpkPred n m) (fun _ ↦ inferInstance) (exists_bpkParamT n m)

/-- Specification of `bpkParamT`: `1 ≤ bpkParamT n m` and `m - n ≤ ⌊t² / 4⌋ - t - 1`. -/
theorem bpkParamT_spec (n m : ℕ) :
    1 ≤ bpkParamT n m ∧
      (m : ℤ) - (n : ℤ) ≤ (((bpkParamT n m) ^ 2 / 4 : ℕ) : ℤ) - (bpkParamT n m : ℤ) - 1 :=
  @Nat.find_spec (bpkPred n m) (fun _ ↦ inferInstance) (exists_bpkParamT n m)

/-- Minimality of `bpkParamT` among positive integers satisfying `m - n ≤ ⌊t² / 4⌋ - t - 1`. -/
theorem bpkParamT_min {n m t : ℕ} (ht1 : 1 ≤ t)
    (ht : (m : ℤ) - (n : ℤ) ≤ ((t ^ 2 / 4 : ℕ) : ℤ) - (t : ℤ) - 1) : bpkParamT n m ≤ t :=
  @Nat.find_min' (bpkPred n m) (fun _ ↦ inferInstance) (exists_bpkParamT n m) t ⟨ht1, ht⟩

/-- At `(n, m) = (2, 1)`, `bpkParamT 2 1 = 4` and `n - t + 1 = -1` in `ℤ`, documenting why the
three-tail block decomposition `BPK_{n,m}` requires `3 ≤ n` while `(2, 1)` is realized by `P_2`. -/
theorem bpk_param_boundary_two_one :
    bpkParamT 2 1 = 4 ∧ ((2 : ℤ) - (bpkParamT 2 1 : ℤ) + 1 = -1) := by
  have hle4 : bpkParamT 2 1 ≤ 4 := bpkParamT_min (by omega) (by decide)
  obtain ⟨ht1, hineq⟩ := bpkParamT_spec 2 1
  have heq : bpkParamT 2 1 = 4 := by interval_cases bpkParamT 2 1 <;> norm_num at hineq; rfl
  exact ⟨heq, by rw [heq]; norm_num⟩

private lemma four_le_bpkParamT_of_ge {n m : ℕ} (hn1 : 1 ≤ n) (hmn : n - 1 ≤ m) :
    4 ≤ bpkParamT n m := by
  obtain ⟨ht1, hineq⟩ := bpkParamT_spec n m
  by_contra hlt; have : bpkParamT n m ≤ 3 := by omega
  interval_cases bpkParamT n m <;> norm_num at hineq <;> omega

/-- For `3 ≤ n` and `n - 1 ≤ m ≤ n ^ 2 / 4`, `4 ≤ bpkParamT n m ≤ n + 1`. -/
theorem bpkParamT_bounds {n m : ℕ} (hn : 3 ≤ n) (hmn : n - 1 ≤ m) (hm : m ≤ n ^ 2 / 4) :
    4 ≤ bpkParamT n m ∧ bpkParamT n m ≤ n + 1 := by
  have hstep : n ^ 2 / 4 + 2 ≤ (n + 1) ^ 2 / 4 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · obtain ⟨h1, h2, -⟩ := even_odd_div_identities k; rw [h1, h2]; omega
    · obtain ⟨-, h1, h2, -⟩ := even_odd_div_identities k; rw [h1, h2]; nlinarith
  exact ⟨four_le_bpkParamT_of_ge (by omega) hmn, bpkParamT_min (by omega) (by omega)⟩

/-- The parameter `f(t) = ⌊t² / 4⌋ - t - (m - n)` of `BPK_{n,m}` in Example 5.2. -/
def bpkParamF (n m : ℕ) : ℕ := (bpkParamT n m) ^ 2 / 4 - bpkParamT n m + n - m

/-- Definitional unfolding of `bpkParamF`. -/
theorem bpkParamF_def (n m : ℕ) :
    bpkParamF n m = (bpkParamT n m) ^ 2 / 4 - bpkParamT n m + n - m := by rfl

private lemma quarter_sq_sub_prev (t : ℕ) (ht : 1 ≤ t) :
    t ^ 2 / 4 - (t - 1) ^ 2 / 4 = t / 2 := by
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · obtain ⟨h1, -, -, h3, -⟩ := even_odd_div_identities k
    have hsq : (2 * k - 1) ^ 2 = 1 + 4 * (k ^ 2 - k) := by
      zify [show 1 ≤ 2 * k by omega, show k ≤ k ^ 2 by nlinarith]; ring
    have h2 : (2 * k - 1) ^ 2 / 4 = k ^ 2 - k := by
      rw [hsq, Nat.add_mul_div_left _ _ (by omega)]; simp
    have : k ≤ k ^ 2 := by nlinarith
    rw [h1, h2, h3]; omega
  · obtain ⟨h0, h1, -, -, h4, -⟩ := even_odd_div_identities k
    rw [Nat.add_sub_cancel, h1, h0, h4]; omega

/-- Exact `ℤ` evaluation of `bpkParamF n m` when `1 ≤ n` and `n - 1 ≤ m`. -/
theorem coe_bpkParamF {n m : ℕ} (hn1 : 1 ≤ n) (hmn : n - 1 ≤ m) :
    ((bpkParamF n m : ℕ) : ℤ) =
      (((bpkParamT n m) ^ 2 / 4 : ℕ) : ℤ) - (bpkParamT n m : ℤ) - ((m : ℤ) - (n : ℤ)) := by
  have ht4 := four_le_bpkParamT_of_ge hn1 hmn
  have : 4 * bpkParamT n m ≤ (bpkParamT n m) ^ 2 := by nlinarith
  have := (bpkParamT_spec n m).2; rw [bpkParamF_def]; omega

/-- Bounds on `f(t)` in Example 5.2: `1 ≤ bpkParamF n m ≤ bpkParamT n m / 2 - 1`. -/
theorem bpkParamF_bounds {n m : ℕ} (hn1 : 1 ≤ n) (hmn : n - 1 ≤ m) :
    1 ≤ bpkParamF n m ∧ bpkParamF n m ≤ bpkParamT n m / 2 - 1 := by
  have ht4 := four_le_bpkParamT_of_ge hn1 hmn
  have hcoe := coe_bpkParamF hn1 hmn; have hspec := (bpkParamT_spec n m).2
  have hprev_not : ¬ ((m : ℤ) - (n : ℤ) ≤
      ((((bpkParamT n m - 1) ^ 2 / 4 : ℕ) : ℤ) - ((bpkParamT n m - 1 : ℕ) : ℤ) - 1)) :=
    fun hle ↦ by have := bpkParamT_min (t := bpkParamT n m - 1) (by omega) hle; omega
  have hdiff := quarter_sq_sub_prev (bpkParamT n m) (by omega)
  have := Nat.div_le_div_right (c := 4) (Nat.pow_le_pow_left (show bpkParamT n m - 1 ≤
    bpkParamT n m by omega) 2)
  omega

private lemma bpkParamA_eq_one_of_eq_succ {n m : ℕ} (hn : 3 ≤ n) (hmn : n - 1 ≤ m)
    (hm : m ≤ n ^ 2 / 4) (ht : bpkParamT n m = n + 1) :
    bpkParamT n m / 2 - bpkParamF n m = 1 := by
  have hnot_n : ¬ ((m : ℤ) - (n : ℤ) ≤ ((n ^ 2 / 4 : ℕ) : ℤ) - (n : ℤ) - 1) :=
    fun hle ↦ by have := bpkParamT_min (t := n) (by omega) hle; omega
  have hm_eq : m = n ^ 2 / 4 := by omega
  have hcoe := coe_bpkParamF (n := n) (m := m) (by omega) hmn
  have hdiff := quarter_sq_sub_prev (n + 1) (by omega)
  have := Nat.div_le_div_right (c := 4) (Nat.pow_le_pow_left (show n ≤ n + 1 by omega) 2)
  rw [ht, hm_eq] at hcoe ⊢; simp only [Nat.add_sub_cancel] at hdiff; omega

/-- The block-size list of `BPK_{n,m} = [K_1]^{n - t + 1} + K̄_a + K̄_b + K̄_c` in Example 5.2. -/
def bpkBlocks (n m : ℕ) : List ℕ :=
  List.replicate (n + 1 - bpkParamT n m) 1 ++
    [bpkParamT n m / 2 - bpkParamF n m, (bpkParamT n m + 1) / 2 - 1, bpkParamF n m]

/-- Definitional unfolding of `bpkBlocks`. -/
theorem bpkBlocks_def (n m : ℕ) :
    bpkBlocks n m = List.replicate (n + 1 - bpkParamT n m) 1 ++
      [bpkParamT n m / 2 - bpkParamF n m, (bpkParamT n m + 1) / 2 - 1, bpkParamF n m] := by rfl

@[simp] theorem length_bpkBlocks (n m : ℕ) :
    (bpkBlocks n m).length = n + 1 - bpkParamT n m + 3 := by simp [bpkBlocks_def]

/-- `bpkBlocks n m` always has at least `3` blocks. -/
theorem three_le_length_bpkBlocks (n m : ℕ) : 3 ≤ (bpkBlocks n m).length := by
  rw [length_bpkBlocks]; omega

/-- Every block size in `bpkBlocks n m` is positive whenever `1 ≤ n` and `n - 1 ≤ m`. -/
theorem bpkBlocks_pos {n m : ℕ} (hn1 : 1 ≤ n) (hmn : n - 1 ≤ m) :
    ∀ b ∈ bpkBlocks n m, 0 < b := by
  have ht4 := four_le_bpkParamT_of_ge hn1 hmn
  obtain ⟨hf1, hfle⟩ := bpkParamF_bounds hn1 hmn
  intro b hb; rw [bpkBlocks_def, List.mem_append] at hb
  rcases hb with hb | hb
  · rw [List.eq_of_mem_replicate hb]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> omega

private lemma bpkBlocks_zero_eq_one {n m : ℕ} (hn : 3 ≤ n) (hmn : n - 1 ≤ m)
    (hm : m ≤ n ^ 2 / 4) :
    (bpkBlocks n m)[0]'(by have := three_le_length_bpkBlocks n m; omega) = 1 := by
  obtain ⟨_, htle⟩ := bpkParamT_bounds hn hmn hm
  rcases eq_or_lt_of_le htle with ht | htlt
  · have ha1 := bpkParamA_eq_one_of_eq_succ hn hmn hm ht
    rw [ht] at ha1; simp [bpkBlocks_def, ht, ha1]
  · obtain ⟨d, hd⟩ : ∃ d, n + 1 - bpkParamT n m = d + 1 := ⟨n - bpkParamT n m, by omega⟩
    simp [bpkBlocks_def, hd]

/-- The extremal bipartite sequential sum `BPK_{n,m}` of Example 5.2 (`arXiv:2405.15058v1`). -/
def bpkGraph (n m : ℕ) :
    SimpleGraph (Σ i : Fin (bpkBlocks n m).length, Fin (bpkBlocks n m)[i]) :=
  SimpleGraph.seqSum (k := (bpkBlocks n m).length)
    (V := fun i ↦ Fin (bpkBlocks n m)[i]) (fun _ ↦ ⊥)

/-- Definitional unfolding of `bpkGraph`. -/
theorem bpkGraph_def (n m : ℕ) :
    bpkGraph n m = SimpleGraph.seqSum (k := (bpkBlocks n m).length)
      (V := fun i ↦ Fin (bpkBlocks n m)[i]) (fun _ ↦ ⊥) := by rfl

/-- Decidable adjacency instance on `bpkGraph n m`. -/
instance instDecidableRelBpkGraphAdj (n m : ℕ) : DecidableRel (bpkGraph n m).Adj := by
  rw [bpkGraph_def]; exact SimpleGraph.instDecidableRelSeqSumAdj _

@[simp] theorem bpkGraph_adj_iff {n m : ℕ}
    {u v : Σ i : Fin (bpkBlocks n m).length, Fin (bpkBlocks n m)[i]} :
    (bpkGraph n m).Adj u v ↔ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  rw [bpkGraph_def, SimpleGraph.seqSum_def]; simp

private lemma natAbs_sub_le_walk_length_seqSum_bot {k : ℕ} {bs : Fin k → ℕ}
    {u v : Σ i : Fin k, Fin (bs i)}
    (p : (SimpleGraph.seqSum (V := fun i ↦ Fin (bs i)) (fun _ ↦ ⊥)).Walk u v) :
    Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b _ hadj q ih =>
    rw [SimpleGraph.seqSum_def] at hadj; simp only [bot_adj, and_false, exists_false, false_or]
      at hadj; rw [Walk.length_cons]; rcases hadj with h | h <;> omega

private lemma exists_walk_length_eq_sub_seqSum_bot {k : ℕ} {bs : Fin k → ℕ}
    (hbs : ∀ i, 0 < bs i) : ∀ (d : ℕ) (u v : Σ i : Fin k, Fin (bs i)),
      u.1.val + d + 1 = v.1.val →
      ∃ p : (SimpleGraph.seqSum (V := fun i ↦ Fin (bs i)) (fun _ ↦ ⊥)).Walk u v, p.length = d + 1
  | 0, u, v, huv =>
    ⟨Walk.cons ((seqSum_adj_of_ne (Fin.ne_of_val_ne (by omega))).mpr (Or.inl huv)) .nil, rfl⟩
  | d + 1, u, v, huv => by
    let w : Σ i : Fin k, Fin (bs i) := ⟨⟨u.1.val + 1, by omega⟩, ⟨0, hbs _⟩⟩
    have hadj : (SimpleGraph.seqSum (V := fun i ↦ Fin (bs i)) (fun _ ↦ ⊥)).Adj u w :=
      (seqSum_adj_of_ne (Fin.ne_of_val_ne (by dsimp [w]; omega))).mpr (Or.inl rfl)
    obtain ⟨q, hq⟩ := exists_walk_length_eq_sub_seqSum_bot hbs d w v (by dsimp [w]; omega)
    exact ⟨Walk.cons hadj q, by simp [hq]⟩

/-- Exact shortest-path distance in `SimpleGraph.seqSum (fun _ ↦ ⊥)` with `2 ≤ k` positive blocks:
`0` if `u = v`, `2` if `u ≠ v ∧ u.1 = v.1`, and `|u.1 - v.1|` if `u.1 ≠ v.1`. -/
theorem dist_seqSum_bot {k : ℕ} {bs : Fin k → ℕ} (hk : 2 ≤ k) (hbs : ∀ i, 0 < bs i)
    (u v : Σ i : Fin k, Fin (bs i)) :
    (SimpleGraph.seqSum (V := fun i ↦ Fin (bs i)) (fun _ ↦ ⊥)).dist u v =
      if u = v then 0 else if u.1 = v.1 then 2 else Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) := by
  let H := SimpleGraph.seqSum (V := fun i ↦ Fin (bs i)) (fun i ↦ (⊥ : SimpleGraph (Fin (bs i))))
  have hconn : H.Connected := SimpleGraph.seqSum_connected (by omega)
    (fun i ↦ ⟨⟨0, hbs i⟩⟩) (fun _ ↦ by omega)
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hfst : u.1 = v.1
    · rw [ite_eq_right huv, ite_eq_left hfst]
      rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; dsimp at hfst; subst hfst
      have hnadj : ¬ H.Adj ⟨i, x⟩ ⟨i, y⟩ := by simp [H]
      have := hconn.pos_dist_of_ne huv
      have : H.dist ⟨i, x⟩ ⟨i, y⟩ ≠ 1 := fun h1 ↦ hnadj (dist_eq_one_iff_adj.mp h1)
      have hstep : ∀ (i' : Fin k), (i.val + 1 = i'.val ∨ i'.val + 1 = i.val) →
          H.dist ⟨i, x⟩ ⟨i, y⟩ ≤ 2 := fun i' hi' ↦ by
        let z : Σ l : Fin k, Fin (bs l) := ⟨i', ⟨0, hbs i'⟩⟩
        have h1 : H.Adj ⟨i, x⟩ z :=
          (seqSum_adj_of_ne (Fin.ne_of_val_ne (by dsimp [z]; omega))).mpr hi'
        have h2 : H.Adj z ⟨i, y⟩ :=
          (seqSum_adj_of_ne (Fin.ne_of_val_ne (by dsimp [z]; omega))).mpr hi'.symm
        exact (dist_le (Walk.cons h1 (Walk.cons h2 .nil))).trans (by simp)
      have : H.dist ⟨i, x⟩ ⟨i, y⟩ ≤ 2 :=
        if hi0 : i.val = 0 then hstep ⟨1, hk⟩ (Or.inl (by dsimp; omega))
        else hstep ⟨i.val - 1, by omega⟩ (Or.inr (by dsimp; omega))
      change H.dist ⟨i, x⟩ ⟨i, y⟩ = 2; omega
    · rw [ite_eq_right huv, ite_eq_right hfst]
      change H.dist u v = Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ))
      refine le_antisymm ?_ ?_
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hfst) with hlt | hgt
        · obtain ⟨p, hp⟩ := exists_walk_length_eq_sub_seqSum_bot hbs
            (v.1.val - u.1.val - 1) u v (by omega)
          exact (dist_le p).trans (by omega)
        · obtain ⟨p, hp⟩ := exists_walk_length_eq_sub_seqSum_bot hbs
            (u.1.val - v.1.val - 1) v u (by omega)
          exact (dist_le p.reverse).trans (by rw [Walk.length_reverse, hp]; omega)
      · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
        exact (natAbs_sub_le_walk_length_seqSum_bot p).trans_eq hp

/-- For `3 ≤ n` and `n - 1 ≤ m ≤ n ^ 2 / 4`, `bpkGraph n m` has `n` vertices. -/
theorem card_bpkGraph_verts {n m : ℕ} (hn : 3 ≤ n) (hmn : n - 1 ≤ m) (hm : m ≤ n ^ 2 / 4) :
    Fintype.card (Σ i : Fin (bpkBlocks n m).length, Fin (bpkBlocks n m)[i]) = n := by
  obtain ⟨ht4, htle⟩ := bpkParamT_bounds hn hmn hm
  obtain ⟨_, hfle⟩ := bpkParamF_bounds (by omega) hmn
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  have hsum : ∑ i : Fin (bpkBlocks n m).length, (bpkBlocks n m)[i.val] = (bpkBlocks n m).sum := by
    rw [← List.sum_ofFn, List.ofFn_getElem]
  change ∑ i : Fin (bpkBlocks n m).length, (bpkBlocks n m)[i.val] = n
  rw [hsum, bpkBlocks_def, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one]
  simp only [List.sum_cons, List.sum_nil, add_zero]; omega

/-- For `1 ≤ n` and `n - 1 ≤ m`, `bpkGraph n m` is connected. -/
theorem bpkGraph_connected {n m : ℕ} (hn1 : 1 ≤ n) (hmn : n - 1 ≤ m) :
    (bpkGraph n m).Connected := by
  have hk3 := three_le_length_bpkBlocks n m; have hpos := bpkBlocks_pos hn1 hmn; rw [bpkGraph_def]
  exact seqSum_connected (by omega) (fun i ↦ ⟨⟨0, hpos _ (List.getElem_mem _)⟩⟩) (fun _ ↦ by omega)

/-- `bpkGraph n m` is bipartite for all `n, m : ℕ` (via block-index parity 2-coloring). -/
theorem bpkGraph_isBipartite (n m : ℕ) : (bpkGraph n m).IsBipartite := by
  refine ⟨⟨fun u ↦ ⟨u.1.val % 2, Nat.mod_lt _ (by omega)⟩, fun {u v} hadj heq ↦ ?_⟩⟩
  rw [bpkGraph_adj_iff] at hadj; have hval := congrArg Fin.val heq; dsimp at hval
  rcases hadj with h | h <;> omega

/-- `bpkGraph n m` is triangle-free (`CliqueFree 3`) for all `n, m : ℕ`. -/
theorem bpkGraph_cliqueFree_three (n m : ℕ) : (bpkGraph n m).CliqueFree 3 :=
  (bpkGraph_isBipartite n m).cliqueFree (by decide : 2 < 3)

private lemma sum_adj_replicate_append_three (L : List ℕ) (r a b c : ℕ)
    (hL : L = List.replicate r 1 ++ [a, b, c]) (hr0 : r = 0 → a = 1) :
    ((∑ i : Fin (L.length - 1), L[i.val] * L[i.val + 1] : ℕ) : ℤ) =
      (r : ℤ) - 1 + (a : ℤ) + (a : ℤ) * (b : ℤ) + (b : ℤ) * (c : ℤ) := by
  subst hL; let M := List.replicate r 1 ++ [a, b, c]
  have hlen : M.length - 1 = r + 2 := by simp [M]
  have hcongr : (∑ i : Fin (M.length - 1), M[i.val] * M[i.val + 1]) =
      ∑ i : Fin (r + 2), M[i.val]'(by simp [M]; omega) * M[i.val + 1]'(by simp [M]) :=
    Fin.sum_congr' (fun i : Fin (r + 2) ↦
      M[i.val]'(by simp [M]; omega) * M[i.val + 1]'(by simp [M])) hlen
  rw [hcongr, Fin.sum_univ_add, Fin.sum_univ_two]
  have htail : M[r]'(by simp [M]) * M[r + 1]'(by simp [M]) +
      M[r + 1]'(by simp [M]) * M[r + 2]'(by simp [M]) = a * b + b * c := by simp [M]
  simp only [Fin.val_natAdd, Fin.val_zero, Fin.val_one, add_zero, htail]
  rcases r with _ | d
  · have ha1 := hr0 rfl; simp [ha1]
  · rw [Fin.sum_univ_castSucc]
    have hfront : (∑ i : Fin d, M[i.val]'(by simp [M]; omega) *
        M[i.val + 1]'(by simp [M]; omega)) = d := by
      have h1 : ∀ i : Fin d,
          M[i.val]'(by simp [M]; omega) * M[i.val + 1]'(by simp [M]; omega) = 1 := fun i ↦ by
        simp [M, List.getElem_append_left, show i.val < d + 1 by omega,
          show i.val + 1 < d + 1 by omega]
      simp [h1]
    have hmid : M[d]'(by simp [M]; omega) * M[d + 1]'(by simp [M]) = a := by
      simp [M, List.getElem_append_left]
    simp only [Fin.val_castAdd, Fin.val_castSucc, Fin.val_last]; rw [hfront, hmid]; push_cast; ring

/-- For `3 ≤ n` and `n - 1 ≤ m ≤ n ^ 2 / 4`, `bpkGraph n m` has exactly `m` edges. -/
theorem card_edgeFinset_bpkGraph {n m : ℕ} (hn : 3 ≤ n) (hmn : n - 1 ≤ m)
    (hm : m ≤ n ^ 2 / 4) : (bpkGraph n m).edgeFinset.card = m := by
  obtain ⟨ht4, htle⟩ := bpkParamT_bounds hn hmn hm
  obtain ⟨_, hfle⟩ := bpkParamF_bounds (by omega) hmn
  have hcoeF := coe_bpkParamF (by omega) hmn
  have hcard_eq : (bpkGraph n m).edgeFinset.card =
      ∑ i : Fin ((bpkBlocks n m).length - 1),
        (bpkBlocks n m)[i.val] * (bpkBlocks n m)[i.val + 1] := by
    let H := SimpleGraph.seqSum (k := (bpkBlocks n m).length)
      (V := fun i ↦ Fin (bpkBlocks n m)[i]) (fun _ ↦ ⊥)
    have hseq := @SimpleGraph.card_edgeFinset_seqSum (bpkBlocks n m).length
      (fun i ↦ Fin (bpkBlocks n m)[i]) (fun _ ↦ ⊥) _ _ (SimpleGraph.instDecidableRelSeqSumAdj _)
    have hcongr : (bpkGraph n m).edgeFinset.card =
        (@SimpleGraph.edgeFinset _ H (@SimpleGraph.fintypeEdgeSet _ _ _
          (SimpleGraph.instDecidableRelSeqSumAdj _))).card :=
      SimpleGraph.edgeFinset_card.trans SimpleGraph.edgeFinset_card.symm
    rw [hcongr, hseq,
      Finset.sum_eq_zero fun _ _ ↦ Finset.card_eq_zero.mpr (by ext; simp), zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.getElem_fin]
  rw [hcard_eq]
  have hr0 : n + 1 - bpkParamT n m = 0 → bpkParamT n m / 2 - bpkParamF n m = 1 := fun _ ↦
    bpkParamA_eq_one_of_eq_succ hn hmn hm (by omega)
  suffices hint : ((∑ i : Fin ((bpkBlocks n m).length - 1),
      (bpkBlocks n m)[i.val] * (bpkBlocks n m)[i.val + 1] : ℕ) : ℤ) = (m : ℤ) from
    Int.ofNat.inj hint
  rw [sum_adj_replicate_append_three (bpkBlocks n m) _ _ _ _ (bpkBlocks_def n m) hr0]
  rcases Nat.even_or_odd' (bpkParamT n m) with ⟨k, ht | ht⟩
  · obtain ⟨hsq, -, -, hd1, hd2, -⟩ := even_odd_div_identities k
    rw [ht, hsq] at hcoeF; rw [ht, hd1] at hfle; rw [ht, hd1, hd2]
    push_cast [show 2 * k ≤ n + 1 by omega, show bpkParamF n m ≤ k by omega, show 1 ≤ k by omega]
    push_cast at hcoeF; rw [hcoeF]; ring
  · obtain ⟨-, hsq, -, -, hd1, hd2⟩ := even_odd_div_identities k
    rw [ht, hsq] at hcoeF; rw [ht] at htle; rw [ht, hd1] at hfle; rw [ht, hd1, hd2]
    simp only [Nat.add_sub_cancel]
    push_cast [show 2 * k ≤ n by omega, show bpkParamF n m ≤ k by omega]
    push_cast at hcoeF; rw [hcoeF]; ring

/-- The leftmost vertex of `bpkGraph n m` (in block `0`), realizing remoteness in Example 5.2. -/
def bpkLeftVertex {n m : ℕ} (hn1 : 1 ≤ n) (hmn : n - 1 ≤ m) :
    Σ i : Fin (bpkBlocks n m).length, Fin (bpkBlocks n m)[i] :=
  ⟨⟨0, by have := three_le_length_bpkBlocks n m; omega⟩,
    ⟨0, bpkBlocks_pos hn1 hmn _ (List.getElem_mem _)⟩⟩

/-- Definitional unfolding of `bpkLeftVertex`. -/
theorem bpkLeftVertex_def {n m : ℕ} (hn1 : 1 ≤ n) (hmn : n - 1 ≤ m) :
    bpkLeftVertex hn1 hmn = ⟨⟨0, by have := three_le_length_bpkBlocks n m; omega⟩,
      ⟨0, bpkBlocks_pos hn1 hmn _ (List.getElem_mem _)⟩⟩ := by rfl

/-- **Equation (6)** (`\label{Eqn1}` in Example 5.2 of `arXiv:2405.15058v1`): exact transmission
of the leftmost vertex `bpkLeftVertex` in `bpkGraph n m`. -/
theorem transmission_bpkGraph_leftVertex {n m : ℕ} (hn : 3 ≤ n) (hmn : n - 1 ≤ m)
    (hm : m ≤ n ^ 2 / 4) :
    (bpkGraph n m).transmission (bpkLeftVertex (by omega) hmn) =
      (∑ i ∈ Finset.range (n + 1 - bpkParamT n m), i) +
        (n + 1 - bpkParamT n m) * (bpkParamT n m / 2 - bpkParamF n m) +
        (n + 2 - bpkParamT n m) * ((bpkParamT n m + 1) / 2 - 1) +
        (n + 3 - bpkParamT n m) * bpkParamF n m := by
  obtain ⟨_, htle⟩ := bpkParamT_bounds hn hmn hm
  have hk3 := three_le_length_bpkBlocks n m; have hpos := bpkBlocks_pos (by omega) hmn
  have hb0 := bpkBlocks_zero_eq_one hn hmn hm
  have hdist : ∀ (j : Fin (bpkBlocks n m).length) (y : Fin (bpkBlocks n m)[j]),
      (bpkGraph n m).dist (bpkLeftVertex (by omega) hmn) ⟨j, y⟩ = j.val := by
    rintro ⟨jv, hjlt⟩ y
    rw [bpkGraph_def, bpkLeftVertex_def,
      dist_seqSum_bot (k := (bpkBlocks n m).length) (bs := fun i ↦ (bpkBlocks n m)[i])
        (by omega) (fun i ↦ hpos _ (List.getElem_mem _))]
    by_cases hj0 : jv = 0
    · subst hj0; have hylt : y.val < (bpkBlocks n m)[0]'hjlt := y.isLt
      have hveq : (⟨⟨0, by omega⟩, ⟨0, hpos _ (List.getElem_mem _)⟩⟩ :
          Σ i : Fin (bpkBlocks n m).length, Fin (bpkBlocks n m)[i]) = ⟨⟨0, hjlt⟩, y⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext (show 0 = y.val by omega)))
      simp [hveq]
    · have hne_fst : (⟨0, by omega⟩ : Fin (bpkBlocks n m).length) ≠ ⟨jv, hjlt⟩ :=
        Fin.ne_of_val_ne (Ne.symm hj0)
      have hne_v : (⟨⟨0, by omega⟩, ⟨0, hpos _ (List.getElem_mem _)⟩⟩ :
          Σ i : Fin (bpkBlocks n m).length, Fin (bpkBlocks n m)[i]) ≠ ⟨⟨jv, hjlt⟩, y⟩ :=
        fun h ↦ hne_fst (congrArg Sigma.fst h)
      rw [ite_eq_right hne_v, ite_eq_right hne_fst]; dsimp; omega
  rw [SimpleGraph.transmission_def, Fintype.sum_sigma,
    show (∑ j : Fin (bpkBlocks n m).length, ∑ y : Fin (bpkBlocks n m)[j],
      (bpkGraph n m).dist (bpkLeftVertex (by omega) hmn) ⟨j, y⟩) =
      ∑ j : Fin (bpkBlocks n m).length, j.val * (bpkBlocks n m)[j.val] from
      Finset.sum_congr rfl fun j _ ↦ by simp [hdist j, mul_comm]]
  let r := n + 1 - bpkParamT n m
  have hlen : (bpkBlocks n m).length = r + 3 := length_bpkBlocks n m
  have hcongr : (∑ j : Fin (bpkBlocks n m).length, j.val * (bpkBlocks n m)[j.val]) =
      ∑ j : Fin (r + 3), j.val * (bpkBlocks n m)[j.val]'(by rw [hlen]; exact j.isLt) :=
    Fin.sum_congr' (fun j ↦ j.val * (bpkBlocks n m)[j.val]'(by rw [hlen]; exact j.isLt)) hlen
  rw [hcongr, Fin.sum_univ_add, Fin.sum_univ_three]
  have hrep : (∑ i : Fin r, (Fin.castAdd 3 i).val *
      (bpkBlocks n m)[(Fin.castAdd 3 i).val]'(by rw [hlen]; omega)) = ∑ i ∈ Finset.range r, i := by
    have h1 : ∀ i : Fin r, (Fin.castAdd 3 i).val *
        (bpkBlocks n m)[(Fin.castAdd 3 i).val]'(by rw [hlen]; omega) = i.val := fun i ↦ by
      have hget : (bpkBlocks n m)[i.val]'(by rw [hlen]; omega) = 1 := by
        simp only [bpkBlocks_def]
        rw [List.getElem_append_left (by simp [r]), List.getElem_replicate]
      simp [hget]
    simp_rw [h1]; exact Fin.sum_univ_eq_sum_range id r
  simp only [hrep, Fin.val_natAdd, Fin.val_zero, Fin.val_one, Fin.val_two, add_zero,
    show (bpkBlocks n m)[r]'(by rw [hlen]; omega) = bpkParamT n m / 2 - bpkParamF n m by
      simp [bpkBlocks_def, r],
    show (bpkBlocks n m)[r + 1]'(by rw [hlen]; omega) = (bpkParamT n m + 1) / 2 - 1 by
      simp [bpkBlocks_def, r],
    show (bpkBlocks n m)[r + 2]'(by rw [hlen]; omega) = bpkParamF n m by simp [bpkBlocks_def, r]]
  rw [show r + 1 = n + 2 - bpkParamT n m by omega, show r + 2 = n + 3 - bpkParamT n m by omega]
  ring

/-- Algebraic evaluation of Equation (6) in Example 5.2 (`arXiv:2405.15058v1`, lines 967–969):
`2 * σ(v, BPK_{n,m}) + 4m = (n + 4)(n - 1)`. -/
theorem two_mul_transmission_bpkGraph_leftVertex {n m : ℕ} (hn : 3 ≤ n) (hmn : n - 1 ≤ m)
    (hm : m ≤ n ^ 2 / 4) :
    2 * (bpkGraph n m).transmission (bpkLeftVertex (by omega) hmn) + 4 * m =
      (n + 4) * (n - 1) := by
  obtain ⟨ht4, htle⟩ := bpkParamT_bounds hn hmn hm
  obtain ⟨_, hfle⟩ := bpkParamF_bounds (by omega) hmn
  have hcoeF := coe_bpkParamF (by omega) hmn
  rw [transmission_bpkGraph_leftVertex hn hmn hm]
  let r := n + 1 - bpkParamT n m
  have hgauss : 2 * ∑ i ∈ Finset.range r, i = r * (r - 1) := by
    rw [mul_comm, Finset.sum_range_id_mul_two]
  have hr_coe : (r : ℤ) = (n : ℤ) + 1 - bpkParamT n m := by omega
  have hr_int : ((r * (r - 1) : ℕ) : ℤ) =
      ((n : ℤ) + 1 - bpkParamT n m) * ((n : ℤ) - bpkParamT n m) := by
    rcases eq_or_lt_of_le htle with ht | htlt
    · simp [show r = 0 by omega, ht]
    · zify [show 1 ≤ r by omega, show bpkParamT n m ≤ n + 1 by omega]; rw [hr_coe]; ring
  change 2 * ((∑ i ∈ Finset.range r, i) + r * (bpkParamT n m / 2 - bpkParamF n m) +
    (n + 2 - bpkParamT n m) * ((bpkParamT n m + 1) / 2 - 1) +
    (n + 3 - bpkParamT n m) * bpkParamF n m) + 4 * m = (n + 4) * (n - 1)
  suffices hint : ((r * (r - 1) + 2 * r * (bpkParamT n m / 2 - bpkParamF n m) +
      2 * (n + 2 - bpkParamT n m) * ((bpkParamT n m + 1) / 2 - 1) +
      2 * (n + 3 - bpkParamT n m) * bpkParamF n m + 4 * m : ℕ) : ℤ) =
      (((n + 4) * (n - 1) : ℕ) : ℤ) by have := Int.ofNat.inj hint; linarith
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, hr_int]
  rcases Nat.even_or_odd' (bpkParamT n m) with ⟨k, ht | ht⟩
  · obtain ⟨hsq, -, -, hd1, hd2, -⟩ := even_odd_div_identities k
    rw [ht, hsq] at hcoeF; rw [ht] at hr_coe htle; rw [ht, hd1] at hfle; rw [ht, hd1, hd2]
    push_cast [show 2 * k ≤ n + 2 by omega, show 2 * k ≤ n + 3 by omega,
      show bpkParamF n m ≤ k by omega, show 1 ≤ k by omega, show 1 ≤ n by omega]
    push_cast at hr_coe hcoeF; rw [hr_coe, hcoeF]; ring
  · obtain ⟨-, hsq, -, -, hd1, hd2⟩ := even_odd_div_identities k
    rw [ht, hsq] at hcoeF; rw [ht] at hr_coe htle; rw [ht, hd1] at hfle; rw [ht, hd1, hd2]
    simp only [Nat.add_sub_cancel]
    push_cast [show 2 * k ≤ n + 1 by omega, show 2 * k ≤ n + 2 by omega,
      show bpkParamF n m ≤ k by omega, show 1 ≤ n by omega]
    push_cast at hr_coe hcoeF; rw [hr_coe, hcoeF]; ring

/-- **Example 5.2** (`arXiv:2405.15058v1`): for `3 ≤ n` and `n - 1 ≤ m ≤ n ^ 2 / 4`, `bpkGraph n m`
attains the remoteness upper bound `n / 2 + 2 - 2m / (n - 1)` of Theorem 5.1. -/
theorem remoteness_bpkGraph {n m : ℕ} (hn : 3 ≤ n) (hmn : n - 1 ≤ m) (hm : m ≤ n ^ 2 / 4) :
    (bpkGraph n m).remoteness = (n : ℝ) / 2 + 2 - 2 * (m : ℝ) / ((n : ℝ) - 1) := by
  have hcard := card_bpkGraph_verts hn hmn hm
  let _ : Nontrivial (Σ i : Fin (bpkBlocks n m).length, Fin (bpkBlocks n m)[i]) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hub := remoteness_le_of_triangleFree (bpkGraph_connected (by omega) hmn)
    (bpkGraph_cliqueFree_three n m) (card_edgeFinset_bpkGraph hn hmn hm)
  have hlb_avg := SimpleGraph.avgDist_le_remoteness (bpkGraph n m) (bpkLeftVertex (by omega) hmn)
  rw [hcard] at hub; rw [SimpleGraph.avgDist_def, hcard] at hlb_avg
  have hcast := congrArg (Nat.cast (R := ℝ)) (two_mul_transmission_bpkGraph_leftVertex hn hmn hm)
  push_cast [show 1 ≤ n by omega] at hcast
  have hden : (n : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))).ne'
  have havg_eq : ((bpkGraph n m).transmission (bpkLeftVertex (by omega) hmn) : ℝ) / ((n : ℝ) - 1) =
      (n : ℝ) / 2 + 2 - 2 * (m : ℝ) / ((n : ℝ) - 1) := by field_simp [hden]; linarith
  linarith

/-- **Sharpness of Theorem 5.1 on bipartite graphs** (`arXiv:2405.15058v1`, Section 5): for all
`2 ≤ n` and `n - 1 ≤ m ≤ n ^ 2 / 4`, there exists a connected bipartite (hence triangle-free)
graph on `Fin n` with `m` edges whose remoteness equals `n / 2 + 2 - 2m / (n - 1)`. -/
theorem exists_bipartite_remoteness_eq {n m : ℕ} (hn : 2 ≤ n) (hmn : n - 1 ≤ m)
    (hm : m ≤ n ^ 2 / 4) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsBipartite ∧ G.CliqueFree 3 ∧ G.edgeFinset.card = m ∧
        G.remoteness = (n : ℝ) / 2 + 2 - 2 * (m : ℝ) / ((n : ℝ) - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain rfl : m = 1 := by omega
    have hbip : (pathGraph 2).IsBipartite := ⟨⟨id, fun hadj heq ↦ hadj.ne heq⟩⟩
    have hconn2 : (pathGraph 2).Connected := ⟨fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact Reachable.refl _ | exact Adj.reachable (by decide)⟩
    refine ⟨pathGraph 2, inferInstance, hconn2, hbip, hbip.cliqueFree (by decide : 2 < 3),
      by decide, by rw [SimpleGraph.remoteness_pathGraph 2 (by omega)]; norm_num⟩
  · let e := Fintype.equivFinOfCardEq (card_bpkGraph_verts hn3 hmn hm)
    let G : SimpleGraph (Fin n) := (bpkGraph n m).comap e.symm
    let φ : bpkGraph n m ≃g G := ⟨e, by intro x y; simp [G]⟩
    obtain ⟨c⟩ := bpkGraph_isBipartite n m
    have hbip : G.IsBipartite := ⟨⟨fun i ↦ c (e.symm i), fun hadj ↦ c.valid hadj⟩⟩
    refine ⟨G, inferInstance, φ.connected_iff.mp (bpkGraph_connected (by omega) hmn),
      hbip, hbip.cliqueFree (by decide : 2 < 3),
      by rw [← φ.card_edgeFinset_eq, card_edgeFinset_bpkGraph hn3 hmn hm],
      by rw [← φ.remoteness_eq, remoteness_bpkGraph hn3 hmn hm]⟩

end Papers.arxiv_2405_15058
