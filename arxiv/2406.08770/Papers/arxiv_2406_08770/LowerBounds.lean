module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randy Davila, "Lower bounds for the total
   (distance) $k$-domination number of a graph", arXiv:2406.08770,
   https://arxiv.org/abs/2406.08770. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08770.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for the Total Distance $k$-Domination Number

This module formalizes Section 3 ("Lower Bounds for $\gamma_k^t(G)$") of Randy Davila,
*Lower bounds for the total (distance) $k$-domination number of a graph* (`arXiv:2406.08770`),
under standard Lean axioms:

1. **Degree-sequence index lower bound (`thm_sub_domination`)**: for $k \ge 1$ and any finite
   isolate-free graph $G$, $\mathrm{sub}_k^t(G) \le \gamma_k^t(G)$.
2. **Order and maximum $k$-degree lower bound (`cor_order_and_degree_mul`,
   `cor_order_and_degree`)**: for $k \ge 1$ and any finite isolate-free graph $G$ of order $n$ and
   maximum $k$-degree $\Delta_k(G)$, $n \le \gamma_k^t(G)\,\Delta_k(G)$ and
   $n / \Delta_k(G) \le \gamma_k^t(G)$.
3. **Geodesic $k$-domination caps (`claim_at_most_2k_add_one`,
   `claim_at_most_2k_of_mem_support`, `claim_at_most_2k_of_isTree`)**: any vertex $q$ in a
   connected graph $k$-dominates at most $2k + 1$ vertices along a shortest walk, at most $2k$
   vertices when $q$ lies on that shortest walk, and at most $2k$ vertices along the unique path
   between any two vertices in a tree.
4. **Diameter lower bound (`thm_diam_mul`, `thm_diam`)**: for $k \ge 1$ and any nontrivial finite
   connected graph $G$, $\mathrm{diam}(G) + 1 \le 2k\,\gamma_k^t(G)$ and
   $(\mathrm{diam}(G) + 1) / (2k) \le \gamma_k^t(G)$.
5. **Radius lower bound (`thm_radius_mul`, `thm_radius`)**: for $k \ge 1$ and any nontrivial
   finite connected graph $G$, $\mathrm{rad}(G) \le k\,\gamma_k^t(G)$ and
   $\mathrm{rad}(G) / k \le \gamma_k^t(G)$.

## Main declarations

- `Papers.arxiv_2406_08770.thm_sub_domination`
- `Papers.arxiv_2406_08770.cor_order_and_degree_mul`
- `Papers.arxiv_2406_08770.cor_order_and_degree`
- `Papers.arxiv_2406_08770.claim_at_most_2k_add_one`
- `Papers.arxiv_2406_08770.claim_at_most_2k_of_mem_support`
- `Papers.arxiv_2406_08770.claim_at_most_2k_of_isTree`
- `Papers.arxiv_2406_08770.thm_diam_mul`
- `Papers.arxiv_2406_08770.thm_diam`
- `Papers.arxiv_2406_08770.thm_radius_mul`
- `Papers.arxiv_2406_08770.thm_radius`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.08770`):
- Theorem 3 (L303--308): `thm_sub_domination`.
- Corollary 4 (L327--332): `cor_order_and_degree_mul`, `cor_order_and_degree`.
- Claim 2 (L353--355): `claim_at_most_2k_add_one`,
  `claim_at_most_2k_of_mem_support`, `claim_at_most_2k_of_isTree`.
- Theorem 5 (L344--349): `thm_diam_mul`, `thm_diam`.
- Theorem 6 (L368--373): `thm_radius_mul`, `thm_radius`.
-/

@[expose] public section

namespace Papers.arxiv_2406_08770

/-! ### 1. Sub-Total Distance $k$-Domination and Maximum $k$-Degree Bounds -/

section DegreeBounds

/-- For `1 ≤ k` and any finite isolate-free graph `G`, the sub-total distance `k`-domination
number `subTotalDistDomNum G k` is a lower bound on `G.totalDistDomNum k`. -/
theorem thm_sub_domination {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (hk : 1 ≤ k) (hG : G.HasNoIsolatedVertices) :
    subTotalDistDomNum G k ≤ G.totalDistDomNum k := by
  classical
  obtain ⟨S, hS_dom, hS_card⟩ :=
    SimpleGraph.exists_isTotalDistDominatingSet_card_eq_totalDistDomNum
      (hG.graphPower_of_one_le hk)
  rw [SimpleGraph.isTotalDistDominatingSet_def,
    PaperLib.SimpleGraph.isTotalDominatingSet_iff] at hS_dom
  let U : Finset V := S.biUnion fun s ↦ Finset.univ.filter ((G.graphPower k).Adj s)
  have hU_univ : U = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
    obtain ⟨s, hs, hadj⟩ := hS_dom v
    exact Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_coe.mp hs, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj.symm⟩⟩
  have hsum : Fintype.card V ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < G.totalDistDomNum k),
        G.sortedDistDegreeSeqDesc k i := by
    calc
      Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ = U.card := by rw [hU_univ]
      _ ≤ ∑ s ∈ S, (Finset.univ.filter ((G.graphPower k).Adj s)).card := Finset.card_biUnion_le
      _ = ∑ s ∈ S, (G.graphPower k).relDegree s Finset.univ :=
          Finset.sum_congr rfl fun s _ ↦ (SimpleGraph.relDegree_eq_card_filter _ _ _).symm
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < S.card),
            G.sortedDistDegreeSeqDesc k i :=
          G.sum_relDegree_le_sum_filter_sortedDistDegreeSeqDesc k S
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < G.totalDistDomNum k),
            G.sortedDistDegreeSeqDesc k i := by
          rw [hS_card]
  exact subTotalDistDomNum_le_of_le_sum hsum

private lemma card_filter_val_lt_le (n j : ℕ) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < j)).card ≤ j := by
  let emb : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hsub : (Finset.univ.filter (fun i : Fin n ↦ i.val < j)).map emb ⊆ Finset.range j := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  calc
    (Finset.univ.filter (fun i : Fin n ↦ i.val < j)).card
        = ((Finset.univ.filter (fun i : Fin n ↦ i.val < j)).map emb).card :=
          (Finset.card_map emb).symm
    _ ≤ (Finset.range j).card := Finset.card_le_card hsub
    _ = j := Finset.card_range j

/-- Multiplicative form of the order and maximum `k`-degree lower bound: for `1 ≤ k` and any
finite isolate-free graph `G`, `Fintype.card V ≤ G.totalDistDomNum k * (G.graphPower k).maxDegree`.
-/
theorem cor_order_and_degree_mul {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    [DecidableRel (G.graphPower k).Adj] (hk : 1 ≤ k) (hG : G.HasNoIsolatedVertices) :
    Fintype.card V ≤ G.totalDistDomNum k * (G.graphPower k).maxDegree := by
  cases isEmpty_or_nonempty V with
  | inl _ => simp
  | inr _ =>
    let j := subTotalDistDomNum G k
    have hdeg_le : ∀ i : Fin (Fintype.card V),
        G.sortedDistDegreeSeqDesc k i ≤ (G.graphPower k).maxDegree := fun i ↦
      (G.antitone_sortedDistDegreeSeqDesc k (Fin.zero_le i)).trans_eq
        (G.sortedDistDegreeSeqDesc_zero_eq_maxDegree k)
    calc
      Fintype.card V
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < j),
              G.sortedDistDegreeSeqDesc k i :=
            card_le_sum_subTotalDistDomNum hk hG
      _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < j),
            (G.graphPower k).maxDegree :=
          Finset.sum_le_sum fun i _ ↦ hdeg_le i
      _ = (Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.val < j)).card *
            (G.graphPower k).maxDegree := by simp
      _ ≤ j * (G.graphPower k).maxDegree :=
          Nat.mul_le_mul_right _ (card_filter_val_lt_le (Fintype.card V) j)
      _ ≤ G.totalDistDomNum k * (G.graphPower k).maxDegree :=
          Nat.mul_le_mul_right _ (thm_sub_domination hk hG)

/-- Division form of the order and maximum `k`-degree lower bound: for `1 ≤ k` and any finite
isolate-free graph `G`,
`(Fintype.card V : ℝ) / ((G.graphPower k).maxDegree : ℝ) ≤ (G.totalDistDomNum k : ℝ)`. -/
theorem cor_order_and_degree {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    [DecidableRel (G.graphPower k).Adj] (hk : 1 ≤ k) (hG : G.HasNoIsolatedVertices) :
    (Fintype.card V : ℝ) / ((G.graphPower k).maxDegree : ℝ) ≤ (G.totalDistDomNum k : ℝ) := by
  cases isEmpty_or_nonempty V with
  | inl _ => simp
  | inr _ =>
    have hmax_pos : (0 : ℝ) < ((G.graphPower k).maxDegree : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one
        (PaperLib.SimpleGraph.HasNoIsolatedVertices.one_le_maxDegree
          (hG.graphPower_of_one_le hk))
    rw [div_le_iff₀ hmax_pos]
    exact_mod_cast cor_order_and_degree_mul hk hG

end DegreeBounds

/-! ### 2. Geodesic $k$-Domination Caps and Diameter--Radius Lower Bounds -/

section MetricBounds

private lemma dist_add_dist_eq_of_mem_shortest_walk {V : Type*} {G : SimpleGraph V}
    {u v w : V} {p : G.Walk u v} (hp : p.length = G.dist u v) (hw : w ∈ p.support) :
    G.dist u w + G.dist w v = G.dist u v := by
  obtain ⟨ru, rv, hp_eq⟩ := (SimpleGraph.Walk.nil_isSubwalk_iff_exists p).mp
    ((SimpleGraph.Walk.isSubwalk_nil_iff_mem_support p).mpr hw)
  have hru : ru.length = G.dist u w :=
    SimpleGraph.length_eq_dist_of_subwalk hp (SimpleGraph.Walk.isSubwalk_of_append_left hp_eq)
  have hrv : rv.length = G.dist w v :=
    SimpleGraph.length_eq_dist_of_subwalk hp (SimpleGraph.Walk.isSubwalk_of_append_right hp_eq)
  have hlen : p.length = ru.length + rv.length := by
    rw [hp_eq, SimpleGraph.Walk.length_append]
  omega

private lemma dist_ordered_on_shortest_walk {V : Type*} {G : SimpleGraph V}
    {u v w₁ w₂ : V} {p : G.Walk u v} (hp : p.length = G.dist u v)
    (hw₁ : w₁ ∈ p.support) (hw₂ : w₂ ∈ p.support) (hle : G.dist u w₁ ≤ G.dist u w₂) :
    G.dist u w₁ + G.dist w₁ w₂ = G.dist u w₂ := by
  obtain ⟨ru, rv, hp_eq⟩ := (SimpleGraph.Walk.nil_isSubwalk_iff_exists p).mp
    ((SimpleGraph.Walk.isSubwalk_nil_iff_mem_support p).mpr hw₂)
  have hru : ru.length = G.dist u w₂ :=
    SimpleGraph.length_eq_dist_of_subwalk hp (SimpleGraph.Walk.isSubwalk_of_append_left hp_eq)
  have hrv : rv.length = G.dist w₂ v :=
    SimpleGraph.length_eq_dist_of_subwalk hp (SimpleGraph.Walk.isSubwalk_of_append_right hp_eq)
  have hw₁_mem : w₁ ∈ (ru.append rv).support := hp_eq ▸ hw₁
  rcases (SimpleGraph.Walk.mem_support_append_iff ru rv).mp hw₁_mem with h1 | h2
  · exact dist_add_dist_eq_of_mem_shortest_walk hru h1
  · have hrv_add := dist_add_dist_eq_of_mem_shortest_walk hrv h2
    have hp₁ := dist_add_dist_eq_of_mem_shortest_walk hp hw₁
    have hp₂ := dist_add_dist_eq_of_mem_shortest_walk hp hw₂
    have hcomm : G.dist w₂ w₁ = G.dist w₁ w₂ := SimpleGraph.dist_comm
    omega

private lemma injOn_dist_of_shortest_walk {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v)
    {Q : Finset V} (hQP : ∀ w ∈ Q, w ∈ p.support) :
    Set.InjOn (G.dist u) (Q : Set V) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hadd := dist_ordered_on_shortest_walk hp
    (hQP w₁ (Finset.mem_coe.mp hw₁)) (hQP w₂ (Finset.mem_coe.mp hw₂)) heq.le
  have hzero : G.dist w₁ w₂ = 0 := by omega
  exact hconn.dist_eq_zero_iff.mp hzero

/-- General geodesic `k`-domination cap: in any connected graph `G`, a vertex `q` `k`-dominates at
most `2 * k + 1` vertices along any shortest `(u, v)`-walk `p`. -/
theorem claim_at_most_2k_add_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) (q : V) (k : ℕ) (Q : Finset V)
    (hQP : ∀ w ∈ Q, w ∈ p.support) (hQk : ∀ w ∈ Q, 1 ≤ G.dist q w ∧ G.dist q w ≤ k) :
    Q.card ≤ 2 * k + 1 := by
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · simp
  · let I : Finset ℕ := Q.image (G.dist u)
    have hIne : I.Nonempty := hQne.image _
    let m : ℕ := I.min' hIne
    obtain ⟨w₀, hw₀, hw₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem I hIne)
    have hsub : I ⊆ Finset.Icc m (m + 2 * k) := by
      intro d hd
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
      have hm_le : m ≤ G.dist u w := Finset.min'_le I (G.dist u w) hd
      have hord := dist_ordered_on_shortest_walk hp (hQP w₀ hw₀) (hQP w hw) (hw₀_eq ▸ hm_le)
      have htri : G.dist w₀ w ≤ G.dist w₀ q + G.dist q w := hconn.dist_triangle
      have hcomm : G.dist w₀ q = G.dist q w₀ := SimpleGraph.dist_comm
      have hk₀ := (hQk w₀ hw₀).2
      have hkw := (hQk w hw).2
      exact Finset.mem_Icc.mpr ⟨hm_le, by omega⟩
    calc
      Q.card = I.card :=
        (Finset.card_image_of_injOn (injOn_dist_of_shortest_walk hconn hp hQP)).symm
      _ ≤ (Finset.Icc m (m + 2 * k)).card := Finset.card_le_card hsub
      _ = 2 * k + 1 := by rw [Nat.card_Icc]; omega

/-- On-walk geodesic `k`-domination cap: in any connected graph `G`, a vertex `q` lying on a
shortest `(u, v)`-walk `p` `k`-dominates at most `2 * k` vertices along `p`. -/
theorem claim_at_most_2k_of_mem_support {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) (q : V) (k : ℕ) (Q : Finset V)
    (hQP : ∀ w ∈ Q, w ∈ p.support) (hQk : ∀ w ∈ Q, 1 ≤ G.dist q w ∧ G.dist q w ≤ k)
    (hqP : q ∈ p.support) : Q.card ≤ 2 * k := by
  let I : Finset ℕ := Q.image (G.dist u)
  let target : Finset ℕ :=
    (Finset.Icc (G.dist u q - k) (G.dist u q + k)).erase (G.dist u q)
  have hsub : I ⊆ target := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hw_supp := hQP w hw
    obtain ⟨hw_ge, hw_le⟩ := hQk w hw
    rcases le_total (G.dist u w) (G.dist u q) with hle | hle
    · have hord := dist_ordered_on_shortest_walk hp hw_supp hqP hle
      have hcomm : G.dist w q = G.dist q w := SimpleGraph.dist_comm
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    · have hord := dist_ordered_on_shortest_walk hp hqP hw_supp hle
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hq_mem : G.dist u q ∈ Finset.Icc (G.dist u q - k) (G.dist u q + k) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc
    Q.card = I.card :=
      (Finset.card_image_of_injOn (injOn_dist_of_shortest_walk hconn hp hQP)).symm
    _ ≤ target.card := Finset.card_le_card hsub
    _ = (Finset.Icc (G.dist u q - k) (G.dist u q + k)).card - 1 :=
      Finset.card_erase_of_mem hq_mem
    _ ≤ 2 * k := by rw [Nat.card_Icc]; omega

/-- Tree geodesic `k`-domination cap: in any tree `T`, any vertex `q` `k`-dominates at most
`2 * k` vertices along the unique `(u, v)`-path in `T`. -/
theorem claim_at_most_2k_of_isTree {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v q : V) (k : ℕ) (Q : Finset V) (hQP : ∀ w ∈ Q, w ∈ (hT.uniquePath u v).support)
    (hQk : ∀ w ∈ Q, 1 ≤ T.dist q w ∧ T.dist q w ≤ k) : Q.card ≤ 2 * k :=
  hT.card_distDom_support_le_two_mul u v q k Q hQP hQk

/-- Multiplicative form of the diameter lower bound: for `1 ≤ k` and any nontrivial finite
connected graph `G`, `G.diam + 1 ≤ 2 * k * G.totalDistDomNum k`. -/
theorem thm_diam_mul {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) :
    G.diam + 1 ≤ 2 * k * G.totalDistDomNum k := by
  classical
  obtain ⟨T, hTG, hT, hdom_eq⟩ := lem_spanning_tree hconn hk
  have hT_ediam : T.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hT.connected
  have hdiam_le : G.diam ≤ T.diam := SimpleGraph.diam_anti_of_ediam_ne_top hTG hT_ediam
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  let p : T.Walk u v := hT.uniquePath u v
  have hp_dist : p.length = T.dist u v := hT.uniquePath_length_eq_dist u v
  have hp_isPath : p.IsPath := p.isPath_of_length_eq_dist hp_dist
  let P : Finset V := p.support.toFinset
  have hP_card : P.card = T.diam + 1 := by
    calc
      P.card = p.support.length := List.toFinset_card_of_nodup hp_isPath.support_nodup
      _ = p.length + 1 := SimpleGraph.Walk.length_support p
      _ = T.diam + 1 := by rw [hp_dist, huv]
  have hT_noiso : (T.graphPower k).HasNoIsolatedVertices :=
    (PaperLib.SimpleGraph.HasNoIsolatedVertices.connected hT.connected).graphPower_of_one_le hk
  obtain ⟨S, hS_dom, hS_card⟩ :=
    SimpleGraph.exists_isTotalDistDominatingSet_card_eq_totalDistDomNum hT_noiso
  let F : V → Finset V := fun q ↦ P.filter fun w ↦ 1 ≤ T.dist q w ∧ T.dist q w ≤ k
  have hcover : P ⊆ S.biUnion F := fun w hwP ↦ by
    obtain ⟨q, hqS, h1, hk_ed⟩ :=
      (SimpleGraph.isTotalDistDominatingSet_iff_one_le_edist.mp hS_dom) w
    have hed_eq : T.edist w q = (T.dist q w : ℕ∞) := by
      rw [← (hT.connected w q).coe_dist_eq_edist, SimpleGraph.dist_comm]
    rw [hed_eq] at h1 hk_ed
    exact Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_coe.mp hqS, Finset.mem_filter.mpr ⟨hwP, Nat.cast_le.mp h1,
        Nat.cast_le.mp hk_ed⟩⟩
  have hF_le : ∀ q : V, (F q).card ≤ 2 * k := fun q ↦
    claim_at_most_2k_of_isTree hT u v q k (F q)
      (fun w hw ↦ List.mem_toFinset.mp (Finset.mem_filter.mp hw).1)
      (fun w hw ↦ (Finset.mem_filter.mp hw).2)
  calc
    G.diam + 1 ≤ T.diam + 1 := Nat.add_le_add_right hdiam_le 1
    _ = P.card := hP_card.symm
    _ ≤ (S.biUnion F).card := Finset.card_le_card hcover
    _ ≤ ∑ q ∈ S, (F q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ S, 2 * k := Finset.sum_le_sum fun q _ ↦ hF_le q
    _ = S.card * (2 * k) := by simp
    _ = 2 * k * G.totalDistDomNum k := by rw [hS_card, hdom_eq, Nat.mul_comm]

/-- Division form of the diameter lower bound: for `1 ≤ k` and any nontrivial finite connected
graph `G`, `((G.diam + 1 : ℕ) : ℝ) / (2 * (k : ℝ)) ≤ (G.totalDistDomNum k : ℝ)`. -/
theorem thm_diam {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) :
    ((G.diam + 1 : ℕ) : ℝ) / (2 * (k : ℝ)) ≤ (G.totalDistDomNum k : ℝ) := by
  have hk_pos : (0 : ℝ) < 2 * (k : ℝ) := by
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [div_le_iff₀ hk_pos]
  have hcast : ((G.diam + 1 : ℕ) : ℝ) ≤ ((2 * k * G.totalDistDomNum k : ℕ) : ℝ) := by
    exact_mod_cast thm_diam_mul hconn hk
  calc
    ((G.diam + 1 : ℕ) : ℝ) ≤ ((2 * k * G.totalDistDomNum k : ℕ) : ℝ) := hcast
    _ = (G.totalDistDomNum k : ℝ) * (2 * (k : ℝ)) := by push_cast; ring

/-- Multiplicative form of the radius lower bound: for `1 ≤ k` and any nontrivial finite connected
graph `G`, `G.radius.toNat ≤ k * G.totalDistDomNum k`. -/
theorem thm_radius_mul {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) :
    G.radius.toNat ≤ k * G.totalDistDomNum k := by
  obtain ⟨T, hTG, hT, hdom_eq⟩ := lem_spanning_tree hconn hk
  have hrad_le : G.radius.toNat ≤ T.radius.toNat := hT.connected.radius_toNat_anti hTG
  have htree_rad : 2 * T.radius.toNat ≤ T.diam + 1 := hT.two_mul_radius_toNat_le_diam_add_one
  have htree_diam : T.diam + 1 ≤ 2 * k * T.totalDistDomNum k := thm_diam_mul hT.connected hk
  rw [hdom_eq, Nat.mul_assoc] at htree_diam
  omega

/-- Division form of the radius lower bound: for `1 ≤ k` and any nontrivial finite connected
graph `G`, `(G.radius.toNat : ℝ) / (k : ℝ) ≤ (G.totalDistDomNum k : ℝ)`. -/
theorem thm_radius {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : 1 ≤ k) :
    (G.radius.toNat : ℝ) / (k : ℝ) ≤ (G.totalDistDomNum k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  rw [div_le_iff₀ hk_pos]
  have hcast : (G.radius.toNat : ℝ) ≤ ((k * G.totalDistDomNum k : ℕ) : ℝ) := by
    exact_mod_cast thm_radius_mul hconn hk
  calc
    (G.radius.toNat : ℝ) ≤ ((k * G.totalDistDomNum k : ℕ) : ℝ) := hcast
    _ = (G.totalDistDomNum k : ℝ) * (k : ℝ) := by push_cast; ring

end MetricBounds

end Papers.arxiv_2406_08770
