module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Musawi, S. H. Jafari, "Connectivity
   of $3$-distance graphs", arXiv:2403.06132v1, https://arxiv.org/abs/2403.06132v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_06132.Basic

import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Trees with Connected $3$-Distance Graph

Complete characterization under standard Lean axioms of $3$-distance graph connectivity for
finite nontrivial trees in terms of inner-node distances, following S. R. Musawi and S. H. Jafari,
*Connectivity of $3$-distance graphs* (`arXiv:2403.06132v1`).

## Main declarations

- Acyclic Y-junction and transfer helpers: `junction_innerNode`, `not_connected_of_inv`,
  `connected_of_isom_ht`.
- Tree characterization: `distGraph_three_connected_iff_not_dvd_of_isTree`,
  `distGraph_three_connected_iff_of_isTree`.

## Source correspondence

Section 2 (`main.tex`, lines 168–187):
- `\label{the27}`: `distGraph_three_connected_iff_not_dvd_of_isTree`,
  `distGraph_three_connected_iff_of_isTree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_06132
open SimpleGraph

/-! ### 1. Acyclic Path Projection, Distance Splitting, and Y-Junction Inner Nodes -/
section AcyclicProjection
variable {V : Type*}
private lemma gcd_three_eq_one_of_not_dvd {t : ℕ} (h : ¬ 3 ∣ t) : Nat.gcd t 3 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases (by omega : t % 3 = 1 ∨ t % 3 = 2) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> decide
private lemma not_dvd_three_iff_exists_mod {n : ℕ} :
    ¬ 3 ∣ n ↔ ∃ k : ℕ, n = 3 * k + 1 ∨ n = 3 * k + 2 :=
  ⟨fun h ↦ ⟨n / 3, by omega⟩, fun ⟨_, hk⟩ ↦ by omega⟩
private lemma acyclic_dist {H : SimpleGraph V} (hH : H.IsAcyclic) {u v : V} {p : H.Walk u v} (hp :
    p.IsPath) : H.dist u v = p.length := by
  obtain ⟨q, hq, hqlen⟩ := Reachable.exists_path_of_dist ⟨p⟩
  exact Subtype.mk.inj ((hH.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩) ▸ hqlen.symm
private lemma isPath_append_of_inter_eq {H : SimpleGraph V} {u v w : V} {p : H.Walk u v} {q : H.Walk
    v w} (hp : p.IsPath) (hq : q.IsPath) (hinter : ∀ z ∈ p.support, z ∈ q.support → z = v) :
    (p.append q).IsPath := by
  cases q with
  | nil => simpa using hp
  | @cons _ b _ hadj r =>
    obtain ⟨hr, hv_not⟩ := (Walk.cons_isPath_iff hadj r).mp hq
    rw [Walk.isPath_def, Walk.support_append]; change (p.support ++ r.support).Nodup
    exact List.nodup_append'.mpr ⟨hp.support_nodup, hr.support_nodup, List.disjoint_left.mpr
      fun z hzp hzr ↦ hv_not (hinter z hzp (List.mem_cons_of_mem v hzr) ▸ hzr)⟩
private lemma subpath_of_mem {H : SimpleGraph V} {a b : V} {P : H.Walk a b} (hP : P.IsPath) {w p :
    V} (hw : w ∈ P.support) (hp : p ∈ P.support) : ∃ q : H.Walk w p, q.IsPath ∧ ∀ z ∈ q.support, z ∈
    P.support := by
  classical
  have hp' : p ∈ ((P.takeUntil w hw).append (P.dropUntil w hw)).support := by
    rw [P.take_spec hw]; exact hp
  rw [Walk.support_append] at hp'; rcases List.mem_append.mp hp' with hp1 | hp2
  · refine ⟨((P.takeUntil w hw).dropUntil p hp1).reverse,
      ((hP.takeUntil hw).dropUntil hp1).reverse, fun z hz ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact (P.support_takeUntil_prefix_support hw).subset
      (((P.takeUntil w hw).support_dropUntil_suffix_support hp1).subset hz)
  · have hp_drop : p ∈ (P.dropUntil w hw).support := List.mem_of_mem_tail hp2
    exact ⟨(P.dropUntil w hw).takeUntil p hp_drop, (hP.dropUntil hw).takeUntil hp_drop,
      fun z hz ↦ (P.support_dropUntil_suffix_support hw).subset
        (((P.dropUntil w hw).support_takeUntil_prefix_support hp_drop).subset hz)⟩
private lemma exists_path_proj_prefix {H : SimpleGraph V} {a b x y : V} (P : H.Walk a b) {q : H.Walk
    x y} (hq : q.IsPath) (hy : y ∈ P.support) : ∃ (p : V) (_ : p ∈ P.support) (r₀ : H.Walk x p),
    r₀.IsPath ∧ (∀ z ∈ r₀.support, z ∈ q.support) ∧ (∀ z ∈ P.support, z ∈ r₀.support → z = p) := by
  classical
  induction q with
  | nil => exact ⟨_, hy, .nil, .nil, fun _ hz ↦ hz, fun z _ hz ↦ by simpa using hz⟩
  | @cons x _ _ hadj q' ih =>
    by_cases hx : x ∈ P.support
    · exact ⟨x, hx, .nil, .nil, fun z hz ↦ by simp at hz; simp [hz], fun z _ hz ↦ by simpa using hz⟩
    · obtain ⟨hq', hx_not⟩ := (Walk.cons_isPath_iff hadj q').mp hq
      obtain ⟨p, hp, r₀', hr₀', hsub, hinter⟩ := ih hq' hy
      refine ⟨p, hp, .cons hadj r₀', hr₀'.cons fun hm ↦ hx_not (hsub x hm),
        fun z hz ↦ ?_, fun z hzP hzr ↦ ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hzr'
        · exact Walk.start_mem_support _
        · exact List.mem_cons_of_mem x (hsub z hzr')
      · rcases List.mem_cons.mp hzr with rfl | hzr'
        · exact False.elim (hx hzP)
        · exact hinter z hzP hzr'
private lemma exists_acyclic_path_proj {H : SimpleGraph V} (hH : H.IsAcyclic) {a b : V} {P : H.Walk
    a b} (hP : P.IsPath) {x : V} (hrx : H.Reachable a x) : ∃ (p : V) (_ : p ∈ P.support) (r : H.Walk
    p x), r.IsPath ∧ (∀ z ∈ P.support, z ∈ r.support → z = p) ∧ (∀ w ∈ P.support, H.dist w x =
    H.dist w p + H.dist p x) := by
  classical
  obtain ⟨q, hq, _⟩ := hrx.symm.exists_path_of_dist
  obtain ⟨p, hp, r₀, hr₀, _, hinter₀⟩ := exists_path_proj_prefix P hq P.start_mem_support
  have hinter : ∀ z ∈ P.support, z ∈ r₀.reverse.support → z = p := fun z hzP hzr ↦ by
    rw [Walk.support_reverse, List.mem_reverse] at hzr; exact hinter₀ z hzP hzr
  refine ⟨p, hp, r₀.reverse, hr₀.reverse, hinter, fun w hw ↦ ?_⟩
  obtain ⟨qw, hqw, hqw_sub⟩ := subpath_of_mem hP hw hp
  have hjoin := isPath_append_of_inter_eq hqw hr₀.reverse fun z hzq hzr ↦
    hinter z (hqw_sub z hzq) hzr
  rw [acyclic_dist hH hjoin, Walk.length_append, acyclic_dist hH hqw, acyclic_dist hH hr₀.reverse]
private lemma adj_ne_start_of_two_le {H G : SimpleGraph V} (hHG : H ≤ G) {p z : V} {q : H.Walk p z}
    (hq : q.IsPath) (hlen : 2 ≤ q.length) : G.Adj p q.snd ∧ ∃ w : V, w ≠ p ∧ G.Adj q.snd w := by
  refine ⟨hHG (q.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))), q.getVert 2,
    fun heq ↦ ?_, by simpa [Walk.snd] using hHG (q.adj_getVert_succ (i := 1) (by omega))⟩
  have h02 : (0 : ℕ) = 2 := hq.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
    (by rw [Set.mem_ofPred_eq]; omega) (by simpa using heq.symm)
  omega
/-- Acyclic path-projection trichotomy: along a distance-$3$ step `F.dist x y = 3` from a vertex `x`
with `3 ∣ F.dist a x` in an acyclic subgraph `F ≤ G` where `a` has degree at least $2$ in `G`,
either `3 ∣ F.dist a y` or the junction `p` is an inner node of `G` with `¬ 3 ∣ F.dist p x`. -/
theorem junction_innerNode {F G : SimpleGraph V} (hFG : F ≤ G) (hFA : F.IsAcyclic) {a x y : V}
    (ha2 : ∃ z₁ z₂ : V, z₁ ≠ z₂ ∧ G.Adj a z₁ ∧ G.Adj a z₂) (hrx : F.Reachable a x) (hry :
    F.Reachable a y) (ha_div : 3 ∣ F.dist a x) (hxy : F.dist x y = 3) : 3 ∣ F.dist a y ∨ ∃ p : V,
    IsInnerNode G p ∧ F.Reachable a p ∧ F.dist a x = F.dist a p + F.dist p x ∧ ¬ 3 ∣ F.dist p x :=
    by
  classical
  obtain ⟨P, hP, hPlen⟩ := hrx.exists_path_of_dist
  obtain ⟨p, hp, r, hr, hinter, hdistP⟩ := exists_acyclic_path_proj hFA hP hry
  have hax : F.dist a x = F.dist a p + F.dist p x := by
    have hl := congrArg Walk.length (P.take_spec hp)
    rw [Walk.length_append, hPlen, ← acyclic_dist hFA (hP.takeUntil hp),
      ← acyclic_dist hFA (hP.dropUntil hp)] at hl; exact hl.symm
  have hay := hdistP a P.start_mem_support
  have hxy_eq : F.dist p x + F.dist p y = 3 := by
    have h := hdistP x P.end_mem_support
    rw [SimpleGraph.dist_comm (G := F) (u := x) (v := p), hxy] at h; exact h.symm
  by_cases hpx0 : F.dist p x = 0
  · exact Or.inl (by omega)
  · by_cases hpy0 : F.dist p y = 0
    · exact Or.inl (by omega)
    · right
      have hqa_len : (P.takeUntil p hp).reverse.length = F.dist a p := by
        rw [Walk.length_reverse, acyclic_dist hFA (hP.takeUntil hp)]
      have hqx : (P.dropUntil p hp).IsPath := hP.dropUntil hp
      have hqx_len := (acyclic_dist hFA hqx).symm; have hr_len := (acyclic_dist hFA hr).symm
      let ua := (P.takeUntil p hp).reverse.snd; let ux := (P.dropUntil p hp).snd; let uy := r.snd
      have hua_adj := hFG ((P.takeUntil p hp).reverse.adj_snd
        (Walk.not_nil_iff_lt_length.mpr (by omega)))
      have hux_adj := hFG ((P.dropUntil p hp).adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega)))
      have huy_adj := hFG (r.adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega)))
      have hua_supp : ua ∈ (P.takeUntil p hp).support := by
        have hm := (P.takeUntil p hp).reverse.getVert_mem_support 1
        rwa [Walk.support_reverse, List.mem_reverse] at hm
      have hux_tail : ux ∈ (P.dropUntil p hp).support.tail := by
        cases hdrop : P.dropUntil p hp with
        | nil => rw [hdrop] at hqx_len; simp at hqx_len; omega
        | cons _ r' =>
          have heq : ux = r'.getVert 0 := (by simp [ux, hdrop, Walk.snd])
          rw [heq]; simp [r'.start_mem_support]
      have hP_app : ((P.takeUntil p hp).append (P.dropUntil p hp)).IsPath := by rwa [P.take_spec hp]
      have hua_ne_ux : ua ≠ ux := fun h ↦
        List.disjoint_left.mp ((Walk.isPath_append _ _).mp hP_app).2.2 hua_supp (h ▸ hux_tail)
      have huy_not_P : uy ∉ P.support := fun hm ↦
        huy_adj.ne (hinter uy hm (r.getVert_mem_support 1)).symm
      have hua_ne_uy : ua ≠ uy := fun h ↦
        huy_not_P (h ▸ (P.support_takeUntil_prefix_support hp).subset hua_supp)
      have hux_ne_uy : ux ≠ uy := fun h ↦ huy_not_P
        (h ▸ (P.support_dropUntil_suffix_support hp).subset (List.mem_of_mem_tail hux_tail))
      have hua_deg2 : ∃ za : V, za ≠ p ∧ G.Adj ua za := by
        by_cases hqa2 : 2 ≤ (P.takeUntil p hp).reverse.length
        · exact (adj_ne_start_of_two_le hFG (hP.takeUntil hp).reverse hqa2).2
        · have hqa1 : (P.takeUntil p hp).reverse.length = 1 := (by omega)
          have hua_eq_a : ua = a := by
            change (P.takeUntil p hp).reverse.getVert 1 = a; rw [← hqa1, Walk.getVert_length]
          obtain ⟨z₁, z₂, hz12, haz₁, haz₂⟩ := ha2; rw [hua_eq_a]
          exact if hz₁p : z₁ = p then ⟨z₂, fun hz₂p ↦ hz12 (hz₁p.trans hz₂p.symm), haz₂⟩
            else ⟨z₁, hz₁p, haz₁⟩
      refine ⟨p, ⟨⟨ua, ux, uy, hua_ne_ux, hua_ne_uy, hux_ne_uy, hua_adj, hux_adj, huy_adj⟩, ?_⟩,
        ⟨P.takeUntil p hp⟩, hax, by omega⟩
      rcases (by omega : F.dist p x = 2 ∨ F.dist p y = 2) with hpx2 | hpy2
      · exact ⟨ua, ux, hua_ne_ux, hua_adj, hux_adj, hua_deg2,
          (adj_ne_start_of_two_le hFG hqx (by omega)).2⟩
      · exact ⟨ua, uy, hua_ne_uy, hua_adj, huy_adj, hua_deg2,
          (adj_ne_start_of_two_le hFG hr (by omega)).2⟩
end AcyclicProjection

/-! ### 2. Trees with Connected $3$-Distance Graph -/
section Trees
variable {V : Type*}
/-- A predicate preserved by `G.distGraph k` adjacency and separating two vertices certifies that
`G.distGraph k` is disconnected. -/
theorem not_connected_of_inv {G : SimpleGraph V} {k : ℕ} (inv : V → Prop) {u₀ v₀ : V} (hu₀ :
    inv u₀) (hv₀ : ¬inv v₀) (hstep : ∀ ⦃x y : V⦄, (G.distGraph k).Adj x y → inv x → inv y) :
    ¬(G.distGraph k).Connected := by
  intro hConn
  have hwalk : ∀ {x y : V}, (G.distGraph k).Walk x y → inv x → inv y := fun p ↦ by
    induction p with
    | nil => exact id
    | @cons _ _ _ hadj _ ih => exact fun ha ↦ ih (hstep hadj ha)
  obtain ⟨p⟩ := hConn u₀ v₀; exact hv₀ (hwalk p hu₀)
/-- An isometric copy of `htGraph t` (`1 ≤ t`, `Nat.gcd t 3 = 1`) inside a connected graph `G`
forces `(G.distGraph 3).Connected`. -/
theorem connected_of_isom_ht {G : SimpleGraph V} (hConn : G.Connected) {t : ℕ} (ht1 : 1 ≤ t)
    (hgcd : Nat.gcd t 3 = 1) (fG : Copy (htGraph t) G) (hfG : ∀ x y : HtVert t, (htGraph t).edist x
    y = G.edist (fG x) (fG y)) : (G.distGraph 3).Connected := by
  have hdist : 5 ≤ G.dist (fG.isoToSubgraph .a1).1 (fG.isoToSubgraph .b1).1 := by
    have hd : (htGraph t).dist .a1 .b1 = G.dist (fG .a1) (fG .b1) := by
      simpa [SimpleGraph.dist] using congrArg ENat.toNat (hfG .a1 .b1)
    change 5 ≤ G.dist (fG .a1) (fG .b1); rw [← hd, htGraph_dist_a1_b1]; omega
  exact distGraph_three_connected_of_five_le_dist hConn fG.toSubgraph hdist
    ((isTInducedCopy_iff_toSubgraph fG).mp fun x y _ ↦ hfG x y)
    ((fG.isoToSubgraph.distGraph 3).connected_iff.mp (distGraph_three_htGraph_connected hgcd))
private lemma exists_longest_isPath [Finite V] [Nonempty V] (G : SimpleGraph V) : ∃ (u v : V) (P :
    G.Walk u v), P.IsPath ∧ ∀ {x y : V} {q : G.Walk x y}, q.IsPath → q.length ≤ P.length := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S := (Finset.range (Fintype.card V)).filter fun k ↦
    ∃ (u v : V) (q : G.Walk u v), q.IsPath ∧ q.length = k
  obtain ⟨u₀⟩ := ‹Nonempty V›
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr Fintype.card_pos, ⟨u₀, u₀, .nil, .nil, rfl⟩⟩
  obtain ⟨_, u, v, P, hP, hPlen⟩ := Finset.mem_filter.mp (S.max'_mem ⟨0, h0⟩)
  refine ⟨u, v, P, hP, fun {x y q} hq ↦ ?_⟩
  have hlt : q.length < Fintype.card V := by
    have hle := hq.support_nodup.length_le_card; rw [Walk.length_support] at hle; omega
  exact hPlen ▸ S.le_max' q.length
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ⟨x, y, q, hq, rfl⟩⟩)
private lemma path_getVert_dist {G : SimpleGraph V} (hA : G.IsAcyclic) {u v : V} {P : G.Walk u v}
    (hP : P.IsPath) {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length) : G.dist (P.getVert i)
    (P.getVert j) = ((i : ℤ) - j).natAbs := by
  classical
  have hle_case : ∀ {x y : V} (Q : G.Walk x y), Q.IsPath → ∀ a b : ℕ,
      a ≤ b → b ≤ Q.length → G.dist (Q.getVert a) (Q.getVert b) = b - a := by
    intro x y Q hQ; induction Q with
    | nil =>
      intro a b hab hb; change b ≤ 0 at hb; obtain rfl : b = 0 := (by omega)
      obtain rfl : a = 0 := (by omega); simp
    | @cons x x' y hadj R ih =>
      obtain ⟨hR, hx_not⟩ := (Walk.cons_isPath_iff hadj R).mp hQ
      intro a b hab hb; simp only [Walk.length_cons] at hb
      cases a with
      | zero =>
        cases b with
        | zero => simp
        | succ b' =>
          have hmem := R.getVert_mem_support b'
          have hsub : (Walk.cons hadj (R.takeUntil (R.getVert b') hmem)).IsPath :=
            (hR.takeUntil hmem).cons fun hm ↦
              hx_not ((R.support_takeUntil_prefix_support hmem).subset hm)
          have h1 := acyclic_dist hA hsub; have h2 := acyclic_dist hA (hR.takeUntil hmem)
          have h3 := ih hR 0 b' (Nat.zero_le _) (by omega); simp only [Walk.getVert_zero] at h3
          simp only [Walk.getVert_zero, Walk.getVert_cons_succ, h1, Walk.length_cons, ← h2, h3]
          omega
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' => simpa using ih hR a' b' (by omega) (by omega)
  rcases le_total i j with hij | hji
  · rw [hle_case P hP i j hij hj]; omega
  · rw [SimpleGraph.dist_comm (G := G) (u := P.getVert i) (v := P.getVert j),
      hle_case P hP j i hji hi]; omega
private lemma tree_not_conn_no_inner [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree)
    (hno : ∀ u : V, ¬IsInnerNode G u) : ¬(G.distGraph 3).Connected := by
  classical
  intro hD3; obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V; obtain ⟨w₀⟩ := hD3 u₀ v₀
  have hex3 : ∃ a b : V, G.dist a b = 3 := by
    cases w₀ with
    | nil => exact False.elim (huv₀ rfl)
    | cons hadj _ => exact ⟨_, _, (hG.connected.distGraph_adj_iff_of_pos (by omega)).mp hadj⟩
  obtain ⟨w_start, w_end, P, hP, hPmax⟩ := exists_longest_isPath G
  have hL3 : 3 ≤ P.length := by
    obtain ⟨a, b, hab3⟩ := hex3; obtain ⟨q, hq, hqlen⟩ := hG.connected.exists_path_of_dist a b
    have hle := hPmax hq; omega
  have hproj_all : ∀ x : V, ∃ (i : ℕ) (r : G.Walk (P.getVert i) x),
      i ≤ P.length ∧ r.IsPath ∧ (∀ z ∈ P.support, z ∈ r.support → z = P.getVert i) ∧
      (∀ w ∈ P.support, G.dist w x = G.dist w (P.getVert i) + G.dist (P.getVert i) x) := fun x ↦ by
    obtain ⟨p, hp, r, hr, hinter, hdistP⟩ :=
      exists_acyclic_path_proj hG.isAcyclic hP (hG.connected w_start x)
    let i := (P.takeUntil p hp).length
    have hiL : i ≤ P.length := by
      have hl := congrArg Walk.length (P.take_spec hp); rw [Walk.length_append] at hl; omega
    have hpi : P.getVert i = p := P.getVert_length_takeUntil hp
    refine ⟨i, r.copy hpi.symm rfl, hiL, by simpa using hr, fun z hzP hzr ↦ ?_,
      fun w hw ↦ by simpa only [hpi] using hdistP w hw⟩
    rw [Walk.support_copy] at hzr; exact (hinter z hzP hzr).trans hpi.symm
  choose idx rWalk hidx_le hr_path hr_inter hr_dist using hproj_all
  have hP_dist : ∀ i j : ℕ, i ≤ P.length → j ≤ P.length →
      G.dist (P.getVert i) (P.getVert j) = ((i : ℤ) - j).natAbs := fun i j hi hj ↦
    path_getVert_dist hG.isAcyclic hP hi hj
  have hP_inj : ∀ i j : ℕ, i ≤ P.length → j ≤ P.length → P.getVert i = P.getVert j → i = j :=
    fun i j hi hj h ↦ hP.getVert_injOn (by rwa [Set.mem_ofPred_eq]) (by rwa [Set.mem_ofPred_eq]) h
  have hdep_bounds : ∀ x : V, G.dist (P.getVert (idx x)) x ≤ P.length - idx x ∧
      G.dist (P.getVert (idx x)) x ≤ idx x := fun x ↦ by
    have hi := hidx_le x; have hpi := P.getVert_mem_support (idx x)
    have h1 := isPath_append_of_inter_eq (hP.takeUntil hpi) (hr_path x) fun z hzP hzr ↦
      hr_inter x z ((P.support_takeUntil_prefix_support hpi).subset hzP) hzr
    have h2 := isPath_append_of_inter_eq (hP.dropUntil hpi).reverse (hr_path x) fun z hzP hzr ↦ by
      rw [Walk.support_reverse, List.mem_reverse] at hzP
      exact hr_inter x z ((P.support_dropUntil_suffix_support hpi).subset hzP) hzr
    have hm1 := hPmax h1; have hm2 := hPmax h2
    rw [Walk.length_append] at hm1; rw [Walk.length_append, Walk.length_reverse] at hm2
    have hlen1 : (P.takeUntil (P.getVert (idx x)) hpi).length = idx x := by
      rw [← acyclic_dist hG.isAcyclic (hP.takeUntil hpi)]
      have h0x := hP_dist 0 (idx x) (Nat.zero_le _) hi; rw [Walk.getVert_zero] at h0x; omega
    have hlen2 : (P.dropUntil (P.getVert (idx x)) hpi).length = P.length - idx x := by
      have hl := congrArg Walk.length (P.take_spec hpi); rw [Walk.length_append, hlen1] at hl; omega
    have hrlen := (acyclic_dist hG.isAcyclic (hr_path x)).symm; omega
  have hdep_mid : ∀ x : V, 2 ≤ idx x → idx x + 2 ≤ P.length →
      G.dist (P.getVert (idx x)) x = 0 := fun x hlo hhi ↦ by
    by_contra hne0
    have hr_len : 1 ≤ (rWalk x).length := (by rw [← acyclic_dist hG.isAcyclic (hr_path x)]; omega)
    have hux_adj := (rWalk x).adj_snd (Walk.not_nil_iff_lt_length.mpr (by omega))
    have hux_not_P : (rWalk x).snd ∉ P.support := fun hm ↦
      hux_adj.ne (hr_inter x _ hm ((rWalk x).getVert_mem_support 1)).symm
    let wm1 := P.getVert (idx x - 1); let wp1 := P.getVert (idx x + 1)
    have hadj_m1 : G.Adj (P.getVert (idx x)) wm1 := by
      have h := P.adj_getVert_succ (i := idx x - 1) (by omega)
      rw [show idx x - 1 + 1 = idx x by omega] at h; exact h.symm
    have hadj_p1 : G.Adj (P.getVert (idx x)) wp1 := P.adj_getVert_succ (by omega)
    have hne_mp : wm1 ≠ wp1 := fun h ↦ by have := hP_inj _ _ (by omega) (by omega) h; omega
    have hdeg_m1 : ∃ z₁ : V, z₁ ≠ P.getVert (idx x) ∧ G.Adj wm1 z₁ := by
      refine ⟨P.getVert (idx x - 2), fun h ↦ by have := hP_inj _ _ (by omega) (by omega) h; omega,
        ?_⟩
      have h := P.adj_getVert_succ (i := idx x - 2) (by omega)
      rw [show idx x - 2 + 1 = idx x - 1 by omega] at h; exact h.symm
    have hdeg_p1 : ∃ z₂ : V, z₂ ≠ P.getVert (idx x) ∧ G.Adj wp1 z₂ :=
      ⟨P.getVert (idx x + 2), fun h ↦ by have := hP_inj _ _ (by omega) (by omega) h; omega,
        P.adj_getVert_succ (by omega)⟩
    exact hno (P.getVert (idx x))
      ⟨⟨wm1, wp1, (rWalk x).snd, hne_mp, fun h ↦ hux_not_P (h ▸ P.getVert_mem_support _),
        fun h ↦ hux_not_P (h ▸ P.getVert_mem_support _), hadj_m1, hadj_p1, hux_adj⟩,
       ⟨wm1, wp1, hne_mp, hadj_m1, hadj_p1, hdeg_m1, hdeg_p1⟩⟩
  have hdep_le_one : ∀ x : V, G.dist (P.getVert (idx x)) x ≤ 1 ∧
      (G.dist (P.getVert (idx x)) x = 1 → idx x = 1 ∨ idx x = P.length - 1) := fun x ↦ by
    have hb := hdep_bounds x; have hi := hidx_le x; by_cases hmid : 2 ≤ idx x ∧ idx x + 2 ≤ P.length
    · have h0 := hdep_mid x hmid.1 hmid.2; exact ⟨by omega, fun _ ↦ by omega⟩
    · exact ⟨by omega, fun _ ↦ by omega⟩
  have hidx_getVert : ∀ j : ℕ, j ≤ P.length →
      idx (P.getVert j) = j ∧ G.dist (P.getVert (idx (P.getVert j))) (P.getVert j) = 0 := by
    intro j hj; have hd := hr_dist (P.getVert j) (P.getVert j) (P.getVert_mem_support j)
    rw [SimpleGraph.dist_self,
      SimpleGraph.dist_comm (G := G) (u := P.getVert j) (v := P.getVert (idx (P.getVert j)))] at hd
    have h0a : G.dist (P.getVert (idx (P.getVert j))) (P.getVert j) = 0 := (by omega)
    have h0b := h0a; rw [hP_dist _ _ (hidx_le _) hj] at h0b; exact ⟨by omega, h0a⟩
  have hdist_same : ∀ x y : V, idx x = idx y → G.dist x y ≤ 2 := fun x y hsame ↦ by
    calc G.dist x y ≤ G.dist x (P.getVert (idx x)) + G.dist (P.getVert (idx x)) y :=
          hG.connected.dist_triangle
      _ = G.dist (P.getVert (idx x)) x + G.dist (P.getVert (idx y)) y := by
          rw [SimpleGraph.dist_comm (G := G) (u := x), hsame]
      _ ≤ 2 := by have := (hdep_le_one x).1; have := (hdep_le_one y).1; omega
  have hdist_diff : ∀ x y : V, idx x ≠ idx y →
      G.dist x y = G.dist (P.getVert (idx x)) x + ((idx x : ℤ) - idx y).natAbs +
        G.dist (P.getVert (idx y)) y := fun x y hdiff ↦ by
    obtain ⟨qxy, hqxy, hqxy_sub⟩ := subpath_of_mem hP
      (P.getVert_mem_support (idx x)) (P.getVert_mem_support (idx y))
    have h1 := isPath_append_of_inter_eq hqxy (hr_path y) fun z hzq hzr ↦
      hr_inter y z (hqxy_sub z hzq) hzr
    have h2 : ((rWalk x).reverse.append (qxy.append (rWalk y))).IsPath := by
      refine isPath_append_of_inter_eq (hr_path x).reverse h1 fun z hzx hzy ↦ ?_
      rw [Walk.support_reverse, List.mem_reverse] at hzx; rw [Walk.support_append] at hzy
      rcases List.mem_append.mp hzy with hzq | hzr_tail
      · exact hr_inter x z (hqxy_sub z hzq) hzx
      · exfalso; have hzr := List.mem_of_mem_tail hzr_tail
        let sx := (rWalk x).takeUntil z hzx; let sy := (rWalk y).takeUntil z hzr
        have hjoin := isPath_append_of_inter_eq hqxy.reverse ((hr_path x).takeUntil hzx)
          fun w hwq hws ↦ by
            rw [Walk.support_reverse, List.mem_reverse] at hwq
            exact hr_inter x w (hqxy_sub w hwq)
              (((rWalk x).support_takeUntil_prefix_support hzx).subset hws)
        have heq_p := Subtype.mk.inj ((hG.isAcyclic.subsingleton_path _ _).elim
          ⟨_, hjoin⟩ ⟨sy, (hr_path y).takeUntil hzr⟩)
        have hpx_in : P.getVert (idx x) ∈ sy.support := by
          rw [← heq_p, Walk.support_append]; exact List.mem_append_left _ (by simp)
        exact hdiff (hP_inj _ _ (hidx_le x) (hidx_le y) (hr_inter y _ (P.getVert_mem_support _)
          (((rWalk y).support_takeUntil_prefix_support hzr).subset hpx_in)))
    rw [acyclic_dist hG.isAcyclic h2, Walk.length_append, Walk.length_append, Walk.length_reverse,
      ← acyclic_dist hG.isAcyclic (hr_path x), ← acyclic_dist hG.isAcyclic hqxy,
      ← acyclic_dist hG.isAcyclic (hr_path y), hP_dist _ _ (hidx_le x) (hidx_le y), add_assoc]
  by_cases hL_eq3 : P.length = 3
  · have h1 := hidx_getVert 1 (by omega)
    refine not_connected_of_inv (k := 3) (fun x ↦ x = P.getVert 1)
      (u₀ := P.getVert 1) (v₀ := P.getVert 0) rfl
      (fun h01 ↦ by have := hP_inj 0 1 (by omega) (by omega) h01; omega)
      (fun x y hadj hx ↦ ?_) hD3
    subst hx; exfalso; have hd3 := (hG.connected.distGraph_adj_iff_of_pos (by omega)).mp hadj
    by_cases hsame : idx (P.getVert 1) = idx y
    · have := hdist_same (P.getVert 1) y hsame; omega
    · have hd := hdist_diff (P.getVert 1) y hsame
      have hiy := hidx_le y; have hdy := (hdep_le_one y).1; have hdb := (hdep_bounds y).1
      have h1a := h1.1; have h1b := h1.2; omega
  · have hL4 : 4 ≤ P.length := (by omega)
    let lFlag : V → ℕ := fun x ↦
      if idx x = 0 then 1 else if idx x = P.length then 1 else G.dist (P.getVert (idx x)) x
    let sCoord : V → ℕ := fun x ↦
      if idx x = 0 then 0 else if idx x = P.length then P.length - 2 else idx x - 1
    let inv : V → Prop := fun x ↦ (lFlag x = 0 ∧ sCoord x % 3 = 0) ∨
      ((P.length - 2) % 3 = 2 ∧ lFlag x = 1 ∧ sCoord x = P.length - 2)
    have hw1 := hidx_getVert 1 (by omega); have hw0 := hidx_getVert 0 (by omega)
    have hinv_w1 : inv (P.getVert 1) := by
      left; refine ⟨?_, ?_⟩
      · change (if idx (P.getVert 1) = 0 then 1 else if idx (P.getVert 1) = P.length then 1
          else G.dist (P.getVert (idx (P.getVert 1))) (P.getVert 1)) = 0
        rw [hw1.2, hw1.1]; split_ifs <;> omega
      · change (if idx (P.getVert 1) = 0 then 0 else if idx (P.getVert 1) = P.length then
          P.length - 2 else idx (P.getVert 1) - 1) % 3 = 0
        rw [hw1.1]; split_ifs <;> omega
    have hnot_w0 : ¬inv (P.getVert 0) := by
      rintro (⟨hl0, _⟩ | ⟨_, _, hs0⟩)
      · change (if idx (P.getVert 0) = 0 then 1 else _) = 0 at hl0; rw [hw0.1] at hl0; simp at hl0
      · change (if idx (P.getVert 0) = 0 then 0 else _) = P.length - 2 at hs0
        rw [hw0.1] at hs0; simp at hs0; omega
    refine not_connected_of_inv inv hinv_w1 hnot_w0 (fun x y hadj hx ↦ ?_) hD3
    have hd3 := (hG.connected.distGraph_adj_iff_of_pos (by omega)).mp hadj
    by_cases hsame : idx x = idx y
    · have := hdist_same x y hsame; omega
    · have hd := hdist_diff x y hsame
      have hix := hidx_le x; have hiy := hidx_le y; have hdx := hdep_le_one x
      have hdy := hdep_le_one y; have hbx := hdep_bounds x; have hby := hdep_bounds y
      rcases hx with ⟨hlx, hsx⟩ | ⟨hLmod, hlx, hsx⟩
      · change (if idx x = 0 then 1 else if idx x = P.length then 1 else _) = 0 at hlx
        change (if idx x = 0 then 0 else if idx x = P.length then P.length - 2 else _) % 3 = 0
          at hsx
        dsimp only [inv, lFlag, sCoord]; split_ifs at hlx hsx ⊢ <;> omega
      · change (if idx x = 0 then 1 else if idx x = P.length then 1 else _) = 1 at hlx
        change (if idx x = 0 then 0 else if idx x = P.length then P.length - 2 else _) =
          P.length - 2 at hsx
        dsimp only [inv, lFlag, sCoord]; split_ifs at hlx hsx ⊢ <;> omega

/-- For any finite nontrivial tree `G`, `D_3(G)` is connected iff `G` has two inner nodes whose
distance is not divisible by `3`. -/
theorem distGraph_three_connected_iff_not_dvd_of_isTree [Finite V] [Nontrivial V] {G : SimpleGraph
    V} (hG : G.IsTree) : (G.distGraph 3).Connected ↔ ∃ a b : V, IsInnerNode G a ∧ IsInnerNode G b ∧
    ¬ 3 ∣ G.dist a b := by
  refine ⟨fun hD3 ↦ ?_, fun ⟨a, b, ha, hb, hndvd⟩ ↦ ?_⟩
  · by_contra! hall; by_cases hex : ∃ a : V, IsInnerNode G a
    · obtain ⟨a, ha⟩ := hex; have ha_copy := ha
      obtain ⟨⟨v₁, v₂, _, h12, _, _, hav₁, hav₂, _⟩, _⟩ := ha_copy
      have hv₁_dist : G.dist a v₁ = 1 := dist_eq_one_iff_adj.mpr hav₁
      refine not_connected_of_inv (fun x ↦ 3 ∣ G.dist a x)
        (u₀ := a) (v₀ := v₁) (by simp) (by rw [hv₁_dist]; omega) (fun x y hadj hx ↦ ?_) hD3
      have hxy3 := (hG.connected.distGraph_adj_iff_of_pos (by omega)).mp hadj
      rcases junction_innerNode le_rfl hG.isAcyclic
        ⟨v₁, v₂, h12, hav₁, hav₂⟩ (hG.connected a x) (hG.connected a y) hx hxy3
        with hay | ⟨p, hp_in, _, hax_eq, hnot3⟩
      · exact hay
      · have := hall a p ha hp_in; omega
    · push Not at hex; exact tree_not_conn_no_inner hG hex hD3
  · obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, G.dist a b = t := ⟨G.dist a b, rfl⟩
    have ht1 : 1 ≤ t := by
      by_contra ht0; exact hndvd (by rw [ht_eq, show t = 0 by omega]; exact dvd_zero 3)
    obtain ⟨q, hq, hqlen⟩ := hG.connected.exists_path_of_dist a b
    obtain ⟨f, _, _⟩ := exists_htGraph_embedding_of_isPath hG.isAcyclic ha hb ht1 q hq
      (hqlen.trans ht_eq)
    exact connected_of_isom_ht hG.connected ht1
      (gcd_three_eq_one_of_not_dvd (ht_eq ▸ hndvd)) f.toCopy
      (edist_eq_of_isAcyclic_of_copy hG.isAcyclic (htGraph_connected t).preconnected f.toCopy)

/-- For any finite nontrivial tree `G`, `D_3(G)` is connected iff `G` contains two inner nodes at
distance `3 * k + 1` or `3 * k + 2` for some `k : ℕ`. -/
theorem distGraph_three_connected_iff_of_isTree [Finite V] [Nontrivial V] {G : SimpleGraph V} (hG :
    G.IsTree) : (G.distGraph 3).Connected ↔ ∃ a b : V, IsInnerNode G a ∧ IsInnerNode G b ∧ ∃ k : ℕ,
    G.dist a b = 3 * k + 1 ∨ G.dist a b = 3 * k + 2 := by
  simp_rw [distGraph_three_connected_iff_not_dvd_of_isTree hG, not_dvd_three_iff_exists_mod]
end Trees

end Papers.arxiv_2403_06132
