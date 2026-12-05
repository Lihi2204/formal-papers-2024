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

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Unicyclic Cycle Projection and Small-Cycle Transfer

Shared helper infrastructure for $3$-distance connectivity on trees and small-cycle ($C_3$, $C_4$)
unicyclic graphs, formalized under standard Lean axioms for S. R. Musawi and S. H. Jafari,
*Connectivity of $3$-distance graphs* (`arXiv:2403.06132v1`).

## Main declarations

- Closed-set disconnection & tree $3$-distance transfer: `not_connected_of_closed_pred`,
  `connected_of_distGraph_three_connected`, `IsTInduced.hasThreeInducedCopy`,
  `distGraph_three_adj_iff_walks`, `gcd_three_eq_one_of_not_dvd`, `isTree_mod_three_step`,
  `hasThreeInducedCopy_htGraph_of_isTree_connected`.
- Unicyclic cycle embeddings, isometric copies, and projection-fiber deletion:
  `cycleEmbeddingOfIsCycle`, `cycleVerts_eq_range_cycleEmbedding`,
  `exists_index_of_mem_cycleVerts`, `mem_cycleVerts_cycleEmbedding`,
  `unicyclic_copy_isometric`, `hasThreeInducedCopy_of_unicyclic_copy`,
  `distGraph_three_connected_of_unicyclic_copy_of_cycle_dist`, `two_le_degree_cycleEmbedding`,
  `exists_offCycle_neighbor_iff_three_le_degree`, `projFiber_eq_singleton_of_degree_eq_two`,
  `offCycle_neighbor_proj_and_dist`, `offCycle_two_step_proj_and_dist`,
  `exists_nonleaf_or_fiber_dist_le_one`, `deleteProjFiber_isTree_and_isometric`,
  `not_isInnerNode_of_leaf_fiber`,
  `distGraph_three_connected_of_hasThreeInducedCopy_htGraph_smallCycle`.
- Computable finite-graph verification & pattern copy builders: `adjChainBool`,
  `connected_of_chainBool`, `pairAdjBool`, `pairAdjBool_iff`, `finDist3Bool`,
  `fin_distGraph_three_connected_of_chainBool`, `finDegBool`, `isUnicyclic_of_finDegBool`,
  `copyOfPairsAndProjDist`.

## Source correspondence

Supports Section 2 (`main.tex`, lines 446–566).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_06132

open SimpleGraph

/-! ### 1. Structural Infrastructure: Closed Sets, Trees, and Unicyclic Copies -/

section SmallCycleProjection

/-- Closed invariant predicates witness disconnection of a graph. -/
theorem not_connected_of_closed_pred {V : Type*} {H : SimpleGraph V} (S : V → Prop)
    {x₀ y₀ : V} (hx₀ : S x₀) (hy₀ : ¬S y₀) (hclosed : ∀ ⦃x y : V⦄, H.Adj x y → S x → S y) :
    ¬H.Connected := by
  intro hConn; obtain ⟨p⟩ := hConn x₀ y₀
  have hwalk : ∀ {a b : V}, H.Walk a b → S a → S b := fun w ↦ by
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun hu ↦ ih (hclosed hadj hu)
  exact hy₀ (hwalk p hx₀)

/-- If `(G.distGraph 3).Connected`, then `G.Connected`. -/
theorem connected_of_distGraph_three_connected {V : Type*} {G : SimpleGraph V}
    (h : (G.distGraph 3).Connected) : G.Connected := by
  let _ : Nonempty V := h.nonempty
  refine ⟨fun u v ↦ ?_⟩; obtain ⟨p⟩ := h u v
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih =>
    exact (reachable_of_edist_ne_top ((distGraph_adj.mp hadj).2 ▸ ENat.natCast_ne_top 3)).trans ih

/-- Lift a `3`-induced copy along a `3`-induced subgraph. -/
theorem IsTInduced.hasThreeInducedCopy {W V : Type*} {P : SimpleGraph W}
    {G : SimpleGraph V} {H : G.Subgraph} (hH : IsTInduced G H 3)
    (hP : HasThreeInducedCopy P H.coe) : HasThreeInducedCopy P G := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨H.coeCopy.comp f, fun u v hle ↦ ?_⟩
  change G.edist (f u).1 (f v).1 ≤ 3 at hle
  exact (hf ((hH hle).trans_le hle)).trans (hH hle)

/-- Walk characterization of adjacency in `G.distGraph 3`. -/
theorem distGraph_three_adj_iff_walks {V : Type*} {G : SimpleGraph V} {a b : V} :
    (G.distGraph 3).Adj a b ↔
      a ≠ b ∧ ¬G.Adj a b ∧ (∀ x : V, ¬(G.Adj a x ∧ G.Adj x b)) ∧
        ∃ x y : V, G.Adj a x ∧ G.Adj x y ∧ G.Adj y b := by
  rw [distGraph_adj]
  refine ⟨fun ⟨hne, hed⟩ ↦ ⟨hne, fun h1 ↦ ?_, fun x ⟨h1, h2⟩ ↦ ?_, ?_⟩,
    fun ⟨hne, h1, h2, x, y, hax, hxy, hyb⟩ ↦ ⟨hne, le_antisymm ?_ ?_⟩⟩
  · have := edist_eq_one_iff_adj.mpr h1; rw [hed] at this; exact absurd this (by decide)
  · have hle : G.edist a b ≤ 2 :=
      (G.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans_eq (by simp)
    rw [hed] at hle; exact absurd hle (by decide)
  · obtain ⟨p, hp⟩ :=
      (reachable_of_edist_ne_top (hed ▸ ENat.natCast_ne_top 3)).exists_walk_length_eq_edist
    have hplen : p.length = 3 := Nat.cast_inj.mp (hp.trans hed)
    exact ⟨p.getVert 1, p.getVert 2, by simpa using p.adj_getVert_succ (by omega : 0 < p.length),
      p.adj_getVert_succ (by omega),
      by simpa [← hplen] using p.adj_getVert_succ (by omega : 2 < p.length)⟩
  · exact (G.edist_le (Walk.cons hax (Walk.cons hxy (Walk.cons hyb Walk.nil)))).trans_eq (by simp)
  · have hr : G.Reachable a b := ⟨Walk.cons hax (Walk.cons hxy (Walk.cons hyb Walk.nil))⟩
    obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_edist
    rw [← hq]; norm_cast; by_contra hlt
    rcases (by omega : q.length = 0 ∨ q.length = 1 ∨ q.length = 2) with h0 | hlen1 | hlen2
    · exact hne (Walk.eq_of_length_eq_zero h0)
    · exact h1 (q.adj_of_length_eq_one hlen1)
    · exact h2 (q.getVert 1) ⟨by simpa using q.adj_getVert_succ (by omega : 0 < q.length),
        by simpa [← hlen2] using q.adj_getVert_succ (by omega : 1 < q.length)⟩

/-- If `¬ 3 ∣ t`, then `Nat.gcd t 3 = 1`. -/
theorem gcd_three_eq_one_of_not_dvd {t : ℕ} (hndvd : ¬ 3 ∣ t) : Nat.gcd t 3 = 1 := by
  have hdvd3 : Nat.gcd t 3 ∣ 3 := Nat.gcd_dvd_right t 3
  have hle3 : Nat.gcd t 3 ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
  have hpos : 0 < Nat.gcd t 3 := Nat.gcd_pos_of_pos_right t (by omega)
  rcases (by omega : Nat.gcd t 3 = 1 ∨ Nat.gcd t 3 = 2 ∨ Nat.gcd t 3 = 3) with h1 | h2 | h3
  · exact h1
  · rw [h2] at hdvd3; omega
  · have hdvd_t := Nat.gcd_dvd_left t 3; rw [h3] at hdvd_t; exact False.elim (hndvd hdvd_t)

private lemma isTree_dist_adj_step {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (r : W) {u v : W} (huv : T.Adj u v) :
    (T.dist r u = T.dist r v + 1 ∧ ∀ p : T.Walk r u, p.IsPath → v = p.penultimate) ∨
      T.dist r v = T.dist r u + 1 := by
  classical
  obtain ⟨p, hp, hplen⟩ := hT.1.exists_path_of_dist r u
  by_cases hv : v ∈ p.support
  · left
    have hv_pen : v = p.penultimate := hT.2.eq_penultimate_of_adj_end hp huv hv
    have hdrop : p.dropUntil v hv = Walk.cons huv.symm Walk.nil := by
      obtain ⟨c, hc⟩ : ∃ c, p.dropUntil v hv = c := ⟨_, rfl⟩
      have hpath_d : c.IsPath := hc ▸ hp.dropUntil hv
      cases c with
      | nil => exact False.elim (huv.ne' rfl)
      | cons _ rest =>
        cases rest with
        | nil => exact hc
        | cons _ _ =>
          have hnd : (p.dropUntil v hv).support.Nodup := (hp.dropUntil hv).support_nodup
          have hex := hT.2.eq_snd_of_adj_start hpath_d huv.symm (by rw [← hc]; simp)
          simp only [Walk.snd_cons] at hex; subst hex
          exact False.elim ((List.nodup_cons.mp (List.nodup_cons.mp (hc ▸ hnd)).2).1 (by simp))
    have hlen_pv : (p.takeUntil v hv).length + 1 = p.length := by
      simpa [Walk.length_concat] using congrArg Walk.length
        (by simpa [hdrop, Walk.concat_eq_append] using p.take_spec hv :
          (p.takeUntil v hv).concat huv.symm = p)
    obtain ⟨q, hq, hqlen⟩ := hT.1.exists_path_of_dist r v
    have hqp : q = p.takeUntil v hv :=
      Subtype.mk.inj ((hT.2.subsingleton_path r v).elim ⟨q, hq⟩ ⟨_, hp.takeUntil hv⟩)
    have hlen_eq : (p.takeUntil v hv).length = T.dist r v := by rw [← hqlen, hqp]
    exact ⟨by omega, fun p' hp' ↦ Subtype.mk.inj
      ((hT.2.subsingleton_path r u).elim ⟨p', hp'⟩ ⟨p, hp⟩) ▸ hv_pen⟩
  · right
    obtain ⟨q, hq, hqlen⟩ := hT.1.exists_path_of_dist r v
    have hqp : q = p.concat huv :=
      Subtype.mk.inj ((hT.2.subsingleton_path r v).elim ⟨q, hq⟩ ⟨_, hp.concat hv huv⟩)
    rw [← hqlen, hqp, Walk.length_concat, hplen]

private lemma isTree_exists_parent {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (r u : W) (hd : 1 ≤ T.dist r u) : ∃ v : W, T.Adj u v ∧ T.dist r u = T.dist r v + 1 := by
  obtain ⟨p, _, hplen⟩ := hT.1.exists_path_of_dist r u
  have hpos_len : 1 ≤ p.length := by omega
  let v := p.getVert (p.length - 1)
  have hadj : T.Adj u v := by
    have h1 := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
    rw [Nat.sub_add_cancel hpos_len, Walk.getVert_length] at h1
    exact h1.symm
  rcases isTree_dist_adj_step hT r hadj with ⟨hstep, _⟩ | hbad
  · exact ⟨v, hadj, hstep⟩
  · have hle : T.dist r v ≤ p.length - 1 :=
      (T.dist_le (p.take (p.length - 1))).trans_eq (by simp)
    omega

/-- In a tree where every inner node lies at distance divisible by `3` from `r`,
`3`-distance adjacency preserves `3 ∣ T.dist r ·`. -/
theorem isTree_mod_three_step {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {r n₁ n₂ : W} (hn12 : n₁ ≠ n₂) (hrn1 : T.Adj r n₁) (hrn2 : T.Adj r n₂)
    (hInner : ∀ w : W, IsInnerNode T w → 3 ∣ T.dist r w)
    {x y : W} (hxy : (T.distGraph 3).Adj x y) (hx : 3 ∣ T.dist r x) : 3 ∣ T.dist r y := by
  have hdxy : T.dist x y = 3 := (hT.1.distGraph_adj_iff_of_pos (by omega)).mp hxy
  obtain ⟨q, hq, hqlen⟩ := hT.1.exists_path_of_dist x y
  have hq3 : q.length = 3 := hqlen.trans hdxy
  let z0 := q.getVert 0; let z1 := q.getVert 1; let z2 := q.getVert 2; let z3 := q.getVert 3
  have hz0 : z0 = x := by simp [z0]
  have hz3 : z3 = y := by simp [z3, ← hq3]
  have ha01 : T.Adj z0 z1 := q.adj_getVert_succ (by omega)
  have ha12 : T.Adj z1 z2 := q.adj_getVert_succ (by omega)
  have ha23 : T.Adj z2 z3 := q.adj_getVert_succ (by omega)
  have h02 : z0 ≠ z2 := fun h ↦ by
    have := hq.getVert_injOn (by omega : 0 ≤ q.length) (by omega : 2 ≤ q.length) h; omega
  have h13 : z1 ≠ z3 := fun h ↦ by
    have := hq.getVert_injOn (by omega : 1 ≤ q.length) (by omega : 3 ≤ q.length) h; omega
  have no_peak : ∀ {a b c : W}, a ≠ c → T.Adj a b → T.Adj b c →
      T.dist r b = T.dist r a + 1 → T.dist r b = T.dist r c + 1 → False := by
    intro a b c hac hab hbc da dc
    obtain ⟨p, hp, _⟩ := hT.1.exists_path_of_dist r b
    rcases isTree_dist_adj_step hT r hab.symm with ⟨_, hp1⟩ | _ <;>
      rcases isTree_dist_adj_step hT r hbc with ⟨_, hp2⟩ | _ <;>
      try omega
    exact hac ((hp1 p hp).trans (hp2 p hp).symm)
  rw [← hz0] at hx; rw [← hz3]
  rcases (isTree_dist_adj_step hT r ha01).imp And.left id with d01 | u01 <;>
    rcases (isTree_dist_adj_step hT r ha12).imp And.left id with d12 | u12 <;>
    rcases (isTree_dist_adj_step hT r ha23).imp And.left id with d23 | u23
  · omega
  · obtain ⟨w1, hw1, hdw1⟩ := isTree_exists_parent hT r z2 (by omega)
    have hw1_ne1 : w1 ≠ z1 := by intro h; subst h; omega
    have hw1_ne3 : w1 ≠ z3 := by intro h; subst h; omega
    have hw1_deg : ∃ t : W, t ≠ z2 ∧ T.Adj w1 t := by
      by_cases hw1r : w1 = r
      · subst hw1r
        by_cases hn1 : n₁ = z2
        · exact ⟨n₂, fun h ↦ hn12 (hn1.trans h.symm), hrn2⟩
        · exact ⟨n₁, hn1, hrn1⟩
      · obtain ⟨t1, ht1, hdt1⟩ := isTree_exists_parent hT r w1 (Nat.one_le_iff_ne_zero.mpr
          ((hT.1.dist_eq_zero_iff (u := r) (v := w1)).not.mpr (Ne.symm hw1r)))
        exact ⟨t1, by intro h; subst h; omega, ht1⟩
    have := hInner z2 ⟨⟨w1, z1, z3, hw1_ne1, hw1_ne3, h13, hw1, ha12.symm, ha23⟩,
      ⟨w1, z1, hw1_ne1, hw1, ha12.symm, hw1_deg, ⟨z0, h02, ha01.symm⟩⟩⟩
    omega
  · exact False.elim (no_peak h13 ha12 ha23 u12 d23)
  · obtain ⟨w1, hw1, hdw1⟩ := isTree_exists_parent hT r z1 (by omega)
    obtain ⟨t1, ht1, hdt1⟩ := isTree_exists_parent hT r w1 (by omega)
    have hw1_ne0 : w1 ≠ z0 := by intro h; subst h; omega
    have hw1_ne2 : w1 ≠ z2 := by intro h; subst h; omega
    have := hInner z1 ⟨⟨w1, z0, z2, hw1_ne0, hw1_ne2, h02, hw1, ha01.symm, ha12⟩,
      ⟨w1, z2, hw1_ne2, hw1, ha12, ⟨t1, by intro h; subst h; omega, ht1⟩, ⟨z3, h13.symm, ha23⟩⟩⟩
    omega
  · exact False.elim (no_peak h02 ha01 ha12 u01 d12)
  · exact False.elim (no_peak h02 ha01 ha12 u01 d12)
  · exact False.elim (no_peak h13 ha12 ha23 u12 d23)
  · omega

/-- Every nontrivial tree with connected `D_3(T)` contains a `3`-induced `H_{3k+1}` or
`H_{3k+2}`. -/
theorem hasThreeInducedCopy_htGraph_of_isTree_connected {W : Type*} [Nontrivial W]
    {T : SimpleGraph W} (hT : T.IsTree) (hD3 : (T.distGraph 3).Connected) :
    ∃ k : ℕ, HasThreeInducedCopy (htGraph (3 * k + 1)) T ∨
      HasThreeInducedCopy (htGraph (3 * k + 2)) T := by
  have hex_pair : ∃ a b : W, IsInnerNode T a ∧ IsInnerNode T b ∧ T.dist a b % 3 ≠ 0 := by
    by_contra hnot; push Not at hnot
    obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne W; obtain ⟨p₀⟩ := hD3 x₀ y₀
    obtain ⟨u₀, v₀, huv₀⟩ : ∃ u v : W, (T.distGraph 3).Adj u v := by
      cases p₀ with | nil => exact False.elim (hxy₀ rfl) | cons hadj _ => exact ⟨_, _, hadj⟩
    by_cases hex : ∃ a : W, IsInnerNode T a
    · obtain ⟨a, ha⟩ := hex; obtain ⟨n₁, n₂, _, hn12, _, _, hrn1, hrn2, _⟩ := ha.1
      exact not_connected_of_closed_pred (fun x ↦ 3 ∣ T.dist a x) (x₀ := a) (y₀ := n₁)
        (by simp) (by rw [dist_eq_one_iff_adj.mpr hrn1]; omega)
        (fun x y hadj hx ↦ isTree_mod_three_step hT hn12 hrn1 hrn2
          (fun w hw ↦ Nat.dvd_of_mod_eq_zero (hnot a w ha hw)) hadj hx) hD3
    · push Not at hex
      have hd3 : T.dist u₀ v₀ = 3 := (hT.1.distGraph_adj_iff_of_pos (by omega)).mp huv₀
      obtain ⟨q, hq, hqlen⟩ := hT.1.exists_path_of_dist u₀ v₀
      have _ := hqlen.trans hd3
      have hn12 : q.getVert 0 ≠ q.getVert 2 := fun h ↦ by
        have := hq.getVert_injOn (by omega : 0 ≤ q.length) (by omega : 2 ≤ q.length) h; omega
      have hrn1 : T.Adj (q.getVert 1) (q.getVert 0) :=
        (q.adj_getVert_succ (by omega : 0 < q.length)).symm
      have hrn2 : T.Adj (q.getVert 1) (q.getVert 2) :=
        q.adj_getVert_succ (by omega : 1 < q.length)
      exact not_connected_of_closed_pred (fun x ↦ 3 ∣ T.dist (q.getVert 1) x)
        (x₀ := q.getVert 1) (y₀ := q.getVert 0) (by simp)
        (by rw [dist_eq_one_iff_adj.mpr hrn1]; omega)
        (fun x y hadj hx ↦ isTree_mod_three_step hT hn12 hrn1 hrn2
          (fun w hw ↦ False.elim (hex w hw)) hadj hx) hD3
  obtain ⟨a, b, ha, hb, hmod⟩ := hex_pair
  have ht1 : 1 ≤ T.dist a b := by
    by_contra h0; have : T.dist a b = 0 := by omega
    rw [this] at hmod; exact hmod rfl
  have hcopy := hasThreeInducedCopy_htGraph_of_isInnerNode hT ha hb ht1 rfl
  refine ⟨T.dist a b / 3, ?_⟩
  rcases (by omega : T.dist a b % 3 = 1 ∨ T.dist a b % 3 = 2) with h1 | h2
  · left; rwa [show 3 * (T.dist a b / 3) + 1 = T.dist a b by omega]
  · right; rwa [show 3 * (T.dist a b / 3) + 2 = T.dist a b by omega]

/-! #### Isometric Copy Transfer and Fiber-Deletion Subtree on Unicyclic Graphs -/

/-- Canonical embedding of `cycleGraph c.length` onto the induced cycle `c`. -/
noncomputable def cycleEmbeddingOfIsCycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) {n : ℕ} (hlen : c.length = n) :
    cycleGraph n ↪g G :=
  let e : cycleGraph n ≃g c.toSubgraph.coe := hlen ▸ isoCycleGraphOfIsCycle c hc
  { toEmbedding := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
    map_rel_iff' := fun {i j} ↦ by
      change G.Adj (e i).1 (e j).1 ↔ (cycleGraph n).Adj i j
      have hInd := isInduced_toSubgraph_of_isCycle hG hc
      exact ⟨fun hadj ↦ e.map_rel_iff.mp (hInd (e i).2 (e j).2 hadj),
        fun hadj ↦ c.toSubgraph.adj_sub (e.map_rel_iff.mpr hadj)⟩ }

/-- In a unicyclic graph, `cycleVerts G` equals the image of any cycle embedding. -/
theorem cycleVerts_eq_range_cycleEmbedding {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n : ℕ} (f : cycleGraph (n + 3) ↪g G) :
    cycleVerts G = Set.range f := by
  let cG := (cycleGraph.cycle n).map f.toHom
  have hcG : cG.IsCycle := cycleGraph.isCycle_cycle.map f.injective
  ext x; rw [mem_cycleVerts_iff_of_isCycle hG hcG]
  simp only [cG, Walk.support_map, List.mem_map, Set.mem_range]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, cycleGraph.mem_support_cycle i, hi⟩⟩

/-- Extract the index of a cycle vertex under a cycle embedding. -/
theorem exists_index_of_mem_cycleVerts {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n : ℕ} (f : cycleGraph (n + 3) ↪g G) {v : V} (hv : v ∈ cycleVerts G) :
    ∃ i : Fin (n + 3), f i = v := by
  rwa [cycleVerts_eq_range_cycleEmbedding hG f, Set.mem_range] at hv

/-- Every vertex in the image of a cycle embedding lies in `cycleVerts G`. -/
theorem mem_cycleVerts_cycleEmbedding {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n : ℕ} (f : cycleGraph (n + 3) ↪g G) (i : Fin (n + 3)) :
    f i ∈ cycleVerts G := by
  rw [cycleVerts_eq_range_cycleEmbedding hG f]; exact ⟨i, rfl⟩

/-- Any copy `f : Copy P G` between finite unicyclic graphs commutes with `unicyclicProj`,
maps `cycleVerts P` onto `cycleVerts G`, and preserves all distances (`3`-induced). -/
theorem unicyclic_copy_isometric {W V : Type*} [Fintype W] [Fintype V]
    {P : SimpleGraph W} {G : SimpleGraph V} [DecidableRel P.Adj] [DecidableRel G.Adj]
    (hP : P.IsUnicyclic) (hG : G.IsUnicyclic) (f : Copy P G) :
    (∀ u : W, unicyclicProj hG (f u) = f (unicyclicProj hP u)) ∧
      (∀ v ∈ cycleVerts G, ∃ w ∈ cycleVerts P, f w = v) ∧
      (∀ u v : W, P.dist u v = G.dist (f u) (f v)) ∧
      IsTInducedCopy 3 P G f := by
  classical
  obtain ⟨w₀, cP, hcP⟩ := not_isAcyclic_iff_exists_isCycle.mp hP.not_isAcyclic
  let cG : G.Walk (f w₀) (f w₀) := cP.map f.toHom
  have hcG : cG.IsCycle := hcP.map f.injective
  have hCV_P : ∀ w : W, w ∈ cycleVerts P ↔ w ∈ cP.support :=
    fun _ ↦ mem_cycleVerts_iff_of_isCycle hP hcP
  have hCV_G : ∀ v : V, v ∈ cycleVerts G ↔ v ∈ cG.support :=
    fun _ ↦ mem_cycleVerts_iff_of_isCycle hG hcG
  have hCE_iff : ∀ a b : W, s(f a, f b) ∈ cycleEdges G ↔ s(a, b) ∈ cycleEdges P := by
    intro a b
    rw [mem_cycleEdges_iff_of_isCycle hG hcG, mem_cycleEdges_iff_of_isCycle hP hcP]
    simp only [cG, Walk.edges_map, List.mem_map]
    refine ⟨fun ⟨e, he, heq⟩ ↦ ?_, fun h ↦ ⟨s(a, b), h, rfl⟩⟩
    induction e using Sym2.ind with
    | _ x y =>
      change s(f x, f y) = s(f a, f b) at heq
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rwa [← f.injective hx, ← f.injective hy]
      · rw [Sym2.eq_swap]; rwa [← f.injective hx, ← f.injective hy]
  let fDel : Copy (P.deleteEdges (cycleEdges P)) (G.deleteEdges (cycleEdges G)) :=
    ⟨⟨f, fun {a b} hab ↦ by
      rw [deleteEdges_adj] at hab ⊢
      exact ⟨f.toHom.map_adj hab.1, fun h ↦ hab.2 ((hCE_iff a b).mp h)⟩⟩, f.injective⟩
  have hProj : ∀ u : W, unicyclicProj hG (f u) = f (unicyclicProj hP u) := fun u ↦ by
    symm; rw [eq_unicyclicProj_iff hG]
    refine ⟨?_, (reachable_deleteEdges_unicyclicProj hP u).map fDel.toHom⟩
    rw [hCV_G]; simp only [cG, Walk.support_map, List.mem_map]
    exact ⟨unicyclicProj hP u, (hCV_P _).mp (unicyclicProj_mem_cycleVerts hP u), rfl⟩
  have hSurjCV : ∀ v ∈ cycleVerts G, ∃ w ∈ cycleVerts P, f w = v := by
    intro v hv; rw [hCV_G] at hv; simp only [cG, Walk.support_map, List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv; exact ⟨w, (hCV_P w).mpr hw, rfl⟩
  have hMapMem : ∀ z : W, z ∈ cP.support → f z ∈ cG.toSubgraph.verts := fun z hz ↦ by
    rw [Walk.mem_verts_toSubgraph]; simp only [cG, Walk.support_map, List.mem_map]
    exact ⟨z, hz, rfl⟩
  have hDistCV : ∀ x y : W, x ∈ cycleVerts P → y ∈ cycleVerts P →
      P.dist x y = G.dist (f x) (f y) := by
    intro x y hx hy
    let isoC : cP.toSubgraph.coe ≃g cG.toSubgraph.coe :=
      { toEquiv := Equiv.ofBijective
          (fun z : cP.toSubgraph.verts ↦ ⟨f z.1, hMapMem z.1 (cP.mem_verts_toSubgraph.mp z.2)⟩)
          ⟨fun a b hab ↦ Subtype.ext (f.injective (congrArg Subtype.val hab)),
           fun ⟨v, hv⟩ ↦ by
            have hv' := cG.mem_verts_toSubgraph.mp hv
            simp only [cG, Walk.support_map, List.mem_map] at hv'
            obtain ⟨w, hw, rfl⟩ := hv'
            exact ⟨⟨w, cP.mem_verts_toSubgraph.mpr hw⟩, rfl⟩⟩
        map_rel_iff' := fun {a b} ↦ by
          change cG.toSubgraph.Adj (f a.1) (f b.1) ↔ cP.toSubgraph.Adj a.1 b.1
          rw [cG.adj_toSubgraph_iff_mem_edges, ← mem_cycleEdges_iff_of_isCycle hG hcG, hCE_iff,
            mem_cycleEdges_iff_of_isCycle hP hcP, ← cP.adj_toSubgraph_iff_mem_edges] }
    have hed1 := edist_coe_toSubgraph_of_isCycle hP hcP
      ⟨x, cP.mem_verts_toSubgraph.mpr ((hCV_P x).mp hx)⟩
      ⟨y, cP.mem_verts_toSubgraph.mpr ((hCV_P y).mp hy)⟩
    have hed2 := edist_coe_toSubgraph_of_isCycle hG hcG
      ⟨f x, hMapMem x ((hCV_P x).mp hx)⟩ ⟨f y, hMapMem y ((hCV_P y).mp hy)⟩
    rw [SimpleGraph.dist, SimpleGraph.dist,
      hed1.symm.trans ((isoC.edist_eq _ _).symm.trans hed2)]
  have hDistSame : ∀ u v : W, unicyclicProj hP u = unicyclicProj hP v →
      P.dist u v = G.dist (f u) (f v) := by
    intro u v huv
    rw [unicyclic_dist_eq_of_proj_eq hP huv,
      unicyclic_dist_eq_of_proj_eq hG (by rw [hProj, hProj, huv])]
    have hrP := (reachable_deleteEdges_cycleEdges_iff hP).mpr huv
    obtain ⟨q, hq, hqlen⟩ := hrP.exists_path_of_dist
    obtain ⟨q', hq', hq'len⟩ := (hrP.map fDel.toHom).exists_path_of_dist
    have hqq' : q.map fDel.toHom = q' := Subtype.mk.inj
      (((deleteEdges_cycleEdges_isAcyclic G).subsingleton_path (f u) (f v)).elim
        ⟨_, hq.map fDel.injective⟩ ⟨q', hq'⟩)
    change q'.length = (G.deleteEdges (cycleEdges G)).dist (f u) (f v) at hq'len
    rw [← hqlen, ← hq'len, ← hqq', Walk.length_map]
  have hDistAll : ∀ u v : W, P.dist u v = G.dist (f u) (f v) := fun u v ↦ by
    by_cases huv : unicyclicProj hP u = unicyclicProj hP v
    · exact hDistSame u v huv
    · rw [unicyclic_dist_eq_of_proj_ne hP huv,
        unicyclic_dist_eq_of_proj_ne hG (by rw [hProj, hProj]; exact f.injective.ne huv),
        hProj u, hProj v, hDistSame u _ (unicyclicProj_idem hP u).symm,
        hDistSame v _ (unicyclicProj_idem hP v).symm,
        hDistCV _ _ (unicyclicProj_mem_cycleVerts hP u) (unicyclicProj_mem_cycleVerts hP v)]
  refine ⟨hProj, hSurjCV, hDistAll, fun u v _ ↦ ?_⟩
  rw [← (hP.1 u v).coe_dist_eq_edist, ← (hG.1 (f u) (f v)).coe_dist_eq_edist, hDistAll u v]

/-- Any copy `f : Copy P G` between finite unicyclic graphs gives `HasThreeInducedCopy P G`. -/
theorem hasThreeInducedCopy_of_unicyclic_copy {W V : Type*} [Fintype W] [Fintype V]
    {P : SimpleGraph W} {G : SimpleGraph V} [DecidableRel P.Adj] [DecidableRel G.Adj]
    (hP : P.IsUnicyclic) (hG : G.IsUnicyclic) (f : Copy P G) :
    HasThreeInducedCopy P G :=
  ⟨f, (unicyclic_copy_isometric hP hG f).2.2.2⟩

/-- Transfer `D_3`-connectivity along a unicyclic copy whose target pattern has radius `≥ 2`
off each cycle vertex's projection fiber. -/
theorem distGraph_three_connected_of_unicyclic_copy_of_cycle_dist {W V : Type*}
    [Fintype W] [Fintype V]
    {P : SimpleGraph W} {G : SimpleGraph V} [DecidableRel P.Adj] [DecidableRel G.Adj]
    (hP : P.IsUnicyclic) (hG : G.IsUnicyclic) (hD3P : (P.distGraph 3).Connected)
    (hRad : ∀ w ∈ cycleVerts P, ∃ u : W, unicyclicProj hP u ≠ w ∧ 2 ≤ P.dist w u)
    (f : Copy P G) : (G.distGraph 3).Connected := by
  classical
  obtain ⟨hProj, hSurjCV, hDistAll, hInd⟩ := unicyclic_copy_isometric hP hG f
  refine distGraph_three_connected_of_isTInducedCopy hG.1 f hInd hD3P fun x hx ↦ ?_
  obtain ⟨w, hw, hfw⟩ := hSurjCV (unicyclicProj hG x) (unicyclicProj_mem_cycleVerts hG x)
  have hdx : 1 ≤ G.dist x (f w) := hG.1.pos_dist_of_ne (fun h ↦ hx ⟨w, h.symm⟩)
  obtain ⟨u, hu_ne, hwu⟩ := hRad w hw
  refine ⟨u, ?_⟩
  rw [unicyclic_dist_eq_of_proj_ne hG (by rw [← hfw, hProj u]; exact f.injective.ne hu_ne.symm),
    ← hfw, hProj u]
  have hwu_eq : P.dist w u = P.dist w (unicyclicProj hP u) + P.dist u (unicyclicProj hP u) := by
    simpa [unicyclicProj_eq_self_of_mem hP hw] using unicyclic_dist_eq_of_proj_ne hP (u := w)
      (v := u) (by rw [unicyclicProj_eq_self_of_mem hP hw]; exact hu_ne.symm)
  rw [← hDistAll w (unicyclicProj hP u), ← hDistAll u (unicyclicProj hP u)]; omega

/-- Every cycle vertex of an `(n+3)`-unicyclic graph has degree at least `2`. -/
theorem two_le_degree_cycleEmbedding {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (f : cycleGraph (n + 3) ↪g G) (i : Fin (n + 3)) :
    2 ≤ G.degree (f i) := by
  classical
  rw [← cycleGraph_degree_three_le (n := n) (v := i), ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn f (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
  exact (mem_neighborFinset _ _ _).mpr (f.map_rel_iff.mpr ((mem_neighborFinset _ _ _).mp hj))

/-- A cycle vertex has degree `≥ 3` iff it has an off-cycle neighbor. -/
theorem exists_offCycle_neighbor_iff_three_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n : ℕ} (f : cycleGraph (n + 3) ↪g G) (i : Fin (n + 3)) :
    (∃ y ∉ cycleVerts G, G.Adj (f i) y) ↔ 3 ≤ G.degree (f i) := by
  classical
  have hCV := cycleVerts_eq_range_cycleEmbedding hG f
  have hpart := (Finset.card_filter_add_card_filter_not
    (p := fun v ↦ v ∈ cycleVerts G) (s := G.neighborFinset (f i))).symm
  rw [card_neighborFinset_eq_degree] at hpart
  have hCcard : ((G.neighborFinset (f i)).filter (· ∈ cycleVerts G)).card = 2 := by
    rw [← cycleGraph_degree_three_le (n := n) (v := i), ← card_neighborFinset_eq_degree]; symm
    refine Finset.card_bij (fun (j : Fin (n + 3)) _ ↦ f j) (fun j hj ↦ ?_)
      (fun _ _ _ _ hab ↦ f.injective hab) (fun v hv ↦ ?_)
    · rw [Finset.mem_filter, mem_neighborFinset, hCV]
      exact ⟨f.map_rel_iff.mpr ((mem_neighborFinset _ i j).mp hj), j, rfl⟩
    · rw [Finset.mem_filter, mem_neighborFinset, hCV] at hv; obtain ⟨hadj, j, rfl⟩ := hv
      exact ⟨j, (mem_neighborFinset _ i j).mpr (f.map_rel_iff.mp hadj), rfl⟩
  have hpos_iff : 0 < ((G.neighborFinset (f i)).filter (fun v ↦ v ∉ cycleVerts G)).card ↔
      ∃ y ∉ cycleVerts G, G.Adj (f i) y := by
    rw [Finset.card_pos]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, (Finset.mem_filter.mp hy).2,
      (mem_neighborFinset _ _ _).mp (Finset.mem_filter.mp hy).1⟩,
      fun ⟨y, hynot, hyadj⟩ ↦ ⟨y, Finset.mem_filter.mpr
        ⟨(mem_neighborFinset _ _ _).mpr hyadj, hynot⟩⟩⟩
  rw [← hpos_iff]; omega

/-- A degree-`2` cycle vertex has a singleton `unicyclicProj` fiber. -/
theorem projFiber_eq_singleton_of_degree_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n : ℕ} (f : cycleGraph (n + 3) ↪g G) {i : Fin (n + 3)} (hdeg : G.degree (f i) = 2)
    {v : V} : unicyclicProj hG v = f i ↔ v = f i := by
  have hfi := mem_cycleVerts_cycleEmbedding hG f i
  refine ⟨fun hp ↦ ?_, ?_⟩
  · by_contra hvne
    obtain ⟨q, _, _⟩ := (reachable_deleteEdges_unicyclicProj hG v).symm.exists_path_of_dist
    have hnnil : ¬q.Nil := Walk.not_nil_of_ne (by rw [hp]; exact Ne.symm hvne)
    have hadj_del : (G.deleteEdges (cycleEdges G)).Adj (f i) q.snd := hp ▸ q.adj_snd hnnil
    have hw_proj : unicyclicProj hG q.snd = f i := by
      have h1 := ((reachable_deleteEdges_cycleEdges_iff hG).mp hadj_del.reachable).symm
      rwa [unicyclicProj_eq_self_of_mem hG hfi] at h1
    have hw_not_CV : q.snd ∉ cycleVerts G := fun hwC ↦
      hadj_del.ne ((unicyclicProj_eq_self_of_mem hG hwC).symm.trans hw_proj).symm
    have := (exists_offCycle_neighbor_iff_three_le_degree hG f i).mp
      ⟨q.snd, hw_not_CV, (deleteEdges_adj.mp hadj_del).1⟩
    omega
  · rintro rfl; exact unicyclicProj_eq_self_of_mem hG hfi

/-- Projection and distance of an off-cycle neighbor of a cycle vertex. -/
theorem offCycle_neighbor_proj_and_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {x y : V} (hx : x ∈ cycleVerts G) (hy : y ∉ cycleVerts G) (hadj : G.Adj x y) :
    unicyclicProj hG y = x ∧ G.dist y x = 1 := by
  have hne_ce : s(y, x) ∉ cycleEdges G := fun ⟨u, c, hc, hec⟩ ↦
    hy ⟨u, c, hc, c.fst_mem_support_of_mem_edges hec⟩
  exact ⟨((eq_unicyclicProj_iff hG).mpr ⟨hx, (deleteEdges_adj.mpr ⟨hadj.symm, hne_ce⟩).reachable⟩
    ).symm, dist_eq_one_iff_adj.mpr hadj.symm⟩

/-- Projection and distance along a two-step off-cycle path from a cycle vertex. -/
theorem offCycle_two_step_proj_and_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {x a b : V} (hx : x ∈ cycleVerts G) (ha_not : a ∉ cycleVerts G)
    (hxa : G.Adj x a) (hbx : b ≠ x) (hab : G.Adj a b) :
    unicyclicProj hG a = x ∧ G.dist a x = 1 ∧ unicyclicProj hG b = x ∧ G.dist b x = 2 := by
  obtain ⟨hap, had⟩ := offCycle_neighbor_proj_and_dist hG hx ha_not hxa
  have hxa_del : (G.deleteEdges (cycleEdges G)).Adj x a := deleteEdges_adj.mpr
    ⟨hxa, fun ⟨u, c, hc, hec⟩ ↦ ha_not ⟨u, c, hc, c.snd_mem_support_of_mem_edges hec⟩⟩
  have hab_del : (G.deleteEdges (cycleEdges G)).Adj a b := deleteEdges_adj.mpr
    ⟨hab, fun ⟨u, c, hc, hec⟩ ↦ ha_not ⟨u, c, hc, c.fst_mem_support_of_mem_edges hec⟩⟩
  have hbp : unicyclicProj hG b = x :=
    ((reachable_deleteEdges_cycleEdges_iff hG).mp hab_del.reachable).symm.trans hap
  have hp2 : (Walk.cons hxa_del (Walk.cons hab_del Walk.nil)).IsPath :=
    (Walk.cons_isPath_iff _ _).mpr ⟨hab_del.isPath_toWalk, by simp [hxa.ne, hbx.symm]⟩
  obtain ⟨q, hq, hqlen⟩ := (hxa_del.reachable.trans hab_del.reachable).exists_path_of_dist
  have hqp : Walk.cons hxa_del (Walk.cons hab_del Walk.nil) = q := Subtype.mk.inj
    (((deleteEdges_cycleEdges_isAcyclic G).subsingleton_path x b).elim ⟨_, hp2⟩ ⟨q, hq⟩)
  refine ⟨hap, had, hbp, ?_⟩
  rw [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_eq hG
    ((unicyclicProj_eq_self_of_mem hG hx).trans hbp.symm), ← hqlen, ← hqp]; rfl

/-- Either a cycle fiber contains a two-step off-cycle path or every vertex in the fiber has
distance `≤ 1` to the cycle vertex. -/
theorem exists_nonleaf_or_fiber_dist_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n : ℕ} (fc : cycleGraph (n + 3) ↪g G) (i : Fin (n + 3)) :
    (∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc i) a ∧ b ≠ fc i ∧ G.Adj a b) ∨
      ∀ v : V, unicyclicProj hG v = fc i → G.dist v (fc i) ≤ 1 := by
  by_cases hex : ∃ a b : V, a ∉ cycleVerts G ∧ G.Adj (fc i) a ∧ b ≠ fc i ∧ G.Adj a b
  · exact Or.inl hex
  · right; intro v hv; by_contra hgt
    obtain ⟨q, hq, hqlen⟩ := ((reachable_deleteEdges_cycleEdges_iff hG).mpr
      ((unicyclicProj_eq_self_of_mem hG
        (mem_cycleVerts_cycleEmbedding hG fc i)).trans hv.symm)).exists_path_of_dist
    have hq_eq : q.length = G.dist v (fc i) := by
      rw [hqlen, SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_eq hG
        (hv.trans (unicyclicProj_eq_self_of_mem hG
          (mem_cycleVerts_cycleEmbedding hG fc i)).symm)]
    have ha_del : (G.deleteEdges (cycleEdges G)).Adj (fc i) (q.getVert 1) := by
      simpa using q.adj_getVert_succ (by omega : 0 < q.length)
    have hab_del : (G.deleteEdges (cycleEdges G)).Adj (q.getVert 1) (q.getVert 2) :=
      q.adj_getVert_succ (by omega : 1 < q.length)
    have ha_proj : unicyclicProj hG (q.getVert 1) = fc i := by
      have h1 := ((reachable_deleteEdges_cycleEdges_iff hG).mp ha_del.reachable).symm
      rwa [unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG fc i)] at h1
    have ha_not : q.getVert 1 ∉ cycleVerts G := fun haC ↦
      ha_del.ne ((unicyclicProj_eq_self_of_mem hG haC).symm.trans ha_proj).symm
    have hbf : q.getVert 2 ≠ fc i := fun h ↦ by
      have := hq.getVert_injOn (by omega : 2 ≤ q.length) (by omega : 0 ≤ q.length)
        (h.trans (Walk.getVert_zero q).symm); omega
    exact hex ⟨q.getVert 1, q.getVert 2, ha_not, (deleteEdges_adj.mp ha_del).1, hbf,
      (deleteEdges_adj.mp hab_del).1⟩

/-- Deleting the projection fiber of one cycle vertex in a $C_3$- or $C_4$-unicyclic graph
yields an isometric ($3$-induced) subtree. -/
theorem deleteProjFiber_isTree_and_isometric {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n : ℕ} (hn : n ≤ 1) (f : cycleGraph (n + 3) ↪g G) (rIdx : Fin (n + 3)) :
    let H : G.Subgraph := (⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ f rIdx}
    H.coe.IsTree ∧ (∀ x y : H.verts, H.coe.dist x y = G.dist x.1 y.1) ∧ IsTInduced G H 3 := by
  intro H
  have hVerts : ∀ v : V, v ∈ H.verts ↔ unicyclicProj hG v ≠ f rIdx := fun v ↦ by simp [H]
  have hMemCyc : ∀ a : Fin (n + 3), a ≠ rIdx → f a ∈ H.verts := fun a ha ↦ by
    rw [hVerts, unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG f a)]
    exact f.injective.ne ha
  have hProjMem : ∀ x : H.verts, unicyclicProj hG x.1 ∈ H.verts := fun x ↦
    (hVerts _).mpr (by rw [unicyclicProj_idem]; exact (hVerts x.1).mp x.2)
  have hLiftDel : ∀ {a b : V} (w : (G.deleteEdges (cycleEdges G)).Walk a b)
      (ha : unicyclicProj hG a ≠ f rIdx) (hb : unicyclicProj hG b ≠ f rIdx),
      ∃ wH : H.coe.Walk ⟨a, (hVerts a).mpr ha⟩ ⟨b, (hVerts b).mpr hb⟩,
        wH.length = w.length := by
    intro a b w; induction w with
    | nil => exact fun _ _ ↦ ⟨Walk.nil, rfl⟩
    | @cons a a' b hadj _ ih =>
      intro ha hb
      have ha' : unicyclicProj hG a' ≠ f rIdx := by
        rw [← (reachable_deleteEdges_cycleEdges_iff hG).mp hadj.reachable]; exact ha
      obtain ⟨wH, hwH⟩ := ih ha' hb
      have hadjH : H.coe.Adj ⟨a, (hVerts a).mpr ha⟩ ⟨a', (hVerts a').mpr ha'⟩ :=
        ⟨by simpa [H] using ha, by simpa [H] using ha', (deleteEdges_adj.mp hadj).1⟩
      exact ⟨Walk.cons hadjH wH, by rw [Walk.length_cons, hwH, Walk.length_cons]⟩
  have hCycDist : ∀ (i j : Fin (n + 3)) (hi : i ≠ rIdx) (hj : j ≠ rIdx),
      ∃ wH : H.coe.Walk ⟨f i, hMemCyc i hi⟩ ⟨f j, hMemCyc j hj⟩,
        wH.length ≤ G.dist (f i) (f j) := by
    intro i j hi hj
    have mkAdj : ∀ (a b : Fin (n + 3)) (ha : a ≠ rIdx) (hb : b ≠ rIdx),
        (cycleGraph (n + 3)).Adj a b → H.coe.Adj ⟨f a, hMemCyc a ha⟩ ⟨f b, hMemCyc b hb⟩ :=
      fun a b ha hb hab ↦ ⟨hMemCyc a ha, hMemCyc b hb, f.map_rel_iff.mpr hab⟩
    by_cases hij : i = j
    · subst hij; exact ⟨Walk.nil, by simp⟩
    · by_cases hadjC : (cycleGraph (n + 3)).Adj i j
      · exact ⟨(mkAdj i j hi hj hadjC).toWalk, by
          simp [Nat.one_le_iff_ne_zero, (hG.1.dist_eq_zero_iff).not.mpr (f.injective.ne hij)]⟩
      · obtain rfl : n = 1 := by
          rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
          · exfalso; rw [cycleGraph_three_eq_top] at hadjC; exact hadjC hij
          · rfl
        have h2le : 2 ≤ G.dist (f i) (f j) := by
          have := hG.1.pos_dist_of_ne (f.injective.ne hij)
          have : G.dist (f i) (f j) ≠ 1 :=
            fun h1 ↦ hadjC (f.map_rel_iff.mp (dist_eq_one_iff_adj.mp h1))
          omega
        obtain ⟨k, _, _, hkr, hik, hkj_adj⟩ : ∃ k : Fin 4,
            k ≠ i ∧ k ≠ j ∧ k ≠ rIdx ∧ (cycleGraph 4).Adj i k ∧ (cycleGraph 4).Adj k j := by
          fin_cases rIdx <;> fin_cases i <;> fin_cases j <;>
            (try exact False.elim (hi rfl)) <;> (try exact False.elim (hj rfl)) <;>
            (try exact False.elim (hij rfl)) <;> (try exact False.elim (hadjC (by decide))) <;>
            decide
        exact ⟨Walk.cons (mkAdj i k hi hkr hik) (mkAdj k j hkr hj hkj_adj).toWalk, by simpa⟩
  have hSameDist : ∀ x y : H.verts, unicyclicProj hG x.1 = unicyclicProj hG y.1 →
      H.coe.Reachable x y ∧ H.coe.dist x y ≤ G.dist x.1 y.1 := by
    intro x y hxy; rw [unicyclic_dist_eq_of_proj_eq hG hxy]
    obtain ⟨p, hp⟩ := ((reachable_deleteEdges_cycleEdges_iff hG).mpr hxy).exists_walk_length_eq_dist
    obtain ⟨wH, hwH⟩ := hLiftDel p ((hVerts x.1).mp x.2) ((hVerts y.1).mp y.2)
    exact ⟨⟨wH⟩, (H.coe.dist_le wH).trans_eq (hwH.trans hp)⟩
  have hConn : H.coe.Connected := by
    have hi₀ : rIdx + 1 ≠ rIdx := by intro h; have := sub_eq_zero.mpr h; simp at this
    let _ : Nonempty H.verts := ⟨⟨f (rIdx + 1), hMemCyc _ hi₀⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    have hrx := (hSameDist x ⟨unicyclicProj hG x.1, hProjMem x⟩ (unicyclicProj_idem hG x.1).symm).1
    have hry := (hSameDist y ⟨unicyclicProj hG y.1, hProjMem y⟩ (unicyclicProj_idem hG y.1).symm).1
    obtain ⟨ix, rfl_ix⟩ := exists_index_of_mem_cycleVerts hG f (unicyclicProj_mem_cycleVerts hG x.1)
    obtain ⟨iy, rfl_iy⟩ := exists_index_of_mem_cycleVerts hG f (unicyclicProj_mem_cycleVerts hG y.1)
    have hix : ix ≠ rIdx := fun h ↦ ((hVerts x.1).mp x.2) (rfl_ix.symm.trans (congrArg f h))
    have hiy : iy ≠ rIdx := fun h ↦ ((hVerts y.1).mp y.2) (rfl_iy.symm.trans (congrArg f h))
    obtain ⟨wC, _⟩ := hCycDist ix iy hix hiy
    rw [show (⟨unicyclicProj hG x.1, hProjMem x⟩ : H.verts) = ⟨f ix, hMemCyc ix hix⟩ from
      Subtype.ext rfl_ix.symm] at hrx
    rw [show (⟨unicyclicProj hG y.1, hProjMem y⟩ : H.verts) = ⟨f iy, hMemCyc iy hiy⟩ from
      Subtype.ext rfl_iy.symm] at hry
    exact (hrx.trans ⟨wC⟩).trans hry.symm
  have hAcyc : H.coe.IsAcyclic := by
    intro u c hc
    have hm := (mem_cycleVerts_iff_of_isCycle hG (hc.map H.hom_injective)).mp
      (mem_cycleVerts_cycleEmbedding hG f rIdx)
    obtain ⟨z, _, hz⟩ := List.mem_map.mp (Walk.support_map H.hom c ▸ hm)
    change z.1 = f rIdx at hz
    exact ((hVerts z.1).mp z.2) (by
      rw [hz, unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG f rIdx)])
  have hDistEq : ∀ x y : H.verts, H.coe.dist x y = G.dist x.1 y.1 := fun x y ↦ by
    refine le_antisymm ?_ ?_
    · by_cases hxy : unicyclicProj hG x.1 = unicyclicProj hG y.1
      · exact (hSameDist x y hxy).2
      · rw [unicyclic_dist_eq_of_proj_ne hG hxy]
        obtain ⟨ix, rfl_ix⟩ :=
          exists_index_of_mem_cycleVerts hG f (unicyclicProj_mem_cycleVerts hG x.1)
        obtain ⟨iy, rfl_iy⟩ :=
          exists_index_of_mem_cycleVerts hG f (unicyclicProj_mem_cycleVerts hG y.1)
        have hix : ix ≠ rIdx := fun h ↦ ((hVerts x.1).mp x.2) (rfl_ix.symm.trans (congrArg f h))
        have hiy : iy ≠ rIdx := fun h ↦ ((hVerts y.1).mp y.2) (rfl_iy.symm.trans (congrArg f h))
        let rxH : H.verts := ⟨f ix, hMemCyc ix hix⟩
        let ryH : H.verts := ⟨f iy, hMemCyc iy hiy⟩
        have hd1 : H.coe.dist x rxH ≤ G.dist x.1 (unicyclicProj hG x.1) := by
          rw [show rxH = ⟨unicyclicProj hG x.1, hProjMem x⟩ from Subtype.ext rfl_ix]
          exact (hSameDist x _ (unicyclicProj_idem hG x.1).symm).2
        have hd3 : H.coe.dist ryH y ≤ G.dist y.1 (unicyclicProj hG y.1) := by
          rw [SimpleGraph.dist_comm (G := H.coe) (u := ryH) (v := y),
            show ryH = ⟨unicyclicProj hG y.1, hProjMem y⟩ from Subtype.ext rfl_iy]
          exact (hSameDist y _ (unicyclicProj_idem hG y.1).symm).2
        obtain ⟨wC, hwC⟩ := hCycDist ix iy hix hiy
        have hd2 : H.coe.dist rxH ryH ≤ G.dist (unicyclicProj hG x.1) (unicyclicProj hG y.1) :=
          (H.coe.dist_le wC).trans (by simpa [rfl_ix, rfl_iy] using hwC)
        have htri1 := hConn.dist_triangle (u := x) (v := rxH) (w := y)
        have htri2 := hConn.dist_triangle (u := rxH) (v := ryH) (w := y)
        omega
    · obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist x y
      exact (G.dist_le (p.map H.hom)).trans_eq ((Walk.length_map H.hom p).trans hp)
  exact ⟨⟨hConn, hAcyc⟩, hDistEq, (isTInduced_iff_dist hG.1).mpr fun x y _ ↦ hDistEq x y⟩

/-- No vertex in a leaf-only cycle projection fiber is an inner node of the fiber-deleted tree
when `fc j` has only one remaining cycle neighbor outside `fc rIdx`. -/
theorem not_isInnerNode_of_leaf_fiber {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n : ℕ} (fc : cycleGraph (n + 3) ↪g G) {rIdx j k₀ : Fin (n + 3)}
    (hCycNbr : ∀ iu : Fin (n + 3), iu ≠ rIdx → (cycleGraph (n + 3)).Adj j iu → iu = k₀)
    (hleafj : ∀ v : V, unicyclicProj hG v = fc j → G.dist v (fc j) ≤ 1)
    {w : ((⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ fc rIdx}).verts}
    (hwp : unicyclicProj hG w.1 = fc j)
    (hw : IsInnerNode ((⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ fc rIdx}).coe w) :
    False := by
  let H : G.Subgraph := (⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ fc rIdx}
  change IsInnerNode H.coe w at hw
  by_cases hwj : w.1 = fc j
  · obtain ⟨_, w₁, w₂, hw12, hwa1, hwa2, ⟨z₁, hz1, hza1⟩, ⟨z₂, hz2, hza2⟩⟩ := hw
    have only_k0 : ∀ (u' z' : H.verts), H.coe.Adj w u' → z' ≠ w → H.coe.Adj u' z' →
        u'.1 = fc k₀ := by
      intro u' z' hwu huz' huz
      have hju_G : G.Adj (fc j) u'.1 := hwj ▸ hwu.2.2
      by_cases hup : unicyclicProj hG u'.1 = fc j
      · have hdu : G.dist u'.1 (fc j) = 1 := dist_eq_one_iff_adj.mpr hju_G.symm
        have hu_notC : u'.1 ∉ cycleVerts G := fun huC ↦ by
          have := (unicyclicProj_eq_self_of_mem hG huC).symm.trans hup
          rw [this, SimpleGraph.dist_self] at hdu; omega
        obtain ⟨_, _, hzp, hzd⟩ := offCycle_two_step_proj_and_dist hG
          (mem_cycleVerts_cycleEmbedding hG fc j) hu_notC hju_G
          (fun h ↦ huz' (Subtype.ext (h.trans hwj.symm))) huz.2.2
        have := hleafj z'.1 hzp; omega
      · have hju_C := (mem_cycleEdges_of_adj_of_unicyclicProj_ne hG hju_G
          (by rw [unicyclicProj_eq_self_of_mem hG (mem_cycleVerts_cycleEmbedding hG fc j)]
              exact Ne.symm hup)).2.2
        obtain ⟨iu, rfl_iu⟩ := exists_index_of_mem_cycleVerts hG fc hju_C
        have hadjC : (cycleGraph (n + 3)).Adj j iu := fc.map_rel_iff.mp (rfl_iu ▸ hju_G)
        have hiu_ne : iu ≠ rIdx := fun h ↦
          (by simpa [H] using u'.2 : unicyclicProj hG u'.1 ≠ fc rIdx) (by
            rw [← rfl_iu, h, unicyclicProj_eq_self_of_mem hG
              (mem_cycleVerts_cycleEmbedding hG fc rIdx)])
        exact rfl_iu.symm.trans (congrArg fc (hCycNbr iu hiu_ne hadjC))
    exact hw12 (Subtype.ext ((only_k0 w₁ z₁ hwa1 hz1 hza1).trans
      (only_k0 w₂ z₂ hwa2 hz2 hza2).symm))
  · obtain ⟨v₁, v₂, _, hv12, _, _, ha1, ha2, _⟩ := hw.1
    have hdw : G.dist w.1 (fc j) = 1 := by
      have := hleafj w.1 hwp; have := hG.1.pos_dist_of_ne hwj; omega
    have hw_notC : w.1 ∉ cycleVerts G := fun hwC ↦
      hwj ((unicyclicProj_eq_self_of_mem hG hwC).symm.trans hwp)
    have hadj_wj : G.Adj (fc j) w.1 := (dist_eq_one_iff_adj.mp hdw).symm
    by_cases hv1j : v₁.1 = fc j
    · obtain ⟨_, _, h2p, h2d⟩ := offCycle_two_step_proj_and_dist hG
        (mem_cycleVerts_cycleEmbedding hG fc j) hw_notC hadj_wj
        (fun h ↦ hv12 (Subtype.ext (hv1j.trans h.symm))) ha2.2.2
      have := hleafj v₂.1 h2p; omega
    · obtain ⟨_, _, h1p, h1d⟩ := offCycle_two_step_proj_and_dist hG
        (mem_cycleVerts_cycleEmbedding hG fc j) hw_notC hadj_wj hv1j ha1.2.2
      have := hleafj v₁.1 h1p; omega

/-- A $3$-induced copy of $H_t$ (`1 ≤ t`, `gcd(t, 3) = 1`) in a $C_3$- or $C_4$-unicyclic graph
implies `(G.distGraph 3).Connected`. -/
theorem distGraph_three_connected_of_hasThreeInducedCopy_htGraph_smallCycle
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {n : ℕ} (hn : n ≤ 1) (fc : cycleGraph (n + 3) ↪g G)
    {t : ℕ} (ht_pos : 1 ≤ t) (hgcd : Nat.gcd t 3 = 1)
    (hCopy : HasThreeInducedCopy (htGraph t) G) :
    (G.distGraph 3).Connected := by
  obtain ⟨f, hf⟩ := hCopy
  have hf_adj_iff : ∀ u v : HtVert t, G.Adj (f u) (f v) ↔ (htGraph t).Adj u v := fun u v ↦
    ⟨fun hadj ↦ edist_eq_one_iff_adj.mp ((hf (by
      rw [edist_eq_one_iff_adj.mpr hadj]; decide)).trans (edist_eq_one_iff_adj.mpr hadj)),
      fun hadj ↦ f.toHom.map_adj hadj⟩
  have hex_miss : ∃ i₀ : Fin (n + 3), fc i₀ ∉ Set.range f := by
    by_contra hnot; push Not at hnot; choose g hg using hnot
    have hg_inj : Function.Injective g := fun i j hij ↦
      fc.injective ((hg i).symm.trans ((congrArg f hij).trans (hg j)))
    let gHom : cycleGraph (n + 3) →g htGraph t :=
      ⟨g, fun {i j} hij ↦ (hf_adj_iff (g i) (g j)).mp (by
        rw [hg i, hg j]; exact fc.map_rel_iff.mpr hij)⟩
    exact (htGraph_isTree t).isAcyclic _ (cycleGraph.isCycle_cycle.map hg_inj (f := gHom))
  obtain ⟨i₀, hi₀⟩ := hex_miss
  obtain ⟨rIdx, hrIdx⟩ :
      ∃ rIdx : Fin (n + 3), ∀ u : HtVert t, unicyclicProj hG (f u) ≠ fc rIdx := by
    by_cases hall : ∀ u : HtVert t, unicyclicProj hG (f u) ≠ fc i₀
    · exact ⟨i₀, hall⟩
    · push Not at hall; obtain ⟨u₀, hu₀⟩ := hall; refine ⟨i₀ + 1, fun u hu ↦ ?_⟩
      have hne_i : fc (i₀ + 1) ≠ fc i₀ := fc.injective.ne (by
        intro h; have := sub_eq_zero.mpr h; simp at this)
      obtain ⟨p⟩ := (htGraph_connected t) u₀ u
      have hne_proj : unicyclicProj hG (f.toHom u₀) ≠ unicyclicProj hG (f.toHom u) := by
        change unicyclicProj hG (f u₀) ≠ unicyclicProj hG (f u); rw [hu₀, hu]; exact hne_i.symm
      have hmem := mem_support_of_unicyclicProj_ne hG (p.map f.toHom) hne_proj
      change unicyclicProj hG (f u₀) ∈ (p.map f.toHom).support at hmem
      rw [hu₀, Walk.support_map, List.mem_map] at hmem
      obtain ⟨w, _, hw⟩ := hmem; exact hi₀ ⟨w, hw⟩
  let H : G.Subgraph := (⊤ : G.Subgraph).induce {v : V | unicyclicProj hG v ≠ fc rIdx}
  obtain ⟨hTree, hDistEq, _⟩ := deleteProjFiber_isTree_and_isometric hG hn fc rIdx
  let fH : Copy (htGraph t) H.coe :=
    ⟨⟨fun u ↦ ⟨f u, by simpa [H] using hrIdx u⟩,
      fun {u v} huv ↦ ⟨by simpa [H] using hrIdx u, by simpa [H] using hrIdx v,
        f.toHom.map_adj huv⟩⟩,
      fun u v huv ↦ f.injective (Subtype.mk.inj huv)⟩
  have hedH := edist_eq_of_isAcyclic_of_copy hTree.isAcyclic (htGraph_connected t).preconnected
    fH .a1 .b1
  have hdG : G.dist (f .a1) (f .b1) = t + 4 := by
    change G.dist (fH .a1).1 (fH .b1).1 = t + 4
    rw [← hDistEq, SimpleGraph.dist, ← hedH, ← SimpleGraph.dist, htGraph_dist_a1_b1]
  exact distGraph_three_connected_of_five_le_dist hG.1 f.toSubgraph
    (a := f.isoToSubgraph .a1) (b := f.isoToSubgraph .b1)
    (by change 5 ≤ G.dist (f .a1) (f .b1); omega) ((isTInducedCopy_iff_toSubgraph f).mp hf)
    ((f.isoToSubgraph.distGraph 3).connected_iff.mp (distGraph_three_htGraph_connected hgcd))

/-- Boolean chain checker along a vertex list. -/
def adjChainBool {W : Type*} (r : W → W → Bool) : List W → Bool
  | [] => true
  | [_] => true
  | a :: b :: tl => r a b && adjChainBool r (b :: tl)

/-- Connectivity of `P` from a spanning `adjChainBool` path. -/
theorem connected_of_chainBool {W : Type*} [Nonempty W] {P : SimpleGraph W}
    {r : W → W → Bool} (hr : ∀ a b : W, r a b = true → P.Adj a b)
    (v₀ : W) (L : List W) (hc : adjChainBool r (v₀ :: L) = true) (hall : ∀ x : W, x ∈ v₀ :: L) :
    P.Connected := by
  have hreach : ∀ {a : W} {rest : List W}, adjChainBool r (a :: rest) = true →
      ∀ x ∈ a :: rest, P.Reachable a x := by
    intro a rest hch; induction rest generalizing a with
    | nil => intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Reachable.refl _
    | cons b tl ih =>
      obtain ⟨rab, htl⟩ := Bool.and_eq_true_iff.mp hch; intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact Reachable.refl _
      · exact (hr a b rab).reachable.trans (ih htl x hxtl)
  exact ⟨fun x y ↦ (hreach hc x (hall x)).symm.trans (hreach hc y (hall y))⟩

/-- Decidable Boolean adjacency checker for an explicit edge-pair list. -/
def pairAdjBool {n : ℕ} (L : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  L.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- Correctness of `pairAdjBool` against `Sym2` membership. -/
theorem pairAdjBool_iff {n : ℕ} {L : List (Fin n × Fin n)} {u v : Fin n} :
    pairAdjBool L u v = true ↔ s(u, v) ∈ L.map fun p ↦ s(p.1, p.2) := by
  simp [pairAdjBool]

/-- Computable Boolean checker for `dist = 3` adjacency from a Boolean adjacency predicate. -/
def finDist3Bool {n : ℕ} (adjB : Fin n → Fin n → Bool) (a b : Fin n) : Bool :=
  (a != b) && !adjB a b &&
    (List.finRange n).all (fun x ↦ !(adjB a x && adjB x b)) &&
    (List.finRange n).any fun x ↦ adjB a x && (List.finRange n).any fun y ↦ adjB x y && adjB y b

/-- Spanning chain certificate for `(P.distGraph 3).Connected` on `Fin n`. -/
theorem fin_distGraph_three_connected_of_chainBool {n : ℕ} [NeZero n]
    {P : SimpleGraph (Fin n)} {adjB : Fin n → Fin n → Bool}
    (hadj : ∀ u v : Fin n, adjB u v = true ↔ P.Adj u v)
    (v₀ : Fin n) (L : List (Fin n)) (hc : adjChainBool (finDist3Bool adjB) (v₀ :: L) = true)
    (hall : ∀ x : Fin n, x ∈ v₀ :: L) : (P.distGraph 3).Connected := by
  refine connected_of_chainBool (fun a b h ↦ distGraph_three_adj_iff_walks.mpr ?_) v₀ L hc hall
  simp only [finDist3Bool, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.all_eq_true,
    List.mem_finRange, List.any_eq_true] at h
  obtain ⟨⟨⟨hab, hnot1⟩, hnot2⟩, x, _, hx, y, _, hxy, hyb⟩ := h
  refine ⟨hab, fun h1 ↦ ?_, fun z ⟨hz1, hz2⟩ ↦ ?_,
    x, y, (hadj a x).mp hx, (hadj x y).mp hxy, (hadj y b).mp hyb⟩
  · rw [← hadj a b, hnot1] at h1; cases h1
  · have := hnot2 z trivial
    rw [Bool.and_eq_false_iff] at this
    rcases this with hza | hzb
    · rw [← hadj a z, hza] at hz1; cases hz1
    · rw [← hadj z b, hzb] at hz2; cases hz2

/-- Computable degree function on `Fin n` from a Boolean adjacency predicate. -/
def finDegBool {n : ℕ} (adjB : Fin n → Fin n → Bool) (v : Fin n) : ℕ :=
  (List.finRange n).countP (adjB v ·)

private lemma degree_eq_finDegBool {n : ℕ} {P : SimpleGraph (Fin n)} [DecidableRel P.Adj]
    {adjB : Fin n → Fin n → Bool} (hadj : ∀ u v : Fin n, adjB u v = true ↔ P.Adj u v)
    (v : Fin n) : P.degree v = finDegBool adjB v := by
  rw [← card_neighborFinset_eq_degree, finDegBool, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext u; simp [mem_neighborFinset, hadj]

/-- Unicyclicity on `Fin n` from connectivity and Boolean degree sum `2 * n`. -/
theorem isUnicyclic_of_finDegBool {n : ℕ} {P : SimpleGraph (Fin n)} [DecidableRel P.Adj]
    {adjB : Fin n → Fin n → Bool} (hadj : ∀ u v : Fin n, adjB u v = true ↔ P.Adj u v)
    (hConn : P.Connected) (hSum : ((List.finRange n).map (finDegBool adjB)).sum = 2 * n) :
    P.IsUnicyclic := by
  refine ⟨hConn, ?_⟩
  have hdeg : (∑ v : Fin n, P.degree v) = ((List.finRange n).map (finDegBool adjB)).sum := by
    simp_rw [degree_eq_finDegBool hadj]
    simpa [List.toFinset_finRange] using List.sum_toFinset (finDegBool adjB) (List.nodup_finRange n)
  have h2 := P.sum_degrees_eq_twice_card_edges; have hc := Fintype.card_fin n; omega

/-- Construct a `Copy P G` from a list of generating edges and injective projection/distance
coordinates relative to a cycle embedding `fc`. -/
def copyOfPairsAndProjDist {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {m k : ℕ} (fc : cycleGraph (m + 3) ↪g G)
    (P : SimpleGraph (Fin k)) (L : List (Fin k × Fin k))
    (hP_adj : ∀ u v : Fin k, P.Adj u v → s(u, v) ∈ L.map fun p ↦ s(p.1, p.2))
    (g : Fin k → V) (hEdges : ∀ p ∈ L, G.Adj (g p.1) (g p.2))
    (idx : Fin k → Fin (m + 3) × ℕ) (hIdx : Function.Injective idx)
    (hSpec : ∀ i : Fin k, unicyclicProj hG (g i) = fc (idx i).1 ∧
      G.dist (g i) (fc (idx i).1) = (idx i).2) :
    Copy P G where
  toHom :=
    { toFun := g
      map_rel' := fun {u v} huv ↦ by
        obtain ⟨p, hpL, hpEq⟩ := List.mem_map.mp (hP_adj u v huv)
        rcases Sym2.eq_iff.mp hpEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hEdges p hpL
        · exact (hEdges p hpL).symm }
  injective' i j hij := by
    change g i = g j at hij
    have hfst : (idx i).1 = (idx j).1 := fc.injective (by rw [← (hSpec i).1, hij, (hSpec j).1])
    exact hIdx (Prod.ext hfst (by rw [← (hSpec i).2, hij, hfst, (hSpec j).2]))

end SmallCycleProjection

end Papers.arxiv_2403_06132
