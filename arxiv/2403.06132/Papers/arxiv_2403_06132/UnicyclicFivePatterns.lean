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
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Pattern Subgraphs and Inner-Node Lemmas for $C_5$-Unicyclic Graphs

Isometric unicyclic-copy transfer, the seven $C_5$ pattern subgraphs forcing connectivity of
$D_3(G)$, $C_5$ root-component geometry, and inner-node sufficiency criteria on non-adjacent and
adjacent cycle vertices of degree at least $3$ under standard Lean axioms for
S. R. Musawi and S. H. Jafari, *Connectivity of $3$-distance graphs* (`arXiv:2403.06132v1`).

## Main declarations

- Isometric unicyclic transfer & computable `Fin` checks: `distThreeAdjBool`, `bfsList`,
  `connected_distGraph_three_of_bfsBool`, `isUnicyclic_of_bfs_and_degSum`,
  `not_connected_of_closed_set`, `not_connected_distGraph_three_of_bfsBool`,
  `unicyclicProj_copy_eq`, `dist_eq_of_isUnicyclic_copy`, `isTInducedCopy_of_isUnicyclic`,
  `distGraph_three_connected_of_unicyclic_copy`.
- Seven $C_5$ pattern graphs: `c5GraphOfEdges`, `c5GraphOfEdges_adj`, `c5Pat1`–`c5Pat7`,
  `HasC5PatternSubgraph`, `distGraph_three_connected_of_hasC5PatternSubgraph`.
- $C_5$ root-component geometry: `mem_compl_c5Four`, `InC5RootComp`,
  `inC5RootComp_iff_unicyclicProj_eq`, `IsC5TreeUnionIsolated`,
  `isC5TreeUnionIsolated_iff_proj_adj`.
- Inner-node connectivity criteria & $k = 0$ counterexample: `c5TwoNonadjLeavesGraph`,
  `not_connected_distGraph_three_c5TwoNonadjLeavesGraph`,
  `distGraph_three_connected_of_c5_nonadj_innerNode`,
  `distGraph_three_connected_of_c5_adj_innerNode`.

## Source correspondence

Section 2 (`main.tex`, lines 257–401):
- `\label{lem210}` (lines 259–331): `c5Pat1`–`c5Pat7`, `HasC5PatternSubgraph`,
  `distGraph_three_connected_of_hasC5PatternSubgraph`.
- `\label{lem211}` (lines 333–365): `distGraph_three_connected_of_c5_nonadj_innerNode` and
  boundary counterexample `not_connected_distGraph_three_c5TwoNonadjLeavesGraph`.
- `\label{lem212}` (lines 370–401): `distGraph_three_connected_of_c5_adj_innerNode`.

## Formalization Notes

In `\label{lem211}` (`main.tex`, line 334, `arXiv:2403.06132v1`),
the condition $d(u, x_1) = 3k$ requires $k \ge 1$ ($u \ne x_1$); when $k = 0$ ($u = x_1$), $x_1$
can be an inner node of $G$ while $D_3(G)$ is disconnected, as witnessed by
`not_connected_distGraph_three_c5TwoNonadjLeavesGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2403_06132

open SimpleGraph

/-! ### 1. Computable `distGraph 3` Check and Unicyclic-Copy Isometric Transfer -/

section UnicyclicCopyTransfer

private lemma distGraph_three_adj_iff {V : Type*} {G : SimpleGraph V} {u v : V} :
    (G.distGraph 3).Adj u v ↔
      u ≠ v ∧ ¬G.Adj u v ∧ (∀ w : V, ¬(G.Adj u w ∧ G.Adj w v)) ∧
        ∃ w₁ w₂ : V, G.Adj u w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ v := by
  rw [distGraph_adj]
  refine ⟨fun ⟨hne, hed⟩ ↦ ⟨hne, fun hadj ↦ ?_, fun w ⟨h1, h2⟩ ↦ ?_, ?_⟩,
    fun ⟨hne, hnadj, hno2, w₁, w₂, h1, h2, h3⟩ ↦ ⟨hne, ?_⟩⟩
  · have := edist_eq_one_iff_adj.mpr hadj; rw [hed] at this; exact absurd this (by decide)
  · have hle : G.edist u v ≤ 2 := G.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    rw [hed] at hle; exact absurd hle (by decide)
  · have hr : G.Reachable u v := reachable_of_edist_ne_top (hed ▸ by decide)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hlen : p.length = 3 := Nat.cast_inj.mp (by rw [hp, hr.coe_dist_eq_edist, hed])
    match p with
    | .cons h1 (.cons h2 (.cons h3 .nil)) => exact ⟨_, _, h1, h2, h3⟩
    | .nil | .cons _ .nil | .cons _ (.cons _ .nil) => simp at hlen
    | .cons _ (.cons _ (.cons _ (.cons _ _))) => simp [Walk.length_cons] at hlen
  · have hle : G.edist u v ≤ 3 := G.edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)))
    refine le_antisymm hle ?_; by_contra hlt; rw [not_le] at hlt
    lift G.edist u v to ℕ using ne_top_of_le_ne_top (by decide) hle with d hd
    have hr : G.Reachable u v := reachable_of_edist_ne_top (hd.symm ▸ ENat.natCast_ne_top d)
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hplen : p.length = d := Nat.cast_inj.mp (by rw [hp, hr.coe_dist_eq_edist, ← hd])
    have hdlt : d < 3 := Nat.cast_lt.mp hlt
    match p with
    | .nil => exact hne rfl | .cons ha .nil => exact hnadj ha
    | .cons ha (.cons hb .nil) => exact hno2 _ ⟨ha, hb⟩
    | .cons _ (.cons _ (.cons _ _)) => simp [Walk.length_cons] at hplen; omega

/-- Computable boolean decision procedure for exact-distance-$3$ adjacency on `Fin m`. -/
def distThreeAdjBool {m : ℕ} (adj : Fin m → Fin m → Bool) (u v : Fin m) : Bool :=
  (u != v) && !adj u v && !(List.finRange m).any (fun w ↦ adj u w && adj w v) &&
    (List.finRange m).any fun w₁ ↦
      adj u w₁ && (List.finRange m).any fun w₂ ↦ adj w₁ w₂ && adj w₂ v
private lemma distThreeAdjBool_iff {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {u v : Fin m} :
    distThreeAdjBool (fun a b ↦ decide (G.Adj a b)) u v = true ↔ (G.distGraph 3).Adj u v := by
  rw [distGraph_three_adj_iff]
  simp only [distThreeAdjBool, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_false, List.mem_finRange, decide_eq_true_eq, forall_const,
    List.any_eq_true, true_and]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, w₁, hw₁, w₂, hw₂, hw₃⟩ ↦ ⟨h1, h2, h3, w₁, w₂, hw₁, hw₂, hw₃⟩,
    fun ⟨h1, h2, h3, w₁, w₂, hw₁, hw₂, hw₃⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, w₁, hw₁, w₂, hw₂, hw₃⟩⟩
/-- Iterated breadth-first reachability list from `0 : Fin (n + 1)` under `adj`. -/
def bfsList {n : ℕ} (adj : Fin (n + 1) → Fin (n + 1) → Bool) : ℕ → List (Fin (n + 1))
  | 0 => [0]
  | k + 1 =>
    let prev := bfsList adj k
    (List.finRange (n + 1)).filter fun v ↦ decide (v ∈ prev) || prev.any fun u ↦ adj u v
private lemma zero_mem_bfsList {n : ℕ} (adj : Fin (n + 1) → Fin (n + 1) → Bool) :
    ∀ k : ℕ, (0 : Fin (n + 1)) ∈ bfsList adj k
  | 0 => List.mem_singleton_self 0
  | k + 1 => List.mem_filter.mpr ⟨List.mem_finRange 0, by simp [zero_mem_bfsList adj k]⟩
private lemma reachable_of_mem_bfsList {n : ℕ} {H : SimpleGraph (Fin (n + 1))}
    {adj : Fin (n + 1) → Fin (n + 1) → Bool} (hadj : ∀ u v, adj u v = true → H.Adj u v) :
    ∀ k : ℕ, ∀ v ∈ bfsList adj k, H.Reachable 0 v
  | 0, _, hv => by rw [List.mem_singleton.mp hv]
  | k + 1, v, hv => by
    rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hv).2 with hprev | hstep
    · exact reachable_of_mem_bfsList hadj k v (of_decide_eq_true hprev)
    · obtain ⟨u, hu, huv⟩ := List.any_eq_true.mp hstep
      exact (reachable_of_mem_bfsList hadj k u hu).trans (hadj u v huv).reachable
private lemma connected_of_bfsAll {n : ℕ} {H : SimpleGraph (Fin (n + 1))}
    {adj : Fin (n + 1) → Fin (n + 1) → Bool} (hadj : ∀ u v, adj u v = true → H.Adj u v)
    (h : (List.finRange (n + 1)).all (fun v ↦ decide (v ∈ bfsList adj n)) = true) :
    H.Connected := by
  have hall : ∀ v : Fin (n + 1), H.Reachable 0 v := fun v ↦
    reachable_of_mem_bfsList hadj n v
      (of_decide_eq_true (List.all_eq_true.mp h v (List.mem_finRange v)))
  exact ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩
private lemma connected_of_bfsGraph {n : ℕ} {H : SimpleGraph (Fin (n + 1))} [DecidableRel H.Adj]
    (h : (List.finRange (n + 1)).all
      (fun v ↦ decide (v ∈ bfsList (fun a b ↦ decide (H.Adj a b)) n)) = true) :
    H.Connected := connected_of_bfsAll (fun _ _ hab ↦ of_decide_eq_true hab) h
/-- Computable BFS certificate that `(G.distGraph 3).Connected` on `Fin (n + 1)`. -/
theorem connected_distGraph_three_of_bfsBool {n : ℕ}
    {G : SimpleGraph (Fin (n + 1))} [DecidableRel G.Adj]
    (h : (List.finRange (n + 1)).all
      (fun v ↦ decide (v ∈ bfsList (distThreeAdjBool (fun a b ↦ decide (G.Adj a b))) n)) = true) :
    (G.distGraph 3).Connected :=
  connected_of_bfsAll (fun _ _ hab ↦ (distThreeAdjBool_iff G).mp hab) h

/-- Computable BFS and degree-sum certificate that `P : SimpleGraph (Fin (n + 1))` is unicyclic. -/
theorem isUnicyclic_of_bfs_and_degSum {n : ℕ} {P : SimpleGraph (Fin (n + 1))}
    [DecidableRel P.Adj]
    (hConn : (List.finRange (n + 1)).all
      (fun v ↦ decide (v ∈ bfsList (fun a b ↦ decide (P.Adj a b)) n)) = true)
    (hDeg : ∑ v : Fin (n + 1), P.degree v = 2 * (n + 1)) : P.IsUnicyclic := by
  refine ⟨connected_of_bfsGraph hConn, ?_⟩
  have := P.sum_degrees_eq_twice_card_edges; rw [Fintype.card_fin]; omega
/-- A proper nonempty `H`-closed vertex set certifies `¬H.Connected`. -/
theorem not_connected_of_closed_set {V : Type*} {H : SimpleGraph V}
    (s : Set V) {a b : V} (ha : a ∈ s) (hb : b ∉ s)
    (hclosed : ∀ u ∈ s, ∀ v : V, H.Adj u v → v ∈ s) : ¬H.Connected := by
  intro hConn; obtain ⟨p⟩ := hConn a b
  have hwalk : ∀ {x y : V}, H.Walk x y → x ∈ s → y ∈ s := fun w ↦ by
    induction w with
    | nil => exact id | @cons x z _ hadj _ ih => exact fun hx ↦ ih (hclosed x hx z hadj)
  exact hb (hwalk p ha)
/-- Computable BFS certificate that `¬(G.distGraph 3).Connected` on `Fin (n + 1)`. -/
theorem not_connected_distGraph_three_of_bfsBool {n : ℕ}
    {G : SimpleGraph (Fin (n + 1))} [DecidableRel G.Adj]
    (hne : (List.finRange (n + 1)).any
      (fun b ↦ !decide (b ∈ bfsList (distThreeAdjBool (fun x y ↦ decide (G.Adj x y))) n)) = true)
    (hcl : (bfsList (distThreeAdjBool (fun x y ↦ decide (G.Adj x y))) n).all (fun u ↦
      (List.finRange (n + 1)).all fun v ↦
        !distThreeAdjBool (fun x y ↦ decide (G.Adj x y)) u v ||
          decide (v ∈ bfsList (distThreeAdjBool (fun x y ↦ decide (G.Adj x y))) n)) = true) :
    ¬(G.distGraph 3).Connected := by
  let adj3 := distThreeAdjBool (fun x y ↦ decide (G.Adj x y)); let L := bfsList adj3 n
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hne
  refine not_connected_of_closed_set {x | x ∈ L} (zero_mem_bfsList adj3 n) (by simpa using hb)
    fun u hu v huv ↦ ?_
  have hadj3 := (distThreeAdjBool_iff G).mpr huv
  have hv := List.all_eq_true.mp (List.all_eq_true.mp hcl u hu) v (List.mem_finRange v)
  rw [hadj3] at hv; exact of_decide_eq_true (by simpa using hv)
private lemma walk_not_start_mem_tail_of_nodup {V : Type*} {F : SimpleGraph V}
    {a b : V} (w : F.Walk a b) (h : w.support.Nodup) : a ∉ w.support.tail := by
  cases w <;> simp_all
/-- In an acyclic graph, the distance between endpoints of a path equals its length. -/
theorem dist_eq_length_of_isAcyclic_of_isPath {V : Type*} {F : SimpleGraph V}
    (hF : F.IsAcyclic) {a b : V} {p : F.Walk a b} (hp : p.IsPath) : F.dist a b = p.length := by
  have hr : F.Reachable a b := ⟨p⟩; obtain ⟨q, hq, hqlen⟩ := hr.exists_path_of_dist
  exact (Subtype.mk.inj ((hF.subsingleton_path a b).elim ⟨p, hp⟩ ⟨q, hq⟩)) ▸ hqlen.symm
private lemma cycle_edist_eq_of_len_eq {m n : ℕ} (h : m = n) (i j : Fin m) :
    (cycleGraph m).edist i j = (cycleGraph n).edist (i.cast h) (j.cast h) := by subst h; rfl
private lemma copy_mem_cycleVerts_iff {W V : Type*} [Fintype W] [Fintype V]
    {P : SimpleGraph W} [DecidableRel P.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hP : P.IsUnicyclic) (hG : G.IsUnicyclic) (f : Copy P G) (u : W) :
    f u ∈ cycleVerts G ↔ u ∈ cycleVerts P := by
  obtain ⟨_, cP, hcP⟩ := not_isAcyclic_iff_exists_isCycle.mp hP.not_isAcyclic
  rw [mem_cycleVerts_iff_of_isCycle hG (hcP.map f.injective),
    mem_cycleVerts_iff_of_isCycle hP hcP, Walk.support_map]
  exact List.mem_map_of_injective f.injective
private lemma cycleVerts_subset_range_copy {W V : Type*} [Fintype W] [Fintype V]
    {P : SimpleGraph W} [DecidableRel P.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hP : P.IsUnicyclic) (hG : G.IsUnicyclic) (f : Copy P G) : cycleVerts G ⊆ Set.range f := by
  obtain ⟨_, cP, hcP⟩ := not_isAcyclic_iff_exists_isCycle.mp hP.not_isAcyclic
  intro x hx; rw [mem_cycleVerts_iff_of_isCycle hG (hcP.map f.injective), Walk.support_map,
    List.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx; exact ⟨u, rfl⟩
private def copyDeleteCycleEdges {W V : Type*} [Fintype W] [Fintype V]
    {P : SimpleGraph W} [DecidableRel P.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hP : P.IsUnicyclic) (hG : G.IsUnicyclic) (f : Copy P G) :
    Copy (P.deleteEdges (cycleEdges P)) (G.deleteEdges (cycleEdges G)) where
  toHom := ⟨f, fun {a b} hadj ↦ by
    rw [deleteEdges_adj] at hadj ⊢; refine ⟨f.toHom.map_adj hadj.1, fun heG ↦ hadj.2 ?_⟩
    obtain ⟨_, cP, hcP⟩ := not_isAcyclic_iff_exists_isCycle.mp hP.not_isAcyclic
    rw [mem_cycleEdges_iff_of_isCycle hG (hcP.map f.injective), Walk.edges_map] at heG
    change Sym2.map f.toHom s(a, b) ∈ List.map (Sym2.map f.toHom) cP.edges at heG
    rw [List.mem_map_of_injective (Sym2.map.injective f.injective)] at heG
    exact (mem_cycleEdges_iff_of_isCycle hP hcP).mpr heG⟩
  injective' := f.injective

/-- Every copy between finite unicyclic graphs commutes with `unicyclicProj`. -/
theorem unicyclicProj_copy_eq {W V : Type*} [Fintype W] [Fintype V]
    {P : SimpleGraph W} [DecidableRel P.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hP : P.IsUnicyclic) (hG : G.IsUnicyclic) (f : Copy P G) (u : W) :
    f (unicyclicProj hP u) = unicyclicProj hG (f u) :=
  (eq_unicyclicProj_iff hG).mpr ⟨(copy_mem_cycleVerts_iff hP hG f _).mpr
    (unicyclicProj_mem_cycleVerts hP u),
    (reachable_deleteEdges_unicyclicProj hP u).map (copyDeleteCycleEdges hP hG f).toHom⟩

/-- Every copy of a finite unicyclic graph inside a finite unicyclic graph is globally isometric. -/
theorem dist_eq_of_isUnicyclic_copy {W V : Type*} [Fintype W] [Fintype V]
    {P : SimpleGraph W} [DecidableRel P.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hP : P.IsUnicyclic) (hG : G.IsUnicyclic) (f : Copy P G) (u v : W) :
    P.dist u v = G.dist (f u) (f v) := by
  classical
  have hsame : ∀ a b : W, unicyclicProj hP a = unicyclicProj hP b →
      P.dist a b = G.dist (f a) (f b) := fun a b hab ↦ by
    have habG : unicyclicProj hG (f a) = unicyclicProj hG (f b) := by
      rw [← unicyclicProj_copy_eq hP hG f a, ← unicyclicProj_copy_eq hP hG f b, hab]
    rw [unicyclic_dist_eq_of_proj_eq hP hab, unicyclic_dist_eq_of_proj_eq hG habG]
    obtain ⟨p, hp, hplen⟩ :=
      ((reachable_deleteEdges_cycleEdges_iff hP).mpr hab).exists_path_of_dist
    let fDel := copyDeleteCycleEdges hP hG f; rw [← hplen]
    change p.length = (G.deleteEdges (cycleEdges G)).dist (fDel.toHom a) (fDel.toHom b)
    rw [dist_eq_length_of_isAcyclic_of_isPath (deleteEdges_cycleEdges_isAcyclic G)
      (hp.map fDel.injective), p.length_map fDel.toHom]
  by_cases huv : unicyclicProj hP u = unicyclicProj hP v
  · exact hsame u v huv
  · have huvG : unicyclicProj hG (f u) ≠ unicyclicProj hG (f v) := by
      rw [← unicyclicProj_copy_eq hP hG f u, ← unicyclicProj_copy_eq hP hG f v]
      exact f.injective.ne huv
    rw [unicyclic_dist_eq_of_proj_ne hP huv, unicyclic_dist_eq_of_proj_ne hG huvG,
      ← unicyclicProj_copy_eq hP hG f u, ← unicyclicProj_copy_eq hP hG f v,
      hsame u (unicyclicProj hP u) (unicyclicProj_idem hP u).symm,
      hsame v (unicyclicProj hP v) (unicyclicProj_idem hP v).symm]
    suffices hcyc : ∀ x y : W, x ∈ cycleVerts P → y ∈ cycleVerts P →
        P.dist x y = G.dist (f x) (f y) by
      rw [hcyc _ _ (unicyclicProj_mem_cycleVerts hP u) (unicyclicProj_mem_cycleVerts hP v)]
    intro x y hx hy
    obtain ⟨_, cP, hcP⟩ := not_isAcyclic_iff_exists_isCycle.mp hP.not_isAcyclic
    let cG := cP.map f.toHom; have hcG : cG.IsCycle := hcP.map f.injective
    have hlen : cP.length = cG.length := (cP.length_map f.toHom).symm
    let eP := isoCycleGraphOfIsCycle cP hcP; let eG := isoCycleGraphOfIsCycle cG hcG
    have hx' := cP.mem_verts_toSubgraph.mpr ((mem_cycleVerts_iff_of_isCycle hP hcP).mp hx)
    have hy' := cP.mem_verts_toSubgraph.mpr ((mem_cycleVerts_iff_of_isCycle hP hcP).mp hy)
    let i := eP.symm ⟨x, hx'⟩; let j := eP.symm ⟨y, hy'⟩
    have hxi : (eP i).1 = x := congrArg Subtype.val (eP.apply_symm_apply ⟨x, hx'⟩)
    have hyj : (eP j).1 = y := congrArg Subtype.val (eP.apply_symm_apply ⟨y, hy'⟩)
    have hfxi : (eG (i.cast hlen)).1 = f x := (cP.getVert_map f.toHom i.1).trans (congrArg f hxi)
    have hfyj : (eG (j.cast hlen)).1 = f y := (cP.getVert_map f.toHom j.1).trans (congrArg f hyj)
    have hed : P.edist x y = G.edist (f x) (f y) := by
      rw [← edist_coe_toSubgraph_of_isCycle hP hcP ⟨x, hx'⟩ ⟨y, hy'⟩,
        ← edist_coe_toSubgraph_of_isCycle hG hcG ⟨f x, hfxi ▸ (eG _).2⟩ ⟨f y, hfyj ▸ (eG _).2⟩]
      have h1 : (⟨x, hx'⟩ : cP.toSubgraph.verts) = eP i := Subtype.ext hxi.symm
      have h2 : (⟨y, hy'⟩ : cP.toSubgraph.verts) = eP j := Subtype.ext hyj.symm
      have h3 : (⟨f x, hfxi ▸ (eG _).2⟩ : cG.toSubgraph.verts) = eG (i.cast hlen) :=
        Subtype.ext hfxi.symm
      have h4 : (⟨f y, hfyj ▸ (eG _).2⟩ : cG.toSubgraph.verts) = eG (j.cast hlen) :=
        Subtype.ext hfyj.symm
      rw [h1, h2, h3, h4, eP.edist_eq, eG.edist_eq, cycle_edist_eq_of_len_eq hlen i j]
    exact Nat.cast_inj (R := ℕ∞).mp <| by
      rw [(hP.1 x y).coe_dist_eq_edist, (hG.1 (f x) (f y)).coe_dist_eq_edist, hed]

/-- Every copy of a finite unicyclic graph inside a finite unicyclic graph is `$t$-induced` for
every $t \in \mathbb{N}$. -/
theorem isTInducedCopy_of_isUnicyclic {W V : Type*} [Fintype W] [Fintype V]
    {P : SimpleGraph W} [DecidableRel P.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hP : P.IsUnicyclic) (hG : G.IsUnicyclic) (f : Copy P G) (t : ℕ) :
    IsTInducedCopy t P G f := fun u v _ ↦ by
  rw [← (hP.1 u v).coe_dist_eq_edist, ← (hG.1 (f u) (f v)).coe_dist_eq_edist,
    dist_eq_of_isUnicyclic_copy hP hG f u v]

private lemma exists_first_hit_range {W V : Type*} {F : SimpleGraph V} (f : W → V) :
    ∀ {a b : V} (p : F.Walk a b), p.IsPath → a ∉ Set.range f → b ∈ Set.range f →
      ∃ (u₀ : W) (p₁ : F.Walk a (f u₀)),
        p₁.IsPath ∧ 1 ≤ p₁.length ∧ (∀ z ∈ p₁.support, z ∈ p.support) ∧
          (∀ z ∈ p₁.support, z ∈ Set.range f → z = f u₀)
  | _, _, .nil, _, ha, hb => False.elim (ha hb)
  | a, _, .cons (v := a') hadj r, hp, ha, hb => by
    classical
    obtain ⟨hr, ha_not⟩ := (Walk.cons_isPath_iff hadj r).mp hp
    by_cases ha' : a' ∈ Set.range f
    · obtain ⟨u₀, hu₀⟩ := ha'
      refine ⟨u₀, hadj.toWalk.copy rfl hu₀.symm, (Walk.isPath_copy _ _ _).mpr hadj.isPath_toWalk,
        by simp, fun z hz ↦ ?_, fun z hz hzr ↦ ?_⟩ <;> rw [Walk.support_copy] at hz
      · rcases (by simpa using hz : z = a ∨ z = a') with rfl | rfl
        · exact Walk.start_mem_support _
        · exact List.mem_cons_of_mem a r.start_mem_support
      · rcases (by simpa using hz : z = a ∨ z = a') with rfl | rfl
        · exact False.elim (ha hzr)
        · exact hu₀.symm
    · obtain ⟨u₀, p₁, hp₁, _, hsub, hdisj⟩ := exists_first_hit_range f r hr ha' hb
      refine ⟨u₀, .cons hadj p₁, (Walk.cons_isPath_iff hadj p₁).mpr
        ⟨hp₁, fun hm ↦ ha_not (hsub a hm)⟩, by simp, fun z hz ↦ ?_, fun z hz hzr ↦ ?_⟩ <;>
        rcases List.mem_cons.mp hz with rfl | hzm
      · exact Walk.start_mem_support _
      · exact List.mem_cons_of_mem a (hsub z hzm)
      · exact False.elim (ha hzr)
      · exact hdisj z hzm hzr

/-- Connectivity transfer for unicyclic copies of radius at least $2$: if `P` and `G` are finite
unicyclic graphs, `f : Copy P G`, `(P.distGraph 3).Connected`, and every vertex of `P` has a vertex
at distance at least $2$ in `P`, then `(G.distGraph 3).Connected`. -/
theorem distGraph_three_connected_of_unicyclic_copy {W V : Type*} [Fintype W] [Fintype V]
    {P : SimpleGraph W} [DecidableRel P.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hP : P.IsUnicyclic) (hG : G.IsUnicyclic) (f : Copy P G)
    (hD3P : (P.distGraph 3).Connected) (hRad : ∀ u : W, ∃ v : W, 2 ≤ P.dist u v) :
    (G.distGraph 3).Connected := by
  classical
  refine distGraph_three_connected_of_isTInducedCopy hG.1 f
    (isTInducedCopy_of_isUnicyclic hP hG f 3) hD3P fun x hx ↦ ?_
  let F := G.deleteEdges (cycleEdges G)
  have hF : F.IsAcyclic := deleteEdges_cycleEdges_isAcyclic G
  obtain ⟨p, hp, _⟩ := (reachable_deleteEdges_unicyclicProj hG x).exists_path_of_dist
  obtain ⟨u₀, p₁, hp₁, hp₁_len, _, hp₁_disj⟩ := exists_first_hit_range f p hp hx
    (cycleVerts_subset_range_copy hP hG f (unicyclicProj_mem_cycleVerts hG x))
  have hx_proj : unicyclicProj hG x = unicyclicProj hG (f u₀) :=
    (reachable_deleteEdges_cycleEdges_iff hG).mp ⟨p₁⟩
  have hsame_fiber : ∀ w : W, unicyclicProj hP w = unicyclicProj hP u₀ →
      G.dist x (f w) = p₁.length + P.dist u₀ w := fun w hw ↦ by
    have hproj_xw : unicyclicProj hG x = unicyclicProj hG (f w) := by
      rw [hx_proj, ← unicyclicProj_copy_eq hP hG f u₀, ← unicyclicProj_copy_eq hP hG f w, hw]
    obtain ⟨q, hq, hqlen⟩ :=
      ((reachable_deleteEdges_cycleEdges_iff hP).mpr hw.symm).exists_path_of_dist
    let fDel := copyDeleteCycleEdges hP hG f
    let qG : F.Walk (f u₀) (f w) := q.map fDel.toHom
    have hqG : qG.IsPath := hq.map fDel.injective
    have happ_path : (p₁.append qG).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hp₁.support_nodup, hqG.support_nodup.tail, fun z hz1 z' hz2 hzz ↦ ?_⟩
      subst hzz; have hmem : z ∈ (q.map fDel.toHom).support := List.mem_of_mem_tail hz2
      rw [Walk.support_map, List.mem_map] at hmem; obtain ⟨y, _, hyz⟩ := hmem
      have hzu₀ := hp₁_disj z hz1 ⟨y, hyz⟩; subst hzu₀
      exact walk_not_start_mem_tail_of_nodup qG hqG.support_nodup hz2
    have hqGlen : qG.length = q.length := q.length_map fDel.toHom
    rw [unicyclic_dist_eq_of_proj_eq hG hproj_xw,
      dist_eq_length_of_isAcyclic_of_isPath hF happ_path, Walk.length_append,
      hqGlen, hqlen, unicyclic_dist_eq_of_proj_eq hP hw.symm]
  obtain ⟨v₀, hv₀⟩ := hRad u₀; refine ⟨v₀, ?_⟩
  by_cases hvw : unicyclicProj hP v₀ = unicyclicProj hP u₀
  · rw [hsame_fiber v₀ hvw]; omega
  · have hvwG : unicyclicProj hG x ≠ unicyclicProj hG (f v₀) := by
      rw [hx_proj, ← unicyclicProj_copy_eq hP hG f u₀, ← unicyclicProj_copy_eq hP hG f v₀]
      exact f.injective.ne (Ne.symm hvw)
    rw [unicyclic_dist_eq_of_proj_ne hG hvwG, hx_proj, ← unicyclicProj_copy_eq hP hG f u₀,
      hsame_fiber (unicyclicProj hP u₀) (unicyclicProj_idem hP u₀)]
    have hdecP := unicyclic_dist_eq_of_proj_ne hP (Ne.symm hvw)
    rw [dist_eq_of_isUnicyclic_copy hP hG f (unicyclicProj hP u₀) (unicyclicProj hP v₀),
      dist_eq_of_isUnicyclic_copy hP hG f v₀ (unicyclicProj hP v₀),
      unicyclicProj_copy_eq hP hG f v₀] at hdecP
    omega

private lemma distGraph_three_connected_of_fin_pattern {n : ℕ} {V : Type*} [Fintype V]
    {P : SimpleGraph (Fin (n + 1))} [DecidableRel P.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hConnP : (List.finRange (n + 1)).all
      (fun v ↦ decide (v ∈ bfsList (fun a b ↦ decide (P.Adj a b)) n)) = true)
    (hDegP : ∑ v : Fin (n + 1), P.degree v = 2 * (n + 1))
    (hRadP : (List.finRange (n + 1)).all
      (fun u ↦ (List.finRange (n + 1)).any fun v ↦ (u != v) && !decide (P.Adj u v)) = true)
    (hD3P : (List.finRange (n + 1)).all
      (fun v ↦ decide (v ∈ bfsList (distThreeAdjBool (fun a b ↦ decide (P.Adj a b))) n)) = true)
    (hG : G.IsUnicyclic) (f : Copy P G) : (G.distGraph 3).Connected := by
  have hPUni : P.IsUnicyclic := isUnicyclic_of_bfs_and_degSum hConnP hDegP
  have hPD3 : (P.distGraph 3).Connected :=
    connected_of_bfsAll (fun _ _ hab ↦ (distThreeAdjBool_iff P).mp hab) hD3P
  refine distGraph_three_connected_of_unicyclic_copy hPUni hG f hPD3 fun u ↦ ?_
  obtain ⟨v, _, hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp hRadP u (List.mem_finRange u))
  obtain ⟨hneB, hnadjB⟩ := Bool.and_eq_true_iff.mp hv
  refine ⟨v, ?_⟩; by_contra hlt
  have hle1 : P.edist u v ≤ 1 := (hPUni.1 u v).coe_dist_eq_edist ▸ Nat.cast_le.mpr (by omega)
  exact (edist_le_one_iff_adj_or_eq.mp hle1).elim (by simpa using hnadjB) (by simpa using hneB)

end UnicyclicCopyTransfer

/-! ### 2. Seven $C_5$ Pattern Graphs and Connectivity Transfer -/

section PatternGraphs

/-- Finite simple graph on `Fin n` generated symmetrically by an irreflexive edge list `es`. -/
def c5GraphOfEdges {n : ℕ} (es : List (Fin n × Fin n))
    (hirr : es.all (fun p ↦ p.1 != p.2) = true) : SimpleGraph (Fin n) where
  Adj u v := (u, v) ∈ es ∨ (v, u) ∈ es
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u hu ↦ by
    rcases hu with h | h <;> (have := List.all_eq_true.mp hirr (u, u) h; simp at this)⟩

@[simp, grind =]
theorem c5GraphOfEdges_adj {n : ℕ} (es : List (Fin n × Fin n))
    (hirr : es.all (fun p ↦ p.1 != p.2) = true) {u v : Fin n} :
    (c5GraphOfEdges es hirr).Adj u v ↔ (u, v) ∈ es ∨ (v, u) ∈ es := Iff.rfl

instance instDecidableRelC5GraphOfEdges {n : ℕ} (es : List (Fin n × Fin n))
    (hirr : es.all (fun p ↦ p.1 != p.2) = true) :
    DecidableRel (c5GraphOfEdges es hirr).Adj :=
  fun _ _ ↦ by unfold c5GraphOfEdges; dsimp only; infer_instance

/-- First $C_5$ unicyclic pattern: $C_5$ (`0..4`) with paths `0 - 5 - 6` and `2 - 7 - 8`. -/
def c5Pat1 : SimpleGraph (Fin 9) :=
  c5GraphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (2, 7), (7, 8)]
    (by decide)

/-- Second $C_5$ unicyclic pattern: $C_5$ (`0..4`) with leaves at `0, 1, 2, 4`. -/
def c5Pat2 : SimpleGraph (Fin 9) :=
  c5GraphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (4, 8)]
    (by decide)

/-- Third $C_5$ unicyclic pattern: $C_5$ (`0..4`) with paths `0 - 5 - 6` and `1 - 7 - 8`. -/
def c5Pat3 : SimpleGraph (Fin 9) :=
  c5GraphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (1, 7), (7, 8)]
    (by decide)

/-- Fourth $C_5$ pattern: $C_5$ (`0..4`) with path `0 - 5 - 6` and leaves `1 - 7`, `2 - 8`. -/
def c5Pat4 : SimpleGraph (Fin 9) :=
  c5GraphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (1, 7), (2, 8)]
    (by decide)

/-- Fifth $C_5$ unicyclic pattern: $C_5$ (`0..4`) with path `0 - 5 - 6`, leaves `1 - 7`, `3 - 8`. -/
def c5Pat5 : SimpleGraph (Fin 9) :=
  c5GraphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (5, 6), (1, 7), (3, 8)]
    (by decide)

/-- Sixth $C_5$ unicyclic pattern: $C_5$ (`0..4`) with leaves `0 - 5`, `2 - 6`, path `2 - 7 - 8`. -/
def c5Pat6 : SimpleGraph (Fin 9) :=
  c5GraphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (2, 6), (2, 7), (7, 8)]
    (by decide)

/-- Seventh $C_5$ unicyclic pattern: $C_5$ (`0..4`) with leaves `0 - 5`, `4 - 6`, `2 - 9` and
path `2 - 7 - 8`. -/
def c5Pat7 : SimpleGraph (Fin 10) :=
  c5GraphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (4, 6), (2, 7), (7, 8), (2, 9)]
    (by decide)

instance instDecidableRelC5Pat1Adj : DecidableRel c5Pat1.Adj := instDecidableRelC5GraphOfEdges _ _
instance instDecidableRelC5Pat2Adj : DecidableRel c5Pat2.Adj := instDecidableRelC5GraphOfEdges _ _
instance instDecidableRelC5Pat3Adj : DecidableRel c5Pat3.Adj := instDecidableRelC5GraphOfEdges _ _
instance instDecidableRelC5Pat4Adj : DecidableRel c5Pat4.Adj := instDecidableRelC5GraphOfEdges _ _
instance instDecidableRelC5Pat5Adj : DecidableRel c5Pat5.Adj := instDecidableRelC5GraphOfEdges _ _
instance instDecidableRelC5Pat6Adj : DecidableRel c5Pat6.Adj := instDecidableRelC5GraphOfEdges _ _
instance instDecidableRelC5Pat7Adj : DecidableRel c5Pat7.Adj := instDecidableRelC5GraphOfEdges _ _

/-- Disjunction asserting that `G` contains a subgraph isomorphic to one of `c5Pat1`–`c5Pat7`. -/
def HasC5PatternSubgraph {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (Copy c5Pat1 G) ∨ Nonempty (Copy c5Pat2 G) ∨ Nonempty (Copy c5Pat3 G) ∨
    Nonempty (Copy c5Pat4 G) ∨ Nonempty (Copy c5Pat5 G) ∨ Nonempty (Copy c5Pat6 G) ∨
    Nonempty (Copy c5Pat7 G)

@[simp, grind =]
theorem hasC5PatternSubgraph_def {V : Type*} (G : SimpleGraph V) :
    HasC5PatternSubgraph G ↔
      Nonempty (Copy c5Pat1 G) ∨ Nonempty (Copy c5Pat2 G) ∨ Nonempty (Copy c5Pat3 G) ∨
        Nonempty (Copy c5Pat4 G) ∨ Nonempty (Copy c5Pat5 G) ∨ Nonempty (Copy c5Pat6 G) ∨
        Nonempty (Copy c5Pat7 G) := Iff.rfl

/-- If a finite unicyclic graph `G` contains a subgraph isomorphic to one of `c5Pat1`–`c5Pat7`,
then `(G.distGraph 3).Connected`. -/
theorem distGraph_three_connected_of_hasC5PatternSubgraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hSub : HasC5PatternSubgraph G) : (G.distGraph 3).Connected := by
  rcases hSub with h | h | h | h | h | h | h <;> obtain ⟨f⟩ := h
  all_goals
    exact distGraph_three_connected_of_fin_pattern (by decide) (by decide) (by decide)
      (by decide) hG f

end PatternGraphs



section C5ComponentGeometry

/-- Vertex `f 0` belongs to the complement `({f 1, f 2, f 3, f 4} : Set V)ᶜ`. -/
theorem mem_compl_c5Four {V : Type*} {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) :
    f 0 ∈ ({f 1, f 2, f 3, f 4} : Set V)ᶜ := by simp

/-- Predicate asserting that `u` lies in the connected component of `G - {f 1, f 2, f 3, f 4}`
containing `f 0`. -/
def InC5RootComp {V : Type*} (G : SimpleGraph V) (f : cycleGraph 5 ↪g G) (u : V) : Prop :=
  ∃ hu : u ∈ ({f 1, f 2, f 3, f 4} : Set V)ᶜ,
    (G.induce ({f 1, f 2, f 3, f 4} : Set V)ᶜ).Reachable ⟨f 0, mem_compl_c5Four f⟩ ⟨u, hu⟩

@[simp, grind =]
theorem inC5RootComp_def {V : Type*} (G : SimpleGraph V) (f : cycleGraph 5 ↪g G) (u : V) :
    InC5RootComp G f u ↔ ∃ hu : u ∈ ({f 1, f 2, f 3, f 4} : Set V)ᶜ,
      (G.induce ({f 1, f 2, f 3, f 4} : Set V)ᶜ).Reachable ⟨f 0, mem_compl_c5Four f⟩ ⟨u, hu⟩ :=
  Iff.rfl

/-- Predicate asserting that in `G - {f 1, f 2, f 3, f 4}`, every vertex outside the connected
component of `f 0` has no incident edges (`G - {x₂, x₃, x₄, x₅} = T ∪ s K₁`). -/
def IsC5TreeUnionIsolated {V : Type*} (G : SimpleGraph V) (f : cycleGraph 5 ↪g G) : Prop :=
  ∀ u v : ↥({f 1, f 2, f 3, f 4} : Set V)ᶜ,
    ¬(G.induce ({f 1, f 2, f 3, f 4} : Set V)ᶜ).Reachable ⟨f 0, mem_compl_c5Four f⟩ u →
    ¬(G.induce ({f 1, f 2, f 3, f 4} : Set V)ᶜ).Adj u v

@[simp, grind =]
theorem isC5TreeUnionIsolated_def {V : Type*} (G : SimpleGraph V) (f : cycleGraph 5 ↪g G) :
    IsC5TreeUnionIsolated G f ↔
      ∀ u v : ↥({f 1, f 2, f 3, f 4} : Set V)ᶜ,
        ¬(G.induce ({f 1, f 2, f 3, f 4} : Set V)ᶜ).Reachable ⟨f 0, mem_compl_c5Four f⟩ u →
        ¬(G.induce ({f 1, f 2, f 3, f 4} : Set V)ᶜ).Adj u v := Iff.rfl

private def c5Walk : (cycleGraph 5).Walk 0 0 :=
  .cons (by decide : (cycleGraph 5).Adj 0 1) (.cons (by decide : (cycleGraph 5).Adj 1 2)
    (.cons (by decide : (cycleGraph 5).Adj 2 3) (.cons (by decide : (cycleGraph 5).Adj 3 4)
      (.cons (by decide : (cycleGraph 5).Adj 4 0) .nil))))
private lemma c5Walk_isCycle : c5Walk.IsCycle := by rw [Walk.isCycle_def, Walk.isTrail_def]; decide
private lemma mem_support_c5Walk (i : Fin 5) : i ∈ c5Walk.support := by fin_cases i <;> decide
private lemma cycleGraph_five_adj_iff_mem_edges {i j : Fin 5} :
    (cycleGraph 5).Adj i j ↔ s(i, j) ∈ c5Walk.edges := by fin_cases i <;> fin_cases j <;> decide

/-- In a $C_5$-unicyclic graph, `cycleVerts G` coincides with `Set.range f`. -/
theorem mem_cycleVerts_iff_range_c5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) {x : V} :
    x ∈ cycleVerts G ↔ x ∈ Set.range f := by
  have hcG : (c5Walk.map f.toHom).IsCycle := c5Walk_isCycle.map f.injective
  rw [mem_cycleVerts_iff_of_isCycle hG hcG, Walk.support_map, List.mem_map]
  exact ⟨fun ⟨i, _, hfi⟩ ↦ ⟨i, hfi⟩, fun ⟨i, hfi⟩ ↦ ⟨i, mem_support_c5Walk i, hfi⟩⟩

/-- In a $C_5$-unicyclic graph, `cycleEdges G` consists of the images of edges of `cycleGraph 5`. -/
theorem mem_cycleEdges_iff_c5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) {e : Sym2 V} :
    e ∈ cycleEdges G ↔ ∃ i j : Fin 5, (cycleGraph 5).Adj i j ∧ e = s(f i, f j) := by
  have hcG : (c5Walk.map f.toHom).IsCycle := c5Walk_isCycle.map f.injective
  rw [mem_cycleEdges_iff_of_isCycle hG hcG, Walk.edges_map, List.mem_map]
  refine ⟨fun ⟨e₀, he₀, heeq⟩ ↦ ?_, fun ⟨i, j, hadj, heeq⟩ ↦
    ⟨s(i, j), cycleGraph_five_adj_iff_mem_edges.mp hadj, heeq.symm⟩⟩
  induction e₀ using Sym2.ind with
  | _ i j => exact ⟨i, j, cycleGraph_five_adj_iff_mem_edges.mpr he₀, heeq.symm⟩

private lemma not_mem_cycleEdges_of_mem_compl_c5Four {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G)
    {a b : V} (ha : a ∈ ({f 1, f 2, f 3, f 4} : Set V)ᶜ)
    (hb : b ∈ ({f 1, f 2, f 3, f 4} : Set V)ᶜ) : s(a, b) ∉ cycleEdges G := by
  rw [mem_cycleEdges_iff_c5 hG f]; rintro ⟨i, j, hadj, heq⟩
  have hij : i ≠ 0 ∨ j ≠ 0 := by revert hadj; fin_cases i <;> fin_cases j <;> decide
  have not_mem : ∀ k : Fin 5, k ≠ 0 → f k ∉ ({f 1, f 2, f 3, f 4} : Set V)ᶜ := by
    intro k hk; fin_cases k; · exact False.elim (hk rfl)
    all_goals simp
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hij with hi | hj
  · exact not_mem i hi ha
  · exact not_mem j hj hb
  · exact not_mem i hi hb
  · exact not_mem j hj ha

/-- In a finite unicyclic graph `G` with $5$-cycle `f : cycleGraph 5 ↪g G`, a vertex `u` lies in
the component of `f 0` in `G - {f 1, f 2, f 3, f 4}` iff `unicyclicProj hG u = f 0`. -/
theorem inC5RootComp_iff_unicyclicProj_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) (u : V) :
    InC5RootComp G f u ↔ unicyclicProj hG u = f 0 := by
  let S : Set V := ({f 1, f 2, f 3, f 4} : Set V)ᶜ
  have hf0_cyc : f 0 ∈ cycleVerts G := (mem_cycleVerts_iff_range_c5 hG f).mpr ⟨0, rfl⟩
  refine ⟨fun ⟨_, hr⟩ ↦ ?_, fun hproj ↦ ?_⟩
  · obtain ⟨p⟩ := hr
    have hwalk : ∀ {x y : ↥S}, (G.induce S).Walk x y →
        (G.deleteEdges (cycleEdges G)).Reachable x.1 y.1 := by
      intro x y w; induction w with
      | nil => exact Reachable.refl _
      | @cons x z _ hadj _ ih =>
        have hadjF : (G.deleteEdges (cycleEdges G)).Adj x.1 z.1 := deleteEdges_adj.mpr
          ⟨hadj, not_mem_cycleEdges_of_mem_compl_c5Four hG f x.2 z.2⟩
        exact hadjF.reachable.trans ih
    have heq := (reachable_deleteEdges_cycleEdges_iff hG).mp (hwalk p)
    rwa [unicyclicProj_eq_self_of_mem hG hf0_cyc, eq_comm] at heq
  · have hmem : ∀ w : V, unicyclicProj hG w = f 0 → w ∈ S := by
      intro w hw hm
      have hcyc : ∀ k : Fin 5, k ≠ 0 → unicyclicProj hG (f k) ≠ f 0 := fun k hk ↦ by
        rw [unicyclicProj_eq_self_of_mem hG ((mem_cycleVerts_iff_range_c5 hG f).mpr ⟨k, rfl⟩)]
        exact f.injective.ne hk
      rcases hm with rfl | rfl | rfl | rfl
      · exact hcyc 1 (by decide) hw
      · exact hcyc 2 (by decide) hw
      · exact hcyc 3 (by decide) hw
      · exact hcyc 4 (by decide) hw
    refine ⟨hmem u hproj, ?_⟩
    obtain ⟨p⟩ := (reachable_deleteEdges_cycleEdges_iff hG).mpr
      ((unicyclicProj_eq_self_of_mem hG hf0_cyc).trans hproj.symm)
    have hlift : ∀ {a b : V} (w : (G.deleteEdges (cycleEdges G)).Walk a b)
        (ha : unicyclicProj hG a = f 0),
        (G.induce S).Reachable ⟨a, hmem a ha⟩
          ⟨b, hmem b (((reachable_deleteEdges_cycleEdges_iff hG).mp ⟨w⟩).symm.trans ha)⟩ := by
      intro a b w; induction w with
      | nil => exact fun _ ↦ Reachable.refl _
      | @cons a z _ hadj _ ih =>
        intro ha
        have hz := ((reachable_deleteEdges_cycleEdges_iff hG).mp hadj.reachable).symm.trans ha
        have hadjS : (G.induce S).Adj ⟨a, hmem a ha⟩ ⟨z, hmem z hz⟩ := (deleteEdges_adj.mp hadj).1
        exact hadjS.reachable.trans (ih hz)
    exact hlift p (unicyclicProj_eq_self_of_mem hG hf0_cyc)

/-- Closed-form distance between two vertices of an embedded $5$-cycle `f : cycleGraph 5 ↪g G`. -/
theorem c5_dist_eq {V : Type*} {G : SimpleGraph V} (f : cycleGraph 5 ↪g G) (i j : Fin 5) :
    G.dist (f i) (f j) = if i = j then 0 else if (cycleGraph 5).Adj i j then 1 else 2 := by
  split_ifs with hij hadj
  · subst hij; simp
  · exact dist_eq_one_iff_adj.mpr (f.map_rel_iff.mpr hadj)
  · obtain ⟨k, hik, hkj⟩ : ∃ k : Fin 5, (cycleGraph 5).Adj i k ∧ (cycleGraph 5).Adj k j := by
      revert hij hadj; fin_cases i <;> fin_cases j <;> decide
    let w2 := Walk.cons (f.map_rel_iff.mpr hik) (Walk.cons (f.map_rel_iff.mpr hkj) Walk.nil)
    have hle : G.dist (f i) (f j) ≤ 2 := G.dist_le w2
    have hgt1 : ¬G.dist (f i) (f j) ≤ 1 := fun hle1 ↦ by
      have hr : G.Reachable (f i) (f j) := ⟨w2⟩
      have hed1 : G.edist (f i) (f j) ≤ 1 := hr.coe_dist_eq_edist ▸ Nat.cast_le.mpr hle1
      exact (edist_le_one_iff_adj_or_eq.mp hed1).elim (fun h ↦ hadj (f.map_rel_iff.mp h))
        (f.injective.ne hij)
    omega

/-- Every cycle vertex `f i` of degree $\ge 3$ has an off-cycle neighbor projecting to `f i`. -/
theorem exists_off_cycle_adj_of_three_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) {i : Fin 5}
    (hdeg : 3 ≤ G.degree (f i)) :
    ∃ y : V, y ∉ Set.range f ∧ G.Adj (f i) y ∧ unicyclicProj hG y = f i ∧
      G.dist y (f i) = 1 := by
  classical
  rw [← card_neighborFinset_eq_degree] at hdeg
  have hcard2 : ({f (i - 1), f (i + 1)} : Finset V).card = 2 :=
    Finset.card_pair (f.injective.ne (by fin_cases i <;> decide))
  obtain ⟨y, hy_nb, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by omega : ({f (i - 1), f (i + 1)} : Finset V).card < (G.neighborFinset (f i)).card)
  have hadj : G.Adj (f i) y := (mem_neighborFinset G (f i) y).mp hy_nb
  have hnot_range : y ∉ Set.range f := by
    rintro ⟨j, rfl⟩; have hij := f.map_rel_iff.mp hadj
    have hj : j = i - 1 ∨ j = i + 1 := by revert hij; fin_cases i <;> fin_cases j <;> decide
    rcases hj with rfl | rfl <;> simp at hy_not
  have hnot_edge : s(f i, y) ∉ cycleEdges G := fun he ↦ by
    obtain ⟨a, b, _, heq⟩ := (mem_cycleEdges_iff_c5 hG f).mp he
    rcases Sym2.eq_iff.mp heq with ⟨_, hyb⟩ | ⟨_, hya⟩
    · exact hnot_range ⟨b, hyb.symm⟩
    · exact hnot_range ⟨a, hya.symm⟩
  have hproj : unicyclicProj hG y = f i := ((eq_unicyclicProj_iff hG).mpr
    ⟨(mem_cycleVerts_iff_range_c5 hG f).mpr ⟨i, rfl⟩,
      (deleteEdges_adj.mpr ⟨hadj.symm, Sym2.eq_swap ▸ hnot_edge⟩).reachable⟩).symm
  exact ⟨y, hnot_range, hadj, hproj, dist_eq_one_iff_adj.mpr hadj.symm⟩

/-- Any edge incident to a non-cycle vertex survives in `G.deleteEdges (cycleEdges G)`. -/
theorem adj_deleteCycleEdges_of_not_mem_cycleVerts {V : Type*} {G : SimpleGraph V}
    {a b : V} (ha : a ∉ cycleVerts G) (hadj : G.Adj a b) :
    (G.deleteEdges (cycleEdges G)).Adj a b :=
  deleteEdges_adj.mpr ⟨hadj, fun ⟨v₀, c₀, hc₀, hec⟩ ↦
    ha ⟨v₀, c₀, hc₀, c₀.fst_mem_support_of_mem_edges hec⟩⟩

private lemma extract_c5_inner_branches {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) {u : V}
    (hu_comp : InC5RootComp G f u) (hu_inner : IsInnerNode G u)
    {d : ℕ} (hd1 : 1 ≤ d) (hdist : G.dist u (f 0) = d) :
    ∃ (b2 b1 b3 : V) (q : (G.deleteEdges (cycleEdges G)).Walk (f 0) u)
      (q₂ : (G.deleteEdges (cycleEdges G)).Walk (f 0) b1),
      q.IsPath ∧ q.length = d ∧ q₂.IsPath ∧ q₂.length = d + 2 ∧ q₂.getVert d = u ∧
        (∀ m ≤ d + 2, q₂.getVert m = if m ≤ d then q.getVert m
          else if m = d + 1 then b2 else b1) ∧
        (G.deleteEdges (cycleEdges G)).Adj u b2 ∧ (G.deleteEdges (cycleEdges G)).Adj b2 b1 ∧
        (G.deleteEdges (cycleEdges G)).Adj u b3 ∧ b3 ∉ q₂.support ∧ unicyclicProj hG b3 = f 0 := by
  classical
  have hu_proj : unicyclicProj hG u = f 0 := (inC5RootComp_iff_unicyclicProj_eq hG f u).mp hu_comp
  have hf0_cyc : f 0 ∈ cycleVerts G := (mem_cycleVerts_iff_range_c5 hG f).mpr ⟨0, rfl⟩
  let F := G.deleteEdges (cycleEdges G); have hF : F.IsAcyclic := deleteEdges_cycleEdges_isAcyclic G
  have hdF : F.dist (f 0) u = d := by
    rw [← unicyclic_dist_eq_of_proj_eq hG
      ((unicyclicProj_eq_self_of_mem hG hf0_cyc).trans hu_proj.symm), SimpleGraph.dist_comm, hdist]
  obtain ⟨q, hq, hqlen⟩ := ((reachable_deleteEdges_cycleEdges_iff hG).mpr
    ((unicyclicProj_eq_self_of_mem hG hf0_cyc).trans hu_proj.symm)).exists_path_of_dist
  have hqlen' : q.length = d := hqlen.trans hdF
  obtain ⟨b2, b1, b3, hb2_ne, hb3_ne, hb32, hb2_adj, hb3_adj, hb1_ne, hb1_adj⟩ :=
    hu_inner.exists_branches_ne q.penultimate
  have hu_not_cyc : u ∉ cycleVerts G := fun huc ↦ by
    have heq := (unicyclicProj_eq_self_of_mem hG huc).symm.trans hu_proj
    subst heq; simp at hdist; omega
  have hF_ub2 : F.Adj u b2 := adj_deleteCycleEdges_of_not_mem_cycleVerts hu_not_cyc hb2_adj
  have hF_ub3 : F.Adj u b3 := adj_deleteCycleEdges_of_not_mem_cycleVerts hu_not_cyc hb3_adj
  have hb2_not_q : b2 ∉ q.support := fun hm ↦ hb2_ne (hF.eq_penultimate_of_adj_end hq hF_ub2 hm)
  have hb3_not_q : b3 ∉ q.support := fun hm ↦ hb3_ne (hF.eq_penultimate_of_adj_end hq hF_ub3 hm)
  have hb2_proj : unicyclicProj hG b2 = f 0 :=
    ((reachable_deleteEdges_cycleEdges_iff hG).mp hF_ub2.reachable).symm.trans hu_proj
  have hb3_proj : unicyclicProj hG b3 = f 0 :=
    ((reachable_deleteEdges_cycleEdges_iff hG).mp hF_ub3.reachable).symm.trans hu_proj
  have hb2_not_cyc : b2 ∉ cycleVerts G := fun hc ↦
    hb2_not_q (((unicyclicProj_eq_self_of_mem hG hc).symm.trans hb2_proj) ▸ q.start_mem_support)
  have hF_b2b1 : F.Adj b2 b1 := adj_deleteCycleEdges_of_not_mem_cycleVerts hb2_not_cyc hb1_adj
  let q₁ := q.concat hF_ub2; have hq₁ : q₁.IsPath := hq.concat hb2_not_q hF_ub2
  have hq₁_pen : q₁.penultimate = u := by
    rw [← Walk.snd_reverse, Walk.reverse_concat, Walk.snd_cons]
  have hb1_not_q₁ : b1 ∉ q₁.support := fun hm ↦
    hb1_ne ((hF.eq_penultimate_of_adj_end hq₁ hF_b2b1 hm).trans hq₁_pen)
  let q₂ := q₁.concat hF_b2b1; have hq₂ : q₂.IsPath := hq₁.concat hb1_not_q₁ hF_b2b1
  have hq₂_len : q₂.length = d + 2 := by simp [q₂, q₁, hqlen']
  have hb3_ne_b1 : b3 ≠ b1 := fun h ↦ by
    subst h
    have hp_tri : (Walk.cons hF_ub2 (Walk.cons hF_b2b1 Walk.nil)).IsPath :=
      (Walk.cons_isPath_iff _ _).mpr ⟨hF_b2b1.isPath_toWalk, by simp [hF_ub2.ne, hb1_ne.symm]⟩
    have heq := Subtype.mk.inj
      ((hF.subsingleton_path u b3).elim ⟨_, hp_tri⟩ ⟨_, hF_ub3.isPath_toWalk⟩)
    have := congrArg Walk.length heq; simp at this
  have hget : ∀ m ≤ d + 2, q₂.getVert m =
      if m ≤ d then q.getVert m else if m = d + 1 then b2 else b1 := fun m hm ↦ by
    have hqs : q.support.length = d + 1 := by rw [Walk.length_support, hqlen']
    have hq₂s : q₂.support.length = d + 3 := by rw [Walk.length_support, hq₂_len]
    rw [← q₂.support_getElem_eq_getVert (by omega)]; simp only [q₂, q₁, Walk.support_concat]
    split_ifs with hmd hm1
    · rw [List.getElem_append_left (by simp [hqs]; omega),
        List.getElem_append_left (by omega), q.support_getElem_eq_getVert]
    · subst hm1; rw [List.getElem_append_left (by simp [hqs]),
        List.getElem_append_right (by omega)]; simp [hqs]
    · have hm2 : m = d + 2 := by omega
      subst hm2; rw [List.getElem_append_right (by simp [hqs])]; simp [hqs]
  refine ⟨b2, b1, b3, q, q₂, hq, hqlen', hq₂, hq₂_len, ?_, hget, hF_ub2, hF_b2b1, hF_ub3, ?_,
    hb3_proj⟩
  · rw [hget d (by omega)]; split_ifs
    · simpa [hqlen'] using q.getVert_length
    all_goals omega
  · simp only [q₂, q₁, Walk.support_concat, List.mem_append, List.mem_singleton, not_or]
    exact ⟨⟨hb3_not_q, hb32⟩, hb3_ne_b1⟩

/-- Every vertex `f i` of the embedded $5$-cycle is fixed by `unicyclicProj`. -/
theorem c5_proj_self {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) (i : Fin 5) : unicyclicProj hG (f i) = f i :=
  unicyclicProj_eq_self_of_mem hG ((mem_cycleVerts_iff_range_c5 hG f).mpr ⟨i, rfl⟩)

private lemma walk_getVert_inj {V : Type*} {F : SimpleGraph V} {x y : V} {p : F.Walk x y}
    (hp : p.IsPath) {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length)
    (hab : p.getVert a = p.getVert b) : a = b := by
  have hs : p.support.length = p.length + 1 := Walk.length_support p
  have hget : p.support.get ⟨a, by omega⟩ = p.support.get ⟨b, by omega⟩ := by
    simpa [List.get_eq_getElem, p.support_getElem_eq_getVert] using hab
  exact Fin.mk.inj ((List.nodup_iff_injective_get.mp hp.support_nodup) hget)


/-- `IsC5TreeUnionIsolated G f` holds iff every vertex projecting to `f i` (`i ≠ 0`) is either
`f i` itself or adjacent to `f i`. -/
theorem isC5TreeUnionIsolated_iff_proj_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G) :
    IsC5TreeUnionIsolated G f ↔
      ∀ (i : Fin 5) (v : V), i ≠ 0 → unicyclicProj hG v = f i → v = f i ∨ G.Adj (f i) v := by
  let S : Set V := ({f 1, f 2, f 3, f 4} : Set V)ᶜ
  let F := G.deleteEdges (cycleEdges G); have hF : F.IsAcyclic := deleteEdges_cycleEdges_isAcyclic G
  have hmemS : ∀ {i : Fin 5} {z : V}, i ≠ 0 → unicyclicProj hG z = f i → z ≠ f i →
      ∃ hz : z ∈ S, ¬(G.induce S).Reachable ⟨f 0, mem_compl_c5Four f⟩ ⟨z, hz⟩ := by
    intro i z hi hproj hne
    have hnc : z ∉ cycleVerts G := fun hc ↦
      hne ((unicyclicProj_eq_self_of_mem hG hc).symm.trans hproj)
    have hzS : z ∈ S := fun hm ↦ hnc <| (mem_cycleVerts_iff_range_c5 hG f).mpr <| by
      rcases hm with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    exact ⟨hzS, fun hr ↦ f.injective.ne hi <|
      hproj.symm.trans ((inC5RootComp_iff_unicyclicProj_eq hG f z).mp ⟨hzS, hr⟩)⟩
  refine ⟨fun hIso i v hi hv ↦ or_iff_not_imp_left.mpr fun hv_ne ↦ ?_, fun hStar u w hnr hadj ↦ ?_⟩
  · obtain ⟨q, hq, _⟩ := ((reachable_deleteEdges_cycleEdges_iff hG).mpr
      ((c5_proj_self hG f i).trans hv.symm)).exists_path_of_dist
    match q with
    | .nil => exact False.elim (hv_ne rfl)
    | .cons h1 .nil => exact (deleteEdges_adj.mp h1).1
    | .cons (v := z₁) h1 (.cons (v := z₂) h2 r) =>
      have hz₁_p : unicyclicProj hG z₁ = f i :=
        ((reachable_deleteEdges_cycleEdges_iff hG).mp h1.reachable).symm.trans (c5_proj_self hG f i)
      have hz₂_p : unicyclicProj hG z₂ = f i :=
        ((reachable_deleteEdges_cycleEdges_iff hG).mp h2.reachable).symm.trans hz₁_p
      have hz₂_ne : z₂ ≠ f i := fun h ↦ ((Walk.cons_isPath_iff h1 (.cons h2 r)).mp hq).2
        (h ▸ List.mem_cons_of_mem z₁ r.start_mem_support)
      obtain ⟨hz₁S, hnr₁⟩ := hmemS hi hz₁_p h1.ne.symm
      obtain ⟨hz₂S, _⟩ := hmemS hi hz₂_p hz₂_ne
      exact False.elim (hIso ⟨z₁, hz₁S⟩ ⟨z₂, hz₂S⟩ hnr₁ (deleteEdges_adj.mp h2).1)
  · have hu_ne0 : unicyclicProj hG u.1 ≠ f 0 := fun h0 ↦ by
      obtain ⟨hu', hr'⟩ := (inC5RootComp_iff_unicyclicProj_eq hG f u.1).mpr h0
      exact hnr hr'
    obtain ⟨i, hfi⟩ := (mem_cycleVerts_iff_range_c5 hG f).mp (unicyclicProj_mem_cycleVerts hG u.1)
    have hi : i ≠ 0 := fun h ↦ hu_ne0 (h ▸ hfi.symm)
    have hne_fi : ∀ x : ↥S, x.1 ≠ f i := fun x hx ↦ by
      fin_cases i
      · exact hi rfl
      all_goals exact x.2 (by simp [hx])
    have hu_nc : u.1 ∉ cycleVerts G := fun hc ↦
      hne_fi u ((unicyclicProj_eq_self_of_mem hG hc).symm.trans hfi.symm)
    have hF_uw : F.Adj u.1 w.1 := adj_deleteCycleEdges_of_not_mem_cycleVerts hu_nc hadj
    have hw_p : unicyclicProj hG w.1 = f i :=
      ((reachable_deleteEdges_cycleEdges_iff hG).mp hF_uw.reachable).symm.trans hfi.symm
    have hw_nc : w.1 ∉ cycleVerts G := fun hc ↦
      hne_fi w ((unicyclicProj_eq_self_of_mem hG hc).symm.trans hw_p)
    have hiu := (hStar i u.1 hi hfi.symm).resolve_left (hne_fi u)
    have hiw := (hStar i w.1 hi hw_p).resolve_left (hne_fi w)
    have hF_iu : F.Adj (f i) u.1 := (adj_deleteCycleEdges_of_not_mem_cycleVerts hu_nc hiu.symm).symm
    have hF_iw : F.Adj (f i) w.1 := (adj_deleteCycleEdges_of_not_mem_cycleVerts hw_nc hiw.symm).symm
    have hp2 : (Walk.cons hF_iu (Walk.cons hF_uw Walk.nil)).IsPath :=
      (Walk.cons_isPath_iff _ _).mpr ⟨hF_uw.isPath_toWalk, by simp [hF_iu.ne, (hne_fi w).symm]⟩
    have heq := Subtype.mk.inj
      ((hF.subsingleton_path (f i) w.1).elim ⟨_, hp2⟩ ⟨_, hF_iw.isPath_toWalk⟩)
    have := congrArg Walk.length heq; simp at this

end C5ComponentGeometry

/-! ### 4. Boundary Counterexample at $k = 0$ and Non-Adjacent Cycle Inner-Node Criterion -/

section NonadjacentInnerNodes

/-- Unicyclic graph on $7$ vertices ($C_5$ `0..4` with pendant leaves `0 - 5` and `2 - 6`)
witnessing that $k = 0$ ($u = x_1$) must be excluded when $d(u, x_1) = 3k$. -/
def c5TwoNonadjLeavesGraph : SimpleGraph (Fin 7) :=
  c5GraphOfEdges [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (2, 6)] (by decide)
instance instDecidableRelC5TwoNonadjLeavesGraphAdj : DecidableRel c5TwoNonadjLeavesGraph.Adj :=
  instDecidableRelC5GraphOfEdges _ _

/-- Canonical induced $5$-cycle embedding `cycleGraph 5 ↪g c5TwoNonadjLeavesGraph`. -/
def c5TwoNonadjLeavesCycleEmb : cycleGraph 5 ↪g c5TwoNonadjLeavesGraph where
  toEmbedding := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide

/-- `c5TwoNonadjLeavesGraph` is unicyclic, satisfies `deg(0) = deg(2) = 3`, and has `0` as an
inner node of `c5TwoNonadjLeavesGraph` in `InC5RootComp` at distance $0 = 3 \cdot 0$, yet its
$3$-distance graph is disconnected. -/
theorem not_connected_distGraph_three_c5TwoNonadjLeavesGraph :
    c5TwoNonadjLeavesGraph.IsUnicyclic ∧
      c5TwoNonadjLeavesGraph.degree (c5TwoNonadjLeavesCycleEmb 0) = 3 ∧
      c5TwoNonadjLeavesGraph.degree (c5TwoNonadjLeavesCycleEmb 2) = 3 ∧
      InC5RootComp c5TwoNonadjLeavesGraph c5TwoNonadjLeavesCycleEmb 0 ∧
      IsInnerNode c5TwoNonadjLeavesGraph 0 ∧
      c5TwoNonadjLeavesGraph.dist 0 (c5TwoNonadjLeavesCycleEmb 0) = 3 * 0 ∧
      ¬(c5TwoNonadjLeavesGraph.distGraph 3).Connected :=
  ⟨isUnicyclic_of_bfs_and_degSum (by decide) (by decide), by decide, by decide,
    ⟨mem_compl_c5Four c5TwoNonadjLeavesCycleEmb, Reachable.refl _⟩,
    isInnerNode_iff_degree.mpr (by decide), SimpleGraph.dist_self,
    not_connected_distGraph_three_of_bfsBool (by decide) (by decide)⟩

private inductive C5NonadjVert (d : ℕ) : Type
  | c (i : Fin 5) | y | u (j : Fin (d + 2)) | v
  deriving DecidableEq
private instance instInhabitedC5NonadjVert (d : ℕ) : Inhabited (C5NonadjVert d) := ⟨.c 0⟩
private def c5NonadjVertEquiv (d : ℕ) : C5NonadjVert d ≃ Fin 5 ⊕ Fin (d + 2) ⊕ Fin 2 where
  toFun | .c i => .inl i | .u j => .inr (.inl j) | .y => .inr (.inr 0) | .v => .inr (.inr 1)
  invFun | .inl i => .c i | .inr (.inl j) => .u j | .inr (.inr 0) => .y | .inr (.inr 1) => .v
  left_inv x := by cases x <;> rfl
  right_inv | .inl _ | .inr (.inl _) => rfl | .inr (.inr k) => by fin_cases k <;> rfl
private instance instFintypeC5NonadjVert (d : ℕ) : Fintype (C5NonadjVert d) :=
  Fintype.ofEquiv _ (c5NonadjVertEquiv d).symm
private def c5NonadjAdj (d : ℕ) : C5NonadjVert d → C5NonadjVert d → Prop
  | .c i, .c j => (cycleGraph 5).Adj i j | .c i, .y | .y, .c i => i = 2
  | .c i, .u j | .u j, .c i => i = 0 ∧ j.1 = 0 | .u i, .u j => i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  | .u j, .v | .v, .u j => j.1 + 1 = d | _, _ => False
private instance instDecidableRelC5NonadjAdj (d : ℕ) : DecidableRel (c5NonadjAdj d) := fun a b ↦ by
  cases a <;> cases b <;> unfold c5NonadjAdj <;> infer_instance
private def c5NonadjGraph (d : ℕ) : SimpleGraph (C5NonadjVert d) where
  Adj := c5NonadjAdj d
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b <;> simp only [c5NonadjAdj] at h ⊢
    · exact h.symm
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a with
    | c i => exact (cycleGraph 5).loopless.irrefl i h
    | u _ => simp only [c5NonadjAdj] at h; omega
    | y | v => exact h⟩
private instance instDecidableRelC5NonadjGraphAdj (d : ℕ) : DecidableRel (c5NonadjGraph d).Adj :=
  instDecidableRelC5NonadjAdj d
@[simp] private lemma c5NonadjGraph_adj {d : ℕ} {a b : C5NonadjVert d} :
    (c5NonadjGraph d).Adj a b ↔ c5NonadjAdj d a b := Iff.rfl
private lemma c5Nonadj_adj_c {d : ℕ} {i j : Fin 5} (h : (cycleGraph 5).Adj i j) :
    (c5NonadjGraph d).Adj (.c i) (.c j) := h
private def c5NonadjSpine {d : ℕ} (m : ℕ) (hm : m ≤ d + 2) : C5NonadjVert d :=
  if h0 : m = 0 then .c 0 else .u ⟨m - 1, by omega⟩
@[simp] private lemma c5NonadjSpine_zero {d : ℕ} :
    c5NonadjSpine (d := d) 0 (by omega) = .c 0 := rfl
@[simp] private lemma c5NonadjSpine_succ {d : ℕ} (k : ℕ) (hk : k + 1 ≤ d + 2) :
    c5NonadjSpine (d := d) (k + 1) hk = .u ⟨k, by omega⟩ := rfl
private lemma c5Nonadj_adj_spine_succ {d : ℕ} (m : ℕ) (hm : m + 1 ≤ d + 2) :
    (c5NonadjGraph d).Adj (c5NonadjSpine m (by omega)) (c5NonadjSpine (m + 1) hm) := by
  cases m <;> simp [c5NonadjAdj]
private def c5NonadjHgt (d : ℕ) : C5NonadjVert d → ℕ
  | .c i => if i.1 = 0 then 0 else if i.1 = 1 ∨ i.1 = 4 then 1 else if i.1 = 2 then 2 else 3
  | .y => 3 | .u j => j.1 + 1 | .v => d + 1

private lemma c5NonadjGraph_isUnicyclic {d : ℕ} (hd : 1 ≤ d) : (c5NonadjGraph d).IsUnicyclic := by
  classical
  let P := c5NonadjGraph d; let e₀ : Sym2 (C5NonadjVert d) := s(.c 3, .c 4)
  have he₀ : e₀ ∈ P.edgeSet := P.mem_edgeSet.mpr (c5Nonadj_adj_c (by decide))
  let T := P.deleteEdges {e₀}
  have hrT_spine : ∀ m : ℕ, (hm : m ≤ d + 2) → T.Reachable (.c 0) (c5NonadjSpine m hm) := by
    intro m; induction m with
    | zero => exact fun _ ↦ Reachable.refl _
    | succ k ih =>
      exact fun hk ↦ (ih (by omega)).trans
        (deleteEdges_adj.mpr ⟨c5Nonadj_adj_spine_succ k hk, by cases k <;> simp [e₀]⟩).reachable
  have hrT_all : ∀ x : C5NonadjVert d, T.Reachable (.c 0) x := fun x ↦ by
    have h01 : T.Adj (.c 0) (.c 1) := deleteEdges_adj.mpr ⟨c5Nonadj_adj_c (by decide), by simp [e₀]⟩
    have h12 : T.Adj (.c 1) (.c 2) := deleteEdges_adj.mpr ⟨c5Nonadj_adj_c (by decide), by simp [e₀]⟩
    have h23 : T.Adj (.c 2) (.c 3) := deleteEdges_adj.mpr ⟨c5Nonadj_adj_c (by decide), by simp [e₀]⟩
    have h04 : T.Adj (.c 0) (.c 4) := deleteEdges_adj.mpr ⟨c5Nonadj_adj_c (by decide), by simp [e₀]⟩
    cases x with
    | c i =>
      fin_cases i
      · exact Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
      · exact h04.reachable
    | y =>
      exact (h01.reachable.trans h12.reachable).trans
        (deleteEdges_adj.mpr ⟨rfl, by simp [e₀]⟩ : T.Adj (.c 2) .y).reachable
    | u j => exact hrT_spine (j.1 + 1) (by omega)
    | v =>
      have hv : T.Adj (.u ⟨d - 1, by omega⟩) .v :=
        deleteEdges_adj.mpr ⟨by simp [P, c5NonadjAdj]; omega, by simp [e₀]⟩
      have hsd : c5NonadjSpine (d := d) d (by omega) = .u ⟨d - 1, by omega⟩ := by
        unfold c5NonadjSpine; split_ifs with h0
        · omega
        · rfl
      exact (hsd ▸ hrT_spine d (by omega)).trans hv.reachable
  have hTConn : T.Connected := ⟨fun a b ↦ (hrT_all a).symm.trans (hrT_all b)⟩
  have hPConn : P.Connected := ⟨fun a b ↦ (hTConn a b).mono (deleteEdges_le _)⟩
  have hnb : ¬P.IsBridge e₀ := fun hbr ↦ by
    rw [isBridge_iff_forall_cycle_notMem he₀] at hbr
    let cP : P.Walk (.c 0) (.c 0) :=
      .cons (c5Nonadj_adj_c (by decide) : P.Adj (.c 0) (.c 1))
        (.cons (c5Nonadj_adj_c (by decide) : P.Adj (.c 1) (.c 2))
          (.cons (c5Nonadj_adj_c (by decide) : P.Adj (.c 2) (.c 3))
            (.cons (c5Nonadj_adj_c (by decide) : P.Adj (.c 3) (.c 4))
              (.cons (c5Nonadj_adj_c (by decide) : P.Adj (.c 4) (.c 0)) .nil))))
    exact hbr cP (by rw [Walk.isCycle_def, Walk.isTrail_def]; simp [cP]) (by simp [cP, e₀])
  have hTAcyc : T.IsAcyclic :=
    isAcyclic_of_forall_adj_le_eq (c5NonadjHgt d) fun a b₁ b₂ h1 h2 hle1 hle2 ↦ by
      obtain ⟨ha1, hne1⟩ := deleteEdges_adj.mp h1; obtain ⟨ha2, hne2⟩ := deleteEdges_adj.mp h2
      simp only [Set.mem_singleton_iff, e₀, Sym2.eq_iff] at hne1 hne2
      dsimp only [P] at ha1 ha2; rw [c5NonadjGraph_adj] at ha1 ha2
      cases a <;> cases b₁ <;> cases b₂ <;>
        simp only [c5NonadjAdj, c5NonadjHgt] at ha1 ha2 hle1 hle2
      all_goals try rfl
      all_goals try (exfalso; omega)
      all_goals try exact congrArg C5NonadjVert.u (Fin.ext (by omega))
      · rename_i i j₁ j₂; simp only [C5NonadjVert.c.injEq] at hne1 hne2 ⊢
        revert ha1 ha2 hle1 hle2 hne1 hne2; fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> decide
      · subst ha2; exact absurd hle2 (by decide)
      · obtain ⟨rfl, _⟩ := ha2; simp at hle2
      · subst ha1; exact absurd hle1 (by decide)
      · obtain ⟨rfl, _⟩ := ha1; simp at hle1
      · rw [ha1, ha2]
      · rw [ha1.1, ha2.1]
  have hcycT : T.cyclomaticNumber = 0 := (⟨hTConn, hTAcyc⟩ : T.IsTree).cyclomaticNumber_eq_zero
  have hstep := cyclomaticNumber_deleteEdges_singleton_of_not_isBridge he₀ hnb
  exact isUnicyclic_iff_connected_and_cyclomaticNumber_eq_one.mpr ⟨hPConn, by rw [← hstep, hcycT]⟩

private lemma distGraph_three_c5NonadjGraph_connected {d : ℕ} (hd : 2 ≤ d)
    (hmod : d % 3 = 0 ∨ d % 3 = 2) : ((c5NonadjGraph d).distGraph 3).Connected := by
  let P := c5NonadjGraph d
  have mk_d3 : ∀ {a b : C5NonadjVert d} (w₁ w₂ : C5NonadjVert d), a ≠ b → ¬P.Adj a b →
      (∀ w, ¬(P.Adj a w ∧ P.Adj w b)) → P.Adj a w₁ → P.Adj w₁ w₂ → P.Adj w₂ b →
      (P.distGraph 3).Adj a b := fun w₁ w₂ hne hnadj hno h1 h2 h3 ↦
    distGraph_three_adj_iff.mpr ⟨hne, hnadj, hno, w₁, w₂, h1, h2, h3⟩
  have hadj_spine : ∀ m : ℕ, (hm : m + 3 ≤ d + 2) →
      (P.distGraph 3).Adj (c5NonadjSpine m (by omega)) (c5NonadjSpine (m + 3) hm) := fun m hm ↦ by
    change (P.distGraph 3).Adj _ (.u ⟨m + 2, by omega⟩)
    refine mk_d3 (c5NonadjSpine (m + 1) (by omega)) (c5NonadjSpine (m + 2) (by omega))
      (by cases m <;> simp; omega) (by cases m <;> simp [P, c5NonadjAdj]; omega)
      (fun w ⟨hw1, hw2⟩ ↦ ?_) (c5Nonadj_adj_spine_succ m (by omega))
      (c5Nonadj_adj_spine_succ (m + 1) (by omega)) (c5Nonadj_adj_spine_succ (m + 2) hm)
    dsimp only [P] at hw1 hw2
    cases m <;> cases w <;>
      simp only [c5NonadjSpine_zero, c5NonadjSpine_succ, c5NonadjGraph_adj, c5NonadjAdj]
        at hw1 hw2 <;> omega
  have hr_spine : ∀ m : ℕ, (hm : m ≤ d + 2) →
      (P.distGraph 3).Reachable (c5NonadjSpine m hm) (c5NonadjSpine (m % 3) (by omega)) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm; by_cases hm3 : m < 3
      · have hsp : c5NonadjSpine (d := d) (m % 3) (by omega) = c5NonadjSpine m hm := by
          unfold c5NonadjSpine; simp [Nat.mod_eq_of_lt hm3]
        rw [hsp]
      · have hstep := (hadj_spine (m - 3) (by omega)).symm.reachable
        have hsp1 : c5NonadjSpine (d := d) (m - 3 + 3) (by omega) = c5NonadjSpine m hm := by
          unfold c5NonadjSpine; split_ifs <;> try omega
          exact congrArg C5NonadjVert.u (Fin.ext (by dsimp; omega))
        have hmod3 : (m - 3) % 3 = m % 3 := by
          conv_rhs => rw [show m = (m - 3) + 3 by omega, Nat.add_mod_right]
        have hsp2 : c5NonadjSpine (d := d) ((m - 3) % 3) (by omega) =
            c5NonadjSpine (m % 3) (by omega) := by unfold c5NonadjSpine; simp [hmod3]
        exact (hsp1 ▸ hstep).trans (hsp2 ▸ ih (m - 3) (by omega) (by omega))
  have hy_u0 : (P.distGraph 3).Adj .y (.c 0) := mk_d3 (.c 2) (.c 1) (by simp)
    (by simp [P, c5NonadjAdj]) (fun w ⟨h1, h2⟩ ↦ by
      cases w <;> simp only [P, c5NonadjGraph_adj, c5NonadjAdj] at h1 h2
      subst h1; exact absurd h2 (by decide))
    rfl (c5Nonadj_adj_c (by decide)) (c5Nonadj_adj_c (by decide))
  have hy_c4 : (P.distGraph 3).Adj .y (.c 4) := mk_d3 (.c 2) (.c 3) (by simp)
    (by simp [P, c5NonadjAdj]) (fun w ⟨h1, h2⟩ ↦ by
      cases w <;> simp only [P, c5NonadjGraph_adj, c5NonadjAdj] at h1 h2
      subst h1; exact absurd h2 (by decide))
    rfl (c5Nonadj_adj_c (by decide)) (c5Nonadj_adj_c (by decide))
  have hc4_u2 : (P.distGraph 3).Adj (.c 4) (.u ⟨1, by omega⟩) := mk_d3 (.c 0) (.u ⟨0, by omega⟩)
    (by simp) (by simp [P, c5NonadjAdj]) (fun w ⟨h1, h2⟩ ↦ by
      cases w <;> simp only [P, c5NonadjGraph_adj, c5NonadjAdj] at h1 h2 <;> omega)
    (c5Nonadj_adj_c (by decide)) (by simp [P, c5NonadjAdj]) (by simp [P, c5NonadjAdj])
  have hc1_u2 : (P.distGraph 3).Adj (.c 1) (.u ⟨1, by omega⟩) := mk_d3 (.c 0) (.u ⟨0, by omega⟩)
    (by simp) (by simp [P, c5NonadjAdj]) (fun w ⟨h1, h2⟩ ↦ by
      cases w <;> simp only [P, c5NonadjGraph_adj, c5NonadjAdj] at h1 h2 <;> omega)
    (c5Nonadj_adj_c (by decide)) (by simp [P, c5NonadjAdj]) (by simp [P, c5NonadjAdj])
  have hc2_u1 : (P.distGraph 3).Adj (.c 2) (.u ⟨0, by omega⟩) := mk_d3 (.c 1) (.c 0)
    (by simp) (by simp [P, c5NonadjAdj]) (fun w ⟨h1, h2⟩ ↦ by
      cases w <;> simp only [P, c5NonadjGraph_adj, c5NonadjAdj] at h1 h2
      · obtain ⟨rfl, _⟩ := h2; exact absurd h1 (by decide)
      · omega)
    (c5Nonadj_adj_c (by decide)) (c5Nonadj_adj_c (by decide)) (by simp [P, c5NonadjAdj])
  have hc3_u1 : (P.distGraph 3).Adj (.c 3) (.u ⟨0, by omega⟩) := mk_d3 (.c 4) (.c 0)
    (by simp) (by simp [P, c5NonadjAdj]) (fun w ⟨h1, h2⟩ ↦ by
      cases w <;> simp only [P, c5NonadjGraph_adj, c5NonadjAdj] at h1 h2
      · obtain ⟨rfl, _⟩ := h2; exact absurd h1 (by decide)
      · omega)
    (c5Nonadj_adj_c (by decide)) (c5Nonadj_adj_c (by decide)) (by simp [P, c5NonadjAdj])
  have hv_plus : (P.distGraph 3).Adj .v (c5NonadjSpine (d + 2) le_rfl) :=
    mk_d3 (.u ⟨d - 1, by omega⟩) (.u ⟨d, by omega⟩) (by simp [c5NonadjSpine])
      (by simp [P, c5NonadjSpine, c5NonadjAdj]; omega) (fun w ⟨h1, h2⟩ ↦ by
        cases w <;> simp only [P, c5NonadjSpine_succ, c5NonadjGraph_adj, c5NonadjAdj] at h1 h2
        omega)
      (by simp [P, c5NonadjAdj]; omega) (by simp [P, c5NonadjAdj]; omega)
      (by simp [P, c5NonadjSpine, c5NonadjAdj])
  have hv_minus : (P.distGraph 3).Adj .v (c5NonadjSpine (d - 2) (by omega)) := by
    refine mk_d3 (.u ⟨d - 1, by omega⟩) (.u ⟨d - 2, by omega⟩)
      (by unfold c5NonadjSpine; split_ifs <;> simp)
      (by unfold c5NonadjSpine; split_ifs; · simp [P, c5NonadjAdj]
          · simp [P, c5NonadjAdj]; omega)
      (fun w ⟨h1, h2⟩ ↦ ?_) (by simp [P, c5NonadjAdj]; omega) (by simp [P, c5NonadjAdj]; omega)
      (by unfold c5NonadjSpine; split_ifs <;> simp [P, c5NonadjAdj] <;> omega)
    unfold c5NonadjSpine at h2; split_ifs at h2 <;>
      (cases w <;> simp only [P, c5NonadjGraph_adj, c5NonadjAdj] at h1 h2; omega)
  have hr_u0_u2 : (P.distGraph 3).Reachable (.c 0) (.u ⟨1, by omega⟩) :=
    (hy_u0.symm.reachable.trans hy_c4.reachable).trans hc4_u2.reachable
  have hr_u0_v_and_u1 : (P.distGraph 3).Reachable (.c 0) .v ∧
      (P.distGraph 3).Reachable (.c 0) (.u ⟨0, by omega⟩) := by
    rcases hmod with hd0 | hd2
    · have hp : (P.distGraph 3).Reachable (c5NonadjSpine (d + 2) le_rfl) (.u ⟨1, by omega⟩) := by
        simpa [c5NonadjSpine, show (d + 2) % 3 = 2 by omega] using hr_spine (d + 2) le_rfl
      have hm : (P.distGraph 3).Reachable (c5NonadjSpine (d - 2) (by omega))
          (.u ⟨0, by omega⟩) := by
        simpa [c5NonadjSpine, show (d - 2) % 3 = 1 by omega] using hr_spine (d - 2) (by omega)
      have hv0 := (hr_u0_u2.trans hp.symm).trans hv_plus.symm.reachable
      exact ⟨hv0, (hv0.trans hv_minus.reachable).trans hm⟩
    · have hm : (P.distGraph 3).Reachable (c5NonadjSpine (d - 2) (by omega)) (.c 0) := by
        simpa [c5NonadjSpine, show (d - 2) % 3 = 0 by omega] using hr_spine (d - 2) (by omega)
      have hp : (P.distGraph 3).Reachable (c5NonadjSpine (d + 2) le_rfl) (.u ⟨0, by omega⟩) := by
        simpa [c5NonadjSpine, show (d + 2) % 3 = 1 by omega] using hr_spine (d + 2) le_rfl
      have hv0 := hm.symm.trans hv_minus.symm.reachable
      exact ⟨hv0, (hv0.trans hv_plus.reachable).trans hp⟩
  have hall : ∀ x : C5NonadjVert d, (P.distGraph 3).Reachable (.c 0) x := fun x ↦ by
    cases x with
    | y => exact hy_u0.symm.reachable | v => exact hr_u0_v_and_u1.1
    | c i =>
      fin_cases i
      · exact Reachable.refl _
      · exact hr_u0_u2.trans hc1_u2.symm.reachable
      · exact hr_u0_v_and_u1.2.trans hc2_u1.symm.reachable
      · exact hr_u0_v_and_u1.2.trans hc3_u1.symm.reachable
      · exact hy_u0.symm.reachable.trans hy_c4.reachable
    | u j =>
      have hrs := (hr_spine (j.1 + 1) (by omega)).symm
      rcases (by omega : (j.1 + 1) % 3 = 0 ∨ (j.1 + 1) % 3 = 1 ∨ (j.1 + 1) % 3 = 2) with
        h0 | h1 | h2
      · simpa [c5NonadjSpine, h0] using hrs
      · exact hr_u0_v_and_u1.2.trans (by simpa [c5NonadjSpine, h1] using hrs)
      · exact hr_u0_u2.trans (by simpa [c5NonadjSpine, h2] using hrs)
  exact ⟨fun a b ↦ (hall a).symm.trans (hall b)⟩

/-- Sharp inner-node criterion for non-adjacent cycle vertices of degree $\ge 3$: if `G` is a
finite unicyclic graph with $5$-cycle `f : cycleGraph 5 ↪g G`, `3 ≤ G.degree (f 2)`, and `u` is an
inner node of `G` in `InC5RootComp G f u` whose distance to `f 0` is $3k$ ($k \ge 1$) or $3k + 2$
(which automatically forces `3 ≤ G.degree (f 0)`), then `(G.distGraph 3).Connected`. -/
theorem distGraph_three_connected_of_c5_nonadj_innerNode {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G)
    (hdeg2 : 3 ≤ G.degree (f 2)) {u : V}
    (hu_comp : InC5RootComp G f u) (hu_inner : IsInnerNode G u)
    (hu_dist : (∃ k : ℕ, 1 ≤ k ∧ G.dist u (f 0) = 3 * k) ∨
      ∃ k : ℕ, G.dist u (f 0) = 3 * k + 2) : (G.distGraph 3).Connected := by
  classical
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, G.dist u (f 0) = d := ⟨_, rfl⟩
  have hd2 : 2 ≤ d := by rcases hu_dist with ⟨k, hk, hdk⟩ | ⟨k, hdk⟩ <;> omega
  have hd_mod : d % 3 = 0 ∨ d % 3 = 2 := by rcases hu_dist with ⟨k, _, hdk⟩ | ⟨k, hdk⟩ <;> omega
  obtain ⟨y, hy_not, hy_adj, hy_proj, _⟩ := exists_off_cycle_adj_of_three_le_degree hG f hdeg2
  obtain ⟨_, b1, b3, _, q₂, _, _, hq₂, hq₂_len, hq₂_u, _, _, _, hF_ub3, hb3_not_q₂, hb3_proj⟩ :=
    extract_c5_inner_branches hG f hu_comp hu_inner (by omega : 1 ≤ d) hd_eq
  have hq₂_proj : ∀ m ≤ d + 2, unicyclicProj hG (q₂.getVert m) = f 0 := fun m _ ↦
    ((reachable_deleteEdges_cycleEdges_iff hG).mp ⟨q₂.take m⟩).symm.trans (c5_proj_self hG f 0)
  let gFun : C5NonadjVert d → V
    | .c i => f i | .y => y | .u j => q₂.getVert (j.1 + 1) | .v => b3
  have hinj : Function.Injective gFun := by
    have hproj_g : ∀ x : C5NonadjVert d, unicyclicProj hG (gFun x) =
        match x with | .c i => f i | .y => f 2 | .u _ | .v => f 0 := fun x ↦ by
      cases x with
      | c i => exact c5_proj_self hG f i
      | y => exact hy_proj | u j => exact hq₂_proj (j.1 + 1) (by omega) | v => exact hb3_proj
    intro a b hab
    have hp_eq := (hproj_g a).symm.trans ((congrArg (unicyclicProj hG) hab).trans (hproj_g b))
    have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    cases a <;> cases b <;> dsimp only [gFun] at hab hp_eq
    all_goals try (first
      | rfl | exact congrArg C5NonadjVert.c (f.injective hp_eq)
      | exact False.elim (hy_not ⟨_, hab⟩) | exact False.elim (hy_not ⟨_, hab.symm⟩)
      | exact False.elim (h02 hp_eq) | exact False.elim (h02 hp_eq.symm)
      | exact False.elim (hb3_not_q₂ (hab ▸ q₂.getVert_mem_support _)))
    · rename_i i j; have hi := f.injective hp_eq; subst hi; have := j.2
      have := walk_getVert_inj hq₂ (a := 0) (b := j.1 + 1) (by omega)
        (by rw [hq₂_len]; omega) (by simpa using hab); omega
    · have hi := f.injective hp_eq; subst hi
      exact False.elim (hb3_not_q₂ (hab ▸ q₂.start_mem_support))
    · rename_i j i; have hi := f.injective hp_eq.symm; subst hi; have := j.2
      have := walk_getVert_inj hq₂ (a := j.1 + 1) (b := 0) (by rw [hq₂_len]; omega)
        (by omega) (by simpa using hab); omega
    · rename_i j₁ j₂
      have := walk_getVert_inj hq₂ (by rw [hq₂_len]; omega) (by rw [hq₂_len]; omega) hab
      exact congrArg C5NonadjVert.u (Fin.ext (by omega))
    · have hi := f.injective hp_eq.symm; subst hi
      exact False.elim (hb3_not_q₂ (hab.symm ▸ q₂.start_mem_support))
  have hhom : ∀ {a b : C5NonadjVert d}, (c5NonadjGraph d).Adj a b → G.Adj (gFun a) (gFun b) := by
    have hlt0 : 0 < q₂.length := by rw [hq₂_len]; omega
    intro a b hadj; rw [c5NonadjGraph_adj] at hadj
    cases a <;> cases b <;> simp only [c5NonadjAdj, gFun] at hadj ⊢
    · exact f.map_rel_iff.mpr hadj
    · subst hadj; exact hy_adj
    · obtain ⟨rfl, hj0⟩ := hadj; rw [hj0]
      simpa using (deleteEdges_adj.mp (q₂.adj_getVert_succ hlt0)).1
    · subst hadj; exact hy_adj.symm
    · obtain ⟨rfl, hj0⟩ := hadj; rw [hj0]
      simpa using (deleteEdges_adj.mp (q₂.adj_getVert_succ hlt0)).1.symm
    · rename_i j₁ j₂; have := j₁.2; have := j₂.2; rcases hadj with h1 | h1
      · have hlt : j₁.1 + 1 < q₂.length := by rw [hq₂_len]; omega
        simpa [congrArg (· + 1) h1] using (deleteEdges_adj.mp (q₂.adj_getVert_succ hlt)).1
      · have hlt : j₂.1 + 1 < q₂.length := by rw [hq₂_len]; omega
        simpa [congrArg (· + 1) h1] using (deleteEdges_adj.mp (q₂.adj_getVert_succ hlt)).1.symm
    · rw [hadj, hq₂_u]; exact (deleteEdges_adj.mp hF_ub3).1
    · rw [hadj, hq₂_u]; exact (deleteEdges_adj.mp hF_ub3).1.symm
  let gCopy : Copy (c5NonadjGraph d) G := ⟨⟨gFun, hhom⟩, hinj⟩
  have hPUni := c5NonadjGraph_isUnicyclic (by omega : 1 ≤ d)
  have hInd := (isTInducedCopy_iff_toSubgraph gCopy).mp
    (isTInducedCopy_of_isUnicyclic hPUni hG gCopy 3)
  have hSubD3 := (gCopy.isoToSubgraph.distGraph 3).connected_iff.mp
    (distGraph_three_c5NonadjGraph_connected hd2 hd_mod)
  have hDist5 : 5 ≤ G.dist (gCopy.isoToSubgraph .y).1
      (gCopy.isoToSubgraph (.u ⟨d + 1, by omega⟩)).1 := by
    change 5 ≤ G.dist y (q₂.getVert (d + 2))
    have hproj_end : unicyclicProj hG (q₂.getVert (d + 2)) = f 0 := hq₂_proj (d + 2) le_rfl
    have hne_proj : unicyclicProj hG y ≠ unicyclicProj hG (q₂.getVert (d + 2)) := by
      rw [hy_proj, hproj_end]; exact f.injective.ne (by decide)
    rw [unicyclic_dist_eq_of_proj_ne hG hne_proj, hy_proj, hproj_end]
    have hd_cyc : G.dist (f 2) (f 0) = 2 := by rw [c5_dist_eq f 2 0]; decide
    have hd_end : G.dist (q₂.getVert (d + 2)) (f 0) = d + 2 := by
      rw [SimpleGraph.dist_comm, unicyclic_dist_eq_of_proj_eq hG
        ((c5_proj_self hG f 0).trans hproj_end.symm),
        show q₂.getVert (d + 2) = b1 by simpa [hq₂_len] using q₂.getVert_length,
        dist_eq_length_of_isAcyclic_of_isPath (deleteEdges_cycleEdges_isAcyclic G) hq₂, hq₂_len]
    have hd_y : G.dist y (f 2) = 1 := dist_eq_one_iff_adj.mpr hy_adj.symm
    omega
  exact distGraph_three_connected_of_five_le_dist hG.1 gCopy.toSubgraph hDist5 hInd hSubD3

end NonadjacentInnerNodes

/-! ### 5. Inner-Node Criterion for Adjacent Cycle Degrees -/

section AdjacentInnerNodes

/-- Inner-node criterion for adjacent cycle vertices of degree $\ge 3$: if `G` is a finite
unicyclic graph with $5$-cycle `f : cycleGraph 5 ↪g G`, `3 ≤ G.degree (f 1)`, and `u` is an inner
node of `G` in `InC5RootComp G f u` whose distance to `f 0` is $3k + 1$ or $3k + 2$ (which
automatically forces `3 ≤ G.degree (f 0)`), then `(G.distGraph 3).Connected`. -/
theorem distGraph_three_connected_of_c5_adj_innerNode {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (f : cycleGraph 5 ↪g G)
    (hdeg1 : 3 ≤ G.degree (f 1)) {u : V}
    (hu_comp : InC5RootComp G f u) (hu_inner : IsInnerNode G u)
    (hu_dist : ∃ k : ℕ, G.dist u (f 0) = 3 * k + 1 ∨ G.dist u (f 0) = 3 * k + 2) :
    (G.distGraph 3).Connected := by
  classical
  obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, G.dist u (f 0) = t := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by obtain ⟨k, hk | hk⟩ := hu_dist <;> omega
  have hgcd : Nat.gcd t 3 = 1 := by
    have hndvd : ¬ 3 ∣ t := by obtain ⟨k, hk | hk⟩ := hu_dist <;> omega
    have hdvd3 := Nat.gcd_dvd_right t 3
    have hpos := Nat.gcd_pos_of_pos_right t (by omega : 0 < 3)
    have hle3 := Nat.le_of_dvd (by omega) hdvd3
    rcases (by omega : Nat.gcd t 3 = 1 ∨ Nat.gcd t 3 = 2 ∨ Nat.gcd t 3 = 3) with h1 | h2 | h3
    · exact h1
    · rw [h2] at hdvd3; omega
    · exact False.elim (hndvd (h3 ▸ Nat.gcd_dvd_left t 3))
  obtain ⟨y, hy_not, hy_adj, hy_proj, _⟩ := exists_off_cycle_adj_of_three_le_degree hG f hdeg1
  obtain ⟨b2, b1, b3, q, q₂, _, hqlen, hq₂, hq₂_len, _, hget_q₂, hF_ub2, hF_b2b1, hF_ub3,
      hb3_not_q₂, hb3_proj⟩ := extract_c5_inner_branches hG f hu_comp hu_inner ht1 ht_eq
  have hq₂_proj : ∀ m ≤ t + 2, unicyclicProj hG (q₂.getVert m) = f 0 := fun m _ ↦
    ((reachable_deleteEdges_cycleEdges_iff hG).mp ⟨q₂.take m⟩).symm.trans (c5_proj_self hG f 0)
  let e₂₃ : Sym2 V := s(f 2, f 3); let cG := c5Walk.map f.toHom
  have hcG : cG.IsCycle := c5Walk_isCycle.map f.injective
  have he₂₃_mem : e₂₃ ∈ cG.edges := Walk.edges_map _ _ ▸ List.mem_map.mpr
    ⟨s(2, 3), cycleGraph_five_adj_iff_mem_edges.mp (by decide), rfl⟩
  let G' := G.deleteEdges {e₂₃}
  have hG'Tree : G'.IsTree :=
    hG.deleteEdge_isTree_of_mem (γ := SimpleCycle.ofWalk cG hcG) he₂₃_mem
  have he₂₃_cyc : e₂₃ ∈ cycleEdges G := ⟨_, cG, hcG, he₂₃_mem⟩
  have hF_le_G' : G.deleteEdges (cycleEdges G) ≤ G' := fun _ _ h ↦
    deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp h).1,
      fun hm ↦ (deleteEdges_adj.mp h).2 (Set.mem_singleton_iff.mp hm ▸ he₂₃_cyc)⟩
  let gFun : HtVert t → V
    | .a1 => y | .a2 => f 1 | .a3 => f 4
    | .u i => q₂.getVert i.1 | .b2 => q₂.getVert (t + 1) | .b1 => q₂.getVert (t + 2) | .b3 => b3
  have hgFun_u : ∀ i : Fin (t + 1), gFun (.u i) = q.getVert i.1 := fun i ↦ by
    have := i.2; change q₂.getVert i.1 = _; rw [hget_q₂ i.1 (by omega)]; split_ifs; · rfl
    all_goals omega
  have hgFun_b2 : gFun .b2 = b2 := by
    change q₂.getVert (t + 1) = b2; rw [hget_q₂ (t + 1) (by omega)]
    split_ifs <;> first | rfl | omega
  have hgFun_b1 : gFun .b1 = b1 := by
    change q₂.getVert (t + 2) = b1; rw [hget_q₂ (t + 2) le_rfl]; split_ifs <;> first | rfl | omega
  have hinj : Function.Injective gFun := by
    have hproj_g : ∀ x : HtVert t, unicyclicProj hG (gFun x) =
        match x with | .a1 | .a2 => f 1 | .a3 => f 4 | _ => f 0 := fun x ↦ by
      cases x with
      | a1 => exact hy_proj | a2 => exact c5_proj_self hG f 1 | a3 => exact c5_proj_self hG f 4
      | u i => exact hq₂_proj i.1 (by omega) | b2 => exact hq₂_proj (t + 1) (by omega)
      | b1 => exact hq₂_proj (t + 2) le_rfl | b3 => exact hb3_proj
    intro a b hab
    have hp_eq := (hproj_g a).symm.trans ((congrArg (unicyclicProj hG) hab).trans (hproj_g b))
    have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
    have h04 : f 0 ≠ f 4 := f.injective.ne (by decide)
    have h14 : f 1 ≠ f 4 := f.injective.ne (by decide)
    cases a <;> cases b <;> dsimp only [gFun] at hab hp_eq
    all_goals try (first
      | rfl | exact False.elim (h01 hp_eq) | exact False.elim (h01 hp_eq.symm)
      | exact False.elim (h04 hp_eq) | exact False.elim (h04 hp_eq.symm)
      | exact False.elim (h14 hp_eq) | exact False.elim (h14 hp_eq.symm)
      | exact False.elim (hy_not ⟨1, hab⟩) | exact False.elim (hy_not ⟨1, hab.symm⟩)
      | exact False.elim (hb3_not_q₂ (hab ▸ q₂.getVert_mem_support _)))
    · rename_i i₁ i₂; exact congrArg HtVert.u (Fin.ext
        (walk_getVert_inj hq₂ (by rw [hq₂_len]; omega) (by rw [hq₂_len]; omega) hab))
    · rename_i i₁; have := i₁.2
      have := walk_getVert_inj hq₂ (by rw [hq₂_len]; omega) (by rw [hq₂_len]) hab; omega
    · rename_i i₁; have := i₁.2
      have := walk_getVert_inj hq₂ (by rw [hq₂_len]; omega) (by rw [hq₂_len]; omega) hab; omega
    · rename_i i₂; have := i₂.2
      have := walk_getVert_inj hq₂ (by rw [hq₂_len]) (by rw [hq₂_len]; omega) hab; omega
    · have := walk_getVert_inj hq₂ (by rw [hq₂_len]) (by rw [hq₂_len]; omega) hab; omega
    · rename_i i₂; have := i₂.2
      have := walk_getVert_inj hq₂ (by rw [hq₂_len]; omega) (by rw [hq₂_len]; omega) hab; omega
    · have := walk_getVert_inj hq₂ (by rw [hq₂_len]; omega) (by rw [hq₂_len]) hab; omega
  have hhom' : ∀ {a b : HtVert t}, (htGraph t).Adj a b → G'.Adj (gFun a) (gFun b) := by
    have hf01 : G'.Adj (f 0) (f 1) := deleteEdges_adj.mpr
      ⟨f.map_rel_iff.mpr (by decide), by simp [e₂₃, f.injective.eq_iff]⟩
    have hf04 : G'.Adj (f 0) (f 4) := deleteEdges_adj.mpr
      ⟨f.map_rel_iff.mpr (by decide), by simp [e₂₃, f.injective.eq_iff]⟩
    have hy1 : G'.Adj (f 1) y := hF_le_G' (deleteEdges_adj.mpr ⟨hy_adj, fun he ↦ by
      obtain ⟨a, b, _, heq⟩ := (mem_cycleEdges_iff_c5 hG f).mp he
      rcases Sym2.eq_iff.mp heq with ⟨_, hyb⟩ | ⟨_, hya⟩
      · exact hy_not ⟨b, hyb.symm⟩
      · exact hy_not ⟨a, hya.symm⟩⟩)
    intro a b hadj
    cases a <;> cases b <;> try exact False.elim hadj
    all_goals try simp only [hgFun_u, hgFun_b2, hgFun_b1]
    · rename_i i₁ i₂; have := i₁.2; have := i₂.2
      rcases (htGraph_adj.mp hadj : i₁.1 + 1 = i₂.1 ∨ i₂.1 + 1 = i₁.1) with h1 | h1
      · have hlt : i₁.1 < q.length := by rw [hqlen]; omega
        simpa [h1] using hF_le_G' (q.adj_getVert_succ hlt)
      · have hlt : i₂.1 < q.length := by rw [hqlen]; omega
        simpa [h1] using hF_le_G' (q.adj_getVert_succ hlt).symm
    · rw [show _ = 0 from hadj]; simpa [gFun] using hf01
    · rw [show _ = 0 from hadj]; simpa [gFun] using hf04
    · rw [show _ = t from hadj]; simpa [← hqlen] using hF_le_G' hF_ub2
    · rw [show _ = t from hadj]; simpa [gFun, ← hqlen] using hF_le_G' hF_ub3
    · exact hy1.symm
    · rw [show _ = 0 from hadj]; simpa [gFun] using hf01.symm
    · exact hy1
    · rw [show _ = 0 from hadj]; simpa [gFun] using hf04.symm
    · exact hF_le_G' hF_b2b1.symm
    · rw [show _ = t from hadj]; simpa [← hqlen] using hF_le_G' hF_ub2.symm
    · exact hF_le_G' hF_b2b1
    · rw [show _ = t from hadj]; simpa [gFun, ← hqlen] using hF_le_G' hF_ub3.symm
  let gCopy' : Copy (htGraph t) G' := ⟨⟨gFun, hhom'⟩, hinj⟩
  let gCopy : Copy (htGraph t) G := ⟨⟨gFun, fun h ↦ deleteEdges_le _ (hhom' h)⟩, hinj⟩
  have hdist_eq : ∀ a b : HtVert t, (htGraph t).dist a b = G.dist (gCopy a) (gCopy b) := by
    have hG'eq : ∀ a b : HtVert t, (htGraph t).dist a b = G'.dist (gFun a) (gFun b) := fun a b ↦
      Nat.cast_inj (R := ℕ∞).mp <| by
        rw [((htGraph_connected t) a b).coe_dist_eq_edist,
          (hG'Tree.connected (gFun a) (gFun b)).coe_dist_eq_edist]
        exact edist_eq_of_isAcyclic_of_copy hG'Tree.isAcyclic
          (htGraph_connected t).preconnected gCopy' a b
    have hproj_mem014 : ∀ a : HtVert t,
        unicyclicProj hG (gFun a) = f 0 ∨ unicyclicProj hG (gFun a) = f 1 ∨
          unicyclicProj hG (gFun a) = f 4 := fun a ↦ by
      cases a with
      | a1 => exact Or.inr (Or.inl hy_proj) | a2 => exact Or.inr (Or.inl (c5_proj_self hG f 1))
      | a3 => exact Or.inr (Or.inr (c5_proj_self hG f 4))
      | u i => exact Or.inl (hq₂_proj i.1 (by have := i.2; omega))
      | b2 => exact Or.inl (hq₂_proj (t + 1) (by omega))
      | b1 => exact Or.inl (hq₂_proj (t + 2) le_rfl) | b3 => exact Or.inl hb3_proj
    have hcyc014 : ∀ i j : Fin 5, (i = 0 ∨ i = 1 ∨ i = 4) → (j = 0 ∨ j = 1 ∨ j = 4) →
        G'.dist (f i) (f j) ≤ G.dist (f i) (f j) := by
      have hf01 : G'.Adj (f 0) (f 1) := deleteEdges_adj.mpr
        ⟨f.map_rel_iff.mpr (by decide), by simp [e₂₃, f.injective.eq_iff]⟩
      have hf04 : G'.Adj (f 0) (f 4) := deleteEdges_adj.mpr
        ⟨f.map_rel_iff.mpr (by decide), by simp [e₂₃, f.injective.eq_iff]⟩
      rintro i j (rfl | rfl | rfl) (rfl | rfl | rfl) <;> try simp
      · refine (G'.dist_le hf01.toWalk).trans ?_; change 1 ≤ _; rw [c5_dist_eq]; decide
      · refine (G'.dist_le hf04.toWalk).trans ?_; change 1 ≤ _; rw [c5_dist_eq]; decide
      · refine (G'.dist_le hf01.symm.toWalk).trans ?_; change 1 ≤ _; rw [c5_dist_eq]; decide
      · refine (G'.dist_le (Walk.cons hf01.symm (Walk.cons hf04 Walk.nil))).trans ?_
        change 2 ≤ _; rw [c5_dist_eq]; decide
      · refine (G'.dist_le hf04.symm.toWalk).trans ?_; change 1 ≤ _; rw [c5_dist_eq]; decide
      · refine (G'.dist_le (Walk.cons hf04.symm (Walk.cons hf01 Walk.nil))).trans ?_
        change 2 ≤ _; rw [c5_dist_eq]; decide
    have hF_dist : ∀ x y : V, unicyclicProj hG x = unicyclicProj hG y →
        G'.dist x y ≤ G.dist x y := fun x y hxy ↦ by
      rw [unicyclic_dist_eq_of_proj_eq hG hxy]
      obtain ⟨w, hw⟩ :=
        ((reachable_deleteEdges_cycleEdges_iff hG).mpr hxy).exists_walk_length_eq_dist
      exact hw ▸ (by simpa using G'.dist_le (w.map (Hom.ofLE hF_le_G')))
    intro a b; rw [hG'eq a b]; change G'.dist (gFun a) (gFun b) = G.dist (gFun a) (gFun b)
    refine le_antisymm ?_ ?_
    · by_cases hab : unicyclicProj hG (gFun a) = unicyclicProj hG (gFun b)
      · exact hF_dist _ _ hab
      · rw [unicyclic_dist_eq_of_proj_ne hG hab]
        have h1 := hF_dist (gFun a) (unicyclicProj hG (gFun a)) (unicyclicProj_idem hG _).symm
        have h3 := hF_dist (gFun b) (unicyclicProj hG (gFun b)) (unicyclicProj_idem hG _).symm
        have h2 : G'.dist (unicyclicProj hG (gFun a)) (unicyclicProj hG (gFun b)) ≤
            G.dist (unicyclicProj hG (gFun a)) (unicyclicProj hG (gFun b)) := by
          rcases hproj_mem014 a with ha | ha | ha <;> rcases hproj_mem014 b with hb | hb | hb <;>
            rw [ha, hb]
          all_goals exact hcyc014 _ _ (by simp) (by simp)
        have ht1 := hG'Tree.connected.dist_triangle
          (u := gFun a) (v := unicyclicProj hG (gFun a)) (w := gFun b)
        have ht2 := hG'Tree.connected.dist_triangle
          (u := unicyclicProj hG (gFun a)) (v := unicyclicProj hG (gFun b)) (w := gFun b)
        rw [SimpleGraph.dist_comm (G := G') (u := unicyclicProj hG (gFun b))] at ht2; omega
    · obtain ⟨w, hw⟩ := (hG'Tree.connected (gFun a) (gFun b)).exists_walk_length_eq_dist
      exact hw ▸ (by simpa using G.dist_le (w.map (Hom.ofLE (deleteEdges_le _))))
  have hInd : IsTInduced G gCopy.toSubgraph 3 := (isTInducedCopy_iff_toSubgraph gCopy).mp
    fun a b _ ↦ by
      rw [← ((htGraph_connected t) a b).coe_dist_eq_edist,
        ← (hG.1 (gCopy a) (gCopy b)).coe_dist_eq_edist, hdist_eq a b]
  have hSubD3 := (gCopy.isoToSubgraph.distGraph 3).connected_iff.mp
    (distGraph_three_htGraph_connected hgcd)
  have hDist5 : 5 ≤ G.dist (gCopy.isoToSubgraph .a1).1 (gCopy.isoToSubgraph .b1).1 := by
    change 5 ≤ G.dist (gCopy .a1) (gCopy .b1)
    rw [← hdist_eq .a1 .b1, htGraph_dist_a1_b1]; omega
  exact distGraph_three_connected_of_five_le_dist hG.1 gCopy.toSubgraph hDist5 hInd hSubD3

end AdjacentInnerNodes

end Papers.arxiv_2403_06132
