/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Tian, Sandi Klavžar, "General position
   sets, colinear sets, and Sierpiński product graphs", arXiv:2404.05481,
   https://arxiv.org/abs/2404.05481, DOI: https://doi.org/10.1007/s00026-024-00732-z. Original
   paper copyright (c) 2024 Jing Tian, Sandi Klavžar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05481.SierpinskiGeneralPosition

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Formalization Notes Witnesses for General Position and Sierpiński Product Graphs

This module provides explicit, compiling counterexamples on canonical simple-graph carriers for the
verified statement and proof discrepancies in Jing Tian and Sandi Klavžar, *General position sets,
colinear sets, and Sierpiński product graphs* (`main.tex`,
`arXiv:2404.05481`; *Ann. Combin.* 29 (2025), 837–852).

## Main declarations

All declarations live in `namespace Papers.arxiv_2404_05481`:

- `pathGraph_four_pendant_and_internal_bridge_witness`: witnesses on `pathGraph 4` showing that the
  block-graph bridge equality fails at the pendant bridge `s(0, 1)` (`deg 0 = 1`, `2 ≠ 0 + 1`)
  while holding at the internal bridge `s(1, 2)` (`deg 1 ≥ 2`, `deg 2 ≥ 2`, `2 = 1 + 1`).
- `sierpinskiProduct_top_fin_two_pathGraph_five_const_generalPositionNumber_witness`: witnesses on
  `K₂ ⊗_f P₅` with constant `f = 0` that an arbitrary linking function need not realize
  `gps(K₂, P₅) = n(K₂) · gp(P₅) = 4`, attaining only `gp = 2`.
- `sierpinskiProduct_top_fin_three_pathGraph_five_noncolinear_witness`: witnesses on `K₃ ⊗_f P₅`
  with `f = ![1, 1, 3]` that an optimal general position set `X` meeting every fiber in
  `gp(P₅) = 2` vertices can fail `f(g')`-colinearity in fiber `g` along an edge `gg'`.
- `sierpinskiProduct_top_fin_three_noncollinear_triple_witness`: witnesses on `K₃ ⊗_f K₃` with
  `f = ![0, 0, 1]` that `(0, 1), (0, 0), (1, 1)` have pairwise distances `1, 2, 2` and lie on no
  common shortest path.
- `sierpinskiProduct_top_fin_three_fin_two_gpSet_witness`: witnesses on `K₃ ⊗_f K₂` with
  `f = ![0, 0, 1]` that `{(0, 0), (0, 1), (1, 1)}` is a general position set containing all of
  `0 K₂` together with `(1, 1)`.
- `sierpinskiProduct_top_fin_two_top_fin_three_dist_witness`: witnesses on `K₂ ⊗_f K₃` with
  `f = ![0, 0]` that `dist((0, 2), (1, 1)) = 3 ≠ 2`.
- `sierpinskiProduct_top_fin_two_top_fin_three_diag_gpSet_witness`: witnesses on `K₂ ⊗_f K₃` with
  `f = Fin.castAdd 1` that a maximum general position set `R` can contain `(0, f 0)` while
  `0 K₃ ∩ R` remains nonempty.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.05481`):
- Proposition 3.3 (`\label{prop:bridge}`, lines 470–482):
  `pathGraph_four_pendant_and_internal_bridge_witness`.
- Theorem 4.2 (`\label{thm:S-bounds}`, lines 594–612, proof lines 606–607):
  `sierpinskiProduct_top_fin_two_pathGraph_five_const_generalPositionNumber_witness`,
  `sierpinskiProduct_top_fin_three_pathGraph_five_noncolinear_witness`.
- Theorem 5.1 (`\label{thm:gps}`, lines 657–670, proof line 669):
  `sierpinskiProduct_top_fin_three_noncollinear_triple_witness`,
  `sierpinskiProduct_top_fin_three_fin_two_gpSet_witness`,
  `sierpinskiProduct_top_fin_two_top_fin_three_dist_witness`.
- Theorem 5.3 (`\label{thm:gpsl}`, lines 710–734, proof line 725):
  `sierpinskiProduct_top_fin_two_top_fin_three_diag_gpSet_witness`.

## Formalization Notes

- **Proposition 3.3 (`\label{prop:bridge}`, lines 473 and 479) — statement and proof discrepancy**:
  The first sentence assumes $\deg_G(u_1) \ge 2$ and $\deg_G(u_2) \ge 2$ for the bridge
  $e = u_1 u_2$, while the second sentence asserts equality in any block graph with a bridge and
  the proof takes $e$ to be an arbitrary bridge. On `pathGraph 4`, the pendant bridge `s(0, 1)`
  has `deg 0 = 1` and gives `gp = 2 ≠ 0 + 1`, whereas the internal bridge `s(1, 2)` satisfies
  `deg 1 ≥ 2` and `deg 2 ≥ 2` and gives `gp = 2 = 1 + 1`.
- **Theorem 4.2 proof (`\label{thm:S-bounds}`, lines 606–607) — proof discrepancy**:
  Line 606 takes an arbitrary function $f \in H^G$ to obtain a general position set meeting every
  fiber in $\mathrm{gp}(H)$ vertices (on `K₂ ⊗_f P₅` with constant `f = 0`, `gp = 2 < 4`), and
  line 607 applies Lemma 4.1 along an arbitrary edge $gg' \in E(G)$ (on
  `K₃ ⊗_f P₅` with `f = ![1, 1, 3]` and `X = {(0,2), (0,4), (1,2), (1,4), (2,0), (2,2)}`, `X`
  is a general position set of size `6 = 3 · gp(P₅)`, yet fiber `0` is not `f(1)`-colinear).
- **Theorem 5.1 proof (`\label{thm:gps}`, line 669) — proof discrepancy**:
  Given $(i', x_j) \in S$ with $i \neq i'$, $f'(i') = x_p$, and $q \neq p$, the proof asserts
  that $(i, x_q), (i, x_p), (i', x_j)$ lie on a common shortest path of length $2$. In
  $K_2 \otimes_f K_3$ with $f = ![0, 0]$, $d((0, 2), (1, 1)) = 3 \neq 2$; in $K_3 \otimes_f K_3$
  and $K_3 \otimes_f K_2$ with $f = ![0, 0, 1]$, the pairwise distances among $(0, 1), (0, 0),
  (1, 1)$ are $1, 2, 2$, so no shortest path contains all three vertices.
- **Theorem 5.3 proof (`\label{thm:gpsl}`, line 725) — proof discrepancy**:
  The claim "if $(1, x_j) \in V(1 K_n) \cap R$, then $V(j K_n) \cap R = \emptyset$, $j \in [m]$"
  omits $j \neq 1$: in $K_2 \otimes_f K_3$ with $f(i) = i$, the set
  $R = \{(0, 0), (0, 2), (1, 1), (1, 2)\}$ is a maximum general position set containing $(0, f(0))$
  while meeting fiber $0$ in two vertices.
-/

@[expose] public section

namespace Papers.arxiv_2404_05481

open SimpleGraph PaperLib.SimpleGraph

/-! ### Shared private helpers -/

section Helpers

private lemma connected_top_of_nonempty {V : Type*} [Nonempty V] :
    (⊤ : SimpleGraph V).Connected where
  preconnected a b := by
    by_cases h : a = b
    · subst h; exact Reachable.refl a
    · exact Adj.reachable (by simpa using h)

private lemma dist_eq_two_of_adj_adj {V : Type*} {G : SimpleGraph V} {u w v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (huw : G.Adj u w) (hwv : G.Adj w v) :
    G.dist u v = 2 := by
  have hgt := (huw.reachable.trans hwv.reachable).one_lt_dist_of_ne_of_not_adj hne hnadj
  have hle : G.dist u v ≤ 2 := dist_le (Walk.cons huw hwv.toWalk)
  omega

private lemma isGeneralPositionSet_triple_of_dist_one_two_two {V : Type*} {G : SimpleGraph V}
    {x₁ x₂ x₃ : V} (hd₁₂ : G.dist x₁ x₂ = 1) (hd₂₃ : G.dist x₂ x₃ = 2)
    (hd₁₃ : G.dist x₁ x₃ = 2) :
    G.IsGeneralPositionSet ({x₁, x₂, x₃} : Set V) := by
  rw [isGeneralPositionSet_iff_forall_not_isGeodesicBetween]
  intro a b c ha hb hc hbet
  obtain ⟨hab, hbc, hac, -, -, hsum⟩ := isGeodesicBetween_iff_dist.mp hbet
  have hd₂₁ : G.dist x₂ x₁ = 1 := dist_comm.trans hd₁₂
  have hd₃₂ : G.dist x₃ x₂ = 2 := dist_comm.trans hd₂₃
  have hd₃₁ : G.dist x₃ x₁ = 2 := dist_comm.trans hd₁₃
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    first | exact hab rfl | exact hbc rfl | exact hac rfl | omega

private lemma isGeneralPositionSet_of_fiber_card_le_two {α β : Type*} [DecidableEq α]
    {P : SimpleGraph (α × β)} (S : Finset (α × β)) (d_same d_lo d_hi : ℕ)
    (hcard : ∀ g : α, (S.filter (·.1 = g)).card ≤ 2)
    (hsame : ∀ ⦃u v : α × β⦄, u ∈ S → v ∈ S → u ≠ v → u.1 = v.1 → P.dist u v = d_same)
    (hcross : ∀ ⦃u v : α × β⦄, u ∈ S → v ∈ S → u.1 ≠ v.1 → d_lo ≤ P.dist u v ∧ P.dist u v ≤ d_hi)
    (hgap1 : d_hi < d_same + d_lo) (hgap2 : d_hi < d_lo + d_lo) (hgap3 : d_same < d_lo + d_lo) :
    P.IsGeneralPositionSet (S : Set (α × β)) := by
  classical
  rw [isGeneralPositionSet_iff_forall_not_isGeodesicBetween]
  intro x y z hx hy hz hbet
  obtain ⟨hxy, hyz, hxz, -, -, hsum⟩ := isGeodesicBetween_iff_dist.mp hbet
  rw [Finset.mem_coe] at hx hy hz
  by_cases hxy1 : x.1 = y.1
  · by_cases hyz1 : y.1 = z.1
    · have hsub : ({x, y, z} : Finset (α × β)) ⊆ S.filter (·.1 = x.1) := fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simp [hx, hy, hz, hxy1.symm, (hxy1.trans hyz1).symm]
      have h3 : ({x, y, z} : Finset (α × β)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
      have hle := (Finset.card_le_card hsub).trans (hcard x.1); omega
    · obtain ⟨hdyz, -⟩ := hcross hy hz hyz1
      obtain ⟨-, hdxz⟩ := hcross hx hz fun h ↦ hyz1 (hxy1.symm.trans h)
      have hdxy := hsame hx hy hxy hxy1; omega
  · by_cases hyz1 : y.1 = z.1
    · obtain ⟨hdxy, -⟩ := hcross hx hy hxy1
      have hdyz := hsame hy hz hyz hyz1
      obtain ⟨-, hdxz⟩ := hcross hx hz fun h ↦ hxy1 (h.trans hyz1.symm); omega
    · obtain ⟨hdxy, -⟩ := hcross hx hy hxy1; obtain ⟨hdyz, -⟩ := hcross hy hz hyz1
      by_cases hxz1 : x.1 = z.1
      · have hdxz := hsame hx hz hxz hxz1; omega
      · obtain ⟨-, hdxz⟩ := hcross hx hz hxz1; omega

private lemma top_fin_three_sierpinski_dist_pair {W : Type*} {w₀ w₁ : W} {f : Fin 3 → W}
    (hw : w₀ ≠ w₁) (hf0 : f 0 = w₀) (hf1 : f 1 = w₀) (hf2 : f 2 = w₁) :
    let G := (⊤ : SimpleGraph (Fin 3)).sierpinskiProduct (⊤ : SimpleGraph W) f
    G.dist (0, w₁) (0, w₀) = 1 ∧ G.dist (0, w₀) (1, w₁) = 2 ∧ G.dist (0, w₁) (1, w₁) = 2 := by
  intro G
  have hd₁ : G.dist (0, w₁) (0, w₀) = 1 :=
    dist_eq_one_iff_adj.mpr
      ((sierpinskiProduct_adj_same _ _ f 0 w₁ w₀).mpr (by simpa using hw.symm))
  have hd₂ : G.dist (0, w₀) (1, w₁) = 2 := by
    refine dist_eq_two_of_adj_adj (w := (1, w₀)) (by simp) ?_ ?_ ?_
    · rw [sierpinskiProduct_adj_of_ne _ _ f (by decide)]; simp [hf0, hf1, hw.symm]
    · rw [sierpinskiProduct_adj_of_ne _ _ f (by decide)]; simp [hf0, hf1]
    · rw [sierpinskiProduct_adj_same]; simpa using hw
  have hd₃ : G.dist (0, w₁) (1, w₁) = 2 := by
    refine dist_eq_two_of_adj_adj (w := (2, w₀)) (by simp) ?_ ?_ ?_
    · rw [sierpinskiProduct_adj_of_ne _ _ f (by decide)]; simp [hf1, hw.symm]
    · rw [sierpinskiProduct_adj_of_ne _ _ f (by decide)]; simp [hf0, hf2]
    · rw [sierpinskiProduct_adj_of_ne _ _ f (by decide)]; simp [hf1, hf2]
  exact ⟨hd₁, hd₂, hd₃⟩

end Helpers

/-! ### 1. Proposition 3.3: pendant vs. internal bridge on `pathGraph 4` -/

section BridgeWitness

private lemma colinearNum_induce_pair_eq_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {a b c : V} (hac : a ≠ c) (hset : G.bridgeReachSet a b = ({a, c} : Set V)) :
    colinearNum (G.induce (G.bridgeReachSet a b)) ⟨a, G.self_mem_bridgeReachSet a b⟩ = 1 := by
  have hc_mem : c ∈ G.bridgeReachSet a b := by rw [hset]; simp
  have hnt : Nontrivial (G.bridgeReachSet a b) :=
    ⟨⟨a, G.self_mem_bridgeReachSet a b⟩, ⟨c, hc_mem⟩, fun h ↦ hac (congrArg Subtype.val h)⟩
  refine le_antisymm ?_ (one_le_colinearNum (G.induce (G.bridgeReachSet a b)) _)
  obtain ⟨S, hS, hcard⟩ :=
    exists_finset_isColinearSet_card_eq (G.induce (G.bridgeReachSet a b))
      ⟨a, G.self_mem_bridgeReachSet a b⟩
  rw [← hcard]
  refine Finset.card_le_one.mpr fun x hx y hy ↦ Subtype.ext ?_
  have eq_c : ∀ z ∈ S, z.1 = c := fun z hz ↦ by
    let v : V := z.1
    have hm : v ∈ G.bridgeReachSet a b := z.2
    rw [hset, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with ha' | hc'
    · exact (hS.notMem ((Subtype.ext ha' : z = ⟨a, G.self_mem_bridgeReachSet a b⟩) ▸ hz)).elim
    · exact hc'
  exact (eq_c x hx).trans (eq_c y hy).symm

private lemma pathGraph_four_bridge_zero_one_colinear :
    let G := pathGraph 4
    G.IsBridgeCut ({0} : Set (Fin 4)) 0 1 ∧
      colinearNum (G.induce (G.bridgeReachSet 0 1)) ⟨0, G.self_mem_bridgeReachSet 0 1⟩ = 0 ∧
      colinearNum (G.induce (G.bridgeReachSet 1 0)) ⟨1, G.self_mem_bridgeReachSet 1 0⟩ = 1 := by
  intro G
  have hT : G.IsTree := isTree_pathGraph.mpr (by decide)
  have hcut : G.IsBridgeCut ({0} : Set (Fin 4)) 0 1 := by
    refine ⟨by decide, rfl, by decide, fun u v huv hu hv ↦ ?_⟩
    rw [pathGraph_adj] at huv; rw [Set.mem_singleton_iff] at hu; subst hu
    fin_cases v <;> simp_all
  have hr01 : G.bridgeReachSet 0 1 = ({0} : Set (Fin 4)) := hcut.bridgeReachSet_eq hT.connected
  have hr10 : G.bridgeReachSet 1 0 = ({1, 2, 3} : Set (Fin 4)) := by
    rw [← hT.connected.preconnected.compl_bridgeReachSet hcut.isBridge, hr01]
    ext v; fin_cases v <;> simp
  have hcol0 : colinearNum (G.induce (G.bridgeReachSet 0 1))
      ⟨0, G.self_mem_bridgeReachSet 0 1⟩ = 0 := by
    obtain ⟨S₁, hS₁, hcard₁⟩ :=
      exists_finset_isColinearSet_card_eq (G.induce (G.bridgeReachSet 0 1)) _
    have hS₁_empty : S₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hS₁.notMem (by
      let v : Fin 4 := x.1; have hm : v ∈ G.bridgeReachSet 0 1 := x.2
      rw [hr01, Set.mem_singleton_iff] at hm
      have hx0 : x = ⟨0, G.self_mem_bridgeReachSet 0 1⟩ := Subtype.ext hm
      exact hx0 ▸ hx)
    rw [← hcard₁, hS₁_empty, Finset.card_empty]
  let e : G.induce (G.bridgeReachSet 1 0) ≃g pathGraph 3 :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨v.val - 1, by
        rw [hr10] at hv; rcases hv with rfl | rfl | rfl <;> decide⟩
      invFun := fun i ↦ ⟨⟨i.val + 1, by omega⟩, by rw [hr10]; fin_cases i <;> simp⟩
      left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (Fin.ext (by
        dsimp only; rw [hr10] at hv; rcases hv with rfl | rfl | rfl <;> decide))
      right_inv := fun i ↦ Fin.ext (by dsimp only; omega)
      map_rel_iff' := by
        rintro ⟨vx, hx⟩ ⟨vy, hy⟩; simp only [Equiv.coe_fn_mk, pathGraph_adj, induce_adj]
        rw [hr10] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide }
  have h0_leaf : (0 : Fin 3) ∈ (pathGraph 3).leaves := by
    rw [mem_leaves_iff, ← card_neighborFinset_eq_degree, show (pathGraph 3).neighborFinset 0 = {1}
      by ext v; rw [mem_neighborFinset]; fin_cases v <;> decide]; rfl
  have hT3 : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hcol1 : colinearNum (G.induce (G.bridgeReachSet 1 0))
      ⟨1, G.self_mem_bridgeReachSet 1 0⟩ = 1 := by
    rw [iso_colinearNum_eq e]
    change colinearNum (pathGraph 3) 0 = 1
    rw [isTree_colinearNum_eq_of_mem_leaves hT3 (by decide) h0_leaf,
      ← hT3.generalPositionNumber_eq_card_leaves (by decide),
      generalPositionNumber_pathGraph 3 (by decide)]
  exact ⟨hcut, hcol0, hcol1⟩

/-- Counterexample and sharpness witness on `pathGraph 4` (a finite connected block graph with
bridges): at the pendant bridge `s(0, 1)` (`degree 0 = 1`), `generalPositionNumber = 2 ≠ 0 + 1`;
at the internal bridge `s(1, 2)` (`2 ≤ degree 1`, `2 ≤ degree 2`), equality `2 = 1 + 1` holds. -/
theorem pathGraph_four_pendant_and_internal_bridge_witness :
    IsBlockGraph (pathGraph 4) ∧ (pathGraph 4).Connected ∧
      (pathGraph 4).IsBridge s((0 : Fin 4), 1) ∧ (pathGraph 4).degree 0 = 1 ∧
      (pathGraph 4).generalPositionNumber = 2 ∧
      colinearNum ((pathGraph 4).induce ((pathGraph 4).bridgeReachSet 0 1))
        ⟨0, (pathGraph 4).self_mem_bridgeReachSet 0 1⟩ = 0 ∧
      colinearNum ((pathGraph 4).induce ((pathGraph 4).bridgeReachSet 1 0))
        ⟨1, (pathGraph 4).self_mem_bridgeReachSet 1 0⟩ = 1 ∧
      (pathGraph 4).generalPositionNumber ≠
        colinearNum ((pathGraph 4).induce ((pathGraph 4).bridgeReachSet 0 1))
            ⟨0, (pathGraph 4).self_mem_bridgeReachSet 0 1⟩ +
          colinearNum ((pathGraph 4).induce ((pathGraph 4).bridgeReachSet 1 0))
            ⟨1, (pathGraph 4).self_mem_bridgeReachSet 1 0⟩ ∧
      (pathGraph 4).IsBridge s((1 : Fin 4), 2) ∧
      2 ≤ (pathGraph 4).degree 1 ∧ 2 ≤ (pathGraph 4).degree 2 ∧
      colinearNum ((pathGraph 4).induce ((pathGraph 4).bridgeReachSet 1 2))
        ⟨1, (pathGraph 4).self_mem_bridgeReachSet 1 2⟩ = 1 ∧
      colinearNum ((pathGraph 4).induce ((pathGraph 4).bridgeReachSet 2 1))
        ⟨2, (pathGraph 4).self_mem_bridgeReachSet 2 1⟩ = 1 ∧
      (pathGraph 4).generalPositionNumber =
        colinearNum ((pathGraph 4).induce ((pathGraph 4).bridgeReachSet 1 2))
            ⟨1, (pathGraph 4).self_mem_bridgeReachSet 1 2⟩ +
          colinearNum ((pathGraph 4).induce ((pathGraph 4).bridgeReachSet 2 1))
            ⟨2, (pathGraph 4).self_mem_bridgeReachSet 2 1⟩ := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph.mpr (by decide)
  have hblock : IsBlockGraph (pathGraph 4) := IsTree.isBlockGraph hT
  have hconn : (pathGraph 4).Connected := hT.connected
  have hgp : (pathGraph 4).generalPositionNumber = 2 :=
    generalPositionNumber_pathGraph 4 (by decide)
  obtain ⟨hcut01, hcol0, hcol1⟩ := pathGraph_four_bridge_zero_one_colinear
  have hcut12 : (pathGraph 4).IsBridgeCut ({0, 1} : Set (Fin 4)) 1 2 := by
    refine ⟨by decide, by simp, by simp, fun u v huv hu hv ↦ ?_⟩
    rw [pathGraph_adj] at huv; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> fin_cases v <;> simp_all
  have hbr12 : (pathGraph 4).IsBridge s((1 : Fin 4), 2) := hcut12.isBridge
  have hr12 : (pathGraph 4).bridgeReachSet 1 2 = ({1, 0} : Set (Fin 4)) := by
    rw [hcut12.bridgeReachSet_eq hconn, Set.pair_comm]
  have hr21 : (pathGraph 4).bridgeReachSet 2 1 = ({2, 3} : Set (Fin 4)) := by
    rw [← hconn.preconnected.compl_bridgeReachSet hbr12, hcut12.bridgeReachSet_eq hconn]
    ext v; fin_cases v <;> simp
  have hdeg0 : (pathGraph 4).degree 0 = 1 := by
    rw [← card_neighborFinset_eq_degree, show (pathGraph 4).neighborFinset 0 = {1} by
      ext v; rw [mem_neighborFinset]; fin_cases v <;> decide]; rfl
  have hdeg1 : 2 ≤ (pathGraph 4).degree 1 := by
    rw [← card_neighborFinset_eq_degree, ← (by decide : ({0, 2} : Finset (Fin 4)).card = 2)]
    exact Finset.card_le_card (by decide)
  have hdeg2 : 2 ≤ (pathGraph 4).degree 2 := by
    rw [← card_neighborFinset_eq_degree, ← (by decide : ({1, 3} : Finset (Fin 4)).card = 2)]
    exact Finset.card_le_card (by decide)
  exact ⟨hblock, hconn, hcut01.isBridge, hdeg0, hgp, hcol0, hcol1, by omega, hbr12, hdeg1, hdeg2,
    colinearNum_induce_pair_eq_one (by decide : (1 : Fin 4) ≠ 0) hr12,
    colinearNum_induce_pair_eq_one (by decide : (2 : Fin 4) ≠ 3) hr21,
    isBlockGraph_generalPositionNumber_eq_colinearNum_add_of_isBridge
      hconn hblock hbr12 hdeg1 hdeg2⟩

end BridgeWitness

/-! ### 2. Theorem 4.2 proof: arbitrary link and non-colinear slice -/

section ArbitraryFactorWitnesses

/-- Counterexample showing that in `K₂ ⊗_f P₅`, `sierpinskiGpNum K₂ P₅ = 2 · gp(P₅) = 4`, yet the
constant linking function `f := fun _ ↦ 0` only realizes general position number `2 < 4`. -/
theorem sierpinskiProduct_top_fin_two_pathGraph_five_const_generalPositionNumber_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : SimpleGraph (Fin 5) := pathGraph 5
    let f : Fin 2 → Fin 5 := fun _ ↦ 0
    G.Connected ∧ H.Connected ∧ H.generalPositionNumber = 2 ∧ maxColinearNum H = 2 ∧
      sierpinskiGpNum G H = Fintype.card (Fin 2) * H.generalPositionNumber ∧
      (G.sierpinskiProduct H f).generalPositionNumber = 2 ∧
      (G.sierpinskiProduct H f).generalPositionNumber <
        Fintype.card (Fin 2) * H.generalPositionNumber := by
  intro G H f
  have hG : G.Connected := connected_top_of_nonempty
  have hT : H.IsTree := isTree_pathGraph.mpr (by decide)
  have hH : H.Connected := hT.connected
  have hgp : H.generalPositionNumber = 2 := generalPositionNumber_pathGraph 5 (by decide)
  have hmax : maxColinearNum H = 2 := by
    rw [isTree_maxColinearNum_eq hT (by decide),
      ← hT.generalPositionNumber_eq_card_leaves (by decide), hgp]
  have hsierp : sierpinskiGpNum G H = Fintype.card (Fin 2) * H.generalPositionNumber :=
    (connected_sierpinskiGpNum_eq_card_mul_iff hG hH (by decide) (by simp)).mpr
      (hgp.trans hmax.symm)
  have hP_gp : (G.sierpinskiProduct H f).generalPositionNumber = 2 := by
    have hle_gp : (G.sierpinskiProduct H f).generalPositionNumber ≤ 2 := by
      obtain ⟨X, hX, hXcard⟩ :=
        (G.sierpinskiProduct H f).exists_finset_isGeneralPositionSet_card_eq
      rw [← hXcard]
      let S₀ := X.filter (·.1 = 0); let S₁ := X.filter (·.1 = 1)
      have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun p hp₀ hp₁ ↦
        absurd ((Finset.mem_filter.mp hp₀).2.symm.trans (Finset.mem_filter.mp hp₁).2) (by decide)
      have hunion : S₀ ∪ S₁ = X := by
        ext ⟨i, _⟩; simp only [Finset.mem_union, Finset.mem_filter, S₀, S₁]
        exact ⟨fun hm ↦ hm.elim And.left And.left,
          fun hm ↦ by fin_cases i <;> [exact Or.inl ⟨hm, rfl⟩; exact Or.inr ⟨hm, rfl⟩]⟩
      have hsum : X.card = S₀.card + S₁.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hfib : ∀ i : Fin 2, (X.filter (·.1 = i)).card ≤ 2 := fun i ↦ by
        have hpre := _root_.SimpleGraph.Subgraph.IsConvex.isGeneralPositionSet_preimage
          (sierpinskiFiber_isConvex G H f i) hX
        have heq_ncard : (X.filter (·.1 = i)).card =
            ((Subtype.val : (G.sierpinskiFiber H f i).verts → _) ⁻¹' (X : Set _)).ncard := by
          rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
          congr 1; ext p; simp [and_comm]
        exact heq_ncard ▸ hpre.ncard_le_generalPositionNumber.trans_eq
          ((generalPositionNumber_sierpinskiFiber G H f i).trans hgp)
      have hcross : ∀ {i j : Fin 2}, i ≠ j →
          (X.filter (·.1 = j)).Nonempty → (X.filter (·.1 = i)).card ≤ 1 := by
        intro i j hij ⟨q, hq⟩; rw [Finset.mem_filter] at hq
        refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
        rw [Finset.mem_filter] at ha hb; by_contra hab
        have hne2 : a.2 ≠ b.2 := fun h ↦ hab (Prod.ext (ha.2.trans hb.2.symm) h)
        have hbet_aux : ∀ u v : Fin 5, u.val < v.val → (i, v) ∈ X → (i, u) ∈ X → False := by
          intro u v huv hvX huX; have hP := hG.sierpinskiProduct hH f
          refine isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hX hvX huX
            (by simpa [← hq.2] using hq.1 : (j, q.2) ∈ (X : Set _))
            (isGeodesicBetween_iff_dist.mpr ⟨fun h ↦ (Fin.ne_of_lt huv).symm (Prod.mk.inj h).2,
              fun h ↦ hij (Prod.mk.inj h).1, fun h ↦ hij (Prod.mk.inj h).1, hP _ _, hP _ _, ?_⟩)
          rw [sierpinskiProduct_dist_fiber, hH.dist_sierpinskiProduct_top_fin_two f hij u q.2,
            hH.dist_sierpinskiProduct_top_fin_two f hij v q.2]
          dsimp only [H, f]; rw [dist_pathGraph, dist_pathGraph, dist_pathGraph, dist_pathGraph]
          omega
        rcases Nat.lt_trichotomy a.2.val b.2.val with hlt | heq | hgt
        · exact hbet_aux a.2 b.2 hlt (by simpa [← hb.2] using hb.1) (by simpa [← ha.2] using ha.1)
        · exact hne2 (Fin.ext heq)
        · exact hbet_aux b.2 a.2 hgt (by simpa [← ha.2] using ha.1) (by simpa [← hb.2] using hb.1)
      by_cases h0 : S₀.Nonempty
      · by_cases h1 : S₁.Nonempty
        · have h0_le : S₀.card ≤ 1 := hcross (by decide : (0 : Fin 2) ≠ 1) h1
          have h1_le : S₁.card ≤ 1 := hcross (by decide : (1 : Fin 2) ≠ 0) h0; omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.card_empty, add_zero] at hsum
          exact hsum ▸ hfib 0
      · rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.card_empty, zero_add] at hsum
        exact hsum ▸ hfib 1
    exact le_antisymm hle_gp (two_le_generalPositionNumber (G.sierpinskiProduct H f))
  exact ⟨hG, hH, hgp, hmax, hsierp, hP_gp, by rw [hP_gp, Fintype.card_fin, hgp]; decide⟩

private lemma witness2b_dist_same {u v : Fin 3 × Fin 5}
    (hu : u ∈ ({(0, 2), (0, 4), (1, 2), (1, 4), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 5)))
    (hv : v ∈ ({(0, 2), (0, 4), (1, 2), (1, 4), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 5)))
    (hne : u ≠ v) (hfst : u.1 = v.1) :
    ((⊤ : SimpleGraph (Fin 3)).sierpinskiProduct (pathGraph 5) ![1, 1, 3]).dist u v = 2 := by
  rcases u with ⟨g₁, h₁⟩; rcases v with ⟨g₂, h₂⟩; dsimp only at hfst; subst hfst
  rw [sierpinskiProduct_dist_fiber, dist_pathGraph]
  have hne2 : h₁ ≠ h₂ := fun h ↦ hne (congrArg (Prod.mk g₁) h)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hu hv
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hv with ⟨hgg, rfl⟩ | ⟨hgg, rfl⟩ | ⟨hgg, rfl⟩ | ⟨hgg, rfl⟩ |
      ⟨hgg, rfl⟩ | ⟨hgg, rfl⟩ <;>
    first | exact absurd rfl hne2 | exact absurd hgg (by decide) | decide

private lemma witness2b_dist_cross {u v : Fin 3 × Fin 5}
    (hu : u ∈ ({(0, 2), (0, 4), (1, 2), (1, 4), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 5)))
    (hv : v ∈ ({(0, 2), (0, 4), (1, 2), (1, 4), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 5)))
    (hfst : u.1 ≠ v.1) :
    3 ≤ ((⊤ : SimpleGraph (Fin 3)).sierpinskiProduct (pathGraph 5) ![1, 1, 3]).dist u v ∧
      ((⊤ : SimpleGraph (Fin 3)).sierpinskiProduct (pathGraph 5) ![1, 1, 3]).dist u v ≤ 4 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let H : SimpleGraph (Fin 5) := pathGraph 5
  let f : Fin 3 → Fin 5 := ![1, 1, 3]
  have hG : G.Connected := connected_top_of_nonempty
  have hH : H.Connected := (isTree_pathGraph.mpr (by decide)).connected
  have hP : (G.sierpinskiProduct H f).Connected := hG.sierpinskiProduct hH f
  constructor
  · obtain ⟨p, hp⟩ := (hP u v).exists_walk_length_eq_dist
    rw [← hp]
    have hpos_dist : ∀ {q : Fin 3 × Fin 5}
        (hq : q ∈ ({(0, 2), (0, 4), (1, 2), (1, 4), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 5)))
        (g : Fin 3), 1 ≤ H.dist q.2 (f g) ∧ 1 ≤ H.dist (f g) q.2 := fun {q} hq g ↦ by
      have hne : q.2 ≠ f g := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases g <;> decide
      exact ⟨(hH q.2 (f g)).pos_dist_of_ne hne, (hH (f g) q.2).pos_dist_of_ne hne.symm⟩
    rcases Nat.eq_zero_or_pos p.sierpinskiConnectCount with h0 | hpos
    · exact absurd (Walk.eq_fst_of_sierpinskiConnectCount_eq_zero h0) hfst
    · rcases Nat.even_or_odd p.sierpinskiConnectCount with hev | hodd
      · obtain ⟨g_last, -, -, -, -, hle⟩ :=
          Walk.sierpinski_length_ge_of_even_pos_connectCount p hev hpos
        obtain ⟨-, h2⟩ := hpos_dist hv g_last
        obtain ⟨m, hm⟩ := hev; omega
      · obtain ⟨-, -, hle⟩ := Walk.sierpinski_length_ge_of_odd_connectCount p hodd
        obtain ⟨h1, -⟩ := hpos_dist hu v.1
        obtain ⟨-, h2⟩ := hpos_dist hv u.1
        have h1le := Nat.succ_le_of_lt hodd.pos; omega
  · have he_mid : ∀ {p : Fin 3 × Fin 5},
        p ∈ ({(0, 2), (0, 4), (1, 2), (1, 4), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 5)) →
        (G.sierpinskiProduct H f).edist p (2, 1) ≤ 2 := fun {p} hp ↦ by
      obtain ⟨g, h⟩ := p
      by_cases hp2 : g = 2
      · subst hp2; rw [sierpinskiProduct_edist_fiber, edist_pathGraph]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
          first | exact absurd h0 (by decide) | decide
      · refine (edist_sierpinskiProduct_le_of_adj (G := G) (H := H) (f := f) hp2 h 1).trans ?_
        have hfp : f g = 1 := by fin_cases g <;> simp_all [f]
        have hep : H.edist h 3 = 1 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with h0 | h0 | h0 | h0 | h0 | h0 <;>
            rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩ <;>
            first | exact absurd rfl hp2 | simp [H, edist_pathGraph]
        rw [show f 2 = 3 from rfl, hep, hfp, edist_self, add_zero]; decide
    have hed : (G.sierpinskiProduct H f).edist u v ≤ 4 :=
      (SimpleGraph.edist_triangle.trans
        (add_le_add (he_mid hu) (edist_comm.trans_le (he_mid hv)))).trans_eq (by decide)
    rw [← (hP u v).coe_dist_eq_edist] at hed
    exact_mod_cast hed

/-- Counterexample on `K₃ ⊗_f P₅` with `f = ![1, 1, 3]`: the set
`X = {(0, 2), (0, 4), (1, 2), (1, 4), (2, 0), (2, 2)}` is a general position set attaining
`gp = 3 · gp(P₅) = 6` with two vertices in every fiber, yet the `0`-fiber slice `{2, 4}` is not
`f 1`-colinear since `2 ∈ geodesicInterval 4 1`. -/
theorem sierpinskiProduct_top_fin_three_pathGraph_five_noncolinear_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let H : SimpleGraph (Fin 5) := pathGraph 5
    let f : Fin 3 → Fin 5 := ![1, 1, 3]
    let X : Finset (Fin 3 × Fin 5) := {(0, 2), (0, 4), (1, 2), (1, 4), (2, 0), (2, 2)}
    G.Connected ∧ H.Connected ∧ G.Adj 0 1 ∧
      (G.sierpinskiProduct H f).IsGeneralPositionSet (X : Set (Fin 3 × Fin 5)) ∧
      X.card = 6 ∧
      (G.sierpinskiProduct H f).generalPositionNumber =
        Fintype.card (Fin 3) * H.generalPositionNumber ∧
      sierpinskiGpNum G H = Fintype.card (Fin 3) * H.generalPositionNumber ∧
      (∀ g : Fin 3, (X.filter (·.1 = g)).card = H.generalPositionNumber) ∧
      (2 : Fin 5) ∈ geodesicInterval H 4 (f 1) ∧
      ¬ IsColinearSet H (f 1) {h : Fin 5 | (0, h) ∈ (X : Set (Fin 3 × Fin 5))} := by
  intro G H f X
  have hG : G.Connected := connected_top_of_nonempty
  have hT : H.IsTree := isTree_pathGraph.mpr (by decide)
  have hH : H.Connected := hT.connected
  have hHgp : H.generalPositionNumber = 2 := generalPositionNumber_pathGraph 5 (by decide)
  have hcardX : X.card = 6 := by decide
  have hslice : ∀ g : Fin 3, (X.filter (·.1 = g)).card = H.generalPositionNumber := by
    rw [hHgp]; intro g; fin_cases g <;> decide
  have hX_gp : (G.sierpinskiProduct H f).IsGeneralPositionSet (X : Set (Fin 3 × Fin 5)) :=
    isGeneralPositionSet_of_fiber_card_le_two X 2 3 4
      (fun g ↦ (hslice g).trans_le (by rw [hHgp])) (fun _ _ ↦ witness2b_dist_same)
      (fun _ _ ↦ witness2b_dist_cross) (by decide) (by decide) (by decide)
  have hP_gp : (G.sierpinskiProduct H f).generalPositionNumber =
      Fintype.card (Fin 3) * H.generalPositionNumber :=
    le_antisymm (sierpinskiProduct_generalPositionNumber_le G H f)
      ((by rw [Fintype.card_fin, hHgp, hcardX] :
          Fintype.card (Fin 3) * H.generalPositionNumber = X.card) ▸
        hX_gp.card_le_generalPositionNumber)
  have hsierp : sierpinskiGpNum G H = Fintype.card (Fin 3) * H.generalPositionNumber :=
    le_antisymm (sierpinskiGpNum_le_card_mul_generalPositionNumber G H)
      (hP_gp ▸ generalPositionNumber_sierpinskiProduct_le_sierpinskiGpNum G H f)
  have h2I : (2 : Fin 5) ∈ geodesicInterval H 4 (f 1) := by
    rw [mem_geodesicInterval_iff_dist]
    exact ⟨hH 4 2, hH 2 (f 1), by rw [dist_pathGraph, dist_pathGraph, dist_pathGraph]; decide⟩
  have hnotcol : ¬ IsColinearSet H (f 1) {h : Fin 5 | (0, h) ∈ (X : Set (Fin 3 × Fin 5))} :=
    fun hcol ↦ hcol.notMem_geodesicInterval (by decide : ((0 : Fin 3), (4 : Fin 5)) ∈ X)
      (by decide : ((0 : Fin 3), (2 : Fin 5)) ∈ X) (by decide) h2I
  exact ⟨hG, hH, by decide, hX_gp, hcardX, hP_gp, hsierp, hslice, h2I, hnotcol⟩

end ArbitraryFactorWitnesses

/-! ### 3. Theorem 5.1 proof: pairwise distances and shortest-path claims -/

section CompleteProductWitnesses

/-- Witness on `K₃ ⊗_f K₃` with `f = ![0, 0, 1]`: `(0, 1)`, `(0, 0)`, `(1, 1)` have pairwise
distances `1, 2, 2`, so they form a general position set and lie on no common shortest walk. -/
theorem sierpinskiProduct_top_fin_three_noncollinear_triple_witness :
    let f : Fin 3 → Fin 3 := ![0, 0, 1]
    let G := (⊤ : SimpleGraph (Fin 3)).sierpinskiProduct (⊤ : SimpleGraph (Fin 3)) f
    G.Connected ∧ f 1 = 0 ∧
      G.dist (0, 1) (0, 0) = 1 ∧ G.dist (0, 0) (1, 1) = 2 ∧ G.dist (0, 1) (1, 1) = 2 ∧
      ¬ IsCollinearTriple G ({(0, 1), (0, 0), (1, 1)} : Set (Fin 3 × Fin 3)) ∧
      G.IsGeneralPositionSet ({(0, 1), (0, 0), (1, 1)} : Set (Fin 3 × Fin 3)) ∧
      (∀ (u v : Fin 3 × Fin 3) (p : G.Walk u v), (p.length : ℕ∞) = G.edist u v →
        ¬ ((0, 1) ∈ p.support ∧ (0, 0) ∈ p.support ∧ (1, 1) ∈ p.support)) := by
  intro f G
  have hG : G.Connected := connected_top_of_nonempty.sierpinskiProduct connected_top_of_nonempty f
  obtain ⟨hd₁, hd₂, hd₃⟩ :=
    top_fin_three_sierpinski_dist_pair (f := f) (by decide : (0 : Fin 3) ≠ 1) rfl rfl rfl
  have hgp : G.IsGeneralPositionSet ({(0, 1), (0, 0), (1, 1)} : Set (Fin 3 × Fin 3)) :=
    isGeneralPositionSet_triple_of_dist_one_two_two hd₁ hd₂ hd₃
  have hnotcol : ¬ IsCollinearTriple G ({(0, 1), (0, 0), (1, 1)} : Set (Fin 3 × Fin 3)) :=
    fun hcol ↦ isGeneralPositionSet_iff_forall_not_isCollinearTriple.mp hgp Set.Subset.rfl hcol
  have hnowalk : ∀ (u v : Fin 3 × Fin 3) (p : G.Walk u v), (p.length : ℕ∞) = G.edist u v →
      ¬ ((0, 1) ∈ p.support ∧ (0, 0) ∈ p.support ∧ (1, 1) ∈ p.support) := by
    intro u v p hp ⟨h1, h2, h3⟩
    have hsub : ({((0 : Fin 3), (1 : Fin 3)), (0, 0), (1, 1)} : Set (Fin 3 × Fin 3)) ⊆
        {x : Fin 3 × Fin 3 | x ∈ p.support ∧ x ∈ ({(0, 1), (0, 0), (1, 1)} : Set _)} := by
      rintro w (rfl | rfl | rfl) <;> [exact ⟨h1, by simp⟩; exact ⟨h2, by simp⟩; exact ⟨h3, by simp⟩]
    have h3enc : (3 : ℕ∞) ≤
        {x : Fin 3 × Fin 3 | x ∈ p.support ∧ x ∈ ({(0, 1), (0, 0), (1, 1)} : Set _)}.encard := by
      rw [← Set.encard_eq_three.mpr ⟨((0 : Fin 3), (1 : Fin 3)), (0, 0), (1, 1),
        by decide, by decide, by decide, rfl⟩]
      exact Set.encard_le_encard hsub
    exact absurd (h3enc.trans ((isGeneralPositionSet_iff_encard_le_two.mp hgp) p hp)) (by decide)
  exact ⟨hG, rfl, hd₁, hd₂, hd₃, hnotcol, hgp, hnowalk⟩

/-- Witness on `K₃ ⊗_f K₂` with `f = ![0, 0, 1]`: `S = {(0, 0), (0, 1), (1, 1)}` is a general
position set containing all vertices of fiber `0` together with `(1, 1)`. -/
theorem sierpinskiProduct_top_fin_three_fin_two_gpSet_witness :
    let f : Fin 3 → Fin 2 := ![0, 0, 1]
    let G := (⊤ : SimpleGraph (Fin 3)).sierpinskiProduct (⊤ : SimpleGraph (Fin 2)) f
    let S : Finset (Fin 3 × Fin 2) := {(0, 0), (0, 1), (1, 1)}
    G.Connected ∧
      G.dist (0, 1) (0, 0) = 1 ∧ G.dist (0, 0) (1, 1) = 2 ∧ G.dist (0, 1) (1, 1) = 2 ∧
      G.IsGeneralPositionSet (S : Set (Fin 3 × Fin 2)) ∧
      (∀ h : Fin 2, ((0 : Fin 3), h) ∈ S) ∧ ((1 : Fin 3), (1 : Fin 2)) ∈ S ∧ S.card = 3 := by
  intro f G S
  have hG : G.Connected := connected_top_of_nonempty.sierpinskiProduct connected_top_of_nonempty f
  obtain ⟨hd₁, hd₂, hd₃⟩ :=
    top_fin_three_sierpinski_dist_pair (f := f) (by decide : (0 : Fin 2) ≠ 1) rfl rfl rfl
  have hset : (S : Set (Fin 3 × Fin 2)) = {((0 : Fin 3), (1 : Fin 2)), (0, 0), (1, 1)} := by
    ext p; simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]; tauto
  exact ⟨hG, hd₁, hd₂, hd₃, hset ▸ isGeneralPositionSet_triple_of_dist_one_two_two hd₁ hd₂ hd₃,
    fun h ↦ by fin_cases h <;> decide, by decide, by decide⟩

/-- Witness on `K₂ ⊗_f K₃` with `f = ![0, 0]`: `(0, 2)` and `(1, 1)` lie at distance `3 ≠ 2`. -/
theorem sierpinskiProduct_top_fin_two_top_fin_three_dist_witness :
    let f : Fin 2 → Fin 3 := ![0, 0]
    let G := (⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (⊤ : SimpleGraph (Fin 3)) f
    G.Connected ∧ (1 : Fin 3) ≠ f 0 ∧ (2 : Fin 3) ≠ f 1 ∧
      G.dist (0, 2) (0, 0) = 1 ∧ G.dist (0, 0) (1, 1) = 2 ∧ G.dist (0, 2) (1, 1) = 3 ∧
      G.dist (0, 2) (1, 1) ≠ 2 := by
  intro f G
  have hH : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top_of_nonempty
  have hG : G.Connected := connected_top_of_nonempty.sierpinskiProduct hH f
  have hd₁ : G.dist (0, 2) (0, 0) = 1 :=
    dist_eq_one_iff_adj.mpr ((sierpinskiProduct_adj_same _ _ f 0 2 0).mpr (by decide))
  have hd₂ : G.dist (0, 0) (1, 1) = 2 := by
    rw [show G = (⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (⊤ : SimpleGraph (Fin 3)) f from rfl,
      hH.dist_sierpinskiProduct_top_fin_two f (by decide : (0 : Fin 2) ≠ 1),
      show f 1 = 0 from rfl, show f 0 = 0 from rfl, dist_self,
      dist_eq_one_iff_adj.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)]
  have hd₃ : G.dist (0, 2) (1, 1) = 3 := by
    rw [show G = (⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (⊤ : SimpleGraph (Fin 3)) f from rfl,
      hH.dist_sierpinskiProduct_top_fin_two f (by decide : (0 : Fin 2) ≠ 1),
      show f 1 = 0 from rfl, show f 0 = 0 from rfl,
      dist_eq_one_iff_adj.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 2 0),
      dist_eq_one_iff_adj.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)]
  exact ⟨hG, by decide, by decide, hd₁, hd₂, hd₃, by omega⟩

end CompleteProductWitnesses

/-! ### 4. Theorem 5.3 proof: fiber intersection when `j = 0` -/

section LowerCompleteWitness

/-- Witness on `K₂ ⊗_f K₃` with `f = Fin.castAdd 1`: `R = {(0, 0), (0, 2), (1, 1), (1, 2)}` is a
maximum general position set (`card = 4 = generalPositionNumber`) containing `(0, f 0)` while
meeting fiber `0` nontrivially (including `(0, 2)`). -/
theorem sierpinskiProduct_top_fin_two_top_fin_three_diag_gpSet_witness :
    let f : Fin 2 → Fin 3 := Fin.castAdd 1
    let G := (⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (⊤ : SimpleGraph (Fin 3)) f
    let R : Finset (Fin 2 × Fin 3) := {(0, 0), (0, 2), (1, 1), (1, 2)}
    G.Connected ∧ G.IsGeneralPositionSet (R : Set (Fin 2 × Fin 3)) ∧
      R.card = 4 ∧ R.card = G.generalPositionNumber ∧
      ((0 : Fin 2), f 0) ∈ R ∧ ((0 : Fin 2), (2 : Fin 3)) ∈ R ∧
      (R.filter fun p ↦ p.1 = 0).Nonempty := by
  intro f G R
  have hH : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top_of_nonempty
  have hG : G.Connected := connected_top_of_nonempty.sierpinskiProduct hH f
  have hdist_same : ∀ {u v : Fin 2 × Fin 3},
      u ∈ R → v ∈ R → u ≠ v → u.1 = v.1 → G.dist u v = 1 := by
    rintro ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ _ _ hne hfst
    subst hfst
    have hne2 : h₁ ≠ h₂ := fun h ↦ hne (congrArg (Prod.mk g₁) h)
    rw [show G = (⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (⊤ : SimpleGraph (Fin 3)) f from rfl,
      sierpinskiProduct_dist_fiber]
    exact dist_eq_one_iff_adj.mpr (by simpa using hne2)
  have hdist_cross : ∀ {u v : Fin 2 × Fin 3},
      u ∈ R → v ∈ R → u.1 ≠ v.1 → 3 ≤ G.dist u v ∧ G.dist u v ≤ 3 := by
    intro u v hu hv hfst
    have hcross01 : ∀ {h y : Fin 3}, ((0 : Fin 2), h) ∈ R → ((1 : Fin 2), y) ∈ R →
        G.dist (0, h) (1, y) = 3 := by
      intro h y hh hy
      rw [show G = (⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (⊤ : SimpleGraph (Fin 3)) f from rfl,
        hH.dist_sierpinskiProduct_top_fin_two f (by decide : (0 : Fin 2) ≠ 1)]
      have hne1 : h ≠ f 1 := by
        rw [show f 1 = 1 from rfl]; fin_cases h <;> simp_all [R]
      have hne0 : f 0 ≠ y := by
        rw [show f 0 = 0 from rfl]; fin_cases y <;> simp_all [R]
      rw [dist_eq_one_iff_adj.mpr (by simpa using hne1 : (⊤ : SimpleGraph (Fin 3)).Adj h (f 1)),
        dist_eq_one_iff_adj.mpr (by simpa using hne0 : (⊤ : SimpleGraph (Fin 3)).Adj (f 0) y)]
    rcases u with ⟨g₁, h₁⟩; rcases v with ⟨g₂, h₂⟩
    have heq : G.dist (g₁, h₁) (g₂, h₂) = 3 := by
      fin_cases g₁ <;> fin_cases g₂ <;>
        [exact absurd rfl hfst; exact hcross01 hu hv;
         exact dist_comm.trans (hcross01 hv hu); exact absurd rfl hfst]
    exact ⟨heq.ge, heq.le⟩
  have hR_gp : G.IsGeneralPositionSet (R : Set (Fin 2 × Fin 3)) :=
    isGeneralPositionSet_of_fiber_card_le_two R 1 3 3
      (fun g ↦ by dsimp only [R]; fin_cases g <;> decide)
      (fun _ _ ↦ hdist_same) (fun _ _ ↦ hdist_cross) (by decide) (by decide) (by decide)
  have hgp_eq : R.card = G.generalPositionNumber := by
    refine le_antisymm hR_gp.card_le_generalPositionNumber ?_
    have hmax_col : maxColinearNum (⊤ : SimpleGraph (Fin 3)) ≤ 2 :=
      csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨u, rfl⟩
        obtain ⟨T, hT, hTcard⟩ := exists_finset_isColinearSet_card_eq (⊤ : SimpleGraph (Fin 3)) u
        have hsub : T ⊆ Finset.univ.erase u := fun v hv ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hT.notMem (h ▸ hv), Finset.mem_univ v⟩
        exact hTcard ▸ (Finset.card_le_card hsub).trans_eq (by simp))
    have hsierp := connected_sierpinskiGpNum_top_fin_two hH (by simp)
    have hle := generalPositionNumber_sierpinskiProduct_le_sierpinskiGpNum
      (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) f
    have hc : R.card = 4 := by decide
    dsimp only [G]; omega
  exact ⟨hG, hR_gp, by decide, hgp_eq, by decide, by decide, ⟨(0, 0), by decide⟩⟩

end LowerCompleteWitness

end Papers.arxiv_2404_05481
