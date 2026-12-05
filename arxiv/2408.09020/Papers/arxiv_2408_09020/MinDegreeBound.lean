/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camino Balbuena, Peter Dankelmann, "On the
   Edge-Connectivity of the Square of a Graph", arXiv:2408.09020,
   https://arxiv.org/abs/2408.09020. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09020.CliqueSeq

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimum-Degree Condition for Maximal Edge-Connectivity of `G²` (`arXiv:2408.09020`, Section 3)

Formalization of Section 3
of Camino Balbuena and Peter Dankelmann, *"On the Edge-Connectivity of the Square of a Graph"*
(`arXiv:2408.09020`, `main.tex` L200–324):

1. **Floor-arithmetic equivalences**: `Int.floor (((n : ℝ) + 2) / 4) ≤ δ ↔ n ≤ 4 * δ + 1`.
2. **Minimum-cut structure (Claims 1–3) and Main Theorem**: every finite connected graph `G` of
   order `n` with `δ(G) ≥ ⌊(n + 2) / 4⌋` has maximally edge-connected square `G²`.
3. **Sharpness family `G_n` (`n ≥ 10`)**: `sharpMinDegreeSeq`, `sharpMinDegreeGraph`, order `n`,
   connectedness, `δ(G_n) = ⌊(n + 2) / 4⌋ - 1`, `δ(G_n²) = ⌊n / 2⌋ - 1`, and
   `λ(G_n²) = δ(G_n²) - 1`.

## Source correspondence

`main.tex` (`arXiv:2408.09020`):
* Section 3: imported from `Defs.lean`.
* Section 3: `minDegree_cut_claim1`,
  `minDegree_cut_claim2`, `minDegree_cut_claim3`, `theo_minDegree_square_maxEdgeConnected`,
  `theo_minDegree_square_maxEdgeConnected_nat`, `theo_minDegree_square_edgeConnectivity`.
* Section 3 (`G_n`, `main.tex` L307–323): `sharpMinDegreeSeq`, `sharpMinDegreeGraph`,
  `sharpMinDegreeGraph_card`, `sharpMinDegreeGraph_connected`, `sharpMinDegreeGraph_minDegree`,
  `sharpMinDegreeGraph_square_minDegree`, `sharpMinDegreeGraph_square_edgeConnectivity`,
  `sharpMinDegreeGraph_square_not_isMaximallyEdgeConnected`.

## Formalization Notes

None. (The proof uses the minimal-cut version of Hamidoune's lemma from `Defs.lean`.)
-/

public section

namespace Papers.arxiv_2408_09020

open Finset

/-! ### 1. Floor-Arithmetic Equivalences -/

section FloorHelpers

/-- For every natural number `n`, `⌊(n + 2) / 4⌋ = (n + 2) / 4`. -/
theorem floor_add_two_div_four_eq_nat (n : ℕ) :
    Int.floor (((n : ℝ) + 2) / 4) = (((n + 2) / 4 : ℕ) : ℤ) := by
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · have hmul : 4 * ((n + 2) / 4) ≤ n + 2 := Nat.mul_div_le (n + 2) 4
    have hreal : (4 : ℝ) * (((n + 2) / 4 : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hmul
    rw [Int.cast_natCast]
    linarith
  · have hlt : n + 2 < 4 * ((n + 2) / 4 + 1) := by omega
    have hreal : (n : ℝ) + 2 < 4 * ((((n + 2) / 4 : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    rw [Int.cast_natCast]
    linarith

private lemma nat_add_two_div_four_le_iff (n δ : ℕ) : (n + 2) / 4 ≤ δ ↔ n ≤ 4 * δ + 1 := by
  omega

/-- Equivalence between the paper's floor hypothesis `⌊(n + 2) / 4⌋ ≤ δ` and `n ≤ 4 * δ + 1`. -/
theorem floor_add_two_div_four_le_iff (n δ : ℕ) :
    Int.floor (((n : ℝ) + 2) / 4) ≤ (δ : ℤ) ↔ n ≤ 4 * δ + 1 := by
  rw [floor_add_two_div_four_eq_nat]
  exact_mod_cast nat_add_two_div_four_le_iff n δ

/-- Real-coerced variant `(⌊(n + 2) / 4⌋ : ℝ) ≤ δ ↔ n ≤ 4 * δ + 1`. -/
theorem floor_add_two_div_four_real_le_iff (n δ : ℕ) :
    (Int.floor (((n : ℝ) + 2) / 4) : ℝ) ≤ (δ : ℝ) ↔ n ≤ 4 * δ + 1 := by
  rw [← floor_add_two_div_four_le_iff]
  exact Int.cast_le

end FloorHelpers

/-! ### 2. Claims 1–3 and Main Theorem (`theo:mindegree-condition-for-G2-max-edge-conn`) -/

section MainTheorem

variable {V : Type*}

private lemma exists_boundaryIncident_left_dist_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {W : Finset V} {z y : V}
    (hz : z ∈ W) (hy : y ∉ W) (r : G.Walk z y) :
    ∃ a ∈ boundaryIncident (G.edgeBoundaryFinset W) W, G.dist z a < r.length := by
  induction r with
  | nil => exact absurd hz hy
  | @cons z w y hzw r' ih =>
    by_cases hw : w ∈ W
    · obtain ⟨a, ha, hdist⟩ := ih hw hy
      refine ⟨a, ha, ?_⟩
      have htri : G.dist z a ≤ G.dist z w + G.dist w a := hconn.dist_triangle
      have h1 : G.dist z w ≤ 1 := by simpa using SimpleGraph.dist_le hzw.toWalk
      change G.dist z a < r'.length + 1
      omega
    · refine ⟨z, mem_boundaryIncident_left_iff.mpr ⟨hz, w, ?_⟩, ?_⟩
      · exact Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hzw, hw⟩
      · simp

private lemma exists_boundaryIncident_right_dist_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {W : Finset V} {x v : V}
    (hx : x ∈ W) (hv : v ∉ W) (q : G.Walk x v) :
    ∃ b ∈ boundaryIncident (G.edgeBoundaryFinset W) Wᶜ, G.dist b v < q.length := by
  have hv' : v ∈ Wᶜ := Finset.mem_compl.mpr hv
  have hx' : x ∉ Wᶜ := fun h ↦ absurd hx (Finset.mem_compl.mp h)
  obtain ⟨b, hb, hdist⟩ := exists_boundaryIncident_left_dist_lt hconn hv' hx' q.reverse
  rw [SimpleGraph.edgeBoundaryFinset_compl] at hb
  rw [SimpleGraph.dist_comm, SimpleGraph.Walk.length_reverse] at hdist
  exact ⟨b, hb, hdist⟩

/-- **Claim 1** (`main.tex` L235–246): if `G` is connected, `H = G²` is not maximally
edge-connected, `n ≤ 4 * δ(G) + 1`, and `S` is a cut of size `< δ(G²)`, then
`|S| ≤ 2 * δ(G) - 2`. -/
theorem minDegree_cut_claim1 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel (G.graphPower 2).Adj] (hconn : G.Connected)
    (hnot : ¬ (G.graphPower 2).IsMaximallyEdgeConnected)
    (hcard : Fintype.card V ≤ 4 * G.minDegree + 1) {S : Finset (Sym2 V)}
    (hS : S.card < (G.graphPower 2).minDegree) :
    S.card ≤ 2 * G.minDegree - 2 := by
  have hnt : Nontrivial V := SimpleGraph.IsMaximallyEdgeConnected.nontrivial_of_not hnot
  have hpos : 1 ≤ G.minDegree := minDegree_pos_of_connected_nontrivial hconn
  by_contra hgt
  have hge : 2 * G.minDegree - 1 ≤ S.card := by omega
  have hle_deg : 2 * G.minDegree ≤ (G.graphPower 2).minDegree := by omega
  have hchart : Fintype.card V ≤ 2 * (G.graphPower 2).minDegree + 1 := by omega
  exact hnot (theo_chartrand hchart)

private lemma minDegree_cut_claim2_left [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] (hconn : G.Connected)
    {W : Finset V} {S : Finset (Sym2 V)} (hW : W.Nonempty) (hWc : Wᶜ.Nonempty)
    (hSeq : S = (G.graphPower 2).edgeBoundaryFinset W)
    (hv₂ : ∃ v₂ ∈ Wᶜ, ∀ e ∈ S, v₂ ∉ e) (hS_le : S.card ≤ 2 * G.minDegree - 2)
    {u : V} (hu : u ∈ boundaryIncident (G.edgeBoundaryFinset W) W) :
    (G.closedNeighborFinset u ∩ W).card = 1 ∨
      (G.closedNeighborFinset u ∩ Wᶜ).card = 1 := by
  classical
  have huW : u ∈ W := (boundaryIncident_subset _ _) hu
  have hge1_left : 1 ≤ (G.closedNeighborFinset u ∩ W).card :=
    Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_closedNeighborFinset G u u).mpr (Or.inl rfl), huW⟩⟩
  have hge1_right : 1 ≤ (G.closedNeighborFinset u ∩ Wᶜ).card := by
    obtain ⟨_, w, hw⟩ := mem_boundaryIncident_left_iff.mp hu
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
    exact Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_closedNeighborFinset G u w).mpr (Or.inr hw.1),
        Finset.mem_compl.mpr hw.2⟩⟩
  by_contra hboth
  push Not at hboth
  have ha : 2 ≤ (G.closedNeighborFinset u ∩ W).card := by omega
  have hb : 2 ≤ (G.closedNeighborFinset u ∩ Wᶜ).card := by omega
  obtain ⟨a', ha'⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' hb
  have hdeg_sum := card_closedNeighborFinset_inter_add_compl G u W
  have hdeg_min : G.minDegree ≤ G.degree u := G.minDegree_le_degree u
  let Su := S.filter fun e ↦ ∀ x ∈ e, x ∈ G.closedNeighborFinset u
  have hSu_card : Su.card =
      (G.closedNeighborFinset u ∩ W).card * (G.closedNeighborFinset u ∩ Wᶜ).card := by
    dsimp only [Su]
    rw [hSeq]
    exact card_square_edgeBoundaryFinset_filter_closedNeighbor G u W
  have hmul_ge : 2 * G.minDegree - 2 ≤ Su.card := by
    rw [hSu_card, ha', hb']
    have hab : G.minDegree + 1 ≤ a' + 2 + (b' + 2) := by omega
    have hcalc : (a' + 2) * (b' + 2) = a' * b' + 2 * a' + 2 * b' + 4 := by ring
    omega
  have hSu_eq : Su = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hS_in_N : ∀ e ∈ S, ∀ z ∈ e, z ∈ G.closedNeighborFinset u := by
    intro e he z hz
    rw [← hSu_eq] at he
    exact (Finset.mem_filter.mp he).2 z hz
  let B' := boundaryIncident (G.edgeBoundaryFinset W) Wᶜ
  have hB'_sub : B' ⊆ G.neighborFinset u := by
    intro w hw
    obtain ⟨hwWc, e, he, hwe⟩ := mem_boundaryIncident.mp hw
    have heS : e ∈ S := hSeq ▸ edgeBoundaryFinset_subset_square G W he
    have hwN : w ∈ G.closedNeighborFinset u := hS_in_N e heS w hwe
    rw [SimpleGraph.mem_closedNeighborFinset] at hwN
    rcases hwN with rfl | huw
    · exact absurd huW (Finset.mem_compl.mp hwWc)
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr huw
  have hB'_ne : B'.Nonempty := boundaryIncident_right_nonempty hconn hW hWc
  obtain ⟨v₂, hv₂Wc, hint₂⟩ := hv₂
  obtain ⟨w, hwB', hwmin⟩ := Finset.exists_min_image B' (fun b ↦ G.dist b v₂) hB'_ne
  have hw_ne_v₂ : w ≠ v₂ := by
    intro hweq
    subst hweq
    obtain ⟨_, e, he, hwe⟩ := mem_boundaryIncident.mp hwB'
    exact hint₂ e (hSeq ▸ edgeBoundaryFinset_subset_square G W he) hwe
  have hdist_ne : G.dist w v₂ ≠ 0 :=
    SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hw_ne_v₂, hconn w v₂⟩
  obtain ⟨q, hqlen⟩ := SimpleGraph.exists_walk_of_dist_ne_zero hdist_ne
  cases q with
  | nil => exact absurd rfl hw_ne_v₂
  | @cons _ x _ hwx q' =>
    have hq'_lt : q'.length < G.dist w v₂ := by
      rw [← hqlen]
      simp
    have hx_not_W : x ∉ W := by
      intro hxW
      obtain ⟨b, hbB', hb_lt⟩ :=
        exists_boundaryIncident_right_dist_lt hconn hxW (Finset.mem_compl.mp hv₂Wc) q'
      have hwb := hwmin b hbB'
      omega
    have hx_not_N : x ∉ G.closedNeighborFinset u := by
      intro hxN
      rw [SimpleGraph.mem_closedNeighborFinset] at hxN
      rcases hxN with rfl | hux
      · exact hx_not_W huW
      · have hxB' : x ∈ B' := mem_boundaryIncident_right_iff.mpr
          ⟨hx_not_W, u, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hux.symm, huW⟩⟩
        have hwx_le := hwmin x hxB'
        have hx_le : G.dist x v₂ ≤ q'.length := SimpleGraph.dist_le q'
        omega
    have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset _ _ _).mp (hB'_sub hwB')
    have hne_ux : u ≠ x := fun h ↦ hx_not_W (h ▸ huW)
    have hux_H : (G.graphPower 2).Adj u x :=
      graphPower_two_adj_iff.mpr ⟨hne_ux, Or.inr ⟨w, huw, hwx⟩⟩
    have he_S : s(u, x) ∈ S := by
      rw [hSeq]
      exact SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hux_H, Or.inl ⟨huW, hx_not_W⟩⟩
    exact hx_not_N (hS_in_N s(u, x) he_S x (Sym2.mem_mk_right u x))

/-- **Claim 2** (`main.tex` L248–272): for every `u ∈ A' ∪ B'`, either `|N_G[u] ∩ V₁| = 1` or
`|N_G[u] ∩ V₁ᶜ| = 1`. -/
theorem minDegree_cut_claim2 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] (hconn : G.Connected)
    {V₁ : Finset V} {S : Finset (Sym2 V)} (hV₁ : V₁.Nonempty) (hV₁c : V₁ᶜ.Nonempty)
    (hSeq : S = (G.graphPower 2).edgeBoundaryFinset V₁)
    (hv₁ : ∃ v₁ ∈ V₁, ∀ e ∈ S, v₁ ∉ e) (hv₂ : ∃ v₂ ∈ V₁ᶜ, ∀ e ∈ S, v₂ ∉ e)
    (hS_le : S.card ≤ 2 * G.minDegree - 2)
    {u : V}
    (hu : u ∈ boundaryIncident (G.edgeBoundaryFinset V₁) V₁ ∪
      boundaryIncident (G.edgeBoundaryFinset V₁) V₁ᶜ) :
    (G.closedNeighborFinset u ∩ V₁).card = 1 ∨
      (G.closedNeighborFinset u ∩ V₁ᶜ).card = 1 := by
  rcases Finset.mem_union.mp hu with huA | huB
  · exact minDegree_cut_claim2_left hconn hV₁ hV₁c hSeq hv₂ hS_le huA
  · have hSeqc : S = (G.graphPower 2).edgeBoundaryFinset V₁ᶜ := by
      rw [SimpleGraph.edgeBoundaryFinset_compl, hSeq]
    have hV₁cc : (V₁ᶜ)ᶜ.Nonempty := by simpa using hV₁
    have hv₁' : ∃ v₁ ∈ (V₁ᶜ)ᶜ, ∀ e ∈ S, v₁ ∉ e := by simpa using hv₁
    have huB' : u ∈ boundaryIncident (G.edgeBoundaryFinset V₁ᶜ) V₁ᶜ := by
      simpa [SimpleGraph.edgeBoundaryFinset_compl] using huB
    have hres := minDegree_cut_claim2_left hconn hV₁c hV₁cc hSeqc hv₁' hS_le huB'
    simpa [or_comm] using hres

private lemma minDegree_cut_claim3_left [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] (hconn : G.Connected)
    {W : Finset V} {S : Finset (Sym2 V)} (hW : W.Nonempty) (hWc : Wᶜ.Nonempty)
    (hSeq : S = (G.graphPower 2).edgeBoundaryFinset W)
    (hv₁ : ∃ v₁ ∈ W, ∀ e ∈ S, v₁ ∉ e) (hv₂ : ∃ v₂ ∈ Wᶜ, ∀ e ∈ S, v₂ ∉ e)
    (hS_le : S.card ≤ 2 * G.minDegree - 2) :
    ∃ u ∈ boundaryIncident (G.edgeBoundaryFinset W) W,
      (G.closedNeighborFinset u ∩ Wᶜ).card = 1 := by
  let A' := boundaryIncident (G.edgeBoundaryFinset W) W
  have hA'_ne : A'.Nonempty := boundaryIncident_left_nonempty hconn hW hWc
  obtain ⟨v₁, hv₁W, hint₁⟩ := hv₁
  obtain ⟨u, huA', humin⟩ := Finset.exists_min_image A' (fun a ↦ G.dist v₁ a) hA'_ne
  have hv₁_ne_u : v₁ ≠ u := by
    rintro rfl
    obtain ⟨_, e, he, hve⟩ := mem_boundaryIncident.mp huA'
    exact hint₁ e (hSeq ▸ edgeBoundaryFinset_subset_square G W he) hve
  have hdist_ne : G.dist v₁ u ≠ 0 :=
    SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mpr ⟨hv₁_ne_u, hconn v₁ u⟩
  obtain ⟨p, hplen⟩ := SimpleGraph.exists_walk_of_dist_ne_zero hdist_ne
  obtain ⟨q, hqlen⟩ : ∃ q : G.Walk u v₁, q.length = G.dist v₁ u :=
    ⟨p.reverse, (SimpleGraph.Walk.length_reverse p).trans hplen⟩
  cases q with
  | nil => exact absurd rfl hv₁_ne_u
  | @cons _ y _ huy q' =>
    have hq'_len : q'.length < G.dist v₁ u := by
      rw [← hqlen]
      simp
    have hyW : y ∈ W := by
      by_contra hyW
      obtain ⟨a, haA', ha_lt⟩ :=
        exists_boundaryIncident_left_dist_lt hconn hv₁W hyW q'.reverse
      rw [SimpleGraph.Walk.length_reverse] at ha_lt
      have hum := humin a haA'
      omega
    have huW : u ∈ W := (boundaryIncident_subset _ _) huA'
    have h2 : 2 ≤ (G.closedNeighborFinset u ∩ W).card := by
      have hsub : ({u, y} : Finset V) ⊆ G.closedNeighborFinset u ∩ W := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzu | hzy
        · rw [hzu]
          exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_closedNeighborFinset G u u).mpr (Or.inl rfl), huW⟩
        · rw [hzy]
          exact Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_closedNeighborFinset G u y).mpr (Or.inr huy), hyW⟩
      have hpair : ({u, y} : Finset V).card = 2 := Finset.card_pair huy.ne
      exact hpair ▸ Finset.card_le_card hsub
    have hcl2 := minDegree_cut_claim2 hconn hW hWc hSeq ⟨v₁, hv₁W, hint₁⟩ hv₂ hS_le
      (Finset.mem_union_left _ huA')
    rcases hcl2 with h1 | h1
    · omega
    · exact ⟨u, huA', h1⟩

/-- **Claim 3** (`main.tex` L273–282): there exist `u ∈ A'` with `|N_G[u] ∩ V₁ᶜ| = 1` and
`v ∈ B'` with `|N_G[v] ∩ V₁| = 1`. -/
theorem minDegree_cut_claim3 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] (hconn : G.Connected)
    {V₁ : Finset V} {S : Finset (Sym2 V)} (hV₁ : V₁.Nonempty) (hV₁c : V₁ᶜ.Nonempty)
    (hSeq : S = (G.graphPower 2).edgeBoundaryFinset V₁)
    (hv₁ : ∃ v₁ ∈ V₁, ∀ e ∈ S, v₁ ∉ e) (hv₂ : ∃ v₂ ∈ V₁ᶜ, ∀ e ∈ S, v₂ ∉ e)
    (hS_le : S.card ≤ 2 * G.minDegree - 2) :
    (∃ u ∈ boundaryIncident (G.edgeBoundaryFinset V₁) V₁,
      (G.closedNeighborFinset u ∩ V₁ᶜ).card = 1) ∧
    (∃ v ∈ boundaryIncident (G.edgeBoundaryFinset V₁) V₁ᶜ,
      (G.closedNeighborFinset v ∩ V₁).card = 1) := by
  refine ⟨minDegree_cut_claim3_left hconn hV₁ hV₁c hSeq hv₁ hv₂ hS_le, ?_⟩
  have hSeqc : S = (G.graphPower 2).edgeBoundaryFinset V₁ᶜ := by
    rw [SimpleGraph.edgeBoundaryFinset_compl, hSeq]
  have hV₁cc : (V₁ᶜ)ᶜ.Nonempty := by simpa using hV₁
  have hv₁' : ∃ v₁ ∈ (V₁ᶜ)ᶜ, ∀ e ∈ S, v₁ ∉ e := by simpa using hv₁
  obtain ⟨v, hv, hcard⟩ := minDegree_cut_claim3_left hconn hV₁c hV₁cc hSeqc hv₂ hv₁' hS_le
  refine ⟨v, ?_, ?_⟩
  · simpa [SimpleGraph.edgeBoundaryFinset_compl] using hv
  · simpa using hcard

/-- **Theorem (`\label{theo:mindegree-condition-for-G2-max-edge-conn}`, cardinal form)**:
if `G` is finite connected and `n ≤ 4 * δ(G) + 1`, then `G²` is maximally edge-connected. -/
theorem theo_minDegree_square_maxEdgeConnected_of_card_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] (hconn : G.Connected)
    (hcard : Fintype.card V ≤ 4 * G.minDegree + 1) :
    (G.graphPower 2).IsMaximallyEdgeConnected := by
  classical
  by_contra hnot
  obtain ⟨V₁, S, hnt, hV₁, hV₁c, hSeq, _, _, _, hlt, _, hv₁, hv₂⟩ :=
    exists_square_minCut_decomp hconn hnot
  have hpos : 1 ≤ G.minDegree := minDegree_pos_of_connected_nontrivial hconn
  have hS_le : S.card ≤ 2 * G.minDegree - 2 :=
    minDegree_cut_claim1 hconn hnot hcard hlt
  obtain ⟨⟨u, huA', hu_card1⟩, ⟨v, hvB', hv_card1⟩⟩ :=
    minDegree_cut_claim3 hconn hV₁ hV₁c hSeq hv₁ hv₂ hS_le
  have huV₁ : u ∈ V₁ := (boundaryIncident_subset _ _) huA'
  have hvV₁c : v ∈ V₁ᶜ := (boundaryIncident_subset _ _) hvB'
  obtain ⟨uStar, huStar_eq⟩ := Finset.card_eq_one.mp hu_card1
  obtain ⟨vStar, hvStar_eq⟩ := Finset.card_eq_one.mp hv_card1
  have huStar_mem : uStar ∈ G.closedNeighborFinset u ∩ V₁ᶜ :=
    huStar_eq ▸ Finset.mem_singleton_self uStar
  have hvStar_mem : vStar ∈ G.closedNeighborFinset v ∩ V₁ :=
    hvStar_eq ▸ Finset.mem_singleton_self vStar
  have huStar_N : uStar ∈ G.closedNeighborFinset u := (Finset.mem_inter.mp huStar_mem).1
  have huStar_not_V₁ : uStar ∉ V₁ :=
    Finset.mem_compl.mp (Finset.mem_inter.mp huStar_mem).2
  have hvStar_N : vStar ∈ G.closedNeighborFinset v := (Finset.mem_inter.mp hvStar_mem).1
  have hvStar_V₁ : vStar ∈ V₁ := (Finset.mem_inter.mp hvStar_mem).2
  let E_u : Finset (Sym2 V) := (G.closedNeighborFinset u ∩ V₁).image fun x ↦ s(x, uStar)
  let E_v : Finset (Sym2 V) := (G.closedNeighborFinset v ∩ V₁ᶜ).image fun x ↦ s(x, vStar)
  have hEu_sub : E_u ⊆ S := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    have hxN : x ∈ G.closedNeighborFinset u := (Finset.mem_inter.mp hx).1
    have hxV₁ : x ∈ V₁ := (Finset.mem_inter.mp hx).2
    have hne : x ≠ uStar := fun h ↦ huStar_not_V₁ (h ▸ hxV₁)
    have hadj : (G.graphPower 2).Adj x uStar :=
      isClique_closedNeighborSet_graphPower_two G u
        ((SimpleGraph.coe_closedNeighborFinset G u) ▸ hxN)
        ((SimpleGraph.coe_closedNeighborFinset G u) ▸ huStar_N) hne
    exact hSeq ▸ SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
      ⟨hadj, Or.inl ⟨hxV₁, huStar_not_V₁⟩⟩
  have hEv_sub : E_v ⊆ S := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    have hxN : x ∈ G.closedNeighborFinset v := (Finset.mem_inter.mp hx).1
    have hxV₁c : x ∈ V₁ᶜ := (Finset.mem_inter.mp hx).2
    have hx_not_V₁ : x ∉ V₁ := Finset.mem_compl.mp hxV₁c
    have hne : x ≠ vStar := fun h ↦ hx_not_V₁ (h ▸ hvStar_V₁)
    have hadj : (G.graphPower 2).Adj x vStar :=
      isClique_closedNeighborSet_graphPower_two G v
        ((SimpleGraph.coe_closedNeighborFinset G v) ▸ hxN)
        ((SimpleGraph.coe_closedNeighborFinset G v) ▸ hvStar_N) hne
    exact hSeq ▸ SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mpr
      ⟨hadj, Or.inr ⟨hvStar_V₁, hx_not_V₁⟩⟩
  have hEu_card : G.minDegree ≤ E_u.card := by
    have hinj : Set.InjOn (fun x ↦ s(x, uStar))
        (↑(G.closedNeighborFinset u ∩ V₁) : Set V) := by
      intro x₁ hx₁ x₂ hx₂ h
      have hx₁V₁ : x₁ ∈ V₁ := (Finset.mem_inter.mp (Finset.mem_coe.mp hx₁)).2
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exact absurd hx₁V₁ huStar_not_V₁
    rw [Finset.card_image_of_injOn hinj]
    have hsum := card_closedNeighborFinset_inter_add_compl G u V₁
    have hdeg := G.minDegree_le_degree u
    omega
  have hEv_card : G.minDegree ≤ E_v.card := by
    have hinj : Set.InjOn (fun x ↦ s(x, vStar))
        (↑(G.closedNeighborFinset v ∩ V₁ᶜ) : Set V) := by
      intro x₁ hx₁ x₂ hx₂ h
      have hx₁_not_V₁ : x₁ ∉ V₁ :=
        Finset.mem_compl.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hx₁)).2
      rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exact absurd hvStar_V₁ hx₁_not_V₁
    rw [Finset.card_image_of_injOn hinj]
    have hsum := card_closedNeighborFinset_inter_add_compl G v V₁
    have hdeg := G.minDegree_le_degree v
    omega
  have hinter_sub : E_u ∩ E_v ⊆ {s(uStar, vStar)} := by
    intro e he
    rw [Finset.mem_inter] at he
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp he.1
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp he.2
    have hxV₁ : x ∈ V₁ := (Finset.mem_inter.mp hx).2
    have hy_not_V₁ : y ∉ V₁ := Finset.mem_compl.mp (Finset.mem_inter.mp hy).2
    have heq : s(x, uStar) = s(y, vStar) := hxe.trans hye.symm
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact absurd hxV₁ hy_not_V₁
    · exact Finset.mem_singleton.mpr (by rw [← hye, Sym2.eq_swap])
  have hinter_card : (E_u ∩ E_v).card ≤ 1 :=
    (Finset.card_le_card hinter_sub).trans (by simp)
  have hunion_card : (E_u ∪ E_v).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset hEu_sub hEv_sub)
  have hinc_exc := Finset.card_union_add_card_inter E_u E_v
  omega

/-- **Theorem (`\label{theo:mindegree-condition-for-G2-max-edge-conn}`, natural form)**:
if `G` is finite connected and `(n + 2) / 4 ≤ δ(G)`, then `G²` is maximally edge-connected. -/
theorem theo_minDegree_square_maxEdgeConnected_nat [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] (hconn : G.Connected)
    (hdeg : (Fintype.card V + 2) / 4 ≤ G.minDegree) :
    (G.graphPower 2).IsMaximallyEdgeConnected :=
  theo_minDegree_square_maxEdgeConnected_of_card_le hconn
    ((nat_add_two_div_four_le_iff _ _).mp hdeg)

/-- **Theorem (`\label{theo:mindegree-condition-for-G2-max-edge-conn}`, `main.tex` L223–227)**:
if `G` is a finite connected graph of order `n` satisfying `δ(G) ≥ ⌊(n + 2) / 4⌋`, then `G²` is
maximally edge-connected. -/
theorem theo_minDegree_square_maxEdgeConnected [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] (hconn : G.Connected)
    (hdeg : Int.floor (((Fintype.card V : ℝ) + 2) / 4) ≤ (G.minDegree : ℤ)) :
    (G.graphPower 2).IsMaximallyEdgeConnected :=
  theo_minDegree_square_maxEdgeConnected_of_card_le hconn
    ((floor_add_two_div_four_le_iff _ _).mp hdeg)

/-- Edge-connectivity equality form `λ(G²) = δ(G²)` of
`theo:mindegree-condition-for-G2-max-edge-conn` when `|V| ≥ 2`. -/
theorem theo_minDegree_square_edgeConnectivity [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel (G.graphPower 2).Adj] (hconn : G.Connected)
    (hdeg : Int.floor (((Fintype.card V : ℝ) + 2) / 4) ≤ (G.minDegree : ℤ)) :
    (G.graphPower 2).edgeConnectivity = (G.graphPower 2).minDegree :=
  (SimpleGraph.isMaximallyEdgeConnected_iff_edgeConnectivity_eq (G.graphPower 2)).mp
    (theo_minDegree_square_maxEdgeConnected hconn hdeg)

end MainTheorem

/-! ### 3. Sharpness Family `G_n` (`n ≥ 10`) -/

section SharpnessFamily

/-- Block sizes for the 6-block sharpness family `G_n` (`main.tex` L309–320), indexed by
`Fin 6` in the four residue classes modulo `4`. -/
def sharpMinDegreeSeq (n : ℕ) (i : Fin 6) : ℕ :=
  match i with
  | 0 => if n % 4 = 0 then n / 4 else if n % 4 = 1 then (n + 3) / 4
         else if n % 4 = 2 then (n + 2) / 4 else (n + 1) / 4
  | 1 => if n % 4 = 0 then (n - 4) / 4 else if n % 4 = 1 then (n - 5) / 4
         else if n % 4 = 2 then (n - 6) / 4 else (n - 7) / 4
  | 2 => 1
  | 3 => 1
  | 4 => if n % 4 = 0 then (n - 8) / 4 else if n % 4 = 1 then (n - 9) / 4
         else if n % 4 = 2 then (n - 6) / 4 else (n - 7) / 4
  | 5 => if n % 4 = 0 then (n + 4) / 4 else if n % 4 = 1 then (n + 3) / 4
         else if n % 4 = 2 then (n + 2) / 4 else (n + 5) / 4

/-- Definitional unfolding of `sharpMinDegreeSeq`. -/
theorem sharpMinDegreeSeq_def (n : ℕ) :
    sharpMinDegreeSeq n = fun i ↦ match i with
      | 0 => if n % 4 = 0 then n / 4 else if n % 4 = 1 then (n + 3) / 4
             else if n % 4 = 2 then (n + 2) / 4 else (n + 1) / 4
      | 1 => if n % 4 = 0 then (n - 4) / 4 else if n % 4 = 1 then (n - 5) / 4
             else if n % 4 = 2 then (n - 6) / 4 else (n - 7) / 4
      | 2 => 1
      | 3 => 1
      | 4 => if n % 4 = 0 then (n - 8) / 4 else if n % 4 = 1 then (n - 9) / 4
             else if n % 4 = 2 then (n - 6) / 4 else (n - 7) / 4
      | 5 => if n % 4 = 0 then (n + 4) / 4 else if n % 4 = 1 then (n + 3) / 4
             else if n % 4 = 2 then (n + 2) / 4 else (n + 5) / 4 := by rfl

/-- Pointwise evaluation of `sharpMinDegreeSeq`. -/
@[simp, grind =]
theorem sharpMinDegreeSeq_apply (n : ℕ) (i : Fin 6) :
    sharpMinDegreeSeq n i = match i with
      | 0 => if n % 4 = 0 then n / 4 else if n % 4 = 1 then (n + 3) / 4
             else if n % 4 = 2 then (n + 2) / 4 else (n + 1) / 4
      | 1 => if n % 4 = 0 then (n - 4) / 4 else if n % 4 = 1 then (n - 5) / 4
             else if n % 4 = 2 then (n - 6) / 4 else (n - 7) / 4
      | 2 => 1
      | 3 => 1
      | 4 => if n % 4 = 0 then (n - 8) / 4 else if n % 4 = 1 then (n - 9) / 4
             else if n % 4 = 2 then (n - 6) / 4 else (n - 7) / 4
      | 5 => if n % 4 = 0 then (n + 4) / 4 else if n % 4 = 1 then (n + 3) / 4
             else if n % 4 = 2 then (n + 2) / 4 else (n + 5) / 4 := by rfl

private lemma sharpMinDegreeSeq_mod_eq (n : ℕ) (hn : 10 ≤ n) :
    let q := n / 4
    (n % 4 = 0 → n = 4 * q ∧ 3 ≤ q ∧ sharpMinDegreeSeq n 0 = q ∧
      sharpMinDegreeSeq n 1 = q - 1 ∧ sharpMinDegreeSeq n 2 = 1 ∧ sharpMinDegreeSeq n 3 = 1 ∧
      sharpMinDegreeSeq n 4 = q - 2 ∧ sharpMinDegreeSeq n 5 = q + 1) ∧
    (n % 4 = 1 → n = 4 * q + 1 ∧ 3 ≤ q ∧ sharpMinDegreeSeq n 0 = q + 1 ∧
      sharpMinDegreeSeq n 1 = q - 1 ∧ sharpMinDegreeSeq n 2 = 1 ∧ sharpMinDegreeSeq n 3 = 1 ∧
      sharpMinDegreeSeq n 4 = q - 2 ∧ sharpMinDegreeSeq n 5 = q + 1) ∧
    (n % 4 = 2 → n = 4 * q + 2 ∧ 2 ≤ q ∧ sharpMinDegreeSeq n 0 = q + 1 ∧
      sharpMinDegreeSeq n 1 = q - 1 ∧ sharpMinDegreeSeq n 2 = 1 ∧ sharpMinDegreeSeq n 3 = 1 ∧
      sharpMinDegreeSeq n 4 = q - 1 ∧ sharpMinDegreeSeq n 5 = q + 1) ∧
    (n % 4 = 3 → n = 4 * q + 3 ∧ 2 ≤ q ∧ sharpMinDegreeSeq n 0 = q + 1 ∧
      sharpMinDegreeSeq n 1 = q - 1 ∧ sharpMinDegreeSeq n 2 = 1 ∧ sharpMinDegreeSeq n 3 = 1 ∧
      sharpMinDegreeSeq n 4 = q - 1 ∧ sharpMinDegreeSeq n 5 = q + 2) := by
  intro q
  simp only [sharpMinDegreeSeq_apply]
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_⟩
  · have hq : 3 ≤ q := by omega
    have hn' : n = 4 * q := by omega
    simp [hn']
    omega
  · have hq : 3 ≤ q := by omega
    have hn' : n = 4 * q + 1 := by omega
    simp [hn']
    omega
  · have hq : 2 ≤ q := by omega
    have hn' : n = 4 * q + 2 := by omega
    simp [hn']
    omega
  · have hq : 2 ≤ q := by omega
    have hn' : n = 4 * q + 3 := by omega
    simp [hn']
    omega

/-- The 6-block sequential sum graph `G_n` (`main.tex` L309–320) witnessing the sharpness of
`theo:mindegree-condition-for-G2-max-edge-conn` for all `n ≥ 10`. -/
def sharpMinDegreeGraph (n : ℕ) :
    SimpleGraph (Σ i : Fin 6, Fin (sharpMinDegreeSeq n i)) :=
  cliqueSeq (sharpMinDegreeSeq n)

/-- Definitional unfolding of `sharpMinDegreeGraph`. -/
theorem sharpMinDegreeGraph_def (n : ℕ) :
    sharpMinDegreeGraph n = cliqueSeq (sharpMinDegreeSeq n) := by rfl

/-- Adjacency characterization in `sharpMinDegreeGraph n`. -/
@[simp, grind =]
theorem sharpMinDegreeGraph_adj (n : ℕ)
    (x y : Σ i : Fin 6, Fin (sharpMinDegreeSeq n i)) :
    (sharpMinDegreeGraph n).Adj x y ↔ (cliqueSeq (sharpMinDegreeSeq n)).Adj x y := Iff.rfl

/-- Decidable adjacency for `sharpMinDegreeGraph n`. -/
instance instDecidableRelSharpMinDegreeGraphAdj (n : ℕ) :
    DecidableRel (sharpMinDegreeGraph n).Adj :=
  fun x y ↦ decidable_of_iff _ (sharpMinDegreeGraph_adj n x y).symm

/-- Decidable adjacency for `(sharpMinDegreeGraph n).graphPower 2`. -/
instance instDecidableRelSharpMinDegreeGraphSquareAdj (n : ℕ) :
    DecidableRel ((sharpMinDegreeGraph n).graphPower 2).Adj := fun x y ↦
  decidable_of_iff
    (x ≠ y ∧ ((sharpMinDegreeGraph n).Adj x y ∨
      ∃ w : Σ i : Fin 6, Fin (sharpMinDegreeSeq n i),
        (sharpMinDegreeGraph n).Adj x w ∧ (sharpMinDegreeGraph n).Adj w y))
    graphPower_two_adj_iff.symm

/-- Every clique block of `sharpMinDegreeGraph n` is nonempty when `n ≥ 10`. -/
theorem sharpMinDegreeSeq_pos (n : ℕ) (hn : 10 ≤ n) (i : Fin 6) :
    0 < sharpMinDegreeSeq n i := by
  obtain ⟨h0, h1, h2, h3⟩ := sharpMinDegreeSeq_mod_eq n hn
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h0 hm
    fin_cases i
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; change 0 < sharpMinDegreeSeq n 5; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h1 hm
    fin_cases i
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; change 0 < sharpMinDegreeSeq n 5; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h2 hm
    fin_cases i
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; change 0 < sharpMinDegreeSeq n 5; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h3 hm
    fin_cases i
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; omega
    · dsimp; change 0 < sharpMinDegreeSeq n 5; omega

/-- The block sizes of `sharpMinDegreeSeq n` sum to `n` for all `n ≥ 10`. -/
theorem sharpMinDegreeSeq_sum (n : ℕ) (hn : 10 ≤ n) :
    (∑ i : Fin 6, sharpMinDegreeSeq n i) = n := by
  rw [Fin.sum_univ_six]
  obtain ⟨h0, h1, h2, h3⟩ := sharpMinDegreeSeq_mod_eq n hn
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h0 hm; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h1 hm; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h2 hm; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h3 hm; omega

/-- The vertex set of `sharpMinDegreeGraph n` has cardinality `n` for all `n ≥ 10`. -/
theorem sharpMinDegreeGraph_card (n : ℕ) (hn : 10 ≤ n) :
    Fintype.card (Σ i : Fin 6, Fin (sharpMinDegreeSeq n i)) = n := by
  simpa [Fintype.card_sigma] using sharpMinDegreeSeq_sum n hn

/-- `sharpMinDegreeGraph n` is connected for all `n ≥ 10`. -/
theorem sharpMinDegreeGraph_connected (n : ℕ) (hn : 10 ≤ n) :
    (sharpMinDegreeGraph n).Connected :=
  cliqueSeq_connected (by decide) (sharpMinDegreeSeq_pos n hn)

private lemma sharpMinDegreeGraph_degree_eq (n : ℕ) (i : Fin 6)
    (u : Fin (sharpMinDegreeSeq n i)) :
    (sharpMinDegreeGraph n).degree ⟨i, u⟩ = (cliqueSeq (sharpMinDegreeSeq n)).degree ⟨i, u⟩ := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  rfl

private lemma sharpMinDegreeSeq_clique_degree (n : ℕ) (hn : 10 ≤ n) (i : Fin 6) :
    (n + 2) / 4 - 1 ≤ (sharpMinDegreeSeq n i - 1) +
      (if h : 0 < i.1 then sharpMinDegreeSeq n ⟨i.1 - 1, by omega⟩ else 0) +
      (if h : i.1 + 1 < 6 then sharpMinDegreeSeq n ⟨i.1 + 1, h⟩ else 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := sharpMinDegreeSeq_mod_eq n hn
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h0 hm
    fin_cases i
    · dsimp; rw [c0, c1]; omega
    · dsimp; rw [c0, c1, c2]; omega
    · dsimp; rw [c1, c2, c3]; omega
    · dsimp; rw [c2, c3, c4]; omega
    · dsimp; rw [c3, c4, c5]; omega
    · dsimp; rw [c4, c5]; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h1 hm
    fin_cases i
    · dsimp; rw [c0, c1]; omega
    · dsimp; rw [c0, c1, c2]; omega
    · dsimp; rw [c1, c2, c3]; omega
    · dsimp; rw [c2, c3, c4]; omega
    · dsimp; rw [c3, c4, c5]; omega
    · dsimp; rw [c4, c5]; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h2 hm
    fin_cases i
    · dsimp; rw [c0, c1]; omega
    · dsimp; rw [c0, c1, c2]; omega
    · dsimp; rw [c1, c2, c3]; omega
    · dsimp; rw [c2, c3, c4]; omega
    · dsimp; rw [c3, c4, c5]; omega
    · dsimp; rw [c4, c5]; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h3 hm
    fin_cases i
    · dsimp; rw [c0, c1]; omega
    · dsimp; rw [c0, c1, c2]; omega
    · dsimp; rw [c1, c2, c3]; omega
    · dsimp; rw [c2, c3, c4]; omega
    · dsimp; rw [c3, c4, c5]; omega
    · dsimp; rw [c4, c5]; omega

/-- Minimum degree of `sharpMinDegreeGraph n` in natural-number form: `δ(G_n) = (n + 2) / 4 - 1`
for all `n ≥ 10`. -/
theorem sharpMinDegreeGraph_minDegree_nat (n : ℕ) (hn : 10 ≤ n) :
    (sharpMinDegreeGraph n).minDegree = (n + 2) / 4 - 1 := by
  have hne : Nonempty (Σ i : Fin 6, Fin (sharpMinDegreeSeq n i)) :=
    ⟨⟨2, ⟨0, sharpMinDegreeSeq_pos n hn 2⟩⟩⟩
  have hdeg_ge : ∀ x : Σ i : Fin 6, Fin (sharpMinDegreeSeq n i),
      (n + 2) / 4 - 1 ≤ (sharpMinDegreeGraph n).degree x := by
    rintro ⟨i, u⟩
    rw [sharpMinDegreeGraph_degree_eq, cliqueSeq_degree]
    exact sharpMinDegreeSeq_clique_degree n hn i
  have hge : (n + 2) / 4 - 1 ≤ (sharpMinDegreeGraph n).minDegree :=
    SimpleGraph.le_minDegree_of_forall_le_degree _ _ hdeg_ge
  have h3_deg : (sharpMinDegreeGraph n).degree ⟨3, ⟨0, sharpMinDegreeSeq_pos n hn 3⟩⟩ =
      (n + 2) / 4 - 1 := by
    rw [sharpMinDegreeGraph_degree_eq, cliqueSeq_degree]
    change (sharpMinDegreeSeq n 3 - 1) + sharpMinDegreeSeq n 2 + sharpMinDegreeSeq n 4 =
      (n + 2) / 4 - 1
    obtain ⟨h0, h1, h2, h3⟩ := sharpMinDegreeSeq_mod_eq n hn
    have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm
    · obtain ⟨_, _, _, _, c2, c3, c4, _⟩ := h0 hm; rw [c2, c3, c4]; omega
    · obtain ⟨_, _, _, _, c2, c3, c4, _⟩ := h1 hm; rw [c2, c3, c4]; omega
    · obtain ⟨_, _, _, _, c2, c3, c4, _⟩ := h2 hm; rw [c2, c3, c4]; omega
    · obtain ⟨_, _, _, _, c2, c3, c4, _⟩ := h3 hm; rw [c2, c3, c4]; omega
  have hle : (sharpMinDegreeGraph n).minDegree ≤ (n + 2) / 4 - 1 :=
    h3_deg ▸ (sharpMinDegreeGraph n).minDegree_le_degree ⟨3, ⟨0, sharpMinDegreeSeq_pos n hn 3⟩⟩
  exact le_antisymm hle hge

/-- Minimum degree of `sharpMinDegreeGraph n` (`main.tex` L322):
`δ(G_n) = ⌊(n + 2) / 4⌋ - 1` for all `n ≥ 10`. -/
theorem sharpMinDegreeGraph_minDegree (n : ℕ) (hn : 10 ≤ n) :
    ((sharpMinDegreeGraph n).minDegree : ℤ) = Int.floor (((n : ℝ) + 2) / 4) - 1 := by
  rw [sharpMinDegreeGraph_minDegree_nat n hn, floor_add_two_div_four_eq_nat]
  have h1 : 1 ≤ (n + 2) / 4 := by omega
  omega

private lemma sharpMinDegreeSeq_square_degree (n : ℕ) (hn : 10 ≤ n) (i : Fin 6) :
    n / 2 - 1 ≤ (sharpMinDegreeSeq n i - 1) +
      (if h : 0 < i.1 then sharpMinDegreeSeq n ⟨i.1 - 1, by omega⟩ else 0) +
      (if h : 1 < i.1 then sharpMinDegreeSeq n ⟨i.1 - 2, by omega⟩ else 0) +
      (if h : i.1 + 1 < 6 then sharpMinDegreeSeq n ⟨i.1 + 1, h⟩ else 0) +
      (if h : i.1 + 2 < 6 then sharpMinDegreeSeq n ⟨i.1 + 2, h⟩ else 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := sharpMinDegreeSeq_mod_eq n hn
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with hm | hm | hm | hm
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h0 hm
    fin_cases i
    · dsimp; rw [c0, c1, c2]; omega
    · dsimp; rw [c0, c1, c2, c3]; omega
    · dsimp; rw [c0, c1, c2, c3, c4]; omega
    · dsimp; rw [c1, c2, c3, c4, c5]; omega
    · dsimp; rw [c2, c3, c4, c5]; omega
    · dsimp; rw [c3, c4, c5]; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h1 hm
    fin_cases i
    · dsimp; rw [c0, c1, c2]; omega
    · dsimp; rw [c0, c1, c2, c3]; omega
    · dsimp; rw [c0, c1, c2, c3, c4]; omega
    · dsimp; rw [c1, c2, c3, c4, c5]; omega
    · dsimp; rw [c2, c3, c4, c5]; omega
    · dsimp; rw [c3, c4, c5]; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h2 hm
    fin_cases i
    · dsimp; rw [c0, c1, c2]; omega
    · dsimp; rw [c0, c1, c2, c3]; omega
    · dsimp; rw [c0, c1, c2, c3, c4]; omega
    · dsimp; rw [c1, c2, c3, c4, c5]; omega
    · dsimp; rw [c2, c3, c4, c5]; omega
    · dsimp; rw [c3, c4, c5]; omega
  · obtain ⟨_, _, c0, c1, c2, c3, c4, c5⟩ := h3 hm
    fin_cases i
    · dsimp; rw [c0, c1, c2]; omega
    · dsimp; rw [c0, c1, c2, c3]; omega
    · dsimp; rw [c0, c1, c2, c3, c4]; omega
    · dsimp; rw [c1, c2, c3, c4, c5]; omega
    · dsimp; rw [c2, c3, c4, c5]; omega
    · dsimp; rw [c3, c4, c5]; omega

/-- Minimum degree of the square `G_n²` for all `n ≥ 10`: `δ(G_n²) = n / 2 - 1`. -/
theorem sharpMinDegreeGraph_square_minDegree (n : ℕ) (hn : 10 ≤ n) :
    ((sharpMinDegreeGraph n).graphPower 2).minDegree = n / 2 - 1 := by
  have hne : Nonempty (Σ i : Fin 6, Fin (sharpMinDegreeSeq n i)) :=
    ⟨⟨0, ⟨0, sharpMinDegreeSeq_pos n hn 0⟩⟩⟩
  have hdeg_eq : ∀ (i : Fin 6) (u : Fin (sharpMinDegreeSeq n i))
      [Fintype ↑(((sharpMinDegreeGraph n).graphPower 2).neighborSet ⟨i, u⟩)],
      ((sharpMinDegreeGraph n).graphPower 2).degree ⟨i, u⟩ =
        ((cliqueSeq (sharpMinDegreeSeq n)).graphPower 2).degree ⟨i, u⟩ := by
    intro i u _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    classical
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro _ _ _ _ h; exact h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩
  have hdeg_ge : ∀ x : Σ i : Fin 6, Fin (sharpMinDegreeSeq n i),
      n / 2 - 1 ≤ (((sharpMinDegreeGraph n).graphPower 2).degree x) := by
    rintro ⟨i, u⟩
    rw [hdeg_eq, cliqueSeq_graphPower_two_degree (sharpMinDegreeSeq_pos n hn)]
    exact sharpMinDegreeSeq_square_degree n hn i
  have hge : n / 2 - 1 ≤ ((sharpMinDegreeGraph n).graphPower 2).minDegree :=
    SimpleGraph.le_minDegree_of_forall_le_degree _ _ fun x ↦ by convert hdeg_ge x
  have hle : ((sharpMinDegreeGraph n).graphPower 2).minDegree ≤ n / 2 - 1 := by
    obtain ⟨h0, h1, h2, h3⟩ := sharpMinDegreeSeq_mod_eq n hn
    have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hm with hm | hm | hm | hm
    · have h0_deg : ((sharpMinDegreeGraph n).graphPower 2).degree
          ⟨0, ⟨0, sharpMinDegreeSeq_pos n hn 0⟩⟩ = n / 2 - 1 := by
        rw [hdeg_eq, cliqueSeq_graphPower_two_degree (sharpMinDegreeSeq_pos n hn)]
        change (sharpMinDegreeSeq n 0 - 1) + 0 + 0 +
          sharpMinDegreeSeq n 1 + sharpMinDegreeSeq n 2 = n / 2 - 1
        obtain ⟨_, _, c0, c1, c2, _, _, _⟩ := h0 hm
        rw [c0, c1, c2]; omega
      have hmin_le : ((sharpMinDegreeGraph n).graphPower 2).minDegree ≤
          ((sharpMinDegreeGraph n).graphPower 2).degree
            ⟨0, ⟨0, sharpMinDegreeSeq_pos n hn 0⟩⟩ := by
        convert SimpleGraph.minDegree_le_degree ((sharpMinDegreeGraph n).graphPower 2)
          ⟨0, ⟨0, sharpMinDegreeSeq_pos n hn 0⟩⟩
      exact h0_deg ▸ hmin_le
    · have h5_deg : ((sharpMinDegreeGraph n).graphPower 2).degree
          ⟨5, ⟨0, sharpMinDegreeSeq_pos n hn 5⟩⟩ = n / 2 - 1 := by
        rw [hdeg_eq, cliqueSeq_graphPower_two_degree (sharpMinDegreeSeq_pos n hn)]
        change (sharpMinDegreeSeq n 5 - 1) + sharpMinDegreeSeq n 4 +
          sharpMinDegreeSeq n 3 + 0 + 0 = n / 2 - 1
        obtain ⟨_, _, _, _, _, c3, c4, c5⟩ := h1 hm
        rw [c3, c4, c5]; omega
      have hmin_le : ((sharpMinDegreeGraph n).graphPower 2).minDegree ≤
          ((sharpMinDegreeGraph n).graphPower 2).degree
            ⟨5, ⟨0, sharpMinDegreeSeq_pos n hn 5⟩⟩ := by
        convert SimpleGraph.minDegree_le_degree ((sharpMinDegreeGraph n).graphPower 2)
          ⟨5, ⟨0, sharpMinDegreeSeq_pos n hn 5⟩⟩
      exact h5_deg ▸ hmin_le
    · have h0_deg : ((sharpMinDegreeGraph n).graphPower 2).degree
          ⟨0, ⟨0, sharpMinDegreeSeq_pos n hn 0⟩⟩ = n / 2 - 1 := by
        rw [hdeg_eq, cliqueSeq_graphPower_two_degree (sharpMinDegreeSeq_pos n hn)]
        change (sharpMinDegreeSeq n 0 - 1) + 0 + 0 +
          sharpMinDegreeSeq n 1 + sharpMinDegreeSeq n 2 = n / 2 - 1
        obtain ⟨_, _, c0, c1, c2, _, _, _⟩ := h2 hm
        rw [c0, c1, c2]; omega
      have hmin_le : ((sharpMinDegreeGraph n).graphPower 2).minDegree ≤
          ((sharpMinDegreeGraph n).graphPower 2).degree
            ⟨0, ⟨0, sharpMinDegreeSeq_pos n hn 0⟩⟩ := by
        convert SimpleGraph.minDegree_le_degree ((sharpMinDegreeGraph n).graphPower 2)
          ⟨0, ⟨0, sharpMinDegreeSeq_pos n hn 0⟩⟩
      exact h0_deg ▸ hmin_le
    · have h0_deg : ((sharpMinDegreeGraph n).graphPower 2).degree
          ⟨0, ⟨0, sharpMinDegreeSeq_pos n hn 0⟩⟩ = n / 2 - 1 := by
        rw [hdeg_eq, cliqueSeq_graphPower_two_degree (sharpMinDegreeSeq_pos n hn)]
        change (sharpMinDegreeSeq n 0 - 1) + 0 + 0 +
          sharpMinDegreeSeq n 1 + sharpMinDegreeSeq n 2 = n / 2 - 1
        obtain ⟨_, _, c0, c1, c2, _, _, _⟩ := h3 hm
        rw [c0, c1, c2]; omega
      have hmin_le : ((sharpMinDegreeGraph n).graphPower 2).minDegree ≤
          ((sharpMinDegreeGraph n).graphPower 2).degree
            ⟨0, ⟨0, sharpMinDegreeSeq_pos n hn 0⟩⟩ := by
        convert SimpleGraph.minDegree_le_degree ((sharpMinDegreeGraph n).graphPower 2)
          ⟨0, ⟨0, sharpMinDegreeSeq_pos n hn 0⟩⟩
      exact h0_deg ▸ hmin_le
  exact le_antisymm hle hge

/-- Edge-connectivity of `G_n²` for all `n ≥ 10`: `λ(G_n²) = n / 2 - 2`. -/
theorem sharpMinDegreeGraph_square_edgeConnectivity (n : ℕ) (hn : 10 ≤ n) :
    ((sharpMinDegreeGraph n).graphPower 2).edgeConnectivity = ((n / 2 - 2 : ℕ) : ℕ∞) := by
  have hpos := sharpMinDegreeSeq_pos n hn
  obtain ⟨h0, h1, h2, h3⟩ := sharpMinDegreeSeq_mod_eq n hn
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hcut_val : sharpMinDegreeSeq n 1 * sharpMinDegreeSeq n 3 +
      sharpMinDegreeSeq n 2 * sharpMinDegreeSeq n 3 +
      sharpMinDegreeSeq n 2 * sharpMinDegreeSeq n 4 = n / 2 - 2 := by
    rcases hm with hm | hm | hm | hm
    · obtain ⟨_, _, _, c1, c2, c3, c4, _⟩ := h0 hm; rw [c1, c2, c3, c4]; omega
    · obtain ⟨_, _, _, c1, c2, c3, c4, _⟩ := h1 hm; rw [c1, c2, c3, c4]; omega
    · obtain ⟨_, _, _, c1, c2, c3, c4, _⟩ := h2 hm; rw [c1, c2, c3, c4]; omega
    · obtain ⟨_, _, _, c1, c2, c3, c4, _⟩ := h3 hm; rw [c1, c2, c3, c4]; omega
  have hLbd : sharpMinDegreeSeq n 1 * sharpMinDegreeSeq n 3 +
      sharpMinDegreeSeq n 2 * sharpMinDegreeSeq n 3 +
      sharpMinDegreeSeq n 2 * sharpMinDegreeSeq n 4 ≤
      sharpMinDegreeSeq n 0 + sharpMinDegreeSeq n 1 + sharpMinDegreeSeq n 2 - 1 := by
    rw [hcut_val]
    rcases hm with hm | hm | hm | hm
    · obtain ⟨_, _, c0, c1, c2, _, _, _⟩ := h0 hm; rw [c0, c1, c2]; omega
    · obtain ⟨_, _, c0, c1, c2, _, _, _⟩ := h1 hm; rw [c0, c1, c2]; omega
    · obtain ⟨_, _, c0, c1, c2, _, _, _⟩ := h2 hm; rw [c0, c1, c2]; omega
    · obtain ⟨_, _, c0, c1, c2, _, _, _⟩ := h3 hm; rw [c0, c1, c2]; omega
  have hRbd : sharpMinDegreeSeq n 1 * sharpMinDegreeSeq n 3 +
      sharpMinDegreeSeq n 2 * sharpMinDegreeSeq n 3 +
      sharpMinDegreeSeq n 2 * sharpMinDegreeSeq n 4 ≤
      sharpMinDegreeSeq n 3 + sharpMinDegreeSeq n 4 + sharpMinDegreeSeq n 5 - 1 := by
    rw [hcut_val]
    rcases hm with hm | hm | hm | hm
    · obtain ⟨_, _, _, _, _, c3, c4, c5⟩ := h0 hm; rw [c3, c4, c5]; omega
    · obtain ⟨_, _, _, _, _, c3, c4, c5⟩ := h1 hm; rw [c3, c4, c5]; omega
    · obtain ⟨_, _, _, _, _, c3, c4, c5⟩ := h2 hm; rw [c3, c4, c5]; omega
    · obtain ⟨_, _, _, _, _, c3, c4, c5⟩ := h3 hm; rw [c3, c4, c5]; omega
  have heq := cliqueSeq_sixBlock_square_edgeConnectivity hpos hLbd hRbd
  rw [hcut_val] at heq
  exact heq

/-- Edge-connectivity of `G_n²` equals `δ(G_n²) - 1` for all `n ≥ 10` (`main.tex` L323). -/
theorem sharpMinDegreeGraph_square_edgeConnectivity_eq_minDegree_sub_one (n : ℕ) (hn : 10 ≤ n) :
    ((sharpMinDegreeGraph n).graphPower 2).edgeConnectivity =
      ((((sharpMinDegreeGraph n).graphPower 2).minDegree - 1 : ℕ) : ℕ∞) := by
  rw [sharpMinDegreeGraph_square_edgeConnectivity n hn,
    sharpMinDegreeGraph_square_minDegree n hn]
  have heq : n / 2 - 2 = n / 2 - 1 - 1 := by omega
  rw [heq]

/-- For every `n ≥ 10`, `G_n²` is not maximally edge-connected, showing that the lower bound
`δ(G) ≥ ⌊(n + 2) / 4⌋` in `theo:mindegree-condition-for-G2-max-edge-conn` is best possible. -/
theorem sharpMinDegreeGraph_square_not_isMaximallyEdgeConnected (n : ℕ) (hn : 10 ≤ n) :
    ¬ ((sharpMinDegreeGraph n).graphPower 2).IsMaximallyEdgeConnected := by
  rw [SimpleGraph.not_isMaximallyEdgeConnected_iff,
    sharpMinDegreeGraph_square_edgeConnectivity n hn,
    sharpMinDegreeGraph_square_minDegree n hn]
  norm_cast
  omega

end SharpnessFamily

end Papers.arxiv_2408_09020
