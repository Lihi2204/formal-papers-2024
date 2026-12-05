module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Afshari, M. Afshari, "Eccentricity and
   algebraic connectivity of graphs", arXiv:2407.02535, https://arxiv.org/abs/2407.02535, DOI:
   https://doi.org/10.1016/j.disc.2025.114663. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2407_02535.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
import Mathlib.Algebra.Order.Chebyshev

/-!
# Edge-Count Distance-Power Lower Bounds on Algebraic Connectivity

This module formalizes the edge-count distance-power lower bound (`\label{g2}`, lines 108–112 and
proof lines 280–293) and Lu's diameter-complement corollary (lines 114–117) under standard Lean
axioms for B. Afshari and M. Afshari, *Eccentricity and Algebraic Connectivity of Graphs*
(`arXiv:2407.02535`,
`Eccentricity_and_algebraic_connectivity_of_graphs.tex`), together
with a concrete joint non-vacuity witness on the path graph $P_4$:

1. **Positive-semidefinite Laplacian comparison**
   (`Papers.arxiv_2407_02535.posSemidef_sub_graphPower_of_edgeCount`):
   for every finite simple graph $G$ and every $\ell \in \mathbb{N}$,
   $$(1 + \ell (e(G^{(\ell)}) - e(G))) L(G) - L(G^{(\ell)}) \succeq 0.$$
   For $\ell = 0$, $G^{(0)} = \bot$ and the matrix reduces to $L(G) \succeq 0$. For $\ell \ge 1$,
   every edge $rs \in E(G^{(\ell)}) \setminus E(G)$ admits a simple $G$-path of length at most
   $\ell$, so Cauchy–Schwarz gives $(x_r - x_s)^2 \le \ell \, x^\top L(G) x$.
2. **Edge-count algebraic connectivity bound**:
   `Papers.arxiv_2407_02535.eccentLeCount_div_le_algebraicConnectivity_of_ncard_edgeSet` (and
   its `edgeFinset` counterpart
   `Papers.arxiv_2407_02535.eccentLeCount_div_le_algebraicConnectivity_of_edgeCount`) proves
   $$\frac{s_\ell(G)}{1 + \ell(e(G^{(\ell)}) - e(G))} \le a(G)$$
   on every nontrivial finite vertex type without auxiliary decidability or edge-finiteness
   assumptions.
3. **Lu's complement-edge corollary**: for every connected finite simple graph $G$ on a nontrivial
   vertex set, $G^{(\mathrm{diam}(G))} = \top$
   (`Papers.arxiv_2407_02535.graphPower_diam_eq_top`) and $e(\top) - e(G) = e(G^c)$, yielding
   `Papers.arxiv_2407_02535.card_div_le_algebraicConnectivity_of_ncard_compl_edgeSet` (and its
   `edgeFinset` counterpart
   `Papers.arxiv_2407_02535.card_div_le_algebraicConnectivity_of_compl_edgeFinset`):
   $$\frac{|V|}{1 + \mathrm{diam}(G) \cdot e(G^c)} \le a(G).$$
4. **Joint non-vacuity witness on $P_4$**
   (`Papers.arxiv_2407_02535.pathGraph_four_edgeCountBound_witness`): verifies all joint
   hypotheses, exact combinatorial invariants, and strictly positive spectral lower bounds on
   `SimpleGraph.pathGraph 4` at $\ell = 2$ and $\mathrm{diam}(P_4) = 3$.

## Main declarations

* `Papers.arxiv_2407_02535.posSemidef_sub_graphPower_of_edgeCount`
* `Papers.arxiv_2407_02535.eccentLeCount_div_le_algebraicConnectivity_of_ncard_edgeSet`
* `Papers.arxiv_2407_02535.eccentLeCount_div_le_algebraicConnectivity_of_edgeCount`
* `Papers.arxiv_2407_02535.graphPower_diam_eq_top`
* `Papers.arxiv_2407_02535.card_div_le_algebraicConnectivity_of_ncard_compl_edgeSet`
* `Papers.arxiv_2407_02535.card_div_le_algebraicConnectivity_of_compl_edgeFinset`
* `Papers.arxiv_2407_02535.pathGraph_four_edgeCountBound_witness`

## Source correspondence

* `Eccentricity_and_algebraic_connectivity_of_graphs.tex`
  (`arXiv:2407.02535`):
  - Introduction & Proofs (`\label{g2}`, abstract lines 60–62, text lines 108–112, proof lines
    280–293): `posSemidef_sub_graphPower_of_edgeCount`,
    `eccentLeCount_div_le_algebraicConnectivity_of_ncard_edgeSet`,
    `eccentLeCount_div_le_algebraicConnectivity_of_edgeCount`.
  - Introduction (lines 114–117, Lu's corollary $\lambda_2 \ge \frac{n}{1 + d \, e(\overline{G})}$
    via $G^{(d)} = K_n$): `graphPower_diam_eq_top`,
    `card_div_le_algebraicConnectivity_of_ncard_compl_edgeSet`,
    `card_div_le_algebraicConnectivity_of_compl_edgeFinset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_02535

open SimpleGraph
open scoped Finset Matrix

/-! ### 1. Positive-Semidefinite Laplacian Comparison and Edge-Count Bound -/

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} (H : SimpleGraph V)
    [Fintype H.edgeSet] :
    H.edgeSet.ncard = H.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, H.edgeFinset_card]

private lemma abs_sub_le_sum_walk_edges {V : Type*} (G : SimpleGraph V) (x : V → ℝ) :
    ∀ {u v : V} (w : G.Walk u v),
      |x u - x v| ≤
        (w.edges.map
          (Sym2.lift ⟨fun a b ↦ |x a - x b|, fun a b ↦ abs_sub_comm (x a) (x b)⟩)).sum
  | _, _, .nil => by simp
  | _, _, .cons (u := a) (v := b) (w := c) _hadj p => by
    have ih := abs_sub_le_sum_walk_edges G x p
    have htri : |x a - x c| ≤ |x a - x b| + |x b - x c| := abs_sub_le _ _ _
    simp only [Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.lift_mk]
    linarith

private lemma sq_sub_le_mul_dotProduct_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l : ℕ} {r s : V} (hrs : G.edist r s ≤ l)
    (x : V → ℝ) :
    (x r - x s) ^ 2 ≤ (l : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by
  have hreach : G.Reachable r s :=
    G.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top l) hrs)
  obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
  have hp_le_l : p.length ≤ l := by
    rw [hp_len]
    have hed : (G.dist r s : ℕ∞) = G.edist r s := hreach.coe_dist_eq_edist
    exact Nat.cast_le.mp (hed ▸ hrs)
  let d : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ |x a - x b|, fun a b ↦ abs_sub_comm (x a) (x b)⟩
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ (x a - x b) ^ 2, fun a b ↦ by ring⟩
  have hwalk := abs_sub_le_sum_walk_edges G x p
  have hnodup : p.edges.Nodup := hp_path.isTrail.edges_nodup
  have hmap_sum : (p.edges.map d).sum = ∑ e ∈ p.edges.toFinset, d e := by
    rw [← List.sum_toFinset _ hnodup]
  have hcs : (∑ e ∈ p.edges.toFinset, d e) ^ 2 ≤
      #(p.edges.toFinset) * ∑ e ∈ p.edges.toFinset, d e ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hcard : #(p.edges.toFinset) = p.length := by
    rw [List.toFinset_card_of_nodup hnodup, Walk.length_edges]
  have hsq : ∀ e, d e ^ 2 = g e := fun e ↦ Sym2.ind (fun a b ↦ by simp [d, g]) e
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact G.mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have hg_nonneg : ∀ e : Sym2 V, 0 ≤ g e := fun e ↦ Sym2.ind (fun a b ↦ sq_nonneg _) e
  have hsum_le : ∑ e ∈ p.edges.toFinset, g e ≤ ∑ e ∈ G.edgeFinset, g e :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ ↦ hg_nonneg e
  have hdot : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = ∑ e ∈ G.edgeFinset, g e :=
    G.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset x
  have h1 : (x r - x s) ^ 2 ≤ (∑ e ∈ p.edges.toFinset, d e) ^ 2 := by
    rw [← sq_abs (x r - x s)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hmap_sum ▸ hwalk) 2
  have h2 : ∑ e ∈ p.edges.toFinset, d e ^ 2 = ∑ e ∈ p.edges.toFinset, g e :=
    Finset.sum_congr rfl fun e _ ↦ hsq e
  rw [hcard, h2] at hcs
  have h3 : (p.length : ℝ) * ∑ e ∈ p.edges.toFinset, g e ≤ (l : ℝ) * ∑ e ∈ G.edgeFinset, g e :=
    mul_le_mul (Nat.cast_le.mpr hp_le_l) hsum_le (Finset.sum_nonneg fun e _ ↦ hg_nonneg e)
      (Nat.cast_nonneg l)
  calc
    (x r - x s) ^ 2 ≤ (∑ e ∈ p.edges.toFinset, d e) ^ 2 := h1
    _ ≤ (p.length : ℝ) * ∑ e ∈ p.edges.toFinset, g e := hcs
    _ ≤ (l : ℝ) * ∑ e ∈ G.edgeFinset, g e := h3
    _ = (l : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by rw [← hdot]

/-- Positive-semidefinite Laplacian comparison for distance powers via edge counts: for every
finite simple graph $G$ and every $\ell \in \mathbb{N}$,
$(1 + \ell (e(G^{(\ell)}) - e(G))) L(G) - L(G^{(\ell)}) \succeq 0$. -/
theorem posSemidef_sub_graphPower_of_edgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (l : ℕ) [DecidableRel G.Adj] [DecidableRel (G.graphPower l).Adj] :
    ((1 + (l : ℝ) * (((G.graphPower l).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ))) •
        G.lapMatrix ℝ - (G.graphPower l).lapMatrix ℝ).PosSemidef := by
  let γ : ℝ := 1 + (l : ℝ) * (((G.graphPower l).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ))
  have hHerm : (γ • G.lapMatrix ℝ - (G.graphPower l).lapMatrix ℝ).IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ ((G.graphPower l).isHermitian_lapMatrix ℝ)
    exact (G.isHermitian_lapMatrix ℝ).smul (IsSelfAdjoint.all γ)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hbot : G.graphPower 0 = ⊥ := G.graphPower_zero
    have hE0 : (G.graphPower 0).edgeFinset = ∅ := by simp [hbot]
    have hL0 : x ⬝ᵥ ((G.graphPower 0).lapMatrix ℝ *ᵥ x) = 0 := by
      rw [(G.graphPower 0).dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset x, hE0, Finset.sum_empty]
    have hγ :
        1 + (0 : ℝ) * (((G.graphPower 0).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ)) = 1 := by
      simp
    rw [hL0, Nat.cast_zero, hγ, one_mul]
    simpa [star_trivial] using (G.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  · have hle_G : G ≤ G.graphPower l := by
      calc
        G = G.graphPower 1 := G.graphPower_one.symm
        _ ≤ G.graphPower l := graphPower_mono le_rfl hl
    have hsub_E : G.edgeFinset ⊆ (G.graphPower l).edgeFinset := edgeFinset_mono hle_G
    let g : Sym2 V → ℝ := Sym2.lift ⟨fun a b ↦ (x a - x b) ^ 2, fun a b ↦ by ring⟩
    have hdotG : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = ∑ e ∈ G.edgeFinset, g e :=
      G.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset x
    have hdotGl : x ⬝ᵥ ((G.graphPower l).lapMatrix ℝ *ᵥ x) =
        ∑ e ∈ (G.graphPower l).edgeFinset, g e :=
      (G.graphPower l).dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset x
    have hsplit : ∑ e ∈ (G.graphPower l).edgeFinset, g e =
        ∑ e ∈ G.edgeFinset, g e + ∑ e ∈ (G.graphPower l).edgeFinset \ G.edgeFinset, g e := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub_E]
    have hterm : ∀ e ∈ (G.graphPower l).edgeFinset \ G.edgeFinset,
        g e ≤ (l : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) := by
      intro e he
      have heGl : e ∈ (G.graphPower l).edgeSet :=
        (G.graphPower l).mem_edgeFinset.mp (Finset.sdiff_subset he)
      refine Sym2.ind (fun r s hrs ↦ ?_) e heGl
      have hed : G.edist r s ≤ l := (G.graphPower_adj.mp hrs).2
      simpa [g] using sq_sub_le_mul_dotProduct_lapMatrix G hed x
    have hsdiff_le : ∑ e ∈ (G.graphPower l).edgeFinset \ G.edgeFinset, g e ≤
        (#((G.graphPower l).edgeFinset \ G.edgeFinset) : ℝ) *
          ((l : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))) := by
      calc ∑ e ∈ (G.graphPower l).edgeFinset \ G.edgeFinset, g e
          ≤ ∑ _e ∈ (G.graphPower l).edgeFinset \ G.edgeFinset,
              ((l : ℝ) * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x))) := Finset.sum_le_sum hterm
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_sdiff : (#((G.graphPower l).edgeFinset \ G.edgeFinset) : ℝ) =
        ((G.graphPower l).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub_E, Nat.cast_sub (Finset.card_le_card hsub_E)]
    rw [hcard_sdiff] at hsdiff_le
    linarith [hdotG, hdotGl, hsplit, hsdiff_le]

/-- Edge-count distance-power lower bound on algebraic connectivity stated via `Set.ncard`: on any
nontrivial finite vertex set $V$, for every simple graph $G$ and every $\ell \in \mathbb{N}$,
$$\frac{s_\ell(G)}{1 + \ell (e(G^{(\ell)}) - e(G))} \le a(G).$$ -/
theorem eccentLeCount_div_le_algebraicConnectivity_of_ncard_edgeSet
    {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) (l : ℕ) :
    (eccentLeCount G l : ℝ) /
        (1 + (l : ℝ) * (((G.graphPower l).edgeSet.ncard : ℝ) - (G.edgeSet.ncard : ℝ))) ≤
      G.algebraicConnectivity := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [eccentLeCount_zero_of_nontrivial, algebraicConnectivity_nonneg]
  · classical
    rw [ncard_edgeSet_eq_card_edgeFinset G, ncard_edgeSet_eq_card_edgeFinset (G.graphPower l)]
    have hle_G : G ≤ G.graphPower l := by
      calc
        G = G.graphPower 1 := G.graphPower_one.symm
        _ ≤ G.graphPower l := graphPower_mono le_rfl hl
    have hcard_le : G.edgeFinset.card ≤ (G.graphPower l).edgeFinset.card :=
      Finset.card_le_card (edgeFinset_mono hle_G)
    have hγ_pos :
        0 < 1 + (l : ℝ) * (((G.graphPower l).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ)) := by
      have hdiff : (0 : ℝ) ≤ ((G.graphPower l).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ) :=
        sub_nonneg.mpr (Nat.cast_le.mpr hcard_le)
      linarith [mul_nonneg (Nat.cast_nonneg l) hdiff]
    exact div_le_algebraicConnectivity_of_posSemidef_sub_graphPower G l hγ_pos
      (posSemidef_sub_graphPower_of_edgeCount G l)

/-- Edge-count distance-power lower bound on algebraic connectivity stated via `edgeFinset.card`:
on any nontrivial finite vertex set $V$, for every simple graph $G$ and every
$\ell \in \mathbb{N}$,
$$\frac{s_\ell(G)}{1 + \ell (e(G^{(\ell)}) - e(G))} \le a(G).$$ -/
theorem eccentLeCount_div_le_algebraicConnectivity_of_edgeCount
    {V : Type*} [Fintype V] [Nontrivial V] (G : SimpleGraph V) (l : ℕ)
    [Fintype G.edgeSet] [Fintype (G.graphPower l).edgeSet] :
    (eccentLeCount G l : ℝ) /
        (1 + (l : ℝ) * (((G.graphPower l).edgeFinset.card : ℝ) - (G.edgeFinset.card : ℝ))) ≤
      G.algebraicConnectivity := by
  simpa only [ncard_edgeSet_eq_card_edgeFinset] using
    eccentLeCount_div_le_algebraicConnectivity_of_ncard_edgeSet G l

/-! ### 2. Lu's Complement-Edge Corollary -/

/-- In any connected finite graph $G$, the $\mathrm{diam}(G)$-th distance power is complete:
$G^{(\mathrm{diam}(G))} = \top$. -/
theorem graphPower_diam_eq_top {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.graphPower G.diam = ⊤ := by
  have : Nonempty V := hG.nonempty
  have hediam : (G.diam : ℕ∞) = G.ediam :=
    G.natCast_diam_eq_ediam_iff.mpr (G.connected_iff_ediam_ne_top.mp hG)
  ext u v
  simp only [graphPower_adj, top_adj, and_iff_left_iff_imp]
  intro _
  rw [hediam]
  exact edist_le_ediam

/-- Lu's diameter and complement-edge lower bound on algebraic connectivity stated via
`Set.ncard`: for every connected simple graph $G$ on a nontrivial finite vertex set $V$,
$$\frac{|V|}{1 + \mathrm{diam}(G) \cdot e(G^c)} \le a(G).$$ -/
theorem card_div_le_algebraicConnectivity_of_ncard_compl_edgeSet
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    (Fintype.card V : ℝ) / (1 + (G.diam : ℝ) * (Gᶜ.edgeSet.ncard : ℝ)) ≤
      G.algebraicConnectivity := by
  classical
  have hmain := eccentLeCount_div_le_algebraicConnectivity_of_ncard_edgeSet G G.diam
  rw [eccentLeCount_diam hG, graphPower_diam_eq_top hG] at hmain
  have hsdiff : Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset \ G.edgeFinset := by
    ext e
    refine Sym2.ind (fun u v ↦ ?_) e
    simp [mem_edgeFinset, mem_edgeSet, compl_adj, Finset.mem_sdiff, ne_eq]
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := edgeFinset_mono le_top
  have hcompl_card :
      ((⊤ : SimpleGraph V).edgeSet.ncard : ℝ) - (G.edgeSet.ncard : ℝ) =
        (Gᶜ.edgeSet.ncard : ℝ) := by
    rw [ncard_edgeSet_eq_card_edgeFinset (⊤ : SimpleGraph V), ncard_edgeSet_eq_card_edgeFinset G,
      ncard_edgeSet_eq_card_edgeFinset Gᶜ, hsdiff, Finset.card_sdiff_of_subset hsub,
      Nat.cast_sub (Finset.card_le_card hsub)]
  rwa [hcompl_card] at hmain

/-- Lu's diameter and complement-edge lower bound on algebraic connectivity stated via
`edgeFinset.card`: for every connected simple graph $G$ on a nontrivial finite vertex set $V$,
$$\frac{|V|}{1 + \mathrm{diam}(G) \cdot e(G^c)} \le a(G).$$ -/
theorem card_div_le_algebraicConnectivity_of_compl_edgeFinset
    {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) [Fintype Gᶜ.edgeSet] :
    (Fintype.card V : ℝ) / (1 + (G.diam : ℝ) * (Gᶜ.edgeFinset.card : ℝ)) ≤
      G.algebraicConnectivity := by
  simpa only [ncard_edgeSet_eq_card_edgeFinset] using
    card_div_le_algebraicConnectivity_of_ncard_compl_edgeSet hG

/-! ### 3. Concrete Joint Non-Vacuity Witness on $P_4$ -/

/-- Concrete joint non-vacuity witness on the $4$-vertex path graph $P_4$: `pathGraph 4` is
connected on a nontrivial vertex set with $s_2(P_4) = 2$, $e(P_4) = 3$, $e(P_4^{(2)}) = 5$,
$\mathrm{diam}(P_4) = 3$, $e(P_4^c) = 3$, both the distance-power edge-count ratio at $\ell = 2$
and Lu's diameter-complement ratio evaluate to $2 / 5$, and $2 / 5 \le a(P_4)$. -/
theorem pathGraph_four_edgeCountBound_witness :
    (pathGraph 4).Connected ∧
      eccentLeCount (pathGraph 4) 2 = 2 ∧
      (pathGraph 4).edgeSet.ncard = 3 ∧
      ((pathGraph 4).graphPower 2).edgeSet.ncard = 5 ∧
      (pathGraph 4).diam = 3 ∧
      (pathGraph 4)ᶜ.edgeSet.ncard = 3 ∧
      (eccentLeCount (pathGraph 4) 2 : ℝ) /
          (1 + (2 : ℝ) *
            ((((pathGraph 4).graphPower 2).edgeSet.ncard : ℝ) -
              ((pathGraph 4).edgeSet.ncard : ℝ))) = 2 / 5 ∧
      (Fintype.card (Fin 4) : ℝ) /
          (1 + ((pathGraph 4).diam : ℝ) * ((pathGraph 4)ᶜ.edgeSet.ncard : ℝ)) = 2 / 5 ∧
      (2 : ℝ) / 5 ≤ (pathGraph 4).algebraicConnectivity := by
  classical
  have hconn : (pathGraph 4).Connected := connected_pathGraph.mpr (by decide)
  have hecc : eccentLeCount (pathGraph 4) 2 = 2 := by
    rw [eccentLeCount_def]
    have hfilt : (Finset.univ.filter fun u : Fin 4 ↦ (pathGraph 4).eccent u ≤ (2 : ℕ)) =
        {(1 : Fin 4), 2} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, eccent_le_iff, edist_pathGraph,
        Finset.mem_insert, Finset.mem_singleton]
      fin_cases u
      · refine ⟨fun h ↦ False.elim ?_, by decide⟩
        have h03 := h 3
        norm_num at h03
      · refine ⟨fun _ ↦ by decide, fun _ v ↦ ?_⟩
        fin_cases v <;> norm_num
      · refine ⟨fun _ ↦ by decide, fun _ v ↦ ?_⟩
        fin_cases v <;> norm_num
      · refine ⟨fun h ↦ False.elim ?_, by decide⟩
        have h30 := h 0
        norm_num at h30
    rw [hfilt]
    decide
  have hE1 : (pathGraph 4).edgeSet.ncard = 3 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    have hset : (pathGraph 4).edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
      ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      simp only [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
    rw [hset]
    decide
  have hE2 : ((pathGraph 4).graphPower 2).edgeSet.ncard = 5 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    have hset : ((pathGraph 4).graphPower 2).edgeFinset =
        {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3)} := by
      ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      simp only [mem_edgeFinset, mem_edgeSet, graphPower_adj, edist_pathGraph, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
    rw [hset]
    decide
  have hdiam : (pathGraph 4).diam = 3 := by
    have hediam : (pathGraph 4).ediam = 3 := by
      refine le_antisymm ?_ ?_
      · rw [ediam_le_iff]
        intro u v
        rw [edist_pathGraph]
        fin_cases u <;> fin_cases v <;> norm_num
      · have h03 : ((3 : ℕ) : ℕ∞) ≤ (pathGraph 4).edist 0 3 := by
          rw [edist_pathGraph]; norm_num
        exact h03.trans edist_le_ediam
    have hnat := (pathGraph 4).natCast_diam_eq_ediam_iff.mpr
      ((pathGraph 4).connected_iff_ediam_ne_top.mp hconn)
    rw [hediam] at hnat
    exact Nat.cast_injective hnat
  have hEc : (pathGraph 4)ᶜ.edgeSet.ncard = 3 := by
    rw [ncard_edgeSet_eq_card_edgeFinset]
    have hset : (pathGraph 4)ᶜ.edgeFinset = {s(0, 2), s(0, 3), s(1, 3)} := by
      ext e
      refine Sym2.ind (fun u v ↦ ?_) e
      simp only [mem_edgeFinset, mem_edgeSet, compl_adj, pathGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, Sym2.eq_iff]
      fin_cases u <;> fin_cases v <;> decide
    rw [hset]
    decide
  have hratio :
      (eccentLeCount (pathGraph 4) 2 : ℝ) /
          (1 + (2 : ℝ) *
            ((((pathGraph 4).graphPower 2).edgeSet.ncard : ℝ) -
              ((pathGraph 4).edgeSet.ncard : ℝ))) = 2 / 5 := by
    rw [hecc, hE2, hE1]
    norm_num
  have hlu_eq :
      (Fintype.card (Fin 4) : ℝ) /
          (1 + ((pathGraph 4).diam : ℝ) * ((pathGraph 4)ᶜ.edgeSet.ncard : ℝ)) = 2 / 5 := by
    rw [Fintype.card_fin, hdiam, hEc]
    norm_num
  have hbound : (2 : ℝ) / 5 ≤ (pathGraph 4).algebraicConnectivity := by
    have h := eccentLeCount_div_le_algebraicConnectivity_of_ncard_edgeSet (pathGraph 4) 2
    norm_num only [Nat.cast_ofNat] at h
    rwa [hratio] at h
  exact ⟨hconn, hecc, hE1, hE2, hdiam, hEc, hratio, hlu_eq, hbound⟩

end Papers.arxiv_2407_02535
