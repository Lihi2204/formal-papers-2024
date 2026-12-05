module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Paluch, Mateusz Wasylkiewicz,
   "Clique-free t-matchings in degree-bounded graphs", arXiv:2405.00429 (v1),
   https://arxiv.org/abs/2405.00429v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00429.NaiveSearchAndUnweighted
public import Papers.arxiv_2405_00429.DenseGadgetOpt
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unweighted Dense Speed-Up, Adjacent Weight Updates, and $K_{t+1}$--$K_{t,t}$ Overlap Search

This module completes the remaining running-time analysis theorems of Paluch and Wasylkiewicz
(`arXiv:2405.00429v1`, Section 6), all proved under standard Lean axioms:

1. **`dense_unweighted_speedup`** (Subsection 6.2): concrete $\mathcal{O}(\sqrt{n} m)$ unweighted
   reduction for bounded $K^p_2$-free $(2p - 2)$-matchings ($p \ge 3$) on `denseAuxGraph` with
   linear-size initial matching (`|M'_init| ≤ 3|V|`) and tightened Gabow work bound
   `≤ 6 √|V| |E|`.
2. **`adjacent_forbidden_weight_diff`** (Section 6): constructive edge-difference weight update
   identities and explicit $\mathcal{O}(t)$ symmetric-difference bounds for all overlapping
   forbidden-subgraph pairs (`adjacent_kt_weight_diff`, `adjacent_ktt_weight_diff`,
   `adjacent_kpq_weight_diff`, and unified `adjacent_forbidden_weight_diff`).
3. **`restricted_kt_ktt_overlap_linear_search`** (Subsection 6.3): structural reduction forcing
   $t = 3$ and $V(K_4) \subseteq V(K_{3,3})$ with $2+2$ class intersection, exact $\le 9$
   per-$K_{3,3}$ search via `findKtOverlappingKtt`, $\le 16$ per-cluster $K_{3,3}$ bound, and
   total $\mathcal{O}(m)$ enumeration via `findAllKtKttOverlaps` and `algFindKpq G 2 3`.

## Main declarations

- `Papers.arxiv_2405_00429.dense_unweighted_speedup`.
- `Papers.arxiv_2405_00429.subgraph_weight_diff`,
  `Papers.arxiv_2405_00429.adjacent_kt_weight_diff`,
  `Papers.arxiv_2405_00429.adjacent_ktt_weight_diff`,
  `Papers.arxiv_2405_00429.adjacent_kpq_weight_diff`,
  `Papers.arxiv_2405_00429.adjacent_forbidden_weight_diff`.
- `Papers.arxiv_2405_00429.ktCandidatesInKtt`,
  `Papers.arxiv_2405_00429.findKtOverlappingKtt`,
  `Papers.arxiv_2405_00429.findAllKtKttOverlaps`,
  `Papers.arxiv_2405_00429.ktt_overlap_cluster_card_le`,
  `Papers.arxiv_2405_00429.ktt_card_le_of_isBounded`,
  `Papers.arxiv_2405_00429.restricted_kt_ktt_overlap_linear_search`.

## Source correspondence

`running.tex` (`arXiv:2405.00429v1`), Section 6:
Subsection 6.2 (`lem:running-minimum-cardinality`, `lem:running-bounded-degree` for $q = 2$),
Section 6 paragraph on $\mathcal{O}(t)$ weight differences (`adjacent_forbidden_weight_diff`),
and Subsection 6.3 paragraph on finding all overlapping $(K_{t+1}, K_{t,t})$ pairs in
$\mathcal{O}(m)$ time (`restricted_kt_ktt_overlap_linear_search`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Graph Finset
open scoped Graph

/-! ### 1. Concrete $\mathcal{O}(\sqrt{n} m)$ Unweighted Speed-Up for Dense $K^p_2$ Gadgets -/

section DenseUnweightedSpeedup

variable {V : Type*}

private lemma edgeSetWeight_unitEdgeWeight (M : Finset (Sym2 V)) :
    SimpleGraph.edgeSetWeight (unitEdgeWeight V) M = (M.card : ℝ) := by
  simp [SimpleGraph.edgeSetWeight_def]

private lemma isMaxWeightPartiteFree_unitEdgeWeight_iff [DecidableEq V] {G : SimpleGraph V}
    {p q t : ℕ} {M : Finset (Sym2 V)} :
    IsMaxWeightPartiteFreeTMatching G p q t (unitEdgeWeight V) M ↔
      G.IsPartiteFreeTMatching p q t M ∧
        ∀ K : Finset (Sym2 V), G.IsPartiteFreeTMatching p q t K → K.card ≤ M.card := by
  refine and_congr_right fun _ ↦ forall₂_congr fun K _ ↦ ?_
  rw [edgeSetWeight_unitEdgeWeight, edgeSetWeight_unitEdgeWeight]
  exact_mod_cast Iff.rfl

private lemma gabowWork_le_six_sqrt_of_dense_bounds {α β : Type*} {G' : Graph α β}
    [Fintype V(G')] [Fintype G'.edgeSet] [G'.Loopless] {M'_init : Finset E(G')} {n m : ℕ}
    (hM_card : M'_init.card ≤ 3 * n) (hE_card : Fintype.card E(G') ≤ 2 * m) :
    gabowUnweightedWork G' (tightenedUpper G' M'_init) ≤ 6 * Real.sqrt (n : ℝ) * (m : ℝ) := by
  rw [gabowUnweightedWork_def]
  have hsum : (∑ v : V(G'), (tightenedUpper G' M'_init v : ℝ)) ≤ 9 * (n : ℝ) := by
    have h1 := sum_tightenedUpper G' M'_init
    have h2 : ∑ v : V(G'), tightenedUpper G' M'_init v ≤ 9 * n := by omega
    exact_mod_cast h2
  have hsqrt : Real.sqrt (∑ v : V(G'), (tightenedUpper G' M'_init v : ℝ)) ≤
      3 * Real.sqrt (n : ℝ) := by
    calc Real.sqrt (∑ v : V(G'), (tightenedUpper G' M'_init v : ℝ))
        ≤ Real.sqrt (9 * (n : ℝ)) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt 9 * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9) _
      _ = 3 * Real.sqrt (n : ℝ) := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have he_cast : (Fintype.card E(G') : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hE_card
  calc Real.sqrt (∑ v : V(G'), (tightenedUpper G' M'_init v : ℝ)) * (Fintype.card E(G') : ℝ)
      ≤ (3 * Real.sqrt (n : ℝ)) * (2 * (m : ℝ)) :=
        mul_le_mul hsqrt he_cast (Nat.cast_nonneg _)
          (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = 6 * Real.sqrt (n : ℝ) * (m : ℝ) := by ring

/-- Concrete `O(\sqrt{n} m)` unweighted reduction for bounded `K^p_2`-free `(2 * p - 2)`-matchings
(`3 ≤ p`) on `denseAuxGraph`: there exists a linear-size initial `(l, b)`-matching `M'_init`
(`|M'_init| ≤ 3|V|`), the tightened-capacity Gabow work is at most `6 √|V| |E|`, and every
minimum-cardinality `(l, tightenedUpper ... M'_init)`-matching yields a `K^p_2`-covering
co-`(2 * p - 2)`-matching `Mbar` whose complement `G.edgeFinset \ Mbar` is a maximum-cardinality
`K^p_2`-free `(2 * p - 2)`-matching of `G`. -/
theorem dense_unweighted_speedup {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2)) :
    let w := unitEdgeWeight V
    let G' := denseAuxGraph G p w
    let l := denseLower G p w
    let b := denseUpper G p w
    ∃ M'_init : Finset E(G'), G'.IsIntervalMatching l b M'_init ∧
      M'_init.card ≤ 3 * Fintype.card V ∧
      gabowUnweightedWork G' (tightenedUpper G' M'_init) ≤
        6 * Real.sqrt (Fintype.card V : ℝ) * (G.edgeFinset.card : ℝ) ∧
      (∃ N' : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) N' ∧
        ∀ K : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) K →
          N'.card ≤ K.card) ∧
      ∀ N' : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) N' →
        (∀ K : Finset E(G'), G'.IsIntervalMatching l (tightenedUpper G' M'_init) K →
          N'.card ≤ K.card) →
        ∃ Mbar : Finset (Sym2 V), G.IsPartiteCoveringCoTMatching p 2 (2 * p - 2) Mbar ∧
          G.IsPartiteFreeTMatching p 2 (2 * p - 2) (G.edgeFinset \ Mbar) ∧
          ∀ K : Finset (Sym2 V), G.IsPartiteFreeTMatching p 2 (2 * p - 2) K →
            K.card ≤ (G.edgeFinset \ Mbar).card := by
  set w := unitEdgeWeight V
  set G' := denseAuxGraph G p w
  set l := denseLower G p w
  set b := denseUpper G p w
  have hw_ind := isPartiteVertexInduced_unitEdgeWeight G p 2
  obtain ⟨M'_init, hM'_init, hM'_card⟩ := dense_exists_linear_card_intervalMatching hp hb w
  have hE_le := denseAuxGraph_card_edges_le_two_mul hp hb hw_ind
  obtain ⟨hex_min, hto_min, _⟩ := tightenedUpper_minCard_and_work hM'_init
  refine ⟨M'_init, hM'_init, hM'_card,
    gabowWork_le_six_sqrt_of_dense_bounds hM'_card hE_le, hex_min, fun N' hN' hmin' ↦ ?_⟩
  have hN'_min := hto_min N' hN' hmin'
  have hN'_minWt : IsMinWeightIntervalMatching G' l b (denseWeight G p w) N' :=
    (dense_isMinWeightIntervalMatching_iff_minCard hp hb
      (fun e _ ↦ unitEdgeWeight_apply e)).mpr hN'_min
  obtain ⟨Mbar, hMcov, _, hMmax, _⟩ := dense_minWeight_matching_to_maxWeight_partiteFree hp hb
    (isNonnegWeight_unitEdgeWeight G) hw_ind hN'_minWt
  obtain ⟨hMfree, hMopt⟩ := isMaxWeightPartiteFree_unitEdgeWeight_iff.mp hMmax
  exact ⟨Mbar, hMcov.1, hMfree, hMopt⟩

end DenseUnweightedSpeedup

/-! ### 2. Weight Differences Between Overlapping Non-Dense Forbidden Subgraphs -/

section AdjacentWeightDiff

variable {V : Type*}

/-- Generic edge-set weight difference identity: the difference between the total weights of `E₂`
and `E₁` equals the weight of edges in `E₂ \ E₁` minus the weight of edges in `E₁ \ E₂`. -/
theorem subgraph_weight_diff [DecidableEq V] (E₁ E₂ : Finset (Sym2 V)) (w : Sym2 V → ℝ) :
    SimpleGraph.edgeSetWeight w E₂ - SimpleGraph.edgeSetWeight w E₁ =
      SimpleGraph.edgeSetWeight w (E₂ \ E₁) - SimpleGraph.edgeSetWeight w (E₁ \ E₂) := by
  rw [SimpleGraph.edgeSetWeight_def, SimpleGraph.edgeSetWeight_def,
    SimpleGraph.edgeSetWeight_def, SimpleGraph.edgeSetWeight_def]
  have h1 := Finset.sum_sdiff (f := w) (Finset.inter_subset_left : E₁ ∩ E₂ ⊆ E₁)
  have h2 := Finset.sum_sdiff (f := w) (Finset.inter_subset_right : E₁ ∩ E₂ ⊆ E₂)
  rw [Finset.sdiff_inter_self_left] at h1
  rw [Finset.sdiff_inter_self_right] at h2
  linarith

private lemma kt_sdiff_edges_card_le {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (hb : IsBoundedGraph G t)
    {H₁ H₂ : G.EquipartiteSubgraph (t + 1) 1} (hne : H₁ ≠ H₂)
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    (H₁.verts \ H₂.verts).card = 1 ∧ (H₁.edges \ H₂.edges).card ≤ t := by
  obtain ⟨hcard_inter, _, u₁, hu₁, _, _, hu₁_not, _, h1eq, _⟩ :=
    cliques_kt_overlap hb hne hinter
  have hv1 : (H₁.verts \ H₂.verts).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_inter H₁.verts H₂.verts
    have h1v : H₁.verts.card = t + 1 := H₁.card_verts.trans (Nat.mul_one _)
    omega
  refine ⟨hv1, ?_⟩
  have hsub : H₁.edges \ H₂.edges ⊆ H₁.edges.filter fun e ↦ u₁ ∈ e := by
    intro e he
    obtain ⟨he₁, he₂⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_filter.mpr ⟨he₁, ?_⟩
    by_contra hu₁e
    induction e using Sym2.ind with
    | _ x y =>
      have hx_mem : x ∈ H₁.verts := EquipartiteSubgraph.mem_verts_of_mem_edges he₁
        (Sym2.mem_mk_left x y)
      have hy_mem : y ∈ H₁.verts := EquipartiteSubgraph.mem_verts_of_mem_edges he₁
        (Sym2.mem_mk_right x y)
      have hne_xy : x ≠ y := fun h ↦ by
        subst h
        exact EquipartiteSubgraph.not_isDiag_of_mem_edges he₁ (Sym2.mk_isDiag_iff.mpr rfl)
      have hxu₁ : x ≠ u₁ := fun h ↦ hu₁e (h ▸ Sym2.mem_mk_left x y)
      have hyu₁ : y ≠ u₁ := fun h ↦ hu₁e (h ▸ Sym2.mem_mk_right x y)
      rw [h1eq, Finset.mem_insert] at hx_mem hy_mem
      have hx2 : x ∈ H₂.verts := (Finset.mem_inter.mp (hx_mem.resolve_left hxu₁)).2
      have hy2 : y ∈ H₂.verts := (Finset.mem_inter.mp (hy_mem.resolve_left hyu₁)).2
      obtain ⟨cx, hcx, hxc⟩ := EquipartiteSubgraph.mem_verts.mp hx2
      obtain ⟨cy, hcy, hyc⟩ := EquipartiteSubgraph.mem_verts.mp hy2
      have hcne : cx ≠ cy := by
        rintro rfl
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (H₂.card_mem cx hcx)
        rw [hz, Finset.mem_singleton] at hxc hyc
        exact hne_xy (hxc.trans hyc.symm)
      exact he₂ (EquipartiteSubgraph.mk_mem_edges.mpr ⟨cx, hcx, cy, hcy, hcne, hxc, hyc⟩)
  have hdeg : (H₁.edges.filter fun e ↦ u₁ ∈ e).card = t := by
    rw [H₁.degree_in_edges hu₁]; omega
  exact (Finset.card_le_card hsub).trans_eq hdeg

/-- Constructive `O(t)` weight-update identity for overlapping `(t + 1)`-cliques in a `t`-bounded
graph: `H₁` and `H₂` differ by `1` vertex each, at most `t` edges each, and `H₂.weight w` equals
`H₁.weight w + edgeSetWeight w (H₂.edges \ H₁.edges) - edgeSetWeight w (H₁.edges \ H₂.edges)`. -/
theorem adjacent_kt_weight_diff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (hb : IsBoundedGraph G t) (w : Sym2 V → ℝ)
    {H₁ H₂ : G.EquipartiteSubgraph (t + 1) 1} (hne : H₁ ≠ H₂)
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    (H₁.verts \ H₂.verts).card = 1 ∧ (H₂.verts \ H₁.verts).card = 1 ∧
      (H₁.edges \ H₂.edges).card ≤ t ∧ (H₂.edges \ H₁.edges).card ≤ t ∧
      H₂.weight w = H₁.weight w + SimpleGraph.edgeSetWeight w (H₂.edges \ H₁.edges) -
        SimpleGraph.edgeSetWeight w (H₁.edges \ H₂.edges) := by
  have h1 := kt_sdiff_edges_card_le hb hne hinter
  have h2 := kt_sdiff_edges_card_le hb hne.symm (Finset.inter_comm H₁.verts H₂.verts ▸ hinter)
  refine ⟨h1.1, h2.1, h1.2, h2.2, ?_⟩
  have hdiff := subgraph_weight_diff H₁.edges H₂.edges w
  rw [EquipartiteSubgraph.weight_def, EquipartiteSubgraph.weight_def,
    ← SimpleGraph.edgeSetWeight_def, ← SimpleGraph.edgeSetWeight_def]
  linarith

private lemma ktt_sdiff_verts_edges_card_le {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {H₁ H₂ : G.EquipartiteSubgraph 2 t} (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    (H₁.verts \ H₂.verts).card ≤ 2 ∧ (H₁.edges \ H₂.edges).card ≤ 2 * t := by
  have hv_le := card_sdiff_kpq_le_two_of_two (by omega : 2 ≤ t) hb hinter
  refine ⟨hv_le, ?_⟩
  obtain ⟨A₁, B₁, hAB₁, h1⟩ := Finset.card_eq_two.mp H₁.card_classes
  obtain ⟨A₂, B₂, hAB₂, h2⟩ := Finset.card_eq_two.mp H₂.card_classes
  have hmem₁ : A₁ ∈ H₁.classes ∧ B₁ ∈ H₁.classes := by rw [h1]; simp
  have hmem₂ : A₂ ∈ H₂.classes ∧ B₂ ∈ H₂.classes := by rw [h2]; simp
  have hverts₁ : H₁.verts = A₁ ∪ B₁ := by
    rw [H₁.verts_eq_biUnion, h1]; simp [Finset.biUnion_insert]
  have hedge_cover : ∀ {X Y : Finset V}, H₂.classes = {X, Y} → X ≠ Y →
      t - 1 ≤ (A₁ ∩ X).card → t - 1 ≤ (B₁ ∩ Y).card →
      (H₁.edges \ H₂.edges).card ≤ 2 * t := by
    intro X Y h2' hXY hAX hBY
    have hXmem : X ∈ H₂.classes := by rw [h2']; simp
    have hYmem : Y ∈ H₂.classes := by rw [h2']; simp
    let D := (A₁ \ X) ∪ (B₁ \ Y)
    have hDA : (A₁ \ X).card ≤ 1 := by
      have h1sum := Finset.card_sdiff_add_card_inter A₁ X
      rw [H₁.card_mem A₁ hmem₁.1] at h1sum; omega
    have hDB : (B₁ \ Y).card ≤ 1 := by
      have h2sum := Finset.card_sdiff_add_card_inter B₁ Y
      rw [H₁.card_mem B₁ hmem₁.2] at h2sum; omega
    have hD_card : D.card ≤ 2 := (Finset.card_union_le _ _).trans (by omega)
    have hD_sub : D ⊆ H₁.verts := Finset.union_subset
      (Finset.sdiff_subset.trans (hverts₁ ▸ Finset.subset_union_left))
      (Finset.sdiff_subset.trans (hverts₁ ▸ Finset.subset_union_right))
    have hsub : H₁.edges \ H₂.edges ⊆ D.biUnion fun v ↦ H₁.edges.filter fun e ↦ v ∈ e := by
      intro e he
      obtain ⟨he₁, he₂⟩ := Finset.mem_sdiff.mp he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨c₁, hc₁, c₂, hc₂, hc12, hu₁, hv₂⟩ := EquipartiteSubgraph.mk_mem_edges.mp he₁
        rw [h1, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
        have hor : (u ∈ A₁ ∧ v ∈ B₁) ∨ (u ∈ B₁ ∧ v ∈ A₁) := by
          rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
          · exact absurd rfl hc12
          · exact Or.inl ⟨hu₁, hv₂⟩
          · exact Or.inr ⟨hu₁, hv₂⟩
          · exact absurd rfl hc12
        have hstep : ∀ {a b : V}, s(a, b) ∉ H₂.edges → a ∈ A₁ → b ∈ B₁ →
            a ∈ D ∨ b ∈ D := fun {a b} hnot ha hb ↦ by
          by_cases haX : a ∈ X
          · by_cases hbY : b ∈ Y
            · exact absurd (EquipartiteSubgraph.mk_mem_edges.mpr
                ⟨X, hXmem, Y, hYmem, hXY, haX, hbY⟩) hnot
            · exact Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb, hbY⟩))
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, haX⟩))
        rcases hor with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
        · rcases hstep he₂ huA hvB with huD | hvD
          · exact Finset.mem_biUnion.mpr ⟨u, huD, Finset.mem_filter.mpr
              ⟨he₁, Sym2.mem_mk_left u v⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨v, hvD, Finset.mem_filter.mpr
              ⟨he₁, Sym2.mem_mk_right u v⟩⟩
        · rcases hstep (by rwa [Sym2.eq_swap]) hvA huB with hvD | huD
          · exact Finset.mem_biUnion.mpr ⟨v, hvD, Finset.mem_filter.mpr
              ⟨he₁, Sym2.mem_mk_right u v⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨u, huD, Finset.mem_filter.mpr
              ⟨he₁, Sym2.mem_mk_left u v⟩⟩
    calc (H₁.edges \ H₂.edges).card
        ≤ (D.biUnion fun v ↦ H₁.edges.filter fun e ↦ v ∈ e).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ D, (H₁.edges.filter fun e ↦ v ∈ e).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ D, t := Finset.sum_congr rfl fun v hv ↦ by
          rw [H₁.degree_in_edges (hD_sub hv)]; omega
      _ = D.card * t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * t := Nat.mul_le_mul_right t hD_card
  rcases cliques_ktt_overlap ht hb hinter h1 h2 with ⟨hAX, hBY, _⟩ | ⟨hAY, hBX, _⟩
  · exact hedge_cover h2 hAB₂ hAX hBY
  · exact hedge_cover (by rw [h2, Finset.pair_comm]) hAB₂.symm hAY hBX

/-- Constructive `O(t)` weight-update identity for overlapping `K_{t,t}` subgraphs (`3 ≤ t`) in
a `t`-bounded graph: `H₁` and `H₂` differ by at most `2` vertices each, at most `2 * t` edges
each, and `H₂.weight w` equals
`H₁.weight w + edgeSetWeight w (H₂.edges \ H₁.edges) - edgeSetWeight w (H₁.edges \ H₂.edges)`. -/
theorem adjacent_ktt_weight_diff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t) (w : Sym2 V → ℝ)
    {H₁ H₂ : G.EquipartiteSubgraph 2 t} (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    (H₁.verts \ H₂.verts).card ≤ 2 ∧ (H₂.verts \ H₁.verts).card ≤ 2 ∧
      (H₁.edges \ H₂.edges).card ≤ 2 * t ∧ (H₂.edges \ H₁.edges).card ≤ 2 * t ∧
      H₂.weight w = H₁.weight w + SimpleGraph.edgeSetWeight w (H₂.edges \ H₁.edges) -
        SimpleGraph.edgeSetWeight w (H₁.edges \ H₂.edges) := by
  have h1 := ktt_sdiff_verts_edges_card_le ht hb hinter
  have h2 := ktt_sdiff_verts_edges_card_le ht hb (Finset.inter_comm H₁.verts H₂.verts ▸ hinter)
  refine ⟨h1.1, h2.1, h1.2, h2.2, ?_⟩
  have hdiff := subgraph_weight_diff H₁.edges H₂.edges w
  rw [EquipartiteSubgraph.weight_def, EquipartiteSubgraph.weight_def,
    ← SimpleGraph.edgeSetWeight_def, ← SimpleGraph.edgeSetWeight_def]
  linarith

/-- Constructive `O(t)` weight-update identity for distinct overlapping non-dense `K^p_q`
subgraphs (`3 ≤ p`, `2 ≤ q`, `t = (p - 1) * q`, and `H₁.verts ≠ H₂.verts`) in a `t`-bounded graph:
`H₁` and `H₂` differ by `1` vertex each, at most `(p - 1) * q` edges each, and `H₂.weight w` equals
`H₁.weight w + edgeSetWeight w (H₂.edges \ H₁.edges) - edgeSetWeight w (H₁.edges \ H₂.edges)`. -/
theorem adjacent_kpq_weight_diff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p q : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
    (hb : IsBoundedGraph G ((p - 1) * q)) (w : Sym2 V → ℝ)
    {H₁ H₂ : G.EquipartiteSubgraph p q} (hne : H₁ ≠ H₂)
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) (hveq : H₁.verts ≠ H₂.verts) :
    (H₁.verts \ H₂.verts).card = 1 ∧ (H₂.verts \ H₁.verts).card = 1 ∧
      (H₁.edges \ H₂.edges).card ≤ (p - 1) * q ∧ (H₂.edges \ H₁.edges).card ≤ (p - 1) * q ∧
      H₂.weight w = H₁.weight w + SimpleGraph.edgeSetWeight w (H₂.edges \ H₁.edges) -
        SimpleGraph.edgeSetWeight w (H₁.edges \ H₂.edges) := by
  have hpart : (H₁.verts \ H₂.verts).card = 1 ∧ (H₂.verts \ H₁.verts).card = 1 ∧
      (H₁.classes ∩ H₂.classes).card = p - 1 := by
    by_cases hq3 : 3 ≤ q
    · obtain ⟨hv1, hv2, hc, _⟩ := partite_overlap_ge_three hp hq3 hb hne hinter
      exact ⟨hv1, hv2, hc⟩
    · obtain rfl : q = 2 := by omega
      have hb2 : IsBoundedGraph G (2 * p - 2) := by
        rwa [show (p - 1) * 2 = 2 * p - 2 by omega] at hb
      rcases partite_two_overlap hp hb2 hne hinter with ⟨hv1, hv2, hc⟩ | ⟨hEq, _⟩
      · exact ⟨hv1, hv2, hc⟩
      · exact absurd hEq hveq
  obtain ⟨hv1, hv2, hc⟩ := hpart
  obtain ⟨u₁, u₂, c₁, _, _, _, _, _, hc₁, _, _, _, _, _, hEd1, hEd2⟩ :=
    partite_overlap_one_class_diff hv1 hc
  have hScard : (H₁.verts \ c₁).card = (p - 1) * q := by
    rw [Finset.card_sdiff_of_subset (fun _ ↦ EquipartiteSubgraph.mem_verts_of_mem hc₁),
      H₁.card_verts, H₁.card_mem c₁ hc₁, Nat.mul_sub_right_distrib, Nat.one_mul]
  have he1 : (H₁.edges \ H₂.edges).card ≤ (p - 1) * q := by
    rw [hEd1]; exact Finset.card_image_le.trans_eq hScard
  have he2 : (H₂.edges \ H₁.edges).card ≤ (p - 1) * q := by
    rw [hEd2]; exact Finset.card_image_le.trans_eq hScard
  refine ⟨hv1, hv2, he1, he2, ?_⟩
  have hdiff := subgraph_weight_diff H₁.edges H₂.edges w
  rw [EquipartiteSubgraph.weight_def, EquipartiteSubgraph.weight_def,
    ← SimpleGraph.edgeSetWeight_def, ← SimpleGraph.edgeSetWeight_def]
  linarith

private lemma kt_ktt_sdiff_cards {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t)
    {H₁ : G.EquipartiteSubgraph (t + 1) 1} {H₂ : G.EquipartiteSubgraph 2 t}
    (hinter : (H₁.verts ∩ H₂.verts).Nonempty) :
    (H₁.verts \ H₂.verts).card ≤ 2 ∧ (H₂.verts \ H₁.verts).card ≤ 2 ∧
      (H₁.edges \ H₂.edges).card ≤ 2 * t ∧ (H₂.edges \ H₁.edges).card ≤ 2 * t := by
  obtain ⟨rfl, hsub, hAB⟩ := cliques_kt_ktt_overlap ht hb hinter
  obtain ⟨A, B, _, h2⟩ := Finset.card_eq_two.mp H₂.card_classes
  obtain ⟨_, _, _, K, _, hKedges⟩ := hAB A B h2
  have h1v : H₁.verts.card = 4 := H₁.card_verts
  have h2v : H₂.verts.card = 6 := H₂.card_verts
  have hv1 : (H₁.verts \ H₂.verts).card ≤ 2 := by
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.card_empty]; decide
  have hv2 : (H₂.verts \ H₁.verts).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hsub, h1v, h2v]
  have h1e : H₁.edges.card = 6 := by have := H₁.two_mul_card_edges; omega
  have h2e : H₂.edges.card = 9 := by have := H₂.two_mul_card_edges; omega
  have hKe : K.edges.card = 4 := by have := K.two_mul_card_edges; omega
  have hinter_e : (H₁.edges ∩ H₂.edges).card = 4 := hKedges ▸ hKe
  have he1 : (H₁.edges \ H₂.edges).card ≤ 2 * 3 := by
    have := Finset.card_sdiff_add_card_inter H₁.edges H₂.edges; omega
  have he2 : (H₂.edges \ H₁.edges).card ≤ 2 * 3 := by
    have := Finset.card_sdiff_add_card_inter H₂.edges H₁.edges
    rw [Finset.inter_comm] at this; omega
  exact ⟨hv1, hv2, he1, he2⟩

/-- Unified `O(t)` weight-update identity for all distinct overlapping forbidden subgraphs in the
restricted `t`-matching problem (`3 ≤ t`): vertex sets differ by at most `2` vertices each, edge
sets differ by at most `2 * t` edges each, and `F₂.weight w` equals
`F₁.weight w + edgeSetWeight w (F₂.edges \ F₁.edges) - edgeSetWeight w (F₁.edges \ F₂.edges)`. -/
theorem adjacent_forbidden_weight_diff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t) (w : Sym2 V → ℝ)
    {F₁ F₂ : ForbiddenRestricted G t} (hne : F₁ ≠ F₂)
    (hinter : (F₁.verts ∩ F₂.verts).Nonempty) :
    (F₁.verts \ F₂.verts).card ≤ 2 ∧ (F₂.verts \ F₁.verts).card ≤ 2 ∧
      (F₁.edges \ F₂.edges).card ≤ 2 * t ∧ (F₂.edges \ F₁.edges).card ≤ 2 * t ∧
      F₂.weight w = F₁.weight w + SimpleGraph.edgeSetWeight w (F₂.edges \ F₁.edges) -
        SimpleGraph.edgeSetWeight w (F₁.edges \ F₂.edges) := by
  have hdiff : F₂.weight w = F₁.weight w + SimpleGraph.edgeSetWeight w (F₂.edges \ F₁.edges) -
      SimpleGraph.edgeSetWeight w (F₁.edges \ F₂.edges) := by
    have h := subgraph_weight_diff F₁.edges F₂.edges w
    cases F₁ <;> cases F₂ <;> simp only [ForbiddenRestricted.weight_kt,
      ForbiddenRestricted.weight_ktt, ForbiddenRestricted.edges_kt,
      ForbiddenRestricted.edges_ktt, EquipartiteSubgraph.weight_def,
      ← SimpleGraph.edgeSetWeight_def] at h ⊢ <;> linarith
  cases F₁ with
  | kt H₁ =>
    cases F₂ with
    | kt H₂ =>
      have hneH : H₁ ≠ H₂ := fun h ↦ hne (congrArg ForbiddenRestricted.kt h)
      obtain ⟨hv1, hv2, he1, he2, _⟩ := adjacent_kt_weight_diff hb w hneH hinter
      simp only [ForbiddenRestricted.verts_kt, ForbiddenRestricted.edges_kt]
      exact ⟨by omega, by omega, by omega, by omega, hdiff⟩
    | ktt H₂ =>
      obtain ⟨hv1, hv2, he1, he2⟩ := kt_ktt_sdiff_cards ht hb hinter
      exact ⟨hv1, hv2, he1, he2, hdiff⟩
  | ktt H₁ =>
    cases F₂ with
    | kt H₂ =>
      obtain ⟨hv2, hv1, he2, he1⟩ :=
        kt_ktt_sdiff_cards ht hb (Finset.inter_comm H₁.verts H₂.verts ▸ hinter)
      exact ⟨hv1, hv2, he1, he2, hdiff⟩
    | ktt H₂ =>
      obtain ⟨hv1, hv2, he1, he2, _⟩ := adjacent_ktt_weight_diff ht hb w hinter
      exact ⟨hv1, hv2, he1, he2, hdiff⟩

end AdjacentWeightDiff

/-! ### 3. Linear-Time Search for Overlapping $(K_{t+1}, K_{t,t})$ Pairs -/

section RestrictedKtKttLinearSearch

variable {V : Type*}

/-- Candidate 4-element vertex subsets formed by combining a 2-element subset of `A` and a
2-element subset of `B`. -/
def ktCandidatesInKtt [DecidableEq V] (A B : Finset V) : Finset (Finset V) :=
  ((A.powersetCard 2) ×ˢ (B.powersetCard 2)).image fun p ↦ p.1 ∪ p.2

/-- Definitional unfolding of `ktCandidatesInKtt`. -/
theorem ktCandidatesInKtt_def [DecidableEq V] (A B : Finset V) :
    ktCandidatesInKtt A B =
      ((A.powersetCard 2) ×ˢ (B.powersetCard 2)).image fun p ↦ p.1 ∪ p.2 := by
  unfold ktCandidatesInKtt; rfl

/-- Membership characterization for `ktCandidatesInKtt`. -/
@[simp]
theorem mem_ktCandidatesInKtt [DecidableEq V] {A B S : Finset V} :
    S ∈ ktCandidatesInKtt A B ↔ ∃ P ∈ A.powersetCard 2, ∃ Q ∈ B.powersetCard 2, S = P ∪ Q := by
  rw [ktCandidatesInKtt_def, Finset.mem_image]
  simp only [Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨P, Q, ⟨hP, hQ⟩, hS⟩ ↦ ⟨P, hP, Q, hQ, hS.symm⟩,
    fun ⟨P, hP, Q, hQ, hS⟩ ↦ ⟨P, Q, ⟨hP, hQ⟩, hS.symm⟩⟩

/-- `ktCandidatesInKtt A B` has cardinality at most `Nat.choose A.card 2 * Nat.choose B.card 2`. -/
theorem ktCandidatesInKtt_card_le [DecidableEq V] (A B : Finset V) :
    (ktCandidatesInKtt A B).card ≤ Nat.choose A.card 2 * Nat.choose B.card 2 := by
  rw [ktCandidatesInKtt_def]
  exact Finset.card_image_le.trans_eq (by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard])

/-- Symmetry of `ktCandidatesInKtt` in its two class arguments. -/
theorem ktCandidatesInKtt_comm [DecidableEq V] (A B : Finset V) :
    ktCandidatesInKtt A B = ktCandidatesInKtt B A := by
  ext S; simp only [mem_ktCandidatesInKtt]
  exact ⟨fun ⟨P, hP, Q, hQ, hS⟩ ↦ ⟨Q, hQ, P, hP, hS.trans (Finset.union_comm P Q)⟩,
    fun ⟨Q, hQ, P, hP, hS⟩ ↦ ⟨P, hP, Q, hQ, hS.trans (Finset.union_comm Q P)⟩⟩

/-- Constant-time enumeration of all `K_4` subgraphs overlapping a given `K_{3,3}` subgraph `H₂`,
inspecting the 9 candidate 4-element subsets formed by choosing 2 vertices from each color class of
`H₂`. -/
noncomputable def findKtOverlappingKtt (G : SimpleGraph V) [DecidableEq V]
    (H₂ : G.EquipartiteSubgraph 2 3) : Finset (G.EquipartiteSubgraph 4 1) :=
  let h2 := Finset.card_eq_two.mp H₂.card_classes
  let A := h2.choose
  let B := h2.choose_spec.choose
  @Finset.image _ _ (EquipartiteSubgraph.instDecidableEqEquipartiteSubgraph G 4 1)
    (fun S ↦ (EquipartiteSubgraph.cliqueEquiv (by decide : 1 ≤ 3)).symm
      ⟨S.1, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp S.2 |>.2⟩)
    ((@Finset.filter _ (fun S ↦ G.IsNClique 4 S) (Classical.decPred _)
      (ktCandidatesInKtt A B)).attach)

private lemma ktt_classes_pair_eq [DecidableEq V] {G : SimpleGraph V}
    {H₂ : G.EquipartiteSubgraph 2 3} {A B A' B' : Finset V}
    (h1 : H₂.classes = {A, B}) (h2 : H₂.classes = {A', B'}) :
    (A = A' ∧ B = B') ∨ (A = B' ∧ B = A') := by
  have hne : A ≠ B := by
    rintro rfl; have hc := H₂.card_classes; rw [h1, Finset.pair_eq_singleton] at hc; simp at hc
  have hne' : A' ≠ B' := by
    rintro rfl; have hc := H₂.card_classes; rw [h2, Finset.pair_eq_singleton] at hc; simp at hc
  have hA : A ∈ ({A', B'} : Finset (Finset V)) := by rw [← h2, h1]; simp
  have hB : B ∈ ({A', B'} : Finset (Finset V)) := by rw [← h2, h1]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact absurd rfl hne
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hne

/-- Definitional unfolding of `findKtOverlappingKtt` for any `{A, B}` representation of
`H₂.classes`. -/
theorem findKtOverlappingKtt_def (G : SimpleGraph V) [DecidableEq V]
    {H₂ : G.EquipartiteSubgraph 2 3} {A B : Finset V} (hAB : H₂.classes = {A, B}) :
    findKtOverlappingKtt G H₂ =
      @Finset.image _ _ (EquipartiteSubgraph.instDecidableEqEquipartiteSubgraph G 4 1)
        (fun S ↦ (EquipartiteSubgraph.cliqueEquiv (by decide : 1 ≤ 3)).symm
          ⟨S.1, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp S.2 |>.2⟩)
        ((@Finset.filter _ (fun S ↦ G.IsNClique 4 S) (Classical.decPred _)
          (ktCandidatesInKtt A B)).attach) := by
  have h2 := Finset.card_eq_two.mp H₂.card_classes
  set A₀ := h2.choose
  set B₀ := h2.choose_spec.choose
  have h0 : H₂.classes = {A₀, B₀} := h2.choose_spec.choose_spec.2
  unfold findKtOverlappingKtt
  dsimp only
  rcases ktt_classes_pair_eq h0 hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · have hcomm : ktCandidatesInKtt h2.choose h2.choose_spec.choose = ktCandidatesInKtt B₀ A₀ :=
      ktCandidatesInKtt_comm A₀ B₀
    ext H
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      @Finset.mem_filter _ _ (Classical.decPred _), hcomm]

/-- Every `H₁ ∈ findKtOverlappingKtt G H₂` is a `K_4` overlapping `H₂` (with `H₁.verts ⊆ H₂.verts`),
and in a `3`-bounded graph `findKtOverlappingKtt G H₂` captures every `K_4` sharing a vertex with
`H₂`. -/
theorem mem_findKtOverlappingKtt_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hb : IsBoundedGraph G 3) {H₂ : G.EquipartiteSubgraph 2 3}
    {H₁ : G.EquipartiteSubgraph 4 1} :
    H₁ ∈ findKtOverlappingKtt G H₂ ↔ (H₁.verts ∩ H₂.verts).Nonempty := by
  classical
  obtain ⟨A, B, _, hAB⟩ := Finset.card_eq_two.mp H₂.card_classes
  rw [findKtOverlappingKtt_def G hAB]
  constructor
  · intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨⟨S, hS⟩, _, rfl⟩ := hmem
    rw [EquipartiteSubgraph.cliqueEquiv_symm_verts]
    have hSc := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hS).1
    obtain ⟨P, hP, Q, hQ, rfl⟩ := mem_ktCandidatesInKtt.mp hSc
    have hverts2 : H₂.verts = A ∪ B := by
      rw [H₂.verts_eq_biUnion, hAB]; simp [Finset.biUnion_insert]
    have hsub : P ∪ Q ⊆ H₂.verts := by
      rw [hverts2]
      exact Finset.union_subset_union (Finset.mem_powersetCard.mp hP).1
        (Finset.mem_powersetCard.mp hQ).1
    rw [Finset.inter_eq_left.mpr hsub]
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hP).2]; decide)
    exact ⟨x, Finset.mem_union_left Q hx⟩
  · intro hinter
    obtain ⟨_, hsub, hABspec⟩ := cliques_kt_ktt_overlap (by decide : 3 ≤ 3) hb hinter
    obtain ⟨hA2, hB2, _⟩ := hABspec A B hAB
    have hverts2 : H₂.verts = A ∪ B := by
      rw [H₂.verts_eq_biUnion, hAB]; simp [Finset.biUnion_insert]
    have hS_eq : H₁.verts = (H₁.verts ∩ A) ∪ (H₁.verts ∩ B) := by
      rw [← Finset.inter_union_distrib_left, ← hverts2, Finset.inter_eq_left.mpr hsub]
    have hS_cand : H₁.verts ∈ ktCandidatesInKtt A B := mem_ktCandidatesInKtt.mpr
      ⟨H₁.verts ∩ A, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hA2⟩,
       H₁.verts ∩ B, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hB2⟩, hS_eq⟩
    have hclique : G.IsNClique 4 H₁.verts :=
      EquipartiteSubgraph.cliqueEquiv_apply_coe (by decide : 1 ≤ 3) H₁ ▸
        (H₁.cliqueEquiv (by decide : 1 ≤ 3)).2
    have hS_filt : H₁.verts ∈ @Finset.filter _ (fun S ↦ G.IsNClique 4 S) (Classical.decPred _)
        (ktCandidatesInKtt A B) :=
      (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hS_cand, hclique⟩
    refine Finset.mem_image.mpr ⟨⟨H₁.verts, hS_filt⟩, Finset.mem_attach _ _, ?_⟩
    apply (EquipartiteSubgraph.cliqueEquiv (by decide : 1 ≤ 3) (G := G)).injective
    apply Subtype.ext
    rw [EquipartiteSubgraph.cliqueEquiv_apply_coe, EquipartiteSubgraph.cliqueEquiv_apply_coe]
    exact EquipartiteSubgraph.cliqueEquiv_symm_verts (by decide : 1 ≤ 3) ⟨H₁.verts, hclique⟩

/-- `findKtOverlappingKtt G H₂` returns at most `9` `K_4` subgraphs for each `H₂ : K_{3,3}`. -/
theorem findKtOverlappingKtt_card_le (G : SimpleGraph V) [DecidableEq V]
    (H₂ : G.EquipartiteSubgraph 2 3) :
    (findKtOverlappingKtt G H₂).card ≤ 9 := by
  classical
  obtain ⟨A, B, _, hAB⟩ := Finset.card_eq_two.mp H₂.card_classes
  rw [findKtOverlappingKtt_def G hAB]
  have hA : A.card = 3 := H₂.card_mem A (by rw [hAB]; simp)
  have hB : B.card = 3 := H₂.card_mem B (by rw [hAB]; simp)
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_attach]
  calc (@Finset.filter _ (fun S ↦ G.IsNClique 4 S) (Classical.decPred _)
          (ktCandidatesInKtt A B)).card
      ≤ (ktCandidatesInKtt A B).card := @Finset.card_filter_le _ _ _ (Classical.decPred _)
    _ ≤ Nat.choose A.card 2 * Nat.choose B.card 2 := ktCandidatesInKtt_card_le A B
    _ = 9 := by rw [hA, hB]; decide

/-- Global enumeration of all overlapping `(K_4, K_{3,3})` pairs in `G`, built by running
`algFindKpq G 2 3` to collect all `K_{3,3}` subgraphs and then querying `findKtOverlappingKtt`
on each emitted `K_{3,3}`. -/
noncomputable def findAllKtKttOverlaps (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    Finset (G.EquipartiteSubgraph 4 1 × G.EquipartiteSubgraph 2 3) :=
  (algFindKpq G 2 3).found.biUnion fun H₂ ↦
    (findKtOverlappingKtt G H₂).image fun H₁ ↦ (H₁, H₂)

/-- Definitional unfolding of `findAllKtKttOverlaps`. -/
theorem findAllKtKttOverlaps_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    findAllKtKttOverlaps G =
      (algFindKpq G 2 3).found.biUnion fun H₂ ↦
        (findKtOverlappingKtt G H₂).image fun H₁ ↦ (H₁, H₂) := by
  unfold findAllKtKttOverlaps; rfl

/-- In a `3`-bounded graph `G`, `findAllKtKttOverlaps G` contains `(H₁, H₂)` if and only if `H₁`
and `H₂` share a vertex. -/
theorem mem_findAllKtKttOverlaps_iff {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hb : IsBoundedGraph G 3)
    {H₁ : G.EquipartiteSubgraph 4 1} {H₂ : G.EquipartiteSubgraph 2 3} :
    (H₁, H₂) ∈ findAllKtKttOverlaps G ↔ (H₁.verts ∩ H₂.verts).Nonempty := by
  rw [findAllKtKttOverlaps_def, Finset.mem_biUnion]
  have hfound := (algFindKpq_correct_and_linear_cost (by decide : 2 ≤ 2) (by decide : 1 ≤ 3)
    (by decide : 3 ≤ (2 - 1) * 3) hb).1
  simp only [Finset.mem_image, Prod.mk.injEq]
  refine ⟨?_, fun hinter ↦ ⟨H₂, hfound H₂, H₁, (mem_findKtOverlappingKtt_iff hb).mpr hinter,
    rfl, rfl⟩⟩
  rintro ⟨H₂', _, H₁', hmem, rfl, rfl⟩
  exact (mem_findKtOverlappingKtt_iff hb).mp hmem

private lemma ktt_ext_neighbor_card_le_one {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hb : IsBoundedGraph G 3) {A₀ B₀ : Finset V}
    (hA₀ : A₀.card = 3) (hB₀ : B₀.card = 3)
    (hadj : ∀ a ∈ A₀, ∀ b ∈ B₀, G.Adj b a) :
    (Finset.univ.filter fun x : V ↦ x ∉ A₀ ∧ 2 ≤ (B₀.filter fun b ↦ G.Adj b x).card).card ≤ 1 := by
  let X := Finset.univ.filter fun x : V ↦ x ∉ A₀ ∧ 2 ≤ (B₀.filter fun b ↦ G.Adj b x).card
  by_contra hgt
  obtain ⟨x₁, hx₁, x₂, hx₂, h12⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
  obtain ⟨hx₁_not, hx₁_deg⟩ := (Finset.mem_filter.mp hx₁).2
  obtain ⟨hx₂_not, hx₂_deg⟩ := (Finset.mem_filter.mp hx₂).2
  let L₁ := B₀.filter fun b ↦ G.Adj b x₁
  let L₂ := B₀.filter fun b ↦ G.Adj b x₂
  have hinter_pos : 0 < (L₁ ∩ L₂).card := by
    have hL1 : 2 ≤ L₁.card := hx₁_deg
    have hL2 : 2 ≤ L₂.card := hx₂_deg
    have hunion : (L₁ ∪ L₂).card ≤ 3 :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))).trans_eq hB₀
    have hadd := Finset.card_union_add_card_inter L₁ L₂
    omega
  obtain ⟨b, hb_int⟩ := Finset.card_pos.mp hinter_pos
  have hbL₁ := Finset.mem_filter.mp (Finset.mem_inter.mp hb_int).1
  have hbL₂ := Finset.mem_filter.mp (Finset.mem_inter.mp hb_int).2
  have hsubN : insert x₁ (insert x₂ A₀) ⊆ G.neighborFinset b := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rw [G.mem_neighborFinset]
    rcases hz with rfl | rfl | hzA
    · exact hbL₁.2
    · exact hbL₂.2
    · exact hadj z hzA b hbL₁.1
  have hx₁_ins : x₁ ∉ insert x₂ A₀ := by simp [h12, hx₁_not]
  have hcard5 : (insert x₁ (insert x₂ A₀)).card = 5 := by
    rw [Finset.card_insert_of_notMem hx₁_ins, Finset.card_insert_of_notMem hx₂_not, hA₀]
  have hdeg_le := (isBoundedGraph_iff G 3).mp hb b
  have hle := Finset.card_le_card hsubN
  rw [hcard5, G.card_neighborFinset_eq_degree] at hle
  omega

/-- In a `3`-bounded graph `G`, at most `16` `K_{3,3}` subgraphs can share a vertex with any fixed
`H₀ : G.EquipartiteSubgraph 2 3`. -/
theorem ktt_overlap_cluster_card_le {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (hb : IsBoundedGraph G 3) (H₀ : G.EquipartiteSubgraph 2 3) :
    (Finset.univ.filter fun H : G.EquipartiteSubgraph 2 3 ↦
      (H.verts ∩ H₀.verts).Nonempty).card ≤ 16 := by
  classical
  obtain ⟨A₀, B₀, hAB₀, h0⟩ := Finset.card_eq_two.mp H₀.card_classes
  have hA₀m : A₀ ∈ H₀.classes := by rw [h0]; simp
  have hB₀m : B₀ ∈ H₀.classes := by rw [h0]; simp
  have hA₀c : A₀.card = 3 := H₀.card_mem A₀ hA₀m
  have hB₀c : B₀.card = 3 := H₀.card_mem B₀ hB₀m
  let X_A := Finset.univ.filter fun x : V ↦ x ∉ A₀ ∧ 2 ≤ (B₀.filter fun b ↦ G.Adj b x).card
  let X_B := Finset.univ.filter fun x : V ↦ x ∉ B₀ ∧ 2 ≤ (A₀.filter fun a ↦ G.Adj a x).card
  have hXA : X_A.card ≤ 1 := ktt_ext_neighbor_card_le_one hb hA₀c hB₀c
    fun a ha b hb0 ↦ H₀.adj_of_ne B₀ hB₀m A₀ hA₀m hAB₀.symm b hb0 a ha
  have hXB : X_B.card ≤ 1 := ktt_ext_neighbor_card_le_one hb hB₀c hA₀c
    fun b hb0 a ha ↦ H₀.adj_of_ne A₀ hA₀m B₀ hB₀m hAB₀ a ha b hb0
  let S_A := A₀ ∪ X_A
  let S_B := B₀ ∪ X_B
  have hSA_card : S_A.card ≤ 4 := (Finset.card_union_le _ _).trans (by omega)
  have hSB_card : S_B.card ≤ 4 := (Finset.card_union_le _ _).trans (by omega)
  have hch_le : ∀ n : ℕ, n ≤ 4 → Nat.choose n 3 ≤ 4 := fun n hn ↦ by
    match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
  let Cand : Finset (Finset (Finset V)) :=
    ((S_A.powersetCard 3) ×ˢ (S_B.powersetCard 3)).image fun p ↦ ({p.1, p.2} : Finset (Finset V))
  have hCand_le : Cand.card ≤ 16 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
    exact Nat.mul_le_mul (hch_le S_A.card hSA_card) (hch_le S_B.card hSB_card)
  have hclass_mem : ∀ H : G.EquipartiteSubgraph 2 3, (H.verts ∩ H₀.verts).Nonempty →
      H.classes ∈ Cand := fun H hinter ↦ by
    obtain ⟨A, B, hAB, hH⟩ := Finset.card_eq_two.mp H.card_classes
    have hAm : A ∈ H.classes := by rw [hH]; simp
    have hBm : B ∈ H.classes := by rw [hH]; simp
    have hAc : A.card = 3 := H.card_mem A hAm
    have hBc : B.card = 3 := H.card_mem B hBm
    have hside : ∀ {P Q P₀ Q₀ : Finset V}, P.card = 3 →
        (∀ x ∈ P, ∀ y ∈ Q, G.Adj y x) → 2 ≤ (Q₀ ∩ Q).card →
        P ⊆ P₀ ∪ (Finset.univ.filter fun x : V ↦ x ∉ P₀ ∧
          2 ≤ (Q₀.filter fun y ↦ G.Adj y x).card) := fun {P Q P₀ Q₀} _ hadjPQ hQQ₀ x hx ↦ by
      by_cases hx0 : x ∈ P₀
      · exact Finset.mem_union_left _ hx0
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0, ?_⟩)
        exact hQQ₀.trans (Finset.card_le_card fun y hy ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_inter.mp hy).1, hadjPQ x hx y (Finset.mem_inter.mp hy).2⟩)
    rcases cliques_ktt_overlap (by decide : 3 ≤ 3) hb
        (Finset.inter_comm H.verts H₀.verts ▸ hinter) h0 hH with
        ⟨hA₀A, hB₀B, _⟩ | ⟨hA₀B, hB₀A, _⟩
    · have hA_sub : A ⊆ S_A :=
        hside hAc (fun x hx y hy ↦ H.adj_of_ne B hBm A hAm hAB.symm y hy x hx) hB₀B
      have hB_sub : B ⊆ S_B :=
        hside hBc (fun x hx y hy ↦ H.adj_of_ne A hAm B hBm hAB y hy x hx) hA₀A
      exact Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hA_sub, hAc⟩,
         Finset.mem_powersetCard.mpr ⟨hB_sub, hBc⟩⟩, hH.symm⟩
    · have hB_sub : B ⊆ S_A :=
        hside hBc (fun x hx y hy ↦ H.adj_of_ne A hAm B hBm hAB y hy x hx) hB₀A
      have hA_sub : A ⊆ S_B :=
        hside hAc (fun x hx y hy ↦ H.adj_of_ne B hBm A hAm hAB.symm y hy x hx) hA₀B
      exact Finset.mem_image.mpr ⟨(B, A), Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hB_sub, hBc⟩,
         Finset.mem_powersetCard.mpr ⟨hA_sub, hAc⟩⟩, by rw [hH, Finset.pair_comm]⟩
  have hle : (Finset.univ.filter fun H : G.EquipartiteSubgraph 2 3 ↦
      (H.verts ∩ H₀.verts).Nonempty).card ≤ Cand.card :=
    Finset.card_le_card_of_injOn EquipartiteSubgraph.classes
      (fun _ hH ↦ hclass_mem _ (Finset.mem_filter.mp hH).2)
      (fun _ _ _ _ h ↦ EquipartiteSubgraph.ext h)
  exact hle.trans hCand_le

/-- In a `3`-bounded graph `G`, the total number of `K_{3,3}` subgraphs is at most
`16 * (G.edgeFinset.card / 9)` (and at most `2 * G.edgeFinset.card` and
`16 * (Fintype.card V / 6)`). -/
theorem ktt_card_le_of_isBounded {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hb : IsBoundedGraph G 3) :
    Fintype.card (G.EquipartiteSubgraph 2 3) ≤ 16 * (G.edgeFinset.card / 9) ∧
      Fintype.card (G.EquipartiteSubgraph 2 3) ≤ 2 * G.edgeFinset.card ∧
      Fintype.card (G.EquipartiteSubgraph 2 3) ≤ 16 * (Fintype.card V / 6) := by
  have : DecidableEq V := Classical.decEq V
  let Valid : Finset (Finset (G.EquipartiteSubgraph 2 3)) :=
    @Finset.filter _ (fun P ↦ (P : Set (G.EquipartiteSubgraph 2 3)).PairwiseDisjoint
      EquipartiteSubgraph.verts) (Classical.decPred _) Finset.univ
  have hValid_ne : Valid.Nonempty :=
    ⟨∅, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨P, hP_mem, hP_max⟩ := Valid.exists_max_image Finset.card hValid_ne
  have hP_pd : (P : Set (G.EquipartiteSubgraph 2 3)).PairwiseDisjoint EquipartiteSubgraph.verts :=
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hP_mem).2
  have hcover : ∀ H : G.EquipartiteSubgraph 2 3, ∃ H₀ ∈ P, (H.verts ∩ H₀.verts).Nonempty := by
    intro H
    by_contra hnot
    push Not at hnot
    have hH_notP : H ∉ P := fun hHP ↦ by
      have hne := Finset.nonempty_iff_ne_empty.mp H.verts_nonempty
      have he := hnot H hHP
      rw [Finset.inter_self] at he
      exact hne he
    have hpd' : ((insert H P : Finset (G.EquipartiteSubgraph 2 3)) :
        Set (G.EquipartiteSubgraph 2 3)).PairwiseDisjoint EquipartiteSubgraph.verts := by
      rw [Finset.coe_insert]
      refine hP_pd.insert fun H₀ hH₀ _ ↦ Finset.disjoint_iff_inter_eq_empty.mpr ?_
      exact hnot H₀ hH₀
    have hle := hP_max (insert H P)
      ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hpd'⟩)
    rw [Finset.card_insert_of_notMem hH_notP] at hle
    omega
  let cluster : G.EquipartiteSubgraph 2 3 → Finset (G.EquipartiteSubgraph 2 3) :=
    fun H₀ ↦ Finset.univ.filter fun H ↦ (H.verts ∩ H₀.verts).Nonempty
  have htotal_le : Fintype.card (G.EquipartiteSubgraph 2 3) ≤ 16 * P.card := by
    rw [← Finset.card_univ]
    have hsub : (Finset.univ : Finset (G.EquipartiteSubgraph 2 3)) ⊆ P.biUnion cluster := by
      intro H _
      obtain ⟨H₀, hH₀, hinter⟩ := hcover H
      exact Finset.mem_biUnion.mpr ⟨H₀, hH₀, Finset.mem_filter.mpr ⟨Finset.mem_univ H, hinter⟩⟩
    calc (Finset.univ : Finset (G.EquipartiteSubgraph 2 3)).card
        ≤ (P.biUnion cluster).card := Finset.card_le_card hsub
      _ ≤ ∑ H₀ ∈ P, (cluster H₀).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ P, 16 := Finset.sum_le_sum fun H₀ _ ↦ ktt_overlap_cluster_card_le hb H₀
      _ = 16 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisjE : (P : Set (G.EquipartiteSubgraph 2 3)).PairwiseDisjoint
      (fun H : G.EquipartiteSubgraph 2 3 ↦ H.edges) := fun H₁ h₁ H₂ h₂ hne ↦
    Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        exact Finset.disjoint_left.mp (hP_pd h₁ h₂ hne)
          (EquipartiteSubgraph.mem_verts_of_mem_edges he₁ (Sym2.mem_mk_left a b))
          (EquipartiteSubgraph.mem_verts_of_mem_edges he₂ (Sym2.mem_mk_left a b))
  have hP_edge : 9 * P.card ≤ G.edgeFinset.card := by
    calc 9 * P.card = ∑ _ ∈ P, 9 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ H ∈ P, H.edges.card := Finset.sum_congr rfl fun H _ ↦ by
          have := H.two_mul_card_edges; omega
      _ = (P.biUnion fun H ↦ H.edges).card := (Finset.card_biUnion hdisjE).symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card
          (Finset.biUnion_subset.mpr fun H _ ↦ H.edges_subset_edgeFinset)
  have hP_vert : 6 * P.card ≤ Fintype.card V := by
    calc 6 * P.card = ∑ _ ∈ P, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ H ∈ P, H.verts.card := Finset.sum_congr rfl fun H _ ↦ H.card_verts.symm
      _ = (P.biUnion EquipartiteSubgraph.verts).card := (Finset.card_biUnion hP_pd).symm
      _ ≤ Fintype.card V := (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ
  have hP_ediv : P.card ≤ G.edgeFinset.card / 9 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr (by omega)
  have hP_vdiv : P.card ≤ Fintype.card V / 6 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (by omega)
  refine ⟨htotal_le.trans (Nat.mul_le_mul_left 16 hP_ediv), ?_,
    htotal_le.trans (Nat.mul_le_mul_left 16 hP_vdiv)⟩
  have : 16 * (G.edgeFinset.card / 9) ≤ 2 * G.edgeFinset.card := by omega
  omega

/-- **Linear-time search for overlapping `(K_{t+1}, K_{t,t})` pairs (`running.tex`, Section 6.3)**:
1. In any `t`-bounded graph (`3 ≤ t`), any overlapping `(K_{t+1}, K_{t,t})` pair forces `t = 3`.
2. When `t = 3`, every overlapping `(H₁ : K_4, H₂ : K_{3,3})` satisfies `H₁.verts ⊆ H₂.verts` and
   `(H₁.verts ∩ A).card = 2`, `(H₁.verts ∩ B).card = 2` for `H₂.classes = {A, B}`, giving an
   injective embedding into `(A.powersetCard 2) ×ˢ (B.powersetCard 2)` of cardinality
   `Nat.choose 3 2 * Nat.choose 3 2 = 9`.
3. `findKtOverlappingKtt G H₂` enumerates exactly the `K_4`s overlapping `H₂` from `≤ 9` candidates,
   and `findAllKtKttOverlaps G` enumerates all overlapping `(K_4, K_{3,3})` pairs in `O(m)` total
   work: `(algFindKpq G 2 3).work + 9 * (algFindKpq G 2 3).found.card ≤ 20 * G.edgeFinset.card`. -/
theorem restricted_kt_ktt_overlap_linear_search {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t) (hb : IsBoundedGraph G t) :
    ((∃ H₁ : G.EquipartiteSubgraph (t + 1) 1, ∃ H₂ : G.EquipartiteSubgraph 2 t,
        (H₁.verts ∩ H₂.verts).Nonempty) → t = 3) ∧
    (t = 3 →
      (∀ (H₂ : G.EquipartiteSubgraph 2 3) (A B : Finset V), H₂.classes = {A, B} →
        (∀ H₁ : G.EquipartiteSubgraph 4 1, (H₁.verts ∩ H₂.verts).Nonempty →
          H₁.verts ⊆ H₂.verts ∧ (H₁.verts ∩ A).card = 2 ∧ (H₁.verts ∩ B).card = 2) ∧
        (Finset.univ.filter fun H₁ : G.EquipartiteSubgraph 4 1 ↦
          (H₁.verts ∩ H₂.verts).Nonempty).card ≤
          ((A.powersetCard 2) ×ˢ (B.powersetCard 2)).card ∧
        ((A.powersetCard 2) ×ˢ (B.powersetCard 2)).card = Nat.choose 3 2 * Nat.choose 3 2 ∧
        Nat.choose 3 2 * Nat.choose 3 2 = 9) ∧
      (∀ H₂ : G.EquipartiteSubgraph 2 3,
        (findKtOverlappingKtt G H₂).card ≤ 9 ∧
        ∀ H₁ : G.EquipartiteSubgraph 4 1,
          H₁ ∈ findKtOverlappingKtt G H₂ ↔ (H₁.verts ∩ H₂.verts).Nonempty) ∧
      (∀ (H₁ : G.EquipartiteSubgraph 4 1) (H₂ : G.EquipartiteSubgraph 2 3),
        (H₁, H₂) ∈ findAllKtKttOverlaps G ↔ (H₁.verts ∩ H₂.verts).Nonempty) ∧
      (findAllKtKttOverlaps G).card ≤ 16 * G.edgeFinset.card ∧
      (algFindKpq G 2 3).work + 9 * (algFindKpq G 2 3).found.card ≤ 20 * G.edgeFinset.card) := by
  refine ⟨fun ⟨_, _, hinter⟩ ↦ (cliques_kt_ktt_overlap ht hb hinter).1, fun ht3 ↦ ?_⟩
  subst ht3
  have hper : ∀ (H₂ : G.EquipartiteSubgraph 2 3) (A B : Finset V), H₂.classes = {A, B} →
      (∀ H₁ : G.EquipartiteSubgraph 4 1, (H₁.verts ∩ H₂.verts).Nonempty →
        H₁.verts ⊆ H₂.verts ∧ (H₁.verts ∩ A).card = 2 ∧ (H₁.verts ∩ B).card = 2) ∧
      (Finset.univ.filter fun H₁ : G.EquipartiteSubgraph 4 1 ↦
        (H₁.verts ∩ H₂.verts).Nonempty).card ≤
        ((A.powersetCard 2) ×ˢ (B.powersetCard 2)).card ∧
      ((A.powersetCard 2) ×ˢ (B.powersetCard 2)).card = Nat.choose 3 2 * Nat.choose 3 2 ∧
      Nat.choose 3 2 * Nat.choose 3 2 = 9 := by
    intro H₂ A B hAB
    have hverts2 : H₂.verts = A ∪ B := by
      rw [H₂.verts_eq_biUnion, hAB]; simp [Finset.biUnion_insert]
    have hA : A.card = 3 := H₂.card_mem A (by rw [hAB]; simp)
    have hB : B.card = 3 := H₂.card_mem B (by rw [hAB]; simp)
    have hspec : ∀ H₁ : G.EquipartiteSubgraph 4 1, (H₁.verts ∩ H₂.verts).Nonempty →
        H₁.verts ⊆ H₂.verts ∧ (H₁.verts ∩ A).card = 2 ∧ (H₁.verts ∩ B).card = 2 := by
      intro H₁ hinter
      obtain ⟨_, hsub, hABspec⟩ := cliques_kt_ktt_overlap (by decide : 3 ≤ 3) hb hinter
      obtain ⟨hA2, hB2, _⟩ := hABspec A B hAB
      exact ⟨hsub, hA2, hB2⟩
    have hinj : (Finset.univ.filter fun H₁ : G.EquipartiteSubgraph 4 1 ↦
        (H₁.verts ∩ H₂.verts).Nonempty).card ≤
        ((A.powersetCard 2) ×ˢ (B.powersetCard 2)).card := by
      refine Finset.card_le_card_of_injOn (fun H₁ ↦ (H₁.verts ∩ A, H₁.verts ∩ B)) ?_ ?_
      · intro H₁ hH₁
        obtain ⟨_, hA2, hB2⟩ := hspec H₁ (Finset.mem_filter.mp hH₁).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hA2⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hB2⟩⟩
      · intro H₁ hH₁ H₁' hH₁' heq
        have hsub₁ := (hspec H₁ (Finset.mem_filter.mp hH₁).2).1
        have hsub₁' := (hspec H₁' (Finset.mem_filter.mp hH₁').2).1
        have hp' : H₁.verts ∩ A = H₁'.verts ∩ A ∧ H₁.verts ∩ B = H₁'.verts ∩ B :=
          Prod.ext_iff.mp heq
        have hveq : H₁.verts = H₁'.verts := by
          calc H₁.verts = H₁.verts ∩ (A ∪ B) := (Finset.inter_eq_left.mpr (hverts2 ▸ hsub₁)).symm
            _ = (H₁.verts ∩ A) ∪ (H₁.verts ∩ B) := Finset.inter_union_distrib_left _ _ _
            _ = (H₁'.verts ∩ A) ∪ (H₁'.verts ∩ B) := by rw [hp'.1, hp'.2]
            _ = H₁'.verts ∩ (A ∪ B) := (Finset.inter_union_distrib_left _ _ _).symm
            _ = H₁'.verts := Finset.inter_eq_left.mpr (hverts2 ▸ hsub₁')
        exact (EquipartiteSubgraph.cliqueEquiv (by decide : 1 ≤ 3) (G := G)).injective
          (Subtype.ext (by
            rw [EquipartiteSubgraph.cliqueEquiv_apply_coe,
              EquipartiteSubgraph.cliqueEquiv_apply_coe]
            exact hveq))
    have hprod : ((A.powersetCard 2) ×ˢ (B.powersetCard 2)).card =
        Nat.choose 3 2 * Nat.choose 3 2 := by
      rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hA, hB]
    exact ⟨hspec, hinj, hprod, by decide⟩
  have halg := algFindKpq_correct_and_linear_cost (G := G) (p := 2) (q := 3)
    (by decide) (by decide) (by decide) hb
  have hktt_le := (ktt_card_le_of_isBounded hb).1
  have hfound_le : (algFindKpq G 2 3).found.card ≤ 16 * (G.edgeFinset.card / 9) :=
    (Finset.card_le_univ _).trans (by simpa using hktt_le)
  have h9found : 9 * (algFindKpq G 2 3).found.card ≤ 16 * G.edgeFinset.card := by
    have h1 := Nat.mul_le_mul_left 9 hfound_le
    omega
  have hall_card : (findAllKtKttOverlaps G).card ≤ 16 * G.edgeFinset.card := by
    rw [findAllKtKttOverlaps_def]
    calc ((algFindKpq G 2 3).found.biUnion fun H₂ ↦
            (findKtOverlappingKtt G H₂).image fun H₁ ↦ (H₁, H₂)).card
        ≤ ∑ H₂ ∈ (algFindKpq G 2 3).found,
            ((findKtOverlappingKtt G H₂).image fun H₁ ↦ (H₁, H₂)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ H₂ ∈ (algFindKpq G 2 3).found, (findKtOverlappingKtt G H₂).card :=
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ _ ∈ (algFindKpq G 2 3).found, 9 :=
          Finset.sum_le_sum fun H₂ _ ↦ findKtOverlappingKtt_card_le G H₂
      _ = 9 * (algFindKpq G 2 3).found.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 16 * G.edgeFinset.card := h9found
  have hwork : (algFindKpq G 2 3).work + 9 * (algFindKpq G 2 3).found.card ≤
      20 * G.edgeFinset.card := by
    have h1 := halg.2.2.1; have h2 := halg.2.2.2; omega
  exact ⟨hper, fun H₂ ↦ ⟨findKtOverlappingKtt_card_le G H₂,
      fun _ ↦ mem_findKtOverlappingKtt_iff hb⟩,
    fun _ _ ↦ mem_findAllKtKttOverlaps_iff hb, hall_card, hwork⟩

end RestrictedKtKttLinearSearch

end Papers.arxiv_2405_00429
