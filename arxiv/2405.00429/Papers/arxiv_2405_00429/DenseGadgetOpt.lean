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

public import Papers.arxiv_2405_00429.DenseGadgetForward

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimality Reductions and Unweighted Identity for Dense $K^p_2$ Gadgets ($q = 2$)

This module formalizes the unweighted cardinality-weight identity for `denseAuxGraph G p w`, the
backward reduction from minimum-weight $(l, b)$-matchings of `denseAuxGraph G p w` to
minimum-weight $K^p_2$-covering co-$(2p-2)$-matchings of $G$, and end-to-end existence and
complement duality for maximum-weight $K^p_2$-free $(2p-2)$-matchings ($p \ge 3$) from Paluch and
Wasylkiewicz (`arXiv:2405.00429v1`).

## Main declarations

- `Papers.arxiv_2405_00429.activeDenseSets_eq_denseSets_of_unit_weight`,
  `Papers.arxiv_2405_00429.dense_unweighted_card_sub_weight`,
  `Papers.arxiv_2405_00429.dense_isMinWeightIntervalMatching_iff_minCard`.
- `Papers.arxiv_2405_00429.dense_neg_center_cov`,
  `Papers.arxiv_2405_00429.active_dense_matching_to_covering`,
  `Papers.arxiv_2405_00429.thm_partite_2_matching_to_opt`,
  `Papers.arxiv_2405_00429.thm_partite_2_opt_to_matching`,
  `Papers.arxiv_2405_00429.dense_minWeight_matching_to_maxWeight_partiteFree`,
  `Papers.arxiv_2405_00429.exists_maxWeight_partiteTwoFreeTMatching`.

## Source correspondence

`partite.tex` (Subsection 5.2, `thm:partite-2-opt-to-matching`,
`thm:partite-2-matching-to-opt`), `outline.tex` (`alg:main`), and `running.tex` (Subsection 6.2)
(`arXiv:2405.00429v1`). All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_00429

open SimpleGraph PaperLib.SimpleGraph Graph Finset

/-! ### 1. Unweighted Cardinality-Weight Identity -/

section UnweightedIdentity

variable {V : Type*}

private lemma isPartiteVertexInduced_of_unit {G : SimpleGraph V} (p q : ℕ) {w : Sym2 V → ℝ}
    (hw1 : ∀ e ∈ G.edgeSet, w e = 1) : IsPartiteVertexInduced G p q w := fun H ↦
  (EquipartiteSubgraph.isVertexInduced_iff H w).mpr
    ⟨fun _ ↦ (1 / 2 : ℝ), (H.isPotential_iff w _).mpr fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦ by
      rw [hw1 s(u, v) (H.adj_of_ne c₁ hc₁ c₂ hc₂ hne u hu v hv)]; ring⟩

private lemma densePotential_eq_half_of_unit {G : SimpleGraph V} {p : ℕ} (hp : 3 ≤ p)
    {w : Sym2 V → ℝ} (hw1 : ∀ e ∈ G.edgeSet, w e = 1) {A : Finset V} (hA : IsDenseSet G p A)
    {v : V} (hv : v ∈ A) : densePotential G p w A v = 1 / 2 := by
  have hw_ind := isPartiteVertexInduced_of_unit p 2 hw1; set H₀ := hA.2.choose
  have hr : H₀.IsPotential w (fun _ ↦ (1 / 2 : ℝ)) :=
    (H₀.isPotential_iff w _).mpr fun c₁ hc₁ c₂ hc₂ hne x hx y hy ↦ by
      rw [hw1 s(x, y) (H₀.adj_of_ne c₁ hc₁ c₂ hc₂ hne x hx y hy)]; ring
  exact (eq_densePotential_of_isPotential hp hw_ind hA
    hA.2.choose_spec.choose_spec.2.1 hr hv).symm

/-- Under unit edge weights `w e = 1` on `G.edgeSet`, every dense set of `G` has center potential
`1 / 2 ≥ 0`, so `activeDenseSets G p w = denseSets G p`. -/
theorem activeDenseSets_eq_denseSets_of_unit_weight {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p)
    (hb : IsBoundedGraph G (2 * p - 2)) {w : Sym2 V → ℝ}
    (hw1 : ∀ e ∈ G.edgeSet, w e = 1) : activeDenseSets G p w = denseSets G p := by
  ext A; simp only [mem_activeDenseSets_iff, mem_denseSets_iff, and_iff_left_iff_imp]; intro hA
  have hne : (denseCore G p A).Nonempty :=
    Finset.card_pos.mp (by have := (denseCore_even_and_four_le hp hb hA).2; omega)
  refine ⟨hne, ?_⟩
  rw [densePotential_eq_half_of_unit hp hw1 hA (denseCore_subset A (denseCenter_mem hne))]
  norm_num

/-- Under unit edge weights `w e = 1` on `G.edgeSet`, every `(l, b)`-matching `M'` of
`denseAuxGraph G p w` differs in cardinality and gadget weight by a graph-determined constant. -/
theorem dense_unweighted_card_sub_weight {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p)
    (hb : IsBoundedGraph G (2 * p - 2)) {w : Sym2 V → ℝ}
    (hw1 : ∀ e ∈ G.edgeSet, w e = 1) {M' : Finset E(denseAuxGraph G p w)}
    (hM' : (denseAuxGraph G p w).IsIntervalMatching
      (denseLower G p w) (denseUpper G p w) M') :
    (M'.card : ℝ) - (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' =
      (((p - 1) * (probKptFinset G p w).card +
        ∑ A ∈ denseSets G p, (p - (denseCore G p A).card / 2 + 1) : ℕ) : ℝ) := by
  have hw_ind := isPartiteVertexInduced_of_unit p 2 hw1
  let Fp := fun H ↦ M' ∩ probGadgetAll H; let Fd := fun A ↦ M' ∩ denseGadgetAll A
  have hFpS : ∀ H ∈ probKptFinset G p w, Fp H ⊆ probGadgetAll H := fun _ _ ↦ inter_subset_right
  have hFdS : ∀ A ∈ activeDenseSets G p w, Fd A ⊆ denseGadgetAll A := fun _ _ ↦ inter_subset_right
  have hMeq := denseMatching_partition_eq M'
  have hcard : M'.card = (origEdgesOf M').card +
      (∑ H ∈ probKptFinset G p w, (Fp H).card) +
      (∑ A ∈ activeDenseSets G p w, (Fd A).card) := by
    conv_lhs => rw [hMeq]; exact combDenseEdges_card (origEdgesOf_subset M') hFpS hFdS
  have hwt : (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' =
      SimpleGraph.edgeSetWeight w (origEdgesOf M') +
      (∑ H ∈ probKptFinset G p w,
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (Fp H)) +
      (∑ A ∈ activeDenseSets G p w,
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (Fd A)) := by
    conv_lhs => rw [hMeq]; exact combDenseEdges_weight (origEdgesOf_subset M') hFpS hFdS
  have horig_wt : SimpleGraph.edgeSetWeight w (origEdgesOf M') = ((origEdgesOf M').card : ℝ) := by
    rw [SimpleGraph.edgeSetWeight_def, Finset.sum_congr rfl fun e he ↦
      hw1 e (SimpleGraph.mem_edgeFinset.mp (origEdgesOf_subset M' he)),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hprob_card : ∑ H ∈ probKptFinset G p w, (Fp H).card = p * (probKptFinset G p w).card := by
    have hcongr : ∑ H ∈ probKptFinset G p w, (Fp H).card = ∑ _ ∈ probKptFinset G p w, p :=
      Finset.sum_congr rfl fun H hH ↦ by
        obtain ⟨c₁, c₂, hc₁, hc₂, hne, u₁, hu₁, u₂, hu₂, heq⟩ := probGadget_slice_spec hp hM' hH
        change (M' ∩ probGadgetAll H).card = p
        rw [heq, (mkProbGadget_spec hp hH hc₁ hc₂ hne hu₁ hu₂).2.1]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hprob_wt : ∑ H ∈ probKptFinset G p w,
      (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (Fp H) =
      ((probKptFinset G p w).card : ℝ) := by
    have hcongr : ∑ H ∈ probKptFinset G p w,
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (Fp H) =
        ∑ _ ∈ probKptFinset G p w, (1 : ℝ) := Finset.sum_congr rfl fun H hH ↦ by
      obtain ⟨c₁, c₂, hc₁, hc₂, hne, u₁, hu₁, u₂, hu₂, heq⟩ := probGadget_slice_spec hp hM' hH
      change (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (M' ∩ probGadgetAll H) = 1
      rw [heq, (mkProbGadget_spec hp hH hc₁ hc₂ hne hu₁ hu₂).2.2.1]
      have hr := H.isPotential_extractPotential ((isPartiteVertexInduced_def G p 2 w ▸ hw_ind) H)
      rw [← (H.isPotential_iff w _).mp hr c₁ hc₁ c₂ hc₂ hne u₁ hu₁ u₂ hu₂]
      exact hw1 s(u₁, u₂) (H.adj_of_ne c₁ hc₁ c₂ hc₂ hne u₁ hu₁ u₂ hu₂)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hact_eq := activeDenseSets_eq_denseSets_of_unit_weight hp hb hw1
  have hdense_card : ∑ A ∈ activeDenseSets G p w, (Fd A).card =
      ∑ A ∈ denseSets G p, (p - (denseCore G p A).card / 2 + 2) := by
    rw [← hact_eq]; refine Finset.sum_congr rfl fun A hA ↦ ?_
    have h1 := (denseGadget_slice_spec hM' hA).1
    have h2 := denseNonCoreClasses_card_add_half_core hp hb (mem_activeDenseSets_iff.mp hA).1
    dsimp only [Fd] at h1 ⊢; omega
  have hdense_wt : ∑ A ∈ activeDenseSets G p w,
      (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (Fd A) =
      ((denseSets G p).card : ℝ) := by
    have hcongr : ∑ A ∈ activeDenseSets G p w,
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (Fd A) =
        ∑ _ ∈ activeDenseSets G p w, (1 : ℝ) := Finset.sum_congr rfl fun A hA ↦ by
      have hAd := (mem_activeDenseSets_iff.mp hA).1
      rcases (denseGadget_slice_spec hM' hA).2 with ⟨u₁, hu₁, u₂, hu₂, _, hwtA, _⟩ | ⟨hwtA, _⟩
      · change (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (M' ∩ denseGadgetAll A) = 1
        rw [hwtA, densePotential_eq_half_of_unit hp hw1 hAd hu₁,
          densePotential_eq_half_of_unit hp hw1 hAd (Finset.mem_sdiff.mp hu₂).1]; ring
      · change (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (M' ∩ denseGadgetAll A) = 1
        rw [hwtA, densePotential_eq_half_of_unit hp hw1 hAd
          (denseCore_subset A (activeDenseCenter_mem hA))]; ring
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, hact_eq]
  have hsum_split : ∑ A ∈ denseSets G p, (p - (denseCore G p A).card / 2 + 2) =
      (∑ A ∈ denseSets G p, (p - (denseCore G p A).card / 2 + 1)) + (denseSets G p).card := by
    have hc : ∀ A ∈ denseSets G p,
        p - (denseCore G p A).card / 2 + 2 = (p - (denseCore G p A).card / 2 + 1) + 1 :=
      fun _ _ ↦ by omega
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hcard, hwt, horig_wt, hprob_card, hprob_wt, hdense_card, hdense_wt, hsum_split]
  have hp1 : 1 ≤ p := by omega
  push_cast [hp1]; ring

/-- Under unit edge weights `w e = 1` on `G.edgeSet`, an `(l, b)`-matching of
`denseAuxGraph G p w` minimizes `denseWeight` if and only if it minimizes cardinality among all
`(l, b)`-matchings. -/
theorem dense_isMinWeightIntervalMatching_iff_minCard {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p)
    (hb : IsBoundedGraph G (2 * p - 2)) {w : Sym2 V → ℝ}
    (hw1 : ∀ e ∈ G.edgeSet, w e = 1) {M' : Finset E(denseAuxGraph G p w)} :
    IsMinWeightIntervalMatching (denseAuxGraph G p w)
      (denseLower G p w) (denseUpper G p w) (denseWeight G p w) M' ↔
    (denseAuxGraph G p w).IsIntervalMatching
      (denseLower G p w) (denseUpper G p w) M' ∧
    ∀ N' : Finset E(denseAuxGraph G p w),
      (denseAuxGraph G p w).IsIntervalMatching
        (denseLower G p w) (denseUpper G p w) N' → M'.card ≤ N'.card := by
  refine ⟨fun ⟨hM', hmin⟩ ↦ ⟨hM', fun N' hN' ↦ ?_⟩, fun ⟨hM', hmin⟩ ↦ ⟨hM', fun N' hN' ↦ ?_⟩⟩
  · have h1 := dense_unweighted_card_sub_weight hp hb hw1 hM'
    have h2 := dense_unweighted_card_sub_weight hp hb hw1 hN'
    exact Nat.cast_le (α := ℝ).mp (by linarith [hmin N' hN'])
  · have h1 := dense_unweighted_card_sub_weight hp hb hw1 hM'
    have h2 := dense_unweighted_card_sub_weight hp hb hw1 hN'
    have hle : (M'.card : ℝ) ≤ (N'.card : ℝ) := Nat.cast_le.mpr (hmin N' hN'); linarith

end UnweightedIdentity

/-! ### 2. Backward Reduction: $(l, b)$-Matchings to $K^p_2$-Covering Co-Matchings -/

section MatchingToCovering

private lemma edgeDegree_singleton {V : Type*} [DecidableEq V] {e : Sym2 V} (v : V) :
    SimpleGraph.edgeDegree ({e} : Finset (Sym2 V)) v = if v ∈ e then 1 else 0 := by
  rw [SimpleGraph.edgeDegree_def, Finset.filter_singleton]
  split_ifs <;> simp

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
  {p : ℕ} {w : Sym2 V → ℝ}

/-- For `3 ≤ p`, any minimum-weight `(l, b)`-matching `M'` of `denseAuxGraph G p w` covers via
`origEdgesOf M'` every `K^p_2` spanning an inactive dense set `A ∉ activeDenseSets G p w`
(whose center has negative potential). -/
theorem dense_neg_center_cov (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    (hw_ind : IsPartiteVertexInduced G p 2 w) {M' : Finset E(denseAuxGraph G p w)}
    (hM' : IsMinWeightIntervalMatching (denseAuxGraph G p w)
      (denseLower G p w) (denseUpper G p w) (denseWeight G p w) M')
    {A : Finset V} (hA : IsDenseSet G p A) (hAct : A ∉ activeDenseSets G p w)
    (H : G.EquipartiteSubgraph p 2) (hH : H.verts = A) :
    (H.edges ∩ origEdgesOf M').Nonempty := by
  classical
  by_contra hnot
  set C_A := denseCore G p A
  set M_H := origEdgesOf M' ∩ inducedEdges G A
  have hMH_subA : M_H ⊆ inducedEdges G A := Finset.inter_subset_right
  have hMH_sub_e : ∀ e ∈ M_H, e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ A := fun e he ↦
    ⟨SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp (hMH_subA he)).1,
      (mem_inducedEdges_iff.mp (hMH_subA he)).2⟩
  have hMH_deg : ∀ v ∈ C_A, 1 ≤ SimpleGraph.edgeDegree M_H v := fun v hvC ↦ by
    have hlow := orig_edgeIncCard_lower_of_mem_denseCore hp hb hw_ind hM'.1 hA hvC
    simp only [hAct, ↓reduceIte, add_zero] at hlow; exact hlow
  have hMH_uncov : ¬ (H.edges ∩ M_H).Nonempty := fun ⟨e, he⟩ ↦
    hnot ⟨e, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp he).2).1⟩⟩
  have htfae := (partite2_edges_tfae hb hA hMH_sub_e hMH_deg).out 1 2
  have hPM : IsPerfectMatchingOn G C_A M_H :=
    by_contra fun hnotpm ↦ hMH_uncov (htfae.mpr hnotpm H hH)
  obtain ⟨hPM_E, hPM_deg⟩ := (isPerfectMatchingOn_iff G C_A M_H).mp hPM
  have hMH_core : M_H ⊆ inducedEdges G C_A := fun e he ↦
    mem_inducedEdges_iff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr (hPM_E e he).1, (hPM_E e he).2⟩
  have h4 := (denseCore_even_and_four_le hp hb hA).2
  have hne : C_A.Nonempty := Finset.card_pos.mp (by change 4 ≤ C_A.card at h4; omega)
  set c_A := denseCenter G p w A hne
  have hcA_mem : c_A ∈ C_A := denseCenter_mem hne
  have hcA_neg : densePotential G p w A c_A < 0 :=
    lt_of_not_ge fun hge ↦ hAct (mem_activeDenseSets_iff.mpr ⟨hA, hne, hge⟩)
  let R_new : Finset (Sym2 V) := (C_A.erase c_A).image fun v ↦ s(c_A, v)
  have hinj_c : Function.Injective (fun v : V ↦ s(c_A, v)) := fun u v h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hRnew_sub_core : R_new ⊆ inducedEdges G C_A :=
    Finset.image_subset_iff.mpr fun v hv ↦ mk_mem_inducedEdges.mpr
      ⟨denseCore_isClique hA.1 hcA_mem (Finset.mem_of_mem_erase hv)
          (Finset.ne_of_mem_erase hv).symm,
        hcA_mem, Finset.mem_of_mem_erase hv⟩
  have hRnew_sub : R_new ⊆ G.edgeFinset := hRnew_sub_core.trans (inducedEdges_subset C_A)
  have hRnew_subA : R_new ⊆ inducedEdges G A := hRnew_sub_core.trans fun _ he ↦
    mem_inducedEdges_iff.mpr ⟨(mem_inducedEdges_iff.mp he).1,
      fun z hz ↦ denseCore_subset A ((mem_inducedEdges_iff.mp he).2 z hz)⟩
  have hdisj : Disjoint (origEdgesOf M' \ M_H) R_new := Finset.disjoint_left.mpr fun e he₁ he₂ ↦
    (Finset.mem_sdiff.mp he₁).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp he₁).1,
      hRnew_subA he₂⟩)
  have hRnew_deg_c : SimpleGraph.edgeDegree R_new c_A = C_A.card - 1 := by
    rw [SimpleGraph.edgeDegree_def, Finset.filter_eq_self.mpr fun e he ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he; exact Sym2.mem_mk_left _ _,
      Finset.card_image_of_injective _ hinj_c, Finset.card_erase_of_mem hcA_mem]
  have hRnew_deg_other : ∀ {v : V}, v ∈ C_A.erase c_A →
      SimpleGraph.edgeDegree R_new v = 1 := fun {v} hv ↦ by
    have hne_c := Finset.ne_of_mem_erase hv
    have hfilt : R_new.filter (fun e ↦ v ∈ e) = {s(c_A, v)} := by
      ext e; simp only [R_new, Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
      refine ⟨fun ⟨⟨u, hu, heq⟩, hve⟩ ↦ ?_, fun heq ↦ ⟨⟨v, hv, heq.symm⟩, heq ▸
        Sym2.mem_mk_right _ _⟩⟩
      subst heq
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact absurd rfl hne_c
      · rfl
    rw [SimpleGraph.edgeDegree_def, hfilt, Finset.card_singleton]
  have horig : ∀ v : V,
      let deg := (denseAuxGraph G p w).edgeIncCard M' (denseVertMk (.orig v)) -
        SimpleGraph.edgeDegree M_H v + SimpleGraph.edgeDegree R_new v
      origLower G (2 * p - 2) v ≤ deg ∧ deg ≤ origUpper G v := fun v ↦ by
    dsimp only
    by_cases hvC : v ∈ C_A
    · have hinc_eq : (denseAuxGraph G p w).edgeIncCard M' (denseVertMk (.orig v)) =
          SimpleGraph.edgeDegree M_H v := by
        rw [edgeIncCard_orig_eq_of_mem_denseCore hp hb hw_ind M' hA hvC]
        simp only [hAct, ↓reduceIte, add_zero]; rfl
      have hdeg_v : G.degree v = 2 * p - 1 := (mem_denseCore_iff.mp hvC).2.2
      rw [hinc_eq, hPM_deg v hvC, Nat.sub_self, Nat.zero_add, origLower_def, origUpper_def, hdeg_v]
      have hle_A : C_A.card ≤ 2 * p := hA.1 ▸ Finset.card_le_card (denseCore_subset A)
      change 4 ≤ C_A.card at h4
      by_cases hvc : v = c_A
      · subst hvc; rw [hRnew_deg_c]; split_ifs <;> omega
      · rw [hRnew_deg_other (Finset.mem_erase.mpr ⟨hvc, hvC⟩)]; split_ifs <;> omega
    · have h1 := edgeDegree_eq_zero_of_subset_inducedEdges hMH_core hvC
      have h2 := edgeDegree_eq_zero_of_subset_inducedEdges hRnew_sub_core hvC
      rw [h1, h2, Nat.sub_zero, Nat.add_zero]
      have hM'b := ((Graph.isIntervalMatching_def _ _ _ _).mp hM'.1 (denseVertMk (.orig v))).1
      have hM'u := ((Graph.isIntervalMatching_def _ _ _ _).mp hM'.1 (denseVertMk (.orig v))).2
      rw [denseLower_orig] at hM'b; rw [denseUpper_orig] at hM'u; exact ⟨hM'b, hM'u⟩
  obtain ⟨M₁, hM₁, _, hwt₁⟩ :=
    replaceDenseOrig_intervalMatching hM'.1 Finset.inter_subset_left hRnew_sub hdisj horig
  have hrA_core : G.IsPotentialOn w C_A (densePotential G p w A) :=
    (G.isPotentialOn_iff w C_A _).mpr fun x hx y hy hadj ↦
      (G.isPotentialOn_iff w A _).mp (densePotential_isPotentialOn hp hb hw_ind hA)
        x (denseCore_subset A hx) y (denseCore_subset A hy) hadj
  have hMH_wt : SimpleGraph.edgeSetWeight w M_H = ∑ x ∈ C_A, densePotential G p w A x := by
    rw [edgeSetWeight_eq_sum_edgeDegree_mul hrA_core hMH_core]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hPM_deg x hx]; simp
  have hRnew_wt : SimpleGraph.edgeSetWeight w R_new =
      ((C_A.card - 2 : ℕ) : ℝ) * densePotential G p w A c_A +
        ∑ x ∈ C_A, densePotential G p w A x := by
    rw [edgeSetWeight_eq_sum_edgeDegree_mul hrA_core hRnew_sub_core,
      ← Finset.add_sum_erase C_A _ hcA_mem, hRnew_deg_c]
    have hrest : ∑ x ∈ C_A.erase c_A,
        (SimpleGraph.edgeDegree R_new x : ℝ) * densePotential G p w A x =
        ∑ x ∈ C_A.erase c_A, densePotential G p w A x :=
      Finset.sum_congr rfl fun x hx ↦ by rw [hRnew_deg_other hx]; simp
    rw [hrest]; conv_rhs => rw [← Finset.add_sum_erase C_A _ hcA_mem]
    change 4 ≤ C_A.card at h4
    have hcast : ((C_A.card - 1 : ℕ) : ℝ) = ((C_A.card - 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : C_A.card - 1 = C_A.card - 2 + 1)
    rw [hcast]; ring
  have h2le : (2 : ℝ) ≤ ((C_A.card - 2 : ℕ) : ℝ) := by
    change 4 ≤ C_A.card at h4; exact_mod_cast (by omega : 2 ≤ C_A.card - 2)
  have hlt : SimpleGraph.edgeSetWeight w R_new < SimpleGraph.edgeSetWeight w M_H := by
    rw [hRnew_wt, hMH_wt]; nlinarith
  have hle_min := hM'.2 M₁ hM₁
  linarith

/-- Local backward-reduction step on an active dense set `A`: given a minimum-weight,
minimum-cardinality `(l, b)`-matching `M'₀`, its `A`-local edges modify into
`Ep_A ⊆ inducedEdges G A` covering every `K^p_2` of `A`, preserving external covering/non-edge
degrees, and with weight at most
`edgeSetWeight w (origEdgesOf M'₀ ∩ inducedEdges G A) + edgeWeightSum ... (M'₀ ∩ denseGadgetAll A)`.
-/
theorem active_dense_matching_to_covering (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    (hw : IsNonnegWeight G w) (hw_ind : IsPartiteVertexInduced G p 2 w)
    {M'₀ : Finset E(denseAuxGraph G p w)}
    (hM'₀ : IsMinWeightIntervalMatching (denseAuxGraph G p w)
      (denseLower G p w) (denseUpper G p w) (denseWeight G p w) M'₀)
    (hcard_min : ∀ N' : Finset E(denseAuxGraph G p w),
      IsMinWeightIntervalMatching (denseAuxGraph G p w)
        (denseLower G p w) (denseUpper G p w) (denseWeight G p w) N' → M'₀.card ≤ N'.card)
    {A : Finset V} (hA : A ∈ activeDenseSets G p w) :
    ∃ Ep_A : Finset (Sym2 V), Ep_A ⊆ inducedEdges G A ∧
      SimpleGraph.edgeSetWeight w Ep_A ≤
        SimpleGraph.edgeSetWeight w (origEdgesOf M'₀ ∩ inducedEdges G A) +
          (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (M'₀ ∩ denseGadgetAll A) ∧
      (∀ x : V,
        (1 ≤ SimpleGraph.edgeDegree (origEdgesOf M'₀ ∩ inducedEdges G A) x +
          (denseAuxGraph G p w).edgeIncCard (M'₀ ∩ denseGadgetAll A) (denseVertMk (.orig x)) →
          1 ≤ SimpleGraph.edgeDegree Ep_A x) ∧
        (x ∉ A → SimpleGraph.edgeDegree Ep_A x = 0)) ∧
      (∀ x ∈ denseCore G p A, 1 ≤ SimpleGraph.edgeDegree Ep_A x) ∧
      (∀ H : G.EquipartiteSubgraph p 2, H.verts = A → (H.edges ∩ Ep_A).Nonempty) := by
  classical
  have hAd := (mem_activeDenseSets_iff.mp hA).1
  set E_A := origEdgesOf M'₀ ∩ inducedEdges G A
  set Fd := M'₀ ∩ denseGadgetAll A
  set C_A := denseCore G p A; set c_A := activeDenseCenter G p w A hA
  have hcA_mem : c_A ∈ C_A := activeDenseCenter_mem hA
  have horig_sub := origEdgesOf_subset M'₀
  have hEA_sub : E_A ⊆ inducedEdges G A := Finset.inter_subset_right
  have hrA := densePotential_isPotentialOn hp hb hw_ind hAd
  have hw_edge : ∀ {x y : V}, x ∈ A → y ∈ A → G.Adj x y →
      w s(x, y) = densePotential G p w A x + densePotential G p w A y := fun hx hy hadj ↦
    (G.isPotentialOn_iff w A _).mp hrA _ hx _ hy hadj
  have hEA_deg_ge1 : ∀ x ∈ C_A, 1 ≤ SimpleGraph.edgeDegree E_A x +
      (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) := fun x hxC ↦ by
    have hlow := orig_edgeIncCard_lower_of_mem_denseCore hp hb hw_ind hM'₀.1 hAd hxC
    simp only [hA, ↓reduceIte] at hlow; exact hlow
  have hcov_of_witness : ∀ {Ep : Finset (Sym2 V)}, Ep ⊆ inducedEdges G A →
      (∀ x ∈ C_A, 1 ≤ SimpleGraph.edgeDegree Ep x) →
      ((∃ v ∈ C_A, 2 ≤ SimpleGraph.edgeDegree Ep v) ∨ (∃ e ∈ Ep, ∃ u ∈ e, u ∈ A \ C_A)) →
      ∀ H : G.EquipartiteSubgraph p 2, H.verts = A → (H.edges ∩ Ep).Nonempty :=
    fun hEp_sub hEp_deg hwit H hH ↦ by
      have htfae := (partite2_edges_tfae hb hAd
        (fun e he ↦ ⟨SimpleGraph.mem_edgeFinset.mp (mem_inducedEdges_iff.mp (hEp_sub he)).1,
          (mem_inducedEdges_iff.mp (hEp_sub he)).2⟩) hEp_deg).out 3 1
      exact htfae.mp hwit H hH
  rcases (denseGadget_slice_spec hM'₀.1 hA).2 with
      ⟨u₁, hu₁, u₂, hu₂, hadj, hwt_fd, hdeg_fd⟩ | ⟨hwt_fd, hdeg_fd⟩
  · have hu₂A := (Finset.mem_sdiff.mp hu₂).1
    let Ep := insert s(u₁, u₂) E_A
    have hEp_sub : Ep ⊆ inducedEdges G A :=
      Finset.insert_subset (mk_mem_inducedEdges.mpr ⟨hadj, hu₁, hu₂A⟩) hEA_sub
    have hEp_degC : ∀ x ∈ C_A, 1 ≤ SimpleGraph.edgeDegree Ep x := fun x hxC ↦ by
      have h1 := hEA_deg_ge1 x hxC
      have hfd := hdeg_fd x
      by_cases hx1 : x = u₁
      · subst hx1; exact Nat.succ_le_iff.mpr (edgeDegree_pos_iff.mpr
          ⟨s(x, u₂), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩)
      · have hx2 : x ≠ u₂ := fun h ↦ (Finset.mem_sdiff.mp hu₂).2 (h ▸ hxC)
        simp only [hx1, hx2, ↓reduceIte, add_zero] at hfd
        dsimp only [Fd] at h1
        exact (by omega : 1 ≤ SimpleGraph.edgeDegree E_A x).trans
          (edgeDegree_mono (Finset.subset_insert _ _) x)
    refine ⟨Ep, hEp_sub, ?_, fun x ↦ ⟨fun hpos ↦ ?_,
        fun hxA ↦ edgeDegree_eq_zero_of_subset_inducedEdges hEp_sub hxA⟩,
      hEp_degC, hcov_of_witness hEp_sub hEp_degC
        (Or.inr ⟨s(u₁, u₂), Finset.mem_insert_self _ _, u₂, Sym2.mem_mk_right _ _, hu₂⟩)⟩
    · have h0 := (isNonnegWeight_iff G w).mp hw s(u₁, u₂) hadj
      have h1 := edgeSetWeight_insert_le w (M := E_A) h0
      rw [hw_edge hu₁ hu₂A hadj] at h1
      dsimp only [Ep, Fd]
      rw [hwt_fd]; linarith
    · have hfd := hdeg_fd x
      by_cases hx1 : x = u₁
      · subst hx1; exact Nat.succ_le_iff.mpr (edgeDegree_pos_iff.mpr
          ⟨s(x, u₂), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩)
      · by_cases hx2 : x = u₂
        · subst hx2; exact Nat.succ_le_iff.mpr (edgeDegree_pos_iff.mpr
            ⟨s(u₁, x), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩)
        · simp only [hx1, hx2, ↓reduceIte, add_zero] at hfd
          dsimp only [Fd] at hpos
          exact (by omega : 1 ≤ SimpleGraph.edgeDegree E_A x).trans
            (edgeDegree_mono (Finset.subset_insert _ _) x)
  · have hEA_degC : ∀ x ∈ C_A, x ≠ c_A → 1 ≤ SimpleGraph.edgeDegree E_A x := fun x hxC hxc ↦ by
      have h1 := hEA_deg_ge1 x hxC; have hfd := hdeg_fd x
      have hxc' : x ≠ activeDenseCenter G p w A hA := hxc
      simp only [hxc', ↓reduceIte] at hfd
      dsimp only [Fd] at h1; omega
    have hcA_nonneg : 0 ≤ densePotential G p w A c_A := densePotential_activeDenseCenter_nonneg hA
    by_cases hSubB1 : ∃ e ∈ E_A, ∀ x ∈ e, x ∈ C_A.erase c_A
    · obtain ⟨e, heEA, hboth⟩ := hSubB1
      induction e using Sym2.ind with | _ v₁ v₂ =>
        obtain ⟨hadj12, hv₁A, hv₂A⟩ := mk_mem_inducedEdges.mp (hEA_sub heEA)
        have hv₁er := hboth v₁ (Sym2.mem_mk_left _ _)
        have hv₂er := hboth v₂ (Sym2.mem_mk_right _ _)
        have hv₁C := Finset.mem_of_mem_erase hv₁er; have hv₂C := Finset.mem_of_mem_erase hv₂er
        have hv₁ne := Finset.ne_of_mem_erase hv₁er; have hv₂ne := Finset.ne_of_mem_erase hv₂er
        have hv12 := G.ne_of_adj hadj12
        have hadj_c1 : G.Adj c_A v₁ := denseCore_isClique hAd.1 hcA_mem hv₁C hv₁ne.symm
        have hadj_c2 : G.Adj c_A v₂ := denseCore_isClique hAd.1 hcA_mem hv₂C hv₂ne.symm
        let Ep := insert s(c_A, v₁) (insert s(c_A, v₂) (E_A.erase s(v₁, v₂)))
        have hEp_sub : Ep ⊆ inducedEdges G A := Finset.insert_subset
          (mk_mem_inducedEdges.mpr ⟨hadj_c1, denseCore_subset A hcA_mem, hv₁A⟩)
          (Finset.insert_subset
            (mk_mem_inducedEdges.mpr ⟨hadj_c2, denseCore_subset A hcA_mem, hv₂A⟩)
            ((Finset.erase_subset _ _).trans hEA_sub))
        have hEp_deg : ∀ x : V, (x ∈ C_A → 1 ≤ SimpleGraph.edgeDegree Ep x) ∧
            (1 ≤ SimpleGraph.edgeDegree E_A x +
              (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) →
              1 ≤ SimpleGraph.edgeDegree Ep x) := fun x ↦ by
          by_cases hx12 : x = c_A ∨ x = v₁ ∨ x = v₂
          · have hpos := edgeDegree_insert_two_pos (E := E_A.erase s(v₁, v₂)) hx12
            exact ⟨fun _ ↦ hpos, fun _ ↦ hpos⟩
          · push Not at hx12; obtain ⟨hxc, hxv₁, hxv₂⟩ := hx12
            have heq : SimpleGraph.edgeDegree Ep x = SimpleGraph.edgeDegree E_A x := by
              have h1 := edgeDegree_mono (Finset.subset_insert s(c_A, v₂) (E_A.erase s(v₁, v₂))) x
              have h2 := edgeDegree_mono
                (Finset.subset_insert s(c_A, v₁) (insert s(c_A, v₂) (E_A.erase s(v₁, v₂)))) x
              rw [edgeDegree_erase_of_mem heEA x] at h1
              have hnot : x ∉ s(v₁, v₂) := by simp [Sym2.mem_iff, hxv₁, hxv₂]
              simp only [hnot, ↓reduceIte, Nat.sub_zero] at h1
              refine le_antisymm ?_ (h1.trans h2)
              have hsub : Ep.filter (fun d ↦ x ∈ d) ⊆ E_A.filter (fun d ↦ x ∈ d) := fun d hd ↦ by
                have ⟨hdEp, hxd⟩ := Finset.mem_filter.mp hd
                simp only [Ep, Finset.mem_insert, Finset.mem_erase] at hdEp
                rcases hdEp with rfl | rfl | ⟨_, hdE⟩
                · simp [Sym2.mem_iff, hxc, hxv₁] at hxd
                · simp [Sym2.mem_iff, hxc, hxv₂] at hxd
                · exact Finset.mem_filter.mpr ⟨hdE, hxd⟩
              simpa only [SimpleGraph.edgeDegree_def] using Finset.card_le_card hsub
            rw [heq]; have hfd := hdeg_fd x
            have hxc' : x ≠ activeDenseCenter G p w A hA := hxc
            simp only [hxc', ↓reduceIte] at hfd
            exact ⟨fun hxC ↦ hEA_degC x hxC hxc, fun hpos ↦ by dsimp only [Fd] at hpos; omega⟩
        have hdeg_cA_2 : 2 ≤ SimpleGraph.edgeDegree Ep c_A := by
          have hc12 : s(c_A, v₁) ≠ s(c_A, v₂) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> [exact hv12 hEq; exact hv₁ne hEq]
          have hsub : ({s(c_A, v₁), s(c_A, v₂)} : Finset (Sym2 V)) ⊆ Ep.filter (fun d ↦ c_A ∈ d) :=
            fun d hd ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hd
              rcases hd with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
              · exact Finset.mem_filter.mpr
                  ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Sym2.mem_mk_left _ _⟩
          rw [SimpleGraph.edgeDegree_def]
          simpa only [Finset.card_pair hc12] using Finset.card_le_card hsub
        refine ⟨Ep, hEp_sub, ?_, fun x ↦ ⟨(hEp_deg x).2,
            fun hxA ↦ edgeDegree_eq_zero_of_subset_inducedEdges hEp_sub hxA⟩,
          fun x hxC ↦ (hEp_deg x).1 hxC,
          hcov_of_witness hEp_sub (fun x hxC ↦ (hEp_deg x).1 hxC)
            (Or.inl ⟨c_A, hcA_mem, hdeg_cA_2⟩)⟩
        · have hw1 := (isNonnegWeight_iff G w).mp hw s(c_A, v₁) hadj_c1
          have hw2 := (isNonnegWeight_iff G w).mp hw s(c_A, v₂) hadj_c2
          have h1 := edgeSetWeight_insert_le w (M := insert s(c_A, v₂) (E_A.erase s(v₁, v₂))) hw1
          have h2 := edgeSetWeight_insert_le w (M := E_A.erase s(v₁, v₂)) hw2
          rw [hw_edge (denseCore_subset A hcA_mem) hv₁A hadj_c1] at h1
          rw [hw_edge (denseCore_subset A hcA_mem) hv₂A hadj_c2,
            edgeSetWeight_erase_of_mem w heEA, hw_edge hv₁A hv₂A hadj12] at h2
          dsimp only [Ep, Fd]
          rw [hwt_fd]
          linarith
    · push Not at hSubB1
      let CenMatch := (C_A.erase c_A).filter fun v ↦ s(c_A, v) ∈ E_A
      have hCenMatch_le : CenMatch.card ≤ 1 := by
        by_contra hgt; push Not at hgt
        obtain ⟨v₁, hv₁m, v₂, hv₂m, hv12⟩ := Finset.one_lt_card.mp hgt
        obtain ⟨hv₁er, hv₁E⟩ := Finset.mem_filter.mp hv₁m
        obtain ⟨hv₂er, hv₂E⟩ := Finset.mem_filter.mp hv₂m
        have hv₁C := Finset.mem_of_mem_erase hv₁er; have hv₂C := Finset.mem_of_mem_erase hv₂er
        have hv₁ne := Finset.ne_of_mem_erase hv₁er; have hv₂ne := Finset.ne_of_mem_erase hv₂er
        have hvv_not_EA : s(v₁, v₂) ∉ E_A := fun hm ↦
          (hSubB1 s(v₁, v₂) hm).elim fun x ⟨hx, hnot⟩ ↦
            by rcases Sym2.mem_iff.mp hx with rfl | rfl <;> contradiction
        have hvv_not_orig : s(v₁, v₂) ∉ origEdgesOf M'₀ := fun hm ↦
          hvv_not_EA (Finset.mem_inter.mpr ⟨hm, mk_mem_inducedEdges.mpr
            ⟨denseCore_isClique hAd.1 hv₁C hv₂C hv12, denseCore_subset A hv₁C,
              denseCore_subset A hv₂C⟩⟩)
        let R_old : Finset (Sym2 V) := {s(c_A, v₁), s(c_A, v₂)}
        let R_new : Finset (Sym2 V) := {s(v₁, v₂)}
        have hRold_ne : s(c_A, v₁) ≠ s(c_A, v₂) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> [exact hv12 hEq; exact hv₁ne hEq]
        have hRold_sub : R_old ⊆ origEdgesOf M'₀ := fun e he ↦ by
          simp only [R_old, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> [exact (Finset.mem_inter.mp hv₁E).1;
            exact (Finset.mem_inter.mp hv₂E).1]
        have hRnew_sub : R_new ⊆ G.edgeFinset := Finset.singleton_subset_iff.mpr
          (SimpleGraph.mem_edgeFinset.mpr (denseCore_isClique hAd.1 hv₁C hv₂C hv12))
        have hdisj : Disjoint (origEdgesOf M'₀ \ R_old) R_new := Finset.disjoint_singleton_right.mpr
          fun hm ↦ hvv_not_orig (Finset.mem_sdiff.mp hm).1
        have hRold_deg : ∀ v : V, SimpleGraph.edgeDegree R_old v =
            if v = c_A then 2 else if v = v₁ ∨ v = v₂ then 1 else 0 := fun v ↦ by
          rw [edgeDegree_insert_of_notMem (Finset.notMem_singleton.mpr hRold_ne),
            edgeDegree_singleton]
          by_cases hvc : v = c_A
          · subst hvc; simp
          · by_cases hv1 : v = v₁
            · subst hv1; simp [hvc, Sym2.mem_iff, hv12]
            · by_cases hv2 : v = v₂
              · subst hv2; simp [hvc, Sym2.mem_iff, hv12.symm]
              · simp [hvc, hv1, hv2, Sym2.mem_iff]
        have hRnew_deg : ∀ v : V, SimpleGraph.edgeDegree R_new v =
            if v = v₁ ∨ v = v₂ then 1 else 0 := fun v ↦ by
          rw [edgeDegree_singleton]
          by_cases hv1 : v = v₁ <;> by_cases hv2 : v = v₂ <;> simp [hv1, hv2, Sym2.mem_iff]
        have horig : ∀ v : V,
            let deg := (denseAuxGraph G p w).edgeIncCard M'₀ (denseVertMk (.orig v)) -
              SimpleGraph.edgeDegree R_old v + SimpleGraph.edgeDegree R_new v
            origLower G (2 * p - 2) v ≤ deg ∧ deg ≤ origUpper G v := fun v ↦ by
          dsimp only
          have hM'b := ((Graph.isIntervalMatching_def _ _ _ _).mp hM'₀.1 (denseVertMk (.orig v))).1
          have hM'u := ((Graph.isIntervalMatching_def _ _ _ _).mp hM'₀.1 (denseVertMk (.orig v))).2
          rw [denseLower_orig] at hM'b; rw [denseUpper_orig] at hM'u
          have hinc_ge : SimpleGraph.edgeDegree R_old v ≤
              (denseAuxGraph G p w).edgeIncCard M'₀ (denseVertMk (.orig v)) := by
            rw [edgeIncCard_denseAuxGraph_orig_decomp]
            exact (edgeDegree_mono hRold_sub v).trans (by omega)
          by_cases hvc : v = c_A
          · have hdeg_v : G.degree c_A = 2 * p - 1 := (mem_denseCore_iff.mp hcA_mem).2.2
            have hinc_eq : (denseAuxGraph G p w).edgeIncCard M'₀ (denseVertMk (.orig c_A)) =
                SimpleGraph.edgeDegree (origEdgesOf M'₀) c_A + 2 := by
              rw [edgeIncCard_orig_eq_of_mem_denseCore hp hb hw_ind M'₀ hAd hcA_mem,
                edgeDegree_inter_inducedEdges_of_mem_denseCore horig_sub hcA_mem]
              simp only [hA, ↓reduceIte]
              have hfdv := hdeg_fd c_A; dsimp only [c_A] at hfdv
              simp only [↓reduceIte] at hfdv; rw [hfdv]
            have hle_deg : SimpleGraph.edgeDegree R_old c_A ≤
                SimpleGraph.edgeDegree (origEdgesOf M'₀) c_A := edgeDegree_mono hRold_sub c_A
            have hRold_v : SimpleGraph.edgeDegree R_old c_A = 2 := by rw [hRold_deg c_A]; simp
            have hRnew_v : SimpleGraph.edgeDegree R_new c_A = 0 := by
              rw [hRnew_deg c_A]; simp [hv₁ne.symm, hv₂ne.symm]
            rw [hvc, hinc_eq, hRold_v, hRnew_v, origLower_def, origUpper_def, hdeg_v]
            rw [hvc, origUpper_def, hdeg_v, hinc_eq] at hM'u
            split_ifs <;> omega
          · have hR : SimpleGraph.edgeDegree R_old v = SimpleGraph.edgeDegree R_new v := by
              rw [hRold_deg v, hRnew_deg v, ite_eq_right_iff.mpr fun h ↦ absurd h hvc]
            rw [hR]
            have : (denseAuxGraph G p w).edgeIncCard M'₀ (denseVertMk (.orig v)) -
                SimpleGraph.edgeDegree R_new v + SimpleGraph.edgeDegree R_new v =
                (denseAuxGraph G p w).edgeIncCard M'₀ (denseVertMk (.orig v)) :=
              Nat.sub_add_cancel (hR ▸ hinc_ge)
            rw [this]; exact ⟨hM'b, hM'u⟩
        obtain ⟨M₁, hM₁, hcard₁, hwt₁⟩ := replaceDenseOrig_intervalMatching hM'₀.1 hRold_sub
          hRnew_sub hdisj horig
        have hRold_wt : SimpleGraph.edgeSetWeight w R_old =
            2 * densePotential G p w A c_A + densePotential G p w A v₁ +
              densePotential G p w A v₂ := by
          rw [show R_old = insert s(c_A, v₁) {s(c_A, v₂)} from rfl,
            edgeSetWeight_insert_of_notMem w (Finset.notMem_singleton.mpr hRold_ne),
            SimpleGraph.edgeSetWeight_def, Finset.sum_singleton,
            hw_edge (denseCore_subset A hcA_mem) (denseCore_subset A hv₁C)
              (denseCore_isClique hAd.1 hcA_mem hv₁C hv₁ne.symm),
            hw_edge (denseCore_subset A hcA_mem) (denseCore_subset A hv₂C)
              (denseCore_isClique hAd.1 hcA_mem hv₂C hv₂ne.symm)]
          ring
        have hRnew_wt : SimpleGraph.edgeSetWeight w R_new =
            densePotential G p w A v₁ + densePotential G p w A v₂ := by
          rw [SimpleGraph.edgeSetWeight_def, Finset.sum_singleton,
            hw_edge (denseCore_subset A hv₁C) (denseCore_subset A hv₂C)
              (denseCore_isClique hAd.1 hv₁C hv₂C hv12)]
        have hM₁_le : (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M₁ ≤
            (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M'₀ := by linarith
        have hM₁_min : IsMinWeightIntervalMatching (denseAuxGraph G p w)
            (denseLower G p w) (denseUpper G p w) (denseWeight G p w) M₁ :=
          ⟨hM₁, fun N' hN' ↦ (hM₁_le.trans (hM'₀.2 N' hN'))⟩
        have hcard_le := hcard_min M₁ hM₁_min
        have hRold_c : R_old.card = 2 := Finset.card_pair hRold_ne
        have hRnew_c : R_new.card = 1 := Finset.card_singleton _
        omega
      have h4 := (denseCore_even_and_four_le hp hb hAd).2
      change 4 ≤ C_A.card at h4
      have hNonCen_gt1 : 1 < ((C_A.erase c_A) \ CenMatch).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
          Finset.card_erase_of_mem hcA_mem]
        dsimp only [CenMatch] at hCenMatch_le; omega
      obtain ⟨v₁, hv₁sd, v₂, hv₂sd, hv12⟩ := Finset.one_lt_card.mp hNonCen_gt1
      have hv₁er := (Finset.mem_sdiff.mp hv₁sd).1; have hv₁nc := (Finset.mem_sdiff.mp hv₁sd).2
      have hv₂er := (Finset.mem_sdiff.mp hv₂sd).1; have hv₂nc := (Finset.mem_sdiff.mp hv₂sd).2
      have hv₁C := Finset.mem_of_mem_erase hv₁er; have hv₂C := Finset.mem_of_mem_erase hv₂er
      have hv₁ne := Finset.ne_of_mem_erase hv₁er; have hv₂ne := Finset.ne_of_mem_erase hv₂er
      have hnbr_out : ∀ {v : V}, v ∈ C_A.erase c_A → v ∉ CenMatch →
          ∃ u ∈ A \ C_A, s(v, u) ∈ E_A := fun {v} hve hvn ↦ by
        have hvC := Finset.mem_of_mem_erase hve; have hvne := Finset.ne_of_mem_erase hve
        obtain ⟨e, heEA, hve'⟩ := edgeDegree_pos_iff.mp (hEA_degC v hvC hvne)
        obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve'
        obtain ⟨hadj, _, huA⟩ := mk_mem_inducedEdges.mp (hEA_sub heEA)
        refine ⟨u, Finset.mem_sdiff.mpr ⟨huA, fun huC ↦ ?_⟩, heEA⟩
        by_cases huc : u = c_A
        · subst huc; exact hvn (Finset.mem_filter.mpr ⟨hve, by rwa [Sym2.eq_swap]⟩)
        · exact (hSubB1 s(v, u) heEA).elim fun x ⟨hx, hnot⟩ ↦
            by rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
              [exact hnot hve; exact hnot (Finset.mem_erase.mpr ⟨huc, huC⟩)]
      obtain ⟨u₁, hu₁AC, he₁⟩ := hnbr_out hv₁er hv₁nc
      obtain ⟨u₂, hu₂AC, he₂⟩ := hnbr_out hv₂er hv₂nc
      have hu₁A := (Finset.mem_sdiff.mp hu₁AC).1; have hu₂A := (Finset.mem_sdiff.mp hu₂AC).1
      have hadj₁ := (mk_mem_inducedEdges.mp (hEA_sub he₁)).1
      have hadj₂ := (mk_mem_inducedEdges.mp (hEA_sub he₂)).1
      have hadj12 : G.Adj v₁ v₂ := denseCore_isClique hAd.1 hv₁C hv₂C hv12
      have hadj_cu₁ : G.Adj c_A u₁ := adj_of_mem_denseCore hAd.1 hcA_mem hu₁A
        (fun h ↦ (Finset.mem_sdiff.mp hu₁AC).2 (h ▸ hcA_mem))
      have hadj_cu₂ : G.Adj c_A u₂ := adj_of_mem_denseCore hAd.1 hcA_mem hu₂A
        (fun h ↦ (Finset.mem_sdiff.mp hu₂AC).2 (h ▸ hcA_mem))
      have hv₁u₁ : v₁ ≠ u₁ := G.ne_of_adj hadj₁; have hv₂u₂ : v₂ ≠ u₂ := G.ne_of_adj hadj₂
      have hv₁u₂ : v₁ ≠ u₂ := fun h ↦ (Finset.mem_sdiff.mp hu₂AC).2 (h ▸ hv₁C)
      have hv₂u₁ : v₂ ≠ u₁ := fun h ↦ (Finset.mem_sdiff.mp hu₁AC).2 (h ▸ hv₂C)
      have hcu₁ : c_A ≠ u₁ := G.ne_of_adj hadj_cu₁; have hcu₂ : c_A ≠ u₂ := G.ne_of_adj hadj_cu₂
      have he12 : s(v₁, u₁) ≠ s(v₂, u₂) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hv12 h1; exact hv₁u₂ h1]
      have he₂' : s(v₂, u₂) ∈ E_A.erase s(v₁, u₁) := Finset.mem_erase.mpr ⟨he12.symm, he₂⟩
      let E₀ := (E_A.erase s(v₁, u₁)).erase s(v₂, u₂)
      let Ep := insert s(v₁, v₂) (insert s(c_A, u₁) (insert s(c_A, u₂) E₀))
      have hEp_sub : Ep ⊆ inducedEdges G A := Finset.insert_subset
        (mk_mem_inducedEdges.mpr ⟨hadj12, denseCore_subset A hv₁C, denseCore_subset A hv₂C⟩)
        (Finset.insert_subset (mk_mem_inducedEdges.mpr ⟨hadj_cu₁, denseCore_subset A hcA_mem, hu₁A⟩)
          (Finset.insert_subset
            (mk_mem_inducedEdges.mpr ⟨hadj_cu₂, denseCore_subset A hcA_mem, hu₂A⟩)
            (((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans hEA_sub)))
      have hEp_deg : ∀ x : V, (x ∈ C_A → 1 ≤ SimpleGraph.edgeDegree Ep x) ∧
          (1 ≤ SimpleGraph.edgeDegree E_A x +
            (denseAuxGraph G p w).edgeIncCard Fd (denseVertMk (.orig x)) →
            1 ≤ SimpleGraph.edgeDegree Ep x) := fun x ↦ by
        have hfd := hdeg_fd x
        by_cases hxvc : x = v₁ ∨ x = v₂ ∨ x = c_A
        · rcases hxvc with rfl | rfl | hxc
          · have hp2 : 1 ≤ SimpleGraph.edgeDegree Ep x := Nat.succ_le_iff.mpr
              (edgeDegree_pos_iff.mpr ⟨s(x, v₂), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩)
            exact ⟨fun _ ↦ hp2, fun _ ↦ hp2⟩
          · have hp2 : 1 ≤ SimpleGraph.edgeDegree Ep x := Nat.succ_le_iff.mpr
              (edgeDegree_pos_iff.mpr ⟨s(v₁, x), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩)
            exact ⟨fun _ ↦ hp2, fun _ ↦ hp2⟩
          · rw [hxc]
            have hp2 : 1 ≤ SimpleGraph.edgeDegree Ep c_A := Nat.succ_le_iff.mpr
              (edgeDegree_pos_iff.mpr ⟨s(c_A, u₁),
                Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Sym2.mem_mk_left _ _⟩)
            exact ⟨fun _ ↦ hp2, fun _ ↦ hp2⟩
        · push Not at hxvc; obtain ⟨hxv₁, hxv₂, hxc⟩ := hxvc
          have hxc' : x ≠ activeDenseCenter G p w A hA := hxc
          simp only [hxc', ↓reduceIte] at hfd
          by_cases hxu₁ : x = u₁
          · subst hxu₁
            have hp2 : 1 ≤ SimpleGraph.edgeDegree Ep x := Nat.succ_le_iff.mpr
              (edgeDegree_pos_iff.mpr ⟨s(c_A, x),
                Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Sym2.mem_mk_right _ _⟩)
            exact ⟨fun _ ↦ hp2, fun _ ↦ hp2⟩
          · by_cases hxu₂ : x = u₂
            · subst hxu₂
              have hp2 : 1 ≤ SimpleGraph.edgeDegree Ep x := Nat.succ_le_iff.mpr
                (edgeDegree_pos_iff.mpr ⟨s(c_A, x),
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
                  Sym2.mem_mk_right _ _⟩)
              exact ⟨fun _ ↦ hp2, fun _ ↦ hp2⟩
            · have hE_le : SimpleGraph.edgeDegree E_A x ≤ SimpleGraph.edgeDegree Ep x := by
                have hsub : E_A.filter (fun d ↦ x ∈ d) ⊆ Ep.filter (fun d ↦ x ∈ d) := fun d hd ↦ by
                  have ⟨hdE, hxd⟩ := Finset.mem_filter.mp hd
                  have hne1 : d ≠ s(v₁, u₁) := fun h ↦ by
                    rw [h, Sym2.mem_iff] at hxd; rcases hxd with rfl | rfl <;> contradiction
                  have hne2 : d ≠ s(v₂, u₂) := fun h ↦ by
                    rw [h, Sym2.mem_iff] at hxd; rcases hxd with rfl | rfl <;> contradiction
                  exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
                      ⟨hne2, Finset.mem_erase.mpr ⟨hne1, hdE⟩⟩))), hxd⟩
                simpa only [SimpleGraph.edgeDegree_def] using Finset.card_le_card hsub
              exact ⟨fun hxC ↦ (hEA_degC x hxC hxc).trans hE_le,
                fun hpos ↦ by dsimp only [Fd] at hpos; omega⟩
      refine ⟨Ep, hEp_sub, ?_, fun x ↦ ⟨(hEp_deg x).2,
          fun hxA ↦ edgeDegree_eq_zero_of_subset_inducedEdges hEp_sub hxA⟩,
        fun x hxC ↦ (hEp_deg x).1 hxC,
        hcov_of_witness hEp_sub (fun x hxC ↦ (hEp_deg x).1 hxC)
          (Or.inr ⟨s(c_A, u₁), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), u₁,
            Sym2.mem_mk_right _ _, hu₁AC⟩)⟩
      · have hw12 := (isNonnegWeight_iff G w).mp hw s(v₁, v₂) hadj12
        have hw_cu₁ := (isNonnegWeight_iff G w).mp hw s(c_A, u₁) hadj_cu₁
        have hw_cu₂ := (isNonnegWeight_iff G w).mp hw s(c_A, u₂) hadj_cu₂
        have h1 := edgeSetWeight_insert_le w (M := insert s(c_A, u₁) (insert s(c_A, u₂) E₀)) hw12
        have h2 := edgeSetWeight_insert_le w (M := insert s(c_A, u₂) E₀) hw_cu₁
        have h3 := edgeSetWeight_insert_le w (M := E₀) hw_cu₂
        rw [hw_edge (denseCore_subset A hv₁C) (denseCore_subset A hv₂C) hadj12] at h1
        rw [hw_edge (denseCore_subset A hcA_mem) hu₁A hadj_cu₁] at h2
        rw [hw_edge (denseCore_subset A hcA_mem) hu₂A hadj_cu₂] at h3
        dsimp only [E₀] at h3
        rw [edgeSetWeight_erase_of_mem w he₂', edgeSetWeight_erase_of_mem w he₁,
          hw_edge (denseCore_subset A hv₁C) hu₁A hadj₁,
          hw_edge (denseCore_subset A hv₂C) hu₂A hadj₂] at h3
        dsimp only [Ep, Fd]
        rw [hwt_fd]
        linarith

end MatchingToCovering

/-! ### 3. Main Optimality Reductions and Complement Duality ($p \ge 3$, $q = 2$) -/

section OptimalityTheorems

variable {V : Type*}

/-- For `3 ≤ p` and `q = 2`, every minimum-weight `(l, b)`-matching `M'` of `denseAuxGraph G p w`
induces a `K^p_2`-covering co-`(2 * p - 2)`-matching `Mbar` of `G` with
`edgeSetWeight w Mbar ≤ edgeWeightSum (denseWeight G p w) M'`. -/
theorem thm_partite_2_matching_to_opt {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    {w : Sym2 V → ℝ} (hw : IsNonnegWeight G w) (hw_ind : IsPartiteVertexInduced G p 2 w)
    {M' : Finset E(denseAuxGraph G p w)}
    (hM' : IsMinWeightIntervalMatching (denseAuxGraph G p w)
      (denseLower G p w) (denseUpper G p w) (denseWeight G p w) M') :
    ∃ Mbar : Finset (Sym2 V),
      G.IsPartiteCoveringCoTMatching p 2 (2 * p - 2) Mbar ∧
      SimpleGraph.edgeSetWeight w Mbar ≤
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' := by
  classical
  obtain ⟨M'₀, hM'₀, hwt_eq, hcard_min⟩ := exists_minCard_minWeight_isIntervalMatching hM'
  have hprob_loc : ∀ H : {H // H ∈ probKptFinset G p w},
      ∃ Ep : Finset (Sym2 V), Ep ⊆ inducedEdges G H.1.verts ∧
        SimpleGraph.edgeSetWeight w Ep ≤
          SimpleGraph.edgeSetWeight w (origEdgesOf M'₀ ∩ inducedEdges G H.1.verts) +
            (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (M'₀ ∩ probGadgetAll H.1) ∧
        (H.1.edges ∩ Ep).Nonempty ∧
        (∀ v : V,
          (1 ≤ SimpleGraph.edgeDegree (origEdgesOf M'₀ ∩ inducedEdges G H.1.verts) v +
            (denseAuxGraph G p w).edgeIncCard (M'₀ ∩ probGadgetAll H.1) (denseVertMk (.orig v)) →
            1 ≤ SimpleGraph.edgeDegree Ep v) ∧
          (v ∉ H.1.verts → SimpleGraph.edgeDegree Ep v = 0)) := fun H ↦ by
    obtain ⟨c₁, c₂, hc₁, hc₂, hne, u₁, hu₁, u₂, hu₂, hslice⟩ := probGadget_slice_spec hp hM'₀.1 H.2
    have hsp := mkProbGadget_spec hp H.2 hc₁ hc₂ hne hu₁ hu₂
    have hadj := H.1.adj_of_ne c₁ hc₁ c₂ hc₂ hne u₁ hu₁ u₂ hu₂
    have hr := H.1.isPotential_extractPotential ((isPartiteVertexInduced_def G p 2 w ▸ hw_ind) H.1)
    have hw_e := (H.1.isPotential_iff w _).mp hr c₁ hc₁ c₂ hc₂ hne u₁ hu₁ u₂ hu₂
    let E_H := origEdgesOf M'₀ ∩ inducedEdges G H.1.verts
    let Ep := insert s(u₁, u₂) E_H
    have hEp_sub : Ep ⊆ inducedEdges G H.1.verts := Finset.insert_subset
      (mk_mem_inducedEdges.mpr ⟨hadj, EquipartiteSubgraph.mem_verts_of_mem hc₁ hu₁,
        EquipartiteSubgraph.mem_verts_of_mem hc₂ hu₂⟩) Finset.inter_subset_right
    refine ⟨Ep, hEp_sub, ?_, ⟨s(u₁, u₂), Finset.mem_inter.mpr ⟨EquipartiteSubgraph.mk_mem_edges.mpr
        ⟨c₁, hc₁, c₂, hc₂, hne, hu₁, hu₂⟩, Finset.mem_insert_self _ _⟩⟩, fun v ↦ ⟨fun hpos ↦ ?_,
      fun hvH ↦ edgeDegree_eq_zero_of_subset_inducedEdges hEp_sub hvH⟩⟩
    · have h0 := (isNonnegWeight_iff G w).mp hw s(u₁, u₂) hadj
      have h1 := edgeSetWeight_insert_le w (M := E_H) h0
      have hwt_slice : (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w)
          (M'₀ ∩ probGadgetAll H.1) = H.1.extractPotential w u₁ + H.1.extractPotential w u₂ := by
        rw [hslice, hsp.2.2.1]
      rw [hwt_slice, ← hw_e]; linarith
    · have hinc : (denseAuxGraph G p w).edgeIncCard (M'₀ ∩ probGadgetAll H.1)
          (denseVertMk (.orig v)) = (if v = u₁ then 1 else 0) + (if v = u₂ then 1 else 0) := by
        rw [hslice, hsp.2.2.2.1 v]
      rw [hinc] at hpos
      by_cases hv1 : v = u₁
      · subst hv1; exact Nat.succ_le_iff.mpr (edgeDegree_pos_iff.mpr
          ⟨s(v, u₂), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩)
      · by_cases hv2 : v = u₂
        · subst hv2; exact Nat.succ_le_iff.mpr (edgeDegree_pos_iff.mpr
            ⟨s(u₁, v), Finset.mem_insert_self _ _, Sym2.mem_mk_right _ _⟩)
        · simp only [hv1, hv2, ↓reduceIte, add_zero] at hpos
          exact hpos.trans (edgeDegree_mono (Finset.subset_insert _ _) v)
  have hdense_loc : ∀ A : {A // A ∈ activeDenseSets G p w},
      ∃ Ep_A : Finset (Sym2 V), Ep_A ⊆ inducedEdges G A.1 ∧
        SimpleGraph.edgeSetWeight w Ep_A ≤
          SimpleGraph.edgeSetWeight w (origEdgesOf M'₀ ∩ inducedEdges G A.1) +
            (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (M'₀ ∩ denseGadgetAll A.1) ∧
        (∀ x : V,
          (1 ≤ SimpleGraph.edgeDegree (origEdgesOf M'₀ ∩ inducedEdges G A.1) x +
            (denseAuxGraph G p w).edgeIncCard (M'₀ ∩ denseGadgetAll A.1)
              (denseVertMk (.orig x)) →
            1 ≤ SimpleGraph.edgeDegree Ep_A x) ∧
          (x ∉ A.1 → SimpleGraph.edgeDegree Ep_A x = 0)) ∧
        (∀ x ∈ denseCore G p A.1, 1 ≤ SimpleGraph.edgeDegree Ep_A x) ∧
        (∀ H : G.EquipartiteSubgraph p 2, H.verts = A.1 → (H.edges ∩ Ep_A).Nonempty) :=
    fun A ↦ active_dense_matching_to_covering hp hb hw hw_ind hM'₀ hcard_min A.2
  let Ep : G.EquipartiteSubgraph p 2 → Finset (Sym2 V) := fun H ↦
    if hH : H ∈ probKptFinset G p w then (hprob_loc ⟨H, hH⟩).choose else ∅
  let Ed : Finset V → Finset (Sym2 V) := fun A ↦
    if hA : A ∈ activeDenseSets G p w then (hdense_loc ⟨A, hA⟩).choose else ∅
  have hEp_sub : ∀ H ∈ probKptFinset G p w, Ep H ⊆ inducedEdges G H.verts := fun H hH ↦ by
    simp only [Ep, hH, ↓reduceDIte]; exact (hprob_loc ⟨H, hH⟩).choose_spec.1
  have hEd_sub : ∀ A ∈ activeDenseSets G p w, Ed A ⊆ inducedEdges G A := fun A hA ↦ by
    simp only [Ed, hA, ↓reduceDIte]; exact (hdense_loc ⟨A, hA⟩).choose_spec.1
  let U := ((probKptFinset G p w).biUnion fun H ↦ inducedEdges G H.verts) ∪
    ((activeDenseSets G p w).biUnion fun A ↦ inducedEdges G A)
  let Mbar₀ := (origEdgesOf M'₀ \ U) ∪ (probKptFinset G p w).biUnion Ep ∪
    (activeDenseSets G p w).biUnion Ed
  obtain ⟨hMbar₀_sub_imp, hMbar₀_wt, hMbar₀_deg⟩ :=
    reassemble_orig_edges hp hb hw_ind (origEdgesOf M'₀) hEp_sub hEd_sub
  obtain ⟨_, hOrig_wt_part, hOrig_deg_part⟩ :=
    reassemble_orig_edges (G := G) (p := p) (w := w) hp hb hw_ind (origEdgesOf M'₀)
      (Ep := fun H ↦ origEdgesOf M'₀ ∩ inducedEdges G H.verts)
      (Ed := fun A ↦ origEdgesOf M'₀ ∩ inducedEdges G A)
      (fun H (_ : H ∈ probKptFinset G p w) ↦ Finset.inter_subset_right)
      (fun A (_ : A ∈ activeDenseSets G p w) ↦ Finset.inter_subset_right)
  have hOrig_eq := orig_partition_self (G := G) (p := p) (w := w) (origEdgesOf M'₀)
  have hMbar₀_sub : Mbar₀ ⊆ G.edgeFinset := hMbar₀_sub_imp (origEdgesOf_subset M'₀)
  have hco₀ : G.IsCoTMatching (2 * p - 2) Mbar₀ := by
    rw [SimpleGraph.isCoTMatching_iff_of_degree_le G ((isBoundedGraph_iff G (2 * p - 2)).mp hb)]
    refine ⟨hMbar₀_sub, fun v hv ↦ ?_⟩
    have hlow := ((Graph.isIntervalMatching_def _ _ _ _).mp hM'₀.1 (denseVertMk (.orig v))).1
    have hlo1 : origLower G (2 * p - 2) v = 1 := by
      rw [origLower_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    rw [denseLower_orig, hlo1, edgeIncCard_denseAuxGraph_orig_decomp] at hlow
    have hO_U := hOrig_deg_part v
    have hOrig_eq' : origEdgesOf M'₀ = (origEdgesOf M'₀ \ U) ∪
        (probKptFinset G p w).biUnion (fun H ↦ origEdgesOf M'₀ ∩ inducedEdges G H.verts) ∪
        (activeDenseSets G p w).biUnion (fun A ↦ origEdgesOf M'₀ ∩ inducedEdges G A) := hOrig_eq
    rw [← hOrig_eq'] at hO_U
    rw [hMbar₀_deg v]
    by_cases hrem : 1 ≤ SimpleGraph.edgeDegree (origEdgesOf M'₀ \ U) v
    · dsimp only [U] at hrem; omega
    · by_cases hprob : ∃ H ∈ probKptFinset G p w,
          1 ≤ SimpleGraph.edgeDegree (origEdgesOf M'₀ ∩ inducedEdges G H.verts) v +
            (denseAuxGraph G p w).edgeIncCard (M'₀ ∩ probGadgetAll H) (denseVertMk (.orig v))
      · obtain ⟨H, hH, hpos⟩ := hprob
        have hEp_pos := ((hprob_loc ⟨H, hH⟩).choose_spec.2.2.2 v).1 hpos
        have hle : SimpleGraph.edgeDegree (Ep H) v ≤
            ∑ H' ∈ probKptFinset G p w, SimpleGraph.edgeDegree (Ep H') v :=
          Finset.single_le_sum (f := fun H' ↦ SimpleGraph.edgeDegree (Ep H') v)
            (fun _ _ ↦ Nat.zero_le _) hH
        have hEpH : Ep H = (hprob_loc ⟨H, hH⟩).choose := by simp only [Ep, hH, ↓reduceDIte]
        rw [hEpH] at hle; omega
      · push Not at hrem hprob
        have hprob0 : ∀ H ∈ probKptFinset G p w,
            SimpleGraph.edgeDegree (origEdgesOf M'₀ ∩ inducedEdges G H.verts) v +
              (denseAuxGraph G p w).edgeIncCard (M'₀ ∩ probGadgetAll H)
                (denseVertMk (.orig v)) = 0 := fun H hH ↦ by have := hprob H hH; omega
        have hs1 : ∑ H ∈ probKptFinset G p w,
            SimpleGraph.edgeDegree (origEdgesOf M'₀ ∩ inducedEdges G H.verts) v = 0 :=
          Finset.sum_eq_zero fun H hH ↦ by have := hprob0 H hH; omega
        have hs2 : ∑ H ∈ probKptFinset G p w,
            (denseAuxGraph G p w).edgeIncCard (M'₀ ∩ probGadgetAll H)
              (denseVertMk (.orig v)) = 0 :=
          Finset.sum_eq_zero fun H hH ↦ by have := hprob0 H hH; omega
        dsimp only [U] at hrem
        have hsum_d_pos : 1 ≤ ∑ A ∈ activeDenseSets G p w,
            (SimpleGraph.edgeDegree (origEdgesOf M'₀ ∩ inducedEdges G A) v +
              (denseAuxGraph G p w).edgeIncCard (M'₀ ∩ denseGadgetAll A)
                (denseVertMk (.orig v))) := by
          rw [Finset.sum_add_distrib]; omega
        obtain ⟨A, hA, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
          ∑ A ∈ activeDenseSets G p w,
            (SimpleGraph.edgeDegree (origEdgesOf M'₀ ∩ inducedEdges G A) v +
              (denseAuxGraph G p w).edgeIncCard (M'₀ ∩ denseGadgetAll A)
                (denseVertMk (.orig v))) ≠ 0)
        have hEd_pos := ((hdense_loc ⟨A, hA⟩).choose_spec.2.2.1 v).1 (Nat.pos_of_ne_zero hpos)
        have hle : SimpleGraph.edgeDegree (Ed A) v ≤
            ∑ A' ∈ activeDenseSets G p w, SimpleGraph.edgeDegree (Ed A') v :=
          Finset.single_le_sum (f := fun A' ↦ SimpleGraph.edgeDegree (Ed A') v)
            (fun _ _ ↦ Nat.zero_le _) hA
        have hEdA : Ed A = (hdense_loc ⟨A, hA⟩).choose := by simp only [Ed, hA, ↓reduceDIte]
        rw [hEdA] at hle; omega
  have hcov₀ : ∀ H : G.EquipartiteSubgraph p 2,
      IsProblematicPartite G w H ∨ IsDenseSet G p H.verts → (H.edges ∩ Mbar₀).Nonempty := by
    intro H hpd; rcases hpd with hprob | hdense
    · have hH := mem_probKptFinset_iff.mpr hprob
      obtain ⟨e, he⟩ := (hprob_loc ⟨H, hH⟩).choose_spec.2.2.1
      obtain ⟨heH, heEp⟩ := Finset.mem_inter.mp he
      refine ⟨e, Finset.mem_inter.mpr ⟨heH, Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨H, hH, ?_⟩))⟩⟩
      simpa only [Ep, hH, ↓reduceDIte] using heEp
    · by_cases hAct : H.verts ∈ activeDenseSets G p w
      · obtain ⟨e, he⟩ := (hdense_loc ⟨H.verts, hAct⟩).choose_spec.2.2.2.2 H rfl
        obtain ⟨heH, heEd⟩ := Finset.mem_inter.mp he
        refine ⟨e, Finset.mem_inter.mpr ⟨heH, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨H.verts, hAct, ?_⟩)⟩⟩
        simpa only [Ed, hAct, ↓reduceDIte] using heEd
      · obtain ⟨e, he⟩ := dense_neg_center_cov hp hb hw_ind hM'₀ hdense hAct H rfl
        obtain ⟨heH, heOrig⟩ := Finset.mem_inter.mp he
        have heU : e ∉ U := fun hmem ↦ by
          simp only [U, Finset.mem_union, Finset.mem_biUnion] at hmem
          have heA : e ∈ inducedEdges G H.verts := edges_subset_inducedEdges H heH
          rcases hmem with ⟨H', hH', heH'⟩ | ⟨A', hA', heA'⟩
          · exact Finset.disjoint_left.mp (disjoint_inducedEdges (dense_disjoint_problematic hp hb
              hdense hw_ind (mem_probKptFinset_iff.mp hH')).symm) heA heH'
          · exact Finset.disjoint_left.mp (disjoint_inducedEdges (dense_disjoint_of_ne hp hb
              hdense (mem_activeDenseSets_iff.mp hA').1 fun h ↦ hAct (h ▸ hA'))) heA heA'
        exact ⟨e, Finset.mem_inter.mpr ⟨heH, Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heOrig, heU⟩))⟩⟩
  obtain ⟨Mbar, hMbar_cov, hMbar_wt⟩ := partite_two_extend_to_covering hp hb w hco₀ hcov₀
  have hMbar₀_le : SimpleGraph.edgeSetWeight w Mbar₀ ≤
      (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M'₀ := by
    have hMeq := denseMatching_partition_eq M'₀
    have hM'₀_wt : (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M'₀ =
        SimpleGraph.edgeSetWeight w (origEdgesOf M'₀) +
        (∑ H ∈ probKptFinset G p w,
          (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (M'₀ ∩ probGadgetAll H)) +
        (∑ A ∈ activeDenseSets G p w,
          (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (M'₀ ∩ denseGadgetAll A)) := by
      conv_lhs => rw [hMeq]
      exact combDenseEdges_weight (origEdgesOf_subset M'₀)
        (fun _ _ ↦ Finset.inter_subset_right) (fun _ _ ↦ Finset.inter_subset_right)
    have hO_wt := hOrig_wt_part
    have hOrig_eq' : origEdgesOf M'₀ = (origEdgesOf M'₀ \ U) ∪
        (probKptFinset G p w).biUnion (fun H ↦ origEdgesOf M'₀ ∩ inducedEdges G H.verts) ∪
        (activeDenseSets G p w).biUnion (fun A ↦ origEdgesOf M'₀ ∩ inducedEdges G A) := hOrig_eq
    rw [← hOrig_eq'] at hO_wt
    have hp_le : ∑ H ∈ probKptFinset G p w, SimpleGraph.edgeSetWeight w (Ep H) ≤
        (∑ H ∈ probKptFinset G p w,
          SimpleGraph.edgeSetWeight w (origEdgesOf M'₀ ∩ inducedEdges G H.verts)) +
        (∑ H ∈ probKptFinset G p w,
          (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (M'₀ ∩ probGadgetAll H)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun H hH ↦ ?_
      simp only [Ep, hH, ↓reduceDIte]; exact (hprob_loc ⟨H, hH⟩).choose_spec.2.1
    have hd_le : ∑ A ∈ activeDenseSets G p w, SimpleGraph.edgeSetWeight w (Ed A) ≤
        (∑ A ∈ activeDenseSets G p w,
          SimpleGraph.edgeSetWeight w (origEdgesOf M'₀ ∩ inducedEdges G A)) +
        (∑ A ∈ activeDenseSets G p w,
          (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) (M'₀ ∩ denseGadgetAll A)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun A hA ↦ ?_
      simp only [Ed, hA, ↓reduceDIte]; exact (hdense_loc ⟨A, hA⟩).choose_spec.2.1
    linarith
  exact ⟨Mbar, hMbar_cov, hMbar_wt.trans (hMbar₀_le.trans hwt_eq.le)⟩

/-- Forward optimality correspondence for `q = 2` (`3 ≤ p`): any minimum-weight `K^p_2`-covering
co-`(2 * p - 2)`-matching `Mbar` yields an `(l, b)`-matching `M'` of `denseAuxGraph G p w` of
equal weight. -/
theorem thm_partite_2_opt_to_matching {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    {w : Sym2 V → ℝ} (hw : IsNonnegWeight G w) (hw_ind : IsPartiteVertexInduced G p 2 w)
    {Mbar : Finset (Sym2 V)}
    (hMbar : IsMinWeightPartiteCoveringCoTMatching G p 2 (2 * p - 2) w Mbar) :
    ∃ M' : Finset E(denseAuxGraph G p w),
      (denseAuxGraph G p w).IsIntervalMatching (denseLower G p w) (denseUpper G p w) M' ∧
      (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' =
        SimpleGraph.edgeSetWeight w Mbar := by
  obtain ⟨M', hM', hM'_le⟩ := dense_covering_to_matching_le hp hb hw_ind hMbar.1
  obtain ⟨M₀', hM₀'_1, hM₀'_2⟩ := Graph.exists_minWeight_isIntervalMatching
    (denseLower G p w) (denseUpper G p w) (denseWeight G p w)
    (denseAuxGraph_admits_intervalMatching hp hb w)
  obtain ⟨Nbar, hNbar_cov, hNbar_le⟩ :=
    thm_partite_2_matching_to_opt hp hb hw hw_ind ⟨hM₀'_1, hM₀'_2⟩
  have h1 : SimpleGraph.edgeSetWeight w Mbar ≤
      (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' :=
    (hMbar.2 Nbar hNbar_cov).trans (hNbar_le.trans (hM₀'_2 M' hM'))
  exact ⟨M', hM', le_antisymm hM'_le h1⟩

/-- Any minimum-weight `(l, b)`-matching `M'` of `denseAuxGraph G p w` (`3 ≤ p`) induces a
minimum-weight `K^p_2`-covering co-`(2 * p - 2)`-matching `Mbar` of equal weight and a
maximum-weight `K^p_2`-free `(2 * p - 2)`-matching `G.edgeFinset \ Mbar` of complementary weight.
-/
theorem dense_minWeight_matching_to_maxWeight_partiteFree {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p)
    (hb : IsBoundedGraph G (2 * p - 2)) {w : Sym2 V → ℝ} (hw : IsNonnegWeight G w)
    (hw_ind : IsPartiteVertexInduced G p 2 w) {M' : Finset E(denseAuxGraph G p w)}
    (hM' : IsMinWeightIntervalMatching (denseAuxGraph G p w)
      (denseLower G p w) (denseUpper G p w) (denseWeight G p w) M') :
    ∃ Mbar : Finset (Sym2 V),
      IsMinWeightPartiteCoveringCoTMatching G p 2 (2 * p - 2) w Mbar ∧
      SimpleGraph.edgeSetWeight w Mbar =
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' ∧
      IsMaxWeightPartiteFreeTMatching G p 2 (2 * p - 2) w (G.edgeFinset \ Mbar) ∧
      SimpleGraph.edgeSetWeight w (G.edgeFinset \ Mbar) =
        SimpleGraph.edgeSetWeight w G.edgeFinset -
          (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' := by
  obtain ⟨Mbar, hMcov, hwt_le⟩ := thm_partite_2_matching_to_opt hp hb hw hw_ind hM'
  have hlb : ∀ N : Finset (Sym2 V), G.IsPartiteCoveringCoTMatching p 2 (2 * p - 2) N →
      (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' ≤
        SimpleGraph.edgeSetWeight w N := fun N hN ↦ by
    obtain ⟨N', hN', hN'wt⟩ := dense_covering_to_matching_le hp hb hw_ind hN
    exact (hM'.2 N' hN').trans hN'wt
  have hwt_eq := le_antisymm hwt_le (hlb Mbar hMcov)
  have hmin : IsMinWeightPartiteCoveringCoTMatching G p 2 (2 * p - 2) w Mbar :=
    ⟨hMcov, fun N hN ↦ hwt_le.trans (hlb N hN)⟩
  have hMsub : Mbar ⊆ G.edgeFinset :=
    ((SimpleGraph.isCoTMatching_iff _ _ _).mp
      ((SimpleGraph.isPartiteCoveringCoTMatching_iff _ _ _ _ _).mp hMcov).1).1
  have hmax : IsMaxWeightPartiteFreeTMatching G p 2 (2 * p - 2) w (G.edgeFinset \ Mbar) := by
    rw [isMaxWeightPartiteFreeTMatching_iff_compl p 2 (2 * p - 2) w Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self hMsub]
    exact hmin
  exact ⟨Mbar, hmin, hwt_eq, hmax, by rw [SimpleGraph.edgeSetWeight_sdiff G w hMsub, hwt_eq]⟩

/-- End-to-end existence and exact-duality theorem for the dense-gadget reduction (`3 ≤ p`,
`q = 2`): `denseAuxGraph G p w` admits a minimum-weight `(l, b)`-matching `M'` whose weight equals
the minimum weight of a `K^p_2`-covering co-`(2 * p - 2)`-matching `Mbar` of `G`, and
`G.edgeFinset \ Mbar` is a maximum-weight `K^p_2`-free `(2 * p - 2)`-matching of `G`. -/
theorem exists_maxWeight_partiteTwoFreeTMatching {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {p : ℕ} (hp : 3 ≤ p) (hb : IsBoundedGraph G (2 * p - 2))
    {w : Sym2 V → ℝ} (hw : IsNonnegWeight G w) (hw_ind : IsPartiteVertexInduced G p 2 w) :
    ∃ (M' : Finset E(denseAuxGraph G p w)) (Mbar : Finset (Sym2 V)),
      IsMinWeightIntervalMatching (denseAuxGraph G p w)
        (denseLower G p w) (denseUpper G p w) (denseWeight G p w) M' ∧
      IsMinWeightPartiteCoveringCoTMatching G p 2 (2 * p - 2) w Mbar ∧
      SimpleGraph.edgeSetWeight w Mbar =
        (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' ∧
      IsMaxWeightPartiteFreeTMatching G p 2 (2 * p - 2) w (G.edgeFinset \ Mbar) ∧
      SimpleGraph.edgeSetWeight w (G.edgeFinset \ Mbar) =
        SimpleGraph.edgeSetWeight w G.edgeFinset -
          (denseAuxGraph G p w).edgeWeightSum (denseWeight G p w) M' := by
  obtain ⟨M', hM'1, hM'2⟩ := Graph.exists_minWeight_isIntervalMatching
    (denseLower G p w) (denseUpper G p w) (denseWeight G p w)
    (denseAuxGraph_admits_intervalMatching hp hb w)
  obtain ⟨Mbar, hmin, heq, hmax, hcompl⟩ :=
    dense_minWeight_matching_to_maxWeight_partiteFree hp hb hw hw_ind ⟨hM'1, hM'2⟩
  exact ⟨M', Mbar, ⟨hM'1, hM'2⟩, hmin, heq, hmax, hcompl⟩

end OptimalityTheorems

end Papers.arxiv_2405_00429
