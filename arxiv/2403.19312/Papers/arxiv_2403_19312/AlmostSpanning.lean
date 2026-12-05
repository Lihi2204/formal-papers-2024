module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Stefanie Gerke, Gregory Gutin,
   Hui Lei, Heis Parker-Cox, Yacong Zhou, "On the $k$-anti-traceability Conjecture",
   arXiv:2403.19312, https://arxiv.org/abs/2403.19312v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19312.Defs
public import Papers.arxiv_2403_19312.RegularPairs
public import PaperLib.Combinatorics.Digraph.AntiTraceable

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-Spanning Anti-Directed Paths in Dense Oriented Graphs

Formalizes the almost-spanning anti-directed path theorem and asymptotic $k$-anti-traceability
corollaries from Section 3 of Bin Chen, Stefanie Gerke, Gregory Gutin, Hui Lei,
Heis Parker-Cox, and Yacong Zhou, *On the $k$-anti-traceability Conjecture* (`arXiv:2403.19312v1`).

All proofs rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_19312.almost_spanning_antiDirectedPath_of_minTotalDegree_le`
- `Papers.arxiv_2403_19312.almost_spanning_antiDirectedPath_of_isLittleO`
- `Papers.arxiv_2403_19312.almost_spanning_antiDirectedPath_order_of_isLittleO`
- `Papers.arxiv_2403_19312.almost_spanning_antiDirectedPath_of_isKAntiTraceable_fixed`
- `Papers.arxiv_2403_19312.almost_spanning_antiDirectedPath_order_of_isKAntiTraceable_fixed`
- `Papers.arxiv_2403_19312.almost_spanning_antiDirectedPath_of_isKAntiTraceable_isLittleO`
- `almost_spanning_antiDirectedPath_order_of_isKAntiTraceable_isLittleO`

## Source correspondence

- `main.tex:350–364`: `almost_spanning_antiDirectedPath_of_minTotalDegree_le`,
  `almost_spanning_antiDirectedPath_of_isLittleO`,
  `almost_spanning_antiDirectedPath_order_of_isLittleO`, and the $k$-AT corollaries
  `almost_spanning_antiDirectedPath_{of,order}_of_isKAntiTraceable_{fixed,isLittleO}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_19312

open Finset Digraph

/-! ### Section 1: Non-Neighbor Counting and Inter-Cluster Density -/

section DensityAndAdjacency

private lemma card_nonNbrs_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (hO : D.IsOriented) {k : ℕ}
    (hdeg : Fintype.card V - k ≤ D.minTotalDegree) (u : V) :
    #{w ∈ univ.erase u | ¬ D.Adj u w ∧ ¬ D.Adj w u} ≤ k - 1 := by
  let outF : Finset V := univ.filter fun w ↦ D.Adj u w
  let inF : Finset V := univ.filter fun w ↦ D.Adj w u
  let nbrs : Finset V := outF ∪ inF
  let nonNbrs : Finset V := (univ.erase u).filter fun w ↦ ¬ D.Adj u w ∧ ¬ D.Adj w u
  have hdisj : Disjoint outF inF :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hO.not_adj_symm h1 h2
  have hdeg_u : D.totalDegree u = #nbrs := by
    rw [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter,
      card_union_of_disjoint hdisj]
  have hpart : nonNbrs ∪ nbrs = univ.erase u := by
    ext w
    simp only [nonNbrs, nbrs, outF, inF, mem_union, mem_filter, mem_erase, mem_univ, true_and]
    by_cases hwu : w = u
    · subst hwu
      have hl : ¬ D.Adj w w := hO.isLoopless.not_adj_self w
      tauto
    · tauto
  have hdisj_part : Disjoint nonNbrs nbrs := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
    simp only [nonNbrs, mem_filter] at hw1
    simp only [nbrs, outF, inF, mem_union, mem_filter, mem_univ, true_and] at hw2
    rcases hw2 with h1 | h2
    · exact hw1.2.1 h1
    · exact hw1.2.2 h2
  have hsum : #nonNbrs + D.totalDegree u = Fintype.card V - 1 := by
    rw [hdeg_u, ← card_union_of_disjoint hdisj_part, hpart,
      card_erase_of_mem (mem_univ u), card_univ]
  have hmin : Fintype.card V - k ≤ D.totalDegree u := hdeg.trans (D.minTotalDegree_le u)
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  change #nonNbrs ≤ k - 1
  omega

private lemma card_nonNbrs_subset_le {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] (hO : D.IsOriented) {k : ℕ}
    (hdeg : Fintype.card V - k ≤ D.minTotalDegree) (u : V) (S : Finset V) (hu : u ∉ S) :
    #{w ∈ S | ¬ D.Adj u w ∧ ¬ D.Adj w u} ≤ k := by
  classical
  have hsub : S.filter (fun w ↦ ¬ D.Adj u w ∧ ¬ D.Adj w u) ⊆
      (univ.erase u).filter fun w ↦ ¬ D.Adj u w ∧ ¬ D.Adj w u := by
    intro w hw
    rcases mem_filter.mp hw with ⟨hwS, hnon⟩
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun heq ↦ hu (heq ▸ hwS), mem_univ w⟩, hnon⟩
  exact (card_le_card hsub).trans ((card_nonNbrs_le D hO hdeg u).trans (Nat.sub_le k 1))

private lemma exists_adj_in_finset {V : Type*} [Fintype V]
    (D : Digraph V) (hO : D.IsOriented) {k : ℕ}
    (hdeg : Fintype.card V - k ≤ D.minTotalDegree) {S : Finset V} (hS : k + 1 ≤ #S) :
    ∃ u ∈ S, ∃ v ∈ S, D.Adj u v := by
  classical
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < #S)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
    have hmin : Fintype.card V ≤ D.totalDegree w := by
      simpa [hk_eq] using hdeg.trans (D.minTotalDegree_le w)
    have htot_lt : D.totalDegree w ≤ Fintype.card V - 1 := by
      have outF_sub : univ.filter (fun z ↦ D.Adj w z) ⊆ univ.erase w := by
        intro z hz; exact mem_erase.mpr ⟨fun heq ↦ hO.isLoopless.not_adj_self w
          (heq ▸ (mem_filter.mp hz).2), mem_univ z⟩
      have inF_sub : univ.filter (fun z ↦ D.Adj z w) ⊆ univ.erase w := by
        intro z hz; exact mem_erase.mpr ⟨fun heq ↦ hO.isLoopless.not_adj_self w
          (heq ▸ (mem_filter.mp hz).2), mem_univ z⟩
      have hdisj : Disjoint (univ.filter fun z ↦ D.Adj w z)
          (univ.filter fun z ↦ D.Adj z w) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hO.not_adj_symm h1 h2
      rw [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter,
        ← card_union_of_disjoint hdisj]
      exact (card_le_card (union_subset outF_sub inF_sub)).trans
        (by rw [card_erase_of_mem (mem_univ w), card_univ])
    omega
  let nonNbrs := (univ.erase w).filter fun z ↦ ¬ D.Adj w z ∧ ¬ D.Adj z w
  have hnon_le : #nonNbrs ≤ k - 1 := card_nonNbrs_le D hO hdeg w
  have hlt : #nonNbrs < #(S.erase w) := by
    rw [card_erase_of_mem hw]
    omega
  by_contra hnone
  have hsub : S.erase w ⊆ nonNbrs := by
    intro z hz
    rcases mem_erase.mp hz with ⟨hzw, hzS⟩
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hzw, mem_univ z⟩, ?_, ?_⟩
    · intro h1; exact hnone ⟨w, hw, z, hzS, h1⟩
    · intro h2; exact hnone ⟨z, hzS, w, hw, h2⟩
  exact (not_le.mpr hlt) (card_le_card hsub)

private lemma arcCountBetween_add_symm_ge {V : Type*} [Fintype V]
    (D : Digraph V) (hO : D.IsOriented) {k : ℕ}
    (hdeg : Fintype.card V - k ≤ D.minTotalDegree) {U W : Finset V} (hdisj : Disjoint U W) :
    (#U : ℝ) * ((#W : ℝ) - (k : ℝ)) ≤
      (D.arcCountBetween U W : ℝ) + (D.arcCountBetween W U : ℝ) := by
  classical
  have hrow : ∀ u ∈ U, (#W : ℝ) - (k : ℝ) ≤
      (#(W.filter fun w ↦ D.Adj u w) : ℝ) + (#(W.filter fun w ↦ D.Adj w u) : ℝ) := by
    intro u hu
    let W_out := W.filter fun w ↦ D.Adj u w
    let W_in := W.filter fun w ↦ D.Adj w u
    let W_adj := W_out ∪ W_in
    let W_non := W.filter fun w ↦ ¬ D.Adj u w ∧ ¬ D.Adj w u
    have hdisj_oi : Disjoint W_out W_in :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hO.not_adj_symm h1 h2
    have hpart : W_adj ∪ W_non = W := by
      ext w
      simp only [W_adj, W_out, W_in, W_non, mem_union, mem_filter]
      tauto
    have hdisj_an : Disjoint W_adj W_non := by
      refine Finset.disjoint_left.mpr fun w hw1 hw2 ↦ ?_
      simp only [W_adj, W_out, W_in, mem_union, mem_filter] at hw1
      simp only [W_non, mem_filter] at hw2
      rcases hw1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact hw2.2.1 h
      · exact hw2.2.2 h
    have hsum : #W_out + #W_in + #W_non = #W := by
      rw [← card_union_of_disjoint hdisj_oi, ← card_union_of_disjoint hdisj_an, hpart]
    have hnon_le : #W_non ≤ k := by
      simpa [W_non] using card_nonNbrs_subset_le D hO hdeg u W (disjoint_left.mp hdisj hu)
    have hnat : #W ≤ #W_out + #W_in + k := by omega
    have hreal : (#W : ℝ) ≤ (#W_out : ℝ) + (#W_in : ℝ) + (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hout_sum : (D.arcCountBetween U W : ℝ) =
      ∑ u ∈ U, (#(W.filter fun w ↦ D.Adj u w) : ℝ) := by
    rw [D.arcCountBetween_eq_sum_outNeighbor]
    have hnc : ∀ u : V, (D.outNeighborSet u ∩ (W : Set V)).ncard = #{w ∈ W | D.Adj u w} := by
      intro u; rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [and_comm]
    simp_rw [hnc, Nat.cast_sum]
  have hin_sum : (D.arcCountBetween W U : ℝ) =
      ∑ u ∈ U, (#(W.filter fun w ↦ D.Adj w u) : ℝ) := by
    rw [D.arcCountBetween_eq_sum_inNeighbor]
    have hnc : ∀ u : V, (D.inNeighborSet u ∩ (W : Set V)).ncard = #{w ∈ W | D.Adj w u} := by
      intro u; rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [and_comm]
    simp_rw [hnc, Nat.cast_sum]
  calc (#U : ℝ) * ((#W : ℝ) - (k : ℝ))
      = ∑ _u ∈ U, ((#W : ℝ) - (k : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ U, ((#(W.filter fun w ↦ D.Adj u w) : ℝ) +
          (#(W.filter fun w ↦ D.Adj w u) : ℝ)) := sum_le_sum hrow
    _ = (D.arcCountBetween U W : ℝ) + (D.arcCountBetween W U : ℝ) := by
          rw [sum_add_distrib, hout_sum, hin_sum]

private lemma dirPairDensity_ge_or_reverse_ge {V : Type*} [Fintype V]
    (D : Digraph V) (hO : D.IsOriented) {k s : ℕ} {ε' d : ℝ}
    (hdeg : Fintype.card V - k ≤ D.minTotalDegree)
    (hs_pos : 0 < s) (hk_le : (k : ℝ) ≤ ε' * (s : ℝ)) (hd_le : 2 * d ≤ 1 - ε')
    {U W : Finset V} (hdisj : Disjoint U W) (hU : #U = s) (hW : #W = s) :
    d ≤ D.dirPairDensity U W ∨ d ≤ D.dirPairDensity W U := by
  have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have harc := arcCountBetween_add_symm_ge D hO hdeg hdisj
  rw [hU, hW] at harc
  have hnum : (1 - ε') * ((s : ℝ) * (s : ℝ)) ≤
      (D.arcCountBetween U W : ℝ) + (D.arcCountBetween W U : ℝ) := by
    have hsk : (1 - ε') * (s : ℝ) ≤ (s : ℝ) - (k : ℝ) := by linarith
    have hmul : (s : ℝ) * ((1 - ε') * (s : ℝ)) ≤ (s : ℝ) * ((s : ℝ) - (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hsk hs_real.le
    linarith
  have hsum_dens : 1 - ε' ≤ D.dirPairDensity U W + D.dirPairDensity W U := by
    rw [dirPairDensity_def, dirPairDensity_def, hU, hW, ← add_div,
      le_div_iff₀ (mul_pos hs_real hs_real)]
    exact hnum
  by_contra hnot
  push Not at hnot
  linarith

end DensityAndAdjacency

/-! ### Section 2: Reduced Graph and Matching Extraction -/

section ReducedMatching

private lemma sym2_map_subtype_injective {α : Type*} (p : α → Prop) :
    Function.Injective (Sym2.map (Subtype.val : Subtype p → α)) := by
  intro x y h
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.eq_iff, Subtype.ext_iff] at h ⊢
      exact h

private lemma exists_regular_dense_matching {V : Type*} [DecidableEq V]
    (D : Digraph V) {ε' d : ℝ} {parts : Finset (Finset V)}
    (hε'_le : ε' ≤ 1 / 15) (hm : 1 ≤ ε' * (#parts : ℝ))
    (hdisj : (parts : Set (Finset V)).PairwiseDisjoint id)
    (hbad : ({p : Finset V × Finset V |
      p ∈ parts.offDiag ∧ ¬ IsPaperDirRegular D ε' p.1 p.2}.ncard : ℝ) ≤
        ε' * (#parts : ℝ) ^ 2)
    (hpairs : ∀ U ∈ parts, ∀ W ∈ parts, U ≠ W →
      d ≤ D.dirPairDensity U W ∨ d ≤ D.dirPairDensity W U) :
    ∃ (t : ℕ) (A B : Fin t → Finset V),
      (1 - 3 * ε') * (#parts : ℝ) ≤ 2 * (t : ℝ) ∧ 1 ≤ t ∧
      (∀ i : Fin t, A i ∈ parts ∧ B i ∈ parts ∧
        IsPaperDirRegular D ε' (A i) (B i) ∧ d ≤ D.dirPairDensity (A i) (B i)) ∧
      (∀ i : Fin t, Disjoint (A i) (B i)) ∧
      (∀ i j : Fin t, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)) := by
  classical
  let V_R := ↥(parts : Set (Finset V))
  let R : SimpleGraph V_R :=
    { Adj := fun U W ↦ U ≠ W ∧
        ((IsPaperDirRegular D ε' U.1 W.1 ∧ d ≤ D.dirPairDensity U.1 W.1) ∨
         (IsPaperDirRegular D ε' W.1 U.1 ∧ d ≤ D.dirPairDensity W.1 U.1))
      symm := ⟨fun _ _ ⟨hne, hor⟩ ↦ ⟨hne.symm, hor.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hcard_VR : Fintype.card V_R = #parts := Fintype.card_coe parts
  have hparts_pos : 1 ≤ #parts := by
    by_contra h0
    have heq : #parts = 0 := by omega
    rw [heq, Nat.cast_zero, mul_zero] at hm
    linarith
  let bad : Finset (Finset V × Finset V) :=
    parts.offDiag.filter fun p ↦ ¬ IsPaperDirRegular D ε' p.1 p.2
  have hbad_card : (#bad : ℝ) ≤ ε' * (#parts : ℝ) ^ 2 := by
    have hset : (bad : Set (Finset V × Finset V)) =
        {p | p ∈ parts.offDiag ∧ ¬ IsPaperDirRegular D ε' p.1 p.2} := by
      ext p; simp [bad]
    rwa [← Set.ncard_coe_finset, hset]
  have hmiss_sub : ((⊤ : SimpleGraph V_R).edgeFinset \ R.edgeFinset).image
      (Sym2.map Subtype.val) ⊆ bad.image fun p ↦ s(p.1, p.2) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    rcases mem_sdiff.mp he with ⟨he_top, he_nR⟩
    induction e using Sym2.ind with
    | _ U W =>
      have hne : U ≠ W :=
        ((SimpleGraph.mem_edgeSet (⊤ : SimpleGraph V_R)).mp
          (SimpleGraph.mem_edgeFinset.mp he_top)).ne
      have hnR : ¬ R.Adj U W := fun hadj ↦ he_nR (SimpleGraph.mem_edgeFinset.mpr hadj)
      have hne_val : U.1 ≠ W.1 := fun heq ↦ hne (Subtype.ext heq)
      rcases hpairs U.1 U.2 W.1 W.2 hne_val with hUW | hWU
      · have hnotreg : ¬ IsPaperDirRegular D ε' U.1 W.1 := fun hreg ↦
          hnR ⟨hne, .inl ⟨hreg, hUW⟩⟩
        exact mem_image.mpr ⟨(U.1, W.1),
          mem_filter.mpr ⟨mem_offDiag.mpr ⟨U.2, W.2, hne_val⟩, hnotreg⟩, rfl⟩
      · have hnotreg : ¬ IsPaperDirRegular D ε' W.1 U.1 := fun hreg ↦
          hnR ⟨hne, .inr ⟨hreg, hWU⟩⟩
        refine mem_image.mpr ⟨(W.1, U.1),
          mem_filter.mpr ⟨mem_offDiag.mpr ⟨W.2, U.2, hne_val.symm⟩, hnotreg⟩, ?_⟩
        simp only [Sym2.map_mk]
        exact Sym2.eq_swap
  have hmiss_le : #((⊤ : SimpleGraph V_R).edgeFinset \ R.edgeFinset) ≤ #bad := by
    rw [← card_image_of_injective _ (sym2_map_subtype_injective _)]
    exact (card_le_card hmiss_sub).trans card_image_le
  have hR_sub_top : R.edgeFinset ⊆ (⊤ : SimpleGraph V_R).edgeFinset :=
    SimpleGraph.edgeFinset_mono le_top
  have htop_card_nat : #(⊤ : SimpleGraph V_R).edgeFinset ≤ #R.edgeFinset + #bad := by
    have hs := card_sdiff_add_card_eq_card hR_sub_top
    omega
  have hchoose_real : ((#(⊤ : SimpleGraph V_R).edgeFinset : ℕ) : ℝ) =
      (#parts : ℝ) * ((#parts : ℝ) - 1) / 2 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcard_VR, Nat.choose_two_right]
    have heven : 2 ∣ #parts * (#parts - 1) :=
      even_iff_two_dvd.mp (Nat.even_mul_pred_self #parts)
    have hmul : (2 * ((#parts * (#parts - 1)) / 2) : ℕ) = #parts * (#parts - 1) :=
      Nat.mul_div_cancel' heven
    have h1 : (2 : ℝ) * ((#parts * (#parts - 1) / 2 : ℕ) : ℝ) =
        (#parts : ℝ) * ((#parts - 1 : ℕ) : ℝ) := by exact_mod_cast hmul
    rw [Nat.cast_sub hparts_pos, Nat.cast_one] at h1
    linarith
  have hR_edge_lb : (#parts : ℝ) * ((#parts : ℝ) - 1) / 2 - ε' * (#parts : ℝ) ^ 2 ≤
      (#R.edgeFinset : ℝ) := by
    have hnatR : ((#(⊤ : SimpleGraph V_R).edgeFinset : ℕ) : ℝ) ≤
        (#R.edgeFinset : ℝ) + (#bad : ℝ) := by exact_mod_cast htop_card_nat
    linarith [hbad_card, hchoose_real]
  obtain ⟨M_fam, hM_match, hM_disj, hM_sup⟩ :=
    SimpleGraph.exists_top_matching_decomposition_card_le V_R
  let R_r : Fin (Fintype.card V_R) → SimpleGraph V_R := fun r ↦ M_fam r ⊓ R
  have hbi : R.edgeFinset = univ.biUnion fun r ↦ (R_r r).edgeFinset := by
    ext e
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · intro he
      induction e using Sym2.ind with
      | _ U W =>
        have hR_adj : R.Adj U W := SimpleGraph.mem_edgeFinset.mp he
        have htop_adj : (⨆ r, M_fam r).Adj U W := by rw [hM_sup]; exact hR_adj.ne
        obtain ⟨r, hr⟩ := SimpleGraph.iSup_adj.mp htop_adj
        exact ⟨r, SimpleGraph.mem_edgeFinset.mpr ⟨hr, hR_adj⟩⟩
    · rintro ⟨r, hr⟩
      exact SimpleGraph.edgeFinset_mono inf_le_right hr
  have hdisj_bi : ((univ : Finset (Fin (Fintype.card V_R))) : Set _).PairwiseDisjoint
      fun r ↦ (R_r r).edgeFinset := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ U W =>
      have h1 : (M_fam r₁).Adj U W := (SimpleGraph.mem_edgeFinset.mp he₁).1
      have h2 : (M_fam r₂).Adj U W := (SimpleGraph.mem_edgeFinset.mp he₂).1
      exact SimpleGraph.disjoint_left.mp (hM_disj hne) U W h1 h2
  have hsum_edge : (#R.edgeFinset : ℝ) =
      ∑ r : Fin (Fintype.card V_R), (#(R_r r).edgeFinset : ℝ) := by
    rw [hbi, card_biUnion hdisj_bi, Nat.cast_sum]
  have hne_fin : Nonempty (Fin (Fintype.card V_R)) :=
    Fin.pos_iff_nonempty.mp (by rw [hcard_VR]; omega)
  have hex_r : ∃ r₀ : Fin (Fintype.card V_R),
      (#R.edgeFinset : ℝ) ≤ (#parts : ℝ) * (#(R_r r₀).edgeFinset : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hsum_lt : ∑ r : Fin (Fintype.card V_R), (#(R_r r).edgeFinset : ℝ) <
        ∑ _r : Fin (Fintype.card V_R), ((#R.edgeFinset : ℝ) / (#parts : ℝ)) := by
      refine sum_lt_sum_of_nonempty univ_nonempty fun r _ ↦ ?_
      have hpos : (0 : ℝ) < (#parts : ℝ) := by exact_mod_cast hparts_pos
      exact (lt_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hlt r)
    have hcard_cast : (Fintype.card V_R : ℝ) = (#parts : ℝ) := by exact_mod_cast hcard_VR
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcard_cast,
      mul_div_cancel₀ _ (by exact_mod_cast (by omega : #parts ≠ 0)), ← hsum_edge] at hsum_lt
    exact lt_irrefl _ hsum_lt
  obtain ⟨r₀, hr₀⟩ := hex_r
  let Mstar := R_r r₀
  let t := #Mstar.edgeFinset
  have h2t : (1 - 3 * ε') * (#parts : ℝ) ≤ 2 * (t : ℝ) := by
    have hpos : (0 : ℝ) < (#parts : ℝ) := by exact_mod_cast hparts_pos
    have hcomb : (#parts : ℝ) * ((#parts : ℝ) - 1) / 2 - ε' * (#parts : ℝ) ^ 2 ≤
        (#parts : ℝ) * (t : ℝ) := hR_edge_lb.trans hr₀
    have hmul : (#parts : ℝ) * (((#parts : ℝ) - 1) / 2 - ε' * (#parts : ℝ)) ≤
        (#parts : ℝ) * (t : ℝ) := by
      have : (#parts : ℝ) * (((#parts : ℝ) - 1) / 2 - ε' * (#parts : ℝ)) =
          (#parts : ℝ) * ((#parts : ℝ) - 1) / 2 - ε' * (#parts : ℝ) ^ 2 := by ring
      linarith
    have hdiv : ((#parts : ℝ) - 1) / 2 - ε' * (#parts : ℝ) ≤ (t : ℝ) :=
      (mul_le_mul_iff_right₀ hpos).mp hmul
    linarith
  have ht_pos : 1 ≤ t := by
    have h15 : (15 : ℝ) ≤ (#parts : ℝ) := by
      by_contra hlt
      have hle : (#parts : ℝ) < 15 := not_le.mp hlt
      have hpos : (0 : ℝ) ≤ (#parts : ℝ) := Nat.cast_nonneg _
      nlinarith
    have : (12 : ℝ) ≤ 2 * (t : ℝ) := by nlinarith
    have : (1 : ℝ) ≤ (t : ℝ) := by linarith
    exact_mod_cast this
  let equivE : Mstar.edgeFinset ≃ Fin t := Finset.equivFinOfCardEq rfl
  have hex_pair : ∀ i : Fin t, ∃ p : V_R × V_R,
      s(p.1, p.2) = (equivE.symm i).1 ∧ Mstar.Adj p.1 p.2 ∧
      IsPaperDirRegular D ε' p.1.1 p.2.1 ∧ d ≤ D.dirPairDensity p.1.1 p.2.1 := by
    intro i
    have he := (equivE.symm i).2
    generalize hval : (equivE.symm i).1 = e at he
    induction e using Sym2.ind with
    | _ U W =>
      have hadj : Mstar.Adj U W := SimpleGraph.mem_edgeFinset.mp he
      have hRadj : R.Adj U W := hadj.2
      rcases hRadj.2 with hUW | hWU
      · exact ⟨(U, W), rfl, hadj, hUW.1, hUW.2⟩
      · exact ⟨(W, U), Sym2.eq_swap, hadj.symm, hWU.1, hWU.2⟩
  let pair : Fin t → V_R × V_R := fun i ↦ (hex_pair i).choose
  have hpair_spec : ∀ i : Fin t, s((pair i).1, (pair i).2) = (equivE.symm i).1 ∧
      Mstar.Adj (pair i).1 (pair i).2 ∧
      IsPaperDirRegular D ε' (pair i).1.1 (pair i).2.1 ∧
      d ≤ D.dirPairDensity (pair i).1.1 (pair i).2.1 := fun i ↦ (hex_pair i).choose_spec
  let A : Fin t → Finset V := fun i ↦ (pair i).1.1
  let B : Fin t → Finset V := fun i ↦ (pair i).2.1
  refine ⟨t, A, B, h2t, ht_pos, fun i ↦ ⟨(pair i).1.2, (pair i).2.2,
      (hpair_spec i).2.2.1, (hpair_spec i).2.2.2⟩, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · exact (hpair_spec i).2.2.1.disjoint
  · have he_ne : s((pair i).1, (pair i).2) ≠ s((pair j).1, (pair j).2) := by
      rw [(hpair_spec i).1, (hpair_spec j).1]
      intro heq
      exact hij (equivE.symm.injective (Subtype.ext heq))
    have hi_M : (M_fam r₀).Adj (pair i).1 (pair i).2 := (hpair_spec i).2.1.1
    have hj_M : (M_fam r₀).Adj (pair j).1 (pair j).2 := (hpair_spec j).2.1.1
    have h11 : (pair i).1 ≠ (pair j).1 := fun h ↦ by
      have hw := hM_match r₀ _ _ _ hi_M (h ▸ hj_M)
      exact he_ne (by rw [h, hw])
    have h12 : (pair i).1 ≠ (pair j).2 := fun h ↦ by
      have hw := hM_match r₀ _ _ _ hi_M (h ▸ hj_M.symm)
      exact he_ne (by rw [h, hw, Sym2.eq_swap])
    have h21 : (pair i).2 ≠ (pair j).1 := fun h ↦ by
      have hw := hM_match r₀ _ _ _ hi_M.symm (h ▸ hj_M)
      exact he_ne (by rw [h, hw, Sym2.eq_swap])
    have h22 : (pair i).2 ≠ (pair j).2 := fun h ↦ by
      have hw := hM_match r₀ _ _ _ hi_M.symm (h ▸ hj_M.symm)
      exact he_ne (by rw [h, hw])
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_, ?_⟩,
        disjoint_union_right.mpr ⟨?_, ?_⟩⟩
    · exact hdisj (pair i).1.2 (pair j).1.2 (fun h ↦ h11 (Subtype.ext h))
    · exact hdisj (pair i).1.2 (pair j).2.2 (fun h ↦ h12 (Subtype.ext h))
    · exact hdisj (pair i).2.2 (pair j).1.2 (fun h ↦ h21 (Subtype.ext h))
    · exact hdisj (pair i).2.2 (pair j).2.2 (fun h ↦ h22 (Subtype.ext h))

end ReducedMatching

/-! ### Section 3: Segment Concatenation, Bridges, and Matching Assembly -/

section ConcatAndBridge

private lemma isAlternatingDirs_append_even {V : Type*} (D : Digraph V) {S₁ S₂ : List V}
    (h1 : S₁ ≠ []) (h2 : S₂ ≠ []) (hev : Even S₁.length)
    (ha1 : D.IsAlternatingDirs true S₁) (ha2 : D.IsAlternatingDirs true S₂)
    (hlink : D.Adj (S₂.head h2) (S₁.getLast h1)) :
    D.IsAlternatingDirs true (S₁ ++ S₂) := by
  obtain ⟨m, hm⟩ := hev
  have h2le : 2 ≤ S₁.length := by
    have : 0 < S₁.length := List.length_pos_iff.mpr h1
    omega
  have hxs_ne : S₁.dropLast ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_dropLast]; omega)
  have hxs_odd : S₁.dropLast.length % 2 = 1 := by
    rw [List.length_dropLast]; omega
  have hsplit : S₁.dropLast ++ [S₁.getLast h1] = S₁ := List.dropLast_append_getLast h1
  rcases S₂ with _ | ⟨y, ys⟩
  · exact (h2 rfl).elim
  · have hhead : (y :: ys).head h2 = y := rfl
    have hlink' : D.Adj y (S₁.getLast h1) := hhead ▸ hlink
    have hys : D.IsAlternatingDirs false (S₁.getLast h1 :: y :: ys) := by
      rw [isAlternatingDirs_cons_cons]
      exact ⟨hlink', ha2⟩
    have happ := (hsplit.symm ▸ ha1).append hxs_ne hys (by rw [hxs_odd]; rfl)
    rwa [← List.singleton_append, ← List.append_assoc, hsplit] at happ

private def concatSegs {V : Type*} (segs : ℕ → List V) : ℕ → List V
  | 0 => segs 0
  | n + 1 => concatSegs segs n ++ segs (n + 1)

private lemma concatSegs_spec {V : Type*} (D : Digraph V) (segs : ℕ → List V) (m : ℕ)
    (hseg : ∀ i < m, segs i ≠ [] ∧ (segs i).Nodup ∧ Even (segs i).length ∧
      D.IsAlternatingDirs true (segs i))
    (hlink : ∀ i, i + 1 < m → ∀ (h₁ : segs i ≠ []) (h₂ : segs (i + 1) ≠ []),
      D.Adj ((segs (i + 1)).head h₂) ((segs i).getLast h₁))
    (hdisj : ∀ i j, i < j → j < m → ∀ v ∈ segs i, v ∉ segs j) :
    ∀ (k : ℕ) (hk : k < m),
      ∃ hne : concatSegs segs k ≠ [], (concatSegs segs k).Nodup ∧
        Even (concatSegs segs k).length ∧
        D.IsAlternatingDirs true (concatSegs segs k) ∧
        (concatSegs segs k).getLast hne = (segs k).getLast (hseg k hk).1 ∧
        (∀ v ∈ concatSegs segs k, ∃ i ≤ k, v ∈ segs i) ∧
        (concatSegs segs k).length = ∑ i ∈ range (k + 1), (segs i).length := by
  intro k hk
  induction k with
  | zero =>
    obtain ⟨hne0, hnd0, hev0, ha0⟩ := hseg 0 hk
    refine ⟨hne0, hnd0, hev0, ha0, rfl, fun v hv ↦ ⟨0, le_rfl, hv⟩, ?_⟩
    simp [concatSegs]
  | succ k' ih =>
    obtain ⟨hne_k, hnd_k, hev_k, ha_k, hlast_k, hmem_k, hlen_k⟩ := ih (by omega)
    obtain ⟨hne_s, hnd_s, hev_s, ha_s⟩ := hseg (k' + 1) hk
    have hne' : concatSegs segs (k' + 1) ≠ [] := by simp [concatSegs, hne_k]
    have hdisj_k : ∀ v ∈ concatSegs segs k', v ∉ segs (k' + 1) := fun v hv ↦ by
      obtain ⟨i, hi, hvi⟩ := hmem_k v hv
      exact hdisj i (k' + 1) (by omega) hk v hvi
    have hnd' : (concatSegs segs (k' + 1)).Nodup :=
      List.nodup_append.mpr ⟨hnd_k, hnd_s, fun a ha b hb heq ↦ hdisj_k a ha (heq ▸ hb)⟩
    have hev' : Even (concatSegs segs (k' + 1)).length := by
      rw [concatSegs, List.length_append]
      exact hev_k.add hev_s
    have hha' : D.IsAlternatingDirs true (concatSegs segs (k' + 1)) := by
      refine isAlternatingDirs_append_even D hne_k hne_s hev_k ha_k ha_s ?_
      rw [hlast_k]
      exact hlink k' hk (hseg k' (by omega)).1 hne_s
    have hlast' : (concatSegs segs (k' + 1)).getLast hne' = (segs (k' + 1)).getLast hne_s :=
      List.getLast_append_of_ne_nil _ hne_s
    have hmem' : ∀ v ∈ concatSegs segs (k' + 1), ∃ i ≤ k' + 1, v ∈ segs i := fun v hv ↦ by
      rw [concatSegs] at hv
      rcases List.mem_append.mp hv with hv1 | hv2
      · obtain ⟨i, hi, hvi⟩ := hmem_k v hv1
        exact ⟨i, by omega, hvi⟩
      · exact ⟨k' + 1, le_rfl, hv2⟩
    have hlen' : (concatSegs segs (k' + 1)).length =
        ∑ i ∈ range (k' + 1 + 1), (segs i).length := by
      rw [concatSegs, List.length_append, hlen_k, ← sum_range_succ]
    exact ⟨hne', hnd', hev', hha', hlast', hmem', hlen'⟩

private structure BridgeStep {V : Type*} [DecidableEq V] (D : Digraph V)
    (B_cur A_next G_in_cur G_out_next : Finset V) where
  b_cur : V
  B'_cur : Finset V
  a_next : V
  A'_next : Finset V
  br : List V
  hB'_sub : B'_cur ⊆ B_cur
  hB'_card : (#B'_cur : ℝ) ≤ 1
  hb_mem : b_cur ∈ G_in_cur \ B'_cur
  hA'_sub : A'_next ⊆ A_next
  hA'_card : (#A'_next : ℝ) ≤ 1
  ha_mem : a_next ∈ G_out_next \ A'_next
  hbr_nd : br.Nodup
  hbr_mem : ∀ z ∈ br, z ∈ B'_cur ∨ z ∈ A'_next
  hbr_cases : (br = [] ∧ D.Adj a_next b_cur) ∨
    (∃ u y : V, br = [u, y] ∧ u ∈ B'_cur ∧ y ∈ A'_next ∧ u ≠ y ∧
      D.Adj u b_cur ∧ D.Adj u y ∧ D.Adj a_next y)

private lemma exists_bridge_step {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hO : D.IsOriented) {k s : ℕ} {ε' : ℝ}
    (hdeg : Fintype.card V - k ≤ D.minTotalDegree)
    (hε'_le : ε' ≤ 1 / 15) (hk_le : (k : ℝ) ≤ ε' * (s : ℝ))
    {B_cur A_next G_in_cur G_out_next : Finset V}
    (hdisj : Disjoint B_cur A_next)
    (hGin_sub : G_in_cur ⊆ B_cur) (hGout_sub : G_out_next ⊆ A_next)
    (hGin_card : (1 - ε') * (s : ℝ) < (#G_in_cur : ℝ))
    (hGout_card : (1 - ε') * (s : ℝ) < (#G_out_next : ℝ)) :
    Nonempty (BridgeStep D B_cur A_next G_in_cur G_out_next) := by
  classical
  by_cases hA : ∃ u ∈ G_in_cur, ∃ v ∈ G_out_next, D.Adj v u
  · obtain ⟨u, hu, v, hv, hvu⟩ := hA
    exact ⟨⟨u, ∅, v, ∅, [], empty_subset _, by simp, mem_sdiff.mpr ⟨hu, notMem_empty _⟩,
      empty_subset _, by simp, mem_sdiff.mpr ⟨hv, notMem_empty _⟩,
      List.nodup_nil, fun z hz ↦ by simp at hz, .inl ⟨rfl, hvu⟩⟩⟩
  · push Not at hA
    have hGin_k : k + 1 ≤ #G_in_cur := by
      have hlt : (k : ℝ) < (#G_in_cur : ℝ) := by nlinarith
      exact_mod_cast hlt
    obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_in_finset D hO hdeg hGin_k
    have huv_ne : u ≠ v := fun heq ↦ hO.isLoopless.not_adj_self u (heq ▸ huv)
    let S' := G_out_next.filter fun z ↦ D.Adj u z
    have hu_not_Gout : u ∉ G_out_next := fun hmem ↦
      disjoint_left.mp hdisj (hGin_sub hu) (hGout_sub hmem)
    have hdiff_sub : G_out_next \ S' ⊆ G_out_next.filter fun z ↦ ¬ D.Adj u z ∧ ¬ D.Adj z u := by
      intro z hz
      rcases mem_sdiff.mp hz with ⟨hzG, hzS'⟩
      have h1 : ¬ D.Adj u z := fun h ↦ hzS' (mem_filter.mpr ⟨hzG, h⟩)
      have h2 : ¬ D.Adj z u := hA u hu z hzG
      exact mem_filter.mpr ⟨hzG, h1, h2⟩
    have hdiff_le : #(G_out_next \ S') ≤ k := (card_le_card hdiff_sub).trans
      (by simpa using card_nonNbrs_subset_le D hO hdeg u G_out_next hu_not_Gout)
    have hS'_sub : S' ⊆ G_out_next := filter_subset _ _
    have hS'_card : #G_out_next - k ≤ #S' := by
      have := card_sdiff_add_card_eq_card hS'_sub
      omega
    have hS'_k : k + 1 ≤ #S' := by
      have hlt : (k : ℝ) < (#S' : ℝ) := by
        have hnat : #G_out_next ≤ #S' + k := by omega
        have hreal : (#G_out_next : ℝ) ≤ (#S' : ℝ) + (k : ℝ) := by exact_mod_cast hnat
        nlinarith
      exact_mod_cast hlt
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_in_finset D hO hdeg hS'_k
    have hxy_ne : x ≠ y := fun heq ↦ hO.isLoopless.not_adj_self x (heq ▸ hxy)
    have huy : D.Adj u y := (mem_filter.mp hy).2
    have hx_G : x ∈ G_out_next := (mem_filter.mp hx).1
    have hy_G : y ∈ G_out_next := (mem_filter.mp hy).1
    have huy_ne : u ≠ y := fun heq ↦ disjoint_left.mp hdisj (hGin_sub hu) (heq ▸ hGout_sub hy_G)
    refine ⟨⟨v, {u}, x, {y}, [u, y], singleton_subset_iff.mpr (hGin_sub hu),
      by simp, mem_sdiff.mpr ⟨hv, fun h ↦ huv_ne (mem_singleton.mp h).symm⟩,
      singleton_subset_iff.mpr (hGout_sub hy_G), by simp,
      mem_sdiff.mpr ⟨hx_G, fun h ↦ hxy_ne (mem_singleton.mp h)⟩,
      by simp [List.nodup_cons, huy_ne], fun z hz ↦ ?_,
      .inr ⟨u, y, rfl, mem_singleton_self u, mem_singleton_self y, huy_ne, huv, huy, hxy⟩⟩⟩
    rcases (by simpa using hz : z = u ∨ z = y) with rfl | rfl
    · exact .inl (mem_singleton_self z)
    · exact .inr (mem_singleton_self z)

private lemma build_almost_spanning_from_matching {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hO : D.IsOriented) {k s t : ℕ} {ε' d : ℝ}
    (hdeg : Fintype.card V - k ≤ D.minTotalDegree)
    (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 15) (hd5 : 5 * ε' ≤ d)
    (hd_ge : (1 / 3 : ℝ) ≤ d - ε')
    (hk_s : (k : ℝ) ≤ ε' * (s : ℝ)) (h2_le_s : (2 : ℝ) ≤ ε' * (s : ℝ))
    (hs_pos : 0 < s) (ht_pos : 1 ≤ t) (A B : Fin t → Finset V)
    (hA_card : ∀ i : Fin t, #(A i) = s) (hB_card : ∀ i : Fin t, #(B i) = s)
    (hAB_reg : ∀ i : Fin t, IsPaperDirRegular D ε' (A i) (B i))
    (hAB_dens : ∀ i : Fin t, d ≤ D.dirPairDensity (A i) (B i))
    (hAB_disj : ∀ i : Fin t, Disjoint (A i) (B i))
    (hAB_pair_disj : ∀ i j : Fin t, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)) :
    ∃ P : List V, D.IsAntiDirectedPath P ∧
      (t : ℝ) * ((1 - 6 * ε') * (2 * (s : ℝ))) ≤ (P.length : ℝ) := by
  classical
  let G_out : Fin t → Finset V := fun i ↦
    (A i).filter fun u ↦ (d - ε') * (s : ℝ) ≤ (#((B i).filter fun v ↦ D.Adj u v) : ℝ)
  let G_in : Fin t → Finset V := fun i ↦
    (B i).filter fun v ↦ (d - ε') * (s : ℝ) ≤ (#((A i).filter fun u ↦ D.Adj u v) : ℝ)
  have hGout_card : ∀ i : Fin t, (1 - ε') * (s : ℝ) < (#(G_out i) : ℝ) := by
    intro i
    have hAs := hA_card i; have hBs := hB_card i
    have hbad := card_filter_out_lt_of_isPaperDirRegular D hε'_pos (hAB_reg i)
      (hAB_dens i) Subset.rfl (by rw [hBs]; nlinarith) (by omega) (by omega)
    let Bad := (A i).filter fun u ↦ (#((B i).filter fun v ↦ D.Adj u v) : ℝ) < (d - ε') * (s : ℝ)
    have hpart_A : G_out i ∪ Bad = A i := by
      ext u; simp only [G_out, Bad, mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hu ↦
        (le_or_gt _ _).elim (fun hle ↦ .inl ⟨hu, hle⟩) (fun hlt ↦ .inr ⟨hu, hlt⟩)⟩
    have hdisj_AB : Disjoint (G_out i) Bad :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1 h2
    have hsum : #(G_out i) + #Bad = s := by
      rw [← card_union_of_disjoint hdisj_AB, hpart_A, hAs]
    have hsum_real : (#(G_out i) : ℝ) + (#Bad : ℝ) = (s : ℝ) := by exact_mod_cast hsum
    rw [hAs, hBs] at hbad
    linarith
  have hGin_card : ∀ i : Fin t, (1 - ε') * (s : ℝ) < (#(G_in i) : ℝ) := by
    intro i
    have hAs := hA_card i; have hBs := hB_card i
    have hbad := card_filter_in_lt_of_isPaperDirRegular D hε'_pos (hAB_reg i)
      (hAB_dens i) Subset.rfl (by rw [hAs]; nlinarith) (by omega) (by omega)
    let Bad := (B i).filter fun v ↦ (#((A i).filter fun u ↦ D.Adj u v) : ℝ) < (d - ε') * (s : ℝ)
    have hpart_B : G_in i ∪ Bad = B i := by
      ext v; simp only [G_in, Bad, mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦
        (le_or_gt _ _).elim (fun hle ↦ .inl ⟨hv, hle⟩) (fun hlt ↦ .inr ⟨hv, hlt⟩)⟩
    have hdisj_AB : Disjoint (G_in i) Bad :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1 h2
    have hsum : #(G_in i) + #Bad = s := by
      rw [← card_union_of_disjoint hdisj_AB, hpart_B, hBs]
    have hsum_real : (#(G_in i) : ℝ) + (#Bad : ℝ) = (s : ℝ) := by exact_mod_cast hsum
    rw [hAs, hBs] at hbad
    linarith
  let step : ∀ (i : ℕ) (hi : i + 1 < t),
      BridgeStep D (B ⟨i, by omega⟩) (A ⟨i + 1, hi⟩)
        (G_in ⟨i, by omega⟩) (G_out ⟨i + 1, hi⟩) := fun i hi ↦
    Classical.choice (exists_bridge_step D hO hdeg hε'_le hk_s
      (disjoint_of_subset_left subset_union_right (disjoint_of_subset_right subset_union_left
        (hAB_pair_disj ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp [Fin.ext_iff]))))
      (filter_subset _ _) (filter_subset _ _) (hGin_card ⟨i, by omega⟩) (hGout_card ⟨i + 1, hi⟩))
  have ha0_ex : ∃ u : V, u ∈ G_out ⟨0, ht_pos⟩ := by
    have : 0 < #(G_out ⟨0, ht_pos⟩) := by
      have : (0 : ℝ) < (#(G_out ⟨0, ht_pos⟩) : ℝ) := by nlinarith [hGout_card ⟨0, ht_pos⟩]
      exact_mod_cast this
    exact card_pos.mp this
  have hbt_ex : ∃ v : V, v ∈ G_in ⟨t - 1, by omega⟩ := by
    have : 0 < #(G_in ⟨t - 1, by omega⟩) := by
      have : (0 : ℝ) < (#(G_in ⟨t - 1, by omega⟩) : ℝ) := by
        nlinarith [hGin_card ⟨t - 1, by omega⟩]
      exact_mod_cast this
    exact card_pos.mp this
  let a0 := ha0_ex.choose
  let b_last := hbt_ex.choose
  let a : Fin t → V := fun i ↦ if h0 : i.val = 0 then a0 else (step (i.val - 1) (by omega)).a_next
  let A' : Fin t → Finset V := fun i ↦
    if h0 : i.val = 0 then ∅ else (step (i.val - 1) (by omega)).A'_next
  let b : Fin t → V := fun i ↦ if hi : i.val + 1 < t then (step i.val hi).b_cur else b_last
  let B' : Fin t → Finset V := fun i ↦
    if hi : i.val + 1 < t then (step i.val hi).B'_cur else ∅
  let br : Fin t → List V := fun i ↦
    if hi : i.val + 1 < t then (step i.val hi).br else []
  have ha_spec : ∀ i : Fin t,
      A' i ⊆ A i ∧ (#(A' i) : ℝ) < ε' * (s : ℝ) ∧ a i ∈ G_out i \ A' i := by
    intro i
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, ht_pos⟩ := Fin.ext h0
      simp only [a, A', h0, ↓reduceDIte]
      exact ⟨empty_subset _, by rw [card_empty, Nat.cast_zero]; linarith,
        mem_sdiff.mpr ⟨hi0 ▸ ha0_ex.choose_spec, notMem_empty _⟩⟩
    · have hlt : i.val - 1 + 1 < t := by omega
      have hidx : (⟨i.val - 1 + 1, hlt⟩ : Fin t) = i := Fin.ext (by dsimp; omega)
      simp only [a, A', h0, ↓reduceDIte]
      refine ⟨?_, (step (i.val - 1) hlt).hA'_card.trans_lt (by linarith), ?_⟩
      · simpa only [hidx] using (step (i.val - 1) hlt).hA'_sub
      · simpa only [hidx] using (step (i.val - 1) hlt).ha_mem
  have hb_spec : ∀ i : Fin t,
      B' i ⊆ B i ∧ (#(B' i) : ℝ) < ε' * (s : ℝ) ∧ b i ∈ G_in i \ B' i := by
    intro i
    by_cases hi : i.val + 1 < t
    · have hidx : (⟨i.val, by omega⟩ : Fin t) = i := Fin.ext rfl
      simp only [b, B', hi, ↓reduceDIte]
      refine ⟨?_, (step i.val hi).hB'_card.trans_lt (by linarith), ?_⟩
      · simpa only [hidx] using (step i.val hi).hB'_sub
      · simpa only [hidx] using (step i.val hi).hb_mem
    · have hi_last : i = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simp only [b, B', hi, ↓reduceDIte]
      exact ⟨empty_subset _, by rw [card_empty, Nat.cast_zero]; linarith,
        mem_sdiff.mpr ⟨hi_last ▸ hbt_ex.choose_spec, notMem_empty _⟩⟩
  have hpath_i : ∀ i : Fin t, ∃ P : List V,
      D.IsAntiDirectedPath P ∧ D.IsAlternatingDirs true P ∧ Even P.length ∧
      (∀ v ∈ P, v ∈ (A i \ A' i) ∪ (B i \ B' i)) ∧
      (∀ hne : P ≠ [], P.head hne = a i) ∧ (∀ hne : P ≠ [], P.getLast hne = b i) ∧
      (1 - ε' / (d - ε') - 3 * ε') * ((#(A i) : ℝ) + (#(B i) : ℝ)) ≤ (P.length : ℝ) := by
    intro i
    have ha_sdiff : a i ∈ A i \ A' i := mem_sdiff.mpr
      ⟨filter_subset _ _ (mem_sdiff.mp (ha_spec i).2.2).1, (mem_sdiff.mp (ha_spec i).2.2).2⟩
    have hb_sdiff : b i ∈ B i \ B' i := mem_sdiff.mpr
      ⟨filter_subset _ _ (mem_sdiff.mp (hb_spec i).2.2).1, (mem_sdiff.mp (hb_spec i).2.2).2⟩
    have ha_deg : (d - ε') * (s : ℝ) ≤ (#((B i).filter fun v ↦ D.Adj (a i) v) : ℝ) :=
      (mem_filter.mp (mem_sdiff.mp (ha_spec i).2.2).1).2
    have hb_deg : (d - ε') * (s : ℝ) ≤ (#((A i).filter fun u ↦ D.Adj u (b i)) : ℝ) :=
      (mem_filter.mp (mem_sdiff.mp (hb_spec i).2.2).1).2
    exact exists_antiDirectedPath_in_dirRegularPair D hε'_pos hd5 (hA_card i) (hB_card i)
      (hAB_reg i) (hAB_dens i) (ha_spec i).1 (hb_spec i).1 (ha_spec i).2.1 (hb_spec i).2.1
      ha_sdiff hb_sdiff ha_deg hb_deg
  let P_i : Fin t → List V := fun i ↦ (hpath_i i).choose
  let segs : ℕ → List V := fun n ↦
    if hn : n < t then P_i ⟨n, hn⟩ ++ br ⟨n, hn⟩ else []
  have hseg_prop : ∀ i < t, segs i ≠ [] ∧ (segs i).Nodup ∧ Even (segs i).length ∧
      D.IsAlternatingDirs true (segs i) := by
    intro i hi
    let idx : Fin t := ⟨i, hi⟩
    have hPi := (hpath_i idx).choose_spec
    have hne_P : P_i idx ≠ [] := hPi.1.ne_nil
    simp only [segs, hi, ↓reduceDIte]
    by_cases hlast : i + 1 < t
    · have hbr_eq : br idx = (step i hlast).br := by simp only [br, idx, hlast, ↓reduceDIte]
      have hB'_eq : B' idx = (step i hlast).B'_cur := by simp only [B', idx, hlast, ↓reduceDIte]
      have hb_eq : b idx = (step i hlast).b_cur := by simp only [b, idx, hlast, ↓reduceDIte]
      have hA'_next : A' ⟨i + 1, hlast⟩ = (step i hlast).A'_next := by
        simp only [A', show i + 1 ≠ 0 by omega, ↓reduceDIte]; rfl
      have hbr_mem : ∀ z ∈ br idx, z ∈ B' idx ∨ z ∈ A' ⟨i + 1, hlast⟩ := fun z hz ↦ by
        rw [hbr_eq] at hz; rw [hB'_eq, hA'_next]; exact (step i hlast).hbr_mem z hz
      have hP_disj_br : ∀ v ∈ P_i idx, v ∉ br idx := fun v hv hvbr ↦ by
        rcases hbr_mem v hvbr with hvB' | hvA'
        · rcases mem_union.mp (hPi.2.2.2.1 v hv) with hvA | hvB
          · exact disjoint_left.mp (hAB_disj idx) (mem_sdiff.mp hvA).1 ((hb_spec idx).1 hvB')
          · exact (mem_sdiff.mp hvB).2 hvB'
        · have hvA1 : v ∈ A ⟨i + 1, hlast⟩ := (ha_spec ⟨i + 1, hlast⟩).1 hvA'
          have hdisj_i := hAB_pair_disj idx ⟨i + 1, hlast⟩ (by simp [idx, Fin.ext_iff])
          rcases mem_union.mp (hPi.2.2.2.1 v hv) with hvA | hvB
          · exact disjoint_left.mp hdisj_i (mem_union_left _ (mem_sdiff.mp hvA).1)
              (mem_union_left _ hvA1)
          · exact disjoint_left.mp hdisj_i (mem_union_right _ (mem_sdiff.mp hvB).1)
              (mem_union_left _ hvA1)
      have hnd_seg : (P_i idx ++ br idx).Nodup := List.nodup_append.mpr
        ⟨hPi.1.nodup, hbr_eq ▸ (step i hlast).hbr_nd,
          fun a ha b hb heq ↦ hP_disj_br a ha (heq ▸ hb)⟩
      rcases (step i hlast).hbr_cases with ⟨hbr_nil, _⟩ | ⟨u, y, hbr_pair, _, _, _, hub, huy, _⟩
      · have hbr0 : br idx = [] := hbr_eq.trans hbr_nil
        rw [hbr0, List.append_nil]
        exact ⟨hne_P, hPi.1.nodup, hPi.2.2.1, hPi.2.1⟩
      · have hbr2 : br idx = [u, y] := hbr_eq.trans hbr_pair
        have hP_ev : Even (P_i idx).length := hPi.2.2.1
        have hev_seg : Even (P_i idx ++ br idx).length := by
          rw [List.length_append, hbr2]; simpa using hP_ev.add ⟨1, rfl⟩
        have hlast_eq : (P_i idx).getLast hne_P = (step i hlast).b_cur :=
          (hPi.2.2.2.2.2.1 hne_P).trans hb_eq
        have halt_seg : D.IsAlternatingDirs true (P_i idx ++ br idx) := by
          rw [hbr2]
          exact isAlternatingDirs_append_even D hne_P (by simp) hP_ev hPi.2.1
            (by simp [huy]) (by simpa [hlast_eq] using hub)
        exact ⟨by rw [hbr2]; simp, hnd_seg, hev_seg, halt_seg⟩
    · have hbr0 : br idx = [] := by simp [br, idx, hlast]
      rw [hbr0, List.append_nil]
      exact ⟨hne_P, hPi.1.nodup, hPi.2.2.1, hPi.2.1⟩
  have hlink_prop : ∀ i, ∀ hi : i + 1 < t, ∀ (h₁ : segs i ≠ []) (h₂ : segs (i + 1) ≠ []),
      D.Adj ((segs (i + 1)).head h₂) ((segs i).getLast h₁) := by
    intro i hi h₁ h₂
    let idx : Fin t := ⟨i, by omega⟩
    let idx1 : Fin t := ⟨i + 1, hi⟩
    have hPi := (hpath_i idx).choose_spec
    have hPi1 := (hpath_i idx1).choose_spec
    have hneP : P_i idx ≠ [] := hPi.1.ne_nil
    have hneP1 : P_i idx1 ≠ [] := hPi1.1.ne_nil
    have hhead_next : (segs (i + 1)).head h₂ = a idx1 := by
      have hseg1 : segs (i + 1) = P_i idx1 ++ br idx1 := by simp [segs, hi, idx1]
      have h1 : (P_i idx1 ++ br idx1).head (by simp [hneP1]) = (P_i idx1).head hneP1 :=
        List.head_append_of_ne_nil hneP1
      rw [← hPi1.2.2.2.2.1 hneP1, ← h1]
      congr 1
    have ha_eq : a idx1 = (step i hi).a_next := by
      simp only [a, idx1, show i + 1 ≠ 0 by omega, ↓reduceDIte]; rfl
    have hbr_eq : br idx = (step i hi).br := by simp only [br, idx, hi, ↓reduceDIte]
    have hb_eq : b idx = (step i hi).b_cur := by simp only [b, idx, hi, ↓reduceDIte]
    rcases (step i hi).hbr_cases with ⟨hbr_nil, hadj⟩ | ⟨u, y, hbr_pair, _, _, _, _, _, hadj⟩
    · have hbr0 : br idx = [] := hbr_eq.trans hbr_nil
      have hlast_prev : (segs i).getLast h₁ = b idx := by
        have hseg0 : segs i = P_i idx := by simp [segs, idx, hbr0, show i < t by omega]
        rw [← hPi.2.2.2.2.2.1 hneP]; congr 1
      rw [hhead_next, hlast_prev, ha_eq, hb_eq]
      exact hadj
    · have hbr2 : br idx = [u, y] := hbr_eq.trans hbr_pair
      have hlast_prev : (segs i).getLast h₁ = y := by
        have hseg0 : segs i = P_i idx ++ [u, y] := by
          simp [segs, idx, hbr2, show i < t by omega]
        have hgl : (P_i idx ++ [u, y]).getLast (by simp) = y :=
          List.getLast_append_of_ne_nil _ (by simp)
        rw [← hgl]; congr 1
      rw [hhead_next, hlast_prev, ha_eq]
      exact hadj
  have hdisj_segs : ∀ i j, i < j → j < t → ∀ v ∈ segs i, v ∉ segs j := by
    intro i j hij hj v hv1 hv2
    let idx_i : Fin t := ⟨i, by omega⟩
    let idx_j : Fin t := ⟨j, hj⟩
    have hPi := (hpath_i idx_i).choose_spec
    have hPj := (hpath_i idx_j).choose_spec
    have hdisj_ij : Disjoint (A idx_i ∪ B idx_i) (A idx_j ∪ B idx_j) :=
      hAB_pair_disj idx_i idx_j (by simp [idx_i, idx_j, Fin.ext_iff]; omega)
    have hmem_j : v ∈ (A idx_j \ A' idx_j) ∪ B idx_j ∪
        (if h : j + 1 < t then A' ⟨j + 1, h⟩ else ∅) := by
      simp only [segs, hj, ↓reduceDIte, List.mem_append] at hv2
      rcases hv2 with hvP | hvbr
      · rcases mem_union.mp (hPj.2.2.2.1 v hvP) with hvA | hvB
        · exact mem_union_left _ (mem_union_left _ hvA)
        · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mp hvB).1)
      · by_cases hjl : j + 1 < t
        · simp only [hjl, ↓reduceDIte]
          have hbr_eq : br idx_j = (step j hjl).br := by simp only [br, idx_j, hjl, ↓reduceDIte]
          have hA'_eq : A' ⟨j + 1, hjl⟩ = (step j hjl).A'_next := by
            simp only [A', show j + 1 ≠ 0 by omega, ↓reduceDIte]; rfl
          rcases (step j hjl).hbr_mem v (hbr_eq ▸ hvbr) with hvB' | hvA'
          · exact mem_union_left _ (mem_union_right _ ((step j hjl).hB'_sub hvB'))
          · exact mem_union_right _ (hA'_eq ▸ hvA')
        · have hbr0 : br idx_j = [] := by simp [br, idx_j, hjl]
          rw [hbr0] at hvbr; simp at hvbr
    have hnot_j : ∀ w : V, w ∈ A idx_i ∪ B idx_i →
        w ∉ (A idx_j \ A' idx_j) ∪ B idx_j ∪
          (if h : j + 1 < t then A' ⟨j + 1, h⟩ else ∅) := by
      intro w hw hwj
      rcases mem_union.mp hwj with hw1 | hw2
      · rcases mem_union.mp hw1 with hwA | hwB
        · exact disjoint_left.mp hdisj_ij hw (mem_union_left _ (mem_sdiff.mp hwA).1)
        · exact disjoint_left.mp hdisj_ij hw (mem_union_right _ hwB)
      · split_ifs at hw2 with hjl
        · have hdisj_ij1 := hAB_pair_disj idx_i ⟨j + 1, hjl⟩ (by simp [idx_i, Fin.ext_iff]; omega)
          exact disjoint_left.mp hdisj_ij1 hw (mem_union_left _ ((ha_spec ⟨j + 1, hjl⟩).1 hw2))
        · exact notMem_empty _ hw2
    simp only [segs, show i < t by omega, ↓reduceDIte, List.mem_append] at hv1
    rcases hv1 with hvP | hvbr
    · refine hnot_j v ?_ hmem_j
      rcases mem_union.mp (hPi.2.2.2.1 v hvP) with hvA | hvB
      · exact mem_union_left _ (mem_sdiff.mp hvA).1
      · exact mem_union_right _ (mem_sdiff.mp hvB).1
    · have hil : i + 1 < t := by omega
      have hbr_eq : br idx_i = (step i hil).br := by simp only [br, idx_i, hil, ↓reduceDIte]
      have hA'_eq : A' ⟨i + 1, hil⟩ = (step i hil).A'_next := by
        simp only [A', show i + 1 ≠ 0 by omega, ↓reduceDIte]; rfl
      rcases (step i hil).hbr_mem v (hbr_eq ▸ hvbr) with hvB' | hvA'
      · exact hnot_j v (mem_union_right _ ((step i hil).hB'_sub hvB')) hmem_j
      · by_cases hij1 : i + 1 = j
        · subst hij1
          have hvA'j : v ∈ A' idx_j := by
            have : (⟨i + 1, hj⟩ : Fin t) = idx_j := rfl
            rwa [← hA'_eq] at hvA'
          rcases mem_union.mp hmem_j with hj1 | hj2
          · rcases mem_union.mp hj1 with hjA | hjB
            · exact (mem_sdiff.mp hjA).2 hvA'j
            · exact disjoint_left.mp (hAB_disj idx_j) ((ha_spec idx_j).1 hvA'j) hjB
          · split_ifs at hj2 with hjl
            · have hdisj_jj1 := hAB_pair_disj idx_j ⟨i + 1 + 1, hjl⟩
                (Fin.ne_of_val_ne (by dsimp [idx_j]; omega))
              exact disjoint_left.mp hdisj_jj1 (mem_union_left _ ((ha_spec idx_j).1 hvA'j))
                (mem_union_left _ ((ha_spec ⟨i + 1 + 1, hjl⟩).1 hj2))
            · exact notMem_empty _ hj2
        · have hvA_i1 : v ∈ A ⟨i + 1, hil⟩ := (step i hil).hA'_sub hvA'
          have hdisj_i1j := hAB_pair_disj ⟨i + 1, hil⟩ idx_j
            (fun h ↦ hij1 (congrArg Fin.val h))
          rcases mem_union.mp hmem_j with hj1 | hj2
          · rcases mem_union.mp hj1 with hjA | hjB
            · exact disjoint_left.mp hdisj_i1j (mem_union_left _ hvA_i1)
                (mem_union_left _ (mem_sdiff.mp hjA).1)
            · exact disjoint_left.mp hdisj_i1j (mem_union_left _ hvA_i1) (mem_union_right _ hjB)
          · split_ifs at hj2 with hjl
            · have hdisj_i1j1 := hAB_pair_disj ⟨i + 1, hil⟩ ⟨j + 1, hjl⟩
                (Fin.ne_of_val_ne (by dsimp; omega))
              exact disjoint_left.mp hdisj_i1j1 (mem_union_left _ hvA_i1)
                (mem_union_left _ ((ha_spec ⟨j + 1, hjl⟩).1 hj2))
            · exact notMem_empty _ hj2
  obtain ⟨hneP, hndP, _, haltP, _, _, hlenP⟩ :=
    concatSegs_spec D segs t hseg_prop hlink_prop hdisj_segs (t - 1) (by omega)
  let P := concatSegs segs (t - 1)
  have hP_anti : D.IsAntiDirectedPath P := ⟨hneP, hndP, ⟨true, haltP⟩⟩
  have hcoef_pair : 1 - 6 * ε' ≤ 1 - ε' / (d - ε') - 3 * ε' := by
    have hdiv : ε' / (d - ε') ≤ ε' / (1 / 3) :=
      div_le_div_of_nonneg_left hε'_pos.le (by norm_num) hd_ge
    linarith
  have hsum_len : (t : ℝ) * ((1 - 6 * ε') * (2 * (s : ℝ))) ≤ (P.length : ℝ) := by
    have hterm : ∀ i ∈ range t, (1 - 6 * ε') * (2 * (s : ℝ)) ≤ ((segs i).length : ℝ) := by
      intro i hi
      have hit : i < t := mem_range.mp hi
      let idx : Fin t := ⟨i, hit⟩
      have hPi : (1 - ε' / (d - ε') - 3 * ε') * ((#(A idx) : ℝ) + (#(B idx) : ℝ)) ≤
          ((P_i idx).length : ℝ) := (hpath_i idx).choose_spec.2.2.2.2.2.2
      have hAB_sum : (#(A idx) : ℝ) + (#(B idx) : ℝ) = 2 * (s : ℝ) := by
        rw [hA_card idx, hB_card idx]; ring
      have hseg_ge : ((P_i idx).length : ℝ) ≤ ((segs i).length : ℝ) := by
        simp only [segs, hit, ↓reduceDIte, List.length_append]
        exact_mod_cast Nat.le_add_right _ _
      have hmul : (1 - 6 * ε') * (2 * (s : ℝ)) ≤
          (1 - ε' / (d - ε') - 3 * ε') * (2 * (s : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoef_pair (by positivity)
      rw [hAB_sum] at hPi
      linarith
    have hsum_eq : (P.length : ℝ) = ∑ i ∈ range t, ((segs i).length : ℝ) := by
      have h1 : t - 1 + 1 = t := by omega
      have h2 := hlenP
      rw [h1] at h2
      exact_mod_cast h2
    calc (t : ℝ) * ((1 - 6 * ε') * (2 * (s : ℝ)))
        = ∑ _i ∈ range t, ((1 - 6 * ε') * (2 * (s : ℝ))) := by
            rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ range t, ((segs i).length : ℝ) := sum_le_sum hterm
      _ = (P.length : ℝ) := hsum_eq.symm
  exact ⟨P, hP_anti, hsum_len⟩

end ConcatAndBridge

/-! ### Section 4: Main Theorems -/

section MainTheorems

/-- **Almost-spanning anti-directed path under linear minimum-total-degree deficiency**:
for every `ε > 0`, there exist `δ > 0` and `N₀ : ℕ` such that every oriented graph `D` on `n ≥ N₀`
vertices with `minTotalDegree D ≥ n - k` and `k ≤ δ n` contains an anti-directed path of
edge-length at least `(1 - ε) n`. -/
theorem almost_spanning_antiDirectedPath_of_minTotalDegree_le.{u} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ N₀ : ℕ,
      ∀ {V : Type u} [Fintype V] (D : Digraph V) (k : ℕ),
        N₀ ≤ Fintype.card V → (k : ℝ) ≤ δ * (Fintype.card V : ℝ) →
        D.IsOriented → Fintype.card V - k ≤ D.minTotalDegree →
        ∃ P : List V, D.IsAntiDirectedPath P ∧
          (1 - ε) * (Fintype.card V : ℝ) ≤ ((P.length - 1 : ℕ) : ℝ) := by
  let ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε one_pos
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁_le_ε : ε₁ ≤ ε := min_le_left _ _
  let ε' : ℝ := ε₁ / 15
  have hε'_def : ε' = ε₁ / 15 := rfl
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le15 : ε' ≤ 1 / 15 := by linarith
  have hε'_le_eps : 15 * ε' ≤ ε := by linarith
  let d : ℝ := 1 / 2 - ε'
  have hd_def : d = 1 / 2 - ε' := rfl
  have hd5 : 5 * ε' ≤ d := by linarith
  have h2d : 2 * d ≤ 1 - ε' := by linarith
  let m : ℕ := ⌈1 / ε'⌉₊
  have hm_ge1 : (1 : ℝ) ≤ ε' * (m : ℝ) := by
    have h1 : 1 / ε' ≤ (m : ℝ) := Nat.le_ceil _
    have := mul_le_mul_of_nonneg_left h1 hε'_pos.le
    rwa [mul_one_div_cancel hε'_pos.ne'] at this
  obtain ⟨M, hmM, hreg⟩ := exists_dirRegularPartition.{u} hε'_pos m
  have hM_ge15 : 15 ≤ M := by
    have : (15 : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast this.trans (Nat.cast_le.mpr hmM)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  let δ : ℝ := ε' * (1 - ε') / (M : ℝ)
  have hδ_pos : 0 < δ := div_pos (mul_pos hε'_pos (by linarith)) hM_pos
  let N₀ : ℕ := max M ⌈2 * (M : ℝ) / (ε' * (1 - ε'))⌉₊
  refine ⟨δ, hδ_pos, N₀, fun {V} _ D k hn hk_le hO hdeg ↦ ?_⟩
  classical
  set n := Fintype.card V
  have hMn : M ≤ n := (le_max_left _ _).trans hn
  obtain ⟨V₀, parts, s, hpart, hm_parts, hparts_M⟩ := hreg D hMn
  set ℓ := #parts
  have hℓ_ge_m : (m : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hm_parts
  have hm_eps_ℓ : (1 : ℝ) ≤ ε' * (ℓ : ℝ) :=
    hm_ge1.trans (mul_le_mul_of_nonneg_left hℓ_ge_m hε'_pos.le)
  have hn_ge_ceil : 2 * (M : ℝ) / (ε' * (1 - ε')) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have h2_le_s : (2 : ℝ) ≤ ε' * (s : ℝ) := by
    have hcard_eq := hpart.card_eq
    have hV₀_le : (#V₀ : ℝ) ≤ ε' * (n : ℝ) := (isPaperDirRegularPartition_iff.mp hpart).2.2.2.2.1
    have hls_ge : (1 - ε') * (n : ℝ) ≤ (ℓ : ℝ) * (s : ℝ) := by
      have : (n : ℝ) = (#V₀ : ℝ) + (ℓ : ℝ) * (s : ℝ) := by exact_mod_cast hcard_eq
      linarith
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by nlinarith
    have hℓ_le_M : (ℓ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hparts_M
    have hMs : (1 - ε') * (n : ℝ) ≤ (M : ℝ) * (s : ℝ) :=
      hls_ge.trans (mul_le_mul_of_nonneg_right hℓ_le_M (Nat.cast_nonneg _))
    have h2M : 2 * (M : ℝ) ≤ ε' * (1 - ε') * (n : ℝ) := by
      have hden : 0 < ε' * (1 - ε') := mul_pos hε'_pos (by linarith)
      rw [div_le_iff₀ hden, mul_comm (n : ℝ)] at hn_ge_ceil
      exact hn_ge_ceil
    nlinarith
  have hs_pos : 0 < s := by
    by_contra hs0
    have : s = 0 := by omega
    rw [this, Nat.cast_zero, mul_zero] at h2_le_s
    linarith
  have hk_s : (k : ℝ) ≤ ε' * (s : ℝ) := by
    have hMs : (1 - ε') * (n : ℝ) ≤ (M : ℝ) * (s : ℝ) := by
      have hcard_eq := hpart.card_eq
      have hV₀_le : (#V₀ : ℝ) ≤ ε' * (n : ℝ) :=
        (isPaperDirRegularPartition_iff.mp hpart).2.2.2.2.1
      have : (n : ℝ) = (#V₀ : ℝ) + (ℓ : ℝ) * (s : ℝ) := by exact_mod_cast hcard_eq
      have hℓ_le_M : (ℓ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hparts_M
      nlinarith
    have hkM : (k : ℝ) * (M : ℝ) ≤ ε' * (1 - ε') * (n : ℝ) := by
      have := (le_div_iff₀ hM_pos).mp (hk_le.trans_eq (by ring : δ * (n : ℝ) =
        ε' * (1 - ε') * (n : ℝ) / (M : ℝ)))
      linarith
    nlinarith
  have hpart_props := isPaperDirRegularPartition_iff.mp hpart
  have hparts_disj := hpart_props.2.1
  have hparts_size := hpart_props.2.2.2.2.2.1
  have hparts_bad := hpart_props.2.2.2.2.2.2
  have hpairs : ∀ U ∈ parts, ∀ W ∈ parts, U ≠ W →
      d ≤ D.dirPairDensity U W ∨ d ≤ D.dirPairDensity W U := fun U hU W hW hne ↦
    dirPairDensity_ge_or_reverse_ge D hO hdeg hs_pos hk_s h2d (hparts_disj hU hW hne)
      (hparts_size U hU) (hparts_size W hW)
  obtain ⟨t, A, B, h2t, ht_pos, hAB_prop, hAB_disj, hAB_pair_disj⟩ :=
    exists_regular_dense_matching D hε'_le15 hm_eps_ℓ hparts_disj hparts_bad hpairs
  obtain ⟨P, hP_anti, hsum_len⟩ := build_almost_spanning_from_matching D hO hdeg hε'_pos hε'_le15
    hd5 (by linarith) hk_s h2_le_s hs_pos ht_pos A B (fun i ↦ hparts_size _ (hAB_prop i).1)
    (fun i ↦ hparts_size _ (hAB_prop i).2.1) (fun i ↦ (hAB_prop i).2.2.1)
    (fun i ↦ (hAB_prop i).2.2.2) hAB_disj hAB_pair_disj
  have hls_ge : (1 - ε') * (n : ℝ) ≤ (ℓ : ℝ) * (s : ℝ) := by
    have hcard_eq := hpart.card_eq
    have hV₀_le : (#V₀ : ℝ) ≤ ε' * (n : ℝ) := hpart_props.2.2.2.2.1
    have : (n : ℝ) = (#V₀ : ℝ) + (ℓ : ℝ) * (s : ℝ) := by exact_mod_cast hcard_eq
    linarith
  have hP_len_lb : (1 - 10 * ε') * (n : ℝ) ≤ (P.length : ℝ) := by
    have hstep1 : (1 - 3 * ε') * (1 - 6 * ε') * ((ℓ : ℝ) * (s : ℝ)) ≤ (P.length : ℝ) := by
      have h0 : 0 ≤ (1 - 6 * ε') * (s : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      have := mul_le_mul_of_nonneg_right h2t h0
      linarith
    have hstep2 : (1 - 3 * ε') * (1 - 6 * ε') * ((1 - ε') * (n : ℝ)) ≤
        (1 - 3 * ε') * (1 - 6 * ε') * ((ℓ : ℝ) * (s : ℝ)) :=
      mul_le_mul_of_nonneg_left hls_ge (mul_nonneg (by linarith) (by linarith))
    have hpoly : 1 - 10 * ε' ≤ (1 - 3 * ε') * (1 - 6 * ε') * (1 - ε') := by
      have hsq : 0 ≤ ε' ^ 2 := sq_nonneg ε'
      have h9 : 0 ≤ 1 - 9 * ε' := by linarith
      nlinarith
    have hstep3 : (1 - 10 * ε') * (n : ℝ) ≤
        (1 - 3 * ε') * (1 - 6 * ε') * (1 - ε') * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hpoly (Nat.cast_nonneg _)
    linarith
  have hn_eps : (1 : ℝ) ≤ ε' * (n : ℝ) := by
    have hMn_real : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hMn
    have hmM_real : (m : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hmM
    exact hm_ge1.trans (mul_le_mul_of_nonneg_left (hmM_real.trans hMn_real) hε'_pos.le)
  have hP_pos : 1 ≤ P.length := hP_anti.length_pos
  have hP_sub : ((P.length - 1 : ℕ) : ℝ) = (P.length : ℝ) - 1 := by
    rw [Nat.cast_sub hP_pos, Nat.cast_one]
  have hfinal : (1 - ε) * (n : ℝ) ≤ ((P.length - 1 : ℕ) : ℝ) := by
    rw [hP_sub]
    have h11 : (1 - 11 * ε') * (n : ℝ) ≤ (P.length : ℝ) - 1 := by linarith
    have heps_11 : 1 - ε ≤ 1 - 11 * ε' := by linarith
    have hmul : (1 - ε) * (n : ℝ) ≤ (1 - 11 * ε') * (n : ℝ) :=
      mul_le_mul_of_nonneg_right heps_11 (Nat.cast_nonneg _)
    exact hmul.trans h11
  exact ⟨P, hP_anti, hfinal⟩

/-- **Almost-spanning anti-directed path for `k = o(n)`**:
for every `ε > 0` and `k : ℕ → ℕ` with `k n / n → 0`, every sufficiently large oriented graph
`D` on `n` vertices with `minTotalDegree D ≥ n - k n` contains an anti-directed path of
edge-length at least `(1 - ε) n`. -/
theorem almost_spanning_antiDirectedPath_of_isLittleO.{u} {ε : ℝ} (hε : 0 < ε)
    (k : ℕ → ℕ)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsOriented →
      Fintype.card V - k (Fintype.card V) ≤ D.minTotalDegree →
      ∃ P : List V, D.IsAntiDirectedPath P ∧
        (1 - ε) * (Fintype.card V : ℝ) ≤ ((P.length - 1 : ℕ) : ℝ) := by
  obtain ⟨δ, hδ_pos, N₀, hmain⟩ :=
    almost_spanning_antiDirectedPath_of_minTotalDegree_le.{u} hε
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hk.eventually (Iio_mem_nhds hδ_pos))
  refine ⟨max N₀ (max N₁ 1), fun {V} _ D hn hO hdeg ↦ ?_⟩
  have hn0 : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : 1 ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    exact_mod_cast this
  have hlt : (k (Fintype.card V) : ℝ) / (Fintype.card V : ℝ) < δ := hN₁ (Fintype.card V) hn1
  have hk_le : (k (Fintype.card V) : ℝ) ≤ δ * (Fintype.card V : ℝ) :=
    ((div_lt_iff₀ hn_pos).mp hlt).le
  exact hmain D (k (Fintype.card V)) hn0 hk_le hO hdeg

/-- Vertex-order form of `almost_spanning_antiDirectedPath_of_isLittleO`: the anti-directed path
contains at least `(1 - ε) n` vertices. -/
theorem almost_spanning_antiDirectedPath_order_of_isLittleO.{u} {ε : ℝ} (hε : 0 < ε)
    (k : ℕ → ℕ)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsOriented →
      Fintype.card V - k (Fintype.card V) ≤ D.minTotalDegree →
      ∃ P : List V, D.IsAntiDirectedPath P ∧
        (1 - ε) * (Fintype.card V : ℝ) ≤ (P.length : ℝ) := by
  obtain ⟨N₀, hmain⟩ := almost_spanning_antiDirectedPath_of_isLittleO.{u} hε k hk
  refine ⟨N₀, fun D hn hO hdeg ↦ ?_⟩
  obtain ⟨P, hP, hlen⟩ := hmain D hn hO hdeg
  exact ⟨P, hP, hlen.trans (Nat.cast_le.mpr (Nat.sub_le P.length 1))⟩

/-- **Almost-spanning anti-directed path for fixed `k`-anti-traceable oriented graphs**: for every
`ε > 0` and `k ≥ 2`, every sufficiently large `k`-anti-traceable oriented graph on `n` vertices
admits an anti-directed path of edge-length at least `(1 - ε) n`. -/
theorem almost_spanning_antiDirectedPath_of_isKAntiTraceable_fixed.{u}
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 2 ≤ k) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsOriented → D.IsKAntiTraceable k →
      ∃ P : List V, D.IsAntiDirectedPath P ∧
        (1 - ε) * (Fintype.card V : ℝ) ≤ ((P.length - 1 : ℕ) : ℝ) := by
  obtain ⟨δ, hδ_pos, N₀, hmain⟩ :=
    almost_spanning_antiDirectedPath_of_minTotalDegree_le.{u} hε
  refine ⟨max N₀ ⌈(k : ℝ) / δ⌉₊, fun {V} _ D hn hO hK ↦ ?_⟩
  have hn0 : N₀ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hnc : (k : ℝ) / δ ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hk_le : (k : ℝ) ≤ δ * (Fintype.card V : ℝ) := by
    rw [mul_comm]; exact (div_le_iff₀ hδ_pos).mp hnc
  have hdeg : Fintype.card V - k ≤ D.minTotalDegree :=
    (Nat.sub_le_sub_right (Nat.le_succ _) k).trans
      (minTotalDegree_ge_of_isKAntiTraceable hk hO hK)
  exact hmain D k hn0 hk_le hO hdeg

/-- Vertex-order form of `almost_spanning_antiDirectedPath_of_isKAntiTraceable_fixed`. -/
theorem almost_spanning_antiDirectedPath_order_of_isKAntiTraceable_fixed.{u}
    {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 2 ≤ k) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsOriented → D.IsKAntiTraceable k →
      ∃ P : List V, D.IsAntiDirectedPath P ∧
        (1 - ε) * (Fintype.card V : ℝ) ≤ (P.length : ℝ) := by
  obtain ⟨N₀, hmain⟩ := almost_spanning_antiDirectedPath_of_isKAntiTraceable_fixed.{u} hε hk
  refine ⟨N₀, fun D hn hO hK ↦ ?_⟩
  obtain ⟨P, hP, hlen⟩ := hmain D hn hO hK
  exact ⟨P, hP, hlen.trans (Nat.cast_le.mpr (Nat.sub_le P.length 1))⟩

/-- **Almost-spanning anti-directed path for `k = o(n)`-anti-traceable oriented graphs**:
for every `ε > 0` and `k : ℕ → ℕ` with `2 ≤ k n` eventually and `k n / n → 0`, every
sufficiently large `k(n)`-anti-traceable oriented graph on `n` vertices admits an anti-directed
path of edge-length at least `(1 - ε) n`. -/
theorem almost_spanning_antiDirectedPath_of_isKAntiTraceable_isLittleO.{u}
    {ε : ℝ} (hε : 0 < ε) (k : ℕ → ℕ)
    (hk2 : ∀ᶠ n in Filter.atTop, 2 ≤ k n)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsOriented → D.IsKAntiTraceable (k (Fintype.card V)) →
      ∃ P : List V, D.IsAntiDirectedPath P ∧
        (1 - ε) * (Fintype.card V : ℝ) ≤ ((P.length - 1 : ℕ) : ℝ) := by
  obtain ⟨N₁, hmain⟩ := almost_spanning_antiDirectedPath_of_isLittleO.{u} hε k hk
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hk2
  refine ⟨max N₁ N₂, fun {V} _ D hn hO hK ↦ ?_⟩
  have hdeg : Fintype.card V - k (Fintype.card V) ≤ D.minTotalDegree :=
    (Nat.sub_le_sub_right (Nat.le_succ _) (k (Fintype.card V))).trans
      (minTotalDegree_ge_of_isKAntiTraceable (hN₂ (Fintype.card V) ((le_max_right _ _).trans hn))
        hO hK)
  exact hmain D ((le_max_left _ _).trans hn) hO hdeg

/-- Vertex-order form of `almost_spanning_antiDirectedPath_of_isKAntiTraceable_isLittleO`. -/
theorem almost_spanning_antiDirectedPath_order_of_isKAntiTraceable_isLittleO.{u}
    {ε : ℝ} (hε : 0 < ε) (k : ℕ → ℕ)
    (hk2 : ∀ᶠ n in Filter.atTop, 2 ≤ k n)
    (hk : Filter.Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsOriented → D.IsKAntiTraceable (k (Fintype.card V)) →
      ∃ P : List V, D.IsAntiDirectedPath P ∧
        (1 - ε) * (Fintype.card V : ℝ) ≤ (P.length : ℝ) := by
  obtain ⟨N₀, hmain⟩ :=
    almost_spanning_antiDirectedPath_of_isKAntiTraceable_isLittleO.{u} hε k hk2 hk
  refine ⟨N₀, fun D hn hO hK ↦ ?_⟩
  obtain ⟨P, hP, hlen⟩ := hmain D hn hO hK
  exact ⟨P, hP, hlen.trans (Nat.cast_le.mpr (Nat.sub_le P.length 1))⟩

end MainTheorems

end Papers.arxiv_2403_19312
