module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: EERO RÄTY, ISTVÁN TOMON, "Large cuts in
   hypergraphs via energy", arXiv:2410.01682, https://arxiv.org/abs/2410.01682, DOI:
   https://doi.org/10.1017/s0305004125000362. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01682.InducedMaxCut

import Papers.arxiv_2410_01682.TwoCutExcess
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Codegree, Linear, and General `3`-Uniform Max-`3`-Cut Surplus Theorems

This module formalizes Theorems `\label{thm:cut_codegree}`, and
`\label{thm:main_cut}` (Sections 1 and 5, lines 124–134 and 540–591) of Eero Räty and István
Tomon, *Large Cuts in Hypergraphs via Energy* (`arXiv:2410.01682`), under standard Lean axioms on
both `MultiHypergraph V E` and `TauCeti.UniformHypergraph 3 V`:

1. **Codegree-parameterized `3`-cut surplus theorem**:
   partitioning vertices around degree threshold `Δ = 100 √(D₀ m)` in `G := H.underlying 2` and
   applying `InducedMaxCut.surplus_three_ge_div_sqrt_deg_codeg_of_induce_explicit` to the low-degree
   induced subhypergraph gives `c * m ^ (3 / 4) / (D₀ ^ (3 / 4) * (Real.log m) ^ 2) ≤
   H.surplus 3 3` (`c = 1 / 5000000000`).
2. **Linear `3`-uniform `3`-cut theorem**:
   specializing to `D₀ = 1` gives `Ω(m ^ (3 / 4) / (Real.log m) ^ 2)` surplus and `(2 / 9) * m +
   Ω(m ^ (3 / 4) / (Real.log m) ^ 2)` cut size for linear `3`-graphs.
3. **General `3`-uniform `3`-cut theorem**:
   combining a maximal matching `S` of `m ^ (1 / 5)`-heavy pairs (`#S < m ^ (2 / 5)`), high-degree
   vertices `T` above `m ^ (3 / 5)` (`#T ≤ 6 m ^ (2 / 5)`),
   `surplus_two_ge_card_edges_div_two_mul_card_verts` on `U = S ∪ T` (`#(G.induce U).edges ≤
   0.1 m`), and `InducedMaxCut` on `W = V(G) \ U` yields `c * m ^ (3 / 5) / (Real.log m) ^ 2 ≤
   H.surplus 3 3` (`c = 1 / 300000000`).
4. **Intended-domain joint non-vacuity witnesses** on `K_4^{(3)}` (`exists_degreeCodegree_witness`)
   and on a `2`-edge linear `3`-uniform hypergraph on `Fin 5` (`exists_linear_three_witness`).

## Main declarations

- `Papers.arxiv_2410_01682.surplus_three_ge_rpow_three_fourths_div_codeg_explicit`
- `Papers.arxiv_2410_01682.exists_const_surplus_three_ge_rpow_three_fourths_div_codeg`
- `Papers.arxiv_2410_01682.exists_const_surplus_three_ge_rpow_three_fourths_div_codeg_le`
- `Papers.arxiv_2410_01682.exists_const_surplus_three_ge_rpow_three_fourths_div_log_sq_of_linear`
- `Papers.arxiv_2410_01682.exists_kCutCard_three_ge_of_linear`
- `Papers.arxiv_2410_01682.uniformHypergraph_surplus_three_linear`
- `Papers.arxiv_2410_01682.uniformHypergraph_kCutCard_three_linear`
- `Papers.arxiv_2410_01682.surplus_three_ge_rpow_three_fifths_div_log_sq_explicit`
- `Papers.arxiv_2410_01682.exists_const_surplus_three_ge_rpow_three_fifths_div_log_sq`
- `Papers.arxiv_2410_01682.exists_kCutCard_three_ge`
- `Papers.arxiv_2410_01682.uniformHypergraph_surplus_three_ge`
- `Papers.arxiv_2410_01682.uniformHypergraph_kCutCard_three_ge`
- `Papers.arxiv_2410_01682.exists_degreeCodegree_witness`
- `Papers.arxiv_2410_01682.exists_linear_three_witness`

## Source correspondence

- `main.tex`:
  - Section 5 (`\label{thm:cut_codegree}`, lines 542–556):
    `surplus_three_ge_rpow_three_fourths_div_codeg_explicit`,
    `exists_const_surplus_three_ge_rpow_three_fourths_div_codeg`,
    `exists_const_surplus_three_ge_rpow_three_fourths_div_codeg_le`.
  - Section 1 (`\label{thm:main_cut_linear}`, lines 131–134):
    `exists_const_surplus_three_ge_rpow_three_fourths_div_log_sq_of_linear`,
    `exists_kCutCard_three_ge_of_linear`, `uniformHypergraph_surplus_three_linear`,
    `uniformHypergraph_kCutCard_three_linear`.
  - Section 1 (`\label{thm:main_cut}`, lines 124–127) & Section 5 (lines 561–591):
    `surplus_three_ge_rpow_three_fifths_div_log_sq_explicit`,
    `exists_const_surplus_three_ge_rpow_three_fifths_div_log_sq`,
    `exists_kCutCard_three_ge`, `uniformHypergraph_surplus_three_ge`,
    `uniformHypergraph_kCutCard_three_ge`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2410_01682

section PartitionHelpers

private lemma isSubhypergraph_pairCodegree_le {V E : Type*} {H' H : MultiHypergraph V E}
    (hsub : H'.IsSubhypergraph H) (u v : V) : H'.pairCodegree u v ≤ H.pairCodegree u v := by
  classical
  by_cases huv : u = v
  · subst huv; simp
  · rw [H'.pairCodegree_of_ne huv, H.pairCodegree_of_ne huv]
    refine Finset.card_le_card fun e he ↦ ?_
    rw [@Finset.mem_filter E _ (Classical.decPred _)] at he ⊢
    exact ⟨hsub.2.1 he.1, hsub.2.2 he.1 ▸ he.2.1, hsub.2.2 he.1 ▸ he.2.2⟩

private lemma isSubhypergraph_maxDegree_le {V E : Type*} {H' H : MultiHypergraph V E}
    (hsub : H'.IsSubhypergraph H) : H'.maxDegree ≤ H.maxDegree :=
  H'.maxDegree_le_iff.mpr fun v _ ↦ (hsub.degree_le v).trans (H.degree_le_maxDegree v)

private lemma isSubhypergraph_maxPairCodegree_le {V E : Type*} {H' H : MultiHypergraph V E}
    (hsub : H'.IsSubhypergraph H) : H'.maxPairCodegree ≤ H.maxPairCodegree :=
  H'.maxPairCodegree_le_iff.mpr fun u _ v _ ↦
    (isSubhypergraph_pairCodegree_le hsub u v).trans (H.pairCodegree_le_maxPairCodegree u v)

private lemma degree_underlying_two {V E : Type*} {H : MultiHypergraph V E} (hH : H.IsUniform 3)
    (v : V) : (H.underlying 2).degree v = 2 * H.degree v := by
  simpa using MultiHypergraph.degree_underlying_of_isUniform hH (by decide : 1 ≤ 2) v

private lemma pairCodegree_underlying_two {V E : Type*} {H : MultiHypergraph V E}
    (hH : H.IsUniform 3) (u v : V) : (H.underlying 2).pairCodegree u v = H.pairCodegree u v := by
  simpa using MultiHypergraph.pairCodegree_underlying_of_isUniform hH (by decide : 2 ≤ 2) u v

private lemma card_edges_underlying_two {V E : Type*} {H : MultiHypergraph V E}
    (hH : H.IsUniform 3) : #(H.underlying 2).edges = 3 * #H.edges := by
  simpa using MultiHypergraph.card_edges_underlying_of_isUniform hH 2

private lemma two_mul_card_edges_underlying {V E : Type*} {G : MultiHypergraph V E}
    (hG : G.IsUniform 2) : ∑ v ∈ G.verts, G.degree v = 2 * #G.edges := by
  rw [G.sum_degree_eq_sum_card_inc, Finset.sum_congr rfl fun e he ↦ hG e he, Finset.sum_const,
    smul_eq_mul, mul_comm]

private lemma card_filter_degree_gt_mul_le {V E : Type*} {G : MultiHypergraph V E}
    (hG : G.IsUniform 2) {Δ : ℝ} :
    (#(G.verts.filter fun v ↦ Δ < (G.degree v : ℝ)) : ℝ) * Δ ≤ 2 * (#G.edges : ℝ) := by
  classical
  let T := G.verts.filter fun v ↦ Δ < (G.degree v : ℝ)
  have hsum_T : (#T : ℝ) * Δ ≤ ∑ v ∈ T, (G.degree v : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv ↦ le_of_lt (Finset.mem_filter.mp hv).2
  have hsum_V : ∑ v ∈ T, (G.degree v : ℝ) ≤ ∑ v ∈ G.verts, (G.degree v : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have htot : ∑ v ∈ G.verts, (G.degree v : ℝ) = 2 * (#G.edges : ℝ) := by
    rw [← Nat.cast_sum, two_mul_card_edges_underlying hG, Nat.cast_mul, Nat.cast_ofNat]
  exact hsum_T.trans (hsum_V.trans_eq htot)

private lemma cutCard_le_maxKCut_two {V E : Type*} {G : MultiHypergraph V E} (T : Finset V) :
    G.cutCard T ≤ G.maxKCut 2 := by
  classical
  let c : V → Fin 2 := fun v ↦ if v ∈ T then 0 else 1
  have hsub : G.cutEdges T ⊆ G.kCutEdges 2 c := fun e he ↦ by
    obtain ⟨heG, ⟨u, hu, huT⟩, ⟨v, hv, hvT⟩⟩ := MultiHypergraph.mem_cutEdges_iff.mp he
    refine MultiHypergraph.mem_kCutEdges_iff.mpr ⟨heG, Fin.forall_fin_two.mpr
      ⟨⟨u, hu, by simp [c, huT]⟩, ⟨v, hv, by simp [c, hvT]⟩⟩⟩
  rw [MultiHypergraph.cutCard_def]
  exact (Finset.card_le_card hsub).trans (G.kCutCard_le_maxKCut 2 c)

private lemma surplus_two_ge_cutCard_sub {V E : Type*} {G : MultiHypergraph V E} (T : Finset V) :
    (#(G.cutEdges T) : ℝ) - (1 / 2 : ℝ) * (#G.edges : ℝ) ≤ G.surplus 2 2 := by
  rw [MultiHypergraph.surplus_def]
  have hstirl : ((Nat.stirlingSecond 2 2 : ℝ) * (Nat.factorial 2 : ℝ) / ((2 : ℕ) : ℝ) ^ 2) =
      1 / 2 := by
    simp [Nat.stirlingSecond]; norm_num
  rw [hstirl]
  have hle : (#(G.cutEdges T) : ℝ) ≤ (G.maxKCut 2 : ℝ) := by
    exact_mod_cast (G.cutCard_def T ▸ cutCard_le_maxKCut_two T)
  linarith

private lemma induce_edges_cutEdges_partition {V E : Type*} [DecidableEq V]
    {G : MultiHypergraph V E} (hG : G.IsUniform 2) (T : Finset V) :
    #(G.induce (G.verts \ T)).edges + #(G.induce T).edges + #(G.cutEdges T) = #G.edges := by
  classical
  let S := G.verts \ T
  have hunion : (G.induce S).edges ∪ (G.induce T).edges ∪ G.cutEdges T = G.edges := by
    ext e
    simp only [Finset.mem_union, MultiHypergraph.mem_induce_edges_iff,
      MultiHypergraph.mem_cutEdges_iff]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
    · by_cases hT : ∃ u ∈ G.inc e, u ∈ T
      · by_cases hnotT : ∃ v ∈ G.inc e, v ∉ T
        · exact Or.inr ⟨he, hT, hnotT⟩
        · push Not at hnotT
          exact Or.inl (Or.inr ⟨he, hnotT⟩)
      · push Not at hT
        exact Or.inl (Or.inl ⟨he, fun v hv ↦ Finset.mem_sdiff.mpr ⟨G.inc_subset_verts he hv,
          fun hvT ↦ hT v hv hvT⟩⟩)
  have hdisjST : Disjoint (G.induce S).edges (G.induce T).edges :=
    Finset.disjoint_left.mpr fun e hS hT ↦ by
      obtain ⟨heG, hincS⟩ := MultiHypergraph.mem_induce_edges_iff.mp hS
      obtain ⟨_, hincT⟩ := MultiHypergraph.mem_induce_edges_iff.mp hT
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hG e heG]; decide : 0 < #(G.inc e))
      exact (Finset.mem_sdiff.mp (hincS hv)).2 (hincT hv)
  have hdisjC : Disjoint ((G.induce S).edges ∪ (G.induce T).edges) (G.cutEdges T) :=
    Finset.disjoint_left.mpr fun e hST hC ↦ by
      obtain ⟨_, ⟨u, hu, huT⟩, ⟨v, hv, hvT⟩⟩ := MultiHypergraph.mem_cutEdges_iff.mp hC
      rcases Finset.mem_union.mp hST with hS | hT
      · exact (Finset.mem_sdiff.mp ((MultiHypergraph.mem_induce_edges_iff.mp hS).2 hu)).2 huT
      · exact hvT ((MultiHypergraph.mem_induce_edges_iff.mp hT).2 hv)
  rw [← hunion, Finset.card_union_of_disjoint hdisjC, Finset.card_union_of_disjoint hdisjST]

private lemma two_mul_card_induce_edges_le_mul_sq {V E : Type*}
    {G : MultiHypergraph V E} (hG : G.IsUniform 2) {T : Finset V} (hT : T ⊆ G.verts) {D₀ : ℕ}
    (hD : ∀ u ∈ T, ∀ v ∈ T, G.pairCodegree u v ≤ D₀) :
    2 * #(G.induce T).edges ≤ D₀ * (#T) ^ 2 := by
  classical
  set G₀ := G.induce T
  have hG₀ : G₀.IsUniform 2 := fun e he ↦ by
    rw [MultiHypergraph.induce_inc_of_mem he]
    exact hG e (MultiHypergraph.mem_induce_edges_iff.mp he).1
  have hG₀_verts : G₀.verts = T := by
    ext v; rw [MultiHypergraph.mem_induce_verts_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT h, h⟩⟩
  have hsum_real := G₀.sum_adjMatrix_eq_two_mul_card_edges hG₀
  have hle_real : ∑ u : G₀.verts, ∑ v : G₀.verts, G₀.adjMatrix u v ≤
      (D₀ : ℝ) * ((#T : ℝ) ^ 2) := by
    have hpt : ∀ u v : G₀.verts, G₀.adjMatrix u v ≤ (D₀ : ℝ) := fun u v ↦ by
      rw [G₀.adjMatrix_apply]
      have huT : u.1 ∈ T := hG₀_verts ▸ u.2
      have hvT : v.1 ∈ T := hG₀_verts ▸ v.2
      exact_mod_cast (isSubhypergraph_pairCodegree_le (G.isSubhypergraph_induce T) u.1 v.1).trans
        (hD u.1 huT v.1 hvT)
    refine (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hG₀_verts, nsmul_eq_mul]
    ring
  have hfinal : (2 : ℝ) * (#G₀.edges : ℝ) ≤ (D₀ : ℝ) * (#T : ℝ) ^ 2 := hsum_real ▸ hle_real
  exact_mod_cast hfinal

private lemma two_mul_card_underlying_induce_edges_le {V E : Type*} [DecidableEq V]
    {H : MultiHypergraph V E} (hH : H.IsUniform 3) (T : Finset V) :
    let G := H.underlying 2
    let S := G.verts \ T
    2 * #(G.induce S).edges ≤ 6 * #(H.induce S).edges + #(G.cutEdges T) := by
  classical
  intro G S
  let E₂ : Finset E := H.edges.filter fun e ↦ #(H.inc e ∩ S) = 2
  have hsplit : (G.induce S).edges =
      ((G.induce S).edges.filter fun p ↦ p.1 ∈ (H.induce S).edges) ∪
        ((G.induce S).edges.filter fun p ↦ p.1 ∈ E₂) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have hp' := MultiHypergraph.mem_induce_edges_iff.mp hp
    have hpG := MultiHypergraph.mem_underlying_edges_iff.mp hp'.1
    rw [MultiHypergraph.underlying_inc_of_mem hp'.1] at hp'
    have h2_le : 2 ≤ #(H.inc p.1 ∩ S) :=
      hpG.2.2 ▸ Finset.card_le_card (Finset.subset_inter hpG.2.1 hp'.2)
    have hle_3 : #(H.inc p.1 ∩ S) ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (hH p.1 hpG.1)
    rcases Nat.lt_or_eq_of_le hle_3 with hlt | h3
    · exact Or.inr ⟨hp, Finset.mem_filter.mpr ⟨hpG.1, by omega⟩⟩
    · refine Or.inl ⟨hp, MultiHypergraph.mem_induce_edges_iff.mpr ⟨hpG.1, fun v hv ↦ ?_⟩⟩
      have heq : H.inc p.1 ∩ S = H.inc p.1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, hH p.1 hpG.1])
      exact (Finset.mem_inter.mp (heq ▸ hv)).2
  have hcase3 : #((G.induce S).edges.filter fun p ↦ p.1 ∈ (H.induce S).edges) ≤
      3 * #(H.induce S).edges := by
    let F (e : E) : Finset (E × Finset V) :=
      ((H.inc e).powersetCard 2).map ⟨fun f ↦ (e, f), fun _ _ h ↦ (Prod.mk.inj h).2⟩
    have hsub : ((G.induce S).edges.filter fun p ↦ p.1 ∈ (H.induce S).edges) ⊆
        (H.induce S).edges.biUnion F := fun p hp ↦ by
      obtain ⟨hp_ind, he_ind⟩ := Finset.mem_filter.mp hp
      have hpG := MultiHypergraph.mem_underlying_edges_iff.mp
        (MultiHypergraph.mem_induce_edges_iff.mp hp_ind).1
      exact Finset.mem_biUnion.mpr ⟨p.1, he_ind, Finset.mem_map.mpr
        ⟨p.2, Finset.mem_powersetCard.mpr ⟨hpG.2.1, hpG.2.2⟩, rfl⟩⟩
    have hcard_F : ∀ e ∈ (H.induce S).edges, #(F e) = 3 := fun e he ↦ by
      rw [Finset.card_map, Finset.card_powersetCard,
        hH e (MultiHypergraph.mem_induce_edges_iff.mp he).1]
      decide
    calc #((G.induce S).edges.filter fun p ↦ p.1 ∈ (H.induce S).edges)
        ≤ #((H.induce S).edges.biUnion F) := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ (H.induce S).edges, #(F e) := Finset.card_biUnion_le
      _ = ∑ _ ∈ (H.induce S).edges, 3 := Finset.sum_congr rfl hcard_F
      _ = 3 * #(H.induce S).edges := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcase2 : #((G.induce S).edges.filter fun p ↦ p.1 ∈ E₂) ≤ #E₂ := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ (Finset.mem_filter.mp hp).2) ?_
    intro p₁ h₁ p₂ h₂ heq
    have hp₁' := MultiHypergraph.mem_induce_edges_iff.mp (Finset.mem_filter.mp h₁).1
    have hp₂' := MultiHypergraph.mem_induce_edges_iff.mp (Finset.mem_filter.mp h₂).1
    have hp₁G := MultiHypergraph.mem_underlying_edges_iff.mp hp₁'.1
    have hp₂G := MultiHypergraph.mem_underlying_edges_iff.mp hp₂'.1
    rw [MultiHypergraph.underlying_inc_of_mem hp₁'.1] at hp₁'
    rw [MultiHypergraph.underlying_inc_of_mem hp₂'.1] at hp₂'
    have hE₂₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).2).2
    have hE₂₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).2).2
    have hs₁ : p₁.2 = H.inc p₁.1 ∩ S := Finset.eq_of_subset_of_card_le
      (Finset.subset_inter hp₁G.2.1 hp₁'.2) (by rw [hp₁G.2.2, hE₂₁])
    have hs₂ : p₂.2 = H.inc p₂.1 ∩ S := Finset.eq_of_subset_of_card_le
      (Finset.subset_inter hp₂G.2.1 hp₂'.2) (by rw [hp₂G.2.2, hE₂₂])
    exact Prod.ext heq (hs₁.trans (heq ▸ hs₂.symm))
  have hE₂_cut : 2 * #E₂ ≤ #(G.cutEdges T) := by
    let C (e : E) : Finset (E × Finset V) := (G.cutEdges T).filter fun p ↦ p.1 = e
    have hC_sub : E₂.biUnion C ⊆ G.cutEdges T := by
      intro p hp
      obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp').1
    have hC_disj : (E₂ : Set E).PairwiseDisjoint C := fun e₁ _ e₂ _ hne ↦
      Finset.disjoint_left.mpr fun p h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hC_two : ∀ e ∈ E₂, 2 ≤ #(C e) := fun e he ↦ by
      obtain ⟨heH, hcard2⟩ := Finset.mem_filter.mp he
      have hdiff_card : #(H.inc e \ S) = 1 := by
        have hsd := Finset.card_sdiff_add_card_inter (H.inc e) S
        rw [hH e heH, hcard2] at hsd
        omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff_card
      have hw_mem := Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)
      have hwT : w ∈ T := by_contra fun hnT ↦
        hw_mem.2 (Finset.mem_sdiff.mpr ⟨H.inc_subset_verts heH hw_mem.1, hnT⟩)
      obtain ⟨u₁, u₂, hu12, hS_eq⟩ := Finset.card_eq_two.mp hcard2
      have hu₁ := Finset.mem_inter.mp (hS_eq ▸ Finset.mem_insert_self u₁ {u₂})
      have hu₂ :=
        Finset.mem_inter.mp (hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hu₁w : u₁ ≠ w := fun h ↦ hw_mem.2 (h ▸ hu₁.2)
      have hu₂w : u₂ ≠ w := fun h ↦ hw_mem.2 (h ▸ hu₂.2)
      have hp_ne : (e, ({u₁, w} : Finset V)) ≠ (e, ({u₂, w} : Finset V)) := fun h ↦ by
        have hset := (Prod.mk.inj h).2
        have hmem : u₁ ∈ ({u₂, w} : Finset V) := hset ▸ Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with h12 | h1w
        · exact hu12 h12
        · exact hu₁w (Finset.mem_singleton.mp h1w)
      have hmemC : ∀ u, u ∈ H.inc e → u ∈ S → (e, ({u, w} : Finset V)) ∈ C e := fun u hu huS ↦ by
        have huw : u ≠ w := fun h ↦ hw_mem.2 (h ▸ huS)
        have hep : (e, ({u, w} : Finset V)) ∈ G.edges :=
          MultiHypergraph.mem_underlying_edges_iff.mpr
            ⟨heH, Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hw_mem.1⟩,
              Finset.card_pair huw⟩
        have hcut : (e, ({u, w} : Finset V)) ∈ G.cutEdges T :=
          MultiHypergraph.mem_cutEdges_iff.mpr ⟨hep,
            ⟨w, by rw [MultiHypergraph.underlying_inc_of_mem hep]; simp, hwT⟩,
            ⟨u, by rw [MultiHypergraph.underlying_inc_of_mem hep]; simp,
              (Finset.mem_sdiff.mp huS).2⟩⟩
        exact Finset.mem_filter.mpr ⟨hcut, rfl⟩
      exact (Finset.card_pair hp_ne).symm.trans_le (Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨hmemC u₁ hu₁.1 hu₁.2,
          Finset.singleton_subset_iff.mpr (hmemC u₂ hu₂.1 hu₂.2)⟩))
    calc 2 * #E₂ = ∑ _ ∈ E₂, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ E₂, #(C e) := Finset.sum_le_sum hC_two
      _ = #(E₂.biUnion C) := (Finset.card_biUnion hC_disj).symm
      _ ≤ #(G.cutEdges T) := Finset.card_le_card hC_sub
  have hle_union := Finset.card_union_le
    ((G.induce S).edges.filter fun p ↦ p.1 ∈ (H.induce S).edges)
    ((G.induce S).edges.filter fun p ↦ p.1 ∈ E₂)
  rw [← hsplit] at hle_union
  omega

private lemma rpow_one_fifth_ge_two {m : ℕ} (hm : 1000 ≤ m) :
    (2 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 5) := by
  have hm32 : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 32 ≤ m)
  have h2_eq : (2 : ℝ) = (32 : ℝ) ^ ((1 : ℝ) / 5) := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  exact h2_eq ▸ Real.rpow_le_rpow (by norm_num) hm32 (by norm_num)

end PartitionHelpers

section CodegreeAndLinear

/-- **Explicit `3`-uniform codegree cut-surplus bound** (`\label{thm:cut_codegree}` with
upper bound `H.maxPairCodegree ≤ D₀`). -/
theorem surplus_three_ge_rpow_three_fourths_div_codeg_explicit {V E : Type*}
    {H : MultiHypergraph V E} {D₀ : ℕ} (hH : H.IsUniform 3) (hm : 2 ≤ #H.edges)
    (hD : H.maxPairCodegree ≤ D₀) :
    (1 / 5000000000 : ℝ) * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
        ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) ≤ H.surplus 3 3 := by
  classical
  set m := #H.edges
  have hm_pos : 1 ≤ m := by omega
  have hD_pos_nat : 1 ≤ D₀ := (one_le_maxPairCodegree_of_edges_pos hH hm_pos).trans hD
  have hD_ge1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD_pos_nat
  have hD_pos : (0 : ℝ) < (D₀ : ℝ) := by linarith
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_ge : (1 / 2 : ℝ) < Real.log (m : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hm_ge2)
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  have hD_rpow : (1 : ℝ) ≤ (D₀ : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow hD_ge1 (by norm_num)
  have hsmall : (1 / 128 : ℝ) ≤ H.surplus 3 3 := surplus_three_pos_of_edges_pos hH hm_pos
  by_cases hm1000 : m < 1000
  · have hm_le : (m : ℝ) ^ ((3 : ℝ) / 4) ≤ (m : ℝ) :=
      Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    have hden_ge : (1 / 4 : ℝ) ≤ (D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2 := by
      nlinarith [sq_pos_of_pos hlog_pos]
    have hfrac_le : (m : ℝ) ^ ((3 : ℝ) / 4) /
        ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2) ≤ 4000 := by
      rw [div_le_iff₀ (by positivity)]
      have hm_lt : (m : ℝ) < 1000 := by exact_mod_cast hm1000
      linarith
    linarith
  have hm_1000 : 1000 ≤ m := by omega
  set G := H.underlying 2
  have hG : G.IsUniform 2 := H.isUniform_underlying 2
  have hG_edges : #G.edges = 3 * m := card_edges_underlying_two hH
  let Δ : ℝ := 100 * Real.sqrt ((D₀ : ℝ) * (m : ℝ))
  have hΔ_pos : 0 < Δ := by positivity
  let T : Finset V := G.verts.filter fun v ↦ Δ < (G.degree v : ℝ)
  let S : Finset V := G.verts \ T
  have hT_sub : T ⊆ G.verts := Finset.filter_subset _ _
  have hT_card : (#T : ℝ) * Δ ≤ 6 * (m : ℝ) := by
    have h1 := card_filter_degree_gt_mul_le (Δ := Δ) hG
    rw [hG_edges, Nat.cast_mul, Nat.cast_ofNat] at h1
    linarith
  have hT_bound : (#T : ℝ) ≤ (6 / 100 : ℝ) * Real.sqrt ((m : ℝ) / (D₀ : ℝ)) := by
    have h1 : (#T : ℝ) * (100 * Real.sqrt ((D₀ : ℝ) * (m : ℝ))) ≤ 6 * (m : ℝ) := hT_card
    have hsq : Real.sqrt ((m : ℝ) / (D₀ : ℝ)) * Real.sqrt ((D₀ : ℝ) * (m : ℝ)) = (m : ℝ) := by
      rw [Real.sqrt_div (by positivity), div_mul_eq_mul_div,
        Real.sqrt_mul (by positivity) (m : ℝ),
        show Real.sqrt (m : ℝ) * (Real.sqrt (D₀ : ℝ) * Real.sqrt (m : ℝ)) =
          Real.sqrt (D₀ : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) by ring,
        Real.mul_self_sqrt (by positivity), mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr hD_pos)]
    have hmul : (#T : ℝ) * (100 * Real.sqrt ((D₀ : ℝ) * (m : ℝ))) ≤
        ((6 / 100 : ℝ) * Real.sqrt ((m : ℝ) / (D₀ : ℝ))) *
          (100 * Real.sqrt ((D₀ : ℝ) * (m : ℝ))) := by
      calc (#T : ℝ) * (100 * Real.sqrt ((D₀ : ℝ) * (m : ℝ)))
          ≤ 6 * (m : ℝ) := h1
        _ = 6 * (Real.sqrt ((m : ℝ) / (D₀ : ℝ)) * Real.sqrt ((D₀ : ℝ) * (m : ℝ))) := by rw [hsq]
        _ = _ := by ring
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hGT_nat : 2 * #(G.induce T).edges ≤ D₀ * (#T) ^ 2 :=
    two_mul_card_induce_edges_le_mul_sq hG hT_sub fun u _ v _ ↦ by
      rw [pairCodegree_underlying_two hH u v]
      exact (H.pairCodegree_le_maxPairCodegree u v).trans hD
  have hGT_real : (#(G.induce T).edges : ℝ) ≤ (18 / 10000 : ℝ) * (m : ℝ) := by
    have h1 : (2 : ℝ) * (#(G.induce T).edges : ℝ) ≤ (D₀ : ℝ) * (#T : ℝ) ^ 2 := by
      exact_mod_cast hGT_nat
    have h2 : (D₀ : ℝ) * (#T : ℝ) ^ 2 ≤
        (D₀ : ℝ) * ((6 / 100 : ℝ) * Real.sqrt ((m : ℝ) / (D₀ : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) #T]) hT_bound) hD_pos.le
    have h3 : (D₀ : ℝ) * ((6 / 100 : ℝ) * Real.sqrt ((m : ℝ) / (D₀ : ℝ))) ^ 2 =
        (36 / 10000 : ℝ) * (m : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hD_pos.ne']; ring
    linarith
  by_cases hcut : (8 / 5 : ℝ) * (m : ℝ) ≤ (#(G.cutEdges T) : ℝ)
  · have hG_surp : (1 / 10 : ℝ) * (m : ℝ) ≤ G.surplus 2 2 := by
      have hs := surplus_two_ge_cutCard_sub (G := G) T
      rw [hG_edges, Nat.cast_mul, Nat.cast_ofNat] at hs
      linarith
    have hH_surp : G.surplus 2 2 ≤ 12 * H.surplus 3 3 := by
      have h := surplus_underlying_le_four_mul_r_mul_surplus (H := H) (r := 3) le_rfl hH
      norm_num at h
      exact h
    have hm_rpow : (m : ℝ) ^ ((3 : ℝ) / 4) ≤ (m : ℝ) :=
      Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    have hfrac : (m : ℝ) ^ ((3 : ℝ) / 4) /
        ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2) ≤ 4 * (m : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hden : (1 / 4 : ℝ) ≤ (D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2 := by
        nlinarith [sq_pos_of_pos hlog_pos]
      nlinarith
    linarith
  push Not at hcut
  have hpart := induce_edges_cutEdges_partition hG T
  have hGS_ge : (139 / 100 : ℝ) * (m : ℝ) ≤ (#(G.induce S).edges : ℝ) := by
    have hpart_r : (#(G.induce S).edges : ℝ) + (#(G.induce T).edges : ℝ) +
        (#(G.cutEdges T) : ℝ) = 3 * (m : ℝ) := by
      exact_mod_cast hpart.trans hG_edges
    linarith
  have hHS_rel := two_mul_card_underlying_induce_edges_le hH T
  have hHS_ge : (1 / 6 : ℝ) * (m : ℝ) ≤ (#(H.induce S).edges : ℝ) := by
    have hHS_r : (2 : ℝ) * (#(G.induce S).edges : ℝ) ≤
        6 * (#(H.induce S).edges : ℝ) + (#(G.cutEdges T) : ℝ) := by
      exact_mod_cast hHS_rel
    linarith
  have hm_S2 : 2 ≤ #(H.induce S).edges := by
    have hm_r : (2 : ℝ) ≤ (#(H.induce S).edges : ℝ) := by
      have : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_1000
      linarith
    exact Nat.cast_le.mp hm_r
  let Δ₀ : ℕ := Nat.floor Δ
  have hΔ₀_le : (Δ₀ : ℝ) ≤ Δ := Nat.floor_le hΔ_pos.le
  have hΔ_ind : (H.induce S).maxDegree ≤ Δ₀ := by
    rw [MultiHypergraph.maxDegree_le_iff]
    intro v hv
    have hvS : v ∈ S := (MultiHypergraph.mem_induce_verts_iff.mp hv).2
    have hvG : v ∈ G.verts := (Finset.mem_sdiff.mp hvS).1
    have hnotT : v ∉ T := (Finset.mem_sdiff.mp hvS).2
    have hGdeg : (G.degree v : ℝ) ≤ Δ := by
      by_contra hlt
      exact hnotT (Finset.mem_filter.mpr ⟨hvG, not_le.mp hlt⟩)
    have hHdeg : (H.induce S).degree v ≤ G.degree v :=
      ((H.isSubhypergraph_induce S).degree_le v).trans
        (by rw [degree_underlying_two hH v]; omega)
    exact Nat.le_floor ((Nat.cast_le.mpr hHdeg).trans hGdeg)
  have hD_ind : (H.induce S).maxPairCodegree ≤ D₀ :=
    (isSubhypergraph_maxPairCodegree_le (H.isSubhypergraph_induce S)).trans hD
  have hmain := surplus_three_ge_div_sqrt_deg_codeg_of_induce_explicit S hH hm_S2 hΔ_ind hD_ind
  have hm_S_le : #(H.induce S).edges ≤ m := Finset.card_le_card fun e he ↦
    (MultiHypergraph.mem_induce_edges_iff.mp he).1
  have hlog_S : Real.log (#(H.induce S).edges : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < #(H.induce S).edges))
      (by exact_mod_cast hm_S_le)
  have hlog_S_pos : 0 < Real.log (#(H.induce S).edges : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < #(H.induce S).edges))
  have hsqrt_le : Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) ≤
      10 * ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4)) := by
    have h1 : Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) ≤ Real.sqrt (Δ * (D₀ : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hΔ₀_le hD_pos.le)
    refine h1.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have hD34 : (D₀ : ℝ) ^ ((3 : ℝ) / 4) * (D₀ : ℝ) ^ ((3 : ℝ) / 4) =
        (D₀ : ℝ) * Real.sqrt (D₀ : ℝ) := by
      rw [← Real.rpow_add hD_pos, show (3 : ℝ) / 4 + 3 / 4 = 1 + 1 / 2 by norm_num,
        Real.rpow_add hD_pos, Real.rpow_one, Real.sqrt_eq_rpow]
    have hm14 : (m : ℝ) ^ ((1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (m : ℝ) := by
      rw [← Real.rpow_add hm_pos_r, show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    have hmul_sq : Δ * (D₀ : ℝ) =
        (10 * ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4))) ^ 2 := by
      dsimp only [Δ]
      rw [Real.sqrt_mul hD_pos.le (m : ℝ),
        show 100 * (Real.sqrt (D₀ : ℝ) * Real.sqrt (m : ℝ)) * (D₀ : ℝ) =
          100 * ((D₀ : ℝ) * Real.sqrt (D₀ : ℝ)) * Real.sqrt (m : ℝ) by ring,
        ← hD34, ← hm14]
      ring
    exact hmul_sq.le
  have hm_S_pos : 0 < Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) := by
    have h1 : 1 ≤ Δ₀ := by
      have h100 : (100 : ℝ) ≤ Δ := by
        have : (1 : ℝ) ≤ (D₀ : ℝ) * (m : ℝ) := by nlinarith
        calc (100 : ℝ) = 100 * Real.sqrt 1 := by simp
          _ ≤ 100 * Real.sqrt ((D₀ : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt this) (by norm_num)
      exact Nat.le_floor (by norm_num; linarith)
    positivity
  have hm14_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hm_pos_r _
  have hm14_ne : (m : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := hm14_pos.ne'
  have hden_le : Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (#(H.induce S).edges : ℝ)) ^ 2 ≤
      10 * ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (m : ℝ)) ^ 2 :=
    mul_le_mul hsqrt_le (sq_le_sq' (by linarith) hlog_S) (sq_nonneg _) (by positivity)
  have hfrac_ge : ((1 / 6 : ℝ) * (m : ℝ)) /
        (10 * ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (m : ℝ)) ^ 2) ≤
      (#(H.induce S).edges : ℝ) /
        (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (#(H.induce S).edges : ℝ)) ^ 2) :=
    div_le_div₀ (by positivity) hHS_ge (by positivity) hden_le
  have hm_split : (m : ℝ) = (m : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hm_pos_r]; norm_num
  have hfrac_eq : (m : ℝ) ^ ((3 : ℝ) / 4) /
        ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2) =
      (m : ℝ) /
        ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2) := by
    calc (m : ℝ) ^ ((3 : ℝ) / 4) / ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2)
        = ((m : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4)) /
            ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2) := by
          field_simp [hm14_ne]
      _ = _ := by rw [← hm_split]
  have halg : (1 / 5000000000 : ℝ) * ((m : ℝ) ^ ((3 : ℝ) / 4) /
        ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2)) ≤
      (1 / 50000000 : ℝ) * (((1 / 6 : ℝ) * (m : ℝ)) /
        (10 * ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4)) * (Real.log (m : ℝ)) ^ 2)) := by
    rw [hfrac_eq]
    have hdiv_nn : 0 ≤ (m : ℝ) /
        ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2) :=
      div_nonneg hm_pos_r.le
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hD_pos.le _) hm14_pos.le) (sq_nonneg _))
    calc (1 / 5000000000 : ℝ) * ((m : ℝ) /
          ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2))
        ≤ (1 / 3000000000 : ℝ) * ((m : ℝ) /
            ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) * (Real.log (m : ℝ)) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hdiv_nn
      _ = _ := by ring
  exact halg.trans ((mul_le_mul_of_nonneg_left hfrac_ge (by norm_num)).trans hmain)

/-- **Codegree-parameterized `3`-uniform `3`-cut surplus theorem**:
every `3`-uniform multi-hypergraph `H` with `m ≥ 2` edges and maximum pair codegree `D` satisfies
`c * m ^ (3 / 4) / (D ^ (3 / 4) * (Real.log m) ^ 2) ≤ H.surplus 3 3`. -/
theorem exists_const_surplus_three_ge_rpow_three_fourths_div_codeg :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E : Type*} (H : MultiHypergraph V E), H.IsUniform 3 → 2 ≤ #H.edges →
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
          ((H.maxPairCodegree : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) ≤
          H.surplus 3 3 :=
  ⟨1 / 5000000000, by norm_num, fun H hH hm ↦
    surplus_three_ge_rpow_three_fourths_div_codeg_explicit hH hm le_rfl⟩

/-- Upper-bound codegree form of `\label{thm:cut_codegree}` (`H.maxPairCodegree ≤ D₀`). -/
theorem exists_const_surplus_three_ge_rpow_three_fourths_div_codeg_le :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E : Type*} (H : MultiHypergraph V E) {D₀ : ℕ}, H.IsUniform 3 → 2 ≤ #H.edges →
        H.maxPairCodegree ≤ D₀ →
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
          ((D₀ : ℝ) ^ ((3 : ℝ) / 4) * (Real.log (#H.edges : ℝ)) ^ 2)) ≤ H.surplus 3 3 :=
  ⟨1 / 5000000000, by norm_num, fun H _ hH hm hD ↦
    surplus_three_ge_rpow_three_fourths_div_codeg_explicit hH hm hD⟩

/-- **Linear `3`-uniform `3`-cut surplus theorem** (`\label{thm:main_cut_linear}` on
`MultiHypergraph`): every `3`-uniform `H` with `H.maxPairCodegree ≤ 1` and `m ≥ 2` edges
satisfies `c * m ^ (3 / 4) / (Real.log m) ^ 2 ≤ H.surplus 3 3`. -/
theorem exists_const_surplus_three_ge_rpow_three_fourths_div_log_sq_of_linear :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E : Type*} (H : MultiHypergraph V E), H.IsUniform 3 → 2 ≤ #H.edges →
        H.maxPairCodegree ≤ 1 →
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
          H.surplus 3 3 := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_three_ge_rpow_three_fourths_div_codeg_le
  refine ⟨c, hc, fun H hH hm hlin ↦ ?_⟩
  simpa using hbound H hH hm hlin

/-- Explicit `3`-cut edge count form of `\label{thm:main_cut_linear}` on `MultiHypergraph`. -/
theorem exists_kCutCard_three_ge_of_linear :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E : Type*} (H : MultiHypergraph V E), H.IsUniform 3 → 2 ≤ #H.edges →
        H.maxPairCodegree ≤ 1 →
        ∃ col : V → Fin 3,
          (2 / 9 : ℝ) * (#H.edges : ℝ) +
              c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
            (H.kCutCard 3 col : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_three_ge_rpow_three_fourths_div_log_sq_of_linear
  refine ⟨c, hc, fun H hH hm hlin ↦ ?_⟩
  obtain ⟨col, hcol⟩ := H.exists_kCutCard_eq_maxKCut (k := 3) (by decide)
  have hb := hbound H hH hm hlin
  rw [MultiHypergraph.surplus_def] at hb
  have hstirl : ((Nat.stirlingSecond 3 3 : ℝ) * (Nat.factorial 3 : ℝ) / ((3 : ℕ) : ℝ) ^ 3) =
      2 / 9 := by simp [Nat.stirlingSecond]; norm_num
  rw [hstirl, ← hcol] at hb
  exact ⟨col, by linarith⟩

/-- **Linear `3`-uniform `3`-cut surplus theorem** on
`TauCeti.UniformHypergraph 3 V`. -/
theorem uniformHypergraph_surplus_three_linear :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} (H : TauCeti.UniformHypergraph 3 V), H.IsLinear → 2 ≤ #H.edges →
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus 3 := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_three_ge_rpow_three_fourths_div_log_sq_of_linear
  refine ⟨c, hc, fun H hlin hm ↦ ?_⟩
  have hb := hbound H.toMultiHypergraph H.isUniform_toMultiHypergraph
    (by simpa [H.toMultiHypergraph_edges] using hm)
    (H.isLinear_iff_maxPairCodegree_le_one.mp hlin)
  simpa [H.toMultiHypergraph_edges, H.surplus_def] using hb

/-- **Theorem 1.2 on `TauCeti.UniformHypergraph 3 V`**:
every linear `3`-uniform hypergraph with `m ≥ 2` edges admits a `3`-cut of size at least
`(2 / 9) * m + c * m ^ (3 / 4) / (Real.log m) ^ 2`. -/
theorem uniformHypergraph_kCutCard_three_linear :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} (H : TauCeti.UniformHypergraph 3 V), H.IsLinear → 2 ≤ #H.edges →
        ∃ col : V → Fin 3,
          (2 / 9 : ℝ) * (#H.edges : ℝ) +
              c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
            (H.kCutCard 3 col : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_kCutCard_three_ge_of_linear
  refine ⟨c, hc, fun H hlin hm ↦ ?_⟩
  obtain ⟨col, hcol⟩ := hbound H.toMultiHypergraph H.isUniform_toMultiHypergraph
    (by simpa [H.toMultiHypergraph_edges] using hm)
    (H.isLinear_iff_maxPairCodegree_le_one.mp hlin)
  exact ⟨col, by simpa [H.toMultiHypergraph_edges, H.kCutCard_def] using hcol⟩

end CodegreeAndLinear

section GeneralThreeCut

/-- **Explicit general `3`-uniform `3`-cut surplus theorem** (`\label{thm:main_cut}` with explicit
constant `1 / 300000000`). -/
theorem surplus_three_ge_rpow_three_fifths_div_log_sq_explicit {V E : Type*}
    {H : MultiHypergraph V E} (hH : H.IsUniform 3) (hm : 2 ≤ #H.edges) :
    (1 / 300000000 : ℝ) * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
      H.surplus 3 3 := by
  classical
  set m := #H.edges
  have hm_pos : 1 ≤ m := by omega
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by linarith
  have hlog_ge : (1 / 2 : ℝ) < Real.log (m : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log (by norm_num) hm_ge2)
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  have hsmall : (1 / 128 : ℝ) ≤ H.surplus 3 3 := surplus_three_pos_of_edges_pos hH hm_pos
  by_cases hm1000 : m < 1000
  · have hm_le : (m : ℝ) ^ ((3 : ℝ) / 5) ≤ (m : ℝ) :=
      Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    have hfrac_le : (m : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (m : ℝ)) ^ 2 ≤ 4000 := by
      rw [div_le_iff₀ (sq_pos_of_pos hlog_pos)]
      have hm_lt : (m : ℝ) < 1000 := by exact_mod_cast hm1000
      nlinarith [sq_pos_of_pos hlog_pos]
    linarith
  have hm_1000 : 1000 ≤ m := by omega
  set G := H.underlying 2
  have hG : G.IsUniform 2 := H.isUniform_underlying 2
  have hG_edges : #G.edges = 3 * m := card_edges_underlying_two hH
  have hG_le_H : G.surplus 2 2 ≤ 12 * H.surplus 3 3 := by
    have h := surplus_underlying_le_four_mul_r_mul_surplus (H := H) (r := 3) le_rfl hH
    norm_num at h
    exact h
  by_cases hG_big : (1 / 140 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 5) ≤ G.surplus 2 2
  · have hH_ge : (1 / 1680 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 5) ≤ H.surplus 3 3 := by linarith
    have hm35_nn : 0 ≤ (m : ℝ) ^ ((3 : ℝ) / 5) := Real.rpow_nonneg hm_pos_r.le _
    have hlog_sq : (1 / 4 : ℝ) ≤ (Real.log (m : ℝ)) ^ 2 := by nlinarith
    have hfrac : (m : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (m : ℝ)) ^ 2 ≤
        4 * (m : ℝ) ^ ((3 : ℝ) / 5) := by
      rw [div_le_iff₀ (sq_pos_of_pos hlog_pos)]
      nlinarith
    linarith
  have hG_lt : G.surplus 2 2 < (1 / 140 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 5) := not_le.mp hG_big
  let D : ℝ := (m : ℝ) ^ ((1 : ℝ) / 5)
  have hD_ge2 : (2 : ℝ) ≤ D := rpow_one_fifth_ge_two hm_1000
  have hD_pos : 0 < D := by linarith
  let cand : Finset (Finset V) :=
    (G.verts.powersetCard 2).filter fun e ↦ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → D ≤ (G.pairCodegree u v : ℝ)
  let matchings : Finset (Finset (Finset V)) :=
    cand.powerset.filter fun M ↦ (M : Set (Finset V)).PairwiseDisjoint id
  have hempty : (∅ : Finset (Finset V)) ∈ matchings :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image matchings Finset.card ⟨∅, hempty⟩
  obtain ⟨hM_sub_pow, hM_disj⟩ := Finset.mem_filter.mp hM_mem
  have hM_sub : M ⊆ cand := Finset.mem_powerset.mp hM_sub_pow
  let S : Finset V := M.biUnion id
  have hS_sub : S ⊆ G.verts := fun v hv ↦ by
    obtain ⟨e, heM, hve⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hM_sub heM)).1).1 hve
  have hS_card : #S = 2 * #M := by
    rw [Finset.card_biUnion hM_disj]
    have h2 : ∀ e ∈ M, #e = 2 := fun e he ↦
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hM_sub he)).1).2
    rw [show ∑ e ∈ M, #(id e) = ∑ _ ∈ M, 2 from Finset.sum_congr rfl fun e he ↦ h2 e he,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hM_surp : (#S : ℝ) * D / 4 ≤ G.surplus 2 2 := by
    have hsum_ind := surplus_sum_induce_le hG M id hM_disj fun e he ↦
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (hM_sub he)).1).1
    have heach : ∀ e ∈ M, D / 2 ≤ (G.induce e).surplus 2 2 := fun e he ↦ by
      have he_c := Finset.mem_filter.mp (hM_sub he)
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he_c.1).2
      have hDab : D ≤ (G.pairCodegree a b : ℝ) := he_c.2 a (by simp) b (by simp) hab
      have hGe_unif : (G.induce {a, b}).IsUniform 2 := fun p hp ↦ by
        rw [MultiHypergraph.induce_inc_of_mem hp]
        exact hG p (MultiHypergraph.mem_induce_edges_iff.mp hp).1
      have hcut_eq : (G.induce {a, b}).kCutCard 2 (fun v ↦ if v = a then 0 else 1) =
          #(G.induce {a, b}).edges := by
        refine le_antisymm ((G.induce {a, b}).kCutCard_le_card_edges 2 _) ?_
        rw [MultiHypergraph.kCutCard_def]
        refine Finset.card_le_card fun p hp ↦ ?_
        have hp' := MultiHypergraph.mem_induce_edges_iff.mp hp
        refine MultiHypergraph.mem_kCutEdges_iff.mpr ⟨hp, ?_⟩
        rw [MultiHypergraph.induce_inc_of_mem hp]
        have hinc2 : #(G.inc p) = 2 := hG p hp'.1
        obtain ⟨x, y, hxy, hinc_eq⟩ := Finset.card_eq_two.mp hinc2
        have hx_mem : x ∈ ({a, b} : Finset V) := hp'.2 (hinc_eq ▸ Finset.mem_insert_self _ _)
        have hy_mem : y ∈ ({a, b} : Finset V) :=
          hp'.2 (hinc_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hpa : a ∈ G.inc p ∧ b ∈ G.inc p := by
          rw [hinc_eq]
          rcases Finset.mem_insert.mp hx_mem with hxa | hx_b <;>
            rcases Finset.mem_insert.mp hy_mem with hya | hy_b
          · exact absurd (hxa.trans hya.symm) hxy
          · rw [hxa, Finset.mem_singleton.mp hy_b]; exact ⟨by simp, by simp⟩
          · rw [hya, Finset.mem_singleton.mp hx_b]; exact ⟨by simp, by simp⟩
          · exact absurd ((Finset.mem_singleton.mp hx_b).trans
              (Finset.mem_singleton.mp hy_b).symm) hxy
        exact Fin.forall_fin_two.mpr
          ⟨⟨a, hpa.1, by simp⟩, ⟨b, hpa.2, by simp [hab.symm]⟩⟩
      have hpc_le : G.pairCodegree a b ≤ #(G.induce {a, b}).edges := by
        rw [G.pairCodegree_of_ne hab]
        refine Finset.card_le_card fun p hp ↦ ?_
        rw [@Finset.mem_filter (E × Finset V) _ (Classical.decPred _)] at hp
        exact MultiHypergraph.mem_induce_edges_iff.mpr ⟨hp.1, fun v hv ↦ by
          have h2 : #(G.inc p) = 2 := hG p hp.1
          obtain ⟨x, y, hxy, hinc_eq⟩ := Finset.card_eq_two.mp h2
          rw [hinc_eq] at hp hv
          rcases Finset.mem_insert.mp hp.2.1 with hax | hay <;>
            rcases Finset.mem_insert.mp hp.2.2 with hbx | hby
          · exact absurd (hax.trans hbx.symm) hab
          · rcases Finset.mem_insert.mp hv with rfl | hvy
            · simp [hax]
            · simp [Finset.mem_singleton.mp hvy, Finset.mem_singleton.mp hby]
          · rcases Finset.mem_insert.mp hv with rfl | hvy
            · simp [hbx]
            · simp [Finset.mem_singleton.mp hvy, Finset.mem_singleton.mp hay]
          · exact absurd ((Finset.mem_singleton.mp hay).trans
              (Finset.mem_singleton.mp hby).symm) hab⟩
      have hmax_ge : #(G.induce {a, b}).edges ≤ (G.induce {a, b}).maxKCut 2 :=
        hcut_eq ▸ (G.induce {a, b}).kCutCard_le_maxKCut 2 _
      rw [MultiHypergraph.surplus_def]
      have hstirl : ((Nat.stirlingSecond 2 2 : ℝ) * (Nat.factorial 2 : ℝ) / ((2 : ℕ) : ℝ) ^ 2) =
          1 / 2 := by simp [Nat.stirlingSecond]; norm_num
      rw [hstirl]
      have hpc_r : D ≤ (#(G.induce {a, b}).edges : ℝ) := hDab.trans (by exact_mod_cast hpc_le)
      have hmax_r : (#(G.induce {a, b}).edges : ℝ) ≤ ((G.induce {a, b}).maxKCut 2 : ℝ) := by
        exact_mod_cast hmax_ge
      linarith
    have hsum_ge : (#M : ℝ) * (D / 2) ≤ ∑ e ∈ M, (G.induce (id e)).surplus 2 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum heach
    have hS_real : (#S : ℝ) = 2 * (#M : ℝ) := by exact_mod_cast hS_card
    calc (#S : ℝ) * D / 4 = (#M : ℝ) * (D / 2) := by rw [hS_real]; ring
      _ ≤ ∑ e ∈ M, (G.induce (id e)).surplus 2 2 := hsum_ge
      _ ≤ G.surplus 2 2 := hsum_ind
  have hm35_split : (m : ℝ) ^ ((3 : ℝ) / 5) = (m : ℝ) ^ ((2 : ℝ) / 5) * D := by
    dsimp only [D]; rw [← Real.rpow_add hm_pos_r]; norm_num
  have hS_bound : (#S : ℝ) < (m : ℝ) ^ ((2 : ℝ) / 5) := by
    have h1 : (#S : ℝ) * D / 4 < (1 / 140 : ℝ) * ((m : ℝ) ^ ((2 : ℝ) / 5) * D) :=
      hm35_split ▸ hM_surp.trans_lt hG_lt
    have h2 : (#S : ℝ) * D < (m : ℝ) ^ ((2 : ℝ) / 5) * D := by
      calc (#S : ℝ) * D = 4 * ((#S : ℝ) * D / 4) := by ring
        _ < 4 * ((1 / 140 : ℝ) * ((m : ℝ) ^ ((2 : ℝ) / 5) * D)) := by linarith
        _ = (1 / 35 : ℝ) * ((m : ℝ) ^ ((2 : ℝ) / 5) * D) := by ring
        _ < 1 * ((m : ℝ) ^ ((2 : ℝ) / 5) * D) :=
          mul_lt_mul_of_pos_right (by norm_num)
            (mul_pos (Real.rpow_pos_of_pos hm_pos_r _) hD_pos)
        _ = (m : ℝ) ^ ((2 : ℝ) / 5) * D := one_mul _
    exact lt_of_mul_lt_mul_right h2 hD_pos.le
  let Δ : ℝ := (m : ℝ) ^ ((3 : ℝ) / 5)
  have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos hm_pos_r _
  let T : Finset V := G.verts.filter fun v ↦ Δ < (G.degree v : ℝ)
  have hT_card : (#T : ℝ) ≤ 6 * (m : ℝ) ^ ((2 : ℝ) / 5) := by
    have h1 := card_filter_degree_gt_mul_le (Δ := Δ) hG
    rw [hG_edges, Nat.cast_mul, Nat.cast_ofNat] at h1
    have hsplit : (m : ℝ) = (m : ℝ) ^ ((2 : ℝ) / 5) * Δ := by
      dsimp only [Δ]; rw [← Real.rpow_add hm_pos_r]; norm_num
    have h2 : (#T : ℝ) * Δ ≤ (6 * (m : ℝ) ^ ((2 : ℝ) / 5)) * Δ := by
      calc (#T : ℝ) * Δ ≤ 2 * (3 * (m : ℝ)) := h1
        _ = 6 * ((m : ℝ) ^ ((2 : ℝ) / 5) * Δ) := by rw [← hsplit]; ring
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 hΔ_pos
  let U : Finset V := S ∪ T
  have hU_sub : U ⊆ G.verts := Finset.union_subset hS_sub (Finset.filter_subset _ _)
  have hU_card : (#U : ℝ) ≤ 7 * (m : ℝ) ^ ((2 : ℝ) / 5) := by
    have hcu : (#U : ℝ) ≤ (#S : ℝ) + (#T : ℝ) := by exact_mod_cast Finset.card_union_le S T
    linarith
  have hGU_le : (#(G.induce U).edges : ℝ) ≤ (1 / 10 : ℝ) * (m : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hGU_pos_r : (0 : ℝ) < (#(G.induce U).edges : ℝ) :=
      lt_of_lt_of_le (by positivity) hlt.le
    have hm_U_pos : 0 < #(G.induce U).edges := Nat.cast_pos.mp hGU_pos_r
    have hU_verts_pos : 0 < #(G.induce U).verts := by
      obtain ⟨e, he⟩ := Finset.card_pos.mp hm_U_pos
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by
        rw [MultiHypergraph.induce_inc_of_mem he]
        rw [hG e (MultiHypergraph.mem_induce_edges_iff.mp he).1]
        decide : 0 < #((G.induce U).inc e))
      exact Finset.card_pos.mpr ⟨v, (G.induce U).inc_subset_verts he hv⟩
    have hGU_unif : (G.induce U).IsUniform 2 := fun e he ↦ by
      rw [MultiHypergraph.induce_inc_of_mem he]
      exact hG e (MultiHypergraph.mem_induce_edges_iff.mp he).1
    have hcfks := surplus_two_ge_card_edges_div_two_mul_card_verts (G.induce U) hGU_unif
    have hU_verts_eq : (G.induce U).verts = U := by
      ext v; rw [MultiHypergraph.mem_induce_verts_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hU_sub h, h⟩⟩
    rw [hU_verts_eq] at hcfks
    have hU_surp : (G.induce U).surplus 2 2 ≤ G.surplus 2 2 := surplus_induce_le hG hU_sub
    have hGU_big : (1 / 10 : ℝ) * (m : ℝ) <
        2 * (7 * (m : ℝ) ^ ((2 : ℝ) / 5)) * ((1 / 140 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 5)) := by
      calc (1 / 10 : ℝ) * (m : ℝ) < (#(G.induce U).edges : ℝ) := hlt
        _ ≤ 2 * (#U : ℝ) * (G.induce U).surplus 2 2 := hcfks
        _ ≤ 2 * (7 * (m : ℝ) ^ ((2 : ℝ) / 5)) * G.surplus 2 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hU_card (by norm_num)) hU_surp
            (MultiHypergraph.surplus_nonneg hGU_unif (by decide)) (by positivity)
        _ < 2 * (7 * (m : ℝ) ^ ((2 : ℝ) / 5)) * ((1 / 140 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 5)) :=
          mul_lt_mul_of_pos_left hG_lt (mul_pos (by norm_num) (by
            have h0 : (0 : ℝ) < (#U : ℝ) := by exact_mod_cast (hU_verts_eq ▸ hU_verts_pos)
            linarith))
    have hprod : 2 * (7 * (m : ℝ) ^ ((2 : ℝ) / 5)) * ((1 / 140 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 5)) =
        (1 / 10 : ℝ) * (m : ℝ) := by
      calc 2 * (7 * (m : ℝ) ^ ((2 : ℝ) / 5)) * ((1 / 140 : ℝ) * (m : ℝ) ^ ((3 : ℝ) / 5))
          = (1 / 10 : ℝ) * ((m : ℝ) ^ ((2 : ℝ) / 5) * (m : ℝ) ^ ((3 : ℝ) / 5)) := by ring
        _ = (1 / 10 : ℝ) * (m : ℝ) := by rw [← Real.rpow_add hm_pos_r]; norm_num
    linarith
  have hcut_lt : (#(G.cutEdges U) : ℝ) < (8 / 5 : ℝ) * (m : ℝ) := by
    by_contra hge
    push Not at hge
    have hs := surplus_two_ge_cutCard_sub (G := G) U
    rw [hG_edges, Nat.cast_mul, Nat.cast_ofNat] at hs
    have hm_ge35 : (m : ℝ) ^ ((3 : ℝ) / 5) ≤ (m : ℝ) :=
      Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
    linarith
  let W : Finset V := G.verts \ U
  have hpart := induce_edges_cutEdges_partition hG U
  have hGW_ge : (13 / 10 : ℝ) * (m : ℝ) ≤ (#(G.induce W).edges : ℝ) := by
    have hpart_r : (#(G.induce W).edges : ℝ) + (#(G.induce U).edges : ℝ) +
        (#(G.cutEdges U) : ℝ) = 3 * (m : ℝ) := by
      exact_mod_cast hpart.trans hG_edges
    linarith
  have hHW_rel := two_mul_card_underlying_induce_edges_le hH U
  have hHW_ge : (1 / 6 : ℝ) * (m : ℝ) ≤ (#(H.induce W).edges : ℝ) := by
    have hHW_r : (2 : ℝ) * (#(G.induce W).edges : ℝ) ≤
        6 * (#(H.induce W).edges : ℝ) + (#(G.cutEdges U) : ℝ) := by
      exact_mod_cast hHW_rel
    linarith
  have hm_W2 : 2 ≤ #(H.induce W).edges := by
    have hm_r : (2 : ℝ) ≤ (#(H.induce W).edges : ℝ) := by
      have : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_1000
      linarith
    exact Nat.cast_le.mp hm_r
  let Δ₀ : ℕ := Nat.floor Δ
  let D₀ : ℕ := Nat.floor D
  have hΔ_ind : (H.induce W).maxDegree ≤ Δ₀ := by
    rw [MultiHypergraph.maxDegree_le_iff]
    intro v hv
    have hvW : v ∈ W := (MultiHypergraph.mem_induce_verts_iff.mp hv).2
    have hvG : v ∈ G.verts := (Finset.mem_sdiff.mp hvW).1
    have hnotU : v ∉ U := (Finset.mem_sdiff.mp hvW).2
    have hnotT : v ∉ T := fun h ↦ hnotU (Finset.mem_union_right _ h)
    have hGdeg : (G.degree v : ℝ) ≤ Δ := by
      by_contra hlt
      exact hnotT (Finset.mem_filter.mpr ⟨hvG, not_le.mp hlt⟩)
    have hHdeg : (H.induce W).degree v ≤ G.degree v :=
      ((H.isSubhypergraph_induce W).degree_le v).trans
        (by rw [degree_underlying_two hH v]; omega)
    exact Nat.le_floor ((Nat.cast_le.mpr hHdeg).trans hGdeg)
  have hD_ind : (H.induce W).maxPairCodegree ≤ D₀ := by
    rw [MultiHypergraph.maxPairCodegree_le_iff]
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; simp
    · have huW : u ∈ W := (MultiHypergraph.mem_induce_verts_iff.mp hu).2
      have hvW : v ∈ W := (MultiHypergraph.mem_induce_verts_iff.mp hv).2
      have huG : u ∈ G.verts := (Finset.mem_sdiff.mp huW).1
      have hvG : v ∈ G.verts := (Finset.mem_sdiff.mp hvW).1
      have huS : u ∉ S := fun h ↦ (Finset.mem_sdiff.mp huW).2 (Finset.mem_union_left _ h)
      have hvS : v ∉ S := fun h ↦ (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ h)
      have hpc_lt : (G.pairCodegree u v : ℝ) < D := by
        by_contra hge
        push Not at hge
        have huv_cand : ({u, v} : Finset V) ∈ cand := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
            ⟨huG, Finset.singleton_subset_iff.mpr hvG⟩, Finset.card_pair huv⟩,
            fun a ha b hb hab ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact absurd rfl hab
              · exact hge
              · rw [G.pairCodegree_comm]; exact hge
              · exact absurd rfl hab⟩
        have huv_disj : ∀ e ∈ M, Disjoint ({u, v} : Finset V) e := fun e he ↦
          Finset.disjoint_left.mpr fun x hx hxe ↦ by
            have hxS : x ∈ S := Finset.mem_biUnion.mpr ⟨e, he, hxe⟩
            rcases Finset.mem_insert.mp hx with rfl | hx_v
            · exact huS hxS
            · exact hvS ((Finset.mem_singleton.mp hx_v) ▸ hxS)
        have hnotM : ({u, v} : Finset V) ∉ M := fun h ↦
          Finset.disjoint_left.mp (huv_disj {u, v} h) (by simp : u ∈ ({u, v} : Finset V))
            (by simp : u ∈ ({u, v} : Finset V))
        have hins_mem : insert ({u, v} : Finset V) M ∈ matchings := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset_iff.mpr ⟨huv_cand, hM_sub⟩), ?_⟩
          rw [Finset.coe_insert]
          exact hM_disj.insert fun e he _ ↦ huv_disj e he
        have hcard_lt : #M < #(insert ({u, v} : Finset V) M) := by
          rw [Finset.card_insert_of_notMem hnotM]; omega
        have hle := hM_max (insert ({u, v} : Finset V) M) hins_mem
        omega
      have hHpc : (H.induce W).pairCodegree u v ≤ G.pairCodegree u v := by
        rw [pairCodegree_underlying_two hH u v]
        exact isSubhypergraph_pairCodegree_le (H.isSubhypergraph_induce W) u v
      exact Nat.le_floor ((Nat.cast_le.mpr hHpc).trans hpc_lt.le)
  have hmain := surplus_three_ge_div_sqrt_deg_codeg_of_induce_explicit W hH hm_W2 hΔ_ind hD_ind
  have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := by
    have : 2 ≤ D₀ := Nat.le_floor (by norm_num; linarith)
    exact_mod_cast (by omega : 0 < D₀)
  have hΔ₀_pos : (0 : ℝ) < (Δ₀ : ℝ) := by
    have h2_Δ : (2 : ℝ) ≤ Δ := by
      calc (2 : ℝ) ≤ D := hD_ge2
        _ = (m : ℝ) ^ ((1 : ℝ) / 5) := rfl
        _ ≤ (m : ℝ) ^ ((3 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have : 2 ≤ Δ₀ := Nat.le_floor (by norm_num; linarith)
    exact_mod_cast (by omega : 0 < Δ₀)
  have hm25_pos : 0 < (m : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hm_pos_r _
  have hm25_ne : (m : ℝ) ^ ((2 : ℝ) / 5) ≠ 0 := hm25_pos.ne'
  have hsqrt_le : Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) ≤ (m : ℝ) ^ ((2 : ℝ) / 5) := by
    have h1 : Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) ≤ Real.sqrt (Δ * D) :=
      Real.sqrt_le_sqrt (mul_le_mul (Nat.floor_le hΔ_pos.le) (Nat.floor_le hD_pos.le)
        hD₀_pos.le hΔ_pos.le)
    have hsq : Δ * D = ((m : ℝ) ^ ((2 : ℝ) / 5)) ^ 2 := by
      dsimp only [Δ, D]
      rw [sq, ← Real.rpow_add hm_pos_r, ← Real.rpow_add hm_pos_r]
      norm_num
    exact h1.trans (Real.sqrt_le_iff.mpr ⟨by positivity, hsq.le⟩)
  have hm_W_le : #(H.induce W).edges ≤ m := Finset.card_le_card fun e he ↦
    (MultiHypergraph.mem_induce_edges_iff.mp he).1
  have hlog_W : Real.log (#(H.induce W).edges : ℝ) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < #(H.induce W).edges))
      (by exact_mod_cast hm_W_le)
  have hlog_W_pos : 0 < Real.log (#(H.induce W).edges : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < #(H.induce W).edges))
  have hden_le : Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (#(H.induce W).edges : ℝ)) ^ 2 ≤
      (m : ℝ) ^ ((2 : ℝ) / 5) * (Real.log (m : ℝ)) ^ 2 :=
    mul_le_mul hsqrt_le (sq_le_sq' (by linarith) hlog_W) (sq_nonneg _) (by positivity)
  have hfrac_ge : ((1 / 6 : ℝ) * (m : ℝ)) / ((m : ℝ) ^ ((2 : ℝ) / 5) * (Real.log (m : ℝ)) ^ 2) ≤
      (#(H.induce W).edges : ℝ) /
        (Real.sqrt ((Δ₀ : ℝ) * (D₀ : ℝ)) * (Real.log (#(H.induce W).edges : ℝ)) ^ 2) :=
    div_le_div₀ (by positivity) hHW_ge (by positivity) hden_le
  have hm_split : (m : ℝ) = (m : ℝ) ^ ((3 : ℝ) / 5) * (m : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hm_pos_r]; norm_num
  have hdiv_eq : (m : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (m : ℝ)) ^ 2 =
      (m : ℝ) / ((m : ℝ) ^ ((2 : ℝ) / 5) * (Real.log (m : ℝ)) ^ 2) := by
    calc (m : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (m : ℝ)) ^ 2
        = ((m : ℝ) ^ ((3 : ℝ) / 5) * (m : ℝ) ^ ((2 : ℝ) / 5)) /
            ((m : ℝ) ^ ((2 : ℝ) / 5) * (Real.log (m : ℝ)) ^ 2) := by
          field_simp [hm25_ne]
      _ = _ := by rw [← hm_split]
  have halg : (1 / 300000000 : ℝ) * ((m : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (m : ℝ)) ^ 2) =
      (1 / 50000000 : ℝ) * (((1 / 6 : ℝ) * (m : ℝ)) /
        ((m : ℝ) ^ ((2 : ℝ) / 5) * (Real.log (m : ℝ)) ^ 2)) := by
    rw [hdiv_eq]; ring
  exact halg ▸ (mul_le_mul_of_nonneg_left hfrac_ge (by norm_num)).trans hmain

/-- **General `3`-uniform `3`-cut surplus theorem** (`\label{thm:main_cut}` on `MultiHypergraph`):
every `3`-uniform `H` with `m ≥ 2` edges satisfies
`c * m ^ (3 / 5) / (Real.log m) ^ 2 ≤ H.surplus 3 3`. -/
theorem exists_const_surplus_three_ge_rpow_three_fifths_div_log_sq :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E : Type*} (H : MultiHypergraph V E), H.IsUniform 3 → 2 ≤ #H.edges →
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus 3 3 :=
  ⟨1 / 300000000, by norm_num, fun H hH hm ↦
    surplus_three_ge_rpow_three_fifths_div_log_sq_explicit hH hm⟩

/-- Explicit `3`-cut edge count form of `\label{thm:main_cut}` on `MultiHypergraph`. -/
theorem exists_kCutCard_three_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V E : Type*} (H : MultiHypergraph V E), H.IsUniform 3 → 2 ≤ #H.edges →
        ∃ col : V → Fin 3,
          (2 / 9 : ℝ) * (#H.edges : ℝ) +
              c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
            (H.kCutCard 3 col : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_three_ge_rpow_three_fifths_div_log_sq
  refine ⟨c, hc, fun H hH hm ↦ ?_⟩
  obtain ⟨col, hcol⟩ := H.exists_kCutCard_eq_maxKCut (k := 3) (by decide)
  have hb := hbound H hH hm
  rw [MultiHypergraph.surplus_def] at hb
  have hstirl : ((Nat.stirlingSecond 3 3 : ℝ) * (Nat.factorial 3 : ℝ) / ((3 : ℕ) : ℝ) ^ 3) =
      2 / 9 := by simp [Nat.stirlingSecond]; norm_num
  rw [hstirl, ← hcol] at hb
  exact ⟨col, by linarith⟩

/-- **General `3`-uniform `3`-cut surplus theorem** on
`TauCeti.UniformHypergraph 3 V`. -/
theorem uniformHypergraph_surplus_three_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} (H : TauCeti.UniformHypergraph 3 V), 2 ≤ #H.edges →
        c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus 3 := by
  obtain ⟨c, hc, hbound⟩ := exists_const_surplus_three_ge_rpow_three_fifths_div_log_sq
  refine ⟨c, hc, fun H hm ↦ ?_⟩
  have hb := hbound H.toMultiHypergraph H.isUniform_toMultiHypergraph
    (by simpa [H.toMultiHypergraph_edges] using hm)
  simpa [H.toMultiHypergraph_edges, H.surplus_def] using hb

/-- **Theorem 1.1 on `TauCeti.UniformHypergraph 3 V`**:
every `3`-uniform hypergraph with `m ≥ 2` edges admits a `3`-cut of size at least
`(2 / 9) * m + c * m ^ (3 / 5) / (Real.log m) ^ 2`. -/
theorem uniformHypergraph_kCutCard_three_ge :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} (H : TauCeti.UniformHypergraph 3 V), 2 ≤ #H.edges →
        ∃ col : V → Fin 3,
          (2 / 9 : ℝ) * (#H.edges : ℝ) +
              c * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) / (Real.log (#H.edges : ℝ)) ^ 2) ≤
            (H.kCutCard 3 col : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := exists_kCutCard_three_ge
  refine ⟨c, hc, fun H hm ↦ ?_⟩
  obtain ⟨col, hcol⟩ := hbound H.toMultiHypergraph H.isUniform_toMultiHypergraph
    (by simpa [H.toMultiHypergraph_edges] using hm)
  exact ⟨col, by simpa [H.toMultiHypergraph_edges, H.kCutCard_def] using hcol⟩

end GeneralThreeCut

section Witnesses

/-- **Intended-domain joint non-vacuity witness** on `K_4^{(3)}`
(`TauCeti.UniformHypergraph.complete 3 (Fin 4)`): verifies `4 ≥ 2` edges, `D = 2`, and positive
lower bounds for both `\label{thm:cut_codegree}` and `\label{thm:main_cut}`. -/
theorem exists_degreeCodegree_witness :
    let H := TauCeti.UniformHypergraph.complete 3 (Fin 4)
    2 ≤ #H.edges ∧ H.toMultiHypergraph.maxPairCodegree = 2 ∧
      0 < (1 / 5000000000 : ℝ) * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
        ((H.toMultiHypergraph.maxPairCodegree : ℝ) ^ ((3 : ℝ) / 4) *
          (Real.log (#H.edges : ℝ)) ^ 2)) ∧
      (1 / 5000000000 : ℝ) * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
        ((H.toMultiHypergraph.maxPairCodegree : ℝ) ^ ((3 : ℝ) / 4) *
          (Real.log (#H.edges : ℝ)) ^ 2)) ≤ H.surplus 3 ∧
      0 < (1 / 300000000 : ℝ) * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) /
        (Real.log (#H.edges : ℝ)) ^ 2) ∧
      (1 / 300000000 : ℝ) * ((#H.edges : ℝ) ^ ((3 : ℝ) / 5) /
        (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus 3 := by
  let H := TauCeti.UniformHypergraph.complete 3 (Fin 4)
  have hm4 : #H.edges = 4 := by
    rw [TauCeti.UniformHypergraph.card_edges_complete, Fintype.card_fin]; decide
  have hm2 : 2 ≤ #H.edges := by rw [hm4]; decide
  have hm2_multi : 2 ≤ #H.toMultiHypergraph.edges := by
    rw [TauCeti.UniformHypergraph.toMultiHypergraph_edges]; exact hm2
  have hD2 : H.toMultiHypergraph.maxPairCodegree = 2 := by
    change MultiHypergraph.completeTripleFin4.maxPairCodegree = 2
    have h4 := exists_inducedMaxCut_witness
    have hverts : MultiHypergraph.completeTripleFin4.verts = Finset.univ := by
      ext v
      change v ∈ (TauCeti.UniformHypergraph.complete 3 (Fin 4)).toMultiHypergraph.verts ↔
        v ∈ (Finset.univ : Finset (Fin 4))
      rw [TauCeti.UniformHypergraph.toMultiHypergraph_verts]
      simp only [Finset.mem_univ, iff_true, Finset.mem_biUnion, id_eq]
      refine ⟨Finset.univ.erase (v + 1), ?_, Finset.mem_erase.mpr ⟨by fin_cases v <;> decide,
        Finset.mem_univ _⟩⟩
      rw [TauCeti.UniformHypergraph.mem_edges_complete,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hind : MultiHypergraph.completeTripleFin4.induce Finset.univ =
        MultiHypergraph.completeTripleFin4 := by
      rw [← hverts, MultiHypergraph.completeTripleFin4.induce_verts_self]
    simpa [hind] using h4.2.2.2.1
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hb1 := surplus_three_ge_rpow_three_fourths_div_codeg_explicit
    H.isUniform_toMultiHypergraph hm2_multi le_rfl
  have hb2 := surplus_three_ge_rpow_three_fifths_div_log_sq_explicit
    H.isUniform_toMultiHypergraph hm2_multi
  rw [H.toMultiHypergraph_edges, ← H.surplus_def] at hb1 hb2
  refine ⟨hm2, hD2, ?_, hb1, ?_, hb2⟩
  · rw [hm4, hD2]; positivity
  · rw [hm4]; positivity

/-- **Intended-domain joint non-vacuity witness for linear `3`-graphs**: the `2`-edge linear
`3`-uniform hypergraph
`{ {0, 1, 2}, {0, 3, 4} }` on `Fin 5` is linear, has `2` edges, and satisfies both positivity and
the explicit lower bound. -/
theorem exists_linear_three_witness :
    ∃ H : TauCeti.UniformHypergraph 3 (Fin 5),
      H.IsLinear ∧ #H.edges = 2 ∧
        0 < (1 / 5000000000 : ℝ) * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
          (Real.log (#H.edges : ℝ)) ^ 2) ∧
        (1 / 5000000000 : ℝ) * ((#H.edges : ℝ) ^ ((3 : ℝ) / 4) /
          (Real.log (#H.edges : ℝ)) ^ 2) ≤ H.surplus 3 := by
  let H : TauCeti.UniformHypergraph 3 (Fin 5) :=
    { edges := {({0, 1, 2} : Finset (Fin 5)), ({0, 3, 4} : Finset (Fin 5))}
      edge_card := fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> decide }
  have hm2 : #H.edges = 2 := by decide
  have hlin : H.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff_card_inter_le_one]
    intro e₁ h₁ e₂ h₂ hne
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  have hm_multi : 2 ≤ #H.toMultiHypergraph.edges := by
    rw [H.toMultiHypergraph_edges, hm2]
  have hD_le : H.toMultiHypergraph.maxPairCodegree ≤ 1 :=
    H.isLinear_iff_maxPairCodegree_le_one.mp hlin
  have hb := surplus_three_ge_rpow_three_fourths_div_codeg_explicit
    H.isUniform_toMultiHypergraph hm_multi hD_le
  simp only [Nat.cast_one, Real.one_rpow, one_mul, H.toMultiHypergraph_edges,
    ← H.surplus_def] at hb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨H, hlin, hm2, ?_, hb⟩
  rw [hm2]
  positivity

end Witnesses

end Papers.arxiv_2410_01682
