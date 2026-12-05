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

public import Papers.arxiv_2410_01682.CutsAndUnderlying
public import Papers.arxiv_2410_01682.ColoredSampling

import Papers.arxiv_2410_01682.CFKSBasicBounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Induced Max-`3`-Cut Surplus Setup: Small-Edge Bound, Bernoulli Marginals, and Subgraphs

This module provides the small-edge base bound (`surplus_three_pos_of_edges_pos`), Bernoulli
`p = 1 / 3` marginal helpers, vertex-set choice `exists_good_Q`, and the colored `2`-multigraph
decomposition (`colorVert`, `colorMap`, `gStar`, `gZero`, `gOneStar`) supporting the proof of
`\label{lemma:main_cut}` / `\label{thm:main}` in `InducedMaxCut.lean` for Eero Räty and István
Tomon, *Large Cuts in Hypergraphs via Energy* (`arXiv:2410.01682`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_01682.surplus_three_pos_of_edges_pos`
- `Papers.arxiv_2410_01682.oneThirdProb`, `Papers.arxiv_2410_01682.prob_pair_all_ne_one`,
  `Papers.arxiv_2410_01682.prob_triple_singleton`, `Papers.arxiv_2410_01682.exists_good_Q`
- `Papers.arxiv_2410_01682.colorVert`, `Papers.arxiv_2410_01682.colorMap`,
  `Papers.arxiv_2410_01682.gStar`, `Papers.arxiv_2410_01682.gZero`,
  `Papers.arxiv_2410_01682.gOneStar`
- `Papers.arxiv_2410_01682.gZero_props`, `Papers.arxiv_2410_01682.gStar_induce_surplus_ge`,
  `Papers.arxiv_2410_01682.card_gStar_edges_eq`,
  `Papers.arxiv_2410_01682.gStar_maxKCut_le_maxKCut`

## Source correspondence

- `main.tex`, Section 5 (lines 486–534): construction of `Q`,
  `G_0`, `G_1^*`, `G^*`, degree/codegree verification, and `M + B` matrix coupling for
  `\label{lemma:main_cut}`.

## Formalization Notes

- In `main.tex` line 526, the proof states
  `\surp(\mathbf{G}^*[V]) = \surp(M + \mathbf{B})`, where `M + \mathbf{B}` is the adjacency
  matrix of `\mathbf{G}^*[V]`. Under the ordered-pair definition of matrix cut surplus (line 313)
  versus the unordered-edge definition of graph surplus (line 307), `(M + B).cutSurplus =
  2 * ((gStar H v₀ (X_in ∪ X_out)).induce V₀).surplus 2 2`, so equality fails whenever the
  surplus is positive. `gStar_induce_surplus_ge` formalizes the exact inequality
  `(1 / 2 : ℝ) * (M + sampledAdjMatrix ...).cutSurplus ≤ (gStar H v₀ (X_in ∪ X_out)).surplus 2 2`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Finset ProbabilityTheory unitInterval

namespace Papers.arxiv_2410_01682

section SmallEdgesSurplus

/-- Every `3`-uniform multi-hypergraph `H` with at least one hyperedge satisfies
`1 / 128 ≤ H.surplus 3 3`, proved via `surplus_ge_card_verts_of_no_isolated_explicit` on
`(H.underlying 2).nonIsolatedVerts` and `surplus_underlying_le_four_mul_r_mul_surplus`. -/
theorem surplus_three_pos_of_edges_pos {V E : Type*} {H : MultiHypergraph V E}
    (hH : H.IsUniform 3) (hm : 1 ≤ #H.edges) : (1 / 128 : ℝ) ≤ H.surplus 3 3 := by
  classical
  set G := H.underlying 2
  have hG : G.IsUniform 2 := H.isUniform_underlying 2
  set G' := G.induce G.nonIsolatedVerts
  have hS : ∀ p ∈ G.edges, G.inc p ⊆ G.nonIsolatedVerts :=
    fun _ hp ↦ G.inc_subset_nonIsolatedVerts hp
  have hG' : G'.IsUniform 2 := fun p hp ↦ by
    rw [G.induce_inc_eq_self_of_forall_inc_subset hS p]
    exact hG p (G.induce_edges_eq_self_of_forall_inc_subset hS ▸ hp)
  have hG'_verts : G'.verts = G.nonIsolatedVerts := by
    ext v
    rw [MultiHypergraph.mem_induce_verts_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.nonIsolatedVerts_subset_verts h, h⟩⟩
  have hNI' : G'.nonIsolatedVerts = G'.verts := by
    ext v
    refine ⟨fun hv ↦ G'.nonIsolatedVerts_subset_verts hv, fun hv ↦ ?_⟩
    rw [hG'_verts, MultiHypergraph.mem_nonIsolatedVerts_iff] at hv
    rcases hv with ⟨p, hp, hvp⟩
    rw [MultiHypergraph.mem_nonIsolatedVerts_iff]
    exact ⟨p, (G.induce_edges_eq_self_of_forall_inc_subset hS).symm ▸ hp,
      (G.induce_inc_eq_self_of_forall_inc_subset hS p).symm ▸ hvp⟩
  have hcfks := surplus_ge_card_verts_of_no_isolated_explicit (r := 2) (k := 2)
    le_rfl le_rfl le_rfl G' hG' hNI'
  norm_num at hcfks
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hm
  have hinc_sub : H.inc e₀ ⊆ G'.verts := fun v hv ↦ by
    rw [hG'_verts, MultiHypergraph.mem_nonIsolatedVerts_iff]
    obtain ⟨w, hw, hvw⟩ := Finset.exists_mem_ne (by rw [hH e₀ he₀]; decide : 1 < #(H.inc e₀)) v
    have hmem : (e₀, ({v, w} : Finset V)) ∈ G.edges :=
      MultiHypergraph.mem_underlying_edges_iff.mpr
        ⟨he₀, Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hw⟩,
          Finset.card_pair hvw.symm⟩
    exact ⟨(e₀, {v, w}), hmem, by rw [MultiHypergraph.underlying_inc_of_mem hmem]; simp⟩
  have h3_le : 3 ≤ #G'.verts := by
    simpa [hH e₀ he₀] using Finset.card_le_card hinc_sub
  have h3_real : (3 : ℝ) ≤ #G'.verts := by exact_mod_cast h3_le
  have hG'_le : G'.surplus 2 2 ≤ G.surplus 2 2 :=
    surplus_induce_le hG G.nonIsolatedVerts_subset_verts
  have hG_le : G.surplus 2 2 ≤ 4 * ((3 : ℕ) : ℝ) * H.surplus 3 3 :=
    surplus_underlying_le_four_mul_r_mul_surplus (r := 3) le_rfl hH
  norm_num at hG_le
  linarith

end SmallEdgesSurplus

section ProbHelpers

lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hpow : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  exact (pow_lt_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by decide : 2 ≠ 0)).mp hpow

lemma one_le_maxPairCodegree_of_edges_pos {V E : Type*} {H : MultiHypergraph V E}
    (hH : H.IsUniform 3) (hm : 1 ≤ #H.edges) : 1 ≤ H.maxPairCodegree := by
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.mp hm
  have h1 : 1 < #(H.inc e) := by rw [hH e he]; decide
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  have hpc_pos : 1 ≤ H.pairCodegree u v := by
    rw [H.pairCodegree_of_ne huv]
    refine Finset.card_pos.mpr ⟨e, ?_⟩
    rw [@Finset.mem_filter E _ (Classical.decPred _)]
    exact ⟨he, hu, hv⟩
  exact hpc_pos.trans (H.pairCodegree_le_maxPairCodegree u v)

lemma maxPairCodegree_le_maxDegree {V E : Type*} (H : MultiHypergraph V E) :
    H.maxPairCodegree ≤ H.maxDegree := by
  classical
  rw [MultiHypergraph.maxPairCodegree_le_iff]
  intro u _ v _
  by_cases huv : u = v
  · subst huv; simp
  · rw [H.pairCodegree_of_ne huv]
    refine (Finset.card_le_card fun e he ↦ ?_).trans (H.degree_le_maxDegree u)
    rw [@Finset.mem_filter E _ (Classical.decPred _)] at he
    exact MultiHypergraph.mem_incEdges_iff.mpr ⟨he.1, he.2.1⟩

/-- Sampling probability `1 / 3 : unitInterval`. -/
@[expose] noncomputable def oneThirdProb : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩

@[simp] lemma oneThirdProb_coe : (oneThirdProb : ℝ) = 1 / 3 := rfl

lemma prob_eval_eq_one {α : Type*} [Fintype α] (a : α) :
    (colorSampleMeasure α oneThirdProb).real {ω : α → ℕ | ω a = 1} = 1 / 3 := by
  simpa [colorSampleMeasure_def, oneThirdProb_coe] using
    measureReal_eq_one_of_hasLaw_bernoulliMeasure (hasLaw_eval_pi_bernoulliMeasure oneThirdProb a)

lemma prob_eval_ne_one {α : Type*} [Fintype α] (a : α) :
    (colorSampleMeasure α oneThirdProb).real {ω : α → ℕ | ω a ≠ 1} = 2 / 3 := by
  have hcompl : {ω : α → ℕ | ω a ≠ 1} = ({ω : α → ℕ | ω a = 1})ᶜ := rfl
  have hmeas : MeasurableSet {ω : α → ℕ | ω a = 1} :=
    (measurableSet_singleton 1).preimage (measurable_pi_apply a)
  rw [hcompl, measureReal_compl hmeas, probReal_univ, prob_eval_eq_one a]
  norm_num

lemma prob_pair_all_ne_one {α : Type*} [Fintype α] {a b : α} (hab : a ≠ b) :
    (colorSampleMeasure α oneThirdProb).real {ω : α → ℕ | ω a ≠ 1 ∧ ω b ≠ 1} = 4 / 9 := by
  classical
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (iIndepFun_eval_pi_bernoulliMeasure α oneThirdProb)) ({a, b} : Finset α)
    (sets := fun _ ↦ ({1} : Set ℕ)ᶜ) (fun _ _ ↦ (measurableSet_singleton 1).compl)
  have hinter : (⋂ i ∈ ({a, b} : Finset α), (fun ω : α → ℕ ↦ ω i) ⁻¹' ({1} : Set ℕ)ᶜ) =
      {ω : α → ℕ | ω a ≠ 1 ∧ ω b ≠ 1} := by
    ext ω; simp
  have hreal := congrArg ENNReal.toReal hind
  rw [hinter, ← measureReal_def, ENNReal.toReal_prod, Finset.prod_pair hab] at hreal
  change (colorSampleMeasure α oneThirdProb).real {ω | ω a ≠ 1 ∧ ω b ≠ 1} =
    (colorSampleMeasure α oneThirdProb).real {ω | ω a ≠ 1} *
      (colorSampleMeasure α oneThirdProb).real {ω | ω b ≠ 1} at hreal
  rw [hreal, prob_eval_ne_one a, prob_eval_ne_one b]; norm_num

private lemma prob_triple_exact_one_eq {α : Type*} [Fintype α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (colorSampleMeasure α oneThirdProb).real
        {ω : α → ℕ | ω a = 1 ∧ ω b ≠ 1 ∧ ω c ≠ 1} = 4 / 27 := by
  classical
  have hind := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
    (iIndepFun_eval_pi_bernoulliMeasure α oneThirdProb)) ({a, b, c} : Finset α)
    (sets := fun i ↦ if i = a then ({1} : Set ℕ) else ({1} : Set ℕ)ᶜ)
    (fun i _ ↦ by
      split_ifs <;> [exact measurableSet_singleton 1; exact (measurableSet_singleton 1).compl])
  have hinter : (⋂ i ∈ ({a, b, c} : Finset α),
      (fun ω : α → ℕ ↦ ω i) ⁻¹' (if i = a then ({1} : Set ℕ) else ({1} : Set ℕ)ᶜ)) =
      {ω : α → ℕ | ω a = 1 ∧ ω b ≠ 1 ∧ ω c ≠ 1} := by
    ext ω; simp [hab.symm, hac.symm]
  have hreal := congrArg ENNReal.toReal hind
  have ha_not : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
  rw [hinter, ← measureReal_def, ENNReal.toReal_prod, Finset.prod_insert ha_not,
    Finset.prod_pair hbc] at hreal
  simp only [↓reduceIte, hab.symm, hac.symm] at hreal
  change (colorSampleMeasure α oneThirdProb).real {ω | ω a = 1 ∧ ω b ≠ 1 ∧ ω c ≠ 1} =
    (colorSampleMeasure α oneThirdProb).real {ω | ω a = 1} *
      ((colorSampleMeasure α oneThirdProb).real {ω | ω b ≠ 1} *
        (colorSampleMeasure α oneThirdProb).real {ω | ω c ≠ 1}) at hreal
  rw [hreal, prob_eval_eq_one a, prob_eval_ne_one b, prob_eval_ne_one c]; norm_num

lemma prob_triple_singleton {α : Type*} [Fintype α] {s : Finset α} (hs : #s = 3) :
    (colorSampleMeasure α oneThirdProb).real {ω : α → ℕ | #{a ∈ s | ω a = 1} = 1} = 4 / 9 := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
  let E₁ : Set (α → ℕ) := {ω | ω a = 1 ∧ ω b ≠ 1 ∧ ω c ≠ 1}
  let E₂ : Set (α → ℕ) := {ω | ω b = 1 ∧ ω a ≠ 1 ∧ ω c ≠ 1}
  let E₃ : Set (α → ℕ) := {ω | ω c = 1 ∧ ω a ≠ 1 ∧ ω b ≠ 1}
  have hset : {ω : α → ℕ | #{x ∈ ({a, b, c} : Finset α) | ω x = 1} = 1} = E₁ ∪ E₂ ∪ E₃ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, E₁, E₂, E₃]
    have hfilt : #{x ∈ ({a, b, c} : Finset α) | ω x = 1} =
        (if ω a = 1 then 1 else 0) + (if ω b = 1 then 1 else 0) +
          (if ω c = 1 then 1 else 0) := by
      have ha_not : a ∉ ({b, c} : Finset α) := by simp [hab, hac]
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      by_cases ha : ω a = 1 <;> by_cases hb : ω b = 1 <;> by_cases hc : ω c = 1 <;>
        simp [ha, hb, hc, hab, hac, hbc, ha_not]
    rw [hfilt]
    by_cases ha : ω a = 1 <;> by_cases hb : ω b = 1 <;> by_cases hc : ω c = 1 <;>
      simp [ha, hb, hc]
  have hm_ev : ∀ i : α, MeasurableSet {ω : α → ℕ | ω i = 1} :=
    fun i ↦ (measurableSet_singleton 1).preimage (measurable_pi_apply i)
  have hm₁ : MeasurableSet E₁ := (hm_ev a).inter ((hm_ev b).compl.inter (hm_ev c).compl)
  have hm₂ : MeasurableSet E₂ := (hm_ev b).inter ((hm_ev a).compl.inter (hm_ev c).compl)
  have hm₃ : MeasurableSet E₃ := (hm_ev c).inter ((hm_ev a).compl.inter (hm_ev b).compl)
  have hd12 : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.1 h1.1
  have hd123 : Disjoint (E₁ ∪ E₂) E₃ := Set.disjoint_left.mpr fun _ h12 h3 ↦
    h12.elim (fun h1 ↦ h3.2.1 h1.1) (fun h2 ↦ h3.2.2 h2.1)
  rw [hset, measureReal_union hd123 hm₃, measureReal_union hd12 hm₂,
    prob_triple_exact_one_eq hab hac hbc, prob_triple_exact_one_eq hab.symm hbc hac,
    prob_triple_exact_one_eq hac.symm hbc.symm hab]
  norm_num

lemma measurable_pi_bool_comp {α β : Type*} [Finite α] [MeasurableSpace β]
    (g : (α → Bool) → β) :
    Measurable (fun ω : α → ℕ ↦ g fun a ↦ decide (ω a = 1)) := by
  have hc : Measurable (fun ω : α → ℕ ↦ (fun a ↦ decide (ω a = 1))) :=
    Measurable.of_eval fun a ↦
      (Measurable.of_discrete (f := fun n : ℕ ↦ decide (n = 1))).comp (measurable_pi_apply a)
  exact (measurable_of_countable g).comp hc

lemma integrable_pi_bool_comp {α : Type*} [Fintype α] (g : (α → Bool) → ℝ) :
    Integrable (fun ω : α → ℕ ↦ g fun a ↦ decide (ω a = 1))
      (colorSampleMeasure α oneThirdProb) := by
  classical
  refine Integrable.of_bound (measurable_pi_bool_comp g).aestronglyMeasurable
    (∑ b : α → Bool, ‖g b‖) (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact Finset.single_le_sum (fun b _ ↦ norm_nonneg (g b))
    (Finset.mem_univ fun a ↦ decide (ω a = 1))

private def boolSubset {V E : Type*} [DecidableEq V] (H₀ : MultiHypergraph V E)
    (b : H₀.verts → Bool) : Finset V :=
  H₀.verts.filter fun v ↦ ∃ hv : v ∈ H₀.verts, b ⟨v, hv⟩ = true

private def singletonCountBool {V E : Type*} [DecidableEq V] (H₀ : MultiHypergraph V E)
    (b : H₀.verts → Bool) : ℕ :=
  #(H₀.edges.filter fun e ↦ #(H₀.inc e ∩ boolSubset H₀ b) = 1)

lemma exists_good_Q {V E : Type*} [DecidableEq V] (H₀ : MultiHypergraph V E)
    (hH₀ : H₀.IsUniform 3) :
    ∃ Q ⊆ H₀.verts,
      (4 / 9 : ℝ) * (#H₀.edges : ℝ) ≤
        (#(H₀.edges.filter fun e ↦ #(H₀.inc e ∩ Q) = 1) : ℝ) := by
  classical
  have hint : ∀ e ∈ H₀.edges,
      ∫ ω : H₀.verts → ℕ,
          (if #(H₀.inc e ∩ boolSubset H₀ fun u ↦ decide (ω u = 1)) = 1 then (1 : ℝ) else 0)
        ∂(colorSampleMeasure H₀.verts oneThirdProb) = 4 / 9 := fun e he ↦ by
    let se : Finset H₀.verts := Finset.univ.filter fun u ↦ u.1 ∈ H₀.inc e
    have hse_card : #se = 3 := (card_verts_subtype_filter H₀ (H₀.inc_subset_verts he)).trans
      (hH₀ e he)
    have heq_set : ∀ ω : H₀.verts → ℕ,
        #(H₀.inc e ∩ boolSubset H₀ fun u ↦ decide (ω u = 1)) = #{u ∈ se | ω u = 1} := fun ω ↦ by
      refine Finset.card_bij
        (fun v hv ↦ ⟨v, H₀.inc_subset_verts he (Finset.mem_inter.mp hv).1⟩) ?_
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h) ?_
      · intro v hv
        simp only [Finset.mem_inter, boolSubset, Finset.mem_filter] at hv
        obtain ⟨hve, _, _, hb⟩ := hv
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩, by simpa using hb⟩
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, se] at hu
        exact ⟨u.1, Finset.mem_inter.mpr ⟨hu.1, Finset.mem_filter.mpr
          ⟨u.2, u.2, by simpa using hu.2⟩⟩, rfl⟩
    have hfun : (fun ω : H₀.verts → ℕ ↦
          if #(H₀.inc e ∩ boolSubset H₀ fun u ↦ decide (ω u = 1)) = 1 then (1 : ℝ) else 0) =
        {ω : H₀.verts → ℕ | #{u ∈ se | ω u = 1} = 1}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; rw [heq_set ω]; by_cases h : #{u ∈ se | ω u = 1} = 1 <;> simp [h]
    have hmeas : MeasurableSet {ω : H₀.verts → ℕ | #{u ∈ se | ω u = 1} = 1} := by
      have hm := (measurableSet_singleton (1 : ℕ)).preimage
        (measurable_pi_bool_comp (α := H₀.verts) fun b ↦ #{u ∈ se | b u = true})
      convert hm using 1; ext ω; simp
    rw [hfun, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
    exact prob_triple_singleton hse_card
  have hexp : ∫ ω : H₀.verts → ℕ,
        (singletonCountBool H₀ (fun u ↦ decide (ω u = 1)) : ℝ)
        ∂(colorSampleMeasure H₀.verts oneThirdProb) = (4 / 9 : ℝ) * (#H₀.edges : ℝ) := by
    have hsum_fn : (fun ω : H₀.verts → ℕ ↦
          (singletonCountBool H₀ (fun u ↦ decide (ω u = 1)) : ℝ)) =
        fun ω ↦ ∑ e ∈ H₀.edges,
          if #(H₀.inc e ∩ boolSubset H₀ fun u ↦ decide (ω u = 1)) = 1 then (1 : ℝ) else 0 := by
      ext ω
      dsimp only [singletonCountBool]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    rw [hsum_fn, MeasureTheory.integral_finsetSum _ fun e _ ↦ integrable_pi_bool_comp
        fun b ↦ if #(H₀.inc e ∩ boolSubset H₀ b) = 1 then (1 : ℝ) else 0]
    rw [Finset.sum_congr rfl hint, Finset.sum_const, nsmul_eq_mul, mul_comm]
  obtain ⟨b₀, _, hb₀⟩ := Finset.exists_max_image (Finset.univ : Finset (H₀.verts → Bool))
    (singletonCountBool H₀) ⟨fun _ ↦ false, Finset.mem_univ _⟩
  have hle : ∫ ω : H₀.verts → ℕ, (singletonCountBool H₀ (fun u ↦ decide (ω u = 1)) : ℝ)
        ∂(colorSampleMeasure H₀.verts oneThirdProb) ≤ (singletonCountBool H₀ b₀ : ℝ) := by
    have hint_g := integrable_pi_bool_comp (α := H₀.verts) fun b ↦ (singletonCountBool H₀ b : ℝ)
    have hpt : ∀ ω : H₀.verts → ℕ,
        (singletonCountBool H₀ (fun u ↦ decide (ω u = 1)) : ℝ) ≤
          (singletonCountBool H₀ b₀ : ℝ) := fun ω ↦
      Nat.cast_le.mpr (hb₀ (fun u ↦ decide (ω u = 1)) (Finset.mem_univ _))
    calc
      ∫ ω, (singletonCountBool H₀ (fun u ↦ decide (ω u = 1)) : ℝ)
          ∂(colorSampleMeasure H₀.verts oneThirdProb)
        ≤ ∫ _, (singletonCountBool H₀ b₀ : ℝ) ∂(colorSampleMeasure H₀.verts oneThirdProb) :=
          integral_mono hint_g (integrable_const (singletonCountBool H₀ b₀ : ℝ)) hpt
      _ = (singletonCountBool H₀ b₀ : ℝ) := by simp
  exact ⟨boolSubset H₀ b₀, Finset.filter_subset _ _, hexp ▸ hle⟩

end ProbHelpers

section GraphSetup

variable {V E : Type*}

/-- Unique third vertex `H.inc ep.1 \ ep.2` of a `2`-edge `ep` in `(H.underlying 2).edges`,
defaulting to `v₀ : H.verts` otherwise. -/
@[expose] noncomputable def colorVert [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (v₀ : H.verts) (ep : E × Finset V) : H.verts :=
  if h : ep ∈ (H.underlying 2).edges ∧ (H.inc ep.1 \ ep.2).Nonempty then
    ⟨h.2.choose, H.inc_subset_verts (MultiHypergraph.mem_underlying_edges_iff.mp h.1).1
      (Finset.mem_sdiff.mp h.2.choose_spec).1⟩
  else v₀

/-- Color map sending `ep` to its color vertex inside `Q` when present, else `q₀`. -/
@[expose] noncomputable def colorMap [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (v₀ : H.verts) (Q : Finset V) (q₀ : {u : H.verts // u.1 ∈ Q}) (ep : E × Finset V) :
    {u : H.verts // u.1 ∈ Q} :=
  if h : (colorVert H v₀ ep).1 ∈ Q then ⟨colorVert H v₀ ep, h⟩ else q₀

lemma colorMap_eq_of_mem [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) {Q : Finset V} (q₀ : {u : H.verts // u.1 ∈ Q}) {ep : E × Finset V}
    (h : (colorVert H v₀ ep).1 ∈ Q) :
    colorMap H v₀ Q q₀ ep = ⟨colorVert H v₀ ep, h⟩ := by
  simp only [colorMap, h, ↓reduceDIte]

lemma colorVert_mem_sdiff [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (hH : H.IsUniform 3) {ep : E × Finset V}
    (hep : ep ∈ (H.underlying 2).edges) :
    (colorVert H v₀ ep).1 ∈ H.inc ep.1 \ ep.2 ∧
      H.inc ep.1 \ ep.2 = {(colorVert H v₀ ep).1} := by
  have hep' := MultiHypergraph.mem_underlying_edges_iff.mp hep
  have hcard : #(H.inc ep.1 \ ep.2) = 1 := by
    rw [Finset.card_sdiff_of_subset hep'.2.1, hH ep.1 hep'.1, hep'.2.2]
  have hne : (H.inc ep.1 \ ep.2).Nonempty := Finset.card_pos.mp (by omega)
  have hmem : (colorVert H v₀ ep).1 ∈ H.inc ep.1 \ ep.2 := by
    dsimp only [colorVert]
    simp only [hep, hne, and_self, ↓reduceDIte]
    exact hne.choose_spec
  refine ⟨hmem, ?_⟩
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard
  have hweq : (colorVert H v₀ ep).1 = w := Finset.mem_singleton.mp (hw ▸ hmem)
  rw [hw, hweq]

lemma inc_eq_insert_colorVert [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (hH : H.IsUniform 3) {ep : E × Finset V}
    (hep : ep ∈ (H.underlying 2).edges) :
    H.inc ep.1 = insert (colorVert H v₀ ep).1 ep.2 := by
  have hep' := MultiHypergraph.mem_underlying_edges_iff.mp hep
  obtain ⟨_, hsdiff⟩ := colorVert_mem_sdiff v₀ hH hep
  have hsub : H.inc ep.1 = ep.2 ∪ (H.inc ep.1 \ ep.2) :=
    (Finset.union_sdiff_of_subset hep'.2.1).symm
  rw [hsub, hsdiff, Finset.union_comm, Finset.singleton_union]

lemma mem_sdiff_colorVert_of_underlying [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} (v₀ : H.verts) (hH : H.IsUniform 3) {ep : E × Finset V}
    (hep : ep ∈ (H.underlying 2).edges) :
    (colorVert H v₀ ep).1 ∈ H.inc ep.1 ∧ (colorVert H v₀ ep).1 ∉ ep.2 :=
  Finset.mem_sdiff.mp (colorVert_mem_sdiff v₀ hH hep).1

/-- The `2`-multigraph `G*` on `H.verts \ X` keeping edges of `H.underlying 2` whose third vertex
lies in `X`. -/
@[expose] noncomputable def gStar [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (v₀ : H.verts) (X : Finset V) : MultiHypergraph V (E × Finset V) where
  verts := H.verts \ X
  edges := (H.underlying 2).edges.filter fun ep ↦ ep.2 ⊆ H.verts \ X ∧ (colorVert H v₀ ep).1 ∈ X
  inc ep := if ep ∈ (H.underlying 2).edges.filter
    (fun ep ↦ ep.2 ⊆ H.verts \ X ∧ (colorVert H v₀ ep).1 ∈ X) then ep.2 else ∅
  inc_subset_verts ep he := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
    exact (Finset.mem_filter.mp he).2.1
  inc_eq_empty_of_notMem ep he := ite_eq_right_iff.mpr fun h ↦ absurd h he

@[simp] lemma gStar_verts [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (v₀ : H.verts) (X : Finset V) : (gStar H v₀ X).verts = H.verts \ X := rfl

lemma mem_gStar_edges_iff [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (X : Finset V) {ep : E × Finset V} :
    ep ∈ (gStar H v₀ X).edges ↔
      ep ∈ (H.underlying 2).edges ∧ ep.2 ⊆ H.verts \ X ∧ (colorVert H v₀ ep).1 ∈ X := by
  simp [gStar]

lemma gStar_inc_of_mem [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (X : Finset V) {ep : E × Finset V} (hep : ep ∈ (gStar H v₀ X).edges) :
    (gStar H v₀ X).inc ep = ep.2 := by
  have hep' : ep ∈ (H.underlying 2).edges.filter
      (fun ep ↦ ep.2 ⊆ H.verts \ X ∧ (colorVert H v₀ ep).1 ∈ X) := hep
  change (if ep ∈ (H.underlying 2).edges.filter _ then ep.2 else ∅) = ep.2
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hep' h]

lemma gStar_isUniform [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (X : Finset V) : (gStar H v₀ X).IsUniform 2 := fun ep hep ↦ by
  rw [gStar_inc_of_mem v₀ X hep]
  exact (MultiHypergraph.mem_underlying_edges_iff.mp
    ((mem_gStar_edges_iff v₀ X).mp hep).1).2.2

lemma card_gStar_edges_eq [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (hH : H.IsUniform 3) (X : Finset V) :
    #(gStar H v₀ X).edges = #(H.edges.filter fun e ↦ #(H.inc e ∩ X) = 1) := by
  refine Finset.card_bij (fun ep _ ↦ ep.1) ?_ ?_ ?_
  · intro ep hep
    rw [mem_gStar_edges_iff] at hep
    have he := MultiHypergraph.mem_underlying_edges_iff.mp hep.1
    obtain ⟨hc_inc, _⟩ := mem_sdiff_colorVert_of_underlying v₀ hH hep.1
    have hinter : H.inc ep.1 ∩ X = {(colorVert H v₀ ep).1} := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_singleton]
      refine ⟨fun ⟨hv, hvX⟩ ↦ ?_, fun h ↦ h ▸ ⟨hc_inc, hep.2.2⟩⟩
      rw [inc_eq_insert_colorVert v₀ hH hep.1, Finset.mem_insert] at hv
      exact hv.resolve_right fun hv2 ↦ (Finset.mem_sdiff.mp (hep.2.1 hv2)).2 hvX
    exact Finset.mem_filter.mpr ⟨he.1, by rw [hinter, Finset.card_singleton]⟩
  · intro ep₁ h₁ ep₂ h₂ heq
    rw [mem_gStar_edges_iff] at h₁ h₂
    have hsdiff : ∀ ep : E × Finset V, ep ∈ (H.underlying 2).edges →
        ep.2 ⊆ H.verts \ X → (colorVert H v₀ ep).1 ∈ X → ep.2 = H.inc ep.1 \ X :=
      fun ep hep hp hcX ↦ by
        ext v; simp only [Finset.mem_sdiff]
        refine ⟨fun hv ↦ ⟨(MultiHypergraph.mem_underlying_edges_iff.mp hep).2.1 hv,
          (Finset.mem_sdiff.mp (hp hv)).2⟩, fun ⟨hv, hvX⟩ ↦ ?_⟩
        rw [inc_eq_insert_colorVert v₀ hH hep, Finset.mem_insert] at hv
        exact hv.resolve_left fun h ↦ hvX (h ▸ hcX)
    exact Prod.ext heq ((hsdiff ep₁ h₁.1 h₁.2.1 h₁.2.2).trans
      (heq ▸ (hsdiff ep₂ h₂.1 h₂.2.1 h₂.2.2).symm))
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp he.2
    have hw_mem : w ∈ H.inc e ∩ X := hw_eq ▸ Finset.mem_singleton_self w
    rw [Finset.mem_inter] at hw_mem
    let p : Finset V := H.inc e \ X
    have hp_sub : p ⊆ H.inc e := Finset.sdiff_subset
    have hp_card : #p = 2 := by
      have hsd := Finset.card_sdiff_add_card_inter (H.inc e) X
      rw [hH e he.1, he.2] at hsd
      change #(H.inc e \ X) = 2
      omega
    have hep : (e, p) ∈ (H.underlying 2).edges :=
      MultiHypergraph.mem_underlying_edges_iff.mpr ⟨he.1, hp_sub, hp_card⟩
    have hc_eq : (colorVert H v₀ (e, p)).1 = w := by
      have hc := (colorVert_mem_sdiff v₀ hH hep).1
      rw [Finset.mem_sdiff] at hc
      have hcw : (colorVert H v₀ (e, p)).1 ∈ H.inc e ∩ X :=
        Finset.mem_inter.mpr ⟨hc.1, by_contra fun hnX ↦ hc.2 (Finset.mem_sdiff.mpr ⟨hc.1, hnX⟩)⟩
      exact Finset.mem_singleton.mp (hw_eq ▸ hcw)
    refine ⟨(e, p), (mem_gStar_edges_iff v₀ X).mpr ⟨hep, fun v hv ↦ ?_, hc_eq ▸ hw_mem.2⟩, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨H.inc_subset_verts he.1 (Finset.mem_sdiff.mp hv).1,
      (Finset.mem_sdiff.mp hv).2⟩

private lemma kCutCard_three_ge_gStar_kCutCard_two [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} (v₀ : H.verts) (hH : H.IsUniform 3) (X : Finset V)
    (c₂ : V → Fin 2) :
    (gStar H v₀ X).kCutCard 2 c₂ ≤
      H.kCutCard 3 (fun v ↦ if v ∈ X then (2 : Fin 3) else (c₂ v).castSucc) := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun ep hep ↦ ?_) (fun ep₁ h₁ ep₂ h₂ heq ↦ ?_)
  · rw [Finset.mem_coe, MultiHypergraph.mem_kCutEdges_iff] at hep ⊢
    obtain ⟨hep_edge, hcut2⟩ := hep
    have hepG := (mem_gStar_edges_iff v₀ X).mp hep_edge
    have heH := (MultiHypergraph.mem_underlying_edges_iff.mp hepG.1).1
    obtain ⟨hc_inc, _⟩ := mem_sdiff_colorVert_of_underlying v₀ hH hepG.1
    refine ⟨heH, fun i ↦ ?_⟩
    refine Fin.lastCases ⟨(colorVert H v₀ ep).1, hc_inc, by simp [hepG.2.2]⟩ (fun j ↦ ?_) i
    obtain ⟨v, hv, hcv⟩ := hcut2 j
    rw [gStar_inc_of_mem v₀ X hep_edge] at hv
    have hv_notX : v ∉ X := (Finset.mem_sdiff.mp (hepG.2.1 hv)).2
    exact ⟨v, (MultiHypergraph.mem_underlying_edges_iff.mp hepG.1).2.1 hv,
      by simp [hv_notX, hcv]⟩
  · have h₁' := (mem_gStar_edges_iff v₀ X).mp
      (MultiHypergraph.kCutEdges_subset_edges _ _ _ h₁)
    have h₂' := (mem_gStar_edges_iff v₀ X).mp
      (MultiHypergraph.kCutEdges_subset_edges _ _ _ h₂)
    have hsdiff : ∀ ep : E × Finset V, ep ∈ (H.underlying 2).edges →
        ep.2 ⊆ H.verts \ X → (colorVert H v₀ ep).1 ∈ X → ep.2 = H.inc ep.1 \ X :=
      fun ep hep hp hcX ↦ by
        ext v; simp only [Finset.mem_sdiff]
        refine ⟨fun hv ↦ ⟨(MultiHypergraph.mem_underlying_edges_iff.mp hep).2.1 hv,
          (Finset.mem_sdiff.mp (hp hv)).2⟩, fun ⟨hv, hvX⟩ ↦ ?_⟩
        rw [inc_eq_insert_colorVert v₀ hH hep, Finset.mem_insert] at hv
        exact hv.resolve_left fun h ↦ hvX (h ▸ hcX)
    exact Prod.ext heq ((hsdiff ep₁ h₁'.1 h₁'.2.1 h₁'.2.2).trans
      (heq ▸ (hsdiff ep₂ h₂'.1 h₂'.2.1 h₂'.2.2).symm))

lemma gStar_maxKCut_le_maxKCut [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (hH : H.IsUniform 3) (X : Finset V) :
    (gStar H v₀ X).maxKCut 2 ≤ H.maxKCut 3 := by
  obtain ⟨c₂, hc₂⟩ := (gStar H v₀ X).exists_kCutCard_eq_maxKCut (k := 2) (by decide)
  rw [← hc₂]
  exact (kCutCard_three_ge_gStar_kCutCard_two v₀ hH X c₂).trans (H.kCutCard_le_maxKCut 3 _)

/-- The `2`-multigraph `G₀` on vertex set `V₀` keeping edges of `H.underlying 2` whose third
vertex lies in `Q`. -/
@[expose] noncomputable def gZero [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (v₀ : H.verts) (Q V₀ : Finset V) : MultiHypergraph V (E × Finset V) where
  verts := V₀
  edges := (H.underlying 2).edges.filter fun ep ↦ ep.2 ⊆ V₀ ∧ (colorVert H v₀ ep).1 ∈ Q
  inc ep := if ep ∈ (H.underlying 2).edges.filter
    (fun ep ↦ ep.2 ⊆ V₀ ∧ (colorVert H v₀ ep).1 ∈ Q) then ep.2 else ∅
  inc_subset_verts ep he := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
    exact (Finset.mem_filter.mp he).2.1
  inc_eq_empty_of_notMem ep he := ite_eq_right_iff.mpr fun h ↦ absurd h he

@[simp] lemma gZero_verts [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (v₀ : H.verts) (Q V₀ : Finset V) : (gZero H v₀ Q V₀).verts = V₀ := rfl

lemma mem_gZero_edges_iff [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (Q V₀ : Finset V) {ep : E × Finset V} :
    ep ∈ (gZero H v₀ Q V₀).edges ↔
      ep ∈ (H.underlying 2).edges ∧ ep.2 ⊆ V₀ ∧ (colorVert H v₀ ep).1 ∈ Q := by
  simp [gZero]

lemma gZero_inc_of_mem [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (Q V₀ : Finset V) {ep : E × Finset V} (hep : ep ∈ (gZero H v₀ Q V₀).edges) :
    (gZero H v₀ Q V₀).inc ep = ep.2 := by
  have hep' : ep ∈ (H.underlying 2).edges.filter
      (fun ep ↦ ep.2 ⊆ V₀ ∧ (colorVert H v₀ ep).1 ∈ Q) := hep
  change (if ep ∈ (H.underlying 2).edges.filter _ then ep.2 else ∅) = ep.2
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hep' h]

lemma gZero_isUniform [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (Q V₀ : Finset V) : (gZero H v₀ Q V₀).IsUniform 2 := fun ep hep ↦ by
  rw [gZero_inc_of_mem v₀ Q V₀ hep]
  exact (MultiHypergraph.mem_underlying_edges_iff.mp
    ((mem_gZero_edges_iff v₀ Q V₀).mp hep).1).2.2

/-- The `2`-multigraph `G₁*` on vertex set `V₀` keeping edges of `H.underlying 2` whose third
vertex lies in `X_out`. -/
@[expose] noncomputable def gOneStar [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (v₀ : H.verts) (X_out V₀ : Finset V) : MultiHypergraph V (E × Finset V) where
  verts := V₀
  edges := (H.underlying 2).edges.filter fun ep ↦ ep.2 ⊆ V₀ ∧ (colorVert H v₀ ep).1 ∈ X_out
  inc ep := if ep ∈ (H.underlying 2).edges.filter
    (fun ep ↦ ep.2 ⊆ V₀ ∧ (colorVert H v₀ ep).1 ∈ X_out) then ep.2 else ∅
  inc_subset_verts ep he := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd he h]
    exact (Finset.mem_filter.mp he).2.1
  inc_eq_empty_of_notMem ep he := ite_eq_right_iff.mpr fun h ↦ absurd h he

@[simp] lemma gOneStar_verts [DecidableEq V] [DecidableEq E] (H : MultiHypergraph V E)
    (v₀ : H.verts) (X_out V₀ : Finset V) : (gOneStar H v₀ X_out V₀).verts = V₀ := rfl

lemma mem_gOneStar_edges_iff [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (X_out V₀ : Finset V) {ep : E × Finset V} :
    ep ∈ (gOneStar H v₀ X_out V₀).edges ↔
      ep ∈ (H.underlying 2).edges ∧ ep.2 ⊆ V₀ ∧ (colorVert H v₀ ep).1 ∈ X_out := by
  simp [gOneStar]

lemma gOneStar_inc_of_mem [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (X_out V₀ : Finset V) {ep : E × Finset V}
    (hep : ep ∈ (gOneStar H v₀ X_out V₀).edges) :
    (gOneStar H v₀ X_out V₀).inc ep = ep.2 := by
  have hep' : ep ∈ (H.underlying 2).edges.filter
      (fun ep ↦ ep.2 ⊆ V₀ ∧ (colorVert H v₀ ep).1 ∈ X_out) := hep
  change (if ep ∈ (H.underlying 2).edges.filter _ then ep.2 else ∅) = ep.2
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hep' h]

private lemma gZero_fst_injOn [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (hH : H.IsUniform 3) {Q V₀ : Finset V} (hdisj : Disjoint Q V₀) :
    Set.InjOn Prod.fst ((gZero H v₀ Q V₀).edges : Set (E × Finset V)) := by
  intro ep₁ h₁ ep₂ h₂ heq
  rw [Finset.mem_coe, mem_gZero_edges_iff] at h₁ h₂
  have hsdiff : ∀ ep : E × Finset V, ep ∈ (H.underlying 2).edges →
      ep.2 ⊆ V₀ → (colorVert H v₀ ep).1 ∈ Q → ep.2 = H.inc ep.1 \ Q := fun ep hep hp hcQ ↦ by
    ext v; simp only [Finset.mem_sdiff]
    refine ⟨fun hv ↦ ⟨(MultiHypergraph.mem_underlying_edges_iff.mp hep).2.1 hv,
      fun hvQ ↦ Finset.disjoint_left.mp hdisj hvQ (hp hv)⟩, fun ⟨hv, hvQ⟩ ↦ ?_⟩
    rw [inc_eq_insert_colorVert v₀ hH hep, Finset.mem_insert] at hv
    exact hv.resolve_left fun h ↦ hvQ (h ▸ hcQ)
  exact Prod.ext heq ((hsdiff ep₁ h₁.1 h₁.2.1 h₁.2.2).trans
    (heq ▸ (hsdiff ep₂ h₂.1 h₂.2.1 h₂.2.2).symm))

lemma gZero_props [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) (hH : H.IsUniform 3) {S₀ Q V₀ : Finset V}
    (hQ : Q ⊆ (H.induce S₀).verts) (hV₀ : V₀ ⊆ (H.induce S₀).verts \ Q)
    (q₀ : {u : H.verts // u.1 ∈ Q}) :
    let H₀ := H.induce S₀
    let E_Q := H₀.edges.filter fun e ↦ #(H₀.inc e ∩ Q) = 1
    (gZero H v₀ Q V₀).maxDegree ≤ H₀.maxDegree ∧
      (∀ q, (colorSubgraph (gZero H v₀ Q V₀) (colorMap H v₀ Q q₀) q).maxDegree ≤
        H₀.maxPairCodegree) ∧
      #(gZero H v₀ Q V₀).edges ≤ #E_Q ∧ #E_Q ≤ #H₀.edges := by
  intro H₀ E_Q
  have hdisj : Disjoint Q V₀ := Finset.disjoint_left.mpr fun _ hvQ hvV ↦
    (Finset.mem_sdiff.mp (hV₀ hvV)).2 hvQ
  have hinj := gZero_fst_injOn v₀ hH hdisj
  have hmem_EQ : ∀ ep ∈ (gZero H v₀ Q V₀).edges, ep.1 ∈ E_Q := fun ep hep ↦ by
    rw [mem_gZero_edges_iff] at hep
    have he := MultiHypergraph.mem_underlying_edges_iff.mp hep.1
    have hinc_sub : H.inc ep.1 ⊆ H₀.verts := fun v hv ↦ by
      rw [inc_eq_insert_colorVert v₀ hH hep.1, Finset.mem_insert] at hv
      rcases hv with rfl | hv2
      · exact hQ hep.2.2
      · exact (Finset.mem_sdiff.mp (hV₀ (hep.2.1 hv2))).1
    have heH₀ : ep.1 ∈ H₀.edges := MultiHypergraph.mem_induce_edges_iff.mpr
      ⟨he.1, fun v hv ↦ (MultiHypergraph.mem_induce_verts_iff.mp (hinc_sub hv)).2⟩
    have hinter : H₀.inc ep.1 ∩ Q = {(colorVert H v₀ ep).1} := by
      ext v
      rw [Finset.mem_inter, Finset.mem_singleton, MultiHypergraph.induce_inc_of_mem heH₀]
      refine ⟨fun ⟨hv, hvQ⟩ ↦ ?_, fun h ↦ h ▸ ⟨(mem_sdiff_colorVert_of_underlying v₀ hH hep.1).1,
        hep.2.2⟩⟩
      rw [inc_eq_insert_colorVert v₀ hH hep.1, Finset.mem_insert] at hv
      exact hv.resolve_right fun hv2 ↦ Finset.disjoint_left.mp hdisj hvQ (hep.2.1 hv2)
    exact Finset.mem_filter.mpr ⟨heH₀, by rw [hinter, Finset.card_singleton]⟩
  refine ⟨?_, ?_, ?_, Finset.card_le_card (Finset.filter_subset _ _)⟩
  · rw [MultiHypergraph.maxDegree_le_iff]
    intro v _
    rw [MultiHypergraph.degree_def]
    refine (Finset.card_le_card_of_injOn Prod.fst (fun ep hep ↦ ?_)
      (fun _ h₁ _ h₂ ↦ hinj (MultiHypergraph.incEdges_subset_edges _ _ h₁)
        (MultiHypergraph.incEdges_subset_edges _ _ h₂))).trans (H₀.degree_le_maxDegree v)
    rw [Finset.mem_coe, MultiHypergraph.mem_incEdges_iff] at hep ⊢
    rw [gZero_inc_of_mem v₀ Q V₀ hep.1] at hep
    have heE := hmem_EQ ep hep.1
    have heH₀ := (Finset.mem_filter.mp heE).1
    refine ⟨heH₀, ?_⟩
    rw [MultiHypergraph.induce_inc_of_mem heH₀]
    exact (MultiHypergraph.mem_underlying_edges_iff.mp
      ((mem_gZero_edges_iff v₀ Q V₀).mp hep.1).1).2.1 hep.2
  · intro q
    rw [MultiHypergraph.maxDegree_le_iff]
    intro v hv
    rw [MultiHypergraph.degree_def]
    have hvS : v ∈ H₀.verts \ Q := hV₀ hv
    have hvq : v ≠ q.1.1 := fun h ↦ (Finset.mem_sdiff.mp hvS).2 (h ▸ q.2)
    refine (Finset.card_le_card_of_injOn Prod.fst (fun ep hep ↦ ?_) (fun ep₁ h₁ ep₂ h₂ ↦ hinj
      ((isSubhypergraph_colorSubgraph (gZero H v₀ Q V₀) (colorMap H v₀ Q q₀) q).2.1
        (MultiHypergraph.incEdges_subset_edges _ _ h₁))
      ((isSubhypergraph_colorSubgraph (gZero H v₀ Q V₀) (colorMap H v₀ Q q₀) q).2.1
        (MultiHypergraph.incEdges_subset_edges _ _ h₂)))).trans
      ((by rw [H₀.pairCodegree_of_ne hvq] : _ ≤ H₀.pairCodegree v q.1.1).trans
        (H₀.pairCodegree_le_maxPairCodegree v q.1.1))
    rw [Finset.mem_coe, MultiHypergraph.mem_incEdges_iff, mem_colorSubgraph_edges_iff,
      colorSubgraph_inc] at hep
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hep.1.2 h, gZero_inc_of_mem v₀ Q V₀ hep.1.1] at hep
    have hepG := (mem_gZero_edges_iff v₀ Q V₀).mp hep.1.1
    have heH₀ := (Finset.mem_filter.mp (hmem_EQ ep hep.1.1)).1
    have hcm := colorMap_eq_of_mem v₀ q₀ hepG.2.2
    have hc_eq : (colorVert H v₀ ep).1 = q.1.1 := by
      rw [hcm] at hep
      exact congrArg (fun x : {u : H.verts // u.1 ∈ Q} ↦ x.1.1) hep.1.2
    rw [Finset.mem_coe, @Finset.mem_filter E _ (Classical.decPred _),
      MultiHypergraph.induce_inc_of_mem heH₀]
    exact ⟨heH₀, (MultiHypergraph.mem_underlying_edges_iff.mp hepG.1).2.1 hep.2,
      hc_eq ▸ (mem_sdiff_colorVert_of_underlying v₀ hH hepG.1).1⟩
  · exact Finset.card_le_card_of_injOn Prod.fst (fun _ hep ↦ hmem_EQ _ hep) hinj

lemma gStar_induce_surplus_ge [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    (v₀ : H.verts) {Q V₀ X_in X_out : Finset V}
    (hV₀_sub : V₀ ⊆ H.verts) (hV₀_in : Disjoint V₀ X_in) (hV₀_out : Disjoint V₀ X_out)
    (hX_in_Q : X_in ⊆ Q) (hX_out_Q : Disjoint X_out Q)
    (q₀ : {u : H.verts // u.1 ∈ Q})
    (ω_in : {u : H.verts // u.1 ∈ Q} → ℕ)
    (hω_in : ∀ u : {u : H.verts // u.1 ∈ Q}, u.1.1 ∈ X_in ↔ ω_in u = 1) :
    let M : Matrix (gZero H v₀ Q V₀).verts (gZero H v₀ Q V₀).verts ℝ :=
      Matrix.of fun u v ↦ ((gOneStar H v₀ X_out V₀).pairCodegree u.1 v.1 : ℝ)
    (1 / 2 : ℝ) *
        (M + sampledAdjMatrix (gZero H v₀ Q V₀) (colorMap H v₀ Q q₀) ω_in).cutSurplus ≤
      (gStar H v₀ (X_in ∪ X_out)).surplus 2 2 := by
  intro M
  set Gstar := gStar H v₀ (X_in ∪ X_out)
  set G' := Gstar.induce V₀
  have hV₀_gStar : V₀ ⊆ Gstar.verts := fun v hv ↦ by
    rw [gStar_verts]
    exact Finset.mem_sdiff.mpr ⟨hV₀_sub hv, fun hm ↦ (Finset.mem_union.mp hm).elim
      (Finset.disjoint_left.mp hV₀_in hv) (Finset.disjoint_left.mp hV₀_out hv)⟩
  let e : (gZero H v₀ Q V₀).verts ≃ G'.verts :=
    { toFun := fun u ↦ ⟨u.1, MultiHypergraph.mem_induce_verts_iff.mpr ⟨hV₀_gStar u.2, u.2⟩⟩
      invFun := fun u ↦ ⟨u.1, (MultiHypergraph.mem_induce_verts_iff.mp u.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hpair_eq : ∀ u v : V,
      G'.pairCodegree u v =
        (gOneStar H v₀ X_out V₀).pairCodegree u v +
          (sampledSubgraph (gZero H v₀ Q V₀) (colorMap H v₀ Q q₀) ω_in).pairCodegree u v :=
    fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · rw [G'.pairCodegree_of_ne huv, (gOneStar H v₀ X_out V₀).pairCodegree_of_ne huv,
        (sampledSubgraph (gZero H v₀ Q V₀) (colorMap H v₀ Q q₀) ω_in).pairCodegree_of_ne huv]
      let f₁ := @Finset.filter (E × Finset V) (fun ep ↦
          u ∈ (gOneStar H v₀ X_out V₀).inc ep ∧ v ∈ (gOneStar H v₀ X_out V₀).inc ep)
        (Classical.decPred _) (gOneStar H v₀ X_out V₀).edges
      let f₂ := @Finset.filter (E × Finset V) (fun ep ↦
          u ∈ (sampledSubgraph (gZero H v₀ Q V₀) (colorMap H v₀ Q q₀) ω_in).inc ep ∧
          v ∈ (sampledSubgraph (gZero H v₀ Q V₀) (colorMap H v₀ Q q₀) ω_in).inc ep)
        (Classical.decPred _)
        (sampledSubgraph (gZero H v₀ Q V₀) (colorMap H v₀ Q q₀) ω_in).edges
      have hdisj_f : Disjoint f₁ f₂ := Finset.disjoint_left.mpr fun ep h1 h2 ↦ by
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at h1 h2
        have h1' := (mem_gOneStar_edges_iff v₀ X_out V₀).mp h1.1
        have h2' := (mem_gZero_edges_iff v₀ Q V₀).mp (mem_sampledSubgraph_edges_iff.mp h2.1).1
        exact Finset.disjoint_left.mp hX_out_Q h1'.2.2 h2'.2.2
      have hunion_f : @Finset.filter (E × Finset V) (fun ep ↦
            u ∈ G'.inc ep ∧ v ∈ G'.inc ep) (Classical.decPred _) G'.edges = f₁ ∪ f₂ := by
        ext ep
        rw [Finset.mem_union, @Finset.mem_filter _ _ (Classical.decPred _),
          @Finset.mem_filter _ _ (Classical.decPred _),
          @Finset.mem_filter _ _ (Classical.decPred _)]
        constructor
        · rintro ⟨heG', hu, hv⟩
          have heG'_mem := MultiHypergraph.mem_induce_edges_iff.mp heG'
          have hep_gStar := (mem_gStar_edges_iff v₀ (X_in ∪ X_out)).mp heG'_mem.1
          rw [MultiHypergraph.induce_inc_of_mem heG',
            gStar_inc_of_mem v₀ (X_in ∪ X_out) heG'_mem.1] at hu hv
          have hep_V₀ : ep.2 ⊆ V₀ := by
            rw [← gStar_inc_of_mem v₀ (X_in ∪ X_out) heG'_mem.1]
            exact heG'_mem.2
          rcases Finset.mem_union.mp hep_gStar.2.2 with hc_Xin | hc_Xout
          · have he2 : ep ∈ (gZero H v₀ Q V₀).edges :=
              (mem_gZero_edges_iff v₀ Q V₀).mpr ⟨hep_gStar.1, hep_V₀, hX_in_Q hc_Xin⟩
            have hω_eq : ω_in (colorMap H v₀ Q q₀ ep) = 1 := by
              rw [colorMap_eq_of_mem v₀ q₀ (hX_in_Q hc_Xin)]
              exact (hω_in ⟨colorVert H v₀ ep, hX_in_Q hc_Xin⟩).mp hc_Xin
            refine Or.inr ⟨mem_sampledSubgraph_edges_iff.mpr ⟨he2, hω_eq⟩, ?_, ?_⟩ <;>
              rw [sampledSubgraph_inc, ite_eq_left_iff.mpr (fun h ↦ absurd hω_eq h),
                gZero_inc_of_mem v₀ Q V₀ he2] <;> assumption
          · have he1 : ep ∈ (gOneStar H v₀ X_out V₀).edges :=
              (mem_gOneStar_edges_iff v₀ X_out V₀).mpr ⟨hep_gStar.1, hep_V₀, hc_Xout⟩
            exact Or.inl ⟨he1, (gOneStar_inc_of_mem v₀ X_out V₀ he1).symm ▸ hu,
              (gOneStar_inc_of_mem v₀ X_out V₀ he1).symm ▸ hv⟩
        · rintro (⟨he1, hu, hv⟩ | ⟨heS, hu, hv⟩)
          · have he1' := (mem_gOneStar_edges_iff v₀ X_out V₀).mp he1
            rw [gOneStar_inc_of_mem v₀ X_out V₀ he1] at hu hv
            have heGstar : ep ∈ Gstar.edges :=
              (mem_gStar_edges_iff v₀ (X_in ∪ X_out)).mpr
                ⟨he1'.1, fun x hx ↦ hV₀_gStar (he1'.2.1 hx), Finset.mem_union_right _ he1'.2.2⟩
            have heG' : ep ∈ G'.edges := MultiHypergraph.mem_induce_edges_iff.mpr
              ⟨heGstar, (gStar_inc_of_mem v₀ _ heGstar).symm ▸ he1'.2.1⟩
            exact ⟨heG', (MultiHypergraph.induce_inc_of_mem heG').symm ▸
              ((gStar_inc_of_mem v₀ _ heGstar).symm ▸ hu),
              (MultiHypergraph.induce_inc_of_mem heG').symm ▸
              ((gStar_inc_of_mem v₀ _ heGstar).symm ▸ hv)⟩
          · rw [mem_sampledSubgraph_edges_iff] at heS
            have he2' := (mem_gZero_edges_iff v₀ Q V₀).mp heS.1
            rw [sampledSubgraph_inc, ite_eq_left_iff.mpr (fun h ↦ absurd heS.2 h),
              gZero_inc_of_mem v₀ Q V₀ heS.1] at hu hv
            have hω_eq : ω_in (colorMap H v₀ Q q₀ ep) = 1 := heS.2
            rw [colorMap_eq_of_mem v₀ q₀ he2'.2.2] at hω_eq
            have hc_Xin : (colorVert H v₀ ep).1 ∈ X_in :=
              (hω_in ⟨colorVert H v₀ ep, he2'.2.2⟩).mpr hω_eq
            have heGstar : ep ∈ Gstar.edges :=
              (mem_gStar_edges_iff v₀ (X_in ∪ X_out)).mpr
                ⟨he2'.1, fun x hx ↦ hV₀_gStar (he2'.2.1 hx), Finset.mem_union_left _ hc_Xin⟩
            have heG' : ep ∈ G'.edges := MultiHypergraph.mem_induce_edges_iff.mpr
              ⟨heGstar, (gStar_inc_of_mem v₀ _ heGstar).symm ▸ he2'.2.1⟩
            exact ⟨heG', (MultiHypergraph.induce_inc_of_mem heG').symm ▸
              ((gStar_inc_of_mem v₀ _ heGstar).symm ▸ hu),
              (MultiHypergraph.induce_inc_of_mem heG').symm ▸
              ((gStar_inc_of_mem v₀ _ heGstar).symm ▸ hv)⟩
      rw [hunion_f, Finset.card_union_of_disjoint hdisj_f]
  have hmat_eq : M + sampledAdjMatrix (gZero H v₀ Q V₀) (colorMap H v₀ Q q₀) ω_in =
      G'.adjMatrix.submatrix e e := by
    ext u v
    simp only [M, Matrix.add_apply, Matrix.of_apply, sampledAdjMatrix_apply,
      Matrix.submatrix_apply, MultiHypergraph.adjMatrix_apply, e, Equiv.coe_fn_mk]
    exact_mod_cast (hpair_eq u.1 v.1).symm
  have hG'_unif : G'.IsUniform 2 := fun ep hep ↦ by
    rw [MultiHypergraph.induce_inc_of_mem hep]
    exact gStar_isUniform v₀ (X_in ∪ X_out) ep (MultiHypergraph.mem_induce_edges_iff.mp hep).1
  have hsub := Matrix.cutSurplus_submatrix_le G'.adjMatrix G'.adjMatrix_diag e.toEmbedding
  have hsurp_ind := surplus_induce_le (gStar_isUniform v₀ (X_in ∪ X_out)) hV₀_gStar
  rw [show G'.adjMatrix.submatrix e.toEmbedding e.toEmbedding = G'.adjMatrix.submatrix e e from rfl,
    ← hmat_eq] at hsub
  rw [G'.cutSurplus_adjMatrix hG'_unif] at hsub
  linarith

end GraphSetup

end Papers.arxiv_2410_01682
