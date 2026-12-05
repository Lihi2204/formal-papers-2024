/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Albin, Joan Lind, Anna Melikyan,
   Pietro Poggi‐Corradini, "Minimizing the Determinant of the Graph Laplacian",
   arXiv:2404.06363, https://arxiv.org/abs/2404.06363v1, DOI: https://doi.org/10.1002/jgt.23275.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06363.Duality

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Spanning-Tree Entropy Maximization, Effective Resistance, and Minimizing Sequences

`β`-fair spanning trees `Γ_β`, Shannon entropy maximization over `𝒫(Γ) ∩ 𝒰_β`, entropy duality for
`minDetInf`, effective-resistance reweighting (`thm:good-beta`), Kullback--Leibler divergence
identities, convergence of `UST_σ` along minimizing sequences, and the `UST_σ = μ*` minimizer
characterization on finite multigraphs (`Graph α β`) in `arXiv:2404.06363`. All results in this
module are proved under standard Lean axioms.

## Main declarations

- `fairTrees`, `treeSupport_eq_fairTrees_of_isMaxOn_reducedDualObj`, `treeEntropy`,
  `maxEntropyTreePMF`, `treeSupport_maxEntropyTreePMF_eq_fairTrees`,
  `minDetInf_eq_exp_treeEntropy_maxEntropyTreePMF`,
  `minDetInf_eq_zero_of_not_isUsageConeNontrivial`,
  `minDetInf_eq_exp_treeEntropy_of_isBetaHomogeneous`,
  `minDetInf_eq_zero_of_not_isBetaHomogeneous`: `β`-fair trees `Γ_β`, Shannon entropy `H(μ)`,
  canonical maximum-entropy tree PMF `μ*`, maximal support, and entropy duality formulas.
- `isPosEdgePMF_and_mem_usageCone_edgeUsage_div`, `exists_isPosEdgePMF_mem_usageCone`,
  `unitEdgeEffectiveResistance`, `unitEdgeEffectiveResistance_eq_effectiveResistance`,
  `isStrictlyBetaHomogeneous_of_proportional_effectiveResistance`,
  `isBetaHomogeneous_of_proportional_effectiveResistance`: positive edge PMFs realizing
  edge-covering tree PMFs and strict `β`-homogeneity under effective-resistance reweighting.
- `treeCrossEntropy`, `treeKLDivergence`, `treeKLDivergence_nonneg`,
  `treeKLDivergence_eq_zero_iff`, `treeCrossEntropy_wustPMF_eq`,
  `scaleInvObj_eq_treeEntropy_add_treeKLDivergence`, `IsMinDetMinSeq.tendsto_wustPMF`,
  `wustPMF_mul_pos`, `wustPMF_normalizeEdgeWeights`,
  `isMinDetMinimizer_iff_wustPMF_eq_maxEntropyTreePMF`,
  `isMinOn_scaleInvObj_iff_wustPMF_eq_maxEntropyTreePMF`,
  `exists_digon_maxEntropyTreePMF_and_duality`: cross entropy, KL divergence, Gibbs' inequality,
  convergence `μ_{σ_k} → μ*`, `UST_σ = μ*` optimality characterization, and digon witness.

## Source correspondence

`main.tex`:
- `\label{def:be-fair-trees}`,
  `\label{lem:entropy-duality}` (779--806): `fairTrees`, `treeEntropy`, `maxEntropyTreePMF`,
  `treeSupport_eq_fairTrees_of_isMaxOn_reducedDualObj`,
  `treeSupport_maxEntropyTreePMF_eq_fairTrees`, `minDetInf_eq_exp_treeEntropy_maxEntropyTreePMF`,
  `minDetInf_eq_zero_of_not_isUsageConeNontrivial`,
  `minDetInf_eq_exp_treeEntropy_of_isBetaHomogeneous`,
  `minDetInf_eq_zero_of_not_isBetaHomogeneous`.
- `\label{thm:good-beta}` (808--824): `isPosEdgePMF_and_mem_usageCone_edgeUsage_div`,
  `exists_isPosEdgePMF_mem_usageCone`, `unitEdgeEffectiveResistance`,
  `unitEdgeEffectiveResistance_eq_effectiveResistance`,
  `isStrictlyBetaHomogeneous_of_proportional_effectiveResistance`,
  `isBetaHomogeneous_of_proportional_effectiveResistance`.
- `\label{sec:minimizing-sequences}`, `\label{cor:minimizer-is-WUST}` (826--885):
  `treeCrossEntropy`, `treeKLDivergence`, `treeKLDivergence_nonneg`,
  `treeKLDivergence_eq_zero_iff`, `treeCrossEntropy_wustPMF_eq`,
  `scaleInvObj_eq_treeEntropy_add_treeKLDivergence`, `IsMinDetMinSeq.tendsto_wustPMF`,
  `isMinDetMinimizer_iff_wustPMF_eq_maxEntropyTreePMF`,
  `isMinOn_scaleInvObj_iff_wustPMF_eq_maxEntropyTreePMF`.

## Formalization Notes

None.
-/

public section

open Filter Graph Set Topology
open scoped Graph

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. `β`-Fair Trees `Γ_β`, Maximum-Entropy Tree PMF `μ*`, and Good `β` Weights -/

section EntropyAndFairTrees
variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma finsum_trees (G : Graph α β) [Finite E(G)] (f : Set β → ℝ) :
    (∑ᶠ γ ∈ G.spanningTreeSets, f γ) = ∑ γ ∈ G.finite_spanningTreeSets.toFinset, f γ :=
  finsum_mem_eq_finite_toFinset_sum f G.finite_spanningTreeSets

private lemma finsum_edges (G : Graph α β) [Finite E(G)] (f : β → ℝ) :
    (∑ᶠ e ∈ E(G), f e) = ∑ e ∈ (Set.toFinite E(G)).toFinset, f e :=
  finsum_mem_eq_finite_toFinset_sum f (Set.toFinite E(G))

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The set `Γ_β` of `β`-fair spanning trees `{γ ∈ Γ | ∃ u ∈ 𝒰_β, 0 < u(γ)}`. -/
def fairTrees (G : Graph α β) (βw : β → ℝ) : Set (Set β) :=
  {γ ∈ G.spanningTreeSets | ∃ u ∈ usageCone G βw, 0 < u γ}
/-- Definitional expansion of `fairTrees`. -/
theorem fairTrees_def (G : Graph α β) (βw : β → ℝ) :
    fairTrees G βw = {γ ∈ G.spanningTreeSets | ∃ u ∈ usageCone G βw, 0 < u γ} := by rfl
@[simp, grind =] theorem mem_fairTrees_iff (G : Graph α β) (βw : β → ℝ) (γ : Set β) :
    γ ∈ fairTrees G βw ↔ γ ∈ G.spanningTreeSets ∧ ∃ u ∈ usageCone G βw, 0 < u γ := by rfl
/-- Every `β`-fair tree is a spanning tree of `G`. -/
theorem fairTrees_subset_spanningTreeSets (G : Graph α β) (βw : β → ℝ) :
    fairTrees G βw ⊆ G.spanningTreeSets := fun _ h ↦ h.1
/-- `fairTrees G βw` equals the union `⋃ u ∈ usageCone G βw, treeSupport G u`. -/
theorem fairTrees_eq_biUnion_treeSupport (G : Graph α β) (βw : β → ℝ) :
    fairTrees G βw = ⋃ u ∈ usageCone G βw, treeSupport G u := by
  ext γ; simp only [mem_fairTrees_iff, mem_iUnion, mem_treeSupport_iff]
  exact ⟨fun ⟨hγ, u, hu, hpos⟩ ↦ ⟨u, hu, hγ, hpos.ne'⟩, fun ⟨u, hu, hγ, hne⟩ ↦
    ⟨hγ, u, hu, lt_of_le_of_ne (((mem_usageCone_iff G βw u).mp hu).1 γ hγ) (Ne.symm hne)⟩⟩

private lemma sub_mul_log_diff_ge {a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hε : 0 < ε) :
    ((a + ε * b) - (a + ε * b) * Real.log (a + ε * b)) - (a - a * Real.log a) ≥
      -(ε * b * Real.log (a + ε * b)) := by
  set y : ℝ := a + ε * b; have hy_pos : 0 < y := add_pos_of_nonneg_of_pos ha (mul_pos hε hb)
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul, sub_zero]; linarith [hy_pos]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy_pos ha_pos)
    rw [Real.log_div hy_pos.ne' ha_pos.ne'] at hlog
    have hmul : a * Real.log y - a * Real.log a ≤ y - a := by
      have h1 := mul_le_mul_of_nonneg_left hlog ha_pos.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at h1; exact h1
    dsimp only [y] at hmul ⊢; linarith

/-- **Maximal support of reduced-dual maximizers.** Any `uStar ∈ usageCone G βw` maximizing
`reducedDualObj G` over `usageCone G βw` has support equal to `fairTrees G βw`. -/
theorem treeSupport_eq_fairTrees_of_isMaxOn_reducedDualObj [Finite E(G)] {βw : β → ℝ}
    {uStar : Set β → ℝ} (huStar : uStar ∈ usageCone G βw)
    (hmax : ∀ u ∈ usageCone G βw, reducedDualObj G u ≤ reducedDualObj G uStar) :
    treeSupport G uStar = fairTrees G βw := by
  classical
  have hΓfin := G.finite_spanningTreeSets
  have huStar_nn := ((mem_usageCone_iff G βw uStar).mp huStar).1
  refine Subset.antisymm (fairTrees_eq_biUnion_treeSupport G βw ▸ subset_biUnion_of_mem huStar) ?_
  rintro γ₀ ⟨hγ₀, u, hu, huγ₀_pos⟩
  have hu_nn := ((mem_usageCone_iff G βw u).mp hu).1
  refine (mem_treeSupport_iff G uStar γ₀).mpr ⟨hγ₀, fun huStar0 ↦ ?_⟩
  let Srest := hΓfin.toFinset.erase γ₀; let C : ℝ := ∑ γ ∈ Srest, |u γ * Real.log (uStar γ + u γ)|
  let ε : ℝ := min 1 (Real.exp (1 - Real.log (u γ₀) - (C + 1) / u γ₀))
  have hε_pos : 0 < ε := lt_min zero_lt_one (Real.exp_pos _)
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hlog_ε : Real.log ε ≤ 1 - Real.log (u γ₀) - (C + 1) / u γ₀ := by
    simpa [Real.log_exp] using Real.log_le_log hε_pos (min_le_right 1 _)
  let uε : Set β → ℝ := uStar + ε • u
  have huε_cone : uε ∈ usageCone G βw :=
    add_mem_usageCone huStar (smul_mem_usageCone hε_pos.le hu)
  have hdiff : reducedDualObj G uε - reducedDualObj G uStar =
      (uε γ₀ - uε γ₀ * Real.log (uε γ₀) - (uStar γ₀ - uStar γ₀ * Real.log (uStar γ₀))) +
        ∑ γ ∈ Srest,
          ((uε γ - uε γ * Real.log (uε γ)) - (uStar γ - uStar γ * Real.log (uStar γ))) := by
    rw [reducedDualObj_def, reducedDualObj_def, finsum_trees G, finsum_trees G, finsum_trees G,
      finsum_trees G, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (hΓfin.mem_toFinset.mpr hγ₀)]
  have hγ₀_val : uε γ₀ - uε γ₀ * Real.log (uε γ₀) -
      (uStar γ₀ - uStar γ₀ * Real.log (uStar γ₀)) =
      ε * u γ₀ * (1 - Real.log (u γ₀) - Real.log ε) := by
    simp only [uε, Pi.add_apply, Pi.smul_apply, smul_eq_mul, huStar0, zero_add, zero_mul, sub_zero,
      Real.log_mul hε_pos.ne' huγ₀_pos.ne']; ring
  have hrest_ge : ∑ γ ∈ Srest,
      ((uε γ - uε γ * Real.log (uε γ)) -
        (uStar γ - uStar γ * Real.log (uStar γ))) ≥ -(ε * C) := by
    dsimp only [C]; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun γ hγ ↦ ?_
    have hγ_mem : γ ∈ G.spanningTreeSets := hΓfin.mem_toFinset.mp (Finset.mem_erase.mp hγ).2
    rcases eq_or_lt_of_le (hu_nn γ hγ_mem) with hu0 | hu_pos
    · simp [uε, ← hu0]
    · have h1 := sub_mul_log_diff_ge (huStar_nn γ hγ_mem) hu_pos hε_pos
      have hlog_le : Real.log (uStar γ + ε * u γ) ≤ Real.log (uStar γ + u γ) :=
        Real.log_le_log (add_pos_of_nonneg_of_pos (huStar_nn γ hγ_mem) (mul_pos hε_pos hu_pos))
          (by nlinarith [hε_le_one])
      have h2 : ε * u γ * Real.log (uStar γ + ε * u γ) ≤
          ε * (u γ * Real.log (uStar γ + u γ)) := by nlinarith [mul_pos hε_pos hu_pos]
      have h3 : u γ * Real.log (uStar γ + u γ) ≤ |u γ * Real.log (uStar γ + u γ)| := le_abs_self _
      change -(ε * |u γ * Real.log (uStar γ + u γ)|) ≤
        ((uStar γ + ε * u γ) - (uStar γ + ε * u γ) * Real.log (uStar γ + ε * u γ)) -
          (uStar γ - uStar γ * Real.log (uStar γ))
      nlinarith
  have hγ₀_ge : ε * u γ₀ * (1 - Real.log (u γ₀) - Real.log ε) ≥ ε * (C + 1) := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : (C + 1) / u γ₀ ≤ 1 - Real.log (u γ₀) - Real.log ε)
      (mul_pos hε_pos huγ₀_pos).le
    rw [mul_assoc, mul_div_cancel₀ _ huγ₀_pos.ne'] at hmul; linarith
  linarith [hmax uε huε_cone]

/-- Shannon entropy `H(μ) = - ∑_{γ ∈ Γ} μ(γ) log μ(γ)` of a spanning-tree distribution `μ`. -/
noncomputable def treeEntropy (G : Graph α β) (μ : Set β → ℝ) : ℝ :=
  - ∑ᶠ γ ∈ G.spanningTreeSets, μ γ * Real.log (μ γ)
/-- Definitional expansion of `treeEntropy`. -/
theorem treeEntropy_def (G : Graph α β) (μ : Set β → ℝ) :
    treeEntropy G μ = - ∑ᶠ γ ∈ G.spanningTreeSets, μ γ * Real.log (μ γ) := by rfl
@[simp] theorem treeEntropy_zero (G : Graph α β) : treeEntropy G 0 = 0 := by simp [treeEntropy_def]

private lemma treeEntropy_eq_sum_negMulLog [Finite E(G)] (μ : Set β → ℝ) :
    treeEntropy G μ = ∑ γ ∈ G.finite_spanningTreeSets.toFinset, Real.negMulLog (μ γ) := by
  rw [treeEntropy_def, finsum_trees G, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.negMulLog_def]

private lemma le_one_of_isTreePMF [Finite E(G)] {μ : Set β → ℝ} (hμ : IsTreePMF G μ) {γ : Set β}
    (hγ : γ ∈ G.spanningTreeSets) : μ γ ≤ 1 := by
  have hΓfin := G.finite_spanningTreeSets
  calc μ γ ≤ ∑ γ' ∈ hΓfin.toFinset, μ γ' := Finset.single_le_sum
        (fun γ' hγ' ↦ hμ.1 γ' (hΓfin.mem_toFinset.mp hγ')) (hΓfin.mem_toFinset.mpr hγ)
    _ = 1 := by rw [← finsum_trees G, hμ.2]

/-- Shannon entropy is nonnegative for every spanning-tree PMF on a finite-edge multigraph. -/
theorem treeEntropy_nonneg [Finite E(G)] {μ : Set β → ℝ} (hμ : IsTreePMF G μ) :
    0 ≤ treeEntropy G μ := by
  have hΓfin := G.finite_spanningTreeSets; rw [treeEntropy_eq_sum_negMulLog]
  exact Finset.sum_nonneg fun γ hγ ↦ Real.negMulLog_nonneg (hμ.1 γ (hΓfin.mem_toFinset.mp hγ))
    (le_one_of_isTreePMF hμ (hΓfin.mem_toFinset.mp hγ))

private lemma reducedDualObj_smul_isTreePMF [Finite E(G)] {a : ℝ} (ha : 0 ≤ a) {μ : Set β → ℝ}
    (hμ : IsTreePMF G μ) :
    reducedDualObj G (a • μ) = a + a * treeEntropy G μ - a * Real.log a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · have hΓfin := G.finite_spanningTreeSets
    rw [reducedDualObj_def, treeEntropy_def, finsum_trees G, finsum_trees G, finsum_trees G]
    have hsum1 : ∑ γ ∈ hΓfin.toFinset, (a • μ) γ = a := by
      change ∑ γ ∈ hΓfin.toFinset, a * μ γ = a
      rw [← Finset.mul_sum, ← finsum_trees G, hμ.2, mul_one]
    have hsum2 : ∑ γ ∈ hΓfin.toFinset, (a • μ) γ * Real.log ((a • μ) γ) =
        a * (∑ γ ∈ hΓfin.toFinset, μ γ * Real.log (μ γ)) + a * Real.log a := by
      have hterm : ∀ γ ∈ hΓfin.toFinset, (a * μ γ) * Real.log (a * μ γ) =
          a * (μ γ * Real.log (μ γ)) + a * Real.log a * μ γ := fun γ _ ↦ by
        by_cases h0 : μ γ = 0; · simp [h0]
        rw [Real.log_mul ha_pos.ne' h0]; ring
      change ∑ γ ∈ hΓfin.toFinset, (a * μ γ) * Real.log (a * μ γ) = _
      have hμ1 : ∑ γ ∈ hΓfin.toFinset, μ γ = 1 := by rw [← finsum_trees G, hμ.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hμ1, mul_one]
    rw [hsum1, hsum2]; ring

private lemma reducedDualObj_smul_le_exp_treeEntropy [Finite E(G)] {a : ℝ} (ha : 0 ≤ a)
    {μ : Set β → ℝ} (hμ : IsTreePMF G μ) :
    reducedDualObj G (a • μ) ≤ Real.exp (treeEntropy G μ) := by
  rw [reducedDualObj_smul_isTreePMF ha hμ]; set b : ℝ := Real.exp (treeEntropy G μ)
  have hb_pos : 0 < b := Real.exp_pos _
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [hb_pos.le]
  have h := Real.self_sub_one_le_mul_log (div_nonneg ha hb_pos.le)
  rw [Real.log_div ha_pos.ne' hb_pos.ne', Real.log_exp] at h
  have hmul := mul_le_mul_of_nonneg_left h hb_pos.le
  rw [mul_sub, mul_div_cancel₀ _ hb_pos.ne', mul_one, ← mul_assoc,
    mul_div_cancel₀ _ hb_pos.ne'] at hmul; linarith

private lemma reducedDualObj_exp_treeEntropy_smul [Finite E(G)] {μ : Set β → ℝ}
    (hμ : IsTreePMF G μ) :
    reducedDualObj G (Real.exp (treeEntropy G μ) • μ) = Real.exp (treeEntropy G μ) := by
  rw [reducedDualObj_smul_isTreePMF (Real.exp_pos _).le hμ, Real.log_exp]; ring

private lemma isUsageConeNontrivial_of_isTreePMF_mem_usageCone [Finite E(G)] {βw : β → ℝ}
    {μ : Set β → ℝ} (hμ : IsTreePMF G μ) (hu : μ ∈ usageCone G βw) :
    IsUsageConeNontrivial G βw := by
  have hΓfin := G.finite_spanningTreeSets
  rw [isUsageConeNontrivial_iff]; refine ⟨μ, hu, ?_⟩; by_contra hempty
  have h0 : ∑ᶠ γ ∈ G.spanningTreeSets, μ γ = 0 := by
    rw [finsum_trees G]; refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    by_contra hne
    exact hempty ⟨γ, (mem_treeSupport_iff G μ γ).mpr ⟨hΓfin.mem_toFinset.mp hγ, hne⟩⟩
  exact zero_ne_one (h0 ▸ hμ.2)

private lemma exists_maxEntropyTreePMF_aux {βw : β → ℝ} (hEfin : E(G).Finite)
    (hnt : IsUsageConeNontrivial G βw) :
    ∃ μStar : Set β → ℝ, IsTreePMF G μStar ∧ μStar ∈ usageCone G βw ∧
      (∀ γ ∉ G.spanningTreeSets, μStar γ = 0) ∧
      ∀ μ, IsTreePMF G μ → μ ∈ usageCone G βw → treeEntropy G μ ≤ treeEntropy G μStar := by
  classical
  let _ : Finite E(G) := hEfin.to_subtype; have hΓfin := G.finite_spanningTreeSets
  let S : Set (Set β → ℝ) :=
    {μ | IsTreePMF G μ ∧ μ ∈ usageCone G βw ∧ ∀ γ ∉ G.spanningTreeSets, μ γ = 0}
  let trunc : (Set β → ℝ) → Set β → ℝ := fun u γ ↦ if γ ∈ G.spanningTreeSets then u γ else 0
  have htrunc_sum : ∀ u, (∑ᶠ γ ∈ G.spanningTreeSets, trunc u γ) = ∑ᶠ γ ∈ G.spanningTreeSets, u γ :=
    fun u ↦ by rw [finsum_trees G, finsum_trees G]; exact Finset.sum_congr rfl fun γ hγ ↦
      ite_eq_left (hΓfin.mem_toFinset.mp hγ)
  have htrunc_eu : ∀ u e, edgeUsage G (trunc u) e = edgeUsage G u e := fun u e ↦ by
    rw [edgeUsage_def, edgeUsage_def, finsum_trees G, finsum_trees G]
    exact Finset.sum_congr rfl fun γ hγ ↦ by
      dsimp only [trunc]; rw [ite_eq_left (hΓfin.mem_toFinset.mp hγ)]
  have hS_ne : S.Nonempty := by
    obtain ⟨u, hu, γ₀, hγ₀⟩ := (isUsageConeNontrivial_iff G βw).mp hnt
    obtain ⟨hγ₀_st, hγ₀_ne⟩ := (mem_treeSupport_iff G u γ₀).mp hγ₀
    obtain ⟨hu_nn, -⟩ := (mem_usageCone_iff G βw u).mp hu
    have huγ₀ : 0 < u γ₀ := lt_of_le_of_ne (hu_nn γ₀ hγ₀_st) (Ne.symm hγ₀_ne)
    set Z : ℝ := ∑ᶠ γ ∈ G.spanningTreeSets, u γ
    have hZ_pos : 0 < Z := by
      dsimp only [Z]; rw [finsum_trees G]; exact lt_of_lt_of_le huγ₀ (Finset.single_le_sum
        (fun γ hγ ↦ hu_nn γ (hΓfin.mem_toFinset.mp hγ)) (hΓfin.mem_toFinset.mpr hγ₀_st))
    let μ₀ : Set β → ℝ := trunc (Z⁻¹ • u)
    have hcone₀ : Z⁻¹ • u ∈ usageCone G βw := smul_mem_usageCone (inv_nonneg.mpr hZ_pos.le) hu
    obtain ⟨hcone₀_nn, hcone₀_eu⟩ := (mem_usageCone_iff G βw _).mp hcone₀
    have hsum₀ : ∑ᶠ γ ∈ G.spanningTreeSets, μ₀ γ = 1 := by
      rw [htrunc_sum, finsum_trees G]
      simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← finsum_trees G]
      exact inv_mul_cancel₀ hZ_pos.ne'
    have hnn₀ : ∀ γ ∈ G.spanningTreeSets, 0 ≤ μ₀ γ := fun γ hγ ↦ by
      dsimp only [μ₀, trunc]; rw [ite_eq_left hγ]; exact hcone₀_nn γ hγ
    exact ⟨μ₀, ⟨hnn₀, hsum₀⟩, (mem_usageCone_iff G βw μ₀).mpr ⟨hnn₀, fun e he ↦ by
      rw [htrunc_eu, hcone₀_eu e he, ← htrunc_sum, hsum₀]⟩, fun γ hγ ↦ ite_eq_right hγ⟩
  let K : Set (Set β → ℝ) :=
    Set.pi Set.univ fun γ : Set β ↦ if γ ∈ G.spanningTreeSets then Set.Icc (0 : ℝ) 1 else {0}
  have hK_comp : IsCompact K := isCompact_univ_pi fun γ ↦ by
    by_cases hγ : γ ∈ G.spanningTreeSets <;> [rw [ite_eq_left hγ]; rw [ite_eq_right hγ]]
    · exact isCompact_Icc
    · exact isCompact_singleton
  let C_closed : Set (Set β → ℝ) := {μ | ∑ γ ∈ hΓfin.toFinset, μ γ = 1} ∩
    ⋂ e ∈ hEfin.toFinset, {μ | ∑ γ ∈ hΓfin.toFinset, edgeUsageMatrix G γ e * μ γ =
      ((V(G).ncard : ℝ) - 1) * (∑ γ ∈ hΓfin.toFinset, μ γ) * βw e}
  have hC_closed : IsClosed C_closed :=
    (isClosed_eq (continuous_sum_finset _ fun γ _ ↦ continuous_apply γ) continuous_const).inter
      (isClosed_biInter fun e _ ↦ isClosed_eq
        (continuous_sum_finset _ fun γ _ ↦ continuous_const.mul (continuous_apply γ))
        ((continuous_const.mul (continuous_sum_finset _ fun γ _ ↦ continuous_apply γ)).mul
          continuous_const))
  have hS_eq : S = K ∩ C_closed := by
    ext μ; constructor
    · rintro ⟨hμ, hu, hzero⟩; refine ⟨fun γ _ ↦ ?_, ?_, mem_iInter₂.mpr fun e he ↦ ?_⟩
      · dsimp only; by_cases hγ : γ ∈ G.spanningTreeSets
        · rw [ite_eq_left hγ]; exact ⟨hμ.1 γ hγ, le_one_of_isTreePMF hμ hγ⟩
        · rw [ite_eq_right hγ]; exact hzero γ hγ
      · change ∑ γ ∈ hΓfin.toFinset, μ γ = 1; rw [← finsum_trees G, hμ.2]
      · change ∑ γ ∈ hΓfin.toFinset, edgeUsageMatrix G γ e * μ γ = _
        rw [← finsum_trees G, ← edgeUsage_def, ← finsum_trees G]
        exact ((mem_usageCone_iff G βw μ).mp hu).2 e (hEfin.mem_toFinset.mp he)
    · rintro ⟨hK, hsum, hcone⟩
      have hnn : ∀ γ ∈ G.spanningTreeSets, 0 ≤ μ γ := fun γ hγ ↦ by
        have h1 := hK γ (mem_univ γ); dsimp only at h1; rw [ite_eq_left hγ] at h1; exact h1.1
      have hzero : ∀ γ ∉ G.spanningTreeSets, μ γ = 0 := fun γ hγ ↦ by
        have h1 := hK γ (mem_univ γ); dsimp only at h1; rw [ite_eq_right hγ] at h1; exact h1
      refine ⟨⟨hnn, by rw [finsum_trees G]; exact hsum⟩,
        (mem_usageCone_iff G βw μ).mpr ⟨hnn, fun e he ↦ ?_⟩, hzero⟩
      rw [edgeUsage_def, finsum_trees G, finsum_trees G]
      exact mem_iInter₂.mp hcone e (hEfin.mem_toFinset.mpr he)
  have hH_cont : Continuous (fun μ : Set β → ℝ ↦ treeEntropy G μ) := by
    simp_rw [treeEntropy_eq_sum_negMulLog (G := G)]
    exact continuous_sum_finset _ fun γ _ ↦ Real.continuous_negMulLog.comp (continuous_apply γ)
  obtain ⟨μStar, hμStar_mem, hmax⟩ :=
    (hS_eq ▸ hK_comp.inter_right hC_closed).exists_isMaxOn hS_ne hH_cont.continuousOn
  refine ⟨μStar, hμStar_mem.1, hμStar_mem.2.1, hμStar_mem.2.2, fun μ hμ hu ↦ ?_⟩
  have hnn' : ∀ γ ∈ G.spanningTreeSets, 0 ≤ trunc μ γ := fun γ hγ ↦ by
    dsimp only [trunc]; rw [ite_eq_left hγ]; exact hμ.1 γ hγ
  have hH_eq : treeEntropy G (trunc μ) = treeEntropy G μ := by
    rw [treeEntropy_eq_sum_negMulLog, treeEntropy_eq_sum_negMulLog]
    exact Finset.sum_congr rfl fun γ hγ ↦ by
      dsimp only [trunc]; rw [ite_eq_left (hΓfin.mem_toFinset.mp hγ)]
  have hu_eu := ((mem_usageCone_iff G βw μ).mp hu).2
  rw [← hH_eq]; exact hmax ⟨⟨hnn', (htrunc_sum μ).trans hμ.2⟩,
    (mem_usageCone_iff G βw (trunc μ)).mpr
      ⟨hnn', fun e he ↦ by rw [htrunc_eu, htrunc_sum, hu_eu e he]⟩,
    fun γ hγ ↦ ite_eq_right hγ⟩

/-- Canonical maximum-entropy spanning-tree PMF `μ* ∈ 𝒫(Γ) ∩ 𝒰_β` (vanishing outside `Γ` and when
`E(G)` is infinite or `usageCone G βw` is trivial). -/
noncomputable def maxEntropyTreePMF (G : Graph α β) (βw : β → ℝ) : Set β → ℝ :=
  @dite (Set β → ℝ) (E(G).Finite ∧ IsUsageConeNontrivial G βw) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_maxEntropyTreePMF_aux h.1 h.2)) (fun _ ↦ 0)
private lemma maxEntropyTreePMF_def (G : Graph α β) (βw : β → ℝ) :
    maxEntropyTreePMF G βw =
      @dite (Set β → ℝ) (E(G).Finite ∧ IsUsageConeNontrivial G βw) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (exists_maxEntropyTreePMF_aux h.1 h.2)) (fun _ ↦ 0) := rfl
@[simp, grind =] theorem maxEntropyTreePMF_of_notMem (G : Graph α β) (βw : β → ℝ) {γ : Set β}
    (hγ : γ ∉ G.spanningTreeSets) : maxEntropyTreePMF G βw γ = 0 := by
  rw [maxEntropyTreePMF_def]; by_cases h : E(G).Finite ∧ IsUsageConeNontrivial G βw
  · rw [dite_eq_left h]
    exact (Classical.choose_spec (exists_maxEntropyTreePMF_aux h.1 h.2)).2.2.1 γ hγ
  · rw [dite_eq_right h]; rfl
/-- When `usageCone G βw` is trivial, `maxEntropyTreePMF G βw = 0`. -/
theorem maxEntropyTreePMF_of_not_isUsageConeNontrivial {βw : β → ℝ}
    (hnt : ¬ IsUsageConeNontrivial G βw) : maxEntropyTreePMF G βw = 0 := by
  rw [maxEntropyTreePMF_def, dite_eq_right (fun h ↦ hnt h.2)]
/-- When `usageCone G βw` is nontrivial on a finite-edge multigraph, `maxEntropyTreePMF` is a PMF.
-/
theorem isTreePMF_maxEntropyTreePMF [Finite E(G)] {βw : β → ℝ} (hnt : IsUsageConeNontrivial G βw) :
    IsTreePMF G (maxEntropyTreePMF G βw) := by
  have h : E(G).Finite ∧ IsUsageConeNontrivial G βw := ⟨Set.toFinite E(G), hnt⟩
  rw [maxEntropyTreePMF_def, dite_eq_left h]
  exact (Classical.choose_spec (exists_maxEntropyTreePMF_aux h.1 h.2)).1
/-- `maxEntropyTreePMF G βw` always lies in `usageCone G βw`. -/
theorem maxEntropyTreePMF_mem_usageCone (G : Graph α β) (βw : β → ℝ) :
    maxEntropyTreePMF G βw ∈ usageCone G βw := by
  rw [maxEntropyTreePMF_def]; by_cases h : E(G).Finite ∧ IsUsageConeNontrivial G βw
  · rw [dite_eq_left h]; exact (Classical.choose_spec (exists_maxEntropyTreePMF_aux h.1 h.2)).2.1
  · rw [dite_eq_right h]; exact zero_mem_usageCone G βw
/-- `maxEntropyTreePMF G βw` maximizes Shannon entropy over all tree PMFs in `usageCone G βw`. -/
theorem treeEntropy_le_maxEntropyTreePMF [Finite E(G)] {βw : β → ℝ} {μ : Set β → ℝ}
    (hμ : IsTreePMF G μ) (hu : μ ∈ usageCone G βw) :
    treeEntropy G μ ≤ treeEntropy G (maxEntropyTreePMF G βw) := by
  have h : E(G).Finite ∧ IsUsageConeNontrivial G βw :=
    ⟨Set.toFinite E(G), isUsageConeNontrivial_of_isTreePMF_mem_usageCone hμ hu⟩
  rw [maxEntropyTreePMF_def, dite_eq_left h]
  exact (Classical.choose_spec (exists_maxEntropyTreePMF_aux h.1 h.2)).2.2.2 μ hμ hu

/-- **Strict concavity uniqueness of `maxEntropyTreePMF` on `Γ`.** Any entropy-maximizing tree PMF
`μ ∈ 𝒰_β` agrees with `maxEntropyTreePMF G βw` on `G.spanningTreeSets`. -/
theorem eqOn_maxEntropyTreePMF_of_treeEntropy_eq [Finite E(G)] {βw : β → ℝ} {μ : Set β → ℝ}
    (hμ : IsTreePMF G μ) (hu : μ ∈ usageCone G βw)
    (heq : treeEntropy G μ = treeEntropy G (maxEntropyTreePMF G βw)) :
    EqOn μ (maxEntropyTreePMF G βw) G.spanningTreeSets := by
  have hΓfin := G.finite_spanningTreeSets; set μStar := maxEntropyTreePMF G βw
  have hμStar : IsTreePMF G μStar :=
    isTreePMF_maxEntropyTreePMF (isUsageConeNontrivial_of_isTreePMF_mem_usageCone hμ hu)
  have huStar : μStar ∈ usageCone G βw := maxEntropyTreePMF_mem_usageCone G βw
  intro γ₀ hγ₀; by_contra hne
  let μMid : Set β → ℝ := (2⁻¹ : ℝ) • μ + (2⁻¹ : ℝ) • μStar
  have hMid_cone : μMid ∈ usageCone G βw := add_mem_usageCone
    (smul_mem_usageCone (by norm_num) hu) (smul_mem_usageCone (by norm_num) huStar)
  have hMid_pmf : IsTreePMF G μMid := by
    refine ⟨((mem_usageCone_iff G βw μMid).mp hMid_cone).1, ?_⟩
    dsimp only [μMid]; rw [finsum_trees G]
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← finsum_trees G, hμ.2, hμStar.2]; norm_num
  have hlt : (2⁻¹ : ℝ) * treeEntropy G μ + (2⁻¹ : ℝ) * treeEntropy G μStar <
      treeEntropy G μMid := by
    rw [treeEntropy_eq_sum_negMulLog, treeEntropy_eq_sum_negMulLog,
      treeEntropy_eq_sum_negMulLog, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun γ hγ ↦ ?_) ⟨γ₀, hΓfin.mem_toFinset.mpr hγ₀, ?_⟩
    · have hγ_mem := hΓfin.mem_toFinset.mp hγ
      exact Real.concaveOn_negMulLog.2 (hμ.1 γ hγ_mem) (hμStar.1 γ hγ_mem)
        (by norm_num) (by norm_num) (by norm_num)
    · exact Real.strictConcaveOn_negMulLog.2 (hμ.1 γ₀ hγ₀) (hμStar.1 γ₀ hγ₀) hne
        (by norm_num) (by norm_num) (by norm_num)
  linarith [treeEntropy_le_maxEntropyTreePMF hMid_pmf hMid_cone]

/-- Full function equality `μ = maxEntropyTreePMF G βw` for any entropy-maximizing tree PMF in
`usageCone G βw` vanishing outside `G.spanningTreeSets`. -/
theorem eq_maxEntropyTreePMF_of_treeEntropy_eq [Finite E(G)] {βw : β → ℝ} {μ : Set β → ℝ}
    (hμ : IsTreePMF G μ) (hu : μ ∈ usageCone G βw) (hzero : ∀ γ ∉ G.spanningTreeSets, μ γ = 0)
    (heq : treeEntropy G μ = treeEntropy G (maxEntropyTreePMF G βw)) :
    μ = maxEntropyTreePMF G βw := by
  have heqOn := eqOn_maxEntropyTreePMF_of_treeEntropy_eq hμ hu heq
  funext γ; by_cases hγ : γ ∈ G.spanningTreeSets
  · exact heqOn hγ
  · rw [hzero γ hγ, maxEntropyTreePMF_of_notMem G βw hγ]

private lemma isMaxOn_reducedDualObj_exp_smul_maxEntropyTreePMF [Finite E(G)] {βw : β → ℝ}
    (hnt : IsUsageConeNontrivial G βw) :
    let μStar := maxEntropyTreePMF G βw; let uStar := Real.exp (treeEntropy G μStar) • μStar
    uStar ∈ usageCone G βw ∧
      (∀ u ∈ usageCone G βw, reducedDualObj G u ≤ reducedDualObj G uStar) ∧
      reducedDualObj G uStar = Real.exp (treeEntropy G μStar) := by
  intro μStar uStar; have hΓfin := G.finite_spanningTreeSets
  have hμStar : IsTreePMF G μStar := isTreePMF_maxEntropyTreePMF hnt
  have huStar_cone : uStar ∈ usageCone G βw :=
    smul_mem_usageCone (Real.exp_pos _).le (maxEntropyTreePMF_mem_usageCone G βw)
  have hval : reducedDualObj G uStar = Real.exp (treeEntropy G μStar) :=
    reducedDualObj_exp_treeEntropy_smul hμStar
  refine ⟨huStar_cone, fun u hu ↦ ?_, hval⟩
  have hu_nn := ((mem_usageCone_iff G βw u).mp hu).1
  rw [hval]; set Z : ℝ := ∑ᶠ γ ∈ G.spanningTreeSets, u γ
  rcases eq_or_lt_of_le (finsum_nonneg fun γ ↦ finsum_nonneg fun hγ ↦ hu_nn γ hγ : 0 ≤ Z) with
    hZ0 | hZ_pos
  · have hu_zero : ∀ γ ∈ G.spanningTreeSets, u γ = 0 := fun γ hγ ↦ by
      have hsum : ∑ γ' ∈ hΓfin.toFinset, u γ' = 0 := by rw [← finsum_trees G]; exact hZ0.symm
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun γ' hγ' ↦ hu_nn γ' (hΓfin.mem_toFinset.mp hγ'))).mp hsum γ (hΓfin.mem_toFinset.mpr hγ)
    have hred0 : reducedDualObj G u = 0 := by
      rw [reducedDualObj_def, finsum_trees G, finsum_trees G,
        Finset.sum_eq_zero fun γ hγ ↦ hu_zero γ (hΓfin.mem_toFinset.mp hγ),
        Finset.sum_eq_zero fun γ hγ ↦ by simp [hu_zero γ (hΓfin.mem_toFinset.mp hγ)], sub_zero]
    rw [hred0]; exact (Real.exp_pos _).le
  · let μ : Set β → ℝ := Z⁻¹ • u
    have hμ_cone : μ ∈ usageCone G βw := smul_mem_usageCone (inv_nonneg.mpr hZ_pos.le) hu
    have hμ_pmf : IsTreePMF G μ := by
      refine ⟨((mem_usageCone_iff G βw μ).mp hμ_cone).1, ?_⟩
      dsimp only [μ]; rw [finsum_trees G]
      simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← finsum_trees G]
      exact inv_mul_cancel₀ hZ_pos.ne'
    have hu_eq : u = Z • μ := by
      funext γ; dsimp only [μ, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hZ_pos.ne', one_mul]
    rw [hu_eq]
    exact (reducedDualObj_smul_le_exp_treeEntropy hZ_pos.le hμ_pmf).trans
      (Real.exp_le_exp.mpr (treeEntropy_le_maxEntropyTreePMF hμ_pmf hμ_cone))

/-- The spanning-tree support of `maxEntropyTreePMF G βw` equals the set of `β`-fair trees `Γ_β`. -/
theorem treeSupport_maxEntropyTreePMF_eq_fairTrees [Finite E(G)] (βw : β → ℝ) :
    treeSupport G (maxEntropyTreePMF G βw) = fairTrees G βw := by
  by_cases hnt : IsUsageConeNontrivial G βw
  · obtain ⟨huStar, hmax, -⟩ := isMaxOn_reducedDualObj_exp_smul_maxEntropyTreePMF hnt
    have hsupp := treeSupport_eq_fairTrees_of_isMaxOn_reducedDualObj huStar hmax
    have heq_supp : treeSupport G
        (Real.exp (treeEntropy G (maxEntropyTreePMF G βw)) • maxEntropyTreePMF G βw) =
        treeSupport G (maxEntropyTreePMF G βw) := by
      ext γ; simp [mem_treeSupport_iff, (Real.exp_pos _).ne']
    rwa [heq_supp] at hsupp
  · rw [maxEntropyTreePMF_of_not_isUsageConeNontrivial hnt, fairTrees_eq_biUnion_treeSupport]
    ext γ; simp only [mem_treeSupport_iff, Pi.zero_apply, ne_eq, not_true_eq_false, and_false,
      mem_iUnion, false_iff, not_exists, not_and]
    exact fun u hu hγ hne ↦ hnt
      ((isUsageConeNontrivial_iff G βw).mpr ⟨u, hu, γ, (mem_treeSupport_iff G u γ).mpr ⟨hγ, hne⟩⟩)

/-- **Entropy duality formula (nontrivial cone).** `minDetInf G βw = exp(H(μ*))` when `𝒰_β` is
nontrivial and `βw` is a strictly positive edge PMF. -/
theorem minDetInf_eq_exp_treeEntropy_maxEntropyTreePMF [Finite V(G)] [Finite E(G)] {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) (hnt : IsUsageConeNontrivial G βw) :
    minDetInf G βw = Real.exp (treeEntropy G (maxEntropyTreePMF G βw)) := by
  obtain ⟨u₁, hu₁, hmax₁, hval₁⟩ := exists_isMaxOn_reducedDualObj_eq_minDetInf hβ
  obtain ⟨hu₂, hmax₂, hval₂⟩ := isMaxOn_reducedDualObj_exp_smul_maxEntropyTreePMF hnt
  linarith [hmax₁ _ hu₂, hmax₂ u₁ hu₁]

/-- **Entropy duality formula (trivial cone).** `minDetInf G βw = 0` when `𝒰_β` is trivial and `βw`
is a strictly positive edge PMF. -/
theorem minDetInf_eq_zero_of_not_isUsageConeNontrivial [Finite V(G)] [Finite E(G)] {βw : β → ℝ}
    (hβ : IsPosEdgePMF G βw) (hnt : ¬ IsUsageConeNontrivial G βw) : minDetInf G βw = 0 := by
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨uStar, huStar, -, hval⟩ := exists_isMaxOn_reducedDualObj_eq_minDetInf hβ
  have hu0 : ∀ γ ∈ G.spanningTreeSets, uStar γ = 0 := fun γ hγ ↦ by
    by_contra hne
    exact hnt ((isUsageConeNontrivial_iff G βw).mpr
      ⟨uStar, huStar, γ, (mem_treeSupport_iff G uStar γ).mpr ⟨hγ, hne⟩⟩)
  rw [← hval, reducedDualObj_def, finsum_trees G, finsum_trees G,
    Finset.sum_eq_zero fun γ hγ ↦ hu0 γ (hΓfin.mem_toFinset.mp hγ),
    Finset.sum_eq_zero fun γ hγ ↦ by simp [hu0 γ (hΓfin.mem_toFinset.mp hγ)], sub_zero]

/-- **Entropy duality under `β`-homogeneity.** On a finite connected loopless multigraph with
positive edge PMF `βw`, `βw`-homogeneity implies `minDetInf G βw = exp(H(μ*))`. -/
theorem minDetInf_eq_exp_treeEntropy_of_isBetaHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) (hhom : IsBetaHomogeneous G βw) :
    minDetInf G βw = Real.exp (treeEntropy G (maxEntropyTreePMF G βw)) :=
  minDetInf_eq_exp_treeEntropy_maxEntropyTreePMF hβ
    ((isUsageConeNontrivial_iff_isBetaHomogeneous hG hβ.isEdgePMF).mpr hhom)

/-- **Zero determinant infimum under non-homogeneity.** Failure of `βw`-homogeneity implies
`minDetInf G βw = 0`. -/
theorem minDetInf_eq_zero_of_not_isBetaHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) (hhom : ¬ IsBetaHomogeneous G βw) :
    minDetInf G βw = 0 := minDetInf_eq_zero_of_not_isUsageConeNontrivial hβ fun hnt ↦
  hhom ((isUsageConeNontrivial_iff_isBetaHomogeneous hG hβ.isEdgePMF).mp hnt)

/-- **Explicit positive edge PMF placing an edge-covering tree PMF into `𝒰_β`.** If every edge lies
in a positive-`μ` spanning tree, `βw(e) := η_μ(e) / (|V(G)| - 1)` is a positive edge PMF with
`μ ∈ usageCone G βw`. -/
theorem isPosEdgePMF_and_mem_usageCone_edgeUsage_div [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hE : E(G).Nonempty) {μ : Set β → ℝ} (hμ : IsTreePMF G μ)
    (hcov : ∀ e ∈ E(G), ∃ γ ∈ G.spanningTreeSets, 0 < μ γ ∧ e ∈ γ) :
    IsPosEdgePMF G (fun e ↦ edgeUsage G μ e / ((V(G).ncard : ℝ) - 1)) ∧
      μ ∈ usageCone G (fun e ↦ edgeUsage G μ e / ((V(G).ncard : ℝ) - 1)) := by
  have hG : G.Connected := hμ.connected; have hΓfin := G.finite_spanningTreeSets
  have hβ_pmf := isEdgePMF_edgeUsage_div hG hE hμ
  have hpos_v : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := hβ_pmf.ncard_vertexSet_sub_one_pos hG
  have hβ_pos : IsPosEdgePMF G (fun e ↦ edgeUsage G μ e / ((V(G).ncard : ℝ) - 1)) := by
    refine ⟨fun e he ↦ ?_, hβ_pmf.2⟩; obtain ⟨γ₀, hγ₀, hμγ₀, heγ₀⟩ := hcov e he
    refine div_pos ?_ hpos_v; rw [edgeUsage_def, finsum_trees G]
    refine lt_of_lt_of_le (by simp [heγ₀, hμγ₀] : 0 < edgeUsageMatrix G γ₀ e * μ γ₀) ?_
    exact Finset.single_le_sum (fun γ hγ ↦ mul_nonneg (edgeUsageMatrix_nonneg G γ e)
      (hμ.1 γ (hΓfin.mem_toFinset.mp hγ))) (hΓfin.mem_toFinset.mpr hγ₀)
  exact ⟨hβ_pos, (mem_usageCone_iff G _ μ).mpr
    ⟨hμ.1, fun _ _ ↦ by rw [hμ.2, mul_one, mul_div_cancel₀ _ hpos_v.ne']⟩⟩

/-- Every spanning-tree PMF covering `E(G)` with positive-mass trees lies in `usageCone G βw` for
some strictly positive edge PMF `βw`. -/
theorem exists_isPosEdgePMF_mem_usageCone [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hE : E(G).Nonempty) {μ : Set β → ℝ} (hμ : IsTreePMF G μ)
    (hcov : ∀ e ∈ E(G), ∃ γ ∈ G.spanningTreeSets, 0 < μ γ ∧ e ∈ γ) :
    ∃ βw : β → ℝ, IsPosEdgePMF G βw ∧ μ ∈ usageCone G βw :=
  ⟨_, isPosEdgePMF_and_mem_usageCone_edgeUsage_div hE hμ hcov⟩

/-- Unweighted marginal UST inclusion probability `η_{μ_1}(e)` of an edge `e`. -/
noncomputable def unitEdgeEffectiveResistance (G : Graph α β) (e : β) : ℝ :=
  edgeUsage G (wustPMF G (fun _ ↦ 1)) e
/-- Definitional expansion of `unitEdgeEffectiveResistance`. -/
theorem unitEdgeEffectiveResistance_def (G : Graph α β) (e : β) :
    unitEdgeEffectiveResistance G e = edgeUsage G (wustPMF G (fun _ ↦ 1)) e := by rfl

/-- On a finite connected multigraph, `unitEdgeEffectiveResistance G e` equals the electrical
effective resistance between the endpoints of any non-loop edge `e`. -/
theorem unitEdgeEffectiveResistance_eq_effectiveResistance (hG : G.Connected) [Fintype V(G)]
    [Finite E(G)] {e : β} {u v : α} (he : G.IsLink e u v) (huv : u ≠ v) :
    unitEdgeEffectiveResistance G e = G.effectiveResistance (fun _ ↦ 1) (fun _ _ ↦ zero_le_one)
      ⟨u, he.left_mem⟩ ⟨v, he.right_mem⟩ := by
  rw [unitEdgeEffectiveResistance_def,
    edgeUsage_wustPMF_eq_mul_effectiveResistance hG (fun _ _ ↦ zero_lt_one) he huv, one_mul]

/-- **Strict `β`-homogeneity under effective-resistance reweighting.** Every finite connected
loopless multigraph with `E(G).Nonempty` is strictly `βw`-homogeneous when `βw` is proportional to
`unitEdgeEffectiveResistance G`. -/
theorem isStrictlyBetaHomogeneous_of_proportional_effectiveResistance [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hG : G.Connected) (hE : E(G).Nonempty) :
    let βw : β → ℝ :=
      fun e ↦ unitEdgeEffectiveResistance G e / ∑ᶠ f ∈ E(G), unitEdgeEffectiveResistance G f
    IsPosEdgePMF G βw ∧ IsStrictlyBetaHomogeneous G βw := by
  intro βw; have h1 : IsPosEdgeWeights G (fun _ ↦ (1 : ℝ)) := fun _ _ ↦ zero_lt_one
  have hμ₀_pos := isPosTreePMF_wustPMF hG h1
  have hcov : ∀ e ∈ E(G), ∃ γ ∈ G.spanningTreeSets, 0 < wustPMF G (fun _ ↦ 1) γ ∧ e ∈ γ :=
    fun e he ↦ let ⟨γ, hγ, heγ⟩ := exists_mem_spanningTreeSets_of_mem_edgeSet hG he
      ⟨γ, hγ, hμ₀_pos.1 γ hγ, heγ⟩
  have hsum : ∑ᶠ f ∈ E(G), unitEdgeEffectiveResistance G f = (V(G).ncard : ℝ) - 1 :=
    sum_edgeUsage_eq_ncard_sub_one hμ₀_pos.isTreePMF
  have hβ_eq : βw = fun e ↦ edgeUsage G (wustPMF G (fun _ ↦ 1)) e / ((V(G).ncard : ℝ) - 1) := by
    funext e; dsimp only [βw]; rw [hsum, unitEdgeEffectiveResistance_def]
  obtain ⟨hβ_pos, -⟩ := isPosEdgePMF_and_mem_usageCone_edgeUsage_div hE hμ₀_pos.isTreePMF hcov
  rw [← hβ_eq] at hβ_pos
  exact ⟨hβ_pos, hβ_pos.isEdgePMF, fun _ ↦ 1, h1, fun e _ ↦ by rw [hβ_eq]⟩

/-- **`β`-homogeneity under effective-resistance reweighting.** Every finite connected loopless
multigraph with `E(G).Nonempty` is `βw`-homogeneous when `βw` is proportional to
`unitEdgeEffectiveResistance G`. -/
theorem isBetaHomogeneous_of_proportional_effectiveResistance [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hG : G.Connected) (hE : E(G).Nonempty) :
    let βw : β → ℝ :=
      fun e ↦ unitEdgeEffectiveResistance G e / ∑ᶠ f ∈ E(G), unitEdgeEffectiveResistance G f
    IsPosEdgePMF G βw ∧ IsBetaHomogeneous G βw :=
  let ⟨hpos, hstrict⟩ := isStrictlyBetaHomogeneous_of_proportional_effectiveResistance hG hE
  ⟨hpos, hstrict.isBetaHomogeneous hG⟩

end EntropyAndFairTrees

/-! ### 2. Kullback--Leibler Divergence, Minimizing Sequences, and Characterization of Minimizers -/

section MinimizingSequences
variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Cross entropy `H(p, q) = - ∑_{γ ∈ Γ} p(γ) log q(γ)` on `G.spanningTreeSets`. -/
noncomputable def treeCrossEntropy (G : Graph α β) (p q : Set β → ℝ) : ℝ :=
  - ∑ᶠ γ ∈ G.spanningTreeSets, p γ * Real.log (q γ)
/-- Definitional expansion of `treeCrossEntropy`. -/
theorem treeCrossEntropy_def (G : Graph α β) (p q : Set β → ℝ) :
    treeCrossEntropy G p q = - ∑ᶠ γ ∈ G.spanningTreeSets, p γ * Real.log (q γ) := by rfl

/-- Kullback--Leibler divergence `D_KL(p ‖ q) = H(p, q) - H(p)` on `G.spanningTreeSets`. -/
noncomputable def treeKLDivergence (G : Graph α β) (p q : Set β → ℝ) : ℝ :=
  treeCrossEntropy G p q - treeEntropy G p
/-- Definitional expansion of `treeKLDivergence`. -/
theorem treeKLDivergence_def (G : Graph α β) (p q : Set β → ℝ) :
    treeKLDivergence G p q = treeCrossEntropy G p q - treeEntropy G p := by rfl

/-- Ratio formula `D_KL(p ‖ q) = - ∑_{γ ∈ Γ} p(γ) log(q(γ) / p(γ))` when `q` is nonvanishing. -/
theorem treeKLDivergence_eq_neg_finsum_mul_log_div [Finite E(G)] (p : Set β → ℝ) {q : Set β → ℝ}
    (hq : ∀ γ ∈ G.spanningTreeSets, q γ ≠ 0) :
    treeKLDivergence G p q = - ∑ᶠ γ ∈ G.spanningTreeSets, p γ * Real.log (q γ / p γ) := by
  have hΓfin := G.finite_spanningTreeSets
  rw [treeKLDivergence_def, treeCrossEntropy_def, treeEntropy_def, finsum_trees G, finsum_trees G,
    finsum_trees G, sub_neg_eq_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  by_cases hp0 : p γ = 0; · simp [hp0]
  rw [Real.log_div (hq γ (hΓfin.mem_toFinset.mp hγ)) hp0]; ring

private lemma klTerm_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    0 ≤ b - a - a * Real.log (b / a) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [hb.le]
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha_pos)) ha_pos.le
  rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at h; linarith

private lemma klTerm_eq_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    b - a - a * Real.log (b / a) = 0 ↔ a = b := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp [hb.ne']⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp only [sub_zero, zero_mul] at h0; linarith
  by_contra hne
  have hdiv_ne : b / a ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq ha_pos.ne').mp h).symm
  have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hb ha_pos) hdiv_ne) ha_pos
  rw [mul_sub, mul_div_cancel₀ _ ha_pos.ne', mul_one] at hlt; linarith

private lemma sq_sub_le_two_mul_klTerm {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b)
    (hb1 : b ≤ 1) : (b - a) ^ 2 ≤ 2 * (b - a - a * Real.log (b / a)) := by
  rcases eq_or_lt_of_le ha0 with rfl | ha_pos
  · simp only [sub_zero, zero_mul]; nlinarith [sq_nonneg b]
  · let g : ℝ → ℝ := fun x ↦ x - a - a * (Real.log x - Real.log a) - 2⁻¹ * (x - a) ^ 2
    let g' : ℝ → ℝ := fun x ↦ (x - a) * (1 - x) / x
    have hg_cont : ∀ {u v : ℝ}, 0 < u → ContinuousOn g (Set.Icc u v) := fun {u v} hu ↦ by
      refine (((continuousOn_id.sub continuousOn_const).sub
        (continuousOn_const.mul ((Real.continuousOn_log.mono ?_).sub continuousOn_const))).sub
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
      exact fun x hx ↦ (lt_of_lt_of_le hu hx.1).ne'
    have hg_deriv : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := fun x hx ↦ by
      have hd1 : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
      have hd2 : HasDerivAt (fun y ↦ a * (Real.log y - Real.log a)) (a * x⁻¹) x :=
        ((Real.hasDerivAt_log hx.ne').sub_const (Real.log a)).const_mul a
      have hd3 : HasDerivAt (fun y ↦ 2⁻¹ * (y - a) ^ 2) (2⁻¹ * (2 * (x - a) ^ 1 * 1)) x :=
        (hd1.pow 2).const_mul (2⁻¹ : ℝ)
      refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
      dsimp only [g']; field_simp [hx.ne']
    have hga : g a = 0 := by simp [g]
    have hgb_eq : g b = (b - a - a * Real.log (b / a)) - 2⁻¹ * (b - a) ^ 2 := by
      dsimp only [g]; rw [Real.log_div hb0.ne' ha_pos.ne']
    rcases lt_trichotomy b a with hba | rfl | hab
    · obtain ⟨c, ⟨hbc, hca⟩, hslope⟩ := exists_hasDerivAt_eq_slope g g' hba (hg_cont hb0)
        (fun x hx ↦ hg_deriv x (hb0.trans hx.1))
      have hc_pos : 0 < c := hb0.trans hbc; have hc_le : c ≤ 1 := hca.le.trans ha1
      have hg'_np : g' c ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hc_pos.le
      rw [hga, zero_sub, eq_div_iff (sub_ne_zero.mpr hba.ne')] at hslope
      have hprod : g' c * (a - b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg'_np (by linarith)
      linarith
    · simp [ha_pos.ne']
    · obtain ⟨c, ⟨hac, hcb⟩, hslope⟩ := exists_hasDerivAt_eq_slope g g' hab (hg_cont ha_pos)
        (fun x hx ↦ hg_deriv x (ha_pos.trans hx.1))
      have hc_pos : 0 < c := ha_pos.trans hac; have hc_le : c ≤ 1 := hcb.le.trans hb1
      have hg'_nn : 0 ≤ g' c := div_nonneg (mul_nonneg (by linarith) (by linarith)) hc_pos.le
      rw [hga, sub_zero, eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
      have hprod : 0 ≤ g' c * (b - a) := mul_nonneg hg'_nn (by linarith)
      linarith

private lemma treeKLDivergence_eq_sum_klTerm [Finite E(G)] {p q : Set β → ℝ}
    (hp : IsTreePMF G p) (hq : IsPosTreePMF G q) :
    treeKLDivergence G p q = ∑ γ ∈ G.finite_spanningTreeSets.toFinset,
      (q γ - p γ - p γ * Real.log (q γ / p γ)) := by
  rw [treeKLDivergence_eq_neg_finsum_mul_log_div (G := G) p (fun γ hγ ↦ (hq.1 γ hγ).ne'),
    finsum_trees G]
  simp_rw [Finset.sum_sub_distrib]
  have hp1 : ∑ γ ∈ G.finite_spanningTreeSets.toFinset, p γ = 1 := by rw [← finsum_trees G, hp.2]
  have hq1 : ∑ γ ∈ G.finite_spanningTreeSets.toFinset, q γ = 1 := by rw [← finsum_trees G, hq.2]
  rw [hp1, hq1]; ring

/-- **Gibbs' inequality.** For any tree PMF `p` and positive tree PMF `q`, `0 ≤ D_KL(p ‖ q)`. -/
theorem treeKLDivergence_nonneg [Finite E(G)] {p q : Set β → ℝ} (hp : IsTreePMF G p)
    (hq : IsPosTreePMF G q) : 0 ≤ treeKLDivergence G p q := by
  rw [treeKLDivergence_eq_sum_klTerm hp hq]
  exact Finset.sum_nonneg fun γ hγ ↦
    klTerm_nonneg (hp.1 γ (G.finite_spanningTreeSets.mem_toFinset.mp hγ))
      (hq.1 γ (G.finite_spanningTreeSets.mem_toFinset.mp hγ))

/-- **Equality case of Gibbs' inequality.** `D_KL(p ‖ q) = 0` iff `p = q` on `spanningTreeSets`. -/
theorem treeKLDivergence_eq_zero_iff [Finite E(G)] {p q : Set β → ℝ} (hp : IsTreePMF G p)
    (hq : IsPosTreePMF G q) :
    treeKLDivergence G p q = 0 ↔ ∀ γ ∈ G.spanningTreeSets, p γ = q γ := by
  have hΓfin := G.finite_spanningTreeSets
  rw [treeKLDivergence_eq_sum_klTerm hp hq, Finset.sum_eq_zero_iff_of_nonneg fun γ hγ ↦
    klTerm_nonneg (hp.1 γ (hΓfin.mem_toFinset.mp hγ)) (hq.1 γ (hΓfin.mem_toFinset.mp hγ))]
  refine ⟨fun h γ hγ ↦ (klTerm_eq_zero_iff (hp.1 γ hγ) (hq.1 γ hγ)).mp
    (h γ (hΓfin.mem_toFinset.mpr hγ)), fun h γ hγ ↦ ?_⟩
  have hγ_mem := hΓfin.mem_toFinset.mp hγ
  exact (klTerm_eq_zero_iff (hp.1 γ hγ_mem) (hq.1 γ hγ_mem)).mpr (h γ hγ_mem)

/-- **Cross-entropy identity for `UST_σ`.** `H(μ, μ_σ) = log(∑_{γ ∈ Γ} σ[γ]) - ∑_e η_μ(e) log σ(e)`.
-/
theorem treeCrossEntropy_wustPMF_eq [Finite E(G)] {μ : Set β → ℝ} (hμ : IsTreePMF G μ) {σ : β → ℝ}
    (hσ : IsPosEdgeWeights G σ) : treeCrossEntropy G μ (wustPMF G σ) =
      Real.log (treeWeightSum G σ) - ∑ᶠ e ∈ E(G), edgeUsage G μ e * Real.log (σ e) := by
  have hEfin : E(G).Finite := Set.toFinite E(G); have hΓfin := G.finite_spanningTreeSets
  have hZ_pos : 0 < treeWeightSum G σ := treeWeightSum_pos hμ.connected hσ
  rw [treeCrossEntropy_def, finsum_trees G]
  have hterm : ∀ γ ∈ hΓfin.toFinset, μ γ * Real.log (wustPMF G σ γ) =
      (∑ e ∈ hEfin.toFinset, edgeUsageMatrix G γ e * μ γ * Real.log (σ e)) -
        μ γ * Real.log (treeWeightSum G σ) := fun γ hγ ↦ by
    have hγ_mem := hΓfin.mem_toFinset.mp hγ
    have htw_pos := treeWeight_pos (G := G) hσ (mem_spanningTreeSets_iff.mp hγ_mem).1
    rw [wustPMF_of_mem G σ hγ_mem, Real.log_div htw_pos.ne' hZ_pos.ne',
      log_treeWeight_eq_finsum (G := G) hσ hγ_mem, finsum_edges G, mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_mul,
    ← finsum_trees G, hμ.2, one_mul, finsum_edges G]
  have heu : ∑ x ∈ hEfin.toFinset,
      (∑ y ∈ hΓfin.toFinset, edgeUsageMatrix G y x * μ y * Real.log (σ x)) =
      ∑ e ∈ hEfin.toFinset, edgeUsage G μ e * Real.log (σ e) :=
    Finset.sum_congr rfl fun e _ ↦ by rw [← Finset.sum_mul, ← finsum_trees G, ← edgeUsage_def]
  rw [heu]; ring

/-- **Exact KL decomposition of `g(σ)`.** For any tree PMF `μ ∈ usageCone G βw` and positive edge
weights `σ`, `scaleInvObj G βw σ = H(μ, μ_σ) = H(μ) + D_KL(μ ‖ μ_σ)`. -/
theorem scaleInvObj_eq_treeEntropy_add_treeKLDivergence [Finite E(G)] {βw : β → ℝ}
    {μ : Set β → ℝ} (hμ : IsTreePMF G μ) (hu : μ ∈ usageCone G βw) {σ : β → ℝ}
    (hσ : IsPosEdgeWeights G σ) :
    scaleInvObj G βw σ = treeCrossEntropy G μ (wustPMF G σ) ∧
      scaleInvObj G βw σ = treeEntropy G μ + treeKLDivergence G μ (wustPMF G σ) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hu_eu := ((mem_usageCone_iff G βw μ).mp hu).2
  have hce : scaleInvObj G βw σ = treeCrossEntropy G μ (wustPMF G σ) := by
    rw [treeCrossEntropy_wustPMF_eq hμ hσ, scaleInvObj_def, finsum_edges G, finsum_edges G,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [hu_eu e (hEfin.mem_toFinset.mp he), hμ.2]; ring
  exact ⟨hce, by rw [hce, treeKLDivergence_def]; ring⟩

private lemma tendsto_of_tendsto_treeKLDivergence [Finite E(G)] {p : Set β → ℝ} (hp : IsTreePMF G p)
    (hp0 : ∀ γ ∉ G.spanningTreeSets, p γ = 0) {q : ℕ → Set β → ℝ} (hq : ∀ k, IsPosTreePMF G (q k))
    (hq0 : ∀ k, ∀ γ ∉ G.spanningTreeSets, q k γ = 0)
    (htend : Tendsto (fun k ↦ treeKLDivergence G p (q k)) atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 p) := by
  have hΓfin := G.finite_spanningTreeSets; rw [tendsto_pi_nhds]; intro γ
  by_cases hγ : γ ∈ G.spanningTreeSets
  · have hsq_le : ∀ k, (q k γ - p γ) ^ 2 ≤ 2 * treeKLDivergence G p (q k) := fun k ↦ by
      have hterm := sq_sub_le_two_mul_klTerm (hp.1 γ hγ) (le_one_of_isTreePMF hp hγ)
        ((hq k).1 γ hγ) (le_one_of_isTreePMF (hq k).isTreePMF hγ)
      have hsingle : q k γ - p γ - p γ * Real.log (q k γ / p γ) ≤ treeKLDivergence G p (q k) := by
        rw [treeKLDivergence_eq_sum_klTerm hp (hq k)]
        exact Finset.single_le_sum (fun γ' hγ' ↦ klTerm_nonneg
          (hp.1 γ' (hΓfin.mem_toFinset.mp hγ')) ((hq k).1 γ' (hΓfin.mem_toFinset.mp hγ')))
          (hΓfin.mem_toFinset.mpr hγ)
      linarith
    have hsq_tend : Tendsto (fun k ↦ (q k γ - p γ) ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using htend.const_mul 2) (fun k ↦ sq_nonneg _) hsq_le
    have habs_tend : Tendsto (fun k ↦ |q k γ - p γ|) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    simpa [tendsto_iff_norm_sub_tendsto_zero, Real.norm_eq_abs] using habs_tend
  · simp_rw [hq0 _ γ hγ, hp0 γ hγ]; exact tendsto_const_nhds

/-- **Convergence of `UST_σ` distributions along minimizing sequences.** On a finite connected
loopless `βw`-homogeneous multigraph with positive edge PMF `βw`, `μ_{σ_k} → μ*` for any
minimizing sequence `σ_k`. -/
theorem IsMinDetMinSeq.tendsto_wustPMF [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected)
    {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) (hhom : IsBetaHomogeneous G βw)
    {σseq : ℕ → β → ℝ} (hseq : IsMinDetMinSeq G βw σseq) :
    Tendsto (fun k ↦ wustPMF G (σseq k)) atTop (𝓝 (maxEntropyTreePMF G βw)) := by
  have hnt := (isUsageConeNontrivial_iff_isBetaHomogeneous hG hβ.isEdgePMF).mpr hhom
  set μStar := maxEntropyTreePMF G βw
  have hμStar : IsTreePMF G μStar := isTreePMF_maxEntropyTreePMF hnt
  have huStar : μStar ∈ usageCone G βw := maxEntropyTreePMF_mem_usageCone G βw
  have hinf : minDetInf G βw = Real.exp (treeEntropy G μStar) :=
    minDetInf_eq_exp_treeEntropy_maxEntropyTreePMF hβ hnt
  have hg_tend := hseq.tendsto_scaleInvObj (by rw [hinf]; exact Real.exp_pos _)
  rw [hinf, Real.log_exp] at hg_tend
  have hkl_eq : (fun k ↦ treeKLDivergence G μStar (wustPMF G (σseq k))) =
      fun k ↦ scaleInvObj G βw (σseq k) - treeEntropy G μStar := funext fun k ↦ by
    linarith [(scaleInvObj_eq_treeEntropy_add_treeKLDivergence hμStar huStar (hseq.1 k).1).2]
  have hkl_tend : Tendsto (fun k ↦ treeKLDivergence G μStar (wustPMF G (σseq k))) atTop (𝓝 0) := by
    rw [hkl_eq]; simpa [sub_self] using hg_tend.sub_const (treeEntropy G μStar)
  exact tendsto_of_tendsto_treeKLDivergence hμStar
    (fun _ hγ ↦ maxEntropyTreePMF_of_notMem G βw hγ)
    (fun k ↦ isPosTreePMF_wustPMF hG (hseq.1 k).1) (fun k _ hγ ↦ wustPMF_of_notMem G _ hγ)
    hkl_tend

/-- Scaling edge weights by `c > 0` leaves `wustPMF G` invariant on finite multigraphs. -/
theorem wustPMF_mul_pos [Finite V(G)] [Finite E(G)] {c : ℝ} (hc : 0 < c) (σ : β → ℝ) :
    wustPMF G (fun e ↦ c * σ e) = wustPMF G σ := by
  have hc_pow : c ^ (V(G).ncard - 1) ≠ 0 := (pow_pos hc _).ne'
  funext γ; by_cases hγ : γ ∈ G.spanningTreeSets
  · rw [wustPMF_of_mem G _ hγ, wustPMF_of_mem G _ hγ, treeWeight_mul_const (G := G) c σ hγ,
      treeWeightSum_mul_const (G := G) c σ, mul_div_mul_left _ _ hc_pow]
  · simp [hγ]

/-- `normalizeEdgeWeights G` preserves `wustPMF G` on positive edge weights. -/
theorem wustPMF_normalizeEdgeWeights [Finite V(G)] [Finite E(G)] (βw : β → ℝ) {σ : β → ℝ}
    (hσ : IsPosEdgeWeights G σ) : wustPMF G (normalizeEdgeWeights G βw σ) = wustPMF G σ := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hP_pos : 0 < ∏ᶠ f ∈ E(G), (σ f) ^ (βw f) := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hEfin]
    exact Finset.prod_pos fun f hf ↦ Real.rpow_pos_of_pos (hσ f (hEfin.mem_toFinset.mp hf)) _
  exact wustPMF_mul_pos (inv_pos.mpr hP_pos) σ

/-- **WUST--entropy characterization of determinant minimizers.** On a finite connected loopless
multigraph with positive edge PMF `βw`, `σ` minimizes the minimum determinant problem iff
`σ ∈ minDetFeasible G βw` and `wustPMF G σ = maxEntropyTreePMF G βw`. -/
theorem isMinDetMinimizer_iff_wustPMF_eq_maxEntropyTreePMF [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw σ : β → ℝ} (hβ : IsPosEdgePMF G βw) :
    IsMinDetMinimizer G βw σ ↔
      σ ∈ minDetFeasible G βw ∧ wustPMF G σ = maxEntropyTreePMF G βw := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hfeas, hwust⟩ ↦ ?_⟩
  · have hhom := (hmin.isStrictlyBetaHomogeneous hG hβ.isEdgePMF).isBetaHomogeneous hG
    have hseq : IsMinDetMinSeq G βw (fun _ ↦ σ) := ⟨fun _ ↦ hmin.1, by
      dsimp only; rw [(isMinDetMinimizer_iff_eq_minDetInf.mp hmin).2]; exact tendsto_const_nhds⟩
    exact ⟨hmin.1, tendsto_const_nhds_iff.mp (hseq.tendsto_wustPMF hG hβ hhom)⟩
  · refine (isMinDetMinimizer_iff_edgeUsage_wustPMF hG hβ.isEdgePMF).mpr ⟨hfeas, fun e he ↦ ?_⟩
    have hwust_pmf := isPosTreePMF_wustPMF hG hfeas.1
    have hcone : wustPMF G σ ∈ usageCone G βw := hwust ▸ maxEntropyTreePMF_mem_usageCone G βw
    rw [((mem_usageCone_iff G βw (wustPMF G σ)).mp hcone).2 e he, hwust_pmf.2, mul_one]

/-- **WUST--entropy characterization of unconstrained minimizers of `g(σ)`.** Positive edge weights
`σ` minimize `scaleInvObj G βw` over `IsPosEdgeWeights G` iff `wustPMF G σ = maxEntropyTreePMF`. -/
theorem isMinOn_scaleInvObj_iff_wustPMF_eq_maxEntropyTreePMF [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hG : G.Connected) {βw σ : β → ℝ} (hβ : IsPosEdgePMF G βw)
    (hσ : IsPosEdgeWeights G σ) :
    (∀ σ', IsPosEdgeWeights G σ' → scaleInvObj G βw σ ≤ scaleInvObj G βw σ') ↔
      wustPMF G σ = maxEntropyTreePMF G βw := by
  rw [isMinOn_scaleInvObj_iff_isMinDetMinimizer_normalizeEdgeWeights hG hβ.isEdgePMF hσ,
    isMinDetMinimizer_iff_wustPMF_eq_maxEntropyTreePMF hG hβ,
    wustPMF_normalizeEdgeWeights (G := G) βw hσ]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨normalizeEdgeWeights_mem_minDetFeasible hβ.isEdgePMF hσ, h⟩⟩

end MinimizingSequences

/-! ### 3. Intended-Domain Non-Vacuity Witness on the Two-Edge Digon -/

section Witnesses

/-- Joint intended-domain witness on the connected, loopless, non-tree two-edge digon
`Graph.banana false true Set.univ`: `usageCone` is nontrivial, all spanning trees are `β`-fair,
`maxEntropyTreePMF` coincides with the uniform `wustPMF (fun _ ↦ 1)` with entropy `log 2`, and
`minDetInf = exp(log 2) = 2`. -/
theorem exists_digon_maxEntropyTreePMF_and_duality :
    let G : Graph Bool Bool := Graph.banana false true Set.univ
    IsUsageConeNontrivial G (uniformEdgePMF G) ∧
      fairTrees G (uniformEdgePMF G) = G.spanningTreeSets ∧
      maxEntropyTreePMF G (uniformEdgePMF G) = wustPMF G (fun _ ↦ 1) ∧
      treeEntropy G (maxEntropyTreePMF G (uniformEdgePMF G)) = Real.log 2 ∧
      minDetInf G (uniformEdgePMF G) = 2 := by
  intro G
  have hV : V(G) = {false, true} := by ext x; simp [G]
  have hE : E(G) = {false, true} := by ext e; cases e <;> simp [G]
  have hVcard : V(G).ncard = 2 := by rw [hV, Set.ncard_pair Bool.false_ne_true]
  have hEcard : E(G).ncard = 2 := by rw [hE, Set.ncard_pair Bool.false_ne_true]
  have hconn : G.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana (univ_nonempty (α := Bool)))
  let _ : G.Loopless := ⟨fun e x hloop ↦ by
    rw [← isLink_self_iff] at hloop; simp only [G, banana_isLink, mem_univ, true_and] at hloop
    rcases hloop with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact Bool.false_ne_true (by simp_all)⟩
  have hposPMF := isPosEdgePMF_uniformEdgePMF (G := G) ⟨false, by simp [G]⟩
  have hst : G.spanningTreeSets = {{false}, {true}} := by
    ext T; rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
    simp only [mem_insert_iff, mem_singleton_iff]; refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
      cases e <;> [exact Or.inl rfl; exact Or.inr rfl]
    · have htr : ∀ c : Bool, G.restrict {c} = Graph.banana false true {c} :=
        fun c ↦ by ext <;> simp [G]
      rcases h with rfl | rfl <;> exact ⟨by simp [G],
        by rw [htr]; exact (isTree_banana_singleton Bool.false_ne_true _).connected,
        by rw [Set.ncard_singleton, hVcard]⟩
  have hpair_ne : ({false} : Set Bool) ≠ {true} := fun h ↦ by simpa using Set.ext_iff.mp h false
  have htw1 : treeWeightSum G (fun _ ↦ (1 : ℝ)) = 2 := by
    rw [treeWeightSum_one G, spanningTreeCount_def, hst, Set.ncard_pair hpair_ne]; norm_num
  have hmin1 : IsMinDetMinimizer G (uniformEdgePMF G) (fun _ ↦ (1 : ℝ)) :=
    (isMinDetMinimizer_iff_edgeUsage_wustPMF hconn hposPMF.isEdgePMF).mpr
      ⟨one_mem_minDetFeasible G _, fun e _ ↦ by
        rw [edgeUsage_wustPMF_eq_div (G := G), htw1, hVcard, uniformEdgePMF_apply, hEcard, hst,
          finsum_mem_pair hpair_ne]; cases e <;> simp <;> norm_num⟩
  have hinf : minDetInf G (uniformEdgePMF G) = 2 := by
    linarith [(isMinDetMinimizer_iff_eq_minDetInf.mp hmin1).2]
  have hnt : IsUsageConeNontrivial G (uniformEdgePMF G) :=
    (isUsageConeNontrivial_iff_isBetaHomogeneous hconn hposPMF.isEdgePMF).mpr
      ((hmin1.isStrictlyBetaHomogeneous hconn hposPMF.isEdgePMF).isBetaHomogeneous hconn)
  have hwust : wustPMF G (fun _ ↦ 1) = maxEntropyTreePMF G (uniformEdgePMF G) :=
    ((isMinDetMinimizer_iff_wustPMF_eq_maxEntropyTreePMF hconn hposPMF).mp hmin1).2
  have hfair : fairTrees G (uniformEdgePMF G) = G.spanningTreeSets := by
    rw [← treeSupport_maxEntropyTreePMF_eq_fairTrees, ← hwust]
    have hpos_tree := isPosTreePMF_wustPMF hconn (fun _ _ ↦ zero_lt_one)
    ext γ; simp only [mem_treeSupport_iff]
    exact ⟨fun h ↦ h.1, fun hγ ↦ ⟨hγ, (hpos_tree.1 γ hγ).ne'⟩⟩
  have hent : treeEntropy G (maxEntropyTreePMF G (uniformEdgePMF G)) = Real.log 2 := by
    have hexp := hinf ▸ minDetInf_eq_exp_treeEntropy_maxEntropyTreePMF hposPMF hnt
    simpa [Real.log_exp, eq_comm] using congrArg Real.log hexp
  exact ⟨hnt, hfair, hwust.symm, hent, hinf⟩

end Witnesses
end Papers.arxiv_2404_06363
end
