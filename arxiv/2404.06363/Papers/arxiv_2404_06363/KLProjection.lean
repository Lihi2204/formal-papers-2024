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

public import Papers.arxiv_2404_06363.Density

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# KL Edge Projection, Tree Length, and Homogeneity--Density Equivalence

This module develops the Kullback--Leibler edge-projection optimization problem, weighted
spanning-tree `v`-length optimality conditions, argmax-component `μ*`-restriction, and the
equivalence between `β`-density and `β`-homogeneity on finite connected loopless multigraphs
(`Graph α β`) from `arXiv:2404.06363` (`main.tex`), proved
unconditionally under standard Lean axioms:

1. **KL edge-projection problem, weighted tree length, and homogeneity--density equivalence**:
   `klBetaFeasible`, `klBetaObj`, `treeLength`, `exists_klBeta_minimizer`,
   `klBeta_minimizer_unique`, `klBeta_minimizer_treeLength_le_and_eq`,
   `exists_argmax_component_hasRestrictionProperty`, `isBetaDense_iff_isBetaHomogeneous`, and
   `isDense_iff_isHomogeneous`.
2. **Intended-domain non-vacuity and separation witness**:
   `exists_digon_strictlyDense_and_degenerate_betaDense_witness`.

## Main declarations

* `klBetaFeasible`, `mem_klBetaFeasible_iff`, `klBetaObj`, `klBetaObj_def`,
  `klBetaObj_self_le`, `klBetaObj_eq_self_iff`, `exists_klBeta_minimizer`,
  `klBeta_minimizer_unique`:
  KL edge-projection problem, Gibbs' inequality, and existence/uniqueness of the optimal edge PMF.
* `treeLength`, `treeLength_def`, `treeLength_eq_finsum_mem`,
  `klBeta_minimizer_treeLength_le_and_eq`, `exists_argmax_component_hasRestrictionProperty`:
  `v`-length first-order optimality conditions and argmax-component `μ*`-restriction.
* `betaDensity_le_of_isTreePMF`, `betaDensity_eq_iff_hasRestrictionProperty`,
  `isBetaDense_iff_isBetaHomogeneous`, `isDense_iff_isHomogeneous`:
  subgraph `β`-density bounds under spanning-tree marginals and equivalence of `β`-density with
  `β`-homogeneity.
* `exists_digon_strictlyDense_and_degenerate_betaDense_witness`:
  intended-domain witness on the two-edge digon separating `IsBetaDense` from
  `IsStrictlyBetaDense` under degenerate edge weights while witnessing strict `1`-density.

## Source correspondence

Source file: `main.tex` (`arXiv:2404.06363`):

* `\label{eq:KL-beta}`, `\label{lem:hat-beta-restricts}`
  (lines 968--1040): `klBetaFeasible`, `klBetaObj`, `klBetaObj_self_le`,
  `klBetaObj_eq_self_iff`, `exists_klBeta_minimizer`, `klBeta_minimizer_unique`, `treeLength`,
  `klBeta_minimizer_treeLength_le_and_eq`, `exists_argmax_component_hasRestrictionProperty`.
* `\label{lem:homog-density}`, `\label{lem:dense-is-homogeneous}` (lines 582--584, 1043--1078):
  `betaDensity_le_of_isTreePMF`, `betaDensity_eq_iff_hasRestrictionProperty`,
  `isBetaDense_iff_isBetaHomogeneous`, `isDense_iff_isHomogeneous`.

## Formalization Notes

None.
-/

public section

open Filter Graph Set Topology
open scoped Graph

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. KL Edge Projection, `treeLength`, and Homogeneity--Density Equivalence -/

section KLProjectionAndEquivalence

variable {α : Type u} {β : Type v} {G H : Graph α β}

/-- Feasible set of the KL edge-projection problem: pairs `(βhat, μhat)` where `βhat` is a
strictly positive edge PMF on `G`, `μhat` is a spanning-tree PMF on `G`, and
`βhat(e) = η_{μhat}(e) / (|V(G)| - 1)` for all `e ∈ E(G)`. -/
def klBetaFeasible (G : Graph α β) : Set ((β → ℝ) × (Set β → ℝ)) :=
  {p | IsPosEdgePMF G p.1 ∧ IsTreePMF G p.2 ∧
    ∀ e ∈ E(G), p.1 e = edgeUsage G p.2 e / ((V(G).ncard : ℝ) - 1)}

/-- Membership characterization for `klBetaFeasible`. -/
@[simp, grind =] theorem mem_klBetaFeasible_iff (G : Graph α β) (p : (β → ℝ) × (Set β → ℝ)) :
    p ∈ klBetaFeasible G ↔ IsPosEdgePMF G p.1 ∧ IsTreePMF G p.2 ∧
      ∀ e ∈ E(G), p.1 e = edgeUsage G p.2 e / ((V(G).ncard : ℝ) - 1) := Iff.rfl

/-- Cross-entropy objective `- ∑_{e ∈ E(G)} βw(e) log(βhat(e))` of the KL edge-projection
problem. -/
noncomputable def klBetaObj (G : Graph α β) (βw βhat : β → ℝ) : ℝ :=
  - ∑ᶠ e ∈ E(G), βw e * Real.log (βhat e)

/-- Definitional expansion of `klBetaObj`. -/
theorem klBetaObj_def (G : Graph α β) (βw βhat : β → ℝ) :
    klBetaObj G βw βhat = - ∑ᶠ e ∈ E(G), βw e * Real.log (βhat e) := by rfl

private lemma klBetaObj_sub_self_eq_sum [Finite E(G)] {βw βhat : β → ℝ}
    (hβ : IsPosEdgePMF G βw) (hβhat : IsPosEdgePMF G βhat) :
    klBetaObj G βw βhat - klBetaObj G βw βw =
      ∑ e ∈ (Set.toFinite E(G)).toFinset,
        βw e * (βhat e / βw e - 1 - Real.log (βhat e / βw e)) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  obtain ⟨hβ_pos, hβ_sum⟩ := (isPosEdgePMF_iff G βw).mp hβ
  obtain ⟨hβhat_pos, hβhat_sum⟩ := (isPosEdgePMF_iff G βhat).mp hβhat
  have hsum_diff : ∑ e ∈ hEfin.toFinset, (βhat e - βw e) = 0 := by
    rw [Finset.sum_sub_distrib, ← finsum_mem_eq_finite_toFinset_sum _ hEfin,
      ← finsum_mem_eq_finite_toFinset_sum _ hEfin, hβhat_sum, hβ_sum, sub_self]
  rw [klBetaObj_def, klBetaObj_def, finsum_mem_eq_finite_toFinset_sum _ hEfin,
    finsum_mem_eq_finite_toFinset_sum _ hEfin, neg_sub_neg, ← Finset.sum_sub_distrib,
    ← zero_add (∑ x ∈ hEfin.toFinset, _), ← hsum_diff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have heG := hEfin.mem_toFinset.mp he
  have hbw_ne : (βw e) ≠ 0 := (hβ_pos e heG).ne'
  have hbhat_ne : (βhat e) ≠ 0 := (hβhat_pos e heG).ne'
  rw [Real.log_div hbhat_ne hbw_ne]
  field_simp [hbw_ne]
  ring

/-- **Gibbs' inequality on `E(G)`**: for strictly positive edge PMFs `βw` and `βhat` on a
finite-edge multigraph `G`, `klBetaObj G βw βw ≤ klBetaObj G βw βhat`. -/
theorem klBetaObj_self_le [Finite E(G)] {βw βhat : β → ℝ}
    (hβ : IsPosEdgePMF G βw) (hβhat : IsPosEdgePMF G βhat) :
    klBetaObj G βw βw ≤ klBetaObj G βw βhat := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  obtain ⟨hβ_pos, -⟩ := (isPosEdgePMF_iff G βw).mp hβ
  obtain ⟨hβhat_pos, -⟩ := (isPosEdgePMF_iff G βhat).mp hβhat
  suffices 0 ≤ klBetaObj G βw βhat - klBetaObj G βw βw by linarith
  rw [klBetaObj_sub_self_eq_sum hβ hβhat]
  refine Finset.sum_nonneg fun e he ↦ ?_
  have heG := hEfin.mem_toFinset.mp he
  have hdiv_pos : 0 < βhat e / βw e := div_pos (hβhat_pos e heG) (hβ_pos e heG)
  have hlog := Real.log_le_sub_one_of_pos hdiv_pos
  exact mul_nonneg (hβ_pos e heG).le (by linarith)

/-- **Equality in Gibbs' inequality on `E(G)`**: for strictly positive edge PMFs `βw` and `βhat`
on a finite-edge multigraph `G`, `klBetaObj G βw βhat = klBetaObj G βw βw` holds iff `βhat` and
`βw` agree on `E(G)`. -/
theorem klBetaObj_eq_self_iff [Finite E(G)] {βw βhat : β → ℝ}
    (hβ : IsPosEdgePMF G βw) (hβhat : IsPosEdgePMF G βhat) :
    klBetaObj G βw βhat = klBetaObj G βw βw ↔ ∀ e ∈ E(G), βhat e = βw e := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  obtain ⟨hβ_pos, -⟩ := (isPosEdgePMF_iff G βw).mp hβ
  obtain ⟨hβhat_pos, -⟩ := (isPosEdgePMF_iff G βhat).mp hβhat
  rw [← sub_eq_zero, klBetaObj_sub_self_eq_sum hβ hβhat,
    Finset.sum_eq_zero_iff_of_nonneg fun e he ↦ by
      have heG := hEfin.mem_toFinset.mp he
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hβhat_pos e heG) (hβ_pos e heG))
      exact mul_nonneg (hβ_pos e heG).le (by linarith)]
  refine ⟨fun hall e heG ↦ ?_, fun heq e he ↦ ?_⟩
  · have h0 := hall e (hEfin.mem_toFinset.mpr heG)
    have hterm0 : βhat e / βw e - 1 - Real.log (βhat e / βw e) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (hβ_pos e heG).ne'
    by_contra hne
    have hdiv_ne : βhat e / βw e ≠ 1 :=
      fun h1 ↦ hne ((div_eq_one_iff_eq (hβ_pos e heG).ne').mp h1)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hβhat_pos e heG) (hβ_pos e heG)) hdiv_ne
    linarith
  · rw [heq e (hEfin.mem_toFinset.mp he), div_self (hβ_pos e (hEfin.mem_toFinset.mp he)).ne',
      sub_self, Real.log_one, sub_zero, mul_zero]

private lemma exists_wustOne_klBetaFeasible [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) (hE : E(G).Nonempty) :
    let μ₀ : Set β → ℝ := wustPMF G (fun _ ↦ (1 : ℝ))
    let β₀ : β → ℝ := fun e ↦ edgeUsage G μ₀ e / ((V(G).ncard : ℝ) - 1)
    (β₀, μ₀) ∈ klBetaFeasible G := by
  intro μ₀ β₀
  have hσ₁ : IsPosEdgeWeights G (fun _ ↦ (1 : ℝ)) :=
    (isPosEdgeWeights_iff G _).mpr fun _ _ ↦ one_pos
  have hμ₀_pos : IsPosTreePMF G μ₀ := isPosTreePMF_wustPMF hG hσ₁
  have hβ₀_pmf : IsEdgePMF G β₀ := isEdgePMF_edgeUsage_div hG hE hμ₀_pos.isTreePMF
  have hVG_pos : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := hβ₀_pmf.ncard_vertexSet_sub_one_pos hG
  have hΓfin := G.finite_spanningTreeSets
  refine (mem_klBetaFeasible_iff G (β₀, μ₀)).mpr
    ⟨(isPosEdgePMF_iff G β₀).mpr ⟨fun e he ↦ ?_, (isEdgePMF_iff G β₀).mp hβ₀_pmf |>.2⟩,
      hμ₀_pos.isTreePMF, fun _ _ ↦ rfl⟩
  obtain ⟨γ₀, hγ₀, heγ₀⟩ := exists_mem_spanningTreeSets_of_mem_edgeSet hG he
  refine div_pos ?_ hVG_pos
  rw [edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
  have hpos₀ : 0 < edgeUsageMatrix G γ₀ e * μ₀ γ₀ := by
    rw [edgeUsageMatrix_of_mem G heγ₀, one_mul]
    exact ((isPosTreePMF_iff G μ₀).mp hμ₀_pos).1 γ₀ hγ₀
  exact lt_of_lt_of_le hpos₀ (Finset.single_le_sum
    (fun γ hγ ↦ mul_nonneg (edgeUsageMatrix_nonneg G γ e)
      (((isPosTreePMF_iff G μ₀).mp hμ₀_pos).1 γ (hΓfin.mem_toFinset.mp hγ)).le)
    (hΓfin.mem_toFinset.mpr hγ₀))

private lemma treePMF_le_one {G : Graph α β} [Finite E(G)] {μ : Set β → ℝ} (hμ : IsTreePMF G μ)
    {γ : Set β} (hγ : γ ∈ G.spanningTreeSets) : μ γ ≤ 1 := by
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨hμ_nn, hμ_sum⟩ := (isTreePMF_iff G μ).mp hμ
  rw [← hμ_sum, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
  exact Finset.single_le_sum (fun γ' hγ' ↦ hμ_nn γ' (hΓfin.mem_toFinset.mp hγ'))
    (hΓfin.mem_toFinset.mpr hγ)

private lemma edgeUsage_finsum_eq_finset_sum (G : Graph α β) [Finite E(G)]
    (m : G.finite_spanningTreeSets.toFinset → ℝ) (e : β) :
    edgeUsage G
        (fun γ ↦ if h : γ ∈ G.finite_spanningTreeSets.toFinset then m ⟨γ, h⟩ else 0) e =
      ∑ γ : G.finite_spanningTreeSets.toFinset, edgeUsageMatrix G γ.1 e * m γ := by
  have hΓfin := G.finite_spanningTreeSets
  rw [edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
    ← Finset.sum_attach hΓfin.toFinset]
  exact Finset.sum_congr rfl fun γ _ ↦ by simp [γ.2]

private lemma isClosed_simplex_finset {ι : Type*} [Fintype ι] :
    IsClosed (Set.Icc (0 : ι → ℝ) 1 ∩ {m | ∑ γ : ι, m γ = 1}) :=
  isClosed_Icc.inter (isClosed_eq
    (continuous_finsetSum Finset.univ fun γ _ ↦ continuous_apply γ) continuous_const)

private lemma isTreePMF_of_mem_simplex {G : Graph α β} [Finite E(G)]
    {m : G.finite_spanningTreeSets.toFinset → ℝ}
    (hm_nn : ∀ γ, 0 ≤ m γ) (hm_sum : ∑ γ, m γ = 1) :
    IsTreePMF G
      (fun γ ↦ if h : γ ∈ G.finite_spanningTreeSets.toFinset then m ⟨γ, h⟩ else 0) := by
  have hΓfin := G.finite_spanningTreeSets
  refine (isTreePMF_iff G _).mpr ⟨fun γ hγ ↦ ?_, ?_⟩
  · have hγ' := hΓfin.mem_toFinset.mpr hγ
    simpa only [hγ', ↓reduceDIte] using hm_nn ⟨γ, hγ'⟩
  · rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin, ← Finset.sum_attach hΓfin.toFinset]
    simpa [Subtype.coe_prop] using hm_sum

private lemma edgeUsage_restrict_eq_self (G : Graph α β) [Finite E(G)] (μ : Set β → ℝ) (e : β) :
    edgeUsage G (fun γ ↦ if _ : γ ∈ G.finite_spanningTreeSets.toFinset then μ γ else 0) e =
      edgeUsage G μ e := by
  have hΓfin := G.finite_spanningTreeSets
  rw [edgeUsage_def, edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
    finsum_mem_eq_finite_toFinset_sum _ hΓfin]
  exact Finset.sum_congr rfl fun γ hγ ↦ by simp [show γ ∈ hΓfin.toFinset from hγ]

/-- **Existence of a minimizer for the KL edge-projection problem**: for any strictly positive
edge PMF `βw` on a finite connected loopless multigraph `G`, there exists `p ∈ klBetaFeasible G`
minimizing `q ↦ klBetaObj G βw q.1` over `klBetaFeasible G`. -/
theorem exists_klBeta_minimizer [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsPosEdgePMF G βw) :
    ∃ p ∈ klBetaFeasible G,
      ∀ q ∈ klBetaFeasible G, klBetaObj G βw p.1 ≤ klBetaObj G βw q.1 := by
  classical
  have hE : E(G).Nonempty := hβ.isEdgePMF.edgeSet_nonempty
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨hβ_pos, -⟩ := (isPosEdgePMF_iff G βw).mp hβ
  let μ₀ : Set β → ℝ := wustPMF G (fun _ ↦ (1 : ℝ))
  let β₀ : β → ℝ := fun e ↦ edgeUsage G μ₀ e / ((V(G).ncard : ℝ) - 1)
  obtain ⟨hβ₀_pos, hμ₀_pmf, _⟩ := (mem_klBetaFeasible_iff G (β₀, μ₀)).mp
    (exists_wustOne_klBetaFeasible hG hE)
  let C₀ : ℝ := klBetaObj G βw β₀
  let δ : β → ℝ := fun e ↦ min (β₀ e) (Real.exp (-C₀ / βw e))
  have hδ_pos : ∀ e ∈ E(G), 0 < δ e := fun e he ↦
    lt_min ((isPosEdgePMF_iff G β₀).mp hβ₀_pos |>.1 e he) (Real.exp_pos _)
  let ι := hΓfin.toFinset
  let μOf : (ι → ℝ) → Set β → ℝ := fun m γ ↦ if h : γ ∈ ι then m ⟨γ, h⟩ else 0
  let βOf : (ι → ℝ) → β → ℝ := fun m e ↦ edgeUsage G (μOf m) e / ((V(G).ncard : ℝ) - 1)
  have hβOf_sum : ∀ m : ι → ℝ, ∀ e : β,
      βOf m e = (∑ γ : ι, edgeUsageMatrix G γ.1 e * m γ) / ((V(G).ncard : ℝ) - 1) :=
    fun m e ↦ by
      dsimp only [βOf, μOf]; rw [edgeUsage_finsum_eq_finset_sum G m e]
  have hcont_βOf : ∀ e : β, Continuous (fun m : ι → ℝ ↦ βOf m e) := fun e ↦ by
    simp_rw [hβOf_sum]
    exact (continuous_finsetSum Finset.univ fun γ _ ↦
      continuous_const.mul (continuous_apply γ)).div_const _
  let K : Set (ι → ℝ) :=
    (Set.Icc 0 1 ∩ {m | ∑ γ : ι, m γ = 1}) ∩ ⋂ e ∈ hEfin.toFinset, {m | δ e ≤ βOf m e}
  have hK_compact : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_simplex_finset.inter
      (isClosed_biInter fun e _ ↦ isClosed_le continuous_const (hcont_βOf e)))
    (inter_subset_left.trans inter_subset_left)
  have hmk_mem : ∀ {μ : Set β → ℝ}, IsTreePMF G μ →
      (∀ e ∈ E(G), δ e ≤ edgeUsage G μ e / ((V(G).ncard : ℝ) - 1)) →
        (fun γ : ι ↦ μ γ.1) ∈ K := by
    intro μ hμ hlb
    obtain ⟨hμ_nn, hμ_sum⟩ := (isTreePMF_iff G μ).mp hμ
    refine ⟨⟨⟨fun γ ↦ hμ_nn γ.1 (hΓfin.mem_toFinset.mp γ.2),
      fun γ ↦ treePMF_le_one hμ (hΓfin.mem_toFinset.mp γ.2)⟩, ?_⟩,
      mem_iInter₂.mpr fun e he ↦ ?_⟩
    · change ∑ γ : ι, μ γ.1 = 1
      rw [Finset.sum_coe_sort ι μ, ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, hμ_sum]
    · change δ e ≤ edgeUsage G (μOf fun γ ↦ μ γ.1) e / ((V(G).ncard : ℝ) - 1)
      rw [show (μOf fun γ ↦ μ γ.1) = (fun γ ↦ if _ : γ ∈ ι then μ γ else 0) from rfl,
        edgeUsage_restrict_eq_self G μ e]
      exact hlb e (hEfin.mem_toFinset.mp he)
  let m₀ : ι → ℝ := fun γ ↦ μ₀ γ.1
  have hm₀_K : m₀ ∈ K := hmk_mem hμ₀_pmf fun e _ ↦ min_le_left _ _
  let objM : (ι → ℝ) → ℝ := fun m ↦ klBetaObj G βw (βOf m)
  have hcont_obj : ContinuousOn objM K := by
    have heq : objM = fun m ↦ - ∑ e ∈ hEfin.toFinset, βw e * Real.log (βOf m e) :=
      funext fun m ↦ by
        dsimp only [objM]; rw [klBetaObj_def, finsum_mem_eq_finite_toFinset_sum _ hEfin]
    rw [heq]
    refine ContinuousOn.neg (continuousOn_finsetSum hEfin.toFinset fun e he ↦
      continuousOn_const.mul (ContinuousOn.log (hcont_βOf e).continuousOn fun m hm ↦ ?_))
    exact (lt_of_lt_of_le (hδ_pos e (hEfin.mem_toFinset.mp he)) (mem_iInter₂.mp hm.2 e he)).ne'
  obtain ⟨mStar, hmStar_K, hmStar_min⟩ := hK_compact.exists_isMinOn ⟨m₀, hm₀_K⟩ hcont_obj
  have hμStar_pmf : IsTreePMF G (μOf mStar) :=
    isTreePMF_of_mem_simplex hmStar_K.1.1.1 hmStar_K.1.2
  have hβStar_pos : IsPosEdgePMF G (βOf mStar) :=
    (isPosEdgePMF_iff G (βOf mStar)).mpr ⟨fun e he ↦ lt_of_lt_of_le (hδ_pos e he)
      (mem_iInter₂.mp hmStar_K.2 e (hEfin.mem_toFinset.mpr he)),
      (isEdgePMF_iff G (βOf mStar)).mp (isEdgePMF_edgeUsage_div hG hE hμStar_pmf) |>.2⟩
  refine ⟨(βOf mStar, μOf mStar),
    (mem_klBetaFeasible_iff G _).mpr ⟨hβStar_pos, hμStar_pmf, fun _ _ ↦ rfl⟩, fun q hq ↦ ?_⟩
  obtain ⟨hq_pos, hq_tree, hq_rel⟩ := (mem_klBetaFeasible_iff G q).mp hq
  obtain ⟨hq_epos, hq_esum⟩ := (isPosEdgePMF_iff G q.1).mp hq_pos
  by_cases hleC : klBetaObj G βw q.1 ≤ C₀
  · have hmq_K : (fun γ : ι ↦ q.2 γ.1) ∈ K := hmk_mem hq_tree fun e heG ↦ by
      rw [← hq_rel e heG]
      refine le_trans (min_le_right _ _) ?_
      have hq_le_one : ∀ f ∈ E(G), q.1 f ≤ 1 := fun f hf ↦ by
        rw [← hq_esum, finsum_mem_eq_finite_toFinset_sum _ hEfin]
        exact Finset.single_le_sum (fun f' hf' ↦ (hq_epos f' (hEfin.mem_toFinset.mp hf')).le)
          (hEfin.mem_toFinset.mpr hf)
      have hterm_le : - (βw e * Real.log (q.1 e)) ≤ klBetaObj G βw q.1 := by
        rw [klBetaObj_def, finsum_mem_eq_finite_toFinset_sum _ hEfin, ← Finset.sum_neg_distrib]
        exact Finset.single_le_sum (fun f hf ↦ by
          have hfG := hEfin.mem_toFinset.mp hf
          exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hβ_pos f hfG).le
            (Real.log_nonpos (hq_epos f hfG).le (hq_le_one f hfG))))
          (hEfin.mem_toFinset.mpr heG)
      have hlog_ge : -C₀ / βw e ≤ Real.log (q.1 e) := by
        rw [div_le_iff₀ (hβ_pos e heG)]; linarith
      simpa only [Real.exp_log (hq_epos e heG)] using Real.exp_le_exp.mpr hlog_ge
    have hmin_q : objM mStar ≤ objM (fun γ ↦ q.2 γ.1) := hmStar_min hmq_K
    have hobj_eq : objM (fun γ ↦ q.2 γ.1) = klBetaObj G βw q.1 := by
      dsimp only [objM]
      rw [klBetaObj_def, klBetaObj_def, finsum_mem_eq_finite_toFinset_sum _ hEfin,
        finsum_mem_eq_finite_toFinset_sum _ hEfin]
      congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_
      have heG := hEfin.mem_toFinset.mp he
      change βw e * Real.log (edgeUsage G (μOf fun γ ↦ q.2 γ.1) e / ((V(G).ncard : ℝ) - 1)) = _
      rw [show (μOf fun γ ↦ q.2 γ.1) = (fun γ ↦ if _ : γ ∈ ι then q.2 γ else 0) from rfl,
        edgeUsage_restrict_eq_self G q.2 e, ← hq_rel e heG]
    exact hobj_eq ▸ hmin_q
  · have hmin_0 : objM mStar ≤ objM m₀ := hmStar_min hm₀_K
    have hobj_0 : objM m₀ = C₀ := by
      dsimp only [objM, C₀, β₀, βOf]
      rw [klBetaObj_def, klBetaObj_def, finsum_mem_eq_finite_toFinset_sum _ hEfin,
        finsum_mem_eq_finite_toFinset_sum _ hEfin]
      congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [show μOf m₀ = (fun γ ↦ if _ : γ ∈ ι then μ₀ γ else 0) from rfl,
        edgeUsage_restrict_eq_self G μ₀ e]
    linarith

/-- **Uniqueness of the optimal edge PMF in the KL edge-projection problem**: any two minimizers
`p, q ∈ klBetaFeasible G` of `r ↦ klBetaObj G βw r.1` agree on `E(G)`. -/
theorem klBeta_minimizer_unique [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsPosEdgePMF G βw)
    {p q : (β → ℝ) × (Set β → ℝ)} (hp : p ∈ klBetaFeasible G) (hq : q ∈ klBetaFeasible G)
    (hp_min : ∀ r ∈ klBetaFeasible G, klBetaObj G βw p.1 ≤ klBetaObj G βw r.1)
    (hq_min : ∀ r ∈ klBetaFeasible G, klBetaObj G βw q.1 ≤ klBetaObj G βw r.1) :
    ∀ e ∈ E(G), p.1 e = q.1 e := by
  have hVG_pos : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := hβ.isEdgePMF.ncard_vertexSet_sub_one_pos hG
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨hβ_pos, -⟩ := (isPosEdgePMF_iff G βw).mp hβ
  obtain ⟨hp_pos, hp_tree, hp_rel⟩ := (mem_klBetaFeasible_iff G p).mp hp
  obtain ⟨hq_pos, hq_tree, hq_rel⟩ := (mem_klBetaFeasible_iff G q).mp hq
  obtain ⟨hp_epos, hp_esum⟩ := (isPosEdgePMF_iff G p.1).mp hp_pos
  obtain ⟨hq_epos, hq_esum⟩ := (isPosEdgePMF_iff G q.1).mp hq_pos
  obtain ⟨hp_tnn, hp_tsum⟩ := (isTreePMF_iff G p.2).mp hp_tree
  obtain ⟨hq_tnn, hq_tsum⟩ := (isTreePMF_iff G q.2).mp hq_tree
  let βm : β → ℝ := fun e ↦ (p.1 e + q.1 e) / 2
  let μm : Set β → ℝ := fun γ ↦ (p.2 γ + q.2 γ) / 2
  have hμm_tree : IsTreePMF G μm := by
    refine (isTreePMF_iff G μm).mpr
      ⟨fun γ hγ ↦ by dsimp [μm]; linarith [hp_tnn γ hγ, hq_tnn γ hγ], ?_⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]
    have hp1 := hp_tsum; have hq1 := hq_tsum
    rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin] at hp1 hq1
    dsimp only [μm]; rw [← Finset.sum_div, Finset.sum_add_distrib, hp1, hq1]; norm_num
  have hβm_pos : IsPosEdgePMF G βm := by
    refine (isPosEdgePMF_iff G βm).mpr
      ⟨fun e he ↦ by dsimp [βm]; linarith [hp_epos e he, hq_epos e he], ?_⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ hEfin]
    have hp1 := hp_esum; have hq1 := hq_esum
    rw [finsum_mem_eq_finite_toFinset_sum _ hEfin] at hp1 hq1
    dsimp only [βm]; rw [← Finset.sum_div, Finset.sum_add_distrib, hp1, hq1]; norm_num
  have hm_feas : (βm, μm) ∈ klBetaFeasible G := by
    refine (mem_klBetaFeasible_iff G (βm, μm)).mpr ⟨hβm_pos, hμm_tree, fun e he ↦ ?_⟩
    have husage : edgeUsage G μm e = (edgeUsage G p.2 e + edgeUsage G q.2 e) / 2 := by
      rw [edgeUsage_def, edgeUsage_def, edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
        finsum_mem_eq_finite_toFinset_sum _ hΓfin, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
        ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun γ _ ↦ by dsimp only [μm]; ring
    dsimp only [βm]; rw [husage, hp_rel e he, hq_rel e he]; ring
  have h_eq_val : klBetaObj G βw p.1 = klBetaObj G βw q.1 :=
    le_antisymm (hp_min q hq) (hq_min p hp)
  have hle_mid : klBetaObj G βw p.1 ≤ klBetaObj G βw βm := hp_min (βm, μm) hm_feas
  have hsum_nonneg : ∀ e ∈ E(G), Real.log (p.1 e) + Real.log (q.1 e) ≤ 2 * Real.log (βm e) := by
    intro e he; have hp_e := hp_epos e he; have hq_e := hq_epos e he
    have hlog_le := Real.log_le_log (mul_pos hp_e hq_e)
      (by dsimp only [βm]; linarith [sq_nonneg (p.1 e - q.1 e)] : p.1 e * q.1 e ≤ (βm e) ^ 2)
    rwa [Real.log_mul hp_e.ne' hq_e.ne', Real.log_pow, Nat.cast_ofNat] at hlog_le
  intro e₀ he₀; by_contra hne
  have hstrict_e₀ : Real.log (p.1 e₀) + Real.log (q.1 e₀) < 2 * Real.log (βm e₀) := by
    have hp_e := hp_epos e₀ he₀; have hq_e := hq_epos e₀ he₀
    have hlog_lt := Real.log_lt_log (mul_pos hp_e hq_e) (by
      dsimp only [βm]; linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)] :
      p.1 e₀ * q.1 e₀ < (βm e₀) ^ 2)
    rwa [Real.log_mul hp_e.ne' hq_e.ne', Real.log_pow, Nat.cast_ofNat] at hlog_lt
  have hsum_lt := Finset.sum_lt_sum (fun e he ↦ mul_le_mul_of_nonneg_left
    (hsum_nonneg e (hEfin.mem_toFinset.mp he)) (hβ_pos e (hEfin.mem_toFinset.mp he)).le)
    ⟨e₀, hEfin.mem_toFinset.mpr he₀, mul_lt_mul_of_pos_left hstrict_e₀ (hβ_pos e₀ he₀)⟩
  have hrewrite : - ∑ e ∈ hEfin.toFinset, βw e * (2 * Real.log (βm e)) =
      2 * klBetaObj G βw βm := by
    rw [klBetaObj_def, finsum_mem_eq_finite_toFinset_sum _ hEfin, mul_neg, Finset.mul_sum,
      neg_inj]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  have hrewrite_pq : - ∑ e ∈ hEfin.toFinset, βw e * (Real.log (p.1 e) + Real.log (q.1 e)) =
      klBetaObj G βw p.1 + klBetaObj G βw q.1 := by
    rw [klBetaObj_def, klBetaObj_def, finsum_mem_eq_finite_toFinset_sum _ hEfin,
      finsum_mem_eq_finite_toFinset_sum _ hEfin]
    simp_rw [mul_add, Finset.sum_add_distrib]; ring
  have := hVG_pos; linarith

/-- The `v`-length `ℓ_v(γ) = ∑_{e ∈ E(G)} 𝒩(γ, e) v(e)` of an edge set `γ` in `G`. -/
noncomputable def treeLength (G : Graph α β) (v : β → ℝ) (γ : Set β) : ℝ :=
  ∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * v e

/-- Definitional expansion of `treeLength`. -/
theorem treeLength_def (G : Graph α β) (v : β → ℝ) (γ : Set β) :
    treeLength G v γ = ∑ᶠ e ∈ E(G), edgeUsageMatrix G γ e * v e := by rfl

/-- For any subset `γ ⊆ E(G)`, `treeLength G v γ` coincides with `∑ᶠ e ∈ γ, v e`. -/
theorem treeLength_eq_finsum_mem (v : β → ℝ) {γ : Set β} (hγ : γ ⊆ E(G)) :
    treeLength G v γ = ∑ᶠ e ∈ γ, v e := by
  rw [treeLength_def]
  refine finsum_congr fun e ↦ ?_
  by_cases heγ : e ∈ γ
  · have heG : e ∈ E(G) := hγ heγ
    simp [heγ, heG]
  · by_cases heG : e ∈ E(G) <;> simp [heγ, heG]

/-- **First-order optimality conditions for the KL edge-projection problem**: if
`(βStar, μStar) ∈ klBetaFeasible G` minimizes `q ↦ klBetaObj G βw q.1` over `klBetaFeasible G`,
then for `v(e) = βw(e) / βStar(e)`, every spanning tree `γ ∈ G.spanningTreeSets` satisfies
`treeLength G v γ ≤ |V(G)| - 1`, with equality whenever `0 < μStar γ`. -/
theorem klBeta_minimizer_treeLength_le_and_eq [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw βStar : β → ℝ} {μStar : Set β → ℝ} (hβ : IsPosEdgePMF G βw)
    (hfeas : (βStar, μStar) ∈ klBetaFeasible G)
    (hmin : ∀ q ∈ klBetaFeasible G, klBetaObj G βw βStar ≤ klBetaObj G βw q.1) :
    let v : β → ℝ := fun e ↦ βw e / βStar e
    (∀ γ ∈ G.spanningTreeSets, treeLength G v γ ≤ (V(G).ncard : ℝ) - 1) ∧
      (∀ γ ∈ G.spanningTreeSets, 0 < μStar γ → treeLength G v γ = (V(G).ncard : ℝ) - 1) := by
  classical
  intro v
  have hE : E(G).Nonempty := hβ.isEdgePMF.edgeSet_nonempty
  have hVG_pos : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := hβ.isEdgePMF.ncard_vertexSet_sub_one_pos hG
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨_, hβ_sum⟩ := (isPosEdgePMF_iff G βw).mp hβ
  obtain ⟨hβS_pos, hμS_tree, hβS_rel⟩ := (mem_klBetaFeasible_iff G (βStar, μStar)).mp hfeas
  obtain ⟨hβS_epos, -⟩ := (isPosEdgePMF_iff G βStar).mp hβS_pos
  obtain ⟨hμS_nn, hμS_sum⟩ := (isTreePMF_iff G μStar).mp hμS_tree
  have hvariation : ∀ γ ∈ G.spanningTreeSets,
      let μt : ℝ → Set β → ℝ := fun t γ' ↦ (1 - t) * μStar γ' + if γ' = γ then t else 0
      let βt : ℝ → β → ℝ := fun t e ↦ edgeUsage G (μt t) e / ((V(G).ncard : ℝ) - 1)
      let φ : ℝ → ℝ := fun t ↦ klBetaObj G βw (βt t)
      (∀ t : ℝ, ∀ e ∈ E(G),
        βt t e = (1 - t) * βStar e + t * (edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1))) ∧
      (φ 0 = klBetaObj G βw βStar) ∧
      HasDerivAt φ (1 - treeLength G v γ / ((V(G).ncard : ℝ) - 1)) 0 ∧
      (∀ t : ℝ, (∀ γ' ∈ G.spanningTreeSets, 0 ≤ μt t γ') →
        (∀ e ∈ E(G), 0 < βt t e) → (βt t, μt t) ∈ klBetaFeasible G) := by
    intro γ hγ μt βt φ
    have hβt_formula : ∀ t : ℝ, ∀ e ∈ E(G),
        βt t e = (1 - t) * βStar e + t * (edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1)) := by
      intro t e he
      have husage : edgeUsage G (μt t) e =
          (1 - t) * edgeUsage G μStar e + t * edgeUsageMatrix G γ e := by
        rw [edgeUsage_def, edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin,
          finsum_mem_eq_finite_toFinset_sum _ hΓfin]
        dsimp only [μt]; simp_rw [mul_add, Finset.sum_add_distrib]
        have h1 : ∑ x ∈ hΓfin.toFinset, edgeUsageMatrix G x e * ((1 - t) * μStar x) =
            (1 - t) * ∑ x ∈ hΓfin.toFinset, edgeUsageMatrix G x e * μStar x := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have h2 : ∑ x ∈ hΓfin.toFinset, edgeUsageMatrix G x e * (if x = γ then t else 0) =
            t * edgeUsageMatrix G γ e := by
          rw [Finset.sum_eq_single γ (fun x _ hx ↦ by simp [hx])
            (fun h ↦ (h (hΓfin.mem_toFinset.mpr hγ)).elim)]
          simp [mul_comm]
        rw [h1, h2]
      dsimp only [βt]; rw [husage, add_div, mul_div_assoc, ← hβS_rel e he, mul_div_assoc]
    have hφ0 : φ 0 = klBetaObj G βw βStar := by
      dsimp only [φ]
      rw [klBetaObj_def, klBetaObj_def, finsum_mem_eq_finite_toFinset_sum _ hEfin,
        finsum_mem_eq_finite_toFinset_sum _ hEfin]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun e he ↦ by
        rw [hβt_formula 0 e (hEfin.mem_toFinset.mp he)]; simp)
    have hderiv_φ : HasDerivAt φ (1 - treeLength G v γ / ((V(G).ncard : ℝ) - 1)) 0 := by
      let ψ : ℝ → ℝ := fun t ↦ - ∑ e ∈ hEfin.toFinset, βw e *
        Real.log ((1 - t) * βStar e + t * (edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1)))
      have hψ_eq : φ = ψ := funext fun t ↦ by
        dsimp only [φ, ψ]
        rw [klBetaObj_def, finsum_mem_eq_finite_toFinset_sum _ hEfin]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun e he ↦ by
          rw [hβt_formula t e (hEfin.mem_toFinset.mp he)])
      rw [hψ_eq]
      have hterm_d : ∀ e ∈ hEfin.toFinset, HasDerivAt
          (fun t ↦ βw e * Real.log ((1 - t) * βStar e +
            t * (edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1))))
          (βw e * ((-βStar e + edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1)) / βStar e))
          0 := by
        intro e he
        let r := edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1)
        have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * βStar e + t * r) (-βStar e + r) 0 := by
          have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * βStar e) (-βStar e) 0 := by
            simpa using
              ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (βStar e)
          have hd2 : HasDerivAt (fun t : ℝ ↦ t * r) r 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).mul_const r
          exact hd1.fun_add hd2
        have hlog := hlin.log (by simpa using (hβS_epos e (hEfin.mem_toFinset.mp he)).ne')
        simpa using hlog.const_mul (βw e)
      refine (HasDerivAt.fun_sum hterm_d).neg.congr_deriv ?_
      have hsum_val : - ∑ e ∈ hEfin.toFinset,
          βw e * ((-βStar e + edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1)) / βStar e) =
          (∑ e ∈ hEfin.toFinset, βw e) -
            (∑ e ∈ hEfin.toFinset, edgeUsageMatrix G γ e * v e) / ((V(G).ncard : ℝ) - 1) := by
        rw [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hne : βStar e ≠ 0 := (hβS_epos e (hEfin.mem_toFinset.mp he)).ne'
        dsimp only [v]; field_simp [hne]; ring
      rw [hsum_val, ← finsum_mem_eq_finite_toFinset_sum _ hEfin, hβ_sum,
        ← finsum_mem_eq_finite_toFinset_sum _ hEfin, ← treeLength_def]
    refine ⟨hβt_formula, hφ0, hderiv_φ, fun t hμt_nn hβt_pos ↦ ?_⟩
    have hμt_pmf : IsTreePMF G (μt t) := by
      refine (isTreePMF_iff G (μt t)).mpr ⟨hμt_nn, ?_⟩
      rw [finsum_mem_eq_finite_toFinset_sum _ hΓfin]
      dsimp only [μt]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, hμS_sum, mul_one,
        Finset.sum_eq_single γ (fun x _ hx ↦ by simp [hx])
          (fun h ↦ (h (hΓfin.mem_toFinset.mpr hγ)).elim)]
      simp
    have hβt_pmf : IsEdgePMF G (βt t) := isEdgePMF_edgeUsage_div hG hE hμt_pmf
    exact (mem_klBetaFeasible_iff G (βt t, μt t)).mpr
      ⟨(isPosEdgePMF_iff G (βt t)).mpr ⟨hβt_pos, (isEdgePMF_iff G (βt t)).mp hβt_pmf |>.2⟩,
        hμt_pmf, fun _ _ ↦ rfl⟩
  refine ⟨fun γ hγ ↦ ?_, fun γ hγ hμ_pos ↦ ?_⟩
  · obtain ⟨hβt_f, hφ0, hderiv, hmk_feas⟩ := hvariation γ hγ
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left (nhdsGT_le_nhdsNE 0)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • ((fun s ↦ klBetaObj G βw
        (fun e ↦ edgeUsage G (fun γ' ↦ (1 - s) * μStar γ' + if γ' = γ then s else 0) e /
          ((V(G).ncard : ℝ) - 1))) (0 + t) -
        (fun s ↦ klBetaObj G βw
          (fun e ↦ edgeUsage G (fun γ' ↦ (1 - s) * μStar γ' + if γ' = γ then s else 0) e /
            ((V(G).ncard : ℝ) - 1))) 0) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have ht0 : 0 < t := ht.1; have ht1 : t < 1 / 2 := ht.2
      have hfeas_t := hmk_feas t
        (fun γ' hγ' ↦ by have hnn := hμS_nn γ' hγ'; dsimp only; split_ifs <;> nlinarith)
        (fun e he ↦ by
          rw [hβt_f t e he]
          have hnn : 0 ≤ t * (edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1)) :=
            mul_nonneg ht0.le (div_nonneg (edgeUsageMatrix_nonneg G γ e) hVG_pos.le)
          nlinarith [hβS_epos e he])
      have hle_t := hmin _ hfeas_t; rw [← hφ0] at hle_t
      simpa only [zero_add, smul_eq_mul] using
        mul_nonneg (inv_nonneg.mpr ht0.le) (sub_nonneg.mpr hle_t)
    have hD_nn : 0 ≤ 1 - treeLength G v γ / ((V(G).ncard : ℝ) - 1) := ge_of_tendsto hslope hev
    exact (div_le_one hVG_pos).mp (by linarith)
  · obtain ⟨hβt_f, hφ0, hderiv, hmk_feas⟩ := hvariation γ hγ
    have hEn : hEfin.toFinset.Nonempty := hEfin.toFinset_nonempty.mpr hE
    let bMin : ℝ := hEfin.toFinset.inf' hEn βStar
    have hbMin_pos : 0 < bMin :=
      (Finset.lt_inf'_iff hEn).mpr fun e he ↦ hβS_epos e (hEfin.mem_toFinset.mp he)
    let δ : ℝ := min (1 / 2) (min (μStar γ / 2) (bMin * ((V(G).ncard : ℝ) - 1) / 4))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hμ_pos) (by positivity))
    have hlmin : IsLocalMin
        (fun t ↦ klBetaObj G βw
          (fun e ↦ edgeUsage G (fun γ' ↦ (1 - t) * μStar γ' + if γ' = γ then t else 0) e /
            ((V(G).ncard : ℝ) - 1))) 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ_pos) hδ_pos] with t ht
      have habs : |t| < δ := abs_lt.mpr ht
      have ht_half : |t| < 1 / 2 := lt_of_lt_of_le habs (min_le_left _ _)
      have ht_mu : |t| < μStar γ / 2 :=
        lt_of_lt_of_le habs ((min_le_right _ _).trans (min_le_left _ _))
      have ht_b : |t| < bMin * ((V(G).ncard : ℝ) - 1) / 4 :=
        lt_of_lt_of_le habs ((min_le_right _ _).trans (min_le_right _ _))
      have h1mt : 1 / 2 < 1 - t := by linarith [(abs_lt.mp ht_half).2]
      have hfeas_t := hmk_feas t
        (fun γ' hγ' ↦ by
          by_cases hEq : γ' = γ
          · subst hEq; simp only [↓reduceIte]; nlinarith [(abs_lt.mp ht_mu).1]
          · simp only [hEq, ↓reduceIte, add_zero]; exact mul_nonneg (by linarith) (hμS_nn γ' hγ'))
        (fun e he ↦ by
          rw [hβt_f t e he]
          have hb_le : bMin ≤ βStar e := Finset.inf'_le βStar (hEfin.mem_toFinset.mpr he)
          have h1 : bMin / 2 < (1 - t) * βStar e := by nlinarith [hβS_epos e he]
          have h2 : -(bMin / 4) ≤ t * (edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1)) := by
            have hdiv_le1 : edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1) ≤
                1 / ((V(G).ncard : ℝ) - 1) :=
              div_le_div_of_nonneg_right (edgeUsageMatrix_le_one G γ e) hVG_pos.le
            have ht_low : -(bMin * ((V(G).ncard : ℝ) - 1) / 4) < t := (abs_lt.mp ht_b).1
            by_cases htn : 0 ≤ t
            · linarith [mul_nonneg htn (div_nonneg (edgeUsageMatrix_nonneg G γ e) hVG_pos.le)]
            · push Not at htn
              have hmul : t * (1 / ((V(G).ncard : ℝ) - 1)) ≤
                  t * (edgeUsageMatrix G γ e / ((V(G).ncard : ℝ) - 1)) :=
                mul_le_mul_of_nonpos_left hdiv_le1 htn.le
              have hlow2 : -(bMin / 4) < t * (1 / ((V(G).ncard : ℝ) - 1)) := by
                rw [mul_one_div, lt_div_iff₀ hVG_pos]; linarith
              linarith
          linarith)
      simpa only [← hφ0] using hmin _ hfeas_t
    have hzero := hlmin.hasDerivAt_eq_zero hderiv
    exact (div_eq_one_iff_eq hVG_pos.ne').mp (by linarith)

/-- **Argmax-component `μStar`-restriction**: when `G` is not `βw`-homogeneous and
`(βStar, μStar) ∈ klBetaFeasible G` minimizes `q ↦ klBetaObj G βw q.1`, the maximum `M` of
`v(e) = βw(e) / βStar(e)` on `E(G)` satisfies `1 < M`, and there exists a proper connected
component `H ∈ edgeInducedSubgraphs G` (`H ≠ G`) of `{e ∈ E(G) | v e = M}` having the
`μStar`-restriction property. -/
theorem exists_argmax_component_hasRestrictionProperty [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw βStar : β → ℝ} {μStar : Set β → ℝ} (hβ : IsPosEdgePMF G βw)
    (hfeas : (βStar, μStar) ∈ klBetaFeasible G)
    (hmin : ∀ q ∈ klBetaFeasible G, klBetaObj G βw βStar ≤ klBetaObj G βw q.1)
    (hnhom : ¬ IsBetaHomogeneous G βw) :
    let v : β → ℝ := fun e ↦ βw e / βStar e
    ∃ M : ℝ, ∃ H ∈ edgeInducedSubgraphs G,
      IsGreatest (v '' E(G)) M ∧ 1 < M ∧ H ≠ G ∧ E(H) ⊆ {e ∈ E(G) | v e = M} ∧
        (∀ f ∈ {e ∈ E(G) | v e = M}, ∀ x ∈ V(H), G.Inc f x → f ∈ E(H)) ∧
        HasRestrictionProperty G H μStar := by
  intro v
  have hE : E(G).Nonempty := hβ.isEdgePMF.edgeSet_nonempty
  have hEfin : E(G).Finite := Set.toFinite E(G)
  obtain ⟨_, hβ_sum⟩ := (isPosEdgePMF_iff G βw).mp hβ
  obtain ⟨hβS_pos, hμS_tree, hβS_rel⟩ := (mem_klBetaFeasible_iff G (βStar, μStar)).mp hfeas
  obtain ⟨hβS_epos, hβS_sum⟩ := (isPosEdgePMF_iff G βStar).mp hβS_pos
  obtain ⟨hμS_nn, -⟩ := (isTreePMF_iff G μStar).mp hμS_tree
  obtain ⟨M, hM_great⟩ := (hEfin.image v).isCompact.exists_isGreatest (hE.image v)
  obtain ⟨e₀, he₀G, hve₀⟩ := hM_great.1
  have h1_lt_M : 1 < M := by
    by_contra hM_le; push Not at hM_le
    have hle_all : ∀ e ∈ E(G), βw e ≤ βStar e := fun e he ↦
      (div_le_one (hβS_epos e he)).mp ((hM_great.2 ⟨e, he, rfl⟩).trans hM_le)
    have heq_all : ∀ e ∈ E(G), βw e = βStar e := fun e he ↦ by
      by_contra hne
      have hsum_lt := Finset.sum_lt_sum (fun f hf ↦ hle_all f (hEfin.mem_toFinset.mp hf))
        ⟨e, hEfin.mem_toFinset.mpr he, lt_of_le_of_ne (hle_all e he) hne⟩
      rw [← finsum_mem_eq_finite_toFinset_sum _ hEfin,
        ← finsum_mem_eq_finite_toFinset_sum _ hEfin, hβ_sum, hβS_sum] at hsum_lt
      exact lt_irrefl 1 hsum_lt
    exact hnhom ((isBetaHomogeneous_iff G βw).mpr
      ⟨hβ.isEdgePMF, μStar, hμS_tree,
        fun e he ↦ (hβS_rel e he).symm.trans (heq_all e he).symm⟩)
  let F : Set β := {e ∈ E(G) | v e = M}
  obtain ⟨H, hHS, -, hHF, hclosed⟩ :=
    exists_mem_edgeInducedSubgraphs_of_mem (sep_subset E(G) fun e ↦ v e = M) ⟨he₀G, hve₀⟩
  have hH_ne_G : H ≠ G := by
    rw [ne_eq, eq_self_iff_edgeSet_eq_of_mem_edgeInducedSubgraphs hG hE hHS]
    intro hEq
    have hsum_M : ∑ e ∈ hEfin.toFinset, βw e = M * ∑ e ∈ hEfin.toFinset, βStar e := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he ↦ ?_
      have heG := hEfin.mem_toFinset.mp he
      exact (div_eq_iff (hβS_epos e heG).ne').mp (hHF (hEq.symm ▸ heG)).2
    rw [← finsum_mem_eq_finite_toFinset_sum _ hEfin,
      ← finsum_mem_eq_finite_toFinset_sum _ hEfin, hβ_sum, hβS_sum, mul_one] at hsum_M
    linarith
  obtain ⟨hlen_le, hlen_eq⟩ := klBeta_minimizer_treeLength_le_and_eq hG hβ hfeas hmin
  refine ⟨M, H, hHS, hM_great, h1_lt_M, hH_ne_G, hHF, hclosed,
    (hasRestrictionProperty_iff G H μStar).mpr fun γ hγ hμ_ne ↦ ?_⟩
  have hlen_γ := hlen_eq γ hγ (lt_of_le_of_ne (hμS_nn γ hγ) (Ne.symm hμ_ne))
  have hle_inter := ncard_inter_edgeSet_le_of_mem_spanningTreeSets hγ hHS
  by_contra hne_card
  obtain ⟨ePos, ⟨hePos_H, hePos_nγ⟩, eNeg, ⟨heNeg_γ, heNeg_nF⟩, hγ'⟩ :=
    exists_spanningTree_swap_of_ncard_inter_lt hHS hclosed hγ (lt_of_le_of_ne hle_inter hne_card)
  have hγ_sub : γ ⊆ E(G) := (mem_spanningTreeSets_iff.mp hγ).1
  have hγ'_sub : insert ePos (γ \ {eNeg}) ⊆ E(G) := (mem_spanningTreeSets_iff.mp hγ').1
  have hsdiff_fin : (γ \ {eNeg}).Finite := (hEfin.subset hγ_sub).subset sdiff_subset
  have hlen_swap : treeLength G v (insert ePos (γ \ {eNeg})) =
      treeLength G v γ + v ePos - v eNeg := by
    rw [treeLength_eq_finsum_mem (G := G) v hγ'_sub, treeLength_eq_finsum_mem (G := G) v hγ_sub,
      finsum_mem_insert _ (by simp [hePos_nγ]) hsdiff_fin]
    conv_rhs =>
      rw [show γ = insert eNeg (γ \ {eNeg}) by
        rw [insert_sdiff_singleton, insert_eq_of_mem heNeg_γ],
        finsum_mem_insert _ (by simp) hsdiff_fin]
    ring
  have hv_ePos : v ePos = M := (hHF hePos_H).2
  have heNeg_G : eNeg ∈ E(G) := hγ_sub heNeg_γ
  have hv_eNeg_lt : v eNeg < M :=
    lt_of_le_of_ne (hM_great.2 ⟨eNeg, heNeg_G, rfl⟩) (fun hEq ↦ heNeg_nF ⟨heNeg_G, hEq⟩)
  linarith [hlen_le _ hγ']

private lemma finsum_betaw_eq_sum_inter [Finite E(G)]
    {βw : β → ℝ} {μ : Set β → ℝ}
    (heq : ∀ e ∈ E(G), edgeUsage G μ e / ((V(G).ncard : ℝ) - 1) = βw e)
    (hH : H ∈ edgeInducedSubgraphs G) :
    ∑ᶠ e ∈ E(H), βw e =
      (∑ γ ∈ G.finite_spanningTreeSets.toFinset, μ γ * ((γ ∩ E(H)).ncard : ℝ)) /
        ((V(G).ncard : ℝ) - 1) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hΓfin := G.finite_spanningTreeSets
  have hEH_sub : E(H) ⊆ E(G) :=
    ((isEdgeInducedSubgraph_def G H).mp (mem_edgeInducedSubgraphs_iff.mp hH).1).1.edgeSet_mono
  have hEHfin : E(H).Finite := hEfin.subset hEH_sub
  rw [finsum_mem_eq_finite_toFinset_sum _ hEHfin,
    Finset.sum_congr rfl fun e he ↦ (heq e (hEH_sub (hEHfin.mem_toFinset.mp he))).symm,
    ← Finset.sum_div]
  congr 1
  simp_rw [edgeUsage_def, finsum_mem_eq_finite_toFinset_sum _ hΓfin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.sum_mul, mul_comm]
  congr 1
  have hinter_fin : (γ ∩ E(H)).Finite := hEHfin.subset inter_subset_right
  rw [← Finset.sum_subset (fun e he ↦ hEHfin.mem_toFinset.mpr (hinter_fin.mem_toFinset.mp he).2)
      (fun e he hn ↦ by
        have heH := hEHfin.mem_toFinset.mp he
        have he_nγ : e ∉ γ := fun heγ ↦ hn (hinter_fin.mem_toFinset.mpr ⟨heγ, heH⟩)
        simp [he_nγ]),
    Finset.sum_congr rfl (fun e he ↦ edgeUsageMatrix_of_mem G (hinter_fin.mem_toFinset.mp he).1),
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card _ hinter_fin]

/-- **Subgraph `β`-density upper bound under spanning-tree marginal representation**: if `βw` is
an edge PMF and `μ` is a spanning-tree PMF satisfying `η_μ(e) / (|V(G)| - 1) = βw(e)` on `E(G)`,
then `betaDensity G βw H ≤ betaDensity G βw G` for every `H ∈ edgeInducedSubgraphs G`. -/
theorem betaDensity_le_of_isTreePMF [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsEdgePMF G βw) {μ : Set β → ℝ}
    (hμ : IsTreePMF G μ)
    (heq : ∀ e ∈ E(G), edgeUsage G μ e / ((V(G).ncard : ℝ) - 1) = βw e)
    (hH : H ∈ edgeInducedSubgraphs G) :
    betaDensity G βw H ≤ betaDensity G βw G := by
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨hμ_nn, hμ_sum⟩ := (isTreePMF_iff G μ).mp hμ
  have h2H : 2 ≤ V(H).ncard := two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hH
  have h2H_r : (2 : ℝ) ≤ (V(H).ncard : ℝ) := Nat.ofNat_le_cast.mpr h2H
  have hVH_pos : (0 : ℝ) < (V(H).ncard : ℝ) - 1 := by linarith
  rw [betaDensity_def, betaDensity_self_of_isEdgePMF hβ,
    finsum_betaw_eq_sum_inter heq hH, div_le_iff₀ hVH_pos, one_div_mul_eq_div,
    div_le_div_iff_of_pos_right (hβ.ncard_vertexSet_sub_one_pos hG)]
  have hsum_le : ∑ γ ∈ hΓfin.toFinset, μ γ * ((γ ∩ E(H)).ncard : ℝ) ≤
      (∑ γ ∈ hΓfin.toFinset, μ γ) * ((V(H).ncard : ℝ) - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun γ hγ ↦ mul_le_mul_of_nonneg_left ?_
      (hμ_nn γ (hΓfin.mem_toFinset.mp hγ))
    have hle := ncard_inter_edgeSet_le_of_mem_spanningTreeSets (hΓfin.mem_toFinset.mp hγ) hH
    have hcast : ((γ ∩ E(H)).ncard : ℝ) ≤ ((V(H).ncard - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    rwa [Nat.cast_sub (by omega : 1 ≤ V(H).ncard), Nat.cast_one] at hcast
  have hμ_fin : ∑ γ ∈ hΓfin.toFinset, μ γ = 1 := by
    rw [← finsum_mem_eq_finite_toFinset_sum _ hΓfin]; exact hμ_sum
  rw [hμ_fin, one_mul] at hsum_le; convert hsum_le

/-- **Equality in the subgraph `β`-density bound iff `μ`-restriction**: under a spanning-tree PMF
`μ` representing `βw`, `betaDensity G βw H = betaDensity G βw G` holds if and only if `H` has the
`μ`-restriction property. -/
theorem betaDensity_eq_iff_hasRestrictionProperty [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} (hβ : IsEdgePMF G βw) {μ : Set β → ℝ}
    (hμ : IsTreePMF G μ)
    (heq : ∀ e ∈ E(G), edgeUsage G μ e / ((V(G).ncard : ℝ) - 1) = βw e)
    (hH : H ∈ edgeInducedSubgraphs G) :
    betaDensity G βw H = betaDensity G βw G ↔ HasRestrictionProperty G H μ := by
  have hΓfin := G.finite_spanningTreeSets
  obtain ⟨hμ_nn, hμ_sum⟩ := (isTreePMF_iff G μ).mp hμ
  have hVG_pos : (0 : ℝ) < (V(G).ncard : ℝ) - 1 := hβ.ncard_vertexSet_sub_one_pos hG
  have h2H : 2 ≤ V(H).ncard := two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hH
  have h2H_r : (2 : ℝ) ≤ (V(H).ncard : ℝ) := Nat.ofNat_le_cast.mpr h2H
  have hVH_pos : (0 : ℝ) < (V(H).ncard : ℝ) - 1 := by linarith
  have hterm_nn : ∀ γ ∈ hΓfin.toFinset,
      0 ≤ μ γ * (((V(H).ncard : ℝ) - 1) - ((γ ∩ E(H)).ncard : ℝ)) := fun γ hγ ↦ by
    refine mul_nonneg (hμ_nn γ (hΓfin.mem_toFinset.mp hγ)) (sub_nonneg.mpr ?_)
    have hle := ncard_inter_edgeSet_le_of_mem_spanningTreeSets (hΓfin.mem_toFinset.mp hγ) hH
    have hcast : ((γ ∩ E(H)).ncard : ℝ) ≤ ((V(H).ncard - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    rwa [Nat.cast_sub (by omega : 1 ≤ V(H).ncard), Nat.cast_one] at hcast
  rw [betaDensity_def, betaDensity_self_of_isEdgePMF hβ,
    finsum_betaw_eq_sum_inter heq hH, div_eq_iff hVH_pos.ne',
    one_div_mul_eq_div, div_eq_div_iff hVG_pos.ne' hVG_pos.ne', mul_left_inj' hVG_pos.ne']
  have hdiff_eq : (∑ γ ∈ hΓfin.toFinset, μ γ * ((γ ∩ E(H)).ncard : ℝ) = (V(H).ncard : ℝ) - 1) ↔
      ∑ γ ∈ hΓfin.toFinset, μ γ * (((V(H).ncard : ℝ) - 1) - ((γ ∩ E(H)).ncard : ℝ)) = 0 := by
    have h1 : ∑ γ ∈ hΓfin.toFinset, μ γ * ((V(H).ncard : ℝ) - 1) = (V(H).ncard : ℝ) - 1 := by
      rw [← Finset.sum_mul, ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, hμ_sum, one_mul]
    have hsub : ∀ γ, μ γ * (((V(H).ncard : ℝ) - 1) - ((γ ∩ E(H)).ncard : ℝ)) =
        μ γ * ((V(H).ncard : ℝ) - 1) - μ γ * ((γ ∩ E(H)).ncard : ℝ) := fun γ ↦ mul_sub ..
    rw [Finset.sum_congr rfl (fun γ _ ↦ hsub γ), Finset.sum_sub_distrib, h1]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hdiff_eq, Finset.sum_eq_zero_iff_of_nonneg hterm_nn, hasRestrictionProperty_iff]
  refine ⟨fun hall γ hγ hne ↦ ?_, fun hrest γ hγ ↦ ?_⟩
  · have hsub0 := (mul_eq_zero.mp (hall γ (hΓfin.mem_toFinset.mpr hγ))).resolve_left hne
    have hcast_eq : ((γ ∩ E(H)).ncard : ℝ) = ((V(H).ncard - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ V(H).ncard), Nat.cast_one]; linarith
    exact Nat.cast_inj.mp hcast_eq
  · by_cases hne : μ γ = 0
    · simp [hne]
    · have hc := hrest γ (hΓfin.mem_toFinset.mp hγ) hne
      rw [show ((γ ∩ E(H)).ncard : ℝ) = (V(H).ncard : ℝ) - 1 by
        rw [hc, Nat.cast_sub (by omega : 1 ≤ V(H).ncard), Nat.cast_one], sub_self, mul_zero]

private lemma isBetaHomogeneous_of_isBetaDense_of_isPosEdgePMF [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hG : G.Connected) {βw : β → ℝ} (hβ : IsPosEdgePMF G βw)
    (hdense : IsBetaDense G βw) : IsBetaHomogeneous G βw := by
  by_contra hnhom
  obtain ⟨⟨βStar, μStar⟩, hfeas, hmin⟩ := exists_klBeta_minimizer hG hβ
  obtain ⟨M, H, hHS, -, h1_lt_M, -, hHF, -, hrest⟩ :=
    exists_argmax_component_hasRestrictionProperty hG hβ hfeas hmin hnhom
  obtain ⟨hβS_pos, hμS_tree, hβS_rel⟩ := (mem_klBetaFeasible_iff G (βStar, μStar)).mp hfeas
  obtain ⟨hβS_epos, -⟩ := (isPosEdgePMF_iff G βStar).mp hβS_pos
  have hEHfin := (Set.toFinite E(G)).subset
    ((isEdgeInducedSubgraph_def G H).mp (mem_edgeInducedSubgraphs_iff.mp hHS).1).1.edgeSet_mono
  have hθ_Star := (betaDensity_eq_iff_hasRestrictionProperty hG hβS_pos.isEdgePMF hμS_tree
    (fun e he ↦ (hβS_rel e he).symm) hHS).mpr hrest
  have hθ_scale : betaDensity G βw H = M * betaDensity G βStar H := by
    rw [betaDensity_def, betaDensity_def, finsum_mem_eq_finite_toFinset_sum _ hEHfin,
      finsum_mem_eq_finite_toFinset_sum _ hEHfin, ← mul_div_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun e he ↦ ?_
    have heH := hEHfin.mem_toFinset.mp he
    exact (div_eq_iff (hβS_epos e (mem_edgeInducedSubgraphs_iff.mp hHS |>.1 |>
      (isEdgeInducedSubgraph_def G H).mp |>.1.edgeSet_mono heH)).ne').mp (hHF heH).2
  have hθG_pos : 0 < betaDensity G βw G := by
    rw [betaDensity_self_of_isEdgePMF hβ.isEdgePMF]
    exact one_div_pos.mpr (hβ.isEdgePMF.ncard_vertexSet_sub_one_pos hG)
  have hθG_eq : betaDensity G βStar G = betaDensity G βw G := by
    rw [betaDensity_self_of_isEdgePMF hβS_pos.isEdgePMF,
      betaDensity_self_of_isEdgePMF hβ.isEdgePMF]
  have hle := ((isBetaDense_iff G βw).mp hdense).2 H hHS
  rw [hθ_scale, hθ_Star, hθG_eq] at hle; nlinarith

private lemma isBetaHomogeneous_of_isBetaDense_general [Finite V(G)] [Finite E(G)]
    [G.Loopless] (hG : G.Connected) {βw : β → ℝ} (hβ : IsEdgePMF G βw)
    (hle_all : ∀ H ∈ edgeInducedSubgraphs G, betaDensity G βw H ≤ betaDensity G βw G) :
    IsBetaHomogeneous G βw := by
  classical
  obtain ⟨hβ_nn, hβ_sum⟩ := (isEdgePMF_iff G βw).mp hβ
  have hE : E(G).Nonempty := hβ.edgeSet_nonempty
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hΓfin := G.finite_spanningTreeSets
  let μ₀ : Set β → ℝ := wustPMF G (fun _ ↦ (1 : ℝ))
  let β₀ : β → ℝ := fun e ↦ edgeUsage G μ₀ e / ((V(G).ncard : ℝ) - 1)
  obtain ⟨hβ₀_pos, hμ₀_pmf, hβ₀_rel⟩ := (mem_klBetaFeasible_iff G (β₀, μ₀)).mp
    (exists_wustOne_klBetaFeasible hG hE)
  obtain ⟨hβ₀_epos, hβ₀_sum⟩ := (isPosEdgePMF_iff G β₀).mp hβ₀_pos
  have hd₀ : ∀ H ∈ edgeInducedSubgraphs G, betaDensity G β₀ H ≤ betaDensity G β₀ G :=
    fun H hH ↦ betaDensity_le_of_isTreePMF hG hβ₀_pos.isEdgePMF hμ₀_pmf
      (fun e he ↦ (hβ₀_rel e he).symm) hH
  let ι := hΓfin.toFinset
  let μOf : (ι → ℝ) → Set β → ℝ := fun m γ ↦ if h : γ ∈ ι then m ⟨γ, h⟩ else 0
  let βOf : (ι → ℝ) → β → ℝ := fun m e ↦ edgeUsage G (μOf m) e / ((V(G).ncard : ℝ) - 1)
  let Δ : Set (ι → ℝ) := Set.Icc 0 1 ∩ {m | ∑ γ : ι, m γ = 1}
  have htree_mem_Δ : ∀ {μ : Set β → ℝ}, IsTreePMF G μ → (fun γ : ι ↦ μ γ.1) ∈ Δ := by
    intro μ hμ; obtain ⟨hμ_nn, hμ_sum⟩ := (isTreePMF_iff G μ).mp hμ
    refine ⟨⟨fun γ ↦ hμ_nn γ.1 (hΓfin.mem_toFinset.mp γ.2),
      fun γ ↦ treePMF_le_one hμ (hΓfin.mem_toFinset.mp γ.2)⟩, ?_⟩
    change ∑ γ : ι, μ γ.1 = 1
    rw [Finset.sum_coe_sort ι μ, ← finsum_mem_eq_finite_toFinset_sum _ hΓfin, hμ_sum]
  let err : (ι → ℝ) → ℝ := fun m ↦ ∑ e ∈ hEfin.toFinset, (βOf m e - βw e) ^ 2
  have hcont_err : Continuous err := by
    have heq : err = fun m ↦ ∑ e ∈ hEfin.toFinset,
        ((∑ γ : ι, edgeUsageMatrix G γ.1 e * m γ) / ((V(G).ncard : ℝ) - 1) - βw e) ^ 2 := by
      ext m; refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [βOf, μOf]; rw [edgeUsage_finsum_eq_finset_sum G m e]
    rw [heq]
    exact continuous_finsetSum hEfin.toFinset fun e _ ↦
      ((((continuous_finsetSum Finset.univ fun γ _ ↦
        continuous_const.mul (continuous_apply γ)).div_const _).sub continuous_const).pow 2)
  obtain ⟨mStar, hmStar_Δ, hmStar_min⟩ :=
    (isCompact_Icc.of_isClosed_subset isClosed_simplex_finset inter_subset_left).exists_isMinOn
      ⟨_, htree_mem_Δ hμ₀_pmf⟩ hcont_err.continuousOn
  have herr_zero : err mStar = 0 := by
    by_contra hne_err
    have herr_pos : 0 < err mStar :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hne_err)
    let C : ℝ := ∑ e ∈ hEfin.toFinset, (β₀ e - βw e) ^ 2
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt (C / err mStar))
    let t : ℝ := ((n : ℝ) + 2)⁻¹
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_lt1 : t < 1 := by
      dsimp only [t]; rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]
    let βt : β → ℝ := fun e ↦ (1 - t) * βw e + t * β₀ e
    have hβt_pos : IsPosEdgePMF G βt := by
      refine (isPosEdgePMF_iff G βt).mpr ⟨fun e he ↦ add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith) (hβ_nn e he)) (mul_pos ht_pos (hβ₀_epos e he)), ?_⟩
      rw [finsum_mem_eq_finite_toFinset_sum _ hEfin]; dsimp only [βt]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        ← finsum_mem_eq_finite_toFinset_sum _ hEfin, hβ_sum, hβ₀_sum]; ring
    have hβt_dense : IsBetaDense G βt := by
      refine (isBetaDense_iff G βt).mpr ⟨hβt_pos.isEdgePMF, fun H hH ↦ ?_⟩
      have hEHfin : E(H).Finite := hEfin.subset
        ((isEdgeInducedSubgraph_def G H).mp (mem_edgeInducedSubgraphs_iff.mp hH).1).1.edgeSet_mono
      have hθ_lin : betaDensity G βt H =
          (1 - t) * betaDensity G βw H + t * betaDensity G β₀ H := by
        rw [betaDensity_def, betaDensity_def, betaDensity_def,
          finsum_mem_eq_finite_toFinset_sum _ hEHfin, finsum_mem_eq_finite_toFinset_sum _ hEHfin,
          finsum_mem_eq_finite_toFinset_sum _ hEHfin]
        dsimp only [βt]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hθG_lin : betaDensity G βt G =
          (1 - t) * betaDensity G βw G + t * betaDensity G β₀ G := by
        rw [betaDensity_self_of_isEdgePMF hβt_pos.isEdgePMF,
          betaDensity_self_of_isEdgePMF hβ, betaDensity_self_of_isEdgePMF hβ₀_pos.isEdgePMF]
        ring
      rw [hθ_lin, hθG_lin]
      exact add_le_add (mul_le_mul_of_nonneg_left (hle_all H hH) (by linarith))
        (mul_le_mul_of_nonneg_left (hd₀ H hH) ht_pos.le)
    obtain ⟨_, μt, hμt_tree, hμt_eq⟩ := (isBetaHomogeneous_iff G βt).mp
      (isBetaHomogeneous_of_isBetaDense_of_isPosEdgePMF hG hβt_pos hβt_dense)
    let mt : ι → ℝ := fun γ ↦ μt γ.1
    have herr_le : err mStar ≤ err mt := hmStar_min (htree_mem_Δ hμt_tree)
    have herr_mt : err mt = t ^ 2 * C := by
      have hterm : ∀ e ∈ hEfin.toFinset, (βOf mt e - βw e) ^ 2 = t ^ 2 * (β₀ e - βw e) ^ 2 := by
        intro e he; have heG := hEfin.mem_toFinset.mp he
        have h1 : βOf mt e = βt e := by
          change edgeUsage G (fun γ ↦ if _ : γ ∈ ι then μt γ else 0) e /
            ((V(G).ncard : ℝ) - 1) = βt e
          rw [edgeUsage_restrict_eq_self G μt e, hμt_eq e heG]
        rw [h1]; dsimp only [βt]; ring
      change ∑ e ∈ hEfin.toFinset, (βOf mt e - βw e) ^ 2 =
        t ^ 2 * ∑ e ∈ hEfin.toFinset, (β₀ e - βw e) ^ 2
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
    have hsq_lt : C / err mStar < ((n : ℝ) + 2) ^ 2 :=
      (le_of_eq (Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        herr_pos.le)).symm).trans_lt
        (pow_lt_pow_left₀ (by linarith) (Real.sqrt_nonneg _) two_ne_zero)
    have hC_lt : C < err mStar * ((n : ℝ) + 2) ^ 2 := by
      rw [mul_comm]; exact (div_lt_iff₀ herr_pos).mp hsq_lt
    have ht_sq : t ^ 2 * ((n : ℝ) + 2) ^ 2 = 1 := by
      dsimp only [t]; rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (by positivity))]
    have hmul := mul_le_mul_of_nonneg_right herr_le (sq_nonneg ((n : ℝ) + 2))
    nlinarith [show err mt * ((n : ℝ) + 2) ^ 2 = C by
      rw [herr_mt]
      calc t ^ 2 * C * ((n : ℝ) + 2) ^ 2 = C * (t ^ 2 * ((n : ℝ) + 2) ^ 2) := by ring
        _ = C := by rw [ht_sq, mul_one]]
  have heq_zero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp herr_zero
  refine (isBetaHomogeneous_iff G βw).mpr
    ⟨hβ, μOf mStar, isTreePMF_of_mem_simplex hmStar_Δ.1.1 hmStar_Δ.2, fun e he ↦ ?_⟩
  have hsub0 : βOf mStar e - βw e = 0 :=
    sq_eq_zero_iff.mp (heq_zero e (hEfin.mem_toFinset.mpr he))
  linarith

/-- **Equivalence of `β`-density and `β`-homogeneity**: on any finite connected loopless
multigraph `G` and any edge weight function `βw : β → ℝ`, `G` is `βw`-dense if and only if `G` is
`βw`-homogeneous. -/
theorem isBetaDense_iff_isBetaHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless]
    (hG : G.Connected) {βw : β → ℝ} :
    IsBetaDense G βw ↔ IsBetaHomogeneous G βw := by
  refine ⟨fun hdense ↦ ?_, fun hhom ↦ ?_⟩
  · obtain ⟨hβ, hle⟩ := (isBetaDense_iff G βw).mp hdense
    exact isBetaHomogeneous_of_isBetaDense_general hG hβ hle
  · obtain ⟨hβ, μ, hμ, heq⟩ := (isBetaHomogeneous_iff G βw).mp hhom
    exact (isBetaDense_iff G βw).mpr
      ⟨hβ, fun H hH ↦ betaDensity_le_of_isTreePMF hG hβ hμ heq hH⟩

/-- **Equivalence of unweighted `1`-density and homogeneity**: on any finite connected loopless
multigraph `G`, `IsDense G` holds if and only if `IsHomogeneous G` holds. -/
theorem isDense_iff_isHomogeneous [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) :
    IsDense G ↔ IsHomogeneous G := by
  rw [isDense_iff, isHomogeneous_iff]
  exact isBetaDense_iff_isBetaHomogeneous hG

end KLProjectionAndEquivalence

/-! ### 2. Intended-Domain Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Joint intended-domain witness on the two-edge digon `Graph.banana false true Set.univ`: it is
strictly `1`-dense, biconnected, and homogeneous, whereas under the degenerate edge PMF `βdeg`
placing mass `1` on `true` and `0` on `false` it remains `βdeg`-dense and `βdeg`-homogeneous (with
non-positive edge weight) while failing strict `βdeg`-density. -/
theorem exists_digon_strictlyDense_and_degenerate_betaDense_witness :
    let G : Graph Bool Bool := Graph.banana false true Set.univ
    let βdeg : Bool → ℝ := fun b ↦ if b then 1 else 0
    G.Connected ∧ G.Loopless ∧ IsStrictlyDense G ∧ IsDense G ∧ IsBiconnected G ∧
      IsHomogeneous G ∧ IsEdgePMF G βdeg ∧ ¬ IsPosEdgePMF G βdeg ∧
      IsBetaDense G βdeg ∧ IsBetaHomogeneous G βdeg ∧ ¬ IsStrictlyBetaDense G βdeg := by
  intro G βdeg
  have hconn : G.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana (univ_nonempty (α := Bool)))
  have hloop : G.Loopless := ⟨fun e x hlk ↦ by
    rw [← isLink_self_iff] at hlk; simp only [G, banana_isLink, mem_univ, true_and] at hlk
    rcases hlk with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact Bool.false_ne_true (by simp_all)⟩
  have hV : V(G) = {false, true} := by ext x; simp [G]
  have hE : E(G) = {false, true} := by ext e; cases e <;> simp [G]
  have hVcard : V(G).ncard = 2 := by rw [hV, Set.ncard_pair Bool.false_ne_true]
  have hEcard : E(G).ncard = 2 := by rw [hE, Set.ncard_pair Bool.false_ne_true]
  have hVH_two : ∀ {H : Graph Bool Bool}, H ∈ edgeInducedSubgraphs G → V(H).ncard = 2 :=
    fun hH ↦ by
      have hHG_le := ((isEdgeInducedSubgraph_def G _).mp (mem_edgeInducedSubgraphs_iff.mp hH).1).1
      have hge : 2 ≤ V(_).ncard := two_le_ncard_vertexSet_of_mem_edgeInducedSubgraphs hH
      have hle := hVcard ▸ Set.ncard_le_ncard hHG_le.vertexSet_mono (Set.toFinite V(G))
      omega
  have hsdense : IsStrictlyDense G := by
    refine (isStrictlyDense_iff_oneDensity_lt (G := G)).mpr
      ⟨⟨true, by simp [hE]⟩, fun H hH hHG ↦ ?_⟩
    have hHG_le : H ≤ G :=
      ((isEdgeInducedSubgraph_def G H).mp (mem_edgeInducedSubgraphs_iff.mp hH).1).1
    have hEH_ne : E(H) ≠ E(G) := mt
      (eq_self_iff_edgeSet_eq_of_mem_edgeInducedSubgraphs hconn ⟨true, by simp [hE]⟩ hH).mpr hHG
    have hle := hEcard ▸ Set.ncard_le_ncard hHG_le.edgeSet_mono (Set.toFinite E(G))
    have hne_c : E(H).ncard ≠ E(G).ncard := fun hc ↦
      hEH_ne (Set.eq_of_subset_of_ncard_le hHG_le.edgeSet_mono (hc ▸ le_rfl) (Set.toFinite E(G)))
    have hpos := (Set.ncard_pos ((Set.toFinite E(G)).subset hHG_le.edgeSet_mono)).mpr
      (mem_edgeInducedSubgraphs_iff.mp hH).2.2
    rw [oneDensity_def, oneDensity_def, show E(H).ncard = 1 by omega, hVH_two hH, hEcard, hVcard]
    norm_num
  have hdense : IsDense G := hsdense.isDense
  have hhom : IsHomogeneous G := (isDense_iff_isHomogeneous hconn).mp hdense
  have hβdeg_pmf : IsEdgePMF G βdeg := (isEdgePMF_iff G βdeg).mpr
    ⟨fun b _ ↦ by cases b <;> simp [βdeg],
      by rw [hE, finsum_mem_pair Bool.false_ne_true]; simp [βdeg]⟩
  have hnot_pos_deg : ¬ IsPosEdgePMF G βdeg := fun hpos ↦ by
    have hf := ((isPosEdgePMF_iff G βdeg).mp hpos).1 false (by simp [hE])
    simp [βdeg] at hf
  have hdense_deg : IsBetaDense G βdeg := by
    refine (isBetaDense_iff G βdeg).mpr ⟨hβdeg_pmf, fun H hH ↦ ?_⟩
    have hHG_le : H ≤ G :=
      ((isEdgeInducedSubgraph_def G H).mp (mem_edgeInducedSubgraphs_iff.mp hH).1).1
    have hEHfin := (Set.toFinite E(G)).subset hHG_le.edgeSet_mono
    have hEfin := Set.toFinite E(G)
    rw [betaDensity_def, betaDensity_self_of_isEdgePMF hβdeg_pmf, hVH_two hH, hVcard]
    have hsub_le : ∑ᶠ e ∈ E(H), βdeg e ≤ ∑ᶠ e ∈ E(G), βdeg e := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hEHfin, finsum_mem_eq_finite_toFinset_sum _ hEfin]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun e he ↦ hEfin.mem_toFinset.mpr (hHG_le.edgeSet_mono (hEHfin.mem_toFinset.mp he)))
        (fun b _ _ ↦ by cases b <;> simp [βdeg])
    rw [(isEdgePMF_iff G βdeg).mp hβdeg_pmf |>.2] at hsub_le; linarith
  exact ⟨hconn, hloop, hsdense, hdense, ((isStrictlyDense_iff G).mp hsdense).isBiconnected hconn,
    hhom, hβdeg_pmf, hnot_pos_deg, hdense_deg,
    (isBetaDense_iff_isBetaHomogeneous hconn).mp hdense_deg,
    fun hsd ↦ hnot_pos_deg (hsd.isPosEdgePMF hconn)⟩

end Witnesses

end Papers.arxiv_2404_06363

end
