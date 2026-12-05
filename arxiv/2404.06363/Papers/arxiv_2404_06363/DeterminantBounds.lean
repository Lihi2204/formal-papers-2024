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

public import Papers.arxiv_2404_06363.Barriers

/-!
# Laplacian Determinant Lower Bounds and the Fairest Edge Usage Problem

This module characterizes homogeneous lower bounds on the weighted graph Laplacian determinant
`det' L_σ ≥ c ∏_{e ∈ E(G)} σ(e)^{b(e)}` on finite connected loopless multigraphs (`Graph α β`),
derives the optimal constant `c* = |V(G)| exp(H(μ*))`, the attainment equivalence with strict
`β`-homogeneity, the average edge-exponent identity, and the unweighted Fairest Edge Usage (FEU)
corollaries, and verifies the complete theory on the 3-vertex triangle `K_3` from
`arXiv:2404.06363` (`main.tex`). All results in this module are
proved under standard Lean axioms:

1. **Laplacian determinant lower bounds and the unweighted FEU problem**:
   necessary and sufficient conditions (`b(E) = |V| - 1` and `β`-homogeneity for
   `β = (|V| - 1)⁻¹ b`) for `det' L_σ ≥ c ∏_{e ∈ E} σ(e)^{b(e)}`, optimal constant
   `c* = |V| exp(H(μ*))`, attainment iff strict `β`-homogeneity, average-exponent identity
   `|E|⁻¹ ∑_{e ∈ E} b(e) = (|V| - 1) / |E|`, and unweighted FEU corollaries.
2. **Intended-domain non-vacuity witness**:
   verification on the 3-vertex triangle `K_3` of strict density, strict homogeneity,
   biconnectivity, unique minimizer on `E(G)`, and sharp `det' L_σ` lower bound `c* = 9`.

## Main declarations

- `exists_pos_laplacianDet_lowerBound_iff`,
  `isGreatest_laplacianDet_lowerBound`,
  `exists_laplacianDet_eq_optimal_iff_isStrictlyBetaHomogeneous`,
  `avg_exponent_eq_of_laplacianDet_lowerBound`,
  `exists_pos_laplacianDet_feuBound_iff_isHomogeneous`,
  `exists_pos_laplacianDet_feuBound_attained_iff_isStrictlyHomogeneous`:
  Laplacian determinant bounds, optimal constant `c*`, average exponent identity, and unweighted
  FEU corollaries.
- `exists_triangle_strictlyDense_uniqueMinimizer_and_sharp_laplacianDet_witness`:
  intended-domain witness on `K_3`.

## Source correspondence

`main.tex` (`arXiv:2404.06363`):
- `\label{sec:det-bounds}`,
  `\label{eq:optimal-c}` (1110--1154): `exists_pos_laplacianDet_lowerBound_iff`,
  `isGreatest_laplacianDet_lowerBound`,
  `exists_laplacianDet_eq_optimal_iff_isStrictlyBetaHomogeneous`.
- `\label{sec:det-bounds}` average-exponent identity and unweighted FEU determinant bounds
  (1156--1168): `avg_exponent_eq_of_laplacianDet_lowerBound`,
  `exists_pos_laplacianDet_feuBound_iff_isHomogeneous`,
  `exists_pos_laplacianDet_feuBound_attained_iff_isStrictlyHomogeneous`.

## Formalization Notes

None.
-/

public section

open Filter Graph Set Topology
open scoped Graph

universe u v

namespace Papers.arxiv_2404_06363

/-! ### 1. Laplacian Determinant Bounds and the Unweighted FEU Problem -/

section DeterminantBounds
variable {α : Type u} {β : Type v} {G : Graph α β}

private lemma finprod_rpow_pos_of_isPosEdgeWeights [Finite E(G)] {σ : β → ℝ}
    (hσ : IsPosEdgeWeights G σ) (b : β → ℝ) :
    0 < ∏ᶠ e ∈ E(G), (σ e) ^ (b e) := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  rw [finprod_mem_eq_finite_toFinset_prod _ hEfin]
  exact Finset.prod_pos fun e he ↦
    Real.rpow_pos_of_pos ((isPosEdgeWeights_iff G σ).mp hσ e (hEfin.mem_toFinset.mp he)) (b e)

private lemma laplacianDet_eq_ncard_mul_treeWeightSum_normalize_mul_finprod
    [Fintype V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) (hE : E(G).Nonempty)
    {b : β → ℝ} (hb : IsPosEdgeWeights G b)
    (hb_sum : ∑ᶠ e ∈ E(G), b e = (V(G).ncard : ℝ) - 1)
    {σ : β → ℝ} (hσ : IsPosEdgeWeights G σ) :
    let βw : β → ℝ := fun e ↦ b e / ((V(G).ncard : ℝ) - 1)
    laplacianDet G σ =
      (V(G).ncard : ℝ) * treeWeightSum G (normalizeEdgeWeights G βw σ) *
        ∏ᶠ e ∈ E(G), (σ e) ^ (b e) := by
  intro βw
  have hβ : IsPosEdgePMF G βw := by
    dsimp only [βw]
    rw [← hb_sum]
    exact isPosEdgePMF_div_finsum hE hb
  have hVG_pos := hβ.isEdgePMF.ncard_vertexSet_sub_one_pos hG
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hprod_pos : 0 < ∏ᶠ e ∈ E(G), (σ e) ^ (b e) := finprod_rpow_pos_of_isPosEdgeWeights hσ b
  have hlog_prod : Real.log (∏ᶠ e ∈ E(G), (σ e) ^ (b e)) =
      ((V(G).ncard : ℝ) - 1) * ∑ᶠ e ∈ E(G), βw e * Real.log (σ e) := by
    rw [finprod_mem_eq_finite_toFinset_prod _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin,
      Real.log_prod fun e he ↦ (Real.rpow_pos_of_pos
        ((isPosEdgeWeights_iff G σ).mp hσ e (hEfin.mem_toFinset.mp he)) _).ne',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Real.log_rpow ((isPosEdgeWeights_iff G σ).mp hσ e (hEfin.mem_toFinset.mp he))]
    dsimp only [βw]
    field_simp [hVG_pos.ne']
  have hexp_g : Real.exp (scaleInvObj G βw σ) * (∏ᶠ e ∈ E(G), (σ e) ^ (b e)) =
      treeWeightSum G σ := by
    rw [scaleInvObj_def, ← hlog_prod, Real.exp_sub, Real.exp_log (treeWeightSum_pos hG hσ),
      Real.exp_log hprod_pos, div_mul_cancel₀ _ hprod_pos.ne']
  rw [laplacianDet_eq_ncard_mul_treeWeightSum hG σ,
    ← exp_scaleInvObj_eq_treeWeightSum_normalizeEdgeWeights hG hβ.isEdgePMF hσ,
    mul_assoc, hexp_g]

private lemma finsum_eq_ncard_vertexSet_sub_one_of_laplacianDet_lowerBound
    [Fintype V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) (hE : E(G).Nonempty)
    {b : β → ℝ}
    (hbound : ∃ c > 0, ∀ σ, IsPosEdgeWeights G σ →
      c * (∏ᶠ e ∈ E(G), (σ e) ^ (b e)) ≤ laplacianDet G σ) :
    ∑ᶠ e ∈ E(G), b e = (V(G).ncard : ℝ) - 1 := by
  obtain ⟨c, hc_pos, hle⟩ := hbound
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have h2V : 2 ≤ V(G).ncard := two_le_ncard_vertexSet_of_edgeSet_nonempty hG hE
  have hV_pos : (0 : ℝ) < (V(G).ncard : ℝ) := by
    have : (2 : ℝ) ≤ (V(G).ncard : ℝ) := Nat.ofNat_le_cast.mpr h2V
    linarith
  set S : ℝ := ∑ᶠ e ∈ E(G), b e
  set N : ℝ := (V(G).ncard : ℝ) - 1
  have hT_pos : (0 : ℝ) < (G.spanningTreeCount : ℝ) := Nat.cast_pos.mpr hG.spanningTreeCount_pos
  let K : ℝ := (V(G).ncard : ℝ) * (G.spanningTreeCount : ℝ)
  have hK_pos : 0 < K := mul_pos hV_pos hT_pos
  by_contra hne
  have hd_ne : S - N ≠ 0 := sub_ne_zero.mpr hne
  let B : ℝ := Real.log (K / c)
  let x : ℝ := (|B| + 1) / (S - N)
  let t : ℝ := Real.exp x
  have ht_pos : 0 < t := Real.exp_pos x
  have hσt_pos : IsPosEdgeWeights G (fun _ ↦ t) := (isPosEdgeWeights_iff G _).mpr fun _ _ ↦ ht_pos
  have hle_t := hle (fun _ ↦ t) hσt_pos
  have hprod_t : (∏ᶠ e ∈ E(G), t ^ (b e)) = t ^ S := by
    dsimp only [S]
    rw [finprod_mem_eq_finite_toFinset_prod _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin,
      Real.rpow_def_of_pos ht_pos, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun _ _ ↦ Real.rpow_def_of_pos ht_pos _
  have hdet_t : laplacianDet G (fun _ ↦ t) = K * t ^ N := by
    have hconst : (fun _ : β ↦ t) = fun _ ↦ t * (1 : ℝ) := funext fun _ ↦ (mul_one t).symm
    rw [laplacianDet_eq_ncard_mul_treeWeightSum hG, hconst,
      treeWeightSum_mul_rpow hG t (fun _ ↦ 1), treeWeightSum_one]
    dsimp only [K, N]; ring
  rw [hprod_t, hdet_t] at hle_t
  have hlog_le := Real.log_le_log (mul_pos hc_pos (Real.rpow_pos_of_pos ht_pos S)) hle_t
  rw [Real.log_mul hc_pos.ne' (Real.rpow_pos_of_pos ht_pos S).ne',
    Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos ht_pos N).ne',
    Real.log_rpow ht_pos, Real.log_rpow ht_pos] at hlog_le
  have hlin : (S - N) * Real.log t ≤ B := by
    dsimp only [B]
    rw [Real.log_div hK_pos.ne' hc_pos.ne']
    linarith
  dsimp only [t, x] at hlin
  rw [Real.log_exp, mul_div_cancel₀ _ hd_ne] at hlin
  linarith [le_abs_self B]

/-- **Characterization of homogeneous Laplacian determinant lower bounds.** Given strictly positive
edge exponents `b` on a finite connected loopless multigraph `G` with nonempty edge set, an
inequality `det' L_σ ≥ c ∏_{e ∈ E(G)} σ(e)^{b(e)}` holds for some `c > 0` and all positive edge
weights `σ` if and only if `∑_{e ∈ E(G)} b(e) = |V(G)| - 1` and `G` is `β`-homogeneous for
`β(e) = b(e) / (|V(G)| - 1)`. -/
theorem exists_pos_laplacianDet_lowerBound_iff
    (hG : G.Connected) [Fintype V(G)] [Finite E(G)] [G.Loopless] (hE : E(G).Nonempty)
    {b : β → ℝ} (hb : IsPosEdgeWeights G b) :
    (∃ c > 0, ∀ σ, IsPosEdgeWeights G σ →
        c * (∏ᶠ e ∈ E(G), (σ e) ^ (b e)) ≤ laplacianDet G σ) ↔
      (∑ᶠ e ∈ E(G), b e = (V(G).ncard : ℝ) - 1) ∧
        IsBetaHomogeneous G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1)) := by
  let βw : β → ℝ := fun e ↦ b e / ((V(G).ncard : ℝ) - 1)
  have h2V : 2 ≤ V(G).ncard := two_le_ncard_vertexSet_of_edgeSet_nonempty hG hE
  have hV_pos : (0 : ℝ) < (V(G).ncard : ℝ) := by
    have : (2 : ℝ) ≤ (V(G).ncard : ℝ) := Nat.ofNat_le_cast.mpr h2V
    linarith
  refine ⟨fun hex ↦ ?_, fun ⟨hb_sum, hhom⟩ ↦ ?_⟩
  · have hb_sum : ∑ᶠ e ∈ E(G), b e = (V(G).ncard : ℝ) - 1 :=
      finsum_eq_ncard_vertexSet_sub_one_of_laplacianDet_lowerBound hG hE hex
    obtain ⟨c, hc_pos, hbound⟩ := hex
    have hβ : IsPosEdgePMF G βw := by
      dsimp only [βw]; rw [← hb_sum]; exact isPosEdgePMF_div_finsum hE hb
    refine ⟨hb_sum, (exists_pos_lowerBound_minDetFeasible_iff_isBetaHomogeneous hG hβ).mp ?_⟩
    refine ⟨c / (V(G).ncard : ℝ), div_pos hc_pos hV_pos, fun σ hσ ↦ ?_⟩
    have hfeas_eq : minDetFeasible G βw = minDetFeasible G b := by
      dsimp only [βw]; rw [← hb_sum]; exact minDetFeasible_div_finsum hE hb
    obtain ⟨hσ_pos, hσ_norm⟩ := (mem_minDetFeasible_iff G b σ).mp (hfeas_eq ▸ hσ)
    have h1 := hbound σ hσ_pos
    rw [(isBetaNormalized_iff G b σ).mp hσ_norm, mul_one,
      laplacianDet_eq_ncard_mul_treeWeightSum hG σ] at h1
    exact (div_le_iff₀ hV_pos).mpr (by linarith)
  · have hβ : IsPosEdgePMF G βw := by
      dsimp only [βw]; rw [← hb_sum]; exact isPosEdgePMF_div_finsum hE hb
    have hinf := minDetInf_eq_exp_treeEntropy_of_isBetaHomogeneous hG hβ hhom
    let cStar : ℝ := (V(G).ncard : ℝ) * Real.exp (treeEntropy G (maxEntropyTreePMF G βw))
    refine ⟨cStar, mul_pos hV_pos (Real.exp_pos _), fun σ hσ ↦ ?_⟩
    rw [laplacianDet_eq_ncard_mul_treeWeightSum_normalize_mul_finprod hG hE hb hb_sum hσ]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
      (finprod_rpow_pos_of_isPosEdgeWeights hσ b).le
    rw [← hinf]
    exact minDetInf_le_of_mem_minDetFeasible
      (normalizeEdgeWeights_mem_minDetFeasible hβ.isEdgePMF hσ)

/-- **Optimal constant `c* = |V(G)| exp(H(μ*))` in the Laplacian determinant bound.** When
`b > 0` on `E(G)` satisfies `∑_{e ∈ E(G)} b(e) = |V(G)| - 1` and `G` is `β`-homogeneous for
`β(e) = b(e) / (|V(G)| - 1)`, the largest constant `c` satisfying
`det' L_σ ≥ c ∏_{e ∈ E(G)} σ(e)^{b(e)}` for all positive edge weights `σ` is
`|V(G)| exp(H(maxEntropyTreePMF G β))`. -/
theorem isGreatest_laplacianDet_lowerBound
    (hG : G.Connected) [Fintype V(G)] [Finite E(G)] [G.Loopless] (hE : E(G).Nonempty)
    {b : β → ℝ} (hb : IsPosEdgeWeights G b)
    (hb_sum : ∑ᶠ e ∈ E(G), b e = (V(G).ncard : ℝ) - 1)
    (hhom : IsBetaHomogeneous G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1))) :
    IsGreatest
      {c : ℝ | ∀ σ, IsPosEdgeWeights G σ →
        c * (∏ᶠ e ∈ E(G), (σ e) ^ (b e)) ≤ laplacianDet G σ}
      ((V(G).ncard : ℝ) *
        Real.exp (treeEntropy G
          (maxEntropyTreePMF G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1))))) := by
  let βw : β → ℝ := fun e ↦ b e / ((V(G).ncard : ℝ) - 1)
  have hβ : IsPosEdgePMF G βw := by
    dsimp only [βw]; rw [← hb_sum]; exact isPosEdgePMF_div_finsum hE hb
  have h2V : 2 ≤ V(G).ncard := two_le_ncard_vertexSet_of_edgeSet_nonempty hG hE
  have hV_pos : (0 : ℝ) < (V(G).ncard : ℝ) := by
    have : (2 : ℝ) ≤ (V(G).ncard : ℝ) := Nat.ofNat_le_cast.mpr h2V
    linarith
  have hinf := minDetInf_eq_exp_treeEntropy_of_isBetaHomogeneous hG hβ hhom
  refine ⟨fun σ hσ ↦ ?_, fun c hc ↦ ?_⟩
  · rw [laplacianDet_eq_ncard_mul_treeWeightSum_normalize_mul_finprod hG hE hb hb_sum hσ]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hV_pos.le)
      (finprod_rpow_pos_of_isPosEdgeWeights hσ b).le
    rw [← hinf]
    exact minDetInf_le_of_mem_minDetFeasible
      (normalizeEdgeWeights_mem_minDetFeasible hβ.isEdgePMF hσ)
  · have hfeas_eq : minDetFeasible G βw = minDetFeasible G b := by
      dsimp only [βw]; rw [← hb_sum]; exact minDetFeasible_div_finsum hE hb
    have hdiv_le : c / (V(G).ncard : ℝ) ≤ minDetInf G βw := by
      rw [minDetInf_def]
      refine le_csInf ((minDetFeasible_nonempty G βw).image (treeWeightSum G)) ?_
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨hσ_pos, hσ_norm⟩ := (mem_minDetFeasible_iff G b σ).mp (hfeas_eq ▸ hσ)
      have h1 := hc σ hσ_pos
      rw [(isBetaNormalized_iff G b σ).mp hσ_norm, mul_one,
        laplacianDet_eq_ncard_mul_treeWeightSum hG σ] at h1
      exact (div_le_iff₀ hV_pos).mpr (by linarith)
    rw [hinf] at hdiv_le
    have hmul := (div_le_iff₀ hV_pos).mp hdiv_le
    linarith

/-- **Attainment of the optimal Laplacian determinant bound iff strict `β`-homogeneity.** Under
`b > 0` on `E(G)` with `∑_{e ∈ E(G)} b(e) = |V(G)| - 1` and `G` `β`-homogeneous for
`β(e) = b(e) / (|V(G)| - 1)`, equality `det' L_σ = c* ∏_{e ∈ E(G)} σ(e)^{b(e)}` is attained by
some positive edge weights `σ` if and only if `G` is strictly `β`-homogeneous. -/
theorem exists_laplacianDet_eq_optimal_iff_isStrictlyBetaHomogeneous
    (hG : G.Connected) [Fintype V(G)] [Finite E(G)] [G.Loopless] (hE : E(G).Nonempty)
    {b : β → ℝ} (hb : IsPosEdgeWeights G b)
    (hb_sum : ∑ᶠ e ∈ E(G), b e = (V(G).ncard : ℝ) - 1)
    (hhom : IsBetaHomogeneous G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1))) :
    (∃ σ, IsPosEdgeWeights G σ ∧
      laplacianDet G σ =
        ((V(G).ncard : ℝ) *
          Real.exp (treeEntropy G
            (maxEntropyTreePMF G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1))))) *
          ∏ᶠ e ∈ E(G), (σ e) ^ (b e)) ↔
      IsStrictlyBetaHomogeneous G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1)) := by
  let βw : β → ℝ := fun e ↦ b e / ((V(G).ncard : ℝ) - 1)
  have hβ : IsPosEdgePMF G βw := by
    dsimp only [βw]; rw [← hb_sum]; exact isPosEdgePMF_div_finsum hE hb
  have h2V : 2 ≤ V(G).ncard := two_le_ncard_vertexSet_of_edgeSet_nonempty hG hE
  have hV_pos : (0 : ℝ) < (V(G).ncard : ℝ) := by
    have : (2 : ℝ) ≤ (V(G).ncard : ℝ) := Nat.ofNat_le_cast.mpr h2V
    linarith
  have hinf := minDetInf_eq_exp_treeEntropy_of_isBetaHomogeneous hG hβ hhom
  rw [← exists_isMinDetMinimizer_iff_isStrictlyBetaHomogeneous_of_isPosEdgePMF hG hβ]
  refine ⟨fun ⟨σ, hσ, heq⟩ ↦ ?_, fun ⟨σ, hmin⟩ ↦ ?_⟩
  · rw [laplacianDet_eq_ncard_mul_treeWeightSum_normalize_mul_finprod hG hE hb hb_sum hσ,
      ← hinf] at heq
    have hprod_pos := finprod_rpow_pos_of_isPosEdgeWeights hσ b
    have hmul_eq := mul_right_cancel₀ hprod_pos.ne' heq
    have htw_eq := mul_left_cancel₀ hV_pos.ne' hmul_eq
    exact ⟨normalizeEdgeWeights G βw σ, isMinDetMinimizer_iff_eq_minDetInf.mpr
      ⟨normalizeEdgeWeights_mem_minDetFeasible hβ.isEdgePMF hσ, htw_eq⟩⟩
  · obtain ⟨hfeas, htw_eq⟩ := isMinDetMinimizer_iff_eq_minDetInf.mp hmin
    have hσ_pos := (mem_minDetFeasible_iff G βw σ).mp hfeas |>.1
    refine ⟨σ, hσ_pos, ?_⟩
    rw [laplacianDet_eq_ncard_mul_treeWeightSum_normalize_mul_finprod hG hE hb hb_sum hσ_pos,
      normalizeEdgeWeights_eq_self_of_mem_minDetFeasible hfeas, htw_eq, hinf]

/-- **Average edge-exponent identity for Laplacian determinant lower bounds.** On a finite
connected loopless multigraph `G` with nonempty edge set, any exponent vector `b` supporting a
positive lower bound `det' L_σ ≥ c ∏_{e ∈ E(G)} σ(e)^{b(e)}` for all positive edge weights `σ` has
average value `|E(G)|⁻¹ ∑_{e ∈ E(G)} b(e) = (|V(G)| - 1) / |E(G)|`. -/
theorem avg_exponent_eq_of_laplacianDet_lowerBound
    (hG : G.Connected) [Fintype V(G)] [Finite E(G)] [G.Loopless] (hE : E(G).Nonempty)
    {b : β → ℝ}
    (hbound : ∃ c > 0, ∀ σ, IsPosEdgeWeights G σ →
      c * (∏ᶠ e ∈ E(G), (σ e) ^ (b e)) ≤ laplacianDet G σ) :
    (E(G).ncard : ℝ)⁻¹ * ∑ᶠ e ∈ E(G), b e = ((V(G).ncard : ℝ) - 1) / (E(G).ncard : ℝ) := by
  rw [finsum_eq_ncard_vertexSet_sub_one_of_laplacianDet_lowerBound hG hE hbound, inv_mul_eq_div]

private lemma finprod_const_rpow_eq_rpow_finprod [Finite E(G)] {σ : β → ℝ}
    (hσ : IsPosEdgeWeights G σ) (r : ℝ) :
    (∏ᶠ e ∈ E(G), (σ e) ^ r) = (∏ᶠ e ∈ E(G), σ e) ^ r := by
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hprod_pos : 0 < ∏ e ∈ hEfin.toFinset, σ e :=
    Finset.prod_pos fun e he ↦ (isPosEdgeWeights_iff G σ).mp hσ e (hEfin.mem_toFinset.mp he)
  rw [finprod_mem_eq_finite_toFinset_prod _ hEfin, finprod_mem_eq_finite_toFinset_prod _ hEfin,
    Real.rpow_def_of_pos hprod_pos,
    Real.log_prod fun e he ↦ ((isPosEdgeWeights_iff G σ).mp hσ e (hEfin.mem_toFinset.mp he)).ne',
    Finset.sum_mul, Real.exp_sum]
  exact Finset.prod_congr rfl fun e he ↦
    Real.rpow_def_of_pos ((isPosEdgeWeights_iff G σ).mp hσ e (hEfin.mem_toFinset.mp he)) r

private lemma feuExponent_props [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected)
    (hE : E(G).Nonempty) :
    let r : ℝ := ((V(G).ncard : ℝ) - 1) / (E(G).ncard : ℝ)
    let b : β → ℝ := fun _ ↦ r
    IsPosEdgeWeights G b ∧ (∑ᶠ e ∈ E(G), b e = (V(G).ncard : ℝ) - 1) ∧
      (fun e ↦ b e / ((V(G).ncard : ℝ) - 1)) = uniformEdgePMF G := by
  intro r b
  have hVG_pos := (isPosEdgePMF_uniformEdgePMF hE).isEdgePMF.ncard_vertexSet_sub_one_pos hG
  have hEfin : E(G).Finite := Set.toFinite E(G)
  have hEG_pos : (0 : ℝ) < (E(G).ncard : ℝ) := Nat.cast_pos.mpr ((Set.ncard_pos hEfin).mpr hE)
  refine ⟨(isPosEdgeWeights_iff G b).mpr fun _ _ ↦ div_pos hVG_pos hEG_pos, ?_, ?_⟩
  · dsimp only [b, r]
    rw [finsum_mem_eq_finite_toFinset_sum _ hEfin]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card E(G) hEfin]
    field_simp [hEG_pos.ne']
  · funext e
    dsimp only [b, r]
    rw [uniformEdgePMF_apply]
    field_simp [hVG_pos.ne', hEG_pos.ne']

/-- **Unweighted FEU determinant bound characterization of homogeneous multigraphs.** On a finite
connected loopless multigraph `G` with nonempty edge set, there exists `c > 0` such that
`det' L_σ ≥ c (∏_{e ∈ E(G)} σ(e))^{(|V(G)| - 1) / |E(G)|}` for all positive edge weights `σ` if
and only if `G` is homogeneous. -/
theorem exists_pos_laplacianDet_feuBound_iff_isHomogeneous
    (hG : G.Connected) [Fintype V(G)] [Finite E(G)] [G.Loopless] (hE : E(G).Nonempty) :
    (∃ c > 0, ∀ σ, IsPosEdgeWeights G σ →
        c * (∏ᶠ e ∈ E(G), σ e) ^ (((V(G).ncard : ℝ) - 1) / (E(G).ncard : ℝ)) ≤
          laplacianDet G σ) ↔
      IsHomogeneous G := by
  let r : ℝ := ((V(G).ncard : ℝ) - 1) / (E(G).ncard : ℝ)
  let b : β → ℝ := fun _ ↦ r
  obtain ⟨hb_pos, hb_sum, hb_div⟩ := feuExponent_props hG hE
  have hcongr : (∃ c > 0, ∀ σ, IsPosEdgeWeights G σ →
      c * (∏ᶠ e ∈ E(G), σ e) ^ r ≤ laplacianDet G σ) ↔
    (∃ c > 0, ∀ σ, IsPosEdgeWeights G σ →
      c * (∏ᶠ e ∈ E(G), (σ e) ^ (b e)) ≤ laplacianDet G σ) := by
    refine exists_congr fun c ↦ and_congr_right fun _ ↦ forall₂_congr fun σ hσ ↦ ?_
    rw [finprod_const_rpow_eq_rpow_finprod hσ r]
  rw [hcongr, exists_pos_laplacianDet_lowerBound_iff hG hE hb_pos, hb_div,
    and_iff_right hb_sum, ← isHomogeneous_iff]

/-- **Unweighted FEU attainment characterization of strictly homogeneous multigraphs.** On a finite
connected loopless multigraph `G` with nonempty edge set, there exists `c > 0` such that
`det' L_σ ≥ c (∏_{e ∈ E(G)} σ(e))^{(|V(G)| - 1) / |E(G)|}` holds for all positive `σ` and is
attained at some positive `σ₀` if and only if `G` is strictly homogeneous. -/
theorem exists_pos_laplacianDet_feuBound_attained_iff_isStrictlyHomogeneous
    (hG : G.Connected) [Fintype V(G)] [Finite E(G)] [G.Loopless] (hE : E(G).Nonempty) :
    (∃ c > 0,
      (∀ σ, IsPosEdgeWeights G σ →
        c * (∏ᶠ e ∈ E(G), σ e) ^ (((V(G).ncard : ℝ) - 1) / (E(G).ncard : ℝ)) ≤
          laplacianDet G σ) ∧
      ∃ σ₀, IsPosEdgeWeights G σ₀ ∧
        laplacianDet G σ₀ =
          c * (∏ᶠ e ∈ E(G), σ₀ e) ^ (((V(G).ncard : ℝ) - 1) / (E(G).ncard : ℝ))) ↔
      IsStrictlyHomogeneous G := by
  let r : ℝ := ((V(G).ncard : ℝ) - 1) / (E(G).ncard : ℝ)
  let b : β → ℝ := fun _ ↦ r
  have h2V : 2 ≤ V(G).ncard := two_le_ncard_vertexSet_of_edgeSet_nonempty hG hE
  have hV_pos : (0 : ℝ) < (V(G).ncard : ℝ) := by
    have : (2 : ℝ) ≤ (V(G).ncard : ℝ) := Nat.ofNat_le_cast.mpr h2V
    linarith
  obtain ⟨hb_pos, hb_sum, hb_div⟩ := feuExponent_props hG hE
  refine ⟨fun ⟨c, hc_pos, hc_le, σ₀, hσ₀_pos, hσ₀_eq⟩ ↦ ?_, fun hshom ↦ ?_⟩
  · have hhom : IsHomogeneous G :=
      (exists_pos_laplacianDet_feuBound_iff_isHomogeneous hG hE).mp ⟨c, hc_pos, hc_le⟩
    have hhom_b : IsBetaHomogeneous G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1)) := by
      rw [hb_div]; exact (isHomogeneous_iff G).mp hhom
    obtain ⟨hcStar_mem, hcStar_ub⟩ :=
      isGreatest_laplacianDet_lowerBound hG hE hb_pos hb_sum hhom_b
    let cStar : ℝ := (V(G).ncard : ℝ) *
      Real.exp (treeEntropy G (maxEntropyTreePMF G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1))))
    have hc_le_star : c ≤ cStar := hcStar_ub fun σ hσ ↦ by
      rw [finprod_const_rpow_eq_rpow_finprod hσ r]
      exact hc_le σ hσ
    have hstar_le_c : cStar ≤ c := by
      have h1 : cStar * (∏ᶠ e ∈ E(G), (σ₀ e) ^ (b e)) ≤ laplacianDet G σ₀ := hcStar_mem σ₀ hσ₀_pos
      rw [finprod_const_rpow_eq_rpow_finprod hσ₀_pos r, hσ₀_eq] at h1
      have hprod_pos : 0 < (∏ᶠ e ∈ E(G), σ₀ e) ^ r := by
        rw [← finprod_const_rpow_eq_rpow_finprod hσ₀_pos r]
        exact finprod_rpow_pos_of_isPosEdgeWeights hσ₀_pos b
      exact le_of_mul_le_mul_right h1 hprod_pos
    have hc_eq : c = cStar := le_antisymm hc_le_star hstar_le_c
    have hshom_b : IsStrictlyBetaHomogeneous G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1)) :=
      (exists_laplacianDet_eq_optimal_iff_isStrictlyBetaHomogeneous hG hE hb_pos hb_sum
        hhom_b).mp ⟨σ₀, hσ₀_pos, by
          change laplacianDet G σ₀ = cStar * ∏ᶠ e ∈ E(G), (σ₀ e) ^ (b e)
          rw [finprod_const_rpow_eq_rpow_finprod hσ₀_pos r, ← hc_eq]
          exact hσ₀_eq⟩
    rw [hb_div] at hshom_b
    exact (isStrictlyHomogeneous_iff G).mpr hshom_b
  · let cStar : ℝ := (V(G).ncard : ℝ) *
      Real.exp (treeEntropy G (maxEntropyTreePMF G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1))))
    have hhom_b : IsBetaHomogeneous G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1)) := by
      rw [hb_div]; exact (isHomogeneous_iff G).mp (hshom.isHomogeneous hG)
    have hshom_b : IsStrictlyBetaHomogeneous G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1)) := by
      rw [hb_div]; exact (isStrictlyHomogeneous_iff G).mp hshom
    obtain ⟨hcStar_mem, -⟩ := isGreatest_laplacianDet_lowerBound hG hE hb_pos hb_sum hhom_b
    obtain ⟨σ₀, hσ₀_pos, hσ₀_eq⟩ :=
      (exists_laplacianDet_eq_optimal_iff_isStrictlyBetaHomogeneous hG hE hb_pos hb_sum
        hhom_b).mpr hshom_b
    refine ⟨cStar, mul_pos hV_pos (Real.exp_pos _), fun σ hσ ↦ ?_, σ₀, hσ₀_pos, ?_⟩
    · rw [← finprod_const_rpow_eq_rpow_finprod hσ r]
      exact hcStar_mem σ hσ
    · rw [← finprod_const_rpow_eq_rpow_finprod hσ₀_pos r]
      exact hσ₀_eq

end DeterminantBounds

/-! ### 2. Intended-Domain Non-Vacuity Witness on the 3-Vertex Triangle `K_3` -/

section Witnesses

/-- Intended-domain non-vacuity witness on the 3-vertex triangle multigraph
`Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))`: it is biconnected, strictly `1`-dense, and
strictly homogeneous, has `fun _ ↦ 1` as the unique minimum-determinant minimizer on `E(G)`
(`minDetInf = 3`), and satisfies the sharp FEU Laplacian determinant lower bound `det' L_σ ≥ 9 *
(∏_{e ∈ E(G)} σ(e))^{2/3}` with optimal constant `c* = 9` attained at `fun _ ↦ 1`. -/
theorem exists_triangle_strictlyDense_uniqueMinimizer_and_sharp_laplacianDet_witness :
    let G : Graph (Fin 3) (Sym2 (Fin 3)) := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 3))
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    G.Connected ∧ G.Loopless ∧ IsBiconnected G ∧ IsStrictlyDense G ∧ IsStrictlyHomogeneous G ∧
      IsMinDetMinimizer G (uniformEdgePMF G) (fun _ ↦ (1 : ℝ)) ∧
      (∀ σ, IsMinDetMinimizer G (uniformEdgePMF G) σ → Set.EqOn σ (fun _ ↦ (1 : ℝ)) E(G)) ∧
      minDetInf G (uniformEdgePMF G) = 3 ∧
      IsGreatest
        {c : ℝ | ∀ σ, IsPosEdgeWeights G σ →
          c * (∏ᶠ e ∈ E(G), σ e) ^ (((V(G).ncard : ℝ) - 1) / (E(G).ncard : ℝ)) ≤
            laplacianDet G σ} 9 ∧
      laplacianDet G (fun _ ↦ (1 : ℝ)) = 9 := by
  intro G _
  let S : SimpleGraph (Fin 3) := ⊤
  have hloop : G.Loopless := ⟨fun e x hx ↦ by
    rw [← isLink_self_iff, ofSimpleGraph_isLink] at hx
    exact (S.mem_edgeSet.mp (hx.1 ▸ hx.2)).ne rfl⟩
  have hvc2 : G.IsVertexConnected 2 := by
    rw [isVertexConnected_ofSimpleGraph_iff]
    refine SimpleGraph.isVertexConnected_iff.mpr
      ⟨by simp only [Nat.cast_ofNat, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; decide, ?_⟩
    intro _ _ ⟨u, _⟩ ⟨v, _⟩
    by_cases huv : u = v
    · subst huv; exact .rfl
    · exact SimpleGraph.Adj.reachable (by simp [huv])
  have hbi : IsBiconnected G := isBiconnected_of_isVertexConnected hvc2
  have hconn : G.Connected := hbi.connected
  have hVG_card : V(G).ncard = 3 := by
    change (univ : Set (Fin 3)).ncard = 3
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  let e01 : Sym2 (Fin 3) := s(0, 1)
  let e12 : Sym2 (Fin 3) := s(1, 2)
  let e02 : Sym2 (Fin 3) := s(0, 2)
  let Ef : Finset (Sym2 (Fin 3)) := {e01, e12, e02}
  have hEf_eq : E(G) = (Ef : Set (Sym2 (Fin 3))) := by
    ext e
    induction e using Sym2.ind with | _ a b => ?_
    have heG : s(a, b) ∈ E(G) ↔ S.Adj a b := S.mem_edgeSet
    rw [heG, Finset.mem_coe]
    fin_cases a <;> fin_cases b <;> decide
  have hE_card : E(G).ncard = 3 := by
    rw [hEf_eq, ncard_coe_finset]; decide
  have hE_ne : E(G).Nonempty := ⟨e01, by rw [hEf_eq]; decide⟩
  have hposPMF : IsPosEdgePMF G (uniformEdgePMF G) := isPosEdgePMF_uniformEdgePMF hE_ne
  let T1 : Set (Sym2 (Fin 3)) := ({e01, e12} : Finset (Sym2 (Fin 3)))
  let T2 : Set (Sym2 (Fin 3)) := ({e01, e02} : Finset (Sym2 (Fin 3)))
  let T3 : Set (Sym2 (Fin 3)) := ({e12, e02} : Finset (Sym2 (Fin 3)))
  have h01G : G.IsLink e01 0 1 := by simp [G, e01]
  have h12G : G.IsLink e12 1 2 := by simp [G, e12]
  have h02G : G.IsLink e02 0 2 := by simp [G, e02]
  have hT1_st : T1 ∈ G.spanningTreeSets := by
    rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
    refine ⟨by rw [hEf_eq, Finset.coe_subset]; decide, ?_,
      by rw [ncard_coe_finset, hVG_card]; decide⟩
    rw [connected_iff_forall_reachable]
    refine ⟨⟨1, by simp [G]⟩, fun x y _ _ ↦ ?_⟩
    have hl01 : (G.restrict T1).IsLink e01 0 1 :=
      (restrict_isLink G T1 e01 0 1).mpr ⟨by decide, h01G⟩
    have hl12 : (G.restrict T1).IsLink e12 1 2 :=
      (restrict_isLink G T1 e12 1 2).mpr ⟨by decide, h12G⟩
    have hr1 : ∀ z : Fin 3, (G.restrict T1).Reachable z 1 := fun z ↦ by
      fin_cases z
      · exact hl01.reachable
      · exact Reachable.refl (by simp [G])
      · exact hl12.symm.reachable
    exact (hr1 x).trans (hr1 y).symm
  have hT2_st : T2 ∈ G.spanningTreeSets := by
    rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
    refine ⟨by rw [hEf_eq, Finset.coe_subset]; decide, ?_,
      by rw [ncard_coe_finset, hVG_card]; decide⟩
    rw [connected_iff_forall_reachable]
    refine ⟨⟨0, by simp [G]⟩, fun x y _ _ ↦ ?_⟩
    have hl01 : (G.restrict T2).IsLink e01 0 1 :=
      (restrict_isLink G T2 e01 0 1).mpr ⟨by decide, h01G⟩
    have hl02 : (G.restrict T2).IsLink e02 0 2 :=
      (restrict_isLink G T2 e02 0 2).mpr ⟨by decide, h02G⟩
    have hr0 : ∀ z : Fin 3, (G.restrict T2).Reachable z 0 := fun z ↦ by
      fin_cases z
      · exact Reachable.refl (by simp [G])
      · exact hl01.symm.reachable
      · exact hl02.symm.reachable
    exact (hr0 x).trans (hr0 y).symm
  have hT3_st : T3 ∈ G.spanningTreeSets := by
    rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
    refine ⟨by rw [hEf_eq, Finset.coe_subset]; decide, ?_,
      by rw [ncard_coe_finset, hVG_card]; decide⟩
    rw [connected_iff_forall_reachable]
    refine ⟨⟨2, by simp [G]⟩, fun x y _ _ ↦ ?_⟩
    have hl12 : (G.restrict T3).IsLink e12 1 2 :=
      (restrict_isLink G T3 e12 1 2).mpr ⟨by decide, h12G⟩
    have hl02 : (G.restrict T3).IsLink e02 0 2 :=
      (restrict_isLink G T3 e02 0 2).mpr ⟨by decide, h02G⟩
    have hr2 : ∀ z : Fin 3, (G.restrict T3).Reachable z 2 := fun z ↦ by
      fin_cases z
      · exact hl02.reachable
      · exact hl12.reachable
      · exact Reachable.refl (by simp [G])
    exact (hr2 x).trans (hr2 y).symm
  have hst_eq : G.spanningTreeSets = {T1, T2, T3} := by
    refine Subset.antisymm (fun γ hγ ↦ ?_) (fun γ hγ ↦ by
      rcases hγ with rfl | rfl | rfl
      · exact hT1_st
      · exact hT2_st
      · exact hT3_st)
    obtain ⟨hγ_sub, -, hγ_card⟩ := G.mem_spanningTreeSets_iff_connected_and_ncard.mp hγ
    have hsdiff_card : (E(G) \ γ).ncard = 1 := by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hγ_sub (Set.toFinite E(G))
      omega
    obtain ⟨e_om, he_om⟩ := Set.ncard_eq_one.mp hsdiff_card
    have he_om_E : e_om ∈ Ef := by
      have : e_om ∈ E(G) \ γ := he_om ▸ mem_singleton e_om
      exact Finset.mem_coe.mp (hEf_eq ▸ this.1)
    have hγ_recover : γ = E(G) \ {e_om} := by
      rw [← he_om, Set.sdiff_sdiff_right_self, inter_eq_right.mpr hγ_sub]
    rcases Finset.mem_insert.mp he_om_E with rfl | hrest1
    · right; right
      rw [mem_singleton_iff, hγ_recover, hEf_eq, ← Finset.coe_erase, Finset.coe_inj]
      decide
    · rcases Finset.mem_insert.mp hrest1 with rfl | hrest2
      · right; left
        rw [hγ_recover, hEf_eq, ← Finset.coe_erase, Finset.coe_inj]
        decide
      · have rfl_eq : e_om = e02 := Finset.mem_singleton.mp hrest2
        subst rfl_eq
        left
        rw [hγ_recover, hEf_eq, ← Finset.coe_erase, Finset.coe_inj]
        decide
  have hT12 : T1 ≠ T2 := by rw [ne_eq, Finset.coe_inj]; decide
  have hT13 : T1 ≠ T3 := by rw [ne_eq, Finset.coe_inj]; decide
  have hT23 : T2 ≠ T3 := by rw [ne_eq, Finset.coe_inj]; decide
  have htw1 : treeWeightSum G (fun _ ↦ (1 : ℝ)) = 3 := by
    rw [treeWeightSum_one, spanningTreeCount_def, hst_eq,
      Set.ncard_insert_of_notMem (by simp [hT12, hT13]) (Set.toFinite _),
      Set.ncard_pair hT23]
    norm_num
  have hmin1 : IsMinDetMinimizer G (uniformEdgePMF G) (fun _ ↦ (1 : ℝ)) := by
    refine (isMinDetMinimizer_iff_edgeUsage_wustPMF hconn hposPMF.isEdgePMF).mpr
      ⟨one_mem_minDetFeasible G _, fun e he ↦ ?_⟩
    rw [edgeUsage_wustPMF_eq_div, htw1, hVG_card, uniformEdgePMF_apply, hE_card, hst_eq,
      finsum_mem_insert _ (by simp [hT12, hT13]) (Set.toFinite _), finsum_mem_pair hT23]
    simp only [treeWeight_one, mul_one]
    have heEf : e ∈ Ef := Finset.mem_coe.mp (hEf_eq ▸ he)
    rcases Finset.mem_insert.mp heEf with rfl | hr1
    · rw [edgeUsageMatrix_of_mem G (by decide : e01 ∈ T1),
        edgeUsageMatrix_of_mem G (by decide : e01 ∈ T2),
        edgeUsageMatrix_of_notMem G (by decide : e01 ∉ T3)]; norm_num
    · rcases Finset.mem_insert.mp hr1 with rfl | hr2
      · rw [edgeUsageMatrix_of_mem G (by decide : e12 ∈ T1),
          edgeUsageMatrix_of_notMem G (by decide : e12 ∉ T2),
          edgeUsageMatrix_of_mem G (by decide : e12 ∈ T3)]; norm_num
      · have he02 : e = e02 := Finset.mem_singleton.mp hr2
        subst he02
        rw [edgeUsageMatrix_of_notMem G (by decide : e02 ∉ T1),
          edgeUsageMatrix_of_mem G (by decide : e02 ∈ T2),
          edgeUsageMatrix_of_mem G (by decide : e02 ∈ T3)]; norm_num
  have hinf : minDetInf G (uniformEdgePMF G) = 3 :=
    ((isMinDetMinimizer_iff_eq_minDetInf.mp hmin1).2).symm.trans htw1
  have hshom : IsStrictlyHomogeneous G :=
    (isStrictlyHomogeneous_iff G).mpr (hmin1.isStrictlyBetaHomogeneous hconn hposPMF.isEdgePMF)
  have hsd : IsStrictlyDense G :=
    (isStrictlyDense_iff_isStrictlyHomogeneous_and_isBiconnected hconn).mpr ⟨hshom, hbi⟩
  have huniq : ∀ σ, IsMinDetMinimizer G (uniformEdgePMF G) σ →
      Set.EqOn σ (fun _ ↦ (1 : ℝ)) E(G) :=
    fun σ hminσ ↦ hbi.eqOn_of_isMinDetMinimizer hposPMF hminσ hmin1
  have hdet1 : laplacianDet G (fun _ ↦ (1 : ℝ)) = 9 := by
    rw [laplacianDet_eq_ncard_mul_treeWeightSum hconn, hVG_card, htw1]; norm_num
  let r : ℝ := ((V(G).ncard : ℝ) - 1) / (E(G).ncard : ℝ)
  let b : Sym2 (Fin 3) → ℝ := fun _ ↦ r
  obtain ⟨hb_pos, hb_sum, hb_div⟩ := feuExponent_props hconn hE_ne
  have hhom_b : IsBetaHomogeneous G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1)) := by
    rw [hb_div]; exact (isHomogeneous_iff G).mp (hshom.isHomogeneous hconn)
  have hcStar_eq : (V(G).ncard : ℝ) *
      Real.exp (treeEntropy G
        (maxEntropyTreePMF G (fun e ↦ b e / ((V(G).ncard : ℝ) - 1)))) = 9 := by
    rw [hb_div, ← minDetInf_eq_exp_treeEntropy_of_isBetaHomogeneous hconn hposPMF
      ((isHomogeneous_iff G).mp (hshom.isHomogeneous hconn)), hinf, hVG_card]
    norm_num
  have hgreat_b := isGreatest_laplacianDet_lowerBound hconn hE_ne hb_pos hb_sum hhom_b
  rw [hcStar_eq] at hgreat_b
  have hset_eq : {c : ℝ | ∀ σ, IsPosEdgeWeights G σ →
      c * (∏ᶠ e ∈ E(G), σ e) ^ r ≤ laplacianDet G σ} =
    {c : ℝ | ∀ σ, IsPosEdgeWeights G σ →
      c * (∏ᶠ e ∈ E(G), (σ e) ^ (b e)) ≤ laplacianDet G σ} := by
    ext c
    exact forall₂_congr fun σ hσ ↦ by rw [finprod_const_rpow_eq_rpow_finprod hσ r]
  have hgreat_feu : IsGreatest
      {c : ℝ | ∀ σ, IsPosEdgeWeights G σ →
        c * (∏ᶠ e ∈ E(G), σ e) ^ r ≤ laplacianDet G σ} 9 := hset_eq ▸ hgreat_b
  exact ⟨hconn, hloop, hbi, hsd, hshom, hmin1, huniq, hinf, hgreat_feu, hdet1⟩

end Witnesses

end Papers.arxiv_2404_06363

end
