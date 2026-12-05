module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Jha, "Residual-Based a Posteriori
   Error Estimators for Algebraic Stabilizations", arXiv:2404.02804,
   https://arxiv.org/abs/2404.02804. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02804.ErrorIdentity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SMUAS Dirichlet/Constant Properties and Energy-Weighted Approximation Bounds

This module proves the limiter boundary/constant properties and energy-weighted interpolation,
trace, and edge inverse bounds used in Section 3 (`sec:apost`) of `arXiv:2404.02804`:

1. **SMUAS Dirichlet limiter & constant-argument vanishing (`smuasLimiter_eq_one_of_dirichlet`,
   `asStabForm_const_left`, `asStabForm_const_right`)**: SMUAS sets `R_i^± = 1` and `α_{ij} = 1`
   at Dirichlet nodes, and `b_h(u; ·, ·)` vanishes whenever either test or trial argument is
   constant.
2. **Energy-weighted interpolation, trace, and edge inverse bounds
   (`cell_interp_min_weighted_bound`, `facet_trace_min_weighted_bound`,
   `edge_inverse_min_weighted_bound`)**: combining the separate `L^2` and `H^1` Scott–Zhang
   interpolation estimates (`[BS08, Cor. 4.8.15]`), facet trace estimates (`[Ver13, Sec. 3.3]`),
   and edge inverse/trace estimates (`[BS08, Lem. 4.5.3]`, `[Jha20, Rem. 9]`) into the
   `min`-weighted bounds by `‖u - u_h‖_a^2`.

## Main declarations

* `Papers.«arxiv-2404.02804».smuasRPlus_eq_one_of_dirichlet`,
  `Papers.«arxiv-2404.02804».smuasRMinus_eq_one_of_dirichlet`,
  `Papers.«arxiv-2404.02804».smuasLimiter_eq_one_of_dirichlet`: Dirichlet limiter property.
* `Papers.«arxiv-2404.02804».asStabForm_const_left`,
  `Papers.«arxiv-2404.02804».asStabForm_const_right`: vanishing of `b_h` on constants.
* `Papers.«arxiv-2404.02804».cell_interp_min_weighted_bound`,
  `Papers.«arxiv-2404.02804».facet_trace_min_weighted_bound`,
  `Papers.«arxiv-2404.02804».edge_inverse_min_weighted_bound`: energy-weighted interpolation,
  trace, and edge inverse bounds.

## Source correspondence

* `algebraic_stab.tex` (Step 3 Dirichlet rule, line 59):
  `smuasRPlus_eq_one_of_dirichlet`, `smuasRMinus_eq_one_of_dirichlet`,
  `smuasLimiter_eq_one_of_dirichlet`.
* `afc_apost.tex` (`\label{eq:est_all_00}`,
  `\label{eq:post_upper_bound}`): `cell_interp_min_weighted_bound`,
  `facet_trace_min_weighted_bound`, `edge_inverse_min_weighted_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_02804

open FiniteElement MeasureTheory Metric Set
open scoped RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Dirichlet Limiter Identity and Constant-Argument Vanishing -/

section SMUASAndStabilizationProperties

variable {d N : ℕ}

/-- SMUAS Step 3 sets `R_i^+ = 1` at Dirichlet nodes (`isDirichlet i = true`). -/
theorem smuasRPlus_eq_one_of_dirichlet (A D : Matrix (Fin N) (Fin N) ℝ)
    (isDirichlet : Fin N → Bool) (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d])
    (x : Fin N → Euc[d]) {i : Fin N} (hi : isDirichlet i = true) :
    smuasRPlus A D isDirichlet uVal gradCell x i = 1 := by
  simp [smuasRPlus_def, hi]

/-- SMUAS Step 3 sets `R_i^- = 1` at Dirichlet nodes (`isDirichlet i = true`). -/
theorem smuasRMinus_eq_one_of_dirichlet (A D : Matrix (Fin N) (Fin N) ℝ)
    (isDirichlet : Fin N → Bool) (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d])
    (x : Fin N → Euc[d]) {i : Fin N} (hi : isDirichlet i = true) :
    smuasRMinus A D isDirichlet uVal gradCell x i = 1 := by
  simp [smuasRMinus_def, hi]

/-- SMUAS Step 4 yields `α_{ij} = 1` whenever `i` is a Dirichlet node (`isDirichlet i = true`). -/
theorem smuasLimiter_eq_one_of_dirichlet (A D : Matrix (Fin N) (Fin N) ℝ)
    (isDirichlet : Fin N → Bool) (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d])
    (x : Fin N → Euc[d]) {i : Fin N} (hi : isDirichlet i = true) (j : Fin N) :
    smuasLimiter A D isDirichlet uVal gradCell x i j = 1 := by
  rw [smuasLimiter_def, smuasRPlus_eq_one_of_dirichlet A D isDirichlet uVal gradCell x hi,
    smuasRMinus_eq_one_of_dirichlet A D isDirichlet uVal gradCell x hi]
  split_ifs <;> rfl

/-- Zero-column-sum consequence: `b_h(u; v, c) = 0` for any constant function `x ↦ c`. -/
theorem asStabForm_const_right (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (u v : Euc[d] → ℝ) (c : ℝ) :
    asStabForm A limiter x u v (fun _ ↦ c) = 0 := by
  rw [asStabForm_def, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hfac : (∑ i : Fin N, asStabCoeff A limiter u i j * v (x j) * c) =
      (∑ i : Fin N, asStabCoeff A limiter u i j) * (v (x j) * c) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfac, sum_asStabCoeff_left, zero_mul]

/-- Zero-row-sum consequence: `b_h(u; c, w) = 0` for any constant function `x ↦ c`. -/
theorem asStabForm_const_left (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d]) (u : Euc[d] → ℝ) (c : ℝ) (w : Euc[d] → ℝ) :
    asStabForm A limiter x u (fun _ ↦ c) w = 0 := by
  rw [asStabForm_symm, asStabForm_const_right]

end SMUASAndStabilizationProperties

/-! ### 2. Energy-Weighted Interpolation, Trace, and Edge Inverse Bounds -/

section WeightedInterpolationBounds

private lemma min_inv_mul_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    r ^ 2 / min a b ≤ r ^ 2 / a + r ^ 2 / b := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab]
    have hnn : 0 ≤ r ^ 2 / b := div_nonneg (sq_nonneg r) hb.le
    linarith
  · rw [min_eq_right (le_of_not_ge hab)]
    have hnn : 0 ≤ r ^ 2 / a := div_nonneg (sq_nonneg r) ha.le
    linarith

/-- Positive diameter of every facet of a non-degenerate `d`-simplex when `2 ≤ d`. -/
theorem diam_simplexFace_pos_of_two_le {d : ℕ} (hd : 2 ≤ d)
    (T : MeshSimplex[d]) (i : Fin (d + 1)) : 0 < Metric.diam (simplexFace T i) := by
  have hcard : 1 < (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hj₁₂⟩ := Finset.one_lt_card.mp hcard
  have hj₁_ne : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
  have hj₂_ne : j₂ ≠ i := (Finset.mem_erase.mp hj₂).1
  have hv_mem : ∀ {j : Fin (d + 1)}, j ≠ i → T.points j ∈ simplexFace T i := by
    intro j hji
    refine ⟨(mem_closedInterior_iff_barycentricCoord_nonneg T (T.points j)).mpr fun k ↦ ?_, ?_⟩
    · rw [barycentricCoord_apply_vertex]
      split_ifs <;> norm_num
    · change barycentricCoord T i (T.points j) = 0
      rw [barycentricCoord_apply_vertex]
      simp [hji.symm]
  have hne_pts : T.points j₁ ≠ T.points j₂ := T.independent.injective.ne hj₁₂
  exact (dist_pos.mpr hne_pts).trans_le
    (Metric.dist_le_diam_of_mem (isCompact_simplexFace T i).isBounded
      (hv_mem hj₁_ne) (hv_mem hj₂_ne))

variable {d : ℕ}

/-- Energy-weighted Scott–Zhang cell approximation bound (`[BS08, Cor. 4.8.15]`):
combining the `L^2` stability bound `∑_T ‖w - I_h w‖_{0,T}^2 ≤ C_I^2 ‖w‖_{0,Ω}^2` and the
`H^1` approximation bound `∑_T h_T^{-2} ‖w - I_h w‖_{0,T}^2 ≤ C_I^2 ‖∇w‖_{0,Ω}^2` yields the
`min{C_I^2 / σ, C_I^2 h_T^2 / ε}`-weighted sum bound by `‖w‖_a^2`. -/
theorem cell_interp_min_weighted_bound [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q) {ε σ C_I : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hCI : 0 < C_I)
    {w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (errFun : Euc[d] → ℝ)
    (hl2 : ∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (errFun x) ^ 2 ≤
      C_I ^ 2 * ‖TauCeti.W1p.value w‖ ^ 2)
    (hh1 : ∑ T ∈ mesh.attach, (Metric.diam T.1.closedInterior)⁻¹ ^ 2 *
        ∫ x in T.1.closedInterior, (errFun x) ^ 2 ≤
      C_I ^ 2 * ‖TauCeti.W1p.gradient w‖ ^ 2) :
    ∑ T ∈ mesh.attach,
      (∫ x in T.1.closedInterior, (errFun x) ^ 2) /
        min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) ≤
      energyNormSq ε σ w := by
  have hterm : ∀ T ∈ mesh.attach,
      (∫ x in T.1.closedInterior, (errFun x) ^ 2) /
        min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) ≤
      (σ / C_I ^ 2) * (∫ x in T.1.closedInterior, (errFun x) ^ 2) +
        (ε / C_I ^ 2) * ((Metric.diam T.1.closedInterior)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, (errFun x) ^ 2) := by
    intro T _
    have hdiam : 0 < Metric.diam T.1.closedInterior := diam_closedInterior_pos T.1
    have ha : 0 < C_I ^ 2 / σ := div_pos (sq_pos_of_pos hCI) hσ
    have hb : 0 < C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε := by positivity
    have hmin := min_inv_mul_sq_le ha hb
      (Real.sqrt (∫ x in T.1.closedInterior, (errFun x) ^ 2))
    have hint_nn : 0 ≤ ∫ x in T.1.closedInterior, (errFun x) ^ 2 :=
      setIntegral_nonneg (isClosed_closedInterior T.1).measurableSet fun x _ ↦ sq_nonneg _
    rw [Real.sq_sqrt hint_nn] at hmin
    have h1 : (∫ x in T.1.closedInterior, (errFun x) ^ 2) / (C_I ^ 2 / σ) =
        (σ / C_I ^ 2) * ∫ x in T.1.closedInterior, (errFun x) ^ 2 := by
      field_simp [hCI.ne', hσ.ne']
    have h2 : (∫ x in T.1.closedInterior, (errFun x) ^ 2) /
        (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) =
        (ε / C_I ^ 2) * ((Metric.diam T.1.closedInterior)⁻¹ ^ 2 *
          ∫ x in T.1.closedInterior, (errFun x) ^ 2) := by
      field_simp [hCI.ne', hε.ne', hdiam.ne']
    linarith
  calc ∑ T ∈ mesh.attach,
        (∫ x in T.1.closedInterior, (errFun x) ^ 2) /
          min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε)
      ≤ ∑ T ∈ mesh.attach,
          ((σ / C_I ^ 2) * (∫ x in T.1.closedInterior, (errFun x) ^ 2) +
            (ε / C_I ^ 2) * ((Metric.diam T.1.closedInterior)⁻¹ ^ 2 *
              ∫ x in T.1.closedInterior, (errFun x) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (σ / C_I ^ 2) * (∑ T ∈ mesh.attach, ∫ x in T.1.closedInterior, (errFun x) ^ 2) +
          (ε / C_I ^ 2) * (∑ T ∈ mesh.attach, (Metric.diam T.1.closedInterior)⁻¹ ^ 2 *
            ∫ x in T.1.closedInterior, (errFun x) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (σ / C_I ^ 2) * (C_I ^ 2 * ‖TauCeti.W1p.value w‖ ^ 2) +
          (ε / C_I ^ 2) * (C_I ^ 2 * ‖TauCeti.W1p.gradient w‖ ^ 2) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hl2 (by positivity))
          (mul_le_mul_of_nonneg_left hh1 (by positivity))
    _ = energyNormSq ε σ w := by
        rw [energyNormSq_def]
        field_simp [hCI.ne']
        ring

/-- Energy-weighted Scott–Zhang facet trace bound (`[Ver13, Sec. 3.3]`, `d ≥ 2`):
combining the scaled `H^1` trace estimate and the `L^2`-`H^1` multiplicative trace estimate
yields the `min{C_F^2 h_F / ε, C_F^2 / (σ^{1/2} ε^{1/2})}`-weighted facet sum bound by `‖w‖_a^2`.
-/
theorem facet_trace_min_weighted_bound (hd : 2 ≤ d)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    (Γ_N : Finset (MeshSimplex[d] × Fin (d + 1)))
    {ε σ C_F : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hCF : 0 < C_F)
    {w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2} (errFun : Euc[d] → ℝ)
    (hh1 : (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          (Metric.diam (simplexFace p.1 p.2))⁻¹ *
            ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) +
        ∑ p ∈ Γ_N,
          (Metric.diam (simplexFace p.1 p.2))⁻¹ *
            ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1] ≤
      (1 / 2 : ℝ) * (C_F ^ 2 * ‖TauCeti.W1p.gradient w‖ ^ 2))
    (hmix : (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) +
        ∑ p ∈ Γ_N,
          ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1] ≤
      (1 / 2 : ℝ) * ((C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) * energyNormSq ε σ w)) :
    (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
        (∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) /
          min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
            (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε))) +
      ∑ p ∈ Γ_N,
        (∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) /
          min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
            (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) ≤
      energyNormSq ε σ w := by
  have hterm : ∀ p : MeshSimplex[d] × Fin (d + 1),
      (∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) /
        min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
          (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) ≤
      (ε / C_F ^ 2) * ((Metric.diam (simplexFace p.1 p.2))⁻¹ *
          ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) +
        (Real.sqrt σ * Real.sqrt ε / C_F ^ 2) *
          ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1] := by
    intro p
    have hdiam : 0 < Metric.diam (simplexFace p.1 p.2) := diam_simplexFace_pos_of_two_le hd p.1 p.2
    have hsq_s : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
    have hsq_e : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have ha : 0 < C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε := by positivity
    have hb : 0 < C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε) := by positivity
    have hmin := min_inv_mul_sq_le ha hb
      (Real.sqrt (∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]))
    have hint_nn : 0 ≤ ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1] :=
      setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun x _ ↦ sq_nonneg _
    rw [Real.sq_sqrt hint_nn] at hmin
    have h1 : (∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) /
        (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε) =
        (ε / C_F ^ 2) * ((Metric.diam (simplexFace p.1 p.2))⁻¹ *
          ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) := by
      field_simp [hCF.ne', hε.ne', hdiam.ne']
    have h2 : (∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) /
        (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) =
        (Real.sqrt σ * Real.sqrt ε / C_F ^ 2) *
          ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1] := by
      field_simp [hCF.ne', hsq_s.ne', hsq_e.ne']
    linarith
  have hsum_int :
      (∑ p ∈ interiorMeshFacets Ω mesh,
        (∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) /
          min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
            (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε))) ≤
      (ε / C_F ^ 2) * (∑ p ∈ interiorMeshFacets Ω mesh,
          (Metric.diam (simplexFace p.1 p.2))⁻¹ *
            ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) +
        (Real.sqrt σ * Real.sqrt ε / C_F ^ 2) * (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) := by
    calc (∑ p ∈ interiorMeshFacets Ω mesh,
          (∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) /
            min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)))
        ≤ ∑ p ∈ interiorMeshFacets Ω mesh,
            ((ε / C_F ^ 2) * ((Metric.diam (simplexFace p.1 p.2))⁻¹ *
                ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) +
              (Real.sqrt σ * Real.sqrt ε / C_F ^ 2) *
                ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum_neu :
      (∑ p ∈ Γ_N,
        (∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) /
          min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
            (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε))) ≤
      (ε / C_F ^ 2) * (∑ p ∈ Γ_N,
          (Metric.diam (simplexFace p.1 p.2))⁻¹ *
            ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) +
        (Real.sqrt σ * Real.sqrt ε / C_F ^ 2) * (∑ p ∈ Γ_N,
          ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) := by
    calc (∑ p ∈ Γ_N,
          (∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) /
            min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)))
        ≤ ∑ p ∈ Γ_N,
            ((ε / C_F ^ 2) * ((Metric.diam (simplexFace p.1 p.2))⁻¹ *
                ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) +
              (Real.sqrt σ * Real.sqrt ε / C_F ^ 2) *
                ∫ x in simplexFace p.1 p.2, (errFun x) ^ 2 ∂μHE[d - 1]) :=
          Finset.sum_le_sum fun p _ ↦ hterm p
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hh1 (show 0 ≤ ε / C_F ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hmix
    (show 0 ≤ Real.sqrt σ * Real.sqrt ε / C_F ^ 2 by positivity)
  have halg1 : (ε / C_F ^ 2) * ((1 / 2 : ℝ) * (C_F ^ 2 * ‖TauCeti.W1p.gradient w‖ ^ 2)) =
      (1 / 2 : ℝ) * (ε * ‖TauCeti.W1p.gradient w‖ ^ 2) := by
    field_simp [hCF.ne']
  have halg2 : (Real.sqrt σ * Real.sqrt ε / C_F ^ 2) *
      ((1 / 2 : ℝ) * ((C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) * energyNormSq ε σ w)) =
      (1 / 2 : ℝ) * energyNormSq ε σ w := by
    have hsq_s : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
    have hsq_e : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    field_simp [hCF.ne', hsq_s.ne', hsq_e.ne']
  have hhalf_e : (1 / 2 : ℝ) * (ε * ‖TauCeti.W1p.gradient w‖ ^ 2) ≤
      (1 / 2 : ℝ) * energyNormSq ε σ w := by
    rw [energyNormSq_def]
    have hnn : 0 ≤ σ * ‖TauCeti.W1p.value w‖ ^ 2 := mul_nonneg hσ.le (sq_nonneg _)
    linarith
  linarith

/-- Energy-weighted edge inverse + trace bound (`[BS08, Lem. 4.5.3]`, `[Jha20, Rem. 9]`):
combining the edge trace `H^1`-stability bound and the inverse-inequality `L^2` edge bound
yields the `min{κ_1 h_E^2 / ε, κ_2 / σ} h_E^{1 - d}`-weighted edge sum bound by `‖w‖_a^2`. -/
theorem edge_inverse_min_weighted_bound {E_idx : Type*} (edges : Finset E_idx)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {ε σ κ₁ κ₂ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    {w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hE tangDerivNormSqIh : E_idx → ℝ)
    (hhE_pos : ∀ e ∈ edges, 0 < hE e)
    (htang_nn : ∀ e ∈ edges, 0 ≤ tangDerivNormSqIh e)
    (hh1 : ∑ e ∈ edges, (hE e) ^ ((d : ℝ) - 1) * tangDerivNormSqIh e ≤
      (κ₁ / ε) * (ε * ‖TauCeti.W1p.gradient w‖ ^ 2))
    (hl2 : ∑ e ∈ edges, (hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e ≤
      (κ₂ / σ) * (σ * ‖TauCeti.W1p.value w‖ ^ 2)) :
    ∑ e ∈ edges,
      (hE e ^ 2 * tangDerivNormSqIh e) /
        (min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) * (hE e) ^ ((1 : ℝ) - (d : ℝ))) ≤
      energyNormSq ε σ w := by
  have hterm : ∀ e ∈ edges,
      (hE e ^ 2 * tangDerivNormSqIh e) /
        (min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) * (hE e) ^ ((1 : ℝ) - (d : ℝ))) ≤
      (ε / κ₁) * ((hE e) ^ ((d : ℝ) - 1) * tangDerivNormSqIh e) +
        (σ / κ₂) * ((hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e) := by
    intro e he
    have hpos : 0 < hE e := hhE_pos e he
    have ha : 0 < κ₁ * hE e ^ 2 / ε := by positivity
    have hb : 0 < κ₂ / σ := by positivity
    have hpow_pos : 0 < (hE e) ^ ((1 : ℝ) - (d : ℝ)) := Real.rpow_pos_of_pos hpos _
    have hdiv_rpow : (hE e ^ 2 * tangDerivNormSqIh e) /
        (min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) * (hE e) ^ ((1 : ℝ) - (d : ℝ))) =
        ((hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e) /
          min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) := by
      have hpow_rel : hE e ^ 2 = (hE e) ^ ((d : ℝ) + 1) * (hE e) ^ ((1 : ℝ) - (d : ℝ)) := by
        rw [← Real.rpow_add hpos, ← Real.rpow_two]
        congr 1
        ring
      rw [hpow_rel]
      field_simp [hpow_pos.ne']
    rw [hdiv_rpow]
    have hprod_nn : 0 ≤ (hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e :=
      mul_nonneg (Real.rpow_nonneg hpos.le _) (htang_nn e he)
    have hmin := min_inv_mul_sq_le ha hb
      (Real.sqrt ((hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e))
    rw [Real.sq_sqrt hprod_nn] at hmin
    have h1 : ((hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e) / (κ₁ * hE e ^ 2 / ε) =
        (ε / κ₁) * ((hE e) ^ ((d : ℝ) - 1) * tangDerivNormSqIh e) := by
      have hpow_rel2 : (hE e) ^ ((d : ℝ) + 1) = (hE e) ^ ((d : ℝ) - 1) * hE e ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_add hpos]
        congr 1
        ring
      rw [hpow_rel2]
      field_simp [hκ₁.ne', hε.ne', hpos.ne']
    have h2 : ((hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e) / (κ₂ / σ) =
        (σ / κ₂) * ((hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e) := by
      field_simp [hκ₂.ne', hσ.ne']
    linarith
  calc ∑ e ∈ edges,
        (hE e ^ 2 * tangDerivNormSqIh e) /
          (min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) * (hE e) ^ ((1 : ℝ) - (d : ℝ)))
      ≤ ∑ e ∈ edges,
          ((ε / κ₁) * ((hE e) ^ ((d : ℝ) - 1) * tangDerivNormSqIh e) +
            (σ / κ₂) * ((hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e)) :=
        Finset.sum_le_sum hterm
    _ = (ε / κ₁) * (∑ e ∈ edges, (hE e) ^ ((d : ℝ) - 1) * tangDerivNormSqIh e) +
          (σ / κ₂) * (∑ e ∈ edges, (hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (ε / κ₁) * ((κ₁ / ε) * (ε * ‖TauCeti.W1p.gradient w‖ ^ 2)) +
          (σ / κ₂) * ((κ₂ / σ) * (σ * ‖TauCeti.W1p.value w‖ ^ 2)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hh1 (by positivity))
          (mul_le_mul_of_nonneg_left hl2 (by positivity))
    _ = energyNormSq ε σ w := by
        rw [energyNormSq_def]
        field_simp [hκ₁.ne', hκ₂.ne', hε.ne', hσ.ne']

end WeightedInterpolationBounds

end Papers.arxiv_2404_02804

end
