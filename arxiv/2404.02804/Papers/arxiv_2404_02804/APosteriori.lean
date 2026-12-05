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

public import Papers.arxiv_2404_02804.ErrorBounds

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residual-Based A Posteriori Energy-Norm Upper Bound and Local Edge Bound

This module completes the a posteriori error analysis of Section 3 (`sec:apost`) of
`arXiv:2404.02804`:

1. **Global residual-based energy-norm upper bound (`aPosteriori_energy_upper_bound`,
   `eq:post_upper_bound`)**: starting from `global_upper_bound_step` (`eq:est_all_00`) at
   `C_Y = 4`, canceling the stabilization error via `stab_error_cancellation_eq` (`eq:d_h_est`),
   representing `b_h(u_h; u_h, I_h u - u_h)` via edge tangential derivatives
   (`stab_interp_edge_tangential_eq`, `eq:b_h_est`), bounding edge tangential norms via inverse
   and edge trace inequalities (`edge_inverse_min_weighted_bound`, `[BS08, Lem. 4.5.3]`,
   `[Jha20, Rem. 9]`), and applying coupled Young absorption
   (`weighted_young_absorption_three_four`) to obtain `‖u - u_h‖_a^2 ≤ η^2 = η_1^2 + η_2^2 + η_3^2`.
2. **Formal local lower bound edge-coefficient estimate (`smuas_edge_stabCoeff_bound`,
   Remark 1)**: bounding `|b_E(u_h)| ≤ C (ε + ‖b‖_{∞,Ω} h + ‖c‖_{∞,Ω} h^2) h_E^{d - 2}` for
   SMUAS limiters `α_{ij} ∈ [0, 1]`.

## Main declarations

* `Papers.«arxiv-2404.02804».aPosteriori_energy_upper_bound`: Eq. (10)
  (`\label{eq:post_upper_bound}`), `‖u - u_h‖_a^2 ≤ η^2 = η_1^2 + η_2^2 + η_3^2`.
* `Papers.«arxiv-2404.02804».smuas_edge_stabCoeff_bound`: Remark 1 (`afc_apost.tex:73-79`).

## Source correspondence

* `afc_apost.tex`
  (`\label{eq:post_upper_bound}`, lines 38–71; Remark 1, lines 73–79):
  `aPosteriori_energy_upper_bound`, `smuas_edge_stabCoeff_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_02804

open Bornology FiniteElement MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

section Helpers

private lemma mul_le_young_param' {C : ℝ} (hC : 0 < C) (x y : ℝ) :
    x * y ≤ C / 2 * x ^ 2 + 1 / (2 * C) * y ^ 2 := by
  have hsq : 0 ≤ (C * x - y) ^ 2 := sq_nonneg _
  have hid : (C * x - y) ^ 2 = 2 * C * (C / 2 * x ^ 2 + 1 / (2 * C) * y ^ 2 - x * y) := by
    field_simp [hC.ne']
    ring
  have hnonneg : 0 ≤ C / 2 * x ^ 2 + 1 / (2 * C) * y ^ 2 - x * y :=
    nonneg_of_mul_nonneg_right (hid ▸ hsq) (by positivity)
  linarith

end Helpers

section MainAPosterioriTheorems

variable {d N : ℕ}

/-- **Main a posteriori energy-norm upper bound** (`eq:post_upper_bound`,
`afc_apost.tex:55-64`):
`‖u - u_h‖_a^2 ≤ η^2 = η_1^2 + η_2^2 + η_3^2` with `C_Y = 4` and edge constants
`κ_1 = C C_{edge,max} (1 + (1 + C_I)^2)` and `κ_2 = C C_{inv}^2 C_{edge,max} (1 + (1 + C_I)^2)`.
-/
theorem aPosteriori_energy_upper_bound [NeZero d] (hd : 2 ≤ d)
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ_m Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ_m Q)
    {Γ_D Γ_N : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hpart : IsBoundaryFacetPartition Ω mesh Γ_D Γ_N)
    {ε σ C C_I C_F C_inv C_edge_max : ℝ}
    (hε : 0 < ε) (hσ : 0 < σ) (hC : 0 < C) (hCI : 0 < C_I) (hCF : 0 < C_F)
    (hCinv : 0 < C_inv) (hCedge : 0 < C_edge_max)
    {b : Euc[d] → Euc[d]} {c f g : Euc[d] → ℝ}
    (hb : ContDiff ℝ 1 b) (hc : Continuous c) (hf : Continuous f) (hg : Continuous g)
    (hcond : ∀ x ∈ Ω, σ ≤ c x - (1 / 2 : ℝ) * vecDiv b x)
    (houtflow : ∀ p ∈ Γ_N, ∀ x ∈ simplexFace p.1 p.2,
      0 ≤ ⟪b x, simplexOutwardNormal p.1 p.2⟫)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (limiter : (Euc[d] → ℝ) → Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Euc[d])
    (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) (uCont : Euc[d] → ℝ)
    (u_h : ConformingScalarFE hmesh 1)
    (I_h : (Euc[d] → ℝ) →ₗ[ℝ] ConformingScalarFE hmesh 1)
    (hIh_proj : I_h (u_h : Euc[d] → ℝ) = u_h)
    (hIh_dir : I_h (uCont - (u_h : Euc[d] → ℝ)) ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ_D)
    (hu_c1 : ContDiff ℝ 1 uCont)
    (hu_val : (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] uCont)
    (hu_grad : (TauCeti.W1p.gradient u : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] gradient uCont)
    (herr_dir : ∀ p ∈ Γ_D, ∀ y ∈ simplexFace p.1 p.2,
      (uCont - (u_h : Euc[d] → ℝ)) y = 0)
    (hweak_interp :
      cdrBilinearForm ε b c u (u - scalarFEToW1p hmesh (I_h uCont)) =
        domainPairing f Ω (uCont - (I_h uCont : Euc[d] → ℝ)) +
          neumannBoundaryPairing g Γ_N (uCont - (I_h uCont : Euc[d] → ℝ)))
    (hweak_disc : ∀ v_h ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ_D,
      cdrBilinearForm ε b c u (scalarFEToW1p hmesh v_h) =
        domainPairing f Ω v_h + neumannBoundaryPairing g Γ_N v_h)
    (hdisc : ∀ v_h ∈ zeroOnFacetsScalarSubmodule hmesh 1 Γ_D,
      asStabilizedForm ε b c A limiter x (u_h : Euc[d] → ℝ)
        (scalarFEToW1p hmesh u_h) (scalarFEToW1p hmesh v_h)
        (u_h : Euc[d] → ℝ) (v_h : Euc[d] → ℝ) =
        domainPairing f Ω v_h + neumannBoundaryPairing g Γ_N v_h)
    (hcell_l2 :
      ∑ T ∈ mesh.attach, ∫ y in T.1.closedInterior,
        ((uCont - (u_h : Euc[d] → ℝ)) y - (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2 ≤
      C_I ^ 2 * ‖TauCeti.W1p.value (u - scalarFEToW1p hmesh u_h)‖ ^ 2)
    (hcell_h1 :
      ∑ T ∈ mesh.attach, (Metric.diam T.1.closedInterior)⁻¹ ^ 2 *
        ∫ y in T.1.closedInterior,
          ((uCont - (u_h : Euc[d] → ℝ)) y - (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2 ≤
      C_I ^ 2 * ‖TauCeti.W1p.gradient (u - scalarFEToW1p hmesh u_h)‖ ^ 2)
    (hfacet_h1 :
      (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          (Metric.diam (simplexFace p.1 p.2))⁻¹ *
            ∫ y in simplexFace p.1 p.2,
              ((uCont - (u_h : Euc[d] → ℝ)) y -
                (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2 ∂μHE[d - 1]) +
        ∑ p ∈ Γ_N,
          (Metric.diam (simplexFace p.1 p.2))⁻¹ *
            ∫ y in simplexFace p.1 p.2,
              ((uCont - (u_h : Euc[d] → ℝ)) y -
                (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2 ∂μHE[d - 1] ≤
      (1 / 2 : ℝ) * (C_F ^ 2 * ‖TauCeti.W1p.gradient (u - scalarFEToW1p hmesh u_h)‖ ^ 2))
    (hfacet_mix :
      (1 / 2 : ℝ) * (∑ p ∈ interiorMeshFacets Ω mesh,
          ∫ y in simplexFace p.1 p.2,
            ((uCont - (u_h : Euc[d] → ℝ)) y -
              (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2 ∂μHE[d - 1]) +
        ∑ p ∈ Γ_N,
          ∫ y in simplexFace p.1 p.2,
            ((uCont - (u_h : Euc[d] → ℝ)) y -
              (I_h (uCont - (u_h : Euc[d] → ℝ)) : Euc[d] → ℝ) y) ^ 2 ∂μHE[d - 1] ≤
      (1 / 2 : ℝ) * ((C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
        energyNormSq ε σ (u - scalarFEToW1p hmesh u_h)))
    {E_idx : Type*} (edges : Finset E_idx)
    (nodeI nodeJ : E_idx → Fin N)
    (hE bE tangDerivNormSqUh tangDerivNormSqIh : E_idx → ℝ)
    (hhE_pos : ∀ e ∈ edges, 0 < hE e)
    (hbE_eq : ∀ e ∈ edges, bE e = -asStabCoeff A limiter (u_h : Euc[d] → ℝ) (nodeI e) (nodeJ e))
    (htangUh_eq : ∀ e ∈ edges,
      tangDerivNormSqUh e = hE e *
        (((u_h : Euc[d] → ℝ) (x (nodeJ e)) - (u_h : Euc[d] → ℝ) (x (nodeI e))) / hE e) ^ 2)
    (htangIh_eq : ∀ e ∈ edges,
      tangDerivNormSqIh e = hE e *
        (((I_h uCont - u_h : ConformingScalarFE hmesh 1) (x (nodeJ e)) -
          (I_h uCont - u_h : ConformingScalarFE hmesh 1) (x (nodeI e))) / hE e) ^ 2)
    (hpart_edges :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
        (-asStabCoeff A limiter (u_h : Euc[d] → ℝ) i j) *
          ((u_h : Euc[d] → ℝ) (x j) - (u_h : Euc[d] → ℝ) (x i)) *
          (((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) (x j) -
            ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) (x i))) =
      2 * ∑ e ∈ edges,
        (-asStabCoeff A limiter (u_h : Euc[d] → ℝ) (nodeI e) (nodeJ e)) *
          ((u_h : Euc[d] → ℝ) (x (nodeJ e)) - (u_h : Euc[d] → ℝ) (x (nodeI e))) *
          (((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) (x (nodeJ e)) -
            ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) (x (nodeI e))))
    (hedge_h1 :
      ∑ e ∈ edges, (hE e) ^ ((d : ℝ) - 1) * tangDerivNormSqIh e ≤
        (kappaOne C C_edge_max C_I / ε) *
          (ε * ‖TauCeti.W1p.gradient (u - scalarFEToW1p hmesh u_h)‖ ^ 2))
    (hedge_l2 :
      ∑ e ∈ edges, (hE e) ^ ((d : ℝ) + 1) * tangDerivNormSqIh e ≤
        (kappaTwo C C_inv C_edge_max C_I / σ) *
          (σ * ‖TauCeti.W1p.value (u - scalarFEToW1p hmesh u_h)‖ ^ 2)) :
    energyNormSq ε σ (u - scalarFEToW1p hmesh u_h) ≤
      totalEstimatorSq (d := d) edges ε σ C_I C_F
        (kappaOne C C_edge_max C_I) (kappaTwo C C_inv C_edge_max C_I)
        b c f g hmesh Γ_D Γ_N u_h hE bE tangDerivNormSqUh := by
  let eW := u - scalarFEToW1p hmesh u_h
  let eCont : Euc[d] → ℝ := uCont - (u_h : Euc[d] → ℝ)
  let IhErrCont : Euc[d] → ℝ := (I_h eCont : Euc[d] → ℝ)
  have hIh_sub : IhErrCont = (I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ) := by
    dsimp only [IhErrCont, eCont]
    rw [map_sub, hIh_proj]
    rfl
  -- Step 1: Eq. (7) at `C_Y = 4`
  have hstep7 := global_upper_bound_step hd hmesh hpart hε hσ hCI hCF
    (by norm_num : (1 : ℝ) < 4) hb hc hf hg hcond houtflow A limiter x u uCont u_h I_h
    hIh_proj hIh_dir hu_c1 hu_val hu_grad herr_dir hweak_interp hweak_disc hdisc
    hcell_l2 hcell_h1 hfacet_h1 hfacet_mix
  -- Step 2: Stabilization cancellation Eq. (8) (`stab_error_cancellation_eq`)
  have hcancel8 := stab_error_cancellation_eq A limiter x uCont (u_h : Euc[d] → ℝ) IhErrCont
  have hstab_cancel :
      asStabForm A limiter x (u_h : Euc[d] → ℝ)
          uCont ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) +
        asStabForm A limiter x (u_h : Euc[d] → ℝ) eCont (eCont - IhErrCont) =
      asStabForm A limiter x (u_h : Euc[d] → ℝ) eCont eCont +
        asStabForm A limiter x (u_h : Euc[d] → ℝ)
          (u_h : Euc[d] → ℝ) ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) := by
    rw [← hIh_sub]
    dsimp only [eCont]
    linarith [hcancel8]
  -- Step 3: Edge tangential representation Eq. (9) (`stab_interp_edge_tangential_eq`)
  let edgeTangInner : E_idx → ℝ := fun e ↦
    hE e *
      ((((u_h : Euc[d] → ℝ) (x (nodeJ e)) - (u_h : Euc[d] → ℝ) (x (nodeI e))) / hE e) *
        ((((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) (x (nodeJ e)) -
          ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ)) (x (nodeI e))) / hE e))
  have hedge9 := stab_interp_edge_tangential_eq edges A limiter x
    (u_h : Euc[d] → ℝ) (I_h uCont : Euc[d] → ℝ) nodeI nodeJ hE bE edgeTangInner
    hhE_pos hbE_eq (fun _ _ ↦ rfl) hpart_edges
  -- Step 4: Bound `|b_h(u_h; u_h, I_h u - u_h)| ≤ A_3 * ‖u - u_h‖_a`
  let κ₁ := kappaOne C C_edge_max C_I
  let κ₂ := kappaTwo C C_inv C_edge_max C_I
  have hκ₁_pos : 0 < κ₁ := by
    dsimp only [κ₁]
    rw [kappaOne_def]
    positivity
  have hκ₂_pos : 0 < κ₂ := by
    dsimp only [κ₂]
    rw [kappaTwo_def]
    positivity
  have htangIh_nn : ∀ e ∈ edges, 0 ≤ tangDerivNormSqIh e := fun e he ↦ by
    rw [htangIh_eq e he]
    exact mul_nonneg (hhE_pos e he).le (sq_nonneg _)
  have hedge_inv := edge_inverse_min_weighted_bound edges hmesh hε hσ hκ₁_pos hκ₂_pos
    hE tangDerivNormSqIh hhE_pos htangIh_nn hedge_h1 hedge_l2
  let A₁ := Real.sqrt
    (∑ T ∈ mesh.attach,
      min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
        ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2)
  let A₂ := Real.sqrt
    ((1 / 2 : ℝ) *
      (∑ p ∈ interiorMeshFacets Ω mesh,
        min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
          (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
          ∫ y in simplexFace p.1 p.2,
            (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
      ∑ p ∈ Γ_N,
        min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
          (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
          ∫ y in simplexFace p.1 p.2,
            (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1])
  let A₃ := Real.sqrt
    (∑ e ∈ edges,
      min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) *
        (bE e) ^ 2 * (hE e) ^ ((1 : ℝ) - (d : ℝ)) * tangDerivNormSqUh e)
  have hA₁_sq : A₁ ^ 2 =
      ∑ T ∈ mesh.attach,
        min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
          ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2 := by
    refine Real.sq_sqrt (Finset.sum_nonneg fun T _ ↦ ?_)
    have hdiam := diam_closedInterior_pos T.1
    refine mul_nonneg (le_min ?_ ?_)
      (setIntegral_nonneg (isClosed_closedInterior T.1).measurableSet fun _ _ ↦ sq_nonneg _) <;>
      positivity
  have hA₂_sq : A₂ ^ 2 =
      (1 / 2 : ℝ) *
        (∑ p ∈ interiorMeshFacets Ω mesh,
          min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
            (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
            ∫ y in simplexFace p.1 p.2,
              (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
        ∑ p ∈ Γ_N,
          min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
            (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
            ∫ y in simplexFace p.1 p.2,
              (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1] := by
    have hsq_s : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
    have hsq_e : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    refine Real.sq_sqrt (add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ ?_))
      (Finset.sum_nonneg fun p _ ↦ ?_))
    · have hdiam : 0 ≤ Metric.diam (simplexFace p.1 p.2) := Metric.diam_nonneg
      refine mul_nonneg (le_min ?_ ?_)
        (setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _) <;>
        positivity
    · have hdiam : 0 ≤ Metric.diam (simplexFace p.1 p.2) := Metric.diam_nonneg
      refine mul_nonneg (le_min ?_ ?_)
        (setIntegral_nonneg (measurableSet_simplexFace p.1 p.2) fun _ _ ↦ sq_nonneg _) <;>
        positivity
  have hA₃_sq : A₃ ^ 2 =
      ∑ e ∈ edges,
        min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) *
          (bE e) ^ 2 * (hE e) ^ ((1 : ℝ) - (d : ℝ)) * tangDerivNormSqUh e := by
    refine Real.sq_sqrt (Finset.sum_nonneg fun e he ↦ ?_)
    have hpos := hhE_pos e he
    have ht_nn : 0 ≤ tangDerivNormSqUh e := by
      rw [htangUh_eq e he]
      exact mul_nonneg hpos.le (sq_nonneg _)
    refine mul_nonneg (mul_nonneg (mul_nonneg (le_min ?_ ?_) (sq_nonneg _))
      (Real.rpow_nonneg hpos.le _)) ht_nn <;> positivity
  have hB_bound :
      |asStabForm A limiter x (u_h : Euc[d] → ℝ)
        (u_h : Euc[d] → ℝ) ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ))| ≤
      A₃ * Real.sqrt (energyNormSq ε σ eW) := by
    rw [hedge9]
    let αE : E_idx → ℝ := fun e ↦
      Real.sqrt (min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) *
        (bE e) ^ 2 * (hE e) ^ ((1 : ℝ) - (d : ℝ)) * tangDerivNormSqUh e)
    let βE : E_idx → ℝ := fun e ↦
      Real.sqrt ((hE e ^ 2 * tangDerivNormSqIh e) /
        (min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) * (hE e) ^ ((1 : ℝ) - (d : ℝ))))
    have hterm_le : ∀ e ∈ edges, |bE e * hE e * edgeTangInner e| ≤ αE e * βE e := by
      intro e he
      have hpos := hhE_pos e he
      have hw_pos : 0 < min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) * (hE e) ^ ((1 : ℝ) - (d : ℝ)) :=
        mul_pos (lt_min (by positivity) (by positivity)) (Real.rpow_pos_of_pos hpos _)
      have hsq_rel : (bE e * hE e * edgeTangInner e) ^ 2 = (αE e) ^ 2 * (βE e) ^ 2 := by
        have htUh_nn : 0 ≤ tangDerivNormSqUh e := by
          rw [htangUh_eq e he]; exact mul_nonneg hpos.le (sq_nonneg _)
        have htIh_nn : 0 ≤ tangDerivNormSqIh e := htangIh_nn e he
        have hα2 : (αE e) ^ 2 = min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) *
            (bE e) ^ 2 * (hE e) ^ ((1 : ℝ) - (d : ℝ)) * tangDerivNormSqUh e :=
          Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg (le_min (by positivity) (by positivity))
            (sq_nonneg _)) (Real.rpow_nonneg hpos.le _)) htUh_nn)
        have hβ2 : (βE e) ^ 2 = (hE e ^ 2 * tangDerivNormSqIh e) /
            (min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) * (hE e) ^ ((1 : ℝ) - (d : ℝ))) :=
          Real.sq_sqrt (div_nonneg (mul_nonneg (sq_nonneg _) htIh_nn) hw_pos.le)
        rw [hα2, hβ2, htangUh_eq e he, htangIh_eq e he]
        dsimp only [edgeTangInner, ConformingFE.coe_sub, Pi.sub_apply]
        field_simp [hw_pos.ne', hpos.ne']
      have hprod_nn : 0 ≤ αE e * βE e := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have habs_sq : |bE e * hE e * edgeTangInner e| ^ 2 ≤ (αE e * βE e) ^ 2 := by
        rw [sq_abs, hsq_rel, mul_pow]
      nlinarith only [abs_nonneg (bE e * hE e * edgeTangInner e), hprod_nn, habs_sq]
    have hsum_abs : |∑ e ∈ edges, bE e * hE e * edgeTangInner e| ≤
        ∑ e ∈ edges, |bE e * hE e * edgeTangInner e| := Finset.abs_sum_le_sum_abs _ _
    have hsum_cs := (Finset.sum_le_sum hterm_le).trans (sum_mul_le_sqrt_mul_sqrt edges αE βE)
    have hα_sum : Real.sqrt (∑ e ∈ edges, (αE e) ^ 2) = A₃ := by
      congr 1
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hpos := hhE_pos e he
      have htUh_nn : 0 ≤ tangDerivNormSqUh e := by
        rw [htangUh_eq e he]; exact mul_nonneg hpos.le (sq_nonneg _)
      exact Real.sq_sqrt
        (mul_nonneg (mul_nonneg (mul_nonneg (le_min (by positivity) (by positivity))
          (sq_nonneg _)) (Real.rpow_nonneg hpos.le _)) htUh_nn)
    have hβ_sum : Real.sqrt (∑ e ∈ edges, (βE e) ^ 2) ≤ Real.sqrt (energyNormSq ε σ eW) := by
      refine Real.sqrt_le_sqrt ?_
      have hβ_eq : ∑ e ∈ edges, (βE e) ^ 2 =
          ∑ e ∈ edges, (hE e ^ 2 * tangDerivNormSqIh e) /
            (min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) * (hE e) ^ ((1 : ℝ) - (d : ℝ))) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hpos := hhE_pos e he
        have hw_pos : 0 < min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) * (hE e) ^ ((1 : ℝ) - (d : ℝ)) :=
          mul_pos (lt_min (by positivity) (by positivity)) (Real.rpow_pos_of_pos hpos _)
        have htIh_nn : 0 ≤ tangDerivNormSqIh e := htangIh_nn e he
        exact Real.sq_sqrt (div_nonneg (mul_nonneg (sq_nonneg _) htIh_nn) hw_pos.le)
      rw [hβ_eq]
      exact hedge_inv
    have hmul_cs := mul_le_mul_of_nonneg_left hβ_sum (Real.sqrt_nonneg (∑ e ∈ edges, (αE e) ^ 2))
    rw [hα_sum] at hsum_cs hmul_cs
    linarith only [hsum_abs, hsum_cs, hmul_cs]
  -- Step 5: Coupled Young absorption (`weighted_young_absorption_three_four`) at `C_Y = 4`
  let E := Real.sqrt (energyNormSq ε σ eW)
  let B := asStabForm A limiter x (u_h : Euc[d] → ℝ)
    (u_h : Euc[d] → ℝ) ((I_h uCont : Euc[d] → ℝ) - (u_h : Euc[d] → ℝ))
  have hE_sq : E ^ 2 = energyNormSq ε σ eW :=
    Real.sq_sqrt (energyNormSq_nonneg hε.le hσ.le eW)
  have hstep_young : E ^ 2 ≤ 4 ^ 2 / (2 * (4 - 1)) * (A₁ ^ 2 + A₂ ^ 2) + 4 / (4 - 1) * |B| := by
    have hB_le : B ≤ |B| := le_abs_self B
    have h4_pos : (0 : ℝ) < 4 / (4 - 1) := by norm_num
    have hB_mul := mul_le_mul_of_nonneg_left hB_le h4_pos.le
    rw [hE_sq, hA₁_sq, hA₂_sq]
    dsimp only [B, eW, eCont] at hstep7 hstab_cancel hB_mul ⊢
    linarith
  have habs := weighted_young_absorption_three_four hstep_young hB_bound
  rw [hE_sq, hA₁_sq, hA₂_sq, hA₃_sq] at habs
  -- Step 6: Identify `4 * (A₁^2 + A₂^2 + A₃^2) = totalEstimatorSq`
  have htot :
      4 * ((∑ T ∈ mesh.attach,
          min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
            ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2) +
        ((1 / 2 : ℝ) *
          (∑ p ∈ interiorMeshFacets Ω mesh,
            min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
              ∫ y in simplexFace p.1 p.2,
                (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
          ∑ p ∈ Γ_N,
            min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
              ∫ y in simplexFace p.1 p.2,
                (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
        ∑ e ∈ edges,
          min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) *
            (bE e) ^ 2 * (hE e) ^ ((1 : ℝ) - (d : ℝ)) * tangDerivNormSqUh e) =
      totalEstimatorSq (d := d) edges ε σ C_I C_F κ₁ κ₂
        b c f g hmesh Γ_D Γ_N u_h hE bE tangDerivNormSqUh := by
    rw [totalEstimatorSq_def, cellEstimatorSq_def, facetEstimatorSq_def, edgeEstimatorSq_def]
    have h4_min_cell : ∀ (a b : ℝ), 4 * min a b = min (4 * a) (4 * b) := fun a b ↦ by
      by_cases h : a ≤ b
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right (le_of_not_ge h), min_eq_right (by linarith)]
    have hc1 : 4 * (∑ T ∈ mesh.attach,
          min (C_I ^ 2 / σ) (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
            ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2) =
        ∑ T ∈ mesh.attach,
          min (4 * C_I ^ 2 / σ) (4 * C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) *
            ∫ y in T.1.closedInterior, (cellResidual ε b c f u_h T.2 y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← mul_assoc, h4_min_cell]
      congr 1
      have h1 : 4 * (C_I ^ 2 / σ) = 4 * C_I ^ 2 / σ := by ring
      have h2 : 4 * (C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε) =
          4 * C_I ^ 2 * Metric.diam T.1.closedInterior ^ 2 / ε := by ring
      rw [h1, h2]
    have hc2 : 4 * ((1 / 2 : ℝ) *
          (∑ p ∈ interiorMeshFacets Ω mesh,
            min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
              ∫ y in simplexFace p.1 p.2,
                (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
          ∑ p ∈ Γ_N,
            min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
              ∫ y in simplexFace p.1 p.2,
                (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) =
        (1 / 2 : ℝ) *
          (∑ p ∈ interiorMeshFacets Ω mesh,
            min (4 * C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (4 * C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
              ∫ y in simplexFace p.1 p.2,
                (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
          ∑ p ∈ Γ_N,
            min (4 * C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (4 * C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
              ∫ y in simplexFace p.1 p.2,
                (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1] := by
      have hstep : 4 * ((1 / 2 : ℝ) *
            (∑ p ∈ interiorMeshFacets Ω mesh,
              min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
                (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
                ∫ y in simplexFace p.1 p.2,
                  (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
            ∑ p ∈ Γ_N,
              min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
                (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
                ∫ y in simplexFace p.1 p.2,
                  (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) =
          (1 / 2 : ℝ) * (4 * ∑ p ∈ interiorMeshFacets Ω mesh,
              min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
                (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
                ∫ y in simplexFace p.1 p.2,
                  (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) +
            (4 * ∑ p ∈ Γ_N,
              min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
                (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
                ∫ y in simplexFace p.1 p.2,
                  (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1]) := by ring
      have hint_term :
          4 * ∑ p ∈ interiorMeshFacets Ω mesh,
              min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
                (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
                ∫ y in simplexFace p.1 p.2,
                  (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1] =
          ∑ p ∈ interiorMeshFacets Ω mesh,
            min (4 * C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (4 * C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
              ∫ y in simplexFace p.1 p.2,
                (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1] := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← mul_assoc, h4_min_cell]
        congr 1
        have h1 : 4 * (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε) =
            4 * C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε := by ring
        have h2 : 4 * (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) =
            4 * C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε) := by ring
        rw [h1, h2]
      have hneu_term :
          4 * ∑ p ∈ Γ_N,
              min (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
                (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
                ∫ y in simplexFace p.1 p.2,
                  (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1] =
          ∑ p ∈ Γ_N,
            min (4 * C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε)
              (4 * C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) *
              ∫ y in simplexFace p.1 p.2,
                (facetResidual ε g hmesh Γ_D Γ_N u_h p y) ^ 2 ∂μHE[d - 1] := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← mul_assoc, h4_min_cell]
        congr 1
        have h1 : 4 * (C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε) =
            4 * C_F ^ 2 * Metric.diam (simplexFace p.1 p.2) / ε := by ring
        have h2 : 4 * (C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε)) =
            4 * C_F ^ 2 / (Real.sqrt σ * Real.sqrt ε) := by ring
        rw [h1, h2]
      rw [hstep, hint_term, hneu_term]
    have hc3 : 4 * (∑ e ∈ edges,
          min (κ₁ * hE e ^ 2 / ε) (κ₂ / σ) *
            (bE e) ^ 2 * (hE e) ^ ((1 : ℝ) - (d : ℝ)) * tangDerivNormSqUh e) =
        ∑ e ∈ edges,
          min (4 * κ₁ * hE e ^ 2 / ε) (4 * κ₂ / σ) *
            (bE e) ^ 2 * (hE e) ^ ((1 : ℝ) - (d : ℝ)) * tangDerivNormSqUh e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h4_min_cell]
      congr 1
      have h1 : 4 * (κ₁ * hE e ^ 2 / ε) = 4 * κ₁ * hE e ^ 2 / ε := by ring
      have h2 : 4 * (κ₂ / σ) = 4 * κ₂ / σ := by ring
      rw [h1, h2]
    linarith only [hc1, hc2, hc3]
  exact habs.trans_eq htot

/-- **Remark 1 edge stabilization bound** (`afc_apost.tex:73-79`, `[JK21, Eq. (65)]`):
for SMUAS limiters `α_{ij} ∈ [0, 1]`, each off-diagonal edge coefficient satisfies
`|b_E(u_h)| ≤ max{|a_{ij}|, |a_{ji}|}`, so whenever the stiffness matrix entries satisfy
`max{|a_{ij}|, |a_{ji}|} ≤ C (ε + ‖b‖_{∞,Ω} h + ‖c‖_{∞,Ω} h^2) h_E^{d - 2}`, we have
`|b_E(u_h)| ≤ C (ε + ‖b‖_{∞,Ω} h + ‖c‖_{∞,Ω} h^2) h_E^{d - 2}`. -/
theorem smuas_edge_stabCoeff_bound
    (A D : Matrix (Fin N) (Fin N) ℝ) (isDirichlet : Fin N → Bool)
    (uVal : Fin N → ℝ) (gradCell : Fin N → Fin N → Euc[d]) (x : Fin N → Euc[d])
    (u : Euc[d] → ℝ) {i j : Fin N} (hij : i ≠ j)
    {C ε bInf cInf h hE : ℝ}
    (hstiff : max |A i j| |A j i| ≤
      C * (ε + bInf * h + cInf * h ^ 2) * hE ^ ((d : ℝ) - 2)) :
    |asStabCoeff A (fun _ ↦ Matrix.of (smuasLimiter A D isDirichlet uVal gradCell x)) u i j| ≤
      C * (ε + bInf * h + cInf * h ^ 2) * hE ^ ((d : ℝ) - 2) := by
  rw [asStabCoeff_def]
  have hbound := abs_algebraicStabCoeff_le (A := A)
    (α := Matrix.of (smuasLimiter A D isDirichlet uVal gradCell x))
    (fun k l ↦ (smuasLimiter_mem_Icc A D isDirichlet uVal gradCell x k l).1)
    (fun k l ↦ (smuasLimiter_mem_Icc A D isDirichlet uVal gradCell x k l).2) hij
  exact hbound.trans hstiff

end MainAPosterioriTheorems

end Papers.arxiv_2404_02804

end
