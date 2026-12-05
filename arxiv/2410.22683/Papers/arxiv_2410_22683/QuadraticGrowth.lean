module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22683.QuadraticGrowthCone

import Papers.arxiv_2410_22683.BoundedLinearRegularity

/-!
# Quadratic Growth and Error Bounds for Primal and Dual Semidefinite Programs

Formalization of Section 3.1–3.2, Remark 1, and Appendix D.1–D.2 (`thm:QG-p`,
`theorem:growth-error-bound`, `theorem:growth-error-bound-dual`, `remark:contributions`,
`eq:QG-conic-programs`, and `Example D.1` in `main-SDP.tex`) of Liao–Ding–Zheng
(`arXiv:2410.22683v1`):

1. **Ball quadratic growth (`thm:QG-p`)**: `primalPenalized_quadGrowth_ball_indicator`,
   `primalPenalized_quadGrowth_ball_exactPenalty`, `dualPenalized_quadGrowth_ball_indicator`,
   `dualPenalized_quadGrowth_ball_exactPenalty`.
2. **Primal growth & error bounds (`theorem:growth-error-bound`)**:
   `primal_growth_and_errorBound_compact`, `primal_growth_and_errorBound_sublevel`.
3. **Dual growth & error bounds (`theorem:growth-error-bound-dual`) & Erratum 2**:
   `dual_growth_and_errorBound_compact`, `dual_growth_and_errorBound_sublevel` (repaired
   `C - A*(y) = Z`), `theorem2_printed_sublevel_counterexample` (`Fin 1` witness refuting
   printed `C + Z = A*(y)`).
4. **Affine-feasible growth (`remark:contributions`)**: `primalPenalized_qg_affineFeas`,
   `dualPenalized_qg_affineFeas`.
5. **Non-sharp `2 × 2` SDP (`Example D.1`)**: `ex2_slater_strongDuality_uniqueSol_sc`,
   `ex2ExactPenaltyObj_quadGrowth_compact`, `ex2ExactPenaltyObj_quadGrowth_sublevel`,
   `ex2ExactPenaltyObj_not_sharpGrowth`, `ex2_indicator_sublevel_ssubset_exactPenalty_sublevel`,
   `ex2_indicator_sublevel_ssubset_exactPenalty_sublevel_three`.

## Formalization Notes

In `arXiv:2410.22683v1`, `theorem:growth-error-bound-dual` prints `C + Z = A*(y)` instead of
`C - A*(y) = Z`. `theorem2_printed_sublevel_counterexample` gives a `Fin 1` counterexample to the
printed sublevel statement; `dual_growth_and_errorBound_sublevel` proves the repaired theorem.
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped BigOperators Pointwise

namespace Papers.arxiv_2410_22683

/-! ### Affine Hoffman Bounds, BLR Factorization, and Ball Growth Helpers -/

section Helpers

private lemma isConvexPolyhedron_univ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    TauCeti.IsConvexPolyhedron (Set.univ : Set E) := by
  convert TauCeti.isConvexPolyhedron_halfspaceInter (fun _ : Empty ↦ (0 : E))
    (fun _ : Empty ↦ (0 : ℝ)) using 1; ext x; simp

private lemma exists_affine_hoffman_bound {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (L : E →L[ℝ] G) (c : G) (hne : {x : E | L x = c}.Nonempty) :
    ∃ κ > 0, ∀ x : E, Metric.infDist x {y : E | L y = c} ≤ κ * ‖L x - c‖ := by
  have hne' : ({x ∈ (Set.univ : Set E) | L x = c}).Nonempty := by
    simpa [Set.mem_univ, true_and] using hne
  obtain ⟨κ, hκ, hbound⟩ :=
    TauCeti.exists_hoffman_bound_inter_affine isConvexPolyhedron_univ L c hne'
  have hP := TauCeti.isConvexPolyhedron_inter_affine isConvexPolyhedron_univ L c
  refine ⟨κ, hκ, fun x ↦ ?_⟩
  rw [show {y : E | L y = c} = {y ∈ (Set.univ : Set E) | L y = c} from by ext y; simp,
    MonotoneEquation.infDist_eq_norm_sub_hilbertProjection hne' hP.isClosed.isComplete hP.convex x]
  exact hbound x (Set.mem_univ x)

private lemma sq_infDist_inter_le {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (L : E →L[ℝ] G) (c : G) {M : Set E} (hM_closed : IsClosed M) (hM_conv : Convex ℝ M)
    {xbar xstar : E} (hxbarL : L xbar = c) (hxbarM : xbar ∈ intrinsicInterior ℝ M)
    (hxstarL : L xstar = c) {μ : ℝ} :
    ∃ κ > 0, ∀ x ∈ Metric.closedBall xstar μ,
      Metric.infDist x ({y | L y = c} ∩ M) ^ 2 ≤
        κ * (‖L x - c‖ ^ 2 + Metric.infDist x M ^ 2) := by
  let P : Set E := {y | L y = c}
  have hP_poly : TauCeti.IsConvexPolyhedron P := by
    simpa [P, Set.mem_univ, true_and] using
      TauCeti.isConvexPolyhedron_inter_affine isConvexPolyhedron_univ L c
  obtain ⟨cB, hcB_pos, hcB⟩ :=
    (blr_polyhedron_inter_relint hP_poly hM_closed hM_conv ⟨xbar, hxbarL, hxbarM⟩).2
      (Metric.isBounded_closedBall (x := xstar) (r := μ))
  obtain ⟨cH, hcH_pos, hcH⟩ := exists_affine_hoffman_bound L c ⟨xstar, hxstarL⟩
  let κ : ℝ := cB ^ 2 * max (cH ^ 2) 1
  have hκ : 0 < κ := mul_pos (sq_pos_of_pos hcB_pos) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨κ, hκ, fun x hx ↦ ?_⟩
  have h1 : Metric.infDist x (P ∩ M) ^ 2 ≤
      cB ^ 2 * max (Metric.infDist x P) (Metric.infDist x M) ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ Metric.infDist_nonneg (hcB x hx) 2
  have hmax : max (Metric.infDist x P) (Metric.infDist x M) ^ 2 ≤
      Metric.infDist x P ^ 2 + Metric.infDist x M ^ 2 := by
    rcases le_total (Metric.infDist x P) (Metric.infDist x M) with h | h
    · rw [max_eq_right h]; linarith [sq_nonneg (Metric.infDist x P)]
    · rw [max_eq_left h]; linarith [sq_nonneg (Metric.infDist x M)]
  have hsum : Metric.infDist x P ^ 2 + Metric.infDist x M ^ 2 ≤
      max (cH ^ 2) 1 * (‖L x - c‖ ^ 2 + Metric.infDist x M ^ 2) := by
    have hP_sq : Metric.infDist x P ^ 2 ≤ cH ^ 2 * ‖L x - c‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ Metric.infDist_nonneg (hcH x) 2
    linarith only [hP_sq, mul_le_mul_of_nonneg_right (le_max_left (cH ^ 2) 1) (sq_nonneg ‖L x - c‖),
      mul_le_mul_of_nonneg_right (le_max_right (cH ^ 2) 1) (sq_nonneg (Metric.infDist x M))]
  calc Metric.infDist x (P ∩ M) ^ 2
      ≤ cB ^ 2 * max (Metric.infDist x P) (Metric.infDist x M) ^ 2 := h1
    _ ≤ cB ^ 2 * (Metric.infDist x P ^ 2 + Metric.infDist x M ^ 2) :=
        mul_le_mul_of_nonneg_left hmax (sq_nonneg _)
    _ ≤ cB ^ 2 * (max (cH ^ 2) 1 * (‖L x - c‖ ^ 2 + Metric.infDist x M ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = κ * (‖L x - c‖ ^ 2 + Metric.infDist x M ^ 2) := by ring

private lemma mem_intrinsicInterior_snd_preimage {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : Set H} {w₀ : WithLp 2 (G × H)} (hw₀ : w₀.snd ∈ intrinsicInterior ℝ N) :
    w₀ ∈ intrinsicInterior ℝ {w : WithLp 2 (G × H) | w.snd ∈ N} := by
  let S : Set (WithLp 2 (G × H)) := {w | w.snd ∈ N}
  let sndL : WithLp 2 (G × H) →L[ℝ] H := WithLp.sndL 2 ℝ G H
  have hspan_sub : affineSpan ℝ S ≤ (affineSpan ℝ N).comap sndL.toAffineMap :=
    affineSpan_le.mpr fun w hw ↦ subset_affineSpan ℝ N hw
  have hev' : ∀ᶠ w in 𝓝 w₀, w.snd ∈ affineSpan ℝ N → w.snd ∈ N :=
    sndL.continuous.continuousAt.tendsto.eventually
      (TauCeti.mem_intrinsicInterior_iff_eventually.mp hw₀).2
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ S (show w₀.snd ∈ N from intrinsicInterior_subset hw₀), ?_⟩
  filter_upwards [hev'] with w hwN hwS; exact hwN (hspan_sub hwS)

private lemma primalPenalizedObj_eq {n : Type*} [Fintype n] (C : Matrix.SymmFrobenius n)
    (g : Matrix.SymmFrobenius n → EReal) (X : Matrix.SymmFrobenius n) :
    primalPenalizedObj C g X = (inner ℝ C X : EReal) + g X := rfl

private lemma dualPenalizedObj_eq {n F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : F) (h : Matrix.SymmFrobenius n → EReal)
    (w : WithLp 2 (F × Matrix.SymmFrobenius n)) :
    dualPenalizedObj b h w = (inner ℝ (-b) w.fst : EReal) + h w.snd := rfl

private lemma add_indicator_le_coe_mem {E : Type*} (K : Set E) {a b : ℝ} {x : E}
    (h : (a : EReal) + MonotoneOperator.indicatorEReal K x ≤ (b : EReal)) : x ∈ K := by
  by_contra hnot
  rw [MonotoneOperator.indicatorEReal_of_notMem hnot,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at h
  exact EReal.coe_ne_top b h

private lemma primal_ball_growth_of_cone {n F : Type*} [Fintype n]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C Xbar Xstar : Matrix.SymmFrobenius n}
    {wbar : WithLp 2 (F × Matrix.SymmFrobenius n)} (hsd : sdpStrongDuality A b C)
    (hSC : IsDualStrictComplementarityTuple A b C Xbar wbar)
    (hXstar : Xstar ∈ primalSolSet A b C) {μ : ℝ} (hμ : 0 < μ)
    {S : Set (Matrix.SymmFrobenius n)} {f : Matrix.SymmFrobenius n → ℝ}
    (hcone_bd : ∃ κ₀ > 0, ∀ X ∈ S ∩ Metric.closedBall Xstar μ,
      inner ℝ (-wbar.snd) (X - Xstar) +
        κ₀ * Metric.infDist X
          (VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _)
            (-wbar.snd)) ^ 2 ≤ f X) :
    ∃ κ > 0, ∃ γ > 0, ∀ X ∈ S ∩ Metric.closedBall Xstar μ,
      inner ℝ C Xstar + κ * Metric.infDist X (primalSolSet A b C) ^ 2 ≤
        inner ℝ C X + f X + γ * ‖A X - b‖ := by
  let N := VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-wbar.snd)
  obtain ⟨κ₀, hκ₀, hcone⟩ := hcone_bd
  obtain ⟨κ₂, hκ₂, hdist⟩ := sq_infDist_inter_le A b
    (VariationalAnalysis.isClosed_convexNormalCone _ _)
    (VariationalAnalysis.convex_convexNormalCone _ _) hSC.1.1.2 hSC.2.2 hXstar.1.2 (μ := μ)
  rw [← primalSolSet_eq_affine_inter_normalCone hsd hSC.2.1] at hdist
  let κ : ℝ := κ₀ / κ₂
  let γ : ℝ := ‖wbar.fst‖ + κ₀ * ‖A‖ * μ + 1
  refine ⟨κ, div_pos hκ₀ hκ₂, γ, by positivity, fun X hX ↦ ?_⟩
  have hdist_X : κ * Metric.infDist X (primalSolSet A b C) ^ 2 ≤
      κ₀ * ‖A X - b‖ ^ 2 + κ₀ * Metric.infDist X N ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hdist X hX.2) (div_pos hκ₀ hκ₂).le
    rwa [← mul_assoc, div_mul_cancel₀ _ hκ₂.ne', mul_add] at h1
  have hpair : inner ℝ C X + inner ℝ (-wbar.snd) (X - Xstar) =
      inner ℝ C Xstar + inner ℝ wbar.fst (A X - b) := by
    have hZ : -wbar.snd = A.adjoint wbar.fst - C := by
      rw [← sub_eq_of_eq_add' hSC.2.1.2.symm]; abel
    rw [hZ, inner_sub_left, A.adjoint_inner_left, map_sub, hXstar.1.2, inner_sub_right,
      inner_sub_right]; ring
  have hcs : -‖wbar.fst‖ * ‖A X - b‖ ≤ inner ℝ wbar.fst (A X - b) := by
    have h1 := real_inner_le_norm wbar.fst (-(A X - b))
    rw [inner_neg_right, norm_neg] at h1; linarith only [h1]
  have hres : ‖A X - b‖ ≤ ‖A‖ * μ := by
    have hball : ‖X - Xstar‖ ≤ μ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hX.2
    rw [show A X - b = A (X - Xstar) by rw [map_sub, hXstar.1.2]]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hball (norm_nonneg _))
  have hsq : κ₀ * ‖A X - b‖ ^ 2 ≤ (κ₀ * ‖A‖ * μ) * ‖A X - b‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hres hκ₀.le, norm_nonneg (A X - b)]
  have hγ : (‖wbar.fst‖ + κ₀ * ‖A‖ * μ) * ‖A X - b‖ ≤ γ * ‖A X - b‖ :=
    mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith) (norm_nonneg _)
  linarith only [hcone X hX, hdist_X, hpair, hcs, hsq, hγ]

private lemma dual_ball_growth_of_cone {n F : Type*} [Fintype n]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C Xbar : Matrix.SymmFrobenius n}
    {wbar wstar : WithLp 2 (F × Matrix.SymmFrobenius n)} (hsd : sdpStrongDuality A b C)
    (hSC : IsDualStrictComplementarityTuple A b C Xbar wbar)
    (hwstar : wstar ∈ dualSolSet A b C) {μ : ℝ} (hμ : 0 < μ)
    {S : Set (Matrix.SymmFrobenius n)} {f : Matrix.SymmFrobenius n → ℝ}
    (hcone_bd : ∃ κ₀ > 0, ∀ Z ∈ S ∩ Metric.closedBall wstar.snd μ,
      inner ℝ (-Xbar) (Z - wstar.snd) +
        κ₀ * Metric.infDist Z
          (VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _)
            (-Xbar)) ^ 2 ≤ f Z) :
    ∃ κ > 0, ∃ γ > 0, ∀ w : WithLp 2 (F × Matrix.SymmFrobenius n),
      w.snd ∈ S → w ∈ Metric.closedBall wstar μ →
      -inner ℝ b wstar.fst + κ * Metric.infDist w (dualSolSet A b C) ^ 2 ≤
        inner ℝ (-b) w.fst + f w.snd + γ * ‖C - A.adjoint w.fst - w.snd‖ := by
  let W := WithLp 2 (F × Matrix.SymmFrobenius n)
  let fstL := WithLp.fstL 2 ℝ F (Matrix.SymmFrobenius n)
  let sndL := WithLp.sndL 2 ℝ F (Matrix.SymmFrobenius n)
  let L : W →L[ℝ] Matrix.SymmFrobenius n := A.adjoint.comp fstL + sndL
  let N := VariationalAnalysis.convexNormalCone ((ProperCone.psdCone n).polar : Set _) (-Xbar)
  let M : Set W := {w | w.snd ∈ N}
  have hwbar_ps := (isPrimalStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd).mpr
    ((isDualStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd).mp hSC)
  obtain ⟨κ₀, hκ₀, hcone⟩ := hcone_bd
  obtain ⟨κ₂, hκ₂, hdist_raw⟩ := sq_infDist_inter_le L C (M := M)
    ((VariationalAnalysis.isClosed_convexNormalCone _ _).preimage sndL.continuous)
    ((VariationalAnalysis.convex_convexNormalCone _ _).linear_preimage sndL.toLinearMap)
    hSC.2.1.2 (mem_intrinsicInterior_snd_preimage hwbar_ps.2.2) hwstar.2 (μ := μ)
  rw [show {w : W | L w = C} ∩ M = dualSolSet A b C from
    (dualSolSet_eq_affine_inter_normalCone hsd hSC.1).symm] at hdist_raw
  let κ : ℝ := κ₀ / κ₂
  let γ : ℝ := ‖Xbar‖ + κ₀ * (‖A.adjoint‖ + 1) * μ + 1
  refine ⟨κ, div_pos hκ₀ hκ₂, γ, by positivity, fun w hwS hw ↦ ?_⟩
  have hball : ‖w - wstar‖ ≤ μ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hfst : ‖wstar.fst - w.fst‖ ≤ μ := by
    have hsq : ‖w.fst - wstar.fst‖ ^ 2 ≤ ‖w - wstar‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
    rw [norm_sub_rev]; exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hball
  have hsnd_ball : w.snd ∈ Metric.closedBall wstar.snd μ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsq : ‖w.snd - wstar.snd‖ ^ 2 ≤ ‖w - wstar‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hball
  have hM_le : Metric.infDist w M ≤ Metric.infDist w.snd N := by
    refine (Metric.le_infDist ⟨wbar.snd, intrinsicInterior_subset hwbar_ps.2.2⟩).mpr fun Z hZ ↦ ?_
    have hdist_eq : dist w (WithLp.toLp 2 (w.fst, Z)) = dist w.snd Z := by
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [dist_eq_norm, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]; simp
    exact hdist_eq ▸ Metric.infDist_le_dist_of_mem (show WithLp.toLp 2 (w.fst, Z) ∈ M from hZ)
  have hL_norm : ‖L w - C‖ = ‖C - A.adjoint w.fst - w.snd‖ := by
    rw [← norm_neg (L w - C)]
    congr 1; change -(A.adjoint w.fst + w.snd - C) = C - A.adjoint w.fst - w.snd; abel
  have hdist_w : κ * Metric.infDist w (dualSolSet A b C) ^ 2 ≤
      κ₀ * ‖C - A.adjoint w.fst - w.snd‖ ^ 2 + κ₀ * Metric.infDist w.snd N ^ 2 := by
    have h1 := (hdist_raw w hw).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ Metric.infDist_nonneg hM_le 2) _) hκ₂.le)
    rw [hL_norm] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (div_pos hκ₀ hκ₂).le
    rwa [← mul_assoc, div_mul_cancel₀ _ hκ₂.ne', mul_add] at h2
  have hpair : inner ℝ (-b) w.fst + inner ℝ (-Xbar) (w.snd - wstar.snd) =
      -inner ℝ b wstar.fst + inner ℝ Xbar (C - A.adjoint w.fst - w.snd) := by
    have hwstarZ : wstar.snd = C - A.adjoint wstar.fst := (sub_eq_of_eq_add' hwstar.2.symm).symm
    have hsplit : w.snd - wstar.snd =
        -(C - A.adjoint w.fst - w.snd) - A.adjoint (w.fst - wstar.fst) := by
      rw [hwstarZ, map_sub]; abel
    have hadj : inner ℝ Xbar (A.adjoint (w.fst - wstar.fst)) =
        inner ℝ b w.fst - inner ℝ b wstar.fst := by
      rw [A.adjoint_inner_right, hSC.1.1.2, inner_sub_right]
    rw [hsplit, inner_sub_right, inner_neg_right, inner_neg_left, inner_neg_left, inner_neg_left,
      hadj]; ring
  have hcs : -‖Xbar‖ * ‖C - A.adjoint w.fst - w.snd‖ ≤
      inner ℝ Xbar (C - A.adjoint w.fst - w.snd) := by
    have h1 := real_inner_le_norm Xbar (-(C - A.adjoint w.fst - w.snd))
    rw [inner_neg_right, norm_neg] at h1; linarith only [h1]
  have hres : ‖C - A.adjoint w.fst - w.snd‖ ≤ (‖A.adjoint‖ + 1) * μ := by
    have heq : C - A.adjoint w.fst - w.snd =
        A.adjoint (wstar.fst - w.fst) + (wstar.snd - w.snd) := by
      rw [← hwstar.2, map_sub]; abel
    have hsnd : ‖wstar.snd - w.snd‖ ≤ μ := by
      rw [norm_sub_rev]; simpa [Metric.mem_closedBall, dist_eq_norm] using hsnd_ball
    rw [heq]
    have htri := (norm_add_le (A.adjoint (wstar.fst - w.fst)) (wstar.snd - w.snd)).trans
      (add_le_add (A.adjoint.le_opNorm (wstar.fst - w.fst)) hsnd)
    nlinarith [mul_le_mul_of_nonneg_left hfst (norm_nonneg A.adjoint)]
  have hsq : κ₀ * ‖C - A.adjoint w.fst - w.snd‖ ^ 2 ≤
      (κ₀ * (‖A.adjoint‖ + 1) * μ) * ‖C - A.adjoint w.fst - w.snd‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hres hκ₀.le, norm_nonneg (C - A.adjoint w.fst - w.snd)]
  have hγ : (‖Xbar‖ + κ₀ * (‖A.adjoint‖ + 1) * μ) * ‖C - A.adjoint w.fst - w.snd‖ ≤
      γ * ‖C - A.adjoint w.fst - w.snd‖ :=
    mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith) (norm_nonneg _)
  set a₁ : ℝ := -inner ℝ b wstar.fst
  set a₂ : ℝ := κ * Metric.infDist w (dualSolSet A b C) ^ 2
  set a₃ : ℝ := inner ℝ (-b) w.fst
  set r : ℝ := ‖C - A.adjoint w.fst - w.snd‖
  set dN : ℝ := κ₀ * Metric.infDist w.snd N ^ 2
  set b₁ : ℝ := inner ℝ (-Xbar) (w.snd - wstar.snd)
  set c₁ : ℝ := inner ℝ Xbar (C - A.adjoint w.fst - w.snd)
  linarith only [show b₁ + dN ≤ f w.snd from hcone w.snd ⟨hwS, hsnd_ball⟩,
    show a₁ + c₁ = a₃ + b₁ from hpair.symm, show a₂ ≤ κ₀ * r ^ 2 + dN from hdist_w,
    show -‖Xbar‖ * r ≤ c₁ from hcs, show κ₀ * r ^ 2 ≤ (κ₀ * (‖A.adjoint‖ + 1) * μ) * r from hsq,
    show (‖Xbar‖ + κ₀ * (‖A.adjoint‖ + 1) * μ) * r ≤ γ * r from hγ]

private lemma exists_scTuple_trace_snd_lt {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {w₀ : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hSC : IsDualStrictComplementarity A b C)
    (hw₀ : w₀ ∈ dualSolSet A b C) (hwρ : w₀.snd.toMatrix.trace < ρ) :
    ∃ Xbar wbar, IsDualStrictComplementarityTuple A b C Xbar wbar ∧
      wbar.snd.toMatrix.trace < ρ := by
  obtain ⟨Xbar, w₁, hSC₁⟩ := hSC
  by_cases h1 : w₁.snd.toMatrix.trace < ρ
  · exact ⟨Xbar, w₁, hSC₁, h1⟩
  · push Not at h1
    let d := w₁.snd.toMatrix.trace - w₀.snd.toMatrix.trace
    let t := (ρ - w₀.snd.toMatrix.trace) / (2 * d)
    have hd : 0 < d := by dsimp [d]; linarith
    have ht0 : 0 < t := div_pos (by linarith) (by positivity)
    have ht1 : t < 1 := (div_lt_one (by positivity)).2 (by dsimp [d]; linarith)
    let wt := (1 - t) • w₀ + t • w₁
    have hwt_sol : wt ∈ dualSolSet A b C :=
      convex_dualSolSet A b C hw₀ hSC₁.2.1 (by linarith) ht0.le (by ring)
    have hpd₁ :=
      ((isDualStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd).mp hSC₁).2.2
    have hpsd₀ : ((1 - t) • (Xbar + w₀.snd).toMatrix).PosSemidef :=
      ((ProperCone.mem_psdCone_iff.mp hSC₁.1.1.1).add
        (ProperCone.mem_psdCone_iff.mp (mem_dualSolSet_iff_val.mp hw₀).1)).smul (by linarith)
    have hpd : (Xbar + wt.snd).toMatrix.PosDef := by
      have heq : (Xbar + wt.snd).toMatrix =
          (1 - t) • (Xbar + w₀.snd).toMatrix + t • (Xbar + w₁.snd).toMatrix := by
        simp only [wt, WithLp.add_snd, WithLp.smul_snd, map_add, map_smul]; module
      rw [heq]; exact (hpd₁.smul ht0).posSemidef_add hpsd₀
    refine ⟨Xbar, wt, (isDualStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd).mpr
      ⟨hSC₁.1, hwt_sol, hpd⟩, ?_⟩
    have htr : wt.snd.toMatrix.trace =
        (1 - t) * w₀.snd.toMatrix.trace + t * w₁.snd.toMatrix.trace := by
      simp [wt, Matrix.trace_add, Matrix.trace_smul]
    have hmul : t * d = (ρ - w₀.snd.toMatrix.trace) / 2 := by dsimp [t]; field_simp
    calc wt.snd.toMatrix.trace = w₀.snd.toMatrix.trace + t * d := by rw [htr]; dsimp [d]; ring
      _ < ρ := by linarith

private lemma exists_scTuple_trace_fst_lt {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X₀ : Matrix.SymmFrobenius n} {ρ : ℝ} (hsd : sdpStrongDuality A b C)
    (hSC : IsDualStrictComplementarity A b C) (hX₀ : X₀ ∈ primalSolSet A b C)
    (hXρ : X₀.toMatrix.trace < ρ) :
    ∃ Xbar wbar, IsDualStrictComplementarityTuple A b C Xbar wbar ∧ Xbar.toMatrix.trace < ρ := by
  obtain ⟨X₁, wbar, hSC₁⟩ := hSC
  by_cases h1 : X₁.toMatrix.trace < ρ
  · exact ⟨X₁, wbar, hSC₁, h1⟩
  · push Not at h1
    let d := X₁.toMatrix.trace - X₀.toMatrix.trace
    let t := (ρ - X₀.toMatrix.trace) / (2 * d)
    have hd : 0 < d := by dsimp [d]; linarith
    have ht0 : 0 < t := div_pos (by linarith) (by positivity)
    have ht1 : t < 1 := (div_lt_one (by positivity)).2 (by dsimp [d]; linarith)
    let Xt := (1 - t) • X₀ + t • X₁
    have hXt_sol : Xt ∈ primalSolSet A b C :=
      convex_primalSolSet A b C hX₀ hSC₁.1 (by linarith) ht0.le (by ring)
    have hpd₁ :=
      ((isDualStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd).mp hSC₁).2.2
    have hpsd₀ : ((1 - t) • (X₀ + wbar.snd).toMatrix).PosSemidef :=
      ((ProperCone.mem_psdCone_iff.mp hX₀.1.1).add
        (ProperCone.mem_psdCone_iff.mp (mem_dualSolSet_iff_val.mp hSC₁.2.1).1)).smul (by linarith)
    have hpd : (Xt + wbar.snd).toMatrix.PosDef := by
      have heq : (Xt + wbar.snd).toMatrix =
          (1 - t) • (X₀ + wbar.snd).toMatrix + t • (X₁ + wbar.snd).toMatrix := by
        simp only [Xt, map_add, map_smul]; module
      rw [heq]; exact (hpd₁.smul ht0).posSemidef_add hpsd₀
    refine ⟨Xt, wbar, (isDualStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd).mpr
      ⟨hXt_sol, hSC₁.2.1, hpd⟩, ?_⟩
    have htr : Xt.toMatrix.trace = (1 - t) * X₀.toMatrix.trace + t * X₁.toMatrix.trace := by
      simp [Xt, Matrix.trace_add, Matrix.trace_smul]
    have hmul : t * d = (ρ - X₀.toMatrix.trace) / 2 := by dsimp [t]; field_simp
    calc Xt.toMatrix.trace = X₀.toMatrix.trace + t * d := by rw [htr]; dsimp [d]; ring
      _ < ρ := by linarith

end Helpers

/-! ### Quadratic Growth on Closed Balls (`thm:QG-p`) -/

section BallQuadraticGrowth

/-- **Primal ball quadratic growth (`thm:QG-p`, indicator case)**: under strong duality and dual
strict complementarity, the indicator-penalized primal program `(P_δ)` satisfies quadratic growth
with affine residual penalty on every closed ball around an optimal solution `X★ ∈ Ω_P`. -/
theorem primalPenalized_quadGrowth_ball_indicator {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C Xstar : Matrix.SymmFrobenius n} (hsd : sdpStrongDuality A b C)
    (hSC : IsDualStrictComplementarity A b C) (hXstar : Xstar ∈ primalSolSet A b C) {μ : ℝ}
    (hμ : 0 < μ) :
    let g : Matrix.SymmFrobenius n → EReal :=
      MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)
    ∃ κ > 0, ∃ γ > 0,
      (∀ X ∈ (ProperCone.psdCone n : Set _) ∩ Metric.closedBall Xstar μ,
        inner ℝ C Xstar + κ * Metric.infDist X (primalSolSet A b C) ^ 2 ≤
          inner ℝ C X + γ * ‖A X - b‖) ∧
      (∀ X ∈ Metric.closedBall Xstar μ,
        (ProperCone.psdCone n).primalOptVal A b C +
            ((κ * Metric.infDist X (primalSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          primalPenalizedObj C g X + ((γ * ‖A X - b‖ : ℝ) : EReal)) := by
  intro g; obtain ⟨Xbar, wbar, hSC⟩ := hSC
  have hcone := cone_general_growth_indicator hXstar.1.1 (mem_dualSolSet_iff_val.mp hSC.2.1).1
    (inner_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet hsd hXstar hSC.2.1)
  obtain ⟨κ₀, hκ₀, hreal₀, _⟩ := hcone.2 hμ
  obtain ⟨κ, hκ, γ, hγ, hbound⟩ := primal_ball_growth_of_cone (S := (ProperCone.psdCone n : Set _))
    (f := fun _ ↦ 0) hsd hSC hXstar hμ ⟨κ₀, hκ₀, fun X hX ↦ hcone.1 ▸ hreal₀ X hX⟩
  simp only [add_zero] at hbound
  refine ⟨κ, hκ, γ, hγ, hbound, fun X hX ↦ ?_⟩; dsimp only [g]
  by_cases hXK : X ∈ ProperCone.psdCone n
  · rw [(mem_primalSolSet_iff_val.mp hXstar).2.2, primalPenalizedObj_eq,
      MonotoneOperator.indicatorEReal_of_mem hXK, add_zero, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact hbound X ⟨hXK, hX⟩
  · rw [primalPenalizedObj_eq, MonotoneOperator.indicatorEReal_of_notMem hXK,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- **Primal ball quadratic growth (`thm:QG-p`, exact-penalty case)**: under strong duality, dual
strict complementarity, and `ρ > tr(Z₀)` for some `(y₀, Z₀) ∈ Ω_D`, the exact-penalized primal
program `(P_l)` satisfies quadratic growth with affine residual penalty on every closed ball around
any `X★ ∈ Ω_P`. -/
theorem primalPenalized_quadGrowth_ball_exactPenalty {n F : Type*} [Fintype n]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F} {C Xstar : Matrix.SymmFrobenius n}
    {w₀ : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ} (hsd : sdpStrongDuality A b C)
    (hSC : IsDualStrictComplementarity A b C) (hXstar : Xstar ∈ primalSolSet A b C)
    (hw₀ : w₀ ∈ dualSolSet A b C) (hwρ : w₀.snd.toMatrix.trace < ρ) {μ : ℝ} (hμ : 0 < μ) :
    let g : Matrix.SymmFrobenius n → EReal := fun Y ↦ (exactPenalty ρ Y : EReal)
    ∃ κ > 0, ∃ γ > 0,
      (∀ X ∈ Metric.closedBall Xstar μ,
        inner ℝ C Xstar + κ * Metric.infDist X (primalSolSet A b C) ^ 2 ≤
          inner ℝ C X + exactPenalty ρ X + γ * ‖A X - b‖) ∧
      (∀ X ∈ Metric.closedBall Xstar μ,
        (ProperCone.psdCone n).primalOptVal A b C +
            ((κ * Metric.infDist X (primalSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          primalPenalizedObj C g X + ((γ * ‖A X - b‖ : ℝ) : EReal)) := by
  intro g; obtain ⟨Xbar, wbar, hSC, hwbar_ρ⟩ := exists_scTuple_trace_snd_lt hsd hSC hw₀ hwρ
  have hcone := cone_general_growth_exactPenalty hXstar.1.1 (mem_dualSolSet_iff_val.mp hSC.2.1).1
    (inner_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet hsd hXstar hSC.2.1) hwbar_ρ
  obtain ⟨κ₀, hκ₀, hreal₀⟩ := hcone.2 hμ
  obtain ⟨κ, hκ, γ, hγ, hbound⟩ := primal_ball_growth_of_cone (S := Set.univ)
    (f := exactPenalty ρ) hsd hSC hXstar hμ ⟨κ₀, hκ₀, fun X ⟨_, hX⟩ ↦ by
      have h := hreal₀ X hX; rwa [hcone.1, exactPenalty_of_mem_psdCone ρ hXstar.1.1, zero_add] at h⟩
  refine ⟨κ, hκ, γ, hγ, fun X hX ↦ hbound X ⟨trivial, hX⟩, fun X hX ↦ ?_⟩; dsimp only [g]
  rw [(mem_primalSolSet_iff_val.mp hXstar).2.2, primalPenalizedObj_eq, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hbound X ⟨trivial, hX⟩

/-- **Dual ball quadratic growth (`thm:QG-p`, indicator case)**: under strong duality and dual
strict complementarity, the indicator-penalized dual program `(D_δ)` satisfies quadratic growth with
dual affine residual penalty on every closed ball around an optimal solution `(y★, Z★) ∈ Ω_D`. -/
theorem dualPenalized_quadGrowth_ball_indicator {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C : Matrix.SymmFrobenius n} {wstar : WithLp 2 (F × Matrix.SymmFrobenius n)}
    (hsd : sdpStrongDuality A b C) (hSC : IsDualStrictComplementarity A b C)
    (hwstar : wstar ∈ dualSolSet A b C) {μ : ℝ} (hμ : 0 < μ) :
    let h : Matrix.SymmFrobenius n → EReal :=
      MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)
    ∃ κ > 0, ∃ γ > 0,
      (∀ w : WithLp 2 (F × Matrix.SymmFrobenius n),
        w.snd ∈ ProperCone.psdCone n → w ∈ Metric.closedBall wstar μ →
        -inner ℝ b wstar.fst + κ * Metric.infDist w (dualSolSet A b C) ^ 2 ≤
          inner ℝ (-b) w.fst + γ * ‖C - A.adjoint w.fst - w.snd‖) ∧
      (∀ w ∈ Metric.closedBall wstar μ,
        -(ProperCone.psdCone n).dualOptVal A b C +
            ((κ * Metric.infDist w (dualSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          dualPenalizedObj b h w + ((γ * ‖C - A.adjoint w.fst - w.snd‖ : ℝ) : EReal)) := by
  intro h; obtain ⟨Xbar, wbar, hSC⟩ := hSC
  have hwstarZ : wstar.snd ∈ ProperCone.psdCone n := (mem_dualSolSet_iff_val.mp hwstar).1
  have hcone := cone_general_growth_indicator hwstarZ hSC.1.1.1 (by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet hsd hSC.1 hwstar)
  obtain ⟨κ₀, hκ₀, hreal₀, _⟩ := hcone.2 hμ
  obtain ⟨κ, hκ, γ, hγ, hbound⟩ := dual_ball_growth_of_cone (S := (ProperCone.psdCone n : Set _))
    (f := fun _ ↦ 0) hsd hSC hwstar hμ ⟨κ₀, hκ₀, fun Z hZ ↦ hcone.1 ▸ hreal₀ Z hZ⟩
  simp only [add_zero] at hbound
  refine ⟨κ, hκ, γ, hγ, hbound, fun w hw ↦ ?_⟩; dsimp only [h]
  by_cases hwZ : w.snd ∈ ProperCone.psdCone n
  · rw [(mem_dualSolSet_iff_val.mp hwstar).2.2, dualPenalizedObj_eq,
      MonotoneOperator.indicatorEReal_of_mem hwZ, add_zero, ← EReal.coe_neg, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hbound w hwZ hw
  · rw [dualPenalizedObj_eq, MonotoneOperator.indicatorEReal_of_notMem hwZ,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

/-- **Dual ball quadratic growth (`thm:QG-p`, exact-penalty case)**: under strong duality, dual
strict complementarity, and `ρ > tr(X₀)` for some `X₀ ∈ Ω_P`, the exact-penalized dual program
`(D_l)` satisfies quadratic growth with dual affine residual penalty on every closed ball around
any `(y★, Z★) ∈ Ω_D`. -/
theorem dualPenalized_quadGrowth_ball_exactPenalty {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C X₀ : Matrix.SymmFrobenius n} {wstar : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hSC : IsDualStrictComplementarity A b C)
    (hwstar : wstar ∈ dualSolSet A b C) (hX₀ : X₀ ∈ primalSolSet A b C)
    (hXρ : X₀.toMatrix.trace < ρ) {μ : ℝ} (hμ : 0 < μ) :
    let h : Matrix.SymmFrobenius n → EReal := fun Z ↦ (exactPenalty ρ Z : EReal)
    ∃ κ > 0, ∃ γ > 0,
      (∀ w ∈ Metric.closedBall wstar μ,
        -inner ℝ b wstar.fst + κ * Metric.infDist w (dualSolSet A b C) ^ 2 ≤
          inner ℝ (-b) w.fst + exactPenalty ρ w.snd + γ * ‖C - A.adjoint w.fst - w.snd‖) ∧
      (∀ w ∈ Metric.closedBall wstar μ,
        -(ProperCone.psdCone n).dualOptVal A b C +
            ((κ * Metric.infDist w (dualSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          dualPenalizedObj b h w + ((γ * ‖C - A.adjoint w.fst - w.snd‖ : ℝ) : EReal)) := by
  intro h; obtain ⟨Xbar, wbar, hSC, hXbar_ρ⟩ := exists_scTuple_trace_fst_lt hsd hSC hX₀ hXρ
  have hwstarZ : wstar.snd ∈ ProperCone.psdCone n := (mem_dualSolSet_iff_val.mp hwstar).1
  have hcone := cone_general_growth_exactPenalty hwstarZ hSC.1.1.1 (by
    rw [real_inner_comm]
    exact inner_eq_zero_of_mem_primalSolSet_of_mem_dualSolSet hsd hSC.1 hwstar) hXbar_ρ
  obtain ⟨κ₀, hκ₀, hreal₀⟩ := hcone.2 hμ
  obtain ⟨κ, hκ, γ, hγ, hbound⟩ := dual_ball_growth_of_cone (S := Set.univ) (f := exactPenalty ρ)
    hsd hSC hwstar hμ ⟨κ₀, hκ₀, fun Z ⟨_, hZ⟩ ↦ by
      have h1 := hreal₀ Z hZ; rwa [hcone.1, exactPenalty_of_mem_psdCone ρ hwstarZ, zero_add] at h1⟩
  refine ⟨κ, hκ, γ, hγ, fun w hw ↦ hbound w trivial hw, fun w hw ↦ ?_⟩; dsimp only [h]
  rw [(mem_dualSolSet_iff_val.mp hwstar).2.2, dualPenalizedObj_eq, ← EReal.coe_neg,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hbound w trivial hw

end BallQuadraticGrowth

/-! ### Growth and Error Bound Theorems (`theorem:growth-error-bound`,
`theorem:growth-error-bound-dual`) -/

section PrimalErrorBound

/-- **Theorem 1 (compact case, `theorem:growth-error-bound`, `eq:error-specific`,
`eq:error-bound-conic`)**: under strong duality, dual strict complementarity at
`(Xbar★, ybar★, Zbar★)`, and `ρ > tr(Zbar★)`, any compact set `U` containing an optimal `X★ ∈ Ω_P`
admits `κ, γ, α > 0` satisfying the penalized growth inequalities (for indicator and exact penalty)
and the conic error bound on `U`. -/
theorem primal_growth_and_errorBound_compact {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C Xbar Xstar : Matrix.SymmFrobenius n} {wbar : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hSC : IsDualStrictComplementarityTuple A b C Xbar wbar)
    (hwρ : wbar.snd.toMatrix.trace < ρ) {U : Set (Matrix.SymmFrobenius n)} (hU : IsCompact U)
    (hXstarU : Xstar ∈ U) (hXstar : Xstar ∈ primalSolSet A b C) :
    let gInd : Matrix.SymmFrobenius n → EReal :=
      MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)
    let gPen : Matrix.SymmFrobenius n → EReal := fun Y ↦ (exactPenalty ρ Y : EReal)
    ∃ κ > 0, ∃ γ > 0, ∃ α > 0,
      (∀ X ∈ U,
        (ProperCone.psdCone n).primalOptVal A b C +
            ((κ * Metric.infDist X (primalSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          primalPenalizedObj C gInd X + ((γ * ‖A X - b‖ : ℝ) : EReal)) ∧
      (∀ X ∈ U,
        (ProperCone.psdCone n).primalOptVal A b C +
            ((κ * Metric.infDist X (primalSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          primalPenalizedObj C gPen X + ((γ * ‖A X - b‖ : ℝ) : EReal)) ∧
      (∀ X ∈ U,
        κ * Metric.infDist X (primalSolSet A b C) ^ 2 ≤
          inner ℝ C X - inner ℝ C Xstar + γ * ‖A X - b‖ +
            α * Metric.infDist X (ProperCone.psdCone n : Set _)) := by
  intro gInd gPen
  let μ : ℝ := Metric.diam U + 1
  have hμ : 0 < μ := by linarith [Metric.diam_nonneg (s := U)]
  have hU_sub : U ⊆ Metric.closedBall Xstar μ := fun X hX ↦ by
    rw [Metric.mem_closedBall]; linarith [Metric.dist_le_diam_of_mem hU.isBounded hX hXstarU]
  obtain ⟨κ₁, hκ₁, γ₁, hγ₁, _, hInd_ball⟩ :=
    primalPenalized_quadGrowth_ball_indicator hsd ⟨Xbar, wbar, hSC⟩ hXstar hμ
  obtain ⟨κ₂, hκ₂, γ₂, hγ₂, hPen_real, hPen_ball⟩ :=
    primalPenalized_quadGrowth_ball_exactPenalty hsd ⟨Xbar, wbar, hSC⟩ hXstar hSC.2.1 hwρ hμ
  have hρ_pos : 0 < ρ :=
    (trace_nonneg_of_mem_psdCone (mem_dualSolSet_iff_val.mp hSC.2.1).1).trans_lt hwρ
  let κ : ℝ := min κ₁ κ₂
  let γ : ℝ := max γ₁ γ₂
  refine ⟨κ, lt_min hκ₁ hκ₂, γ, lt_of_lt_of_le hγ₁ (le_max_left _ _), ρ, hρ_pos,
    fun X hX ↦ ?_, fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · exact (add_le_add_right (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) _).trans
      ((hInd_ball X (hU_sub hX)).trans (add_le_add_right (EReal.coe_le_coe_iff.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) _))
  · exact (add_le_add_right (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) _).trans
      ((hPen_ball X (hU_sub hX)).trans (add_le_add_right (EReal.coe_le_coe_iff.mpr
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) _))
  · have h1 := hPen_real X (hU_sub hX)
    have hκ_le := mul_le_mul_of_nonneg_right (min_le_right κ₁ κ₂)
      (sq_nonneg (Metric.infDist X (primalSolSet A b C)))
    have hγ_le := mul_le_mul_of_nonneg_right (le_max_right γ₁ γ₂) (norm_nonneg (A X - b))
    have hpen_le : exactPenalty ρ X ≤ ρ * Metric.infDist X (ProperCone.psdCone n : Set _) := by
      rw [exactPenalty_def]
      exact mul_le_mul_of_nonneg_left (nonnegNegMaxEig_le_infDist_psdCone X) hρ_pos.le
    linarith only [h1, hκ_le, hγ_le, hpen_le]

/-- **Theorem 1 (sublevel-set case, `theorem:growth-error-bound`)**: when `Ω_P` is compact (e.g.,
under dual Slater's condition `isCompact_primalSolSet_of_hasDualSlater`), any sublevel set
`{X | f_P(X) ≤ β ∧ A X = b}` (for either indicator or exact penalty with `ρ > tr(Zbar★)`) satisfies
the growth and conic error bound inequalities `eq:error-specific` and `eq:error-bound-conic`. -/
theorem primal_growth_and_errorBound_sublevel {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C Xbar : Matrix.SymmFrobenius n} {wbar : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hSC : IsDualStrictComplementarityTuple A b C Xbar wbar)
    (hwρ : wbar.snd.toMatrix.trace < ρ) (hcomp : IsCompact (primalSolSet A b C)) (β : ℝ) :
    let gInd : Matrix.SymmFrobenius n → EReal :=
      MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)
    let gPen : Matrix.SymmFrobenius n → EReal := fun Y ↦ (exactPenalty ρ Y : EReal)
    let UInd : Set (Matrix.SymmFrobenius n) :=
      {X | primalPenalizedObj C gInd X ≤ (β : EReal) ∧ A X = b}
    let UPen : Set (Matrix.SymmFrobenius n) :=
      {X | primalPenalizedObj C gPen X ≤ (β : EReal) ∧ A X = b}
    ∃ κ > 0, ∃ γ > 0, ∃ α > 0,
      (∀ X ∈ UInd,
        (ProperCone.psdCone n).primalOptVal A b C +
            ((κ * Metric.infDist X (primalSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          primalPenalizedObj C gInd X + ((γ * ‖A X - b‖ : ℝ) : EReal)) ∧
      (∀ X ∈ UPen,
        (ProperCone.psdCone n).primalOptVal A b C +
            ((κ * Metric.infDist X (primalSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          primalPenalizedObj C gPen X + ((γ * ‖A X - b‖ : ℝ) : EReal)) ∧
      (∀ X ∈ UPen,
        κ * Metric.infDist X (primalSolSet A b C) ^ 2 ≤
          inner ℝ C X - inner ℝ C Xbar + γ * ‖A X - b‖ +
            α * Metric.infDist X (ProperCone.psdCone n : Set _)) ∧
      (∀ X ∈ UInd,
        κ * Metric.infDist X (primalSolSet A b C) ^ 2 ≤
          inner ℝ C X - inner ℝ C Xbar + γ * ‖A X - b‖ +
            α * Metric.infDist X (ProperCone.psdCone n : Set _)) := by
  intro gInd gPen UInd UPen
  have hUInd_sub : UInd ⊆ UPen := fun X ⟨hle, hAX⟩ ↦ by
    dsimp only [UPen, gPen]; refine ⟨?_, hAX⟩; dsimp only [gInd] at hle
    rw [primalPenalizedObj_eq] at hle
    have hXK := add_indicator_le_coe_mem _ hle
    rw [MonotoneOperator.indicatorEReal_of_mem hXK] at hle
    rwa [primalPenalizedObj_eq, exactPenalty_of_mem_psdCone ρ hXK, EReal.coe_zero]
  rcases UPen.eq_empty_or_nonempty with hEmp | ⟨X₀, hX₀_le, hAX₀⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      fun X hX ↦ absurd (hEmp ▸ hUInd_sub hX) (Set.notMem_empty X),
      fun X hX ↦ absurd (hEmp ▸ hX) (Set.notMem_empty X),
      fun X hX ↦ absurd (hEmp ▸ hX) (Set.notMem_empty X),
      fun X hX ↦ absurd (hEmp ▸ hUInd_sub hX) (Set.notMem_empty X)⟩
  · have hXbar_sol : Xbar ∈ primalPenalizedSolSet A b C gPen :=
      (primalPenalized_exactPenalty_eq hsd hSC.2.1 hwρ).2.1.symm ▸ hSC.1
    have hXbar_mem : Xbar ∈ UPen :=
      ⟨((mem_primalPenalizedSolSet_iff.mp hXbar_sol).2.2 X₀ hAX₀).trans hX₀_le, hSC.1.1.2⟩
    have hUPen_comp := isCompact_primalPenalizedSublevel_exactPenalty_of_isCompact_primalSolSet
      hsd hSC.2.1 hwρ ⟨Xbar, hSC.1⟩ hcomp β
    obtain ⟨κ, hκ, γ, hγ, α, hα, hInd_all, hPen_all, hConic_all⟩ :=
      primal_growth_and_errorBound_compact hsd hSC hwρ hUPen_comp hXbar_mem hSC.1
    exact ⟨κ, hκ, γ, hγ, α, hα, fun X hX ↦ hInd_all X (hUInd_sub hX), hPen_all, hConic_all,
      fun X hX ↦ hConic_all X (hUInd_sub hX)⟩

end PrimalErrorBound

/-! ### Dual Error Bound (`theorem:growth-error-bound-dual`) and Erratum 2 -/

section DualErrorBound

/-- **Theorem 2 (compact case, `theorem:growth-error-bound-dual`, `eq:error-specific-dual`,
`eq:error-bound-conic-dual`)**: under strong duality, dual strict complementarity at
`(Xbar★, ybar★, Zbar★)`, and `ρ > tr(Xbar★)`, any compact set `V` containing `w★ ∈ Ω_D` admits
`κ, γ, α > 0` satisfying the penalized growth inequalities (for indicator and exact penalty) and the
dual conic error bound on `V`. -/
theorem dual_growth_and_errorBound_compact {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C Xbar : Matrix.SymmFrobenius n} {wbar wstar : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hSC : IsDualStrictComplementarityTuple A b C Xbar wbar)
    (hXρ : Xbar.toMatrix.trace < ρ) {V : Set (WithLp 2 (F × Matrix.SymmFrobenius n))}
    (hV : IsCompact V) (hwstarV : wstar ∈ V) (hwstar : wstar ∈ dualSolSet A b C) :
    let hInd : Matrix.SymmFrobenius n → EReal :=
      MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)
    let hPen : Matrix.SymmFrobenius n → EReal := fun Z ↦ (exactPenalty ρ Z : EReal)
    ∃ κ > 0, ∃ γ > 0, ∃ α > 0,
      (∀ w ∈ V,
        -(ProperCone.psdCone n).dualOptVal A b C +
            ((κ * Metric.infDist w (dualSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          dualPenalizedObj b hInd w + ((γ * ‖C - A.adjoint w.fst - w.snd‖ : ℝ) : EReal)) ∧
      (∀ w ∈ V,
        -(ProperCone.psdCone n).dualOptVal A b C +
            ((κ * Metric.infDist w (dualSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          dualPenalizedObj b hPen w + ((γ * ‖C - A.adjoint w.fst - w.snd‖ : ℝ) : EReal)) ∧
      (∀ w ∈ V,
        κ * Metric.infDist w (dualSolSet A b C) ^ 2 ≤
          inner ℝ b wstar.fst - inner ℝ b w.fst + γ * ‖C - A.adjoint w.fst - w.snd‖ +
            α * Metric.infDist w.snd (ProperCone.psdCone n : Set _)) := by
  intro hInd hPen
  let μ : ℝ := Metric.diam V + 1
  have hμ : 0 < μ := by linarith [Metric.diam_nonneg (s := V)]
  have hV_sub : V ⊆ Metric.closedBall wstar μ := fun w hw ↦ by
    rw [Metric.mem_closedBall]; linarith [Metric.dist_le_diam_of_mem hV.isBounded hw hwstarV]
  obtain ⟨κ₁, hκ₁, γ₁, hγ₁, _, hInd_ball⟩ :=
    dualPenalized_quadGrowth_ball_indicator hsd ⟨Xbar, wbar, hSC⟩ hwstar hμ
  obtain ⟨κ₂, hκ₂, γ₂, hγ₂, hPen_real, hPen_ball⟩ :=
    dualPenalized_quadGrowth_ball_exactPenalty hsd ⟨Xbar, wbar, hSC⟩ hwstar hSC.1 hXρ hμ
  have hρ_pos : 0 < ρ := (trace_nonneg_of_mem_psdCone hSC.1.1.1).trans_lt hXρ
  let κ : ℝ := min κ₁ κ₂
  let γ : ℝ := max γ₁ γ₂
  refine ⟨κ, lt_min hκ₁ hκ₂, γ, lt_of_lt_of_le hγ₁ (le_max_left _ _), ρ, hρ_pos,
    fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · exact (add_le_add_right (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) _).trans
      ((hInd_ball w (hV_sub hw)).trans (add_le_add_right (EReal.coe_le_coe_iff.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) _))
  · exact (add_le_add_right (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) _).trans
      ((hPen_ball w (hV_sub hw)).trans (add_le_add_right (EReal.coe_le_coe_iff.mpr
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) _))
  · have h1 := hPen_real w (hV_sub hw); rw [inner_neg_left] at h1
    have hκ_le := mul_le_mul_of_nonneg_right (min_le_right κ₁ κ₂)
      (sq_nonneg (Metric.infDist w (dualSolSet A b C)))
    have hγ_le := mul_le_mul_of_nonneg_right (le_max_right γ₁ γ₂)
      (norm_nonneg (C - A.adjoint w.fst - w.snd))
    have hpen_le : exactPenalty ρ w.snd ≤
        ρ * Metric.infDist w.snd (ProperCone.psdCone n : Set _) := by
      rw [exactPenalty_def]
      exact mul_le_mul_of_nonneg_left (nonnegNegMaxEig_le_infDist_psdCone w.snd) hρ_pos.le
    linarith only [h1, hκ_le, hγ_le, hpen_le]

/-- **Theorem 2 (repaired sublevel-set case, `theorem:growth-error-bound-dual`)**: when `Ω_D` is
compact (e.g., under primal Slater's condition and surjectivity of `A`, via
`isCompact_dualSolSet_of_hasPrimalSlater_of_surjective`), any repaired dual sublevel set
`{(y, Z) | f_D(y, Z) ≤ β ∧ C - A*(y) = Z}` satisfies the dual growth and conic error bound
inequalities `eq:error-specific-dual` and `eq:error-bound-conic-dual`. -/
theorem dual_growth_and_errorBound_sublevel {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C Xbar : Matrix.SymmFrobenius n} {wbar : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hSC : IsDualStrictComplementarityTuple A b C Xbar wbar)
    (hXρ : Xbar.toMatrix.trace < ρ) (hcomp : IsCompact (dualSolSet A b C)) (β : ℝ) :
    let hInd := MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)
    let hPen : Matrix.SymmFrobenius n → EReal := fun Z ↦ (exactPenalty ρ Z : EReal)
    let VInd := {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
      dualPenalizedObj b hInd w ≤ (β : EReal) ∧ C - A.adjoint w.fst = w.snd}
    let VPen := {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
      dualPenalizedObj b hPen w ≤ (β : EReal) ∧ C - A.adjoint w.fst = w.snd}
    ∃ κ > 0, ∃ γ > 0, ∃ α > 0,
      (∀ w ∈ VInd, -(ProperCone.psdCone n).dualOptVal A b C +
          ((κ * Metric.infDist w (dualSolSet A b C) ^ 2 : ℝ) : EReal) ≤
        dualPenalizedObj b hInd w + ((γ * ‖C - A.adjoint w.fst - w.snd‖ : ℝ) : EReal)) ∧
      (∀ w ∈ VPen, -(ProperCone.psdCone n).dualOptVal A b C +
          ((κ * Metric.infDist w (dualSolSet A b C) ^ 2 : ℝ) : EReal) ≤
        dualPenalizedObj b hPen w + ((γ * ‖C - A.adjoint w.fst - w.snd‖ : ℝ) : EReal)) ∧
      (∀ w ∈ VPen, κ * Metric.infDist w (dualSolSet A b C) ^ 2 ≤
        inner ℝ b wbar.fst - inner ℝ b w.fst + γ * ‖C - A.adjoint w.fst - w.snd‖ +
          α * Metric.infDist w.snd (ProperCone.psdCone n : Set _)) ∧
      (∀ w ∈ VInd, κ * Metric.infDist w (dualSolSet A b C) ^ 2 ≤
        inner ℝ b wbar.fst - inner ℝ b w.fst + γ * ‖C - A.adjoint w.fst - w.snd‖ +
          α * Metric.infDist w.snd (ProperCone.psdCone n : Set _)) := by
  intro hInd hPen VInd VPen
  have hVInd_sub : VInd ⊆ VPen := fun w ⟨hle, heq⟩ ↦ by
    dsimp only [VPen, hPen]; refine ⟨?_, heq⟩; dsimp only [hInd] at hle
    rw [dualPenalizedObj_eq] at hle; have hwZ := add_indicator_le_coe_mem _ hle
    rw [MonotoneOperator.indicatorEReal_of_mem hwZ] at hle
    rwa [dualPenalizedObj_eq, exactPenalty_of_mem_psdCone ρ hwZ, EReal.coe_zero]
  rcases VPen.eq_empty_or_nonempty with hEmp | ⟨w₀, hw₀_le, hw₀_eq⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      fun w hw ↦ absurd (hEmp ▸ hVInd_sub hw) (Set.notMem_empty w),
      fun w hw ↦ absurd (hEmp ▸ hw) (Set.notMem_empty w),
      fun w hw ↦ absurd (hEmp ▸ hw) (Set.notMem_empty w),
      fun w hw ↦ absurd (hEmp ▸ hVInd_sub hw) (Set.notMem_empty w)⟩
  · have hwbar_sol : wbar ∈ dualPenalizedSolSet A b C hPen :=
      (dualPenalized_exactPenalty_eq hsd hSC.1 hXρ).2.symm ▸ hSC.2.1
    have hw₀_aff : A.adjoint w₀.fst + w₀.snd = C := by rw [← hw₀_eq]; exact add_sub_cancel _ _
    have hwbar_mem : wbar ∈ VPen :=
      ⟨((mem_dualPenalizedSolSet_iff.mp hwbar_sol).2.2 w₀ hw₀_aff).trans hw₀_le,
        sub_eq_of_eq_add' hSC.2.1.2.symm⟩
    have hVPen_eq : VPen = {w : WithLp 2 (F × Matrix.SymmFrobenius n) |
        dualPenalizedObj b hPen w ≤ (β : EReal) ∧ A.adjoint w.fst + w.snd = C} := by
      ext w; simp only [VPen, Set.mem_ofPred_eq, and_congr_right_iff]
      exact fun _ ↦ ⟨fun h ↦ by rw [← h, add_sub_cancel], fun h ↦ sub_eq_of_eq_add' h.symm⟩
    have hVPen_comp : IsCompact VPen := hVPen_eq ▸
      isCompact_dualPenalizedSublevel_exactPenalty_of_isCompact_dualSolSet
        hsd hSC.1 hXρ ⟨wbar, hSC.2.1⟩ hcomp β
    obtain ⟨κ, hκ, γ, hγ, α, hα, hInd_all, hPen_all, hConic_all⟩ :=
      dual_growth_and_errorBound_compact hsd hSC hXρ hVPen_comp hwbar_mem hSC.2.1
    exact ⟨κ, hκ, γ, hγ, α, hα, fun w hw ↦ hInd_all w (hVInd_sub hw), hPen_all, hConic_all,
      fun w hw ↦ hConic_all w (hVInd_sub hw)⟩

/-- **Erratum 2 counterexample (`theorem:growth-error-bound-dual`)**: the `Fin 1` SDP with
`A = id`, `b = E₁`, `C = E₁` (`E₁ = symmSingle 0 0`) satisfies surjectivity, both Slater conditions,
strong duality (`p★ = d★ = 1`), strict complementarity at `(E₁, (E₁, 0))`, and compact singleton
dual optimal set `Ω_D = {(E₁, 0)}`, yet for both the indicator and exact penalty (`ρ = 2 > tr(E₁)`),
the literal printed sublevel set `{w | f_D(w) ≤ 0 ∧ C + w.snd = A*(w.fst)}` contains `(2E₁, E₁)`
(violating dual affine feasibility `A*(y) + Z = C` and `f_D(w) + d★ ≥ 0`), is unbounded, and
violates both `eq:error-specific-dual` and `eq:error-bound-conic-dual`. -/
theorem theorem2_printed_sublevel_counterexample :
    let F := Matrix.SymmFrobenius (Fin 1)
    let A : Matrix.SymmFrobenius (Fin 1) →L[ℝ] F := ContinuousLinearMap.id ℝ F
    let E1 : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.symmSingle 0 0
    let b : F := E1
    let C : Matrix.SymmFrobenius (Fin 1) := E1
    let wstar : WithLp 2 (F × Matrix.SymmFrobenius (Fin 1)) := WithLp.toLp 2 (E1, 0)
    let wBad : WithLp 2 (F × Matrix.SymmFrobenius (Fin 1)) := WithLp.toLp 2 ((2 : ℝ) • E1, E1)
    let hInd := MonotoneOperator.indicatorEReal (ProperCone.psdCone (Fin 1) : Set _)
    let hPen : Matrix.SymmFrobenius (Fin 1) → EReal := fun Z ↦ (exactPenalty 2 Z : EReal)
    let VPrintInd := {w : WithLp 2 (F × Matrix.SymmFrobenius (Fin 1)) |
      dualPenalizedObj b hInd w ≤ (0 : EReal) ∧ C + w.snd = A.adjoint w.fst}
    let VPrintPen := {w : WithLp 2 (F × Matrix.SymmFrobenius (Fin 1)) |
      dualPenalizedObj b hPen w ≤ (0 : EReal) ∧ C + w.snd = A.adjoint w.fst}
    Function.Surjective A ∧ (ProperCone.psdCone (Fin 1)).HasPrimalSlater A b ∧
      (ProperCone.psdCone (Fin 1)).HasDualSlater A C ∧ sdpStrongDuality A b C ∧
      (ProperCone.psdCone (Fin 1)).primalOptVal A b C = (1 : EReal) ∧
      (ProperCone.psdCone (Fin 1)).dualOptVal A b C = (1 : EReal) ∧
      IsDualStrictComplementarityTuple A b C E1 wstar ∧
      IsStrictComplementarityTuple A b C E1 wstar ∧ dualSolSet A b C = {wstar} ∧
      E1.toMatrix.trace < 2 ∧ wBad ∈ VPrintInd ∧ wBad ∈ VPrintPen ∧
      A.adjoint wBad.fst + wBad.snd ≠ C ∧
      dualPenalizedObj b hInd wBad < -(ProperCone.psdCone (Fin 1)).dualOptVal A b C ∧
      dualPenalizedObj b hPen wBad < -(ProperCone.psdCone (Fin 1)).dualOptVal A b C ∧
      ¬ Bornology.IsBounded VPrintInd ∧ ¬ Bornology.IsBounded VPrintPen ∧
      (∀ κ > 0, ∀ γ > 0, ∀ α > 0, ∃ w ∈ VPrintInd,
        dualPenalizedObj b hInd w + ((γ * ‖C - A.adjoint w.fst - w.snd‖ : ℝ) : EReal) <
          -(ProperCone.psdCone (Fin 1)).dualOptVal A b C +
            ((κ * Metric.infDist w (dualSolSet A b C) ^ 2 : ℝ) : EReal) ∧
        inner ℝ b wstar.fst - inner ℝ b w.fst + γ * ‖C - A.adjoint w.fst - w.snd‖ +
          α * Metric.infDist w.snd (ProperCone.psdCone (Fin 1) : Set _) <
          κ * Metric.infDist w (dualSolSet A b C) ^ 2) := by
  intro F A E1 b C wstar wBad hInd hPen VPrintInd VPrintPen
  have hE1_toMat : E1.toMatrix = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [E1]
  have hE1_pd : E1.toMatrix.PosDef := hE1_toMat ▸ Matrix.PosDef.one
  have hE1_psd : E1 ∈ ProperCone.psdCone (Fin 1) :=
    ProperCone.mem_psdCone_iff.mpr hE1_pd.posSemidef
  have hE1_inner : inner ℝ E1 E1 = 1 := by
    rw [show E1 = Matrix.SymmFrobenius.symmSingle 0 0 from rfl,
      Matrix.SymmFrobenius.inner_symmSingle_self_left, hE1_toMat]; rfl
  have hE1_norm : ‖E1‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [← real_inner_self_eq_norm_sq, hE1_inner, one_pow])
  have hE1_tr : E1.toMatrix.trace = 1 := by
    rw [hE1_toMat, Matrix.trace_one, Fintype.card_fin]; simp
  have hAdj : ∀ y : F, A.adjoint y = y := fun y ↦
    ext_inner_left ℝ fun X ↦ by rw [ContinuousLinearMap.adjoint_inner_right]; rfl
  have hP_sl : (ProperCone.psdCone (Fin 1)).HasPrimalSlater A b :=
    ProperCone.hasPrimalSlater_psdCone_iff.mpr ⟨E1, hE1_pd, rfl⟩
  have hD_sl : (ProperCone.psdCone (Fin 1)).HasDualSlater A C :=
    ProperCone.hasDualSlater_psdCone_iff.mpr ⟨0, by simpa [hAdj] using hE1_pd⟩
  have hsd : sdpStrongDuality A b C :=
    (ProperCone.HasDualSlater.dualOptVal_eq_primalOptVal hD_sl).symm
  have hkkt := (ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff (A := A) (b := b)
    (C := C) (X := E1) (y := E1)).mpr ⟨hE1_pd.posSemidef, rfl,
      by rw [hAdj, sub_self, map_zero]; exact Matrix.PosSemidef.zero,
      by rw [hAdj, sub_self, map_zero, Matrix.mul_zero]⟩
  have hp_val : (ProperCone.psdCone (Fin 1)).primalOptVal A b C = (1 : EReal) := by
    rw [(ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hkkt.1).2,
      show inner ℝ C E1 = 1 from hE1_inner]; rfl
  have hd_val : (ProperCone.psdCone (Fin 1)).dualOptVal A b C = (1 : EReal) := by
    rw [(ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hkkt.2.1).2,
      show inner ℝ b E1 = 1 from hE1_inner]; rfl
  have hSC_alg : IsStrictComplementarityTuple A b C E1 wstar :=
    ⟨hkkt.1, ⟨hkkt.2.1, by simp [wstar, hAdj, C]⟩, by simpa [wstar] using hE1_pd⟩
  have hSC_dual : IsDualStrictComplementarityTuple A b C E1 wstar :=
    (isDualStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd).mpr hSC_alg
  have hDualSol : dualSolSet A b C = {wstar} := by
    ext w; rw [mem_dualSolSet_iff_val, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, heq, hval⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have h1 := EReal.coe_injective (hval.symm.trans hd_val)
      rw [show b = Matrix.SymmFrobenius.symmSingle 0 0 from rfl,
        Matrix.SymmFrobenius.inner_symmSingle_self_left] at h1
      have hfst : w.fst = E1 := by
        apply Matrix.SymmFrobenius.toMatrix_injective; ext i j
        rw [Fin.eq_zero i, Fin.eq_zero j, h1, hE1_toMat, Matrix.one_apply_eq]
      rw [hfst, hAdj] at heq
      exact WithLp.ofLp_injective 2 (Prod.ext hfst (add_left_cancel (heq.trans (add_zero C).symm)))
    · subst hw; refine ⟨(ProperCone.psdCone (Fin 1)).zero_mem, by simp [wstar, hAdj, C], ?_⟩
      rw [hd_val]; change (1 : EReal) = (inner ℝ E1 E1 : EReal); rw [hE1_inner]; rfl
  have hBad_fst : wBad.fst = (2 : ℝ) • E1 := rfl
  have hBad_snd : wBad.snd = E1 := rfl
  have hBad_Ind : wBad ∈ VPrintInd := ⟨by
    dsimp only [hInd]
    rw [dualPenalizedObj_eq, hBad_snd, MonotoneOperator.indicatorEReal_of_mem hE1_psd, add_zero,
      hBad_fst, inner_neg_left, inner_smul_right, show inner ℝ b E1 = 1 from hE1_inner]
    exact EReal.coe_le_coe_iff.mpr (by norm_num), by
    change C + E1 = A.adjoint ((2 : ℝ) • E1)
    rw [hAdj]; change E1 + E1 = (2 : ℝ) • E1; rw [two_smul]⟩
  have hVPrintInd_sub : VPrintInd ⊆ VPrintPen := fun w ⟨hle, heq⟩ ↦ by
    dsimp only [VPrintPen, hPen]; refine ⟨?_, heq⟩; dsimp only [hInd] at hle
    rw [dualPenalizedObj_eq] at hle
    have hwZ := add_indicator_le_coe_mem _ hle
    rw [MonotoneOperator.indicatorEReal_of_mem hwZ] at hle
    rwa [dualPenalizedObj_eq, exactPenalty_of_mem_psdCone 2 hwZ, EReal.coe_zero]
  have hBad_infeas : A.adjoint wBad.fst + wBad.snd ≠ C := fun h ↦ by
    rw [hAdj] at h
    have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 1) ↦ M.toMatrix 0 0) h
    simp [wBad, C, E1, map_add, map_smul] at h00
  have hBad_obj : (inner ℝ (-b) wBad.fst : EReal) < -(1 : EReal) := by
    rw [hBad_fst, inner_neg_left, inner_smul_right, show inner ℝ b E1 = 1 from hE1_inner,
      ← EReal.coe_one, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; norm_num
  have hBad_val_Ind :
      dualPenalizedObj b hInd wBad < -(ProperCone.psdCone (Fin 1)).dualOptVal A b C := by
    dsimp only [hInd]
    rwa [dualPenalizedObj_eq, hBad_snd, MonotoneOperator.indicatorEReal_of_mem hE1_psd, add_zero,
      hd_val]
  have hBad_val_Pen :
      dualPenalizedObj b hPen wBad < -(ProperCone.psdCone (Fin 1)).dualOptVal A b C := by
    dsimp only [hPen]
    rwa [dualPenalizedObj_eq, hBad_snd, exactPenalty_of_mem_psdCone 2 hE1_psd, EReal.coe_zero,
      add_zero, hd_val]
  have hray_Ind : ∀ t : ℝ, 1 ≤ t → WithLp.toLp 2 (t • E1, (t - 1) • E1) ∈ VPrintInd := fun t ht ↦ by
    have hZ := (ProperCone.psdCone (Fin 1)).smul_mem hE1_psd (sub_nonneg.mpr ht)
    dsimp only [VPrintInd, hInd]; refine ⟨?_, ?_⟩
    · rw [dualPenalizedObj_eq, show (WithLp.toLp 2 (t • E1, (t - 1) • E1)).snd = (t - 1) • E1
        from rfl, MonotoneOperator.indicatorEReal_of_mem hZ, add_zero,
        show (WithLp.toLp 2 (t • E1, (t - 1) • E1)).fst = t • E1 from rfl,
        inner_neg_left, inner_smul_right, show inner ℝ b E1 = 1 from hE1_inner, mul_one]
      exact EReal.coe_nonpos.mpr (by linarith)
    · change C + (t - 1) • E1 = A.adjoint (t • E1)
      rw [hAdj]; change E1 + (t - 1) • E1 = t • E1; module
  have hnot_bdd_Ind : ¬ Bornology.IsBounded VPrintInd := fun hbdd ↦ by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
    let t : ℝ := max R 0 + 2
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith [le_max_right R 0]
    have hnorm := hR _ (hray_Ind t (by dsimp only [t]; linarith [le_max_right R 0]))
    have hsq : t ^ 2 ≤ ‖WithLp.toLp 2 (t • E1, (t - 1) • E1)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; change t ^ 2 ≤ ‖t • E1‖ ^ 2 + ‖(t - 1) • E1‖ ^ 2
      rw [norm_smul, Real.norm_of_nonneg ht0, hE1_norm, mul_one]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have := (sq_le_sq₀ ht0 (norm_nonneg _)).mp hsq; linarith [le_max_left R 0]
  have hfail : ∀ κ > 0, ∀ γ > 0, ∀ α > 0, ∃ w ∈ VPrintInd,
      dualPenalizedObj b hInd w + ((γ * ‖C - A.adjoint w.fst - w.snd‖ : ℝ) : EReal) <
        -(ProperCone.psdCone (Fin 1)).dualOptVal A b C +
          ((κ * Metric.infDist w (dualSolSet A b C) ^ 2 : ℝ) : EReal) ∧
      inner ℝ b wstar.fst - inner ℝ b w.fst + γ * ‖C - A.adjoint w.fst - w.snd‖ +
        α * Metric.infDist w.snd (ProperCone.psdCone (Fin 1) : Set _) <
        κ * Metric.infDist w (dualSolSet A b C) ^ 2 := by
    intro κ hκ γ hγ α _
    let s : ℝ := max 1 ((2 * γ + 1) / (2 * κ))
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let t : ℝ := s + 1
    let w : WithLp 2 (F × Matrix.SymmFrobenius (Fin 1)) := WithLp.toLp 2 (t • E1, (t - 1) • E1)
    have hwZ : w.snd ∈ ProperCone.psdCone (Fin 1) :=
      (ProperCone.psdCone (Fin 1)).smul_mem hE1_psd (by dsimp only [t]; linarith)
    have hres : ‖C - A.adjoint w.fst - w.snd‖ = 2 * s := by
      have heq : C - A.adjoint w.fst - w.snd = (-(2 * s)) • E1 := by
        rw [show w.fst = t • E1 from rfl, show w.snd = (t - 1) • E1 from rfl, hAdj]
        change E1 - t • E1 - (t - 1) • E1 = (-(2 * s)) • E1; dsimp only [t]; module
      rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hE1_norm, mul_one]
    have hdist_sq : Metric.infDist w (dualSolSet A b C) ^ 2 = 2 * s ^ 2 := by
      rw [hDualSol, Metric.infDist_singleton, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
      have h1 : w.fst - wstar.fst = s • E1 := by change t • E1 - E1 = s • E1; dsimp only [t]; module
      have h2 : w.snd - wstar.snd = s • E1 := by
        change (t - 1) • E1 - 0 = s • E1; dsimp only [t]; module
      change ‖w.fst - wstar.fst‖ ^ 2 + ‖w.snd - wstar.snd‖ ^ 2 = 2 * s ^ 2
      rw [h1, h2, norm_smul, Real.norm_of_nonneg hs_pos.le, hE1_norm, mul_one]; ring
    have hbw : inner ℝ b w.fst = t := by
      rw [show w.fst = t • E1 from rfl, real_inner_smul_right,
        show inner ℝ b E1 = 1 from hE1_inner, mul_one]
    have hineq : (2 * γ - 1) * s < κ * (2 * s ^ 2) := by
      have hmul : 2 * γ + 1 ≤ 2 * κ * s := (div_le_iff₀' (by positivity)).mp (le_max_right _ _)
      nlinarith
    have hobj : dualPenalizedObj b hInd w = (-t : EReal) := by
      dsimp only [hInd]
      rw [dualPenalizedObj_eq, MonotoneOperator.indicatorEReal_of_mem hwZ, add_zero, inner_neg_left,
        hbw]; rfl
    refine ⟨w, hray_Ind t (by dsimp only [t]; linarith), ?_, ?_⟩
    · rw [hobj, hd_val, hres, hdist_sq, ← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_neg,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp only [t]; linarith
    · rw [show inner ℝ b wstar.fst = 1 from hE1_inner, hbw, hres,
        Metric.infDist_zero_of_mem hwZ, hdist_sq, mul_zero, add_zero]; dsimp only [t]; linarith
  exact ⟨fun y ↦ ⟨y, rfl⟩, hP_sl, hD_sl, hsd, hp_val, hd_val, hSC_dual, hSC_alg, hDualSol,
    by rw [hE1_tr]; norm_num, hBad_Ind, hVPrintInd_sub hBad_Ind, hBad_infeas, hBad_val_Ind,
    hBad_val_Pen, hnot_bdd_Ind, fun hbdd ↦ hnot_bdd_Ind (hbdd.subset hVPrintInd_sub), hfail⟩

end DualErrorBound

/-! ### Affine-Feasible Quadratic Growth (`remark:contributions`, `eq:QG-conic-programs`) -/

section RemarkContributions

/-- **Affine-feasible primal quadratic growth (`remark:contributions`,
`eq:QG-conic-programs-primal`)**: specialization of `primal_growth_and_errorBound_compact` to
points in `U ∩ {X | A X = b}`. -/
theorem primalPenalized_qg_affineFeas {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C Xbar Xstar : Matrix.SymmFrobenius n} {wbar : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hSC : IsDualStrictComplementarityTuple A b C Xbar wbar)
    (hwρ : wbar.snd.toMatrix.trace < ρ) {U : Set (Matrix.SymmFrobenius n)} (hU : IsCompact U)
    (hXstarU : Xstar ∈ U) (hXstar : Xstar ∈ primalSolSet A b C) :
    let gInd := MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)
    let gPen : Matrix.SymmFrobenius n → EReal := fun Y ↦ (exactPenalty ρ Y : EReal)
    ∃ κ > 0,
      (∀ X ∈ U ∩ {X : Matrix.SymmFrobenius n | A X = b}, (ProperCone.psdCone n).primalOptVal A b C +
          ((κ * Metric.infDist X (primalSolSet A b C) ^ 2 : ℝ) : EReal) ≤
        primalPenalizedObj C gInd X) ∧
      (∀ X ∈ U ∩ {X : Matrix.SymmFrobenius n | A X = b}, (ProperCone.psdCone n).primalOptVal A b C +
          ((κ * Metric.infDist X (primalSolSet A b C) ^ 2 : ℝ) : EReal) ≤
        primalPenalizedObj C gPen X) ∧
      (∀ X ∈ U ∩ {X : Matrix.SymmFrobenius n | A X = b},
        inner ℝ C Xstar + κ * Metric.infDist X (primalSolSet A b C) ^ 2 ≤
          inner ℝ C X + exactPenalty ρ X) := by
  intro gInd gPen
  obtain ⟨κ, hκ, γ, _, α, _, hInd_all, hPen_all, _⟩ :=
    primal_growth_and_errorBound_compact hsd hSC hwρ hU hXstarU hXstar
  refine ⟨κ, hκ, fun X ⟨hXU, hAX⟩ ↦ ?_, fun X ⟨hXU, hAX⟩ ↦ ?_, fun X ⟨hXU, hAX⟩ ↦ ?_⟩
  · have h := hInd_all X hXU; dsimp only [gInd]
    rwa [hAX, sub_self, norm_zero, mul_zero, EReal.coe_zero, add_zero] at h
  · have h := hPen_all X hXU; dsimp only [gPen]
    rwa [hAX, sub_self, norm_zero, mul_zero, EReal.coe_zero, add_zero] at h
  · have h := hPen_all X hXU
    rwa [(mem_primalSolSet_iff_val.mp hXstar).2.2, primalPenalizedObj_eq, hAX, sub_self, norm_zero,
      mul_zero, EReal.coe_zero, add_zero, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h

/-- **Affine-feasible dual quadratic growth (`remark:contributions`,
`eq:QG-conic-programs-dual`)**: specialization of `dual_growth_and_errorBound_compact` to points
in `V ∩ {(y, Z) | A*(y) + Z = C}`. -/
theorem dualPenalized_qg_affineFeas {n F : Type*} [Fintype n] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : Matrix.SymmFrobenius n →L[ℝ] F} {b : F}
    {C Xbar : Matrix.SymmFrobenius n} {wbar wstar : WithLp 2 (F × Matrix.SymmFrobenius n)} {ρ : ℝ}
    (hsd : sdpStrongDuality A b C) (hSC : IsDualStrictComplementarityTuple A b C Xbar wbar)
    (hXρ : Xbar.toMatrix.trace < ρ) {V : Set (WithLp 2 (F × Matrix.SymmFrobenius n))}
    (hV : IsCompact V) (hwstarV : wstar ∈ V) (hwstar : wstar ∈ dualSolSet A b C) :
    let hInd := MonotoneOperator.indicatorEReal (ProperCone.psdCone n : Set _)
    let hPen : Matrix.SymmFrobenius n → EReal := fun Z ↦ (exactPenalty ρ Z : EReal)
    ∃ κ > 0,
      (∀ w ∈ V ∩ {w : WithLp 2 (F × Matrix.SymmFrobenius n) | A.adjoint w.fst + w.snd = C},
        -(ProperCone.psdCone n).dualOptVal A b C +
            ((κ * Metric.infDist w (dualSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          dualPenalizedObj b hInd w) ∧
      (∀ w ∈ V ∩ {w : WithLp 2 (F × Matrix.SymmFrobenius n) | A.adjoint w.fst + w.snd = C},
        -(ProperCone.psdCone n).dualOptVal A b C +
            ((κ * Metric.infDist w (dualSolSet A b C) ^ 2 : ℝ) : EReal) ≤
          dualPenalizedObj b hPen w) ∧
      (∀ w ∈ V ∩ {w : WithLp 2 (F × Matrix.SymmFrobenius n) | A.adjoint w.fst + w.snd = C},
        -inner ℝ b wstar.fst + κ * Metric.infDist w (dualSolSet A b C) ^ 2 ≤
          inner ℝ (-b) w.fst + exactPenalty ρ w.snd) := by
  intro hInd hPen
  obtain ⟨κ, hκ, γ, _, α, _, hInd_all, hPen_all, _⟩ :=
    dual_growth_and_errorBound_compact hsd hSC hXρ hV hwstarV hwstar
  refine ⟨κ, hκ, fun w ⟨hwV, heq⟩ ↦ ?_, fun w ⟨hwV, heq⟩ ↦ ?_, fun w ⟨hwV, heq⟩ ↦ ?_⟩
  · have hz : C - A.adjoint w.fst - w.snd = 0 := by rw [← heq]; abel
    have h := hInd_all w hwV; dsimp only [hInd]
    rwa [hz, norm_zero, mul_zero, EReal.coe_zero, add_zero] at h
  · have hz : C - A.adjoint w.fst - w.snd = 0 := by rw [← heq]; abel
    have h := hPen_all w hwV; dsimp only [hPen]
    rwa [hz, norm_zero, mul_zero, EReal.coe_zero, add_zero] at h
  · have hz : C - A.adjoint w.fst - w.snd = 0 := by rw [← heq]; abel
    have h := hPen_all w hwV
    rwa [(mem_dualSolSet_iff_val.mp hwstar).2.2, dualPenalizedObj_eq, hz, norm_zero, mul_zero,
      EReal.coe_zero, add_zero, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h

end RemarkContributions

/-! ### Non-Sharp `2 × 2` SDP Example (`Example D.1`, `main-SDP.tex:1296-1350`) -/

section ExampleTwo

/-- Cost matrix `C = [[1, -1], [-1, 1]]` of `Example D.1` (`main-SDP.tex:1300`). -/
noncomputable def ex2C : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.outerSelf !₂[1, -1]

/-- Linear operator `A(X) = (X_{00}, X_{11})` of `Example D.1` (`main-SDP.tex:1303-1308`). -/
noncomputable def ex2A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  symmCoordOp ![Matrix.SymmFrobenius.symmSingle 0 0, Matrix.SymmFrobenius.symmSingle 1 1]

/-- Right-hand side vector `b = (1, 1)` of `Example D.1` (`main-SDP.tex:1309-1311`). -/
def ex2b : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]

/-- Unique primal optimal solution `X★ = [[1, 1], [1, 1]]` of `Example D.1`. -/
noncomputable def ex2XStar : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.outerSelf !₂[1, 1]

/-- Unique dual optimal solution `w★ = (0, C)` of `Example D.1`. -/
noncomputable def ex2WStar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × Matrix.SymmFrobenius (Fin 2)) :=
  WithLp.toLp 2 (0, ex2C)

/-- Dual exact-penalty objective `f(y) = -⟨b, y⟩ + ρ max(0, λ_max(A*(y) - C))` of `Example D.1`
(`main-SDP.tex:1330`), expressed via `exactPenalty ρ (ex2C - ex2A.adjoint y)`. -/
noncomputable def ex2ExactPenaltyObj (ρ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -inner ℝ ex2b y + exactPenalty ρ (ex2C - ex2A.adjoint y)

/-- Boundary curve `y(t) = (t, t / (t - 1))` (`t ∈ [0, 1)`) where `λ_max(A*(y) - C) = 0` and
sharp growth fails (`main-SDP.tex:1334-1347`). -/
noncomputable def ex2SharpRay (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[t, t / (t - 1)]

private lemma quadForm_finTwo (M : Matrix.SymmFrobenius (Fin 2)) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (M.toMatrix *ᵥ x) =
      M.toMatrix 0 0 * x 0 ^ 2 + 2 * M.toMatrix 0 1 * (x 0 * x 1) +
        M.toMatrix 1 1 * x 1 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, M.toMatrix_apply_comm 1 0]; ring

private lemma ex2_diff_entries (y : EuclideanSpace ℝ (Fin 2)) :
    (ex2C - ex2A.adjoint y).toMatrix 0 0 = 1 - y.ofLp 0 ∧
      (ex2C - ex2A.adjoint y).toMatrix 0 1 = -1 ∧
      (ex2C - ex2A.adjoint y).toMatrix 1 1 = 1 - y.ofLp 1 := by
  have hadj : ex2A.adjoint y = y.ofLp 0 • Matrix.SymmFrobenius.symmSingle 0 0 +
      y.ofLp 1 • Matrix.SymmFrobenius.symmSingle 1 1 := by
    rw [ex2A, adjoint_symmCoordOp_apply, Fin.sum_univ_two]; rfl
  refine ⟨?_, ?_, ?_⟩ <;> simp [map_sub, Matrix.sub_apply, ex2C, hadj, map_add, map_smul,
    Matrix.SymmFrobenius.toMatrix_symmSingle_apply]

private lemma inner_ex2b (y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ ex2b y = y.ofLp 0 + y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [ex2b, RCLike.inner_apply, conj_trivial]

private lemma inner_ex2C (X : Matrix.SymmFrobenius (Fin 2)) :
    inner ℝ ex2C X = X.toMatrix 0 0 - 2 * X.toMatrix 0 1 + X.toMatrix 1 1 := by
  rw [ex2C, Matrix.SymmFrobenius.inner_outerSelf_left, quadForm_finTwo]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

private lemma pos_rank_of_toMatrix_zero_zero_eq_one (M : Matrix.SymmFrobenius (Fin 2))
    (h00 : M.toMatrix 0 0 = 1) : 0 < M.toMatrix.rank := by
  by_contra h0; push Not at h0
  have hbot : LinearMap.range M.toMatrix.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
  have hv : M.toMatrix.mulVecLin (Pi.single 0 1) = 0 :=
    (Submodule.mem_bot ℝ).mp (hbot ▸ LinearMap.mem_range_self _ _)
  have hEntry := congrFun hv 0; simp [Matrix.mulVec_single, h00] at hEntry

/-- **Verification of `Example D.1` SDP data**: surjectivity of `ex2A`, primal and dual Slater
conditions, strong duality (`p★ = d★ = 0`), unique primal and dual optimal solutions
`Ω_P = {ex2XStar}` and `Ω_D = {ex2WStar}`, strict complementarity, `rank(X★) + rank(C) = 2`,
and `tr(X★) = tr(C) = 2`. -/
theorem ex2_slater_strongDuality_uniqueSol_sc :
    Function.Surjective ex2A ∧ (ProperCone.psdCone (Fin 2)).HasPrimalSlater ex2A ex2b ∧
      (ProperCone.psdCone (Fin 2)).HasDualSlater ex2A ex2C ∧ sdpStrongDuality ex2A ex2b ex2C ∧
      (ProperCone.psdCone (Fin 2)).primalOptVal ex2A ex2b ex2C = (0 : EReal) ∧
      (ProperCone.psdCone (Fin 2)).dualOptVal ex2A ex2b ex2C = (0 : EReal) ∧
      primalSolSet ex2A ex2b ex2C = {ex2XStar} ∧ dualSolSet ex2A ex2b ex2C = {ex2WStar} ∧
      IsStrictComplementarityTuple ex2A ex2b ex2C ex2XStar ex2WStar ∧
      IsDualStrictComplementarityTuple ex2A ex2b ex2C ex2XStar ex2WStar ∧
      ex2XStar.toMatrix.rank = 1 ∧ ex2C.toMatrix.rank = 1 ∧
      ex2XStar.toMatrix.rank + ex2C.toMatrix.rank = 2 ∧
      ex2XStar.toMatrix.trace = 2 ∧ ex2C.toMatrix.trace = 2 := by
  have hSurj : Function.Surjective ex2A := fun y ↦
    ⟨y.ofLp 0 • Matrix.SymmFrobenius.symmSingle 0 0 +
      y.ofLp 1 • Matrix.SymmFrobenius.symmSingle 1 1, by
      ext i; simp only [ex2A, symmCoordOp_apply]
      fin_cases i <;> simp [map_add, map_smul, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]⟩
  have hP_sl : (ProperCone.psdCone (Fin 2)).HasPrimalSlater ex2A ex2b := by
    let Xsl := Matrix.SymmFrobenius.symmSingle (n := Fin 2) 0 0 +
      Matrix.SymmFrobenius.symmSingle 1 1
    have hXsl_mat : Xsl.toMatrix = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Xsl, map_add, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    exact ProperCone.hasPrimalSlater_psdCone_iff.mpr ⟨Xsl, hXsl_mat ▸ Matrix.PosDef.one, by
      ext i; simp only [ex2A, symmCoordOp_apply]
      fin_cases i <;> simp [Xsl, ex2b, map_add, Matrix.SymmFrobenius.toMatrix_symmSingle_apply]⟩
  have hD_sl : (ProperCone.psdCone (Fin 2)).HasDualSlater ex2A ex2C := by
    let ysl : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
    refine ProperCone.hasDualSlater_psdCone_iff.mpr ⟨ysl, Matrix.PosDef.of_dotProduct_mulVec_pos
      (ex2C - ex2A.adjoint ysl).isHermitian_toMatrix fun x hx ↦ ?_⟩
    obtain ⟨h00, h01, h11⟩ := ex2_diff_entries ysl
    have hysl0 : ysl.ofLp 0 = -1 := by simp [ysl]
    have hysl1 : ysl.ofLp 1 = -1 := by simp [ysl]
    rw [star_trivial, quadForm_finTwo, h00, h01, h11, hysl0, hysl1]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [hx0, h1])
      nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
    · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
  have hsd : sdpStrongDuality ex2A ex2b ex2C :=
    (ProperCone.HasDualSlater.dualOptVal_eq_primalOptVal hD_sl).symm
  have hC_psd : ex2C ∈ ProperCone.psdCone (Fin 2) := ProperCone.outerSelf_mem_psdCone _
  have hXstar_psd : ex2XStar ∈ ProperCone.psdCone (Fin 2) := ProperCone.outerSelf_mem_psdCone _
  have hXstar00 : ex2XStar.toMatrix 0 0 = 1 := by simp [ex2XStar]
  have hXstar11 : ex2XStar.toMatrix 1 1 = 1 := by simp [ex2XStar]
  have hAXstar : ex2A ex2XStar = ex2b := by
    ext i; simp only [ex2A, symmCoordOp_apply]
    fin_cases i <;>
      simp [ex2b, Matrix.SymmFrobenius.inner_symmSingle_self_left, hXstar00, hXstar11]
  have hXC_inner : inner ℝ ex2XStar ex2C = 0 := by
    rw [real_inner_comm, inner_ex2C]; simp [ex2XStar]; norm_num
  have hC0 : ex2C - ex2A.adjoint 0 ∈ ProperCone.psdCone (Fin 2) := by
    simpa [map_zero, sub_zero] using hC_psd
  have hkkt := (ProperCone.psdCone_isPrimalOptimal_and_isDualOptimal_and_eq_iff (A := ex2A)
    (b := ex2b) (C := ex2C) (X := ex2XStar) (y := 0)).mpr ⟨hXstar_psd, hAXstar, hC0,
      (ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hXstar_psd hC0).mp (by
        simpa [map_zero, sub_zero] using hXC_inner)⟩
  have hp_val : (ProperCone.psdCone (Fin 2)).primalOptVal ex2A ex2b ex2C = (0 : EReal) := by
    rw [(ProperCone.isPrimalOptimal_iff_primalOptVal_eq.mp hkkt.1).2, real_inner_comm,
      hXC_inner]; rfl
  have hd_val : (ProperCone.psdCone (Fin 2)).dualOptVal ex2A ex2b ex2C = (0 : EReal) := by
    rw [(ProperCone.isDualOptimal_iff_dualOptVal_eq.mp hkkt.2.1).2, inner_zero_right]; rfl
  have hP_sol : primalSolSet ex2A ex2b ex2C = {ex2XStar} := by
    ext X; rw [mem_primalSolSet_iff_val, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hAX, hval⟩ ↦ ?_, fun hX ↦ ?_⟩
    · have h0 := EReal.coe_injective (hval.symm.trans hp_val)
      have h00 : X.toMatrix 0 0 = 1 := by
        simpa [ex2A, symmCoordOp_apply, ex2b] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hAX
      have h11 : X.toMatrix 1 1 = 1 := by
        simpa [ex2A, symmCoordOp_apply, ex2b] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hAX
      rw [inner_ex2C, h00, h11] at h0
      have h01 : X.toMatrix 0 1 = 1 := by linarith
      have h10 : X.toMatrix 1 0 = 1 := (X.toMatrix_apply_comm 1 0).trans h01
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, ex2XStar]
    · subst hX; exact ⟨hXstar_psd, hAXstar, by rw [hp_val, real_inner_comm, hXC_inner]; rfl⟩
  have hD_sol : dualSolSet ex2A ex2b ex2C = {ex2WStar} := by
    ext w; rw [mem_dualSolSet_iff_val, Set.mem_singleton_iff]
    refine ⟨fun ⟨hwZ, heq, hval⟩ ↦ ?_, fun hw ↦ ?_⟩
    · have hby := EReal.coe_injective (hval.symm.trans hd_val)
      rw [inner_ex2b] at hby
      have hy1 : w.fst.ofLp 1 = -w.fst.ofLp 0 := by linarith
      have hwZ_eq : w.snd = ex2C - ex2A.adjoint w.fst := (sub_eq_of_eq_add' heq.symm).symm
      obtain ⟨h00, h01, h11⟩ := ex2_diff_entries w.fst; rw [← hwZ_eq] at h00 h01 h11
      have hquad : ∀ x : Fin 2 → ℝ, 0 ≤ (1 - w.fst.ofLp 0) * x 0 ^ 2 - 2 * (x 0 * x 1) +
          (1 + w.fst.ofLp 0) * x 1 ^ 2 := fun x ↦ by
        have hq := (ProperCone.mem_psdCone_iff.mp hwZ).dotProduct_mulVec_nonneg x
        rw [star_trivial, quadForm_finTwo, h00, h01, h11, hy1] at hq; linarith
      have h_ge1 : 0 ≤ 1 + w.fst.ofLp 0 := by simpa using hquad ![0, 1]
      have hy0_zero : w.fst.ofLp 0 = 0 := by
        by_cases hneg : w.fst.ofLp 0 = -1
        · have hq := hquad ![1, 2]; rw [hneg] at hq; norm_num at hq
        · have hpos : 0 < 1 + w.fst.ofLp 0 := lt_of_le_of_ne h_ge1 (fun h ↦ hneg (by linarith))
          have hq := hquad ![1 + w.fst.ofLp 0, 1]; dsimp at hq
          rw [show (1 - w.fst.ofLp 0) * (1 + w.fst.ofLp 0) ^ 2 -
              2 * ((1 + w.fst.ofLp 0) * 1) + (1 + w.fst.ofLp 0) * 1 ^ 2 =
              -((1 + w.fst.ofLp 0) * w.fst.ofLp 0 ^ 2) by ring] at hq
          by_contra h0; have := mul_pos hpos (sq_pos_of_ne_zero h0); linarith
      have hfst0 : w.fst = 0 := by ext i; fin_cases i <;> simp [hy1, hy0_zero]
      exact WithLp.ofLp_injective 2 (Prod.ext hfst0 (by
        change w.snd = ex2C; rw [hwZ_eq, hfst0, map_zero, sub_zero]))
    · subst hw; exact ⟨hC_psd, by simp [ex2WStar], by rw [hd_val]; simp [ex2WStar]⟩
  have hsum_pd : (ex2XStar + ex2C).toMatrix.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (ex2XStar + ex2C).isHermitian_toMatrix fun x hx ↦ ?_
    have h00 : (ex2XStar + ex2C).toMatrix 0 0 = 2 := by simp [map_add, ex2XStar, ex2C]; norm_num
    have h01 : (ex2XStar + ex2C).toMatrix 0 1 = 0 := by simp [map_add, ex2XStar, ex2C]
    have h11 : (ex2XStar + ex2C).toMatrix 1 1 = 2 := by simp [map_add, ex2XStar, ex2C]; norm_num
    rw [star_trivial, quadForm_finTwo, h00, h01, h11]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [hx0, h1])
      nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0)]
    · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 1)]
  have hSC_alg : IsStrictComplementarityTuple ex2A ex2b ex2C ex2XStar ex2WStar :=
    ⟨hkkt.1, ⟨hkkt.2.1, by simp [ex2WStar]⟩, hsum_pd⟩
  have hrank_sum : ex2XStar.toMatrix.rank + ex2C.toMatrix.rank = 2 := by
    simpa only [Fintype.card_fin] using
      (posDef_add_iff_rank_add_rank_eq hXstar_psd hC_psd hXC_inner).mp hsum_pd
  have hrank_X := pos_rank_of_toMatrix_zero_zero_eq_one ex2XStar hXstar00
  have hrank_C := pos_rank_of_toMatrix_zero_zero_eq_one ex2C (by simp [ex2C])
  have htr_X : ex2XStar.toMatrix.trace = 2 := by
    rw [Matrix.trace, Fin.sum_univ_two]; simp [ex2XStar]; norm_num
  have htr_C : ex2C.toMatrix.trace = 2 := by
    rw [Matrix.trace, Fin.sum_univ_two]; simp [ex2C]; norm_num
  exact ⟨hSurj, hP_sl, hD_sl, hsd, hp_val, hd_val, hP_sol, hD_sol, hSC_alg,
    (isDualStrictComplementarityTuple_iff_isStrictComplementarityTuple hsd).mpr hSC_alg,
    by omega, by omega, hrank_sum, htr_X, htr_C⟩

private lemma ex2_dist_le (hD_sol : dualSolSet ex2A ex2b ex2C = {ex2WStar})
    (y : EuclideanSpace ℝ (Fin 2)) :
    Metric.infDist y ({0} : Set _) ^ 2 ≤
      Metric.infDist (WithLp.toLp 2 (y, ex2C - ex2A.adjoint y))
        (dualSolSet ex2A ex2b ex2C) ^ 2 := by
  rw [hD_sol, Metric.infDist_singleton, Metric.infDist_singleton, dist_eq_norm, dist_eq_norm,
    WithLp.prod_norm_sq_eq_of_L2]
  change ‖y - 0‖ ^ 2 ≤ ‖y - 0‖ ^ 2 + ‖(ex2C - ex2A.adjoint y) - ex2C‖ ^ 2
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **Quadratic growth on compact sets in `Example D.1`**: for any `ρ > 2` and any compact set
`U ⊆ ℝ²`, `ex2ExactPenaltyObj ρ` satisfies `κ * dist(y, {0})^2 ≤ ex2ExactPenaltyObj ρ y` on `U`
(with the matching inequality for the indicator dual objective). -/
theorem ex2ExactPenaltyObj_quadGrowth_compact {ρ : ℝ} (hρ : 2 < ρ)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsCompact U) :
    ∃ κ > 0,
      (∀ y ∈ U, κ * Metric.infDist y ({0} : Set _) ^ 2 ≤ ex2ExactPenaltyObj ρ y) ∧
      (∀ y ∈ U,
        ((κ * Metric.infDist y ({0} : Set _) ^ 2 : ℝ) : EReal) ≤
          (-inner ℝ ex2b y : EReal) +
            MonotoneOperator.indicatorEReal (ProperCone.psdCone (Fin 2) : Set _)
              (ex2C - ex2A.adjoint y)) := by
  rcases ex2_slater_strongDuality_uniqueSol_sc with
    ⟨_, _, _, hsd, _, hd_val, _, hD_sol, _, hSC, _, _, _, htrX, _⟩
  let φ : EuclideanSpace ℝ (Fin 2) →
      WithLp 2 (EuclideanSpace ℝ (Fin 2) × Matrix.SymmFrobenius (Fin 2)) :=
    fun y ↦ WithLp.toLp 2 (y, ex2C - ex2A.adjoint y)
  have hφ_cont : Continuous φ :=
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.prodMk (continuous_const.sub ex2A.adjoint.continuous))
  have hwstarV : ex2WStar ∈ φ '' (U ∪ {0}) := ⟨0, Set.mem_union_right U rfl, WithLp.ofLp_injective 2
    (Prod.ext rfl (by change ex2C - ex2A.adjoint 0 = ex2C; simp))⟩
  obtain ⟨κ, hκ, hInd_all, hPen_all, _⟩ := dualPenalized_qg_affineFeas hsd hSC
    (htrX.symm ▸ hρ) ((hU.union isCompact_singleton).image hφ_cont) hwstarV (hD_sol ▸ rfl)
  refine ⟨κ, hκ, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have h := hPen_all (φ y) ⟨⟨y, Set.mem_union_left _ hy, rfl⟩, add_sub_cancel _ _⟩
    rw [hd_val, neg_zero, zero_add, dualPenalizedObj_eq] at h
    change ((κ * Metric.infDist (φ y) (dualSolSet ex2A ex2b ex2C) ^ 2 : ℝ) : EReal) ≤
      (inner ℝ (-ex2b) y : EReal) + (exactPenalty ρ (ex2C - ex2A.adjoint y) : EReal) at h
    rw [inner_neg_left, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact (mul_le_mul_of_nonneg_left (ex2_dist_le hD_sol y) hκ.le).trans h
  · have h := hInd_all (φ y) ⟨⟨y, Set.mem_union_left _ hy, rfl⟩, add_sub_cancel _ _⟩
    rw [hd_val, neg_zero, zero_add, dualPenalizedObj_eq] at h
    change ((κ * Metric.infDist (φ y) (dualSolSet ex2A ex2b ex2C) ^ 2 : ℝ) : EReal) ≤
      (inner ℝ (-ex2b) y : EReal) + MonotoneOperator.indicatorEReal
        (ProperCone.psdCone (Fin 2) : Set _) (ex2C - ex2A.adjoint y) at h
    rw [inner_neg_left] at h
    exact (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (ex2_dist_le hD_sol y) hκ.le)).trans
      h

/-- **Quadratic growth on sublevel sets in `Example D.1`**: for any `ρ > 2` and any `β : ℝ`,
`ex2ExactPenaltyObj ρ` satisfies `κ * dist(y, {0})^2 ≤ ex2ExactPenaltyObj ρ y` on the sublevel set
`{y | ex2ExactPenaltyObj ρ y ≤ β}`. -/
theorem ex2ExactPenaltyObj_quadGrowth_sublevel {ρ : ℝ} (hρ : 2 < ρ) (β : ℝ) :
    ∃ κ > 0, ∀ y : EuclideanSpace ℝ (Fin 2),
      ex2ExactPenaltyObj ρ y ≤ β →
      κ * Metric.infDist y ({0} : Set _) ^ 2 ≤ ex2ExactPenaltyObj ρ y := by
  rcases ex2_slater_strongDuality_uniqueSol_sc with
    ⟨_, _, _, hsd, _, hd_val, _, hD_sol, _, hSC, _, _, _, htrX, _⟩
  obtain ⟨κ, hκ, _, _, _, _, _, hPen_all, _, _⟩ := dual_growth_and_errorBound_sublevel hsd hSC
    (htrX.symm ▸ hρ) (hD_sol ▸ isCompact_singleton) β
  refine ⟨κ, hκ, fun y hy ↦ ?_⟩
  let w : WithLp 2 (EuclideanSpace ℝ (Fin 2) × Matrix.SymmFrobenius (Fin 2)) :=
    WithLp.toLp 2 (y, ex2C - ex2A.adjoint y)
  have hw_mem : w ∈ {w' : WithLp 2 (EuclideanSpace ℝ (Fin 2) × Matrix.SymmFrobenius (Fin 2)) |
      dualPenalizedObj ex2b (fun Z ↦ (exactPenalty ρ Z : EReal)) w' ≤ (β : EReal) ∧
        ex2C - ex2A.adjoint w'.fst = w'.snd} := ⟨by
    rw [dualPenalizedObj_eq]
    change (inner ℝ (-ex2b) y : EReal) + (exactPenalty ρ (ex2C - ex2A.adjoint y) : EReal) ≤
      (β : EReal)
    rw [inner_neg_left, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hy, rfl⟩
  have h_ineq := hPen_all w hw_mem
  rw [hd_val, neg_zero, zero_add, show ex2C - ex2A.adjoint w.fst - w.snd = 0 from sub_self _,
    norm_zero, mul_zero, EReal.coe_zero, add_zero, dualPenalizedObj_eq] at h_ineq
  change ((κ * Metric.infDist w (dualSolSet ex2A ex2b ex2C) ^ 2 : ℝ) : EReal) ≤
    (inner ℝ (-ex2b) y : EReal) + (exactPenalty ρ (ex2C - ex2A.adjoint y) : EReal) at h_ineq
  rw [inner_neg_left, ← EReal.coe_add, EReal.coe_le_coe_iff] at h_ineq
  exact (mul_le_mul_of_nonneg_left (ex2_dist_le hD_sol y) hκ.le).trans h_ineq

/-- **Failure of sharp growth in `Example D.1` (`main-SDP.tex:1334-1348`)**: along
`ex2SharpRay t = !₂[t, t / (t - 1)]` (`t ∈ [0, 1)`), `ex2C - ex2A.adjoint (ex2SharpRay t) ∈ S^2_+`,
`ex2ExactPenaltyObj ρ (ex2SharpRay t) = t^2 / (1 - t)`, and `t / (1 - t) ≤ dist(y(t), {0})`; hence
sharp growth `κ * dist(y, {0}) ≤ ex2ExactPenaltyObj ρ y` fails both along `ex2SharpRay` and on
every neighborhood `closedBall 0 δ` (`δ > 0`) for every `κ > 0`. -/
theorem ex2ExactPenaltyObj_not_sharpGrowth (ρ : ℝ) :
    (∀ t ∈ Set.Ico (0 : ℝ) 1,
      ex2C - ex2A.adjoint (ex2SharpRay t) ∈ ProperCone.psdCone (Fin 2) ∧
        ex2ExactPenaltyObj ρ (ex2SharpRay t) = t ^ 2 / (1 - t) ∧
        t / (1 - t) ≤ Metric.infDist (ex2SharpRay t) ({0} : Set _)) ∧
    (∀ κ > 0, ¬ ∀ t ∈ Set.Ico (0 : ℝ) 1,
      κ * Metric.infDist (ex2SharpRay t) ({0} : Set _) ≤ ex2ExactPenaltyObj ρ (ex2SharpRay t)) ∧
    (∀ δ > 0, ∀ κ > 0, ∃ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ,
      ex2C - ex2A.adjoint y ∈ ProperCone.psdCone (Fin 2) ∧
      ex2ExactPenaltyObj ρ y < κ * Metric.infDist y ({0} : Set _)) := by
  have hray_prop : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ex2C - ex2A.adjoint (ex2SharpRay t) ∈ ProperCone.psdCone (Fin 2) ∧
        ex2ExactPenaltyObj ρ (ex2SharpRay t) = t ^ 2 / (1 - t) ∧
        t / (1 - t) ≤ Metric.infDist (ex2SharpRay t) ({0} : Set _) := by
    intro t ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have htm1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1.ne
    have hy0 : (ex2SharpRay t).ofLp 0 = t := by simp [ex2SharpRay]
    have hy1 : (ex2SharpRay t).ofLp 1 = t / (t - 1) := by simp [ex2SharpRay]
    have hpsd : ex2C - ex2A.adjoint (ex2SharpRay t) ∈ ProperCone.psdCone (Fin 2) := by
      refine ProperCone.mem_psdCone_iff.mpr (Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (ex2C - ex2A.adjoint (ex2SharpRay t)).isHermitian_toMatrix fun x ↦ ?_)
      obtain ⟨h00, h01, h11⟩ := ex2_diff_entries (ex2SharpRay t)
      rw [star_trivial, quadForm_finTwo, h00, h01, h11, hy0, hy1,
        show 1 - t / (t - 1) = 1 / (1 - t) by field_simp [htm1]; ring,
        show (1 - t) * x 0 ^ 2 + 2 * (-1) * (x 0 * x 1) + 1 / (1 - t) * x 1 ^ 2 =
          ((1 - t) * x 0 - x 1) ^ 2 / (1 - t) by field_simp [h1t.ne']; ring]
      exact div_nonneg (sq_nonneg _) h1t.le
    have hobj : ex2ExactPenaltyObj ρ (ex2SharpRay t) = t ^ 2 / (1 - t) := by
      rw [ex2ExactPenaltyObj, exactPenalty_of_mem_psdCone ρ hpsd, add_zero, inner_ex2b, hy0, hy1]
      field_simp [htm1]; ring
    have hdist : t / (1 - t) ≤ Metric.infDist (ex2SharpRay t) ({0} : Set _) := by
      rw [Metric.infDist_singleton, dist_zero_right]
      refine (sq_le_sq₀ (div_nonneg ht0 h1t.le) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [ex2SharpRay, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      rw [show (t / (t - 1)) ^ 2 = (t / (1 - t)) ^ 2 by
        rw [show t - 1 = -(1 - t) by ring, div_neg, neg_sq]]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact ⟨hpsd, hobj, hdist⟩
  refine ⟨hray_prop, fun κ hκ hfor ↦ ?_, fun δ hδ κ hκ ↦ ?_⟩
  · let t : ℝ := min (1 / 4) (κ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hκ)
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    obtain ⟨_, hobj, hdist⟩ := hray_prop t ⟨ht_pos.le, ht_lt1⟩
    have hfor_t := hfor t ⟨ht_pos.le, ht_lt1⟩
    have hmul : κ * (t / (1 - t)) ≤ t * (t / (1 - t)) := by
      rw [show t ^ 2 / (1 - t) = t * (t / (1 - t)) by ring] at hobj
      linarith [mul_le_mul_of_nonneg_left hdist hκ.le]
    have := (min_le_right (1 / 4) (κ / 2)).trans_lt (half_lt_self hκ)
    linarith [le_of_mul_le_mul_right hmul (div_pos ht_pos (sub_pos.mpr ht_lt1))]
  · let t : ℝ := min (1 / 4) (min (κ / 2) (δ / 4))
    have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos hκ) (by linarith))
    have ht_le_quarter : t ≤ 1 / 4 := min_le_left _ _
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht_le_quarter (by norm_num)
    have ht_lt_κ : t < κ :=
      lt_of_le_of_lt (min_le_right _ _) ((min_le_left _ _).trans_lt (half_lt_self hκ))
    have ht_le_δ : t ≤ δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨hpsd, hobj, hdist⟩ := hray_prop t ⟨ht_pos.le, ht_lt1⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht_lt1
    have hball : ex2SharpRay t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) δ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (sq_le_sq₀ (norm_nonneg _) hδ.le).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [ex2SharpRay, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      have hdiv : (t / (t - 1)) ^ 2 ≤ (4 / 3 * t) ^ 2 := by
        rw [show t - 1 = -(1 - t) by ring, div_neg, neg_sq]
        exact pow_le_pow_left₀ (div_nonneg ht_pos.le h1t.le)
          ((div_le_iff₀ h1t).mpr (by nlinarith)) 2
      have h3t : (3 * t) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [sq_nonneg t]
    have hstrict : ex2ExactPenaltyObj ρ (ex2SharpRay t) <
        κ * Metric.infDist (ex2SharpRay t) ({0} : Set _) := by
      have := mul_lt_mul_of_pos_right ht_lt_κ (div_pos ht_pos h1t)
      have := mul_le_mul_of_nonneg_left hdist hκ.le
      rw [show t ^ 2 / (1 - t) = t * (t / (1 - t)) by ring] at hobj; linarith
    exact ⟨ex2SharpRay t, hball, hpsd, hstrict⟩

/-- **Strict sublevel inclusion in `Example D.1` (`main-SDP.tex:1349`)**: for every `ρ > 2` and
every `β > 0` (in particular `β = 3`), the indicator dual sublevel set is a strict subset of the
exact-penalty dual sublevel set. -/
theorem ex2_indicator_sublevel_ssubset_exactPenalty_sublevel {ρ β : ℝ} (hρ : 2 < ρ) (hβ : 0 < β) :
    {y : EuclideanSpace ℝ (Fin 2) |
      (-inner ℝ ex2b y : EReal) +
        MonotoneOperator.indicatorEReal (ProperCone.psdCone (Fin 2) : Set _)
          (ex2C - ex2A.adjoint y) ≤ (β : EReal)} ⊂
      {y : EuclideanSpace ℝ (Fin 2) | (ex2ExactPenaltyObj ρ y : EReal) ≤ (β : EReal)} := by
  have hsub :
      {y : EuclideanSpace ℝ (Fin 2) |
        (-inner ℝ ex2b y : EReal) +
          MonotoneOperator.indicatorEReal (ProperCone.psdCone (Fin 2) : Set _)
            (ex2C - ex2A.adjoint y) ≤ (β : EReal)} ⊆
        {y : EuclideanSpace ℝ (Fin 2) | (ex2ExactPenaltyObj ρ y : EReal) ≤ (β : EReal)} := by
    intro y hy; simp only [Set.mem_ofPred_eq] at hy ⊢
    rw [← EReal.coe_neg] at hy
    have hpsd := add_indicator_le_coe_mem _ hy
    rw [MonotoneOperator.indicatorEReal_of_mem hpsd, add_zero, EReal.coe_neg] at hy
    rwa [ex2ExactPenaltyObj, exactPenalty_of_mem_psdCone ρ hpsd, add_zero]
  refine ⟨hsub, fun hsup ↦ ?_⟩
  have hρ_pos : 0 < ρ := by linarith
  let s : ℝ := β / ρ
  have hs_pos : 0 < s := div_pos hβ hρ_pos
  let yOut : EuclideanSpace ℝ (Fin 2) := !₂[s, s]
  let Z : Matrix.SymmFrobenius (Fin 2) := ex2C - ex2A.adjoint yOut
  obtain ⟨hZ00, hZ01, hZ11⟩ := ex2_diff_entries yOut
  have hy0 : yOut.ofLp 0 = s := by simp [yOut]
  have hy1 : yOut.ofLp 1 = s := by simp [yOut]
  rw [hy0] at hZ00; rw [hy1] at hZ11
  have hZ_not : Z ∉ ProperCone.psdCone (Fin 2) := fun hpsd ↦ by
    have hq := (ProperCone.mem_psdCone_iff.mp hpsd).dotProduct_mulVec_nonneg ![1, 1]
    rw [star_trivial, quadForm_finTwo, show Z = ex2C - ex2A.adjoint yOut from rfl,
      hZ00, hZ01, hZ11] at hq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hq; linarith
  have hnonneg_le : nonnegNegMaxEig Z ≤ s := by
    classical
    rw [nonnegNegMaxEig_def]
    split_ifs with h
    · refine max_le hs_pos.le ?_
      obtain ⟨i₀, hi₀⟩ := (-Z).isHermitian_toMatrix.isGreatest_range_eigenvalues_maxEigenvalue.1
      let v : EuclideanSpace ℝ (Fin 2) := (-Z).isHermitian_toMatrix.eigenvectorBasis i₀
      have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
        have h1 := real_inner_self_eq_norm_sq v
        rwa [(-Z).isHermitian_toMatrix.eigenvectorBasis.norm_eq_one i₀, one_pow,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      have heig_eq : (-Z).isHermitian_toMatrix.maxEigenvalue =
          v.ofLp ⬝ᵥ ((-Z).toMatrix *ᵥ v.ofLp) := by
        have hmul : (-Z).toMatrix *ᵥ v.ofLp = (-Z).isHermitian_toMatrix.maxEigenvalue • v.ofLp := by
          have h := (-Z).isHermitian_toMatrix.mulVec_eigenvectorBasis i₀
          change (-Z).toMatrix *ᵥ v.ofLp = (-Z).isHermitian_toMatrix.eigenvalues i₀ • v.ofLp at h
          rwa [hi₀] at h
        rw [hmul, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
      have hquad_le : v.ofLp ⬝ᵥ ((-Z).toMatrix *ᵥ v.ofLp) ≤ s := by
        rw [quadForm_finTwo, map_neg, Matrix.neg_apply, Matrix.neg_apply, Matrix.neg_apply,
          show Z = ex2C - ex2A.adjoint yOut from rfl, hZ00, hZ01, hZ11]
        have hv_sum : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
          simpa only [dotProduct, Fin.sum_univ_two, sq] using hv_dot
        nlinarith [sq_nonneg (v.ofLp 0 - v.ofLp 1)]
      convert heig_eq.le.trans hquad_le
    · exact absurd (inferInstance : Nonempty (Fin 2)) h
  have hin_pen : yOut ∈
      {y : EuclideanSpace ℝ (Fin 2) | (ex2ExactPenaltyObj ρ y : EReal) ≤ (β : EReal)} := by
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, ex2ExactPenaltyObj, inner_ex2b,
      exactPenalty_def]
    have hpen_le : ρ * nonnegNegMaxEig Z ≤ β :=
      (mul_le_mul_of_nonneg_left hnonneg_le hρ_pos.le).trans_eq (mul_div_cancel₀ β hρ_pos.ne')
    rw [hy0, hy1]; linarith
  have hmem := hsup hin_pen; simp only [Set.mem_ofPred_eq] at hmem
  rw [MonotoneOperator.indicatorEReal_of_notMem hZ_not, ← EReal.coe_neg,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hmem
  exact EReal.coe_ne_top β hmem

/-- Explicit `β = 3` strict sublevel inclusion in `Example D.1` (`main-SDP.tex:1349`). -/
theorem ex2_indicator_sublevel_ssubset_exactPenalty_sublevel_three {ρ : ℝ} (hρ : 2 < ρ) :
    {y : EuclideanSpace ℝ (Fin 2) |
      (-inner ℝ ex2b y : EReal) +
        MonotoneOperator.indicatorEReal (ProperCone.psdCone (Fin 2) : Set _)
          (ex2C - ex2A.adjoint y) ≤ (3 : EReal)} ⊂
      {y : EuclideanSpace ℝ (Fin 2) | (ex2ExactPenaltyObj ρ y : EReal) ≤ (3 : EReal)} :=
  ex2_indicator_sublevel_ssubset_exactPenalty_sublevel hρ (by norm_num)

end ExampleTwo

end Papers.arxiv_2410_22683
