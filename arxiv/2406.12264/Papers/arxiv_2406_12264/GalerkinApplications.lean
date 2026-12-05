module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Emanuele Zappala, "Projection Methods for Operator Learning and Universal Approximation",
arXiv:2406.12264 (arXiv:2406.12264v5), https://arxiv.org/abs/2406.12264.
Original paper copyright (c) 2026 Emanuele Zappala, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2406_12264.GalerkinConvergence
public import Papers.arxiv_2406_12264.LpNeuralProjection

import PaperLib.Dynamics.FixedPoints.ProductDegree

/-!
# Galerkin Sharpness Witness and Projection Scheme Instantiations

This module complements `Papers.arxiv_2406_12264.GalerkinConvergence` and
`Papers.arxiv_2406_12264.LpNeuralProjection` for Section 5 (`\label{sec:Fixed_Point}`,
lines 493–514) of `arXiv:2406.12264v5`:

1. **Sharpness of the "Large Enough `n`" Condition in `Theorem 5.3`
   (`not_forall_n_exists_galerkinFixedPoint_counterexample` and
   `exists_counterexampleGalerkinOp_fixedPoint_of_one_le`)**:
   `Theorem 5.3` (`\label{thm:Galerkin}`, lines 493–499 of `arXiv:2406.12264v5`) explicitly
   assumes *"for any choice of `n` (large enough)"*. For the rank-2 continuous linear operator
   `counterexampleGalerkinOp u = (⟪e₀, u⟫ + ⟪e₁, u⟫) e₀ + ⟪e₀, u⟫ e₁` and right-hand side
   `counterexampleGalerkinRHS = e₀` on `H = Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))`
   equipped with `legendreGalerkinScheme`, all hypotheses of `PaperGalerkinHypothesis` hold on
   `Metric.ball 0 4` (with Leray–Schauder index `-1 ≠ 0`) and `x* = -e₀ - e₁` is the unique exact
   fixed point in `H`, yet the `n = 0` Galerkin equation `P₀ T(x₀) + P₀ f = x₀` has no solution
   while every `n ≥ 1` succeeds with `x_n = x*`.
2. **Hilbert-Space `p = 2` Orthonormal Basis Instantiation (`Section 5`, lines 511–513)**:
   constructs `GalerkinProjectionScheme.ofOrthonormalBasis` with uniform operator-norm bound `1` and
   self-adjoint projections `isSelfAdjoint_ofOrthonormalBasis_proj` on any real Hilbert space `H`
   with a complete orthonormal sequence `e : ℕ → H`, and derives both
   `existsUnique_galerkinFixedPoint_of_orthonormalBasis` and the sharp `(1 + ε_n)` rate
   `existsUnique_galerkinFixedPoint_of_orthonormalBasis_one_add_eps`.
3. **Summable Polynomial Norm Bound Instantiation (`Section 5`, line 514)**:
   constructs `GalerkinProjectionScheme.ofSummablePoly` on `Lp ℝ p μ` (`1 ≤ p < ∞`,
   `p.HolderConjugate q`) from an orthogonal polynomial sequence `pSeq` with dense span, Riesz
   weight `ρ : Lp ℝ q μ`, and summable norm ratio
   `∑' k, ‖p_k‖_∞ ‖p_k‖_p / |ℒ(p_k²)|`, and derives
   `existsUnique_galerkinFixedPoint_of_summable_poly`.

## Main declarations

- `Papers.arxiv_2406_12264.counterexampleGalerkinOp`,
  `Papers.arxiv_2406_12264.counterexampleGalerkinOp_def`,
  `Papers.arxiv_2406_12264.counterexampleGalerkinOp_apply`,
  `Papers.arxiv_2406_12264.counterexampleGalerkinRHS`,
  `Papers.arxiv_2406_12264.counterexampleGalerkinRHS_def`,
  `Papers.arxiv_2406_12264.not_forall_n_exists_galerkinFixedPoint_counterexample`,
  `Papers.arxiv_2406_12264.exists_counterexampleGalerkinOp_fixedPoint_of_one_le`.
- `Papers.arxiv_2406_12264.GalerkinProjectionScheme.ofOrthonormalBasis`,
  `Papers.arxiv_2406_12264.GalerkinProjectionScheme.ofOrthonormalBasis_subspace`,
  `Papers.arxiv_2406_12264.GalerkinProjectionScheme.ofOrthonormalBasis_proj`,
  `Papers.arxiv_2406_12264.GalerkinProjectionScheme.ofOrthonormalBasis_bound`,
  `Papers.arxiv_2406_12264.isSelfAdjoint_ofOrthonormalBasis_proj`,
  `Papers.arxiv_2406_12264.existsUnique_galerkinFixedPoint_of_orthonormalBasis`,
  `Papers.arxiv_2406_12264.existsUnique_galerkinFixedPoint_of_orthonormalBasis_one_add_eps`.
- `Papers.arxiv_2406_12264.GalerkinProjectionScheme.ofSummablePoly`,
  `Papers.arxiv_2406_12264.GalerkinProjectionScheme.ofSummablePoly_subspace`,
  `Papers.arxiv_2406_12264.GalerkinProjectionScheme.ofSummablePoly_proj_apply`,
  `Papers.arxiv_2406_12264.existsUnique_galerkinFixedPoint_of_summable_poly`.

## Source correspondence

From `Projection_operator_arXiv_v5.tex`
(`arXiv:2406.12264v5`, lines 493–514):

- Sharpness of "for any choice of `n` (large enough)" in `Theorem 5.3` (`\label{thm:Galerkin}`,
  lines 493–509): `counterexampleGalerkinOp`, `counterexampleGalerkinRHS`,
  `not_forall_n_exists_galerkinFixedPoint_counterexample`,
  `exists_counterexampleGalerkinOp_fixedPoint_of_one_le`.
- Hilbert space `p = 2` orthonormal basis instantiation (lines 511–513):
  `GalerkinProjectionScheme.ofOrthonormalBasis`, `isSelfAdjoint_ofOrthonormalBasis_proj`,
  `existsUnique_galerkinFixedPoint_of_orthonormalBasis`,
  `existsUnique_galerkinFixedPoint_of_orthonormalBasis_one_add_eps`.
- Summable polynomial norm ratio instantiation (line 514):
  `GalerkinProjectionScheme.ofSummablePoly`,
  `existsUnique_galerkinFixedPoint_of_summable_poly`.
-/

public section

open scoped BigOperators ENNReal NNReal Polynomial RealInnerProductSpace
open Filter MeasureTheory Topology

namespace Papers.arxiv_2406_12264

/-! ### 1. Sharpness of "Large Enough `n`" in `Theorem 5.3` -/

section CounterexampleGalerkin

/-- Rank-2 continuous linear operator `T₀ u = (⟪e₀, u⟫ + ⟪e₁, u⟫) e₀ + ⟪e₀, u⟫ e₁` on
`Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))` witnessing sharpness of the *"large enough `n`"*
condition in `Theorem 5.3` at `n = 0`. -/
noncomputable def counterexampleGalerkinOp :
    Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  ((innerSL ℝ (legendreUnitL2 0) + innerSL ℝ (legendreUnitL2 1)).smulRight (legendreUnitL2 0)) +
    ((innerSL ℝ (legendreUnitL2 0)).smulRight (legendreUnitL2 1))

theorem counterexampleGalerkinOp_def :
    counterexampleGalerkinOp =
      ((innerSL ℝ (legendreUnitL2 0) + innerSL ℝ (legendreUnitL2 1)).smulRight
        (legendreUnitL2 0)) +
        ((innerSL ℝ (legendreUnitL2 0)).smulRight (legendreUnitL2 1)) := by
  simp [counterexampleGalerkinOp]

@[simp]
theorem counterexampleGalerkinOp_apply
    (u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    counterexampleGalerkinOp u =
      (⟪legendreUnitL2 0, u⟫ + ⟪legendreUnitL2 1, u⟫) • legendreUnitL2 0 +
        ⟪legendreUnitL2 0, u⟫ • legendreUnitL2 1 := by
  simp [counterexampleGalerkinOp]

/-- Right-hand side `f₀ = e₀` paired with `counterexampleGalerkinOp`. -/
noncomputable def counterexampleGalerkinRHS :
    Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  legendreUnitL2 0

theorem counterexampleGalerkinRHS_def :
    counterexampleGalerkinRHS = legendreUnitL2 0 := by
  simp [counterexampleGalerkinRHS]

private lemma inner_legendre0_counterexampleGalerkinOp
    (u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    ⟪legendreUnitL2 0, counterexampleGalerkinOp u⟫ =
      ⟪legendreUnitL2 0, u⟫ + ⟪legendreUnitL2 1, u⟫ := by
  simp [inner_add_right, real_inner_smul_right, legendreUnitL2_inner_eq]

private lemma inner_legendre1_counterexampleGalerkinOp
    (u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    ⟪legendreUnitL2 1, counterexampleGalerkinOp u⟫ = ⟪legendreUnitL2 0, u⟫ := by
  simp [inner_add_right, real_inner_smul_right, legendreUnitL2_inner_eq]

private lemma isCompletelyContinuousOp_counterexampleGalerkinOp :
    IsCompletelyContinuousOp
      (counterexampleGalerkinOp :
        Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) →
          Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) := by
  let H := Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let V : Submodule ℝ H :=
    Submodule.span ℝ ({legendreUnitL2 0, legendreUnitL2 1} : Set H)
  have _ : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (by simp)
  refine IsCompletelyContinuousOp.of_finiteDimensional_range
    counterexampleGalerkinOp.continuous (V := V) (fun u ↦ ?_) (fun S hS ↦ ?_)
  · rw [counterexampleGalerkinOp_apply]
    exact V.add_mem
      (V.smul_mem _ (Submodule.subset_span (by simp)))
      (V.smul_mem _ (Submodule.subset_span (by simp)))
  · rw [Metric.isBounded_iff] at hS ⊢
    obtain ⟨C, hC⟩ := hS
    refine ⟨‖counterexampleGalerkinOp‖ * max C 0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [dist_eq_norm, ← map_sub]
    calc
      ‖counterexampleGalerkinOp (u - v)‖
        ≤ ‖counterexampleGalerkinOp‖ * ‖u - v‖ := counterexampleGalerkinOp.le_opNorm _
      _ ≤ ‖counterexampleGalerkinOp‖ * max C 0 :=
          mul_le_mul_of_nonneg_left
            (le_trans (by simpa [dist_eq_norm] using hC hu hv) (le_max_left _ _))
            (norm_nonneg _)

private lemma counterexampleGalerkinOp_nonresonant
    (v : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (hv : counterexampleGalerkinOp v = v) : v = 0 := by
  have h0 : ⟪legendreUnitL2 0, v⟫ + ⟪legendreUnitL2 1, v⟫ = ⟪legendreUnitL2 0, v⟫ := by
    rw [← inner_legendre0_counterexampleGalerkinOp v, hv]
  have h1 : ⟪legendreUnitL2 0, v⟫ = ⟪legendreUnitL2 1, v⟫ := by
    rw [← inner_legendre1_counterexampleGalerkinOp v, hv]
  have hi1 : ⟪legendreUnitL2 1, v⟫ = 0 := by linarith
  have hi0 : ⟪legendreUnitL2 0, v⟫ = 0 := by linarith
  rw [← hv, counterexampleGalerkinOp_apply, hi0, hi1]
  simp

private noncomputable def ceProj
    (u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![⟪legendreUnitL2 0, u⟫ + ⟪legendreUnitL2 1, u⟫ + 1, ⟪legendreUnitL2 0, u⟫]

private noncomputable def ceEmbed (z : EuclideanSpace ℝ (Fin 2)) :
    Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
  z.ofLp 0 • legendreUnitL2 0 + z.ofLp 1 • legendreUnitL2 1

private lemma continuous_ceProj : Continuous ceProj := by
  unfold ceProj
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · dsimp
    exact ((innerSL ℝ (legendreUnitL2 0)).continuous.add
      (innerSL ℝ (legendreUnitL2 1)).continuous).add continuous_const
  · dsimp
    exact (innerSL ℝ (legendreUnitL2 0)).continuous

private lemma continuous_ceEmbed : Continuous ceEmbed := by
  unfold ceEmbed
  exact (((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).smul continuous_const).add
    (((continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 _)).smul continuous_const)

private lemma ceEmbed_comp_ceProj (u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    ceEmbed (ceProj u) = counterexampleGalerkinOp u + counterexampleGalerkinRHS := by
  simp only [ceEmbed, ceProj, counterexampleGalerkinOp_apply, counterexampleGalerkinRHS_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, add_smul, one_smul]
  abel

private lemma ceProj_comp_ceEmbed (z : EuclideanSpace ℝ (Fin 2)) :
    ceProj (ceEmbed z) = WithLp.toLp 2 ![z.ofLp 0 + z.ofLp 1 + 1, z.ofLp 0] := by
  have h0 : ⟪legendreUnitL2 0, ceEmbed z⟫ = z.ofLp 0 := by
    simp [ceEmbed, inner_add_right, real_inner_smul_right, legendreUnitL2_inner_eq]
  have h1 : ⟪legendreUnitL2 1, ceEmbed z⟫ = z.ofLp 1 := by
    simp [ceEmbed, inner_add_right, real_inner_smul_right, legendreUnitL2_inner_eq]
  simp [ceProj, h0, h1]

private lemma norm_ceEmbed (z : EuclideanSpace ℝ (Fin 2)) : ‖ceEmbed z‖ = ‖z‖ := by
  have hz_sq : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hg_sq : ‖ceEmbed z‖ ^ 2 = (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 := by
    unfold ceEmbed
    rw [norm_add_sq_real]
    have h0 : ‖z.ofLp 0 • legendreUnitL2 0‖ ^ 2 = (z.ofLp 0) ^ 2 := by
      rw [norm_smul, norm_legendreUnitL2, mul_one, Real.norm_eq_abs, sq_abs]
    have h1 : ‖z.ofLp 1 • legendreUnitL2 1‖ ^ 2 = (z.ofLp 1) ^ 2 := by
      rw [norm_smul, norm_legendreUnitL2, mul_one, Real.norm_eq_abs, sq_abs]
    have hin : ⟪z.ofLp 0 • legendreUnitL2 0, z.ofLp 1 • legendreUnitL2 1⟫ = 0 := by
      simp [real_inner_smul_left, real_inner_smul_right, legendreUnitL2_inner_eq]
    rw [h0, h1, hin]
    ring
  nlinarith [norm_nonneg (ceEmbed z), norm_nonneg z]

private lemma norm_toLp_fin_two_le (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ |a| + |b| := by
  have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hab : a ^ 2 + b ^ 2 ≤ (|a| + |b|) ^ 2 := by
    nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)),
    abs_nonneg a, abs_nonneg b]

private lemma isCompact_closure_image_ball_fin_two {α : Type*}
    {s : Set α} {φ : α → EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hbound : ∀ x ∈ s, ‖φ x‖ ≤ R) :
    IsCompact (closure (φ '' s)) := by
  have hbdd : Bornology.IsBounded (φ '' s) := by
    rw [Metric.isBounded_iff]
    refine ⟨2 * max R 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_eq_norm]
    have hx' : ‖φ x‖ ≤ max R 0 := (hbound x hx).trans (le_max_left R 0)
    have hy' : ‖φ y‖ ≤ max R 0 := (hbound y hy).trans (le_max_left R 0)
    linarith [norm_sub_le (φ x) (φ y)]
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure

private lemma ce_exact_fixedPoint_iff
    (x : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) :
    counterexampleGalerkinOp x + counterexampleGalerkinRHS = x ↔
      x = -legendreUnitL2 0 - legendreUnitL2 1 := by
  let e₀ := legendreUnitL2 0
  let e₁ := legendreUnitL2 1
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hstar : counterexampleGalerkinOp (-e₀ - e₁) + counterexampleGalerkinRHS = -e₀ - e₁ := by
      have hi0 : ⟪e₀, -e₀ - e₁⟫ = -1 := by
        simp [e₀, e₁, inner_sub_right, legendreUnitL2_inner_eq]
      have hi1 : ⟪e₁, -e₀ - e₁⟫ = -1 := by
        simp [e₀, e₁, inner_sub_right, legendreUnitL2_inner_eq]
      rw [counterexampleGalerkinOp_apply, counterexampleGalerkinRHS_def]
      change (⟪e₀, -e₀ - e₁⟫ + ⟪e₁, -e₀ - e₁⟫) • e₀ + ⟪e₀, -e₀ - e₁⟫ • e₁ + e₀ = -e₀ - e₁
      rw [hi0, hi1]
      module
    have hlin : counterexampleGalerkinOp (x - (-e₀ - e₁)) = x - (-e₀ - e₁) := by
      rw [map_sub]
      have hx' : counterexampleGalerkinOp x = x - counterexampleGalerkinRHS := eq_sub_of_add_eq hx
      have hs' : counterexampleGalerkinOp (-e₀ - e₁) = (-e₀ - e₁) - counterexampleGalerkinRHS :=
        eq_sub_of_add_eq hstar
      rw [hx', hs']
      abel
    exact sub_eq_zero.mp (counterexampleGalerkinOp_nonresonant (x - (-e₀ - e₁)) hlin)
  · subst hx
    have hi0 : ⟪e₀, -e₀ - e₁⟫ = -1 := by
      simp [e₀, e₁, inner_sub_right, legendreUnitL2_inner_eq]
    have hi1 : ⟪e₁, -e₀ - e₁⟫ = -1 := by
      simp [e₀, e₁, inner_sub_right, legendreUnitL2_inner_eq]
    rw [counterexampleGalerkinOp_apply, counterexampleGalerkinRHS_def]
    change (⟪e₀, -e₀ - e₁⟫ + ⟪e₁, -e₀ - e₁⟫) • e₀ + ⟪e₀, -e₀ - e₁⟫ • e₁ + e₀ = -e₀ - e₁
    rw [hi0, hi1]
    module

private lemma leraySchauderIndex_counterexample_final_eq :
    Dynamics.leraySchauderIndex
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (WithLp.toLp 2 ![2 * z.ofLp 0, 0] :
        EuclideanSpace ℝ (Fin 2)))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 4) = -1 := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let φ : E₂ → E₂ := fun z ↦ WithLp.toLp 2 ![2 * z.ofLp 0, 0]
  have hφ_cont : Continuous φ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · dsimp
      exact continuous_const.mul ((continuous_apply (0 : Fin 2)).comp (PiLp.continuous_ofLp 2 _))
    · exact continuous_const
  have hφ_fix_iff : ∀ z : E₂, φ z = z ↔ z = 0 := fun z ↦ by
    refine ⟨fun hz ↦ ?_, fun hz ↦ by subst hz; ext i; fin_cases i <;> simp [φ]⟩
    have h0 : 2 * z.ofLp 0 = z.ofLp 0 := by
      simpa [φ] using congrArg (fun w : E₂ ↦ w.ofLp 0) hz
    have h1 : (0 : ℝ) = z.ofLp 1 := by
      simpa [φ] using congrArg (fun w : E₂ ↦ w.ofLp 1) hz
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> simp <;> linarith
  have hadm : Dynamics.IsCompactAdmissibleOn φ (Metric.ball 0 4) := by
    refine ⟨Metric.isOpen_ball, hφ_cont.continuousOn,
      isCompact_closure_image_ball_fin_two (R := 8) fun z hz ↦ ?_, ?_⟩
    · have hz4 : |z.ofLp 0| ≤ 4 := by
        have h1 : |z.ofLp 0| ≤ ‖z‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z 0
        have h2 : ‖z‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        linarith
      calc
        ‖φ z‖ ≤ |2 * z.ofLp 0| + |(0 : ℝ)| := norm_toLp_fin_two_le _ _
        _ = 2 * |z.ofLp 0| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_zero]; ring
        _ ≤ 8 := by linarith
    · have hset : {z ∈ Metric.ball (0 : E₂) 4 | φ z = z} = ({0} : Set E₂) := by
        ext z
        simp only [Set.mem_singleton_iff, hφ_fix_iff]
        exact ⟨fun h ↦ h.2, fun h ↦ h ▸ ⟨Metric.mem_ball_self (by norm_num), rfl⟩⟩
      rw [hset]
      exact isCompact_singleton
  have happrox : Dynamics.IsLeraySchauderApprox φ (Metric.ball 0 4) (Metric.ball 0 2)
      (⊤ : Submodule ℝ E₂) φ := by
    refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, fun z ⟨_, hfz⟩ ↦ ?_,
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num)),
      inferInstance, hφ_cont.continuousOn, fun _ _ ↦ trivial, fun z hz ↦ ?_⟩
    · rw [(hφ_fix_iff z).mp hfz]
      exact Metric.mem_ball_self (by norm_num)
    · rw [sub_self, norm_zero, norm_pos_iff, sub_ne_zero]
      intro hfz
      have hz0 : z = 0 := (hφ_fix_iff z).mp hfz.symm
      have hz_not : z ∉ interior (Metric.ball (0 : E₂) 2) := hz.2
      rw [Metric.isOpen_ball.interior_eq] at hz_not
      exact hz_not (hz0 ▸ Metric.mem_ball_self (by norm_num))
  rw [Dynamics.leraySchauderIndex_eq_of_approx hadm happrox]
  let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
  let e : V₀ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Submodule.topEquiv : V₀ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearEquiv
  have hadm1 : Dynamics.IsIterateAdmissiblePair 1
      (Dynamics.restrictToSubmodule V₀ φ)
      ((Subtype.val : V₀ → EuclideanSpace ℝ (Fin 2)) ⁻¹' Metric.ball 0 2) := by
    have hfix : Dynamics.iterateFixedLocus 1
        (Dynamics.restrictToSubmodule V₀ φ)
        ((Subtype.val : V₀ → EuclideanSpace ℝ (Fin 2)) ⁻¹' Metric.ball 0 2) =
        ({(0 : V₀)} : Set V₀) := by
      ext x
      simp only [Dynamics.mem_iterateFixedLocus, Function.iterate_one, Set.mem_singleton_iff]
      refine ⟨fun ⟨hfx, _⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hval : φ x.1 = x.1 := by
          have h1 := congrArg Subtype.val hfx
          rwa [Dynamics.restrictToSubmodule_coe (V₀ := V₀) (g := φ) (x := x) Submodule.mem_top]
            at h1
        exact Subtype.ext ((hφ_fix_iff x.1).mp hval)
      · subst hx
        refine ⟨Subtype.ext ?_,
          subset_closure (Metric.mem_ball_self (x := (0 : V₀)) (by norm_num))⟩
        rw [Dynamics.restrictToSubmodule_coe (V₀ := V₀) (g := φ) (x := (0 : V₀)) Submodule.mem_top]
        exact (hφ_fix_iff 0).mpr rfl
    refine ⟨Metric.isOpen_ball.preimage continuous_subtype_val, ?_, ?_, ?_⟩
    · rw [Function.iterate_one]
      refine Topology.IsInducing.subtypeVal.continuousOn_iff.mpr ?_
      exact (hφ_cont.comp continuous_subtype_val).continuousOn.congr fun (x : V₀) _ ↦
        Dynamics.restrictToSubmodule_coe (V₀ := V₀) (g := φ) (x := x) Submodule.mem_top
    · rw [hfix]
      rintro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Metric.mem_ball_self (x := (0 : V₀)) (by norm_num)
    · rw [hfix]
      exact isCompact_singleton (x := (0 : V₀))
  rw [Dynamics.finiteDimFixedPointIndex_eq_of_cle e hadm1]
  have hconj : (⇑e ∘ Dynamics.restrictToSubmodule V₀ φ ∘ ⇑e.symm) = φ := by
    funext z
    change (Dynamics.restrictToSubmodule V₀ φ ⟨z, Submodule.mem_top⟩ :
      EuclideanSpace ℝ (Fin 2)) = φ z
    exact Dynamics.restrictToSubmodule_coe (V₀ := V₀) (g := φ) Submodule.mem_top
  have hpre : (⇑e.symm ⁻¹' ((Subtype.val : V₀ → EuclideanSpace ℝ (Fin 2)) ⁻¹' Metric.ball 0 2)) =
      Metric.ball 0 2 := rfl
  rw [hconj, hpre]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![(-1 : ℝ), 0; 0, 1]
  let M_clm : E₂ →L[ℝ] E₂ := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hφ_eq : φ = Dynamics.displacementMap (Dynamics.affineShift M_clm 0) := by
    funext z
    apply WithLp.ofLp_injective 2
    ext i
    simp only [Dynamics.displacementMap_apply, Dynamics.affineShift_apply, sub_zero]
    change (φ z).ofLp i = z.ofLp i - (Matrix.toEuclideanCLM (𝕜 := ℝ) M z).ofLp i
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i <;>
      dsimp [φ, M] <;>
      ring
  rw [hφ_eq, ← Dynamics.brouwerTopologicalDegree_euclideanSpace_apply,
    ← Dynamics.brouwerDegree_euclideanSpace_eq]
  have hdet : M.det = -1 := by
    rw [Matrix.det_fin_two_of]
    ring
  rw [PaperLib.Dynamics.brouwerDegree_toEuclideanCLM_ball
      (by rw [hdet]; norm_num) (by norm_num : (0 : ℝ) < 2),
    hdet, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  rfl

private lemma leraySchauderIndex_counterexample_ne_zero :
    Dynamics.leraySchauderIndex
      (fun u : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) ↦
        counterexampleGalerkinOp u + counterexampleGalerkinRHS)
      (Metric.ball (0 : Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))) 4) ≠ 0 := by
  let H := Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let U₁ : Set H := Metric.ball 0 4
  let U₂ : Set E₂ := Set.univ
  have hU₁_eq : U₁ ∩ ceProj ⁻¹' U₂ = Metric.ball 0 4 := by
    ext u
    simp [U₁, U₂]
  have hU₂_eq : U₂ ∩ ceEmbed ⁻¹' U₁ = Metric.ball 0 4 := by
    ext z
    simp [U₁, U₂, Metric.mem_ball, dist_zero_right, norm_ceEmbed]
  have hgf_fun : ceEmbed ∘ ceProj =
      fun u : H ↦ counterexampleGalerkinOp u + counterexampleGalerkinRHS :=
    funext ceEmbed_comp_ceProj
  have hfg_fun : ceProj ∘ ceEmbed =
      fun z : E₂ ↦ WithLp.toLp 2 ![z.ofLp 0 + z.ofLp 1 + 1, z.ofLp 0] :=
    funext ceProj_comp_ceEmbed
  have hcomp_eq :
      Dynamics.leraySchauderIndex
        (fun u : H ↦ counterexampleGalerkinOp u + counterexampleGalerkinRHS)
        (Metric.ball 0 4) =
      Dynamics.leraySchauderIndex
        (fun z : E₂ ↦ (WithLp.toLp 2 ![z.ofLp 0 + z.ofLp 1 + 1, z.ofLp 0] : E₂))
        (Metric.ball 0 4) := by
    rw [← hgf_fun, ← hfg_fun, ← hU₁_eq, ← hU₂_eq]
    refine Dynamics.leraySchauderIndex_comp_eq Metric.isOpen_ball isOpen_univ
      continuous_ceProj.continuousOn continuous_ceEmbed.continuousOn ?_ ?_ ?_
    · rw [hU₁_eq, hgf_fun]
      have hK0 : IsCompact (closure (counterexampleGalerkinOp '' Metric.ball (0 : H) 4)) :=
        ((isCompletelyContinuousOp_iff _).mp isCompletelyContinuousOp_counterexampleGalerkinOp).2
          (Metric.ball 0 4) Metric.isBounded_ball
      let shift : H → H := fun x ↦ x + counterexampleGalerkinRHS
      have hshift_cont : Continuous shift := continuous_id.add continuous_const
      refine ⟨Metric.isOpen_ball,
        (counterexampleGalerkinOp.continuous.add continuous_const).continuousOn,
        (hK0.image hshift_cont).of_isClosed_subset isClosed_closure
          (closure_minimal ?_ (hK0.image hshift_cont).isClosed),
        ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨counterexampleGalerkinOp u, subset_closure ⟨u, hu, rfl⟩, rfl⟩
      · have hfix : {u ∈ Metric.ball (0 : H) 4 |
            counterexampleGalerkinOp u + counterexampleGalerkinRHS = u} =
            ({-legendreUnitL2 0 - legendreUnitL2 1} : Set H) := by
          ext u
          simp only [Set.mem_singleton_iff, ce_exact_fixedPoint_iff]
          refine ⟨fun h ↦ h.2, fun h ↦ ?_⟩
          subst h
          refine ⟨?_, rfl⟩
          rw [Metric.mem_ball, dist_zero_right]
          calc
            ‖-legendreUnitL2 0 - legendreUnitL2 1‖
              ≤ ‖-legendreUnitL2 0‖ + ‖legendreUnitL2 1‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_neg, norm_legendreUnitL2, norm_legendreUnitL2]; norm_num
            _ < 4 := by norm_num
        rw [hfix]
        exact isCompact_singleton
    · rw [hU₂_eq, hfg_fun]
      refine ⟨Metric.isOpen_ball,
        ((continuous_ceProj.comp continuous_ceEmbed).congr ceProj_comp_ceEmbed).continuousOn,
        isCompact_closure_image_ball_fin_two (R := 13) fun z hz ↦ ?_, ?_⟩
      · have hz4 : ‖z‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
        have hz0 : |z.ofLp 0| ≤ 4 := by
          have h1 : |z.ofLp 0| ≤ ‖z‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z 0
          linarith
        have hz1 : |z.ofLp 1| ≤ 4 := by
          have h1 : |z.ofLp 1| ≤ ‖z‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z 1
          linarith
        calc
          ‖(WithLp.toLp 2 ![z.ofLp 0 + z.ofLp 1 + 1, z.ofLp 0] : E₂)‖
            ≤ |z.ofLp 0 + z.ofLp 1 + 1| + |z.ofLp 0| := norm_toLp_fin_two_le _ _
          _ ≤ |z.ofLp 0| + |z.ofLp 1| + 1 + |z.ofLp 0| := by
              have htri1 := abs_add_le (z.ofLp 0 + z.ofLp 1) 1
              have htri2 := abs_add_le (z.ofLp 0) (z.ofLp 1)
              rw [abs_one] at htri1
              linarith
          _ ≤ 13 := by linarith
      · have hfix : {z ∈ Metric.ball (0 : E₂) 4 |
            (WithLp.toLp 2 ![z.ofLp 0 + z.ofLp 1 + 1, z.ofLp 0] : E₂) = z} =
            ({WithLp.toLp 2 ![(-1 : ℝ), -1]} : Set E₂) := by
          ext z
          simp only [Set.mem_singleton_iff]
          refine ⟨fun ⟨_, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
          · have h0 : z.ofLp 0 + z.ofLp 1 + 1 = z.ofLp 0 := by
              simpa using congrArg (fun w : E₂ ↦ w.ofLp 0) hz
            have h1 : z.ofLp 0 = z.ofLp 1 := by
              simpa using congrArg (fun w : E₂ ↦ w.ofLp 1) hz
            apply WithLp.ofLp_injective 2
            ext i
            fin_cases i <;> simp <;> linarith
          · subst hz
            refine ⟨?_, ?_⟩
            · rw [Metric.mem_ball, dist_zero_right]
              calc
                ‖(WithLp.toLp 2 ![(-1 : ℝ), -1] : E₂)‖
                  ≤ |(-1 : ℝ)| + |(-1 : ℝ)| := norm_toLp_fin_two_le _ _
                _ = 2 := by norm_num
                _ < 4 := by norm_num
            · apply WithLp.ofLp_injective 2
              ext i
              fin_cases i <;> simp
        rw [hfix]
        exact isCompact_singleton
    · rw [hU₁_eq]
      refine isCompact_closure_image_ball_fin_two (R := 13) fun u hu ↦ ?_
      have hu4 : ‖u‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hi0 : |⟪legendreUnitL2 0, u⟫| ≤ 4 := by
        have h1 : |⟪legendreUnitL2 0, u⟫| ≤ ‖u‖ := by
          simpa [norm_legendreUnitL2] using abs_real_inner_le_norm (legendreUnitL2 0) u
        linarith
      have hi1 : |⟪legendreUnitL2 1, u⟫| ≤ 4 := by
        have h1 : |⟪legendreUnitL2 1, u⟫| ≤ ‖u‖ := by
          simpa [norm_legendreUnitL2] using abs_real_inner_le_norm (legendreUnitL2 1) u
        linarith
      calc
        ‖ceProj u‖
          ≤ |⟪legendreUnitL2 0, u⟫ + ⟪legendreUnitL2 1, u⟫ + 1| + |⟪legendreUnitL2 0, u⟫| :=
            norm_toLp_fin_two_le _ _
        _ ≤ |⟪legendreUnitL2 0, u⟫| + |⟪legendreUnitL2 1, u⟫| + 1 + |⟪legendreUnitL2 0, u⟫| := by
            have htri1 := abs_add_le (⟪legendreUnitL2 0, u⟫ + ⟪legendreUnitL2 1, u⟫) 1
            have htri2 := abs_add_le ⟪legendreUnitL2 0, u⟫ ⟪legendreUnitL2 1, u⟫
            rw [abs_one] at htri1
            linarith
        _ ≤ 13 := by linarith
  let H₁ : ℝ → E₂ → E₂ := fun t z ↦ WithLp.toLp 2 ![z.ofLp 0 + z.ofLp 1 + (1 - t), z.ofLp 0]
  have hadm₁ : Dynamics.IsCompactAdmissibleHomotopyOn H₁ (Metric.ball 0 4) := by
    refine ⟨Metric.isOpen_ball, ?_, ?_, ?_⟩
    · refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).continuousOn
      fin_cases i
      · dsimp
        have hc0 : Continuous fun p : ℝ × E₂ ↦ p.2.ofLp 0 :=
          (continuous_apply (0 : Fin 2)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
        have hc1 : Continuous fun p : ℝ × E₂ ↦ p.2.ofLp 1 :=
          (continuous_apply (1 : Fin 2)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
        exact (hc0.add hc1).add (continuous_const.sub continuous_fst)
      · dsimp
        exact (continuous_apply (0 : Fin 2)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    · refine isCompact_closure_image_ball_fin_two (R := 13) fun ⟨t, z⟩ ⟨ht, hz⟩ ↦ ?_
      have hz4 : ‖z‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz0 : |z.ofLp 0| ≤ 4 := by
        have h1 : |z.ofLp 0| ≤ ‖z‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z 0
        linarith
      have hz1 : |z.ofLp 1| ≤ 4 := by
        have h1 : |z.ofLp 1| ≤ ‖z‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z 1
        linarith
      have ht1 : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      calc
        ‖H₁ t z‖
          ≤ |z.ofLp 0 + z.ofLp 1 + (1 - t)| + |z.ofLp 0| := norm_toLp_fin_two_le _ _
        _ ≤ |z.ofLp 0| + |z.ofLp 1| + |1 - t| + |z.ofLp 0| := by
            have htri1 := abs_add_le (z.ofLp 0 + z.ofLp 1) (1 - t)
            have htri2 := abs_add_le (z.ofLp 0) (z.ofLp 1)
            linarith
        _ ≤ 13 := by linarith
    · let γ : ℝ → E₂ := fun t ↦ WithLp.toLp 2 ![-1 + t, -1 + t]
      have hγ_cont : Continuous γ := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
        fin_cases i <;> dsimp <;> exact continuous_const.add continuous_id
      have hfix : {z ∈ Metric.ball (0 : E₂) 4 | ∃ t ∈ Set.Icc (0 : ℝ) 1, H₁ t z = z} =
          γ '' Set.Icc (0 : ℝ) 1 := by
        ext z
        simp only [Set.mem_image]
        refine ⟨fun ⟨_, t, ht, htz⟩ ↦ ⟨t, ht, ?_⟩, fun ⟨t, ht, hγ⟩ ↦ ?_⟩
        · have h0 : z.ofLp 0 + z.ofLp 1 + (1 - t) = z.ofLp 0 := by
            simpa [H₁] using congrArg (fun w : E₂ ↦ w.ofLp 0) htz
          have h1 : z.ofLp 0 = z.ofLp 1 := by
            simpa [H₁] using congrArg (fun w : E₂ ↦ w.ofLp 1) htz
          apply WithLp.ofLp_injective 2
          ext i
          fin_cases i <;> simp [γ] <;> linarith
        · subst hγ
          refine ⟨?_, t, ht, ?_⟩
          · rw [Metric.mem_ball, dist_zero_right]
            have ht_abs : |-1 + t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
            calc
              ‖γ t‖ ≤ |-1 + t| + |-1 + t| := norm_toLp_fin_two_le _ _
              _ ≤ 2 := by linarith
              _ < 4 := by norm_num
          · apply WithLp.ofLp_injective 2
            ext i
            fin_cases i <;> simp [H₁, γ]; ring
      rw [hfix]
      exact isCompact_Icc.image hγ_cont
  let H₂ : ℝ → E₂ → E₂ := fun t z ↦
    WithLp.toLp 2 ![(1 + t) * z.ofLp 0 + (1 - t) * z.ofLp 1, (1 - t) * z.ofLp 0]
  have hadm₂ : Dynamics.IsCompactAdmissibleHomotopyOn H₂ (Metric.ball 0 4) := by
    refine ⟨Metric.isOpen_ball, ?_, ?_, ?_⟩
    · refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).continuousOn
      have hc0 : Continuous fun p : ℝ × E₂ ↦ p.2.ofLp 0 :=
        (continuous_apply (0 : Fin 2)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
      have hc1 : Continuous fun p : ℝ × E₂ ↦ p.2.ofLp 1 :=
        (continuous_apply (1 : Fin 2)).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
      fin_cases i
      · dsimp
        exact ((continuous_const.add continuous_fst).mul hc0).add
          ((continuous_const.sub continuous_fst).mul hc1)
      · dsimp
        exact (continuous_const.sub continuous_fst).mul hc0
    · refine isCompact_closure_image_ball_fin_two (R := 16) fun ⟨t, z⟩ ⟨ht, hz⟩ ↦ ?_
      have hz4 : ‖z‖ < 4 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz0 : |z.ofLp 0| ≤ 4 := by
        have h1 : |z.ofLp 0| ≤ ‖z‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z 0
        linarith
      have hz1 : |z.ofLp 1| ≤ 4 := by
        have h1 : |z.ofLp 1| ≤ ‖z‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) z 1
        linarith
      have h1pt : |1 + t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1mt : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      calc
        ‖H₂ t z‖
          ≤ |(1 + t) * z.ofLp 0 + (1 - t) * z.ofLp 1| + |(1 - t) * z.ofLp 0| :=
            norm_toLp_fin_two_le _ _
        _ ≤ |1 + t| * |z.ofLp 0| + |1 - t| * |z.ofLp 1| + |1 - t| * |z.ofLp 0| := by
            have htri := abs_add_le ((1 + t) * z.ofLp 0) ((1 - t) * z.ofLp 1)
            rw [abs_mul, abs_mul] at htri
            rw [abs_mul]
            linarith
        _ ≤ 16 := by
            nlinarith [abs_nonneg (1 + t), abs_nonneg (1 - t),
              abs_nonneg (z.ofLp 0), abs_nonneg (z.ofLp 1)]
    · have hfix : {z ∈ Metric.ball (0 : E₂) 4 | ∃ t ∈ Set.Icc (0 : ℝ) 1, H₂ t z = z} =
          ({0} : Set E₂) := by
        ext z
        simp only [Set.mem_singleton_iff]
        refine ⟨fun ⟨_, t, _, htz⟩ ↦ ?_, fun hz ↦ ?_⟩
        · have h0 : (1 + t) * z.ofLp 0 + (1 - t) * z.ofLp 1 = z.ofLp 0 := by
            simpa [H₂] using congrArg (fun w : E₂ ↦ w.ofLp 0) htz
          have h1 : (1 - t) * z.ofLp 0 = z.ofLp 1 := by
            simpa [H₂] using congrArg (fun w : E₂ ↦ w.ofLp 1) htz
          have hquad : (t ^ 2 - t + 1) * z.ofLp 0 = 0 := by
            calc
              (t ^ 2 - t + 1) * z.ofLp 0
                = ((1 + t) * z.ofLp 0 + (1 - t) * ((1 - t) * z.ofLp 0)) - z.ofLp 0 := by ring
              _ = ((1 + t) * z.ofLp 0 + (1 - t) * z.ofLp 1) - z.ofLp 0 := by rw [h1]
              _ = 0 := sub_eq_zero.mpr h0
          have hpos : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]
          have hz0 : z.ofLp 0 = 0 := (mul_eq_zero.mp hquad).resolve_left hpos.ne'
          have hz1 : z.ofLp 1 = 0 := by rw [← h1, hz0, mul_zero]
          apply WithLp.ofLp_injective 2
          ext i
          fin_cases i <;> simp [hz0, hz1]
        · subst hz
          refine ⟨Metric.mem_ball_self (by norm_num), 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
          apply WithLp.ofLp_injective 2
          ext i
          fin_cases i <;> simp [H₂]
      rw [hfix]
      exact isCompact_singleton
  have hhom₁ := Dynamics.leraySchauderIndex_homotopy hadm₁
  have hhom₂ := Dynamics.leraySchauderIndex_homotopy hadm₂
  have hH₁0 : H₁ 0 = fun z : E₂ ↦ WithLp.toLp 2 ![z.ofLp 0 + z.ofLp 1 + 1, z.ofLp 0] := by
    funext z
    simp [H₁]
  have hH₁1_H₂0 : H₁ 1 = H₂ 0 := by
    funext z
    apply WithLp.ofLp_injective 2
    ext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i <;>
      dsimp [H₁, H₂] <;>
      ring
  have hH₂1 : H₂ 1 = fun z : E₂ ↦ WithLp.toLp 2 ![2 * z.ofLp 0, 0] := by
    funext z
    apply WithLp.ofLp_injective 2
    ext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ Fin.elim0 k) j) i <;>
      dsimp [H₂] <;>
      ring
  rw [hH₁0, hH₁1_H₂0] at hhom₁
  rw [hH₂1] at hhom₂
  rw [hcomp_eq, hhom₁, hhom₂, leraySchauderIndex_counterexample_final_eq]
  decide

/-- **Sharpness of "Large Enough `n`" in `Theorem 5.3`**:
`arXiv:2406.12264v5` `Theorem 5.3` explicitly assumes *"for any choice of `n` (large enough)"*.
On `H = Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))` with `legendreGalerkinScheme`, the rank-2
continuous linear operator `counterexampleGalerkinOp` and right-hand side
`counterexampleGalerkinRHS = e₀` satisfy all seven clauses of `PaperGalerkinHypothesis` on
`Metric.ball 0 4` (with Leray–Schauder index `-1 ≠ 0`), admit a unique exact operator fixed point
`x* = -e₀ - e₁ ∈ Metric.ball 0 4`, yet for `n = 0` the Galerkin equation
`P₀ T(x₀) + P₀ f = x₀` has no solution in `H` (while `n ≥ 1` always succeeds). -/
theorem not_forall_n_exists_galerkinFixedPoint_counterexample :
    let H := Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))
    let e₀ : H := legendreUnitL2 0
    let e₁ : H := legendreUnitL2 1
    PaperGalerkinHypothesis (counterexampleGalerkinOp : H → H) counterexampleGalerkinRHS
        (Metric.ball 0 4) ∧
      (-e₀ - e₁ ∈ Metric.ball 0 4 ∧
        IsOperatorFixedPoint (counterexampleGalerkinOp : H → H) counterexampleGalerkinRHS
          (-e₀ - e₁) ∧
        ∀ x : H,
          IsOperatorFixedPoint (counterexampleGalerkinOp : H → H) counterexampleGalerkinRHS x →
            x = -e₀ - e₁) ∧
      (¬ ∃ x₀ : H,
        IsProjectedFixedPoint (legendreGalerkinScheme.proj 0)
          (counterexampleGalerkinOp : H → H) counterexampleGalerkinRHS x₀) ∧
      (¬ ∀ n : ℕ, ∃ x_n : H,
        IsProjectedFixedPoint (legendreGalerkinScheme.proj n)
          (counterexampleGalerkinOp : H → H) counterexampleGalerkinRHS x_n) := by
  intro H e₀ e₁
  have hmem_star : -e₀ - e₁ ∈ Metric.ball (0 : H) 4 := by
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖-e₀ - e₁‖ ≤ ‖-e₀‖ + ‖e₁‖ := norm_sub_le _ _
      _ = 2 := by
          dsimp [e₀, e₁]
          rw [norm_neg, norm_legendreUnitL2, norm_legendreUnitL2]
          norm_num
      _ < 4 := by norm_num
  have hfix_star : IsOperatorFixedPoint (counterexampleGalerkinOp : H → H)
      counterexampleGalerkinRHS (-e₀ - e₁) :=
    (isOperatorFixedPoint_iff _ _ _).mpr ((ce_exact_fixedPoint_iff (-e₀ - e₁)).mpr rfl)
  have huniq_star : ∀ x : H,
      IsOperatorFixedPoint (counterexampleGalerkinOp : H → H) counterexampleGalerkinRHS x →
        x = -e₀ - e₁ := fun x hx ↦
    (ce_exact_fixedPoint_iff x).mp ((isOperatorFixedPoint_iff _ _ _).mp hx)
  have hpaper : PaperGalerkinHypothesis (counterexampleGalerkinOp : H → H)
      counterexampleGalerkinRHS (Metric.ball 0 4) := by
    rw [paperGalerkinHypothesis_iff]
    refine ⟨isCompletelyContinuousOp_counterexampleGalerkinOp, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num),
      ⟨-e₀ - e₁, ⟨hmem_star, hfix_star⟩, fun y hy ↦ huniq_star y hy.2⟩,
      leraySchauderIndex_counterexample_ne_zero, counterexampleGalerkinOp.differentiable,
      fun v hv ↦ ?_⟩
    rw [counterexampleGalerkinOp.hasFDerivAt.fderiv] at hv
    exact counterexampleGalerkinOp_nonresonant v hv
  have hno0 : ¬ ∃ x₀ : H,
      IsProjectedFixedPoint (legendreGalerkinScheme.proj 0)
        (counterexampleGalerkinOp : H → H) counterexampleGalerkinRHS x₀ := by
    rintro ⟨x₀, hx₀⟩
    rw [isProjectedFixedPoint_iff] at hx₀
    have hproj_eq : ∀ u : H, legendreGalerkinScheme.proj 0 u = ⟪e₀, u⟫ • e₀ := fun u ↦ by
      simp [e₀]
    have hx₀_form : x₀ = ⟪e₀, x₀⟫ • e₀ := by
      have h1 := hx₀
      rw [hproj_eq, hproj_eq, ← add_smul] at h1
      have hi : ⟪e₀, counterexampleGalerkinOp x₀⟫ + ⟪e₀, counterexampleGalerkinRHS⟫ =
          ⟪e₀, x₀⟫ := by
        have h2 := congrArg (fun u : H ↦ ⟪e₀, u⟫) h1
        dsimp only [e₀] at h2 ⊢
        rw [real_inner_smul_right, legendreUnitL2_inner_eq] at h2
        simpa using h2
      rw [hi] at h1
      exact h1.symm
    have hi1 : ⟪e₁, x₀⟫ = 0 := by
      conv_lhs => rw [hx₀_form]
      dsimp only [e₀, e₁]
      rw [real_inner_smul_right, legendreUnitL2_inner_eq]
      simp
    have hstep := hx₀
    rw [hproj_eq, hproj_eq, inner_legendre0_counterexampleGalerkinOp, hi1, add_zero,
      counterexampleGalerkinRHS_def] at hstep
    change (⟪e₀, x₀⟫ • e₀ + ⟪e₀, e₀⟫ • e₀) = x₀ at hstep
    have hcontra : ⟪e₀, x₀⟫ + 1 = ⟪e₀, x₀⟫ := by
      have h2 := congrArg (fun u : H ↦ ⟪e₀, u⟫) hstep
      dsimp only [e₀] at h2 ⊢
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        legendreUnitL2_inner_eq] at h2
      simp at h2
    linarith
  exact ⟨hpaper, ⟨hmem_star, hfix_star, huniq_star⟩, hno0, fun hall ↦ hno0 (hall 0)⟩

/-- For every `n ≥ 1`, `-e₀ - e₁` belongs to `legendreGalerkinScheme.subspace n` and solves
`P_n T₀(x) + P_n f₀ = x`, showing that `Theorem 5.3` succeeds from `n ≥ 1` onward. -/
theorem exists_counterexampleGalerkinOp_fixedPoint_of_one_le :
    ∀ n ≥ 1, IsProjectedFixedPoint (legendreGalerkinScheme.proj n)
      (counterexampleGalerkinOp :
        Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) →
          Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)))
      counterexampleGalerkinRHS (-legendreUnitL2 0 - legendreUnitL2 1) := by
  intro n hn
  let H := Lp ℝ 2 (volume.restrict (Set.Icc (-1 : ℝ) 1))
  let e₀ : H := legendreUnitL2 0
  let e₁ : H := legendreUnitL2 1
  have hmem : -e₀ - e₁ ∈ legendreGalerkinScheme.subspace n := by
    rw [legendreGalerkinScheme_subspace]
    have h0 : e₀ ∈ Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ legendreUnitL2 k) :=
      Submodule.subset_span ⟨⟨0, Nat.succ_pos n⟩, rfl⟩
    have h1 : e₁ ∈ Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ legendreUnitL2 k) :=
      Submodule.subset_span ⟨⟨1, Nat.succ_lt_succ hn⟩, rfl⟩
    exact Submodule.sub_mem _ (Submodule.neg_mem _ h0) h1
  have hfix : counterexampleGalerkinOp (-e₀ - e₁) + counterexampleGalerkinRHS = -e₀ - e₁ :=
    (ce_exact_fixedPoint_iff (-e₀ - e₁)).mpr rfl
  rw [isProjectedFixedPoint_iff, ← map_add (legendreGalerkinScheme.proj n), hfix]
  exact legendreGalerkinScheme.proj_idem n (-e₀ - e₁) hmem

end CounterexampleGalerkin

/-! ### 2. Hilbert-Space `p = 2` Orthonormal Basis Instantiation -/

section HilbertOrthonormalGalerkin

/-- Orthogonal-projection `GalerkinProjectionScheme` induced by a complete orthonormal sequence
`e : ℕ → H` in a real Hilbert space `H` (`Section 5`, lines 511–513 of `arXiv:2406.12264v5`),
with uniform operator-norm bound `1`. -/
noncomputable def GalerkinProjectionScheme.ofOrthonormalBasis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℕ → H) (horth : Orthonormal ℝ e)
    (hdense : Dense (⋃ n : ℕ, (Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ e k) : Set H))) :
    GalerkinProjectionScheme H :=
  let _ := ‹CompleteSpace H›
  GalerkinProjectionScheme.ofNestedDense
    (fun n ↦ Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ e k))
    (fun _ ↦ FiniteDimensional.span_of_finite ℝ (Set.finite_range _))
    (fun _ _ hmn ↦ Submodule.span_mono <| by
      rintro _ ⟨k, rfl⟩
      exact ⟨⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_succ hmn)⟩, rfl⟩)
    (fun n ↦ ∑ k : Fin (n + 1), (innerSL ℝ (e k)).smulRight (e k))
    (fun n u ↦ by
      rw [sum_apply]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    (fun n y hy ↦ by
      have hinner : ∀ i j : ℕ, ⟪e i, e j⟫ = if i = j then 1 else 0 :=
        orthonormal_iff_ite.mp horth
      induction hy using Submodule.span_induction with
      | mem _ hmem =>
          rcases hmem with ⟨j, rfl⟩
          rw [sum_apply]
          simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
            hinner, Fin.val_eq_val, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2]
      | smul c _ _ ih => rw [map_smul, ih])
    1 zero_lt_one
    (fun n ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]
      have hinner : ∀ i j : ℕ, ⟪e i, e j⟫ = if i = j then 1 else 0 :=
        orthonormal_iff_ite.mp horth
      set Pu := (∑ k : Fin (n + 1), (innerSL ℝ (e k)).smulRight (e k)) u
      have hPu_eq : Pu = ∑ k : Fin (n + 1), ⟪e k, u⟫ • e k := by
        simp [Pu, sum_apply]
      have horth_sub : ⟪Pu, u - Pu⟫ = 0 := by
        rw [hPu_eq, sum_inner]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [real_inner_smul_left, inner_sub_right, inner_sum]
        simp only [real_inner_smul_right, hinner, Fin.val_eq_val,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          sub_self, mul_zero]
      have hpyth : ‖u‖ ^ 2 = ‖Pu‖ ^ 2 + ‖u - Pu‖ ^ 2 := by
        have h1 := norm_add_sq_real Pu (u - Pu)
        rw [add_sub_cancel, horth_sub] at h1
        linarith
      nlinarith [norm_nonneg Pu, norm_nonneg u, sq_nonneg ‖u - Pu‖])
    hdense

@[simp]
theorem GalerkinProjectionScheme.ofOrthonormalBasis_subspace {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℕ → H) (horth : Orthonormal ℝ e)
    (hdense : Dense (⋃ n : ℕ, (Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ e k) : Set H)))
    (n : ℕ) :
    (GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).subspace n =
      Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ e k) := by
  unfold GalerkinProjectionScheme.ofOrthonormalBasis
  exact GalerkinProjectionScheme.ofNestedDense_subspace _ _ _ _ _ _ _ _ _ _ n

@[simp]
theorem GalerkinProjectionScheme.ofOrthonormalBasis_proj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℕ → H) (horth : Orthonormal ℝ e)
    (hdense : Dense (⋃ n : ℕ, (Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ e k) : Set H)))
    (n : ℕ) :
    (GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).proj n =
      ∑ k : Fin (n + 1), (innerSL ℝ (e k)).smulRight (e k) := by
  unfold GalerkinProjectionScheme.ofOrthonormalBasis
  exact GalerkinProjectionScheme.ofNestedDense_proj _ _ _ _ _ _ _ _ _ _ n

@[simp]
theorem GalerkinProjectionScheme.ofOrthonormalBasis_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℕ → H) (horth : Orthonormal ℝ e)
    (hdense : Dense (⋃ n : ℕ, (Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ e k) : Set H))) :
    (GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).bound = 1 := by
  unfold GalerkinProjectionScheme.ofOrthonormalBasis
  exact GalerkinProjectionScheme.ofNestedDense_bound _ _ _ _ _ _ _ _ _ _

/-- Every finite-rank orthonormal-basis projection
`(GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).proj n` is self-adjoint. -/
theorem isSelfAdjoint_ofOrthonormalBasis_proj {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℕ → H) (horth : Orthonormal ℝ e)
    (hdense : Dense (⋃ n : ℕ, (Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ e k) : Set H)))
    (n : ℕ) :
    IsSelfAdjoint ((GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).proj n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  simp only [ContinuousLinearMap.coe_coe, GalerkinProjectionScheme.ofOrthonormalBasis_proj,
    sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm u (e k), mul_comm]

/-- **Hilbert-Space `p = 2` Orthonormal Basis Galerkin Convergence (`Section 5`, lines 511–513)**:
on any real Hilbert space `H` equipped with a complete orthonormal sequence `e : ℕ → H`, any
operator `T : H → H` satisfying `LocalGalerkinHypothesis T f xStar L` admits unique local
orthogonal-projection Galerkin fixed points `x_n ∈ span {e_0, ..., e_n}` converging to `xStar`. -/
theorem existsUnique_galerkinFixedPoint_of_orthonormalBasis {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℕ → H) (horth : Orthonormal ℝ e)
    (hdense : Dense (⋃ n : ℕ, (Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ e k) : Set H)))
    {T : H → H} {f xStar : H} {L : H →L[ℝ] H}
    (hloc : LocalGalerkinHypothesis T f xStar L) :
    ∃ (N : ℕ) (r C : ℝ) (x : ℕ → H),
      0 < r ∧ 0 < C ∧
      (∀ n ≥ N, x n ∈ Metric.closedBall xStar r ∧
        IsProjectedFixedPoint
          ((GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).proj n) T f (x n) ∧
        (∀ y ∈ Metric.closedBall xStar r,
          IsProjectedFixedPoint
            ((GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).proj n) T f y → y = x n) ∧
        ‖x n - xStar‖ ≤ C *
          ‖xStar - (GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).proj n xStar‖) ∧
      Tendsto x atTop (𝓝 xStar) :=
  existsUnique_galerkinFixedPoint_nhds_and_tendsto
    (GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense) hloc

/-- **Hilbert-Space `p = 2` Orthonormal Basis `(1 + ε_n)` Rate (`Theorem 5.3`, Part 2)**:
with self-adjoint orthogonal projections onto `span {e_0, ..., e_n}`, the local Galerkin solutions
satisfy the sharp `(1 + ε n)` error estimate `‖x n - xStar‖ ≤ (1 + ε n) * ‖xStar - P_n xStar‖`
with `ε n → 0`. -/
theorem existsUnique_galerkinFixedPoint_of_orthonormalBasis_one_add_eps {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : ℕ → H) (horth : Orthonormal ℝ e)
    (hdense : Dense (⋃ n : ℕ, (Submodule.span ℝ (Set.range fun k : Fin (n + 1) ↦ e k) : Set H)))
    {T : H → H} {f xStar : H} {L : H →L[ℝ] H}
    (hloc : LocalGalerkinHypothesis T f xStar L) :
    ∃ (N : ℕ) (r : ℝ) (ε : ℕ → ℝ) (x : ℕ → H),
      0 < r ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ n ≥ N, x n ∈ Metric.closedBall xStar r ∧
        IsProjectedFixedPoint
          ((GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).proj n) T f (x n) ∧
        (∀ y ∈ Metric.closedBall xStar r,
          IsProjectedFixedPoint
            ((GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).proj n) T f y →
            y = x n) ∧
        ‖x n - xStar‖ ≤ (1 + ε n) *
          ‖xStar - (GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense).proj n xStar‖) ∧
      Tendsto x atTop (𝓝 xStar) :=
  existsUnique_galerkinFixedPoint_hilbert_one_add_eps
    (GalerkinProjectionScheme.ofOrthonormalBasis e horth hdense)
    (isSelfAdjoint_ofOrthonormalBasis_proj e horth hdense) hloc

end HilbertOrthonormalGalerkin

/-! ### 3. Summable Polynomial Norm Bound Instantiation -/

section SummablePolyGalerkin

private lemma polyFunctional_bound_of_riesz {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q)
    (μ : Measure S) [IsFiniteMeasure μ]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) (ρ : Lp ℝ q μ)
    (hL_riesz : ∀ P : MvPolynomial (Fin d) ℝ, L_fun P = ∫ x : S, ρ x * (polyToLp p μ P) x ∂μ) :
    ∃ C : ℝ, ∀ P : MvPolynomial (Fin d) ℝ, |L_fun P| ≤ C * ‖polyToLp p μ P‖ := by
  refine ⟨‖ρ‖, fun P ↦ ?_⟩
  have hint : L_fun P = ∫ x : S, (polyToLp p μ P : S → ℝ) x * (1 : C(S, ℝ)) x * ρ x ∂μ := by
    rw [hL_riesz P]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm]
  rw [hint]
  have habs := abs_integral_mul_continuous_le (hpq := hpq) (polyToLp p μ P) (1 : C(S, ℝ)) ρ
  have h1 : ‖(1 : C(S, ℝ))‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp
  calc
    |∫ x : S, (polyToLp p μ P : S → ℝ) x * (1 : C(S, ℝ)) x * ρ x ∂μ|
      ≤ ‖polyToLp p μ P‖ * ‖ρ‖ * ‖(1 : C(S, ℝ))‖ := habs
    _ ≤ ‖polyToLp p μ P‖ * ‖ρ‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖ρ‖ * ‖polyToLp p μ P‖ := by ring

/-- `GalerkinProjectionScheme` on `Lp ℝ p μ` (`1 ≤ p < ∞`, `p.HolderConjugate q`) induced by an
orthogonal polynomial sequence `pSeq` with dense span, Riesz weight `ρ : Lp ℝ q μ`, and summable
norm ratio `∑' k, ‖p_k‖_∞ ‖p_k‖_p / |ℒ(p_k²)|` (`Section 5`, line 514 of `arXiv:2406.12264v5`). -/
noncomputable def GalerkinProjectionScheme.ofSummablePoly {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) (ρ : Lp ℝ q μ)
    (hL_riesz : ∀ P : MvPolynomial (Fin d) ℝ, L_fun P = ∫ x : S, ρ x * (polyToLp p μ P) x ∂μ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (horth : IsOrthogonalPolySeq L_fun pSeq)
    (hdense : Dense (⋃ n : ℕ, (polySpanSubmodule p μ pSeq n : Set (Lp ℝ p μ))))
    (hsum : Summable fun k : ℕ ↦
      ‖polyEvalCMap S (pSeq k)‖ * ‖polyToLp p μ (pSeq k)‖ / |L_fun (pSeq k ^ 2)|) :
    GalerkinProjectionScheme (Lp ℝ p μ) :=
  let hL_bound := polyFunctional_bound_of_riesz hpq μ L_fun ρ hL_riesz
  let hunif := uniformlyBounded_polyProj_of_summable hp_top μ L_fun hL_bound pSeq hsum
  GalerkinProjectionScheme.ofNestedDense
    (polySpanSubmodule p μ pSeq)
    (finiteDimensional_polySpanSubmodule p μ pSeq)
    (fun _ _ hnm ↦ polySpanSubmodule_mono p μ pSeq hnm)
    (polyProjCLM hp_top μ L_fun hL_bound pSeq)
    (fun n f ↦ by
      rw [polyProjCLM_apply]
      exact polyProj_mem hp_top μ L_fun hL_bound pSeq n f)
    (fun n g hg ↦ by
      rw [polyProjCLM_apply]
      exact polyProj_eq_self_of_mem_polySpanSubmodule hp_top μ L_fun hL_bound horth n hg)
    (Classical.choose hunif)
    (Classical.choose_spec hunif).1
    (Classical.choose_spec hunif).2
    hdense

@[simp]
theorem GalerkinProjectionScheme.ofSummablePoly_subspace {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) (ρ : Lp ℝ q μ)
    (hL_riesz : ∀ P : MvPolynomial (Fin d) ℝ, L_fun P = ∫ x : S, ρ x * (polyToLp p μ P) x ∂μ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (horth : IsOrthogonalPolySeq L_fun pSeq)
    (hdense : Dense (⋃ n : ℕ, (polySpanSubmodule p μ pSeq n : Set (Lp ℝ p μ))))
    (hsum : Summable fun k : ℕ ↦
      ‖polyEvalCMap S (pSeq k)‖ * ‖polyToLp p μ (pSeq k)‖ / |L_fun (pSeq k ^ 2)|)
    (n : ℕ) :
    (GalerkinProjectionScheme.ofSummablePoly hpq hp_top μ L_fun ρ hL_riesz pSeq horth hdense
      hsum).subspace n = polySpanSubmodule p μ pSeq n := by
  unfold GalerkinProjectionScheme.ofSummablePoly
  exact GalerkinProjectionScheme.ofNestedDense_subspace _ _ _ _ _ _ _ _ _ _ n

@[simp]
theorem GalerkinProjectionScheme.ofSummablePoly_proj_apply {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) (ρ : Lp ℝ q μ)
    (hL_riesz : ∀ P : MvPolynomial (Fin d) ℝ, L_fun P = ∫ x : S, ρ x * (polyToLp p μ P) x ∂μ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (horth : IsOrthogonalPolySeq L_fun pSeq)
    (hdense : Dense (⋃ n : ℕ, (polySpanSubmodule p μ pSeq n : Set (Lp ℝ p μ))))
    (hsum : Summable fun k : ℕ ↦
      ‖polyEvalCMap S (pSeq k)‖ * ‖polyToLp p μ (pSeq k)‖ / |L_fun (pSeq k ^ 2)|)
    (n : ℕ) (g : Lp ℝ p μ) :
    (GalerkinProjectionScheme.ofSummablePoly hpq hp_top μ L_fun ρ hL_riesz pSeq horth hdense
      hsum).proj n g =
      ∑ k : Fin (n + 1),
        ((∫ x : S, ρ x * (mulContinuousLp (polyEvalCMap S (pSeq k)) g) x ∂μ) /
          L_fun (pSeq k ^ 2)) • polyToLp p μ (pSeq k) := by
  have hext :
      (extendPolyFunctional hp_top μ L_fun
          (polyFunctional_bound_of_riesz hpq μ L_fun ρ hL_riesz) : Lp ℝ p μ → ℝ) =
        Lp.toDual ℝ μ q p ρ := by
    have : q.HolderConjugate p := hpq.symm
    refine (denseRange_polyToLp hp_top μ).equalizer
      (extendPolyFunctional hp_top μ L_fun
        (polyFunctional_bound_of_riesz hpq μ L_fun ρ hL_riesz)).continuous
      (Lp.toDual ℝ μ q p ρ).continuous (funext fun P ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [extendPolyFunctional_polyToLp, Lp.toDual_apply, hL_riesz P]
  have hproj :
      (GalerkinProjectionScheme.ofSummablePoly hpq hp_top μ L_fun ρ hL_riesz pSeq horth hdense
        hsum).proj n =
      polyProjCLM hp_top μ L_fun (polyFunctional_bound_of_riesz hpq μ L_fun ρ hL_riesz) pSeq n :=
    GalerkinProjectionScheme.ofNestedDense_proj _ _ _ _ _ _ _ _ _ _ n
  rw [hproj, polyProjCLM_apply, polyProj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [congrFun hext _, Lp.toDual_apply]

/-- **Summable Polynomial Norm Bound Galerkin Convergence (`Section 5`, line 514)**:
on `Lp ℝ p μ` (`1 ≤ p < ∞`, `p.HolderConjugate q`) with an orthogonal polynomial sequence `pSeq`
having dense span, Riesz weight `ρ : Lp ℝ q μ`, and summable norm ratio
`∑' k, ‖p_k‖_∞ ‖p_k‖_p / |ℒ(p_k²)|`, any operator `T : Lp ℝ p μ → Lp ℝ p μ` satisfying
`LocalGalerkinHypothesis T f xStar L` admits unique local Galerkin fixed points converging to
`xStar`. -/
theorem existsUnique_galerkinFixedPoint_of_summable_poly {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace S]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p.HolderConjugate q) (hp_top : p ≠ ∞)
    (μ : Measure S) [IsFiniteMeasure μ] [μ.WeaklyRegular]
    (L_fun : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) (ρ : Lp ℝ q μ)
    (hL_riesz : ∀ P : MvPolynomial (Fin d) ℝ, L_fun P = ∫ x : S, ρ x * (polyToLp p μ P) x ∂μ)
    (pSeq : ℕ → MvPolynomial (Fin d) ℝ) (horth : IsOrthogonalPolySeq L_fun pSeq)
    (hdense : Dense (⋃ n : ℕ, (polySpanSubmodule p μ pSeq n : Set (Lp ℝ p μ))))
    (hsum : Summable fun k : ℕ ↦
      ‖polyEvalCMap S (pSeq k)‖ * ‖polyToLp p μ (pSeq k)‖ / |L_fun (pSeq k ^ 2)|)
    {T : Lp ℝ p μ → Lp ℝ p μ} {f xStar : Lp ℝ p μ} {L : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hloc : LocalGalerkinHypothesis T f xStar L) :
    ∃ (N : ℕ) (r C : ℝ) (x : ℕ → Lp ℝ p μ),
      0 < r ∧ 0 < C ∧
      (∀ n ≥ N, x n ∈ Metric.closedBall xStar r ∧
        IsProjectedFixedPoint
          ((GalerkinProjectionScheme.ofSummablePoly hpq hp_top μ L_fun ρ hL_riesz pSeq horth
            hdense hsum).proj n) T f (x n) ∧
        (∀ y ∈ Metric.closedBall xStar r,
          IsProjectedFixedPoint
            ((GalerkinProjectionScheme.ofSummablePoly hpq hp_top μ L_fun ρ hL_riesz pSeq horth
              hdense hsum).proj n) T f y → y = x n) ∧
        ‖x n - xStar‖ ≤ C *
          ‖xStar -
            (GalerkinProjectionScheme.ofSummablePoly hpq hp_top μ L_fun ρ hL_riesz pSeq horth
              hdense hsum).proj n xStar‖) ∧
      Tendsto x atTop (𝓝 xStar) :=
  existsUnique_galerkinFixedPoint_nhds_and_tendsto
    (GalerkinProjectionScheme.ofSummablePoly hpq hp_top μ L_fun ρ hL_riesz pSeq horth hdense
      hsum)
    hloc

end SummablePolyGalerkin

end Papers.arxiv_2406_12264
