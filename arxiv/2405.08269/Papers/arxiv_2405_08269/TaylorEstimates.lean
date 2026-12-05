module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On saturation of the
   discrepancy principle for nonlinear Tikhonov regularization in Hilbert spaces",
   arXiv:2405.08269, https://arxiv.org/abs/2405.08269. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08269.Defs
public import Papers.arxiv_2405_08269.Linearized
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Taylor Remainder Estimates and Source-Condition Bounds

This module proves the nonlinear Taylor remainder estimates and discrepancy bounds under both
the local range factorization condition (`SatisfiesRangeCondition`) and local Lipschitz
continuity of the Fréchet derivative (`SatisfiesLipschitzFDeriv`) in `arXiv:2405.08269`,
including Lemma 3 (`source_condition_bounds_of_lipschitzFDeriv`).

## Main declarations

* `Papers.arxiv_2405_08269.fderiv_opNorm_le_of_rangeCondition`: uniform operator norm bound
  `‖F' x‖ ≤ ‖F' xDag‖ * (1 + kappa0 * rho)` on `Metric.ball xDag rho`.
* `Papers.arxiv_2405_08269.sub_linearizedMinimizer_norm_le_of_rangeCondition`: nonlinear vs.
  linearized error estimate `‖xAlpha - xHat‖ ≤ ((3 * rho / 2 + ‖xStar - xDag‖) * kappa0) *
  ‖xAlpha - xDag‖` under `SatisfiesRangeCondition`.
* `Papers.arxiv_2405_08269.taylor_remainder_norm_le_of_lipschitzFDeriv`: quadratic Taylor
  remainder bound `‖F x - F xDag - F' xDag (x - xDag)‖ ≤ (L / 2) * ‖x - xDag‖ ^ 2`.
* `Papers.arxiv_2405_08269.source_condition_bounds_of_lipschitzFDeriv`: the source-condition
  error and residual bounds `‖xAlpha - xDag‖ ≤ (delta + alpha * ‖u‖) / √(alpha * (1 - L * ‖u‖))`
  and `‖F xAlpha - yDelta‖ ≤ delta + 2 * alpha * ‖u‖`.
* `Papers.arxiv_2405_08269.sub_linearizedMinimizer_norm_le_of_lipschitzFDeriv`: the
  nonlinear-vs-linearized comparison estimate under Lipschitz Fréchet derivative.

## Source correspondence

* Lines 255–274 & 350–352 (`main.tex`):
  `fderiv_opNorm_le_of_rangeCondition`, `sub_linearizedMinimizer_norm_le_of_rangeCondition`.
* Lemma 3 (`\label{TRH:t22}`, `\eqref{TRH:f22}`, `main.tex`, lines 406–416):
  `source_condition_bounds_of_lipschitzFDeriv`.
* Equations `\eqref{TRH.12}` (`main.tex`, lines 435–446):
  `sub_linearizedMinimizer_norm_le_of_lipschitzFDeriv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08269

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Interval

section SegmentCalculus

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every convex combination `xDag + t • (x - xDag)` with `t ∈ [0, 1]` stays inside
`Metric.ball xDag rho` whenever `x ∈ Metric.ball xDag rho`. -/
theorem segment_mem_ball_of_mem_ball {xDag x : X} {rho t : ℝ}
    (hx : x ∈ Metric.ball xDag rho) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    xDag + t • (x - xDag) ∈ Metric.ball xDag rho := by
  rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
  have hdiff : xDag + t • (x - xDag) - xDag = t • (x - xDag) := by abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg ht0]
  calc t * ‖x - xDag‖ ≤ 1 * ‖x - xDag‖ :=
        mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ = ‖x - xDag‖ := one_mul _
    _ < rho := hx

/-- Directional derivative along the line segment `s ↦ xDag + s • (x - xDag)` at `t`. -/
theorem hasDerivAt_along_segment {F : X → Y} {F' : X → X →L[ℝ] Y} {xDag x : X} {t : ℝ}
    (hf : HasFDerivAt F (F' (xDag + t • (x - xDag))) (xDag + t • (x - xDag))) :
    HasDerivAt (fun s : ℝ ↦ F (xDag + s • (x - xDag)))
      (F' (xDag + t • (x - xDag)) (x - xDag)) t := by
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  have hline : HasDerivAt (fun s : ℝ ↦ xDag + s • (x - xDag)) (x - xDag) t := by
    simpa using (hid.smul_const (x - xDag)).const_add xDag
  exact hf.comp_hasDerivAt t hline

end SegmentCalculus

section RangeConditionBounds

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Uniform operator norm bound `‖F' x‖ ≤ ‖F' xDag‖ * (1 + kappa0 * rho)` on
`Metric.ball xDag rho` under `SatisfiesRangeCondition`. -/
theorem fderiv_opNorm_le_of_rangeCondition {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xDag x : X} {rho kappa0 : ℝ}
    (hrc : SatisfiesRangeCondition F F' domF xDag rho kappa0)
    (hx : x ∈ Metric.ball xDag rho) :
    ‖F' x‖ ≤ ‖F' xDag‖ * (1 + kappa0 * rho) := by
  rw [satisfiesRangeCondition_iff] at hrc
  rcases hrc with ⟨hrho, hkappa0, _, _, hfact⟩
  have hdag : xDag ∈ Metric.ball xDag rho := Metric.mem_ball_self hrho
  rcases hfact x hx xDag hdag with ⟨R, hRcomp, hRnorm⟩
  have hRle : ‖R‖ ≤ 1 + kappa0 * rho := by
    have h1 : ‖R‖ - ‖ContinuousLinearMap.id ℝ X‖ ≤ ‖R - ContinuousLinearMap.id ℝ X‖ :=
      norm_sub_norm_le R (ContinuousLinearMap.id ℝ X)
    have hid : ‖ContinuousLinearMap.id ℝ X‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hxdist : ‖x - xDag‖ ≤ rho := by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact hx.le
    rw [norm_sub_rev] at h1
    calc ‖R‖ ≤ ‖ContinuousLinearMap.id ℝ X‖ + ‖ContinuousLinearMap.id ℝ X - R‖ := by linarith
      _ ≤ 1 + kappa0 * ‖x - xDag‖ := by linarith
      _ ≤ 1 + kappa0 * rho := by gcongr
  rw [hRcomp]
  calc ‖(F' xDag).comp R‖ ≤ ‖F' xDag‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖F' xDag‖ * (1 + kappa0 * rho) :=
        mul_le_mul_of_nonneg_left hRle (norm_nonneg _)

/-- Lipschitz bound on `F'` on `Metric.ball xDag rho` deduced from `SatisfiesRangeCondition`. -/
theorem fderiv_sub_opNorm_le_of_rangeCondition {F : X → Y} {F' : X → X →L[ℝ] Y} {domF : Set X}
    {xDag x z : X} {rho kappa0 : ℝ}
    (hrc : SatisfiesRangeCondition F F' domF xDag rho kappa0)
    (hx : x ∈ Metric.ball xDag rho) (hz : z ∈ Metric.ball xDag rho) :
    ‖F' x - F' z‖ ≤ ‖F' xDag‖ * (1 + kappa0 * rho) * kappa0 * ‖x - z‖ := by
  have hC1 : ‖F' z‖ ≤ ‖F' xDag‖ * (1 + kappa0 * rho) :=
    fderiv_opNorm_le_of_rangeCondition hrc hz
  rw [satisfiesRangeCondition_iff] at hrc
  rcases hrc with ⟨_, _, _, _, hfact⟩
  rcases hfact x hx z hz with ⟨R, hRcomp, hRnorm⟩
  have hdiff : F' x - F' z = (F' z).comp (R - ContinuousLinearMap.id ℝ X) := by
    ext v
    simp [hRcomp, sub_apply]
  rw [hdiff]
  calc ‖(F' z).comp (R - ContinuousLinearMap.id ℝ X)‖
      ≤ ‖F' z‖ * ‖R - ContinuousLinearMap.id ℝ X‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖F' z‖ * ‖ContinuousLinearMap.id ℝ X - R‖ := by rw [norm_sub_rev]
    _ ≤ (‖F' xDag‖ * (1 + kappa0 * rho)) * (kappa0 * ‖x - z‖) :=
        mul_le_mul hC1 hRnorm (norm_nonneg _) (by positivity)
    _ = ‖F' xDag‖ * (1 + kappa0 * rho) * kappa0 * ‖x - z‖ := by ring

end RangeConditionBounds

section RangeConditionEstimates

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Nonlinear-vs-linearized discrepancy bound under `SatisfiesRangeCondition`:
`‖xAlpha - linearizedMinimizer (F' xDag) xStar xDag y yDelta alpha‖ ≤
  ((3 * rho / 2 + ‖xStar - xDag‖) * kappa0) * ‖xAlpha - xDag‖` and
`‖linearizedMinimizer (F' xDag) xStar xDag y yDelta alpha - xDag‖ ≤
  (1 + (3 * rho / 2 + ‖xStar - xDag‖) * kappa0) * ‖xAlpha - xDag‖`. -/
theorem sub_linearizedMinimizer_norm_le_of_rangeCondition {F : X → Y} {F' : X → X →L[ℝ] Y}
    {domF : Set X} {xStar xDag xAlpha : X} {y yDelta : Y} {rho kappa0 alpha : ℝ}
    (hrc : SatisfiesRangeCondition F F' domF xDag rho kappa0)
    (hy : F xDag = y) (halpha : 0 < alpha) (hxAlpha : xAlpha ∈ Metric.ball xDag rho)
    (heuler : (F' xAlpha).adjoint (F xAlpha - yDelta) + alpha • (xAlpha - xStar) = 0) :
    let C0 := (3 * rho / 2 + ‖xStar - xDag‖) * kappa0
    ‖xAlpha - linearizedMinimizer (F' xDag) xStar xDag y yDelta alpha‖ ≤
        C0 * ‖xAlpha - xDag‖ ∧
      ‖linearizedMinimizer (F' xDag) xStar xDag y yDelta alpha - xDag‖ ≤
        (1 + C0) * ‖xAlpha - xDag‖ := by
  intro C0
  have hrc' := (satisfiesRangeCondition_iff F F' domF xDag rho kappa0).1 hrc
  rcases hrc' with ⟨hrho, hkappa0, _, hfderiv_ball, hfact⟩
  set A := F' xDag
  set A_x := F' xAlpha
  have hdag : xDag ∈ Metric.ball xDag rho := Metric.mem_ball_self hrho
  -- Fundamental theorem of calculus for `F xAlpha - y - A (xAlpha - xDag)`.
  let g : ℝ → Y := fun t ↦ F' (xDag + t • (xAlpha - xDag)) (xAlpha - xDag) - A (xAlpha - xDag)
  have hg_cont : ContinuousOn g (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hlip :
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
          ‖g t - g s‖ ≤
            ‖F' xDag‖ * (1 + kappa0 * rho) * kappa0 * ‖xAlpha - xDag‖ ^ 2 * ‖t - s‖ := by
      intro t ht s hs
      have hbt := segment_mem_ball_of_mem_ball hxAlpha ht.1 ht.2
      have hbs := segment_mem_ball_of_mem_ball hxAlpha hs.1 hs.2
      have hd : g t - g s =
          (F' (xDag + t • (xAlpha - xDag)) - F' (xDag + s • (xAlpha - xDag))) (xAlpha - xDag) := by
        simp only [g, sub_apply]
        abel
      have hseg :
          (xDag + t • (xAlpha - xDag)) - (xDag + s • (xAlpha - xDag)) =
            (t - s) • (xAlpha - xDag) := by
        rw [sub_smul]
        abel
      rw [hd]
      calc ‖(F' (xDag + t • (xAlpha - xDag)) - F' (xDag + s • (xAlpha - xDag))) (xAlpha - xDag)‖
          ≤ ‖F' (xDag + t • (xAlpha - xDag)) - F' (xDag + s • (xAlpha - xDag))‖ *
              ‖xAlpha - xDag‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖F' xDag‖ * (1 + kappa0 * rho) * kappa0 *
              ‖(xDag + t • (xAlpha - xDag)) - (xDag + s • (xAlpha - xDag))‖) *
              ‖xAlpha - xDag‖ :=
            mul_le_mul_of_nonneg_right
              (fderiv_sub_opNorm_le_of_rangeCondition hrc hbt hbs) (norm_nonneg _)
        _ = ‖F' xDag‖ * (1 + kappa0 * rho) * kappa0 * ‖xAlpha - xDag‖ ^ 2 * ‖t - s‖ := by
            rw [hseg, norm_smul, Real.norm_eq_abs]
            ring
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    set L0 := ‖F' xDag‖ * (1 + kappa0 * rho) * kappa0 * ‖xAlpha - xDag‖ ^ 2
    have hL0 : 0 ≤ L0 := by positivity
    set K := L0 + 1
    have hK : 0 < K := by linarith
    refine ⟨ε / K, div_pos hε hK, fun s hs hdist ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev] at hdist ⊢
    calc ‖g t - g s‖
        ≤ L0 * ‖t - s‖ := hlip t ht s hs
      _ ≤ K * ‖t - s‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hftc : ∫ t in (0 : ℝ)..1, g t = F xAlpha - y - A (xAlpha - xDag) := by
    have hderiv :
        ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ F (xDag + s • (xAlpha - xDag)) - s • A (xAlpha - xDag))
            (g t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hbt := segment_mem_ball_of_mem_ball hxAlpha ht.1 ht.2
      have hdF := hasDerivAt_along_segment (hfderiv_ball _ hbt)
      have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      have hdL : HasDerivAt (fun s : ℝ ↦ s • A (xAlpha - xDag)) (A (xAlpha - xDag)) t := by
        simpa using hid.smul_const (A (xAlpha - xDag))
      exact hdF.sub hdL
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
    have heval :
        (F (xDag + (1 : ℝ) • (xAlpha - xDag)) - (1 : ℝ) • A (xAlpha - xDag)) -
          (F (xDag + (0 : ℝ) • (xAlpha - xDag)) - (0 : ℝ) • A (xAlpha - xDag)) =
        F xAlpha - y - A (xAlpha - xDag) := by
      have hx1 : xDag + (1 : ℝ) • (xAlpha - xDag) = xAlpha := by
        rw [one_smul]
        abel
      have hx0 : xDag + (0 : ℝ) • (xAlpha - xDag) = xDag := by
        rw [zero_smul, add_zero]
      rw [hx1, hx0, one_smul, zero_smul, sub_zero, hy]
      abel
    exact hint.trans heval
  -- Bound the first term `(alpha I + A* A)⁻¹ A* (F xAlpha - y - A (xAlpha - xDag))`.
  set T₁ : Y →L[ℝ] X := (tikhonovNormalInv A alpha).comp A.adjoint
  have hterm1 :
      ‖tikhonovNormalInv A alpha (A.adjoint (F xAlpha - y - A (xAlpha - xDag)))‖ ≤
        (1 / 2) * kappa0 * ‖xAlpha - xDag‖ ^ 2 := by
    have hcomm :
        T₁ (∫ t in (0 : ℝ)..1, g t) = ∫ t in (0 : ℝ)..1, T₁ (g t) :=
      (T₁.intervalIntegral_comp_comm hg_cont.intervalIntegrable).symm
    change ‖T₁ (F xAlpha - y - A (xAlpha - xDag))‖ ≤ _
    rw [← hftc, hcomm]
    have hpt :
        ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖T₁ (g t)‖ ≤ (kappa0 * ‖xAlpha - xDag‖ ^ 2) * t := by
      intro t ht
      have hbt := segment_mem_ball_of_mem_ball hxAlpha ht.1.le ht.2
      rcases hfact (xDag + t • (xAlpha - xDag)) hbt xDag hdag with ⟨R_t, hRt, hRtnorm⟩
      have hgt_eq :
          T₁ (g t) =
            ((tikhonovNormalInv A alpha).comp (A.adjoint.comp A))
              ((R_t - ContinuousLinearMap.id ℝ X) (xAlpha - xDag)) := by
        have hgt : g t = A ((R_t - ContinuousLinearMap.id ℝ X) (xAlpha - xDag)) := by
          simp only [g, hRt, A, ContinuousLinearMap.comp_apply, sub_apply, map_sub]
          abel
        simp only [T₁, ContinuousLinearMap.comp_apply, hgt]
      rw [hgt_eq]
      have hseg_norm : ‖(xDag + t • (xAlpha - xDag)) - xDag‖ = t * ‖xAlpha - xDag‖ := by
        have : (xDag + t • (xAlpha - xDag)) - xDag = t • (xAlpha - xDag) := by abel
        rw [this, norm_smul, Real.norm_of_nonneg ht.1.le]
      calc ‖((tikhonovNormalInv A alpha).comp (A.adjoint.comp A))
              ((R_t - ContinuousLinearMap.id ℝ X) (xAlpha - xDag))‖
          ≤ ‖(tikhonovNormalInv A alpha).comp (A.adjoint.comp A)‖ *
              ‖(R_t - ContinuousLinearMap.id ℝ X) (xAlpha - xDag)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (‖R_t - ContinuousLinearMap.id ℝ X‖ * ‖xAlpha - xDag‖) :=
            mul_le_mul (norm_tikhonovNormalInv_comp_adjoint_comp_le A halpha)
              (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * ((kappa0 * (t * ‖xAlpha - xDag‖)) * ‖xAlpha - xDag‖) := by
            rw [norm_sub_rev, hseg_norm] at hRtnorm
            gcongr
        _ = (kappa0 * ‖xAlpha - xDag‖ ^ 2) * t := by ring
    have hint_t : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        intro t _
        simpa using (hasDerivAt_pow 2 t).div_const 2
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (continuous_id.intervalIntegrable 0 1)
      linarith
    have hint_rhs :
        ∫ t in (0 : ℝ)..1, (kappa0 * ‖xAlpha - xDag‖ ^ 2) * t =
          (1 / 2) * kappa0 * ‖xAlpha - xDag‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, hint_t]
      ring
    have hint_int :
        IntervalIntegrable (fun t : ℝ ↦ (kappa0 * ‖xAlpha - xDag‖ ^ 2) * t) volume 0 1 :=
      (continuous_const.mul continuous_id').intervalIntegrable 0 1
    calc ‖∫ t in (0 : ℝ)..1, T₁ (g t)‖
        ≤ ∫ t in (0 : ℝ)..1, (kappa0 * ‖xAlpha - xDag‖ ^ 2) * t :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (ae_of_all _ hpt) hint_int
      _ = (1 / 2) * kappa0 * ‖xAlpha - xDag‖ ^ 2 := hint_rhs
  -- Bound the second term `(alpha I + A* A)⁻¹ (A_x* - A*) (yDelta - F xAlpha)`.
  rcases hfact xDag hdag xAlpha hxAlpha with ⟨R_0, hR0, hR0norm⟩
  have hterm2 :
      ‖tikhonovNormalInv A alpha ((A_x.adjoint - A.adjoint) (yDelta - F xAlpha))‖ ≤
        kappa0 * ‖xAlpha - xDag‖ * ‖xAlpha - xStar‖ := by
    have hadj_fact :
        (A_x.adjoint - A.adjoint) (yDelta - F xAlpha) =
          (ContinuousLinearMap.id ℝ X - R_0.adjoint) (A_x.adjoint (yDelta - F xAlpha)) := by
      have hA_eq : A = A_x.comp R_0 := hR0
      have hA_adj : A.adjoint = R_0.adjoint.comp A_x.adjoint := by
        rw [hA_eq, ContinuousLinearMap.adjoint_comp]
      simp [sub_apply, hA_adj, ContinuousLinearMap.comp_apply]
    have heuler_norm : ‖A_x.adjoint (yDelta - F xAlpha)‖ = alpha * ‖xAlpha - xStar‖ := by
      have h1 : A_x.adjoint (yDelta - F xAlpha) = alpha • (xAlpha - xStar) := by
        have hneg : A_x.adjoint (yDelta - F xAlpha) = -A_x.adjoint (F xAlpha - yDelta) := by
          rw [← map_neg, neg_sub]
        rw [hneg]
        exact (eq_neg_of_add_eq_zero_right heuler).symm
      rw [h1, norm_smul, Real.norm_of_nonneg halpha.le]
    have hR0adj : ‖ContinuousLinearMap.id ℝ X - R_0.adjoint‖ ≤ kappa0 * ‖xAlpha - xDag‖ := by
      have hsub_adj :
          ContinuousLinearMap.id ℝ X - R_0.adjoint =
            (ContinuousLinearMap.id ℝ X - R_0).adjoint := by
        rw [map_sub, ContinuousLinearMap.adjoint_id]
      rw [hsub_adj, ContinuousLinearMap.adjoint.norm_map]
      rw [norm_sub_rev xDag xAlpha] at hR0norm
      exact hR0norm
    rw [hadj_fact]
    calc ‖tikhonovNormalInv A alpha
            ((ContinuousLinearMap.id ℝ X - R_0.adjoint) (A_x.adjoint (yDelta - F xAlpha)))‖
        ≤ ‖tikhonovNormalInv A alpha‖ *
            ‖(ContinuousLinearMap.id ℝ X - R_0.adjoint) (A_x.adjoint (yDelta - F xAlpha))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ alpha⁻¹ * (‖ContinuousLinearMap.id ℝ X - R_0.adjoint‖ *
            ‖A_x.adjoint (yDelta - F xAlpha)‖) :=
          mul_le_mul (norm_tikhonovNormalInv_le A halpha)
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (inv_nonneg.2 halpha.le)
      _ ≤ alpha⁻¹ * ((kappa0 * ‖xAlpha - xDag‖) * (alpha * ‖xAlpha - xStar‖)) := by
          rw [heuler_norm]
          gcongr
      _ = kappa0 * ‖xAlpha - xDag‖ * ‖xAlpha - xStar‖ := by
          field_simp [halpha.ne']
  -- Combine both bounds using `‖xAlpha - xDag‖ < rho` and
  -- `‖xAlpha - xStar‖ ≤ rho + ‖xStar - xDag‖`.
  have hx_lt : ‖xAlpha - xDag‖ < rho := by
    rw [Metric.mem_ball, dist_eq_norm] at hxAlpha
    exact hxAlpha
  have hxstar_le : ‖xAlpha - xStar‖ ≤ rho + ‖xStar - xDag‖ := by
    calc ‖xAlpha - xStar‖ = ‖(xAlpha - xDag) - (xStar - xDag)‖ := by congr 1; abel
      _ ≤ ‖xAlpha - xDag‖ + ‖xStar - xDag‖ := norm_sub_le _ _
      _ ≤ rho + ‖xStar - xDag‖ := by linarith
  have hdecomp :=
    sub_linearizedMinimizer_eq (xDag := xDag) (y := y) (A := A) (A_x := A_x) halpha heuler
  have hbound1 :
      ‖xAlpha - linearizedMinimizer A xStar xDag y yDelta alpha‖ ≤ C0 * ‖xAlpha - xDag‖ := by
    rw [hdecomp]
    calc ‖-(tikhonovNormalInv A alpha (A.adjoint (F xAlpha - y - A (xAlpha - xDag)))) +
            tikhonovNormalInv A alpha ((A_x.adjoint - A.adjoint) (yDelta - F xAlpha))‖
        ≤ ‖-(tikhonovNormalInv A alpha (A.adjoint (F xAlpha - y - A (xAlpha - xDag))))‖ +
            ‖tikhonovNormalInv A alpha ((A_x.adjoint - A.adjoint) (yDelta - F xAlpha))‖ :=
          norm_add_le _ _
      _ = ‖tikhonovNormalInv A alpha (A.adjoint (F xAlpha - y - A (xAlpha - xDag)))‖ +
            ‖tikhonovNormalInv A alpha ((A_x.adjoint - A.adjoint) (yDelta - F xAlpha))‖ := by
          rw [norm_neg]
      _ ≤ (1 / 2) * kappa0 * ‖xAlpha - xDag‖ ^ 2 +
            kappa0 * ‖xAlpha - xDag‖ * ‖xAlpha - xStar‖ := add_le_add hterm1 hterm2
      _ ≤ (1 / 2) * kappa0 * (rho * ‖xAlpha - xDag‖) +
            kappa0 * ‖xAlpha - xDag‖ * (rho + ‖xStar - xDag‖) := by
          have hsq : ‖xAlpha - xDag‖ ^ 2 ≤ rho * ‖xAlpha - xDag‖ := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right hx_lt.le (norm_nonneg _)
          gcongr
      _ = C0 * ‖xAlpha - xDag‖ := by
          dsimp only [C0]
          ring
  refine ⟨hbound1, ?_⟩
  calc ‖linearizedMinimizer A xStar xDag y yDelta alpha - xDag‖
      = ‖(xAlpha - xDag) - (xAlpha - linearizedMinimizer A xStar xDag y yDelta alpha)‖ := by
        congr 1; abel
    _ ≤ ‖xAlpha - xDag‖ + ‖xAlpha - linearizedMinimizer A xStar xDag y yDelta alpha‖ :=
        norm_sub_le _ _
    _ ≤ ‖xAlpha - xDag‖ + C0 * ‖xAlpha - xDag‖ := by linarith
    _ = (1 + C0) * ‖xAlpha - xDag‖ := by ring

end RangeConditionEstimates

section LipschitzRemainder

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Quadratic Taylor remainder bound
`‖F x - F xDag - F' xDag (x - xDag)‖ ≤ (L / 2) * ‖x - xDag‖ ^ 2` for `x ∈ Metric.ball xDag rho`
under `SatisfiesLipschitzFDeriv`. -/
theorem taylor_remainder_norm_le_of_lipschitzFDeriv {F : X → Y} {F' : X → X →L[ℝ] Y}
    {domF : Set X} {xDag x : X} {rho L : ℝ}
    (hlip : SatisfiesLipschitzFDeriv F F' domF xDag rho L)
    (hx : x ∈ Metric.ball xDag rho) :
    ‖F x - F xDag - F' xDag (x - xDag)‖ ≤ (L / 2) * ‖x - xDag‖ ^ 2 := by
  have hlip' := (satisfiesLipschitzFDeriv_iff F F' domF xDag rho L).1 hlip
  rcases hlip' with ⟨hrho, hL, _, hfderiv_ball, hflip⟩
  have hdag : xDag ∈ Metric.ball xDag rho := Metric.mem_ball_self hrho
  let g : ℝ → Y := fun t ↦ F' (xDag + t • (x - xDag)) (x - xDag) - F' xDag (x - xDag)
  have hg_cont : ContinuousOn g (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one, Metric.continuousOn_iff]
    intro t ht ε hε
    set L0 := L * ‖x - xDag‖ ^ 2
    have hL0 : 0 ≤ L0 := by positivity
    set K := L0 + 1
    have hK : 0 < K := by linarith
    refine ⟨ε / K, div_pos hε hK, fun s hs hdist ↦ ?_⟩
    have hbt := segment_mem_ball_of_mem_ball hx ht.1 ht.2
    have hbs := segment_mem_ball_of_mem_ball hx hs.1 hs.2
    have hd : g t - g s =
        (F' (xDag + t • (x - xDag)) - F' (xDag + s • (x - xDag))) (x - xDag) := by
      simp only [g, sub_apply]
      abel
    have hseg :
        (xDag + t • (x - xDag)) - (xDag + s • (x - xDag)) = (t - s) • (x - xDag) := by
      rw [sub_smul]
      abel
    rw [dist_eq_norm, norm_sub_rev] at hdist ⊢
    rw [hd]
    calc ‖(F' (xDag + t • (x - xDag)) - F' (xDag + s • (x - xDag))) (x - xDag)‖
        ≤ ‖F' (xDag + t • (x - xDag)) - F' (xDag + s • (x - xDag))‖ * ‖x - xDag‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖(xDag + t • (x - xDag)) - (xDag + s • (x - xDag))‖) * ‖x - xDag‖ :=
          mul_le_mul_of_nonneg_right (hflip _ hbt _ hbs) (norm_nonneg _)
      _ = L0 * ‖t - s‖ := by
          rw [hseg, norm_smul, Real.norm_eq_abs]
          dsimp only [L0]
          ring
      _ ≤ K * ‖t - s‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  have hftc : ∫ t in (0 : ℝ)..1, g t = F x - F xDag - F' xDag (x - xDag) := by
    have hderiv :
        ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ F (xDag + s • (x - xDag)) - s • F' xDag (x - xDag))
            (g t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hbt := segment_mem_ball_of_mem_ball hx ht.1 ht.2
      have hdF := hasDerivAt_along_segment (hfderiv_ball _ hbt)
      have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
      have hdL : HasDerivAt (fun s : ℝ ↦ s • F' xDag (x - xDag)) (F' xDag (x - xDag)) t := by
        simpa using hid.smul_const (F' xDag (x - xDag))
      exact hdF.sub hdL
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable
    have heval :
        (F (xDag + (1 : ℝ) • (x - xDag)) - (1 : ℝ) • F' xDag (x - xDag)) -
          (F (xDag + (0 : ℝ) • (x - xDag)) - (0 : ℝ) • F' xDag (x - xDag)) =
        F x - F xDag - F' xDag (x - xDag) := by
      have hx1 : xDag + (1 : ℝ) • (x - xDag) = x := by
        rw [one_smul]
        abel
      have hx0 : xDag + (0 : ℝ) • (x - xDag) = xDag := by
        rw [zero_smul, add_zero]
      rw [hx1, hx0, one_smul, zero_smul, sub_zero]
      abel
    exact hint.trans heval
  rw [← hftc]
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, ‖g t‖ ≤ (L * ‖x - xDag‖ ^ 2) * t := by
    intro t ht
    have hbt := segment_mem_ball_of_mem_ball hx ht.1.le ht.2
    have hseg : (xDag + t • (x - xDag)) - xDag = t • (x - xDag) := by abel
    calc ‖g t‖ = ‖(F' (xDag + t • (x - xDag)) - F' xDag) (x - xDag)‖ := by
          simp only [g, sub_apply]
      _ ≤ ‖F' (xDag + t • (x - xDag)) - F' xDag‖ * ‖x - xDag‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖(xDag + t • (x - xDag)) - xDag‖) * ‖x - xDag‖ :=
          mul_le_mul_of_nonneg_right (hflip _ hbt _ hdag) (norm_nonneg _)
      _ = (L * ‖x - xDag‖ ^ 2) * t := by
          rw [hseg, norm_smul, Real.norm_of_nonneg ht.1.le]
          ring
  have hint_t : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      intro t _
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (continuous_id.intervalIntegrable 0 1)
    linarith
  have hint_rhs : ∫ t in (0 : ℝ)..1, (L * ‖x - xDag‖ ^ 2) * t = (L / 2) * ‖x - xDag‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, hint_t]
    ring
  have hint_int : IntervalIntegrable (fun t : ℝ ↦ (L * ‖x - xDag‖ ^ 2) * t) volume 0 1 :=
    (continuous_const.mul continuous_id').intervalIntegrable 0 1
  calc ‖∫ t in (0 : ℝ)..1, g t‖
      ≤ ∫ t in (0 : ℝ)..1, (L * ‖x - xDag‖ ^ 2) * t :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all _ hpt) hint_int
    _ = (L / 2) * ‖x - xDag‖ ^ 2 := hint_rhs

end LipschitzRemainder

section LipschitzFDerivEstimates

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Source-condition convergence and discrepancy bounds for Tikhonov regularization under
local Lipschitz continuity of `F'`: if `xStar - xDag = (F' xDag).adjoint u` with `L * ‖u‖ < 1`,
`xAlpha ∈ Metric.ball xDag rho` minimizes `tikhonovFunctional F xStar yDelta alpha` over `domF`,
and `‖yDelta - y‖ ≤ delta`, then
`‖xAlpha - xDag‖ ≤ (delta + alpha * ‖u‖) / Real.sqrt (alpha * (1 - L * ‖u‖))` and
`‖F xAlpha - yDelta‖ ≤ delta + 2 * alpha * ‖u‖`. -/
theorem source_condition_bounds_of_lipschitzFDeriv {F : X → Y} {F' : X → X →L[ℝ] Y}
    {domF : Set X} {xStar xDag xAlpha : X} {y yDelta : Y} {u : Y}
    {rho L delta alpha : ℝ}
    (hlip : SatisfiesLipschitzFDeriv F F' domF xDag rho L)
    (hy : F xDag = y) (halpha : 0 < alpha) (hdelta : 0 ≤ delta)
    (hyDelta : ‖yDelta - y‖ ≤ delta)
    (hmin : IsTikhonovMinimizer F domF xStar yDelta alpha xAlpha)
    (hxAlpha : xAlpha ∈ Metric.ball xDag rho)
    (hsrc : xStar - xDag = (F' xDag).adjoint u)
    (hLu : L * ‖u‖ < 1) :
    ‖xAlpha - xDag‖ ≤ (delta + alpha * ‖u‖) / Real.sqrt (alpha * (1 - L * ‖u‖)) ∧
      ‖F xAlpha - yDelta‖ ≤ delta + 2 * alpha * ‖u‖ := by
  have hlip' := (satisfiesLipschitzFDeriv_iff F F' domF xDag rho L).1 hlip
  rcases hlip' with ⟨hrho, hL, hdom, _, _⟩
  have hdag_dom : xDag ∈ domF := hdom (Metric.mem_ball_self hrho)
  have hJle := ((isTikhonovMinimizer_iff F domF xStar yDelta alpha xAlpha).1 hmin).2 xDag hdag_dom
  simp only [tikhonovFunctional_apply, hy] at hJle
  have hy_sq : ‖y - yDelta‖ ^ 2 ≤ delta ^ 2 := by
    rw [norm_sub_rev]
    exact (sq_le_sq₀ (norm_nonneg _) hdelta).2 hyDelta
  have hx_expand :
      ‖xAlpha - xStar‖ ^ 2 =
        ‖xAlpha - xDag‖ ^ 2 + ‖xDag - xStar‖ ^ 2 - 2 * ⟪xAlpha - xDag, xStar - xDag⟫_ℝ := by
    have : xAlpha - xStar = (xAlpha - xDag) - (xStar - xDag) := by abel
    rw [this, norm_sub_sq_real, norm_sub_rev xDag xStar]
    ring
  have hinner_src :
      ⟪xAlpha - xDag, xStar - xDag⟫_ℝ ≤
        ‖F xAlpha - yDelta‖ * ‖u‖ + delta * ‖u‖ + (L / 2) * ‖u‖ * ‖xAlpha - xDag‖ ^ 2 := by
    rw [hsrc, ContinuousLinearMap.adjoint_inner_right]
    have hsplit :
        F' xDag (xAlpha - xDag) =
          (F xAlpha - yDelta) + (yDelta - y) - (F xAlpha - F xDag - F' xDag (xAlpha - xDag)) := by
      rw [hy]
      abel
    rw [hsplit, inner_sub_left, inner_add_left]
    have h1 : ⟪F xAlpha - yDelta, u⟫_ℝ ≤ ‖F xAlpha - yDelta‖ * ‖u‖ := real_inner_le_norm _ _
    have h2 : ⟪yDelta - y, u⟫_ℝ ≤ delta * ‖u‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hyDelta (norm_nonneg _))
    have h3 :
        -⟪F xAlpha - F xDag - F' xDag (xAlpha - xDag), u⟫_ℝ ≤
          (L / 2) * ‖u‖ * ‖xAlpha - xDag‖ ^ 2 := by
      calc -⟪F xAlpha - F xDag - F' xDag (xAlpha - xDag), u⟫_ℝ
          ≤ ‖F xAlpha - F xDag - F' xDag (xAlpha - xDag)‖ * ‖u‖ :=
            (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ((L / 2) * ‖xAlpha - xDag‖ ^ 2) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (taylor_remainder_norm_le_of_lipschitzFDeriv hlip hxAlpha) (norm_nonneg _)
        _ = (L / 2) * ‖u‖ * ‖xAlpha - xDag‖ ^ 2 := by ring
    linarith
  have hquad :
      (‖F xAlpha - yDelta‖ - alpha * ‖u‖) ^ 2 + alpha * (1 - L * ‖u‖) * ‖xAlpha - xDag‖ ^ 2 ≤
        (delta + alpha * ‖u‖) ^ 2 := by
    nlinarith [sq_nonneg ‖xAlpha - xDag‖]
  have h1Lu : 0 < 1 - L * ‖u‖ := by linarith
  have hdenom_pos : 0 < Real.sqrt (alpha * (1 - L * ‖u‖)) := Real.sqrt_pos.2 (by positivity)
  have hnonneg_quad : 0 ≤ alpha * (1 - L * ‖u‖) * ‖xAlpha - xDag‖ ^ 2 := by positivity
  have hrhs_nonneg : 0 ≤ delta + alpha * ‖u‖ := by positivity
  refine ⟨?_, ?_⟩
  · have hx_sq :
        alpha * (1 - L * ‖u‖) * ‖xAlpha - xDag‖ ^ 2 ≤ (delta + alpha * ‖u‖) ^ 2 := by
      nlinarith [sq_nonneg (‖F xAlpha - yDelta‖ - alpha * ‖u‖)]
    rw [le_div_iff₀ hdenom_pos, ← sq_le_sq₀ (by positivity) hrhs_nonneg, mul_pow,
      Real.sq_sqrt (by positivity)]
    linarith
  · have hres_sq : (‖F xAlpha - yDelta‖ - alpha * ‖u‖) ^ 2 ≤ (delta + alpha * ‖u‖) ^ 2 := by
      linarith
    have hres_le : ‖F xAlpha - yDelta‖ - alpha * ‖u‖ ≤ delta + alpha * ‖u‖ := by
      nlinarith
    linarith

/-- Nonlinear-vs-linearized discrepancy estimate under `SatisfiesLipschitzFDeriv` and the
source condition `xStar - xDag = (F' xDag).adjoint u`. -/
theorem sub_linearizedMinimizer_norm_le_of_lipschitzFDeriv {F : X → Y} {F' : X → X →L[ℝ] Y}
    {domF : Set X} {xStar xDag xAlpha : X} {y yDelta : Y} {u : Y}
    {rho L delta alpha : ℝ}
    (hlip : SatisfiesLipschitzFDeriv F F' domF xDag rho L)
    (hy : F xDag = y) (halpha : 0 < alpha) (hdelta : 0 ≤ delta)
    (hyDelta : ‖yDelta - y‖ ≤ delta)
    (hmin : IsTikhonovMinimizer F domF xStar yDelta alpha xAlpha)
    (hxAlpha : xAlpha ∈ Metric.ball xDag rho)
    (hsrc : xStar - xDag = (F' xDag).adjoint u)
    (hLu : L * ‖u‖ < 1) :
    ‖xAlpha - linearizedMinimizer (F' xDag) xStar xDag y yDelta alpha‖ ≤
      (L * (delta + alpha * ‖u‖) / (4 * alpha * Real.sqrt (1 - L * ‖u‖)) +
        L * (delta + 2 * alpha * ‖u‖) / alpha) * ‖xAlpha - xDag‖ := by
  have hlip' := (satisfiesLipschitzFDeriv_iff F F' domF xDag rho L).1 hlip
  rcases hlip' with ⟨hrho, hL, hdom, hfderiv_ball, hflip⟩
  set A := F' xDag
  set A_x := F' xAlpha
  have hdag : xDag ∈ Metric.ball xDag rho := Metric.mem_ball_self hrho
  have heuler :=
    euler_equation_of_isTikhonovMinimizer hdom hxAlpha hmin (hfderiv_ball xAlpha hxAlpha)
  have hdecomp :=
    sub_linearizedMinimizer_eq (xDag := xDag) (y := y) (A := A) (A_x := A_x) halpha heuler
  rcases source_condition_bounds_of_lipschitzFDeriv hlip hy halpha hdelta hyDelta hmin hxAlpha
    hsrc hLu with ⟨hx_bound, hres_bound⟩
  have hterm1 :
      ‖tikhonovNormalInv A alpha (A.adjoint (F xAlpha - y - A (xAlpha - xDag)))‖ ≤
        (L * (delta + alpha * ‖u‖) / (4 * alpha * Real.sqrt (1 - L * ‖u‖))) *
          ‖xAlpha - xDag‖ := by
    have h1 :
        ‖((tikhonovNormalInv A alpha).comp A.adjoint) (F xAlpha - y - A (xAlpha - xDag))‖ ≤
          (1 / (2 * Real.sqrt alpha)) * ((L / 2) * ‖xAlpha - xDag‖ ^ 2) := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [← hy]
      exact mul_le_mul (norm_tikhonovNormalInv_comp_adjoint_le A halpha)
        (taylor_remainder_norm_le_of_lipschitzFDeriv hlip hxAlpha) (norm_nonneg _) (by positivity)
    have h1Lu : 0 < 1 - L * ‖u‖ := by linarith
    have hsq_split :
        Real.sqrt (alpha * (1 - L * ‖u‖)) = Real.sqrt alpha * Real.sqrt (1 - L * ‖u‖) :=
      Real.sqrt_mul halpha.le (1 - L * ‖u‖)
    calc ‖tikhonovNormalInv A alpha (A.adjoint (F xAlpha - y - A (xAlpha - xDag)))‖
        ≤ (1 / (2 * Real.sqrt alpha)) * ((L / 2) * (‖xAlpha - xDag‖ * ‖xAlpha - xDag‖)) := by
          simpa [ContinuousLinearMap.comp_apply, sq] using h1
      _ ≤ (1 / (2 * Real.sqrt alpha)) *
            ((L / 2) * (((delta + alpha * ‖u‖) / Real.sqrt (alpha * (1 - L * ‖u‖))) *
              ‖xAlpha - xDag‖)) := by
          gcongr
      _ = (L * (delta + alpha * ‖u‖) / (4 * alpha * Real.sqrt (1 - L * ‖u‖))) *
            ‖xAlpha - xDag‖ := by
          rw [hsq_split]
          have hs1 : Real.sqrt alpha ≠ 0 := (Real.sqrt_pos.2 halpha).ne'
          have hs2 : Real.sqrt (1 - L * ‖u‖) ≠ 0 := (Real.sqrt_pos.2 h1Lu).ne'
          field_simp [hs1, hs2, halpha.ne']
          rw [Real.sq_sqrt halpha.le]
          ring
  have hterm2 :
      ‖tikhonovNormalInv A alpha ((A_x.adjoint - A.adjoint) (yDelta - F xAlpha))‖ ≤
        (L * (delta + 2 * alpha * ‖u‖) / alpha) * ‖xAlpha - xDag‖ := by
    have hadj_norm : ‖A_x.adjoint - A.adjoint‖ ≤ L * ‖xAlpha - xDag‖ := by
      rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
      exact hflip xAlpha hxAlpha xDag hdag
    have hres_rev : ‖yDelta - F xAlpha‖ ≤ delta + 2 * alpha * ‖u‖ := by
      rw [norm_sub_rev]
      exact hres_bound
    calc ‖tikhonovNormalInv A alpha ((A_x.adjoint - A.adjoint) (yDelta - F xAlpha))‖
        ≤ ‖tikhonovNormalInv A alpha‖ *
            ‖(A_x.adjoint - A.adjoint) (yDelta - F xAlpha)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ alpha⁻¹ * (‖A_x.adjoint - A.adjoint‖ * ‖yDelta - F xAlpha‖) :=
          mul_le_mul (norm_tikhonovNormalInv_le A halpha)
            (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (inv_nonneg.2 halpha.le)
      _ ≤ alpha⁻¹ * ((L * ‖xAlpha - xDag‖) * (delta + 2 * alpha * ‖u‖)) := by
          gcongr
      _ = (L * (delta + 2 * alpha * ‖u‖) / alpha) * ‖xAlpha - xDag‖ := by
          field_simp [halpha.ne']
  rw [hdecomp]
  calc ‖-(tikhonovNormalInv A alpha (A.adjoint (F xAlpha - y - A (xAlpha - xDag)))) +
          tikhonovNormalInv A alpha ((A_x.adjoint - A.adjoint) (yDelta - F xAlpha))‖
      ≤ ‖-(tikhonovNormalInv A alpha (A.adjoint (F xAlpha - y - A (xAlpha - xDag))))‖ +
          ‖tikhonovNormalInv A alpha ((A_x.adjoint - A.adjoint) (yDelta - F xAlpha))‖ :=
        norm_add_le _ _
    _ = ‖tikhonovNormalInv A alpha (A.adjoint (F xAlpha - y - A (xAlpha - xDag)))‖ +
          ‖tikhonovNormalInv A alpha ((A_x.adjoint - A.adjoint) (yDelta - F xAlpha))‖ := by
        rw [norm_neg]
    _ ≤ (L * (delta + alpha * ‖u‖) / (4 * alpha * Real.sqrt (1 - L * ‖u‖))) * ‖xAlpha - xDag‖ +
          (L * (delta + 2 * alpha * ‖u‖) / alpha) * ‖xAlpha - xDag‖ :=
        add_le_add hterm1 hterm2
    _ = (L * (delta + alpha * ‖u‖) / (4 * alpha * Real.sqrt (1 - L * ‖u‖)) +
          L * (delta + 2 * alpha * ‖u‖) / alpha) * ‖xAlpha - xDag‖ := by ring

end LipschitzFDerivEstimates

end Papers.arxiv_2405_08269
