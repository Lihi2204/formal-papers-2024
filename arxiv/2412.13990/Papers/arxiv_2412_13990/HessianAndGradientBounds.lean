module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Alimisis, Bart Vandereycken, "A
   geodesic convexity-like structure for the polar decomposition of a square matrix",
   arXiv:2412.13990, https://arxiv.org/abs/2412.13990. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2412_13990.CanonicalForm
public import Papers.arxiv_2412_13990.OrthogonalComponents
public import Papers.arxiv_2412_13990.OrthogonalDistanceBounds
public import Papers.arxiv_2412_13990.OrthogonalGeometry
public import Papers.arxiv_2412_13990.OrthogonalLogarithm
public import Papers.arxiv_2412_13990.ProcrustesLandscape
public import Papers.arxiv_2412_13990.Smoothness

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Riemannian Hessian Bounds, Quadratic Descent, Gradient Norm Bound, and Non-Convexity

This module formalizes the remaining Section 4 results of Alimisis and Vandereycken
(`arXiv:2412.13990`): the Riemannian Hessian quadratic and operator norm bounds of Proposition
7, the quadratic descent inequalities, Lemma 8 bounding $\|\Omega\|_2 \le
\sigma_{\max}(C)$, and the $2 \times 2$ non-convexity remark (lines 629–666).

## Main declarations

* `Papers.arxiv_2412_13990.procrustesHess_inner_le`,
  `Papers.arxiv_2412_13990.procrustesProjectedHess_norm_le`: Proposition 7 Hessian bounds.
* `Papers.arxiv_2412_13990.procrustes_descent_inequality`,
  `Papers.arxiv_2412_13990.procrustes_grad_norm_sq_le`: quadratic descent inequalities.
* `Papers.arxiv_2412_13990.procrustesGrad_l2_opNorm_le`: Lemma 8.
* `Papers.arxiv_2412_13990.n_pi_eq_zero_of_mul_eq_exp`: absence of $-1$ eigenvalues for
  $\exp(\Omega)$ when $\|\Omega\|_2 \le 1$.
* `Papers.arxiv_2412_13990.procrustes_nonconvex_fin_two`: $2 \times 2$ negative-definite
  Riemannian Hessian counterexample inside the injectivity domain (Remark, lines 629–666).

## Source correspondence

* `main.tex` Section 4 (`\label{eq:smoothness_1}`, Remark at lines 629–666).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_13990

section HessianAndGradientBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma abs_trace_mul_mul_transpose_le (M Ω : Matrix n n ℝ) :
    |Matrix.trace (M * (Ω * Ωᵀ))| ≤ sigmaMax M * ‖Ω‖ ^ 2 := by
  have htr : Matrix.trace (M * (Ω * Ωᵀ)) = Inner.inner ℝ Ω (M * Ω) := by
    rw [frobenius_inner_eq_trace_transpose_mul, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (M * Ω) Ωᵀ]
  rw [htr]
  calc
    |Inner.inner ℝ Ω (M * Ω)| ≤ ‖Ω‖ * ‖M * Ω‖ := abs_real_inner_le_norm Ω (M * Ω)
    _ ≤ ‖Ω‖ * (sigmaMax M * ‖Ω‖) := by
      gcongr
      exact frobenius_norm_mul_le_sigmaMax_mul M Ω
    _ = sigmaMax M * ‖Ω‖ ^ 2 := by ring

/-- Proposition 7 (`\label{prop:smoothness}`, Riemannian Hessian quadratic bound, lines 603–621):
for every $X \in \mathbb{O}(n)$ and tangent vector $\dot{X} \in T_X \mathbb{O}(n)$,
$$|\langle \dot{X}, \mathrm{Hess}\,f(X)[\dot{X}] \rangle| \leq \sigma_{\max}(C) \|\dot{X}\|_F^2.$$
-/
theorem procrustesHess_inner_le (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    {V : Matrix n n ℝ} (hV : IsOrthTangent X V) :
    |Matrix.trace (Vᵀ * procrustesHess C X V)| ≤ sigmaMax C * ‖V‖ ^ 2 := by
  rw [procrustesHess_quadratic_form C X hV]
  let Ω := (X : Matrix n n ℝ)ᵀ * V
  have hΩ_norm : ‖Ω‖ = ‖V‖ := by
    dsimp only [Ω]
    rw [show (X : Matrix n n ℝ)ᵀ = ((X⁻¹ : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) from rfl,
      frobenius_norm_mul_left_orth X⁻¹]
  calc
    |Matrix.trace (C * (X : Matrix n n ℝ) * (Ω * Ωᵀ))|
      ≤ sigmaMax (C * (X : Matrix n n ℝ)) * ‖Ω‖ ^ 2 := abs_trace_mul_mul_transpose_le _ Ω
    _ = sigmaMax C * ‖V‖ ^ 2 := by rw [sigmaMax_mul_orth C X, hΩ_norm]

/-- Operator norm bound on the repaired Riemannian Hessian `procrustesProjectedHess`: for every
$V \in T_X \mathbb{O}(n)$,
$\|\mathrm{Hess}\,f(X)[V]\|_F \leq \sigma_{\max}(C) \|V\|_F$. -/
theorem procrustesProjectedHess_norm_le (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ)
    {V : Matrix n n ℝ} (hV : IsOrthTangent X V) :
    ‖procrustesProjectedHess C X V‖ ≤ sigmaMax C * ‖V‖ := by
  let H : Matrix n n ℝ → Matrix n n ℝ := procrustesProjectedHess C X
  have hH_tan : ∀ U, IsOrthTangent X (H U) := fun U ↦ procrustesProjectedHess_mem_tangent C X U
  have hquad : ∀ U, IsOrthTangent X U → |Inner.inner ℝ U (H U)| ≤ sigmaMax C * ‖U‖ ^ 2 := by
    intro U hU
    rw [procrustesProjectedHess_inner_eq C X hU, frobenius_inner_eq_trace_transpose_mul]
    exact procrustesHess_inner_le C X hU
  by_cases hHV : H V = 0
  · change ‖H V‖ ≤ sigmaMax C * ‖V‖
    rw [hHV, norm_zero]
    exact mul_nonneg (sigmaMax_nonneg C) (norm_nonneg V)
  · by_cases hV0 : V = 0
    · subst hV0
      have h0 : H 0 = 0 := by
        have h1 := procrustesProjectedHess_smul C X 0 0
        simpa [H] using h1
      change ‖H 0‖ ≤ sigmaMax C * ‖(0 : Matrix n n ℝ)‖
      rw [h0, norm_zero, mul_zero]
    · have hV_pos : 0 < ‖V‖ := norm_pos_iff.mpr hV0
      have hHV_pos : 0 < ‖H V‖ := norm_pos_iff.mpr hHV
      let t : ℝ := Real.sqrt (‖H V‖ / ‖V‖)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hHV_pos hV_pos)
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have ht_sq : t ^ 2 = ‖H V‖ / ‖V‖ := Real.sq_sqrt (div_nonneg hHV_pos.le hV_pos.le)
      let U₁ := t • V + t⁻¹ • H V
      let U₂ := t • V - t⁻¹ • H V
      have hU₁ : IsOrthTangent X U₁ := (hV.smul t).add ((hH_tan V).smul t⁻¹)
      have hU₂ : IsOrthTangent X U₂ := by
        have hneg : IsOrthTangent X (-(t⁻¹ • H V)) := by
          simpa using (hH_tan V).smul (-t⁻¹)
        simpa [U₂, sub_eq_add_neg] using (hV.smul t).add hneg
      have hpol : 4 * Inner.inner ℝ (H V) (H V) =
          Inner.inner ℝ U₁ (H U₁) - Inner.inner ℝ U₂ (H U₂) := by
        have hHU₁ : H U₁ = t • H V + t⁻¹ • H (H V) := by
          dsimp only [H, U₁]
          rw [procrustesProjectedHess_add, procrustesProjectedHess_smul,
            procrustesProjectedHess_smul]
        have hHU₂ : H U₂ = t • H V - t⁻¹ • H (H V) := by
          have heq : U₂ = t • V + (-t⁻¹) • H V := by
            dsimp only [U₂]; rw [neg_smul, sub_eq_add_neg]
          dsimp only [H]
          rw [heq, procrustesProjectedHess_add, procrustesProjectedHess_smul,
            procrustesProjectedHess_smul, neg_smul, ← sub_eq_add_neg]
        have hsymm1 : Inner.inner ℝ (H V) (H V) = Inner.inner ℝ V (H (H V)) :=
          procrustesProjectedHess_symm C X hV (hH_tan V)
        rw [hHU₁, hHU₂]
        dsimp only [U₁, U₂]
        simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
        have hsl : ∀ (c : ℝ) (A B : Matrix n n ℝ),
            Inner.inner ℝ (c • A) B = c * Inner.inner ℝ A B := fun c A B ↦ by
          rw [frobenius_inner_eq_trace_transpose_mul, Matrix.transpose_smul, Matrix.smul_mul,
            Matrix.trace_smul, smul_eq_mul, ← frobenius_inner_eq_trace_transpose_mul]
        have hsr : ∀ (c : ℝ) (A B : Matrix n n ℝ),
            Inner.inner ℝ A (c • B) = c * Inner.inner ℝ A B := fun c A B ↦ by
          rw [frobenius_inner_eq_trace_transpose_mul, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, ← frobenius_inner_eq_trace_transpose_mul]
        simp only [hsl, hsr]
        have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht_ne
        have htt' : t⁻¹ * t = 1 := inv_mul_cancel₀ ht_ne
        have hstep1 :
            t * (t * Inner.inner ℝ V (H V)) + t⁻¹ * (t * Inner.inner ℝ (H V) (H V)) +
                (t * (t⁻¹ * Inner.inner ℝ V (H (H V))) +
                  t⁻¹ * (t⁻¹ * Inner.inner ℝ (H V) (H (H V)))) -
              (t * (t * Inner.inner ℝ V (H V)) - t⁻¹ * (t * Inner.inner ℝ (H V) (H V)) -
                (t * (t⁻¹ * Inner.inner ℝ V (H (H V))) -
                  t⁻¹ * (t⁻¹ * Inner.inner ℝ (H V) (H (H V))))) =
              2 * ((t * t⁻¹) * Inner.inner ℝ V (H (H V))) +
                2 * ((t⁻¹ * t) * Inner.inner ℝ (H V) (H V)) := by ring
        rw [hstep1, htt, htt', one_mul, one_mul, ← hsymm1]
        ring
      have hU_sum : ‖U₁‖ ^ 2 + ‖U₂‖ ^ 2 = 4 * ‖V‖ * ‖H V‖ := by
        have hpar := parallelogram_law_with_norm ℝ (t • V) (t⁻¹ • H V)
        have h1 : ‖t • V‖ ^ 2 = ‖V‖ * ‖H V‖ := by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, ht_sq,
            div_mul_eq_mul_div, mul_comm ‖H V‖, mul_div_assoc]
          field_simp [hV_pos.ne']
        have h2 : ‖t⁻¹ • H V‖ ^ 2 = ‖V‖ * ‖H V‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow, ht_sq]
          field_simp [hHV_pos.ne']
        dsimp only [U₁, U₂]
        linarith
      have hbound : 4 * ‖H V‖ ^ 2 ≤ sigmaMax C * (4 * ‖V‖ * ‖H V‖) := by
        have hq1 := hquad U₁ hU₁
        have hq2 := hquad U₂ hU₂
        have h1 : Inner.inner ℝ U₁ (H U₁) ≤ sigmaMax C * ‖U₁‖ ^ 2 := (abs_le.mp hq1).2
        have h2 : -Inner.inner ℝ U₂ (H U₂) ≤ sigmaMax C * ‖U₂‖ ^ 2 := by
          linarith [(abs_le.mp hq2).1]
        have hself : Inner.inner ℝ (H V) (H V) = ‖H V‖ ^ 2 := real_inner_self_eq_norm_sq (H V)
        have hsum : Inner.inner ℝ U₁ (H U₁) - Inner.inner ℝ U₂ (H U₂) ≤
            sigmaMax C * (‖U₁‖ ^ 2 + ‖U₂‖ ^ 2) := by
          linarith [show sigmaMax C * (‖U₁‖ ^ 2 + ‖U₂‖ ^ 2) =
            sigmaMax C * ‖U₁‖ ^ 2 + sigmaMax C * ‖U₂‖ ^ 2 by ring]
        rw [← hpol, hself, hU_sum] at hsum
        exact hsum
      have hmul_le : ‖H V‖ * (4 * ‖H V‖) ≤ (sigmaMax C * ‖V‖) * (4 * ‖H V‖) := by
        linarith [show 4 * ‖H V‖ ^ 2 = ‖H V‖ * (4 * ‖H V‖) by ring,
          show sigmaMax C * (4 * ‖V‖ * ‖H V‖) = (sigmaMax C * ‖V‖) * (4 * ‖H V‖) by ring]
      exact le_of_mul_le_mul_right hmul_le (by positivity)

/-- Quadratic descent upper bound (`\label{eq:smoothness_1}`, lines 581–585) with
$L = \sigma_{\max}(C)$: for any $X, Y \in \mathbb{O}(n)$ connected by a unique geodesic
(`D.n_pi = 0`),
$$f(Y) - f(X) \leq \langle \mathrm{grad}\,f(X), \log_X(Y) \rangle +
  \frac{\sigma_{\max}(C)}{2} \mathrm{dist}^2(X, Y).$$ -/
theorem procrustes_descent_inequality (C : Matrix n n ℝ)
    {X Y : Matrix.orthogonalGroup n ℝ}
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ)
    (hpi : D.n_pi = 0) :
    procrustesObj C Y - procrustesObj C X ≤
      Matrix.trace ((orthLog X Y)ᵀ * procrustesGrad C X) +
        (sigmaMax C / 2) * orthDist X Y ^ 2 := by
  have hlog_eq : orthLog X Y =
      (X : Matrix n n ℝ) * ((P : Matrix n n ℝ) * D.logBlockDiag * (P : Matrix n n ℝ)ᵀ) :=
    orthLog_eq_of_decomp X Y D P hdecomp hpi
  let Ω : Matrix n n ℝ := (P : Matrix n n ℝ) * D.logBlockDiag * (P : Matrix n n ℝ)ᵀ
  have hΩ_skew : Ωᵀ = -Ω := by
    simp only [Ω, Matrix.transpose_mul, Matrix.transpose_transpose, D.transpose_logBlockDiag,
      Matrix.mul_neg, neg_mul, Matrix.mul_assoc]
  have hlog_XΩ : orthLog X Y = (X : Matrix n n ℝ) * Ω := hlog_eq
  have hexp_Y : (X : Matrix n n ℝ) * NormedSpace.exp Ω = (Y : Matrix n n ℝ) := by
    have h1 := orthExp_orthLog X Y D P hdecomp hpi
    have h2 := congrArg Subtype.val h1.2.2
    rw [hlog_XΩ, coe_orthExp_mul_of_transpose_eq_neg X hΩ_skew] at h2
    exact h2
  have hΩ_norm : ‖Ω‖ = orthDist X Y := by
    rw [orthDist_eq_norm_orthLog X Y D P hdecomp hpi, hlog_XΩ, frobenius_norm_mul_left_orth X]
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap
  let leftCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (LinearMap.mulLeft ℝ (C * (X : Matrix n n ℝ))).toContinuousLinearMap
  let rightΩCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    (LinearMap.mulRight ℝ Ω).toContinuousLinearMap
  let φ : ℝ → ℝ := fun t ↦ -Matrix.trace (C * (X : Matrix n n ℝ) * NormedSpace.exp (t • Ω))
  let φ' : ℝ → ℝ := fun t ↦
    -Matrix.trace (C * (X : Matrix n n ℝ) * (NormedSpace.exp (t • Ω) * Ω))
  let φ'' : ℝ → ℝ := fun t ↦
    -Matrix.trace (C * (X : Matrix n n ℝ) * (NormedSpace.exp (t • Ω) * Ω * Ω))
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have he := hasDerivAt_exp_smul_const Ω t
    have h1 := (leftCLM.hasFDerivAt).comp_hasDerivAt t he
    have h2 := (trCLM.hasFDerivAt).comp_hasDerivAt t h1
    refine (h2.neg).congr_deriv ?_
    change -Matrix.trace ((C * (X : Matrix n n ℝ)) * (NormedSpace.exp (t • Ω) * Ω)) = φ' t
    rfl
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := by
    intro t
    have he := hasDerivAt_exp_smul_const Ω t
    have h1 := (rightΩCLM.hasFDerivAt).comp_hasDerivAt t he
    have h2 := (leftCLM.hasFDerivAt).comp_hasDerivAt t h1
    have h3 := (trCLM.hasFDerivAt).comp_hasDerivAt t h2
    refine (h3.neg).congr_deriv ?_
    change -Matrix.trace ((C * (X : Matrix n n ℝ)) * ((NormedSpace.exp (t • Ω) * Ω) * Ω)) = φ'' t
    rfl
  let ψ : ℝ → ℝ := fun t ↦ φ t + (1 - t) * φ' t
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ((1 - t) * φ'' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have h2 := h1.mul (hφ'_deriv t)
    have h3 := (hφ_deriv t).add h2
    convert h3 using 1
    ring
  have hφ''_cont : Continuous φ'' := by
    have hexp_cont : Continuous fun t : ℝ ↦ NormedSpace.exp (t • Ω) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    have hmat_cont : Continuous fun t : ℝ ↦
        C * (X : Matrix n n ℝ) * (NormedSpace.exp (t • Ω) * Ω * Ω) :=
      continuous_const.mul ((hexp_cont.mul continuous_const).mul continuous_const)
    exact (trCLM.continuous.comp hmat_cont).neg
  have hint_ψ : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * φ'' t) MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul hφ''_cont).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hψ_deriv t) hint_ψ
  have hφ''_le : ∀ t : ℝ, φ'' t ≤ sigmaMax C * orthDist X Y ^ 2 := by
    intro t
    let Et := NormedSpace.exp (t • Ω)
    have hEt_orth : Et ∈ Matrix.orthogonalGroup n ℝ := by
      refine exp_mem_orthogonalGroup_of_transpose_eq_neg ?_
      rw [Matrix.transpose_smul, hΩ_skew, smul_neg]
    let Xt : Matrix.orthogonalGroup n ℝ := X * ⟨Et, hEt_orth⟩
    have hφ''_eq : φ'' t = Matrix.trace (C * (Xt : Matrix n n ℝ) * (Ω * Ωᵀ)) := by
      have hΩ2 : Ω * Ω = -(Ω * Ωᵀ) := by
        rw [hΩ_skew, Matrix.mul_neg, neg_neg]
      have hXt_val : (Xt : Matrix n n ℝ) = (X : Matrix n n ℝ) * Et := rfl
      dsimp only [φ'']
      rw [Matrix.mul_assoc (NormedSpace.exp (t • Ω)) Ω Ω, hΩ2, Matrix.mul_neg, Matrix.mul_neg,
        Matrix.trace_neg, neg_neg, hXt_val, ← Matrix.mul_assoc (C * (X : Matrix n n ℝ)) Et,
        Matrix.mul_assoc C (X : Matrix n n ℝ) Et]
    rw [hφ''_eq]
    calc
      Matrix.trace (C * (Xt : Matrix n n ℝ) * (Ω * Ωᵀ))
        ≤ |Matrix.trace (C * (Xt : Matrix n n ℝ) * (Ω * Ωᵀ))| := le_abs_self _
      _ ≤ sigmaMax (C * (Xt : Matrix n n ℝ)) * ‖Ω‖ ^ 2 := abs_trace_mul_mul_transpose_le _ Ω
      _ = sigmaMax C * orthDist X Y ^ 2 := by rw [sigmaMax_mul_orth C Xt, hΩ_norm]
  have hint_ub : IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (sigmaMax C * orthDist X Y ^ 2))
      MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hint_mono : (∫ t in (0 : ℝ)..1, (1 - t) * φ'' t) ≤
      ∫ t in (0 : ℝ)..1, (1 - t) * (sigmaMax C * orthDist X Y ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_ψ hint_ub fun t ht ↦ ?_
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    exact mul_le_mul_of_nonneg_left (hφ''_le t) h1t
  have hint_half : (∫ t in (0 : ℝ)..1, (1 - t) * (sigmaMax C * orthDist X Y ^ 2)) =
      (sigmaMax C / 2) * orthDist X Y ^ 2 := by
    let F : ℝ → ℝ := fun t ↦ -((1 - t) ^ 2 / 2) * (sigmaMax C * orthDist X Y ^ 2)
    have hF_deriv : ∀ t : ℝ, HasDerivAt F ((1 - t) * (sigmaMax C * orthDist X Y ^ 2)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 := h1.pow 2
      have h3 := ((h2.div_const 2).neg).mul_const (sigmaMax C * orthDist X Y ^ 2)
      convert h3 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t) hint_ub]
    dsimp only [F]
    ring
  have hφ0 : φ 0 = procrustesObj C X := by
    simp [φ, procrustesObj_def]
  have hφ1 : φ 1 = procrustesObj C Y := by
    dsimp only [φ]
    rw [one_smul, Matrix.mul_assoc C (X : Matrix n n ℝ), hexp_Y, procrustesObj_def]
  have hφ'0 : φ' 0 = Matrix.trace ((orthLog X Y)ᵀ * procrustesGrad C X) := by
    simp only [φ', zero_smul, NormedSpace.exp_zero, one_mul]
    rw [hlog_XΩ, procrustesGrad_def, Matrix.transpose_mul, hΩ_skew, Matrix.neg_mul,
      Matrix.neg_mul (X : Matrix n n ℝ), neg_mul, Matrix.mul_neg, neg_neg,
      Matrix.mul_assoc Ω (X : Matrix n n ℝ)ᵀ,
      ← Matrix.mul_assoc (X : Matrix n n ℝ)ᵀ (X : Matrix n n ℝ), orth_transpose_mul_self X,
      Matrix.one_mul]
    have hsk : skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ) =
        (1 / 2 : ℝ) • ((X : Matrix n n ℝ)ᵀ * Cᵀ - C * (X : Matrix n n ℝ)) := by
      rw [skewPart_def, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose]
    rw [hsk, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub]
    have htr1 : Matrix.trace (Ω * ((X : Matrix n n ℝ)ᵀ * Cᵀ)) =
        -Matrix.trace (C * (X : Matrix n n ℝ) * Ω) := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose, hΩ_skew, Matrix.mul_neg,
        Matrix.trace_neg, ← Matrix.mul_assoc]
    have htr2 : Matrix.trace (Ω * (C * (X : Matrix n n ℝ))) =
        Matrix.trace (C * (X : Matrix n n ℝ) * Ω) := by
      rw [Matrix.trace_mul_comm Ω (C * (X : Matrix n n ℝ))]
    rw [htr1, htr2]
    simp only [smul_eq_mul]
    ring
  have hψ_diff : ψ 1 - ψ 0 = procrustesObj C Y - procrustesObj C X -
      Matrix.trace ((orthLog X Y)ᵀ * procrustesGrad C X) := by
    dsimp only [ψ]
    rw [hφ0, hφ1, hφ'0]
    ring
  linarith

/-- Lemma 8: the Riemannian gradient at $X \in \mathbb{O}(n)$ has the
form $\mathrm{grad}\,f(X) = X \Omega$ with $\Omega = -\mathrm{skew}(X^T C^T) \in \mathfrak{so}(n)$
satisfying $\|\Omega\|_2 \leq \sigma_{\max}(C)$. -/
theorem procrustesGrad_l2_opNorm_le (C : Matrix n n ℝ) (X : Matrix.orthogonalGroup n ℝ) :
    let Ω := -skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ)
    Ωᵀ = -Ω ∧ procrustesGrad C X = (X : Matrix n n ℝ) * Ω ∧ sigmaMax Ω ≤ sigmaMax C := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.transpose_neg, transpose_skewPart, neg_neg]
  · rw [procrustesGrad_def, neg_mul, Matrix.mul_neg]
  · rw [sigmaMax_def, sigmaMax_def]
    have hsk : -skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ) =
        (1 / 2 : ℝ) • (C * (X : Matrix n n ℝ) - (X : Matrix n n ℝ)ᵀ * Cᵀ) := by
      rw [skewPart_def, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose]
      ext i j
      simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    let opNorm : Matrix n n ℝ → ℝ := fun M ↦
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := n) (n := n) ≪≫ₗ
        LinearMap.toContinuousLinearMap) M‖
    have hop_eq : ∀ M : Matrix n n ℝ,
        (open scoped Matrix.Norms.L2Operator in ‖M‖) = opNorm M := fun M ↦
      open scoped Matrix.Norms.L2Operator in Matrix.l2_opNorm_def M
    have hsmul : opNorm ((1 / 2 : ℝ) • (C * (X : Matrix n n ℝ) - (X : Matrix n n ℝ)ᵀ * Cᵀ)) =
        (1 / 2 : ℝ) * opNorm (C * (X : Matrix n n ℝ) - (X : Matrix n n ℝ)ᵀ * Cᵀ) := by
      dsimp only [opNorm]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [hop_eq, hop_eq, hsk, hsmul]
    have hX_op : opNorm (X : Matrix n n ℝ) ≤ 1 := by
      rw [← hop_eq]
      exact l2_opNorm_orth_le_one X
    have hXT_op : opNorm (X : Matrix n n ℝ)ᵀ ≤ 1 := by
      rw [← hop_eq]
      exact l2_opNorm_orth_le_one X⁻¹
    have hCT_norm : opNorm Cᵀ = opNorm C := by
      rw [← hop_eq, ← hop_eq]
      open scoped Matrix.Norms.L2Operator in
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose C
    have hsub_le : opNorm (C * (X : Matrix n n ℝ) - (X : Matrix n n ℝ)ᵀ * Cᵀ) ≤
        opNorm (C * (X : Matrix n n ℝ)) + opNorm ((X : Matrix n n ℝ)ᵀ * Cᵀ) := by
      dsimp only [opNorm]
      rw [map_sub]
      exact norm_sub_le _ _
    have hmul1 : opNorm (C * (X : Matrix n n ℝ)) ≤ opNorm C * opNorm (X : Matrix n n ℝ) := by
      rw [← hop_eq, ← hop_eq, ← hop_eq]
      open scoped Matrix.Norms.L2Operator in exact norm_mul_le C (X : Matrix n n ℝ)
    have hmul2 : opNorm ((X : Matrix n n ℝ)ᵀ * Cᵀ) ≤ opNorm (X : Matrix n n ℝ)ᵀ * opNorm Cᵀ := by
      rw [← hop_eq, ← hop_eq, ← hop_eq]
      open scoped Matrix.Norms.L2Operator in exact norm_mul_le (X : Matrix n n ℝ)ᵀ Cᵀ
    have hC_nonneg : 0 ≤ opNorm C := ContinuousLinearMap.opNorm_nonneg _
    calc
      (1 / 2 : ℝ) * opNorm (C * (X : Matrix n n ℝ) - (X : Matrix n n ℝ)ᵀ * Cᵀ)
        ≤ (1 / 2 : ℝ) * (opNorm (C * (X : Matrix n n ℝ)) + opNorm ((X : Matrix n n ℝ)ᵀ * Cᵀ)) := by
            gcongr
      _ ≤ (1 / 2 : ℝ) * (opNorm C * opNorm (X : Matrix n n ℝ) +
            opNorm (X : Matrix n n ℝ)ᵀ * opNorm Cᵀ) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (opNorm C * 1 + 1 * opNorm C) := by
          rw [hCT_norm]
          gcongr
      _ = opNorm C := by ring

/-- If $X^T Y = \exp(\Omega)$ with $\Omega \in \mathfrak{so}(n)$ and $\|\Omega\|_2 \leq 1$, then
$X^T Y$ has no $-1$ eigenvalues ($n_\pi = 0$), since
$\|\exp(\Omega)v - v\|_2 \leq \|\Omega\|_2 \|v\|_2 \leq \|v\|_2 < 2\|v\|_2$. -/
theorem n_pi_eq_zero_of_mul_eq_exp
    {X Y : Matrix.orthogonalGroup n ℝ} {Ω : Matrix n n ℝ}
    (hΩ_skew : Ωᵀ = -Ω)
    (hΩ_op : (open scoped Matrix.Norms.L2Operator in ‖Ω‖) ≤ 1)
    (hXY : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) = NormedSpace.exp Ω)
    (D : OrthBlockData n) (P : Matrix.orthogonalGroup n ℝ)
    (hdecomp : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) =
      (P : Matrix n n ℝ) * D.blockDiag * (P : Matrix n n ℝ)ᵀ) :
    D.n_pi = 0 := by
  by_contra hpi_ne
  have hpi_pos : 0 < D.n_pi := Nat.pos_of_ne_zero hpi_ne
  let i₀ : Fin D.n_pi := ⟨0, hpi_pos⟩
  let idx := D.equiv (Sum.inl (Sum.inr i₀))
  let v : EuclideanSpace ℝ n :=
    (EuclideanSpace.equiv n ℝ).symm ((P : Matrix n n ℝ) *ᵥ (EuclideanSpace.single idx 1).ofLp)
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hm := congrFun (congrFun (orth_transpose_mul_self P) idx) idx
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hm
      calc
        ∑ i : n, ‖v.ofLp i‖ ^ 2
          = ∑ i : n, (P : Matrix n n ℝ) i idx * (P : Matrix n n ℝ) i idx := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [v, Real.norm_eq_abs, sq]
        _ = 1 := hm
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (one_pow 2).symm)
  have hXv : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) *ᵥ v.ofLp = -v.ofLp := by
    rw [hdecomp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hPv : (P : Matrix n n ℝ)ᵀ *ᵥ v.ofLp = (EuclideanSpace.single idx 1).ofLp := by
      dsimp only [v]
      change (P : Matrix n n ℝ)ᵀ *ᵥ ((P : Matrix n n ℝ) *ᵥ (EuclideanSpace.single idx 1).ofLp) =
        (EuclideanSpace.single idx 1).ofLp
      rw [Matrix.mulVec_mulVec, orth_transpose_mul_self P, Matrix.one_mulVec]
    have hD_col : D.blockDiag *ᵥ (EuclideanSpace.single idx 1).ofLp =
        -(EuclideanSpace.single idx 1).ofLp := by
      ext j
      rw [D.blockDiag_def]
      have hsingle : (EuclideanSpace.single idx (1 : ℝ)).ofLp = Pi.single idx 1 := rfl
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Pi.neg_apply, hsingle]
      rw [Finset.sum_eq_single idx]
      · simp only [idx, Equiv.symm_apply_apply, Pi.single_eq_same, mul_one]
        by_cases hj : j = idx
        · subst hj
          simp [idx]
        · have hne : D.equiv.symm j ≠ Sum.inl (Sum.inr i₀) := fun h ↦ by
            apply hj
            exact D.equiv.symm.injective (h.trans (D.equiv.symm_apply_apply _).symm)
          rw [Pi.single_eq_of_ne hj, neg_zero]
          rcases hjs : D.equiv.symm j with (j₀ | jpi) | ⟨k, j2⟩
          · simp
          · have hij : jpi ≠ i₀ := fun h ↦ hne (by simp [hjs, h])
            simp [hij]
          · simp
      · intro k _ hk
        simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ idx) hmem
    rw [hPv, hD_col, Matrix.mulVec_neg]
    rfl
  have hΩv_norm : ‖(EuclideanSpace.equiv n ℝ).symm (Ω *ᵥ v.ofLp)‖ ≤ 1 := by
    have hop : ‖(EuclideanSpace.equiv n ℝ).symm (Ω *ᵥ v.ofLp)‖ ≤
        (open scoped Matrix.Norms.L2Operator in ‖Ω‖) * ‖v‖ := by
      open scoped Matrix.Norms.L2Operator in exact Matrix.l2_opNorm_mulVec Ω v
    rw [hv_norm, mul_one] at hop
    exact hop.trans hΩ_op
  have hexp_v : NormedSpace.exp Ω *ᵥ v.ofLp = -v.ofLp := hXY ▸ hXv
  have hdiff_norm : ‖(EuclideanSpace.equiv n ℝ).symm (NormedSpace.exp Ω *ᵥ v.ofLp) - v‖ = 2 := by
    have heq : (EuclideanSpace.equiv n ℝ).symm (NormedSpace.exp Ω *ᵥ v.ofLp) = -v := by
      ext i; simp [hexp_v]
    have hsub : -v - v = (-2 : ℝ) • v := by module
    rw [heq, hsub, norm_smul, Real.norm_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), hv_norm]
    norm_num
  have hdiff_le : ‖(EuclideanSpace.equiv n ℝ).symm (NormedSpace.exp Ω *ᵥ v.ofLp) - v‖ ≤
      ‖(EuclideanSpace.equiv n ℝ).symm (Ω *ᵥ v.ofLp)‖ := by
    let γ : ℝ → EuclideanSpace ℝ n := fun s ↦
      (EuclideanSpace.equiv n ℝ).symm (NormedSpace.exp (s • Ω) *ᵥ v.ofLp)
    have hcurve : ∀ t : ℝ,
        HasDerivAt γ
          ((EuclideanSpace.equiv n ℝ).symm
            (NormedSpace.exp (t • Ω) *ᵥ (Ω *ᵥ v.ofLp))) t := by
      intro t
      let evalV : Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ n :=
        { toFun := fun M ↦ (EuclideanSpace.equiv n ℝ).symm (M *ᵥ v.ofLp)
          map_add' := fun A B ↦ by ext i; simp [Matrix.add_mulVec]
          map_smul' := fun r A ↦ by ext i; simp [Matrix.smul_mulVec]
          cont := by
            refine (EuclideanSpace.equiv n ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
            simp only [Matrix.mulVec, dotProduct]
            refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
            have hcont_entry : Continuous fun M : Matrix n n ℝ ↦ M i j :=
              (continuous_apply j).comp (continuous_apply i)
            exact hcont_entry.mul continuous_const }
      have h1 : HasDerivAt (fun s ↦ evalV (NormedSpace.exp (s • Ω)))
          (evalV (NormedSpace.exp (t • Ω) * Ω)) t := by
        classical
        exact (evalV.hasFDerivAt).comp_hasDerivAt t (hasDerivAt_exp_smul_const Ω t)
      have h2 : (fun s ↦ evalV (NormedSpace.exp (s • Ω))) = γ := rfl
      have h3 : evalV (NormedSpace.exp (t • Ω) * Ω) =
          (EuclideanSpace.equiv n ℝ).symm (NormedSpace.exp (t • Ω) *ᵥ (Ω *ᵥ v.ofLp)) :=
        congrArg (EuclideanSpace.equiv n ℝ).symm (Matrix.mulVec_mulVec _ _ _).symm
      convert (h2 ▸ h3 ▸ h1) using 1
    have hnorm_deriv : ∀ t : ℝ,
        ‖(EuclideanSpace.equiv n ℝ).symm (NormedSpace.exp (t • Ω) *ᵥ (Ω *ᵥ v.ofLp))‖ =
          ‖(EuclideanSpace.equiv n ℝ).symm (Ω *ᵥ v.ofLp)‖ := by
      intro t
      have hEt : NormedSpace.exp (t • Ω) ∈ Matrix.orthogonalGroup n ℝ := by
        refine exp_mem_orthogonalGroup_of_transpose_eq_neg ?_
        rw [Matrix.transpose_smul, hΩ_skew, smul_neg]
      exact orth_mulVec_norm_eq ⟨NormedSpace.exp (t • Ω), hEt⟩
        ((EuclideanSpace.equiv n ℝ).symm (Ω *ᵥ v.ofLp))
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hcurve t).hasDerivWithinAt)
      (fun t _ ↦ le_of_eq (hnorm_deriv t))
      (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
    have hγ1 : γ 1 = (EuclideanSpace.equiv n ℝ).symm (NormedSpace.exp Ω *ᵥ v.ofLp) := by
      simp [γ]
    have hγ0 : γ 0 = v := by
      simp only [γ, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
      rfl
    rw [hγ1, hγ0, Real.norm_eq_abs, sub_zero, abs_of_pos zero_lt_one, mul_one] at hmv
    exact hmv
  linarith

/-- Second smoothness inequality (`\label{eq:smoothness_2}`, lines 587–595): for $C \neq 0$ and
$L = \sigma_{\max}(C) > 0$,
$$f(X) - f_* \geq \frac{1}{2L} \|\mathrm{grad}\,f(X)\|_F^2
\quad \text{for all } X \in \mathbb{O}(n).$$ -/
theorem procrustes_grad_norm_sq_le {C : Matrix n n ℝ} (hC : C ≠ 0)
    (X : Matrix.orthogonalGroup n ℝ) :
    (1 / (2 * sigmaMax C)) * ‖procrustesGrad C X‖ ^ 2 ≤
      procrustesObj C X - procrustesMinVal C := by
  let L := sigmaMax C
  have hL_pos : 0 < L :=
    lt_of_le_of_ne (sigmaMax_nonneg C) (Ne.symm (mt (sigmaMax_eq_zero_iff C).mp hC))
  obtain ⟨hΩ₀_skew, hgrad_eq, hΩ₀_op⟩ := procrustesGrad_l2_opNorm_le C X
  let Ω₀ := -skewPart ((X : Matrix n n ℝ)ᵀ * Cᵀ)
  let Ω := -(1 / L) • Ω₀
  have hΩ_skew : Ωᵀ = -Ω := by
    dsimp only [Ω]
    rw [Matrix.transpose_smul, hΩ₀_skew, smul_neg]
  have hΩ_le1 : (open scoped Matrix.Norms.L2Operator in ‖Ω‖) ≤ 1 := by
    dsimp only [Ω]
    open scoped Matrix.Norms.L2Operator in
    have hsm : ‖-(1 / L) • Ω₀‖ = |-(1 / L)| * ‖Ω₀‖ := by
      rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, map_smul, norm_smul, Real.norm_eq_abs]
    rw [hsm, abs_neg, abs_of_nonneg (by positivity)]
    have hΩ₀_le : ‖Ω₀‖ ≤ L := hΩ₀_op
    calc
      (1 / L) * ‖Ω₀‖ ≤ (1 / L) * L := by gcongr
      _ = 1 := one_div_mul_cancel hL_pos.ne'
  have hΩ_op : (open scoped Matrix.Norms.L2Operator in ‖Ω‖) < Real.pi := by
    linarith [Real.two_le_pi]
  let Y := orthExp X ((X : Matrix n n ℝ) * Ω)
  have hlog_Y : orthLog X Y = (X : Matrix n n ℝ) * Ω :=
    orthLog_orthExp X hΩ_skew hΩ_op
  obtain ⟨D, P, hdecomp⟩ := exists_orthBlockData (X⁻¹ * Y)
  have hXY_mat : ((X⁻¹ * Y : Matrix.orthogonalGroup n ℝ) : Matrix n n ℝ) = NormedSpace.exp Ω := by
    have h1 : (Y : Matrix n n ℝ) = (X : Matrix n n ℝ) * NormedSpace.exp Ω :=
      coe_orthExp_mul_of_transpose_eq_neg X hΩ_skew
    change (X : Matrix n n ℝ)ᵀ * (Y : Matrix n n ℝ) = NormedSpace.exp Ω
    rw [h1, ← Matrix.mul_assoc, orth_transpose_mul_self X, Matrix.one_mul]
  have hpi0 : D.n_pi = 0 :=
    n_pi_eq_zero_of_mul_eq_exp hΩ_skew hΩ_le1 hXY_mat D P hdecomp
  have hdesc := procrustes_descent_inequality C D P hdecomp hpi0
  have hdist_Y : orthDist X Y = ‖orthLog X Y‖ :=
    orthDist_eq_norm_orthLog X Y D P hdecomp hpi0
  have hlog_val : orthLog X Y = -(1 / L) • procrustesGrad C X := by
    rw [hlog_Y, hgrad_eq]
    dsimp only [Ω, Ω₀]
    rw [Matrix.mul_smul, Matrix.mul_neg, smul_neg]
  have hbdd : BddBelow (Set.range (procrustesObj C)) := by
    refine ⟨-(‖Cᵀ‖ * ‖(1 : Matrix n n ℝ)‖), ?_⟩
    rintro _ ⟨Z, rfl⟩
    have htr : Matrix.trace (C * (Z : Matrix n n ℝ)) =
        Inner.inner ℝ Cᵀ (Z : Matrix n n ℝ) := by
      rw [frobenius_inner_eq_trace_transpose_mul, Matrix.transpose_transpose]
    rw [procrustesObj_def, htr]
    have habs : |Inner.inner ℝ Cᵀ (Z : Matrix n n ℝ)| ≤ ‖Cᵀ‖ * ‖(1 : Matrix n n ℝ)‖ := by
      have hZ1 : ‖(Z : Matrix n n ℝ)‖ = ‖(1 : Matrix n n ℝ)‖ := by
        simpa using frobenius_norm_mul_left_orth Z (1 : Matrix n n ℝ)
      rw [← hZ1]
      exact abs_real_inner_le_norm Cᵀ (Z : Matrix n n ℝ)
    linarith [(abs_le.mp habs).2]
  have hmin_le : procrustesMinVal C ≤ procrustesObj C Y :=
    csInf_le hbdd ⟨Y, rfl⟩
  have htrace_grad : Matrix.trace ((orthLog X Y)ᵀ * procrustesGrad C X) =
      -(1 / L) * ‖procrustesGrad C X‖ ^ 2 := by
    rw [hlog_val, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul,
      ← frobenius_inner_eq_trace_transpose_mul, real_inner_self_eq_norm_sq, smul_eq_mul]
  have hdist_sq : orthDist X Y ^ 2 = (1 / L) ^ 2 * ‖procrustesGrad C X‖ ^ 2 := by
    rw [hdist_Y, hlog_val, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), mul_pow]
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hstep : procrustesObj C Y - procrustesObj C X ≤
      -(1 / (2 * L)) * ‖procrustesGrad C X‖ ^ 2 := by
    have h1 : -(1 / L) * ‖procrustesGrad C X‖ ^ 2 +
        (L / 2) * ((1 / L) ^ 2 * ‖procrustesGrad C X‖ ^ 2) =
        -(1 / (2 * L)) * ‖procrustesGrad C X‖ ^ 2 := by
      field_simp [hL_ne]
      ring
    rw [htrace_grad, hdist_sq] at hdesc
    linarith [hdesc, h1]
  linarith

/-- Non-convexity of the Procrustes objective on a connected component (`main.tex` Remark,
lines 629–666): for $C = \mathrm{diag}(1, 2)$, $X_* = I_2$ is a global minimizer, and for any
$\theta \in (\pi/2, \pi)$ the rotation $X = R(-\theta) \in \mathbb{SO}(2)$ lies in the injectivity
domain of $X_*$ ($X^T X_* = R(\theta)$ with $0 < \theta < \pi$), while the Riemannian Hessian at
$X$ is negative definite: $\langle V, \mathrm{Hess}\,f(X)[V] \rangle < 0$ for every nonzero
$V \in T_X \mathbb{O}(2)$. -/
theorem procrustes_nonconvex_fin_two {θ : ℝ} (hθ0 : Real.pi / 2 < θ) (hθ1 : θ < Real.pi) :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let X_star : Matrix.orthogonalGroup (Fin 2) ℝ := 1
    let X : Matrix.orthogonalGroup (Fin 2) ℝ :=
      ⟨rot2Block (-θ), rot2Block_mem_orthogonalGroup (-θ)⟩
    procrustesObj C X_star = procrustesMinVal C ∧
      ((X⁻¹ * X_star : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        rot2Block θ ∧
      ∀ V : Matrix (Fin 2) (Fin 2) ℝ, IsOrthTangent X V → V ≠ 0 →
        Matrix.trace (Vᵀ * procrustesHess C X V) < 0 := by
  dsimp only
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let X_star : Matrix.orthogonalGroup (Fin 2) ℝ := 1
  let X : Matrix.orthogonalGroup (Fin 2) ℝ :=
    ⟨rot2Block (-θ), rot2Block_mem_orthogonalGroup (-θ)⟩
  refine ⟨?_, ?_, ?_⟩
  · have hsvd : C = ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagonal ![1, 2] *
        ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
      simp [C]
    have hσ : ∀ i : Fin 2, 0 ≤ (![1, 2] : Fin 2 → ℝ) i := by
      intro i; fin_cases i <;> norm_num
    rw [procrustesMinVal_eq_neg_sum_svd hσ hsvd]
    simp [procrustesObj_def, Matrix.trace, Fin.sum_univ_two]
  · change (rot2Block (-θ))ᵀ * 1 = rot2Block θ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot2Block_apply]
  · intro V hV hV_ne
    rw [procrustesHess_quadratic_form C X hV]
    let Ω := (X : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * V
    have hΩ_skew : Ωᵀ = -Ω := by
      rw [isOrthTangent_def] at hV
      dsimp only [Ω]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      have hmul := congrArg (fun M ↦ (X : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * M) hV
      dsimp only at hmul
      rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hmul
      have hmul2 := congrArg (fun M ↦ (X : Matrix (Fin 2) (Fin 2) ℝ) * M) hmul
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        orth_mul_transpose_self X, Matrix.one_mul, Matrix.one_mul] at hmul2
      exact hmul2
    have hΩ00 : Ω 0 0 = 0 := by
      have h00 := congrFun (congrFun hΩ_skew 0) 0
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h00
      linarith
    have hΩ11 : Ω 1 1 = 0 := by
      have h11 := congrFun (congrFun hΩ_skew 1) 1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h11
      linarith
    have hΩ01 : Ω 0 1 = -Ω 1 0 := by
      have h01 := congrFun (congrFun hΩ_skew 0) 1
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h01
      linarith
    let ω := Ω 1 0
    have hω_ne : ω ≠ 0 := by
      intro hω0
      apply hV_ne
      have hV_eq : V = (X : Matrix (Fin 2) (Fin 2) ℝ) * Ω := by
        dsimp only [Ω]
        rw [← Matrix.mul_assoc, orth_mul_transpose_self X, Matrix.one_mul]
      rw [hV_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hΩ00, hΩ11, hΩ01, show Ω 1 0 = ω from rfl, hω0]
    have htr_val : Matrix.trace (C * (X : Matrix (Fin 2) (Fin 2) ℝ) * (Ω * Ωᵀ)) =
        3 * ω ^ 2 * Real.cos θ := by
      simp only [C, X, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.transpose_apply, rot2Block_apply, Real.cos_neg, Real.sin_neg,
        hΩ00, hΩ11, hΩ01, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [ω]
      norm_num
      ring
    rw [htr_val]
    have hcos_neg : Real.cos θ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hθ0 (by linarith [Real.pi_pos])
    have hω_sq_pos : 0 < 3 * ω ^ 2 := by positivity
    nlinarith

end HessianAndGradientBounds

end Papers.arxiv_2412_13990
