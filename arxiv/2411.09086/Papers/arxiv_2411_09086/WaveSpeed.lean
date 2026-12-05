module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2411_09086.WaveBookkeeping

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Least-Squares Wavespeeds and Cubic Residual Bounds

Least-squares wavespeed selection, orthogonal residual projections, angle identities, exact
Rankine–Hugoniot speed recovery, and cubic midpoint / quadratic speed deviation bounds for both
simple waves and weak Lax shocks from Section 4.2 of Manas Bhatnagar and Robin Young,
*Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on
`EuclideanSpace ℝ (Fin N)` under standard Lean axioms.

## Main declarations

* `leastSquaresSpeedVec`, `orthProjComplement`, `inner_orthProjComplement_eq_zero`,
  `norm_sq_precondResidual_lsq_eq`, `norm_precondResidual_lsq_eq`,
  `leastSquaresSpeedVec_unique_min`, `norm_orthProjComplement_eq_mul_sin_angle`,
  `norm_precondResidual_angle_eq`, `leastSquares_rankineHugoniot_exact`.
* `norm_conserved_sub_simpleCurve_ge`, `simpleWave_leastSquares_bounds`,
  `simpleWave_residual_of_speed_power_bound`, `norm_elemCurve_sub_simpleCurve_le_cube`,
  `elemCurve_shock_leastSquares_bounds`.

## Source correspondence

* Least-squares wavespeed and residual expansion (`\label{lem:spdRes}`, `\eqref{lsq}`,
  `\eqref{sR}`, `\eqref{Rs}`, `\eqref{fexp}`, `\eqref{smRes}`, `\eqref{Res*s}`):
  `leastSquaresSpeedVec`, `orthProjComplement`, `norm_precondResidual_lsq_eq`,
  `norm_precondResidual_angle_eq`, `simpleWave_leastSquares_bounds`,
  `simpleWave_residual_of_speed_power_bound`, `elemCurve_shock_leastSquares_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

/-! ### Least-Squares Wavespeed and Cubic Residual Bounds -/

section LeastSquaresSpeed

variable {N : ℕ}

/-- Least-squares wavespeed $s_* = \langle \hat{q}, \hat{f} \rangle / \lVert \hat{q} \rVert^2$. -/
noncomputable def leastSquaresSpeedVec (qhat fhat : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ⟪qhat, fhat⟫_ℝ / ‖qhat‖ ^ 2

theorem leastSquaresSpeedVec_def (qhat fhat : EuclideanSpace ℝ (Fin N)) :
    leastSquaresSpeedVec qhat fhat = ⟪qhat, fhat⟫_ℝ / ‖qhat‖ ^ 2 := by rfl

/-- Orthogonal residual projection $R_* = \hat{f} - s_* \hat{q} = \Pi_{\hat{q}^\perp} \hat{f}$. -/
noncomputable def orthProjComplement (qhat fhat : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  fhat - leastSquaresSpeedVec qhat fhat • qhat

theorem orthProjComplement_def (qhat fhat : EuclideanSpace ℝ (Fin N)) :
    orthProjComplement qhat fhat = fhat - leastSquaresSpeedVec qhat fhat • qhat := by rfl

/-- Orthogonality $\langle R_*, \hat{q} \rangle = 0$ for $\hat{q} \ne 0$. -/
theorem inner_orthProjComplement_eq_zero {qhat : EuclideanSpace ℝ (Fin N)} (hq : qhat ≠ 0)
    (fhat : EuclideanSpace ℝ (Fin N)) :
    ⟪orthProjComplement qhat fhat, qhat⟫_ℝ = 0 := by
  have hqn : ‖qhat‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  rw [orthProjComplement_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    leastSquaresSpeedVec_def, div_mul_cancel₀ _ hqn, real_inner_comm, sub_self]

/-- Squared residual decomposition
$\lVert \hat{f} - s \hat{q} \rVert^2 = \lVert R_* \rVert^2 + (s - s_*)^2 \lVert \hat{q} \rVert^2$.
-/
theorem norm_sq_precondResidual_lsq_eq {qhat : EuclideanSpace ℝ (Fin N)} (hq : qhat ≠ 0)
    (fhat : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    ‖fhat - s • qhat‖ ^ 2 =
      ‖orthProjComplement qhat fhat‖ ^ 2 +
        (s - leastSquaresSpeedVec qhat fhat) ^ 2 * ‖qhat‖ ^ 2 := by
  have hsplit : fhat - s • qhat =
      orthProjComplement qhat fhat - (s - leastSquaresSpeedVec qhat fhat) • qhat := by
    rw [orthProjComplement_def]; module
  rw [hsplit, norm_sub_sq_real, real_inner_smul_right, inner_orthProjComplement_eq_zero hq fhat,
    mul_zero, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Norm identity $\lVert \hat{f} - s \hat{q} \rVert =$
$\sqrt{\lVert R_* \rVert^2 + (s - s_*)^2 \lVert \hat{q} \rVert^2}$. -/
theorem norm_precondResidual_lsq_eq {qhat : EuclideanSpace ℝ (Fin N)} (hq : qhat ≠ 0)
    (fhat : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    ‖fhat - s • qhat‖ =
      Real.sqrt (‖orthProjComplement qhat fhat‖ ^ 2 +
        (s - leastSquaresSpeedVec qhat fhat) ^ 2 * ‖qhat‖ ^ 2) := by
  rw [← norm_sq_precondResidual_lsq_eq hq fhat s, Real.sqrt_sq (norm_nonneg _)]

/-- Unique minimization property of $s_*$ for $s \mapsto \lVert \hat{f} - s \hat{q} \rVert$. -/
theorem leastSquaresSpeedVec_unique_min {qhat : EuclideanSpace ℝ (Fin N)} (hq : qhat ≠ 0)
    (fhat : EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    ‖orthProjComplement qhat fhat‖ ≤ ‖fhat - s • qhat‖ ∧
      (‖fhat - s • qhat‖ = ‖orthProjComplement qhat fhat‖ ↔
        s = leastSquaresSpeedVec qhat fhat) := by
  have hsq := norm_sq_precondResidual_lsq_eq hq fhat s
  have hle : ‖orthProjComplement qhat fhat‖ ≤ ‖fhat - s • qhat‖ := by
    have h1 : ‖orthProjComplement qhat fhat‖ ^ 2 ≤ ‖fhat - s • qhat‖ ^ 2 := by
      rw [hsq]; linarith [mul_nonneg (sq_nonneg (s - leastSquaresSpeedVec qhat fhat))
        (sq_nonneg ‖qhat‖)]
    nlinarith [norm_nonneg (orthProjComplement qhat fhat), norm_nonneg (fhat - s • qhat)]
  refine ⟨hle, ⟨fun heq ↦ ?_, fun hs ↦ by rw [hs, orthProjComplement_def]⟩⟩
  have h0 : (s - leastSquaresSpeedVec qhat fhat) ^ 2 * ‖qhat‖ ^ 2 = 0 := by
    have hsq' : ‖fhat - s • qhat‖ ^ 2 = ‖orthProjComplement qhat fhat‖ ^ 2 := by rw [heq]
    linarith
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
  · exact absurd (norm_eq_zero.mp (sq_eq_zero_iff.mp h2)) hq

/-- Angle formula $\lVert R_* \rVert = \lVert \hat{f} \rVert |\sin \theta|$ where
$\theta = \angle(\hat{q}, \hat{f})$. -/
theorem norm_orthProjComplement_eq_mul_sin_angle {qhat : EuclideanSpace ℝ (Fin N)} (hq : qhat ≠ 0)
    (fhat : EuclideanSpace ℝ (Fin N)) :
    ‖orthProjComplement qhat fhat‖ =
      ‖fhat‖ * |Real.sin (InnerProductGeometry.angle qhat fhat)| := by
  have hq0 : ‖qhat‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hcos : leastSquaresSpeedVec qhat fhat * ‖qhat‖ =
      ‖fhat‖ * Real.cos (InnerProductGeometry.angle qhat fhat) := by
    rw [leastSquaresSpeedVec_def, InnerProductGeometry.cos_angle]
    by_cases hf : ‖fhat‖ = 0
    · simp [norm_eq_zero.mp hf]
    · field_simp
  have hsq_R : ‖orthProjComplement qhat fhat‖ ^ 2 =
      ‖fhat‖ ^ 2 * Real.sin (InnerProductGeometry.angle qhat fhat) ^ 2 := by
    have h0 := norm_sq_precondResidual_lsq_eq hq fhat 0
    simp only [zero_smul, sub_zero, zero_sub, neg_sq] at h0
    have hsc : leastSquaresSpeedVec qhat fhat ^ 2 * ‖qhat‖ ^ 2 =
        ‖fhat‖ ^ 2 * Real.cos (InnerProductGeometry.angle qhat fhat) ^ 2 := by
      calc leastSquaresSpeedVec qhat fhat ^ 2 * ‖qhat‖ ^ 2
          = (leastSquaresSpeedVec qhat fhat * ‖qhat‖) ^ 2 := by ring
        _ = (‖fhat‖ * Real.cos (InnerProductGeometry.angle qhat fhat)) ^ 2 := by rw [hcos]
        _ = ‖fhat‖ ^ 2 * Real.cos (InnerProductGeometry.angle qhat fhat) ^ 2 := by ring
    have hpyth := Real.sin_sq_add_cos_sq (InnerProductGeometry.angle qhat fhat)
    nlinarith
  have hsqrt := congrArg Real.sqrt hsq_R
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq_eq_abs] at hsqrt
  exact hsqrt

/-- Angle-form residual length
$\lVert \hat{f} - s \hat{q} \rVert = \lVert \hat{f} \rVert
\sqrt{\sin^2\theta + (1 - s / s_*)^2 \cos^2\theta}$ when $\hat{q} \ne 0$ and $s_* \ne 0$. -/
theorem norm_precondResidual_angle_eq {qhat : EuclideanSpace ℝ (Fin N)} (hq : qhat ≠ 0)
    (fhat : EuclideanSpace ℝ (Fin N)) (hsne : leastSquaresSpeedVec qhat fhat ≠ 0) (s : ℝ) :
    let θ := InnerProductGeometry.angle qhat fhat
    let sStar := leastSquaresSpeedVec qhat fhat
    ‖fhat - s • qhat‖ =
      ‖fhat‖ * Real.sqrt (Real.sin θ ^ 2 + (1 - s / sStar) ^ 2 * Real.cos θ ^ 2) := by
  intro θ sStar
  have hq0 : ‖qhat‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hcos : sStar * ‖qhat‖ = ‖fhat‖ * Real.cos θ := by
    dsimp only [sStar, θ]
    rw [leastSquaresSpeedVec_def, InnerProductGeometry.cos_angle]
    by_cases hf : ‖fhat‖ = 0
    · simp [norm_eq_zero.mp hf]
    · field_simp
  have hR : ‖orthProjComplement qhat fhat‖ ^ 2 = ‖fhat‖ ^ 2 * Real.sin θ ^ 2 := by
    rw [norm_orthProjComplement_eq_mul_sin_angle hq fhat, mul_pow, sq_abs]
  have hterm : (s - sStar) ^ 2 * ‖qhat‖ ^ 2 =
      ‖fhat‖ ^ 2 * ((1 - s / sStar) ^ 2 * Real.cos θ ^ 2) := by
    have hsne' : sStar ≠ 0 := hsne
    have hfac : (s - sStar) * ‖qhat‖ = -(1 - s / sStar) * (sStar * ‖qhat‖) := by
      field_simp; ring
    calc (s - sStar) ^ 2 * ‖qhat‖ ^ 2 = ((s - sStar) * ‖qhat‖) ^ 2 := by ring
      _ = (-(1 - s / sStar) * (sStar * ‖qhat‖)) ^ 2 := by rw [hfac]
      _ = (1 - s / sStar) ^ 2 * (‖fhat‖ * Real.cos θ) ^ 2 := by rw [hcos]; ring
      _ = ‖fhat‖ ^ 2 * ((1 - s / sStar) ^ 2 * Real.cos θ ^ 2) := by ring
  rw [norm_precondResidual_lsq_eq hq fhat s, hR]
  change Real.sqrt (‖fhat‖ ^ 2 * Real.sin θ ^ 2 + (s - sStar) ^ 2 * ‖qhat‖ ^ 2) = _
  rw [hterm, ← mul_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- For any exact Rankine–Hugoniot jump (shock or contact) with $A [q] \ne 0$, the least-squares
speed recovers the exact speed $\sigma$ and $R_* = 0$. -/
theorem leastSquares_rankineHugoniot_exact {L : ConservationLaw N}
    {uL uR : EuclideanSpace ℝ (Fin N)} {σ : ℝ} (hrh : L.HasRankineHugoniot uL uR σ)
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hq : A (L.conserved uR - L.conserved uL) ≠ 0) :
    leastSquaresSpeedVec (A (L.conserved uR - L.conserved uL)) (A (L.flux uR - L.flux uL)) = σ ∧
    orthProjComplement (A (L.conserved uR - L.conserved uL)) (A (L.flux uR - L.flux uL)) = 0 := by
  have hf : A (L.flux uR - L.flux uL) = σ • A (L.conserved uR - L.conserved uL) := by
    rw [hrh.2.2, map_smul]
  have hqn : ‖A (L.conserved uR - L.conserved uL)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  have hs : leastSquaresSpeedVec (A (L.conserved uR - L.conserved uL))
      (A (L.flux uR - L.flux uL)) = σ := by
    rw [leastSquaresSpeedVec_def, hf, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ hqn]
  exact ⟨hs, by rw [orthProjComplement_def, hs, hf, sub_self]⟩

private lemma norm_sub_le_of_hasDerivAt_uIcc' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g g' : ℝ → E} {a b C : ℝ} (hd : ∀ τ ∈ uIcc a b, HasDerivAt g (g' τ) τ)
    (hc : ContinuousOn g' (uIcc a b)) (hb : ∀ τ ∈ uIcc a b, ‖g' τ‖ ≤ C) :
    ‖g b - g a‖ ≤ C * |b - a| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ hb τ (uIoc_subset_uIcc hτ)

/-- Lower bound $\lVert [q] \rVert \ge (c_q / 2) |\zeta|$ along a weak simple wave curve around
midpoint $\bar{u} = W_k(u_-, \zeta / 2)$. -/
theorem norm_conserved_sub_simpleCurve_ge {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζ : ℝ}
    (hζ : ζ ∈ W.simpleDomain k uL) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ζ / 2) (ζ / 2), W.simpleCurve k uL (ζ / 2 + τ) ∈ S)
    {Mr Lq cq : ℝ} (hMr0 : 0 ≤ Mr) (hLq0 : 0 ≤ Lq)
    (hMr : ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hLq : ∀ u ∈ S, ∀ v ∈ S,
      ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
        Lq * ‖u - v‖)
    (hcq : cq ≤ ‖fderiv ℝ L.conserved (W.simpleCurve k uL (ζ / 2))
      (L.eigenvec k (W.simpleCurve k uL (ζ / 2)))‖)
    (hsmall : Lq * Mr * |ζ| ≤ cq) :
    (cq / 2) * |ζ| ≤ ‖L.conserved (W.simpleCurve k uL ζ) - L.conserved uL‖ := by
  let uBar := W.simpleCurve k uL (ζ / 2)
  let I := uIcc (-ζ / 2) (ζ / 2)
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦ W.simpleCurve k uL (ζ / 2 + τ)
  let V : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun u ↦ fderiv ℝ L.conserved u (L.eigenvec k u)
  have hsub0 : uIcc 0 ζ ⊆ W.simpleDomain k uL :=
    (W.ordConnected_simpleDomain k uL huL).uIcc_subset (W.zero_mem_simpleDomain k uL huL) hζ
  have h0_mem : (0 : ℝ) ∈ I := by
    rcases le_total 0 ζ with h0 | h0
    · rw [show I = Icc (-ζ / 2) (ζ / 2) from uIcc_of_le (by linarith)]; constructor <;> linarith
    · rw [show I = Icc (ζ / 2) (-ζ / 2) from uIcc_of_ge (by linarith)]; constructor <;> linarith
  have hτ_abs : ∀ τ ∈ I, |τ| ≤ |ζ| / 2 := fun τ hτ ↦ by
    rw [abs_le]; rcases le_total 0 ζ with h0 | h0
    · rw [show I = Icc (-ζ / 2) (ζ / 2) from uIcc_of_le (by linarith)] at hτ
      exact ⟨by linarith [abs_of_nonneg h0, hτ.1], by linarith [abs_of_nonneg h0, hτ.2]⟩
    · rw [show I = Icc (ζ / 2) (-ζ / 2) from uIcc_of_ge (by linarith)] at hτ
      exact ⟨by linarith [abs_of_nonpos h0, hτ.1], by linarith [abs_of_nonpos h0, hτ.2]⟩
  have hτ_shift : ∀ τ ∈ I, ζ / 2 + τ ∈ W.simpleDomain k uL := fun τ hτ ↦ hsub0 <| by
    rcases le_total 0 ζ with h0 | h0
    · rw [show I = Icc (-ζ / 2) (ζ / 2) from uIcc_of_le (by linarith)] at hτ
      rw [uIcc_of_le h0]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    · rw [show I = Icc (ζ / 2) (-ζ / 2) from uIcc_of_ge (by linarith)] at hτ
      rw [uIcc_of_ge h0]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hγ_dom : ∀ τ ∈ I, γ τ ∈ L.domain :=
    fun τ hτ ↦ W.simpleCurve_mem_domain k uL huL _ (hτ_shift τ hτ)
  have hd_γ : ∀ τ ∈ I, HasDerivAt γ (L.eigenvec k (γ τ)) τ := fun τ hτ ↦ by
    have h := (W.hasDerivAt_simpleCurve k uL huL (ζ / 2 + τ) (hτ_shift τ hτ)).scomp τ
      ((hasDerivAt_id τ).const_add (ζ / 2))
    rw [one_smul] at h; exact h
  have hc_γ : ContinuousOn γ I := fun τ hτ ↦ (hd_γ τ hτ).continuousAt.continuousWithinAt
  have hc_r : ContinuousOn (fun τ ↦ L.eigenvec k (γ τ)) I :=
    (L.contDiffOn_eigenvec k).continuousOn.comp hc_γ hγ_dom
  have hc_V : ContinuousOn (fun τ ↦ V (γ τ)) I :=
    ((L.contDiffOn_conserved.continuousOn_fderiv_of_isOpen L.isOpen_domain (by norm_num)).comp
      hc_γ hγ_dom).clm_apply hc_r
  have hγ0 : γ 0 = uBar := by simp [γ, uBar]
  have hγL : γ (-ζ / 2) = uL := by
    dsimp [γ]; rw [show ζ / 2 + -ζ / 2 = 0 by ring, W.simpleCurve_zero k uL huL]
  have hγR : γ (ζ / 2) = W.simpleCurve k uL ζ := by
    dsimp [γ]; rw [show ζ / 2 + ζ / 2 = ζ by ring]
  have hdist : ∀ τ ∈ I, ‖γ τ - uBar‖ ≤ Mr * (|ζ| / 2) := fun τ hτ ↦ by
    have hsubI : uIcc 0 τ ⊆ I := ordConnected_uIcc.uIcc_subset h0_mem hτ
    rw [← hγ0]
    have h1 := norm_sub_le_of_hasDerivAt_uIcc' (fun σ hσ ↦ hd_γ σ (hsubI hσ))
      (hc_r.mono hsubI) (fun σ hσ ↦ hMr _ (hS σ (hsubI hσ)))
    rw [sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hτ_abs τ hτ) hMr0)
  let G : ℝ → EuclideanSpace ℝ (Fin N) := fun τ ↦ L.conserved (γ τ) - τ • V uBar
  have hd_G : ∀ τ ∈ I, HasDerivAt G (V (γ τ) - V uBar) τ := fun τ hτ ↦ by
    have hd1 := (L.differentiableAt_conserved (hγ_dom τ hτ)).hasFDerivAt.comp_hasDerivAt τ
      (hd_γ τ hτ)
    have hd2 := (hasDerivAt_id τ).smul_const (V uBar)
    rw [one_smul] at hd2; exact hd1.sub hd2
  have hG_bd : ‖G (ζ / 2) - G (-ζ / 2)‖ ≤ (Lq * Mr * (|ζ| / 2)) * |ζ| := by
    have h := norm_sub_le_of_hasDerivAt_uIcc' hd_G (hc_V.sub continuousOn_const) fun τ hτ ↦
      (hLq _ (hS τ hτ) _ (hγ0 ▸ hS 0 h0_mem)).trans
        (mul_le_mul_of_nonneg_left (hdist τ hτ) hLq0)
    rwa [show ζ / 2 - -ζ / 2 = ζ by ring, ← mul_assoc] at h
  have hG_eq : G (ζ / 2) - G (-ζ / 2) =
      (L.conserved (W.simpleCurve k uL ζ) - L.conserved uL) - ζ • V uBar := by
    dsimp only [G]; rw [hγR, hγL]; module
  rw [hG_eq] at hG_bd
  have hlin : cq * |ζ| ≤ ‖ζ • V uBar‖ := by
    calc cq * |ζ| = |ζ| * cq := mul_comm _ _
      _ ≤ |ζ| * ‖V uBar‖ := mul_le_mul_of_nonneg_left hcq (abs_nonneg ζ)
      _ = ‖ζ • V uBar‖ := by rw [norm_smul, Real.norm_eq_abs]
  have htri : ‖ζ • V uBar‖ - ‖(L.conserved (W.simpleCurve k uL ζ) - L.conserved uL) - ζ • V uBar‖ ≤
      ‖L.conserved (W.simpleCurve k uL ζ) - L.conserved uL‖ := by
    have h2 : ‖ζ • V uBar‖ ≤ ‖L.conserved (W.simpleCurve k uL ζ) - L.conserved uL‖ +
        ‖(L.conserved (W.simpleCurve k uL ζ) - L.conserved uL) - ζ • V uBar‖ := by
      calc ‖ζ • V uBar‖
          = ‖(L.conserved (W.simpleCurve k uL ζ) - L.conserved uL) -
              ((L.conserved (W.simpleCurve k uL ζ) - L.conserved uL) - ζ • V uBar)‖ := by
            congr 1; module
        _ ≤ _ := norm_sub_le _ _
    linarith
  have herr : (Lq * Mr * (|ζ| / 2)) * |ζ| ≤ (cq / 2) * |ζ| := by
    calc (Lq * Mr * (|ζ| / 2)) * |ζ| = (Lq * Mr * |ζ| / 2) * |ζ| := by ring
      _ ≤ (cq / 2) * |ζ| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

/-- **Simple-wave least-squares wavespeed and cubic residual bounds**: for $u_+ = W_k(u_-, \zeta)$
with invertible preconditioner $A$ ($\lVert A \rVert \le K_A$,
$\lVert A^{-1} \rVert \le K_{A^{-1}}$) and $c_q \le \lVert Dq(\bar{u}) r_k(\bar{u}) \rVert$, proves
the preconditioned cubic midpoint expansion, lower bound on $\lVert A [q] \rVert$, quadratic speed
deviation $|s_* - \lambda_k(\bar{u})| \le C_s \zeta^2$, cubic optimal residual
$\lVert R_* \rVert \le C |\zeta|^3$, and general speed expansion
$R(s) = (\lambda_k(\bar{u}) - s) \hat{[q]} + O(|\zeta|^3) = (s_* - s) \hat{[q]} + O(|\zeta|^3)$. -/
theorem simpleWave_leastSquares_bounds {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζ : ℝ}
    (hζ : ζ ∈ W.simpleDomain k uL) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ζ / 2) (ζ / 2), W.simpleCurve k uL (ζ / 2 + τ) ∈ S)
    {Mr Mq Mnl Lnl Lq cq KA KAinv : ℝ} (hMr0 : 0 ≤ Mr) (hMq0 : 0 ≤ Mq) (hMnl0 : 0 ≤ Mnl)
    (hLnl0 : 0 ≤ Lnl) (hLq0 : 0 ≤ Lq) (hcq0 : 0 < cq) (hKA0 : 0 < KA) (hKAinv0 : 0 < KAinv)
    (hMr : ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hMq : ∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq)
    (hMnl : ∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl)
    (hLnl : ∀ u ∈ S, ∀ v ∈ S, |L.charNonlinearity k u - L.charNonlinearity k v| ≤ Lnl * ‖u - v‖)
    (hLq : ∀ u ∈ S, ∀ v ∈ S,
      ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
        Lq * ‖u - v‖)
    (hcq : cq ≤ ‖fderiv ℝ L.conserved (W.simpleCurve k uL (ζ / 2))
      (L.eigenvec k (W.simpleCurve k uL (ζ / 2)))‖)
    (hsmall : Lq * Mr * |ζ| ≤ cq)
    (A : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (hA : ‖(A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ KA)
    (hAinv : ‖(A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ KAinv) :
    let uBar := W.simpleCurve k uL (ζ / 2)
    let uR := W.simpleCurve k uL ζ
    let qhat := A (L.conserved uR - L.conserved uL)
    let fhat := A (L.flux uR - L.flux uL)
    let C3 := Mr * (Lnl * Mq + Mnl * Lq) / 4
    ‖fhat - L.eigenval k uBar • qhat‖ ≤ KA * C3 * |ζ| ^ 3 ∧
    (cq / (2 * KAinv)) * |ζ| ≤ ‖qhat‖ ∧
    (ζ ≠ 0 → |leastSquaresSpeedVec qhat fhat - L.eigenval k uBar| ≤
      (2 * KA * KAinv * C3 / cq) * ζ ^ 2) ∧
    (ζ ≠ 0 → ‖orthProjComplement qhat fhat‖ ≤ KA * C3 * |ζ| ^ 3) ∧
    ∀ s : ℝ,
      ‖(fhat - s • qhat) - (L.eigenval k uBar - s) • qhat‖ ≤ KA * C3 * |ζ| ^ 3 ∧
      (ζ ≠ 0 → ‖(fhat - s • qhat) - (leastSquaresSpeedVec qhat fhat - s) • qhat‖ ≤
        KA * C3 * |ζ| ^ 3) := by
  intro uBar uR qhat fhat C3
  have hmid := (simpleWave_midpoint_jumpResidual_bound W huL hζ hS hMr0 hMq0 hMnl0 hLnl0 hLq0
    hMr hMq hMnl hLnl hLq).1
  have hC3_nonneg : 0 ≤ C3 := by dsimp only [C3]; positivity
  have hfhat_mid : ‖fhat - L.eigenval k uBar • qhat‖ ≤ KA * C3 * |ζ| ^ 3 := by
    have heq : fhat - L.eigenval k uBar • qhat =
        (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
          (jumpResidualVec L.conserved L.flux uL uR (L.eigenval k uBar)) := by
      simp only [fhat, qhat, jumpResidualVec_def, map_sub, map_smul]; rfl
    rw [heq]
    calc ‖(A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) _‖
        ≤ ‖(A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ *
            ‖jumpResidualVec L.conserved L.flux uL uR (L.eigenval k uBar)‖ :=
          (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).le_opNorm _
      _ ≤ KA * (C3 * |ζ| ^ 3) := mul_le_mul hA hmid (norm_nonneg _) hKA0.le
      _ = KA * C3 * |ζ| ^ 3 := (mul_assoc _ _ _).symm
  have hq_ge : (cq / 2) * |ζ| ≤ ‖L.conserved uR - L.conserved uL‖ :=
    norm_conserved_sub_simpleCurve_ge W huL hζ hS hMr0 hLq0 hMr hLq hcq hsmall
  have hqhat_ge : (cq / (2 * KAinv)) * |ζ| ≤ ‖qhat‖ := by
    have hinv : ‖L.conserved uR - L.conserved uL‖ ≤ KAinv * ‖qhat‖ := by
      calc ‖L.conserved uR - L.conserved uL‖
          = ‖(A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) qhat‖ := by
            dsimp only [qhat]; rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply]
        _ ≤ ‖(A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ * ‖qhat‖ :=
            (A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).le_opNorm _
        _ ≤ KAinv * ‖qhat‖ := mul_le_mul_of_nonneg_right hAinv (norm_nonneg _)
    have h1 : (cq / 2) * |ζ| ≤ KAinv * ‖qhat‖ := hq_ge.trans hinv
    rw [div_mul_eq_div_div, div_mul_eq_mul_div, div_le_iff₀ hKAinv0]
    linarith
  have hqhat_ne : ζ ≠ 0 → qhat ≠ 0 := fun hζ0 hq0 ↦ by
    have hpos : 0 < (cq / (2 * KAinv)) * |ζ| := by positivity
    rw [hq0, norm_zero] at hqhat_ge; linarith
  have hspd : ζ ≠ 0 → |leastSquaresSpeedVec qhat fhat - L.eigenval k uBar| ≤
      (2 * KA * KAinv * C3 / cq) * ζ ^ 2 := fun hζ0 ↦ by
    have hqne := hqhat_ne hζ0
    have hqpos : 0 < ‖qhat‖ := norm_pos_iff.mpr hqne
    have hqn : ‖qhat‖ ^ 2 ≠ 0 := pow_ne_zero 2 hqpos.ne'
    have hdiff : leastSquaresSpeedVec qhat fhat - L.eigenval k uBar =
        ⟪qhat, fhat - L.eigenval k uBar • qhat⟫_ℝ / ‖qhat‖ ^ 2 := by
      rw [leastSquaresSpeedVec_def, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, sub_div, mul_div_cancel_right₀ _ hqn]
    rw [hdiff, abs_div, abs_of_pos (sq_pos_of_pos hqpos)]
    have hcs : |⟪qhat, fhat - L.eigenval k uBar • qhat⟫_ℝ| ≤
        ‖qhat‖ * ‖fhat - L.eigenval k uBar • qhat‖ := abs_real_inner_le_norm _ _
    have h1 : |⟪qhat, fhat - L.eigenval k uBar • qhat⟫_ℝ| / ‖qhat‖ ^ 2 ≤
        ‖fhat - L.eigenval k uBar • qhat‖ / ‖qhat‖ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hqpos) hqpos]
      calc |⟪qhat, fhat - L.eigenval k uBar • qhat⟫_ℝ| * ‖qhat‖
          ≤ (‖qhat‖ * ‖fhat - L.eigenval k uBar • qhat‖) * ‖qhat‖ :=
            mul_le_mul_of_nonneg_right hcs hqpos.le
        _ = ‖fhat - L.eigenval k uBar • qhat‖ * ‖qhat‖ ^ 2 := by ring
    have hlow_pos : 0 < (cq / (2 * KAinv)) * |ζ| := by positivity
    have h2 : ‖fhat - L.eigenval k uBar • qhat‖ / ‖qhat‖ ≤
        (KA * C3 * |ζ| ^ 3) / ((cq / (2 * KAinv)) * |ζ|) :=
      div_le_div₀ (by positivity) hfhat_mid hlow_pos hqhat_ge
    refine (h1.trans h2).trans_eq ?_
    have habs : |ζ| ≠ 0 := abs_ne_zero.mpr hζ0
    have hsq : |ζ| ^ 2 = ζ ^ 2 := sq_abs ζ
    have hcqne : cq ≠ 0 := hcq0.ne'
    have hkane : KAinv ≠ 0 := hKAinv0.ne'
    rw [← hsq]; field_simp
  have hRstar : ζ ≠ 0 → ‖orthProjComplement qhat fhat‖ ≤ KA * C3 * |ζ| ^ 3 := fun hζ0 ↦
    ((leastSquaresSpeedVec_unique_min (hqhat_ne hζ0) fhat (L.eigenval k uBar)).1).trans hfhat_mid
  refine ⟨hfhat_mid, hqhat_ge, hspd, hRstar, fun s ↦ ⟨?_, fun hζ0 ↦ ?_⟩⟩
  · have heq : (fhat - s • qhat) - (L.eigenval k uBar - s) • qhat =
        fhat - L.eigenval k uBar • qhat := by module
    rw [heq]; exact hfhat_mid
  · have heq : (fhat - s • qhat) - (leastSquaresSpeedVec qhat fhat - s) • qhat =
        orthProjComplement qhat fhat := by rw [orthProjComplement_def]; module
    rw [heq]; exact hRstar hζ0

/-- Order-$(1+\beta)$ residual bound when $|s - \lambda_k(\bar{u})| \le C_\beta |\zeta|^\beta$
with $0 \le \beta \le 2$ and $|\zeta| \le 1$. -/
theorem simpleWave_residual_of_speed_power_bound {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} {uL : EuclideanSpace ℝ (Fin N)} (huL : uL ∈ L.domain) {ζ : ℝ}
    (hζ : ζ ∈ W.simpleDomain k uL) (hζ1 : |ζ| ≤ 1) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ζ / 2) (ζ / 2), W.simpleCurve k uL (ζ / 2 + τ) ∈ S)
    {Mr Mq Mnl Lnl Lq KA β Cβ s : ℝ} (hMr0 : 0 ≤ Mr) (hMq0 : 0 ≤ Mq) (hMnl0 : 0 ≤ Mnl)
    (hLnl0 : 0 ≤ Lnl) (hLq0 : 0 ≤ Lq) (hKA0 : 0 ≤ KA) (hβ0 : 0 ≤ β) (hβ2 : β ≤ 2)
    (hMr : ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hMq : ∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq)
    (hMnl : ∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl)
    (hLnl : ∀ u ∈ S, ∀ v ∈ S, |L.charNonlinearity k u - L.charNonlinearity k v| ≤ Lnl * ‖u - v‖)
    (hLq : ∀ u ∈ S, ∀ v ∈ S,
      ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
        Lq * ‖u - v‖)
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) (hA : ‖A‖ ≤ KA)
    (hs : |s - L.eigenval k (W.simpleCurve k uL (ζ / 2))| ≤ Cβ * |ζ| ^ β) :
    let uR := W.simpleCurve k uL ζ
    ‖A (jumpResidualVec L.conserved L.flux uL uR s)‖ ≤
      KA * (Mr * (Lnl * Mq + Mnl * Lq) / 4 + Cβ * Mq) * |ζ| ^ (1 + β) := by
  intro uR
  by_cases hζ0 : ζ = 0
  · subst hζ0
    have h0 : uR = uL := W.simpleCurve_zero k uL huL
    rw [h0, jumpResidualVec_self, map_zero, norm_zero, abs_zero, Real.zero_rpow (by linarith),
      mul_zero]
  · have hpos : 0 < |ζ| := abs_pos.mpr hζ0
    have hmid := simpleWave_midpoint_jumpResidual_bound W huL hζ hS hMr0 hMq0 hMnl0 hLnl0 hLq0
      hMr hMq hMnl hLnl hLq
    have hpow : |ζ| ^ (3 : ℝ) ≤ |ζ| ^ (1 + β) :=
      Real.rpow_le_rpow_of_exponent_ge hpos hζ1 (by linarith)
    have hpow3 : |ζ| ^ 3 = |ζ| ^ (3 : ℝ) := by norm_cast
    have hCβ0 : 0 ≤ Cβ := by
      have h1 : 0 ≤ Cβ * |ζ| ^ β := (abs_nonneg _).trans hs
      exact nonneg_of_mul_nonneg_left h1 (Real.rpow_pos_of_pos hpos β)
    have hq_le : ‖L.conserved uR - L.conserved uL‖ ≤ Mq * |ζ| := by
      have hsub0 : uIcc 0 ζ ⊆ W.simpleDomain k uL :=
        (W.ordConnected_simpleDomain k uL huL).uIcc_subset (W.zero_mem_simpleDomain k uL huL) hζ
      have hd_q : ∀ τ ∈ uIcc (-ζ / 2) (ζ / 2),
          HasDerivAt (fun t ↦ L.conserved (W.simpleCurve k uL (ζ / 2 + t)))
            (fderiv ℝ L.conserved (W.simpleCurve k uL (ζ / 2 + τ))
              (L.eigenvec k (W.simpleCurve k uL (ζ / 2 + τ)))) τ := fun τ hτ ↦ by
        have hτm : ζ / 2 + τ ∈ W.simpleDomain k uL := hsub0 <| by
          rcases le_total 0 ζ with h0 | h0
          · rw [uIcc_of_le (by linarith)] at hτ
            rw [uIcc_of_le h0]; constructor <;> linarith [hτ.1, hτ.2]
          · rw [uIcc_of_ge (by linarith)] at hτ
            rw [uIcc_of_ge h0]; constructor <;> linarith [hτ.1, hτ.2]
        have hdγ := (W.hasDerivAt_simpleCurve k uL huL (ζ / 2 + τ) hτm).scomp τ
          ((hasDerivAt_id τ).const_add (ζ / 2))
        rw [one_smul] at hdγ
        exact (L.differentiableAt_conserved
          (W.simpleCurve_mem_domain k uL huL _ hτm)).hasFDerivAt.comp_hasDerivAt τ hdγ
      have hc_γ : ContinuousOn (fun τ ↦ W.simpleCurve k uL (ζ / 2 + τ)) (uIcc (-ζ / 2) (ζ / 2)) :=
        fun τ hτ ↦ by
          have hτm : ζ / 2 + τ ∈ W.simpleDomain k uL := hsub0 <| by
            rcases le_total 0 ζ with h0 | h0
            · rw [uIcc_of_le (by linarith)] at hτ
              rw [uIcc_of_le h0]; constructor <;> linarith [hτ.1, hτ.2]
            · rw [uIcc_of_ge (by linarith)] at hτ
              rw [uIcc_of_ge h0]; constructor <;> linarith [hτ.1, hτ.2]
          exact ((W.hasDerivAt_simpleCurve k uL huL (ζ / 2 + τ) hτm).scomp τ
            ((hasDerivAt_id τ).const_add (ζ / 2))).continuousAt.continuousWithinAt
      have hdom : ∀ τ ∈ uIcc (-ζ / 2) (ζ / 2), W.simpleCurve k uL (ζ / 2 + τ) ∈ L.domain :=
        fun τ hτ ↦ W.simpleCurve_mem_domain k uL huL _ <| hsub0 <| by
          rcases le_total 0 ζ with h0 | h0
          · rw [uIcc_of_le (by linarith)] at hτ
            rw [uIcc_of_le h0]; constructor <;> linarith [hτ.1, hτ.2]
          · rw [uIcc_of_ge (by linarith)] at hτ
            rw [uIcc_of_ge h0]; constructor <;> linarith [hτ.1, hτ.2]
      have hc_V : ContinuousOn (fun τ ↦ fderiv ℝ L.conserved (W.simpleCurve k uL (ζ / 2 + τ))
          (L.eigenvec k (W.simpleCurve k uL (ζ / 2 + τ)))) (uIcc (-ζ / 2) (ζ / 2)) :=
        ((L.contDiffOn_conserved.continuousOn_fderiv_of_isOpen L.isOpen_domain (by norm_num)).comp
          hc_γ hdom).clm_apply ((L.contDiffOn_eigenvec k).continuousOn.comp hc_γ hdom)
      have h := norm_sub_le_of_hasDerivAt_uIcc' hd_q hc_V fun τ hτ ↦ hMq _ (hS τ hτ)
      have hL : W.simpleCurve k uL (ζ / 2 + -ζ / 2) = uL := by
        rw [show ζ / 2 + -ζ / 2 = 0 by ring, W.simpleCurve_zero k uL huL]
      have hR : W.simpleCurve k uL (ζ / 2 + ζ / 2) = uR := by
        dsimp only [uR]; rw [show ζ / 2 + ζ / 2 = ζ by ring]
      rwa [hR, hL, show ζ / 2 - -ζ / 2 = ζ by ring] at h
    have hsplit : jumpResidualVec L.conserved L.flux uL uR s =
        jumpResidualVec L.conserved L.flux uL uR (L.eigenval k (W.simpleCurve k uL (ζ / 2))) +
          (L.eigenval k (W.simpleCurve k uL (ζ / 2)) - s) • (L.conserved uR - L.conserved uL) := by
      rw [jumpResidualVec_def, jumpResidualVec_def]; module
    have hraw : ‖jumpResidualVec L.conserved L.flux uL uR s‖ ≤
        (Mr * (Lnl * Mq + Mnl * Lq) / 4 + Cβ * Mq) * |ζ| ^ (1 + β) := by
      rw [hsplit]
      have h1 : ‖jumpResidualVec L.conserved L.flux uL uR
          (L.eigenval k (W.simpleCurve k uL (ζ / 2)))‖ ≤
          (Mr * (Lnl * Mq + Mnl * Lq) / 4) * |ζ| ^ (1 + β) :=
        hmid.1.trans (by rw [hpow3]; exact mul_le_mul_of_nonneg_left hpow (by positivity))
      have h2 : ‖(L.eigenval k (W.simpleCurve k uL (ζ / 2)) - s) •
          (L.conserved uR - L.conserved uL)‖ ≤ Cβ * Mq * |ζ| ^ (1 + β) := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
        calc |s - L.eigenval k (W.simpleCurve k uL (ζ / 2))| * ‖L.conserved uR - L.conserved uL‖
            ≤ (Cβ * |ζ| ^ β) * (Mq * |ζ|) :=
              mul_le_mul hs hq_le (norm_nonneg _) (by positivity)
          _ = Cβ * Mq * (|ζ| ^ (1 : ℝ) * |ζ| ^ β) := by rw [Real.rpow_one]; ring
          _ = Cβ * Mq * |ζ| ^ (1 + β) := by rw [← Real.rpow_add hpos]
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    exact (A.le_opNorm _).trans
      ((mul_le_mul hA hraw (norm_nonneg _) hKA0).trans_eq (by ring))

/-- Second-order contact of elementary and simple wave curves at $\zeta = 0$ on a genuinely
nonlinear field: if $E_k(u_-, \cdot)$ and $W_k(u_-, \cdot)$ have $C^2$ derivatives with Lipschitz
second derivatives on $uIcc\,0\,\zeta$, then $\lVert E_k(u_-, \zeta) - W_k(u_-, \zeta) \rVert \le
C |\zeta|^3$. -/
theorem norm_elemCurve_sub_simpleCurve_le_cube {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζ : ℝ} (hζE : ζ ∈ W.elemDomain k uL) (hζW : ζ ∈ W.simpleDomain k uL)
    {L2 : ℝ} (hL2 : 0 ≤ L2)
    (hd2 : ∀ τ ∈ uIcc 0 ζ,
      ‖deriv (deriv (fun s ↦ W.elemCurve k uL s - W.simpleCurve k uL s)) τ -
        deriv (deriv (fun s ↦ W.elemCurve k uL s - W.simpleCurve k uL s)) 0‖ ≤ L2 * |τ|) :
    ‖W.elemCurve k uL ζ - W.simpleCurve k uL ζ‖ ≤ L2 * |ζ| ^ 3 := by
  let g : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ W.elemCurve k uL s - W.simpleCurve k uL s
  have hopen : IsOpen (W.elemDomain k uL ∩ W.simpleDomain k uL) :=
    (W.isOpen_elemDomain k uL huL).inter (W.isOpen_simpleDomain k uL huL)
  have h0_mem : (0 : ℝ) ∈ W.elemDomain k uL ∩ W.simpleDomain k uL :=
    ⟨W.zero_mem_elemDomain k uL huL, W.zero_mem_simpleDomain k uL huL⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
  have hg_zero_pos : ∀ s ∈ Ioo (0 : ℝ) δ, g s = 0 := fun s hs ↦ by
    have hmem : s ∈ W.elemDomain k uL ∩ W.simpleDomain k uL :=
      hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2)
    dsimp only [g]
    rw [W.elemCurve_eq_simpleCurve_of_nonneg k hgnl uL huL s hmem.2 hs.1.le, sub_self]
  have hsubE : uIcc 0 ζ ⊆ W.elemDomain k uL :=
    (W.ordConnected_elemDomain k uL huL).uIcc_subset (W.zero_mem_elemDomain k uL huL) hζE
  have hsubW : uIcc 0 ζ ⊆ W.simpleDomain k uL :=
    (W.ordConnected_simpleDomain k uL huL).uIcc_subset (W.zero_mem_simpleDomain k uL huL) hζW
  have hW_c2 : ContDiffOn ℝ 2 (W.simpleCurve k uL) (W.simpleDomain k uL) := by
    have hc1 : ContDiffOn ℝ 1 (W.simpleCurve k uL) (W.simpleDomain k uL) :=
      (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) (W.isOpen_simpleDomain k uL huL)).mpr
        ⟨fun s hs ↦
          (W.hasDerivAt_simpleCurve k uL huL s hs).differentiableAt.differentiableWithinAt,
         fun h ↦ absurd h (by decide),
         contDiffOn_zero.mpr <| by
           have heq : EqOn (deriv (W.simpleCurve k uL))
               (fun s ↦ L.eigenvec k (W.simpleCurve k uL s)) (W.simpleDomain k uL) :=
             fun s hs ↦ (W.hasDerivAt_simpleCurve k uL huL s hs).deriv
           refine ((L.contDiffOn_eigenvec k).continuousOn.comp
             (fun s hs ↦
               (W.hasDerivAt_simpleCurve k uL huL s hs).continuousAt.continuousWithinAt)
             (fun s hs ↦ W.simpleCurve_mem_domain k uL huL s hs)).congr heq⟩
    have hd_c1 : ContDiffOn ℝ 1 (deriv (W.simpleCurve k uL)) (W.simpleDomain k uL) := by
      have heq : EqOn (deriv (W.simpleCurve k uL))
          (fun s ↦ L.eigenvec k (W.simpleCurve k uL s)) (W.simpleDomain k uL) :=
        fun s hs ↦ (W.hasDerivAt_simpleCurve k uL huL s hs).deriv
      exact ((L.contDiffOn_eigenvec k).comp hc1
        (fun s hs ↦ W.simpleCurve_mem_domain k uL huL s hs)).congr heq
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen (W.isOpen_simpleDomain k uL huL)]
    exact ⟨fun s hs ↦
      (W.hasDerivAt_simpleCurve k uL huL s hs).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by decide), hd_c1⟩
  have hg_c2 : ContDiffOn ℝ 2 g (W.elemDomain k uL ∩ W.simpleDomain k uL) :=
    ((W.contDiffOn_elemCurve k uL huL).mono inter_subset_left).sub (hW_c2.mono inter_subset_right)
  have hg_d1_c1 : ContDiffOn ℝ 1 (deriv g) (W.elemDomain k uL ∩ W.simpleDomain k uL) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hopen).mp hg_c2).2.2
  have hg_d2_cont :
      ContinuousOn (deriv (deriv g)) (W.elemDomain k uL ∩ W.simpleDomain k uL) :=
    contDiffOn_zero.mp ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hopen).mp hg_d1_c1).2.2
  have hdg_pos : ∀ s ∈ Ioo (0 : ℝ) δ, deriv g s = 0 := fun s hs ↦ by
    have hmem : Ioo (0 : ℝ) δ ∈ nhds s := isOpen_Ioo.mem_nhds hs
    have hev : g =ᶠ[nhds s] fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)) :=
      Filter.eventually_of_mem hmem hg_zero_pos
    rw [hev.deriv_eq, deriv_const]
  have hd2g_pos : ∀ s ∈ Ioo (0 : ℝ) δ, deriv (deriv g) s = 0 := fun s hs ↦ by
    have hmem : Ioo (0 : ℝ) δ ∈ nhds s := isOpen_Ioo.mem_nhds hs
    have hev : deriv g =ᶠ[nhds s] fun _ ↦ (0 : EuclideanSpace ℝ (Fin N)) :=
      Filter.eventually_of_mem hmem hdg_pos
    rw [hev.deriv_eq, deriv_const]
  have hd2g_zero : deriv (deriv g) 0 = 0 := by
    have hcont0 : ContinuousAt (deriv (deriv g)) 0 :=
      hg_d2_cont.continuousAt (hopen.mem_nhds h0_mem)
    have htend : Filter.Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hlim1 : Filter.Tendsto (fun n : ℕ ↦ deriv (deriv g) (δ / ((n : ℝ) + 2)))
        Filter.atTop (nhds (deriv (deriv g) 0)) := hcont0.tendsto.comp htend
    have hlim2 : Filter.Tendsto (fun n : ℕ ↦ deriv (deriv g) (δ / ((n : ℝ) + 2)))
        Filter.atTop (nhds 0) := by
      have heq : (fun n : ℕ ↦ deriv (deriv g) (δ / ((n : ℝ) + 2))) = fun _ ↦ 0 := funext fun n ↦
        hd2g_pos _ ⟨by positivity, div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      rw [heq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hlim2
  have hdg_zero : deriv g 0 = 0 := by
    have h1 := W.hasDerivAt_elemCurve_zero k uL huL
    have h2 := W.hasDerivAt_simpleCurve k uL huL 0 (W.zero_mem_simpleDomain k uL huL)
    rw [W.simpleCurve_zero k uL huL] at h2
    have hsub := (h1.sub h2).deriv
    rwa [sub_self] at hsub
  have hg_zero : g 0 = 0 := by
    dsimp only [g]; rw [W.elemCurve_zero k uL huL, W.simpleCurve_zero k uL huL, sub_self]
  have hsub_both : uIcc 0 ζ ⊆ W.elemDomain k uL ∩ W.simpleDomain k uL :=
    subset_inter hsubE hsubW
  have hdg_bd : ∀ τ ∈ uIcc 0 ζ, ‖deriv g τ‖ ≤ L2 * |ζ| ^ 2 := fun τ hτ ↦ by
    have hsubτ : uIcc 0 τ ⊆ uIcc 0 ζ := ordConnected_uIcc.uIcc_subset left_mem_uIcc hτ
    have hτ_le : |τ| ≤ |ζ| := by
      rcases le_total 0 ζ with h0 | h0
      · rw [uIcc_of_le h0] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
      · rw [uIcc_of_ge h0] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1]
    have hd_dg : ∀ s ∈ uIcc 0 τ, HasDerivAt (deriv g) (deriv (deriv g) s) s := fun s hs ↦
      (((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hopen).mp hg_d1_c1).1 s
        (hsub_both (hsubτ hs))).differentiableAt (hopen.mem_nhds (hsub_both (hsubτ hs)))
        |>.hasDerivAt
    have h1 := norm_sub_le_of_hasDerivAt_uIcc' hd_dg
      (hg_d2_cont.mono (hsubτ.trans hsub_both)) fun s hs ↦ by
        have hs' := hd2 s (hsubτ hs); rw [hd2g_zero, sub_zero] at hs'
        have hs_le : |s| ≤ |ζ| := by
          have hsI := hsubτ hs
          rcases le_total 0 ζ with h0 | h0
          · rw [uIcc_of_le h0] at hsI; rw [abs_of_nonneg hsI.1, abs_of_nonneg h0]; exact hsI.2
          · rw [uIcc_of_ge h0] at hsI; rw [abs_of_nonpos hsI.2, abs_of_nonpos h0]; linarith [hsI.1]
        exact hs'.trans (mul_le_mul_of_nonneg_left hs_le hL2)
    rw [hdg_zero, sub_zero, sub_zero] at h1
    exact h1.trans (by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hτ_le (mul_nonneg hL2 (abs_nonneg ζ)))
  have hd_g : ∀ τ ∈ uIcc 0 ζ, HasDerivAt g (deriv g τ) τ := fun τ hτ ↦
    (((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hopen).mp hg_c2).1 τ
      (hsub_both hτ)).differentiableAt (hopen.mem_nhds (hsub_both hτ)) |>.hasDerivAt
  have hfin := norm_sub_le_of_hasDerivAt_uIcc' hd_g
    (hg_d1_c1.continuousOn.mono hsub_both) hdg_bd
  rw [hg_zero, sub_zero, sub_zero] at hfin
  exact hfin.trans_eq (by ring)

/-- Cubic midpoint residual and quadratic speed bounds for a weak Lax shock along $E_k(u_-, \zeta)$
($\zeta < 0$): exact Rankine–Hugoniot gives $R_* = 0$ and $s_* = \sigma_k(u_-, \zeta)$, while
cubic agreement $E_k = W_k + O(|\zeta|^3)$ implies
$\lVert A([f]_E - \lambda_k(\bar{u})[q]_E) \rVert \le C |\zeta|^3$ and
$|\sigma_k(u_-, \zeta) - \lambda_k(\bar{u})| \le C_s \zeta^2$. -/
theorem elemCurve_shock_leastSquares_bounds {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζ : ℝ} (hζ_neg : ζ < 0) (hζE : ζ ∈ W.elemDomain k uL)
    {CE LqMap LfMap C3W cQ KA KAinv : ℝ} (hCE0 : 0 ≤ CE) (hLqMap0 : 0 ≤ LqMap)
    (hLfMap0 : 0 ≤ LfMap) (hC3W0 : 0 ≤ C3W) (hcQ0 : 0 < cQ) (hKA0 : 0 < KA) (hKAinv0 : 0 < KAinv)
    (hEW : ‖W.elemCurve k uL ζ - W.simpleCurve k uL ζ‖ ≤ CE * |ζ| ^ 3)
    (hLqMap : ‖L.conserved (W.elemCurve k uL ζ) - L.conserved (W.simpleCurve k uL ζ)‖ ≤
      LqMap * ‖W.elemCurve k uL ζ - W.simpleCurve k uL ζ‖)
    (hLfMap : ‖L.flux (W.elemCurve k uL ζ) - L.flux (W.simpleCurve k uL ζ)‖ ≤
      LfMap * ‖W.elemCurve k uL ζ - W.simpleCurve k uL ζ‖)
    (hW_mid : ‖jumpResidualVec L.conserved L.flux uL (W.simpleCurve k uL ζ)
      (L.eigenval k (W.simpleCurve k uL (ζ / 2)))‖ ≤ C3W * |ζ| ^ 3)
    (hW_q : cQ * |ζ| ≤ ‖L.conserved (W.simpleCurve k uL ζ) - L.conserved uL‖)
    (hsmall : LqMap * CE * ζ ^ 2 ≤ cQ / 2)
    (A : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (hA : ‖(A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ KA)
    (hAinv : ‖(A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤ KAinv) :
    let uBar := W.simpleCurve k uL (ζ / 2)
    let uE := W.elemCurve k uL ζ
    let qhat := A (L.conserved uE - L.conserved uL)
    let fhat := A (L.flux uE - L.flux uL)
    let C3E := C3W + (LfMap + |L.eigenval k uBar| * LqMap) * CE
    leastSquaresSpeedVec qhat fhat = W.shockSpeed k uL ζ ∧
    orthProjComplement qhat fhat = 0 ∧
    ‖fhat - L.eigenval k uBar • qhat‖ ≤ KA * C3E * |ζ| ^ 3 ∧
    |W.shockSpeed k uL ζ - L.eigenval k uBar| ≤ (2 * KA * KAinv * C3E / cQ) * ζ ^ 2 := by
  intro uBar uE qhat fhat C3E
  have hζ0 : ζ ≠ 0 := hζ_neg.ne
  have habs_pos : 0 < |ζ| := abs_pos.mpr hζ0
  have hq_diff : ‖L.conserved uE - L.conserved (W.simpleCurve k uL ζ)‖ ≤
      LqMap * CE * |ζ| ^ 3 :=
    hLqMap.trans ((mul_le_mul_of_nonneg_left hEW hLqMap0).trans_eq (by ring))
  have hf_diff : ‖L.flux uE - L.flux (W.simpleCurve k uL ζ)‖ ≤ LfMap * CE * |ζ| ^ 3 :=
    hLfMap.trans ((mul_le_mul_of_nonneg_left hEW hLfMap0).trans_eq (by ring))
  have hqE_ge : (cQ / 2) * |ζ| ≤ ‖L.conserved uE - L.conserved uL‖ := by
    have htri : ‖L.conserved (W.simpleCurve k uL ζ) - L.conserved uL‖ ≤
        ‖L.conserved uE - L.conserved uL‖ +
          ‖L.conserved uE - L.conserved (W.simpleCurve k uL ζ)‖ := by
      calc ‖L.conserved (W.simpleCurve k uL ζ) - L.conserved uL‖
          = ‖(L.conserved uE - L.conserved uL) -
              (L.conserved uE - L.conserved (W.simpleCurve k uL ζ))‖ := by congr 1; module
        _ ≤ _ := norm_sub_le _ _
    have hsm : LqMap * CE * |ζ| ^ 3 ≤ (cQ / 2) * |ζ| := by
      calc LqMap * CE * |ζ| ^ 3 = (LqMap * CE * ζ ^ 2) * |ζ| := by rw [← sq_abs]; ring
        _ ≤ (cQ / 2) * |ζ| := mul_le_mul_of_nonneg_right hsmall habs_pos.le
    linarith
  have hqhat_ge : (cQ / (2 * KAinv)) * |ζ| ≤ ‖qhat‖ := by
    have hinv : ‖L.conserved uE - L.conserved uL‖ ≤ KAinv * ‖qhat‖ := by
      calc ‖L.conserved uE - L.conserved uL‖
          = ‖(A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) qhat‖ := by
            dsimp only [qhat]; rw [ContinuousLinearEquiv.coe_coe, A.symm_apply_apply]
        _ ≤ ‖(A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ * ‖qhat‖ :=
            (A.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).le_opNorm _
        _ ≤ KAinv * ‖qhat‖ := mul_le_mul_of_nonneg_right hAinv (norm_nonneg _)
    rw [div_mul_eq_div_div, div_mul_eq_mul_div, div_le_iff₀ hKAinv0]
    linarith
  have hqhat_ne : qhat ≠ 0 := fun hq0 ↦ by
    have hpos : 0 < (cQ / (2 * KAinv)) * |ζ| := by positivity
    rw [hq0, norm_zero] at hqhat_ge; linarith
  have hrh : L.HasRankineHugoniot uL uE (W.shockSpeed k uL ζ) :=
    (W.isLaxShock_elemCurve_of_neg k hgnl uL huL ζ hζE hζ_neg).1
  have hexact := leastSquares_rankineHugoniot_exact hrh
    (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) hqhat_ne
  have hmidE : ‖jumpResidualVec L.conserved L.flux uL uE (L.eigenval k uBar)‖ ≤ C3E * |ζ| ^ 3 := by
    have hsplit : jumpResidualVec L.conserved L.flux uL uE (L.eigenval k uBar) =
        jumpResidualVec L.conserved L.flux uL (W.simpleCurve k uL ζ) (L.eigenval k uBar) +
          (L.flux uE - L.flux (W.simpleCurve k uL ζ)) -
          L.eigenval k uBar • (L.conserved uE - L.conserved (W.simpleCurve k uL ζ)) := by
      rw [jumpResidualVec_def, jumpResidualVec_def]; module
    rw [hsplit]
    have hsub := norm_sub_le
      (jumpResidualVec L.conserved L.flux uL (W.simpleCurve k uL ζ) (L.eigenval k uBar) +
        (L.flux uE - L.flux (W.simpleCurve k uL ζ)))
      (L.eigenval k uBar • (L.conserved uE - L.conserved (W.simpleCurve k uL ζ)))
    have h1 := hsub.trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h3 : |L.eigenval k uBar| * ‖L.conserved uE - L.conserved (W.simpleCurve k uL ζ)‖ ≤
        |L.eigenval k uBar| * (LqMap * CE * |ζ| ^ 3) :=
      mul_le_mul_of_nonneg_left hq_diff (abs_nonneg _)
    exact (h1.trans (add_le_add (add_le_add hW_mid hf_diff) h3)).trans_eq
      (by dsimp only [C3E]; ring)
  have hfhatE : ‖fhat - L.eigenval k uBar • qhat‖ ≤ KA * C3E * |ζ| ^ 3 := by
    have heq : fhat - L.eigenval k uBar • qhat =
        (A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
          (jumpResidualVec L.conserved L.flux uL uE (L.eigenval k uBar)) := by
      simp only [fhat, qhat, jumpResidualVec_def, map_sub, map_smul]; rfl
    rw [heq]
    exact ((A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).le_opNorm _).trans
      ((mul_le_mul hA hmidE (norm_nonneg _) hKA0.le).trans_eq (by ring))
  refine ⟨hexact.1, hexact.2, hfhatE, ?_⟩
  have hfeq : fhat = W.shockSpeed k uL ζ • qhat := by
    dsimp only [fhat, qhat]; rw [hrh.2.2, map_smul]
  have hnorm_sm : |W.shockSpeed k uL ζ - L.eigenval k uBar| * ‖qhat‖ ≤ KA * C3E * |ζ| ^ 3 := by
    have heq : (W.shockSpeed k uL ζ - L.eigenval k uBar) • qhat =
        fhat - L.eigenval k uBar • qhat := by rw [hfeq, sub_smul]
    simpa only [← heq, norm_smul, Real.norm_eq_abs] using hfhatE
  have hC3E0 : 0 ≤ C3E := by dsimp only [C3E]; positivity
  have hlow_pos : 0 < (cQ / (2 * KAinv)) * |ζ| := by positivity
  have hqpos : 0 < ‖qhat‖ := norm_pos_iff.mpr hqhat_ne
  have hdiv : |W.shockSpeed k uL ζ - L.eigenval k uBar| ≤
      (KA * C3E * |ζ| ^ 3) / ((cQ / (2 * KAinv)) * |ζ|) :=
    ((le_div_iff₀ hqpos).mpr hnorm_sm).trans
      (div_le_div₀ (by positivity) le_rfl hlow_pos hqhat_ge)
  refine hdiv.trans_eq ?_
  have hsq : |ζ| ^ 2 = ζ ^ 2 := sq_abs ζ
  have hane : |ζ| ≠ 0 := habs_pos.ne'
  have hcqne : cQ ≠ 0 := hcQ0.ne'
  have hkane : KAinv ≠ 0 := hKAinv0.ne'
  rw [← hsq]; field_simp

end LeastSquaresSpeed

end Papers.arxiv_2411_09086
