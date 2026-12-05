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


public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2411_09086.CompositeChain

import all Papers.arxiv_2411_09086.ConservationLaw
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Composite Waves: Least-Squares Speed and Cholesky Weights

Composite least-squares wavespeed and $O(\zeta)$ residual bounds, Cholesky-preconditioned weight
convergence $a_{k'} = \zeta_{k'}^2 / \zeta^2 + O(\zeta)$, and exact instantiation on
`diagonalConservationLaw` from Sections 4.7–4.8 of Manas Bhatnagar and Robin Young,
*Weak\* solutions III: A convergent front tracking scheme* (`arXiv:2411.09086`), formalized on
`EuclideanSpace ℝ (Fin N)` under standard Lean axioms.

## Main declarations

* `compositeStep_midpoint_jumpResidual_bound`, `composite_leastSquares_speed_and_residual`,
  `cholesky_precond_orthonormal`, `composite_cholesky_weights_and_speed`,
  `diagonalWaveCurveFamily`, `composite_cholesky_diagonalConservationLaw`,
  `composite_cholesky_weights_diagonal_apply`.

## Source correspondence

* Least-squares speed & preconditioner (`\label{lem:compspd}`, `\eqref{fqk}`, `\eqref{precond}`):
  `composite_leastSquares_speed_and_residual`, `cholesky_precond_orthonormal`,
  `composite_cholesky_weights_and_speed`, `composite_cholesky_diagonalConservationLaw`,
  `composite_cholesky_weights_diagonal_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_09086

open Set MeasureTheory
open scoped InnerProductSpace

/-! ### Composite Least-Squares Speed and Cholesky Weights -/

section CompositeLeastSquares

variable {N : ℕ}

private lemma sum_abs_cube_le_sqrt_mul_norm_cube {m : ℕ} (ζ : Fin m → ℝ) :
    ∑ j : Fin m, |ζ j| ^ 3 ≤ Real.sqrt m * (Real.sqrt (∑ i : Fin m, (ζ i) ^ 2)) ^ 3 := by
  let ζNorm := Real.sqrt (∑ i : Fin m, (ζ i) ^ 2)
  have hsq : ∀ j, |ζ j| ^ 3 ≤ ζNorm ^ 2 * |ζ j| := fun j ↦ by
    have h1 : |ζ j| ^ 2 ≤ ζNorm ^ 2 := by
      simpa [ζNorm] using pow_le_pow_left₀ (abs_nonneg _) (abs_le_sqrt_sum_sq ζ j) 2
    exact (by ring : |ζ j| ^ 3 = |ζ j| ^ 2 * |ζ j|) ▸ mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  calc ∑ j : Fin m, |ζ j| ^ 3
      ≤ ∑ j : Fin m, ζNorm ^ 2 * |ζ j| := Finset.sum_le_sum fun j _ ↦ hsq j
    _ = ζNorm ^ 2 * ∑ j : Fin m, |ζ j| := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt m * ζNorm ^ 3 :=
        (mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_norm ζ) (sq_nonneg _)).trans_eq (by ring)

private lemma norm_sub_le_of_hasDerivAt_uIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g g' : ℝ → E} {a b C : ℝ} (hd : ∀ τ ∈ uIcc a b, HasDerivAt g (g' τ) τ)
    (hc : ContinuousOn g' (uIcc a b)) (hb : ∀ τ ∈ uIcc a b, ‖g' τ‖ ≤ C) :
    ‖g b - g a‖ ≤ C * |b - a| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ hb τ (uIoc_subset_uIcc hτ)

private lemma contOn_fderiv_conserved_eigenvec {L : ConservationLaw N} (k : Fin N)
    {γ : ℝ → EuclideanSpace ℝ (Fin N)} {I : Set ℝ}
    (hc_γ : ContinuousOn γ I) (hdom : ∀ τ ∈ I, γ τ ∈ L.domain) :
    ContinuousOn (fun τ ↦ fderiv ℝ L.conserved (γ τ) (L.eigenvec k (γ τ))) I :=
  ((L.contDiffOn_conserved.continuousOn_fderiv_of_isOpen L.isOpen_domain
    (by norm_num)).comp hc_γ hdom).clm_apply ((L.contDiffOn_eigenvec k).continuousOn.comp hc_γ hdom)

private lemma simpleCurve_midpoint_mem {L : ConservationLaw N} (W : WaveCurveFamily L) {k : Fin N}
    {u : EuclideanSpace ℝ (Fin N)} {ξ : ℝ} {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ξ / 2) (ξ / 2), W.simpleCurve k u (ξ / 2 + τ) ∈ S) :
    W.simpleCurve k u (ξ / 2) ∈ S := by
  simpa using hS 0 (mem_uIcc.mpr (by
    rcases le_total 0 ξ with h | h <;> [left; right] <;> exact ⟨by linarith, by linarith⟩))

private lemma norm_conserved_simpleCurve_sub_le {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) {ξ : ℝ}
    (hξ : ξ ∈ W.simpleDomain k u) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ξ / 2) (ξ / 2), W.simpleCurve k u (ξ / 2 + τ) ∈ S)
    {Mq : ℝ} (hMq : ∀ v ∈ S, ‖fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤ Mq) :
    ‖L.conserved (W.simpleCurve k u ξ) - L.conserved u‖ ≤ Mq * |ξ| := by
  have hsub0 := W.uIcc_zero_subset_simpleDomain hu hξ
  have hint := norm_sub_le_of_hasDerivAt_uIcc (fun τ hτ ↦ (L.differentiableAt_conserved
    (W.simpleCurve_mem_domain k u hu τ (hsub0 hτ))).hasFDerivAt.comp_hasDerivAt τ
    (W.hasDerivAt_simpleCurve k u hu τ (hsub0 hτ))) (contOn_fderiv_conserved_eigenvec k
      (fun τ hτ ↦ (W.hasDerivAt_simpleCurve k u hu τ (hsub0 hτ)).continuousAt.continuousWithinAt)
      (fun τ hτ ↦ W.simpleCurve_mem_domain k u hu τ (hsub0 hτ)))
    fun τ hτ ↦ hMq _ (simpleCurve_uIcc_zero_mem_of_midpoint W hS hτ)
  dsimp only [Function.comp_apply] at hint; rwa [W.simpleCurve_zero k u hu, sub_zero] at hint

private lemma norm_conserved_simpleCurve_sub_smul_fderiv_le {L : ConservationLaw N}
    (W : WaveCurveFamily L) {k : Fin N} {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain)
    {ξ : ℝ} (hξ : ξ ∈ W.simpleDomain k u) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS : ∀ τ ∈ uIcc (-ξ / 2) (ξ / 2), W.simpleCurve k u (ξ / 2 + τ) ∈ S)
    {uBar : EuclideanSpace ℝ (Fin N)} {Lq D : ℝ} (hLq0 : 0 ≤ Lq)
    (hLq : ∀ v ∈ S, ‖fderiv ℝ L.conserved v (L.eigenvec k v) -
      fderiv ℝ L.conserved uBar (L.eigenvec k uBar)‖ ≤ Lq * ‖v - uBar‖)
    (hD : ∀ τ ∈ uIcc 0 ξ, ‖W.simpleCurve k u τ - uBar‖ ≤ D) :
    ‖(L.conserved (W.simpleCurve k u ξ) - L.conserved u) -
      ξ • fderiv ℝ L.conserved uBar (L.eigenvec k uBar)‖ ≤ Lq * D * |ξ| := by
  let V0 := fderiv ℝ L.conserved uBar (L.eigenvec k uBar)
  have hsub0 := W.uIcc_zero_subset_simpleDomain hu hξ
  have hd : ∀ τ ∈ uIcc 0 ξ, HasDerivAt (fun τ ↦ L.conserved (W.simpleCurve k u τ) - τ • V0)
      (fderiv ℝ L.conserved (W.simpleCurve k u τ) (L.eigenvec k (W.simpleCurve k u τ)) - V0) τ :=
    fun τ hτ ↦ ((L.differentiableAt_conserved
      (W.simpleCurve_mem_domain k u hu τ (hsub0 hτ))).hasFDerivAt.comp_hasDerivAt τ
      (W.hasDerivAt_simpleCurve k u hu τ (hsub0 hτ))).sub
      (by simpa using (hasDerivAt_id τ).smul_const V0)
  have hc := (contOn_fderiv_conserved_eigenvec k
    (fun τ hτ ↦ (W.hasDerivAt_simpleCurve k u hu τ (hsub0 hτ)).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ W.simpleCurve_mem_domain k u hu τ (hsub0 hτ))).sub (continuousOn_const (c := V0))
  rw [show (L.conserved (W.simpleCurve k u ξ) - L.conserved u) - ξ • V0 = (L.conserved
      (W.simpleCurve k u ξ) - ξ • V0) - (L.conserved (W.simpleCurve k u 0) - (0 : ℝ) • V0) by
      rw [W.simpleCurve_zero k u hu, zero_smul, sub_zero]; module]
  exact (norm_sub_le_of_hasDerivAt_uIcc hd hc fun τ hτ ↦
    (hLq _ (simpleCurve_uIcc_zero_mem_of_midpoint W hS hτ)).trans
      (mul_le_mul_of_nonneg_left (hD τ hτ) hLq0)).trans_eq (by rw [sub_zero])

/-- Individual-step cubic midpoint jump-residual and conserved-jump bounds for a step along
either `simpleCurve` or `elemCurve`. -/
theorem compositeStep_midpoint_jumpResidual_bound {L : ConservationLaw N} (W : WaveCurveFamily L)
    (isSimple : Bool) {k : Fin N} {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain) {ξ : ℝ}
    (hξ_simple : ξ ∈ W.simpleDomain k u) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS_sub : S ⊆ L.domain) (hS_conv : Convex ℝ S)
    (hS_simple : ∀ τ ∈ uIcc (-ξ / 2) (ξ / 2), W.simpleCurve k u (ξ / 2 + τ) ∈ S)
    (hS_elem : isSimple = false → W.elemCurve k u ξ ∈ S)
    {Mr Mq Mnl Lnl Lq Mlam CE LqMap LfMap : ℝ}
    (hMr0 : 0 ≤ Mr) (hMq0 : 0 ≤ Mq) (hMnl0 : 0 ≤ Mnl) (hLnl0 : 0 ≤ Lnl) (hLq0 : 0 ≤ Lq)
    (hMlam0 : 0 ≤ Mlam) (hCE0 : 0 ≤ CE) (hLqMap0 : 0 ≤ LqMap) (hLfMap0 : 0 ≤ LfMap)
    (hMr : ∀ v ∈ S, ‖L.eigenvec k v‖ ≤ Mr)
    (hMq : ∀ v ∈ S, ‖fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤ Mq)
    (hMnl : ∀ v ∈ S, |L.charNonlinearity k v| ≤ Mnl)
    (hLnl : ∀ v ∈ S, ∀ w ∈ S, |L.charNonlinearity k v - L.charNonlinearity k w| ≤ Lnl * ‖v - w‖)
    (hLq : ∀ v ∈ S, ∀ w ∈ S,
      ‖fderiv ℝ L.conserved v (L.eigenvec k v) - fderiv ℝ L.conserved w (L.eigenvec k w)‖ ≤
        Lq * ‖v - w‖)
    (hMlam : ∀ v ∈ S, |L.eigenval k v| ≤ Mlam)
    (hDq_op : ∀ v ∈ S, ‖fderiv ℝ L.conserved v‖ ≤ LqMap)
    (hDf_op : ∀ v ∈ S, ‖fderiv ℝ L.flux v‖ ≤ LfMap)
    (hEW : isSimple = false → ‖W.elemCurve k u ξ - W.simpleCurve k u ξ‖ ≤ CE * |ξ| ^ 3) :
    let uStep := compositeStep W isSimple k u ξ; let uBar := W.simpleCurve k u (ξ / 2)
    let C3 := Mr * (Lnl * Mq + Mnl * Lq) / 4 + (LfMap + Mlam * LqMap) * CE
    ‖jumpResidualVec L.conserved L.flux u uStep (L.eigenval k uBar)‖ ≤ C3 * |ξ| ^ 3 ∧
    ‖L.conserved uStep - L.conserved u‖ ≤ (Mq + LqMap * CE * |ξ| ^ 2) * |ξ| ∧
    ‖L.flux uStep - L.flux u‖ ≤ LfMap * (Mr + CE * |ξ| ^ 2) * |ξ| := by
  intro uStep uBar C3
  have hmid := (simpleWave_midpoint_jumpResidual_bound W hu hξ_simple hS_simple hMr0 hMq0 hMnl0
    hLnl0 hLq0 hMr hMq hMnl hLnl hLq).1
  have hqW := norm_conserved_simpleCurve_sub_le W hu hξ_simple hS_simple hMq
  have hS_W := simpleCurve_uIcc_zero_mem_of_midpoint W hS_simple right_mem_uIcc
  have hS_u : u ∈ S := by simpa [W.simpleCurve_zero k u hu] using
    simpleCurve_uIcc_zero_mem_of_midpoint W hS_simple left_mem_uIcc
  have hS_mid : uBar ∈ S := simpleCurve_midpoint_mem W hS_simple
  have hq_lip : ∀ x ∈ S, ∀ y ∈ S, ‖L.conserved y - L.conserved x‖ ≤ LqMap * ‖y - x‖ :=
    fun x hx y hy ↦ hS_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun v hv ↦ L.differentiableAt_conserved (hS_sub hv)) hDq_op hx hy
  have hf_lip : ∀ x ∈ S, ∀ y ∈ S, ‖L.flux y - L.flux x‖ ≤ LfMap * ‖y - x‖ :=
    fun x hx y hy ↦ hS_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun v hv ↦ L.differentiableAt_flux (hS_sub hv)) hDf_op hx hy
  have hS_step : uStep ∈ S := by
    cases isSimple
    · simp only [uStep, compositeStep_false]; exact hS_elem rfl
    · simp only [uStep, compositeStep_true]; exact hS_W
  have hf_bd : ‖L.flux uStep - L.flux u‖ ≤ LfMap * (Mr + CE * |ξ| ^ 2) * |ξ| := (hf_lip u hS_u
    uStep hS_step).trans ((mul_le_mul_of_nonneg_left (norm_compositeStep_sub_le W isSimple hu
      hξ_simple hS_simple hCE0 hMr hEW) hLfMap0).trans_eq (by ring))
  cases isSimple
  · simp only [uStep, compositeStep_false] at hf_bd ⊢
    have hq_diff : ‖L.conserved (W.elemCurve k u ξ) - L.conserved (W.simpleCurve k u ξ)‖ ≤
        LqMap * CE * |ξ| ^ 3 := (hq_lip _ hS_W _ (hS_elem rfl)).trans
      ((mul_le_mul_of_nonneg_left (hEW rfl) hLqMap0).trans_eq (by ring))
    have hf_diff : ‖L.flux (W.elemCurve k u ξ) - L.flux (W.simpleCurve k u ξ)‖ ≤
        LfMap * CE * |ξ| ^ 3 := (hf_lip _ hS_W _ (hS_elem rfl)).trans
      ((mul_le_mul_of_nonneg_left (hEW rfl) hLfMap0).trans_eq (by ring))
    have h2 : ‖L.eigenval k uBar • (L.conserved (W.elemCurve k u ξ) -
        L.conserved (W.simpleCurve k u ξ))‖ ≤ Mlam * (LqMap * CE * |ξ| ^ 3) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hMlam uBar hS_mid) hq_diff (norm_nonneg _) hMlam0
    have hres_diff := ((norm_sub_le _ _).trans (add_le_add hf_diff h2)).trans_eq (by ring :
      LfMap * CE * |ξ| ^ 3 + Mlam * (LqMap * CE * |ξ| ^ 3) = (LfMap + Mlam * LqMap) * CE * |ξ| ^ 3)
    have hres : ‖jumpResidualVec L.conserved L.flux u (W.elemCurve k u ξ) (L.eigenval k uBar)‖ ≤
        C3 * |ξ| ^ 3 := by
      rw [show jumpResidualVec L.conserved L.flux u (W.elemCurve k u ξ) (L.eigenval k uBar) =
          jumpResidualVec L.conserved L.flux u (W.simpleCurve k u ξ) (L.eigenval k uBar) +
            ((L.flux (W.elemCurve k u ξ) - L.flux (W.simpleCurve k u ξ)) -
              L.eigenval k uBar • (L.conserved (W.elemCurve k u ξ) -
                L.conserved (W.simpleCurve k u ξ))) by
          rw [jumpResidualVec_def, jumpResidualVec_def]; module]
      exact (norm_add_le _ _).trans ((add_le_add hmid hres_diff).trans_eq (by dsimp [C3]; ring))
    have hq_bd : ‖L.conserved (W.elemCurve k u ξ) - L.conserved u‖ ≤
        (Mq + LqMap * CE * |ξ| ^ 2) * |ξ| := by
      rw [← sub_add_sub_cancel _ (L.conserved (W.simpleCurve k u ξ)) _]
      exact ((norm_add_le _ _).trans (add_le_add hq_diff hqW)).trans_eq (by ring)
    exact ⟨hres, hq_bd, hf_bd⟩
  · simp only [uStep, compositeStep_true] at hf_bd ⊢
    exact ⟨hmid.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (pow_nonneg (abs_nonneg _) 3)),
      hqW.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)), hf_bd⟩

/-- **Composite least-squares speed and $O(\zeta)$ residual bound**: under compact bounds on a
convex domain $S \subseteq \mathcal{U}$, non-degeneracy $c_q \zeta \le \lVert \hat{[q]} \rVert$,
and any reference state $\bar{u} \in S$ within $O(\zeta)$ of every step midpoint, the
least-squares speed is an affine combination $s_* = \sum_j \lambda_{k_j}(\bar{u}) a_j + O(\zeta)$
with $\sum_j a_j = 1$ and $\lVert R_* \rVert \le C_r \zeta$. -/
theorem composite_leastSquares_speed_and_residual {L : ConservationLaw N} (W : WaveCurveFamily L)
    {m : ℕ} (isSimple : Fin m → Bool) (fam : Fin m → Fin N) {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζ : Fin m → ℝ}
    (hζ_dom : ∀ j : Fin m, ζ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam uL ζ j.castSucc))
    (hζ_simple : ∀ j : Fin m, ζ j ∈ W.simpleDomain (fam j)
      (compositeChain W isSimple fam uL ζ j.castSucc))
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS_sub : S ⊆ L.domain) (hS_conv : Convex ℝ S)
    (hS_simple : ∀ j : Fin m, ∀ τ ∈ uIcc (-ζ j / 2) (ζ j / 2),
      W.simpleCurve (fam j) (compositeChain W isSimple fam uL ζ j.castSucc) (ζ j / 2 + τ) ∈ S)
    (hS_elem : ∀ j : Fin m, isSimple j = false →
      W.elemCurve (fam j) (compositeChain W isSimple fam uL ζ j.castSucc) (ζ j) ∈ S)
    {uBar : EuclideanSpace ℝ (Fin N)} (huBar : uBar ∈ S)
    {Mr Mq Mnl Lnl Lq Llam Mlam CE LqMap LfMap KA cq Cu : ℝ}
    (hMr0 : 0 ≤ Mr) (hMq0 : 0 ≤ Mq) (hMnl0 : 0 ≤ Mnl) (hLnl0 : 0 ≤ Lnl) (hLq0 : 0 ≤ Lq)
    (hLlam0 : 0 ≤ Llam) (hMlam0 : 0 ≤ Mlam) (hCE0 : 0 ≤ CE) (hLqMap0 : 0 ≤ LqMap)
    (hLfMap0 : 0 ≤ LfMap) (hKA0 : 0 ≤ KA) (hcq0 : 0 < cq) (hCu0 : 0 ≤ Cu)
    (hMr : ∀ k, ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hMq : ∀ k, ∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq)
    (hMnl : ∀ k, ∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl)
    (hLnl : ∀ k, ∀ u ∈ S, ∀ v ∈ S,
      |L.charNonlinearity k u - L.charNonlinearity k v| ≤ Lnl * ‖u - v‖)
    (hLq : ∀ k, ∀ u ∈ S, ∀ v ∈ S,
      ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
        Lq * ‖u - v‖)
    (hLlam : ∀ k, ∀ u ∈ S, ∀ v ∈ S, |L.eigenval k u - L.eigenval k v| ≤ Llam * ‖u - v‖)
    (hMlam : ∀ k, ∀ u ∈ S, |L.eigenval k u| ≤ Mlam)
    (hDq_op : ∀ u ∈ S, ‖fderiv ℝ L.conserved u‖ ≤ LqMap)
    (hDf_op : ∀ u ∈ S, ‖fderiv ℝ L.flux u‖ ≤ LfMap)
    (hEW : ∀ j : Fin m, isSimple j = false →
      ‖W.elemCurve (fam j) (compositeChain W isSimple fam uL ζ j.castSucc) (ζ j) -
        W.simpleCurve (fam j) (compositeChain W isSimple fam uL ζ j.castSucc) (ζ j)‖ ≤
        CE * |ζ j| ^ 3)
    (hζNorm_pos : 0 < Real.sqrt (∑ j : Fin m, (ζ j) ^ 2))
    (hζNorm_le : Real.sqrt (∑ j : Fin m, (ζ j) ^ 2) ≤ 1)
    (A : Fin m → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hA : ∀ j : Fin m, ‖A j‖ ≤ KA)
    (hqhat_ge : cq * Real.sqrt (∑ j : Fin m, (ζ j) ^ 2) ≤
      ‖∑ j : Fin m, A j (L.conserved (compositeChain W isSimple fam uL ζ j.succ) -
        L.conserved (compositeChain W isSimple fam uL ζ j.castSucc))‖)
    (huBar_dist : ∀ j : Fin m,
      ‖W.simpleCurve (fam j) (compositeChain W isSimple fam uL ζ j.castSucc) (ζ j / 2) - uBar‖ ≤
        Cu * Real.sqrt (∑ i : Fin m, (ζ i) ^ 2)) :
    let uChain := compositeChain W isSimple fam uL ζ
    let qhatStep (j : Fin m) :=
      A j (L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc))
    let fhatStep (j : Fin m) :=
      A j (L.flux (uChain j.succ) - L.flux (uChain j.castSucc))
    let qhat := ∑ j : Fin m, qhatStep j
    let fhat := ∑ j : Fin m, fhatStep j
    let ζNorm := Real.sqrt (∑ j : Fin m, (ζ j) ^ 2)
    let a (j : Fin m) : ℝ := ⟪qhat, qhatStep j⟫_ℝ / ‖qhat‖ ^ 2
    let C3 := Mr * (Lnl * Mq + Mnl * Lq) / 4 + (LfMap + Mlam * LqMap) * CE
    let MqTot := Mq + LqMap * CE
    let Cs := KA * Real.sqrt m * (C3 + Llam * Cu * MqTot) / cq
    let Cr := KA * Real.sqrt m * LfMap * (Mr + CE)
    ∑ j : Fin m, a j = 1 ∧
    |leastSquaresSpeedVec qhat fhat - ∑ j : Fin m, L.eigenval (fam j) uBar * a j| ≤ Cs * ζNorm ∧
    ‖orthProjComplement qhat fhat‖ ≤ Cr * ζNorm := by
  intro uChain qhatStep fhatStep qhat fhat ζNorm a C3 MqTot Cs Cr
  have hC30 : 0 ≤ C3 := by dsimp [C3]; positivity
  have hqhat_pos : 0 < ‖qhat‖ := lt_of_lt_of_le (mul_pos hcq0 hζNorm_pos) hqhat_ge
  have hsum_a : ∑ j : Fin m, a j = 1 := by
    rw [← Finset.sum_div, ← inner_sum, real_inner_self_eq_norm_sq]
    exact div_self (pow_ne_zero 2 hqhat_pos.ne')
  have hstep_bds : ∀ j : Fin m, ‖fhatStep j - L.eigenval (fam j) uBar • qhatStep j‖ ≤
        KA * (C3 * |ζ j| ^ 3 + Llam * Cu * MqTot * ζNorm * |ζ j|) ∧
      ‖fhatStep j‖ ≤ KA * LfMap * (Mr + CE) * |ζ j| := fun j ↦ by
    have huj := compositeChain_mem_domain W isSimple fam huL hζ_dom j.castSucc
    have hsb := compositeStep_midpoint_jumpResidual_bound W (isSimple j) huj (hζ_simple j)
      hS_sub hS_conv (hS_simple j) (hS_elem j) hMr0 hMq0 hMnl0 hLnl0 hLq0 hMlam0 hCE0
      hLqMap0 hLfMap0 (hMr (fam j)) (hMq (fam j)) (hMnl (fam j)) (hLnl (fam j)) (hLq (fam j))
      (hMlam (fam j)) hDq_op hDf_op (hEW j)
    have hstep_eq := compositeChain_succ W isSimple fam uL ζ j
    have hζj_sq : |ζ j| ^ 2 ≤ 1 := by
      have h1 := (abs_le_sqrt_sum_sq ζ j).trans hζNorm_le; nlinarith [abs_nonneg (ζ j)]
    have hq_le : ‖L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc)‖ ≤
        MqTot * |ζ j| := by
      have h := hsb.2.1; rw [← hstep_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_of_le_one_right (mul_nonneg hLqMap0 hCE0) hζj_sq) Mq)
        (abs_nonneg _))
    have hf_le : ‖L.flux (uChain j.succ) - L.flux (uChain j.castSucc)‖ ≤
        LfMap * (Mr + CE) * |ζ j| := by
      have h := hsb.2.2; rw [← hstep_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_of_le_one_right hCE0 hζj_sq) Mr) hLfMap0) (abs_nonneg _))
    have hlam_diff : |L.eigenval (fam j) (W.simpleCurve (fam j) (uChain j.castSucc) (ζ j / 2)) -
        L.eigenval (fam j) uBar| ≤ Llam * Cu * ζNorm :=
      (hLlam (fam j) _ (simpleCurve_midpoint_mem W (hS_simple j)) _ huBar).trans
        ((mul_le_mul_of_nonneg_left (huBar_dist j) hLlam0).trans_eq (by ring))
    have hres_unp : ‖(L.flux (uChain j.succ) - L.flux (uChain j.castSucc)) -
        L.eigenval (fam j) uBar • (L.conserved (uChain j.succ) -
          L.conserved (uChain j.castSucc))‖ ≤
        C3 * |ζ j| ^ 3 + Llam * Cu * MqTot * ζNorm * |ζ j| := by
      rw [show (L.flux (uChain j.succ) - L.flux (uChain j.castSucc)) - L.eigenval (fam j) uBar •
            (L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc)) =
          jumpResidualVec L.conserved L.flux (uChain j.castSucc) (uChain j.succ)
            (L.eigenval (fam j) (W.simpleCurve (fam j) (uChain j.castSucc) (ζ j / 2))) +
          (L.eigenval (fam j) (W.simpleCurve (fam j) (uChain j.castSucc) (ζ j / 2)) -
            L.eigenval (fam j) uBar) • (L.conserved (uChain j.succ) -
              L.conserved (uChain j.castSucc)) by rw [jumpResidualVec_def]; module]
      have hres1 := hsb.1; rw [← hstep_eq] at hres1
      refine (norm_add_le _ _).trans (add_le_add hres1 ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hlam_diff hq_le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    refine ⟨?_, ((A j).le_opNorm _).trans
      ((mul_le_mul (hA j) hf_le (norm_nonneg _) hKA0).trans_eq (by ring))⟩
    rw [show fhatStep j - L.eigenval (fam j) uBar • qhatStep j = A j ((L.flux (uChain j.succ) -
      L.flux (uChain j.castSucc)) - L.eigenval (fam j) uBar • (L.conserved (uChain j.succ) -
      L.conserved (uChain j.castSucc))) by simp only [fhatStep, qhatStep, map_sub, map_smul]]
    exact ((A j).le_opNorm _).trans (mul_le_mul (hA j) hres_unp (norm_nonneg _) hKA0)
  let errVec := ∑ j : Fin m, (fhatStep j - L.eigenval (fam j) uBar • qhatStep j)
  have herr_norm : ‖errVec‖ ≤ KA * Real.sqrt m * (C3 + Llam * Cu * MqTot) * ζNorm ^ 2 := by
    have hcube : ∑ j : Fin m, |ζ j| ^ 3 ≤ Real.sqrt m * ζNorm ^ 2 := by
      have hm0 : 0 ≤ Real.sqrt m * ζNorm ^ 2 := by positivity
      exact (sum_abs_cube_le_sqrt_mul_norm_cube ζ).trans (by rw [pow_succ _ 2]; nlinarith)
    calc ‖errVec‖
        ≤ ∑ j : Fin m, KA * (C3 * |ζ j| ^ 3 + Llam * Cu * MqTot * ζNorm * |ζ j|) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (hstep_bds j).1)
      _ = KA * C3 * ∑ j : Fin m, |ζ j| ^ 3 +
            KA * (Llam * Cu * MqTot * ζNorm) * ∑ j : Fin m, |ζ j| := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.mul_sum]
      _ ≤ KA * C3 * (Real.sqrt m * ζNorm ^ 2) +
            KA * (Llam * Cu * MqTot * ζNorm) * (Real.sqrt m * ζNorm) :=
          add_le_add (mul_le_mul_of_nonneg_left hcube (mul_nonneg hKA0 hC30))
            (mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_norm ζ) (by positivity))
      _ = KA * Real.sqrt m * (C3 + Llam * Cu * MqTot) * ζNorm ^ 2 := by ring
  have hspd : |leastSquaresSpeedVec qhat fhat - ∑ j : Fin m, L.eigenval (fam j) uBar * a j| ≤
      Cs * ζNorm := by
    have hdiff : leastSquaresSpeedVec qhat fhat - ∑ j : Fin m, L.eigenval (fam j) uBar * a j =
        ⟪qhat, errVec⟫_ℝ / ‖qhat‖ ^ 2 := by
      rw [leastSquaresSpeedVec_def, inner_sum, show ∑ j : Fin m, L.eigenval (fam j) uBar * a j =
          (∑ j : Fin m, ⟪qhat, L.eigenval (fam j) uBar • qhatStep j⟫_ℝ) / ‖qhat‖ ^ 2 from by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [a]; rw [real_inner_smul_right]; ring]
      rw [← sub_div, ← Finset.sum_sub_distrib, inner_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ (inner_sub_right _ _ _).symm
    have hcs : |⟪qhat, errVec⟫_ℝ| / ‖qhat‖ ^ 2 ≤ ‖errVec‖ / ‖qhat‖ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hqhat_pos) hqhat_pos]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hqhat_pos.le).trans_eq
        (by ring)
    rw [hdiff, abs_div, abs_of_pos (sq_pos_of_pos hqhat_pos)]
    refine (hcs.trans (div_le_div₀ (by positivity) herr_norm
      (mul_pos hcq0 hζNorm_pos) hqhat_ge)).trans_eq ?_
    have hζne : ζNorm ≠ 0 := hζNorm_pos.ne'; have hcqne : cq ≠ 0 := hcq0.ne'
    dsimp only [Cs, ζNorm]; field_simp
  have hres : ‖orthProjComplement qhat fhat‖ ≤ Cr * ζNorm := by
    have hmin := (leastSquaresSpeedVec_unique_min (norm_pos_iff.mp hqhat_pos) fhat 0).1
    rw [zero_smul, sub_zero] at hmin
    calc ‖orthProjComplement qhat fhat‖
        ≤ ∑ j : Fin m, ‖fhatStep j‖ := hmin.trans (norm_sum_le _ _)
      _ ≤ KA * LfMap * (Mr + CE) * ∑ j : Fin m, |ζ j| := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ (hstep_bds j).2
      _ ≤ Cr * ζNorm := (mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_norm ζ)
          (by positivity)).trans_eq (by dsimp only [Cr]; ring)
  exact ⟨hsum_a, hspd, hres⟩

/-- Orthonormality of the Cholesky-preconditioned generalized eigenframe
$A (Dq(u) r_k(u)) = B r_k(u)$ for $A = (B^{-1})^\dagger$ whenever $B^\dagger B = Dq(u)$. -/
theorem cholesky_precond_orthonormal {L : ConservationLaw N}
    (hortho : L.HasDqOrthonormalEigenframe) {u : EuclideanSpace ℝ (Fin N)} (hu : u ∈ L.domain)
    {B : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)}
    (hB : (B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint ∘L
      (B : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) = fderiv ℝ L.conserved u) :
    let A : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      ((B.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint)
    (∀ v, A (fderiv ℝ L.conserved u v) = B v) ∧
    (∀ v, (A.adjoint ∘L A) (fderiv ℝ L.conserved u v) = v) ∧
    Orthonormal ℝ (fun k : Fin N ↦ A (fderiv ℝ L.conserved u (L.eigenvec k u))) := by
  intro A
  let B0 : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := B
  have hAB : ∀ v : EuclideanSpace ℝ (Fin N), A (fderiv ℝ L.conserved u v) = B v := fun v ↦ by
    have hcomp : A ∘L B0.adjoint = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
      dsimp only [A, B0]
      rw [← ContinuousLinearMap.adjoint_comp,
        show B0 ∘L (B.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) by ext1 x; simp [B0],
        ContinuousLinearMap.adjoint_id]
    calc A (fderiv ℝ L.conserved u v) = (A ∘L B0.adjoint) (B0 v) := by rw [← hB]; rfl
      _ = B v := by rw [hcomp, ContinuousLinearMap.id_apply]; rfl
  refine ⟨hAB, fun v ↦ ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_apply, hAB v]
    dsimp only [A]; rw [ContinuousLinearMap.adjoint_adjoint]; exact B.symm_apply_apply v
  · rw [show (fun k : Fin N ↦ A (fderiv ℝ L.conserved u (L.eigenvec k u))) =
        fun k : Fin N ↦ B0 (L.eigenvec k u) from funext fun k ↦ hAB (L.eigenvec k u)]
    exact @ConservationLaw.orthonormal_cholesky_eigenvec N L hortho u hu B0 hB

private lemma compositeStep_conserved_sub_smul_fderiv_le {L : ConservationLaw N}
    (W : WaveCurveFamily L) (isSimple : Bool) {k : Fin N} {u : EuclideanSpace ℝ (Fin N)}
    (hu : u ∈ L.domain) {ξ ζNorm : ℝ} (hξ_simple : ξ ∈ W.simpleDomain k u)
    (hξ_le : |ξ| ≤ ζNorm) (hζNorm_le : ζNorm ≤ 1) {S : Set (EuclideanSpace ℝ (Fin N))}
    (hS_sub : S ⊆ L.domain) (hS_conv : Convex ℝ S)
    (hS_simple : ∀ τ ∈ uIcc (-ξ / 2) (ξ / 2), W.simpleCurve k u (ξ / 2 + τ) ∈ S)
    (hS_elem : isSimple = false → W.elemCurve k u ξ ∈ S)
    {uBar : EuclideanSpace ℝ (Fin N)} (huBar : uBar ∈ S) {Mr Lq CE LqMap Cu : ℝ}
    (hMr0 : 0 ≤ Mr) (hLq0 : 0 ≤ Lq) (hCE0 : 0 ≤ CE) (hLqMap0 : 0 ≤ LqMap)
    (hMr : ∀ v ∈ S, ‖L.eigenvec k v‖ ≤ Mr) (hLq : ∀ v ∈ S, ∀ w ∈ S,
      ‖fderiv ℝ L.conserved v (L.eigenvec k v) - fderiv ℝ L.conserved w (L.eigenvec k w)‖ ≤
        Lq * ‖v - w‖)
    (hDq_op : ∀ v ∈ S, ‖fderiv ℝ L.conserved v‖ ≤ LqMap)
    (hEW : isSimple = false → ‖W.elemCurve k u ξ - W.simpleCurve k u ξ‖ ≤ CE * |ξ| ^ 3)
    (hmid_dist : ‖W.simpleCurve k u (ξ / 2) - uBar‖ ≤ Cu * ζNorm) :
    ‖(L.conserved (compositeStep W isSimple k u ξ) - L.conserved u) -
      ξ • fderiv ℝ L.conserved uBar (L.eigenvec k uBar)‖ ≤
      (Lq * (Mr / 2 + Cu) + LqMap * CE) * ζNorm * |ξ| := by
  have hD : ∀ τ ∈ uIcc 0 ξ, ‖W.simpleCurve k u τ - uBar‖ ≤ (Mr / 2 + Cu) * ζNorm := fun τ hτ ↦ by
    rw [← sub_add_sub_cancel _ (W.simpleCurve k u (ξ / 2)) _]
    have h1 := norm_simpleCurve_sub_mid_le W hu hξ_simple hS_simple hMr0 hMr hτ
    have h2 : Mr * (|ξ| / 2) ≤ Mr * (ζNorm / 2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hξ_le (by norm_num)) hMr0
    exact ((norm_add_le _ _).trans (add_le_add h1 hmid_dist)).trans (by linarith)
  have hW_lin : ‖(L.conserved (W.simpleCurve k u ξ) - L.conserved u) -
      ξ • fderiv ℝ L.conserved uBar (L.eigenvec k uBar)‖ ≤ Lq * (Mr / 2 + Cu) * ζNorm * |ξ| :=
    (norm_conserved_simpleCurve_sub_smul_fderiv_le W hu hξ_simple hS_simple hLq0
      (fun v hv ↦ hLq v hv uBar huBar) hD).trans_eq (by ring)
  cases isSimple
  · simp only [compositeStep_false]
    have hS_W := simpleCurve_uIcc_zero_mem_of_midpoint W hS_simple right_mem_uIcc
    have hq_lip : ‖L.conserved (W.elemCurve k u ξ) - L.conserved (W.simpleCurve k u ξ)‖ ≤
        LqMap * CE * |ξ| ^ 3 :=
      (hS_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ L.differentiableAt_conserved (hS_sub hw)) hDq_op hS_W
        (hS_elem rfl)).trans ((mul_le_mul_of_nonneg_left (hEW rfl) hLqMap0).trans_eq (by ring))
    have hsq : |ξ| ^ 2 ≤ ζNorm := by
      have := hξ_le.trans hζNorm_le; nlinarith [abs_nonneg ξ]
    have h1 : |ξ| ^ 3 ≤ ζNorm * |ξ| :=
      (mul_le_mul_of_nonneg_right hsq (abs_nonneg _)).trans_eq' (by ring)
    have hcube : ‖L.conserved (W.elemCurve k u ξ) - L.conserved (W.simpleCurve k u ξ)‖ ≤
        LqMap * CE * ζNorm * |ξ| :=
      hq_lip.trans ((mul_le_mul_of_nonneg_left h1 (mul_nonneg hLqMap0 hCE0)).trans_eq (by ring))
    rw [show (L.conserved (W.elemCurve k u ξ) - L.conserved u) -
        ξ • fderiv ℝ L.conserved uBar (L.eigenvec k uBar) =
      (L.conserved (W.elemCurve k u ξ) - L.conserved (W.simpleCurve k u ξ)) +
        ((L.conserved (W.simpleCurve k u ξ) - L.conserved u) -
          ξ • fderiv ℝ L.conserved uBar (L.eigenvec k uBar)) by module]
    exact ((norm_add_le _ _).trans (add_le_add hcube hW_lin)).trans_eq (by ring)
  · simp only [compositeStep_true]
    have hnn : 0 ≤ LqMap * CE * ζNorm * |ξ| :=
      mul_nonneg (mul_nonneg (mul_nonneg hLqMap0 hCE0) ((abs_nonneg ξ).trans hξ_le)) (abs_nonneg _)
    exact hW_lin.trans (by linarith)

private lemma cholesky_ip_of_step_err {N m : ℕ} (ζ : Fin m → ℝ)
    (qhatStep v e : Fin m → EuclideanSpace ℝ (Fin N)) {Ce : ℝ} (hCe0 : 0 ≤ Ce)
    (hζNorm_le : Real.sqrt (∑ j : Fin m, (ζ j) ^ 2) ≤ 1)
    (hv_norm : ∀ j : Fin m, ‖v j‖ = 1)
    (hv_ip : ∀ i j : Fin m, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0)
    (he_eq : ∀ j : Fin m, e j = qhatStep j - ζ j • v j)
    (he_bd : ∀ j : Fin m, ‖e j‖ ≤ Ce * (Real.sqrt (∑ i : Fin m, (ζ i) ^ 2)) ^ 2) (i j : Fin m) :
    let ζNorm := Real.sqrt (∑ k : Fin m, (ζ k) ^ 2)
    |⟪qhatStep i, qhatStep j⟫_ℝ - (if i = j then (ζ i) ^ 2 else 0)| ≤
      (2 * Ce + Ce ^ 2) * ζNorm ^ 3 := by
  intro ζNorm
  have hζ0 : 0 ≤ ζNorm := Real.sqrt_nonneg _
  have hdecomp : ⟪qhatStep i, qhatStep j⟫_ℝ - (if i = j then (ζ i) ^ 2 else 0) =
      ⟪e i, ζ j • v j⟫_ℝ + ⟪ζ i • v i, e j⟫_ℝ + ⟪e i, e j⟫_ℝ := by
    have hqi : qhatStep i = ζ i • v i + e i := by rw [he_eq i]; module
    have hqj : qhatStep j = ζ j • v j + e j := by rw [he_eq j]; module
    have hmain : ⟪ζ i • v i, ζ j • v j⟫_ℝ = if i = j then (ζ i) ^ 2 else 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hv_ip i j]
      split_ifs with hij <;> [subst hij; skip] <;> ring
    rw [hqi, hqj, inner_add_left, inner_add_right, inner_add_right, hmain]; ring
  have h1 : |⟪e i, ζ j • v j⟫_ℝ| ≤ Ce * ζNorm ^ 3 := by
    have hcs := abs_real_inner_le_norm (e i) (ζ j • v j)
    rw [norm_smul, Real.norm_eq_abs, hv_norm j, mul_one] at hcs
    exact hcs.trans ((mul_le_mul (he_bd i) (abs_le_sqrt_sum_sq ζ j) (abs_nonneg _)
      (by positivity)).trans_eq (by ring))
  have h2 : |⟪ζ i • v i, e j⟫_ℝ| ≤ Ce * ζNorm ^ 3 := by
    have hcs := abs_real_inner_le_norm (ζ i • v i) (e j)
    rw [norm_smul, Real.norm_eq_abs, hv_norm i, mul_one] at hcs
    exact hcs.trans ((mul_le_mul (abs_le_sqrt_sum_sq ζ i) (he_bd j) (norm_nonneg _) hζ0).trans_eq
      (by ring))
  have h3 : |⟪e i, e j⟫_ℝ| ≤ Ce ^ 2 * ζNorm ^ 3 := by
    have hmul : ‖e i‖ * ‖e j‖ ≤ Ce ^ 2 * ζNorm ^ 3 * ζNorm :=
      (mul_le_mul (he_bd i) (he_bd j) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact ((abs_real_inner_le_norm _ _).trans hmul).trans
      ((mul_le_mul_of_nonneg_left hζNorm_le (by positivity)).trans_eq (mul_one _))
  rw [hdecomp]
  exact (((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add h1 h2) h3)).trans_eq (by ring)

private lemma cholesky_qhat_norm_ge_of_ip {N m : ℕ} (ζ : Fin m → ℝ)
    (qhatStep : Fin m → EuclideanSpace ℝ (Fin N)) {Cip : ℝ}
    (hζNorm_pos : 0 < Real.sqrt (∑ j : Fin m, (ζ j) ^ 2))
    (hsmall : (m : ℝ) ^ 2 * Cip * Real.sqrt (∑ j : Fin m, (ζ j) ^ 2) ≤ 2⁻¹)
    (hip : ∀ i j : Fin m, |⟪qhatStep i, qhatStep j⟫_ℝ - (if i = j then (ζ i) ^ 2 else 0)| ≤
      Cip * (Real.sqrt (∑ k : Fin m, (ζ k) ^ 2)) ^ 3) :
    let qhat := ∑ j : Fin m, qhatStep j; let ζNorm := Real.sqrt (∑ j : Fin m, (ζ j) ^ 2)
    (∀ j : Fin m, |⟪qhat, qhatStep j⟫_ℝ - (ζ j) ^ 2| ≤ (m : ℝ) * Cip * ζNorm ^ 3) ∧
    |‖qhat‖ ^ 2 - ζNorm ^ 2| ≤ (m : ℝ) ^ 2 * Cip * ζNorm ^ 3 ∧
    2⁻¹ * ζNorm ^ 2 ≤ ‖qhat‖ ^ 2 ∧ (2⁻¹ : ℝ) * ζNorm ≤ ‖qhat‖ := by
  intro qhat ζNorm
  have hcol_ip : ∀ j : Fin m, |⟪qhat, qhatStep j⟫_ℝ - (ζ j) ^ 2| ≤ (m : ℝ) * Cip * ζNorm ^ 3 :=
    fun j ↦ by
    rw [show ⟪qhat, qhatStep j⟫_ℝ - (ζ j) ^ 2 = ∑ i : Fin m,
        (⟪qhatStep i, qhatStep j⟫_ℝ - (if i = j then (ζ i) ^ 2 else 0)) by
      dsimp only [qhat]; rw [sum_inner, show (ζ j) ^ 2 = ∑ i : Fin m,
        (if i = j then (ζ i) ^ 2 else 0) by simp, ← Finset.sum_sub_distrib]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hip i j).trans_eq
      (by dsimp only [ζNorm]; simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]))
  have hnorm_sq : |‖qhat‖ ^ 2 - ζNorm ^ 2| ≤ (m : ℝ) ^ 2 * Cip * ζNorm ^ 3 := by
    have hz : ζNorm ^ 2 = ∑ i : Fin m, (ζ i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (ζ i))
    rw [show ‖qhat‖ ^ 2 - ζNorm ^ 2 = ∑ j : Fin m, (⟪qhat, qhatStep j⟫_ℝ - (ζ j) ^ 2) by
      rw [← real_inner_self_eq_norm_sq, show ⟪qhat, qhat⟫_ℝ = ∑ j : Fin m, ⟪qhat, qhatStep j⟫_ℝ
        from by dsimp only [qhat]; rw [inner_sum], hz, Finset.sum_sub_distrib]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hcol_ip j).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
  have hq_sq_ge : 2⁻¹ * ζNorm ^ 2 ≤ ‖qhat‖ ^ 2 := by
    have h1 := (le_abs_self _).trans (abs_sub_comm (‖qhat‖ ^ 2) (ζNorm ^ 2) ▸ hnorm_sq)
    have h2 : (m : ℝ) ^ 2 * Cip * ζNorm ^ 3 ≤ 2⁻¹ * ζNorm ^ 2 :=
      (mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)).trans_eq' (by ring)
    linarith
  have hqhat_ge : (2⁻¹ : ℝ) * ζNorm ≤ ‖qhat‖ := by
    have hsq : ((2⁻¹ : ℝ) * ζNorm) ^ 2 ≤ ‖qhat‖ ^ 2 := by nlinarith [sq_nonneg ζNorm]
    nlinarith [norm_nonneg qhat, hζNorm_pos]
  exact ⟨hcol_ip, hnorm_sq, hq_sq_ge, hqhat_ge⟩

private lemma cholesky_weights_diff_of_ip {m : ℕ} {ip z_sq nq_sq nz Cip : ℝ}
    (hCip0 : 0 ≤ Cip) (hnz_pos : 0 < nz) (hcol_ip : |ip - z_sq| ≤ (m : ℝ) * Cip * nz ^ 3)
    (hnorm_sq : |nq_sq - nz ^ 2| ≤ (m : ℝ) ^ 2 * Cip * nz ^ 3)
    (hnq_ge : 2⁻¹ * nz ^ 2 ≤ nq_sq) (hz_le : z_sq ≤ nz ^ 2) (hz0 : 0 ≤ z_sq) :
    |ip / nq_sq - z_sq / nz ^ 2| ≤ 2 * ((m : ℝ) + (m : ℝ) ^ 2) * Cip * nz := by
  have hq_pos : 0 < nq_sq := lt_of_lt_of_le (by positivity) hnq_ge
  have hz_pos : 0 < nz ^ 2 := sq_pos_of_pos hnz_pos
  have hdiff : ip / nq_sq - z_sq / nz ^ 2 =
      ((ip - z_sq) * nz ^ 2 + z_sq * (nz ^ 2 - nq_sq)) / (nq_sq * nz ^ 2) := by
    rw [div_sub_div _ _ hq_pos.ne' hz_pos.ne']; congr 1; ring
  have ht1 : |(ip - z_sq) * nz ^ 2| ≤ (m : ℝ) * Cip * nz ^ 5 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg nz)]
    exact (mul_le_mul_of_nonneg_right hcol_ip (sq_nonneg _)).trans_eq (by ring)
  have ht2 : |z_sq * (nz ^ 2 - nq_sq)| ≤ (m : ℝ) ^ 2 * Cip * nz ^ 5 := by
    rw [abs_mul, abs_of_nonneg hz0, abs_sub_comm]
    exact (mul_le_mul hz_le hnorm_sq (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hnum := ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans_eq (by ring :
    (m : ℝ) * Cip * nz ^ 5 + (m : ℝ) ^ 2 * Cip * nz ^ 5 = ((m : ℝ) + (m : ℝ) ^ 2) * Cip * nz ^ 5)
  have hden : 2⁻¹ * nz ^ 4 ≤ nq_sq * nz ^ 2 :=
    (mul_le_mul_of_nonneg_right hnq_ge (sq_nonneg _)).trans_eq' (by ring)
  rw [hdiff, abs_div, abs_of_pos (mul_pos hq_pos hz_pos)]
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq ?_
  have hne : nz ≠ 0 := hnz_pos.ne'; field_simp

/-- **Cholesky-preconditioned composite wave weights and speed**: on a symmetric hyperbolic system
with $Dq$-orthonormal eigenframe, strictly increasing composite families, and a Lipschitz
preconditioner field matching $\sqrt{Dq(\bar{u})}^{-\top}$ at $\bar{u}$, the step inner products
are $\langle \hat{[q]}_i, \hat{[q]}_j \rangle = \zeta_i \zeta_j \delta_{ij} + O(\zeta^3)$, the
weights converge as $a_j = \zeta_j^2 / \zeta^2 + O(\zeta)$, and
$s_* = \sum_j \lambda_{k_j}(\bar{u}) (\zeta_j^2 / \zeta^2) + O(\zeta)$. -/
theorem composite_cholesky_weights_and_speed {L : ConservationLaw N} (W : WaveCurveFamily L)
    (hortho : L.HasDqOrthonormalEigenframe) {m : ℕ} (isSimple : Fin m → Bool)
    {fam : Fin m → Fin N} (hfam : StrictMono fam) {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζ : Fin m → ℝ}
    (hζ_dom : ∀ j : Fin m, ζ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam uL ζ j.castSucc))
    (hζ_simple : ∀ j : Fin m, ζ j ∈ W.simpleDomain (fam j)
      (compositeChain W isSimple fam uL ζ j.castSucc))
    {S : Set (EuclideanSpace ℝ (Fin N))} (hS_sub : S ⊆ L.domain) (hS_conv : Convex ℝ S)
    (hS_simple : ∀ j : Fin m, ∀ τ ∈ uIcc (-ζ j / 2) (ζ j / 2),
      W.simpleCurve (fam j) (compositeChain W isSimple fam uL ζ j.castSucc) (ζ j / 2 + τ) ∈ S)
    (hS_elem : ∀ j : Fin m, isSimple j = false →
      W.elemCurve (fam j) (compositeChain W isSimple fam uL ζ j.castSucc) (ζ j) ∈ S)
    {uBar : EuclideanSpace ℝ (Fin N)} (huBar : uBar ∈ S)
    (BBar : EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (hBBar : (BBar : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint ∘L
      (BBar : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) = fderiv ℝ L.conserved uBar)
    (Afield : EuclideanSpace ℝ (Fin N) →
      (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
    (hAfield_uBar : Afield uBar =
      ((BBar.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint))
    {Mr Mq Mnl Lnl Lq Llam Mlam CE LqMap LfMap KA LA Cu : ℝ}
    (hMr0 : 0 ≤ Mr) (hMq0 : 0 ≤ Mq) (hMnl0 : 0 ≤ Mnl) (hLnl0 : 0 ≤ Lnl) (hLq0 : 0 ≤ Lq)
    (hLlam0 : 0 ≤ Llam) (hMlam0 : 0 ≤ Mlam) (hCE0 : 0 ≤ CE) (hLqMap0 : 0 ≤ LqMap)
    (hLfMap0 : 0 ≤ LfMap) (hKA0 : 0 ≤ KA) (hLA0 : 0 ≤ LA) (hCu0 : 0 ≤ Cu)
    (hMr : ∀ k, ∀ u ∈ S, ‖L.eigenvec k u‖ ≤ Mr)
    (hMq : ∀ k, ∀ u ∈ S, ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ Mq)
    (hMnl : ∀ k, ∀ u ∈ S, |L.charNonlinearity k u| ≤ Mnl)
    (hLnl : ∀ k, ∀ u ∈ S, ∀ v ∈ S,
      |L.charNonlinearity k u - L.charNonlinearity k v| ≤ Lnl * ‖u - v‖)
    (hLq : ∀ k, ∀ u ∈ S, ∀ v ∈ S,
      ‖fderiv ℝ L.conserved u (L.eigenvec k u) - fderiv ℝ L.conserved v (L.eigenvec k v)‖ ≤
        Lq * ‖u - v‖)
    (hLlam : ∀ k, ∀ u ∈ S, ∀ v ∈ S, |L.eigenval k u - L.eigenval k v| ≤ Llam * ‖u - v‖)
    (hMlam : ∀ k, ∀ u ∈ S, |L.eigenval k u| ≤ Mlam)
    (hDq_op : ∀ u ∈ S, ‖fderiv ℝ L.conserved u‖ ≤ LqMap)
    (hDf_op : ∀ u ∈ S, ‖fderiv ℝ L.flux u‖ ≤ LfMap)
    (hEW : ∀ j : Fin m, isSimple j = false →
      ‖W.elemCurve (fam j) (compositeChain W isSimple fam uL ζ j.castSucc) (ζ j) -
        W.simpleCurve (fam j) (compositeChain W isSimple fam uL ζ j.castSucc) (ζ j)‖ ≤
        CE * |ζ j| ^ 3)
    (hAfield_bd : ∀ u ∈ S, ‖Afield u‖ ≤ KA)
    (hAfield_lip : ∀ u ∈ S, ∀ v ∈ S, ‖Afield u - Afield v‖ ≤ LA * ‖u - v‖)
    (hζNorm_pos : 0 < Real.sqrt (∑ j : Fin m, (ζ j) ^ 2))
    (hζNorm_le : Real.sqrt (∑ j : Fin m, (ζ j) ^ 2) ≤ 1)
    (uRef : Fin m → EuclideanSpace ℝ (Fin N)) (huRef : ∀ j : Fin m, uRef j ∈ S)
    (huBar_dist : ∀ j : Fin m,
      ‖W.simpleCurve (fam j) (compositeChain W isSimple fam uL ζ j.castSucc) (ζ j / 2) - uBar‖ ≤
        Cu * Real.sqrt (∑ i : Fin m, (ζ i) ^ 2))
    (huRef_dist : ∀ j : Fin m, ‖uRef j - uBar‖ ≤ Cu * Real.sqrt (∑ i : Fin m, (ζ i) ^ 2))
    (hsmall :
      let MqTot := Mq + LqMap * CE
      let Ce := LA * Cu * MqTot + KA * (Lq * (Mr / 2 + Cu) + LqMap * CE)
      let Cip := 2 * Ce + Ce ^ 2
      (m : ℝ) ^ 2 * Cip * Real.sqrt (∑ j : Fin m, (ζ j) ^ 2) ≤ 2⁻¹) :
    let uChain := compositeChain W isSimple fam uL ζ
    let qhatStep (j : Fin m) :=
      Afield (uRef j) (L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc))
    let fhatStep (j : Fin m) :=
      Afield (uRef j) (L.flux (uChain j.succ) - L.flux (uChain j.castSucc))
    let qhat := ∑ j : Fin m, qhatStep j
    let fhat := ∑ j : Fin m, fhatStep j
    let ζNorm := Real.sqrt (∑ j : Fin m, (ζ j) ^ 2)
    let MqTot := Mq + LqMap * CE
    let Ce := LA * Cu * MqTot + KA * (Lq * (Mr / 2 + Cu) + LqMap * CE)
    let Cip := 2 * Ce + Ce ^ 2
    let Cw := 2 * ((m : ℝ) + (m : ℝ) ^ 2) * Cip
    let C3 := Mr * (Lnl * Mq + Mnl * Lq) / 4 + (LfMap + Mlam * LqMap) * CE
    let Cs' := 2 * KA * Real.sqrt m * (C3 + Llam * Cu * MqTot) + (m : ℝ) * Mlam * Cw
    let Cr := KA * Real.sqrt m * LfMap * (Mr + CE)
    let w (j : Fin m) : ℝ := (ζ j) ^ 2 / ζNorm ^ 2
    let a (j : Fin m) : ℝ := ⟪qhat, qhatStep j⟫_ℝ / ‖qhat‖ ^ 2
    (∀ i j : Fin m, |⟪qhatStep i, qhatStep j⟫_ℝ - (if i = j then (ζ i) ^ 2 else 0)| ≤
      Cip * ζNorm ^ 3) ∧
    (∀ j : Fin m, |a j - w j| ≤ Cw * ζNorm) ∧
    ((∀ j : Fin m, 0 ≤ w j) ∧ ∑ j : Fin m, w j = 1) ∧
    |leastSquaresSpeedVec qhat fhat - ∑ j : Fin m, L.eigenval (fam j) uBar * w j| ≤ Cs' * ζNorm ∧
    ‖orthProjComplement qhat fhat‖ ≤ Cr * ζNorm := by
  intro uChain qhatStep fhatStep qhat fhat ζNorm MqTot Ce Cip Cw C3 Cs' Cr w a
  have hCe0 : 0 ≤ Ce := by dsimp [Ce, MqTot]; positivity
  have hCip0 : 0 ≤ Cip := by dsimp [Cip]; positivity
  let ABar := ((BBar.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint)
  have hABar_bd : ‖ABar‖ ≤ KA := by
    dsimp only [ABar]; rw [← hAfield_uBar]; exact hAfield_bd uBar huBar
  have horth := (cholesky_precond_orthonormal hortho (hS_sub huBar) hBBar).2.2
  let v : Fin m → EuclideanSpace ℝ (Fin N) :=
    fun j ↦ ABar (fderiv ℝ L.conserved uBar (L.eigenvec (fam j) uBar))
  have hv_norm : ∀ j : Fin m, ‖v j‖ = 1 := fun j ↦ horth.norm_eq_one (fam j)
  have hv_ip : ∀ i j : Fin m, ⟪v i, v j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    simpa only [hfam.injective.eq_iff] using orthonormal_iff_ite.mp horth (fam i) (fam j)
  let e : Fin m → EuclideanSpace ℝ (Fin N) := fun j ↦ qhatStep j - ζ j • v j
  have he_bd : ∀ j : Fin m, ‖e j‖ ≤ Ce * ζNorm ^ 2 := fun j ↦ by
    have huj := compositeChain_mem_domain W isSimple fam huL hζ_dom j.castSucc
    have hsb := compositeStep_midpoint_jumpResidual_bound W (isSimple j) huj (hζ_simple j)
      hS_sub hS_conv (hS_simple j) (hS_elem j) hMr0 hMq0 hMnl0 hLnl0 hLq0 hMlam0 hCE0
      hLqMap0 hLfMap0 (hMr (fam j)) (hMq (fam j)) (hMnl (fam j)) (hLnl (fam j)) (hLq (fam j))
      (hMlam (fam j)) hDq_op hDf_op (hEW j)
    have hstep_eq := compositeChain_succ W isSimple fam uL ζ j
    have hζj_le : |ζ j| ≤ ζNorm := abs_le_sqrt_sum_sq ζ j
    have hζj_sq : |ζ j| ^ 2 ≤ 1 := by
      have h1 := hζj_le.trans hζNorm_le; nlinarith [abs_nonneg (ζ j)]
    have hq_le : ‖L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc)‖ ≤
        MqTot * |ζ j| := by
      have h := hsb.2.1; rw [← hstep_eq] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_of_le_one_right (mul_nonneg hLqMap0 hCE0) hζj_sq) Mq)
        (abs_nonneg _))
    have hlip : ‖Afield (uRef j) - ABar‖ ≤ LA * (Cu * ζNorm) := by
      dsimp only [ABar]; rw [← hAfield_uBar]
      exact (hAfield_lip _ (huRef j) _ huBar).trans (mul_le_mul_of_nonneg_left (huRef_dist j) hLA0)
    have hA_diff : ‖(Afield (uRef j) - ABar)
        (L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc))‖ ≤
        LA * Cu * MqTot * ζNorm * |ζ j| := ((Afield (uRef j) - ABar).le_opNorm _).trans
      ((mul_le_mul hlip hq_le (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hq_lin := compositeStep_conserved_sub_smul_fderiv_le W (isSimple j) huj
      (hζ_simple j) hζj_le hζNorm_le hS_sub hS_conv (hS_simple j) (hS_elem j) huBar hMr0 hLq0 hCE0
      hLqMap0 (hMr (fam j)) (hLq (fam j)) hDq_op (hEW j) (huBar_dist j)
    rw [← hstep_eq] at hq_lin
    have hABar_lin : ‖ABar ((L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc)) -
        ζ j • fderiv ℝ L.conserved uBar (L.eigenvec (fam j) uBar))‖ ≤
        KA * (Lq * (Mr / 2 + Cu) + LqMap * CE) * ζNorm * |ζ j| := (ABar.le_opNorm _).trans
      ((mul_le_mul hABar_bd hq_lin (norm_nonneg _) hKA0).trans_eq (by ring))
    calc ‖e j‖
        = ‖(Afield (uRef j) - ABar)
              (L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc)) +
            ABar ((L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc)) -
              ζ j • fderiv ℝ L.conserved uBar (L.eigenvec (fam j) uBar))‖ := by
          congr 1; simp only [e, qhatStep, v, sub_apply, map_sub, map_smul]; module
      _ ≤ Ce * ζNorm * |ζ j| :=
          ((norm_add_le _ _).trans (add_le_add hA_diff hABar_lin)).trans_eq (by dsimp [Ce]; ring)
      _ ≤ Ce * ζNorm ^ 2 :=
          (mul_le_mul_of_nonneg_left hζj_le (mul_nonneg hCe0 (Real.sqrt_nonneg _))).trans_eq
            (by ring)
  have hip :=
    cholesky_ip_of_step_err ζ qhatStep v e hCe0 hζNorm_le hv_norm hv_ip (fun _ ↦ rfl) he_bd
  obtain ⟨hcol_ip, hnorm_sq, hq_sq_ge, hqhat_ge⟩ :=
    cholesky_qhat_norm_ge_of_ip ζ qhatStep hζNorm_pos hsmall hip
  have hp1 := composite_leastSquares_speed_and_residual W isSimple fam huL hζ_dom hζ_simple hS_sub
    hS_conv hS_simple hS_elem huBar hMr0 hMq0 hMnl0 hLnl0 hLq0 hLlam0 hMlam0 hCE0 hLqMap0 hLfMap0
    hKA0 (by norm_num : (0 : ℝ) < 2⁻¹) hCu0 hMr hMq hMnl hLnl hLq hLlam hMlam hDq_op hDf_op hEW
    hζNorm_pos hζNorm_le (fun j ↦ Afield (uRef j)) (fun j ↦ hAfield_bd _ (huRef j)) hqhat_ge
    huBar_dist
  have hw_diff : ∀ j : Fin m, |a j - w j| ≤ Cw * ζNorm := fun j ↦
    cholesky_weights_diff_of_ip hCip0 hζNorm_pos (hcol_ip j) hnorm_sq hq_sq_ge
      (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_le_sqrt_sum_sq ζ j) 2)
      (sq_nonneg _)
  have hw_sum : ∑ j : Fin m, w j = 1 := by
    have hz : ζNorm ^ 2 = ∑ i : Fin m, (ζ i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [← Finset.sum_div, ← hz]; exact div_self (sq_pos_of_pos hζNorm_pos).ne'
  have hspd' : |leastSquaresSpeedVec qhat fhat - ∑ j : Fin m, L.eigenval (fam j) uBar * w j| ≤
      Cs' * ζNorm := by
    have h_term : ∀ j : Fin m, |L.eigenval (fam j) uBar * a j -
        L.eigenval (fam j) uBar * w j| ≤ Mlam * (Cw * ζNorm) := fun j ↦ by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hMlam (fam j) uBar huBar) (hw_diff j) (abs_nonneg _) hMlam0
    have hsum_lam : |∑ j : Fin m, L.eigenval (fam j) uBar * a j -
        ∑ j : Fin m, L.eigenval (fam j) uBar * w j| ≤ (m : ℝ) * Mlam * Cw * ζNorm := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ h_term j).trans_eq
        (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring))
    rw [← sub_add_sub_cancel _ (∑ j : Fin m, L.eigenval (fam j) uBar * a j) _]
    have hp1_s : |leastSquaresSpeedVec qhat fhat - ∑ j : Fin m, L.eigenval (fam j) uBar * a j| ≤
        2 * KA * Real.sqrt m * (C3 + Llam * Cu * MqTot) * ζNorm := hp1.2.1.trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add hp1_s hsum_lam).trans_eq (by dsimp only [Cs']; ring))
  exact ⟨hip, hw_diff, ⟨fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _), hw_sum⟩, hspd', hp1.2.2⟩

/-- Global affine wave curve family for `diagonalConservationLaw`. -/
noncomputable def diagonalWaveCurveFamily (μ : Fin N → ℝ) (hμ : StrictMono μ) :
    WaveCurveFamily (diagonalConservationLaw μ hμ) :=
  linearWaveCurveFamily (Matrix.diagonal μ) μ (fun k ↦ EuclideanSpace.single k 1) hμ
    (fun k h ↦ by have hk := congr_fun (congr_arg WithLp.ofLp h) k; simp at hk)
    (fun k ↦ by
      ext i; by_cases hik : i = k <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hik])

@[simp] theorem diagonalWaveCurveFamily_simpleDomain (μ : Fin N → ℝ) (hμ : StrictMono μ)
    (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) :
    (diagonalWaveCurveFamily μ hμ).simpleDomain k u = Set.univ := by simp [diagonalWaveCurveFamily]

@[simp] theorem diagonalWaveCurveFamily_simpleCurve (μ : Fin N → ℝ) (hμ : StrictMono μ)
    (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) : (diagonalWaveCurveFamily μ hμ).simpleCurve
      k u ζ = u + ζ • EuclideanSpace.single k 1 := by simp [diagonalWaveCurveFamily]

@[simp] theorem diagonalWaveCurveFamily_elemDomain (μ : Fin N → ℝ) (hμ : StrictMono μ)
    (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) :
    (diagonalWaveCurveFamily μ hμ).elemDomain k u = Set.univ := by simp [diagonalWaveCurveFamily]

@[simp] theorem diagonalWaveCurveFamily_elemCurve (μ : Fin N → ℝ) (hμ : StrictMono μ)
    (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) : (diagonalWaveCurveFamily μ hμ).elemCurve k
      u ζ = u + ζ • EuclideanSpace.single k 1 := by simp [diagonalWaveCurveFamily]

private lemma diagonal_compositeStep_eq (μ : Fin N → ℝ) (hμ : StrictMono μ) (isSimple : Bool)
    (k : Fin N) (u : EuclideanSpace ℝ (Fin N)) (ζ : ℝ) :
    compositeStep (diagonalWaveCurveFamily μ hμ) isSimple k u ζ =
      u + ζ • EuclideanSpace.single k 1 := by cases isSimple <;> simp [compositeStep_def]

/-- Exact instantiation on `diagonalConservationLaw` with $A_j = \mathrm{id}$: step inner products
are $\langle \hat{[q]}_i, \hat{[q]}_j \rangle = \delta_{ij} \zeta_i^2$, the weights equal
$a_j = \zeta_j^2 / \zeta^2 \ge 0$, and $s_* = \sum_j \mu_{k_j} (\zeta_j^2 / \zeta^2)$ holds
identically. -/
theorem composite_cholesky_diagonalConservationLaw {m : ℕ} (μ : Fin N → ℝ) (hμ : StrictMono μ)
    (isSimple : Fin m → Bool) {fam : Fin m → Fin N} (hfam : StrictMono fam)
    (uL : EuclideanSpace ℝ (Fin N)) {ζ : Fin m → ℝ}
    (hζNorm_pos : 0 < Real.sqrt (∑ j : Fin m, (ζ j) ^ 2)) :
    let L := diagonalConservationLaw μ hμ
    let W := diagonalWaveCurveFamily μ hμ
    let uChain := compositeChain W isSimple fam uL ζ
    let qStep (j : Fin m) := L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc)
    let fStep (j : Fin m) := L.flux (uChain j.succ) - L.flux (uChain j.castSucc)
    let qhat := ∑ j : Fin m, qStep j; let fhat := ∑ j : Fin m, fStep j
    let ζNorm := Real.sqrt (∑ j : Fin m, (ζ j) ^ 2)
    let w (j : Fin m) : ℝ := (ζ j) ^ 2 / ζNorm ^ 2
    (∀ i j : Fin m, ⟪qStep i, qStep j⟫_ℝ = if i = j then (ζ i) ^ 2 else 0) ∧ ‖qhat‖ = ζNorm ∧
    (∀ j : Fin m, ⟪qhat, qStep j⟫_ℝ / ‖qhat‖ ^ 2 = w j ∧ 0 ≤ w j) ∧ ∑ j : Fin m, w j = 1 ∧
    leastSquaresSpeedVec qhat fhat = ∑ j : Fin m, μ (fam j) * w j := by
  intro L W uChain qStep fStep qhat fhat ζNorm w
  have hz : ζNorm ^ 2 = ∑ i : Fin m, (ζ i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg (ζ i))
  have hq_eq : ∀ j : Fin m, qStep j = ζ j • EuclideanSpace.single (fam j) 1 := fun j ↦ by
    change uChain j.succ - uChain j.castSucc = _
    dsimp only [uChain]; rw [compositeChain_succ, diagonal_compositeStep_eq, add_sub_cancel_left]
  have hf_eq : ∀ j : Fin m, fStep j = (μ (fam j) * ζ j) • EuclideanSpace.single (fam j) 1 :=
    fun j ↦ by
    change (Matrix.diagonal μ).toEuclideanLin (uChain j.succ) -
        (Matrix.diagonal μ).toEuclideanLin (uChain j.castSucc) = _
    rw [← map_sub, show uChain j.succ - uChain j.castSucc = qStep j from rfl, hq_eq j, map_smul,
      show (Matrix.diagonal μ).toEuclideanLin (EuclideanSpace.single (fam j) 1) =
        μ (fam j) • EuclideanSpace.single (fam j) 1 from by
          ext i; by_cases hik : i = fam j <;>
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hik], smul_smul, mul_comm]
  have hip : ∀ i j : Fin m, ⟪qStep i, qStep j⟫_ℝ = if i = j then (ζ i) ^ 2 else 0 :=
    fun i j ↦ by
    rw [hq_eq i, hq_eq j, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single (fam i) (fam j)]
    by_cases hij : i = j
    · subst hij; simp [sq]
    · have hne : fam i ≠ fam j := fun h ↦ hij (hfam.injective h); simp [hij, hne]
  have hq_ip : ⟪qhat, qhat⟫_ℝ = ∑ i : Fin m, ∑ j : Fin m, ⟪qStep i, qStep j⟫_ℝ := by
    dsimp only [qhat]; rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hqnorm_sq : ‖qhat‖ ^ 2 = ζNorm ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hq_ip]; simp_rw [hip]; simp [hz]
  have hqnorm : ‖qhat‖ = ζNorm := by
    have h := congrArg Real.sqrt hqnorm_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hζNorm_pos.le] at h
  have hcol : ∀ j : Fin m, ⟪qhat, qStep j⟫_ℝ = (ζ j) ^ 2 := fun j ↦ by
    dsimp only [qhat]; rw [sum_inner]; simp_rw [hip]; simp
  have hw_sum : ∑ j : Fin m, w j = 1 := by
    rw [← Finset.sum_div, ← hz]; exact div_self (sq_pos_of_pos hζNorm_pos).ne'
  have hipf : ∀ i j : Fin m, ⟪qStep i, fStep j⟫_ℝ =
      if i = j then μ (fam j) * (ζ j) ^ 2 else 0 := fun i j ↦ by
    rw [hq_eq i, hf_eq j, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single (fam i) (fam j)]
    by_cases hij : i = j
    · subst hij; simp [sq]; ring
    · have hne : fam i ≠ fam j := fun h ↦ hij (hfam.injective h); simp [hij, hne]
  have hqf : ⟪qhat, fhat⟫_ℝ = ∑ j : Fin m, μ (fam j) * (ζ j) ^ 2 := by
    dsimp only [qhat, fhat]; rw [sum_inner]; simp_rw [inner_sum, hipf]; simp
  have hspd : leastSquaresSpeedVec qhat fhat = ∑ j : Fin m, μ (fam j) * w j := by
    rw [leastSquaresSpeedVec_def, hqf, hqnorm_sq, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [w]; ring
  exact ⟨hip, hqnorm, fun j ↦ ⟨by rw [hcol j, hqnorm_sq], div_nonneg (sq_nonneg _) (sq_nonneg _)⟩,
    hw_sum, hspd⟩

/-- Verification that `composite_cholesky_weights_and_speed` instantiates non-vacuously on
`diagonalConservationLaw` with vanishing error constants $C_{\mathrm{ip}} = C_w = C_s' = 0$. -/
theorem composite_cholesky_weights_diagonal_apply {m : ℕ} (μ : Fin N → ℝ) (hμ : StrictMono μ)
    (isSimple : Fin m → Bool) {fam : Fin m → Fin N} (hfam : StrictMono fam)
    (uL : EuclideanSpace ℝ (Fin N)) {ζ : Fin m → ℝ}
    (hζNorm_pos : 0 < Real.sqrt (∑ j : Fin m, (ζ j) ^ 2))
    (hζNorm_le : Real.sqrt (∑ j : Fin m, (ζ j) ^ 2) ≤ 1) :
    let L := diagonalConservationLaw μ hμ; let W := diagonalWaveCurveFamily μ hμ
    let uChain := compositeChain W isSimple fam uL ζ
    let qhat := ∑ j : Fin m, (L.conserved (uChain j.succ) - L.conserved (uChain j.castSucc))
    let fhat := ∑ j : Fin m, (L.flux (uChain j.succ) - L.flux (uChain j.castSucc))
    let ζNorm := Real.sqrt (∑ j : Fin m, (ζ j) ^ 2); let w (j : Fin m) : ℝ := (ζ j) ^ 2 / ζNorm ^ 2
    let uMid := compositeMidpoint W isSimple fam uL ζ
    ‖orthProjComplement qhat fhat‖ ≤
      ‖(Matrix.diagonal μ).toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt m * ζNorm ∧
    leastSquaresSpeedVec qhat fhat = ∑ j : Fin m, L.eigenval (fam j) uMid * w j := by
  intro L W uChain qhat fhat ζNorm w uMid
  let BBar := ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin N))
  let Afield : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) →L[ℝ]
      EuclideanSpace ℝ (Fin N) := fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))
  let T := (Matrix.diagonal μ).toEuclideanLin.toContinuousLinearMap
  have hq_fderiv : ∀ u : EuclideanSpace ℝ (Fin N),
      fderiv ℝ L.conserved u = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) :=
    fun _ ↦ fderiv_id
  have hBBar : (BBar : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint ∘L
      (BBar : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      fderiv ℝ L.conserved uMid := by
    rw [hq_fderiv, show (BBar : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) by ext1 x; rfl,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp]
  have hAfield_uBar : Afield uMid =
      ((BBar.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).adjoint) := by
    rw [show (BBar.symm : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) by ext1 x; rfl,
      ContinuousLinearMap.adjoint_id]
  have hdom_all : ∀ (j : Fin m) (ξ : Fin m → ℝ), ξ j ∈ compositeStepDomain W (isSimple j) (fam j)
      (compositeChain W isSimple fam uL ξ j.castSucc) :=
    fun j _ ↦ by dsimp only [W]; cases isSimple j <;> simp [compositeStepDomain_def]
  have hsimp_all : ∀ (j : Fin m) (ξ : Fin m → ℝ),
      ξ j ∈ W.simpleDomain (fam j) (compositeChain W isSimple fam uL ξ j.castSucc) :=
    fun _ _ ↦ by dsimp only [W]; simp
  have hMr_bd : ∀ k : Fin N, ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin N))),
      ‖L.eigenvec k u‖ ≤ 1 := fun k _ _ ↦ (EuclideanSpace.orthonormal_single.norm_eq_one k).le
  have hMq_bd : ∀ k : Fin N, ∀ u ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin N))),
      ‖fderiv ℝ L.conserved u (L.eigenvec k u)‖ ≤ 1 := fun k u _ ↦ by
    rw [hq_fderiv, ContinuousLinearMap.id_apply]; exact hMr_bd k u (mem_univ u)
  have hcnl_zero : ∀ k : Fin N, ∀ u : EuclideanSpace ℝ (Fin N), L.charNonlinearity k u = 0 :=
    fun k u ↦ isLinearlyDegenerate_linearConservationLaw (Matrix.diagonal μ) μ
      (fun k ↦ EuclideanSpace.single k 1) hμ _ _ k u (mem_univ u)
  have hEW_any : ∀ (ξ : Fin m → ℝ) (j : Fin m), isSimple j = false →
      ‖W.elemCurve (fam j) (compositeChain W isSimple fam uL ξ j.castSucc) (ξ j) -
        W.simpleCurve (fam j) (compositeChain W isSimple fam uL ξ j.castSucc) (ξ j)‖ ≤
        0 * |ξ j| ^ 3 := fun _ j _ ↦ by dsimp only [W]; simp
  let uRef : Fin m → EuclideanSpace ℝ (Fin N) :=
    fun j ↦ W.simpleCurve (fam j) (uChain j.castSucc) (ζ j / 2)
  have hdist_le : ∀ j : Fin m, ‖uRef j - uMid‖ ≤ (2⁻¹ + 2 * Real.sqrt m) * ζNorm := fun j ↦
    (dist_compositeStep_and_midpoint_le W isSimple fam (mem_univ uL)
      (fun j ↦ hdom_all j ζ) (fun j ↦ hsimp_all j ζ)
      (fun j ↦ hdom_all j (fun i ↦ (2⁻¹ : ℝ) * ζ i))
      (fun j ↦ hsimp_all j (fun i ↦ (2⁻¹ : ℝ) * ζ i))
      (fun _ _ _ ↦ mem_univ _) (fun _ _ _ ↦ mem_univ _) zero_le_one le_rfl hMr_bd
      (hEW_any ζ) (hEW_any _) j).trans_eq (by simp [ζNorm])
  have hres := composite_cholesky_weights_and_speed W
    (hasDqOrthonormalEigenframe_diagonalConservationLaw μ hμ) isSimple hfam (mem_univ uL)
    (fun j ↦ hdom_all j ζ) (fun j ↦ hsimp_all j ζ) (fun _ _ ↦ mem_univ _) convex_univ
    (fun _ _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (mem_univ uMid) BBar hBBar Afield hAfield_uBar
    zero_le_one zero_le_one le_rfl le_rfl le_rfl le_rfl (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    le_rfl zero_le_one (norm_nonneg T) zero_le_one le_rfl (by positivity) hMr_bd hMq_bd
    (fun k u _ ↦ by rw [hcnl_zero, abs_zero])
    (fun k u _ v _ ↦ by rw [hcnl_zero, hcnl_zero, sub_self, abs_zero, zero_mul])
    (fun k u _ v _ ↦ by
      rw [hq_fderiv, hq_fderiv]
      change ‖EuclideanSpace.single k (1 : ℝ) - EuclideanSpace.single k (1 : ℝ)‖ ≤ _; simp)
    (fun k u _ v _ ↦ by change |μ k - μ k| ≤ _; simp)
    (fun k _ _ ↦ Finset.single_le_sum (fun i _ ↦ abs_nonneg (μ i)) (Finset.mem_univ k))
    (fun u _ ↦ by rw [hq_fderiv]; exact ContinuousLinearMap.norm_id_le)
    (fun u _ ↦ by rw [show fderiv ℝ L.flux u = T from T.fderiv]) (hEW_any ζ)
    (fun u _ ↦ by dsimp [Afield]; exact ContinuousLinearMap.norm_id_le)
    (fun u _ v _ ↦ by dsimp [Afield]; simp) hζNorm_pos hζNorm_le uRef (fun _ ↦ mem_univ _)
    hdist_le hdist_le (by simp)
  have hdiag := composite_cholesky_diagonalConservationLaw μ hμ isSimple hfam uL hζNorm_pos
  have hR := hres.2.2.2.2
  change ‖orthProjComplement qhat fhat‖ ≤ 1 * Real.sqrt m * ‖T‖ * (1 + 0) * ζNorm at hR
  exact ⟨hR.trans_eq (by ring), hdiag.2.2.2.2⟩

end CompositeLeastSquares

end Papers.arxiv_2411_09086
