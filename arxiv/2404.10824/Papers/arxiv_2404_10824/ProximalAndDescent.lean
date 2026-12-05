/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadav Joseph Outmezguine, Noam Levi,
   "Decoupled Weight Decay for Any $p$ Norm", arXiv:2404.10824 (v1),
   https://arxiv.org/abs/2404.10824v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2404_10824.Defs

import Mathlib.Analysis.MeanInequalities

/-!
# Proximal Operator Representations and Monotone Objective Descent for $p$WD

This module formalizes the proximal operator derivations, algorithmic fixed-point and shrinkage
properties, multi-$p$ elastic weight decay identities, and monotone composite objective descent
theorems of Outmezguine and Levi, *Decoupled Weight Decay for Any $p$ Norm* (`arXiv:2404.10824v1`):

* Section 4.1 & Appendix B: variational
  characterization of `TauCeti.proximalMap`, fixed-point optimality of `TauCeti.proxGradStep`
  (Eq. (10)), closed-form $L_2$ and coordinatewise weighted $L_2$ proximal operators
  (Eq. `\eqref{eq:proximal_L2}`), closed-form $L_1$ soft-thresholding proximal operator (Eq. (13)),
  and equivalence of `pwdStep1D` / `pwdStep` with
  `(w - \alpha \delta w) / (1 + \alpha \lambda_p |w|^{p - 2})` and with
  `TauCeti.proximalMap` at `s = optimalAuxWeight p w` for nonzero weights
  (Eq. `\eqref{eq:proximal}`).
* Section 4.3 (`\label{sec:pwd_alg}`, Algorithm `\ref{alg:pwd}`): invariance of zero coordinates
  under `pwdStep` and `pwdIter` for `p < 2`, and non-oscillatory shrinkage factor bounds in
  `[0, 1]`.
* Section 5: multi-penalty weighted $L_2$ proximal step,
  specialization of `multiPwdStep1D` to `elasticPwdStep1D` (Eqs. `\eqref{eq:elastic}` and
  `\eqref{eq:elastic_general}`), and characterization of nonzero fixed points of gradient-based
  $p$WD (Footnote 3).
* Appendix C: proximal-gradient regularizer and composite descent
  bounds (Lemma `\ref{lemma:proximal_step_bound}`, Eqs. `\eqref{eq:proximal_step_bound}` and
  `\eqref{eq:proximal_step_bound_2}`) and single-step and multi-step composite objective descent
  for $p$WD on `EuclideanSpace ℝ (Fin n)` across all `0 < p ≤ 2`, including coordinates at zero
  (Theorem `\ref{thm:non_increasing}`).

## Main declarations

* `Papers.arxiv_2404_10824.proximalMap_coe_eq_iff`
* `Papers.arxiv_2404_10824.proxGradStep_coe_eq_self_iff`
* `Papers.arxiv_2404_10824.proximalMap_half_sq`
* `Papers.arxiv_2404_10824.proximalMap_weighted_sq`
* `Papers.arxiv_2404_10824.proximalMap_abs_eq_softThreshold`
* `Papers.arxiv_2404_10824.pwdStep1D_eq_div_rpow`
* `Papers.arxiv_2404_10824.pwdStep_eq_proximalMap_of_ne_zero`
* `Papers.arxiv_2404_10824.pwdStep_apply_eq_zero_of_eq_zero`
* `Papers.arxiv_2404_10824.pwdIter_apply_eq_zero_of_eq_zero`
* `Papers.arxiv_2404_10824.pwdStep1D_decay_factor_mem_Icc`
* `Papers.arxiv_2404_10824.proximalMap_multiWeighted_sq`
* `Papers.arxiv_2404_10824.elasticPwdStep1D_eq_multiPwdStep1D`
* `Papers.arxiv_2404_10824.pwdStep_eq_self_iff_grad_eq_zero`
* `Papers.arxiv_2404_10824.proximalStep_regularizer_bound`
* `Papers.arxiv_2404_10824.proximalStep_composite_descent`
* `Papers.arxiv_2404_10824.pwd_descent_bound`
* `Papers.arxiv_2404_10824.pwd_nonincreasing`
* `Papers.arxiv_2404_10824.pwdIter_nonincreasing`

## Source correspondence

Read against `Main_ICML.tex` (`arXiv:2404.10824v1`):

* Section 4.1, Eq. `\eqref{eq:proximal}`:
  `pwdStep1D_eq_div_rpow`, `pwdStep_eq_proximalMap_of_ne_zero`, `pwdStep1D_decay_factor_mem_Icc`.
* Section 4.3, Algorithm `\ref{alg:pwd}`:
  `pwdStep_apply_eq_zero_of_eq_zero`, `pwdIter_apply_eq_zero_of_eq_zero`.
* Section 5, Eqs. `\eqref{eq:elastic}`, `\eqref{eq:elastic_general}`,
  and Footnote 3:
  `proximalMap_multiWeighted_sq`, `elasticPwdStep1D_eq_multiPwdStep1D`,
  `pwdStep_eq_self_iff_grad_eq_zero`.
* Appendix B, Eqs. (10), `\eqref{eq:proximal_L2}`, and (13):
  `proximalMap_coe_eq_iff`, `proxGradStep_coe_eq_self_iff`, `proximalMap_half_sq`,
  `proximalMap_weighted_sq`, `proximalMap_abs_eq_softThreshold`.
* Appendix C, Lemma `\ref{lemma:proximal_step_bound}` and
  Theorem `\ref{thm:non_increasing}`:
  `proximalStep_regularizer_bound`, `proximalStep_composite_descent`, `pwd_descent_bound`,
  `pwd_nonincreasing`, `pwdIter_nonincreasing`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2404_10824

/-! ### Proximal operator characterizations and closed forms -/

private lemma convex_epigraph_coe {H : Type*} [AddCommMonoid H] [Module ℝ H] {f : H → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : H × ℝ | ((f p.1 : EReal) ≤ (p.2 : EReal))} := by
  have heq : {p : H × ℝ | ((f p.1 : EReal) ≤ (p.2 : EReal))} =
      {p : H × ℝ | p.1 ∈ Set.univ ∧ f p.1 ≤ p.2} := by
    ext p
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, mem_univ, true_and]
  rw [heq]
  exact hf.convex_epigraph

private lemma lowerSemicontinuous_coe {H : Type*} [TopologicalSpace H] {f : H → ℝ}
    (hf : Continuous f) :
    LowerSemicontinuous (fun z : H ↦ (f z : EReal)) :=
  (continuous_coe_real_ereal.comp hf).lowerSemicontinuous

private lemma proximalMap_coe_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (x : H) :
    TauCeti.proximalMap (fun z ↦ (f z : EReal)) 0 x = x := by
  have h0 := TauCeti.proxGradStep_zero_step (0 : H → H)
    (fun y ↦ EReal.coe_ne_bot (f y)) (EReal.coe_ne_top (f x))
  rwa [TauCeti.proxGradStep_zero_grad] at h0

/-- Variational characterization of the Hilbert proximal operator of a convex continuous
real-valued function `f : H → ℝ` at positive step `τ : ℝ≥0`. -/
theorem proximalMap_coe_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    {τ : ℝ≥0} (hτ : 0 < τ) (x u : H) :
    u = TauCeti.proximalMap (fun z ↦ (f z : EReal)) τ x ↔
      ∀ z : H, f u + ‖u - x‖ ^ 2 / (2 * τ) ≤ f z + ‖z - x‖ ^ 2 / (2 * τ) := by
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe f)
    (convex_epigraph_coe hf_conv) (lowerSemicontinuous_coe hf_cont) hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun z ↦ ?_
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm,
    norm_sub_rev x u, norm_sub_rev x z, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- Fixed-point optimality equivalence for the proximal-gradient operator of a convex composite
objective `f + R` on a real Hilbert space `H`. -/
theorem proxGradStep_coe_eq_self_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f R : H → ℝ} {g : H → H} {γ : ℝ≥0} (hγ : 0 < γ)
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_deriv : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hR_conv : ConvexOn ℝ Set.univ R) (hR_cont : Continuous R) (wStar : H) :
    (TauCeti.proxGradStep g (fun z ↦ (R z : EReal)) γ wStar = wStar ↔
        -g wStar ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (R z : EReal)) wStar) ∧
      (TauCeti.proxGradStep g (fun z ↦ (R z : EReal)) γ wStar = wStar ↔
        ∀ z : H, f wStar + R wStar ≤ f z + R z) := by
  have hR_prop := TauCeti.isProper_coe R
  have hR_lsc := lowerSemicontinuous_coe hR_cont
  have hR_epi := convex_epigraph_coe hR_conv
  refine ⟨TauCeti.proxGradStep_eq_self_iff_neg_mem_subdifferential g hR_prop hR_lsc hR_epi hγ wStar,
    (TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le hR_prop hR_lsc hR_epi hγ
      hf_conv hf_deriv wStar).trans ?_⟩
  refine forall_congr' fun z ↦ ?_
  rw [TauCeti.erealCompositeObj_coe, TauCeti.erealCompositeObj_coe, EReal.coe_le_coe_iff]

private lemma quad_prox_1d_ineq {alpha lambda c w z : ℝ} (halpha : 0 < alpha)
    (hlam : 0 ≤ lambda) (hc : 0 ≤ c) :
    let u := w / (1 + alpha * lambda * c)
    (lambda * c / 2) * u ^ 2 + (u - w) ^ 2 / (2 * alpha) ≤
      (lambda * c / 2) * z ^ 2 + (z - w) ^ 2 / (2 * alpha) := by
  intro u
  have hd : 0 < 1 + alpha * lambda * c := by positivity
  have hdiff :
      ((lambda * c / 2) * z ^ 2 + (z - w) ^ 2 / (2 * alpha)) -
        ((lambda * c / 2) * u ^ 2 + (u - w) ^ 2 / (2 * alpha)) =
      ((1 + alpha * lambda * c) / (2 * alpha)) * (z - u) ^ 2 := by
    have hu : u * (1 + alpha * lambda * c) = w := div_mul_cancel₀ w hd.ne'
    have h2 : 2 * alpha ≠ 0 := by positivity
    dsimp only [u]
    field_simp
    ring
  have hnonneg : 0 ≤ ((1 + alpha * lambda * c) / (2 * alpha)) * (z - u) ^ 2 := by positivity
  linarith

private lemma convexOn_weighted_sq_1d {a : ℝ} (ha : 0 ≤ a) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ a * u ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : t₁ * (x ^ 2) + t₂ * (y ^ 2) - (t₁ * x + t₂ * y) ^ 2 =
      t₁ * t₂ * (x - y) ^ 2 := by
    have ht1 : 1 - t₁ = t₂ := by linarith
    have ht2 : 1 - t₂ = t₁ := by linarith
    calc
      t₁ * x ^ 2 + t₂ * y ^ 2 - (t₁ * x + t₂ * y) ^ 2 =
          t₁ * (1 - t₁) * x ^ 2 - 2 * t₁ * t₂ * x * y + t₂ * (1 - t₂) * y ^ 2 := by ring
      _ = t₁ * t₂ * x ^ 2 - 2 * t₁ * t₂ * x * y + t₂ * t₁ * y ^ 2 := by rw [ht1, ht2]
      _ = t₁ * t₂ * (x - y) ^ 2 := by ring
  have hnonneg : 0 ≤ a * (t₁ * t₂ * (x - y) ^ 2) := by positivity
  nlinarith

/-- Closed-form one-dimensional $L_2$ proximal operator
`prox_{\alpha \lambda_2 |\cdot|^2 / 2}(w) = w / (1 + \alpha \lambda_2)`. -/
theorem proximalMap_half_sq (alpha : ℝ≥0) {lambda2 : ℝ} (hlam : 0 ≤ lambda2) (w : ℝ) :
    TauCeti.proximalMap (fun u : ℝ ↦ ((lambda2 * u ^ 2 / 2 : ℝ) : EReal)) alpha w =
      w / (1 + (alpha : ℝ) * lambda2) := by
  rcases eq_or_ne alpha 0 with rfl | halpha
  · simp [proximalMap_coe_zero]
  have hpos : (0 : ℝ) < alpha := NNReal.coe_pos.2 (pos_iff_ne_zero.2 halpha)
  have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ lambda2 * u ^ 2 / 2) := by
    have hfun : (fun u : ℝ ↦ lambda2 * u ^ 2 / 2) = fun u : ℝ ↦ (lambda2 / 2) * u ^ 2 := by
      ext u; ring
    rw [hfun]
    exact convexOn_weighted_sq_1d (div_nonneg hlam zero_le_two)
  have hcont : Continuous (fun u : ℝ ↦ lambda2 * u ^ 2 / 2) := by fun_prop
  symm
  rw [proximalMap_coe_eq_iff hconv hcont (pos_iff_ne_zero.2 halpha)]
  intro z
  have h1d := quad_prox_1d_ineq (c := 1) hpos hlam zero_le_one (w := w) (z := z)
  dsimp only at h1d
  simp only [Real.norm_eq_abs, sq_abs, mul_one] at h1d ⊢
  linarith [show lambda2 * (w / (1 + (alpha : ℝ) * lambda2)) ^ 2 / 2 =
      lambda2 / 2 * (w / (1 + (alpha : ℝ) * lambda2)) ^ 2 by ring,
    show lambda2 * z ^ 2 / 2 = lambda2 / 2 * z ^ 2 by ring]

/-- Coordinatewise weighted $L_2$ proximal operator on `EuclideanSpace ℝ (Fin n)`. -/
theorem proximalMap_weighted_sq {n : ℕ} (alpha : ℝ≥0) {lambdaP : ℝ} (hlam : 0 ≤ lambdaP)
    {s : EuclideanSpace ℝ (Fin n)} (hs : ∀ i, 0 ≤ s.ofLp i)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (TauCeti.proximalMap
      (fun u : EuclideanSpace ℝ (Fin n) ↦
        (((lambdaP / 2) * ∑ j, s.ofLp j * (u.ofLp j) ^ 2 : ℝ) : EReal)) alpha v).ofLp i =
      v.ofLp i / (1 + (alpha : ℝ) * lambdaP * s.ofLp i) := by
  let uStar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j ↦ v.ofLp j / (1 + (alpha : ℝ) * lambdaP * s.ofLp j))
  suffices hvec :
      TauCeti.proximalMap
        (fun u : EuclideanSpace ℝ (Fin n) ↦
          (((lambdaP / 2) * ∑ j, s.ofLp j * (u.ofLp j) ^ 2 : ℝ) : EReal)) alpha v = uStar by
    rw [hvec]
  rcases eq_or_ne alpha 0 with rfl | halpha
  · rw [proximalMap_coe_zero]
    ext j; simp [uStar]
  have hpos : (0 : ℝ) < alpha := NNReal.coe_pos.2 (pos_iff_ne_zero.2 halpha)
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u ↦ (lambdaP / 2) * ∑ j, s.ofLp j * (u.ofLp j) ^ 2
  have hconv : ConvexOn ℝ Set.univ f := by
    have hsum : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin n, s.ofLp j * (u.ofLp j) ^ 2) := by
      classical
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | @insert a S ha ih =>
        have hterm : ConvexOn ℝ Set.univ
            (fun u : EuclideanSpace ℝ (Fin n) ↦ s.ofLp a * (u.ofLp a) ^ 2) := by
          have hlin : (fun u : EuclideanSpace ℝ (Fin n) ↦ s.ofLp a * (u.ofLp a) ^ 2) =
              (fun t : ℝ ↦ s.ofLp a * t ^ 2) ∘ (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp a) := rfl
          rw [hlin]
          exact (convexOn_weighted_sq_1d (hs a)).comp_linearMap
            { toFun := fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp a,
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hadd : (fun u : EuclideanSpace ℝ (Fin n) ↦
            ∑ j ∈ insert a S, s.ofLp j * (u.ofLp j) ^ 2) =
            fun u ↦ s.ofLp a * (u.ofLp a) ^ 2 + ∑ j ∈ S, s.ofLp j * (u.ofLp j) ^ 2 := by
          ext u; exact Finset.sum_insert ha
        rw [hadd]
        exact hterm.add ih
    exact hsum.smul (div_nonneg hlam zero_le_two)
  have hcont : Continuous f := by
    dsimp only [f]
    fun_prop
  symm
  rw [proximalMap_coe_eq_iff hconv hcont (pos_iff_ne_zero.2 halpha)]
  intro z
  have hnorm_u : ‖uStar - v‖ ^ 2 / (2 * (alpha : ℝ)) =
      ∑ j : Fin n, (uStar.ofLp j - v.ofLp j) ^ 2 / (2 * (alpha : ℝ)) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_z : ‖z - v‖ ^ 2 / (2 * (alpha : ℝ)) =
      ∑ j : Fin n, (z.ofLp j - v.ofLp j) ^ 2 / (2 * (alpha : ℝ)) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  dsimp only [f]
  rw [hnorm_u, hnorm_z, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1d := quad_prox_1d_ineq hpos hlam (hs j) (w := v.ofLp j) (z := z.ofLp j)
  dsimp only [uStar, WithLp.ofLp_toLp] at h1d ⊢
  linarith [show (lambdaP / 2) *
      (s.ofLp j * (v.ofLp j / (1 + (alpha : ℝ) * lambdaP * s.ofLp j)) ^ 2) =
      (lambdaP * s.ofLp j / 2) * (v.ofLp j / (1 + (alpha : ℝ) * lambdaP * s.ofLp j)) ^ 2 by ring,
    show (lambdaP / 2) * (s.ofLp j * (z.ofLp j) ^ 2) =
      (lambdaP * s.ofLp j / 2) * (z.ofLp j) ^ 2 by ring]

private lemma real_sign_mul_abs (w : ℝ) : Real.sign w * |w| = w := by
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · simp [Real.sign_of_neg hw, abs_of_neg hw]
  · simp
  · simp [Real.sign_of_pos hw, abs_of_pos hw]

/-- Closed-form one-dimensional $L_1$ soft-thresholding proximal operator
`prox_{\alpha \lambda_1 |\cdot|}(w) = \mathrm{sign}(w) \max(|w| - \alpha \lambda_1, 0)`. -/
theorem proximalMap_abs_eq_softThreshold (alpha : ℝ≥0) {lambda1 : ℝ} (hlam : 0 ≤ lambda1) (w : ℝ) :
    TauCeti.proximalMap (fun u : ℝ ↦ ((lambda1 * |u| : ℝ) : EReal)) alpha w =
      Real.sign w * max (|w| - (alpha : ℝ) * lambda1) 0 := by
  rcases eq_or_ne alpha 0 with rfl | halpha
  · rw [proximalMap_coe_zero, NNReal.coe_zero, zero_mul, sub_zero, max_eq_left (abs_nonneg w),
      real_sign_mul_abs]
  have hpos : (0 : ℝ) < alpha := NNReal.coe_pos.2 (pos_iff_ne_zero.2 halpha)
  have hconv : ConvexOn ℝ Set.univ (fun u : ℝ ↦ lambda1 * |u|) := by
    have habs : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) := by
      have h : (abs : ℝ → ℝ) = norm := funext fun x ↦ (Real.norm_eq_abs x).symm
      rw [h]
      exact convexOn_norm convex_univ
    exact habs.smul hlam
  have hcont : Continuous (fun u : ℝ ↦ lambda1 * |u|) := by fun_prop
  symm
  rw [proximalMap_coe_eq_iff hconv hcont (pos_iff_ne_zero.2 halpha)]
  intro z
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  set u := Real.sign w * max (|w| - (alpha : ℝ) * lambda1) 0
  rcases le_or_gt |w| ((alpha : ℝ) * lambda1) with hsmall | hlarge
  · have hu0 : u = 0 := by
      simp [u, max_eq_right (sub_nonpos.2 hsmall)]
    rw [hu0, abs_zero, mul_zero, zero_add, zero_sub, neg_sq]
    have hzw : z * w ≤ (alpha : ℝ) * lambda1 * |z| := by
      calc
        z * w ≤ |z * w| := le_abs_self _
        _ = |z| * |w| := abs_mul z w
        _ ≤ |z| * ((alpha : ℝ) * lambda1) := mul_le_mul_of_nonneg_left hsmall (abs_nonneg z)
        _ = (alpha : ℝ) * lambda1 * |z| := by ring
    have hnum : w ^ 2 ≤ 2 * (alpha : ℝ) * (lambda1 * |z|) + (z - w) ^ 2 := by
      nlinarith [sq_nonneg z]
    rw [div_le_iff₀ (by positivity)]
    calc
      w ^ 2 ≤ 2 * (alpha : ℝ) * (lambda1 * |z|) + (z - w) ^ 2 := hnum
      _ = (lambda1 * |z| + (z - w) ^ 2 / (2 * (alpha : ℝ))) * (2 * (alpha : ℝ)) := by
        have h2a : 2 * (alpha : ℝ) ≠ 0 := by positivity
        field_simp
  · have hpos_diff : 0 ≤ |w| - (alpha : ℝ) * lambda1 := sub_nonneg.2 hlarge.le
    rcases lt_trichotomy w 0 with hw_neg | rfl | hw_pos
    · have habs_w : |w| = -w := abs_of_neg hw_neg
      have hu_eq : u = w + (alpha : ℝ) * lambda1 := by
        dsimp only [u]
        rw [Real.sign_of_neg hw_neg, max_eq_left hpos_diff, habs_w]
        ring
      have hu_neg : u < 0 := by linarith
      have hdiff :
          (lambda1 * |z| + (z - w) ^ 2 / (2 * (alpha : ℝ))) -
            (lambda1 * |u| + (u - w) ^ 2 / (2 * (alpha : ℝ))) =
          lambda1 * (|z| + z) + (z - u) ^ 2 / (2 * (alpha : ℝ)) := by
        rw [abs_of_neg hu_neg, hu_eq]
        have h2a : 2 * (alpha : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      have hnonneg : 0 ≤ lambda1 * (|z| + z) + (z - u) ^ 2 / (2 * (alpha : ℝ)) := by
        have hz_abs : 0 ≤ |z| + z := by linarith [neg_le_abs z]
        positivity
      linarith
    · simp at hlarge; linarith [mul_nonneg hpos.le hlam]
    · have habs_w : |w| = w := abs_of_pos hw_pos
      have hu_eq : u = w - (alpha : ℝ) * lambda1 := by
        dsimp only [u]
        rw [Real.sign_of_pos hw_pos, max_eq_left hpos_diff, habs_w, one_mul]
      have hu_pos : 0 < u := by linarith
      have hdiff :
          (lambda1 * |z| + (z - w) ^ 2 / (2 * (alpha : ℝ))) -
            (lambda1 * |u| + (u - w) ^ 2 / (2 * (alpha : ℝ))) =
          lambda1 * (|z| - z) + (z - u) ^ 2 / (2 * (alpha : ℝ)) := by
        rw [abs_of_pos hu_pos, hu_eq]
        have h2a : 2 * (alpha : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      have hnonneg : 0 ≤ lambda1 * (|z| - z) + (z - u) ^ 2 / (2 * (alpha : ℝ)) := by
        have hz_abs : 0 ≤ |z| - z := sub_nonneg.2 (le_abs_self z)
        positivity
      linarith

/-- For `w ≠ 0`, `pwdStep1D p alpha lambdaP w dw` equals
`(w - \alpha \delta w) / (1 + \alpha \lambda_p |w|^{p - 2})`. -/
theorem pwdStep1D_eq_div_rpow {p alpha lambdaP w dw : ℝ} (hw : w ≠ 0) :
    pwdStep1D p alpha lambdaP w dw =
      (w - alpha * dw) / (1 + alpha * lambdaP * |w| ^ (p - 2)) := by
  have habs_pos : 0 < |w| := abs_pos.2 hw
  have hr_ne : |w| ^ (2 - p) ≠ 0 := (Real.rpow_pos_of_pos habs_pos _).ne'
  have hinv : |w| ^ (p - 2) = (|w| ^ (2 - p))⁻¹ := by
    rw [← Real.rpow_neg habs_pos.le, neg_sub]
  rw [pwdStep1D_def, hinv]
  field_simp

/-- When every coordinate `w.ofLp i` is nonzero, the vector $p$WD step equals the Hilbert
proximal operator of the weighted $L_2$ surrogate at `s = optimalAuxWeight p w` applied to
`w - alpha • dw`. -/
theorem pwdStep_eq_proximalMap_of_ne_zero {n : ℕ} (p : ℝ) (alpha : ℝ≥0) {lambdaP : ℝ}
    (hlam : 0 ≤ lambdaP) {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, w.ofLp i ≠ 0)
    (dw : EuclideanSpace ℝ (Fin n)) :
    pwdStep p alpha lambdaP w dw =
      TauCeti.proximalMap
        (fun u : EuclideanSpace ℝ (Fin n) ↦
          (((lambdaP / 2) * ∑ i, (optimalAuxWeight p w).ofLp i * (u.ofLp i) ^ 2 : ℝ) : EReal))
        alpha (w - (alpha : ℝ) • dw) := by
  ext i
  rw [pwdStep_apply, pwdStep1D_eq_div_rpow (hw i),
    proximalMap_weighted_sq alpha hlam
      (fun j ↦ by
        rw [optimalAuxWeight_apply, optimalAuxWeight1D_def]
        exact Real.rpow_nonneg (abs_nonneg _) _),
    optimalAuxWeight_apply, optimalAuxWeight1D_def]
  rfl

/-! ### Algorithm 1 zero-invariance and shrinkage factor bounds -/

/-- For `p < 2`, any coordinate with `w.ofLp i = 0` remains `0` after one $p$WD step. -/
theorem pwdStep_apply_eq_zero_of_eq_zero {n : ℕ} {p : ℝ} (hp : p < 2) (alpha lambdaP : ℝ)
    {w : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hw : w.ofLp i = 0)
    (dw : EuclideanSpace ℝ (Fin n)) :
    (pwdStep p alpha lambdaP w dw).ofLp i = 0 := by
  rw [pwdStep_apply, hw, pwdStep1D_zero hp]

/-- For `p < 2`, any coordinate initialized at `w0.ofLp i = 0` remains `0` at every iteration `t`
of `pwdIter`. -/
theorem pwdIter_apply_eq_zero_of_eq_zero {n : ℕ} {p : ℝ} (hp : p < 2) (alpha lambdaP : ℝ)
    (optUpdate : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (sched : ℕ → ℝ) {w0 : EuclideanSpace ℝ (Fin n)} {i : Fin n} (hw0 : w0.ofLp i = 0)
    (t : ℕ) :
    (pwdIter p alpha lambdaP optUpdate sched w0 t).ofLp i = 0 := by
  induction t with
  | zero => simpa using hw0
  | succ t ih =>
    rw [pwdIter_succ]
    exact pwdStep_apply_eq_zero_of_eq_zero hp _ _ ih _

/-- For `0 ≤ alpha` and `0 < lambdaP`, the $p$WD shrinkage factor
`|w|^{2 - p} / (|w|^{2 - p} + \alpha \lambda_p)` lies in `[0, 1]`. -/
theorem pwdStep1D_decay_factor_mem_Icc (p : ℝ) {alpha lambdaP : ℝ} (halpha : 0 ≤ alpha)
    (hlam : 0 < lambdaP) (w : ℝ) :
    |w| ^ (2 - p) / (|w| ^ (2 - p) + alpha * lambdaP) ∈ Set.Icc (0 : ℝ) 1 := by
  have ha : 0 ≤ |w| ^ (2 - p) := Real.rpow_nonneg (abs_nonneg w) _
  have hb : 0 ≤ alpha * lambdaP := mul_nonneg halpha hlam.le
  exact ⟨div_nonneg ha (add_nonneg ha hb),
    div_le_one_of_le₀ (le_add_of_nonneg_right hb) (add_nonneg ha hb)⟩

/-! ### Elastic weight decay and nonzero fixed points -/

/-- Multi-penalty weighted $L_2$ proximal step
`(w - \alpha \delta w) / (1 + \alpha \sum_{k \in s} \lambda_k c_k)`. -/
theorem proximalMap_multiWeighted_sq {ι : Type*} (s : Finset ι) {lambda c : ι → ℝ}
    (hlam : ∀ k ∈ s, 0 ≤ lambda k) (hc : ∀ k ∈ s, 0 ≤ c k) (alpha : ℝ≥0) (w dw : ℝ) :
    TauCeti.proximalMap
        (fun u : ℝ ↦ (((∑ k ∈ s, lambda k * c k) * u ^ 2 / 2 : ℝ) : EReal))
        alpha (w - (alpha : ℝ) * dw) =
      (w - (alpha : ℝ) * dw) / (1 + (alpha : ℝ) * ∑ k ∈ s, lambda k * c k) :=
  proximalMap_half_sq alpha
    (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hlam k hk) (hc k hk))
    (w - (alpha : ℝ) * dw)

/-- The $L_1 + L_2$ elastic weight decay step `elasticPwdStep1D` is the two-term specialization
(`p = ![1, 2]`, `\lambda = ![\lambda_1, \lambda_2]`) of `multiPwdStep1D`. -/
theorem elasticPwdStep1D_eq_multiPwdStep1D (alpha lambda1 lambda2 w dw : ℝ) :
    elasticPwdStep1D alpha lambda1 lambda2 w dw =
      multiPwdStep1D Finset.univ ![1, 2] ![lambda1, lambda2] alpha w dw := by
  rw [elasticPwdStep1D_def, multiPwdStep1D_def, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- For `0 < alpha`, `0 ≤ lambdaP`, and `w` with all coordinates nonzero, `w` is a fixed point of
the gradient-based $p$WD update iff `\nabla \mathcal{L}(w)_i + \lambda_p |w_i|^{p - 2} w_i = 0`
for every coordinate `i`. -/
theorem pwdStep_eq_self_iff_grad_eq_zero {n : ℕ} (p : ℝ) {alpha lambdaP : ℝ}
    (halpha : 0 < alpha) (hlam : 0 ≤ lambdaP)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∀ i, w.ofLp i ≠ 0) :
    pwdStep p alpha lambdaP w (g w) = w ↔
      ∀ i, (g w).ofLp i + lambdaP * |w.ofLp i| ^ (p - 2) * w.ofLp i = 0 := by
  rw [← (WithLp.ofLp_injective (2 : ENNReal)).eq_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [pwdStep_apply, pwdStep1D_eq_div_rpow (hw i)]
  have hr : 0 ≤ |w.ofLp i| ^ (p - 2) := Real.rpow_nonneg (abs_nonneg _) _
  have hd : 0 < 1 + alpha * lambdaP * |w.ofLp i| ^ (p - 2) := by positivity
  rw [div_eq_iff hd.ne']
  constructor
  · intro h
    have hmul : alpha * ((g w).ofLp i + lambdaP * |w.ofLp i| ^ (p - 2) * w.ofLp i) = 0 := by
      linarith
    exact (mul_eq_zero.1 hmul).resolve_left halpha.ne'
  · intro h
    have hmul : alpha * ((g w).ofLp i + lambdaP * |w.ofLp i| ^ (p - 2) * w.ofLp i) = 0 := by
      rw [h, mul_zero]
    linarith

/-! ### Proximal-gradient descent bounds and monotone loss under $p$WD -/

/-- Proximal-gradient step inequality on the convex regularizer `R`: for convex continuous
`R : H → ℝ` and `0 < alpha`,
`R wPlus ≤ R w - ‖wPlus - w‖ ^ 2 / (2 * alpha) - ⟪g w, wPlus - w⟫`. -/
theorem proximalStep_regularizer_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H → H) {R : H → ℝ} (hR_conv : ConvexOn ℝ Set.univ R)
    (hR_cont : Continuous R) {alpha : ℝ≥0} (halpha : 0 < alpha) (w : H) :
    let wPlus := TauCeti.proxGradStep g (fun z ↦ (R z : EReal)) alpha w
    R wPlus ≤ R w - ‖wPlus - w‖ ^ 2 / (2 * alpha) - ⟪g w, wPlus - w⟫ := by
  intro wPlus
  have hpos : (0 : ℝ) < alpha := NNReal.coe_pos.2 halpha
  have hprox : wPlus =
      TauCeti.proximalMap (fun z ↦ (R z : EReal)) alpha (w - (alpha : ℝ) • g w) :=
    TauCeti.proxGradStep_def g (fun z ↦ (R z : EReal)) alpha w
  have hmin := ((proximalMap_coe_eq_iff hR_conv hR_cont halpha (w - (alpha : ℝ) • g w) wPlus).1
    hprox) w
  have hexp1 : ‖wPlus - (w - (alpha : ℝ) • g w)‖ ^ 2 =
      ‖wPlus - w‖ ^ 2 + 2 * (alpha : ℝ) * ⟪g w, wPlus - w⟫ + (alpha : ℝ) ^ 2 * ‖g w‖ ^ 2 := by
    rw [show wPlus - (w - (alpha : ℝ) • g w) = (wPlus - w) + (alpha : ℝ) • g w by abel,
      norm_add_sq_real, real_inner_smul_right, real_inner_comm (wPlus - w) (g w), norm_smul,
      Real.norm_of_nonneg hpos.le, mul_pow]
    ring
  have hexp2 : ‖w - (w - (alpha : ℝ) • g w)‖ ^ 2 = (alpha : ℝ) ^ 2 * ‖g w‖ ^ 2 := by
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hpos.le, mul_pow]
  rw [hexp1, hexp2] at hmin
  have h2a : 2 * (alpha : ℝ) ≠ 0 := by positivity
  have hsplit :
      (‖wPlus - w‖ ^ 2 + 2 * (alpha : ℝ) * ⟪g w, wPlus - w⟫ + (alpha : ℝ) ^ 2 * ‖g w‖ ^ 2) /
          (2 * (alpha : ℝ)) =
        ‖wPlus - w‖ ^ 2 / (2 * (alpha : ℝ)) + ⟪g w, wPlus - w⟫ +
          (alpha : ℝ) ^ 2 * ‖g w‖ ^ 2 / (2 * (alpha : ℝ)) := by
    field_simp
  linarith

/-- Proximal-gradient composite objective descent bound: for `L`-smooth `L_loss` with gradient `g`
and convex continuous `R : H → ℝ`,
`L_loss wPlus + R wPlus ≤ L_loss w + R w - ((1 - alpha * L) / (2 * alpha)) * ‖wPlus - w‖ ^ 2`. -/
theorem proximalStep_composite_descent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L_loss R : H → ℝ} {g : H → H} {L : ℝ}
    (hf : ∀ x, HasFDerivAt L_loss (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hR_conv : ConvexOn ℝ Set.univ R) (hR_cont : Continuous R)
    {alpha : ℝ≥0} (halpha : 0 < alpha) (w : H) :
    let wPlus := TauCeti.proxGradStep g (fun z ↦ (R z : EReal)) alpha w
    L_loss wPlus + R wPlus ≤
      L_loss w + R w - ((1 - (alpha : ℝ) * L) / (2 * alpha)) * ‖wPlus - w‖ ^ 2 := by
  intro wPlus
  have hpos : (0 : ℝ) < alpha := NNReal.coe_pos.2 halpha
  have h2a : 2 * (alpha : ℝ) ≠ 0 := by positivity
  have hR := proximalStep_regularizer_bound g hR_conv hR_cont halpha w
  have hL := TauCeti.apply_le_add_inner_add_div_norm_sq hf hg w wPlus
  have hquad :
      L / 2 * ‖wPlus - w‖ ^ 2 - ‖wPlus - w‖ ^ 2 / (2 * (alpha : ℝ)) =
        -((1 - (alpha : ℝ) * L) / (2 * (alpha : ℝ))) * ‖wPlus - w‖ ^ 2 := by
    field_simp
    ring
  linarith

private lemma biconvexRegularizer1D_optimal_eq {p lambdaP w : ℝ} (hp0 : p ≠ 0) (hp2 : p ≠ 2)
    (hw : w ≠ 0) :
    biconvexRegularizer1D p lambdaP w (optimalAuxWeight1D p w) = lpRegularizer1D p lambdaP w := by
  have habs_pos : 0 < |w| := abs_pos.2 hw
  have hp2_ne : p - 2 ≠ 0 := sub_ne_zero.2 hp2
  rw [biconvexRegularizer1D_def, biconvexKernel_def, optimalAuxWeight1D_def, lpRegularizer1D_def,
    ← sq_abs w, ← Real.rpow_natCast |w| 2, ← Real.rpow_add habs_pos,
    show p - 2 + (2 : ℕ) = p by norm_num, ← Real.rpow_mul habs_pos.le,
    mul_div_cancel₀ _ hp2_ne]
  have hsum : (1 : ℝ) + (2 - p) / p = 2 / p := by
    field_simp
    ring
  calc
    (lambdaP / 2) * (|w| ^ p + ((2 - p) / p) * |w| ^ p) =
        (lambdaP / 2) * ((1 + (2 - p) / p) * |w| ^ p) := by ring
    _ = (lambdaP / 2) * ((2 / p) * |w| ^ p) := by rw [hsum]
    _ = (lambdaP / p) * |w| ^ p := by ring

private lemma lpRegularizer1D_le_biconvexRegularizer1D {p lambdaP w s : ℝ} (hp0 : 0 < p)
    (hp2 : p < 2) (hlam : 0 ≤ lambdaP) (hs : 0 < s) :
    lpRegularizer1D p lambdaP w ≤ biconvexRegularizer1D p lambdaP w s := by
  rw [lpRegularizer1D_def, biconvexRegularizer1D_def, biconvexKernel_def]
  have h2p : 0 < 2 - p := sub_pos.2 hp2
  have hw_sum : p / 2 + (2 - p) / 2 = 1 := by ring
  have hy := Real.geom_mean_le_arith_mean2_weighted (w₁ := p / 2) (w₂ := (2 - p) / 2)
    (p₁ := s * w ^ 2) (p₂ := s ^ (p / (p - 2)))
    (by positivity) (by positivity) (mul_nonneg hs.le (sq_nonneg w))
    (Real.rpow_nonneg hs.le _) hw_sum
  have hgeom : (s * w ^ 2) ^ (p / 2) * (s ^ (p / (p - 2))) ^ ((2 - p) / 2) = |w| ^ p := by
    rw [Real.mul_rpow hs.le (sq_nonneg w), ← Real.rpow_mul hs.le, ← sq_abs w,
      ← Real.rpow_natCast |w| 2, ← Real.rpow_mul (abs_nonneg w),
      show ((2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring,
      mul_right_comm, ← Real.rpow_add hs]
    have hexp : p / 2 + p / (p - 2) * ((2 - p) / 2) = 0 := by
      have hp2_ne : p - 2 ≠ 0 := sub_ne_zero.2 hp2.ne
      field_simp
      ring
    rw [hexp, Real.rpow_zero, one_mul]
  rw [hgeom] at hy
  have hscaled : (2 / p) * |w| ^ p ≤ s * w ^ 2 + ((2 - p) / p) * s ^ (p / (p - 2)) := by
    have hmul := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2 / p)
    have h1 : (2 / p) * ((p / 2) * (s * w ^ 2) + ((2 - p) / 2) * s ^ (p / (p - 2))) =
        s * w ^ 2 + ((2 - p) / p) * s ^ (p / (p - 2)) := by
      field_simp
    linarith
  calc
    (lambdaP / p) * |w| ^ p = (lambdaP / 2) * ((2 / p) * |w| ^ p) := by ring
    _ ≤ (lambdaP / 2) * (s * w ^ 2 + ((2 - p) / p) * s ^ (p / (p - 2))) :=
      mul_le_mul_of_nonneg_left hscaled (div_nonneg hlam zero_le_two)

private lemma pwdStep1D_regularizer_bound {p lambdaP alpha w dw : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hlam : 0 ≤ lambdaP) (halpha : 0 < alpha) :
    let wPlus := pwdStep1D p alpha lambdaP w dw
    lpRegularizer1D p lambdaP wPlus ≤
      lpRegularizer1D p lambdaP w - (wPlus - w) ^ 2 / (2 * alpha) - dw * (wPlus - w) := by
  intro wPlus
  rcases lt_or_eq_of_le hp2 with hp_lt | rfl
  · rcases eq_or_ne w 0 with rfl | hw
    · have hwPlus : wPlus = 0 := pwdStep1D_zero hp_lt alpha lambdaP dw
      simp [hwPlus, hp0.ne']
    · set s := optimalAuxWeight1D p w
      have hs : 0 < s := by
        dsimp only [s]
        rw [optimalAuxWeight1D_def]
        exact Real.rpow_pos_of_pos (abs_pos.2 hw) _
      have hwPlus_eq : wPlus = (w - alpha * dw) / (1 + alpha * lambdaP * s) := by
        dsimp only [wPlus, s]
        rw [pwdStep1D_eq_div_rpow hw, optimalAuxWeight1D_def]
      have h1d := quad_prox_1d_ineq halpha hlam hs.le (w := w - alpha * dw) (z := w)
      dsimp only at h1d
      rw [← hwPlus_eq] at h1d
      have h2a : 2 * alpha ≠ 0 := by positivity
      have hexp1 : (wPlus - (w - alpha * dw)) ^ 2 / (2 * alpha) =
          (wPlus - w) ^ 2 / (2 * alpha) + dw * (wPlus - w) + alpha * dw ^ 2 / 2 := by
        field_simp; ring
      have hexp2 : (w - (w - alpha * dw)) ^ 2 / (2 * alpha) = alpha * dw ^ 2 / 2 := by
        field_simp; ring
      rw [hexp1, hexp2] at h1d
      have hbi_bound : biconvexRegularizer1D p lambdaP wPlus s ≤
          biconvexRegularizer1D p lambdaP w s - (wPlus - w) ^ 2 / (2 * alpha) -
            dw * (wPlus - w) := by
        rw [biconvexRegularizer1D_def, biconvexRegularizer1D_def]
        linarith
      exact (lpRegularizer1D_le_biconvexRegularizer1D hp0 hp_lt hlam hs).trans
        (hbi_bound.trans_eq (by
          dsimp only [s]
          rw [biconvexRegularizer1D_optimal_eq hp0.ne' hp_lt.ne hw]))
  · have hwPlus_eq : wPlus = (w - alpha * dw) / (1 + alpha * lambdaP) :=
      pwdStep1D_two alpha lambdaP w dw
    have h1d := quad_prox_1d_ineq halpha hlam zero_le_one (w := w - alpha * dw) (z := w)
    dsimp only at h1d
    simp only [mul_one] at h1d
    rw [← hwPlus_eq] at h1d
    have h2a : 2 * alpha ≠ 0 := by positivity
    have hexp1 : (wPlus - (w - alpha * dw)) ^ 2 / (2 * alpha) =
        (wPlus - w) ^ 2 / (2 * alpha) + dw * (wPlus - w) + alpha * dw ^ 2 / 2 := by
      field_simp; ring
    have hexp2 : (w - (w - alpha * dw)) ^ 2 / (2 * alpha) = alpha * dw ^ 2 / 2 := by
      field_simp; ring
    rw [hexp1, hexp2] at h1d
    rw [lpRegularizer1D_def, lpRegularizer1D_def, Real.rpow_two, sq_abs, Real.rpow_two, sq_abs]
    linarith

/-- Per-step composite objective descent bound for gradient-based $p$WD (`0 < p ≤ 2`,
`0 < lambdaP`, `0 < alpha`), valid for every `w : EuclideanSpace ℝ (Fin n)` including when some
coordinates vanish. -/
theorem pwd_descent_bound {n : ℕ} {L_loss : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L p lambdaP alpha : ℝ}
    (hf : ∀ x, HasFDerivAt L_loss (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hp0 : 0 < p) (hp2 : p ≤ 2) (hlam : 0 < lambdaP) (halpha : 0 < alpha)
    (w : EuclideanSpace ℝ (Fin n)) :
    let wPlus := pwdStep p alpha lambdaP w (g w)
    L_loss wPlus + lpRegularizer p lambdaP wPlus ≤
      L_loss w + lpRegularizer p lambdaP w - ((1 - alpha * L) / (2 * alpha)) * ‖wPlus - w‖ ^ 2 := by
  intro wPlus
  have hsum : lpRegularizer p lambdaP wPlus ≤
      lpRegularizer p lambdaP w - ‖wPlus - w‖ ^ 2 / (2 * alpha) - ⟪g w, wPlus - w⟫ := by
    rw [lpRegularizer_def, lpRegularizer_def, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_div,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := pwdStep1D_regularizer_bound hp0 hp2 hlam.le halpha
      (w := w.ofLp i) (dw := (g w).ofLp i)
    dsimp only [wPlus] at hi ⊢
    rw [pwdStep_apply]
    have hnorm_i : ‖(pwdStep p alpha lambdaP w (g w) - w).ofLp i‖ ^ 2 =
        (pwdStep1D p alpha lambdaP (w.ofLp i) ((g w).ofLp i) - w.ofLp i) ^ 2 := by
      simp [Real.norm_eq_abs, sq_abs]
    have hdot_i : (pwdStep p alpha lambdaP w (g w) - w).ofLp i * star (g w).ofLp i =
        (g w).ofLp i * (pwdStep1D p alpha lambdaP (w.ofLp i) ((g w).ofLp i) - w.ofLp i) := by
      simp [mul_comm]
    rw [hnorm_i, hdot_i]
    exact hi
  have hL := TauCeti.apply_le_add_inner_add_div_norm_sq hf hg w wPlus
  have h2a : 2 * alpha ≠ 0 := by positivity
  have hquad :
      L / 2 * ‖wPlus - w‖ ^ 2 - ‖wPlus - w‖ ^ 2 / (2 * alpha) =
        -((1 - alpha * L) / (2 * alpha)) * ‖wPlus - w‖ ^ 2 := by
    field_simp
    ring
  linarith

/-- Single-step monotonicity of `L_loss + lpRegularizer p lambdaP` under gradient-based $p$WD
whenever `0 < p ≤ 2`, `0 < lambdaP`, `0 < alpha`, and `alpha * L ≤ 1`. -/
theorem pwd_nonincreasing {n : ℕ} {L_loss : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L p lambdaP alpha : ℝ}
    (hf : ∀ x, HasFDerivAt L_loss (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hp0 : 0 < p) (hp2 : p ≤ 2) (hlam : 0 < lambdaP) (halpha : 0 < alpha)
    (hstep : alpha * L ≤ 1) (w : EuclideanSpace ℝ (Fin n)) :
    L_loss (pwdStep p alpha lambdaP w (g w)) +
        lpRegularizer p lambdaP (pwdStep p alpha lambdaP w (g w)) ≤
      L_loss w + lpRegularizer p lambdaP w := by
  have hdesc := pwd_descent_bound hf hg hp0 hp2 hlam halpha w
  have hnonneg :
      0 ≤ ((1 - alpha * L) / (2 * alpha)) * ‖pwdStep p alpha lambdaP w (g w) - w‖ ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.2 hstep) (by positivity)) (sq_nonneg _)
  linarith

/-- Multi-step monotonicity of `L_loss + lpRegularizer p lambdaP` along `pwdIter` with gradient
updates `optUpdate _ w := g w` whenever `0 < sched (t + 1) * alpha` and
`(sched (t + 1) * alpha) * L ≤ 1` for every step `t`. -/
theorem pwdIter_nonincreasing {n : ℕ} {L_loss : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L p lambdaP alpha : ℝ}
    (hf : ∀ x, HasFDerivAt L_loss (innerSL ℝ (g x)) x)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (hp0 : 0 < p) (hp2 : p ≤ 2) (hlam : 0 < lambdaP)
    (sched : ℕ → ℝ) (hsched_pos : ∀ t, 0 < sched (t + 1) * alpha)
    (hsched_le : ∀ t, (sched (t + 1) * alpha) * L ≤ 1)
    (w0 : EuclideanSpace ℝ (Fin n)) {s t : ℕ} (hst : s ≤ t) :
    let wSeq := pwdIter p alpha lambdaP (fun _ w ↦ g w) sched w0
    L_loss (wSeq t) + lpRegularizer p lambdaP (wSeq t) ≤
      L_loss (wSeq s) + lpRegularizer p lambdaP (wSeq s) := by
  intro wSeq
  induction hst with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hsucc := pwd_nonincreasing hf hg hp0 hp2 hlam (hsched_pos m) (hsched_le m) (wSeq m)
    rw [← pwdIter_succ] at hsucc
    exact hsucc.trans ih

end Papers.arxiv_2404_10824
