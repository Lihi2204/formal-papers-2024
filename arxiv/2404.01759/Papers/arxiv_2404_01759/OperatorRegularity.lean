module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Anouar Bahrouni, Abdelhakim Sahbani, Ariel Salort,
"Maximum principles and moving planes method for the fractional p(x,·)-Laplacian",
arXiv:2404.01759 (v1), https://arxiv.org/abs/2404.01759.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2404.01759/README.md.
-/

public import Papers.arxiv_2404_01759.Defs
public import Papers.arxiv_2404_01759.TechnicalLemmas

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pointwise Principal-Value Well-Definedness and Reflection Invariance

This module formalizes Lemma 2.2 (`\label{def}`) of Bahrouni–Sahbani–Salort, *Maximum principles
and moving planes method for the fractional `p(x, ·)`-Laplacian* (`arXiv:2404.01759v1`), together
with hyperplane-reflection invariance of the tail space and fractional `p(x, ·)`-Laplacian:

1. **Local `C^{1,1}` Taylor estimate and signed-power MVT difference bound**:
   `isLocC11_taylor_remainder` and `abs_signedPow_sub_le`.
2. **Near-diagonal cancellation and exterior integrability**:
   `linearVarPLaplacianIntegrand`, `integrableOn_varPLaplacianIntegrand_sub_linear`,
   `integral_linearVarPLaplacianIntegrand_annulus_eq_zero`, and
   `integrableOn_varPLaplacianIntegrand_compl_ball`.
3. **Lemma 2.2 (`\label{def}`)**:
   `hasVarPLaplacianPV_of_isLocC11_memTailSpace` and
   `hasVarPLaplacianPV_of_isLocC11_memGlobalTailSpace`, proving that for `u ∈ C^{1,1}_{loc}(ℝ^N)`
   belonging to `L_{s p(x,·)}`, the principal-value fractional `p(x, ·)`-Laplacian exists
   pointwise everywhere.
4. **Hyperplane-reflection invariance**:
   `memGlobalTailSpace_reflectedFunDir`, `truncVarPLaplacian_reflectedFunDir`,
   `hasVarPLaplacianPV_reflectedFunDir`, `fracVarPLaplacian_reflectedFunDir`, and their
   first-coordinate specializations (`*reflectedFun`).

## Main declarations

* `Papers.«arxiv-2404.01759».linearVarPLaplacianIntegrand`.
* `Papers.«arxiv-2404.01759».integrableOn_varPLaplacianIntegrand_compl_ball`,
  `Papers.«arxiv-2404.01759».hasVarPLaplacianPV_of_isLocC11_memTailSpace`,
  `Papers.«arxiv-2404.01759».hasVarPLaplacianPV_of_isLocC11_memGlobalTailSpace`.
* `Papers.«arxiv-2404.01759».memGlobalTailSpace_reflectedFunDir`,
  `Papers.«arxiv-2404.01759».truncVarPLaplacian_reflectedFunDir`,
  `Papers.«arxiv-2404.01759».hasVarPLaplacianPV_reflectedFunDir`,
  `Papers.«arxiv-2404.01759».fracVarPLaplacian_reflectedFunDir`.
* `Papers.«arxiv-2404.01759».memGlobalTailSpace_reflectedFun`,
  `Papers.«arxiv-2404.01759».truncVarPLaplacian_reflectedFun`,
  `Papers.«arxiv-2404.01759».hasVarPLaplacianPV_reflectedFun`,
  `Papers.«arxiv-2404.01759».fracVarPLaplacian_reflectedFun`.

## Source correspondence

* `main.tex` (`arXiv:2404.01759v1`):
  * Section 2, Lemma `\ref{def}` (lines 224–290):
    `integrableOn_varPLaplacianIntegrand_compl_ball`,
    `hasVarPLaplacianPV_of_isLocC11_memTailSpace`,
    `hasVarPLaplacianPV_of_isLocC11_memGlobalTailSpace`.
  * Section 3, eq. `\eqref{eq6b}` / lines 488–490:
    `memGlobalTailSpace_reflectedFunDir`, `truncVarPLaplacian_reflectedFunDir`,
    `hasVarPLaplacianPV_reflectedFunDir`, `fracVarPLaplacian_reflectedFunDir`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_01759

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

section RegularityEstimates

variable {N : ℕ}

/-- First-order Taylor approximation to `varPLaplacianIntegrand s p u x y` near the diagonal
`y = x`, replacing `u x - u y` by `(fderiv ℝ u x) (x - y)`. -/
def linearVarPLaplacianIntegrand (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  signedPow (p (x, y)) ((fderiv ℝ u x) (x - y)) / ‖x - y‖ ^ ((N : ℝ) + s * p (x, y))

/-- Definitional formula for `linearVarPLaplacianIntegrand`. -/
theorem linearVarPLaplacianIntegrand_def (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    linearVarPLaplacianIntegrand s p u x y =
      signedPow (p (x, y)) ((fderiv ℝ u x) (x - y)) / ‖x - y‖ ^ ((N : ℝ) + s * p (x, y)) := rfl

private theorem isLocC11_quadratic_bound {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : IsLocC11 u) (x : EuclideanSpace ℝ (Fin N)) :
    ∃ r > 0, r ≤ 1 ∧ ∃ C > 0, ∀ y ∈ Metric.ball x r,
      |(u x - u y) - (fderiv ℝ u x) (x - y)| ≤ C * ‖x - y‖ ^ 2 ∧
        |u x - u y| ≤ C * ‖x - y‖ := by
  obtain ⟨K, t, ht, hlip⟩ := hu.locallyLipschitz x
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp ht
  let r : ℝ := min 1 (δ / 2)
  have hr_pos : 0 < r := lt_min zero_lt_one (half_pos hδ)
  have hr_le_one : r ≤ 1 := min_le_left 1 (δ / 2)
  have hr_lt_δ : r < δ := (min_le_right 1 (δ / 2)).trans_lt (half_lt_self hδ)
  let C : ℝ := (K : ℝ) + ‖fderiv ℝ u x‖ + 1
  have hC_pos : 0 < C := by
    have hK : (0 : ℝ) ≤ K := K.coe_nonneg
    have hf : 0 ≤ ‖fderiv ℝ u x‖ := norm_nonneg _
    positivity
  refine ⟨r, hr_pos, hr_le_one, C, hC_pos, fun y hy ↦ ?_⟩
  have hy_norm : ‖y - x‖ < r := by simpa [dist_eq_norm] using hy
  have hxy_norm : ‖x - y‖ < r := by rwa [norm_sub_rev]
  have hcb_sub : Metric.closedBall x ‖y - x‖ ⊆ t := by
    intro z hz
    apply hsub
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    exact hz.trans_lt (hy_norm.trans hr_lt_δ)
  have hbound_deriv : ∀ z ∈ Metric.closedBall x ‖y - x‖,
      ‖fderiv ℝ u z - fderiv ℝ u x‖ ≤ (K : ℝ) * ‖y - x‖ := by
    intro z hz
    have hlip_zx := hlip (hcb_sub hz) (hsub (Metric.mem_ball_self hδ))
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul K.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg (norm_nonneg _))] at hlip_zx
    have hz_norm : ‖z - x‖ ≤ ‖y - x‖ := by simpa [dist_eq_norm] using hz
    exact hlip_zx.trans (mul_le_mul_of_nonneg_left hz_norm K.coe_nonneg)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z _ ↦ (hu.differentiable z).hasFDerivAt.hasFDerivWithinAt)
    hbound_deriv (convex_closedBall x ‖y - x‖)
    (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.mpr le_rfl)
  rw [Real.norm_eq_abs] at hmvt
  have hquad : |(u x - u y) - (fderiv ℝ u x) (x - y)| ≤ C * ‖x - y‖ ^ 2 := by
    have heq : (u x - u y) - (fderiv ℝ u x) (x - y) =
        -(u y - u x - (fderiv ℝ u x) (y - x)) := by
      rw [show x - y = -(y - x) by abel, map_neg]
      ring
    rw [heq, abs_neg, norm_sub_rev]
    calc
      |u y - u x - (fderiv ℝ u x) (y - x)| ≤ (K : ℝ) * ‖y - x‖ * ‖y - x‖ := hmvt
      _ = (K : ℝ) * ‖y - x‖ ^ 2 := by ring
      _ ≤ C * ‖y - x‖ ^ 2 := by
        have hf : 0 ≤ ‖fderiv ℝ u x‖ := norm_nonneg _
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        dsimp [C]
        linarith
  have hlin : |u x - u y| ≤ C * ‖x - y‖ := by
    have hf_le : |(fderiv ℝ u x) (x - y)| ≤ ‖fderiv ℝ u x‖ * ‖x - y‖ := by
      rw [← Real.norm_eq_abs]
      exact ContinuousLinearMap.le_opNorm _ _
    have h1 : |u x - u y| ≤ (K : ℝ) * ‖y - x‖ * ‖y - x‖ + ‖fderiv ℝ u x‖ * ‖x - y‖ := by
      have hid : u x - u y = -(u y - u x - (fderiv ℝ u x) (y - x)) + (fderiv ℝ u x) (x - y) := by
        rw [show x - y = -(y - x) by abel, map_neg]
        ring
      have htri' : |u x - u y| ≤
          |u y - u x - (fderiv ℝ u x) (y - x)| + |(fderiv ℝ u x) (x - y)| := by
        calc
          |u x - u y| ≤ |-(u y - u x - (fderiv ℝ u x) (y - x))| + |(fderiv ℝ u x) (x - y)| := by
            conv_lhs => rw [hid]
            exact abs_add_le _ _
          _ = |u y - u x - (fderiv ℝ u x) (y - x)| + |(fderiv ℝ u x) (x - y)| := by rw [abs_neg]
      linarith
    rw [norm_sub_rev] at h1
    have hsq_le' : ‖x - y‖ ^ 2 ≤ r * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
    have hK_le' : (K : ℝ) * ‖x - y‖ * ‖x - y‖ ≤ (K : ℝ) * r * ‖x - y‖ := by
      have : (K : ℝ) * ‖x - y‖ * ‖x - y‖ = (K : ℝ) * ‖x - y‖ ^ 2 := by ring
      rw [this]
      calc
        (K : ℝ) * ‖x - y‖ ^ 2 ≤ (K : ℝ) * (r * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left hsq_le' K.coe_nonneg
        _ = (K : ℝ) * r * ‖x - y‖ := by ring
    calc
      |u x - u y| ≤ ((K : ℝ) * r + ‖fderiv ℝ u x‖) * ‖x - y‖ := by linarith
      _ ≤ C * ‖x - y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        dsimp [C]; linarith [mul_le_of_le_one_right K.coe_nonneg hr_le_one]
  exact ⟨hquad, hlin⟩

private theorem abs_signedPow_sub_le {q : ℝ} (hq : 2 < q) (a b : ℝ) :
    |signedPow q a - signedPow q b| ≤ (q - 1) * (max |a| |b|) ^ (q - 2) * |a - b| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := (q - 1) * (max |a| |b|) ^ (q - 2))
    (fun t _ ↦ (hasDerivAt_signedPow hq t).hasDerivWithinAt)
    (fun t ht ↦ ?_) (convex_uIcc a b) Set.right_mem_uIcc Set.left_mem_uIcc
  · simpa only [Real.norm_eq_abs] using hmvt
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < q - 1),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have ht_le : |t| ≤ max |a| |b| := by
      rcases Set.mem_uIcc.mp ht with ⟨hat, htb⟩ | ⟨hbt, hta⟩
      · rw [abs_le]
        refine ⟨?_, htb.trans (le_max_of_le_right (le_abs_self b))⟩
        have h1 : -max |a| |b| ≤ -|a| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le a]
      · rw [abs_le]
        refine ⟨?_, hta.trans (le_max_of_le_left (le_abs_self a))⟩
        have h1 : -max |a| |b| ≤ -|b| := neg_le_neg (le_max_right _ _)
        linarith [neg_abs_le b]
    exact Real.rpow_le_rpow (abs_nonneg t) ht_le (by linarith)

private theorem integrableOn_norm_sub_rpow_ball [NeZero N] {α r : ℝ}
    (hα : -((N : ℝ)) < α) (x : EuclideanSpace ℝ (Fin N)) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ α) (Metric.ball x r) volume := by
  have hN1 : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hint0 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z‖ ^ α)
      (Metric.ball 0 r) volume := by
    have hα' : -α < (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) := by
      rw [finrank_euclideanSpace_fin]
      linarith
    refine MeasureTheory.integrableOn_ball_of_norm_le_rpow
      (C := 1) (α := -α) (r := r) hN1 hα' ?_ ?_
    · refine Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul, neg_neg]
    · exact ((continuous_norm (E := EuclideanSpace ℝ (Fin N))).measurable.pow_const
        α).aestronglyMeasurable
  have hmp : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin N) ↦ x + z) volume volume :=
    MeasureTheory.measurePreserving_add_left volume x
  have hemb : MeasurableEmbedding (fun z : EuclideanSpace ℝ (Fin N) ↦ x + z) :=
    { injective := add_right_injective x
      measurable := (continuous_const.add continuous_id).measurable
      measurableSet_image' := fun s hs ↦ by
        have himg : (fun z : EuclideanSpace ℝ (Fin N) ↦ x + z) '' s =
            (fun y : EuclideanSpace ℝ (Fin N) ↦ -x + y) ⁻¹' s := by
          ext y
          simp only [Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨z, hz, rfl⟩
            simpa [neg_add_cancel_left] using hz
          · intro hy
            exact ⟨-x + y, hy, by simp [add_neg_cancel_left]⟩
        rw [himg]
        exact (continuous_const.add continuous_id).measurable hs }
  have hpre : (fun z : EuclideanSpace ℝ (Fin N) ↦ x + z) ⁻¹' Metric.ball x r = Metric.ball 0 r := by
    ext z
    simp [dist_eq_norm]
  have hint_comp : IntegrableOn
      ((fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ α) ∘ fun z ↦ x + z)
      ((fun z : EuclideanSpace ℝ (Fin N) ↦ x + z) ⁻¹' Metric.ball x r) volume := by
    rw [hpre]
    refine hint0.congr_fun (fun z _ ↦ ?_) measurableSet_ball
    simp [Function.comp_apply]
  exact (hmp.integrableOn_comp_preimage (s := Metric.ball x r)
    (f := fun y : EuclideanSpace ℝ (Fin N) ↦ ‖x - y‖ ^ α) hemb).mp hint_comp

private theorem integrableOn_varPLaplacianIntegrand_sub_linear {s m : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hu : IsLocC11 u) (x : EuclideanSpace ℝ (Fin N)) :
    ∃ r > 0, r ≤ 1 ∧ IntegrableOn
      (fun y ↦ varPLaplacianIntegrand s p u x y - linearVarPLaplacianIntegrand s p u x y)
      (Metric.ball x r) volume := by
  have : NeZero N := hp1.neZero
  obtain ⟨r, hr_pos, hr_le_one, C, hC_pos, hquad_lin⟩ := isLocC11_quadratic_bound hu x
  refine ⟨r, hr_pos, hr_le_one, ?_⟩
  let L : ℝ := C + ‖fderiv ℝ u x‖ + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ ‖fderiv ℝ u x‖ := norm_nonneg _
    positivity
  let K₀ : ℝ := (expUpperBound p - 1) * max 1 (L ^ (expUpperBound p - 2)) * C
  have hK₀_nonneg : 0 ≤ K₀ := by
    have hp_up : 0 < expUpperBound p - 1 := by linarith [hp1.two_lt_expUpperBound]
    positivity
  let expLo : ℝ := expLowerBound p * (1 - s) - (N : ℝ)
  have hexpLo_gt : -((N : ℝ)) < expLo := by
    have hp_lo : 0 < expLowerBound p := lt_trans zero_lt_two hp1.two_lt_expLowerBound
    have hs1 : 0 < 1 - s := sub_pos.mpr hp1.s_lt_one
    dsimp [expLo]
    linarith [mul_pos hp_lo hs1]
  have hint_dom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin N) ↦ K₀ * ‖x - y‖ ^ expLo)
      (Metric.ball x r \ {x}) volume :=
    ((integrableOn_norm_sub_rpow_ball hexpLo_gt x).mono_set Set.sdiff_subset).const_mul K₀
  have hcont_off : ContinuousOn
      (fun y ↦ varPLaplacianIntegrand s p u x y - linearVarPLaplacianIntegrand s p u x y)
      ({x}ᶜ) := by
    have hsub1 : ContinuousOn (fun y ↦ varPLaplacianIntegrand s p u x y) ({x}ᶜ) := by
      intro y hy
      have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      have hp_cont : ContinuousAt (fun z ↦ p (x, z)) y :=
        hp1.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hu_cont : ContinuousAt (fun z ↦ u x - u z) y :=
        continuousAt_const.sub hu.continuous.continuousAt
      have hnum : ContinuousAt (fun z ↦ signedPow (p (x, z)) (u x - u z)) y := by
        have h1 : ContinuousAt (fun z ↦ |u x - u z| ^ (p (x, z) - 2)) y :=
          (hu_cont.abs).rpow (hp_cont.sub continuousAt_const)
            (Or.inr (by linarith [hp1.two_lt (x, y)]))
        exact h1.mul hu_cont
      have hden : ContinuousAt (fun z ↦ ‖x - z‖ ^ ((N : ℝ) + s * p (x, z))) y :=
        ((continuousAt_const.sub continuousAt_id).norm).rpow
          (continuousAt_const.add (continuousAt_const.mul hp_cont))
          (Or.inl (norm_ne_zero_iff.mpr hne))
      have hden_ne : ‖x - y‖ ^ ((N : ℝ) + s * p (x, y)) ≠ 0 :=
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _).ne'
      exact (hnum.div hden hden_ne).continuousWithinAt
    have hsub2 : ContinuousOn (fun y ↦ linearVarPLaplacianIntegrand s p u x y) ({x}ᶜ) := by
      intro y hy
      have hne : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
      have hp_cont : ContinuousAt (fun z ↦ p (x, z)) y :=
        hp1.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hf_cont : ContinuousAt (fun z ↦ (fderiv ℝ u x) (x - z)) y :=
        (fderiv ℝ u x).continuous.continuousAt.comp (continuousAt_const.sub continuousAt_id)
      have hnum : ContinuousAt (fun z ↦ signedPow (p (x, z)) ((fderiv ℝ u x) (x - z))) y := by
        have h1 : ContinuousAt (fun z ↦ |(fderiv ℝ u x) (x - z)| ^ (p (x, z) - 2)) y :=
          (hf_cont.abs).rpow (hp_cont.sub continuousAt_const)
            (Or.inr (by linarith [hp1.two_lt (x, y)]))
        exact h1.mul hf_cont
      have hden : ContinuousAt (fun z ↦ ‖x - z‖ ^ ((N : ℝ) + s * p (x, z))) y :=
        ((continuousAt_const.sub continuousAt_id).norm).rpow
          (continuousAt_const.add (continuousAt_const.mul hp_cont))
          (Or.inl (norm_ne_zero_iff.mpr hne))
      have hden_ne : ‖x - y‖ ^ ((N : ℝ) + s * p (x, y)) ≠ 0 :=
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _).ne'
      exact (hnum.div hden hden_ne).continuousWithinAt
    exact hsub1.sub hsub2
  have hmeas : AEStronglyMeasurable
      (fun y ↦ varPLaplacianIntegrand s p u x y - linearVarPLaplacianIntegrand s p u x y)
      (volume.restrict (Metric.ball x r \ {x})) :=
    (hcont_off.mono fun _ (hy : _ ∈ Metric.ball x r \ {x}) ↦ hy.2).aestronglyMeasurable
      (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
  have hint_sdiff : IntegrableOn
      (fun y ↦ varPLaplacianIntegrand s p u x y - linearVarPLaplacianIntegrand s p u x y)
      (Metric.ball x r \ {x}) volume := by
    refine MeasureTheory.Integrable.mono' hint_dom hmeas ?_
    rw [ae_restrict_iff' (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet]
    refine Eventually.of_forall fun y ⟨hy_ball, hy_ne⟩ ↦ ?_
    obtain ⟨hquad, hlin⟩ := hquad_lin y hy_ball
    have hd_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hy_ne)
    have hd_lt_one : ‖x - y‖ < 1 :=
      (by simpa [dist_eq_norm, norm_sub_rev] using hy_ball : ‖x - y‖ < r).trans_le hr_le_one
    set q : ℝ := p (x, y)
    have hq2 : 2 < q := hp1.two_lt (x, y)
    have hq_lo : expLowerBound p ≤ q := hp1.expLowerBound_le (x, y)
    have hq_hi : q ≤ expUpperBound p := hp1.le_expUpperBound (x, y)
    have hf_le : |(fderiv ℝ u x) (x - y)| ≤ L * ‖x - y‖ := by
      have hf0 : |(fderiv ℝ u x) (x - y)| ≤ ‖fderiv ℝ u x‖ * ‖x - y‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousLinearMap.le_opNorm _ _
      exact hf0.trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) hd_pos.le)
    have hu_le : |u x - u y| ≤ L * ‖x - y‖ :=
      hlin.trans (mul_le_mul_of_nonneg_right
        (by dsimp [L]; linarith [norm_nonneg (fderiv ℝ u x)]) hd_pos.le)
    have hmax_le : max |u x - u y| |(fderiv ℝ u x) (x - y)| ≤ L * ‖x - y‖ := max_le hu_le hf_le
    have hsp_diff := abs_signedPow_sub_le hq2 (u x - u y) ((fderiv ℝ u x) (x - y))
    have hmax_pow : (max |u x - u y| |(fderiv ℝ u x) (x - y)|) ^ (q - 2) ≤
        max 1 (L ^ (expUpperBound p - 2)) * ‖x - y‖ ^ (q - 2) := by
      calc
        (max |u x - u y| |(fderiv ℝ u x) (x - y)|) ^ (q - 2)
            ≤ (L * ‖x - y‖) ^ (q - 2) :=
              Real.rpow_le_rpow (le_trans (abs_nonneg _) (le_max_left _ _)) hmax_le (by linarith)
        _ = L ^ (q - 2) * ‖x - y‖ ^ (q - 2) := Real.mul_rpow hL_pos.le hd_pos.le
        _ ≤ max 1 (L ^ (expUpperBound p - 2)) * ‖x - y‖ ^ (q - 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd_pos.le _)
              rcases le_or_gt L 1 with hL1 | hL1
              · exact (Real.rpow_le_one hL_pos.le hL1 (by linarith)).trans (le_max_left _ _)
              · exact (Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)).trans
                  (le_max_right _ _)
    have hnum_le : |signedPow q (u x - u y) - signedPow q ((fderiv ℝ u x) (x - y))| ≤
        K₀ * ‖x - y‖ ^ q := by
      have hq_sub : 0 ≤ q - 1 := by linarith
      have hq_sub_hi : q - 1 ≤ expUpperBound p - 1 := by linarith
      have hp_up_pos : 0 < expUpperBound p - 1 := by linarith [hp1.two_lt_expUpperBound]
      have hpow_q : ‖x - y‖ ^ (q - 2) * ‖x - y‖ ^ 2 = ‖x - y‖ ^ q := by
        rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_add hd_pos]
        congr 1; ring
      calc
        |signedPow q (u x - u y) - signedPow q ((fderiv ℝ u x) (x - y))|
            ≤ (q - 1) * (max |u x - u y| |(fderiv ℝ u x) (x - y)|) ^ (q - 2) *
                |(u x - u y) - (fderiv ℝ u x) (x - y)| := hsp_diff
        _ ≤ (expUpperBound p - 1) * (max 1 (L ^ (expUpperBound p - 2)) * ‖x - y‖ ^ (q - 2)) *
              (C * ‖x - y‖ ^ 2) := by
              refine mul_le_mul ?_ hquad (abs_nonneg _) (by positivity)
              exact mul_le_mul hq_sub_hi hmax_pow
                (Real.rpow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by linarith)
        _ = K₀ * (‖x - y‖ ^ (q - 2) * ‖x - y‖ ^ 2) := by dsimp [K₀]; ring
        _ = K₀ * ‖x - y‖ ^ q := by rw [hpow_q]
    have hden_pos : 0 < ‖x - y‖ ^ ((N : ℝ) + s * q) := Real.rpow_pos_of_pos hd_pos _
    rw [Real.norm_eq_abs, varPLaplacianIntegrand_def, linearVarPLaplacianIntegrand_def, ← sub_div,
      abs_div, abs_of_pos hden_pos]
    have hexp_eq : q - ((N : ℝ) + s * q) = q * (1 - s) - (N : ℝ) := by ring
    have hexp_ge : expLo ≤ q * (1 - s) - (N : ℝ) := by
      have hs1 : 0 ≤ 1 - s := (sub_pos.mpr hp1.s_lt_one).le
      dsimp [expLo]
      linarith [mul_le_mul_of_nonneg_right hq_lo hs1]
    calc
      |signedPow q (u x - u y) - signedPow q ((fderiv ℝ u x) (x - y))| /
          ‖x - y‖ ^ ((N : ℝ) + s * q)
          ≤ (K₀ * ‖x - y‖ ^ q) / ‖x - y‖ ^ ((N : ℝ) + s * q) :=
            div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ = K₀ * ‖x - y‖ ^ (q * (1 - s) - (N : ℝ)) := by
            rw [mul_div_assoc, ← Real.rpow_sub hd_pos, hexp_eq]
      _ ≤ K₀ * ‖x - y‖ ^ expLo := by
            refine mul_le_mul_of_nonneg_left ?_ hK₀_nonneg
            exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd_lt_one.le hexp_ge
  have hae_set : Metric.ball x r =ᵐ[volume] Metric.ball x r \ {x} := by
    have hne_ae : ∀ᵐ y ∂volume, y ≠ x := by
      rw [ae_iff]
      simp
    filter_upwards [hne_ae] with y hy
    simp [hy]
  exact hint_sdiff.congr_set_ae hae_set

private theorem integral_linearVarPLaplacianIntegrand_annulus_eq_zero {s : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (ε r : ℝ) :
    ∫ y in Metric.ball x r \ Metric.ball x ε, linearVarPLaplacianIntegrand s p u x y = 0 := by
  let φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun y ↦ (2 : ℝ) • x - y
  have hφ_mp : MeasurePreserving φ volume volume :=
    (MeasureTheory.measurePreserving_add_left volume ((2 : ℝ) • x)).comp
      (LinearIsometryEquiv.neg ℝ).measurePreserving
  have hφ_inv : Function.Involutive φ := fun y ↦ by
    dsimp [φ]
    abel
  have hφ_emb : MeasurableEmbedding φ :=
    ({ toFun := φ
       invFun := φ
       left_inv := hφ_inv
       right_inv := hφ_inv
       continuous_toFun := continuous_const.sub continuous_id
       continuous_invFun := continuous_const.sub continuous_id } :
      EuclideanSpace ℝ (Fin N) ≃ₜ EuclideanSpace ℝ (Fin N)).measurableEmbedding
  have hpre : φ ⁻¹' (Metric.ball x r \ Metric.ball x ε) = Metric.ball x r \ Metric.ball x ε := by
    ext y
    have hnorm : ‖φ y - x‖ = ‖y - x‖ := by
      have hid : φ y - x = -(y - x) := by
        dsimp [φ]
        rw [two_smul]
        abel
      rw [hid, norm_neg]
    simp [dist_eq_norm, hnorm]
  have hodd : ∀ y, linearVarPLaplacianIntegrand s p u x (φ y) =
      -linearVarPLaplacianIntegrand s p u x y := by
    intro y
    have hdiff : x - φ y = -(x - y) := by
      dsimp [φ]
      rw [two_smul]
      abel
    have hp_eq : p (x, φ y) = p (x, y) :=
      hp2.eq_of_norm_sub_eq (by rw [hdiff, norm_neg])
    simp only [linearVarPLaplacianIntegrand_def, hp_eq, hdiff, norm_neg, map_neg, signedPow_neg,
      neg_div]
  have hchange := hφ_mp.setIntegral_preimage_emb hφ_emb
    (linearVarPLaplacianIntegrand s p u x) (Metric.ball x r \ Metric.ball x ε)
  rw [hpre] at hchange
  have hneg : ∫ y in Metric.ball x r \ Metric.ball x ε, linearVarPLaplacianIntegrand s p u x (φ y) =
      -(∫ y in Metric.ball x r \ Metric.ball x ε, linearVarPLaplacianIntegrand s p u x y) := by
    simp_rw [hodd]
    exact MeasureTheory.integral_neg _
  linarith

/-- Exterior integrability of `varPLaplacianIntegrand s p u x` on `(Metric.ball x ε)ᶜ` for every
`ε > 0` when `(P₁)` holds, `u` is continuous, and `MemTailSpace s p x u` holds. -/
theorem integrableOn_varPLaplacianIntegrand_compl_ball {s m : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hu_cont : Continuous u)
    {x : EuclideanSpace ℝ (Fin N)} (hu_tail : MemTailSpace s p x u)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (varPLaplacianIntegrand s p u x) (Metric.ball x ε)ᶜ volume := by
  let R : ℝ := max 2 ε
  have hR_ge2 : 2 ≤ R := le_max_left 2 ε
  have hε_le_R : ε ≤ R := le_max_right 2 ε
  have hsplit : (Metric.ball x ε)ᶜ =
      (Metric.ball x R \ Metric.ball x ε) ∪ (Metric.ball x R)ᶜ := by
    ext y
    simp only [Set.mem_compl_iff, Metric.mem_ball, Set.mem_union, Set.mem_sdiff, not_lt]
    constructor
    · intro hy
      by_cases hyR : dist y x < R
      · exact Or.inl ⟨hyR, hy⟩
      · exact Or.inr (le_of_not_gt hyR)
    · rintro (⟨_, hy⟩ | hyR)
      · exact hy
      · exact hε_le_R.trans hyR
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hcomp : IsCompact (Metric.closedBall x R \ Metric.ball x ε) :=
      (isCompact_closedBall x R).diff Metric.isOpen_ball
    have hcont : ContinuousOn (varPLaplacianIntegrand s p u x)
        (Metric.closedBall x R \ Metric.ball x ε) := by
      intro y hy
      have hd_pos : 0 < ‖x - y‖ := by
        have hge : ε ≤ dist y x := by simpa [Metric.mem_ball] using hy.2
        rw [dist_eq_norm, norm_sub_rev] at hge
        exact hε.trans_le hge
      have hp_cont : ContinuousAt (fun z ↦ p (x, z)) y :=
        hp1.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hu_cont' : ContinuousAt (fun z ↦ u x - u z) y :=
        continuousAt_const.sub hu_cont.continuousAt
      have hnum : ContinuousAt (fun z ↦ signedPow (p (x, z)) (u x - u z)) y := by
        have h1 : ContinuousAt (fun z ↦ |u x - u z| ^ (p (x, z) - 2)) y :=
          (hu_cont'.abs).rpow (hp_cont.sub continuousAt_const)
            (Or.inr (by linarith [hp1.two_lt (x, y)]))
        exact h1.mul hu_cont'
      have hden : ContinuousAt (fun z ↦ ‖x - z‖ ^ ((N : ℝ) + s * p (x, z))) y :=
        ((continuousAt_const.sub continuousAt_id).norm).rpow
          (continuousAt_const.add (continuousAt_const.mul hp_cont))
          (Or.inl hd_pos.ne')
      exact (hnum.div hden (Real.rpow_pos_of_pos hd_pos _).ne').continuousWithinAt
    exact (hcont.integrableOn_compact hcomp).mono_set
      (Set.sdiff_subset_sdiff_left Metric.ball_subset_closedBall)
  · obtain ⟨C_rem, hC_rem_pos, hC_rem⟩ := inf_kernel_weight_pos hp1 x
    let C₁ : ℝ := (2 : ℝ) ^ (expUpperBound p - 1) * max 1 (|u x| ^ (expUpperBound p - 1)) *
      (2 : ℝ) ^ (((N : ℝ) + s * expLowerBound p) / 2)
    let C₂ : ℝ := (2 : ℝ) ^ (expUpperBound p - 1) / C_rem
    let dom : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
      C₁ * ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (-(((N : ℝ) + s * expLowerBound p) / 2)) +
        C₂ * (|u y| ^ (p (x, y) - 1) / (1 + ‖y‖ ^ ((N : ℝ) + s * p (x, y))))
    have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
        C₁ * ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (-(((N : ℝ) + s * expLowerBound p) / 2))) volume := by
      have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) <
          (N : ℝ) + s * expLowerBound p := by
        rw [finrank_euclideanSpace_fin]
        have hs : 0 < s := hp1.s_pos
        have hp_lo : 0 < expLowerBound p := lt_trans zero_lt_two hp1.two_lt_expLowerBound
        linarith [mul_pos hs hp_lo]
      have hint_base : Integrable (fun z : EuclideanSpace ℝ (Fin N) ↦
          ((1 : ℝ) + ‖z‖ ^ 2) ^ (-((N : ℝ) + s * expLowerBound p) / 2)) volume :=
        integrable_rpow_neg_one_add_norm_sq hfin
      have hshift : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
          ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (-(((N : ℝ) + s * expLowerBound p) / 2))) volume := by
        have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin N) ↦ x - y) volume volume :=
          (MeasureTheory.measurePreserving_add_left volume x).comp
            (LinearIsometryEquiv.neg ℝ).measurePreserving
        have hcomp := hmp.integrable_comp_of_integrable hint_base
        refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
        simp only [Function.comp_apply]
        congr 1; ring
      exact hshift.const_mul C₁
    have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
        C₂ * (|u y| ^ (p (x, y) - 1) / (1 + ‖y‖ ^ ((N : ℝ) + s * p (x, y))))) volume :=
      hu_tail.integrable.const_mul C₂
    have hint_dom : IntegrableOn dom (Metric.ball x R)ᶜ volume :=
      (hint1.add hint2).integrableOn
    have hcont_ext : ContinuousOn (varPLaplacianIntegrand s p u x) (Metric.ball x R)ᶜ := by
      intro y hy
      have hd_pos : 0 < ‖x - y‖ := by
        have hge : R ≤ dist y x := by simpa [Metric.mem_ball] using hy
        rw [dist_eq_norm, norm_sub_rev] at hge
        exact zero_lt_two.trans_le (hR_ge2.trans hge)
      have hp_cont : ContinuousAt (fun z ↦ p (x, z)) y :=
        hp1.continuous.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hu_cont' : ContinuousAt (fun z ↦ u x - u z) y :=
        continuousAt_const.sub hu_cont.continuousAt
      have hnum : ContinuousAt (fun z ↦ signedPow (p (x, z)) (u x - u z)) y := by
        have h1 : ContinuousAt (fun z ↦ |u x - u z| ^ (p (x, z) - 2)) y :=
          (hu_cont'.abs).rpow (hp_cont.sub continuousAt_const)
            (Or.inr (by linarith [hp1.two_lt (x, y)]))
        exact h1.mul hu_cont'
      have hden : ContinuousAt (fun z ↦ ‖x - z‖ ^ ((N : ℝ) + s * p (x, z))) y :=
        ((continuousAt_const.sub continuousAt_id).norm).rpow
          (continuousAt_const.add (continuousAt_const.mul hp_cont))
          (Or.inl hd_pos.ne')
      exact (hnum.div hden (Real.rpow_pos_of_pos hd_pos _).ne').continuousWithinAt
    refine MeasureTheory.Integrable.mono' hint_dom
      (hcont_ext.aestronglyMeasurable Metric.isOpen_ball.isClosed_compl.measurableSet) ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.isClosed_compl.measurableSet]
    refine Eventually.of_forall fun y hy ↦ ?_
    have hd_gt1 : 1 < ‖x - y‖ := by
      have hge : R ≤ dist y x := by simpa [Metric.mem_ball] using hy
      rw [dist_eq_norm, norm_sub_rev] at hge
      exact lt_of_lt_of_le one_lt_two (hR_ge2.trans hge)
    set q : ℝ := p (x, y)
    have hq2 : 2 < q := hp1.two_lt (x, y)
    have hq_lo : expLowerBound p ≤ q := hp1.expLowerBound_le (x, y)
    have hq_hi : q ≤ expUpperBound p := hp1.le_expUpperBound (x, y)
    have hnum_bound : |u x - u y| ^ (q - 1) ≤
        (2 : ℝ) ^ (expUpperBound p - 1) * (|u x| ^ (q - 1) + |u y| ^ (q - 1)) := by
      have htri : |u x - u y| ≤ 2 * max |u x| |u y| := by
        have h1 : |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
        linarith [le_max_left |u x| |u y|, le_max_right |u x| |u y|]
      have hpow1 : |u x - u y| ^ (q - 1) ≤ (2 : ℝ) ^ (q - 1) * (max |u x| |u y|) ^ (q - 1) := by
        calc
          |u x - u y| ^ (q - 1) ≤ (2 * max |u x| |u y|) ^ (q - 1) :=
            Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)
          _ = (2 : ℝ) ^ (q - 1) * (max |u x| |u y|) ^ (q - 1) :=
            Real.mul_rpow zero_le_two (le_trans (abs_nonneg _) (le_max_left _ _))
      have hpow2 : (2 : ℝ) ^ (q - 1) ≤ (2 : ℝ) ^ (expUpperBound p - 1) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hmax_pow : (max |u x| |u y|) ^ (q - 1) ≤ |u x| ^ (q - 1) + |u y| ^ (q - 1) := by
        rcases le_total |u x| |u y| with hxy | hyx
        · rw [max_eq_right hxy]
          linarith [Real.rpow_nonneg (abs_nonneg (u x)) (q - 1)]
        · rw [max_eq_left hyx]
          linarith [Real.rpow_nonneg (abs_nonneg (u y)) (q - 1)]
      calc
        |u x - u y| ^ (q - 1) ≤ (2 : ℝ) ^ (q - 1) * (max |u x| |u y|) ^ (q - 1) := hpow1
        _ ≤ (2 : ℝ) ^ (expUpperBound p - 1) * (|u x| ^ (q - 1) + |u y| ^ (q - 1)) :=
          mul_le_mul hpow2 hmax_pow
            (Real.rpow_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) _) (by positivity)
    have hux_pow : |u x| ^ (q - 1) ≤ max 1 (|u x| ^ (expUpperBound p - 1)) := by
      rcases le_or_gt |u x| 1 with hx1 | hx1
      · exact (Real.rpow_le_one (abs_nonneg _) hx1 (by linarith)).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)).trans (le_max_right _ _)
    set α₀ : ℝ := (N : ℝ) + s * expLowerBound p
    have hα₀_pos : 0 < α₀ := by
      have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hp1.dim_pos
      have hs : 0 < s := hp1.s_pos
      have hp_lo : 0 < expLowerBound p := lt_trans zero_lt_two hp1.two_lt_expLowerBound
      positivity
    have hα_ge : α₀ ≤ (N : ℝ) + s * q := by
      dsimp [α₀]
      linarith [mul_le_mul_of_nonneg_left hq_lo hp1.s_pos.le]
    have hterm1 : |u x| ^ (q - 1) / ‖x - y‖ ^ ((N : ℝ) + s * q) ≤
        max 1 (|u x| ^ (expUpperBound p - 1)) * (2 : ℝ) ^ (α₀ / 2) *
          ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (-(α₀ / 2)) := by
      have hden_ge : ‖x - y‖ ^ α₀ ≤ ‖x - y‖ ^ ((N : ℝ) + s * q) :=
        Real.rpow_le_rpow_of_exponent_le hd_gt1.le hα_ge
      have h1_sq : (1 : ℝ) + ‖x - y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 := by nlinarith
      have hbr_le : ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (α₀ / 2) ≤ (2 : ℝ) ^ (α₀ / 2) * ‖x - y‖ ^ α₀ := by
        calc
          ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (α₀ / 2)
              ≤ (2 * ‖x - y‖ ^ 2) ^ (α₀ / 2) :=
                Real.rpow_le_rpow (by positivity) h1_sq (by positivity)
          _ = (2 : ℝ) ^ (α₀ / 2) * (‖x - y‖ ^ (2 : ℕ)) ^ (α₀ / 2) :=
                Real.mul_rpow zero_le_two (sq_nonneg _)
          _ = (2 : ℝ) ^ (α₀ / 2) * (‖x - y‖ ^ (2 : ℝ)) ^ (α₀ / 2) := by
                rw [← Real.rpow_natCast ‖x - y‖ 2, Nat.cast_ofNat]
          _ = (2 : ℝ) ^ (α₀ / 2) * ‖x - y‖ ^ α₀ := by
                rw [← Real.rpow_mul (norm_nonneg _)]
                congr 2; ring
      have hinv_le : 1 / ‖x - y‖ ^ ((N : ℝ) + s * q) ≤
          (2 : ℝ) ^ (α₀ / 2) * ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (-(α₀ / 2)) := by
        rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _) (by positivity)]
        calc
          1 * ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (α₀ / 2) ≤ (2 : ℝ) ^ (α₀ / 2) * ‖x - y‖ ^ α₀ := by
            simpa using hbr_le
          _ ≤ (2 : ℝ) ^ (α₀ / 2) * ‖x - y‖ ^ ((N : ℝ) + s * q) :=
            mul_le_mul_of_nonneg_left hden_ge (by positivity)
      calc
        |u x| ^ (q - 1) / ‖x - y‖ ^ ((N : ℝ) + s * q)
            = |u x| ^ (q - 1) * (1 / ‖x - y‖ ^ ((N : ℝ) + s * q)) := div_eq_mul_one_div _ _
        _ ≤ max 1 (|u x| ^ (expUpperBound p - 1)) *
              ((2 : ℝ) ^ (α₀ / 2) * ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (-(α₀ / 2))) :=
            mul_le_mul hux_pow hinv_le (by positivity) (by positivity)
        _ = max 1 (|u x| ^ (expUpperBound p - 1)) * (2 : ℝ) ^ (α₀ / 2) *
              ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (-(α₀ / 2)) := by ring
    have hrem : C_rem ≤ ‖x - y‖ ^ ((N : ℝ) + s * q) / (1 + ‖y‖ ^ ((N : ℝ) + s * q)) :=
      hC_rem y hd_gt1
    have hterm2 : |u y| ^ (q - 1) / ‖x - y‖ ^ ((N : ℝ) + s * q) ≤
        (1 / C_rem) * (|u y| ^ (q - 1) / (1 + ‖y‖ ^ ((N : ℝ) + s * q))) := by
      have hden1 : 0 < 1 + ‖y‖ ^ ((N : ℝ) + s * q) := by positivity
      have hden2 : 0 < ‖x - y‖ ^ ((N : ℝ) + s * q) := Real.rpow_pos_of_pos (by positivity) _
      rw [le_div_iff₀ hden1] at hrem
      have hinv_rem : 1 / ‖x - y‖ ^ ((N : ℝ) + s * q) ≤
          (1 / C_rem) * (1 / (1 + ‖y‖ ^ ((N : ℝ) + s * q))) := by
        rw [one_div_mul_one_div, div_le_div_iff₀ hden2 (mul_pos hC_rem_pos hden1)]
        linarith
      calc
        |u y| ^ (q - 1) / ‖x - y‖ ^ ((N : ℝ) + s * q)
            = |u y| ^ (q - 1) * (1 / ‖x - y‖ ^ ((N : ℝ) + s * q)) := div_eq_mul_one_div _ _
        _ ≤ |u y| ^ (q - 1) * ((1 / C_rem) * (1 / (1 + ‖y‖ ^ ((N : ℝ) + s * q)))) :=
            mul_le_mul_of_nonneg_left hinv_rem (Real.rpow_nonneg (abs_nonneg _) _)
        _ = (1 / C_rem) * (|u y| ^ (q - 1) / (1 + ‖y‖ ^ ((N : ℝ) + s * q))) := by ring
    have hden_pos : 0 < ‖x - y‖ ^ ((N : ℝ) + s * q) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.norm_eq_abs, varPLaplacianIntegrand_def, abs_div, abs_signedPow (one_lt_two.trans hq2),
      abs_of_pos hden_pos]
    calc
      |u x - u y| ^ (q - 1) / ‖x - y‖ ^ ((N : ℝ) + s * q)
          ≤ ((2 : ℝ) ^ (expUpperBound p - 1) * (|u x| ^ (q - 1) + |u y| ^ (q - 1))) /
              ‖x - y‖ ^ ((N : ℝ) + s * q) :=
            div_le_div_of_nonneg_right hnum_bound hden_pos.le
      _ = (2 : ℝ) ^ (expUpperBound p - 1) *
            (|u x| ^ (q - 1) / ‖x - y‖ ^ ((N : ℝ) + s * q) +
              |u y| ^ (q - 1) / ‖x - y‖ ^ ((N : ℝ) + s * q)) := by ring
      _ ≤ (2 : ℝ) ^ (expUpperBound p - 1) *
            (max 1 (|u x| ^ (expUpperBound p - 1)) * (2 : ℝ) ^ (α₀ / 2) *
                ((1 : ℝ) + ‖x - y‖ ^ 2) ^ (-(α₀ / 2)) +
              (1 / C_rem) * (|u y| ^ (q - 1) / (1 + ‖y‖ ^ ((N : ℝ) + s * q)))) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (by positivity)
      _ = dom y := by dsimp [dom, C₁, C₂]; ring

/-- Lemma 2.2 (`\label{def}`): under `(P₁)` and `(P₂)`, if `u ∈ C^{1,1}_{loc}(ℝ^N)` belongs to
`MemTailSpace s p x`, then the principal-value fractional `p(x, ·)`-Laplacian exists at `x`. -/
theorem hasVarPLaplacianPV_of_isLocC11_memTailSpace {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    (hu_reg : IsLocC11 u) {x : EuclideanSpace ℝ (Fin N)}
    (hu_tail : MemTailSpace s p x u) :
    HasVarPLaplacianPV s p u x := by
  refine ⟨fun ε hε ↦
    integrableOn_varPLaplacianIntegrand_compl_ball hp1 hu_reg.continuous hu_tail hε, ?_⟩
  obtain ⟨r, hr_pos, _, hint_near⟩ := integrableOn_varPLaplacianIntegrand_sub_linear hp1 hu_reg x
  have hint_ext : IntegrableOn (varPLaplacianIntegrand s p u x) (Metric.ball x r)ᶜ volume :=
    integrableOn_varPLaplacianIntegrand_compl_ball hp1 hu_reg.continuous hu_tail hr_pos
  let f_diff : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    varPLaplacianIntegrand s p u x y - linearVarPLaplacianIntegrand s p u x y
  let L_in : ℝ := ∫ y in Metric.ball x r \ {x}, f_diff y
  let L_out : ℝ := ∫ y in (Metric.ball x r)ᶜ, varPLaplacianIntegrand s p u x y
  refine ⟨L_in + L_out, ?_⟩
  have hev_eq : truncVarPLaplacian s p u x =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun ε : ℝ ↦
        (∫ y in Metric.ball x r \ {x}, (Metric.ball x r \ Metric.ball x ε).indicator f_diff y) +
          L_out := by
    filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt_r : ε < r := hε.2
    have hsplit_set : (Metric.ball x ε)ᶜ =
        (Metric.ball x r \ Metric.ball x ε) ∪ (Metric.ball x r)ᶜ := by
      ext y
      simp only [Set.mem_compl_iff, Metric.mem_ball, Set.mem_union, Set.mem_sdiff, not_lt]
      constructor
      · intro hy
        by_cases hyr : dist y x < r
        · exact Or.inl ⟨hyr, hy⟩
        · exact Or.inr (le_of_not_gt hyr)
      · rintro (⟨_, hy⟩ | hyr)
        · exact hy
        · exact hε_lt_r.le.trans hyr
    have hdisj : Disjoint (Metric.ball x r \ Metric.ball x ε) (Metric.ball x r)ᶜ :=
      disjoint_compl_right.mono_left Set.sdiff_subset
    have hint_compl_ε : IntegrableOn (varPLaplacianIntegrand s p u x) (Metric.ball x ε)ᶜ volume :=
      integrableOn_varPLaplacianIntegrand_compl_ball hp1 hu_reg.continuous hu_tail hε_pos
    have hint_ann : IntegrableOn (varPLaplacianIntegrand s p u x)
        (Metric.ball x r \ Metric.ball x ε) volume :=
      hint_compl_ε.mono_set (by rw [hsplit_set]; exact Set.subset_union_left)
    have hmeas_ann : MeasurableSet (Metric.ball x r \ Metric.ball x ε) :=
      measurableSet_ball.diff measurableSet_ball
    have hint_lin_ann : IntegrableOn (linearVarPLaplacianIntegrand s p u x)
        (Metric.ball x r \ Metric.ball x ε) volume := by
      have h1 : IntegrableOn f_diff (Metric.ball x r \ Metric.ball x ε) volume :=
        hint_near.mono_set Set.sdiff_subset
      exact (hint_ann.sub h1).congr_fun (fun y _ ↦ sub_sub_self _ _) hmeas_ann
    rw [truncVarPLaplacian_def, hsplit_set,
      MeasureTheory.setIntegral_union hdisj Metric.isOpen_ball.isClosed_compl.measurableSet
        hint_ann hint_ext]
    have hann_eq : ∫ y in Metric.ball x r \ Metric.ball x ε, varPLaplacianIntegrand s p u x y =
        ∫ y in Metric.ball x r \ Metric.ball x ε, f_diff y := by
      have hsub := MeasureTheory.integral_sub hint_ann hint_lin_ann
      rw [integral_linearVarPLaplacianIntegrand_annulus_eq_zero hp2 u x ε r, sub_zero] at hsub
      exact hsub.symm
    have hsub_sdiff : Metric.ball x r \ Metric.ball x ε ⊆ Metric.ball x r \ {x} := by
      intro y hy
      refine ⟨hy.1, ?_⟩
      intro hyx
      subst hyx
      exact hy.2 (Metric.mem_ball_self hε_pos)
    rw [hann_eq]
    congr 1
    rw [MeasureTheory.setIntegral_indicator (measurableSet_ball.diff measurableSet_ball),
      Set.inter_eq_right.mpr hsub_sdiff]
  refine Tendsto.congr' hev_eq.symm (Tendsto.add_const L_out ?_)
  have hint_near_sdiff : IntegrableOn f_diff (Metric.ball x r \ {x}) volume :=
    hint_near.mono_set Set.sdiff_subset
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ |f_diff y|) ?_ ?_ hint_near_sdiff.abs ?_
  · refine Eventually.of_forall fun ε ↦ ?_
    exact hint_near_sdiff.aestronglyMeasurable.indicator
      (measurableSet_ball.diff measurableSet_ball)
  · classical
    refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, Set.indicator_apply]
    split_ifs <;> simp
  · rw [ae_restrict_iff' (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet]
    refine Eventually.of_forall fun y ⟨hy_ball, hy_ne⟩ ↦ ?_
    have hd_pos : 0 < dist y x := dist_pos.mpr hy_ne
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT hd_pos] with ε hε
    have hy_mem : y ∈ Metric.ball x r \ Metric.ball x ε :=
      ⟨hy_ball, by simpa [Metric.mem_ball] using not_lt.mpr hε.2.le⟩
    exact (Set.indicator_of_mem hy_mem f_diff).symm

/-- Global version of Lemma 2.2 (`\label{def}`): if `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ MemGlobalTailSpace`,
then `HasVarPLaplacianPV s p u x` holds for every `x ∈ ℝ^N`. -/
theorem hasVarPLaplacianPV_of_isLocC11_memGlobalTailSpace {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasVarPLaplacianPV s p u x :=
  hasVarPLaplacianPV_of_isLocC11_memTailSpace hp1 hp2 hu_reg (hu_tail x)

end RegularityEstimates

/-! ### Hyperplane-Reflection Invariance of Tail Space and Operator -/

section ReflectionInvariance

variable {N : ℕ}

private def homeomorph_reflectDir {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ) :
    EuclideanSpace ℝ (Fin N) ≃ₜ EuclideanSpace ℝ (Fin N) where
  toFun := reflectDir ν lam
  invFun := reflectDir ν lam
  left_inv := reflectDir_involutive hν lam
  right_inv := reflectDir_involutive hν lam
  continuous_toFun := (isometry_reflectDir hν lam).continuous
  continuous_invFun := (isometry_reflectDir hν lam).continuous

private theorem measurableEmbedding_reflectDir {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    (lam : ℝ) : MeasurableEmbedding (reflectDir ν lam) :=
  (homeomorph_reflectDir hν lam).measurableEmbedding

/-- `MemGlobalTailSpace` is invariant under reflection across any hyperplane with unit normal. -/
theorem memGlobalTailSpace_reflectedFunDir {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    (hu_tail : MemGlobalTailSpace s p u)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ) :
    MemGlobalTailSpace s p (reflectedFunDir ν lam u) := by
  intro x
  have hmp := measurePreserving_reflectDir hν lam
  have hemb := measurableEmbedding_reflectDir hν lam
  set x' : EuclideanSpace ℝ (Fin N) := reflectDir ν lam x
  have hloc_ref : LocallyIntegrable (reflectedFunDir ν lam u) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    have hK_img : IsCompact (reflectDir ν lam '' K) :=
      (homeomorph_reflectDir hν lam).isCompact_image.mpr hK
    have hint_img : IntegrableOn u (reflectDir ν lam '' K) volume :=
      (hu_tail x').locallyIntegrable.integrableOn_isCompact hK_img
    have hpre : reflectDir ν lam ⁻¹' (reflectDir ν lam '' K) = K :=
      (reflectDir_involutive hν lam).bijective.injective.preimage_image K
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage hemb).mpr hint_img
  refine ⟨hloc_ref, ?_⟩
  · let M : ℝ := 3 + 2 * |lam|
    have hM_ge3 : 3 ≤ M := by dsimp [M]; linarith [abs_nonneg lam]
    let αMax : ℝ := (N : ℝ) + s * expUpperBound p
    let C : ℝ := 1 + (2 * M) ^ αMax
    have hC_pos : 0 < C := by positivity
    have h_int_ref : Integrable (fun y : EuclideanSpace ℝ (Fin N) ↦
        |u (reflectDir ν lam y)| ^ (p (x', reflectDir ν lam y) - 1) /
          (1 + ‖reflectDir ν lam y‖ ^ ((N : ℝ) + s * p (x', reflectDir ν lam y)))) volume :=
      hmp.integrable_comp_of_integrable (hu_tail x').integrable
    refine MeasureTheory.Integrable.mono' (h_int_ref.const_mul C) ?_ ?_
    · have hmeas_p : Measurable (fun y : EuclideanSpace ℝ (Fin N) ↦ p (x, y)) :=
        (hp1.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hmeas_u : AEStronglyMeasurable (reflectedFunDir ν lam u) volume :=
        hloc_ref.aestronglyMeasurable
      have hnum_aemeas : AEMeasurable
          (fun y : EuclideanSpace ℝ (Fin N) ↦
            |reflectedFunDir ν lam u y| ^ (p (x, y) - 1)) volume :=
        hmeas_u.norm.aemeasurable.pow (hmeas_p.sub measurable_const).aemeasurable
      have hden_aemeas : AEMeasurable
          (fun y : EuclideanSpace ℝ (Fin N) ↦ 1 + ‖y‖ ^ ((N : ℝ) + s * p (x, y))) volume :=
        aemeasurable_const.add
          (continuous_norm.aemeasurable.pow
            (measurable_const.add (measurable_const.mul hmeas_p)).aemeasurable)
      exact (hnum_aemeas.div hden_aemeas).aestronglyMeasurable
    · refine Eventually.of_forall fun y ↦ ?_
      have hp_eq : p (x', reflectDir ν lam y) = p (x, y) :=
        hp2.eq_of_norm_sub_eq (norm_reflectDir_sub_reflectDir hν lam x y)
      set α : ℝ := (N : ℝ) + s * p (x, y)
      have hα_pos : 0 < α := by
        have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hp1.dim_pos
        have hs : 0 < s := hp1.s_pos
        have hp : 0 < p (x, y) := lt_trans zero_lt_two (hp1.two_lt (x, y))
        positivity
      have hα_le : α ≤ αMax := by
        dsimp [α, αMax]
        linarith [mul_le_mul_of_nonneg_left (hp1.le_expUpperBound (x, y)) hp1.s_pos.le]
      have href_norm : ‖reflectDir ν lam y‖ ≤ 2 * M * max 1 ‖y‖ := by
        have htri : ‖reflectDir ν lam y‖ ≤ 3 * ‖y‖ + 2 * |lam| := by
          rw [reflectDir_def]
          have h1 : ‖y + (2 * (lam - inner ℝ y ν)) • ν‖ ≤
              ‖y‖ + ‖(2 * (lam - inner ℝ y ν)) • ν‖ := norm_add_le _ _
          have h2 : ‖(2 * (lam - inner ℝ y ν)) • ν‖ ≤ 2 * (|lam| + ‖y‖) := by
            rw [norm_smul, Real.norm_eq_abs, hν, mul_one, abs_mul, abs_of_pos zero_lt_two]
            have hin : |inner ℝ y ν| ≤ ‖y‖ := by
              simpa [hν, mul_one] using abs_real_inner_le_norm y ν
            linarith [abs_sub lam (inner ℝ y ν)]
          linarith
        have hmax1 : 1 ≤ max 1 ‖y‖ := le_max_left _ _
        have hmax2 : ‖y‖ ≤ max 1 ‖y‖ := le_max_right _ _
        dsimp [M]
        nlinarith [abs_nonneg lam]
      have hden_ratio : 1 + ‖reflectDir ν lam y‖ ^ α ≤ C * (1 + ‖y‖ ^ α) := by
        have hpow_ref : ‖reflectDir ν lam y‖ ^ α ≤ (2 * M) ^ α * max 1 (‖y‖ ^ α) := by
          calc
            ‖reflectDir ν lam y‖ ^ α ≤ (2 * M * max 1 ‖y‖) ^ α :=
              Real.rpow_le_rpow (norm_nonneg _) href_norm hα_pos.le
            _ = (2 * M) ^ α * (max 1 ‖y‖) ^ α :=
              Real.mul_rpow (by positivity) (by positivity)
            _ = (2 * M) ^ α * max 1 (‖y‖ ^ α) := by
              congr 1
              rcases le_total 1 ‖y‖ with hy1 | hy1
              · rw [max_eq_right hy1, max_eq_right (Real.one_le_rpow hy1 hα_pos.le)]
              · rw [max_eq_left hy1, Real.one_rpow,
                  max_eq_left (Real.rpow_le_one (norm_nonneg y) hy1 hα_pos.le)]
        have h2M_pow : (2 * M) ^ α ≤ (2 * M) ^ αMax :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hα_le
        have hmax_le_sum : max 1 (‖y‖ ^ α) ≤ 1 + ‖y‖ ^ α := by
          rcases le_total 1 (‖y‖ ^ α) with hy1 | hy1
          · rw [max_eq_right hy1]; linarith
          · rw [max_eq_left hy1]; linarith [Real.rpow_nonneg (norm_nonneg y) α]
        have h1_le_sum : 1 ≤ 1 + ‖y‖ ^ α := by linarith [Real.rpow_nonneg (norm_nonneg y) α]
        have hsum_nonneg : 0 ≤ 1 + ‖y‖ ^ α := by positivity
        calc
          1 + ‖reflectDir ν lam y‖ ^ α
              ≤ 1 + (2 * M) ^ α * (1 + ‖y‖ ^ α) := by
                linarith [mul_le_mul_of_nonneg_left hmax_le_sum
                  (Real.rpow_nonneg (by linarith : 0 ≤ 2 * M) α)]
          _ ≤ 1 * (1 + ‖y‖ ^ α) + (2 * M) ^ αMax * (1 + ‖y‖ ^ α) :=
                add_le_add (by linarith) (mul_le_mul_of_nonneg_right h2M_pow hsum_nonneg)
          _ = C * (1 + ‖y‖ ^ α) := by dsimp [C]; ring
      have hden1_pos : 0 < 1 + ‖y‖ ^ α := by positivity
      have hden2_pos : 0 < 1 + ‖reflectDir ν lam y‖ ^ α := by positivity
      have hnum_nonneg : 0 ≤ |u (reflectDir ν lam y)| ^ (p (x, y) - 1) :=
        Real.rpow_nonneg (abs_nonneg _) _
      rw [reflectedFunDir_apply, hp_eq, Real.norm_eq_abs, abs_div, abs_of_nonneg hnum_nonneg,
        abs_of_pos hden1_pos]
      change |u (reflectDir ν lam y)| ^ (p (x, y) - 1) / (1 + ‖y‖ ^ α) ≤
        C * (|u (reflectDir ν lam y)| ^ (p (x, y) - 1) / (1 + ‖reflectDir ν lam y‖ ^ α))
      rw [mul_div_assoc', div_le_div_iff₀ hden1_pos hden2_pos]
      calc
        |u (reflectDir ν lam y)| ^ (p (x, y) - 1) * (1 + ‖reflectDir ν lam y‖ ^ α)
            ≤ |u (reflectDir ν lam y)| ^ (p (x, y) - 1) * (C * (1 + ‖y‖ ^ α)) :=
              mul_le_mul_of_nonneg_left hden_ratio hnum_nonneg
        _ = C * |u (reflectDir ν lam y)| ^ (p (x, y) - 1) * (1 + ‖y‖ ^ α) := by ring

/-- Truncated fractional `p(x, ·)`-Laplacian of a reflected function `u_λ` at `x` equals the
truncated operator of `u` at `x_λ`. -/
theorem truncVarPLaplacian_reflectedFunDir {s : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    truncVarPLaplacian s p (reflectedFunDir ν lam u) x ε =
      truncVarPLaplacian s p u (reflectDir ν lam x) ε := by
  have hmp := measurePreserving_reflectDir hν lam
  have hemb := measurableEmbedding_reflectDir hν lam
  have hpre : reflectDir ν lam ⁻¹' (Metric.ball (reflectDir ν lam x) ε)ᶜ = (Metric.ball x ε)ᶜ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm,
      norm_reflectDir_sub_reflectDir hν lam]
  have hint_eq : ∀ y, varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x y =
      varPLaplacianIntegrand s p u (reflectDir ν lam x) (reflectDir ν lam y) := by
    intro y
    have hp_eq : p (x, y) = p (reflectDir ν lam x, reflectDir ν lam y) :=
      hp2.eq_of_norm_sub_eq (norm_reflectDir_sub_reflectDir hν lam x y).symm
    simp only [varPLaplacianIntegrand_def, reflectedFunDir_apply, hp_eq,
      norm_reflectDir_sub_reflectDir hν lam]
  rw [truncVarPLaplacian_def, truncVarPLaplacian_def, ← hpre,
    ← hmp.setIntegral_preimage_emb hemb (varPLaplacianIntegrand s p u (reflectDir ν lam x))
      (Metric.ball (reflectDir ν lam x) ε)ᶜ]
  simp_rw [hint_eq]

/-- Principal-value existence is preserved under hyperplane reflection. -/
theorem hasVarPLaplacianPV_reflectedFunDir {s : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : HasVarPLaplacianPV s p u (reflectDir ν lam x)) :
    HasVarPLaplacianPV s p (reflectedFunDir ν lam u) x := by
  have hmp := measurePreserving_reflectDir hν lam
  have hemb := measurableEmbedding_reflectDir hν lam
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · have hpre :
        reflectDir ν lam ⁻¹' (Metric.ball (reflectDir ν lam x) ε)ᶜ = (Metric.ball x ε)ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm,
        norm_reflectDir_sub_reflectDir hν lam]
    have hint1 : IntegrableOn
        (fun y ↦ varPLaplacianIntegrand s p u (reflectDir ν lam x) (reflectDir ν lam y))
        (Metric.ball x ε)ᶜ volume := by
      rw [← hpre]
      exact (hmp.integrableOn_comp_preimage hemb).mpr (hu.integrableOn hε)
    refine hint1.congr_fun (fun y _ ↦ ?_) Metric.isOpen_ball.isClosed_compl.measurableSet
    have hp_eq : p (x, y) = p (reflectDir ν lam x, reflectDir ν lam y) :=
      hp2.eq_of_norm_sub_eq (norm_reflectDir_sub_reflectDir hν lam x y).symm
    simp only [varPLaplacianIntegrand_def, reflectedFunDir_apply, hp_eq,
      norm_reflectDir_sub_reflectDir hν lam]
  · obtain ⟨L, hL⟩ := hu.exists_tendsto
    refine ⟨L, ?_⟩
    have heq : truncVarPLaplacian s p (reflectedFunDir ν lam u) x =
        truncVarPLaplacian s p u (reflectDir ν lam x) := by
      ext ε
      exact truncVarPLaplacian_reflectedFunDir hp2 hν lam u x ε
    rwa [heq]

/-- Reflection identity `(-Δ)^s_{p(x,·)} u_λ(x) = (-Δ)^s_{p(x,·)} u(x_λ)`. -/
theorem fracVarPLaplacian_reflectedFunDir {s : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    fracVarPLaplacian s p (reflectedFunDir ν lam u) x =
      fracVarPLaplacian s p u (reflectDir ν lam x) := by
  have heq : truncVarPLaplacian s p (reflectedFunDir ν lam u) x =
      truncVarPLaplacian s p u (reflectDir ν lam x) := by
    ext ε
    exact truncVarPLaplacian_reflectedFunDir hp2 hν lam u x ε
  simp only [fracVarPLaplacian_def, heq]

section CoordZero

variable [NeZero N]

private theorem norm_single_zero_op :
    ‖EuclideanSpace.single (0 : Fin N) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one 0

/-- Coordinate-`0` reflection invariance of `MemGlobalTailSpace`. -/
theorem memGlobalTailSpace_reflectedFun {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    (hu_tail : MemGlobalTailSpace s p u) (lam : ℝ) :
    MemGlobalTailSpace s p (reflectedFun lam u) :=
  memGlobalTailSpace_reflectedFunDir hp1 hp2 hu_tail norm_single_zero_op lam

/-- Coordinate-`0` truncated operator reflection identity. -/
theorem truncVarPLaplacian_reflectedFun {s : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    truncVarPLaplacian s p (reflectedFun lam u) x ε =
      truncVarPLaplacian s p u (reflectCoord lam x) ε :=
  truncVarPLaplacian_reflectedFunDir hp2 norm_single_zero_op lam u x ε

/-- Coordinate-`0` principal-value existence under reflection. -/
theorem hasVarPLaplacianPV_reflectedFun {s : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hu : HasVarPLaplacianPV s p u (reflectCoord lam x)) :
    HasVarPLaplacianPV s p (reflectedFun lam u) x :=
  hasVarPLaplacianPV_reflectedFunDir hp2 norm_single_zero_op lam hu

/-- Coordinate-`0` reflection identity `(-Δ)^s_{p(x,·)} u_λ(x) = (-Δ)^s_{p(x,·)} u(x_λ)`. -/
theorem fracVarPLaplacian_reflectedFun {s : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    fracVarPLaplacian s p (reflectedFun lam u) x =
      fracVarPLaplacian s p u (reflectCoord lam x) :=
  fracVarPLaplacian_reflectedFunDir hp2 norm_single_zero_op lam u x

end CoordZero

end ReflectionInvariance

end Papers.arxiv_2404_01759
