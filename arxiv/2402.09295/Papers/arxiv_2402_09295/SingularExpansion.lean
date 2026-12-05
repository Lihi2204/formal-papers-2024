module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, Sara Pollock, Leo G. Rebholz,
   "Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications
   to Fluid Problems", arXiv:2402.09295, https://arxiv.org/abs/2402.09295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09295.SingularJacobian

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Singular-Point Newton Step Expansion

Mixed second-order operator $T(x)(\cdot) = \frac{1}{2} \hat{D}(x)^{-1} P_N f''(x)(x - x^*, \cdot)$
and asymptotic expansion of $w(x)$ and $x + w(x) - x^*$ on the singular cone $\hat{W}$
(`arXiv:2402.09295`, Sections 2 and 3).

## Main declarations

- `singularMixedOp`: mixed second-order operator
  $T(x)(\cdot) = \frac{1}{2} \hat{D}(x)^{-1} P_N f''(x)(x - x^*, \cdot)$.
- `singular_newton_step_expansion`, `singular_newton_step_expansion_of_range_sq`: asymptotic
  expansion of $w(x)$ and $x + w(x) - x^*$ on $\hat{W}$.

## Source correspondence

- Section 2 (`DaPoRe24_ACSE.tex:521-547`), Proposition 2.1 (`\label{prop:localquad}`):
  `singularMixedOp`, `singular_newton_step_expansion`,
  `singular_newton_step_expansion_of_range_sq`.
- Section 3 (`DaPoRe24_ACSE.tex:720-738`), Theorem 3.1 (`\label{thm:convergence-chap3}`):
  cone contraction and quadratic range-component bounds in `singular_newton_step_expansion`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace Papers.arxiv_2402_09295

section TaylorHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_op2_apply_le {B : E →L[ℝ] E →L[ℝ] E} {M : ℝ} (hB : ‖B‖ ≤ M) (u v : E) :
    ‖B u v‖ ≤ M * ‖u‖ * ‖v‖ := by
  calc ‖B u v‖ ≤ ‖B u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖B‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (M * ‖u‖) * ‖v‖ := by gcongr
    _ = M * ‖u‖ * ‖v‖ := by ring

private lemma exists_closedBall_c3_bounds [FiniteDimensional ℝ E] {f : E → E}
    (hf : ContDiff ℝ 3 f) (xStar : E) :
    ∃ M₁ M₂ M₃ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      ∀ z ∈ Metric.closedBall xStar 1,
        ‖fderiv ℝ f z‖ ≤ M₁ ∧
        ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂ ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M₃ := by
  have hK : IsCompact (Metric.closedBall xStar 1) := isCompact_closedBall xStar 1
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn
    (hf.fderiv_right (m := 0) (by norm_num)).continuous.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuous.continuousOn
  obtain ⟨B₃, hB₃⟩ := hK.exists_bound_of_continuousOn
    (((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by norm_num)).continuous.continuousOn
  refine ⟨max B₁ 0, max B₂ 0, max B₃ 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun z hz ↦ ⟨(hB₁ z hz).trans (le_max_left _ _), (hB₂ z hz).trans (le_max_left _ _),
      (hB₃ z hz).trans (le_max_left _ _)⟩⟩

private lemma norm_fderiv_sub_le_of_closedBall {f : E → E} (hf : ContDiff ℝ 3 f)
    {xStar : E} {M₂ : ℝ} (_hM₂0 : 0 ≤ M₂)
    (hM₂ : ∀ z ∈ Metric.closedBall xStar 1, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ Metric.closedBall xStar 1) (hz₂ : z₂ ∈ Metric.closedBall xStar 1) :
    ‖fderiv ℝ f z₁ - fderiv ℝ f z₂‖ ≤ M₂ * ‖z₁ - z₂‖ := by
  have hdiff1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hdiff1 u) ?_
    (convex_segment z₂ z₁) (left_mem_segment ℝ z₂ z₁) (right_mem_segment ℝ z₂ z₁)
  intro u hu
  exact hM₂ u ((convex_closedBall xStar 1).segment_subset hz₂ hz₁ hu)

private lemma norm_fderiv_two_sub_le_of_closedBall {f : E → E} (hf : ContDiff ℝ 3 f)
    {xStar : E} {M₃ : ℝ} (_hM₃0 : 0 ≤ M₃)
    (hM₃ : ∀ z ∈ Metric.closedBall xStar 1, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M₃)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ Metric.closedBall xStar 1) (hz₂ : z₂ ∈ Metric.closedBall xStar 1) :
    ‖fderiv ℝ (fderiv ℝ f) z₁ - fderiv ℝ (fderiv ℝ f) z₂‖ ≤ M₃ * ‖z₁ - z₂‖ := by
  have hdiff2 : Differentiable ℝ (fderiv ℝ (fderiv ℝ f)) :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun u _ ↦ hdiff2 u) ?_
    (convex_segment z₂ z₁) (left_mem_segment ℝ z₂ z₁) (right_mem_segment ℝ z₂ z₁)
  intro u hu
  exact hM₃ u ((convex_closedBall xStar 1).segment_subset hz₂ hz₁ hu)

/-- First-order Taylor remainder bound `‖f'(z) - f'(x*) - f''(x*)(z - x*)‖ ≤ (3/2) M₃ ‖z - x*‖²`
on `Metric.closedBall xStar 1`. -/
private lemma norm_fderiv_taylor1_le_of_closedBall [CompleteSpace E] {f : E → E}
    (hf : ContDiff ℝ 3 f) {xStar : E} {M₃ : ℝ} (_hM₃0 : 0 ≤ M₃)
    (hM₃ : ∀ z ∈ Metric.closedBall xStar 1, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M₃)
    {z : E} (hz : z ∈ Metric.closedBall xStar 1) :
    ‖fderiv ℝ f z - fderiv ℝ f xStar - fderiv ℝ (fderiv ℝ f) xStar (z - xStar)‖ ≤
      (3 / 2 : ℝ) * M₃ * ‖z - xStar‖ ^ 2 := by
  have hg : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (m := 2) (by norm_num)
  have hxStar : xStar ∈ Metric.closedBall xStar 1 := Metric.mem_closedBall_self zero_le_one
  have hrem2 : ‖ContDiff.taylorRemainder2 (fderiv ℝ f) xStar (z - xStar)‖ ≤
      (1 / 2 : ℝ) * (2 * M₃) * ‖z - xStar‖ ^ 2 := by
    refine ContDiff.norm_taylorRemainder2_le_of_norm_fderiv_two_sub_le hg fun t ht ↦ ?_
    have hseg : xStar + t • (z - xStar) ∈ segment ℝ xStar z :=
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
    have hmem : xStar + t • (z - xStar) ∈ Metric.closedBall xStar 1 :=
      (convex_closedBall xStar 1).segment_subset hxStar hz hseg
    calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (xStar + t • (z - xStar)) -
            fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar‖
        ≤ M₃ + M₃ := (norm_sub_le _ _).trans (add_le_add (hM₃ _ hmem) (hM₃ _ hxStar))
      _ = 2 * M₃ := by ring
  have hterm3 : ‖(1 / 2 : ℝ) •
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar)‖ ≤
      (1 / 2 : ℝ) * M₃ * ‖z - xStar‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hB₃ : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar‖ ≤ M₃ := hM₃ xStar hxStar
    have h1 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar)‖ ≤
        M₃ * ‖z - xStar‖ ^ 2 := by
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar)‖ * ‖z - xStar‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar‖ * ‖z - xStar‖) * ‖z - xStar‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M₃ * ‖z - xStar‖) * ‖z - xStar‖ := by gcongr
        _ = M₃ * ‖z - xStar‖ ^ 2 := by ring
    calc (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar)‖
        ≤ (1 / 2 : ℝ) * (M₃ * ‖z - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / 2 : ℝ) * M₃ * ‖z - xStar‖ ^ 2 := by ring
  have heq : fderiv ℝ f z - fderiv ℝ f xStar - fderiv ℝ (fderiv ℝ f) xStar (z - xStar) =
      ContDiff.taylorRemainder2 (fderiv ℝ f) xStar (z - xStar) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar) := by
    rw [ContDiff.taylorRemainder2_def, add_sub_cancel]; abel
  rw [heq]
  calc ‖ContDiff.taylorRemainder2 (fderiv ℝ f) xStar (z - xStar) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar (z - xStar) (z - xStar)‖
      ≤ (1 / 2 : ℝ) * (2 * M₃) * ‖z - xStar‖ ^ 2 + (1 / 2 : ℝ) * M₃ * ‖z - xStar‖ ^ 2 :=
        (norm_add_le _ _).trans (add_le_add hrem2 hterm3)
    _ = (3 / 2 : ℝ) * M₃ * ‖z - xStar‖ ^ 2 := by ring

private lemma norm_taylorRemainder2_le_of_closedBall [CompleteSpace E] {f : E → E}
    (hf : ContDiff ℝ 3 f) {xStar : E} {M₃ : ℝ} (hM₃0 : 0 ≤ M₃)
    (hM₃ : ∀ u ∈ Metric.closedBall xStar 1, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) u‖ ≤ M₃)
    {z w : E} (hz : z ∈ Metric.closedBall xStar 1) (hzw : z + w ∈ Metric.closedBall xStar 1) :
    ‖ContDiff.taylorRemainder2 f z w‖ ≤ (1 / 2 : ℝ) * M₃ * ‖w‖ ^ 3 := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hosc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (z + t • w) - fderiv ℝ (fderiv ℝ f) z‖ ≤ M₃ * ‖w‖ := by
    intro t ht
    have hseg : z + t • w ∈ segment ℝ z (z + w) :=
      ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
    have hmem : z + t • w ∈ Metric.closedBall xStar 1 :=
      (convex_closedBall xStar 1).segment_subset hz hzw hseg
    calc ‖fderiv ℝ (fderiv ℝ f) (z + t • w) - fderiv ℝ (fderiv ℝ f) z‖
        ≤ M₃ * ‖(z + t • w) - z‖ := norm_fderiv_two_sub_le_of_closedBall hf hM₃0 hM₃ hmem hz
      _ = M₃ * (t * ‖w‖) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ M₃ * (1 * ‖w‖) := by gcongr; exact ht.2
      _ = M₃ * ‖w‖ := by ring
  calc ‖ContDiff.taylorRemainder2 f z w‖
      ≤ (1 / 2 : ℝ) * (M₃ * ‖w‖) * ‖w‖ ^ 2 :=
        ContDiff.norm_taylorRemainder2_le_of_norm_fderiv_two_sub_le hf2 hosc
    _ = (1 / 2 : ℝ) * M₃ * ‖w‖ ^ 3 := by ring

omit [NormedSpace ℝ E] in
private lemma norm_sub4_le (a b c d e : E) :
    ‖a + b - c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  have h1 := norm_sub_le (a + b - c - d) e
  have h2 := norm_sub_le (a + b - c) d
  have h3 := norm_sub_le (a + b) c
  have h4 := norm_add_le a b
  linarith

end TaylorHelpers

section SingularNewtonExpansion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Mixed second-order operator
$T(x)(\cdot) = \frac{1}{2} \hat{D}(x)^{-1} P_N f''(x)(x - x^*, \cdot) : E \toL[\mathbb{R}] E$
appearing in Proposition 3.1 of Dallas--Pollock (2023) and Proposition 2.1 of `arXiv:2402.09295`. -/
def singularMixedOp (f : E → E) (xStar x : E) : E →L[ℝ] E :=
  ((1 / 2 : ℝ) • twoRegularNullInv f xStar x).comp
    ((nullProj (fderiv ℝ f xStar)).comp (fderiv ℝ (fderiv ℝ f) x (x - xStar)))

/-- Explicit formula unfolding `singularMixedOp`. -/
lemma singularMixedOp_def (f : E → E) (xStar x : E) :
    singularMixedOp f xStar x =
      ((1 / 2 : ℝ) • twoRegularNullInv f xStar x).comp
        ((nullProj (fderiv ℝ f xStar)).comp (fderiv ℝ (fderiv ℝ f) x (x - xStar))) := by
  rw [singularMixedOp]

/-- Evaluation lemma for `singularMixedOp`. -/
@[simp]
lemma singularMixedOp_apply (f : E → E) (xStar x v : E) :
    singularMixedOp f xStar x v =
      (1 / 2 : ℝ) • twoRegularNullInv f xStar x
        (nullProj (fderiv ℝ f xStar) (fderiv ℝ (fderiv ℝ f) x (x - xStar) v)) := by
  rw [singularMixedOp_def]; rfl

/-- `singularMixedOp f xStar x v` lies in `nullSubspace (fderiv ℝ f xStar)`. -/
lemma singularMixedOp_mem (f : E → E) (xStar x v : E) :
    singularMixedOp f xStar x v ∈ nullSubspace (fderiv ℝ f xStar) := by
  rw [singularMixedOp_apply]
  exact (nullSubspace (fderiv ℝ f xStar)).smul_mem _ (twoRegularNullInv_mem f xStar x _)

/-- `rangeProj A (singularMixedOp f xStar x v) = 0` when `R ⊥ N`. -/
lemma rangeProj_singularMixedOp (f : E → E) (xStar x v : E)
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar))) :
    rangeProj (fderiv ℝ f xStar) (singularMixedOp f xStar x v) = 0 := by
  rw [singularMixedOp_apply, map_smul, rangeProj_twoRegularNullInv f xStar x _ hperp, smul_zero]

private lemma singular_newton_step_pointwise {f : E → E} {xStar φ : E}
    (hf : ContDiff ℝ 3 f) (hf0 : f xStar = 0)
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar)))
    (hdim : Module.finrank ℝ (nullSubspace (fderiv ℝ f xStar)) = 1)
    (hφ_mem : φ ∈ nullSubspace (fderiv ℝ f xStar)) (hφ_ne : φ ≠ 0)
    (hD_unit : IsUnit (twoRegularNullOp f xStar φ))
    {M₂ M₃ : ℝ} (hM₂0 : 0 ≤ M₂) (hM₃0 : 0 ≤ M₃)
    (hM : ∀ z ∈ Metric.closedBall xStar 1,
      ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M₂ ∧ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z‖ ≤ M₃)
    {C_N C_R' C_T C_R C_w c : ℝ} (hCN : 0 ≤ C_N) (hCR' : 0 ≤ C_R')
    (hCT_pos : 0 < C_T) (hc_pos : 0 < c)
    (hCT : ‖φ‖ * ‖(twoRegularNullOp f xStar φ).inverse‖ * M₂ ≤ C_T)
    (hc : C_N * (M₂ * C_T + 2 * ((9 / 4 : ℝ) * M₃ + (3 / 2 : ℝ) * M₃ * C_T)) +
      C_R' * ((1 / 2 : ℝ) * M₂ + (9 / 4 : ℝ) * M₃ + M₂ * C_T) ≤ c)
    (hCw : (1 / 2 : ℝ) + C_T + 1 + 2 * c ≤ C_w)
    (hCR : ‖rangeRightInv (fderiv ℝ f xStar)‖ * ((1 / 2 : ℝ) * M₂ + (1 / 2 : ℝ) * M₃ + M₂ * C_w) ≤
      C_R)
    {sigmaHat : ℝ} (hsigma0 : 0 < sigmaHat) (hsigma_le1 : sigmaHat ≤ 1)
    (hsigma_small : C_T * sigmaHat + c * sigmaHat ^ 2 ≤ 1 / 8)
    {x : E} (hx_norm1 : ‖x - xStar‖ < 1)
    (hx_cone : ‖rangeProj (fderiv ℝ f xStar) (x - xStar)‖ <
      sigmaHat * ‖nullProj (fderiv ℝ f xStar) (x - xStar)‖)
    (h_c_rho : 2 * c * ‖x - xStar‖ ≤ 1 / 8)
    (hf_unit : IsUnit (fderiv ℝ f x))
    (hfinv_bound : ∀ u : E, ‖(fderiv ℝ f x).inverse u‖ ≤
      C_N * ‖nullProj (fderiv ℝ f xStar) u‖ / ‖nullProj (fderiv ℝ f xStar) (x - xStar)‖ +
      C_R' * ‖rangeProj (fderiv ℝ f xStar) u‖) :
    let A := fderiv ℝ f xStar
    let e := x - xStar
    ‖singularMixedOp f xStar x‖ ≤ C_T ∧
    ‖newtonNext f x - xStar -
      ((1 / 2 : ℝ) • nullProj A e + singularMixedOp f xStar x (rangeProj A e))‖ ≤
      c * (‖e‖ ^ 2 + ‖rangeProj A e‖ ^ 2 / ‖nullProj A e‖) ∧
    ‖rangeProj A (newtonNext f x - xStar)‖ ≤ C_R * ‖e‖ ^ 2 ∧
    (1 / 4 : ℝ) * ‖nullProj A e‖ ≤ ‖nullProj A (newtonNext f x - xStar)‖ ∧
    ‖nullProj A (newtonNext f x - xStar)‖ ≤ (3 / 4 : ℝ) * ‖nullProj A e‖ ∧
    ‖newtonStep f x‖ ≤ C_w * ‖e‖ := by
  let A := fderiv ℝ f xStar
  let B := fderiv ℝ (fderiv ℝ f) xStar
  let C_D := ‖φ‖ * ‖(twoRegularNullOp f xStar φ).inverse‖
  have hxN_pos : 0 < ‖nullProj A (x - xStar)‖ :=
    pos_of_mul_pos_right (lt_of_le_of_lt (norm_nonneg _) hx_cone) hsigma0.le
  have hxN_ne : nullProj A (x - xStar) ≠ 0 := norm_pos_iff.mp hxN_pos
  have hx_ball : x ∈ Metric.closedBall xStar 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hx_norm1.le
  have hxStar_ball : xStar ∈ Metric.closedBall xStar 1 := Metric.mem_closedBall_self zero_le_one
  have he_le_N : ‖x - xStar‖ ≤ 2 * ‖nullProj A (x - xStar)‖ := by
    calc ‖x - xStar‖
        ≤ ‖nullProj A (x - xStar)‖ + sigmaHat * ‖nullProj A (x - xStar)‖ :=
          (norm_le_norm_nullProj_add_norm_rangeProj hperp _).trans (add_le_add_right hx_cone.le _)
      _ ≤ ‖nullProj A (x - xStar)‖ + 1 * ‖nullProj A (x - xStar)‖ := by gcongr
      _ = 2 * ‖nullProj A (x - xStar)‖ := by ring
  have hDinv_norm : ‖twoRegularNullInv f xStar x‖ ≤ C_D / ‖nullProj A (x - xStar)‖ :=
    norm_twoRegularNullInv_le hdim hφ_mem hφ_ne hD_unit hxN_ne
  let Bx := fderiv ℝ (fderiv ℝ f) x
  have hBx_le : ‖Bx‖ ≤ M₂ := (hM x hx_ball).1
  have hB_le : ‖B‖ ≤ M₂ := (hM xStar hxStar_ball).1
  have hT_norm : ‖singularMixedOp f xStar x‖ ≤ C_T := by
    apply ContinuousLinearMap.opNorm_le_bound _ hCT_pos.le
    intro v
    rw [singularMixedOp_apply, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hBx_v : ‖Bx (x - xStar) v‖ ≤ M₂ * (2 * ‖nullProj A (x - xStar)‖) * ‖v‖ :=
      (norm_op2_apply_le hBx_le (x - xStar) v).trans (by gcongr)
    have h1 : ‖twoRegularNullInv f xStar x (nullProj A (Bx (x - xStar) v))‖ ≤
        (C_D / ‖nullProj A (x - xStar)‖) * (M₂ * (2 * ‖nullProj A (x - xStar)‖) * ‖v‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hDinv_norm ((norm_nullProj_le A _).trans hBx_v) (norm_nonneg _) (by positivity))
    have h2 : (1 / 2 : ℝ) * ((C_D / ‖nullProj A (x - xStar)‖) *
        (M₂ * (2 * ‖nullProj A (x - xStar)‖) * ‖v‖)) = (C_D * M₂) * ‖v‖ := by
      rw [mul_comm (1 / 2 : ℝ), mul_assoc, div_mul_eq_mul_div, div_eq_iff hxN_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
      (h2.le.trans (mul_le_mul_of_nonneg_right hCT (norm_nonneg _)))
  let e := x - xStar
  let eN := nullProj A e
  let eR := rangeProj A e
  let Tx := singularMixedOp f xStar x
  let d := newtonNext f x - xStar - ((1 / 2 : ℝ) • eN + Tx eR)
  let u := fderiv ℝ f x d
  have hd_inv : d = (fderiv ℝ f x).inverse u := by
    have h1 := congrArg (fun T : E →L[ℝ] E ↦ T d)
      (show (fderiv ℝ f x).inverse * fderiv ℝ f x = 1 by
        rw [← ContinuousLinearMap.ringInverse_eq_inverse, ← hf_unit.unit_spec, Ring.inverse_unit]
        exact Units.inv_mul hf_unit.unit)
    simpa [mul_apply_eq_comp, one_apply_eq_self, u] using h1.symm
  have hfw : fderiv ℝ f x (newtonStep f x) = -f x := by
    rw [newtonStep_apply, map_neg]
    have h1 := congrArg (fun T : E →L[ℝ] E ↦ T (f x))
      (show fderiv ℝ f x * (fderiv ℝ f x).inverse = 1 by
        rw [← ContinuousLinearMap.ringInverse_eq_inverse, ← hf_unit.unit_spec, Ring.inverse_unit]
        exact Units.mul_inv hf_unit.unit)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h1; rw [h1]
  have hu_eq : u = (fderiv ℝ f x e - f x) - fderiv ℝ f x ((1 / 2 : ℝ) • eN + Tx eR) := by
    change fderiv ℝ f x (newtonNext f x - xStar - ((1 / 2 : ℝ) • eN + Tx eR)) = _
    rw [newtonNext_apply]
    have hrew : x + newtonStep f x - xStar = e + newtonStep f x := by dsimp [e]; abel
    rw [hrew, map_sub, map_add, hfw]; abel
  let rf := ContDiff.taylorRemainder2 f x (-e)
  have hrf_norm : ‖rf‖ ≤ (1 / 2 : ℝ) * M₃ * ‖e‖ ^ 3 := by
    have hxe : x + -e = xStar := by dsimp [e]; abel
    have h1 := norm_taylorRemainder2_le_of_closedBall hf hM₃0 (fun z hz ↦ (hM z hz).2)
      hx_ball (by rw [hxe]; exact hxStar_ball)
    rw [norm_neg] at h1
    exact h1
  have hfe_f : fderiv ℝ f x e - f x = (1 / 2 : ℝ) • Bx e e + rf := by
    have hxe : x + -e = xStar := by dsimp [e]; abel
    have hrem := ContDiff.taylorRemainder2_def f x (-e)
    simp only [hxe, hf0, map_neg, neg_apply, neg_neg] at hrem
    change rf = 0 - f x - -(fderiv ℝ f x) e - (1 / 2) • (Bx e) e at hrem
    calc fderiv ℝ f x e - f x
        = (1 / 2 : ℝ) • Bx e e + (0 - f x - -fderiv ℝ f x e - (1 / 2 : ℝ) • Bx e e) := by abel
      _ = (1 / 2 : ℝ) • Bx e e + rf := by rw [← hrem]
  have hBxe_split : (1 / 2 : ℝ) • Bx e e =
      (1 / 2 : ℝ) • Bx eN eN + (1 / 2 : ℝ) • Bx eN eR + (1 / 2 : ℝ) • Bx e eR := by
    have he_decomp : e = eN + eR := (nullProj_add_rangeProj hperp e).symm
    have hsym : Bx eR eN = Bx eN eR := (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq eR eN
    have h1 : Bx e e = Bx eN eN + Bx eN eR + Bx e eR := by
      calc Bx e e = Bx (eN + eR) (eN + eR) := by conv_lhs => rw [he_decomp]
        _ = Bx eN eN + Bx eN eR + (Bx eN eR + Bx eR eR) := by
            simp only [add_apply, map_add, hsym]
        _ = Bx eN eN + Bx eN eR + Bx e eR := by
            conv_rhs => rw [he_decomp]
            simp only [add_apply, map_add]
    rw [h1, smul_add, smul_add]
  let R₁ := fderiv ℝ f x - A - B e
  have hR₁_le : ‖R₁‖ ≤ (3 / 2 : ℝ) * M₃ * ‖e‖ ^ 2 :=
    norm_fderiv_taylor1_le_of_closedBall hf hM₃0 (fun z hz ↦ (hM z hz).2) hx_ball
  have hBxB_le : ‖Bx - B‖ ≤ M₃ * ‖e‖ :=
    norm_fderiv_two_sub_le_of_closedBall hf hM₃0 (fun z hz ↦ (hM z hz).2) hx_ball hxStar_ball
  let rB := (1 / 2 : ℝ) • ((Bx - B) eN eN + (Bx - B) eN eR)
  have hrB_norm : ‖rB‖ ≤ M₃ * ‖e‖ ^ 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have h1 : ‖(Bx - B) eN eN‖ ≤ M₃ * ‖e‖ ^ 3 :=
      (norm_op2_apply_le hBxB_le eN eN).trans <|
        (by gcongr
            · exact norm_nullProj_le A e
            · exact norm_nullProj_le A e :
          M₃ * ‖e‖ * ‖eN‖ * ‖eN‖ ≤ M₃ * ‖e‖ * ‖e‖ * ‖e‖).trans (by ring_nf; exact le_rfl)
    have h2 : ‖(Bx - B) eN eR‖ ≤ M₃ * ‖e‖ ^ 3 :=
      (norm_op2_apply_le hBxB_le eN eR).trans <|
        (by gcongr
            · exact norm_nullProj_le A e
            · exact norm_rangeProj_le A e :
          M₃ * ‖e‖ * ‖eN‖ * ‖eR‖ ≤ M₃ * ‖e‖ * ‖e‖ * ‖e‖).trans (by ring_nf; exact le_rfl)
    calc (1 / 2 : ℝ) * ‖(Bx - B) eN eN + (Bx - B) eN eR‖
        ≤ (1 / 2 : ℝ) * (M₃ * ‖e‖ ^ 3 + M₃ * ‖e‖ ^ 3) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (by positivity)
      _ = M₃ * ‖e‖ ^ 3 := by ring
  have hfe_N : fderiv ℝ f x ((1 / 2 : ℝ) • eN) =
      (1 / 2 : ℝ) • Bx eN eN + (1 / 2 : ℝ) • Bx eN eR - rB + (1 / 2 : ℝ) • R₁ eN := by
    have hf_split : fderiv ℝ f x = A + B e + R₁ := by dsimp [R₁]; abel
    have he_decomp : e = eN + eR := (nullProj_add_rangeProj hperp e).symm
    have hsymB : B eR eN = B eN eR := (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq eR eN
    have hBe_eN : B e eN = B eN eN + B eN eR := by
      calc B e eN = B (eN + eR) eN := by conv_lhs => rw [he_decomp]
        _ = B eN eN + B eN eR := by simp only [map_add, add_apply, hsymB]
    have hdiff_B : B eN eN + B eN eR =
        (Bx eN eN + Bx eN eR) - ((Bx - B) eN eN + (Bx - B) eN eR) := by simp only [sub_apply]; abel
    have hA_eN : A eN = 0 := apply_nullProj A e
    rw [map_smul, hf_split]
    simp only [add_apply, hA_eN, zero_add, hBe_eN, hdiff_B, smul_sub, smul_add]
    dsimp [rB]; module
  have hu_clean : u = (1 / 2 : ℝ) • Bx e eR + rf + rB - (1 / 2 : ℝ) • R₁ eN -
      fderiv ℝ f x (Tx eR) := by rw [hu_eq, hfe_f, hBxe_split, map_add, hfe_N]; abel
  have hTx_eR_norm : ‖Tx eR‖ ≤ C_T * ‖eR‖ :=
    (ContinuousLinearMap.le_opNorm Tx eR).trans
      (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg eR))
  have hnull_cancel : nullProj A ((1 / 2 : ℝ) • Bx e eR) = nullProj A (B eN (Tx eR)) := by
    rw [show nullProj A (B eN (Tx eR)) = twoRegularOp f xStar eN (Tx eR) from by
      rw [twoRegularOp_apply, nullProj_of_mem (singularMixedOp_mem f xStar x eR)]]
    have h2 := twoRegularOp_twoRegularNullInv hdim hφ_mem hφ_ne hD_unit hxN_ne (Bx e eR)
    dsimp only [A, B, e, eN, Tx, Bx] at h2 ⊢
    rw [singularMixedOp_apply, twoRegularNullInv_nullProj, map_smul, map_smul, h2]
  have huN_norm : ‖nullProj A u‖ ≤
      (M₂ * C_T) * ‖eR‖ ^ 2 + ((9 / 4 : ℝ) * M₃ + (3 / 2 : ℝ) * M₃ * C_T) * ‖e‖ ^ 3 := by
    have hfTx : fderiv ℝ f x (Tx eR) = B eN (Tx eR) + B eR (Tx eR) + R₁ (Tx eR) := by
      have hf_split : fderiv ℝ f x = A + B e + R₁ := by dsimp [R₁]; abel
      have hA_Tx : A (Tx eR) = 0 := singularMixedOp_mem f xStar x eR
      have he_decomp : e = eN + eR := (nullProj_add_rangeProj hperp e).symm
      rw [hf_split, he_decomp]
      simp only [add_apply, map_add, hA_Tx, zero_add]
    have huN_eq : nullProj A u =
        nullProj A (rf + rB - (1 / 2 : ℝ) • R₁ eN - B eR (Tx eR) - R₁ (Tx eR)) := by
      rw [hu_clean, hfTx]; simp only [map_add, map_sub, hnull_cancel]; abel
    have htri := norm_sub4_le rf rB ((1 / 2 : ℝ) • R₁ eN) (B eR (Tx eR)) (R₁ (Tx eR))
    have hR1_eN : ‖(1 / 2 : ℝ) • R₁ eN‖ ≤ (3 / 4 : ℝ) * M₃ * ‖e‖ ^ 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have h1 := (ContinuousLinearMap.le_opNorm R₁ eN).trans
        (mul_le_mul hR₁_le (norm_nullProj_le A e) (norm_nonneg _) (by positivity))
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq (by ring))
    have hBeR_Tx : ‖B eR (Tx eR)‖ ≤ M₂ * C_T * ‖eR‖ ^ 2 :=
      (norm_op2_apply_le hB_le eR (Tx eR)).trans <|
        (by gcongr : M₂ * ‖eR‖ * ‖Tx eR‖ ≤ M₂ * ‖eR‖ * (C_T * ‖eR‖)).trans (le_of_eq (by ring))
    have hR1_Tx : ‖R₁ (Tx eR)‖ ≤ (3 / 2 : ℝ) * M₃ * C_T * ‖e‖ ^ 3 :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul hR₁_le (hTx_eR_norm.trans (mul_le_mul_of_nonneg_left (norm_rangeProj_le A e)
          hCT_pos.le)) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have hsum := add_le_add
      (add_le_add (add_le_add (add_le_add hrf_norm hrB_norm) hR1_eN) hBeR_Tx) hR1_Tx
    rw [huN_eq]
    exact (norm_nullProj_le A _).trans ((htri.trans hsum).trans (le_of_eq (by ring)))
  have huR_norm : ‖rangeProj A u‖ ≤
      ((1 / 2 : ℝ) * M₂ + (9 / 4 : ℝ) * M₃ + M₂ * C_T) * ‖e‖ ^ 2 := by
    have hfA_le : ‖fderiv ℝ f x - A‖ ≤ M₂ * ‖e‖ :=
      norm_fderiv_sub_le_of_closedBall hf hM₂0 (fun z hz ↦ (hM z hz).1) hx_ball hxStar_ball
    have hfTx_A : fderiv ℝ f x (Tx eR) = (fderiv ℝ f x - A) (Tx eR) := by
      have hA_Tx : A (Tx eR) = 0 := singularMixedOp_mem f xStar x eR
      simp [sub_apply, hA_Tx]
    have he_cub_sq : ‖e‖ ^ 3 ≤ ‖e‖ ^ 2 :=
      (le_of_eq (by ring : ‖e‖ ^ 3 = ‖e‖ * ‖e‖ ^ 2)).trans
        ((mul_le_mul_of_nonneg_right hx_norm1.le (sq_nonneg _)).trans (one_mul _).le)
    have htri := norm_sub4_le ((1 / 2 : ℝ) • Bx e eR) rf (-rB) ((1 / 2 : ℝ) • R₁ eN)
      ((fderiv ℝ f x - A) (Tx eR))
    rw [norm_neg] at htri
    have hBx_term : ‖(1 / 2 : ℝ) • Bx e eR‖ ≤ (1 / 2 : ℝ) * M₂ * ‖e‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have h1 : ‖Bx e eR‖ ≤ M₂ * ‖e‖ * ‖e‖ :=
        (norm_op2_apply_le hBx_le e eR).trans
          (mul_le_mul_of_nonneg_left (norm_rangeProj_le A e) (by positivity))
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq (by ring))
    have hR1_eN : ‖(1 / 2 : ℝ) • R₁ eN‖ ≤ (3 / 4 : ℝ) * M₃ * ‖e‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have h1 := (ContinuousLinearMap.le_opNorm R₁ eN).trans
        (mul_le_mul hR₁_le (norm_nullProj_le A e) (norm_nonneg _) (by positivity))
      exact ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq (by ring))).trans
        (mul_le_mul_of_nonneg_left he_cub_sq (by positivity))
    have hfA_Tx : ‖(fderiv ℝ f x - A) (Tx eR)‖ ≤ M₂ * C_T * ‖e‖ ^ 2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans <|
        (mul_le_mul hfA_le (hTx_eR_norm.trans (mul_le_mul_of_nonneg_left (norm_rangeProj_le A e)
          hCT_pos.le)) (norm_nonneg _) (mul_nonneg hM₂0 (norm_nonneg _))).trans
          (le_of_eq (by ring))
    have hrf_sq := hrf_norm.trans (mul_le_mul_of_nonneg_left he_cub_sq (by positivity))
    have hrB_sq := hrB_norm.trans (mul_le_mul_of_nonneg_left he_cub_sq hM₃0)
    have hsum := add_le_add (add_le_add (add_le_add (add_le_add hBx_term hrf_sq) hrB_sq)
      hR1_eN) hfA_Tx
    rw [hu_clean, hfTx_A, show (1 / 2 : ℝ) • Bx e eR + rf + rB - (1 / 2 : ℝ) • R₁ eN -
        (fderiv ℝ f x - A) (Tx eR) =
        (1 / 2 : ℝ) • Bx e eR + rf - -rB - (1 / 2 : ℝ) • R₁ eN -
          (fderiv ℝ f x - A) (Tx eR) by abel]
    exact (norm_rangeProj_le A _).trans ((htri.trans hsum).trans (le_of_eq (by ring)))
  have hd_norm : ‖d‖ ≤ c * (‖e‖ ^ 2 + ‖eR‖ ^ 2 / ‖eN‖) := by
    have he3_div : ‖e‖ ^ 3 / ‖eN‖ ≤ 2 * ‖e‖ ^ 2 := by
      rw [div_le_iff₀ hxN_pos]
      exact (le_of_eq (by ring : ‖e‖ ^ 3 = ‖e‖ * ‖e‖ ^ 2)).trans
        ((mul_le_mul_of_nonneg_right he_le_N (sq_nonneg _)).trans (le_of_eq (by ring)))
    have hc1 : C_N * (2 * ((9 / 4 : ℝ) * M₃ + (3 / 2 : ℝ) * M₃ * C_T)) +
        C_R' * ((1 / 2 : ℝ) * M₂ + (9 / 4 : ℝ) * M₃ + M₂ * C_T) ≤ c := by
      have hpos : 0 ≤ C_N * (M₂ * C_T) := mul_nonneg hCN (by positivity); linarith
    have hc2 : C_N * (M₂ * C_T) ≤ c := by
      have h1 : 0 ≤ C_N * (2 * ((9 / 4 : ℝ) * M₃ + (3 / 2 : ℝ) * M₃ * C_T)) :=
        mul_nonneg hCN (by positivity)
      have h2 : 0 ≤ C_R' * ((1 / 2 : ℝ) * M₂ + (9 / 4 : ℝ) * M₃ + M₂ * C_T) :=
        mul_nonneg hCR' (by positivity)
      linarith
    calc ‖d‖ ≤ C_N * ‖nullProj A u‖ / ‖eN‖ + C_R' * ‖rangeProj A u‖ :=
          (congrArg norm hd_inv).le.trans (hfinv_bound u)
      _ ≤ C_N * ((M₂ * C_T) * ‖eR‖ ^ 2 +
            ((9 / 4 : ℝ) * M₃ + (3 / 2 : ℝ) * M₃ * C_T) * ‖e‖ ^ 3) / ‖eN‖ +
            C_R' * (((1 / 2 : ℝ) * M₂ + (9 / 4 : ℝ) * M₃ + M₂ * C_T) * ‖e‖ ^ 2) := by gcongr
      _ = C_N * (M₂ * C_T) * (‖eR‖ ^ 2 / ‖eN‖) +
            C_N * ((9 / 4 : ℝ) * M₃ + (3 / 2 : ℝ) * M₃ * C_T) * (‖e‖ ^ 3 / ‖eN‖) +
            C_R' * ((1 / 2 : ℝ) * M₂ + (9 / 4 : ℝ) * M₃ + M₂ * C_T) * ‖e‖ ^ 2 := by ring
      _ ≤ C_N * (M₂ * C_T) * (‖eR‖ ^ 2 / ‖eN‖) +
            C_N * ((9 / 4 : ℝ) * M₃ + (3 / 2 : ℝ) * M₃ * C_T) * (2 * ‖e‖ ^ 2) +
            C_R' * ((1 / 2 : ℝ) * M₂ + (9 / 4 : ℝ) * M₃ + M₂ * C_T) * ‖e‖ ^ 2 := by gcongr
      _ ≤ c * ‖e‖ ^ 2 + c * (‖eR‖ ^ 2 / ‖eN‖) := by
          have h1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖e‖)
          have h2 := mul_le_mul_of_nonneg_right hc2 (div_nonneg (sq_nonneg ‖eR‖) hxN_pos.le)
          linarith
      _ = c * (‖e‖ ^ 2 + ‖eR‖ ^ 2 / ‖eN‖) := by ring
  have heR_div_sq : ‖eR‖ ^ 2 / ‖eN‖ ≤ sigmaHat ^ 2 * ‖eN‖ := by
    rw [div_le_iff₀ hxN_pos]
    exact (pow_le_pow_left₀ (norm_nonneg _) hx_cone.le 2).trans (le_of_eq (by ring))
  have hd_lin : ‖d‖ ≤ 2 * c * ‖e‖ := by
    have he2_le : ‖e‖ ^ 2 ≤ ‖e‖ :=
      (sq ‖e‖).le.trans ((mul_le_mul_of_nonneg_right hx_norm1.le (norm_nonneg _)).trans
        (one_mul _).le)
    have heR_le_e : ‖eR‖ ^ 2 / ‖eN‖ ≤ ‖e‖ :=
      heR_div_sq.trans <|
        (mul_le_mul (pow_le_pow_left₀ hsigma0.le hsigma_le1 2) (norm_nullProj_le A e)
          (norm_nonneg _) (by positivity)).trans (by norm_num)
    calc ‖d‖ ≤ c * (‖e‖ + ‖e‖) := hd_norm.trans (by gcongr)
      _ = 2 * c * ‖e‖ := by ring
  have hw_norm : ‖newtonStep f x‖ ≤ C_w * ‖e‖ := by
    have hw_eq : newtonStep f x =
        -(1 / 2 : ℝ) • eN + (Tx - ContinuousLinearMap.id ℝ E) eR + d := by
      dsimp [d]; rw [sub_apply, ContinuousLinearMap.id_apply]; simp only [neg_smul]
      have he_decomp : eN + eR = e := nullProj_add_rangeProj hperp e
      have hhalf : (1 / 2 : ℝ) • eN + (1 / 2 : ℝ) • eN = eN := by rw [← add_smul]; norm_num
      calc newtonStep f x
          = ((1 / 2 : ℝ) • eN + (1 / 2 : ℝ) • eN + eR) + newtonStep f x -
              (1 / 2 : ℝ) • eN - Tx eR + (-((1 / 2 : ℝ) • eN) + (Tx eR - eR)) := by abel
        _ = -((1 / 2 : ℝ) • eN) + (Tx eR - eR) +
              (x + newtonStep f x - xStar - ((1 / 2 : ℝ) • eN + Tx eR)) := by
              rw [hhalf, he_decomp]; dsimp [e]; abel
    have hTxI_norm : ‖Tx - ContinuousLinearMap.id ℝ E‖ ≤ C_T + 1 :=
      (norm_sub_le _ _).trans (add_le_add hT_norm ContinuousLinearMap.norm_id_le)
    rw [hw_eq]
    calc ‖-(1 / 2 : ℝ) • eN + (Tx - ContinuousLinearMap.id ℝ E) eR + d‖
        ≤ ‖-(1 / 2 : ℝ) • eN‖ + ‖(Tx - ContinuousLinearMap.id ℝ E) eR‖ + ‖d‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ (1 / 2 : ℝ) * ‖eN‖ + (C_T + 1) * ‖eR‖ + 2 * c * ‖e‖ := by
          refine add_le_add (add_le_add ?_ ?_) hd_lin
          · rw [norm_smul, Real.norm_of_nonpos (by norm_num)]; norm_num
          · exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right hTxI_norm (norm_nonneg _))
      _ ≤ (1 / 2 : ℝ) * ‖e‖ + (C_T + 1) * ‖e‖ + 2 * c * ‖e‖ := by
          gcongr
          · exact norm_nullProj_le A e
          · exact norm_rangeProj_le A e
      _ ≤ C_w * ‖e‖ := by have h1 := mul_le_mul_of_nonneg_right hCw (norm_nonneg e); linarith
  have hnext_R : ‖rangeProj A (newtonNext f x - xStar)‖ ≤ C_R * ‖e‖ ^ 2 := by
    have hA_next : A (newtonNext f x - xStar) =
        -((1 / 2 : ℝ) • B e e + ContDiff.taylorRemainder2 f xStar e) -
          (fderiv ℝ f x - A) (newtonStep f x) := by
      have hrem0 := ContDiff.taylorRemainder2_def f xStar e
      rw [show xStar + e = x by dsimp [e]; abel, hf0] at hrem0
      have hrem_full : f x - A e =
          (1 / 2 : ℝ) • B e e + ContDiff.taylorRemainder2 f xStar e := by rw [hrem0]; abel
      have hf_step : A (newtonStep f x) = -f x - (fderiv ℝ f x - A) (newtonStep f x) := by
        simp only [sub_apply]; rw [hfw]; abel
      rw [newtonNext_apply, show x + newtonStep f x - xStar = e + newtonStep f x by dsimp [e]; abel,
        map_add, hf_step, ← hrem_full]; abel
    have hrem_xStar : ‖ContDiff.taylorRemainder2 f xStar e‖ ≤ (1 / 2 : ℝ) * M₃ * ‖e‖ ^ 3 :=
      norm_taylorRemainder2_le_of_closedBall hf hM₃0 (fun z hz ↦ (hM z hz).2)
        hxStar_ball (by rw [show xStar + e = x by dsimp [e]; abel]; exact hx_ball)
    have hfA_le : ‖fderiv ℝ f x - A‖ ≤ M₂ * ‖e‖ :=
      norm_fderiv_sub_le_of_closedBall hf hM₂0 (fun z hz ↦ (hM z hz).1) hx_ball hxStar_ball
    have hA_norm : ‖A (newtonNext f x - xStar)‖ ≤
        ((1 / 2 : ℝ) * M₂ + (1 / 2 : ℝ) * M₃ + M₂ * C_w) * ‖e‖ ^ 2 := by
      have hBee : ‖(1 / 2 : ℝ) • B e e‖ ≤ (1 / 2 : ℝ) * M₂ * ‖e‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        have h1 := norm_op2_apply_le hB_le e e
        linarith [show M₂ * ‖e‖ * ‖e‖ = M₂ * ‖e‖ ^ 2 by ring]
      have hrem_sq : ‖ContDiff.taylorRemainder2 f xStar e‖ ≤ (1 / 2 : ℝ) * M₃ * ‖e‖ ^ 2 := by
        calc ‖ContDiff.taylorRemainder2 f xStar e‖ ≤ (1 / 2 : ℝ) * M₃ * (‖e‖ * ‖e‖ ^ 2) := by
              linarith [show ‖e‖ ^ 3 = ‖e‖ * ‖e‖ ^ 2 by ring]
          _ ≤ (1 / 2 : ℝ) * M₃ * (1 * ‖e‖ ^ 2) := by gcongr
          _ = (1 / 2 : ℝ) * M₃ * ‖e‖ ^ 2 := by ring
      have hfw_err : ‖(fderiv ℝ f x - A) (newtonStep f x)‖ ≤ M₂ * C_w * ‖e‖ ^ 2 :=
        (ContinuousLinearMap.le_opNorm _ _).trans <|
          (mul_le_mul hfA_le hw_norm (norm_nonneg _) (mul_nonneg hM₂0 (norm_nonneg _))).trans
            (le_of_eq (by ring))
      have htri := norm_sub_le (-((1 / 2 : ℝ) • B e e + ContDiff.taylorRemainder2 f xStar e))
        ((fderiv ℝ f x - A) (newtonStep f x))
      rw [norm_neg] at htri
      have h2 := norm_add_le ((1 / 2 : ℝ) • B e e) (ContDiff.taylorRemainder2 f xStar e)
      rw [hA_next]; linarith
    rw [← rangeRightInv_apply_self hperp (newtonNext f x - xStar)]
    exact ((ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_left hA_norm (norm_nonneg _)).trans (le_of_eq (by ring)))).trans
      (mul_le_mul_of_nonneg_right hCR (sq_nonneg _))
  have hnext_N_pert : ‖nullProj A (Tx eR + d)‖ ≤ (1 / 4 : ℝ) * ‖eN‖ := by
    calc ‖nullProj A (Tx eR + d)‖
        ≤ C_T * ‖eR‖ + c * (‖e‖ ^ 2 + ‖eR‖ ^ 2 / ‖eN‖) :=
          ((norm_nullProj_le A _).trans (norm_add_le _ _)).trans (add_le_add hTx_eR_norm hd_norm)
      _ ≤ C_T * (sigmaHat * ‖eN‖) + c * ((2 * ‖eN‖) * ‖e‖ + sigmaHat ^ 2 * ‖eN‖) := by
          gcongr
          calc ‖e‖ ^ 2 = ‖e‖ * ‖e‖ := sq _
            _ ≤ (2 * ‖eN‖) * ‖e‖ := mul_le_mul_of_nonneg_right he_le_N (norm_nonneg _)
      _ = (C_T * sigmaHat + c * sigmaHat ^ 2 + 2 * c * ‖e‖) * ‖eN‖ := by ring
      _ ≤ (1 / 8 + 1 / 8) * ‖eN‖ := by gcongr
      _ ≤ (1 / 4 : ℝ) * ‖eN‖ := by linarith
  have hnext_N_eq : nullProj A (newtonNext f x - xStar) =
      (1 / 2 : ℝ) • eN + nullProj A (Tx eR + d) := by
    rw [show newtonNext f x - xStar = (1 / 2 : ℝ) • eN + (Tx eR + d) by dsimp [d]; abel,
      map_add, map_smul, nullProj_nullProj]
  have hnext_N_lower : (1 / 4 : ℝ) * ‖eN‖ ≤ ‖nullProj A (newtonNext f x - xStar)‖ := by
    have hrev := norm_sub_norm_le ((1 / 2 : ℝ) • eN) (-nullProj A (Tx eR + d))
    rw [sub_neg_eq_add, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), ← hnext_N_eq] at hrev
    linarith
  have hnext_N_upper : ‖nullProj A (newtonNext f x - xStar)‖ ≤ (3 / 4 : ℝ) * ‖eN‖ := by
    have hhalf_eN : ‖(1 / 2 : ℝ) • eN‖ = (1 / 2 : ℝ) * ‖eN‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    rw [hnext_N_eq]
    exact (norm_add_le _ _).trans
      ((add_le_add hhalf_eN.le hnext_N_pert).trans (le_of_eq (by ring)))
  exact ⟨hT_norm, hd_norm, hnext_R, hnext_N_lower, hnext_N_upper, hw_norm⟩

/-- **Newton Step Expansion on the Singular Cone** (`DaPoRe24_ACSE.tex:521-547`,
Dallas--Pollock 2023 Prop. 3.1): for $f \in C^3$ with $f(x^*) = 0$, $R \perp N$, $\dim N = 1$,
and $\hat{D}(\varphi)$ invertible, for sufficiently small $\hat{\rho} > 0$ and $\hat{\sigma} > 0$,
every $x \in \hat{W}$ satisfies:
1. $f'(x)$ is invertible,
2. $\|T(x)\| \le C_T$ and $P_R T(x) v = 0$,
3. $w(x) = -\frac{1}{2} P_N e + (T(x) - I) P_R e + r(x)$ and
   $x + w(x) - x^* = \frac{1}{2} P_N e + T(x) P_R e + r(x)$ with
   $\|r(x)\| \le c (\|e\|^2 + \|P_R e\|^2 / \|P_N e\|)$,
4. $\|P_R(x + w(x) - x^*)\| \le C_R \|e\|^2$,
5. $\frac{1}{4}\|P_N e\| \le \|P_N(x + w(x) - x^*)\| \le \frac{3}{4}\|P_N e\|$, and
6. $\|w(x)\| \le C_w \|e\|$. -/
theorem singular_newton_step_expansion {f : E → E} {xStar φ : E}
    (hf : ContDiff ℝ 3 f) (hf0 : f xStar = 0)
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar)))
    (hdim : Module.finrank ℝ (nullSubspace (fderiv ℝ f xStar)) = 1)
    (hφ_mem : φ ∈ nullSubspace (fderiv ℝ f xStar)) (hφ_ne : φ ≠ 0)
    (hD_unit : IsUnit (twoRegularNullOp f xStar φ)) :
    ∃ rho₀ > 0, ∃ sigma₀ > 0, ∃ C_T > 0, ∃ C_R > 0, ∃ C_w > 0, ∃ c > 0,
      ∀ {rhoHat sigmaHat : ℝ}, 0 < rhoHat → rhoHat ≤ rho₀ →
        0 < sigmaHat → sigmaHat ≤ sigma₀ →
        ∀ {x : E}, x ∈ singularCone (fderiv ℝ f xStar) xStar rhoHat sigmaHat →
          let A := fderiv ℝ f xStar
          let e := x - xStar
          IsUnit (fderiv ℝ f x) ∧
          ‖singularMixedOp f xStar x‖ ≤ C_T ∧
          (∀ v : E, rangeProj A (singularMixedOp f xStar x v) = 0) ∧
          ‖newtonStep f x -
            (-(1 / 2 : ℝ) • nullProj A e +
              (singularMixedOp f xStar x - ContinuousLinearMap.id ℝ E) (rangeProj A e))‖ ≤
            c * (‖e‖ ^ 2 + ‖rangeProj A e‖ ^ 2 / ‖nullProj A e‖) ∧
          ‖newtonNext f x - xStar -
            ((1 / 2 : ℝ) • nullProj A e + singularMixedOp f xStar x (rangeProj A e))‖ ≤
            c * (‖e‖ ^ 2 + ‖rangeProj A e‖ ^ 2 / ‖nullProj A e‖) ∧
          ‖rangeProj A (newtonNext f x - xStar)‖ ≤ C_R * ‖e‖ ^ 2 ∧
          (1 / 4 : ℝ) * ‖nullProj A e‖ ≤ ‖nullProj A (newtonNext f x - xStar)‖ ∧
          ‖nullProj A (newtonNext f x - xStar)‖ ≤ (3 / 4 : ℝ) * ‖nullProj A e‖ ∧
          ‖newtonStep f x‖ ≤ C_w * ‖e‖ := by
  obtain ⟨rho₁, hrho₁, sigma₁, hsigma₁, C_N, hCN, C_R', hCR', hjac⟩ :=
    singular_jacobian_invertible hf hperp hdim hφ_mem hφ_ne hD_unit
  obtain ⟨M₁, M₂, M₃, _, hM₂0, hM₃0, hM⟩ := exists_closedBall_c3_bounds hf xStar
  let A := fderiv ℝ f xStar
  let C_D := ‖φ‖ * ‖(twoRegularNullOp f xStar φ).inverse‖
  let C_T := C_D * M₂ + 1
  let K_N1 := M₂ * C_T
  let K_N2 := (9 / 4 : ℝ) * M₃ + (3 / 2 : ℝ) * M₃ * C_T
  let K_R := (1 / 2 : ℝ) * M₂ + (9 / 4 : ℝ) * M₃ + M₂ * C_T
  let c := C_N * (K_N1 + 2 * K_N2) + C_R' * K_R + 1
  let C_w := (1 / 2 : ℝ) + C_T + 1 + 2 * c
  let C_R := ‖rangeRightInv A‖ * (M₂ + M₃ + M₂ * C_w) + 1
  let sigma₀ := min (min sigma₁ 1) (1 / (8 * (C_T + c) + 1))
  let rho₀ := min (min rho₁ 1) (1 / (32 * c + 1))
  have hCT_pos : 0 < C_T := by dsimp [C_T]; positivity
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine ⟨rho₀, by positivity, sigma₀, by positivity, C_T, hCT_pos, C_R, by positivity,
    C_w, by positivity, c, hc_pos, ?_⟩
  intro rhoHat sigmaHat hrho0 hrho hsigma0 hsigma x hx
  have hrho_le1 : rhoHat ≤ 1 := hrho.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsigma_le1 : sigmaHat ≤ 1 := hsigma.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨_, hf_unit, _, _, hfinv_bound⟩ :=
    hjac hrho0 (hrho.trans ((min_le_left _ _).trans (min_le_left _ _)))
      hsigma0 (hsigma.trans ((min_le_left _ _).trans (min_le_left _ _))) hx
  have hx_cone := hx
  rw [mem_singularCone_iff, dist_eq_norm] at hx_cone
  have hs1 : sigmaHat ≤ 1 / (8 * (C_T + c) + 1) := hsigma.trans (min_le_right _ _)
  have hsq_le : sigmaHat ^ 2 ≤ sigmaHat :=
    (sq sigmaHat).le.trans ((mul_le_mul_of_nonneg_right hsigma_le1 hsigma0.le).trans (one_mul _).le)
  have hsigma_small : C_T * sigmaHat + c * sigmaHat ^ 2 ≤ 1 / 8 := by
    calc C_T * sigmaHat + c * sigmaHat ^ 2
        ≤ (C_T + c) * sigmaHat := by have := mul_le_mul_of_nonneg_left hsq_le hc_pos.le; linarith
      _ ≤ (C_T + c) * (1 / (8 * (C_T + c) + 1)) := mul_le_mul_of_nonneg_left hs1 (by linarith)
      _ ≤ 1 / 8 := by rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have hr1 : ‖x - xStar‖ ≤ 1 / (32 * c + 1) := hx_cone.1.le.trans (hrho.trans (min_le_right _ _))
  have h_c_rho : 2 * c * ‖x - xStar‖ ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hr1 (by linarith)).trans
      (by rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith)
  have hCR_le : ‖rangeRightInv A‖ * ((1 / 2 : ℝ) * M₂ + (1 / 2 : ℝ) * M₃ + M₂ * C_w) ≤ C_R := by
    dsimp [C_R]
    have h1 : (1 / 2 : ℝ) * M₂ + (1 / 2 : ℝ) * M₃ + M₂ * C_w ≤ M₂ + M₃ + M₂ * C_w := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (rangeRightInv A)); linarith
  obtain ⟨hT_norm, hnext_exp, hnext_R, hnext_N_lower, hnext_N_upper, hw_norm⟩ :=
    singular_newton_step_pointwise hf hf0 hperp hdim hφ_mem hφ_ne hD_unit
      hM₂0 hM₃0 (fun z hz ↦ ⟨(hM z hz).2.1, (hM z hz).2.2⟩)
      hCN.le hCR'.le hCT_pos hc_pos (by dsimp [C_T]; linarith)
      (by dsimp [c, K_N1, K_N2, K_R]; linarith)
      (by dsimp [C_w]; linarith) hCR_le hsigma0 hsigma_le1 hsigma_small
      (lt_of_lt_of_le hx_cone.1 hrho_le1) hx_cone.2 h_c_rho hf_unit hfinv_bound
  have hw_exp : ‖newtonStep f x -
      (-(1 / 2 : ℝ) • nullProj A (x - xStar) +
        (singularMixedOp f xStar x - ContinuousLinearMap.id ℝ E)
          (rangeProj A (x - xStar)))‖ ≤
      c * (‖x - xStar‖ ^ 2 +
        ‖rangeProj A (x - xStar)‖ ^ 2 / ‖nullProj A (x - xStar)‖) := by
    have he_decomp := nullProj_add_rangeProj hperp (x - xStar)
    have hhalf : (1 / 2 : ℝ) • nullProj A (x - xStar) + (1 / 2 : ℝ) • nullProj A (x - xStar) =
        nullProj A (x - xStar) := by rw [← add_smul]; norm_num
    have hdiff : newtonStep f x -
        (-(1 / 2 : ℝ) • nullProj A (x - xStar) +
          (singularMixedOp f xStar x - ContinuousLinearMap.id ℝ E)
            (rangeProj A (x - xStar))) =
        newtonNext f x - xStar -
          ((1 / 2 : ℝ) • nullProj A (x - xStar) +
            singularMixedOp f xStar x (rangeProj A (x - xStar))) := by
      rw [newtonNext_apply, sub_apply, ContinuousLinearMap.id_apply]; simp only [neg_smul]
      calc newtonStep f x - (-((1 / 2 : ℝ) • nullProj A (x - xStar)) +
            (singularMixedOp f xStar x (rangeProj A (x - xStar)) - rangeProj A (x - xStar)))
          = ((1 / 2 : ℝ) • nullProj A (x - xStar) + (1 / 2 : ℝ) • nullProj A (x - xStar) +
              rangeProj A (x - xStar)) + newtonStep f x - (1 / 2 : ℝ) • nullProj A (x - xStar) -
              singularMixedOp f xStar x (rangeProj A (x - xStar)) := by abel
        _ = x + newtonStep f x - xStar - ((1 / 2 : ℝ) • nullProj A (x - xStar) +
              singularMixedOp f xStar x (rangeProj A (x - xStar))) := by
            rw [hhalf, he_decomp]; abel
    rw [hdiff]; exact hnext_exp
  exact ⟨hf_unit, hT_norm, fun v ↦ rangeProj_singularMixedOp f xStar x v hperp, hw_exp,
    hnext_exp, hnext_R, hnext_N_lower, hnext_N_upper, hw_norm⟩

/-- **Quadratic-Range Corollary of the Newton Step Expansion** (`DaPoRe24_ACSE.tex:521-535`):
when $\|P_R(x - x^*)\| \le M_R \|x - x^*\|^2$ in addition to $x \in \hat{W}$, the anisotropic term
$\|P_R e\|^2 / \|P_N e\|$ is $O(\|e\|^3) \le O(\|e\|^2)$, yielding a pure $O(\|x - x^*\|^2)$
remainder bound in both $w(x)$ and $x + w(x) - x^*$. -/
theorem singular_newton_step_expansion_of_range_sq {f : E → E} {xStar φ : E}
    (hf : ContDiff ℝ 3 f) (hf0 : f xStar = 0)
    (hperp : Submodule.IsOrtho (rangeSubspace (fderiv ℝ f xStar))
      (nullSubspace (fderiv ℝ f xStar)))
    (hdim : Module.finrank ℝ (nullSubspace (fderiv ℝ f xStar)) = 1)
    (hφ_mem : φ ∈ nullSubspace (fderiv ℝ f xStar)) (hφ_ne : φ ≠ 0)
    (hD_unit : IsUnit (twoRegularNullOp f xStar φ))
    {M_R : ℝ} (_hM_R : 0 ≤ M_R) :
    ∃ rho₀ > 0, ∃ sigma₀ > 0, ∃ C_T > 0, ∃ C_R > 0, ∃ c > 0,
      ∀ {rhoHat sigmaHat : ℝ}, 0 < rhoHat → rhoHat ≤ rho₀ →
        0 < sigmaHat → sigmaHat ≤ sigma₀ →
        ∀ {x : E}, x ∈ singularCone (fderiv ℝ f xStar) xStar rhoHat sigmaHat →
          ‖rangeProj (fderiv ℝ f xStar) (x - xStar)‖ ≤ M_R * ‖x - xStar‖ ^ 2 →
          let A := fderiv ℝ f xStar
          let e := x - xStar
          IsUnit (fderiv ℝ f x) ∧
          ‖singularMixedOp f xStar x‖ ≤ C_T ∧
          (∀ v : E, rangeProj A (singularMixedOp f xStar x v) = 0) ∧
          ‖newtonStep f x -
            (-(1 / 2 : ℝ) • nullProj A e +
              (singularMixedOp f xStar x - ContinuousLinearMap.id ℝ E) (rangeProj A e))‖ ≤
            c * ‖e‖ ^ 2 ∧
          ‖newtonNext f x - xStar -
            ((1 / 2 : ℝ) • nullProj A e + singularMixedOp f xStar x (rangeProj A e))‖ ≤
            c * ‖e‖ ^ 2 ∧
          ‖rangeProj A (newtonNext f x - xStar)‖ ≤ C_R * ‖e‖ ^ 2 := by
  obtain ⟨rho₁, hrho₁, sigma₁, hsigma₁, C_T, hCT, C_R, hCR, _, _, c₀, hc₀, hexp⟩ :=
    singular_newton_step_expansion hf hf0 hperp hdim hφ_mem hφ_ne hD_unit
  let rho₀ := min rho₁ 1
  let sigma₀ := min sigma₁ 1
  let c := c₀ * (1 + 2 * M_R ^ 2)
  refine ⟨rho₀, by positivity, sigma₀, by positivity, C_T, hCT, C_R, hCR, c, by positivity, ?_⟩
  intro rhoHat sigmaHat hrho0 hrho hsigma0 hsigma x hx hxR
  have hsigma_le1 : sigmaHat ≤ 1 := hsigma.trans (min_le_right _ _)
  obtain ⟨hf_unit, hT_norm, hT_range, hw_exp, hnext_exp, hnext_R, _, _, _⟩ :=
    hexp hrho0 (hrho.trans (min_le_left _ _)) hsigma0 (hsigma.trans (min_le_left _ _)) hx
  let A := fderiv ℝ f xStar
  let e := x - xStar
  obtain ⟨hxN_pos, _⟩ := nullProj_sub_ne_zero_of_mem_singularCone hsigma0 hx
  have hx_cone := hx
  rw [mem_singularCone_iff, dist_eq_norm] at hx_cone
  have he_le1 : ‖e‖ ≤ 1 := hx_cone.1.le.trans (hrho.trans (min_le_right _ _))
  have he_le_N : ‖e‖ ≤ 2 * ‖nullProj A e‖ :=
    (norm_sub_le_of_mem_singularCone hperp hx).trans (by gcongr; linarith)
  have heR_div : ‖rangeProj A e‖ ^ 2 / ‖nullProj A e‖ ≤ 2 * M_R ^ 2 * ‖e‖ ^ 2 := by
    rw [div_le_iff₀ hxN_pos]
    calc ‖rangeProj A e‖ ^ 2 ≤ (M_R * ‖e‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
      _ = M_R ^ 2 * ‖e‖ ^ 2 * (‖e‖ * ‖e‖) := by ring
      _ ≤ M_R ^ 2 * ‖e‖ ^ 2 * (1 * (2 * ‖nullProj A e‖)) := by gcongr
      _ = 2 * M_R ^ 2 * ‖e‖ ^ 2 * ‖nullProj A e‖ := by ring
  have hcomb : c₀ * (‖e‖ ^ 2 + ‖rangeProj A e‖ ^ 2 / ‖nullProj A e‖) ≤ c * ‖e‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (add_le_add_right heR_div _) hc₀.le).trans
      (by dsimp [c]; ring_nf; exact le_rfl)
  exact ⟨hf_unit, hT_norm, hT_range, hw_exp.trans hcomb, hnext_exp.trans hcomb, hnext_R⟩

end SingularNewtonExpansion

end Papers.arxiv_2402_09295
