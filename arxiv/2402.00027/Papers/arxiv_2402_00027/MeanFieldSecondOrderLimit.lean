module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Wacker, "Perspectives on locally
   weighted ensemble Kalman methods", arXiv:2402.00027, https://arxiv.org/abs/2402.00027.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00027.KernelAndMoments
public import Papers.arxiv_2402_00027.MeanFieldLimit

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Unconditional Large-Bandwidth Limit of the Mean-Field Second-Order Derivative

Unconditional large-bandwidth ($r \to \infty$) vanishing of the mean-field second-order
approximate derivative $\underline{D}_{\kappa_r}^2 A(x)[f, g] \to 0$ and convergence of the
second-order approximation $\underline{A}_x^{(2)}(\xi) \to \underline{A}_0(\xi)$ for any
probability measure $\nu$ on `EuclideanSpace ℝ (Fin d)` with finite second moments
(`MemLp id 2 ν`, `MemLp A 2 ν`) and invertible unweighted covariance $\underline{C}_{u,u}$,
with no compact-support restriction on $\nu$.

## Main declarations

* `Papers.arxiv_2402_00027.tendsto_meanFieldSecondApproxDeriv_atTop`: unconditional $L^2(\nu)$
  large-bandwidth vanishing $\underline{D}_{\kappa_r}^2 A(x)[f, g] \to 0$ as $r \to \infty$.
* `Papers.arxiv_2402_00027.tendsto_meanFieldQuadApprox_atTop`: unconditional large-bandwidth
  convergence $\underline{A}_x^{(2)}(\xi) \to \underline{A}_0(\xi)$ as $r \to \infty$.

## Source correspondence

Corresponds to `article_v4.tex` (`arXiv:2402.00027v3`):
* Section 3.3 (`sec:func_approx`, Lemma `Properties of the mean field approximation`, item 2,
  third bullet, line 504; lines 496–525); see `Papers/arxiv_2402_00027/README.md`
  (`## Formalization Notes`) and `Papers/arxiv_2402_00027/AsymptoticCounterexamples.lean` for
  sharp counterexamples when `MemLp A 2 ν` is omitted or when $\underline{A}_x^{(2)} \to 0$ is
  asserted literally.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2402_00027

section LargeBandwidthSecondOrder

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma meanFieldWeight_normalizedGaussian_eq_gaussian (d : ℕ) {r : ℝ} (hr : 0 < r)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (x z : EuclideanSpace ℝ (Fin d)) :
    meanFieldWeight (normalizedGaussianKernel d r) ν x z =
      meanFieldWeight (gaussianKernel r) ν x z := by
  simp only [meanFieldWeight_apply, normalizedGaussianKernel_apply, gaussianKernel_apply,
    integral_const_mul]
  have hc : (2 * Real.pi * r) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  exact mul_div_mul_left _ _ hc

private lemma norm_smulRight_inner_le {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (u : E) (v : G) :
    ‖(innerSL ℝ u).smulRight v‖ ≤ ‖u‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [norm_smul, Real.norm_eq_abs]
  calc |⟪u, w⟫_ℝ| * ‖v‖ ≤ (‖u‖ * ‖w‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
    _ = (‖u‖ * ‖v‖) * ‖w‖ := by ring

private lemma norm_smulRight_inner_sub_le {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (u₁ u₂ : E) (v₁ v₂ : G) :
    ‖(innerSL ℝ u₁).smulRight v₁ - (innerSL ℝ u₂).smulRight v₂‖ ≤
      ‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖ := by
  have hsplit : (innerSL ℝ u₁).smulRight v₁ - (innerSL ℝ u₂).smulRight v₂ =
      (innerSL ℝ (u₁ - u₂)).smulRight v₁ + (innerSL ℝ u₂).smulRight (v₁ - v₂) := by
    ext w; simp [sub_smul, smul_sub]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_smulRight_inner_le (u₁ - u₂) v₁)
    (norm_smulRight_inner_le u₂ (v₁ - v₂)))

private lemma tendsto_inner_smulRight {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {α : Type*} {l : Filter α}
    {u : α → E} {u₀ : E} (hu : Tendsto u l (𝓝 u₀))
    {v : α → G} {v₀ : G} (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun a ↦ (innerSL ℝ (u a)).smulRight (v a)) l (𝓝 ((innerSL ℝ u₀).smulRight v₀)) := by
  rw [Metric.tendsto_nhds] at hu hv ⊢
  intro ε hε
  let M : ℝ := ‖u₀‖ + ‖v₀‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [hu δ hδ, hv δ hδ] with a hua hva
  rw [dist_eq_norm] at hua hva ⊢
  have hv_le : ‖v a‖ ≤ M := by
    have h1 : ‖v a‖ ≤ ‖v a - v₀‖ + ‖v₀‖ := by
      calc ‖v a‖ = ‖(v a - v₀) + v₀‖ := by abel_nf
        _ ≤ ‖v a - v₀‖ + ‖v₀‖ := norm_add_le _ _
    have h2 : δ ≤ 1 := min_le_left _ _
    dsimp [M]; linarith [norm_nonneg u₀]
  have hu₀_le : ‖u₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg v₀]
  have hδ_le : δ ≤ ε / (3 * M) := min_le_right _ _
  have ht1 : ‖u a - u₀‖ * ‖v a‖ ≤ (ε / (3 * M)) * M :=
    mul_le_mul (le_trans hua.le hδ_le) hv_le (norm_nonneg _) (by positivity)
  have ht2 : ‖u₀‖ * ‖v a - v₀‖ ≤ M * (ε / (3 * M)) :=
    mul_le_mul hu₀_le (le_trans hva.le hδ_le) (norm_nonneg _) hM.le
  have hsum : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by field_simp; ring
  calc ‖(innerSL ℝ (u a)).smulRight (v a) - (innerSL ℝ u₀).smulRight v₀‖
      ≤ ‖u a - u₀‖ * ‖v a‖ + ‖u₀‖ * ‖v a - v₀‖ := norm_smulRight_inner_sub_le _ _ _ _
    _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) := add_le_add ht1 ht2
    _ = 2 * ε / 3 := hsum
    _ < ε := by linarith

private lemma continuous_inner_smulRight {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {X : Type*} [TopologicalSpace X] {u : X → E} (hu : Continuous u)
    {v : X → G} (hv : Continuous v) :
    Continuous (fun x ↦ (innerSL ℝ (u x)).smulRight (v x)) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_inner_smulRight hu.continuousAt hv.continuousAt

private lemma continuous_smulRight {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] :
    Continuous (fun p : (E →L[ℝ] ℝ) × G ↦ p.1.smulRight p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨L₀, v₀⟩ ε hε
  let M : ℝ := ‖L₀‖ + ‖v₀‖ + 2
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨min 1 (ε / (3 * M)), lt_min zero_lt_one (div_pos hε (by positivity)), fun ⟨L, v⟩ hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  have hv_le : ‖v‖ ≤ M := by
    have h1 : ‖v‖ ≤ ‖v - v₀‖ + ‖v₀‖ := by
      calc ‖v‖ = ‖(v - v₀) + v₀‖ := by abel_nf
        _ ≤ ‖v - v₀‖ + ‖v₀‖ := norm_add_le _ _
    have h2 : ‖v - v₀‖ ≤ 1 := le_trans hp.2.le (min_le_left _ _)
    dsimp [M]; linarith [norm_nonneg L₀]
  have hL₀_le : ‖L₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg v₀]
  have hL_le : ‖L - L₀‖ ≤ ε / (3 * M) := le_trans hp.1.le (min_le_right _ _)
  have hv_sub_le : ‖v - v₀‖ ≤ ε / (3 * M) := le_trans hp.2.le (min_le_right _ _)
  have hsplit : L.smulRight v - L₀.smulRight v₀ =
      (L - L₀).smulRight v + L₀.smulRight (v - v₀) := by
    ext w; simp [sub_smul, smul_sub]
  have hn1 : ‖(L - L₀).smulRight v‖ ≤ ‖L - L₀‖ * ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun w ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖(L - L₀) w‖ * ‖v‖ ≤ (‖L - L₀‖ * ‖w‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = (‖L - L₀‖ * ‖v‖) * ‖w‖ := by ring
  have hn2 : ‖L₀.smulRight (v - v₀)‖ ≤ ‖L₀‖ * ‖v - v₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun w ↦ ?_
    simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
    calc ‖L₀ w‖ * ‖v - v₀‖ ≤ (‖L₀‖ * ‖w‖) * ‖v - v₀‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = (‖L₀‖ * ‖v - v₀‖) * ‖w‖ := by ring
  have ht1 : ‖L - L₀‖ * ‖v‖ ≤ (ε / (3 * M)) * M :=
    mul_le_mul hL_le hv_le (norm_nonneg _) (by positivity)
  have ht2 : ‖L₀‖ * ‖v - v₀‖ ≤ M * (ε / (3 * M)) :=
    mul_le_mul hL₀_le hv_sub_le (norm_nonneg _) hM.le
  have hsum : (ε / (3 * M)) * M + M * (ε / (3 * M)) = 2 * ε / 3 := by field_simp; ring
  rw [dist_eq_norm, hsplit]
  calc ‖(L - L₀).smulRight v + L₀.smulRight (v - v₀)‖
      ≤ ‖(L - L₀).smulRight v‖ + ‖L₀.smulRight (v - v₀)‖ := norm_add_le _ _
    _ ≤ ‖L - L₀‖ * ‖v‖ + ‖L₀‖ * ‖v - v₀‖ := add_le_add hn1 hn2
    _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) := add_le_add ht1 ht2
    _ = 2 * ε / 3 := hsum
    _ < ε := by linarith

private lemma gaussianKernel_le_one {r : ℝ} (hr : 0 < r)
    (z w : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel r z w ≤ 1 := by
  rw [gaussianKernel_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)

private lemma integrable_gaussianKernel
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (gaussianKernel r z) ν := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun w ↦ ?_)
  · have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel r z w) := by
      simp only [gaussianKernel_apply]; fun_prop
    exact hcont.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
    exact gaussianKernel_le_one hr z w

private lemma integral_gaussianKernel_pos
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (z : EuclideanSpace ℝ (Fin d)) :
    0 < ∫ w, gaussianKernel r z w ∂ν := by
  have hint := integrable_gaussianKernel ν hr z
  have hnn : 0 ≤ᵐ[ν] fun w ↦ gaussianKernel r z w :=
    Eventually.of_forall fun _ ↦ by simp only [gaussianKernel_apply]; positivity
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (Ne.symm fun h0 ↦ ?_)
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0
  have huniv : ν Set.univ = 0 := by
    refine measure_mono_null (fun w _ ↦ ?_) hae0
    simp only [gaussianKernel_apply]
    exact (Real.exp_pos _).ne'
  have h1 : ν Set.univ = 1 := measure_univ
  exact one_ne_zero (h1.symm.trans huniv)

/-- Single-integral collapse of `meanFieldSecondApproxDeriv`: whenever `IsUnit C_x`, the inner
`w`-integral evaluates to `C_x (C_x⁻¹ g) = g`, reducing `D̲^2_κ A(x)[f, g]` to one `z`-integral. -/
private lemma meanFieldSecondApproxDeriv_eq_single_integral
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (hid2 : MemLp id 2 ν)
    (A : EuclideanSpace ℝ (Fin d) → F)
    (x f g : EuclideanSpace ℝ (Fin d))
    (hCx : IsUnit (meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x)) :
    meanFieldSecondApproxDeriv (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x f g =
      ∫ z, (meanFieldWeight (normalizedGaussianKernel d r) ν x z *
          ⟪z - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x,
            Ring.inverse
              (meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x) f⟫_ℝ) •
        (meanFieldApproxDeriv (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A z g -
          meanFieldApproxDeriv (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A
            (meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x) g) ∂ν := by
  set κr := meanFieldWeight (normalizedGaussianKernel d r) ν
  set μx := meanFieldMean κr ν x
  set Cx := meanFieldCovOp κr ν x
  set Zx : ℝ := ∫ y, gaussianKernel r x y ∂ν
  have hZx_pos : 0 < Zx := integral_gaussianKernel_pos ν hr x
  have hκ_le : ∀ w, 0 ≤ κr x w ∧ κr x w ≤ Zx⁻¹ := fun w ↦ by
    dsimp only [κr]
    rw [meanFieldWeight_normalizedGaussian_eq_gaussian d hr, meanFieldWeight_apply]
    refine ⟨div_nonneg (by simp only [gaussianKernel_apply]; positivity) hZx_pos.le, ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hZx_pos.le) (gaussianKernel_le_one hr x w)
  have hm_u : MemLp (fun w ↦ w - μx) 2 ν := hid2.sub (memLp_const μx)
  have hint_cov : Integrable (fun w ↦ κr x w • (innerSL ℝ (w - μx)).smulRight (w - μx)) ν := by
    refine ((MemLp.integrable_mul hm_u.norm hm_u.norm).const_mul Zx⁻¹).mono' ?_
      (Eventually.of_forall fun w ↦ ?_)
    · have hcont_k : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦ κr x w) := by
        simp only [κr, meanFieldWeight_normalizedGaussian_eq_gaussian d hr, meanFieldWeight_apply,
          gaussianKernel_apply]; fun_prop
      exact (hcont_k.smul (continuous_inner_smulRight
        (continuous_id.sub continuous_const)
        (continuous_id.sub continuous_const))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_of_nonneg (hκ_le w).1]
      exact mul_le_mul (hκ_le w).2 (norm_smulRight_inner_le _ _) (norm_nonneg _)
        (inv_nonneg.mpr hZx_pos.le)
  set ug : EuclideanSpace ℝ (Fin d) := Ring.inverse Cx g
  have hint_ψ : Integrable (fun w ↦ (κr x w * ⟪w - μx, ug⟫_ℝ) • (w - μx)) ν := by
    have h1 : Integrable (fun w ↦ (κr x w • (innerSL ℝ (w - μx)).smulRight (w - μx)) ug) ν :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ug).integrable_comp hint_cov
    refine h1.congr (Eventually.of_forall fun w ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, smul_smul]
  have hint_ψ_val : ∫ w, (κr x w * ⟪w - μx, ug⟫_ℝ) • (w - μx) ∂ν = g := by
    have h1 : (fun w ↦ (κr x w * ⟪w - μx, ug⟫_ℝ) • (w - μx)) =
        fun w ↦ (κr x w • (innerSL ℝ (w - μx)).smulRight (w - μx)) ug := by
      ext w
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_smul]
    rw [h1, ← ContinuousLinearMap.integral_apply hint_cov ug]
    have hC_eq : (∫ w, κr x w • (innerSL ℝ (w - μx)).smulRight (w - μx) ∂ν) = Cx := rfl
    rw [hC_eq]
    rcases hCx with ⟨ux, hux⟩
    have hux' : (ux : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = Cx := hux
    have hmul : Cx.comp (Ring.inverse Cx) = 1 := by
      change Cx * Ring.inverse Cx = 1
      rw [← hux', Ring.inverse_unit, Units.mul_inv]
    change (Cx.comp (Ring.inverse Cx)) g = g
    rw [hmul]; rfl
  rw [meanFieldSecondApproxDeriv_apply]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  set sz : ℝ := κr x z * ⟪z - μx, Ring.inverse Cx f⟫_ℝ
  set Tz : EuclideanSpace ℝ (Fin d) →L[ℝ] F :=
    meanFieldApproxDeriv κr ν A z - meanFieldApproxDeriv κr ν A μx
  have hinner_rew : (fun w ↦ (κr x z * κr x w * ⟪z - μx, Ring.inverse Cx f⟫_ℝ *
      ⟪w - μx, Ring.inverse Cx g⟫_ℝ) •
      (meanFieldApproxDeriv κr ν A z (w - μx) - meanFieldApproxDeriv κr ν A μx (w - μx))) =
      fun w ↦ sz • Tz ((κr x w * ⟪w - μx, ug⟫_ℝ) • (w - μx)) := by
    ext w
    simp only [Tz, sz, ug, sub_apply, map_smul, smul_smul]
    congr 1; ring
  rw [hinner_rew, integral_smul, Tz.integral_comp_comm hint_ψ, hint_ψ_val]
  simp [Tz, sz]

omit [CompleteSpace F] in
/-- Unified dominated-convergence continuity/limit lemma for Gaussian-weighted mean-field moments
along any countably generated filter `l`. -/
private lemma tendsto_meanFieldOps_of_kernel_tendsto {α : Type*} {l : Filter α}
    [l.IsCountablyGenerated]
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F} (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    {ra : α → ℝ} {ya : α → EuclideanSpace ℝ (Fin d)}
    {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hra : ∀ᶠ a in l, 0 < ra a)
    (hk_lim : ∀ w, Tendsto (fun a ↦ gaussianKernel (ra a) (ya a) w) l (𝓝 (k₀ w)))
    (hk₀_cont : Continuous k₀) (hk₀_le : ∀ w, 0 ≤ k₀ w ∧ k₀ w ≤ 1)
    (hZ₀_pos : 0 < ∫ w, k₀ w ∂ν) :
    Tendsto (fun a ↦ ∫ w, gaussianKernel (ra a) (ya a) w ∂ν) l (𝓝 (∫ w, k₀ w ∂ν)) ∧
    Tendsto
      (fun a ↦ meanFieldMean (meanFieldWeight (normalizedGaussianKernel d (ra a)) ν) ν (ya a)) l
      (𝓝 (meanFieldMean (fun _ w ↦ k₀ w / ∫ y, k₀ y ∂ν) ν 0)) ∧
    Tendsto
      (fun a ↦ meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d (ra a)) ν) ν (ya a)) l
      (𝓝 (meanFieldCovOp (fun _ w ↦ k₀ w / ∫ y, k₀ y ∂ν) ν 0)) ∧
    Tendsto (fun a ↦
        meanFieldFeatureParamCovOp
          (meanFieldWeight (normalizedGaussianKernel d (ra a)) ν) ν A (ya a)) l
      (𝓝 (meanFieldFeatureParamCovOp (fun _ w ↦ k₀ w / ∫ y, k₀ y ∂ν) ν A 0)) := by
  let _ := hk₀_cont
  let _ := hk₀_le
  set κa := fun a ↦ meanFieldWeight (normalizedGaussianKernel d (ra a)) ν
  set κ₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun _ w ↦ k₀ w / ∫ y, k₀ y ∂ν
  have hid1 := hid2.integrable one_le_two
  have hA1 := hA2.integrable one_le_two
  have hc_gk : ∀ a, Continuous (fun w ↦ gaussianKernel (ra a) (ya a) w) := fun a ↦ by
    simp only [gaussianKernel_apply]; fun_prop
  have hZ : Tendsto (fun a ↦ ∫ w, gaussianKernel (ra a) (ya a) w ∂ν) l (𝓝 (∫ w, k₀ w ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun a ↦ (hc_gk a).aestronglyMeasurable)
      ?_ (integrable_const 1) (Eventually.of_forall hk_lim)
    filter_upwards [hra] with a ha
    refine Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
    exact gaussianKernel_le_one ha (ya a) w
  have hmean : Tendsto (fun a ↦ meanFieldMean (κa a) ν (ya a)) l (𝓝 (meanFieldMean κ₀ ν 0)) := by
    have hnum : Tendsto (fun a ↦ ∫ w, gaussianKernel (ra a) (ya a) w • w ∂ν) l
        (𝓝 (∫ w, k₀ w • w ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖w‖)
        (Eventually.of_forall fun a ↦ (hc_gk a).aestronglyMeasurable.smul hid1.aestronglyMeasurable)
        ?_ hid1.norm (Eventually.of_forall fun w ↦ (hk_lim w).smul_const w)
      filter_upwards [hra] with a ha
      refine Eventually.of_forall fun w ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (gaussianKernel_le_one ha (ya a) w)
    have hev : (fun a ↦ meanFieldMean (κa a) ν (ya a)) =ᶠ[l]
        fun a ↦ (∫ w, gaussianKernel (ra a) (ya a) w ∂ν)⁻¹ •
          ∫ w, gaussianKernel (ra a) (ya a) w • w ∂ν := by
      filter_upwards [hra] with a ha
      dsimp only [κa]
      simp only [meanFieldMean_apply, meanFieldWeight_normalizedGaussian_eq_gaussian d ha,
        meanFieldWeight_apply, div_eq_inv_mul, mul_smul, integral_smul]
    rw [tendsto_congr' hev]
    have h0 : meanFieldMean κ₀ ν 0 = (∫ w, k₀ w ∂ν)⁻¹ • ∫ w, k₀ w • w ∂ν := by
      simp only [κ₀, meanFieldMean_apply, div_eq_inv_mul, mul_smul, integral_smul]
    rw [h0]
    exact (hZ.inv₀ hZ₀_pos.ne').smul hnum
  have hfmean : Tendsto (fun a ↦ meanFieldFeatureMean (κa a) ν A (ya a)) l
      (𝓝 (meanFieldFeatureMean κ₀ ν A 0)) := by
    have hnum : Tendsto (fun a ↦ ∫ w, gaussianKernel (ra a) (ya a) w • A w ∂ν) l
        (𝓝 (∫ w, k₀ w • A w ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖A w‖)
        (Eventually.of_forall fun a ↦ (hc_gk a).aestronglyMeasurable.smul hA1.aestronglyMeasurable)
        ?_ hA1.norm (Eventually.of_forall fun w ↦ (hk_lim w).smul_const (A w))
      filter_upwards [hra] with a ha
      refine Eventually.of_forall fun w ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (gaussianKernel_le_one ha (ya a) w)
    have hev : (fun a ↦ meanFieldFeatureMean (κa a) ν A (ya a)) =ᶠ[l]
        fun a ↦ (∫ w, gaussianKernel (ra a) (ya a) w ∂ν)⁻¹ •
          ∫ w, gaussianKernel (ra a) (ya a) w • A w ∂ν := by
      filter_upwards [hra] with a ha
      dsimp only [κa]
      simp only [meanFieldFeatureMean_apply,
        meanFieldWeight_normalizedGaussian_eq_gaussian d ha, meanFieldWeight_apply,
        div_eq_inv_mul, mul_smul, integral_smul]
    rw [tendsto_congr' hev]
    have h0 : meanFieldFeatureMean κ₀ ν A 0 = (∫ w, k₀ w ∂ν)⁻¹ • ∫ w, k₀ w • A w ∂ν := by
      simp only [κ₀, meanFieldFeatureMean_apply, div_eq_inv_mul, mul_smul, integral_smul]
    rw [h0]
    exact (hZ.inv₀ hZ₀_pos.ne').smul hnum
  set μ₀ := meanFieldMean κ₀ ν 0
  set μA₀ := meanFieldFeatureMean κ₀ ν A 0
  have hcov : Tendsto (fun a ↦ meanFieldCovOp (κa a) ν (ya a)) l (𝓝 (meanFieldCovOp κ₀ ν 0)) := by
    have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (‖w‖ + (‖μ₀‖ + 1)) ^ 2) ν := by
      have hm := hid2.norm.add (memLp_const (‖μ₀‖ + 1))
      exact (MemLp.integrable_mul hm hm).congr (Eventually.of_forall fun _ ↦ by simp [sq])
    have hnum : Tendsto (fun a ↦ ∫ w, gaussianKernel (ra a) (ya a) w •
        (innerSL ℝ (w - meanFieldMean (κa a) ν (ya a))).smulRight
          (w - meanFieldMean (κa a) ν (ya a)) ∂ν) l
        (𝓝 (∫ w, k₀ w • (innerSL ℝ (w - μ₀)).smulRight (w - μ₀) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun a ↦ (hc_gk a).aestronglyMeasurable.smul
          (continuous_inner_smulRight (continuous_id.sub continuous_const)
            (continuous_id.sub continuous_const)).aestronglyMeasurable)
        ?_ hdom ?_
      · filter_upwards [hra, Metric.tendsto_nhds.mp hmean 1 zero_lt_one] with a ha hrμ
        refine Eventually.of_forall fun w ↦ ?_
        have hd1 : ‖meanFieldMean (κa a) ν (ya a) - μ₀‖ < 1 := by simpa [dist_eq_norm] using hrμ
        have hw_le : ‖w - meanFieldMean (κa a) ν (ya a)‖ ≤ ‖w‖ + (‖μ₀‖ + 1) := by
          calc ‖w - meanFieldMean (κa a) ν (ya a)‖
              ≤ ‖w‖ + ‖(meanFieldMean (κa a) ν (ya a) - μ₀) + μ₀‖ := by
                simpa using norm_sub_le w (meanFieldMean (κa a) ν (ya a))
            _ ≤ ‖w‖ + (‖μ₀‖ + 1) := by
                linarith [norm_add_le (meanFieldMean (κa a) ν (ya a) - μ₀) μ₀]
        rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
        calc gaussianKernel (ra a) (ya a) w * _
            ≤ 1 * (‖w - meanFieldMean (κa a) ν (ya a)‖ *
                ‖w - meanFieldMean (κa a) ν (ya a)‖) :=
              mul_le_mul (gaussianKernel_le_one ha (ya a) w) (norm_smulRight_inner_le _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ (‖w‖ + (‖μ₀‖ + 1)) ^ 2 := by
              nlinarith [norm_nonneg (w - meanFieldMean (κa a) ν (ya a))]
      · refine Eventually.of_forall fun w ↦ ?_
        have hs := (tendsto_const_nhds (x := w)).sub hmean
        exact (hk_lim w).smul (tendsto_inner_smulRight hs hs)
    have hev : (fun a ↦ meanFieldCovOp (κa a) ν (ya a)) =ᶠ[l]
        fun a ↦ (∫ w, gaussianKernel (ra a) (ya a) w ∂ν)⁻¹ • ∫ w, gaussianKernel (ra a) (ya a) w •
          (innerSL ℝ (w - meanFieldMean (κa a) ν (ya a))).smulRight
            (w - meanFieldMean (κa a) ν (ya a)) ∂ν := by
      filter_upwards [hra] with a ha
      dsimp only [κa]
      simp only [meanFieldCovOp_apply, meanFieldWeight_normalizedGaussian_eq_gaussian d ha,
        meanFieldWeight_apply, div_eq_inv_mul, mul_smul, integral_smul]
    rw [tendsto_congr' hev]
    have h0 : meanFieldCovOp κ₀ ν 0 = (∫ w, k₀ w ∂ν)⁻¹ •
        ∫ w, k₀ w • (innerSL ℝ (w - μ₀)).smulRight (w - μ₀) ∂ν := by
      simp only [κ₀, meanFieldCovOp_apply, μ₀, div_eq_inv_mul, mul_smul, integral_smul]
    rw [h0]
    exact (hZ.inv₀ hZ₀_pos.ne').smul hnum
  have hcross : Tendsto (fun a ↦ meanFieldFeatureParamCovOp (κa a) ν A (ya a)) l
      (𝓝 (meanFieldFeatureParamCovOp κ₀ ν A 0)) := by
    have hdom := MemLp.integrable_mul
      (hid2.norm.add (memLp_const (‖μ₀‖ + 1))) (hA2.norm.add (memLp_const (‖μA₀‖ + 1)))
    have hnum : Tendsto (fun a ↦ ∫ w, gaussianKernel (ra a) (ya a) w •
        (innerSL ℝ (w - meanFieldMean (κa a) ν (ya a))).smulRight
          (A w - meanFieldFeatureMean (κa a) ν A (ya a)) ∂ν) l
        (𝓝 (∫ w, k₀ w • (innerSL ℝ (w - μ₀)).smulRight (A w - μA₀) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun a ↦ (hc_gk a).aestronglyMeasurable.smul
          (continuous_smulRight.comp_aestronglyMeasurable
            ((((innerSL ℝ).continuous.comp
              (continuous_id.sub continuous_const)).aestronglyMeasurable).prodMk
              (hA1.aestronglyMeasurable.sub aestronglyMeasurable_const))))
        ?_ hdom ?_
      · filter_upwards [hra, Metric.tendsto_nhds.mp hmean 1 zero_lt_one,
          Metric.tendsto_nhds.mp hfmean 1 zero_lt_one] with a ha hrμ hrA
        refine Eventually.of_forall fun w ↦ ?_
        have hd1 : ‖meanFieldMean (κa a) ν (ya a) - μ₀‖ < 1 := by simpa [dist_eq_norm] using hrμ
        have hd2 : ‖meanFieldFeatureMean (κa a) ν A (ya a) - μA₀‖ < 1 := by
          simpa [dist_eq_norm] using hrA
        have hw_le : ‖w - meanFieldMean (κa a) ν (ya a)‖ ≤ ‖w‖ + (‖μ₀‖ + 1) := by
          calc ‖w - meanFieldMean (κa a) ν (ya a)‖
              ≤ ‖w‖ + ‖(meanFieldMean (κa a) ν (ya a) - μ₀) + μ₀‖ := by
                simpa using norm_sub_le w (meanFieldMean (κa a) ν (ya a))
            _ ≤ ‖w‖ + (‖μ₀‖ + 1) := by
                linarith [norm_add_le (meanFieldMean (κa a) ν (ya a) - μ₀) μ₀]
        have hAw_le : ‖A w - meanFieldFeatureMean (κa a) ν A (ya a)‖ ≤ ‖A w‖ + (‖μA₀‖ + 1) := by
          calc ‖A w - meanFieldFeatureMean (κa a) ν A (ya a)‖
              ≤ ‖A w‖ + ‖(meanFieldFeatureMean (κa a) ν A (ya a) - μA₀) + μA₀‖ := by
                simpa using norm_sub_le (A w) (meanFieldFeatureMean (κa a) ν A (ya a))
            _ ≤ ‖A w‖ + (‖μA₀‖ + 1) := by
                linarith [norm_add_le (meanFieldFeatureMean (κa a) ν A (ya a) - μA₀) μA₀]
        rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
        calc gaussianKernel (ra a) (ya a) w * _
            ≤ 1 * (‖w - meanFieldMean (κa a) ν (ya a)‖ *
                ‖A w - meanFieldFeatureMean (κa a) ν A (ya a)‖) :=
              mul_le_mul (gaussianKernel_le_one ha (ya a) w) (norm_smulRight_inner_le _ _)
                (norm_nonneg _) zero_le_one
          _ ≤ (‖w‖ + (‖μ₀‖ + 1)) * (‖A w‖ + (‖μA₀‖ + 1)) := by
            rw [one_mul]
            exact mul_le_mul hw_le hAw_le (norm_nonneg _)
              (by linarith [norm_nonneg w, norm_nonneg μ₀])
          _ = _ := rfl
      · refine Eventually.of_forall fun w ↦ (hk_lim w).smul
          (tendsto_inner_smulRight ((tendsto_const_nhds (x := w)).sub hmean)
            ((tendsto_const_nhds (x := A w)).sub hfmean))
    have hev : (fun a ↦ meanFieldFeatureParamCovOp (κa a) ν A (ya a)) =ᶠ[l]
        fun a ↦ (∫ w, gaussianKernel (ra a) (ya a) w ∂ν)⁻¹ • ∫ w, gaussianKernel (ra a) (ya a) w •
          (innerSL ℝ (w - meanFieldMean (κa a) ν (ya a))).smulRight
            (A w - meanFieldFeatureMean (κa a) ν A (ya a)) ∂ν := by
      filter_upwards [hra] with a ha
      dsimp only [κa]
      simp only [meanFieldFeatureParamCovOp_apply,
        meanFieldWeight_normalizedGaussian_eq_gaussian d ha, meanFieldWeight_apply,
        div_eq_inv_mul, mul_smul, integral_smul]
    rw [tendsto_congr' hev]
    have h0 : meanFieldFeatureParamCovOp κ₀ ν A 0 = (∫ w, k₀ w ∂ν)⁻¹ •
        ∫ w, k₀ w • (innerSL ℝ (w - μ₀)).smulRight (A w - μA₀) ∂ν := by
      simp only [κ₀, meanFieldFeatureParamCovOp_apply, μ₀, μA₀, div_eq_inv_mul, mul_smul,
        integral_smul]
    rw [h0]
    exact (hZ.inv₀ hZ₀_pos.ne').smul hnum
  exact ⟨hZ, hmean, hcov, hcross⟩

omit [CompleteSpace F] in
/-- Moving-basepoint large-bandwidth convergence (`r → ∞`) when `‖y r‖ ≤ My` eventually. -/
private lemma tendsto_meanFieldApproxDeriv_moving_atTop
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F} (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0))
    {y : ℝ → EuclideanSpace ℝ (Fin d)} {My : ℝ} (hy : ∀ᶠ r in atTop, ‖y r‖ ≤ My) :
    Tendsto (fun r ↦ ∫ w, gaussianKernel r (y r) w ∂ν) atTop (𝓝 1) ∧
    Tendsto
      (fun r ↦ meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν (y r)) atTop
      (𝓝 (meanFieldMean (fun _ _ ↦ 1) ν 0)) ∧
    Tendsto
      (fun r ↦ meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) ν) ν (y r)) atTop
      (𝓝 (meanFieldCovOp (fun _ _ ↦ 1) ν 0)) ∧
    Tendsto
      (fun r ↦ meanFieldApproxDeriv
        (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A (y r)) atTop
      (𝓝 (meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0)) := by
  have hk_lim : ∀ w : EuclideanSpace ℝ (Fin d),
      Tendsto (fun r ↦ gaussianKernel r (y r) w) atTop (𝓝 1) := fun w ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδ_exp⟩ := Metric.continuousAt_iff.mp Real.continuous_exp.continuousAt ε hε
    set B : ℝ := (max My 0 + ‖w‖) ^ 2
    filter_upwards [hy, eventually_gt_atTop (max 1 (B / δ))] with r hyr hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr.le)
    have hnorm : ‖y r - w‖ ^ 2 ≤ B := by
      have h1 : ‖y r - w‖ ≤ max My 0 + ‖w‖ :=
        (norm_sub_le _ _).trans (add_le_add (hyr.trans (le_max_left _ _)) le_rfl)
      have hMy0 : 0 ≤ max My 0 := le_max_right _ _
      nlinarith [norm_nonneg (y r - w), norm_nonneg w]
    have hB_lt : B < r * δ := (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hr)
    have hquot : ‖y r - w‖ ^ 2 / (2 * r) < δ := by
      rw [div_lt_iff₀ (by positivity)]; linarith [mul_pos hr_pos hδ]
    have hdist0 : dist (-‖y r - w‖ ^ 2 / (2 * r)) 0 < δ := by
      rw [dist_zero_right, Real.norm_eq_abs, neg_div, abs_neg,
        abs_of_nonneg (div_nonneg (sq_nonneg _) (by positivity))]
      exact hquot
    simpa [gaussianKernel_apply, Real.exp_zero] using hδ_exp hdist0
  have hZ1 : (∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂ν) = 1 := by simp
  obtain ⟨hZ, hmean, hcov, hcross⟩ := tendsto_meanFieldOps_of_kernel_tendsto ν hid2 hA2
    (ra := id) (ya := y) (k₀ := fun _ ↦ 1) (eventually_gt_atTop 0) hk_lim continuous_const
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (by simp)
  have hκ0 : (fun _ w : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) / ∫ _y, (1 : ℝ) ∂ν) = fun _ _ ↦ 1 := by
    ext _ _; simp
  rw [hZ1] at hZ
  rw [hκ0] at hmean hcov hcross
  rcases hunit with ⟨u₀, hu₀⟩
  have hinv : Tendsto
      (fun r ↦ Ring.inverse
        (meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) ν) ν (y r))) atTop
      (𝓝 (Ring.inverse (meanFieldCovOp (fun _ _ ↦ 1) ν 0))) := by
    rw [← hu₀]; exact (NormedRing.inverse_continuousAt u₀).tendsto.comp (hu₀ ▸ hcov)
  have hderiv : Tendsto
      (fun r ↦ meanFieldApproxDeriv
        (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A (y r)) atTop
      (𝓝 (meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0)) := by
    simp only [meanFieldApproxDeriv_def]
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) F).continuous₂.tendsto _ |>.comp (hcross.prodMk_nhds hinv)
  exact ⟨hZ, hmean, hcov, hderiv⟩

/-- Existence of a compact ball `K = Metric.closedBall 0 R₀` (`R₀ ≥ 1`) on which the truncated
second-moment quadratic form `inf_c ∫_K ⟪w - c, v⟫^2 ∂ν` is uniformly coercive (`≥ γ ‖v‖^2`). -/
private lemma exists_closedBall_coercive_cov
    (hd : 0 < d) (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hid2 : MemLp id 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0)) :
    ∃ (R₀ γ : ℝ), 1 ≤ R₀ ∧ 0 < γ ∧
      ∀ (c v : EuclideanSpace ℝ (Fin d)),
        γ * ‖v‖ ^ 2 ≤ ∫ w in Metric.closedBall 0 R₀, ⟪w - c, v⟫_ℝ ^ 2 ∂ν := by
  set C₀ := meanFieldCovOp (fun _ _ ↦ 1) ν 0
  set μ₀ := meanFieldMean (fun _ _ ↦ 1) ν 0
  have hm_u0 : MemLp (fun w ↦ w - μ₀) 2 ν := hid2.sub (memLp_const μ₀)
  have hint_cov0 : Integrable (fun w ↦ (innerSL ℝ (w - μ₀)).smulRight (w - μ₀)) ν := by
    refine (MemLp.integrable_mul hm_u0.norm hm_u0.norm).mono' ?_
      (Eventually.of_forall fun _ ↦ norm_smulRight_inner_le _ _)
    exact (continuous_inner_smulRight (continuous_id.sub continuous_const)
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hC0_quad : ∀ v, ⟪C₀ v, v⟫_ℝ = ∫ w, ⟪w - μ₀, v⟫_ℝ ^ 2 ∂ν := fun v ↦ by
    have h1 : C₀ v = ∫ w, ((innerSL ℝ (w - μ₀)).smulRight (w - μ₀)) v ∂ν := by
      have hC : C₀ = ∫ w, (innerSL ℝ (w - μ₀)).smulRight (w - μ₀) ∂ν := by
        simp [C₀, meanFieldCovOp_apply, μ₀]
      rw [hC, ContinuousLinearMap.integral_apply hint_cov0 v]
    have hv_int : Integrable (fun w ↦ ((innerSL ℝ (w - μ₀)).smulRight (w - μ₀)) v) ν :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).integrable_comp hint_cov0
    rw [real_inner_comm v (C₀ v), ← innerSL_apply_apply ℝ v, h1,
      ← (innerSL ℝ v).integral_comp_comm hv_int]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_right]
    rw [real_inner_comm v]
    ring
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ), ?_⟩
    simp only [Metric.mem_sphere, dist_zero_right]
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    simp
  have hcont_quad : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪C₀ v, v⟫_ℝ) :=
    (continuous_inner (𝕜 := ℝ)).comp (C₀.continuous.prodMk continuous_id)
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn hsphere_ne
      hcont_quad.continuousOn
  have hv₀_norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere] using hv₀_mem
  have hv₀_pos : 0 < ⟪C₀ v₀, v₀⟫_ℝ := by
    have hnn : 0 ≤ ⟪C₀ v₀, v₀⟫_ℝ := by
      rw [hC0_quad]; exact integral_nonneg fun _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
    rw [hC0_quad] at h0
    have hint_sq : Integrable (fun w ↦ ⟪w - μ₀, v₀⟫_ℝ ^ 2) ν := by
      refine ((MemLp.integrable_mul hm_u0.norm hm_u0.norm).const_mul (‖v₀‖ ^ 2)).mono'
        (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun w ↦ ?_)
      dsimp only [Pi.mul_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hcs := abs_real_inner_le_norm (w - μ₀) v₀
      have hsq : |⟪w - μ₀, v₀⟫_ℝ| ^ 2 ≤ (‖w - μ₀‖ * ‖v₀‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs] at hsq
      linarith [show (‖w - μ₀‖ * ‖v₀‖) ^ 2 = ‖v₀‖ ^ 2 * (‖w - μ₀‖ * ‖w - μ₀‖) by ring]
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp h0
    have hCv0 : C₀ v₀ = 0 := by
      have h1 : C₀ v₀ = ∫ w, ⟪w - μ₀, v₀⟫_ℝ • (w - μ₀) ∂ν := by
        have hC : C₀ = ∫ w, (innerSL ℝ (w - μ₀)).smulRight (w - μ₀) ∂ν := by
          simp [C₀, meanFieldCovOp_apply, μ₀]
        rw [hC, ContinuousLinearMap.integral_apply hint_cov0 v₀]; rfl
      rw [h1]
      have hae_v : (fun w ↦ ⟪w - μ₀, v₀⟫_ℝ • (w - μ₀)) =ᵐ[ν] 0 := by
        filter_upwards [hae0] with w hw
        rw [sq_eq_zero_iff.mp hw, zero_smul]; rfl
      rw [integral_congr_ae hae_v, Pi.zero_def, integral_zero]
    rcases hunit with ⟨u₀, hu₀⟩
    have hv0_eq : v₀ = 0 := by
      have hinv : (Ring.inverse C₀).comp C₀ = 1 := by
        change Ring.inverse C₀ * C₀ = 1
        rw [← hu₀, Ring.inverse_unit, Units.inv_mul]
      calc v₀ = ((Ring.inverse C₀).comp C₀) v₀ := by rw [hinv]; rfl
        _ = Ring.inverse C₀ (C₀ v₀) := rfl
        _ = 0 := by rw [hCv0, map_zero]
    rw [hv0_eq, norm_zero] at hv₀_norm
    exact zero_ne_one hv₀_norm
  set γ : ℝ := ⟪C₀ v₀, v₀⟫_ℝ / 2
  have hγ_pos : 0 < γ := half_pos hv₀_pos
  have hC0_coercive : ∀ v, 2 * γ * ‖v‖ ^ 2 ≤ ⟪C₀ v, v⟫_ℝ := fun v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u := ‖v‖⁻¹ • v
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hvn.ne']
      have hmin : 2 * γ ≤ ⟪C₀ u, u⟫_ℝ := by
        have h : ⟪C₀ v₀, v₀⟫_ℝ ≤ ⟪C₀ u, u⟫_ℝ := isMinOn_iff.mp hv₀_min u hu_mem
        dsimp [γ] at *; linarith
      have hscale : ⟪C₀ v, v⟫_ℝ = ‖v‖ ^ 2 * ⟪C₀ u, u⟫_ℝ := by
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hvn.ne']
        conv_lhs => rw [hv_eq]
        rw [map_smul, inner_smul_left, inner_smul_right]; simp [sq]; ring
      rw [hscale]; nlinarith
  let K : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.closedBall 0 ((n : ℝ) + 1)
  have hK_meas : ∀ n, MeasurableSet (K n) := fun _ ↦ measurableSet_closedBall
  have hK_mono : Monotone K := fun m n hmn ↦
    Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hK_iUnion : (⋃ n : ℕ, K n) = Set.univ := by
    ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖w‖
    exact ⟨n, by simpa [K, dist_zero_right] using hn.trans (by linarith)⟩
  have hνK_lim : Tendsto (fun n ↦ ν.real (K n)) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := ν) hK_mono
    rw [hK_iUnion, measure_univ] at h1
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
  let μK : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (ν.real (K n))⁻¹ • ∫ w in K n, w ∂ν
  have hid1 := hid2.integrable one_le_two
  have hμK_lim : Tendsto μK atTop (𝓝 μ₀) := by
    have hintK : Tendsto (fun n ↦ ∫ w, (K n).indicator id w ∂ν) atTop (𝓝 (∫ w, id w ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖w‖)
        (Eventually.of_forall fun n ↦ hid1.aestronglyMeasurable.indicator (hK_meas n))
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun w ↦
          norm_indicator_le_norm_self id w) hid1.norm ?_
      refine Eventually.of_forall fun w ↦ tendsto_const_nhds.congr' ?_
      obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖w‖
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have hwK : w ∈ K n := by
        simp only [K, Metric.mem_closedBall, dist_zero_right]
        have h1 : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      simp [Set.indicator_of_mem hwK]
    have hcongr : μK =ᶠ[atTop] fun n ↦ (ν.real (K n))⁻¹ • ∫ w, (K n).indicator id w ∂ν :=
      Eventually.of_forall fun n ↦ by dsimp [μK]; rw [integral_indicator (hK_meas n)]; rfl
    rw [tendsto_congr' hcongr]
    simpa [μ₀, meanFieldMean_apply] using (hνK_lim.inv₀ one_ne_zero).smul hintK
  let CK : ℕ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := fun n ↦
    ∫ w in K n, (innerSL ℝ (w - μK n)).smulRight (w - μK n) ∂ν
  have hCK_lim : Tendsto CK atTop (𝓝 C₀) := by
    have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (‖w‖ + (‖μ₀‖ + 1)) ^ 2) ν := by
      have hm := hid2.norm.add (memLp_const (‖μ₀‖ + 1))
      exact (MemLp.integrable_mul hm hm).congr (Eventually.of_forall fun _ ↦ by simp [sq])
    have hnum : Tendsto (fun n ↦ ∫ w, (K n).indicator
        (fun w ↦ (innerSL ℝ (w - μK n)).smulRight (w - μK n)) w ∂ν) atTop
        (𝓝 (∫ w, (innerSL ℝ (w - μ₀)).smulRight (w - μ₀) ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun n ↦
          ((continuous_inner_smulRight (continuous_id.sub continuous_const)
            (continuous_id.sub continuous_const)).aestronglyMeasurable).indicator (hK_meas n))
        ?_ hdom ?_
      · filter_upwards [Metric.tendsto_nhds.mp hμK_lim 1 zero_lt_one] with n hnμ
        refine Eventually.of_forall fun w ↦ ?_
        have hdμ : ‖μK n - μ₀‖ < 1 := by simpa [dist_eq_norm] using hnμ
        have hwμ : ‖w - μK n‖ ≤ ‖w‖ + (‖μ₀‖ + 1) := by
          calc ‖w - μK n‖ ≤ ‖w‖ + ‖(μK n - μ₀) + μ₀‖ := by simpa using norm_sub_le w (μK n)
            _ ≤ ‖w‖ + (‖μ₀‖ + 1) := by linarith [norm_add_le (μK n - μ₀) μ₀]
        refine (norm_indicator_le_norm_self _ w).trans ?_
        calc ‖(innerSL ℝ (w - μK n)).smulRight (w - μK n)‖
            ≤ ‖w - μK n‖ * ‖w - μK n‖ := norm_smulRight_inner_le _ _
          _ ≤ (‖w‖ + (‖μ₀‖ + 1)) ^ 2 := by nlinarith [norm_nonneg (w - μK n)]
      · refine Eventually.of_forall fun w ↦ ?_
        have hsub := (tendsto_const_nhds (x := w)).sub hμK_lim
        refine (tendsto_inner_smulRight hsub hsub).congr' ?_
        obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖w‖
        filter_upwards [eventually_ge_atTop n₀] with n hn
        have hwK : w ∈ K n := by
          simp only [K, Metric.mem_closedBall, dist_zero_right]
          have h1 : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        simp [Set.indicator_of_mem hwK]
    have hcongr : CK =ᶠ[atTop] fun n ↦ ∫ w, (K n).indicator
        (fun w ↦ (innerSL ℝ (w - μK n)).smulRight (w - μK n)) w ∂ν :=
      Eventually.of_forall fun n ↦ (integral_indicator (hK_meas n)).symm
    rw [tendsto_congr' hcongr]
    simpa [C₀, meanFieldCovOp_apply, μ₀] using hnum
  obtain ⟨N, hCK_N, hνK_N⟩ := (Eventually.and
    (Metric.tendsto_nhds.mp hCK_lim γ hγ_pos)
    (Metric.tendsto_nhds.mp hνK_lim (1 / 2) (by norm_num))).exists
  have hνK_pos : 0 < ν.real (K N) := by
    rw [Real.dist_eq] at hνK_N; linarith [(abs_lt.mp hνK_N).1]
  refine ⟨(N : ℝ) + 1, γ, by linarith [Nat.cast_nonneg (α := ℝ) N], hγ_pos, fun c v ↦ ?_⟩
  have hCK_quad : ⟪CK N v, v⟫_ℝ = ∫ w in K N, ⟪w - μK N, v⟫_ℝ ^ 2 ∂ν := by
    have hint_op : IntegrableOn
        (fun w ↦ (innerSL ℝ (w - μK N)).smulRight (w - μK N)) (K N) ν :=
      (continuous_inner_smulRight (continuous_id.sub continuous_const)
        (continuous_id.sub continuous_const)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ((N : ℝ) + 1))
    have hv_int :
        IntegrableOn (fun w ↦ ((innerSL ℝ (w - μK N)).smulRight (w - μK N)) v) (K N) ν :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).integrable_comp hint_op
    rw [real_inner_comm v (CK N v), ← innerSL_apply_apply ℝ v,
      ContinuousLinearMap.integral_apply hint_op v,
      ← (innerSL ℝ v).integral_comp_comm hv_int]
    exact setIntegral_congr_fun (hK_meas N) fun w _ ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_right]
      rw [real_inner_comm v]
      ring
  have hCK_lb : γ * ‖v‖ ^ 2 ≤ ⟪CK N v, v⟫_ℝ := by
    have hop_lt : ‖CK N - C₀‖ < γ := by simpa [dist_eq_norm] using hCK_N
    have hdiff : |⟪(CK N - C₀) v, v⟫_ℝ| ≤ γ * ‖v‖ ^ 2 := by
      calc |⟪(CK N - C₀) v, v⟫_ℝ|
          ≤ (‖CK N - C₀‖ * ‖v‖) * ‖v‖ := (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ γ * ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have hsub_in : ⟪CK N v, v⟫_ℝ - ⟪C₀ v, v⟫_ℝ = ⟪(CK N - C₀) v, v⟫_ℝ := by
      rw [sub_apply, inner_sub_left]
    linarith [(abs_le.mp hdiff).1, hC0_coercive v]
  have hvar_min : ∫ w in K N, ⟪w - μK N, v⟫_ℝ ^ 2 ∂ν ≤ ∫ w in K N, ⟪w - c, v⟫_ℝ ^ 2 ∂ν := by
    have hpt : ∀ w, ⟪w - c, v⟫_ℝ ^ 2 =
        ⟪w - μK N, v⟫_ℝ ^ 2 + 2 * ⟪μK N - c, v⟫_ℝ * ⟪w - μK N, v⟫_ℝ + ⟪μK N - c, v⟫_ℝ ^ 2 := by
      intro w; have hw : w - c = (w - μK N) + (μK N - c) := by abel
      rw [hw, inner_add_left]; ring
    have hi1 : IntegrableOn (fun w ↦ ⟪w - μK N, v⟫_ℝ ^ 2) (K N) ν :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact
        (isCompact_closedBall 0 ((N : ℝ) + 1))
    have hi2 : IntegrableOn (fun w ↦ 2 * ⟪μK N - c, v⟫_ℝ * ⟪w - μK N, v⟫_ℝ) (K N) ν :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact
        (isCompact_closedBall 0 ((N : ℝ) + 1))
    have hi3 : IntegrableOn (fun _ ↦ ⟪μK N - c, v⟫_ℝ ^ 2) (K N) ν :=
      integrableOn_const (measure_closedBall_lt_top.ne)
    have hrhs_eq : ∫ w in K N, ⟪w - c, v⟫_ℝ ^ 2 ∂ν =
        (∫ w in K N, ⟪w - μK N, v⟫_ℝ ^ 2 ∂ν +
          ∫ w in K N, 2 * ⟪μK N - c, v⟫_ℝ * ⟪w - μK N, v⟫_ℝ ∂ν) +
          ∫ _ in K N, ⟪μK N - c, v⟫_ℝ ^ 2 ∂ν := by
      have h12 := integral_add hi1 hi2
      have h123 := integral_add (hi1.add hi2) hi3
      dsimp only [Pi.add_apply] at h123
      rw [← h12, ← h123]
      exact setIntegral_congr_fun (hK_meas N) fun w _ ↦ hpt w
    rw [hrhs_eq]
    have hcross0 : ∫ w in K N, 2 * ⟪μK N - c, v⟫_ℝ * ⟪w - μK N, v⟫_ℝ ∂ν = 0 := by
      have hmul : (fun w ↦ 2 * ⟪μK N - c, v⟫_ℝ * ⟪w - μK N, v⟫_ℝ) =
          fun w ↦ (2 * ⟪μK N - c, v⟫_ℝ) * (innerSL ℝ v) (w - μK N) := by
        ext w; simp [real_inner_comm]
      have hsub_int : IntegrableOn (fun w ↦ w - μK N) (K N) ν :=
        (continuous_id.sub continuous_const).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 ((N : ℝ) + 1))
      rw [hmul, integral_const_mul, (innerSL ℝ v).integral_comp_comm hsub_int]
      have hmean0 : ∫ w in K N, (w - μK N) ∂ν = 0 := by
        have hw_int : IntegrableOn (fun w : EuclideanSpace ℝ (Fin d) ↦ w) (K N) ν :=
          continuous_id.continuousOn.integrableOn_compact (isCompact_closedBall 0 ((N : ℝ) + 1))
        have hc_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ μK N) (K N) ν :=
          integrableOn_const (measure_closedBall_lt_top.ne)
        change ∫ w in K N, ((fun w ↦ w) w - (fun _ ↦ μK N) w) ∂ν = 0
        rw [integral_sub hw_int hc_int, integral_const]
        have hreal : (ν.restrict (K N)).real Set.univ = ν.real (K N) := by
          simp [Measure.real]
        rw [hreal]
        dsimp only [μK]
        rw [smul_smul, mul_inv_cancel₀ hνK_pos.ne', one_smul, sub_self]
      rw [hmean0, map_zero, mul_zero]
    rw [hcross0, add_zero]
    linarith [integral_nonneg (μ := ν.restrict (K N)) fun _ : EuclideanSpace ℝ (Fin d) ↦
      sq_nonneg ⟪μK N - c, v⟫_ℝ]
  exact hCK_lb.trans (hCK_quad ▸ hvar_min)

private lemma mul_le_half_mul_sq_add {a b t : ℝ} (ht : 0 < t) :
    a * b ≤ (t / 2) * a ^ 2 + (1 / (2 * t)) * b ^ 2 := by
  refine sub_nonneg.mp ?_
  have h : (t / 2) * a ^ 2 + (1 / (2 * t)) * b ^ 2 - a * b = (t * a - b) ^ 2 / (2 * t) := by
    field_simp [ht.ne']; ring
  rw [h]; exact div_nonneg (sq_nonneg _) (by positivity)

private lemma quad_opt_bound_eq {γ gnorm ehalf eneg IA : ℝ}
    (hγ : 0 < γ) (hg : 0 < gnorm) (heh : 0 < ehalf) (heinv : eneg⁻¹ = ehalf ^ 2) :
    ((Real.sqrt γ / (gnorm * ehalf)) / 2) * ((γ * eneg)⁻¹ * gnorm ^ 2) +
      (1 / (2 * (Real.sqrt γ / (gnorm * ehalf)))) * IA =
      ((1 + IA) / (2 * Real.sqrt γ)) * gnorm * ehalf := by
  have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  have hsqrt_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hg_ne : gnorm ≠ 0 := hg.ne'
  have heh_ne : ehalf ≠ 0 := heh.ne'
  rw [mul_inv, heinv]; field_simp; rw [hsq]; ring

/-- Pointwise invertibility of `meanFieldCovOp` and growth bound on `‖D̲_{κ_r} A(z) g‖` for all
`z ∈ ℝ^d` and `r > 0`. -/
private lemma isUnit_and_norm_meanFieldApproxDeriv_le_exp
    (_hd : 0 < d) (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F} (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    {R₀ γ : ℝ} (_hR₀ : 1 ≤ R₀) (hγ : 0 < γ)
    (hcoer : ∀ c v, γ * ‖v‖ ^ 2 ≤ ∫ w in Metric.closedBall 0 R₀, ⟪w - c, v⟫_ℝ ^ 2 ∂ν)
    {r : ℝ} (hr : 0 < r) (z g : EuclideanSpace ℝ (Fin d)) :
    IsUnit (meanFieldCovOp (meanFieldWeight (normalizedGaussianKernel d r) ν) ν z) ∧
    ‖meanFieldApproxDeriv (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A z g‖ ≤
      ((1 + ∫ w, ‖A w‖ ^ 2 ∂ν) / (2 * Real.sqrt γ)) * ‖g‖ *
        Real.exp ((‖z‖ + R₀) ^ 2 / (4 * r)) := by
  let κr := meanFieldWeight (normalizedGaussianKernel d r) ν
  let Zz : ℝ := ∫ y, gaussianKernel r z y ∂ν
  have hZz_pos : 0 < Zz := integral_gaussianKernel_pos ν hr z
  have hc_gkz : Continuous (fun w ↦ gaussianKernel r z w) := by
    simp only [gaussianKernel_apply]; fun_prop
  have hk_rew : ∀ w, κr z w = Zz⁻¹ * gaussianKernel r z w := fun w ↦ by
    dsimp only [κr, Zz]
    rw [meanFieldWeight_normalizedGaussian_eq_gaussian d hr, meanFieldWeight_apply, div_eq_inv_mul]
  let μz := meanFieldMean κr ν z
  let μAz := meanFieldFeatureMean κr ν A z
  let Nu : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := Zz • meanFieldCovOp κr ν z
  let NA : EuclideanSpace ℝ (Fin d) →L[ℝ] F := Zz • meanFieldFeatureParamCovOp κr ν A z
  have hm_uz : MemLp (fun w ↦ w - μz) 2 ν := hid2.sub (memLp_const μz)
  have hint_Nu : Integrable (fun w ↦ gaussianKernel r z w •
      (innerSL ℝ (w - μz)).smulRight (w - μz)) ν := by
    refine (MemLp.integrable_mul hm_uz.norm hm_uz.norm).mono'
      (hc_gkz.aestronglyMeasurable.smul
        (continuous_inner_smulRight (continuous_id.sub continuous_const)
          (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (gaussianKernel_le_one hr z w)).trans
      (norm_smulRight_inner_le _ _)
  have hNu_eq : Nu = ∫ w, gaussianKernel r z w • (innerSL ℝ (w - μz)).smulRight (w - μz) ∂ν := by
    dsimp only [Nu]; rw [meanFieldCovOp_apply]
    change Zz • ∫ w, κr z w • (innerSL ℝ (w - μz)).smulRight (w - μz) ∂ν = _
    have hrew : (fun w ↦ κr z w • (innerSL ℝ (w - μz)).smulRight (w - μz)) =
        fun w ↦ Zz⁻¹ • (gaussianKernel r z w • (innerSL ℝ (w - μz)).smulRight (w - μz)) := by
      funext w; rw [hk_rew w, mul_smul]
    rw [hrew, integral_smul, smul_smul, mul_inv_cancel₀ hZz_pos.ne', one_smul]
  have hNu_quad_eq : ∀ u, ⟪Nu u, u⟫_ℝ = ∫ w, gaussianKernel r z w * ⟪w - μz, u⟫_ℝ ^ 2 ∂ν := by
    intro u
    have h1 : Nu u = ∫ w, (gaussianKernel r z w •
        (innerSL ℝ (w - μz)).smulRight (w - μz)) u ∂ν := by
      rw [hNu_eq, ContinuousLinearMap.integral_apply hint_Nu u]
    have hu_int : Integrable
        (fun w ↦ (gaussianKernel r z w • (innerSL ℝ (w - μz)).smulRight (w - μz)) u) ν :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) u).integrable_comp hint_Nu
    rw [real_inner_comm u (Nu u), ← innerSL_apply_apply ℝ u, h1,
      ← (innerSL ℝ u).integral_comp_comm hu_int]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_right]
    rw [real_inner_comm u]; ring
  let eneg : ℝ := Real.exp (-(‖z‖ + R₀) ^ 2 / (2 * r))
  have heneg_pos : 0 < eneg := Real.exp_pos _
  have hint_quad : ∀ u, Integrable
      (fun w ↦ gaussianKernel r z w * ⟪w - μz, u⟫_ℝ ^ 2) ν := fun u ↦ by
    have hrew : (fun w ↦ gaussianKernel r z w * ⟪w - μz, u⟫_ℝ ^ 2) =
        fun w ↦ (innerSL ℝ u)
          ((gaussianKernel r z w • (innerSL ℝ (w - μz)).smulRight (w - μz)) u) := by
      funext w
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        real_inner_smul_right]
      rw [real_inner_comm u]; ring
    rw [hrew]
    exact (innerSL ℝ u).integrable_comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) u).integrable_comp hint_Nu)
  have hNu_lb : ∀ u, (γ * eneg) * ‖u‖ ^ 2 ≤ ⟪Nu u, u⟫_ℝ := fun u ↦ by
    rw [hNu_quad_eq u]
    have hK_le := setIntegral_le_integral (s := Metric.closedBall 0 R₀) (hint_quad u)
      (Eventually.of_forall fun w ↦
        mul_nonneg (by simp only [gaussianKernel_apply]; positivity) (sq_nonneg _))
    have hK_lb : eneg * ∫ w in Metric.closedBall 0 R₀, ⟪w - μz, u⟫_ℝ ^ 2 ∂ν ≤
        ∫ w in Metric.closedBall 0 R₀, gaussianKernel r z w * ⟪w - μz, u⟫_ℝ ^ 2 ∂ν := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        ((Continuous.continuousOn (by fun_prop)).integrableOn_compact (isCompact_closedBall 0 R₀))
        (hint_quad u).integrableOn measurableSet_closedBall fun w hw ↦ ?_
      have hwR : ‖w‖ ≤ R₀ := by simpa [Metric.mem_closedBall] using hw
      have hzw : ‖z - w‖ ^ 2 ≤ (‖z‖ + R₀) ^ 2 := by
        have h1 : ‖z - w‖ ≤ ‖z‖ + R₀ := (norm_sub_le z w).trans (by linarith)
        nlinarith [norm_nonneg (z - w), norm_nonneg z]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      dsimp only [eneg]
      rw [gaussianKernel_apply, Real.exp_le_exp, div_le_div_iff_of_pos_right (by positivity)]
      linarith
    calc (γ * eneg) * ‖u‖ ^ 2 = eneg * (γ * ‖u‖ ^ 2) := by ring
      _ ≤ eneg * ∫ w in Metric.closedBall 0 R₀, ⟪w - μz, u⟫_ℝ ^ 2 ∂ν :=
          mul_le_mul_of_nonneg_left (hcoer μz u) heneg_pos.le
      _ ≤ _ := hK_lb.trans hK_le
  have hNu_inj : Function.Injective Nu := by
    intro u₁ u₂ hu
    have h0 : Nu (u₁ - u₂) = 0 := by rw [map_sub, hu, sub_self]
    have hlb := hNu_lb (u₁ - u₂); rw [h0, inner_zero_left] at hlb
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hlb (mul_pos hγ heneg_pos)) (sq_nonneg _))))
  have hNu_unit : IsUnit Nu :=
    ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hNu_inj, LinearMap.injective_iff_surjective.mp hNu_inj⟩
  rcases hNu_unit with ⟨uNu, huNu⟩
  have hCz_eq : meanFieldCovOp κr ν z = Zz⁻¹ • (uNu : _) := by
    rw [huNu]; dsimp only [Nu]; rw [smul_smul, inv_mul_cancel₀ hZz_pos.ne', one_smul]
  let uCz : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))ˣ :=
    ⟨Zz⁻¹ • (uNu : _), Zz • ((uNu⁻¹ : _) : _),
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hZz_pos.ne', one_smul, Units.mul_inv],
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hZz_pos.ne', one_smul, Units.inv_mul]⟩
  have hCz_unit : IsUnit (meanFieldCovOp κr ν z) := ⟨uCz, hCz_eq.symm⟩
  refine ⟨hCz_unit, ?_⟩
  by_cases hg0 : g = 0
  · subst hg0; simp
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
  have hDz_eq : meanFieldApproxDeriv κr ν A z g = NA (Ring.inverse Nu g) := by
    have hinv_Cz : Ring.inverse (meanFieldCovOp κr ν z) = Zz • Ring.inverse Nu := by
      have h1 : Ring.inverse (meanFieldCovOp κr ν z) = Zz • ((uNu⁻¹ : _) : _) := by
        rw [hCz_eq]; exact Ring.inverse_unit uCz
      rw [h1, ← huNu, Ring.inverse_unit]
    rw [meanFieldApproxDeriv_def, ContinuousLinearMap.comp_apply, hinv_Cz, smul_apply, map_smul]
    dsimp only [NA]; rw [smul_apply]
  rw [hDz_eq]
  let v := Ring.inverse Nu g
  have hNuv : Nu v = g := by
    have hmul : Nu.comp (Ring.inverse Nu) = 1 := by
      change Nu * Ring.inverse Nu = 1
      rw [← huNu, Ring.inverse_unit, Units.mul_inv]
    change (Nu.comp (Ring.inverse Nu)) g = g; rw [hmul]; rfl
  have hv_norm : ‖v‖ ≤ (γ * eneg)⁻¹ * ‖g‖ := by
    by_cases hv0 : v = 0
    · rw [hv0, norm_zero]; positivity
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have h1 : (γ * eneg) * ‖v‖ ^ 2 ≤ ‖g‖ * ‖v‖ := by
        calc (γ * eneg) * ‖v‖ ^ 2 ≤ ⟪Nu v, v⟫_ℝ := hNu_lb v
          _ = ⟪g, v⟫_ℝ := by rw [hNuv]
          _ ≤ ‖g‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm g v)
      exact (le_inv_mul_iff₀ (mul_pos hγ heneg_pos)).mpr (by nlinarith)
  have hNu_quad_ub : ⟪Nu v, v⟫_ℝ ≤ (γ * eneg)⁻¹ * ‖g‖ ^ 2 := by
    calc ⟪Nu v, v⟫_ℝ = ⟪g, v⟫_ℝ := by rw [hNuv]
      _ ≤ ‖g‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm g v)
      _ ≤ ‖g‖ * ((γ * eneg)⁻¹ * ‖g‖) := mul_le_mul_of_nonneg_left hv_norm hg_pos.le
      _ = (γ * eneg)⁻¹ * ‖g‖ ^ 2 := by ring
  have hc_gkin : Continuous (fun w ↦ gaussianKernel r z w * ⟪w - μz, v⟫_ℝ) :=
    hc_gkz.mul (by fun_prop)
  have hint_Aterm : Integrable (fun w ↦ (gaussianKernel r z w * ⟪w - μz, v⟫_ℝ) • A w) ν := by
    refine ((MemLp.integrable_mul hm_uz.norm hA2.norm).const_mul ‖v‖).mono'
      (hc_gkin.aestronglyMeasurable.smul hA2.aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
    calc gaussianKernel r z w * |⟪w - μz, v⟫_ℝ| * ‖A w‖
        ≤ 1 * (‖w - μz‖ * ‖v‖) * ‖A w‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (gaussianKernel_le_one hr z w) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) zero_le_one) (norm_nonneg _)
      _ = ‖v‖ * (‖w - μz‖ * ‖A w‖) := by ring
  have hNAv_eq : NA v = ∫ w, (gaussianKernel r z w * ⟪w - μz, v⟫_ℝ) • A w ∂ν := by
    have hm_Az : MemLp (fun w ↦ A w - μAz) 2 ν := hA2.sub (memLp_const μAz)
    have hint_NA : Integrable (fun w ↦ gaussianKernel r z w •
        (innerSL ℝ (w - μz)).smulRight (A w - μAz)) ν := by
      refine (MemLp.integrable_mul hm_uz.norm hm_Az.norm).mono'
        (hc_gkz.aestronglyMeasurable.smul
          (continuous_smulRight.comp_aestronglyMeasurable
            ((((innerSL ℝ).continuous.comp
              (continuous_id.sub continuous_const)).aestronglyMeasurable).prodMk
              hm_Az.aestronglyMeasurable)))
        (Eventually.of_forall fun w ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (gaussianKernel_le_one hr z w)).trans
        (norm_smulRight_inner_le _ _)
    have hNA_int : NA = ∫ w, gaussianKernel r z w •
        (innerSL ℝ (w - μz)).smulRight (A w - μAz) ∂ν := by
      dsimp only [NA]; rw [meanFieldFeatureParamCovOp_apply]
      change Zz • ∫ w, κr z w • (innerSL ℝ (w - μz)).smulRight (A w - μAz) ∂ν = _
      have hrew : (fun w ↦ κr z w • (innerSL ℝ (w - μz)).smulRight (A w - μAz)) =
          fun w ↦ Zz⁻¹ • (gaussianKernel r z w • (innerSL ℝ (w - μz)).smulRight (A w - μAz)) := by
        funext w; rw [hk_rew w, mul_smul]
      rw [hrew, integral_smul, smul_smul, mul_inv_cancel₀ hZz_pos.ne', one_smul]
    rw [hNA_int, ContinuousLinearMap.integral_apply hint_NA v]
    have hint_sterm : Integrable (fun w ↦ gaussianKernel r z w * ⟪w - μz, v⟫_ℝ) ν := by
      refine ((hm_uz.integrable one_le_two).norm.const_mul ‖v‖).mono'
        hc_gkin.aestronglyMeasurable (Eventually.of_forall fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
      calc gaussianKernel r z w * |⟪w - μz, v⟫_ℝ|
          ≤ 1 * (‖w - μz‖ * ‖v‖) :=
            mul_le_mul (gaussianKernel_le_one hr z w) (abs_real_inner_le_norm _ _)
              (abs_nonneg _) zero_le_one
        _ = ‖v‖ * ‖w - μz‖ := by ring
    have hsplit_w : (fun w ↦ (gaussianKernel r z w •
        (innerSL ℝ (w - μz)).smulRight (A w - μAz)) v) =
        fun w ↦ (gaussianKernel r z w * ⟪w - μz, v⟫_ℝ) • A w -
          (gaussianKernel r z w * ⟪w - μz, v⟫_ℝ) • μAz := by
      funext w
      simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      rw [smul_smul, smul_sub]
    rw [hsplit_w, integral_sub hint_Aterm (hint_sterm.smul_const μAz), integral_smul_const]
    have hsterm0 : ∫ w, gaussianKernel r z w * ⟪w - μz, v⟫_ℝ ∂ν = 0 := by
      have hid1 := hid2.integrable one_le_two
      have hkw_int : Integrable (fun w ↦ gaussianKernel r z w • w) ν := by
        refine hid1.norm.mono' (hc_gkz.aestronglyMeasurable.smul hid1.aestronglyMeasurable)
          (Eventually.of_forall fun w ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (by simp only [gaussianKernel_apply]; positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _) (gaussianKernel_le_one hr z w)
      have hvec_int : Integrable (fun w ↦ gaussianKernel r z w • (w - μz)) ν :=
        (hkw_int.sub ((integrable_gaussianKernel ν hr z).smul_const μz)).congr
          (Eventually.of_forall fun w ↦ (smul_sub _ _ _).symm)
      have hvec0 : ∫ w, gaussianKernel r z w • (w - μz) ∂ν = 0 := by
        have hsub_w : (fun w ↦ gaussianKernel r z w • (w - μz)) =
            fun w ↦ gaussianKernel r z w • w - gaussianKernel r z w • μz := by
          funext w; exact smul_sub _ _ _
        rw [hsub_w, integral_sub hkw_int ((integrable_gaussianKernel ν hr z).smul_const μz),
          integral_smul_const]
        have hμz_eq : Zz • μz = ∫ w, gaussianKernel r z w • w ∂ν := by
          dsimp only [μz]; rw [meanFieldMean_apply]
          have hrew : (fun w ↦ κr z w • w) = fun w ↦ Zz⁻¹ • (gaussianKernel r z w • w) := by
            funext w; rw [hk_rew w, mul_smul]
          rw [hrew, integral_smul, smul_smul, mul_inv_cancel₀ hZz_pos.ne', one_smul]
        rw [show (∫ w, gaussianKernel r z w ∂ν) = Zz from rfl, hμz_eq, sub_self]
      have hrew : (fun w ↦ gaussianKernel r z w * ⟪w - μz, v⟫_ℝ) =
          fun w ↦ (innerSL ℝ v) (gaussianKernel r z w • (w - μz)) := by
        funext w; simp only [innerSL_apply_apply, real_inner_smul_right]; rw [real_inner_comm v]
      rw [hrew, (innerSL ℝ v).integral_comp_comm hvec_int, hvec0, map_zero]
    rw [hsterm0, zero_smul, sub_zero]
  rw [hNAv_eq]
  let ehalf : ℝ := Real.exp ((‖z‖ + R₀) ^ 2 / (4 * r))
  have hehalf_pos : 0 < ehalf := Real.exp_pos _
  have heneg_inv : eneg⁻¹ = ehalf ^ 2 := by
    have hehalf_sq : ehalf ^ 2 * eneg = 1 := by
      dsimp only [ehalf, eneg]; rw [sq, ← Real.exp_add, ← Real.exp_add]
      have hexp0 : (‖z‖ + R₀) ^ 2 / (4 * r) + (‖z‖ + R₀) ^ 2 / (4 * r) +
          -(‖z‖ + R₀) ^ 2 / (2 * r) = 0 := by ring
      rw [hexp0, Real.exp_zero]
    rw [inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hehalf_sq)
  let t : ℝ := Real.sqrt γ / (‖g‖ * ehalf)
  have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hγ) (mul_pos hg_pos hehalf_pos)
  have hint_A2 : Integrable (fun w ↦ ‖A w‖ ^ 2) ν :=
    (MemLp.integrable_mul hA2.norm hA2.norm).congr
      (Eventually.of_forall fun w ↦ (sq ‖A w‖).symm)
  calc ‖∫ w, (gaussianKernel r z w * ⟪w - μz, v⟫_ℝ) • A w ∂ν‖
      ≤ ∫ w, ‖(gaussianKernel r z w * ⟪w - μz, v⟫_ℝ) • A w‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ w, ((t / 2) * (gaussianKernel r z w * ⟪w - μz, v⟫_ℝ ^ 2) +
          (1 / (2 * t)) * ‖A w‖ ^ 2) ∂ν := by
        refine integral_mono hint_Aterm.norm (((hint_quad v).const_mul (t / 2)).add
          (hint_A2.const_mul (1 / (2 * t)))) fun w ↦ ?_
        dsimp only
        have hk0 : 0 ≤ gaussianKernel r z w := by simp only [gaussianKernel_apply]; positivity
        have hk1 : gaussianKernel r z w ≤ 1 := gaussianKernel_le_one hr z w
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk0, mul_assoc]
        have hamgm := mul_le_half_mul_sq_add (a := |⟪w - μz, v⟫_ℝ|) (b := ‖A w‖) ht_pos
        rw [sq_abs] at hamgm
        calc gaussianKernel r z w * (|⟪w - μz, v⟫_ℝ| * ‖A w‖)
            ≤ gaussianKernel r z w * ((t / 2) * ⟪w - μz, v⟫_ℝ ^ 2 + (1 / (2 * t)) * ‖A w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hamgm hk0
          _ = (t / 2) * (gaussianKernel r z w * ⟪w - μz, v⟫_ℝ ^ 2) +
                gaussianKernel r z w * ((1 / (2 * t)) * ‖A w‖ ^ 2) := by ring
          _ ≤ (t / 2) * (gaussianKernel r z w * ⟪w - μz, v⟫_ℝ ^ 2) +
                1 * ((1 / (2 * t)) * ‖A w‖ ^ 2) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hk1
                (mul_nonneg (div_nonneg zero_le_one (mul_pos zero_lt_two ht_pos).le) (sq_nonneg _)))
          _ = (t / 2) * (gaussianKernel r z w * ⟪w - μz, v⟫_ℝ ^ 2) +
                (1 / (2 * t)) * ‖A w‖ ^ 2 := by ring
    _ = (t / 2) * ⟪Nu v, v⟫_ℝ + (1 / (2 * t)) * ∫ w, ‖A w‖ ^ 2 ∂ν := by
        rw [integral_add ((hint_quad v).const_mul _) (hint_A2.const_mul _),
          integral_const_mul, integral_const_mul, ← hNu_quad_eq]
    _ ≤ (t / 2) * ((γ * eneg)⁻¹ * ‖g‖ ^ 2) + (1 / (2 * t)) * ∫ w, ‖A w‖ ^ 2 ∂ν :=
        add_le_add (mul_le_mul_of_nonneg_left hNu_quad_ub (div_nonneg ht_pos.le zero_le_two)) le_rfl
    _ = ((1 + ∫ w, ‖A w‖ ^ 2 ∂ν) / (2 * Real.sqrt γ)) * ‖g‖ * ehalf :=
        quad_opt_bound_eq hγ hg_pos hehalf_pos heneg_inv

/-- Moving-directions large-bandwidth vanishing of `meanFieldSecondApproxDeriv`: if `f r → f₀` and
`g r → g₀` as `r → ∞`, then `D̲^2_{κ_r} A(x)[f r, g r] → 0`. -/
private lemma tendsto_meanFieldSecondApproxDeriv_moving_atTop
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0))
    (x : EuclideanSpace ℝ (Fin d))
    {f g : ℝ → EuclideanSpace ℝ (Fin d)} {f₀ g₀ : EuclideanSpace ℝ (Fin d)}
    (hf : Tendsto f atTop (𝓝 f₀)) (hg : Tendsto g atTop (𝓝 g₀)) :
    Tendsto (fun r ↦ meanFieldSecondApproxDeriv
      (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x (f r) (g r)) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r ↦ ?_)
    have hzero : ∀ u v : EuclideanSpace ℝ (Fin 0), u - v = 0 :=
      fun _ _ ↦ Subsingleton.elim _ _
    simp only [meanFieldSecondApproxDeriv_apply, hzero, map_zero, sub_self, smul_zero,
      integral_zero]
  obtain ⟨R₀, γ, hR₀, hγ, hcoer⟩ := exists_closedBall_coercive_cov hd ν hid2 hunit
  set κr : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun r ↦ meanFieldWeight (normalizedGaussianKernel d r) ν
  obtain ⟨hZx_lim, hμx_lim, hCx_lim, _⟩ := tendsto_meanFieldApproxDeriv_moving_atTop ν hid2 hA2
    hunit (y := fun _ ↦ x) (My := ‖x‖) (Eventually.of_forall fun _ ↦ le_rfl)
  set μ₀ := meanFieldMean (fun _ _ ↦ 1) ν 0
  have hμx_bdd : ∀ᶠ r in atTop, ‖meanFieldMean (κr r) ν x‖ ≤ ‖μ₀‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hμx_lim 1 zero_lt_one] with r hr
    have hd1 : ‖meanFieldMean (κr r) ν x - μ₀‖ < 1 := by simpa [κr, dist_eq_norm] using hr
    calc ‖meanFieldMean (κr r) ν x‖ = ‖(meanFieldMean (κr r) ν x - μ₀) + μ₀‖ := by abel_nf
      _ ≤ ‖μ₀‖ + 1 := by linarith [norm_add_le (meanFieldMean (κr r) ν x - μ₀) μ₀]
  have hDμx_lim : Tendsto (fun r ↦ meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x))
      atTop (𝓝 (meanFieldApproxDeriv (fun _ _ ↦ 1) ν A 0)) :=
    (tendsto_meanFieldApproxDeriv_moving_atTop ν hid2 hA2 hunit hμx_bdd).2.2.2
  rcases hunit with ⟨u₀, hu₀⟩
  have hCx_unit_ev : ∀ᶠ r in atTop, IsUnit (meanFieldCovOp (κr r) ν x) := by
    obtain ⟨δu, hδu, hball_u⟩ := Metric.isOpen_iff.mp Units.isOpen
      (meanFieldCovOp (fun _ _ ↦ 1) ν 0) ⟨u₀, hu₀⟩
    filter_upwards [Metric.tendsto_nhds.mp hCx_lim δu hδu] with r hr
    exact hball_u hr
  have hinvCx_lim : Tendsto (fun r ↦ Ring.inverse (meanFieldCovOp (κr r) ν x))
      atTop (𝓝 (Ring.inverse (meanFieldCovOp (fun _ _ ↦ 1) ν 0))) := by
    rw [← hu₀]; exact (NormedRing.inverse_continuousAt u₀).tendsto.comp (hu₀ ▸ hCx_lim)
  set I₀ := Ring.inverse (meanFieldCovOp (fun _ _ ↦ 1) ν 0)
  have hinvCx_bdd : ∀ᶠ r in atTop, ‖Ring.inverse (meanFieldCovOp (κr r) ν x)‖ ≤ ‖I₀‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hinvCx_lim 1 zero_lt_one] with r hr
    have hd1 : ‖Ring.inverse (meanFieldCovOp (κr r) ν x) - I₀‖ < 1 := by
      simpa [dist_eq_norm] using hr
    calc ‖Ring.inverse (meanFieldCovOp (κr r) ν x)‖
        = ‖(Ring.inverse (meanFieldCovOp (κr r) ν x) - I₀) + I₀‖ := by abel_nf
      _ ≤ ‖I₀‖ + 1 := by linarith [norm_add_le (Ring.inverse (meanFieldCovOp (κr r) ν x) - I₀) I₀]
  have hf_bdd : ∀ᶠ r in atTop, ‖f r‖ ≤ ‖f₀‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hf 1 zero_lt_one] with r hr
    have hd1 : ‖f r - f₀‖ < 1 := by simpa [dist_eq_norm] using hr
    calc ‖f r‖ = ‖(f r - f₀) + f₀‖ := by abel_nf
      _ ≤ ‖f₀‖ + 1 := by linarith [norm_add_le (f r - f₀) f₀]
  have hg_bdd : ∀ᶠ r in atTop, ‖g r‖ ≤ ‖g₀‖ + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hg 1 zero_lt_one] with r hr
    have hd1 : ‖g r - g₀‖ < 1 := by simpa [dist_eq_norm] using hr
    calc ‖g r‖ = ‖(g r - g₀) + g₀‖ := by abel_nf
      _ ≤ ‖g₀‖ + 1 := by linarith [norm_add_le (g r - g₀) g₀]
  have hZx_ge : ∀ᶠ r in atTop, 1 / 2 ≤ ∫ y, gaussianKernel r x y ∂ν := by
    filter_upwards [Metric.tendsto_nhds.mp hZx_lim (1 / 2) (by norm_num)] with r hr
    rw [Real.dist_eq] at hr; linarith [(abs_lt.mp hr).1]
  let Gr : ℝ → EuclideanSpace ℝ (Fin d) → F := fun r z ↦
    (κr r x z *
      ⟪z - meanFieldMean (κr r) ν x, Ring.inverse (meanFieldCovOp (κr r) ν x) (f r)⟫_ℝ) •
      (meanFieldApproxDeriv (κr r) ν A z (g r) -
        meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x) (g r))
  have hev_single : (fun r ↦ meanFieldSecondApproxDeriv (κr r) ν A x (f r) (g r)) =ᶠ[atTop]
      fun r ↦ ∫ z, Gr r z ∂ν := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hCx_unit_ev] with r hr hCxu
    exact meanFieldSecondApproxDeriv_eq_single_integral ν hr hid2 A x (f r) (g r) hCxu
  rw [tendsto_congr' hev_single]
  suffices h : Tendsto (fun r ↦ ∫ z, Gr r z ∂ν) atTop
      (𝓝 (∫ _ : EuclideanSpace ℝ (Fin d), (0 : F) ∂ν)) by simpa using h
  set K_const : ℝ := ((1 + ∫ w, ‖A w‖ ^ 2 ∂ν) / (2 * Real.sqrt γ)) * (‖g₀‖ + 1)
  set r_min : ℝ := max ((‖x‖ + R₀) ^ 2) ((‖μ₀‖ + 1 + R₀) ^ 2)
  have hr_min_pos : 0 < r_min := by
    have : 1 ≤ (‖x‖ + R₀) ^ 2 := by nlinarith [norm_nonneg x]
    exact lt_of_lt_of_le zero_lt_one (this.trans (le_max_left _ _))
  set C_dom : ℝ := 2 * ((‖I₀‖ + 1) * (‖f₀‖ + 1)) * (2 * K_const * Real.exp 1)
  have hid1 := hid2.integrable one_le_two
  have hdom_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ C_dom * (‖z‖ + (‖μ₀‖ + 1))) ν :=
    (hid1.norm.add (integrable_const _)).const_mul C_dom
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hdom_int ?_
  · -- Measurability via `tendsto_meanFieldOps_of_kernel_tendsto` at `𝓝 z₀`
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hc_D : Continuous (fun z ↦ meanFieldApproxDeriv (κr r) ν A z) := by
      rw [continuous_iff_continuousAt]
      intro z₀
      have hk_at : ∀ w, Tendsto (fun z ↦ gaussianKernel r z w) (𝓝 z₀)
          (𝓝 (gaussianKernel r z₀ w)) := fun w ↦
        (Continuous.continuousAt (by simp only [gaussianKernel_apply]; fun_prop))
      have hc_gk0 : Continuous (fun w ↦ gaussianKernel r z₀ w) := by
        simp only [gaussianKernel_apply]; fun_prop
      obtain ⟨_, _, hc_C, hc_CA⟩ := tendsto_meanFieldOps_of_kernel_tendsto ν hid2 hA2
        (ra := fun _ ↦ r) (ya := id) (k₀ := fun w ↦ gaussianKernel r z₀ w)
        (Eventually.of_forall fun _ ↦ hr) hk_at hc_gk0
        (fun w ↦ ⟨by simp only [gaussianKernel_apply]; positivity, gaussianKernel_le_one hr z₀ w⟩)
        (integral_gaussianKernel_pos ν hr z₀)
      have hκz0 : (fun _ w : EuclideanSpace ℝ (Fin d) ↦
          gaussianKernel r z₀ w / ∫ y, gaussianKernel r z₀ y ∂ν) =
          fun _ w ↦ κr r z₀ w := by
        ext _ w; dsimp only [κr]
        exact (meanFieldWeight_normalizedGaussian_eq_gaussian d hr ν z₀ w).symm
      have hC_eq : meanFieldCovOp (fun _ w ↦ κr r z₀ w) ν 0 = meanFieldCovOp (κr r) ν z₀ := rfl
      have hCA_eq : meanFieldFeatureParamCovOp (fun _ w ↦ κr r z₀ w) ν A 0 =
          meanFieldFeatureParamCovOp (κr r) ν A z₀ := rfl
      rw [hκz0, hC_eq] at hc_C
      rw [hκz0, hCA_eq] at hc_CA
      obtain ⟨uz₀, huz₀⟩ :=
        (isUnit_and_norm_meanFieldApproxDeriv_le_exp hd ν hid2 hA2 hR₀ hγ hcoer hr z₀ 0).1
      have hc_C' : ContinuousAt (fun z ↦ meanFieldCovOp (κr r) ν z) z₀ := hc_C
      have hc_CA' : ContinuousAt (fun z ↦ meanFieldFeatureParamCovOp (κr r) ν A z) z₀ := hc_CA
      have hc_inv : ContinuousAt (fun z ↦ Ring.inverse (meanFieldCovOp (κr r) ν z)) z₀ := by
        have hnhds : Tendsto (fun z ↦ meanFieldCovOp (κr r) ν z) (𝓝 z₀) (𝓝 (uz₀ : _)) := by
          rw [huz₀]; exact hc_C'.tendsto
        have hlim := (NormedRing.inverse_continuousAt uz₀).tendsto.comp hnhds
        rw [huz₀] at hlim
        exact hlim
      simp only [meanFieldApproxDeriv_def]
      exact ContinuousAt.comp
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) F).continuous₂.continuousAt
        (hc_CA'.prodMk hc_inv)
    have hc_k : Continuous (fun z ↦ κr r x z) := by
      simp only [κr, meanFieldWeight_normalizedGaussian_eq_gaussian d hr, meanFieldWeight_apply,
        gaussianKernel_apply]; fun_prop
    have hc_in : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
        ⟪z - meanFieldMean (κr r) ν x,
          Ring.inverse (meanFieldCovOp (κr r) ν x) (f r)⟫_ℝ) := by fun_prop
    have hc_Dzg : Continuous (fun z ↦ meanFieldApproxDeriv (κr r) ν A z (g r)) :=
      (ContinuousLinearMap.apply ℝ F (g r)).continuous.comp hc_D
    exact ((hc_k.mul hc_in).smul (hc_Dzg.sub continuous_const)).aestronglyMeasurable
  · -- Uniform domination for `r ≥ r_min`
    filter_upwards [eventually_ge_atTop r_min, hZx_ge, hμx_bdd, hinvCx_bdd, hf_bdd, hg_bdd] with
      r hr_ge hZx_r hμx_r hinv_r hf_r hg_r
    have hr_pos : 0 < r := lt_of_lt_of_le hr_min_pos hr_ge
    refine Eventually.of_forall fun z ↦ ?_
    dsimp only [Gr]
    have hκ_nn : 0 ≤ κr r x z := by
      dsimp only [κr]
      rw [meanFieldWeight_normalizedGaussian_eq_gaussian d hr_pos, meanFieldWeight_apply]
      exact div_nonneg (by simp only [gaussianKernel_apply]; positivity) (by linarith)
    have hκ_ub : κr r x z ≤ 2 * gaussianKernel r x z := by
      dsimp only [κr]
      rw [meanFieldWeight_normalizedGaussian_eq_gaussian d hr_pos, meanFieldWeight_apply]
      have hpos : 0 < gaussianKernel r x z := by simp only [gaussianKernel_apply]; positivity
      calc gaussianKernel r x z / ∫ y, gaussianKernel r x y ∂ν
          ≤ gaussianKernel r x z / (1 / 2) := div_le_div_of_nonneg_left hpos.le (by norm_num) hZx_r
        _ = 2 * gaussianKernel r x z := by ring
    have hin_ub : |⟪z - meanFieldMean (κr r) ν x,
        Ring.inverse (meanFieldCovOp (κr r) ν x) (f r)⟫_ℝ| ≤
        ((‖I₀‖ + 1) * (‖f₀‖ + 1)) * (‖z‖ + (‖μ₀‖ + 1)) := by
      have hzμ : ‖z - meanFieldMean (κr r) ν x‖ ≤ ‖z‖ + (‖μ₀‖ + 1) := by
        linarith [norm_sub_le z (meanFieldMean (κr r) ν x)]
      calc |⟪z - meanFieldMean (κr r) ν x,
              Ring.inverse (meanFieldCovOp (κr r) ν x) (f r)⟫_ℝ|
          ≤ ‖z - meanFieldMean (κr r) ν x‖ *
              (‖Ring.inverse (meanFieldCovOp (κr r) ν x)‖ * ‖f r‖) :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ (‖z‖ + (‖μ₀‖ + 1)) * ((‖I₀‖ + 1) * (‖f₀‖ + 1)) :=
            mul_le_mul hzμ (mul_le_mul hinv_r hf_r (norm_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = ((‖I₀‖ + 1) * (‖f₀‖ + 1)) * (‖z‖ + (‖μ₀‖ + 1)) := by ring
    have hK0_nn : 0 ≤ (1 + ∫ w, ‖A w‖ ^ 2 ∂ν) / (2 * Real.sqrt γ) :=
      div_nonneg (add_nonneg zero_le_one (integral_nonneg fun _ ↦ sq_nonneg _)) (by positivity)
    have hK_nn : 0 ≤ K_const := mul_nonneg hK0_nn (by positivity)
    have hDz_ub : gaussianKernel r x z * ‖meanFieldApproxDeriv (κr r) ν A z (g r)‖ ≤
        K_const * Real.exp 1 := by
      have h1 := (isUnit_and_norm_meanFieldApproxDeriv_le_exp hd ν hid2 hA2 hR₀ hγ hcoer
        hr_pos z (g r)).2
      have h1' : ‖meanFieldApproxDeriv (κr r) ν A z (g r)‖ ≤
          K_const * Real.exp ((‖z‖ + R₀) ^ 2 / (4 * r)) :=
        h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_r hK0_nn)
          (Real.exp_nonneg _))
      calc gaussianKernel r x z * ‖meanFieldApproxDeriv (κr r) ν A z (g r)‖
          ≤ K_const * (gaussianKernel r x z * Real.exp ((‖z‖ + R₀) ^ 2 / (4 * r))) := by
            have hk0 : 0 ≤ gaussianKernel r x z := by
              simp only [gaussianKernel_apply]; positivity
            linarith [mul_le_mul_of_nonneg_left h1' hk0]
        _ ≤ K_const * Real.exp 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hK_nn
            rw [gaussianKernel_apply, ← Real.exp_add, Real.exp_le_exp]
            have htri : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
              calc ‖z‖ = ‖x - (x - z)‖ := by abel_nf
                _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
                _ = ‖x - z‖ + ‖x‖ := add_comm _ _
            have hquad : (‖z‖ + R₀) ^ 2 ≤ 2 * ‖x - z‖ ^ 2 + 2 * (‖x‖ + R₀) ^ 2 := by
              have hsq1 : (‖z‖ + R₀) ^ 2 ≤ (‖x - z‖ + (‖x‖ + R₀)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (by linarith) 2
              nlinarith [sq_nonneg (‖x - z‖ - (‖x‖ + R₀))]
            have hr_xR : (‖x‖ + R₀) ^ 2 ≤ r := (le_max_left _ _).trans hr_ge
            have hdiv : -‖x - z‖ ^ 2 / (2 * r) + (‖z‖ + R₀) ^ 2 / (4 * r) =
                (-2 * ‖x - z‖ ^ 2 + (‖z‖ + R₀) ^ 2) / (4 * r) := by ring
            rw [hdiv, div_le_iff₀ (by positivity)]; linarith
    have hDμx_ub : gaussianKernel r x z *
        ‖meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x) (g r)‖ ≤
        K_const * Real.exp 1 := by
      have h1 := (isUnit_and_norm_meanFieldApproxDeriv_le_exp hd ν hid2 hA2 hR₀ hγ hcoer hr_pos
        (meanFieldMean (κr r) ν x) (g r)).2
      have h1' : ‖meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x) (g r)‖ ≤
          K_const * Real.exp ((‖meanFieldMean (κr r) ν x‖ + R₀) ^ 2 / (4 * r)) :=
        h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_r hK0_nn)
          (Real.exp_nonneg _))
      have hr_μR : (‖μ₀‖ + 1 + R₀) ^ 2 ≤ r := (le_max_right _ _).trans hr_ge
      have hexp_μ : Real.exp ((‖meanFieldMean (κr r) ν x‖ + R₀) ^ 2 / (4 * r)) ≤ Real.exp 1 := by
        rw [Real.exp_le_exp, div_le_iff₀ (by positivity)]
        have hsq := pow_le_pow_left₀ (by positivity)
          (add_le_add_right hμx_r R₀) 2
        linarith
      calc gaussianKernel r x z *
            ‖meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x) (g r)‖
          ≤ 1 * (K_const * Real.exp ((‖meanFieldMean (κr r) ν x‖ + R₀) ^ 2 / (4 * r))) :=
            mul_le_mul (gaussianKernel_le_one hr_pos x z) h1' (norm_nonneg _) zero_le_one
        _ ≤ K_const * Real.exp 1 := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hexp_μ hK_nn
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hκ_nn]
    have hprod_nn : 0 ≤ (2 * gaussianKernel r x z) *
        (((‖I₀‖ + 1) * (‖f₀‖ + 1)) * (‖z‖ + (‖μ₀‖ + 1))) :=
      mul_nonneg (by simp only [gaussianKernel_apply]; positivity) (by positivity)
    calc κr r x z * |⟪z - meanFieldMean (κr r) ν x,
            Ring.inverse (meanFieldCovOp (κr r) ν x) (f r)⟫_ℝ| *
          ‖meanFieldApproxDeriv (κr r) ν A z (g r) -
            meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x) (g r)‖
        ≤ (2 * gaussianKernel r x z) * (((‖I₀‖ + 1) * (‖f₀‖ + 1)) * (‖z‖ + (‖μ₀‖ + 1))) *
            (‖meanFieldApproxDeriv (κr r) ν A z (g r)‖ +
              ‖meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x) (g r)‖) :=
          mul_le_mul (mul_le_mul hκ_ub hin_ub (abs_nonneg _)
            (by simp only [gaussianKernel_apply]; positivity))
            (norm_sub_le _ _) (norm_nonneg _) hprod_nn
      _ = 2 * ((‖I₀‖ + 1) * (‖f₀‖ + 1)) *
            (gaussianKernel r x z * ‖meanFieldApproxDeriv (κr r) ν A z (g r)‖ +
              gaussianKernel r x z *
                ‖meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x) (g r)‖) *
            (‖z‖ + (‖μ₀‖ + 1)) := by ring
      _ ≤ 2 * ((‖I₀‖ + 1) * (‖f₀‖ + 1)) * (K_const * Real.exp 1 + K_const * Real.exp 1) *
            (‖z‖ + (‖μ₀‖ + 1)) := by gcongr
      _ = C_dom * (‖z‖ + (‖μ₀‖ + 1)) := by dsimp [C_dom]; ring
  · -- Pointwise convergence `Gr r z → 0`
    refine Eventually.of_forall fun z ↦ ?_
    have hDz_lim := (tendsto_meanFieldApproxDeriv_atTop ν hid2 hA2 ⟨u₀, hu₀⟩ z 0).1
    have hDdiff : Tendsto (fun r ↦ meanFieldApproxDeriv (κr r) ν A z -
        meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x)) atTop (𝓝 0) := by
      simpa using hDz_lim.sub hDμx_lim
    have hDzg_lim : Tendsto (fun r ↦ meanFieldApproxDeriv (κr r) ν A z (g r) -
        meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x) (g r)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r ↦ (meanFieldApproxDeriv (κr r) ν A z -
          meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x)) (g r)) atTop
          (𝓝 ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] F) g₀)) := by
        rw [Metric.tendsto_nhds] at hDdiff hg ⊢
        intro ε hε
        let M : ℝ := ‖g₀‖ + 2
        have hM : 0 < M := by dsimp [M]; positivity
        filter_upwards [hDdiff (ε / (2 * M)) (div_pos hε (by positivity)), hg 1 zero_lt_one]
          with r hDr hgr
        rw [dist_eq_norm] at hDr hgr ⊢
        simp only [zero_apply, sub_zero] at hDr ⊢
        have hgM : ‖g r‖ ≤ M := by
          calc ‖g r‖ = ‖(g r - g₀) + g₀‖ := by abel_nf
            _ ≤ M := by dsimp [M]; linarith [norm_add_le (g r - g₀) g₀]
        calc ‖(meanFieldApproxDeriv (κr r) ν A z -
                meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x)) (g r)‖
            ≤ ‖meanFieldApproxDeriv (κr r) ν A z -
                meanFieldApproxDeriv (κr r) ν A (meanFieldMean (κr r) ν x)‖ * ‖g r‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (ε / (2 * M)) * M := mul_le_mul hDr.le hgM (norm_nonneg _) (by positivity)
          _ = ε / 2 := by field_simp
          _ < ε := half_lt_self hε
      simpa [sub_apply] using h1
    have hκ_lim : Tendsto (fun r ↦ κr r x z) atTop (𝓝 1) := by
      have hk1 : Tendsto (fun r ↦ gaussianKernel r x z) atTop (𝓝 1) := by
        simp only [gaussianKernel_apply]; rw [← Real.exp_zero]
        refine Real.continuous_exp.continuousAt.tendsto.comp ?_
        simpa using (tendsto_const_nhds (x := -‖x - z‖ ^ 2)).div_atTop
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have hev : (fun r ↦ κr r x z) =ᶠ[atTop]
          fun r ↦ gaussianKernel r x z / ∫ y, gaussianKernel r x y ∂ν := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        exact meanFieldWeight_normalizedGaussian_eq_gaussian d hr ν x z
      rw [tendsto_congr' hev, ← div_one (1 : ℝ)]
      exact hk1.div hZx_lim one_ne_zero
    have hIfr : Tendsto (fun r ↦ Ring.inverse (meanFieldCovOp (κr r) ν x) (f r)) atTop
        (𝓝 (I₀ f₀)) := by
      rw [Metric.tendsto_nhds] at hinvCx_lim hf ⊢
      intro ε hε
      let M : ℝ := ‖I₀‖ + ‖f₀‖ + 2
      have hM : 0 < M := by dsimp [M]; positivity
      let δ : ℝ := min 1 (ε / (3 * M))
      have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
      filter_upwards [hinvCx_lim δ hδ, hf δ hδ] with r hIr hfr
      rw [dist_eq_norm] at hIr hfr ⊢
      have hfM : ‖f r‖ ≤ M := by
        calc ‖f r‖ = ‖(f r - f₀) + f₀‖ := by abel_nf
          _ ≤ M := by
              dsimp [M]; linarith [norm_add_le (f r - f₀) f₀, hfr.le.trans (min_le_left _ _),
                norm_nonneg I₀]
      have hIM : ‖I₀‖ ≤ M := by dsimp [M]; linarith [norm_nonneg f₀]
      have hδ_le : δ ≤ ε / (3 * M) := min_le_right _ _
      have hsplit : Ring.inverse (meanFieldCovOp (κr r) ν x) (f r) - I₀ f₀ =
          (Ring.inverse (meanFieldCovOp (κr r) ν x) - I₀) (f r) + I₀ (f r - f₀) := by
        simp [map_sub]
      rw [hsplit]
      calc ‖(Ring.inverse (meanFieldCovOp (κr r) ν x) - I₀) (f r) + I₀ (f r - f₀)‖
          ≤ ‖Ring.inverse (meanFieldCovOp (κr r) ν x) - I₀‖ * ‖f r‖ + ‖I₀‖ * ‖f r - f₀‖ :=
            (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
              (ContinuousLinearMap.le_opNorm _ _))
        _ ≤ (ε / (3 * M)) * M + M * (ε / (3 * M)) :=
            add_le_add (mul_le_mul (hIr.le.trans hδ_le) hfM (norm_nonneg _) (by positivity))
              (mul_le_mul hIM (hfr.le.trans hδ_le) (norm_nonneg _) hM.le)
        _ = 2 * ε / 3 := by field_simp; ring
        _ < ε := by linarith
    have hin_lim : Tendsto (fun r ↦ ⟪z - meanFieldMean (κr r) ν x,
        Ring.inverse (meanFieldCovOp (κr r) ν x) (f r)⟫_ℝ) atTop (𝓝 ⟪z - μ₀, I₀ f₀⟫_ℝ) :=
      ((continuous_inner (𝕜 := ℝ)).tendsto _).comp
        ((tendsto_const_nhds.sub hμx_lim).prodMk_nhds hIfr)
    simpa [Gr] using (hκ_lim.mul hin_lim).smul hDzg_lim

/-- Unconditional large-bandwidth (`r → ∞`) vanishing of the mean-field second-order derivative:
for any probability measure `ν` on `EuclideanSpace ℝ (Fin d)` with finite second moments
(`MemLp id 2 ν`, `MemLp A 2 ν`) and invertible unweighted covariance `C̲_{u,u}` (with no
compact-support restriction on `ν`), `D̲^2_{κ_r} A(x)[f, g] → 0` as `r → ∞`. -/
theorem tendsto_meanFieldSecondApproxDeriv_atTop
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0))
    (x f g : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r ↦
      meanFieldSecondApproxDeriv (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x f g)
      atTop (𝓝 0) :=
  tendsto_meanFieldSecondApproxDeriv_moving_atTop ν hid2 hA2 hunit x
    tendsto_const_nhds tendsto_const_nhds

/-- Unconditional large-bandwidth (`r → ∞`) convergence of the mean-field second-order
approximation `A̲_x^{(2)}(ξ)` to the unweighted affine ordinary least-squares regression map
`A̲_0(ξ)`. -/
theorem tendsto_meanFieldQuadApprox_atTop
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {A : EuclideanSpace ℝ (Fin d) → F}
    (hid2 : MemLp id 2 ν) (hA2 : MemLp A 2 ν)
    (hunit : IsUnit (meanFieldCovOp (fun _ _ ↦ 1) ν 0))
    (x ξ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r ↦
      meanFieldQuadApprox (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x ξ)
      atTop (𝓝 (meanFieldLinApprox (fun _ _ ↦ 1) ν A 0 ξ)) := by
  have hlin := (tendsto_meanFieldApproxDeriv_atTop ν hid2 hA2 hunit x ξ).2
  have hμx_lim := (tendsto_meanFieldApproxDeriv_moving_atTop ν hid2 hA2 hunit
    (y := fun _ ↦ x) (My := ‖x‖) (Eventually.of_forall fun _ ↦ le_rfl)).2.1
  have hu_lim : Tendsto
      (fun r ↦ ξ - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x) atTop
      (𝓝 (ξ - meanFieldMean (fun _ _ ↦ 1) ν 0)) := tendsto_const_nhds.sub hμx_lim
  have hquad0 := tendsto_meanFieldSecondApproxDeriv_moving_atTop ν hid2 hA2 hunit x hu_lim hu_lim
  have hrew : (fun r ↦
      meanFieldQuadApprox (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x ξ) =
      fun r ↦ meanFieldLinApprox (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x ξ +
        (1 / 2 : ℝ) • meanFieldSecondApproxDeriv
          (meanFieldWeight (normalizedGaussianKernel d r) ν) ν A x
          (ξ - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x)
          (ξ - meanFieldMean (meanFieldWeight (normalizedGaussianKernel d r) ν) ν x) := by
    ext r; rfl
  rw [hrew]
  have hadd := hlin.add (hquad0.const_smul (1 / 2 : ℝ))
  rw [smul_zero, add_zero] at hadd
  exact hadd

end LargeBandwidthSecondOrder

end Papers.arxiv_2402_00027
