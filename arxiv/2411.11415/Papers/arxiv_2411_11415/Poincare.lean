module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinho Chewi, Austin J. Stromme, "The
   ballistic limit of the log-Sobolev constant equals the Polyak-{\L}ojasiewicz constant",
   arXiv:2411.11415, https://arxiv.org/abs/2411.11415. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11415.PolyakLojasiewicz
public import Papers.arxiv_2411_11415.Tightening

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Probability.LogSobolev.BakryEmery
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Concentration.Poincare.CompactSupport
import TauCeti.Probability.Concentration.Poincare.Linear

/-!
# Local Ball Poincaré Inequality and Lyapunov Criterion

This module formalizes the local strong-convexity Poincaré inequality on balls and the
Bakry–Émery–Gentil–Ledoux Lyapunov Poincaré criterion (`Lemma~\ref{lem:sufficient}`,
`main.tex:756–787`) of Chewi and Stromme (2024, `arXiv:2411.11415`) under standard Lean axioms:

* `poincare_on_ball_of_strongConvex` and `poincare_on_ball_gibbsMeasure`: local Poincaré
  inequality $\cp(\mu_t|_{B(x_\star, r_0)}) \le t / \alpha$ on a ball where
  $\nabla^2 f(x) \succeq \alpha I$ (`main.tex:782–787`).
* `poincareInequality_of_lyapunov` (`Lemma~\ref{lem:sufficient}`, `main.tex:756–774`):
  Lyapunov criterion $\cp(\mu_t) \le \lambda^{-1} + b C_K$ for smooth Gibbs measures.

For Lemma 8 (`Lemma~\ref{lem:improved_asymptotic_poincaré_under_PL}`), Remark 9
(`Remark~\ref{rmk:poincare_quantitative}`), and Theorem 2 (`Theorem~\ref{thm:main_poincare}`),
see `Papers.arxiv_2411_11415.BallisticPoincare`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

namespace Papers.arxiv_2411_11415

section LocalBallPoincare

private lemma inner_hessianOperator_eq_fderiv2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x v : E) :
    ⟪v, TauCeti.hessianOperator f x v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x v v := by
  rw [real_inner_comm, TauCeti.inner_hessianOperator_left]

private lemma norm_gradient_eq_norm_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (h : E → ℝ) (x : E) :
    ‖gradient h x‖ = ‖fderiv ℝ h x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma fderiv2_comp_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (x v : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ ρ (‖y‖ ^ 2))) x v v =
      2 * deriv ρ (‖x‖ ^ 2) * ‖v‖ ^ 2 + 4 * deriv (deriv ρ) (‖x‖ ^ 2) * ⟪x, v⟫_ℝ ^ 2 := by
  let q : E → ℝ := fun y ↦ ‖y‖ ^ 2
  have hq (y : E) : HasFDerivAt q ((2 : ℝ) • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul])
  have hρ1 : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hρ2 : Differentiable ℝ (deriv ρ) := (hρ.deriv' (n := 1)).differentiable one_ne_zero
  have hb1 : fderiv ℝ (fun y ↦ ρ (q y)) = fun y ↦ (2 * deriv ρ (q y)) • innerSL ℝ y := by
    ext y w
    rw [show (fun y ↦ ρ (q y)) = ρ ∘ q from rfl,
      (HasDerivAt.comp_hasFDerivAt y (hρ1 (q y)).hasDerivAt (hq y)).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hd1 := ((hρ2 (q x)).hasDerivAt.comp_hasFDerivAt x (hq x)).const_mul 2
  have hd2 : HasFDerivAt (fun y : E ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y)
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) x := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt
  have hinner_val (a b : E) : ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) a) b = ⟪a, b⟫_ℝ := rfl
  rw [hb1]
  change ((fderiv ℝ ((fun y ↦ 2 * (deriv ρ ∘ q) y) •
      (fun y : E ↦ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) y)) x) v) v = _
  rw [(hd1.smul hd2).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    Function.comp_apply, hinner_val, real_inner_self_eq_norm_sq, q]
  ring

private lemma fderiv2_comp_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (a z : E) :
    fderiv ℝ (fderiv ℝ (fun w ↦ f (w + a))) z = fderiv ℝ (fderiv ℝ f) (z + a) := by
  rw [show fderiv ℝ (fun w ↦ f (w + a)) = fun w ↦ fderiv ℝ f (w + a) from
    funext fun w ↦ fderiv_comp_add_right a, fderiv_comp_add_right a]

private lemma tendsto_one_sub_one_div_add_two :
    Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    convert h1 using 1; ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv

private lemma exists_smooth_radial_cutoff_seq
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ (χ : ℕ → E → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ n : ℕ, ContDiff ℝ ∞ (χ n)) ∧
      (∀ n : ℕ, HasCompactSupport (χ n)) ∧
      (∀ n x, 0 ≤ χ n x) ∧
      (∀ n x, χ n x ≤ 1) ∧
      (∀ (n : ℕ) (x : E), ‖x‖ ≤ (n : ℝ) + 1 → χ n x = 1) ∧
      (∀ n x, ‖fderiv ℝ (χ n) x‖ ≤ C) := by
  have hcs_st : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := 1)) ?_
    intro s hs; rw [Function.mem_support] at hs; by_contra hnot
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hs0 | hs1
    · have hev : Real.smoothTransition =ᶠ[𝓝 s] 0 :=
        Filter.Eventually.mono (Iio_mem_nhds hs0)
          fun _ hu ↦ Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
      exact hs (by simp [hev.deriv_eq])
    · have hev : Real.smoothTransition =ᶠ[𝓝 s] 1 :=
        Filter.Eventually.mono (Ioi_mem_nhds hs1)
          fun _ hu ↦ Real.smoothTransition.one_of_one_le (le_of_lt hu)
      exact hs (by simp [hev.deriv_eq])
  obtain ⟨Mst0, hMst0⟩ := hcs_st.exists_bound_of_continuous
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp
      ((Real.smoothTransition.contDiff.of_le
        (by norm_num : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).continuous_fderiv one_ne_zero))
  let Mst : ℝ := max Mst0 0
  let q : ℕ → E → ℝ := fun n x ↦
    (((n : ℝ) + 2) ^ 2 - ‖x‖ ^ 2) / (((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 1) ^ 2)
  let χ : ℕ → E → ℝ := fun n x ↦ Real.smoothTransition (q n x)
  have hden_pos (n : ℕ) : 0 < ((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 1) ^ 2 := by
    have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
  refine ⟨χ, Mst * 2, by positivity,
    fun n ↦ Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _),
    fun n ↦ HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) ((n : ℝ) + 2)) fun x hx ↦ by
        rw [Function.mem_support] at hx; by_contra hnot
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        have h1 : ((n : ℝ) + 2) ^ 2 ≤ ‖x‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hnot.le 2
        exact hx (Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (hden_pos n).le)),
    fun _ _ ↦ Real.smoothTransition.nonneg _, fun _ _ ↦ Real.smoothTransition.le_one _,
    fun n x hx ↦ Real.smoothTransition.one_of_one_le ((one_le_div (hden_pos n)).mpr
      (by have := pow_le_pow_left₀ (norm_nonneg x) hx 2; linarith)), ?_⟩
  intro n x
  by_cases hx : ‖x‖ ≤ (n : ℝ) + 2
  · have hq_fd : HasFDerivAt (q n)
        (((((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 1) ^ 2)⁻¹ * (-2)) • innerSL ℝ x) x := by
      rw [show q n = fun y : E ↦
          (((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 1) ^ 2)⁻¹ * (((n : ℝ) + 2) ^ 2 - ‖y‖ ^ 2) from
        funext fun y ↦ by dsimp [q]; ring]
      exact (((hasFDerivAt_const (((n : ℝ) + 2) ^ 2) x).sub
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul _).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [smul_eq_mul]; ring)
    have hcomp := HasDerivAt.comp_hasFDerivAt x
      ((Real.smoothTransition.contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
        (q n x)).hasDerivAt) hq_fd
    dsimp [χ]; change ‖fderiv ℝ (Real.smoothTransition ∘ q n) x‖ ≤ Mst * 2
    rw [hcomp.fderiv, norm_smul, norm_smul, innerSL_apply_norm]
    have hsc_le : ‖(((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 1) ^ 2)⁻¹ * (-2 : ℝ)‖ * ‖x‖ ≤ 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hden_pos n), abs_neg,
        abs_of_pos two_pos]
      have hden_ge : (n : ℝ) + 2 ≤ ((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 1) ^ 2 := by
        have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      calc (((n : ℝ) + 2) ^ 2 - ((n : ℝ) + 1) ^ 2)⁻¹ * 2 * ‖x‖
          ≤ ((n : ℝ) + 2)⁻¹ * 2 * ((n : ℝ) + 2) := by
            gcongr
        _ = 2 := by
            have hne : (n : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            field_simp [hne]
    exact mul_le_mul ((hMst0 (q n x)).trans (le_max_left _ _)) hsc_le (by positivity)
      (le_max_right _ _)
  · have hxgt : (n : ℝ) + 2 < ‖x‖ := lt_of_not_ge hx
    have hev : χ n =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxgt] with y hy
      have h1 : ((n : ℝ) + 2) ^ 2 ≤ ‖y‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hy.le 2
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (hden_pos n).le)
    rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]; positivity

private lemma integrableOn_closedBall_of_cont {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg : Continuous g) (x₀ : E) (r : ℝ) :
    IntegrableOn g (Metric.closedBall x₀ r) (volume : Measure E) :=
  hg.continuousOn.integrableOn_compact (isCompact_closedBall x₀ r)

private lemma closedBall_exp_integral_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : Continuous f) {r t : ℝ} (hr : 0 < r) :
    0 < ∫ x in Metric.closedBall (0 : E) r, Real.exp (-f x / t) ∂(volume : Measure E) := by
  have hint := integrableOn_closedBall_of_cont
    (Real.continuous_exp.comp (hf.neg.div_const t)) 0 r
  have hball_le : ∫ x in Metric.ball (0 : E) r, Real.exp (-f x / t) ∂(volume : Measure E) ≤
      ∫ x in Metric.closedBall (0 : E) r, Real.exp (-f x / t) ∂(volume : Measure E) :=
    setIntegral_mono_set hint (.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hx ↦ Metric.ball_subset_closedBall hx)
  have hpos_b : 0 < ∫ x in Metric.ball (0 : E) r, Real.exp (-f x / t) ∂(volume : Measure E) :=
    (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le)
      (hint.mono_set Metric.ball_subset_closedBall)).mpr (by
        have hsupp : Function.support (fun x ↦ Real.exp ((-f) x / t)) = Set.univ := by
          ext x; simp [(Real.exp_pos _).ne']
        rw [hsupp, Set.univ_inter]; exact measure_ball_pos volume (0 : E) hr)
  linarith

private lemma integral_sq_sub_mean_mul_eq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {S : Set E} {h φ : E → ℝ}
    (hint0 : IntegrableOn φ S μ) (hint1 : IntegrableOn (fun x ↦ h x * φ x) S μ)
    (hint2 : IntegrableOn (fun x ↦ h x ^ 2 * φ x) S μ)
    (hZ0 : 0 < ∫ x in S, φ x ∂μ) :
    ∫ x in S, (h x - (∫ y in S, h y * φ y ∂μ) / (∫ y in S, φ y ∂μ)) ^ 2 * φ x ∂μ =
      (∫ x in S, h x ^ 2 * φ x ∂μ) -
        (∫ x in S, h x * φ x ∂μ) ^ 2 / (∫ x in S, φ x ∂μ) := by
  set Z₀ : ℝ := ∫ x in S, φ x ∂μ
  set Z₁ : ℝ := ∫ x in S, h x * φ x ∂μ
  rw [show (fun x ↦ (h x - Z₁ / Z₀) ^ 2 * φ x) =
      fun x ↦ h x ^ 2 * φ x + ((-2 * (Z₁ / Z₀)) * (h x * φ x) + (Z₁ / Z₀) ^ 2 * φ x) from
      funext fun x ↦ by ring,
    integral_add (f := fun x ↦ h x ^ 2 * φ x)
      (g := fun x ↦ (-2 * (Z₁ / Z₀)) * (h x * φ x) + (Z₁ / Z₀) ^ 2 * φ x)
      hint2 ((hint1.const_mul _).add (hint0.const_mul _)),
    integral_add (f := fun x ↦ (-2 * (Z₁ / Z₀)) * (h x * φ x))
      (g := fun x ↦ (Z₁ / Z₀) ^ 2 * φ x)
      (hint1.const_mul _) (hint0.const_mul _),
    integral_const_mul, integral_const_mul]
  change (∫ x in S, h x ^ 2 * φ x ∂μ) + (-2 * (Z₁ / Z₀) * Z₁ + (Z₁ / Z₀) ^ 2 * Z₀) =
    (∫ x in S, h x ^ 2 * φ x ∂μ) - Z₁ ^ 2 / Z₀
  field_simp [hZ0.ne']; ring

private lemma abs_clm2_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {C : ℝ} (hB : ‖B‖ ≤ C) (v : E) :
    |B v v| ≤ C * ‖v‖ ^ 2 :=
  (ContinuousLinearMap.le_opNorm _ v).trans ((mul_le_mul_of_nonneg_right
    (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
      (norm_nonneg v)).trans_eq (by ring)))

private lemma poincare_tilted_strongConvex_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : E → ℝ} {lam Mh Mdh : ℝ} (hsc : StrongConvexOn univ lam U) (hlam : 0 < lam)
    {hcut : E → ℝ} (hhcut : ContDiff ℝ ∞ hcut)
    (hMh : ∀ x, ‖hcut x‖ ≤ Mh) (hMdh : ∀ x, ‖fderiv ℝ hcut x‖ ≤ Mdh) :
    (∫ x, hcut x ^ 2 * Real.exp (-U x) ∂(volume : Measure E)) /
        (∫ x, Real.exp (-U x) ∂(volume : Measure E)) -
      ((∫ x, hcut x * Real.exp (-U x) ∂(volume : Measure E)) /
        (∫ x, Real.exp (-U x) ∂(volume : Measure E))) ^ 2 ≤
      lam⁻¹ * ((∫ x, ‖fderiv ℝ hcut x‖ ^ 2 * Real.exp (-U x) ∂(volume : Measure E)) /
        (∫ x, Real.exp (-U x) ∂(volume : Measure E))) := by
  let μ : Measure E := (volume : Measure E).tilted (fun x ↦ -U x)
  have hint := Measure.integrable_exp_neg_of_strongConvexOn hsc hlam
  have _ := Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn hsc hlam
  have hpi := Measure.poincareInequality_tilted_of_strongConvexOn hsc hlam
  rw [one_div] at hpi
  have hm1 : MemLp hcut 2 μ := MemLp.of_bound hhcut.continuous.aestronglyMeasurable
    (max Mh 0) (.of_forall fun x ↦ (hMh x).trans (le_max_left _ _))
  have hm2 : MemLp (fun x ↦ ‖fderiv ℝ hcut x‖) 2 μ :=
    MemLp.of_bound (hhcut.continuous_fderiv (by simp)).norm.aestronglyMeasurable
      (max Mdh 0) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hMdh x).trans (le_max_left _ _))
  have hpi' := hpi.apply hcut hhcut hm1 hm2
  rw [variance_eq_sub hm1] at hpi'
  dsimp [Pi.pow_apply] at hpi'
  set Z : ℝ := ∫ x, Real.exp (-U x) ∂(volume : Measure E)
  have hZ_pos : 0 < Z := integral_exp_pos hint
  have htil (g : E → ℝ) :
      (∫ x, g x ∂μ) = (∫ x, g x * Real.exp (-U x) ∂(volume : Measure E)) / Z := by
    dsimp [μ]; rw [integral_tilted, ← integral_div]
    exact integral_congr_ae (.of_forall fun x ↦ by simp only [smul_eq_mul, Z]; ring)
  rwa [htil (fun x ↦ hcut x ^ 2), htil hcut, htil (fun x ↦ ‖fderiv ℝ hcut x‖ ^ 2)] at hpi'

private lemma poincare_on_closedBall_zero_of_strongConvex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {r₀ r₁ α t : ℝ}
    (hr₁ : 0 < r₁) (hr₁r₀ : r₁ < r₀) (hα : 0 < α) (ht : 0 < t)
    (hconv : ∀ x ∈ Metric.ball (0 : E) r₀, ∀ v : E,
      α * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ)
    {h : E → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∫ x in Metric.closedBall (0 : E) r₁,
      (h x - (∫ y in Metric.closedBall (0 : E) r₁,
          h y * Real.exp (-f y / t) ∂(volume : Measure E)) /
        (∫ y in Metric.closedBall (0 : E) r₁,
          Real.exp (-f y / t) ∂(volume : Measure E))) ^ 2 *
        Real.exp (-f x / t) ∂(volume : Measure E) ≤
    (t / α) * ∫ x in Metric.closedBall (0 : E) r₁,
      ‖gradient h x‖ ^ 2 * Real.exp (-f x / t) ∂(volume : Measure E) := by
  let s₁ : ℝ := r₁ ^ 2
  let δ : ℝ := (r₀ ^ 2 - r₁ ^ 2) / 2
  have hs₁ : 0 < s₁ := sq_pos_of_pos hr₁
  have hδ : 0 < δ := by dsimp [δ]; nlinarith
  have hs₁δ : s₁ + δ < r₀ ^ 2 := by dsimp [s₁, δ]; nlinarith
  let ψ : ℝ → ℝ := fun u ↦ Real.smoothTransition ((u - s₁) / δ)
  have hψ_cinf : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)
  have hψ_c2 : ContDiff ℝ 2 ψ := hψ_cinf.of_le (by simp)
  have hψ_zero : ∀ u ≤ s₁, ψ u = 0 := fun u hu ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hψ_one : ∀ u, s₁ + δ ≤ u → ψ u = 1 := fun u hu ↦
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))
  have hψ_nonneg : ∀ u, 0 ≤ ψ u := fun u ↦ Real.smoothTransition.nonneg _
  have hψ_pos : ∀ u, s₁ < u → 0 < ψ u := fun u hu ↦
    Real.smoothTransition.pos_of_pos (div_pos (by linarith) hδ)
  have hψ_mono : Monotone ψ := fun a b hab ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hδ.le)
  let χ : ℝ → ℝ := fun u ↦ 1 - ψ u
  have hχ_c2 : ContDiff ℝ 2 χ := contDiff_const.sub hψ_c2
  let Ψ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, ψ s
  have hΨ_hasDeriv (u : ℝ) : HasDerivAt Ψ (ψ u) u :=
    intervalIntegral.integral_hasDerivAt_right (hψ_cinf.continuous.intervalIntegrable 0 u)
      (hψ_cinf.continuous.stronglyMeasurableAtFilter _ _) hψ_cinf.continuous.continuousAt
  have hΨ_deriv : deriv Ψ = ψ := funext fun u ↦ (hΨ_hasDeriv u).deriv
  have hΨ_c2 : ContDiff ℝ 2 Ψ :=
    (contDiff_infty_iff_deriv.mpr ⟨fun u ↦ (hΨ_hasDeriv u).differentiableAt,
      hΨ_deriv ▸ hψ_cinf⟩).of_le (by simp)
  have hΨ_nonneg : ∀ u, 0 ≤ u → 0 ≤ Ψ u := fun u hu ↦
    intervalIntegral.integral_nonneg hu fun _ _ ↦ hψ_nonneg _
  have hΨ_zero : ∀ u, 0 ≤ u → u ≤ s₁ → Ψ u = 0 := fun u hu0 hu ↦ by
    dsimp [Ψ]; rw [intervalIntegral.integral_of_le hu0]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hψ_zero s (hs.2.trans hu)
  have hΨ_pos : ∀ u, s₁ < u → 0 < Ψ u := by
    intro u hu
    dsimp [Ψ]
    rw [(intervalIntegral.integral_add_adjacent_intervals
      (hψ_cinf.continuous.intervalIntegrable 0 s₁)
      (hψ_cinf.continuous.intervalIntegrable s₁ u)).symm,
      show ∫ s in (0 : ℝ)..s₁, ψ s = Ψ s₁ from rfl,
      hΨ_zero s₁ hs₁.le le_rfl, zero_add, intervalIntegral.integral_of_le hu.le]
    let m : ℝ := (s₁ + u) / 2
    have hsm : s₁ < m := by dsimp [m]; linarith
    have hmu : m < u := by dsimp [m]; linarith
    have h1 := intervalIntegral.integral_mono_on hmu.le (intervalIntegrable_const (μ := volume))
      (hψ_cinf.continuous.intervalIntegrable m u) fun s hs ↦ hψ_mono hs.1
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
      intervalIntegral.integral_of_le hmu.le] at h1
    have h2 : ∫ s in Ioc m u, ψ s ≤ ∫ s in Ioc s₁ u, ψ s :=
      setIntegral_mono_set hψ_cinf.continuous.integrableOn_Ioc (.of_forall hψ_nonneg)
        (Eventually.of_forall fun _ hx ↦ ⟨hsm.trans hx.1, hx.2⟩)
    linarith [mul_pos (hψ_pos m hsm) (by linarith : 0 < u - m)]
  let G : E → ℝ := fun x ↦
    t⁻¹ * (χ (‖x‖ ^ 2) * f x + (1 - χ (‖x‖ ^ 2)) * ((α / 2) * ‖x‖ ^ 2))
  have hG_c2 : ContDiff ℝ 2 G :=
    contDiff_const.mul (((hχ_c2.comp (contDiff_norm_sq ℝ)).mul hf).add
      ((contDiff_const.sub (hχ_c2.comp (contDiff_norm_sq ℝ))).mul
        (contDiff_const.mul (contDiff_norm_sq ℝ))))
  have hG_fd2_cont : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    (hG_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hG_in : ∀ x ∈ Metric.closedBall (0 : E) r₁, ∀ v : E,
      (α / t) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v := by
    have hopen : ∀ x ∈ Metric.ball (0 : E) r₁, ∀ v : E,
        (α / t) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v := fun x hx v ↦ by
      have hev_fd : fderiv ℝ G =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ t⁻¹ * f y) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with y hy
        dsimp [G, χ]
        rw [hψ_zero _ (pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.mp hy).le 2)]; ring
      have h1 : fderiv ℝ (fun y ↦ t⁻¹ * f y) = t⁻¹ • fderiv ℝ f := by
        ext y w; rw [fderiv_const_mul (hf.differentiable (by norm_num) y)]; rfl
      rw [hev_fd.fderiv_eq, h1, fderiv_const_smul (f := fderiv ℝ f)
        ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
      have hcx := hconv x (Metric.ball_subset_ball hr₁r₀.le hx) v
      rw [inner_hessianOperator_eq_fderiv2 f] at hcx
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc (α / t) * ‖v‖ ^ 2 = t⁻¹ * (α * ‖v‖ ^ 2) := by ring
        _ ≤ t⁻¹ * fderiv ℝ (fderiv ℝ f) x v v :=
            mul_le_mul_of_nonneg_left hcx (inv_nonneg.mpr ht.le)
    intro x hx v
    rw [← closure_ball (0 : E) hr₁.ne'] at hx
    exact closure_minimal (fun y hy ↦ hopen y hy v)
      (isClosed_le continuous_const ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.comp hG_fd2_cont))) hx
  have hG_out : ∀ x : E, r₀ < ‖x‖ → ∀ v : E,
      (α / t) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v := fun x hx v ↦ by
    have hopen : IsOpen {y : E | r₀ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hev_fd : fderiv ℝ G =ᶠ[𝓝 x] fderiv ℝ (fun y ↦ (α / (2 * t)) * ‖y‖ ^ 2) := by
      filter_upwards [hopen.mem_nhds hx] with z hz
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [hopen.mem_nhds hz] with y hy
      have hy_sq : s₁ + δ ≤ ‖y‖ ^ 2 := by
        have := sq_lt_sq' (by linarith [norm_nonneg y]) hy; linarith
      dsimp [G, χ]; rw [hψ_one _ hy_sq]; ring
    rw [hev_fd.fderiv_eq, fderiv2_comp_norm_sq (ρ := fun u ↦ (α / (2 * t)) * u)
      (contDiff_const.mul contDiff_id) x v,
      show deriv (fun u : ℝ ↦ (α / (2 * t)) * u) = fun _ ↦ α / (2 * t) by ext u; simp,
      deriv_const]
    have heq : 2 * (α / (2 * t)) * ‖v‖ ^ 2 + 4 * 0 * ⟪x, v⟫_ℝ ^ 2 = (α / t) * ‖v‖ ^ 2 := by
      field_simp [ht.ne']; ring
    linarith
  let U : ℝ → E → ℝ := fun M x ↦ G x + M * Ψ (‖x‖ ^ 2)
  have hU_c2 (M : ℝ) : ContDiff ℝ 2 (U M) :=
    hG_c2.add (contDiff_const.mul (hΨ_c2.comp (contDiff_norm_sq ℝ)))
  have hU_fderiv2 (M : ℝ) (x v : E) :
      fderiv ℝ (fderiv ℝ (U M)) x v v =
        fderiv ℝ (fderiv ℝ G) x v v +
          M * (2 * ψ (‖x‖ ^ 2) * ‖v‖ ^ 2 + 4 * deriv ψ (‖x‖ ^ 2) * ⟪x, v⟫_ℝ ^ 2) := by
    let P : E → ℝ := fun z ↦ Ψ (‖z‖ ^ 2)
    have hP_c2 : ContDiff ℝ 2 P := hΨ_c2.comp (contDiff_norm_sq ℝ)
    have h1 : fderiv ℝ (U M) = fderiv ℝ G + M • fderiv ℝ P := by
      ext y w
      change fderiv ℝ (fun z ↦ G z + M * P z) y w = _
      rw [fderiv_fun_add (hG_c2.differentiable (by norm_num) y)
        ((contDiff_const.mul hP_c2).differentiable (by norm_num) y),
        show fderiv ℝ (fun z ↦ M * P z) y = M • fderiv ℝ P y from by
          ext u; rw [fderiv_const_mul (hP_c2.differentiable (by norm_num) y)]]; rfl
    rw [h1, fderiv_add
      ((hG_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
      (((hP_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).const_smul M),
      fderiv_const_smul (f := fderiv ℝ P)
        ((hP_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [fderiv2_comp_norm_sq hΨ_c2 x v, hΨ_deriv]
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : E) r₀).exists_bound_of_continuousOn
    hG_fd2_cont.continuousOn
  let B_G : ℝ := max B₀ 0
  have hG_lb : ∀ x ∈ Metric.closedBall (0 : E) r₀, ∀ v : E,
      -B_G * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ G) x v v := fun x hx v ↦ by
    linarith [(abs_le.mp (abs_clm2_apply_le ((hB₀ x hx).trans (le_max_left B₀ 0)) v)).1]
  obtain ⟨χseq, _, _, hχs_cinf, hχs_cs, _, _, hχs_one, _⟩ := exists_smooth_radial_cutoff_seq E
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge r₀
  let hcut : E → ℝ := fun x ↦ χseq N₀ x * h x
  have hhcut_cinf : ContDiff ℝ ∞ hcut := (hχs_cinf N₀).mul hh
  have hhcut_cs : HasCompactSupport hcut := (hχs_cs N₀).mul_right
  have hhcut_eq : ∀ x ∈ Metric.closedBall (0 : E) r₁, hcut x = h x := fun x hx ↦ by
    have hxn : ‖x‖ ≤ (N₀ : ℝ) + 1 := by
      have := Metric.mem_closedBall.mp hx; simp only [dist_zero_right] at this; linarith
    dsimp [hcut]; rw [hχs_one N₀ x hxn, one_mul]
  have hfderiv_hcut_eq : ∀ x ∈ Metric.closedBall (0 : E) r₁,
      fderiv ℝ hcut x = fderiv ℝ h x := fun x hx ↦ by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (Metric.closedBall_subset_ball hr₁r₀ hx)] with y hy
    have hyn : ‖y‖ ≤ (N₀ : ℝ) + 1 := by have := mem_ball_zero_iff.mp hy; linarith
    dsimp [hcut]; rw [hχs_one N₀ y hyn, one_mul]
  obtain ⟨Mh, hMh⟩ := hhcut_cs.exists_bound_of_continuous hhcut_cinf.continuous
  obtain ⟨Mdh, hMdh⟩ := (hhcut_cs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hhcut_cinf.continuous_fderiv (by simp))
  let Z₀ : ℝ := ∫ x in Metric.closedBall (0 : E) r₁, Real.exp (-f x / t) ∂(volume : Measure E)
  let Z₁ : ℝ := ∫ x in Metric.closedBall (0 : E) r₁, h x * Real.exp (-f x / t) ∂(volume : Measure E)
  let Z₂ : ℝ := ∫ x in Metric.closedBall (0 : E) r₁,
    h x ^ 2 * Real.exp (-f x / t) ∂(volume : Measure E)
  let Zg : ℝ := ∫ x in Metric.closedBall (0 : E) r₁,
    ‖gradient h x‖ ^ 2 * Real.exp (-f x / t) ∂(volume : Measure E)
  have huc : @UniformContinuousOn E (E →L[ℝ] E →L[ℝ] ℝ)
      PseudoMetricSpace.toUniformSpace PseudoMetricSpace.toUniformSpace
      (fderiv ℝ (fderiv ℝ G)) (Metric.closedBall (0 : E) r₀) :=
    (isCompact_closedBall (0 : E) r₀).uniformContinuousOn_of_continuous hG_fd2_cont.continuousOn
  have happrox : ∀ k : ℕ,
      ∫ x in Metric.closedBall (0 : E) r₁, (h x - Z₁ / Z₀) ^ 2 * Real.exp (-f x / t)
        ∂(volume : Measure E) ≤ (t / α) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) * Zg := by
    intro k
    let lam : ℝ := (α / t) * (((k : ℝ) + 1) / ((k : ℝ) + 2))
    let ε : ℝ := (α / t) / ((k : ℝ) + 2)
    have hlam : 0 < lam := by dsimp [lam]; positivity
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    have hlam_add : lam + ε = α / t := by dsimp [lam, ε]; field_simp [ht.ne']; ring
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := (Metric.uniformContinuousOn_iff.mp huc) ε hε_pos
    let η : ℝ := min (η₀ / 2) ((r₀ - r₁) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hη₀_pos) (half_pos (by linarith))
    have hη_r₀ : r₁ + η ≤ r₀ := by have := min_le_right (η₀ / 2) ((r₀ - r₁) / 2); linarith
    let c₀ : ℝ := ψ ((r₁ + η) ^ 2)
    have hc₀ : 0 < c₀ := hψ_pos ((r₁ + η) ^ 2) (sq_lt_sq' (by linarith) (by linarith))
    let M₀ : ℝ := max 1 ((B_G + lam) / (2 * c₀))
    have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_left 1 _)
    have hU_strong : ∀ M : ℝ, M₀ ≤ M → StrongConvexOn univ lam (U M) := fun M hM ↦ by
      have hM_nonneg : 0 ≤ M := hM₀_pos.le.trans hM
      refine Measure.strongConvexOn_univ_of_fderiv2_ge (hU_c2 M) fun x v ↦ ?_
      rw [hU_fderiv2 M x v]
      have hΨ_term_nn :
          0 ≤ M * (2 * ψ (‖x‖ ^ 2) * ‖v‖ ^ 2 + 4 * deriv ψ (‖x‖ ^ 2) * ⟪x, v⟫_ℝ ^ 2) :=
        mul_nonneg hM_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg zero_le_two (hψ_nonneg _)) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (by norm_num) hψ_mono.deriv_nonneg) (sq_nonneg _)))
      have hlam_le : lam * ‖v‖ ^ 2 ≤ (α / t) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖v‖)
      rcases le_or_gt ‖x‖ r₁ with hx1 | hx1
      · linarith [hG_in x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx1)) v]
      · rcases lt_or_ge r₀ ‖x‖ with hxr₀ | hxr₀
        · linarith [hG_out x hxr₀ v]
        · rcases le_or_gt ‖x‖ (r₁ + η) with hx_near | hx_far
          · have hx_pos : 0 < ‖x‖ := hr₁.trans hx1
            let y : E := (r₁ / ‖x‖) • x
            have hy_norm : ‖y‖ = r₁ := by
              dsimp [y]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr₁ hx_pos),
                div_mul_cancel₀ _ hx_pos.ne']
            have hdist_xy : dist x y < η₀ := by
              rw [dist_eq_norm,
                show x - y = (1 - r₁ / ‖x‖) • x by dsimp [y]; rw [sub_smul, one_smul],
                norm_smul, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr ((div_le_one hx_pos).mpr hx1.le)),
                sub_mul, one_mul, div_mul_cancel₀ _ hx_pos.ne']
              have : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀_pos)
              linarith
            have hdiff_op := hη₀ x
              (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hxr₀)) y
              (Metric.mem_closedBall.mpr (by simpa [dist_zero_right, hy_norm] using hr₁r₀.le))
              hdist_xy
            rw [dist_eq_norm] at hdiff_op
            have habs_diff := abs_clm2_apply_le hdiff_op.le v
            simp only [sub_apply] at habs_diff
            have hy_in := hG_in y
              (Metric.mem_closedBall.mpr (by simp [dist_zero_right, hy_norm])) v
            have hsub_eq : (α / t - ε) * ‖v‖ ^ 2 = lam * ‖v‖ ^ 2 := by rw [← hlam_add]; ring
            linarith [(abs_le.mp habs_diff).1]
          · have hG_x := hG_lb x
              (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hxr₀)) v
            have h2Mc₀ : B_G + lam ≤ 2 * M * c₀ := by
              have h1 := (div_le_iff₀ (by positivity : 0 < 2 * c₀)).mp ((le_max_right 1 _).trans hM)
              linarith
            have h2 := mul_le_mul_of_nonneg_left
              (hψ_mono (sq_le_sq' (by linarith [norm_nonneg x]) hx_far.le))
              (by positivity : 0 ≤ 2 * M)
            have hterm2 : 0 ≤ M * (4 * deriv ψ (‖x‖ ^ 2) * ⟪x, v⟫_ℝ ^ 2) :=
              mul_nonneg hM_nonneg
                (mul_nonneg (mul_nonneg (by norm_num) hψ_mono.deriv_nonneg) (sq_nonneg _))
            nlinarith [sq_nonneg ‖v‖]
    let w : ℕ → E → ℝ := fun n x ↦ Real.exp (-U (M₀ + (n : ℝ)) x)
    let w_lim : E → ℝ := (Metric.closedBall (0 : E) r₁).indicator (fun x ↦ Real.exp (-f x / t))
    have hw_int (n : ℕ) : Integrable (w n) (volume : Measure E) :=
      Measure.integrable_exp_neg_of_strongConvexOn
        (hU_strong (M₀ + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n])) hlam
    have hw_dom (n : ℕ) (x : E) : ‖w n x‖ ≤ w 0 x := by
      dsimp [w, U]; rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.mpr
      simp only [Nat.cast_zero, add_zero]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (hΨ_nonneg (‖x‖ ^ 2) (sq_nonneg ‖x‖))]
    have hw_tend (x : E) : Tendsto (fun n : ℕ ↦ w n x) atTop (𝓝 (w_lim x)) := by
      by_cases hx : x ∈ Metric.closedBall (0 : E) r₁
      · have hxn : ‖x‖ ^ 2 ≤ s₁ :=
          pow_le_pow_left₀ (norm_nonneg x)
            (by simpa [Metric.mem_closedBall, dist_zero_right] using hx) 2
        refine tendsto_const_nhds.congr fun n ↦ ?_
        dsimp [w, w_lim, U, G, χ]
        rw [Set.indicator_of_mem hx, hψ_zero _ hxn, hΨ_zero _ (sq_nonneg _) hxn]; congr 1; ring
      · have hxn : s₁ < ‖x‖ ^ 2 := by
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          exact sq_lt_sq' (by linarith [norm_nonneg x]) hx
        dsimp [w_lim]; rw [Set.indicator_of_notMem hx]
        have hlin : Tendsto (fun n : ℕ ↦ (-Ψ (‖x‖ ^ 2)) * (n : ℝ) +
            (-G x - M₀ * Ψ (‖x‖ ^ 2))) atTop atBot :=
          (Tendsto.const_mul_atTop_of_neg
            (neg_lt_zero.mpr (hΨ_pos _ hxn)) tendsto_natCast_atTop_atTop).atBot_add
            tendsto_const_nhds
        exact Real.tendsto_exp_atBot.comp (by convert hlin using 1; ext n; dsimp [U]; ring)
    have hlim_cb (G₀ G₁ : E → ℝ) (MG : ℝ) (hGc : Continuous G₀) (hMG : ∀ x, ‖G₀ x‖ ≤ MG)
        (hGeq : ∀ x ∈ Metric.closedBall (0 : E) r₁, G₀ x = G₁ x) :
        Tendsto (fun n : ℕ ↦ ∫ x, G₀ x * w n x ∂(volume : Measure E)) atTop
          (𝓝 (∫ x in Metric.closedBall (0 : E) r₁, G₁ x * Real.exp (-f x / t)
            ∂(volume : Measure E))) := by
      have h1 := tendsto_integral_of_dominated_convergence (fun x ↦ max MG 0 * w 0 x)
        (fun n ↦ hGc.aestronglyMeasurable.mul (hw_int n).aestronglyMeasurable)
        ((hw_int 0).const_mul _)
        (fun n ↦ .of_forall fun x ↦ by
          dsimp only [Pi.mul_apply]; rw [norm_mul]
          exact mul_le_mul ((hMG x).trans (le_max_left _ _)) (hw_dom n x) (norm_nonneg _)
            (le_max_right _ _))
        (.of_forall fun x ↦ tendsto_const_nhds.mul (hw_tend x))
      rw [show ∫ x, G₀ x * w_lim x ∂(volume : Measure E) =
          ∫ x in Metric.closedBall (0 : E) r₁, G₁ x * Real.exp (-f x / t) ∂(volume : Measure E) by
        rw [show (fun x ↦ G₀ x * w_lim x) =
            (Metric.closedBall (0 : E) r₁).indicator (fun x ↦ G₁ x * Real.exp (-f x / t)) from
          funext fun x ↦ by
            by_cases hx : x ∈ Metric.closedBall (0 : E) r₁ <;> simp [w_lim, hx, hGeq],
          integral_indicator measurableSet_closedBall]] at h1
      exact h1
    have hZ_tend : Tendsto (fun n : ℕ ↦ ∫ x, w n x ∂(volume : Measure E)) atTop (𝓝 Z₀) := by
      simpa only [one_mul] using hlim_cb (fun _ ↦ 1) (fun _ ↦ 1) 1 continuous_const
        (fun _ ↦ by norm_num) (fun _ _ ↦ rfl)
    have hZ1_tend : Tendsto (fun n : ℕ ↦ ∫ x, hcut x * w n x ∂(volume : Measure E))
        atTop (𝓝 Z₁) := hlim_cb hcut h Mh hhcut_cinf.continuous hMh hhcut_eq
    have hZ2_tend : Tendsto (fun n : ℕ ↦ ∫ x, hcut x ^ 2 * w n x ∂(volume : Measure E))
        atTop (𝓝 Z₂) := by
      simpa only [Pi.pow_apply] using hlim_cb (fun x ↦ hcut x ^ 2) (fun x ↦ h x ^ 2) (Mh ^ 2)
        (hhcut_cinf.continuous.pow 2)
        (fun x ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hMh x) 2)
        (fun x hx ↦ by rw [hhcut_eq x hx])
    have hZg_tend : Tendsto (fun n : ℕ ↦ ∫ x, ‖fderiv ℝ hcut x‖ ^ 2 * w n x ∂(volume : Measure E))
        atTop (𝓝 Zg) := by
      simpa only [Pi.pow_apply] using hlim_cb (fun x ↦ ‖fderiv ℝ hcut x‖ ^ 2)
        (fun x ↦ ‖gradient h x‖ ^ 2) (Mdh ^ 2)
        ((hhcut_cinf.continuous_fderiv (by simp)).norm.pow 2)
        (fun x ↦ by
          rw [norm_pow, Real.norm_of_nonneg (norm_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hMdh x) 2)
        (fun x hx ↦ by rw [hfderiv_hcut_eq x hx, norm_gradient_eq_norm_fderiv])
    have hZ₀_pos : 0 < Z₀ := closedBall_exp_integral_pos hf.continuous hr₁
    have hlim_ineq : Z₂ / Z₀ - (Z₁ / Z₀) ^ 2 ≤ lam⁻¹ * (Zg / Z₀) :=
      le_of_tendsto_of_tendsto
        ((hZ2_tend.div hZ_tend hZ₀_pos.ne').sub ((hZ1_tend.div hZ_tend hZ₀_pos.ne').pow 2))
        (tendsto_const_nhds.mul (hZg_tend.div hZ_tend hZ₀_pos.ne'))
        (.of_forall fun n ↦ poincare_tilted_strongConvex_apply
          (hU_strong (M₀ + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          hlam hhcut_cinf hMh hMdh)
    have hcont_φ : Continuous (fun x : E ↦ Real.exp (-f x / t)) :=
      Real.continuous_exp.comp ((hf.continuous.neg).div_const t)
    rw [integral_sq_sub_mean_mul_eq (integrableOn_closedBall_of_cont hcont_φ 0 r₁)
      (integrableOn_closedBall_of_cont (hh.continuous.mul hcont_φ) 0 r₁)
      (integrableOn_closedBall_of_cont ((hh.continuous.pow 2).mul hcont_φ) 0 r₁) hZ₀_pos]
    change Z₂ - Z₁ ^ 2 / Z₀ ≤ (t / α) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) * Zg
    have hmul := mul_le_mul_of_nonneg_left hlim_ineq hZ₀_pos.le
    rw [show lam⁻¹ = (t / α) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) by
      dsimp [lam]; field_simp [hα.ne', ht.ne']] at hmul
    have h1 : Z₀ * (Z₂ / Z₀ - (Z₁ / Z₀) ^ 2) = Z₂ - Z₁ ^ 2 / Z₀ := by field_simp [hZ₀_pos.ne']
    have h2 : Z₀ * ((t / α) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) * (Zg / Z₀)) =
        (t / α) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) * Zg := by field_simp [hZ₀_pos.ne']
    linarith
  have htend_rhs : Tendsto (fun k : ℕ ↦ (t / α) * (((k : ℝ) + 2) / ((k : ℝ) + 1)) * Zg)
      atTop (𝓝 ((t / α) * Zg)) := by
    have hratio : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
      rw [show (fun k : ℕ ↦ ((k : ℝ) + 2) / ((k : ℝ) + 1)) = fun k : ℕ ↦ 1 + ((k : ℝ) + 1)⁻¹ from
        funext fun k ↦ by
          have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpos]; ring]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using ((tendsto_const_nhds (x := t / α).mul hratio).mul_const Zg)
  exact ge_of_tendsto htend_rhs (.of_forall happrox)

private lemma poincare_on_ball_zero_of_strongConvex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {r₀ α t : ℝ}
    (hr₀ : 0 < r₀) (hα : 0 < α) (ht : 0 < t)
    (hconv : ∀ x ∈ Metric.ball (0 : E) r₀, ∀ v : E,
      α * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ)
    {h : E → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∫ x in Metric.ball (0 : E) r₀,
      (h x - (∫ y in Metric.ball (0 : E) r₀,
          h y * Real.exp (-f y / t) ∂(volume : Measure E)) /
        (∫ y in Metric.ball (0 : E) r₀,
          Real.exp (-f y / t) ∂(volume : Measure E))) ^ 2 *
        Real.exp (-f x / t) ∂(volume : Measure E) ≤
    (t / α) * ∫ x in Metric.ball (0 : E) r₀,
      ‖gradient h x‖ ^ 2 * Real.exp (-f x / t) ∂(volume : Measure E) := by
  let μB : Measure E := (volume : Measure E).restrict (Metric.ball (0 : E) r₀)
  have : IsFiniteMeasure μB := ⟨by
    dsimp [μB]; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hcont_φ : Continuous (fun x : E ↦ Real.exp (-f x / t)) :=
    Real.continuous_exp.comp ((hf.continuous.neg).div_const t)
  have hcont_g : Continuous (fun x : E ↦ ‖gradient h x‖ ^ 2 * Real.exp (-f x / t)) :=
    (((hh.continuous_fderiv (by simp)).norm.pow 2).congr fun x ↦ by
      simp only [Pi.pow_apply, norm_gradient_eq_norm_fderiv]).mul hcont_φ
  let env : E → ℝ := fun x ↦
    (1 + |h x| + |h x| ^ 2 + ‖gradient h x‖ ^ 2) * Real.exp (-f x / t)
  have henv_cont : Continuous env :=
    (((continuous_const.add hh.continuous.abs).add (hh.continuous.abs.pow 2)).add
      ((hh.continuous_fderiv (by simp)).norm.pow 2 |>.congr fun x ↦ by
        simp only [Pi.pow_apply, norm_gradient_eq_norm_fderiv])).mul hcont_φ
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : E) r₀).exists_bound_of_continuousOn
    henv_cont.continuousOn
  let M : ℝ := max M0 0
  have h_env_le {G : E → ℝ} (hG : ∀ x, ‖G x‖ ≤ env x) (x : E)
      (hx : x ∈ Metric.closedBall (0 : E) r₀) : ‖G x‖ ≤ M :=
    (hG x).trans ((le_abs_self _).trans ((hM0 x hx).trans (le_max_left _ _)))
  let r : ℕ → ℝ := fun n ↦ r₀ * (1 - 1 / ((n : ℝ) + 2))
  have hr_pos (n : ℕ) : 0 < r n :=
    mul_pos hr₀ (sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  have hr_lt (n : ℕ) : r n < r₀ := by
    have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self _ (by positivity); nlinarith
  have hr_tend : Tendsto r atTop (𝓝 r₀) := by
    simpa [r] using (tendsto_const_nhds (x := r₀)).mul tendsto_one_sub_one_div_add_two
  let B : ℕ → Set E := fun n ↦ Metric.closedBall (0 : E) (r n)
  have htend_ind (F : E → ℝ) (hF_meas : AEStronglyMeasurable F μB)
      (hF_bdd : ∀ x ∈ Metric.closedBall (0 : E) r₀, ‖F x‖ ≤ M) :
      Tendsto (fun n : ℕ ↦ ∫ x in B n, F x ∂(volume : Measure E))
        atTop (𝓝 (∫ x in Metric.ball (0 : E) r₀, F x ∂(volume : Measure E))) := by
    have hrewrite (n : ℕ) :
        ∫ x in B n, F x ∂(volume : Measure E) = ∫ x, (B n).indicator F x ∂μB := by
      rw [← integral_indicator measurableSet_closedBall]; dsimp [μB]
      rw [← integral_indicator measurableSet_ball, Set.indicator_indicator,
        Set.inter_eq_right.mpr (Metric.closedBall_subset_ball (hr_lt n))]
    simp_rw [hrewrite]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ hF_meas.indicator measurableSet_closedBall) (integrable_const _)
      (fun n ↦ ?_) ?_
    · rw [ae_restrict_iff' measurableSet_ball]; refine .of_forall fun x hx ↦ ?_
      by_cases hxB : x ∈ B n
      · rw [Set.indicator_of_mem hxB]; exact hF_bdd x (Metric.ball_subset_closedBall hx)
      · rw [Set.indicator_of_notMem hxB, norm_zero]; exact le_max_right _ _
    · rw [ae_restrict_iff' measurableSet_ball]; refine .of_forall fun x hx ↦ ?_
      rw [mem_ball_zero_iff] at hx; refine tendsto_const_nhds.congr' ?_
      filter_upwards [hr_tend.eventually (lt_mem_nhds hx)] with n hn
      rw [Set.indicator_of_mem (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hn.le))]
  let Z₀ : ℝ := ∫ x in Metric.ball (0 : E) r₀, Real.exp (-f x / t) ∂(volume : Measure E)
  let Z₁ : ℝ := ∫ x in Metric.ball (0 : E) r₀, h x * Real.exp (-f x / t) ∂(volume : Measure E)
  let Z₂ : ℝ := ∫ x in Metric.ball (0 : E) r₀, h x ^ 2 * Real.exp (-f x / t) ∂(volume : Measure E)
  let Zg : ℝ := ∫ x in Metric.ball (0 : E) r₀,
    ‖gradient h x‖ ^ 2 * Real.exp (-f x / t) ∂(volume : Measure E)
  have hZ₀_pos : 0 < Z₀ := by
    have hball_le :
        ∫ x in Metric.closedBall (0 : E) (r 0), Real.exp (-f x / t) ∂(volume : Measure E) ≤
          Z₀ :=
      setIntegral_mono_set
        ((integrableOn_closedBall_of_cont hcont_φ 0 r₀).mono_set Metric.ball_subset_closedBall)
        (.of_forall fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall fun _ hx ↦ Metric.closedBall_subset_ball (hr_lt 0) hx)
    linarith [closedBall_exp_integral_pos (t := t) hf.continuous (hr_pos 0)]
  have hineq_n (n : ℕ) :
      (∫ x in B n, h x ^ 2 * Real.exp (-f x / t) ∂(volume : Measure E)) -
        (∫ x in B n, h x * Real.exp (-f x / t) ∂(volume : Measure E)) ^ 2 /
          (∫ x in B n, Real.exp (-f x / t) ∂(volume : Measure E)) ≤
      (t / α) * ∫ x in B n, ‖gradient h x‖ ^ 2 * Real.exp (-f x / t) ∂(volume : Measure E) := by
    have hcb := poincare_on_closedBall_zero_of_strongConvex hf (hr_pos n) (hr_lt n) hα ht hconv hh
    rwa [integral_sq_sub_mean_mul_eq (integrableOn_closedBall_of_cont hcont_φ 0 (r n))
      (integrableOn_closedBall_of_cont (hh.continuous.mul hcont_φ) 0 (r n))
      (integrableOn_closedBall_of_cont ((hh.continuous.pow 2).mul hcont_φ) 0 (r n))
      (closedBall_exp_integral_pos hf.continuous (hr_pos n))] at hcb
  have hlim_ineq : Z₂ - Z₁ ^ 2 / Z₀ ≤ (t / α) * Zg :=
    le_of_tendsto_of_tendsto
      ((htend_ind _ ((hh.continuous.pow 2).mul hcont_φ).aestronglyMeasurable
        (h_env_le fun x ↦ by
          dsimp only [Pi.pow_apply, Pi.mul_apply, env]
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [abs_nonneg (h x), sq_nonneg ‖gradient h x‖])
            (Real.exp_pos _).le)).sub
        (((htend_ind _ (hh.continuous.mul hcont_φ).aestronglyMeasurable
          (h_env_le fun x ↦ by
            dsimp only [Pi.mul_apply, env]
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul_of_nonneg_right
              (by nlinarith [abs_nonneg (h x), sq_nonneg (|h x|)]) (Real.exp_pos _).le)).pow 2).div
          (htend_ind _ hcont_φ.aestronglyMeasurable
            (h_env_le fun x ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; dsimp only [env]
              nlinarith [abs_nonneg (h x), sq_nonneg ‖gradient h x‖, Real.exp_pos (-f x / t)]))
          hZ₀_pos.ne'))
      (tendsto_const_nhds.mul (htend_ind _ hcont_g.aestronglyMeasurable
        (h_env_le fun x ↦ by
          dsimp only [env]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [abs_nonneg (h x), sq_nonneg (|h x|)]) (Real.exp_pos _).le)))
      (.of_forall hineq_n)
  rw [integral_sq_sub_mean_mul_eq
    ((integrableOn_closedBall_of_cont hcont_φ 0 r₀).mono_set Metric.ball_subset_closedBall)
    (((integrableOn_closedBall_of_cont (hh.continuous.mul hcont_φ) 0 r₀)).mono_set
      Metric.ball_subset_closedBall)
    (((integrableOn_closedBall_of_cont ((hh.continuous.pow 2).mul hcont_φ) 0 r₀)).mono_set
      Metric.ball_subset_closedBall) hZ₀_pos]
  exact hlim_ineq

/-- **Local Poincaré inequality on an $\alpha$-strongly convex open ball** (`main.tex:782–787`,
cf. Wang 2014 Theorem 3.3.2): if $f \in C^2(E)$ satisfies $\nabla^2 f(x) \succeq \alpha I$ on
$B(x_\star, r_0)$ with $\alpha, r_0 > 0$, then for every $h \in C^\infty(E)$ and $t > 0$,
$\int_{B(x_\star, r_0)} (h(x) - m)^2 e^{-f(x)/t}\,dx \le
\frac{t}{\alpha} \int_{B(x_\star, r_0)} \|\nabla h(x)\|^2 e^{-f(x)/t}\,dx$. -/
theorem poincare_on_ball_of_strongConvex
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (xStar : E) {r₀ α t : ℝ}
    (hr₀ : 0 < r₀) (hα : 0 < α) (ht : 0 < t)
    (hconv : ∀ x ∈ Metric.ball xStar r₀, ∀ v : E,
      α * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ)
    {h : E → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∫ x in Metric.ball xStar r₀,
      (h x - (∫ y in Metric.ball xStar r₀,
          h y * Real.exp (-f y / t) ∂(volume : Measure E)) /
        (∫ y in Metric.ball xStar r₀,
          Real.exp (-f y / t) ∂(volume : Measure E))) ^ 2 *
        Real.exp (-f x / t) ∂(volume : Measure E) ≤
    (t / α) * ∫ x in Metric.ball xStar r₀,
      ‖gradient h x‖ ^ 2 * Real.exp (-f x / t) ∂(volume : Measure E) := by
  let f₀ : E → ℝ := fun z ↦ f (z + xStar)
  let h₀ : E → ℝ := fun z ↦ h (z + xStar)
  have hf₀ : ContDiff ℝ 2 f₀ := hf.comp (contDiff_id.add contDiff_const)
  have hh₀ : ContDiff ℝ ∞ h₀ := hh.comp (contDiff_id.add contDiff_const)
  have hconv₀ : ∀ z ∈ Metric.ball (0 : E) r₀, ∀ v : E,
      α * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f₀ z v⟫_ℝ := fun z hz v ↦ by
    have hcx := hconv (z + xStar) (by simpa [Metric.mem_ball, dist_eq_norm, add_comm] using hz) v
    rw [inner_hessianOperator_eq_fderiv2 f] at hcx
    rwa [inner_hessianOperator_eq_fderiv2 f₀, fderiv2_comp_add_right]
  have hgrad_h₀ (z : E) : gradient h₀ z = gradient h (z + xStar) := by
    rw [gradient, gradient, fderiv_comp_add_right]
  have himg : (fun z : E ↦ z + xStar) '' Metric.ball (0 : E) r₀ = Metric.ball xStar r₀ := by
    ext x; simp only [mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
    exact ⟨by rintro ⟨z, hz, rfl⟩; simpa [add_sub_cancel_right] using hz,
      fun hx ↦ ⟨x - xStar, hx, sub_add_cancel x xStar⟩⟩
  have htr_int (G : E → ℝ) :
      ∫ z in Metric.ball (0 : E) r₀, G (z + xStar) ∂(volume : Measure E) =
        ∫ x in Metric.ball xStar r₀, G x ∂(volume : Measure E) := by
    rw [← himg, ← (measurePreserving_add_right (volume : Measure E) xStar).setIntegral_image_emb
      (Homeomorph.addRight xStar).measurableEmbedding G (Metric.ball (0 : E) r₀)]
  have h0 := poincare_on_ball_zero_of_strongConvex hf₀ hr₀ hα ht hconv₀ hh₀
  dsimp [f₀, h₀] at h0
  rw [show (fun z : E ↦ ‖gradient (fun w ↦ h (w + xStar)) z‖ ^ 2 * Real.exp (-f (z + xStar) / t)) =
      fun z ↦ ‖gradient h (z + xStar)‖ ^ 2 * Real.exp (-f (z + xStar) / t) from
        funext fun z ↦ by rw [hgrad_h₀ z],
    htr_int (fun x ↦ h x * Real.exp (-f x / t)), htr_int (fun x ↦ Real.exp (-f x / t)),
    htr_int (fun x ↦ ‖gradient h x‖ ^ 2 * Real.exp (-f x / t))] at h0
  set m : ℝ := (∫ y in Metric.ball xStar r₀, h y * Real.exp (-f y / t) ∂(volume : Measure E)) /
    (∫ y in Metric.ball xStar r₀, Real.exp (-f y / t) ∂(volume : Measure E))
  exact (htr_int (fun x ↦ (h x - m) ^ 2 * Real.exp (-f x / t))).symm.trans_le h0

/-- Local Poincaré inequality on `Metric.ball xStar r₀` written directly with respect to
`gibbsMeasure f t`. -/
theorem poincare_on_ball_gibbsMeasure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (xStar : E) {r₀ α t : ℝ}
    (hr₀ : 0 < r₀) (hα : 0 < α) (ht : 0 < t)
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E))
    (hconv : ∀ x ∈ Metric.ball xStar r₀, ∀ v : E,
      α * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f x v⟫_ℝ)
    {h : E → ℝ} (hh : ContDiff ℝ ∞ h) :
    ∫ x in Metric.ball xStar r₀,
      (h x - (∫ y in Metric.ball xStar r₀, h y ∂(gibbsMeasure f t)) /
        ((gibbsMeasure f t) (Metric.ball xStar r₀)).toReal) ^ 2 ∂(gibbsMeasure f t) ≤
    (t / α) * ∫ x in Metric.ball xStar r₀, ‖gradient h x‖ ^ 2 ∂(gibbsMeasure f t) := by
  set φ : E → ℝ := fun x ↦ Real.exp (-f x / t)
  set Z : ℝ := ∫ y, φ y ∂(volume : Measure E)
  have hZpos : 0 < Z := gibbsPartition_pos hint
  have hmeas_ball : ((gibbsMeasure f t) (Metric.ball xStar r₀)).toReal =
      (∫ y in Metric.ball xStar r₀, φ y ∂(volume : Measure E)) / Z := by
    rw [gibbsMeasure_def, tilted_apply' _ _ measurableSet_ball,
      ← ofReal_integral_eq_lintegral_ofReal (hint.integrableOn.div_const Z)
        (.of_forall fun _ ↦ div_nonneg (Real.exp_pos _).le hZpos.le),
      integral_div,
      ENNReal.toReal_ofReal (div_nonneg
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ (Real.exp_pos _).le) hZpos.le)]
  have hint_ball (G : E → ℝ) :
      ∫ x in Metric.ball xStar r₀, G x ∂(gibbsMeasure f t) =
        Z⁻¹ * ∫ x in Metric.ball xStar r₀, G x * φ x ∂(volume : Measure E) := by
    rw [← integral_indicator measurableSet_ball, gibbsMeasure_def, integral_tilted,
      ← integral_indicator measurableSet_ball, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Metric.ball xStar r₀
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, φ, Z, div_eq_mul_inv]; ring
    · simp [Set.indicator_of_notMem hx]
  have hm_eq : (∫ y in Metric.ball xStar r₀, h y ∂(gibbsMeasure f t)) /
      ((gibbsMeasure f t) (Metric.ball xStar r₀)).toReal =
      (∫ y in Metric.ball xStar r₀, h y * φ y ∂(volume : Measure E)) /
        (∫ y in Metric.ball xStar r₀, φ y ∂(volume : Measure E)) := by
    rw [hint_ball h, hmeas_ball]; field_simp [hZpos.ne']
  rw [hm_eq, hint_ball, hint_ball]
  have hmul := mul_le_mul_of_nonneg_left
    (poincare_on_ball_of_strongConvex hf xStar hr₀ hα ht hconv hh) (inv_nonneg.mpr hZpos.le)
  dsimp [φ]; linarith

end LocalBallPoincare

section LyapunovPoincare

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_inner_gradient_eq_neg_gibbsGenerator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ}
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E))
    {W : E → ℝ} (hW : ContDiff ℝ 2 W)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφcs : HasCompactSupport φ) :
    ∫ x, ⟪gradient φ x, gradient W x⟫_ℝ ∂(gibbsMeasure f t) =
      ∫ x, -(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ) * φ x ∂(gibbsMeasure f t) := by
  set p : E → ℝ := fun x ↦ Real.exp (-f x / t)
  set Z : ℝ := ∫ y, p y ∂(volume : Measure E)
  have hZpos : 0 < Z := gibbsPartition_pos hint
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hp_cont : Continuous p := Real.continuous_exp.comp (hf1.continuous.neg.div_const t)
  have hd_arg (x : E) : DifferentiableAt ℝ (fun y ↦ -f y / t) x := by
    rw [show (fun y ↦ -f y / t) = fun y ↦ (-1 / t) * f y from funext fun y ↦ by ring]
    exact (hf1.differentiable (by norm_num) x).const_mul (-1 / t)
  have hp_diff : Differentiable ℝ p := fun x ↦ (hd_arg x).exp
  have hp_fderiv (x v : E) : fderiv ℝ p x v = (-t⁻¹) * p x * fderiv ℝ f x v := by
    have hfd : fderiv ℝ (fun y ↦ -f y / t) x = (-1 / t) • fderiv ℝ f x := by
      ext w
      rw [show (fun y ↦ -f y / t) = fun y ↦ (-1 / t) * f y from funext fun y ↦ by ring,
        fderiv_const_mul (hf1.differentiable (by norm_num) x)]
    rw [fderiv_exp (hd_arg x), hfd]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, p, neg_div, one_div]; ring
  have hW_fd1 : ContDiff ℝ 1 (fderiv ℝ W) := hW.fderiv_right (m := 1) (by norm_num)
  have hW_fd_cont : Continuous (fderiv ℝ W) := hW1.continuous_fderiv (by norm_num)
  have hW_fd_diff : Differentiable ℝ (fderiv ℝ W) := hW_fd1.differentiable (by norm_num)
  let b := stdOrthonormalBasis ℝ E
  have hWi2_cont (i) : Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ W y (b i)) x (b i)) := by
    rw [show (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ W y (b i)) x (b i)) =
        fun x ↦ fderiv ℝ (fderiv ℝ W) x (b i) (b i) from
      funext fun x ↦ by rw [fderiv_clm_apply (hW_fd_diff x) (differentiableAt_const (b i))]; simp]
    exact (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).continuous.comp
        (hW_fd1.continuous_fderiv (by norm_num)))
  have hcoord (i) :
      ∫ x, p x * (fderiv ℝ φ x (b i) * fderiv ℝ W x (b i)) ∂(volume : Measure E) =
        ∫ x, p x * (-(fderiv ℝ (fun y ↦ fderiv ℝ W y (b i)) x (b i) -
          t⁻¹ * (fderiv ℝ f x (b i) * fderiv ℝ W x (b i)))) * φ x ∂(volume : Measure E) := by
    let u : E → ℝ := fun x ↦ p x * fderiv ℝ W x (b i)
    have hWi_cont : Continuous (fun x ↦ fderiv ℝ W x (b i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp hW_fd_cont
    have hWi_diff : Differentiable ℝ (fun x ↦ fderiv ℝ W x (b i)) := fun x ↦
      (hW_fd_diff x).clm_apply (differentiableAt_const (b i))
    have hu_fd (x : E) : fderiv ℝ u x (b i) =
        (-t⁻¹) * p x * fderiv ℝ f x (b i) * fderiv ℝ W x (b i) +
          p x * fderiv ℝ (fun y ↦ fderiv ℝ W y (b i)) x (b i) := by
      dsimp [u]; rw [fderiv_fun_mul (hp_diff x) (hWi_diff x)]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hp_fderiv x (b i)]; ring
    have hu_fd_cont : Continuous (fun x ↦ fderiv ℝ u x (b i)) := by
      rw [show (fun x ↦ fderiv ℝ u x (b i)) = _ from funext hu_fd]
      exact (((continuous_const.mul hp_cont).mul
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
          (hf1.continuous_fderiv (by norm_num)))).mul hWi_cont).add (hp_cont.mul (hWi2_cont i))
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hu_fd_cont.mul hφ.continuous).integrable_of_hasCompactSupport
        (μ := (volume : Measure E)) hφcs.mul_left)
      (((hp_cont.mul hWi_cont).mul ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        (hφ.continuous_fderiv (by norm_num)))).integrable_of_hasCompactSupport
        (μ := (volume : Measure E)) (hφcs.fderiv_apply ℝ (b i)).mul_left)
      (((hp_cont.mul hWi_cont).mul hφ.continuous).integrable_of_hasCompactSupport
        (μ := (volume : Measure E)) hφcs.mul_left)
      (fun x _ ↦ (hp_diff x).mul (hWi_diff x)) (fun x _ ↦ hφ.differentiable (by norm_num) x)
    rw [show (fun x ↦ p x * (fderiv ℝ φ x (b i) * fderiv ℝ W x (b i))) =
        fun x ↦ u x * fderiv ℝ φ x (b i) from funext fun x ↦ by dsimp [u]; ring,
      hibp, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hu_fd x]; ring)
  have hsum_lhs :
      ∫ x, p x * ⟪gradient φ x, gradient W x⟫_ℝ ∂(volume : Measure E) =
        ∑ i, ∫ x, p x * (fderiv ℝ φ x (b i) * fderiv ℝ W x (b i)) ∂(volume : Measure E) := by
    rw [show (fun x ↦ p x * ⟪gradient φ x, gradient W x⟫_ℝ) =
        fun x ↦ ∑ i, p x * (fderiv ℝ φ x (b i) * fderiv ℝ W x (b i)) from funext fun x ↦ by
      rw [← b.sum_inner_mul_inner (gradient φ x) (gradient W x), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_gradient_left, real_inner_comm, inner_gradient_left],
      integral_finset_sum_fun]
    intro i _
    exact (hp_cont.mul (((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
      (hφ.continuous_fderiv (by norm_num))).mul
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        hW_fd_cont))).integrable_of_hasCompactSupport
      (hφcs.fderiv_apply ℝ (b i)).mul_right.mul_left
  have hsum_rhs :
      ∫ x, p x * (-(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ)) * φ x ∂(volume : Measure E) =
        ∑ i, ∫ x, p x * (-(fderiv ℝ (fun y ↦ fderiv ℝ W y (b i)) x (b i) -
          t⁻¹ * (fderiv ℝ f x (b i) * fderiv ℝ W x (b i)))) * φ x ∂(volume : Measure E) := by
    rw [show (fun x ↦ p x * (-(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ)) * φ x) =
        fun x ↦ ∑ i, p x * (-(fderiv ℝ (fun y ↦ fderiv ℝ W y (b i)) x (b i) -
          t⁻¹ * (fderiv ℝ f x (b i) * fderiv ℝ W x (b i)))) * φ x from funext fun x ↦ by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hW_fd_diff x),
        ← b.sum_inner_mul_inner (gradient f x) (gradient W x), Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_gradient_left, real_inner_comm, inner_gradient_left],
      integral_finset_sum_fun]
    intro i _
    exact ((hp_cont.mul (((hWi2_cont i).sub
      (continuous_const.mul (((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        (hf1.continuous_fderiv (by norm_num))).mul
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp hW_fd_cont)))).neg)).mul
      hφ.continuous).integrable_of_hasCompactSupport hφcs.mul_left
  have htil_mul (g : E → ℝ) :
      (∫ x, (p x / Z) • g x ∂(volume : Measure E)) =
        Z⁻¹ * ∫ x, p x * g x ∂(volume : Measure E) := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv]; ring
  rw [gibbsMeasure_def, integral_tilted, integral_tilted, htil_mul, htil_mul]
  congr 1
  rw [show ∫ x, p x * (-(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ) * φ x)
        ∂(volume : Measure E) =
      ∫ x, p x * (-(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ)) * φ x
        ∂(volume : Measure E) from integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring),
    hsum_lhs, hsum_rhs]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

private lemma variance_le_integral_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} (hm : MemLp h 2 μ) (c : ℝ) :
    variance h μ ≤ ∫ x, (h x - c) ^ 2 ∂μ := by
  have hint_h : Integrable h μ := hm.integrable one_le_two
  rw [variance_eq_sub hm]; dsimp [Pi.pow_apply]
  rw [show (fun x ↦ (h x - c) ^ 2) = fun x ↦ h x ^ 2 + ((-2 * c) * h x + c ^ 2) from
      funext fun x ↦ by ring,
    integral_add (f := fun x ↦ h x ^ 2) (g := fun x ↦ (-2 * c) * h x + c ^ 2)
      hm.integrable_sq ((hint_h.const_mul (-2 * c)).add (integrable_const (c ^ 2))),
    integral_add (f := fun x ↦ (-2 * c) * h x) (g := fun _ ↦ c ^ 2)
      (hint_h.const_mul (-2 * c)) (integrable_const (c ^ 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  nlinarith [sq_nonneg ((∫ x, h x ∂μ) - c)]

/-- **Poincaré Lyapunov criterion** (`Lemma~\ref{lem:sufficient}`, `main.tex:756–774`,
cf. Bakry–Gentil–Ledoux 2014 Theorem 4.6.2): if $W \in C^2(E)$ satisfies $W(x) \ge 1$,
$\mu_t|_K$ satisfies a local Poincaré inequality with constant $C_K \ge 0$, and
$-\mathcal{L}_{\mu_t} W(x) \ge \lambda (1 - b \mathbf{1}_K(x)) W(x)$ for constants
$\lambda, b > 0$, then $\mu_t$ satisfies the Poincaré inequality with constant
$\lambda^{-1} + b C_K$. -/
theorem poincareInequality_of_lyapunov
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ}
    (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E))
    {W : E → ℝ} (hW : ContDiff ℝ 2 W) (hW1 : ∀ x : E, 1 ≤ W x)
    {K : Set E} (hK : MeasurableSet K) {CK : ℝ} (hCK : 0 ≤ CK)
    (hpoinc_K : ∀ h : E → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∫ x in K, (h x - (∫ y in K, h y ∂(gibbsMeasure f t)) /
        ((gibbsMeasure f t) K).toReal) ^ 2 ∂(gibbsMeasure f t) ≤
        CK * ∫ x in K, ‖gradient h x‖ ^ 2 ∂(gibbsMeasure f t))
    {lam b : ℝ} (hlam : 0 < lam) (hb : 0 < b)
    (hlyap : ∀ x : E,
      -(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ) ≥
        lam * (1 - b * K.indicator (fun _ ↦ (1 : ℝ)) x) * W x) :
    (gibbsMeasure f t).PoincareInequality (lam⁻¹ + b * CK) := by
  let μ : Measure E := gibbsMeasure f t
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hint
  rw [Measure.poincareInequality_iff_forall_hasCompactSupport]
  intro h hh hhcs
  let mK : ℝ := (∫ y in K, h y ∂μ) / (μ K).toReal
  let g : E → ℝ := fun x ↦ h x - mK
  obtain ⟨Mh0, hMh0⟩ := hhcs.exists_bound_of_continuous hh.continuous
  obtain ⟨Mdh0, hMdh0⟩ := (hhcs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hh.continuous_fderiv (by simp))
  let Mh : ℝ := max Mh0 0
  let Mdh : ℝ := max Mdh0 0
  have hMh_le (x : E) : |h x| ≤ Mh := (hMh0 x).trans (le_max_left _ _)
  have hMdh_le (x : E) : ‖fderiv ℝ h x‖ ≤ Mdh := (hMdh0 x).trans (le_max_left _ _)
  have hvar_le : variance h μ ≤ ∫ x, g x ^ 2 ∂μ :=
    variance_le_integral_sub_sq
      (MemLp.of_bound hh.continuous.aestronglyMeasurable Mh (.of_forall hMh_le)) mK
  obtain ⟨χ, Cχ, _, hχ_cinf, hχ_cs, hχ_nonneg, hχ_le_one, hχ_one, hχ_fderiv_bdd⟩ :=
    exists_smooth_radial_cutoff_seq E
  let gn : ℕ → E → ℝ := fun n x ↦ χ n x * g x
  let Mg : ℝ := Mh + |mK|
  let Mdg : ℝ := Cχ * Mg + Mdh
  have hg_cinf : ContDiff ℝ ∞ g := hh.sub contDiff_const
  have hgn_cinf (n : ℕ) : ContDiff ℝ ∞ (gn n) := (hχ_cinf n).mul hg_cinf
  have hgn_cs (n : ℕ) : HasCompactSupport (gn n) := (hχ_cs n).mul_right
  have hg_bdd (x : E) : |g x| ≤ Mg := by dsimp [g, Mg]; linarith [abs_sub (h x) mK, hMh_le x]
  have hgn_bdd (n : ℕ) (x : E) : |gn n x| ≤ Mg := by
    dsimp [gn]; rw [abs_mul, abs_of_nonneg (hχ_nonneg n x)]
    nlinarith [hχ_le_one n x, hg_bdd x, abs_nonneg (g x)]
  have hgn_fderiv_bdd (n : ℕ) (x : E) : ‖fderiv ℝ (gn n) x‖ ≤ Mdg := by
    have hfd : fderiv ℝ (gn n) x = χ n x • fderiv ℝ h x + g x • fderiv ℝ (χ n) x := by
      rw [fderiv_fun_mul ((hχ_cinf n).differentiable (by simp) x)
        (hg_cinf.differentiable (by simp) x), show fderiv ℝ g x = fderiv ℝ h x by
          dsimp [g]; rw [fderiv_sub_const]]
    rw [hfd]
    calc ‖χ n x • fderiv ℝ h x + g x • fderiv ℝ (χ n) x‖
        ≤ ‖χ n x • fderiv ℝ h x‖ + ‖g x • fderiv ℝ (χ n) x‖ := norm_add_le _ _
      _ = |χ n x| * ‖fderiv ℝ h x‖ + |g x| * ‖fderiv ℝ (χ n) x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 * Mdh + Mg * Cχ := by
          rw [abs_of_nonneg (hχ_nonneg n x)]
          exact add_le_add (mul_le_mul (hχ_le_one n x) (hMdh_le x) (norm_nonneg _) zero_le_one)
            (mul_le_mul (hg_bdd x) (hχ_fderiv_bdd n x) (norm_nonneg _) (by dsimp [Mg]; positivity))
      _ = Mdg := by dsimp [Mdg]; ring
  have hgn_tend (x : E) : Tendsto (fun n : ℕ ↦ gn n x) atTop (𝓝 (g x)) := by
    obtain ⟨N, _⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hxn : ‖x‖ ≤ (n : ℝ) + 1 := by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
    dsimp [gn]; rw [hχ_one n x hxn, one_mul]
  have hgn_grad_tend (x : E) : Tendsto (fun n : ℕ ↦ ‖gradient (gn n) x‖ ^ 2) atTop
      (𝓝 (‖gradient h x‖ ^ 2)) := by
    obtain ⟨N, _⟩ := exists_nat_gt ‖x‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hev : gn n =ᶠ[𝓝 x] g := by
      have hlt : ‖x‖ < (n : ℝ) + 1 := by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
      dsimp [gn]; rw [hχ_one n y hy.le, one_mul]
    rw [norm_gradient_eq_norm_fderiv, norm_gradient_eq_norm_fderiv, hev.fderiv_eq,
      show fderiv ℝ g x = fderiv ℝ h x by dsimp [g]; rw [fderiv_sub_const]]
  have hineq_n (n : ℕ) :
      lam * ∫ x, gn n x ^ 2 ∂μ - lam * b * ∫ x in K, gn n x ^ 2 ∂μ ≤
        ∫ x, ‖gradient (gn n) x‖ ^ 2 ∂μ := by
    let φn : E → ℝ := fun x ↦ gn n x ^ 2 / W x
    have hW_ne (x : E) : W x ≠ 0 := by linarith [hW1 x]
    have hφn_c1 : ContDiff ℝ 1 φn :=
      (((hgn_cinf n).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).pow 2).div
        (hW.of_le (by norm_num)) hW_ne
    have hφn_cs : HasCompactSupport φn :=
      (hgn_cs n).mono fun x hx h0 ↦
        hx (by simp only [Function.mem_support, ne_eq] at hx; simp [φn, h0])
    have hibp := integral_inner_gradient_eq_neg_gibbsGenerator hf hint hW hφn_c1 hφn_cs
    have hgrad_φn (x : E) :
        gradient φn x =
          (2 * gn n x / W x) • gradient (gn n) x - (gn n x ^ 2 / W x ^ 2) • gradient W x := by
      apply ext_inner_right ℝ; intro v
      have hdg : DifferentiableAt ℝ (fun y ↦ gn n y ^ 2) x :=
        (((hgn_cinf n).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).pow 2).differentiable
          one_ne_zero x
      have hdW : DifferentiableAt ℝ W x := hW.differentiable (by norm_num) x
      have hfd_sq : fderiv ℝ (fun y ↦ gn n y ^ 2) x = (2 * gn n x) • fderiv ℝ (gn n) x := by
        ext w
        rw [show (fun y ↦ gn n y ^ 2) = fun y ↦ gn n y * gn n y from funext fun y ↦ by ring,
          fderiv_fun_mul ((hgn_cinf n).differentiable (by simp) x)
            ((hgn_cinf n).differentiable (by simp) x)]
        simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
      rw [inner_gradient_left, inner_sub_left, inner_smul_left, inner_smul_left,
        inner_gradient_left, inner_gradient_left]
      simp only [conj_trivial]; dsimp [φn]
      have hinv : HasFDerivAt (fun y ↦ (W y)⁻¹) (-(W x ^ 2)⁻¹ • fderiv ℝ W x) x :=
        (hasDerivAt_inv (hW_ne x)).comp_hasFDerivAt x hdW.hasFDerivAt
      rw [show (fun y ↦ gn n y ^ 2 / W y) = fun y ↦ gn n y ^ 2 * (W y)⁻¹ from
        funext fun y ↦ div_eq_mul_inv _ _,
        fderiv_fun_mul hdg hinv.differentiableAt, hinv.fderiv, hfd_sq]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      field_simp [hW_ne x]; ring
    have hpt_grad (x : E) : ⟪gradient φn x, gradient W x⟫_ℝ ≤ ‖gradient (gn n) x‖ ^ 2 := by
      rw [hgrad_φn x, inner_sub_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      have hsq : 0 ≤ ‖gradient (gn n) x - (gn n x / W x) • gradient W x‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs,
        div_pow] at hsq
      ring_nf at hsq ⊢; linarith
    have hpt_lyap (x : E) :
        lam * gn n x ^ 2 - lam * b * K.indicator (fun y ↦ gn n y ^ 2) x ≤
          -(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ) * φn x := by
      have hW_pos : 0 < W x := by linarith [hW1 x]
      have hmul := mul_le_mul_of_nonneg_right (hlyap x) (div_nonneg (sq_nonneg (gn n x)) hW_pos.le)
      have hW_cancel : W x * φn x = gn n x ^ 2 := by dsimp [φn]; field_simp [hW_ne x]
      by_cases hxK : x ∈ K
      · simp only [Set.indicator_of_mem hxK, mul_one] at hmul ⊢
        calc lam * gn n x ^ 2 - lam * b * gn n x ^ 2
            = lam * (1 - b) * W x * φn x := by rw [← hW_cancel]; ring
          _ ≤ -(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ) * φn x := hmul
      · simp only [Set.indicator_of_notMem hxK, mul_zero, sub_zero, mul_one] at hmul ⊢
        calc lam * gn n x ^ 2 = lam * W x * φn x := by rw [← hW_cancel]; ring
          _ ≤ -(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ) * φn x := hmul
    have hint_gn2 : Integrable (fun x ↦ gn n x ^ 2) μ :=
      (MemLp.of_bound ((hgn_cinf n).continuous.aestronglyMeasurable) Mg
        (.of_forall (hgn_bdd n))).integrable_sq
    have hint_lyap : Integrable
        (fun x ↦ -(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ) * φn x) μ :=
      (((hW.continuous_laplacian.sub (continuous_const.mul
        ((hf.gradient_right (m := 1) (by norm_num)).continuous.inner
          (hW.gradient_right (m := 1) (by norm_num)).continuous))).neg).mul
        hφn_c1.continuous).integrable_of_hasCompactSupport hφn_cs.mul_left
    have hint_gw : Integrable (fun x ↦ ⟪gradient φn x, gradient W x⟫_ℝ) μ := by
      have hgrad_φn_cs : HasCompactSupport (gradient φn) :=
        (hφn_cs.fderiv (𝕜 := ℝ)).mono fun x hx ↦ by
          simp only [Function.mem_support, ne_eq, gradient,
            LinearIsometryEquiv.map_eq_zero_iff] at hx ⊢; exact hx
      exact (((InnerProductSpace.toDual ℝ E).symm.continuous.comp
        (hφn_c1.continuous_fderiv one_ne_zero)).inner
        (hW.gradient_right (m := 1) (by norm_num)).continuous).integrable_of_hasCompactSupport
        (hgrad_φn_cs.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hint_ngn : Integrable (fun x ↦ ‖gradient (gn n) x‖ ^ 2) μ := by
      have hint_nfd := (MemLp.of_bound (μ := μ)
        ((((hgn_cinf n).continuous_fderiv (by simp)).norm).aestronglyMeasurable) Mdg
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hgn_fderiv_bdd n x)).integrable_sq
      simpa only [norm_gradient_eq_norm_fderiv] using hint_nfd
    have h1 :
        ∫ x, (lam * gn n x ^ 2 - lam * b * K.indicator (fun y ↦ gn n y ^ 2) x) ∂μ ≤
          ∫ x, -(Δ W x - t⁻¹ * ⟪gradient f x, gradient W x⟫_ℝ) * φn x ∂μ :=
      integral_mono
        ((hint_gn2.const_mul lam).sub ((hint_gn2.indicator hK).const_mul (lam * b)))
        hint_lyap hpt_lyap
    have h2 := integral_mono hint_gw hint_ngn hpt_grad
    rw [integral_sub (hint_gn2.const_mul lam) ((hint_gn2.indicator hK).const_mul (lam * b)),
      integral_const_mul, integral_const_mul, integral_indicator hK] at h1
    dsimp [μ] at h1 h2 ⊢; linarith
  have hlim_sq (ν : Measure E) [IsFiniteMeasure ν] :
      Tendsto (fun n : ℕ ↦ ∫ x, gn n x ^ 2 ∂ν) atTop (𝓝 (∫ x, g x ^ 2 ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Mg ^ 2)
      (fun n ↦ ((hgn_cinf n).continuous.pow 2).aestronglyMeasurable)
      (integrable_const (μ := ν) (Mg ^ 2))
      (fun n ↦ .of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgn_bdd n x) 2)
      (.of_forall fun x ↦ (hgn_tend x).pow 2)
  have hlim_grad : Tendsto (fun n : ℕ ↦ ∫ x, ‖gradient (gn n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖gradient h x‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Mdg ^ 2)
      (fun n ↦ (((hgn_cinf n).continuous_fderiv (by simp)).norm.pow 2 |>.congr fun x ↦ by
        simp only [Pi.pow_apply, norm_gradient_eq_norm_fderiv]).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_gradient_eq_norm_fderiv]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgn_fderiv_bdd n x) 2)
      (.of_forall hgn_grad_tend)
  have hlim_ineq :
      lam * ∫ x, g x ^ 2 ∂μ - lam * b * ∫ x in K, g x ^ 2 ∂μ ≤
        ∫ x, ‖gradient h x‖ ^ 2 ∂μ :=
    le_of_tendsto_of_tendsto
      ((tendsto_const_nhds (x := lam).mul (hlim_sq μ)).sub
        (tendsto_const_nhds (x := lam * b).mul (hlim_sq (μ.restrict K))))
      hlim_grad (.of_forall hineq_n)
  have hK_bound : ∫ x in K, g x ^ 2 ∂μ ≤ CK * ∫ x, ‖gradient h x‖ ^ 2 ∂μ := by
    have hgrad_le : ∫ x in K, ‖gradient h x‖ ^ 2 ∂μ ≤ ∫ x, ‖gradient h x‖ ^ 2 ∂μ := by
      refine setIntegral_le_integral ?_ (.of_forall fun _ ↦ sq_nonneg _)
      have hint_fd := (MemLp.of_bound (μ := μ)
        (((hh.continuous_fderiv (by simp)).norm).aestronglyMeasurable) Mdh
        (.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hMdh_le x)).integrable_sq
      simpa only [norm_gradient_eq_norm_fderiv] using hint_fd
    exact (hpoinc_K h hh hhcs).trans (mul_le_mul_of_nonneg_left hgrad_le hCK)
  have hmul_b := mul_le_mul_of_nonneg_left hK_bound (mul_nonneg hlam.le hb.le)
  have hlam_g2 : lam * ∫ x, g x ^ 2 ∂μ ≤ (1 + lam * b * CK) * ∫ x, ‖gradient h x‖ ^ 2 ∂μ := by
    linarith
  have hg2_le : ∫ x, g x ^ 2 ∂μ ≤ (lam⁻¹ + b * CK) * ∫ x, ‖gradient h x‖ ^ 2 ∂μ := by
    have hdiv := mul_le_mul_of_nonneg_left hlam_g2 (inv_nonneg.mpr hlam.le)
    have h1 : lam⁻¹ * (lam * ∫ x, g x ^ 2 ∂μ) = ∫ x, g x ^ 2 ∂μ := by field_simp [hlam.ne']
    have h2 : lam⁻¹ * ((1 + lam * b * CK) * ∫ x, ‖gradient h x‖ ^ 2 ∂μ) =
        (lam⁻¹ + b * CK) * ∫ x, ‖gradient h x‖ ^ 2 ∂μ := by field_simp [hlam.ne']
    linarith
  have hgrad_eq : ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂μ = ∫ x, ‖gradient h x‖ ^ 2 ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [norm_gradient_eq_norm_fderiv])
  rw [hgrad_eq]; exact hvar_le.trans hg2_le

end LyapunovPoincare

end Papers.arxiv_2411_11415
