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

public import Papers.arxiv_2411_11415.Defs

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Gibbs Integration by Parts and Defective Log-Sobolev Tightening

This module establishes two core analytic tools used in Chewi and Stromme (2024,
`arXiv:2411.11415`):

1. **Integration by parts for Gibbs measures** (`Remark~\ref{rem:negative_log-density_notation}`,
   `main.tex:520–532`): for $\mu_t \propto e^{-f/t}$ on a finite-dimensional real inner product
   space `E` and any smooth compactly supported test function `u`, we establish the exact Gibbs
   integration-by-parts identities relating $\int \langle \nabla f, \nabla(u^2)\rangle\,d\mu_t$ and
   $\int \langle \nabla f, \nabla u\rangle u\,d\mu_t$ to $\int \|\nabla f\|^2 u^2\,d\mu_t$ and
   $\int (\Delta f) u^2\,d\mu_t$, together with the negative-log-density divergence identity.
2. **Rothaus entropy perturbation and defective LSI tightening**
   (`Lemma~\ref{lem:improved_tightening}`, `main.tex:486–496`): we prove the elementary pointwise
   Rothaus inequality, deduce the centered-perturbation entropy bound
   $\mathrm{Ent}_\mu((m + v)^2) \le \mathrm{Ent}_\mu(v^2) + 5 \int v^2\,d\mu$, and combine it
   with a $(C, D)$-defective log-Sobolev inequality and a Poincaré inequality to obtain explicit
   upper bounds on `Measure.logSobolevConstant μ`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set TauCeti Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

namespace Papers.arxiv_2411_11415

section GibbsIntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma differentiableAt_neg_div_const {f : E → ℝ} (hf : Differentiable ℝ f) (t : ℝ)
    (x : E) :
    DifferentiableAt ℝ (fun y ↦ -f y / t) x := by
  have hfun : (fun y ↦ -f y / t) = fun y ↦ (-1 / t) * f y := by ext y; ring
  rw [hfun]
  exact (hf x).const_mul (-1 / t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_exp_neg_div_apply {f : E → ℝ} (hf : Differentiable ℝ f) {t : ℝ}
    (x v : E) :
    fderiv ℝ (fun y ↦ Real.exp (-f y / t)) x v =
      (-1 / t) * Real.exp (-f x / t) * fderiv ℝ f x v := by
  have h1 : DifferentiableAt ℝ (fun y ↦ -f y / t) x :=
    differentiableAt_neg_div_const hf t x
  have hfd : fderiv ℝ (fun y ↦ -f y / t) x = (-1 / t) • fderiv ℝ f x := by
    ext w
    have hfun : (fun y ↦ -f y / t) = fun y ↦ (-1 / t) * f y := by
      ext y; ring
    rw [hfun, fderiv_const_mul (hf x)]
  rw [fderiv_exp h1, hfd]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma gradient_sq_apply {u : E → ℝ} (hu : Differentiable ℝ u) (x : E) :
    gradient (fun y ↦ u y ^ 2) x = (2 * u x) • gradient u x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, inner_smul_left, inner_gradient_left]
  simp only [conj_trivial]
  have hpow : (fun y ↦ u y ^ 2) = fun y ↦ u y * u y := by ext y; ring
  rw [hpow, fderiv_fun_mul (hu x) (hu x)]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Integration by parts for a smooth compactly supported test function `w` against
`gibbsMeasure f t`: $\int \langle \nabla f, \nabla w \rangle\,d\mu_t = t \int \Delta w\,d\mu_t$.
-/
theorem integral_inner_gradient_gibbsMeasure {f : E → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ}
    (ht : 0 < t) (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E))
    {w : E → ℝ} (hw : ContDiff ℝ 2 w) (hwcs : HasCompactSupport w) :
    ∫ x, ⟪gradient f x, gradient w x⟫_ℝ ∂(gibbsMeasure f t) =
      t * ∫ x, Δ w x ∂(gibbsMeasure f t) := by
  set φ : E → ℝ := fun x ↦ Real.exp (-f x / t)
  set Z : ℝ := ∫ y, φ y ∂(volume : Measure E)
  have hZpos : 0 < Z := gibbsPartition_pos hint
  have hZne : Z ≠ 0 := hZpos.ne'
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hφ_cont : Continuous φ :=
    Real.continuous_exp.comp (hf1.continuous.neg.div_const t)
  have hw_fderiv_cont : Continuous (fderiv ℝ w) := hw1.continuous_fderiv (by norm_num)
  have hw_fderiv1 : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (m := 1) (by norm_num)
  have hw_fderiv2_cont : Continuous (fderiv ℝ (fderiv ℝ w)) :=
    hw_fderiv1.continuous_fderiv (by norm_num)
  have hw_fderiv_diff : Differentiable ℝ (fderiv ℝ w) := hw_fderiv1.differentiable (by norm_num)
  let b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i,
      ∫ x, φ x * (fderiv ℝ f x (b i) * fderiv ℝ w x (b i)) ∂(volume : Measure E) =
        t * ∫ x, φ x * fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i) ∂(volume : Measure E) := by
    intro i
    have hi_cs : HasCompactSupport (fun x ↦ fderiv ℝ w x (b i)) := hwcs.fderiv_apply ℝ (b i)
    have hi_cont : Continuous (fun x ↦ fderiv ℝ w x (b i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp hw_fderiv_cont
    have hi_diff : Differentiable ℝ (fun x ↦ fderiv ℝ w x (b i)) := fun x ↦
      (hw_fderiv_diff x).clm_apply (differentiableAt_const (b i))
    have hi2_cont : Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i)) := by
      have heq : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i)) =
          fun x ↦ fderiv ℝ (fderiv ℝ w) x (b i) (b i) := by
        ext x
        rw [fderiv_clm_apply (hw_fderiv_diff x) (differentiableAt_const (b i))]
        simp
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).continuous.comp hw_fderiv2_cont)
    have hφ_diff : Differentiable ℝ φ := fun x ↦
      DifferentiableAt.exp (differentiableAt_neg_div_const (hf1.differentiable (by norm_num)) t x)
    have h1 : Integrable (fun x ↦ fderiv ℝ φ x (b i) * fderiv ℝ w x (b i))
        (volume : Measure E) := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hi_cs.mul_left
      have hfd_eq : ∀ x, fderiv ℝ φ x (b i) = (-1 / t) * φ x * fderiv ℝ f x (b i) :=
        fun x ↦ fderiv_exp_neg_div_apply (hf1.differentiable (by norm_num)) x (b i)
      simp_rw [hfd_eq]
      exact ((continuous_const.mul hφ_cont).mul
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
          (hf1.continuous_fderiv (by norm_num)))).mul hi_cont
    have h2 : Integrable (fun x ↦ φ x * fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i))
        (volume : Measure E) := by
      have hcs2 : HasCompactSupport (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i)) :=
        hi_cs.fderiv_apply ℝ (b i)
      exact (hφ_cont.mul hi2_cont).integrable_of_hasCompactSupport hcs2.mul_left
    have h3 : Integrable (fun x ↦ φ x * fderiv ℝ w x (b i)) (volume : Measure E) :=
      (hφ_cont.mul hi_cont).integrable_of_hasCompactSupport hi_cs.mul_left
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ ↦ hφ_diff x) (fun x _ ↦ hi_diff x)
    have h_lhs :
        (fun x ↦ φ x * (fderiv ℝ f x (b i) * fderiv ℝ w x (b i))) =
          fun x ↦ (-t) * (fderiv ℝ φ x (b i) * fderiv ℝ w x (b i)) := by
      ext x
      dsimp only [φ]
      rw [fderiv_exp_neg_div_apply (hf1.differentiable (by norm_num)) x (b i)]
      have htne : t ≠ 0 := ht.ne'
      have hmul_eq : Real.exp (-f x / t) * (fderiv ℝ f x (b i) * fderiv ℝ w x (b i)) =
          (-t) * ((-1 / t) * Real.exp (-f x / t) * fderiv ℝ f x (b i) * fderiv ℝ w x (b i)) := by
        field_simp [htne]
      exact hmul_eq
    rw [h_lhs, integral_const_mul, hibp]
    ring
  have hsum_lhs :
      ∫ x, φ x * ⟪gradient f x, gradient w x⟫_ℝ ∂(volume : Measure E) =
        ∑ i, ∫ x, φ x * (fderiv ℝ f x (b i) * fderiv ℝ w x (b i)) ∂(volume : Measure E) := by
    have hpt : (fun x ↦ φ x * ⟪gradient f x, gradient w x⟫_ℝ) =
        fun x ↦ ∑ i, φ x * (fderiv ℝ f x (b i) * fderiv ℝ w x (b i)) := by
      ext x
      rw [← b.sum_inner_mul_inner (gradient f x) (gradient w x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_gradient_left, real_inner_comm, inner_gradient_left]
    rw [hpt, integral_finset_sum_fun]
    intro i _
    have hi_cs : HasCompactSupport (fun x ↦ fderiv ℝ w x (b i)) := hwcs.fderiv_apply ℝ (b i)
    have hi_cont : Continuous (fun x ↦ fderiv ℝ w x (b i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp hw_fderiv_cont
    have hf_cont : Continuous (fun x ↦ fderiv ℝ f x (b i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp (hf1.continuous_fderiv (by norm_num))
    exact (hφ_cont.mul (hf_cont.mul hi_cont)).integrable_of_hasCompactSupport
      (hi_cs.mul_left.mul_left)
  have hsum_rhs :
      ∫ x, φ x * Δ w x ∂(volume : Measure E) =
        ∑ i, ∫ x, φ x * fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i) ∂(volume : Measure E) := by
    have hpt : (fun x ↦ φ x * Δ w x) =
        fun x ↦ ∑ i, φ x * fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i) := by
      ext x
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hw_fderiv_diff x), Finset.mul_sum]
    rw [hpt, integral_finset_sum_fun]
    intro i _
    have hi_cs : HasCompactSupport (fun x ↦ fderiv ℝ w x (b i)) := hwcs.fderiv_apply ℝ (b i)
    have hcs2 : HasCompactSupport (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i)) :=
      hi_cs.fderiv_apply ℝ (b i)
    have hi2_cont : Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i)) := by
      have heq : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ w y (b i)) x (b i)) =
          fun x ↦ fderiv ℝ (fderiv ℝ w) x (b i) (b i) := by
        ext x
        rw [fderiv_clm_apply (hw_fderiv_diff x) (differentiableAt_const (b i))]
        simp
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).continuous.comp hw_fderiv2_cont)
    exact (hφ_cont.mul hi2_cont).integrable_of_hasCompactSupport hcs2.mul_left
  have hvol :
      ∫ x, φ x * ⟪gradient f x, gradient w x⟫_ℝ ∂(volume : Measure E) =
        t * ∫ x, φ x * Δ w x ∂(volume : Measure E) := by
    rw [hsum_lhs, hsum_rhs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hcoord i
  rw [gibbsMeasure_def, integral_tilted, integral_tilted]
  have h1 : (∫ x, (φ x / Z) • ⟪gradient f x, gradient w x⟫_ℝ ∂(volume : Measure E)) =
      Z⁻¹ * ∫ x, φ x * ⟪gradient f x, gradient w x⟫_ℝ ∂(volume : Measure E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  have h2 : (∫ x, (φ x / Z) • Δ w x ∂(volume : Measure E)) =
      Z⁻¹ * ∫ x, φ x * Δ w x ∂(volume : Measure E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  rw [h1, h2, hvol]
  ring

/-- Negative-log-density divergence identity (`Remark~\ref{rem:negative_log-density_notation}`,
`main.tex:520–532`): for $e^{-g} \propto u^2 e^{-f/t}$,
$\int \langle \nabla f, \nabla(u^2 e^{-f/t})\rangle\,dx = -\int (\Delta f) u^2 e^{-f/t}\,dx$. -/
theorem integral_inner_gradient_mul_sq_exp_neg_div {f : E → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ}
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hucs : HasCompactSupport u) :
    ∫ x, ⟪gradient f x, gradient (fun y ↦ u y ^ 2 * Real.exp (-f y / t)) x⟫_ℝ
        ∂(volume : Measure E) =
      -∫ x, Δ f x * (u x ^ 2 * Real.exp (-f x / t)) ∂(volume : Measure E) := by
  set ψ : E → ℝ := fun y ↦ u y ^ 2 * Real.exp (-f y / t)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hψ_contDiff : ContDiff ℝ 2 ψ :=
    (hu2.pow 2).mul (Real.contDiff_exp.comp (hf.neg.div_const t))
  have hψ1 : ContDiff ℝ 1 ψ := hψ_contDiff.of_le (by norm_num)
  have hucs_sq : HasCompactSupport (fun y ↦ u y ^ 2) := by
    refine hucs.mono fun x hx ↦ ?_
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro hu0
    exact hx (by simp [hu0])
  have hψ_cs : HasCompactSupport ψ := by
    refine hucs_sq.mono fun x hx ↦ ?_
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro hu20
    exact hx (by simp [ψ, hu20])
  have hf_fderiv_cont : Continuous (fderiv ℝ f) := hf1.continuous_fderiv (by norm_num)
  have hf_fderiv1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hf_fderiv2_cont : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    hf_fderiv1.continuous_fderiv (by norm_num)
  have hf_fderiv_diff : Differentiable ℝ (fderiv ℝ f) := hf_fderiv1.differentiable (by norm_num)
  let b := stdOrthonormalBasis ℝ E
  have hcoord : ∀ i,
      ∫ x, fderiv ℝ f x (b i) * fderiv ℝ ψ x (b i) ∂(volume : Measure E) =
        -∫ x, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) * ψ x ∂(volume : Measure E) := by
    intro i
    have hi_cont : Continuous (fun x ↦ fderiv ℝ f x (b i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp hf_fderiv_cont
    have hi_diff : Differentiable ℝ (fun x ↦ fderiv ℝ f x (b i)) := fun x ↦
      (hf_fderiv_diff x).clm_apply (differentiableAt_const (b i))
    have hi2_cont : Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) := by
      have heq : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) =
          fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
        ext x
        rw [fderiv_clm_apply (hf_fderiv_diff x) (differentiableAt_const (b i))]
        simp
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).continuous.comp hf_fderiv2_cont)
    have hψ_diff : Differentiable ℝ ψ := hψ1.differentiable (by norm_num)
    have h1 : Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) * ψ x)
        (volume : Measure E) :=
      (hi2_cont.mul hψ1.continuous).integrable_of_hasCompactSupport hψ_cs.mul_left
    have h2 : Integrable (fun x ↦ fderiv ℝ f x (b i) * fderiv ℝ ψ x (b i))
        (volume : Measure E) := by
      have hcs2 : HasCompactSupport (fun x ↦ fderiv ℝ ψ x (b i)) := hψ_cs.fderiv_apply ℝ (b i)
      have hcont2 : Continuous (fun x ↦ fderiv ℝ ψ x (b i)) :=
        (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
          (hψ1.continuous_fderiv (by norm_num))
      exact (hi_cont.mul hcont2).integrable_of_hasCompactSupport hcs2.mul_left
    have h3 : Integrable (fun x ↦ fderiv ℝ f x (b i) * ψ x) (volume : Measure E) :=
      (hi_cont.mul hψ1.continuous).integrable_of_hasCompactSupport hψ_cs.mul_left
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ ↦ hi_diff x) (fun x _ ↦ hψ_diff x)
  have hsum_lhs :
      ∫ x, ⟪gradient f x, gradient ψ x⟫_ℝ ∂(volume : Measure E) =
        ∑ i, ∫ x, fderiv ℝ f x (b i) * fderiv ℝ ψ x (b i) ∂(volume : Measure E) := by
    have hpt : (fun x ↦ ⟪gradient f x, gradient ψ x⟫_ℝ) =
        fun x ↦ ∑ i, fderiv ℝ f x (b i) * fderiv ℝ ψ x (b i) := by
      ext x
      rw [← b.sum_inner_mul_inner (gradient f x) (gradient ψ x)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_gradient_left, real_inner_comm, inner_gradient_left]
    rw [hpt, integral_finset_sum_fun]
    intro i _
    have hcs2 : HasCompactSupport (fun x ↦ fderiv ℝ ψ x (b i)) := hψ_cs.fderiv_apply ℝ (b i)
    have hcont2 : Continuous (fun x ↦ fderiv ℝ ψ x (b i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp (hψ1.continuous_fderiv (by norm_num))
    have hi_cont : Continuous (fun x ↦ fderiv ℝ f x (b i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp hf_fderiv_cont
    exact (hi_cont.mul hcont2).integrable_of_hasCompactSupport hcs2.mul_left
  have hsum_rhs :
      ∫ x, Δ f x * ψ x ∂(volume : Measure E) =
        ∑ i, ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) * ψ x ∂(volume : Measure E) := by
    have hpt : (fun x ↦ Δ f x * ψ x) =
        fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i) * ψ x := by
      ext x
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hf_fderiv_diff x), Finset.sum_mul]
    rw [hpt, integral_finset_sum_fun]
    intro i _
    have hi2_cont : Continuous (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) := by
      have heq : (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) x (b i)) =
          fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
        ext x
        rw [fderiv_clm_apply (hf_fderiv_diff x) (differentiableAt_const (b i))]
        simp
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (b i)).continuous.comp hf_fderiv2_cont)
    exact (hi2_cont.mul hψ1.continuous).integrable_of_hasCompactSupport hψ_cs.mul_left
  rw [hsum_lhs, hsum_rhs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

/-- Gibbs integration-by-parts identity for `u ^ 2`:
$\int \langle \nabla f, \nabla(u^2)\rangle\,d\mu_t = \frac{1}{t}\int \|\nabla f\|^2 u^2\,d\mu_t -
\int (\Delta f) u^2\,d\mu_t$. -/
theorem integral_inner_gradient_mul_sq_gibbsMeasure {f : E → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ}
    (_ht : 0 < t) (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E))
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hucs : HasCompactSupport u) :
    ∫ x, ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ ∂(gibbsMeasure f t) =
      (1 / t) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) -
        ∫ x, Δ f x * u x ^ 2 ∂(gibbsMeasure f t) := by
  set φ : E → ℝ := fun x ↦ Real.exp (-f x / t)
  set Z : ℝ := ∫ y, φ y ∂(volume : Measure E)
  have hZpos : 0 < Z := gibbsPartition_pos hint
  have hZne : Z ≠ 0 := hZpos.ne'
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu2_sq : ContDiff ℝ 2 (fun y ↦ u y ^ 2) := hu2.pow 2
  have hucs_sq : HasCompactSupport (fun y ↦ u y ^ 2) := by
    refine hucs.mono fun x hx ↦ ?_
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro hu0
    exact hx (by simp [hu0])
  have hφ_cont : Continuous φ :=
    Real.continuous_exp.comp (hf1.continuous.neg.div_const t)
  have hprod_grad : ∀ x,
      gradient (fun y ↦ u y ^ 2 * φ y) x =
        φ x • gradient (fun y ↦ u y ^ 2) x +
          ((-1 / t) * u x ^ 2 * φ x) • gradient f x := by
    intro x
    apply ext_inner_right ℝ
    intro v
    have hd_u2 : DifferentiableAt ℝ (fun y ↦ u y ^ 2) x :=
      hu2_sq.differentiable (by norm_num) x
    have hd_φ : DifferentiableAt ℝ φ x :=
      DifferentiableAt.exp (differentiableAt_neg_div_const (hf1.differentiable (by norm_num)) t x)
    rw [inner_gradient_left, fderiv_fun_mul hd_u2 hd_φ,
      inner_add_left, inner_smul_left, inner_smul_left, inner_gradient_left, inner_gradient_left]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, conj_trivial]
    rw [fderiv_exp_neg_div_apply (hf1.differentiable (by norm_num)) x v]
    ring
  have hibp := integral_inner_gradient_mul_sq_exp_neg_div hf (t := t) hu hucs
  have hsplit :
      ∫ x, ⟪gradient f x, gradient (fun y ↦ u y ^ 2 * φ y) x⟫_ℝ ∂(volume : Measure E) =
        ∫ x, φ x * ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ ∂(volume : Measure E) -
          (1 / t) * ∫ x, φ x * (‖gradient f x‖ ^ 2 * u x ^ 2) ∂(volume : Measure E) := by
    have hpt : (fun x ↦ ⟪gradient f x, gradient (fun y ↦ u y ^ 2 * φ y) x⟫_ℝ) =
        fun x ↦ φ x * ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ -
          (1 / t) * (φ x * (‖gradient f x‖ ^ 2 * u x ^ 2)) := by
      ext x
      rw [hprod_grad x, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have hint1 : Integrable (fun x ↦ φ x * ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ)
        (volume : Measure E) := by
      have hcont1 : Continuous (fun x ↦ φ x * ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ) :=
        hφ_cont.mul ((hf.gradient_right (m := 1) (by norm_num)).continuous.inner
          (hu2_sq.gradient_right (m := 1) (by norm_num)).continuous)
      have hcs1 :
          HasCompactSupport (fun x ↦ φ x * ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ) := by
        refine (hucs_sq.gradient (𝕜 := ℝ)).mono fun x hx ↦ ?_
        simp only [Function.mem_support, ne_eq] at hx ⊢
        intro hgrad0
        exact hx (by simp [hgrad0])
      exact hcont1.integrable_of_hasCompactSupport hcs1
    have hint2 : Integrable (fun x ↦ (1 / t) * (φ x * (‖gradient f x‖ ^ 2 * u x ^ 2)))
        (volume : Measure E) := by
      have hcont2 : Continuous (fun x ↦ (1 / t) * (φ x * (‖gradient f x‖ ^ 2 * u x ^ 2))) :=
        continuous_const.mul (hφ_cont.mul
          (((hf.gradient_right (m := 1) (by norm_num)).continuous.norm.pow 2).mul
            hu2_sq.continuous))
      have hcs2 : HasCompactSupport
          (fun x ↦ (1 / t) * (φ x * (‖gradient f x‖ ^ 2 * u x ^ 2))) := by
        refine hucs_sq.mono fun x hx ↦ ?_
        simp only [Function.mem_support, ne_eq] at hx ⊢
        intro hu20
        exact hx (by simp [hu20])
      exact hcont2.integrable_of_hasCompactSupport hcs2
    rw [hpt, integral_sub hint1 hint2, integral_const_mul]
  have hvol :
      ∫ x, φ x * ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ ∂(volume : Measure E) =
        (1 / t) * ∫ x, φ x * (‖gradient f x‖ ^ 2 * u x ^ 2) ∂(volume : Measure E) -
          ∫ x, φ x * (Δ f x * u x ^ 2) ∂(volume : Measure E) := by
    have heq : ∫ x, Δ f x * (u x ^ 2 * φ x) ∂(volume : Measure E) =
        ∫ x, φ x * (Δ f x * u x ^ 2) ∂(volume : Measure E) := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      ring
    linarith [hibp, hsplit, heq]
  rw [gibbsMeasure_def, integral_tilted, integral_tilted, integral_tilted]
  have h1 : (∫ x, (φ x / Z) • ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ
        ∂(volume : Measure E)) =
      Z⁻¹ * ∫ x, φ x * ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ ∂(volume : Measure E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv]; ring
  have h2 : (∫ x, (φ x / Z) • (‖gradient f x‖ ^ 2 * u x ^ 2) ∂(volume : Measure E)) =
      Z⁻¹ * ∫ x, φ x * (‖gradient f x‖ ^ 2 * u x ^ 2) ∂(volume : Measure E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv]; ring
  have h3 : (∫ x, (φ x / Z) • (Δ f x * u x ^ 2) ∂(volume : Measure E)) =
      Z⁻¹ * ∫ x, φ x * (Δ f x * u x ^ 2) ∂(volume : Measure E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv]; ring
  rw [h1, h2, h3, hvol]
  ring

/-- Gibbs integration-by-parts identity for `u`:
$\int \langle \nabla f, \nabla u\rangle u\,d\mu_t = \frac{1}{2t}\int \|\nabla f\|^2 u^2\,d\mu_t -
\frac{1}{2}\int (\Delta f) u^2\,d\mu_t$. -/
theorem integral_inner_gradient_mul_gibbsMeasure {f : E → ℝ} (hf : ContDiff ℝ 2 f) {t : ℝ}
    (ht : 0 < t) (hint : Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E))
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hucs : HasCompactSupport u) :
    ∫ x, ⟪gradient f x, gradient u x⟫_ℝ * u x ∂(gibbsMeasure f t) =
      (1 / (2 * t)) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂(gibbsMeasure f t) -
        (1 / 2) * ∫ x, Δ f x * u x ^ 2 ∂(gibbsMeasure f t) := by
  have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hsq : ∫ x, ⟪gradient f x, gradient (fun y ↦ u y ^ 2) x⟫_ℝ ∂(gibbsMeasure f t) =
      2 * ∫ x, ⟪gradient f x, gradient u x⟫_ℝ * u x ∂(gibbsMeasure f t) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [gradient_sq_apply hu_diff x, inner_smul_right]
    ring
  have hmain := integral_inner_gradient_mul_sq_gibbsMeasure hf ht hint hu hucs
  have hhalf : 1 / (2 * t) = (1 / 2) * (1 / t) := by ring
  rw [hhalf]
  linarith

end GibbsIntegrationByParts

section RothausAndTightening

/-- Elementary pointwise Rothaus inequality: for every real `w`,
$(1 + w)^2 \log((1 + w)^2) \le 2w + 5w^2 + w^2 \log(1 + w^2)$. -/
theorem rothaus_pointwise_log_one_add_sq (w : ℝ) :
    (1 + w) ^ 2 * Real.log ((1 + w) ^ 2) ≤ 2 * w + 5 * w ^ 2 + w ^ 2 * Real.log (1 + w ^ 2) := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  by_cases hw1 : w = -1
  · subst hw1
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    norm_num
    linarith
  have hpos1 : 0 < (1 + w) ^ 2 := sq_pos_of_ne_zero (by intro h; exact hw1 (by linarith))
  have hpos2 : 0 < 1 + w ^ 2 := by positivity
  by_cases hhalf : w ≤ -1 / 2
  · have hsq_le : (1 + w) ^ 2 ≤ w ^ 2 := by nlinarith
    have hquad : 0 ≤ 2 * w + 5 * w ^ 2 := by nlinarith
    have hlog_nonneg : 0 ≤ Real.log (1 + w ^ 2) := Real.log_nonneg (by nlinarith)
    by_cases hge1 : 1 ≤ (1 + w) ^ 2
    · have hlog_le : Real.log ((1 + w) ^ 2) ≤ Real.log (1 + w ^ 2) :=
        Real.log_le_log hpos1 (by linarith)
      have hmul : (1 + w) ^ 2 * Real.log ((1 + w) ^ 2) ≤ w ^ 2 * Real.log (1 + w ^ 2) :=
        mul_le_mul hsq_le hlog_le (Real.log_nonneg hge1) (sq_nonneg w)
      linarith
    · push Not at hge1
      have hlog_neg : Real.log ((1 + w) ^ 2) ≤ 0 := Real.log_nonpos hpos1.le hge1.le
      have hmul_nonpos : (1 + w) ^ 2 * Real.log ((1 + w) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hlog_neg
      have hw2log : 0 ≤ w ^ 2 * Real.log (1 + w ^ 2) := mul_nonneg (sq_nonneg w) hlog_nonneg
      linarith
  · push Not at hhalf
    have h1w_pos : 0 < 1 + w := by linarith
    have h2w1_nonneg : 0 ≤ 2 * w + 1 := by linarith
    have hlog_sq : Real.log ((1 + w) ^ 2) = 2 * Real.log (1 + w) := by
      rw [sq, Real.log_mul h1w_pos.ne' h1w_pos.ne']
      ring
    have hsplit : (1 + w) ^ 2 * Real.log ((1 + w) ^ 2) =
        w ^ 2 * Real.log ((1 + w) ^ 2) + 2 * (2 * w + 1) * Real.log (1 + w) := by
      rw [hlog_sq]; ring
    have hratio_pos : 0 < (1 + w) ^ 2 / (1 + w ^ 2) := div_pos hpos1 hpos2
    have hratio_le2 : (1 + w) ^ 2 / (1 + w ^ 2) ≤ 2 := by
      rw [div_le_iff₀ hpos2]
      nlinarith [sq_nonneg (w - 1)]
    have hlog2_le_one : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hterm1 : w ^ 2 * Real.log ((1 + w) ^ 2) ≤ w ^ 2 * Real.log (1 + w ^ 2) + w ^ 2 := by
      have hdiff : Real.log ((1 + w) ^ 2) - Real.log (1 + w ^ 2) ≤ 1 := by
        rw [← Real.log_div hpos1.ne' hpos2.ne']
        exact (Real.log_le_log hratio_pos hratio_le2).trans hlog2_le_one
      nlinarith [sq_nonneg w]
    have hterm2 : 2 * (2 * w + 1) * Real.log (1 + w) ≤ 2 * w + 4 * w ^ 2 := by
      have hlog1w : Real.log (1 + w) ≤ w := by
        linarith [Real.log_le_sub_one_of_pos h1w_pos]
      nlinarith
    linarith

/-- Normalized Rothaus entropy bound for a mean-zero perturbation `w`:
$\mathrm{Ent}_\mu((1 + w)^2) \le \mathrm{Ent}_\mu(w^2) + 5 \int w^2\,d\mu$. -/
theorem entropy_one_add_sq_le {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {w : E → ℝ} (hw1 : Integrable w μ) (hw0 : ∫ x, w x ∂μ = 0)
    (hw2 : Integrable (fun x ↦ w x ^ 2) μ)
    (hw2log : Integrable (fun x ↦ w x ^ 2 * Real.log (w x ^ 2)) μ)
    (hu2log : Integrable (fun x ↦ (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2)) μ) :
    μ.entropy (fun x ↦ (1 + w x) ^ 2) ≤ μ.entropy (fun x ↦ w x ^ 2) + 5 * ∫ x, w x ^ 2 ∂μ := by
  set W : ℝ := ∫ x, w x ^ 2 ∂μ
  have hW_nonneg : 0 ≤ W := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hW_nonneg with hW0 | hWpos
  · have hae : (fun x ↦ w x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hw2).mp hW0.symm
    have hw_ae : w =ᵐ[μ] 0 := hae.mono fun x hx ↦ sq_eq_zero_iff.mp hx
    have h1w_ae : (fun x ↦ (1 + w x) ^ 2) =ᵐ[μ] fun _ ↦ 1 :=
      hw_ae.mono fun x hx ↦ by dsimp only; rw [hx]; norm_num
    have hae0 : (fun x ↦ w x ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) := hae
    rw [Measure.entropy_congr_ae h1w_ae, Measure.entropy_const,
      Measure.entropy_congr_ae hae0, Measure.entropy_zero, ← hW0]
    norm_num
  · have h1W_pos : 0 < 1 + W := by linarith
    set c : ℝ := (1 + W) / W
    have hc_pos : 0 < c := div_pos h1W_pos hWpos
    have hint_1w2 : ∫ x, (1 + w x) ^ 2 ∂μ = 1 + W := by
      have hexp : (fun x ↦ (1 + w x) ^ 2) = fun x ↦ (1 : ℝ) + (2 * w x + w x ^ 2) := by
        ext x; ring
      rw [hexp, integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ 2 * w x + w x ^ 2)
          (integrable_const (1 : ℝ)) ((hw1.const_mul 2).add hw2),
        integral_add (f := fun x ↦ 2 * w x) (g := fun x ↦ w x ^ 2) (hw1.const_mul 2) hw2,
        integral_const_mul, hw0]
      simp [W]
    have hpt_jensen : ∀ x,
        w x ^ 2 * Real.log (1 + w x ^ 2) ≤
          w x ^ 2 * Real.log (w x ^ 2) + w x ^ 2 * Real.log c +
            ((1 + w x ^ 2) * c⁻¹ - w x ^ 2) := by
      intro x
      by_cases hwx : w x = 0
      · rw [hwx]; norm_num; positivity
      · have hwx2 : 0 < w x ^ 2 := sq_pos_of_ne_zero hwx
        have h1wx2 : 0 < 1 + w x ^ 2 := by linarith
        have hq_pos : 0 < (1 + w x ^ 2) / (w x ^ 2 * c) :=
          div_pos h1wx2 (mul_pos hwx2 hc_pos)
        have hlog_ineq :
            Real.log (1 + w x ^ 2) - Real.log (w x ^ 2) - Real.log c ≤
              (1 + w x ^ 2) / (w x ^ 2 * c) - 1 := by
          have h1 : Real.log ((1 + w x ^ 2) / (w x ^ 2 * c)) =
              Real.log (1 + w x ^ 2) - Real.log (w x ^ 2) - Real.log c := by
            rw [Real.log_div h1wx2.ne' (mul_pos hwx2 hc_pos).ne',
              Real.log_mul hwx2.ne' hc_pos.ne']
            ring
          rw [← h1]
          exact Real.log_le_sub_one_of_pos hq_pos
        have hmul := mul_le_mul_of_nonneg_left hlog_ineq hwx2.le
        have hsimp : w x ^ 2 * ((1 + w x ^ 2) / (w x ^ 2 * c) - 1) =
            (1 + w x ^ 2) * c⁻¹ - w x ^ 2 := by
          field_simp [hwx2.ne', hc_pos.ne']
        linarith
    have hint_w2_log1 : Integrable (fun x ↦ w x ^ 2 * Real.log (1 + w x ^ 2)) μ := by
      have haes : AEStronglyMeasurable (fun x ↦ w x ^ 2 * Real.log (1 + w x ^ 2)) μ :=
        hw2.aestronglyMeasurable.mul
          (Real.measurable_log.comp_aemeasurable
            ((integrable_const (1 : ℝ)).add hw2).aemeasurable).aestronglyMeasurable
      have hdom : Integrable
          (fun x ↦ |w x ^ 2 * Real.log (w x ^ 2)| + (|Real.log c| + c⁻¹ + 1) * w x ^ 2 + c⁻¹)
          μ :=
        ((hw2log.norm.add (hw2.const_mul (|Real.log c| + c⁻¹ + 1))).add (integrable_const c⁻¹))
      refine hdom.mono' haes (.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith [sq_nonneg (w x)])))]
      have h1 := hpt_jensen x
      have h2 : w x ^ 2 * Real.log (w x ^ 2) ≤ |w x ^ 2 * Real.log (w x ^ 2)| := le_abs_self _
      have h3 : w x ^ 2 * Real.log c ≤ |Real.log c| * w x ^ 2 := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      have h4 : (1 + w x ^ 2) * c⁻¹ - w x ^ 2 ≤ (c⁻¹ + 1) * w x ^ 2 + c⁻¹ := by
        nlinarith [inv_nonneg.mpr hc_pos.le, sq_nonneg (w x)]
      linarith
    have hint_jensen :
        ∫ x, w x ^ 2 * Real.log (1 + w x ^ 2) ∂μ ≤
          (∫ x, w x ^ 2 * Real.log (w x ^ 2) ∂μ) + W * Real.log c := by
      have hA : Integrable (fun x ↦ w x ^ 2 * Real.log (w x ^ 2) + w x ^ 2 * Real.log c) μ :=
        hw2log.add (hw2.mul_const _)
      have hB : Integrable (fun x ↦ (1 + w x ^ 2) * c⁻¹ - w x ^ 2) μ :=
        (((integrable_const (1 : ℝ)).add hw2).mul_const _).sub hw2
      have hle := integral_mono hint_w2_log1 (hA.add hB) hpt_jensen
      dsimp only [Pi.add_apply] at hle
      rw [integral_add hA hB,
        integral_add hw2log (hw2.mul_const (Real.log c)),
        integral_sub (f := fun x ↦ (1 + w x ^ 2) * c⁻¹) (g := fun x ↦ w x ^ 2)
          (((integrable_const (1 : ℝ)).add hw2).mul_const c⁻¹) hw2,
        integral_mul_const, integral_mul_const,
        integral_add (integrable_const (1 : ℝ)) hw2] at hle
      simp only [integral_const, probReal_univ, one_smul] at hle
      have hc_cancel : (1 + W) * c⁻¹ - W = 0 := by
        dsimp [c]; field_simp [hWpos.ne', h1W_pos.ne']; ring
      linarith
    have hint_pt :
        ∫ x, (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2) ∂μ ≤
          5 * W + ∫ x, w x ^ 2 * Real.log (1 + w x ^ 2) ∂μ := by
      have hA2 : Integrable (fun x ↦ 2 * w x + 5 * w x ^ 2) μ :=
        (hw1.const_mul 2).add (hw2.const_mul 5)
      have hle2 := integral_mono hu2log (hA2.add hint_w2_log1)
        (fun x ↦ rothaus_pointwise_log_one_add_sq (w x))
      dsimp only [Pi.add_apply] at hle2
      rw [integral_add hA2 hint_w2_log1,
        integral_add (hw1.const_mul 2) (hw2.const_mul 5),
        integral_const_mul, integral_const_mul, hw0] at hle2
      linarith
    have hlogc_eq : W * Real.log c = W * Real.log (1 + W) - W * Real.log W := by
      dsimp [c]
      rw [Real.log_div h1W_pos.ne' hWpos.ne']
      ring
    have hlog1W_nonneg : 0 ≤ Real.log (1 + W) := Real.log_nonneg (by linarith)
    rw [Measure.entropy_def, Measure.entropy_def, hint_1w2]
    change ∫ x, (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2) ∂μ - (1 + W) * Real.log (1 + W) ≤
      ∫ x, w x ^ 2 * Real.log (w x ^ 2) ∂μ - W * Real.log W + 5 * W
    linarith

/-- Rothaus entropy perturbation bound for any constant shift `m` and centered fluctuation `v`:
$\mathrm{Ent}_\mu((m + v)^2) \le \mathrm{Ent}_\mu(v^2) + 5 \int v^2\,d\mu$. -/
theorem entropy_add_const_sq_le_rothaus {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] (m : ℝ) {v : E → ℝ} (hv1 : Integrable v μ) (hv0 : ∫ x, v x ∂μ = 0)
    (hv2 : Integrable (fun x ↦ v x ^ 2) μ)
    (hv2log : Integrable (fun x ↦ v x ^ 2 * Real.log (v x ^ 2)) μ)
    (hmv2log : Integrable (fun x ↦ (m + v x) ^ 2 * Real.log ((m + v x) ^ 2)) μ) :
    μ.entropy (fun x ↦ (m + v x) ^ 2) ≤ μ.entropy (fun x ↦ v x ^ 2) + 5 * ∫ x, v x ^ 2 ∂μ := by
  by_cases hm : m = 0
  · subst hm
    have h0 : 0 ≤ 5 * ∫ x, v x ^ 2 ∂μ :=
      mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)
    simp only [zero_add]
    linarith
  · set w : E → ℝ := fun x ↦ v x / m
    have hm2_pos : 0 < m ^ 2 := sq_pos_of_ne_zero hm
    have hw1 : Integrable w μ := hv1.div_const m
    have hw0 : ∫ x, w x ∂μ = 0 := by
      dsimp [w]; rw [integral_div, hv0, zero_div]
    have hw2_eq : (fun x ↦ w x ^ 2) = fun x ↦ (m ^ 2)⁻¹ * v x ^ 2 := by
      ext x; dsimp [w]; ring
    have hw2 : Integrable (fun x ↦ w x ^ 2) μ := by
      rw [hw2_eq]; exact hv2.const_mul _
    have hw2log_eq : (fun x ↦ w x ^ 2 * Real.log (w x ^ 2)) =
        fun x ↦ (m ^ 2)⁻¹ * (v x ^ 2 * Real.log (v x ^ 2)) +
          ((m ^ 2)⁻¹ * Real.log ((m ^ 2)⁻¹)) * v x ^ 2 := by
      ext x
      by_cases hvx : v x = 0
      · simp [w, hvx]
      · have hvx2 : 0 < v x ^ 2 := sq_pos_of_ne_zero hvx
        rw [congr_fun hw2_eq x, Real.log_mul (inv_ne_zero hm2_pos.ne') hvx2.ne']
        ring
    have hw2log : Integrable (fun x ↦ w x ^ 2 * Real.log (w x ^ 2)) μ := by
      rw [hw2log_eq]
      exact (hv2log.const_mul _).add (hv2.const_mul _)
    have h1w2_eq : (fun x ↦ (1 + w x) ^ 2) = fun x ↦ (m ^ 2)⁻¹ * (m + v x) ^ 2 := by
      ext x; dsimp [w]; field_simp [hm]
    have hmv2 : Integrable (fun x ↦ (m + v x) ^ 2) μ := by
      have hexp : (fun x ↦ (m + v x) ^ 2) = fun x ↦ m ^ 2 + (2 * m * v x + v x ^ 2) := by
        ext x; ring
      rw [hexp]
      exact (integrable_const (m ^ 2)).add ((hv1.const_mul (2 * m)).add hv2)
    have hu2log_eq : (fun x ↦ (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2)) =
        fun x ↦ (m ^ 2)⁻¹ * ((m + v x) ^ 2 * Real.log ((m + v x) ^ 2)) +
          ((m ^ 2)⁻¹ * Real.log ((m ^ 2)⁻¹)) * (m + v x) ^ 2 := by
      ext x
      by_cases hmvx : m + v x = 0
      · have h1wx : 1 + w x = 0 := by
          dsimp [w]; field_simp [hm]; linarith
        simp [hmvx, h1wx]
      · have hmvx2 : 0 < (m + v x) ^ 2 := sq_pos_of_ne_zero hmvx
        rw [congr_fun h1w2_eq x, Real.log_mul (inv_ne_zero hm2_pos.ne') hmvx2.ne']
        ring
    have hu2log : Integrable (fun x ↦ (1 + w x) ^ 2 * Real.log ((1 + w x) ^ 2)) μ := by
      rw [hu2log_eq]
      exact (hmv2log.const_mul _).add (hmv2.const_mul _)
    have hroth := entropy_one_add_sq_le hw1 hw0 hw2 hw2log hu2log
    rw [h1w2_eq, hw2_eq,
      Measure.entropy_const_mul (inv_nonneg.mpr hm2_pos.le) hmv2 hmv2log,
      Measure.entropy_const_mul (inv_nonneg.mpr hm2_pos.le) hv2 hv2log,
      integral_const_mul] at hroth
    have hmul := mul_le_mul_of_nonneg_left hroth hm2_pos.le
    have hcancel : ∀ a : ℝ, m ^ 2 * ((m ^ 2)⁻¹ * a) = a := fun a ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ hm2_pos.ne', one_mul]
    rw [hcancel, mul_add, hcancel] at hmul
    have h5 : m ^ 2 * (5 * ((m ^ 2)⁻¹ * ∫ x, v x ^ 2 ∂μ)) = 5 * ∫ x, v x ^ 2 ∂μ := by
      calc m ^ 2 * (5 * ((m ^ 2)⁻¹ * ∫ x, v x ^ 2 ∂μ))
          = 5 * (m ^ 2 * ((m ^ 2)⁻¹ * ∫ x, v x ^ 2 ∂μ)) := by ring
        _ = 5 * ∫ x, v x ^ 2 ∂μ := by rw [hcancel]
    linarith

private lemma integrable_sub_const_sq_mul_log {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {u : E → ℝ} (hu1 : Integrable u μ)
    (hu2 : Integrable (fun x ↦ u x ^ 2) μ)
    (hu2log : Integrable (fun x ↦ u x ^ 2 * Real.log (u x ^ 2)) μ) (m : ℝ) :
    Integrable (fun x ↦ (u x - m) ^ 2 * Real.log ((u x - m) ^ 2)) μ := by
  have hv2 : Integrable (fun x ↦ (u x - m) ^ 2) μ := by
    have hexp : (fun x ↦ (u x - m) ^ 2) = fun x ↦ u x ^ 2 + (-2 * m * u x + m ^ 2) := by
      ext x; ring
    rw [hexp]
    exact hu2.add ((hu1.const_mul (-2 * m)).add (integrable_const (m ^ 2)))
  have haes : AEStronglyMeasurable (fun x ↦ (u x - m) ^ 2 * Real.log ((u x - m) ^ 2)) μ :=
    hv2.aestronglyMeasurable.mul
      (Real.measurable_log.comp_aemeasurable hv2.aemeasurable).aestronglyMeasurable
  set B : ℝ := 2 + 2 * m ^ 2
  have hB_ge2 : 2 ≤ B := by dsimp [B]; nlinarith [sq_nonneg m]
  have hlogB_pos : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hB_logB_nonneg : 0 ≤ B * Real.log B := mul_nonneg (by linarith) hlogB_pos
  have hdom : Integrable
      (fun x ↦ B * |u x ^ 2 * Real.log (u x ^ 2)| + (B * Real.log B) * u x ^ 2 +
        (B * Real.log B + 1)) μ :=
    ((hu2log.norm.const_mul B).add (hu2.const_mul (B * Real.log B))).add (integrable_const _)
  refine hdom.mono' haes (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  set t : ℝ := (u x - m) ^ 2
  have ht_nonneg : 0 ≤ t := sq_nonneg _
  have hlow : -1 ≤ t * Real.log t := by
    rcases eq_or_lt_of_le ht_nonneg with ht0 | htpos
    · rw [← ht0]; norm_num
    · have h1 : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)
      rw [Real.log_inv] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 htpos.le
      rw [mul_sub, mul_inv_cancel₀ htpos.ne', mul_one] at h2
      linarith
  have hhigh : t * Real.log t ≤
      B * |u x ^ 2 * Real.log (u x ^ 2)| + (B * Real.log B) * u x ^ 2 + B * Real.log B := by
    by_cases ht1 : t ≤ 1
    · have hnonpos : t * Real.log t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht_nonneg (Real.log_nonpos ht_nonneg ht1)
      have h1 : 0 ≤ B * |u x ^ 2 * Real.log (u x ^ 2)| :=
        mul_nonneg (by linarith) (abs_nonneg _)
      have h2 : 0 ≤ (B * Real.log B) * u x ^ 2 :=
        mul_nonneg hB_logB_nonneg (sq_nonneg _)
      linarith
    · push Not at ht1
      have ht_le : t ≤ 2 * u x ^ 2 + 2 * m ^ 2 := by
        dsimp [t]; nlinarith [sq_nonneg (u x + m)]
      by_cases hu1_le : u x ^ 2 ≤ 1
      · have ht_le_B : t ≤ B := by dsimp [B]; linarith
        have hlog_le : Real.log t ≤ Real.log B := Real.log_le_log (by linarith) ht_le_B
        have hmul : t * Real.log t ≤ B * Real.log B :=
          mul_le_mul ht_le_B hlog_le (Real.log_nonneg ht1.le) (by linarith)
        have h1 : 0 ≤ B * |u x ^ 2 * Real.log (u x ^ 2)| :=
          mul_nonneg (by linarith) (abs_nonneg _)
        have h2 : 0 ≤ (B * Real.log B) * u x ^ 2 :=
          mul_nonneg hB_logB_nonneg (sq_nonneg _)
        linarith
      · push Not at hu1_le
        have ht_le_Bu2 : t ≤ B * u x ^ 2 := by
          dsimp [B]; nlinarith [sq_nonneg m]
        have hlog_le : Real.log t ≤ Real.log B + Real.log (u x ^ 2) := by
          rw [← Real.log_mul (by linarith) (by linarith)]
          exact Real.log_le_log (by linarith) ht_le_Bu2
        have hlog_u2_nonneg : 0 ≤ Real.log (u x ^ 2) := Real.log_nonneg hu1_le.le
        have hmul : t * Real.log t ≤ (B * u x ^ 2) * (Real.log B + Real.log (u x ^ 2)) :=
          mul_le_mul ht_le_Bu2 hlog_le (Real.log_nonneg ht1.le)
            (mul_nonneg (by linarith) (sq_nonneg _))
        have hexp : (B * u x ^ 2) * (Real.log B + Real.log (u x ^ 2)) =
            B * (u x ^ 2 * Real.log (u x ^ 2)) + (B * Real.log B) * u x ^ 2 := by ring
        have habs : B * (u x ^ 2 * Real.log (u x ^ 2)) ≤ B * |u x ^ 2 * Real.log (u x ^ 2)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
        linarith
  rw [abs_le]
  constructor
  · have h1 : 0 ≤ B * |u x ^ 2 * Real.log (u x ^ 2)| :=
      mul_nonneg (by linarith) (abs_nonneg _)
    have h2 : 0 ≤ (B * Real.log B) * u x ^ 2 :=
      mul_nonneg hB_logB_nonneg (sq_nonneg _)
    linarith
  · linarith

private theorem logSobolevInequality_rothaus_of_defective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {C D CP : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hCP : 0 ≤ CP)
    (hdlsi : DefectiveLogSobolevInequality μ C D) (hpoinc : Measure.PoincareInequality μ CP) :
    μ.LogSobolevInequality (C + (D / 2 + 5 / 2) * CP) := by
  rw [Measure.LogSobolevInequality_def]
  intro u hu hdu hu2 hu2log
  set L : ℝ := C + (D / 2 + 5 / 2) * CP
  have hL : 0 ≤ L := by dsimp [L]; positivity
  set N : ℝ := ∫ x, u x ^ 2 ∂μ
  have hN_nonneg : 0 ≤ N := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hN_nonneg with hN0 | hNpos
  · have hae : (fun x ↦ u x ^ 2) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hu2).mp hN0.symm
    rw [Measure.entropy_congr_ae hae, Measure.entropy_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hL) (integral_nonneg fun _ ↦ sq_nonneg _)
  · suffices hunit : ∀ w : E → ℝ, ContDiff ℝ ∞ w → MemLp (fun x ↦ ‖fderiv ℝ w x‖) 2 μ →
        Integrable (fun x ↦ w x ^ 2) μ → Integrable (fun x ↦ w x ^ 2 * Real.log (w x ^ 2)) μ →
        ∫ x, w x ^ 2 ∂μ = 1 →
        μ.entropy (fun x ↦ w x ^ 2) ≤ 2 * L * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ by
      set c : ℝ := (Real.sqrt N)⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hNpos)
      have hc2 : c ^ 2 = N⁻¹ := by
        dsimp [c]; rw [inv_pow, Real.sq_sqrt hNpos.le]
      set u₁ : E → ℝ := fun x ↦ c * u x
      have hu₁ : ContDiff ℝ ∞ u₁ := contDiff_const.mul hu
      have hfd_u₁ : ∀ x, fderiv ℝ u₁ x = c • fderiv ℝ u x := fun x ↦
        fderiv_const_mul (hu.differentiable (by norm_num) x) c
      have hdu₁ : MemLp (fun x ↦ ‖fderiv ℝ u₁ x‖) 2 μ := by
        have heq : (fun x ↦ ‖fderiv ℝ u₁ x‖) = fun x ↦ c * ‖fderiv ℝ u x‖ := by
          ext x; rw [hfd_u₁ x, norm_smul, Real.norm_of_nonneg hc_pos.le]
        rw [heq]; exact hdu.const_mul c
      have hu₁2_eq : (fun x ↦ u₁ x ^ 2) = fun x ↦ c ^ 2 * u x ^ 2 := by
        ext x; dsimp [u₁]; ring
      have hu₁2 : Integrable (fun x ↦ u₁ x ^ 2) μ := by
        rw [hu₁2_eq]; exact hu2.const_mul _
      have hu₁2_int : ∫ x, u₁ x ^ 2 ∂μ = 1 := by
        rw [hu₁2_eq, integral_const_mul, hc2, inv_mul_cancel₀ hNpos.ne']
      have hu₁2log_eq : (fun x ↦ u₁ x ^ 2 * Real.log (u₁ x ^ 2)) =
          fun x ↦ c ^ 2 * (u x ^ 2 * Real.log (u x ^ 2)) +
            (c ^ 2 * Real.log (c ^ 2)) * u x ^ 2 := by
        ext x
        by_cases hux : u x = 0
        · simp [u₁, hux]
        · have hux2 : 0 < u x ^ 2 := sq_pos_of_ne_zero hux
          rw [congr_fun hu₁2_eq x, Real.log_mul (sq_pos_of_ne_zero hc_pos.ne').ne' hux2.ne']
          ring
      have hu₁2log : Integrable (fun x ↦ u₁ x ^ 2 * Real.log (u₁ x ^ 2)) μ := by
        rw [hu₁2log_eq]; exact (hu2log.const_mul _).add (hu2.const_mul _)
      have hstep := hunit u₁ hu₁ hdu₁ hu₁2 hu₁2log hu₁2_int
      rw [hu₁2_eq, Measure.entropy_const_mul (sq_nonneg c) hu2 hu2log] at hstep
      have hgrad_int : ∫ x, ‖fderiv ℝ u₁ x‖ ^ 2 ∂μ =
          c ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
        have heq : (fun x ↦ ‖fderiv ℝ u₁ x‖ ^ 2) = fun x ↦ c ^ 2 * ‖fderiv ℝ u x‖ ^ 2 := by
          ext x; rw [hfd_u₁ x, norm_smul, Real.norm_of_nonneg hc_pos.le]; ring
        rw [heq, integral_const_mul]
      rw [hgrad_int] at hstep
      have hmul := mul_le_mul_of_nonneg_left hstep hNpos.le
      have hcancel : ∀ a : ℝ, N * (c ^ 2 * a) = a := fun a ↦ by
        rw [← mul_assoc, hc2, mul_inv_cancel₀ hNpos.ne', one_mul]
      rw [hcancel] at hmul
      calc μ.entropy (fun x ↦ u x ^ 2)
          ≤ N * (2 * L * (c ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ)) := hmul
        _ = 2 * L * (N * (c ^ 2 * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ)) := by ring
        _ = 2 * L * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by rw [hcancel]
    intro w hw hdw hw2 hw2log _hw_norm
    have hw_memLp : MemLp w 2 μ :=
      (memLp_two_iff_integrable_sq hw.continuous.aestronglyMeasurable).mpr hw2
    have hw_int : Integrable w μ := hw_memLp.integrable one_le_two
    set m : ℝ := ∫ x, w x ∂μ
    set v : E → ℝ := fun x ↦ w x - m
    have hv : ContDiff ℝ ∞ v := hw.sub contDiff_const
    have hfd_v : ∀ x, fderiv ℝ v x = fderiv ℝ w x := fun _ ↦ fderiv_sub_const m
    have hdv : MemLp (fun x ↦ ‖fderiv ℝ v x‖) 2 μ := by
      have heq : (fun x ↦ ‖fderiv ℝ v x‖) = fun x ↦ ‖fderiv ℝ w x‖ := by
        ext x; rw [hfd_v x]
      rw [heq]; exact hdw
    have hv_int : Integrable v μ := hw_int.sub (integrable_const m)
    have hv_mean : ∫ x, v x ∂μ = 0 := by
      dsimp [v]
      rw [integral_sub hw_int (integrable_const m)]
      simp [m]
    have hv2_eq : (fun x ↦ v x ^ 2) = fun x ↦ w x ^ 2 + (-2 * m * w x + m ^ 2) := by
      ext x; dsimp [v]; ring
    have hv2 : Integrable (fun x ↦ v x ^ 2) μ := by
      rw [hv2_eq]
      exact hw2.add ((hw_int.const_mul (-2 * m)).add (integrable_const (m ^ 2)))
    have hv2log : Integrable (fun x ↦ v x ^ 2 * Real.log (v x ^ 2)) μ :=
      integrable_sub_const_sq_mul_log hw_int hw2 hw2log m
    have hmv_eq : ∀ x, m + v x = w x := fun x ↦ by dsimp [v]; ring
    have hmv2log : Integrable (fun x ↦ (m + v x) ^ 2 * Real.log ((m + v x) ^ 2)) μ := by
      simp_rw [hmv_eq]; exact hw2log
    have hroth := entropy_add_const_sq_le_rothaus m hv_int hv_mean hv2 hv2log hmv2log
    simp_rw [hmv_eq] at hroth
    have hdlsi_v := hdlsi v hv hdv hv2 hv2log
    have hv_grad : ∫ x, ‖fderiv ℝ v x‖ ^ 2 ∂μ = ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [hfd_v x]
    rw [hv_grad] at hdlsi_v
    have hvar_eq : variance w μ = ∫ x, v x ^ 2 ∂μ := by
      rw [variance_eq_sub hw_memLp, hv2_eq,
        integral_add (f := fun x ↦ w x ^ 2) (g := fun x ↦ -2 * m * w x + m ^ 2)
          hw2 ((hw_int.const_mul (-2 * m)).add (integrable_const (m ^ 2))),
        integral_add (f := fun x ↦ -2 * m * w x) (g := fun _ ↦ m ^ 2)
          (hw_int.const_mul (-2 * m)) (integrable_const (m ^ 2)),
        integral_const_mul]
      simp only [Pi.pow_apply, integral_const, probReal_univ, one_smul]
      dsimp [m]
      ring
    have hpoinc_w := hpoinc.apply w hw hw_memLp hdw
    rw [hvar_eq] at hpoinc_w
    have hD5_nonneg : 0 ≤ D + 5 := by linarith
    have hpoinc_term :
        (D + 5) * ∫ x, v x ^ 2 ∂μ ≤ (D + 5) * (CP * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_left hpoinc_w hD5_nonneg
    have hstep1 :
        (μ.entropy fun x ↦ v x ^ 2) + 5 * ∫ x, v x ^ 2 ∂μ ≤
          (2 * C * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ + D * ∫ x, v x ^ 2 ∂μ) +
            5 * ∫ x, v x ^ 2 ∂μ := by
      linarith
    calc μ.entropy (fun x ↦ w x ^ 2)
        ≤ μ.entropy (fun x ↦ v x ^ 2) + 5 * ∫ x, v x ^ 2 ∂μ := hroth
      _ ≤ (2 * C * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ + D * ∫ x, v x ^ 2 ∂μ) +
            5 * ∫ x, v x ^ 2 ∂μ := hstep1
      _ = 2 * C * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ + (D + 5) * ∫ x, v x ^ 2 ∂μ := by ring
      _ ≤ 2 * C * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ +
            (D + 5) * (CP * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ) := by linarith
      _ = 2 * L * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by dsimp [L]; ring

/-- Classical Rothaus tightening for a `(C, D)`-defective log-Sobolev inequality:
$\cls(\mu) \le C + \bigl(\frac{D}{2} + \frac{5}{2}\bigr) \cp(\mu)$. -/
theorem logSobolevConstant_le_rothaus_of_defectiveLogSobolevInequality {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdlsi : DefectiveLogSobolevInequality μ C D) (hpoinc : Measure.poincareConstant μ ≠ ⊤) :
    Measure.logSobolevConstant μ ≤
      ENNReal.ofReal C + ENNReal.ofReal (D / 2 + 5 / 2) * Measure.poincareConstant μ := by
  lift Measure.poincareConstant μ to ℝ≥0 using hpoinc with CP hCP
  have hpoinc_ineq : Measure.PoincareInequality μ CP :=
    Measure.poincareConstant_le_iff.mp hCP.symm.le
  have hlsi := logSobolevInequality_rothaus_of_defective hC hD CP.coe_nonneg hdlsi hpoinc_ineq
  let L : ℝ≥0 := ⟨C + (D / 2 + 5 / 2) * CP, by positivity⟩
  have hlsi_nn : μ.LogSobolevInequality L := hlsi
  calc Measure.logSobolevConstant μ
      ≤ (L : ℝ≥0∞) := hlsi_nn.logSobolevConstant_le
    _ = ENNReal.ofReal (L : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ = ENNReal.ofReal C + ENNReal.ofReal (D / 2 + 5 / 2) * (CP : ℝ≥0∞) := by
        change ENNReal.ofReal (C + (D / 2 + 5 / 2) * CP) = _
        rw [ENNReal.ofReal_add hC (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]

/-- When `D = 0`, a `(C, 0)`-defective log-Sobolev inequality directly bounds
`Measure.logSobolevConstant μ ≤ ENNReal.ofReal C`. -/
theorem logSobolevConstant_le_of_defectiveLogSobolevInequality_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {μ : Measure E}
    {C : ℝ} (hC : 0 ≤ C) (hdlsi : DefectiveLogSobolevInequality μ C 0) :
    Measure.logSobolevConstant μ ≤ ENNReal.ofReal C := by
  have hlsi : μ.LogSobolevInequality C := (defectiveLogSobolevInequality_zero_right μ C).mp hdlsi
  let C' : ℝ≥0 := ⟨C, hC⟩
  have hlsi' : μ.LogSobolevInequality C' := hlsi
  exact hlsi'.logSobolevConstant_le.trans_eq ENNReal.ofReal_coe_nnreal.symm

/-- Linear-in-defect tightening for a `(C, D)`-defective log-Sobolev inequality when
$5 e^{-4} \le D$: $\cls(\mu) \le C + \frac{1 + e^4}{2} D\,\cp(\mu)$. -/
theorem logSobolevConstant_le_of_defectiveLogSobolevInequality {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C D : ℝ} (hC : 0 ≤ C) (hD : 5 / Real.exp 4 ≤ D)
    (hdlsi : DefectiveLogSobolevInequality μ C D) (hpoinc : Measure.poincareConstant μ ≠ ⊤) :
    Measure.logSobolevConstant μ ≤
      ENNReal.ofReal C +
        ENNReal.ofReal ((1 + Real.exp 4) / 2 * D) * Measure.poincareConstant μ := by
  have hexp_pos : 0 < Real.exp 4 := Real.exp_pos 4
  have hD_nonneg : 0 ≤ D := le_trans (div_nonneg (by norm_num) hexp_pos.le) hD
  have hcoeff : D / 2 + 5 / 2 ≤ (1 + Real.exp 4) / 2 * D := by
    have h5 : 5 ≤ Real.exp 4 * D := by
      have h5' := (div_le_iff₀ hexp_pos).mp hD
      linarith [mul_comm D (Real.exp 4)]
    linarith
  calc Measure.logSobolevConstant μ
      ≤ ENNReal.ofReal C + ENNReal.ofReal (D / 2 + 5 / 2) * Measure.poincareConstant μ :=
        logSobolevConstant_le_rothaus_of_defectiveLogSobolevInequality hC hD_nonneg hdlsi hpoinc
    _ ≤ ENNReal.ofReal C +
          ENNReal.ofReal ((1 + Real.exp 4) / 2 * D) * Measure.poincareConstant μ := by
        gcongr

end RothausAndTightening

end Papers.arxiv_2411_11415
