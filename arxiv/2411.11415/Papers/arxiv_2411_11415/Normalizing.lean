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

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Normalizing Constant Control and Hessian Modulus Estimates

This module formalizes Appendix A (`lem:normalizing_constant_control` and
`rmk:quantitative_normalizing`, `main.tex:1338–1409`) together with Gibbs weight integrability and
coordinate-free Hessian continuity remainder bounds from Chewi and Stromme (2024,
`arXiv:2411.11415`) under standard Lean axioms:

* `integrable_exp_neg_div_of_plConstant_lt_top`: integrability of the unnormalized Gibbs weight
  $x \mapsto \exp(-f(x)/t)$ for every $t > 0$ when $f \in C^2(E)$ has a unique minimizer and
  $\cpl(f) < \infty$.
* `hessianModulus`, `tendsto_hessianModulus_zero`, `norm_gradient_sub_hessianOperator_le`, and
  `abs_sub_half_inner_hessianOperator_le`: modulus of continuity
  $\rho(r) = \sup_{x \in B(x_\star, r)} \|\nabla^2 f(x) - \nabla^2 f(x_\star)\|_{\mathrm{op}}$ and
  second-order Taylor remainder bounds near a critical point.
* `gaussianHessianPartition`, `gaussianHessianPartition_eq_rpow_mul`, and
  `gaussianHessianPartition_eq_det`: coordinate-free Gaussian normalizing constant
  $\int_E \exp(-\frac{1}{2t}\langle x, H x\rangle)\,dx = (2\pi t)^{d/2} / \sqrt{\det H}$.
* `tendsto_gibbsPartition_div_gaussianHessianPartition`,
  `tendsto_log_gibbsPartition_div_gaussianHessianPartition`, and
  `log_gibbsPartition_div_gaussianHessianPartition_le_of_lipschitz`: Laplace asymptotic
  $\lim_{t \to 0^+} \log(Z_t / \sqrt{\det(2\pi \Sigma_t)}) = 0$ and quantitative rate.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2411_11415

section GibbsIntegrability

private lemma volume_univ_eq_one_of_subsingleton
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Subsingleton E] :
    (volume : Measure E) Set.univ = 1 := by
  let b := stdOrthonormalBasis ℝ E
  have h0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
  have hemp : IsEmpty (Fin (Module.finrank ℝ E)) := by rw [h0]; infer_instance
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) = Measure.dirac 0 :=
    volume_euclideanSpace_eq_dirac (Fin (Module.finrank ℝ E))
  have hmp : MeasurePreserving b.repr (volume : Measure E)
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    b.measurePreserving_repr
  have huniv : (volume : Measure E) (b.repr ⁻¹' Set.univ) =
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) Set.univ :=
    hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
  simpa [hvol] using huniv

private lemma integrable_exp_neg_mul_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E ↦ Real.exp (-b * ‖x‖ ^ 2)) (volume : Measure E) := by
  refine Integrable.of_integral_ne_zero (ne_of_gt ?_)
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _

/-- If $f \in C^2(E)$ has a unique minimizer $x_\star$ and finite PL constant $\cpl(f) < \infty$,
then $x \mapsto \exp(-f(x)/t)$ is integrable with respect to Lebesgue volume for every $t > 0$. -/
theorem integrable_exp_neg_div_of_plConstant_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ Real.exp (-f x / t)) (volume : Measure E) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have : IsFiniteMeasure (volume : Measure E) :=
      ⟨by rw [volume_univ_eq_one_of_subsingleton]; exact ENNReal.one_lt_top⟩
    refine Integrable.of_bound
      ((Real.continuous_exp.comp ((hf.continuous.neg).div_const t)).aestronglyMeasurable)
      (Real.exp (-f xStar / t)) (Eventually.of_forall fun x ↦ ?_)
    rw [Subsingleton.elim x xStar, Real.norm_of_nonneg (Real.exp_pos _).le]
  · let C := (plConstant f).toReal
    have hC : 0 < C := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
    have hb : 0 < 1 / (2 * C * t) := by positivity
    have hint_base : Integrable (fun z : E ↦ Real.exp (-(1 / (2 * C * t)) * ‖z‖ ^ 2))
        (volume : Measure E) := integrable_exp_neg_mul_norm_sq hb
    have hmp : MeasurePreserving (fun x : E ↦ x - xStar) (volume : Measure E)
        (volume : Measure E) := measurePreserving_sub_right (volume : Measure E) xStar
    have hint_shift : Integrable (fun x : E ↦ Real.exp (-(1 / (2 * C * t)) * ‖x - xStar‖ ^ 2))
        (volume : Measure E) :=
      (hmp.integrable_comp_emb (Homeomorph.subRight xStar).measurableEmbedding).mpr hint_base
    refine (hint_shift.const_mul (Real.exp (-f xStar / t))).mono'
      ((Real.continuous_exp.comp ((hf.continuous.neg).div_const t)).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hqg := quadratic_growth_unique_minimizer hf hbdd hpl huniq x
    have hdiv : ((1 / (2 * C)) * ‖x - xStar‖ ^ 2) / t ≤ (f x - f xStar) / t :=
      div_le_div_of_nonneg_right hqg ht.le
    calc -f x / t
        = -(f x / t) := neg_div _ _
      _ = -(f xStar / t + (f x - f xStar) / t) := by ring
      _ ≤ -(f xStar / t + ((1 / (2 * C)) * ‖x - xStar‖ ^ 2) / t) := neg_le_neg (by linarith)
      _ = -f xStar / t + -(1 / (2 * C * t)) * ‖x - xStar‖ ^ 2 := by ring

end GibbsIntegrability

section HessianModulusAndTaylor

/-- Modulus of continuity of the Hessian operator $\nabla^2 f$ on the open ball $B(x_\star, r)$
(`main.tex:1024`, `1376`). -/
@[expose] def hessianModulus
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xStar : E) (r : ℝ) : ℝ :=
  sSup {a : ℝ | ∃ x ∈ Metric.ball xStar r,
    a = ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f xStar‖}

theorem hessianModulus_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xStar : E) (r : ℝ) :
    hessianModulus f xStar r =
      sSup {a : ℝ | ∃ x ∈ Metric.ball xStar r,
        a = ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f xStar‖} := rfl

private lemma nonempty_hessianModulusSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xStar : E) {r : ℝ} (hr : 0 < r) :
    {a : ℝ | ∃ x ∈ Metric.ball xStar r,
      a = ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f xStar‖}.Nonempty :=
  ⟨0, xStar, Metric.mem_ball_self hr, by simp⟩

private lemma bddAbove_hessianModulusSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (xStar : E) (r : ℝ) :
    BddAbove {a : ℝ | ∃ x ∈ Metric.ball xStar r,
      a = ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f xStar‖} := by
  have hcont : Continuous
      (fun x : E ↦ ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f xStar‖) :=
    ((hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.sub continuous_const).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall xStar r).bddAbove_image hcont.continuousOn
  refine ⟨M, ?_⟩
  rintro a ⟨x, hx, rfl⟩
  exact hM ⟨x, Metric.ball_subset_closedBall hx, rfl⟩

/-- Nonnegativity of `hessianModulus f xStar r` for `0 < r`. -/
theorem hessianModulus_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (xStar : E) {r : ℝ} (hr : 0 < r) :
    0 ≤ hessianModulus f xStar r :=
  le_csSup (bddAbove_hessianModulusSet hf xStar r) ⟨xStar, Metric.mem_ball_self hr, by simp⟩

/-- Operator-norm deviation of $\nabla^2 f(x)$ from $\nabla^2 f(x_\star)$ is bounded by
`hessianModulus f xStar r` on $B(x_\star, r)$. -/
theorem norm_hessianOperator_sub_le_hessianModulus
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {xStar x : E} {r : ℝ} (hx : x ∈ Metric.ball xStar r) :
    ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f xStar‖ ≤
      hessianModulus f xStar r :=
  le_csSup (bddAbove_hessianModulusSet hf xStar r) ⟨x, hx, rfl⟩

/-- Monotonicity of `hessianModulus f xStar` in the ball radius `r`. -/
theorem hessianModulus_mono
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (xStar : E) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    hessianModulus f xStar r₁ ≤ hessianModulus f xStar r₂ :=
  csSup_le_csSup (bddAbove_hessianModulusSet hf xStar r₂)
    (nonempty_hessianModulusSet f xStar hr₁)
    (fun _ ⟨x, hx, hax⟩ ↦ ⟨x, Metric.ball_subset_ball hr₁₂ hx, hax⟩)

/-- For $f \in C^2(E)$, the Hessian modulus $\rho(r) \to 0$ as $r \to 0^+$ (`main.tex:1027`,
`1378`). -/
theorem tendsto_hessianModulus_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (xStar : E) :
    Tendsto (hessianModulus f xStar) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont : ContinuousAt
      (fun x : E ↦ ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f xStar‖) xStar :=
    (((hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous.sub
      continuous_const).norm).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun {r} hr_pos hr_dist ↦ ?_⟩
  rw [mem_Ioi] at hr_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hessianModulus_nonneg hf xStar hr_pos)]
  have hle : hessianModulus f xStar r ≤ ε / 2 := by
    refine csSup_le (nonempty_hessianModulusSet f xStar hr_pos) ?_
    rintro a ⟨x, hx, rfl⟩
    have hxδ : dist x xStar < δ := (Metric.mem_ball.mp hx).trans_le (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
      exact hr_dist.le)
    have hval := hball hxδ
    rw [sub_self, norm_zero, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hval
    exact hval.le
  linarith

/-- First-order gradient Taylor remainder on $B(x_\star, r)$ (`main.tex:1031`):
$\|\nabla f(x) - \nabla^2 f(x_\star)(x - x_\star)\| \le \rho(r) \|x - x_\star\|$ whenever
$\nabla f(x_\star) = 0$. -/
theorem norm_gradient_sub_hessianOperator_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {xStar : E} (hgrad : gradient f xStar = 0)
    {x : E} {r : ℝ} (hx : x ∈ Metric.ball xStar r) :
    ‖gradient f x - TauCeti.hessianOperator f xStar (x - xStar)‖ ≤
      hessianModulus f xStar r * ‖x - xStar‖ := by
  let v := x - xStar
  let γ : ℝ → E := fun s ↦ xStar + s • v
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ v s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const v).const_add xStar
  have hφ_deriv : ∀ s : ℝ,
      HasDerivAt (fun t ↦ gradient f (γ t)) (TauCeti.hessianOperator f (γ s) v) s := fun s ↦
    (hf.contDiffAt (x := γ s)).hasDerivAt_gradient_comp (hγ_deriv s)
  have hcont_H : Continuous (TauCeti.hessianOperator f) :=
    (hf.contDiff_hessianOperator (m := 0) (by norm_num)).continuous
  have hφ'_cont : Continuous (fun s : ℝ ↦ TauCeti.hessianOperator f (γ s) v) :=
    (hcont_H.comp (by fun_prop)).clm_apply continuous_const
  have hftc : gradient f (γ 1) - gradient f (γ 0) =
      ∫ s in (0 : ℝ)..1, TauCeti.hessianOperator f (γ s) v :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hφ_deriv s)
      (hφ'_cont.intervalIntegrable 0 1)).symm
  have hγ0 : γ 0 = xStar := by simp [γ]
  have hγ1 : γ 1 = x := by simp [γ, v]
  rw [hγ1, hγ0, hgrad, sub_zero] at hftc
  have hconst_int : ∫ _ in (0 : ℝ)..1, TauCeti.hessianOperator f xStar v =
      TauCeti.hessianOperator f xStar v := by
    simp
  have hdiff_eq : gradient f x - TauCeti.hessianOperator f xStar v =
      ∫ s in (0 : ℝ)..1, (TauCeti.hessianOperator f (γ s) - TauCeti.hessianOperator f xStar) v := by
    rw [hftc, ← hconst_int, ← intervalIntegral.integral_sub
      (hφ'_cont.intervalIntegrable 0 1) intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp
  rw [show x - xStar = v from rfl, hdiff_eq]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖(TauCeti.hessianOperator f (γ s) - TauCeti.hessianOperator f xStar) v‖ ≤
        hessianModulus f xStar r * ‖v‖ := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_mem : γ s ∈ Metric.ball xStar r := by
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
      have hdist : γ s - xStar = s • v := by simp [γ]
      rw [hdist, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      calc s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
        _ = ‖x - xStar‖ := by simp [v]
        _ < r := hx
    calc ‖(TauCeti.hessianOperator f (γ s) - TauCeti.hessianOperator f xStar) v‖
        ≤ ‖TauCeti.hessianOperator f (γ s) - TauCeti.hessianOperator f xStar‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ hessianModulus f xStar r * ‖v‖ :=
          mul_le_mul_of_nonneg_right (norm_hessianOperator_sub_le_hessianModulus hf hs_mem)
            (norm_nonneg v)
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hnorm_le

/-- Second-order scalar Taylor remainder on $B(x_\star, r)$ (`main.tex:1030`, `1381–1383`):
$|f(x) - f(x_\star) - \frac{1}{2}\langle x - x_\star, \nabla^2 f(x_\star)(x - x_\star)\rangle|
\le \frac{\rho(r)}{2} \|x - x_\star\|^2$ whenever $\nabla f(x_\star) = 0$. -/
theorem abs_sub_half_inner_hessianOperator_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {xStar : E} (hgrad : gradient f xStar = 0)
    {x : E} {r : ℝ} (hx : x ∈ Metric.ball xStar r) :
    |f x - f xStar - (1 / 2) * ⟪x - xStar, TauCeti.hessianOperator f xStar (x - xStar)⟫_ℝ| ≤
      (hessianModulus f xStar r / 2) * ‖x - xStar‖ ^ 2 := by
  let v := x - xStar
  let H := TauCeti.hessianOperator f xStar
  let γ : ℝ → E := fun s ↦ xStar + s • v
  let ψ : ℝ → ℝ := fun s ↦ f (γ s) - f xStar - (s ^ 2 / 2) * ⟪v, H v⟫_ℝ
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ v s := fun s ↦ by
    simpa [γ] using ((hasDerivAt_id s).smul_const v).const_add xStar
  have hψ_deriv : ∀ s : ℝ,
      HasDerivAt ψ ⟪gradient f (γ s) - H (γ s - xStar), v⟫_ℝ s := by
    intro s
    have hf_s : HasDerivAt (fun t ↦ f (γ t)) (⟪gradient f (γ s), v⟫_ℝ) s := by
      have hd := (hf.differentiable two_ne_zero (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
      have hdual : fderiv ℝ f (γ s) v = ⟪gradient f (γ s), v⟫_ℝ := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rwa [hdual] at hd
    have hq_s : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * ⟪v, H v⟫_ℝ) (s * ⟪v, H v⟫_ℝ) s := by
      convert ((hasDerivAt_pow 2 s).div_const 2).mul_const (⟪v, H v⟫_ℝ) using 1
      ring
    convert (hf_s.sub_const (f xStar)).sub hq_s using 1
    have hlin : ⟪H (γ s - xStar), v⟫_ℝ = s * ⟪v, H v⟫_ℝ := by
      have hsub : γ s - xStar = s • v := by simp [γ]
      rw [hsub, map_smul, inner_smul_left, conj_trivial, real_inner_comm]
    rw [inner_sub_left, hlin]
  have hψ'_cont : Continuous (fun s : ℝ ↦ ⟪gradient f (γ s) - H (γ s - xStar), v⟫_ℝ) := by
    have hgrad_cont : Continuous (gradient f) :=
      ((InnerProductSpace.toDual ℝ E).symm.continuous).comp
        (hf.fderiv_right (m := 1) le_rfl).continuous
    have hγ_cont : Continuous γ := by fun_prop
    exact ((hgrad_cont.comp hγ_cont).sub (H.continuous.comp (hγ_cont.sub continuous_const))).inner
      continuous_const
  have hftc : ψ 1 - ψ 0 =
      ∫ s in (0 : ℝ)..1, ⟪gradient f (γ s) - H (γ s - xStar), v⟫_ℝ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hψ_deriv s)
      (hψ'_cont.intervalIntegrable 0 1)).symm
  have hψ_diff : ψ 1 - ψ 0 = f x - f xStar - (1 / 2) * ⟪v, H v⟫_ℝ := by
    simp [ψ, γ, v]
  rw [← hψ_diff, hftc, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖⟪gradient f (γ s) - H (γ s - xStar), v⟫_ℝ‖ ≤
        hessianModulus f xStar r * ‖v‖ ^ 2 * s := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_mem : γ s ∈ Metric.ball xStar r := by
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
      have hdist : γ s - xStar = s • v := by simp [γ]
      rw [hdist, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      calc s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)
        _ = ‖x - xStar‖ := by simp [v]
        _ < r := hx
    have hstep1 := norm_gradient_sub_hessianOperator_le hf hgrad hs_mem
    have hdist_norm : ‖γ s - xStar‖ = s * ‖v‖ := by
      have hdist : γ s - xStar = s • v := by simp [γ]
      rw [hdist, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
    calc ‖⟪gradient f (γ s) - H (γ s - xStar), v⟫_ℝ‖
        ≤ ‖gradient f (γ s) - H (γ s - xStar)‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ (hessianModulus f xStar r * ‖γ s - xStar‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hstep1 (norm_nonneg v)
      _ = hessianModulus f xStar r * ‖v‖ ^ 2 * s := by rw [hdist_norm]; ring
  have hint_bound : IntervalIntegrable (fun s : ℝ ↦ hessianModulus f xStar r * ‖v‖ ^ 2 * s)
      volume 0 1 :=
    (by fun_prop : Continuous fun s : ℝ ↦ hessianModulus f xStar r * ‖v‖ ^ 2 * s).intervalIntegrable
      0 1
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun s hs ↦
      hbound s (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs)) hint_bound
  have hint_eval : ∫ s in (0 : ℝ)..1, hessianModulus f xStar r * ‖v‖ ^ 2 * s =
      (hessianModulus f xStar r / 2) * ‖v‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  exact hnorm_le.trans_eq hint_eval

end HessianModulusAndTaylor

section GaussianHessianPartition

/-- Coordinate-free Gaussian normalizing constant
$\int_E \exp(-\frac{1}{2t}\langle x, H x\rangle)\,dx = \sqrt{\det(2\pi t H^{-1})}$
(`main.tex:1349`, `1389`). -/
@[expose] def gaussianHessianPartition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (H : E →L[ℝ] E) (t : ℝ) : ℝ :=
  ∫ x : E, Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) ∂(volume : Measure E)

theorem gaussianHessianPartition_def
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (H : E →L[ℝ] E) (t : ℝ) :
    gaussianHessianPartition H t =
      ∫ x : E, Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) ∂(volume : Measure E) := rfl

/-- Integrability of the quadratic Gaussian density $\exp(-\frac{1}{2t}\langle x, H x\rangle)$
when $H \succeq c I$ with $c > 0$ and $t > 0$. -/
theorem integrable_exp_neg_div_two_mul_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : E →L[ℝ] E} {c : ℝ} (hc : 0 < c) (hH : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : E ↦ Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ)) (volume : Measure E) := by
  have hb : 0 < c / (2 * t) := by positivity
  refine (integrable_exp_neg_mul_norm_sq hb).mono'
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.inner H.continuous))).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have h1 : (1 / (2 * t)) * (c * ‖x‖ ^ 2) ≤ (1 / (2 * t)) * ⟪x, H x⟫_ℝ :=
    mul_le_mul_of_nonneg_left (hH x) (by positivity)
  linarith [show (1 / (2 * t)) * (c * ‖x‖ ^ 2) = (c / (2 * t)) * ‖x‖ ^ 2 by ring]

/-- Strict positivity of `gaussianHessianPartition H t` for positive-definite `H` and `t > 0`. -/
theorem gaussianHessianPartition_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : E →L[ℝ] E} {c : ℝ} (hc : 0 < c) (hH : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {t : ℝ} (ht : 0 < t) :
    0 < gaussianHessianPartition H t :=
  integral_exp_pos (integrable_exp_neg_div_two_mul_inner hc hH ht)

/-- Temperature scaling $\int \exp(-\frac{1}{2t}\langle x, H x\rangle)\,dx = t^{d/2} \int
\exp(-\frac{1}{2}\langle x, H x\rangle)\,dx$ for $t > 0$. -/
theorem gaussianHessianPartition_eq_rpow_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (H : E →L[ℝ] E) {t : ℝ} (ht : 0 < t) :
    gaussianHessianPartition H t =
      t ^ ((Module.finrank ℝ E : ℝ) / 2) * gaussianHessianPartition H 1 := by
  let r := Real.sqrt t
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr_sq : r ^ 2 = t := Real.sq_sqrt ht.le
  let g : E → ℝ := fun x ↦ Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ)
  have hmap : Measure.map (r • ·) (volume : Measure E) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • (volume : Measure E) := by
    rw [Measure.map_addHaar_smul (volume : Measure E) hr.ne']
    congr 2
    rw [abs_of_pos (inv_pos.mpr (pow_pos hr _))]
  have hemb : MeasurableEmbedding (r • · : E → E) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
  have hint_map : ∫ x : E, g x ∂(Measure.map (r • ·) (volume : Measure E)) =
      ∫ z : E, g (r • z) ∂(volume : Measure E) :=
    hemb.integral_map g
  rw [hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le _)), smul_eq_mul] at hint_map
  have hcomp : (fun z : E ↦ g (r • z)) =
      fun z : E ↦ Real.exp (-(1 / (2 * 1)) * ⟪z, H z⟫_ℝ) := by
    ext z
    dsimp [g]
    congr 1
    have hbil : ⟪r • z, H (r • z)⟫_ℝ = t * ⟪z, H z⟫_ℝ := by
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      calc r * (r * ⟪z, H z⟫_ℝ) = r ^ 2 * ⟪z, H z⟫_ℝ := by ring
        _ = t * ⟪z, H z⟫_ℝ := by rw [hr_sq]
    rw [hbil]
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp
  rw [hcomp] at hint_map
  have hmul := congrArg (r ^ Module.finrank ℝ E * ·) hint_map
  have hrd_ne : r ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hr.ne'
  have hlhs : r ^ Module.finrank ℝ E * ((r ^ Module.finrank ℝ E)⁻¹ * ∫ x : E, g x ∂volume) =
      gaussianHessianPartition H t := by
    rw [← mul_assoc, mul_inv_cancel₀ hrd_ne, one_mul]
    rfl
  rw [hlhs] at hmul
  have hrpow : r ^ Module.finrank ℝ E = t ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    dsimp [r]
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    ring_nf
  rw [hrpow] at hmul
  exact hmul

private lemma prod_sqrt_eq_sqrt_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, Real.sqrt (f i)) = Real.sqrt (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← Real.sqrt_mul (hf a (Finset.mem_insert_self a s))]

/-- Exact determinant evaluation $\int_E \exp(-\frac{1}{2}\langle x, H x\rangle)\,dx =
(2\pi)^{d/2} / \sqrt{\det H}$ for symmetric positive-definite $H$ (`main.tex:1349`, `1389`). -/
theorem gaussianHessianPartition_one_eq_det
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : E →L[ℝ] E} (hH_symm : H.toLinearMap.IsSymmetric)
    {c : ℝ} (hc : 0 < c) (hH_pos : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ) :
    0 < LinearMap.det H.toLinearMap ∧
      gaussianHessianPartition H 1 =
        (2 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) /
          Real.sqrt (LinearMap.det H.toLinearMap) := by
  let n := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  let b := hH_symm.eigenvectorBasis hn
  let lam := hH_symm.eigenvalues hn
  have hlam_pos : ∀ i : Fin n, 0 < lam i := by
    intro i
    have h1 := hH_pos (b i)
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have heig : H (b i) = lam i • b i := hH_symm.apply_eigenvectorBasis hn i
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hnorm] at h1
    linarith [show c * 1 ^ 2 = c by ring, show lam i * 1 ^ 2 = lam i by ring]
  have hdet : LinearMap.det H.toLinearMap = ∏ i : Fin n, lam i := by
    rw [← LinearMap.det_toMatrix b.toBasis, hH_symm.toMatrix_eigenvectorBasis hn,
      Matrix.det_diagonal]
    rfl
  have hdet_pos : 0 < LinearMap.det H.toLinearMap := by
    rw [hdet]
    exact Finset.prod_pos fun i _ ↦ hlam_pos i
  refine ⟨hdet_pos, ?_⟩
  let e : E ≃ᵐ (Fin n → ℝ) :=
    b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have hmp : MeasurePreserving e (volume : Measure E) (volume : Measure (Fin n → ℝ)) :=
    b.measurePreserving_measurableEquiv.trans (PiLp.volume_preserving_ofLp (Fin n))
  have hinner_coord : ∀ y : Fin n → ℝ,
      ⟪e.symm y, H (e.symm y)⟫_ℝ = ∑ i : Fin n, lam i * y i ^ 2 := by
    intro y
    have hey : e.symm y = b.repr.symm (WithLp.toLp 2 y) := rfl
    rw [hey]
    have hsum : b.repr.symm (WithLp.toLp 2 y) = ∑ i : Fin n, y i • b i :=
      (b.sum_repr_symm _).symm
    rw [hsum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        ⟪y i • b i, H (y j • b j)⟫_ℝ = if j = i then lam i * y i ^ 2 else 0 := by
      intro j _
      have heig_j : H (b j) = lam j • b j := hH_symm.apply_eigenvectorBasis hn j
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, heig_j, inner_smul_right]
      split_ifs with hji
      · rw [hji, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
        ring
      · rw [b.orthonormal.2 (Ne.symm hji)]
        ring
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' Finset.univ i]
    simp
  have hint_eq : gaussianHessianPartition H 1 =
      ∫ y : Fin n → ℝ, Real.exp (-(1 / 2) * ∑ i : Fin n, lam i * y i ^ 2)
        ∂(volume : Measure (Fin n → ℝ)) := by
    rw [gaussianHessianPartition_def, ← hmp.symm.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hinner_coord]
    ring_nf
  rw [hint_eq]
  have hprod_fun : (fun y : Fin n → ℝ ↦ Real.exp (-(1 / 2) * ∑ i : Fin n, lam i * y i ^ 2)) =
      fun y : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(lam i / 2) * y i ^ 2) := by
    ext y
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hpi : (∫ y : Fin n → ℝ, ∏ i : Fin n, Real.exp (-(lam i / 2) * y i ^ 2)
      ∂(volume : Measure (Fin n → ℝ))) =
      ∏ i : Fin n, ∫ u : ℝ, Real.exp (-(lam i / 2) * u ^ 2) ∂(volume : Measure ℝ) :=
    integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ (volume : Measure ℝ))
      (fun i u ↦ Real.exp (-(lam i / 2) * u ^ 2))
  rw [hprod_fun, hpi]
  simp_rw [integral_gaussian]
  have hterm : ∀ i : Fin n,
      Real.sqrt (Real.pi / (lam i / 2)) = Real.sqrt (2 * Real.pi) / Real.sqrt (lam i) := by
    intro i
    have hdiv : Real.pi / (lam i / 2) = (2 * Real.pi) / lam i := by field_simp
    rw [hdiv, Real.sqrt_div (by positivity)]
  simp_rw [hterm, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [prod_sqrt_eq_sqrt_prod Finset.univ (fun i _ ↦ (hlam_pos i).le), ← hdet]
  have hsqrt_pow : Real.sqrt (2 * Real.pi) ^ n = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    ring_nf
  rw [hsqrt_pow]

/-- Full coordinate-free determinant formula $\int_E \exp(-\frac{1}{2t}\langle x, H x\rangle)\,dx =
(2\pi t)^{d/2} / \sqrt{\det H}$ (`main.tex:1349`, `1389`). -/
theorem gaussianHessianPartition_eq_det
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : E →L[ℝ] E} (hH_symm : H.toLinearMap.IsSymmetric)
    {c : ℝ} (hc : 0 < c) (hH_pos : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {t : ℝ} (ht : 0 < t) :
    gaussianHessianPartition H t =
      (2 * Real.pi * t) ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.sqrt (LinearMap.det H.toLinearMap) := by
  obtain ⟨_, h1⟩ := gaussianHessianPartition_one_eq_det hH_symm hc hH_pos
  rw [gaussianHessianPartition_eq_rpow_mul H ht, h1, ← mul_div_assoc,
    ← Real.mul_rpow ht.le (by positivity), mul_comm t]

end GaussianHessianPartition

section NormalizingConstantControl

private lemma setIntegral_compl_ball_exp_neg_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} (hg_meas : AEStronglyMeasurable g (volume : Measure E))
    {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hg_lb : ∀ x : E, a * ‖x‖ ^ 2 ≤ g x) :
    ∫ x in (Metric.ball (0 : E) r)ᶜ, Real.exp (-g x) ∂(volume : Measure E) ≤
      Real.exp (-(a / 2) * r ^ 2) *
        (2 * Real.pi / a) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  have hint_half : Integrable (fun x : E ↦ Real.exp (-(a / 2) * ‖x‖ ^ 2)) (volume : Measure E) :=
    integrable_exp_neg_mul_norm_sq (half_pos ha)
  have hint_dom : Integrable (fun x : E ↦ Real.exp (-(a / 2) * r ^ 2) *
      Real.exp (-(a / 2) * ‖x‖ ^ 2)) (volume : Measure E) :=
    hint_half.const_mul _
  have hint_g : Integrable (fun x : E ↦ Real.exp (-g x)) (volume : Measure E) := by
    refine (integrable_exp_neg_mul_norm_sq ha).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable hg_meas.neg)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hlb := hg_lb x
    linarith
  have h1 : ∫ x in (Metric.ball (0 : E) r)ᶜ, Real.exp (-g x) ∂(volume : Measure E) ≤
      ∫ x in (Metric.ball (0 : E) r)ᶜ,
        Real.exp (-(a / 2) * r ^ 2) * Real.exp (-(a / 2) * ‖x‖ ^ 2) ∂(volume : Measure E) := by
    refine setIntegral_mono_on hint_g.integrableOn hint_dom.integrableOn
      measurableSet_ball.compl fun x hx ↦ ?_
    rw [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hx
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : r ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hr hx 2
    have hquad : (a / 2) * r ^ 2 + (a / 2) * ‖x‖ ^ 2 ≤ a * ‖x‖ ^ 2 := by
      nlinarith
    linarith [hg_lb x]
  have h2 : ∫ x in (Metric.ball (0 : E) r)ᶜ,
      Real.exp (-(a / 2) * r ^ 2) * Real.exp (-(a / 2) * ‖x‖ ^ 2) ∂(volume : Measure E) ≤
      ∫ x : E, Real.exp (-(a / 2) * r ^ 2) * Real.exp (-(a / 2) * ‖x‖ ^ 2)
        ∂(volume : Measure E) :=
    setIntegral_le_integral hint_dom (Eventually.of_forall fun _ ↦ by positivity)
  refine (h1.trans h2).trans_eq ?_
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (half_pos ha)]
  congr 2
  field_simp

private lemma gibbsPartition_div_gaussianHessianPartition_bounds_at_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤)
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0)
    (hf0 : f 0 = 0) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    let C := (plConstant f).toReal
    let H := TauCeti.hessianOperator f 0
    let r := R * Real.sqrt (C * t)
    let ε := ((C * R ^ 2) / 2) * hessianModulus f 0 r
    let K := (4 * Real.pi * C) ^ ((Module.finrank ℝ E : ℝ) / 2) / gaussianHessianPartition H 1
    Real.exp (-ε) * (1 - K * Real.exp (-R ^ 2 / 4)) ≤
      gibbsPartition f t / gaussianHessianPartition H t ∧
    gibbsPartition f t / gaussianHessianPartition H t ≤
      Real.exp ε + K * Real.exp (-R ^ 2 / 4) := by
  intro C H r ε K
  have hC : 0 < C := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  have hmin : IsMinOn f Set.univ (0 : E) := by
    intro y _
    rw [(huniq 0).mpr rfl]
    exact csInf_le hbdd ⟨y, rfl⟩
  have hloc : IsLocalMin f (0 : E) := hmin.isLocalMin Filter.univ_mem
  have hgrad0 : gradient f 0 = 0 := by
    rw [gradient, hloc.fderiv_eq_zero, map_zero]
  have hH_lb : ∀ v : E, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ :=
    hessian_lower_bound_of_plConstant_lt_top hf hbdd hpl huniq
  have hZ_H_pos : 0 < gaussianHessianPartition H t :=
    gaussianHessianPartition_pos (inv_pos.mpr hC) hH_lb ht
  have hZ_H1_pos : 0 < gaussianHessianPartition H 1 :=
    gaussianHessianPartition_pos (inv_pos.mpr hC) hH_lb zero_lt_one
  have hr_pos : 0 < r := mul_pos hR (Real.sqrt_pos.mpr (mul_pos hC ht))
  have hr_sq : r ^ 2 = R ^ 2 * C * t := by
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt (mul_pos hC ht).le]
    ring
  have ha_pos : 0 < 1 / (2 * C * t) := by positivity
  have htail_f : ∫ x in (Metric.ball (0 : E) r)ᶜ, Real.exp (-f x / t) ∂volume ≤
      Real.exp (-R ^ 2 / 4) * (4 * Real.pi * C * t) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    have hbound := setIntegral_compl_ball_exp_neg_le
      (hf.continuous.div_const t).aestronglyMeasurable ha_pos hr_pos.le (fun x ↦ ?_)
    · have h1 : -(1 / (2 * C * t) / 2) * r ^ 2 = -R ^ 2 / 4 := by
        rw [hr_sq]
        have hCne : C ≠ 0 := hC.ne'
        have htne : t ≠ 0 := ht.ne'
        field_simp
        norm_num
      have h2 : 2 * Real.pi / (1 / (2 * C * t)) = 4 * Real.pi * C * t := by
        field_simp
        norm_num
      simpa only [neg_div, h1, h2] using hbound
    · have hqg := quadratic_growth_unique_minimizer hf hbdd hpl huniq x
      rw [sub_zero, hf0, sub_zero] at hqg
      have hdiv := div_le_div_of_nonneg_right hqg ht.le
      have harith : (1 / (2 * C * t)) * ‖x‖ ^ 2 = ((1 / (2 * C)) * ‖x‖ ^ 2) / t := by ring
      rwa [harith]
  have htail_H : ∫ x in (Metric.ball (0 : E) r)ᶜ,
      Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) ∂volume ≤
      Real.exp (-R ^ 2 / 4) * (4 * Real.pi * C * t) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    have hquad_cont : Continuous (fun x : E ↦ (1 / (2 * t)) * ⟪x, H x⟫_ℝ) :=
      continuous_const.mul (continuous_id.inner H.continuous)
    have hbound := setIntegral_compl_ball_exp_neg_le
      hquad_cont.aestronglyMeasurable ha_pos hr_pos.le (fun x ↦ ?_)
    · have h1 : -(1 / (2 * C * t) / 2) * r ^ 2 = -R ^ 2 / 4 := by
        rw [hr_sq]
        have hCne : C ≠ 0 := hC.ne'
        have htne : t ≠ 0 := ht.ne'
        field_simp
        norm_num
      have h2 : 2 * Real.pi / (1 / (2 * C * t)) = 4 * Real.pi * C * t := by
        field_simp
        norm_num
      simpa only [neg_div, neg_mul, h1, h2] using hbound
    · have h1 := mul_le_mul_of_nonneg_left (hH_lb x) (show (0 : ℝ) ≤ 1 / (2 * t) by positivity)
      have harith : (1 / (2 * t)) * (C⁻¹ * ‖x‖ ^ 2) = (1 / (2 * C * t)) * ‖x‖ ^ 2 := by
        have hCne : C ≠ 0 := hC.ne'
        have htne : t ≠ 0 := ht.ne'
        field_simp
      rwa [harith] at h1
  have htail_ratio :
      Real.exp (-R ^ 2 / 4) * (4 * Real.pi * C * t) ^ ((Module.finrank ℝ E : ℝ) / 2) /
        gaussianHessianPartition H t = K * Real.exp (-R ^ 2 / 4) := by
    rw [gaussianHessianPartition_eq_rpow_mul H ht,
      Real.mul_rpow (by positivity) ht.le]
    dsimp [K]
    have htd_ne : t ^ ((Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos ht _).ne'
    have hZ1_ne : gaussianHessianPartition H 1 ≠ 0 := hZ_H1_pos.ne'
    field_simp
  have hint_f : Integrable (fun x : E ↦ Real.exp (-f x / t)) (volume : Measure E) :=
    integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq ht
  have hint_H : Integrable (fun x : E ↦ Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ))
      (volume : Measure E) :=
    integrable_exp_neg_div_two_mul_inner (inv_pos.mpr hC) hH_lb ht
  have heps_eq : (hessianModulus f 0 r * r ^ 2) / (2 * t) = ε := by
    dsimp [ε]
    rw [hr_sq]
    have htne : t ≠ 0 := ht.ne'
    field_simp
  have hball_upper : ∫ x in Metric.ball (0 : E) r, Real.exp (-f x / t) ∂volume ≤
      Real.exp ε * gaussianHessianPartition H t := by
    have h1 : ∫ x in Metric.ball (0 : E) r, Real.exp (-f x / t) ∂volume ≤
        ∫ x in Metric.ball (0 : E) r,
          Real.exp ε * Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) ∂volume := by
      refine setIntegral_mono_on hint_f.integrableOn (hint_H.const_mul _).integrableOn
        measurableSet_ball fun x hx ↦ ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have htay := abs_sub_half_inner_hessianOperator_le hf hgrad0 hx
      rw [sub_zero, hf0, sub_zero, abs_le] at htay
      have hx_norm : ‖x‖ ^ 2 ≤ r ^ 2 := by
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact pow_le_pow_left₀ (norm_nonneg x) hx.le 2
      have hmod_le : (hessianModulus f 0 r / 2) * ‖x‖ ^ 2 ≤ (hessianModulus f 0 r / 2) * r ^ 2 :=
        mul_le_mul_of_nonneg_left hx_norm
          (div_nonneg (hessianModulus_nonneg hf 0 hr_pos) zero_le_two)
      have hdiv := div_le_div_of_nonneg_right (by linarith [htay.1, hmod_le] :
        (1 / 2) * ⟪x, H x⟫_ℝ - (hessianModulus f 0 r / 2) * r ^ 2 ≤ f x) ht.le
      rw [← heps_eq]
      have harith1 : ((1 / 2) * ⟪x, H x⟫_ℝ - (hessianModulus f 0 r / 2) * r ^ 2) / t =
          (1 / (2 * t)) * ⟪x, H x⟫_ℝ - (hessianModulus f 0 r * r ^ 2) / (2 * t) := by ring
      rw [harith1] at hdiv
      linarith [show -f x / t = -(f x / t) by ring]
    have h2 : ∫ x in Metric.ball (0 : E) r,
        Real.exp ε * Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) ∂volume ≤
        ∫ x : E, Real.exp ε * Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) ∂volume :=
      setIntegral_le_integral (hint_H.const_mul _) (Eventually.of_forall fun _ ↦ by positivity)
    refine (h1.trans h2).trans_eq ?_
    rw [integral_const_mul]
    rfl
  have hball_lower : Real.exp (-ε) * (gaussianHessianPartition H t -
      ∫ x in (Metric.ball (0 : E) r)ᶜ, Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) ∂volume) ≤
      ∫ x in Metric.ball (0 : E) r, Real.exp (-f x / t) ∂volume := by
    have hsplit_H : ∫ x in Metric.ball (0 : E) r, Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) ∂volume =
        gaussianHessianPartition H t -
          ∫ x in (Metric.ball (0 : E) r)ᶜ, Real.exp (-(1 / (2 * t)) * ⟪x, H x⟫_ℝ) ∂volume := by
      have hadd := integral_add_compl
        (measurableSet_ball : MeasurableSet (Metric.ball (0 : E) r)) hint_H
      linarith [gaussianHessianPartition_def H t]
    rw [← hsplit_H, ← integral_const_mul]
    refine setIntegral_mono_on ((hint_H.const_mul _).integrableOn) hint_f.integrableOn
      measurableSet_ball fun x hx ↦ ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htay := abs_sub_half_inner_hessianOperator_le hf hgrad0 hx
    rw [sub_zero, hf0, sub_zero, abs_le] at htay
    have hx_norm : ‖x‖ ^ 2 ≤ r ^ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact pow_le_pow_left₀ (norm_nonneg x) hx.le 2
    have hmod_le : (hessianModulus f 0 r / 2) * ‖x‖ ^ 2 ≤ (hessianModulus f 0 r / 2) * r ^ 2 :=
      mul_le_mul_of_nonneg_left hx_norm
        (div_nonneg (hessianModulus_nonneg hf 0 hr_pos) zero_le_two)
    have hdiv := div_le_div_of_nonneg_right (by linarith [htay.2, hmod_le] :
      f x ≤ (1 / 2) * ⟪x, H x⟫_ℝ + (hessianModulus f 0 r / 2) * r ^ 2) ht.le
    rw [← heps_eq]
    have harith1 : ((1 / 2) * ⟪x, H x⟫_ℝ + (hessianModulus f 0 r / 2) * r ^ 2) / t =
        (1 / (2 * t)) * ⟪x, H x⟫_ℝ + (hessianModulus f 0 r * r ^ 2) / (2 * t) := by ring
    rw [harith1] at hdiv
    linarith [show -f x / t = -(f x / t) by ring]
  constructor
  · have hZ_ge : ∫ x in Metric.ball (0 : E) r, Real.exp (-f x / t) ∂volume ≤ gibbsPartition f t :=
      setIntegral_le_integral hint_f (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    have hnum : Real.exp (-ε) * (gaussianHessianPartition H t -
        Real.exp (-R ^ 2 / 4) * (4 * Real.pi * C * t) ^ ((Module.finrank ℝ E : ℝ) / 2)) ≤
        gibbsPartition f t := by
      refine le_trans ?_ (hball_lower.trans hZ_ge)
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left htail_H _) (Real.exp_pos _).le
    have hdiv := div_le_div_of_nonneg_right hnum hZ_H_pos.le
    refine le_trans ?_ hdiv
    rw [mul_div_assoc, sub_div, div_self hZ_H_pos.ne', htail_ratio]
  · have hsplit_f : gibbsPartition f t =
        ∫ x in Metric.ball (0 : E) r, Real.exp (-f x / t) ∂volume +
          ∫ x in (Metric.ball (0 : E) r)ᶜ, Real.exp (-f x / t) ∂volume :=
      (integral_add_compl measurableSet_ball hint_f).symm
    have hnum : gibbsPartition f t ≤
        Real.exp ε * gaussianHessianPartition H t +
          Real.exp (-R ^ 2 / 4) * (4 * Real.pi * C * t) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      rw [hsplit_f]
      exact add_le_add hball_upper htail_f
    have hdiv := div_le_div_of_nonneg_right hnum hZ_H_pos.le
    refine hdiv.trans_eq ?_
    rw [add_div, mul_div_cancel_right₀ _ hZ_H_pos.ne', htail_ratio]

private lemma tendsto_gibbsPartition_div_gaussianHessianPartition_at_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤)
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0)
    (hf0 : f 0 = 0) :
    Tendsto
      (fun t : ℝ ↦ gibbsPartition f t / gaussianHessianPartition (TauCeti.hessianOperator f 0) t)
      (𝓝[>] 0) (𝓝 1) := by
  let C := (plConstant f).toReal
  let H := TauCeti.hessianOperator f 0
  let K := (4 * Real.pi * C) ^ ((Module.finrank ℝ E : ℝ) / 2) / gaussianHessianPartition H 1
  have hC : 0 < C := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  have hH_lb : ∀ v : E, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ :=
    hessian_lower_bound_of_plConstant_lt_top hf hbdd hpl huniq
  have hK_nonneg : 0 ≤ K :=
    div_nonneg (Real.rpow_nonneg (by positivity) _)
      (gaussianHessianPartition_pos (inv_pos.mpr hC) hH_lb zero_lt_one).le
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have ht_tail : Tendsto (fun R : ℝ ↦ K * Real.exp (-R ^ 2 / 4)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun R : ℝ ↦ -R ^ 2 / 4) atTop atBot := by
      have h1 : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
      have h2 : Tendsto (fun R : ℝ ↦ -R ^ 2) atTop atBot := tendsto_neg_atTop_atBot.comp h1
      exact h2.atBot_div_const zero_lt_four
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul K
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.mp
    (ht_tail (Iio_mem_nhds (lt_min (half_pos hδ) one_half_pos)))
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hKR : K * Real.exp (-R ^ 2 / 4) < min (δ / 2) (1 / 2) := by
    have hval := hR₀ R (le_max_left R₀ 1)
    rwa [mem_Iio] at hval
  have hKR_delta : K * Real.exp (-R ^ 2 / 4) < δ / 2 := lt_of_lt_of_le hKR (min_le_left _ _)
  have hKR_half : K * Real.exp (-R ^ 2 / 4) < 1 / 2 := lt_of_lt_of_le hKR (min_le_right _ _)
  let r : ℝ → ℝ := fun t ↦ R * Real.sqrt (C * t)
  let ε : ℝ → ℝ := fun t ↦ ((C * R ^ 2) / 2) * hessianModulus f 0 (r t)
  have hr_tendsto : Tendsto r (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun t (ht : t ∈ Ioi 0) ↦
      show r t ∈ Ioi 0 from mul_pos hR (Real.sqrt_pos.mpr (mul_pos hC (mem_Ioi.mp ht)))⟩
    have hcont : Continuous r :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
    have h0 : r 0 = 0 := by simp [r]
    have hlim0 : Tendsto r (𝓝 0) (𝓝 (r 0)) := hcont.continuousAt.tendsto
    rw [h0] at hlim0
    exact hlim0.mono_left nhdsWithin_le_nhds
  have hε_tendsto : Tendsto ε (𝓝[>] 0) (𝓝 0) := by
    simpa [ε] using ((tendsto_hessianModulus_zero hf 0).comp hr_tendsto).const_mul ((C * R ^ 2) / 2)
  have hexp_pos_t : Tendsto (fun t ↦ Real.exp (ε t)) (𝓝[>] 0) (𝓝 1) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp hε_tendsto
    simpa [Function.comp_def] using h1
  have hexp_neg_t : Tendsto (fun t ↦ Real.exp (-ε t)) (𝓝[>] 0) (𝓝 1) := by
    have hneg : Tendsto (fun t ↦ -ε t) (𝓝[>] 0) (𝓝 0) := by simpa using hε_tendsto.neg
    have h2 := (Real.continuous_exp.tendsto 0).comp hneg
    simpa [Function.comp_def] using h2
  have hev_upper : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.exp (ε t) < 1 + δ / 2 :=
    hexp_pos_t (Iio_mem_nhds (by linarith))
  let c₀ := 1 - K * Real.exp (-R ^ 2 / 4)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; linarith
  have hc₀_gt : 1 - δ / 2 < c₀ := by dsimp [c₀]; linarith
  have hev_lower : ∀ᶠ t in 𝓝[>] (0 : ℝ), 1 - δ < Real.exp (-ε t) * c₀ := by
    have hlim : Tendsto (fun t ↦ Real.exp (-ε t) * c₀) (𝓝[>] 0) (𝓝 (1 * c₀)) :=
      hexp_neg_t.mul_const c₀
    rw [one_mul] at hlim
    exact hlim (Ioi_mem_nhds (by linarith))
  have hev_both := (hev_upper.and hev_lower).and self_mem_nhdsWithin
  obtain ⟨U, hU, hUI⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev_both
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨η, hη, fun {t} ht_pos ht_dist ↦ ?_⟩
  rw [mem_Ioi] at ht_pos
  obtain ⟨⟨hu, hl⟩, _⟩ := hUI ⟨hball ht_dist, ht_pos⟩
  obtain ⟨hl_t, hu_t⟩ := gibbsPartition_div_gaussianHessianPartition_bounds_at_zero
    hf hbdd hpl huniq hf0 hR ht_pos
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Normalizing constant ratio limit** (`Lemma~\ref{lem:normalizing_constant_control}`,
`main.tex:1346–1355`):
$Z_t / \sqrt{\det(2\pi \Sigma_t)} \to 1$ as $t \to 0^+$ where
$\Sigma_t = t [\nabla^2 f(x_\star)]^{-1}$. -/
theorem tendsto_gibbsPartition_div_gaussianHessianPartition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    (hxStar : f xStar = 0) :
    Tendsto
      (fun t : ℝ ↦
        gibbsPartition f t / gaussianHessianPartition (TauCeti.hessianOperator f xStar) t)
      (𝓝[>] 0) (𝓝 1) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hvol : (volume : Measure E) Set.univ = 1 := volume_univ_eq_one_of_subsingleton
    have hprob : IsProbabilityMeasure (volume : Measure E) := ⟨hvol⟩
    have hconst : ∀ t ∈ Set.Ioi (0 : ℝ),
        gibbsPartition f t / gaussianHessianPartition (TauCeti.hessianOperator f xStar) t = 1 := by
      intro t _
      have h1 : gibbsPartition f t = 1 := by
        rw [gibbsPartition_def]
        have hfun : (fun x : E ↦ Real.exp (-f x / t)) = fun _ ↦ 1 := by
          ext x
          rw [Subsingleton.elim x xStar, hxStar]
          simp
        rw [hfun, integral_const]
        simp
      have h2 : gaussianHessianPartition (TauCeti.hessianOperator f xStar) t = 1 := by
        rw [gaussianHessianPartition_def]
        have hfun : (fun x : E ↦ Real.exp (-(1 / (2 * t)) *
            ⟪x, TauCeti.hessianOperator f xStar x⟫_ℝ)) = fun _ ↦ 1 := by
          ext x
          rw [Subsingleton.elim x 0]
          simp
        rw [hfun, integral_const]
        simp
      rw [h1, h2, div_one]
    exact tendsto_const_nhds.congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ (hconst t ht).symm)
  · let g : E → ℝ := fun z ↦ f (xStar + z) - f xStar
    have hg_smooth : ContDiff ℝ 2 g :=
      (hf.comp (contDiff_const.add contDiff_id)).sub contDiff_const
    have hrange_g : Set.range g = (fun y ↦ y - f xStar) '' Set.range f := by
      ext y
      simp only [g, mem_range, mem_image, exists_exists_eq_and]
      constructor
      · rintro ⟨z, rfl⟩; exact ⟨xStar + z, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨x - xStar, by simp⟩
    have hbdd_g : BddBelow (Set.range g) := by
      rw [hrange_g]
      obtain ⟨m, hm⟩ := hbdd
      exact ⟨m - f xStar, by rintro _ ⟨y, hy, rfl⟩; exact sub_le_sub_right (hm hy) _⟩
    have hpl_g : plConstant g < ⊤ := by
      rw [plConstant_translate_sub hbdd xStar]
      exact hpl
    have hinf_g : sInf (Set.range g) = sInf (Set.range f) - f xStar := by
      have hne : (Set.range f).Nonempty := ⟨f xStar, ⟨xStar, rfl⟩⟩
      have hne' : ((fun y ↦ y - f xStar) '' Set.range f).Nonempty :=
        ⟨0, f xStar, ⟨xStar, rfl⟩, sub_self _⟩
      rw [hrange_g]
      refine le_antisymm ?_ ?_
      · rw [le_sub_iff_add_le]
        refine le_csInf hne fun y hy ↦ ?_
        have hmem_g : y - f xStar ∈ (fun z ↦ z - f xStar) '' Set.range f := ⟨y, hy, rfl⟩
        have hle := csInf_le hbdd_g (hrange_g.symm ▸ hmem_g)
        rw [hrange_g] at hle
        linarith
      · refine le_csInf hne' ?_
        rintro _ ⟨y, hy, rfl⟩
        exact sub_le_sub_right (csInf_le hbdd hy) _
    have huniq_g : ∀ z : E, g z = sInf (Set.range g) ↔ z = 0 := by
      intro z
      rw [hinf_g]
      dsimp [g]
      rw [sub_left_inj, huniq (xStar + z), add_eq_left]
    have hg0 : g 0 = 0 := by simp [g]
    have hH_g : TauCeti.hessianOperator g 0 = TauCeti.hessianOperator f xStar := by
      ext v
      apply ext_inner_right ℝ
      intro w
      rw [TauCeti.inner_hessianOperator_left, TauCeti.inner_hessianOperator_left]
      have hfd1 : fderiv ℝ g = fun z ↦ fderiv ℝ f (xStar + z) := by
        ext z u
        have hsub : fderiv ℝ g z = fderiv ℝ (fun y ↦ f (xStar + y)) z :=
          fderiv_sub_const (f xStar)
        rw [hsub]
        have hcomp : (fun y ↦ f (xStar + y)) = fun y ↦ f (y + xStar) := by
          ext y; rw [add_comm]
        rw [hcomp, fderiv_comp_add_right, add_comm]
      rw [hfd1]
      have hcomp2 : (fun z ↦ fderiv ℝ f (xStar + z)) = fun z ↦ fderiv ℝ f (z + xStar) := by
        ext z; rw [add_comm]
      rw [hcomp2, fderiv_comp_add_right, zero_add]
    have hZ_g : ∀ t : ℝ, gibbsPartition g t = gibbsPartition f t := by
      intro t
      have hmp : MeasurePreserving (· + xStar) (volume : Measure E) (volume : Measure E) :=
        measurePreserving_add_right (volume : Measure E) xStar
      have hemb : MeasurableEmbedding (· + xStar) :=
        (Homeomorph.addRight xStar).measurableEmbedding
      rw [gibbsPartition_def, gibbsPartition_def,
        ← hmp.integral_comp hemb (fun x ↦ Real.exp (-f x / t))]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp [g, hxStar, add_comm z xStar]
    have hlim := tendsto_gibbsPartition_div_gaussianHessianPartition_at_zero
      hg_smooth hbdd_g hpl_g huniq_g hg0
    rw [hH_g] at hlim
    refine hlim.congr fun t ↦ ?_
    rw [hZ_g]

/-- **Normalizing constant control** (`Lemma~\ref{lem:normalizing_constant_control}`,
`main.tex:1346–1355`):
$$\lim_{t \to 0^+} \log \frac{Z_t}{\sqrt{\det(2\pi \Sigma_t)}} = 0.$$ -/
theorem tendsto_log_gibbsPartition_div_gaussianHessianPartition
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    (hxStar : f xStar = 0) :
    Tendsto
      (fun t : ℝ ↦
        Real.log (gibbsPartition f t /
          gaussianHessianPartition (TauCeti.hessianOperator f xStar) t))
      (𝓝[>] 0) (𝓝 0) := by
  have hlim := tendsto_gibbsPartition_div_gaussianHessianPartition hf hbdd hpl huniq hxStar
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
  rwa [Real.log_one] at hlog

/-- Quantitative upper bound on $\log(Z_t / \sqrt{\det(2\pi \Sigma_t)})$ under Hessian upper bound
$\nabla^2 f(x_\star) \preceq \beta I$ and Lipschitz Hessian modulus $\rho(r) \le \gamma r$
(`Remark~\ref{rmk:quantitative_normalizing}`, `main.tex:1401–1409`). -/
theorem log_gibbsPartition_div_gaussianHessianPartition_le_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤)
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0)
    (hf0 : f 0 = 0)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hH_ub : ∀ v : E, ⟪v, TauCeti.hessianOperator f 0 v⟫_ℝ ≤ β * ‖v‖ ^ 2)
    (hmod_lip : ∀ r : ℝ, 0 < r → hessianModulus f 0 r ≤ γ * r)
    {t : ℝ} (ht : 0 < t)
    (hsmall : (plConstant f).toReal ^ ((3 : ℝ) / 2) * γ * t ^ ((1 : ℝ) / 2) ≤ 1) :
    let C := (plConstant f).toReal
    let H := TauCeti.hessianOperator f 0
    let d : ℝ := Module.finrank ℝ E
    let η := C ^ ((3 : ℝ) / 2) * γ * t ^ ((1 : ℝ) / 2)
    let R := 2 * Real.sqrt ((d / 2) * Real.log (2 * β * C) + Real.log (2 / η))
    Real.log (gibbsPartition f t / gaussianHessianPartition H t) ≤
      ((1 / 2) * R ^ 3 + 1) * η := by
  intro C H d η R
  have hC : 0 < C := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  have hH_lb : ∀ v : E, C⁻¹ * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ :=
    hessian_lower_bound_of_plConstant_lt_top hf hbdd hpl huniq
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hv₀_norm : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀)
  have hCβ_ge : 1 ≤ β * C := by
    have h1 := (hH_lb v₀).trans (hH_ub v₀)
    have h2 : C⁻¹ ≤ β := le_of_mul_le_mul_right h1 hv₀_norm
    calc (1 : ℝ) = C⁻¹ * C := (inv_mul_cancel₀ hC.ne').symm
      _ ≤ β * C := mul_le_mul_of_nonneg_right h2 hC.le
  have h2βC : 2 ≤ 2 * β * C := by linarith
  have hη_pos : 0 < η := by
    dsimp [η]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hC _) hγ) (Real.rpow_pos_of_pos ht _)
  have hlog1 : 0 ≤ Real.log (2 * β * C) := Real.log_nonneg (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log (2 / η) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hη_pos).mpr (by linarith))
  have harg_pos : 0 < (d / 2) * Real.log (2 * β * C) + Real.log (2 / η) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hd_nonneg : 0 ≤ d / 2 := by dsimp [d]; positivity
    nlinarith
  have hR_pos : 0 < R := mul_pos zero_lt_two (Real.sqrt_pos.mpr harg_pos)
  have hR_sq : R ^ 2 / 4 = (d / 2) * Real.log (2 * β * C) + Real.log (2 / η) := by
    dsimp [R]
    rw [mul_pow, Real.sq_sqrt harg_pos.le]
    ring
  have hZ1_lb : (2 * Real.pi / β) ^ (d / 2) ≤ gaussianHessianPartition H 1 := by
    have hgauss := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (half_pos hβ)
    have hpi_eq : (2 * Real.pi / β) ^ (d / 2) =
        (Real.pi / (β / 2)) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      dsimp [d]
      congr 1
      field_simp
    rw [hpi_eq, ← hgauss, gaussianHessianPartition_def]
    refine integral_mono (integrable_exp_neg_mul_norm_sq (half_pos hβ))
      (integrable_exp_neg_div_two_mul_inner (inv_pos.mpr hC) hH_lb zero_lt_one) fun x ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left (hH_ub x) (show (0 : ℝ) ≤ 1 / (2 * 1) by positivity)
    linarith [show -(β / 2) * ‖x‖ ^ 2 = -((1 / (2 * 1)) * (β * ‖x‖ ^ 2)) by ring]
  let K := (4 * Real.pi * C) ^ (d / 2) / gaussianHessianPartition H 1
  have hK_le : K ≤ (2 * β * C) ^ (d / 2) := by
    dsimp [K]
    have hpos_den : 0 < (2 * Real.pi / β) ^ (d / 2) := Real.rpow_pos_of_pos (by positivity) _
    calc (4 * Real.pi * C) ^ (d / 2) / gaussianHessianPartition H 1
        ≤ (4 * Real.pi * C) ^ (d / 2) / (2 * Real.pi / β) ^ (d / 2) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg (by positivity) _) hpos_den hZ1_lb
      _ = ((4 * Real.pi * C) / (2 * Real.pi / β)) ^ (d / 2) := by
          rw [← Real.div_rpow (by positivity) (by positivity)]
      _ = (2 * β * C) ^ (d / 2) := by
          congr 1
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          have hβne : β ≠ 0 := hβ.ne'
          field_simp
          ring
  have hexp_R : Real.exp (-R ^ 2 / 4) = (2 * β * C) ^ (-(d / 2)) * (η / 2) := by
    have harg : -R ^ 2 / 4 = -(Real.log (2 * β * C) * (d / 2)) + (-Real.log (2 / η)) := by
      linarith [hR_sq, mul_comm (d / 2) (Real.log (2 * β * C))]
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_mul, Real.exp_log (by linarith),
      ← Real.rpow_neg (by linarith), Real.exp_neg, Real.exp_log (div_pos zero_lt_two hη_pos),
      inv_div]
  have hK_tail : K * Real.exp (-R ^ 2 / 4) ≤ η / 2 := by
    calc K * Real.exp (-R ^ 2 / 4)
        ≤ (2 * β * C) ^ (d / 2) * ((2 * β * C) ^ (-(d / 2)) * (η / 2)) :=
          mul_le_mul hK_le hexp_R.le (Real.exp_pos _).le
            (Real.rpow_nonneg (by linarith) _)
      _ = ((2 * β * C) ^ (d / 2) * (2 * β * C) ^ (-(d / 2))) * (η / 2) := by ring
      _ = η / 2 := by
          rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, one_mul]
  let r := R * Real.sqrt (C * t)
  let ε := ((C * R ^ 2) / 2) * hessianModulus f 0 r
  have hr_pos : 0 < r := mul_pos hR_pos (Real.sqrt_pos.mpr (mul_pos hC ht))
  have hε_le : ε ≤ (1 / 2) * R ^ 3 * η := by
    have hmod := hmod_lip r hr_pos
    have h1 : ε ≤ ((C * R ^ 2) / 2) * (γ * r) :=
      mul_le_mul_of_nonneg_left hmod (by positivity)
    refine h1.trans_eq ?_
    dsimp [r, η]
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hC.le ht.le]
    have hC_pow : C * C ^ ((1 : ℝ) / 2) = C ^ ((3 : ℝ) / 2) := by
      rw [show C * C ^ ((1 : ℝ) / 2) = C ^ (1 : ℝ) * C ^ ((1 : ℝ) / 2) by rw [Real.rpow_one],
        ← Real.rpow_add hC]
      norm_num
    calc ((C * R ^ 2) / 2) * (γ * (R * (C ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2))))
        = (1 / 2) * R ^ 3 * ((C * C ^ ((1 : ℝ) / 2)) * γ * t ^ ((1 : ℝ) / 2)) := by ring
      _ = (1 / 2) * R ^ 3 * (C ^ ((3 : ℝ) / 2) * γ * t ^ ((1 : ℝ) / 2)) := by rw [hC_pow]
  obtain ⟨hl_t, hu_t⟩ := gibbsPartition_div_gaussianHessianPartition_bounds_at_zero
    hf hbdd hpl huniq hf0 hR_pos ht
  have hZ_pos : 0 < gibbsPartition f t / gaussianHessianPartition H t := by
    refine lt_of_lt_of_le ?_ hl_t
    have hsub_pos : 0 < 1 - K * Real.exp (-R ^ 2 / 4) := by linarith
    exact mul_pos (Real.exp_pos _) hsub_pos
  have hε_nonneg : 0 ≤ ε :=
    mul_nonneg (by positivity) (hessianModulus_nonneg hf 0 hr_pos)
  calc Real.log (gibbsPartition f t / gaussianHessianPartition H t)
      ≤ Real.log (Real.exp ε + K * Real.exp (-R ^ 2 / 4)) := Real.log_le_log hZ_pos hu_t
    _ ≤ Real.log (Real.exp ε + η / 2) :=
        Real.log_le_log (lt_of_lt_of_le hZ_pos hu_t) (add_le_add le_rfl hK_tail)
    _ = ε + Real.log (1 + (η / 2) * Real.exp (-ε)) := by
        have hfac : Real.exp ε + η / 2 = Real.exp ε * (1 + (η / 2) * Real.exp (-ε)) := by
          calc Real.exp ε + η / 2
              = Real.exp ε + (η / 2) * (Real.exp ε * Real.exp (-ε)) := by
                  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            _ = Real.exp ε * (1 + (η / 2) * Real.exp (-ε)) := by ring
        rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    _ ≤ ε + (η / 2) * Real.exp (-ε) := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (η / 2) * Real.exp (-ε) by positivity)]
    _ ≤ ε + η / 2 := by
        have hexp_le : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε_nonneg)
        nlinarith
    _ ≤ ((1 / 2) * R ^ 3 + 1) * η := by linarith

end NormalizingConstantControl

end Papers.arxiv_2411_11415
