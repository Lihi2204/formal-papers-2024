module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. B. Aleksandrov, V. V. Peller,
   "Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1",
   arXiv:2402.08045, https://arxiv.org/abs/2402.08045. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08045/README.md.
-/

public import PaperLib.Analysis.InnerFunctionRegularity.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic
import TauCeti.Analysis.PDE.PoissonIntegral.Ball

/-!
# $L^p(\mathbb{T})$ Estimates for Sampled Trigonometric Polynomials

This module formalizes Section 3 of A. B. Aleksandrov and V. V. Peller,
*Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1*
(`arXiv:2402.08045`).

## Main declarations

* `Papers.«arxiv-2402.08045».circleLpPow`, `Papers.«arxiv-2402.08045».circleLpQuasinorm`:
  the $L^p(\mathbb{T})$ integral $\int_{\mathbb{T}} \|f\|^p\,dm$ and quasinorm
  $(\int_{\mathbb{T}} \|f\|^p\,dm)^{1/p}$ on `UnitAddCircle` with respect to normalized Haar
  measure.
* `Papers.«arxiv-2402.08045».trigPoly`, `Papers.«arxiv-2402.08045».diskTrigPoly`,
  `Papers.«arxiv-2402.08045».rieszProjPlus`, `Papers.«arxiv-2402.08045».rieszProjStrictPlus`,
  `Papers.«arxiv-2402.08045».rieszProjMinus`, `Papers.«arxiv-2402.08045».dirichletKernelPlus`:
  finite trigonometric polynomials on `UnitAddCircle`, their analytic extensions to $\mathbb{C}$,
  Riesz projections onto frequencies $k \ge 0$, $k > 0$, $k < 0$, and the analytic Dirichlet
  kernel $D_n^+(z) = \sum_{j=0}^{n-1} e^{2\pi i j z}$, together with bridges to
  `Complex.diskIntegralMeanLp` and `Complex.MemDiskHardySpace`.
* `Papers.«arxiv-2402.08045».norm_coeff_le_circleLpQuasinorm`: endpoint coefficient bound
  $\|\widehat{f}(m)\|, \|\widehat{f}(n)\| \le \|f\|_{L^p(\mathbb{T})}$ for trigonometric
  polynomials supported in $[m, n]$ and all $p > 0$.
* `Papers.«arxiv-2402.08045».sampleCoeff`, `Papers.«arxiv-2402.08045».trigPolyOfSamples`,
  `Papers.«arxiv-2402.08045».circleLpQuasinorm_trigPolyOfSamples_le`,
  `Papers.«arxiv-2402.08045».bddAbove_rpow_mul_circleLpQuasinorm_trigPolyOfSamples`,
  `Papers.«arxiv-2402.08045».exists_const_le_rieszProjPlus_div_trigPolyOfSamples`: sampled
  trigonometric polynomials $Q_m(z) = \sum_{k \in \mathbb{Z}} q(k/m) e^{2\pi i k z}$, the uniform
  $L^p(\mathbb{T})$ bound $\|Q_m\|_{L^p(\mathbb{T})} \le m^{1 - 1/p} \|\mathcal{F} q\|_p$,
  boundedness of $m^{1/p - 1} \|Q_m\|_{L^p(\mathbb{T})}$ on $[p_0, 1]$, and the lower bound on
  $\|\mathbb{P}_+ Q_m\|_{L^p(\mathbb{T})} / \|Q_m\|_{L^p(\mathbb{T})}$.

## Source correspondence

* `\label{otsenkitrigpolinomov}`: `norm_coeff_le_circleLpQuasinorm`.
* `\label{Ups}`, `\label{ravnomerno}`: `sampleCoeff`, `trigPolyOfSamples`,
  `circleLpQuasinorm_trigPolyOfSamples_le`.
* `\label{p0}`: `exists_const_rpow_mul_circleLpQuasinorm_trigPolyOfSamples`,
  `bddAbove_rpow_mul_circleLpQuasinorm_trigPolyOfSamples`.
* `\label{rubim}`: `exists_const_le_rieszProjPlus_div_trigPolyOfSamples`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2402_08045

public section

open Complex MeasureTheory Set Filter
open scoped Real FourierTransform ContDiff Topology ENNReal SchwartzMap

/-! ### $L^p(\mathbb{T})$ quasinorm on `UnitAddCircle` -/

/-- The $p$-th power integral $\int_{\mathbb{T}} \|f(t)\|^p\,dt$ on `UnitAddCircle` with respect
to normalized Haar measure. -/
noncomputable def circleLpPow (p : ℝ) (f : UnitAddCircle → ℂ) : ℝ :=
  ∫ t : UnitAddCircle, ‖f t‖ ^ p ∂AddCircle.haarAddCircle

theorem circleLpPow_def (p : ℝ) (f : UnitAddCircle → ℂ) :
    circleLpPow p f = ∫ t : UnitAddCircle, ‖f t‖ ^ p ∂AddCircle.haarAddCircle := by rw [circleLpPow]

/-- The $L^p(\mathbb{T})$ quasinorm $(\int_{\mathbb{T}} \|f(t)\|^p\,dt)^{1/p}$ on
`UnitAddCircle`. -/
noncomputable def circleLpQuasinorm (p : ℝ) (f : UnitAddCircle → ℂ) : ℝ :=
  (circleLpPow p f) ^ (1 / p)

theorem circleLpQuasinorm_def (p : ℝ) (f : UnitAddCircle → ℂ) :
    circleLpQuasinorm p f = (circleLpPow p f) ^ (1 / p) := by rw [circleLpQuasinorm]

/-- The $p$-th power integral on `UnitAddCircle` is nonnegative. -/
theorem circleLpPow_nonneg (p : ℝ) (f : UnitAddCircle → ℂ) : 0 ≤ circleLpPow p f :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- The $L^p(\mathbb{T})$ quasinorm is nonnegative. -/
theorem circleLpQuasinorm_nonneg (p : ℝ) (f : UnitAddCircle → ℂ) :
    0 ≤ circleLpQuasinorm p f :=
  Real.rpow_nonneg (circleLpPow_nonneg p f) (1 / p)

/-- Multiplying a function on `UnitAddCircle` by a scalar `c : ℂ` scales `circleLpPow p` by
`‖c‖ ^ p`. -/
theorem circleLpPow_const_mul (p : ℝ) (c : ℂ) (f : UnitAddCircle → ℂ) :
    circleLpPow p (fun t ↦ c * f t) = ‖c‖ ^ p * circleLpPow p f := by
  simp only [circleLpPow, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
    integral_const_mul]

/-- Multiplying a function on `UnitAddCircle` by `c : ℂ` scales `circleLpQuasinorm p` by `‖c‖`
whenever `p ≠ 0`. -/
theorem circleLpQuasinorm_const_mul {p : ℝ} (hp : p ≠ 0) (c : ℂ) (f : UnitAddCircle → ℂ) :
    circleLpQuasinorm p (fun t ↦ c * f t) = ‖c‖ * circleLpQuasinorm p f := by
  rw [circleLpQuasinorm_def, circleLpQuasinorm_def, circleLpPow_const_mul,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p) (circleLpPow_nonneg p f), one_div,
    Real.rpow_rpow_inv (norm_nonneg c) hp]

/-- Subadditivity of `circleLpPow p` for `0 < p ≤ 1` and $p$-integrable functions. -/
theorem circleLpPow_add_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {f g : UnitAddCircle → ℂ}
    (hf : Integrable (fun t ↦ ‖f t‖ ^ p) AddCircle.haarAddCircle)
    (hg : Integrable (fun t ↦ ‖g t‖ ^ p) AddCircle.haarAddCircle) :
    circleLpPow p (f + g) ≤ circleLpPow p f + circleLpPow p g := by
  rw [circleLpPow, circleLpPow, circleLpPow, ← integral_add hf hg]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (hf.add hg) (ae_of_all _ fun t ↦
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hp0.le).trans
        (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hp0.le hp1))

/-- The $p$-triangle inequality for `circleLpQuasinorm` when `0 < p ≤ 1`. -/
theorem circleLpQuasinorm_rpow_add_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f g : UnitAddCircle → ℂ}
    (hf : Integrable (fun t ↦ ‖f t‖ ^ p) AddCircle.haarAddCircle)
    (hg : Integrable (fun t ↦ ‖g t‖ ^ p) AddCircle.haarAddCircle) :
    (circleLpQuasinorm p (f + g)) ^ p ≤
      (circleLpQuasinorm p f) ^ p + (circleLpQuasinorm p g) ^ p := by
  simp only [circleLpQuasinorm, one_div, Real.rpow_inv_rpow (circleLpPow_nonneg p _) hp0.ne']
  exact circleLpPow_add_le hp0 hp1 hf hg

/-- Multiplying by a Fourier character `fourier k` preserves `circleLpPow p`. -/
theorem circleLpPow_fourier_mul (p : ℝ) (k : ℤ) (f : UnitAddCircle → ℂ) :
    circleLpPow p (fun t ↦ fourier k t * f t) = circleLpPow p f := by
  simp only [circleLpPow, norm_mul, fourier_apply, Circle.norm_coe, one_mul]

/-- Multiplying by a Fourier character `fourier k` preserves `circleLpQuasinorm p`. -/
theorem circleLpQuasinorm_fourier_mul (p : ℝ) (k : ℤ) (f : UnitAddCircle → ℂ) :
    circleLpQuasinorm p (fun t ↦ fourier k t * f t) = circleLpQuasinorm p f := by
  simp only [circleLpQuasinorm, circleLpPow_fourier_mul]

/-- Circle reflection `t ↦ -t` preserves `circleLpPow p`. -/
theorem circleLpPow_comp_neg (p : ℝ) (f : UnitAddCircle → ℂ) :
    circleLpPow p (fun t ↦ f (-t)) = circleLpPow p f :=
  integral_neg_eq_self (fun t ↦ ‖f t‖ ^ p) AddCircle.haarAddCircle

/-- Circle reflection `t ↦ -t` preserves `circleLpQuasinorm p`. -/
theorem circleLpQuasinorm_comp_neg (p : ℝ) (f : UnitAddCircle → ℂ) :
    circleLpQuasinorm p (fun t ↦ f (-t)) = circleLpQuasinorm p f := by
  simp only [circleLpQuasinorm, circleLpPow_comp_neg]

/-! ### Trigonometric polynomials, Riesz projections, and Hardy-space bridge -/

/-- The trigonometric polynomial on `UnitAddCircle` with finitely supported Fourier coefficients
`c : ℤ →₀ ℂ`. -/
noncomputable def trigPoly (c : ℤ →₀ ℂ) (z : UnitAddCircle) : ℂ :=
  c.sum fun k a ↦ a * fourier k z

theorem trigPoly_def (c : ℤ →₀ ℂ) :
    trigPoly c = fun z ↦ c.sum fun k a ↦ a * fourier k z := by ext z; rw [trigPoly]

@[simp]
theorem trigPoly_apply (c : ℤ →₀ ℂ) (z : UnitAddCircle) :
    trigPoly c z = c.sum fun k a ↦ a * fourier k z := by rw [trigPoly]

theorem trigPoly_zero (z : UnitAddCircle) : trigPoly 0 z = 0 := by simp [trigPoly]

theorem continuous_trigPoly (c : ℤ →₀ ℂ) : Continuous (trigPoly c) := by
  simp_rw [trigPoly_def, Finsupp.sum]
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (fourier k).continuous

/-- The Riesz projection $\mathbb{P}_+$ restricting coefficients to frequencies $k \ge 0$. -/
noncomputable def rieszProjPlus (c : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  c.filter fun k ↦ 0 ≤ k

theorem rieszProjPlus_def (c : ℤ →₀ ℂ) :
    rieszProjPlus c = c.filter fun k ↦ 0 ≤ k := by rw [rieszProjPlus]

@[simp]
theorem rieszProjPlus_apply (c : ℤ →₀ ℂ) (k : ℤ) :
    rieszProjPlus c k = if 0 ≤ k then c k else 0 := by rw [rieszProjPlus, Finsupp.filter_apply]

/-- The strict analytic Riesz projection $\mathbb{P}^+$ restricting coefficients to $k > 0$. -/
noncomputable def rieszProjStrictPlus (c : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  c.filter fun k ↦ 0 < k

theorem rieszProjStrictPlus_def (c : ℤ →₀ ℂ) :
    rieszProjStrictPlus c = c.filter fun k ↦ 0 < k := by rw [rieszProjStrictPlus]

@[simp]
theorem rieszProjStrictPlus_apply (c : ℤ →₀ ℂ) (k : ℤ) :
    rieszProjStrictPlus c k = if 0 < k then c k else 0 := by
  rw [rieszProjStrictPlus, Finsupp.filter_apply]

/-- The co-analytic Riesz projection $\mathbb{P}_-$ restricting coefficients to $k < 0$. -/
noncomputable def rieszProjMinus (c : ℤ →₀ ℂ) : ℤ →₀ ℂ :=
  c.filter fun k ↦ k < 0

theorem rieszProjMinus_def (c : ℤ →₀ ℂ) :
    rieszProjMinus c = c.filter fun k ↦ k < 0 := by rw [rieszProjMinus]

@[simp]
theorem rieszProjMinus_apply (c : ℤ →₀ ℂ) (k : ℤ) :
    rieszProjMinus c k = if k < 0 then c k else 0 := by rw [rieszProjMinus, Finsupp.filter_apply]

/-- The analytic Dirichlet kernel $D_n^+(z) = \sum_{j=0}^{n-1} e^{2\pi i j z}$ on
`UnitAddCircle`. -/
noncomputable def dirichletKernelPlus (n : ℕ) (z : UnitAddCircle) : ℂ :=
  ∑ j ∈ Finset.range n, fourier (j : ℤ) z

theorem dirichletKernelPlus_def (n : ℕ) :
    dirichletKernelPlus n = fun z ↦ ∑ j ∈ Finset.range n, fourier (j : ℤ) z := by
  ext z; rw [dirichletKernelPlus]

@[simp]
theorem dirichletKernelPlus_apply (n : ℕ) (z : UnitAddCircle) :
    dirichletKernelPlus n z = ∑ j ∈ Finset.range n, fourier (j : ℤ) z := by
  rw [dirichletKernelPlus]

/-- The `k`-th Fourier coefficient of `trigPoly c` is `c k`. -/
theorem fourierCoeff_trigPoly (c : ℤ →₀ ℂ) (k : ℤ) : fourierCoeff (trigPoly c) k = c k := by
  have hsum : trigPoly c = ∑ j ∈ c.support, fun z : UnitAddCircle ↦ c j * fourier j z := by
    ext z; simp [trigPoly, Finsupp.sum]
  rw [hsum, fourierCoeff.sum _ _ fun j _ ↦
    ((fourier j).continuous.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  simp only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · exact (not_not.mp h).symm

private lemma fourier_natCast_eq_pow (j : ℕ) (z : UnitAddCircle) :
    fourier (j : ℤ) z = (fourier 1 z) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private lemma circleMap_two_pi_mul_eq_fourier (t : ℝ) :
    circleMap 0 1 (2 * π * t) = fourier 1 (t : UnitAddCircle) := by
  rw [circleMap_zero, ofReal_one, one_mul, fourier_coe_apply]
  congr 1; push_cast; ring

/-- The analytic polynomial on $\mathbb{C}$ corresponding to nonnegative Fourier coefficients
`c : ℤ →₀ ℂ`. -/
noncomputable def diskTrigPoly (c : ℤ →₀ ℂ) (w : ℂ) : ℂ :=
  c.sum fun k a ↦ a * w ^ k.toNat

theorem diskTrigPoly_def (c : ℤ →₀ ℂ) :
    diskTrigPoly c = fun w ↦ c.sum fun k a ↦ a * w ^ k.toNat := by ext w; rw [diskTrigPoly]

@[simp]
theorem diskTrigPoly_apply (c : ℤ →₀ ℂ) (w : ℂ) :
    diskTrigPoly c w = c.sum fun k a ↦ a * w ^ k.toNat := by rw [diskTrigPoly]

theorem analyticOnNhd_diskTrigPoly (c : ℤ →₀ ℂ) :
    AnalyticOnNhd ℂ (diskTrigPoly c) univ := fun w _ ↦ by
  simp_rw [diskTrigPoly_def]
  exact Finset.analyticAt_fun_sum c.support fun k _ ↦
    analyticAt_const.mul (analyticAt_id.pow k.toNat)

theorem continuous_diskTrigPoly (c : ℤ →₀ ℂ) : Continuous (diskTrigPoly c) :=
  continuous_iff_continuousAt.mpr fun w ↦
    (analyticOnNhd_diskTrigPoly c w (mem_univ w)).continuousAt

theorem diskTrigPoly_fourier_one {c : ℤ →₀ ℂ} (hc : ∀ k ∈ c.support, 0 ≤ k) (z : UnitAddCircle) :
    diskTrigPoly c (fourier 1 z) = trigPoly c z := by
  simp only [diskTrigPoly_apply, trigPoly_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [← fourier_natCast_eq_pow, Int.toNat_of_nonneg (hc k hk)]

private lemma circleAverage_eq_integral_haarAddCircle (g : ℂ → ℝ) :
    Real.circleAverage g 0 1 =
      ∫ z : UnitAddCircle, g (fourier 1 z) ∂AddCircle.haarAddCircle := by
  rw [Real.circleAverage_def, smul_eq_mul]
  have hcov := intervalIntegral.integral_comp_mul_left
    (fun θ ↦ g (circleMap 0 1 θ)) Real.two_pi_pos.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul, circleMap_two_pi_mul_eq_fourier] at hcov
  have hint :=
    UnitAddCircle.intervalIntegral_preimage 0 fun z : UnitAddCircle ↦ g (fourier 1 z)
  rw [zero_add] at hint
  rw [← hcov, hint, AddCircle.integral_haarAddCircle, inv_one, one_smul]

/-- Express `Complex.diskIntegralMeanLp` in terms of `Real.circleAverage`. -/
theorem diskIntegralMeanLp_eq_circleAverage_rpow (p r : ℝ) (f : ℂ → ℂ) :
    Complex.diskIntegralMeanLp p r f =
      (Real.circleAverage (fun w ↦ ‖f w‖ ^ p) 0 r) ^ (1 / p) := by
  rw [Complex.diskIntegralMeanLp_def, Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [circleMap_zero]

/-- On the unit circle (`r = 1`), the canonical Hardy mean `Complex.diskIntegralMeanLp` of an
analytic polynomial `diskTrigPoly c` agrees identically with `circleLpQuasinorm`. -/
theorem diskIntegralMeanLp_one_diskTrigPoly (p : ℝ) {c : ℤ →₀ ℂ}
    (hc : ∀ k ∈ c.support, 0 ≤ k) :
    Complex.diskIntegralMeanLp p 1 (diskTrigPoly c) = circleLpQuasinorm p (trigPoly c) := by
  rw [diskIntegralMeanLp_eq_circleAverage_rpow, circleAverage_eq_integral_haarAddCircle,
    circleLpQuasinorm_def, circleLpPow_def]
  congr 2; ext z; rw [diskTrigPoly_fourier_one hc z]

private lemma subharmonicOn_norm_rpow_of_analyticOnNhd {p : ℝ} (hp : 0 < p) {P : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hP : AnalyticOnNhd ℂ P U) :
    TauCeti.SubharmonicOn (fun z ↦ ‖P z‖ ^ p) U := by
  refine ⟨(hP.continuousOn.norm).rpow_const fun _ _ ↦ Or.inr hp.le, fun x hx ↦ ?_⟩
  by_cases hPx : P x = 0
  · refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    rw [hPx, norm_zero, Real.zero_rpow hp.ne', setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  · obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp
      ((hU.eventually_mem hx).and ((hP x hx).continuousAt.eventually_ne hPx))
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr
    have hrU : Metric.closedBall x r ⊆ Metric.ball x δ :=
      Metric.closedBall_subset_ball (hr.2.trans (half_lt_self hδ))
    have hlog_harm :
        InnerProductSpace.HarmonicOnNhd (fun y ↦ Real.log ‖P y‖) (Metric.closedBall x r) :=
      fun y hy ↦ (hP y (hδball (hrU hy)).1).harmonicAt_log_norm (hδball (hrU hy)).2
    have hmean : ⨍ y in Metric.ball x r, Real.log ‖P y‖ = Real.log ‖P x‖ :=
      hlog_harm.setAverage_ball_eq hr.1
    have hcont_log : ContinuousOn (fun y ↦ Real.log ‖P y‖) (Metric.closedBall x r) :=
      ContinuousOn.log
        (fun y hy ↦ (hP y (hδball (hrU hy)).1).continuousAt.continuousWithinAt.norm)
        fun y hy ↦ norm_ne_zero_iff.mpr (hδball (hrU hy)).2
    have hjensen := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
      (Metric.measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne
      (ae_of_all _ fun _ ↦ mem_univ _)
      ((((continuousOn_const (c := p)).mul hcont_log).integrableOn_compact
        (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall)
      (((Real.continuous_exp.continuousOn.comp ((continuousOn_const (c := p)).mul hcont_log)
        fun _ _ ↦ mem_univ _).integrableOn_compact
        (isCompact_closedBall x r)).mono_set Metric.ball_subset_closedBall)
    simp only [Pi.mul_apply] at hjensen
    have hscale : (⨍ y in Metric.ball x r, p * Real.log ‖P y‖) = p * Real.log ‖P x‖ := by
      simp only [setAverage_eq, integral_const_mul, smul_eq_mul]
      simp only [setAverage_eq, smul_eq_mul] at hmean
      rw [← hmean]; ring
    have hlhs : Real.exp (⨍ y in Metric.ball x r, p * Real.log ‖P y‖) = ‖P x‖ ^ p := by
      rw [hscale, mul_comm, Real.rpow_def_of_pos (norm_pos_iff.mpr hPx)]
    have hrhs : (⨍ y in Metric.ball x r, Real.exp (p * Real.log ‖P y‖)) =
        ⨍ y in Metric.ball x r, ‖P y‖ ^ p :=
      setAverage_congr_fun measurableSet_ball (ae_of_all _ fun y hy ↦ by
        rw [mul_comm p, ← Real.rpow_def_of_pos
          (norm_pos_iff.mpr (hδball (hrU (Metric.ball_subset_closedBall hy))).2)])
    rwa [hlhs, hrhs] at hjensen

/-- Hardy monotonicity of circular $L^p$ integral means for holomorphic functions on the disc
continuous up to the boundary. -/
theorem diskIntegralMeanLp_le_one_of_analyticOnNhd {p r : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {P : ℂ → ℂ} (hP : AnalyticOnNhd ℂ P (Metric.ball 0 1))
    (hPc : ContinuousOn P (Metric.closedBall 0 1)) :
    Complex.diskIntegralMeanLp p r P ≤ Complex.diskIntegralMeanLp p 1 P := by
  rcases hr1.eq_or_lt with rfl | hr1_lt
  · rfl
  let u : ℂ → ℝ := fun z ↦ ‖P z‖ ^ p
  have huc : ContinuousOn u (Metric.closedBall 0 1) :=
    hPc.norm.rpow_const fun _ _ ↦ Or.inr hp.le
  obtain ⟨h, hh, hhc, hhu⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (huc.mono Metric.sphere_subset_closedBall)
  have hle : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, u z ≤ h z :=
    (subharmonicOn_norm_rpow_of_analyticOnNhd hp Metric.isOpen_ball hP).le_of_le_sphere
      huc hh hhc fun z hz ↦ (hhu hz).ge
  have h01 : h 0 = Real.circleAverage u 0 1 := by
    have hcl : InnerProductSpace.HarmonicContOnCl h (Metric.ball 0 |1|) := by
      rw [abs_one]; exact ⟨hh, closure_ball (0 : ℂ) one_ne_zero ▸ hhc⟩
    rw [← hcl.circleAverage_eq]
    exact Real.circleAverage_congr_sphere fun z hz ↦ hhu (by simpa [abs_one] using hz)
  have havg_r : Real.circleAverage u 0 r ≤ Real.circleAverage u 0 1 := by
    rw [← h01]
    rcases hr0.eq_or_lt with rfl | hrpos
    · rw [Real.circleAverage_zero]
      exact hle 0 (Metric.mem_closedBall_self zero_le_one)
    · have hsub_r : Metric.sphere (0 : ℂ) |r| ⊆ Metric.closedBall 0 1 := by
        rw [abs_of_pos hrpos]
        exact Metric.sphere_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr1)
      have hharm_r : InnerProductSpace.HarmonicOnNhd h (Metric.closedBall 0 |r|) := by
        rw [abs_of_pos hrpos]; exact hh.mono (Metric.closedBall_subset_ball hr1_lt)
      calc Real.circleAverage u 0 r
          ≤ Real.circleAverage h 0 r := Real.circleAverage_mono
            ((huc.mono hsub_r).circleIntegrable') ((hhc.mono hsub_r).circleIntegrable')
            fun z hz ↦ hle z (hsub_r hz)
        _ = h 0 := hharm_r.circleAverage_eq
  rw [diskIntegralMeanLp_eq_circleAverage_rpow, diskIntegralMeanLp_eq_circleAverage_rpow]
  exact Real.rpow_le_rpow
    (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    havg_r (one_div_nonneg.mpr hp.le)

/-- For an analytic trigonometric polynomial `diskTrigPoly c` (`∀ k ∈ c.support, 0 ≤ k`) and
`0 ≤ r ≤ 1`,
`Complex.diskIntegralMeanLp p r (diskTrigPoly c) ≤ circleLpQuasinorm p (trigPoly c)`. -/
theorem diskIntegralMeanLp_diskTrigPoly_le {p r : ℝ} (hp : 0 < p) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {c : ℤ →₀ ℂ} (hc : ∀ k ∈ c.support, 0 ≤ k) :
    Complex.diskIntegralMeanLp p r (diskTrigPoly c) ≤ circleLpQuasinorm p (trigPoly c) :=
  (diskIntegralMeanLp_le_one_of_analyticOnNhd hp hr0 hr1
    ((analyticOnNhd_diskTrigPoly c).mono (subset_univ _))
    (continuous_diskTrigPoly c).continuousOn).trans_eq
    (diskIntegralMeanLp_one_diskTrigPoly p hc)

/-- Every analytic polynomial `diskTrigPoly c` belongs to the canonical Hardy space
`Complex.MemDiskHardySpace (diskTrigPoly c) p` for every `p > 0`. -/
theorem memDiskHardySpace_diskTrigPoly {p : ℝ} (hp : 0 < p) (c : ℤ →₀ ℂ) :
    Complex.MemDiskHardySpace (diskTrigPoly c) p :=
  ⟨(analyticOnNhd_diskTrigPoly c).differentiableOn.mono (subset_univ _), hp,
    Complex.diskIntegralMeanLp p 1 (diskTrigPoly c),
    Complex.diskIntegralMeanLp_nonneg p 1 (diskTrigPoly c), fun _ hr ↦
      diskIntegralMeanLp_le_one_of_analyticOnNhd hp hr.1 hr.2.le
        ((analyticOnNhd_diskTrigPoly c).mono (subset_univ _))
        (continuous_diskTrigPoly c).continuousOn⟩

/-! ### Endpoint coefficient bounds (`\label{otsenkitrigpolinomov}`) -/

private lemma eq_zero_of_circleLpPow_eq_zero {p : ℝ} (hp : 0 < p) {g : UnitAddCircle → ℂ}
    (hg : Continuous g) (h0 : circleLpPow p g = 0) : g = 0 := by
  have hpc : Continuous fun z : UnitAddCircle ↦ ‖g z‖ ^ p :=
    hg.norm.rpow_const fun _ ↦ Or.inr hp.le
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    (hpc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h0
  exact funext fun z ↦ norm_eq_zero.1 <| (Real.rpow_eq_zero (norm_nonneg _) hp.ne').1 <|
    congrFun ((hpc.ae_eq_iff_eq AddCircle.haarAddCircle continuous_zero).1 hae) z

private lemma norm_eval_zero_le_circleLpQuasinorm_poly {p : ℝ} (hp : 0 < p) (N : ℕ)
    (a : ℕ → ℂ) :
    ‖a 0‖ ≤ circleLpQuasinorm p fun z : UnitAddCircle ↦
      ∑ j ∈ Finset.range (N + 1), a j * fourier (j : ℤ) z := by
  by_cases ha0 : a 0 = 0
  · simp [ha0, circleLpQuasinorm_nonneg]
  let P : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range (N + 1), a j * w ^ j
  have hP0 : P 0 = a 0 := by
    simp only [P]
    rw [Finset.sum_eq_single 0 (fun j _ hj0 ↦ by simp [zero_pow hj0]) (by simp)]; simp
  have hP_an : AnalyticOnNhd ℂ P (Metric.closedBall 0 |1|) := fun w _ ↦
    Finset.analyticAt_fun_sum (Finset.range (N + 1)) fun j _ ↦
      analyticAt_const.mul (analyticAt_id.pow j)
  have hjensen := hP_an.circleAverage_log_norm (hP0 ▸ ha0)
  have hdiv_nonneg : 0 ≤ ∑ᶠ u, MeromorphicOn.divisor P (Metric.closedBall 0 |1|) u *
      Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |1|
    · by_cases hu0 : u = 0
      · simp [hu0]
      · simp only [abs_one, Metric.mem_closedBall, dist_zero_right] at hu
        refine mul_nonneg (Int.cast_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hP_an u))
          (Real.log_nonneg ?_)
        rw [one_mul, zero_sub, norm_neg]; exact (one_le_inv₀ (norm_pos_iff.2 hu0)).2 hu
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hlog_le : Real.log ‖a 0‖ ≤
      ∫ z : UnitAddCircle, Real.log ‖P (fourier 1 z)‖ ∂AddCircle.haarAddCircle := by
    rw [← circleAverage_eq_integral_haarAddCircle (fun w ↦ Real.log ‖P w‖), hjensen, hP0]
    linarith
  let f : UnitAddCircle → ℂ := fun z ↦ ∑ j ∈ Finset.range (N + 1), a j * fourier (j : ℤ) z
  have hfP (z : UnitAddCircle) : f z = P (fourier 1 z) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [fourier_natCast_eq_pow]
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (fourier (j : ℤ)).continuous
  set I : ℝ := circleLpPow p f
  have hI_pos : 0 < I := by
    refine (circleLpPow_nonneg p f).lt_of_ne' fun hI0 ↦ ha0 ?_
    have hzero := eq_zero_of_circleLpPow_eq_zero hp hf_cont hI0
    let c₀ : ℤ →₀ ℂ := (Finset.range (N + 1)).sum fun j ↦ Finsupp.single (j : ℤ) (a j)
    have hfc₀ : f = trigPoly c₀ := by
      ext z
      have hsum : ∀ s : Finset ℕ,
          trigPoly (s.sum fun j ↦ Finsupp.single (j : ℤ) (a j)) z =
            ∑ j ∈ s, a j * fourier (j : ℤ) z := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih, trigPoly_apply,
            Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
            trigPoly_apply]
          simp
      exact (hsum (Finset.range (N + 1))).symm
    have hcoeff : fourierCoeff f 0 = a 0 := by
      rw [hfc₀, fourierCoeff_trigPoly]
      simp only [c₀, Finset.sum_apply', Finsupp.single_apply, Int.ofNat_eq_zero]
      rw [Finset.sum_eq_single 0 (fun j _ hj0 ↦ by simp [hj0]) (by simp)]; simp
    rw [← hcoeff, hzero]; simp [fourierCoeff]
  have hint_pow : Integrable (fun z : UnitAddCircle ↦ ‖f z‖ ^ p) AddCircle.haarAddCircle :=
    ((hf_cont.norm).rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hint_log_Ioc : IntervalIntegrable (fun t : ℝ ↦ Real.log ‖f (t : UnitAddCircle)‖)
      volume 0 1 := by
    have hci : CircleIntegrable (fun w ↦ Real.log ‖P w‖) 0 1 :=
      (hP_an.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    have h1 := hci.comp_mul_left (c := 2 * π)
    rw [zero_div, div_self Real.two_pi_pos.ne'] at h1
    exact h1.congr fun t _ ↦ by rw [hfP, circleMap_two_pi_mul_eq_fourier]
  have hae_ne : ∀ᵐ z ∂AddCircle.haarAddCircle, f z ≠ 0 := by
    let Q : Polynomial ℂ := ∑ j ∈ Finset.range (N + 1), Polynomial.C (a j) * Polynomial.X ^ j
    have hQP (w : ℂ) : Q.eval w = P w := by
      dsimp only [Q, P]; rw [← Polynomial.coe_evalRingHom, map_sum]; simp
    have hQ0 : Q ≠ 0 := fun hQ ↦ ha0 <| by
      have h0 : Q.eval 0 = 0 := by simp [hQ]
      rwa [hQP, hP0] at h0
    have hroots : ({w : ℂ | P w = 0}).Finite :=
      (Q.roots.toFinset.finite_toSet).subset fun w hw ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ0,
          Polynomial.IsRoot, hQP]; exact hw
    have hinj : Function.Injective (fun z : UnitAddCircle ↦ fourier 1 z) :=
      fun _ _ hz ↦ AddCircle.injective_toCircle one_ne_zero
        (Circle.coe_inj.1 (by simpa only [fourier_one] using hz))
    have hfin : ({z : UnitAddCircle | f z = 0}).Finite :=
      (hroots.preimage hinj.injOn).subset fun z hz ↦ by simpa [hfP] using hz
    have hnull : NullSingletonClass (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
      refine ⟨fun z ↦ ?_⟩
      rw [hhaar, ← (UnitAddCircle.measurePreserving_mk 0).measure_preimage
        (measurableSet_singleton z).nullMeasurableSet,
        Measure.restrict_apply (AddCircle.measurable_mk' (measurableSet_singleton z))]
      have hsub : Set.Subsingleton
          ((((↑) : ℝ → UnitAddCircle) ⁻¹' {z}) ∩ Set.Ioc 0 (0 + 1)) := by
        intro t₁ ht₁ t₂ ht₂
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
          (QuotientAddGroup.eq.1 (ht₁.1.trans ht₂.1.symm))
        rw [zsmul_eq_mul, mul_one] at hk; rw [zero_add] at ht₁ ht₂
        have hkabs : |(k : ℝ)| < 1 := by
          rw [hk]; exact abs_lt.2 ⟨by linarith [ht₁.2.2, ht₂.2.1], by linarith [ht₁.2.1, ht₂.2.2]⟩
        have hk_lt : -(1 : ℤ) < k ∧ k < 1 := by exact_mod_cast abs_lt.1 hkabs
        have hk0 : (k : ℝ) = 0 := by exact_mod_cast (by omega : k = 0)
        linarith
      exact hsub.countable.measure_zero volume
    let _ := hnull
    exact measure_mono_null (fun _ hz ↦ not_not.1 hz)
      (hfin.countable.measure_zero AddCircle.haarAddCircle)
  have hint_log_circle : Integrable (fun z : UnitAddCircle ↦ Real.log ‖P (fourier 1 z)‖)
      AddCircle.haarAddCircle := by
    rw [show (fun z : UnitAddCircle ↦ Real.log ‖P (fourier 1 z)‖) =
        fun z : UnitAddCircle ↦ Real.log ‖f z‖ from funext fun z ↦ by rw [hfP]]
    have hmeas : Measurable (fun z : UnitAddCircle ↦ Real.log ‖f z‖) :=
      Real.measurable_log.comp hf_cont.norm.measurable
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hhaar, ← (UnitAddCircle.measurePreserving_mk 0).map_eq, zero_add,
      hasFiniteIntegral_iff_eNorm,
      lintegral_map' hmeas.eNorm.aemeasurable AddCircle.measurable_mk'.aemeasurable]
    simpa [← hasFiniteIntegral_iff_eNorm] using
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint_log_Ioc |>.2
  have hpointwise : (fun z : UnitAddCircle ↦ p * Real.log ‖P (fourier 1 z)‖ - Real.log I) ≤ᵐ[
      AddCircle.haarAddCircle] fun z : UnitAddCircle ↦ ‖f z‖ ^ p / I - 1 := by
    filter_upwards [hae_ne] with z hz
    have hfz : 0 < ‖f z‖ := norm_pos_iff.2 hz
    exact (show p * Real.log ‖P (fourier 1 z)‖ - Real.log I = Real.log (‖f z‖ ^ p / I) by
      rw [← hfP, Real.log_div (Real.rpow_pos_of_pos hfz p).ne' hI_pos.ne',
        Real.log_rpow hfz]) ▸
      Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hfz p) hI_pos)
  have hint_bound : p * ∫ z : UnitAddCircle, Real.log ‖P (fourier 1 z)‖ ∂AddCircle.haarAddCircle -
      Real.log I ≤ 0 := by
    have h1 := integral_mono_ae ((hint_log_circle.const_mul p).sub (integrable_const _))
      ((hint_pow.div_const I).sub (integrable_const _)) hpointwise
    have hI_eq : ∫ z : UnitAddCircle, ‖f z‖ ^ p ∂AddCircle.haarAddCircle = I := rfl
    simp only [Pi.sub_apply] at h1
    rw [integral_sub (hint_log_circle.const_mul p) (integrable_const _), integral_const_mul,
      integral_sub (hint_pow.div_const I) (integrable_const _), integral_div, hI_eq,
      integral_const, probReal_univ, one_smul, integral_const, probReal_univ, one_smul,
      div_self hI_pos.ne', sub_self] at h1
    exact h1
  have hlog_I : Real.log ‖a 0‖ ≤ Real.log (I ^ (1 / p)) := by
    rw [Real.log_rpow hI_pos, one_div, inv_mul_eq_div, le_div_iff₀' hp]
    linarith [mul_le_mul_of_nonneg_left hlog_le hp.le]
  rw [circleLpQuasinorm, ← Real.exp_log (norm_pos_iff.2 ha0),
    ← Real.exp_log (Real.rpow_pos_of_pos hI_pos (1 / p))]
  exact Real.exp_le_exp.2 hlog_I

private lemma norm_lower_coeff_le_circleLpQuasinorm {p : ℝ} (hp : 0 < p) {c : ℤ →₀ ℂ} {m n : ℤ}
    (hmn : m ≤ n) (hc : ∀ k ∈ c.support, k ∈ Set.Icc m n) :
    ‖c m‖ ≤ circleLpQuasinorm p (trigPoly c) := by
  let N : ℕ := (n - m).toNat
  have hN : (N : ℤ) = n - m := Int.toNat_of_nonneg (sub_nonneg.2 hmn)
  have hc_sub : c.support ⊆ Finset.Icc m n := fun k hk ↦ Finset.mem_Icc.2 (hc k hk)
  let a : ℕ → ℂ := fun j ↦ c (m + j)
  have heq (z : UnitAddCircle) :
      (∑ j ∈ Finset.range (N + 1), a j * fourier (j : ℤ) z) =
        fourier (-m) z * trigPoly c z := by
    rw [trigPoly_apply, Finsupp.sum, Finset.sum_subset hc_sub
      (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.1 hk]), Finset.mul_sum]
    refine Finset.sum_nbij' (fun j : ℕ ↦ m + (j : ℤ)) (fun k : ℤ ↦ (k - m).toNat)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ by simp) (fun k hk ↦ ?_) (fun j _ ↦ ?_)
    · rw [Finset.mem_range, Nat.lt_succ_iff] at hj
      have hjZ : (j : ℤ) ≤ n - m := hN ▸ Int.ofNat_le.2 hj
      exact Finset.mem_Icc.2 ⟨le_add_of_nonneg_right (Int.natCast_nonneg j), by linarith⟩
    · rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range, Nat.lt_succ_iff, ← Int.ofNat_le, hN,
        Int.toNat_of_nonneg (sub_nonneg.2 hk.1)]
      linarith
    · rw [Finset.mem_Icc] at hk; rw [Int.toNat_of_nonneg (sub_nonneg.2 hk.1)]; abel
    · dsimp only [a]; rw [mul_left_comm, ← fourier_add]; congr 2; abel
  have hbound := norm_eval_zero_le_circleLpQuasinorm_poly hp N a
  dsimp only [a] at hbound; rw [Nat.cast_zero, add_zero] at hbound
  rw [show (fun z : UnitAddCircle ↦ ∑ j ∈ Finset.range (N + 1), a j * fourier (j : ℤ) z) =
      fun z ↦ fourier (-m) z * trigPoly c z from funext heq] at hbound
  exact hbound.trans_eq (circleLpQuasinorm_fourier_mul p (-m) (trigPoly c))

/-- **Endpoint coefficient bound** (`\label{otsenkitrigpolinomov}`): for any `p > 0` and any
trigonometric polynomial `trigPoly c` supported in `[m, n]`, both endpoint coefficients satisfy
`‖c m‖ ≤ circleLpQuasinorm p (trigPoly c)` and `‖c n‖ ≤ circleLpQuasinorm p (trigPoly c)`. -/
theorem norm_coeff_le_circleLpQuasinorm {p : ℝ} (hp : 0 < p) {c : ℤ →₀ ℂ} {m n : ℤ}
    (hmn : m ≤ n) (hc : ∀ k ∈ c.support, k ∈ Set.Icc m n) :
    ‖c m‖ ≤ circleLpQuasinorm p (trigPoly c) ∧ ‖c n‖ ≤ circleLpQuasinorm p (trigPoly c) := by
  refine ⟨norm_lower_coeff_le_circleLpQuasinorm hp hmn hc, ?_⟩
  let negEmb : ℤ ↪ ℤ := ⟨Neg.neg, neg_injective⟩
  let c' : ℤ →₀ ℂ := c.embDomain negEmb
  have hc'_apply (k : ℤ) : c' k = c (-k) := by
    have h1 := Finsupp.embDomain_apply_self negEmb c (-k)
    dsimp only [c', negEmb, Function.Embedding.coeFn_mk] at h1; rwa [neg_neg] at h1
  have hc'_supp : ∀ k ∈ c'.support, k ∈ Set.Icc (-n) (-m) := by
    intro k hk
    rw [Finsupp.mem_support_iff, hc'_apply, ← Finsupp.mem_support_iff] at hk
    exact ⟨by linarith [(hc (-k) hk).2], by linarith [(hc (-k) hk).1]⟩
  have htrig : trigPoly c' = fun z ↦ trigPoly c (-z) := by
    ext z; simp only [trigPoly_apply, c', Finsupp.sum_embDomain]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [negEmb, Function.Embedding.coeFn_mk, fourier_apply, neg_smul, smul_neg]
  have hlow := norm_lower_coeff_le_circleLpQuasinorm hp (neg_le_neg hmn) hc'_supp
  rwa [hc'_apply, neg_neg, htrig, circleLpQuasinorm_comp_neg] at hlow

/-! ### Sampled trigonometric polynomials (`\label{Ups}`) and Theorems 3.1, 3.2, 3.3 -/

lemma finite_support_sample (q : ℝ → ℂ) (hq : HasCompactSupport q) (m : ℕ) (hm : 0 < m) :
    (Function.support fun k : ℤ ↦ q ((k : ℝ) / (m : ℝ))).Finite := by
  obtain ⟨R, hR⟩ := hq.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R₀ : ℝ := max R 0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine (Finset.finite_toSet (Finset.Icc (-(⌈R₀ * m⌉₊ : ℤ)) (⌈R₀ * m⌉₊ : ℤ))).subset
    fun k hk ↦ ?_
  have h1 := Metric.mem_closedBall.mp (hR (subset_tsupport q hk))
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos] at h1
  have hceil : |(k : ℝ)| ≤ (⌈R₀ * m⌉₊ : ℝ) :=
    (h1.trans (mul_le_mul_of_nonneg_right (le_max_left R 0) hm_pos.le)).trans (Nat.le_ceil _)
  have hcast := abs_le.mp hceil
  exact Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by exact_mod_cast hcast.1, by exact_mod_cast hcast.2⟩)

/-- The finitely supported coefficient sequence `k ↦ q (k / m)` of the sampled trigonometric
polynomial `Q_m` (`\label{Ups}`). -/
noncomputable def sampleCoeff (q : ℝ → ℂ) (hq : HasCompactSupport q) (m : ℕ) (hm : 0 < m) :
    ℤ →₀ ℂ :=
  Finsupp.ofSupportFinite (fun k : ℤ ↦ q ((k : ℝ) / (m : ℝ))) (finite_support_sample q hq m hm)

theorem sampleCoeff_def (q : ℝ → ℂ) (hq : HasCompactSupport q) (m : ℕ) (hm : 0 < m) :
    sampleCoeff q hq m hm =
      Finsupp.ofSupportFinite (fun k : ℤ ↦ q ((k : ℝ) / (m : ℝ)))
        (finite_support_sample q hq m hm) := by rw [sampleCoeff]

@[simp]
theorem sampleCoeff_apply (q : ℝ → ℂ) (hq : HasCompactSupport q) (m : ℕ) (hm : 0 < m) (k : ℤ) :
    sampleCoeff q hq m hm k = q ((k : ℝ) / (m : ℝ)) := by rw [sampleCoeff_def]; rfl

/-- The sampled trigonometric polynomial $Q_m(z) = \sum_{k \in \mathbb{Z}} q(k/m) e^{2\pi i k z}$
(`\label{Ups}`). -/
noncomputable def trigPolyOfSamples (q : ℝ → ℂ) (hq : HasCompactSupport q) (m : ℕ) (hm : 0 < m) :
    UnitAddCircle → ℂ :=
  trigPoly (sampleCoeff q hq m hm)

theorem trigPolyOfSamples_def (q : ℝ → ℂ) (hq : HasCompactSupport q) (m : ℕ) (hm : 0 < m) :
    trigPolyOfSamples q hq m hm = trigPoly (sampleCoeff q hq m hm) := by rw [trigPolyOfSamples]

@[simp]
theorem trigPolyOfSamples_apply (q : ℝ → ℂ) (hq : HasCompactSupport q) (m : ℕ) (hm : 0 < m)
    (z : UnitAddCircle) :
    trigPolyOfSamples q hq m hm z = trigPoly (sampleCoeff q hq m hm) z := by
  rw [trigPolyOfSamples_def]

lemma sampleCoeff_support_subset_Icc {q : ℝ → ℂ} (hq : HasCompactSupport q)
    (hq_cont : Continuous q) (hq_tsupp : tsupport q ⊆ Set.Icc (-1 : ℝ) 1)
    {m : ℕ} (hm : 0 < m) :
    ∀ k ∈ (sampleCoeff q hq m hm).support, k ∈ Set.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ) := by
  intro k hk
  rw [Finsupp.mem_support_iff, sampleCoeff_apply] at hk
  have hIcc := hq_tsupp (subset_tsupport q hk)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_int : -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) :=
    ⟨by exact_mod_cast (by linarith [(le_div_iff₀ hm_pos).mp hIcc.1] : -((m : ℝ)) ≤ (k : ℝ)),
     by exact_mod_cast (by linarith [(div_le_iff₀ hm_pos).mp hIcc.2] : (k : ℝ) ≤ (m : ℝ))⟩
  have hzero_of_notMem : ∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → q x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun htx ↦ hx (hq_tsupp htx)
  have hq_one : q 1 = 0 := tendsto_nhds_unique (hq_cont.continuousWithinAt (s := Set.Ioi 1))
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hzero_of_notMem x fun h ↦ not_le_of_gt hx h.2).symm))
  have hq_neg_one : q (-1) = 0 :=
    tendsto_nhds_unique (hq_cont.continuousWithinAt (s := Set.Iio (-1)))
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hzero_of_notMem x fun h ↦ not_le_of_gt hx h.1).symm))
  have hne_neg_m : k ≠ -(m : ℤ) := by rintro rfl; apply hk; simp [hm_pos.ne', hq_neg_one]
  have hne_m : k ≠ (m : ℤ) := by rintro rfl; apply hk; simp [hm_pos.ne', hq_one]
  exact ⟨by omega, by omega⟩

lemma sampleCoeff_support_eq_Icc {q : ℝ → ℂ} (hq : HasCompactSupport q)
    (hq_cont : Continuous q) (hq_tsupp : tsupport q = Set.Icc (-1 : ℝ) 1)
    (hq_pos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < (q t).re ∧ (q t).im = 0)
    (hq_zero : q 0 = 1) {m : ℕ} (hm : 0 < m) :
    (sampleCoeff q hq m hm).support = Finset.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ) := by
  refine Finset.Subset.antisymm
    (fun k hk ↦ Finset.mem_Icc.2 (sampleCoeff_support_subset_Icc hq hq_cont hq_tsupp.le hm k hk))
    fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; rw [Finsupp.mem_support_iff, sampleCoeff_apply]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hq_zero]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hk_gt : -((m : ℝ)) < (k : ℝ) := by exact_mod_cast (by omega : -(m : ℤ) < k)
    have hk_lt : (k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k < (m : ℤ))
    have hmem : (k : ℝ) / (m : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨(lt_div_iff₀ hm_pos).2 (by linarith), (div_lt_iff₀ hm_pos).2 (by linarith)⟩
    intro hq0
    have hpos := (hq_pos _ hmem).1
    rw [hq0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

private lemma schwartz_norm_le_one_add_rpow_neg (g : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖g x‖ ≤ C * (1 + ‖x‖) ^ (-(k : ℝ)) := by
  obtain ⟨C₀, -, hC₀⟩ := g.decay 0 0
  obtain ⟨C₁, -, hC₁⟩ := g.decay k 0
  refine ⟨2 ^ k * max (max C₀ C₁) 0, by positivity, fun x ↦ ?_⟩
  have h1x : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg h1x.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos h1x k)]
  by_cases hx : ‖x‖ ≤ 1
  · calc ‖g x‖ * (1 + ‖x‖) ^ k
        ≤ max (max C₀ C₁) 0 * 2 ^ k :=
          mul_le_mul ((by simpa using hC₀ x : ‖g x‖ ≤ C₀).trans
            ((le_max_left C₀ C₁).trans (le_max_left _ 0)))
            (by gcongr; linarith) (pow_nonneg h1x.le k) (le_max_right _ 0)
      _ = 2 ^ k * max (max C₀ C₁) 0 := mul_comm _ _
  · calc ‖g x‖ * (1 + ‖x‖) ^ k
        ≤ ‖g x‖ * (2 * ‖x‖) ^ k :=
          mul_le_mul_of_nonneg_left (by gcongr; linarith [lt_of_not_ge hx]) (norm_nonneg _)
      _ = 2 ^ k * (‖x‖ ^ k * ‖g x‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ k * max (max C₀ C₁) 0 := by
          gcongr
          exact (by simpa using hC₁ x : ‖x‖ ^ k * ‖g x‖ ≤ C₁).trans
            ((le_max_right C₀ C₁).trans (le_max_left _ 0))

private lemma integrable_norm_rpow_of_schwartz (g : 𝓢(ℝ, ℂ)) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : ℝ ↦ ‖g x‖ ^ p) := by
  let k : ℕ := ⌈2 / p⌉₊
  obtain ⟨C, hC, hdecay⟩ := schwartz_norm_le_one_add_rpow_neg g k
  have hkp_gt : (Module.finrank ℝ ℝ : ℝ) < (k : ℝ) * p := by
    rw [Module.finrank_self, Nat.cast_one]; linarith [(div_le_iff₀ hp).mp (Nat.le_ceil (2 / p))]
  refine ((integrable_one_add_norm hkp_gt).const_mul (C ^ p)).mono'
    ((g.continuous.norm.rpow_const fun _ ↦ Or.inr hp.le).aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  calc ‖g x‖ ^ p ≤ (C * (1 + ‖x‖) ^ (-(k : ℝ))) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (hdecay x) hp.le
    _ = C ^ p * (1 + ‖x‖) ^ (-((k : ℝ) * p)) := by
        rw [Real.mul_rpow hC (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity), neg_mul]

private lemma summable_norm_rpow_schwartz_add (g : 𝓢(ℝ, ℂ)) {p : ℝ} (hp : 0 < p) (t : ℝ) :
    Summable (fun k : ℤ ↦ ‖g (t + k)‖ ^ p) := by
  let K : ℕ := ⌈2 / p⌉₊
  obtain ⟨C, hC, hdecay⟩ := schwartz_norm_le_one_add_rpow_neg g K
  have hKp_gt1 : 1 < (K : ℝ) * p := by linarith [(div_le_iff₀ hp).mp (Nat.le_ceil (2 / p))]
  have hKp_nonneg : 0 ≤ (K : ℝ) * p := by linarith
  let B : ℝ := C ^ p * (1 + |t|) ^ ((K : ℝ) * p)
  have hmaj : Summable (fun k : ℤ ↦
      (if k = 0 then ‖g t‖ ^ p else 0) + B * |(k : ℝ)| ^ (-((K : ℝ) * p))) :=
    (hasSum_ite_eq (0 : ℤ) (‖g t‖ ^ p)).summable.add
      ((Real.summable_abs_int_rpow hKp_gt1).mul_left B)
  refine hmaj.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Real.zero_rpow (by linarith : -((K : ℝ) * p) ≠ 0)]
  · refine le_add_of_nonneg_of_le (by split_ifs <;> positivity) ?_
    have hk_pos : 0 < |(k : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hk0)
    have hpeetre : |(k : ℝ)| ≤ (1 + |t|) * (1 + |t + k|) := by
      have htri : |(k : ℝ)| ≤ |t + k| + |t| := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm] using abs_sub (t + k) t
      nlinarith [abs_nonneg t, abs_nonneg (t + k)]
    have hinv : (1 + |t + k|) ^ (-((K : ℝ) * p)) ≤
        (1 + |t|) ^ ((K : ℝ) * p) * |(k : ℝ)| ^ (-((K : ℝ) * p)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hk_pos.le, ← div_eq_mul_inv,
        inv_eq_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_pos_of_pos hk_pos _), one_mul,
        ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow hk_pos.le hpeetre hKp_nonneg
    calc ‖g (t + k)‖ ^ p ≤ (C * (1 + |t + k|) ^ (-(K : ℝ))) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _)
            (by simpa [Real.norm_eq_abs] using hdecay (t + k)) hp.le
      _ = C ^ p * (1 + |t + k|) ^ (-((K : ℝ) * p)) := by
          rw [Real.mul_rpow hC (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity), neg_mul]
      _ ≤ B * |(k : ℝ)| ^ (-((K : ℝ) * p)) := by
          calc C ^ p * (1 + |t + k|) ^ (-((K : ℝ) * p))
              ≤ C ^ p * ((1 + |t|) ^ ((K : ℝ) * p) * |(k : ℝ)| ^ (-((K : ℝ) * p))) :=
                mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hC p)
            _ = B * |(k : ℝ)| ^ (-((K : ℝ) * p)) := by ring

private lemma rpow_finset_sum_le_sum_rpow {ι : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (s : Finset ι) {b : ι → ℝ} (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, b i) ^ p ≤ ∑ i ∈ s, (b i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert x s hx ih =>
    have hb_s : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (Real.rpow_add_le_add_rpow (hb x (Finset.mem_insert_self x s))
      (Finset.sum_nonneg hb_s) hp0.le hp1).trans (add_le_add le_rfl (ih hb_s))

private lemma norm_tsum_rpow_le_tsum_norm_rpow {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {a : ℤ → ℂ} (ha : Summable a) (hap : Summable fun k : ℤ ↦ ‖a k‖ ^ p) :
    ‖∑' k : ℤ, a k‖ ^ p ≤ ∑' k : ℤ, ‖a k‖ ^ p := by
  have htend : Tendsto (fun s : Finset ℤ ↦ ‖∑ k ∈ s, a k‖ ^ p) atTop
      (𝓝 (‖∑' k : ℤ, a k‖ ^ p)) :=
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousAt.tendsto).comp ha.hasSum
  refine le_of_tendsto htend (.of_forall fun s ↦ ?_)
  exact ((Real.rpow_le_rpow (norm_nonneg _) (norm_sum_le s a) hp0.le).trans
    (rpow_finset_sum_le_sum_rpow hp0 hp1 s fun _ _ ↦ norm_nonneg _)).trans
    (hap.sum_le_tsum s fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)

private lemma fourier_dilate_schwartz (f : 𝓢(ℝ, ℂ)) {m : ℕ} (hm : 0 < m) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ (m : ℂ) * f ((m : ℝ) * t)) ξ = 𝓕 (f : ℝ → ℂ) (ξ / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  calc ∫ t : ℝ, 𝐞 (-(t * ξ)) • ((m : ℂ) * f ((m : ℝ) * t))
      = ∫ t : ℝ, (m : ℂ) * (𝐞 (-(((m : ℝ) * t) * (ξ / (m : ℝ)))) • f ((m : ℝ) * t)) := by
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        have hphase : t * ξ = ((m : ℝ) * t) * (ξ / (m : ℝ)) := by field_simp [hm_pos.ne']
        simp only [Circle.smul_def, smul_eq_mul, hphase]; ring
    _ = (m : ℂ) * ∫ t : ℝ, 𝐞 (-(((m : ℝ) * t) * (ξ / (m : ℝ)))) • f ((m : ℝ) * t) :=
        integral_const_mul _ _
    _ = (m : ℂ) * (|(m : ℝ)⁻¹| • ∫ u : ℝ, 𝐞 (-(u * (ξ / (m : ℝ)))) • f u) := by
        rw [Measure.integral_comp_mul_left
          (fun u : ℝ ↦ 𝐞 (-(u * (ξ / (m : ℝ)))) • f u) (m : ℝ)]
    _ = ∫ u : ℝ, 𝐞 (-(u * (ξ / (m : ℝ)))) • f u := by
        rw [abs_of_nonneg (inv_nonneg.mpr hm_pos.le), real_smul, ← mul_assoc,
          ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_inv_cancel₀ hm_pos.ne',
          Complex.ofReal_one, one_mul]

private noncomputable def dilateSchwartz (m : ℕ) (hm : 0 < m) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  let L : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun t ↦ (m : ℝ) * t, invFun := fun t ↦ (m : ℝ)⁻¹ * t,
      left_inv := fun t ↦ by simp [(Nat.cast_pos.mpr hm).ne'],
      right_inv := fun t ↦ by simp [(Nat.cast_pos.mpr hm).ne'],
      map_add' := fun x y ↦ mul_add _ x y,
      map_smul' := fun r x ↦ by simp [smul_eq_mul]; ring,
      continuous_toFun := continuous_const.mul continuous_id,
      continuous_invFun := continuous_const.mul continuous_id }
  (m : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L f

private lemma dilateSchwartz_apply (m : ℕ) (hm : 0 < m) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    dilateSchwartz m hm f t = (m : ℂ) * f ((m : ℝ) * t) := rfl

private lemma trigPolyOfSamples_eq_tsum_fourierInv {q : ℝ → ℂ} (hq_supp : HasCompactSupport q)
    (hq_smooth : ContDiff ℝ ∞ q) {m : ℕ} (hm : 0 < m) (t : ℝ) :
    trigPoly (sampleCoeff q hq_supp m hm) (t : UnitAddCircle) =
      ∑' k : ℤ, dilateSchwartz m hm (𝓕⁻ (hq_supp.toSchwartzMap hq_smooth)) (t + k) := by
  let Q : 𝓢(ℝ, ℂ) := hq_supp.toSchwartzMap hq_smooth
  let f : 𝓢(ℝ, ℂ) := 𝓕⁻ Q
  let fm : 𝓢(ℝ, ℂ) := dilateSchwartz m hm f
  have hcoeff (k : ℤ) : 𝓕 fm k = sampleCoeff q hq_supp m hm k := by
    rw [SchwartzMap.fourier_coe,
      show (fm : ℝ → ℂ) = fun s : ℝ ↦ (m : ℂ) * f ((m : ℝ) * s) from
        funext (dilateSchwartz_apply m hm f),
      fourier_dilate_schwartz f hm, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_fourierInv_eq Q, sampleCoeff_apply]
    rfl
  rw [trigPoly_apply, Finsupp.sum, SchwartzMap.tsum_eq_tsum_fourier fm t]
  simp_rw [hcoeff]
  exact (tsum_eq_sum (s := (sampleCoeff q hq_supp m hm).support) fun k hk ↦ by
    rw [Finsupp.notMem_support_iff.1 hk, zero_mul]).symm

/-- **Theorem 3.1** (`\label{ravnomerno}`): for `0 < p ≤ 1`, any smooth compactly supported
`q : ℝ → ℂ`, and any `m ≥ 1`,
`‖Q_m‖_{L^p(𝕋)} ≤ m^{1 - 1/p} (∫_ℝ ‖𝓕 q t‖^p dt)^{1/p}`. -/
theorem circleLpQuasinorm_trigPolyOfSamples_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {q : ℝ → ℂ} (hq_supp : HasCompactSupport q) (hq_smooth : ContDiff ℝ ∞ q)
    {m : ℕ} (hm : 0 < m) :
    circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm)) ≤
      (m : ℝ) ^ (1 - 1 / p) * (∫ t : ℝ, ‖𝓕 q t‖ ^ p) ^ (1 / p) := by
  let Q : 𝓢(ℝ, ℂ) := hq_supp.toSchwartzMap hq_smooth
  let f : 𝓢(ℝ, ℂ) := 𝓕⁻ Q
  let fm : 𝓢(ℝ, ℂ) := dilateSchwartz m hm f
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfm_int : Integrable (fun x : ℝ ↦ ‖fm x‖ ^ p) := integrable_norm_rpow_of_schwartz fm hp0
  have hcircle_eq : circleLpPow p (trigPoly (sampleCoeff q hq_supp m hm)) =
      ∫ t in Set.Ioc (0 : ℝ) 1, ‖∑' k : ℤ, fm (t + k)‖ ^ p := by
    rw [circleLpPow_def, AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← UnitAddCircle.intervalIntegral_preimage 0, zero_add,
      intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by
      rw [trigPolyOfSamples_eq_tsum_fourierInv hq_supp hq_smooth hm t]
  have hQ_cont : Continuous (fun t : ℝ ↦ ‖∑' k : ℤ, fm (t + k)‖ ^ p) := by
    rw [show (fun t : ℝ ↦ ‖∑' k : ℤ, fm (t + k)‖ ^ p) =
        fun t : ℝ ↦ ‖trigPoly (sampleCoeff q hq_supp m hm) (t : UnitAddCircle)‖ ^ p from
      funext fun t ↦ by rw [trigPolyOfSamples_eq_tsum_fourierInv hq_supp hq_smooth hm t]]
    exact (((continuous_trigPoly _).comp (AddCircle.continuous_mk' 1)).norm).rpow_const
      fun _ ↦ Or.inr hp0.le
  have hQ_int : IntegrableOn (fun t : ℝ ↦ ‖∑' k : ℤ, fm (t + k)‖ ^ p) (Set.Ioc (0 : ℝ) 1) :=
    hQ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsum_Ioc : HasSum (fun k : ℤ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, ‖fm (t + k)‖ ^ p)
      (∫ x : ℝ, ‖fm x‖ ^ p) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      hfm_int.hasSum_intervalIntegral_comp_add_int
  have hpow_le : circleLpPow p (trigPoly (sampleCoeff q hq_supp m hm)) ≤ ∫ x : ℝ, ‖fm x‖ ^ p := by
    rw [hcircle_eq, ← hsum_Ioc.tsum_eq]
    have hpt (t : ℝ) : ‖∑' k : ℤ, fm (t + k)‖ ^ p ≤ ∑' k : ℤ, ‖fm (t + k)‖ ^ p :=
      norm_tsum_rpow_le_tsum_norm_rpow hp0 hp1
        (by simpa only [Real.norm_eq_abs] using
          ((summable_norm_rpow_schwartz_add fm one_pos t).congr fun k ↦ by simp).of_norm)
        (summable_norm_rpow_schwartz_add fm hp0 t)
    have hle_lint : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖∑' k : ℤ, fm (t + k)‖ ^ p) ≤
        ENNReal.ofReal (∑' k : ℤ, ∫ t in Set.Ioc (0 : ℝ) 1, ‖fm (t + k)‖ ^ p) := by
      calc ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖∑' k : ℤ, fm (t + k)‖ ^ p)
          ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ∑' k : ℤ, ENNReal.ofReal (‖fm (t + k)‖ ^ p) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t _ ↦ ?_
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
              (summable_norm_rpow_schwartz_add fm hp0 t)]
            exact ENNReal.ofReal_le_ofReal (hpt t)
        _ = ∑' k : ℤ, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (‖fm (t + k)‖ ^ p) :=
            lintegral_tsum fun k ↦ ((fm.continuous.comp
              (continuous_id.add continuous_const)).norm.rpow_const
                fun _ ↦ Or.inr hp0.le).measurable.ennreal_ofReal.aemeasurable
        _ = ∑' k : ℤ, ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) 1, ‖fm (t + k)‖ ^ p) := by
            congr 1 with k
            exact (ofReal_integral_eq_lintegral_ofReal
              (((fm.continuous.comp (continuous_id.add continuous_const)).norm.rpow_const
                fun _ ↦ Or.inr hp0.le).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)).symm
        _ = ENNReal.ofReal (∑' k : ℤ, ∫ t in Set.Ioc (0 : ℝ) 1, ‖fm (t + k)‖ ^ p) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ setIntegral_nonneg measurableSet_Ioc
              fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hsum_Ioc.summable).symm
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hQ_int.1]
    exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun k ↦ setIntegral_nonneg measurableSet_Ioc
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hle_lint
  have hscale_int : ∫ x : ℝ, ‖fm x‖ ^ p = (m : ℝ) ^ (p - 1) * ∫ t : ℝ, ‖𝓕 q t‖ ^ p := by
    have h1 : (fun x : ℝ ↦ ‖fm x‖ ^ p) = fun x : ℝ ↦ (m : ℝ) ^ p * ‖f ((m : ℝ) * x)‖ ^ p :=
      funext fun x ↦ by
        rw [dilateSchwartz_apply, norm_mul, Complex.norm_natCast, Real.mul_rpow hm_pos.le
          (norm_nonneg _)]
    have h2 : ∫ x : ℝ, ‖f ((m : ℝ) * x)‖ ^ p = (m : ℝ)⁻¹ * ∫ u : ℝ, ‖f u‖ ^ p := by
      rw [Measure.integral_comp_mul_left (fun u : ℝ ↦ ‖f u‖ ^ p) (m : ℝ),
        abs_of_nonneg (inv_nonneg.mpr hm_pos.le), smul_eq_mul]
    have h3 : ∫ u : ℝ, ‖f u‖ ^ p = ∫ t : ℝ, ‖𝓕 q t‖ ^ p := by
      have hf_eq (u : ℝ) : ‖f u‖ ^ p = ‖𝓕 q (-u)‖ ^ p := by
        dsimp only [f]
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]; rfl
      simp_rw [hf_eq]
      exact integral_neg_eq_self (fun t : ℝ ↦ ‖𝓕 q t‖ ^ p) volume
    rw [h1, integral_const_mul, h2, h3, ← mul_assoc, ← Real.rpow_neg_one (m : ℝ),
      ← Real.rpow_add hm_pos, sub_eq_add_neg]
  rw [circleLpQuasinorm_def]
  calc (circleLpPow p (trigPoly (sampleCoeff q hq_supp m hm))) ^ (1 / p)
      ≤ ((m : ℝ) ^ (p - 1) * ∫ t : ℝ, ‖𝓕 q t‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (circleLpPow_nonneg p _) (hscale_int ▸ hpow_le)
          (one_div_nonneg.mpr hp0.le)
    _ = ((m : ℝ) ^ (p - 1)) ^ (1 / p) * (∫ t : ℝ, ‖𝓕 q t‖ ^ p) ^ (1 / p) :=
        Real.mul_rpow (Real.rpow_nonneg hm_pos.le _)
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
    _ = (m : ℝ) ^ (1 - 1 / p) * (∫ t : ℝ, ‖𝓕 q t‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hm_pos.le]; congr 2; field_simp [hp0.ne']

/-- **Corollary 3.2 (explicit bound)** (`\label{p0}`): for `p₀ ∈ (0, 1)` and smooth compactly
supported `q : ℝ → ℂ`, there exists `s > 0` such that
`m^{1/p - 1} ‖Q_m‖_{L^p(𝕋)} ≤ s` uniformly for all `p ∈ [p₀, 1]` and all `m ≥ 1`. -/
theorem exists_const_rpow_mul_circleLpQuasinorm_trigPolyOfSamples_le {p₀ : ℝ} (hp₀ : 0 < p₀)
    {q : ℝ → ℂ} (hq_supp : HasCompactSupport q) (hq_smooth : ContDiff ℝ ∞ q) :
    ∃ s > 0, ∀ p ∈ Set.Icc p₀ 1, ∀ (m : ℕ) (hm : 0 < m),
      (m : ℝ) ^ (1 / p - 1) *
        circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm)) ≤ s := by
  let Q : 𝓢(ℝ, ℂ) := hq_supp.toSchwartzMap hq_smooth
  let Fq : 𝓢(ℝ, ℂ) := 𝓕 Q
  have hQ_coe : (Q : ℝ → ℂ) = q := rfl
  have hFq_coe : (Fq : ℝ → ℂ) = 𝓕 q := by rw [SchwartzMap.fourier_coe, hQ_coe]
  have hint_p₀ : Integrable (fun t : ℝ ↦ ‖𝓕 q t‖ ^ p₀) := by
    simpa [hFq_coe] using integrable_norm_rpow_of_schwartz Fq hp₀
  have hint_one : Integrable (fun t : ℝ ↦ ‖𝓕 q t‖ ^ (1 : ℝ)) := by
    simpa [hFq_coe] using integrable_norm_rpow_of_schwartz Fq one_pos
  let M : ℝ := max 1 ((∫ t : ℝ, ‖𝓕 q t‖ ^ p₀) + ∫ t : ℝ, ‖𝓕 q t‖ ^ (1 : ℝ))
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  refine ⟨M ^ (1 / p₀), Real.rpow_pos_of_pos (zero_lt_one.trans_le hM_ge_one) _,
    fun p hp m hm ↦ ?_⟩
  have hp_pos : 0 < p := hp₀.trans_le hp.1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hint_p : Integrable (fun t : ℝ ↦ ‖𝓕 q t‖ ^ p) := by
    simpa [hFq_coe] using integrable_norm_rpow_of_schwartz Fq hp_pos
  have hrpow_le_add (a : ℝ) (ha : 0 ≤ a) : a ^ p ≤ a ^ p₀ + a ^ (1 : ℝ) := by
    rcases le_or_gt a 1 with ha1 | ha1
    · rcases ha.eq_or_lt with rfl | ha_pos
      · simp [hp_pos.ne', hp₀.ne']
      · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge ha_pos ha1 hp.1)
          (by positivity)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg ha p₀)
        (Real.rpow_le_rpow_of_exponent_le ha1.le hp.2)
  have hint_bound : ∫ t : ℝ, ‖𝓕 q t‖ ^ p ≤ M :=
    (integral_mono hint_p (hint_p₀.add hint_one) fun t ↦ hrpow_le_add _ (norm_nonneg _)).trans
      ((integral_add hint_p₀ hint_one).trans_le (le_max_right _ _))
  have hnorm_bound : (∫ t : ℝ, ‖𝓕 q t‖ ^ p) ^ (1 / p) ≤ M ^ (1 / p₀) :=
    (Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      hint_bound (one_div_nonneg.mpr hp_pos.le)).trans
      (Real.rpow_le_rpow_of_exponent_le hM_ge_one (one_div_le_one_div_of_le hp₀ hp.1))
  calc (m : ℝ) ^ (1 / p - 1) * circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm))
      ≤ (m : ℝ) ^ (1 / p - 1) * ((m : ℝ) ^ (1 - 1 / p) * (∫ t : ℝ, ‖𝓕 q t‖ ^ p) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_left
          (circleLpQuasinorm_trigPolyOfSamples_le hp_pos hp.2 hq_supp hq_smooth hm)
          (Real.rpow_nonneg hm_pos.le _)
    _ = ((m : ℝ) ^ (1 / p - 1) * (m : ℝ) ^ (1 - 1 / p)) * (∫ t : ℝ, ‖𝓕 q t‖ ^ p) ^ (1 / p) := by
        ring
    _ = (∫ t : ℝ, ‖𝓕 q t‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_add hm_pos, sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]
    _ ≤ M ^ (1 / p₀) := hnorm_bound

/-- **Corollary 3.2** (`\label{p0}`): for `p₀ ∈ (0, 1)` and smooth compactly supported `q`, the
set `{ m^{1/p - 1} ‖Q_m‖_{L^p(𝕋)} : p ∈ [p₀, 1], m ≥ 1 }` is bounded above. -/
theorem bddAbove_rpow_mul_circleLpQuasinorm_trigPolyOfSamples {p₀ : ℝ} (hp₀ : 0 < p₀)
    {q : ℝ → ℂ} (hq_supp : HasCompactSupport q) (hq_smooth : ContDiff ℝ ∞ q) :
    BddAbove { r : ℝ | ∃ p ∈ Set.Icc p₀ 1, ∃ (m : ℕ) (hm : 0 < m),
      r = (m : ℝ) ^ (1 / p - 1) *
        circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm)) } := by
  obtain ⟨s, _, hs⟩ :=
    exists_const_rpow_mul_circleLpQuasinorm_trigPolyOfSamples_le hp₀ hq_supp hq_smooth
  exact ⟨s, by rintro r ⟨p, hp, m, hm, rfl⟩; exact hs p hp m hm⟩

/-- **Theorem 3.3** (`\label{rubim}`): for any smooth `q : ℝ → ℂ` with `tsupport q = [-1, 1]`,
`q(t) > 0` on `(-1, 1)`, and `q(0) = 1`, and for any `p₀ ∈ (0, 1)`, there exists `d > 0` such that
`‖ℙ_+ Q_m‖_{L^p(𝕋)} / ‖Q_m‖_{L^p(𝕋)} ≥ d m^{1/p - 1}` for all `p ≥ p₀` and `m ≥ 1`. -/
theorem exists_const_le_rieszProjPlus_div_trigPolyOfSamples {p₀ : ℝ}
    (hp₀ : p₀ ∈ Set.Ioo (0 : ℝ) 1) {q : ℝ → ℂ} (hq_supp : HasCompactSupport q)
    (hq_smooth : ContDiff ℝ ∞ q) (hq_tsupp : tsupport q = Set.Icc (-1 : ℝ) 1)
    (hq_pos : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, 0 < (q t).re ∧ (q t).im = 0)
    (hq_zero : q 0 = 1) :
    ∃ d > 0, ∀ p, p₀ ≤ p → ∀ (m : ℕ) (hm : 0 < m),
      d * (m : ℝ) ^ (1 / p - 1) ≤
        circleLpQuasinorm p (trigPoly (rieszProjPlus (sampleCoeff q hq_supp m hm))) /
          circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm)) := by
  obtain ⟨s, hs_pos, hs⟩ :=
    exists_const_rpow_mul_circleLpQuasinorm_trigPolyOfSamples_le hp₀.1 hq_supp hq_smooth
  let Q : 𝓢(ℝ, ℂ) := hq_supp.toSchwartzMap hq_smooth
  obtain ⟨C₀, -, hC₀⟩ := Q.decay 0 0
  let C_inf : ℝ := max C₀ 1
  have hq_le_C_inf (t : ℝ) : ‖q t‖ ≤ C_inf :=
    (by simpa [Q] using hC₀ t : ‖q t‖ ≤ C₀).trans (le_max_left C₀ 1)
  let Fq : 𝓢(ℝ, ℂ) := 𝓕 Q
  have hQ_coe : (Q : ℝ → ℂ) = q := rfl
  have hFq_coe : (Fq : ℝ → ℂ) = 𝓕 q := by rw [SchwartzMap.fourier_coe, hQ_coe]
  let C_one : ℝ := max 1 (∫ t : ℝ, ‖𝓕 q t‖)
  have hC_one_ge : 1 ≤ C_one := le_max_left _ _
  let K : ℝ := max s (2 * C_inf * C_one)
  refine ⟨K⁻¹, inv_pos.mpr (lt_of_lt_of_le hs_pos (le_max_left _ _)), fun p hp m hm ↦ ?_⟩
  have hp_pos : 0 < p := hp₀.1.trans_le hp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsupp_eq :=
    sampleCoeff_support_eq_Icc hq_supp hq_smooth.continuous hq_tsupp hq_pos hq_zero hm
  have hsupp : ∀ k ∈ (sampleCoeff q hq_supp m hm).support,
      k ∈ Set.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ) := fun k hk ↦ Finset.mem_Icc.1 (hsupp_eq ▸ hk)
  have hQm_pos : 0 < circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm)) := by
    rw [circleLpQuasinorm_def]
    refine Real.rpow_pos_of_pos ((circleLpPow_nonneg p _).lt_of_ne' fun h0 ↦ ?_) _
    have hzero := eq_zero_of_circleLpPow_eq_zero hp_pos (continuous_trigPoly _) h0
    have hfc : fourierCoeff (trigPoly (sampleCoeff q hq_supp m hm)) 0 = 1 := by
      rw [fourierCoeff_trigPoly, sampleCoeff_apply]; simpa using hq_zero
    rw [hzero] at hfc; simp [fourierCoeff] at hfc
  have hplus_ge_one :
      1 ≤ circleLpQuasinorm p (trigPoly (rieszProjPlus (sampleCoeff q hq_supp m hm))) := by
    have hsupp_plus : ∀ k ∈ (rieszProjPlus (sampleCoeff q hq_supp m hm)).support,
        k ∈ Set.Icc (0 : ℤ) (m - 1 : ℤ) := by
      intro k hk
      rw [rieszProjPlus, Finsupp.mem_support_iff, Finsupp.filter_apply] at hk
      split_ifs at hk with hk0
      · exact ⟨hk0, (hsupp k (Finsupp.mem_support_iff.2 hk)).2⟩
      · exact absurd rfl hk
    have hcoeff := (norm_coeff_le_circleLpQuasinorm hp_pos (by omega) hsupp_plus).1
    have hval : ‖rieszProjPlus (sampleCoeff q hq_supp m hm) 0‖ = 1 := by simp [hq_zero]
    exact hval ▸ hcoeff
  have hQm_upper :
      circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm)) ≤
        K * (m : ℝ) ^ (1 - 1 / p) := by
    rcases le_or_gt p 1 with hp1 | hp1
    · have hmul : circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm)) ≤
          s * (m : ℝ) ^ (1 - 1 / p) := by
        calc circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm))
            = (m : ℝ) ^ (1 - 1 / p) * ((m : ℝ) ^ (1 / p - 1) *
                circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm))) := by
              rw [← mul_assoc, ← Real.rpow_add hm_pos, sub_add_sub_cancel, sub_self,
                Real.rpow_zero, one_mul]
          _ ≤ (m : ℝ) ^ (1 - 1 / p) * s :=
              mul_le_mul_of_nonneg_left (hs p ⟨hp, hp1⟩ m hm) (Real.rpow_nonneg hm_pos.le _)
          _ = s * (m : ℝ) ^ (1 - 1 / p) := mul_comm _ _
      exact hmul.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _))
    · have hpt_le (z : UnitAddCircle) :
          ‖trigPoly (sampleCoeff q hq_supp m hm) z‖ ≤ 2 * C_inf * m := by
        have hsub : (sampleCoeff q hq_supp m hm).support ⊆
            Finset.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ) := fun k hk ↦ Finset.mem_Icc.2 (hsupp k hk)
        rw [trigPoly_apply, Finsupp.sum]
        calc ‖∑ k ∈ (sampleCoeff q hq_supp m hm).support,
                sampleCoeff q hq_supp m hm k * fourier k z‖
            ≤ ∑ k ∈ (sampleCoeff q hq_supp m hm).support,
                ‖sampleCoeff q hq_supp m hm k * fourier k z‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ), C_inf :=
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans
                (Finset.sum_le_sum fun k _ ↦ by
                  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, sampleCoeff_apply]
                  exact hq_le_C_inf _)
          _ = ((Finset.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ)).card : ℝ) * C_inf := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * m : ℝ) * C_inf := by
              have hcard : (Finset.Icc (-(m - 1 : ℤ)) (m - 1 : ℤ)).card ≤ 2 * m := by
                rw [Int.card_Icc]; omega
              gcongr; exact_mod_cast hcard
          _ = 2 * C_inf * m := by ring
      have hl1 : circleLpPow 1 (trigPoly (sampleCoeff q hq_supp m hm)) ≤ C_one := by
        have h1 := circleLpQuasinorm_trigPolyOfSamples_le one_pos le_rfl hq_supp hq_smooth hm
        simp only [circleLpQuasinorm_def, div_one, Real.rpow_one, sub_self, Real.rpow_zero,
          one_mul] at h1
        exact h1.trans (le_max_right 1 _)
      have hpow_le : circleLpPow p (trigPoly (sampleCoeff q hq_supp m hm)) ≤
          (2 * C_inf * m) ^ (p - 1) * C_one := by
        have hcont : Continuous (trigPoly (sampleCoeff q hq_supp m hm)) := continuous_trigPoly _
        have hmono := integral_mono (μ := AddCircle.haarAddCircle)
          ((hcont.norm.rpow_const fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (((continuous_const (y := (2 * C_inf * m) ^ (p - 1))).mul (hcont.norm.rpow_const
            fun _ ↦ Or.inr zero_le_one)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun z ↦ by
            dsimp only [Pi.mul_apply]
            by_cases hz : trigPoly (sampleCoeff q hq_supp m hm) z = 0
            · rw [hz, norm_zero, Real.zero_rpow hp_pos.ne', Real.zero_rpow one_ne_zero, mul_zero]
            · have hnz : 0 < ‖trigPoly (sampleCoeff q hq_supp m hm) z‖ := norm_pos_iff.2 hz
              exact (show ‖trigPoly (sampleCoeff q hq_supp m hm) z‖ ^ p =
                ‖trigPoly (sampleCoeff q hq_supp m hm) z‖ ^ (p - 1) *
                  ‖trigPoly (sampleCoeff q hq_supp m hm) z‖ ^ (1 : ℝ) by
                    rw [← Real.rpow_add hnz, sub_add_cancel]) ▸
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hnz.le (hpt_le z) (by linarith))
                  (Real.rpow_nonneg hnz.le _)
        simp only [Pi.mul_apply, integral_const_mul] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left hl1 (Real.rpow_nonneg (by positivity) _))
      have hq_le : circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm)) ≤
          (2 * C_inf * C_one) * (m : ℝ) ^ (1 - 1 / p) := by
        rw [circleLpQuasinorm_def]
        calc (circleLpPow p (trigPoly (sampleCoeff q hq_supp m hm))) ^ (1 / p)
            ≤ ((2 * C_inf * m) ^ (p - 1) * C_one) ^ (1 / p) :=
              Real.rpow_le_rpow (circleLpPow_nonneg p _) hpow_le (one_div_nonneg.mpr hp_pos.le)
          _ = ((2 * C_inf * m) ^ (p - 1)) ^ (1 / p) * C_one ^ (1 / p) :=
              Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by positivity)
          _ = ((2 * C_inf) ^ (1 - 1 / p) * C_one ^ (1 / p)) * (m : ℝ) ^ (1 - 1 / p) := by
              rw [← Real.rpow_mul (by positivity),
                show (p - 1) * (1 / p) = 1 - 1 / p by field_simp [hp_pos.ne'],
                Real.mul_rpow (by positivity) hm_pos.le]
              ring
          _ ≤ (2 * C_inf * C_one) * (m : ℝ) ^ (1 - 1 / p) := by
              have h2C : 1 ≤ 2 * C_inf := by linarith [le_max_right C₀ 1]
              have hexp1 : 1 - 1 / p ≤ 1 := by linarith [one_div_pos.mpr hp_pos]
              have hexp2 : 1 / p ≤ 1 := div_le_one_of_le₀ hp1.le hp_pos.le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (by simpa using Real.rpow_le_rpow_of_exponent_le h2C hexp1)
                  (by simpa using Real.rpow_le_rpow_of_exponent_le hC_one_ge hexp2)
                  (Real.rpow_nonneg (by positivity) _) (by positivity))
                (Real.rpow_nonneg hm_pos.le _)
      exact hq_le.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hm_pos.le _))
  calc K⁻¹ * (m : ℝ) ^ (1 / p - 1)
      = (K * (m : ℝ) ^ (1 - 1 / p))⁻¹ := by
        rw [mul_inv, ← Real.rpow_neg hm_pos.le, neg_sub]
    _ = 1 / (K * (m : ℝ) ^ (1 - 1 / p)) := (one_div _).symm
    _ ≤ 1 / circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm)) :=
        one_div_le_one_div_of_le hQm_pos hQm_upper
    _ ≤ circleLpQuasinorm p (trigPoly (rieszProjPlus (sampleCoeff q hq_supp m hm))) /
          circleLpQuasinorm p (trigPoly (sampleCoeff q hq_supp m hm)) :=
        div_le_div_of_nonneg_right hplus_ge_one hQm_pos.le

end

end Papers.arxiv_2402_08045
