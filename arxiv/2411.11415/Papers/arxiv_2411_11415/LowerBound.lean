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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Lower Bound for the Ballistic Log-Sobolev Constant by the Polyak–Łojasiewicz Constant

This module formalizes Section 4 (`Theorem~\ref{thm:lower_bound}`, `main.tex:852–947`) of
Chewi and Stromme (2024, `arXiv:2411.11415`):

* `log_gibbsPartition_ge_of_lipschitzOn_ball`: near a global minimizer where $f(0) = 0$ and $f$ is
  locally $L$-Lipschitz, $\log Z_t \ge -L + \log \mathrm{vol}(B(0, t))$ for small $t > 0$.
* `sub_le_half_ballisticLogSobolevConstant_mul_norm_gradient_sq`: testing the log-Sobolev
  inequality of $\mu_t$ against localized exponentially tilted smooth approximations yields the
  pointwise bound $f(x) - f(x_\star) \le \frac{1}{2} \cals(f) \|\nabla f(x)\|^2$ wherever $f$ is
  $C^1$ near $x$.
* `plConstant_le_ballisticLogSobolevConstant` and
  `plConstant_lt_top_of_hasBallisticLogSobolevLimit`: global $C^1$ functions with a minimizer and
  eventually integrable Gibbs weights satisfy $\cpl(f) \le \cals(f)$.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set
  TauCeti Topology
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2411_11415

section PartitionLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Lower bound on the log partition function $\log Z_t(f) \ge -L + \log \mathrm{vol}(B(0, t))$
when $f(0) = 0$ and $|f(y)| \le L \|y\|$ on $B(0, r_0)$ for $0 < t \le r_0$ (`main.tex:904–913`).
-/
theorem log_gibbsPartition_ge_of_lipschitzOn_ball {f : E → ℝ} (_hf0 : f 0 = 0) {r₀ L t : ℝ}
    (_hr₀ : 0 < r₀) (hL : 0 ≤ L) (hlip : ∀ y ∈ Metric.ball (0 : E) r₀, |f y| ≤ L * ‖y‖)
    (ht : 0 < t) (htr₀ : t ≤ r₀)
    (hint : Integrable (fun y ↦ Real.exp (-f y / t)) (volume : Measure E)) :
    -L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) t))) ≤
      Real.log (gibbsPartition f t) := by
  have hvol_pos : 0 < (volume (Metric.ball (0 : E) t)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 ht).ne' measure_ball_lt_top.ne
  have hconst_pos : 0 < (volume (Metric.ball (0 : E) t)).toReal * Real.exp (-L) :=
    mul_pos hvol_pos (Real.exp_pos _)
  have hmono : (volume (Metric.ball (0 : E) t)).toReal * Real.exp (-L) ≤
      ∫ y in Metric.ball (0 : E) t, Real.exp (-f y / t) ∂(volume : Measure E) := by
    have hconst_eq : ∫ _y in Metric.ball (0 : E) t, Real.exp (-L) ∂(volume : Measure E) =
        (volume (Metric.ball (0 : E) t)).toReal * Real.exp (-L) := by
      simp [Measure.real_def]
    rw [← hconst_eq]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn
      measurableSet_ball fun y hy ↦ ?_
    have hy0 : y ∈ Metric.ball (0 : E) r₀ := Metric.ball_subset_ball htr₀ hy
    have hfy : f y ≤ L * t := by
      calc f y ≤ |f y| := le_abs_self (f y)
        _ ≤ L * ‖y‖ := hlip y hy0
        _ ≤ L * t := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hL
    have hdiv : -L ≤ -f y / t := by
      rw [le_div_iff₀ ht]
      linarith
    exact Real.exp_le_exp.mpr hdiv
  have hset_le : ∫ y in Metric.ball (0 : E) t, Real.exp (-f y / t) ∂(volume : Measure E) ≤
      gibbsPartition f t := by
    rw [gibbsPartition_def]
    exact setIntegral_le_integral hint (.of_forall fun _ ↦ (Real.exp_pos _).le)
  calc -L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) t)))
      = Real.log ((volume (Metric.ball (0 : E) t)).toReal * Real.exp (-L)) := by
        rw [Real.log_mul hvol_pos.ne' (Real.exp_pos _).ne', Real.log_exp, add_comm]
    _ ≤ Real.log (gibbsPartition f t) :=
        Real.log_le_log hconst_pos (hmono.trans hset_le)

private theorem tendsto_mul_ball_log_lower_bound [Nontrivial E] (L : ℝ) :
    Tendsto (fun t : ℝ ↦ t * (-L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) t)))))
      (𝓝[>] 0) (𝓝 0) := by
  set d := Module.finrank ℝ E
  set c := Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) 1)))
  have hcongr : (fun t : ℝ ↦ t * (-L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) t)))))
      =ᶠ[𝓝[>] 0] fun t : ℝ ↦ (-L + c) * t + (d : ℝ) * (t * Real.log t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Measure.addHaar_ball (volume : Measure E) 0 ht.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.le d)]
    have hpow_pos : 0 < t ^ d := pow_pos ht d
    have hvol1_pos : 0 < (volume (Metric.ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    rw [Real.log_mul hpow_pos.ne' hvol1_pos.ne', Real.log_pow]
    dsimp [c]
    ring
  rw [tendsto_congr' hcongr]
  have h1 : Tendsto (fun t : ℝ ↦ (-L + c) * t) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := -L + c)).mul hid
  have h2 : Tendsto (fun t : ℝ ↦ (d : ℝ) * (t * Real.log t)) (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_mul_log.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.mul hlog
  simpa using h1.add h2

end PartitionLowerBound

section LocalSmoothApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Smooth $C^1$-uniform approximation on a closed ball `Metric.closedBall x r` (`r < r₁`) for a
function that is `ContDiffOn ℝ 1` on `Metric.ball x r₁`. -/
private theorem exists_contDiff_approx_on_closedBall {f : E → ℝ} {x : E} {r r₁ : ℝ}
    (hr : 0 < r) (hrr₁ : r < r₁) (hf : ContDiffOn ℝ 1 f (Metric.ball x r₁))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      ∀ y ∈ Metric.closedBall x r, |g y - f y| ≤ ε ∧ ‖gradient g y - gradient f y‖ ≤ ε := by
  let r₂ : ℝ := (r + r₁) / 2
  let r₃ : ℝ := (r₂ + r₁) / 2
  have hrr₂ : r < r₂ := by dsimp [r₂]; linarith
  have hr₂r₃ : r₂ < r₃ := by dsimp [r₃, r₂]; linarith
  have hr₃r₁ : r₃ < r₁ := by dsimp [r₃, r₂]; linarith
  let χ : ContDiffBump x := ⟨r₂, r₃, hr.trans hrr₂, hr₂r₃⟩
  let h : E → ℝ := fun y ↦ χ y * f y
  have hh_supp : HasCompactSupport h := χ.hasCompactSupport.mul_right
  have hh_c1 : ContDiff ℝ 1 h := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball x r₁
    · exact (χ.contDiff.contDiffOn.mul hf).contDiffAt (isOpen_ball.mem_nhds hy)
    · have hy_out : y ∈ (Metric.closedBall x r₃)ᶜ := fun hmem ↦
        hy (Metric.closedBall_subset_ball hr₃r₁ hmem)
      have hzero : h =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy_out] with z hz
        have hz_supp : z ∉ Function.support χ := by
          rw [χ.support_eq]
          exact fun hzb ↦ hz (Metric.ball_subset_closedBall hzb)
        simp [h, Function.notMem_support.mp hz_supp]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  have hh_eq_on : ∀ y ∈ Metric.closedBall x r, h y = f y ∧ gradient h y = gradient f y := by
    intro y hy
    have hy₂ : y ∈ Metric.ball x r₂ := Metric.closedBall_subset_ball hrr₂ hy
    have hev : h =ᶠ[𝓝 y] f := by
      filter_upwards [isOpen_ball.mem_nhds hy₂] with z hz
      simp [h, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
    refine ⟨hev.eq_of_nhds, ?_⟩
    rw [gradient, gradient, hev.fderiv_eq]
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (c := (0 : E)) one_pos
  let g : ℕ → E → ℝ := fun n ↦ (ρ n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume] h
  have hg_val : TendstoUniformly g h atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking one_pos)
      (hh_supp.uniformContinuous_of_continuous hh_c1.continuous)
  have hg_der : TendstoUniformly (fun n ↦ iteratedFDeriv ℝ 1 (g n))
      (iteratedFDeriv ℝ 1 h) atTop := by
    have hconv_eq : (fun n ↦ iteratedFDeriv ℝ 1 (g n)) =
        fun n ↦ (ρ n).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, volume]
          iteratedFDeriv ℝ 1 h := by
      ext n : 1
      exact hh_supp.iteratedFDeriv_normed_convolution hh_c1 (ρ n) le_rfl
    rw [hconv_eq]
    exact ContDiffBump.tendstoUniformly_normed_convolution
      (ContDiffBump.tendsto_rOut_shrinking one_pos)
      ((hh_supp.iteratedFDeriv 1).uniformContinuous_of_continuous
        (hh_c1.continuous_iteratedFDeriv le_rfl))
  have hev_val := (Metric.tendstoUniformly_iff.mp hg_val) ε hε
  have hev_der := (Metric.tendstoUniformly_iff.mp hg_der) ε hε
  obtain ⟨n, hn_val, hn_der⟩ := (hev_val.and hev_der).exists
  have hgn_cinf : ContDiff ℝ ∞ (g n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _
      (ρ n).contDiff_normed hh_c1.continuous.locallyIntegrable
  refine ⟨g n, hgn_cinf, fun y hy ↦ ?_⟩
  obtain ⟨hvy, hdy⟩ := hh_eq_on y hy
  refine ⟨?_, ?_⟩
  · rw [← hvy, ← Real.dist_eq, dist_comm]
    exact (hn_val y).le
  · rw [← hdy, TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub,
      ← fderiv_sub (hgn_cinf.differentiable (by simp)).differentiableAt
        (hh_c1.differentiable (by simp)).differentiableAt,
      ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    have hsub : iteratedFDeriv ℝ 1 (g n - h) y =
        iteratedFDeriv ℝ 1 (g n) y - iteratedFDeriv ℝ 1 h y :=
      iteratedFDeriv_sub_apply (i := 1) (hgn_cinf.of_le (by simp)).contDiffAt hh_c1.contDiffAt
    rw [hsub, ← dist_eq_norm, dist_comm]
    exact (hn_der y).le

/-- Construction of a nonnegative smooth $L^2$-normalized bump supported in `Metric.ball x r`. -/
private theorem exists_unit_l2_bump (x : E) {r : ℝ} (hr : 0 < r) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      Function.support ψ ⊆ Metric.ball x r ∧ (∀ y, 0 ≤ ψ y) ∧
      ∫ y, ψ y ^ 2 ∂(volume : Measure E) = 1 := by
  let φ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set I : ℝ := ∫ y, φ y ^ 2 ∂(volume : Measure E)
  have hφ2_int : Integrable (fun y ↦ φ y ^ 2) (volume : Measure E) :=
    (φ.continuous.pow 2).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hI_pos : 0 < I := by
    have hvol : 0 < (volume (Metric.ball x (r / 2))).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume x (half_pos hr)).ne' measure_ball_lt_top.ne
    have hle1 : (volume (Metric.ball x (r / 2))).toReal ≤
        ∫ y in Metric.ball x (r / 2), φ y ^ 2 ∂(volume : Measure E) := by
      have h1 : ∫ _y in Metric.ball x (r / 2), (1 : ℝ) ∂(volume : Measure E) =
          (volume (Metric.ball x (r / 2))).toReal := by simp [Measure.real_def]
      rw [← h1]
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hφ2_int.integrableOn
        measurableSet_ball fun y hy ↦ ?_
      rw [φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
      norm_num
    exact hvol.trans_le (hle1.trans (setIntegral_le_integral hφ2_int
      (.of_forall fun _ ↦ sq_nonneg _)))
  set c : ℝ := (Real.sqrt I)⁻¹
  refine ⟨fun y ↦ c * φ y, contDiff_const.mul φ.contDiff, φ.hasCompactSupport.mul_left, ?_,
    fun y ↦ mul_nonneg (by positivity) (φ.nonneg' y), ?_⟩
  · intro y hy
    rw [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy
    rw [← φ.support_eq]
    exact hy.2
  · have hsq : (fun y ↦ (c * φ y) ^ 2) = fun y ↦ c ^ 2 * φ y ^ 2 := by
      ext y; ring
    rw [hsq, integral_const_mul]
    dsimp [c, I]
    rw [inv_pow, Real.sq_sqrt hI_pos.le, inv_mul_cancel₀ hI_pos.ne']

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A continuous function with compact support is globally bounded in norm. -/
private theorem exists_forall_norm_le_of_continuous_hasCompactSupport {h : E → ℝ}
    (hc : Continuous h) (hs : HasCompactSupport h) : ∃ M : ℝ, ∀ y : E, ‖h y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, fun y ↦ ?_⟩
  by_cases hy : y ∈ tsupport h
  · exact (hM y hy).trans (le_max_left _ _)
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- A real function continuous on `Metric.closedBall x r` and vanishing outside it is integrable
with respect to Lebesgue volume. -/
private theorem integrable_of_continuousOn_closedBall_of_support {x : E} {r : ℝ} {w : E → ℝ}
    (hc : ContinuousOn w (Metric.closedBall x r))
    (hsupp : ∀ y, y ∉ Metric.closedBall x r → w y = 0) :
    Integrable w (volume : Measure E) := by
  have heq : w = (Metric.closedBall x r).indicator w := by
    ext y
    by_cases hy : y ∈ Metric.closedBall x r
    · simp [hy]
    · simp [hy, hsupp y hy]
  rw [heq, integrable_indicator_iff isClosed_closedBall.measurableSet]
  exact hc.integrableOn_compact (isCompact_closedBall x r)

end LocalSmoothApprox

section PointwiseLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Core local LSI bound centered at a global minimizer `0` with `f 0 = 0`, for any finite upper
bound `C : ℝ≥0` on `ballisticLogSobolevConstant f`. -/
private theorem sub_le_half_mul_norm_gradient_sq_at_zero [Nontrivial E] {f : E → ℝ}
    (hf0 : f 0 = 0) (hmin : IsMinOn f Set.univ 0) {r₀ L : ℝ} (_hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hlip : ∀ y ∈ Metric.ball (0 : E) r₀, |f y| ≤ L * ‖y‖)
    (hint : ∀ᶠ t in 𝓝[>] 0, Integrable (fun y ↦ Real.exp (-f y / t)) (volume : Measure E))
    {x : E} {r₁ : ℝ} (hr₁ : 0 < r₁) (hf : ContDiffOn ℝ 1 f (Metric.ball x r₁))
    {C : ℝ≥0} (hC : ballisticLogSobolevConstant f ≤ (C : ℝ≥0∞)) :
    f x ≤ ((C : ℝ) / 2) * ‖gradient f x‖ ^ 2 := by
  -- Step 1: reduce to `(((C : ℝ) + δ) / 2) * ‖gradient f x‖ ^ 2` for every `δ > 0`.
  suffices h_all_delta : ∀ δ : ℝ, 0 < δ → f x ≤ (((C : ℝ) + δ) / 2) * ‖gradient f x‖ ^ 2 by
    have h_delta_seq : ∀ n : ℕ,
        f x ≤ (((C : ℝ) + 1 / ((n : ℝ) + 1)) / 2) * ‖gradient f x‖ ^ 2 :=
      fun n ↦ h_all_delta (1 / ((n : ℝ) + 1)) (by positivity)
    have h_delta_lim : Tendsto
        (fun n : ℕ ↦ (((C : ℝ) + 1 / ((n : ℝ) + 1)) / 2) * ‖gradient f x‖ ^ 2)
        atTop (𝓝 (((C : ℝ) / 2) * ‖gradient f x‖ ^ 2)) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((C : ℝ) + 1 / ((n : ℝ) + 1)) / 2)
          atTop (𝓝 ((C : ℝ) / 2)) := by
        simpa using
          ((tendsto_const_nhds (x := (C : ℝ))).add
            tendsto_one_div_add_atTop_nhds_zero_nat).div_const 2
      exact h1.mul tendsto_const_nhds
    exact ge_of_tendsto' h_delta_lim h_delta_seq
  intro δ hδ
  have hC_lt : ballisticLogSobolevConstant f < ENNReal.ofReal ((C : ℝ) + δ) := by
    have hpos : (C : ℝ≥0∞) < ENNReal.ofReal ((C : ℝ) + δ) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_of_pos_right _ hδ)
    exact hC.trans_lt hpos
  -- Extract a sequence `t k → 0⁺` with
  -- `LogSobolevInequality (gibbsMeasure f (t k)) ((C + δ) * t k)`.
  have hfreq : ∃ᶠ t in 𝓝[>] 0,
      ENNReal.ofReal t⁻¹ * Measure.logSobolevConstant (gibbsMeasure f t) <
        ENNReal.ofReal ((C : ℝ) + δ) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hC_lt
  have hev_pos : ∀ᶠ (t : ℝ) in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hev_r0 : ∀ᶠ (t : ℝ) in 𝓝[>] 0, t ≤ r₀ := by
    filter_upwards [Ioo_mem_nhdsGT _hr₀] with t ht
    exact ht.2.le
  have hev_all : ∀ᶠ (t : ℝ) in 𝓝[>] 0,
      0 < t ∧ t ≤ r₀ ∧ Integrable (fun y ↦ Real.exp (-f y / t)) (volume : Measure E) :=
    hev_pos.and (hev_r0.and hint)
  have hex_seq : ∀ k : ℕ, ∃ tk : ℝ,
      0 < tk ∧ tk < 1 / ((k : ℝ) + 1) ∧ tk ≤ r₀ ∧
      Integrable (fun y ↦ Real.exp (-f y / tk)) (volume : Measure E) ∧
      Measure.LogSobolevInequality (gibbsMeasure f tk) (((C : ℝ) + δ) * tk) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hboth := hfreq.and_eventually (hev_all.and (Ioo_mem_nhdsGT hk_pos))
    obtain ⟨tk, hlt_k, ⟨htk_pos, htk_r0, hint_k⟩, _, htk_ub⟩ := hboth.exists
    refine ⟨tk, htk_pos, htk_ub, htk_r0, hint_k, ?_⟩
    set D : ℝ≥0 := ⟨((C : ℝ) + δ) * tk, by positivity⟩
    have hD_le : Measure.logSobolevConstant (gibbsMeasure f tk) ≤ (D : ℝ≥0∞) := by
      have hmul : ENNReal.ofReal tk⁻¹ * Measure.logSobolevConstant (gibbsMeasure f tk) ≤
          ENNReal.ofReal tk⁻¹ * (D : ℝ≥0∞) := by
        refine hlt_k.le.trans_eq ?_
        have heq : ((C : ℝ) + δ) = tk⁻¹ * (((C : ℝ) + δ) * tk) := by
          field_simp [htk_pos.ne']
        have hD_eq : ENNReal.ofReal (((C : ℝ) + δ) * tk) = (D : ℝ≥0∞) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
          rfl
        rw [heq, ENNReal.ofReal_mul (inv_nonneg.mpr htk_pos.le), hD_eq]
      have hne0 : ENNReal.ofReal tk⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr htk_pos)).ne'
      exact (ENNReal.mul_le_mul_iff_right hne0 ENNReal.ofReal_ne_top).mp hmul
    exact Measure.logSobolevConstant_le_iff.mp hD_le
  choose t ht_pos ht_ub ht_r0 hint_t hlsi_t using hex_seq
  have ht_tendsto : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_ub k).le)
  -- Step 2: bound `sInf (f '' closedBall x r)` on every ball `closedBall x r` with `0 < r < r₁`.
  have hball_bound : ∀ r : ℝ, 0 < r → r < r₁ →
      sInf (f '' Metric.closedBall x r) ≤
        (((C : ℝ) + δ) / 2) * sSup ((fun y ↦ ‖gradient f y‖) '' Metric.closedBall x r) ^ 2 := by
    intro r hr hrr₁
    obtain ⟨ψ, hψ_cinf, hψ_supp, hψ_sub, hψ_nonneg, hψ_norm⟩ := exists_unit_l2_bump x hr
    have hψ_cb : Function.support ψ ⊆ Metric.closedBall x r :=
      hψ_sub.trans Metric.ball_subset_closedBall
    have hψ_tsupp : tsupport ψ ⊆ Metric.closedBall x r :=
      closure_minimal hψ_cb isClosed_closedBall
    set mf : ℝ := sInf (f '' Metric.closedBall x r)
    set Mg : ℝ := sSup ((fun y ↦ ‖gradient f y‖) '' Metric.closedBall x r)
    have hne_cb : (Metric.closedBall x r).Nonempty := Metric.nonempty_closedBall.mpr hr.le
    have hcomp_cb : IsCompact (Metric.closedBall x r) := isCompact_closedBall x r
    have hf_cont_cb : ContinuousOn f (Metric.closedBall x r) :=
      hf.continuousOn.mono (Metric.closedBall_subset_ball hrr₁)
    have hgf_cont_cb : ContinuousOn (fun y ↦ ‖gradient f y‖) (Metric.closedBall x r) := by
      have hg_cont : ContinuousOn (gradient f) (Metric.ball x r₁) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
          (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
      exact (hg_cont.mono (Metric.closedBall_subset_ball hrr₁)).norm
    have hmf_le : ∀ y ∈ Metric.closedBall x r, mf ≤ f y := fun y hy ↦
      csInf_le (hcomp_cb.image_of_continuousOn hf_cont_cb).bddBelow ⟨y, hy, rfl⟩
    have hmf_nonneg : 0 ≤ mf := by
      refine le_csInf (hne_cb.image f) ?_
      rintro _ ⟨y, _, rfl⟩
      rw [← hf0]
      exact hmin trivial
    have hMg_ge : ∀ y ∈ Metric.closedBall x r, ‖gradient f y‖ ≤ Mg := fun y hy ↦
      le_csSup (hcomp_cb.image_of_continuousOn hgf_cont_cb).bddAbove ⟨y, hy, rfl⟩
    have hMg_nonneg : 0 ≤ Mg := (norm_nonneg _).trans (hMg_ge x (Metric.mem_closedBall_self hr.le))
    have hψ2_int : Integrable (fun y ↦ ψ y ^ 2) (volume : Measure E) :=
      (hψ_cinf.continuous.pow 2).integrable_of_hasCompactSupport hψ_supp.mul_left
    have hψ2log_int : Integrable (fun y ↦ ψ y ^ 2 * Real.log (ψ y ^ 2)) (volume : Measure E) := by
      have hcont : Continuous (fun y ↦ ψ y ^ 2 * Real.log (ψ y ^ 2)) :=
        Real.continuous_mul_log.comp (hψ_cinf.continuous.pow 2)
      refine hcont.integrable_of_hasCompactSupport (hψ_supp.mono' fun y hy ↦ ?_)
      by_contra hnt
      have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hnt
      simp [h0] at hy
    have hdψ_cont : Continuous (fderiv ℝ ψ) := hψ_cinf.continuous_fderiv (by simp)
    have hdψ_supp : HasCompactSupport (fderiv ℝ ψ) := hψ_supp.fderiv ℝ
    have hdψ2_int : Integrable (fun y ↦ ‖fderiv ℝ ψ y‖ ^ 2) (volume : Measure E) :=
      (hdψ_cont.norm.pow 2).integrable_of_hasCompactSupport hdψ_supp.norm.mul_left
    have hψdψ_int : Integrable (fun y ↦ ψ y * ‖fderiv ℝ ψ y‖) (volume : Measure E) :=
      (hψ_cinf.continuous.mul hdψ_cont.norm).integrable_of_hasCompactSupport hψ_supp.mul_right
    -- Step 2a: for each `ε > 0`, prove
    -- `Real.exp (-ε) * mf ≤ Real.exp ε * (((C + δ) / 2) * Mg ^ 2)`.
    have heps_bound : ∀ ε : ℝ, 0 < ε →
        Real.exp (-ε) * mf ≤ Real.exp ε * (((C : ℝ) + δ) / 2) * Mg ^ 2 := by
      intro ε hε
      have happrox : ∀ k : ℕ, ∃ gk : E → ℝ, ContDiff ℝ ∞ gk ∧
          ∀ y ∈ Metric.closedBall x r,
            |gk y - f y| ≤ ε * t k ∧ ‖gradient gk y - gradient f y‖ ≤ ε * t k :=
        fun k ↦ exists_contDiff_approx_on_closedBall hr hrr₁ hf (mul_pos hε (ht_pos k))
      choose g hg_cinf hg_approx using happrox
      let Z : ℕ → ℝ := fun k ↦ gibbsPartition f (t k)
      have hZ_pos : ∀ k, 0 < Z k := fun k ↦ gibbsPartition_pos (hint_t k)
      let u : ℕ → E → ℝ := fun k y ↦ ψ y * Real.sqrt (Z k) * Real.exp (g k y / (2 * t k))
      have hu_cinf : ∀ k, ContDiff ℝ ∞ (u k) := fun k ↦
        (hψ_cinf.mul contDiff_const).mul
          (Real.contDiff_exp.comp ((hg_cinf k).div_const (2 * t k)))
      have hu_supp : ∀ k, HasCompactSupport (u k) := fun k ↦
        (hψ_supp.mul_right).mul_right
      -- Apply `LogSobolevInequality` to `u k` and multiply by `t k`.
      have hlsi_k : ∀ k : ℕ,
          t k * (gibbsMeasure f (t k)).entropy (fun y ↦ u k y ^ 2) ≤
            2 * ((C : ℝ) + δ) * t k ^ 2 *
              ∫ y, ‖fderiv ℝ (u k) y‖ ^ 2 ∂(gibbsMeasure f (t k)) := by
        intro k
        have htk := ht_pos k
        have hmu_eq : gibbsMeasure f (t k) =
            (volume : Measure E).tilted (fun y ↦ -f y / t k) := rfl
        have hu2_int : Integrable (fun y ↦ u k y ^ 2) (gibbsMeasure f (t k)) := by
          rw [hmu_eq, integrable_tilted_iff (hint_t k)]
          have hcont : Continuous (fun y ↦ u k y ^ 2) := (hu_cinf k).continuous.pow 2
          obtain ⟨M, hM⟩ := exists_forall_norm_le_of_continuous_hasCompactSupport
            hcont (hu_supp k).mul_left
          simpa only [smul_eq_mul, mul_comm] using
            (hint_t k).bdd_mul hcont.aestronglyMeasurable (.of_forall hM)
        have hu2log_int :
            Integrable (fun y ↦ u k y ^ 2 * Real.log (u k y ^ 2)) (gibbsMeasure f (t k)) := by
          rw [hmu_eq, integrable_tilted_iff (hint_t k)]
          have hcont : Continuous (fun y ↦ u k y ^ 2 * Real.log (u k y ^ 2)) :=
            Real.continuous_mul_log.comp ((hu_cinf k).continuous.pow 2)
          have hsupp : HasCompactSupport (fun y ↦ u k y ^ 2 * Real.log (u k y ^ 2)) := by
            refine (hu_supp k).mono' fun y hy ↦ ?_
            by_contra hnt
            have h0 : u k y = 0 := image_eq_zero_of_notMem_tsupport hnt
            simp [h0] at hy
          obtain ⟨M, hM⟩ := exists_forall_norm_le_of_continuous_hasCompactSupport hcont hsupp
          simpa only [smul_eq_mul, mul_comm] using
            (hint_t k).bdd_mul hcont.aestronglyMeasurable (.of_forall hM)
        have hdu_mem :
            MemLp (fun y ↦ ‖fderiv ℝ (u k) y‖) 2 (gibbsMeasure f (t k)) := by
          have hdu_cont : Continuous (fderiv ℝ (u k)) :=
            (hu_cinf k).continuous_fderiv (by simp)
          rw [memLp_two_iff_integrable_sq_norm hdu_cont.norm.aestronglyMeasurable,
            hmu_eq, integrable_tilted_iff (hint_t k)]
          have hcont : Continuous (fun y ↦ ‖‖fderiv ℝ (u k) y‖‖ ^ 2) :=
            hdu_cont.norm.norm.pow 2
          have hsupp : HasCompactSupport (fun y ↦ ‖‖fderiv ℝ (u k) y‖‖ ^ 2) :=
            ((hu_supp k).fderiv ℝ).norm.norm.mul_left
          obtain ⟨M, hM⟩ := exists_forall_norm_le_of_continuous_hasCompactSupport hcont hsupp
          simpa only [smul_eq_mul, mul_comm] using
            (hint_t k).bdd_mul hcont.aestronglyMeasurable (.of_forall hM)
        have hlsi := (hlsi_t k).apply (u k) (hu_cinf k) hdu_mem hu2_int hu2log_int
        have hmul := mul_le_mul_of_nonneg_left hlsi htk.le
        calc t k * (gibbsMeasure f (t k)).entropy (fun y ↦ u k y ^ 2)
            ≤ t k * (2 * (((C : ℝ) + δ) * t k) *
                ∫ y, ‖fderiv ℝ (u k) y‖ ^ 2 ∂(gibbsMeasure f (t k))) := hmul
          _ = 2 * ((C : ℝ) + δ) * t k ^ 2 *
                ∫ y, ‖fderiv ℝ (u k) y‖ ^ 2 ∂(gibbsMeasure f (t k)) := by ring
      -- Error factor `E_err k y = exp ((g k y - f y) / t k)` on `closedBall x r`.
      let E_err : ℕ → E → ℝ := fun k y ↦ Real.exp ((g k y - f y) / t k)
      have hE_cont : ∀ k : ℕ, ContinuousOn (E_err k) (Metric.closedBall x r) := fun k ↦
        Real.continuous_exp.comp_continuousOn
          (((hg_cinf k).continuous.continuousOn.sub hf_cont_cb).div_const (t k))
      have hE_bounds : ∀ k y, y ∈ Metric.closedBall x r →
          Real.exp (-ε) ≤ E_err k y ∧ E_err k y ≤ Real.exp ε := by
        intro k y hy
        have hdiff : |(g k y - f y) / t k| ≤ ε := by
          rw [abs_div, abs_of_pos (ht_pos k), div_le_iff₀ (ht_pos k)]
          exact (hg_approx k y hy).1
        obtain ⟨hlo, hhi⟩ := abs_le.mp hdiff
        exact ⟨Real.exp_le_exp.mpr hlo, Real.exp_le_exp.mpr hhi⟩
      have hψ_zero_out : ∀ y, y ∉ Metric.closedBall x r → ψ y = 0 := fun y hy ↦
        Function.notMem_support.mp fun hmem ↦ hy (hψ_cb hmem)
      -- Mass `M k = ∫ u k ^ 2 dμ_{t k}` satisfies `exp (-ε) ≤ M k ≤ exp ε`.
      let M : ℕ → ℝ := fun k ↦ ∫ y, u k y ^ 2 ∂(gibbsMeasure f (t k))
      have hM_eq : ∀ k : ℕ, M k = ∫ y, ψ y ^ 2 * E_err k y ∂(volume : Measure E) := by
        intro k
        dsimp [M]
        rw [gibbsMeasure_def, integral_tilted]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [smul_eq_mul, u, E_err, Z, gibbsPartition_def]
        have hZk : 0 < ∫ x, Real.exp (-f x / t k) ∂volume := gibbsPartition_pos (hint_t k)
        calc (Real.exp (-f y / t k) / ∫ x, Real.exp (-f x / t k) ∂volume) *
              (ψ y * Real.sqrt (∫ x, Real.exp (-f x / t k) ∂volume) *
                Real.exp (g k y / (2 * t k))) ^ 2
            = ψ y ^ 2 * (Real.sqrt (∫ x, Real.exp (-f x / t k) ∂volume) ^ 2 /
                ∫ x, Real.exp (-f x / t k) ∂volume) *
                (Real.exp (-f y / t k) * (Real.exp (g k y / (2 * t k))) ^ 2) := by ring
          _ = ψ y ^ 2 * 1 * Real.exp ((g k y - f y) / t k) := by
              rw [Real.sq_sqrt hZk.le, div_self hZk.ne', ← Real.exp_nat_mul, ← Real.exp_add]
              congr 2
              field_simp [(ht_pos k).ne']
              ring
          _ = ψ y ^ 2 * Real.exp ((g k y - f y) / t k) := by ring
      have hM_bounds : ∀ k : ℕ, Real.exp (-ε) ≤ M k ∧ M k ≤ Real.exp ε := by
        intro k
        have hint_mid : Integrable (fun y ↦ ψ y ^ 2 * E_err k y) (volume : Measure E) :=
          integrable_of_continuousOn_closedBall_of_support
            ((hψ_cinf.continuous.pow 2).continuousOn.mul (hE_cont k))
            (fun y hy ↦ by simp [hψ_zero_out y hy])
        rw [hM_eq k]
        refine ⟨?_, ?_⟩
        · calc Real.exp (-ε) = ∫ y, ψ y ^ 2 * Real.exp (-ε) ∂(volume : Measure E) := by
                rw [integral_mul_const, hψ_norm, one_mul]
            _ ≤ ∫ y, ψ y ^ 2 * E_err k y ∂(volume : Measure E) := by
                refine integral_mono (hψ2_int.mul_const _) hint_mid fun y ↦ ?_
                by_cases hy : y ∈ Metric.closedBall x r
                · exact mul_le_mul_of_nonneg_left (hE_bounds k y hy).1 (sq_nonneg _)
                · simp [hψ_zero_out y hy]
        · calc ∫ y, ψ y ^ 2 * E_err k y ∂(volume : Measure E)
              ≤ ∫ y, ψ y ^ 2 * Real.exp ε ∂(volume : Measure E) := by
                refine integral_mono hint_mid (hψ2_int.mul_const _) fun y ↦ ?_
                by_cases hy : y ∈ Metric.closedBall x r
                · exact mul_le_mul_of_nonneg_left (hE_bounds k y hy).2 (sq_nonneg _)
                · simp [hψ_zero_out y hy]
            _ = Real.exp ε := by rw [integral_mul_const, hψ_norm, one_mul]
      -- Lower bound on `t k * entropy`: decompose into energy + log Z + bump entropy.
      have hent_decomp : ∀ k : ℕ,
          t k * (gibbsMeasure f (t k)).entropy (fun y ↦ u k y ^ 2) =
            (∫ y, ψ y ^ 2 * E_err k y * g k y ∂(volume : Measure E)) +
            (t k * Real.log (Z k)) * M k +
            t k * ((∫ y, ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y ∂(volume : Measure E)) -
              M k * Real.log (M k)) := by
        intro k
        rw [Measure.entropy_def, gibbsMeasure_def, integral_tilted]
        have hint_a : Integrable (fun y ↦ ψ y ^ 2 * E_err k y * g k y) (volume : Measure E) :=
          integrable_of_continuousOn_closedBall_of_support
            (((hψ_cinf.continuous.pow 2).continuousOn.mul (hE_cont k)).mul
              (hg_cinf k).continuous.continuousOn)
            (fun y hy ↦ by simp [hψ_zero_out y hy])
        have hint_b : Integrable (fun y ↦ ψ y ^ 2 * E_err k y * (t k * Real.log (Z k)))
            (volume : Measure E) :=
          (integrable_of_continuousOn_closedBall_of_support
            ((hψ_cinf.continuous.pow 2).continuousOn.mul (hE_cont k))
            (fun y hy ↦ by simp [hψ_zero_out y hy])).mul_const _
        have hint_c : Integrable (fun y ↦ t k * (ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y))
            (volume : Measure E) :=
          (integrable_of_continuousOn_closedBall_of_support
            (((Real.continuous_mul_log.comp (hψ_cinf.continuous.pow 2)).continuousOn).mul
              (hE_cont k))
            (fun y hy ↦ by simp [hψ_zero_out y hy])).const_mul _
        have hpw : (fun y ↦ t k * ((Real.exp (-f y / t k) / ∫ z, Real.exp (-f z / t k) ∂volume) *
              (u k y ^ 2 * Real.log (u k y ^ 2)))) =
            fun y ↦ (ψ y ^ 2 * E_err k y * g k y) +
              (ψ y ^ 2 * E_err k y * (t k * Real.log (Z k))) +
              (t k * (ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y)) := by
          ext y
          by_cases hψy : ψ y = 0
          · simp [u, hψy]
          · have hψ_pos : 0 < ψ y := lt_of_le_of_ne (hψ_nonneg y) (Ne.symm hψy)
            have hZk := hZ_pos k
            have hZ_eq : ∫ z, Real.exp (-f z / t k) ∂volume = Z k := rfl
            rw [hZ_eq]
            have hu2_eq : u k y ^ 2 = ψ y ^ 2 * Z k * Real.exp (g k y / t k) := by
              dsimp [u]
              calc (ψ y * Real.sqrt (Z k) * Real.exp (g k y / (2 * t k))) ^ 2
                  = ψ y ^ 2 * Real.sqrt (Z k) ^ 2 * (Real.exp (g k y / (2 * t k))) ^ 2 := by ring
                _ = ψ y ^ 2 * Z k * Real.exp (g k y / t k) := by
                    rw [Real.sq_sqrt hZk.le, ← Real.exp_nat_mul]
                    congr 2
                    field_simp [(ht_pos k).ne']
                    ring
            have hlog_eq : Real.log (u k y ^ 2) =
                Real.log (ψ y ^ 2) + Real.log (Z k) + g k y / t k := by
              rw [hu2_eq, Real.log_mul (mul_pos (sq_pos_of_pos hψ_pos) hZk).ne'
                (Real.exp_pos _).ne', Real.log_mul (sq_pos_of_pos hψ_pos).ne' hZk.ne',
                Real.log_exp]
            have hdens : (Real.exp (-f y / t k) / Z k) * u k y ^ 2 = ψ y ^ 2 * E_err k y := by
              rw [hu2_eq]
              dsimp [E_err]
              calc (Real.exp (-f y / t k) / Z k) * (ψ y ^ 2 * Z k * Real.exp (g k y / t k))
                  = ψ y ^ 2 * (Z k / Z k) * (Real.exp (-f y / t k) * Real.exp (g k y / t k)) := by
                      ring
                _ = ψ y ^ 2 * Real.exp ((g k y - f y) / t k) := by
                    rw [div_self hZk.ne', mul_one, ← Real.exp_add]
                    congr 1
                    ring_nf
            calc t k * ((Real.exp (-f y / t k) / Z k) * (u k y ^ 2 * Real.log (u k y ^ 2)))
                = t k * (((Real.exp (-f y / t k) / Z k) * u k y ^ 2) * Real.log (u k y ^ 2)) := by
                    ring
              _ = t k * ((ψ y ^ 2 * E_err k y) *
                    (Real.log (ψ y ^ 2) + Real.log (Z k) + g k y / t k)) := by
                    rw [hdens, hlog_eq]
              _ = (ψ y ^ 2 * E_err k y * (t k * (g k y / t k))) +
                    (ψ y ^ 2 * E_err k y * (t k * Real.log (Z k))) +
                    (t k * (ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y)) := by ring
              _ = (ψ y ^ 2 * E_err k y * g k y) +
                    (ψ y ^ 2 * E_err k y * (t k * Real.log (Z k))) +
                    (t k * (ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y)) := by
                    rw [mul_div_cancel₀ _ (ht_pos k).ne']
        have hM_def : ∫ x, (Real.exp (-f x / t k) / ∫ z, Real.exp (-f z / t k) ∂volume) *
            u k x ^ 2 ∂volume = M k := by
          dsimp [M]
          rw [gibbsMeasure_def, integral_tilted]
          simp [smul_eq_mul]
        have h_lhs_eq : t k * ∫ x, (Real.exp (-f x / t k) / ∫ z, Real.exp (-f z / t k) ∂volume) •
            (u k x ^ 2 * Real.log (u k x ^ 2)) ∂volume =
            (∫ y, ψ y ^ 2 * E_err k y * g k y ∂(volume : Measure E)) +
            (t k * Real.log (Z k)) * M k +
            t k * ∫ y, ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y ∂(volume : Measure E) := by
          rw [← integral_const_mul]
          have hpw' : (fun x ↦ t k * ((Real.exp (-f x / t k) / ∫ z, Real.exp (-f z / t k) ∂volume) •
              (u k x ^ 2 * Real.log (u k x ^ 2)))) =
              fun y ↦ (ψ y ^ 2 * E_err k y * g k y) +
                (ψ y ^ 2 * E_err k y * (t k * Real.log (Z k))) +
                (t k * (ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y)) := by
            simpa only [smul_eq_mul] using hpw
          have hint_ab : Integrable
              (fun y ↦ ψ y ^ 2 * E_err k y * g k y + ψ y ^ 2 * E_err k y * (t k * Real.log (Z k)))
              (volume : Measure E) := hint_a.add hint_b
          rw [hpw', integral_add hint_ab hint_c, integral_add hint_a hint_b,
            integral_mul_const, integral_const_mul, hM_eq k]
          ring
        have hM_tilted :
            (∫ x, u k x ^ 2 ∂(volume : Measure E).tilted (fun x ↦ -f x / t k)) = M k := rfl
        rw [mul_sub, h_lhs_eq, hM_tilted]
        ring
      -- Lower bound for the three pieces of `hent_decomp`:
      have henergy_lb : ∀ k : ℕ,
          Real.exp (-ε) * mf - Real.exp ε * ε * t k ≤
            ∫ y, ψ y ^ 2 * E_err k y * g k y ∂(volume : Measure E) := by
        intro k
        have hint_rhs : Integrable (fun y ↦ ψ y ^ 2 * E_err k y * g k y) (volume : Measure E) :=
          integrable_of_continuousOn_closedBall_of_support
            (((hψ_cinf.continuous.pow 2).continuousOn.mul (hE_cont k)).mul
              (hg_cinf k).continuous.continuousOn)
            (fun y hy ↦ by simp [hψ_zero_out y hy])
        have hint_lhs : Integrable (fun y ↦ ψ y ^ 2 * (Real.exp (-ε) * mf - Real.exp ε * ε * t k))
            (volume : Measure E) := hψ2_int.mul_const _
        calc Real.exp (-ε) * mf - Real.exp ε * ε * t k
            = ∫ y, ψ y ^ 2 * (Real.exp (-ε) * mf - Real.exp ε * ε * t k) ∂(volume : Measure E) := by
              rw [integral_mul_const, hψ_norm, one_mul]
          _ ≤ ∫ y, ψ y ^ 2 * E_err k y * g k y ∂(volume : Measure E) := by
              refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
              by_cases hy : y ∈ Metric.closedBall x r
              · have hgk_ge : mf - ε * t k ≤ g k y := by
                  have h1 := (abs_le.mp (hg_approx k y hy).1).1
                  have h2 := hmf_le y hy
                  linarith
                have hE_ge : Real.exp (-ε) ≤ E_err k y := (hE_bounds k y hy).1
                have hE_le : E_err k y ≤ Real.exp ε := (hE_bounds k y hy).2
                have hE_pos : 0 ≤ E_err k y := Real.exp_nonneg _
                have hstep : Real.exp (-ε) * mf - Real.exp ε * ε * t k ≤ E_err k y * g k y := by
                  calc Real.exp (-ε) * mf - Real.exp ε * ε * t k
                      ≤ E_err k y * mf - E_err k y * (ε * t k) := by
                        have h1 := mul_le_mul_of_nonneg_right hE_ge hmf_nonneg
                        have h2 := mul_le_mul_of_nonneg_right hE_le
                          (mul_nonneg hε.le (ht_pos k).le)
                        linarith
                    _ = E_err k y * (mf - ε * t k) := by ring
                    _ ≤ E_err k y * g k y := mul_le_mul_of_nonneg_left hgk_ge hE_pos
                calc ψ y ^ 2 * (Real.exp (-ε) * mf - Real.exp ε * ε * t k)
                    ≤ ψ y ^ 2 * (E_err k y * g k y) :=
                      mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
                  _ = ψ y ^ 2 * E_err k y * g k y := by ring
              · simp [hψ_zero_out y hy]
      -- Upper bound on RHS: `2 * (C + δ) * t k ^ 2 * ∫ ‖fderiv ℝ (u k)‖ ^ 2 dμ_{t k}`.
      have hfisher_ub : ∀ k : ℕ,
          2 * ((C : ℝ) + δ) * t k ^ 2 *
              ∫ y, ‖fderiv ℝ (u k) y‖ ^ 2 ∂(gibbsMeasure f (t k)) ≤
            Real.exp ε * (((C : ℝ) + δ) / 2) * (Mg + ε * t k) ^ 2 +
              t k * (2 * ((C : ℝ) + δ) * Real.exp ε * (Mg + ε * t k) *
                ∫ y, ψ y * ‖fderiv ℝ ψ y‖ ∂(volume : Measure E)) +
              t k ^ 2 * (2 * ((C : ℝ) + δ) * Real.exp ε *
                ∫ y, ‖fderiv ℝ ψ y‖ ^ 2 ∂(volume : Measure E)) := by
        intro k
        have htk := ht_pos k
        have hZk := hZ_pos k
        rw [gibbsMeasure_def, integral_tilted]
        have hderiv_pw : ∀ y : E,
            (Real.exp (-f y / t k) / ∫ z, Real.exp (-f z / t k) ∂volume) *
              ‖fderiv ℝ (u k) y‖ ^ 2 =
            E_err k y * ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ ^ 2 := by
          intro y
          have hZ_eq : ∫ z, Real.exp (-f z / t k) ∂volume = Z k := rfl
          rw [hZ_eq]
          have hfd_u : fderiv ℝ (u k) y =
              (Real.sqrt (Z k) * Real.exp (g k y / (2 * t k))) •
                (fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y) := by
            have h1 : HasFDerivAt (fun z ↦ (Real.sqrt (Z k) * ψ z) *
                Real.exp ((2 * t k)⁻¹ * g k z))
                ((Real.sqrt (Z k) * ψ y) •
                    (Real.exp ((2 * t k)⁻¹ * g k y) • ((2 * t k)⁻¹ • fderiv ℝ (g k) y)) +
                  Real.exp ((2 * t k)⁻¹ * g k y) • (Real.sqrt (Z k) • fderiv ℝ ψ y)) y := by
              have hψa : HasFDerivAt (fun z ↦ Real.sqrt (Z k) * ψ z)
                  (Real.sqrt (Z k) • fderiv ℝ ψ y) y :=
                ((hψ_cinf.differentiable (by simp)).differentiableAt.hasFDerivAt).const_mul _
              have hga : HasFDerivAt (fun z ↦ (2 * t k)⁻¹ * g k z)
                  ((2 * t k)⁻¹ • fderiv ℝ (g k) y) y :=
                (((hg_cinf k).differentiable (by simp)).differentiableAt.hasFDerivAt).const_mul _
              exact hψa.mul ((Real.hasDerivAt_exp _).comp_hasFDerivAt y hga)
            have hu_eq : u k = fun z ↦ (Real.sqrt (Z k) * ψ z) *
                Real.exp ((2 * t k)⁻¹ * g k z) := by
              ext z; dsimp [u]; ring_nf
            rw [hu_eq, h1.fderiv]
            ext v
            simp only [add_apply, smul_apply, smul_eq_mul, div_eq_mul_inv]
            ring_nf
          rw [hfd_u, norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (Real.exp_nonneg _)), mul_pow, mul_pow, Real.sq_sqrt hZk.le]
          dsimp [E_err]
          calc (Real.exp (-f y / t k) / Z k) *
                (Z k * (Real.exp (g k y / (2 * t k))) ^ 2 *
                  ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ ^ 2)
              = (Z k / Z k) * (Real.exp (-f y / t k) * (Real.exp (g k y / (2 * t k))) ^ 2) *
                  ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ ^ 2 := by ring
            _ = Real.exp ((g k y - f y) / t k) *
                  ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ ^ 2 := by
                rw [div_self hZk.ne', one_mul, ← Real.exp_nat_mul, ← Real.exp_add]
                congr 2
                field_simp [htk.ne']
                ring
        have hint_lhs : Integrable
            (fun y ↦ E_err k y * ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ ^ 2)
            (volume : Measure E) :=
          integrable_of_continuousOn_closedBall_of_support
            ((hE_cont k).mul ((hdψ_cont.continuousOn.add
              ((hψ_cinf.continuous.div_const (2 * t k)).continuousOn.smul
                ((hg_cinf k).continuous_fderiv (by simp)).continuousOn)).norm.pow 2))
            fun y hy ↦ by
              have hy_tsupp : y ∉ tsupport ψ := fun hmem ↦ hy (hψ_tsupp hmem)
              have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy_tsupp
              have hdψ0 : fderiv ℝ ψ y = 0 := fderiv_of_notMem_tsupport ℝ hy_tsupp
              simp [hψ0, hdψ0]
        set B : ℝ := Mg + ε * t k
        have hB_nonneg : 0 ≤ B := add_nonneg hMg_nonneg (mul_nonneg hε.le htk.le)
        have hint_rhs : Integrable (fun y ↦
            Real.exp ε * (‖fderiv ℝ ψ y‖ ^ 2 +
              2 * (B / (2 * t k)) * (ψ y * ‖fderiv ℝ ψ y‖) +
              (B / (2 * t k)) ^ 2 * ψ y ^ 2)) (volume : Measure E) :=
          ((hdψ2_int.add (hψdψ_int.const_mul _)).add (hψ2_int.const_mul _)).const_mul _
        have h_int_le :
            ∫ y, E_err k y * ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ ^ 2
              ∂(volume : Measure E) ≤
            ∫ y, Real.exp ε * (‖fderiv ℝ ψ y‖ ^ 2 +
              2 * (B / (2 * t k)) * (ψ y * ‖fderiv ℝ ψ y‖) +
              (B / (2 * t k)) ^ 2 * ψ y ^ 2) ∂(volume : Measure E) := by
          refine integral_mono hint_lhs hint_rhs fun y ↦ ?_
          by_cases hy : y ∈ Metric.closedBall x r
          · have hdg_le : ‖fderiv ℝ (g k) y‖ ≤ B := by
              rw [← TauCeti.norm_gradient_eq_norm_fderiv]
              have hdiff := (hg_approx k y hy).2
              have h1 : ‖gradient (g k) y‖ ≤
                  ‖gradient f y‖ + ‖gradient (g k) y - gradient f y‖ := by
                simpa using norm_add_le (gradient f y) (gradient (g k) y - gradient f y)
              exact h1.trans (add_le_add (hMg_ge y hy) hdiff)
            have htri : ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ ≤
                ‖fderiv ℝ ψ y‖ + (B / (2 * t k)) * ψ y := by
              calc ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖
                  ≤ ‖fderiv ℝ ψ y‖ + ‖(ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ := norm_add_le _ _
                _ = ‖fderiv ℝ ψ y‖ + (ψ y / (2 * t k)) * ‖fderiv ℝ (g k) y‖ := by
                    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hψ_nonneg y) (by positivity))]
                _ ≤ ‖fderiv ℝ ψ y‖ + (ψ y / (2 * t k)) * B :=
                    add_le_add_right (mul_le_mul_of_nonneg_left hdg_le
                      (div_nonneg (hψ_nonneg y) (mul_nonneg zero_le_two htk.le))) _
                _ = ‖fderiv ℝ ψ y‖ + (B / (2 * t k)) * ψ y := by ring
            have hsq : ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ ^ 2 ≤
                ‖fderiv ℝ ψ y‖ ^ 2 + 2 * (B / (2 * t k)) * (ψ y * ‖fderiv ℝ ψ y‖) +
                  (B / (2 * t k)) ^ 2 * ψ y ^ 2 := by
              calc ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ ^ 2
                  ≤ (‖fderiv ℝ ψ y‖ + (B / (2 * t k)) * ψ y) ^ 2 := by gcongr
                _ = ‖fderiv ℝ ψ y‖ ^ 2 + 2 * (B / (2 * t k)) * (ψ y * ‖fderiv ℝ ψ y‖) +
                      (B / (2 * t k)) ^ 2 * ψ y ^ 2 := by ring
            exact mul_le_mul (hE_bounds k y hy).2 hsq (sq_nonneg _) (Real.exp_nonneg _)
          · have hy_tsupp : y ∉ tsupport ψ := fun hmem ↦ hy (hψ_tsupp hmem)
            have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy_tsupp
            have hdψ0 : fderiv ℝ ψ y = 0 := fderiv_of_notMem_tsupport ℝ hy_tsupp
            simp [hψ0, hdψ0]
        have h_eval_rhs :
            ∫ y, Real.exp ε * (‖fderiv ℝ ψ y‖ ^ 2 +
              2 * (B / (2 * t k)) * (ψ y * ‖fderiv ℝ ψ y‖) +
              (B / (2 * t k)) ^ 2 * ψ y ^ 2) ∂(volume : Measure E) =
            Real.exp ε * ((∫ y, ‖fderiv ℝ ψ y‖ ^ 2 ∂(volume : Measure E)) +
              2 * (B / (2 * t k)) * (∫ y, ψ y * ‖fderiv ℝ ψ y‖ ∂(volume : Measure E)) +
              (B / (2 * t k)) ^ 2) := by
          have h12 : Integrable
              (fun y ↦ ‖fderiv ℝ ψ y‖ ^ 2 + 2 * (B / (2 * t k)) * (ψ y * ‖fderiv ℝ ψ y‖))
              (volume : Measure E) := hdψ2_int.add (hψdψ_int.const_mul _)
          rw [integral_const_mul, integral_add h12 (hψ2_int.const_mul _),
            integral_add hdψ2_int (hψdψ_int.const_mul _), integral_const_mul,
            integral_const_mul, hψ_norm, mul_one]
        have hcongr : (∫ y, (Real.exp (-f y / t k) / ∫ z, Real.exp (-f z / t k) ∂volume) •
              ‖fderiv ℝ (u k) y‖ ^ 2 ∂volume) =
            ∫ y, E_err k y * ‖fderiv ℝ ψ y + (ψ y / (2 * t k)) • fderiv ℝ (g k) y‖ ^ 2
              ∂(volume : Measure E) := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          simpa only [smul_eq_mul] using hderiv_pw y
        rw [hcongr]
        have hmul_rhs := mul_le_mul_of_nonneg_left (h_int_le.trans_eq h_eval_rhs)
          (by positivity : 0 ≤ 2 * ((C : ℝ) + δ) * t k ^ 2)
        refine hmul_rhs.trans_eq ?_
        dsimp [B]
        field_simp [htk.ne']
        ring
      -- Pass to the limit `k → ∞`!
      set R_k : ℕ → ℝ := fun k ↦
        (Real.exp ε * (((C : ℝ) + δ) / 2) * (Mg + ε * t k) ^ 2 +
          t k * (2 * ((C : ℝ) + δ) * Real.exp ε * (Mg + ε * t k) *
            ∫ y, ψ y * ‖fderiv ℝ ψ y‖ ∂(volume : Measure E)) +
          t k ^ 2 * (2 * ((C : ℝ) + δ) * Real.exp ε *
            ∫ y, ‖fderiv ℝ ψ y‖ ^ 2 ∂(volume : Measure E))) +
        Real.exp ε * ε * t k -
        Real.exp ε * min 0
          (t k * (-L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) (t k)))))) -
        t k * ((∫ y, ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y ∂(volume : Measure E)) -
          M k * Real.log (M k))
      have h_le_Rk : ∀ k : ℕ, Real.exp (-ε) * mf ≤ R_k k := by
        intro k
        have h1 := henergy_lb k
        have h2 := (hent_decomp k).symm.trans_le ((hlsi_k k).trans (hfisher_ub k))
        have hlogZ_lb :
            -L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) (t k)))) ≤
              Real.log (Z k) :=
          log_gibbsPartition_ge_of_lipschitzOn_ball hf0 _hr₀ hL hlip (ht_pos k) (ht_r0 k)
            (hint_t k)
        have hZ_term :
            Real.exp ε * min 0
              (t k * (-L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) (t k)))))) ≤
              (t k * Real.log (Z k)) * M k := by
          set A := t k * (-L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) (t k)))))
          have hA_le : min 0 A ≤ t k * Real.log (Z k) :=
            (min_le_right 0 A).trans (mul_le_mul_of_nonneg_left hlogZ_lb (ht_pos k).le)
          have hM_pos : 0 ≤ M k := (Real.exp_pos _).le.trans (hM_bounds k).1
          have hM_le : M k ≤ Real.exp ε := (hM_bounds k).2
          have hmin_nonpos : min 0 A ≤ 0 := min_le_left 0 A
          calc Real.exp ε * min 0 A ≤ M k * min 0 A := by nlinarith
            _ ≤ M k * (t k * Real.log (Z k)) := mul_le_mul_of_nonneg_left hA_le hM_pos
            _ = (t k * Real.log (Z k)) * M k := mul_comm _ _
        dsimp [R_k]
        linarith
      -- Show `Tendsto R_k atTop (𝓝 (Real.exp ε * (((C : ℝ) + δ) / 2) * Mg ^ 2))`.
      have h_rem_bound : ∀ k : ℕ,
          |t k * ((∫ y, ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y ∂(volume : Measure E)) -
            M k * Real.log (M k))| ≤
          t k * (Real.exp ε * (∫ y, |ψ y ^ 2 * Real.log (ψ y ^ 2)| ∂(volume : Measure E)) +
            Real.exp ε * ε) := by
        intro k
        rw [abs_mul, abs_of_pos (ht_pos k)]
        refine mul_le_mul_of_nonneg_left ?_ (ht_pos k).le
        have hint_abs : Integrable (fun y ↦ ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y)
            (volume : Measure E) :=
          integrable_of_continuousOn_closedBall_of_support
            (((Real.continuous_mul_log.comp (hψ_cinf.continuous.pow 2)).continuousOn).mul
              (hE_cont k))
            (fun y hy ↦ by simp [hψ_zero_out y hy])
        have hI1 : |∫ y, ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y ∂(volume : Measure E)| ≤
            Real.exp ε * ∫ y, |ψ y ^ 2 * Real.log (ψ y ^ 2)| ∂(volume : Measure E) := by
          calc |∫ y, ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y ∂(volume : Measure E)|
              = ‖∫ y, ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y ∂(volume : Measure E)‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ∫ y, ‖ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y‖ ∂(volume : Measure E) :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ y, Real.exp ε * |ψ y ^ 2 * Real.log (ψ y ^ 2)| ∂(volume : Measure E) := by
                refine integral_mono hint_abs.norm (hψ2log_int.norm.const_mul _) fun y ↦ ?_
                by_cases hy : y ∈ Metric.closedBall x r
                · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
                  calc |ψ y ^ 2 * Real.log (ψ y ^ 2)| * E_err k y
                      ≤ |ψ y ^ 2 * Real.log (ψ y ^ 2)| * Real.exp ε :=
                        mul_le_mul_of_nonneg_left (hE_bounds k y hy).2 (abs_nonneg _)
                    _ = Real.exp ε * |ψ y ^ 2 * Real.log (ψ y ^ 2)| := mul_comm _ _
                · simp [hψ_zero_out y hy]
            _ = Real.exp ε * ∫ y, |ψ y ^ 2 * Real.log (ψ y ^ 2)| ∂(volume : Measure E) :=
                integral_const_mul _ _
        have hI2 : |M k * Real.log (M k)| ≤ Real.exp ε * ε := by
          have hM_pos : 0 < M k := (Real.exp_pos _).trans_le (hM_bounds k).1
          rw [abs_mul, abs_of_pos hM_pos]
          have hlog_abs : |Real.log (M k)| ≤ ε := by
            rw [abs_le]
            refine ⟨?_, ?_⟩
            · have := Real.log_le_log (Real.exp_pos _) (hM_bounds k).1
              rwa [Real.log_exp] at this
            · have := Real.log_le_log hM_pos (hM_bounds k).2
              rwa [Real.log_exp] at this
          exact mul_le_mul (hM_bounds k).2 hlog_abs (abs_nonneg _) (Real.exp_nonneg _)
        calc |(∫ y, ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y ∂(volume : Measure E)) -
              M k * Real.log (M k)|
            ≤ |∫ y, ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y ∂(volume : Measure E)| +
              |M k * Real.log (M k)| := abs_sub _ _
          _ ≤ Real.exp ε * (∫ y, |ψ y ^ 2 * Real.log (ψ y ^ 2)| ∂(volume : Measure E)) +
              Real.exp ε * ε := add_le_add hI1 hI2
      have ht_nhdsGT : Tendsto t atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht_tendsto, .of_forall ht_pos⟩
      have h_Z_lim : Tendsto (fun k ↦ Real.exp ε * min 0
          (t k * (-L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) (t k)))))))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun k ↦ t k *
            (-L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) (t k))))))
            atTop (𝓝 0) := (tendsto_mul_ball_log_lower_bound L).comp ht_nhdsGT
        have hmin0 : Tendsto (fun k ↦ min (0 : ℝ)
            (t k * (-L + Real.log (ENNReal.toReal (volume (Metric.ball (0 : E) (t k)))))))
            atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (0 : ℝ))).min h0
        simpa using (tendsto_const_nhds (x := Real.exp ε)).mul hmin0
      have h_rem_lim : Tendsto (fun k ↦ t k *
          ((∫ y, ψ y ^ 2 * Real.log (ψ y ^ 2) * E_err k y ∂(volume : Measure E)) -
            M k * Real.log (M k))) atTop (𝓝 0) := by
        set K_rem : ℝ :=
          Real.exp ε * (∫ y, |ψ y ^ 2 * Real.log (ψ y ^ 2)| ∂(volume : Measure E)) +
            Real.exp ε * ε
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using ht_tendsto.mul (tendsto_const_nhds (x := K_rem)))
          (fun _ ↦ norm_nonneg _) (fun k ↦ by simpa only [Real.norm_eq_abs] using h_rem_bound k)
      have h_Rk_lim : Tendsto R_k atTop (𝓝 (Real.exp ε * (((C : ℝ) + δ) / 2) * Mg ^ 2)) := by
        have h_lead : Tendsto (fun k ↦
            (Real.exp ε * (((C : ℝ) + δ) / 2) * (Mg + ε * t k) ^ 2 +
              t k * (2 * ((C : ℝ) + δ) * Real.exp ε * (Mg + ε * t k) *
                ∫ y, ψ y * ‖fderiv ℝ ψ y‖ ∂(volume : Measure E)) +
              t k ^ 2 * (2 * ((C : ℝ) + δ) * Real.exp ε *
                ∫ y, ‖fderiv ℝ ψ y‖ ^ 2 ∂(volume : Measure E))) +
            Real.exp ε * ε * t k) atTop (𝓝 (Real.exp ε * (((C : ℝ) + δ) / 2) * Mg ^ 2)) := by
          have hB_lim : Tendsto (fun k ↦ Mg + ε * t k) atTop (𝓝 Mg) := by
            simpa using (tendsto_const_nhds (x := Mg)).add
              ((tendsto_const_nhds (x := ε)).mul ht_tendsto)
          have ht1 : Tendsto (fun k ↦ t k * (2 * ((C : ℝ) + δ) * Real.exp ε * (Mg + ε * t k) *
              ∫ y, ψ y * ‖fderiv ℝ ψ y‖ ∂(volume : Measure E))) atTop (𝓝 0) := by
            simpa using ht_tendsto.mul
              (((tendsto_const_nhds (x := 2 * ((C : ℝ) + δ) * Real.exp ε)).mul hB_lim).mul
                tendsto_const_nhds)
          have ht2 : Tendsto (fun k ↦ t k ^ 2 * (2 * ((C : ℝ) + δ) * Real.exp ε *
              ∫ y, ‖fderiv ℝ ψ y‖ ^ 2 ∂(volume : Measure E))) atTop (𝓝 0) := by
            simpa using (ht_tendsto.pow 2).mul tendsto_const_nhds
          have ht3 : Tendsto (fun k ↦ Real.exp ε * ε * t k) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds (x := Real.exp ε * ε)).mul ht_tendsto
          have hsq_lim : Tendsto (fun k ↦ Real.exp ε * (((C : ℝ) + δ) / 2) * (Mg + ε * t k) ^ 2)
              atTop (𝓝 (Real.exp ε * (((C : ℝ) + δ) / 2) * Mg ^ 2)) :=
            tendsto_const_nhds.mul (hB_lim.pow 2)
          simpa using ((hsq_lim.add ht1).add ht2).add ht3
        simpa [R_k] using (h_lead.sub h_Z_lim).sub h_rem_lim
      exact ge_of_tendsto' h_Rk_lim h_le_Rk
    -- Step 2b: send `ε → 0⁺` in `heps_bound`.
    have heps_seq : ∀ m : ℕ,
        Real.exp (-(1 / ((m : ℝ) + 1))) * mf ≤
          Real.exp (1 / ((m : ℝ) + 1)) * (((C : ℝ) + δ) / 2) * Mg ^ 2 :=
      fun m ↦ heps_bound (1 / ((m : ℝ) + 1)) (by positivity)
    have h_eps0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h_lhs_eps : Tendsto (fun m : ℕ ↦ Real.exp (-(1 / ((m : ℝ) + 1))) * mf)
        atTop (𝓝 mf) := by
      have hneg0 : Tendsto (fun m : ℕ ↦ -(1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using h_eps0.neg
      simpa using ((Real.continuous_exp.tendsto 0).comp hneg0).mul (tendsto_const_nhds (x := mf))
    have h_rhs_eps : Tendsto (fun m : ℕ ↦
        Real.exp (1 / ((m : ℝ) + 1)) * (((C : ℝ) + δ) / 2) * Mg ^ 2)
        atTop (𝓝 ((((C : ℝ) + δ) / 2) * Mg ^ 2)) := by
      simpa using (((Real.continuous_exp.tendsto 0).comp h_eps0).mul tendsto_const_nhds).mul
        tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' h_lhs_eps h_rhs_eps heps_seq
  -- Step 3: send `r → 0⁺` along `r_j = r₁ / (j + 2)` using continuity of `f` and `‖gradient f‖`.
  let r_seq : ℕ → ℝ := fun j ↦ r₁ / ((j : ℝ) + 2)
  have hr_pos : ∀ j : ℕ, 0 < r_seq j := fun j ↦ by dsimp [r_seq]; positivity
  have hr_lt : ∀ j : ℕ, r_seq j < r₁ := fun j ↦ by
    dsimp [r_seq]
    exact div_lt_self hr₁ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hr_lim : Tendsto r_seq atTop (𝓝 0) := by
    dsimp [r_seq]
    have h1 : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun j ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
      ring
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := r₁)).mul h1
  have hf_cont_at : ContinuousAt f x := hf.continuousOn.continuousAt (isOpen_ball.mem_nhds
    (Metric.mem_ball_self hr₁))
  have hgf_cont_at : ContinuousAt (fun y ↦ ‖gradient f y‖) x := by
    have hg_cont : ContinuousOn (gradient f) (Metric.ball x r₁) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
    exact (hg_cont.continuousAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))).norm
  have h_mf_lim : Tendsto (fun j : ℕ ↦ sInf (f '' Metric.closedBall x (r_seq j)))
      atTop (𝓝 (f x)) := by
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.continuousAt_iff.mp hf_cont_at (η / 2) (half_pos hη)
    filter_upwards [(tendsto_order.mp hr_lim).2 ρ hρ] with j hj
    have hne_j : (Metric.closedBall x (r_seq j)).Nonempty :=
      Metric.nonempty_closedBall.mpr (hr_pos j).le
    have hcomp_j : IsCompact (Metric.closedBall x (r_seq j)) := isCompact_closedBall x (r_seq j)
    have hcont_j : ContinuousOn f (Metric.closedBall x (r_seq j)) :=
      hf.continuousOn.mono (Metric.closedBall_subset_ball (hr_lt j))
    have hub : sInf (f '' Metric.closedBall x (r_seq j)) ≤ f x :=
      csInf_le (hcomp_j.image_of_continuousOn hcont_j).bddBelow
        ⟨x, Metric.mem_closedBall_self (hr_pos j).le, rfl⟩
    have hlb : f x - η / 2 ≤ sInf (f '' Metric.closedBall x (r_seq j)) := by
      refine le_csInf (hne_j.image f) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyd : dist y x < ρ := (Metric.mem_closedBall.mp hy).trans_lt hj
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hρ_ball hyd)).1]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have h_Mg_lim :
      Tendsto (fun j : ℕ ↦ sSup ((fun y ↦ ‖gradient f y‖) '' Metric.closedBall x (r_seq j)))
        atTop (𝓝 ‖gradient f x‖) := by
    refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
    obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.continuousAt_iff.mp hgf_cont_at (η / 2) (half_pos hη)
    filter_upwards [(tendsto_order.mp hr_lim).2 ρ hρ] with j hj
    have hne_j : (Metric.closedBall x (r_seq j)).Nonempty :=
      Metric.nonempty_closedBall.mpr (hr_pos j).le
    have hcomp_j : IsCompact (Metric.closedBall x (r_seq j)) := isCompact_closedBall x (r_seq j)
    have hcont_j : ContinuousOn (fun y ↦ ‖gradient f y‖) (Metric.closedBall x (r_seq j)) := by
      have hg_cont : ContinuousOn (gradient f) (Metric.ball x r₁) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
          (hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
      exact (hg_cont.mono (Metric.closedBall_subset_ball (hr_lt j))).norm
    have hlb :
        ‖gradient f x‖ ≤ sSup ((fun y ↦ ‖gradient f y‖) '' Metric.closedBall x (r_seq j)) :=
      le_csSup (hcomp_j.image_of_continuousOn hcont_j).bddAbove
        ⟨x, Metric.mem_closedBall_self (hr_pos j).le, rfl⟩
    have hub : sSup ((fun y ↦ ‖gradient f y‖) '' Metric.closedBall x (r_seq j)) ≤
        ‖gradient f x‖ + η / 2 := by
      refine csSup_le (hne_j.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have hyd : dist y x < ρ := (Metric.mem_closedBall.mp hy).trans_lt hj
      linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hρ_ball hyd)).2]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact le_of_tendsto_of_tendsto' h_mf_lim (tendsto_const_nhds.mul (h_Mg_lim.pow 2))
    (fun j ↦ hball_bound (r_seq j) (hr_pos j) (hr_lt j))

/-- Pointwise PL inequality controlled by any finite upper bound `C : ℝ≥0` on
`ballisticLogSobolevConstant f` (`Theorem~\ref{thm:lower_bound}`, `main.tex:856–867`). -/
theorem sub_le_half_mul_norm_gradient_sq_of_ballisticLogSobolevConstant_le
    {f : E → ℝ} {xStar x : E} (hmin : IsMinOn f Set.univ xStar)
    {r₀ L : ℝ} (hr₀ : 0 < r₀) (hL : 0 ≤ L)
    (hlip : ∀ y ∈ Metric.ball xStar r₀, |f y - f xStar| ≤ L * ‖y - xStar‖)
    (hint : ∀ᶠ t in 𝓝[>] 0, Integrable (fun y ↦ Real.exp (-f y / t)) (volume : Measure E))
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hf : ContDiffOn ℝ 1 f (Metric.ball x r₁))
    {C : ℝ≥0} (hC : ballisticLogSobolevConstant f ≤ (C : ℝ≥0∞)) :
    f x - f xStar ≤ ((C : ℝ) / 2) * ‖gradient f x‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hsub | hnontriv
  · have hxx : x = xStar := Subsingleton.elim x xStar
    rw [hxx, sub_self]
    positivity
  · let f₀ : E → ℝ := fun z ↦ f (xStar + z) - f xStar
    let x₀ : E := x - xStar
    have hf₀0 : f₀ 0 = 0 := by simp [f₀]
    have hmin₀ : IsMinOn f₀ Set.univ 0 := by
      intro z _
      simp only [f₀, add_zero, sub_self, sub_nonneg]
      exact hmin trivial
    have hlip₀ : ∀ y ∈ Metric.ball (0 : E) r₀, |f₀ y| ≤ L * ‖y‖ := by
      intro y hy
      have hy' : xStar + y ∈ Metric.ball xStar r₀ := by
        simpa [dist_eq_norm] using hy
      simpa [f₀] using hlip (xStar + y) hy'
    have hmp : MeasurePreserving (· + xStar) (volume : Measure E) (volume : Measure E) :=
      measurePreserving_add_right (volume : Measure E) xStar
    have hemb : MeasurableEmbedding (· + xStar) :=
      (Homeomorph.addRight xStar).measurableEmbedding
    have hint₀ : ∀ᶠ t in 𝓝[>] 0,
        Integrable (fun y ↦ Real.exp (-f₀ y / t)) (volume : Measure E) := by
      filter_upwards [hint] with t ht
      have ht_tr : Integrable (fun z ↦ Real.exp (-f (xStar + z) / t)) (volume : Measure E) := by
        rw [← hmp.integrable_comp_emb hemb] at ht
        simpa [Function.comp_def, add_comm xStar] using ht
      have heq : (fun z ↦ Real.exp (-f₀ z / t)) =
          fun z ↦ Real.exp (f xStar / t) * Real.exp (-f (xStar + z) / t) := by
        ext z
        dsimp [f₀]
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq]
      exact ht_tr.const_mul _
    have hball_eq : ballisticLogSobolevConstant f₀ = ballisticLogSobolevConstant f := by
      rw [ballisticLogSobolevConstant_def, ballisticLogSobolevConstant_def]
      refine liminf_congr ?_
      filter_upwards [hint] with t ht
      rw [logSobolevConstant_gibbsMeasure_translate_sub xStar t ht]
    have hf₀_c1 : ContDiffOn ℝ 1 f₀ (Metric.ball x₀ r₁) := by
      have hmaps : MapsTo (fun z : E ↦ xStar + z) (Metric.ball x₀ r₁) (Metric.ball x r₁) := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
        have heq : xStar + z - x = z - x₀ := by dsimp [x₀]; abel
        rwa [heq]
      exact (hf.comp (contDiff_const.add contDiff_id).contDiffOn hmaps).sub contDiffOn_const
    have hgrad_eq : gradient f₀ x₀ = gradient f x := by
      have h1 : gradient f₀ x₀ = gradient (fun w ↦ f (xStar + w)) x₀ := by
        rw [gradient, gradient, fderiv_sub_const (f xStar)]
      rw [h1, gradient, gradient]
      have hcomp : (fun w ↦ f (xStar + w)) = (fun w ↦ f (w + xStar)) := by
        ext w; rw [add_comm]
      rw [hcomp, fderiv_comp_add_right]
      have hx_eq : x₀ + xStar = x := sub_add_cancel x xStar
      rw [hx_eq]
    have hres := sub_le_half_mul_norm_gradient_sq_at_zero hf₀0 hmin₀ hr₀ hL hlip₀ hint₀
      hr₁ hf₀_c1 (hball_eq.trans_le hC)
    have hfx : f₀ x₀ = f x - f xStar := by
      dsimp [f₀, x₀]
      rw [add_sub_cancel]
    rwa [hfx, hgrad_eq] at hres

/-- Pointwise lower bound on the ballistic log-Sobolev constant (`Theorem~\ref{thm:lower_bound}`,
`main.tex:856–867`): wherever `f` is locally $C^1$ around `x` and locally Lipschitz around a
global minimizer `xStar` with finite ballistic LSI constant,
`ENNReal.ofReal (f x - f xStar) ≤`
`(1 / 2 : ℝ≥0∞) * ballisticLogSobolevConstant f * ENNReal.ofReal (‖gradient f x‖ ^ 2)`. -/
theorem sub_le_half_ballisticLogSobolevConstant_mul_norm_gradient_sq
    {f : E → ℝ} {xStar x : E} (hmin : IsMinOn f Set.univ xStar)
    (hlip : ∃ r₀ > 0, ∃ L ≥ 0, ∀ y ∈ Metric.ball xStar r₀, |f y - f xStar| ≤ L * ‖y - xStar‖)
    (hint : ∀ᶠ t in 𝓝[>] 0, Integrable (fun y ↦ Real.exp (-f y / t)) (volume : Measure E))
    (hc1 : ∃ r₁ > 0, ContDiffOn ℝ 1 f (Metric.ball x r₁))
    (hfin : ballisticLogSobolevConstant f ≠ ⊤) :
    ENNReal.ofReal (f x - f xStar) ≤
      (1 / 2 : ℝ≥0∞) * ballisticLogSobolevConstant f * ENNReal.ofReal (‖gradient f x‖ ^ 2) := by
  obtain ⟨r₀, hr₀, L, hL, hlip'⟩ := hlip
  obtain ⟨r₁, hr₁, hf⟩ := hc1
  lift ballisticLogSobolevConstant f to ℝ≥0 using hfin with C hC
  have hreal := sub_le_half_mul_norm_gradient_sq_of_ballisticLogSobolevConstant_le
    hmin hr₀ hL hlip' hint hr₁ hf hC.symm.le
  calc ENNReal.ofReal (f x - f xStar)
      ≤ ENNReal.ofReal (((C : ℝ) / 2) * ‖gradient f x‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = (1 / 2 : ℝ≥0∞) * (C : ℝ≥0∞) * ENNReal.ofReal (‖gradient f x‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity), div_eq_mul_inv,
          ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat, one_div]
        ring

end PointwiseLowerBound

section GlobalLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Global Polyak–Łojasiewicz lower bound on the ballistic log-Sobolev constant
(`Theorem~\ref{thm:lower_bound}`, `main.tex:868–875`): if `f` is `C^1` everywhere, attains its
global minimum at `xStar`, and has eventually integrable Gibbs weights as `t → 0⁺`, then
`plConstant f ≤ ballisticLogSobolevConstant f`. -/
theorem plConstant_le_ballisticLogSobolevConstant {f : E → ℝ} {xStar : E}
    (hf : ContDiff ℝ 1 f) (hmin : IsMinOn f Set.univ xStar)
    (hint : ∀ᶠ t in 𝓝[>] 0, Integrable (fun y ↦ Real.exp (-f y / t)) (volume : Measure E)) :
    plConstant f ≤ ballisticLogSobolevConstant f := by
  by_cases htop : ballisticLogSobolevConstant f = ⊤
  · rw [htop]
    exact le_top
  · lift ballisticLogSobolevConstant f to ℝ≥0 using htop with C hC
    have hsInf : sInf (Set.range f) = f xStar := by
      refine le_antisymm (csInf_le ⟨f xStar, by rintro _ ⟨y, rfl⟩; exact hmin trivial⟩ ⟨xStar, rfl⟩)
        (le_csInf ⟨f xStar, ⟨xStar, rfl⟩⟩ ?_)
      rintro _ ⟨y, rfl⟩
      exact hmin trivial
    have hlip_ball : ∃ r₀ > 0, ∃ L ≥ 0,
        ∀ y ∈ Metric.ball xStar r₀, |f y - f xStar| ≤ L * ‖y - xStar‖ := by
      have hlip_on : ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.closedBall xStar 1) :=
        hf.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall xStar 1)
          (isCompact_closedBall xStar 1)
      obtain ⟨L, hL⟩ := hlip_on
      refine ⟨1, zero_lt_one, (L : ℝ), L.coe_nonneg, fun y hy ↦ ?_⟩
      have hd := hL.dist_le_mul y (Metric.ball_subset_closedBall hy)
        xStar (Metric.mem_closedBall_self zero_le_one)
      simpa [Real.dist_eq, dist_eq_norm] using hd
    obtain ⟨r₀, hr₀, L, hL, hlip⟩ := hlip_ball
    refine plConstant_le_of_forall fun x ↦ ?_
    rw [hsInf]
    exact sub_le_half_mul_norm_gradient_sq_of_ballisticLogSobolevConstant_le
      hmin hr₀ hL hlip hint zero_lt_one hf.contDiffOn hC.symm.le

/-- When `f` has a finite ballistic log-Sobolev limit `L`, its Polyak–Łojasiewicz constant is at
most `ENNReal.ofReal L` and in particular is finite (`plConstant f < ⊤`). -/
theorem plConstant_lt_top_of_hasBallisticLogSobolevLimit {f : E → ℝ} {xStar : E} {L : ℝ}
    (hf : ContDiff ℝ 1 f) (hmin : IsMinOn f Set.univ xStar)
    (hint : ∀ᶠ t in 𝓝[>] 0, Integrable (fun y ↦ Real.exp (-f y / t)) (volume : Measure E))
    (hlim : HasBallisticLogSobolevLimit f L) :
    plConstant f ≤ ENNReal.ofReal L ∧ plConstant f < ⊤ := by
  have hball : ballisticLogSobolevConstant f = ENNReal.ofReal L :=
    hlim.liminf_eq
  have hle : plConstant f ≤ ENNReal.ofReal L :=
    (plConstant_le_ballisticLogSobolevConstant hf hmin hint).trans_eq hball
  exact ⟨hle, hle.trans_lt ENNReal.ofReal_lt_top⟩

end GlobalLowerBound

end Papers.arxiv_2411_11415
