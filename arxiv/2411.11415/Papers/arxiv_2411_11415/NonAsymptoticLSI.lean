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

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2411_11415.Normalizing
public import Papers.arxiv_2411_11415.Tightening

import PaperLib.Probability.LogSobolev.BakryEmery
import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Non-Asymptotic Defective Log-Sobolev Inequality

This module formalizes the compactly supported density extension for defective logarithmic
Sobolev inequalities, the $C^2$ compactly supported Bakry–Émery Fisher-information bound (including
anisotropic Gaussian Hessian potentials), and Proposition 14 (`main.tex:1244–1277`) of Chewi and
Stromme (2024, `arXiv:2411.11415`) under standard Lean axioms:

* `defectiveLogSobolevInequality_of_hasCompactSupport`: extends a $(C, D)$-defective log-Sobolev
  inequality ($C, D \ge 0$) from smooth compactly supported test functions to all admissible
  functions in `DefectiveLogSobolevInequality μ C D`.
* `entropy_sq_le_of_contDiff_two_hasCompactSupport_of_strongConvexOn` and
  `entropy_sq_le_anisotropic_gaussianHessian`: Bakry–Émery entropy-Fisher information bound for
  $C^2$ compactly supported functions under strong convexity and anisotropic Gaussian potentials.
* `defectiveLogSobolevInequality_gibbsMeasure_one` and
  `defectiveLogSobolevInequality_gibbsMeasure_of_laplacian_le`: Proposition 14, showing that if
  $f \in C^2(E)$ has a unique minimizer, $\cpl(f) < \infty$, and $\Delta f \le L_0$, then $\mu_t$
  satisfies a $(\cpl(f) t, \cpl(f) L_0 - d)$-defective log-Sobolev inequality.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Metric ProbabilityTheory Real Set TauCeti Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

namespace Papers.arxiv_2411_11415

section TranslationInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Translating a measure by `a : E` preserves `DefectiveLogSobolevInequality μ C D`. -/
theorem DefectiveLogSobolevInequality.map_add_right {μ : Measure E} {C D : ℝ}
    (h : DefectiveLogSobolevInequality μ C D) (a : E) :
    DefectiveLogSobolevInequality (μ.map (· + a)) C D := by
  intro u hu hdu hu2 hu2log
  let v : E → ℝ := fun z ↦ u (z + a)
  have hemb : MeasurableEmbedding (· + a : E → E) :=
    (Homeomorph.addRight a).measurableEmbedding
  have hv_smooth : ContDiff ℝ ∞ v := hu.comp (contDiff_id.add contDiff_const)
  have hv_fderiv (z : E) : fderiv ℝ v z = fderiv ℝ u (z + a) := by
    change fderiv ℝ (fun y ↦ u (y + a)) z = fderiv ℝ u (z + a)
    rw [fderiv_comp_add_right]
  have hdu_v : MemLp (fun z ↦ ‖fderiv ℝ v z‖) 2 μ := by
    rw [show (fun z ↦ ‖fderiv ℝ v z‖) = (fun z ↦ ‖fderiv ℝ u z‖) ∘ (· + a) from
      funext fun z ↦ by simp [hv_fderiv z]]
    exact hemb.memLp_map_measure_iff.mp hdu
  have hv2 : Integrable (fun z ↦ v z ^ 2) μ :=
    hemb.integrable_map_iff.mp hu2
  have hv2log : Integrable (fun z ↦ v z ^ 2 * Real.log (v z ^ 2)) μ :=
    hemb.integrable_map_iff.mp hu2log
  have hint_v2 : ∫ x, u x ^ 2 ∂(μ.map (· + a)) = ∫ z, v z ^ 2 ∂μ :=
    hemb.integral_map (fun x ↦ u x ^ 2)
  have hint_dv : ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂(μ.map (· + a)) =
      ∫ z, ‖fderiv ℝ v z‖ ^ 2 ∂μ := by
    rw [hemb.integral_map (fun x ↦ ‖fderiv ℝ u x‖ ^ 2)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [hv_fderiv z]
  have hent_v : (μ.map (· + a)).entropy (fun x ↦ u x ^ 2) = μ.entropy (fun z ↦ v z ^ 2) := by
    rw [Measure.entropy_def, Measure.entropy_def, hint_v2,
      hemb.integral_map (fun x ↦ u x ^ 2 * Real.log (u x ^ 2))]
  rw [hent_v, hint_dv, hint_v2]
  exact h v hv_smooth hdu_v hv2 hv2log

end TranslationInvariance

section CompactSupportExtension

private lemma tendsto_entropy_of_dominated {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : ℕ → E → ℝ} {f b₁ b₂ : E → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (g n) μ) (hb₁ : Integrable b₁ μ) (hb₂ : Integrable b₂ μ)
    (h1 : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ b₁ x) (h2 : ∀ n, ∀ᵐ x ∂μ, ‖g n x * Real.log (g n x)‖ ≤ b₂ x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ μ.entropy (g n)) atTop (𝓝 (μ.entropy f)) := by
  simp_rw [Measure.entropy_def]
  exact (tendsto_integral_of_dominated_convergence b₂
      (fun n ↦ continuous_mul_log.comp_aestronglyMeasurable (hm n)) hb₂ h2
      (ht.mono fun _ hx ↦ continuous_mul_log.continuousAt.tendsto.comp hx)).sub
    (continuous_mul_log.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence b₁ hm hb₁ h1 ht))

private lemma exists_bump_cutoff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (χ : E → ℝ) (D₀ : ℝ), ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ 0 ≤ D₀ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ Metric.ball (0 : E) 1, χ x = 1) ∧
      (∀ x, ‖fderiv ℝ χ x‖ ≤ D₀) := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbc : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (hbc.continuous_fderiv (by simp)).continuousOn
  refine ⟨b, max D 0, hbc, b.hasCompactSupport, le_max_right _ _,
    fun x ↦ ⟨b.nonneg' x, b.le_one⟩,
    fun x hx ↦ b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), fun x ↦ ?_⟩
  rcases le_or_gt ‖x‖ 2 with hx | hx
  · exact (hD x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
      (le_max_left _ _)
  · have hev : (b : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
        (show x ∈ (Metric.closedBall (0 : E) 2)ᶜ by simpa [dist_zero_right] using hx))
        fun y hy ↦ b.zero_of_le_dist (by
          have hy' : 2 < ‖y‖ := by simpa [dist_zero_right] using hy
          simpa [dist_zero_right] using hy'.le)
    rw [hev.fderiv_eq]; simp

private lemma tendsto_energy_cutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {g χ : E → ℝ} {M D₀ : ℝ} (hg : ContDiff ℝ ∞ g) (hM : ∀ x, |g x| ≤ M)
    (hχc : ContDiff ℝ ∞ χ) (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχball : ∀ x ∈ Metric.ball (0 : E) 1, χ x = 1) (hD' : ∀ x, ‖fderiv ℝ χ x‖ ≤ D₀)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, ‖fderiv ℝ (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * g y) x‖ ^ 2 ∂μ)
      atTop (𝓝 (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)) := by
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have hdu_eq (n : ℕ) (x : E) : fderiv ℝ (fun y ↦ χ (((n : ℝ) + 1)⁻¹ • y) * g y) x =
      g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) +
        χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x := by
    have h1 : HasFDerivAt (fun z : E ↦ χ (((n : ℝ) + 1)⁻¹ • z))
        (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) x :=
      ((hχc.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul ((n : ℝ) + 1)⁻¹)).congr_fderiv (by ext v; simp)
    change fderiv ℝ ((fun z ↦ χ (((n : ℝ) + 1)⁻¹ • z)) * g) x = _
    rw [(h1.mul (hg.differentiable (by simp) x).hasFDerivAt).fderiv, add_comm]
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ 2 * (D₀ * M) ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2)
    (fun n ↦ ((((hχc.comp (contDiff_const.smul contDiff_id)).mul hg).continuous_fderiv
      (by simp)).norm.pow 2).aestronglyMeasurable)
    ((integrable_const _).add (hdg.integrable_sq.const_mul 2)) (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdu_eq n x]
      have hinv : |((n : ℝ) + 1)⁻¹| ≤ 1 := by
        rw [abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      have ha : ‖g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x))‖ ≤ D₀ * M := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        calc |g x| * (|((n : ℝ) + 1)⁻¹| * ‖fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)‖)
            ≤ M * (1 * D₀) := mul_le_mul (hM x)
              (mul_le_mul hinv (hD' _) (norm_nonneg _) zero_le_one) (by positivity) hM_nn
          _ = D₀ * M := by ring
      have hb : ‖χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x‖ ≤ ‖fderiv ℝ g x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ01 _).1]
        exact (mul_le_mul_of_nonneg_right (hχ01 _).2 (norm_nonneg _)).trans_eq (one_mul _)
      calc ‖g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) +
            χ (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x‖ ^ 2
          ≤ (D₀ * M + ‖fderiv ℝ g x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ha hb)) 2
        _ ≤ 2 * (D₀ * M) ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2 := by
            nlinarith [sq_nonneg (D₀ * M - ‖fderiv ℝ g x‖)])
    (.of_forall fun x ↦ by
      refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : E)) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
      filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E) one_pos)] with n hn
      have h1' : fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x) = 0 := by
        have hev : χ =ᶠ[𝓝 (((n : ℝ) + 1)⁻¹ • x)] fun _ ↦ (1 : ℝ) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hn) fun y hy ↦ hχball y hy
        rw [hev.fderiv_eq]; simp
      simp [hdu_eq n x, hχball _ hn, h1'])

private lemma defectiveLogSobolev_of_bdd_cutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C D : ℝ} (_hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hcs : ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      μ.entropy (fun x ↦ u x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ + D * ∫ x, u x ^ 2 ∂μ)
    {g χ : E → ℝ} {M D₀ : ℝ} (hg : ContDiff ℝ ∞ g) (hM : ∀ x, |g x| ≤ M)
    (hχc : ContDiff ℝ ∞ χ) (hχcs : HasCompactSupport χ)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hχball : ∀ x ∈ Metric.ball (0 : E) 1, χ x = 1)
    (hD' : ∀ x, ‖fderiv ℝ χ x‖ ≤ D₀)
    (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) :
    μ.entropy (fun x ↦ g x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ + D * ∫ x, g x ^ 2 ∂μ := by
  let u : ℕ → E → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) * g x
  have hu_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    (hχc.comp (contDiff_const.smul contDiff_id)).mul hg
  have hu_cs (n : ℕ) : HasCompactSupport (u n) :=
    (hχcs.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).mul_right
  have hu_bdd (n : ℕ) (x : E) : |u n x| ≤ M := by
    rw [abs_mul, abs_of_nonneg (hχ01 _).1]
    exact (mul_le_mul (hχ01 _).2 (hM x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hu_tend (x : E) : Tendsto (fun n ↦ u n x) atTop (𝓝 (g x)) := by
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : E)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E) one_pos)] with n hn
    simp [u, hχball _ hn]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hlim_ent : Tendsto (fun n ↦ μ.entropy (fun x ↦ u n x ^ 2)) atTop
      (𝓝 (μ.entropy (fun x ↦ g x ^ 2))) :=
    tendsto_entropy_of_dominated
      (fun n ↦ ((hu_smooth n).continuous.pow 2).aestronglyMeasurable)
      (integrable_const (M ^ 2)) (integrable_const K)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n x) 2)
      (fun n ↦ .of_forall fun x ↦ hK _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n x) 2⟩)
      (.of_forall fun x ↦ (hu_tend x).pow 2)
  have hlim_u2 : Tendsto (fun n ↦ ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 (∫ x, g x ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
      (fun n ↦ ((hu_smooth n).continuous.pow 2).aestronglyMeasurable)
      (integrable_const (M ^ 2))
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n x) 2)
      (.of_forall fun x ↦ (hu_tend x).pow 2)
  have hlim_rhs :
      Tendsto (fun n ↦ 2 * C * ∫ x, ‖fderiv ℝ (u n) x‖ ^ 2 ∂μ + D * ∫ x, u n x ^ 2 ∂μ)
        atTop (𝓝 (2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ + D * ∫ x, g x ^ 2 ∂μ)) :=
    ((tendsto_energy_cutoff μ hg hM hχc hχ01 hχball hD' hdg).const_mul (2 * C)).add
      (hlim_u2.const_mul D)
  exact le_of_tendsto_of_tendsto' hlim_ent hlim_rhs
    fun n ↦ hcs (u n) (hu_smooth n) (hu_cs n)

private def satBump (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private def smoothSat (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, satBump u

private lemma contDiff_satBump : ContDiff ℝ ∞ satBump :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma hasDerivAt_smoothSat (t : ℝ) : HasDerivAt smoothSat (satBump t) t :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_satBump.continuous.intervalIntegrable 0 t)
    (contDiff_satBump.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBump.continuous.continuousAt

private lemma contDiff_smoothSat : ContDiff ℝ ∞ smoothSat :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSat t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSat t).deriv] using contDiff_satBump⟩

private lemma satBump_nonneg (u : ℝ) : 0 ≤ satBump u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBump_le_one (u : ℝ) : satBump u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma smoothSat_odd (t : ℝ) : smoothSat (-t) = -smoothSat t := by
  have hev (u : ℝ) : satBump (-u) = satBump u := by
    simp only [satBump, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
  have hcomp := intervalIntegral.integral_comp_neg (f := satBump) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, hev] at hcomp
  rw [smoothSat, hcomp, intervalIntegral.integral_symm]; rfl

private lemma abs_smoothSat_le (t : ℝ) : |smoothSat t| ≤ min |t| 2 := by
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothSat s ∧ smoothSat s ≤ min s 2 := by
    have hle {a : ℝ} (ha : 0 ≤ a) : smoothSat a ≤ a :=
      (intervalIntegral.integral_mono_on ha (contDiff_satBump.continuous.intervalIntegrable 0 a)
        intervalIntegrable_const fun u _ ↦ satBump_le_one u).trans_eq (by simp)
    refine ⟨intervalIntegral.integral_nonneg hs fun u _ ↦ satBump_nonneg u, le_min (hle hs) ?_⟩
    rcases le_or_gt s 2 with hs2 | hs2
    · exact (hle hs).trans hs2
    · have hzero : ∫ u in (2 : ℝ)..s, satBump u = 0 := by
        rw [intervalIntegral.integral_of_le hs2.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          simp [satBump, Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
      rw [smoothSat, ← intervalIntegral.integral_add_adjacent_intervals
          (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 0 2)
          (contDiff_satBump.continuous.intervalIntegrable (μ := volume) 2 s),
        hzero, add_zero]
      exact hle zero_le_two
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hpos ht).1, abs_of_nonneg ht]; exact (hpos ht).2
  · rw [show smoothSat t = -smoothSat (-t) by rw [smoothSat_odd, neg_neg], abs_neg,
      abs_of_nonneg (hpos (neg_nonneg.mpr ht)).1, abs_of_nonpos ht]
    exact (hpos (neg_nonneg.mpr ht)).2

private lemma smoothSat_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : smoothSat t = t := by
  have hpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : |s| ≤ 1) : smoothSat s = s := by
    rw [smoothSat, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro u hu; rw [uIcc_of_le hs0] at hu
      simp [satBump, Real.smoothTransition.one_of_one_le
          (by linarith [hu.2.trans (abs_le.mp hs1).2] : 1 ≤ 2 - u),
        Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 2 + u)]
  rcases le_total 0 t with ht0 | ht0
  · exact hpos ht0 ht
  · linarith [smoothSat_odd t, hpos (neg_nonneg.mpr ht0) (by simpa using ht)]

private lemma abs_mul_log_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |a * Real.log a| ≤ |b * Real.log b| + 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have habs : |a * Real.log a| ≤ 1 := abs_le.mpr ⟨by linarith [Real.self_sub_one_le_mul_log ha],
      (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha ha1)).trans zero_le_one⟩
    linarith [abs_nonneg (b * Real.log b)]
  · rw [abs_of_nonneg (mul_nonneg ha (Real.log_nonneg ha1.le)),
      abs_of_nonneg (mul_nonneg (ha.trans hab) (Real.log_nonneg (ha1.trans_le hab).le))]
    linarith [mul_le_mul hab (Real.log_le_log (zero_lt_one.trans ha1) hab)
      (Real.log_nonneg ha1.le) (ha.trans hab)]

/-- Extension of a `(C, D)`-defective log-Sobolev inequality (`0 ≤ C`, `0 ≤ D`) from smooth
compactly supported test functions to all admissible functions in
`DefectiveLogSobolevInequality μ C D`. -/
theorem defectiveLogSobolevInequality_of_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcs : ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      μ.entropy (fun x ↦ u x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ + D * ∫ x, u x ^ 2 ∂μ) :
    DefectiveLogSobolevInequality μ C D := by
  obtain ⟨χ, D₀, hχc, hχcs, _, hχ01, hχball, hD'⟩ := exists_bump_cutoff E
  intro f hf hdf hf2 hf2log
  let g : ℕ → E → ℝ := fun n x ↦ ((n : ℝ) + 1) * smoothSat (f x / ((n : ℝ) + 1))
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    contDiff_const.mul (contDiff_smoothSat.comp (hf.div_const _))
  have hg_bdd (n : ℕ) (x : E) : |g n x| ≤ 2 * ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_smoothSat_le _).trans (min_le_right _ _)) hn.le
  have hg_abs_le (n : ℕ) (x : E) : |g n x| ≤ |f x| := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left ((abs_smoothSat_le _).trans (min_le_left _ _))
      hn.le).trans_eq (by rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne'])
  have hg_deriv_le (n : ℕ) (x : E) : ‖fderiv ℝ (g n) x‖ ≤ ‖fderiv ℝ f x‖ := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let α : E → ℝ := (((n : ℝ) + 1)⁻¹ : ℝ) • f
    have hf_at : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
    have hα_at : DifferentiableAt ℝ α x := hf_at.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)
    have hsat_at : DifferentiableAt ℝ smoothSat (α x) :=
      contDiff_smoothSat.differentiable (by simp) (α x)
    have heq : g n = ((n : ℝ) + 1) • (smoothSat ∘ α) := by ext y; simp [g, α, div_eq_inv_mul]
    have hsat_fd : fderiv ℝ smoothSat (α x) = satBump (α x) • ContinuousLinearMap.id ℝ ℝ := by
      rw [(hasDerivAt_smoothSat (α x)).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext_ring (by simp)
    rw [heq, fderiv_const_smul (hsat_at.comp x hα_at), fderiv_comp x hsat_at hα_at, hsat_fd,
      show α = (((n : ℝ) + 1)⁻¹ : ℝ) • f from rfl, fderiv_const_smul hf_at,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn,
      abs_of_pos (inv_pos.mpr hn), abs_of_nonneg (satBump_nonneg _),
      show ((n : ℝ) + 1) * (satBump (α x) * (((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ f x‖)) =
        satBump (α x) * ‖fderiv ℝ f x‖ by field_simp [hn.ne']]
    exact (mul_le_mul_of_nonneg_right (satBump_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  have hgn_tend (x : E) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have habs : |f x / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]
      linarith [(Nat.le_ceil |f x|).trans (Nat.cast_le.mpr hn)]
    simp [g, smoothSat_eq_self_of_abs_le_one habs, mul_div_cancel₀ _ hnpos.ne']
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ g n x ^ 2) ≤
        2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ + D * ∫ x, f x ^ 2 ∂μ := by
    have hdg_n : MemLp (fun x ↦ ‖fderiv ℝ (g n) x‖) 2 μ :=
      hdf.mono' ((hg_smooth n).continuous_fderiv (by simp)).norm.aestronglyMeasurable (.of_forall
        fun x ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hg_deriv_le n x)
    have hgn2 : Integrable (fun x ↦ g n x ^ 2) μ :=
      hf2.mono' ((hg_smooth n).continuous.pow 2).aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2)
    calc μ.entropy (fun x ↦ g n x ^ 2)
        ≤ 2 * C * ∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂μ + D * ∫ x, g n x ^ 2 ∂μ :=
          defectiveLogSobolev_of_bdd_cutoff hC hD hcs (hg_smooth n) (hg_bdd n)
            hχc hχcs hχ01 hχball hD' hdg_n
      _ ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ + D * ∫ x, f x ^ 2 ∂μ :=
          add_le_add
            (mul_le_mul_of_nonneg_left (integral_mono hdg_n.integrable_sq hdf.integrable_sq
              fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hg_deriv_le n x) 2) (by positivity))
            (mul_le_mul_of_nonneg_left (integral_mono hgn2 hf2 fun x ↦ by
              rw [← sq_abs, ← sq_abs (f x)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2) hD)
  refine le_of_tendsto (tendsto_entropy_of_dominated
    (show ∀ n, AEStronglyMeasurable (fun x ↦ g n x ^ 2) μ from
      fun n ↦ ((hg_smooth n).continuous.pow 2).aestronglyMeasurable)
    hf2 (hf2log.abs.add (integrable_const 1))
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_mul_log_le_of_le (sq_nonneg _) (by
        rw [← sq_abs, ← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2))
    (.of_forall fun x ↦ (hgn_tend x).pow 2)) (.of_forall hstep)

end CompactSupportExtension

section BakryEmeryC2

private lemma exists_fderiv_bounds_of_const_outside_c2 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {R c : ℝ}
    (hf : ContDiff ℝ 2 f) (hout : ∀ x, R < ‖x‖ → f x = c) :
    (∃ M₁, ∀ x, ‖fderiv ℝ f x‖ ≤ M₁) ∧ (∃ M₂, ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂) := by
  let R₀ : ℝ := max R 0
  have hfev {x : E} (hx : R₀ < ‖x‖) : f =ᶠ[𝓝 x] fun _ ↦ c :=
    Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
      (show x ∈ (Metric.closedBall (0 : E) R₀)ᶜ by simpa [dist_zero_right] using hx))
      fun y hy ↦ hout y (by
        have hy' : R₀ < ‖y‖ := by simpa [dist_zero_right] using hy
        exact (le_max_left R 0).trans_lt hy')
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) (R₀ + 1)).exists_bound_of_continuousOn
    (hf.continuous_fderiv two_ne_zero).continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : E) (R₀ + 1)).exists_bound_of_continuousOn
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  refine ⟨⟨max M₁ 0, fun x ↦ ?_⟩, ⟨max M₂ 0, fun x ↦ ?_⟩⟩
  · rcases le_or_gt ‖x‖ (R₀ + 1) with hx | hx
    · exact (hM₁ x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
        (le_max_left _ _)
    · rw [(hfev (by linarith)).fderiv_eq]; simp
  · rcases le_or_gt ‖x‖ (R₀ + 1) with hx | hx
    · exact (hM₂ x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
        (le_max_left _ _)
    · have hfd1_ev : fderiv ℝ f =ᶠ[𝓝 x] fun _ ↦ (0 : E →L[ℝ] ℝ) := Filter.eventually_of_mem
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          (show x ∈ (Metric.closedBall (0 : E) R₀)ᶜ by
            simpa [dist_zero_right] using (by linarith : R₀ < ‖x‖)))
        fun y hy ↦ by
          have hy' : R₀ < ‖y‖ := by simpa [dist_zero_right] using hy
          rw [(hfev hy').fderiv_eq]; simp
      rw [hfd1_ev.fderiv_eq, (hasFDerivAt_const (0 : E →L[ℝ] ℝ) x).fderiv]
      exact (norm_zero (E := E →L[ℝ] E →L[ℝ] ℝ)).le.trans (le_max_right M₂ 0)

/-- Bakry–Émery Fisher-information entropy bound for `ContDiff ℝ 2 w` with `HasCompactSupport w`
under `StrongConvexOn univ lam U` (`0 < lam`). -/
theorem entropy_sq_le_of_contDiff_two_hasCompactSupport_of_strongConvexOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {lam : ℝ}
    (hU : StrongConvexOn univ lam U) (hlam : 0 < lam) {w : E → ℝ} (hw : ContDiff ℝ 2 w)
    (hwc : HasCompactSupport w) :
    ((volume : Measure E).tilted (fun x ↦ -U x)).entropy (fun x ↦ w x ^ 2) ≤
      2 * (1 / lam) * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂((volume : Measure E).tilted (fun x ↦ -U x)) := by
  let μ : Measure E := (volume : Measure E).tilted (fun x ↦ -U x)
  have hprob := Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn hU hlam
  obtain ⟨A, hA⟩ := hwc.exists_bound_of_continuous hw.continuous
  have hA' (x : E) : |w x| ≤ A := by simpa [Real.norm_eq_abs] using hA x
  obtain ⟨R, hR⟩ := hwc.isCompact.isBounded.subset_closedBall (0 : E)
  have hzero_out (x : E) (hx : R < ‖x‖) : w x = 0 := by
    by_contra hne
    have hmem := hR (subset_tsupport w hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hsq_le (n : ℕ) (x : E) : w x ^ 2 + ε n ^ 2 ≤ A ^ 2 + 1 := by
    have hε1 : ε n ≤ 1 := by
      dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : w x ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA' x) 2
    nlinarith [hε_pos n]
  have hwd_cont : Continuous (fun x ↦ ‖fderiv ℝ w x‖ ^ 2) :=
    ((hw.continuous_fderiv two_ne_zero).norm).pow 2
  obtain ⟨B, hB⟩ := (exists_fderiv_bounds_of_const_outside_c2 hw hzero_out).1
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ w x ^ 2 + ε n ^ 2) ≤ 2 * (1 / lam) * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by
    let g : E → ℝ := fun x ↦ w x ^ 2 + ε n ^ 2
    let φ : E → ℝ := fun x ↦ Real.log (g x)
    have hg_c2 : ContDiff ℝ 2 g := (hw.pow 2).add contDiff_const
    have hφ_c2 : ContDiff ℝ 2 φ := hg_c2.log fun x ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne'
    obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩⟩ := exists_fderiv_bounds_of_const_outside_c2 hφ_c2
      (R := R) (c := Real.log (ε n ^ 2)) fun x hx ↦ by simp [φ, g, hzero_out x hx]
    have hfish := Measure.entropy_le_div_fisher_of_strongConvexOn hU hlam (hε_pos n)
      (fun x ↦ le_add_of_nonneg_left (sq_nonneg _)) (hsq_le n) hφ_c2 hM₁ hM₂
    have hfd_g (x : E) : fderiv ℝ g x = (2 * w x) • fderiv ℝ w x := by
      simpa [g, smul_smul] using (((hw.differentiable two_ne_zero x).hasFDerivAt.pow 2).add_const
        (ε n ^ 2)).fderiv
    have hnorm_g (x : E) : ‖fderiv ℝ g x‖ ^ 2 / g x ≤ 4 * ‖fderiv ℝ w x‖ ^ 2 := by
      rw [hfd_g x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_right_comm]
      have hratio : (2 * w x) ^ 2 / g x ≤ 4 := by
        rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n)))]
        nlinarith [sq_nonneg (w x), sq_nonneg (ε n)]
      exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    have hint1 : Integrable (fun x ↦ ‖fderiv ℝ g x‖ ^ 2 / g x) μ := Integrable.of_bound
      (((hg_c2.continuous_fderiv two_ne_zero).norm.pow 2).div hg_c2.continuous fun x ↦
        (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_pos (hε_pos n))).ne').aestronglyMeasurable
      (4 * B ^ 2) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _)
          (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
        exact (hnorm_g x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) zero_le_four))
    have hint2 : Integrable (fun x ↦ 4 * ‖fderiv ℝ w x‖ ^ 2) μ :=
      (Integrable.of_bound hwd_cont.aestronglyMeasurable (B ^ 2) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)).const_mul 4
    calc μ.entropy g ≤ (1 / (2 * lam)) * ∫ x, ‖fderiv ℝ g x‖ ^ 2 / g x ∂μ := hfish
      _ ≤ (1 / (2 * lam)) * ∫ x, 4 * ‖fderiv ℝ w x‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono hint1 hint2 hnorm_g) (by positivity)
      _ = 2 * (1 / lam) * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂μ := by rw [integral_const_mul]; ring
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A ^ 2 + 1)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  refine le_of_tendsto (tendsto_entropy_of_dominated
    (show ∀ n, AEStronglyMeasurable (fun x ↦ w x ^ 2 + ε n ^ 2) μ from
      fun _ ↦ ((hw.continuous.pow 2).add continuous_const).aestronglyMeasurable)
    (integrable_const (A ^ 2 + 1)) (integrable_const K)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hsq_le n x)
    (fun n ↦ .of_forall fun x ↦ hK _ ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), hsq_le n x⟩)
    (.of_forall fun x ↦ by
      simpa [ε] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2))) (.of_forall hstep)

/-- A quadratic form `x ↦ (1 / 2) * ⟪x, H x⟫_ℝ` with `c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ` is globally
`c`-strongly convex. -/
theorem strongConvexOn_half_inner_clm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H : E →L[ℝ] E} {c : ℝ}
    (hH : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ) :
    StrongConvexOn univ c (fun x : E ↦ (1 / 2) * ⟪x, H x⟫_ℝ) := by
  let U : E → ℝ := fun x ↦ (1 / 2) * ⟪x, H x⟫_ℝ
  have hU_smooth : ContDiff ℝ 2 U := contDiff_const.mul (by
    simpa [Function.comp_def] using
      ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff (n := 2)).comp
        (contDiff_id.prodMk H.contDiff))
  let D1 : E →L[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := fun x ↦ (1 / 2 : ℝ) • ((innerSL ℝ x).comp H + innerSL ℝ (H x))
      map_add' := fun x y ↦ by ext v; simp; ring
      map_smul' := fun r x ↦ by ext v; simp; ring
      cont := by
        refine (continuous_const_smul (1 / 2 : ℝ)).comp (Continuous.add ?_ ?_)
        · exact ((ContinuousLinearMap.compL ℝ E E ℝ).flip H).continuous.comp
            (innerSL ℝ (E := E)).continuous
        · exact (innerSL ℝ (E := E)).continuous.comp H.continuous }
  have hfderiv1 : fderiv ℝ U = D1 := by
    ext x v
    have hd : HasFDerivAt U
        ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, H x)).comp
          ((ContinuousLinearMap.id ℝ E).prod H))) x :=
      ((hasFDerivAt_id x).inner ℝ H.hasFDerivAt).const_mul (1 / 2 : ℝ)
    rw [hd.fderiv]
    simp only [D1, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm v (H x)]
  refine Measure.strongConvexOn_univ_of_fderiv2_ge hU_smooth fun x v ↦ ?_
  rw [hfderiv1, D1.hasFDerivAt.fderiv]
  simp only [D1, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  have hring : (1 / 2 : ℝ) * (⟪v, H v⟫_ℝ + ⟪H v, v⟫_ℝ) = ⟪v, H v⟫_ℝ := by
    rw [real_inner_comm (x := H v)]; ring
  rw [hring]
  exact hH v

/-- Bakry–Émery Fisher-information entropy bound for an anisotropic Gaussian measure
`volume.tilted (fun x ↦ -(1 / 2) * ⟪x, H x⟫_ℝ)` with `c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ` (`0 < c`). -/
theorem entropy_sq_le_anisotropic_gaussianHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {H : E →L[ℝ] E} {c : ℝ} (hc : 0 < c) (hH : ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ)
    {w : E → ℝ} (hw : ContDiff ℝ 2 w) (hwc : HasCompactSupport w) :
    ((volume : Measure E).tilted (fun x ↦ -(1 / 2) * ⟪x, H x⟫_ℝ)).entropy (fun x ↦ w x ^ 2) ≤
      2 * (1 / c) *
        ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂((volume : Measure E).tilted (fun x ↦ -(1 / 2) * ⟪x, H x⟫_ℝ)) := by
  have heq : (fun x : E ↦ -(1 / 2) * ⟪x, H x⟫_ℝ) = fun x ↦ -((1 / 2) * ⟪x, H x⟫_ℝ) := by
    ext x; ring
  rw [heq]
  exact entropy_sq_le_of_contDiff_two_hasCompactSupport_of_strongConvexOn
    (strongConvexOn_half_inner_clm hH) hc hw hwc

end BakryEmeryC2

section Proposition14

private lemma integrable_finset_sum_fun_nls {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun_nls {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun_nls s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma finrank_le_plConstant_mul_laplacian_at_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0)
    {L₀ : ℝ} (hlap : ∀ x : E, Δ f x ≤ L₀) :
    (Module.finrank ℝ E : ℝ) ≤ (plConstant f).toReal * L₀ := by
  let C := (plConstant f).toReal
  have hC : 0 < C := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  let b := stdOrthonormalBasis ℝ E
  have hf_fd1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hsum_lb : (Module.finrank ℝ E : ℝ) * C⁻¹ ≤ Δ f 0 := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hf_fd1 0)]
    have hterm : ∀ i : Fin (Module.finrank ℝ E),
        C⁻¹ ≤ fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) 0 (b i) := by
      intro i
      have hfd2_eq : fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) 0 (b i) =
          ⟪b i, TauCeti.hessianOperator f 0 (b i)⟫_ℝ := by
        have happ : fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) 0 (b i) =
            fderiv ℝ (fderiv ℝ f) 0 (b i) (b i) := by
          rw [fderiv_clm_apply (hf_fd1 0) (differentiableAt_const (b i))]
          simp
        rw [happ, ← TauCeti.inner_hessianOperator_left, real_inner_comm]
      rw [hfd2_eq]
      have hlb := hessian_lower_bound_of_plConstant_lt_top hf hbdd hpl huniq (b i)
      rwa [b.orthonormal.1 i, one_pow, mul_one] at hlb
    calc (Module.finrank ℝ E : ℝ) * C⁻¹
        = ∑ _ : Fin (Module.finrank ℝ E), C⁻¹ := by simp
      _ ≤ ∑ i : Fin (Module.finrank ℝ E), fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) 0 (b i) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
  have hle_L0 : (Module.finrank ℝ E : ℝ) * C⁻¹ ≤ L₀ := hsum_lb.trans (hlap 0)
  have hmul := mul_le_mul_of_nonneg_left hle_L0 hC.le
  have hcancel : C * ((Module.finrank ℝ E : ℝ) * C⁻¹) = (Module.finrank ℝ E : ℝ) := by
    field_simp [hC.ne']
  linarith

private lemma radial_gibbs_ibp_at_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hint_f : Integrable (fun x ↦ Real.exp (-f x)) (volume : Measure E))
    {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (hucs : HasCompactSupport u) :
    ∫ x, (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ)
        ∂(gibbsMeasure f 1) =
      -(Module.finrank ℝ E : ℝ) * ∫ x, u x ^ 2 ∂(gibbsMeasure f 1) := by
  let g : E → ℝ := fun x ↦ u x ^ 2 * Real.exp (-f x)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hg_c1 : ContDiff ℝ 1 g := (hu1.pow 2).mul (Real.contDiff_exp.comp hf1.neg)
  have hg_cs : HasCompactSupport g := hucs.mono fun x hx hu0 ↦ hx (by simp [g, hu0])
  have hg_fderiv (x v : E) :
      fderiv ℝ g x v =
        (2 * u x * fderiv ℝ u x v - u x ^ 2 * fderiv ℝ f x v) * Real.exp (-f x) := by
    have hdu : HasFDerivAt (fun y ↦ u y ^ 2) ((2 * u x) • fderiv ℝ u x) x := by
      simpa [smul_smul] using (hu1.differentiable one_ne_zero x).hasFDerivAt.pow 2
    have hdf : HasFDerivAt (fun y ↦ Real.exp (-f y))
        ((-Real.exp (-f x)) • fderiv ℝ f x) x := by
      simpa using (hf1.differentiable one_ne_zero x).hasFDerivAt.neg.exp
    rw [show g = (fun y ↦ u y ^ 2) * (fun y ↦ Real.exp (-f y)) from rfl, (hdu.mul hdf).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  let b := stdOrthonormalBasis ℝ E
  have hcoord (i : Fin (Module.finrank ℝ E)) :
      ∫ x, fderiv ℝ g x (b i) * ⟪b i, x⟫_ℝ ∂(volume : Measure E) =
        -∫ x, g x ∂(volume : Measure E) := by
    have hfd_in (x : E) : fderiv ℝ (fun y ↦ ⟪b i, y⟫_ℝ) x (b i) = 1 := by
      change fderiv ℝ (⇑(innerSL ℝ (b i))) x (b i) = 1
      rw [(innerSL ℝ (b i)).hasFDerivAt.fderiv, innerSL_apply_apply, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow]
    have h1 : Integrable (fun x ↦ fderiv ℝ g x (b i) * ⟪b i, x⟫_ℝ) (volume : Measure E) := by
      have hcs1 : HasCompactSupport (fun x ↦ fderiv ℝ g x (b i) * ⟪b i, x⟫_ℝ) :=
        (hg_cs.fderiv_apply ℝ (b i)).mul_right
      have hcont1 : Continuous (fun x ↦ fderiv ℝ g x (b i) * ⟪b i, x⟫_ℝ) :=
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
          (hg_c1.continuous_fderiv one_ne_zero)).mul (continuous_const.inner continuous_id)
      exact hcont1.integrable_of_hasCompactSupport hcs1
    have h2 : Integrable (fun x ↦ g x * fderiv ℝ (fun y ↦ ⟪b i, y⟫_ℝ) x (b i))
        (volume : Measure E) := by
      simp_rw [hfd_in, mul_one]
      exact hg_c1.continuous.integrable_of_hasCompactSupport hg_cs
    have h3 : Integrable (fun x ↦ g x * ⟪b i, x⟫_ℝ) (volume : Measure E) :=
      (hg_c1.continuous.mul (continuous_const.inner continuous_id)).integrable_of_hasCompactSupport
        hg_cs.mul_right
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ ↦ hg_c1.differentiable one_ne_zero x)
      (fun x _ ↦ (innerSL ℝ (b i)).differentiableAt)
    simp only [hfd_in, mul_one] at hibp
    linarith [hibp]
  have hvol :
      ∫ x, (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ) * Real.exp (-f x)
          ∂(volume : Measure E) =
        -(Module.finrank ℝ E : ℝ) * ∫ x, g x ∂(volume : Measure E) := by
    have hpt : (fun x ↦ (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ) *
          Real.exp (-f x)) =
        fun x ↦ ∑ i : Fin (Module.finrank ℝ E), fderiv ℝ g x (b i) * ⟪b i, x⟫_ℝ := by
      ext x
      rw [← b.sum_inner_mul_inner (gradient u x) x, ← b.sum_inner_mul_inner (gradient f x) x,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hg_fderiv x (b i), inner_gradient_left, inner_gradient_left]
      ring
    have hint_i (i : Fin (Module.finrank ℝ E)) :
        Integrable (fun x ↦ fderiv ℝ g x (b i) * ⟪b i, x⟫_ℝ) (volume : Measure E) := by
      have hcs1 : HasCompactSupport (fun x ↦ fderiv ℝ g x (b i) * ⟪b i, x⟫_ℝ) :=
        (hg_cs.fderiv_apply ℝ (b i)).mul_right
      have hcont1 : Continuous (fun x ↦ fderiv ℝ g x (b i) * ⟪b i, x⟫_ℝ) :=
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
          (hg_c1.continuous_fderiv one_ne_zero)).mul (continuous_const.inner continuous_id)
      exact hcont1.integrable_of_hasCompactSupport hcs1
    rw [hpt, integral_finset_sum_fun_nls _ fun i _ ↦ hint_i i]
    simp_rw [hcoord]
    simp [neg_mul]
  let Z : ℝ := ∫ x, Real.exp (-f x / 1) ∂(volume : Measure E)
  have hint_f1 : Integrable (fun x ↦ Real.exp (-f x / 1)) (volume : Measure E) := by
    simpa [div_one] using hint_f
  have hZpos : 0 < Z := gibbsPartition_pos hint_f1
  rw [gibbsMeasure_def, integral_tilted, integral_tilted]
  have h1 : (∫ x, (Real.exp (-f x / 1) / Z) •
        (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ) ∂(volume : Measure E)) =
      Z⁻¹ * ∫ x, (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ) *
        Real.exp (-f x) ∂(volume : Measure E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  have h2 : (∫ x, (Real.exp (-f x / 1) / Z) • (u x ^ 2) ∂(volume : Measure E)) =
      Z⁻¹ * ∫ x, g x ∂(volume : Measure E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv, g]
    ring
  rw [h1, h2, hvol]
  ring

private lemma defectiveLogSobolevInequality_gibbsMeasure_one_at_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = 0)
    (hf0 : f 0 = 0) {L₀ : ℝ} (hlap : ∀ x : E, Δ f x ≤ L₀) :
    DefectiveLogSobolevInequality (gibbsMeasure f 1)
      ((plConstant f).toReal) ((plConstant f).toReal * L₀ - Module.finrank ℝ E) := by
  let d : ℕ := Module.finrank ℝ E
  let C : ℝ := (plConstant f).toReal
  have hC : 0 < C := plConstant_toReal_pos_of_unique_minimizer hbdd hpl huniq
  have hD_nn : 0 ≤ C * L₀ - (d : ℝ) :=
    sub_nonneg.mpr (finrank_le_plConstant_mul_laplacian_at_zero hf hbdd hpl huniq hlap)
  have hint_f1 : Integrable (fun x ↦ Real.exp (-f x / 1)) (volume : Measure E) :=
    integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq zero_lt_one
  have hint_f : Integrable (fun x ↦ Real.exp (-f x)) (volume : Measure E) := by
    simpa [div_one] using hint_f1
  let μ : Measure E := gibbsMeasure f 1
  have hprob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_gibbsMeasure hint_f1
  let Z : ℝ := ∫ x, Real.exp (-f x) ∂(volume : Measure E)
  have hZ_eq : Z = gibbsPartition f 1 := by simp [Z, gibbsPartition_def]
  have hZpos : 0 < Z := hZ_eq ▸ gibbsPartition_pos hint_f1
  let U : E → ℝ := fun x ↦ (1 / (2 * C)) * ‖x‖ ^ 2
  have hU_eq (x : E) : U x = (1 / 2) * ⟪x, (C⁻¹ • ContinuousLinearMap.id ℝ E) x⟫_ℝ := by
    simp only [U, FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hU_sc : StrongConvexOn univ C⁻¹ U := by
    rw [show U = fun x ↦ (1 / 2) * ⟪x, (C⁻¹ • ContinuousLinearMap.id ℝ E) x⟫_ℝ from funext hU_eq]
    exact strongConvexOn_half_inner_clm fun v ↦ by
      simp [inner_smul_right]
  have hint_U : Integrable (fun x ↦ Real.exp (-U x)) (volume : Measure E) :=
    Measure.integrable_exp_neg_of_strongConvexOn hU_sc (inv_pos.mpr hC)
  let γC : Measure E := (volume : Measure E).tilted (fun x ↦ -U x)
  have hprob_γ : IsProbabilityMeasure γC :=
    Measure.isProbabilityMeasure_tilted_neg_of_strongConvexOn hU_sc (inv_pos.mpr hC)
  let ZC : ℝ := ∫ x, Real.exp (-U x) ∂(volume : Measure E)
  have hZCpos : 0 < ZC := integral_exp_pos hint_U
  have hqg (x : E) : U x ≤ f x := by
    have hq := quadratic_growth_unique_minimizer hf hbdd hpl huniq x
    rwa [sub_zero, hf0, sub_zero] at hq
  have hZ_le_ZC : Z ≤ ZC :=
    integral_mono hint_f hint_U fun x ↦ Real.exp_le_exp.mpr (neg_le_neg (hqg x))
  have hlog_ratio_nonpos : Real.log (Z / ZC) ≤ 0 :=
    Real.log_nonpos (div_nonneg hZpos.le hZCpos.le) ((div_le_one hZCpos).mpr hZ_le_ZC)
  refine defectiveLogSobolevInequality_of_hasCompactSupport hC.le hD_nn fun u hu hucs ↦ ?_
  let ψ : E → ℝ := fun x ↦ f x - U x
  let w : E → ℝ := fun x ↦ u x * Real.exp (-(1 / 2) * ψ x)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hU_cinf : ContDiff ℝ ∞ U := by
    simpa [U, real_inner_self_eq_norm_sq, Function.comp_def] using
      contDiff_const.mul
        ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp
          (contDiff_id.prodMk contDiff_id))
  have hψ_c2 : ContDiff ℝ 2 ψ := hf.sub (hU_cinf.of_le (by norm_num))
  have hw_c2 : ContDiff ℝ 2 w := hu2.mul (Real.contDiff_exp.comp (contDiff_const.mul hψ_c2))
  have hw_cs : HasCompactSupport w := hucs.mul_right
  have hbe : γC.entropy (fun x ↦ w x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂γC := by
    have h1 := entropy_sq_le_of_contDiff_two_hasCompactSupport_of_strongConvexOn
      hU_sc (inv_pos.mpr hC) hw_c2 hw_cs
    rwa [one_div, inv_inv] at h1
  have hw2_exp (x : E) : Real.exp (-U x) * w x ^ 2 = Real.exp (-f x) * u x ^ 2 := by
    dsimp [w, ψ]
    calc Real.exp (-U x) * (u x * Real.exp (-(1 / 2) * (f x - U x))) ^ 2
        = u x ^ 2 * (Real.exp (-U x) * (Real.exp (-(1 / 2) * (f x - U x)) *
            Real.exp (-(1 / 2) * (f x - U x)))) := by ring
      _ = u x ^ 2 * Real.exp (-U x + (-(1 / 2) * (f x - U x) + -(1 / 2) * (f x - U x))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (-f x) * u x ^ 2 := by
          rw [show -U x + (-(1 / 2) * (f x - U x) + -(1 / 2) * (f x - U x)) = -f x by ring,
            mul_comm]
  have htilted_γ (h : E → ℝ) :
      ZC * ∫ x, h x ∂γC = ∫ x, Real.exp (-U x) * h x ∂(volume : Measure E) := by
    rw [integral_tilted, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_eq_mul_inv]
    change ZC * (Real.exp (-U x) * ZC⁻¹ * h x) = Real.exp (-U x) * h x
    field_simp [hZCpos.ne']
  have htilted_μ (h : E → ℝ) :
      Z * ∫ x, h x ∂μ = ∫ x, Real.exp (-f x) * h x ∂(volume : Measure E) := by
    dsimp only [μ]
    rw [gibbsMeasure_def, integral_tilted, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, div_one]
    change Z * (Real.exp (-f x) / Z * h x) = Real.exp (-f x) * h x
    field_simp [hZpos.ne']
  have hint_w2 : ZC * ∫ x, w x ^ 2 ∂γC = Z * ∫ x, u x ^ 2 ∂μ := by
    rw [htilted_γ, htilted_μ]
    exact integral_congr_ae (.of_forall hw2_exp)
  have hint_w2log :
      ZC * ∫ x, w x ^ 2 * Real.log (w x ^ 2) ∂γC =
        Z * ∫ x, u x ^ 2 * Real.log (u x ^ 2) ∂μ - Z * ∫ x, ψ x * u x ^ 2 ∂μ := by
    rw [htilted_γ, htilted_μ, htilted_μ, ← integral_sub]
    · refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      by_cases hux : u x = 0
      · simp [w, hux]
      · have hu2_pos : 0 < u x ^ 2 := sq_pos_of_ne_zero hux
        have hw2_eq : w x ^ 2 = u x ^ 2 * Real.exp (-ψ x) := by
          dsimp [w]
          rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; ring
        rw [← mul_assoc, hw2_exp x, hw2_eq, Real.log_mul hu2_pos.ne' (Real.exp_pos _).ne',
          Real.log_exp]
        ring
    · exact ((Real.continuous_exp.comp hf1.continuous.neg).mul
        (continuous_mul_log.comp (hu2.continuous.pow 2))).integrable_of_hasCompactSupport
        (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
    · exact ((Real.continuous_exp.comp hf1.continuous.neg).mul
        (hψ_c2.continuous.mul (hu2.continuous.pow 2))).integrable_of_hasCompactSupport
        (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hent_rel :
      ZC * γC.entropy (fun x ↦ w x ^ 2) =
        Z * μ.entropy (fun x ↦ u x ^ 2) - Z * ∫ x, ψ x * u x ^ 2 ∂μ -
          Z * Real.log (Z / ZC) * ∫ x, u x ^ 2 ∂μ := by
    let M : ℝ := ∫ x, u x ^ 2 ∂μ
    have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
    have hgw2 : ∫ x, w x ^ 2 ∂γC = (Z / ZC) * M := by
      have h1 := congrArg (ZC⁻¹ * ·) hint_w2
      field_simp [hZCpos.ne'] at h1 ⊢
      linarith
    rw [Measure.entropy_def, Measure.entropy_def, mul_sub, hint_w2log, hgw2]
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · have hM0' : ∫ x, u x ^ 2 ∂μ = 0 := hM0.symm
      have hM0'' : M = 0 := hM0.symm
      rw [hM0', hM0'']
      simp
    · have hq_pos : 0 < Z / ZC := div_pos hZpos hZCpos
      rw [Real.log_mul hq_pos.ne' hMpos.ne']
      have halg : ZC * ((Z / ZC) * M * (Real.log (Z / ZC) + Real.log M)) =
          Z * (M * Real.log M) + Z * Real.log (Z / ZC) * M := by
        field_simp [hZCpos.ne']; ring
      linarith
  have hgradU (x : E) : gradient U x = C⁻¹ • x := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, inner_smul_left, conj_trivial]
    have hd : HasFDerivAt U ((1 / (2 * C)) • ((2 : ℝ) • innerSL ℝ x)) x := by
      have hnorm_sq : (fun y : E ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ :=
        (funext real_inner_self_eq_norm_sq).symm
      have hd1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
        rw [hnorm_sq]
        exact ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv
          (ContinuousLinearMap.ext fun y ↦ by simp [two_smul, real_inner_comm])
      exact hd1.const_mul (1 / (2 * C))
    rw [hd.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hgradψ (x : E) : gradient ψ x = gradient f x - C⁻¹ • x := by
    have hdψ : fderiv ℝ ψ x = fderiv ℝ f x - fderiv ℝ U x :=
      fderiv_sub (hf1.differentiable one_ne_zero x) (hU_cinf.differentiable (by simp) x)
    rw [gradient, hdψ, map_sub, ← gradient, ← gradient, hgradU]
  have hgradw (x : E) :
      gradient w x =
        Real.exp (-(1 / 2) * ψ x) • (gradient u x - ((1 / 2) * u x) • gradient ψ x) := by
    apply ext_inner_right ℝ
    intro v
    have hdu : HasFDerivAt u (fderiv ℝ u x) x := (hu2.differentiable two_ne_zero x).hasFDerivAt
    have hdψ : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ_c2.differentiable two_ne_zero x).hasFDerivAt
    have hdexp : HasFDerivAt (fun y ↦ Real.exp (-(1 / 2) * ψ y))
        ((-(1 / 2) * Real.exp (-(1 / 2) * ψ x)) • fderiv ℝ ψ x) x :=
      (hdψ.const_mul (-(1 / 2))).exp.congr_fderiv
        (ContinuousLinearMap.ext fun y ↦ by simp; ring)
    have hdw : HasFDerivAt w
        (u x • ((-(1 / 2) * Real.exp (-(1 / 2) * ψ x)) • fderiv ℝ ψ x) +
          Real.exp (-(1 / 2) * ψ x) • fderiv ℝ u x) x :=
      hdu.mul hdexp
    rw [inner_gradient_left, hdw.fderiv, inner_smul_left, inner_sub_left,
      inner_smul_left, inner_gradient_left, inner_gradient_left]
    simp only [add_apply, smul_apply, smul_eq_mul, conj_trivial]
    ring
  have henergy_pt (x : E) :
      Real.exp (-U x) * ‖fderiv ℝ w x‖ ^ 2 =
        Real.exp (-f x) *
          (‖gradient u x‖ ^ 2 - u x * ⟪gradient f x, gradient u x⟫_ℝ +
            (1 / 4) * (‖gradient f x‖ ^ 2 * u x ^ 2) +
            (1 / 2) * C⁻¹ *
              (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ) +
            (1 / 4) * C⁻¹ ^ 2 * (‖x‖ ^ 2 * u x ^ 2)) := by
    have hfnorm : ‖fderiv ℝ w x‖ ^ 2 = ‖gradient w x‖ ^ 2 := by
      rw [gradient, LinearIsometryEquiv.norm_map]
    rw [hfnorm, hgradw x, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
      ← mul_assoc]
    have hexp_comb : Real.exp (-U x) * Real.exp (-(1 / 2) * ψ x) ^ 2 = Real.exp (-f x) := by
      dsimp [ψ]
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hexp_comb]
    congr 1
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, inner_smul_right, hgradψ x,
      inner_sub_right, inner_smul_right, norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs]
    have habs_u : |1 / 2 * u x| ^ 2 = 1 / 4 * u x ^ 2 := by
      rw [sq_abs]; ring
    have habs_c : |C⁻¹| ^ 2 = C⁻¹ ^ 2 := sq_abs C⁻¹
    rw [mul_pow, habs_u, habs_c, real_inner_comm (gradient u x) (gradient f x)]
    ring
  have hcs_fun {h : E → ℝ} (hh : Continuous h) :
      Integrable (fun x ↦ Real.exp (-f x) * (h x * u x ^ 2)) (volume : Measure E) :=
    ((Real.continuous_exp.comp hf1.continuous.neg).mul
      (hh.mul (hu2.continuous.pow 2))).integrable_of_hasCompactSupport
      (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hcs_grad {h : E → ℝ} (hh : Continuous h) :
      Integrable (fun x ↦ Real.exp (-f x) * (u x * h x)) (volume : Measure E) :=
    ((Real.continuous_exp.comp hf1.continuous.neg).mul
      (hu2.continuous.mul hh)).integrable_of_hasCompactSupport
      (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hgradu_cont : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu2.continuous_fderiv two_ne_zero)
  have hgradf_cont : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf1.continuous_fderiv one_ne_zero)
  have hint_t1 : Integrable (fun x ↦ Real.exp (-f x) * ‖gradient u x‖ ^ 2) (volume : Measure E) :=
    ((Real.continuous_exp.comp hf1.continuous.neg).mul
      (hgradu_cont.norm.pow 2)).integrable_of_hasCompactSupport
      ((hucs.gradient (𝕜 := ℝ)).mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_t2 : Integrable (fun x ↦ Real.exp (-f x) * (u x * ⟪gradient f x, gradient u x⟫_ℝ))
      (volume : Measure E) :=
    hcs_grad (hgradf_cont.inner hgradu_cont)
  have hint_t3 : Integrable (fun x ↦ Real.exp (-f x) * ((1 / 4) * (‖gradient f x‖ ^ 2 * u x ^ 2)))
      (volume : Measure E) := by
    have heq : (fun x ↦ Real.exp (-f x) * ((1 / 4) * (‖gradient f x‖ ^ 2 * u x ^ 2))) =
        fun x ↦ Real.exp (-f x) * (((1 / 4 : ℝ) * ‖gradient f x‖ ^ 2) * u x ^ 2) := by
      ext x; ring
    rw [heq]
    exact hcs_fun (continuous_const.mul (hgradf_cont.norm.pow 2))
  have hint_t4 : Integrable (fun x ↦ Real.exp (-f x) *
      ((1 / 2) * C⁻¹ * (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ)))
      (volume : Measure E) := by
    have heq : (fun x ↦ Real.exp (-f x) *
          ((1 / 2) * C⁻¹ * (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ))) =
        fun x ↦ (1 / 2) * C⁻¹ * (2 * (Real.exp (-f x) * (u x * ⟪gradient u x, x⟫_ℝ)) -
          Real.exp (-f x) * (⟪gradient f x, x⟫_ℝ * u x ^ 2)) := by
      ext x; ring
    rw [heq]
    exact (((hcs_grad (hgradu_cont.inner continuous_id)).const_mul 2).sub
      (hcs_fun (hgradf_cont.inner continuous_id))).const_mul _
  have hint_t5 : Integrable (fun x ↦ Real.exp (-f x) * ((1 / 4) * C⁻¹ ^ 2 * (‖x‖ ^ 2 * u x ^ 2)))
      (volume : Measure E) := by
    have heq : (fun x ↦ Real.exp (-f x) * ((1 / 4) * C⁻¹ ^ 2 * (‖x‖ ^ 2 * u x ^ 2))) =
        fun x ↦ Real.exp (-f x) * (((1 / 4 : ℝ) * C⁻¹ ^ 2 * ‖x‖ ^ 2) * u x ^ 2) := by
      ext x; ring
    rw [heq]
    exact hcs_fun (continuous_const.mul (continuous_norm.pow 2))
  have henergy_int :
      ZC * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂γC =
        Z * (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ - ∫ x, ⟪gradient f x, gradient u x⟫_ℝ * u x ∂μ +
          (1 / 4) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ +
          (1 / 2) * C⁻¹ *
            ∫ x, (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ) ∂μ +
          (1 / 4) * C⁻¹ ^ 2 * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ) := by
    rw [htilted_γ]
    have heq_sum : (fun x ↦ Real.exp (-U x) * ‖fderiv ℝ w x‖ ^ 2) =
        fun x ↦ (((Real.exp (-f x) * ‖gradient u x‖ ^ 2 -
          Real.exp (-f x) * (u x * ⟪gradient f x, gradient u x⟫_ℝ)) +
          Real.exp (-f x) * ((1 / 4) * (‖gradient f x‖ ^ 2 * u x ^ 2))) +
          Real.exp (-f x) *
            ((1 / 2) * C⁻¹ * (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ))) +
          Real.exp (-f x) * ((1 / 4) * C⁻¹ ^ 2 * (‖x‖ ^ 2 * u x ^ 2)) := by
      ext x; rw [henergy_pt x]; ring
    rw [heq_sum]
    have hint_12 : Integrable (fun x ↦
        Real.exp (-f x) * ‖gradient u x‖ ^ 2 -
          Real.exp (-f x) * (u x * ⟪gradient f x, gradient u x⟫_ℝ)) (volume : Measure E) :=
      hint_t1.sub hint_t2
    have hint_123 : Integrable (fun x ↦
        Real.exp (-f x) * ‖gradient u x‖ ^ 2 -
          Real.exp (-f x) * (u x * ⟪gradient f x, gradient u x⟫_ℝ) +
          Real.exp (-f x) * ((1 / 4) * (‖gradient f x‖ ^ 2 * u x ^ 2))) (volume : Measure E) :=
      hint_12.add hint_t3
    have hint_1234 : Integrable (fun x ↦
        Real.exp (-f x) * ‖gradient u x‖ ^ 2 -
          Real.exp (-f x) * (u x * ⟪gradient f x, gradient u x⟫_ℝ) +
          Real.exp (-f x) * ((1 / 4) * (‖gradient f x‖ ^ 2 * u x ^ 2)) +
          Real.exp (-f x) *
            ((1 / 2) * C⁻¹ * (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ)))
        (volume : Measure E) :=
      hint_123.add hint_t4
    rw [integral_add hint_1234 hint_t5, integral_add hint_123 hint_t4,
      integral_add hint_12 hint_t3, integral_sub hint_t1 hint_t2]
    have h1 : (∫ x, Real.exp (-f x) * ‖gradient u x‖ ^ 2 ∂(volume : Measure E)) =
        Z * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ := by
      rw [htilted_μ]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have hfn : ‖fderiv ℝ u x‖ ^ 2 = ‖gradient u x‖ ^ 2 := by
        rw [gradient, LinearIsometryEquiv.norm_map]
      rw [hfn]
    have h2 : (∫ x, Real.exp (-f x) * (u x * ⟪gradient f x, gradient u x⟫_ℝ)
          ∂(volume : Measure E)) =
        Z * ∫ x, ⟪gradient f x, gradient u x⟫_ℝ * u x ∂μ := by
      rw [htilted_μ]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); ring
    have h3 : (∫ x, Real.exp (-f x) * ((1 / 4) * (‖gradient f x‖ ^ 2 * u x ^ 2))
          ∂(volume : Measure E)) =
        Z * ((1 / 4) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ) := by
      rw [← integral_const_mul, htilted_μ]
    have h4 : (∫ x, Real.exp (-f x) *
          ((1 / 2) * C⁻¹ * (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ))
          ∂(volume : Measure E)) =
        Z * ((1 / 2) * C⁻¹ *
          ∫ x, (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ) ∂μ) := by
      rw [← integral_const_mul, htilted_μ]
    have h5 : (∫ x, Real.exp (-f x) * ((1 / 4) * C⁻¹ ^ 2 * (‖x‖ ^ 2 * u x ^ 2))
          ∂(volume : Measure E)) =
        Z * ((1 / 4) * C⁻¹ ^ 2 * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ) := by
      rw [← integral_const_mul, htilted_μ]
    rw [h1, h2, h3, h4, h5]
    ring
  have hibp_f := integral_inner_gradient_mul_gibbsMeasure hf zero_lt_one hint_f1 hu hucs
  have hibp_rad := radial_gibbs_ibp_at_one hf hint_f hu hucs
  have hbe_Z :
      Z * (μ.entropy (fun x ↦ u x ^ 2) - ∫ x, ψ x * u x ^ 2 ∂μ -
          Real.log (Z / ZC) * ∫ x, u x ^ 2 ∂μ) ≤
        Z * (2 * C * (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ - ∫ x, ⟪gradient f x, gradient u x⟫_ℝ * u x ∂μ +
          (1 / 4) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ +
          (1 / 2) * C⁻¹ *
            ∫ x, (2 * u x * ⟪gradient u x, x⟫_ℝ - u x ^ 2 * ⟪gradient f x, x⟫_ℝ) ∂μ +
          (1 / 4) * C⁻¹ ^ 2 * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ)) := by
    have hmul := mul_le_mul_of_nonneg_left hbe hZCpos.le
    rw [hent_rel, show ZC * (2 * C * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂γC) =
      2 * C * (ZC * ∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂γC) by ring, henergy_int] at hmul
    linarith
  have hcancel_Z := le_of_mul_le_mul_left hbe_Z hZpos
  rw [hibp_f, hibp_rad] at hcancel_Z
  have hlog_drop : 0 ≤ -Real.log (Z / ZC) * ∫ x, u x ^ 2 ∂μ :=
    mul_nonneg (neg_nonneg.mpr hlog_ratio_nonpos) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hpl_drop :
      ∫ x, ψ x * u x ^ 2 ∂μ + (1 / (2 * C)) * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ -
        (C / 2) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ ≤ 0 := by
    have hcomb :
        ∫ x, ψ x * u x ^ 2 ∂μ + (1 / (2 * C)) * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ -
          (C / 2) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ =
        ∫ x, (f x - (C / 2) * ‖gradient f x‖ ^ 2) * u x ^ 2 ∂μ := by
      have hint_a : Integrable (fun x ↦ ψ x * u x ^ 2) μ :=
        (hψ_c2.continuous.mul (hu2.continuous.pow 2)).integrable_of_hasCompactSupport
          (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
      have hint_b : Integrable (fun x ↦ (1 / (2 * C)) * (‖x‖ ^ 2 * u x ^ 2)) μ :=
        (continuous_const.mul
          ((continuous_norm.pow 2).mul (hu2.continuous.pow 2))).integrable_of_hasCompactSupport
          (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
      have hint_c : Integrable (fun x ↦ (C / 2) * (‖gradient f x‖ ^ 2 * u x ^ 2)) μ :=
        (continuous_const.mul
          ((hgradf_cont.norm.pow 2).mul (hu2.continuous.pow 2))).integrable_of_hasCompactSupport
          (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
      have hint_ab :
          Integrable (fun x ↦ ψ x * u x ^ 2 + (1 / (2 * C)) * (‖x‖ ^ 2 * u x ^ 2)) μ :=
        hint_a.add hint_b
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint_a hint_b,
        ← integral_sub hint_ab hint_c]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp [ψ, U]
      ring
    rw [hcomb]
    refine integral_nonpos_of_ae (.of_forall fun x ↦ ?_)
    have hpl_x := sub_sInf_le_half_plConstant_mul_norm_gradient_sq hpl.ne x
    rw [← (huniq 0).mpr rfl, hf0, sub_zero] at hpl_x
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpl_x) (sq_nonneg _)
  have hlap_bound :
      C * ∫ x, Δ f x * u x ^ 2 ∂μ ≤ C * L₀ * ∫ x, u x ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul]
    have hint_l : Integrable (fun x ↦ C * (Δ f x * u x ^ 2)) μ := by
      have hlap_cont : Continuous (Δ f) := by
        rw [show Δ f = fun x ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ f) x) from
          funext fun x ↦ TauCeti.laplacian_eq_traceL f x]
        exact TauCeti.traceL.continuous.comp
          ((hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
      exact (continuous_const.mul
        (hlap_cont.mul (hu2.continuous.pow 2))).integrable_of_hasCompactSupport
        (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
    have hint_r : Integrable (fun x ↦ C * L₀ * u x ^ 2) μ :=
      (continuous_const.mul (hu2.continuous.pow 2)).integrable_of_hasCompactSupport
        (hucs.mono fun x hx h0 ↦ hx (by simp [h0]))
    refine integral_mono hint_l hint_r fun x ↦ ?_
    calc C * (Δ f x * u x ^ 2)
        = C * Δ f x * u x ^ 2 := by ring
      _ ≤ C * L₀ * u x ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlap x) hC.le) (sq_nonneg _)
  have hcancel_C :
      2 * C * ((1 / 2) * C⁻¹ * (-(d : ℝ) * ∫ x, u x ^ 2 ∂μ)) = -(d : ℝ) * ∫ x, u x ^ 2 ∂μ := by
    have hCne : C ≠ 0 := hC.ne'
    calc 2 * C * ((1 / 2) * C⁻¹ * (-(d : ℝ) * ∫ x, u x ^ 2 ∂μ))
        = (C * C⁻¹) * (-(d : ℝ) * ∫ x, u x ^ 2 ∂μ) := by ring
      _ = -(d : ℝ) * ∫ x, u x ^ 2 ∂μ := by rw [mul_inv_cancel₀ hCne, one_mul]
  have hcancel_C2 :
      2 * C * ((1 / 4) * C⁻¹ ^ 2 * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ) =
        (1 / (2 * C)) * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ := by
    have hCne : C ≠ 0 := hC.ne'
    calc 2 * C * ((1 / 4) * C⁻¹ ^ 2 * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ)
        = ((C * C⁻¹) * (1 / 2) * C⁻¹) * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ := by ring
      _ = (1 / (2 * C)) * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ := by
          rw [mul_inv_cancel₀ hCne]; ring
  have hident :
      2 * C * (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ -
          ((1 / (2 * 1)) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ -
            (1 / 2) * ∫ x, Δ f x * u x ^ 2 ∂μ) +
          (1 / 4) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ +
          (1 / 2) * C⁻¹ * (-(d : ℝ) * ∫ x, u x ^ 2 ∂μ) +
          (1 / 4) * C⁻¹ ^ 2 * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ) =
        2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ - (C / 2) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ +
          C * ∫ x, Δ f x * u x ^ 2 ∂μ - (d : ℝ) * ∫ x, u x ^ 2 ∂μ +
          (1 / (2 * C)) * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ := by
    calc 2 * C * (∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ -
            ((1 / (2 * 1)) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ -
              (1 / 2) * ∫ x, Δ f x * u x ^ 2 ∂μ) +
            (1 / 4) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ +
            (1 / 2) * C⁻¹ * (-(d : ℝ) * ∫ x, u x ^ 2 ∂μ) +
            (1 / 4) * C⁻¹ ^ 2 * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ)
        = 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ - (C / 2) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ +
            C * ∫ x, Δ f x * u x ^ 2 ∂μ +
            2 * C * ((1 / 2) * C⁻¹ * (-(d : ℝ) * ∫ x, u x ^ 2 ∂μ)) +
            2 * C * ((1 / 4) * C⁻¹ ^ 2 * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ) := by ring
      _ = 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ - (C / 2) * ∫ x, ‖gradient f x‖ ^ 2 * u x ^ 2 ∂μ +
            C * ∫ x, Δ f x * u x ^ 2 ∂μ - (d : ℝ) * ∫ x, u x ^ 2 ∂μ +
            (1 / (2 * C)) * ∫ x, ‖x‖ ^ 2 * u x ^ 2 ∂μ := by
          rw [hcancel_C, hcancel_C2]; ring
  rw [hident] at hcancel_Z
  dsimp [C, d] at hcancel_Z hpl_drop hlap_bound ⊢
  linarith [show (plConstant f).toReal * L₀ * ∫ x, u x ^ 2 ∂μ -
      (Module.finrank ℝ E : ℝ) * ∫ x, u x ^ 2 ∂μ =
      ((plConstant f).toReal * L₀ - (Module.finrank ℝ E : ℝ)) * ∫ x, u x ^ 2 ∂μ by ring]

/-- **Proposition 14 (`main.tex:1244–1277`, Non-asymptotic defective log-Sobolev inequality at
unit temperature)**: if $f \in C^2(E)$ admits a unique minimizer, $\cpl(f) < \infty$, and
$\Delta f \le L_0$, then $\mu_1 \propto e^{-f}$ satisfies a
$(\cpl(f), \cpl(f) L_0 - d)$-defective log-Sobolev inequality. -/
theorem defectiveLogSobolevInequality_gibbsMeasure_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L₀ : ℝ} (hlap : ∀ x : E, Δ f x ≤ L₀) :
    DefectiveLogSobolevInequality (gibbsMeasure f 1)
      ((plConstant f).toReal) ((plConstant f).toReal * L₀ - Module.finrank ℝ E) := by
  have hint_f1 : Integrable (fun x ↦ Real.exp (-f x / 1)) (volume : Measure E) :=
    integrable_exp_neg_div_of_plConstant_lt_top hf hbdd hpl huniq zero_lt_one
  have _ : IsProbabilityMeasure (gibbsMeasure f 1) := isProbabilityMeasure_gibbsMeasure hint_f1
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hfin0 : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    have hpl0 : plConstant f = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine plConstant_le_of_forall fun x ↦ ?_
      have hmin : f x = sInf (Set.range f) := (huniq x).mpr (Subsingleton.elim x xStar)
      simp [hmin]
    intro u _ _ _ _
    have hu_const : (fun x ↦ u x ^ 2) = fun _ ↦ u xStar ^ 2 := by
      ext x; rw [Subsingleton.elim x xStar]
    rw [hu_const, Measure.entropy_const, hpl0, hfin0]
    simp
  · let f₀ : E → ℝ := fun z ↦ f (xStar + z) - f xStar
    have hf₀ : ContDiff ℝ 2 f₀ := (hf.comp (contDiff_const.add contDiff_id)).sub contDiff_const
    have hbdd₀ : BddBelow (Set.range f₀) := by
      obtain ⟨m, hm⟩ := hbdd
      exact ⟨m - f xStar, by rintro _ ⟨z, rfl⟩; exact sub_le_sub_right (hm ⟨xStar + z, rfl⟩) _⟩
    have hpl_eq : plConstant f₀ = plConstant f := plConstant_translate_sub hbdd xStar
    have hpl₀ : plConstant f₀ < ⊤ := hpl_eq.symm ▸ hpl
    have hinf_f : sInf (Set.range f) = f xStar := ((huniq xStar).mpr rfl).symm
    have hinf_f₀ : sInf (Set.range f₀) = 0 := by
      refine le_antisymm ?_ ?_
      · exact (csInf_le hbdd₀ ⟨0, rfl⟩).trans_eq (by simp [f₀])
      · refine le_csInf ⟨f₀ 0, ⟨0, rfl⟩⟩ ?_
        rintro _ ⟨z, rfl⟩
        dsimp [f₀]
        linarith [csInf_le hbdd ⟨xStar + z, rfl⟩, hinf_f]
    have huniq₀ : ∀ z : E, f₀ z = sInf (Set.range f₀) ↔ z = 0 := by
      intro z
      rw [hinf_f₀]
      dsimp [f₀]
      rw [sub_eq_zero, ← hinf_f, huniq (xStar + z)]
      exact ⟨fun h ↦ add_left_cancel (h.trans (add_zero xStar).symm), fun h ↦ by simp [h]⟩
    have hf₀0 : f₀ 0 = 0 := by simp [f₀]
    have hlap₀ : ∀ z : E, Δ f₀ z ≤ L₀ := by
      intro z
      let b := stdOrthonormalBasis ℝ E
      have hf_fd1 : Differentiable ℝ (fderiv ℝ f) :=
        (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
      have hf₀_fd1 : Differentiable ℝ (fderiv ℝ f₀) :=
        (hf₀.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
      have hfd_f₀ : fderiv ℝ f₀ = fun y ↦ fderiv ℝ f (xStar + y) := by
        ext y v
        have hcomp : (fun w ↦ f (xStar + w)) = fun w ↦ f (w + xStar) := by
          ext w; rw [add_comm]
        change fderiv ℝ (fun w ↦ f (xStar + w) - f xStar) y v = _
        rw [fderiv_sub_const, hcomp, fderiv_comp_add_right, add_comm]
      have hlap_eq : Δ f₀ z = Δ f (xStar + z) := by
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hf₀_fd1 z),
          TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hf_fd1 (xStar + z))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        let g_i : E → ℝ := fun w ↦ fderiv ℝ f w (b i)
        have heq1 : (fun y ↦ fderiv ℝ f₀ y (b i)) = fun y ↦ g_i (y + xStar) := by
          ext y; rw [hfd_f₀]; simp [g_i, add_comm]
        rw [heq1, fderiv_comp_add_right (a := xStar), add_comm]
      rw [hlap_eq]
      exact hlap (xStar + z)
    have hdls₀ := defectiveLogSobolevInequality_gibbsMeasure_one_at_zero
      hf₀ hbdd₀ hpl₀ huniq₀ hf₀0 hlap₀
    rw [hpl_eq] at hdls₀
    have hmp : MeasurePreserving (· + xStar) (volume : Measure E) (volume : Measure E) :=
      measurePreserving_add_right (volume : Measure E) xStar
    have hint_tr : Integrable (fun z ↦ Real.exp (-f (xStar + z) / 1)) (volume : Measure E) := by
      rw [← hmp.integrable_comp_emb (Homeomorph.addRight xStar).measurableEmbedding] at hint_f1
      simpa [Function.comp_def, add_comm xStar] using hint_f1
    have hmeas_eq : gibbsMeasure f 1 = (gibbsMeasure f₀ 1).map (· + xStar) := by
      rw [gibbsMeasure_sub_const 1 (f xStar) hint_tr, map_add_right_gibbsMeasure f xStar 1]
    rw [hmeas_eq]
    exact hdls₀.map_add_right xStar

/-- **Proposition 14 (`main.tex:1244–1277`, rescaled to temperature `t > 0`)**: if $f \in C^2(E)$
admits a unique minimizer, $\cpl(f) < \infty$, and $\Delta f \le L_0$, then $\mu_t \propto e^{-f/t}$
satisfies a $(\cpl(f) t, \cpl(f) L_0 - d)$-defective log-Sobolev inequality for every $t > 0$. -/
theorem defectiveLogSobolevInequality_gibbsMeasure_of_laplacian_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (hbdd : BddBelow (Set.range f))
    (hpl : plConstant f < ⊤) {xStar : E}
    (huniq : ∀ y : E, f y = sInf (Set.range f) ↔ y = xStar)
    {L₀ : ℝ} (hlap : ∀ x : E, Δ f x ≤ L₀) {t : ℝ} (ht : 0 < t) :
    DefectiveLogSobolevInequality (gibbsMeasure f t)
      ((plConstant f).toReal * t) ((plConstant f).toReal * L₀ - Module.finrank ℝ E) := by
  let g : E → ℝ := t⁻¹ • f
  have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
  have hg : ContDiff ℝ 2 g := hf.const_smul t⁻¹
  have hbdd_g : BddBelow (Set.range g) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨t⁻¹ * m, by
      rintro _ ⟨x, rfl⟩
      exact mul_le_mul_of_nonneg_left (hm ⟨x, rfl⟩) htinv_pos.le⟩
  have hinf_g : sInf (Set.range g) = t⁻¹ * sInf (Set.range f) := by
    have hne : (Set.range f).Nonempty := ⟨f xStar, ⟨xStar, rfl⟩⟩
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' htinv_pos]
      refine le_csInf hne ?_
      rintro _ ⟨x, rfl⟩
      rw [div_le_iff₀' htinv_pos]
      exact csInf_le hbdd_g ⟨x, rfl⟩
    · refine le_csInf ⟨g xStar, ⟨xStar, rfl⟩⟩ ?_
      rintro _ ⟨x, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨x, rfl⟩) htinv_pos.le
  have huniq_g : ∀ y : E, g y = sInf (Set.range g) ↔ y = xStar := by
    intro y
    rw [hinf_g]
    change t⁻¹ * f y = t⁻¹ * sInf (Set.range f) ↔ y = xStar
    rw [mul_right_inj' htinv_pos.ne', huniq y]
  have hgrad_g (x : E) : gradient g x = t⁻¹ • gradient f x := by
    rw [gradient, gradient, fderiv_const_smul (hf.differentiable two_ne_zero x) t⁻¹, map_smul]
  have hpl_g : plConstant g = ENNReal.ofReal t * plConstant f := by
    refine le_antisymm ?_ ?_
    · lift plConstant f to ℝ≥0 using hpl.ne with Cf hCf
      have hCf_all : ∀ x : E, f x - sInf (Set.range f) ≤ ((Cf : ℝ) / 2) * ‖gradient f x‖ ^ 2 :=
        plConstant_le_iff.mp hCf.symm.le
      have hCt : plConstant g ≤ ((t.toNNReal * Cf : ℝ≥0) : ℝ≥0∞) := by
        refine plConstant_le_of_forall fun x ↦ ?_
        rw [hinf_g, hgrad_g]
        change t⁻¹ * f x - t⁻¹ * sInf (Set.range f) ≤
          ((↑(t.toNNReal * Cf) : ℝ) / 2) * ‖t⁻¹ • gradient f x‖ ^ 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos htinv_pos, mul_pow, NNReal.coe_mul,
          Real.coe_toNNReal t ht.le]
        have hstep : t⁻¹ * (f x - sInf (Set.range f)) ≤
            t⁻¹ * (((Cf : ℝ) / 2) * ‖gradient f x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hCf_all x) htinv_pos.le
        have harith : t⁻¹ * (((Cf : ℝ) / 2) * ‖gradient f x‖ ^ 2) =
            ((t * (Cf : ℝ)) / 2) * (t⁻¹ ^ 2 * ‖gradient f x‖ ^ 2) := by
          field_simp [ht.ne']
        linarith
      calc plConstant g
          ≤ ((t.toNNReal * Cf : ℝ≥0) : ℝ≥0∞) := hCt
        _ = ENNReal.ofReal t * (Cf : ℝ≥0∞) := by
            rw [ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal t ht.le]
    · refine le_plConstant fun C hC ↦ ?_
      rw [mul_comm (ENNReal.ofReal t), ← ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr ht)) (Or.inl ENNReal.ofReal_ne_top)]
      have hC_sub : ∀ x : E, f x - sInf (Set.range f) ≤
          (((t⁻¹ * (C : ℝ)).toNNReal : ℝ) / 2) * ‖gradient f x‖ ^ 2 := by
        intro x
        have hx := hC x
        rw [hinf_g, hgrad_g] at hx
        change t⁻¹ * f x - t⁻¹ * sInf (Set.range f) ≤
          ((C : ℝ) / 2) * ‖t⁻¹ • gradient f x‖ ^ 2 at hx
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos htinv_pos, mul_pow] at hx
        have hmul := mul_le_mul_of_nonneg_left hx ht.le
        have hlhs : t * (t⁻¹ * f x - t⁻¹ * sInf (Set.range f)) = f x - sInf (Set.range f) := by
          field_simp [ht.ne']
        have hrhs : t * (((C : ℝ) / 2) * (t⁻¹ ^ 2 * ‖gradient f x‖ ^ 2)) =
            (((t⁻¹ * (C : ℝ)).toNNReal : ℝ) / 2) * ‖gradient f x‖ ^ 2 := by
          rw [Real.coe_toNNReal _ (mul_nonneg htinv_pos.le C.coe_nonneg)]
          field_simp [ht.ne']
        rw [hlhs, hrhs] at hmul
        exact hmul
      calc plConstant f
          ≤ ((t⁻¹ * (C : ℝ)).toNNReal : ℝ≥0∞) := plConstant_le_of_forall hC_sub
        _ = (C : ℝ≥0∞) / ENNReal.ofReal t := by
            rw [div_eq_mul_inv, ← ENNReal.ofReal_coe_nnreal (p := (t⁻¹ * (C : ℝ)).toNNReal),
              Real.coe_toNNReal _ (mul_nonneg htinv_pos.le C.coe_nonneg), mul_comm t⁻¹ (C : ℝ),
              ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_inv_of_pos ht]
  have hpl_g_lt : plConstant g < ⊤ := by
    rw [hpl_g]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpl
  have hpl_g_toReal : (plConstant g).toReal = (plConstant f).toReal * t := by
    rw [hpl_g, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le, mul_comm]
  have hlap_g : ∀ x : E, Δ g x ≤ t⁻¹ * L₀ := by
    intro x
    let b := stdOrthonormalBasis ℝ E
    have hf_fd1 : Differentiable ℝ (fderiv ℝ f) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    have hg_fd1 : Differentiable ℝ (fderiv ℝ g) :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    have hfd_g : fderiv ℝ g = fun y ↦ t⁻¹ • fderiv ℝ f y := by
      ext y v
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
        (fderiv_const_smul (hf.differentiable two_ne_zero y) t⁻¹)
    have hlap_eq : Δ g x = t⁻¹ * Δ f x := by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hg_fd1 x),
        TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hf_fd1 x), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : (fun y ↦ fderiv ℝ g y (b i)) = fun y ↦ t⁻¹ * fderiv ℝ f y (b i) := by
        ext y; rw [hfd_g]; simp
      rw [heq, fderiv_const_mul ((hf_fd1 x).clm_apply (differentiableAt_const (b i)))]
      simp
    rw [hlap_eq]
    exact mul_le_mul_of_nonneg_left (hlap x) htinv_pos.le
  have hmeas_eq : gibbsMeasure f t = gibbsMeasure g 1 := by
    rw [gibbsMeasure_def, gibbsMeasure_def]
    congr 1
    ext x
    dsimp [g]
    ring
  have hdls_g := defectiveLogSobolevInequality_gibbsMeasure_one hg hbdd_g hpl_g_lt huniq_g hlap_g
  rw [← hmeas_eq, hpl_g_toReal] at hdls_g
  have hcoeff : (plConstant f).toReal * t * (t⁻¹ * L₀) = (plConstant f).toReal * L₀ := by
    field_simp [ht.ne']
  rwa [hcoeff] at hdls_g

end Proposition14

end Papers.arxiv_2411_11415
