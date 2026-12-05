module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2410_00278.Estimators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Triangular Change of Variables, Lag Rewriting, Laplace Concentration, and Lag Weights

This module formalizes the integral change-of-variables identities, lag-variable estimator
rewriting, Laplace kernel concentration at zero, and classical lag-window weight functions for
`arXiv:2410.00278v1` (*Neural network approaches for variance reduction in fluctuation formulas*
by G. A. Pavliotis, R. Spacek, G. Stoltz, and U. Vaes), under standard Lean axioms:

1. **Triangular change of variables (`\label{lemma:cov2}`, `\label{cor:cov3}`)**:
   the linear diffeomorphism $\Phi(\tau, \theta) = (\tau, \tau - \theta)$ with Jacobian determinant
   $J_\Phi = -1$, $|J_\Phi| = 1$, and the convolution-triangle identities
   $\int_0^T \int_0^t f(t - s)\,\mathrm{d}s\,\mathrm{d}t = \int_0^T f(\theta)(T - \theta)\,
   \mathrm{d}\theta$ and $\int_0^T \int_0^t f((t - s)/T)\,\mathrm{d}s\,\mathrm{d}t =
   T^2 \int_0^1 f(v)(1 - v)\,\mathrm{d}v$ under both `IntegrableOn` and `ContinuousOn`.
2. **Lag-variable rewriting (`\eqref{eq:rewriting}`)**:
   deterministic Fubini identity $\int_0^T \int_0^t H(t, s)\,\mathrm{d}s\,\mathrm{d}t =
   \int_0^T \int_0^{T - u} H(s + u, s)\,\mathrm{d}s\,\mathrm{d}u$ and the almost-sure lag-variable
   representation of `heEstimator` along i.i.d. stationary diffusion replicas.
3. **Laplace kernel concentration and weight consistency (`\label{rem:consistency_w}`)**:
   convergence $T \int_0^1 \varphi(u) e^{-\lambda T u}\,\mathrm{d}u \to \lambda^{-1} \varphi(0)$ as
   $T \to \infty$ for integrable $\varphi$ right-continuous at $0$, together with the bias weight
   limits $T \bigl\lvert \int_0^1 (1 - w(u)(1 - u)) e^{-\lambda T u}\,\mathrm{d}u \bigr\rvert \to
   \lambda^{-1} |1 - w(0)|$ and
   $T \int_0^1 |1 - w(u)(1 - u)| e^{-\lambda T u}\,\mathrm{d}u \to \lambda^{-1} |1 - w(0)|$.
4. **Lag-window weight catalog (`\label{table:weights_num_illustration}`)**:
   Constant, Bartlett, Parzen, Tukey–Hanning, Parzen–Riesz, Parzen–Geometric, and Parzen–Cauchy
   weights supported on $[0, 1]$, with normalization $w(0) = 1$, $C^2([0, 1])$ regularity,
   nonnegativity, and $w(t)(1 - t) \le 1$ on $[0, 1]$.

## Main declarations

* `Papers.«arxiv-2410.00278».covDiffeo`, `Papers.«arxiv-2410.00278».det_covDiffeo_eq_neg_one`
* `Papers.«arxiv-2410.00278».integral_triangle_sub_eq_of_integrableOn`,
  `Papers.«arxiv-2410.00278».integral_triangle_sub_eq`
* `Papers.«arxiv-2410.00278».integral_triangle_div_eq_of_integrableOn`,
  `Papers.«arxiv-2410.00278».integral_triangle_div_eq`
* `Papers.«arxiv-2410.00278».integral_triangle_lag_eq`,
  `Papers.«arxiv-2410.00278».heEstimator_ae_eq_lag_integral`
* `Papers.«arxiv-2410.00278».tendsto_mul_integral_exp_atTop`,
  `Papers.«arxiv-2410.00278».tendsto_heBias_weight_term`,
  `Papers.«arxiv-2410.00278».tendsto_heBias_abs_weight_term`
* `Papers.«arxiv-2410.00278».constantWeight`, `Papers.«arxiv-2410.00278».bartlettWeight`,
  `Papers.«arxiv-2410.00278».parzenWeight`, `Papers.«arxiv-2410.00278».tukeyHanningWeight`,
  `Papers.«arxiv-2410.00278».parzenRieszWeight`,
  `Papers.«arxiv-2410.00278».parzenGeometricWeight`,
  `Papers.«arxiv-2410.00278».parzenCauchyWeight`

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Section 2 (`\label{rem:consistency_w}`), Appendix B
  (`\label{lemma:cov2}`, `\eqref{eq:cov_lemma_statement}`, `\label{cor:cov3}`), and Appendix C
  (`\eqref{eq:rewriting}`, `\label{table:weights_num_illustration}`, `\label{appendix:HE_remark}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ### 1. Triangular change of variables -/

section TriangleChangeOfVariables

/-- Linear change-of-variables diffeomorphism $\Phi(\tau, \theta) = (\tau, \tau - \theta)$ on
$\mathbb{R} \times \mathbb{R}$. -/
def covDiffeo (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.1 - p.2)

lemma covDiffeo_def : covDiffeo = fun p : ℝ × ℝ ↦ (p.1, p.1 - p.2) := by rfl

@[simp, grind =]
lemma covDiffeo_apply (p : ℝ × ℝ) : covDiffeo p = (p.1, p.1 - p.2) := by rfl

/-- The map $\Phi(\tau, \theta) = (\tau, \tau - \theta)$ is an involution on
$\mathbb{R} \times \mathbb{R}$. -/
theorem covDiffeo_involutive : Function.Involutive covDiffeo := fun p ↦ by ext <;> simp

/-- Smoothness of the linear diffeomorphism $\Phi(\tau, \theta) = (\tau, \tau - \theta)$. -/
theorem contDiff_covDiffeo : ContDiff ℝ (⊤ : ℕ∞) covDiffeo :=
  contDiff_fst.prodMk (contDiff_fst.sub contDiff_snd)

/-- Preimage of the integration triangle $\mathcal{D} = \{(t, s) \mid 0 \le s \le t \le T\}$ under
$\Phi(\tau, \theta) = (\tau, \tau - \theta)$. -/
theorem covDiffeo_preimage_triangle (T : ℝ) :
    covDiffeo ⁻¹' {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ T} =
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} := by
  ext ⟨τ, θ⟩
  simp only [mem_preimage, Set.mem_ofPred_eq, covDiffeo_apply]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h3⟩⟩

/-- The Jacobian determinant of $\Phi(\tau, \theta) = (\tau, \tau - \theta)$ equals $-1$ at every
point. -/
theorem det_covDiffeo_eq_neg_one (p : ℝ × ℝ) :
    LinearMap.det (fderiv ℝ covDiffeo p).toLinearMap = -1 := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hcov : covDiffeo = L := by ext q <;> simp [L]
  rw [hcov, L.fderiv, LinearMap.det_finTwoProd]
  simp [L]

/-- Unit absolute Jacobian $|J_\Phi(\tau, \theta)| = 1$. -/
theorem abs_det_covDiffeo_eq_one (p : ℝ × ℝ) :
    |LinearMap.det (fderiv ℝ covDiffeo p).toLinearMap| = 1 := by
  rw [det_covDiffeo_eq_neg_one]; norm_num

/-- Triangular convolution change-of-variables identity for functions integrable on $[0, T]$. -/
theorem integral_triangle_sub_eq_of_integrableOn {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : IntegrableOn f (Icc 0 T) volume) :
    (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, f (t - s)) =
      ∫ θ in (0 : ℝ)..T, f θ * (T - θ) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  have hK_int : Integrable (S.indicator fun p : ℝ × ℝ ↦ f p.2) (ν.prod ν) :=
    ((hf.mono_set Ioc_subset_Icc_self).comp_snd ν).indicator hS_meas
  have hlhs : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, f (t - s)) =
      ∫ τ, (∫ θ, S.indicator (fun p : ℝ × ℝ ↦ f p.2) (τ, θ) ∂ν) ∂ν := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hsub := intervalIntegral.integral_comp_sub_left f τ (a := (0 : ℝ)) (b := τ)
    rw [sub_self, sub_zero] at hsub
    rw [hsub, intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo]
    have hind : (fun θ ↦ S.indicator (fun p : ℝ × ℝ ↦ f p.2) (τ, θ)) = (Iio τ).indicator f := by
      ext θ; by_cases h : θ < τ <;> simp [S, h]
    have hinter : Iio τ ∩ Ioc 0 T = Ioo 0 τ := by
      ext θ; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hτ.2⟩⟩
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hinter]
  have hrhs : (∫ θ in (0 : ℝ)..T, f θ * (T - θ)) =
      ∫ θ, (∫ τ, S.indicator (fun p : ℝ × ℝ ↦ f p.2) (τ, θ) ∂ν) ∂ν := by
    rw [intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦ ?_
    have hind : (fun τ ↦ S.indicator (fun p : ℝ × ℝ ↦ f p.2) (τ, θ)) =
        (Ioi θ).indicator fun _ ↦ f θ := by
      ext τ; by_cases h : θ < τ <;> simp [S, h]
    have hinter : Ioi θ ∩ Ioc 0 T = Ioc θ T := by
      ext τ; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hθ.1.trans h1, h2⟩⟩
    rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      hinter, setIntegral_const, Real.volume_real_Ioc_of_le hθ.2, smul_eq_mul, mul_comm]
  rw [hlhs, hrhs, ← integral_prod _ hK_int, ← integral_prod_symm _ hK_int]

/-- Triangular convolution change-of-variables identity for continuous functions on $[0, T]$. -/
theorem integral_triangle_sub_eq {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, f (t - s)) =
      ∫ θ in (0 : ℝ)..T, f θ * (T - θ) :=
  integral_triangle_sub_eq_of_integrableOn hT hf.integrableOn_Icc

/-- Rescaled triangular change-of-variables identity for functions integrable on $[0, 1]$. -/
theorem integral_triangle_div_eq_of_integrableOn {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Icc 0 1) volume) :
    (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, f ((t - s) / T)) =
      T ^ 2 * ∫ v in (0 : ℝ)..1, f v * (1 - v) := by
  have hf_iiv : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hf
  have hg_iiv : IntervalIntegrable (fun θ ↦ f (θ / T)) volume 0 T := by
    simpa [div_eq_mul_inv, hT.ne'] using hf_iiv.comp_mul_right (c := T⁻¹)
  have hg_int : IntegrableOn (fun θ ↦ f (θ / T)) (Icc 0 T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hg_iiv
  rw [integral_triangle_sub_eq_of_integrableOn hT.le hg_int]
  have hfactor : (fun θ ↦ f (θ / T) * (T - θ)) = fun θ ↦ T * (f (θ / T) * (1 - θ / T)) := by
    ext θ; have hTne := hT.ne'; field_simp [hTne]
  rw [hfactor, intervalIntegral.integral_const_mul]
  have hdiv := intervalIntegral.integral_comp_div (fun v ↦ f v * (1 - v)) hT.ne' (a := 0) (b := T)
  rw [zero_div, div_self hT.ne', smul_eq_mul] at hdiv
  rw [hdiv]; ring

/-- Rescaled triangular change-of-variables identity for continuous functions on $[0, 1]$. -/
theorem integral_triangle_div_eq {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Icc 0 1)) :
    (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, f ((t - s) / T)) =
      T ^ 2 * ∫ v in (0 : ℝ)..1, f v * (1 - v) :=
  integral_triangle_div_eq_of_integrableOn hT hf.integrableOn_Icc

end TriangleChangeOfVariables

/-! ### 2. Lag-variable rewriting of triangular integrals and `heEstimator` -/

section LagVariableRewriting

private lemma measurePreserving_shear_add :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) volume volume := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + p.2, p.1)
  have hΦ_meas : Measurable Φ := (measurable_fst.add measurable_snd).prodMk measurable_fst
  refine ⟨hΦ_meas, (Measure.prod_eq fun A B hA hB ↦ ?_).symm⟩
  rw [Measure.map_apply hΦ_meas (hA.prod hB), Measure.volume_eq_prod,
    Measure.prod_apply (hΦ_meas (hA.prod hB))]
  have hsec (s : ℝ) : volume (Prod.mk s ⁻¹' (Φ ⁻¹' (A ×ˢ B))) =
      B.indicator (fun _ ↦ volume A) s := by
    by_cases hs : s ∈ B
    · have hpre : Prod.mk s ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = (fun u ↦ s + u) ⁻¹' A := by ext u; simp [Φ, hs]
      rw [indicator_of_mem hs, hpre, measure_preimage_add]
    · have hpre : Prod.mk s ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = ∅ := by ext u; simp [Φ, hs]
      rw [indicator_of_notMem hs, hpre, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator hB, lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- Deterministic Fubini lag-variable identity on the simplex
$\{(t, s) \in \mathbb{R}^2 \mid 0 \le s \le t \le T\}$. -/
theorem integral_triangle_lag_eq {H : ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hH : IntegrableOn H {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} volume) :
    (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, H (t, s)) =
      ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..(T - u), H (s + u, s) := by
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}
  have hΔ_meas : MeasurableSet Δ :=
    (measurableSet_le measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  let Δ₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ T}
  have hΔ₀_meas : MeasurableSet Δ₀ :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_le measurable_fst measurable_const))
  have hK₁ : Integrable (Δ₀.indicator H) (volume.prod volume) :=
    (integrable_indicator_iff hΔ₀_meas).mpr
      (hH.mono_set fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1.le, h2.le, h3⟩)
  have hlhs : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, H (t, s)) =
      ∫ t, (∫ s, Δ₀.indicator H (t, s)) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Ioc 0 T
    · rw [indicator_of_mem ht, intervalIntegral.integral_of_le ht.1.le,
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo 0 t
      · simp [Δ₀, hs.1, hs.2, ht.2]
      · simp [hs, show (t, s) ∉ Δ₀ from fun ⟨h1, h2, _⟩ ↦ hs ⟨h1, h2⟩]
    · have h0 (s : ℝ) : (t, s) ∉ Δ₀ := fun ⟨h1, h2, h3⟩ ↦ ht ⟨h1.trans h2, h3⟩
      simp [ht, h0]
  have hmid : (∫ s, ∫ t, Δ₀.indicator H (t, s)) =
      ∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..(T - s), H (s + u, s) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioc 0 T
    · rw [indicator_of_mem hs]
      have hadd := intervalIntegral.integral_comp_add_left (fun t ↦ H (t, s)) s
        (a := (0 : ℝ)) (b := T - s)
      rw [add_zero, add_sub_cancel] at hadd
      rw [hadd, intervalIntegral.integral_of_le hs.2, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      by_cases ht : t ∈ Ioc s T
      · simp [Δ₀, hs.1, ht.1, ht.2]
      · simp [ht, show (t, s) ∉ Δ₀ from fun ⟨_, h2, h3⟩ ↦ ht ⟨h2, h3⟩]
    · have h0 (t : ℝ) : (t, s) ∉ Δ₀ := fun ⟨h1, h2, h3⟩ ↦ hs ⟨h1, h2.le.trans h3⟩
      simp [hs, h0]
  let E : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < T}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  have hK₂ : Integrable (E.indicator fun q : ℝ × ℝ ↦ H (q.1 + q.2, q.1)) (volume.prod volume) := by
    change Integrable (E.indicator fun q : ℝ × ℝ ↦ H (q.1 + q.2, q.1)) volume
    have heq : E.indicator (fun q : ℝ × ℝ ↦ H (q.1 + q.2, q.1)) =
        E.indicator (fun q : ℝ × ℝ ↦ (Δ.indicator H) (q.1 + q.2, q.1)) := by
      ext ⟨s, u⟩
      by_cases hq : (s, u) ∈ E
      · simp [hq, show (s + u, s) ∈ Δ from ⟨hq.1.le, by linarith [hq.2.1], hq.2.2.le⟩]
      · simp [hq]
    rw [heq]
    exact (measurePreserving_shear_add.integrable_comp_of_integrable
      ((integrable_indicator_iff hΔ_meas).mpr hH)).indicator hE_meas
  have hmid2 : (∫ s in (0 : ℝ)..T, ∫ u in (0 : ℝ)..(T - s), H (s + u, s)) =
      ∫ s, (∫ u, E.indicator (fun q : ℝ × ℝ ↦ H (q.1 + q.2, q.1)) (s, u)) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioc 0 T
    · rw [indicator_of_mem hs, intervalIntegral.integral_of_le (sub_nonneg.mpr hs.2),
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Ioo 0 (T - s)
      · simp [hu, show (s, u) ∈ E from ⟨hs.1, hu.1, by linarith [hu.2]⟩]
      · simp [hu, show (s, u) ∉ E from fun ⟨_, h2, h3⟩ ↦ hu ⟨h2, by linarith⟩]
    · have h0 (u : ℝ) : (s, u) ∉ E := fun ⟨h1, _, h3⟩ ↦ hs ⟨h1, by linarith⟩
      simp [hs, h0]
  have hrhs : (∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..(T - u), H (s + u, s)) =
      ∫ u, (∫ s, E.indicator (fun q : ℝ × ℝ ↦ H (q.1 + q.2, q.1)) (s, u)) := by
    rw [intervalIntegral.integral_of_le hT, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Ioc 0 T
    · rw [indicator_of_mem hu, intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2),
        integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      by_cases hs : s ∈ Ioo 0 (T - u)
      · simp [hs, show (s, u) ∈ E from ⟨hs.1, hu.1, by linarith [hs.2]⟩]
      · simp [hs, show (s, u) ∉ E from fun ⟨h1, _, h3⟩ ↦ hs ⟨h1, by linarith⟩]
    · have h0 (s : ℝ) : (s, u) ∉ E := fun ⟨_, h2, h3⟩ ↦ hu ⟨h2, by linarith⟩
      simp [hu, h0]
  rw [hlhs, ← integral_prod _ hK₁, integral_prod_symm _ hK₁, hmid, hmid2,
    ← integral_prod _ hK₂, integral_prod_symm _ hK₂, hrhs]

private lemma ae_integrableOn_traj_sq {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (D : StationaryItoDiffusion μ ℱ W P) {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ)
    (hφ : MemLp φ 2 μ) (T : ℝ) :
    ∀ᵐ ω ∂P, IntegrableOn (fun t : ℝ ↦ (φ (D.traj t.toNNReal ω)) ^ 2) (Icc 0 T) volume := by
  have := D.isProbabilityMeasure
  let ν : Measure ℝ := volume.restrict (Icc 0 T)
  let F : Ω × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((φ (D.traj p.2.toNNReal p.1)) ^ 2)
  have htraj_meas : Measurable (fun p : Ω × ℝ ↦ D.traj p.2.toNNReal p.1) :=
    D.measurable_uncurry_traj.comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp ((hφ_meas.comp htraj_meas).pow_const 2)
  have hsq_lt : (∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂μ) < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_) hφ.integrable_sq.hasFiniteIntegral
    rw [← Real.eNorm_eq_ofReal (sq_nonneg (φ x))]
  have hprod_lt : (∫⁻ ω, (∫⁻ t, F (ω, t) ∂ν) ∂P) < ⊤ := by
    rw [← lintegral_prod F hF_meas.aemeasurable, lintegral_prod_symm F hF_meas.aemeasurable]
    have hsec (t : ℝ) : (∫⁻ ω, F (ω, t) ∂P) = ∫⁻ x, ENNReal.ofReal (φ x ^ 2) ∂μ :=
      (D.hasLaw_traj t.toNNReal).lintegral_comp
        (ENNReal.measurable_ofReal.comp (hφ_meas.pow_const 2)).aemeasurable
    simp_rw [hsec, lintegral_const]
    exact ENNReal.mul_lt_top hsq_lt (measure_lt_top ν univ)
  have hae_fin : ∀ᵐ ω ∂P, (∫⁻ t, F (ω, t) ∂ν) < ⊤ :=
    ae_lt_top (hF_meas.lintegral_prod_right') hprod_lt.ne
  filter_upwards [hae_fin] with ω hω
  have hω_meas : Measurable (fun t : ℝ ↦ (φ (D.traj t.toNNReal ω)) ^ 2) :=
    (hφ_meas.comp (htraj_meas.comp (measurable_const.prodMk measurable_id))).pow_const 2
  refine ⟨hω_meas.aestronglyMeasurable, ?_⟩
  refine lt_of_eq_of_lt (lintegral_congr fun t ↦ ?_) hω
  exact Real.eNorm_eq_ofReal (sq_nonneg _)

/-- Almost-sure lag-variable representation of the generalized half-Einstein estimator
`heEstimator` for $L^2(\mu)$ observables and measurable weight bounded on $[0, 1]$. -/
theorem heEstimator_ae_eq_lag_integral {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀}
    {D : StationaryItoDiffusion μ ℱ W P} {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin K → ℝ≥0 → Ω → 𝒳} {P_rep : Measure Ω}
    (hrep : IsIIDReplicas D X P_rep) {w : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Icc 0 1)))
    (hw_bdd : ∃ M : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, |w u| ≤ M)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {T : ℝ} (hT : 0 < T) :
    heEstimator X w f g T =ᵐ[P_rep] fun ω ↦
      (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
        ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..(T - u),
          w (u / T) * f (X k s.toNNReal ω) * g (X k (s + u).toNNReal ω) := by
  obtain ⟨M₀, hM₀⟩ := hw_bdd
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  let w₀ : ℝ → ℝ := fun v ↦ max (-M) (min M (hw_meas.mk w v))
  have hw₀_meas : Measurable w₀ :=
    measurable_const.max (measurable_const.min hw_meas.measurable_mk)
  have hw₀_bdd (v : ℝ) : |w₀ v| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hw_ae : ∀ᵐ v ∂volume, v ∈ Icc (0 : ℝ) 1 → w v = w₀ v := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hw_meas.ae_eq_mk] with v hv hv_mem
    have h1 := hv hv_mem
    have hb : |hw_meas.mk w v| ≤ M := by
      rw [← h1]; exact (hM₀ v hv_mem).trans (le_max_left M₀ 0)
    rcases abs_le.mp hb with ⟨hlo, hhi⟩
    simp [w₀, min_eq_right hhi, max_eq_right hlo, h1]
  let Nw : Set ℝ := {v : ℝ | v ∈ Icc (0 : ℝ) 1 ∧ w v ≠ w₀ v}
  have hNw_zero : volume Nw = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [hw_ae] with v hv ⟨hm, hne⟩
    exact hne (hv hm)
  have hNw_div : ∀ᵐ u : ℝ ∂volume, u ∈ Icc (0 : ℝ) T → w (u / T) = w₀ (u / T) := by
    have hpre_zero : volume ((· * T⁻¹) ⁻¹' Nw) = 0 := by
      rw [Real.volume_preimage_mul_right (inv_ne_zero hT.ne'), hNw_zero, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr hpre_zero] with u hu hu_mem
    by_contra hne
    refine hu ⟨⟨div_nonneg hu_mem.1 hT.le, (div_le_one hT).mpr hu_mem.2⟩, ?_⟩
    simpa [div_eq_mul_inv] using hne
  have hNw_sub (t : ℝ) : ∀ᵐ s : ℝ ∂volume, s ∈ Icc (0 : ℝ) t → t ≤ T →
      w ((t - s) / T) = w₀ ((t - s) / T) := by
    have hpre_zero : volume ((· + (-t)) ⁻¹' ((· * (-T⁻¹)) ⁻¹' Nw)) = 0 := by
      rw [measure_preimage_add_right,
        Real.volume_preimage_mul_right (neg_ne_zero.mpr (inv_ne_zero hT.ne')), hNw_zero, mul_zero]
    filter_upwards [compl_mem_ae_iff.mpr hpre_zero] with s hs hs_mem htT
    by_contra hne
    have hmem : (t - s) / T ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs_mem.2) hT.le, (div_le_one hT).mpr (by linarith [hs_mem.1])⟩
    have heq : (s + -t) * -T⁻¹ = (t - s) / T := by ring
    exact hs ⟨by simpa [heq] using hmem, by simpa [heq] using hne⟩
  let f' : 𝒳 → ℝ := (hf.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.toLp g : 𝒳 → ℝ)
  have hf'_meas : Measurable f' := (Lp.stronglyMeasurable _).measurable
  have hg'_meas : Measurable g' := (Lp.stronglyMeasurable _).measurable
  rw [isIIDReplicas_def] at hrep
  obtain ⟨_, π, _, hlaw, hX⟩ := hrep
  have hf_eq (k : Fin K) : ∀ᵐ ω ∂P_rep, ∀ᵐ s : ℝ ∂volume,
      f (X k s.toNNReal ω) = f' (X k s.toNNReal ω) := by
    simp_rw [hX]
    exact ae_of_ae_map (hlaw k).aemeasurable
      (by rw [(hlaw k).map_eq]; exact D.ae_ae_traj_eq_of_ae_eq hf.coeFn_toLp.symm)
  have hg_eq (k : Fin K) : ∀ᵐ ω ∂P_rep, ∀ᵐ t : ℝ ∂volume,
      g (X k t.toNNReal ω) = g' (X k t.toNNReal ω) := by
    simp_rw [hX]
    exact ae_of_ae_map (hlaw k).aemeasurable
      (by rw [(hlaw k).map_eq]; exact D.ae_ae_traj_eq_of_ae_eq hg.coeFn_toLp.symm)
  have hf_sq (k : Fin K) : ∀ᵐ ω ∂P_rep,
      IntegrableOn (fun s : ℝ ↦ (f' (D.traj s.toNNReal (π k ω))) ^ 2) (Icc 0 T) volume :=
    ae_of_ae_map (hlaw k).aemeasurable
      (by rw [(hlaw k).map_eq]; exact ae_integrableOn_traj_sq D hf'_meas (Lp.memLp _) T)
  have hg_sq (k : Fin K) : ∀ᵐ ω ∂P_rep,
      IntegrableOn (fun t : ℝ ↦ (g' (D.traj t.toNNReal (π k ω))) ^ 2) (Icc 0 T) volume :=
    ae_of_ae_map (hlaw k).aemeasurable
      (by rw [(hlaw k).map_eq]; exact ae_integrableOn_traj_sq D hg'_meas (Lp.memLp _) T)
  filter_upwards [ae_all_iff.mpr hf_eq, ae_all_iff.mpr hg_eq, ae_all_iff.mpr hf_sq,
    ae_all_iff.mpr hg_sq] with ω hωf hωg hωfsq hωgsq
  rw [heEstimator_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let φf : ℝ → ℝ := fun s ↦ f' (D.traj s.toNNReal (π k ω))
  let φg : ℝ → ℝ := fun t ↦ g' (D.traj t.toNNReal (π k ω))
  have htraj_ω : Measurable (fun s : ℝ ↦ D.traj s.toNNReal (π k ω)) :=
    D.measurable_uncurry_traj.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hφf_meas : Measurable φf := hf'_meas.comp htraj_ω
  have hφg_meas : Measurable φg := hg'_meas.comp htraj_ω
  let H : ℝ × ℝ → ℝ := fun p ↦ w₀ ((p.1 - p.2) / T) * φf p.2 * φg p.1
  have hH_meas : Measurable H :=
    ((hw₀_meas.comp ((measurable_fst.sub measurable_snd).div_const T)).mul
      (hφf_meas.comp measurable_snd)).mul (hφg_meas.comp measurable_fst)
  let ν : Measure ℝ := volume.restrict (Icc 0 T)
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (M / 2) * (φf p.2 ^ 2 + φg p.1 ^ 2)) (ν.prod ν) :=
    (((hωfsq k).comp_snd ν).add ((hωgsq k).comp_fst ν)).const_mul (M / 2)
  have hH_box : IntegrableOn H (Icc 0 T ×ˢ Icc 0 T) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine hdom.mono' hH_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |w₀ ((p.1 - p.2) / T) * φf p.2 * φg p.1|
        = |w₀ ((p.1 - p.2) / T)| * (|φf p.2| * |φg p.1|) := by rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ M * (|φf p.2| * |φg p.1|) := mul_le_mul_of_nonneg_right (hw₀_bdd _) (by positivity)
      _ ≤ (M / 2) * (φf p.2 ^ 2 + φg p.1 ^ 2) := by
          have hamgm : 2 * (|φf p.2| * |φg p.1|) ≤ φf p.2 ^ 2 + φg p.1 ^ 2 := by
            nlinarith [sq_nonneg (|φf p.2| - |φg p.1|), sq_abs (φf p.2), sq_abs (φg p.1)]
          nlinarith [hM_nonneg]
  have hH_Δ : IntegrableOn H {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T} volume :=
    hH_box.mono_set fun p ⟨h1, h2, h3⟩ ↦ ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩
  have hlag := integral_triangle_lag_eq hT.le hH_Δ
  have hlhs_eq : (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      w ((t - s) / T) * f (X k s.toNNReal ω) * g (X k t.toNNReal ω)) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, H (t, s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hωg k] with t ht ht_mem
    rw [uIoc_of_le hT.le] at ht_mem
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hωf k, hNw_sub t] with s hs hsw hs_mem
    rw [uIoc_of_le ht_mem.1.le] at hs_mem
    rw [hs, ht, hsw ⟨hs_mem.1.le, hs_mem.2⟩ ht_mem.2]
    simp [H, φf, φg, hX]
  have hrhs_eq : (∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..(T - u), H (s + u, s)) =
      ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..(T - u),
        w (u / T) * f (X k s.toNNReal ω) * g (X k (s + u).toNNReal ω) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hNw_div] with u hu hu_mem
    rw [uIoc_of_le hT.le] at hu_mem
    have hg_shift : ∀ᵐ s : ℝ ∂volume,
        g (X k (s + u).toNNReal ω) = g' (X k (s + u).toNNReal ω) := by
      let Ng : Set ℝ := {t : ℝ | g (X k t.toNNReal ω) ≠ g' (X k t.toNNReal ω)}
      have hNg : volume Ng = 0 := by
        rw [← compl_mem_ae_iff]
        filter_upwards [hωg k] with t ht hne
        exact hne ht
      have hpre : volume ((· + u) ⁻¹' Ng) = 0 := by rw [measure_preimage_add_right, hNg]
      filter_upwards [compl_mem_ae_iff.mpr hpre] with s hs
      by_contra hne
      exact hs hne
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hωf k, hg_shift] with s hs hgs _
    have hsub : (s + u - s) / T = u / T := by ring
    simp only [H, hsub, φf, φg]
    rw [← hu ⟨hu_mem.1.le, hu_mem.2⟩, hs, hgs, hX, hX]
  rw [hlhs_eq, hlag, hrhs_eq]

/-- Almost-sure lag-variable representation of `heEstimator` for continuous weight functions on
$[0, 1]$. -/
theorem heEstimator_ae_eq_lag_integral_of_continuousOn {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ] {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ₀} {W : κ → ℝ≥0 → Ω₀ → ℝ}
    {P : Measure Ω₀} {D : StationaryItoDiffusion μ ℱ W P} {K : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin K → ℝ≥0 → Ω → 𝒳} {P_rep : Measure Ω}
    (hrep : IsIIDReplicas D X P_rep) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {T : ℝ} (hT : 0 < T) :
    heEstimator X w f g T =ᵐ[P_rep] fun ω ↦
      (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
        ∫ u in (0 : ℝ)..T, ∫ s in (0 : ℝ)..(T - u),
          w (u / T) * f (X k s.toNNReal ω) * g (X k (s + u).toNNReal ω) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  exact heEstimator_ae_eq_lag_integral hrep (hw.aestronglyMeasurable measurableSet_Icc)
    ⟨M, fun u hu ↦ by simpa [Real.norm_eq_abs] using hM u hu⟩ hf hg hT

end LagVariableRewriting

/-! ### 3. Laplace kernel concentration at zero and weight consistency -/

section LaplaceKernel

private lemma integral_exp_neg_mul_eq {a b : ℝ} (ha : a ≠ 0) :
    (∫ u in (0 : ℝ)..b, Real.exp (-a * u)) = a⁻¹ * (1 - Real.exp (-a * b)) := by
  let F : ℝ → ℝ := fun u ↦ -a⁻¹ * Real.exp (-a * u)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) b, HasDerivAt F (Real.exp (-a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ -a * x) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    exact (((Real.hasDerivAt_exp (-a * u)).comp u h1).const_mul (-a⁻¹)).congr_deriv
      (by field_simp [ha])
  have hint : IntervalIntegrable (fun u ↦ Real.exp (-a * u)) volume 0 b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, Real.exp_zero, mul_one]; ring

private lemma tendsto_mul_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T : ℝ ↦ T * Real.exp (-c * T)) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h3 := (h1.comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)).const_mul c⁻¹
  rw [mul_zero] at h3
  refine h3.congr fun T ↦ ?_
  simp only [Function.comp_apply, pow_one, id_eq]
  have hcne := hc.ne'
  rw [show -(c * T) = -c * T by ring]
  field_simp [hcne]

/-- Laplace kernel concentration at $0$: for $\lambda > 0$ and $\varphi$ integrable on $[0, 1]$ and
right-continuous at $0$, $T \int_0^1 \varphi(u) e^{-\lambda T u}\,\mathrm{d}u \to
\lambda^{-1} \varphi(0)$ as $T \to +\infty$. -/
theorem tendsto_mul_integral_exp_atTop {φ : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hφ_int : IntegrableOn φ (Icc 0 1) volume)
    (hφ_cont : ContinuousWithinAt φ (Ici 0) 0) :
    Tendsto (fun T : ℝ ↦ T * ∫ u in (0 : ℝ)..1, φ u * Real.exp (-lam * T * u))
      atTop (𝓝 (lam⁻¹ * φ 0)) := by
  let ψ : ℝ → ℝ := fun u ↦ φ u - φ 0
  have hψ_int : IntegrableOn ψ (Icc 0 1) volume :=
    hφ_int.sub (integrableOn_const (by simp [Real.volume_Icc]))
  have hψ_cont : ContinuousWithinAt ψ (Ici 0) 0 := hφ_cont.sub continuousWithinAt_const
  have hψ_tendsto :
      Tendsto (fun T : ℝ ↦ T * ∫ u in (0 : ℝ)..1, ψ u * Real.exp (-lam * T * u))
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.continuousWithinAt_iff] at hψ_cont
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hψ_cont (lam * ε / 2) (by positivity)
    let δ : ℝ := min (δ₀ / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
    have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ_lt_δ₀ : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
    have hψ_small : ∀ u ∈ Icc (0 : ℝ) δ, |ψ u| ≤ lam * ε / 2 := by
      intro u hu
      have hlt := hδ₀ hu.1
        (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; exact hu.2.trans_lt hδ_lt_δ₀)
      simpa [ψ, Real.dist_eq] using hlt.le
    let C : ℝ := ∫ u in δ..1, |ψ u|
    have htail_tendsto :
        Tendsto (fun T : ℝ ↦ T * Real.exp (-(lam * δ) * T) * C) atTop (𝓝 0) := by
      simpa using (tendsto_mul_exp_neg_mul_atTop (mul_pos hlam hδ_pos)).mul_const C
    rw [Metric.tendsto_atTop] at htail_tendsto
    obtain ⟨T₁, hT₁⟩ := htail_tendsto (ε / 2) (half_pos hε)
    refine ⟨max T₁ 1, fun T hT ↦ ?_⟩
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right T₁ 1).trans hT)
    have hexp_cont : Continuous (fun u : ℝ ↦ Real.exp (-lam * T * u)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hint_01 : IntervalIntegrable (fun u ↦ ψ u * Real.exp (-lam * T * u)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
        (hψ_int.mul_continuousOn hexp_cont.continuousOn isCompact_Icc)
    have hsub_0δ : uIcc 0 δ ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hδ_pos.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hδ_lt_one.le
    have hsub_δ1 : uIcc δ 1 ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hδ_lt_one.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left hδ_pos.le
    have hint_0δ := hint_01.mono_set hsub_0δ
    have hint_δ1 := hint_01.mono_set hsub_δ1
    rw [Real.dist_eq, sub_zero, ← intervalIntegral.integral_add_adjacent_intervals hint_0δ hint_δ1,
      mul_add]
    have hb1 : |T * ∫ u in (0 : ℝ)..δ, ψ u * Real.exp (-lam * T * u)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_pos hT_pos]
      have hnorm_le : |∫ u in (0 : ℝ)..δ, ψ u * Real.exp (-lam * T * u)| ≤
          ∫ u in (0 : ℝ)..δ, (lam * ε / 2) * Real.exp (-lam * T * u) :=
        (intervalIntegral.abs_integral_le_integral_abs hδ_pos.le).trans
          (intervalIntegral.integral_mono_on hδ_pos.le hint_0δ.abs
            ((hexp_cont.const_mul _).intervalIntegrable 0 δ) fun u hu ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos _)]
              exact mul_le_mul_of_nonneg_right (hψ_small u hu) (Real.exp_nonneg _))
      calc T * |∫ u in (0 : ℝ)..δ, ψ u * Real.exp (-lam * T * u)|
          ≤ T * ∫ u in (0 : ℝ)..δ, (lam * ε / 2) * Real.exp (-lam * T * u) :=
            mul_le_mul_of_nonneg_left hnorm_le hT_pos.le
        _ = T * ((lam * ε / 2) * ((lam * T)⁻¹ * (1 - Real.exp (-(lam * T) * δ)))) := by
            rw [intervalIntegral.integral_const_mul,
              show (fun u : ℝ ↦ Real.exp (-lam * T * u)) = fun u ↦ Real.exp (-(lam * T) * u) by
                ext u; ring_nf,
              integral_exp_neg_mul_eq (mul_pos hlam hT_pos).ne']
        _ = (ε / 2) * (1 - Real.exp (-(lam * T) * δ)) := by
            have h1 := hlam.ne'; have h2 := hT_pos.ne'; field_simp [h1, h2]
        _ ≤ ε / 2 := by nlinarith [Real.exp_pos (-(lam * T) * δ)]
    have hb2 : |T * ∫ u in δ..1, ψ u * Real.exp (-lam * T * u)| < ε / 2 := by
      rw [abs_mul, abs_of_pos hT_pos]
      have hψ_abs_δ1 : IntervalIntegrable (fun u ↦ |ψ u|) volume δ 1 :=
        (((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hψ_int).mono_set
          hsub_δ1).abs
      have hnorm_le : |∫ u in δ..1, ψ u * Real.exp (-lam * T * u)| ≤
          Real.exp (-(lam * δ) * T) * C :=
        (intervalIntegral.abs_integral_le_integral_abs hδ_lt_one.le).trans
          ((intervalIntegral.integral_mono_on hδ_lt_one.le hint_δ1.abs
            (hψ_abs_δ1.const_mul _) fun u hu ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
              have hexp_le : -lam * T * u ≤ -(lam * δ) * T := by
                linarith [mul_le_mul_of_nonneg_left hu.1 (mul_pos hlam hT_pos).le]
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr hexp_le) (abs_nonneg _)).trans_eq
            (intervalIntegral.integral_const_mul _ _))
      have hC_nonneg : 0 ≤ C :=
        intervalIntegral.integral_nonneg hδ_lt_one.le fun _ _ ↦ abs_nonneg _
      have hlt_tail := hT₁ T ((le_max_left T₁ 1).trans hT)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt_tail
      calc T * |∫ u in δ..1, ψ u * Real.exp (-lam * T * u)|
          ≤ T * (Real.exp (-(lam * δ) * T) * C) := mul_le_mul_of_nonneg_left hnorm_le hT_pos.le
        _ = T * Real.exp (-(lam * δ) * T) * C := by ring
        _ < ε / 2 := hlt_tail
    linarith [abs_add_le (T * ∫ u in (0 : ℝ)..δ, ψ u * Real.exp (-lam * T * u))
      (T * ∫ u in δ..1, ψ u * Real.exp (-lam * T * u))]
  have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T)) atTop (𝓝 0) := by
    have hbot : Tendsto (fun T : ℝ ↦ -(lam * T)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hlam tendsto_id)
    exact (Real.tendsto_exp_atBot.comp hbot).congr fun T ↦ by simp [neg_mul]
  have hrem_tendsto :
      Tendsto (fun T : ℝ ↦ lam⁻¹ * φ 0 - lam⁻¹ * φ 0 * Real.exp (-lam * T))
        atTop (𝓝 (lam⁻¹ * φ 0)) := by
    simpa using tendsto_const_nhds.sub (hexp0.const_mul (lam⁻¹ * φ 0))
  have hsum := hψ_tendsto.add hrem_tendsto
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT_pos
  have hexp_cont : Continuous (fun u : ℝ ↦ Real.exp (-lam * T * u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint_φ : IntervalIntegrable (fun u ↦ φ u * Real.exp (-lam * T * u)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (hφ_int.mul_continuousOn hexp_cont.continuousOn isCompact_Icc)
  have hint_c : IntervalIntegrable (fun u ↦ φ 0 * Real.exp (-lam * T * u)) volume 0 1 :=
    (hexp_cont.const_mul (φ 0)).intervalIntegrable 0 1
  change (T * ∫ u in (0 : ℝ)..1, ψ u * Real.exp (-lam * T * u)) +
      (lam⁻¹ * φ 0 - lam⁻¹ * φ 0 * Real.exp (-lam * T)) =
    T * ∫ u in (0 : ℝ)..1, φ u * Real.exp (-lam * T * u)
  have hsub_eq : (fun u ↦ ψ u * Real.exp (-lam * T * u)) =
      fun u ↦ φ u * Real.exp (-lam * T * u) - φ 0 * Real.exp (-lam * T * u) := by
    ext u; simp [ψ, sub_mul]
  rw [hsub_eq, intervalIntegral.integral_sub hint_φ hint_c, intervalIntegral.integral_const_mul,
    show (fun u : ℝ ↦ Real.exp (-lam * T * u)) = fun u ↦ Real.exp (-(lam * T) * u) by
      ext u; ring_nf,
    integral_exp_neg_mul_eq (mul_pos hlam hT_pos).ne']
  have hlam_ne := hlam.ne'; have hT_ne := hT_pos.ne'
  field_simp [hlam_ne, hT_ne]; ring

/-- Consistency limit for the half-Einstein weight-bias integral:
$T \bigl\lvert \int_0^1 (1 - w(u)(1 - u)) e^{-\lambda T u}\,\mathrm{d}u \bigr\rvert \to
\lambda^{-1} |1 - w(0)|$ as $T \to +\infty$. -/
theorem tendsto_heBias_weight_term {w : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hw : ContinuousOn w (Icc 0 1)) :
    Tendsto
      (fun T : ℝ ↦ T * |∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) * Real.exp (-lam * T * u)|)
      atTop (𝓝 (lam⁻¹ * |1 - w 0|)) := by
  let φ : ℝ → ℝ := fun u ↦ 1 - w u * (1 - u)
  have hφ_contOn : ContinuousOn φ (Icc 0 1) :=
    continuousOn_const.sub (hw.mul (continuousOn_const.sub continuousOn_id))
  have hIcc_mem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
  have hφ_cont0 : ContinuousWithinAt φ (Ici 0) 0 :=
    (hφ_contOn 0 (by simp)).mono_of_mem_nhdsWithin hIcc_mem
  have hbase := (tendsto_mul_integral_exp_atTop hlam hφ_contOn.integrableOn_Icc hφ_cont0).abs
  rw [abs_mul, abs_of_pos (inv_pos.mpr hlam), show φ 0 = 1 - w 0 by simp [φ]] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp only [φ, abs_mul, abs_of_nonneg hT]

/-- Absolute-integrand Laplace limit $T \int_0^1 |1 - w(u)(1 - u)| e^{-\lambda T u}\,\mathrm{d}u
\to \lambda^{-1} |1 - w(0)|$ as $T \to +\infty$. -/
theorem tendsto_heBias_abs_weight_term {w : ℝ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hw : ContinuousOn w (Icc 0 1)) :
    Tendsto
      (fun T : ℝ ↦ T * ∫ u in (0 : ℝ)..1, |1 - w u * (1 - u)| * Real.exp (-lam * T * u))
      atTop (𝓝 (lam⁻¹ * |1 - w 0|)) := by
  let φ : ℝ → ℝ := fun u ↦ |1 - w u * (1 - u)|
  have hφ_contOn : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_const.sub (hw.mul (continuousOn_const.sub continuousOn_id))).abs
  have hIcc_mem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
  have hφ_cont0 : ContinuousWithinAt φ (Ici 0) 0 :=
    (hφ_contOn 0 (by simp)).mono_of_mem_nhdsWithin hIcc_mem
  simpa [φ] using tendsto_mul_integral_exp_atTop hlam hφ_contOn.integrableOn_Icc hφ_cont0

end LaplaceKernel

/-! ### 4. Lag-window weight functions -/

section WeightCatalog

/-- Constant lag weight $w(t) = 1$ on $[0, 1]$, zero outside. -/
def constantWeight (t : ℝ) : ℝ := if t ∈ Icc (0 : ℝ) 1 then 1 else 0

lemma constantWeight_def : constantWeight = fun t ↦ if t ∈ Icc (0 : ℝ) 1 then 1 else 0 := by rfl

@[simp] lemma constantWeight_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : constantWeight t = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp] lemma constantWeight_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    constantWeight t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Unit value at $0$ of `constantWeight`. -/
theorem constantWeight_zero : constantWeight 0 = 1 :=
  constantWeight_of_mem_Icc ⟨le_rfl, zero_le_one⟩

/-- $C^2([0, 1])$ regularity of `constantWeight`. -/
theorem contDiffOn_constantWeight : ContDiffOn ℝ 2 constantWeight (Icc 0 1) :=
  contDiff_const.contDiffOn.congr fun _ ht ↦ constantWeight_of_mem_Icc ht

/-- Nonnegativity of `constantWeight` on $[0, 1]$. -/
theorem constantWeight_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ constantWeight t := by
  rw [constantWeight_of_mem_Icc ht]; norm_num

/-- Bound $w(t)(1 - t) \le 1$ on $[0, 1]$ for `constantWeight`. -/
theorem constantWeight_mul_one_sub_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    constantWeight t * (1 - t) ≤ 1 := by
  rw [constantWeight_of_mem_Icc ht]; linarith [ht.1]

/-- Bartlett lag weight $w(t) = 1 - t$ on $[0, 1]$, zero outside. -/
def bartlettWeight (t : ℝ) : ℝ := if t ∈ Icc (0 : ℝ) 1 then 1 - t else 0

lemma bartlettWeight_def : bartlettWeight = fun t ↦ if t ∈ Icc (0 : ℝ) 1 then 1 - t else 0 := by
  rfl

@[simp] lemma bartlettWeight_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bartlettWeight t = 1 - t := ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp] lemma bartlettWeight_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    bartlettWeight t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Unit value at $0$ of `bartlettWeight`. -/
theorem bartlettWeight_zero : bartlettWeight 0 = 1 := by
  rw [bartlettWeight_of_mem_Icc ⟨le_rfl, zero_le_one⟩, sub_zero]

/-- $C^2([0, 1])$ regularity of `bartlettWeight`. -/
theorem contDiffOn_bartlettWeight : ContDiffOn ℝ 2 bartlettWeight (Icc 0 1) :=
  (contDiff_const.sub contDiff_id).contDiffOn.congr fun _ ht ↦ bartlettWeight_of_mem_Icc ht

/-- Nonnegativity of `bartlettWeight` on $[0, 1]$. -/
theorem bartlettWeight_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ bartlettWeight t := by
  rw [bartlettWeight_of_mem_Icc ht]; linarith [ht.2]

/-- Bound $w(t)(1 - t) \le 1$ on $[0, 1]$ for `bartlettWeight`. -/
theorem bartlettWeight_mul_one_sub_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    bartlettWeight t * (1 - t) ≤ 1 := by
  rw [bartlettWeight_of_mem_Icc ht]; nlinarith [ht.1, ht.2]

/-- Parzen cubic-spline lag weight $w(t) = 1 - 6t^2 + 6t^3$ for $0 \le t \le 1/2$ and
$2(1 - t)^3$ for $1/2 < t \le 1$, zero outside. -/
def parzenWeight (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) 1 then
    if t ≤ 1 / 2 then 1 - 6 * t ^ 2 + 6 * t ^ 3 else 2 * (1 - t) ^ 3
  else 0

lemma parzenWeight_def : parzenWeight = fun t ↦
    if t ∈ Icc (0 : ℝ) 1 then
      if t ≤ 1 / 2 then 1 - 6 * t ^ 2 + 6 * t ^ 3 else 2 * (1 - t) ^ 3
    else 0 := by rfl

@[simp] lemma parzenWeight_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parzenWeight t = if t ≤ 1 / 2 then 1 - 6 * t ^ 2 + 6 * t ^ 3 else 2 * (1 - t) ^ 3 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp] lemma parzenWeight_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    parzenWeight t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Unit value at $0$ of `parzenWeight`. -/
theorem parzenWeight_zero : parzenWeight 0 = 1 := by
  rw [parzenWeight_of_mem_Icc ⟨le_rfl, zero_le_one⟩]; norm_num

private lemma hasDerivAt_three_mul_max_sq (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 3 * (max 0 x) ^ 2) (6 * max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : (fun x : ℝ ↦ 3 * (max 0 x) ^ 2) =ᶠ[𝓝 u] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hu] with x hx; simp [max_eq_left hx.le]
    rw [max_eq_left hu.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun t : ℝ ↦ 3 * |t|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).const_mul 3).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) h0
    simp only [zero_add, max_self, smul_eq_mul]
    rcases le_total t 0 with ht | ht
    · simp [max_eq_left ht]
    · rw [max_eq_right ht, show 3 * t ^ 2 - 3 * (0 : ℝ) ^ 2 = 3 * t ^ 2 by ring, Real.norm_eq_abs]
      by_cases hne : t = 0
      · simp [hne]
      · rw [abs_of_nonneg (by positivity : 0 ≤ t⁻¹ * (3 * t ^ 2)), abs_of_nonneg ht]
        exact le_of_eq (by field_simp [hne])
  · have heq : (fun x : ℝ ↦ 3 * (max 0 x) ^ 2) =ᶠ[𝓝 u] fun x ↦ 3 * x ^ 2 := by
      filter_upwards [Ioi_mem_nhds hu] with x hx; simp [max_eq_right hx.le]
    rw [max_eq_right hu.le]
    exact (((hasDerivAt_pow 2 u).const_mul 3).congr_deriv (by ring)).congr_of_eventuallyEq heq

private lemma hasDerivAt_max_cube (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (max 0 x) ^ 3) (3 * (max 0 u) ^ 2) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : (fun x : ℝ ↦ (max 0 x) ^ 3) =ᶠ[𝓝 u] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hu] with x hx; simp [max_eq_left hx.le]
    simp only [max_eq_left hu.le, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq heq
  · simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) h0
    simp only [zero_add, smul_eq_mul, sub_zero]
    rcases le_total t 0 with ht | ht
    · simp [max_eq_left ht, sq_nonneg t]
    · rw [max_eq_right ht, Real.norm_eq_abs]
      by_cases hne : t = 0
      · simp [hne]
      · rw [abs_of_nonneg (by positivity : 0 ≤ t⁻¹ * t ^ 3)]
        exact le_of_eq (by field_simp [hne])
  · have heq : (fun x : ℝ ↦ (max 0 x) ^ 3) =ᶠ[𝓝 u] fun x ↦ x ^ 3 := by
      filter_upwards [Ioi_mem_nhds hu] with x hx; simp [max_eq_right hx.le]
    rw [max_eq_right hu.le]
    exact (by simpa using hasDerivAt_pow 3 u : HasDerivAt _ _ u).congr_of_eventuallyEq heq

private lemma contDiff_two_max_zero_cube : ContDiff ℝ 2 (fun u : ℝ ↦ (max 0 u) ^ 3) := by
  have hc1 : ContDiff ℝ 1 (fun x : ℝ ↦ 3 * (max 0 x) ^ 2) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u ↦ (hasDerivAt_three_mul_max_sq u).differentiableAt, ?_⟩
    have hd : deriv (fun x : ℝ ↦ 3 * (max 0 x) ^ 2) = fun u ↦ 6 * max 0 u :=
      funext fun u ↦ (hasDerivAt_three_mul_max_sq u).deriv
    rw [hd]
    exact continuous_const.mul (continuous_const.max continuous_id)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_max_cube u).differentiableAt, by simp, ?_⟩
  have hd0 : deriv (fun u : ℝ ↦ (max 0 u) ^ 3) = fun x ↦ 3 * (max 0 x) ^ 2 :=
    funext fun u ↦ (hasDerivAt_max_cube u).deriv
  rwa [hd0]

/-- $C^2([0, 1])$ regularity of `parzenWeight`. -/
theorem contDiffOn_parzenWeight : ContDiffOn ℝ 2 parzenWeight (Icc 0 1) := by
  have hspline : ContDiff ℝ 2
      (fun t : ℝ ↦ (1 - 6 * t ^ 2 + 6 * t ^ 3) - 8 * (max 0 (t - 1 / 2)) ^ 3) := by
    have hpoly : ContDiff ℝ 2 (fun t : ℝ ↦ 1 - 6 * t ^ 2 + 6 * t ^ 3) :=
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).add
        (contDiff_const.mul (contDiff_id.pow 3))
    exact hpoly.sub (contDiff_const.mul
      (contDiff_two_max_zero_cube.comp (contDiff_id.sub contDiff_const)))
  refine hspline.contDiffOn.congr fun t ht ↦ ?_
  rw [parzenWeight_of_mem_Icc ht]
  by_cases h : t ≤ 1 / 2
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot, max_eq_left (by linarith : t - 1 / 2 ≤ 0)]
    ring
  · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle h, max_eq_right (by linarith : 0 ≤ t - 1 / 2)]
    ring

/-- Nonnegativity of `parzenWeight` on $[0, 1]$. -/
theorem parzenWeight_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ parzenWeight t := by
  rw [parzenWeight_of_mem_Icc ht]
  split_ifs with h <;> [nlinarith [ht.1, sq_nonneg t]; nlinarith [ht.2, sq_nonneg (1 - t)]]

/-- Bound $w(t)(1 - t) \le 1$ on $[0, 1]$ for `parzenWeight`. -/
theorem parzenWeight_mul_one_sub_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parzenWeight t * (1 - t) ≤ 1 := by
  have hw_le : parzenWeight t ≤ 1 := by
    rw [parzenWeight_of_mem_Icc ht]
    split_ifs with h <;> [nlinarith [ht.1, ht.2, sq_nonneg t]; nlinarith [ht.2, sq_nonneg (1 - t)]]
  nlinarith [parzenWeight_nonneg ht, hw_le, ht.1, ht.2]

/-- Tukey–Hanning lag weight $w(t) = (1 + \cos(\pi t)) / 2$ on $[0, 1]$, zero outside. -/
def tukeyHanningWeight (t : ℝ) : ℝ :=
  if t ∈ Icc (0 : ℝ) 1 then (1 + Real.cos (Real.pi * t)) / 2 else 0

lemma tukeyHanningWeight_def : tukeyHanningWeight =
    fun t ↦ if t ∈ Icc (0 : ℝ) 1 then (1 + Real.cos (Real.pi * t)) / 2 else 0 := by rfl

@[simp] lemma tukeyHanningWeight_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tukeyHanningWeight t = (1 + Real.cos (Real.pi * t)) / 2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp] lemma tukeyHanningWeight_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    tukeyHanningWeight t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Unit value at $0$ of `tukeyHanningWeight`. -/
theorem tukeyHanningWeight_zero : tukeyHanningWeight 0 = 1 := by
  rw [tukeyHanningWeight_of_mem_Icc ⟨le_rfl, zero_le_one⟩, mul_zero, Real.cos_zero]; norm_num

/-- $C^2([0, 1])$ regularity of `tukeyHanningWeight`. -/
theorem contDiffOn_tukeyHanningWeight : ContDiffOn ℝ 2 tukeyHanningWeight (Icc 0 1) :=
  ((contDiff_const.add (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).div_const
    2).contDiffOn.congr fun _ ht ↦ tukeyHanningWeight_of_mem_Icc ht

/-- Nonnegativity of `tukeyHanningWeight` on $[0, 1]$. -/
theorem tukeyHanningWeight_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ tukeyHanningWeight t := by
  rw [tukeyHanningWeight_of_mem_Icc ht]; linarith [Real.neg_one_le_cos (Real.pi * t)]

/-- Bound $w(t)(1 - t) \le 1$ on $[0, 1]$ for `tukeyHanningWeight`. -/
theorem tukeyHanningWeight_mul_one_sub_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tukeyHanningWeight t * (1 - t) ≤ 1 := by
  have hw_le : tukeyHanningWeight t ≤ 1 := by
    rw [tukeyHanningWeight_of_mem_Icc ht]; linarith [Real.cos_le_one (Real.pi * t)]
  nlinarith [tukeyHanningWeight_nonneg ht, hw_le, ht.1, ht.2]

/-- Parzen–Riesz lag weight $w(t) = 1 - t^2$ on $[0, 1]$, zero outside. -/
def parzenRieszWeight (t : ℝ) : ℝ := if t ∈ Icc (0 : ℝ) 1 then 1 - t ^ 2 else 0

lemma parzenRieszWeight_def :
    parzenRieszWeight = fun t ↦ if t ∈ Icc (0 : ℝ) 1 then 1 - t ^ 2 else 0 := by rfl

@[simp] lemma parzenRieszWeight_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parzenRieszWeight t = 1 - t ^ 2 := ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp] lemma parzenRieszWeight_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    parzenRieszWeight t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Unit value at $0$ of `parzenRieszWeight`. -/
theorem parzenRieszWeight_zero : parzenRieszWeight 0 = 1 := by
  rw [parzenRieszWeight_of_mem_Icc ⟨le_rfl, zero_le_one⟩]; norm_num

/-- $C^2([0, 1])$ regularity of `parzenRieszWeight`. -/
theorem contDiffOn_parzenRieszWeight : ContDiffOn ℝ 2 parzenRieszWeight (Icc 0 1) :=
  (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn.congr fun _ ht ↦
    parzenRieszWeight_of_mem_Icc ht

/-- Nonnegativity of `parzenRieszWeight` on $[0, 1]$. -/
theorem parzenRieszWeight_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ parzenRieszWeight t := by
  rw [parzenRieszWeight_of_mem_Icc ht]; nlinarith [ht.1, ht.2]

/-- Bound $w(t)(1 - t) \le 1$ on $[0, 1]$ for `parzenRieszWeight`. -/
theorem parzenRieszWeight_mul_one_sub_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parzenRieszWeight t * (1 - t) ≤ 1 := by
  rw [parzenRieszWeight_of_mem_Icc ht]; nlinarith [ht.1, ht.2, sq_nonneg t]

/-- Parzen–Geometric lag weight $w(t) = 1 / (1 + t)$ on $[0, 1]$, zero outside. -/
def parzenGeometricWeight (t : ℝ) : ℝ := if t ∈ Icc (0 : ℝ) 1 then 1 / (1 + t) else 0

lemma parzenGeometricWeight_def :
    parzenGeometricWeight = fun t ↦ if t ∈ Icc (0 : ℝ) 1 then 1 / (1 + t) else 0 := by rfl

@[simp] lemma parzenGeometricWeight_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parzenGeometricWeight t = 1 / (1 + t) := ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp] lemma parzenGeometricWeight_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    parzenGeometricWeight t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Unit value at $0$ of `parzenGeometricWeight`. -/
theorem parzenGeometricWeight_zero : parzenGeometricWeight 0 = 1 := by
  rw [parzenGeometricWeight_of_mem_Icc ⟨le_rfl, zero_le_one⟩]; norm_num

/-- $C^2([0, 1])$ regularity of `parzenGeometricWeight`. -/
theorem contDiffOn_parzenGeometricWeight : ContDiffOn ℝ 2 parzenGeometricWeight (Icc 0 1) :=
  (contDiffOn_const.div (contDiffOn_const.add contDiffOn_id) fun _ ht ↦ by
    simp only [id_eq]; linarith [ht.1]).congr fun _ ht ↦ parzenGeometricWeight_of_mem_Icc ht

/-- Nonnegativity of `parzenGeometricWeight` on $[0, 1]$. -/
theorem parzenGeometricWeight_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ parzenGeometricWeight t := by
  rw [parzenGeometricWeight_of_mem_Icc ht]; have : 0 < 1 + t := by linarith [ht.1]
  positivity

/-- Bound $w(t)(1 - t) \le 1$ on $[0, 1]$ for `parzenGeometricWeight`. -/
theorem parzenGeometricWeight_mul_one_sub_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parzenGeometricWeight t * (1 - t) ≤ 1 := by
  rw [parzenGeometricWeight_of_mem_Icc ht, div_mul_eq_mul_div, one_mul,
    div_le_one (by linarith [ht.1])]
  linarith [ht.1]

/-- Parzen–Cauchy lag weight $w(t) = 1 / (1 + t^2)$ on $[0, 1]$, zero outside. -/
def parzenCauchyWeight (t : ℝ) : ℝ := if t ∈ Icc (0 : ℝ) 1 then 1 / (1 + t ^ 2) else 0

lemma parzenCauchyWeight_def :
    parzenCauchyWeight = fun t ↦ if t ∈ Icc (0 : ℝ) 1 then 1 / (1 + t ^ 2) else 0 := by rfl

@[simp] lemma parzenCauchyWeight_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parzenCauchyWeight t = 1 / (1 + t ^ 2) := ite_eq_left_iff.mpr fun h ↦ absurd ht h

@[simp] lemma parzenCauchyWeight_of_not_mem_Icc {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    parzenCauchyWeight t = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h ht

/-- Unit value at $0$ of `parzenCauchyWeight`. -/
theorem parzenCauchyWeight_zero : parzenCauchyWeight 0 = 1 := by
  rw [parzenCauchyWeight_of_mem_Icc ⟨le_rfl, zero_le_one⟩]; norm_num

/-- $C^2([0, 1])$ regularity of `parzenCauchyWeight`. -/
theorem contDiffOn_parzenCauchyWeight : ContDiffOn ℝ 2 parzenCauchyWeight (Icc 0 1) :=
  (contDiff_const.div (contDiff_const.add (contDiff_id.pow 2))
    fun _ ↦ by positivity).contDiffOn.congr fun _ ht ↦ parzenCauchyWeight_of_mem_Icc ht

/-- Nonnegativity of `parzenCauchyWeight` on $[0, 1]$. -/
theorem parzenCauchyWeight_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ parzenCauchyWeight t := by
  rw [parzenCauchyWeight_of_mem_Icc ht]; positivity

/-- Bound $w(t)(1 - t) \le 1$ on $[0, 1]$ for `parzenCauchyWeight`. -/
theorem parzenCauchyWeight_mul_one_sub_le_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    parzenCauchyWeight t * (1 - t) ≤ 1 := by
  rw [parzenCauchyWeight_of_mem_Icc ht, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  nlinarith [ht.1, sq_nonneg t]

end WeightCatalog

end Papers.arxiv_2410_00278

end
end
