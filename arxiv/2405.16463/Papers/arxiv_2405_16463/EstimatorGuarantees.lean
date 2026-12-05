module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Haim Permuter, "InfoMat: A Tool
   for the Analysis and Visualization Sequential Information Transfer", arXiv:2405.16463 (v1),
   https://arxiv.org/abs/2405.16463. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16463.GaussianInfoMat
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.Analysis.Asymptotics.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Wishart.Basic

import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Determinant

/-!
# Bias Convergence and Variance Decay of the Gaussian InfoMat Estimator

Unconditional finite-sample and asymptotic performance guarantees for the Gaussian InfoMat
estimator $\hat{\mathrm{I}}_{G,i,j}$ (Proposition 4,
`ISIT.tex:352-360` and Appendix A.3, `ISIT.tex:714-739` in `arXiv:2405.16463v1`):

* `Papers.arxiv_2405_16463.integral_log_chiSquaredMeasure` and
  `Papers.arxiv_2405_16463.variance_log_chiSquaredMeasure`: exact Bartlett log-chi-squared
  moments $\mathbb{E}[\log \chi^2_\nu] = \log 2 + \psi(\nu/2)$ and
  $\mathrm{Var}[\log \chi^2_\nu] = \psi_1(\nu/2) \le 2 / (\nu - 2)$ for $\nu > 2$.
* `Papers.arxiv_2405_16463.sampleCov_log_det_bias_and_variance_le`: finite-sample log-determinant
  bias and $O(p / N)$ variance bounds for $N \ge p + 3$ i.i.d. centered $p$-dimensional Gaussian
  vectors with positive-definite covariance.
* `Papers.arxiv_2405_16463.abs_expectation_gaussianInfoMatEstimator_sub_le` and
  `Papers.arxiv_2405_16463.tendsto_expectation_gaussianInfoMatEstimator`: finite-sample bias
  bound and asymptotic unbiasedness
  $\lim_{N \to \infty} \mathbb{E}[\hat{\mathrm{I}}_{G,i,j}] = \mathrm{I}_{G,i,j}$.
* `Papers.arxiv_2405_16463.variance_gaussianInfoMatEstimator_le`,
  `Papers.arxiv_2405_16463.isBigO_variance_gaussianInfoMatEstimator`, and
  `Papers.arxiv_2405_16463.isBigO_variance_gaussianInfoMatEstimatorFromSeq`: finite-sample and
  asymptotic variance bounds $\mathrm{Var}(\hat{\mathrm{I}}_{G,i,j}) = O(dm / N) = O(dm^2 / n) =
  O(1 / N)$ where $d = \max(d_x, d_y)$.

## Source correspondence

* `\label{prop:gaussian_estiamtor}` (`ISIT.tex:352-360` and Appendix A.3 `ISIT.tex:714-739` in
  `arXiv:2405.16463v1`): `abs_expectation_gaussianInfoMatEstimator_sub_le`,
  `tendsto_expectation_gaussianInfoMatEstimator`,
  `variance_gaussianInfoMatEstimator_le`, `isBigO_variance_gaussianInfoMatEstimator`,
  `isBigO_variance_gaussianInfoMatEstimatorFromSeq`.

## Formalization Notes

None in the statement of Proposition 4; see `README.md#formalization-notes` for minor typographic
notes on the
Appendix A.3 proof formulas (`ISIT.tex:719-721`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Asymptotics
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2405_16463

/-! ### 1. Exact Log-Moments and Digamma/Trigamma Bounds for Chi-Squared Laws -/

section ChiSquaredLogMoments

private lemma mem_interior_integrableExpSet_log_chiSquared {ν : ℝ} (hν : 2 < ν) :
    (0 : ℝ) ∈ interior (integrableExpSet Real.log (TauCeti.Probability.chiSquaredMeasure ν)) := by
  have hν0 : 0 < ν := by linarith
  have hsub : Set.Ioo (-1 : ℝ) 1 ⊆
      integrableExpSet Real.log (TauCeti.Probability.chiSquaredMeasure ν) := by
    intro t ht
    rw [integrableExpSet, Set.mem_ofPred_eq,
      TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hν0]
    have hae : (fun x : ℝ ↦ Real.exp (t * Real.log x)) =ᵐ[
        gammaMeasure (ν / 2) (1 / 2)] fun x : ℝ ↦ x ^ t := by
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (a := ν / 2) (r := (1 : ℝ) / 2)]
        with x hx
      rw [Real.rpow_def_of_pos hx, mul_comm]
    rw [integrable_congr hae,
      TauCeti.Probability.integrable_rpow_gammaMeasure_iff (by positivity) (by positivity)]
    linarith [ht.1]
  exact mem_interior.mpr ⟨Set.Ioo (-1 : ℝ) 1, hsub, isOpen_Ioo, by simp⟩

private lemma mgf_log_chiSquared_eventuallyEq {ν : ℝ} (hν : 2 < ν) :
    mgf Real.log (TauCeti.Probability.chiSquaredMeasure ν) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ (2 : ℝ) ^ t * Real.Gamma (ν / 2 + t) / Real.Gamma (ν / 2) := by
  have hν0 : 0 < ν := by linarith
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
  rw [mgf, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hν0]
  have hae : (fun x : ℝ ↦ Real.exp (t * Real.log x)) =ᵐ[
      gammaMeasure (ν / 2) (1 / 2)] fun x : ℝ ↦ x ^ t := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (a := ν / 2) (r := (1 : ℝ) / 2)]
      with x hx
    rw [Real.rpow_def_of_pos hx, mul_comm]
  rw [integral_congr_ae hae,
    TauCeti.Probability.integral_rpow_gammaMeasure (by positivity) (by positivity)
      (by linarith [ht.1])]
  have htwo : ((1 : ℝ) / 2) ^ (-t) = (2 : ℝ) ^ t := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
  rw [htwo]

private lemma cgf_log_chiSquared_eventuallyEq {ν : ℝ} (hν : 2 < ν) :
    cgf Real.log (TauCeti.Probability.chiSquaredMeasure ν) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t * Real.log 2 + Real.log (Real.Gamma (ν / 2 + t)) -
        Real.log (Real.Gamma (ν / 2)) := by
  filter_upwards [mgf_log_chiSquared_eventuallyEq hν,
    Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t hmgf ht
  rw [cgf, hmgf]
  have hpos1 : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  have hpos2 : 0 < Real.Gamma (ν / 2 + t) := Real.Gamma_pos_of_pos (by linarith [ht.1])
  have hpos3 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [Real.log_div (mul_pos hpos1 hpos2).ne' hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne',
    Real.log_rpow (by norm_num)]

private lemma hasDerivAt_log_Gamma_add {a : ℝ} (t : ℝ) (ht : -a < t) :
    HasDerivAt (fun s : ℝ ↦ Real.log (Real.Gamma (a + s))) (Real.digamma (a + t)) t := by
  have hne : ∀ m : ℕ, a + t ≠ -(m : ℝ) := fun m h ↦ by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hd : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (a + t)) (a + t) :=
    Real.hasDerivAt_log_Gamma hne
  have hlin : HasDerivAt (fun s : ℝ ↦ a + s) 1 t := (hasDerivAt_id t).const_add a
  simpa [Function.comp_def] using hd.comp t hlin

/-- **Mean of log-chi-squared**: for $\nu > 2$,
$\mathbb{E}[\log \chi^2_\nu] = \log 2 + \psi(\nu / 2)$. -/
theorem integral_log_chiSquaredMeasure {ν : ℝ} (hν : 2 < ν) :
    ∫ x : ℝ, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure ν) =
      Real.log 2 + Real.digamma (ν / 2) := by
  have h0 := mem_interior_integrableExpSet_log_chiSquared hν
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by linarith)
  have hd1 : HasDerivAt (cgf Real.log (TauCeti.Probability.chiSquaredMeasure ν))
      (∫ x : ℝ, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure ν)) 0 := by
    have h := (analyticAt_cgf h0).differentiableAt.hasDerivAt
    rwa [deriv_cgf_zero h0, probReal_univ, div_one] at h
  have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.log 2 + Real.log (Real.Gamma (ν / 2 + t)) -
      Real.log (Real.Gamma (ν / 2))) (Real.log 2 + Real.digamma (ν / 2)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.log 2) (Real.log 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.log 2)
    have h2 := hasDerivAt_log_Gamma_add (a := ν / 2) 0 (by linarith)
    simpa using (h1.add h2).sub_const (Real.log (Real.Gamma (ν / 2)))
  exact hd1.unique (hd2.congr_of_eventuallyEq (cgf_log_chiSquared_eventuallyEq hν))

/-- **Variance of log-chi-squared**: for $\nu > 2$,
$\mathrm{Var}[\log; \chi^2_\nu] = \psi_1(\nu / 2)$. -/
theorem variance_log_chiSquaredMeasure {ν : ℝ} (hν : 2 < ν) :
    Var[Real.log; TauCeti.Probability.chiSquaredMeasure ν] = Real.polygamma 1 (ν / 2) := by
  have h0 := mem_interior_integrableExpSet_log_chiSquared hν
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure ν) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (by linarith)
  have hvar : iteratedDeriv 2 (cgf Real.log (TauCeti.Probability.chiSquaredMeasure ν)) 0 =
      Var[Real.log; TauCeti.Probability.chiSquaredMeasure ν] := by
    rw [iteratedDeriv_two_cgf_eq_integral h0, mgf_zero,
      deriv_cgf_zero h0, probReal_univ, div_one, div_one,
      variance_eq_integral (memLp_of_mem_interior_integrableExpSet h0 2).aemeasurable]
    simp only [Real.exp_zero, mul_one, zero_mul]
  have hev_deriv : deriv (cgf Real.log (TauCeti.Probability.chiSquaredMeasure ν)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ Real.log 2 + Real.digamma (ν / 2 + t) := by
    filter_upwards [isOpen_interior.eventually_mem h0,
      Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht hball
    have hd_ev : cgf Real.log (TauCeti.Probability.chiSquaredMeasure ν) =ᶠ[𝓝 t]
        fun s : ℝ ↦ s * Real.log 2 + Real.log (Real.Gamma (ν / 2 + s)) -
          Real.log (Real.Gamma (ν / 2)) := by
      filter_upwards [Ioo_mem_nhds hball.1 hball.2] with s hs
      rw [cgf, mgf, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by linarith)]
      have hae : (fun x : ℝ ↦ Real.exp (s * Real.log x)) =ᵐ[
          gammaMeasure (ν / 2) (1 / 2)] fun x : ℝ ↦ x ^ s := by
        filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (a := ν / 2) (r := (1 : ℝ) / 2)]
          with x hx
        rw [Real.rpow_def_of_pos hx, mul_comm]
      rw [integral_congr_ae hae,
        TauCeti.Probability.integral_rpow_gammaMeasure (by positivity) (by positivity)
          (by linarith [hs.1])]
      have htwo : ((1 : ℝ) / 2) ^ (-s) = (2 : ℝ) ^ s := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      rw [htwo]
      have hpos1 : 0 < (2 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
      have hpos2 : 0 < Real.Gamma (ν / 2 + s) := Real.Gamma_pos_of_pos (by linarith [hs.1])
      have hpos3 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by linarith)
      rw [Real.log_div (mul_pos hpos1 hpos2).ne' hpos3.ne', Real.log_mul hpos1.ne' hpos2.ne',
        Real.log_rpow (by norm_num)]
    have hd1 : HasDerivAt (cgf Real.log (TauCeti.Probability.chiSquaredMeasure ν))
        (deriv (cgf Real.log (TauCeti.Probability.chiSquaredMeasure ν)) t) t :=
      (analyticAt_cgf ht).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun s : ℝ ↦ s * Real.log 2 + Real.log (Real.Gamma (ν / 2 + s)) -
        Real.log (Real.Gamma (ν / 2))) (Real.log 2 + Real.digamma (ν / 2 + t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.log 2) (Real.log 2) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.log 2)
      have h2 := hasDerivAt_log_Gamma_add (a := ν / 2) t (by linarith [hball.1])
      simpa using (h1.add h2).sub_const (Real.log (Real.Gamma (ν / 2)))
    exact hd1.unique (hd2.congr_of_eventuallyEq hd_ev)
  have hd_second : HasDerivAt (deriv (cgf Real.log (TauCeti.Probability.chiSquaredMeasure ν)))
      (Real.polygamma 1 (ν / 2)) 0 := by
    have hdiff : DifferentiableAt ℝ Real.digamma (ν / 2) := by
      have hpg0 : Real.polygamma 0 = Real.digamma := funext Real.polygamma_zero
      rw [← hpg0]
      exact Real.differentiableAt_polygamma 0 (x := ν / 2) (fun k h ↦ by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith)
    have hlin : HasDerivAt (fun t : ℝ ↦ ν / 2 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (ν / 2)
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.log 2 + Real.digamma (ν / 2 + t))
        (deriv Real.digamma (ν / 2)) 0 := by
      have h0d : HasDerivAt Real.digamma (deriv Real.digamma (ν / 2)) (ν / 2 + 0) := by
        simpa only [add_zero] using hdiff.hasDerivAt
      simpa using (h0d.comp (0 : ℝ) hlin).const_add (Real.log 2)
    rw [← Real.polygamma_one] at hcomp
    exact hcomp.congr_of_eventuallyEq hev_deriv
  rw [← hvar, iteratedDeriv_succ, iteratedDeriv_one]
  exact hd_second.deriv

/-- **Upper bound on trigamma $\psi_1(x)$**: for $x > 1$,
$0 \le \psi_1(x) \le 1 / (x - 1)$. -/
theorem polygamma_one_nonneg_and_le {x : ℝ} (hx : 1 < x) :
    0 ≤ Real.polygamma 1 x ∧ Real.polygamma 1 x ≤ 1 / (x - 1) := by
  have hx0 : 0 < x := by linarith
  have hsum := Real.hasSum_polygamma_of_pos (le_rfl) hx0
  have hfun : (fun k : ℕ ↦ (-1 : ℝ) ^ (1 + 1) * ↑(Nat.factorial 1) / (x + ↑k) ^ (1 + 1)) =
      fun k : ℕ ↦ ((x + ↑k) ^ 2)⁻¹ := by
    ext k
    simp [pow_two, one_div]
  have hsum' : HasSum (fun k : ℕ ↦ ((x + k) ^ 2)⁻¹) (Real.polygamma 1 x) :=
    hfun ▸ hsum
  have hnonneg : 0 ≤ Real.polygamma 1 x :=
    hsum'.nonneg fun k ↦ inv_nonneg.mpr (sq_nonneg _)
  have hle : Real.polygamma 1 x ≤ (x - 1)⁻¹ := by
    refine le_of_tendsto_of_tendsto hsum'.tendsto_sum_nat tendsto_const_nhds
      (Filter.Eventually.of_forall fun N ↦ ?_)
    calc ∑ k ∈ Finset.range N, ((x + k) ^ 2)⁻¹
        ≤ ∑ k ∈ Finset.range N, ((x - 1 + k)⁻¹ - (x + k)⁻¹) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          have h1 : 0 < x - 1 + k := by linarith
          have h2 : 0 < x + k := by linarith
          have hdiff : (x - 1 + k)⁻¹ - (x + k)⁻¹ = 1 / ((x - 1 + k) * (x + k)) := by
            field_simp [h1.ne', h2.ne']
            ring
          rw [hdiff, one_div]
          exact inv_anti₀ (mul_pos h1 h2) (by nlinarith)
      _ = (x - 1)⁻¹ - (x - 1 + (N : ℝ))⁻¹ := by
          have hshift : ∀ k : ℕ, (x - 1 + k)⁻¹ - (x + k)⁻¹ =
              (x - 1 + (k : ℝ))⁻¹ - (x - 1 + ((k + 1 : ℕ) : ℝ))⁻¹ := fun k ↦ by
            push_cast
            ring
          simp_rw [hshift]
          rw [Finset.sum_range_sub' (fun k : ℕ ↦ (x - 1 + (k : ℝ))⁻¹) N]
          simp
      _ ≤ (x - 1)⁻¹ := sub_le_self _ (inv_nonneg.mpr (by positivity))
  exact ⟨hnonneg, by simpa only [one_div] using hle⟩

/-- **Log-chi-squared bias and variance bounds**: for $\nu > 2$,
$|\mathbb{E}[\log \chi^2_\nu] - \log \nu| \le 2 / \nu$ and
$\mathrm{Var}[\log; \chi^2_\nu] \le 2 / (\nu - 2)$. -/
theorem log_chiSquared_bias_and_variance_le {ν : ℝ} (hν : 2 < ν) :
    |(∫ x : ℝ, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure ν)) - Real.log ν| ≤ 2 / ν ∧
      Var[Real.log; TauCeti.Probability.chiSquaredMeasure ν] ≤ 2 / (ν - 2) := by
  have hν0 : 0 < ν := by linarith
  refine ⟨?_, ?_⟩
  · rw [integral_log_chiSquaredMeasure hν]
    have hlog : Real.log ν = Real.log 2 + Real.log (ν / 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      ring
    rw [hlog]
    have heq : Real.log 2 + Real.digamma (ν / 2) - (Real.log 2 + Real.log (ν / 2)) =
        Real.digamma (ν / 2) - Real.log (ν / 2) := by ring
    rw [heq]
    calc |Real.digamma (ν / 2) - Real.log (ν / 2)|
        ≤ 1 / (ν / 2) := Real.abs_digamma_sub_log_le (by positivity)
      _ = 2 / ν := by field_simp
  · rw [variance_log_chiSquaredMeasure hν]
    calc Real.polygamma 1 (ν / 2)
        ≤ 1 / (ν / 2 - 1) := (polygamma_one_nonneg_and_le (by linarith)).2
      _ = 2 / (ν - 2) := by field_simp

end ChiSquaredLogMoments

/-! ### 2. Wishart Sample Covariance Log-Determinant Bias and Variance -/

section WishartLogDet

private lemma memLp_log_chiSquared {ν : ℝ} (hν : 2 < ν) :
    MemLp Real.log 2 (TauCeti.Probability.chiSquaredMeasure ν) :=
  memLp_of_mem_interior_integrableExpSet (mem_interior_integrableExpSet_log_chiSquared hν) 2

private lemma chiSquared_dof_gt_two {N p : ℕ} (hN : p + 3 ≤ N) (k : Fin p) :
    2 < (N : ℝ) - k.1 := by
  have hk : (k.1 : ℝ) + 1 ≤ p := by exact_mod_cast k.2
  have hpN' : (p : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma isProbabilityMeasure_chiSquared_sub {N p : ℕ} (hN : p + 3 ≤ N) :
    ∀ i : Fin p, IsProbabilityMeasure
      (TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - i.1)) := fun i ↦
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure
    (by linarith [chiSquared_dof_gt_two hN i])

private lemma memLp_eval_log_chiSquaredProduct {N p : ℕ} (hN : p + 3 ≤ N) (k : Fin p) :
    MemLp (fun w : Fin p → ℝ ↦ Real.log (w k)) 2
      (Measure.pi (fun i : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - i.1))) := by
  let _ := isProbabilityMeasure_chiSquared_sub hN
  have hmp := measurePreserving_eval
    (fun i : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - i.1)) k
  change MemLp (Real.log ∘ fun w : Fin p → ℝ ↦ w k) 2 _
  rw [← memLp_map_measure_iff Real.measurable_log.aestronglyMeasurable
    (measurable_pi_apply k).aemeasurable, hmp.map_eq]
  exact memLp_log_chiSquared (chiSquared_dof_gt_two hN k)

private lemma ae_pos_chiSquaredProduct {N p : ℕ} (hN : p + 3 ≤ N) :
    ∀ᵐ w ∂(Measure.pi
      (fun i : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - i.1))),
      ∀ k : Fin p, 0 < w k := by
  let _ := isProbabilityMeasure_chiSquared_sub hN
  exact Filter.eventually_all.mpr fun k ↦
    Measure.tendsto_eval_ae_ae.eventually
      (TauCeti.Probability.ae_pos_chiSquaredMeasure (by linarith [chiSquared_dof_gt_two hN k]))

private lemma integrable_sum_log_chiSquaredProduct {N p : ℕ} (hN : p + 3 ≤ N)
    (s : Finset (Fin p)) :
    Integrable (fun w : Fin p → ℝ ↦ ∑ k ∈ s, Real.log (w k))
      (Measure.pi (fun i : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - i.1))) := by
  let _ := isProbabilityMeasure_chiSquared_sub hN
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero (Fin p → ℝ) ℝ _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ((memLp_eval_log_chiSquaredProduct hN a).integrable one_le_two).add ih

private lemma integral_pi_sum_log_chiSquared {N p : ℕ} (hN : p + 3 ≤ N) :
    let πChi : Measure (Fin p → ℝ) :=
      Measure.pi (fun k : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1))
    ∫ w : Fin p → ℝ, ∑ k : Fin p, Real.log (w k) ∂πChi = ∑ k : Fin p,
      ∫ x : ℝ, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1)) := by
  dsimp only
  let _ := isProbabilityMeasure_chiSquared_sub hN
  have hsum : ∀ s : Finset (Fin p),
      ∫ w : Fin p → ℝ, ∑ k ∈ s, Real.log (w k) ∂
        (Measure.pi fun i : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - i.1)) =
      ∑ k ∈ s, ∫ w : Fin p → ℝ, Real.log (w k) ∂
        (Measure.pi fun i : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - i.1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add ((memLp_eval_log_chiSquaredProduct hN a).integrable one_le_two)
        (integrable_sum_log_chiSquaredProduct hN s), ih]
  rw [hsum Finset.univ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hev : Measure.map (Function.eval k)
      (Measure.pi fun i : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - i.1)) =
      TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1) :=
    (measurePreserving_eval _ k).map_eq
  rw [← hev, integral_map (measurable_pi_apply k).aemeasurable
    (Real.measurable_log.aestronglyMeasurable)]

private lemma variance_pi_sum_log_chiSquared {N p : ℕ} (hN : p + 3 ≤ N) :
    let πChi : Measure (Fin p → ℝ) :=
      Measure.pi (fun k : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1))
    Var[fun w : Fin p → ℝ ↦ ∑ k : Fin p, Real.log (w k); πChi] =
      ∑ k : Fin p, Var[Real.log; TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1)] := by
  dsimp only
  let _ := isProbabilityMeasure_chiSquared_sub hN
  have hindep : iIndepFun (fun (k : Fin p) (w : Fin p → ℝ) ↦ Real.log (w k))
      (Measure.pi fun i : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - i.1)) :=
    iIndepFun_pi (X := fun _ ↦ Real.log) (fun _ ↦ Real.measurable_log.aemeasurable)
  have hfn : (fun w : Fin p → ℝ ↦ ∑ k : Fin p, Real.log (w k)) =
      ∑ k : Fin p, fun w : Fin p → ℝ ↦ Real.log (w k) := by
    ext w
    simp
  rw [hfn, IndepFun.variance_sum (fun k _ ↦ memLp_eval_log_chiSquaredProduct hN k) _]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hev : Measure.map (Function.eval k)
        (Measure.pi fun i : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - i.1)) =
        TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1) :=
      (measurePreserving_eval _ k).map_eq
    rw [← hev, variance_map Real.measurable_log.aemeasurable (measurable_pi_apply k).aemeasurable]
    rfl
  · intro i _ j _ hij
    exact hindep.indepFun hij

private lemma memLp_log_det_wishart
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N p : ℕ} (hN : p + 3 ≤ N)
    {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef)
    {Z : Fin N → Ω → EuclideanSpace ℝ (Fin p)}
    (hLaw : ∀ r, HasLaw (Z r) (multivariateGaussian 0 Cov) P)
    (hindep : iIndepFun Z P) :
    MemLp (fun ω ↦ Real.log ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
      Matrix (Fin p) (Fin p) ℝ)).det) 2 P := by
  have hpN : p ≤ N := by omega
  have hWish := TauCeti.Probability.hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
    hCov hpN hLaw hindep
  have hDet := TauCeti.Probability.hasLaw_det_nonsingularWishartMeasure hWish hCov (by
    have : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hpN
    linarith)
  let πChi : Measure (Fin p → ℝ) :=
    Measure.pi (fun k : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1))
  let _ := isProbabilityMeasure_chiSquared_sub hN
  have hae_prod : (fun w : Fin p → ℝ ↦ Real.log (Cov.det * ∏ k : Fin p, w k)) =ᵐ[πChi]
      fun w : Fin p → ℝ ↦ Real.log Cov.det + ∑ k : Fin p, Real.log (w k) := by
    filter_upwards [ae_pos_chiSquaredProduct hN] with w hw
    rw [Real.log_mul hCov.det_pos.ne' (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hw k).ne'),
      Real.log_prod fun k _ ↦ (hw k).ne']
  have hDetAEMeas : AEMeasurable (fun ω ↦ ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
      Matrix (Fin p) (Fin p) ℝ)).det) P :=
    (continuous_id.matrix_det.comp continuous_subtype_val).measurable.comp_aemeasurable
      hWish.aemeasurable
  have hMapMeas : Measurable (fun w : Fin p → ℝ ↦ Cov.det * ∏ k : Fin p, w k) := by fun_prop
  change MemLp (Real.log ∘ fun ω ↦ ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
    Matrix (Fin p) (Fin p) ℝ)).det) 2 P
  rw [← memLp_map_measure_iff Real.measurable_log.aestronglyMeasurable hDetAEMeas,
    hDet.map_eq,
    memLp_map_measure_iff Real.measurable_log.aestronglyMeasurable hMapMeas.aemeasurable]
  change MemLp (fun w : Fin p → ℝ ↦ Real.log (Cov.det * ∏ k : Fin p, w k)) 2 πChi
  rw [memLp_congr_ae hae_prod]
  have hmem_sum : ∀ s : Finset (Fin p),
      MemLp (fun w : Fin p → ℝ ↦ ∑ k ∈ s, Real.log (w k)) 2 πChi := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact memLp_const (0 : ℝ)
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (memLp_eval_log_chiSquaredProduct hN a).add ih
  exact (memLp_const _).add (hmem_sum Finset.univ)

/-- **Log-determinant bias and variance for Gaussian sample covariance**:
for $N \ge p + 3$ i.i.d. samples $Z_0, \dots, Z_{N-1} \sim \mathcal{N}(0, \mathrm{Cov})$ in
$\mathbb{R}^p$ with $\mathrm{Cov} \succ 0$, let $\hat{\Sigma}_N = \frac{1}{N} \sum_{r=0}^{N-1}
Z_r Z_r^\top$. Then:
1. $|\mathbb{E}[\log \det \hat{\Sigma}_N] - \log \det \mathrm{Cov}| \le
   \frac{2p}{N - p + 1} + p \log\!\left(\frac{N}{N - p + 1}\right)$,
2. $\mathrm{Var}[\log \det \hat{\Sigma}_N] \le \frac{2p}{N - p - 1}$. -/
theorem sampleCov_log_det_bias_and_variance_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N p : ℕ} (hN : p + 3 ≤ N)
    {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef)
    {Z : Fin N → Ω → EuclideanSpace ℝ (Fin p)}
    (hLaw : ∀ r, HasLaw (Z r) (multivariateGaussian 0 Cov) P)
    (hindep : iIndepFun Z P) :
    let covHat : Ω → Matrix (Fin p) (Fin p) ℝ :=
      fun ω ↦ (N : ℝ)⁻¹ • (TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
        Matrix (Fin p) (Fin p) ℝ)
    |(∫ ω, Real.log (covHat ω).det ∂P) - Real.log Cov.det| ≤
        2 * (p : ℝ) / ((N : ℝ) - p + 1) +
          (p : ℝ) * Real.log ((N : ℝ) / ((N : ℝ) - p + 1)) ∧
      Var[fun ω ↦ Real.log (covHat ω).det; P] ≤
        2 * (p : ℝ) / ((N : ℝ) - p - 1) := by
  dsimp only
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 3 ≤ N := by omega
    positivity
  have hpN : p ≤ N := by omega
  have hWish := TauCeti.Probability.hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
    hCov hpN hLaw hindep
  have hDet := TauCeti.Probability.hasLaw_det_nonsingularWishartMeasure hWish hCov (by
    have : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hpN
    linarith)
  let πChi : Measure (Fin p → ℝ) :=
    Measure.pi (fun k : Fin p ↦ TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1))
  let _ := isProbabilityMeasure_chiSquared_sub hN
  have hpos_W : ∀ᵐ ω ∂P, 0 < ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
      Matrix (Fin p) (Fin p) ℝ)).det := by
    have hpd := (hWish.ae_iff
      (measurableSet_setOfPred.mp (TauCeti.measurableSet_posDefMatrix p))).mpr
        (TauCeti.Probability.ae_posDef_nonsingularWishartMeasure (N : ℝ) Cov)
    filter_upwards [hpd] with ω hω
    exact hω.det_pos
  have hae_det : (fun ω ↦ Real.log (((N : ℝ)⁻¹ •
      (TauCeti.Probability.wishartGram (fun r ↦ Z r ω) : Matrix (Fin p) (Fin p) ℝ)).det)) =ᵐ[P]
      fun ω ↦ -(p : ℝ) * Real.log (N : ℝ) +
        Real.log ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
          Matrix (Fin p) (Fin p) ℝ)).det := by
    filter_upwards [hpos_W] with ω hω
    rw [Matrix.det_smul, Fintype.card_fin,
      Real.log_mul (pow_pos (inv_pos.mpr hN_pos) p).ne' hω.ne',
      Real.log_pow, Real.log_inv]
    ring
  have hae_prod : (fun w : Fin p → ℝ ↦ Real.log (Cov.det * ∏ k : Fin p, w k)) =ᵐ[πChi]
      fun w : Fin p → ℝ ↦ Real.log Cov.det + ∑ k : Fin p, Real.log (w k) := by
    filter_upwards [ae_pos_chiSquaredProduct hN] with w hw
    rw [Real.log_mul hCov.det_pos.ne' (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hw k).ne'),
      Real.log_prod fun k _ ↦ (hw k).ne']
  have hDetAEMeas : AEMeasurable (fun ω ↦ ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
      Matrix (Fin p) (Fin p) ℝ)).det) P :=
    (continuous_id.matrix_det.comp continuous_subtype_val).measurable.comp_aemeasurable
      hWish.aemeasurable
  have hMapMeas : Measurable (fun w : Fin p → ℝ ↦ Cov.det * ∏ k : Fin p, w k) := by fun_prop
  have hLogDet_eq_int :
      ∫ ω, Real.log ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
        Matrix (Fin p) (Fin p) ℝ)).det ∂P =
        Real.log Cov.det + ∑ k : Fin p,
          ∫ x, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1)) := by
    rw [← integral_map hDetAEMeas Real.measurable_log.aestronglyMeasurable,
      hDet.map_eq,
      integral_map hMapMeas.aemeasurable Real.measurable_log.aestronglyMeasurable,
      integral_congr_ae hae_prod,
      integral_add (integrable_const _) (integrable_sum_log_chiSquaredProduct hN Finset.univ),
      integral_const, probReal_univ, one_smul, integral_pi_sum_log_chiSquared hN]
  have hLogDet_eq_var :
      Var[fun ω ↦ Real.log ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
        Matrix (Fin p) (Fin p) ℝ)).det; P] =
        ∑ k : Fin p, Var[Real.log; TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1)] := by
    change Var[Real.log ∘ fun ω ↦ ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
      Matrix (Fin p) (Fin p) ℝ)).det; P] = _
    rw [← variance_map Real.measurable_log.aemeasurable hDetAEMeas,
      hDet.map_eq,
      variance_map Real.measurable_log.aemeasurable hMapMeas.aemeasurable]
    change Var[fun w : Fin p → ℝ ↦ Real.log (Cov.det * ∏ k : Fin p, w k); πChi] = _
    rw [variance_congr hae_prod,
      variance_const_add (integrable_sum_log_chiSquaredProduct hN Finset.univ).aestronglyMeasurable
        (Real.log Cov.det),
      variance_pi_sum_log_chiSquared hN]
  have hMemW := memLp_log_det_wishart hN hCov hLaw hindep
  have hpN' : (p : ℝ) + 3 ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨?_, ?_⟩
  · rw [integral_congr_ae hae_det,
      integral_add (integrable_const _) (hMemW.integrable one_le_two),
      integral_const, probReal_univ, one_smul, hLogDet_eq_int]
    have hsum_logN : (p : ℝ) * Real.log (N : ℝ) = ∑ _ : Fin p, Real.log (N : ℝ) := by
      simp
    have hdiff : -(p : ℝ) * Real.log (N : ℝ) + (Real.log Cov.det +
        ∑ k : Fin p, ∫ x, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1))) -
        Real.log Cov.det =
        ∑ k : Fin p, ((∫ x, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1)) -
          Real.log ((N : ℝ) - k.1)) + Real.log (((N : ℝ) - k.1) / (N : ℝ))) := by
      have hlog_div : ∀ k : Fin p, Real.log (((N : ℝ) - k.1) / (N : ℝ)) =
          Real.log ((N : ℝ) - k.1) - Real.log (N : ℝ) := fun k ↦
        Real.log_div (by linarith [chiSquared_dof_gt_two hN k]) hN_pos.ne'
      simp_rw [hlog_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← hsum_logN]
      ring
    rw [hdiff]
    calc |∑ k : Fin p, ((∫ x, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1)) -
            Real.log ((N : ℝ) - k.1)) + Real.log (((N : ℝ) - k.1) / (N : ℝ)))|
        ≤ ∑ k : Fin p, |(∫ x, Real.log x ∂(TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1)) -
            Real.log ((N : ℝ) - k.1)) + Real.log (((N : ℝ) - k.1) / (N : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin p, (2 / ((N : ℝ) - k.1) + Real.log ((N : ℝ) / ((N : ℝ) - k.1))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk2 := chiSquared_dof_gt_two hN k
          have h1 := (log_chiSquared_bias_and_variance_le hk2).1
          have h2 : |Real.log (((N : ℝ) - k.1) / (N : ℝ))| =
              Real.log ((N : ℝ) / ((N : ℝ) - k.1)) := by
            have hle1 : ((N : ℝ) - k.1) / (N : ℝ) ≤ 1 := by
              rw [div_le_one hN_pos]
              linarith [Nat.cast_nonneg (α := ℝ) k.1]
            rw [abs_of_nonpos (Real.log_nonpos (by positivity) hle1), ← Real.log_inv, inv_div]
          exact (abs_add_le _ _).trans (add_le_add h1 h2.le)
      _ ≤ ∑ _ : Fin p, (2 / ((N : ℝ) - p + 1) +
            Real.log ((N : ℝ) / ((N : ℝ) - p + 1))) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk : (k.1 : ℝ) + 1 ≤ p := by exact_mod_cast k.2
          have hden : (N : ℝ) - p + 1 ≤ (N : ℝ) - k.1 := by linarith
          have hden_pos : 0 < (N : ℝ) - p + 1 := by linarith
          refine add_le_add (div_le_div_of_nonneg_left (by norm_num) hden_pos hden) ?_
          exact Real.log_le_log (div_pos hN_pos (by linarith))
            (div_le_div_of_nonneg_left hN_pos.le hden_pos hden)
      _ = 2 * (p : ℝ) / ((N : ℝ) - p + 1) +
            (p : ℝ) * Real.log ((N : ℝ) / ((N : ℝ) - p + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · rw [variance_congr hae_det, variance_const_add hMemW.aestronglyMeasurable
      (-(p : ℝ) * Real.log (N : ℝ)), hLogDet_eq_var]
    calc ∑ k : Fin p, Var[Real.log; TauCeti.Probability.chiSquaredMeasure ((N : ℝ) - k.1)]
        ≤ ∑ k : Fin p, 2 / (((N : ℝ) - k.1) - 2) :=
          Finset.sum_le_sum fun k _ ↦
            (log_chiSquared_bias_and_variance_le (chiSquared_dof_gt_two hN k)).2
      _ ≤ ∑ _ : Fin p, 2 / ((N : ℝ) - p - 1) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk : (k.1 : ℝ) + 1 ≤ p := by exact_mod_cast k.2
          exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      _ = 2 * (p : ℝ) / ((N : ℝ) - p - 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

end WishartLogDet

/-! ### 3. Proposition 4: Bias Convergence and Variance Decay of Gaussian InfoMat Estimator -/

section GaussianInfoMatEstimatorGuarantees

private lemma variance_linear_comb_four_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B C D : Ω → ℝ}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) (hC : MemLp C 2 P) (hD : MemLp D 2 P) :
    Var[fun ω ↦ 2⁻¹ * (A ω + B ω - C ω - D ω); P] ≤
      Var[A; P] + Var[B; P] + Var[C; P] + Var[D; P] := by
  have hABCD : MemLp (fun ω ↦ 2⁻¹ * (A ω + B ω - C ω - D ω)) 2 P :=
    (((hA.add hB).sub hC).sub hD).const_mul 2⁻¹
  rw [variance_eq_integral hABCD.aemeasurable, variance_eq_integral hA.aemeasurable,
    variance_eq_integral hB.aemeasurable, variance_eq_integral hC.aemeasurable,
    variance_eq_integral hD.aemeasurable]
  have hAB : Integrable (fun ω ↦ A ω + B ω) P :=
    (hA.integrable one_le_two).add (hB.integrable one_le_two)
  have hABC : Integrable (fun ω ↦ A ω + B ω - C ω) P :=
    hAB.sub (hC.integrable one_le_two)
  have hint : ∫ ω, 2⁻¹ * (A ω + B ω - C ω - D ω) ∂P =
      2⁻¹ * ((∫ ω, A ω ∂P) + (∫ ω, B ω ∂P) - (∫ ω, C ω ∂P) - (∫ ω, D ω ∂P)) := by
    rw [integral_const_mul, integral_sub hABC (hD.integrable one_le_two),
      integral_sub hAB (hC.integrable one_le_two),
      integral_add (hA.integrable one_le_two) (hB.integrable one_le_two)]
  have hpt : ∀ ω : Ω,
      (2⁻¹ * (A ω + B ω - C ω - D ω) -
        ∫ ω', 2⁻¹ * (A ω' + B ω' - C ω' - D ω') ∂P) ^ 2 ≤
        (A ω - ∫ ω', A ω' ∂P) ^ 2 + (B ω - ∫ ω', B ω' ∂P) ^ 2 +
          (C ω - ∫ ω', C ω' ∂P) ^ 2 + (D ω - ∫ ω', D ω' ∂P) ^ 2 := by
    intro ω
    rw [hint]
    set a := A ω - ∫ ω', A ω' ∂P
    set b := B ω - ∫ ω', B ω' ∂P
    set c := C ω - ∫ ω', C ω' ∂P
    set d := D ω - ∫ ω', D ω' ∂P
    have hlin : 2⁻¹ * (A ω + B ω - C ω - D ω) -
        2⁻¹ * ((∫ ω', A ω' ∂P) + (∫ ω', B ω' ∂P) - (∫ ω', C ω' ∂P) - (∫ ω', D ω' ∂P)) =
        2⁻¹ * (a + b - c - d) := by
      dsimp only [a, b, c, d]
      ring
    rw [hlin]
    linarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a + d),
      sq_nonneg (b + c), sq_nonneg (b + d), sq_nonneg (c - d)]
  have hA2 : Integrable (fun ω ↦ (A ω - ∫ ω', A ω' ∂P) ^ 2) P :=
    (hA.sub (memLp_const _)).integrable_sq
  have hB2 : Integrable (fun ω ↦ (B ω - ∫ ω', B ω' ∂P) ^ 2) P :=
    (hB.sub (memLp_const _)).integrable_sq
  have hC2 : Integrable (fun ω ↦ (C ω - ∫ ω', C ω' ∂P) ^ 2) P :=
    (hC.sub (memLp_const _)).integrable_sq
  have hD2 : Integrable (fun ω ↦ (D ω - ∫ ω', D ω' ∂P) ^ 2) P :=
    (hD.sub (memLp_const _)).integrable_sq
  have hAB2 : Integrable (fun ω ↦
      (A ω - ∫ ω', A ω' ∂P) ^ 2 + (B ω - ∫ ω', B ω' ∂P) ^ 2) P := hA2.add hB2
  have hABC2 : Integrable (fun ω ↦
      (A ω - ∫ ω', A ω' ∂P) ^ 2 + (B ω - ∫ ω', B ω' ∂P) ^ 2 +
        (C ω - ∫ ω', C ω' ∂P) ^ 2) P := hAB2.add hC2
  have hsum_int :
      ∫ ω, ((A ω - ∫ ω', A ω' ∂P) ^ 2 + (B ω - ∫ ω', B ω' ∂P) ^ 2 +
        (C ω - ∫ ω', C ω' ∂P) ^ 2 + (D ω - ∫ ω', D ω' ∂P) ^ 2) ∂P =
        (∫ ω, (A ω - ∫ ω', A ω' ∂P) ^ 2 ∂P) +
          (∫ ω, (B ω - ∫ ω', B ω' ∂P) ^ 2 ∂P) +
          (∫ ω, (C ω - ∫ ω', C ω' ∂P) ^ 2 ∂P) +
          (∫ ω, (D ω - ∫ ω', D ω' ∂P) ^ 2 ∂P) := by
    rw [integral_add hABC2 hD2, integral_add hAB2 hC2, integral_add hA2 hB2]
  rw [← hsum_int]
  exact integral_mono (hABCD.sub (memLp_const _)).integrable_sq (hABC2.add hD2) hpt

private def prefixIndexEquiv (a dx b dy : ℕ) :
    Fin (a * dx + b * dy) ≃ (Fin a × Fin dx) ⊕ (Fin b × Fin dy) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

private noncomputable def projPrefixVec {m dx dy : ℕ} (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin dx)) (y : Fin m → EuclideanSpace ℝ (Fin dy)) :
    EuclideanSpace ℝ (Fin (a * dx + b * dy)) :=
  WithLp.toLp 2 fun u ↦ packJointTraj x y
    (Sum.map (Prod.map (Fin.castLE ha) id) (Prod.map (Fin.castLE hb) id)
      (prefixIndexEquiv a dx b dy u))

private lemma det_prefixCovSubmatrix_sampleJointCovMatrix_eq {N m dx dy : ℕ}
    (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin dx))
    (y : Fin N → Fin m → EuclideanSpace ℝ (Fin dy)) :
    (prefixCovSubmatrix (sampleJointCovMatrix x y) a b ha hb).det =
      ((N : ℝ)⁻¹ • (TauCeti.Probability.wishartGram
        (fun r ↦ projPrefixVec a b ha hb (x r) (y r)) :
          Matrix (Fin (a * dx + b * dy)) (Fin (a * dx + b * dy)) ℝ)).det := by
  rw [← Matrix.det_submatrix_equiv_self (prefixIndexEquiv a dx b dy)]
  congr 1
  ext u v
  simp [Matrix.submatrix_apply, prefixCovSubmatrix_apply, sampleJointCovMatrix_apply,
    Matrix.smul_apply, TauCeti.Probability.coe_wishartGram, Matrix.sum_apply,
    Matrix.vecMulVec_apply, projPrefixVec, smul_eq_mul]

private def projMatrix {m dx dy : ℕ} (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
    Matrix (Fin (a * dx + b * dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ :=
  Matrix.of fun u v ↦
    if Sum.map (Prod.map (Fin.castLE ha) id) (Prod.map (Fin.castLE hb) id)
        (prefixIndexEquiv a dx b dy u) = v then 1 else 0

private lemma projMatrix_mul_K_mul_transpose {m dx dy : ℕ} (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ) :
    projMatrix a b ha hb * K * (projMatrix a b ha hb).transpose =
      (prefixCovSubmatrix K a b ha hb).submatrix
        (prefixIndexEquiv a dx b dy) (prefixIndexEquiv a dx b dy) := by
  ext u v
  simp [Matrix.mul_apply, projMatrix, prefixCovSubmatrix_apply]

private lemma hasLaw_projPrefixVec
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m dx dy : ℕ} (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    {x : Ω → Fin m → EuclideanSpace ℝ (Fin dx)}
    {y : Ω → Fin m → EuclideanSpace ℝ (Fin dy)}
    (hLaw : HasLaw (fun ω ↦ packJointTraj (x ω) (y ω)) (multivariateGaussian 0 K) P) :
    HasLaw (fun ω ↦ projPrefixVec a b ha hb (x ω) (y ω))
      (multivariateGaussian 0 ((prefixCovSubmatrix K a b ha hb).submatrix
        (prefixIndexEquiv a dx b dy) (prefixIndexEquiv a dx b dy))) P := by
  let L := projMatrix (dx := dx) (dy := dy) a b ha hb
  have hcomp : (fun ω ↦ projPrefixVec a b ha hb (x ω) (y ω)) =
      (fun z ↦ L.toEuclideanLin z) ∘ fun ω ↦ packJointTraj (x ω) (y ω) := by
    ext ω u
    simp [L, projMatrix, projPrefixVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
  have hmeas : Measurable (fun z : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ↦
      L.toEuclideanLin z) :=
    L.toEuclideanLin.toContinuousLinearMap.measurable
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy))) hK.posSemidef L 0
  simp only [map_zero, add_zero] at hmap
  rw [projMatrix_mul_K_mul_transpose] at hmap
  rw [hcomp, ← hmap]
  exact (⟨hmeas.aemeasurable, rfl⟩ : HasLaw _ _ (multivariateGaussian 0 K)).fun_comp hLaw

private lemma log_det_submatrix_bias_and_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N m dx dy : ℕ} (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m)
    (hN : a * dx + b * dy + 3 ≤ N)
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    {X : Fin N → Ω → Fin m → EuclideanSpace ℝ (Fin dx)}
    {Y : Fin N → Ω → Fin m → EuclideanSpace ℝ (Fin dy)}
    (hLaw : ∀ r, HasLaw (fun ω ↦ packJointTraj (X r ω) (Y r ω)) (multivariateGaussian 0 K) P)
    (hindep : iIndepFun (fun r ω ↦ packJointTraj (X r ω) (Y r ω)) P) :
    let p := a * dx + b * dy
    let f : Ω → ℝ := fun ω ↦
      Real.log (prefixCovSubmatrix (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω))
        a b ha hb).det
    MemLp f 2 P ∧
      |(∫ ω, f ω ∂P) - Real.log (prefixCovSubmatrix K a b ha hb).det| ≤
        2 * (p : ℝ) / ((N : ℝ) - p + 1) +
          (p : ℝ) * Real.log ((N : ℝ) / ((N : ℝ) - p + 1)) ∧
      Var[f; P] ≤ 2 * (p : ℝ) / ((N : ℝ) - p - 1) := by
  dsimp only
  set p := a * dx + b * dy
  set CovSub := (prefixCovSubmatrix K a b ha hb).submatrix
    (prefixIndexEquiv a dx b dy) (prefixIndexEquiv a dx b dy)
  have hCovSub : CovSub.PosDef := by
    rw [show CovSub = (prefixCovSubmatrix K a b ha hb).submatrix
      (prefixIndexEquiv a dx b dy) (prefixIndexEquiv a dx b dy) from rfl,
      prefixCovSubmatrix_def K a b ha hb]
    exact (hK.submatrix (Sum.map_injective.mpr
      ⟨(Fin.castLE_injective ha).prodMap Function.injective_id,
        (Fin.castLE_injective hb).prodMap Function.injective_id⟩)).submatrix
      (prefixIndexEquiv a dx b dy).injective
  have hCovDet : CovSub.det = (prefixCovSubmatrix K a b ha hb).det :=
    Matrix.det_submatrix_equiv_self (prefixIndexEquiv a dx b dy) _
  let Z : Fin N → Ω → EuclideanSpace ℝ (Fin p) :=
    fun r ω ↦ projPrefixVec a b ha hb (X r ω) (Y r ω)
  have hZ_law : ∀ r, HasLaw (Z r) (multivariateGaussian 0 CovSub) P :=
    fun r ↦ hasLaw_projPrefixVec a b ha hb hK (hLaw r)
  have hZ_indep : iIndepFun Z P := by
    let projMap : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) →
        EuclideanSpace ℝ (Fin p) :=
      fun z ↦ WithLp.toLp 2 fun u ↦ z
        (Sum.map (Prod.map (Fin.castLE ha) id) (Prod.map (Fin.castLE hb) id)
          (prefixIndexEquiv a dx b dy u))
    have hproj_meas : Measurable projMap :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun u ↦ (PiLp.continuous_apply _ _ _).measurable)
    exact hindep.comp (fun _ ↦ projMap) (fun _ ↦ hproj_meas)
  have hpN : p ≤ N := by omega
  have hWish := TauCeti.Probability.hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
    hCovSub hpN hZ_law hZ_indep
  have hpos_W : ∀ᵐ ω ∂P, 0 < ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
      Matrix (Fin p) (Fin p) ℝ)).det := by
    have hpd := (hWish.ae_iff
      (measurableSet_setOfPred.mp (TauCeti.measurableSet_posDefMatrix p))).mpr
        (TauCeti.Probability.ae_posDef_nonsingularWishartMeasure (N : ℝ) CovSub)
    filter_upwards [hpd] with ω hω
    exact hω.det_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 3 ≤ N := by omega
    positivity
  have hae_eq : (fun ω ↦ Real.log (prefixCovSubmatrix
      (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) a b ha hb).det) =ᵐ[P]
      fun ω ↦ -(p : ℝ) * Real.log (N : ℝ) +
        Real.log ((TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
          Matrix (Fin p) (Fin p) ℝ)).det := by
    filter_upwards [hpos_W] with ω hω
    rw [det_prefixCovSubmatrix_sampleJointCovMatrix_eq a b ha hb,
      Matrix.det_smul, Fintype.card_fin,
      Real.log_mul (pow_pos (inv_pos.mpr hN_pos) p).ne' hω.ne',
      Real.log_pow, Real.log_inv]
    ring
  have hMem : MemLp (fun ω ↦ Real.log (prefixCovSubmatrix
      (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) a b ha hb).det) 2 P := by
    rw [memLp_congr_ae hae_eq]
    exact (memLp_const _).add (memLp_log_det_wishart hN hCovSub hZ_law hZ_indep)
  obtain ⟨hb1, hb2⟩ := sampleCov_log_det_bias_and_variance_le hN hCovSub hZ_law hZ_indep
  have hdet_fun : (fun ω ↦ Real.log (prefixCovSubmatrix
      (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) a b ha hb).det) =
      fun ω ↦ Real.log (((N : ℝ)⁻¹ • (TauCeti.Probability.wishartGram (fun r ↦ Z r ω) :
        Matrix (Fin p) (Fin p) ℝ)).det) := by
    ext ω
    rw [det_prefixCovSubmatrix_sampleJointCovMatrix_eq a b ha hb]
  rw [← hCovDet]
  refine ⟨hMem, ?_, ?_⟩
  · rwa [← hdet_fun] at hb1
  · rwa [← hdet_fun] at hb2

private lemma ae_posDef_sampleJointCovMatrix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N m dx dy : ℕ} (hN : m * dx + m * dy ≤ N)
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    {X : Fin N → Ω → Fin m → EuclideanSpace ℝ (Fin dx)}
    {Y : Fin N → Ω → Fin m → EuclideanSpace ℝ (Fin dy)}
    (hLaw : ∀ r, HasLaw (fun ω ↦ packJointTraj (X r ω) (Y r ω)) (multivariateGaussian 0 K) P)
    (hindep : iIndepFun (fun r ω ↦ packJointTraj (X r ω) (Y r ω)) P) :
    ∀ᵐ ω ∂P, (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)).PosDef := by
  have hZ_full_law : ∀ r, HasLaw (fun ω ↦ projPrefixVec m m le_rfl le_rfl (X r ω) (Y r ω))
      (multivariateGaussian 0 ((prefixCovSubmatrix K m m le_rfl le_rfl).submatrix
        (prefixIndexEquiv m dx m dy) (prefixIndexEquiv m dx m dy))) P :=
    fun r ↦ hasLaw_projPrefixVec m m le_rfl le_rfl hK (hLaw r)
  have hZ_full_indep : iIndepFun
      (fun r ω ↦ projPrefixVec m m le_rfl le_rfl (X r ω) (Y r ω)) P := by
    let projMap : EuclideanSpace ℝ ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) →
        EuclideanSpace ℝ (Fin (m * dx + m * dy)) :=
      fun z ↦ WithLp.toLp 2 fun u ↦ z
        (Sum.map (Prod.map (Fin.castLE le_rfl) id) (Prod.map (Fin.castLE le_rfl) id)
          (prefixIndexEquiv m dx m dy u))
    have hproj_meas : Measurable projMap :=
      (PiLp.continuous_toLp 2 _).measurable.comp
        (Measurable.of_eval fun u ↦ (PiLp.continuous_apply _ _ _).measurable)
    exact hindep.comp (fun _ ↦ projMap) (fun _ ↦ hproj_meas)
  have hCov_full : ((prefixCovSubmatrix K m m le_rfl le_rfl).submatrix
      (prefixIndexEquiv m dx m dy) (prefixIndexEquiv m dx m dy)).PosDef := by
    rw [prefixCovSubmatrix_def K m m le_rfl le_rfl]
    exact (hK.submatrix (Sum.map_injective.mpr
      ⟨(Fin.castLE_injective le_rfl).prodMap Function.injective_id,
       (Fin.castLE_injective le_rfl).prodMap Function.injective_id⟩)).submatrix
        (prefixIndexEquiv m dx m dy).injective
  have hWish_full := TauCeti.Probability.hasLaw_wishartGram_gaussian_nonsingularWishartMeasure
    hCov_full hN hZ_full_law hZ_full_indep
  have hpd_gram := (hWish_full.ae_iff
    (measurableSet_setOfPred.mp (TauCeti.measurableSet_posDefMatrix (m * dx + m * dy)))).mpr
      (TauCeti.Probability.ae_posDef_nonsingularWishartMeasure (N : ℝ) _)
  by_cases hp0 : m * dx + m * dy = 0
  · refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hemp : IsEmpty ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) := by
      rw [← Fintype.card_eq_zero_iff]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      exact hp0
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩
    ext u
    exact IsEmpty.elim hemp u
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := by omega
      positivity
    filter_upwards [hpd_gram] with ω hω
    have hmat : sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω) =
        ((N : ℝ)⁻¹ • (TauCeti.Probability.wishartGram
          (fun r ↦ projPrefixVec m m le_rfl le_rfl (X r ω) (Y r ω)) :
            Matrix (Fin (m * dx + m * dy)) (Fin (m * dx + m * dy)) ℝ)).submatrix
          (prefixIndexEquiv m dx m dy).symm (prefixIndexEquiv m dx m dy).symm := by
      ext u v
      simp only [sampleJointCovMatrix_apply, Matrix.submatrix_apply, Matrix.smul_apply,
        TauCeti.Probability.coe_wishartGram, Matrix.sum_apply, Matrix.vecMulVec_apply,
        projPrefixVec, smul_eq_mul, Equiv.apply_symm_apply]
      congr 2
      ext r
      rcases u with ⟨t, a⟩ | ⟨s, b⟩ <;> rcases v with ⟨t', a'⟩ | ⟨s', b'⟩ <;> rfl
    rw [hmat]
    refine Matrix.PosDef.submatrix ?_ (prefixIndexEquiv m dx m dy).symm.injective
    rw [Matrix.posDef_iff_dotProduct_mulVec] at hω ⊢
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext u v
      simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, star_trivial]
      exact congrArg ((N : ℝ)⁻¹ * ·) (hω.1.apply u v)
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hN_pos) (hω.2 hx)

private lemma posDef_prefixCovSubmatrix {m dx dy : ℕ}
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef) (r s : ℕ) (hr : r ≤ m := by omega) (hs : s ≤ m := by omega) :
    (prefixCovSubmatrix K r s hr hs).PosDef := by
  rw [prefixCovSubmatrix_def K r s hr hs]
  exact hK.submatrix (Sum.map_injective.mpr
    ⟨(Fin.castLE_injective hr).prodMap Function.injective_id,
     (Fin.castLE_injective hs).prodMap Function.injective_id⟩)

private lemma gaussianInfoMatEstimator_ae_eq_comb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N m dx dy : ℕ} (hN : m * dx + m * dy ≤ N)
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    {X : Fin N → Ω → Fin m → EuclideanSpace ℝ (Fin dx)}
    {Y : Fin N → Ω → Fin m → EuclideanSpace ℝ (Fin dy)}
    (hLaw : ∀ r, HasLaw (fun ω ↦ packJointTraj (X r ω) (Y r ω)) (multivariateGaussian 0 K) P)
    (hindep : iIndepFun (fun r ω ↦ packJointTraj (X r ω) (Y r ω)) P)
    (i j : Fin m) :
    (fun ω ↦ gaussianInfoMatEstimator (fun r ↦ X r ω) (fun r ↦ Y r ω) i j) =ᵐ[P]
      fun ω ↦ 2⁻¹ *
        (Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) (i.1 + 1) j.1).det +
         Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) i.1 (j.1 + 1)).det -
         Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) i.1 j.1).det -
         Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) (i.1 + 1) (j.1 + 1)).det) := by
  filter_upwards [ae_posDef_sampleJointCovMatrix hN hK hLaw hindep] with ω hS
  have h1 := (posDef_prefixCovSubmatrix hS (i.1 + 1) j.1).det_pos
  have h2 := (posDef_prefixCovSubmatrix hS i.1 (j.1 + 1)).det_pos
  have h3 := (posDef_prefixCovSubmatrix hS i.1 j.1).det_pos
  have h4 := (posDef_prefixCovSubmatrix hS (i.1 + 1) (j.1 + 1)).det_pos
  rw [gaussianInfoMatEstimator_apply, gaussianInfoMatEntry_def,
    Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 h4).ne',
    Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h4.ne']
  ring

private lemma gaussianInfoMatEntry_eq_comb
    {m dx dy : ℕ}
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef) (i j : Fin m) :
    gaussianInfoMatEntry K i j =
      2⁻¹ *
        (Real.log (prefixCovSubmatrix K (i.1 + 1) j.1).det +
         Real.log (prefixCovSubmatrix K i.1 (j.1 + 1)).det -
         Real.log (prefixCovSubmatrix K i.1 j.1).det -
         Real.log (prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).det) := by
  have h1 := (posDef_prefixCovSubmatrix hK (i.1 + 1) j.1).det_pos
  have h2 := (posDef_prefixCovSubmatrix hK i.1 (j.1 + 1)).det_pos
  have h3 := (posDef_prefixCovSubmatrix hK i.1 j.1).det_pos
  have h4 := (posDef_prefixCovSubmatrix hK (i.1 + 1) (j.1 + 1)).det_pos
  rw [gaussianInfoMatEntry_def,
    Real.log_div (mul_pos h1 h2).ne' (mul_pos h3 h4).ne',
    Real.log_mul h1.ne' h2.ne', Real.log_mul h3.ne' h4.ne']
  ring

/-- **Finite-sample variance bound for the Gaussian InfoMat estimator (Proposition 4,
`ISIT.tex:352-360` and Appendix A.3 `ISIT.tex:714-739`)**:
for $N \ge 2 d m + 3$ i.i.d. centered Gaussian trajectories in $\mathbb{R}^{d_x} \times
\mathbb{R}^{d_y}$ with $d = \max(d_x, d_y)$ and positive-definite joint covariance $K$,
$$\mathrm{Var}[\hat{\mathrm{I}}_{G,i,j}] \le \frac{16 d m}{N - 2 d m - 1}.$$ -/
theorem variance_gaussianInfoMatEstimator_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N m dx dy : ℕ} (hN : 2 * max dx dy * m + 3 ≤ N)
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    {X : Fin N → Ω → Fin m → EuclideanSpace ℝ (Fin dx)}
    {Y : Fin N → Ω → Fin m → EuclideanSpace ℝ (Fin dy)}
    (hLaw : ∀ r, HasLaw (fun ω ↦ packJointTraj (X r ω) (Y r ω)) (multivariateGaussian 0 K) P)
    (hindep : iIndepFun (fun r ω ↦ packJointTraj (X r ω) (Y r ω)) P)
    (i j : Fin m) :
    Var[fun ω ↦ gaussianInfoMatEstimator (fun r ↦ X r ω) (fun r ↦ Y r ω) i j; P] ≤
      16 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m - 1) := by
  have hdim_le : ∀ (a b : ℕ), a ≤ m → b ≤ m → a * dx + b * dy ≤ 2 * max dx dy * m := by
    intro a b ha hb
    have hdx : dx ≤ max dx dy := le_max_left dx dy
    have hdy : dy ≤ max dx dy := le_max_right dx dy
    calc a * dx + b * dy
        ≤ m * max dx dy + m * max dx dy :=
          Nat.add_le_add (Nat.mul_le_mul ha hdx) (Nat.mul_le_mul hb hdy)
      _ = 2 * max dx dy * m := by ring
  have hN0 : m * dx + m * dy ≤ N := by
    have := hdim_le m m le_rfl le_rfl
    omega
  have h1 := log_det_submatrix_bias_and_variance (i.1 + 1) j.1 (by omega) (by omega)
    (by have := hdim_le (i.1 + 1) j.1 (by omega) (by omega); omega) hK hLaw hindep
  have h2 := log_det_submatrix_bias_and_variance i.1 (j.1 + 1) (by omega) (by omega)
    (by have := hdim_le i.1 (j.1 + 1) (by omega) (by omega); omega) hK hLaw hindep
  have h3 := log_det_submatrix_bias_and_variance i.1 j.1 (by omega) (by omega)
    (by have := hdim_le i.1 j.1 (by omega) (by omega); omega) hK hLaw hindep
  have h4 := log_det_submatrix_bias_and_variance (i.1 + 1) (j.1 + 1) (by omega) (by omega)
    (by have := hdim_le (i.1 + 1) (j.1 + 1) (by omega) (by omega); omega) hK hLaw hindep
  dsimp only at h1 h2 h3 h4
  have hterm_bound : ∀ {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m),
      2 * ((a * dx + b * dy : ℕ) : ℝ) / ((N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) - 1) ≤
        4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m - 1) := by
    intro a b ha hb
    have hp_le : ((a * dx + b * dy : ℕ) : ℝ) ≤ 2 * (max dx dy : ℝ) * m := by
      exact_mod_cast hdim_le a b ha hb
    have hN_cast : 2 * (max dx dy : ℝ) * m + 3 ≤ (N : ℝ) := by exact_mod_cast hN
    have hden_pos : 0 < (N : ℝ) - 2 * (max dx dy : ℝ) * m - 1 := by linarith
    have hden_le : (N : ℝ) - 2 * (max dx dy : ℝ) * m - 1 ≤
        (N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) - 1 := by linarith
    have hnum_le : 2 * ((a * dx + b * dy : ℕ) : ℝ) ≤ 4 * ((max dx dy : ℝ) * m) := by linarith
    calc 2 * ((a * dx + b * dy : ℕ) : ℝ) / ((N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) - 1)
        ≤ (4 * ((max dx dy : ℝ) * m)) / ((N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) - 1) :=
          div_le_div_of_nonneg_right hnum_le (by linarith)
      _ ≤ 4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m - 1) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  rw [variance_congr (gaussianInfoMatEstimator_ae_eq_comb hN0 hK hLaw hindep i j)]
  calc Var[fun ω ↦ 2⁻¹ *
        (Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) (i.1 + 1) j.1).det +
         Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) i.1 (j.1 + 1)).det -
         Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) i.1 j.1).det -
         Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω))
            (i.1 + 1) (j.1 + 1)).det); P]
      ≤ Var[fun ω ↦ Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) (i.1 + 1) j.1).det; P] +
        Var[fun ω ↦ Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) i.1 (j.1 + 1)).det; P] +
        Var[fun ω ↦ Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) i.1 j.1).det; P] +
        Var[fun ω ↦ Real.log (prefixCovSubmatrix
            (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω))
            (i.1 + 1) (j.1 + 1)).det; P] :=
        variance_linear_comb_four_le h1.1 h2.1 h3.1 h4.1
    _ ≤ 4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m - 1) +
        4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m - 1) +
        4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m - 1) +
        4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m - 1) := by
        refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
        · exact h1.2.2.trans (hterm_bound (by omega) (by omega))
        · exact h2.2.2.trans (hterm_bound (by omega) (by omega))
        · exact h3.2.2.trans (hterm_bound (by omega) (by omega))
        · exact h4.2.2.trans (hterm_bound (by omega) (by omega))
    _ = 16 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m - 1) := by ring

/-- **Finite-sample bias bound for the Gaussian InfoMat estimator (Proposition 4,
`ISIT.tex:352-360` and Appendix A.3 `ISIT.tex:714-739`)**:
for $N \ge 2 d m + 3$ i.i.d. centered Gaussian trajectories in $\mathbb{R}^{d_x} \times
\mathbb{R}^{d_y}$ with $d = \max(d_x, d_y)$ and positive-definite joint covariance $K$,
$$|\mathbb{E}[\hat{\mathrm{I}}_{G,i,j}] - \mathrm{I}_{G,i,j}| \le
\frac{8 d m}{N - 2 d m + 1} + 4 d m \log\!\left(\frac{N}{N - 2 d m + 1}\right).$$ -/
theorem abs_expectation_gaussianInfoMatEstimator_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N m dx dy : ℕ} (hN : 2 * max dx dy * m + 3 ≤ N)
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    {X : Fin N → Ω → Fin m → EuclideanSpace ℝ (Fin dx)}
    {Y : Fin N → Ω → Fin m → EuclideanSpace ℝ (Fin dy)}
    (hLaw : ∀ r, HasLaw (fun ω ↦ packJointTraj (X r ω) (Y r ω)) (multivariateGaussian 0 K) P)
    (hindep : iIndepFun (fun r ω ↦ packJointTraj (X r ω) (Y r ω)) P)
    (i j : Fin m) :
    |(∫ ω, gaussianInfoMatEstimator (fun r ↦ X r ω) (fun r ↦ Y r ω) i j ∂P) -
      gaussianInfoMatEntry K i j| ≤
      8 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1) +
        4 * ((max dx dy : ℝ) * m) *
          Real.log ((N : ℝ) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1)) := by
  have hdim_le : ∀ (a b : ℕ), a ≤ m → b ≤ m → a * dx + b * dy ≤ 2 * max dx dy * m := by
    intro a b ha hb
    have hdx : dx ≤ max dx dy := le_max_left dx dy
    have hdy : dy ≤ max dx dy := le_max_right dx dy
    calc a * dx + b * dy
        ≤ m * max dx dy + m * max dx dy :=
          Nat.add_le_add (Nat.mul_le_mul ha hdx) (Nat.mul_le_mul hb hdy)
      _ = 2 * max dx dy * m := by ring
  have hN0 : m * dx + m * dy ≤ N := by
    have := hdim_le m m le_rfl le_rfl
    omega
  have h1 := log_det_submatrix_bias_and_variance (i.1 + 1) j.1 (by omega) (by omega)
    (by have := hdim_le (i.1 + 1) j.1 (by omega) (by omega); omega) hK hLaw hindep
  have h2 := log_det_submatrix_bias_and_variance i.1 (j.1 + 1) (by omega) (by omega)
    (by have := hdim_le i.1 (j.1 + 1) (by omega) (by omega); omega) hK hLaw hindep
  have h3 := log_det_submatrix_bias_and_variance i.1 j.1 (by omega) (by omega)
    (by have := hdim_le i.1 j.1 (by omega) (by omega); omega) hK hLaw hindep
  have h4 := log_det_submatrix_bias_and_variance (i.1 + 1) (j.1 + 1) (by omega) (by omega)
    (by have := hdim_le (i.1 + 1) (j.1 + 1) (by omega) (by omega); omega) hK hLaw hindep
  dsimp only at h1 h2 h3 h4
  let f1 : Ω → ℝ := fun ω ↦ Real.log (prefixCovSubmatrix
    (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) (i.1 + 1) j.1).det
  let f2 : Ω → ℝ := fun ω ↦ Real.log (prefixCovSubmatrix
    (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) i.1 (j.1 + 1)).det
  let f3 : Ω → ℝ := fun ω ↦ Real.log (prefixCovSubmatrix
    (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) i.1 j.1).det
  let f4 : Ω → ℝ := fun ω ↦ Real.log (prefixCovSubmatrix
    (sampleJointCovMatrix (fun r ↦ X r ω) (fun r ↦ Y r ω)) (i.1 + 1) (j.1 + 1)).det
  have h1int : Integrable f1 P := MemLp.integrable one_le_two h1.1
  have h2int : Integrable f2 P := MemLp.integrable one_le_two h2.1
  have h3int : Integrable f3 P := MemLp.integrable one_le_two h3.1
  have h4int : Integrable f4 P := MemLp.integrable one_le_two h4.1
  have hterm_bound : ∀ {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m),
      2 * ((a * dx + b * dy : ℕ) : ℝ) / ((N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) + 1) +
        ((a * dx + b * dy : ℕ) : ℝ) *
          Real.log ((N : ℝ) / ((N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) + 1)) ≤
      4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1) +
        2 * ((max dx dy : ℝ) * m) *
          Real.log ((N : ℝ) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1)) := by
    intro a b ha hb
    have hp_le : ((a * dx + b * dy : ℕ) : ℝ) ≤ 2 * (max dx dy : ℝ) * m := by
      exact_mod_cast hdim_le a b ha hb
    have hN_cast : 2 * (max dx dy : ℝ) * m + 3 ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      positivity
    have hden_pos : 0 < (N : ℝ) - 2 * (max dx dy : ℝ) * m + 1 := by linarith
    have hden_le : (N : ℝ) - 2 * (max dx dy : ℝ) * m + 1 ≤
        (N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) + 1 := by linarith
    have hnum_le : ((a * dx + b * dy : ℕ) : ℝ) ≤ 2 * ((max dx dy : ℝ) * m) := by linarith
    refine add_le_add ?_ ?_
    · calc 2 * ((a * dx + b * dy : ℕ) : ℝ) / ((N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) + 1)
          ≤ 4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) + 1) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
        _ ≤ 4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    · by_cases hp0 : a * dx + b * dy = 0
      · simp only [hp0, Nat.cast_zero, zero_mul]
        by_cases hdm0 : max dx dy * m = 0
        · have hdm_cast : (max dx dy : ℝ) * m = 0 := by exact_mod_cast hdm0
          rw [hdm_cast]
          simp
        · have hpos : (1 : ℕ) ≤ max dx dy * m := Nat.one_le_iff_ne_zero.mpr hdm0
          have hdm1 : (1 : ℝ) ≤ (max dx dy : ℝ) * m := by exact_mod_cast hpos
          have hlog_rhs : 0 ≤ Real.log ((N : ℝ) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1)) := by
            refine Real.log_nonneg ?_
            rw [one_le_div hden_pos]
            linarith
          exact mul_nonneg (by positivity) hlog_rhs
      · have hpos : (1 : ℕ) ≤ a * dx + b * dy := Nat.one_le_iff_ne_zero.mpr hp0
        have hp1 : (1 : ℝ) ≤ ((a * dx + b * dy : ℕ) : ℝ) := by exact_mod_cast hpos
        have hlog_nonneg :
            0 ≤ Real.log ((N : ℝ) / ((N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) + 1)) := by
          refine Real.log_nonneg ?_
          rw [one_le_div (by linarith)]
          linarith
        have hlog_le : Real.log ((N : ℝ) / ((N : ℝ) - ((a * dx + b * dy : ℕ) : ℝ) + 1)) ≤
            Real.log ((N : ℝ) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1)) :=
          Real.log_le_log (div_pos hN_pos (by linarith))
            (div_le_div_of_nonneg_left hN_pos.le hden_pos hden_le)
        exact mul_le_mul hnum_le hlog_le hlog_nonneg (by positivity)
  set E1 := ∫ ω, f1 ω ∂P
  set E2 := ∫ ω, f2 ω ∂P
  set E3 := ∫ ω, f3 ω ∂P
  set E4 := ∫ ω, f4 ω ∂P
  have hsub123 : Integrable (fun ω ↦ f1 ω + f2 ω - f3 ω) P := (h1int.add h2int).sub h3int
  have hadd12 : Integrable (fun ω ↦ f1 ω + f2 ω) P := h1int.add h2int
  have hint_comb : ∫ ω, (f1 ω + f2 ω - f3 ω - f4 ω) ∂P = E1 + E2 - E3 - E4 := by
    rw [integral_sub hsub123 h4int, integral_sub hadd12 h3int, integral_add h1int h2int]
  rw [integral_congr_ae (gaussianInfoMatEstimator_ae_eq_comb hN0 hK hLaw hindep i j),
    integral_const_mul, hint_comb, gaussianInfoMatEntry_eq_comb hK i j]
  set L1 := Real.log (prefixCovSubmatrix K (i.1 + 1) j.1).det
  set L2 := Real.log (prefixCovSubmatrix K i.1 (j.1 + 1)).det
  set L3 := Real.log (prefixCovSubmatrix K i.1 j.1).det
  set L4 := Real.log (prefixCovSubmatrix K (i.1 + 1) (j.1 + 1)).det
  have hdiff : 2⁻¹ * (E1 + E2 - E3 - E4) - 2⁻¹ * (L1 + L2 - L3 - L4) =
      2⁻¹ * ((E1 - L1) + (E2 - L2) - (E3 - L3) - (E4 - L4)) := by ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  have htri : |(E1 - L1) + (E2 - L2) - (E3 - L3) - (E4 - L4)| ≤
      |E1 - L1| + |E2 - L2| + |E3 - L3| + |E4 - L4| := by
    calc |(E1 - L1) + (E2 - L2) - (E3 - L3) - (E4 - L4)|
        ≤ |(E1 - L1) + (E2 - L2) - (E3 - L3)| + |E4 - L4| := abs_sub _ _
      _ ≤ (|(E1 - L1) + (E2 - L2)| + |E3 - L3|) + |E4 - L4| := by gcongr; exact abs_sub _ _
      _ ≤ ((|E1 - L1| + |E2 - L2|) + |E3 - L3|) + |E4 - L4| := by gcongr; exact abs_add_le _ _
  have hsum_le : |E1 - L1| + |E2 - L2| + |E3 - L3| + |E4 - L4| ≤
      4 * (4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1) +
        2 * ((max dx dy : ℝ) * m) *
          Real.log ((N : ℝ) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1))) := by
    have b1 := h1.2.1.trans (hterm_bound (by omega) (by omega))
    have b2 := h2.2.1.trans (hterm_bound (by omega) (by omega))
    have b3 := h3.2.1.trans (hterm_bound (by omega) (by omega))
    have b4 := h4.2.1.trans (hterm_bound (by omega) (by omega))
    linarith
  calc 2⁻¹ * |(E1 - L1) + (E2 - L2) - (E3 - L3) - (E4 - L4)|
      ≤ 2⁻¹ * (|E1 - L1| + |E2 - L2| + |E3 - L3| + |E4 - L4|) := by gcongr
    _ ≤ 2⁻¹ * (4 * (4 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1) +
          2 * ((max dx dy : ℝ) * m) *
            Real.log ((N : ℝ) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1)))) := by gcongr
    _ = 8 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1) +
          4 * ((max dx dy : ℝ) * m) *
            Real.log ((N : ℝ) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m + 1)) := by ring

/-- **Asymptotic unbiasedness of the Gaussian InfoMat estimator (Proposition 4,
`ISIT.tex:355-356`)**:
$\lim_{N \to \infty} \mathbb{E}[\hat{\mathrm{I}}_{G,i,j}] = \mathrm{I}_{G,i,j}$. -/
theorem tendsto_expectation_gaussianInfoMatEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m dx dy : ℕ}
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    {X : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin dx)}
    {Y : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin dy)}
    (hLaw : ∀ r : ℕ, HasLaw (fun ω ↦ packJointTraj (X r ω) (Y r ω)) (multivariateGaussian 0 K) P)
    (hindep : iIndepFun (fun r ω ↦ packJointTraj (X r ω) (Y r ω)) P)
    (i j : Fin m) :
    Tendsto
      (fun N : ℕ ↦
        ∫ ω, gaussianInfoMatEstimator (fun r : Fin N ↦ X r.1 ω) (fun r : Fin N ↦ Y r.1 ω) i j ∂P)
      atTop (𝓝 (gaussianInfoMatEntry K i j)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set c : ℝ := 2 * (max dx dy : ℝ) * m
  let B : ℕ → ℝ := fun N ↦
    8 * ((max dx dy : ℝ) * m) / ((N : ℝ) - c + 1) +
      4 * ((max dx dy : ℝ) * m) * Real.log ((N : ℝ) / ((N : ℝ) - c + 1))
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have hden_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ) - c + 1) atTop atTop := by
      have heq : (fun N : ℕ ↦ (N : ℝ) - c + 1) = fun N : ℕ ↦ (N : ℝ) + (1 - c) := by
        ext N; ring
      rw [heq]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hterm1 : Tendsto (fun N : ℕ ↦ 8 * ((max dx dy : ℝ) * m) / ((N : ℝ) - c + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_atTop
    have hratio : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - c + 1)) atTop (𝓝 1) := by
      have hev : (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) - c + 1)) =ᶠ[atTop]
          fun N : ℕ ↦ (1 - (c - 1) / (N : ℝ))⁻¹ := by
        filter_upwards [eventually_gt_atTop (Nat.ceil |c| + 2)] with N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by
          have : 0 < N := by omega
          positivity
        have h1 : 1 - (c - 1) / (N : ℝ) = ((N : ℝ) - c + 1) / (N : ℝ) := by
          rw [one_sub_div hN_pos.ne']
          ring
        rw [h1, inv_div]
      rw [tendsto_congr' hev]
      have hsub : Tendsto (fun N : ℕ ↦ 1 - (c - 1) / (N : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa using hsub.inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have hlog : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) / ((N : ℝ) - c + 1)))
        atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at hlog
    simpa [B] using hterm1.add (tendsto_const_nhds.mul hlog)
  refine squeeze_zero_norm' ?_ hB_tendsto
  filter_upwards [eventually_ge_atTop (2 * max dx dy * m + 3)] with N hN
  simp only [Real.norm_eq_abs, abs_abs]
  exact abs_expectation_gaussianInfoMatEstimator_sub_le hN hK
    (fun r ↦ hLaw r.1) (hindep.precomp Fin.val_injective) i j

/-- **Asymptotic variance decay in number of blocks $N$ (Proposition 4, `ISIT.tex:355-356`)**:
for fixed $(m, d_x, d_y)$,
$$\mathrm{Var}[\hat{\mathrm{I}}_{G,i,j}] = O(1 / N) \quad \text{as } N \to \infty.$$ -/
theorem isBigO_variance_gaussianInfoMatEstimator
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m dx dy : ℕ}
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    {X : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin dx)}
    {Y : ℕ → Ω → Fin m → EuclideanSpace ℝ (Fin dy)}
    (hLaw : ∀ r : ℕ, HasLaw (fun ω ↦ packJointTraj (X r ω) (Y r ω)) (multivariateGaussian 0 K) P)
    (hindep : iIndepFun (fun r ω ↦ packJointTraj (X r ω) (Y r ω)) P)
    (i j : Fin m) :
    (fun N : ℕ ↦
      Var[fun ω ↦
        gaussianInfoMatEstimator (fun r : Fin N ↦ X r.1 ω) (fun r : Fin N ↦ Y r.1 ω) i j; P])
      =O[atTop] fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨32 * ((max dx dy : ℝ) * m), ?_⟩
  filter_upwards [eventually_ge_atTop (4 * max dx dy * m + 4)] with N hN
  have hN1 : 2 * max dx dy * m + 3 ≤ N := by
    have h4eq : 4 * max dx dy * m = 2 * (2 * max dx dy * m) := by ring
    omega
  have hvar := variance_gaussianInfoMatEstimator_le hN1 hK
    (fun r ↦ hLaw r.1) (hindep.precomp Fin.val_injective) i j
  rw [Real.norm_of_nonneg (variance_nonneg _ _),
    Real.norm_of_nonneg (by positivity)]
  have hd : (0 : ℝ) ≤ (max dx dy : ℝ) * m := by positivity
  have hN_cast : 4 * (max dx dy : ℝ) * m + 4 ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hhalf : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * (max dx dy : ℝ) * m - 1 := by linarith
  calc Var[fun ω ↦
        gaussianInfoMatEstimator (fun r : Fin N ↦ X r.1 ω) (fun r : Fin N ↦ Y r.1 ω) i j; P]
      ≤ 16 * ((max dx dy : ℝ) * m) / ((N : ℝ) - 2 * (max dx dy : ℝ) * m - 1) := hvar
    _ ≤ 16 * ((max dx dy : ℝ) * m) / ((N : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hN_pos (by norm_num)) hhalf
    _ = 32 * ((max dx dy : ℝ) * m) * ((1 : ℝ) / (N : ℝ)) := by ring

/-- **Single-stream variance decay in sequence length $n$ (Proposition 4, `ISIT.tex:355-356`)**:
when a length-$n$ stream is partitioned into $N = \lfloor n / m \rfloor$ i.i.d. length-$m$ blocks
(`gaussianInfoMatEstimatorFromSeq`),
$$\mathrm{Var}[\hat{\mathrm{I}}_{G,i,j}] = O(1 / n) \quad \text{as } n \to \infty.$$ -/
theorem isBigO_variance_gaussianInfoMatEstimatorFromSeq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m dx dy : ℕ} (hm : 0 < m)
    {K : Matrix ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ((Fin m × Fin dx) ⊕ (Fin m × Fin dy)) ℝ}
    (hK : K.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin dx)}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin dy)}
    (hBlockLaw : ∀ r : ℕ,
      HasLaw (fun ω ↦ packJointTraj (fun t : Fin m ↦ X (r * m + t.1) ω)
        (fun t : Fin m ↦ Y (r * m + t.1) ω)) (multivariateGaussian 0 K) P)
    (hBlockIndep : iIndepFun
      (fun (r : ℕ) ω ↦ packJointTraj (fun t : Fin m ↦ X (r * m + t.1) ω)
        (fun t : Fin m ↦ Y (r * m + t.1) ω)) P)
    (i j : Fin m) :
    (fun n : ℕ ↦
      Var[fun ω ↦ gaussianInfoMatEstimatorFromSeq m
        (fun s : Fin n ↦ X s.1 ω) (fun s : Fin n ↦ Y s.1 ω) i j; P]) =O[atTop]
      fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨64 * ((max dx dy : ℝ) * (m : ℝ) ^ 2), ?_⟩
  filter_upwards [eventually_ge_atTop (m * (4 * max dx dy * m + 5))] with n hn
  have hdiv : 4 * max dx dy * m + 5 ≤ n / m := by
    exact (Nat.le_div_iff_mul_le hm).mpr (by linarith [Nat.mul_comm m (4 * max dx dy * m + 5)])
  have hN1 : 2 * max dx dy * m + 3 ≤ n / m := by
    have h4eq : 4 * max dx dy * m = 2 * (2 * max dx dy * m) := by ring
    omega
  have hvar := variance_gaussianInfoMatEstimator_le hN1 hK
    (fun r : Fin (n / m) ↦ hBlockLaw r.1) (hBlockIndep.precomp Fin.val_injective) i j
  rw [Real.norm_of_nonneg (variance_nonneg _ _),
    Real.norm_of_nonneg (by positivity)]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiv_ge4 : 4 ≤ n / m := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by
      have hmul := Nat.div_mul_le_self n m
      nlinarith
    positivity
  have hd : (0 : ℝ) ≤ (max dx dy : ℝ) * m := by positivity
  have hdiv_cast : 4 * (max dx dy : ℝ) * m + 5 ≤ ((n / m : ℕ) : ℝ) := by exact_mod_cast hdiv
  have hdiv_ge : (n : ℝ) / (4 * (m : ℝ)) ≤ ((n / m : ℕ) : ℝ) - 2 * (max dx dy : ℝ) * m - 1 := by
    have hmod : (n : ℝ) < ((n / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by
      exact_mod_cast Nat.lt_div_mul_add hm
    have hstep : (n : ℝ) / (4 * (m : ℝ)) ≤ (((n / m : ℕ) : ℝ) + 1) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hseq_eq :
      (fun ω ↦ gaussianInfoMatEstimatorFromSeq m
        (fun s : Fin n ↦ X s.1 ω) (fun s : Fin n ↦ Y s.1 ω) i j) =
      fun ω ↦ gaussianInfoMatEstimator
        (fun r : Fin (n / m) ↦ fun t : Fin m ↦ X (r.1 * m + t.1) ω)
        (fun r : Fin (n / m) ↦ fun t : Fin m ↦ Y (r.1 * m + t.1) ω) i j := by
    ext ω
    rw [gaussianInfoMatEstimatorFromSeq_apply]
    congr 1 <;> ext r t <;> simp
  rw [hseq_eq]
  calc Var[fun ω ↦ gaussianInfoMatEstimator
        (fun r : Fin (n / m) ↦ fun t : Fin m ↦ X (r.1 * m + t.1) ω)
        (fun r : Fin (n / m) ↦ fun t : Fin m ↦ Y (r.1 * m + t.1) ω) i j; P]
      ≤ 16 * ((max dx dy : ℝ) * m) / (((n / m : ℕ) : ℝ) - 2 * (max dx dy : ℝ) * m - 1) := hvar
    _ ≤ 16 * ((max dx dy : ℝ) * m) / ((n : ℝ) / (4 * (m : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hn_pos (by positivity)) hdiv_ge
    _ = 64 * ((max dx dy : ℝ) * (m : ℝ) ^ 2) * ((1 : ℝ) / (n : ℝ)) := by
        field_simp [hm_pos.ne', hn_pos.ne']
        ring

end GaussianInfoMatEstimatorGuarantees

end Papers.arxiv_2405_16463
