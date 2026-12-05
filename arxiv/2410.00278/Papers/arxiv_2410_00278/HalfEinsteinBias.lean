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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_00278.ChangeOfVariables
public import Papers.arxiv_2410_00278.GreenKubo

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Einstein Formulas and Bias Analysis of the Half-Einstein Estimator

This module formalizes the Einstein and generalized one-sided Einstein fluctuation formulas, the
exact expectation and nonasymptotic bias bounds of the generalized $K$-replica half-Einstein
estimator $\widehat{\rho}^{\mathrm{HE}}_{K, T}$, the consistency condition $w(0) = 1$ and explicit
$O(T^{-1})$ bias decay rate, and the unbiased lag-covariance weight $w(x) = (1 - x)^{-1}$ for
`arXiv:2410.00278v1` (*Neural network approaches for variance reduction in fluctuation formulas*
by G. A. Pavliotis, R. Spacek, G. Stoltz, and U. Vaes), under standard Lean axioms:

1. **Integrability and expectation of `heEstimator`**:
   Product-measure Tonelli/Fubini integrability of $\widehat{\rho}^{\mathrm{HE}}_{K, T}$ and exact
   expectation identities on both $[0, T]$ and $[0, 1]$ for $f, g \in L^2_0(\mu)$ and
   $w \in C^0([0, 1])$.
2. **Nonasymptotic bias bounds, consistency, and $O(T^{-1})$ rate**:
   Exact decomposition of $\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{K, T}] - \rho(f, g)$ into
   lag-weight and time-truncation contributions, the general nonasymptotic upper bound with
   $|1 - w(u)(1 - u)|$ inside the integral, the outer-modulus form when $w(u)(1 - u) \le 1$ on
   $[0, 1]$, asymptotic unbiasedness when $w(0) = 1$, and explicit $O(T^{-1})$ bias bounds when
   $w$ is Lipschitz at $0$ or $C^1([0, 1])$.
3. **Symmetric and generalized one-sided Einstein formulas**:
   Convergence of $(2T)^{-1}\mathbf{E}[(\int_0^T f(X_t)\,\mathrm{d}t)^2]$ to $\rho(f, f)$ and of
   $T^{-1}\mathbf{E}[\int_0^T \int_0^t f(X_s) g(X_t)\,\mathrm{d}s\,\mathrm{d}t]$ to $\rho(f, g)$.
4. **Unbiased lag-covariance estimator**:
   The weight `unbiasedLagWeight` given by $(1 - x)^{-1}$ on $[0, 1)$ and exact unbiasedness of
   the empirical lag-covariance estimator at fixed lag $u \in [0, T)$.

## Main declarations

* `Papers.«arxiv-2410.00278».integrable_heEstimator`
* `Papers.«arxiv-2410.00278».integral_heEstimator_eq_corr`,
  `Papers.«arxiv-2410.00278».integral_heEstimator_eq`
* `Papers.«arxiv-2410.00278».expect_heEstimator_sub_transportCoeff_eq`
* `Papers.«arxiv-2410.00278».abs_expect_heEstimator_sub_transportCoeff_le`,
  `Papers.«arxiv-2410.00278».abs_expect_heEstimator_sub_transportCoeff_le_of_mul_one_sub_le_one`
* `Papers.«arxiv-2410.00278».tendsto_expect_heEstimator`
* `Papers.«arxiv-2410.00278».abs_expect_heEstimator_sub_transportCoeff_le_inv_mul`,
  `Papers.«arxiv-2410.00278».isBigO_expect_heEstimator_sub_transportCoeff_of_contDiffOn`
* `Papers.«arxiv-2410.00278».tendsto_generalized_einstein_eq_transportCoeff`,
  `Papers.«arxiv-2410.00278».einstein_autocorrelation_eq_integral_corr`,
  `Papers.«arxiv-2410.00278».tendsto_einstein_autocorrelation_eq_transportCoeff`
* `Papers.«arxiv-2410.00278».unbiasedLagWeight`,
  `Papers.«arxiv-2410.00278».integral_weighted_lag_cov_eq`,
  `Papers.«arxiv-2410.00278».integral_unbiasedLagWeight_lag_cov_eq`

## Source correspondence

* `main.tex` (`arXiv:2410.00278v1`), Section 2 (`\label{table:summary_fluctuations}`,
  `\eqref{eq:gen_einstein_gk_equiv}`, `\eqref{eq:gen_einstein_formula}`,
  `\eqref{eq:HE_gen_estimator}`, `\label{prop:bias_gen_standard_HE}`,
  `\eqref{eq:prop_HE_bias_statement}`, `\label{rem:consistency_w}`, `\eqref{eq:gen_HE_bias}`) and
  Appendix C (`\label{appendix:HE_remark}`, unbiased lag-covariance estimator).

## Formalization notes

* In `arXiv:2410.00278v1`, `\eqref{eq:prop_HE_bias_statement}` writes the weight-bias contribution
  with the absolute value outside the integral,
  $T \bigl\lvert \int_0^1 (1 - w(u)(1 - u)) e^{-\lambda T u}\,\mathrm{d}u \bigr\rvert$, which
  requires $1 - w(u)(1 - u)$ not to change sign on $[0, 1]$. For general $w \in C^0([0, 1])$,
  `abs_expect_heEstimator_sub_transportCoeff_le` places $|1 - w(u)(1 - u)|$ inside the integral,
  and `abs_expect_heEstimator_sub_transportCoeff_le_of_mul_one_sub_le_one` recovers the exact
  displayed outer-modulus bound whenever $w(u)(1 - u) \le 1$ on $[0, 1]$ (including every weight
  in `\label{table:weights_num_illustration}`). See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set Asymptotics TauCeti TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Integrability and exact expectation of `heEstimator` -/

section Expectation

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma corr_eq_inner_semigroup (D : StationaryItoDiffusion μ ℱ W P)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (t : ℝ) :
    ∫ ω, f (D.traj 0 ω) * g (D.traj t.toNNReal ω) ∂P =
      ⟪hf.toLp f, D.semigroup t.toNNReal (hg.toLp g)⟫_ℝ := by
  simpa only [tsub_zero] using
    D.integral_traj_mul_eq_inner_semigroup (zero_le : (0 : ℝ≥0) ≤ t.toNNReal) hf hg

private lemma integral_traj_comp_eq (D : StationaryItoDiffusion μ ℱ W P) (t : ℝ≥0)
    {φ : 𝒳 → ℝ} (hφ : AEStronglyMeasurable φ μ) :
    (∫ ω, φ (D.traj t ω) ∂P) = ∫ x, φ x ∂μ :=
  (D.hasLaw_traj t).integral_comp hφ

private lemma continuous_inner_semigroup (D : StationaryItoDiffusion μ ℱ W P)
    (φ ψ : Lp ℝ 2 μ) :
    Continuous (fun t : ℝ ↦ ⟪φ, D.semigroup t.toNNReal ψ⟫_ℝ) := by
  refine continuous_const.inner
    ((D.semigroup.toStronglyContinuousSemigroup.continuous_realOperator_apply ψ).congr fun _ ↦ ?_)
  rw [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]

private lemma toNNReal_sub_of_le {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    t.toNNReal - s.toNNReal = (t - s).toNNReal := by
  have hadd := Real.toNNReal_add hs (sub_nonneg.mpr hst)
  rw [add_sub_cancel] at hadd
  rw [hadd, add_tsub_cancel_left]

private lemma integrable_and_fubini_single_he (D : StationaryItoDiffusion μ ℱ W P)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {T : ℝ} (hT : 0 < T) :
    Integrable
      (fun ω ↦ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)) P ∧
    (∫ ω, (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)) ∂P) =
      ∫ θ in (0 : ℝ)..T,
        w (θ / T) * (T - θ) * ⟪hf.toLp f, D.semigroup θ.toNNReal (hg.toLp g)⟫_ℝ := by
  have := D.isProbabilityMeasure
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  have hclamp : ∀ u : ℝ, clamp u ∈ Icc (0 : ℝ) 1 :=
    fun u ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩
  let w_ext : ℝ → ℝ := fun u ↦ w (clamp u)
  have hw_cont : Continuous w_ext :=
    hw.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hclamp
  have hw_eq : ∀ u ∈ Icc (0 : ℝ) 1, w_ext u = w u := fun u hu ↦ by
    simp [w_ext, clamp, min_eq_right hu.2, max_eq_right hu.1]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hw_bdd : ∀ u : ℝ, |w_ext u| ≤ M := fun u ↦
    (Real.norm_eq_abs _ ▸ hM₀ (clamp u) (hclamp u)).trans (le_max_left M₀ 0)
  let f' : 𝒳 → ℝ := (hf.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.toLp g : 𝒳 → ℝ)
  have hf'_m : Measurable f' := (Lp.stronglyMeasurable _).measurable
  have hg'_m : Measurable g' := (Lp.stronglyMeasurable _).measurable
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  have : Fact (volume (Ioc (0 : ℝ) T) < ⊤) := ⟨by simp [Real.volume_Ioc]⟩
  let ν : Measure (ℝ × ℝ) := μT.prod μT
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS_m : MeasurableSet S := measurableSet_lt measurable_snd measurable_fst
  let G : (ℝ × ℝ) × Ω → ℝ := fun x ↦
    w_ext ((x.1.1 - x.1.2) / T) * f' (D.traj x.1.2.toNNReal x.2) * g' (D.traj x.1.1.toNNReal x.2)
  have hG_m : Measurable G :=
    ((hw_cont.measurable.comp
        (((measurable_fst.comp measurable_fst).sub
          (measurable_snd.comp measurable_fst)).div_const T)).mul
      (hf'_m.comp (D.measurable_uncurry_traj.comp
        ((measurable_real_toNNReal.comp (measurable_snd.comp measurable_fst)).prodMk
          measurable_snd)))).mul
      (hg'_m.comp (D.measurable_uncurry_traj.comp
        ((measurable_real_toNNReal.comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd)))
  let F : (ℝ × ℝ) × Ω → ℝ := (S ×ˢ univ).indicator G
  have hF_m : Measurable F := hG_m.indicator (hS_m.prod MeasurableSet.univ)
  have hF_int : Integrable F (ν.prod P) := by
    refine ⟨hF_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF_m.eNorm.aemeasurable]
    let C : ℝ := M * (∫ x, (f' x) ^ 2 ∂μ + ∫ x, (g' x) ^ 2 ∂μ)
    have hslice (p : ℝ × ℝ) : ∫⁻ ω, ‖F (p, ω)‖ₑ ∂P ≤ ENNReal.ofReal C := by
      have hfP : MemLp (fun ω ↦ f' (D.traj p.2.toNNReal ω)) 2 P :=
        (D.hasLaw_traj p.2.toNNReal).memLp_comp (Lp.memLp _)
      have hgP : MemLp (fun ω ↦ g' (D.traj p.1.toNNReal ω)) 2 P :=
        (D.hasLaw_traj p.1.toNNReal).memLp_comp (Lp.memLp _)
      have hdom : Integrable
          (fun ω ↦ M * ((f' (D.traj p.2.toNNReal ω)) ^ 2 + (g' (D.traj p.1.toNNReal ω)) ^ 2)) P :=
        (hfP.integrable_sq.add hgP.integrable_sq).const_mul M
      calc ∫⁻ ω, ‖F (p, ω)‖ₑ ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal
              (M * ((f' (D.traj p.2.toNNReal ω)) ^ 2 + (g' (D.traj p.1.toNNReal ω)) ^ 2)) ∂P :=
            lintegral_mono fun ω ↦ by
              rw [← ofReal_norm, Real.norm_eq_abs]
              refine ENNReal.ofReal_le_ofReal ((by by_cases hp : p ∈ S <;> simp [F, hp] :
                |F (p, ω)| ≤ |G (p, ω)|).trans ?_)
              dsimp only [G]
              rw [abs_mul, abs_mul, mul_assoc]
              have hab : |f' (D.traj p.2.toNNReal ω)| * |g' (D.traj p.1.toNNReal ω)| ≤
                  (f' (D.traj p.2.toNNReal ω)) ^ 2 + (g' (D.traj p.1.toNNReal ω)) ^ 2 := by
                nlinarith [sq_nonneg (|f' (D.traj p.2.toNNReal ω)| - |g' (D.traj p.1.toNNReal ω)|),
                  sq_abs (f' (D.traj p.2.toNNReal ω)), sq_abs (g' (D.traj p.1.toNNReal ω)),
                  mul_nonneg (abs_nonneg (f' (D.traj p.2.toNNReal ω)))
                    (abs_nonneg (g' (D.traj p.1.toNNReal ω)))]
              exact (mul_le_mul_of_nonneg_right (hw_bdd _) (by positivity)).trans
                (mul_le_mul_of_nonneg_left hab hM0)
        _ = ENNReal.ofReal C := by
            rw [← ofReal_integral_eq_lintegral_ofReal hdom
              (.of_forall fun _ ↦ mul_nonneg hM0 (add_nonneg (sq_nonneg _) (sq_nonneg _))),
              integral_const_mul,
              integral_add (f := fun ω ↦ (f' (D.traj p.2.toNNReal ω)) ^ 2)
                hfP.integrable_sq hgP.integrable_sq,
              integral_traj_comp_eq D p.2.toNNReal (hf'_m.pow_const 2).aestronglyMeasurable,
              integral_traj_comp_eq D p.1.toNNReal (hg'_m.pow_const 2).aestronglyMeasurable]
    exact (lintegral_mono hslice).trans_lt
      ((lintegral_const _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
  have hinter (t : ℝ) (ht : t ∈ Ioc 0 T) : Iio t ∩ Ioc 0 T = Ioo 0 t := by
    ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ht.2⟩⟩
  have hae : (fun ω ↦ ∫ p, F (p, ω) ∂ν) =ᵐ[P]
      fun ω ↦ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        w ((t - s) / T) * f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω) := by
    filter_upwards [hF_int.prod_left_ae, D.ae_ae_traj_eq_of_ae_eq hf.coeFn_toLp,
      D.ae_ae_traj_eq_of_ae_eq hg.coeFn_toLp] with ω hω_int hωf hωg
    rw [integral_prod _ hω_int, intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hωg] with t ht ht_mem
    have hind : (fun s ↦ F ((t, s), ω)) = (Iio t).indicator (fun s ↦ G ((t, s), ω)) := by
      ext s; by_cases hst : s < t <;> simp [F, S, hst]
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hinter t ht_mem, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht_mem.1.le]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hωf] with s hs hs_mem
    rw [uIoc_of_le ht_mem.1.le] at hs_mem
    dsimp only [G, f', g']
    rw [hw_eq _ ⟨div_nonneg (sub_nonneg.mpr hs_mem.2) hT.le,
      (div_le_one hT).mpr (by linarith [hs_mem.1, ht_mem.2])⟩, hs, ht]
  refine ⟨hF_int.integral_prod_right.congr hae, ?_⟩
  rw [← integral_congr_ae hae, (integral_prod_symm F hF_int).symm.trans (integral_prod F hF_int),
    integral_prod _ hF_int.integral_prod_left]
  let φ : ℝ → ℝ := fun θ ↦ w (θ / T) * ⟪hf.toLp f, D.semigroup θ.toNNReal (hg.toLp g)⟫_ℝ
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (hw.comp (continuousOn_id.div_const T) fun (θ : ℝ) (hθ : θ ∈ Icc 0 T) ↦
      ⟨div_nonneg hθ.1 hT.le, (div_le_one hT).mpr hθ.2⟩).mul
      (continuous_inner_semigroup D (hf.toLp f) (hg.toLp g)).continuousOn
  have hiter : (∫ t, (∫ s, (∫ ω, F ((t, s), ω) ∂P) ∂μT) ∂μT) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, φ (t - s) := by
    rw [intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hind : (fun s ↦ ∫ ω, F ((t, s), ω) ∂P) =
        (Iio t).indicator (fun s ↦ ∫ ω, G ((t, s), ω) ∂P) := by
      ext s; by_cases hst : s < t <;> simp [F, S, hst]
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hinter t ht, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1.le] at hs
    have hG_eq : (fun ω ↦ G ((t, s), ω)) =ᵐ[P]
        fun ω ↦ w ((t - s) / T) * (f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)) := by
      filter_upwards [D.ae_eq_traj_of_ae_eq s.toNNReal hf.coeFn_toLp,
        D.ae_eq_traj_of_ae_eq t.toNNReal hg.coeFn_toLp] with ω hωf hωg
      dsimp only [G, f', g']
      rw [hw_eq _ ⟨div_nonneg (sub_nonneg.mpr hs.2) hT.le,
        (div_le_one hT).mpr (by linarith [hs.1, ht.2])⟩, hωf, hωg, mul_assoc]
    rw [integral_congr_ae hG_eq, integral_const_mul,
      D.integral_traj_mul_eq_inner_semigroup (Real.toNNReal_le_toNNReal hs.2) hf hg,
      toNNReal_sub_of_le hs.1 hs.2]
  rw [hiter, integral_triangle_sub_eq hT.le hφ_cont]
  exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [φ]; ring

/-- Integrability of the generalized $K$-replica half-Einstein estimator
$\widehat{\rho}^{\mathrm{HE}}_{K, T}$ for $f, g \in L^2_0(\mu)$, $w \in C^0([0, 1])$, and
$T > 0$. -/
theorem integrable_heEstimator {D : StationaryItoDiffusion μ ℱ W P} {K : ℕ}
    {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 < T) :
    Integrable (heEstimator X w f g T) P_rep := by
  let f' : 𝒳 → ℝ := (hf.memLp.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.memLp.toLp g : 𝒳 → ℝ)
  have hΨ₁ := (integrable_and_fubini_single_he D hw (Lp.memLp (hf.memLp.toLp f))
    (Lp.memLp (hg.memLp.toLp g)) hT).1
  have hrep' := hrep
  rw [isIIDReplicas_def] at hrep'
  obtain ⟨_, π, _, hlaw, hX⟩ := hrep'
  let est' : Ω_rep → ℝ := fun ω ↦ (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      w ((t - s) / T) * f' (X k s.toNNReal ω) * g' (X k t.toNNReal ω)
  have hest' : est' = heEstimator X w f' g' T := by
    ext ω; simp only [est', heEstimator_apply]
  have hint_est' : Integrable est' P_rep := by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun k _ ↦ ?_) (T * (K : ℝ))⁻¹
    have hcomp :
        (fun ω ↦ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          w ((t - s) / T) * f' (X k s.toNNReal ω) * g' (X k t.toNNReal ω)) =
        (fun ω ↦ ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          w ((t - s) / T) * f' (D.traj s.toNNReal ω) * g' (D.traj t.toNNReal ω)) ∘ π k := by
      ext ω; simp only [Function.comp_apply, hX]
    rw [hcomp]
    exact (hlaw k).integrable_comp hΨ₁
  rw [hest'] at hint_est'
  exact hint_est'.congr
    (heEstimator_ae_eq_of_ae_eq hrep w hf.memLp.coeFn_toLp hg.memLp.coeFn_toLp T)

/-- Expectation identity on $[0, T]$ for the generalized half-Einstein estimator:
$\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{K, T}] = T^{-1} \int_0^T w(\theta / T)(T - \theta)
\mathbf{E}[f(X_0) g(X_\theta)]\,\mathrm{d}\theta$. -/
theorem integral_heEstimator_eq_corr {D : StationaryItoDiffusion μ ℱ W P} {K : ℕ} [NeZero K]
    {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 < T) :
    ∫ ω, heEstimator X w f g T ω ∂P_rep =
      T⁻¹ * ∫ θ in (0 : ℝ)..T,
        w (θ / T) * (T - θ) * ∫ ω, f (D.traj 0 ω) * g (D.traj θ.toNNReal ω) ∂P := by
  obtain ⟨hΨ₁, hfub⟩ := integrable_and_fubini_single_he D hw hf.memLp hg.memLp hT
  have hfactor : heEstimator X w f g T = fun ω ↦
      T⁻¹ * ((K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          w ((t - s) / T) * f (X k s.toNNReal ω) * g (X k t.toNNReal ω)) := by
    ext ω; rw [heEstimator_apply, mul_inv_rev, mul_comm (K : ℝ)⁻¹ T⁻¹, mul_assoc]
  rw [hfactor, integral_const_mul, hrep.integral_avg_eq (Ψ := fun Y ω ↦
    ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
      w ((t - s) / T) * f (Y s.toNNReal ω) * g (Y t.toNNReal ω)) hΨ₁
    (fun _ hX _ _ ↦ by simp only [hX]), hfub]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [corr_eq_inner_semigroup D hf.memLp hg.memLp θ]

/-- Expectation identity on $[0, 1]$ for the generalized half-Einstein estimator:
$\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{K, T}] = T \int_0^1 w(u)(1 - u)
\langle f, e^{u T \mathcal{L}} g \rangle_{L^2(\mu)}\,\mathrm{d}u$. -/
theorem integral_heEstimator_eq {D : StationaryItoDiffusion μ ℱ W P} {K : ℕ} [NeZero K]
    {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 < T) :
    ∫ ω, heEstimator X w f g T ω ∂P_rep =
      T * ∫ u in (0 : ℝ)..1,
        w u * (1 - u) * ⟪hf.memLp.toLp f, D.semigroup (u * T).toNNReal (hg.memLp.toLp g)⟫_ℝ := by
  rw [integral_heEstimator_eq_corr hrep hw hf hg hT]
  let φ : ℝ → ℝ := fun u ↦
    w u * (1 - u) * ⟪hf.memLp.toLp f, D.semigroup (u * T).toNNReal (hg.memLp.toLp g)⟫_ℝ
  have hcongr :
      (∫ θ in (0 : ℝ)..T,
        w (θ / T) * (T - θ) * ∫ ω, f (D.traj 0 ω) * g (D.traj θ.toNNReal ω) ∂P) =
      T * ∫ θ in (0 : ℝ)..T, φ (θ / T) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [corr_eq_inner_semigroup D hf.memLp hg.memLp θ]
    dsimp only [φ]
    rw [div_mul_cancel₀ θ hT.ne']
    have hTne := hT.ne'; field_simp [hTne]
  have hdiv := intervalIntegral.integral_comp_div φ hT.ne' (a := 0) (b := T)
  rw [zero_div, div_self hT.ne', smul_eq_mul] at hdiv
  rw [hcongr, hdiv, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]

end Expectation

/-! ### 2. Bias decomposition, nonasymptotic bounds, consistency, and $O(T^{-1})$ rate -/

section BiasAndConsistency

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Exact bias decomposition of the generalized half-Einstein estimator into lag-weight bias on
$[0, 1]$ and time-truncation tail on $(T, +\infty)$. -/
theorem expect_heEstimator_sub_transportCoeff_eq
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 < T) :
    (∫ ω, heEstimator X w f g T ω ∂P_rep) - D.transportCoeff hdec hf hg =
      -(T * ∫ u in (0 : ℝ)..1,
          (1 - w u * (1 - u)) *
            ⟪hf.memLp.toLp f, D.semigroup (u * T).toNNReal (hg.memLp.toLp g)⟫_ℝ) -
        ∫ t in Ioi T, ⟪hf.memLp.toLp f, D.semigroup t.toNNReal (hg.memLp.toLp g)⟫_ℝ := by
  let c : ℝ → ℝ := fun t ↦ ⟪hf.memLp.toLp f, D.semigroup t.toNNReal (hg.memLp.toLp g)⟫_ℝ
  have hc_cont : Continuous c := continuous_inner_semigroup D (hf.memLp.toLp f) (hg.memLp.toLp g)
  have hc_eq (t : ℝ) : ∫ ω, f (D.traj 0 ω) * g (D.traj t.toNNReal ω) ∂P = c t :=
    corr_eq_inner_semigroup D hf.memLp hg.memLp t
  have hc_Ioi : IntegrableOn c (Ioi 0) volume :=
    ((D.integrableOn_corr_Ici hdec hf hg).mono_set Ioi_subset_Ici_self).congr_fun
      (fun t _ ↦ hc_eq t) measurableSet_Ioi
  have hsplit := intervalIntegral.integral_interval_add_Ioi hc_Ioi
    (hc_Ioi.mono_set (Ioi_subset_Ioi hT.le))
  have hgk : D.transportCoeff hdec hf hg = (∫ t in (0 : ℝ)..T, c t) + ∫ t in Ioi T, c t := by
    rw [D.transportCoeff_eq_greenKubo_integral_Ioi hdec hf hg,
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hc_eq t, ← hsplit]
  have hrescale : (∫ t in (0 : ℝ)..T, c t) = T * ∫ u in (0 : ℝ)..1, c (u * T) := by
    have hdiv := intervalIntegral.integral_comp_div (fun u ↦ c (u * T)) hT.ne' (a := 0) (b := T)
    rw [zero_div, div_self hT.ne', smul_eq_mul] at hdiv
    exact (intervalIntegral.integral_congr fun t _ ↦ by
      rw [div_mul_cancel₀ t hT.ne']).symm.trans hdiv
  have hint_c : IntervalIntegrable (fun u ↦ c (u * T)) volume 0 1 :=
    (hc_cont.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hint_w : IntervalIntegrable (fun u ↦ w u * (1 - u) * c (u * T)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((hw.mul (continuousOn_const.sub continuousOn_id)).mul
        (hc_cont.comp (continuous_id.mul continuous_const)).continuousOn).integrableOn_Icc
  rw [integral_heEstimator_eq hrep hw hf hg hT, hgk, hrescale]
  change (T * ∫ u in (0 : ℝ)..1, w u * (1 - u) * c (u * T)) -
      (T * (∫ u in (0 : ℝ)..1, c (u * T)) + ∫ t in Ioi T, c t) =
    -(T * ∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) * c (u * T)) - ∫ t in Ioi T, c t
  have hsub_int : (∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) * c (u * T)) =
      (∫ u in (0 : ℝ)..1, c (u * T)) - ∫ u in (0 : ℝ)..1, w u * (1 - u) * c (u * T) := by
    rw [← intervalIntegral.integral_sub hint_c hint_w]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hsub_int]; ring

/-- Nonasymptotic bias bound for the generalized half-Einstein estimator with $w \in C^0([0, 1])$
and $f, g \in L^2_0(\mu)$:
$|\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{K, T}] - \rho(f, g)| \le
L \lVert f \rVert_{L^2(\mu)} \lVert g \rVert_{L^2(\mu)}
\bigl(T \int_0^1 |1 - w(u)(1 - u)| e^{-\lambda T u}\,\mathrm{d}u +
e^{-\lambda T} / \lambda\bigr)$. -/
theorem abs_expect_heEstimator_sub_transportCoeff_le
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 < T) :
    |(∫ ω, heEstimator X w f g T ω ∂P_rep) - D.transportCoeff hdec hf hg| ≤
      L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ *
        (T * (∫ u in (0 : ℝ)..1, |1 - w u * (1 - u)| * Real.exp (-lam * T * u)) +
          Real.exp (-lam * T) / lam) := by
  let c : ℝ → ℝ := fun t ↦ ⟪hf.memLp.toLp f, D.semigroup t.toNNReal (hg.memLp.toLp g)⟫_ℝ
  let M : ℝ := L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖
  have hc_le : ∀ {t : ℝ}, 0 ≤ t → |c t| ≤ M * Real.exp (-lam * t) := fun {t} ht ↦ by
    have hle := hdec.norm_semigroup_le t.toNNReal hg.toMeanZeroLp
    rw [Real.coe_toNNReal t ht, hg.coe_toMeanZeroLp] at hle
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by dsimp only [M]; ring))
  rw [expect_heEstimator_sub_transportCoeff_eq hdec hrep hw hf hg hT]
  let A : ℝ := T * ∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) * c (u * T)
  let B : ℝ := ∫ t in Ioi T, c t
  change |-A - B| ≤ _
  rw [show -A - B = -(A + B) by ring, abs_neg]
  have hc_cont : Continuous c := continuous_inner_semigroup D (hf.memLp.toLp f) (hg.memLp.toLp g)
  have hint_lhs : IntervalIntegrable (fun u ↦ |(1 - w u * (1 - u)) * c (u * T)|) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (((continuousOn_const.sub (hw.mul (continuousOn_const.sub continuousOn_id))).mul
        (hc_cont.comp (continuous_id.mul continuous_const)).continuousOn).abs).integrableOn_Icc
  have hint_rhs : IntervalIntegrable
      (fun u ↦ |1 - w u * (1 - u)| * (M * Real.exp (-lam * T * u))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (((continuousOn_const.sub (hw.mul (continuousOn_const.sub continuousOn_id))).abs).mul
        (continuous_const.mul
          (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).continuousOn).integrableOn_Icc
  have hA_le :
      |A| ≤ M * (T * ∫ u in (0 : ℝ)..1, |1 - w u * (1 - u)| * Real.exp (-lam * T * u)) := by
    dsimp only [A]
    rw [abs_mul, abs_of_pos hT]
    have hint_mono :
        (∫ u in (0 : ℝ)..1, |(1 - w u * (1 - u)) * c (u * T)|) ≤
          M * ∫ u in (0 : ℝ)..1, |1 - w u * (1 - u)| * Real.exp (-lam * T * u) :=
      (intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun u hu ↦ by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hc_le (mul_nonneg hu.1 hT.le)) (abs_nonneg _)).trans_eq
          (by rw [show -lam * (u * T) = -lam * T * u by ring])).trans_eq
        ((intervalIntegral.integral_congr fun _ _ ↦ by ring).trans
          (intervalIntegral.integral_const_mul _ _))
    exact (mul_le_mul_of_nonneg_left
      ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans hint_mono)
      hT.le).trans_eq (by ring)
  have hneg : -lam < 0 := neg_lt_zero.mpr hdec.lam_pos
  have hB_le : |B| ≤ M * (Real.exp (-lam * T) / lam) := by
    dsimp only [B]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi hneg T).const_mul M)
      ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T < t)
      exact Real.norm_eq_abs _ ▸ hc_le (hT.trans ht).le
    · rw [integral_const_mul, integral_exp_mul_Ioi hneg T]
      have hlam_ne := hdec.lam_pos.ne'; field_simp [hlam_ne]
  exact (abs_add_le A B).trans (by linarith [hA_le, hB_le])

/-- Outer-modulus bias bound when $w(u)(1 - u) \le 1$ on $[0, 1]$:
$|\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{K, T}] - \rho(f, g)| \le
L \lVert f \rVert_{L^2(\mu)} \lVert g \rVert_{L^2(\mu)}
\bigl(T \bigl\lvert \int_0^1 (1 - w(u)(1 - u)) e^{-\lambda T u}\,\mathrm{d}u \bigr\rvert +
e^{-\lambda T} / \lambda\bigr)$. -/
theorem abs_expect_heEstimator_sub_transportCoeff_le_of_mul_one_sub_le_one
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hw_le : ∀ u ∈ Icc (0 : ℝ) 1, w u * (1 - u) ≤ 1)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 < T) :
    |(∫ ω, heEstimator X w f g T ω ∂P_rep) - D.transportCoeff hdec hf hg| ≤
      L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ *
        (T * |∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) * Real.exp (-lam * T * u)| +
          Real.exp (-lam * T) / lam) := by
  refine (abs_expect_heEstimator_sub_transportCoeff_le hdec hrep hw hf hg hT).trans_eq ?_
  have hcongr : (∫ u in (0 : ℝ)..1, |1 - w u * (1 - u)| * Real.exp (-lam * T * u)) =
      ∫ u in (0 : ℝ)..1, (1 - w u * (1 - u)) * Real.exp (-lam * T * u) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le zero_le_one] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr (hw_le u hu))]
  rw [hcongr, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun u hu ↦
    mul_nonneg (sub_nonneg.mpr (hw_le u hu)) (Real.exp_nonneg _))]

/-- Asymptotic unbiasedness of the generalized half-Einstein estimator under the consistency
condition $w(0) = 1$: $\lim_{T \to +\infty} \mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{K, T}] =
\rho(f, g)$. -/
theorem tendsto_expect_heEstimator
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) (hw0 : w 0 = 1)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) :
    Tendsto (fun T : ℝ ↦ ∫ ω, heEstimator X w f g T ω ∂P_rep)
      atTop (𝓝 (D.transportCoeff hdec hf hg)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hw_lim := tendsto_heBias_abs_weight_term hdec.lam_pos hw
  rw [hw0, sub_self, abs_zero, mul_zero] at hw_lim
  have hexp_lim : Tendsto (fun T : ℝ ↦ Real.exp (-lam * T) / lam) atTop (𝓝 0) := by
    have hbot :=
      tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hdec.lam_pos tendsto_id)
    simpa using ((Real.tendsto_exp_atBot.comp hbot).congr fun T ↦ by simp).div_const lam
  have hupper : Tendsto
      (fun T : ℝ ↦ L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ *
        (T * (∫ u in (0 : ℝ)..1, |1 - w u * (1 - u)| * Real.exp (-lam * T * u)) +
          Real.exp (-lam * T) / lam)) atTop (𝓝 0) := by
    simpa using (hw_lim.add hexp_lim).const_mul (L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact Real.norm_eq_abs _ ▸ abs_expect_heEstimator_sub_transportCoeff_le hdec hrep hw hf hg hT

private lemma integral_mul_exp_neg_le_sq_inv {a : ℝ} (ha : 0 < a) :
    (∫ u in (0 : ℝ)..1, u * Real.exp (-a * u)) ≤ (a ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun u ↦ -(a⁻¹ * u + (a ^ 2)⁻¹) * Real.exp (-a * u)
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (u * Real.exp (-a * u)) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(a⁻¹ * x + (a ^ 2)⁻¹)) (-a⁻¹) u :=
      (((hasDerivAt_id u).const_mul a⁻¹).add_const (a ^ 2)⁻¹).congr_deriv (by ring) |>.neg
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * u)) u :=
      ((Real.hasDerivAt_exp (-a * u)).comp u ((hasDerivAt_id u).const_mul (-a))).congr_deriv
        (by ring)
    exact (hlin.mul hexp).congr_deriv (by have hane := ha.ne'; field_simp [hane]; ring)
  have hint : IntervalIntegrable (fun u ↦ u * Real.exp (-a * u)) volume 0 1 :=
    (continuous_id.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_zero, zero_add, Real.exp_zero]
  linarith [show 0 ≤ (a⁻¹ + (a ^ 2)⁻¹) * Real.exp (-a) by positivity]

/-- Explicit nonasymptotic $O(T^{-1})$ bias bound when $w \in C^0([0, 1])$ satisfies
$|w(u) - 1| \le C_w u$ on $[0, 1]$: for every $T > 0$,
$|\mathbf{E}[\widehat{\rho}^{\mathrm{HE}}_{K, T}] - \rho(f, g)| \le
L \lVert f \rVert_{L^2(\mu)} \lVert g \rVert_{L^2(\mu)} \frac{2 + C_w}{\lambda^2} T^{-1}$. -/
theorem abs_expect_heEstimator_sub_transportCoeff_le_inv_mul
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) {Cw : ℝ}
    (hCw : ∀ u ∈ Icc (0 : ℝ) 1, |w u - 1| ≤ Cw * u)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) {T : ℝ} (hT : 0 < T) :
    |(∫ ω, heEstimator X w f g T ω ∂P_rep) - D.transportCoeff hdec hf hg| ≤
      L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ * ((2 + Cw) / lam ^ 2) * T⁻¹ := by
  have hCw0 : 0 ≤ Cw := by linarith [hCw 1 ⟨zero_le_one, le_rfl⟩, abs_nonneg (w 1 - 1)]
  have ha : 0 < lam * T := mul_pos hdec.lam_pos hT
  have hint_lhs :
      IntervalIntegrable (fun u ↦ |1 - w u * (1 - u)| * Real.exp (-lam * T * u)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (((continuousOn_const.sub (hw.mul (continuousOn_const.sub continuousOn_id))).abs).mul
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn).integrableOn_Icc
  have hint_rhs :
      IntervalIntegrable (fun u ↦ (1 + Cw) * (u * Real.exp (-(lam * T) * u))) volume 0 1 :=
    ((continuous_id.mul
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).const_mul (1 + Cw)).intervalIntegrable 0 1
  have hweight_int :
      (∫ u in (0 : ℝ)..1, |1 - w u * (1 - u)| * Real.exp (-lam * T * u)) ≤
        (1 + Cw) * ((lam * T) ^ 2)⁻¹ := by
    refine (intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun u hu ↦ ?_).trans
      ((intervalIntegral.integral_const_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (integral_mul_exp_neg_le_sq_inv ha) (by linarith)))
    have hpt : |1 - w u * (1 - u)| ≤ (1 + Cw) * u := by
      rw [show 1 - w u * (1 - u) = u - (w u - 1) * (1 - u) by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hu.1, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
      nlinarith [hCw u hu, abs_nonneg (w u - 1), hu.1, hu.2, hCw0]
    rw [show -(lam * T) * u = -lam * T * u by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpt (Real.exp_nonneg _)
  have hterm1 :
      T * (∫ u in (0 : ℝ)..1, |1 - w u * (1 - u)| * Real.exp (-lam * T * u)) ≤
        ((1 + Cw) / lam ^ 2) * T⁻¹ :=
    (mul_le_mul_of_nonneg_left hweight_int hT.le).trans_eq (by
      have h1 := hdec.lam_pos.ne'; have h2 := hT.ne'; field_simp [h1, h2])
  have hterm2 : Real.exp (-lam * T) / lam ≤ (1 / lam ^ 2) * T⁻¹ := by
    have hprod_le : lam * T * Real.exp (-lam * T) ≤ 1 := by
      calc lam * T * Real.exp (-lam * T)
          ≤ Real.exp (lam * T) * Real.exp (-lam * T) :=
            mul_le_mul_of_nonneg_right
              ((lt_add_one _).le.trans (Real.add_one_le_exp _)) (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add]; simp
    have hdenom : 0 < lam ^ 2 * T := mul_pos (sq_pos_of_pos hdec.lam_pos) hT
    calc Real.exp (-lam * T) / lam
        = (lam * T * Real.exp (-lam * T)) / (lam ^ 2 * T) := by
          have h1 := hdec.lam_pos.ne'; have h2 := hT.ne'; field_simp [h1, h2]
      _ ≤ 1 / (lam ^ 2 * T) := div_le_div_of_nonneg_right hprod_le hdenom.le
      _ = (1 / lam ^ 2) * T⁻¹ := by ring
  refine (abs_expect_heEstimator_sub_transportCoeff_le hdec hrep hw hf hg hT).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2)
    (mul_nonneg (mul_nonneg hdec.L_nonneg (norm_nonneg _)) (norm_nonneg _))).trans_eq (by ring)

/-- Asymptotic $O(T^{-1})$ bias rate for the generalized half-Einstein estimator when
$w \in C^1([0, 1])$ satisfies $w(0) = 1$. -/
theorem isBigO_expect_heEstimator_sub_transportCoeff_of_contDiffOn
    {D : StationaryItoDiffusion μ ℱ W P} {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {K : ℕ} [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hw0 : w 0 = 1)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) :
    (fun T : ℝ ↦ (∫ ω, heEstimator X w f g T ω ∂P_rep) - D.transportCoeff hdec hf hg) =O[atTop]
      (fun T : ℝ ↦ T⁻¹) := by
  obtain ⟨Cw₀, hCw₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  let Cw : ℝ := max Cw₀ 0
  have hlip : ∀ u ∈ Icc (0 : ℝ) 1, |w u - 1| ≤ Cw * u := fun u hu ↦ by
    simpa [hw0, Real.norm_eq_abs, abs_of_nonneg hu.1] using
      Convex.norm_image_sub_le_of_norm_derivWithin_le (hw.differentiableOn one_ne_zero)
        (fun x hx ↦ (hCw₀ x hx).trans (le_max_left Cw₀ 0))
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hu
  refine IsBigO.of_bound (L * ‖hf.memLp.toLp f‖ * ‖hg.memLp.toLp g‖ * ((2 + Cw) / lam ^ 2)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]
  exact abs_expect_heEstimator_sub_transportCoeff_le_inv_mul hdec hrep hw.continuousOn hlip
    hf hg hT

end BiasAndConsistency

/-! ### 3. Symmetric and generalized one-sided Einstein fluctuation formulas -/

section EinsteinFormulas

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma sq_intervalIntegral_eq_two_mul_triangle {φ : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hφ : IntegrableOn φ (Icc 0 T) volume) :
    (∫ t in (0 : ℝ)..T, φ t) ^ 2 =
      2 * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, φ s * φ t := by
  let μT : Measure ℝ := volume.restrict (Ioc 0 T)
  have : Fact (volume (Ioc (0 : ℝ) T) < ⊤) := ⟨by simp [Real.volume_Ioc]⟩
  have hφ_μT : Integrable φ μT := hφ.mono_set Ioc_subset_Icc_self
  let G : ℝ × ℝ → ℝ := fun p ↦ φ p.2 * φ p.1
  have hG_int : Integrable G (μT.prod μT) :=
    (hφ_μT.mul_prod hφ_μT).congr (.of_forall fun _ ↦ mul_comm _ _)
  let S₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let S₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  have hS₁_m : MeasurableSet S₁ := measurableSet_lt measurable_snd measurable_fst
  have hS₂_m : MeasurableSet S₂ := measurableSet_lt measurable_fst measurable_snd
  have hsq : (∫ t in (0 : ℝ)..T, φ t) ^ 2 = ∫ p, G p ∂(μT.prod μT) := by
    rw [intervalIntegral.integral_of_le hT, sq, integral_prod G hG_int]
    dsimp only [μT]
    simp_rw [G, integral_mul_const, integral_const_mul]
  have hdiag : (μT.prod μT) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have hsec (t : ℝ) : μT (Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      have hpre : Prod.mk t ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {t} := by ext s; simp [eq_comm]
      rw [hpre]
      exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq Real.volume_singleton)
    simp only [hsec, lintegral_zero]
  have hS₂_ae : S₂ =ᵐ[μT.prod μT] S₁ᶜ := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun p ⟨h1, h2⟩ ↦ ?_) (measure_empty (μ := μT.prod μT)),
      measure_mono_null (fun p ⟨h1, h2⟩ ↦ ?_) hdiag⟩
    · simp only [mem_compl_iff, S₁, S₂, Set.mem_ofPred_eq, not_not] at h1 h2
      linarith
    · simp only [mem_compl_iff, S₁, S₂, Set.mem_ofPred_eq, not_lt] at h1 h2
      exact le_antisymm h1 h2
  have hswap : ∫ p in S₂, G p ∂(μT.prod μT) = ∫ p in S₁, G p ∂(μT.prod μT) := by
    rw [← integral_indicator hS₂_m, ← integral_indicator hS₁_m,
      ← (Measure.measurePreserving_swap (μ := μT) (ν := μT)).integral_comp'
        (f := MeasurableEquiv.prodComm) (S₂.indicator G)]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    change S₂.indicator G (p.2, p.1) = S₁.indicator G p
    by_cases hp : p.2 < p.1 <;> simp [S₁, S₂, G, hp, mul_comm]
  have htri : ∫ p in S₁, G p ∂(μT.prod μT) =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t, φ s * φ t := by
    rw [← integral_indicator hS₁_m, integral_prod _ (hG_int.indicator hS₁_m),
      intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hind : (fun s ↦ S₁.indicator G (t, s)) = (Iio t).indicator (fun s ↦ φ s * φ t) := by
      ext s; by_cases hs : s < t <;> simp [S₁, G, hs]
    have hinter : Iio t ∩ Ioc 0 T = Ioo 0 t := by
      ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans ht.2⟩⟩
    rw [hind, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
  rw [hsq, ← integral_add_compl hS₁_m hG_int, ← setIntegral_congr_set hS₂_ae, hswap, htri, two_mul]

private lemma ae_sq_traj_integral_eq_two_mul_triangle (D : StationaryItoDiffusion μ ℱ W P)
    {f : 𝒳 → ℝ} (hf : MemLp f 2 μ) {T : ℝ} (hT : 0 ≤ T) :
    (fun ω ↦ (∫ t in (0 : ℝ)..T, f (D.traj t.toNNReal ω)) ^ 2) =ᵐ[P]
      fun ω ↦ 2 * ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
        f (D.traj s.toNNReal ω) * f (D.traj t.toNNReal ω) := by
  have := D.isProbabilityMeasure
  let f' : 𝒳 → ℝ := (hf.toLp f : 𝒳 → ℝ)
  have hf'_m : Measurable f' := (Lp.stronglyMeasurable _).measurable
  let μI : Measure ℝ := volume.restrict (Icc 0 T)
  have : Fact (volume (Icc (0 : ℝ) T) < ⊤) := ⟨by simp [Real.volume_Icc]⟩
  let H : ℝ × Ω → ℝ := fun p ↦ f' (D.traj p.1.toNNReal p.2)
  have hH_m : Measurable H :=
    hf'_m.comp (D.measurable_uncurry_traj.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hH_int : Integrable H (μI.prod P) := by
    refine ⟨hH_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hH_m.eNorm.aemeasurable]
    have hsec (t : ℝ) : ∫⁻ ω, ‖H (t, ω)‖ₑ ∂P = ∫⁻ x, ‖f' x‖ₑ ∂μ :=
      (D.hasLaw_traj t.toNNReal).lintegral_comp hf'_m.eNorm.aemeasurable
    simp_rw [hsec, lintegral_const]
    exact ENNReal.mul_lt_top ((Lp.memLp (hf.toLp f)).integrable one_le_two).hasFiniteIntegral
      (measure_lt_top _ _)
  filter_upwards [hH_int.prod_left_ae, D.ae_ae_traj_eq_of_ae_eq hf.coeFn_toLp] with ω hω_int hωf
  have h1 : (∫ t in (0 : ℝ)..T, f (D.traj t.toNNReal ω)) =
      ∫ t in (0 : ℝ)..T, f' (D.traj t.toNNReal ω) :=
    intervalIntegral.integral_congr_ae (hωf.mono fun _ ht _ ↦ ht.symm)
  rw [h1, sq_intervalIntegral_eq_two_mul_triangle hT hω_int]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hωf] with t ht _
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hωf] with s hs _
  dsimp only [H, f']
  rw [hs, ht]

/-- Generalized one-sided Einstein fluctuation formula converging to $\rho(f, g)$:
$\lim_{T \to +\infty} T^{-1} \mathbf{E}\bigl[\int_0^T \int_0^t f(X_s) g(X_t)\,
\mathrm{d}s\,\mathrm{d}t\bigr] = \rho(f, g)$. -/
theorem tendsto_generalized_einstein_eq_transportCoeff
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) :
    Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ ω,
        (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)) ∂P)
      atTop (𝓝 (D.transportCoeff hdec hf hg)) := by
  have hlim := tendsto_expect_heEstimator hdec D.isIIDReplicas_one
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1)) rfl hf hg
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [heEstimator_apply])

/-- Generalized one-sided Einstein fluctuation formula written in terms of the Green–Kubo integral
$\int_0^{+\infty} \mathbf{E}[f(X_0) g(X_t)]\,\mathrm{d}t$. -/
theorem tendsto_generalized_einstein_eq_greenKubo_integral
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f g : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) (hg : MemLpZero g 2 μ) :
    Tendsto
      (fun T : ℝ ↦ T⁻¹ * ∫ ω,
        (∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..t,
          f (D.traj s.toNNReal ω) * g (D.traj t.toNNReal ω)) ∂P)
      atTop (𝓝 (∫ t in Ici (0 : ℝ), ∫ ω, f (D.traj 0 ω) * g (D.traj t.toNNReal ω) ∂P)) := by
  rw [← D.transportCoeff_eq_greenKubo_integral hdec hf hg]
  exact tendsto_generalized_einstein_eq_transportCoeff D hdec hf hg

/-- Finite-horizon Einstein autocorrelation identity: for $f \in L^2(\mu)$ and $T > 0$,
$(2T)^{-1} \mathbf{E}\bigl[\bigl(\int_0^T f(X_t)\,\mathrm{d}t\bigr)^2\bigr] =
\int_0^T \mathbf{E}[f(X_0) f(X_t)](1 - t / T)\,\mathrm{d}t$. -/
theorem einstein_autocorrelation_eq_integral_corr
    (D : StationaryItoDiffusion μ ℱ W P) {f : 𝒳 → ℝ} (hf : MemLp f 2 μ) {T : ℝ} (hT : 0 < T) :
    (2 * T)⁻¹ * (∫ ω, (∫ t in (0 : ℝ)..T, f (D.traj t.toNNReal ω)) ^ 2 ∂P) =
      ∫ t in (0 : ℝ)..T, (∫ ω, f (D.traj 0 ω) * f (D.traj t.toNNReal ω) ∂P) * (1 - t / T) := by
  have hfub := (integrable_and_fubini_single_he D
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1)) hf hf hT).2
  simp only [one_mul] at hfub
  rw [integral_congr_ae (ae_sq_traj_integral_eq_two_mul_triangle D hf hT.le), integral_const_mul,
    hfub]
  have hcancel : (2 * T)⁻¹ * (2 * ∫ θ in (0 : ℝ)..T,
      (T - θ) * ⟪hf.toLp f, D.semigroup θ.toNNReal (hf.toLp f)⟫_ℝ) =
      ∫ θ in (0 : ℝ)..T, T⁻¹ * ((T - θ) * ⟪hf.toLp f, D.semigroup θ.toNNReal (hf.toLp f)⟫_ℝ) := by
    have h1 : (2 * T)⁻¹ * 2 = T⁻¹ := by have hTne := hT.ne'; field_simp [hTne]
    rw [← mul_assoc, h1, ← intervalIntegral.integral_const_mul]
  rw [hcancel]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [corr_eq_inner_semigroup D hf hf t]
  have hTne := hT.ne'; field_simp [hTne]

/-- Symmetric Einstein autocorrelation formula converging to $\rho(f, f)$:
$\lim_{T \to +\infty} (2T)^{-1} \mathbf{E}\bigl[\bigl(\int_0^T f(X_t)\,\mathrm{d}t\bigr)^2\bigr] =
\rho(f, f)$. -/
theorem tendsto_einstein_autocorrelation_eq_transportCoeff
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) :
    Tendsto
      (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T, f (D.traj t.toNNReal ω)) ^ 2 ∂P)
      atTop (𝓝 (D.transportCoeff hdec hf hf)) := by
  refine (tendsto_generalized_einstein_eq_transportCoeff D hdec hf hf).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [integral_congr_ae (ae_sq_traj_integral_eq_two_mul_triangle D hf.memLp hT.le),
    integral_const_mul]
  have hTne := hT.ne'; field_simp [hTne]

/-- Symmetric Einstein autocorrelation formula written in terms of the Green–Kubo integral
$\int_0^{+\infty} \mathbf{E}[f(X_0) f(X_t)]\,\mathrm{d}t$. -/
theorem tendsto_einstein_autocorrelation_eq_greenKubo_integral
    (D : StationaryItoDiffusion μ ℱ W P) {L lam : ℝ} (hdec : SemigroupDecayL2 μ D.semigroup L lam)
    {f : 𝒳 → ℝ} (hf : MemLpZero f 2 μ) :
    Tendsto
      (fun T : ℝ ↦ (2 * T)⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T, f (D.traj t.toNNReal ω)) ^ 2 ∂P)
      atTop (𝓝 (∫ t in Ici (0 : ℝ), ∫ ω, f (D.traj 0 ω) * f (D.traj t.toNNReal ω) ∂P)) := by
  rw [← D.transportCoeff_eq_greenKubo_integral hdec hf hf]
  exact tendsto_einstein_autocorrelation_eq_transportCoeff D hdec hf

end EinsteinFormulas

/-! ### 4. Unbiased lag-covariance weight and fixed-lag unbiasedness -/

section UnbiasedLagWeight

/-- Unbiased lag-covariance weight $w(x) = (1 - x)^{-1}$ on $[0, 1)$, extended by $0$ outside
$[0, 1)$. -/
def unbiasedLagWeight (x : ℝ) : ℝ := if x ∈ Ico (0 : ℝ) 1 then (1 - x)⁻¹ else 0

lemma unbiasedLagWeight_def :
    unbiasedLagWeight = fun x ↦ if x ∈ Ico (0 : ℝ) 1 then (1 - x)⁻¹ else 0 := by rfl

@[simp] lemma unbiasedLagWeight_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    unbiasedLagWeight x = (1 - x)⁻¹ :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp] lemma unbiasedLagWeight_of_not_mem_Ico {x : ℝ} (hx : x ∉ Ico (0 : ℝ) 1) :
    unbiasedLagWeight x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Unit value at $0$ of `unbiasedLagWeight`. -/
theorem unbiasedLagWeight_zero : unbiasedLagWeight 0 = 1 := by
  rw [unbiasedLagWeight_of_mem_Ico ⟨le_rfl, zero_lt_one⟩]; norm_num

/-- Nonnegativity of `unbiasedLagWeight` on $\mathbb{R}$. -/
theorem unbiasedLagWeight_nonneg {x : ℝ} : 0 ≤ unbiasedLagWeight x := by
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · rw [unbiasedLagWeight_of_mem_Ico hx]; exact inv_nonneg.mpr (sub_nonneg.mpr hx.2.le)
  · rw [unbiasedLagWeight_of_not_mem_Ico hx]

/-- Continuity of `unbiasedLagWeight` on $[0, 1)$. -/
theorem continuousOn_unbiasedLagWeight_Ico : ContinuousOn unbiasedLagWeight (Ico 0 1) :=
  ((continuousOn_const.sub continuousOn_id).inv₀ fun (x : ℝ) (hx : x ∈ Ico 0 1) ↦
    sub_ne_zero.mpr hx.2.ne').congr fun _ hx ↦ unbiasedLagWeight_of_mem_Ico hx

/-- Right-continuity at $0$ of `unbiasedLagWeight` on $[0, +\infty)$. -/
theorem continuousWithinAt_unbiasedLagWeight_zero :
    ContinuousWithinAt unbiasedLagWeight (Ici 0) 0 :=
  (continuousOn_unbiasedLagWeight_Ico 0 ⟨le_rfl, zero_lt_one⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, zero_lt_one, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩)

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

private lemma integrable_and_fubini_single_lag_cov (D : StationaryItoDiffusion μ ℱ W P)
    (w : ℝ → ℝ) {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {T u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    Integrable
      (fun ω ↦ ∫ s in (0 : ℝ)..(T - u),
        w (u / T) * f (D.traj s.toNNReal ω) * g (D.traj (s + u).toNNReal ω)) P ∧
    (∫ ω, (∫ s in (0 : ℝ)..(T - u),
        w (u / T) * f (D.traj s.toNNReal ω) * g (D.traj (s + u).toNNReal ω)) ∂P) =
      w (u / T) * (T - u) * ∫ ω, f (D.traj 0 ω) * g (D.traj u.toNNReal ω) ∂P := by
  have := D.isProbabilityMeasure
  let f' : 𝒳 → ℝ := (hf.toLp f : 𝒳 → ℝ)
  let g' : 𝒳 → ℝ := (hg.toLp g : 𝒳 → ℝ)
  have hf'_m : Measurable f' := (Lp.stronglyMeasurable _).measurable
  have hg'_m : Measurable g' := (Lp.stronglyMeasurable _).measurable
  let μS : Measure ℝ := volume.restrict (Ioc 0 (T - u))
  have : Fact (volume (Ioc (0 : ℝ) (T - u)) < ⊤) := ⟨by simp [Real.volume_Ioc]⟩
  let H : ℝ × Ω → ℝ := fun p ↦ f' (D.traj p.1.toNNReal p.2) * g' (D.traj (p.1 + u).toNNReal p.2)
  have hH_m : Measurable H :=
    (hf'_m.comp (D.measurable_uncurry_traj.comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))).mul
      (hg'_m.comp (D.measurable_uncurry_traj.comp
        ((measurable_real_toNNReal.comp (measurable_fst.add_const u)).prodMk measurable_snd)))
  have hH_int : Integrable H (μS.prod P) := by
    refine ⟨hH_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hH_m.eNorm.aemeasurable]
    let C : ℝ := ∫ x, (f' x) ^ 2 ∂μ + ∫ x, (g' x) ^ 2 ∂μ
    have hslice (s : ℝ) : ∫⁻ ω, ‖H (s, ω)‖ₑ ∂P ≤ ENNReal.ofReal C := by
      have hfP : MemLp (fun ω ↦ f' (D.traj s.toNNReal ω)) 2 P :=
        (D.hasLaw_traj s.toNNReal).memLp_comp (Lp.memLp _)
      have hgP : MemLp (fun ω ↦ g' (D.traj (s + u).toNNReal ω)) 2 P :=
        (D.hasLaw_traj (s + u).toNNReal).memLp_comp (Lp.memLp _)
      calc ∫⁻ ω, ‖H (s, ω)‖ₑ ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal
              ((f' (D.traj s.toNNReal ω)) ^ 2 + (g' (D.traj (s + u).toNNReal ω)) ^ 2) ∂P :=
            lintegral_mono fun ω ↦ by
              rw [← ofReal_norm, Real.norm_eq_abs]
              exact ENNReal.ofReal_le_ofReal (by
                dsimp only [H]
                rcases abs_cases (f' (D.traj s.toNNReal ω) * g' (D.traj (s + u).toNNReal ω)) with
                  ⟨_, h⟩ | ⟨_, h⟩ <;>
                  nlinarith [sq_nonneg (f' (D.traj s.toNNReal ω) - g' (D.traj (s + u).toNNReal ω)),
                    sq_nonneg (f' (D.traj s.toNNReal ω) + g' (D.traj (s + u).toNNReal ω))])
        _ = ENNReal.ofReal C := by
            dsimp only [C]
            rw [← ofReal_integral_eq_lintegral_ofReal
              (f := fun ω ↦
                (f' (D.traj s.toNNReal ω)) ^ 2 + (g' (D.traj (s + u).toNNReal ω)) ^ 2)
              (hfP.integrable_sq.add hgP.integrable_sq)
              (.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))]
            congr 1
            rw [integral_add hfP.integrable_sq hgP.integrable_sq,
              integral_traj_comp_eq D s.toNNReal (hf'_m.pow_const 2).aestronglyMeasurable,
              integral_traj_comp_eq D (s + u).toNNReal (hg'_m.pow_const 2).aestronglyMeasurable]
    exact (lintegral_mono hslice).trans_lt
      ((lintegral_const _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)))
  have hΨ_int : Integrable (fun ω ↦ w (u / T) * ∫ s in (0 : ℝ)..(T - u), H (s, ω)) P := by
    simpa only [μS, intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2)] using
      hH_int.integral_prod_right.const_mul (w (u / T))
  have hae : (fun ω ↦ w (u / T) * ∫ s in (0 : ℝ)..(T - u), H (s, ω)) =ᵐ[P]
      fun ω ↦ ∫ s in (0 : ℝ)..(T - u),
        w (u / T) * f (D.traj s.toNNReal ω) * g (D.traj (s + u).toNNReal ω) := by
    filter_upwards [D.ae_ae_traj_eq_of_ae_eq hf.coeFn_toLp,
      D.ae_ae_traj_eq_of_ae_eq hg.coeFn_toLp] with ω hωf hωg
    have hg_shift : ∀ᵐ s : ℝ ∂volume,
        g' (D.traj (s + u).toNNReal ω) = g (D.traj (s + u).toNNReal ω) := by
      let Ng : Set ℝ := {t : ℝ | g' (D.traj t.toNNReal ω) ≠ g (D.traj t.toNNReal ω)}
      have hNg : volume Ng = 0 := compl_mem_ae_iff.mp (hωg.mono fun _ ht hne ↦ hne ht)
      have hpre : volume ((· + u) ⁻¹' Ng) = 0 := by rw [measure_preimage_add_right, hNg]
      filter_upwards [compl_mem_ae_iff.mpr hpre] with s hs
      by_contra hne; exact hs hne
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hωf, hg_shift] with s hs hgs _
    dsimp only [H, f']
    rw [hs]
    change w (u / T) * (f (D.traj s.toNNReal ω) * g' (D.traj (s + u).toNNReal ω)) = _
    rw [hgs, mul_assoc]
  refine ⟨hΨ_int.congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_const_mul,
    show (∫ ω, (∫ s in (0 : ℝ)..(T - u), H (s, ω)) ∂P) =
      ∫ s in (0 : ℝ)..(T - u), (∫ ω, H (s, ω) ∂P) by
      simp only [intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2)]
      exact (integral_prod_symm H hH_int).symm.trans (integral_prod H hH_int)]
  have hconst : (∫ s in (0 : ℝ)..(T - u), (∫ ω, H (s, ω) ∂P)) =
      ∫ s in (0 : ℝ)..(T - u), ∫ ω, f (D.traj 0 ω) * g (D.traj u.toNNReal ω) ∂P := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le (sub_nonneg.mpr hu.2)] at hs
    have hH_ae : (fun ω ↦ H (s, ω)) =ᵐ[P]
        fun ω ↦ f (D.traj s.toNNReal ω) * g (D.traj (s + u).toNNReal ω) := by
      filter_upwards [D.ae_eq_traj_of_ae_eq s.toNNReal hf.coeFn_toLp,
        D.ae_eq_traj_of_ae_eq (s + u).toNNReal hg.coeFn_toLp] with ω hωf hωg
      dsimp only [H, f', g']; rw [hωf, hωg]
    have hsu : (s + u).toNNReal = s.toNNReal + u.toNNReal := Real.toNNReal_add hs.1.le hu.1
    rw [integral_congr_ae hH_ae,
      D.integral_traj_mul_eq_inner_semigroup (by simp [hsu]) hf hg,
      hsu, add_tsub_cancel_left, ← corr_eq_inner_semigroup D hf hg u]
  rw [hconst, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc]

/-- Expectation of the weighted $K$-replica empirical lag-covariance estimator at fixed lag
$u \in [0, T]$:
$\mathbf{E}\bigl[(TK)^{-1} \sum_{k=1}^K \int_0^{T - u} w(u / T) f(X^k_s) g(X^k_{s + u})\,
\mathrm{d}s\bigr] = w(u / T)(1 - u / T)\mathbf{E}[f(X_0) g(X_u)]$. -/
theorem integral_weighted_lag_cov_eq {D : StationaryItoDiffusion μ ℱ W P} {K : ℕ} [NeZero K]
    {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    (w : ℝ → ℝ) {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {T u : ℝ} (hT : 0 < T) (hu : u ∈ Icc (0 : ℝ) T) :
    (∫ ω, ((T * (K : ℝ))⁻¹ * ∑ k : Fin K,
        ∫ s in (0 : ℝ)..(T - u),
          w (u / T) * f (X k s.toNNReal ω) * g (X k (s + u).toNNReal ω)) ∂P_rep) =
      w (u / T) * (1 - u / T) * ∫ ω, f (D.traj 0 ω) * g (D.traj u.toNNReal ω) ∂P := by
  obtain ⟨hΨ₁, hfub⟩ := integrable_and_fubini_single_lag_cov D w hf hg hu
  have hfactor :
      (fun ω ↦ (T * (K : ℝ))⁻¹ * ∑ k : Fin K,
        ∫ s in (0 : ℝ)..(T - u),
          w (u / T) * f (X k s.toNNReal ω) * g (X k (s + u).toNNReal ω)) =
      fun ω ↦ T⁻¹ * ((K : ℝ)⁻¹ * ∑ k : Fin K,
        ∫ s in (0 : ℝ)..(T - u),
          w (u / T) * f (X k s.toNNReal ω) * g (X k (s + u).toNNReal ω)) := by
    ext ω; rw [mul_inv_rev, mul_comm (K : ℝ)⁻¹ T⁻¹, mul_assoc]
  rw [hfactor, integral_const_mul, hrep.integral_avg_eq (Ψ := fun Y ω ↦
    ∫ s in (0 : ℝ)..(T - u),
      w (u / T) * f (Y s.toNNReal ω) * g (Y (s + u).toNNReal ω)) hΨ₁
    (fun _ hX _ _ ↦ by simp only [hX]), hfub]
  have hTne := hT.ne'; field_simp [hTne]

/-- Exact unbiasedness of the empirical lag-covariance estimator weighted by `unbiasedLagWeight`
for every fixed lag $u \in [0, T)$:
$\mathbf{E}\bigl[(TK)^{-1} \sum_{k=1}^K \int_0^{T - u} w(u / T) f(X^k_s) g(X^k_{s + u})\,
\mathrm{d}s\bigr] = \mathbf{E}[f(X_0) g(X_u)]$. -/
theorem integral_unbiasedLagWeight_lag_cov_eq {D : StationaryItoDiffusion μ ℱ W P} {K : ℕ}
    [NeZero K] {Ω_rep : Type*} [MeasurableSpace Ω_rep]
    {X : Fin K → ℝ≥0 → Ω_rep → 𝒳} {P_rep : Measure Ω_rep} (hrep : IsIIDReplicas D X P_rep)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {T u : ℝ} (hT : 0 < T) (hu : u ∈ Ico (0 : ℝ) T) :
    (∫ ω, ((T * (K : ℝ))⁻¹ * ∑ k : Fin K,
        ∫ s in (0 : ℝ)..(T - u),
          unbiasedLagWeight (u / T) * f (X k s.toNNReal ω) *
            g (X k (s + u).toNNReal ω)) ∂P_rep) =
      ∫ ω, f (D.traj 0 ω) * g (D.traj u.toNNReal ω) ∂P := by
  have hu_div : u / T ∈ Ico (0 : ℝ) 1 := ⟨div_nonneg hu.1 hT.le, (div_lt_one hT).mpr hu.2⟩
  rw [integral_weighted_lag_cov_eq hrep unbiasedLagWeight hf hg hT ⟨hu.1, hu.2.le⟩,
    unbiasedLagWeight_of_mem_Ico hu_div, inv_mul_cancel₀ (sub_ne_zero.mpr hu_div.2.ne'), one_mul]

end UnbiasedLagWeight

end Papers.arxiv_2410_00278

end
end
