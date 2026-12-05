module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Sanz-Alonso, Omar Al-Ghattas, "A
   First Course in Monte Carlo Methods", arXiv:2405.16359 (v1),
   https://arxiv.org/abs/2405.16359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2405_16359.MarkovChainErgodic
public import Papers.arxiv_2405_16359.MarkovChainVariance

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Probability.CentralLimitTheorem.HallHeyde
import PaperLib.Probability.Coupling.DoeblinMinorization
import PaperLib.Probability.MonteCarlo.Ergodicity
import PaperLib.Probability.StatisticalMechanics.LocalSpecification
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Appendix A.6: Central Limit Theorem for Geometrically Ergodic Markov Chains

This module formalizes **Theorem A.11 (`thm:CLT`, Appendix A.6)** of Daniel Sanz-Alonso and
Omar Al-Ghattas, *A First Course in Monte Carlo Methods* (`arXiv:2405.16359v1`), proving the
Central Limit Theorem for ergodic averages of geometrically ergodic Markov chains under the
$L^{2+\varepsilon}(\pi)$ moment condition (`0 < ε`), both in stationarity and from an arbitrary
initial distribution, strictly under standard Lean axioms.

## Proof Architecture

1. **Exponential $L^2(\pi)$ decay of the centered transition operator**
   (`norm_markovOp_pow_centered_le`): for $h \in L^{2+\varepsilon}(\pi)$ with centered version
   $\bar h = h - \int h\,\mathrm{d}\pi$, splitting $\bar h$ at cutoff $T = r^{-n/(2+\varepsilon)}$
   and using $d_{\mathrm{TV}}^2 \le d_{\mathrm{TV}} \le M r^n$ on the bounded part together with
   the $L^2(\pi)$-contraction of $P_\kappa^n$ and Markov's tail bound on the unbounded part yields
   $\|P_\kappa^n \bar h\|_{L^2(\pi)} \le C \rho^n$ with $\rho = r^{\varepsilon / (2(2+\varepsilon))}
   < 1$.
2. **$L^2(\pi)$ Poisson equation & martingale-difference decomposition**: the geometric series
   $g = \sum_{n=0}^\infty P_\kappa^n \bar h$ converges absolutely in $L^2(\pi)$, satisfies
   $g - P_\kappa g = \bar h$, and gives stationary square-integrable martingale differences
   $D_j(\omega) = g(\omega_{j+1}) - (P_\kappa g)(\omega_j)$ with
   $\mathbb{E}_\pi[D_0^2] = \gamma_0 + 2 \sum_{k=1}^\infty \gamma_k = \tau^2 \ge 0$
   (`summable_abs_stationaryAutocov_of_isGeometricallyErgodic`,
   `integratedAutocorrelationTime_nonneg_of_isGeometricallyErgodic`).
3. **Hall–Heyde martingale CLT & extension to arbitrary initial distributions**: Birkhoff's
   pointwise ergodic theorem on the shift-ergodic stationary chain gives optional quadratic
   variation convergence $N^{-1}\sum_{j < N} D_j^2 \to \tau^2$ a.s., Hall–Heyde yields the CLT for
   $N^{-1/2}\sum_{j < N} D_j$, the coboundary remainder vanishes in $L^1$, and total-variation
   shift coupling extends the CLT to every initial probability measure $\mu_0$
   (`geometricallyErgodic_markovChain_clt_stationary`, `geometricallyErgodic_markovChain_clt`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_16359

noncomputable section

variable {E : Type*} [MeasurableSpace E]

/-! ### Auxiliary Analytical and Markov-Law Lemmas -/

section Aux

private lemma norm_exp_ofReal_mul_I_sub_one_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := by
  have hsq : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |u| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I]
    have hsub : Complex.cos u + Complex.sin u * Complex.I - 1 =
        ⟨Real.cos u - 1, Real.sin u⟩ := by
      apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    rw [hsub, Complex.normSq_mk]
    have hcos : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have h := Real.cos_two_mul (u / 2)
      rw [show 2 * (u / 2) = u by ring] at h
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    have htrig : (Real.cos u - 1) * (Real.cos u - 1) + Real.sin u * Real.sin u =
        4 * Real.sin (u / 2) ^ 2 := by
      have hcs := Real.sin_sq_add_cos_sq u
      nlinarith [hcos, hcs]
    rw [htrig]
    have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
    have hsin2 : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq.mpr hsin
    rw [sq_abs]
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((u : ℂ) * Complex.I) - 1), abs_nonneg u]

private lemma norm_exp_I_mul_sub_le (t a b : ℝ) :
    ‖Complex.exp (Complex.I * t * a) - Complex.exp (Complex.I * t * b)‖ ≤ |t| * |a - b| := by
  have hfac : Complex.exp (Complex.I * t * a) - Complex.exp (Complex.I * t * b) =
      Complex.exp (((t * b : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((t * (a - b) : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    have h1 : ((t * b : ℝ) : ℂ) * Complex.I + ((t * (a - b) : ℝ) : ℂ) * Complex.I =
        Complex.I * (t : ℂ) * (a : ℂ) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring
    have h2 : ((t * b : ℝ) : ℂ) * Complex.I = Complex.I * (t : ℂ) * (b : ℂ) := by
      simp only [Complex.ofReal_mul]; ring
    rw [h1, h2]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (norm_exp_ofReal_mul_I_sub_one_le (t * (a - b))).trans_eq (abs_mul t (a - b))

private lemma norm_exp_I_mul_eq_one (t a : ℝ) :
    ‖Complex.exp (Complex.I * t * a)‖ = 1 := by
  rw [show Complex.I * t * (a : ℂ) = ((t * a : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Joint marginal of `(ω 0, ω k)` under `markovChainLaw π κ` equals `π ⊗ₘ (κ ^ k)`. -/
private lemma markovChainLaw_map_eval_zero_pair {κ : Kernel E E} [IsMarkovKernel κ]
    (π : Measure E) [IsProbabilityMeasure π] (k : ℕ) :
    (markovChainLaw π κ).map (fun ω : ℕ → E ↦ (ω 0, ω k)) = π ⊗ₘ (κ ^ k) := by
  refine Measure.ext_prod fun {B C} hB hC ↦ ?_
  have hpair_m : Measurable (fun ω : ℕ → E ↦ (ω 0, ω k)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply k)
  rw [Measure.map_apply hpair_m (hB.prod hC), Measure.compProd_apply_prod hB hC,
    Measure.markovChainLaw_eq_comp,
    Measure.bind_apply ((hB.prod hC).preimage hpair_m) (Kernel.aemeasurable _)]
  have hpre : (fun ω : ℕ → E ↦ (ω 0, ω k)) ⁻¹' (B ×ˢ C) =
      ((fun ω : ℕ → E ↦ ω 0) ⁻¹' B) ∩ ((fun ω : ℕ → E ↦ ω k) ⁻¹' C) := rfl
  rw [hpre, ← lintegral_indicator hB]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.markovChainKernel_apply]
  have h0_eval : markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → E ↦ ω 0) ⁻¹' B) =
      Measure.dirac x B := by
    rw [← Measure.map_apply (measurable_pi_apply 0) hB, markovChainLaw_map_eval_zero]
  by_cases hxB : x ∈ B
  · rw [Set.indicator_of_mem hxB]
    have hfull : markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → E ↦ ω 0) ⁻¹' B) = 1 := by
      rw [h0_eval, Measure.dirac_apply' _ hB, Set.indicator_of_mem hxB, Pi.one_apply]
    have hnull := (prob_compl_eq_zero_iff (hB.preimage (measurable_pi_apply 0))).mpr hfull
    have hinter :
        (((fun ω : ℕ → E ↦ ω 0) ⁻¹' B) ∩ ((fun ω : ℕ → E ↦ ω k) ⁻¹' C)) =ᵐ[
          markovChainLaw (Measure.dirac x) κ]
          (univ ∩ ((fun ω : ℕ → E ↦ ω k) ⁻¹' C)) :=
      Filter.EventuallyEqSet.inter (ae_eq_univ.mpr hnull) (ae_of_all _ fun _ ↦ Iff.rfl)
    have hEq : markovChainLaw (Measure.dirac x) κ
        (((fun ω : ℕ → E ↦ ω 0) ⁻¹' B) ∩ ((fun ω : ℕ → E ↦ ω k) ⁻¹' C)) =
        markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → E ↦ ω k) ⁻¹' C) :=
      (measure_congr hinter).trans (by rw [univ_inter])
    rw [hEq, ← Measure.map_apply (measurable_pi_apply k) hC, Measure.markovChainLaw_map_eval,
      Measure.dirac_bind (Kernel.measurable _)]
  · rw [Set.indicator_of_notMem hxB]
    have hzero : markovChainLaw (Measure.dirac x) κ ((fun ω : ℕ → E ↦ ω 0) ⁻¹' B) = 0 := by
      rw [h0_eval, Measure.dirac_apply' _ hB, Set.indicator_of_notMem hxB]
    exact measure_mono_null inter_subset_left hzero

/-- Stationary coordinate evaluation has law `π`. -/
private lemma hasLaw_eval_stationary {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} (hinv : κ.Invariant π) (n : ℕ) :
    HasLaw (fun ω : ℕ → E ↦ ω n) π (markovChainLaw π κ) :=
  ⟨(measurable_pi_apply n).aemeasurable, by
    rw [Measure.markovChainLaw_map_eval, hinv.pow_comp n]⟩

/-- Shift-invariance of `markovChainLaw π κ` for a `π`-invariant kernel. -/
private lemma measurePreserving_shift_stationary {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π) :
    MeasurePreserving (shift E) (markovChainLaw π κ) (markovChainLaw π κ) := by
  refine ⟨measurable_shift, ?_⟩
  rw [show shift E = (shift E)^[1] from rfl,
    Measure.markovChainLaw_map_shift_iterate π κ 1, pow_one, hinv]

/-- Canonical discrete-time filtration on path space `ℕ → E`: `ℱ n` is generated by
`(ω 0, …, ω n)`. -/
private def canonFiltration (α : Type*) [MeasurableSpace α] :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → α)) where
  seq n := MeasurableSpace.comap (fun ω : ℕ → α ↦ fun i : Fin (n + 1) ↦ ω i.1) inferInstance
  mono' m n hmn := by
    dsimp only
    let proj : (Fin (n + 1) → α) → (Fin (m + 1) → α) :=
      fun w i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_succ hmn)⟩
    have hproj : Measurable proj := by fun_prop
    have hcomp : (fun ω : ℕ → α ↦ fun i : Fin (m + 1) ↦ ω i.1) =
        proj ∘ (fun ω : ℕ → α ↦ fun i : Fin (n + 1) ↦ ω i.1) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  le' n := (show Measurable (fun ω : ℕ → α ↦ fun i : Fin (n + 1) ↦ ω i.1) by fun_prop).comap_le

private lemma measurable_eval_canonFiltration {n k : ℕ} (hkn : k ≤ n) :
    Measurable[canonFiltration E n] (fun ω : ℕ → E ↦ ω k) := by
  have h1 : Measurable[canonFiltration E n] (fun ω : ℕ → E ↦ fun i : Fin (n + 1) ↦ ω i.1) :=
    comap_measurable _
  exact (measurable_pi_apply (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 1))).comp h1

/-- Complex integral difference bound via `probTvDist` for bounded measurable functions. -/
private lemma norm_integral_sub_integral_le_of_probTvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α → ℂ} (hFm : Measurable F) {B : ℝ} (hB : 0 ≤ B) (hFbd : ∀ x, ‖F x‖ ≤ B) :
    ‖(∫ x, F x ∂μ) - ∫ x, F x ∂ν‖ ≤ 4 * B * probTvDist μ ν := by
  have hre_m : Measurable (fun x ↦ (F x).re) := Complex.continuous_re.measurable.comp hFm
  have him_m : Measurable (fun x ↦ (F x).im) := Complex.continuous_im.measurable.comp hFm
  have hre_bd : ∀ x, |(F x).re| ≤ B := fun x ↦
    (Complex.abs_re_le_norm (F x)).trans (hFbd x)
  have him_bd : ∀ x, |(F x).im| ≤ B := fun x ↦
    (Complex.abs_im_le_norm (F x)).trans (hFbd x)
  have hint_μ : Integrable F μ :=
    Integrable.of_bound hFm.aestronglyMeasurable B (ae_of_all _ hFbd)
  have hint_ν : Integrable F ν :=
    Integrable.of_bound hFm.aestronglyMeasurable B (ae_of_all _ hFbd)
  have hre_eq : ((∫ x, F x ∂μ) - ∫ x, F x ∂ν).re =
      (∫ x, (F x).re ∂μ) - ∫ x, (F x).re ∂ν := by
    rw [Complex.sub_re]
    have h1 : (∫ x, F x ∂μ).re = ∫ x, (F x).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hint_μ).symm
    have h2 : (∫ x, F x ∂ν).re = ∫ x, (F x).re ∂ν :=
      (Complex.reCLM.integral_comp_comm hint_ν).symm
    rw [h1, h2]
  have him_eq : ((∫ x, F x ∂μ) - ∫ x, F x ∂ν).im =
      (∫ x, (F x).im ∂μ) - ∫ x, (F x).im ∂ν := by
    rw [Complex.sub_im]
    have h1 : (∫ x, F x ∂μ).im = ∫ x, (F x).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hint_μ).symm
    have h2 : (∫ x, F x ∂ν).im = ∫ x, (F x).im ∂ν :=
      (Complex.imCLM.integral_comp_comm hint_ν).symm
    rw [h1, h2]
  have hre_le : |(∫ x, (F x).re ∂μ) - ∫ x, (F x).re ∂ν| ≤ 2 * B * probTvDist μ ν :=
    abs_integral_sub_integral_le_two_mul_probTvDist μ ν hre_m hB
      (ae_of_all _ hre_bd) (ae_of_all _ hre_bd)
  have him_le : |(∫ x, (F x).im ∂μ) - ∫ x, (F x).im ∂ν| ≤ 2 * B * probTvDist μ ν :=
    abs_integral_sub_integral_le_two_mul_probTvDist μ ν him_m hB
      (ae_of_all _ him_bd) (ae_of_all _ him_bd)
  calc ‖(∫ x, F x ∂μ) - ∫ x, F x ∂ν‖
      ≤ |((∫ x, F x ∂μ) - ∫ x, F x ∂ν).re| + |((∫ x, F x ∂μ) - ∫ x, F x ∂ν).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 2 * B * probTvDist μ ν + 2 * B * probTvDist μ ν := by
        rw [hre_eq, him_eq]; exact add_le_add hre_le him_le
    _ = 4 * B * probTvDist μ ν := by ring

/-- Almost-sure convergence on a probability space implies convergence in probability. -/
private lemma tendsto_measureReal_abs_sub_ge_of_ae_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {X : ℕ → α → ℝ} {c : ℝ}
    (hXm : ∀ n, Measurable (X n))
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c))
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n ↦ μ.real {ω | η ≤ |X n ω - c|}) atTop (𝓝 0) := by
  let g : ℕ → α → ℝ := fun n ω ↦ ({ω' | η ≤ |X n ω' - c|}).indicator (fun _ ↦ (1 : ℝ)) ω
  have hA_m : ∀ n, MeasurableSet {ω | η ≤ |X n ω - c|} := fun n ↦
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hXm n).sub measurable_const))
  have hg_m : ∀ n, AEStronglyMeasurable (g n) μ := fun n ↦
    (measurable_const.indicator (hA_m n)).aestronglyMeasurable
  have hg_bd : ∀ n, ∀ᵐ ω ∂μ, ‖g n ω‖ ≤ (1 : ℝ) := fun n ↦ ae_of_all _ fun ω ↦ by
    dsimp only [g]
    by_cases hω : η ≤ |X n ω - c|
    · rw [Set.indicator_of_mem hω]; norm_num
    · rw [Set.indicator_of_notMem hω]; norm_num
  have hg_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ g n ω) atTop (𝓝 0) := by
    filter_upwards [hae] with ω hω
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω η hη
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hlt : |X n ω - c| < η := by simpa [Real.dist_eq] using hN n hn
    dsimp only [g]; rw [Set.indicator_of_notMem (not_le_of_gt hlt)]
  have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hg_m
    (integrable_const 1) hg_bd hg_lim
  rw [integral_zero] at ht
  refine ht.congr fun n ↦ ?_
  dsimp only [g]
  rw [integral_indicator_const _ (hA_m n), smul_eq_mul, mul_one]

/-- Under geometric ergodicity, the $n$-step distribution `(κ ^ n) ∘ₘ μ₀` converges to `π` in
total variation from every initial probability measure `μ₀`, without requiring countably
generated σ-algebras. -/
theorem tendsto_probTvDist_pow_comp_of_isGeometricallyErgodic {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hgeo : IsGeometricallyErgodic κ π)
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] :
    Tendsto (fun n : ℕ ↦ probTvDist ((κ ^ n) ∘ₘ μ₀) π) atTop (𝓝 0) := by
  obtain ⟨_, M, r, hMm, hM0, _, hr0, hr1, hbd⟩ := hgeo
  let dom : ℕ → E → ℝ := fun n x ↦ min 1 (M x * r ^ n)
  have hdom_m : ∀ n, Measurable (dom n) := fun n ↦
    measurable_const.min (hMm.mul measurable_const)
  have hdom_int : ∀ n, Integrable (dom n) μ₀ := fun n ↦
    Integrable.of_bound (hdom_m n).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg (hM0 x) (pow_nonneg hr0.le n)))]
      exact min_le_left _ _)
  have hdom_lim : Tendsto (fun n : ℕ ↦ ∫ x, dom n x ∂μ₀) atTop (𝓝 0) := by
    rw [← integral_zero (μ := μ₀) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (hdom_m n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg (hM0 x) (pow_nonneg hr0.le n)))]
        exact min_le_left _ _)
      (ae_of_all _ fun x ↦ ?_)
    have hMr : Tendsto (fun n : ℕ ↦ M x * r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (M x)
    exact squeeze_zero (fun n ↦ le_min zero_le_one (mul_nonneg (hM0 x) (pow_nonneg hr0.le n)))
      (fun n ↦ min_le_right _ _) hMr
  refine squeeze_zero (fun _ ↦ probTvDist_nonneg _ _) (fun n ↦ ?_) hdom_lim
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun A ↦ ?_
  by_cases hA : MeasurableSet A
  · rw [ciSup_pos hA]
    have hcomp_eq : ((κ ^ n) ∘ₘ μ₀).real A = ∫ x, ((κ ^ n) x).real A ∂μ₀ := by
      have hmA : Measurable (fun x : E ↦ ((κ ^ n) x).real A) :=
        ENNReal.measurable_toReal.comp ((κ ^ n).measurable_coe hA)
      rw [measureReal_def, Measure.bind_apply hA (Kernel.aemeasurable _),
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
          hmA.aestronglyMeasurable]
      congr 1; refine lintegral_congr fun x ↦ ?_
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hm_int : Integrable (fun x : E ↦ ((κ ^ n) x).real A) μ₀ :=
      Integrable.of_bound
        (ENNReal.measurable_toReal.comp ((κ ^ n).measurable_coe hA)).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def, ← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
    have hsub_eq : ((κ ^ n) ∘ₘ μ₀).real A - π.real A =
        ∫ x, (((κ ^ n) x).real A - π.real A) ∂μ₀ := by
      rw [hcomp_eq, integral_sub hm_int (integrable_const _), integral_const, probReal_univ,
        one_smul]
    rw [hsub_eq]
    calc |∫ x, (((κ ^ n) x).real A - π.real A) ∂μ₀|
        ≤ ∫ x, |((κ ^ n) x).real A - π.real A| ∂μ₀ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x : E ↦ ((κ ^ n) x).real A - π.real A)
      _ ≤ ∫ x, dom n x ∂μ₀ := by
          refine integral_mono (hm_int.sub (integrable_const _)).abs (hdom_int n) fun x ↦ ?_
          have h1 := abs_measureReal_sub_le_probTvDist ((κ ^ n) x) π hA
          exact le_min (h1.trans (probTvDist_le_one _ _)) (h1.trans (hbd x n))
  · rw [show (⨆ (_ : MeasurableSet A), |((κ ^ n) ∘ₘ μ₀).real A - π.real A|) = 0 by simp [hA]]
    exact integral_nonneg fun x ↦ le_min zero_le_one (mul_nonneg (hM0 x) (pow_nonneg hr0.le n))

/-- Every geometrically ergodic Markov kernel satisfies `IsErgodicMarkovKernel`. -/
theorem isErgodicMarkovKernel_of_isGeometricallyErgodic {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hgeo : IsGeometricallyErgodic κ π) :
    IsErgodicMarkovKernel κ π :=
  isErgodicMarkovKernel_of_tendsto_probTvDist fun μ₀ _ ↦
    tendsto_probTvDist_pow_comp_of_isGeometricallyErgodic hgeo μ₀

/-- Every $L^{2+\varepsilon}(\pi)$ function on a probability space belongs to $L^2(\pi)$. -/
theorem memLp_two_of_memLp_two_add_pos {π : Measure E} [IsProbabilityMeasure π]
    {h : E → ℝ} {ε : ℝ} (hε : 0 < ε) (hh : MemLp h (ENNReal.ofReal (2 + ε)) π) :
    MemLp h 2 π := by
  refine hh.mono_exponent ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Aux

/-! ### Exponential $L^2(\pi)$ Contraction and the Poisson Equation -/

section PoissonEquation

private lemma norm_sq_Lp_eq_integral_sq {π : Measure E} (f : Lp ℝ 2 π) :
    ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂π := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1; ext x; simp [sq]

private lemma norm_markovOp_pow_le {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π) (n : ℕ) (f : Lp ℝ 2 π) :
    ‖((markovOp κ hinv) ^ n) f‖ ≤ ‖f‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (norm_markovOp_le hinv _).trans ih

/-- **Exponential $L^2(\pi)$ decay of the centered transition semigroup**: for a geometrically
ergodic kernel $\kappa$ with rate $r \in (0, 1)$ and $h \in L^{2+\varepsilon}(\pi)$ ($\varepsilon
> 0$), the centered $L^2(\pi)$ class $\bar h = h - \int h\,\mathrm{d}\pi$ satisfies
$\|P_\kappa^n \bar h\|_{L^2(\pi)} \le C\,\rho^n$ with
$\rho = r^{\varepsilon / (2(2+\varepsilon))} \in (0, 1)$. -/
theorem norm_markovOp_pow_centered_le {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hgeo : IsGeometricallyErgodic κ π)
    {h : E → ℝ} {ε : ℝ} (hε : 0 < ε) (hh : MemLp h (ENNReal.ofReal (2 + ε)) π) :
    let hinv : κ.Invariant π := hgeo.1
    let hbar : E → ℝ := fun x ↦ h x - ∫ y, h y ∂π
    let f₀ : Lp ℝ 2 π := ((memLp_two_of_memLp_two_add_pos hε hh).sub (memLp_const _)).toLp hbar
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ n : ℕ, ‖((markovOp κ hinv) ^ n) f₀‖ ≤ C * ρ ^ n := by
  obtain ⟨hinv, M, r, _, hM0, hMint, hr0, hr1, hbd⟩ := hgeo
  dsimp only
  let hbar : E → ℝ := fun x ↦ h x - ∫ y, h y ∂π
  have hhbar_p : MemLp hbar (ENNReal.ofReal (2 + ε)) π := hh.sub (memLp_const _)
  have hhbar_2 : MemLp hbar 2 π := memLp_two_of_memLp_two_add_pos hε hhbar_p
  let f₀ : Lp ℝ 2 π := hhbar_2.toLp hbar
  let g : E → ℝ := hhbar_p.aestronglyMeasurable.mk hbar
  have hg_m : Measurable g := hhbar_p.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : hbar =ᵐ[π] g := hhbar_p.aestronglyMeasurable.ae_eq_mk
  have hg_p : MemLp g (ENNReal.ofReal (2 + ε)) π := hhbar_p.ae_eq hg_ae
  have hg_2 : MemLp g 2 π := hhbar_2.ae_eq hg_ae
  have hg_mean : ∫ x, g x ∂π = 0 := by
    rw [← integral_congr_ae hg_ae]
    simp only [hbar]
    rw [integral_sub ((memLp_two_of_memLp_two_add_pos hε hh).integrable one_le_two)
      (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hf₀_eq : f₀ = hg_2.toLp g := Lp.ext <|
    (MemLp.coeFn_toLp hhbar_2).trans (hg_ae.trans (MemLp.coeFn_toLp hg_2).symm)
  have hgp_int : Integrable (fun x ↦ |g x| ^ (2 + ε)) π := by
    have h1 := hg_p.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 + ε), Real.norm_eq_abs] using h1
  let IM : ℝ := ∫ x, M x ∂π
  have hIM_nn : 0 ≤ IM := integral_nonneg hM0
  let Ip : ℝ := ∫ x, |g x| ^ (2 + ε) ∂π
  have hIp_nn : 0 ≤ Ip := integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  let ρ : ℝ := r ^ (ε / (2 * (2 + ε)))
  have hexp_pos : 0 < ε / (2 * (2 + ε)) := by positivity
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hr0 _
  have hρ1 : ρ < 1 := Real.rpow_lt_one hr0.le hr1 hexp_pos
  refine ⟨4 * Real.sqrt IM + Real.sqrt Ip, ρ, by positivity, hρ0, hρ1, fun n ↦ ?_⟩
  let T : ℝ := r ^ (-(n : ℝ) / (2 + ε))
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hr0 _
  let u : E → ℝ := fun x ↦ if |g x| ≤ T then g x else 0
  let v : E → ℝ := fun x ↦ if |g x| ≤ T then 0 else g x
  have hset_m : MeasurableSet {x : E | |g x| ≤ T} :=
    measurableSet_le (continuous_abs.measurable.comp hg_m) measurable_const
  have hu_m : Measurable u := Measurable.ite hset_m hg_m measurable_const
  have hv_m : Measurable v := Measurable.ite hset_m measurable_const hg_m
  have hu_bd : ∀ x, |u x| ≤ T := fun x ↦ by
    dsimp only [u]; split_ifs with h1
    · exact h1
    · simp [hT_pos.le]
  have hu_2 : MemLp u 2 π :=
    MemLp.of_bound hu_m.aestronglyMeasurable T (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hu_bd x)
  have hv_2 : MemLp v 2 π := by
    have hveq : v = fun x ↦ g x - u x := funext fun x ↦ by dsimp only [u, v]; split_ifs <;> ring
    rw [hveq]; exact hg_2.sub hu_2
  let c : ℝ := ∫ x, u x ∂π
  have hc_bd : |c| ≤ T := by
    calc |∫ x, u x ∂π| ≤ ∫ x, |u x| ∂π := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm u
      _ ≤ ∫ _ : E, T ∂π :=
          integral_mono (hu_2.integrable one_le_two).abs (integrable_const T) hu_bd
      _ = T := by rw [integral_const, probReal_univ, one_smul]
  let w : E → ℝ := fun x ↦ u x - c
  let tail : E → ℝ := fun x ↦ v x + c
  have hw_m : Measurable w := hu_m.sub measurable_const
  have hw_bd : ∀ x, |w x| ≤ 2 * T := fun x ↦ by
    calc |u x - c| ≤ |u x| + |c| := abs_sub _ _
      _ ≤ T + T := add_le_add (hu_bd x) hc_bd
      _ = 2 * T := by ring
  have hw_mean : ∫ x, w x ∂π = 0 := by
    simp only [w, c]
    rw [integral_sub (hu_2.integrable one_le_two) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hw_2 : MemLp w 2 π := hu_2.sub (memLp_const c)
  have htail_2 : MemLp tail 2 π := hv_2.add (memLp_const c)
  have hsplit_Lp : f₀ = hw_2.toLp w + htail_2.toLp tail := by
    rw [hf₀_eq]; refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp hg_2, Lp.coeFn_add (hw_2.toLp w) (htail_2.toLp tail),
      MemLp.coeFn_toLp hw_2, MemLp.coeFn_toLp htail_2] with x h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]
    dsimp only [w, tail, u, v]; split_ifs <;> ring
  have hbound_w : ‖((markovOp κ hinv) ^ n) (hw_2.toLp w)‖ ≤
      4 * Real.sqrt IM * (T * r ^ ((n : ℝ) / 2)) := by
    have hsq : ‖((markovOp κ hinv) ^ n) (hw_2.toLp w)‖ ^ 2 ≤
        (4 * T) ^ 2 * IM * r ^ n := by
      rw [norm_sq_Lp_eq_integral_sq]
      have hcoe := markovOp_pow_coeFn hinv n (hw_2.toLp w)
      have hpw : ∀ᵐ x ∂π, (((markovOp κ hinv) ^ n) (hw_2.toLp w) x) ^ 2 ≤
          (4 * T) ^ 2 * M x * r ^ n := by
        have hcomp_ae : ∀ᵐ x ∂π, ∀ᵐ y ∂((κ ^ n) x), (hw_2.toLp w : E → ℝ) y = w y :=
          Measure.ae_ae_of_ae_comp (by rw [(hinv.pow n).def]; exact MemLp.coeFn_toLp hw_2)
        filter_upwards [hcoe, hcomp_ae] with x hx hxy
        rw [hx, integral_congr_ae hxy]
        have habs : |∫ y, w y ∂((κ ^ n) x)| ≤ 4 * T * probTvDist ((κ ^ n) x) π := by
          have h1 := abs_integral_sub_integral_le_two_mul_probTvDist ((κ ^ n) x) π hw_m
            (by positivity : 0 ≤ 2 * T) (ae_of_all _ hw_bd) (ae_of_all _ hw_bd)
          rw [hw_mean, sub_zero] at h1
          linarith
        have htv_sq : probTvDist ((κ ^ n) x) π ^ 2 ≤ M x * r ^ n := by
          calc probTvDist ((κ ^ n) x) π ^ 2
              ≤ probTvDist ((κ ^ n) x) π := by
                nlinarith [probTvDist_nonneg ((κ ^ n) x) π, probTvDist_le_one ((κ ^ n) x) π]
            _ ≤ M x * r ^ n := hbd x n
        calc (∫ y, w y ∂((κ ^ n) x)) ^ 2 = |∫ y, w y ∂((κ ^ n) x)| ^ 2 := (sq_abs _).symm
          _ ≤ (4 * T * probTvDist ((κ ^ n) x) π) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (4 * T) ^ 2 * probTvDist ((κ ^ n) x) π ^ 2 := by ring
          _ ≤ (4 * T) ^ 2 * (M x * r ^ n) :=
              mul_le_mul_of_nonneg_left htv_sq (sq_nonneg _)
          _ = (4 * T) ^ 2 * M x * r ^ n := by ring
      have hdom_int : Integrable (fun x ↦ (4 * T) ^ 2 * M x * r ^ n) π :=
        (hMint.const_mul ((4 * T) ^ 2)).mul_const (r ^ n)
      calc ∫ x, (((markovOp κ hinv) ^ n) (hw_2.toLp w) x) ^ 2 ∂π
          ≤ ∫ x, (4 * T) ^ 2 * M x * r ^ n ∂π :=
            integral_mono_ae (Lp.memLp _).integrable_sq hdom_int hpw
        _ = (4 * T) ^ 2 * IM * r ^ n := by
            rw [integral_mul_const, integral_const_mul]
    have hrhs : (4 * Real.sqrt IM * (T * r ^ ((n : ℝ) / 2))) ^ 2 =
        (4 * T) ^ 2 * IM * r ^ n := by
      have hr2 : (r ^ ((n : ℝ) / 2)) ^ 2 = r ^ n := by
        rw [← Real.rpow_natCast (r ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hr0.le,
          show (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) by push_cast; ring, Real.rpow_natCast]
      calc (4 * Real.sqrt IM * (T * r ^ ((n : ℝ) / 2))) ^ 2
          = 16 * (Real.sqrt IM) ^ 2 * T ^ 2 * (r ^ ((n : ℝ) / 2)) ^ 2 := by ring
        _ = 16 * IM * T ^ 2 * r ^ n := by rw [Real.sq_sqrt hIM_nn, hr2]
        _ = (4 * T) ^ 2 * IM * r ^ n := by ring
    nlinarith [norm_nonneg (((markovOp κ hinv) ^ n) (hw_2.toLp w)),
      show 0 ≤ 4 * Real.sqrt IM * (T * r ^ ((n : ℝ) / 2)) by positivity]
  have hbound_tail : ‖((markovOp κ hinv) ^ n) (htail_2.toLp tail)‖ ≤
      Real.sqrt Ip * T ^ (-ε / 2) := by
    have hcontr : ‖((markovOp κ hinv) ^ n) (htail_2.toLp tail)‖ ≤ ‖htail_2.toLp tail‖ :=
      norm_markovOp_pow_le hinv n _
    have htail_sq : ‖htail_2.toLp tail‖ ^ 2 ≤ T ^ (-ε) * Ip := by
      have hnorm_eq : ‖htail_2.toLp tail‖ ^ 2 = ∫ x, (tail x) ^ 2 ∂π := by
        rw [norm_sq_Lp_eq_integral_sq]
        exact integral_congr_ae ((MemLp.coeFn_toLp htail_2).mono fun x hx ↦ by
          dsimp only; rw [hx])
      have hv_mean : ∫ x, v x ∂π = -c := by
        have hsum_uv : ∀ x, u x + v x = g x := fun x ↦ by dsimp only [u, v]; split_ifs <;> ring
        have h1 : (∫ x, u x ∂π) + ∫ x, v x ∂π = 0 := by
          rw [← integral_add (hu_2.integrable one_le_two) (hv_2.integrable one_le_two)]
          simpa only [hsum_uv] using hg_mean
        linarith
      have hvar_le : ∫ x, (tail x) ^ 2 ∂π ≤ ∫ x, (v x) ^ 2 ∂π := by
        have h1_int : Integrable (fun x ↦ (v x) ^ 2 + 2 * c * v x) π :=
          hv_2.integrable_sq.add ((hv_2.integrable one_le_two).const_mul (2 * c))
        have hexp : (fun x ↦ (tail x) ^ 2) = fun x ↦ ((v x) ^ 2 + 2 * c * v x) + c ^ 2 :=
          funext fun x ↦ by dsimp only [tail]; ring
        rw [hexp, integral_add h1_int (integrable_const (c ^ 2)),
          integral_add hv_2.integrable_sq ((hv_2.integrable one_le_two).const_mul (2 * c)),
          integral_const_mul, hv_mean, integral_const, probReal_univ, one_smul]
        nlinarith [sq_nonneg c]
      have hpt_v : ∀ x, (v x) ^ 2 ≤ T ^ (-ε) * |g x| ^ (2 + ε) := fun x ↦ by
        dsimp only [v]
        split_ifs with h1
        · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          exact mul_nonneg (Real.rpow_nonneg hT_pos.le _) (Real.rpow_nonneg (abs_nonneg _) _)
        · have hgt : T < |g x| := lt_of_not_ge h1
          have hgpos : 0 < |g x| := hT_pos.trans hgt
          calc (g x) ^ 2 = |g x| ^ (2 : ℝ) := by rw [← sq_abs, Real.rpow_two]
            _ = |g x| ^ (-ε) * |g x| ^ (2 + ε) := by
                rw [← Real.rpow_add hgpos]; congr 1; ring
            _ ≤ T ^ (-ε) * |g x| ^ (2 + ε) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hgpos.le _)
                rw [Real.rpow_neg hgpos.le, Real.rpow_neg hT_pos.le]
                exact inv_anti₀ (Real.rpow_pos_of_pos hT_pos _)
                  (Real.rpow_le_rpow hT_pos.le hgt.le hε.le)
      calc ‖htail_2.toLp tail‖ ^ 2 = ∫ x, (tail x) ^ 2 ∂π := hnorm_eq
        _ ≤ ∫ x, (v x) ^ 2 ∂π := hvar_le
        _ ≤ ∫ x, T ^ (-ε) * |g x| ^ (2 + ε) ∂π :=
            integral_mono hv_2.integrable_sq (hgp_int.const_mul _) hpt_v
        _ = T ^ (-ε) * Ip := integral_const_mul _ _
    have hrhs : (Real.sqrt Ip * T ^ (-ε / 2)) ^ 2 = T ^ (-ε) * Ip := by
      have hT2 : (T ^ (-ε / 2)) ^ 2 = T ^ (-ε) := by
        rw [← Real.rpow_natCast (T ^ (-ε / 2)) 2, ← Real.rpow_mul hT_pos.le]
        congr 1; push_cast; ring
      calc (Real.sqrt Ip * T ^ (-ε / 2)) ^ 2 = (Real.sqrt Ip) ^ 2 * (T ^ (-ε / 2)) ^ 2 := by ring
        _ = T ^ (-ε) * Ip := by rw [Real.sq_sqrt hIp_nn, hT2]; ring
    have hnorm_le : ‖htail_2.toLp tail‖ ≤ Real.sqrt Ip * T ^ (-ε / 2) := by
      nlinarith [norm_nonneg (htail_2.toLp tail),
        show 0 ≤ Real.sqrt Ip * T ^ (-ε / 2) by positivity]
    exact hcontr.trans hnorm_le
  have hexp1 : T * r ^ ((n : ℝ) / 2) = ρ ^ n := by
    dsimp only [T, ρ]
    rw [← Real.rpow_add hr0, ← Real.rpow_natCast (r ^ (ε / (2 * (2 + ε)))) n,
      ← Real.rpow_mul hr0.le]
    congr 1
    have hne : (2 + ε) ≠ 0 := by linarith
    field_simp [hne]; ring
  have hexp2 : T ^ (-ε / 2) = ρ ^ n := by
    dsimp only [T, ρ]
    rw [← Real.rpow_mul hr0.le, ← Real.rpow_natCast (r ^ (ε / (2 * (2 + ε)))) n,
      ← Real.rpow_mul hr0.le]
    congr 1
    have hne : (2 + ε) ≠ 0 := by linarith
    field_simp [hne]
  change ‖((markovOp κ hinv) ^ n) f₀‖ ≤ (4 * Real.sqrt IM + Real.sqrt Ip) * ρ ^ n
  rw [hsplit_Lp, map_add]
  calc ‖((markovOp κ hinv) ^ n) (hw_2.toLp w) + ((markovOp κ hinv) ^ n) (htail_2.toLp tail)‖
      ≤ ‖((markovOp κ hinv) ^ n) (hw_2.toLp w)‖ +
          ‖((markovOp κ hinv) ^ n) (htail_2.toLp tail)‖ := norm_add_le _ _
    _ ≤ 4 * Real.sqrt IM * (T * r ^ ((n : ℝ) / 2)) + Real.sqrt Ip * T ^ (-ε / 2) :=
        add_le_add hbound_w hbound_tail
    _ = (4 * Real.sqrt IM + Real.sqrt Ip) * ρ ^ n := by rw [hexp1, hexp2]; ring

/-- Inner-product representation of stationary lag-$k$ autocovariance:
$\gamma_k = \langle \bar h, P_\kappa^k \bar h \rangle_{L^2(\pi)}$. -/
private lemma stationaryAutocov_eq_inner_markovOp_pow {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hinv : κ.Invariant π) {h : E → ℝ}
    (hh : MemLp h 2 π) (k : ℕ) :
    let hbar : E → ℝ := fun x ↦ h x - ∫ y, h y ∂π
    let f₀ : Lp ℝ 2 π := (hh.sub (memLp_const _)).toLp hbar
    stationaryAutocov κ π h k = inner ℝ f₀ (((markovOp κ hinv) ^ k) f₀) := by
  dsimp only
  let hbar : E → ℝ := fun x ↦ h x - ∫ y, h y ∂π
  have hhbar_2 : MemLp hbar 2 π := hh.sub (memLp_const _)
  let f₀ : Lp ℝ 2 π := hhbar_2.toLp hbar
  have hmean0 : ∫ ω, h (ω 0) ∂(markovChainLaw π κ) = ∫ y, h y ∂π :=
    (hasLaw_eval_stationary hinv 0).integral_comp hh.aestronglyMeasurable
  have hmeank : ∫ ω, h (ω k) ∂(markovChainLaw π κ) = ∫ y, h y ∂π :=
    (hasLaw_eval_stationary hinv k).integral_comp hh.aestronglyMeasurable
  have hcov : stationaryAutocov κ π h k =
      ∫ ω, hbar (ω 0) * hbar (ω k) ∂(markovChainLaw π κ) := by
    rw [stationaryAutocov_def, covariance, hmean0, hmeank]
  have hprod_int : Integrable (fun p : E × E ↦ hbar p.1 * hbar p.2) (π ⊗ₘ (κ ^ k)) := by
    have h1 : MemLp (fun p : E × E ↦ hbar p.1) 2 (π ⊗ₘ (κ ^ k)) :=
      hhbar_2.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd π (κ ^ k)⟩
    have h2 : MemLp (fun p : E × E ↦ hbar p.2) 2 (π ⊗ₘ (κ ^ k)) :=
      hhbar_2.comp_measurePreserving ⟨measurable_snd,
        (Measure.snd_compProd π (κ ^ k)).trans (hinv.pow k).def⟩
    exact h1.integrable_mul h2
  have hpair := markovChainLaw_map_eval_zero_pair (κ := κ) π k
  have hmap_int : ∫ ω, hbar (ω 0) * hbar (ω k) ∂(markovChainLaw π κ) =
      ∫ x, hbar x * (∫ y, hbar y ∂((κ ^ k) x)) ∂π := by
    have h1 : ∫ ω, hbar (ω 0) * hbar (ω k) ∂(markovChainLaw π κ) =
        ∫ p, hbar p.1 * hbar p.2 ∂(π ⊗ₘ (κ ^ k)) := by
      rw [← hpair,
        integral_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply k)).aemeasurable
          (hpair.symm ▸ hprod_int.aestronglyMeasurable)]
    rw [h1, Measure.integral_compProd hprod_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact integral_const_mul (hbar x) _
  rw [hcov, hmap_int, L2.inner_def]
  refine integral_congr_ae ?_
  have hcomp_ae : ∀ᵐ x ∂π, ∀ᵐ y ∂((κ ^ k) x), (f₀ : E → ℝ) y = hbar y :=
    Measure.ae_ae_of_ae_comp (by rw [(hinv.pow k).def]; exact MemLp.coeFn_toLp hhbar_2)
  filter_upwards [MemLp.coeFn_toLp hhbar_2, markovOp_pow_coeFn hinv k f₀, hcomp_ae]
    with x hx1 hx2 hxy
  rw [hx1, hx2, integral_congr_ae hxy, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real, mul_comm]

/-- Under geometric ergodicity and $h \in L^{2+\varepsilon}(\pi)$ ($\varepsilon > 0$), the
stationary autocovariance series $\sum_{k=1}^\infty |\gamma_k|$ converges absolutely. -/
theorem summable_abs_stationaryAutocov_of_isGeometricallyErgodic {κ : Kernel E E}
    [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hgeo : IsGeometricallyErgodic κ π) {h : E → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hh : MemLp h (ENNReal.ofReal (2 + ε)) π) :
    Summable fun k : ℕ ↦ |stationaryAutocov κ π h (k + 1)| := by
  have hh2 : MemLp h 2 π := memLp_two_of_memLp_two_add_pos hε hh
  obtain ⟨C, ρ, hC, hρ0, hρ1, hdecay⟩ := norm_markovOp_pow_centered_le hgeo hε hh
  let hbar : E → ℝ := fun x ↦ h x - ∫ y, h y ∂π
  let f₀ : Lp ℝ 2 π := (hh2.sub (memLp_const _)).toLp hbar
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
    (((summable_geometric_of_lt_one hρ0.le hρ1).mul_left (‖f₀‖ * C)).comp_injective
      Nat.succ_injective)
  rw [stationaryAutocov_eq_inner_markovOp_pow hgeo.1 hh2 (k + 1)]
  calc |inner ℝ f₀ (((markovOp κ hgeo.1) ^ (k + 1)) f₀)|
      ≤ ‖f₀‖ * ‖((markovOp κ hgeo.1) ^ (k + 1)) f₀‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖f₀‖ * (C * ρ ^ (k + 1)) := mul_le_mul_of_nonneg_left (hdecay (k + 1)) (norm_nonneg _)
    _ = ‖f₀‖ * C * ρ ^ (k + 1) := by ring

/-- Core Poisson-equation and martingale-difference package for a geometrically ergodic chain:
existence of measurable $g, P_\kappa g \in L^2(\pi)$ solving $g - P_\kappa g = \bar h$
$\pi$-a.e., with $D_j(\omega) = g(\omega_{j+1}) - (P_\kappa g)(\omega_j)$ forming a stationary
$L^2$-martingale difference sequence of variance equal to `integratedAutocorrelationTime κ π h`. -/
private theorem exists_poisson_martingaleDiff {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hgeo : IsGeometricallyErgodic κ π)
    {h : E → ℝ} {ε : ℝ} (hε : 0 < ε) (hh : MemLp h (ENNReal.ofReal (2 + ε)) π) :
    ∃ (g Pg : E → ℝ),
      Measurable g ∧ Measurable Pg ∧ MemLp g 2 π ∧ MemLp Pg 2 π ∧
      (∀ x, Pg x = ∫ y, g y ∂(κ x)) ∧
      (∀ᵐ x ∂π, g x - Pg x = h x - ∫ y, h y ∂π) ∧
      (∀ j : ℕ, (markovChainLaw π κ)[fun ω ↦ g (ω (j + 1)) - Pg (ω j) | canonFiltration E j]
        =ᵐ[markovChainLaw π κ] 0) ∧
      ∫ ω, (g (ω 1) - Pg (ω 0)) ^ 2 ∂(markovChainLaw π κ) =
        integratedAutocorrelationTime κ π h := by
  have hinv : κ.Invariant π := hgeo.1
  have hh2 : MemLp h 2 π := memLp_two_of_memLp_two_add_pos hε hh
  obtain ⟨C, ρ, hC, hρ0, hρ1, hdecay⟩ := norm_markovOp_pow_centered_le hgeo hε hh
  let hbar : E → ℝ := fun x ↦ h x - ∫ y, h y ∂π
  have hhbar_2 : MemLp hbar 2 π := hh2.sub (memLp_const _)
  let f₀ : Lp ℝ 2 π := hhbar_2.toLp hbar
  let T : Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π := markovOp κ hinv
  have hsum_norm : Summable fun n : ℕ ↦ ‖(T ^ n) f₀‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdecay
      ((summable_geometric_of_lt_one hρ0.le hρ1).mul_left C)
  have hsum_T : Summable fun n : ℕ ↦ (T ^ n) f₀ := hsum_norm.of_norm
  let gLp : Lp ℝ 2 π := ∑' n : ℕ, (T ^ n) f₀
  have hTg : T gLp = ∑' n : ℕ, (T ^ (n + 1)) f₀ := by
    rw [T.map_tsum hsum_T]
    refine tsum_congr fun n ↦ by rw [pow_succ', mul_apply_eq_comp]
  have hpoisson : gLp - T gLp = f₀ := by
    have hsplit : gLp = f₀ + ∑' n : ℕ, (T ^ (n + 1)) f₀ := by
      simpa only [gLp, pow_zero, one_apply_eq_self] using hsum_T.tsum_eq_zero_add
    rw [hTg, hsplit]; abel
  let g : E → ℝ := (Lp.memLp gLp).aestronglyMeasurable.mk gLp
  have hg_sm : StronglyMeasurable g := (Lp.memLp gLp).aestronglyMeasurable.stronglyMeasurable_mk
  have hg_m : Measurable g := hg_sm.measurable
  have hg_ae : (gLp : E → ℝ) =ᵐ[π] g := (Lp.memLp gLp).aestronglyMeasurable.ae_eq_mk
  have hg_2 : MemLp g 2 π := (Lp.memLp gLp).ae_eq hg_ae
  let Pg : E → ℝ := fun x ↦ ∫ y, g y ∂(κ x)
  have hPg_sm : StronglyMeasurable Pg :=
    (hg_sm.comp_measurable measurable_snd).integral_kernel_prod_right'
  have hPg_m : Measurable Pg := hPg_sm.measurable
  have hPg_ae : (T gLp : E → ℝ) =ᵐ[π] Pg := by
    have hcomp_ae : ∀ᵐ x ∂π, ∀ᵐ y ∂(κ x), (gLp : E → ℝ) y = g y :=
      Measure.ae_ae_of_ae_comp (by rw [hinv.def]; exact hg_ae)
    filter_upwards [markovOp_coeFn hinv gLp, hcomp_ae] with x hx1 hxy
    rw [hx1, markovOpFun_def, integral_congr_ae hxy]
  have hPg_2 : MemLp Pg 2 π := (Lp.memLp (T gLp)).ae_eq hPg_ae
  have hpoisson_ae : ∀ᵐ x ∂π, g x - Pg x = hbar x := by
    have hsub_ae : ((gLp - T gLp : Lp ℝ 2 π) : E → ℝ) =ᵐ[π] (f₀ : E → ℝ) := by
      rw [hpoisson]
    filter_upwards [Lp.coeFn_sub gLp (T gLp), hg_ae, hPg_ae, hsub_ae, MemLp.coeFn_toLp hhbar_2]
      with x hsub hgx hPgx hEq hf₀x
    rw [← hgx, ← hPgx, ← Pi.sub_apply, ← hsub, hEq, hf₀x]
  let P : Measure (ℕ → E) := markovChainLaw π κ
  have hmart : ∀ j : ℕ,
      P[fun ω ↦ g (ω (j + 1)) - Pg (ω j) | canonFiltration E j] =ᵐ[P] 0 := fun j ↦ by
    have hD_int : Integrable (fun ω ↦ g (ω (j + 1)) - Pg (ω j)) P :=
      ((hasLaw_eval_stationary hinv (j + 1)).memLp_fun_comp hg_2).sub
        ((hasLaw_eval_stationary hinv j).memLp_fun_comp hPg_2) |>.integrable one_le_two
    have hg1_int : Integrable (fun ω ↦ g (ω (j + 1))) P :=
      ((hasLaw_eval_stationary hinv (j + 1)).memLp_fun_comp hg_2).integrable one_le_two
    have hPg0_int : Integrable (fun ω ↦ Pg (ω j)) P :=
      ((hasLaw_eval_stationary hinv j).memLp_fun_comp hPg_2).integrable one_le_two
    refine (ae_eq_condExp_of_forall_setIntegral_eq (canonFiltration E |>.le j) hD_int
      (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    rw [integral_zero, integral_sub hg1_int.integrableOn hPg0_int.integrableOn, eq_comm,
      sub_eq_zero]
    rcases hA with ⟨B, hB, rfl⟩
    let pref : (ℕ → E) → (Fin (j + 1) → E) := fun ω i ↦ ω i.1
    have hpref_m : Measurable pref := by fun_prop
    have hpair_law := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd π κ j
    let μB : Measure (Fin (j + 1) → E) := P.map pref
    let η : Kernel (Fin (j + 1) → E) (ℕ → E) :=
      κ.markovChainKernel.comap (fun w : Fin (j + 1) → E ↦ w (Fin.last j)) (measurable_pi_apply _)
    have hprod_g : Integrable (fun p : (Fin (j + 1) → E) × (ℕ → E) ↦ g (p.2 1)) (μB ⊗ₘ η) := by
      have h1 : Integrable (fun ω : ℕ → E ↦ g (((shift E)^[j] ω) 1)) P := by
        simpa only [shift_iterate_apply, add_comm 1 j] using hg1_int
      have h2 := (integrable_map_measure (μ := P)
        (f := fun ω : ℕ → E ↦ (pref ω, (shift E)^[j] ω))
        (g := fun p : (Fin (j + 1) → E) × (ℕ → E) ↦ g (p.2 1))
        (hg_m.comp ((measurable_pi_apply 1).comp measurable_snd)).aestronglyMeasurable
        (hpref_m.prodMk (measurable_shift_iterate j)).aemeasurable).mpr h1
      rwa [hpair_law] at h2
    have hL : ∫ ω in pref ⁻¹' B, g (ω (j + 1)) ∂P = ∫ w in B, Pg (w (Fin.last j)) ∂μB := by
      have h1 : ∫ ω in pref ⁻¹' B, g (ω (j + 1)) ∂P =
          ∫ p in B ×ˢ (univ : Set (ℕ → E)), g (p.2 1) ∂(μB ⊗ₘ η) := by
        have hpre_eq : pref ⁻¹' B =
            (fun ω : ℕ → E ↦ (pref ω, (shift E)^[j] ω)) ⁻¹' (B ×ˢ (univ : Set (ℕ → E))) := by
          ext ω; simp
        have hφ_m : Measurable (fun ω : ℕ → E ↦ (pref ω, (shift E)^[j] ω)) :=
          hpref_m.prodMk (measurable_shift_iterate j)
        rw [← hpair_law, Measure.restrict_map hφ_m (hB.prod MeasurableSet.univ),
          integral_map hφ_m.aemeasurable
            (f := fun p : (Fin (j + 1) → E) × (ℕ → E) ↦ g (p.2 1))
            (hg_m.comp ((measurable_pi_apply 1).comp measurable_snd)).aestronglyMeasurable,
          ← hpre_eq]
        refine setIntegral_congr_fun (hB.preimage hpref_m) fun ω _ ↦ ?_
        simp [shift_iterate_apply, add_comm]
      rw [h1, Measure.setIntegral_compProd hB MeasurableSet.univ hprod_g.integrableOn]
      refine setIntegral_congr_fun hB fun w _ ↦ ?_
      rw [setIntegral_univ]
      simp only [η, Kernel.comap_apply, Kernel.markovChainKernel_apply, Pg]
      have hlaw1 : (markovChainLaw (Measure.dirac (w (Fin.last j))) κ).map
          (fun u : ℕ → E ↦ u 1) = κ (w (Fin.last j)) := by
        rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable _)]
      rw [← hlaw1, integral_map (measurable_pi_apply 1).aemeasurable
        (hlaw1.symm ▸ hg_m.aestronglyMeasurable)]
    have hR : ∫ ω in pref ⁻¹' B, Pg (ω j) ∂P = ∫ w in B, Pg (w (Fin.last j)) ∂μB := by
      dsimp only [μB]
      rw [Measure.restrict_map hpref_m hB,
        integral_map hpref_m.aemeasurable
          (f := fun w : Fin (j + 1) → E ↦ Pg (w (Fin.last j)))
          (hPg_m.comp (measurable_pi_apply (Fin.last j))).aestronglyMeasurable]
      rfl
    exact hL.trans hR.symm
  have hvar_eq : ∫ ω, (g (ω 1) - Pg (ω 0)) ^ 2 ∂P = integratedAutocorrelationTime κ π h := by
    have hpair1 := markovChainLaw_map_eval_zero_pair (κ := κ) π 1
    rw [pow_one] at hpair1
    have hg1_2 : MemLp (fun ω : ℕ → E ↦ g (ω 1)) 2 P :=
      (hasLaw_eval_stationary hinv 1).memLp_fun_comp hg_2
    have hPg0_2 : MemLp (fun ω : ℕ → E ↦ Pg (ω 0)) 2 P :=
      (hasLaw_eval_stationary hinv 0).memLp_fun_comp hPg_2
    have hcross_prod : Integrable (fun p : E × E ↦ Pg p.1 * g p.2) (π ⊗ₘ κ) :=
      (hPg_2.comp_measurePreserving ⟨measurable_fst, Measure.fst_compProd π κ⟩).integrable_mul
        (hg_2.comp_measurePreserving ⟨measurable_snd, (Measure.snd_compProd π κ).trans hinv.def⟩)
    have hcross : ∫ ω, Pg (ω 0) * g (ω 1) ∂P = ∫ x, (Pg x) ^ 2 ∂π := by
      have h1 : ∫ ω, Pg (ω 0) * g (ω 1) ∂P = ∫ p, Pg p.1 * g p.2 ∂(π ⊗ₘ κ) := by
        rw [← hpair1,
          integral_map ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)).aemeasurable
            (hpair1.symm ▸ hcross_prod.aestronglyMeasurable)]
      rw [h1, Measure.integral_compProd hcross_prod]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_const_mul, sq]
    have hg1_sq : ∫ ω, (g (ω 1)) ^ 2 ∂P = ‖gLp‖ ^ 2 := by
      have h1 : ∫ ω, (g (ω 1)) ^ 2 ∂P = ∫ x, (g x) ^ 2 ∂π :=
        (hasLaw_eval_stationary hinv 1).integral_comp (hg_m.pow_const 2).aestronglyMeasurable
      rw [h1, norm_sq_Lp_eq_integral_sq]
      exact (integral_congr_ae (hg_ae.mono fun x hx ↦ by rw [hx])).symm
    have hPg0_sq_π : ∫ ω, (Pg (ω 0)) ^ 2 ∂P = ∫ x, (Pg x) ^ 2 ∂π :=
      (hasLaw_eval_stationary hinv 0).integral_comp (hPg_m.pow_const 2).aestronglyMeasurable
    have hPg0_sq : ∫ ω, (Pg (ω 0)) ^ 2 ∂P = ‖T gLp‖ ^ 2 := by
      rw [hPg0_sq_π, norm_sq_Lp_eq_integral_sq]
      exact (integral_congr_ae (hPg_ae.mono fun x hx ↦ by rw [hx])).symm
    have hDsq : ∫ ω, (g (ω 1) - Pg (ω 0)) ^ 2 ∂P = ‖gLp‖ ^ 2 - ‖T gLp‖ ^ 2 := by
      have hmul_int : Integrable (fun ω : ℕ → E ↦ 2 * (Pg (ω 0) * g (ω 1))) P :=
        (hPg0_2.integrable_mul hg1_2).const_mul 2
      have hsub_int : Integrable (fun ω : ℕ → E ↦ (g (ω 1)) ^ 2 - 2 * (Pg (ω 0) * g (ω 1))) P :=
        hg1_2.integrable_sq.sub hmul_int
      have hexp : (fun ω : ℕ → E ↦ (g (ω 1) - Pg (ω 0)) ^ 2) =
          fun ω ↦ ((g (ω 1)) ^ 2 - 2 * (Pg (ω 0) * g (ω 1))) + (Pg (ω 0)) ^ 2 :=
        funext fun ω ↦ by ring
      rw [hexp, integral_add hsub_int hPg0_2.integrable_sq,
        integral_sub hg1_2.integrable_sq hmul_int,
        integral_const_mul, hcross, hg1_sq, ← hPg0_sq_π, hPg0_sq]
      ring
    have hhilb : ‖gLp‖ ^ 2 - ‖T gLp‖ ^ 2 = inner ℝ f₀ f₀ + 2 * inner ℝ f₀ (T gLp) := by
      have hg_eq : gLp = f₀ + T gLp := eq_add_of_sub_eq hpoisson
      have hnorm : ‖gLp‖ ^ 2 = ‖f₀‖ ^ 2 + 2 * inner ℝ f₀ (T gLp) + ‖T gLp‖ ^ 2 := by
        conv_lhs => rw [hg_eq]
        rw [norm_add_sq_real]
      rw [hnorm, real_inner_self_eq_norm_sq]; ring
    have htsum_inner : inner ℝ f₀ (T gLp) = ∑' k : ℕ, stationaryAutocov κ π h (k + 1) := by
      rw [hTg]
      have hsum_succ : Summable fun k : ℕ ↦ (T ^ (k + 1)) f₀ :=
        hsum_T.comp_injective Nat.succ_injective
      have hcont := (innerSL ℝ f₀).map_tsum hsum_succ
      simpa only [innerSL_apply_apply,
        stationaryAutocov_eq_inner_markovOp_pow hinv hh2] using hcont
    rw [hDsq, hhilb, htsum_inner, integratedAutocorrelationTime_def]
    have h0 : inner ℝ f₀ f₀ = stationaryAutocov κ π h 0 := by
      simpa only [pow_zero, one_apply_eq_self] using
        (stationaryAutocov_eq_inner_markovOp_pow hinv hh2 0).symm
    rw [h0]
  exact ⟨g, Pg, hg_m, hPg_m, hg_2, hPg_2, fun _ ↦ rfl, hpoisson_ae, hmart, hvar_eq⟩

/-- Nonnegativity of the integrated autocorrelation time $\tau^2 \ge 0$ for a geometrically
ergodic Markov chain and $h \in L^{2+\varepsilon}(\pi)$. -/
theorem integratedAutocorrelationTime_nonneg_of_isGeometricallyErgodic {κ : Kernel E E}
    [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hgeo : IsGeometricallyErgodic κ π) {h : E → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hh : MemLp h (ENNReal.ofReal (2 + ε)) π) :
    0 ≤ integratedAutocorrelationTime κ π h := by
  obtain ⟨g, Pg, _, _, _, _, _, _, _, hvar⟩ := exists_poisson_martingaleDiff hgeo hε hh
  rw [← hvar]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end PoissonEquation

/-! ### Theorem A.11 (`thm:CLT`): Central Limit Theorem for Geometrically Ergodic Chains -/

section CentralLimitTheorem

/-- **Theorem A.11 (`thm:CLT`, characteristic-function form in stationarity)**:
under geometric ergodicity and $h \in L^{2+\varepsilon}(\pi)$ ($\varepsilon > 0$), the
characteristic function of the scaled ergodic error
$\sqrt{N}\bigl(\frac{1}{N}\sum_{n=1}^N h(X_n) - \int h\,\mathrm{d}\pi\bigr)$ under
`markovChainLaw π κ` converges pointwise to that of $\mathcal{N}(0, \tau^2)$. -/
theorem geometricallyErgodic_markovChain_clt_charFun_stationary {κ : Kernel E E}
    [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hgeo : IsGeometricallyErgodic κ π) {h : E → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hh : MemLp h (ENNReal.ofReal (2 + ε)) π) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ charFun ((markovChainLaw π κ).map fun ω : ℕ → E ↦
        Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1)) -
          ∫ x, h x ∂π)) t)
      atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal (integratedAutocorrelationTime κ π h))) t)) := by
  have hinv : κ.Invariant π := hgeo.1
  have hh2 : MemLp h 2 π := memLp_two_of_memLp_two_add_pos hε hh
  obtain ⟨g, Pg, hg_m, hPg_m, hg_2, hPg_2, _, hpoisson_ae, hmart, hvar_eq⟩ :=
    exists_poisson_martingaleDiff hgeo hε hh
  let P : Measure (ℕ → E) := markovChainLaw π κ
  let D : ℕ → (ℕ → E) → ℝ := fun j ω ↦ g (ω (j + 1)) - Pg (ω j)
  have hD_shift : ∀ j ω, D j ω = D 0 ((shift E)^[j] ω) := fun j ω ↦ by
    simp [D, shift_iterate_apply, add_comm]
  have hD_m : ∀ j, Measurable (D j) := fun j ↦
    (hg_m.comp (measurable_pi_apply (j + 1))).sub (hPg_m.comp (measurable_pi_apply j))
  have hD_2 : ∀ j, MemLp (D j) 2 P := fun j ↦
    ((hasLaw_eval_stationary hinv (j + 1)).memLp_fun_comp hg_2).sub
      ((hasLaw_eval_stationary hinv j).memLp_fun_comp hPg_2)
  have hτ_nn : 0 ≤ integratedAutocorrelationTime κ π h :=
    integratedAutocorrelationTime_nonneg_of_isGeometricallyErgodic hgeo hε hh
  let v : ℝ≥0 := Real.toNNReal (integratedAutocorrelationTime κ π h)
  have hv_coe : (v : ℝ) = integratedAutocorrelationTime κ π h := Real.coe_toNNReal _ hτ_nn
  let ξ : ℕ → ℕ → (ℕ → E) → ℝ := fun n j ω ↦ D j ω / Real.sqrt (n : ℝ)
  have hξ_eq : ∀ n j, ξ n j = fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * D j ω := fun n j ↦
    funext fun ω ↦ by simp only [ξ, div_eq_inv_mul]
  have hξ_2 : ∀ n j, MemLp (ξ n j) 2 P := fun n j ↦ by
    rw [hξ_eq n j]; exact (hD_2 j).const_mul _
  have hξ_mda : IsMartingaleDiffArray ξ (fun _ ↦ canonFiltration E) (fun n ↦ n) (fun _ ↦ P) := by
    rw [isMartingaleDiffArray_iff]
    intro n j _
    refine ⟨?_, hξ_2 n j, (hξ_2 n j).integrable one_le_two, ?_⟩
    · have h1 : StronglyMeasurable[canonFiltration E (j + 1)] (fun ω : ℕ → E ↦ g (ω (j + 1))) :=
        hg_m.stronglyMeasurable.comp_measurable (measurable_eval_canonFiltration le_rfl)
      have h2 : StronglyMeasurable[canonFiltration E (j + 1)] (fun ω : ℕ → E ↦ Pg (ω j)) :=
        hPg_m.stronglyMeasurable.comp_measurable (measurable_eval_canonFiltration (Nat.le_succ j))
      rw [hξ_eq n j]
      exact (h1.sub h2).const_mul _
    · rw [hξ_eq n j]
      exact (condExp_smul (Real.sqrt (n : ℝ))⁻¹ (D j) (canonFiltration E j)).trans
        ((hmart j).mono fun ω hω ↦ by dsimp only [P, D]; simp [hω])
  have herg : IsErgodicMarkovKernel κ π := isErgodicMarkovKernel_of_isGeometricallyErgodic hgeo
  have hshift_erg : Ergodic (shift E) P :=
    ergodic_shift_markovChainLaw_of_isErgodicMarkovKernel herg
  have hQV_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, ξ n j ω ^ 2) atTop
      (𝓝 (v : ℝ)) := by
    have hD0_sq_int : Integrable (fun ω ↦ D 0 ω ^ 2) P := (hD_2 0).integrable_sq
    filter_upwards [hshift_erg.ae_tendsto_birkhoffAverage_integral hD0_sq_int] with ω hω
    rw [hvar_eq, ← hv_coe] at hω
    refine hω.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [birkhoffAverage, birkhoffSum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [ξ]
    rw [hD_shift j ω, div_pow, Real.sq_sqrt hn_pos.le, div_eq_inv_mul]
  have hQV_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P.real {ω | η ≤ |(∑ j ∈ Finset.range n, ξ n j ω ^ 2) - (v : ℝ)|})
        atTop (𝓝 0) := fun η hη ↦
    tendsto_measureReal_abs_sub_ge_of_ae_tendsto
      (fun n ↦ Finset.measurable_sum _ fun j _ ↦ ((hD_m j).div_const _).pow_const 2) hQV_ae hη
  have hmax_bdd : ∃ B : ℝ, ∀ n : ℕ,
      ∫ ω, (Finset.range n).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P ≤ B := by
    refine ⟨(v : ℝ), fun n ↦ ?_⟩
    cases n with
    | zero => simp [hv_coe, hτ_nn]
    | succ m =>
      have hfold_le : ∀ ω, (Finset.range (m + 1)).fold max (0 : ℝ) (fun j ↦ ξ (m + 1) j ω ^ 2) ≤
          ∑ j ∈ Finset.range (m + 1), ξ (m + 1) j ω ^ 2 := fun ω ↦ by
        suffices ∀ s : Finset ℕ, (∀ j ∈ s, 0 ≤ ξ (m + 1) j ω ^ 2) →
            s.fold max (0 : ℝ) (fun j ↦ ξ (m + 1) j ω ^ 2) ≤ ∑ j ∈ s, ξ (m + 1) j ω ^ 2 from
          this _ fun _ _ ↦ sq_nonneg _
        intro s hs; induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.fold_insert_idem, Finset.sum_insert ha]
          have ha0 : 0 ≤ ξ (m + 1) a ω ^ 2 := hs a (Finset.mem_insert_self a s)
          have hs0 : 0 ≤ ∑ j ∈ s, ξ (m + 1) j ω ^ 2 :=
            Finset.sum_nonneg fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
          exact max_le (le_add_of_nonneg_right hs0)
            ((ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)).trans (le_add_of_nonneg_left ha0))
      have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (m + 1), ξ (m + 1) j ω ^ 2) P :=
        integrable_finsetSum _ fun j _ ↦ (hξ_2 (m + 1) j).integrable_sq
      have hfold_m : Measurable (fun ω ↦ (Finset.range (m + 1)).fold max (0 : ℝ)
          (fun j ↦ ξ (m + 1) j ω ^ 2)) := by
        suffices ∀ s : Finset ℕ,
            Measurable (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ ξ (m + 1) j ω ^ 2)) from this _
        intro s; induction s using Finset.induction with
        | empty => simp
        | insert a s _ ih =>
          have heq : (fun ω ↦ (insert a s).fold max (0 : ℝ) (fun j ↦ ξ (m + 1) j ω ^ 2)) =
              fun ω ↦ max (ξ (m + 1) a ω ^ 2) (s.fold max (0 : ℝ) (fun j ↦ ξ (m + 1) j ω ^ 2)) :=
            funext fun _ ↦ Finset.fold_insert_idem
          rw [heq]; exact (((hD_m a).div_const _).pow_const 2).max ih
      have hfold_int : Integrable (fun ω ↦ (Finset.range (m + 1)).fold max (0 : ℝ)
          (fun j ↦ ξ (m + 1) j ω ^ 2)) P :=
        hsum_int.mono' hfold_m.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg]
          · exact hfold_le ω
          · clear hfold_le; induction Finset.range (m + 1) using Finset.induction with
            | empty => simp
            | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih)
      have hstep : ∀ j, ∫ ω, D j ω ^ 2 ∂P = (v : ℝ) := fun j ↦ by
        have hlaw_j : HasLaw (shift E)^[j] P P :=
          ⟨(measurable_shift_iterate j).aemeasurable,
            ((measurePreserving_shift_stationary hinv).iterate j).map_eq⟩
        have hcomp : ∫ ω, D 0 ((shift E)^[j] ω) ^ 2 ∂P = ∫ ω, D 0 ω ^ 2 ∂P :=
          hlaw_j.integral_comp ((hD_m 0).pow_const 2).aestronglyMeasurable
        have hD0_v : ∫ ω, D 0 ω ^ 2 ∂P = (v : ℝ) := by
          rw [hv_coe]; exact hvar_eq
        simpa only [← hD_shift j] using hcomp.trans hD0_v
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      calc ∫ ω, (Finset.range (m + 1)).fold max (0 : ℝ) (fun j ↦ ξ (m + 1) j ω ^ 2) ∂P
          ≤ ∫ ω, ∑ j ∈ Finset.range (m + 1), ξ (m + 1) j ω ^ 2 ∂P :=
            integral_mono hfold_int hsum_int hfold_le
        _ = ∑ j ∈ Finset.range (m + 1), ∫ ω, ξ (m + 1) j ω ^ 2 ∂P :=
            integral_finsetSum _ fun j _ ↦ (hξ_2 (m + 1) j).integrable_sq
        _ = ∑ _j ∈ Finset.range (m + 1), (v : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [ξ, div_pow, Real.sq_sqrt hpos.le, integral_div, hstep j]
        _ = (v : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']
  have hmax_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P.real {ω | η ≤ (Finset.range n).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0) := fun η hη ↦ by
    let tailInt : ℕ → ℝ := fun n ↦
      (η ^ 2)⁻¹ * ∫ ω, ({ω' | η ^ 2 * (n : ℝ) ≤ D 0 ω' ^ 2}).indicator
        (fun ω' ↦ D 0 ω' ^ 2) ω ∂P
    have htail_lim : Tendsto tailInt atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ∫ ω, ({ω' | η ^ 2 * (n : ℝ) ≤ D 0 ω' ^ 2}).indicator
          (fun ω' ↦ D 0 ω' ^ 2) ω ∂P) atTop (𝓝 0) := by
        rw [← integral_zero (μ := P) (G := ℝ)]
        refine tendsto_integral_of_dominated_convergence (fun ω ↦ D 0 ω ^ 2)
          (fun n ↦ (((hD_m 0).pow_const 2).indicator
            (measurableSet_le measurable_const ((hD_m 0).pow_const 2))).aestronglyMeasurable)
          (hD_2 0).integrable_sq
          (fun n ↦ ae_of_all _ fun ω ↦ by
            by_cases h1 : η ^ 2 * (n : ℝ) ≤ D 0 ω ^ 2
            · rw [Set.indicator_of_mem h1, Real.norm_of_nonneg (sq_nonneg _)]
            · rw [Set.indicator_of_notMem h1, norm_zero]; exact sq_nonneg _)
          (ae_of_all _ fun ω ↦ ?_)
        obtain ⟨N, hN⟩ := exists_nat_gt (D 0 ω ^ 2 / η ^ 2)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hlt : D 0 ω ^ 2 < η ^ 2 * (n : ℝ) := by
          have h1 : D 0 ω ^ 2 / η ^ 2 < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
          linarith [(div_lt_iff₀ (sq_pos_of_pos hη)).mp h1]
        dsimp only
        exact (Set.indicator_of_notMem
          (show ω ∉ {ω' : ℕ → E | η ^ 2 * (n : ℝ) ≤ D 0 ω' ^ 2} from not_le_of_gt hlt) _).symm
      simpa only [tailInt, mul_zero] using h0.const_mul (η ^ 2)⁻¹
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) htail_lim
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsub : {ω | η ≤ (Finset.range n).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)} ⊆
        ⋃ j ∈ Finset.range n, {ω | η ≤ |ξ n j ω|} := fun ω hω ↦ by
      by_contra hnot
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
      have hlt : (Finset.range n).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|) < η := by
        suffices ∀ s : Finset ℕ, (∀ j ∈ s, |ξ n j ω| < η) →
            s.fold max (0 : ℝ) (fun j ↦ |ξ n j ω|) < η from this _ hnot
        intro s hs; induction s using Finset.induction with
        | empty => simpa using hη
        | insert a s _ ih =>
          rw [Finset.fold_insert_idem]
          exact max_lt (hs a (Finset.mem_insert_self a s))
            (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      exact not_lt_of_ge hω hlt
    have hunion : P.real {ω | η ≤ (Finset.range n).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)} ≤
        ∑ j ∈ Finset.range n, P.real {ω | η ≤ |ξ n j ω|} :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
    have hsame : ∀ j, P.real {ω | η ≤ |ξ n j ω|} =
        P.real {ω | η ^ 2 * (n : ℝ) ≤ D 0 ω ^ 2} := fun j ↦ by
      have hset : {ω | η ≤ |ξ n j ω|} = (shift E)^[j] ⁻¹' {ω | η ^ 2 * (n : ℝ) ≤ D 0 ω ^ 2} := by
        ext ω
        simp only [mem_ofPred_eq, mem_preimage, ξ, abs_div, abs_of_pos (Real.sqrt_pos.mpr hn_pos),
          le_div_iff₀ (Real.sqrt_pos.mpr hn_pos), hD_shift j ω]
        constructor <;> intro h1
        · have h2 := pow_le_pow_left₀ (mul_nonneg hη.le (Real.sqrt_nonneg _)) h1 2
          rwa [mul_pow, Real.sq_sqrt hn_pos.le, sq_abs] at h2
        · nlinarith [abs_nonneg (D 0 ((shift E)^[j] ω)), sq_abs (D 0 ((shift E)^[j] ω)),
            mul_nonneg hη.le (Real.sqrt_nonneg (n : ℝ)),
            show (η * Real.sqrt (n : ℝ)) ^ 2 = η ^ 2 * (n : ℝ) by
              rw [mul_pow, Real.sq_sqrt hn_pos.le]]
      rw [hset, measureReal_def,
        ← Measure.map_apply (measurable_shift_iterate j)
          (measurableSet_le measurable_const ((hD_m 0).pow_const 2)),
        (measurePreserving_shift_stationary hinv).iterate j |>.map_eq, ← measureReal_def]
    have hmarkov : (n : ℝ) * P.real {ω | η ^ 2 * (n : ℝ) ≤ D 0 ω ^ 2} ≤ tailInt n := by
      let A : Set (ℕ → E) := {ω | η ^ 2 * (n : ℝ) ≤ D 0 ω ^ 2}
      have hAm : MeasurableSet A := measurableSet_le measurable_const ((hD_m 0).pow_const 2)
      have hle : η ^ 2 * (n : ℝ) * P.real A ≤
          ∫ ω, A.indicator (fun ω' ↦ D 0 ω' ^ 2) ω ∂P := by
        calc η ^ 2 * (n : ℝ) * P.real A
            = ∫ ω, A.indicator (fun _ ↦ η ^ 2 * (n : ℝ)) ω ∂P := by
                rw [integral_indicator_const _ hAm, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω, A.indicator (fun ω' ↦ D 0 ω' ^ 2) ω ∂P :=
              integral_mono ((integrable_const _).indicator hAm)
                ((hD_2 0).integrable_sq.indicator hAm) fun ω ↦ by
                  by_cases hω : ω ∈ A
                  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]; exact hω
                  · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω]
      dsimp only [tailInt]
      rw [← div_eq_inv_mul, le_div_iff₀' (sq_pos_of_pos hη)]
      linarith
    calc P.real {ω | η ≤ (Finset.range n).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)}
        ≤ ∑ j ∈ Finset.range n, P.real {ω | η ≤ |ξ n j ω|} := hunion
      _ = (n : ℝ) * P.real {ω | η ^ 2 * (n : ℝ) ≤ D 0 ω ^ 2} := by
          simp_rw [hsame]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ tailInt n := hmarkov
  have hclt_D := hξ_mda.tendsto_integral_exp_I_mul_sum_of_optQuadVar hmax_prob hQV_prob hmax_bdd t
  have hgauss : charFun (gaussianReal 0 v) t = Complex.exp (-(v : ℝ) * t ^ 2 / 2) := by
    rw [charFun_gaussianReal]; simp [neg_div]
  rw [hgauss]
  let Z : ℕ → (ℕ → E) → ℝ := fun N ω ↦
    Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1)) - ∫ x, h x ∂π)
  have hZ_meas : ∀ N, AEMeasurable (Z N) P := fun N ↦
    aemeasurable_const.mul ((aemeasurable_const.mul
      (Finset.aemeasurable_fun_sum _ fun n _ ↦
        ((hasLaw_eval_stationary hinv (n + 1)).memLp_fun_comp hh2).aemeasurable)).sub
      aemeasurable_const)
  have hZ_ae : ∀ N : ℕ, 0 < N →
      Z N =ᵐ[P] fun ω ↦ (∑ j ∈ Finset.range N, ξ N j ω) +
        (Pg (ω 0) - Pg (ω N)) / Real.sqrt (N : ℝ) := fun N hN ↦ by
    have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, g (ω k) - Pg (ω k) = h (ω k) - ∫ x, h x ∂π := by
      rw [ae_all_iff]
      intro k
      have hlaw := hasLaw_eval_stationary hinv k
      exact ae_of_ae_map (measurable_pi_apply k).aemeasurable
        (by rw [hlaw.map_eq]; exact hpoisson_ae)
    filter_upwards [hall] with ω hω
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have htel : ∑ j ∈ Finset.range N, (h (ω (j + 1)) - ∫ x, h x ∂π) =
        (∑ j ∈ Finset.range N, D j ω) + (Pg (ω 0) - Pg (ω N)) := by
      have h1 : ∑ j ∈ Finset.range N, (h (ω (j + 1)) - ∫ x, h x ∂π) =
          ∑ j ∈ Finset.range N, (g (ω (j + 1)) - Pg (ω (j + 1))) :=
        Finset.sum_congr rfl fun j _ ↦ (hω (j + 1)).symm
      rw [h1]
      have h2 : ∑ j ∈ Finset.range N, (g (ω (j + 1)) - Pg (ω (j + 1))) -
          ∑ j ∈ Finset.range N, (g (ω (j + 1)) - Pg (ω j)) =
          ∑ j ∈ Finset.range N, (Pg (ω j) - Pg (ω (j + 1))) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have h3 : ∑ j ∈ Finset.range N, (Pg (ω j) - Pg (ω (j + 1))) = Pg (ω 0) - Pg (ω N) :=
        Finset.sum_range_sub' (fun j ↦ Pg (ω j)) N
      dsimp only [D]; linarith
    have hZ_eq : Z N ω = (∑ j ∈ Finset.range N, (h (ω (j + 1)) - ∫ x, h x ∂π)) /
        Real.sqrt (N : ℝ) := by
      dsimp only [Z]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hN_pos.ne', hsqN]
      rw [Real.sq_sqrt hN_pos.le]
    rw [hZ_eq, htel, add_div, Finset.sum_div]
  have hdiff_lim : Tendsto (fun N : ℕ ↦
      (∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂P) -
        ∫ ω, Complex.exp (Complex.I * t * ∑ j ∈ Finset.range N, ξ N j ω) ∂P) atTop (𝓝 0) := by
    have hrem : Tendsto (fun N : ℕ ↦
        |t| * (2 * ∫ x, |Pg x| ∂π) / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
      have hinv_sqrt : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa only [div_eq_mul_inv, mul_zero] using hinv_sqrt.const_mul (|t| * (2 * ∫ x, |Pg x| ∂π))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩) hrem
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hint1 : Integrable (fun ω ↦ Complex.exp (Complex.I * t * Z N ω)) P :=
      Integrable.of_bound
        (Complex.continuous_exp.measurable.comp_aemeasurable
          (aemeasurable_const.mul (Complex.continuous_ofReal.measurable.comp_aemeasurable
            (hZ_meas N)))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
              rw [norm_exp_I_mul_eq_one])
    have hint2 : Integrable (fun ω ↦
        Complex.exp (Complex.I * t * ∑ j ∈ Finset.range N, ξ N j ω)) P :=
      Integrable.of_bound
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (Finset.measurable_sum _ fun j _ ↦ (hD_m j).div_const _)))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by rw [norm_exp_I_mul_eq_one])
    rw [← integral_sub hint1 hint2]
    have hPg_int : Integrable (fun x ↦ |Pg x|) π := (hPg_2.integrable one_le_two).abs
    have hbound_int : Integrable (fun ω ↦ |t| * ((|Pg (ω 0)| + |Pg (ω N)|) /
        Real.sqrt (N : ℝ))) P :=
      ((((hasLaw_eval_stationary hinv 0).integrable_fun_comp hPg_int).add
        ((hasLaw_eval_stationary hinv N).integrable_fun_comp hPg_int)).div_const _).const_mul _
    have hPg0_int : ∫ ω, |Pg (ω 0)| ∂P = ∫ x, |Pg x| ∂π :=
      (hasLaw_eval_stationary hinv 0).integral_comp hPg_int.aestronglyMeasurable
    have hPgN_int : ∫ ω, |Pg (ω N)| ∂P = ∫ x, |Pg x| ∂π :=
      (hasLaw_eval_stationary hinv N).integral_comp hPg_int.aestronglyMeasurable
    calc ‖∫ ω, (Complex.exp (Complex.I * t * Z N ω) -
            Complex.exp (Complex.I * t * ∑ j ∈ Finset.range N, ξ N j ω)) ∂P‖
        ≤ ∫ ω, ‖Complex.exp (Complex.I * t * Z N ω) -
            Complex.exp (Complex.I * t * ∑ j ∈ Finset.range N, ξ N j ω)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |t| * ((|Pg (ω 0)| + |Pg (ω N)|) / Real.sqrt (N : ℝ)) ∂P := by
          refine integral_mono_ae (hint1.sub hint2).norm hbound_int ?_
          filter_upwards [hZ_ae N hN] with ω hω
          refine (norm_exp_I_mul_sub_le t (Z N ω) _).trans ?_
          rw [hω, add_sub_cancel_left, abs_div, abs_of_pos (Real.sqrt_pos.mpr hN_pos)]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (abs_sub _ _) (Real.sqrt_nonneg _)) (abs_nonneg t)
      _ = |t| * (2 * ∫ x, |Pg x| ∂π) / Real.sqrt (N : ℝ) := by
          rw [integral_const_mul, integral_div,
            integral_add ((hasLaw_eval_stationary hinv 0).integrable_fun_comp hPg_int)
              ((hasLaw_eval_stationary hinv N).integrable_fun_comp hPg_int),
            hPg0_int, hPgN_int]
          ring
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂P) atTop
      (𝓝 (Complex.exp (-(v : ℝ) * t ^ 2 / 2))) := by
    simpa only [sub_add_cancel, zero_add] using hdiff_lim.add hclt_D
  refine hsum_lim.congr fun N ↦ ?_
  rw [charFun_apply_real, integral_map (hZ_meas N) (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring_nf)

/-- **Theorem A.11 (`thm:CLT`, weak-convergence form in stationarity)**:
under geometric ergodicity and $h \in L^{2+\varepsilon}(\pi)$ ($\varepsilon > 0$), the law of
$\sqrt{N}\bigl(\frac{1}{N}\sum_{n=1}^N h(X_n) - \int h\,\mathrm{d}\pi\bigr)$ under
`markovChainLaw π κ` converges weakly in `ProbabilityMeasure ℝ` to $\mathcal{N}(0, \tau^2)$. -/
theorem geometricallyErgodic_markovChain_clt_stationary {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hgeo : IsGeometricallyErgodic κ π)
    {h : E → ℝ} {ε : ℝ} (hε : 0 < ε) (hh : MemLp h (ENNReal.ofReal (2 + ε)) π) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N : ℕ ↦ ⟨(markovChainLaw π κ).map fun ω : ℕ → E ↦
          Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1)) - ∫ x, h x ∂π),
        (Measure.isProbabilityMeasure_map_iff
          (aemeasurable_const.mul ((aemeasurable_const.mul
            (Finset.aemeasurable_fun_sum _ fun n _ ↦
              ((⟨(measurable_pi_apply (n + 1)).aemeasurable, by
                  rw [Measure.markovChainLaw_map_eval, hgeo.1.pow_comp]⟩ :
                HasLaw (fun ω : ℕ → E ↦ ω (n + 1)) π (markovChainLaw π κ)).memLp_fun_comp
                (memLp_two_of_memLp_two_add_pos hε hh)).aemeasurable)).sub
            aemeasurable_const))).mpr inferInstance⟩)
      atTop
      (𝓝 ⟨gaussianReal 0 (Real.toNNReal (integratedAutocorrelationTime κ π h)), inferInstance⟩) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    geometricallyErgodic_markovChain_clt_charFun_stationary hgeo hε hh t

/-- **Theorem A.11 (`thm:CLT`, characteristic-function form for arbitrary initial distribution)**:
for any initial probability distribution $\mu_0$ and measurable $h \in L^{2+\varepsilon}(\pi)$,
the characteristic function of the scaled ergodic error under `markovChainLaw μ₀ κ` converges
pointwise to that of $\mathcal{N}(0, \tau^2)$. -/
theorem geometricallyErgodic_markovChain_clt_charFun {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hgeo : IsGeometricallyErgodic κ π)
    {h : E → ℝ} (hm : Measurable h) {ε : ℝ} (hε : 0 < ε)
    (hh : MemLp h (ENNReal.ofReal (2 + ε)) π)
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (t : ℝ) :
    Tendsto (fun N : ℕ ↦ charFun ((markovChainLaw μ₀ κ).map fun ω : ℕ → E ↦
        Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1)) -
          ∫ x, h x ∂π)) t)
      atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal (integratedAutocorrelationTime κ π h))) t)) := by
  have hinv : κ.Invariant π := hgeo.1
  let P : Measure (ℕ → E) := markovChainLaw π κ
  let Q : Measure (ℕ → E) := markovChainLaw μ₀ κ
  let Z : ℕ → (ℕ → E) → ℝ := fun N ω ↦
    Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1)) - ∫ x, h x ∂π)
  have hZ_m : ∀ N, Measurable (Z N) := fun N ↦
    measurable_const.mul ((measurable_const.mul
      (Finset.measurable_sum _ fun n _ ↦ hm.comp (measurable_pi_apply (n + 1)))).sub
      measurable_const)
  have hP_lim : Tendsto (fun N ↦ charFun (P.map (Z N)) t) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal (integratedAutocorrelationTime κ π h))) t)) :=
    geometricallyErgodic_markovChain_clt_charFun_stationary hgeo hε hh t
  have hdiff_zero : Tendsto (fun N ↦ charFun (Q.map (Z N)) t - charFun (P.map (Z N)) t) atTop
      (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have htv_lim : Tendsto (fun m : ℕ ↦ probTvDist ((κ ^ m) ∘ₘ μ₀) π) atTop (𝓝 0) :=
      tendsto_probTvDist_pow_comp_of_isGeometricallyErgodic hgeo μ₀
    obtain ⟨m, hm_tv⟩ : ∃ m : ℕ, 4 * probTvDist ((κ ^ m) ∘ₘ μ₀) π < η / 3 := by
      have h4 : Tendsto (fun m : ℕ ↦ 4 * probTvDist ((κ ^ m) ∘ₘ μ₀) π) atTop (𝓝 0) := by
        simpa using htv_lim.const_mul 4
      obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp h4 (η / 3) (by positivity)
      exact ⟨m, by
        have h1 := hm m le_rfl
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (by norm_num) (probTvDist_nonneg _ _))] at h1
        exact h1⟩
    let F : ℕ → (ℕ → E) → ℝ := fun N w ↦
      Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range (N - m),
        (h (w (k + 1)) - ∫ x, h x ∂π))
    have hF_m : ∀ N, Measurable (F N) := fun N ↦
      measurable_const.mul (measurable_const.mul
        (Finset.measurable_sum _ fun k _ ↦ (hm.comp (measurable_pi_apply (k + 1))).sub
          measurable_const))
    have hZ_sub_F : ∀ (N : ℕ) (ω : ℕ → E), m < N →
        Z N ω - F N ((shift E)^[m] ω) =
          (∑ k ∈ Finset.range m, (h (ω (k + 1)) - ∫ x, h x ∂π)) / Real.sqrt (N : ℝ) := by
      intro N ω hmN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le m) hmN)
      have hsqN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      have hsplit : ∑ n ∈ Finset.range N, (h (ω (n + 1)) - ∫ x, h x ∂π) =
          (∑ k ∈ Finset.range m, (h (ω (k + 1)) - ∫ x, h x ∂π)) +
            ∑ k ∈ Finset.range (N - m), (h (((shift E)^[m] ω) (k + 1)) - ∫ x, h x ∂π) := by
        conv_lhs => rw [← Nat.add_sub_of_le hmN.le]
        rw [Finset.sum_range_add]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [shift_iterate_apply, add_assoc, add_comm]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsplit
      have h1 : Z N ω =
          (∑ n ∈ Finset.range N, h (ω (n + 1)) - (N : ℝ) * ∫ x, h x ∂π) / Real.sqrt (N : ℝ) := by
        dsimp only [Z]; field_simp [hN_pos.ne', hsqN]; rw [Real.sq_sqrt hN_pos.le]
      have h2 : F N ((shift E)^[m] ω) =
          (∑ k ∈ Finset.range (N - m), (h (((shift E)^[m] ω) (k + 1)) - ∫ x, h x ∂π)) /
            Real.sqrt (N : ℝ) := by
        dsimp only [F]; field_simp [hN_pos.ne', hsqN]; rw [Real.sq_sqrt hN_pos.le]
      rw [h1, h2, hsplit, add_div, add_sub_cancel_right]
    have hdrop : ∀ (R : Measure (ℕ → E)) [IsProbabilityMeasure R],
        Tendsto (fun N : ℕ ↦ ∫ ω, ‖Complex.exp (Complex.I * t * Z N ω) -
          Complex.exp (Complex.I * t * F N ((shift E)^[m] ω))‖ ∂R) atTop (𝓝 0) := by
      intro R _
      rw [← integral_zero (μ := R) (G := ℝ)]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
        (fun N ↦ ((Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hZ_m N)))).sub
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              ((hF_m N).comp (measurable_shift_iterate m)))))).norm.aestronglyMeasurable)
        (integrable_const 2)
        (fun N ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          calc ‖Complex.exp (Complex.I * t * Z N ω) -
                  Complex.exp (Complex.I * t * F N ((shift E)^[m] ω))‖
              ≤ ‖Complex.exp (Complex.I * t * Z N ω)‖ +
                  ‖Complex.exp (Complex.I * t * F N ((shift E)^[m] ω))‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_exp_I_mul_eq_one, norm_exp_I_mul_eq_one]; norm_num)
        (ae_of_all _ fun ω ↦ ?_)
      have hlim : Tendsto (fun N : ℕ ↦
          |t| * |∑ k ∈ Finset.range m, (h (ω (k + 1)) - ∫ x, h x ∂π)| / Real.sqrt (N : ℝ))
          atTop (𝓝 0) := by
        have hinv_s : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa only [div_eq_mul_inv, mul_zero] using
          hinv_s.const_mul (|t| * |∑ k ∈ Finset.range m, (h (ω (k + 1)) - ∫ x, h x ∂π)|)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.mpr ⟨m + 1, fun N hN ↦ ?_⟩) hlim
      have hmN : m < N := Nat.lt_of_succ_le hN
      refine (norm_exp_I_mul_sub_le t (Z N ω) _).trans ?_
      rw [hZ_sub_F N ω hmN, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc]
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hdrop Q) (η / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hdrop P) (η / 3) (by positivity)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    rw [dist_zero_right]
    have hQ_cf : charFun (Q.map (Z N)) t = ∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂Q := by
      rw [charFun_apply_real, integral_map (hZ_m N).aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring_nf)
    have hP_cf : charFun (P.map (Z N)) t = ∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂P := by
      rw [charFun_apply_real, integral_map (hZ_m N).aemeasurable (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring_nf)
    let expF : (ℕ → E) → ℂ := fun w ↦ Complex.exp (Complex.I * t * F N w)
    have hexpF_m : Measurable expF :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hF_m N)))
    have hexpZ_int : ∀ (R : Measure (ℕ → E)) [IsProbabilityMeasure R],
        Integrable (fun ω ↦ Complex.exp (Complex.I * t * Z N ω)) R := fun R _ ↦
      Integrable.of_bound
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (hZ_m N)))).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by rw [norm_exp_I_mul_eq_one])
    have hexpFs_int : ∀ (R : Measure (ℕ → E)) [IsProbabilityMeasure R],
        Integrable (fun ω ↦ expF ((shift E)^[m] ω)) R := fun R _ ↦
      Integrable.of_bound
        (hexpF_m.comp (measurable_shift_iterate m)).aestronglyMeasurable
        1 (ae_of_all _ fun ω ↦ by dsimp only [expF]; rw [norm_exp_I_mul_eq_one])
    have hterm1 : ‖(∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂Q) -
        ∫ ω, expF ((shift E)^[m] ω) ∂Q‖ < η / 3 := by
      rw [← integral_sub (hexpZ_int Q) (hexpFs_int Q)]
      have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h1
      exact (norm_integral_le_integral_norm _).trans_lt h1
    have hterm3 : ‖(∫ ω, expF ((shift E)^[m] ω) ∂P) -
        ∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂P‖ < η / 3 := by
      rw [norm_sub_rev, ← integral_sub (hexpZ_int P) (hexpFs_int P)]
      have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h2
      exact (norm_integral_le_integral_norm _).trans_lt h2
    have hterm2 : ‖(∫ ω, expF ((shift E)^[m] ω) ∂Q) -
        ∫ ω, expF ((shift E)^[m] ω) ∂P‖ < η / 3 := by
      have hQm : Q.map (shift E)^[m] = markovChainLaw ((κ ^ m) ∘ₘ μ₀) κ :=
        Measure.markovChainLaw_map_shift_iterate μ₀ κ m
      have hPm : P.map (shift E)^[m] = P := by
        rw [Measure.markovChainLaw_map_shift_iterate π κ m, hinv.pow_comp m]
      rw [← integral_map (measurable_shift_iterate m).aemeasurable hexpF_m.aestronglyMeasurable,
        ← integral_map (measurable_shift_iterate m).aemeasurable hexpF_m.aestronglyMeasurable,
        hQm, hPm]
      have htv_path : probTvDist (markovChainLaw ((κ ^ m) ∘ₘ μ₀) κ) P ≤
          probTvDist ((κ ^ m) ∘ₘ μ₀) π := by
        dsimp only [P]
        rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp, probTvDist_def,
          probTvDist_def]
        exact mul_le_mul_of_nonneg_left
          (ProbabilityTheory.tvDist_comp_le κ.markovChainKernel
            (by rw [measure_univ, measure_univ]))
          (by positivity)
      calc ‖(∫ w, expF w ∂markovChainLaw ((κ ^ m) ∘ₘ μ₀) κ) - ∫ w, expF w ∂P‖
          ≤ 4 * 1 * probTvDist (markovChainLaw ((κ ^ m) ∘ₘ μ₀) κ) P :=
            norm_integral_sub_integral_le_of_probTvDist _ _ hexpF_m zero_le_one
              fun w ↦ (norm_exp_I_mul_eq_one t (F N w)).le
        _ ≤ 4 * probTvDist ((κ ^ m) ∘ₘ μ₀) π := by linarith
        _ < η / 3 := hm_tv
    rw [hQ_cf, hP_cf]
    have htri : (∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂Q) -
          ∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂P =
        ((∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂Q) - ∫ ω, expF ((shift E)^[m] ω) ∂Q) +
        ((∫ ω, expF ((shift E)^[m] ω) ∂Q) - ∫ ω, expF ((shift E)^[m] ω) ∂P) +
        ((∫ ω, expF ((shift E)^[m] ω) ∂P) - ∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂P) := by
      ring
    rw [htri]
    have hnorm3 : ‖((∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂Q) -
            ∫ ω, expF ((shift E)^[m] ω) ∂Q) +
          ((∫ ω, expF ((shift E)^[m] ω) ∂Q) - ∫ ω, expF ((shift E)^[m] ω) ∂P) +
          ((∫ ω, expF ((shift E)^[m] ω) ∂P) - ∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂P)‖ ≤
        ‖(∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂Q) - ∫ ω, expF ((shift E)^[m] ω) ∂Q‖ +
        ‖(∫ ω, expF ((shift E)^[m] ω) ∂Q) - ∫ ω, expF ((shift E)^[m] ω) ∂P‖ +
        ‖(∫ ω, expF ((shift E)^[m] ω) ∂P) - ∫ ω, Complex.exp (Complex.I * t * Z N ω) ∂P‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    linarith
  simpa only [sub_add_cancel, zero_add] using hdiff_zero.add hP_lim

/-- **Theorem A.11 (`thm:CLT`, Appendix A.6)**: Central Limit Theorem for geometrically ergodic
Markov chains from any initial probability distribution $\mu_0$: if $\kappa$ is geometrically
ergodic with invariant distribution $\pi$ and $h : E \to \mathbb{R}$ is measurable with
$h \in L^{2+\varepsilon}(\pi)$ ($\varepsilon > 0$), then the laws of
$\sqrt{N}\bigl(\frac{1}{N}\sum_{n=1}^N h(X_n) - \int h\,\mathrm{d}\pi\bigr)$ under
`markovChainLaw μ₀ κ` converge weakly in `ProbabilityMeasure ℝ` to $\mathcal{N}(0, \tau^2)$,
where $\tau^2$ is the integrated autocorrelation time. -/
theorem geometricallyErgodic_markovChain_clt {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hgeo : IsGeometricallyErgodic κ π)
    {h : E → ℝ} (hm : Measurable h) {ε : ℝ} (hε : 0 < ε)
    (hh : MemLp h (ENNReal.ofReal (2 + ε)) π)
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N : ℕ ↦ ⟨(markovChainLaw μ₀ κ).map fun ω : ℕ → E ↦
          Real.sqrt (N : ℝ) * ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1)) - ∫ x, h x ∂π),
        (Measure.isProbabilityMeasure_map_iff
          (measurable_const.mul ((measurable_const.mul
            (Finset.measurable_sum _ fun n _ ↦ hm.comp (measurable_pi_apply (n + 1)))).sub
            measurable_const)).aemeasurable).mpr inferInstance⟩)
      atTop
      (𝓝 ⟨gaussianReal 0 (Real.toNNReal (integratedAutocorrelationTime κ π h)), inferInstance⟩) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    geometricallyErgodic_markovChain_clt_charFun hgeo hm hε hh μ₀ t

/-- **Theorem A.11 (`thm:CLT`, `TendstoInDistribution` form)**: for any initial probability
distribution $\mu_0$ and any random variable $Z$ with law $\mathcal{N}(0, \tau^2)$,
$\sqrt{N}\bigl(\frac{1}{N}\sum_{n=1}^N h(X_n) - \int h\,\mathrm{d}\pi\bigr)$ converges in
distribution to $Z$. -/
theorem geometricallyErgodic_markovChain_clt_tendstoInDistribution {κ : Kernel E E}
    [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hgeo : IsGeometricallyErgodic κ π) {h : E → ℝ} (hm : Measurable h) {ε : ℝ} (hε : 0 < ε)
    (hh : MemLp h (ENNReal.ofReal (2 + ε)) π)
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (Real.toNNReal (integratedAutocorrelationTime κ π h))) P') :
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ Real.sqrt (N : ℝ) *
        ((N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (ω (n + 1)) - ∫ x, h x ∂π))
      atTop Z (fun _ ↦ markovChainLaw μ₀ κ) P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun N ↦ (measurable_const.mul ((measurable_const.mul
      (Finset.measurable_sum _ fun n _ ↦ hm.comp (measurable_pi_apply (n + 1)))).sub
      measurable_const)).aemeasurable)
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  exact geometricallyErgodic_markovChain_clt_charFun hgeo hm hε hh μ₀ t

end CentralLimitTheorem

end

end Papers.arxiv_2405_16359
