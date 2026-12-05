module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Nonparametric
   estimation of linear multiplier for processes driven by a bifractional Brownian motion",
   arXiv:2406.07889, https://arxiv.org/abs/2406.07889. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by or affiliation with the original authors is implied. See
   Papers/arxiv-2406.07889/README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_07889.Defs

import PaperLib.Probability.FunctionalLimit.PathSlutsky
import Mathlib.Topology.Order.AtTopBotIxx
import Papers.arxiv_2406_07889.DeviationBounds
import Papers.arxiv_2406_07889.KernelBasics
import Papers.arxiv_2406_07889.LimitingODE
import Papers.arxiv_2406_07889.LinearSDE
import Papers.arxiv_2406_07889.MultiplierSmoothness
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Asymptotic Normality of the Kernel Estimator for the Linear Multiplier

Weak convergence of the centered and rescaled kernel estimator `kernelEstimatorProd` to the
centered normal law `gaussianReal 0 (singularKernelVar H K G).toNNReal` as `ε → 0⁺` for every
kernel order `k : ℕ`, at every interior time `0 < t < T`, and for every
`θ ∈ IsInThetaClass (k + 1)`.

## Main declarations

* `Papers.«arxiv-2406.07889».kernelEstimator_tendsto_gaussianReal`: weak convergence in
  `ProbabilityMeasure ℝ` along `𝓝[>] 0` of the centered, `ε ^ (-α)`-rescaled kernel estimator
  to `gaussianReal 0 (singularKernelVar H K G).toNNReal` with strictly positive variance.
* `Papers.«arxiv-2406.07889».kernelEstimator_tendstoInDistribution_gaussianReal`:
  `TendstoInDistribution` formulation on `Ioi (0 : ℝ)` along `atBot` against any Gaussian target
  variable `N` with law `gaussianReal 0 (singularKernelVar H K G).toNNReal`.
* `Papers.«arxiv-2406.07889».linearBifbmSDESolution_kernelEstimator_tendsto_gaussianReal` and
  `linearBifbmSDESolution_kernelEstimator_tendstoInDistribution_gaussianReal`:
  instantiations on the canonical Duhamel SDE solution `linearBifbmSDESolution`.

## Source correspondence

* `main.tex` (arXiv:2406.07889v1), Section 4 and Section 5,
  Theorem 4.3, generalizing the source restriction `k > 1` to all `k : ℕ`.

## Formalization notes

* Erratum 1 (sign of `β_{H,K}` in `singularKernelVar` and the limiting variance): Section 4
  writes `- β_{H,K} |t - s|^{2 H K - 2}` in the mixed partial derivative
  `∂² R_{H,K}(t, s) / (∂t ∂s)`; for `1 / 2 < H * K < 1`, the correct sign on
  `β_{H,K} = 2^{-K + 1} H K (2 H K - 1) > 0` is `+ β_{H,K}`, matching the positive singular
  variance `singularKernelVar H K G > 0` established in `KernelBasics.lean`.
* Erratum 4 (missing bias bandwidth factor `φ_ε^{k + 1}` and Section 5 drift/bias steps):
  Theorem 4.3 in Section 4 omits the factor `φ_ε^{k + 1}` in front of the `(k + 1)`-th order bias
  `J^{(k+1)}(t) / (k + 1)! ∫ G(u) u^{k+1} du`, and Section 5 likewise drops `φ_ε^{k + 1}` in
  `R₂` (`ε^{-α} φ_ε^{k + 1} = 1`) and uses the pointwise bound from Lemma 3.1(a) rather than
  the running-supremum `L²` maximal bound. With `φ_ε^{k + 1} * bias` restored, the bias remainder
  is `O(φ_ε)` and converges to `0`, and `kernelEstimator_tendsto_gaussianReal` holds for all
  `k : ℕ` at every interior `t ∈ (0, T)`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2406_07889

/-! ### Exponent identities and measurability helpers -/

private lemma kernelEstimator_exponent_identities {k : ℕ} {H K ε : ℝ} (hε : 0 < ε)
    (hHK1 : H * K < 1) :
    let d : ℝ := (k : ℝ) + 2 - H * K
    let φ : ℝ := ε ^ (1 / d)
    let α : ℝ := ((k : ℝ) + 1) / d
    0 < φ ∧ 0 < 1 - α ∧
      ε ^ (-α) * ε * φ⁻¹ = φ ^ (-(H * K)) ∧
      ε ^ (-α) * φ ^ (k + 1) = 1 ∧
      ε ^ (-α) * φ ^ (k + 2) = φ ∧
      (φ ^ (-(H * K))) ^ 2 = φ ^ (-(2 * H * K)) := by
  intro d φ α
  have hd_pos : 0 < d := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp only [d]
    linarith
  have hφ_pos : 0 < φ := Real.rpow_pos_of_pos hε _
  have h1α : 0 < 1 - α := by
    dsimp only [α, d]
    rw [one_sub_div hd_pos.ne']
    exact div_pos (by linarith) hd_pos
  have hmain : ε ^ (-α) * ε * φ⁻¹ = φ ^ (-(H * K)) := by
    have h1 : ε ^ (-α) * ε = ε ^ (-α + 1) := by
      calc ε ^ (-α) * ε = ε ^ (-α) * ε ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ε ^ (-α + 1) := (Real.rpow_add hε _ _).symm
    have hφ_inv : φ⁻¹ = ε ^ (-(1 / d)) := by
      dsimp only [φ]
      rw [← Real.rpow_neg hε.le]
    have hRHS : φ ^ (-(H * K)) = ε ^ ((1 / d) * (-(H * K))) := by
      dsimp only [φ]
      rw [← Real.rpow_mul hε.le]
    rw [h1, hφ_inv, ← Real.rpow_add hε, hRHS]
    congr 1
    dsimp only [α]
    field_simp [hd_pos.ne']
    ring
  have hbias_pow : ε ^ (-α) * φ ^ (k + 1) = 1 := by
    have hφk1 : φ ^ (k + 1) = ε ^ α := by
      dsimp only [φ, α]
      rw [← Real.rpow_natCast (ε ^ (1 / d)) (k + 1), ← Real.rpow_mul hε.le]
      congr 1
      push_cast
      ring
    rw [hφk1, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero]
  have hrem_pow : ε ^ (-α) * φ ^ (k + 2) = φ := by
    rw [show k + 2 = k + 1 + 1 by rfl, pow_succ, ← mul_assoc, hbias_pow, one_mul]
  have hvar_sq : (φ ^ (-(H * K))) ^ 2 = φ ^ (-(2 * H * K)) := by
    rw [← Real.rpow_two (φ ^ (-(H * K))), ← Real.rpow_mul hφ_pos.le]
    congr 1
    ring
  exact ⟨hφ_pos, h1α, hmain, hbias_pow, hrem_pow, hvar_sq⟩

private lemma aemeasurable_kernelEstimatorProd {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {H K x₀ T L L₁ A B : ℝ} {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {G : ℝ → ℝ} {Xε : ℝ → Ω → ℝ} (ε φ t : ℝ) (hT : 0 ≤ T)
    (hθ : IsInThetaClass (k + 1) L L₁ θ) (hG : IsOrderKernel k A B G)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hXε : IsLinearBifbmSDESolution x₀ ε T θ W P Xε) :
    AEMeasurable (kernelEstimatorProd hW T θ Xε G ε φ t) P := by
  have hGc := hG.isCompactKernel
  obtain ⟨MG, hMG⟩ := hGc.exists_bound
  have hf_meas : AEStronglyMeasurable (fun τ : ℝ ↦ G ((τ - t) / φ))
      (volume.restrict (Icc 0 T)) :=
    (hGc.measurable.comp ((measurable_id.sub_const t).div_const φ)).aestronglyMeasurable
  have hY_meas : ∀ τ ∈ Icc 0 T, AEMeasurable (fun ω ↦ θ τ * Xε τ ω) P := fun τ hτ ↦
    (hXε.aemeasurable τ hτ).const_mul (θ τ)
  have hY_cont : ∀ᵐ ω ∂P, ContinuousOn (fun τ ↦ θ τ * Xε τ ω) (Icc 0 T) := by
    filter_upwards [hXε.ae_continuousOn] with ω hXc
    exact hθ.continuous.continuousOn.mul hXc
  have hint_meas : AEStronglyMeasurable
      (fun ω ↦ ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * (θ τ * Xε τ ω)) P :=
    aestronglyMeasurable_intervalIntegral_mul_of_continuousOn hT hf_meas
      (fun τ _ ↦ hMG ((τ - t) / φ)) hY_meas hY_cont
  have hwiener_meas : AEStronglyMeasurable
      (fun ω ↦ hW.wienerIntegralL2 T.toNNReal
        (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ))) ω) P :=
    Lp.stronglyMeasurable _ |>.aestronglyMeasurable
  have hfull : AEStronglyMeasurable (kernelEstimatorProd hW T θ Xε G ε φ t) P := by
    simpa only [kernelEstimatorProd_def, linearSDEStochIntegral_apply, Pi.add_apply] using
      (hint_meas.add (hwiener_meas.const_mul ε)).const_mul φ⁻¹
  exact hfull.aemeasurable

/-! ### Main Gaussian limit, bias remainder, and drift $L^2$ bound -/

private lemma tendsto_scaled_wienerIntegral_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {H K A B T t : ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ} {φ : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (ht0 : 0 < t) (htT : t < T) (hG : IsCompactKernel A B G)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hφ_pos : ∀ᶠ ε in 𝓝[>] 0, 0 < φ ε) (hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0)) :
    let : IsProbabilityMeasure P := hW.isProbabilityMeasure
    Tendsto (fun ε : ℝ ↦
        (P.map (fun ω ↦ φ ε ^ (-(H * K)) *
          hW.wienerIntegralL2 T.toNNReal
            (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ ε))) ω)).toProbabilityMeasure)
      (𝓝[>] 0) (𝓝 (gaussianReal 0 (singularKernelVar H K G).toNNReal).toProbabilityMeasure) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let I : ℝ → Lp ℝ 2 P := fun ε ↦
    hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ ε)))
  let v : ℝ → ℝ≥0 := fun ε ↦
    NNReal.mk ((φ ε ^ (-(H * K))) ^ 2) (sq_nonneg _) * ‖I ε‖₊ ^ 2
  have hv_coe_ev :
      (fun ε : ℝ ↦ (v ε : ℝ)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ φ ε ^ (-(2 * H * K)) * Var[I ε; P] := by
    filter_upwards [hφ_pos] with ε hφε
    have hlaw : HasLaw (⇑(I ε)) (gaussianReal 0 (‖I ε‖₊ ^ 2)) P :=
      hW.hasLaw_wienerIntegralL2 hH0 hK0 hK1 hHK T.toNNReal _
    have hvar_eq : Var[⇑(I ε); P] = ((‖I ε‖₊ ^ 2 : ℝ≥0) : ℝ) := by
      rw [hlaw.variance_eq, variance_id_gaussianReal]
    have hpow_eq : (φ ε ^ (-(H * K))) ^ 2 = φ ε ^ (-(2 * H * K)) := by
      rw [← Real.rpow_two (φ ε ^ (-(H * K))), ← Real.rpow_mul hφε.le]
      congr 1
      ring
    dsimp only [v]
    rw [NNReal.coe_mul, NNReal.coe_mk, hpow_eq, hvar_eq]
  have hv_tend_real : Tendsto (fun ε : ℝ ↦ (v ε : ℝ)) (𝓝[>] 0) (𝓝 (singularKernelVar H K G)) :=
    (tendsto_scaled_variance_wienerIntegralL2_kernel hH0 hH1 hK0 hK1 hHK ht0 htT hG hW
      hφ_pos hφ_tend).congr' hv_coe_ev.symm
  have hv_tend : Tendsto v (𝓝[>] 0) (𝓝 (singularKernelVar H K G).toNNReal) := by
    have ht := (continuous_real_toNNReal.continuousAt.tendsto.comp hv_tend_real)
    simpa only [Function.comp_def, Real.toNNReal_coe] using ht
  have hgauss_tend :
      Tendsto (fun ε : ℝ ↦ (gaussianReal 0 (v ε)).toProbabilityMeasure) (𝓝[>] 0)
        (𝓝 (gaussianReal 0 (singularKernelVar H K G).toNNReal).toProbabilityMeasure) := by
    have hpair : Tendsto (fun ε : ℝ ↦ ((0 : ℝ), v ε)) (𝓝[>] 0)
        (𝓝 ((0 : ℝ), (singularKernelVar H K G).toNNReal)) := by
      rw [nhds_prod_eq]
      exact tendsto_const_nhds.prodMk hv_tend
    exact TauCeti.Probability.continuous_gaussianReal.continuousAt.tendsto.comp hpair
  refine hgauss_tend.congr fun ε ↦ ProbabilityMeasure.toMeasure_injective ?_
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
  have hlaw : HasLaw (⇑(I ε)) (gaussianReal 0 (‖I ε‖₊ ^ 2)) P :=
    hW.hasLaw_wienerIntegralL2 hH0 hK0 hK1 hHK T.toNNReal _
  have hscaled := gaussianReal_const_mul hlaw (φ ε ^ (-(H * K)))
  dsimp only [I] at hscaled
  simpa only [mul_zero, v] using hscaled.map_eq.symm

private lemma abs_kernel_multiplierFlux_taylor_sub_le {k : ℕ} {x₀ T L L₁ A B t : ℝ}
    {θ : ℝ → ℝ} {G : ℝ → ℝ} (hθ : IsInThetaClass (k + 1) L L₁ θ)
    (hG : IsOrderKernel k A B G) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    let bias : ℝ :=
      iteratedDeriv (k + 1) (multiplierFlux x₀ θ) t / (Nat.factorial (k + 1) : ℝ) *
        ∫ u : ℝ, G u * u ^ (k + 1)
    ∃ C ≥ 0, ∀ {φ : ℝ}, 0 < φ → 0 ≤ t + φ * A → t + φ * B ≤ T →
      |φ⁻¹ * (∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * multiplierFlux x₀ θ τ) -
          multiplierFlux x₀ θ t - φ ^ (k + 1) * bias| ≤
        C * φ ^ (k + 2) := by
  intro bias
  have hGc := hG.isCompactKernel
  obtain ⟨M, hM_pos, hM⟩ := exists_taylor_bound_multiplierFlux k x₀ T L L₁
  obtain ⟨hM_deriv, hM_taylor⟩ := hM θ hθ
  refine ⟨(M / (Nat.factorial (k + 1) : ℝ)) * ∫ u : ℝ, |u ^ (k + 2) * G u|,
    mul_nonneg (div_nonneg hM_pos.le (Nat.cast_nonneg _))
      (integral_nonneg fun _ ↦ abs_nonneg _), fun {φ} hφ hlo hhi ↦ ?_⟩
  rw [intervalIntegral_kernel_mul_eq (f := multiplierFlux x₀ θ) hGc hφ hlo hhi]
  let P_T : ℝ → ℝ := fun u ↦
    ∑ j ∈ Finset.range (k + 2),
      iteratedDeriv j (multiplierFlux x₀ θ) t * (φ * u) ^ j / (Nat.factorial j : ℝ)
  have hint_flux : Integrable (fun u : ℝ ↦ G u * multiplierFlux x₀ θ (t + φ * u)) volume := by
    refine hGc.integrable_mul_of_bdd (M := M)
      ((multiplierFlux_contDiff (x₀ := x₀) hθ).continuous.comp
        (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
      fun u hu ↦ ?_
    have hmem : t + φ * u ∈ Icc 0 T :=
      ⟨hlo.trans (by nlinarith [hu.1]), (by nlinarith [hu.2] : t + φ * u ≤ t + φ * B).trans hhi⟩
    simpa only [iteratedDeriv_zero] using hM_deriv 0 (Nat.zero_le _) (t + φ * u) hmem
  have hpoly_term_int (j : ℕ) :
      Integrable (fun u : ℝ ↦
        (iteratedDeriv j (multiplierFlux x₀ θ) t * φ ^ j / (Nat.factorial j : ℝ)) *
          (u ^ j * G u)) volume :=
    (hGc.integrable_mul_pow j).const_mul _
  have hpoly_eq (u : ℝ) : G u * P_T u =
      ∑ j ∈ Finset.range (k + 2),
        (iteratedDeriv j (multiplierFlux x₀ θ) t * φ ^ j / (Nat.factorial j : ℝ)) *
          (u ^ j * G u) := by
    dsimp only [P_T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  have hint_poly : Integrable (fun u : ℝ ↦ G u * P_T u) volume := by
    simp_rw [hpoly_eq]
    exact integrable_finsetSum _ fun j _ ↦ hpoly_term_int j
  have hpoly_integral : ∫ u : ℝ, G u * P_T u = multiplierFlux x₀ θ t + φ ^ (k + 1) * bias := by
    simp_rw [hpoly_eq]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hpoly_term_int j]
    have hterm (j : ℕ) :
        (∫ u : ℝ, (iteratedDeriv j (multiplierFlux x₀ θ) t * φ ^ j /
            (Nat.factorial j : ℝ)) * (u ^ j * G u)) =
          (iteratedDeriv j (multiplierFlux x₀ θ) t * φ ^ j / (Nat.factorial j : ℝ)) *
            ∫ u : ℝ, u ^ j * G u :=
      integral_const_mul _ _
    simp_rw [hterm]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hj0 : iteratedDeriv 0 (multiplierFlux x₀ θ) t * φ ^ 0 / (Nat.factorial 0 : ℝ) *
        (∫ u : ℝ, u ^ 0 * G u) = multiplierFlux x₀ θ t := by
      simp [iteratedDeriv_zero, hGc.integral_eq_one]
    have hmid : (∑ m ∈ Finset.range k,
        iteratedDeriv (m + 1) (multiplierFlux x₀ θ) t * φ ^ (m + 1) /
          (Nat.factorial (m + 1) : ℝ) * (∫ u : ℝ, u ^ (m + 1) * G u)) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_le : m + 1 ≤ k := Finset.mem_range.mp hm
      rw [hG.integral_pow_mul_eq_zero (Nat.succ_pos m) hm_le, mul_zero]
    have hj_last : iteratedDeriv (k + 1) (multiplierFlux x₀ θ) t * φ ^ (k + 1) /
        (Nat.factorial (k + 1) : ℝ) * (∫ u : ℝ, u ^ (k + 1) * G u) = φ ^ (k + 1) * bias := by
      dsimp only [bias]
      have hcomm : (∫ u : ℝ, u ^ (k + 1) * G u) = ∫ u : ℝ, G u * u ^ (k + 1) :=
        integral_congr_ae (.of_forall fun u ↦ mul_comm _ _)
      rw [hcomm]
      ring
    rw [hj0, hmid, hj_last, zero_add]
  have hsub_eq :
      (∫ u : ℝ, G u * multiplierFlux x₀ θ (t + φ * u)) - multiplierFlux x₀ θ t -
          φ ^ (k + 1) * bias =
        ∫ u : ℝ, G u * (multiplierFlux x₀ θ (t + φ * u) - P_T u) := by
    rw [sub_sub, ← hpoly_integral, ← integral_sub hint_flux hint_poly]
    refine integral_congr_ae (.of_forall fun u ↦ by ring)
  have hint_diff :
      Integrable (fun u : ℝ ↦ G u * (multiplierFlux x₀ θ (t + φ * u) - P_T u)) volume :=
    (hint_flux.sub hint_poly).congr (.of_forall fun u ↦ by dsimp only [Pi.sub_apply]; ring)
  have hdom_int :
      Integrable (fun u : ℝ ↦
        (M / (Nat.factorial (k + 1) : ℝ)) * φ ^ (k + 2) * |u ^ (k + 2) * G u|) volume :=
    (hGc.integrable_mul_pow (k + 2)).abs.const_mul _
  have hpw_le : ∀ u : ℝ,
      ‖G u * (multiplierFlux x₀ θ (t + φ * u) - P_T u)‖ ≤
        (M / (Nat.factorial (k + 1) : ℝ)) * φ ^ (k + 2) * |u ^ (k + 2) * G u| := fun u ↦ by
    rw [Real.norm_eq_abs]
    by_cases hu : u ∈ Icc A B
    · have hy_mem : t + φ * u ∈ Icc 0 T :=
        ⟨hlo.trans (by nlinarith [hu.1]), (by nlinarith [hu.2] : t + φ * u ≤ t + φ * B).trans hhi⟩
      have htay := (hM_taylor t ⟨ht0, htT⟩ (t + φ * u) hy_mem).2
      have hdiff_eq : t + φ * u - t = φ * u := by ring
      rw [hdiff_eq] at htay
      have hpt_le : |multiplierFlux x₀ θ (t + φ * u) - P_T u| ≤
          (M / (Nat.factorial (k + 1) : ℝ)) * φ ^ (k + 2) * |u| ^ (k + 2) := by
        refine htay.trans_eq ?_
        rw [abs_mul, mul_pow, abs_of_pos hφ]
        ring
      rw [abs_mul, abs_mul, abs_pow]
      calc |G u| * |multiplierFlux x₀ θ (t + φ * u) - P_T u|
          ≤ |G u| * ((M / (Nat.factorial (k + 1) : ℝ)) * φ ^ (k + 2) * |u| ^ (k + 2)) :=
            mul_le_mul_of_nonneg_left hpt_le (abs_nonneg _)
        _ = (M / (Nat.factorial (k + 1) : ℝ)) * φ ^ (k + 2) * (|u| ^ (k + 2) * |G u|) := by ring
    · rw [hGc.eq_zero_of_notMem_Icc hu, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg hM_pos.le (Nat.cast_nonneg _))
        (pow_nonneg hφ.le _)) (abs_nonneg _)
  rw [hsub_eq]
  calc |∫ u : ℝ, G u * (multiplierFlux x₀ θ (t + φ * u) - P_T u)|
      = ‖∫ u : ℝ, G u * (multiplierFlux x₀ θ (t + φ * u) - P_T u)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ u : ℝ, ‖G u * (multiplierFlux x₀ θ (t + φ * u) - P_T u)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (M / (Nat.factorial (k + 1) : ℝ)) * φ ^ (k + 2) * |u ^ (k + 2) * G u| :=
        integral_mono hint_diff.norm hdom_int hpw_le
    _ = (M / (Nat.factorial (k + 1) : ℝ) * ∫ u : ℝ, |u ^ (k + 2) * G u|) * φ ^ (k + 2) := by
        rw [integral_const_mul]
        ring

private lemma integral_kernel_drift_err_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {H K x₀ T L L₁ A B : ℝ} (t : ℝ) {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {G : ℝ → ℝ} {X : ℝ → ℝ → Ω → ℝ}
    (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (hT : 0 ≤ T) (hθ : IsInThetaClass (k + 1) L L₁ θ) (hG : IsOrderKernel k A B G)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hX : ∀ ε > 0, IsLinearBifbmSDESolution x₀ ε T θ W P (X ε)) :
    let α : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K)
    ∃ C₁ ≥ 0, ∀ {ε φ : ℝ}, 0 < ε → 0 < φ → 0 ≤ t + φ * A → t + φ * B ≤ T →
      let err : Ω → ℝ := fun ω ↦
        ε ^ (-α) * φ⁻¹ *
          ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))
      Integrable (fun ω ↦ err ω ^ 2) P ∧
      ∫ ω, err ω ^ 2 ∂P ≤ C₁ * ε ^ (2 * (1 - α)) := by
  intro α
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hL : 0 ≤ L := (abs_nonneg _).trans (hθ.abs_le 0)
  have hGc := hG.isCompactKernel
  obtain ⟨MG, hMG⟩ := hGc.exists_bound
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    exists_integral_sSup_sub_limitingODE_sq_le hH0 hK0 hK1 hHK hW
  let G1 : ℝ := ∫ u : ℝ, |G u|
  refine ⟨(G1 * L) ^ 2 * C₀ * Real.exp (2 * L * T) * T ^ (2 * H * K), by positivity, ?_⟩
  intro ε φ hε hφ hlo hhi err
  have hXε := hX ε hε
  have hS := hC₀ hT hL hθ.aestronglyMeasurable (fun s _ ↦ hθ.abs_le s) hXε
  let S : Ω → ℝ := fun ω ↦ sSup ((fun τ : ℝ ↦ |X ε τ ω - limitingODE x₀ θ τ|) '' Icc 0 T)
  have hODE_cont : ContinuousOn (limitingODE x₀ θ) (Icc 0 T) :=
    limitingODE_continuousOn hT hθ.aestronglyMeasurable (fun s _ ↦ hθ.abs_le s)
  have hf_meas : AEStronglyMeasurable (fun τ : ℝ ↦ G ((τ - t) / φ))
      (volume.restrict (Icc 0 T)) :=
    (hGc.measurable.comp ((measurable_id.sub_const t).div_const φ)).aestronglyMeasurable
  have hY_meas : ∀ τ ∈ Icc 0 T,
      AEMeasurable (fun ω ↦ θ τ * (X ε τ ω - limitingODE x₀ θ τ)) P := fun τ hτ ↦
    ((hXε.aemeasurable τ hτ).sub_const _).const_mul (θ τ)
  have hY_cont : ∀ᵐ ω ∂P,
      ContinuousOn (fun τ ↦ θ τ * (X ε τ ω - limitingODE x₀ θ τ)) (Icc 0 T) := by
    filter_upwards [hXε.ae_continuousOn] with ω hXc
    exact hθ.continuous.continuousOn.mul (hXc.sub hODE_cont)
  have herr_meas : AEStronglyMeasurable err P :=
    (aestronglyMeasurable_intervalIntegral_mul_of_continuousOn hT hf_meas
      (fun τ _ ↦ hMG ((τ - t) / φ)) hY_meas hY_cont).const_mul _
  have hGabs_int :
      ∫ τ in (0 : ℝ)..T, |G ((τ - t) / φ)| = φ * G1 := by
    let sgn : ℝ → ℝ := fun u ↦ if 0 ≤ G u then 1 else -1
    have hcongr1 : (fun τ : ℝ ↦ |G ((τ - t) / φ)|) =
        fun τ : ℝ ↦ G ((τ - t) / φ) * sgn ((τ - t) / φ) := funext fun τ ↦ by
      dsimp only [sgn]
      split_ifs with hg
      · rw [abs_of_nonneg hg, mul_one]
      · rw [abs_of_neg (lt_of_not_ge hg), mul_neg_one]
    have hcongr2 : (fun u : ℝ ↦ G u * sgn u) = fun u : ℝ ↦ |G u| := funext fun u ↦ by
      dsimp only [sgn]
      split_ifs with hg
      · rw [mul_one, abs_of_nonneg hg]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hg)]
    rw [hcongr1, integral_kernel_mul_eq (f := fun τ : ℝ ↦ sgn ((τ - t) / φ)) hGc hφ hlo hhi]
    congr 1
    have hcongr3 : (fun u : ℝ ↦ G u * sgn ((t + φ * u - t) / φ)) = fun u : ℝ ↦ |G u| := by
      ext u
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hφ.ne']
      exact congrFun hcongr2 u
    rw [hcongr3]
  have hGabs_intble : IntervalIntegrable (fun τ : ℝ ↦ |G ((τ - t) / φ)|) volume 0 T :=
    (intervalIntegrable_of_aestronglyMeasurable_bdd hT hf_meas (fun τ _ ↦ hMG ((τ - t) / φ))).abs
  have herr_ae : ∀ᵐ ω ∂P, err ω ^ 2 ≤ (G1 * L) ^ 2 * ε ^ (-2 * α) * S ω ^ 2 := by
    filter_upwards [hXε.ae_continuousOn] with ω hXc
    have hbdd_S : BddAbove ((fun τ : ℝ ↦ |X ε τ ω - limitingODE x₀ θ τ|) '' Icc 0 T) :=
      (isCompact_Icc.image_of_continuousOn (hXc.sub hODE_cont).abs).bddAbove
    have hS_nn : 0 ≤ S ω :=
      (abs_nonneg _).trans (le_csSup hbdd_S ⟨0, left_mem_Icc.mpr hT, rfl⟩)
    have hint_prod : IntervalIntegrable
        (fun τ : ℝ ↦ G ((τ - t) / φ) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))) volume 0 T :=
      (intervalIntegrable_of_aestronglyMeasurable_bdd hT hf_meas
        (fun τ _ ↦ hMG ((τ - t) / φ))).mul_continuousOn
        (by rw [uIcc_of_le hT]; exact hθ.continuous.continuousOn.mul (hXc.sub hODE_cont))
    have habs_int :
        |∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))| ≤
          (φ * G1) * (L * S ω) := by
      calc |∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))|
          ≤ ∫ τ in (0 : ℝ)..T, |G ((τ - t) / φ) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))| :=
            intervalIntegral.abs_integral_le_integral_abs hT
        _ ≤ ∫ τ in (0 : ℝ)..T, |G ((τ - t) / φ)| * (L * S ω) := by
            refine intervalIntegral.integral_mono_on hT hint_prod.abs
              (hGabs_intble.mul_const (L * S ω)) fun τ hτ ↦ ?_
            rw [abs_mul, abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact mul_le_mul (hθ.abs_le τ) (le_csSup hbdd_S ⟨τ, hτ, rfl⟩) (abs_nonneg _) hL
        _ = (∫ τ in (0 : ℝ)..T, |G ((τ - t) / φ)|) * (L * S ω) :=
            intervalIntegral.integral_mul_const _ _
        _ = (φ * G1) * (L * S ω) := by rw [hGabs_int]
    have habs_err : |err ω| ≤ G1 * L * ε ^ (-α) * S ω := by
      dsimp only [err]
      rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _), abs_of_pos (inv_pos.mpr hφ)]
      calc ε ^ (-α) * φ⁻¹ *
            |∫ τ in (0 : ℝ)..T, G ((τ - t) / φ) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))|
          ≤ ε ^ (-α) * φ⁻¹ * ((φ * G1) * (L * S ω)) :=
            mul_le_mul_of_nonneg_left habs_int (by positivity)
        _ = G1 * L * ε ^ (-α) * S ω := by
            rw [← mul_assoc (ε ^ (-α) * φ⁻¹), mul_assoc (ε ^ (-α)) φ⁻¹ (φ * G1),
              ← mul_assoc φ⁻¹ φ G1, inv_mul_cancel₀ hφ.ne', one_mul]
            ring
    have hsq : err ω ^ 2 ≤ (G1 * L * ε ^ (-α) * S ω) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_err 2
    refine hsq.trans_eq ?_
    have hεpow : (ε ^ (-α)) ^ 2 = ε ^ (-2 * α) := by
      rw [← Real.rpow_two (ε ^ (-α)), ← Real.rpow_mul hε.le]
      congr 1
      ring
    rw [mul_pow, mul_pow, hεpow]
  have hdom_int : Integrable (fun ω ↦ (G1 * L) ^ 2 * ε ^ (-2 * α) * S ω ^ 2) P :=
    hS.2.1.const_mul _
  have herr_sq_int : Integrable (fun ω ↦ err ω ^ 2) P := by
    refine hdom_int.mono' (herr_meas.pow 2) ?_
    filter_upwards [herr_ae] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hω
  refine ⟨herr_sq_int, ?_⟩
  have hscale_sq : ε ^ (-2 * α) * ε ^ 2 = ε ^ (2 * (1 - α)) := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε]
    congr 1
    ring
  calc ∫ ω, err ω ^ 2 ∂P
      ≤ ∫ ω, (G1 * L) ^ 2 * ε ^ (-2 * α) * S ω ^ 2 ∂P :=
        integral_mono_ae herr_sq_int hdom_int herr_ae
    _ = (G1 * L) ^ 2 * ε ^ (-2 * α) * ∫ ω, S ω ^ 2 ∂P := integral_const_mul _ _
    _ ≤ (G1 * L) ^ 2 * ε ^ (-2 * α) * (C₀ * Real.exp (2 * L * T) * ε ^ 2 * T ^ (2 * H * K)) :=
        mul_le_mul_of_nonneg_left hS.2.2 (by positivity)
    _ = ((G1 * L) ^ 2 * C₀ * Real.exp (2 * L * T) * T ^ (2 * H * K)) * ε ^ (2 * (1 - α)) := by
        rw [← hscale_sq]
        ring

/-! ### Asymptotic normality theorems -/

/-- Asymptotic normality of the centered and rescaled kernel estimator for the linear multiplier:
for every kernel order `k : ℕ`, interior time `0 < t < T`, and `θ ∈ IsInThetaClass (k + 1) L L₁`,
the asymptotic variance `singularKernelVar H K G` is strictly positive and the centered
`ε ^ (-α)`-rescaled kernel estimator converges weakly in `ProbabilityMeasure ℝ` along `𝓝[>] 0`
to `gaussianReal 0 (singularKernelVar H K G).toNNReal`. -/
theorem kernelEstimator_tendsto_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {H K x₀ T t L L₁ A B : ℝ}
    {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ} {X : ℝ → ℝ → Ω → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (ht0 : 0 < t) (htT : t < T)
    (hθ : IsInThetaClass (k + 1) L L₁ θ)
    (hG : IsOrderKernel k A B G)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hX : ∀ ε > 0, IsLinearBifbmSDESolution x₀ ε T θ W P (X ε)) :
    let φ : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((k : ℝ) + 2 - H * K))
    let α : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K)
    let bias : ℝ := iteratedDeriv (k + 1) (multiplierFlux x₀ θ) t /
      (Nat.factorial (k + 1) : ℝ) * ∫ u : ℝ, G u * u ^ (k + 1)
    let Z : ℝ → Ω → ℝ := fun ε ω ↦ ε ^ (-α) * (kernelEstimatorProd hW T θ (X ε) G ε (φ ε) t ω -
      multiplierFlux x₀ θ t - φ ε ^ (k + 1) * bias)
    let : IsProbabilityMeasure P := hW.isProbabilityMeasure
    0 < singularKernelVar H K G ∧
      Tendsto (fun ε : ℝ ↦ (P.map (Z ε)).toProbabilityMeasure) (𝓝[>] 0)
        (𝓝 (gaussianReal 0 (singularKernelVar H K G).toNNReal).toProbabilityMeasure) := by
  intro φ α bias Z
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hGc := hG.isCompactKernel
  have hσ_pos : 0 < singularKernelVar H K G :=
    hGc.singularKernelVar_pos hH0 hH1 hK0 hK1 hHK
  refine ⟨hσ_pos, ?_⟩
  have hT : 0 ≤ T := ht0.le.trans htT.le
  have hHK1 : H * K < 1 := by nlinarith
  have hd_pos : 0 < (k : ℝ) + 2 - H * K := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto φ (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / ((k : ℝ) + 2 - H * K)))) :=
      (Real.continuous_rpow_const (by positivity)).tendsto 0
    rw [Real.zero_rpow (by positivity)] at hpow
    exact hpow.mono_left nhdsWithin_le_nhds
  have hev_setup : ∀ᶠ ε in 𝓝[>] 0,
      0 < ε ∧ 0 < φ ε ∧ t / 2 ≤ t + φ ε * A ∧ t + φ ε * B ≤ T := by
    have hε_pos : ∀ᶠ ε in 𝓝[>] 0, (0 : ℝ) < ε := self_mem_nhdsWithin
    have hlo_ev : ∀ᶠ ε in 𝓝[>] 0, t / 2 ≤ t + φ ε * A := by
      have htend : Tendsto (fun ε ↦ t + φ ε * A) (𝓝[>] 0) (𝓝 t) := by
        simpa using tendsto_const_nhds.add (hφ_tend.mul_const A)
      exact htend.eventually (le_mem_nhds (by linarith))
    have hhi_ev : ∀ᶠ ε in 𝓝[>] 0, t + φ ε * B ≤ T := by
      have htend : Tendsto (fun ε ↦ t + φ ε * B) (𝓝[>] 0) (𝓝 t) := by
        simpa using tendsto_const_nhds.add (hφ_tend.mul_const B)
      exact htend.eventually (ge_mem_nhds htT)
    filter_upwards [hε_pos, hlo_ev, hhi_ev] with ε hε hlo hhi
    exact ⟨hε, Real.rpow_pos_of_pos hε _, hlo, hhi⟩
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_setup
  let W_main : ℝ → Ω → ℝ := fun ε ω ↦
    φ ε ^ (-(H * K)) *
      hW.wienerIntegralL2 T.toNNReal (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ ε))) ω
  let W' : ℝ → Ω → ℝ := fun ε ω ↦ if ε ∈ Ioo 0 ε₀ then W_main ε ω else 0
  let R' : ℝ → Ω → ℝ := fun ε ω ↦ if ε ∈ Ioo 0 ε₀ then Z ε ω - W_main ε ω else 0
  have hW'_meas : ∀ ε : ℝ, AEMeasurable (W' ε) P := fun ε ↦ by
    by_cases hε : ε ∈ Ioo 0 ε₀
    · simp only [W', hε, ↓reduceIte]
      exact ((Lp.stronglyMeasurable _).aemeasurable).const_mul _
    · simp only [W', hε, ↓reduceIte]
      exact aemeasurable_const
  have hR'_meas : ∀ ε : ℝ, AEMeasurable (R' ε) P := fun ε ↦ by
    by_cases hε : ε ∈ Ioo 0 ε₀
    · simp only [R', hε, ↓reduceIte]
      have hZ_meas : AEMeasurable (Z ε) P := by
        dsimp only [Z]
        exact (((aemeasurable_kernelEstimatorProd ε (φ ε) t hT hθ hG hW (hX ε hε.1)).sub_const
          _).sub_const _).const_mul _
      exact hZ_meas.sub (((Lp.stronglyMeasurable _).aemeasurable).const_mul _)
    · simp only [R', hε, ↓reduceIte]
      exact aemeasurable_const
  have hW_main_tend := tendsto_scaled_wienerIntegral_gaussianReal hH0 hH1 hK0 hK1 hHK ht0 htT hGc
    hW (hev_setup.mono fun _ h ↦ h.2.1) hφ_tend
  have hW'_tend :
      Tendsto (fun ε : ℝ ↦ (P.map (W' ε)).toProbabilityMeasure) (𝓝[>] 0)
        (𝓝 (gaussianReal 0 (singularKernelVar H K G).toNNReal).toProbabilityMeasure) := by
    refine hW_main_tend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    simp only [W', hε, ↓reduceIte, W_main]
  let R₁ : ℝ → Ω → ℝ := fun ε ω ↦
    ε ^ (-α) * (φ ε)⁻¹ *
      ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ ε) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))
  let R₂ : ℝ → ℝ := fun ε ↦
    ε ^ (-α) *
      ((φ ε)⁻¹ * (∫ τ in (0 : ℝ)..T, G ((τ - t) / φ ε) * multiplierFlux x₀ θ τ) -
        multiplierFlux x₀ θ t - φ ε ^ (k + 1) * bias)
  have hR'_split : ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ →
      R' ε =ᵐ[P] fun ω ↦ R₁ ε ω + R₂ ε := fun {ε} hε ↦ by
    obtain ⟨hε_pos, hφ_pos, hlo, hhi⟩ := hε₀ hε
    have hlo0 : 0 ≤ t + φ ε * A := (half_pos ht0).le.trans hlo
    have hXε := hX ε hε_pos
    have hODE_cont : ContinuousOn (limitingODE x₀ θ) (Icc 0 T) :=
      limitingODE_continuousOn hT hθ.aestronglyMeasurable (fun s _ ↦ hθ.abs_le s)
    obtain ⟨MG, hMG⟩ := hGc.exists_bound
    have hg_int : IntervalIntegrable (fun τ : ℝ ↦ G ((τ - t) / φ ε)) volume 0 T :=
      intervalIntegrable_of_aestronglyMeasurable_bdd hT
        (hGc.measurable.comp ((measurable_id.sub_const t).div_const (φ ε))).aestronglyMeasurable
        (fun τ _ ↦ hMG ((τ - t) / φ ε))
    have hflux_cont : ContinuousOn (multiplierFlux x₀ θ) (Icc 0 T) :=
      (multiplierFlux_contDiff (x₀ := x₀) hθ).continuous.continuousOn
    have hflux_int :
        IntervalIntegrable (fun τ : ℝ ↦ G ((τ - t) / φ ε) * multiplierFlux x₀ θ τ) volume 0 T :=
      hg_int.mul_continuousOn (by rw [uIcc_of_le hT]; exact hflux_cont)
    have hmain_exp := (kernelEstimator_exponent_identities (k := k) hε_pos hHK1).2.2.1
    filter_upwards [hXε.ae_continuousOn] with ω hXc
    have hdiff_int : IntervalIntegrable
        (fun τ : ℝ ↦ G ((τ - t) / φ ε) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))) volume 0 T :=
      hg_int.mul_continuousOn
        (by rw [uIcc_of_le hT]; exact hθ.continuous.continuousOn.mul (hXc.sub hODE_cont))
    have hint_split :
        (∫ τ in (0 : ℝ)..T, G ((τ - t) / φ ε) * (θ τ * X ε τ ω)) =
          (∫ τ in (0 : ℝ)..T, G ((τ - t) / φ ε) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))) +
            ∫ τ in (0 : ℝ)..T, G ((τ - t) / φ ε) * multiplierFlux x₀ θ τ := by
      rw [← intervalIntegral.integral_add hdiff_int hflux_int]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [multiplierFlux_apply]
      ring
    simp only [R', hε, ↓reduceIte, Z, kernelEstimatorProd_apply, linearSDEStochIntegral_apply,
      W_main, R₁, R₂]
    rw [hint_split]
    calc ε ^ (-α) * ((φ ε)⁻¹ *
            ((∫ τ in (0 : ℝ)..T, G ((τ - t) / φ ε) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))) +
              (∫ τ in (0 : ℝ)..T, G ((τ - t) / φ ε) * multiplierFlux x₀ θ τ) +
              ε * hW.wienerIntegralL2 T.toNNReal
                (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ ε))) ω) -
            multiplierFlux x₀ θ t - φ ε ^ (k + 1) * bias) -
          φ ε ^ (-(H * K)) * hW.wienerIntegralL2 T.toNNReal
            (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ ε))) ω
        = ε ^ (-α) * (φ ε)⁻¹ *
            (∫ τ in (0 : ℝ)..T, G ((τ - t) / φ ε) * (θ τ * (X ε τ ω - limitingODE x₀ θ τ))) +
          ε ^ (-α) * ((φ ε)⁻¹ * (∫ τ in (0 : ℝ)..T, G ((τ - t) / φ ε) * multiplierFlux x₀ θ τ) -
            multiplierFlux x₀ θ t - φ ε ^ (k + 1) * bias) +
          (ε ^ (-α) * ε * (φ ε)⁻¹ - φ ε ^ (-(H * K))) *
            hW.wienerIntegralL2 T.toNNReal
              (toTimeLp T.toNNReal (fun τ ↦ G ((τ - t) / φ ε))) ω := by ring
      _ = _ := by rw [hmain_exp, sub_self, zero_mul, add_zero]
  obtain ⟨C₁, hC₁_nn, hR₁_sq⟩ :=
    integral_kernel_drift_err_sq_le t hH0 hK0 hK1 hHK hT hθ hG hW hX
  obtain ⟨C₂, hC₂_nn, hR₂_le⟩ :=
    abs_kernel_multiplierFlux_taylor_sub_le (x₀ := x₀) hθ hG ht0.le htT.le
  have hR₂_abs : Tendsto (fun ε : ℝ ↦ |R₂ ε|) (𝓝[>] 0) (𝓝 0) := by
    have hbound : ∀ᶠ ε in 𝓝[>] 0, |R₂ ε| ≤ C₂ * φ ε := by
      filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
      obtain ⟨hε_pos, hφ_pos, hlo, hhi⟩ := hε₀ hε
      have hlo0 : 0 ≤ t + φ ε * A := (half_pos ht0).le.trans hlo
      have hrem := hR₂_le hφ_pos hlo0 hhi
      have hpow_rem := (kernelEstimator_exponent_identities (k := k) hε_pos hHK1).2.2.2.2.1
      dsimp only [R₂]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε_pos _)]
      calc ε ^ (-α) *
            |(φ ε)⁻¹ * (∫ τ in (0 : ℝ)..T, G ((τ - t) / φ ε) * multiplierFlux x₀ θ τ) -
              multiplierFlux x₀ θ t - φ ε ^ (k + 1) * bias|
          ≤ ε ^ (-α) * (C₂ * φ ε ^ (k + 2)) :=
            mul_le_mul_of_nonneg_left hrem (Real.rpow_nonneg hε_pos.le _)
        _ = C₂ * (ε ^ (-α) * φ ε ^ (k + 2)) := by ring
        _ = C₂ * φ ε := by rw [hpow_rem]
    have hzero : Tendsto (fun ε : ℝ ↦ C₂ * φ ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hφ_tend.const_mul C₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (.of_forall fun _ ↦ abs_nonneg _) hbound
  have hR'_prob : ∀ η > 0, Tendsto (fun ε : ℝ ↦ P {ω | η ≤ ‖R' ε ω‖}) (𝓝[>] 0) (𝓝 0) := by
    intro η hη
    have hη2 : 0 < (η / 2) ^ 2 := by positivity
    have h1α_pos : 0 < 1 - α := by
      dsimp only [α]
      rw [one_sub_div hd_pos.ne']
      exact div_pos (by linarith) hd_pos
    have hR₂_ev : ∀ᶠ ε in 𝓝[>] 0, |R₂ ε| ≤ η / 2 :=
      hR₂_abs.eventually (ge_mem_nhds (half_pos hη))
    have hmeas_le : ∀ᶠ ε in 𝓝[>] 0,
        P {ω | η ≤ ‖R' ε ω‖} ≤
          ENNReal.ofReal (((η / 2) ^ 2)⁻¹ * (C₁ * ε ^ (2 * (1 - α)))) := by
      filter_upwards [Ioo_mem_nhdsGT hε₀_pos, hR₂_ev] with ε hε hR₂ε
      obtain ⟨hε_pos, hφ_pos, hlo, hhi⟩ := hε₀ hε
      have hlo0 : 0 ≤ t + φ ε * A := (half_pos ht0).le.trans hlo
      obtain ⟨hR₁_sq_int, hR₁_bound⟩ := hR₁_sq hε_pos hφ_pos hlo0 hhi
      have hsub_ae : ∀ᵐ ω ∂P, ω ∈ {ω | η ≤ ‖R' ε ω‖} →
          ω ∈ {ω | (η / 2) ^ 2 ≤ R₁ ε ω ^ 2} := by
        filter_upwards [hR'_split hε] with ω hω hmem
        change η ≤ ‖R' ε ω‖ at hmem
        rw [hω, Real.norm_eq_abs] at hmem
        have htri : η ≤ |R₁ ε ω| + |R₂ ε| := hmem.trans (abs_add_le _ _)
        have hhalf : η / 2 ≤ |R₁ ε ω| := by linarith
        have hsq := pow_le_pow_left₀ (by positivity) hhalf 2
        simpa only [sq_abs] using hsq
      have hmono : P {ω | η ≤ ‖R' ε ω‖} ≤ P {ω | (η / 2) ^ 2 ≤ R₁ ε ω ^ 2} :=
        measure_mono_ae hsub_ae
      have hmarkov : (η / 2) ^ 2 * P.real {ω | (η / 2) ^ 2 ≤ R₁ ε ω ^ 2} ≤
          ∫ ω, R₁ ε ω ^ 2 ∂P :=
        mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) hR₁_sq_int _
      have hreal_le : P.real {ω | (η / 2) ^ 2 ≤ R₁ ε ω ^ 2} ≤
          ((η / 2) ^ 2)⁻¹ * (C₁ * ε ^ (2 * (1 - α))) := by
        rw [← le_inv_mul_iff₀ hη2] at hmarkov
        exact hmarkov.trans (mul_le_mul_of_nonneg_left hR₁_bound (by positivity))
      have henn_eq : P {ω | (η / 2) ^ 2 ≤ R₁ ε ω ^ 2} =
          ENNReal.ofReal (P.real {ω | (η / 2) ^ 2 ≤ R₁ ε ω ^ 2}) :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      exact hmono.trans (henn_eq ▸ ENNReal.ofReal_le_ofReal hreal_le)
    have hrhs_tend :
        Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (((η / 2) ^ 2)⁻¹ * (C₁ * ε ^ (2 * (1 - α)))))
          (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun ε : ℝ ↦ ε ^ (2 * (1 - α))) (𝓝 0)
          (𝓝 ((0 : ℝ) ^ (2 * (1 - α)))) :=
        (Real.continuous_rpow_const (by positivity)).tendsto 0
      rw [Real.zero_rpow (by positivity)] at hpow
      have hr : Tendsto (fun ε : ℝ ↦ ((η / 2) ^ 2)⁻¹ * (C₁ * ε ^ (2 * (1 - α))))
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using
          ((hpow.mono_left nhdsWithin_le_nhds).const_mul C₁).const_mul ((η / 2) ^ 2)⁻¹
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
      (.of_forall fun _ ↦ bot_le) hmeas_le
  have hadd := ProbabilityMeasure.tendsto_add_of_tendsto_measure_norm_ge
    hW'_meas hW'_tend hR'_meas hR'_prob
  refine hadd.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [Measure.coe_toProbabilityMeasure, Measure.coe_toProbabilityMeasure]
  congr 1
  ext ω
  simp only [W', R', hε, ↓reduceIte, add_sub_cancel]

/-- Convergence in distribution (`TendstoInDistribution`) of the centered and rescaled kernel
estimator over positive noise levels `ε : Ioi (0 : ℝ)` along `atBot` against any real random
variable distributed as `gaussianReal 0 (singularKernelVar H K G).toNNReal`. -/
theorem kernelEstimator_tendstoInDistribution_gaussianReal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {k : ℕ}
    {H K x₀ T t L L₁ A B : ℝ} {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {G : ℝ → ℝ} {X : ℝ → ℝ → Ω → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : Ω' → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (ht0 : 0 < t) (htT : t < T)
    (hθ : IsInThetaClass (k + 1) L L₁ θ)
    (hG : IsOrderKernel k A B G)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hX : ∀ ε > 0, IsLinearBifbmSDESolution x₀ ε T θ W P (X ε))
    (hN : HasLaw N (gaussianReal 0 (singularKernelVar H K G).toNNReal) P') :
    let φ : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((k : ℝ) + 2 - H * K))
    let α : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K)
    let bias : ℝ := iteratedDeriv (k + 1) (multiplierFlux x₀ θ) t /
      (Nat.factorial (k + 1) : ℝ) * ∫ u : ℝ, G u * u ^ (k + 1)
    let Z : ℝ → Ω → ℝ := fun ε ω ↦ ε ^ (-α) * (kernelEstimatorProd hW T θ (X ε) G ε (φ ε) t ω -
      multiplierFlux x₀ θ t - φ ε ^ (k + 1) * bias)
    let : IsProbabilityMeasure P := hW.isProbabilityMeasure
    TendstoInDistribution (fun ε : Ioi (0 : ℝ) ↦ Z ε.1) atBot N (fun _ ↦ P) P' := by
  intro φ α bias Z
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hT : 0 ≤ T := ht0.le.trans htT.le
  refine ⟨fun ε ↦ ?_, hN.aemeasurable, ?_⟩
  · dsimp only [Z]
    exact (((aemeasurable_kernelEstimatorProd ε.1 (φ ε.1) t hT hθ hG hW (hX ε.1 ε.2)).sub_const
      _).sub_const _).const_mul _
  · have htend := (kernelEstimator_tendsto_gaussianReal hH0 hH1 hK0 hK1 hHK ht0 htT hθ hG hW hX).2
    have hcomp := (tendsto_comp_coe_Ioi_atBot (a := (0 : ℝ))).mpr htend
    have htarget : (gaussianReal 0 (singularKernelVar H K G).toNNReal).toProbabilityMeasure =
        (P'.map N).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective hN.map_eq.symm
    rw [htarget] at hcomp
    exact hcomp.congr fun ε ↦ ProbabilityMeasure.toMeasure_injective rfl

/-- Asymptotic normality of the centered and rescaled kernel estimator evaluated along the
canonical Duhamel solution `linearBifbmSDESolution x₀ ε θ W`. -/
theorem linearBifbmSDESolution_kernelEstimator_tendsto_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {H K x₀ T t L L₁ A B : ℝ}
    {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {G : ℝ → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (ht0 : 0 < t) (htT : t < T)
    (hθ : IsInThetaClass (k + 1) L L₁ θ)
    (hG : IsOrderKernel k A B G)
    (hW : IsBifractionalBrownianMotion H K W P) :
    let φ : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((k : ℝ) + 2 - H * K))
    let α : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K)
    let bias : ℝ := iteratedDeriv (k + 1) (multiplierFlux x₀ θ) t /
      (Nat.factorial (k + 1) : ℝ) * ∫ u : ℝ, G u * u ^ (k + 1)
    let Z : ℝ → Ω → ℝ := fun ε ω ↦ ε ^ (-α) *
      (kernelEstimatorProd hW T θ (linearBifbmSDESolution x₀ ε θ W) G ε (φ ε) t ω -
        multiplierFlux x₀ θ t - φ ε ^ (k + 1) * bias)
    let : IsProbabilityMeasure P := hW.isProbabilityMeasure
    0 < singularKernelVar H K G ∧
      Tendsto (fun ε : ℝ ↦ (P.map (Z ε)).toProbabilityMeasure) (𝓝[>] 0)
        (𝓝 (gaussianReal 0 (singularKernelVar H K G).toNNReal).toProbabilityMeasure) :=
  kernelEstimator_tendsto_gaussianReal hH0 hH1 hK0 hK1 hHK ht0 htT hθ hG hW
    (fun _ _ ↦ isLinearBifbmSDESolution_linearBifbmSDESolution (ht0.le.trans htT.le)
      hθ.aestronglyMeasurable (fun s _ ↦ hθ.abs_le s) hW)

/-- Convergence in distribution (`TendstoInDistribution`) along `𝓝[>] 0` on `ℝ` for the centered
and rescaled kernel estimator evaluated on `linearBifbmSDESolution x₀ ε θ W`. -/
theorem linearBifbmSDESolution_kernelEstimator_tendstoInDistribution_gaussianReal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {k : ℕ}
    {H K x₀ T t L L₁ A B : ℝ} {θ : ℝ → ℝ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {G : ℝ → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P'] {N : Ω' → ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K ≤ 1) (hHK : 1 / 2 < H * K)
    (ht0 : 0 < t) (htT : t < T)
    (hθ : IsInThetaClass (k + 1) L L₁ θ)
    (hG : IsOrderKernel k A B G)
    (hW : IsBifractionalBrownianMotion H K W P)
    (hN : HasLaw N (gaussianReal 0 (singularKernelVar H K G).toNNReal) P') :
    let φ : ℝ → ℝ := fun ε ↦ ε ^ (1 / ((k : ℝ) + 2 - H * K))
    let α : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 2 - H * K)
    let bias : ℝ := iteratedDeriv (k + 1) (multiplierFlux x₀ θ) t /
      (Nat.factorial (k + 1) : ℝ) * ∫ u : ℝ, G u * u ^ (k + 1)
    let Z : ℝ → Ω → ℝ := fun ε ω ↦ ε ^ (-α) *
      (kernelEstimatorProd hW T θ (linearBifbmSDESolution x₀ ε θ W) G ε (φ ε) t ω -
        multiplierFlux x₀ θ t - φ ε ^ (k + 1) * bias)
    let : IsProbabilityMeasure P := hW.isProbabilityMeasure
    TendstoInDistribution Z (𝓝[>] 0) N (fun _ ↦ P) P' := by
  intro φ α bias Z
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hT : 0 ≤ T := ht0.le.trans htT.le
  have hsol : ∀ ε : ℝ,
      IsLinearBifbmSDESolution x₀ ε T θ W P (linearBifbmSDESolution x₀ ε θ W) := fun ε ↦
    isLinearBifbmSDESolution_linearBifbmSDESolution hT hθ.aestronglyMeasurable
      (fun s _ ↦ hθ.abs_le s) hW
  refine ⟨fun ε ↦ ?_, hN.aemeasurable, ?_⟩
  · dsimp only [Z]
    exact (((aemeasurable_kernelEstimatorProd ε (φ ε) t hT hθ hG hW (hsol ε)).sub_const
      _).sub_const _).const_mul _
  · have htend :=
      (linearBifbmSDESolution_kernelEstimator_tendsto_gaussianReal (x₀ := x₀) hH0 hH1 hK0 hK1
        hHK ht0 htT hθ hG hW).2
    have htarget : (gaussianReal 0 (singularKernelVar H K G).toNNReal).toProbabilityMeasure =
        (P'.map N).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective hN.map_eq.symm
    rw [htarget] at htend
    exact htend.congr fun ε ↦ ProbabilityMeasure.toMeasure_injective rfl

end Papers.arxiv_2406_07889
