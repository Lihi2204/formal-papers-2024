module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems",
   arXiv:2410.13089 (v1), https://arxiv.org/abs/2410.13089v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13089.RandomLoSPhases
public import Papers.arxiv_2410_13089.RelativeDifference

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional CLT, Asymptotic Scaling Laws, and Product Witness

This module formalizes the two-dimensional central limit theorem for per-RIS hop inner products, the
asymptotic channel-gain scaling law, the subleading relative-difference asymptotics, and a concrete
infinite-product probability-space witness for Sections IV and V of Matteo Nerini, Gabriele Gradoni,
and Bruno Clerckx, *"Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems"*,
`arXiv:2410.13089v1`, under standard Lean axioms.

## Main declarations

* `tendstoInDistribution_losHopInnerProduct_clt`, `tendsto_expected_physicsLoSGain_div_scalingLaw`,
  `tendsto_sqrt_mul_shifted_norm_sq_div_sub_one`, `tendsto_sqrt_mul_relativeGainDiff_expectedLoS`,
  `tendsto_relativeGainDiff_expectedLoS_div_theoretical`: `𝒞𝒩(0, 1)` convergence in distribution of
  `N_I^{-1/2}`-normalized hop inner products, asymptotic exactness of `physicsAvgChannelGain`, and
  exact `Θ(N_I^{-1/2})` asymptotic equivalence between the true expected-gain relative difference
  and `theoreticalRelativeDiff`.
* `witnessLoSPhiRL`, `witnessLoSPhiIT`, `witnessLoSAlpha`, `witnessLoSBeta`,
  `iIndepFun_witnessLoSAngleFamily`, `isUniform_witnessLoSAngleFamily`,
  `scalingLaws_multiRis_witness`: concrete i.i.d. `Uniform[0, 2π]` realization on
  `(ℕ → ℝ, unitPhaseProductMeasure)` and joint multi-RIS (`L = 2`) non-vacuity witness.

## Source correspondence

* `main.tex`, Section IV-A (lines 373–384, Eqs. (25)–(26)) and Section V
  (line 428): `tendstoInDistribution_losHopInnerProduct_clt`,
  `tendsto_expected_physicsLoSGain_div_scalingLaw`.
* `main.tex`, Section V (lines 418–435, Eqs. (32)–(33)):
  `tendsto_sqrt_mul_shifted_norm_sq_div_sub_one`, `tendsto_sqrt_mul_relativeGainDiff_expectedLoS`,
  `tendsto_relativeGainDiff_expectedLoS_div_theoretical`, `scalingLaws_multiRis_witness`.

## Formalization Notes

Global per-RIS phase maximization in `optimalPhysicsLoSGain` uses `optimalPhysicsPhase` as
established in `LoSOptimization.lean` and documented in `README.md#formalization-notes`. None in the
probabilistic CLT
or asymptotic scaling-law derivations of Sections IV and V.
-/

public section

namespace Papers.arxiv_2410_13089

open MeasureTheory ProbabilityTheory

/-! ### 1. Two-Dimensional CLT and Asymptotic Scaling Laws (`N_I → ∞`) -/

section AsymptoticScalingLaws

/-- Two-dimensional central limit theorem for each normalized LoS hop inner product: as `N_I → ∞`,
`((Real.sqrt N_I)⁻¹ : ℂ) * losHopInnerProduct ... N_I ℓ ω` converges in distribution to the
standard circularly symmetric complex Gaussian `circularComplexGaussianMeasure 1`. -/
theorem tendstoInDistribution_losHopInnerProduct_clt
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P)
    (ℓ : Fin (m + 1)) :
    TendstoInDistribution
      (fun (N_I : ℕ) ω ↦
        ((Real.sqrt (N_I : ℝ))⁻¹ : ℂ) * losHopInnerProduct φRL φIT α β N_I ℓ ω)
      Filter.atTop (id : ℂ → ℂ) (fun _ ↦ P)
      (circularComplexGaussianMeasure 1) := by
  simp_rw [losHopInnerProduct_eq_sum_wrappedHopPhase]
  exact tendstoInDistribution_unitCirclePhase_clt
    (iIndepFun_wrappedHopPhase_single hindep (fun idx ↦ (hunif idx).aemeasurable) ℓ)
    (isUniform_wrappedHopPhase hindep hunif ℓ)

/-- Asymptotic exactness of the closed-form physics-compliant scaling law: for nonzero total path
gain `totalPathGain ΛRL ΛInter ΛIT ≠ 0`, the ratio of the true expected optimal LoS channel gain to
`physicsAvgChannelGain` converges to `1` as `N_I → ∞`. -/
theorem tendsto_expected_physicsLoSGain_div_scalingLaw
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ΛRL ΛIT : ℝ} {ΛInter : Fin m → ℝ}
    (hΛ : totalPathGain ΛRL ΛInter ΛIT ≠ 0)
    {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P) :
    Filter.Tendsto
      (fun N_I : ℕ ↦
        (∫ ω, optimalPhysicsLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P) /
          physicsAvgChannelGain (totalPathGain ΛRL ΛInter ΛIT) (m + 1) N_I)
      Filter.atTop (nhds 1) := by
  have := hindep.isProbabilityMeasure
  let singleRatio : ℕ → ℝ := fun N_I ↦
    (∫ ω, (‖∑ k ∈ Finset.range N_I,
      Complex.exp ((wrappedHopPhase φRL φIT α β 0 k ω : ℂ) * Complex.I)‖ + (N_I : ℝ)) ^ 2 ∂P) /
      ((N_I : ℝ) ^ 2 + Real.sqrt (Real.pi * (N_I : ℝ)) * (N_I : ℝ) + (N_I : ℝ))
  have hsingle : Filter.Tendsto singleRatio Filter.atTop (nhds 1) :=
    tendsto_integral_norm_add_sq_div_unitCirclePhase
      (iIndepFun_wrappedHopPhase_single hindep (fun idx ↦ (hunif idx).aemeasurable) 0)
      (isUniform_wrappedHopPhase hindep hunif 0)
  have hpow : Filter.Tendsto (fun N_I : ℕ ↦ singleRatio N_I ^ (m + 1)) Filter.atTop (nhds 1) := by
    simpa using hsingle.pow (m + 1)
  have hΛ_sq_ne : (totalPathGain ΛRL ΛInter ΛIT) ^ 2 ≠ 0 := pow_ne_zero 2 hΛ
  refine hpow.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with N_I _hN
  rw [integral_optimalPhysicsLoSGain_eq_pow ΛRL ΛIT ΛInter hindep hunif N_I,
    physicsAvgChannelGain_def, mul_div_mul_left _ _ hΛ_sq_ne, ← div_pow]
  simp_rw [losHopInnerProduct_eq_sum_wrappedHopPhase]
  dsimp only [singleRatio]

/-- Exact subleading `Θ(n^{-1/2})` limit for a single i.i.d. uniform-phase sum:
`√n * (𝔼[(‖∑_{k < n} e^{i ψ_k}‖ + n) ^ 2] / n ^ 2 - 1) → √π` as `n → ∞`. -/
theorem tendsto_sqrt_mul_shifted_norm_sq_div_sub_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ψ : ℕ → Ω → ℝ} (hindep : iIndepFun ψ P)
    (hψ : ∀ k, pdf.IsUniform (ψ k) (Set.Icc 0 (2 * Real.pi)) P) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt (n : ℝ) *
        ((∫ ω, (‖∑ k ∈ Finset.range n, Complex.exp ((ψ k ω : ℂ) * Complex.I)‖ +
          (n : ℝ)) ^ 2 ∂P) / (n : ℝ) ^ 2 - 1))
      Filter.atTop (nhds (Real.sqrt Real.pi)) := by
  have := hindep.isProbabilityMeasure
  let S : ℕ → Ω → ℂ := fun n ω ↦ ∑ k ∈ Finset.range n, Complex.exp ((ψ k ω : ℂ) * Complex.I)
  let I : ℕ → ℝ := fun n ↦ ∫ ω, ‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) * S n ω‖ ∂P
  have hI : Filter.Tendsto I Filter.atTop (nhds (Real.sqrt (Real.pi / 4))) :=
    tendsto_integral_norm_unitCirclePhase_clt hindep hψ
  have hsqrt_inv :
      Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have htwo_sqrt : 2 * Real.sqrt (Real.pi / 4) = Real.sqrt Real.pi := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    ring
  have hlim :
      Filter.Tendsto (fun n : ℕ ↦ 2 * I n + (Real.sqrt (n : ℝ))⁻¹)
        Filter.atTop (nhds (Real.sqrt Real.pi)) := by
    have h0 := ((tendsto_const_nhds (x := (2 : ℝ))).mul hI).add hsqrt_inv
    rwa [htwo_sqrt, add_zero] at h0
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_pos.ne'
  have hS_aem : AEMeasurable (S n) P :=
    Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
      (by fun_prop : Continuous fun θ : ℝ ↦
        Complex.exp ((θ : ℂ) * Complex.I)).measurable.comp_aemeasurable (hψ k).aemeasurable
  have hS_norm_int : Integrable (fun ω ↦ ‖S n ω‖) P := by
    refine Integrable.of_bound hS_aem.norm.aestronglyMeasurable n
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc
      ‖S n ω‖ ≤ ∑ k ∈ Finset.range n, ‖Complex.exp ((ψ k ω : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ = n := by simp
  have hS_sq_int : Integrable (fun ω ↦ ‖S n ω‖ ^ 2) P := by
    refine Integrable.of_bound (hS_aem.norm.pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc
      ‖S n ω‖ ≤ ∑ k ∈ Finset.range n, ‖Complex.exp ((ψ k ω : ℂ) * Complex.I)‖ := norm_sum_le _ _
      _ = n := by simp
  have hS_eq_I : ∫ ω, ‖S n ω‖ ∂P = Real.sqrt (n : ℝ) * I n := by
    have hpt (ω : Ω) :
        ‖S n ω‖ = Real.sqrt (n : ℝ) * ‖((Real.sqrt (n : ℝ))⁻¹ : ℂ) * S n ω‖ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]
    simp_rw [hpt, integral_const_mul]
    rfl
  have hexp :
      (fun ω ↦ (‖S n ω‖ + (n : ℝ)) ^ 2) =
        fun ω ↦ ‖S n ω‖ ^ 2 + (2 * (n : ℝ)) * ‖S n ω‖ + (n : ℝ) ^ 2 := by
    ext ω; ring
  have hnum :
      ∫ ω, (‖S n ω‖ + (n : ℝ)) ^ 2 ∂P =
        (n : ℝ) + (2 * (n : ℝ)) * (Real.sqrt (n : ℝ) * I n) + (n : ℝ) ^ 2 := by
    rw [hexp,
      integral_add (f := fun ω ↦ ‖S n ω‖ ^ 2 + (2 * (n : ℝ)) * ‖S n ω‖)
        (g := fun _ ↦ (n : ℝ) ^ 2)
        (hS_sq_int.add (hS_norm_int.const_mul (2 * (n : ℝ)))) (integrable_const _),
      integral_add (f := fun ω ↦ ‖S n ω‖ ^ 2) (g := fun ω ↦ (2 * (n : ℝ)) * ‖S n ω‖)
        hS_sq_int (hS_norm_int.const_mul (2 * (n : ℝ))),
      integral_const_mul, integral_norm_sum_cexp_sq hindep hψ n, hS_eq_I,
      integral_const, probReal_univ, one_smul]
  change _ = Real.sqrt (n : ℝ) * ((∫ ω, (‖S n ω‖ + (n : ℝ)) ^ 2 ∂P) / (n : ℝ) ^ 2 - 1)
  rw [hnum]
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  field_simp [hn_ne, hsqrt_ne]
  rw [hsq]
  ring

/-- Exact first-order asymptotic scaling `(m + 1) * √π` for `√N_I` times the true relative
difference between expected optimal physics-compliant and widely used LoS channel gains. -/
theorem tendsto_sqrt_mul_relativeGainDiff_expectedLoS
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ΛRL ΛIT : ℝ} {ΛInter : Fin m → ℝ}
    (hΛ : totalPathGain ΛRL ΛInter ΛIT ≠ 0)
    {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P) :
    Filter.Tendsto
      (fun N_I : ℕ ↦ Real.sqrt (N_I : ℝ) *
        relativeGainDiff
          (∫ ω, optimalPhysicsLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P)
          (∫ ω, optimalWidelyUsedLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P))
      Filter.atTop (nhds (((m + 1 : ℕ) : ℝ) * Real.sqrt Real.pi)) := by
  have := hindep.isProbabilityMeasure
  let ψ : ℕ → Ω → ℝ := wrappedHopPhase φRL φIT α β 0
  have hψ_indep : iIndepFun ψ P :=
    iIndepFun_wrappedHopPhase_single hindep (fun idx ↦ (hunif idx).aemeasurable) 0
  have hψ_unif : ∀ k, pdf.IsUniform (ψ k) (Set.Icc 0 (2 * Real.pi)) P :=
    isUniform_wrappedHopPhase hindep hunif 0
  let u : ℕ → ℝ := fun n ↦
    (∫ ω, (‖∑ k ∈ Finset.range n, Complex.exp ((ψ k ω : ℂ) * Complex.I)‖ + (n : ℝ)) ^ 2 ∂P) /
      (n : ℝ) ^ 2 - 1
  have hu_sqrt :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * u n)
        Filter.atTop (nhds (Real.sqrt Real.pi)) :=
    tendsto_sqrt_mul_shifted_norm_sq_div_sub_one hψ_indep hψ_unif
  have hsqrt_inv :
      Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
    have hprod :
        Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * u n))
          Filter.atTop (nhds 0) := by
      simpa using hsqrt_inv.mul hu_sqrt
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
  have hbase : Filter.Tendsto (fun n : ℕ ↦ 1 + u n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hu_zero
  have hgeom_lim : ∀ k : ℕ,
      Filter.Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range k, (1 + u n) ^ j)
        Filter.atTop (nhds (k : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      simp only [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      exact ih.add (by simpa using hbase.pow j)
  have hlim :
      Filter.Tendsto
        (fun n : ℕ ↦ (Real.sqrt (n : ℝ) * u n) * ∑ j ∈ Finset.range (m + 1), (1 + u n) ^ j)
        Filter.atTop (nhds (((m + 1 : ℕ) : ℝ) * Real.sqrt Real.pi)) := by
    simpa [mul_comm] using hu_sqrt.mul (hgeom_lim (m + 1))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with N_I hN
  have hN_pos : (0 : ℝ) < N_I := Nat.cast_pos.mpr hN
  have hN_sq_ne : (N_I : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hN_pos.ne'
  have hwide_ne :
      widelyUsedAvgChannelGain (totalPathGain ΛRL ΛInter ΛIT) (m + 1) N_I ≠ 0 :=
    (widelyUsedAvgChannelGain_pos hΛ (m + 1) hN).ne'
  have hS0 :
      ∫ ω, (‖losHopInnerProduct φRL φIT α β N_I 0 ω‖ + (N_I : ℝ)) ^ 2 ∂P =
        (1 + u N_I) * (N_I : ℝ) ^ 2 := by
    simp_rw [losHopInnerProduct_eq_sum_wrappedHopPhase]
    dsimp only [u, ψ]
    rw [add_sub_cancel, div_mul_cancel₀ _ hN_sq_ne]
  have hrel :
      relativeGainDiff
        (∫ ω, optimalPhysicsLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P)
        (∫ ω, optimalWidelyUsedLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P) =
      (1 + u N_I) ^ (m + 1) - 1 := by
    rw [integral_optimalPhysicsLoSGain_eq_pow ΛRL ΛIT ΛInter hindep hunif N_I,
      integral_optimalWidelyUsedLoSGain, relativeGainDiff_def, hS0, mul_pow, ← pow_mul]
    have hphys_eq :
        (totalPathGain ΛRL ΛInter ΛIT) ^ 2 * ((1 + u N_I) ^ (m + 1) * (N_I : ℝ) ^ (2 * (m + 1))) =
          (1 + u N_I) ^ (m + 1) *
            widelyUsedAvgChannelGain (totalPathGain ΛRL ΛInter ΛIT) (m + 1) N_I := by
      rw [widelyUsedAvgChannelGain_def]
      ring
    rw [hphys_eq, sub_div, mul_div_cancel_right₀ _ hwide_ne, div_self hwide_ne]
  have hgeom :
      (1 + u N_I) ^ (m + 1) - 1 =
        u N_I * ∑ j ∈ Finset.range (m + 1), (1 + u N_I) ^ j := by
    have h := geom_sum_mul (1 + u N_I) (m + 1)
    linarith
  rw [hrel, hgeom, mul_assoc]

/-- Asymptotic equivalence of the true expected-gain relative difference and
`theoreticalRelativeDiff (m + 1) N_I`: their ratio converges to `1` as `N_I → ∞`. -/
theorem tendsto_relativeGainDiff_expectedLoS_div_theoretical
    {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ΛRL ΛIT : ℝ} {ΛInter : Fin m → ℝ}
    (hΛ : totalPathGain ΛRL ΛInter ΛIT ≠ 0)
    {φRL φIT : ℕ → Ω → ℝ} {α β : Fin m → ℕ → Ω → ℝ}
    (hindep : iIndepFun (losAngleFamily φRL φIT α β) P)
    (hunif : ∀ idx, pdf.IsUniform (losAngleFamily φRL φIT α β idx)
      (Set.Icc 0 (2 * Real.pi)) P) :
    Filter.Tendsto
      (fun N_I : ℕ ↦
        relativeGainDiff
          (∫ ω, optimalPhysicsLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P)
          (∫ ω, optimalWidelyUsedLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P) /
        theoreticalRelativeDiff (m + 1) N_I)
      Filter.atTop (nhds 1) := by
  have hnum := tendsto_sqrt_mul_relativeGainDiff_expectedLoS hΛ hindep hunif
  have hden := tendsto_sqrt_mul_theoreticalRelativeDiff (m + 1)
  have hc_pos : 0 < ((m + 1 : ℕ) : ℝ) * Real.sqrt Real.pi := by positivity
  have hdiv :
      Filter.Tendsto
        (fun N_I : ℕ ↦
          (Real.sqrt (N_I : ℝ) *
            relativeGainDiff
              (∫ ω, optimalPhysicsLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P)
              (∫ ω, optimalWidelyUsedLoSGain ΛRL ΛIT ΛInter φRL φIT α β N_I ω ∂P)) /
          (Real.sqrt (N_I : ℝ) * theoreticalRelativeDiff (m + 1) N_I))
        Filter.atTop (nhds 1) := by
    have h0 := hnum.div hden hc_pos.ne'
    rw [div_self hc_pos.ne'] at h0
    exact h0
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with N_I hN
  have hsqrt_ne : Real.sqrt (N_I : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  exact mul_div_mul_left _ _ hsqrt_ne

end AsymptoticScalingLaws

/-! ### 2. Concrete Intended-Domain Probability-Space Witness -/

section ConcreteProbabilityWitness

private def losAngleTag {m : ℕ} : LoSAngleIdx m → ℕ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl ()) => 1
  | Sum.inr (Sum.inr (Sum.inl r)) => 2 + 2 * r.1
  | Sum.inr (Sum.inr (Sum.inr r)) => 3 + 2 * r.1

private lemma injective_losAngleTag {m : ℕ} : Function.Injective (losAngleTag (m := m)) := by
  rintro (⟨⟩ | ⟨⟨⟩ | (r₁ | r₂)⟩) (⟨⟩ | ⟨⟨⟩ | (s₁ | s₂)⟩) h <;>
    simp only [losAngleTag] at h <;>
    first | rfl | omega | (congr 3; exact Fin.ext (by omega))

private def losAngleCoord (m : ℕ) (p : LoSAngleIdx m × ℕ) : ℕ :=
  Nat.pair (losAngleTag p.1) p.2

private lemma injective_losAngleCoord (m : ℕ) : Function.Injective (losAngleCoord m) := by
  rintro ⟨idx₁, n₁⟩ ⟨idx₂, n₂⟩ h
  rcases Nat.pair_eq_pair.mp h with ⟨h₁, rfl⟩
  exact Prod.ext (injective_losAngleTag h₁) rfl

/-- Concrete last-RIS-to-receiver random LoS angle array on `(ℕ → ℝ, unitPhaseProductMeasure)`. -/
def witnessLoSPhiRL (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω (Nat.pair 0 n)

/-- Concrete transmitter-to-first-RIS random LoS angle array on
`(ℕ → ℝ, unitPhaseProductMeasure)`. -/
def witnessLoSPhiIT (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω (Nat.pair 1 n)

/-- Concrete incoming inter-RIS random LoS angle array `α` on `(ℕ → ℝ, unitPhaseProductMeasure)`. -/
def witnessLoSAlpha (m : ℕ) (r : Fin m) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω (Nat.pair (2 + 2 * r.1) n)

/-- Concrete outgoing inter-RIS random LoS angle array `β` on `(ℕ → ℝ, unitPhaseProductMeasure)`. -/
def witnessLoSBeta (m : ℕ) (r : Fin m) (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω (Nat.pair (3 + 2 * r.1) n)

theorem witnessLoSPhiRL_def (n : ℕ) (ω : ℕ → ℝ) :
    witnessLoSPhiRL n ω = ω (Nat.pair 0 n) := by
  rfl

theorem witnessLoSPhiIT_def (n : ℕ) (ω : ℕ → ℝ) :
    witnessLoSPhiIT n ω = ω (Nat.pair 1 n) := by
  rfl

theorem witnessLoSAlpha_def (m : ℕ) (r : Fin m) (n : ℕ) (ω : ℕ → ℝ) :
    witnessLoSAlpha m r n ω = ω (Nat.pair (2 + 2 * r.1) n) := by
  rfl

theorem witnessLoSBeta_def (m : ℕ) (r : Fin m) (n : ℕ) (ω : ℕ → ℝ) :
    witnessLoSBeta m r n ω = ω (Nat.pair (3 + 2 * r.1) n) := by
  rfl

private lemma losAngleFamily_witness_eq (m : ℕ) (p : LoSAngleIdx m × ℕ) (ω : ℕ → ℝ) :
    losAngleFamily witnessLoSPhiRL witnessLoSPhiIT (witnessLoSAlpha m) (witnessLoSBeta m) p ω =
      ω (losAngleCoord m p) := by
  rcases p with ⟨⟨⟩ | ⟨⟨⟩ | (r | r)⟩, n⟩ <;>
    simp [losAngleCoord, losAngleTag, witnessLoSPhiRL_def, witnessLoSPhiIT_def,
      witnessLoSAlpha_def, witnessLoSBeta_def]

/-- Mutual independence of the concrete physical LoS angle family on
`(ℕ → ℝ, unitPhaseProductMeasure)` for any cascade depth `m + 1`. -/
theorem iIndepFun_witnessLoSAngleFamily (m : ℕ) :
    iIndepFun
      (losAngleFamily witnessLoSPhiRL witnessLoSPhiIT (witnessLoSAlpha m) (witnessLoSBeta m))
      unitPhaseProductMeasure := by
  have heq :
      losAngleFamily witnessLoSPhiRL witnessLoSPhiIT (witnessLoSAlpha m) (witnessLoSBeta m) =
        fun p (ω : ℕ → ℝ) ↦ ω (losAngleCoord m p) := by
    ext p ω; exact losAngleFamily_witness_eq m p ω
  rw [heq]
  exact iIndepFun_coord_unitPhaseProductMeasure.precomp (injective_losAngleCoord m)

/-- Uniformity on `Set.Icc 0 (2 * Real.pi)` of every coordinate in the concrete physical LoS angle
family on `(ℕ → ℝ, unitPhaseProductMeasure)`. -/
theorem isUniform_witnessLoSAngleFamily (m : ℕ) (idx : LoSAngleIdx m × ℕ) :
    pdf.IsUniform
      (losAngleFamily witnessLoSPhiRL witnessLoSPhiIT (witnessLoSAlpha m) (witnessLoSBeta m) idx)
      (Set.Icc 0 (2 * Real.pi)) unitPhaseProductMeasure := by
  have heq :
      losAngleFamily witnessLoSPhiRL witnessLoSPhiIT (witnessLoSAlpha m) (witnessLoSBeta m) idx =
        fun ω : ℕ → ℝ ↦ ω (losAngleCoord m idx) := by
    ext ω; exact losAngleFamily_witness_eq m idx ω
  rw [heq]
  exact isUniform_coord_unitPhaseProductMeasure (losAngleCoord m idx)

/-- Concrete multi-RIS (`m = 1`, `L = 2`) probability-space witness on
`(ℕ → ℝ, unitPhaseProductMeasure)` with unit path gains (`ΛRL = 1`, `ΛIT = 1`, `ΛInter = 1`),
jointly certifying probability measure structure, nonzero path gain, mutually independent
`Uniform[0, 2π]` physical angles, and convergence to `1` for both the physics-compliant gain
scaling-law ratio and the relative-difference scaling-law ratio. -/
theorem scalingLaws_multiRis_witness :
    IsProbabilityMeasure unitPhaseProductMeasure ∧
      totalPathGain (1 : ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)) (1 : ℝ) ≠ 0 ∧
      iIndepFun
        (losAngleFamily witnessLoSPhiRL witnessLoSPhiIT (witnessLoSAlpha 1) (witnessLoSBeta 1))
        unitPhaseProductMeasure ∧
      (∀ idx : LoSAngleIdx 1 × ℕ,
        pdf.IsUniform
          (losAngleFamily witnessLoSPhiRL witnessLoSPhiIT (witnessLoSAlpha 1) (witnessLoSBeta 1)
            idx)
          (Set.Icc 0 (2 * Real.pi)) unitPhaseProductMeasure) ∧
      Filter.Tendsto
        (fun N_I : ℕ ↦
          (∫ ω, optimalPhysicsLoSGain 1 1 (fun _ : Fin 1 ↦ 1) witnessLoSPhiRL witnessLoSPhiIT
              (witnessLoSAlpha 1) (witnessLoSBeta 1) N_I ω ∂unitPhaseProductMeasure) /
            physicsAvgChannelGain (totalPathGain 1 (fun _ : Fin 1 ↦ 1) 1) 2 N_I)
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun N_I : ℕ ↦
          relativeGainDiff
            (∫ ω, optimalPhysicsLoSGain 1 1 (fun _ : Fin 1 ↦ 1) witnessLoSPhiRL witnessLoSPhiIT
                (witnessLoSAlpha 1) (witnessLoSBeta 1) N_I ω ∂unitPhaseProductMeasure)
            (∫ ω, optimalWidelyUsedLoSGain 1 1 (fun _ : Fin 1 ↦ 1) witnessLoSPhiRL witnessLoSPhiIT
                (witnessLoSAlpha 1) (witnessLoSBeta 1) N_I ω ∂unitPhaseProductMeasure) /
          theoreticalRelativeDiff 2 N_I)
        Filter.atTop (nhds 1) := by
  have hΛ : totalPathGain (1 : ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)) (1 : ℝ) ≠ 0 := by
    rw [totalPathGain_def]
    simp
  exact ⟨inferInstance, hΛ, iIndepFun_witnessLoSAngleFamily 1,
    isUniform_witnessLoSAngleFamily 1,
    tendsto_expected_physicsLoSGain_div_scalingLaw hΛ
      (iIndepFun_witnessLoSAngleFamily 1) (isUniform_witnessLoSAngleFamily 1),
    tendsto_relativeGainDiff_expectedLoS_div_theoretical hΛ
      (iIndepFun_witnessLoSAngleFamily 1) (isUniform_witnessLoSAngleFamily 1)⟩

end ConcreteProbabilityWitness

end Papers.arxiv_2410_13089
