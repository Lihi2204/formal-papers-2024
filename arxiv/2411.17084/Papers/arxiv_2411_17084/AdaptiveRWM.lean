module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17084.RWMKernelRegularity
public import Papers.arxiv_2411_17084.RWMLyapunov
public import Papers.arxiv_2411_17084.UpperBounds

import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Subgeometric Lower and Upper Convergence Bounds for Adaptive Random-Walk Metropolis

This module establishes the main subgeometric convergence lower and upper bounds for the adaptive
covariance random-walk Metropolis (RWM) algorithm on subexponential target potentials on `ℝ^d` in
Section 6 of Austin Brown and Jeffrey S. Rosenthal, *Upper and lower bounds on the subgeometric
convergence of adaptive Markov chain Monte Carlo* (`arXiv:2411.17084`), in Lean with standard
axioms, together with an explicit non-constant state-dependent adaptive covariance witness.

## Main declarations

* `Papers.arxiv_2411_17084.rwmTargetMeasure_tail_ge`: polynomial tail lower bound
  `C * r ^ (-κ) ≤ (rwmTargetMeasure U).real {x | r ≤ exp (U x)}` (`r ≥ 1`) for the target measure
  of a subexponential potential on `ℝ^d` (`1 ≤ d`).
* `Papers.arxiv_2411_17084.proposition_adaptive_rwm_result`: universal bounded-Wasserstein
  stretched-exponential lower bound `M_* exp(-c_* t^(m / (2 - m)))` over all adaptation plans for
  adaptive RWM on subexponential potentials.
* `Papers.arxiv_2411_17084.proposition_adaptive_rwm_ub_tv`,
  `Papers.arxiv_2411_17084.proposition_adaptive_rwm_ub`,
  `Papers.arxiv_2411_17084.proposition_adaptive_rwm_ub_eventually`: quantitative subgeometric
  total-variation and bounded-Wasserstein upper bounds for adaptive RWM under almost-sure covariance
  increment decay `‖Γ_{t + 1} - Γ_t‖_F / G(t) → 0`.
* `Papers.arxiv_2411_17084.rwmStateAdaptiveScale`,
  `Papers.arxiv_2411_17084.rwmStateAdaptiveUpdate`,
  `Papers.arxiv_2411_17084.rwmStateAdaptivePlan`,
  `Papers.arxiv_2411_17084.rwmStateAdaptivePlan_ne_constAdaptationPlan`,
  `Papers.arxiv_2411_17084.smoothPowerPotential_adaptive_rwm_bounds`: explicit non-constant,
  state-dependent covariance adaptation plan on `smoothPowerPotential d m` instantiating both the
  lower and upper subgeometric bounds.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 6:
  * `\label{proposition:adaptive_rwm_result}` and proof (lines 1135–1143, 1287–1318):
    `rwmTargetMeasure_tail_ge`, `proposition_adaptive_rwm_result`.
  * Proposition 14 and proof (lines 1324–1377):
    `proposition_adaptive_rwm_ub_tv`, `proposition_adaptive_rwm_ub`,
    `proposition_adaptive_rwm_ub_eventually`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal Topology Matrix MatrixOrder

namespace Papers.arxiv_2411_17084

/-! ### 1. Target Tail Lower Bound and Adaptive RWM Lower Bound (Proposition 12) -/

section AdaptiveRWMLowerBound

private lemma norm_single_one_fin {d : ℕ} (hd : 1 ≤ d) :
    ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ = 1 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hsq : ‖EuclideanSpace.single i₀ (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single i₀]
    · simp [EuclideanSpace.single]
    · intro j _ hj
      simp [EuclideanSpace.single, hj]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i₀))
  nlinarith [norm_nonneg (EuclideanSpace.single i₀ (1 : ℝ))]

/-- **Target tail lower bound for subexponential potentials**: when `1 ≤ d` and
`IsSubexponentialPotential U m` holds, there exist `κ > 0` and `C ∈ (0, 1]` such that
`C * r ^ (-κ) ≤ (rwmTargetMeasure U).real {x | r ≤ Real.exp (U x)}` for all `r ≥ 1`. -/
theorem rwmTargetMeasure_tail_ge {d : ℕ} (hd : 1 ≤ d)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ} (hU : IsSubexponentialPotential U m) :
    ∃ (κ : ℝ), 0 < κ ∧ ∃ C ∈ Ioc (0 : ℝ) 1,
      ∀ r ≥ 1, C * r ^ (-κ) ≤ (rwmTargetMeasure U).real {x | r ≤ Real.exp (U x)} := by
  let _ : IsProbabilityMeasure (rwmTargetMeasure U) := hU.isProbabilityMeasure_rwmTargetMeasure
  obtain ⟨d₁, D₁, _, _, _, _, _, R, hd₁, hD₁, _, _, _, _, _, hR, hb⟩ := hU.exists_bounds
  have hm_pos : 0 < m := hU.m_mem.1
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := norm_single_one_fin hd
  let R₁ : ℝ := max R 1
  have hR₁_ge1 : 1 ≤ R₁ := le_max_right R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁_ge1
  let r₀ : ℝ := Real.exp (d₁ * R₁ ^ m)
  have hr₀_ge1 : 1 ≤ r₀ := Real.one_le_exp (by positivity)
  let κ : ℝ := 3 ^ m * D₁ / d₁
  have hκ_pos : 0 < κ := by positivity
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hvol_pos : 0 < volume B₀ := Metric.measure_ball_pos volume 0 zero_lt_one
  have hvol_lt_top : volume B₀ < ⊤ := MeasureTheory.measure_ball_lt_top
  have hv₀_pos : 0 < (volume B₀).toReal := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  have hZ_pos : 0 < rwmTargetZ U := hU.rwmTargetZ_pos
  let C₀ : ℝ := (volume B₀).toReal / rwmTargetZ U
  have hC₀_pos : 0 < C₀ := div_pos hv₀_pos hZ_pos
  refine ⟨κ, hκ_pos, ?_⟩
  refine exists_tail_lb_of_ge_threshold (rwmTargetMeasure U) hr₀_ge1 hC₀_pos hκ_pos ?_
  intro r hr
  have hr_ge1 : 1 ≤ r := hr₀_ge1.trans hr
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge1
  have hlog_ge : d₁ * R₁ ^ m ≤ Real.log r := by
    simpa [r₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hr
  have hdiv_ge : R₁ ^ m ≤ Real.log r / d₁ := by
    rw [le_div_iff₀ hd₁]
    linarith
  have hdiv_pos : 0 < Real.log r / d₁ := lt_of_lt_of_le (by positivity) hdiv_ge
  let ρ : ℝ := (Real.log r / d₁) ^ (1 / m)
  have hρ_ge_R₁ : R₁ ≤ ρ := by
    have hp := Real.rpow_le_rpow (by positivity) hdiv_ge (by positivity : 0 ≤ 1 / m)
    rwa [← Real.rpow_mul hR₁_pos.le, mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hp
  have hρ_ge1 : 1 ≤ ρ := hR₁_ge1.trans hρ_ge_R₁
  have hρ_geR : R ≤ ρ := (le_max_left R 1).trans hρ_ge_R₁
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ_ge1
  have hρ_pow : ρ ^ m = Real.log r / d₁ := by
    dsimp only [ρ]
    rw [← Real.rpow_mul hdiv_pos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  let c : EuclideanSpace ℝ (Fin d) := (2 * ρ) • e₀
  have hc_norm : ‖c‖ = 2 * ρ := by
    rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
  let B_r : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball c 1
  have hBr_vol : volume B_r = volume B₀ := by
    have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ -c + x) ⁻¹' B₀ = B_r := by
      ext x
      simp only [B₀, B_r, mem_preimage, Metric.mem_ball]
      rw [dist_zero_right, dist_eq_norm, show -c + x = x - c by abel]
    rw [← hpre, measure_preimage_add volume (-c) B₀]
  have hBr_bounds : ∀ x ∈ B_r, r ≤ Real.exp (U x) ∧ r ^ (-κ) ≤ Real.exp (-U x) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hnorm_lo : ρ ≤ ‖x‖ := by
      have htri : ‖c‖ ≤ ‖x‖ + ‖x - c‖ := by
        calc ‖c‖ = ‖x - (x - c)‖ := by abel_nf
          _ ≤ ‖x‖ + ‖x - c‖ := norm_sub_le _ _
      linarith [hc_norm]
    have hnorm_hi : ‖x‖ ≤ 3 * ρ := by
      have htri : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := by
        calc ‖x‖ = ‖(x - c) + c‖ := by abel_nf
          _ ≤ ‖x - c‖ + ‖c‖ := norm_add_le _ _
      linarith [hc_norm]
    have hx_R : R ≤ ‖x‖ := hρ_geR.trans hnorm_lo
    have hU_lo : Real.log r ≤ U x := by
      calc Real.log r = d₁ * (Real.log r / d₁) := by field_simp [hd₁.ne']
        _ = d₁ * ρ ^ m := by rw [hρ_pow]
        _ ≤ d₁ * ‖x‖ ^ m := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hρ_pos.le hnorm_lo hm_pos.le) hd₁.le
        _ ≤ U x := (hb x hx_R).1.1
    have hU_hi : U x ≤ κ * Real.log r := by
      calc U x ≤ D₁ * ‖x‖ ^ m := (hb x hx_R).1.2
        _ ≤ D₁ * (3 * ρ) ^ m := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg x) hnorm_hi hm_pos.le) hD₁.le
        _ = D₁ * (3 ^ m * ρ ^ m) := by rw [Real.mul_rpow (by norm_num) hρ_pos.le]
        _ = κ * Real.log r := by
            rw [hρ_pow]
            dsimp only [κ]
            field_simp [hd₁.ne']
    refine ⟨?_, ?_⟩
    · calc r = Real.exp (Real.log r) := (Real.exp_log hr_pos).symm
        _ ≤ Real.exp (U x) := Real.exp_le_exp.mpr hU_lo
    · rw [Real.rpow_def_of_pos hr_pos]
      exact Real.exp_le_exp.mpr (by linarith)
  have hBr_sub : B_r ⊆ {x | r ≤ Real.exp (U x)} := fun x hx ↦ (hBr_bounds x hx).1
  have h_enn :
      (ENNReal.ofReal (rwmTargetZ U))⁻¹ * (ENNReal.ofReal (r ^ (-κ)) * volume B₀) ≤
        rwmTargetMeasure U {x | r ≤ Real.exp (U x)} := by
    refine le_trans ?_ (measure_mono hBr_sub)
    rw [rwmTargetMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_ball]
    gcongr
    rw [← hBr_vol, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_ball fun x hx ↦
      ENNReal.ofReal_le_ofReal (hBr_bounds x hx).2
  have htr := ENNReal.toReal_mono (measure_ne_top (rwmTargetMeasure U) _) h_enn
  rw [← measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hZ_pos.le, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr_pos _).le]
    at htr
  refine le_trans (le_of_eq ?_) htr
  dsimp only [C₀]
  ring

/-- **Subgeometric lower bound for adaptive random-walk Metropolis**: for `1 ≤ d`,
`0 < lamMin ≤ lamMax`, any subexponential potential `U` with parameter `m ∈ (0, 1)`, and any initial
state `(γ₀, x₀)`, there exist `c_star > 0` and `M_star > 0` such that the infimum over all
adaptation plans `Q` of the bounded-Wasserstein distance at step `t` is at least
`M_star * exp(-c_star * t ^ (m / (2 - m)))`. -/
theorem proposition_adaptive_rwm_result {d : ℕ} (hd : 1 ≤ d) {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    (γ₀ : CovParam d lamMin lamMax) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ c_star > 0, ∃ M_star > 0, ∀ t : ℕ,
      M_star * Real.exp (-c_star * (t : ℝ) ^ (m / (2 - m))) ≤
        sInf ((fun Q : AdaptationPlan (CovParam d lamMin lamMax) (EuclideanSpace ℝ (Fin d)) ↦
          boundedWassersteinDist
            (adaptiveMarginal (rwmKernel U hU.contDiff.continuous.measurable) Q γ₀ x₀ t)
            (rwmTargetMeasure U)) '' univ) := by
  let P := rwmKernel (lamMin := lamMin) (lamMax := lamMax) U hU.contDiff.continuous.measurable
  let π := rwmTargetMeasure U
  let _ : IsProbabilityMeasure π := hU.isProbabilityMeasure_rwmTargetMeasure
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (U x)
  obtain ⟨_, _, hU_nn⟩ := hU.exists_min_zero
  have hW_ge : ∀ x, 1 ≤ W x := fun x ↦ Real.one_le_exp (hU_nn x)
  have hW_lip : ∃ L : ℝ≥0, LipschitzWith L (fun x ↦ Real.log (W x)) := by
    obtain ⟨L, hL⟩ := hU.lipschitzWith
    refine ⟨L, ?_⟩
    simpa [W, Real.log_exp] using hL
  obtain ⟨κ, hκ_pos, C, hC_mem, htail⟩ := rwmTargetMeasure_tail_ge hd hU
  let α : ℝ := max 2 (κ + 1)
  have hα_gt1 : 1 < α := lt_of_lt_of_le one_lt_two (le_max_left 2 _)
  have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt1
  have hκα : κ < α := lt_of_lt_of_le (lt_add_one κ) (le_max_right 2 _)
  obtain ⟨N, K, M_hi, _, hN_pos, hN_le_half, hK_ge_exp, hM_hi_pos, _, hlyap_hi, _⟩ :=
    lemma_adaptive_rwm_lyap (lamMin := lamMin) (lamMax := lamMax) hmin hle hU
  obtain ⟨L_hi, hL_hi_pos, hlyap_α⟩ := hlyap_hi α hα_gt1
  let β : ℝ := 2 / m - 2
  have hm_pos : 0 < m := hU.m_mem.1
  have hm_lt1 : m < 1 := hU.m_mem.2
  have hβ_pos : 0 < β := by
    have h1 : 2 < 2 / m := (lt_div_iff₀ hm_pos).mpr (by linarith)
    dsimp only [β]
    linarith
  have hK_exp : Real.exp (β + 1) ≤ K := by
    simpa [β, show (2 / m - 2) + 1 = 2 / m - 1 by ring] using hK_ge_exp
  have hphi1_pos : 0 < rwmPhi m K 1 := rwmPhi_pos hU.m_mem hK_ge_exp zero_le_one
  have hα_sub_N : 0 < α - N := by linarith
  let c_α : ℝ := M_hi * α ^ (2 / m - 1) * (α - N) + L_hi / rwmPhi m K 1
  have hc_α_pos : 0 < c_α := by positivity
  let φ : ℝ → ℝ := logSubgeomPhi c_α K β
  have hφ_conc : ConcaveOn ℝ (Ioi 0) φ := concaveOn_Ioi_logSubgeomPhi hc_α_pos hβ_pos hK_exp
  have hφ_pos : ∀ w > 0, 0 < φ w := fun _ hw ↦ logSubgeomPhi_pos hc_α_pos hβ_pos hK_exp hw.le
  have hW_pow_eq : ∀ z : EuclideanSpace ℝ (Fin d), W z ^ α = Real.exp (α * U z) := fun z ↦ by
    dsimp only [W]
    rw [← Real.exp_mul, mul_comm]
  have hdrift : ∀ (γ : CovParam d lamMin lamMax) (x : EuclideanSpace ℝ (Fin d)),
      Integrable (fun y ↦ W y ^ α) (P (γ, x)) ∧
        ∫ y, W y ^ α ∂P (γ, x) - W x ^ α ≤ φ (W x ^ α) := by
    intro γ x
    obtain ⟨hint, hdr⟩ := hlyap_α x γ
    simp_rw [hW_pow_eq]
    refine ⟨hint, hdr.trans ?_⟩
    have h1_le_Wα : 1 ≤ Real.exp (α * U x) := Real.one_le_exp (mul_nonneg hα_pos.le (hU_nn x))
    have hphi_ge1 : rwmPhi m K 1 ≤ rwmPhi m K (Real.exp (α * U x)) :=
      (strictMonoOn_rwmPhi hU.m_mem hK_ge_exp).monotoneOn zero_le_one (Real.exp_pos _).le h1_le_Wα
    have hL_le : L_hi ≤ (L_hi / rwmPhi m K 1) * rwmPhi m K (Real.exp (α * U x)) := by
      calc L_hi = (L_hi / rwmPhi m K 1) * rwmPhi m K 1 := by field_simp [hphi1_pos.ne']
        _ ≤ (L_hi / rwmPhi m K 1) * rwmPhi m K (Real.exp (α * U x)) :=
          mul_le_mul_of_nonneg_left hphi_ge1 (by positivity)
    have hφ_eq : φ (Real.exp (α * U x)) = c_α * rwmPhi m K (Real.exp (α * U x)) := by
      simp only [φ, rwmPhi_def, logSubgeomPhi_def, β, mul_div_assoc]
    rw [hφ_eq]
    dsimp only [c_α]
    linarith
  obtain ⟨M_w, hM_w_pos, hlb⟩ := boundedWassersteinDist_sInf_ge_of_target_tails
    P π hW_ge hW_lip hC_mem hκ_pos hκα htail hφ_conc hφ_pos hdrift γ₀ x₀
  let w₀ : ℝ := W x₀ ^ α
  have hw₀_pos : 0 < w₀ := Real.rpow_pos_of_pos (Real.exp_pos _) α
  let q : ℝ := κ / (α - κ)
  have hq_pos : 0 < q := div_pos hκ_pos (sub_pos.mpr hκα)
  let p : ℝ := m / (2 - m)
  have h2m_pos : 0 < 2 - m := by linarith
  have hp_pos : 0 < p := div_pos hm_pos h2m_pos
  have h1β_pos : 0 < 1 + β := by positivity
  have hp_eq : 1 / (1 + β) = p := by
    dsimp only [β, p]
    field_simp [hm_pos.ne', h2m_pos.ne']
    ring
  let c_star : ℝ := q * ((1 + β) * c_α) ^ p
  have hc_star_pos : 0 < c_star := by positivity
  have hw₀K_pos : 0 < w₀ + K := add_pos hw₀_pos (lt_of_lt_of_le (Real.exp_pos _) hK_exp)
  let M_star : ℝ := M_w / (w₀ + K) ^ q
  have hM_star_pos : 0 < M_star := div_pos hM_w_pos (Real.rpow_pos_of_pos hw₀K_pos q)
  refine ⟨c_star, hc_star_pos, M_star, hM_star_pos, fun t ↦ ?_⟩
  refine le_trans ?_ (hlb t)
  have hinv_le := subgeomRateInv_logSubgeomPhi_le hw₀_pos hc_α_pos hβ_pos hK_exp (Nat.cast_nonneg t)
  rw [hp_eq] at hinv_le
  have hmul_rpow : ((1 + β) * c_α * (t : ℝ)) ^ p = ((1 + β) * c_α) ^ p * (t : ℝ) ^ p :=
    Real.mul_rpow (by positivity) (Nat.cast_nonneg t)
  rw [hmul_rpow] at hinv_le
  have hinv_pos : 0 < subgeomRateInv w₀ φ t := subgeomRateInv_pos hw₀_pos hφ_conc hφ_pos t
  have hrpow_le : (subgeomRateInv w₀ φ t) ^ q ≤
      (w₀ + K) ^ q * Real.exp (c_star * (t : ℝ) ^ p) := by
    calc (subgeomRateInv w₀ φ t) ^ q
        ≤ ((w₀ + K) * Real.exp (((1 + β) * c_α) ^ p * (t : ℝ) ^ p)) ^ q :=
          Real.rpow_le_rpow hinv_pos.le hinv_le hq_pos.le
      _ = (w₀ + K) ^ q * (Real.exp (((1 + β) * c_α) ^ p * (t : ℝ) ^ p)) ^ q :=
          Real.mul_rpow hw₀K_pos.le (Real.exp_pos _).le
      _ = (w₀ + K) ^ q * Real.exp (c_star * (t : ℝ) ^ p) := by
          rw [← Real.exp_mul]
          congr 2
          dsimp only [c_star]
          ring
  have hlhs_eq : M_star * Real.exp (-c_star * (t : ℝ) ^ p) =
      M_w / ((w₀ + K) ^ q * Real.exp (c_star * (t : ℝ) ^ p)) := by
    dsimp only [M_star]
    rw [neg_mul, Real.exp_neg]
    field_simp [(Real.rpow_pos_of_pos hw₀K_pos q).ne', (Real.exp_pos _).ne']
  rw [hlhs_eq]
  exact div_le_div_of_nonneg_left hM_w_pos.le (Real.rpow_pos_of_pos hinv_pos q) hrpow_le

end AdaptiveRWMLowerBound

/-! ### 2. Quantitative Subgeometric Upper Bound for Adaptive RWM (Proposition 14) -/

section AdaptiveRWMUpperBound

private lemma topologicalSpace_covParam_eq (d : ℕ) (lamMin lamMax : ℝ) :
    (instMetricSpaceCovParam d lamMin lamMax).toUniformSpace.toTopologicalSpace =
      (instTopologicalSpaceSubtype : TopologicalSpace (CovParam d lamMin lamMax)) := by
  open scoped Matrix.Norms.Frobenius in
  let m₂ : MetricSpace (CovParam d lamMin lamMax) := Subtype.metricSpace
  change (instMetricSpaceCovParam d lamMin lamMax).toUniformSpace.toTopologicalSpace =
    m₂.toUniformSpace.toTopologicalSpace
  rw [TopologicalSpace.ext_iff]
  intro s
  conv_lhs =>
    rw [@Metric.isOpen_iff _ (instMetricSpaceCovParam d lamMin lamMax).toPseudoMetricSpace]
  conv_rhs => rw [@Metric.isOpen_iff _ m₂.toPseudoMetricSpace]

private lemma secondCountableTopology_covParam (d : ℕ) (lamMin lamMax : ℝ) :
    SecondCountableTopology (CovParam d lamMin lamMax) := by
  let _ : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  infer_instance

private lemma opensMeasurableSpace_prod_covParam_metric (d : ℕ) (lamMin lamMax : ℝ) :
    @OpensMeasurableSpace (CovParam d lamMin lamMax × CovParam d lamMin lamMax)
      (@instTopologicalSpaceProd _ _
        (instMetricSpaceCovParam d lamMin lamMax).toUniformSpace.toTopologicalSpace
        (instMetricSpaceCovParam d lamMin lamMax).toUniformSpace.toTopologicalSpace)
      Prod.instMeasurableSpace := by
  let _ : SecondCountableTopology (CovParam d lamMin lamMax) :=
    secondCountableTopology_covParam d lamMin lamMax
  rw [topologicalSpace_covParam_eq]
  infer_instance

private lemma logSubgeomPhi_adaptive_denom_lb {c₁ K β α_contr : ℝ}
    (hc₁ : 0 < c₁) (hβ : 0 < β) (hK : Real.exp (β + 1) ≤ K)
    (hα_contr : α_contr ∈ Ioo (0 : ℝ) 1) :
    let ψ := logSubgeomPhi c₁ K β
    let p := 1 / (1 + β)
    ∃ c_star > 0, ∀ t : ℕ,
      (1 + K)⁻¹ * Real.exp (c_star * (t : ℝ) ^ (p * (1 - p))) ≤
        subgeomRateInv 1 ψ
          ((t : ℝ) / (-Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α_contr) + 1)) := by
  intro ψ p
  have h1β_pos : 0 < 1 + β := by positivity
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_lt1 : p < 1 := by
    dsimp only [p]
    exact (div_lt_one h1β_pos).mpr (by linarith)
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
  have hprod_pos : 0 < p * (1 - p) := mul_pos hp_pos h1mp_pos
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.exp_pos _) hK
  have h1K_pos : 0 < 1 + K := by linarith
  have hlog1K_pos : 0 < Real.log (1 + K) := by
    refine Real.log_pos ?_
    linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < β + 1)]
  have h1mα_pos : 0 < 1 - α_contr := sub_pos.mpr hα_contr.2
  have h1mα_lt1 : 1 - α_contr < 1 := sub_lt_self 1 hα_contr.1
  have hlog1mα_neg : Real.log (1 - α_contr) < 0 := Real.log_neg h1mα_pos h1mα_lt1
  let a_contr : ℝ := -Real.log (1 - α_contr)
  have ha_contr_pos : 0 < a_contr := neg_pos.mpr hlog1mα_neg
  let A₁ : ℝ := Real.log (1 + K) + ((1 + β) * c₁) ^ p
  have hA₁_pos : 0 < A₁ := by positivity
  let A₂ : ℝ := A₁ / a_contr + 1
  have hA₂_pos : 0 < A₂ := by positivity
  let c_star : ℝ := ((1 + β) * c₁ * A₂⁻¹) ^ p
  have hc_star_pos : 0 < c_star := by positivity
  have hconcψ : ConcaveOn ℝ (Ioi 0) ψ := concaveOn_Ioi_logSubgeomPhi hc₁ hβ hK
  have hposψ : ∀ v > 0, 0 < ψ v := fun _ hv ↦ logSubgeomPhi_pos hc₁ hβ hK hv.le
  refine ⟨c_star, hc_star_pos, fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [Nat.cast_zero, zero_div, subgeomRateInv_zero, Real.zero_rpow hprod_pos.ne', mul_zero,
      Real.exp_zero, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith)
  · have ht_ge1_nat : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge1_nat
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le zero_lt_one ht_ge1
    have hHt_ge1 : 1 ≤ subgeomRateInv 1 ψ t := le_subgeomRateInv one_pos hconcψ hposψ t
    have hHt_pos : 0 < subgeomRateInv 1 ψ t := lt_of_lt_of_le zero_lt_one hHt_ge1
    have hHt_ub := subgeomRateInv_logSubgeomPhi_le one_pos hc₁ hβ hK (Nat.cast_nonneg t)
    have hlog_Ht : Real.log (subgeomRateInv 1 ψ t) ≤ A₁ * (t : ℝ) ^ p := by
      have h1 := Real.log_le_log hHt_pos hHt_ub
      rw [Real.log_mul h1K_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      have hmul : ((1 + β) * c₁ * (t : ℝ)) ^ p = ((1 + β) * c₁) ^ p * (t : ℝ) ^ p :=
        Real.mul_rpow (by positivity) ht_pos.le
      change Real.log (subgeomRateInv 1 ψ t) ≤
        Real.log (1 + K) + ((1 + β) * c₁ * (t : ℝ)) ^ p at h1
      rw [hmul] at h1
      have htp_ge1 : 1 ≤ (t : ℝ) ^ p := Real.one_le_rpow ht_ge1 hp_pos.le
      calc Real.log (subgeomRateInv 1 ψ t)
          ≤ Real.log (1 + K) + ((1 + β) * c₁) ^ p * (t : ℝ) ^ p := h1
        _ ≤ Real.log (1 + K) * (t : ℝ) ^ p + ((1 + β) * c₁) ^ p * (t : ℝ) ^ p := by
            gcongr; exact le_mul_of_one_le_right hlog1K_pos.le htp_ge1
        _ = A₁ * (t : ℝ) ^ p := by dsimp only [A₁]; ring
    let q_t : ℝ := -Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α_contr) + 1
    have hq_eq : q_t = Real.log (subgeomRateInv 1 ψ t) / a_contr + 1 := by
      dsimp only [q_t, a_contr]
      rw [div_neg, neg_div]
    have hq_pos : 0 < q_t := by
      rw [hq_eq]
      have hlog_nn : 0 ≤ Real.log (subgeomRateInv 1 ψ t) := Real.log_nonneg hHt_ge1
      positivity
    have hq_le : q_t ≤ A₂ * (t : ℝ) ^ p := by
      rw [hq_eq]
      have htp_ge1 : 1 ≤ (t : ℝ) ^ p := Real.one_le_rpow ht_ge1 hp_pos.le
      calc Real.log (subgeomRateInv 1 ψ t) / a_contr + 1
          ≤ (A₁ * (t : ℝ) ^ p) / a_contr + 1 := by gcongr
        _ = (A₁ / a_contr) * (t : ℝ) ^ p + 1 := by ring
        _ ≤ (A₁ / a_contr) * (t : ℝ) ^ p + (t : ℝ) ^ p := by linarith
        _ = A₂ * (t : ℝ) ^ p := by dsimp only [A₂]; ring
    let u_t : ℝ := A₂⁻¹ * (t : ℝ) ^ (1 - p)
    have hu_nn : 0 ≤ u_t := by positivity
    have hu_le_st : u_t ≤ (t : ℝ) / q_t := by
      have hdiv : (t : ℝ) / (A₂ * (t : ℝ) ^ p) ≤ (t : ℝ) / q_t :=
        div_le_div_of_nonneg_left ht_pos.le hq_pos hq_le
      refine le_trans (le_of_eq ?_) hdiv
      dsimp only [u_t]
      rw [Real.rpow_sub ht_pos, Real.rpow_one]
      field_simp [hA₂_pos.ne', (Real.rpow_pos_of_pos ht_pos p).ne']
    have hmono : subgeomRateInv 1 ψ u_t ≤ subgeomRateInv 1 ψ ((t : ℝ) / q_t) :=
      monotone_subgeomRateInv one_pos hconcψ hposψ hu_le_st
    refine le_trans ?_ hmono
    rw [subgeomRateInv_logSubgeomPhi one_pos hc₁ hβ hK hu_nn]
    let X_arg : ℝ := ((Real.log (1 + K)) ^ (1 + β) + (1 + β) * c₁ * u_t) ^ p
    let E : ℝ := Real.exp X_arg
    have hL_le_X : Real.log (1 + K) ≤ X_arg := by
      have h1 : (Real.log (1 + K)) ^ (1 + β) ≤
          (Real.log (1 + K)) ^ (1 + β) + (1 + β) * c₁ * u_t :=
        le_add_of_nonneg_right (by positivity)
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg hlog1K_pos.le _) h1 hp_pos.le
      rwa [← Real.rpow_mul hlog1K_pos.le, show (1 + β) * p = 1 from mul_one_div_cancel h1β_pos.ne',
        Real.rpow_one] at hp
    have h1K_le_E : 1 + K ≤ E := by
      calc 1 + K = Real.exp (Real.log (1 + K)) := (Real.exp_log h1K_pos).symm
        _ ≤ E := Real.exp_le_exp.mpr hL_le_X
    have hE_sub_K : (1 + K)⁻¹ * E ≤ E - K := by
      rw [inv_mul_le_iff₀ h1K_pos]
      nlinarith
    have hrate_le_X : c_star * (t : ℝ) ^ (p * (1 - p)) ≤ X_arg := by
      have h2 : (1 + β) * c₁ * u_t ≤
          (Real.log (1 + K)) ^ (1 + β) + (1 + β) * c₁ * u_t :=
        le_add_of_nonneg_left (Real.rpow_nonneg hlog1K_pos.le _)
      have hp := Real.rpow_le_rpow (by positivity) h2 hp_pos.le
      refine le_trans (le_of_eq ?_) hp
      dsimp only [c_star, u_t]
      rw [show (1 + β) * c₁ * (A₂⁻¹ * (t : ℝ) ^ (1 - p)) =
          ((1 + β) * c₁ * A₂⁻¹) * (t : ℝ) ^ (1 - p) by ring,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, mul_comm (1 - p) p]
    calc (1 + K)⁻¹ * Real.exp (c_star * (t : ℝ) ^ (p * (1 - p)))
        ≤ (1 + K)⁻¹ * E := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate_le_X)
            (inv_nonneg.mpr h1K_pos.le)
      _ ≤ E - K := hE_sub_K

/-- **Quantitative subgeometric total-variation upper bound for adaptive random-walk Metropolis**:
under `IsSubexponentialPotential U m`, `0 < lamMin ≤ lamMax`, and almost-sure covariance increment
decay `dist (paramCoord (t + 1) ω) (paramCoord t ω) / G t → 0` with `G` positive and strictly
decreasing to `0`, there exist `M_star, c_star, J_star > 0` such that for every `ε ∈ (0, 1)` there
exists `S_ε : ℕ` with the subgeometric TV upper bound holding for all `t : ℕ` at horizon
`T + t` where `T = S_ε + invDecayStep G (J_star * t ^ 2 / ε)`. -/
theorem proposition_adaptive_rwm_ub_tv {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    (γ₀ : CovParam d lamMin lamMax) (x₀ : EuclideanSpace ℝ (Fin d))
    (Q : AdaptationPlan (CovParam d lamMin lamMax) (EuclideanSpace ℝ (Fin d)))
    {G : ℕ → ℝ} (hG_pos : ∀ t, 0 < G t) (hG_anti : StrictAnti G)
    (hG_zero : Tendsto G atTop (𝓝 0))
    (hdist : ∀ᵐ ω ∂adaptiveLaw (rwmKernel U hU.contDiff.continuous.measurable) Q γ₀ x₀,
      Tendsto (fun t ↦ dist (paramCoord (t + 1) ω) (paramCoord t ω) / G t) atTop (𝓝 0)) :
    ∃ M_star > 0, ∃ c_star > 0, ∃ J_star > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ S_ε : ℕ, ∀ t : ℕ,
      let T := S_ε + invDecayStep G (J_star * (t : ℝ) ^ 2 / ε)
      probTVDist
          (adaptiveMarginal (rwmKernel U hU.contDiff.continuous.measurable) Q γ₀ x₀ (T + t))
          (rwmTargetMeasure U) ≤
        M_star * T * Real.exp (-c_star * (t : ℝ) ^ ((m / (2 - m)) * (1 - m / (2 - m)))) + ε := by
  let P := rwmKernel (lamMin := lamMin) (lamMax := lamMax) U hU.contDiff.continuous.measurable
  let π := rwmTargetMeasure U
  let _ : IsProbabilityMeasure π := hU.isProbabilityMeasure_rwmTargetMeasure
  let _ : SecondCountableTopology (CovParam d lamMin lamMax) :=
    secondCountableTopology_covParam d lamMin lamMax
  let _ := opensMeasurableSpace_prod_covParam_metric d lamMin lamMax
  have hinv : ∀ γ : CovParam d lamMin lamMax, (kernelAt P γ) ∘ₘ π = π := fun γ ↦
    invariant_rwmKernel_rwmTargetMeasure hU hmin γ
  obtain ⟨N, K, _, M_lo, hN_pos, hN_le_half, hK_ge_exp, _, hM_lo_pos, _, hlyap_lo⟩ :=
    lemma_adaptive_rwm_lyap (lamMin := lamMin) (lamMax := lamMax) hmin hle hU
  let α : ℝ := N / 2
  have hα_pos : 0 < α := half_pos hN_pos
  have hα_lt_N : α < N := half_lt_self hN_pos
  have hα_lt1 : α < 1 := by linarith
  obtain ⟨L_lo, hL_lo_pos, hlyap_α⟩ := hlyap_lo α ⟨hα_pos, hα_lt_N⟩
  let V : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (α * U x)
  have hV_int : Integrable V π := hU.integrable_exp_mul_rwmTargetMeasure hα_lt1
  have hV_meas : Measurable V :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hU.contDiff.continuous.measurable)
  obtain ⟨_, _, hU_nn⟩ := hU.exists_min_zero
  have hV_ge1 : ∀ x, 1 ≤ V x := fun x ↦ Real.one_le_exp (mul_nonneg hα_pos.le (hU_nn x))
  have hm_pos : 0 < m := hU.m_mem.1
  have hm_lt1 : m < 1 := hU.m_mem.2
  let β : ℝ := 2 / m - 2
  have hβ_pos : 0 < β := by
    have h1 : 2 < 2 / m := (lt_div_iff₀ hm_pos).mpr (by linarith)
    dsimp only [β]
    linarith
  have hK_exp : Real.exp (β + 1) ≤ K := by
    simpa [β, show (2 / m - 2) + 1 = 2 / m - 1 by ring] using hK_ge_exp
  have hN_sub_α : 0 < N - α := sub_pos.mpr hα_lt_N
  let c₀ : ℝ := M_lo * α ^ (2 / m - 1) * (N - α)
  have hc₀_pos : 0 < c₀ := by positivity
  let φ : ℝ → ℝ := logSubgeomPhi c₀ K β
  have hdrift : HasSimulSubgeomDrift P V φ L_lo := by
    refine ⟨hV_meas, hV_ge1, concaveOn_Ici_logSubgeomPhi hc₀_pos hβ_pos hK_exp,
      strictMonoOn_logSubgeomPhi hc₀_pos hβ_pos hK_exp,
      (logSubgeomPhi_pos hc₀_pos hβ_pos hK_exp le_rfl).le,
      tendsto_logSubgeomPhi_atTop hc₀_pos,
      tendsto_logSubgeomPhi_div_self_atTop c₀ K hβ_pos,
      hL_lo_pos.le, fun γ x ↦ ?_⟩
    obtain ⟨hint, hdr⟩ := hlyap_α x γ
    refine ⟨hint, hdr.trans_eq ?_⟩
    simp only [φ, rwmPhi_def, logSubgeomPhi_def, β, c₀]
    ring
  let δ₀ : ℝ := 1 / 2
  have hδ₀ : δ₀ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let R_set : ℝ := genInv φ (2 * L_lo / (1 - δ₀))
  obtain ⟨B, _, hB_sub⟩ := hU.exp_mul_sublevel_subset_closedBall hα_pos R_set
  obtain ⟨α_contr, ν, hα_contr, hν_prob, hminor⟩ :=
    isSmallSetDoeblinMinorized_rwmKernel_closedBall
      (lamMin := lamMin) (lamMax := lamMax) hmin hle U hU.contDiff.continuous B
  have hcontr_ball :
      IsSimulLocallyContracting P (Metric.closedBall 0 B ×ˢ Metric.closedBall 0 B) α_contr :=
    isSimulLocallyContracting_of_minorization_ennreal P hα_contr
      fun γ ↦ ⟨ν, hν_prob, fun x hx ↦ (hminor γ).smul_le hx⟩
  have hcontr : IsSimulLocallyContracting P {p | V p.1 + V p.2 ≤ R_set} α_contr := by
    refine ⟨hcontr_ball.1, fun p hp γ ↦ hcontr_ball.2 p ?_ γ⟩
    have hp' : V p.1 + V p.2 ≤ R_set := hp
    have hp1 : V p.1 ≤ R_set := by linarith [hV_ge1 p.2]
    have hp2 : V p.2 ≤ R_set := by linarith [hV_ge1 p.1]
    exact ⟨hB_sub hp1, hB_sub hp2⟩
  have hda : IsQuantDiminishingAdaptive P Q γ₀ x₀ G :=
    isQuantDiminishingAdaptive_of_lipschitz_ae_tendsto_one P Q γ₀ x₀ hG_pos hG_anti hG_zero
      ⟨(d : ℝ) / lamMin, by positivity,
        probTVDist_rwmKernel_le hmin U hU.contDiff.continuous.measurable⟩
      hdist
  let ψ : ℝ → ℝ := fun v ↦ δ₀ * φ v
  have hψ_eq : ψ = logSubgeomPhi (c₀ / 2) K β := by
    ext v
    simp only [ψ, δ₀, φ, logSubgeomPhi_def]
    ring
  have hc₁_pos : 0 < c₀ / 2 := half_pos hc₀_pos
  obtain ⟨c_star, hc_star_pos, hD_lb⟩ :=
    logSubgeomPhi_adaptive_denom_lb hc₁_pos hβ_pos hK_exp hα_contr
  have hp_eq : 1 / (1 + β) = m / (2 - m) := by
    have h2m : 0 < 2 - m := by linarith
    dsimp only [β]
    field_simp [hm_pos.ne', h2m.ne']
    ring
  let r := subgeomRateDeriv ψ
  let C_ub : ℝ := (r 1 / r 0) * (R_set + 2 * L_lo * (r 1 / r 0))
  have hconcψ : ConcaveOn ℝ (Ioi 0) ψ :=
    (concaveOn_and_pos_const_mul hδ₀.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).1
  have hposψ : ∀ v > 0, 0 < ψ v :=
    (concaveOn_and_pos_const_mul hδ₀.1 hdrift.concaveOn_Ioi hdrift.phi_pos_of_pos).2
  have hr_pos : 0 < r 1 / r 0 :=
    div_pos (subgeomRateDeriv_pos hconcψ hposψ 1) (subgeomRateDeriv_pos hconcψ hposψ 0)
  have hVint_nn : 0 ≤ ∫ y, V y ∂π := integral_nonneg fun y ↦ zero_le_one.trans (hV_ge1 y)
  have hR_nn : 0 ≤ R_set :=
    genInv_nonneg (nonempty_genInv_set_of_tendsto_atTop hdrift.tendsto_phi_atTop _)
  have hC_nn : 0 ≤ C_ub := by positivity
  let A_num : ℝ := 2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + L_lo) + C_ub
  have hA_num_pos : 0 < A_num := by
    have hVx : 0 ≤ V x₀ := zero_le_one.trans (hV_ge1 x₀)
    have hmid : 0 ≤ (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + L_lo) := by positivity
    linarith
  have h1K_pos : 0 < 1 + K := by linarith [lt_of_lt_of_le (Real.exp_pos _) hK_exp]
  let M_star : ℝ := A_num * (1 + K)
  have hM_star_pos : 0 < M_star := mul_pos hA_num_pos h1K_pos
  refine ⟨M_star, hM_star_pos, c_star, hc_star_pos, 2, zero_lt_two, fun ε hε ↦ ?_⟩
  have hε_half : ε / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
  obtain ⟨_, _, _, hB_all⟩ := hda
  obtain ⟨s₀, B_ε, _, hB_prob, hB_da⟩ := hB_all (ε / 2) hε_half
  let S_ε : ℕ := s₀ + 1
  have hB_da' : ∀ ω ∈ B_ε, ∀ (x : EuclideanSpace ℝ (Fin d)) (k : ℕ), S_ε ≤ k →
      probTVDist (P (paramCoord (k + 1) ω, x)) (P (paramCoord k ω, x)) ≤ G k :=
    fun ω hω x k hk ↦ hB_da ω hω x k (Nat.le_of_succ_le hk)
  refine ⟨S_ε, fun t ↦ ?_⟩
  let T : ℕ := S_ε + invDecayStep G (2 * (t : ℝ) ^ 2 / ε)
  let D_t : ℝ := subgeomRateInv 1 ψ
    ((t : ℝ) / (-Real.log (subgeomRateInv 1 ψ t) / Real.log (1 - α_contr) + 1))
  have hdiv_eq : (t : ℝ) ^ 2 / (ε / 2) = 2 * (t : ℝ) ^ 2 / ε := by ring
  have hub := theorem_adapt_ub_of_witness P π hinv hdrift hV_int hδ₀ hcontr Q γ₀ x₀
    hG_pos hG_anti hG_zero hε_half hB_prob hB_da' t
  dsimp only at hub
  rw [hdiv_eq] at hub
  refine hub.trans ?_
  change (2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + L_lo * (T : ℝ)) + C_ub) / D_t +
      2 * (ε / 2) ≤
    M_star * (T : ℝ) *
      Real.exp (-c_star * (t : ℝ) ^ ((m / (2 - m)) * (1 - m / (2 - m)))) + ε
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  have hnum_le :
      2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + L_lo * (T : ℝ)) + C_ub ≤ A_num * (T : ℝ) := by
    have hVx : 0 ≤ V x₀ := zero_le_one.trans (hV_ge1 x₀)
    have hconst_nn : 0 ≤ 2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂π) + C_ub := by positivity
    calc 2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + L_lo * (T : ℝ)) + C_ub
        = (2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂π) + C_ub) * 1 +
            (r 1 / r 0) * L_lo * (T : ℝ) := by ring
      _ ≤ (2 + (r 1 / r 0) * (V x₀ + ∫ y, V y ∂π) + C_ub) * (T : ℝ) +
            (r 1 / r 0) * L_lo * (T : ℝ) := by gcongr
      _ = A_num * (T : ℝ) := by dsimp only [A_num]; ring
  have hD_t_lb :
      (1 + K)⁻¹ * Real.exp (c_star * (t : ℝ) ^ ((m / (2 - m)) * (1 - m / (2 - m)))) ≤ D_t := by
    have h1 := hD_lb t
    simpa only [D_t, hψ_eq, hp_eq] using h1
  have hlb_pos :
      0 < (1 + K)⁻¹ * Real.exp (c_star * (t : ℝ) ^ ((m / (2 - m)) * (1 - m / (2 - m)))) :=
    mul_pos (inv_pos.mpr h1K_pos) (Real.exp_pos _)
  have hfrac_le :
      (2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + L_lo * (T : ℝ)) + C_ub) / D_t ≤
        M_star * (T : ℝ) *
          Real.exp (-c_star * (t : ℝ) ^ ((m / (2 - m)) * (1 - m / (2 - m)))) := by
    calc (2 + (r 1 / r 0) * (V x₀ + (∫ y, V y ∂π) + L_lo * (T : ℝ)) + C_ub) / D_t
        ≤ (A_num * (T : ℝ)) /
            ((1 + K)⁻¹ *
              Real.exp (c_star * (t : ℝ) ^ ((m / (2 - m)) * (1 - m / (2 - m))))) :=
          div_le_div₀ (by positivity) hnum_le hlb_pos hD_t_lb
      _ = M_star * (T : ℝ) *
            Real.exp (-c_star * (t : ℝ) ^ ((m / (2 - m)) * (1 - m / (2 - m)))) := by
          dsimp only [M_star]
          rw [neg_mul, Real.exp_neg]
          field_simp [h1K_pos.ne', (Real.exp_pos _).ne']
  linarith [hfrac_le]

/-- **Quantitative subgeometric bounded-Wasserstein upper bound for adaptive random-walk
Metropolis**: under `IsSubexponentialPotential U m`, `0 < lamMin ≤ lamMax`, and almost-sure
covariance increment decay `dist (paramCoord (t + 1) ω) (paramCoord t ω) / G t → 0` with `G`
positive and strictly decreasing to `0`, there exist `M_star, c_star, J_star > 0` such that for
every `ε ∈ (0, 1)` there exists `S_ε : ℕ` with the bounded-Wasserstein error at `T + t`
(`T = S_ε + invDecayStep G (J_star * t ^ 2 / ε)`) bounded by
`M_star * T * exp(-c_star * t ^ ((m / (2 - m)) * (1 - m / (2 - m)))) + ε` for all `t : ℕ`. -/
theorem proposition_adaptive_rwm_ub {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    (γ₀ : CovParam d lamMin lamMax) (x₀ : EuclideanSpace ℝ (Fin d))
    (Q : AdaptationPlan (CovParam d lamMin lamMax) (EuclideanSpace ℝ (Fin d)))
    {G : ℕ → ℝ} (hG_pos : ∀ t, 0 < G t) (hG_anti : StrictAnti G)
    (hG_zero : Tendsto G atTop (𝓝 0))
    (hdist : ∀ᵐ ω ∂adaptiveLaw (rwmKernel U hU.contDiff.continuous.measurable) Q γ₀ x₀,
      Tendsto (fun t ↦ dist (paramCoord (t + 1) ω) (paramCoord t ω) / G t) atTop (𝓝 0)) :
    ∃ M_star > 0, ∃ c_star > 0, ∃ J_star > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ S_ε : ℕ, ∀ t : ℕ,
      let T := S_ε + invDecayStep G (J_star * (t : ℝ) ^ 2 / ε)
      boundedWassersteinDist
          (adaptiveMarginal (rwmKernel U hU.contDiff.continuous.measurable) Q γ₀ x₀ (T + t))
          (rwmTargetMeasure U) ≤
        M_star * T * Real.exp (-c_star * (t : ℝ) ^ ((m / (2 - m)) * (1 - m / (2 - m)))) + ε := by
  let _ : IsProbabilityMeasure (rwmTargetMeasure U) := hU.isProbabilityMeasure_rwmTargetMeasure
  obtain ⟨M_star, hM_star, c_star, hc_star, J_star, hJ_star, hub⟩ :=
    proposition_adaptive_rwm_ub_tv hmin hle hU γ₀ x₀ Q hG_pos hG_anti hG_zero hdist
  refine ⟨M_star, hM_star, c_star, hc_star, J_star, hJ_star, fun ε hε ↦ ?_⟩
  obtain ⟨S_ε, hS_ε⟩ := hub ε hε
  exact ⟨S_ε, fun t ↦ (boundedWassersteinDist_le_probTVDist _ _).trans (hS_ε t)⟩

/-- Asymptotic (`∀ᶠ t in atTop`) corollary of `proposition_adaptive_rwm_ub`. -/
theorem proposition_adaptive_rwm_ub_eventually {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    (γ₀ : CovParam d lamMin lamMax) (x₀ : EuclideanSpace ℝ (Fin d))
    (Q : AdaptationPlan (CovParam d lamMin lamMax) (EuclideanSpace ℝ (Fin d)))
    {G : ℕ → ℝ} (hG_pos : ∀ t, 0 < G t) (hG_anti : StrictAnti G)
    (hG_zero : Tendsto G atTop (𝓝 0))
    (hdist : ∀ᵐ ω ∂adaptiveLaw (rwmKernel U hU.contDiff.continuous.measurable) Q γ₀ x₀,
      Tendsto (fun t ↦ dist (paramCoord (t + 1) ω) (paramCoord t ω) / G t) atTop (𝓝 0)) :
    ∃ M_star > 0, ∃ c_star > 0, ∃ J_star > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ S_ε : ℕ,
      ∀ᶠ t : ℕ in atTop,
        let T := S_ε + invDecayStep G (J_star * (t : ℝ) ^ 2 / ε)
        boundedWassersteinDist
            (adaptiveMarginal (rwmKernel U hU.contDiff.continuous.measurable) Q γ₀ x₀ (T + t))
            (rwmTargetMeasure U) ≤
          M_star * T * Real.exp (-c_star * (t : ℝ) ^ ((m / (2 - m)) * (1 - m / (2 - m)))) + ε := by
  obtain ⟨M_star, hM_star, c_star, hc_star, J_star, hJ_star, hub⟩ :=
    proposition_adaptive_rwm_ub hmin hle hU γ₀ x₀ Q hG_pos hG_anti hG_zero hdist
  refine ⟨M_star, hM_star, c_star, hc_star, J_star, hJ_star, fun ε hε ↦ ?_⟩
  obtain ⟨S_ε, hS_ε⟩ := hub ε hε
  exact ⟨S_ε, Eventually.of_forall hS_ε⟩

end AdaptiveRWMUpperBound

/-! ### 3. Concrete Non-Constant State-Dependent Adaptive Covariance Witness -/

section BenchmarkWitness

/-- State-dependent isotropic covariance scaling factor
`1 + (1 / 2) * exp(-(n + 1)) / (1 + ‖x‖ ^ 2) ∈ [1, 2]` at adaptation step `n`. -/
def rwmStateAdaptiveScale {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.exp (-((n : ℝ) + 1)) / (1 + ‖x‖ ^ 2)

/-- Definitional unfolding of `rwmStateAdaptiveScale`. -/
theorem rwmStateAdaptiveScale_def {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rwmStateAdaptiveScale n x =
      1 + (1 / 2 : ℝ) * Real.exp (-((n : ℝ) + 1)) / (1 + ‖x‖ ^ 2) := rfl

/-- Tight step-`n` interval bounds `rwmStateAdaptiveScale n x ∈ [1, 1 + (1/2) exp(-(n + 1))]`. -/
theorem rwmStateAdaptiveScale_mem_Icc {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rwmStateAdaptiveScale n x ∈ Icc (1 : ℝ) (1 + (1 / 2 : ℝ) * Real.exp (-((n : ℝ) + 1))) := by
  rw [rwmStateAdaptiveScale_def]
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add le_rfl ?_⟩
  exact div_le_self (by positivity) (by linarith [sq_nonneg ‖x‖])

/-- `rwmStateAdaptiveScale n x` lies in `[1, 2]`. -/
theorem rwmStateAdaptiveScale_mem_Icc_one_two {d : ℕ} (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    rwmStateAdaptiveScale n x ∈ Icc (1 : ℝ) 2 := by
  obtain ⟨hlo, hhi⟩ := rwmStateAdaptiveScale_mem_Icc n x
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hexp_le1 : Real.exp (-((n : ℝ) + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨hlo, hhi.trans (by linarith)⟩

/-- Scalar multiples `c • 1` with `c ∈ [lamMin, lamMax]` belong to `covParamSet d lamMin lamMax`. -/
theorem smul_one_mem_covParamSet_of_Icc {d : ℕ} {lamMin lamMax c : ℝ}
    (hc : c ∈ Icc lamMin lamMax) :
    c • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ covParamSet d lamMin lamMax := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_one]
  · rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hc.1)
  · rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hc.2)

/-- History-dependent covariance update mapping `(Γ_s, X_s)_{0 ≤ s ≤ n}` to
`rwmStateAdaptiveScale n (lastState n h) • I ∈ CovParam d 1 2`. -/
def rwmStateAdaptiveUpdate (d : ℕ) (n : ℕ)
    (h : Π _ : Finset.Iic n, CovParam d 1 2 × EuclideanSpace ℝ (Fin d)) :
    CovParam d 1 2 :=
  ⟨rwmStateAdaptiveScale n (lastState n h) • (1 : Matrix (Fin d) (Fin d) ℝ),
    smul_one_mem_covParamSet_of_Icc (rwmStateAdaptiveScale_mem_Icc_one_two n (lastState n h))⟩

/-- Definitional unfolding of `rwmStateAdaptiveUpdate`. -/
theorem rwmStateAdaptiveUpdate_def (d : ℕ) (n : ℕ)
    (h : Π _ : Finset.Iic n, CovParam d 1 2 × EuclideanSpace ℝ (Fin d)) :
    (rwmStateAdaptiveUpdate d n h).1 =
      rwmStateAdaptiveScale n (lastState n h) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[fun_prop]
theorem measurable_rwmStateAdaptiveUpdate (d : ℕ) (n : ℕ) :
    Measurable (rwmStateAdaptiveUpdate d n) := by
  have hscale_cont : Continuous (rwmStateAdaptiveScale (d := d) n) := by
    unfold rwmStateAdaptiveScale
    exact continuous_const.add (continuous_const.div
      (continuous_const.add (continuous_norm.pow 2)) fun x ↦ by positivity)
  have hmat_meas : Measurable (fun h : Π _ : Finset.Iic n,
      CovParam d 1 2 × EuclideanSpace ℝ (Fin d) ↦
        rwmStateAdaptiveScale n (lastState n h) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    (hscale_cont.measurable.comp (measurable_lastState n)).smul_const _
  exact hmat_meas.subtype_mk

/-- Explicit state-dependent, non-constant adaptation plan on `CovParam d 1 2` updating
`Γ_{n + 1} = (1 + (1 / 2) * exp(-(n + 1)) / (1 + ‖X_n‖ ^ 2)) • I`. -/
def rwmStateAdaptivePlan (d : ℕ) :
    AdaptationPlan (CovParam d 1 2) (EuclideanSpace ℝ (Fin d)) where
  kernel n := Kernel.deterministic (rwmStateAdaptiveUpdate d n)
    (measurable_rwmStateAdaptiveUpdate d n)
  isMarkov _ := inferInstance

/-- Definitional unfolding of `rwmStateAdaptivePlan`. -/
theorem rwmStateAdaptivePlan_def (d : ℕ) (n : ℕ) :
    (rwmStateAdaptivePlan d).kernel n =
      Kernel.deterministic (rwmStateAdaptiveUpdate d n)
        (measurable_rwmStateAdaptiveUpdate d n) := rfl

@[simp, grind =]
theorem rwmStateAdaptivePlan_kernel_apply (d : ℕ) (n : ℕ)
    (h : Π _ : Finset.Iic n, CovParam d 1 2 × EuclideanSpace ℝ (Fin d)) :
    (rwmStateAdaptivePlan d).kernel n h = Measure.dirac (rwmStateAdaptiveUpdate d n h) :=
  Kernel.deterministic_apply (measurable_rwmStateAdaptiveUpdate d n) h

/-- For `1 ≤ d`, `rwmStateAdaptivePlan d` is strictly distinct from every constant adaptation plan
`constAdaptationPlan γ₀` because its step-`0` covariance genuinely depends on `X_0`. -/
theorem rwmStateAdaptivePlan_ne_constAdaptationPlan {d : ℕ} (hd : 1 ≤ d)
    (γ₀ : CovParam d 1 2) :
    rwmStateAdaptivePlan d ≠ constAdaptationPlan γ₀ := by
  intro heq
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := norm_single_one_fin hd
  let h₁ : Π _ : Finset.Iic 0, CovParam d 1 2 × EuclideanSpace ℝ (Fin d) := fun _ ↦ (γ₀, 0)
  let h₂ : Π _ : Finset.Iic 0, CovParam d 1 2 × EuclideanSpace ℝ (Fin d) := fun _ ↦ (γ₀, e₀)
  have hk₁ : (rwmStateAdaptivePlan d).kernel 0 h₁ = Measure.dirac γ₀ := by
    rw [heq]; rfl
  have hk₂ : (rwmStateAdaptivePlan d).kernel 0 h₂ = Measure.dirac γ₀ := by
    rw [heq]; rfl
  rw [rwmStateAdaptivePlan_kernel_apply] at hk₁ hk₂
  have hdirac_eq : ∀ {a b : CovParam d 1 2},
      (Measure.dirac a : Measure (CovParam d 1 2)) = Measure.dirac b → a = b := by
    intro a b hab
    have hm : MeasurableSet ({b} : Set (CovParam d 1 2)) := isClosed_singleton.measurableSet
    have hval := congrArg (fun μ : Measure (CovParam d 1 2) ↦ μ {b}) hab
    rw [Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
      indicator_of_mem (mem_singleton b)] at hval
    by_contra hne
    rw [indicator_of_notMem (mem_singleton_iff.not.mpr hne)] at hval
    exact zero_ne_one hval
  have hu₁ : rwmStateAdaptiveUpdate d 0 h₁ = γ₀ := hdirac_eq hk₁
  have hu₂ : rwmStateAdaptiveUpdate d 0 h₂ = γ₀ := hdirac_eq hk₂
  have hmat_eq : (rwmStateAdaptiveUpdate d 0 h₁).1 i₀ i₀ =
      (rwmStateAdaptiveUpdate d 0 h₂).1 i₀ i₀ := by rw [hu₁, hu₂]
  simp only [rwmStateAdaptiveUpdate_def, rwmStateAdaptiveScale_def, lastState_def, h₁, h₂,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, norm_zero, he₀_norm,
    Nat.cast_zero, zero_add] at hmat_eq
  norm_num at hmat_eq
  linarith [Real.exp_pos (-1 : ℝ)]

/-- Pointwise convergence `dist (paramCoord (t + 1) ω) (paramCoord t ω) / exp(-t / 2) → 0` for
every trajectory `ω` following the deterministic covariance updates of `rwmStateAdaptiveUpdate`. -/
theorem tendsto_dist_paramCoord_div_exp_of_rwmStateAdaptiveUpdate {d : ℕ}
    (ω : ℕ → CovParam d 1 2 × EuclideanSpace ℝ (Fin d))
    (hω : ∀ n : ℕ, paramCoord (n + 1) ω = rwmStateAdaptiveUpdate d n (frestrictLe n ω)) :
    Tendsto (fun t : ℕ ↦ dist (paramCoord (t + 1) ω) (paramCoord t ω) /
      Real.exp (-(t : ℝ) / 2)) atTop (𝓝 0) := by
  open scoped Matrix.Norms.Frobenius in
  let C_one : ℝ := ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖
  have hC_nn : 0 ≤ C_one := norm_nonneg _
  have hexp_zero : Tendsto (fun t : ℕ ↦ Real.exp (-(t : ℝ) / 2)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℕ ↦ -(1 / 2 : ℝ) * (t : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop
    refine (Real.tendsto_exp_atBot.comp hlin).congr fun t ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    ring
  have hmaj_zero : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) * C_one * Real.exp (-(t : ℝ) / 2))
      atTop (𝓝 0) := by
    simpa using hexp_zero.const_mul ((1 / 2 : ℝ) * C_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj_zero
    (Eventually.of_forall fun t ↦ div_nonneg dist_nonneg (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  cases t with
  | zero => omega
  | succ n =>
    have h1 := hω n
    have h2 := hω (n + 1)
    rw [dist_covParam_eq_frobenius, h1, h2, rwmStateAdaptiveUpdate_def, rwmStateAdaptiveUpdate_def,
      ← sub_smul, norm_smul, Real.norm_eq_abs]
    let s₁ := rwmStateAdaptiveScale n (lastState n (frestrictLe n ω))
    let s₂ := rwmStateAdaptiveScale (n + 1) (lastState (n + 1) (frestrictLe (n + 1) ω))
    obtain ⟨hs₁_lo, hs₁_hi⟩ := rwmStateAdaptiveScale_mem_Icc n (lastState n (frestrictLe n ω))
    obtain ⟨hs₂_lo, hs₂_hi⟩ :=
      rwmStateAdaptiveScale_mem_Icc (n + 1) (lastState (n + 1) (frestrictLe (n + 1) ω))
    have hexp_mono : Real.exp (-(((n + 1 : ℕ) : ℝ) + 1)) ≤ Real.exp (-((n : ℝ) + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      push_cast
      linarith
    have hs₂_hi' : s₂ ≤ 1 + (1 / 2 : ℝ) * Real.exp (-((n : ℝ) + 1)) :=
      hs₂_hi.trans (by linarith)
    have habs : |s₂ - s₁| ≤ (1 / 2 : ℝ) * Real.exp (-((n : ℝ) + 1)) :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hn_cast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hn_cast]
    calc (|s₂ - s₁| * C_one) / Real.exp (-((n : ℝ) + 1) / 2)
        ≤ ((1 / 2 : ℝ) * Real.exp (-((n : ℝ) + 1)) * C_one) /
            Real.exp (-((n : ℝ) + 1) / 2) := by gcongr
      _ = (1 / 2 : ℝ) * C_one *
            (Real.exp (-((n : ℝ) + 1)) / Real.exp (-((n : ℝ) + 1) / 2)) := by ring
      _ = (1 / 2 : ℝ) * C_one * Real.exp (-((n : ℝ) + 1) / 2) := by
          rw [← Real.exp_sub]
          congr 2
          ring

/-- Under `adaptiveLaw P (rwmStateAdaptivePlan d) γ₀ x₀`, almost every trajectory satisfies
`∀ n, paramCoord (n + 1) ω = rwmStateAdaptiveUpdate d n (frestrictLe n ω)` and hence
`dist (paramCoord (t + 1) ω) (paramCoord t ω) / exp(-t / 2) → 0`. -/
theorem ae_tendsto_dist_paramCoord_rwmStateAdaptivePlan {d : ℕ}
    (P : Kernel (CovParam d 1 2 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel P] (γ₀ : CovParam d 1 2) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂adaptiveLaw P (rwmStateAdaptivePlan d) γ₀ x₀,
      Tendsto (fun t : ℕ ↦ dist (paramCoord (t + 1) ω) (paramCoord t ω) /
        Real.exp (-(t : ℝ) / 2)) atTop (𝓝 0) := by
  let _ : SecondCountableTopology (CovParam d 1 2) := secondCountableTopology_covParam d 1 2
  let μ := adaptiveLaw P (rwmStateAdaptivePlan d) γ₀ x₀
  let E : ℕ → Set (ℕ → CovParam d 1 2 × EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ {ω | paramCoord (n + 1) ω ≠ rwmStateAdaptiveUpdate d n (frestrictLe n ω)}
  have hdiag_meas : MeasurableSet {q : CovParam d 1 2 × CovParam d 1 2 | q.1 ≠ q.2} :=
    isClosed_diagonal.isOpen_compl.measurableSet
  have hE_null : ∀ n : ℕ, μ (E n) = 0 := fun n ↦ by
    have hEn_meas : MeasurableSet (E n) :=
      hdiag_meas.preimage ((measurable_paramCoord (n + 1)).prodMk
        ((measurable_rwmStateAdaptiveUpdate d n).comp (measurable_frestrictLe n)))
    let F : (Π _ : Finset.Iic n, CovParam d 1 2 × EuclideanSpace ℝ (Fin d)) ×
        (CovParam d 1 2 × EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
      fun p ↦ {q : CovParam d 1 2 × CovParam d 1 2 | q.1 ≠ q.2}.indicator 1
        (p.2.1, rwmStateAdaptiveUpdate d n p.1)
    have hF_meas : Measurable F :=
      (measurable_const.indicator hdiag_meas).comp
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_rwmStateAdaptiveUpdate d n).comp measurable_fst))
    rw [← lintegral_indicator_one hEn_meas]
    have hlhs : (∫⁻ ω, (E n).indicator 1 ω ∂μ) = ∫⁻ ω, F (frestrictLe n ω, ω (n + 1)) ∂μ :=
      lintegral_congr fun ω ↦ by
        by_cases h : paramCoord (n + 1) ω ≠ rwmStateAdaptiveUpdate d n (frestrictLe n ω)
        · rw [indicator_of_mem (show ω ∈ E n from h)]
          dsimp only [F]
          rw [indicator_of_mem
            (show ((ω (n + 1)).1, rwmStateAdaptiveUpdate d n (frestrictLe n ω)) ∈
              {q : CovParam d 1 2 × CovParam d 1 2 | q.1 ≠ q.2} from h)]
          rfl
        · rw [indicator_of_notMem (show ω ∉ E n from h)]
          dsimp only [F]
          rw [indicator_of_notMem
            (show ((ω (n + 1)).1, rwmStateAdaptiveUpdate d n (frestrictLe n ω)) ∉
              {q : CovParam d 1 2 × CovParam d 1 2 | q.1 ≠ q.2} from h)]
    rw [hlhs, lintegral_frestrictLe_succ_adaptiveLaw P (rwmStateAdaptivePlan d) γ₀ x₀ n hF_meas]
    have hzero : ∀ ω : ℕ → CovParam d 1 2 × EuclideanSpace ℝ (Fin d),
        ∫⁻ z, F (frestrictLe n ω, z)
          ∂adaptiveStepKernel P (rwmStateAdaptivePlan d) n (frestrictLe n ω) = 0 := fun ω ↦ by
      have hFz : Measurable (fun z ↦ F (frestrictLe n ω, z)) :=
        hF_meas.comp measurable_prodMk_left
      rw [lintegral_adaptiveStepKernel P (rwmStateAdaptivePlan d) n (frestrictLe n ω) hFz,
        rwmStateAdaptivePlan_kernel_apply]
      have hinner_meas : Measurable (fun γ' : CovParam d 1 2 ↦
          ∫⁻ x', F (frestrictLe n ω, (γ', x')) ∂P (γ', stateCoord n ω)) := by
        have hm : Measurable (Function.uncurry fun (p : CovParam d 1 2 × EuclideanSpace ℝ (Fin d))
            (x' : EuclideanSpace ℝ (Fin d)) ↦ F (frestrictLe n ω, (p.1, x'))) :=
          hFz.comp (measurable_fst.fst.prodMk measurable_snd)
        exact hm.lintegral_kernel_prod_right.comp measurable_prodMk_right
      rw [lastState_frestrictLe, lintegral_dirac' _ hinner_meas]
      simp [F]
    simp [hzero]
  have hae_eq : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      paramCoord (n + 1) ω = rwmStateAdaptiveUpdate d n (frestrictLe n ω) := by
    rw [ae_iff]
    have hset : {ω | ¬ ∀ n : ℕ,
        paramCoord (n + 1) ω = rwmStateAdaptiveUpdate d n (frestrictLe n ω)} = ⋃ n, E n := by
      ext ω; simp [E]
    rw [hset]
    exact measure_iUnion_null hE_null
  filter_upwards [hae_eq] with ω hω
  exact tendsto_dist_paramCoord_div_exp_of_rwmStateAdaptiveUpdate ω hω

/-- **Intended-domain non-vacuity and two-sided convergence rate bounds on
`smoothPowerPotential d m` with `rwmStateAdaptivePlan d`**: for every `d ≥ 1`, `m ∈ (0, 1)`, and
initial state `(γ₀, x₀) ∈ CovParam d 1 2 × ℝ^d`, `rwmStateAdaptivePlan d` is non-constant and
simultaneously satisfies the universal subgeometric lower bound and the quantitative subgeometric
upper bound with decay schedule `G t = exp(-t / 2)`. -/
theorem smoothPowerPotential_adaptive_rwm_bounds {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (γ₀ : CovParam d 1 2) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let hU := isSubexponentialPotential_smoothPowerPotential d hm
    let P := rwmKernel (lamMin := 1) (lamMax := 2)
      (smoothPowerPotential d m) hU.contDiff.continuous.measurable
    let π := rwmTargetMeasure (smoothPowerPotential d m)
    let G : ℕ → ℝ := fun t ↦ Real.exp (-(t : ℝ) / 2)
    rwmStateAdaptivePlan d ≠ constAdaptationPlan γ₀ ∧
      (∃ c_lo > 0, ∃ M_lo > 0, ∀ t : ℕ,
        M_lo * Real.exp (-c_lo * (t : ℝ) ^ (m / (2 - m))) ≤
          boundedWassersteinDist (adaptiveMarginal P (rwmStateAdaptivePlan d) γ₀ x₀ t) π) ∧
      (∃ M_hi > 0, ∃ c_hi > 0, ∃ J_star > 0, ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ S_ε : ℕ, ∀ t : ℕ,
        let T := S_ε + invDecayStep G (J_star * (t : ℝ) ^ 2 / ε)
        boundedWassersteinDist (adaptiveMarginal P (rwmStateAdaptivePlan d) γ₀ x₀ (T + t)) π ≤
          M_hi * T * Real.exp (-c_hi * (t : ℝ) ^ ((m / (2 - m)) * (1 - m / (2 - m)))) + ε) := by
  intro hU P π G
  have hG_pos : ∀ t : ℕ, 0 < G t := fun t ↦ Real.exp_pos _
  have hG_anti : StrictAnti G := fun a b hab ↦ by
    dsimp only [G]
    refine Real.exp_lt_exp.mpr ?_
    have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
    linarith
  have hG_zero : Tendsto G atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℕ ↦ -(1 / 2 : ℝ) * (t : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_natCast_atTop_atTop
    refine (Real.tendsto_exp_atBot.comp hlin).congr fun t ↦ ?_
    dsimp only [G, Function.comp_apply]
    congr 1
    ring
  have hdist := ae_tendsto_dist_paramCoord_rwmStateAdaptivePlan P γ₀ x₀
  obtain ⟨c_lo, hc_lo, M_lo, hM_lo, hlb_inf⟩ :=
    proposition_adaptive_rwm_result hd zero_lt_one one_le_two hU γ₀ x₀
  have hlb_plan : ∀ t : ℕ,
      M_lo * Real.exp (-c_lo * (t : ℝ) ^ (m / (2 - m))) ≤
        boundedWassersteinDist (adaptiveMarginal P (rwmStateAdaptivePlan d) γ₀ x₀ t) π := by
    intro t
    have hbdd : BddBelow ((fun Q : AdaptationPlan (CovParam d 1 2) (EuclideanSpace ℝ (Fin d)) ↦
        boundedWassersteinDist (adaptiveMarginal P Q γ₀ x₀ t) π) '' univ) :=
      ⟨0, by rintro _ ⟨_, -, rfl⟩; exact boundedWassersteinDist_nonneg _ _⟩
    exact (hlb_inf t).trans (csInf_le hbdd (mem_image_of_mem _ (mem_univ (rwmStateAdaptivePlan d))))
  exact ⟨rwmStateAdaptivePlan_ne_constAdaptationPlan hd γ₀,
    ⟨c_lo, hc_lo, M_lo, hM_lo, hlb_plan⟩,
    proposition_adaptive_rwm_ub zero_lt_one one_le_two hU γ₀ x₀ (rwmStateAdaptivePlan d)
      hG_pos hG_anti hG_zero hdist⟩

end BenchmarkWitness

end Papers.arxiv_2411_17084
