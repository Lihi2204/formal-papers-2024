module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.CorollaryOne
public import Papers.arxiv_2403_19587.ExamplesToy
public import Papers.arxiv_2403_19587.MainTheorems

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Complexity Estimates for `tIPLAc` (`Corollary 2`) and Erratum 6 Counterexamples

General, pinned-stepsize, asymptotic, and `(dθ, dx)`-uniform `W₂`/`L²` sample and iteration
complexity bounds for `tIPLAc` under both `HasCoordDissipativity` (`A3-i`) and
`HasCoupledCoordDissipativity` (`A3-ii`), plus explicit counterexamples witnessing Erratum 6
(`erratum6_cor2_arbitrary_small_lam_false`, `erratum6_cor2_dim_log_dx_false`,
`erratum6_cor2_dim_omitted_r0_false`), for Tim Johnston, Nikolaos Makras, and Sotirios Sabanis,
*Taming the Interacting Particle Langevin Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.cor2_tIPLAc_coordDissip_general_complexity`,
  `Papers.arxiv_2403_19587.cor2_tIPLAc_coordDissip_pinned_step_complexity`,
  `Papers.arxiv_2403_19587.cor2_tIPLAc_coupledCoordDissip_general_complexity`,
  `Papers.arxiv_2403_19587.cor2_tIPLAc_coupledCoordDissip_pinned_step_complexity`,
  `Papers.arxiv_2403_19587.cor2_tIPLAc_coordDissip_asymptotic_complexity`,
  `Papers.arxiv_2403_19587.cor2_tIPLAc_coupledCoordDissip_asymptotic_complexity`,
  `Papers.arxiv_2403_19587.cor2_tIPLAc_coordDissip_dimension_complexity`,
  `Papers.arxiv_2403_19587.cor2_tIPLAc_coupledCoordDissip_dimension_complexity`,
  `Papers.arxiv_2403_19587.erratum6_cor2_arbitrary_small_lam_false`,
  `Papers.arxiv_2403_19587.erratum6_cor2_dim_log_dx_false`,
  `Papers.arxiv_2403_19587.erratum6_cor2_dim_omitted_r0_false`.

## Source correspondence & errata

* `tIPLA_arxiv.tex`, Section 3.4, `Corollary 2` (ll. 330–334):
  repaired target measure `Measure.dirac (marginalMaximizer U)` instead of `\pi_\beta`, squared
  constant `C_0 ^ 2` in the `\lambda` denominator, explicit `\lambda`-dependent `n`-threshold in
  general complexity versus pinned-stepsize evaluation, `(dθ, dx)`-uniform complexity scaling
  (`N = Θ(dθ)`, `λ = Θ((1 + dθ + dx)^(-(2ℓ+2)))`, `n = O((1 + dθ + dx)^(2ℓ+2) log(2 + √dx))`),
  and counterexamples `erratum6_cor2_arbitrary_small_lam_false`, `erratum6_cor2_dim_log_dx_false`,
  and `erratum6_cor2_dim_omitted_r0_false`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))

section CorollaryTwoAndErratumSix

/-- **Corollary 2 (`tIPLAc`, decoupled `A3-i`, general `\epsilon`-complexity, repaired per Errata
3–6)**: for any `N ≥ 9 dθ / (μ ε^2)` (`0 < N`), `lam ∈ (0, 1/(4μ))` with
`lam ≤ ε^2 / (9 C₀^2 (1 + dθ + dx)^(2ℓ+2))`, and
`n ≥ (1 / (μ lam)) * log(3 (R₀ + √(dx/μ + ε^2/9)) / ε)`, both `W₂(δ_{θ*}, Law(θ_n^{λ,c}))` and
the `L²` error are bounded by `ε`. -/
theorem cor2_tIPLAc_coordDissip_general_complexity {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L ℓ μ M₀ lam ε : ℝ} {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N) (hε : 0 < ε)
    (hN_bd : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ))
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hlam : lam ∈ Ioo 0 (1 / (4 * μ)))
    (hlam_bd : lam ≤ ε ^ 2 / (9 * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
      (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2)))
    {n : ℕ} (hn : (1 / (μ * lam)) *
      Real.log (3 * (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤ (n : ℝ)) :
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
        (P.map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n)) ≤ ENNReal.ofReal ε ∧
      Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤ ε := by
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  let C₀ : ℝ := tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L
  have hC_pos : 0 < C₀ := tIplaCDiscretizationConst_pos hμ hb_nn hz₀.2.1
  have ht1 : Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) ≤ ε / 3 := term1_sqrt_le hN hμ hε hN_bd
  have ht2 : Real.sqrt lam * C₀ * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (ℓ + 1) ≤ ε / 3 := by
    have hB_pos : 0 < (1 + (dθ : ℝ) + (dx : ℝ)) ^ (ℓ + 1) := by positivity
    have hr2 : ((1 + (dθ : ℝ) + (dx : ℝ)) ^ (ℓ + 1)) ^ 2 =
        (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    exact term2_sqrt_le hC_pos hB_pos hε hlam.1.le (hr2 ▸ hlam_bd)
  have hdx_le := term3_dx_div_le (dx := dx) hN hμ hε hN_bd
  have hS_mono : Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ))) ≤
      Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9) :=
    add_le_add le_rfl (Real.sqrt_le_sqrt hdx_le)
  have hrate : 0 < μ * lam := mul_pos hμ hlam.1
  have hdx_ge : (ε / 3) ^ 2 ≤ (dx : ℝ) / μ + ε ^ 2 / 9 := by
    rw [div_pow]; linarith [show (0 : ℝ) ≤ (dx : ℝ) / μ by positivity]
  have ht3_base := term3_exp_le hrate hε (Real.sqrt_nonneg _) hdx_ge
    (by simpa only [one_div] using hn)
  have hexp_eq : Real.exp (-μ * (n : ℝ) * lam) = Real.exp (-(n : ℝ) * (μ * lam)) := by
    congr 1; ring
  have ht3 : Real.exp (-μ * (n : ℝ) * lam) *
      (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) ≤ ε / 3 := by
    rw [hexp_eq]
    exact (mul_le_mul_of_nonneg_left hS_mono (Real.exp_pos _).le).trans ht3_base
  have hsum : Real.sqrt ((dθ : ℝ) / (μ * (N : ℝ))) +
        Real.exp (-μ * (n : ℝ) * lam) *
          (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
            Real.sqrt (((dx : ℝ) * N + dθ) / (μ * (N : ℝ)))) +
        Real.sqrt lam * C₀ * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (ℓ + 1) ≤ ε := by linarith
  exact ⟨(thm2_tIPLAc_coordDissip_global_error_wasserstein hU_lip hU_sc hU_cd hN hlam hz₀ hz₀_meas
      hB hzB n).trans (ENNReal.ofReal_le_ofReal hsum),
    (thm2_tIPLAc_coordDissip_global_error_explicit hU_lip hU_sc hU_cd hN hlam hz₀ hz₀_meas hB
      hzB n).trans hsum⟩

/-- **Corollary 2 (`tIPLAc`, decoupled `A3-i`, pinned-stepsize complexity)**: at
`lam = min lam₀ (ε^2 / (9 C₀^2 (1 + dθ + dx)^(2ℓ+2)))` when this `≤ lam₀ < 1/(4μ)`, recovers
`n ≥ (9 / (μ ε^2)) C₀^2 (1 + dθ + dx)^(2ℓ+2) log(3 (R₀ + √(dx/μ + ε^2/9)) / ε)`. -/
theorem cor2_tIPLAc_coordDissip_pinned_step_complexity {dθ dx N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {L ℓ μ M₀ lam₀ ε : ℝ} {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N) (hε : 0 < ε)
    (hN_bd : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ))
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hlam₀ : lam₀ < 1 / (4 * μ))
    (hlam_min : ε ^ 2 / (9 * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
      (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2)) ≤ lam₀)
    {n : ℕ} (hn : (9 / (μ * ε ^ 2)) *
      (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
      (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) *
      Real.log (3 * (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤ (n : ℝ)) :
    let lam : ℝ := min lam₀ (ε ^ 2 / (9 * (tIplaCDiscretizationConst M₀ μ
      (tIplaDissipConst μ U) ℓ L) ^ 2 * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2)))
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
        (P.map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n)) ≤ ENNReal.ofReal ε ∧
      Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤ ε := by
  intro lam
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  let C₀ := tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L
  have hC := tIplaCDiscretizationConst_pos (ℓ := ℓ) (L := L) hμ hb_nn hz₀.2.1
  have hlam_eq : lam = ε ^ 2 / (9 * C₀ ^ 2 * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2)) :=
    min_eq_right hlam_min
  have hlam_mem : lam ∈ Ioo 0 (1 / (4 * μ)) :=
    ⟨by rw [hlam_eq]; positivity, (min_le_left _ _).trans_lt hlam₀⟩
  have hrate : 1 / (μ * lam) =
      (9 / (μ * ε ^ 2)) * C₀ ^ 2 * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) := by
    rw [hlam_eq]; field_simp [hμ.ne', hC.ne', hε.ne']
  exact cor2_tIPLAc_coordDissip_general_complexity hU_lip hU_sc hU_cd hN hε hN_bd hz₀ hz₀_meas
    hB hzB hlam_mem hlam_eq.le (hrate ▸ hn)

/-- **Corollary 2 (`tIPLAc`, coupled `A3-ii`, general `\epsilon`-complexity)**: same `N`, `lam`, `n`
complexity under `HasCoupledCoordDissipativity μ ρ U` (`dθ = dx = d`, `lam < 1 / (8 * μ)`). -/
theorem cor2_tIPLAc_coupledCoordDissip_general_complexity {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {L ℓ μ ρ M₀ lam ε : ℝ} {U : tPair(d, d) → ℝ}
    {z₀ : Ω → tState(d, d, N)} {B : ℝ → Ω → tState(d, d, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hε : 0 < ε)
    (hN_bd : 9 * (d : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ))
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hlam : lam ∈ Ioo 0 (1 / (8 * μ)))
    (hlam_bd : lam ≤ ε ^ 2 / (9 * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
      (1 + (d : ℝ) + (d : ℝ)) ^ (2 * ℓ + 2)))
    {n : ℕ} (hn : (1 / (μ * lam)) *
      Real.log (3 * (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt ((d : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤ (n : ℝ)) :
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
        (P.map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n)) ≤ ENNReal.ofReal ε ∧
      Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤ ε := by
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  let C₀ : ℝ := tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L
  have hC_pos : 0 < C₀ := tIplaCDiscretizationConst_pos hμ hb_nn hz₀.2.1
  have ht1 : Real.sqrt ((d : ℝ) / (μ * (N : ℝ))) ≤ ε / 3 := term1_sqrt_le hN hμ hε hN_bd
  have ht2 : Real.sqrt lam * C₀ * (1 + (d : ℝ) + (d : ℝ)) ^ (ℓ + 1) ≤ ε / 3 := by
    have hB_pos : 0 < (1 + (d : ℝ) + (d : ℝ)) ^ (ℓ + 1) := by positivity
    have hr2 : ((1 + (d : ℝ) + (d : ℝ)) ^ (ℓ + 1)) ^ 2 =
        (1 + (d : ℝ) + (d : ℝ)) ^ (2 * ℓ + 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    exact term2_sqrt_le hC_pos hB_pos hε hlam.1.le (hr2 ▸ hlam_bd)
  have hdx_le := term3_dx_div_le (dx := d) hN hμ hε hN_bd
  have hS_mono : Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt (((d : ℝ) * N + d) / (μ * (N : ℝ))) ≤
      Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt ((d : ℝ) / μ + ε ^ 2 / 9) :=
    add_le_add le_rfl (Real.sqrt_le_sqrt hdx_le)
  have hrate : 0 < μ * lam := mul_pos hμ hlam.1
  have hdx_ge : (ε / 3) ^ 2 ≤ (d : ℝ) / μ + ε ^ 2 / 9 := by
    rw [div_pow]; linarith [show (0 : ℝ) ≤ (d : ℝ) / μ by positivity]
  have ht3_base := term3_exp_le hrate hε (Real.sqrt_nonneg _) hdx_ge
    (by simpa only [one_div] using hn)
  have hexp_eq : Real.exp (-μ * (n : ℝ) * lam) = Real.exp (-(n : ℝ) * (μ * lam)) := by
    congr 1; ring
  have ht3 : Real.exp (-μ * (n : ℝ) * lam) *
      (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt (((d : ℝ) * N + d) / (μ * (N : ℝ)))) ≤ ε / 3 := by
    rw [hexp_eq]
    exact (mul_le_mul_of_nonneg_left hS_mono (Real.exp_pos _).le).trans ht3_base
  have hsum : Real.sqrt ((d : ℝ) / (μ * (N : ℝ))) +
        Real.exp (-μ * (n : ℝ) * lam) *
          (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
            Real.sqrt (((d : ℝ) * N + d) / (μ * (N : ℝ)))) +
        Real.sqrt lam * C₀ * (1 + (d : ℝ) + (d : ℝ)) ^ (ℓ + 1) ≤ ε := by linarith
  exact ⟨(thm2_tIPLAc_coupledCoordDissip_global_error_wasserstein hU_lip hU_sc hU_ccd hN hlam hz₀
      hz₀_meas hB hzB n).trans (ENNReal.ofReal_le_ofReal hsum),
    (thm2_tIPLAc_coupledCoordDissip_global_error_explicit hU_lip hU_sc hU_ccd hN hlam hz₀ hz₀_meas
      hB hzB n).trans hsum⟩

/-- **Corollary 2 (`tIPLAc`, coupled `A3-ii`, pinned-stepsize complexity)**. -/
theorem cor2_tIPLAc_coupledCoordDissip_pinned_step_complexity {d N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {L ℓ μ ρ M₀ lam₀ ε : ℝ} {U : tPair(d, d) → ℝ}
    {z₀ : Ω → tState(d, d, N)} {B : ℝ → Ω → tState(d, d, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N) (hε : 0 < ε)
    (hN_bd : 9 * (d : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ))
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hlam₀ : lam₀ < 1 / (8 * μ))
    (hlam_min : ε ^ 2 / (9 * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
      (1 + (d : ℝ) + (d : ℝ)) ^ (2 * ℓ + 2)) ≤ lam₀)
    {n : ℕ} (hn : (9 / (μ * ε ^ 2)) *
      (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
      (1 + (d : ℝ) + (d : ℝ)) ^ (2 * ℓ + 2) *
      Real.log (3 * (Real.sqrt (∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P) +
        Real.sqrt ((d : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤ (n : ℝ)) :
    let lam : ℝ := min lam₀ (ε ^ 2 / (9 * (tIplaCDiscretizationConst M₀ μ
      (tIplaDissipConst μ U) ℓ L) ^ 2 * (1 + (d : ℝ) + (d : ℝ)) ^ (2 * ℓ + 2)))
    TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
        (P.map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n)) ≤ ENNReal.ofReal ε ∧
      Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale N (z₀ ω)) n)‖ ^ 2 ∂P) ≤ ε := by
  intro lam
  have hμ := hU_sc.2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  let C₀ := tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L
  have hC := tIplaCDiscretizationConst_pos (ℓ := ℓ) (L := L) hμ hb_nn hz₀.2.1
  have hlam_eq : lam = ε ^ 2 / (9 * C₀ ^ 2 * (1 + (d : ℝ) + (d : ℝ)) ^ (2 * ℓ + 2)) :=
    min_eq_right hlam_min
  have hlam_mem : lam ∈ Ioo 0 (1 / (8 * μ)) :=
    ⟨by rw [hlam_eq]; positivity, (min_le_left _ _).trans_lt hlam₀⟩
  have hrate : 1 / (μ * lam) =
      (9 / (μ * ε ^ 2)) * C₀ ^ 2 * (1 + (d : ℝ) + (d : ℝ)) ^ (2 * ℓ + 2) := by
    rw [hlam_eq]; field_simp [hμ.ne', hC.ne', hε.ne']
  exact cor2_tIPLAc_coupledCoordDissip_general_complexity hU_lip hU_sc hU_ccd hN hε hN_bd hz₀
    hz₀_meas hB hzB hlam_mem hlam_eq.le (hrate ▸ hn)

private lemma tIPLAc_asymptotic_core {dθ dx : ℕ} {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {L ℓ μ M₀ k_lam : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hk : 0 < k_lam)
    {z₀ : ∀ N, Ω N → tState(dθ, dx, N)} {B : ∀ N, ℝ → Ω N → tState(dθ, dx, N)}
    (hdisc : ∀ {N : ℕ} (lam ε : ℝ) {n : ℕ}, 0 < N → lam ∈ Ioo 0 (1 / (k_lam * μ)) →
      HasUniformParticleInitialMoment ℓ M₀ (P N) (z₀ N) → Measurable (z₀ N) →
      IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N) →
      IndepFun (z₀ N) (fun ω (t : ℝ) ↦ B N t ω) (P N) → 0 < ε →
      9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ) →
      lam ≤ ε ^ 2 / (9 * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
        (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2)) →
      (1 / (μ * lam)) *
        Real.log (3 * (Real.sqrt (∫ ω, ‖z₀ N ω - rescaledJointMinimizer N U‖ ^ 2 ∂(P N)) +
          Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤ (n : ℝ) →
      TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (z₀ N ω)) n)) ≤ ENNReal.ofReal ε ∧
        Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
          (tIplaUnrescale N (z₀ N ω)) n)‖ ^ 2 ∂(P N)) ≤ ε)
    (hz₀ : ∀ N, HasUniformParticleInitialMoment ℓ M₀ (P N) (z₀ N))
    (hz₀_meas : ∀ N, Measurable (z₀ N))
    (hB : ∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N))
    (hzB : ∀ N, IndepFun (z₀ N) (fun ω (t : ℝ) ↦ B N t ω) (P N)) :
    ∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        lam ∈ Ioo 0 (1 / (k_lam * μ)) ∧
        c_N * ε ^ (-2 : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * ε ^ (-2 : ℝ) ∧
        c_lam * ε ^ (2 : ℝ) ≤ lam ∧ lam ≤ C_lam * ε ^ (2 : ℝ) ∧
        (n : ℝ) ≤ C_n * ε ^ (-2 : ℝ) * Real.log (1 / ε) ∧
        TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (z₀ N ω)) n)) ≤ ENNReal.ofReal ε ∧
        Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
          (tIplaUnrescale N (z₀ N ω)) n)‖ ^ 2 ∂(P N)) ≤ ε := by
  have hμ := hU_sc.2.1
  have hℓ := hU_lip.2.2.1
  have hM₀ := (hz₀ 1).2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  let C₀ : ℝ := tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L
  have hC_pos : 0 < C₀ := tIplaCDiscretizationConst_pos hμ hb_nn hM₀
  let D : ℝ := (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2)
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let C_lam : ℝ := (9 * C₀ ^ 2 * D)⁻¹
  have hClam : 0 < C_lam := by dsimp [C_lam]; positivity
  let c_lam : ℝ := min (2 / (k_lam * μ)) C_lam
  have hclam : 0 < c_lam := lt_min (by positivity) hClam
  let c_N : ℝ := 1
  let C_N : ℝ := 9 * (dθ : ℝ) / μ + 2
  have hcN : 0 < c_N := by norm_num
  have hCN : c_N ≤ C_N := by dsimp [c_N, C_N]; linarith [show 0 ≤ 9 * (dθ : ℝ) / μ by positivity]
  let B₀ : ℝ := max 1 (3 * (Real.sqrt (1 + M₀) + ‖jointMinimizer U‖ +
    Real.sqrt ((dx : ℝ) / μ + 1 / 36)))
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  have hlogB₀ : 0 ≤ Real.log B₀ := Real.log_nonneg hB₀
  let C_A : ℝ := (μ * c_lam)⁻¹
  have hCA : 0 ≤ C_A := by positivity
  let C_n : ℝ := C_A * (Real.log B₀ / Real.log 2 + 1) + (Real.log 2)⁻¹
  refine ⟨c_N, C_N, c_lam, C_lam, C_n, hcN, hCN, hclam,
    min_le_right _ _, add_pos_of_nonneg_of_pos (mul_nonneg hCA (by positivity))
    (inv_pos.mpr (Real.log_pos one_lt_two)), fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  have hε_neg2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε0.le, Real.rpow_natCast]
  have hε_sq_le : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have h4_le_neg2 : (4 : ℝ) ≤ ε ^ (-2 : ℝ) := by
    rw [hε_neg2, le_inv_comm₀ (by norm_num) (sq_pos_of_pos hε0)]; linarith
  let N : ℕ := Nat.ceil ((9 * (dθ : ℝ) / μ + 1) * ε ^ (-2 : ℝ))
  have hX_N : (9 * (dθ : ℝ) / μ + 1) * ε ^ (-2 : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hcN_le : c_N * ε ^ (-2 : ℝ) ≤ (N : ℝ) := by
    dsimp [c_N]
    have hmul : 1 * ε ^ (-2 : ℝ) ≤ (9 * (dθ : ℝ) / μ + 1) * ε ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 9 * (dθ : ℝ) / μ by positivity])
        (by positivity)
    exact hmul.trans hX_N
  have hN : 0 < N := by
    rw [← Nat.cast_pos (α := ℝ)]
    exact lt_of_lt_of_le (by dsimp [c_N] at hcN_le; linarith) hcN_le
  have hN_bd : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ) := by
    have h1 : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (9 * (dθ : ℝ) / μ + 1) * ε ^ (-2 : ℝ) := by
      rw [hε_neg2, add_mul, one_mul, show 9 * (dθ : ℝ) / μ * (ε ^ 2)⁻¹ =
        9 * (dθ : ℝ) / (μ * ε ^ 2) by ring]
      exact le_add_of_nonneg_right (by positivity)
    exact h1.trans hX_N
  have hCN_le : (N : ℝ) ≤ C_N * ε ^ (-2 : ℝ) := by
    have hceil : (N : ℝ) ≤ (9 * (dθ : ℝ) / μ + 1) * ε ^ (-2 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h1_le : (1 : ℝ) ≤ ε ^ (-2 : ℝ) := by linarith
    dsimp [C_N]; linarith
  let lam : ℝ := min (1 / (2 * k_lam * μ)) (C_lam * ε ^ 2)
  have hlam_pos : 0 < lam := lt_min (by positivity) (by positivity)
  have hlam_lt : lam < 1 / (k_lam * μ) :=
    (min_le_left _ _).trans_lt (div_lt_div_of_pos_left one_pos (by positivity) (by nlinarith))
  have hlam_ge : c_lam * ε ^ (2 : ℝ) ≤ lam := by
    rw [Real.rpow_two]
    refine le_min ?_ (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    calc c_lam * ε ^ 2 ≤ (2 / (k_lam * μ)) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ (2 / (k_lam * μ)) * (1 / 4) := mul_le_mul_of_nonneg_left hε_sq_le (by positivity)
      _ = 1 / (2 * k_lam * μ) := by ring
  have hlam_le : lam ≤ C_lam * ε ^ (2 : ℝ) := by rw [Real.rpow_two]; exact min_le_right _ _
  have hlam_bd : lam ≤ ε ^ 2 / (9 * C₀ ^ 2 * D) := by
    refine (min_le_right _ _).trans_eq ?_; dsimp [C_lam]; ring
  have : IsProbabilityMeasure (P N) := (hB N).isProbabilityMeasure
  let R₀ : ℝ := Real.sqrt (∫ ω, ‖z₀ N ω - rescaledJointMinimizer N U‖ ^ 2 ∂(P N))
  let X : ℝ := (1 / (μ * lam)) *
    Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε)
  let n : ℕ := Nat.ceil X
  have hn_ge : X ≤ (n : ℝ) := Nat.le_ceil X
  have hfin := (hz₀ N).hasFiniteInitialMoment hN (by linarith)
  have hM₀_le := (hz₀ N).integral_rpow_le hN (by linarith)
  have hR₀_bd : R₀ ≤ Real.sqrt (1 + M₀) + ‖jointMinimizer U‖ :=
    r0_le_of_finiteInitialMoment U hN hℓ hfin hM₀_le
  have hdx_bd : Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9) ≤ Real.sqrt ((dx : ℝ) / μ + 1 / 36) :=
    Real.sqrt_le_sqrt (by linarith)
  have harg_le : 3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε ≤ B₀ / ε := by
    refine div_le_div_of_nonneg_right ?_ hε0.le
    exact (mul_le_mul_of_nonneg_left (add_le_add hR₀_bd hdx_bd) (by norm_num)).trans
      (le_max_right _ _)
  have harg_ge1 : 1 ≤ 3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε := by
    refine (one_le_div hε0).mpr ?_
    have := Real.le_sqrt_of_sq_le (show (ε / 3) ^ 2 ≤ (dx : ℝ) / μ + ε ^ 2 / 9 by
      rw [div_pow]; linarith [show (0 : ℝ) ≤ (dx : ℝ) / μ by positivity])
    linarith [Real.sqrt_nonneg (∫ ω, ‖z₀ N ω - rescaledJointMinimizer N U‖ ^ 2 ∂(P N))]
  have hlog_le : Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤
      Real.log (B₀ / ε) := Real.log_le_log (by linarith) harg_le
  have hrate_bd : 1 / (μ * lam) ≤ C_A * ε ^ (-2 : ℝ) := by
    have hden : μ * (c_lam * ε ^ 2) ≤ μ * lam := by
      have := hlam_ge; rw [Real.rpow_two] at this; gcongr
    have h1 := div_le_div_of_nonneg_left zero_le_one (by positivity) hden
    refine h1.trans_eq ?_; dsimp [C_A]; rw [hε_neg2]; ring
  have hX_bd : X ≤ C_A * ε ^ (-2 : ℝ) * Real.log (B₀ / ε) :=
    mul_le_mul hrate_bd hlog_le (Real.log_nonneg harg_ge1) (by positivity)
  have hn_asym : (n : ℝ) ≤ C_n * ε ^ (-2 : ℝ) * Real.log (1 / ε) :=
    nat_ceil_asymptotic zero_lt_two hCA hB₀ hε0 hε1 hX_bd
  have hres := hdisc lam ε hN ⟨hlam_pos, hlam_lt⟩ (hz₀ N) (hz₀_meas N) (hB N) (hzB N) hε0 hN_bd
    hlam_bd hn_ge
  exact ⟨N, hN, lam, n, ⟨hlam_pos, hlam_lt⟩, hcN_le, hCN_le, hlam_ge, hlam_le, hn_asym, hres.1,
    hres.2⟩

/-- **Corollary 2 (`tIPLAc`, decoupled `A3-i`, asymptotic complexity)**: `N = Θ(ε ^ (-2))`,
`lam = Θ(ε ^ 2)`, and `n ≤ C_n * ε ^ (-2) * log (1 / ε)` for `ε ∈ (0, 1 / 2]`. -/
theorem cor2_tIPLAc_coordDissip_asymptotic_complexity {dθ dx : ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {L ℓ μ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_cd : HasCoordDissipativity μ U)
    {z₀ : ∀ N, Ω N → tState(dθ, dx, N)} {B : ∀ N, ℝ → Ω N → tState(dθ, dx, N)}
    (hz₀ : ∀ N, HasUniformParticleInitialMoment ℓ M₀ (P N) (z₀ N))
    (hz₀_meas : ∀ N, Measurable (z₀ N))
    (hB : ∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N))
    (hzB : ∀ N, IndepFun (z₀ N) (fun ω (t : ℝ) ↦ B N t ω) (P N)) :
    ∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        lam ∈ Ioo 0 (1 / (4 * μ)) ∧
        c_N * ε ^ (-2 : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * ε ^ (-2 : ℝ) ∧
        c_lam * ε ^ (2 : ℝ) ≤ lam ∧ lam ≤ C_lam * ε ^ (2 : ℝ) ∧
        (n : ℝ) ≤ C_n * ε ^ (-2 : ℝ) * Real.log (1 / ε) ∧
        TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (z₀ N ω)) n)) ≤ ENNReal.ofReal ε ∧
        Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
          (tIplaUnrescale N (z₀ N ω)) n)‖ ^ 2 ∂(P N)) ≤ ε :=
  tIPLAc_asymptotic_core hU_lip hU_sc (by norm_num)
    (fun {_} lam _ {_} hN hlam hz hz_m hBN hzBN hε hN_bd hlam_bd hn ↦
      cor2_tIPLAc_coordDissip_general_complexity hU_lip hU_sc hU_cd hN hε hN_bd hz hz_m hBN
        hzBN hlam hlam_bd hn)
    hz₀ hz₀_meas hB hzB

/-- **Corollary 2 (`tIPLAc`, coupled `A3-ii`, asymptotic complexity)**: `N = Θ(ε ^ (-2))`,
`lam = Θ(ε ^ 2)`, and `n ≤ C_n * ε ^ (-2) * log (1 / ε)` for `ε ∈ (0, 1 / 2]`. -/
theorem cor2_tIPLAc_coupledCoordDissip_asymptotic_complexity {d : ℕ} {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {L ℓ μ ρ M₀ : ℝ} {U : tPair(d, d) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_ccd : HasCoupledCoordDissipativity μ ρ U)
    {z₀ : ∀ N, Ω N → tState(d, d, N)} {B : ∀ N, ℝ → Ω N → tState(d, d, N)}
    (hz₀ : ∀ N, HasUniformParticleInitialMoment ℓ M₀ (P N) (z₀ N))
    (hz₀_meas : ∀ N, Measurable (z₀ N))
    (hB : ∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N))
    (hzB : ∀ N, IndepFun (z₀ N) (fun ω (t : ℝ) ↦ B N t ω) (P N)) :
    ∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ ε ∈ Ioc (0 : ℝ) (1 / 2), ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
        lam ∈ Ioo 0 (1 / (8 * μ)) ∧
        c_N * ε ^ (-2 : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * ε ^ (-2 : ℝ) ∧
        c_lam * ε ^ (2 : ℝ) ≤ lam ∧ lam ≤ C_lam * ε ^ (2 : ℝ) ∧
        (n : ℝ) ≤ C_n * ε ^ (-2 : ℝ) * Real.log (1 / ε) ∧
        TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          ((P N).map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (z₀ N ω)) n)) ≤ ENNReal.ofReal ε ∧
        Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
          (tIplaUnrescale N (z₀ N ω)) n)‖ ^ 2 ∂(P N)) ≤ ε :=
  tIPLAc_asymptotic_core hU_lip hU_sc (by norm_num)
    (fun {_} lam _ {_} hN hlam hz hz_m hBN hzBN hε hN_bd hlam_bd hn ↦
      cor2_tIPLAc_coupledCoordDissip_general_complexity hU_lip hU_sc hU_ccd hN hε hN_bd hz hz_m
        hBN hzBN hlam hlam_bd hn)
    hz₀ hz₀_meas hB hzB

private def tIPLAcDimCN (μ ε : ℝ) : ℝ := 9 / (μ * ε ^ 2)

private def tIPLAcDimCLam (k_lam L ℓ μ M₀ b₀ ε : ℝ) : ℝ :=
  min (1 / (2 * k_lam * μ)) (ε ^ 2 / (9 * (tIplaCDiscretizationConst M₀ μ b₀ ℓ L) ^ 2))

private def tIPLAcDimCNIter (k_lam L ℓ μ M₀ b₀ ε : ℝ) : ℝ :=
  let c_lam := tIPLAcDimCLam k_lam L ℓ μ M₀ b₀ ε
  let K_R := Real.sqrt (1 + M₀) + Real.sqrt (2 * b₀ / μ)
  let C_log := max 1 (3 * (K_R + ε / 3 + 1 / Real.sqrt μ) / ε)
  (1 / (μ * c_lam)) * (Real.log C_log / Real.log 2 + 1) + (Real.log 2)⁻¹

private lemma tIPLAc_dimension_consts_pos {k_lam L ℓ μ M₀ b₀ ε : ℝ} (hk : 0 < k_lam)
    (hμ : 0 < μ) (hM₀ : 0 ≤ M₀) (hb₀ : 0 ≤ b₀) (hε : 0 < ε) :
    0 < tIPLAcDimCN μ ε ∧ tIPLAcDimCN μ ε ≤ tIPLAcDimCN μ ε + 1 ∧
      0 < tIPLAcDimCLam k_lam L ℓ μ M₀ b₀ ε ∧ 0 < tIPLAcDimCNIter k_lam L ℓ μ M₀ b₀ ε := by
  have hCmax := tIplaCDiscretizationConst_pos (M₀ := M₀) (ℓ := ℓ) (L := L) hμ hb₀ hM₀
  have hcN : 0 < tIPLAcDimCN μ ε := by dsimp [tIPLAcDimCN]; positivity
  have hClam : 0 < tIPLAcDimCLam k_lam L ℓ μ M₀ b₀ ε := by
    dsimp [tIPLAcDimCLam]; exact lt_min (by positivity) (by positivity)
  have hClog : 1 ≤ max 1 (3 * (Real.sqrt (1 + M₀) + Real.sqrt (2 * b₀ / μ) +
      ε / 3 + 1 / Real.sqrt μ) / ε) := le_max_left _ _
  have hCn : 0 < tIPLAcDimCNIter k_lam L ℓ μ M₀ b₀ ε := by
    dsimp [tIPLAcDimCNIter]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by positivity) (add_nonneg
        (div_nonneg (Real.log_nonneg hClog) (Real.log_pos one_lt_two).le) zero_le_one))
      (inv_pos.mpr (Real.log_pos one_lt_two))
  exact ⟨hcN, by linarith, hClam, hCn⟩

private lemma tIPLAc_dimension_step {k_lam L ℓ μ M₀ b₀ ε : ℝ} (hk : 0 < k_lam) (hL : 0 < L)
    (hℓ : 0 < ℓ) (hμ : 0 < μ) (hM₀ : 0 ≤ M₀) (hb₀ : 0 ≤ b₀) (hε : 0 < ε)
    {dθ dx : ℕ} (hdθ : 0 < dθ) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {U : tPair(dθ, dx) → ℝ}
    (hU_sc : HasStrongConvexGrad μ U) (hbU : tIplaDissipConst μ U ≤ b₀)
    {z₀ : ∀ N, Ω N → tState(dθ, dx, N)} {B : ∀ N, ℝ → Ω N → tState(dθ, dx, N)}
    (hz₀ : ∀ N, HasUniformParticleInitialMoment ℓ M₀ (P N) (z₀ N))
    (hB : ∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N)) :
    ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
      lam ∈ Ioo 0 (1 / (k_lam * μ)) ∧
      tIPLAcDimCN μ ε * (dθ : ℝ) ≤ (N : ℝ) ∧
      (N : ℝ) ≤ (tIPLAcDimCN μ ε + 1) * (dθ : ℝ) ∧
      tIPLAcDimCLam k_lam L ℓ μ M₀ b₀ ε * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (-(2 * ℓ + 2)) ≤ lam ∧
      lam ≤ tIPLAcDimCLam k_lam L ℓ μ M₀ b₀ ε * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (-(2 * ℓ + 2)) ∧
      (n : ℝ) ≤ tIPLAcDimCNIter k_lam L ℓ μ M₀ b₀ ε *
        (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) * Real.log (2 + Real.sqrt (dx : ℝ)) ∧
      9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ) ∧
      lam ≤ ε ^ 2 / (9 * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
        (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2)) ∧
      (1 / (μ * lam)) *
        Real.log (3 * (Real.sqrt (∫ ω, ‖z₀ N ω - rescaledJointMinimizer N U‖ ^ 2 ∂(P N)) +
          Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) ≤ (n : ℝ) := by
  let c_N := tIPLAcDimCN μ ε
  let C_N := c_N + 1
  let C_lam := tIPLAcDimCLam k_lam L ℓ μ M₀ b₀ ε
  let Cmax := tIplaCDiscretizationConst M₀ μ b₀ ℓ L
  obtain ⟨hcN, _, hClam, _⟩ := tIPLAc_dimension_consts_pos (L := L) (ℓ := ℓ) hk hμ hM₀ hb₀ hε
  have hCmax : 0 < Cmax := tIplaCDiscretizationConst_pos hμ hb₀ hM₀
  have hdθ1 : (1 : ℝ) ≤ (dθ : ℝ) := Nat.one_le_cast.mpr hdθ
  let N : ℕ := Nat.ceil (c_N * (dθ : ℝ))
  have hcN_le : c_N * (dθ : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_bd : 9 * (dθ : ℝ) / (μ * ε ^ 2) ≤ (N : ℝ) :=
    hcN_le.trans_eq' (by dsimp [c_N, tIPLAcDimCN]; ring)
  have hN : 0 < N := by
    rw [← Nat.cast_pos (α := ℝ)]
    exact lt_of_lt_of_le (mul_pos hcN (by linarith)) hcN_le
  have hCN_le : (N : ℝ) ≤ C_N * (dθ : ℝ) := by
    have hceil : (N : ℝ) ≤ c_N * (dθ : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    dsimp [C_N]; linarith
  let Wdim : ℝ := (1 + (dθ : ℝ) + (dx : ℝ)) ^ (-(2 * ℓ + 2))
  have hdim1 : 1 ≤ 1 + (dθ : ℝ) + (dx : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) dx]
  have hWdim_pos : 0 < Wdim := by dsimp [Wdim]; positivity
  have hWdim_le1 : Wdim ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hdim1 (by linarith)
  let lam : ℝ := C_lam * Wdim
  have hlam_pos : 0 < lam := mul_pos hClam hWdim_pos
  have hlam_lt : lam < 1 / (k_lam * μ) := by
    have h1 : lam ≤ 1 / (2 * k_lam * μ) := by
      calc lam = C_lam * Wdim := rfl
        _ ≤ (1 / (2 * k_lam * μ)) * 1 :=
            mul_le_mul (min_le_left _ _) hWdim_le1 hWdim_pos.le (by positivity)
        _ = 1 / (2 * k_lam * μ) := mul_one _
    have h2 : 1 / (2 * k_lam * μ) < 1 / (k_lam * μ) :=
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith [mul_pos hk hμ])
    exact h1.trans_lt h2
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  let C₀ : ℝ := tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L
  have hC₀_pos : 0 < C₀ := tIplaCDiscretizationConst_pos hμ hb_nn hM₀
  have hC₀_le : C₀ ≤ Cmax := tIplaCDiscretizationConst_mono_b hμ hb_nn hbU hℓ.le hL.le hM₀
  have hWdim_inv : Wdim = ((1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2))⁻¹ := by
    dsimp [Wdim]; rw [Real.rpow_neg (by positivity)]
  have hlam_bd : lam ≤ ε ^ 2 / (9 * C₀ ^ 2 * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2)) := by
    have hmul : lam ≤ (ε ^ 2 / (9 * Cmax ^ 2)) * Wdim :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hWdim_pos.le
    have heq : (ε ^ 2 / (9 * Cmax ^ 2)) * Wdim =
        ε ^ 2 / (9 * Cmax ^ 2 * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2)) := by
      rw [hWdim_inv]; ring
    rw [heq] at hmul
    exact hmul.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr))
  have : IsProbabilityMeasure (P N) := (hB N).isProbabilityMeasure
  let K_R : ℝ := Real.sqrt (1 + M₀) + Real.sqrt (2 * b₀ / μ)
  let C_log : ℝ := max 1 (3 * (K_R + ε / 3 + 1 / Real.sqrt μ) / ε)
  let K_log : ℝ := Real.log C_log / Real.log 2 + 1
  have hKlog0 : 0 ≤ K_log := add_nonneg
    (div_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_pos one_lt_two).le) zero_le_one
  let C_A : ℝ := 1 / (μ * C_lam)
  have hCA : 0 ≤ C_A := by positivity
  let R₀ : ℝ := Real.sqrt (∫ ω, ‖z₀ N ω - rescaledJointMinimizer N U‖ ^ 2 ∂(P N))
  let X : ℝ := (1 / (μ * lam)) *
    Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε)
  let n : ℕ := Nat.ceil X
  have hn_ge : X ≤ (n : ℝ) := Nat.le_ceil X
  have hR₀_le_jm : R₀ ≤ Real.sqrt (1 + M₀) + ‖jointMinimizer U‖ :=
    r0_le_of_finiteInitialMoment U hN hℓ ((hz₀ N).hasFiniteInitialMoment hN (by linarith))
      ((hz₀ N).integral_rpow_le hN (by linarith))
  have hjm_le : ‖jointMinimizer U‖ ≤ Real.sqrt (2 * b₀ / μ) :=
    (norm_jointMinimizer_le_of_hasStrongConvexGrad hU_sc).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hμ.le))
  have hR₀_KR : R₀ ≤ K_R := hR₀_le_jm.trans (add_le_add le_rfl hjm_le)
  have hlog_bd := log_three_add_sqrt_le dx (Real.sqrt_nonneg _) hR₀_KR hμ hε
  have hWdim_inv' : (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) = Wdim⁻¹ := by
    dsimp [Wdim]; rw [Real.rpow_neg (by positivity), inv_inv]
  have hrate_eq : 1 / (μ * lam) = C_A * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) := by
    dsimp [C_A, lam]; rw [hWdim_inv']; ring
  have hDpoly1 : 1 ≤ (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) :=
    Real.one_le_rpow hdim1 (by linarith)
  have hlog_nn : 0 ≤ Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) := by
    refine Real.log_nonneg ((one_le_div hε).mpr ?_)
    have hsq : ε / 3 ≤ Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9) :=
      Real.le_sqrt_of_sq_le
        (by rw [div_pow]; linarith [show (0 : ℝ) ≤ (dx : ℝ) / μ by positivity])
    linarith [Real.sqrt_nonneg (∫ ω, ‖z₀ N ω - rescaledJointMinimizer N U‖ ^ 2 ∂(P N))]
  have hX_bd : X ≤ C_A * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) *
      (K_log * Real.log (2 + Real.sqrt (dx : ℝ))) := by
    calc X = C_A * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) *
          Real.log (3 * (R₀ + Real.sqrt ((dx : ℝ) / μ + ε ^ 2 / 9)) / ε) := by
          dsimp [X]; rw [hrate_eq]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog_bd (by positivity)
  have h2 : 2 ≤ 2 + Real.sqrt (dx : ℝ) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hn_dim : (n : ℝ) ≤ tIPLAcDimCNIter k_lam L ℓ μ M₀ b₀ ε *
      (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) * Real.log (2 + Real.sqrt (dx : ℝ)) :=
    (nat_ceil_dim_asymptotic hCA hKlog0 hDpoly1 h2 hX_bd).trans_eq rfl
  exact ⟨N, hN, lam, n, ⟨hlam_pos, hlam_lt⟩, hcN_le, hCN_le, le_rfl, le_rfl, hn_dim,
    hN_bd, hlam_bd, hn_ge⟩

/-- **Corollary 2 (`tIPLAc`, decoupled `A3-i`, `(dθ, dx)`-uniform dimensional complexity,
repaired)**: for fixed `(L, ℓ, μ, M₀, b₀, ε)` with `0 < L, 0 < ℓ, 0 < μ, 0 ≤ M₀, 0 ≤ b₀, 0 < ε`,
there exist dimension-independent constants `c_N, C_N, c_lam, C_lam, C_n > 0` such that for
EVERY `dθ > 0`, `dx : ℕ`, potential `U` with `A1(L, ℓ)`, `A2(μ)`, `A3-i(μ)`, and
`tIplaDissipConst μ U ≤ b₀`, and initial family with `HasUniformParticleInitialMoment ℓ M₀`,
one achieves `W₂ ≤ ε` and `L² ≤ ε` with `N = Θ(dθ)`, `lam = Θ((1 + dθ + dx)^(-(2ℓ+2)))`,
and `n ≤ C_n * (1 + dθ + dx)^(2ℓ+2) * log(2 + √dx)`. -/
theorem cor2_tIPLAc_coordDissip_dimension_complexity {L ℓ μ M₀ b₀ ε : ℝ}
    (hL : 0 < L) (hℓ : 0 < ℓ) (hμ : 0 < μ) (hM₀ : 0 ≤ M₀) (hb₀ : 0 ≤ b₀) (hε : 0 < ε) :
    ∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ {dθ dx : ℕ}, 0 < dθ → ∀ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
        {P : ∀ N, Measure (Ω N)} {U : tPair(dθ, dx) → ℝ},
        HasPolyLipGrad L ℓ U → HasStrongConvexGrad μ U → HasCoordDissipativity μ U →
        tIplaDissipConst μ U ≤ b₀ →
        ∀ {z₀ : ∀ N, Ω N → tState(dθ, dx, N)} {B : ∀ N, ℝ → Ω N → tState(dθ, dx, N)},
        (∀ N, HasUniformParticleInitialMoment ℓ M₀ (P N) (z₀ N)) →
        (∀ N, Measurable (z₀ N)) →
        (∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N)) →
        (∀ N, IndepFun (z₀ N) (fun ω (t : ℝ) ↦ B N t ω) (P N)) →
        ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
          lam ∈ Ioo 0 (1 / (4 * μ)) ∧
          c_N * (dθ : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * (dθ : ℝ) ∧
          c_lam * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (-(2 * ℓ + 2)) ≤ lam ∧
          lam ≤ C_lam * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (-(2 * ℓ + 2)) ∧
          (n : ℝ) ≤ C_n * (1 + (dθ : ℝ) + (dx : ℝ)) ^ (2 * ℓ + 2) *
            Real.log (2 + Real.sqrt (dx : ℝ)) ∧
          TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
            ((P N).map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
              (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
              (tIplaUnrescale N (z₀ N ω)) n)) ≤ ENNReal.ofReal ε ∧
          Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (z₀ N ω)) n)‖ ^ 2 ∂(P N)) ≤ ε := by
  obtain ⟨hcN, hCN, hClam, hCn⟩ :=
    tIPLAc_dimension_consts_pos (k_lam := 4) (L := L) (ℓ := ℓ) (by norm_num) hμ hM₀ hb₀ hε
  refine ⟨tIPLAcDimCN μ ε, tIPLAcDimCN μ ε + 1, tIPLAcDimCLam 4 L ℓ μ M₀ b₀ ε,
    tIPLAcDimCLam 4 L ℓ μ M₀ b₀ ε, tIPLAcDimCNIter 4 L ℓ μ M₀ b₀ ε,
    hcN, hCN, hClam, le_rfl, hCn,
    fun {dθ dx} hdθ {Ω} _ {P U} hU_lip hU_sc hU_cd hbU {z₀ B} hz₀ hz₀_meas hB hzB ↦ ?_⟩
  obtain ⟨N, hN, lam, n, hlam, hcN_le, hCN_le, hlam_ge, hlam_le, hn_dim, hN_bd, hlam_bd, hn_ge⟩ :=
    tIPLAc_dimension_step (k_lam := 4) (by norm_num) hL hℓ hμ hM₀ hb₀ hε hdθ hU_sc hbU hz₀ hB
  have hcor := cor2_tIPLAc_coordDissip_general_complexity hU_lip hU_sc hU_cd hN hε hN_bd
    (hz₀ N) (hz₀_meas N) (hB N) (hzB N) hlam hlam_bd hn_ge
  exact ⟨N, hN, lam, n, hlam, hcN_le, hCN_le, hlam_ge, hlam_le, hn_dim, hcor.1, hcor.2⟩

/-- **Corollary 2 (`tIPLAc`, coupled `A3-ii`, `d`-uniform dimensional complexity, repaired)**:
for fixed `(L, ℓ, μ, M₀, b₀, ε)` with `0 < L, 0 < ℓ, 0 < μ, 0 ≤ M₀, 0 ≤ b₀, 0 < ε`, there exist
dimension- and `ρ`-independent constants `c_N, C_N, c_lam, C_lam, C_n > 0` such that for EVERY
`d > 0`, potential `U` on `tPair(d, d)` with `A1(L, ℓ)`, `A2(μ)`, `A3-ii(μ, ρ)`, and
`tIplaDissipConst μ U ≤ b₀`, and initial family with `HasUniformParticleInitialMoment ℓ M₀`, one
achieves `W₂ ≤ ε` and `L² ≤ ε` with `N = Θ(d)`, `lam = Θ((1 + d + d)^(-(2ℓ+2)))`, and
`n ≤ C_n * (1 + d + d)^(2ℓ+2) * log(2 + √d)`. -/
theorem cor2_tIPLAc_coupledCoordDissip_dimension_complexity {L ℓ μ M₀ b₀ ε : ℝ}
    (hL : 0 < L) (hℓ : 0 < ℓ) (hμ : 0 < μ) (hM₀ : 0 ≤ M₀) (hb₀ : 0 ≤ b₀) (hε : 0 < ε) :
    ∃ c_N C_N c_lam C_lam C_n : ℝ,
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_lam ∧ c_lam ≤ C_lam ∧ 0 < C_n ∧
      ∀ {d : ℕ}, 0 < d → ∀ {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
        {P : ∀ N, Measure (Ω N)} {ρ : ℝ} {U : tPair(d, d) → ℝ},
        HasPolyLipGrad L ℓ U → HasStrongConvexGrad μ U →
        HasCoupledCoordDissipativity μ ρ U → tIplaDissipConst μ U ≤ b₀ →
        ∀ {z₀ : ∀ N, Ω N → tState(d, d, N)} {B : ∀ N, ℝ → Ω N → tState(d, d, N)},
        (∀ N, HasUniformParticleInitialMoment ℓ M₀ (P N) (z₀ N)) →
        (∀ N, Measurable (z₀ N)) →
        (∀ N, IsStandardBrownianVec (tIplaVecToFinBM (B N)) (P N)) →
        (∀ N, IndepFun (z₀ N) (fun ω (t : ℝ) ↦ B N t ω) (P N)) →
        ∃ (N : ℕ), 0 < N ∧ ∃ (lam : ℝ) (n : ℕ),
          lam ∈ Ioo 0 (1 / (8 * μ)) ∧
          c_N * (d : ℝ) ≤ (N : ℝ) ∧ (N : ℝ) ≤ C_N * (d : ℝ) ∧
          c_lam * (1 + (d : ℝ) + (d : ℝ)) ^ (-(2 * ℓ + 2)) ≤ lam ∧
          lam ≤ C_lam * (1 + (d : ℝ) + (d : ℝ)) ^ (-(2 * ℓ + 2)) ∧
          (n : ℝ) ≤ C_n * (1 + (d : ℝ) + (d : ℝ)) ^ (2 * ℓ + 2) *
            Real.log (2 + Real.sqrt (d : ℝ)) ∧
          TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
            ((P N).map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
              (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
              (tIplaUnrescale N (z₀ N ω)) n)) ≤ ENNReal.ofReal ε ∧
          Real.sqrt (∫ ω, ‖marginalMaximizer U - tIplaStateTheta (tIplaCIter μ lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam (B N)) k ω)
            (tIplaUnrescale N (z₀ N ω)) n)‖ ^ 2 ∂(P N)) ≤ ε := by
  obtain ⟨hcN, hCN, hClam, hCn⟩ :=
    tIPLAc_dimension_consts_pos (k_lam := 8) (L := L) (ℓ := ℓ) (by norm_num) hμ hM₀ hb₀ hε
  refine ⟨tIPLAcDimCN μ ε, tIPLAcDimCN μ ε + 1, tIPLAcDimCLam 8 L ℓ μ M₀ b₀ ε,
    tIPLAcDimCLam 8 L ℓ μ M₀ b₀ ε, tIPLAcDimCNIter 8 L ℓ μ M₀ b₀ ε,
    hcN, hCN, hClam, le_rfl, hCn,
    fun {d} hd {Ω} _ {P ρ U} hU_lip hU_sc hU_ccd hbU {z₀ B} hz₀ hz₀_meas hB hzB ↦ ?_⟩
  obtain ⟨N, hN, lam, n, hlam, hcN_le, hCN_le, hlam_ge, hlam_le, hn_dim, hN_bd, hlam_bd, hn_ge⟩ :=
    tIPLAc_dimension_step (k_lam := 8) (by norm_num) hL hℓ hμ hM₀ hb₀ hε hd hU_sc hbU hz₀ hB
  have hcor := cor2_tIPLAc_coupledCoordDissip_general_complexity hU_lip hU_sc hU_ccd hN hε hN_bd
    (hz₀ N) (hz₀_meas N) (hB N) (hzB N) hlam hlam_bd hn_ge
  exact ⟨N, hN, lam, n, hlam, hcN_le, hCN_le, hlam_ge, hlam_le, hn_dim, hcor.1, hcor.2⟩

/-- **Erratum 6 counterexample (`Corollary 2`)**: on `dθ = 1, dx = 1, N = 5` (so
`9 dθ / (μ ε^2) = 9/2 ≤ N` for `μ = 2, ε = 1`) with `higherOrderToyPot 1` and deterministic
initialization `θ₀ = 4, x₀ = 0`, all standing assumptions (`A1, A2, A3-i`, uniform per-particle
moments) hold, yet for EVERY `lam_max > 0` and EVERY fixed iteration threshold `n₀ : ℕ`, there
exists `lam ∈ (0, lam_max)` for which `W₂(δ_{θ*}, Law(θ_{n₀}^{λ,c})) > 1`. This refutes
evaluating Corollary 2's fixed-in-`λ` iteration bound under arbitrarily small `λ ≤ min{λ₀, ...}`. -/
theorem erratum6_cor2_arbitrary_small_lam_false :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ → Ω → tState(1, 1, 5)) (z₀ : Ω → tState(1, 1, 5)),
      IsStandardBrownianVec (tIplaVecToFinBM B) P ∧
      HasPolyLipGrad 48 2 (higherOrderToyPot (dθ := 1) (dx := 1) 1) ∧
      HasStrongConvexGrad 2 (higherOrderToyPot (dθ := 1) (dx := 1) 1) ∧
      HasCoordDissipativity 2 (higherOrderToyPot (dθ := 1) (dx := 1) 1) ∧
      HasUniformParticleInitialMoment 2 ((4 : ℝ) ^ 12) P z₀ ∧
      IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P ∧
      9 * (1 : ℝ) / (2 * (1 : ℝ) ^ 2) ≤ (5 : ℝ) ∧
      ∀ (lam_max : ℝ), 0 < lam_max → ∀ (n₀ : ℕ), ∃ lam ∈ Ioo 0 lam_max,
        ENNReal.ofReal 1 < TauCeti.wassersteinEDist 2
          (Measure.dirac (marginalMaximizer (higherOrderToyPot (dθ := 1) (dx := 1) 1)))
          (P.map fun ω ↦ tIplaStateTheta (tIplaCIter 2 lam 5
            (higherOrderToyPot (dθ := 1) (dx := 1) 1)
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
            (tIplaUnrescale 5 (z₀ ω)) n₀)) := by
  obtain ⟨Ω, hΩ, P, W, hW⟩ := exists_isStandardBrownianVec (1 + 5 * 1)
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B := tIplaFinToVecBM (dθ := 1) (dx := 1) (N := 5) W
  have hB : IsStandardBrownianVec (tIplaVecToFinBM B) P := by
    have heq : tIplaVecToFinBM B = W := funext fun t ↦ funext fun ω ↦
      tIplaVecToFinBM_tIplaFinToVecBM W t ω
    exact heq ▸ hW
  let U := higherOrderToyPot (dθ := 1) (dx := 1) 1
  have hU_lip : HasPolyLipGrad 48 2 U := by
    have h := hasPolyLipGrad_higherOrderToyPot (dθ := 1) (dx := 1) (m := 1) le_rfl
    refine ⟨h.1, by norm_num, by norm_num, fun v v' ↦ ?_⟩
    have hv := h.2.2.2 v v'
    rw [show (3 * ((1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * 1) : ℝ) = 48 by norm_num,
      show (4 * ((1 : ℕ) : ℝ) - 2 : ℝ) = 2 by norm_num] at hv
    exact hv
  have hU_sc := hasStrongConvexGrad_higherOrderToyPot (dθ := 1) (dx := 1) 1
  have hU_cd := hasCoordDissipativity_two_higherOrderToyPot (dθ := 1) (dx := 1) 1
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (4 : ℝ)
  let s₀ : tState(1, 1, 5) := tIplaState θ₀ 0
  let zN : tState(1, 1, 5) := tIplaRescale 5 s₀
  let z₀ : Ω → tState(1, 1, 5) := fun _ ↦ zN
  have hz₀_un : ∀ ω, tIplaUnrescale 5 (z₀ ω) = s₀ := fun _ ↦
    tIplaUnrescale_tIplaRescale (by norm_num) s₀
  have hθ₀_norm : ‖θ₀‖ = 4 := by
    have hsq : ‖θ₀‖ ^ 2 = 16 := by simp [θ₀, EuclideanSpace.real_norm_sq_eq]; norm_num
    nlinarith [norm_nonneg θ₀]
  have hs₀_pair (i : Fin 5) : ‖tIplaStatePair s₀ i‖ = 4 := by
    have hsq : ‖tIplaStatePair s₀ i‖ ^ 2 = 16 := by
      rw [tIplaStatePair_def, norm_sq_tIplaPair]; simp [s₀, θ₀, EuclideanSpace.real_norm_sq_eq]
      norm_num
    nlinarith [norm_nonneg (tIplaStatePair s₀ i)]
  have hz₀_unif : HasUniformParticleInitialMoment 2 ((4 : ℝ) ^ 12) P z₀ := by
    refine ⟨aestronglyMeasurable_const, by positivity, fun i ↦ ?_⟩
    have hpt : ∀ ω, ‖tIplaStatePair (tIplaUnrescale 5 (z₀ ω)) i‖ ^ (4 * ((2 : ℝ) + 1)) =
        (4 : ℝ) ^ 12 := fun ω ↦ by
      rw [hz₀_un ω, hs₀_pair i, show (4 * ((2 : ℝ) + 1) : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    simp_rw [hpt]
    exact ⟨integrable_const _, by simp [probReal_univ]⟩
  refine ⟨Ω, hΩ, P, B, z₀, hB, hU_lip, hU_sc, hU_cd, hz₀_unif, indepFun_const_left zN _,
    by norm_num, fun lam_max hlam_max n₀ ↦ ?_⟩
  let M_part : ℝ := (1 + (4 : ℝ) ^ 12 + (16 / 2) * (tIplaDissipConst 2 U + 1)) * (1 + 1 + 1)
  have hM_part : 0 < M_part := by
    have : 0 ≤ tIplaDissipConst 2 U := by rw [tIplaDissipConst_def]; positivity
    dsimp [M_part]; positivity
  let C_step : ℝ := 16 * M_part + 9
  have hC_step : 0 < C_step := by positivity
  let lam : ℝ := min (lam_max / 2) (min (1 / 16) (1 / (((n₀ : ℝ) + 1) ^ 2 * C_step + 1)))
  have hlam_pos : 0 < lam := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hlam_lt : lam < lam_max := (min_le_left _ _).trans_lt (by linarith)
  have hlam_16 : lam ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hlam_small : lam < 1 / (4 * (2 : ℝ)) := by linarith
  have hlam_n0 : (n₀ : ℝ) * Real.sqrt (C_step * lam) ≤ 1 := by
    have hle : lam ≤ 1 / (((n₀ : ℝ) + 1) ^ 2 * C_step + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hsq : ((n₀ : ℝ) * Real.sqrt (C_step * lam)) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : C_step * lam ≤ 1 / ((n₀ : ℝ) + 1) ^ 2 := by
        have hlt : lam ≤ 1 / (((n₀ : ℝ) + 1) ^ 2 * C_step) := hle.trans
          (one_div_le_one_div_of_le (by positivity) (by linarith))
        have := mul_le_mul_of_nonneg_left hlt hC_step.le
        exact this.trans_eq (by field_simp [hC_step.ne'])
      calc (n₀ : ℝ) ^ 2 * (C_step * lam)
          ≤ (n₀ : ℝ) ^ 2 * (1 / ((n₀ : ℝ) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) n₀]
    exact (sq_le_sq₀ (by positivity) zero_le_one).mp (hsq.trans_eq (by norm_num : (1 : ℝ) = 1 ^ 2))
  refine ⟨lam, ⟨hlam_pos, hlam_lt⟩, ?_⟩
  let θ_seq : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ω ↦
    tIplaStateTheta (tIplaCIter 2 lam 5 U
      (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale 5 (z₀ ω)) k)
  have hW_sc := isStandardBrownianVec_tIplaScaledBM hlam_pos hB
  have hθ_meas : ∀ k, Measurable (θ_seq k) := fun k ↦
    measurable_tIplaStateTheta.comp (measurable_tIplaCIter 2 lam 5 U
      (measurable_tIplaBMIncrement hW_sc) ((tIplaUnrescale 5).continuous.measurable.comp
      measurable_const) k)
  have hθ_step : ∀ k, MemLp (fun ω ↦ θ_seq k ω - θ₀) 2 P ∧
      Real.sqrt (∫ ω, ‖θ_seq k ω - θ₀‖ ^ 2 ∂P) ≤ (k : ℝ) * Real.sqrt (C_step * lam) := by
    intro k; induction k with
    | zero =>
      have h0 : ∀ ω, θ_seq 0 ω - θ₀ = 0 := fun ω ↦ by simp [θ_seq, hz₀_un ω, s₀]
      refine ⟨(MemLp.zero : MemLp (0 : Ω → EuclideanSpace ℝ (Fin 1)) 2 P).ae_eq
        (.of_forall fun ω ↦ (h0 ω).symm), ?_⟩
      simp_rw [h0]; simp
    | succ k ih =>
      obtain ⟨ih_mem, ih_le⟩ := ih
      let V : Fin 5 → Ω → tPair(1, 1) := fun i ω ↦ tIplaStatePair (tIplaCIter 2 lam 5 U
        (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω) (tIplaUnrescale 5 (z₀ ω)) k) i
      have hmom_raw : ∀ i : Fin 5, MemLp (V i) 2 P ∧
          ∫ ω, ‖V i ω‖ ^ 2 ∂P ≤ M_part := fun i ↦ by
        have hm := lemma5_tIPLAc_coordDissip_sq_moment hU_cd (by norm_num) hlam_pos.le hlam_small
          (by norm_num) hz₀_unif hB (indepFun_const_left zN _) k i
        refine ⟨hm.1, hm.2.trans_eq ?_⟩
        dsimp [M_part, U]; norm_num
      let inc : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦
        tIplaStateTheta (tIplaBMIncrement (tIplaScaledBM lam B) k ω)
      have hinc_mem : MemLp inc 2 P :=
        (memLp_tIplaBMIncrement hW_sc k 2 (by simp)).continuousLinearMap_comp
          (tIplaStateThetaCLM 1 1 5)
      have hinc_sq : ∫ ω, ‖inc ω‖ ^ 2 ∂P = 1 := by
        simpa [inc] using integral_norm_sq_tIplaStateTheta_tIplaBMIncrement hW_sc k
      let diff : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ θ_seq (k + 1) ω - θ_seq k ω
      have hdiff_eq (ω : Ω) : diff ω =
          -(lam / 5) • ∑ i : Fin 5, tIplaPairTheta (tameCoordGrad 2 lam U (V i ω)) +
            Real.sqrt (2 * lam / 5) • inc ω := by
        dsimp only [diff, θ_seq, V, inc]
        rw [tIplaStateTheta_tIplaCIter_succ]
        norm_num
        abel
      have hdiff_mem : MemLp diff 2 P := by
        have hV0_mem : MemLp (fun ω ↦ tIplaPairTheta (V 0 ω)) 2 P :=
          (hmom_raw 0).1.continuousLinearMap_comp (tIplaPairThetaCLM 1 1)
        have hθk_mem : MemLp (θ_seq k) 2 P :=
          hV0_mem.ae_eq (.of_forall fun _ ↦ rfl)
        have hV1_mem : MemLp (fun ω ↦ tIplaPairTheta (tIplaStatePair (tIplaCIter 2 lam 5 U
            (fun m ↦ tIplaBMIncrement (tIplaScaledBM lam B) m ω)
            (tIplaUnrescale 5 (z₀ ω)) (k + 1)) 0)) 2 P :=
          ((lemma5_tIPLAc_coordDissip_sq_moment hU_cd (by norm_num) hlam_pos.le hlam_small
            (by norm_num) hz₀_unif hB (indepFun_const_left zN _) (k + 1) 0).1
            ).continuousLinearMap_comp (tIplaPairThetaCLM 1 1)
        have hθk1_mem : MemLp (θ_seq (k + 1)) 2 P :=
          hV1_mem.ae_eq (.of_forall fun _ ↦ rfl)
        exact hθk1_mem.sub hθk_mem
      have hdiff_int : Integrable (fun ω ↦ ‖diff ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hdiff_mem.aestronglyMeasurable).mp hdiff_mem
      have hV_int : ∀ i : Fin 5, Integrable (fun ω ↦ ‖V i ω‖ ^ 2) P := fun i ↦
        (memLp_two_iff_integrable_sq_norm (hmom_raw i).1.aestronglyMeasurable).mp (hmom_raw i).1
      have hinc_int : Integrable (fun ω ↦ ‖inc ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hinc_mem.aestronglyMeasurable).mp hinc_mem
      have hdiff_pt (ω : Ω) : ‖diff ω‖ ^ 2 ≤
          (16 / 5 : ℝ) * lam ^ 2 * ∑ i : Fin 5, ‖V i ω‖ ^ 2 + 8 * lam +
            (4 / 5 : ℝ) * lam * ‖inc ω‖ ^ 2 := by
        let A := -(lam / 5) • ∑ i : Fin 5, tIplaPairTheta (tameCoordGrad 2 lam U (V i ω))
        let G := Real.sqrt (2 * lam / 5) • inc ω
        have h1 : ‖diff ω‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖G‖ ^ 2 := by
          rw [hdiff_eq ω]
          have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le A G) 2
          nlinarith [sq_nonneg (‖A‖ - ‖G‖)]
        have hA : 2 * ‖A‖ ^ 2 ≤
            (16 / 5 : ℝ) * lam ^ 2 * ∑ i : Fin 5, ‖V i ω‖ ^ 2 + 8 * lam := by
          rw [show ‖A‖ = (lam / 5) * ‖∑ i : Fin 5, tIplaPairTheta (tameCoordGrad 2 lam U (V i ω))‖
            from by dsimp [A]; rw [norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_nonneg (by positivity)]]
          have hsum_sq : ‖∑ i : Fin 5, tIplaPairTheta (tameCoordGrad 2 lam U (V i ω))‖ ^ 2 ≤
              5 * ∑ i : Fin 5, ‖tameCoordGrad 2 lam U (V i ω)‖ ^ 2 := by
            have hle1 : ‖∑ i : Fin 5, tIplaPairTheta (tameCoordGrad 2 lam U (V i ω))‖ ≤
                ∑ i : Fin 5, ‖tameCoordGrad 2 lam U (V i ω)‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
              rw [norm_sq_eq_tIplaPairTheta_add_tIplaPairX]
              exact le_add_of_nonneg_right (sq_nonneg _)
            have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 5)))
              (f := fun i ↦ ‖tameCoordGrad 2 lam U (V i ω)‖)
            simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hcs
            exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans hcs
          have htame : ∑ i : Fin 5, ‖tameCoordGrad 2 lam U (V i ω)‖ ^ 2 ≤
              8 * ∑ i : Fin 5, ‖V i ω‖ ^ 2 + 20 * lam⁻¹ := by
            have hb := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
              norm_sq_tameCoordGrad_le 2 hlam_pos U (V i ω)
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hb
            linarith
          have hlam_inv : lam ^ 2 * lam⁻¹ = lam := by field_simp [hlam_pos.ne']
          calc 2 * ((lam / 5) * ‖∑ i : Fin 5, _‖) ^ 2
              = (2 / 25 : ℝ) * lam ^ 2 * ‖∑ i : Fin 5, _‖ ^ 2 := by ring
            _ ≤ (2 / 25 : ℝ) * lam ^ 2 *
                  (5 * ∑ i : Fin 5, ‖tameCoordGrad 2 lam U (V i ω)‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hsum_sq (by positivity)
            _ ≤ (2 / 5 : ℝ) * lam ^ 2 * (8 * ∑ i : Fin 5, ‖V i ω‖ ^ 2 + 20 * lam⁻¹) := by
                have := mul_le_mul_of_nonneg_left htame (by positivity : 0 ≤ (2 / 5 : ℝ) * lam ^ 2)
                linarith
            _ = (16 / 5 : ℝ) * lam ^ 2 * ∑ i : Fin 5, ‖V i ω‖ ^ 2 +
                  8 * (lam ^ 2 * lam⁻¹) := by ring
            _ = _ := by rw [hlam_inv]
        have hG : 2 * ‖G‖ ^ 2 = (4 / 5 : ℝ) * lam * ‖inc ω‖ ^ 2 := by
          dsimp [G]; rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (by positivity)]; ring
        linarith
      have hdiff_le : Real.sqrt (∫ ω, ‖diff ω‖ ^ 2 ∂P) ≤ Real.sqrt (C_step * lam) := by
        refine Real.sqrt_le_sqrt ?_
        have hsum_V_int :
            Integrable (fun ω ↦ (16 / 5 : ℝ) * lam ^ 2 * ∑ i : Fin 5, ‖V i ω‖ ^ 2) P :=
          (integrable_finsetSum _ fun i _ ↦ hV_int i).const_mul _
        have hadd1 : Integrable (fun ω ↦
            (16 / 5 : ℝ) * lam ^ 2 * ∑ i : Fin 5, ‖V i ω‖ ^ 2 + 8 * lam) P :=
          hsum_V_int.add (integrable_const _)
        have hrhs_int : Integrable (fun ω ↦
            (16 / 5 : ℝ) * lam ^ 2 * ∑ i : Fin 5, ‖V i ω‖ ^ 2 + 8 * lam +
              (4 / 5 : ℝ) * lam * ‖inc ω‖ ^ 2) P :=
          hadd1.add (hinc_int.const_mul _)
        have hm := integral_mono hdiff_int hrhs_int hdiff_pt
        have heq_int : ∫ ω, (16 / 5 : ℝ) * lam ^ 2 * ∑ i : Fin 5, ‖V i ω‖ ^ 2 + 8 * lam +
            (4 / 5 : ℝ) * lam * ‖inc ω‖ ^ 2 ∂P =
            (16 / 5 : ℝ) * lam ^ 2 * ∑ i : Fin 5, ∫ ω, ‖V i ω‖ ^ 2 ∂P +
              8 * lam + (4 / 5 : ℝ) * lam := by
          rw [integral_add hadd1 (hinc_int.const_mul _),
            integral_add hsum_V_int (integrable_const _),
            integral_const_mul, integral_finsetSum _ fun i _ ↦ hV_int i,
            integral_const, smul_eq_mul, probReal_univ, one_mul, integral_const_mul, hinc_sq,
            mul_one]
        rw [heq_int] at hm
        have hsum_V : ∑ i : Fin 5, ∫ ω, ‖V i ω‖ ^ 2 ∂P ≤ 5 * M_part :=
          (Finset.sum_le_sum fun i _ ↦ (hmom_raw i).2).trans_eq (by simp)
        have hlamsq : lam ^ 2 ≤ lam := by nlinarith [hlam_16, hlam_pos]
        have hM_mul : (16 / 5 : ℝ) * lam ^ 2 * ∑ i : Fin 5, ∫ ω, ‖V i ω‖ ^ 2 ∂P ≤
            16 * M_part * lam :=
          (mul_le_mul_of_nonneg_left hsum_V (by positivity)).trans (by
            nlinarith [show 0 ≤ M_part by positivity])
        dsimp [C_step]; linarith
      have hsum_eq (ω : Ω) : θ_seq (k + 1) ω - θ₀ = (θ_seq k ω - θ₀) + diff ω := by
        dsimp only [diff]; abel
      have htot_mem : MemLp (fun ω ↦ θ_seq (k + 1) ω - θ₀) 2 P :=
        (ih_mem.add hdiff_mem).ae_eq (.of_forall fun ω ↦ (hsum_eq ω).symm)
      have htot_int : Integrable (fun ω ↦ ‖(θ_seq k ω - θ₀) + diff ω‖ ^ 2) P := by
        simp_rw [← hsum_eq]
        exact (memLp_two_iff_integrable_sq_norm htot_mem.aestronglyMeasurable).mp htot_mem
      have ih_int : Integrable (fun ω ↦ ‖θ_seq k ω - θ₀‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm ih_mem.aestronglyMeasurable).mp ih_mem
      refine ⟨htot_mem, ?_⟩
      simp_rw [hsum_eq]
      refine (integral_norm_add_sq_le ih_int hdiff_int htot_int).trans ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ih_le hdiff_le
  have hclose : Real.sqrt (∫ ω, ‖θ₀ - θ_seq n₀ ω‖ ^ 2 ∂P) ≤ 1 := by
    have heq (ω : Ω) : ‖θ₀ - θ_seq n₀ ω‖ ^ 2 = ‖θ_seq n₀ ω - θ₀‖ ^ 2 := by rw [norm_sub_rev]
    simp_rw [heq]; exact (hθ_step n₀).2.trans hlam_n0
  have hθ_n0_int : Integrable (fun ω ↦ ‖θ₀ - θ_seq n₀ ω‖ ^ 2) P := by
    have heq (ω : Ω) : θ₀ - θ_seq n₀ ω = -(θ_seq n₀ ω - θ₀) := by abel
    simp_rw [heq]; have hm := (hθ_step n₀).1.neg
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hmmax : marginalMaximizer U = 0 :=
    marginalMaximizer_higherOrderToyPot (dθ := 1) (dx := 1) (m := 1) le_rfl
  have hmap_const : (P.map fun _ : Ω ↦ θ₀) = Measure.dirac θ₀ := by
    rw [Measure.map_const, measure_univ, one_smul]
  have h4 : TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U)) (Measure.dirac θ₀) =
      ENNReal.ofReal 4 := by
    have heq : Measure.dirac θ₀ = P.map fun _ : Ω ↦ θ₀ := hmap_const.symm
    rw [heq, wassersteinEDist_dirac_map_eq_sqrt_integral_sq (marginalMaximizer U) measurable_const
      (integrable_const _)]
    simp [hmmax, integral_const, probReal_univ, hθ₀_norm]
  have hw2 : TauCeti.wassersteinEDist 2 (P.map (θ_seq n₀)) (Measure.dirac θ₀) ≤
      ENNReal.ofReal 1 := by
    rw [TauCeti.wassersteinEDist_comm continuous_edist.measurable, ← hmap_const]
    exact (wassersteinEDist_map_le_sqrt_integral_sq measurable_const (hθ_meas n₀) hθ_n0_int).trans
      (ENNReal.ofReal_le_ofReal hclose)
  have htri := TauCeti.wassersteinEDist_triangle continuous_edist.measurable one_le_two
    (Measure.dirac (marginalMaximizer U)) (P.map (θ_seq n₀)) (Measure.dirac θ₀)
  rw [h4] at htri
  have hge3 : ENNReal.ofReal 3 ≤ TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
      (P.map (θ_seq n₀)) := by
    have h4eq : ENNReal.ofReal 4 = ENNReal.ofReal 3 + ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [h4eq] at htri
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (htri.trans (add_le_add le_rfl hw2))
  have h1lt3 : ENNReal.ofReal 1 < ENNReal.ofReal 3 :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact lt_of_lt_of_le h1lt3 hge3

/-- **Dimensional counterexample 3 (`Corollary 2`, `log(dx) = 0` failure)**:
on `higherOrderToyPot (dθ := 1) (dx := 1) 1` (`L = 48, ℓ = 2, μ = 2, b = 0`) with deterministic
initialization `θ₀ = 4, x₀ = 0`, all standing assumptions (`A1, A2, A3-i`, uniform per-particle
moments) hold, yet the printed `Corollary 2` dimensional bound
`n ≤ C_n * (dθ + dx)^(2ℓ+2) * log(dx)` (`tIPLA_arxiv.tex:333`) forces `n = 0` since `log 1 = 0`,
leaving `W₂(δ_{θ*}, Law(θ_n^{λ,c})) = 4 > 1`. -/
theorem erratum6_cor2_dim_log_dx_false :
    let U := higherOrderToyPot (dθ := 1) (dx := 1) 1
    HasPolyLipGrad 48 2 U ∧ HasStrongConvexGrad 2 U ∧ HasCoordDissipativity 2 U ∧
    tIplaDissipConst 2 U = 0 ∧
    ∀ {N : ℕ}, 0 < N → ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : ℝ → Ω → tState(1, 1, N)),
      IsStandardBrownianVec (tIplaVecToFinBM B) P →
      let z₀ : Ω → tState(1, 1, N) := fun _ ↦ tIplaRescale N
        (tIplaState (WithLp.toLp 2 fun _ : Fin 1 ↦ (4 : ℝ)) 0)
      HasUniformParticleInitialMoment 2 ((4 : ℝ) ^ 12) P z₀ ∧
      ∀ (C_n : ℝ), 0 < C_n → ∀ (lam : ℝ) (n : ℕ),
        (n : ℝ) ≤ C_n * ((1 : ℝ) + (1 : ℝ)) ^ (2 * (2 : ℝ) + 2) * Real.log (1 : ℝ) →
        ENNReal.ofReal 1 < TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer U))
          (P.map fun ω ↦ tIplaStateTheta (tIplaCIter 2 lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
            (tIplaUnrescale N (z₀ ω)) n)) := by
  intro U
  have hU_lip : HasPolyLipGrad 48 2 U := by
    have h := hasPolyLipGrad_higherOrderToyPot (dθ := 1) (dx := 1) (m := 1) le_rfl
    refine ⟨h.1, by norm_num, by norm_num, fun v v' ↦ ?_⟩
    have hv := h.2.2.2 v v'
    rw [show (3 * ((1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 * 1) : ℝ) = 48 by norm_num,
      show (4 * ((1 : ℕ) : ℝ) - 2 : ℝ) = 2 by norm_num] at hv
    exact hv
  have hU_sc := hasStrongConvexGrad_higherOrderToyPot (dθ := 1) (dx := 1) 1
  have hU_cd := hasCoordDissipativity_two_higherOrderToyPot (dθ := 1) (dx := 1) 1
  have hb0 : tIplaDissipConst 2 U = 0 := by
    rw [tIplaDissipConst_def, gradient_higherOrderToyPot_zero, norm_zero]; norm_num
  refine ⟨hU_lip, hU_sc, hU_cd, hb0, fun {N} hN Ω _ P _ B _ ↦ ?_⟩
  intro z₀
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (4 : ℝ)
  let s₀ : tState(1, 1, N) := tIplaState θ₀ 0
  have hθ₀_sq : ‖θ₀‖ ^ 2 = 16 := by simp [θ₀, EuclideanSpace.real_norm_sq_eq]; norm_num
  have hs₀_pair (i : Fin N) : ‖tIplaStatePair s₀ i‖ = 4 := by
    have hsq : ‖tIplaStatePair s₀ i‖ ^ 2 = 16 := by
      rw [tIplaStatePair_def, norm_sq_tIplaPair]; simp [s₀, hθ₀_sq]
    nlinarith [norm_nonneg (tIplaStatePair s₀ i)]
  have hz₀_unif : HasUniformParticleInitialMoment 2 ((4 : ℝ) ^ 12) P z₀ := by
    refine ⟨aestronglyMeasurable_const, by positivity, fun i ↦ ?_⟩
    have hpt : ∀ ω, ‖tIplaStatePair (tIplaUnrescale N (z₀ ω)) i‖ ^ (4 * ((2 : ℝ) + 1)) =
        (4 : ℝ) ^ 12 := fun ω ↦ by
      dsimp [z₀]
      rw [tIplaUnrescale_tIplaRescale hN s₀, hs₀_pair i,
        show (4 * ((2 : ℝ) + 1) : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp_rw [hpt]
    exact ⟨integrable_const _, by simp [probReal_univ]⟩
  refine ⟨hz₀_unif, fun C_n _ lam n hn ↦ ?_⟩
  have hn0 : n = 0 := by
    rw [Real.log_one, mul_zero] at hn
    exact Nat.cast_nonpos.mp hn
  subst hn0
  have hmap_const : (P.map fun ω ↦ tIplaStateTheta (tIplaCIter 2 lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
      (tIplaUnrescale N (z₀ ω)) 0)) = P.map (fun _ : Ω ↦ θ₀) := by
    have hf : (fun ω ↦ tIplaStateTheta (tIplaCIter 2 lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale N (z₀ ω)) 0)) = fun _ : Ω ↦ θ₀ := by
      ext ω i; simp [z₀, tIplaCIter_zero, tIplaUnrescale_tIplaRescale hN, θ₀]
    rw [hf]
  rw [hmap_const, marginalMaximizer_higherOrderToyPot (m := 1) le_rfl,
    wassersteinEDist_dirac_map_eq_sqrt_integral_sq 0 measurable_const (integrable_const _)]
  simp only [zero_sub, norm_neg, integral_const, smul_eq_mul, probReal_univ, one_mul, hθ₀_sq]
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

/-- **Dimensional counterexample 4 (`Corollary 2`, omitted `R₀` dependence)**:
even when `dθ = 1, dx = 2` (so `log(dx) = log 2 > 0`) on `quadHalfPot 1 2` (`L = 1, ℓ = 2, μ = 1,
b = 0`) with `N = 9 ≥ 9 dθ / (μ ε^2)` and `ε = 1`, no initial-distance-independent constant
`C_n > 0` can satisfy `n ≤ C_n * (dθ + dx)^(2ℓ+2) * log(dx)` across all
`HasUniformParticleInitialMoment` initializations: choosing radius
`R = 2 * (4/3)^⌈C_n * 3^6 * log 2⌉` keeps `W₂(δ_0, Law(θ_n^{λ,c})) ≥ 2 > 1` for every
`lam ∈ (0, 1/4)` and `n ≤ C_n * (1 + 2)^6 * log 2`. -/
theorem erratum6_cor2_dim_omitted_r0_false :
    HasPolyLipGrad 1 2 (quadHalfPot 1 2) ∧ HasStrongConvexGrad 1 (quadHalfPot 1 2) ∧
    HasCoordDissipativity 1 (quadHalfPot 1 2) ∧ tIplaDissipConst 1 (quadHalfPot 1 2) = 0 ∧
    9 * (1 : ℝ) / (1 * (1 : ℝ) ^ 2) ≤ (9 : ℝ) ∧
    ∀ (C_n : ℝ), 0 < C_n →
      ∃ (M₀ : ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
        (B : ℝ → Ω → tState(1, 2, 9)) (z₀ : Ω → tState(1, 2, 9)),
        IsStandardBrownianVec (tIplaVecToFinBM B) P ∧
        HasUniformParticleInitialMoment 2 M₀ P z₀ ∧
        IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P ∧
        ∀ (lam : ℝ) (n : ℕ), lam ∈ Ioo 0 (1 / (4 * 1)) →
          (n : ℝ) ≤ C_n * ((1 : ℝ) + (2 : ℝ)) ^ (2 * (2 : ℝ) + 2) * Real.log (2 : ℝ) →
          ENNReal.ofReal 1 < TauCeti.wassersteinEDist 2
            (Measure.dirac (marginalMaximizer (quadHalfPot 1 2)))
            (P.map fun ω ↦ tIplaStateTheta (tIplaCIter 1 lam 9 (quadHalfPot 1 2)
              (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
              (tIplaUnrescale 9 (z₀ ω)) n)) := by
  have hb0 : tIplaDissipConst 1 (quadHalfPot 1 2) = 0 := by
    rw [tIplaDissipConst_def, (contDiff_and_gradient_quadHalfPot 1 2).2 0, norm_zero]; norm_num
  refine ⟨hasPolyLipGrad_quadHalfPot 1 2 (by norm_num), hasStrongConvexGrad_quadHalfPot 1 2,
    hasCoordDissipativity_quadHalfPot 1 2, hb0, by norm_num, fun C_n _ ↦ ?_⟩
  let nMax : ℕ := Nat.ceil (C_n * ((1 : ℝ) + (2 : ℝ)) ^ (2 * (2 : ℝ) + 2) * Real.log (2 : ℝ))
  let R : ℝ := 2 * (4 / 3 : ℝ) ^ nMax
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨Ω, hΩ, P, W, hW⟩ := exists_isStandardBrownianVec (1 + 9 * 2)
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : ℝ → Ω → tState(1, 2, 9) := tIplaFinToVecBM W
  have hB : IsStandardBrownianVec (tIplaVecToFinBM B) P := by
    have heq : tIplaVecToFinBM B = W := funext fun t ↦ funext fun ω ↦
      tIplaVecToFinBM_tIplaFinToVecBM W t ω
    exact heq ▸ hW
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ R
  let s₀ : tState(1, 2, 9) := tIplaState θ₀ 0
  let zN : tState(1, 2, 9) := tIplaRescale 9 s₀
  let z₀ : Ω → tState(1, 2, 9) := fun _ ↦ zN
  have hθ₀_norm : ‖θ₀‖ = R := by
    have hsq : ‖θ₀‖ ^ 2 = R ^ 2 := by simp [θ₀, EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg θ₀]
  have hs₀_pair (i : Fin 9) : ‖tIplaStatePair s₀ i‖ = R := by
    have hsq : ‖tIplaStatePair s₀ i‖ ^ 2 = R ^ 2 := by
      rw [tIplaStatePair_def, norm_sq_tIplaPair]; simp [s₀, hθ₀_norm]
    nlinarith [norm_nonneg (tIplaStatePair s₀ i)]
  have hs₀_eq : tIplaUnrescale 9 zN = s₀ := tIplaUnrescale_tIplaRescale (by norm_num) s₀
  have hz₀_unif : HasUniformParticleInitialMoment 2 (R ^ 12) P z₀ := by
    refine ⟨aestronglyMeasurable_const, by positivity, fun i ↦ ?_⟩
    have hpt : ∀ ω, ‖tIplaStatePair (tIplaUnrescale 9 (z₀ ω)) i‖ ^ (4 * ((2 : ℝ) + 1)) =
        R ^ 12 := fun ω ↦ by
      dsimp [z₀]
      rw [hs₀_eq, hs₀_pair i, show (4 * ((2 : ℝ) + 1) : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    simp_rw [hpt]
    exact ⟨integrable_const _, by simp [probReal_univ]⟩
  refine ⟨R ^ 12, Ω, hΩ, P, B, z₀, hB, hz₀_unif, indepFun_const_left zN _, fun lam n hlam hn ↦ ?_⟩
  have hn_le : n ≤ nMax := Nat.cast_le.mp (hn.trans (Nat.le_ceil _))
  have hpow_anti : ∀ m k : ℕ, m ≤ k → (3 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ m := by
    intro m k hmk
    induction hmk with
    | refl => exact le_rfl
    | step _ ih =>
      calc (3 / 4 : ℝ) ^ _ = (3 / 4 : ℝ) ^ _ * (3 / 4) := pow_succ _ _
        _ ≤ (3 / 4 : ℝ) ^ _ * 1 :=
            mul_le_mul_of_nonneg_left (by norm_num) (pow_nonneg (by norm_num) _)
        _ ≤ (3 / 4 : ℝ) ^ m := by linarith
  have h34_le : (3 / 4 : ℝ) ^ nMax ≤ (1 - lam) ^ n :=
    (hpow_anti n nMax hn_le).trans (pow_le_pow_left₀ (by norm_num) (by linarith [hlam.2]) n)
  have hR_prod : 2 ≤ R * (1 - lam) ^ n := by
    have hmul := mul_le_mul_of_nonneg_left h34_le (by positivity : 0 ≤ R)
    have h1 : R * (3 / 4 : ℝ) ^ nMax = 2 := by
      dsimp [R]
      rw [mul_assoc, ← mul_pow, show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, one_pow, mul_one]
    linarith
  let θ_n : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ tIplaStateTheta (tIplaCIter 1 lam 9
    (quadHalfPot 1 2) (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) s₀ n)
  have hpair := memLp_and_integral_tIplaCIter_quadHalfPot (dθ := 1) (dx := 2) (by norm_num : 0 < 9)
    hlam.1 hB s₀ n
  have hθ_mem : MemLp θ_n 2 P := hpair.1
  have hθ_int : ∫ ω, θ_n ω ∂P = (1 - lam) ^ n • θ₀ := by
    simpa only [θ_n, s₀, tIplaStateTheta_tIplaState] using hpair.2
  have hθ_meas : Measurable θ_n :=
    measurable_tIplaStateTheta.comp (measurable_tIplaCIter 1 lam 9 (quadHalfPot 1 2)
      (measurable_tIplaBMIncrement (isStandardBrownianVec_tIplaScaledBM hlam.1 hB))
      measurable_const n)
  have h1lam_nn : 0 ≤ 1 - lam := by linarith [hlam.2]
  have hmean_norm : 2 ≤ ‖∫ ω, θ_n ω ∂P‖ := by
    rw [hθ_int, norm_smul, Real.norm_of_nonneg (pow_nonneg h1lam_nn _), hθ₀_norm]
    linarith
  have hl2_ge : 2 ≤ Real.sqrt (∫ ω, ‖0 - θ_n ω‖ ^ 2 ∂P) := by
    have heq : ∫ ω, ‖0 - θ_n ω‖ ^ 2 ∂P = ∫ ω, ‖θ_n ω‖ ^ 2 ∂P := by
      simp only [zero_sub, norm_neg]
    rw [heq]
    exact hmean_norm.trans (norm_integral_le_sqrt_integral_sq hθ_mem)
  have hw2_eq : TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer (quadHalfPot 1 2)))
      (P.map θ_n) = ENNReal.ofReal (Real.sqrt (∫ ω, ‖0 - θ_n ω‖ ^ 2 ∂P)) := by
    rw [marginalMaximizer_quadHalfPot]
    exact wassersteinEDist_dirac_map_eq_sqrt_integral_sq 0 hθ_meas
      (by simp only [zero_sub, norm_neg]
          exact (memLp_two_iff_integrable_sq_norm hθ_mem.aestronglyMeasurable).mp hθ_mem)
  have hw2_ge : ENNReal.ofReal 2 ≤
      TauCeti.wassersteinEDist 2 (Measure.dirac (marginalMaximizer (quadHalfPot 1 2)))
        (P.map fun ω ↦ tIplaStateTheta (tIplaCIter 1 lam 9 (quadHalfPot 1 2)
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale 9 (z₀ ω)) n)) := by
    have hmap : (P.map fun ω ↦ tIplaStateTheta (tIplaCIter 1 lam 9 (quadHalfPot 1 2)
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
        (tIplaUnrescale 9 (z₀ ω)) n)) = P.map θ_n := by
      congr 1; ext ω; simp only [z₀, hs₀_eq, θ_n]
    rw [hmap, hw2_eq]
    exact ENNReal.ofReal_le_ofReal hl2_ge
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hw2_ge

end CorollaryTwoAndErratumSix

end Papers.arxiv_2403_19587

end
end
