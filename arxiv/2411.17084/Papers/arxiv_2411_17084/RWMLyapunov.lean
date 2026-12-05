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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_17084.Potential
public import Papers.arxiv_2411_17084.Preliminaries
public import Papers.arxiv_2411_17084.RWMDriftHelpers
public import Papers.arxiv_2411_17084.RWMKernel
public import Papers.arxiv_2411_17084.SubgeometricRate

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Adaptive Random-Walk Metropolis: Simultaneous Lyapunov Drift Lemma

This module formalizes the subgeometric rate function `φ_K` and simultaneous Lyapunov drift lemma
(Lemma 13) for the adaptive random-walk Metropolis (RWM) Markov family on subexponential target
potentials in Section 6 of Austin Brown and Jeffrey S. Rosenthal, *Upper and lower bounds on the
subgeometric convergence of adaptive Markov chain Monte Carlo* (`arXiv:2411.17084`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2411_17084.rwmPhi`: subgeometric growth/drift rate function
  `φ_K(w) = (w + K) / (log (w + K)) ^ (2 / m - 2)` defined via `logSubgeomPhi`, together with
  positivity, continuity, strict monotonicity, and concavity on `[0, ∞)`.
* `Papers.arxiv_2411_17084.lemma_adaptive_rwm_lyap`: simultaneous Lyapunov drift inequality
  for `W^α = exp(α U)` in both the large-`α` (`α > 1`) and small-`α` (`α ∈ (0, N)`) regimes,
  uniformly over all covariance parameters `γ : CovParam d lamMin lamMax`.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 6 (lines 1147–1283).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Gradient InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2411_17084

/-! ### 1. Subgeometric Drift Function `φ_K` and Potential Comparisons -/

section RWMPhi

/-- Subgeometric drift/growth function `φ_K(w) = (w + K) / (log (w + K)) ^ (2 / m - 2)`
for subexponential parameter `m ∈ (0, 1)`. -/
@[expose] def rwmPhi (m K w : ℝ) : ℝ :=
  logSubgeomPhi 1 K (2 / m - 2) w

/-- Definitional unfolding of `rwmPhi`. -/
theorem rwmPhi_def (m K w : ℝ) :
    rwmPhi m K w = (w + K) / (Real.log (w + K)) ^ (2 / m - 2) := by
  simp [rwmPhi, logSubgeomPhi_def]

/-- Positivity of `rwmPhi m K w` on `[0, ∞)` for `m ∈ (0, 1)` and `exp (2 / m - 1) ≤ K`. -/
theorem rwmPhi_pos {m K w : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hK : Real.exp (2 / m - 1) ≤ K) (hw : 0 ≤ w) : 0 < rwmPhi m K w := by
  have hβ : 0 < 2 / m - 2 := by
    have h1 : 2 < 2 / m := (lt_div_iff₀ hm.1).mpr (by linarith [hm.2])
    linarith
  have hK' : Real.exp ((2 / m - 2) + 1) ≤ K := by
    simpa [show (2 / m - 2) + 1 = 2 / m - 1 by ring] using hK
  exact logSubgeomPhi_pos one_pos hβ hK' hw

/-- Continuity of `rwmPhi m K` on `[0, ∞)`. -/
theorem continuousOn_rwmPhi {m K : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hK : Real.exp (2 / m - 1) ≤ K) : ContinuousOn (rwmPhi m K) (Ici 0) := by
  have hβ : 0 < 2 / m - 2 := by
    have h1 : 2 < 2 / m := (lt_div_iff₀ hm.1).mpr (by linarith [hm.2])
    linarith
  have hK' : Real.exp ((2 / m - 2) + 1) ≤ K := by
    simpa [show (2 / m - 2) + 1 = 2 / m - 1 by ring] using hK
  exact continuousOn_logSubgeomPhi hβ hK'

/-- Strict monotonicity of `rwmPhi m K` on `[0, ∞)`. -/
theorem strictMonoOn_rwmPhi {m K : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hK : Real.exp (2 / m - 1) ≤ K) : StrictMonoOn (rwmPhi m K) (Ici 0) := by
  have hβ : 0 < 2 / m - 2 := by
    have h1 : 2 < 2 / m := (lt_div_iff₀ hm.1).mpr (by linarith [hm.2])
    linarith
  have hK' : Real.exp ((2 / m - 2) + 1) ≤ K := by
    simpa [show (2 / m - 2) + 1 = 2 / m - 1 by ring] using hK
  exact strictMonoOn_logSubgeomPhi one_pos hβ hK'

/-- Concavity of `rwmPhi m K` on `[0, ∞)`. -/
theorem concaveOn_Ici_rwmPhi {m K : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1)
    (hK : Real.exp (2 / m - 1) ≤ K) : ConcaveOn ℝ (Ici 0) (rwmPhi m K) := by
  have hβ : 0 < 2 / m - 2 := by
    have h1 : 2 < 2 / m := (lt_div_iff₀ hm.1).mpr (by linarith [hm.2])
    linarith
  have hK' : Real.exp ((2 / m - 2) + 1) ≤ K := by
    simpa [show (2 / m - 2) + 1 = 2 / m - 1 by ring] using hK
  exact concaveOn_Ici_logSubgeomPhi one_pos hβ hK'

private lemma rwmPhi_le_exp_mul_rpow {m K d₁ α U_x nx : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hd₁ : 0 < d₁) (hα : 0 < α) (hnx : 0 < nx)
    (hK_nn : 0 ≤ K) (hK_le : K ≤ Real.exp (α * U_x)) (hU_lo : d₁ * nx ^ m ≤ U_x) :
    rwmPhi m K (Real.exp (α * U_x)) ≤
      2 * d₁ ^ (2 - 2 / m) * α ^ (2 - 2 / m) * Real.exp (α * U_x) * nx ^ (2 * (m - 1)) := by
  have hβ : 0 < 2 / m - 2 := by
    have h1 : 2 < 2 / m := (lt_div_iff₀ hm.1).mpr (by linarith [hm.2])
    linarith
  have hw_pos : 0 < Real.exp (α * U_x) := Real.exp_pos _
  have hlog_ge : α * d₁ * nx ^ m ≤ Real.log (Real.exp (α * U_x) + K) := by
    have h1 : α * d₁ * nx ^ m ≤ α * U_x := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hU_lo hα.le
    calc
      α * d₁ * nx ^ m ≤ α * U_x := h1
      _ = Real.log (Real.exp (α * U_x)) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.exp (α * U_x) + K) :=
          Real.log_le_log hw_pos (by linarith)
  have hαd₁_pos : 0 < α * d₁ * nx ^ m := mul_pos (mul_pos hα hd₁) (Real.rpow_pos_of_pos hnx m)
  have hden_ge : (α * d₁ * nx ^ m) ^ (2 / m - 2) ≤
      (Real.log (Real.exp (α * U_x) + K)) ^ (2 / m - 2) :=
    Real.rpow_le_rpow hαd₁_pos.le hlog_ge hβ.le
  have hden_pos : 0 < (α * d₁ * nx ^ m) ^ (2 / m - 2) := Real.rpow_pos_of_pos hαd₁_pos _
  have hnum_le : Real.exp (α * U_x) + K ≤ 2 * Real.exp (α * U_x) := by linarith
  have hpow_eq : (α * d₁ * nx ^ m) ^ (2 / m - 2) =
      α ^ (2 / m - 2) * d₁ ^ (2 / m - 2) * nx ^ (2 - 2 * m) := by
    rw [Real.mul_rpow (mul_nonneg hα.le hd₁.le) (Real.rpow_nonneg hnx.le m),
      Real.mul_rpow hα.le hd₁.le, ← Real.rpow_mul hnx.le]
    congr 2
    rw [show m * (2 / m - 2) = 2 - 2 * m by field_simp [hm.1.ne']]
  rw [rwmPhi_def]
  calc
    (Real.exp (α * U_x) + K) / (Real.log (Real.exp (α * U_x) + K)) ^ (2 / m - 2)
      ≤ (2 * Real.exp (α * U_x)) / (α * d₁ * nx ^ m) ^ (2 / m - 2) :=
          div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    _ = 2 * d₁ ^ (2 - 2 / m) * α ^ (2 - 2 / m) * Real.exp (α * U_x) * nx ^ (2 * (m - 1)) := by
          rw [hpow_eq, div_eq_mul_inv]
          simp only [mul_inv, mul_assoc]
          rw [← Real.rpow_neg hα.le, ← Real.rpow_neg hd₁.le, ← Real.rpow_neg hnx.le]
          have h1 : -(2 / m - 2) = 2 - 2 / m := by ring
          have h2 : -(2 - 2 * m) = 2 * (m - 1) := by ring
          rw [h1, h2]
          ring

private lemma exp_mul_rpow_le_rwmPhi {m K D₁ α U_x nx : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hD₁ : 0 < D₁) (hα : 0 < α) (hnx : 0 < nx)
    (hK_ge : 2 ≤ K) (hK_le : K ≤ Real.exp (α * U_x)) (hU_hi : U_x ≤ D₁ * nx ^ m) :
    Real.exp (α * U_x) * nx ^ (2 * (m - 1)) ≤
      (2 * D₁) ^ (2 / m - 2) * α ^ (2 / m - 2) * rwmPhi m K (Real.exp (α * U_x)) := by
  have hβ : 0 < 2 / m - 2 := by
    have h1 : 2 < 2 / m := (lt_div_iff₀ hm.1).mpr (by linarith [hm.2])
    linarith
  have hw_ge2 : 2 ≤ Real.exp (α * U_x) := hK_ge.trans hK_le
  have hlog_le : Real.log (Real.exp (α * U_x) + K) ≤ 2 * α * D₁ * nx ^ m := by
    have h1 : Real.exp (α * U_x) + K ≤ Real.exp (α * U_x) ^ 2 := by
      have hsq : 2 * Real.exp (α * U_x) ≤ Real.exp (α * U_x) ^ 2 := by nlinarith
      linarith
    have h2 : Real.log (Real.exp (α * U_x) + K) ≤ 2 * (α * U_x) := by
      calc
        Real.log (Real.exp (α * U_x) + K)
          ≤ Real.log (Real.exp (α * U_x) ^ 2) :=
              Real.log_le_log (by linarith [Real.exp_pos (α * U_x), hK_ge]) h1
        _ = 2 * Real.log (Real.exp (α * U_x)) := by rw [Real.log_pow]; norm_num
        _ = 2 * (α * U_x) := by rw [Real.log_exp]
    calc
      Real.log (Real.exp (α * U_x) + K) ≤ 2 * (α * U_x) := h2
      _ ≤ 2 * (α * (D₁ * nx ^ m)) := by gcongr
      _ = 2 * α * D₁ * nx ^ m := by ring
  have hlog_pos : 0 < Real.log (Real.exp (α * U_x) + K) := by
    refine Real.log_pos ?_
    linarith
  have hden_le : (Real.log (Real.exp (α * U_x) + K)) ^ (2 / m - 2) ≤
      (2 * α * D₁ * nx ^ m) ^ (2 / m - 2) :=
    Real.rpow_le_rpow hlog_pos.le hlog_le hβ.le
  have hden_pos : 0 < (Real.log (Real.exp (α * U_x) + K)) ^ (2 / m - 2) :=
    Real.rpow_pos_of_pos hlog_pos _
  have hpow_eq : (2 * α * D₁ * nx ^ m) ^ (2 / m - 2) =
      (2 * D₁) ^ (2 / m - 2) * α ^ (2 / m - 2) * nx ^ (2 - 2 * m) := by
    have hrew : 2 * α * D₁ * nx ^ m = (2 * D₁) * α * nx ^ m := by ring
    rw [hrew, Real.mul_rpow (mul_nonneg (by positivity) hα.le) (Real.rpow_nonneg hnx.le m),
      Real.mul_rpow (by positivity) hα.le, ← Real.rpow_mul hnx.le]
    congr 2
    rw [show m * (2 / m - 2) = 2 - 2 * m by field_simp [hm.1.ne']]
  rw [rwmPhi_def]
  have hfrac :
      Real.exp (α * U_x) / (2 * α * D₁ * nx ^ m) ^ (2 / m - 2) ≤
        (Real.exp (α * U_x) + K) / (Real.log (Real.exp (α * U_x) + K)) ^ (2 / m - 2) :=
    div_le_div₀ (by positivity) (by linarith) hden_pos hden_le
  have h_eq :
      Real.exp (α * U_x) * nx ^ (2 * (m - 1)) =
        (2 * D₁) ^ (2 / m - 2) * α ^ (2 / m - 2) *
          (Real.exp (α * U_x) / (2 * α * D₁ * nx ^ m) ^ (2 / m - 2)) := by
    rw [hpow_eq]
    have hnx_pow : nx ^ (2 * (m - 1)) = (nx ^ (2 - 2 * m))⁻¹ := by
      rw [← Real.rpow_neg hnx.le]
      congr 1
      ring
    have h1 : (2 * D₁) ^ (2 / m - 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have h2 : α ^ (2 / m - 2) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    have h3 : nx ^ (2 - 2 * m) ≠ 0 := (Real.rpow_pos_of_pos hnx _).ne'
    rw [hnx_pow]
    field_simp [h1, h2, h3]
  rw [h_eq]
  gcongr

end RWMPhi

/-! ### 2. Large-`‖x‖` Asymptotic Relative Drift Bound -/

section LargeXDrift

private lemma inner_grad_sqrt_clm {d : ℕ} {lamMin lamMax : ℝ}
    (γ : CovParam d lamMin lamMax) (u ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ⟫_ℝ =
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) u, ξ⟫_ℝ := by
  have hsym : (CFC.sqrt γ.1).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg γ.1)).isHermitian
  change ⟪u, Matrix.toEuclideanLin (CFC.sqrt γ.1) ξ⟫_ℝ =
    ⟪Matrix.toEuclideanLin (CFC.sqrt γ.1) u, ξ⟫_ℝ
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hsym.eq]

private lemma rwm_cone_pointwise_bound {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    {d₁ D₁ d₂ D₂ d₃ D₃ r R R₀ α : ℝ} (hR₀ : 0 < R₀) (hα : 0 < α)
    (hd₂ : 0 < d₂) (hD₂ : 0 < D₂)
    (hb : ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      (d₁ * ‖x‖ ^ m ≤ U x ∧ U x ≤ D₁ * ‖x‖ ^ m) ∧
      (d₂ * ‖x‖ ^ (m - 1) ≤ ‖∇ U x‖ ∧ ‖∇ U x‖ ≤ D₂ * ‖x‖ ^ (m - 1) ∧
        r ≤ ⟪‖∇ U x‖⁻¹ • ∇ U x, ‖x‖⁻¹ • x⟫_ℝ) ∧
      (d₃ * ‖x‖ ^ (m - 2) ≤ potentialHessianFrobNorm U x ∧
        potentialHessianFrobNorm U x ≤ D₃ * ‖x‖ ^ (m - 2)))
    {x : EuclideanSpace ℝ (Fin d)} (γ : CovParam d lamMin lamMax)
    (hx_2R : 2 * R ≤ ‖x‖) (hx_seg : max 4 (16 * lamMax * R₀) ≤ ‖x‖)
    (hx_cone_mid : (4 * 2 ^ (1 - m) * D₂ * Real.sqrt lamMax) ^ (1 / (1 - m)) ≤ ‖x‖)
    (hx_cone_last : 8 * 2 ^ (2 - m) * D₃ * lamMax / (d₂ * Real.sqrt lamMin) ≤ ‖x‖)
    (hx_geR : R ≤ ‖x‖)
    (v_x ξ : EuclideanSpace ℝ (Fin d)) (hv_norm : ‖v_x‖ = 1)
    (hw_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) (∇ U x) =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) (∇ U x)‖ • v_x)
    (hw_lb : Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1) ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) (∇ U x)‖)
    (hξC : ‖ξ‖ ^ 2 ≤ R₀ * Real.log ‖x‖)
    (hξB : ξ ∈ Metric.closedBall ((3 / 2 : ℝ) • v_x) (1 / 8)) :
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ
    α * ⟪∇ U x, h⟫_ℝ * (rwmAcceptProb U x (x + h) - 1) ≤
      -((1 / 16) * lamMin * d₂ ^ 2 * α * ‖x‖ ^ (2 * (m - 1))) := by
  intro h
  have hmax_pos : 0 < lamMax := lt_of_lt_of_le hmin hle
  have hx_pos : 0 < ‖x‖ := by linarith [(le_max_left 4 (16 * lamMax * R₀)).trans hx_seg]
  rw [Metric.mem_closedBall, dist_eq_norm] at hξB
  have hnorm_le : ‖ξ‖ ≤ 2 := by
    calc
      ‖ξ‖ = ‖(ξ - (3 / 2 : ℝ) • v_x) + (3 / 2 : ℝ) • v_x‖ := by abel_nf
      _ ≤ ‖ξ - (3 / 2 : ℝ) • v_x‖ + ‖(3 / 2 : ℝ) • v_x‖ := norm_add_le _ _
      _ ≤ 1 / 8 + (3 / 2 : ℝ) * ‖v_x‖ := by
          gcongr; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = 13 / 8 := by rw [hv_norm]; norm_num
      _ ≤ 2 := by norm_num
  have hv_inner : 1 / 2 ≤ ⟪v_x, ξ⟫_ℝ := by
    have h1 : ⟪v_x, (3 / 2 : ℝ) • v_x⟫_ℝ = 3 / 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    have h2 : |⟪v_x, ξ - (3 / 2 : ℝ) • v_x⟫_ℝ| ≤ 1 / 8 := by
      calc
        |⟪v_x, ξ - (3 / 2 : ℝ) • v_x⟫_ℝ| ≤ ‖v_x‖ * ‖ξ - (3 / 2 : ℝ) • v_x‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ 1 * (1 / 8) := by rw [hv_norm]; gcongr
        _ = 1 / 8 := one_mul _
    have h3 : ⟪v_x, ξ⟫_ℝ = ⟪v_x, (3 / 2 : ℝ) • v_x⟫_ℝ + ⟪v_x, ξ - (3 / 2 : ℝ) • v_x⟫_ℝ := by
      rw [← inner_add_right, add_sub_cancel]
    linarith [(abs_le.mp h2).1]
  have hin_lb : (1 / 2) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1) ≤ ⟪∇ U x, h⟫_ℝ := by
    have h_eq : ⟪∇ U x, h⟫_ℝ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) (∇ U x)‖ * ⟪v_x, ξ⟫_ℝ := by
      dsimp only [h]
      rw [inner_grad_sqrt_clm γ (∇ U x) ξ]
      nth_rw 1 [hw_eq]
      rw [real_inner_smul_left]
    rw [h_eq]
    calc
      (1 / 2) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1)
        = (Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1)) * (1 / 2) := by ring
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) (∇ U x)‖ * ⟪v_x, ξ⟫_ℝ := by gcongr
  have h_seg := potential_diff_le_along_segment hmin hle hU hR₀ hb γ hx_2R hx_seg hξC
  have hD₃_nn : 0 ≤ D₃ := by
    have h1 := (hb x hx_geR).2.2.2
    have hnn : 0 ≤ potentialHessianFrobNorm U x := potentialHessianFrobNorm_nonneg U x
    have hp : 0 < ‖x‖ ^ (m - 2) := Real.rpow_pos_of_pos hx_pos _
    nlinarith
  have h_hess_small : (1 / 2) * D₃ * (‖x‖ / 2) ^ (m - 2) * ‖h‖ ^ 2 ≤
      (1 / 4) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1) := by
    have hh_sq : ‖h‖ ^ 2 ≤ 4 * lamMax := by
      have h_nn : 0 ≤ Real.sqrt lamMax * ‖ξ‖ := by positivity
      calc
        ‖h‖ ^ 2 ≤ (Real.sqrt lamMax * ‖ξ‖) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg h]) (γ.norm_sqrt_clm_bounds hmin ξ).2
        _ = lamMax * ‖ξ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hmax_pos.le]
        _ ≤ lamMax * 2 ^ 2 := by gcongr
        _ = 4 * lamMax := by ring
    have h_half_m2 : (‖x‖ / 2) ^ (m - 2) = 2 ^ (2 - m) * ‖x‖ ^ (m - 2) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(m - 2) = 2 - m by ring]
      ring
    have hx_m2 : ‖x‖ ^ (m - 2) = ‖x‖ ^ (m - 1) * ‖x‖⁻¹ := by
      rw [show m - 2 = (m - 1) + (-1 : ℝ) by ring, Real.rpow_add hx_pos, Real.rpow_neg_one]
    have h_c_le :
        2 * 2 ^ (2 - m) * D₃ * lamMax * ‖x‖⁻¹ ≤ (1 / 4) * Real.sqrt lamMin * d₂ := by
      have h1 : 8 * 2 ^ (2 - m) * D₃ * lamMax ≤ ‖x‖ * (d₂ * Real.sqrt lamMin) :=
        (div_le_iff₀ (by positivity)).mp hx_cone_last
      have h2 : 8 * 2 ^ (2 - m) * D₃ * lamMax * ‖x‖⁻¹ ≤ d₂ * Real.sqrt lamMin := by
        calc
          8 * 2 ^ (2 - m) * D₃ * lamMax * ‖x‖⁻¹
            ≤ (‖x‖ * (d₂ * Real.sqrt lamMin)) * ‖x‖⁻¹ := by gcongr
          _ = (d₂ * Real.sqrt lamMin) * (‖x‖ * ‖x‖⁻¹) := by ring
          _ = d₂ * Real.sqrt lamMin := by rw [mul_inv_cancel₀ hx_pos.ne', mul_one]
      linarith
    calc
      (1 / 2) * D₃ * (‖x‖ / 2) ^ (m - 2) * ‖h‖ ^ 2
        ≤ (1 / 2) * D₃ * (2 ^ (2 - m) * (‖x‖ ^ (m - 1) * ‖x‖⁻¹)) * (4 * lamMax) := by
            rw [h_half_m2, hx_m2]; gcongr
      _ = (2 * 2 ^ (2 - m) * D₃ * lamMax * ‖x‖⁻¹) * ‖x‖ ^ (m - 1) := by ring
      _ ≤ ((1 / 4) * Real.sqrt lamMin * d₂) * ‖x‖ ^ (m - 1) := by gcongr
      _ = (1 / 4) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1) := by ring
  have hU_diff_lb : (1 / 4) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1) ≤ U (x + h) - U x := by
    linarith [(abs_le.mp h_seg.2).1]
  have hU_diff_ub : U (x + h) - U x ≤ 1 / 2 := by
    have hh_le : ‖h‖ ≤ 2 * Real.sqrt lamMax := by
      have hh := (γ.norm_sqrt_clm_bounds hmin ξ).2
      linarith [mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg lamMax)]
    have h_half_m1 : (‖x‖ / 2) ^ (m - 1) = 2 ^ (1 - m) * ‖x‖ ^ (m - 1) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(m - 1) = 1 - m by ring]
      ring
    have h1m_pos : 0 < 1 - m := by linarith [hU.m_mem.2]
    have h_pow_le : 4 * 2 ^ (1 - m) * D₂ * Real.sqrt lamMax ≤ ‖x‖ ^ (1 - m) := by
      have hp := Real.rpow_le_rpow (by positivity) hx_cone_mid h1m_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1m_pos.ne', Real.rpow_one] at hp
    have h_xm1_le : ‖x‖ ^ (m - 1) ≤ (4 * 2 ^ (1 - m) * D₂ * Real.sqrt lamMax)⁻¹ := by
      rw [show m - 1 = -(1 - m) by ring, Real.rpow_neg hx_pos.le]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hx_pos _) (by positivity)).mpr h_pow_le
    calc
      U (x + h) - U x ≤ |U (x + h) - U x| := le_abs_self _
      _ ≤ D₂ * (‖x‖ / 2) ^ (m - 1) * ‖h‖ := h_seg.1
      _ ≤ D₂ * (2 ^ (1 - m) * ‖x‖ ^ (m - 1)) * (2 * Real.sqrt lamMax) := by
          rw [h_half_m1]; gcongr
      _ = (2 * 2 ^ (1 - m) * D₂ * Real.sqrt lamMax) * ‖x‖ ^ (m - 1) := by ring
      _ ≤ (2 * 2 ^ (1 - m) * D₂ * Real.sqrt lamMax) *
            (4 * 2 ^ (1 - m) * D₂ * Real.sqrt lamMax)⁻¹ := by gcongr
      _ = 1 / 2 := by
          have hne : (2 : ℝ) ^ (1 - m) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
          field_simp [hne, hD₂.ne', (Real.sqrt_pos.mpr hmax_pos).ne']
          ring
  have hU_diff_pos : 0 < U (x + h) - U x := lt_of_lt_of_le (by positivity) hU_diff_lb
  have ha_eq : rwmAcceptProb U x (x + h) = Real.exp (-(U (x + h) - U x)) := by
    rw [rwmAcceptProb_def, min_eq_left]
    · congr 1; ring
    · exact Real.exp_le_one_iff.mpr (by linarith)
  have ha_sub_le : rwmAcceptProb U x (x + h) - 1 ≤
      -((1 / 8) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1)) := by
    rw [ha_eq]
    let z := U (x + h) - U x
    have hz_abs : |-z| ≤ 1 := by rw [abs_neg, abs_of_pos hU_diff_pos]; linarith
    have h_exp := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hz_abs)).2
    have hz_sq : z ^ 2 ≤ (1 / 2) * z := by nlinarith
    calc
      Real.exp (-z) - 1 ≤ -z + (-z) ^ 2 := by linarith
      _ = -z + z ^ 2 := by ring
      _ ≤ -(1 / 2) * z := by linarith
      _ ≤ -(1 / 2) * ((1 / 4) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1)) := by
          have hz_ge := hU_diff_lb; dsimp only [z]; linarith
      _ = -((1 / 8) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1)) := by ring
  have hc_neg : -((1 / 8) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1)) ≤ 0 := by
    have : 0 ≤ (1 / 8 : ℝ) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1) := by positivity
    linarith
  calc
    α * ⟪∇ U x, h⟫_ℝ * (rwmAcceptProb U x (x + h) - 1)
      ≤ α * ⟪∇ U x, h⟫_ℝ * (-((1 / 8) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1))) :=
          mul_le_mul_of_nonneg_left ha_sub_le (mul_nonneg hα.le (by linarith))
    _ ≤ α * ((1 / 2) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1)) *
          (-((1 / 8) * Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1))) :=
          mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hin_lb hα.le) hc_neg
    _ = -((1 / 16) * (Real.sqrt lamMin) ^ 2 * d₂ ^ 2 * α * (‖x‖ ^ (m - 1)) ^ 2) := by ring
    _ = -((1 / 16) * lamMin * d₂ ^ 2 * α * ‖x‖ ^ (2 * (m - 1))) := by
          rw [Real.sq_sqrt hmin.le, ← Real.rpow_natCast (‖x‖ ^ (m - 1)) 2,
            ← Real.rpow_mul hx_pos.le]
          congr 3; ring

private lemma rwm_cx_reject_bound {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    {d₁ D₁ d₂ D₂ d₃ D₃ r R R₀ α : ℝ} (hR₀ : 0 < R₀) (hα : 0 < α) (hD₃ : 0 < D₃)
    (hb : ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      (d₁ * ‖x‖ ^ m ≤ U x ∧ U x ≤ D₁ * ‖x‖ ^ m) ∧
      (d₂ * ‖x‖ ^ (m - 1) ≤ ‖∇ U x‖ ∧ ‖∇ U x‖ ≤ D₂ * ‖x‖ ^ (m - 1) ∧
        r ≤ ⟪‖∇ U x‖⁻¹ • ∇ U x, ‖x‖⁻¹ • x⟫_ℝ) ∧
      (d₃ * ‖x‖ ^ (m - 2) ≤ potentialHessianFrobNorm U x ∧
        potentialHessianFrobNorm U x ≤ D₃ * ‖x‖ ^ (m - 2)))
    {x ξ : EuclideanSpace ℝ (Fin d)} (γ : CovParam d lamMin lamMax)
    (hx_2R : 2 * R ≤ ‖x‖) (hx_seg : max 4 (16 * lamMax * R₀) ≤ ‖x‖)
    (hx_alpha : 2 * α ^ (-(1 / m)) ≤ ‖x‖)
    (hξ : ‖ξ‖ ^ 2 ≤ R₀ * Real.log ‖x‖) :
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ
    α * ⟪∇ U x, h⟫_ℝ * (rwmAcceptProb U x (x + h) - 1) ≤
      ((1 / 2) * 2 ^ (2 * (1 - m)) * lamMax * D₃) *
        α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 := by
  intro h
  have hmax_pos : 0 < lamMax := lt_of_lt_of_le hmin hle
  have hx4 : 4 ≤ ‖x‖ := (le_max_left _ _).trans hx_seg
  by_cases hUle : U (x + h) ≤ U x
  · have ha1 : rwmAcceptProb U x (x + h) = 1 := by
      rw [rwmAcceptProb_def, min_eq_right (Real.one_le_exp (by linarith))]
    rw [ha1, sub_self, mul_zero]; positivity
  · push Not at hUle
    by_cases h_in_pos : 0 ≤ ⟪∇ U x, h⟫_ℝ
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le h_in_pos)
        (sub_nonpos.mpr (rwmAcceptProb_le_one _ _ _))).trans (by positivity)
    · push Not at h_in_pos
      have h_seg := (potential_diff_le_along_segment hmin hle hU hR₀ hb γ hx_2R hx_seg hξ).2
      have h_in_neg_bd : -⟪∇ U x, h⟫_ℝ ≤ (1 / 2) * D₃ * (‖x‖ / 2) ^ (m - 2) * ‖h‖ ^ 2 := by
        linarith [(abs_le.mp h_seg).2]
      have hh_sq : ‖h‖ ^ 2 ≤ lamMax * ‖ξ‖ ^ 2 := by
        have h_nn : 0 ≤ Real.sqrt lamMax * ‖ξ‖ := by positivity
        calc
          ‖h‖ ^ 2 ≤ (Real.sqrt lamMax * ‖ξ‖) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg h]) (γ.norm_sqrt_clm_bounds hmin ξ).2
          _ = lamMax * ‖ξ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hmax_pos.le]
      have hpow_half : (‖x‖ / 2) ^ (2 * (m - 1)) = 2 ^ (2 * (1 - m)) * ‖x‖ ^ (2 * (m - 1)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by norm_num), Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(2 * (m - 1)) = 2 * (1 - m) by ring]
        ring
      have hα_m : (‖x‖ / 2) ^ (m - 2) ≤ α * (‖x‖ / 2) ^ (2 * (m - 1)) := by
        have h_le : (‖x‖ / 2) ^ (-m) ≤ α := by
          have h1 : α ^ (-(1 / m)) ≤ ‖x‖ / 2 := by linarith
          have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hα.le _) h1 hU.m_mem.1.le
          rw [← Real.rpow_mul hα.le, neg_mul, one_div_mul_cancel hU.m_mem.1.ne'] at h2
          have h3 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hα (-1)) h2
            (by norm_num : (-1 : ℝ) ≤ 0)
          rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul hα.le] at h3
          simpa using h3
        calc
          (‖x‖ / 2) ^ (m - 2) = (‖x‖ / 2) ^ (-m) * (‖x‖ / 2) ^ (2 * (m - 1)) := by
              rw [← Real.rpow_add (by linarith)]; congr 1; ring
          _ ≤ α * (‖x‖ / 2) ^ (2 * (m - 1)) := by gcongr
      calc
        α * ⟪∇ U x, h⟫_ℝ * (rwmAcceptProb U x (x + h) - 1)
          = α * (-⟪∇ U x, h⟫_ℝ) * (1 - rwmAcceptProb U x (x + h)) := by ring
        _ ≤ α * ((1 / 2) * D₃ * (‖x‖ / 2) ^ (m - 2) * ‖h‖ ^ 2) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h_in_neg_bd hα.le)
              (by linarith [rwmAcceptProb_nonneg U x (x + h)])
              (by linarith [rwmAcceptProb_le_one U x (x + h)]) (by positivity)
        _ ≤ α * ((1 / 2) * D₃ * (α * (‖x‖ / 2) ^ (2 * (m - 1))) * (lamMax * ‖ξ‖ ^ 2)) * 1 := by
            gcongr
        _ = ((1 / 2) * 2 ^ (2 * (1 - m)) * lamMax * D₃) *
              α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 := by
            rw [hpow_half]; ring

private lemma rwm_cone_integral_bound {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    {d₁ D₁ d₂ D₂ d₃ D₃ r R R₀ α C_lin_neg : ℝ}
    (hR₀ : 0 < R₀) (hα : 0 < α) (hd₂ : 0 < d₂) (hD₂ : 0 < D₂) (hC_lin_nn : 0 ≤ C_lin_neg)
    (hb : ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      (d₁ * ‖x‖ ^ m ≤ U x ∧ U x ≤ D₁ * ‖x‖ ^ m) ∧
      (d₂ * ‖x‖ ^ (m - 1) ≤ ‖∇ U x‖ ∧ ‖∇ U x‖ ≤ D₂ * ‖x‖ ^ (m - 1) ∧
        r ≤ ⟪‖∇ U x‖⁻¹ • ∇ U x, ‖x‖⁻¹ • x⟫_ℝ) ∧
      (d₃ * ‖x‖ ^ (m - 2) ≤ potentialHessianFrobNorm U x ∧
        potentialHessianFrobNorm U x ≤ D₃ * ‖x‖ ^ (m - 2)))
    {x : EuclideanSpace ℝ (Fin d)} (γ : CovParam d lamMin lamMax)
    (hx_2R : 2 * R ≤ ‖x‖) (hx_seg : max 4 (16 * lamMax * R₀) ≤ ‖x‖)
    (hx_cone_exp : Real.exp (4 / R₀) ≤ ‖x‖)
    (hx_cone_mid : (4 * (2 : ℝ) ^ (1 - m) * D₂ * Real.sqrt lamMax) ^ (1 / (1 - m)) ≤ ‖x‖)
    (hx_cone_last : 8 * (2 : ℝ) ^ (2 - m) * D₃ * lamMax / (d₂ * Real.sqrt lamMin) ≤ ‖x‖)
    (hx_geR : R ≤ ‖x‖)
    (G : EuclideanSpace ℝ (Fin d) → ℝ)
    (hG_def : G = fun ξ ↦ α * ⟪∇ U x, Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ⟫_ℝ *
      (rwmAcceptProb U x (x + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ) - 1))
    (hint_G : Integrable G (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (h_G_Cx_pt : ∀ ξ ∈ ({ξ : EuclideanSpace ℝ (Fin d) | ‖ξ‖ ^ 2 ≤ R₀ * Real.log ‖x‖} : Set _),
      G ξ ≤ C_lin_neg * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2)
    (h_tail_G : ∫ ξ in ({ξ : EuclideanSpace ℝ (Fin d) | ‖ξ‖ ^ 2 ≤ R₀ * Real.log ‖x‖} : Set _)ᶜ,
      G ξ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤ α ^ 2 * ‖x‖ ^ (2 * (m - 1))) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let I_sq : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2 ∂μ
    let b_ball : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2) *
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))).toReal
    let b_lo : ℝ := (1 / 16) * lamMin * d₂ ^ 2 * b_ball
    ∫ ξ, G ξ ∂μ ≤
      C_lin_neg * I_sq * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) + α ^ 2 * ‖x‖ ^ (2 * (m - 1)) -
        b_lo * α * ‖x‖ ^ (2 * (m - 1)) := by
  intro μ I_sq b_ball b_lo
  have hx_pos : 0 < ‖x‖ := by linarith [(le_max_left 4 (16 * lamMax * R₀)).trans hx_seg]
  let C_x : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ‖ξ‖ ^ 2 ≤ R₀ * Real.log ‖x‖}
  have hC_meas : MeasurableSet C_x := measurableSet_le (by fun_prop) measurable_const
  let w_x : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) (∇ U x)
  have hgrad_lb : d₂ * ‖x‖ ^ (m - 1) ≤ ‖∇ U x‖ := (hb x hx_geR).2.1.1
  have hw_lb : Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1) ≤ ‖w_x‖ := by
    calc
      Real.sqrt lamMin * d₂ * ‖x‖ ^ (m - 1) = Real.sqrt lamMin * (d₂ * ‖x‖ ^ (m - 1)) := by ring
      _ ≤ Real.sqrt lamMin * ‖∇ U x‖ := by gcongr
      _ ≤ ‖w_x‖ := (γ.norm_sqrt_clm_bounds hmin (∇ U x)).1
  have hw_pos : 0 < ‖w_x‖ := lt_of_lt_of_le (by positivity) hw_lb
  let v_x : EuclideanSpace ℝ (Fin d) := ‖w_x‖⁻¹ • w_x
  have hv_norm : ‖v_x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have hw_eq : w_x = ‖w_x‖ • v_x := by
    rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
  let B_x : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall ((3 / 2 : ℝ) • v_x) (1 / 8)
  have hB_meas : MeasurableSet B_x := measurableSet_closedBall
  have hB_norm2 : ∀ ξ ∈ B_x, ‖ξ‖ ≤ 2 := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_eq_norm] at hξ
    calc
      ‖ξ‖ = ‖(ξ - (3 / 2 : ℝ) • v_x) + (3 / 2 : ℝ) • v_x‖ := by abel_nf
      _ ≤ ‖ξ - (3 / 2 : ℝ) • v_x‖ + ‖(3 / 2 : ℝ) • v_x‖ := norm_add_le _ _
      _ ≤ 1 / 8 + (3 / 2 : ℝ) * ‖v_x‖ := by
          gcongr; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ = 13 / 8 := by rw [hv_norm]; norm_num
      _ ≤ 2 := by norm_num
  have hB_sub : B_x ⊆ C_x := fun ξ hξ ↦ by
    have hlog_ge : 4 / R₀ ≤ Real.log ‖x‖ := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_cone_exp
    have h4_le : 4 ≤ R₀ * Real.log ‖x‖ := by
      calc
        4 = R₀ * (4 / R₀) := by field_simp [hR₀.ne']
        _ ≤ R₀ * Real.log ‖x‖ := mul_le_mul_of_nonneg_left hlog_ge hR₀.le
    calc
      ‖ξ‖ ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith [norm_nonneg ξ]) (hB_norm2 ξ hξ)
      _ = 4 := by norm_num
      _ ≤ R₀ * Real.log ‖x‖ := h4_le
  let d_B : ℝ := (1 / 16) * lamMin * d₂ ^ 2 * α * ‖x‖ ^ (2 * (m - 1))
  have h_G_Bx : ∀ ξ ∈ B_x, G ξ ≤ -d_B := fun ξ hξ ↦ by
    rw [hG_def]
    exact rwm_cone_pointwise_bound hmin hle hU hR₀ hα hd₂ hD₂ hb γ hx_2R hx_seg
      hx_cone_mid hx_cone_last hx_geR v_x ξ hv_norm hw_eq hw_lb (hB_sub hξ) hξ
  have h_G_Cx_full : ∀ ξ ∈ C_x,
      G ξ ≤ C_lin_neg * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 -
        B_x.indicator (fun _ ↦ d_B) ξ := fun ξ hξ ↦ by
    by_cases hξB : ξ ∈ B_x
    · rw [Set.indicator_of_mem hξB, sub_eq_add_neg]
      exact le_add_of_nonneg_of_le
        (mul_nonneg (mul_nonneg (mul_nonneg hC_lin_nn (sq_nonneg _))
          (Real.rpow_nonneg hx_pos.le _)) (sq_nonneg _))
        (h_G_Bx ξ hξB)
    · rw [Set.indicator_of_notMem hξB, sub_zero]
      exact h_G_Cx_pt ξ hξ
  have hint_ind : IntegrableOn (B_x.indicator (fun _ ↦ d_B)) C_x μ :=
    ((integrable_const d_B).indicator hB_meas).integrableOn
  have hint_quad : IntegrableOn
      (fun ξ ↦ C_lin_neg * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2) C_x μ :=
    ((integrable_norm_sq_stdGaussian d).const_mul _).integrableOn
  have hint_maj : IntegrableOn
      (fun ξ ↦ C_lin_neg * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 -
        B_x.indicator (fun _ ↦ d_B) ξ) C_x μ :=
    hint_quad.sub hint_ind
  have h_int_ind : ∫ ξ in C_x, B_x.indicator (fun _ ↦ d_B) ξ ∂μ = μ.real B_x * d_B := by
    rw [setIntegral_indicator hB_meas, inter_eq_self_of_subset_right hB_sub,
      setIntegral_const, smul_eq_mul]
  have h_mono := setIntegral_mono_on hint_G.integrableOn hint_maj hC_meas h_G_Cx_full
  rw [integral_sub hint_quad hint_ind, integral_const_mul, h_int_ind] at h_mono
  have h_ball_lb : b_ball ≤ μ.real B_x := (stdGaussian_ball_pos d).2 v_x hv_norm
  have h_int_sq : ∫ ξ in C_x, ‖ξ‖ ^ 2 ∂μ ≤ I_sq :=
    setIntegral_le_integral (μ := μ) (s := C_x) (integrable_norm_sq_stdGaussian d)
      (ae_of_all _ fun _ ↦ sq_nonneg _)
  have h_Cx_G_neg : ∫ ξ in C_x, G ξ ∂μ ≤
      C_lin_neg * I_sq * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) - b_ball * d_B := by
    have hd_B_nn : 0 ≤ d_B := by positivity
    calc
      ∫ ξ in C_x, G ξ ∂μ
        ≤ C_lin_neg * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ∫ ξ in C_x, ‖ξ‖ ^ 2 ∂μ -
            μ.real B_x * d_B := h_mono
      _ ≤ C_lin_neg * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * I_sq - b_ball * d_B := by gcongr
      _ = C_lin_neg * I_sq * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) - b_ball * d_B := by ring
  have hsp := integral_add_compl hC_meas hint_G
  have h_eq : b_ball * d_B = b_lo * α * ‖x‖ ^ (2 * (m - 1)) := by
    dsimp only [b_lo, d_B]; ring
  linarith

private lemma rwm_drift_large_x_bound {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    {d₁ D₁ d₂ D₂ d₃ D₃ r R : ℝ}
    (hb : ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      (d₁ * ‖x‖ ^ m ≤ U x ∧ U x ≤ D₁ * ‖x‖ ^ m) ∧
      (d₂ * ‖x‖ ^ (m - 1) ≤ ‖∇ U x‖ ∧ ‖∇ U x‖ ≤ D₂ * ‖x‖ ^ (m - 1) ∧
        r ≤ ⟪‖∇ U x‖⁻¹ • ∇ U x, ‖x‖⁻¹ • x⟫_ℝ) ∧
      (d₃ * ‖x‖ ^ (m - 2) ≤ potentialHessianFrobNorm U x ∧
        potentialHessianFrobNorm U x ≤ D₃ * ‖x‖ ^ (m - 2)))
    (hd₂ : 0 < d₂) (hD₂ : 0 < D₂) (hD₃ : 0 < D₃) (hR : 0 < R) :
    ∃ (C_err b_lo : ℝ), 0 < C_err ∧ 0 < b_lo ∧
      ∀ α : ℝ, 0 < α →
        ∃ r_α : ℝ, max R 2 ≤ r_α ∧
          ∀ (x : EuclideanSpace ℝ (Fin d)) (γ : CovParam d lamMin lamMax),
            r_α ≤ ‖x‖ →
            ((∫ z, Real.exp (α * U z)
                  ∂rwmKernel U hU.contDiff.continuous.measurable (γ, x)) -
                Real.exp (α * U x)) / Real.exp (α * U x) ≤
              C_err * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) ∧
            (0 < d →
              ((∫ z, Real.exp (α * U z)
                    ∂rwmKernel U hU.contDiff.continuous.measurable (γ, x)) -
                  Real.exp (α * U x)) / Real.exp (α * U x) ≤
                (-b_lo * α + C_err * α ^ 2) * ‖x‖ ^ (2 * (m - 1))) := by
  have hmax_pos : 0 < lamMax := lt_of_lt_of_le hmin hle
  obtain ⟨L, hL⟩ := hU.lipschitzWith
  let R₀ : ℝ := 16 * (1 - m) + 8
  have hR₀ : 0 < R₀ := by linarith [hU.m_mem.2]
  let I_sq : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  have hI_sq_nn : 0 ≤ I_sq := integral_nonneg fun _ ↦ sq_nonneg _
  let I_q : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d),
    Real.exp ((1 / 4 : ℝ) * ‖ξ‖ ^ 2) ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  have hI_q_nn : 0 ≤ I_q := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let C_tay : ℝ := 2 ^ (2 * (1 - m)) * lamMax * D₂ ^ 2 +
    (1 / 2) * 2 ^ (2 * (1 - m)) * lamMax * D₃
  let C_lin_neg : ℝ := (1 / 2) * 2 ^ (2 * (1 - m)) * lamMax * D₃
  let C_err : ℝ := C_tay * I_sq + C_lin_neg * I_sq + 2
  have hC_err_pos : 0 < C_err := by positivity
  let b_ball : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2) *
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))).toReal
  have hb_ball_pos : 0 < b_ball := (stdGaussian_ball_pos d).1
  let b_lo : ℝ := (1 / 16) * lamMin * d₂ ^ 2 * b_ball
  have hb_lo_pos : 0 < b_lo := by positivity
  refine ⟨C_err, b_lo, hC_err_pos, hb_lo_pos, fun α hα ↦ ?_⟩
  obtain ⟨r_tay, _, hr_tay⟩ :=
    exists_r_taylor_threshold m R₀ D₂ lamMax α hU.m_mem hR₀ hD₂ hmax_pos hα
  let c_tail : ℝ := |α - 1| * (L : ℝ) * Real.sqrt lamMax
  let M_tail : ℝ := Real.exp (2 * c_tail ^ 2) * I_q +
    Real.exp (2 * (1 : ℝ) ^ 2) * I_q * (α * D₂ * Real.sqrt lamMax)
  let M_lin_tail : ℝ := Real.exp (2 * (1 : ℝ) ^ 2) * I_q * (α * D₂ * Real.sqrt lamMax)
  let r_tail : ℝ := max 1 (max M_tail M_lin_tail / α ^ 2)
  let r_cone : ℝ := max 1 (max (Real.exp (4 / R₀))
    (max ((4 * 2 ^ (1 - m) * D₂ * Real.sqrt lamMax) ^ (1 / (1 - m)))
      (8 * 2 ^ (2 - m) * D₃ * lamMax / (d₂ * Real.sqrt lamMin))))
  let r_α : ℝ := max (max (max (2 * R) 4) (max (16 * lamMax * R₀) (2 * α ^ (-(1 / m)))))
    (max (max r_tay r_tail) r_cone)
  have hr_α_ge : max R 2 ≤ r_α := by
    refine max_le ?_ ?_
    · exact le_trans (by linarith)
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    · exact le_trans (by norm_num)
        (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  refine ⟨r_α, hr_α_ge, fun x γ hx ↦ ?_⟩
  have hx_L : max (max (2 * R) 4) (max (16 * lamMax * R₀) (2 * α ^ (-(1 / m)))) ≤ ‖x‖ :=
    (le_max_left _ _).trans hx
  have hx_R : max (max r_tay r_tail) r_cone ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hx_2R : 2 * R ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hx_L)
  have hx_seg : max 4 (16 * lamMax * R₀) ≤ ‖x‖ :=
    max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hx_L))
      ((le_max_left _ _).trans ((le_max_right _ _).trans hx_L))
  have hx_alpha : 2 * α ^ (-(1 / m)) ≤ ‖x‖ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hx_L)
  have hx_tay : r_tay ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hx_R)
  have hx_tail : r_tail ≤ ‖x‖ := (le_max_right _ _).trans ((le_max_left _ _).trans hx_R)
  have hx_cone : r_cone ≤ ‖x‖ := (le_max_right _ _).trans hx_R
  have hx_cone_exp : Real.exp (4 / R₀) ≤ ‖x‖ := by
    dsimp only [r_cone] at hx_cone
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hx_cone)
  have hx_cone_mid :
      (4 * (2 : ℝ) ^ (1 - m) * D₂ * Real.sqrt lamMax) ^ (1 / (1 - m)) ≤ ‖x‖ := by
    dsimp only [r_cone] at hx_cone
    exact (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx_cone))
  have hx_cone_last : 8 * (2 : ℝ) ^ (2 - m) * D₃ * lamMax / (d₂ * Real.sqrt lamMin) ≤ ‖x‖ := by
    dsimp only [r_cone] at hx_cone
    exact (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hx_cone))
  have hx_geR : R ≤ ‖x‖ := by linarith
  have hx_pos : 0 < ‖x‖ := by linarith [(le_max_left 4 (16 * lamMax * R₀)).trans hx_seg]
  have hx_ge1 : 1 ≤ ‖x‖ := by linarith
  have hx_u1 :
      α * D₂ * (‖x‖ / 2) ^ (m - 1) * Real.sqrt lamMax * Real.sqrt (R₀ * Real.log ‖x‖) ≤ 1 :=
    hr_tay ‖x‖ hx_tay
  have hint_rwm := integrable_exp_mul_potential_rwmKernel hmin U hL α γ x
  have hmeas_W : Measurable fun z ↦ Real.exp (α * U z) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hU.contDiff.continuous.measurable)
  rw [integral_rwmKernel_eq_add_stdGaussian U hU.contDiff.continuous.measurable γ x hint_rwm
    hmeas_W, add_sub_cancel_left]
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun ξ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ
  let C_x : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ‖ξ‖ ^ 2 ≤ R₀ * Real.log ‖x‖}
  have hC_meas : MeasurableSet C_x := measurableSet_le (by fun_prop) measurable_const
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    (Real.exp (α * (U (x + h ξ) - U x)) - 1) * rwmAcceptProb U x (x + h ξ)
  let A_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    α * ⟪∇ U x, h ξ⟫_ℝ * rwmAcceptProb U x (x + h ξ)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    α * ⟪∇ U x, h ξ⟫_ℝ * (rwmAcceptProb U x (x + h ξ) - 1)
  have hF_eq :
      ((∫ ξ, (Real.exp (α * U (x + h ξ)) - Real.exp (α * U x)) *
          rwmAcceptProb U x (x + h ξ) ∂μ) / Real.exp (α * U x)) =
        ∫ ξ, F ξ ∂μ := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F]
    have hrew : Real.exp (α * U (x + h ξ)) - Real.exp (α * U x) =
        Real.exp (α * U x) * (Real.exp (α * (U (x + h ξ) - U x)) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    rw [hrew]
    field_simp [(Real.exp_pos (α * U x)).ne']
  rw [hF_eq]
  have hcont_h : Continuous h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1)).continuous
  have hacc_meas : Measurable fun ξ ↦ rwmAcceptProb U x (x + h ξ) :=
    (Real.continuous_exp.measurable.comp (measurable_const.sub
      (hU.contDiff.continuous.measurable.comp
        (measurable_const_add x |>.comp hcont_h.measurable)))).min measurable_const
  have hF_meas : Measurable F :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul
      ((hU.contDiff.continuous.measurable.comp
        (measurable_const_add x |>.comp hcont_h.measurable)).sub
          measurable_const))).sub measurable_const).mul hacc_meas
  have hA_meas : Measurable A_fn :=
    (measurable_const.mul ((Continuous.inner continuous_const hcont_h).measurable)).mul hacc_meas
  have hint_F : Integrable F μ := by
    refine ((integrable_exp_mul_norm_stdGaussian d
        (|α| * (L : ℝ) * Real.sqrt lamMax)).const_mul 2).mono
      hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [F]
    have hdiff : |U (x + h ξ) - U x| ≤ (L : ℝ) * ‖h ξ‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul (x + h ξ) x
    have hhh : ‖h ξ‖ ≤ Real.sqrt lamMax * ‖ξ‖ := (γ.norm_sqrt_clm_bounds hmin ξ).2
    have hexp_le : Real.exp (α * (U (x + h ξ) - U x)) ≤
        Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) := by
      refine Real.exp_le_exp.mpr ?_
      calc
        α * (U (x + h ξ) - U x) ≤ |α * (U (x + h ξ) - U x)| := le_abs_self _
        _ = |α| * |U (x + h ξ) - U x| := abs_mul _ _
        _ ≤ |α| * ((L : ℝ) * (Real.sqrt lamMax * ‖ξ‖)) := by gcongr; exact hdiff.trans (by gcongr)
        _ = |α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖ := by ring
    have h1_le : 1 ≤ Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) :=
      Real.one_le_exp (by positivity)
    have hacc1 : |rwmAcceptProb U x (x + h ξ)| ≤ 1 := abs_le.mpr
      ⟨by linarith [rwmAcceptProb_nonneg U x (x + h ξ)], rwmAcceptProb_le_one U x (x + h ξ)⟩
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (by positivity)]
    calc
      |Real.exp (α * (U (x + h ξ) - U x)) - 1| * |rwmAcceptProb U x (x + h ξ)|
        ≤ (Real.exp (α * (U (x + h ξ) - U x)) + 1) * 1 := by
            gcongr; exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos _), abs_one])
      _ ≤ 2 * Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) := by linarith
  have hint_lin : Integrable (fun ξ ↦ α * ⟪∇ U x, h ξ⟫_ℝ) μ := by
    have hq := (integrable_norm_sq_stdGaussian d).add (integrable_const (1 : ℝ))
    refine (hq.const_mul (α * ‖∇ U x‖ * Real.sqrt lamMax)).mono
      ((Continuous.inner continuous_const hcont_h).const_mul α).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.add_apply]
    have hhh : ‖h ξ‖ ≤ Real.sqrt lamMax * ‖ξ‖ := (γ.norm_sqrt_clm_bounds hmin ξ).2
    have hsq : ‖ξ‖ ≤ ‖ξ‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖ξ‖ - 1)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hα,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) zero_le_one))]
    calc
      α * |⟪∇ U x, h ξ⟫_ℝ|
        ≤ α * (‖∇ U x‖ * (Real.sqrt lamMax * ‖ξ‖)) := by
            gcongr; exact (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = α * ‖∇ U x‖ * Real.sqrt lamMax * ‖ξ‖ := by ring
      _ ≤ α * ‖∇ U x‖ * Real.sqrt lamMax * (‖ξ‖ ^ 2 + 1) := by gcongr
  have hint_A : Integrable A_fn μ := by
    refine hint_lin.norm.mono hA_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hacc1 : |rwmAcceptProb U x (x + h ξ)| ≤ 1 := abs_le.mpr
      ⟨by linarith [rwmAcceptProb_nonneg U x (x + h ξ)], rwmAcceptProb_le_one U x (x + h ξ)⟩
    dsimp only [A_fn]
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_of_le_one_right (abs_nonneg (α * ⟪∇ U x, h ξ⟫_ℝ)) hacc1
  have hint_FA : Integrable (fun ξ ↦ F ξ - A_fn ξ) μ := hint_F.sub hint_A
  have h_lin0 : ∫ ξ, α * ⟪∇ U x, h ξ⟫_ℝ ∂μ = 0 := by
    rw [integral_const_mul, stdGaussian_inner_linear_eq_zero, mul_zero]
  have hG_eq : G = fun ξ ↦ A_fn ξ - α * ⟪∇ U x, h ξ⟫_ℝ := by ext ξ; dsimp only [G, A_fn]; ring
  have hint_G : Integrable G μ := by rw [hG_eq]; exact hint_A.sub hint_lin
  have hF_split : ∫ ξ, F ξ ∂μ = ∫ ξ, (F ξ - A_fn ξ) ∂μ + ∫ ξ, G ξ ∂μ := by
    rw [hG_eq, integral_sub hint_A hint_lin, h_lin0, sub_zero, integral_sub hint_F hint_A]; ring
  have h_tail_rpow : ‖x‖ ^ (-(R₀ / 8)) = ‖x‖ ^ (2 * (m - 1)) * ‖x‖⁻¹ := by
    have h1 : -(R₀ / 8) = 2 * (m - 1) + (-1 : ℝ) := by dsimp only [R₀]; ring
    rw [h1, Real.rpow_add hx_pos, Real.rpow_neg_one]
  have hgrad_le_D₂ : ‖∇ U x‖ ≤ D₂ := by
    have h1 := (hb x hx_geR).2.1.2.1
    have h2 : ‖x‖ ^ (m - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx_ge1 (by linarith [hU.m_mem.2])
    nlinarith
  have h_F_pt_tail : ∀ ξ, F ξ ≤ Real.exp (c_tail * ‖ξ‖) := fun ξ ↦ by
    dsimp only [F]
    by_cases hUle : U (x + h ξ) ≤ U x
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith))))
          (rwmAcceptProb_nonneg _ _ _)).trans (Real.exp_pos _).le
    · push Not at hUle
      have hacc_eq : rwmAcceptProb U x (x + h ξ) = Real.exp (U x - U (x + h ξ)) := by
        rw [rwmAcceptProb_def, min_eq_left (Real.exp_le_one_iff.mpr (by linarith))]
      rw [hacc_eq, sub_mul, ← Real.exp_add]
      have h_le1 : Real.exp (α * (U (x + h ξ) - U x) + (U x - U (x + h ξ))) -
          1 * Real.exp (U x - U (x + h ξ)) ≤ Real.exp ((α - 1) * (U (x + h ξ) - U x)) := by
        have hpos : 0 ≤ Real.exp (U x - U (x + h ξ)) := (Real.exp_pos _).le
        rw [show α * (U (x + h ξ) - U x) + (U x - U (x + h ξ)) =
          (α - 1) * (U (x + h ξ) - U x) by ring]
        linarith
      refine h_le1.trans (Real.exp_le_exp.mpr ?_)
      have hdiff : |U (x + h ξ) - U x| ≤ (L : ℝ) * ‖h ξ‖ := by
        simpa [Real.dist_eq, dist_eq_norm] using hL.dist_le_mul (x + h ξ) x
      have hhh : ‖h ξ‖ ≤ Real.sqrt lamMax * ‖ξ‖ := (γ.norm_sqrt_clm_bounds hmin ξ).2
      calc
        (α - 1) * (U (x + h ξ) - U x) ≤ |(α - 1) * (U (x + h ξ) - U x)| := le_abs_self _
        _ = |α - 1| * |U (x + h ξ) - U x| := abs_mul _ _
        _ ≤ |α - 1| * ((L : ℝ) * (Real.sqrt lamMax * ‖ξ‖)) := by
            gcongr; exact hdiff.trans (by gcongr)
        _ = c_tail * ‖ξ‖ := by dsimp only [c_tail]; ring
  have h_lin_exp (ξ : EuclideanSpace ℝ (Fin d)) :
      α * |⟪∇ U x, h ξ⟫_ℝ| ≤ (α * D₂ * Real.sqrt lamMax) * Real.exp (1 * ‖ξ‖) := by
    have hhh : ‖h ξ‖ ≤ Real.sqrt lamMax * ‖ξ‖ := (γ.norm_sqrt_clm_bounds hmin ξ).2
    have hex : ‖ξ‖ ≤ Real.exp (1 * ‖ξ‖) := by rw [one_mul]; linarith [Real.add_one_le_exp ‖ξ‖]
    calc
      α * |⟪∇ U x, h ξ⟫_ℝ| ≤ α * (‖∇ U x‖ * (Real.sqrt lamMax * ‖ξ‖)) := by
          gcongr; exact (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ ≤ α * (D₂ * (Real.sqrt lamMax * Real.exp (1 * ‖ξ‖))) := by gcongr
      _ = (α * D₂ * Real.sqrt lamMax) * Real.exp (1 * ‖ξ‖) := by ring
  have hC_compl_eq : C_xᶜ = {ξ : EuclideanSpace ℝ (Fin d) | R₀ * Real.log ‖x‖ < ‖ξ‖ ^ 2} := by
    ext ξ; simp [C_x]
  have h_tail_FA : ∫ ξ in C_xᶜ, (F ξ - A_fn ξ) ∂μ ≤ α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by
    have h_pt : ∀ ξ : EuclideanSpace ℝ (Fin d),
        F ξ - A_fn ξ ≤ Real.exp (c_tail * ‖ξ‖) +
          (α * D₂ * Real.sqrt lamMax) * Real.exp (1 * ‖ξ‖) := fun ξ ↦ by
      have hA_le : -A_fn ξ ≤ (α * D₂ * Real.sqrt lamMax) * Real.exp (1 * ‖ξ‖) := by
        have h1 : -A_fn ξ ≤ |A_fn ξ| := neg_le_abs _
        have hacc1 : |rwmAcceptProb U x (x + h ξ)| ≤ 1 := abs_le.mpr
          ⟨by linarith [rwmAcceptProb_nonneg U x (x + h ξ)], rwmAcceptProb_le_one U x (x + h ξ)⟩
        have h2 : |A_fn ξ| ≤ α * |⟪∇ U x, h ξ⟫_ℝ| := by
          dsimp only [A_fn]; rw [abs_mul, abs_mul, abs_of_pos hα]
          exact mul_le_of_le_one_right (by positivity) hacc1
        exact h1.trans (h2.trans (h_lin_exp ξ))
      linarith [h_F_pt_tail ξ]
    have hint_maj : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (c_tail * ‖ξ‖) + (α * D₂ * Real.sqrt lamMax) * Real.exp (1 * ‖ξ‖)) μ :=
      (integrable_exp_mul_norm_stdGaussian d c_tail).add
        ((integrable_exp_mul_norm_stdGaussian d 1).const_mul _)
    have h_mono := setIntegral_mono_on hint_FA.integrableOn hint_maj.integrableOn
      hC_meas.compl fun ξ _ ↦ h_pt ξ
    have h_add_maj :
        ∫ ξ in C_xᶜ, (Real.exp (c_tail * ‖ξ‖) +
            (α * D₂ * Real.sqrt lamMax) * Real.exp (1 * ‖ξ‖)) ∂μ =
          (∫ ξ in C_xᶜ, Real.exp (c_tail * ‖ξ‖) ∂μ) +
            (α * D₂ * Real.sqrt lamMax) * ∫ ξ in C_xᶜ, Real.exp (1 * ‖ξ‖) ∂μ := by
      rw [integral_add (integrable_exp_mul_norm_stdGaussian d c_tail).integrableOn
        ((integrable_exp_mul_norm_stdGaussian d 1).const_mul _).integrableOn, integral_const_mul]
    rw [h_add_maj] at h_mono
    have ht1 : ∫ ξ in C_xᶜ, Real.exp (c_tail * ‖ξ‖) ∂μ ≤
        Real.exp (2 * c_tail ^ 2) * I_q * ‖x‖ ^ (-(R₀ / 8)) := by
      rw [hC_compl_eq]
      exact setIntegral_exp_mul_norm_tail_le d (R₀ := R₀) (c := c_tail) hx_ge1
    have ht2 : ∫ ξ in C_xᶜ, Real.exp (1 * ‖ξ‖) ∂μ ≤
        Real.exp (2 * (1 : ℝ) ^ 2) * I_q * ‖x‖ ^ (-(R₀ / 8)) := by
      rw [hC_compl_eq]
      exact setIntegral_exp_mul_norm_tail_le d (R₀ := R₀) (c := 1) hx_ge1
    have hM : M_tail ≤ α ^ 2 * ‖x‖ := by
      have h1' : max M_tail M_lin_tail / α ^ 2 ≤ ‖x‖ := (le_max_right _ _).trans hx_tail
      have h1'' : M_tail ≤ max M_tail M_lin_tail := le_max_left _ _
      rw [div_le_iff₀ (sq_pos_of_pos hα)] at h1'
      linarith
    calc
      ∫ ξ in C_xᶜ, (F ξ - A_fn ξ) ∂μ
        ≤ Real.exp (2 * c_tail ^ 2) * I_q * ‖x‖ ^ (-(R₀ / 8)) +
            (α * D₂ * Real.sqrt lamMax) *
              (Real.exp (2 * (1 : ℝ) ^ 2) * I_q * ‖x‖ ^ (-(R₀ / 8))) :=
            h_mono.trans (add_le_add ht1 (mul_le_mul_of_nonneg_left ht2 (by positivity)))
      _ = M_tail * ‖x‖ ^ (-(R₀ / 8)) := by dsimp only [M_tail]; ring
      _ = (M_tail * ‖x‖⁻¹) * ‖x‖ ^ (2 * (m - 1)) := by rw [h_tail_rpow]; ring
      _ ≤ (α ^ 2 * ‖x‖ * ‖x‖⁻¹) * ‖x‖ ^ (2 * (m - 1)) := by gcongr
      _ = α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by
          rw [mul_assoc (α ^ 2), mul_inv_cancel₀ hx_pos.ne', mul_one]
  have h_Cx_FA : ∫ ξ in C_x, (F ξ - A_fn ξ) ∂μ ≤ C_tay * I_sq * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by
    have h_pt : ∀ ξ ∈ C_x, F ξ - A_fn ξ ≤ C_tay * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 := by
      intro ξ hξ
      have htay := exp_mul_potential_taylor_bound hmin hle hU hR₀ hα hb γ hx_2R hx_seg
        hx_alpha hx_u1 hξ
      have hrew : F ξ - A_fn ξ =
          (Real.exp (α * (U (x + h ξ) - U x)) - 1 - α * ⟪∇ U x, h ξ⟫_ℝ) *
            rwmAcceptProb U x (x + h ξ) := by dsimp only [F, A_fn]; ring
      rw [hrew]
      calc
        _ ≤ |Real.exp (α * (U (x + h ξ) - U x)) - 1 - α * ⟪∇ U x, h ξ⟫_ℝ| * 1 :=
            mul_le_mul (le_abs_self _) (rwmAcceptProb_le_one _ _ _) (rwmAcceptProb_nonneg _ _ _)
              (abs_nonneg _)
        _ ≤ C_tay * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 := by rw [mul_one]; exact htay
    have h_int_sq : ∫ ξ in C_x, ‖ξ‖ ^ 2 ∂μ ≤ I_sq :=
      setIntegral_le_integral (μ := μ) (s := C_x) (integrable_norm_sq_stdGaussian d)
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    calc
      ∫ ξ in C_x, (F ξ - A_fn ξ) ∂μ
        ≤ ∫ ξ in C_x, C_tay * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 ∂μ :=
            setIntegral_mono_on hint_FA.integrableOn
              ((integrable_norm_sq_stdGaussian d).const_mul _).integrableOn hC_meas h_pt
      _ = C_tay * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ∫ ξ in C_x, ‖ξ‖ ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ C_tay * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * I_sq :=
          mul_le_mul_of_nonneg_left h_int_sq (by positivity)
      _ = C_tay * I_sq * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by ring
  have h_FA_total :
      ∫ ξ, (F ξ - A_fn ξ) ∂μ ≤ (C_tay * I_sq + 1) * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by
    have hsp := integral_add_compl hC_meas hint_FA
    linarith
  have h_tail_G : ∫ ξ in C_xᶜ, G ξ ∂μ ≤ α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by
    have h_pt : ∀ ξ : EuclideanSpace ℝ (Fin d),
        G ξ ≤ (α * D₂ * Real.sqrt lamMax) * Real.exp (1 * ‖ξ‖) := fun ξ ↦ by
      dsimp only [G]
      have h1 : |rwmAcceptProb U x (x + h ξ) - 1| ≤ 1 := abs_le.mpr
        ⟨by linarith [rwmAcceptProb_nonneg U x (x + h ξ)],
          by linarith [rwmAcceptProb_le_one U x (x + h ξ)]⟩
      calc
        α * ⟪∇ U x, h ξ⟫_ℝ * (rwmAcceptProb U x (x + h ξ) - 1)
          ≤ |α * ⟪∇ U x, h ξ⟫_ℝ * (rwmAcceptProb U x (x + h ξ) - 1)| := le_abs_self _
        _ = α * |⟪∇ U x, h ξ⟫_ℝ| * |rwmAcceptProb U x (x + h ξ) - 1| := by
            rw [abs_mul, abs_mul, abs_of_pos hα]
        _ ≤ (α * D₂ * Real.sqrt lamMax) * Real.exp (1 * ‖ξ‖) * 1 :=
            mul_le_mul (h_lin_exp ξ) h1 (abs_nonneg _) (by positivity)
        _ = (α * D₂ * Real.sqrt lamMax) * Real.exp (1 * ‖ξ‖) := mul_one _
    have h_mono := setIntegral_mono_on hint_G.integrableOn
      ((integrable_exp_mul_norm_stdGaussian d 1).const_mul _).integrableOn
      hC_meas.compl fun ξ _ ↦ h_pt ξ
    rw [integral_const_mul] at h_mono
    have ht2 : ∫ ξ in C_xᶜ, Real.exp (1 * ‖ξ‖) ∂μ ≤
        Real.exp (2 * (1 : ℝ) ^ 2) * I_q * ‖x‖ ^ (-(R₀ / 8)) := by
      rw [hC_compl_eq]
      exact setIntegral_exp_mul_norm_tail_le d (R₀ := R₀) (c := 1) hx_ge1
    have hM : M_lin_tail ≤ α ^ 2 * ‖x‖ := by
      have h1' : max M_tail M_lin_tail / α ^ 2 ≤ ‖x‖ := (le_max_right _ _).trans hx_tail
      have h1'' : M_lin_tail ≤ max M_tail M_lin_tail := le_max_right _ _
      rw [div_le_iff₀ (sq_pos_of_pos hα)] at h1'
      linarith
    calc
      ∫ ξ in C_xᶜ, G ξ ∂μ
        ≤ (α * D₂ * Real.sqrt lamMax) *
            (Real.exp (2 * (1 : ℝ) ^ 2) * I_q * ‖x‖ ^ (-(R₀ / 8))) :=
            h_mono.trans (mul_le_mul_of_nonneg_left ht2 (by positivity))
      _ = M_lin_tail * ‖x‖ ^ (-(R₀ / 8)) := by dsimp only [M_lin_tail]; ring
      _ = (M_lin_tail * ‖x‖⁻¹) * ‖x‖ ^ (2 * (m - 1)) := by rw [h_tail_rpow]; ring
      _ ≤ (α ^ 2 * ‖x‖ * ‖x‖⁻¹) * ‖x‖ ^ (2 * (m - 1)) := by gcongr
      _ = α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by
          rw [mul_assoc (α ^ 2), mul_inv_cancel₀ hx_pos.ne', mul_one]
  have h_G_Cx_pt : ∀ ξ ∈ C_x, G ξ ≤ C_lin_neg * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 :=
    fun ξ hξ ↦ rwm_cx_reject_bound hmin hle hU hR₀ hα hD₃ hb γ hx_2R hx_seg hx_alpha hξ
  constructor
  · have h_int_sq : ∫ ξ in C_x, ‖ξ‖ ^ 2 ∂μ ≤ I_sq :=
      setIntegral_le_integral (μ := μ) (s := C_x) (integrable_norm_sq_stdGaussian d)
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    have h_Cx_G : ∫ ξ in C_x, G ξ ∂μ ≤ C_lin_neg * I_sq * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by
      calc
        ∫ ξ in C_x, G ξ ∂μ
          ≤ ∫ ξ in C_x, C_lin_neg * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 ∂μ :=
              setIntegral_mono_on hint_G.integrableOn
                ((integrable_norm_sq_stdGaussian d).const_mul _).integrableOn hC_meas h_G_Cx_pt
        _ = C_lin_neg * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ∫ ξ in C_x, ‖ξ‖ ^ 2 ∂μ :=
            integral_const_mul _ _
        _ ≤ C_lin_neg * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * I_sq :=
            mul_le_mul_of_nonneg_left h_int_sq (by positivity)
        _ = C_lin_neg * I_sq * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by ring
    have h_G_total : ∫ ξ, G ξ ∂μ ≤ (C_lin_neg * I_sq + 1) * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by
      have hsp := integral_add_compl hC_meas hint_G
      linarith
    rw [hF_split]
    have hsum : (C_tay * I_sq + 1) * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) +
        (C_lin_neg * I_sq + 1) * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) =
        C_err * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) := by dsimp only [C_err]; ring
    linarith
  · intro _
    have hC_lin_nn : 0 ≤ C_lin_neg :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg zero_le_two _))
        hmax_pos.le) hD₃.le
    have h_G_total := rwm_cone_integral_bound hmin hle hU hR₀ hα hd₂ hD₂ hC_lin_nn hb γ
      hx_2R hx_seg hx_cone_exp hx_cone_mid hx_cone_last hx_geR G rfl hint_G
      h_G_Cx_pt h_tail_G
    rw [hF_split]
    have hsum : (C_tay * I_sq + 1) * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) +
        (C_lin_neg * I_sq * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) + α ^ 2 * ‖x‖ ^ (2 * (m - 1)) -
          b_lo * α * ‖x‖ ^ (2 * (m - 1))) =
        (-b_lo * α + C_err * α ^ 2) * ‖x‖ ^ (2 * (m - 1)) := by
      dsimp only [C_err]; ring
    have h_G_total' : ∫ ξ, G ξ ∂μ ≤
        C_lin_neg * I_sq * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) + α ^ 2 * ‖x‖ ^ (2 * (m - 1)) -
          b_lo * α * ‖x‖ ^ (2 * (m - 1)) := h_G_total
    linarith

end LargeXDrift

/-! ### 3. Simultaneous Lyapunov Drift Lemma (Lemma 13) -/

section LyapunovMain

/-- **Simultaneous Lyapunov drift inequality** for the adaptive Gaussian random-walk Metropolis
kernel family `rwmKernel U hU` on a subexponential potential `U` with `m ∈ (0, 1)`.

With `W^α(x) = exp(α U(x))` and `rwmPhi m K w = (w + K) / (log (w + K)) ^ (2 / m - 2)`, there
exist constants `N ∈ (0, 1/2]`, `K ≥ exp(2 / m - 1)`, and `M_hi, M_lo > 0` such that:
1. For every `α > 1`, there exists `L_hi > 0` with
   `(P_γ W^α)(x) - W^α(x) ≤ M_hi α^(2/m - 1) (α - N) φ_K(W^α(x)) + L_hi` for all `(x, γ)`.
2. For every `α ∈ (0, N)`, there exists `L_lo > 0` with
   `(P_γ W^α)(x) - W^α(x) ≤ M_lo α^(2/m - 1) (α - N) φ_K(W^α(x)) + L_lo` for all `(x, γ)`. -/
theorem lemma_adaptive_rwm_lyap {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m) :
    ∃ (N K M_hi M_lo : ℝ),
      0 < N ∧ N ≤ 1 / 2 ∧ Real.exp (2 / m - 1) ≤ K ∧ 0 < M_hi ∧ 0 < M_lo ∧
        (∀ α : ℝ, 1 < α →
          ∃ L_hi : ℝ, 0 < L_hi ∧
            ∀ (x : EuclideanSpace ℝ (Fin d)) (γ : CovParam d lamMin lamMax),
              Integrable (fun z ↦ Real.exp (α * U z))
                (rwmKernel U hU.contDiff.continuous.measurable (γ, x)) ∧
              (∫ z, Real.exp (α * U z)
                  ∂rwmKernel U hU.contDiff.continuous.measurable (γ, x)) -
                Real.exp (α * U x) ≤
                M_hi * α ^ (2 / m - 1) * (α - N) *
                  rwmPhi m K (Real.exp (α * U x)) + L_hi) ∧
        (∀ α : ℝ, α ∈ Ioo (0 : ℝ) N →
          ∃ L_lo : ℝ, 0 < L_lo ∧
            ∀ (x : EuclideanSpace ℝ (Fin d)) (γ : CovParam d lamMin lamMax),
              Integrable (fun z ↦ Real.exp (α * U z))
                (rwmKernel U hU.contDiff.continuous.measurable (γ, x)) ∧
              (∫ z, Real.exp (α * U z)
                  ∂rwmKernel U hU.contDiff.continuous.measurable (γ, x)) -
                Real.exp (α * U x) ≤
                M_lo * α ^ (2 / m - 1) * (α - N) *
                  rwmPhi m K (Real.exp (α * U x)) + L_lo) := by
  obtain ⟨L, hL⟩ := hU.lipschitzWith
  obtain ⟨d₁, D₁, d₂, D₂, d₃, D₃, r, R, hd₁, hD₁, hd₂, hD₂, _, hD₃, _, hR, hb⟩ := hU.exists_bounds
  obtain ⟨C_err, b_lo, hC_err, hb_lo, h_large⟩ :=
    rwm_drift_large_x_bound hmin hle hU hb hd₂ hD₂ hD₃ hR
  let K : ℝ := Real.exp (2 / m - 1) + 2
  have hK_ge_exp : Real.exp (2 / m - 1) ≤ K := by linarith
  have hK_ge2 : 2 ≤ K := by linarith [Real.exp_pos (2 / m - 1)]
  have hK_nn : 0 ≤ K := by linarith
  let N : ℝ := min (1 / 2) (b_lo / (2 * C_err))
  have hN_pos : 0 < N := lt_min (by norm_num) (by positivity)
  have hN_le_half : N ≤ 1 / 2 := min_le_left _ _
  have hN_le_ratio : N ≤ b_lo / (2 * C_err) := min_le_right _ _
  let M_hi : ℝ := 2 * C_err * (2 * D₁) ^ (2 / m - 2)
  let M_lo : ℝ := (1 / 2) * C_err * d₁ ^ (2 / m - 2)
  have hM_hi_pos : 0 < M_hi := by positivity
  have hM_lo_pos : 0 < M_lo := by positivity
  refine ⟨N, K, M_hi, M_lo, hN_pos, hN_le_half, hK_ge_exp, hM_hi_pos, hM_lo_pos, ?_, ?_⟩
  · intro α hα1
    have hα_pos : 0 < α := lt_trans zero_lt_one hα1
    obtain ⟨r_α, hr_α, h_lx⟩ := h_large α hα_pos
    let r_K : ℝ := (max 1 (Real.log K / (α * d₁))) ^ (1 / m)
    let r_cut : ℝ := max r_α r_K
    obtain ⟨L_ball, hL_ball, h_ball⟩ := compact_ball_rwm_drift_bound hmin hU α r_cut
    refine ⟨L_ball, hL_ball, fun x γ ↦ ?_⟩
    refine ⟨integrable_exp_mul_potential_rwmKernel hmin U hL α γ x, ?_⟩
    by_cases hx_cut : r_cut ≤ ‖x‖
    · have hx_rα : r_α ≤ ‖x‖ := (le_max_left _ _).trans hx_cut
      have hx_rK : r_K ≤ ‖x‖ := (le_max_right _ _).trans hx_cut
      have hx_geR : R ≤ ‖x‖ := le_trans (le_max_left R 2) (hr_α.trans hx_rα)
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR hx_geR
      have hK_le_W : K ≤ Real.exp (α * U x) := by
        have hp := Real.rpow_le_rpow (by positivity) hx_rK hU.m_mem.1.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hU.m_mem.1.ne', Real.rpow_one]
          at hp
        have h1 : Real.log K / (α * d₁) ≤ ‖x‖ ^ m := (le_max_right _ _).trans hp
        have h2' : Real.log K ≤ ‖x‖ ^ m * (α * d₁) := (div_le_iff₀ (by positivity)).mp h1
        have h2 : Real.log K ≤ α * d₁ * ‖x‖ ^ m := by linarith
        have h3 : Real.log K ≤ α * U x := h2.trans (by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x hx_geR).1.1 hα_pos.le)
        calc
          K = Real.exp (Real.log K) := (Real.exp_log (by linarith)).symm
          _ ≤ Real.exp (α * U x) := Real.exp_le_exp.mpr h3
      have h_rel := (h_lx x γ hx_rα).1
      have hW_pos : 0 < Real.exp (α * U x) := Real.exp_pos _
      have h_drift :
          (∫ z, Real.exp (α * U z) ∂rwmKernel U hU.contDiff.continuous.measurable (γ, x)) -
              Real.exp (α * U x) ≤
            C_err * α ^ 2 * (Real.exp (α * U x) * ‖x‖ ^ (2 * (m - 1))) := by
        have h1 := (div_le_iff₀ hW_pos).mp h_rel
        linarith
      have h_phi := exp_mul_rpow_le_rwmPhi hU.m_mem hD₁ hα_pos hx_pos hK_ge2 hK_le_W
        (hb x hx_geR).1.2
      have hα_pow : α ^ 2 * α ^ (2 / m - 2) = α ^ (2 / m - 1) * α := by
        rw [← Real.rpow_natCast α 2, ← Real.rpow_add hα_pos,
          show ((2 : ℕ) : ℝ) + (2 / m - 2) = (2 / m - 1) + 1 by ring,
          Real.rpow_add hα_pos, Real.rpow_one]
      have hα_sub : α ≤ 2 * (α - N) := by linarith
      have hphi_nn : 0 ≤ rwmPhi m K (Real.exp (α * U x)) :=
        (rwmPhi_pos hU.m_mem hK_ge_exp hW_pos.le).le
      calc
        (∫ z, Real.exp (α * U z) ∂rwmKernel U hU.contDiff.continuous.measurable (γ, x)) -
            Real.exp (α * U x)
          ≤ C_err * α ^ 2 * ((2 * D₁) ^ (2 / m - 2) * α ^ (2 / m - 2) *
              rwmPhi m K (Real.exp (α * U x))) :=
              h_drift.trans (mul_le_mul_of_nonneg_left h_phi (by positivity))
        _ = C_err * (2 * D₁) ^ (2 / m - 2) * (α ^ 2 * α ^ (2 / m - 2)) *
              rwmPhi m K (Real.exp (α * U x)) := by ring
        _ = C_err * (2 * D₁) ^ (2 / m - 2) * (α ^ (2 / m - 1) * α) *
              rwmPhi m K (Real.exp (α * U x)) := by rw [hα_pow]
        _ ≤ C_err * (2 * D₁) ^ (2 / m - 2) * (α ^ (2 / m - 1) * (2 * (α - N))) *
              rwmPhi m K (Real.exp (α * U x)) := by gcongr
        _ = M_hi * α ^ (2 / m - 1) * (α - N) * rwmPhi m K (Real.exp (α * U x)) := by
              dsimp only [M_hi]; ring
        _ ≤ M_hi * α ^ (2 / m - 1) * (α - N) * rwmPhi m K (Real.exp (α * U x)) + L_ball := by
              linarith
    · push Not at hx_cut
      have h1 := h_ball x γ hx_cut.le
      have hphi_nn : 0 ≤ rwmPhi m K (Real.exp (α * U x)) :=
        (rwmPhi_pos hU.m_mem hK_ge_exp (Real.exp_pos _).le).le
      have h_pos_term :
          0 ≤ M_hi * α ^ (2 / m - 1) * (α - N) * rwmPhi m K (Real.exp (α * U x)) := by
        have : 0 ≤ α - N := by linarith
        positivity
      linarith
  · intro α hα_mem
    have hα_pos : 0 < α := hα_mem.1
    have hα_lt_N : α < N := hα_mem.2
    obtain ⟨r_α, hr_α, h_lx⟩ := h_large α hα_pos
    let r_K : ℝ := (max 1 (Real.log K / (α * d₁))) ^ (1 / m)
    let r_cut : ℝ := max r_α r_K
    obtain ⟨L_ball, hL_ball, h_ball⟩ := compact_ball_rwm_drift_bound hmin hU α r_cut
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max r_cut 1)
    have hB_comp : IsCompact B := isCompact_closedBall 0 (max r_cut 1)
    have hB_ne : B.Nonempty :=
      ⟨0, Metric.mem_closedBall_self (le_trans zero_le_one (le_max_right _ _))⟩
    have hW_cont : Continuous fun x ↦ Real.exp (α * U x) :=
      Real.continuous_exp.comp (continuous_const.mul hU.contDiff.continuous)
    obtain ⟨x_max, _, hx_max⟩ := hB_comp.exists_isMaxOn hB_ne hW_cont.continuousOn
    let M_comp : ℝ := M_lo * α ^ (2 / m - 1) * (N - α) * rwmPhi m K (Real.exp (α * U x_max))
    have hM_comp_nn : 0 ≤ M_comp := by
      have hphi_nn := (rwmPhi_pos hU.m_mem hK_ge_exp (Real.exp_pos (α * U x_max)).le).le
      have : 0 ≤ N - α := by linarith
      positivity
    refine ⟨L_ball + M_comp, by linarith, fun x γ ↦ ?_⟩
    refine ⟨integrable_exp_mul_potential_rwmKernel hmin U hL α γ x, ?_⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      have hx_le : ‖(0 : EuclideanSpace ℝ (Fin 0))‖ ≤ r_cut := by
        simp only [norm_zero]
        exact le_trans (by norm_num) (le_trans (le_max_right R 2) (hr_α.trans (le_max_left _ _)))
      have h1 := h_ball 0 γ hx_le
      have hxB : (0 : EuclideanSpace ℝ (Fin 0)) ∈ B := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
        exact le_trans zero_le_one (le_max_right _ _)
      have hW_le : Real.exp (α * U 0) ≤ Real.exp (α * U x_max) := hx_max hxB
      have hphi_le : rwmPhi m K (Real.exp (α * U 0)) ≤ rwmPhi m K (Real.exp (α * U x_max)) :=
        (strictMonoOn_rwmPhi hU.m_mem hK_ge_exp).monotoneOn (Real.exp_pos _).le
          (Real.exp_pos _).le hW_le
      have hneg_le :
          -M_comp ≤ M_lo * α ^ (2 / m - 1) * (α - N) * rwmPhi m K (Real.exp (α * U 0)) := by
        dsimp only [M_comp]
        rw [show M_lo * α ^ (2 / m - 1) * (α - N) * rwmPhi m K (Real.exp (α * U 0)) =
          -(M_lo * α ^ (2 / m - 1) * (N - α) * rwmPhi m K (Real.exp (α * U 0))) by ring]
        gcongr
      linarith
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      by_cases hx_cut : r_cut ≤ ‖x‖
      · have hx_rα : r_α ≤ ‖x‖ := (le_max_left _ _).trans hx_cut
        have hx_rK : r_K ≤ ‖x‖ := (le_max_right _ _).trans hx_cut
        have hx_geR : R ≤ ‖x‖ := le_trans (le_max_left R 2) (hr_α.trans hx_rα)
        have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR hx_geR
        have hK_le_W : K ≤ Real.exp (α * U x) := by
          have hp := Real.rpow_le_rpow (by positivity) hx_rK hU.m_mem.1.le
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hU.m_mem.1.ne', Real.rpow_one]
            at hp
          have h1 : Real.log K / (α * d₁) ≤ ‖x‖ ^ m := (le_max_right _ _).trans hp
          have h2' : Real.log K ≤ ‖x‖ ^ m * (α * d₁) := (div_le_iff₀ (by positivity)).mp h1
          have h2 : Real.log K ≤ α * d₁ * ‖x‖ ^ m := by linarith
          have h3 : Real.log K ≤ α * U x := h2.trans (by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb x hx_geR).1.1 hα_pos.le)
          calc
            K = Real.exp (Real.log K) := (Real.exp_log (by linarith)).symm
            _ ≤ Real.exp (α * U x) := Real.exp_le_exp.mpr h3
        have h_rel := (h_lx x γ hx_rα).2 hd_pos
        have hW_pos : 0 < Real.exp (α * U x) := Real.exp_pos _
        have h_coeff : -b_lo * α + C_err * α ^ 2 ≤ C_err * α * (α - N) := by
          have hb2 : N * (2 * C_err) ≤ b_lo := (le_div_iff₀ (by positivity)).mp hN_le_ratio
          nlinarith
        have h_drift_rel :
            ((∫ z, Real.exp (α * U z) ∂rwmKernel U hU.contDiff.continuous.measurable (γ, x)) -
                Real.exp (α * U x)) / Real.exp (α * U x) ≤
              C_err * α * (α - N) * ‖x‖ ^ (2 * (m - 1)) :=
          h_rel.trans (mul_le_mul_of_nonneg_right h_coeff (Real.rpow_nonneg hx_pos.le _))
        have h_drift :
            (∫ z, Real.exp (α * U z) ∂rwmKernel U hU.contDiff.continuous.measurable (γ, x)) -
                Real.exp (α * U x) ≤
              -(C_err * α * (N - α)) * (Real.exp (α * U x) * ‖x‖ ^ (2 * (m - 1))) := by
          have h1 := (div_le_iff₀ hW_pos).mp h_drift_rel
          linarith
        have h_phi := rwmPhi_le_exp_mul_rpow hU.m_mem hd₁ hα_pos hx_pos hK_nn hK_le_W
          (hb x hx_geR).1.1
        have h_phi_lb :
            (1 / 2) * d₁ ^ (2 / m - 2) * α ^ (2 / m - 2) * rwmPhi m K (Real.exp (α * U x)) ≤
              Real.exp (α * U x) * ‖x‖ ^ (2 * (m - 1)) := by
          have hpow1 : d₁ ^ (2 / m - 2) * d₁ ^ (2 - 2 / m) = 1 := by
            rw [← Real.rpow_add hd₁, show (2 / m - 2) + (2 - 2 / m) = 0 by ring, Real.rpow_zero]
          have hpow2 : α ^ (2 / m - 2) * α ^ (2 - 2 / m) = 1 := by
            rw [← Real.rpow_add hα_pos, show (2 / m - 2) + (2 - 2 / m) = 0 by ring, Real.rpow_zero]
          calc
            (1 / 2) * d₁ ^ (2 / m - 2) * α ^ (2 / m - 2) * rwmPhi m K (Real.exp (α * U x))
              ≤ (1 / 2) * d₁ ^ (2 / m - 2) * α ^ (2 / m - 2) *
                  (2 * d₁ ^ (2 - 2 / m) * α ^ (2 - 2 / m) * Real.exp (α * U x) *
                    ‖x‖ ^ (2 * (m - 1))) := by gcongr
            _ = (d₁ ^ (2 / m - 2) * d₁ ^ (2 - 2 / m)) * (α ^ (2 / m - 2) * α ^ (2 - 2 / m)) *
                  (Real.exp (α * U x) * ‖x‖ ^ (2 * (m - 1))) := by ring
            _ = Real.exp (α * U x) * ‖x‖ ^ (2 * (m - 1)) := by rw [hpow1, hpow2, one_mul, one_mul]
        have hα_pow : α * α ^ (2 / m - 2) = α ^ (2 / m - 1) := by
          nth_rw 1 [← Real.rpow_one α]
          rw [← Real.rpow_add hα_pos]
          congr 1; ring
        have hneg_coeff : -(C_err * α * (N - α)) ≤ 0 := by
          have h1 : 0 ≤ C_err * α * (N - α) :=
            mul_nonneg (mul_nonneg hC_err.le hα_pos.le) (sub_nonneg.mpr hα_lt_N.le)
          linarith
        calc
          (∫ z, Real.exp (α * U z) ∂rwmKernel U hU.contDiff.continuous.measurable (γ, x)) -
              Real.exp (α * U x)
            ≤ -(C_err * α * (N - α)) * (Real.exp (α * U x) * ‖x‖ ^ (2 * (m - 1))) := h_drift
          _ ≤ -(C_err * α * (N - α)) * ((1 / 2) * d₁ ^ (2 / m - 2) * α ^ (2 / m - 2) *
                rwmPhi m K (Real.exp (α * U x))) :=
              mul_le_mul_of_nonpos_left h_phi_lb hneg_coeff
          _ = (1 / 2) * C_err * d₁ ^ (2 / m - 2) * (α * α ^ (2 / m - 2)) * (α - N) *
                rwmPhi m K (Real.exp (α * U x)) := by ring
          _ = M_lo * α ^ (2 / m - 1) * (α - N) * rwmPhi m K (Real.exp (α * U x)) := by
              rw [hα_pow]
          _ ≤ M_lo * α ^ (2 / m - 1) * (α - N) * rwmPhi m K (Real.exp (α * U x)) +
                (L_ball + M_comp) := by linarith
      · push Not at hx_cut
        have h1 := h_ball x γ hx_cut.le
        have hxB : x ∈ B := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hx_cut.le.trans (le_max_left _ _)
        have hW_le : Real.exp (α * U x) ≤ Real.exp (α * U x_max) := hx_max hxB
        have hphi_le : rwmPhi m K (Real.exp (α * U x)) ≤ rwmPhi m K (Real.exp (α * U x_max)) :=
          (strictMonoOn_rwmPhi hU.m_mem hK_ge_exp).monotoneOn (Real.exp_pos _).le
            (Real.exp_pos _).le hW_le
        have hneg_le : -M_comp ≤
            M_lo * α ^ (2 / m - 1) * (α - N) * rwmPhi m K (Real.exp (α * U x)) := by
          dsimp only [M_comp]
          rw [show M_lo * α ^ (2 / m - 1) * (α - N) * rwmPhi m K (Real.exp (α * U x)) =
            -(M_lo * α ^ (2 / m - 1) * (N - α) * rwmPhi m K (Real.exp (α * U x))) by ring]
          gcongr
        linarith

end LyapunovMain

end Papers.arxiv_2411_17084
