module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edoardo Caldarelli, Antoine Chatalic, Adrià
   Colomé, Cesare Molinari, Carlos Ocampo-Martinez, Carme Torras, Lorenzo Rosasco, "Linear
   quadratic control of nonlinear systems with Koopman operator learning and the Nyström
   method", arXiv:2403.02811, https://arxiv.org/abs/2403.02811v1, DOI:
   https://doi.org/10.1016/j.automatica.2025.112302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02811.FiniteDimLqr
public import Papers.arxiv_2403_02811.NystromRate
public import Papers.arxiv_2403_02811.RiccatiBound

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# End-to-End Sample-Complexity Guarantees for Nyström Koopman LQR

Composes Theorem 5 (`probReal_bound_G_A_B_opnorm` in `NystromRate`), Lemma 7
(`norm_riccatiOp_sub_le` in `RiccatiBound`), Theorem 6 (`lqrObjective_sub_le_of_gelfandRadius_lt`
in `LqrObjective`), and Hager–Horowitz DARE well-posedness
(`existsUnique_dare_of_stabilizable_detectable` in `InfiniteDimLqr`) into end-to-end
high-probability convergence rates (`arXiv:2403.02811`, `document.tex:135, 668–673, 727`), under
standard Lean axioms:

- `‖P - P̃‖ ≤ C_P ε(m)` (`O(m^{-1/2} √(log(m / δ)))`) for the Nyström DARE solution `P̃`,
- `𝒥̂ - 𝒥 ≤ C_𝒥 ε(m)^2` (`O(m^{-1} log(m / δ))`) for the resulting infinite-horizon LQR cost
  when deploying the Nyström feedback gain `K̃` on the exact-kernel Koopman dynamics.

Includes asymptotic convergence `nystromSampleRate κ γ δ m → 0` as `m → ∞` and a concrete
2-dimensional RKHS non-vacuity witness jointly satisfying all hypotheses.

## Main declarations

- `nystromSampleRate`, `riccatiErrorConst`, `lqrExcessCostConst`, `endToEndThreshold`:
  explicit finite-sample Nyström rate, Riccati perturbation constant, LQR excess-cost constant,
  and combined threshold.
- `tendsto_nystromSampleRate_zero`, `nystromSampleRate_le_mul_sqrt_log_div`:
  asymptotic vanishing and `O(√(log(m/δ) / m))` bound.
- `endToEnd_deterministic_riccati_lqr`: deterministic chaining of Lemma 7 and Theorem 6.
- `probReal_endToEnd_riccati_lqr`: finite-sample high-probability end-to-end Riccati `O(m^{-1/2})`
  and LQR excess-cost `O(m^{-1})` convergence theorem.
- `witness_endToEndRate_rkhs_finTwo`: concrete 2-dimensional RKHS witness simultaneously
  verifying all hypotheses and conclusions of `probReal_endToEnd_riccati_lqr`.

## Source correspondence

* Abstract & Section 5.3–5.4 composition (`document.tex`, lines 135, 668–673, 727):
  `Papers.arxiv_2403_02811.KoopmanLQR.nystromSampleRate`,
  `Papers.arxiv_2403_02811.KoopmanLQR.endToEnd_deterministic_riccati_lqr`,
  `Papers.arxiv_2403_02811.KoopmanLQR.probReal_endToEnd_riccati_lqr`.
-/

public section
noncomputable section

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2403_02811.KoopmanLQR

open Papers.arxiv_2403_02811.KoopmanSystem
open Papers.arxiv_2403_02811.NystromRate
open Papers.arxiv_2403_02811.NystromVector

/-! ### Finite-Sample Rate Function and Constants -/

section RateDefinitions

/-- Finite-sample Nyström operator-norm error bound `ε(m)` from Theorem 5
(, `document.tex:630–633, 668–672`). -/
def nystromSampleRate (κ γ δ : ℝ) (m : ℕ) : ℝ :=
  (κ / γ + 1 / Real.sqrt γ) *
      (4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ)))) +
    (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) * Real.log (8 * (m : ℝ) / (5 * δ))

theorem nystromSampleRate_def (κ γ δ : ℝ) (m : ℕ) :
    nystromSampleRate κ γ δ m =
      (κ / γ + 1 / Real.sqrt γ) *
          (4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ)))) +
        (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) * Real.log (8 * (m : ℝ) / (5 * δ)) := by
  rw [nystromSampleRate]

/-- Nonnegativity of `nystromSampleRate` for `0 ≤ κ`, `0 < γ`, `0 < δ ≤ 1`, and `0 < m`. -/
theorem nystromSampleRate_nonneg {κ γ δ : ℝ} {m : ℕ} (hκ : 0 ≤ κ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hm : 0 < m) :
    0 ≤ nystromSampleRate κ γ δ m := by
  have hlog : 0 ≤ Real.log (8 * (m : ℝ) / (5 * δ)) := by
    apply Real.log_nonneg
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [nystromSampleRate_def]
  positivity

/-- Explicit `O(√(log(m/δ) / m))` upper bound when `Real.log (8 * m / (5 * δ)) ≤ m`. -/
theorem nystromSampleRate_le_mul_sqrt_log_div {κ γ δ : ℝ} {m : ℕ} (hκ : 0 ≤ κ) (hγ : 0 < γ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 0 < m)
    (hlog_le : Real.log (8 * (m : ℝ) / (5 * δ)) ≤ (m : ℝ)) :
    nystromSampleRate κ γ δ m ≤
      ((κ / γ + 1 / Real.sqrt γ) * 4 * κ * Real.sqrt 3 +
          48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) *
        Real.sqrt (Real.log (8 * (m : ℝ) / (5 * δ)) / (m : ℝ)) := by
  set L : ℝ := Real.log (8 * (m : ℝ) / (5 * δ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; nlinarith)
  have hsqrt_prod :
      Real.sqrt (3 / (m : ℝ) * L) = Real.sqrt 3 * Real.sqrt (L / (m : ℝ)) := by
    rw [show (3 / (m : ℝ) * L) = 3 * (L / (m : ℝ)) by ring, Real.sqrt_mul zero_le_three]
  have hdiv_le_one : L / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hlog_le
  have hlin_le_sqrt : (1 / (m : ℝ)) * L ≤ Real.sqrt (L / (m : ℝ)) := by
    have heq : (1 / (m : ℝ)) * L = L / (m : ℝ) := by ring
    rw [heq]
    calc L / (m : ℝ) = Real.sqrt (L / (m : ℝ)) * Real.sqrt (L / (m : ℝ)) :=
          (Real.mul_self_sqrt (div_nonneg hL0 hm_pos.le)).symm
      _ ≤ 1 * Real.sqrt (L / (m : ℝ)) := by
          gcongr
          exact Real.sqrt_le_one.mpr hdiv_le_one
      _ = Real.sqrt (L / (m : ℝ)) := one_mul _
  rw [nystromSampleRate_def]
  change (κ / γ + 1 / Real.sqrt γ) * (4 * κ * Real.sqrt (3 / (m : ℝ) * L)) +
      (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) * L ≤ _
  rw [hsqrt_prod, mul_assoc (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) (1 / (m : ℝ)) L]
  have hc2 : 0 ≤ 48 * κ ^ 3 / γ ^ (3 / 2 : ℝ) := by positivity
  calc (κ / γ + 1 / Real.sqrt γ) * (4 * κ * (Real.sqrt 3 * Real.sqrt (L / (m : ℝ)))) +
        (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * ((1 / (m : ℝ)) * L)
      ≤ (κ / γ + 1 / Real.sqrt γ) * (4 * κ * (Real.sqrt 3 * Real.sqrt (L / (m : ℝ)))) +
          (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * Real.sqrt (L / (m : ℝ)) := by
        gcongr
    _ = ((κ / γ + 1 / Real.sqrt γ) * 4 * κ * Real.sqrt 3 +
          48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * Real.sqrt (L / (m : ℝ)) := by ring

/-- Asymptotic vanishing `nystromSampleRate κ γ δ m → 0` as the landmark count `m → ∞`. -/
theorem tendsto_nystromSampleRate_zero {κ γ δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ ↦ nystromSampleRate κ γ δ m) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hlog_nat : Tendsto (fun m : ℕ ↦ Real.log (8 * (m : ℝ) / (5 * δ)) / (m : ℝ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun m : ℕ ↦ (8 / (5 * δ)) * (m : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have hcomp := (hlog_div.comp hmul).const_mul (8 / (5 * δ))
    simp only [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    simp only [Function.comp_apply, Real.rpow_one]
    have harg : (8 / (5 * δ)) * (m : ℝ) = 8 * (m : ℝ) / (5 * δ) := by ring
    rw [harg]
    field_simp [hδ.ne']
  have hterm2 :
      Tendsto (fun m : ℕ ↦ (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) *
        Real.log (8 * (m : ℝ) / (5 * δ))) atTop (𝓝 0) := by
    have h2 := (hlog_nat.const_mul (48 * κ ^ 3 / γ ^ (3 / 2 : ℝ)))
    rw [mul_zero] at h2
    exact h2.congr fun m ↦ by ring
  have hinside :
      Tendsto (fun m : ℕ ↦ 3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ))) atTop (𝓝 0) := by
    have h3 := hlog_nat.const_mul 3
    rw [mul_zero] at h3
    exact h3.congr fun m ↦ by ring
  have hsqrt :
      Tendsto (fun m : ℕ ↦ Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ))))
        atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hinside
    rw [Real.sqrt_zero] at hs
    exact hs
  have hterm1 :
      Tendsto (fun m : ℕ ↦ (κ / γ + 1 / Real.sqrt γ) *
        (4 * κ * Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * δ))))) atTop (𝓝 0) := by
    have h1 := (hsqrt.const_mul (4 * κ)).const_mul (κ / γ + 1 / Real.sqrt γ)
    simpa only [mul_zero] using h1
  simpa only [nystromSampleRate_def, add_zero] using hterm1.add hterm2

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Riccati operator perturbation constant `C_P` from Lemma 7. -/
def riccatiErrorConst (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) (ρ : ℝ) : ℝ :=
  6 * (((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
    (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1)

theorem riccatiErrorConst_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) (ρ : ℝ) :
    riccatiErrorConst A B R P ρ =
      6 * (((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
        (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1) := by
  rw [riccatiErrorConst]

/-- On a nontrivial space with `gelfandRadius L < ρ < 1`, `1 ≤ riccatiErrorConst A B R P ρ` (in
fact `6 ≤ riccatiErrorConst A B R P ρ`). -/
theorem one_le_riccatiErrorConst [Nontrivial H₁] (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁)
    (R : U →L[ℝ] U) (P : H₁ →L[ℝ] H₁) {ρ : ℝ}
    (hL : gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ) (hρ1 : ρ < 1) :
    1 ≤ riccatiErrorConst A B R P ρ := by
  set L := A + B ∘L riccatiGain A B R P
  have hρ0 : 0 < ρ := (gelfandRadius_nonneg L).trans_lt hL
  have hBdd := ContinuousLinearMap.bddAbove_range_norm_pow_div_pow_of_gelfandRadius_lt L hL
  have hτ1 : 1 ≤ L.stabilityConst ρ := ContinuousLinearMap.one_le_stabilityConst L hBdd
  have hden_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hden_le : 1 - ρ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ρ]
  have hfrac : 1 ≤ (L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2) := by
    rw [le_div_iff₀ hden_pos]
    have hτsq : 1 ≤ (L.stabilityConst ρ) ^ 2 := by nlinarith
    linarith
  have hA1 : 1 ≤ ‖A‖ + 1 := by linarith [norm_nonneg A]
  have hP1 : 1 ≤ ‖P‖ + 1 := by linarith [norm_nonneg P]
  have hB1 : 1 ≤ ‖B‖ + 1 := by linarith [norm_nonneg B]
  have hR1 : 1 ≤ ‖Ring.inverse R‖ + 1 := by linarith [norm_nonneg (Ring.inverse R)]
  have hprod : 1 ≤ ((L.stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)) *
      (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 * (‖B‖ + 1) * (‖Ring.inverse R‖ + 1) := by
    have hA2 : 1 ≤ (‖A‖ + 1) ^ 2 := by nlinarith
    have hP2 : 1 ≤ (‖P‖ + 1) ^ 2 := by nlinarith
    have := mul_le_mul hfrac hA2 zero_le_one (by positivity)
    have := mul_le_mul this hP2 zero_le_one (by positivity)
    have := mul_le_mul this hB1 zero_le_one (by positivity)
    have := mul_le_mul this hR1 zero_le_one (by positivity)
    linarith
  rw [riccatiErrorConst_def]
  linarith

/-- LQR excess-cost constant `C_𝒥` multiplying `ε^2` in Theorem 6 when `‖P - P̃‖ ≤
riccatiErrorConst A B R P ρ * ε`. -/
def lqrExcessCostConst (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) (κ ρ : ℝ) : ℝ :=
  36 * ‖R‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 9 *
    (riccatiErrorConst A B R P ρ) ^ 2 * κ ^ 2 *
    ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2)

theorem lqrExcessCostConst_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) (κ ρ : ℝ) :
    lqrExcessCostConst A B R P κ ρ =
      36 * ‖R‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 9 *
        (riccatiErrorConst A B R P ρ) ^ 2 * κ ^ 2 *
        ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 2 / (1 - ρ ^ 2) := by
  rw [lqrExcessCostConst]

/-- Combined small-perturbation threshold `endToEndThreshold` ensuring both the Riccati contraction
condition of Lemma 7 and the stability/excess-cost condition of Theorem 6. -/
def endToEndThreshold (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) (ρ : ℝ) : ℝ :=
  min ‖B‖
    (min
      ((1 / 192) * (1 / (‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1))) *
        ((1 - ρ ^ 2) ^ 2 / ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 4) *
        (‖A‖ + 1)⁻¹ ^ 2 * (‖P‖ + 1)⁻¹ ^ 2 * (‖B‖ + 1)⁻¹ ^ 3 *
        (‖Ring.inverse R‖ + 1)⁻¹ ^ 2)
      (min (riccatiErrorConst A B R P ρ)⁻¹
        ((1 - ρ) / (6 * ‖B‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 3 *
          (A + B ∘L riccatiGain A B R P).stabilityConst ρ * riccatiErrorConst A B R P ρ))))

theorem endToEndThreshold_def (A : H₁ →L[ℝ] H₁) (B : U →L[ℝ] H₁) (R : U →L[ℝ] U)
    (P : H₁ →L[ℝ] H₁) (ρ : ℝ) :
    endToEndThreshold A B R P ρ =
      min ‖B‖
        (min
          ((1 / 192) * (1 / (‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1))) *
            ((1 - ρ ^ 2) ^ 2 / ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 4) *
            (‖A‖ + 1)⁻¹ ^ 2 * (‖P‖ + 1)⁻¹ ^ 2 * (‖B‖ + 1)⁻¹ ^ 3 *
            (‖Ring.inverse R‖ + 1)⁻¹ ^ 2)
          (min (riccatiErrorConst A B R P ρ)⁻¹
            ((1 - ρ) / (6 * ‖B‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 3 *
              (A + B ∘L riccatiGain A B R P).stabilityConst ρ *
              riccatiErrorConst A B R P ρ)))) := by
  rw [endToEndThreshold]

end RateDefinitions

/-! ### Deterministic and High-Probability End-to-End Theorems -/

section EndToEndTheorems

variable {H₁ U : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **Deterministic end-to-end Riccati + LQR excess-cost composition:**
if `‖A - Ã‖ ≤ ε`, `‖B - B̃‖ ≤ ε`, and `ε < endToEndThreshold A B R P ρ`, then Lemma 7 and
Theorem 6 yield `‖P - P̃‖ ≤ C_P ε` and `𝒥̂ - 𝒥 ≤ C_𝒥 ε^2`. -/
theorem endToEnd_deterministic_riccati_lqr (A Atilde : H₁ →L[ℝ] H₁) (B Btilde : U →L[ℝ] H₁)
    (Q : H₁ →L[ℝ] H₁) (R : U →L[ℝ] U) (P Ptilde : H₁ →L[ℝ] H₁) (z₀ : H₁) {κ_z ρ ε : ℝ}
    (hP : (1 : H₁ →L[ℝ] H₁) ≤ P) (hR : (1 : U →L[ℝ] U) ≤ R) (hdare : riccatiOp A B Q R P = P)
    (hQ : 0 ≤ Q) (hPtilde : 0 ≤ Ptilde) (hPtilde_dare : riccatiOp Atilde Btilde Q R Ptilde = Ptilde)
    (hDet : IsDetectable Atilde Q)
    (hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ) (hρ1 : ρ < 1)
    (hA_err : ‖A - Atilde‖ ≤ ε) (hB_err : ‖B - Btilde‖ ≤ ε)
    (hε_thresh : ε < endToEndThreshold A B R P ρ) (hz₀ : ‖z₀‖ ≤ κ_z) :
    let K := riccatiGain A B R P
    let Ktilde := riccatiGain Atilde Btilde R Ptilde
    ‖P - Ptilde‖ ≤ riccatiErrorConst A B R P ρ * ε ∧
      lqrObjective A B Q R Ktilde z₀ - lqrObjective A B Q R K z₀ ≤
        lqrExcessCostConst A B R P κ_z ρ * ε ^ 2 := by
  intro K Ktilde
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hA_err
  have hB_pos : 0 < ‖B‖ := hε0.trans_lt (hε_thresh.trans_le (min_le_left _ _))
  have hNontriv : Nontrivial H₁ := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hB0 : B = 0 := Subsingleton.elim _ _
    simp [hB0] at hB_pos
  have _ := hNontriv
  have hRic_thresh :
      ε < min ‖B‖
        ((1 / 192) * (1 / (‖A + B ∘L K‖ ^ 2 + (‖P‖ + 1))) *
          ((1 - ρ ^ 2) ^ 2 / ((A + B ∘L K).stabilityConst ρ) ^ 4) *
          (‖A‖ + 1)⁻¹ ^ 2 * (‖P‖ + 1)⁻¹ ^ 2 * (‖B‖ + 1)⁻¹ ^ 3 * (‖Ring.inverse R‖ + 1)⁻¹ ^ 2) := by
    rw [endToEndThreshold_def] at hε_thresh
    exact lt_min (hε_thresh.trans_le (min_le_left _ _))
      (hε_thresh.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hP_err : ‖P - Ptilde‖ ≤ riccatiErrorConst A B R P ρ * ε :=
    (norm_riccatiOp_sub_le A Atilde B Btilde Q hP zero_lt_one (by simpa only [one_smul] using hR)
      hdare hQ hPtilde hPtilde_dare hDet hA_err hB_err hL_rad hρ1 hRic_thresh).trans_eq
      (by rw [riccatiErrorConst_def]; ring)
  have hC_ge_one : 1 ≤ riccatiErrorConst A B R P ρ := one_le_riccatiErrorConst A B R P hL_rad hρ1
  have hC_pos : 0 < riccatiErrorConst A B R P ρ := zero_lt_one.trans_le hC_ge_one
  set g : ℝ := riccatiErrorConst A B R P ρ * ε
  have hεg : ε ≤ g := by dsimp only [g]; nlinarith
  have hg1 : g < 1 := by
    have hlt : ε < (riccatiErrorConst A B R P ρ)⁻¹ := by
      rw [endToEndThreshold_def] at hε_thresh
      exact hε_thresh.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    dsimp only [g]
    calc riccatiErrorConst A B R P ρ * ε
        < riccatiErrorConst A B R P ρ * (riccatiErrorConst A B R P ρ)⁻¹ :=
          mul_lt_mul_of_pos_left hlt hC_pos
      _ = 1 := mul_inv_cancel₀ hC_pos.ne'
  have hτ_pos : 0 < (A + B ∘L K).stabilityConst ρ :=
    zero_lt_one.trans_le (ContinuousLinearMap.one_le_stabilityConst _
      (ContinuousLinearMap.bddAbove_range_norm_pow_div_pow_of_gelfandRadius_lt _ hL_rad))
  have hΓ_pos : 0 < gammaConst A B P K := zero_lt_one.trans_le (one_le_gammaConst A B P K)
  have hg_thresh :
      3 * ‖B‖ * (gammaConst A B P K) ^ 3 * g ≤
        (1 - ρ) / (2 * (A + B ∘L K).stabilityConst ρ) := by
    have hlt : ε < (1 - ρ) / (6 * ‖B‖ * (gammaConst A B P K) ^ 3 *
        (A + B ∘L K).stabilityConst ρ * riccatiErrorConst A B R P ρ) := by
      rw [endToEndThreshold_def] at hε_thresh
      exact hε_thresh.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hden_pos :
        0 < 6 * ‖B‖ * (gammaConst A B P K) ^ 3 * (A + B ∘L K).stabilityConst ρ *
          riccatiErrorConst A B R P ρ := by positivity
    have hmul :
        ε * (6 * ‖B‖ * (gammaConst A B P K) ^ 3 * (A + B ∘L K).stabilityConst ρ *
          riccatiErrorConst A B R P ρ) < 1 - ρ :=
      (lt_div_iff₀ hden_pos).mp hlt
    rw [le_div_iff₀ (by positivity)]
    dsimp only [g]
    nlinarith
  have hP0 : 0 ≤ P := by
    have h10 : (0 : H₁ →L[ℝ] H₁) ≤ (1 : H₁ →L[ℝ] H₁) :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
    exact h10.trans hP
  have hJ_err := lqrObjective_sub_le_of_gelfandRadius_lt A Atilde B Btilde Q R P Ptilde z₀
    hP0 hPtilde hR hdare hL_rad hρ1 hε0 hεg hg1 hA_err hB_err hP_err hg_thresh hz₀
  refine ⟨hP_err, hJ_err.trans_eq ?_⟩
  rw [lqrExcessCostConst_def]
  dsimp only [g]
  ring

/-- **End-to-end finite-sample Nyström Koopman LQR convergence theorem (`document.tex:135,
668–673, 727`):**
combining Theorem 5 (`probReal_bound_G_A_B_opnorm`), Hager–Horowitz DARE existence/uniqueness
(`existsUnique_dare_of_stabilizable_detectable`), Lemma 7 (`norm_riccatiOp_sub_le`), and
Theorem 6 (`lqrObjective_sub_le_of_gelfandRadius_lt`), when `nystromSampleRate κ γ δ m` falls below
`endToEndThreshold`, with probability at least `1 - δ`:
- `‖Ã - A‖ ≤ ε(m)` and `‖B̃ - B‖ ≤ ε(m)` (`O(m^{-1/2})`),
- the unique Nyström DARE solution `P̃` satisfies `‖P - P̃‖ ≤ C_P ε(m)` (`O(m^{-1/2})`), and
- for every initial state `x₀`, the closed-loop Nyström feedback gain `K̃` achieves LQR excess cost
  `𝒥̂(ψ(x₀)) - 𝒥(ψ(x₀)) ≤ C_𝒥 ε(m)^2` (`O(m^{-1})`). -/
theorem probReal_endToEnd_riccati_lqr {X Ω : Type*} [RKHS ℝ H₁ X ℝ] [MeasurableSpace Ω]
    {μ : Measure Ω} {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n) (xIn xOut : Fin n → X)
    (uIn : Fin n → U) {κ γ δ : ℝ} (hbk : IsBoundedKernel H₁ κ) (hγ : 0 < γ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    {SIn SOut : Ω → {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}}
    (hSIn : IsUniformFintype SIn μ) (hSOut : IsUniformFintype SOut μ)
    {Q P : H₁ →L[ℝ] H₁} {R : U →L[ℝ] U} {ρ : ℝ}
    (hQ : 0 ≤ Q) (hR : (1 : U →L[ℝ] U) ≤ R) (hP : (1 : H₁ →L[ℝ] H₁) ≤ P)
    (hdare : riccatiOp (koopmanStateOp H₁ xIn xOut uIn γ)
      (koopmanCtrlOpB H₁ xIn xOut uIn γ) Q R P = P)
    (hL_rad : gelfandRadius (koopmanStateOp H₁ xIn xOut uIn γ +
      koopmanCtrlOpB H₁ xIn xOut uIn γ ∘L
        riccatiGain (koopmanStateOp H₁ xIn xOut uIn γ)
          (koopmanCtrlOpB H₁ xIn xOut uIn γ) R P) < ρ)
    (hρ1 : ρ < 1)
    (hStab_nys : ∀ ω, IsStabilizable
      (nystromStateOp H₁ xIn xOut uIn
        (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
      (nystromCtrlOpB H₁ xIn xOut uIn
        (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ))
    (hDet_nys : ∀ ω, IsDetectable
      (nystromStateOp H₁ xIn xOut uIn
        (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ) Q)
    (hε_thresh : nystromSampleRate κ γ δ m <
      endToEndThreshold (koopmanStateOp H₁ xIn xOut uIn γ)
        (koopmanCtrlOpB H₁ xIn xOut uIn γ) R P ρ) :
    let A := koopmanStateOp H₁ xIn xOut uIn γ
    let B := koopmanCtrlOpB H₁ xIn xOut uIn γ
    let ε := nystromSampleRate κ γ δ m
    ∃ Ptilde : Ω → H₁ →L[ℝ] H₁,
      (∀ ω, 0 ≤ Ptilde ω ∧
        riccatiOp
          (nystromStateOp H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
          (nystromCtrlOpB H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
          Q R (Ptilde ω) = Ptilde ω) ∧
      1 - δ ≤ μ.real {ω |
        let Atilde := nystromStateOp H₁ xIn xOut uIn
          (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ
        let Btilde := nystromCtrlOpB H₁ xIn xOut uIn
          (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ
        ‖Atilde - A‖ ≤ ε ∧ ‖Btilde - B‖ ≤ ε ∧
        ‖P - Ptilde ω‖ ≤ riccatiErrorConst A B R P ρ * ε ∧
        ∀ x₀ : X,
          lqrObjective A B Q R (riccatiGain Atilde Btilde R (Ptilde ω)) (featureMap H₁ x₀) -
            lqrObjective A B Q R (riccatiGain A B R P) (featureMap H₁ x₀) ≤
            lqrExcessCostConst A B R P κ ρ * ε ^ 2} := by
  intro A B ε
  have hR' : (1 : ℝ) • (1 : U →L[ℝ] U) ≤ R := by simpa only [one_smul] using hR
  have hex : ∀ ω : Ω, ∃! Pt : H₁ →L[ℝ] H₁, 0 ≤ Pt ∧
      riccatiOp
        (nystromStateOp H₁ xIn xOut uIn
          (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
        (nystromCtrlOpB H₁ xIn xOut uIn
          (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
        Q R Pt = Pt := fun ω ↦
    existsUnique_dare_of_stabilizable_detectable
      (nystromStateOp H₁ xIn xOut uIn
        (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
      (nystromCtrlOpB H₁ xIn xOut uIn
        (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
      hQ zero_lt_one hR' (hStab_nys ω) (hDet_nys ω)
  let Ptilde : Ω → H₁ →L[ℝ] H₁ := fun ω ↦ Classical.choose (hex ω)
  have hPt_spec (ω : Ω) : 0 ≤ Ptilde ω ∧
      riccatiOp
        (nystromStateOp H₁ xIn xOut uIn
          (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
        (nystromCtrlOpB H₁ xIn xOut uIn
          (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
        Q R (Ptilde ω) = Ptilde ω :=
    (Classical.choose_spec (hex ω)).1
  refine ⟨Ptilde, hPt_spec, ?_⟩
  obtain ⟨hκ0, hk_diag⟩ := (isBoundedKernel_iff H₁ κ).mp hbk
  have hprob := probReal_bound_G_A_B_opnorm H₁ hm hmn xIn xOut uIn hbk hγ hδ hδ1 hSIn hSOut
  have hα :
      Nonempty {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m} := by
    obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa [Finset.card_univ, Fintype.card_fin] using hmn)
    exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨hs, hsc⟩⟩⟩
  have _ : IsProbabilityMeasure μ := hSIn.isProbabilityMeasure
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  have hA_err : ‖nystromStateOp H₁ xIn xOut uIn
      (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ - A‖ ≤ ε := hω.2.1
  have hB_err : ‖nystromCtrlOpB H₁ xIn xOut uIn
      (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ - B‖ ≤ ε := hω.2.2
  have hA_err' : ‖A - nystromStateOp H₁ xIn xOut uIn
      (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ‖ ≤ ε := by
    rw [norm_sub_rev]; exact hA_err
  have hB_err' : ‖B - nystromCtrlOpB H₁ xIn xOut uIn
      (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ‖ ≤ ε := by
    rw [norm_sub_rev]; exact hB_err
  have hPt0 : 0 ≤ Ptilde ω := (hPt_spec ω).1
  have hPt_dare := (hPt_spec ω).2
  have hbound0 := endToEnd_deterministic_riccati_lqr A
    (nystromStateOp H₁ xIn xOut uIn
      (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
    B
    (nystromCtrlOpB H₁ xIn xOut uIn
      (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
    Q R P (Ptilde ω) (featureMap H₁ (xIn ⟨0, lt_of_lt_of_le hm hmn⟩)) hP hR hdare hQ
    hPt0 hPt_dare (hDet_nys ω) hL_rad hρ1 hA_err' hB_err' hε_thresh
    (norm_featureMap_le H₁ hκ0 hk_diag _)
  refine ⟨hA_err, hB_err, hbound0.1, fun x₀ ↦ ?_⟩
  exact (endToEnd_deterministic_riccati_lqr A
    (nystromStateOp H₁ xIn xOut uIn
      (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
    B
    (nystromCtrlOpB H₁ xIn xOut uIn
      (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) γ)
    Q R P (Ptilde ω) (featureMap H₁ x₀) hP hR hdare hQ
    hPt0 hPt_dare (hDet_nys ω) hL_rad hρ1 hA_err' hB_err' hε_thresh
    (norm_featureMap_le H₁ hκ0 hk_diag x₀)).2

end EndToEndTheorems

/-! ### Concrete 2-Dimensional RKHS Non-Vacuity Witness -/

section Witness

private lemma isUniformFintype_proj_prod' {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    let μ₂ : Measure (α × α) := (Fintype.card (α × α) : ℝ≥0∞)⁻¹ • Measure.count
    IsUniformFintype (Prod.fst : α × α → α) μ₂ ∧
      IsUniformFintype (Prod.snd : α × α → α) μ₂ := by
  intro μ₂
  have hU : IsUniformFintype (id : α × α → α × α) μ₂ :=
    isUniformFintype_iff.mpr ⟨fun p ↦ measurableSet_singleton p, fun p ↦ by
      simp [μ₂, Measure.count_singleton']⟩
  have _ : IsProbabilityMeasure μ₂ := hU.isProbabilityMeasure
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : (Fintype.card α : ℝ) / ((Fintype.card α : ℝ) * (Fintype.card α : ℝ)) =
      (Fintype.card α : ℝ)⁻¹ := by field_simp [hcard_pos.ne']
  have hfin_ne : (Fintype.card α : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  classical
  refine ⟨isUniformFintype_iff.mpr ⟨fun a ↦ measurable_fst (measurableSet_singleton a), fun a ↦ ?_⟩,
    isUniformFintype_iff.mpr ⟨fun b ↦ measurable_snd (measurableSet_singleton b), fun b ↦ ?_⟩⟩
  · have hpre : (Prod.fst : α × α → α) ⁻¹' {a} =
        (({a} ×ˢ (Finset.univ : Finset α) : Finset (α × α)) : Set (α × α)) := by
      ext ⟨x, y⟩; simp [eq_comm]
    have hreal := hU.measureReal_preimage_finset ({a} ×ˢ (Finset.univ : Finset α))
    rw [Set.preimage_id, ← hpre, Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_univ, Fintype.card_prod, Nat.cast_mul, hdiv] at hreal
    have htoReal : (μ₂ (Prod.fst ⁻¹' {a})).toReal = ((Fintype.card α : ℝ≥0∞)⁻¹).toReal := by
      simpa [Measure.real, ENNReal.toReal_inv] using hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₂ _) hfin_ne).mp htoReal
  · have hpre : (Prod.snd : α × α → α) ⁻¹' {b} =
        (((Finset.univ : Finset α) ×ˢ {b} : Finset (α × α)) : Set (α × α)) := by
      ext ⟨x, y⟩; simp [eq_comm]
    have hreal := hU.measureReal_preimage_finset ((Finset.univ : Finset α) ×ˢ {b})
    rw [Set.preimage_id, ← hpre, Finset.card_product, Finset.card_singleton, mul_one,
      Finset.card_univ, Fintype.card_prod, Nat.cast_mul, hdiv] at hreal
    have htoReal : (μ₂ (Prod.snd ⁻¹' {b})).toReal = ((Fintype.card α : ℝ≥0∞)⁻¹).toReal := by
      simpa [Measure.real, ENNReal.toReal_inv] using hreal
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₂ _) hfin_ne).mp htoReal

private lemma rkhs_finTwo_eq {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [RKHS ℝ H₁ (Fin 2) ℝ]
    (hker : RKHS.kernel H₁ = (1 : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ))) (f : H₁) :
    f = f 0 • featureMap H₁ 0 + f 1 • featureMap H₁ 1 := by
  apply RKHS.ext
  intro i
  fin_cases i <;> simp [featureMap_apply, hker]

private lemma rkhs_finTwo_inner {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [RKHS ℝ H₁ (Fin 2) ℝ]
    (hker : RKHS.kernel H₁ = (1 : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ))) (f g : H₁) :
    ⟪f, g⟫_ℝ = f 0 * g 0 + f 1 * g 1 := by
  conv_lhs => rw [rkhs_finTwo_eq hker f]
  rw [inner_add_left, inner_smul_left, inner_smul_left, starRingEnd_apply, star_trivial,
    starRingEnd_apply, star_trivial, featureMap_inner, featureMap_inner]

private lemma ringInverse_apply_eigen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} (hu : IsUnit T) {v : E} {c : ℝ} (hc : c ≠ 0) (hTv : T v = c • v) :
    Ring.inverse T v = c⁻¹ • v := by
  have hcancel : Ring.inverse T (T v) = v := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      DFunLike.congr_fun (Ring.inverse_mul_cancel T hu) v
  rw [hTv, map_smul] at hcancel
  calc Ring.inverse T v = c⁻¹ • (c • Ring.inverse T v) := by
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • v := by rw [hcancel]

private lemma opNorm_nystromStateOp_le_sq_div {H₁ X U : Type*} {n m : ℕ}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ X ℝ]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (xIn xOut : Fin n → X) (uIn : Fin n → U) (xLdmIn xLdmOut : Fin m → X)
    {κ γ : ℝ} (hκ0 : 0 ≤ κ) (hk : ∀ x : X, RKHS.kernel H₁ x x (1 : ℝ) ≤ κ ^ 2)
    (hγ : 0 < γ) :
    ‖nystromStateOp H₁ xIn xOut uIn xLdmIn xLdmOut γ‖ ≤ κ ^ 2 / γ := by
  set S := compoundSampleOp H₁ xIn uIn
  set P_in := inCompoundProj H₁ (U := U) xLdmIn
  set K_tilde := S ∘L P_in ∘L S.adjoint +
    γ • (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hKinv : ‖Ring.inverse K_tilde‖ ≤ γ⁻¹ := by
    have heq : K_tilde = (S ∘L P_in) ∘L (S ∘L P_in).adjoint + γ • 1 := by
      dsimp only [K_tilde, P_in, S]
      rw [sampleOp_comp_inCompoundProj_comp_adjoint]
    rw [heq]
    exact opNorm_ringInverse_comp_adjoint_add_smul_le (S ∘L P_in) hγ
  have hPout : ‖outStateProj H₁ xLdmOut‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, outStateProj_def]
    exact Submodule.norm_starProjection_apply_le _ z
  have hPin : ‖inStateProj H₁ xLdmIn‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, inStateProj_def]
    exact Submodule.norm_starProjection_apply_le _ z
  have hSx : ‖stateInputSampleOp H₁ xIn‖ ≤ κ := opNorm_stateInputSampleOp_le H₁ hκ0 hk xIn
  have hZx : ‖(stateOutputSampleOp H₁ xOut).adjoint‖ ≤ κ := by
    rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
    exact opNorm_stateOutputSampleOp_le H₁ hκ0 hk xOut
  rw [nystromStateOp_def]
  calc ‖outStateProj H₁ xLdmOut ∘L (stateOutputSampleOp H₁ xOut).adjoint ∘L
          Ring.inverse K_tilde ∘L stateInputSampleOp H₁ xIn ∘L inStateProj H₁ xLdmIn‖
      ≤ ‖outStateProj H₁ xLdmOut‖ * ‖(stateOutputSampleOp H₁ xOut).adjoint ∘L
          Ring.inverse K_tilde ∘L stateInputSampleOp H₁ xIn ∘L inStateProj H₁ xLdmIn‖ :=
        opNorm_comp_le _ _
    _ ≤ 1 * (‖(stateOutputSampleOp H₁ xOut).adjoint‖ *
          ‖Ring.inverse K_tilde ∘L stateInputSampleOp H₁ xIn ∘L inStateProj H₁ xLdmIn‖) := by
        gcongr; exact opNorm_comp_le _ _
    _ ≤ 1 * (κ * (‖Ring.inverse K_tilde‖ *
          (‖stateInputSampleOp H₁ xIn‖ * ‖inStateProj H₁ xLdmIn‖))) := by
        gcongr
        exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
          (norm_nonneg _))
    _ ≤ 1 * (κ * (γ⁻¹ * (κ * 1))) := by gcongr
    _ = κ ^ 2 / γ := by ring

private lemma witness_operators_eq {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [RKHS ℝ H₁ (Fin 2) ℝ]
    (hker : RKHS.kernel H₁ = (1 : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ)))
    {k : ℕ} (hk_pos : 0 < k) :
    let n : ℕ := k + k
    let xIn : Fin (k + k) → Fin 2 := Fin.addCases (fun _ ↦ 0) (fun _ ↦ 1)
    let xOut : Fin (k + k) → Fin 2 := Fin.addCases (fun _ ↦ 0) (fun _ ↦ 1)
    let uIn : Fin (k + k) → EuclideanSpace ℝ (Fin 1) :=
      Fin.addCases (fun _ ↦ WithLp.toLp 2 ![1]) (fun _ ↦ 0)
    let α := {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard k}
    let A := koopmanStateOp H₁ xIn xOut uIn 2
    let B := koopmanCtrlOpB H₁ xIn xOut uIn 2
    (∀ f : H₁, A f = (f 0 / 6 : ℝ) • featureMap H₁ 0 + (f 1 / 5 : ℝ) • featureMap H₁ 1) ∧
      (∀ u : EuclideanSpace ℝ (Fin 1), B u = (u 0 / 6 : ℝ) • featureMap H₁ 0) ∧
      A ≠ 0 ∧ B ≠ 0 ∧
      ∃ s : α,
        nystromStateOp H₁ xIn xOut uIn (subsetLandmarks xIn s) (subsetLandmarks xOut s) 2 ≠ A := by
  intro n xIn xOut uIn α A B
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let v₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (Fin.addCases (fun _ : Fin k ↦ c) (fun _ : Fin k ↦ 0))
  let v₁ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (Fin.addCases (fun _ : Fin k ↦ 0) (fun _ : Fin k ↦ c))
  have hc_sq : (k : ℝ) * c ^ 2 = 1 / 2 := by
    have hn_eq : (n : ℝ) = 2 * (k : ℝ) := by dsimp only [n]; push_cast; ring
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), hn_eq]
    have hkR : (k : ℝ) ≠ 0 := by positivity
    field_simp [hkR]
  have hv₀₀ : ⟪v₀, v₀⟫_ℝ = 1 / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_add]
    simp only [v₀, star_trivial, Fin.addCases_left, Fin.addCases_right, mul_zero,
      Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith [hc_sq]
  have hv₁₁ : ⟪v₁, v₁⟫_ℝ = 1 / 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_add]
    simp only [v₁, star_trivial, Fin.addCases_left, Fin.addCases_right, mul_zero,
      Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith [hc_sq]
  have hv₀₁ : ⟪v₀, v₁⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_add]
    simp only [v₀, v₁, star_trivial, Fin.addCases_left, Fin.addCases_right, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  have hv₁₀ : ⟪v₁, v₀⟫_ℝ = 0 := by rw [real_inner_comm, hv₀₁]
  have hSx_eq (f : H₁) : stateInputSampleOp H₁ xIn f = f 0 • v₀ + f 1 • v₁ := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp only [stateInputSampleOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        v₀, v₁, xIn, c, Fin.addCases_left, Fin.addCases_right, mul_zero, add_zero, zero_add] <;>
      rw [mul_comm]
  have hZx_eq (f : H₁) : stateOutputSampleOp H₁ xOut f = f 0 • v₀ + f 1 • v₁ := by
    rw [stateOutputSampleOp_def]; exact hSx_eq f
  have hSu_eq (u : EuclideanSpace ℝ (Fin 1)) : ctrlInputSampleOp uIn u = u 0 • v₀ := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp only [ctrlInputSampleOp_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, uIn, v₀,
        c, Fin.addCases_left, Fin.addCases_right, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, star_trivial, mul_one,
        mul_zero]
    rw [mul_comm]
  have hSx_adj_v₀ : (stateInputSampleOp H₁ xIn).adjoint v₀ = (1 / 2 : ℝ) • featureMap H₁ 0 := by
    refine ext_inner_left ℝ fun g ↦ ?_
    rw [adjoint_inner_right, hSx_eq g, inner_add_left, inner_smul_left, inner_smul_left,
      starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial, hv₀₀, hv₁₀, mul_zero,
      add_zero, inner_smul_right, inner_featureMap]
    ring
  have hSx_adj_v₁ : (stateInputSampleOp H₁ xIn).adjoint v₁ = (1 / 2 : ℝ) • featureMap H₁ 1 := by
    refine ext_inner_left ℝ fun g ↦ ?_
    rw [adjoint_inner_right, hSx_eq g, inner_add_left, inner_smul_left, inner_smul_left,
      starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial, hv₀₁, hv₁₁, mul_zero,
      zero_add, inner_smul_right, inner_featureMap]
    ring
  have hZx_adj_v₀ : (stateOutputSampleOp H₁ xOut).adjoint v₀ = (1 / 2 : ℝ) • featureMap H₁ 0 := by
    rw [stateOutputSampleOp_def]; exact hSx_adj_v₀
  have hZx_adj_v₁ : (stateOutputSampleOp H₁ xOut).adjoint v₁ = (1 / 2 : ℝ) • featureMap H₁ 1 := by
    rw [stateOutputSampleOp_def]; exact hSx_adj_v₁
  have hSu_adj_v₀ : (ctrlInputSampleOp uIn).adjoint v₀ = (1 / 2 : ℝ) • WithLp.toLp 2 ![1] := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [adjoint_inner_right, hSu_eq u, inner_smul_left, starRingEnd_apply, star_trivial, hv₀₀,
      inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp; ring
  have hSu_adj_v₁ : (ctrlInputSampleOp uIn).adjoint v₁ = 0 := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [adjoint_inner_right, hSu_eq u, inner_smul_left, starRingEnd_apply, star_trivial, hv₀₁,
      mul_zero, inner_zero_right]
  have hf00 : featureMap H₁ 0 0 = 1 := by simp [featureMap_apply, hker]
  have hf01 : featureMap H₁ 0 1 = 0 := by simp [featureMap_apply, hker]
  have hf10 : featureMap H₁ 1 0 = 0 := by simp [featureMap_apply, hker]
  have hf11 : featureMap H₁ 1 1 = 1 := by simp [featureMap_apply, hker]
  have hlin0 (a b : ℝ) : (a • featureMap H₁ 0 + b • featureMap H₁ 1) 0 = a := by
    simp only [RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf00, hf10,
      mul_one, mul_zero, add_zero]
  have hlin1 (a b : ℝ) : (a • featureMap H₁ 0 + b • featureMap H₁ 1) 1 = b := by
    simp only [RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf01, hf11,
      mul_zero, mul_one, zero_add]
  set G_gram :=
    compoundSampleOp H₁ xIn uIn ∘L (compoundSampleOp H₁ xIn uIn).adjoint + (2 : ℝ) • 1
  have hG_unit : IsUnit G_gram := isUnit_comp_adjoint_add_smul _ two_pos
  have hGv₀ : G_gram v₀ = (3 : ℝ) • v₀ := by
    rw [add_apply, comp_apply, compoundSampleOp_adjoint_apply, compoundSampleOp_apply,
      hSx_adj_v₀, hSu_adj_v₀, map_smul, map_smul, hSx_eq, hSu_eq, hf00, hf01, one_smul, zero_smul,
      add_zero]
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_apply, one_apply_eq_self, Fin.isValue,
        Matrix.cons_val_zero, smul_eq_mul, v₀, Fin.addCases_left, Fin.addCases_right,
        mul_zero, add_zero]
    ring
  have hGv₁ : G_gram v₁ = (5 / 2 : ℝ) • v₁ := by
    rw [add_apply, comp_apply, compoundSampleOp_adjoint_apply, compoundSampleOp_apply,
      hSx_adj_v₁, hSu_adj_v₁, map_smul, map_zero, hSx_eq, hf10, hf11, zero_smul, one_smul,
      zero_add, add_zero]
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_apply, one_apply_eq_self,
        smul_eq_mul, v₁, Fin.addCases_left, Fin.addCases_right, mul_zero, zero_add]
    ring
  have hGinv_v₀ : Ring.inverse G_gram v₀ = (1 / 3 : ℝ) • v₀ := by
    simpa [one_div] using ringInverse_apply_eigen hG_unit (by norm_num : (3 : ℝ) ≠ 0) hGv₀
  have hGinv_v₁ : Ring.inverse G_gram v₁ = (2 / 5 : ℝ) • v₁ := by
    simpa [inv_div] using ringInverse_apply_eigen hG_unit (by norm_num : (5 / 2 : ℝ) ≠ 0) hGv₁
  have hA_eq (f : H₁) :
      A f = (f 0 / 6 : ℝ) • featureMap H₁ 0 + (f 1 / 5 : ℝ) • featureMap H₁ 1 := by
    rw [show A f = (stateOutputSampleOp H₁ xOut).adjoint
        (Ring.inverse G_gram (stateInputSampleOp H₁ xIn f)) from by
      simp only [A, koopmanStateOp_def, comp_apply]; rfl]
    rw [hSx_eq f, map_add, map_smul, map_smul, hGinv_v₀, hGinv_v₁,
      map_add, map_smul, map_smul, map_smul, map_smul, hZx_adj_v₀, hZx_adj_v₁]
    simp only [smul_smul]
    congr 1 <;> congr 1 <;> ring
  have hB_eq (u : EuclideanSpace ℝ (Fin 1)) : B u = (u 0 / 6 : ℝ) • featureMap H₁ 0 := by
    rw [show B u = (stateOutputSampleOp H₁ xOut).adjoint
        (Ring.inverse G_gram (ctrlInputSampleOp uIn u)) from by
      simp only [B, koopmanCtrlOpB_def, comp_apply]; rfl]
    rw [hSu_eq u, map_smul, hGinv_v₀, map_smul, map_smul, hZx_adj_v₀]
    simp only [smul_smul]
    congr 1; ring
  have hA_ne : A ≠ 0 := by
    intro h0
    have hval := congrArg (fun T : H₁ →L[ℝ] H₁ ↦ T (featureMap H₁ 0) 0) h0
    simp only [hA_eq, zero_apply, RKHS.coe_zero, Pi.zero_apply, hlin0, hf00] at hval
    norm_num at hval
  have hB_ne : B ≠ 0 := by
    intro h0
    have hval := congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] H₁ ↦
      T (WithLp.toLp 2 ![1]) 0) h0
    simp only [hB_eq, zero_apply, RKHS.coe_zero, Pi.zero_apply, RKHS.coe_smul, Pi.smul_apply,
      smul_eq_mul, hf00, Fin.isValue, Matrix.cons_val_zero] at hval
    norm_num at hval
  have hNys_diff : ∃ s : α,
      nystromStateOp H₁ xIn xOut uIn (subsetLandmarks xIn s) (subsetLandmarks xOut s) 2 ≠ A := by
    let s₁ : Finset (Fin n) := Finset.image (Fin.castAdd k) Finset.univ
    have hs₁_card : s₁.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa [Fin.ext_iff] using h),
        Finset.card_univ, Fintype.card_fin]
    have hmem₁ : s₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs₁_card⟩
    refine ⟨⟨s₁, hmem₁⟩, fun heq ↦ ?_⟩
    have hproj0 : inStateProj H₁ (subsetLandmarks xIn ⟨s₁, hmem₁⟩) (featureMap H₁ 1) = 0 := by
      rw [inStateProj_def, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
      intro z hz
      rw [inLandmarkSubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hz
      obtain ⟨c_fn, hc_fn⟩ := hz
      rw [← hc_fn, sum_inner]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial, subsetLandmarks_def]
      dsimp only
      have hmem_j : s₁.orderEmbOfFin (Finset.mem_powersetCard.mp hmem₁).2 j ∈ s₁ :=
        Finset.orderEmbOfFin_mem s₁ _ j
      simp only [s₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem_j
      obtain ⟨r, hr⟩ := hmem_j
      have hx :
          xIn ((⟨s₁, hmem₁⟩ : α).val.orderEmbOfFin (Finset.mem_powersetCard.mp hmem₁).2 j) =
            0 := by
        change xIn (s₁.orderEmbOfFin (Finset.mem_powersetCard.mp hmem₁).2 j) = 0
        rw [← hr]; exact Fin.addCases_left r
      rw [hx, featureMap_inner, hf10, mul_zero]
    have h0 := congrArg (fun T : H₁ →L[ℝ] H₁ ↦ T (featureMap H₁ 1) 1) heq
    rw [nystromStateOp_def, comp_apply, comp_apply, comp_apply, comp_apply, hproj0,
      map_zero, map_zero, map_zero, map_zero, RKHS.coe_zero, Pi.zero_apply, hA_eq, hlin1, hf11]
      at h0
    norm_num at h0
  exact ⟨hA_eq, hB_eq, hA_ne, hB_ne, hNys_diff⟩

private lemma witness_dare_and_threshold {H₁ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [RKHS ℝ H₁ (Fin 2) ℝ]
    (hker : RKHS.kernel H₁ = (1 : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ)))
    (A : H₁ →L[ℝ] H₁) (B : EuclideanSpace ℝ (Fin 1) →L[ℝ] H₁)
    (Q P : H₁ →L[ℝ] H₁)
    (hA_eq : ∀ f : H₁, A f = (f 0 / 6 : ℝ) • featureMap H₁ 0 + (f 1 / 5 : ℝ) • featureMap H₁ 1)
    (hB_eq : ∀ u : EuclideanSpace ℝ (Fin 1), B u = (u 0 / 6 : ℝ) • featureMap H₁ 0)
    (hQ_eq : ∀ f : H₁, Q f = ((37 / 19 : ℝ) * f 0) • featureMap H₁ 0 + f 1 • featureMap H₁ 1)
    (hP_eq : ∀ f : H₁,
      P f = (2 * f 0) • featureMap H₁ 0 + ((25 / 24 : ℝ) * f 1) • featureMap H₁ 1) :
    let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
    let ρ : ℝ := 1 / 2
    0 ≤ Q ∧ (1 : H₁ →L[ℝ] H₁) ≤ Q ∧ (1 : H₁ →L[ℝ] H₁) ≤ P ∧
      riccatiOp A B Q R P = P ∧
      gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ ∧
      (1 / 100000 : ℝ) ≤ endToEndThreshold A B R P ρ := by
  intro R ρ
  have hf00 : featureMap H₁ 0 0 = 1 := by simp [featureMap_apply, hker]
  have hf01 : featureMap H₁ 0 1 = 0 := by simp [featureMap_apply, hker]
  have hf10 : featureMap H₁ 1 0 = 0 := by simp [featureMap_apply, hker]
  have hf11 : featureMap H₁ 1 1 = 1 := by simp [featureMap_apply, hker]
  have hlin0 (a b : ℝ) : (a • featureMap H₁ 0 + b • featureMap H₁ 1) 0 = a := by
    simp only [RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf00, hf10,
      mul_one, mul_zero, add_zero]
  have hlin1 (a b : ℝ) : (a • featureMap H₁ 0 + b • featureMap H₁ 1) 1 = b := by
    simp only [RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hf01, hf11,
      mul_zero, mul_one, zero_add]
  have hQ_nn : 0 ≤ Q := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_, fun f ↦ ?_⟩
    · rw [rkhs_finTwo_inner hker, rkhs_finTwo_inner hker]
      simp only [ContinuousLinearMap.coe_coe, hQ_eq, hlin0, hlin1]
      ring
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, rkhs_finTwo_inner hker,
        hQ_eq, hlin0, hlin1]
      nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  have h1Q : (1 : H₁ →L[ℝ] H₁) ≤ Q := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_, fun f ↦ ?_⟩
    · rw [rkhs_finTwo_inner hker, rkhs_finTwo_inner hker]
      simp only [ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, RKHS.coe_sub,
        Pi.sub_apply, hQ_eq, hlin0, hlin1]
      ring
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, rkhs_finTwo_inner hker]
      simp only [sub_apply, one_apply_eq_self, RKHS.coe_sub, Pi.sub_apply, hQ_eq, hlin0, hlin1]
      nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  have h1P : (1 : H₁ →L[ℝ] H₁) ≤ P := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun f g ↦ ?_, fun f ↦ ?_⟩
    · rw [rkhs_finTwo_inner hker, rkhs_finTwo_inner hker]
      simp only [ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, RKHS.coe_sub,
        Pi.sub_apply, hP_eq, hlin0, hlin1]
      ring
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, rkhs_finTwo_inner hker]
      simp only [sub_apply, one_apply_eq_self, RKHS.coe_sub, Pi.sub_apply, hP_eq, hlin0, hlin1]
      nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  have hA_adj : A.adjoint = A := by
    rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff]; intro f g
    rw [rkhs_finTwo_inner hker, rkhs_finTwo_inner hker, hA_eq, hA_eq, hlin0, hlin1, hlin0, hlin1]
    ring
  have hB_adj (f : H₁) : B.adjoint f = (f 0 / 6 : ℝ) • WithLp.toLp 2 ![1] := by
    refine ext_inner_left ℝ fun u ↦ ?_
    rw [adjoint_inner_right, rkhs_finTwo_inner hker, hB_eq u, inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hf00, hf01, mul_one, mul_zero,
      Fin.isValue, Matrix.cons_val_zero, star_trivial]
    ring
  have hH_eq : controlHessian B R P = (19 / 18 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] _) := by
    ext u i; fin_cases i
    simp [R, controlHessian_apply, hB_eq, hP_eq, hB_adj, hf00, hf01]
    ring
  have hH_inv :
      Ring.inverse (controlHessian B R P) =
        (18 / 19 : ℝ) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] _) := by
    set I₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
    have hu : IsUnit ((19 / 18 : ℝ) • I₁) := by
      refine ⟨⟨(19 / 18 : ℝ) • I₁, (18 / 19 : ℝ) • I₁, ?_, ?_⟩, rfl⟩ <;>
        · dsimp only [I₁]
          rw [smul_mul_smul_comm, one_mul]
          norm_num
    rw [hH_eq]
    calc Ring.inverse ((19 / 18 : ℝ) • I₁)
        = (Ring.inverse ((19 / 18 : ℝ) • I₁) * ((19 / 18 : ℝ) • I₁)) * ((18 / 19 : ℝ) • I₁) := by
          dsimp only [I₁]
          rw [mul_assoc, smul_mul_smul_comm, one_mul,
            show (19 / 18 : ℝ) * (18 / 19) = 1 by norm_num, one_smul, mul_one]
      _ = (18 / 19 : ℝ) • I₁ := by rw [Ring.inverse_mul_cancel _ hu, one_mul]
  have hdare : riccatiOp A B Q R P = P := by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hPA : P (A f) =
        (f 0 / 3 : ℝ) • featureMap H₁ 0 + ((5 / 24 : ℝ) * f 1) • featureMap H₁ 1 := by
      rw [hP_eq, hA_eq f, hlin0, hlin1]
      congr 1 <;> congr 1 <;> ring
    have hBAPA : B.adjoint (P (A f)) = (f 0 / 18 : ℝ) • WithLp.toLp 2 ![1] := by
      rw [hB_adj, hPA, hlin0]
      congr 1; ring
    have hHBAPA : B (Ring.inverse (controlHessian B R P) (B.adjoint (P (A f)))) =
        (f 0 / 114 : ℝ) • featureMap H₁ 0 := by
      rw [hBAPA, hH_inv, smul_apply, one_apply_eq_self, hB_eq]
      simp only [PiLp.smul_apply, Fin.isValue, Matrix.cons_val_zero, smul_eq_mul, mul_one,
        smul_smul]
      congr 1; ring
    have hPH : P (B (Ring.inverse (controlHessian B R P) (B.adjoint (P (A f))))) =
        (f 0 / 57 : ℝ) • featureMap H₁ 0 := by
      rw [hHBAPA, hP_eq]
      simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hf00, hf01, mul_one, mul_zero]
      rw [zero_smul, add_zero]
      congr 1; ring
    have hAPA : A.adjoint (P (A f)) =
        (f 0 / 18 : ℝ) • featureMap H₁ 0 + (f 1 / 24 : ℝ) • featureMap H₁ 1 := by
      rw [hA_adj, hA_eq, hPA, hlin0, hlin1]
      congr 1 <;> congr 1 <;> ring
    have hAPH : A.adjoint (P (B (Ring.inverse (controlHessian B R P) (B.adjoint (P (A f)))))) =
        (f 0 / 342 : ℝ) • featureMap H₁ 0 := by
      rw [hA_adj, hA_eq, hPH]
      simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hf00, hf01, mul_one, mul_zero,
        zero_div]
      rw [zero_smul, add_zero]
      congr 1; ring
    rw [riccatiOp_apply, hQ_eq, hAPA, hAPH, hP_eq]
    refine RKHS.ext fun i ↦ ?_
    fin_cases i <;>
      simp only [RKHS.coe_sub, RKHS.coe_add, RKHS.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] <;>
      ring
  have hK_eq (f : H₁) :
      riccatiGain A B R P f = (-(1 / 19 : ℝ) * f 0) • WithLp.toLp 2 ![1] := by
    rw [riccatiGain_apply, hH_inv, smul_apply, one_apply_eq_self, hB_adj, hP_eq, hlin0,
      hA_eq, hlin0, smul_smul, ← neg_smul]
    congr 1; ring
  have hL_eq (f : H₁) :
      (A + B ∘L riccatiGain A B R P) f =
        ((3 / 19 : ℝ) * f 0) • featureMap H₁ 0 + (f 1 / 5 : ℝ) • featureMap H₁ 1 := by
    rw [add_apply, comp_apply, hK_eq f, hB_eq, hA_eq]
    refine RKHS.ext fun i ↦ ?_
    fin_cases i <;>
      simp only [RKHS.coe_add, RKHS.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        PiLp.smul_apply, Fin.isValue, Matrix.cons_val_zero] <;>
      ring
  have hnorm_sq (f : H₁) : ‖f‖ ^ 2 = f 0 ^ 2 + f 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, rkhs_finTwo_inner hker f f]; ring
  have hL_norm_le : ‖A + B ∘L riccatiGain A B R P‖ ≤ 1 / 5 := by
    refine opNorm_le_bound _ (by norm_num) fun f ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg f)), mul_pow,
      hnorm_sq, hnorm_sq, hL_eq, hlin0, hlin1]
    nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  have hNontriv : Nontrivial H₁ := ⟨⟨featureMap H₁ 0, 0, fun h0 ↦ by
    have := congrArg (fun g : H₁ ↦ g 0) h0
    rw [hf00, RKHS.coe_zero, Pi.zero_apply] at this
    norm_num at this⟩⟩
  have _ := hNontriv
  have hL_rad : gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ :=
    (gelfandRadius_le_norm _).trans_lt (hL_norm_le.trans_lt (by norm_num [ρ]))
  have hL_norm_lt : ‖A + B ∘L riccatiGain A B R P‖ ≤ ρ := hL_norm_le.trans (by norm_num [ρ])
  have hτ_eq : (A + B ∘L riccatiGain A B R P).stabilityConst ρ = 1 :=
    ContinuousLinearMap.stabilityConst_eq_one_of_norm_le _ (by norm_num [ρ]) hL_norm_lt
  have hA_norm_le : ‖A‖ ≤ 1 / 5 := by
    refine opNorm_le_bound _ (by norm_num) fun f ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg f)), mul_pow,
      hnorm_sq, hnorm_sq, hA_eq, hlin0, hlin1]
    nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  have hP_norm_le : ‖P‖ ≤ 2 := by
    refine opNorm_le_bound _ (by norm_num) fun f ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg f)), mul_pow,
      hnorm_sq, hnorm_sq, hP_eq, hlin0, hlin1]
    nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  have hB_norm_eq : ‖B‖ = 1 / 6 := by
    refine le_antisymm (opNorm_le_bound _ (by norm_num) fun u ↦ ?_) ?_
    · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg u)), mul_pow,
        hnorm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [hB_eq, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hf00, hf01, mul_one, mul_zero,
        Real.norm_eq_abs, sq_abs, Fin.isValue]
      nlinarith [sq_nonneg (u 0)]
    · have h1 : ‖WithLp.toLp 2 (![1] : Fin 1 → ℝ)‖ = 1 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp
      have h2 : ‖B (WithLp.toLp 2 (![1] : Fin 1 → ℝ))‖ = 1 / 6 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hnorm_sq, hB_eq]
        simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hf00, hf01, mul_one, mul_zero,
          Fin.isValue, Matrix.cons_val_zero]
        norm_num
      simpa only [h1, mul_one, h2] using B.le_opNorm (WithLp.toLp 2 (![1] : Fin 1 → ℝ))
  have hK_norm_le : ‖riccatiGain A B R P‖ ≤ 1 / 19 := by
    refine opNorm_le_bound _ (by norm_num) fun f ↦ ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg f)), mul_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hnorm_sq]
    simp only [hK_eq, Fin.isValue, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_fin_one, mul_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (f 0), sq_nonneg (f 1)]
  have hR_inv : ‖Ring.inverse R‖ = 1 := by dsimp only [R]; rw [Ring.inverse_one, norm_one]
  have hΓ_le : gammaConst A B P (riccatiGain A B R P) ≤ 3 := by
    rw [gammaConst_def]
    have hmax : max (max ‖A‖ ‖B‖) (max ‖P‖ ‖riccatiGain A B R P‖) ≤ 2 :=
      max_le (max_le (hA_norm_le.trans (by norm_num)) (hB_norm_eq ▸ by norm_num))
        (max_le hP_norm_le (hK_norm_le.trans (by norm_num)))
    linarith
  have hC_P_le : riccatiErrorConst A B R P ρ ≤ 600 := by
    rw [riccatiErrorConst_def, hτ_eq, hB_norm_eq, hR_inv]
    have hA1 : ‖A‖ + 1 ≤ 6 / 5 := by linarith
    have hP1 : ‖P‖ + 1 ≤ 3 := by linarith
    have hA1_0 : 0 ≤ ‖A‖ + 1 := by linarith [norm_nonneg A]
    have hP1_0 : 0 ≤ ‖P‖ + 1 := by linarith [norm_nonneg P]
    have hsqA : (‖A‖ + 1) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 := by gcongr
    have hsqP : (‖P‖ + 1) ^ 2 ≤ (3 : ℝ) ^ 2 := by gcongr
    have hmul : (‖A‖ + 1) ^ 2 * (‖P‖ + 1) ^ 2 ≤ (6 / 5 : ℝ) ^ 2 * 3 ^ 2 :=
      mul_le_mul hsqA hsqP (by positivity) (by positivity)
    have hfrac_eq : (1 : ℝ) ^ 2 / (1 - ρ ^ 2) = 4 / 3 := by norm_num [ρ]
    rw [hfrac_eq]
    nlinarith
  have hThresh_ge : (1 / 100000 : ℝ) ≤ endToEndThreshold A B R P ρ := by
    have hC_pos : 0 < riccatiErrorConst A B R P ρ :=
      zero_lt_one.trans_le (one_le_riccatiErrorConst A B R P hL_rad (by norm_num [ρ]))
    have hΓ_pos : 0 < gammaConst A B P (riccatiGain A B R P) :=
      zero_lt_one.trans_le (one_le_gammaConst A B P _)
    have h1 : (1 / 100000 : ℝ) ≤ ‖B‖ := by rw [hB_norm_eq]; norm_num
    have h2 : (1 / 100000 : ℝ) ≤
        (1 / 192) * (1 / (‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1))) *
          ((1 - ρ ^ 2) ^ 2 / ((A + B ∘L riccatiGain A B R P).stabilityConst ρ) ^ 4) *
          (‖A‖ + 1)⁻¹ ^ 2 * (‖P‖ + 1)⁻¹ ^ 2 * (‖B‖ + 1)⁻¹ ^ 3 *
          (‖Ring.inverse R‖ + 1)⁻¹ ^ 2 := by
      rw [hτ_eq, hB_norm_eq, hR_inv]
      have hL_sq : ‖A + B ∘L riccatiGain A B R P‖ ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
        have := norm_nonneg (A + B ∘L riccatiGain A B R P); gcongr
      have hLP_pos : 0 < ‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1) := by positivity
      have hLP_le : ‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1) ≤ (1 / 5 : ℝ) ^ 2 + 3 := by
        linarith
      have hLP_inv :
          (1 / ((1 / 5 : ℝ) ^ 2 + 3)) ≤
            1 / (‖A + B ∘L riccatiGain A B R P‖ ^ 2 + (‖P‖ + 1)) := by
        gcongr
      have hA_inv : (6 / 5 : ℝ)⁻¹ ≤ (‖A‖ + 1)⁻¹ := by
        gcongr; linarith [norm_nonneg A]
      have hP_inv : (3 : ℝ)⁻¹ ≤ (‖P‖ + 1)⁻¹ := by
        gcongr; linarith [norm_nonneg P]
      have hA_inv_sq : (6 / 5 : ℝ)⁻¹ ^ 2 ≤ (‖A‖ + 1)⁻¹ ^ 2 := by gcongr
      have hP_inv_sq : (3 : ℝ)⁻¹ ^ 2 ≤ (‖P‖ + 1)⁻¹ ^ 2 := by gcongr
      have hrho_eq : ((1 - ρ ^ 2) ^ 2 / (1 : ℝ) ^ 4) = 9 / 16 := by norm_num [ρ]
      rw [hrho_eq]
      calc (1 / 100000 : ℝ)
          ≤ (1 / 192) * (1 / ((1 / 5 : ℝ) ^ 2 + 3)) * (9 / 16) *
              (6 / 5 : ℝ)⁻¹ ^ 2 * (3 : ℝ)⁻¹ ^ 2 * (1 / 6 + 1 : ℝ)⁻¹ ^ 3 *
              (1 + 1 : ℝ)⁻¹ ^ 2 := by norm_num
        _ ≤ _ := by gcongr
    have h3 : (1 / 100000 : ℝ) ≤ (riccatiErrorConst A B R P ρ)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hC_pos]; linarith
    have h4 : (1 / 100000 : ℝ) ≤
        (1 - ρ) / (6 * ‖B‖ * (gammaConst A B P (riccatiGain A B R P)) ^ 3 *
          (A + B ∘L riccatiGain A B R P).stabilityConst ρ * riccatiErrorConst A B R P ρ) := by
      rw [hτ_eq, hB_norm_eq]
      have hΓ_cube : (gammaConst A B P (riccatiGain A B R P)) ^ 3 ≤ 3 ^ 3 := by gcongr
      have hden_le :
          6 * (1 / 6 : ℝ) * (gammaConst A B P (riccatiGain A B R P)) ^ 3 * 1 *
            riccatiErrorConst A B R P ρ ≤ 6 * (1 / 6) * 3 ^ 3 * 1 * 600 := by
        gcongr
      rw [le_div_iff₀ (by positivity)]
      have hnum : (1 - ρ) = 1 / 2 := by norm_num [ρ]
      linarith
    rw [endToEndThreshold_def]
    exact le_min h1 (le_min h2 (le_min h3 h4))
  exact ⟨hQ_nn, h1Q, h1P, hdare, hL_rad, hThresh_ge⟩

private lemma witness_endToEndRate_rkhs_finTwo_aux (k : ℕ) (hk : k = 10 ^ 14) :
    let K : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ) := 1
    let _ : Fact K.PosSemidef := ⟨Matrix.PosDef.one.posSemidef⟩
    let H₁ := RKHS.OfKernel K
    let n : ℕ := k + k
    let m : ℕ := k
    let xIn : Fin (k + k) → Fin 2 := Fin.addCases (fun _ ↦ 0) (fun _ ↦ 1)
    let xOut : Fin (k + k) → Fin 2 := Fin.addCases (fun _ ↦ 0) (fun _ ↦ 1)
    let uIn : Fin (k + k) → EuclideanSpace ℝ (Fin 1) :=
      Fin.addCases (fun _ ↦ WithLp.toLp 2 ![1]) (fun _ ↦ 0)
    let α := {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}
    let μ₂ : Measure (α × α) := (Fintype.card (α × α) : ℝ≥0∞)⁻¹ • Measure.count
    let SIn : α × α → α := Prod.fst
    let SOut : α × α → α := Prod.snd
    let A := koopmanStateOp H₁ xIn xOut uIn 2
    let B := koopmanCtrlOpB H₁ xIn xOut uIn 2
    let Q : H₁ →L[ℝ] H₁ :=
      (37 / 19 : ℝ) • InnerProductSpace.rankOne ℝ (featureMap H₁ 0) (featureMap H₁ 0) +
        InnerProductSpace.rankOne ℝ (featureMap H₁ 1) (featureMap H₁ 1)
    let P : H₁ →L[ℝ] H₁ :=
      (2 : ℝ) • InnerProductSpace.rankOne ℝ (featureMap H₁ 0) (featureMap H₁ 0) +
        (25 / 24 : ℝ) • InnerProductSpace.rankOne ℝ (featureMap H₁ 1) (featureMap H₁ 1)
    let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
    let ρ : ℝ := 1 / 2
    let ε := nystromSampleRate 1 2 (1 / 2) m
    IsBoundedKernel H₁ 1 ∧
      0 < m ∧ m < n ∧ SIn ≠ SOut ∧
      A ≠ 0 ∧ B ≠ 0 ∧
      (∃ s : α,
        nystromStateOp H₁ xIn xOut uIn
          (subsetLandmarks xIn s) (subsetLandmarks xOut s) 2 ≠ A) ∧
      0 ≤ Q ∧ (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≤ R ∧
      (1 : H₁ →L[ℝ] H₁) ≤ P ∧
      riccatiOp A B Q R P = P ∧
      gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ ∧ ρ < 1 ∧
      ε < endToEndThreshold A B R P ρ ∧
      ∃ Ptilde : (α × α) → H₁ →L[ℝ] H₁,
        (∀ ω, 0 ≤ Ptilde ω ∧
          riccatiOp
            (nystromStateOp H₁ xIn xOut uIn
              (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2)
            (nystromCtrlOpB H₁ xIn xOut uIn
              (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2)
            Q R (Ptilde ω) = Ptilde ω) ∧
        1 / 2 ≤ μ₂.real {ω |
          let Atilde := nystromStateOp H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2
          let Btilde := nystromCtrlOpB H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2
          ‖Atilde - A‖ ≤ ε ∧ ‖Btilde - B‖ ≤ ε ∧
          ‖P - Ptilde ω‖ ≤ riccatiErrorConst A B R P ρ * ε ∧
          ∀ x₀ : Fin 2,
            lqrObjective A B Q R (riccatiGain Atilde Btilde R (Ptilde ω)) (featureMap H₁ x₀) -
              lqrObjective A B Q R (riccatiGain A B R P) (featureMap H₁ x₀) ≤
              lqrExcessCostConst A B R P 1 ρ * ε ^ 2} := by
  intro K _ H₁ n m xIn xOut uIn α μ₂ SIn SOut A B Q P R ρ ε
  have hker : RKHS.kernel H₁ = K := RKHS.OfKernel.kernel_ofKernel
  have hbk : IsBoundedKernel H₁ 1 := by
    rw [isBoundedKernel_iff]; refine ⟨zero_le_one, fun x ↦ ?_⟩; rw [hker]; fin_cases x <;> simp [K]
  have hk_pos : 0 < k := by rw [hk]; positivity
  have hm_pos : 0 < m := hk_pos
  have hmn_lt : m < n := by change k < k + k; omega
  have hmn : m ≤ n := hmn_lt.le
  have hα : Nonempty α := by
    obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa [Finset.card_univ, Fintype.card_fin] using hmn)
    exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨hs, hsc⟩⟩⟩
  let _ : Nonempty α := hα
  obtain ⟨hSIn, hSOut⟩ := isUniformFintype_proj_prod' (α := α)
  have hS_ne : SIn ≠ SOut := by
    intro heq
    let s₁ : Finset (Fin n) := Finset.image (Fin.castAdd k) Finset.univ
    let s₂ : Finset (Fin n) := Finset.image (Fin.natAdd k) Finset.univ
    have hs₁_card : s₁.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa [Fin.ext_iff] using h),
        Finset.card_univ, Fintype.card_fin]
    have hs₂_card : s₂.card = m := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by simpa [Fin.ext_iff] using h),
        Finset.card_univ, Fintype.card_fin]
    have hmem₁ : s₁ ∈ (Finset.univ : Finset (Fin n)).powersetCard m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs₁_card⟩
    have hmem₂ : s₂ ∈ (Finset.univ : Finset (Fin n)).powersetCard m :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs₂_card⟩
    have hval : s₁ = s₂ := congrArg Subtype.val (congrFun heq (⟨s₁, hmem₁⟩, ⟨s₂, hmem₂⟩))
    have h0 : Fin.castAdd k ⟨0, hk_pos⟩ ∈ s₂ := by
      rw [← hval]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp only [s₂, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff,
      Fin.val_natAdd, Fin.val_castAdd] at h0
    obtain ⟨j, hj⟩ := h0
    omega
  obtain ⟨hA_eq, hB_eq, hA_ne, hB_ne, hNys_diff⟩ := witness_operators_eq hker hk_pos
  have hQ_eq (f : H₁) : Q f = ((37 / 19 : ℝ) * f 0) • featureMap H₁ 0 + f 1 • featureMap H₁ 1 := by
    simp only [Q, add_apply, smul_apply, InnerProductSpace.rankOne_apply, featureMap_inner,
      smul_smul]
  have hP_eq (f : H₁) :
      P f = (2 * f 0) • featureMap H₁ 0 + ((25 / 24 : ℝ) * f 1) • featureMap H₁ 1 := by
    simp only [P, add_apply, smul_apply, InnerProductSpace.rankOne_apply, featureMap_inner,
      smul_smul]
  obtain ⟨hQ_nn, h1Q, h1P, hdare, hL_rad, hThresh_ge⟩ :=
    witness_dare_and_threshold hker A B Q P hA_eq hB_eq hQ_eq hP_eq
  have hm_real : (m : ℝ) = (10 ^ 14 : ℝ) := by dsimp only [m]; rw [hk]; norm_num
  have hε_lt : ε < endToEndThreshold A B R P ρ := by
    have hlog2 : Real.log 2 ≤ 1 := by
      simpa only [Real.log_exp] using Real.log_le_log zero_lt_two
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
    have hlog_bd : Real.log (8 * (m : ℝ) / (5 * (1 / 2 : ℝ))) ≤ 49 := by
      have hle : 8 * (m : ℝ) / (5 * (1 / 2 : ℝ)) ≤ (2 : ℝ) ^ 49 := by rw [hm_real]; norm_num
      calc Real.log (8 * (m : ℝ) / (5 * (1 / 2 : ℝ)))
          ≤ Real.log ((2 : ℝ) ^ 49) := Real.log_le_log (by rw [hm_real]; norm_num) hle
        _ = 49 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 49 * 1 := by gcongr
        _ = 49 := mul_one 49
    have hsqrt_inside :
        Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * (1 / 2 : ℝ)))) ≤
          3 / (2 * 10 ^ 6) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      calc 3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * (1 / 2 : ℝ)))
          ≤ 3 / (m : ℝ) * 49 := mul_le_mul_of_nonneg_left hlog_bd (by positivity)
        _ = 3 / (10 ^ 14 : ℝ) * 49 := by rw [hm_real]
        _ ≤ (3 / (2 * 10 ^ 6 : ℝ)) ^ 2 := by norm_num
    have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hrpow2 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
    have hε_upper : ε < 1 / 100000 := by
      dsimp only [ε]
      rw [nystromSampleRate_def]
      have h1 : (1 : ℝ) / 2 + 1 / Real.sqrt 2 ≤ 3 / 2 := by
        have : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hsqrt2 (Real.sqrt_nonneg _)
        linarith
      have h2 : (48 * (1 : ℝ) ^ 3 / (2 : ℝ) ^ (3 / 2 : ℝ)) ≤ 48 := by
        rw [one_pow, mul_one]
        exact div_le_self (by norm_num) hrpow2
      have hlog_nn : 0 ≤ Real.log (8 * (m : ℝ) / (5 * (1 / 2 : ℝ))) :=
        Real.log_nonneg (by rw [hm_real]; norm_num)
      have hterm1 : ((1 : ℝ) / 2 + 1 / Real.sqrt 2) *
          (4 * 1 *
            Real.sqrt (3 / (m : ℝ) * Real.log (8 * (m : ℝ) / (5 * (1 / 2 : ℝ))))) ≤
          (3 / 2) * (4 * 1 * (3 / (2 * 10 ^ 6))) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left hsqrt_inside (by positivity))
          (by positivity) (by positivity)
      have hterm2 : (48 * (1 : ℝ) ^ 3 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) *
          Real.log (8 * (m : ℝ) / (5 * (1 / 2 : ℝ))) ≤
          48 * (1 / (10 ^ 14 : ℝ)) * 49 :=
        calc (48 * (1 : ℝ) ^ 3 / (2 : ℝ) ^ (3 / 2 : ℝ)) * (1 / (m : ℝ)) *
              Real.log (8 * (m : ℝ) / (5 * (1 / 2 : ℝ)))
            ≤ (48 * (1 / (m : ℝ))) * 49 :=
              mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) hlog_bd hlog_nn
                (by positivity)
          _ = 48 * (1 / (10 ^ 14 : ℝ)) * 49 := by rw [hm_real]
      linarith
    exact hε_upper.trans_le hThresh_ge
  have hStab_nys : ∀ ω : α × α, IsStabilizable
      (nystromStateOp H₁ xIn xOut uIn
        (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2)
      (nystromCtrlOpB H₁ xIn xOut uIn
        (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2) := by
    intro ω
    rw [isStabilizable_def]
    refine ⟨0, ?_⟩
    rw [ContinuousLinearMap.comp_zero, add_zero]
    have hnorm := opNorm_nystromStateOp_le_sq_div xIn xOut uIn
      (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) zero_le_one
      ((isBoundedKernel_iff H₁ 1).mp hbk).2 two_pos
    exact (gelfandRadius_le_norm _).trans_lt (hnorm.trans_lt (by norm_num))
  have hDet_nys : ∀ ω : α × α, IsDetectable
      (nystromStateOp H₁ xIn xOut uIn
        (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2) Q := fun ω ↦
    isDetectable_of_smul_one_le _ zero_lt_one (by simpa only [one_smul] using h1Q)
  obtain ⟨Ptilde, hPt_spec, hprob⟩ := probReal_endToEnd_riccati_lqr hm_pos hmn xIn xOut uIn
    hbk two_pos (by norm_num) (by norm_num) hSIn hSOut hQ_nn le_rfl h1P hdare hL_rad
    (by norm_num [ρ]) hStab_nys hDet_nys hε_lt
  rw [(by norm_num : (1 : ℝ) - 1 / 2 = 1 / 2)] at hprob
  exact ⟨hbk, hm_pos, hmn_lt, hS_ne, hA_ne, hB_ne, hNys_diff, hQ_nn, le_rfl, h1P, hdare,
    hL_rad, by norm_num [ρ], hε_lt, Ptilde, hPt_spec, hprob⟩

/-- **Concrete 2-dimensional RKHS witness for `probReal_endToEnd_riccati_lqr`:**
exhibits a genuine non-degenerate 2-dimensional RKHS (`K = I₂`, `κ = 1`), regularization `γ = 2`,
sample size `n = 2 * 10^{14}`, landmark count `m = 10^{14} < n`, confidence `δ = 1 / 2`, distinct
uniform `m`-subset draws `SIn ≠ SOut`, nontrivial Koopman operators `A ≠ 0` and `B ≠ 0`, exact
DARE solution `P` with `1 ≤ P`, non-exact Nyström realization `Ã s ≠ A` on a valid landmark set `s`,
and the full high-probability end-to-end `O(m^{-1/2})` Riccati and `O(m^{-1})` LQR excess-cost
guarantees. -/
theorem witness_endToEndRate_rkhs_finTwo :
    let K : Matrix (Fin 2) (Fin 2) (ℝ →L[ℝ] ℝ) := 1
    let _ : Fact K.PosSemidef := ⟨Matrix.PosDef.one.posSemidef⟩
    let H₁ := RKHS.OfKernel K
    let k : ℕ := 10 ^ 14
    let n : ℕ := k + k
    let m : ℕ := k
    let xIn : Fin (k + k) → Fin 2 := Fin.addCases (fun _ ↦ 0) (fun _ ↦ 1)
    let xOut : Fin (k + k) → Fin 2 := Fin.addCases (fun _ ↦ 0) (fun _ ↦ 1)
    let uIn : Fin (k + k) → EuclideanSpace ℝ (Fin 1) :=
      Fin.addCases (fun _ ↦ WithLp.toLp 2 ![1]) (fun _ ↦ 0)
    let α := {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard m}
    let μ₂ : Measure (α × α) := (Fintype.card (α × α) : ℝ≥0∞)⁻¹ • Measure.count
    let SIn : α × α → α := Prod.fst
    let SOut : α × α → α := Prod.snd
    let A := koopmanStateOp H₁ xIn xOut uIn 2
    let B := koopmanCtrlOpB H₁ xIn xOut uIn 2
    let Q : H₁ →L[ℝ] H₁ :=
      (37 / 19 : ℝ) • InnerProductSpace.rankOne ℝ (featureMap H₁ 0) (featureMap H₁ 0) +
        InnerProductSpace.rankOne ℝ (featureMap H₁ 1) (featureMap H₁ 1)
    let P : H₁ →L[ℝ] H₁ :=
      (2 : ℝ) • InnerProductSpace.rankOne ℝ (featureMap H₁ 0) (featureMap H₁ 0) +
        (25 / 24 : ℝ) • InnerProductSpace.rankOne ℝ (featureMap H₁ 1) (featureMap H₁ 1)
    let R : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := 1
    let ρ : ℝ := 1 / 2
    let ε := nystromSampleRate 1 2 (1 / 2) m
    IsBoundedKernel H₁ 1 ∧
      0 < m ∧ m < n ∧ SIn ≠ SOut ∧
      A ≠ 0 ∧ B ≠ 0 ∧
      (∃ s : α,
        nystromStateOp H₁ xIn xOut uIn
          (subsetLandmarks xIn s) (subsetLandmarks xOut s) 2 ≠ A) ∧
      0 ≤ Q ∧ (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≤ R ∧
      (1 : H₁ →L[ℝ] H₁) ≤ P ∧
      riccatiOp A B Q R P = P ∧
      gelfandRadius (A + B ∘L riccatiGain A B R P) < ρ ∧ ρ < 1 ∧
      ε < endToEndThreshold A B R P ρ ∧
      ∃ Ptilde : (α × α) → H₁ →L[ℝ] H₁,
        (∀ ω, 0 ≤ Ptilde ω ∧
          riccatiOp
            (nystromStateOp H₁ xIn xOut uIn
              (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2)
            (nystromCtrlOpB H₁ xIn xOut uIn
              (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2)
            Q R (Ptilde ω) = Ptilde ω) ∧
        1 / 2 ≤ μ₂.real {ω |
          let Atilde := nystromStateOp H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2
          let Btilde := nystromCtrlOpB H₁ xIn xOut uIn
            (subsetLandmarks xIn (SIn ω)) (subsetLandmarks xOut (SOut ω)) 2
          ‖Atilde - A‖ ≤ ε ∧ ‖Btilde - B‖ ≤ ε ∧
          ‖P - Ptilde ω‖ ≤ riccatiErrorConst A B R P ρ * ε ∧
          ∀ x₀ : Fin 2,
            lqrObjective A B Q R (riccatiGain Atilde Btilde R (Ptilde ω)) (featureMap H₁ x₀) -
              lqrObjective A B Q R (riccatiGain A B R P) (featureMap H₁ x₀) ≤
              lqrExcessCostConst A B R P 1 ρ * ε ^ 2} :=
  witness_endToEndRate_rkhs_finTwo_aux (10 ^ 14) rfl

end Witness

end Papers.arxiv_2403_02811.KoopmanLQR
