module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Liu, Wasilij Barsukow, "An
   Arbitrarily High-Order Fully Well-balanced Hybrid Finite Element-Finite Volume Method for a
   One-dimensional Blood Flow Model", arXiv:2404.18124, https://arxiv.org/abs/2404.18124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18124.BloodFlowPDE
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.FiniteDifference.GridFlux
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity Preservation, SSP-RK3 Invariance, and MOOD Cascade Stabilization

This module formalizes nonlinear stability and positivity-preserving stabilization for the
one-dimensional blood flow model:

1. **Hyperbolicity breakdown at non-positive area**: for the linear tube law (`m = 1, n = 0`),
   negative cross-sectional area `A < 0` yields `c² < 0` and eliminates real eigenvalues of the
   flux Jacobian, while `A = 0` collapses the characteristic speeds to a single value.
2. **First-order Local Lax–Friedrichs (LLF) positivity and conservation**: exact convex
   combination decomposition of the discrete area update, strict positivity preservation under
   local or global CFL conditions, exact conservation under matching boundary fluxes, and
   preservation of constant states.
3. **SSP-RK3 positivity preservation**: convexity of the positive-area grid cone, abstract SSP-RK3
   invariance via `NumericalAnalysis.shuOsherRK3_preserves_convex`, and concrete stagewise
   positivity preservation for the state-dependent nonlinear blood-flow LLF operator.
4. **MOOD cascade stabilization**: the `5th → 4th → 3rd → 1st` order cascade selector,
   unconditional admissibility preservation whenever the first-order fallback is admissible,
   steady-state preservation on admissible fifth-order candidates, and concrete area-positivity
   guarantees with the first-order LLF fallback.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_18124

open NumericalAnalysis
open scoped Matrix

/-! ## Hyperbolicity Breakdown at Non-Positive Area -/

/-- Linear constitutive tube law with exponents `m = 1` and `n = 0`, giving `ϕ(a) = a - 1` and
constant derivative `ϕ'(a) = 1`. -/
def linearTubeLaw (ρ : ℝ) (hρ : 0 < ρ) : TubeLaw :=
  { ρ := ρ, m := 1, n := 0, ρ_pos := hρ,
    m_pos := by norm_num, n_gt := by norm_num, n_le := by norm_num }

/-- Definitional expansion of `linearTubeLaw`. -/
theorem linearTubeLaw_def (ρ : ℝ) (hρ : 0 < ρ) :
    linearTubeLaw ρ hρ =
      { ρ := ρ, m := 1, n := 0, ρ_pos := hρ,
        m_pos := by norm_num, n_gt := by norm_num, n_le := by norm_num } := by rfl

/-- Fluid density of `linearTubeLaw`. -/
@[simp, grind =] theorem linearTubeLaw_ρ (ρ : ℝ) (hρ : 0 < ρ) :
    (linearTubeLaw ρ hρ).ρ = ρ := by rfl

/-- Upper exponent of `linearTubeLaw`. -/
@[simp, grind =] theorem linearTubeLaw_m (ρ : ℝ) (hρ : 0 < ρ) :
    (linearTubeLaw ρ hρ).m = 1 := by rfl

/-- Lower exponent of `linearTubeLaw`. -/
@[simp, grind =] theorem linearTubeLaw_n (ρ : ℝ) (hρ : 0 < ρ) :
    (linearTubeLaw ρ hρ).n = 0 := by rfl

/-- Transmural pressure of `linearTubeLaw` equals `a - 1` for every real `a`. -/
@[simp] theorem linearTubeLaw_transmuralPressure (ρ : ℝ) (hρ : 0 < ρ) (a : ℝ) :
    (linearTubeLaw ρ hρ).transmuralPressure a = a - 1 := by
  rw [transmuralPressure_def, linearTubeLaw_m, linearTubeLaw_n, Real.rpow_one, Real.rpow_zero]

/-- Transmural pressure derivative of `linearTubeLaw` is identically `1`. -/
@[simp] theorem linearTubeLaw_transmuralPressureDeriv (ρ : ℝ) (hρ : 0 < ρ) (a : ℝ) :
    (linearTubeLaw ρ hρ).transmuralPressureDeriv a = 1 := by
  rw [transmuralPressureDeriv_def, linearTubeLaw_m, linearTubeLaw_n]
  norm_num

/-- Squared wave speed of `linearTubeLaw` equals `(K / ρ) * (A / A₀)`. -/
@[simp] theorem linearTubeLaw_waveSpeedSq (ρ : ℝ) (hρ : 0 < ρ) (K A₀ A : ℝ) :
    waveSpeedSq (linearTubeLaw ρ hρ) K A₀ A = K / ρ * (A / A₀) := by
  rw [waveSpeedSq_def, linearTubeLaw_ρ, linearTubeLaw_transmuralPressureDeriv, mul_one]

/-- For the linear tube law (`m = 1, n = 0`), negative cross-sectional area `A < 0` produces a
strictly negative squared wave speed `c² < 0`. -/
theorem linearTubeLaw_waveSpeedSq_neg_of_area_neg {ρ K A₀ A : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : A < 0) :
    waveSpeedSq (linearTubeLaw ρ hρ) K A₀ A < 0 := by
  rw [linearTubeLaw_waveSpeedSq]
  have h1 : 0 < K / ρ := div_pos hK hρ
  have h2 : A / A₀ < 0 := div_neg_of_neg_of_pos hA hA₀
  exact mul_neg_of_pos_of_neg h1 h2

/-- For the linear tube law (`m = 1, n = 0`), no real wave speed `c` satisfies `c² = waveSpeedSq`
when `A < 0`. -/
theorem linearTubeLaw_no_real_waveSpeed_of_area_neg {ρ K A₀ A : ℝ}
    (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : A < 0) :
    ¬ ∃ c : ℝ, c ^ 2 = waveSpeedSq (linearTubeLaw ρ hρ) K A₀ A := by
  rintro ⟨c, hc⟩
  have hneg := linearTubeLaw_waveSpeedSq_neg_of_area_neg hρ hK hA₀ hA
  have hsq : 0 ≤ c ^ 2 := sq_nonneg c
  linarith

/-- Loss of hyperbolicity at negative area: for `linearTubeLaw` with `A < 0`, the flux Jacobian
has no real eigenvalue with a nonzero real eigenvector. -/
theorem linearTubeLaw_no_real_eigenvalue_of_area_neg {ρ K A₀ A : ℝ} (u : ℝ)
    (hρ : 0 < ρ) (hK : 0 < K) (hA₀ : 0 < A₀) (hA : A < 0) :
    ¬ ∃ (lam : ℝ) (v : Fin 2 → ℝ), v ≠ 0 ∧
      fluxJacobian (linearTubeLaw ρ hρ) K A₀ A u *ᵥ v = lam • v := by
  rintro ⟨lam, v, hv, heig⟩
  have h0 : v 1 = lam * v 0 := by
    have h := congr_fun heig 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have h1 : (-u ^ 2 + waveSpeedSq (linearTubeLaw ρ hρ) K A₀ A) * v 0 + 2 * u * v 1 =
      lam * v 1 := by
    have h := congr_fun heig 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have hneg := linearTubeLaw_waveSpeedSq_neg_of_area_neg hρ hK hA₀ hA
  have hprod : ((lam - u) ^ 2 - waveSpeedSq (linearTubeLaw ρ hρ) K A₀ A) * v 0 = 0 := by
    rw [h0] at h1; linarith
  have hpos : 0 < (lam - u) ^ 2 - waveSpeedSq (linearTubeLaw ρ hρ) K A₀ A := by
    have hsq : 0 ≤ (lam - u) ^ 2 := sq_nonneg (lam - u)
    linarith
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hprod).resolve_left hpos.ne'
  have hv1 : v 1 = 0 := by rw [h0, hv0, mul_zero]
  exact hv (by ext i; fin_cases i <;> assumption)

/-- Loss of strict hyperbolicity at zero area: for `linearTubeLaw` (`m = 1, n = 0`), the squared
wave speed vanishes at `A = 0`. -/
theorem waveSpeedSq_zero_of_area_zero {ρ : ℝ} (hρ : 0 < ρ) (K A₀ : ℝ) :
    waveSpeedSq (linearTubeLaw ρ hρ) K A₀ 0 = 0 := by
  simp

/-- At zero area for `linearTubeLaw`, the two characteristic speeds coalesce to `u`. -/
theorem linearTubeLaw_eigenvalues_coalesce_of_area_zero {ρ : ℝ} (hρ : 0 < ρ) (K A₀ u : ℝ) :
    eigenvalueMinus (linearTubeLaw ρ hρ) K A₀ 0 u =
      eigenvaluePlus (linearTubeLaw ρ hρ) K A₀ 0 u := by
  rw [eigenvalueMinus_def, eigenvaluePlus_def, waveSpeed_def, waveSpeedSq_zero_of_area_zero,
    Real.sqrt_zero, sub_zero, add_zero]

/-! ## First-Order Local Lax–Friedrichs (LLF) Scheme and Positivity Preservation -/

/-- Local maximum characteristic wave speed `|u| + c` at a conservative state `U = ![A, Q]`. -/
def localMaxWaveSpeed (tl : TubeLaw) (K A₀ : ℝ) (U : Fin 2 → ℝ) : ℝ :=
  |U 1 / U 0| + waveSpeed tl K A₀ (U 0)

/-- Definitional expansion of `localMaxWaveSpeed`. -/
theorem localMaxWaveSpeed_def (tl : TubeLaw) (K A₀ : ℝ) :
    localMaxWaveSpeed tl K A₀ = fun U ↦ |U 1 / U 0| + waveSpeed tl K A₀ (U 0) := by rfl

/-- Pointwise evaluation of `localMaxWaveSpeed`. -/
@[simp] theorem localMaxWaveSpeed_apply (tl : TubeLaw) (K A₀ : ℝ) (U : Fin 2 → ℝ) :
    localMaxWaveSpeed tl K A₀ U = |U 1 / U 0| + waveSpeed tl K A₀ (U 0) := by rfl

/-- `localMaxWaveSpeed` is always nonnegative. -/
theorem localMaxWaveSpeed_nonneg (tl : TubeLaw) (K A₀ : ℝ) (U : Fin 2 → ℝ) :
    0 ≤ localMaxWaveSpeed tl K A₀ U := by
  rw [localMaxWaveSpeed_apply, waveSpeed_def]
  exact add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

/-- `localMaxWaveSpeed` bounds the magnitude of the faster characteristic speed `u + c`. -/
theorem abs_eigenvaluePlus_le_localMaxWaveSpeed (tl : TubeLaw) (K A₀ : ℝ) (U : Fin 2 → ℝ) :
    |eigenvaluePlus tl K A₀ (U 0) (U 1 / U 0)| ≤ localMaxWaveSpeed tl K A₀ U := by
  rw [eigenvaluePlus_def, localMaxWaveSpeed_apply]
  have hc : 0 ≤ waveSpeed tl K A₀ (U 0) := by rw [waveSpeed_def]; exact Real.sqrt_nonneg _
  calc |U 1 / U 0 + waveSpeed tl K A₀ (U 0)|
      ≤ |U 1 / U 0| + |waveSpeed tl K A₀ (U 0)| := abs_add_le _ _
    _ = |U 1 / U 0| + waveSpeed tl K A₀ (U 0) := by rw [abs_of_nonneg hc]

/-- `localMaxWaveSpeed` bounds the magnitude of the slower characteristic speed `u - c`. -/
theorem abs_eigenvalueMinus_le_localMaxWaveSpeed (tl : TubeLaw) (K A₀ : ℝ) (U : Fin 2 → ℝ) :
    |eigenvalueMinus tl K A₀ (U 0) (U 1 / U 0)| ≤ localMaxWaveSpeed tl K A₀ U := by
  rw [eigenvalueMinus_def, localMaxWaveSpeed_apply]
  have hc : 0 ≤ waveSpeed tl K A₀ (U 0) := by rw [waveSpeed_def]; exact Real.sqrt_nonneg _
  calc |U 1 / U 0 - waveSpeed tl K A₀ (U 0)|
      ≤ |U 1 / U 0| + |waveSpeed tl K A₀ (U 0)| := abs_sub _ _
    _ = |U 1 / U 0| + waveSpeed tl K A₀ (U 0) := by rw [abs_of_nonneg hc]

/-- For positive parameters and positive area, `localMaxWaveSpeed` strictly dominates `|u|`. -/
theorem abs_vel_lt_localMaxWaveSpeed (tl : TubeLaw) {K A₀ : ℝ} {U : Fin 2 → ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hA : 0 < U 0) :
    |U 1 / U 0| < localMaxWaveSpeed tl K A₀ U := by
  rw [localMaxWaveSpeed_apply]
  linarith [waveSpeed_pos tl hK hA₀ hA]

/-- Interface numerical viscosity `α(uL, uR) = max(|uL| + cL, |uR| + cR)` of the LLF flux. -/
def llfInterfaceViscosity (tl : TubeLaw) (K A₀ : ℝ) (uL uR : Fin 2 → ℝ) : ℝ :=
  max (localMaxWaveSpeed tl K A₀ uL) (localMaxWaveSpeed tl K A₀ uR)

/-- Definitional expansion of `llfInterfaceViscosity`. -/
theorem llfInterfaceViscosity_def (tl : TubeLaw) (K A₀ : ℝ) :
    llfInterfaceViscosity tl K A₀ =
      fun uL uR ↦ max (localMaxWaveSpeed tl K A₀ uL) (localMaxWaveSpeed tl K A₀ uR) := by rfl

/-- Pointwise evaluation of `llfInterfaceViscosity`. -/
@[simp] theorem llfInterfaceViscosity_apply (tl : TubeLaw) (K A₀ : ℝ) (uL uR : Fin 2 → ℝ) :
    llfInterfaceViscosity tl K A₀ uL uR =
      max (localMaxWaveSpeed tl K A₀ uL) (localMaxWaveSpeed tl K A₀ uR) := by rfl

/-- `llfInterfaceViscosity` is always nonnegative. -/
theorem llfInterfaceViscosity_nonneg (tl : TubeLaw) (K A₀ : ℝ) (uL uR : Fin 2 → ℝ) :
    0 ≤ llfInterfaceViscosity tl K A₀ uL uR :=
  le_trans (localMaxWaveSpeed_nonneg tl K A₀ uL) (le_max_left _ _)

/-- `llfInterfaceViscosity` strictly dominates the left fluid speed `|uL|` when `0 < uL 0`. -/
theorem abs_vel_left_lt_llfInterfaceViscosity (tl : TubeLaw) {K A₀ : ℝ} {uL uR : Fin 2 → ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hAL : 0 < uL 0) :
    |uL 1 / uL 0| < llfInterfaceViscosity tl K A₀ uL uR :=
  lt_of_lt_of_le (abs_vel_lt_localMaxWaveSpeed tl hK hA₀ hAL) (le_max_left _ _)

/-- `llfInterfaceViscosity` strictly dominates the right fluid speed `|uR|` when `0 < uR 0`. -/
theorem abs_vel_right_lt_llfInterfaceViscosity (tl : TubeLaw) {K A₀ : ℝ} {uL uR : Fin 2 → ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hAR : 0 < uR 0) :
    |uR 1 / uR 0| < llfInterfaceViscosity tl K A₀ uL uR :=
  lt_of_lt_of_le (abs_vel_lt_localMaxWaveSpeed tl hK hA₀ hAR) (le_max_right _ _)

/-- Local Lax–Friedrichs numerical flux for the one-dimensional blood flow system. -/
def llfBloodFlux (tl : TubeLaw) (K A₀ α : ℝ) (uL uR : Fin 2 → ℝ) : Fin 2 → ℝ :=
  FiniteVolume.laxFriedrichsFlux (conservativeFlux tl K A₀) α uL uR

/-- Definitional expansion of `llfBloodFlux`. -/
theorem llfBloodFlux_def (tl : TubeLaw) (K A₀ α : ℝ) :
    llfBloodFlux tl K A₀ α =
      FiniteVolume.laxFriedrichsFlux (conservativeFlux tl K A₀) α := by rfl

/-- Consistency of `llfBloodFlux` on equal left and right states. -/
@[simp] theorem llfBloodFlux_self (tl : TubeLaw) (K A₀ α : ℝ) (u : Fin 2 → ℝ) :
    llfBloodFlux tl K A₀ α u u = conservativeFlux tl K A₀ u :=
  FiniteVolume.laxFriedrichsFlux_self (conservativeFlux tl K A₀) α u

/-- Explicit scalar formula for the mass (area) component of `llfBloodFlux`. -/
@[simp] theorem llfBloodFlux_zero (tl : TubeLaw) (K A₀ α : ℝ) (uL uR : Fin 2 → ℝ) :
    llfBloodFlux tl K A₀ α uL uR 0 = 1 / 2 * (uL 1 + uR 1 - α * (uR 0 - uL 0)) := by
  rw [llfBloodFlux_def, FiniteVolume.laxFriedrichsFlux_def]
  simp

/-- Semi-discrete first-order LLF spatial operator `-(dx⁻¹ • (F_{j+1/2} - F_{j-1/2}))`. -/
def llfBloodRHS (tl : TubeLaw) (K A₀ dx : ℝ) (α : ℤ → ℝ) (U : ℤ → Fin 2 → ℝ) (j : ℤ) :
    Fin 2 → ℝ :=
  -(dx⁻¹ • (llfBloodFlux tl K A₀ (α j) (U j) (U (j + 1)) -
    llfBloodFlux tl K A₀ (α (j - 1)) (U (j - 1)) (U j)))

/-- Definitional expansion of `llfBloodRHS`. -/
theorem llfBloodRHS_def (tl : TubeLaw) (K A₀ dx : ℝ) (α : ℤ → ℝ) :
    llfBloodRHS tl K A₀ dx α = fun U j ↦
      -(dx⁻¹ • (llfBloodFlux tl K A₀ (α j) (U j) (U (j + 1)) -
        llfBloodFlux tl K A₀ (α (j - 1)) (U (j - 1)) (U j))) := by rfl

/-- Pointwise evaluation of `llfBloodRHS`. -/
@[simp] theorem llfBloodRHS_apply (tl : TubeLaw) (K A₀ dx : ℝ) (α : ℤ → ℝ)
    (U : ℤ → Fin 2 → ℝ) (j : ℤ) :
    llfBloodRHS tl K A₀ dx α U j =
      -(dx⁻¹ • (llfBloodFlux tl K A₀ (α j) (U j) (U (j + 1)) -
        llfBloodFlux tl K A₀ (α (j - 1)) (U (j - 1)) (U j))) := by rfl

/-- One explicit conservative first-order LLF step for the blood flow system. -/
def llfBloodStep (tl : TubeLaw) (K A₀ dt dx : ℝ) (α : ℤ → ℝ) (U : ℤ → Fin 2 → ℝ) (j : ℤ) :
    Fin 2 → ℝ :=
  FiniteVolume.conservativeUpdate dt dx U
    (fun k ↦ llfBloodFlux tl K A₀ (α k) (U k) (U (k + 1))) j

/-- Definitional expansion of `llfBloodStep`. -/
theorem llfBloodStep_def (tl : TubeLaw) (K A₀ dt dx : ℝ) (α : ℤ → ℝ) :
    llfBloodStep tl K A₀ dt dx α = fun U j ↦
      FiniteVolume.conservativeUpdate dt dx U
        (fun k ↦ llfBloodFlux tl K A₀ (α k) (U k) (U (k + 1))) j := by rfl

/-- Pointwise evaluation of `llfBloodStep`. -/
@[simp] theorem llfBloodStep_apply (tl : TubeLaw) (K A₀ dt dx : ℝ) (α : ℤ → ℝ)
    (U : ℤ → Fin 2 → ℝ) (j : ℤ) :
    llfBloodStep tl K A₀ dt dx α U j =
      FiniteVolume.conservativeUpdate dt dx U
        (fun k ↦ llfBloodFlux tl K A₀ (α k) (U k) (U (k + 1))) j := by rfl

/-- `llfBloodStep` coincides with one forward Euler step of `llfBloodRHS`. -/
theorem llfBloodStep_eq_forwardEulerStep (tl : TubeLaw) (K A₀ dt dx : ℝ) (α : ℤ → ℝ)
    (U : ℤ → Fin 2 → ℝ) :
    llfBloodStep tl K A₀ dt dx α U =
      forwardEulerStep (llfBloodRHS tl K A₀ dx α) dt U := by
  funext j
  rw [llfBloodStep_apply, FiniteVolume.conservativeUpdate_def,
    forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, llfBloodRHS_apply,
    sub_add_cancel, smul_neg, ← mul_smul, ← div_eq_mul_inv, sub_eq_add_neg]

/-- Exact three-point convex-combination representation of the updated cross-sectional area in
one first-order LLF step. -/
theorem llfBloodStep_area_eq_convex_comb (tl : TubeLaw) (K A₀ dt dx : ℝ) (α : ℤ → ℝ)
    (U : ℤ → Fin 2 → ℝ) (j : ℤ) (hL : U (j - 1) 0 ≠ 0) (hR : U (j + 1) 0 ≠ 0) :
    llfBloodStep tl K A₀ dt dx α U j 0 =
      (1 - dt / (2 * dx) * (α j + α (j - 1))) * U j 0 +
      (dt / (2 * dx)) * (α j - U (j + 1) 1 / U (j + 1) 0) * U (j + 1) 0 +
      (dt / (2 * dx)) * (α (j - 1) + U (j - 1) 1 / U (j - 1) 0) * U (j - 1) 0 := by
  rw [llfBloodStep_apply, FiniteVolume.conservativeUpdate_def]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_add_cancel, llfBloodFlux_zero]
  have hdiv : dt / (2 * dx) = dt / dx * (1 / 2) := by
    rw [mul_comm 2 dx, ← div_div, div_eq_mul_inv, one_div]
  have hqR : U (j + 1) 1 / U (j + 1) 0 * U (j + 1) 0 = U (j + 1) 1 := div_mul_cancel₀ _ hR
  have hqL : U (j - 1) 1 / U (j - 1) 0 * U (j - 1) 0 = U (j - 1) 1 := div_mul_cancel₀ _ hL
  rw [hdiv]
  calc U j 0 - dt / dx * (1 / 2 * (U j 1 + U (j + 1) 1 - α j * (U (j + 1) 0 - U j 0)) -
          1 / 2 * (U (j - 1) 1 + U j 1 - α (j - 1) * (U j 0 - U (j - 1) 0)))
      = (1 - dt / dx * (1 / 2) * (α j + α (j - 1))) * U j 0 +
        (dt / dx * (1 / 2)) * (α j * U (j + 1) 0 - U (j + 1) 1) +
        (dt / dx * (1 / 2)) * (α (j - 1) * U (j - 1) 0 + U (j - 1) 1) := by ring
    _ = (1 - dt / dx * (1 / 2) * (α j + α (j - 1))) * U j 0 +
        (dt / dx * (1 / 2)) * (α j * U (j + 1) 0 -
          U (j + 1) 1 / U (j + 1) 0 * U (j + 1) 0) +
        (dt / dx * (1 / 2)) * (α (j - 1) * U (j - 1) 0 +
          U (j - 1) 1 / U (j - 1) 0 * U (j - 1) 0) := by rw [hqR, hqL]
    _ = (1 - dt / dx * (1 / 2) * (α j + α (j - 1))) * U j 0 +
        (dt / dx * (1 / 2)) * (α j - U (j + 1) 1 / U (j + 1) 0) * U (j + 1) 0 +
        (dt / dx * (1 / 2)) * (α (j - 1) + U (j - 1) 1 / U (j - 1) 0) * U (j - 1) 0 := by ring

/-- Positivity preservation for a single cell in one first-order LLF step under strict local
viscosity dominance and the CFL condition `dt * (α_j + α_{j-1}) ≤ 2 * dx`. -/
theorem llfBloodStep_area_pos (tl : TubeLaw) {K A₀ dt dx : ℝ} {α : ℤ → ℝ}
    {U : ℤ → Fin 2 → ℝ} {j : ℤ}
    (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hAL : 0 < U (j - 1) 0) (hAC : 0 < U j 0) (hAR : 0 < U (j + 1) 0)
    (hαR : |U (j + 1) 1 / U (j + 1) 0| < α j)
    (hαL : |U (j - 1) 1 / U (j - 1) 0| < α (j - 1))
    (hcfl : dt * (α j + α (j - 1)) ≤ 2 * dx) :
    0 < llfBloodStep tl K A₀ dt dx α U j 0 := by
  rw [llfBloodStep_area_eq_convex_comb tl K A₀ dt dx α U j hAL.ne' hAR.ne']
  have h2dx : 0 < 2 * dx := by positivity
  have hcoeff : 0 ≤ 1 - dt / (2 * dx) * (α j + α (j - 1)) := by
    rw [sub_nonneg, div_mul_eq_mul_div, div_le_one h2dx]
    exact hcfl
  have hR_pos : 0 < α j - U (j + 1) 1 / U (j + 1) 0 := by
    linarith [le_abs_self (U (j + 1) 1 / U (j + 1) 0)]
  have hL_pos : 0 < α (j - 1) + U (j - 1) 1 / U (j - 1) 0 := by
    linarith [neg_le_abs (U (j - 1) 1 / U (j - 1) 0)]
  rcases hdt.eq_or_lt with rfl | hdt_pos
  · simp [hAC]
  · have hstep : 0 < dt / (2 * dx) := div_pos hdt_pos h2dx
    have ht1 : 0 ≤ (1 - dt / (2 * dx) * (α j + α (j - 1))) * U j 0 :=
      mul_nonneg hcoeff hAC.le
    have ht2 : 0 < dt / (2 * dx) * (α j - U (j + 1) 1 / U (j + 1) 0) * U (j + 1) 0 :=
      mul_pos (mul_pos hstep hR_pos) hAR
    have ht3 : 0 < dt / (2 * dx) * (α (j - 1) + U (j - 1) 1 / U (j - 1) 0) * U (j - 1) 0 :=
      mul_pos (mul_pos hstep hL_pos) hAL
    linarith

/-- Positivity preservation of the first-order LLF step with local interface viscosity
`α_k = llfInterfaceViscosity tl K A₀ (U k) (U (k + 1))`. -/
theorem llfBloodStep_area_pos_of_localViscosity (tl : TubeLaw) {K A₀ dt dx : ℝ}
    {U : ℤ → Fin 2 → ℝ} {j : ℤ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hAL : 0 < U (j - 1) 0) (hAC : 0 < U j 0) (hAR : 0 < U (j + 1) 0)
    (hcfl : dt * (llfInterfaceViscosity tl K A₀ (U j) (U (j + 1)) +
      llfInterfaceViscosity tl K A₀ (U (j - 1)) (U j)) ≤ 2 * dx) :
    0 < llfBloodStep tl K A₀ dt dx
      (fun k ↦ llfInterfaceViscosity tl K A₀ (U k) (U (k + 1))) U j 0 := by
  refine llfBloodStep_area_pos tl hdx hdt hAL hAC hAR ?_ ?_ ?_
  · exact abs_vel_right_lt_llfInterfaceViscosity tl hK hA₀ hAR
  · exact abs_vel_left_lt_llfInterfaceViscosity tl hK hA₀ hAL
  · simpa only [sub_add_cancel] using hcfl

/-- Positivity preservation of the first-order LLF step with uniform viscosity `maxWaveSpeed`
under `FiniteVolume.SatisfiesCFLCondition`. -/
theorem llfBloodStep_area_pos_of_cfl (tl : TubeLaw) {K A₀ dt dx maxWaveSpeed ν : ℝ}
    {U : ℤ → Fin 2 → ℝ}
    (hcfl : FiniteVolume.SatisfiesCFLCondition dt dx maxWaveSpeed ν)
    (hA : ∀ k, 0 < U k 0) (hspeed : ∀ k, |U k 1 / U k 0| < maxWaveSpeed) (j : ℤ) :
    0 < llfBloodStep tl K A₀ dt dx (fun _ ↦ maxWaveSpeed) U j 0 := by
  refine llfBloodStep_area_pos tl hcfl.dx_pos hcfl.dt_pos.le
    (hA (j - 1)) (hA j) (hA (j + 1)) (hspeed (j + 1)) (hspeed (j - 1)) ?_
  have h1 : dt * maxWaveSpeed ≤ ν * dx := hcfl.mul_le
  have h2 : ν * dx ≤ 1 * dx := mul_le_mul_of_nonneg_right hcfl.cfl_le_one hcfl.dx_pos.le
  linarith

/-- Exact conservation of total mass and discharge over `[jMin, jMax]` for one LLF step when
the left and right boundary numerical fluxes agree. -/
theorem llfBloodStep_exact_conservation (tl : TubeLaw) (K A₀ dt dx : ℝ) (α : ℤ → ℝ)
    (U : ℤ → Fin 2 → ℝ) {jMin jMax : ℤ} (h : jMin ≤ jMax)
    (hF : llfBloodFlux tl K A₀ (α jMax) (U jMax) (U (jMax + 1)) =
      llfBloodFlux tl K A₀ (α (jMin - 1)) (U (jMin - 1)) (U jMin)) :
    ∑ j ∈ Finset.Icc jMin jMax, llfBloodStep tl K A₀ dt dx α U j =
      ∑ j ∈ Finset.Icc jMin jMax, U j :=
  FiniteVolume.sum_Icc_conservativeUpdate_eq_of_flux_eq dt dx U
    (fun k ↦ llfBloodFlux tl K A₀ (α k) (U k) (U (k + 1))) h
    (by simpa only [sub_add_cancel] using hF)

/-- Constant grid states are preserved by `llfBloodStep` for any interface viscosity profile. -/
theorem llfBloodStep_const (tl : TubeLaw) (K A₀ dt dx : ℝ) (α : ℤ → ℝ) (c : Fin 2 → ℝ) (j : ℤ) :
    llfBloodStep tl K A₀ dt dx α (fun _ ↦ c) j = c := by
  rw [llfBloodStep_apply, FiniteVolume.conservativeUpdate_def]
  simp

/-! ## SSP-RK3 Positivity Preservation via Convexity -/

/-- Cone of grid states with strictly positive cross-sectional area in every cell. -/
def posAreaGridSet : Set (ℤ → Fin 2 → ℝ) := {U | ∀ j, 0 < U j 0}

/-- Definitional expansion of `posAreaGridSet`. -/
theorem posAreaGridSet_def : posAreaGridSet = {U : ℤ → Fin 2 → ℝ | ∀ j, 0 < U j 0} := by rfl

/-- Membership characterization for `posAreaGridSet`. -/
@[simp] theorem mem_posAreaGridSet (U : ℤ → Fin 2 → ℝ) :
    U ∈ posAreaGridSet ↔ ∀ j, 0 < U j 0 := by rfl

/-- The positive-area grid cone `posAreaGridSet` is convex over `ℝ`. -/
theorem convex_posAreaGridSet : Convex ℝ posAreaGridSet := by
  intro U hU V hV a b ha hb hab j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hV j
  · have h1 : 0 < a * U j 0 := mul_pos ha' (hU j)
    have h2 : 0 ≤ b * V j 0 := mul_nonneg hb (hV j).le
    linarith

/-- Abstract SSP-RK3 positivity preservation: any semi-discrete blood-flow operator whose forward
Euler step preserves `posAreaGridSet` on `[0, τ_FE]` preserves `posAreaGridSet` across all three
stages of SSP-RK3 for `dt ∈ [0, τ_FE]`. -/
theorem ssprk3_preserves_posAreaGridSet
    {L : (ℤ → Fin 2 → ℝ) → (ℤ → Fin 2 → ℝ)} {τ_FE dt : ℝ} {u₀ : ℤ → Fin 2 → ℝ}
    (hu₀ : u₀ ∈ posAreaGridSet)
    (hFE : ∀ τ ∈ Set.Icc 0 τ_FE, ∀ U ∈ posAreaGridSet,
      forwardEulerStep L τ U ∈ posAreaGridSet)
    (hdt_nonneg : 0 ≤ dt) (hdt_le : dt ≤ τ_FE) :
    ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ i ∈ posAreaGridSet :=
  NumericalAnalysis.shuOsherRK3_preserves_convex convex_posAreaGridSet hu₀ hFE hdt_nonneg hdt_le

/-- Concrete stagewise positivity preservation across all three SSP-RK3 stages for the nonlinear
blood-flow LLF operator with state-dependent local interface viscosity. -/
theorem llfBloodSSPRK3_area_pos (tl : TubeLaw) {K A₀ dt dx : ℝ} {u₀ : ℤ → Fin 2 → ℝ}
    (hK : 0 < K) (hA₀ : 0 < A₀) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hu₀ : u₀ ∈ posAreaGridSet)
    (hcfl : ∀ s : Fin 3, ∀ j : ℤ,
      let L : (ℤ → Fin 2 → ℝ) → (ℤ → Fin 2 → ℝ) := fun U ↦
        llfBloodRHS tl K A₀ dx (fun k ↦ llfInterfaceViscosity tl K A₀ (U k) (U (k + 1))) U
      let Us := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ s
      dt * (llfInterfaceViscosity tl K A₀ (Us j) (Us (j + 1)) +
        llfInterfaceViscosity tl K A₀ (Us (j - 1)) (Us j)) ≤ 2 * dx) :
    ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (fun U ↦ llfBloodRHS tl K A₀ dx
        (fun k ↦ llfInterfaceViscosity tl K A₀ (U k) (U (k + 1))) U)
      dt u₀ i ∈ posAreaGridSet := by
  let L : (ℤ → Fin 2 → ℝ) → (ℤ → Fin 2 → ℝ) := fun U ↦
    llfBloodRHS tl K A₀ dx (fun k ↦ llfInterfaceViscosity tl K A₀ (U k) (U (k + 1))) U
  have hFE_stage : ∀ {W : ℤ → Fin 2 → ℝ}, W ∈ posAreaGridSet →
      (∀ j : ℤ, dt * (llfInterfaceViscosity tl K A₀ (W j) (W (j + 1)) +
        llfInterfaceViscosity tl K A₀ (W (j - 1)) (W j)) ≤ 2 * dx) →
      forwardEulerStep L dt W ∈ posAreaGridSet := fun {W} hW hW_cfl j ↦ by
    have hstep : forwardEulerStep L dt W = llfBloodStep tl K A₀ dt dx
        (fun k ↦ llfInterfaceViscosity tl K A₀ (W k) (W (k + 1))) W := by
      rw [llfBloodStep_eq_forwardEulerStep, forwardEulerStep_apply, forwardEulerStep_apply]
    rw [hstep]
    exact llfBloodStep_area_pos_of_localViscosity tl hK hA₀ hdx hdt
      (hW (j - 1)) (hW j) (hW (j + 1)) (hW_cfl j)
  have hst := ButcherTableau.isStageSolution_iff_forall.mp
    (shuOsherRK3Tableau_isStageSolution L dt u₀)
  have h1_eq : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1 =
      forwardEulerStep L dt u₀ := by
    have h := hst 1
    rw [Fin.sum_univ_three] at h
    simpa [shuOsherStages_zero, forwardEulerStep_apply] using h.symm
  have h2_raw : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2 =
      u₀ + (dt * (1 / 4 : ℝ)) • L u₀ +
        (dt * (1 / 4 : ℝ)) • L (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1) := by
    have h := hst 2
    rw [Fin.sum_univ_three] at h
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
      shuOsherRK3Tableau_matrix_two_zero, shuOsherRK3Tableau_matrix_two_one,
      shuOsherRK3Tableau_matrix_of_le (le_refl (2 : Fin 3)), zero_smul, add_zero] at h
    rw [← h]; module
  have h2_eq : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2 =
      (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • forwardEulerStep L dt
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1) := by
    rw [h2_raw, h1_eq, forwardEulerStep_apply, forwardEulerStep_apply]; module
  have h3_eq : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 3 =
      (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • forwardEulerStep L dt
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2) := by
    have h := shuOsherStages_three_eq_stageOut L dt u₀
    rw [ButcherTableau.stageOut_apply, Fin.sum_univ_three] at h
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, shuOsherStages_zero,
      shuOsherRK3Tableau_weights_zero, shuOsherRK3Tableau_weights_one,
      shuOsherRK3Tableau_weights_two] at h
    rw [h, h2_raw, forwardEulerStep_apply]; module
  have hmem1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 1 ∈ posAreaGridSet := by
    rw [h1_eq]
    exact hFE_stage hu₀ (fun j ↦ by simpa only [Fin.val_zero, shuOsherStages_zero] using hcfl 0 j)
  have hmem2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 2 ∈ posAreaGridSet := by
    rw [h2_eq]
    exact convex_posAreaGridSet hu₀ (hFE_stage hmem1 (fun j ↦ hcfl 1 j))
      (by norm_num) (by norm_num) (by norm_num)
  have hmem3 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt u₀ 3 ∈ posAreaGridSet := by
    rw [h3_eq]
    exact convex_posAreaGridSet hu₀ (hFE_stage hmem2 (fun j ↦ hcfl 2 j))
      (by norm_num) (by norm_num) (by norm_num)
  intro i hi
  interval_cases i
  · simpa only [shuOsherStages_zero] using hu₀
  · exact hmem1
  · exact hmem2
  · exact hmem3

/-! ## MOOD Cascade Stabilization (`5th → 4th → 3rd → 1st`) -/

/-- Discrete order levels in the MOOD stabilization cascade (`5th → 4th → 3rd → 1st`). -/
inductive MoodOrder : Type
  /-- Fifth-order hybrid finite element–finite volume candidate (`r = 4`). -/
  | fifth
  /-- Fourth-order hybrid finite element–finite volume candidate (`r = 3`). -/
  | fourth
  /-- Third-order hybrid finite element–finite volume candidate (`r = 2`). -/
  | third
  /-- First-order Local Lax–Friedrichs fallback (`r = 0`). -/
  | first
  deriving DecidableEq, Repr

/-- Polynomial interpolation degree `r` corresponding to each `(r + 1)`-th order MOOD level. -/
def moodOrderDegree : MoodOrder → ℕ
  | .fifth => 4
  | .fourth => 3
  | .third => 2
  | .first => 0

/-- Definitional expansion of `moodOrderDegree`. -/
theorem moodOrderDegree_def (o : MoodOrder) :
    moodOrderDegree o =
      match o with
      | .fifth => 4
      | .fourth => 3
      | .third => 2
      | .first => 0 := by cases o <;> rfl

/-- Polynomial degree of the fifth-order MOOD level. -/
@[simp, grind =] theorem moodOrderDegree_fifth : moodOrderDegree .fifth = 4 := by rfl

/-- Polynomial degree of the fourth-order MOOD level. -/
@[simp, grind =] theorem moodOrderDegree_fourth : moodOrderDegree .fourth = 3 := by rfl

/-- Polynomial degree of the third-order MOOD level. -/
@[simp, grind =] theorem moodOrderDegree_third : moodOrderDegree .third = 2 := by rfl

/-- Polynomial degree of the first-order LLF fallback level. -/
@[simp, grind =] theorem moodOrderDegree_first : moodOrderDegree .first = 0 := by rfl

/-- MOOD cascade selector (`5th → 4th → 3rd → 1st`): picks the highest-order candidate satisfying
`isAdmissible`, falling back to `(.first, u1)` when all higher-order candidates fail. -/
def moodCascadeSelect {α : Type*} (isAdmissible : α → Prop) [DecidablePred isAdmissible]
    (u5 u4 u3 u1 : α) : MoodOrder × α :=
  if isAdmissible u5 then (.fifth, u5)
  else if isAdmissible u4 then (.fourth, u4)
  else if isAdmissible u3 then (.third, u3)
  else (.first, u1)

/-- Definitional expansion of `moodCascadeSelect`. -/
theorem moodCascadeSelect_def {α : Type*} (isAdmissible : α → Prop) [DecidablePred isAdmissible]
    (u5 u4 u3 u1 : α) :
    moodCascadeSelect isAdmissible u5 u4 u3 u1 =
      if isAdmissible u5 then (.fifth, u5)
      else if isAdmissible u4 then (.fourth, u4)
      else if isAdmissible u3 then (.third, u3)
      else (.first, u1) := by rfl

/-- When the fifth-order candidate is admissible, `moodCascadeSelect` selects `(.fifth, u5)`. -/
@[simp] theorem moodCascadeSelect_eq_fifth_of_admissible {α : Type*} {isAdmissible : α → Prop}
    [DecidablePred isAdmissible] {u5 u4 u3 u1 : α} (h5 : isAdmissible u5) :
    moodCascadeSelect isAdmissible u5 u4 u3 u1 = (.fifth, u5) := by
  rw [moodCascadeSelect_def]
  split_ifs
  rfl

/-- When the fifth-order candidate fails and the fourth-order candidate is admissible,
`moodCascadeSelect` selects `(.fourth, u4)`. -/
@[simp] theorem moodCascadeSelect_eq_fourth {α : Type*} {isAdmissible : α → Prop}
    [DecidablePred isAdmissible] {u5 u4 u3 u1 : α}
    (h5 : ¬ isAdmissible u5) (h4 : isAdmissible u4) :
    moodCascadeSelect isAdmissible u5 u4 u3 u1 = (.fourth, u4) := by
  rw [moodCascadeSelect_def]
  split_ifs
  rfl

/-- When the fifth- and fourth-order candidates fail and the third-order candidate is admissible,
`moodCascadeSelect` selects `(.third, u3)`. -/
@[simp] theorem moodCascadeSelect_eq_third {α : Type*} {isAdmissible : α → Prop}
    [DecidablePred isAdmissible] {u5 u4 u3 u1 : α}
    (h5 : ¬ isAdmissible u5) (h4 : ¬ isAdmissible u4) (h3 : isAdmissible u3) :
    moodCascadeSelect isAdmissible u5 u4 u3 u1 = (.third, u3) := by
  rw [moodCascadeSelect_def]
  split_ifs
  rfl

/-- When all higher-order candidates fail, `moodCascadeSelect` falls back to `(.first, u1)`. -/
@[simp] theorem moodCascadeSelect_eq_first {α : Type*} {isAdmissible : α → Prop}
    [DecidablePred isAdmissible] {u5 u4 u3 u1 : α}
    (h5 : ¬ isAdmissible u5) (h4 : ¬ isAdmissible u4) (h3 : ¬ isAdmissible u3) :
    moodCascadeSelect isAdmissible u5 u4 u3 u1 = (.first, u1) := by
  rw [moodCascadeSelect_def]
  split_ifs
  rfl

/-- Unconditional admissibility of the MOOD cascade whenever the first-order fallback `u1` is
admissible. -/
theorem moodCascadeSelect_admissible {α : Type*} {isAdmissible : α → Prop}
    [DecidablePred isAdmissible] {u5 u4 u3 u1 : α} (h1 : isAdmissible u1) :
    isAdmissible (moodCascadeSelect isAdmissible u5 u4 u3 u1).2 := by
  rw [moodCascadeSelect_def]
  split_ifs <;> assumption

/-- Steady-state preservation: if the fifth-order scheme preserves an admissible state `u`, then
the MOOD cascade keeps `(.fifth, u)` without triggering order reduction. -/
theorem moodCascadeSelect_preserves_steadyState {α : Type*} {isAdmissible : α → Prop}
    [DecidablePred isAdmissible] {u u5 u4 u3 u1 : α} (h5 : u5 = u) (hu : isAdmissible u) :
    moodCascadeSelect isAdmissible u5 u4 u3 u1 = (.fifth, u) := by
  subst h5
  exact moodCascadeSelect_eq_fifth_of_admissible hu

/-- Concrete MOOD cascade selector on conservative blood-flow cell states `U = ![A, Q]`, enforcing
strictly positive cross-sectional area `0 < U 0` along `5th → 4th → 3rd → 1st`. -/
def moodBloodCellPosSelect (u5 u4 u3 u1 : Fin 2 → ℝ) : MoodOrder × (Fin 2 → ℝ) :=
  @moodCascadeSelect (Fin 2 → ℝ) (fun U : Fin 2 → ℝ ↦ 0 < U 0) (Classical.decPred _) u5 u4 u3 u1

/-- Definitional expansion of `moodBloodCellPosSelect`. -/
theorem moodBloodCellPosSelect_def :
    moodBloodCellPosSelect =
      fun u5 u4 u3 u1 ↦
        @moodCascadeSelect (Fin 2 → ℝ) (fun U : Fin 2 → ℝ ↦ 0 < U 0) (Classical.decPred _)
          u5 u4 u3 u1 := by rfl

/-- When the fifth-order cell candidate has positive area, `moodBloodCellPosSelect` selects it. -/
@[simp] theorem moodBloodCellPosSelect_eq_fifth_of_pos {u5 u4 u3 u1 : Fin 2 → ℝ} (h5 : 0 < u5 0) :
    moodBloodCellPosSelect u5 u4 u3 u1 = (.fifth, u5) := by
  rw [moodBloodCellPosSelect_def]
  exact @moodCascadeSelect_eq_fifth_of_admissible _ (fun U : Fin 2 → ℝ ↦ 0 < U 0)
    (Classical.decPred _) _ _ _ _ h5

/-- When the fifth-order candidate has non-positive area and the fourth-order candidate has
positive area, `moodBloodCellPosSelect` selects `(.fourth, u4)`. -/
@[simp] theorem moodBloodCellPosSelect_eq_fourth {u5 u4 u3 u1 : Fin 2 → ℝ}
    (h5 : ¬ 0 < u5 0) (h4 : 0 < u4 0) :
    moodBloodCellPosSelect u5 u4 u3 u1 = (.fourth, u4) := by
  rw [moodBloodCellPosSelect_def]
  exact @moodCascadeSelect_eq_fourth _ (fun U : Fin 2 → ℝ ↦ 0 < U 0)
    (Classical.decPred _) _ _ _ _ h5 h4

/-- When the fifth- and fourth-order candidates fail and the third-order candidate has positive
area, `moodBloodCellPosSelect` selects `(.third, u3)`. -/
@[simp] theorem moodBloodCellPosSelect_eq_third {u5 u4 u3 u1 : Fin 2 → ℝ}
    (h5 : ¬ 0 < u5 0) (h4 : ¬ 0 < u4 0) (h3 : 0 < u3 0) :
    moodBloodCellPosSelect u5 u4 u3 u1 = (.third, u3) := by
  rw [moodBloodCellPosSelect_def]
  exact @moodCascadeSelect_eq_third _ (fun U : Fin 2 → ℝ ↦ 0 < U 0)
    (Classical.decPred _) _ _ _ _ h5 h4 h3

/-- When all higher-order candidates fail positivity, `moodBloodCellPosSelect` falls back to
`(.first, u1)`. -/
@[simp] theorem moodBloodCellPosSelect_eq_first {u5 u4 u3 u1 : Fin 2 → ℝ}
    (h5 : ¬ 0 < u5 0) (h4 : ¬ 0 < u4 0) (h3 : ¬ 0 < u3 0) :
    moodBloodCellPosSelect u5 u4 u3 u1 = (.first, u1) := by
  rw [moodBloodCellPosSelect_def]
  exact @moodCascadeSelect_eq_first _ (fun U : Fin 2 → ℝ ↦ 0 < U 0)
    (Classical.decPred _) _ _ _ _ h5 h4 h3

/-- `moodBloodCellPosSelect` preserves strict area positivity whenever the first-order fallback
`u1` has positive area. -/
theorem moodBloodCellPosSelect_area_pos_of_fallback {u5 u4 u3 u1 : Fin 2 → ℝ} (h1 : 0 < u1 0) :
    0 < (moodBloodCellPosSelect u5 u4 u3 u1).2 0 := by
  rw [moodBloodCellPosSelect_def]
  exact @moodCascadeSelect_admissible _ (fun U : Fin 2 → ℝ ↦ 0 < U 0)
    (Classical.decPred _) _ _ _ _ h1

/-- End-to-end cell positivity of the MOOD cascade stabilized with the first-order LLF fallback
under the local interface-viscosity CFL condition. -/
theorem moodBloodCellPosSelect_area_pos (tl : TubeLaw) {K A₀ dt dx : ℝ}
    {U : ℤ → Fin 2 → ℝ} {j : ℤ} (u5 u4 u3 : Fin 2 → ℝ)
    (hK : 0 < K) (hA₀ : 0 < A₀) (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hAL : 0 < U (j - 1) 0) (hAC : 0 < U j 0) (hAR : 0 < U (j + 1) 0)
    (hcfl : dt * (llfInterfaceViscosity tl K A₀ (U j) (U (j + 1)) +
      llfInterfaceViscosity tl K A₀ (U (j - 1)) (U j)) ≤ 2 * dx) :
    0 < (moodBloodCellPosSelect u5 u4 u3
      (llfBloodStep tl K A₀ dt dx
        (fun k ↦ llfInterfaceViscosity tl K A₀ (U k) (U (k + 1))) U j)).2 0 :=
  moodBloodCellPosSelect_area_pos_of_fallback
    (llfBloodStep_area_pos_of_localViscosity tl hK hA₀ hdx hdt hAL hAC hAR hcfl)

/-- Steady-state preservation for `moodBloodCellPosSelect`: an admissible steady state preserved
by the fifth-order candidate stays at fifth order. -/
theorem moodBloodCellPosSelect_preserves_steadyState {u u5 u4 u3 u1 : Fin 2 → ℝ}
    (h5 : u5 = u) (hu : 0 < u 0) :
    moodBloodCellPosSelect u5 u4 u3 u1 = (.fifth, u) := by
  rw [moodBloodCellPosSelect_def]
  exact @moodCascadeSelect_preserves_steadyState _ (fun U : Fin 2 → ℝ ↦ 0 < U 0)
    (Classical.decPred _) _ _ _ _ _ h5 hu

end Papers.arxiv_2404_18124

end

end
