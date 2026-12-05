module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Order.Field

/-!
# Radiation Shock Formation Bounds via Riemann Invariants and Riccati Blow-Up

This module formalizes the radiation fluid (`K = 1/3`, `0 < α ≤ 1`) shock-formation analysis from
Section V of Fajman, Maliborski, Ofner, Oliynyk, and Wyatt (`arXiv:2405.03431v1`, lines 481–494)
under standard Lean axioms:

1. **Radiation four-velocity parameterization**: `radVelZero`, `radVelOne`, and unit timelike
   normalization `-(u^0)^2 + (u^1)^2 = -1` on `(-1, 1)` (`neg_sq_radVelZero_add_sq_radVelOne`).
2. **Riemann invariants and rescaled variables**: `radLogDensityPhi`, `radRiemannR`,
   `radRiemannS`, `radRescaledR`, and `radRescaledS`, plus reconstruction identities
   (`radRiemannR_add_radRiemannS`, `radRiemannR_sub_radRiemannS`,
   `radRescaledR_mul_radRescaledS`, `radRescaledR_div_radRescaledS`).
3. **Riccati ODE and periodic initial profiles**: `radRiccatiCoeff`, `radRiccatiRhs`, positivity
(`radRiccatiCoeff_pos`), and positive spatial derivative on
   `[0, 2π]` for non-constant `2π`-periodic profiles (`exists_pos_deriv_of_periodic_nonconst`).
4. **Finite-time Riccati blow-up for `0 < α ≤ 1`**: `radBlowUpTimeSubcrit`,
   `radBlowUpTimeLinear`, `radBlowUpTime`, `radRiccatiSolSubcrit`, `radRiccatiSolLinear`,
   `radRiccati_blowUp_subcritical`, `radRiccati_blowUp_linear`, `no_global_radRiccati_solution`,
   and `no_global_radRiccati_of_periodic_nonconst_init`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_03431

/-! ## 1. Radiation Velocity Components and Lorentz Normalization -/

/-- Time component `u^0 = (1 - u^2)^(-1/2)` of the radiation four-velocity for `u ∈ (-1, 1)`. -/
def radVelZero (u : ℝ) : ℝ := (1 - u ^ 2) ^ (-(1 / 2 : ℝ))

lemma radVelZero_def : radVelZero = fun u ↦ (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) := by rfl

@[simp, grind =]
lemma radVelZero_apply (u : ℝ) : radVelZero u = (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) := by rfl

/-- Spatial component `u^1 = u (1 - u^2)^(-1/2)` of the radiation fluid four-velocity for
three-velocity parameter `u ∈ (-1, 1)`. -/
def radVelOne (u : ℝ) : ℝ := u * (1 - u ^ 2) ^ (-(1 / 2 : ℝ))

lemma radVelOne_def : radVelOne = fun u ↦ u * (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) := by rfl

@[simp, grind =]
lemma radVelOne_apply (u : ℝ) : radVelOne u = u * (1 - u ^ 2) ^ (-(1 / 2 : ℝ)) := by rfl

private lemma one_sub_sq_pos_of_lt {u : ℝ} (hu₁ : -1 < u) (hu₂ : u < 1) : 0 < 1 - u ^ 2 := by
  nlinarith

/-- Factorization `u^1 = u u^0` relating the spatial and temporal velocity components. -/
lemma radVelOne_eq_mul_radVelZero (u : ℝ) : radVelOne u = u * radVelZero u := by rfl

/-- At zero three-velocity (`u = 0`), the temporal component `u^0` equals `1`. -/
lemma radVelZero_zero : radVelZero 0 = 1 := by simp [radVelZero]

/-- At zero three-velocity (`u = 0`), the spatial component `u^1` vanishes. -/
lemma radVelOne_zero : radVelOne 0 = 0 := by simp [radVelOne]

/-- Strict positivity of `u^0 = (1 - u^2)^(-1/2)` on the subluminal interval `(-1, 1)`. -/
lemma radVelZero_pos {u : ℝ} (hu₁ : -1 < u) (hu₂ : u < 1) : 0 < radVelZero u :=
  Real.rpow_pos_of_pos (one_sub_sq_pos_of_lt hu₁ hu₂) _

/-- Recovery of the three-velocity parameter `u = u^1 / u^0` for `u ∈ (-1, 1)`. -/
lemma radVelOne_div_radVelZero {u : ℝ} (hu₁ : -1 < u) (hu₂ : u < 1) :
    radVelOne u / radVelZero u = u := by
  rw [radVelOne_eq_mul_radVelZero, mul_div_assoc, div_self (radVelZero_pos hu₁ hu₂).ne', mul_one]

/-- Square identity `(u^0)^2 = (1 - u^2)⁻¹` for `u ∈ (-1, 1)`. -/
lemma sq_radVelZero {u : ℝ} (hu₁ : -1 < u) (hu₂ : u < 1) :
    radVelZero u ^ 2 = (1 - u ^ 2)⁻¹ := by
  have hpos : 0 < 1 - u ^ 2 := one_sub_sq_pos_of_lt hu₁ hu₂
  rw [radVelZero_apply, ← Real.rpow_natCast ((1 - u ^ 2) ^ (-(1 / 2 : ℝ))) 2,
    ← Real.rpow_mul hpos.le, show -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num,
    Real.rpow_neg_one]

/-- Unit timelike normalization `-(u^0)^2 + (u^1)^2 = -1` for `u ∈ (-1, 1)`. -/
theorem neg_sq_radVelZero_add_sq_radVelOne {u : ℝ} (hu₁ : -1 < u) (hu₂ : u < 1) :
    -(radVelZero u ^ 2) + radVelOne u ^ 2 = -1 := by
  have hpos : 1 - u ^ 2 ≠ 0 := (one_sub_sq_pos_of_lt hu₁ hu₂).ne'
  calc
    -(radVelZero u ^ 2) + radVelOne u ^ 2
        = -(1 - u ^ 2) * radVelZero u ^ 2 := by rw [radVelOne_eq_mul_radVelZero, mul_pow]; ring
    _ = -(1 - u ^ 2) * (1 - u ^ 2)⁻¹ := by rw [sq_radVelZero hu₁ hu₂]
    _ = -1 := by rw [neg_mul, mul_inv_cancel₀ hpos]

/-! ## 2. Scaled Log Energy Density and Riemann Invariants -/

/-- Sound-speed scaled logarithmic energy density `φ = (√K / (1 + K)) log (ρ / ρ_c)`. -/
def radLogDensityPhi (K ρ_c ρ : ℝ) : ℝ := (Real.sqrt K / (1 + K)) * Real.log (ρ / ρ_c)

lemma radLogDensityPhi_def :
    radLogDensityPhi = fun K ρ_c ρ ↦ (Real.sqrt K / (1 + K)) * Real.log (ρ / ρ_c) := by rfl

@[simp, grind =]
lemma radLogDensityPhi_apply (K ρ_c ρ : ℝ) :
    radLogDensityPhi K ρ_c ρ = (Real.sqrt K / (1 + K)) * Real.log (ρ / ρ_c) := by rfl

/-- At the reference density `ρ = ρ_c ≠ 0`, the scaled logarithmic density `φ` vanishes. -/
lemma radLogDensityPhi_self {K ρ_c : ℝ} (hρc : ρ_c ≠ 0) : radLogDensityPhi K ρ_c ρ_c = 0 := by
  simp [radLogDensityPhi, div_self hρc]

/-- Specialization of `φ` at the radiation sound-speed parameter `K = 1 / 3`, yielding prefactor
`√3 / 4`. -/
lemma radLogDensityPhi_radiation (ρ_c ρ : ℝ) :
    radLogDensityPhi (1 / 3) ρ_c ρ = (Real.sqrt 3 / 4) * Real.log (ρ / ρ_c) := by
  rw [radLogDensityPhi_apply]
  congr 1
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt_ne : Real.sqrt 3 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hsq; norm_num at hsq
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  field_simp [hsqrt_ne]
  nlinarith [hsq]

/-- Forward relativistic Riemann invariant `r = φ + (1 / 2) log ((1 + u) / (1 - u))`. -/
def radRiemannR (φ u : ℝ) : ℝ := φ + (1 / 2) * Real.log ((1 + u) / (1 - u))

lemma radRiemannR_def :
    radRiemannR = fun φ u ↦ φ + (1 / 2) * Real.log ((1 + u) / (1 - u)) := by rfl

@[simp, grind =]
lemma radRiemannR_apply (φ u : ℝ) :
    radRiemannR φ u = φ + (1 / 2) * Real.log ((1 + u) / (1 - u)) := by rfl

/-- Backward relativistic Riemann invariant `s = φ - (1 / 2) log ((1 + u) / (1 - u))`. -/
def radRiemannS (φ u : ℝ) : ℝ := φ - (1 / 2) * Real.log ((1 + u) / (1 - u))

lemma radRiemannS_def :
    radRiemannS = fun φ u ↦ φ - (1 / 2) * Real.log ((1 + u) / (1 - u)) := by rfl

@[simp, grind =]
lemma radRiemannS_apply (φ u : ℝ) :
    radRiemannS φ u = φ - (1 / 2) * Real.log ((1 + u) / (1 - u)) := by rfl

/-- Sum identity `r + s = 2 φ` recovering the scaled logarithmic density from `(r, s)`. -/
theorem radRiemannR_add_radRiemannS (φ u : ℝ) : radRiemannR φ u + radRiemannS φ u = 2 * φ := by
  simp only [radRiemannR_apply, radRiemannS_apply]; ring

/-- Difference identity `r - s = log ((1 + u) / (1 - u))` recovering twice the fluid rapidity. -/
theorem radRiemannR_sub_radRiemannS (φ u : ℝ) :
    radRiemannR φ u - radRiemannS φ u = Real.log ((1 + u) / (1 - u)) := by
  simp only [radRiemannR_apply, radRiemannS_apply]; ring

/-- At zero three-velocity (`u = 0`), `r` reduces to `φ`. -/
lemma radRiemannR_zero (φ : ℝ) : radRiemannR φ 0 = φ := by simp [radRiemannR]

/-- At zero three-velocity (`u = 0`), `s` reduces to `φ`. -/
lemma radRiemannS_zero (φ : ℝ) : radRiemannS φ 0 = φ := by simp [radRiemannS]

/-- Velocity-reversal symmetry `r(φ, -u) = s(φ, u)`. -/
lemma radRiemannR_neg (φ u : ℝ) : radRiemannR φ (-u) = radRiemannS φ u := by
  rw [radRiemannR_apply, radRiemannS_apply,
    show (1 + -u) / (1 - -u) = ((1 + u) / (1 - u))⁻¹ by rw [inv_div]; ring_nf, Real.log_inv]
  ring

/-- Time-rescaled forward Riemann invariant `R = t^(-c) exp r`. -/
def radRescaledR (c t r : ℝ) : ℝ := t ^ (-c) * Real.exp r

lemma radRescaledR_def : radRescaledR = fun c t r ↦ t ^ (-c) * Real.exp r := by rfl

@[simp, grind =]
lemma radRescaledR_apply (c t r : ℝ) : radRescaledR c t r = t ^ (-c) * Real.exp r := by rfl

/-- Time-rescaled backward Riemann invariant `S = t^(-c) exp s`. -/
def radRescaledS (c t s : ℝ) : ℝ := t ^ (-c) * Real.exp s

lemma radRescaledS_def : radRescaledS = fun c t s ↦ t ^ (-c) * Real.exp s := by rfl

@[simp, grind =]
lemma radRescaledS_apply (c t s : ℝ) : radRescaledS c t s = t ^ (-c) * Real.exp s := by rfl

/-- Strict positivity of the rescaled invariant `R = t^(-c) exp r` for `t > 0`. -/
theorem radRescaledR_pos {c t r : ℝ} (ht : 0 < t) : 0 < radRescaledR c t r :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

/-- Strict positivity of the rescaled invariant `S = t^(-c) exp s` for `t > 0`. -/
theorem radRescaledS_pos {c t s : ℝ} (ht : 0 < t) : 0 < radRescaledS c t s :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

/-- Product identity `R * S = t^(-2 c) exp (2 φ)` for `t > 0`. -/
theorem radRescaledR_mul_radRescaledS {c t : ℝ} (ht : 0 < t) (φ u : ℝ) :
    radRescaledR c t (radRiemannR φ u) * radRescaledS c t (radRiemannS φ u) =
      t ^ (-2 * c) * Real.exp (2 * φ) := by
  calc
    radRescaledR c t (radRiemannR φ u) * radRescaledS c t (radRiemannS φ u)
        = (t ^ (-c) * t ^ (-c)) * (Real.exp (radRiemannR φ u) * Real.exp (radRiemannS φ u)) := by
            simp only [radRescaledR_apply, radRescaledS_apply]; ring
    _ = t ^ (-c + -c) * Real.exp (radRiemannR φ u + radRiemannS φ u) := by
            rw [← Real.rpow_add ht, ← Real.exp_add]
    _ = t ^ (-2 * c) * Real.exp (2 * φ) := by rw [radRiemannR_add_radRiemannS]; ring_nf

/-- Quotient identity `R / S = (1 + u) / (1 - u)` for `t > 0` and `u ∈ (-1, 1)`. -/
theorem radRescaledR_div_radRescaledS {c t φ u : ℝ} (ht : 0 < t) (hu₁ : -1 < u) (hu₂ : u < 1) :
    radRescaledR c t (radRiemannR φ u) / radRescaledS c t (radRiemannS φ u) =
      (1 + u) / (1 - u) := by
  have htc : t ^ (-c) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [radRescaledR_apply, radRescaledS_apply, mul_div_mul_left _ _ htc, ← Real.exp_sub,
    radRiemannR_sub_radRiemannS, Real.exp_log (div_pos (by linarith) (by linarith))]

/-! ## 3. Radiation Riccati ODE and Positive Derivative on Periodic Profiles -/

/-- Coefficient `(12 S (3 α)^(1 - α)) / ((3 + √3) R + (3 - √3) S)^2` of the radiation Riccati
differential equation for `W = ∂_x R`. -/
def radRiccatiCoeff (α R S : ℝ) : ℝ :=
  (12 * S * (3 * α) ^ (1 - α)) / ((3 + Real.sqrt 3) * R + (3 - Real.sqrt 3) * S) ^ 2

lemma radRiccatiCoeff_def :
    radRiccatiCoeff = fun α R S ↦
      (12 * S * (3 * α) ^ (1 - α)) / ((3 + Real.sqrt 3) * R + (3 - Real.sqrt 3) * S) ^ 2 := by rfl

@[simp, grind =]
lemma radRiccatiCoeff_apply (α R S : ℝ) :
    radRiccatiCoeff α R S =
      (12 * S * (3 * α) ^ (1 - α)) / ((3 + Real.sqrt 3) * R + (3 - Real.sqrt 3) * S) ^ 2 := by rfl

/-- Right-hand side `radRiccatiCoeff α R S * t^(-α) * W^2` of the radiation Riccati equation for
`dW / dt`. -/
def radRiccatiRhs (α R S t W : ℝ) : ℝ := radRiccatiCoeff α R S * t ^ (-α) * W ^ 2

lemma radRiccatiRhs_def :
    radRiccatiRhs = fun α R S t W ↦ radRiccatiCoeff α R S * t ^ (-α) * W ^ 2 := by rfl

@[simp, grind =]
lemma radRiccatiRhs_apply (α R S t W : ℝ) :
    radRiccatiRhs α R S t W = radRiccatiCoeff α R S * t ^ (-α) * W ^ 2 := by rfl

/-- At linear expansion (`α = 1`), the factor `(3 α)^(1 - α)` simplifies to `1`. -/
lemma radRiccatiCoeff_one (R S : ℝ) :
    radRiccatiCoeff 1 R S =
      (12 * S) / ((3 + Real.sqrt 3) * R + (3 - Real.sqrt 3) * S) ^ 2 := by
  simp [radRiccatiCoeff]

private lemma sqrt_three_lt_three : Real.sqrt 3 < 3 := by
  have h9 : Real.sqrt 3 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h9

/-- Strict positivity of `radRiccatiCoeff α R S` for `0 < α`, `0 < R`, and `0 < S`. -/
theorem radRiccatiCoeff_pos {α R S : ℝ} (hα : 0 < α) (hR : 0 < R) (hS : 0 < S) :
    0 < radRiccatiCoeff α R S := by
  rw [radRiccatiCoeff_apply]
  have hdenom_base : 0 < (3 + Real.sqrt 3) * R + (3 - Real.sqrt 3) * S :=
    add_pos (mul_pos (by positivity) hR) (mul_pos (sub_pos.mpr sqrt_three_lt_three) hS)
  exact div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _))
    (sq_pos_of_pos hdenom_base)

/-- Nonnegativity of the Riccati right-hand side for `0 < α`, `0 < R`, `0 < S`, and `0 < t`. -/
lemma radRiccatiRhs_nonneg {α R S t W : ℝ} (hα : 0 < α) (hR : 0 < R) (hS : 0 < S) (ht : 0 < t) :
    0 ≤ radRiccatiRhs α R S t W :=
  mul_nonneg (mul_nonneg (radRiccatiCoeff_pos hα hR hS).le (Real.rpow_pos_of_pos ht _).le)
    (sq_nonneg W)

private lemma periodic_reduce_Ico {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T)
    (hT : 0 < T) (x : ℝ) : ∃ z ∈ Set.Ico 0 T, f z = f x := by
  refine ⟨x - ⌊x / T⌋ • T, ⟨?_, ?_⟩, hper.sub_zsmul_eq ⌊x / T⌋⟩
  · have hle : (⌊x / T⌋ : ℝ) * T ≤ x := (le_div_iff₀ hT).mp (Int.floor_le (x / T))
    simpa [zsmul_eq_mul] using sub_nonneg.mpr hle
  · have hlt : x < ((⌊x / T⌋ : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))
    simp only [zsmul_eq_mul]; linarith

/-- Any differentiable, non-constant `2π`-periodic initial profile `R₀ : ℝ → ℝ` attains a
strictly positive derivative at some point `x₀ ∈ [0, 2π]`. -/
theorem exists_pos_deriv_of_periodic_nonconst {R₀ : ℝ → ℝ}
    (hper : Function.Periodic R₀ (2 * Real.pi))
    (hdiff : Differentiable ℝ R₀)
    (hnonconst : ∃ x y : ℝ, R₀ x ≠ R₀ y) :
    ∃ x₀ ∈ Set.Icc 0 (2 * Real.pi), 0 < deriv R₀ x₀ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  rcases hnonconst with ⟨x, y, hxy⟩
  rcases periodic_reduce_Ico hper h2pi x with ⟨zx, hzx_mem, hzx_eq⟩
  rcases periodic_reduce_Ico hper h2pi y with ⟨zy, hzy_mem, hzy_eq⟩
  have ⟨z, ⟨hz0, hz2pi⟩, hzne⟩ : ∃ z ∈ Set.Ico 0 (2 * Real.pi), R₀ z ≠ R₀ 0 := by
    by_cases hzx0 : R₀ zx = R₀ 0
    · exact ⟨zy, hzy_mem, fun hzy0 ↦ hxy (by rw [← hzx_eq, ← hzy_eq, hzx0, hzy0])⟩
    · exact ⟨zx, hzx_mem, hzx0⟩
  have hz_pos : 0 < z := lt_of_le_of_ne hz0 (fun h0 ↦ hzne (congrArg R₀ h0.symm))
  rcases lt_or_gt_of_ne hzne with hlt | hgt
  · have hlt' : R₀ z < R₀ (2 * Real.pi) := by
      rwa [show R₀ (2 * Real.pi) = R₀ 0 by simpa using hper 0]
    obtain ⟨c, ⟨hcz, hc2pi⟩, hc_eq⟩ :=
      exists_deriv_eq_slope R₀ hz2pi hdiff.continuous.continuousOn hdiff.differentiableOn
    exact ⟨c, ⟨by linarith, hc2pi.le⟩, hc_eq ▸ div_pos (sub_pos.mpr hlt') (sub_pos.mpr hz2pi)⟩
  · obtain ⟨c, ⟨hc0, hcz⟩, hc_eq⟩ :=
      exists_deriv_eq_slope R₀ hz_pos hdiff.continuous.continuousOn hdiff.differentiableOn
    exact ⟨c, ⟨hc0.le, by linarith⟩, hc_eq ▸ div_pos (sub_pos.mpr hgt) (sub_pos.mpr hz_pos)⟩

/-! ## 4. Explicit Blow-Up Times, Exact Riccati Solutions, and Finite-Time Blow-Up -/

/-- Exact blow-up time `(1 + (1 - α) / (radRiccatiCoeff α R S * W₀))^((1 - α)⁻¹)` for the
subcritical radiation Riccati equation (`0 < α < 1`) with initial value `W(1) = W₀ > 0`. -/
def radBlowUpTimeSubcrit (α R S W₀ : ℝ) : ℝ :=
  (1 + (1 - α) / (radRiccatiCoeff α R S * W₀)) ^ ((1 - α)⁻¹)

lemma radBlowUpTimeSubcrit_def :
    radBlowUpTimeSubcrit = fun α R S W₀ ↦
      (1 + (1 - α) / (radRiccatiCoeff α R S * W₀)) ^ ((1 - α)⁻¹) := by rfl

@[simp, grind =]
lemma radBlowUpTimeSubcrit_apply (α R S W₀ : ℝ) :
    radBlowUpTimeSubcrit α R S W₀ =
      (1 + (1 - α) / (radRiccatiCoeff α R S * W₀)) ^ ((1 - α)⁻¹) := by rfl

/-- Exact blow-up time `exp (1 / (radRiccatiCoeff 1 R S * W₀))` for the linear-expansion
radiation Riccati equation (`α = 1`) with initial value `W(1) = W₀ > 0`. -/
def radBlowUpTimeLinear (R S W₀ : ℝ) : ℝ := Real.exp (1 / (radRiccatiCoeff 1 R S * W₀))

lemma radBlowUpTimeLinear_def :
    radBlowUpTimeLinear = fun R S W₀ ↦ Real.exp (1 / (radRiccatiCoeff 1 R S * W₀)) := by rfl

@[simp, grind =]
lemma radBlowUpTimeLinear_apply (R S W₀ : ℝ) :
    radBlowUpTimeLinear R S W₀ = Real.exp (1 / (radRiccatiCoeff 1 R S * W₀)) := by rfl

/-- Unified finite blow-up time for the radiation Riccati equation across `0 < α ≤ 1`. -/
def radBlowUpTime (α R S W₀ : ℝ) : ℝ :=
  if α = 1 then radBlowUpTimeLinear R S W₀ else radBlowUpTimeSubcrit α R S W₀

lemma radBlowUpTime_def :
    radBlowUpTime = fun α R S W₀ ↦
      if α = 1 then radBlowUpTimeLinear R S W₀ else radBlowUpTimeSubcrit α R S W₀ := by rfl

@[simp, grind =]
lemma radBlowUpTime_apply (α R S W₀ : ℝ) :
    radBlowUpTime α R S W₀ =
      if α = 1 then radBlowUpTimeLinear R S W₀ else radBlowUpTimeSubcrit α R S W₀ := by rfl

/-- For `α < 1`, `radBlowUpTime` agrees with `radBlowUpTimeSubcrit`. -/
lemma radBlowUpTime_of_lt_one {α : ℝ} (hα : α < 1) (R S W₀ : ℝ) :
    radBlowUpTime α R S W₀ = radBlowUpTimeSubcrit α R S W₀ := by
  rw [radBlowUpTime_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hα.ne)]

/-- At `α = 1`, `radBlowUpTime` agrees with `radBlowUpTimeLinear`. -/
lemma radBlowUpTime_one (R S W₀ : ℝ) : radBlowUpTime 1 R S W₀ = radBlowUpTimeLinear R S W₀ := by
  simp [radBlowUpTime]

/-- The subcritical blow-up time strictly exceeds `1` when `0 < α < 1` and `0 < R, S, W₀`. -/
theorem one_lt_radBlowUpTimeSubcrit {α R S W₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hR : 0 < R) (hS : 0 < S) (hW₀ : 0 < W₀) : 1 < radBlowUpTimeSubcrit α R S W₀ := by
  rw [radBlowUpTimeSubcrit_apply]
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hfrac := div_pos h1α (mul_pos (radRiccatiCoeff_pos hα₀ hR hS) hW₀)
  exact Real.one_lt_rpow (by linarith) (inv_pos.mpr h1α)

/-- The linear-expansion blow-up time strictly exceeds `1` when `0 < R`, `0 < S`, and `0 < W₀`. -/
theorem one_lt_radBlowUpTimeLinear {R S W₀ : ℝ} (hR : 0 < R) (hS : 0 < S) (hW₀ : 0 < W₀) :
    1 < radBlowUpTimeLinear R S W₀ :=
  Real.one_lt_exp_iff.mpr
    (div_pos zero_lt_one (mul_pos (radRiccatiCoeff_pos zero_lt_one hR hS) hW₀))

/-- Across `0 < α ≤ 1`, `1 < radBlowUpTime α R S W₀` for positive `R, S, W₀`. -/
theorem one_lt_radBlowUpTime {α R S W₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hR : 0 < R) (hS : 0 < S) (hW₀ : 0 < W₀) : 1 < radBlowUpTime α R S W₀ := by
  rcases eq_or_lt_of_le hα₁ with rfl | hlt
  · simpa using one_lt_radBlowUpTimeLinear hR hS hW₀
  · rw [radBlowUpTime_of_lt_one hlt]; exact one_lt_radBlowUpTimeSubcrit hα₀ hlt hR hS hW₀

/-- Explicit classical solution `(W₀⁻¹ - κ (t^(1 - α) - 1) / (1 - α))⁻¹` of the subcritical
radiation Riccati ODE on `[1, radBlowUpTimeSubcrit α R S W₀)`. -/
def radRiccatiSolSubcrit (α R S W₀ t : ℝ) : ℝ :=
  (W₀⁻¹ - radRiccatiCoeff α R S * ((t ^ (1 - α) - 1) / (1 - α)))⁻¹

lemma radRiccatiSolSubcrit_def :
    radRiccatiSolSubcrit = fun α R S W₀ t ↦
      (W₀⁻¹ - radRiccatiCoeff α R S * ((t ^ (1 - α) - 1) / (1 - α)))⁻¹ := by rfl

@[simp, grind =]
lemma radRiccatiSolSubcrit_apply (α R S W₀ t : ℝ) :
    radRiccatiSolSubcrit α R S W₀ t =
      (W₀⁻¹ - radRiccatiCoeff α R S * ((t ^ (1 - α) - 1) / (1 - α)))⁻¹ := by rfl

/-- At `t = 1`, `radRiccatiSolSubcrit` attains the initial datum `W₀`. -/
lemma radRiccatiSolSubcrit_one (α R S W₀ : ℝ) : radRiccatiSolSubcrit α R S W₀ 1 = W₀ := by
  simp [radRiccatiSolSubcrit]

/-- Explicit classical solution `(W₀⁻¹ - κ log t)⁻¹` of the linear-expansion (`α = 1`) radiation
Riccati ODE on `[1, radBlowUpTimeLinear R S W₀)`. -/
def radRiccatiSolLinear (R S W₀ t : ℝ) : ℝ := (W₀⁻¹ - radRiccatiCoeff 1 R S * Real.log t)⁻¹

lemma radRiccatiSolLinear_def :
    radRiccatiSolLinear = fun R S W₀ t ↦ (W₀⁻¹ - radRiccatiCoeff 1 R S * Real.log t)⁻¹ := by rfl

@[simp, grind =]
lemma radRiccatiSolLinear_apply (R S W₀ t : ℝ) :
    radRiccatiSolLinear R S W₀ t = (W₀⁻¹ - radRiccatiCoeff 1 R S * Real.log t)⁻¹ := by rfl

/-- At `t = 1`, `radRiccatiSolLinear` attains the initial datum `W₀`. -/
lemma radRiccatiSolLinear_one (R S W₀ : ℝ) : radRiccatiSolLinear R S W₀ 1 = W₀ := by
  simp [radRiccatiSolLinear]

private lemma rpow_radBlowUpTimeSubcrit {α R S W₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hR : 0 < R) (hS : 0 < S) (hW₀ : 0 < W₀) :
    (radBlowUpTimeSubcrit α R S W₀) ^ (1 - α) =
      1 + (1 - α) / (radRiccatiCoeff α R S * W₀) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hbase : 0 ≤ 1 + (1 - α) / (radRiccatiCoeff α R S * W₀) :=
    le_of_lt (add_pos zero_lt_one (div_pos h1α (mul_pos (radRiccatiCoeff_pos hα₀ hR hS) hW₀)))
  rw [radBlowUpTimeSubcrit_apply, ← Real.rpow_mul hbase, inv_mul_cancel₀ h1α.ne', Real.rpow_one]

private lemma hasDerivAt_subcrit_prim {α t : ℝ} (ht : 0 < t) (hα₁ : α < 1) :
    HasDerivAt (fun s : ℝ ↦ (s ^ (1 - α) - 1) / (1 - α)) (t ^ (-α)) t := by
  have hp := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl ht.ne')).sub_const 1
  rw [show 1 - α - 1 = -α by ring] at hp
  have hdiv := hp.div_const (1 - α)
  rwa [mul_div_cancel_left₀ _ (sub_pos.mpr hα₁).ne'] at hdiv

private lemma riccati_sep_blowUp {α R S W₀ T : ℝ} {I sol : ℝ → ℝ}
    (hα₀ : 0 < α) (hR : 0 < R) (hS : 0 < S) (hW₀ : 0 < W₀) (h1T : 1 < T)
    (hsol_eq : ∀ s, sol s = (W₀⁻¹ - radRiccatiCoeff α R S * I s)⁻¹)
    (hIT : I T = 1 / (radRiccatiCoeff α R S * W₀))
    (hI_lt : ∀ s, 0 < s → s < T → I s < 1 / (radRiccatiCoeff α R S * W₀))
    (hI_deriv : ∀ s, 0 < s → HasDerivAt I (s ^ (-α)) s) :
    (∀ t ∈ Set.Ico 1 T, 0 < sol t ∧ HasDerivAt sol (radRiccatiRhs α R S t (sol t)) t) ∧
    Filter.Tendsto sol (nhdsWithin T (Set.Iio T)) Filter.atTop := by
  have hκ : 0 < radRiccatiCoeff α R S := radRiccatiCoeff_pos hα₀ hR hS
  let g : ℝ → ℝ := fun s ↦ W₀⁻¹ - radRiccatiCoeff α R S * I s
  have hg_pos : ∀ s, 0 < s → s < T → 0 < g s := fun s hs0 hsT ↦ sub_pos.mpr <|
    calc radRiccatiCoeff α R S * I s
        < radRiccatiCoeff α R S * (1 / (radRiccatiCoeff α R S * W₀)) :=
          mul_lt_mul_of_pos_left (hI_lt s hs0 hsT) hκ
      _ = W₀⁻¹ := by field_simp [hκ.ne', hW₀.ne']
  have hg_deriv : ∀ s, 0 < s → HasDerivAt g (-(radRiccatiCoeff α R S * s ^ (-α))) s :=
    fun s hs0 ↦ ((hI_deriv s hs0).const_mul (radRiccatiCoeff α R S)).const_sub W₀⁻¹
  refine ⟨fun t ⟨ht1, htT⟩ ↦ ?_, ?_⟩
  · have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hgt : 0 < g t := hg_pos t ht0 htT
    refine ⟨hsol_eq t ▸ inv_pos.mpr hgt, ?_⟩
    have hrhs_eq : -(-(radRiccatiCoeff α R S * t ^ (-α))) / g t ^ 2 =
        radRiccatiRhs α R S t (sol t) := by
      rw [radRiccatiRhs_apply, hsol_eq t, neg_neg, inv_pow, div_eq_mul_inv]
    rw [← hrhs_eq, funext hsol_eq]
    exact (hg_deriv t ht0).fun_inv hgt.ne'
  · have hgT : g T = 0 := by dsimp [g]; rw [hIT]; field_simp [hκ.ne', hW₀.ne']; ring
    have hg_cont : ContinuousAt g T := (hg_deriv T (lt_trans zero_lt_one h1T)).continuousAt
    have hmem : Set.Ioo 1 T ∈ nhdsWithin T (Set.Iio T) :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1T)) self_mem_nhdsWithin
    have hg_ev : ∀ᶠ s in nhdsWithin T (Set.Iio T), g s ∈ Set.Ioi (0 : ℝ) := by
      filter_upwards [hmem] with s hs using hg_pos s (lt_trans zero_lt_one hs.1) hs.2
    have hg_gt : Filter.Tendsto g (nhdsWithin T (Set.Iio T)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hgT ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds, hg_ev⟩
    exact hg_gt.inv_tendsto_nhdsGT_zero.congr (fun s ↦ (hsol_eq s).symm)

/-- Finite-time blow-up of the subcritical radiation Riccati equation (`0 < α < 1`): the explicit
solution starts at `W₀ > 0`, remains positive and satisfies the Riccati ODE on
`[1, radBlowUpTimeSubcrit α R S W₀)`, and diverges to `+∞` at the blow-up time. -/
theorem radRiccati_blowUp_subcritical {α R S W₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hR : 0 < R) (hS : 0 < S) (hW₀ : 0 < W₀) :
    1 < radBlowUpTimeSubcrit α R S W₀ ∧ radRiccatiSolSubcrit α R S W₀ 1 = W₀ ∧
    (∀ t ∈ Set.Ico 1 (radBlowUpTimeSubcrit α R S W₀),
      0 < radRiccatiSolSubcrit α R S W₀ t ∧
      HasDerivAt (radRiccatiSolSubcrit α R S W₀)
        (radRiccatiRhs α R S t (radRiccatiSolSubcrit α R S W₀ t)) t) ∧
    Filter.Tendsto (radRiccatiSolSubcrit α R S W₀)
      (nhdsWithin (radBlowUpTimeSubcrit α R S W₀) (Set.Iio (radBlowUpTimeSubcrit α R S W₀)))
      Filter.atTop := by
  have h1T := one_lt_radBlowUpTimeSubcrit hα₀ hα₁ hR hS hW₀
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hIT : ((radBlowUpTimeSubcrit α R S W₀) ^ (1 - α) - 1) / (1 - α) =
      1 / (radRiccatiCoeff α R S * W₀) := by
    rw [rpow_radBlowUpTimeSubcrit hα₀ hα₁ hR hS hW₀]; field_simp [h1α.ne']; ring
  refine ⟨h1T, radRiccatiSolSubcrit_one α R S W₀,
    riccati_sep_blowUp hα₀ hR hS hW₀ h1T (radRiccatiSolSubcrit_apply α R S W₀) hIT ?_ ?_⟩
  · intro s hs0 hsT; rw [← hIT]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.rpow_lt_rpow hs0.le hsT h1α) 1) h1α
  · exact fun _ hs0 ↦ hasDerivAt_subcrit_prim hs0 hα₁

/-- Finite-time blow-up of the linear-expansion radiation Riccati equation (`α = 1`): the explicit
solution starts at `W₀ > 0`, remains positive and satisfies the Riccati ODE on
`[1, radBlowUpTimeLinear R S W₀)`, and diverges to `+∞` at the blow-up time. -/
theorem radRiccati_blowUp_linear {R S W₀ : ℝ} (hR : 0 < R) (hS : 0 < S) (hW₀ : 0 < W₀) :
    1 < radBlowUpTimeLinear R S W₀ ∧ radRiccatiSolLinear R S W₀ 1 = W₀ ∧
    (∀ t ∈ Set.Ico 1 (radBlowUpTimeLinear R S W₀),
      0 < radRiccatiSolLinear R S W₀ t ∧
      HasDerivAt (radRiccatiSolLinear R S W₀)
        (radRiccatiRhs 1 R S t (radRiccatiSolLinear R S W₀ t)) t) ∧
    Filter.Tendsto (radRiccatiSolLinear R S W₀)
      (nhdsWithin (radBlowUpTimeLinear R S W₀) (Set.Iio (radBlowUpTimeLinear R S W₀)))
      Filter.atTop := by
  have h1T := one_lt_radBlowUpTimeLinear hR hS hW₀
  have hIT : Real.log (radBlowUpTimeLinear R S W₀) = 1 / (radRiccatiCoeff 1 R S * W₀) := by
    rw [radBlowUpTimeLinear_apply, Real.log_exp]
  refine ⟨h1T, radRiccatiSolLinear_one R S W₀,
    riccati_sep_blowUp zero_lt_one hR hS hW₀ h1T (radRiccatiSolLinear_apply R S W₀) hIT ?_ ?_⟩
  · intro s hs0 hsT; rw [← hIT]; exact Real.log_lt_log hs0 hsT
  · intro s hs0; rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hs0.ne'

private lemma eq_of_hasDerivAt_zero_on_Icc {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F 0 t) : F b = F a := by
  have hcont : ContinuousOn F (Set.Icc a b) :=
    fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt
  obtain ⟨c, -, hc⟩ :=
    exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hab hcont (fun t ht ↦ hF t ⟨ht.1.le, ht.2.le⟩)
  have hsub : F b - F a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right (sub_pos.mpr hab).ne'
  linarith

private lemma sol_ge_init_on_Icc {α R S : ℝ} {W : ℝ → ℝ} {T : ℝ}
    (hα₀ : 0 < α) (hR : 0 < R) (hS : 0 < S)
    (hsol : ∀ t ∈ Set.Icc 1 T, HasDerivAt W (radRiccatiRhs α R S t (W t)) t) :
    ∀ t ∈ Set.Icc 1 T, W 1 ≤ W t := by
  intro t ⟨ht1, htT⟩
  rcases eq_or_lt_of_le ht1 with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn W (Set.Icc 1 t) :=
      fun s hs ↦ (hsol s ⟨hs.1, hs.2.trans htT⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope W
      (fun s ↦ radRiccatiRhs α R S s (W s)) hlt hcont
      (fun s hs ↦ hsol s ⟨hs.1.le, hs.2.le.trans htT⟩)
    have hrhs_nonneg : 0 ≤ (W t - W 1) / (t - 1) :=
      hc_eq ▸ radRiccatiRhs_nonneg hα₀ hR hS (lt_trans zero_lt_one hc_mem.1)
    have hmul := mul_nonneg hrhs_nonneg (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith

private lemma riccati_sep_no_sol_Icc {α R S W₀ T : ℝ} {I W : ℝ → ℝ}
    (hα₀ : 0 < α) (hR : 0 < R) (hS : 0 < S) (hW₀ : 0 < W₀) (h1T : 1 < T)
    (hI1 : I 1 = 0) (hIT : I T = 1 / (radRiccatiCoeff α R S * W₀))
    (hI_deriv : ∀ s, 0 < s → HasDerivAt I (s ^ (-α)) s)
    (hW1 : W 1 = W₀)
    (hsol : ∀ t ∈ Set.Icc 1 T, HasDerivAt W (radRiccatiRhs α R S t (W t)) t) : False := by
  have hκ : 0 < radRiccatiCoeff α R S := radRiccatiCoeff_pos hα₀ hR hS
  have hW_pos : ∀ t ∈ Set.Icc 1 T, 0 < W t := fun t ht ↦
    lt_of_lt_of_le (hW1 ▸ hW₀) (sol_ge_init_on_Icc hα₀ hR hS hsol t ht)
  let F : ℝ → ℝ := fun t ↦ (W t)⁻¹ + radRiccatiCoeff α R S * I t
  have hF_deriv : ∀ t ∈ Set.Icc 1 T, HasDerivAt F 0 t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hWt_ne : W t ≠ 0 := (hW_pos t ht).ne'
    have hinvW : HasDerivAt (fun s ↦ (W s)⁻¹) (-(radRiccatiCoeff α R S * t ^ (-α))) t := by
      have hsimp : -(radRiccatiRhs α R S t (W t)) / W t ^ 2 =
          -(radRiccatiCoeff α R S * t ^ (-α)) := by
        rw [radRiccatiRhs_apply]; field_simp [hWt_ne]
      rw [← hsimp]
      exact (hsol t ht).fun_inv hWt_ne
    have hz : -(radRiccatiCoeff α R S * t ^ (-α)) + radRiccatiCoeff α R S * t ^ (-α) = 0 :=
      neg_add_cancel _
    rw [← hz]
    exact hinvW.fun_add ((hI_deriv t ht0).const_mul (radRiccatiCoeff α R S))
  have hF_eq : F T = F 1 := eq_of_hasDerivAt_zero_on_Icc h1T hF_deriv
  have hF1 : F 1 = W₀⁻¹ := by simp [F, hW1, hI1]
  have hFT : F T = (W T)⁻¹ + W₀⁻¹ := by
    dsimp [F]; rw [hIT]; congr 1; field_simp [hκ.ne', hW₀.ne']
  rw [hF1, hFT] at hF_eq
  linarith [inv_pos.mpr (hW_pos T ⟨h1T.le, le_rfl⟩)]

/-- No differentiable function `W : ℝ → ℝ` with `W 1 = W₀ > 0` can satisfy the radiation Riccati
ODE across `[1, radBlowUpTime α R S W₀]` for any `0 < α ≤ 1`. -/
theorem no_global_radRiccati_solution_on_Icc {α R S W₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hR : 0 < R) (hS : 0 < S) (hW₀ : 0 < W₀) :
    ¬ ∃ W : ℝ → ℝ, W 1 = W₀ ∧
      ∀ t ∈ Set.Icc 1 (radBlowUpTime α R S W₀), HasDerivAt W (radRiccatiRhs α R S t (W t)) t := by
  rintro ⟨W, hW1, hsol⟩
  have h1T : 1 < radBlowUpTime α R S W₀ := one_lt_radBlowUpTime hα₀ hα₁ hR hS hW₀
  rcases eq_or_lt_of_le hα₁ with rfl | hlt
  · refine riccati_sep_no_sol_Icc (I := Real.log) zero_lt_one hR hS hW₀ h1T Real.log_one ?_ ?_
      hW1 hsol
    · rw [radBlowUpTime_one, radBlowUpTimeLinear_apply, Real.log_exp]
    · intro s hs0; rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hs0.ne'
  · have h1α : 0 < 1 - α := sub_pos.mpr hlt
    refine riccati_sep_no_sol_Icc (I := fun s ↦ (s ^ (1 - α) - 1) / (1 - α))
      hα₀ hR hS hW₀ h1T (by simp) ?_ (fun _ hs0 ↦ hasDerivAt_subcrit_prim hs0 hlt) hW1 hsol
    rw [radBlowUpTime_of_lt_one hlt, rpow_radBlowUpTimeSubcrit hα₀ hlt hR hS hW₀]
    field_simp [h1α.ne']; ring

/-- Non-existence of any global classical solution on `[1, ∞)` to the radiation Riccati ODE for
`0 < α ≤ 1`, `0 < R`, `0 < S`, and positive initial derivative `0 < W₀`. -/
theorem no_global_radRiccati_solution {α R S W₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hR : 0 < R) (hS : 0 < S) (hW₀ : 0 < W₀) :
    ¬ ∃ W : ℝ → ℝ, W 1 = W₀ ∧ ∀ t ≥ 1, HasDerivAt W (radRiccatiRhs α R S t (W t)) t :=
  fun ⟨W, hW1, hsol⟩ ↦ no_global_radRiccati_solution_on_Icc hα₀ hα₁ hR hS hW₀
    ⟨W, hW1, fun t ht ↦ hsol t ht.1⟩

/-- Every differentiable, non-constant, positive `2π`-periodic initial Riemann-invariant profile
`R₀ : ℝ → ℝ` launches finite-time Riccati blow-up along at least one characteristic `x₀ ∈ [0, 2π]`
for all `0 < α ≤ 1` and `0 < S`. -/
theorem no_global_radRiccati_of_periodic_nonconst_init {α S : ℝ} {R₀ : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hS : 0 < S) (hper : Function.Periodic R₀ (2 * Real.pi))
    (hdiff : Differentiable ℝ R₀) (hRpos : ∀ x, 0 < R₀ x) (hnonconst : ∃ x y, R₀ x ≠ R₀ y) :
    ∃ x₀ ∈ Set.Icc 0 (2 * Real.pi), 0 < deriv R₀ x₀ ∧
      1 < radBlowUpTime α (R₀ x₀) S (deriv R₀ x₀) ∧
      ¬ ∃ W : ℝ → ℝ, W 1 = deriv R₀ x₀ ∧
        ∀ t ≥ 1, HasDerivAt W (radRiccatiRhs α (R₀ x₀) S t (W t)) t := by
  obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ := exists_pos_deriv_of_periodic_nonconst hper hdiff hnonconst
  exact ⟨x₀, hx₀_mem, hx₀_pos, one_lt_radBlowUpTime hα₀ hα₁ (hRpos x₀) hS hx₀_pos,
    no_global_radRiccati_solution hα₀ hα₁ (hRpos x₀) hS hx₀_pos⟩

/-- Specialization of `no_global_radRiccati_of_periodic_nonconst_init` to initial rescaled Riemann
invariant profiles `x ↦ radRescaledR c 1 (r₀ x)` from differentiable non-constant `2π`-periodic
`r₀ : ℝ → ℝ`. -/
theorem no_global_radRiccati_of_periodic_nonconst_riemannInit {α c S : ℝ} {r₀ : ℝ → ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hS : 0 < S) (hper : Function.Periodic r₀ (2 * Real.pi))
    (hdiff : Differentiable ℝ r₀) (hnonconst : ∃ x y : ℝ, r₀ x ≠ r₀ y) :
    let R₀ : ℝ → ℝ := fun x ↦ radRescaledR c 1 (r₀ x)
    ∃ x₀ ∈ Set.Icc 0 (2 * Real.pi), 0 < deriv R₀ x₀ ∧
      1 < radBlowUpTime α (R₀ x₀) S (deriv R₀ x₀) ∧
      ¬ ∃ W : ℝ → ℝ, W 1 = deriv R₀ x₀ ∧
        ∀ t ≥ 1, HasDerivAt W (radRiccatiRhs α (R₀ x₀) S t (W t)) t := by
  intro R₀
  have hR_eq : R₀ = fun x ↦ Real.exp (r₀ x) := by funext x; simp [R₀, radRescaledR]
  have hperR : Function.Periodic R₀ (2 * Real.pi) := fun x ↦ by simp [R₀, radRescaledR, hper x]
  have hnonconstR : ∃ x y : ℝ, R₀ x ≠ R₀ y :=
    let ⟨x, y, hxy⟩ := hnonconst; ⟨x, y, hR_eq ▸ fun heq ↦ hxy (Real.exp_injective heq)⟩
  exact no_global_radRiccati_of_periodic_nonconst_init hα₀ hα₁ hS hperR
    (hR_eq ▸ Real.differentiable_exp.comp hdiff) (fun _ ↦ radRescaledR_pos zero_lt_one) hnonconstR

end Papers.arxiv_2405_03431

end
