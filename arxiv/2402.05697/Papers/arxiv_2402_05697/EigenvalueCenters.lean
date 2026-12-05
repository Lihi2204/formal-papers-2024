module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.AsymptoticFormulas
public import Papers.arxiv_2402_05697.ComplexContourTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Asymptotic Eigenvalue Centers and Normalized Characteristic Function Bounds

This module defines the asymptotic two-branch eigenvalue centers `asympRhoBranch1`,
`asympRhoBranch2`, the canonical simple-zero eigenvalue sequences `rhoBranch1`, `rhoBranch2`,
`lambdaBranch1`, `lambdaBranch2`, and establishes the algebraic factorizations and normalized
characteristic-function perturbation bounds used for Eq. (2.6) and large-zero exhaustion,
following V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential
Operators on a Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

## Main declarations

* `branchBallRadius`: disjoint ball radius `π / (8 ‖a‖ l)` separating consecutive asymptotic
  eigenvalue centers along each branch.
* `JumpSturmLiouville.asympRhoBranch1`, `JumpSturmLiouville.asympRhoBranch2`: explicit asymptotic
  root centers `c_{k1} = -(k π)/(a₁ l₁) + C₁` and `c_{k2} = (k π)/(a₂ l₂) + C₂`, together with
  their polar representations `((k π)/(r_j l_j)) exp(i θ_{3-j}) + C_j`.
* `JumpSturmLiouville.rhoBranch1`, `JumpSturmLiouville.rhoBranch2`,
  `JumpSturmLiouville.lambdaBranch1`, `JumpSturmLiouville.lambdaBranch2`: canonical spectral
  parameter and eigenvalue branches.
* `im_neg_a2_div_a1_pos`, `im_a1_div_a2_pos`: imaginary-part positivity of `(-a₂ / a₁)` and
  `(a₁ / a₂)` under `IsRegularJumpSL L`.
* `charDeltaLead_factor_branch1`, `charDeltaLead_factor_branch2`: exact algebraic
  factorizations of `charDeltaLead L z` along Branch 1 and Branch 2.
* `norm_exp_sub_const_mul_exp_ge_aux`, `normalized_charDelta_perturbation_bound`: normalized
  characteristic-function perturbation estimates.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 206–215 (Eq. (2.6)).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Asymptotic Eigenvalue Centers and Canonical Branches -/

/-- Uniform disjoint ball radius `π / (8 ‖a‖ l)` around each asymptotic eigenvalue center
(one eighth of the consecutive center spacing `π / (‖a‖ l)`). -/
@[expose]
def branchBallRadius (a : ℂ) (l : ℝ) : ℝ :=
  Real.pi / (8 * ‖a‖ * l)

theorem branchBallRadius_def (a : ℂ) (l : ℝ) :
    branchBallRadius a l = Real.pi / (8 * ‖a‖ * l) := rfl

theorem branchBallRadius_pos {a : ℂ} {l : ℝ} (ha : a ≠ 0) (hl : 0 < l) :
    0 < branchBallRadius a l := by
  rw [branchBallRadius_def]
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  positivity

theorem branchBallRadius_le_half_period {a : ℂ} {l : ℝ} (ha : a ≠ 0) (hl : 0 < l) :
    branchBallRadius a l ≤ Real.pi / (2 * ‖-2 * Complex.I * a * (l : ℂ)‖) := by
  rw [branchBallRadius_def]
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnorm : ‖-2 * Complex.I * a * (l : ℂ)‖ = 2 * ‖a‖ * l := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hl.le]
  rw [hnorm]
  have hden : 0 < 4 * ‖a‖ * l := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

namespace JumpSturmLiouville

/-- First-branch asymptotic root center `c_{k1} = -(k π)/(a₁ l₁) + C₁` in Eq. `(2.6)`. -/
@[expose]
def asympRhoBranch1 (L : JumpSturmLiouville) (k : ℕ) : ℂ :=
  -((k : ℂ) * Real.pi / (L.a₁ * L.l₁)) + shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁

theorem asympRhoBranch1_def (L : JumpSturmLiouville) (k : ℕ) :
    L.asympRhoBranch1 k =
      -((k : ℂ) * Real.pi / (L.a₁ * L.l₁)) + shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁ := rfl

/-- Second-branch asymptotic root center `c_{k2} = (k π)/(a₂ l₂) + C₂` in Eq. `(2.6)`. -/
@[expose]
def asympRhoBranch2 (L : JumpSturmLiouville) (k : ℕ) : ℂ :=
  (k : ℂ) * Real.pi / (L.a₂ * L.l₂) + shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂

theorem asympRhoBranch2_def (L : JumpSturmLiouville) (k : ℕ) :
    L.asympRhoBranch2 k =
      (k : ℂ) * Real.pi / (L.a₂ * L.l₂) + shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ := rfl

/-- Polar representation of `L.asympRhoBranch1 k` matching Eq. `(2.6)` with `θ₂ = π - φ₁`. -/
theorem asympRhoBranch1_eq_polar (L : JumpSturmLiouville) {r₁ φ₁ φ₂ : ℝ} (hr₁ : 0 < r₁)
    (ha₁ : L.a₁ = (r₁ : ℂ) * Complex.exp (Complex.I * φ₁)) (k : ℕ) :
    L.asympRhoBranch1 k =
      ((k : ℂ) * Real.pi / ((r₁ : ℂ) * L.l₁)) *
        Complex.exp (Complex.I * (sectorTheta φ₁ φ₂ 1 : ℂ)) +
      shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁ := by
  rw [asympRhoBranch1_def, sectorTheta_one, Complex.ofReal_sub, mul_sub, Complex.exp_sub,
    mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, ha₁]
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
  have hexp_ne : Complex.exp (Complex.I * (φ₁ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hr₁_ne, hl₁_ne, hexp_ne]

/-- Polar representation of `L.asympRhoBranch2 k` matching Eq. `(2.6)` with `θ₁ = -φ₂`. -/
theorem asympRhoBranch2_eq_polar (L : JumpSturmLiouville) {r₂ φ₁ φ₂ : ℝ} (hr₂ : 0 < r₂)
    (ha₂ : L.a₂ = (r₂ : ℂ) * Complex.exp (Complex.I * φ₂)) (k : ℕ) :
    L.asympRhoBranch2 k =
      ((k : ℂ) * Real.pi / ((r₂ : ℂ) * L.l₂)) *
        Complex.exp (Complex.I * (sectorTheta φ₁ φ₂ 0 : ℂ)) +
      shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ := by
  rw [asympRhoBranch2_def, sectorTheta_zero, Complex.ofReal_neg, mul_neg, Complex.exp_neg, ha₂]
  have hr₂_ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
  have hexp_ne : Complex.exp (Complex.I * (φ₂ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hr₂_ne, hl₂_ne, hexp_ne]

/-- Exact exponential root identity `exp(-2 i a₁ l₁ c_{k1}) = -ω₋ / ω₊`. -/
theorem exp_neg_two_I_mul_asympRhoBranch1 (L : JumpSturmLiouville) [IsRegularJumpSL L] (k : ℕ) :
    Complex.exp (-2 * Complex.I * L.a₁ * (L.l₁ : ℂ) * L.asympRhoBranch1 k) =
      -L.omegaMinusL / L.omegaPlusL := by
  have hl₁_ne : (L.l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₁_pos.ne'
  have harg : -2 * Complex.I * L.a₁ * (L.l₁ : ℂ) * L.asympRhoBranch1 k =
      (k : ℂ) * (2 * Real.pi * Complex.I) +
        -(2 * Complex.I * shiftConstC1 L.a₁ L.a₂ L.d₁ L.l₁ * L.a₁ * (L.l₁ : ℂ)) := by
    rw [asympRhoBranch1_def]
    field_simp [L.ha₁_ne, hl₁_ne]
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_neg,
    exp_two_I_mul_shiftConstC1 L.ha₁_ne L.hl₁_pos.ne' IsRegularJumpSL.omegaPlus_ne
      IsRegularJumpSL.omegaMinus_ne]
  rw [inv_div, div_neg, neg_div]
  rfl

/-- Exact exponential root identity `exp(-2 i a₂ l₂ c_{k2}) = ω₋ / ω₊`. -/
theorem exp_neg_two_I_mul_asympRhoBranch2 (L : JumpSturmLiouville) [IsRegularJumpSL L] (k : ℕ) :
    Complex.exp (-2 * Complex.I * L.a₂ * (L.l₂ : ℂ) * L.asympRhoBranch2 k) =
      L.omegaMinusL / L.omegaPlusL := by
  have hl₂_ne : (L.l₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.hl₂_pos.ne'
  have harg : -2 * Complex.I * L.a₂ * (L.l₂ : ℂ) * L.asympRhoBranch2 k =
      ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
        -(2 * Complex.I * shiftConstC2 L.a₁ L.a₂ L.d₁ L.l₂ * L.a₂ * (L.l₂ : ℂ)) := by
    rw [asympRhoBranch2_def]
    push_cast
    field_simp [L.ha₂_ne, hl₂_ne]
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_neg,
    exp_two_I_mul_shiftConstC2 L.ha₂_ne L.hl₂_pos.ne' IsRegularJumpSL.omegaPlus_ne
      IsRegularJumpSL.omegaMinus_ne]
  rw [inv_div]
  rfl

/-- Canonical first-branch spectral parameter `ρ_{k1}`: the unique zero of `Δ(z²) = 0` inside
`Metric.ball (L.asympRhoBranch1 k) (branchBallRadius L.a₁ L.l₁)` when unique, and
`L.asympRhoBranch1 k` otherwise. -/
def rhoBranch1 (L : JumpSturmLiouville) (k : ℕ) : ℂ := by
  classical
  exact if h : ∃! z : ℂ, z ∈ Metric.ball (L.asympRhoBranch1 k) (branchBallRadius L.a₁ L.l₁) ∧
      L.charDelta (z ^ 2) = 0 then
    h.choose
  else
    L.asympRhoBranch1 k

/-- Canonical second-branch spectral parameter `ρ_{k2}`: the unique zero of `Δ(z²) = 0` inside
`Metric.ball (L.asympRhoBranch2 k) (branchBallRadius L.a₂ L.l₂)` when unique, and
`L.asympRhoBranch2 k` otherwise. -/
def rhoBranch2 (L : JumpSturmLiouville) (k : ℕ) : ℂ := by
  classical
  exact if h : ∃! z : ℂ, z ∈ Metric.ball (L.asympRhoBranch2 k) (branchBallRadius L.a₂ L.l₂) ∧
      L.charDelta (z ^ 2) = 0 then
    h.choose
  else
    L.asympRhoBranch2 k

/-- Specification lemma for `rhoBranch1` when a unique zero exists in the branch ball. -/
theorem rhoBranch1_eq_of_existsUnique (L : JumpSturmLiouville) (k : ℕ)
    (h : ∃! z : ℂ, z ∈ Metric.ball (L.asympRhoBranch1 k) (branchBallRadius L.a₁ L.l₁) ∧
      L.charDelta (z ^ 2) = 0)
    {w : ℂ} (hw_ball : w ∈ Metric.ball (L.asympRhoBranch1 k) (branchBallRadius L.a₁ L.l₁))
    (hΔw : L.charDelta (w ^ 2) = 0) :
    L.rhoBranch1 k = w := by
  have hdef : L.rhoBranch1 k = h.choose := by
    rw [rhoBranch1]
    exact dite_eq_left h
  rw [hdef]
  exact h.unique h.choose_spec.1 ⟨hw_ball, hΔw⟩

/-- Specification lemma for `rhoBranch2` when a unique zero exists in the branch ball. -/
theorem rhoBranch2_eq_of_existsUnique (L : JumpSturmLiouville) (k : ℕ)
    (h : ∃! z : ℂ, z ∈ Metric.ball (L.asympRhoBranch2 k) (branchBallRadius L.a₂ L.l₂) ∧
      L.charDelta (z ^ 2) = 0)
    {w : ℂ} (hw_ball : w ∈ Metric.ball (L.asympRhoBranch2 k) (branchBallRadius L.a₂ L.l₂))
    (hΔw : L.charDelta (w ^ 2) = 0) :
    L.rhoBranch2 k = w := by
  have hdef : L.rhoBranch2 k = h.choose := by
    rw [rhoBranch2]
    exact dite_eq_left h
  rw [hdef]
  exact h.unique h.choose_spec.1 ⟨hw_ball, hΔw⟩

/-- Canonical first-branch eigenvalue `λ_{k1} = ρ_{k1}²`. -/
@[expose]
def lambdaBranch1 (L : JumpSturmLiouville) (k : ℕ) : ℂ :=
  (L.rhoBranch1 k) ^ 2

theorem lambdaBranch1_def (L : JumpSturmLiouville) (k : ℕ) :
    L.lambdaBranch1 k = (L.rhoBranch1 k) ^ 2 := rfl

/-- Canonical second-branch eigenvalue `λ_{k2} = ρ_{k2}²`. -/
@[expose]
def lambdaBranch2 (L : JumpSturmLiouville) (k : ℕ) : ℂ :=
  (L.rhoBranch2 k) ^ 2

theorem lambdaBranch2_def (L : JumpSturmLiouville) (k : ℕ) :
    L.lambdaBranch2 k = (L.rhoBranch2 k) ^ 2 := rfl

end JumpSturmLiouville

/-! ### Part 2: Algebraic Factorizations and Perturbation Bounds -/

/-- Quantitative lower bound for `‖exp(-i ρ a u) - A exp(i ρ a u)‖` away from the line
`Im(ρ a) = 0`. -/
theorem norm_exp_sub_const_mul_exp_ge_aux {A : ℂ} (hA : A ≠ 0) (a ρ : ℂ) (u : ℝ)
    {M : ℝ} (hM : Real.exp (2 * M) ≥ 2 * (1 + ‖A‖) / min 1 ‖A‖)
    (hAu : M ≤ |(ρ * a).im| * u) :
    (min 1 ‖A‖ / 2) * ‖expGrowthE a ρ u‖ ≤
      ‖Complex.exp (-Complex.I * ρ * a * u) - A * Complex.exp (Complex.I * ρ * a * u)‖ := by
  have hmin_pos : 0 < min 1 ‖A‖ := lt_min zero_lt_one (norm_pos_iff.mpr hA)
  have hE_eq : ‖expGrowthE a ρ u‖ = Real.exp (|(ρ * a).im| * u) := norm_expGrowthE a ρ u
  have hEp : ‖Complex.exp (Complex.I * ρ * a * (u : ℂ))‖ = Real.exp (-(ρ * a).im * u) := by
    rw [Complex.norm_exp]; congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hEn : ‖Complex.exp (-Complex.I * ρ * a * (u : ℂ))‖ = Real.exp ((ρ * a).im * u) := by
    rw [Complex.norm_exp]; congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hinv_le : Real.exp (-|(ρ * a).im| * u) ≤
      (min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (|(ρ * a).im| * u) := by
    have hexp2 : 2 * (1 + ‖A‖) / min 1 ‖A‖ ≤ Real.exp (2 * (|(ρ * a).im| * u)) :=
      hM.trans (Real.exp_le_exp.mpr (by linarith))
    rw [div_le_iff₀ hmin_pos] at hexp2
    have hid : Real.exp (2 * (|(ρ * a).im| * u)) =
        Real.exp (|(ρ * a).im| * u) * Real.exp (|(ρ * a).im| * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have hneg : Real.exp (-|(ρ * a).im| * u) = (Real.exp (|(ρ * a).im| * u))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hpos : 0 < Real.exp (|(ρ * a).im| * u) := Real.exp_pos _
    have hdiv : 1 ≤ (min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (2 * (|(ρ * a).im| * u)) := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
    rw [hneg]
    calc
      (Real.exp (|(ρ * a).im| * u))⁻¹
          = 1 * (Real.exp (|(ρ * a).im| * u))⁻¹ := (one_mul _).symm
      _ ≤ ((min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (2 * (|(ρ * a).im| * u))) *
            (Real.exp (|(ρ * a).im| * u))⁻¹ := by gcongr
      _ = (min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (|(ρ * a).im| * u) := by
            rw [hid, mul_assoc, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  rcases le_or_gt 0 (ρ * a).im with him | him
  · have habs : |(ρ * a).im| = (ρ * a).im := abs_of_nonneg him
    have hEn_eq : ‖Complex.exp (-Complex.I * ρ * a * (u : ℂ))‖ =
        Real.exp (|(ρ * a).im| * u) := by rw [hEn, habs]
    rw [hE_eq, ← hEn_eq]
    have hrev := norm_sub_norm_le (Complex.exp (-Complex.I * ρ * a * u))
      (A * Complex.exp (Complex.I * ρ * a * u))
    have hA_term : ‖A * Complex.exp (Complex.I * ρ * a * u)‖ ≤
        (1 / 2) * ‖Complex.exp (-Complex.I * ρ * a * u)‖ := by
      rw [norm_mul, hEp, show -(ρ * a).im * u = -|(ρ * a).im| * u by rw [habs], hEn_eq]
      calc
        ‖A‖ * Real.exp (-|(ρ * a).im| * u)
            ≤ ‖A‖ * ((min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (|(ρ * a).im| * u)) :=
              mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
        _ ≤ (1 + ‖A‖) * ((1 / (2 * (1 + ‖A‖))) * Real.exp (|(ρ * a).im| * u)) := by
          gcongr
          · linarith [norm_nonneg A]
          · exact min_le_left _ _
        _ = (1 / 2) * Real.exp (|(ρ * a).im| * u) := by
          field_simp [(by positivity : (1 + ‖A‖) ≠ 0)]
    calc
      (min 1 ‖A‖ / 2) * ‖Complex.exp (-Complex.I * ρ * a * u)‖
          ≤ (1 / 2) * ‖Complex.exp (-Complex.I * ρ * a * u)‖ := by
        gcongr; exact min_le_left _ _
      _ ≤ ‖Complex.exp (-Complex.I * ρ * a * u)‖ - ‖A * Complex.exp (Complex.I * ρ * a * u)‖ := by
        linarith
      _ ≤ _ := hrev
  · have habs : |(ρ * a).im| = -(ρ * a).im := abs_of_neg him
    have hEp_eq : ‖Complex.exp (Complex.I * ρ * a * (u : ℂ))‖ =
        Real.exp (|(ρ * a).im| * u) := by rw [hEp, habs]
    rw [hE_eq, ← hEp_eq]
    have hrev : ‖A * Complex.exp (Complex.I * ρ * a * u)‖ -
        ‖Complex.exp (-Complex.I * ρ * a * u)‖ ≤
        ‖Complex.exp (-Complex.I * ρ * a * u) - A * Complex.exp (Complex.I * ρ * a * u)‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hn_term : ‖Complex.exp (-Complex.I * ρ * a * u)‖ ≤
        (‖A‖ / 2) * ‖Complex.exp (Complex.I * ρ * a * u)‖ := by
      rw [hEn, show (ρ * a).im * u = -|(ρ * a).im| * u by rw [habs]; ring, hEp_eq]
      have hcoef : min 1 ‖A‖ / (2 * (1 + ‖A‖)) ≤ ‖A‖ / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        calc
          min 1 ‖A‖ * 2 ≤ ‖A‖ * 2 := mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le_two
          _ ≤ ‖A‖ * (2 * (1 + ‖A‖)) := by nlinarith [norm_nonneg A]
      calc
        Real.exp (-|(ρ * a).im| * u)
            ≤ (min 1 ‖A‖ / (2 * (1 + ‖A‖))) * Real.exp (|(ρ * a).im| * u) := hinv_le
        _ ≤ (‖A‖ / 2) * Real.exp (|(ρ * a).im| * u) := by gcongr
    rw [norm_mul] at hrev
    calc
      (min 1 ‖A‖ / 2) * ‖Complex.exp (Complex.I * ρ * a * u)‖
          ≤ (‖A‖ / 2) * ‖Complex.exp (Complex.I * ρ * a * u)‖ := by
        gcongr; exact min_le_right _ _
      _ ≤ ‖A‖ * ‖Complex.exp (Complex.I * ρ * a * u)‖ -
            ‖Complex.exp (-Complex.I * ρ * a * u)‖ := by linarith
      _ ≤ _ := hrev

/-- Pointwise perturbation estimate on the normalized characteristic function
`L.charDelta (z^2) / denom` whenever `(z * a_dom).im` is linearly positive and
`|(z * a_sub).im| * l_sub` is bounded by `M_sub`. -/
theorem normalized_charDelta_perturbation_bound (L : JumpSturmLiouville)
    {a_dom a_sub ω_lead A : ℂ} {l_dom l_sub c_dom M_sub C_as : ℝ}
    (hl_dom : 0 < l_dom) (hl_sub : 0 < l_sub) (hω : ω_lead ≠ 0)
    (hc_dom : 0 < c_dom) (_hM_sub : 0 ≤ M_sub) (hC_as : 0 ≤ C_as)
    (hLead : ∀ z : ℂ, charDeltaLead L z =
      (-Complex.I * z / 4) * ω_lead *
        Complex.exp (-Complex.I * z * a_dom * l_dom) *
        Complex.exp (Complex.I * z * a_sub * l_sub) *
        ((Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A) +
         (Complex.exp (Complex.I * z * a_dom * l_dom) /
          Complex.exp (-Complex.I * z * a_dom * l_dom)) *
           (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1)))
    (hExpNorm : ∀ z : ℂ, ‖expGrowthE L.a₁ z L.l₁‖ * ‖expGrowthE L.a₂ z L.l₂‖ =
      ‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖)
    {z : ℂ} (hz_pos : 0 < ‖z‖)
    (hΔ_z : ‖L.charDelta (z ^ 2) - charDeltaLead L z‖ ≤
      (C_as / ‖z‖) * (‖z‖ * ‖expGrowthE L.a₁ z L.l₁‖ * ‖expGrowthE L.a₂ z L.l₂‖))
    (hz_dom : c_dom * ‖z‖ ≤ (z * a_dom).im)
    (hz_sub : |(z * a_sub).im| * l_sub ≤ M_sub) :
    let denom : ℂ := (-Complex.I * z / 4) * ω_lead *
      Complex.exp (-Complex.I * z * a_dom * l_dom) *
      Complex.exp (Complex.I * z * a_sub * l_sub)
    let M_exp : ℝ := Real.exp M_sub
    denom ≠ 0 ∧
      ‖L.charDelta (z ^ 2) / denom - (Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A)‖ ≤
        (((2 * c_dom * l_dom)⁻¹ * (‖A‖ * M_exp ^ 2 + 1)) +
          4 * C_as * M_exp ^ 2 / ‖ω_lead‖) / ‖z‖ := by
  intro denom M_exp
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hω_pos : 0 < ‖ω_lead‖ := norm_pos_iff.mpr hω
  have hM_exp_pos : 0 < M_exp := Real.exp_pos M_sub
  have hdenom_ne : denom ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero
      (neg_ne_zero.mpr Complex.I_ne_zero) hz_ne) (by norm_num)) hω)
      (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)
  refine ⟨hdenom_ne, ?_⟩
  have hratio : ‖Complex.exp (Complex.I * z * a_dom * l_dom) /
      Complex.exp (-Complex.I * z * a_dom * l_dom)‖ ≤ (2 * c_dom * l_dom * ‖z‖)⁻¹ := by
    have heq : Complex.exp (Complex.I * z * a_dom * l_dom) /
        Complex.exp (-Complex.I * z * a_dom * l_dom) =
        Complex.exp (2 * Complex.I * z * a_dom * l_dom) := by
      rw [← Complex.exp_sub]; congr 1; ring
    have hre : (2 * Complex.I * z * a_dom * (l_dom : ℂ)).re = -(2 * (z * a_dom).im * l_dom) := by
      simp [Complex.mul_re]; ring
    rw [heq, Complex.norm_exp, hre, Real.exp_neg]
    have h1 : 2 * c_dom * l_dom * ‖z‖ ≤ 2 * (z * a_dom).im * l_dom := by nlinarith
    have h2 : 2 * (z * a_dom).im * l_dom ≤ Real.exp (2 * (z * a_dom).im * l_dom) := by
      linarith [Real.add_one_le_exp (2 * (z * a_dom).im * l_dom)]
    exact inv_anti₀ (by positivity) (h1.trans h2)
  have hEdom_eq : ‖Complex.exp (-Complex.I * z * a_dom * l_dom)‖ =
      ‖expGrowthE a_dom z l_dom‖ := by
    have him_pos : 0 < (z * a_dom).im := lt_of_lt_of_le (by positivity) hz_dom
    rw [norm_expGrowthE, Complex.norm_exp]
    have hre : (-Complex.I * z * a_dom * (l_dom : ℂ)).re = (z * a_dom).im * l_dom := by
      simp [Complex.mul_re]; ring
    rw [hre, abs_of_pos him_pos]
  have hEsub_le : ‖expGrowthE a_sub z l_sub‖ ≤ M_exp := by
    rw [norm_expGrowthE]; exact Real.exp_le_exp.mpr hz_sub
  obtain ⟨_, hn_sub⟩ := norm_cexp_I_mul_le_norm_expGrowthE a_sub z hl_sub.le
  have hEnsub_le : ‖Complex.exp (-Complex.I * z * a_sub * l_sub)‖ ≤ M_exp := hn_sub.trans hEsub_le
  have hE2n_le : ‖Complex.exp (-2 * Complex.I * a_sub * l_sub * z)‖ ≤ M_exp ^ 2 := by
    have heq : Complex.exp (-2 * Complex.I * a_sub * l_sub * z) =
        Complex.exp (-Complex.I * z * a_sub * l_sub) *
          Complex.exp (-Complex.I * z * a_sub * l_sub) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [heq, norm_mul, sq]
    exact mul_le_mul hEnsub_le hEnsub_le (norm_nonneg _) hM_exp_pos.le
  have hEpsub_ge : M_exp⁻¹ ≤ ‖Complex.exp (Complex.I * z * a_sub * l_sub)‖ := by
    have hid : Complex.exp (Complex.I * z * a_sub * l_sub) =
        (Complex.exp (-Complex.I * z * a_sub * l_sub))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hid, norm_inv]
    exact inv_anti₀ (norm_pos_iff.mpr (Complex.exp_ne_zero _)) hEnsub_le
  have hid : L.charDelta (z ^ 2) / denom - (Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - A) =
      (Complex.exp (Complex.I * z * a_dom * l_dom) /
        Complex.exp (-Complex.I * z * a_dom * l_dom)) *
        (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1) +
      (L.charDelta (z ^ 2) - charDeltaLead L z) / denom := by
    dsimp only [denom] at hdenom_ne ⊢
    rw [hLead z]
    field_simp [hdenom_ne]
    ring
  have ht1 : ‖(Complex.exp (Complex.I * z * a_dom * l_dom) /
        Complex.exp (-Complex.I * z * a_dom * l_dom)) *
        (A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1)‖ ≤
      ((2 * c_dom * l_dom)⁻¹ * (‖A‖ * M_exp ^ 2 + 1)) / ‖z‖ := by
    have hbr : ‖A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1‖ ≤
        ‖A‖ * M_exp ^ 2 + 1 := by
      calc
        ‖A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z) - 1‖
            ≤ ‖A * Complex.exp (-2 * Complex.I * a_sub * l_sub * z)‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
        _ = ‖A‖ * ‖Complex.exp (-2 * Complex.I * a_sub * l_sub * z)‖ + 1 := by
          rw [norm_mul, norm_one]
        _ ≤ ‖A‖ * M_exp ^ 2 + 1 := by gcongr
    rw [norm_mul]
    calc
      _ ≤ (2 * c_dom * l_dom * ‖z‖)⁻¹ * (‖A‖ * M_exp ^ 2 + 1) :=
        mul_le_mul hratio hbr (norm_nonneg _) (by positivity)
      _ = ((2 * c_dom * l_dom)⁻¹ * (‖A‖ * M_exp ^ 2 + 1)) / ‖z‖ := by ring
  have ht2 : ‖(L.charDelta (z ^ 2) - charDeltaLead L z) / denom‖ ≤
      (4 * C_as * M_exp ^ 2 / ‖ω_lead‖) / ‖z‖ := by
    have hnum_z : ‖L.charDelta (z ^ 2) - charDeltaLead L z‖ ≤
        C_as * ‖expGrowthE a_dom z l_dom‖ * M_exp := by
      have h1 : (C_as / ‖z‖) * (‖z‖ * ‖expGrowthE L.a₁ z L.l₁‖ * ‖expGrowthE L.a₂ z L.l₂‖) =
          C_as * ‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖ := by
        rw [mul_assoc (‖z‖), hExpNorm z]; field_simp [hz_pos.ne']
      calc
        ‖L.charDelta (z ^ 2) - charDeltaLead L z‖
            ≤ C_as * ‖expGrowthE a_dom z l_dom‖ * ‖expGrowthE a_sub z l_sub‖ := h1 ▸ hΔ_z
        _ ≤ C_as * ‖expGrowthE a_dom z l_dom‖ * M_exp := by gcongr
    have hpre : ‖-Complex.I * z / 4‖ = ‖z‖ / 4 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_ofNat]
    have hden_ge : (‖z‖ / 4) * ‖ω_lead‖ * ‖expGrowthE a_dom z l_dom‖ * M_exp⁻¹ ≤ ‖denom‖ := by
      dsimp only [denom]
      rw [norm_mul, norm_mul, norm_mul, hpre, hEdom_eq]
      exact mul_le_mul_of_nonneg_left hEpsub_ge (by positivity)
    have hden_pos : 0 < (‖z‖ / 4) * ‖ω_lead‖ * ‖expGrowthE a_dom z l_dom‖ * M_exp⁻¹ :=
      mul_pos (mul_pos (mul_pos (by positivity) hω_pos)
        (norm_pos_iff.mpr (expGrowthE_ne_zero _ _ _))) (by positivity)
    rw [norm_div]
    calc
      ‖L.charDelta (z ^ 2) - charDeltaLead L z‖ / ‖denom‖
          ≤ (C_as * ‖expGrowthE a_dom z l_dom‖ * M_exp) /
              ((‖z‖ / 4) * ‖ω_lead‖ * ‖expGrowthE a_dom z l_dom‖ * M_exp⁻¹) :=
        div_le_div₀ (by positivity) hnum_z hden_pos hden_ge
      _ = (4 * C_as * M_exp ^ 2 / ‖ω_lead‖) / ‖z‖ := by
        have hEd_ne : ‖expGrowthE a_dom z l_dom‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (expGrowthE_ne_zero _ _ _)
        field_simp [hz_pos.ne', hω_pos.ne', hEd_ne, hM_exp_pos.ne']
  rw [hid]
  calc
    ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ ((2 * c_dom * l_dom)⁻¹ * (‖A‖ * M_exp ^ 2 + 1)) / ‖z‖ +
          (4 * C_as * M_exp ^ 2 / ‖ω_lead‖) / ‖z‖ := add_le_add ht1 ht2
    _ = _ := by ring

/-- Algebraic factorization of `charDeltaLead L z` along Branch 1. -/
theorem charDeltaLead_factor_branch1 (L : JumpSturmLiouville) [IsRegularJumpSL L] (z : ℂ) :
    charDeltaLead L z =
      (-Complex.I * z / 4) * (-L.omegaPlusL) *
        Complex.exp (-Complex.I * z * L.a₂ * L.l₂) *
        Complex.exp (Complex.I * z * L.a₁ * L.l₁) *
        ((Complex.exp (-2 * Complex.I * L.a₁ * L.l₁ * z) - (-L.omegaMinusL / L.omegaPlusL)) +
         (Complex.exp (Complex.I * z * L.a₂ * L.l₂) /
          Complex.exp (-Complex.I * z * L.a₂ * L.l₂)) *
           ((-L.omegaMinusL / L.omegaPlusL) *
             Complex.exp (-2 * Complex.I * L.a₁ * L.l₁ * z) - 1)) := by
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  rw [charDeltaLead_def]
  have hE1 : Complex.exp (-2 * Complex.I * L.a₁ * (L.l₁ : ℂ) * z) =
      Complex.exp (-Complex.I * z * L.a₁ * (L.l₁ : ℂ)) /
        Complex.exp (Complex.I * z * L.a₁ * (L.l₁ : ℂ)) := by
    rw [← Complex.exp_sub]; congr 1; ring
  rw [hE1]
  field_simp [hwp, Complex.exp_ne_zero]
  ring

/-- Algebraic factorization of `charDeltaLead L z` along Branch 2. -/
theorem charDeltaLead_factor_branch2 (L : JumpSturmLiouville) [IsRegularJumpSL L] (z : ℂ) :
    charDeltaLead L z =
      (-Complex.I * z / 4) * (-L.omegaPlusL) *
        Complex.exp (-Complex.I * z * L.a₁ * L.l₁) *
        Complex.exp (Complex.I * z * L.a₂ * L.l₂) *
        ((Complex.exp (-2 * Complex.I * L.a₂ * L.l₂ * z) - (L.omegaMinusL / L.omegaPlusL)) +
         (Complex.exp (Complex.I * z * L.a₁ * L.l₁) /
          Complex.exp (-Complex.I * z * L.a₁ * L.l₁)) *
           ((L.omegaMinusL / L.omegaPlusL) *
             Complex.exp (-2 * Complex.I * L.a₂ * L.l₂ * z) - 1)) := by
  have hwp : L.omegaPlusL ≠ 0 := IsRegularJumpSL.omegaPlus_ne
  rw [charDeltaLead_def]
  have hE2 : Complex.exp (-2 * Complex.I * L.a₂ * (L.l₂ : ℂ) * z) =
      Complex.exp (-Complex.I * z * L.a₂ * (L.l₂ : ℂ)) /
        Complex.exp (Complex.I * z * L.a₂ * (L.l₂ : ℂ)) := by
    rw [← Complex.exp_sub]; congr 1; ring
  rw [hE2]
  field_simp [hwp, Complex.exp_ne_zero]
  ring

/-- Positivity of `(-a₂ / a₁).im` for regular operators `L`. -/
theorem im_neg_a2_div_a1_pos (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    0 < (-L.a₂ / L.a₁).im := by
  obtain ⟨r₁, r₂, φ₁, φ₂, hr₁, hr₂, hφ₂, hφ₁₂, hφ₁, ha₁, ha₂⟩ :=
    IsRegularJumpSL.exists_polar (L := L)
  have hq : -L.a₂ / L.a₁ =
      (((r₂ / r₁ : ℝ) : ℂ)) * Complex.exp (Complex.I * ((Real.pi - (φ₁ - φ₂) : ℝ) : ℂ)) := by
    rw [ha₁, ha₂]
    have h1 : Complex.exp (Complex.I * ((Real.pi - (φ₁ - φ₂) : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (φ₂ : ℂ)) / Complex.exp (Complex.I * (φ₁ : ℂ)) := by
      push_cast
      rw [show Complex.I * ((Real.pi : ℂ) - ((φ₁ : ℂ) - (φ₂ : ℂ))) =
        (Real.pi : ℂ) * Complex.I + (Complex.I * (φ₂ : ℂ) - Complex.I * (φ₁ : ℂ)) by ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_sub]
      ring
    rw [h1]
    have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have hexp_ne : Complex.exp (Complex.I * (φ₁ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    push_cast
    field_simp [hr₁_ne, hexp_ne]
  rw [hq, mul_comm Complex.I, Complex.exp_mul_I]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, zero_mul, zero_add, mul_one, Real.sin_pi_sub]
  have hsin : 0 < Real.sin (φ₁ - φ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφ₁₂) (by linarith)
  positivity

/-- Positivity of `(a₁ / a₂).im` for regular operators `L`. -/
theorem im_a1_div_a2_pos (L : JumpSturmLiouville) [IsRegularJumpSL L] :
    0 < (L.a₁ / L.a₂).im := by
  obtain ⟨r₁, r₂, φ₁, φ₂, hr₁, hr₂, hφ₂, hφ₁₂, hφ₁, ha₁, ha₂⟩ :=
    IsRegularJumpSL.exists_polar (L := L)
  have hq : L.a₁ / L.a₂ =
      (((r₁ / r₂ : ℝ) : ℂ)) * Complex.exp (Complex.I * ((φ₁ - φ₂ : ℝ) : ℂ)) := by
    rw [ha₁, ha₂, mul_div_mul_comm, ← Complex.exp_sub]
    push_cast; ring_nf
  rw [hq, mul_comm Complex.I, Complex.exp_mul_I]
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, zero_mul, zero_add, mul_one]
  have hsin : 0 < Real.sin (φ₁ - φ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hφ₁₂) (by linarith)
  positivity

end Papers.arxiv_2402_05697
