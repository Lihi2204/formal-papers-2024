/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2401_14108.ScaledResonance

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Theorem 4 Parameters and First-Order `O(ε)` Solution Branch

This module defines the Theorem 4 algebraic parameters (`thmFourUpsilon`, `thmFourDiscriminant`,
`thmFourCoeffs`, `thmFourFirstOrderRoot`) and proves the $O(|\varepsilon|)$ solution branch
(`theorem_four_first_order_expansion`, `theorem_four_order_eps`) under `\eqref{con1}` for
`arXiv:2401.14108v1`.

## Main declarations

* `thmFourUpsilon`, `thmFourDiscriminant`,
  `thmFourCoeffs`, `thmFourFirstOrderRoot`:
  Theorem 4 parameters and Cramer linear solver root (`\eqref{con1}`, `\eqref{der}`,
  `\eqref{sol1}`).
* `theorem_four_first_order_expansion`,
  `theorem_four_order_eps`: first-order expansion and $O(|\varepsilon|)$
  solution branch of Theorem 4.

## Source correspondence

* `P3.tex` (`arXiv:2401.14108v1`):
  * Theorem 4 (`\label{Th4}`, `\eqref{con1}`, lines 743–770):
    `thmFourDiscriminant`, `theorem_four_order_eps`.
  * Remark after Theorem 4 (`\eqref{der}`–`\eqref{sol1}`, lines 772–790):
    `thmFourFirstOrderRoot`,
    `theorem_four_first_order_expansion`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2401_14108

/-! ### Theorem 4 parameters and first-order expansion (`\eqref{con1}`–`\eqref{sol1}`) -/

section TheoremFourParameters

/-- Cubic bifurcation coefficient $\upsilon = 2(1 - \delta_{2k_0}) / \delta_{2k_0}$. -/
def thmFourUpsilon (la ω p : ℝ) (k₀ : ℤ) : ℝ :=
  2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀)

/-- Definitional equation for `thmFourUpsilon`. -/
theorem thmFourUpsilon_def (la ω p : ℝ) (k₀ : ℤ) : thmFourUpsilon la ω p k₀ =
    2 * (1 - resMultiplier la ω p (2 * k₀)) / resMultiplier la ω p (2 * k₀) := (rfl)

/-- Planar linear-part determinant quantity
$\delta_{2k_0}^2 (4 \mu_0^2 + \gamma^2 \omega^2 k_0^2) - 4(\mu_{2k_0}^2 + \nu_{2k_0}^2)$
for zero-resonant-forcing bifurcation. -/
def thmFourDiscriminant (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) : ℝ :=
  let δ₂ := resMultiplier la ω p (2 * k₀)
  δ₂ ^ 2 * (4 * (muCoeff h 0) ^ 2 + γ ^ 2 * ω ^ 2 * (k₀ : ℝ) ^ 2) -
    4 * ((muCoeff h (2 * k₀)) ^ 2 + (nuCoeff h (2 * k₀)) ^ 2)

/-- Definitional equation for `thmFourDiscriminant`. -/
theorem thmFourDiscriminant_def (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) :
    thmFourDiscriminant γ la ω p k₀ h =
      resMultiplier la ω p (2 * k₀) ^ 2 *
        (4 * (muCoeff h 0) ^ 2 + γ ^ 2 * ω ^ 2 * (k₀ : ℝ) ^ 2) -
      4 * ((muCoeff h (2 * k₀)) ^ 2 + (nuCoeff h (2 * k₀)) ^ 2) := (rfl)

/-- Unnormalized linear matrix entries `(a, b, c, d)` for the zero-resonant-mode bifurcation jet,
with `a = 2(μ_{2k₀}/δ₂ + μ₀)`, `b = 2 ν_{2k₀}/δ₂ + γ ω k₀`, `c = 2 ν_{2k₀}/δ₂ - γ ω k₀`,
`d = 2(-μ_{2k₀}/δ₂ + μ₀)`. -/
def thmFourCoeffs (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) : ℝ × ℝ × ℝ × ℝ :=
  let δ₂ := resMultiplier la ω p (2 * k₀)
  (2 * (muCoeff h (2 * k₀) / δ₂ + muCoeff h 0),
   2 * nuCoeff h (2 * k₀) / δ₂ + γ * ω * (k₀ : ℝ),
   2 * nuCoeff h (2 * k₀) / δ₂ - γ * ω * (k₀ : ℝ),
   2 * (-muCoeff h (2 * k₀) / δ₂ + muCoeff h 0))

/-- Definitional equation for `thmFourCoeffs`. -/
theorem thmFourCoeffs_def (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) :
    thmFourCoeffs γ la ω p k₀ h =
      (2 * (muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0),
       2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + γ * ω * (k₀ : ℝ),
       2 * nuCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) - γ * ω * (k₀ : ℝ),
       2 * (-muCoeff h (2 * k₀) / resMultiplier la ω p (2 * k₀) + muCoeff h 0)) := (rfl)

/-- Leading `O(ε)` resonant-mode coefficient `(x₁, y₁)`, obtained by solving the planar linear
system `a x₁ + b y₁ = 2 R / k₀^2`, `c x₁ + d y₁ = 2 I / k₀^2`. -/
def thmFourFirstOrderRoot (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) : ℝ × ℝ :=
  let abcd := thmFourCoeffs γ la ω p k₀ h
  solvePlanarLinear abcd.1 abcd.2.1 abcd.2.2.1 abcd.2.2.2
    (2 * bifQuadSumRe la ω p k₀ h / (k₀ : ℝ) ^ 2)
    (2 * bifQuadSumIm la ω p k₀ h / (k₀ : ℝ) ^ 2)

/-- Definitional equation for `thmFourFirstOrderRoot`. -/
theorem thmFourFirstOrderRoot_def (γ la ω p : ℝ) (k₀ : ℤ) (h : PeriodicWiener 0) :
    thmFourFirstOrderRoot γ la ω p k₀ h =
      solvePlanarLinear
        (thmFourCoeffs γ la ω p k₀ h).1
        (thmFourCoeffs γ la ω p k₀ h).2.1
        (thmFourCoeffs γ la ω p k₀ h).2.2.1
        (thmFourCoeffs γ la ω p k₀ h).2.2.2
        (2 * bifQuadSumRe la ω p k₀ h / (k₀ : ℝ) ^ 2)
        (2 * bifQuadSumIm la ω p k₀ h / (k₀ : ℝ) ^ 2) := (rfl)

private theorem thmFourCoeffs_det_eq {γ la ω p : ℝ} {k₀ : ℤ} {h : PeriodicWiener 0}
    (hR : IsSimpleResonance la ω p k₀) :
    let abcd := thmFourCoeffs γ la ω p k₀ h
    abcd.1 * abcd.2.2.2 - abcd.2.1 * abcd.2.2.1 =
      thmFourDiscriminant γ la ω p k₀ h / resMultiplier la ω p (2 * k₀) ^ 2 := by
  have hδ₂ : resMultiplier la ω p (2 * k₀) ≠ 0 := hR.resMultiplier_two_mul_ne_zero
  simp only [thmFourCoeffs_def, thmFourDiscriminant_def]
  field_simp [hδ₂]; ring

private theorem thmFourCoeffs_det_ne_zero {γ la ω p : ℝ} {k₀ : ℤ} {h : PeriodicWiener 0}
    (hR : IsSimpleResonance la ω p k₀) (hcon1 : thmFourDiscriminant γ la ω p k₀ h ≠ 0) :
    let abcd := thmFourCoeffs γ la ω p k₀ h
    abcd.1 * abcd.2.2.2 - abcd.2.1 * abcd.2.2.1 ≠ 0 := by
  dsimp only
  rw [thmFourCoeffs_det_eq hR]
  exact div_ne_zero hcon1 (pow_ne_zero 2 hR.resMultiplier_two_mul_ne_zero)

theorem bifurcationJet_eq_zero_mode (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (w : ℝ × ℝ) (ε : ℝ) :
    let abcd := thmFourCoeffs γ la ω p k₀ h
    let υ := thmFourUpsilon la ω p k₀
    bifurcationJet γ la ω p k₀ h (w, ε) =
      (muCoeff h k₀ * ε + abcd.1 * ε * w.1 + abcd.2.1 * ε * w.2 +
        υ * w.1 * (w.1 ^ 2 + w.2 ^ 2) - 2 * bifQuadSumRe la ω p k₀ h / (k₀ : ℝ) ^ 2 * ε ^ 2,
       nuCoeff h k₀ * ε + abcd.2.2.1 * ε * w.1 + abcd.2.2.2 * ε * w.2 +
        υ * w.2 * (w.1 ^ 2 + w.2 ^ 2) - 2 * bifQuadSumIm la ω p k₀ h / (k₀ : ℝ) ^ 2 * ε ^ 2) := by
  have hδ₂ : resMultiplier la ω p (2 * k₀) ≠ 0 := hR.resMultiplier_two_mul_ne_zero
  have hw_eq : w = (w.1, w.2) := rfl
  ext
  · conv_lhs => rw [hw_eq]
    simp only [bifurcationJet_fst, thmFourCoeffs_def, thmFourUpsilon_def]
    field_simp [hδ₂]; ring
  · conv_lhs => rw [hw_eq]
    simp only [bifurcationJet_snd, thmFourCoeffs_def, thmFourUpsilon_def]
    field_simp [hδ₂]; ring

private theorem thmFour_norm_coeffs_eq {γ la ω p : ℝ} {k₀ : ℤ} {h : PeriodicWiener 0}
    (hR : IsSimpleResonance la ω p k₀) (σ : ℝ) :
    let υ := thmFourUpsilon la ω p k₀
    let abcd := thmFourCoeffs γ la ω p k₀ h
    let at_ := σ * abcd.1 / υ
    let bt := σ * abcd.2.1 / υ
    let ct := σ * abcd.2.2.1 / υ
    let dt := σ * abcd.2.2.2 / υ
    at_ * dt - bt * ct = σ ^ 2 * thmFourDiscriminant γ la ω p k₀ h /
      (υ ^ 2 * resMultiplier la ω p (2 * k₀) ^ 2) ∧
    (at_ - dt) ^ 2 + 4 * bt * ct = σ ^ 2 / υ ^ 2 *
      ((16 * ((muCoeff h (2 * k₀)) ^ 2 + (nuCoeff h (2 * k₀)) ^ 2) /
        resMultiplier la ω p (2 * k₀) ^ 2) - 4 * γ ^ 2 * ω ^ 2 * (k₀ : ℝ) ^ 2) ∧
    at_ + dt = 4 * σ * muCoeff h 0 / υ := by
  intro υ abcd at_ bt ct dt
  have hυ : υ ≠ 0 := upsilon_ne_zero hR
  have hδ₂ : resMultiplier la ω p (2 * k₀) ≠ 0 := hR.resMultiplier_two_mul_ne_zero
  have hdet : abcd.1 * abcd.2.2.2 - abcd.2.1 * abcd.2.2.1 =
      thmFourDiscriminant γ la ω p k₀ h / resMultiplier la ω p (2 * k₀) ^ 2 :=
    thmFourCoeffs_det_eq hR
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [at_, bt, ct, dt]
    calc (σ * abcd.1 / υ) * (σ * abcd.2.2.2 / υ) -
          (σ * abcd.2.1 / υ) * (σ * abcd.2.2.1 / υ)
        = σ ^ 2 * (abcd.1 * abcd.2.2.2 - abcd.2.1 * abcd.2.2.1) / υ ^ 2 := by ring
      _ = σ ^ 2 * thmFourDiscriminant γ la ω p k₀ h /
            (υ ^ 2 * resMultiplier la ω p (2 * k₀) ^ 2) := by
          rw [hdet]; ring
  · dsimp only [at_, bt, ct, dt, abcd]
    simp only [thmFourCoeffs_def]
    field_simp [hυ, hδ₂]; ring
  · dsimp only [at_, dt, abcd]
    simp only [thmFourCoeffs_def]; ring

theorem thmFour_con2_sign {γ la ω p : ℝ} {k₀ : ℤ} {h : PeriodicWiener 0}
    (hR : IsSimpleResonance la ω p k₀) (hcon2 : thmFourDiscriminant γ la ω p k₀ h < 0)
    (σ : ℝ) (hσ : σ ≠ 0) :
    let υ := thmFourUpsilon la ω p k₀
    let abcd := thmFourCoeffs γ la ω p k₀ h
    (σ * abcd.1 / υ) * (σ * abcd.2.2.2 / υ) -
      (σ * abcd.2.1 / υ) * (σ * abcd.2.2.1 / υ) < 0 := by
  dsimp only
  rw [(thmFour_norm_coeffs_eq hR σ).1]
  have hnum : σ ^ 2 * thmFourDiscriminant γ la ω p k₀ h < 0 :=
    mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hσ) hcon2
  have hden : 0 < thmFourUpsilon la ω p k₀ ^ 2 * resMultiplier la ω p (2 * k₀) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (upsilon_ne_zero hR))
      (sq_pos_of_ne_zero hR.resMultiplier_two_mul_ne_zero)
  exact div_neg_of_neg_of_pos hnum hden

theorem thmFour_con3_signs {γ la ω p : ℝ} {k₀ : ℤ} {h : PeriodicWiener 0}
    (hR : IsSimpleResonance la ω p k₀)
    (hcon3 : 4 * (muCoeff h (2 * k₀) ^ 2 + nuCoeff h (2 * k₀) ^ 2) /
      resMultiplier la ω p (2 * k₀) ^ 2 > γ ^ 2 * ω ^ 2 * (k₀ : ℝ) ^ 2)
    (hdet : 0 < thmFourDiscriminant γ la ω p k₀ h)
    {σ : ℝ} (hσ : σ ≠ 0) :
    let υ := thmFourUpsilon la ω p k₀
    let abcd := thmFourCoeffs γ la ω p k₀ h
    let at_ := σ * abcd.1 / υ
    let bt := σ * abcd.2.1 / υ
    let ct := σ * abcd.2.2.1 / υ
    let dt := σ * abcd.2.2.2 / υ
    0 < at_ * dt - bt * ct ∧ 0 < (at_ - dt) ^ 2 + 4 * bt * ct ∧
      (at_ + dt < 0 ↔ σ * muCoeff h 0 / υ < 0) ∧
      (0 ≤ at_ + dt ↔ 0 ≤ σ * muCoeff h 0 / υ) := by
  intro υ abcd at_ bt ct dt
  obtain ⟨h1, h2, h3⟩ := thmFour_norm_coeffs_eq hR σ
  have hυ : υ ≠ 0 := upsilon_ne_zero hR
  have hδ₂ : resMultiplier la ω p (2 * k₀) ≠ 0 := hR.resMultiplier_two_mul_ne_zero
  have hpos1 : 0 < at_ * dt - bt * ct := by
    rw [h1]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hσ) hdet)
      (mul_pos (sq_pos_of_ne_zero hυ) (sq_pos_of_ne_zero hδ₂))
  have hpos2 : 0 < (at_ - dt) ^ 2 + 4 * bt * ct := by
    rw [h2]
    have hdiff : 0 < 16 * ((muCoeff h (2 * k₀)) ^ 2 + (nuCoeff h (2 * k₀)) ^ 2) /
        resMultiplier la ω p (2 * k₀) ^ 2 - 4 * γ ^ 2 * ω ^ 2 * (k₀ : ℝ) ^ 2 := by
      have : 16 * ((muCoeff h (2 * k₀)) ^ 2 + (nuCoeff h (2 * k₀)) ^ 2) /
          resMultiplier la ω p (2 * k₀) ^ 2 =
          4 * (4 * (muCoeff h (2 * k₀) ^ 2 + nuCoeff h (2 * k₀) ^ 2) /
            resMultiplier la ω p (2 * k₀) ^ 2) := by ring
      linarith
    exact mul_pos (div_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hυ)) hdiff
  refine ⟨hpos1, hpos2, ?_, ?_⟩
  · rw [h3, show 4 * σ * muCoeff h 0 / υ = 4 * (σ * muCoeff h 0 / υ) by ring]
    constructor <;> intro h <;> linarith
  · rw [h3, show 4 * σ * muCoeff h 0 / υ = 4 * (σ * muCoeff h 0 / υ) by ring]
    constructor <;> intro h <;> linarith

end TheoremFourParameters

/-! ### Theorem 4 (`O(ε)` branch) and Remark after Theorem 4 -/

section TheoremFourLinearBranch

private theorem thm4_linear_jet_remainder (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) = (0, 0)) :
    let abcd := thmFourCoeffs γ la ω p k₀ h
    let rhs₁ := 2 * bifQuadSumRe la ω p k₀ h / (k₀ : ℝ) ^ 2
    let rhs₂ := 2 * bifQuadSumIm la ω p k₀ h / (k₀ : ℝ) ^ 2
    let G : ℝ × ℝ → ℝ × ℝ := fun w ↦
      (abcd.1 * w.1 + abcd.2.1 * w.2 - rhs₁, abcd.2.2.1 * w.1 + abcd.2.2.2 * w.2 - rhs₂)
    let w₁ := thmFourFirstOrderRoot γ la ω p k₀ h
    ∃ U ∈ 𝓝 w₁, ∃ δ > 0, ∃ C > 0, ∀ w ∈ U, ∀ s : ℝ, |s| < δ →
      ‖bifurcationMap γ la ω p h hR ((s * w.1, s * w.2), 1 * s ^ 1) - s ^ 2 • G w‖ ≤
        C * |s| ^ (2 + 1) := by
  intro abcd rhs₁ rhs₂ G w₁
  have hmu : muCoeff h k₀ = 0 := congrArg Prod.fst hmode
  have hnu : nuCoeff h k₀ = 0 := congrArg Prod.snd hmode
  obtain ⟨C₀, hC₀, hev⟩ := exists_bifurcationMap_sub_jet_bound γ la ω p h hR
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hev
  let R₀ : ℝ := ‖w₁‖ + 1
  let B₀ : Set (ℝ × ℝ) := Metric.ball w₁ 1
  have hB₀_nhds : B₀ ∈ 𝓝 w₁ := Metric.ball_mem_nhds w₁ zero_lt_one
  have hB₀_norm : ∀ w ∈ B₀, ‖w‖ ≤ R₀ := fun w hw ↦ by
    have := norm_add_le (w - w₁) w₁
    rw [sub_add_cancel] at this
    have hlt : ‖w - w₁‖ < 1 := by simpa [B₀, Metric.mem_ball, dist_eq_norm] using hw
    linarith [show R₀ = ‖w₁‖ + 1 by rfl]
  let δ := min (min (r / (2 * (R₀ + 1))) (r / 2)) 1
  have hδ_pos : 0 < δ := by positivity
  let υ := thmFourUpsilon la ω p k₀
  let C : ℝ := C₀ * (R₀ ^ 4 + (R₀ ^ 2 + 1)) + 2 * |υ| * R₀ ^ 3 + 1
  refine ⟨B₀, hB₀_nhds, δ, hδ_pos, C, by positivity, fun w hw s hs ↦ ?_⟩
  rw [one_mul, pow_one]
  have hwR : ‖w‖ ≤ R₀ := hB₀_norm w hw
  have hs1 : |s| ≤ 1 := (hs.trans_le (min_le_right _ _)).le
  have hs_r1 : |s| < r / (2 * (R₀ + 1)) := hs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hs_r2 : |s| < r / 2 := hs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have harg_ball : ((s * w.1, s * w.2), s) ∈ Metric.ball ((0, 0), (0 : ℝ)) r := by
    rw [Metric.mem_ball, dist_eq_norm,
      show ((s * w.1, s * w.2), s) - ((0, 0), (0 : ℝ)) = ((s * w.1, s * w.2), s) by
        ext <;> simp, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hsw1 : |s * w.1| ≤ |s| * R₀ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((norm_fst_le w).trans hwR) (abs_nonneg s)
    have hsw2 : |s * w.2| ≤ |s| * R₀ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((norm_snd_le w).trans hwR) (abs_nonneg s)
    have hsw : max |s * w.1| |s * w.2| < r := by
      have : |s| * R₀ < r := by
        have hlt : |s| * (R₀ + 1) < (r / (2 * (R₀ + 1))) * (R₀ + 1) :=
          mul_lt_mul_of_pos_right hs_r1 (by positivity)
        have heq : (r / (2 * (R₀ + 1))) * (R₀ + 1) = r / 2 := by
          field_simp [show R₀ + 1 ≠ 0 by positivity]
        have hle : |s| * R₀ ≤ |s| * (R₀ + 1) := by nlinarith [abs_nonneg s]
        linarith
      exact (max_le hsw1 hsw2).trans_lt this
    exact max_lt hsw (by linarith [hs_r2])
  have hjet_bd := hr_sub harg_ball
  have hsw_norm : ‖(s * w.1, s * w.2)‖ ≤ |s| * R₀ := by
    rw [show (s * w.1, s * w.2) = s • w by ext <;> simp, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hwR (abs_nonneg s)
  have hrem_bd : C₀ * (‖(s * w.1, s * w.2)‖ ^ 4 + |s| * (‖(s * w.1, s * w.2)‖ ^ 2 + |s| ^ 2)) ≤
      C₀ * (R₀ ^ 4 + (R₀ ^ 2 + 1)) * |s| ^ 3 := by
    have h4 : ‖(s * w.1, s * w.2)‖ ^ 4 ≤ R₀ ^ 4 * |s| ^ 3 := by
      have h1 : ‖(s * w.1, s * w.2)‖ ^ 4 ≤ R₀ ^ 4 * |s| ^ 4 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hsw_norm 4
        linarith [show (|s| * R₀) ^ 4 = R₀ ^ 4 * |s| ^ 4 by ring]
      have hs43 : |s| ^ 4 ≤ |s| ^ 3 := by
        rw [show |s| ^ 4 = |s| ^ 3 * |s| by ring]
        exact (mul_le_mul_of_nonneg_left hs1 (pow_nonneg (abs_nonneg s) 3)).trans_eq (mul_one _)
      exact h1.trans (mul_le_mul_of_nonneg_left hs43 (pow_nonneg (by positivity) 4))
    have h2 : ‖(s * w.1, s * w.2)‖ ^ 2 ≤ R₀ ^ 2 * |s| ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hsw_norm 2
      linarith [show (|s| * R₀) ^ 2 = R₀ ^ 2 * |s| ^ 2 by ring]
    have hprod : |s| * (‖(s * w.1, s * w.2)‖ ^ 2 + |s| ^ 2) ≤ (R₀ ^ 2 + 1) * |s| ^ 3 := by
      have h1 : |s| * (‖(s * w.1, s * w.2)‖ ^ 2 + |s| ^ 2) ≤
          |s| * (R₀ ^ 2 * |s| ^ 2 + |s| ^ 2) := by
        gcongr
      exact h1.trans_eq (by ring)
    calc C₀ * (‖(s * w.1, s * w.2)‖ ^ 4 + |s| * (‖(s * w.1, s * w.2)‖ ^ 2 + |s| ^ 2))
        ≤ C₀ * (R₀ ^ 4 * |s| ^ 3 + (R₀ ^ 2 + 1) * |s| ^ 3) := by gcongr
      _ = C₀ * (R₀ ^ 4 + (R₀ ^ 2 + 1)) * |s| ^ 3 := by ring
  have hjet_diff : ‖bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s) - s ^ 2 • G w‖ ≤
      2 * |υ| * R₀ ^ 3 * |s| ^ 3 := by
    have heq : bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s) - s ^ 2 • G w =
        (υ * s ^ 3 * w.1 * (w.1 ^ 2 + w.2 ^ 2), υ * s ^ 3 * w.2 * (w.1 ^ 2 + w.2 ^ 2)) := by
      rw [bifurcationJet_eq_zero_mode γ la ω p h hR (s * w.1, s * w.2) s, hmu, hnu]
      ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        G, abcd, rhs₁, rhs₂, υ] <;> ring
    rw [heq, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have hw1 : |w.1| ≤ R₀ := (norm_fst_le w).trans hwR
    have hw2 : |w.2| ≤ R₀ := (norm_snd_le w).trans hwR
    have hRnn : 0 ≤ R₀ := (abs_nonneg w.1).trans hw1
    have hrad : w.1 ^ 2 + w.2 ^ 2 ≤ 2 * R₀ ^ 2 := by
      have hsq1 : w.1 ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs w.1]; exact pow_le_pow_left₀ (abs_nonneg w.1) hw1 2
      have hsq2 : w.2 ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs w.2]; exact pow_le_pow_left₀ (abs_nonneg w.2) hw2 2
      linarith
    have hr_nn : 0 ≤ w.1 ^ 2 + w.2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hb1 : |υ * s ^ 3 * w.1 * (w.1 ^ 2 + w.2 ^ 2)| ≤ 2 * |υ| * R₀ ^ 3 * |s| ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hr_nn]
      calc |υ| * |s| ^ 3 * |w.1| * (w.1 ^ 2 + w.2 ^ 2)
          ≤ |υ| * |s| ^ 3 * R₀ * (2 * R₀ ^ 2) := by gcongr
        _ = 2 * |υ| * R₀ ^ 3 * |s| ^ 3 := by ring
    have hb2 : |υ * s ^ 3 * w.2 * (w.1 ^ 2 + w.2 ^ 2)| ≤ 2 * |υ| * R₀ ^ 3 * |s| ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hr_nn]
      calc |υ| * |s| ^ 3 * |w.2| * (w.1 ^ 2 + w.2 ^ 2)
          ≤ |υ| * |s| ^ 3 * R₀ * (2 * R₀ ^ 2) := by gcongr
        _ = 2 * |υ| * R₀ ^ 3 * |s| ^ 3 := by ring
    exact max_le hb1 hb2
  have htri := norm_add_le
    (bifurcationMap γ la ω p h hR ((s * w.1, s * w.2), s) -
      bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s))
    (bifurcationJet γ la ω p k₀ h ((s * w.1, s * w.2), s) - s ^ 2 • G w)
  rw [sub_add_sub_cancel] at htri
  have hpow3 : (2 + 1 : ℕ) = 3 := rfl
  rw [hpow3]
  have hC_ge : C₀ * (R₀ ^ 4 + (R₀ ^ 2 + 1)) + 2 * |υ| * R₀ ^ 3 ≤ C := by
    dsimp only [C]; linarith
  have h3nn : 0 ≤ |s| ^ 3 := pow_nonneg (abs_nonneg s) 3
  have hmul := mul_le_mul_of_nonneg_right hC_ge h3nn
  linarith [htri, hjet_bd.trans hrem_bd, hjet_diff, hmul]

/-- When `IsSimpleResonance la ω p k₀`, `(muCoeff h k₀, nuCoeff h k₀) = (0, 0)`, and
`thmFourDiscriminant γ la ω p k₀ h ≠ 0`, there exist `δ > 0`, `C > 0`, and a real-analytic branch
`U : ℝ → PeriodicWiener 2` (`U 0 = 0`, `ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0`,
`Tendsto U (𝓝[≠] 0) (𝓝 0)`) such that for all `ε ≠ 0` with `|ε| < δ`:
1. `U ε` solves `resFullOp γ la ω p h (U ε) ε = 0` (`IsTravellingWaveSolution` and
   `IsLatticeSolution`),
2. `‖U ε‖ ≤ C * |ε|`, and
3. `U ε` matches the exact first-order expansion
   `ε • (pairMode 2 k₀ (w₁.1 + w₁.2 * I) + resRightInvCLM hR h)` up to `O(ε^2)`. -/
theorem theorem_four_first_order_expansion (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) = (0, 0))
    (hcon1 : thmFourDiscriminant γ la ω p k₀ h ≠ 0) :
    let w₁ := thmFourFirstOrderRoot γ la ω p k₀ h
    ∃ δ > 0, ∃ C > 0, ∃ U : ℝ → PeriodicWiener 2,
      U 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 ∧
      (∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
        resFullOp γ la ω p h (U ε) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U ε) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U ε (ω * t + p * n)) ∧
        ‖U ε‖ ≤ C * |ε| ∧
        ‖U ε - ε • (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          ((w₁.1 : ℂ) + (w₁.2 : ℂ) * Complex.I) + resRightInvCLM hR h)‖ ≤ C * ε ^ 2) ∧
      Tendsto U (𝓝[≠] 0) (𝓝 0) := by
  intro w₁
  let abcd := thmFourCoeffs γ la ω p k₀ h
  let rhs₁ := 2 * bifQuadSumRe la ω p k₀ h / (k₀ : ℝ) ^ 2
  let rhs₂ := 2 * bifQuadSumIm la ω p k₀ h / (k₀ : ℝ) ^ 2
  let G : ℝ × ℝ → ℝ × ℝ := fun w ↦
    (abcd.1 * w.1 + abcd.2.1 * w.2 - rhs₁, abcd.2.2.1 * w.1 + abcd.2.2.2 * w.2 - rhs₂)
  have hdet : abcd.1 * abcd.2.2.2 - abcd.2.1 * abcd.2.2.1 ≠ 0 :=
    thmFourCoeffs_det_ne_zero hR hcon1
  have hΦ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (bifurcationMap γ la ω p h hR) ((0, 0), 0) :=
    (contDiffAt_bifurcationMap γ la ω p h hR).of_le le_top
  have hG : ContDiff ℝ (⊤ : WithTop ℕ∞) G := by
    change ContDiff ℝ (⊤ : WithTop ℕ∞) (fun w : ℝ × ℝ ↦
      (abcd.1 * w.1 + abcd.2.1 * w.2 - rhs₁, abcd.2.2.1 * w.1 + abcd.2.2.2 * w.2 - rhs₂))
    fun_prop
  have hroot : G w₁ = (0, 0) := by
    have hsol := (eq_solvePlanarLinear_iff rhs₁ rhs₂ hdet w₁).mpr rfl
    ext <;> dsimp only [G] <;> linarith [hsol.1, hsol.2]
  have hinv : (fderiv ℝ G w₁).IsInvertible := by
    let fst := ContinuousLinearMap.fst ℝ ℝ ℝ
    let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (abcd.1 • fst + abcd.2.1 • snd).prod (abcd.2.2.1 • fst + abcd.2.2.2 • snd)
    have hf : HasFDerivAt G L w₁ := by
      have h1 := ((fst.hasFDerivAt (x := w₁)).const_mul abcd.1).add
        ((snd.hasFDerivAt (x := w₁)).const_mul abcd.2.1) |>.sub_const rhs₁
      have h2 := ((fst.hasFDerivAt (x := w₁)).const_mul abcd.2.2.1).add
        ((snd.hasFDerivAt (x := w₁)).const_mul abcd.2.2.2) |>.sub_const rhs₂
      convert! h1.prodMk h2 using 1
    rw [hf.fderiv]
    apply planarCLM_isInvertible_of_det_ne_zero
    simpa [L, fst, snd] using hdet
  obtain ⟨_, _, _, δ₁, hδ₁, C₁, _, _, _, w, _, hw_cd, hbranch, _, hbounds⟩ :=
    exists_analytic_branch_of_rescaled_jet (σ := 1) hΦ hG (by omega : 1 ≤ 2) (by omega : 1 ≤ 1)
      (thm4_linear_jet_remainder γ la ω p h hR hmode) hroot hinv
  obtain ⟨r₁, hr₁, hr₁_sub⟩ :=
    Metric.mem_nhds_iff.mp (eventually_bifurcationMap_eq_zero_iff γ la ω p h hR)
  obtain ⟨Cu, hCu, hevU⟩ := exists_lyapunovSchmidtU2_linear_expansion γ la ω p h hR
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hevU
  let r₀ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  let R := ‖w₁‖ + C₁ * δ₁ + 1
  have hR_pos : 0 < R := by positivity
  let δ := min (min δ₁ 1) (min (r₀ / (2 * R)) (r₀ / 2))
  have hδ_pos : 0 < δ := by positivity
  let K₁ : ℝ := 4 * ((k₀ : ℝ) ^ 2 + 1)
  let Kv : ℝ := ‖resRightInvCLM hR h‖
  let C_rem : ℝ := Cu * (R ^ 2 + R + 1) + K₁ * C₁
  let C : ℝ := K₁ * R + Kv + C_rem + 1
  let U : ℝ → PeriodicWiener 2 := fun ε ↦
    lyapunovSchmidtTotal γ la ω p h hR ((ε * (w ε).1, ε * (w ε).2), ε)
  have hU0 : U 0 = 0 := by simp [U]
  have hU_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 := by
    let argf : ℝ → (ℝ × ℝ) × ℝ := fun ε ↦ ((ε * (w ε).1, ε * (w ε).2), ε)
    have harg0 : argf 0 = ((0, 0), 0) := by simp [argf]
    have harg_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞) argf 0 :=
      (((contDiffAt_id.mul (contDiff_fst.contDiffAt.comp 0 hw_cd)).prodMk
        (contDiffAt_id.mul (contDiff_snd.contDiffAt.comp 0 hw_cd))).prodMk contDiffAt_id)
    have htot_cd : ContDiffAt ℝ (⊤ : WithTop ℕ∞)
        (lyapunovSchmidtTotal γ la ω p h hR) (argf 0) := by
      rw [harg0]; exact contDiffAt_lyapunovSchmidtTotal γ la ω p h hR
    exact htot_cd.comp 0 harg_cd
  have hmain : ∀ ε : ℝ, |ε| < δ →
      (ε ≠ 0 → resFullOp γ la ω p h (U ε) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U ε) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U ε (ω * t + p * n))) ∧
      ‖U ε‖ ≤ C * |ε| ∧
      ‖U ε - ε • (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        ((w₁.1 : ℂ) + (w₁.2 : ℂ) * Complex.I) + resRightInvCLM hR h)‖ ≤ C * ε ^ 2 := by
    intro ε hε_lt
    have hε1 : |ε| < 1 := hε_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε_δ1 : |ε| < δ₁ := hε_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_r0a : |ε| < r₀ / (2 * R) := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε_r0b : |ε| < r₀ / 2 := hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hb_s := hbounds ε hε_δ1
    have hw_norm : ‖w ε‖ ≤ R := by
      have htri := norm_add_le (w ε - w₁) w₁
      rw [sub_add_cancel] at htri
      have : C₁ * |ε| ≤ C₁ * δ₁ := mul_le_mul_of_nonneg_left hε_δ1.le (by positivity)
      dsimp only [R]; linarith [hb_s.1]
    let arg : (ℝ × ℝ) × ℝ := ((ε * (w ε).1, ε * (w ε).2), ε)
    have harg_norm : ‖arg.1‖ ≤ |ε| * R := by
      rw [show arg.1 = ε • w ε by ext <;> simp [arg], norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hw_norm (abs_nonneg ε)
    have harg_ball : ∀ r' : ℝ, r₀ ≤ r' → arg ∈ Metric.ball ((0, 0), (0 : ℝ)) r' := fun r' hr' ↦ by
      rw [Metric.mem_ball, dist_eq_norm,
        show arg - ((0, 0), (0 : ℝ)) = arg by ext <;> simp, Prod.norm_def, Real.norm_eq_abs]
      have h1 : ‖arg.1‖ < r₀ := by
        calc ‖arg.1‖ ≤ |ε| * R := harg_norm
          _ < (r₀ / (2 * R)) * R := mul_lt_mul_of_pos_right hε_r0a hR_pos
          _ = r₀ / 2 := by field_simp [hR_pos.ne']
          _ < r₀ := by linarith
      exact (max_lt h1 (by change |ε| < r₀; linarith [hε_r0b])).trans_le hr'
    have hu2_diff : ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1 - ε • resRightInvCLM hR h‖ ≤
        Cu * (R ^ 2 + R + 1) * ε ^ 2 := by
      have hev := hr₂_sub (harg_ball r₂ (min_le_right _ _))
      have harg1_sq : ‖arg.1‖ ^ 2 ≤ R ^ 2 * ε ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) harg_norm 2
        linarith [show (|ε| * R) ^ 2 = R ^ 2 * ε ^ 2 by rw [mul_pow, sq_abs]; ring]
      have harg_eps : |arg.2| * (‖arg.1‖ + |arg.2|) ≤ (R + 1) * ε ^ 2 := by
        change |ε| * (‖arg.1‖ + |ε|) ≤ (R + 1) * ε ^ 2
        calc |ε| * (‖arg.1‖ + |ε|) ≤ |ε| * (|ε| * R + |ε|) := by gcongr
          _ = (R + 1) * ε ^ 2 := by rw [← sq_abs]; ring
      have hsum_bd : Cu * (‖arg.1‖ ^ 2 + |arg.2| * (‖arg.1‖ + |arg.2|)) ≤
          Cu * (R ^ 2 + R + 1) * ε ^ 2 := by
        have h1 : ‖arg.1‖ ^ 2 + |arg.2| * (‖arg.1‖ + |arg.2|) ≤ (R ^ 2 + R + 1) * ε ^ 2 := by
          linarith [harg1_sq, harg_eps]
        exact (mul_le_mul_of_nonneg_left h1 hCu.le).trans_eq (by ring)
      exact hev.trans hsum_bd
    have hlead : ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I) -
        ε • PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          ((w₁.1 : ℂ) + (w₁.2 : ℂ) * Complex.I)‖ ≤ K₁ * C₁ * ε ^ 2 := by
      have hsm : ε • PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          ((w₁.1 : ℂ) + (w₁.2 : ℂ) * Complex.I) =
          PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((ε * w₁.1 : ℝ) : ℂ) + ((ε * w₁.2 : ℝ) : ℂ) * Complex.I) := by
        refine PeriodicWiener.ext_coeff fun k ↦ ?_
        rw [PeriodicWiener.coeff_smul, PeriodicWiener.coeff_pairMode,
          PeriodicWiener.coeff_pairMode]
        split_ifs <;> simp [Complex.conj_ofReal] <;> ring
      rw [hsm]
      have hpm := norm_pairModeReal_sub_le k₀ hR.k₀_ne_zero (ε * (w ε).1, ε * (w ε).2)
        (ε * w₁.1, ε * w₁.2)
      exact hpm.trans ((mul_le_mul_of_nonneg_left hb_s.2.1 (by positivity)).trans_eq (by ring))
    have hasymp_rem : ‖U ε - ε • (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        ((w₁.1 : ℂ) + (w₁.2 : ℂ) * Complex.I) + resRightInvCLM hR h)‖ ≤ C_rem * ε ^ 2 := by
      have hU_eq : U ε - ε • (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            ((w₁.1 : ℂ) + (w₁.2 : ℂ) * Complex.I) + resRightInvCLM hR h) =
          (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I) -
          ε • PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
            ((w₁.1 : ℂ) + (w₁.2 : ℂ) * Complex.I)) +
          ((lyapunovSchmidtU2 γ la ω p h hR arg).1 - ε • resRightInvCLM hR h) := by
        dsimp only [U, arg]
        rw [lyapunovSchmidtTotal_def, smul_add]; abel
      rw [hU_eq]
      have htri := norm_add_le
        (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I) -
        ε • PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          ((w₁.1 : ℂ) + (w₁.2 : ℂ) * Complex.I))
        ((lyapunovSchmidtU2 γ la ω p h hR arg).1 - ε • resRightInvCLM hR h)
      dsimp only [C_rem]; linarith [htri, hlead, hu2_diff]
    have hasymp : ‖U ε - ε • (PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
        ((w₁.1 : ℂ) + (w₁.2 : ℂ) * Complex.I) + resRightInvCLM hR h)‖ ≤ C * ε ^ 2 := by
      refine hasymp_rem.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      dsimp only [C]; linarith [show 0 ≤ K₁ * R + Kv by positivity]
    have hnormU : ‖U ε‖ ≤ C * |ε| := by
      have hU1 : ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I)‖ ≤ K₁ * R * |ε| := by
        have hpm := norm_pairModeReal_le k₀ hR.k₀_ne_zero arg.1
        exact hpm.trans ((mul_le_mul_of_nonneg_left harg_norm (by positivity)).trans_eq (by ring))
      have heps21 : ε ^ 2 ≤ |ε| := by
        rw [← sq_abs, sq]
        exact (mul_le_mul_of_nonneg_left hε1.le (abs_nonneg ε)).trans_eq (mul_one _)
      have hu2_bd : ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1‖ ≤
          (Cu * (R ^ 2 + R + 1) + Kv) * |ε| := by
        have htri := norm_add_le
          ((lyapunovSchmidtU2 γ la ω p h hR arg).1 - ε • resRightInvCLM hR h)
          (ε • resRightInvCLM hR h)
        rw [sub_add_cancel] at htri
        have hsm : ‖ε • resRightInvCLM hR h‖ = Kv * |ε| := by
          rw [norm_smul, Real.norm_eq_abs, mul_comm]
        have hdiff_lin : Cu * (R ^ 2 + R + 1) * ε ^ 2 ≤ Cu * (R ^ 2 + R + 1) * |ε| :=
          mul_le_mul_of_nonneg_left heps21 (by positivity)
        nlinarith [htri, hu2_diff, hsm, hdiff_lin]
      have htri : ‖U ε‖ ≤ ‖PeriodicWiener.pairMode 2 k₀ hR.k₀_ne_zero
          (((ε * (w ε).1 : ℝ) : ℂ) + ((ε * (w ε).2 : ℝ) : ℂ) * Complex.I)‖ +
          ‖(lyapunovSchmidtU2 γ la ω p h hR arg).1‖ := by
        dsimp only [U, arg]; rw [lyapunovSchmidtTotal_def]; exact norm_add_le _ _
      have hC_ge : K₁ * R + (Cu * (R ^ 2 + R + 1) + Kv) ≤ C := by
        dsimp only [C, C_rem]; linarith [show 0 ≤ K₁ * C₁ by positivity]
      have hmul : K₁ * R * |ε| + (Cu * (R ^ 2 + R + 1) + Kv) * |ε| ≤ C * |ε| := by
        calc K₁ * R * |ε| + (Cu * (R ^ 2 + R + 1) + Kv) * |ε|
            = (K₁ * R + (Cu * (R ^ 2 + R + 1) + Kv)) * |ε| := by ring
          _ ≤ C * |ε| := mul_le_mul_of_nonneg_right hC_ge (abs_nonneg ε)
      linarith [htri, hU1, hu2_bd, hmul]
    refine ⟨fun _ ↦ ?_, hnormU, hasymp⟩
    have hbif_zero : bifurcationMap γ la ω p h hR arg = (0, 0) := by
      have h2 := (hbranch ε hε_δ1).2
      simpa [arg] using h2
    have hsol : resFullOp γ la ω p h (U ε) ε = 0 :=
      (hr₁_sub (harg_ball r₁ (min_le_left _ _))).mp hbif_zero
    exact ⟨hsol, lattice_of_resFullOp hR hsol⟩
  refine ⟨δ, hδ_pos, C, by positivity, U, hU0, hU_cd, fun ε hε0 hε_lt ↦
    ⟨(hmain ε hε_lt).1 hε0 |>.1, (hmain ε hε_lt).1 hε0 |>.2.1,
      (hmain ε hε_lt).1 hε0 |>.2.2, (hmain ε hε_lt).2.1, (hmain ε hε_lt).2.2⟩, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  refine ⟨min δ (η / (2 * C)), by positivity, fun {ε} _ hdist ↦ ?_⟩
  have hε_abs : |ε| < min δ (η / (2 * C)) := by simpa [Real.dist_eq] using hdist
  have h1 := (hmain ε (hε_abs.trans_le (min_le_left _ _))).2.1
  have h2 : |ε| < η / (2 * C) := hε_abs.trans_le (min_le_right _ _)
  have hCpos : 0 < C := by positivity
  rw [dist_zero_right]
  calc ‖U ε‖ ≤ C * |ε| := h1
    _ < C * (η / (2 * C)) := mul_lt_mul_of_pos_left h2 hCpos
    _ = η / 2 := by field_simp [hCpos.ne']
    _ < η := by linarith

/-- Under `IsSimpleResonance la ω p k₀`, `(muCoeff h k₀, nuCoeff h k₀) = (0, 0)`, and
`thmFourDiscriminant γ la ω p k₀ h ≠ 0`, there exists a real-analytic branch
`U : ℝ → PeriodicWiener 2` of $O(|\varepsilon|)$ solutions (`U 0 = 0`,
`ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0`, `Tendsto U (𝓝[≠] 0) (𝓝 0)`). -/
theorem theorem_four_order_eps (γ la ω p : ℝ) {k₀ : ℤ} (h : PeriodicWiener 0)
    (hR : IsSimpleResonance la ω p k₀) (hmode : (muCoeff h k₀, nuCoeff h k₀) = (0, 0))
    (hcon1 : thmFourDiscriminant γ la ω p k₀ h ≠ 0) :
    ∃ δ > 0, ∃ C > 0, ∃ U : ℝ → PeriodicWiener 2,
      U 0 = 0 ∧ ContDiffAt ℝ (⊤ : WithTop ℕ∞) U 0 ∧
      (∀ ε : ℝ, ε ≠ 0 → |ε| < δ →
        resFullOp γ la ω p h (U ε) ε = 0 ∧
        IsTravellingWaveSolution (ε * γ) la ω p (ε • h) (U ε) ∧
        IsLatticeSolution (ε * γ) la ω p (ε • h) (fun n t ↦ U ε (ω * t + p * n)) ∧
        ‖U ε‖ ≤ C * |ε|) ∧
      Tendsto U (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, C, hC, U, hU0, hU_cd, hprop, htend⟩ :=
    theorem_four_first_order_expansion γ la ω p h hR hmode hcon1
  exact ⟨δ, hδ, C, hC, U, hU0, hU_cd, fun ε hε0 hε ↦
    ⟨(hprop ε hε0 hε).1, (hprop ε hε0 hε).2.1, (hprop ε hε0 hε).2.2.1, (hprop ε hε0 hε).2.2.2.1⟩,
    htend⟩

end TheoremFourLinearBranch

end Papers.arxiv_2401_14108
