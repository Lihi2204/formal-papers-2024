module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Slipantschuk, Oscar F. Bandtlow,
   Wolfram Just, "Non-periodic not everywhere dense trajectories in triangular billiards",
   arXiv:2406.17734 (ms_arxiv.tex), https://arxiv.org/abs/2406.17734v1, DOI:
   https://doi.org/10.1090/tran/9239 (Transactions of the American Mathematical Society, 2024).
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2406_17734.BilliardMap
public import Papers.arxiv_2406_17734.InductionAngle
public import Papers.arxiv_2406_17734.CylinderTen

/-!
# Recurrent Cylinder of Length Four

This module formalizes the short length-`2` half-orbit, the recurrent cylinder of length `4` on
`(x_D, 1)` (where `x_D = discontinuityPoint α = 1 - billiardRotNum α`), first-return minimality,
and the corresponding leg tip-avoidance bounds for the isosceles triangular billiard with base
angle `α ∈ (α_*, 3π/10)`, following Section 3.4 and lines 803–812 of
`ms_arxiv.tex` (`arXiv:2406.17734`).

## Main declarations

* `Papers.arxiv_2406_17734.sin_two_mul_add_inductionAngle_div_eq`: trigonometric identification
  `sin(2α + φ_*(α)) / sin(φ_*(α)) = billiardRotNum α`.
* `Papers.arxiv_2406_17734.shortSideSeq`, `Papers.arxiv_2406_17734.shortAngleSeq`,
  `Papers.arxiv_2406_17734.shortPosSeq`, `Papers.arxiv_2406_17734.shortHalfOrbit`: explicit
  side, angle, and spatial coordinate sequences of the length-`2` half-orbit on `(x_D, 1)`.
* `Papers.arxiv_2406_17734.billiardStep_shortHalfOrbit`,
  `Papers.arxiv_2406_17734.sin_shortAngleSeq_two_div_one_lt_sideLen_two`,
  `Papers.arxiv_2406_17734.isFiniteRegularOrbit_shortHalfOrbit`: billiard transition verification,
  strict leg-2 gap bound, and regularity of the length-`2` half-orbit.
* `Papers.arxiv_2406_17734.cylinderFourOrbit`,
  `Papers.arxiv_2406_17734.isRecurrentRegularOrbit_cylinderFourOrbit`,
  `Papers.arxiv_2406_17734.not_cylinderFourOrbit_base_inductionAngle`,
  `Papers.arxiv_2406_17734.cylinderFourOrbit_pos_le_of_side_two`,
  `Papers.arxiv_2406_17734.cylinderFourOrbit_le_pos_of_side_three`: explicit length-`4` recurrent
  regular orbit on `(x_D, 1)`, first-return minimality, and leg-2 / leg-3 tip-avoidance bounds.

## Source correspondence

* `\eqref{eq11}` and Lemma 6a (`\label{lem6a}`, `ms_arxiv.tex`, lines 520–530, 542–555):
  `Papers.arxiv_2406_17734.sin_two_mul_add_inductionAngle_div_eq`.
* `\eqref{eq12}`–`\eqref{eq14}` (`ms_arxiv.tex`, lines 709–719):
  `Papers.arxiv_2406_17734.shortSideSeq`,
  `Papers.arxiv_2406_17734.shortAngleSeq`, `Papers.arxiv_2406_17734.shortPosSeq`,
  `Papers.arxiv_2406_17734.shortHalfOrbit`.
* Lemma 10 (`\label{lem10}`, `ms_arxiv.tex`, lines 724–746):
  `Papers.arxiv_2406_17734.sin_shortAngleSeq_two_div_one_lt_sideLen_two`,
  `Papers.arxiv_2406_17734.isFiniteRegularOrbit_shortHalfOrbit`.
* Proposition 2 (`\label{prop2}`, `ms_arxiv.tex`, lines 750–776):
  `Papers.arxiv_2406_17734.cylinderFourOrbit`, `Papers.arxiv_2406_17734.cylinderFourOrbit_zero`,
  `Papers.arxiv_2406_17734.cylinderFourOrbit_four`,
  `Papers.arxiv_2406_17734.isRecurrentRegularOrbit_cylinderFourOrbit`,
  `Papers.arxiv_2406_17734.not_cylinderFourOrbit_base_inductionAngle`.
* Section 3.5 (`ms_arxiv.tex`, lines 803–812):
  `Papers.arxiv_2406_17734.cylinderFourOrbit_pos_le_of_side_two`,
  `Papers.arxiv_2406_17734.cylinderFourOrbit_le_pos_of_side_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_17734

open Set Real

/-! ### Discontinuity threshold and rotation-number identity -/

section DiscontinuityBridge

/-- On `(α_*, 3π/10)`, `sin(2α + φ_*(α)) / sin(φ_*(α))` equals the billiard rotation number
`billiardRotNum α`. -/
theorem sin_two_mul_add_inductionAngle_div_eq {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    Real.sin (2 * α + inductionAngle α) / Real.sin (inductionAngle α) = billiardRotNum α := by
  have h := discontinuityPoint_eq_one_sub_rotNum hα
  rw [discontinuityPoint_def] at h
  linarith

end DiscontinuityBridge

/-! ### Short half-orbit of length two (`(1, 2, 1)`) -/

section ShortHalfOrbit

/-- Side sequence `(1, 2, 1)` of the length-`2` half-orbit on `(x_D, 1)`. -/
def shortSideSeq : ℕ → ZMod 3
  | 0 => 1
  | 1 => 2
  | _ => 1

/-- Definitional characterization of `Papers.arxiv_2406_17734.shortSideSeq`. -/
theorem shortSideSeq_def (t : ℕ) :
    shortSideSeq t =
      match t with
      | 0 => 1
      | 1 => 2
      | _ => 1 := by
  cases t with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =] theorem shortSideSeq_zero : shortSideSeq 0 = 1 := rfl
@[simp, grind =] theorem shortSideSeq_one : shortSideSeq 1 = 2 := rfl
@[simp, grind =] theorem shortSideSeq_two : shortSideSeq 2 = 1 := rfl

/-- Angle sequence `(θ_t)_{0 ≤ t ≤ 2}` along the length-`2` half-orbit on `(x_D, 1)`. -/
noncomputable def shortAngleSeq (α : ℝ) : ℕ → ℝ
  | 0 => inductionAngle α
  | 1 => π - α - inductionAngle α
  | _ => 2 * α + inductionAngle α

/-- Definitional characterization of `Papers.arxiv_2406_17734.shortAngleSeq`. -/
theorem shortAngleSeq_def (α : ℝ) (t : ℕ) :
    shortAngleSeq α t =
      match t with
      | 0 => inductionAngle α
      | 1 => π - α - inductionAngle α
      | _ => 2 * α + inductionAngle α := by
  cases t with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =] theorem shortAngleSeq_zero (α : ℝ) :
    shortAngleSeq α 0 = inductionAngle α := rfl

@[simp, grind =] theorem shortAngleSeq_one (α : ℝ) :
    shortAngleSeq α 1 = π - α - inductionAngle α := rfl

@[simp, grind =] theorem shortAngleSeq_two (α : ℝ) :
    shortAngleSeq α 2 = 2 * α + inductionAngle α := rfl

/-- For `α ∈ (α_*, 3π/10)` and `t ≤ 2`, `shortAngleSeq α t` lies in `(0, π)`. -/
theorem shortAngleSeq_mem_Ioo {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    {t : ℕ} (ht : t ≤ 2) : shortAngleSeq α t ∈ Ioo 0 π := by
  have hwide : α ∈ Ioo (π / 4) (3 * π / 10) :=
    ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩
  have hα_pos : 0 < α := by linarith [hwide.1, Real.pi_pos]
  have hbounds := inductionAngle_bounds hα
  have h2a := two_mul_add_inductionAngle_lt_pi hα
  match t with
  | 0 => exact inductionAngle_mem_Ioo α
  | 1 =>
    rw [shortAngleSeq_one]
    exact ⟨by linarith [hbounds.1, h2a], by linarith [hbounds.1]⟩
  | 2 =>
    rw [shortAngleSeq_two]
    exact ⟨by linarith [hbounds.1], h2a⟩
  | _ + 3 => omega

/-- For `α ∈ (α_*, 3π/10)` and `t ≤ 2`, `0 < sin (shortAngleSeq α t)`. -/
theorem shortAngleSeq_sin_pos {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    {t : ℕ} (ht : t ≤ 2) : 0 < Real.sin (shortAngleSeq α t) :=
  Real.sin_pos_of_mem_Ioo (shortAngleSeq_mem_Ioo hα ht)

/-- For `α ∈ (α_*, 3π/10)` and `t ≤ 2`, `sin (shortAngleSeq α t) ≠ 0`. -/
theorem shortAngleSeq_sin_ne_zero {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    {t : ℕ} (ht : t ≤ 2) : Real.sin (shortAngleSeq α t) ≠ 0 :=
  (shortAngleSeq_sin_pos hα ht).ne'

/-- Spatial coordinate sequence `(η_t(δ))_{0 ≤ t ≤ 2}` along the length-`2` half-orbit on
`(x_D, 1)`. -/
noncomputable def shortPosSeq (α δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | 1 => ((isoscelesBilliardGeom α).sideLen 1 - δ) * Real.sin (shortAngleSeq α 0) /
      Real.sin (shortAngleSeq α 1)
  | _ => (isoscelesBilliardGeom α).sideLen 1 -
      ((isoscelesBilliardGeom α).sideLen 1 - δ) * Real.sin (shortAngleSeq α 0) /
        Real.sin (shortAngleSeq α 2)

/-- Definitional characterization of `Papers.arxiv_2406_17734.shortPosSeq`. -/
theorem shortPosSeq_def (α δ : ℝ) (t : ℕ) :
    shortPosSeq α δ t =
      match t with
      | 0 => δ
      | 1 => ((isoscelesBilliardGeom α).sideLen 1 - δ) * Real.sin (shortAngleSeq α 0) /
          Real.sin (shortAngleSeq α 1)
      | _ => (isoscelesBilliardGeom α).sideLen 1 -
          ((isoscelesBilliardGeom α).sideLen 1 - δ) * Real.sin (shortAngleSeq α 0) /
            Real.sin (shortAngleSeq α 2) := by
  cases t with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =] theorem shortPosSeq_zero (α δ : ℝ) : shortPosSeq α δ 0 = δ := rfl

@[simp, grind =] theorem shortPosSeq_one (α δ : ℝ) :
    shortPosSeq α δ 1 =
      (1 - δ) * Real.sin (inductionAngle α) / Real.sin (π - α - inductionAngle α) := by
  simp [shortPosSeq_def]

@[simp, grind =] theorem shortPosSeq_two (α δ : ℝ) :
    shortPosSeq α δ 2 =
      1 - (1 - δ) * Real.sin (inductionAngle α) / Real.sin (2 * α + inductionAngle α) := by
  simp [shortPosSeq_def]

/-- Length-`2` half-orbit `t ↦ ⟨shortSideSeq t, shortAngleSeq α t, shortPosSeq α δ t⟩`. -/
noncomputable def shortHalfOrbit (α δ : ℝ) (t : ℕ) : BilliardPoint :=
  ⟨shortSideSeq t, shortAngleSeq α t, shortPosSeq α δ t⟩

/-- Definitional unfolding of `Papers.arxiv_2406_17734.shortHalfOrbit`. -/
theorem shortHalfOrbit_def (α δ : ℝ) (t : ℕ) :
    shortHalfOrbit α δ t = ⟨shortSideSeq t, shortAngleSeq α t, shortPosSeq α δ t⟩ := rfl

@[simp, grind =] theorem shortHalfOrbit_side (α δ : ℝ) (t : ℕ) :
    (shortHalfOrbit α δ t).side = shortSideSeq t := rfl

@[simp, grind =] theorem shortHalfOrbit_angle (α δ : ℝ) (t : ℕ) :
    (shortHalfOrbit α δ t).angle = shortAngleSeq α t := rfl

@[simp, grind =] theorem shortHalfOrbit_pos (α δ : ℝ) (t : ℕ) :
    (shortHalfOrbit α δ t).pos = shortPosSeq α δ t := rfl

/-- Each transition `t ↦ t + 1` (`t < 2`) along `shortHalfOrbit α δ` satisfies `BilliardStep`
for `isoscelesBilliardGeom α`. -/
theorem billiardStep_shortHalfOrbit {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (δ : ℝ) {t : ℕ} (ht : t < 2) :
    BilliardStep (isoscelesBilliardGeom α) (shortHalfOrbit α δ t) (shortHalfOrbit α δ (t + 1)) := by
  rw [billiardStep_iff]
  match t with
  | 0 =>
    left
    change BilliardStepCCW (isoscelesBilliardGeom α)
      (shortHalfOrbit α δ 0) (shortHalfOrbit α δ 1)
    rw [billiardStepCCW_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [shortHalfOrbit_side, shortHalfOrbit_side, shortSideSeq_one, shortSideSeq_zero]
      decide
    · simp only [shortHalfOrbit_angle, shortHalfOrbit_side, shortSideSeq_zero,
        shortAngleSeq_one, shortAngleSeq_zero, show (1 : ZMod 3) - 1 = 0 from rfl,
        isoscelesBilliardGeom_innerAngle_zero]
      ring
    · simp
  | 1 =>
    right
    change BilliardStepCW (isoscelesBilliardGeom α)
      (shortHalfOrbit α δ 1) (shortHalfOrbit α δ 2)
    rw [billiardStepCW_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [shortHalfOrbit_side, shortHalfOrbit_side, shortSideSeq_two, shortSideSeq_one]
      decide
    · simp only [shortHalfOrbit_angle, shortHalfOrbit_side, shortSideSeq_one,
        shortAngleSeq_two, shortAngleSeq_one, show (2 : ZMod 3) + 1 = 0 from rfl,
        isoscelesBilliardGeom_innerAngle_zero]
      ring
    · have hsin1 : Real.sin (π - α - inductionAngle α) ≠ 0 := by
        simpa using shortAngleSeq_sin_ne_zero hα (by decide : 1 ≤ 2)
      simp only [shortHalfOrbit_pos, shortHalfOrbit_side, shortHalfOrbit_angle,
        shortSideSeq_two, shortPosSeq_two, shortPosSeq_one, shortAngleSeq_one,
        shortAngleSeq_two, isoscelesBilliardGeom_sideLen_one]
      field_simp [hsin1]
  | _ + 2 => omega

/-- Strict leg-2 gap bound `sin(θ_2) / sin(θ_1) < s_2` for `α ∈ (α_*, 3π/10)`. -/
theorem sin_shortAngleSeq_two_div_one_lt_sideLen_two {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    Real.sin (shortAngleSeq α 2) / Real.sin (shortAngleSeq α 1) <
      (isoscelesBilliardGeom α).sideLen 2 := by
  have hwide : α ∈ Ioo (π / 4) (3 * π / 10) :=
    ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩
  have hcos : 0 < Real.cos α := cos_pos_of_mem_Ioo hwide
  have hsin1 : 0 < Real.sin (shortAngleSeq α 1) := shortAngleSeq_sin_pos hα (by decide : 1 ≤ 2)
  have hsin1_eq : Real.sin (shortAngleSeq α 1) = Real.sin (α + inductionAngle α) := by
    rw [shortAngleSeq_one, show π - α - inductionAngle α = π - (α + inductionAngle α) by ring,
      Real.sin_pi_sub]
  have hid : 2 * Real.cos α * Real.sin (2 * α + inductionAngle α) -
      Real.sin (α + inductionAngle α) = Real.sin (3 * α + inductionAngle α) := by
    have hsub := Real.sin_sub (2 * α + inductionAngle α) α
    have hadd := Real.sin_add (2 * α + inductionAngle α) α
    rw [show 2 * α + inductionAngle α - α = α + inductionAngle α by ring] at hsub
    rw [show 2 * α + inductionAngle α + α = 3 * α + inductionAngle α by ring] at hadd
    linarith
  have hlt : 2 * Real.cos α * Real.sin (shortAngleSeq α 2) < Real.sin (shortAngleSeq α 1) := by
    rw [hsin1_eq, shortAngleSeq_two]
    linarith [sin_three_mul_add_inductionAngle_neg hα]
  rw [isoscelesBilliardGeom_sideLen_two, div_lt_div_iff₀ hsin1 (by positivity)]
  linarith

private lemma shortPosSeq_one_le_of_lt {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (hxd : discontinuityPoint α < δ) :
    shortPosSeq α δ 1 ≤ Real.sin (shortAngleSeq α 2) / Real.sin (shortAngleSeq α 1) := by
  rw [discontinuityPoint_def] at hxd
  have hsin0 : 0 < Real.sin (shortAngleSeq α 0) := shortAngleSeq_sin_pos hα (by decide : 0 ≤ 2)
  have hsin1 : 0 < Real.sin (shortAngleSeq α 1) := shortAngleSeq_sin_pos hα (by decide : 1 ≤ 2)
  have hbound : (1 - δ) * Real.sin (inductionAngle α) <
      Real.sin (2 * α + inductionAngle α) := by
    have h1 : 1 - δ < Real.sin (2 * α + inductionAngle α) / Real.sin (inductionAngle α) := by
      linarith
    have h0' : 0 < Real.sin (inductionAngle α) := by simpa using hsin0
    exact (lt_div_iff₀ h0').mp h1
  rw [shortPosSeq_one, shortAngleSeq_two, shortAngleSeq_one]
  exact div_le_div_of_nonneg_right hbound.le (by simpa using hsin1.le)

/-- For `α ∈ (α_*, 3π/10)` and `δ ∈ (discontinuityPoint α, 1)`, the length-`2` sequence
`shortHalfOrbit α δ` is a finite regular billiard orbit in `isoscelesBilliardGeom α`. -/
theorem isFiniteRegularOrbit_shortHalfOrbit {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (hδ : δ ∈ Ioo (discontinuityPoint α) 1) :
    IsFiniteRegularOrbit (isoscelesBilliardGeom α) 2 (shortHalfOrbit α δ) := by
  have hxD := discontinuityPoint_mem_Ioo hα
  have hsin0 : 0 < Real.sin (inductionAngle α) := by
    simpa using shortAngleSeq_sin_pos hα (by decide : 0 ≤ 2)
  have hsin1 : 0 < Real.sin (π - α - inductionAngle α) := by
    simpa using shortAngleSeq_sin_pos hα (by decide : 1 ≤ 2)
  have hsin2 : 0 < Real.sin (2 * α + inductionAngle α) := by
    simpa using shortAngleSeq_sin_pos hα (by decide : 2 ≤ 2)
  have hprod_lt : (1 - δ) * Real.sin (inductionAngle α) <
      Real.sin (2 * α + inductionAngle α) := by
    have h1 : 1 - δ < Real.sin (2 * α + inductionAngle α) / Real.sin (inductionAngle α) := by
      have hδ1 := hδ.1
      rw [discontinuityPoint_def] at hδ1
      linarith
    exact (lt_div_iff₀ hsin0).mp h1
  rw [isFiniteRegularOrbit_iff]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ billiardStep_shortHalfOrbit hα δ ht⟩
  rw [BilliardPoint.isRegular_iff]
  have hang := shortAngleSeq_mem_Ioo hα ht
  refine ⟨hang.1, hang.2, ?_⟩
  match t with
  | 0 =>
    simp only [shortHalfOrbit_pos, shortHalfOrbit_side, shortPosSeq_zero, shortSideSeq_zero,
      isoscelesBilliardGeom_sideLen_one]
    exact ⟨hxD.1.trans hδ.1, hδ.2⟩
  | 1 =>
    have hlt_s2 := sin_shortAngleSeq_two_div_one_lt_sideLen_two hα
    have h1_lt :
        shortPosSeq α δ 1 < Real.sin (shortAngleSeq α 2) / Real.sin (shortAngleSeq α 1) := by
      rw [shortPosSeq_one, shortAngleSeq_two, shortAngleSeq_one]
      exact div_lt_div_of_pos_right hprod_lt hsin1
    simp only [shortHalfOrbit_pos, shortHalfOrbit_side, shortSideSeq_one]
    refine ⟨?_, h1_lt.trans hlt_s2⟩
    rw [shortPosSeq_one]
    exact div_pos (mul_pos (sub_pos.mpr hδ.2) hsin0) hsin1
  | 2 =>
    simp only [shortHalfOrbit_pos, shortHalfOrbit_side, shortPosSeq_two, shortSideSeq_two,
      isoscelesBilliardGeom_sideLen_one]
    have hdiv_lt : (1 - δ) * Real.sin (inductionAngle α) /
        Real.sin (2 * α + inductionAngle α) < 1 := (div_lt_one hsin2).mpr hprod_lt
    have hdiv_pos : 0 < (1 - δ) * Real.sin (inductionAngle α) /
        Real.sin (2 * α + inductionAngle α) :=
      div_pos (mul_pos (sub_pos.mpr hδ.2) hsin0) hsin2
    exact ⟨by linarith, by linarith⟩
  | _ + 3 => omega

end ShortHalfOrbit

/-! ### Recurrent cylinder of length four and leg bounds -/

section CylinderFourOrbit

/-- Explicit length-`4` recurrent billiard orbit starting on the base at `[1, φ_*(α), δ]` for
`δ ∈ (discontinuityPoint α, 1)`. -/
noncomputable def cylinderFourOrbit (α δ : ℝ) (t : ℕ) : BilliardPoint :=
  if t ≤ 2 then shortHalfOrbit α δ t
  else ⟨billiardAdjSide (shortSideSeq (4 - t)), shortAngleSeq α (4 - t),
    (isoscelesBilliardGeom α).sideLen (billiardAdjSide (shortSideSeq (4 - t))) -
      shortPosSeq α (1 + discontinuityPoint α - δ) (4 - t)⟩

/-- Definitional unfolding of `Papers.arxiv_2406_17734.cylinderFourOrbit`. -/
theorem cylinderFourOrbit_def (α δ : ℝ) (t : ℕ) :
    cylinderFourOrbit α δ t =
      if t ≤ 2 then shortHalfOrbit α δ t
      else ⟨billiardAdjSide (shortSideSeq (4 - t)), shortAngleSeq α (4 - t),
        (isoscelesBilliardGeom α).sideLen (billiardAdjSide (shortSideSeq (4 - t))) -
          shortPosSeq α (1 + discontinuityPoint α - δ) (4 - t)⟩ := rfl

/-- Evaluation of `cylinderFourOrbit` for `t ≤ 2`. -/
theorem cylinderFourOrbit_of_le_two (α δ : ℝ) {t : ℕ} (ht : t ≤ 2) :
    cylinderFourOrbit α δ t = shortHalfOrbit α δ t := by
  rw [cylinderFourOrbit_def, ite_eq_left_iff]
  intro h; exact absurd ht h

/-- Side index of `cylinderFourOrbit` for `t ≤ 2`. -/
theorem cylinderFourOrbit_side_of_le_two (α δ : ℝ) {t : ℕ} (ht : t ≤ 2) :
    (cylinderFourOrbit α δ t).side = shortSideSeq t := by
  rw [cylinderFourOrbit_of_le_two α δ ht, shortHalfOrbit_side]

/-- Outgoing angle of `cylinderFourOrbit` for `t ≤ 2`. -/
theorem cylinderFourOrbit_angle_of_le_two (α δ : ℝ) {t : ℕ} (ht : t ≤ 2) :
    (cylinderFourOrbit α δ t).angle = shortAngleSeq α t := by
  rw [cylinderFourOrbit_of_le_two α δ ht, shortHalfOrbit_angle]

/-- Spatial coordinate of `cylinderFourOrbit` for `t ≤ 2`. -/
theorem cylinderFourOrbit_pos_of_le_two (α δ : ℝ) {t : ℕ} (ht : t ≤ 2) :
    (cylinderFourOrbit α δ t).pos = shortPosSeq α δ t := by
  rw [cylinderFourOrbit_of_le_two α δ ht, shortHalfOrbit_pos]

/-- Side index of `cylinderFourOrbit` for `3 ≤ t`. -/
theorem cylinderFourOrbit_side_of_three_le (α δ : ℝ) {t : ℕ} (ht : 3 ≤ t) :
    (cylinderFourOrbit α δ t).side = billiardAdjSide (shortSideSeq (4 - t)) := by
  have hn : ¬ t ≤ 2 := by omega
  rw [cylinderFourOrbit_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

/-- Outgoing angle of `cylinderFourOrbit` for `3 ≤ t`. -/
theorem cylinderFourOrbit_angle_of_three_le (α δ : ℝ) {t : ℕ} (ht : 3 ≤ t) :
    (cylinderFourOrbit α δ t).angle = shortAngleSeq α (4 - t) := by
  have hn : ¬ t ≤ 2 := by omega
  rw [cylinderFourOrbit_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

/-- Spatial coordinate of `cylinderFourOrbit` for `3 ≤ t`. -/
theorem cylinderFourOrbit_pos_of_three_le (α δ : ℝ) {t : ℕ} (ht : 3 ≤ t) :
    (cylinderFourOrbit α δ t).pos =
      (isoscelesBilliardGeom α).sideLen (billiardAdjSide (shortSideSeq (4 - t))) -
        shortPosSeq α (1 + discontinuityPoint α - δ) (4 - t) := by
  have hn : ¬ t ≤ 2 := by omega
  rw [cylinderFourOrbit_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]

@[simp, grind =] theorem cylinderFourOrbit_zero (α δ : ℝ) :
    cylinderFourOrbit α δ 0 = ⟨1, inductionAngle α, δ⟩ := by
  rw [cylinderFourOrbit_of_le_two α δ (by decide : 0 ≤ 2)]
  ext <;> simp

@[simp, grind =] theorem cylinderFourOrbit_four (α δ : ℝ) :
    cylinderFourOrbit α δ 4 = ⟨1, inductionAngle α, δ - discontinuityPoint α⟩ := by
  rw [cylinderFourOrbit_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  ext
  · simp
  · simp
  · dsimp only
    rw [show 4 - 4 = 0 from rfl, shortSideSeq_zero, billiardAdjSide_one,
      isoscelesBilliardGeom_sideLen_one, shortPosSeq_zero]
    ring

/-- For `α ∈ (α_*, 3π/10)` and `δ ∈ (discontinuityPoint α, 1)`, `cylinderFourOrbit α δ` is a
recurrent regular orbit of length `4` in `isoscelesBilliardGeom α`. -/
theorem isRecurrentRegularOrbit_cylinderFourOrbit {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (hδ : δ ∈ Ioo (discontinuityPoint α) 1) :
    IsRecurrentRegularOrbit (isoscelesBilliardGeom α) 4 (cylinderFourOrbit α δ) := by
  let δ' : ℝ := 1 + discontinuityPoint α - δ
  have hδ' : δ' ∈ Ioo (discontinuityPoint α) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have horb1 : IsFiniteRegularOrbit (isoscelesBilliardGeom α) 2 (shortHalfOrbit α δ) :=
    isFiniteRegularOrbit_shortHalfOrbit hα hδ
  have horb2 : IsFiniteRegularOrbit (isoscelesBilliardGeom α) 2 (shortHalfOrbit α δ') :=
    isFiniteRegularOrbit_shortHalfOrbit hα hδ'
  have hrev : IsFiniteRegularOrbit (isoscelesBilliardGeom α) 2
      (reverseSymmOrbit (isoscelesBilliardGeom α) 2 (shortHalfOrbit α δ')) :=
    isFiniteRegularOrbit_reverseSymmOrbit (isSymmetricTriBilliard_isoscelesBilliardGeom α) horb2
  have hsin0 : Real.sin (inductionAngle α) ≠ 0 := by
    simpa using shortAngleSeq_sin_ne_zero hα (by decide : 0 ≤ 2)
  have hsin2 : Real.sin (2 * α + inductionAngle α) ≠ 0 := by
    simpa using shortAngleSeq_sin_ne_zero hα (by decide : 2 ≤ 2)
  have hjoin : shortHalfOrbit α δ 2 =
      reverseSymmOrbit (isoscelesBilliardGeom α) 2 (shortHalfOrbit α δ') 0 := by
    rw [reverseSymmOrbit_apply]
    ext
    · simp
    · simp
    · simp only [shortHalfOrbit_pos, shortHalfOrbit_side, shortPosSeq_two,
        BilliardPoint.symmRev_pos, Nat.sub_zero, shortSideSeq_two,
        isoscelesBilliardGeom_sideLen_one]
      dsimp only [δ']
      rw [discontinuityPoint_def]
      field_simp [hsin0, hsin2]
      ring
  have happ := horb1.append hrev hjoin
  have heq : ∀ t ≤ 4, cylinderFourOrbit α δ t =
      (fun u ↦ if u ≤ 2 then shortHalfOrbit α δ u
        else reverseSymmOrbit (isoscelesBilliardGeom α) 2 (shortHalfOrbit α δ') (u - 2)) t := by
    intro t ht
    by_cases ht2 : t ≤ 2
    · rw [cylinderFourOrbit_of_le_two α δ ht2]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd ht2 h).symm
    · have ht3 : 3 ≤ t := by omega
      have hsub : 2 - (t - 2) = 4 - t := by omega
      dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht2), reverseSymmOrbit_apply, hsub]
      ext
      · rw [cylinderFourOrbit_side_of_three_le α δ ht3, BilliardPoint.symmRev_side,
          shortHalfOrbit_side]
      · rw [cylinderFourOrbit_angle_of_three_le α δ ht3, BilliardPoint.symmRev_angle,
          shortHalfOrbit_angle]
      · rw [cylinderFourOrbit_pos_of_three_le α δ ht3, BilliardPoint.symmRev_pos,
          shortHalfOrbit_side, shortHalfOrbit_pos,
          (isSymmetricTriBilliard_isoscelesBilliardGeom α).sideLen_adj]
  rw [isRecurrentRegularOrbit_iff]
  refine ⟨by decide, ?_, by simp, by simp⟩
  rw [isFiniteRegularOrbit_iff] at happ ⊢
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [heq t ht]
    exact happ.1 t ht
  · rw [heq t (by omega), heq (t + 1) (by omega)]
    exact happ.2 t ht

/-- First-return minimality of `cylinderFourOrbit α δ`: for `0 < t < 4`, the orbit never lands on
base side `1` at outgoing angle `inductionAngle α`. -/
theorem not_cylinderFourOrbit_base_inductionAngle {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) {t : ℕ} (ht0 : 0 < t) (ht4 : t < 4) :
    ¬ ((cylinderFourOrbit α δ t).side = 1 ∧
      (cylinderFourOrbit α δ t).angle = inductionAngle α) := by
  have hw : α ∈ Ioo (π / 4) (3 * π / 10) :=
    ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩
  have hα_pos : 0 < α := by linarith [hw.1, Real.pi_pos]
  rintro ⟨hs, ha⟩
  match t with
  | 0 => omega
  | 1 =>
    rw [cylinderFourOrbit_side_of_le_two α δ (by decide : 1 ≤ 2), shortSideSeq_one] at hs
    exact absurd hs (by decide)
  | 2 =>
    rw [cylinderFourOrbit_angle_of_le_two α δ (by decide : 2 ≤ 2), shortAngleSeq_two] at ha
    linarith
  | 3 =>
    rw [cylinderFourOrbit_side_of_three_le α δ (by decide : 3 ≤ 3), show 4 - 3 = 1 from rfl,
      shortSideSeq_one, billiardAdjSide_two] at hs
    exact absurd hs (by decide)
  | _ + 4 => omega

/-- Along `cylinderFourOrbit α δ` (`0 ≤ t ≤ 4`), any bounce on side `2` satisfies
`pos ≤ sin(shortAngleSeq α 2) / sin(shortAngleSeq α 1)`. -/
theorem cylinderFourOrbit_pos_le_of_side_two {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (hδ : δ ∈ Ioo (discontinuityPoint α) 1)
    {t : ℕ} (ht : t ≤ 4) (hs : (cylinderFourOrbit α δ t).side = 2) :
    (cylinderFourOrbit α δ t).pos ≤
      Real.sin (shortAngleSeq α 2) / Real.sin (shortAngleSeq α 1) := by
  match t with
  | 0 =>
    rw [cylinderFourOrbit_side_of_le_two α δ (by decide : 0 ≤ 2), shortSideSeq_zero] at hs
    exact absurd hs (by decide)
  | 1 =>
    rw [cylinderFourOrbit_pos_of_le_two α δ (by decide : 1 ≤ 2)]
    exact shortPosSeq_one_le_of_lt hα hδ.1
  | 2 =>
    rw [cylinderFourOrbit_side_of_le_two α δ (by decide : 2 ≤ 2), shortSideSeq_two] at hs
    exact absurd hs (by decide)
  | 3 =>
    rw [cylinderFourOrbit_side_of_three_le α δ (by decide : 3 ≤ 3), show 4 - 3 = 1 from rfl,
      shortSideSeq_one, billiardAdjSide_two] at hs
    exact absurd hs (by decide)
  | 4 =>
    rw [cylinderFourOrbit_side_of_three_le α δ (by decide : 3 ≤ 4), show 4 - 4 = 0 from rfl,
      shortSideSeq_zero, billiardAdjSide_one] at hs
    exact absurd hs (by decide)
  | _ + 5 => omega

/-- Along `cylinderFourOrbit α δ` (`0 ≤ t ≤ 4`), any bounce on side `3` satisfies
`s_3 - sin(shortAngleSeq α 2) / sin(shortAngleSeq α 1) ≤ pos`. -/
theorem cylinderFourOrbit_le_pos_of_side_three {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (hδ : δ ∈ Ioo (discontinuityPoint α) 1)
    {t : ℕ} (ht : t ≤ 4) (hs : (cylinderFourOrbit α δ t).side = 3) :
    (isoscelesBilliardGeom α).sideLen 3 -
        Real.sin (shortAngleSeq α 2) / Real.sin (shortAngleSeq α 1) ≤
      (cylinderFourOrbit α δ t).pos := by
  match t with
  | 0 =>
    rw [cylinderFourOrbit_side_of_le_two α δ (by decide : 0 ≤ 2), shortSideSeq_zero] at hs
    exact absurd hs (by decide)
  | 1 =>
    rw [cylinderFourOrbit_side_of_le_two α δ (by decide : 1 ≤ 2), shortSideSeq_one] at hs
    exact absurd hs (by decide)
  | 2 =>
    rw [cylinderFourOrbit_side_of_le_two α δ (by decide : 2 ≤ 2), shortSideSeq_two] at hs
    exact absurd hs (by decide)
  | 3 =>
    rw [cylinderFourOrbit_pos_of_three_le α δ (by decide : 3 ≤ 3), show 4 - 3 = 1 from rfl,
      shortSideSeq_one, billiardAdjSide_two_eq_three]
    have hxd' : discontinuityPoint α < 1 + discontinuityPoint α - δ := by linarith [hδ.2]
    linarith [shortPosSeq_one_le_of_lt hα hxd']
  | 4 =>
    rw [cylinderFourOrbit_side_of_three_le α δ (by decide : 3 ≤ 4), show 4 - 4 = 0 from rfl,
      shortSideSeq_zero, billiardAdjSide_one] at hs
    exact absurd hs (by decide)
  | _ + 5 => omega

end CylinderFourOrbit

end Papers.arxiv_2406_17734

end
