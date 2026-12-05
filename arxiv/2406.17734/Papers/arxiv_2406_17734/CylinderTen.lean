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

/-!
# Generalised Diagonal, Discontinuity Point, and Recurrent Cylinder of Length Ten

This module formalizes the length-5 generalised diagonal starting from `[1, \phi_*, 0]`, the
base discontinuity point `x_D`, the singular orbit at `x_D`, and the recurrent cylinder of length
10 on `(0, x_D)` for isosceles triangular billiards with base angle `\alpha` in
`(\alpha_*, 3\pi/10)`, following Sections 3.2 and 3.3 of
`ms_arxiv.tex` (`arXiv:2406.17734`).

## Main declarations

* **Generalised diagonal sequence**: `Papers.arxiv_2406_17734.diagSideSeq`,
  `Papers.arxiv_2406_17734.diagAngleSeq`,
  `Papers.arxiv_2406_17734.diagAngleSeq_mem_Ioo`,
  `Papers.arxiv_2406_17734.diagAngleSeq_sin_pos`,
  `Papers.arxiv_2406_17734.diagAngleSeq_sin_ne_zero`, `Papers.arxiv_2406_17734.diagPosSeq`,
  `Papers.arxiv_2406_17734.diagHalfOrbit`,
  `Papers.arxiv_2406_17734.billiardStep_diagHalfOrbit`,
  `Papers.arxiv_2406_17734.sin_diagAngleSeq_five_eq`,
  `Papers.arxiv_2406_17734.diagPosSeq_five_eq`, `Papers.arxiv_2406_17734.diagPosSeq_four_eq`,
  `Papers.arxiv_2406_17734.diagPosSeq_three_eq`,
  `Papers.arxiv_2406_17734.diagPosSeq_two_eq`,
  `Papers.arxiv_2406_17734.sin_diagAngleSeq_zero_lt`,
  `Papers.arxiv_2406_17734.sin_diagAngleSeq_zero_div_one_lt_sideLen`,
  `Papers.arxiv_2406_17734.sin_diagAngleSeq_five_div_two_lt_sideLen`,
  `Papers.arxiv_2406_17734.sin_diagAngleSeq_five_div_four_lt_sideLen`,
  `Papers.arxiv_2406_17734.diagPosSeq_zero_bounds`,
  `Papers.arxiv_2406_17734.isGeneralisedDiagonal_diagHalfOrbit_zero`.
* **Discontinuity point and half-orbit regularity**: `Papers.arxiv_2406_17734.discontinuityPoint`,
  `Papers.arxiv_2406_17734.discontinuityPoint_mem_Ioo`,
  `Papers.arxiv_2406_17734.discontinuityPoint_eq_sin_div`,
  `Papers.arxiv_2406_17734.discontinuityPoint_eq_one_sub_rotNum`,
  `Papers.arxiv_2406_17734.diagPosSeq_discontinuityPoint`,
  `Papers.arxiv_2406_17734.isFiniteBilliardOrbit_diagHalfOrbit_discontinuityPoint_two`,
  `Papers.arxiv_2406_17734.isFiniteBilliardOrbit_diagHalfOrbit_discontinuityPoint_five`,
  `Papers.arxiv_2406_17734.isSingularFiniteOrbit_diagHalfOrbit_discontinuityPoint`,
  `Papers.arxiv_2406_17734.not_isInfiniteRegularOrbit_at_discontinuityPoint`,
  `Papers.arxiv_2406_17734.isFiniteRegularOrbit_diagHalfOrbit`.
* **Recurrent cylinder of length 10**: `Papers.arxiv_2406_17734.cylinderTenOrbit`,
  `Papers.arxiv_2406_17734.cylinderTenOrbit_le_five`,
  `Papers.arxiv_2406_17734.cylinderTenOrbit_six_le`,
  `Papers.arxiv_2406_17734.cylinderTenOrbit_zero`,
  `Papers.arxiv_2406_17734.cylinderTenOrbit_ten`,
  `Papers.arxiv_2406_17734.isRecurrentRegularOrbit_cylinderTenOrbit`,
  `Papers.arxiv_2406_17734.not_cylinderTenOrbit_base_inductionAngle`,
  `Papers.arxiv_2406_17734.cylinderTenOrbit_maxLeg_lt_sideLen`,
  `Papers.arxiv_2406_17734.cylinderTenOrbit_pos_le_of_side_two`,
  `Papers.arxiv_2406_17734.cylinderTenOrbit_pos_ge_of_side_three`.

## Source correspondence

* Section 3.2 (`\label{subsec2}`, `ms_arxiv.tex`, lines 383–508):
  - Equations `\eqref{eq6}`, `\eqref{eq7}`, `\eqref{eq8}`: `Papers.arxiv_2406_17734.diagSideSeq`,
    `Papers.arxiv_2406_17734.diagAngleSeq`, `Papers.arxiv_2406_17734.diagPosSeq`,
    `Papers.arxiv_2406_17734.diagHalfOrbit`,
    `Papers.arxiv_2406_17734.billiardStep_diagHalfOrbit`.
  - Lemma 4: `Papers.arxiv_2406_17734.diagAngleSeq_mem_Ioo`.
  - Equations `\eqref{eq9}`, `\eqref{eq10}`: `Papers.arxiv_2406_17734.sin_diagAngleSeq_five_eq`,
    `Papers.arxiv_2406_17734.sin_diagAngleSeq_zero_lt`.
  - Lemma 5: `Papers.arxiv_2406_17734.diagPosSeq_zero_bounds` (where the text
    writes
    `s_{k_t}` for `s_{m_t}`, using `diagSideSeq t`).
  - Lemma 6: `Papers.arxiv_2406_17734.isGeneralisedDiagonal_diagHalfOrbit_zero`.
* Section 3.3 (`\label{subsec3}`, `ms_arxiv.tex`, lines 509–704) and Section 3.5 tip bounds
  (lines 813–836):
  - Equation `\eqref{eq11}` and Lemma 6a:
    `Papers.arxiv_2406_17734.discontinuityPoint`,
    `Papers.arxiv_2406_17734.discontinuityPoint_mem_Ioo`,
    `Papers.arxiv_2406_17734.discontinuityPoint_eq_sin_div`,
    `Papers.arxiv_2406_17734.discontinuityPoint_eq_one_sub_rotNum`.
  - Lemma 7: `Papers.arxiv_2406_17734.diagPosSeq_discontinuityPoint`,
    `Papers.arxiv_2406_17734.isSingularFiniteOrbit_diagHalfOrbit_discontinuityPoint`,
    `Papers.arxiv_2406_17734.not_isInfiniteRegularOrbit_at_discontinuityPoint`.
  - Lemma 8: `Papers.arxiv_2406_17734.isFiniteRegularOrbit_diagHalfOrbit`.
  - Proposition 1: `Papers.arxiv_2406_17734.cylinderTenOrbit`,
    `Papers.arxiv_2406_17734.isRecurrentRegularOrbit_cylinderTenOrbit`,
    `Papers.arxiv_2406_17734.cylinderTenOrbit_pos_le_of_side_two`,
    `Papers.arxiv_2406_17734.cylinderTenOrbit_pos_ge_of_side_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_17734

open Set Real

private lemma mem_wide_Ioo {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    α ∈ Ioo (π / 4) (3 * π / 10) :=
  ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩

private lemma cos_alpha_pos {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    0 < Real.cos α :=
  cos_pos_of_mem_Ioo (mem_wide_Ioo hα)

private lemma sin_alpha_pos {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    0 < Real.sin α := by
  have hw := mem_wide_Ioo hα
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.1, Real.pi_pos])
    (by linarith [hw.2, Real.pi_pos])

private lemma isEuclidean_isosceles {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    IsEuclideanTriBilliard (isoscelesBilliardGeom α) := by
  have hw := mem_wide_Ioo hα
  exact isEuclideanTriBilliard_isoscelesBilliardGeom (by linarith [hw.1, Real.pi_pos])
    (by linarith [hw.2, Real.pi_pos])

/-! ### Generalised diagonal sequence (Section 3.2) -/

section GeneralisedDiagonal

/-- Bouncing side sequence `(1, 2, 3, 1, 3, 1)` on `ZMod 3` for the generalised diagonal. -/
def diagSideSeq : ℕ → ZMod 3
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 1
  | 4 => 3
  | _ => 1

theorem diagSideSeq_def :
    diagSideSeq = fun
      | 0 => (1 : ZMod 3)
      | 1 => 2
      | 2 => 3
      | 3 => 1
      | 4 => 3
      | _ => 1 := rfl

@[simp, grind =] theorem diagSideSeq_zero : diagSideSeq 0 = 1 := rfl
@[simp, grind =] theorem diagSideSeq_one : diagSideSeq 1 = 2 := rfl
@[simp, grind =] theorem diagSideSeq_two : diagSideSeq 2 = 0 := rfl
@[simp, grind =] theorem diagSideSeq_three : diagSideSeq 3 = 1 := rfl
@[simp, grind =] theorem diagSideSeq_four : diagSideSeq 4 = 0 := rfl
@[simp, grind =] theorem diagSideSeq_five : diagSideSeq 5 = 1 := rfl

/-- Value of `diagSideSeq` at `t = 2` written with side label `3` (`3 = 0` in `ZMod 3`). -/
theorem diagSideSeq_two_eq_three : diagSideSeq 2 = 3 := rfl

/-- Value of `diagSideSeq` at `t = 4` written with side label `3` (`3 = 0` in `ZMod 3`). -/
theorem diagSideSeq_four_eq_three : diagSideSeq 4 = 3 := rfl

/-- Outgoing angle sequence `(\psi_t)_{0 \le t \le 5}` along the length-5 generalised diagonal. -/
noncomputable def diagAngleSeq (α : ℝ) : ℕ → ℝ
  | 0 => inductionAngle α
  | 1 => π - α - inductionAngle α
  | 2 => -π + 3 * α + inductionAngle α
  | 3 => 2 * π - 4 * α - inductionAngle α
  | 4 => -π + 5 * α + inductionAngle α
  | _ => 2 * π - 6 * α - inductionAngle α

theorem diagAngleSeq_def (α : ℝ) :
    diagAngleSeq α = fun
      | 0 => inductionAngle α
      | 1 => π - α - inductionAngle α
      | 2 => -π + 3 * α + inductionAngle α
      | 3 => 2 * π - 4 * α - inductionAngle α
      | 4 => -π + 5 * α + inductionAngle α
      | _ => 2 * π - 6 * α - inductionAngle α := rfl

@[simp, grind =] theorem diagAngleSeq_zero (α : ℝ) :
    diagAngleSeq α 0 = inductionAngle α := rfl
@[simp, grind =] theorem diagAngleSeq_one (α : ℝ) :
    diagAngleSeq α 1 = π - α - inductionAngle α := rfl
@[simp, grind =] theorem diagAngleSeq_two (α : ℝ) :
    diagAngleSeq α 2 = -π + 3 * α + inductionAngle α := rfl
@[simp, grind =] theorem diagAngleSeq_three (α : ℝ) :
    diagAngleSeq α 3 = 2 * π - 4 * α - inductionAngle α := rfl
@[simp, grind =] theorem diagAngleSeq_four (α : ℝ) :
    diagAngleSeq α 4 = -π + 5 * α + inductionAngle α := rfl
@[simp, grind =] theorem diagAngleSeq_five (α : ℝ) :
    diagAngleSeq α 5 = 2 * π - 6 * α - inductionAngle α := rfl

/-- Every angle `diagAngleSeq α t` for `0 ≤ t ≤ 5` lies in `(0, π)` when
`α ∈ (criticalBaseAngle, 3 * π / 10)`. -/
theorem diagAngleSeq_mem_Ioo {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    {t : ℕ} (ht : t ≤ 5) : diagAngleSeq α t ∈ Ioo 0 π := by
  have hw := mem_wide_Ioo hα
  have hb := inductionAngle_bounds hα
  have hpi := Real.pi_pos
  match t with
  | 0 => exact inductionAngle_mem_Ioo α
  | 1 => rw [diagAngleSeq_one]; exact ⟨by linarith, by linarith⟩
  | 2 => rw [diagAngleSeq_two]; exact ⟨by linarith, by linarith⟩
  | 3 => rw [diagAngleSeq_three]; exact ⟨by linarith, by linarith⟩
  | 4 => rw [diagAngleSeq_four]; exact ⟨by linarith, by linarith⟩
  | 5 => rw [diagAngleSeq_five]; exact ⟨by linarith, by linarith⟩
  | n + 6 => exact absurd ht (by omega)

/-- Division guard: `0 < sin (diagAngleSeq α t)` for `t ≤ 5` and
`α ∈ (criticalBaseAngle, 3 * π / 10)`. -/
theorem diagAngleSeq_sin_pos {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    {t : ℕ} (ht : t ≤ 5) : 0 < Real.sin (diagAngleSeq α t) :=
  Real.sin_pos_of_mem_Ioo (diagAngleSeq_mem_Ioo hα ht)

/-- Division guard: `sin (diagAngleSeq α t) ≠ 0` for `t ≤ 5` and
`α ∈ (criticalBaseAngle, 3 * π / 10)`. -/
theorem diagAngleSeq_sin_ne_zero {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    {t : ℕ} (ht : t ≤ 5) : Real.sin (diagAngleSeq α t) ≠ 0 :=
  (diagAngleSeq_sin_pos hα ht).ne'

/-- Explicit spatial coordinates `(\xi_t(\delta))_{0 \le t \le 5}` parameterized by the initial
base coordinate `\delta`. -/
noncomputable def diagPosSeq (α δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | 1 => ((isoscelesBilliardGeom α).sideLen 1 - δ) *
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1)
  | 2 => (isoscelesBilliardGeom α).sideLen 2 *
      Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 2) -
      ((isoscelesBilliardGeom α).sideLen 1 - δ) *
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 2)
  | 3 => (isoscelesBilliardGeom α).sideLen 3 *
      Real.sin (diagAngleSeq α 2) / Real.sin (diagAngleSeq α 3) -
      (isoscelesBilliardGeom α).sideLen 2 *
      Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 3) +
      ((isoscelesBilliardGeom α).sideLen 1 - δ) *
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 3)
  | 4 => (isoscelesBilliardGeom α).sideLen 3 -
      (isoscelesBilliardGeom α).sideLen 3 *
      Real.sin (diagAngleSeq α 2) / Real.sin (diagAngleSeq α 4) +
      (isoscelesBilliardGeom α).sideLen 2 *
      Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 4) -
      ((isoscelesBilliardGeom α).sideLen 1 - δ) *
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 4)
  | _ => (isoscelesBilliardGeom α).sideLen 3 *
      Real.sin (diagAngleSeq α 2) / Real.sin (diagAngleSeq α 5) -
      (isoscelesBilliardGeom α).sideLen 2 *
      Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 5) +
      ((isoscelesBilliardGeom α).sideLen 1 - δ) *
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 5)

theorem diagPosSeq_def (α δ : ℝ) :
    diagPosSeq α δ = fun
      | 0 => δ
      | 1 => ((isoscelesBilliardGeom α).sideLen 1 - δ) *
          Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1)
      | 2 => (isoscelesBilliardGeom α).sideLen 2 *
          Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 2) -
          ((isoscelesBilliardGeom α).sideLen 1 - δ) *
          Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 2)
      | 3 => (isoscelesBilliardGeom α).sideLen 3 *
          Real.sin (diagAngleSeq α 2) / Real.sin (diagAngleSeq α 3) -
          (isoscelesBilliardGeom α).sideLen 2 *
          Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 3) +
          ((isoscelesBilliardGeom α).sideLen 1 - δ) *
          Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 3)
      | 4 => (isoscelesBilliardGeom α).sideLen 3 -
          (isoscelesBilliardGeom α).sideLen 3 *
          Real.sin (diagAngleSeq α 2) / Real.sin (diagAngleSeq α 4) +
          (isoscelesBilliardGeom α).sideLen 2 *
          Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 4) -
          ((isoscelesBilliardGeom α).sideLen 1 - δ) *
          Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 4)
      | _ => (isoscelesBilliardGeom α).sideLen 3 *
          Real.sin (diagAngleSeq α 2) / Real.sin (diagAngleSeq α 5) -
          (isoscelesBilliardGeom α).sideLen 2 *
          Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 5) +
          ((isoscelesBilliardGeom α).sideLen 1 - δ) *
          Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 5) := rfl

@[simp] theorem diagPosSeq_zero (α δ : ℝ) : diagPosSeq α δ 0 = δ := rfl
@[simp] theorem diagPosSeq_one (α δ : ℝ) :
    diagPosSeq α δ 1 = ((isoscelesBilliardGeom α).sideLen 1 - δ) *
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1) := rfl
@[simp] theorem diagPosSeq_two (α δ : ℝ) :
    diagPosSeq α δ 2 = (isoscelesBilliardGeom α).sideLen 2 *
      Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 2) -
      ((isoscelesBilliardGeom α).sideLen 1 - δ) *
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 2) := rfl
@[simp] theorem diagPosSeq_three (α δ : ℝ) :
    diagPosSeq α δ 3 = (isoscelesBilliardGeom α).sideLen 3 *
      Real.sin (diagAngleSeq α 2) / Real.sin (diagAngleSeq α 3) -
      (isoscelesBilliardGeom α).sideLen 2 *
      Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 3) +
      ((isoscelesBilliardGeom α).sideLen 1 - δ) *
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 3) := rfl
@[simp] theorem diagPosSeq_four (α δ : ℝ) :
    diagPosSeq α δ 4 = (isoscelesBilliardGeom α).sideLen 3 -
      (isoscelesBilliardGeom α).sideLen 3 *
      Real.sin (diagAngleSeq α 2) / Real.sin (diagAngleSeq α 4) +
      (isoscelesBilliardGeom α).sideLen 2 *
      Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 4) -
      ((isoscelesBilliardGeom α).sideLen 1 - δ) *
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 4) := rfl
@[simp] theorem diagPosSeq_five (α δ : ℝ) :
    diagPosSeq α δ 5 = (isoscelesBilliardGeom α).sideLen 3 *
      Real.sin (diagAngleSeq α 2) / Real.sin (diagAngleSeq α 5) -
      (isoscelesBilliardGeom α).sideLen 2 *
      Real.sin (diagAngleSeq α 1) / Real.sin (diagAngleSeq α 5) +
      ((isoscelesBilliardGeom α).sideLen 1 - δ) *
      Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 5) := rfl

/-- Length-5 phase-space orbit candidate `[diagSideSeq t, diagAngleSeq α t, diagPosSeq α δ t]`. -/
noncomputable def diagHalfOrbit (α δ : ℝ) (t : ℕ) : BilliardPoint :=
  ⟨diagSideSeq t, diagAngleSeq α t, diagPosSeq α δ t⟩

theorem diagHalfOrbit_def (α δ : ℝ) (t : ℕ) :
    diagHalfOrbit α δ t = ⟨diagSideSeq t, diagAngleSeq α t, diagPosSeq α δ t⟩ := rfl

@[simp, grind =] theorem diagHalfOrbit_side (α δ : ℝ) (t : ℕ) :
    (diagHalfOrbit α δ t).side = diagSideSeq t := rfl
@[simp, grind =] theorem diagHalfOrbit_angle (α δ : ℝ) (t : ℕ) :
    (diagHalfOrbit α δ t).angle = diagAngleSeq α t := rfl
@[simp, grind =] theorem diagHalfOrbit_pos (α δ : ℝ) (t : ℕ) :
    (diagHalfOrbit α δ t).pos = diagPosSeq α δ t := rfl

/-- The sequence `diagHalfOrbit α δ` obeys the formal billiard transition equations for every
step `0 ≤ t < 5` (`t = 0, 1, 2, 4` counter-clockwise; `t = 3` clockwise). -/
theorem billiardStep_diagHalfOrbit {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10))
    (δ : ℝ) {t : ℕ} (ht : t < 5) :
    BilliardStep (isoscelesBilliardGeom α) (diagHalfOrbit α δ t) (diagHalfOrbit α δ (t + 1)) := by
  have hcos : Real.cos α ≠ 0 := (cos_alpha_pos hα).ne'
  have hs1 := diagAngleSeq_sin_ne_zero hα (by omega : 1 ≤ 5)
  have hs2 := diagAngleSeq_sin_ne_zero hα (by omega : 2 ≤ 5)
  have hs3 := diagAngleSeq_sin_ne_zero hα (by omega : 3 ≤ 5)
  have hs4 := diagAngleSeq_sin_ne_zero hα (by omega : 4 ≤ 5)
  match t with
  | 0 =>
    left; refine ⟨?_, ?_, ?_⟩
    · simp only [Nat.zero_add, diagHalfOrbit_side, diagSideSeq_zero, diagSideSeq_one]; decide
    · simp only [Nat.zero_add, diagHalfOrbit_angle, diagAngleSeq_one, diagAngleSeq_zero,
        diagHalfOrbit_side, diagSideSeq_zero, show (1 - 1 : ZMod 3) = 0 from rfl,
        isoscelesBilliardGeom_innerAngle_zero]; ring
    · simp
  | 1 =>
    left; refine ⟨?_, ?_, ?_⟩
    · simp only [Nat.reduceAdd, diagHalfOrbit_side, diagSideSeq_one, diagSideSeq_two]; decide
    · simp only [Nat.reduceAdd, diagHalfOrbit_angle, diagAngleSeq_two, diagAngleSeq_one,
        diagHalfOrbit_side, diagSideSeq_one, show (2 - 1 : ZMod 3) = 1 from rfl,
        isoscelesBilliardGeom_innerAngle_one]; ring
    · simp only [Nat.reduceAdd, diagHalfOrbit_pos, diagPosSeq_two, diagPosSeq_one,
        diagHalfOrbit_side, diagSideSeq_one, diagHalfOrbit_angle]
      field_simp [hs1]
  | 2 =>
    left; refine ⟨?_, ?_, ?_⟩
    · simp only [Nat.reduceAdd, diagHalfOrbit_side, diagSideSeq_two, diagSideSeq_three]; decide
    · simp only [Nat.reduceAdd, diagHalfOrbit_angle, diagAngleSeq_three, diagAngleSeq_two,
        diagHalfOrbit_side, diagSideSeq_two, show (0 - 1 : ZMod 3) = 2 from rfl,
        isoscelesBilliardGeom_innerAngle_two]; ring
    · simp only [Nat.reduceAdd, diagHalfOrbit_pos, diagPosSeq_three, diagPosSeq_two,
        diagHalfOrbit_side, diagSideSeq_two, diagHalfOrbit_angle,
        isoscelesBilliardGeom_sideLen_three, isoscelesBilliardGeom_sideLen_zero,
        isoscelesBilliardGeom_sideLen_two]
      field_simp [hs2, hcos]
      ring
  | 3 =>
    right; refine ⟨?_, ?_, ?_⟩
    · simp only [Nat.reduceAdd, diagHalfOrbit_side, diagSideSeq_three, diagSideSeq_four]; decide
    · simp only [Nat.reduceAdd, diagHalfOrbit_angle, diagAngleSeq_four, diagAngleSeq_three,
        diagHalfOrbit_side, diagSideSeq_three, show (1 + 1 : ZMod 3) = 2 from rfl,
        isoscelesBilliardGeom_innerAngle_two]; ring
    · simp only [Nat.reduceAdd, diagHalfOrbit_pos, diagPosSeq_four, diagPosSeq_three,
        diagHalfOrbit_side, diagSideSeq_four, isoscelesBilliardGeom_sideLen_three,
        isoscelesBilliardGeom_sideLen_zero, isoscelesBilliardGeom_sideLen_two,
        isoscelesBilliardGeom_sideLen_one, diagHalfOrbit_angle]
      field_simp [hs3, hcos]
      ring
  | 4 =>
    left; refine ⟨?_, ?_, ?_⟩
    · simp only [Nat.reduceAdd, diagHalfOrbit_side, diagSideSeq_four, diagSideSeq_five]; decide
    · simp only [Nat.reduceAdd, diagHalfOrbit_angle, diagAngleSeq_five, diagAngleSeq_four,
        diagHalfOrbit_side, diagSideSeq_four, show (0 - 1 : ZMod 3) = 2 from rfl,
        isoscelesBilliardGeom_innerAngle_two]; ring
    · simp only [Nat.reduceAdd, diagHalfOrbit_pos, diagPosSeq_five, diagPosSeq_four,
        diagHalfOrbit_side, diagSideSeq_four, isoscelesBilliardGeom_sideLen_three,
        isoscelesBilliardGeom_sideLen_zero, isoscelesBilliardGeom_sideLen_two,
        diagHalfOrbit_angle]
      field_simp [hs4, hcos]
      ring
  | n + 5 => exact absurd ht (by omega)

/-- Trigonometric recurrence identity along the generalised diagonal:
`sin ψ_5 = s_3 sin ψ_2 - s_2 sin ψ_1 + s_1 sin ψ_0`. -/
theorem sin_diagAngleSeq_five_eq {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    Real.sin (diagAngleSeq α 5) =
      (isoscelesBilliardGeom α).sideLen 3 * Real.sin (diagAngleSeq α 2) -
        (isoscelesBilliardGeom α).sideLen 2 * Real.sin (diagAngleSeq α 1) +
        (isoscelesBilliardGeom α).sideLen 1 * Real.sin (diagAngleSeq α 0) := by
  have hw := mem_wide_Ioo hα
  have hcos : Real.cos α ≠ 0 := (cos_alpha_pos hα).ne'
  have h0 : Real.sin (6 * α + inductionAngle α) - Real.sin (2 * α + inductionAngle α) +
      Real.sin (inductionAngle α) = 0 := by
    simpa [inductionAngleEqFn_def] using inductionAngleEqFn_inductionAngle (Ioo_subset_Icc_self hw)
  have hs5 : Real.sin (diagAngleSeq α 5) = -Real.sin (6 * α + inductionAngle α) := by
    rw [diagAngleSeq_five, show 2 * π - 6 * α - inductionAngle α =
      -(6 * α + inductionAngle α) + 2 * π by ring, Real.sin_add_two_pi, Real.sin_neg]
  have hs2 : Real.sin (diagAngleSeq α 2) = -Real.sin (3 * α + inductionAngle α) := by
    rw [diagAngleSeq_two, show -π + 3 * α + inductionAngle α =
      (3 * α + inductionAngle α) - π by ring, Real.sin_sub_pi]
  have hs1 : Real.sin (diagAngleSeq α 1) = Real.sin (α + inductionAngle α) := by
    rw [diagAngleSeq_one, show π - α - inductionAngle α = π - (α + inductionAngle α) by ring,
      Real.sin_pi_sub]
  have hsum : Real.sin (3 * α + inductionAngle α) + Real.sin (α + inductionAngle α) =
      2 * Real.cos α * Real.sin (2 * α + inductionAngle α) := by
    calc Real.sin (3 * α + inductionAngle α) + Real.sin (α + inductionAngle α)
      _ = Real.sin ((2 * α + inductionAngle α) + α) +
            Real.sin ((2 * α + inductionAngle α) - α) := by ring_nf
      _ = 2 * Real.cos α * Real.sin (2 * α + inductionAngle α) := by
          rw [Real.sin_add, Real.sin_sub]; ring
  have hs3_eq : 2 * Real.cos α * (isoscelesBilliardGeom α).sideLen 3 = 1 := by
    rw [isoscelesBilliardGeom_sideLen_three]; field_simp [hcos]
  have hs2_eq : 2 * Real.cos α * (isoscelesBilliardGeom α).sideLen 2 = 1 := by
    rw [isoscelesBilliardGeom_sideLen_two]; field_simp [hcos]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hcos)
  calc 2 * Real.cos α * Real.sin (diagAngleSeq α 5)
    _ = -2 * Real.cos α * Real.sin (6 * α + inductionAngle α) := by rw [hs5]; ring
    _ = -Real.sin (3 * α + inductionAngle α) - Real.sin (α + inductionAngle α) +
          2 * Real.cos α * Real.sin (inductionAngle α) := by
        linear_combination hsum - 2 * Real.cos α * h0
    _ = 1 * Real.sin (diagAngleSeq α 2) - 1 * Real.sin (diagAngleSeq α 1) +
          2 * Real.cos α * ((isoscelesBilliardGeom α).sideLen 1 *
            Real.sin (diagAngleSeq α 0)) := by
        rw [hs2, hs1, diagAngleSeq_zero, isoscelesBilliardGeom_sideLen_one]; ring
    _ = 2 * Real.cos α * ((isoscelesBilliardGeom α).sideLen 3 * Real.sin (diagAngleSeq α 2) -
          (isoscelesBilliardGeom α).sideLen 2 * Real.sin (diagAngleSeq α 1) +
          (isoscelesBilliardGeom α).sideLen 1 * Real.sin (diagAngleSeq α 0)) := by
        linear_combination -(Real.sin (diagAngleSeq α 2) * hs3_eq) +
          Real.sin (diagAngleSeq α 1) * hs2_eq

/-- Simplified affine formula for `diagPosSeq α δ 5`. -/
theorem diagPosSeq_five_eq {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (δ : ℝ) :
    diagPosSeq α δ 5 =
      1 - δ * Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 5) := by
  have hs5 : Real.sin (diagAngleSeq α 5) ≠ 0 := diagAngleSeq_sin_ne_zero hα (by omega)
  have hid := sin_diagAngleSeq_five_eq hα
  rw [isoscelesBilliardGeom_sideLen_one] at hid
  rw [diagPosSeq_five, isoscelesBilliardGeom_sideLen_one]
  field_simp [hs5]
  linarith

/-- Simplified affine formula for `diagPosSeq α δ 4` in terms of `diagPosSeq α δ 5`. -/
theorem diagPosSeq_four_eq {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (δ : ℝ) :
    diagPosSeq α δ 4 = (isoscelesBilliardGeom α).sideLen 3 -
      diagPosSeq α δ 5 * Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4) := by
  have hs5 : Real.sin (diagAngleSeq α 5) ≠ 0 := diagAngleSeq_sin_ne_zero hα (by omega)
  have hs4 : Real.sin (diagAngleSeq α 4) ≠ 0 := diagAngleSeq_sin_ne_zero hα (by omega)
  rw [diagPosSeq_four, diagPosSeq_five]
  field_simp [hs5, hs4]
  ring

/-- Simplified affine formula for `diagPosSeq α δ 3` in terms of `diagPosSeq α δ 5`. -/
theorem diagPosSeq_three_eq {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (δ : ℝ) :
    diagPosSeq α δ 3 =
      diagPosSeq α δ 5 * Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 3) := by
  have hs5 : Real.sin (diagAngleSeq α 5) ≠ 0 := diagAngleSeq_sin_ne_zero hα (by omega)
  have hs3 : Real.sin (diagAngleSeq α 3) ≠ 0 := diagAngleSeq_sin_ne_zero hα (by omega)
  rw [diagPosSeq_three, diagPosSeq_five]
  field_simp [hs5, hs3]

/-- Simplified affine formula for `diagPosSeq α δ 2` in terms of `diagPosSeq α δ 5`. -/
theorem diagPosSeq_two_eq {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (δ : ℝ) :
    diagPosSeq α δ 2 = (isoscelesBilliardGeom α).sideLen 3 -
      diagPosSeq α δ 5 * Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2) := by
  have hs5 : Real.sin (diagAngleSeq α 5) ≠ 0 := diagAngleSeq_sin_ne_zero hα (by omega)
  have hs2 : Real.sin (diagAngleSeq α 2) ≠ 0 := diagAngleSeq_sin_ne_zero hα (by omega)
  rw [diagPosSeq_two, diagPosSeq_five, isoscelesBilliardGeom_sideLen_three,
    isoscelesBilliardGeom_sideLen_two]
  field_simp [hs5, hs2]
  ring

/-- Strict inequality `sin ψ_0 < s_2 * sin ψ_1` for `α ∈ (criticalBaseAngle, 3 * π / 10)`. -/
theorem sin_diagAngleSeq_zero_lt {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    Real.sin (diagAngleSeq α 0) <
      (isoscelesBilliardGeom α).sideLen 2 * Real.sin (diagAngleSeq α 1) := by
  have hw := mem_wide_Ioo hα
  have hb := inductionAngle_bounds hα
  have hcos : 0 < Real.cos α := cos_alpha_pos hα
  have hsin_diff : 0 < Real.sin (α - inductionAngle α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hw.2, Real.pi_pos])
  have hid : Real.sin (diagAngleSeq α 1) - 2 * Real.cos α * Real.sin (diagAngleSeq α 0) =
      Real.sin (α - inductionAngle α) := by
    rw [diagAngleSeq_one, diagAngleSeq_zero,
      show π - α - inductionAngle α = π - (α + inductionAngle α) by ring,
      Real.sin_pi_sub, Real.sin_add, Real.sin_sub]
    ring
  rw [isoscelesBilliardGeom_sideLen_two, div_mul_eq_mul_div, one_mul]
  exact (lt_div_iff₀ (by positivity)).mpr (by linarith)

/-- Tip-gap inequality `sin ψ_0 / sin ψ_1 < s_2`. -/
theorem sin_diagAngleSeq_zero_div_one_lt_sideLen {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1) <
      (isoscelesBilliardGeom α).sideLen 2 :=
  (div_lt_iff₀ (diagAngleSeq_sin_pos hα (by omega))).mpr (sin_diagAngleSeq_zero_lt hα)

/-- Tip-gap inequality `sin ψ_5 / sin ψ_2 < s_2`. -/
theorem sin_diagAngleSeq_five_div_two_lt_sideLen {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2) <
      (isoscelesBilliardGeom α).sideLen 2 := by
  have hs2 := diagAngleSeq_sin_pos hα (by omega : 2 ≤ 5)
  have h01 := sin_diagAngleSeq_zero_lt hα
  have hid := sin_diagAngleSeq_five_eq hα
  rw [isoscelesBilliardGeom_sideLen_one, one_mul, isoscelesBilliardGeom_sideLen_three,
    ← isoscelesBilliardGeom_sideLen_two] at hid
  rw [div_lt_iff₀ hs2]
  linarith

/-- Tip-gap inequality `sin ψ_5 / sin ψ_4 < s_2`. -/
theorem sin_diagAngleSeq_five_div_four_lt_sideLen {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4) <
      (isoscelesBilliardGeom α).sideLen 2 := by
  have hw := mem_wide_Ioo hα
  have hb := inductionAngle_bounds hα
  have hcos : 0 < Real.cos α := cos_alpha_pos hα
  have hs4 := diagAngleSeq_sin_pos hα (by omega : 4 ≤ 5)
  have hsin7 : 0 < Real.sin (7 * α + inductionAngle α) := by
    rw [show Real.sin (7 * α + inductionAngle α) = Real.sin (7 * α + inductionAngle α - 2 * π) by
      rw [← Real.sin_add_two_pi (7 * α + inductionAngle α - 2 * π), sub_add_cancel]]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hw.2, Real.pi_pos])
  have hid : Real.sin (diagAngleSeq α 4) - 2 * Real.cos α * Real.sin (diagAngleSeq α 5) =
      Real.sin (7 * α + inductionAngle α) := by
    rw [diagAngleSeq_four, diagAngleSeq_five,
      show -π + 5 * α + inductionAngle α = (5 * α + inductionAngle α) - π by ring,
      show 2 * π - 6 * α - inductionAngle α = -(6 * α + inductionAngle α) + 2 * π by ring,
      Real.sin_sub_pi, Real.sin_add_two_pi, Real.sin_neg]
    have h75 : Real.sin (7 * α + inductionAngle α) + Real.sin (5 * α + inductionAngle α) =
        2 * Real.cos α * Real.sin (6 * α + inductionAngle α) := by
      rw [show 7 * α + inductionAngle α = (6 * α + inductionAngle α) + α by ring,
        show 5 * α + inductionAngle α = (6 * α + inductionAngle α) - α by ring,
        Real.sin_add, Real.sin_sub]
      ring
    linarith
  rw [isoscelesBilliardGeom_sideLen_two, div_lt_iff₀ hs4, div_mul_eq_mul_div,
    lt_div_iff₀ (by positivity)]
  linarith

private lemma sin_diagAngleSeq_five_lt_three {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    Real.sin (diagAngleSeq α 5) < Real.sin (diagAngleSeq α 3) := by
  have hpos : 0 < 2 * Real.sin α * Real.cos (5 * α + inductionAngle α) :=
    mul_pos (mul_pos two_pos (sin_alpha_pos hα)) (cos_five_mul_add_inductionAngle_pos hα)
  have hid : Real.sin (diagAngleSeq α 3) - Real.sin (diagAngleSeq α 5) =
      2 * Real.sin α * Real.cos (5 * α + inductionAngle α) := by
    calc Real.sin (diagAngleSeq α 3) - Real.sin (diagAngleSeq α 5)
      _ = Real.sin (-(4 * α + inductionAngle α) + 2 * π) -
            Real.sin (-(6 * α + inductionAngle α) + 2 * π) := by
          rw [diagAngleSeq_three, diagAngleSeq_five]; ring_nf
      _ = Real.sin ((5 * α + inductionAngle α) + α) -
            Real.sin ((5 * α + inductionAngle α) - α) := by
          rw [Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_neg, Real.sin_neg]; ring_nf
      _ = 2 * Real.sin α * Real.cos (5 * α + inductionAngle α) := by
          rw [Real.sin_add, Real.sin_sub]; ring
  linarith

/-- At `δ = 0`, `diagPosSeq α 0` starts at `0`, ends at `1`, and remains strictly inside
`(0, sideLen (diagSideSeq t))` for all intermediate steps `1 ≤ t ≤ 4`. -/
theorem diagPosSeq_zero_bounds {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    diagPosSeq α 0 0 = 0 ∧ diagPosSeq α 0 5 = 1 ∧
      ∀ t, 1 ≤ t → t ≤ 4 →
        0 < diagPosSeq α 0 t ∧
          diagPosSeq α 0 t < (isoscelesBilliardGeom α).sideLen (diagSideSeq t) := by
  have hs0 := diagAngleSeq_sin_pos hα (by omega : 0 ≤ 5)
  have hs1 := diagAngleSeq_sin_pos hα (by omega : 1 ≤ 5)
  have hs2 := diagAngleSeq_sin_pos hα (by omega : 2 ≤ 5)
  have hs3 := diagAngleSeq_sin_pos hα (by omega : 3 ≤ 5)
  have hs4 := diagAngleSeq_sin_pos hα (by omega : 4 ≤ 5)
  have hs5 := diagAngleSeq_sin_pos hα (by omega : 5 ≤ 5)
  have h5 : diagPosSeq α 0 5 = 1 := by simp [diagPosSeq_five_eq hα 0]
  refine ⟨rfl, h5, fun t ht1 ht4 ↦ ?_⟩
  match t with
  | 0 => exact absurd ht1 (by omega)
  | 1 =>
    rw [diagSideSeq_one, diagPosSeq_one, isoscelesBilliardGeom_sideLen_one, sub_zero, one_mul]
    exact ⟨div_pos hs0 hs1, sin_diagAngleSeq_zero_div_one_lt_sideLen hα⟩
  | 2 =>
    rw [diagSideSeq_two_eq_three, diagPosSeq_two_eq hα 0, h5, one_mul]
    have hlt := sin_diagAngleSeq_five_div_two_lt_sideLen hα
    rw [isoscelesBilliardGeom_sideLen_two, ← isoscelesBilliardGeom_sideLen_three] at hlt
    exact ⟨sub_pos.mpr hlt, sub_lt_self _ (div_pos hs5 hs2)⟩
  | 3 =>
    rw [diagSideSeq_three, diagPosSeq_three_eq hα 0, h5, one_mul,
      isoscelesBilliardGeom_sideLen_one]
    exact ⟨div_pos hs5 hs3, (div_lt_one hs3).mpr (sin_diagAngleSeq_five_lt_three hα)⟩
  | 4 =>
    rw [diagSideSeq_four_eq_three, diagPosSeq_four_eq hα 0, h5, one_mul]
    have hlt := sin_diagAngleSeq_five_div_four_lt_sideLen hα
    rw [isoscelesBilliardGeom_sideLen_two, ← isoscelesBilliardGeom_sideLen_three] at hlt
    exact ⟨sub_pos.mpr hlt, sub_lt_self _ (div_pos hs5 hs4)⟩
  | n + 5 => exact absurd ht4 (by omega)

/-- At `δ = 0`, the length-5 sequence `diagHalfOrbit α 0` forms a generalised diagonal of
`isoscelesBilliardGeom α`. -/
theorem isGeneralisedDiagonal_diagHalfOrbit_zero {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    IsGeneralisedDiagonal (isoscelesBilliardGeom α) 5 (diagHalfOrbit α 0) := by
  have hG := isEuclidean_isosceles hα
  have hb := diagPosSeq_zero_bounds hα
  rw [isGeneralisedDiagonal_iff]
  refine ⟨by decide, ⟨fun t ht ↦ ?_, fun t ht ↦ billiardStep_diagHalfOrbit hα 0 ht⟩, ?_, ?_, ?_⟩
  · rw [BilliardPoint.inPhaseClosure_iff, diagHalfOrbit_angle, diagHalfOrbit_pos,
      diagHalfOrbit_side]
    refine ⟨(diagAngleSeq_mem_Ioo hα ht).1, (diagAngleSeq_mem_Ioo hα ht).2, ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht0
    · exact ⟨by simp [hb.1], (hG.sideLen_pos _).le.trans' (by simp [hb.1])⟩
    · rcases lt_or_eq_of_le ht with ht5 | rfl
      · have hm := hb.2.2 t ht0 (Nat.lt_succ_iff.mp ht5)
        exact ⟨hm.1.le, hm.2.le⟩
      · simp [hb.2.1]
  · rw [BilliardPoint.isSingular_iff, diagHalfOrbit_pos, hb.1]
    exact Or.inl rfl
  · rw [BilliardPoint.isSingular_iff, diagHalfOrbit_pos, diagHalfOrbit_side, diagSideSeq_five,
      hb.2.1, isoscelesBilliardGeom_sideLen_one]
    exact Or.inr rfl
  · intro t ht0 ht5
    rw [BilliardPoint.isRegular_iff, diagHalfOrbit_angle, diagHalfOrbit_pos, diagHalfOrbit_side]
    have hm := hb.2.2 t ht0 (Nat.lt_succ_iff.mp ht5)
    exact ⟨(diagAngleSeq_mem_Ioo hα ht5.le).1, (diagAngleSeq_mem_Ioo hα ht5.le).2, hm.1, hm.2⟩

end GeneralisedDiagonal

/-! ### Discontinuity point and recurrent cylinder of length ten (Section 3.3) -/

section CylinderTen

/-- Base discontinuity coordinate `x_D = 1 - sin(2\alpha + \phi_*) / sin(\phi_*)`. -/
noncomputable def discontinuityPoint (α : ℝ) : ℝ :=
  1 - Real.sin (2 * α + inductionAngle α) / Real.sin (inductionAngle α)

theorem discontinuityPoint_def (α : ℝ) :
    discontinuityPoint α =
      1 - Real.sin (2 * α + inductionAngle α) / Real.sin (inductionAngle α) := rfl

/-- Ratio identity `x_D = sin \psi_5 / sin \psi_0` for `α ∈ (criticalBaseAngle, 3 * π / 10)`. -/
theorem discontinuityPoint_eq_sin_div {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    discontinuityPoint α = Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 0) := by
  have hw := mem_wide_Ioo hα
  have h0 : Real.sin (6 * α + inductionAngle α) - Real.sin (2 * α + inductionAngle α) +
      Real.sin (inductionAngle α) = 0 := by
    simpa [inductionAngleEqFn_def] using inductionAngleEqFn_inductionAngle (Ioo_subset_Icc_self hw)
  have hs5 : Real.sin (diagAngleSeq α 5) = -Real.sin (6 * α + inductionAngle α) := by
    rw [diagAngleSeq_five, show 2 * π - 6 * α - inductionAngle α =
      -(6 * α + inductionAngle α) + 2 * π by ring, Real.sin_add_two_pi, Real.sin_neg]
  have hsinφ : Real.sin (inductionAngle α) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo (inductionAngle_mem_Ioo α)).ne'
  have hsub : Real.sin (inductionAngle α) - Real.sin (2 * α + inductionAngle α) =
      Real.sin (diagAngleSeq α 5) := by linarith
  rw [discontinuityPoint_def, one_sub_div hsinφ, hsub, diagAngleSeq_zero]

/-- For `α ∈ (criticalBaseAngle, 3 * π / 10)`, `discontinuityPoint α` lies in `(0, 1)`. -/
theorem discontinuityPoint_mem_Ioo {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    discontinuityPoint α ∈ Ioo 0 1 := by
  have hw := mem_wide_Ioo hα
  have hb := inductionAngle_bounds hα
  have hpos : 0 < discontinuityPoint α := by
    rw [discontinuityPoint_eq_sin_div hα]
    exact div_pos (diagAngleSeq_sin_pos hα (by omega)) (diagAngleSeq_sin_pos hα (by omega))
  have hsin2 : 0 < Real.sin (2 * α + inductionAngle α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.1, Real.pi_pos])
      (two_mul_add_inductionAngle_lt_pi hα)
  have hsin0 : 0 < Real.sin (inductionAngle α) :=
    Real.sin_pos_of_mem_Ioo (inductionAngle_mem_Ioo α)
  have hlt : discontinuityPoint α < 1 := by
    rw [discontinuityPoint_def]
    linarith [div_pos hsin2 hsin0]
  exact ⟨hpos, hlt⟩

/-- Relation `x_D = 1 - billiardRotNum α` linking the discontinuity point to the rotation
number. -/
theorem discontinuityPoint_eq_one_sub_rotNum {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    discontinuityPoint α = 1 - billiardRotNum α := by
  have hw := mem_wide_Ioo hα
  have hsinφ : Real.sin (inductionAngle α) ≠ 0 :=
    (Real.sin_pos_of_mem_Ioo (inductionAngle_mem_Ioo α)).ne'
  have hcos1 : Real.cos α ≠ 0 := (cos_alpha_pos hα).ne'
  have hcos4 : Real.cos (4 * α) ≠ 0 := (cos_four_mul_neg_of_mem_Ioo hw).ne
  have hB : Real.sin (6 * α) - Real.sin (2 * α) ≠ 0 :=
    (sin_six_mul_sub_sin_two_mul_neg (Ioo_subset_Icc_self hw)).ne
  have h0 : (Real.cos (6 * α) - Real.cos (2 * α) + 1) * Real.sin (inductionAngle α) +
      (Real.sin (6 * α) - Real.sin (2 * α)) * Real.cos (inductionAngle α) = 0 := by
    simpa [inductionAngleEqFn_eq_linear] using
      inductionAngleEqFn_inductionAngle (Ioo_subset_Icc_self hw)
  have hsin4 : Real.sin (4 * α) =
      Real.sin (6 * α) * Real.cos (2 * α) - Real.cos (6 * α) * Real.sin (2 * α) := by
    rw [show 4 * α = 6 * α - 2 * α by ring, Real.sin_sub]
  have hB_sin : (Real.sin (6 * α) - Real.sin (2 * α)) * Real.sin (2 * α + inductionAngle α) =
      (Real.sin (4 * α) - Real.sin (2 * α)) * Real.sin (inductionAngle α) := by
    rw [Real.sin_add]
    linear_combination Real.sin (2 * α) * h0 - Real.sin (inductionAngle α) * hsin4
  have h42 : Real.sin (4 * α) - Real.sin (2 * α) = 2 * Real.sin α * Real.cos (3 * α) := by
    calc Real.sin (4 * α) - Real.sin (2 * α)
      _ = Real.sin (3 * α + α) - Real.sin (3 * α - α) := by ring_nf
      _ = 2 * Real.sin α * Real.cos (3 * α) := by rw [Real.sin_add, Real.sin_sub]; ring
  have h62 : Real.sin (6 * α) - Real.sin (2 * α) =
      4 * Real.sin α * Real.cos α * Real.cos (4 * α) := by
    calc Real.sin (6 * α) - Real.sin (2 * α)
      _ = Real.sin (4 * α + 2 * α) - Real.sin (4 * α - 2 * α) := by ring_nf
      _ = 2 * Real.cos (4 * α) * Real.sin (2 * α) := by
          rw [Real.sin_add, Real.sin_sub]; ring
      _ = 4 * Real.sin α * Real.cos α * Real.cos (4 * α) := by
          rw [Real.sin_two_mul]; ring
  have hcross : (Real.sin (6 * α) - Real.sin (2 * α)) *
      (Real.sin (2 * α + inductionAngle α) * (2 * Real.cos α * Real.cos (4 * α)) -
        Real.cos (3 * α) * Real.sin (inductionAngle α)) = 0 := by
    linear_combination 2 * Real.cos α * Real.cos (4 * α) * hB_sin +
      Real.sin (inductionAngle α) *
        (2 * Real.cos α * Real.cos (4 * α) * h42 - Real.cos (3 * α) * h62)
  have hcross_eq :
      Real.sin (2 * α + inductionAngle α) * (2 * Real.cos α * Real.cos (4 * α)) =
        Real.cos (3 * α) * Real.sin (inductionAngle α) := by
    linear_combination (mul_eq_zero.mp hcross).resolve_left hB
  rw [discontinuityPoint_def, billiardRotNum_def]
  have hdiv : Real.sin (2 * α + inductionAngle α) / Real.sin (inductionAngle α) =
      Real.cos (3 * α) / (2 * Real.cos α * Real.cos (4 * α)) := by
    rw [div_eq_div_iff hsinφ (mul_ne_zero (mul_ne_zero two_ne_zero hcos1) hcos4)]
    exact hcross_eq
  rw [hdiv]

/-- Coordinates of `diagPosSeq α (discontinuityPoint α)`: interior to sides `1, 2` for `t ≤ 1`,
equal to `sideLen 3` at `t = 2, 4`, and equal to `0` at `t = 3, 5`. -/
theorem diagPosSeq_discontinuityPoint {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    (∀ t, t ≤ 1 → 0 < diagPosSeq α (discontinuityPoint α) t ∧
        diagPosSeq α (discontinuityPoint α) t <
          (isoscelesBilliardGeom α).sideLen (diagSideSeq t)) ∧
      diagPosSeq α (discontinuityPoint α) 2 = (isoscelesBilliardGeom α).sideLen 3 ∧
      diagPosSeq α (discontinuityPoint α) 4 = (isoscelesBilliardGeom α).sideLen 3 ∧
      diagPosSeq α (discontinuityPoint α) 3 = 0 ∧
      diagPosSeq α (discontinuityPoint α) 5 = 0 := by
  have hxd := discontinuityPoint_mem_Ioo hα
  have hxd_eq := discontinuityPoint_eq_sin_div hα
  have hs0 := diagAngleSeq_sin_pos hα (by omega : 0 ≤ 5)
  have hs1 := diagAngleSeq_sin_pos hα (by omega : 1 ≤ 5)
  have hs5 := diagAngleSeq_sin_pos hα (by omega : 5 ≤ 5)
  have h5 : diagPosSeq α (discontinuityPoint α) 5 = 0 := by
    rw [diagPosSeq_five_eq hα, hxd_eq]
    field_simp [hs0.ne', hs5.ne']
    ring
  have h3 : diagPosSeq α (discontinuityPoint α) 3 = 0 := by
    rw [diagPosSeq_three_eq hα, h5]; ring
  have h2 : diagPosSeq α (discontinuityPoint α) 2 = (isoscelesBilliardGeom α).sideLen 3 := by
    rw [diagPosSeq_two_eq hα, h5]; ring
  have h4 : diagPosSeq α (discontinuityPoint α) 4 = (isoscelesBilliardGeom α).sideLen 3 := by
    rw [diagPosSeq_four_eq hα, h5]; ring
  refine ⟨fun t ht ↦ ?_, h2, h4, h3, h5⟩
  match t with
  | 0 => simpa [isoscelesBilliardGeom_sideLen_one] using hxd
  | 1 =>
    rw [diagSideSeq_one, diagPosSeq_one, isoscelesBilliardGeom_sideLen_one]
    have h0_pos : 0 < (1 - discontinuityPoint α) * Real.sin (diagAngleSeq α 0) /
        Real.sin (diagAngleSeq α 1) :=
      div_pos (mul_pos (sub_pos.mpr hxd.2) hs0) hs1
    have hlt_zero : (1 - discontinuityPoint α) * Real.sin (diagAngleSeq α 0) /
        Real.sin (diagAngleSeq α 1) <
        Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1) := by
      have hmul : (1 - discontinuityPoint α) * Real.sin (diagAngleSeq α 0) <
          1 * Real.sin (diagAngleSeq α 0) :=
        mul_lt_mul_of_pos_right (by linarith [hxd.1]) hs0
      rw [one_mul] at hmul
      exact div_lt_div_of_pos_right hmul hs1
    exact ⟨h0_pos, hlt_zero.trans (sin_diagAngleSeq_zero_div_one_lt_sideLen hα)⟩
  | n + 2 => exact absurd ht (by omega)

/-- The length-5 candidate orbit starting at `[1, \phi_*, x_D]` is a finite billiard orbit in the
phase-space closure. -/
theorem isFiniteBilliardOrbit_diagHalfOrbit_discontinuityPoint_five {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    IsFiniteBilliardOrbit (isoscelesBilliardGeom α) 5
      (diagHalfOrbit α (discontinuityPoint α)) := by
  have hG := isEuclidean_isosceles hα
  have hb := diagPosSeq_discontinuityPoint hα
  rw [isFiniteBilliardOrbit_iff]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ billiardStep_diagHalfOrbit hα (discontinuityPoint α) ht⟩
  rw [BilliardPoint.inPhaseClosure_iff, diagHalfOrbit_angle, diagHalfOrbit_pos,
    diagHalfOrbit_side]
  refine ⟨(diagAngleSeq_mem_Ioo hα ht).1, (diagAngleSeq_mem_Ioo hα ht).2, ?_⟩
  match t with
  | 0 =>
    have hm := hb.1 0 (by decide)
    exact ⟨hm.1.le, hm.2.le⟩
  | 1 =>
    have hm := hb.1 1 (by decide)
    exact ⟨hm.1.le, hm.2.le⟩
  | 2 =>
    rw [hb.2.1, diagSideSeq_two, isoscelesBilliardGeom_sideLen_three,
      isoscelesBilliardGeom_sideLen_zero]
    exact ⟨(hG.sideLen_pos 0).le, le_rfl⟩
  | 3 =>
    rw [hb.2.2.2.1]
    exact ⟨le_rfl, (hG.sideLen_pos _).le⟩
  | 4 =>
    rw [hb.2.2.1, diagSideSeq_four, isoscelesBilliardGeom_sideLen_three,
      isoscelesBilliardGeom_sideLen_zero]
    exact ⟨(hG.sideLen_pos 0).le, le_rfl⟩
  | 5 =>
    rw [hb.2.2.2.2]
    exact ⟨le_rfl, (hG.sideLen_pos _).le⟩
  | n + 6 => exact absurd ht (by omega)

/-- The length-2 prefix of `diagHalfOrbit α (discontinuityPoint α)` is a finite billiard orbit
reaching a corner at step `t = 2`. -/
theorem isFiniteBilliardOrbit_diagHalfOrbit_discontinuityPoint_two {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    IsFiniteBilliardOrbit (isoscelesBilliardGeom α) 2
      (diagHalfOrbit α (discontinuityPoint α)) := by
  have h5 := isFiniteBilliardOrbit_diagHalfOrbit_discontinuityPoint_five hα
  rw [isFiniteBilliardOrbit_iff] at h5 ⊢
  exact ⟨fun t ht ↦ h5.1 t (by omega), fun t ht ↦ h5.2 t (by omega)⟩

/-- Singular orbit summary at `x_D`: `diagHalfOrbit α (discontinuityPoint α)` is a finite billiard
orbit of length 5 that is regular for `t ≤ 1` and singular at `t = 2` and `t = 5`. -/
theorem isSingularFiniteOrbit_diagHalfOrbit_discontinuityPoint {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    IsFiniteBilliardOrbit (isoscelesBilliardGeom α) 5
        (diagHalfOrbit α (discontinuityPoint α)) ∧
      (∀ t ≤ 1, (diagHalfOrbit α (discontinuityPoint α) t).IsRegular
        (isoscelesBilliardGeom α)) ∧
      (diagHalfOrbit α (discontinuityPoint α) 2).IsSingular (isoscelesBilliardGeom α) ∧
      (diagHalfOrbit α (discontinuityPoint α) 5).IsSingular (isoscelesBilliardGeom α) := by
  have hb := diagPosSeq_discontinuityPoint hα
  refine ⟨isFiniteBilliardOrbit_diagHalfOrbit_discontinuityPoint_five hα, fun t ht ↦ ?_, ?_, ?_⟩
  · rw [BilliardPoint.isRegular_iff, diagHalfOrbit_angle, diagHalfOrbit_pos, diagHalfOrbit_side]
    have hm := hb.1 t ht
    exact ⟨(diagAngleSeq_mem_Ioo hα (by omega)).1, (diagAngleSeq_mem_Ioo hα (by omega)).2,
      hm.1, hm.2⟩
  · rw [BilliardPoint.isSingular_iff, diagHalfOrbit_pos, diagHalfOrbit_side, diagSideSeq_two,
      hb.2.1, isoscelesBilliardGeom_sideLen_three, isoscelesBilliardGeom_sideLen_zero]
    exact Or.inr rfl
  · rw [BilliardPoint.isSingular_iff, diagHalfOrbit_pos, hb.2.2.2.2]
    exact Or.inl rfl

/-- No infinite regular orbit of `isoscelesBilliardGeom α` can pass through
`⟨1, inductionAngle α, discontinuityPoint α⟩` at any time `t₀`. -/
theorem not_isInfiniteRegularOrbit_at_discontinuityPoint {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) {orb : ℕ → BilliardPoint}
    (horb : IsInfiniteRegularOrbit (isoscelesBilliardGeom α) orb) (t₀ : ℕ) :
    orb t₀ ≠ ⟨1, inductionAngle α, discontinuityPoint α⟩ := by
  intro heq
  have hG := isEuclidean_isosceles hα
  have hsing := isSingularFiniteOrbit_diagHalfOrbit_discontinuityPoint hα
  have hinit : orb t₀ = diagHalfOrbit α (discontinuityPoint α) 0 := by
    rw [heq]; ext <;> simp
  have hstep1 : BilliardStep (isoscelesBilliardGeom α)
      (diagHalfOrbit α (discontinuityPoint α) 0) (orb (t₀ + 1)) := by
    rw [← hinit]; exact horb.2 t₀
  have h1 : orb (t₀ + 1) = diagHalfOrbit α (discontinuityPoint α) 1 :=
    billiardStep_unique_of_isRegular hG hstep1 (hsing.1.2 0 (by omega)) (horb.1 (t₀ + 1))
      (hsing.2.1 1 (by omega))
  have hstep2 : BilliardStep (isoscelesBilliardGeom α)
      (diagHalfOrbit α (discontinuityPoint α) 1) (orb (t₀ + 2)) := by
    rw [← h1]; exact horb.2 (t₀ + 1)
  exact not_isRegular_of_billiardStep_isSingular hG (hsing.2.1 1 (by omega))
    (hsing.1.2 1 (by omega)) (hsing.1.1 2 (by omega)) hsing.2.2.1 hstep2 (horb.1 (t₀ + 2))

private lemma diagPosSeq_mem_Ioo_bounds {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hδ : δ ∈ Ioo 0 (discontinuityPoint α)) :
    0 < diagPosSeq α δ 5 ∧ diagPosSeq α δ 5 < 1 ∧
      0 < diagPosSeq α δ 0 ∧ diagPosSeq α δ 0 < (isoscelesBilliardGeom α).sideLen (diagSideSeq 0) ∧
      0 < diagPosSeq α δ 1 ∧
      diagPosSeq α δ 1 < Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1) ∧
      (isoscelesBilliardGeom α).sideLen 3 -
          Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2) < diagPosSeq α δ 2 ∧
      diagPosSeq α δ 2 < (isoscelesBilliardGeom α).sideLen (diagSideSeq 2) ∧
      0 < diagPosSeq α δ 3 ∧ diagPosSeq α δ 3 < (isoscelesBilliardGeom α).sideLen (diagSideSeq 3) ∧
      (isoscelesBilliardGeom α).sideLen 3 -
          Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4) < diagPosSeq α δ 4 ∧
      diagPosSeq α δ 4 < (isoscelesBilliardGeom α).sideLen (diagSideSeq 4) := by
  have hxd := discontinuityPoint_mem_Ioo hα
  have hxd_eq := discontinuityPoint_eq_sin_div hα
  have hs0 := diagAngleSeq_sin_pos hα (by omega : 0 ≤ 5)
  have hs1 := diagAngleSeq_sin_pos hα (by omega : 1 ≤ 5)
  have hs2 := diagAngleSeq_sin_pos hα (by omega : 2 ≤ 5)
  have hs3 := diagAngleSeq_sin_pos hα (by omega : 3 ≤ 5)
  have hs4 := diagAngleSeq_sin_pos hα (by omega : 4 ≤ 5)
  have hs5 := diagAngleSeq_sin_pos hα (by omega : 5 ≤ 5)
  have h5_pos : 0 < diagPosSeq α δ 5 := by
    rw [diagPosSeq_five_eq hα]
    have hmul : δ * Real.sin (diagAngleSeq α 0) <
        discontinuityPoint α * Real.sin (diagAngleSeq α 0) :=
      mul_lt_mul_of_pos_right hδ.2 hs0
    have hxd_mul : discontinuityPoint α * Real.sin (diagAngleSeq α 0) /
        Real.sin (diagAngleSeq α 5) = 1 := by
      rw [hxd_eq]; field_simp [hs0.ne', hs5.ne']
    linarith [div_lt_div_of_pos_right hmul hs5]
  have h5_lt : diagPosSeq α δ 5 < 1 := by
    rw [diagPosSeq_five_eq hα]
    exact sub_lt_self _ (div_pos (mul_pos hδ.1 hs0) hs5)
  have h0_lt : diagPosSeq α δ 0 < (isoscelesBilliardGeom α).sideLen (diagSideSeq 0) := by
    rw [diagSideSeq_zero, diagPosSeq_zero, isoscelesBilliardGeom_sideLen_one]
    exact hδ.2.trans hxd.2
  have h1_pos : 0 < diagPosSeq α δ 1 := by
    rw [diagPosSeq_one, isoscelesBilliardGeom_sideLen_one]
    exact div_pos (mul_pos (by linarith [hδ.2, hxd.2]) hs0) hs1
  have h1_lt : diagPosSeq α δ 1 < Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1) := by
    rw [diagPosSeq_one, isoscelesBilliardGeom_sideLen_one]
    have hmul : (1 - δ) * Real.sin (diagAngleSeq α 0) < 1 * Real.sin (diagAngleSeq α 0) :=
      mul_lt_mul_of_pos_right (by linarith [hδ.1]) hs0
    rw [one_mul] at hmul
    exact div_lt_div_of_pos_right hmul hs1
  have h2_gt : (isoscelesBilliardGeom α).sideLen 3 -
      Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2) < diagPosSeq α δ 2 := by
    rw [diagPosSeq_two_eq hα]
    have hmul : diagPosSeq α δ 5 * Real.sin (diagAngleSeq α 5) <
        1 * Real.sin (diagAngleSeq α 5) := mul_lt_mul_of_pos_right h5_lt hs5
    rw [one_mul] at hmul
    linarith [div_lt_div_of_pos_right hmul hs2]
  have h2_lt : diagPosSeq α δ 2 < (isoscelesBilliardGeom α).sideLen (diagSideSeq 2) := by
    rw [diagSideSeq_two_eq_three, diagPosSeq_two_eq hα]
    exact sub_lt_self _ (div_pos (mul_pos h5_pos hs5) hs2)
  have h3_pos : 0 < diagPosSeq α δ 3 := by
    rw [diagPosSeq_three_eq hα]
    exact div_pos (mul_pos h5_pos hs5) hs3
  have h3_lt : diagPosSeq α δ 3 < (isoscelesBilliardGeom α).sideLen (diagSideSeq 3) := by
    rw [diagSideSeq_three, isoscelesBilliardGeom_sideLen_one, diagPosSeq_three_eq hα]
    have hmul : diagPosSeq α δ 5 * Real.sin (diagAngleSeq α 5) <
        1 * Real.sin (diagAngleSeq α 5) := mul_lt_mul_of_pos_right h5_lt hs5
    rw [one_mul] at hmul
    exact (div_lt_one hs3).mpr (hmul.trans (sin_diagAngleSeq_five_lt_three hα))
  have h4_gt : (isoscelesBilliardGeom α).sideLen 3 -
      Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4) < diagPosSeq α δ 4 := by
    rw [diagPosSeq_four_eq hα]
    have hmul : diagPosSeq α δ 5 * Real.sin (diagAngleSeq α 5) <
        1 * Real.sin (diagAngleSeq α 5) := mul_lt_mul_of_pos_right h5_lt hs5
    rw [one_mul] at hmul
    linarith [div_lt_div_of_pos_right hmul hs4]
  have h4_lt : diagPosSeq α δ 4 < (isoscelesBilliardGeom α).sideLen (diagSideSeq 4) := by
    rw [diagSideSeq_four_eq_three, diagPosSeq_four_eq hα]
    exact sub_lt_self _ (div_pos (mul_pos h5_pos hs5) hs4)
  exact ⟨h5_pos, h5_lt, hδ.1, h0_lt, h1_pos, h1_lt, h2_gt, h2_lt, h3_pos, h3_lt, h4_gt, h4_lt⟩

/-- For every `δ ∈ (0, discontinuityPoint α)`, `diagHalfOrbit α δ` is a finite regular orbit of
length 5 for `isoscelesBilliardGeom α`. -/
theorem isFiniteRegularOrbit_diagHalfOrbit {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hδ : δ ∈ Ioo 0 (discontinuityPoint α)) :
    IsFiniteRegularOrbit (isoscelesBilliardGeom α) 5 (diagHalfOrbit α δ) := by
  have hb := diagPosSeq_mem_Ioo_bounds hα hδ
  have h1_max : diagPosSeq α δ 1 < (isoscelesBilliardGeom α).sideLen (diagSideSeq 1) := by
    rw [diagSideSeq_one]
    exact hb.2.2.2.2.2.1.trans (sin_diagAngleSeq_zero_div_one_lt_sideLen hα)
  have h2_min : 0 < diagPosSeq α δ 2 := by
    have hlt := sin_diagAngleSeq_five_div_two_lt_sideLen hα
    rw [isoscelesBilliardGeom_sideLen_two, ← isoscelesBilliardGeom_sideLen_three] at hlt
    linarith [hb.2.2.2.2.2.2.1]
  have h4_min : 0 < diagPosSeq α δ 4 := by
    have hlt := sin_diagAngleSeq_five_div_four_lt_sideLen hα
    rw [isoscelesBilliardGeom_sideLen_two, ← isoscelesBilliardGeom_sideLen_three] at hlt
    linarith [hb.2.2.2.2.2.2.2.2.2.2.1]
  have h5_max : diagPosSeq α δ 5 < (isoscelesBilliardGeom α).sideLen (diagSideSeq 5) := by
    rw [diagSideSeq_five, isoscelesBilliardGeom_sideLen_one]
    exact hb.2.1
  rw [isFiniteRegularOrbit_iff]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ billiardStep_diagHalfOrbit hα δ ht⟩
  rw [BilliardPoint.isRegular_iff, diagHalfOrbit_angle, diagHalfOrbit_pos, diagHalfOrbit_side]
  refine ⟨(diagAngleSeq_mem_Ioo hα ht).1, (diagAngleSeq_mem_Ioo hα ht).2, ?_⟩
  match t with
  | 0 => exact ⟨hb.2.2.1, hb.2.2.2.1⟩
  | 1 => exact ⟨hb.2.2.2.2.1, h1_max⟩
  | 2 => exact ⟨h2_min, hb.2.2.2.2.2.2.2.1⟩
  | 3 => exact ⟨hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩
  | 4 => exact ⟨h4_min, hb.2.2.2.2.2.2.2.2.2.2.2⟩
  | 5 => exact ⟨hb.1, h5_max⟩
  | n + 6 => exact absurd ht (by omega)

/-- Explicit length-10 recurrent orbit starting at `[1, \phi_*, \delta]` for `\delta \in (0, x_D)`.
For `0 ≤ t ≤ 5` it equals `diagHalfOrbit α δ t`; for `6 ≤ t ≤ 10` it is the reflected
time-reversal of `diagHalfOrbit α (discontinuityPoint α - δ)`. -/
noncomputable def cylinderTenOrbit (α δ : ℝ) (t : ℕ) : BilliardPoint :=
  if t ≤ 5 then diagHalfOrbit α δ t
  else ⟨billiardAdjSide (diagSideSeq (10 - t)), diagAngleSeq α (10 - t),
    (isoscelesBilliardGeom α).sideLen (billiardAdjSide (diagSideSeq (10 - t))) -
      diagPosSeq α (discontinuityPoint α - δ) (10 - t)⟩

theorem cylinderTenOrbit_def (α δ : ℝ) (t : ℕ) :
    cylinderTenOrbit α δ t =
      if t ≤ 5 then diagHalfOrbit α δ t
      else ⟨billiardAdjSide (diagSideSeq (10 - t)), diagAngleSeq α (10 - t),
        (isoscelesBilliardGeom α).sideLen (billiardAdjSide (diagSideSeq (10 - t))) -
          diagPosSeq α (discontinuityPoint α - δ) (10 - t)⟩ := rfl

/-- Evaluation of `cylinderTenOrbit α δ t` for `0 ≤ t ≤ 5`. -/
theorem cylinderTenOrbit_le_five {α δ : ℝ} {t : ℕ} (ht : t ≤ 5) :
    cylinderTenOrbit α δ t = diagHalfOrbit α δ t :=
  ite_eq_left_iff.mpr (fun h ↦ absurd ht h)

/-- Evaluation of `cylinderTenOrbit α δ t` for `6 ≤ t`. -/
theorem cylinderTenOrbit_six_le {α δ : ℝ} {t : ℕ} (ht : 6 ≤ t) :
    cylinderTenOrbit α δ t =
      ⟨billiardAdjSide (diagSideSeq (10 - t)), diagAngleSeq α (10 - t),
        (isoscelesBilliardGeom α).sideLen (billiardAdjSide (diagSideSeq (10 - t))) -
          diagPosSeq α (discontinuityPoint α - δ) (10 - t)⟩ :=
  ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))

/-- Initial condition `cylinderTenOrbit α δ 0 = ⟨1, inductionAngle α, δ⟩`. -/
@[simp]
theorem cylinderTenOrbit_zero (α δ : ℝ) :
    cylinderTenOrbit α δ 0 = ⟨1, inductionAngle α, δ⟩ := by
  rw [cylinderTenOrbit_le_five (by omega)]
  ext <;> simp

/-- Endpoint `cylinderTenOrbit α δ 10 = ⟨1, inductionAngle α, δ + 1 - discontinuityPoint α⟩`. -/
@[simp]
theorem cylinderTenOrbit_ten (α δ : ℝ) :
    cylinderTenOrbit α δ 10 = ⟨1, inductionAngle α, δ + 1 - discontinuityPoint α⟩ := by
  rw [cylinderTenOrbit_six_le (by omega)]
  ext <;> simp [isoscelesBilliardGeom_sideLen_one]; ring

/-- For `α ∈ (criticalBaseAngle, 3 * π / 10)` and `δ ∈ (0, discontinuityPoint α)`,
`cylinderTenOrbit α δ` is a recurrent regular orbit of length 10 in `isoscelesBilliardGeom α`. -/
theorem isRecurrentRegularOrbit_cylinderTenOrbit {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hδ : δ ∈ Ioo 0 (discontinuityPoint α)) :
    IsRecurrentRegularOrbit (isoscelesBilliardGeom α) 10 (cylinderTenOrbit α δ) := by
  have hG_symm := isSymmetricTriBilliard_isoscelesBilliardGeom α
  have hδ' : discontinuityPoint α - δ ∈ Ioo 0 (discontinuityPoint α) :=
    ⟨sub_pos.mpr hδ.2, sub_lt_self _ hδ.1⟩
  have h1 := isFiniteRegularOrbit_diagHalfOrbit hα hδ
  have h2 := isFiniteRegularOrbit_reverseSymmOrbit hG_symm
    (isFiniteRegularOrbit_diagHalfOrbit hα hδ')
  have hjoin : diagHalfOrbit α δ 5 =
      reverseSymmOrbit (isoscelesBilliardGeom α) 5
        (diagHalfOrbit α (discontinuityPoint α - δ)) 0 := by
    have hs0 := diagAngleSeq_sin_ne_zero hα (by omega : 0 ≤ 5)
    have hs5 := diagAngleSeq_sin_ne_zero hα (by omega : 5 ≤ 5)
    have hxd_eq := discontinuityPoint_eq_sin_div hα
    ext
    · simp
    · simp
    · simp only [diagHalfOrbit_pos, reverseSymmOrbit_apply, Nat.sub_zero,
        BilliardPoint.symmRev_pos, diagHalfOrbit_side, diagSideSeq_five,
        isoscelesBilliardGeom_sideLen_one]
      rw [diagPosSeq_five_eq hα δ, diagPosSeq_five_eq hα (discontinuityPoint α - δ), hxd_eq]
      field_simp [hs0, hs5]
      ring
  have happ := h1.append h2 hjoin
  have heq : ∀ t ≤ 10, cylinderTenOrbit α δ t =
      (if t ≤ 5 then diagHalfOrbit α δ t
       else reverseSymmOrbit (isoscelesBilliardGeom α) 5
         (diagHalfOrbit α (discontinuityPoint α - δ)) (t - 5)) := by
    intro t ht
    by_cases ht5 : t ≤ 5
    · rw [cylinderTenOrbit_le_five ht5, ite_eq_left_iff.mpr (fun h ↦ absurd ht5 h)]
    · have hsub : 5 - (t - 5) = 10 - t := by omega
      rw [cylinderTenOrbit_six_le (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h ht5),
        reverseSymmOrbit_apply, hsub]
      ext
      · simp
      · simp
      · simp only [BilliardPoint.symmRev_pos, diagHalfOrbit_side, diagHalfOrbit_pos,
          hG_symm.sideLen_adj]
  have hreg10 : IsFiniteRegularOrbit (isoscelesBilliardGeom α) 10 (cylinderTenOrbit α δ) := by
    rw [isFiniteRegularOrbit_iff] at happ ⊢
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rw [heq t ht]; exact happ.1 t ht
    · rw [heq t ht.le, heq (t + 1) ht]; exact happ.2 t ht
  rw [isRecurrentRegularOrbit_iff]
  refine ⟨by decide, hreg10, ?_, ?_⟩
  · simp
  · simp

private lemma inductionAngle_lt_pi_sub_two_mul {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    inductionAngle α < π - 2 * α := by
  have hw := mem_wide_Ioo hα
  have hpi := Real.pi_pos
  have hφ : π - 2 * α ∈ Ioo 0 π := ⟨by linarith [hw.2], by linarith [hw.1]⟩
  rw [← inductionAngleEqFn_pos_iff (Ioo_subset_Icc_self hw) hφ]
  have hcalc : inductionAngleEqFn α (π - 2 * α) =
      -Real.sin (4 * α) + Real.sin (2 * α) := by
    rw [inductionAngleEqFn_def,
      show 6 * α + (π - 2 * α) = 4 * α + π by ring,
      show 2 * α + (π - 2 * α) = π by ring,
      Real.sin_add_pi, Real.sin_pi, Real.sin_pi_sub]
    ring
  rw [hcalc]
  have hsin2 : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.1]) (by linarith [hw.2])
  have hsin4 : Real.sin (4 * α) < 0 := by
    rw [show Real.sin (4 * α) = -Real.sin (4 * α - π) by
      rw [← Real.sin_add_pi (4 * α - π), sub_add_cancel], neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hw.1]) (by linarith [hw.2])
  linarith

/-- First-return minimality of `cylinderTenOrbit α δ`: for `0 < t < 10`, the orbit never lands on
base side `1` at outgoing angle `inductionAngle α`. -/
theorem not_cylinderTenOrbit_base_inductionAngle {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) {t : ℕ} (ht0 : 0 < t) (ht10 : t < 10) :
    ¬ ((cylinderTenOrbit α δ t).side = 1 ∧
      (cylinderTenOrbit α δ t).angle = inductionAngle α) := by
  have hw := mem_wide_Ioo hα
  have h3 : diagAngleSeq α 3 ≠ inductionAngle α := by
    rw [diagAngleSeq_three]
    linarith [inductionAngle_lt_pi_sub_two_mul hα]
  have h5 : diagAngleSeq α 5 ≠ inductionAngle α := by
    rw [diagAngleSeq_five]
    linarith [pi_lt_three_mul_add_inductionAngle hw]
  rintro ⟨hs, ha⟩
  match t with
  | 0 => omega
  | 1 =>
    rw [cylinderTenOrbit_le_five (by omega), diagHalfOrbit_side, diagSideSeq_one] at hs
    exact absurd hs (by decide)
  | 2 =>
    rw [cylinderTenOrbit_le_five (by omega), diagHalfOrbit_side, diagSideSeq_two] at hs
    exact absurd hs (by decide)
  | 3 =>
    rw [cylinderTenOrbit_le_five (by omega), diagHalfOrbit_angle] at ha
    exact h3 ha
  | 4 =>
    rw [cylinderTenOrbit_le_five (by omega), diagHalfOrbit_side, diagSideSeq_four] at hs
    exact absurd hs (by decide)
  | 5 =>
    rw [cylinderTenOrbit_le_five (by omega), diagHalfOrbit_angle] at ha
    exact h5 ha
  | 6 =>
    rw [cylinderTenOrbit_six_le (by omega)] at hs
    simp only [show 10 - 6 = 4 from rfl, diagSideSeq_four, billiardAdjSide_zero] at hs
    exact absurd hs (by decide)
  | 7 =>
    rw [cylinderTenOrbit_six_le (by omega)] at ha
    simp only [show 10 - 7 = 3 from rfl] at ha
    exact h3 ha
  | 8 =>
    rw [cylinderTenOrbit_six_le (by omega)] at hs
    simp only [show 10 - 8 = 2 from rfl, diagSideSeq_two, billiardAdjSide_zero] at hs
    exact absurd hs (by decide)
  | 9 =>
    rw [cylinderTenOrbit_six_le (by omega)] at hs
    simp only [show 10 - 9 = 1 from rfl, diagSideSeq_one, billiardAdjSide_two] at hs
    exact absurd hs (by decide)
  | _ + 10 => omega

/-- Each of the three leg-ratio quantities controlling `cylinderTenOrbit` is strictly less than
`sideLen 2`. -/
theorem cylinderTenOrbit_maxLeg_lt_sideLen {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    max (Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1))
        (max (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2))
          (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4))) <
      (isoscelesBilliardGeom α).sideLen 2 :=
  max_lt (sin_diagAngleSeq_zero_div_one_lt_sideLen hα)
    (max_lt (sin_diagAngleSeq_five_div_two_lt_sideLen hα)
      (sin_diagAngleSeq_five_div_four_lt_sideLen hα))

private lemma cylinderTenOrbit_side_two_cases {α δ : ℝ} {t : ℕ} (ht : t ≤ 10)
    (hs : (cylinderTenOrbit α δ t).side = 2) : t = 1 ∨ t = 6 ∨ t = 8 := by
  have hside : (cylinderTenOrbit α δ t).side =
      if t ≤ 5 then diagSideSeq t else billiardAdjSide (diagSideSeq (10 - t)) := by
    by_cases ht5 : t ≤ 5
    · rw [cylinderTenOrbit_le_five ht5, diagHalfOrbit_side, ite_eq_left_iff.mpr (by omega)]
    · rw [cylinderTenOrbit_six_le (by omega), ite_eq_right_iff.mpr (by omega)]
  rw [hside] at hs
  match t with
  | 1 => exact Or.inl rfl
  | 6 => exact Or.inr (Or.inl rfl)
  | 8 => exact Or.inr (Or.inr rfl)
  | 0 | 2 | 3 | 4 | 5 | 7 | 9 | 10 => revert hs; decide
  | n + 11 => exact absurd ht (by omega)

private lemma cylinderTenOrbit_side_three_cases {α δ : ℝ} {t : ℕ} (ht : t ≤ 10)
    (hs : (cylinderTenOrbit α δ t).side = 3) : t = 2 ∨ t = 4 ∨ t = 9 := by
  have hside : (cylinderTenOrbit α δ t).side =
      if t ≤ 5 then diagSideSeq t else billiardAdjSide (diagSideSeq (10 - t)) := by
    by_cases ht5 : t ≤ 5
    · rw [cylinderTenOrbit_le_five ht5, diagHalfOrbit_side, ite_eq_left_iff.mpr (by omega)]
    · rw [cylinderTenOrbit_six_le (by omega), ite_eq_right_iff.mpr (by omega)]
  rw [hside] at hs
  match t with
  | 2 => exact Or.inl rfl
  | 4 => exact Or.inr (Or.inl rfl)
  | 9 => exact Or.inr (Or.inr rfl)
  | 0 | 1 | 3 | 5 | 6 | 7 | 8 | 10 => revert hs; decide
  | n + 11 => exact absurd ht (by omega)

/-- Tip-avoidance bound on side `2` along `cylinderTenOrbit α δ` for `t ≤ 10`. -/
theorem cylinderTenOrbit_pos_le_of_side_two {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hδ : δ ∈ Ioo 0 (discontinuityPoint α))
    {t : ℕ} (ht : t ≤ 10) (hs : (cylinderTenOrbit α δ t).side = 2) :
    (cylinderTenOrbit α δ t).pos ≤
      max (Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1))
        (max (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2))
          (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4))) := by
  have hδ' : discontinuityPoint α - δ ∈ Ioo 0 (discontinuityPoint α) :=
    ⟨sub_pos.mpr hδ.2, sub_lt_self _ hδ.1⟩
  have hb := diagPosSeq_mem_Ioo_bounds hα hδ
  have hb' := diagPosSeq_mem_Ioo_bounds hα hδ'
  have hs23 : (isoscelesBilliardGeom α).sideLen 2 = (isoscelesBilliardGeom α).sideLen 3 := by
    rw [isoscelesBilliardGeom_sideLen_two, isoscelesBilliardGeom_sideLen_three]
  rcases cylinderTenOrbit_side_two_cases ht hs with rfl | rfl | rfl
  · rw [cylinderTenOrbit_le_five (by omega), diagHalfOrbit_pos]
    exact hb.2.2.2.2.2.1.le.trans (le_max_left _ _)
  · rw [cylinderTenOrbit_six_le (by omega)]
    have hle : (isoscelesBilliardGeom α).sideLen 2 -
        diagPosSeq α (discontinuityPoint α - δ) 4 ≤
        Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4) := by
      linarith [hb'.2.2.2.2.2.2.2.2.2.2.1, hs23]
    simpa only [show 10 - 6 = 4 by decide, diagSideSeq_four, billiardAdjSide_zero] using
      hle.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [cylinderTenOrbit_six_le (by omega)]
    have hle : (isoscelesBilliardGeom α).sideLen 2 -
        diagPosSeq α (discontinuityPoint α - δ) 2 ≤
        Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2) := by
      linarith [hb'.2.2.2.2.2.2.1, hs23]
    simpa only [show 10 - 8 = 2 by decide, diagSideSeq_two, billiardAdjSide_zero] using
      hle.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Tip-avoidance bound on side `3` along `cylinderTenOrbit α δ` for `t ≤ 10`. -/
theorem cylinderTenOrbit_pos_ge_of_side_three {α δ : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) (hδ : δ ∈ Ioo 0 (discontinuityPoint α))
    {t : ℕ} (ht : t ≤ 10) (hs : (cylinderTenOrbit α δ t).side = 3) :
    (isoscelesBilliardGeom α).sideLen 3 -
        max (Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1))
          (max (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2))
            (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4))) ≤
      (cylinderTenOrbit α δ t).pos := by
  have hδ' : discontinuityPoint α - δ ∈ Ioo 0 (discontinuityPoint α) :=
    ⟨sub_pos.mpr hδ.2, sub_lt_self _ hδ.1⟩
  have hb := diagPosSeq_mem_Ioo_bounds hα hδ
  have hb' := diagPosSeq_mem_Ioo_bounds hα hδ'
  rcases cylinderTenOrbit_side_three_cases ht hs with rfl | rfl | rfl
  · rw [cylinderTenOrbit_le_five (by omega), diagHalfOrbit_pos]
    have hge : (isoscelesBilliardGeom α).sideLen 3 -
        Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2) ≤ diagPosSeq α δ 2 :=
      hb.2.2.2.2.2.2.1.le
    have hm : Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2) ≤
        max (Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1))
          (max (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2))
            (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4))) :=
      (le_max_left _ _).trans (le_max_right _ _)
    linarith
  · rw [cylinderTenOrbit_le_five (by omega), diagHalfOrbit_pos]
    have hge : (isoscelesBilliardGeom α).sideLen 3 -
        Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4) ≤ diagPosSeq α δ 4 :=
      hb.2.2.2.2.2.2.2.2.2.2.1.le
    have hm : Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4) ≤
        max (Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1))
          (max (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2))
            (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  · rw [cylinderTenOrbit_six_le (by omega)]
    have hge : (isoscelesBilliardGeom α).sideLen 3 -
        Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1) ≤
        (isoscelesBilliardGeom α).sideLen 3 - diagPosSeq α (discontinuityPoint α - δ) 1 := by
      linarith [hb'.2.2.2.2.2.1]
    have hm : Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1) ≤
        max (Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1))
          (max (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2))
            (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4))) :=
      le_max_left _ _
    have hres : (isoscelesBilliardGeom α).sideLen 3 -
        max (Real.sin (diagAngleSeq α 0) / Real.sin (diagAngleSeq α 1))
          (max (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 2))
            (Real.sin (diagAngleSeq α 5) / Real.sin (diagAngleSeq α 4))) ≤
        (isoscelesBilliardGeom α).sideLen 3 - diagPosSeq α (discontinuityPoint α - δ) 1 := by
      linarith
    simpa only [show 10 - 9 = 1 by decide, diagSideSeq_one, billiardAdjSide_two,
      isoscelesBilliardGeom_sideLen_zero, ← isoscelesBilliardGeom_sideLen_three] using hres

end CylinderTen

end Papers.arxiv_2406_17734

end
