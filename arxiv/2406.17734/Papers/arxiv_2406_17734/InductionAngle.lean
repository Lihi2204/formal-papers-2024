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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.NumberTheory.Transcendental.GelfondSchneider
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Critical Base Angle, Induction Angle, and Rotation Number Monotonicity

This module formalizes the trigonometric analysis of the critical base angle $\alpha_*$, the
induction angle $\phi_*(\alpha)$, and the billiard rotation number $\omega(\alpha)$ for the
one-parameter family of isosceles triangular billiards with base angle
$\alpha \in (\alpha_*, 3\pi/10)$ from J. Slipantschuk, O. F. Bandtlow, and W. Just,
*Non-periodic not everywhere dense trajectories in triangular billiards* (`arXiv:2406.17734`,
`ms_arxiv.tex`).

## Main declarations

* **Critical base angle**: `Papers.arxiv_2406_17734.criticalAngleFn`,
  `Papers.arxiv_2406_17734.criticalAngleFn_def`,
  `Papers.arxiv_2406_17734.hasDerivAt_criticalAngleFn`,
  `Papers.arxiv_2406_17734.criticalAngleFn_deriv_pos`,
  `Papers.arxiv_2406_17734.strictMonoOn_criticalAngleFn`,
  `Papers.arxiv_2406_17734.existsUnique_criticalBaseAngle`,
  `Papers.arxiv_2406_17734.criticalBaseAngle`,
  `Papers.arxiv_2406_17734.criticalBaseAngle_mem_Ioo`,
  `Papers.arxiv_2406_17734.criticalBaseAngle_mem_wide_Ioo`,
  `Papers.arxiv_2406_17734.criticalAngleFn_criticalBaseAngle`,
  `Papers.arxiv_2406_17734.criticalBaseAngle_unique`,
  `Papers.arxiv_2406_17734.criticalAngleFn_pos_of_gt`,
  `Papers.arxiv_2406_17734.criticalAngleFn_neg_of_lt`.
* **Canonical witness**: `Papers.arxiv_2406_17734.canonicalBaseAngle`,
  `Papers.arxiv_2406_17734.canonicalBaseAngle_def`,
  `Papers.arxiv_2406_17734.canonicalBaseAngle_mem_Ioo`,
  `Papers.arxiv_2406_17734.isAlgebraic_canonicalBaseAngle_div_pi`,
  `Papers.arxiv_2406_17734.irrational_canonicalBaseAngle_div_pi`.
* **Induction angle**: `Papers.arxiv_2406_17734.inductionAngleEqFn`,
  `Papers.arxiv_2406_17734.inductionAngleEqFn_def`,
  `Papers.arxiv_2406_17734.inductionAngleEqFn_eq_linear`,
  `Papers.arxiv_2406_17734.sin_six_mul_sub_sin_two_mul_neg`,
  `Papers.arxiv_2406_17734.inductionAngle`, `Papers.arxiv_2406_17734.inductionAngle_def`,
  `Papers.arxiv_2406_17734.inductionAngle_mem_Ioo`,
  `Papers.arxiv_2406_17734.inductionAngleEqFn_inductionAngle`,
  `Papers.arxiv_2406_17734.inductionAngleEqFn_mul_sin_inductionAngle`,
  `Papers.arxiv_2406_17734.inductionAngle_unique`,
  `Papers.arxiv_2406_17734.existsUnique_inductionAngle`,
  `Papers.arxiv_2406_17734.inductionAngleEqFn_neg_iff`,
  `Papers.arxiv_2406_17734.inductionAngleEqFn_pos_iff`.
* **Induction angle bounds and monotonicity**:
  `Papers.arxiv_2406_17734.inductionAngle_criticalBaseAngle`,
  `Papers.arxiv_2406_17734.pi_div_two_lt_add_inductionAngle`,
  `Papers.arxiv_2406_17734.six_mul_add_inductionAngle_lt_two_pi`,
  `Papers.arxiv_2406_17734.pi_lt_three_mul_add_inductionAngle`,
  `Papers.arxiv_2406_17734.two_pi_lt_seven_mul_add_inductionAngle`,
  `Papers.arxiv_2406_17734.strictAntiOn_inductionAngle`,
  `Papers.arxiv_2406_17734.inductionAngle_lt_self`,
  `Papers.arxiv_2406_17734.inductionAngle_bounds`,
  `Papers.arxiv_2406_17734.two_mul_add_inductionAngle_lt_pi`,
  `Papers.arxiv_2406_17734.cos_add_inductionAngle_neg`,
  `Papers.arxiv_2406_17734.sin_three_mul_add_inductionAngle_neg`,
  `Papers.arxiv_2406_17734.cos_five_mul_add_inductionAngle_pos`.
* **Rotation number and Gelfond--Schneider irrationality**:
  `Papers.arxiv_2406_17734.billiardRotNum`,
  `Papers.arxiv_2406_17734.billiardRotNum_def`, `Papers.arxiv_2406_17734.cosFiveThreeRatio`,
  `Papers.arxiv_2406_17734.cosFiveThreeRatio_def`, `Papers.arxiv_2406_17734.cos_pos_of_mem_Ioo`,
  `Papers.arxiv_2406_17734.cos_three_mul_neg_of_mem_Ioo`,
  `Papers.arxiv_2406_17734.cos_four_mul_neg_of_mem_Ioo`,
  `Papers.arxiv_2406_17734.cos_five_mul_neg_of_mem_Ioo`,
  `Papers.arxiv_2406_17734.cosFiveThreeRatio_pos_of_mem_Ioo`,
  `Papers.arxiv_2406_17734.two_mul_cos_mul_cos_four_mul`,
  `Papers.arxiv_2406_17734.billiardRotNum_eq_inv_cosFiveThreeRatio_add_one`,
  `Papers.arxiv_2406_17734.billiardRotNum_mem_Ioo`,
  `Papers.arxiv_2406_17734.continuousOn_cosFiveThreeRatio`,
  `Papers.arxiv_2406_17734.strictAntiOn_cosFiveThreeRatio`,
  `Papers.arxiv_2406_17734.continuousOn_billiardRotNum`,
  `Papers.arxiv_2406_17734.strictMonoOn_billiardRotNum`,
  `Papers.arxiv_2406_17734.irrational_billiardRotNum_iff`,
  `Papers.arxiv_2406_17734.countable_not_irrational_billiardRotNum`,
  `Papers.arxiv_2406_17734.irrational_cosFiveThreeRatio_of_isAlgebraic_irrational`,
  `Papers.arxiv_2406_17734.irrational_billiardRotNum_of_isAlgebraic_irrational`,
  `Papers.arxiv_2406_17734.irrational_cosFiveThreeRatio_canonicalBaseAngle`,
  `Papers.arxiv_2406_17734.irrational_billiardRotNum_canonicalBaseAngle`.

## Source correspondence

* Section 3.1, Lemma 1 (`\label{lem1}`, `ms_arxiv.tex`, lines 295–315):
  `Papers.arxiv_2406_17734.criticalAngleFn`,
  `Papers.arxiv_2406_17734.existsUnique_criticalBaseAngle`,
  `Papers.arxiv_2406_17734.criticalBaseAngle`,
  `Papers.arxiv_2406_17734.criticalBaseAngle_mem_Ioo`.
* Concrete witness (`ms_arxiv.tex`, lines 153, 864):
  `Papers.arxiv_2406_17734.canonicalBaseAngle`,
  `Papers.arxiv_2406_17734.canonicalBaseAngle_mem_Ioo`,
  `Papers.arxiv_2406_17734.isAlgebraic_canonicalBaseAngle_div_pi`,
  `Papers.arxiv_2406_17734.irrational_canonicalBaseAngle_div_pi`.
* Section 3.1, Lemma 2 (`\label{lem2}`, `\eqref{eq3}`, `ms_arxiv.tex`, lines 317–331):
  `Papers.arxiv_2406_17734.inductionAngleEqFn`, `Papers.arxiv_2406_17734.inductionAngle`,
  `Papers.arxiv_2406_17734.existsUnique_inductionAngle`,
  `Papers.arxiv_2406_17734.inductionAngle_unique`.
* Section 3.1, Lemma 3 (`\label{lem3}`, `\eqref{eq4}`, `\eqref{eq5}`, `ms_arxiv.tex`,
  lines 337–377): `Papers.arxiv_2406_17734.strictAntiOn_inductionAngle`,
  `Papers.arxiv_2406_17734.inductionAngle_bounds`,
  `Papers.arxiv_2406_17734.two_mul_add_inductionAngle_lt_pi`,
  `Papers.arxiv_2406_17734.cos_add_inductionAngle_neg`,
  `Papers.arxiv_2406_17734.sin_three_mul_add_inductionAngle_neg`,
  `Papers.arxiv_2406_17734.cos_five_mul_add_inductionAngle_pos`.
* Section 1 and Section 3.5 (`\label{thrm1}`, `ms_arxiv.tex`, lines 130, 133,
  139–144, 520–556, 839–849): `Papers.arxiv_2406_17734.billiardRotNum`,
  `Papers.arxiv_2406_17734.cosFiveThreeRatio`,
  `Papers.arxiv_2406_17734.strictMonoOn_billiardRotNum`,
  `Papers.arxiv_2406_17734.countable_not_irrational_billiardRotNum`,
  `Papers.arxiv_2406_17734.irrational_cosFiveThreeRatio_of_isAlgebraic_irrational`,
  `Papers.arxiv_2406_17734.irrational_billiardRotNum_of_isAlgebraic_irrational`.

## Formalization Notes

* Line 839 of `ms_arxiv.tex` writes $2\cos(\alpha)\cos(4\alpha) = \cos(5\alpha) - \cos(3\alpha)$
  in prose; the correct product-to-sum identity is
  $2\cos(\alpha)\cos(4\alpha) = \cos(5\alpha) + \cos(3\alpha)$
  (`Papers.arxiv_2406_17734.two_mul_cos_mul_cos_four_mul`), under which the rotation number
  formula
  $\omega = \cos(3\alpha)/(2\cos(\alpha)\cos(4\alpha)) = 1/(\cos(5\alpha)/\cos(3\alpha) + 1)$
  and the irrationality equivalence hold as stated.
-/

@[expose] public section

namespace Papers.arxiv_2406_17734

open Set Real

private lemma hasDerivAt_sin_mul (c α : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (c * x)) (c * Real.cos (c * α)) α := by
  have hm : HasDerivAt (fun x : ℝ ↦ c * x) c α := by
    simpa using (hasDerivAt_id α).const_mul c
  have h := (Real.hasDerivAt_sin (c * α)).comp α hm
  rw [mul_comm] at h
  exact h

private lemma hasDerivAt_cos_mul (c α : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos (c * x)) (-c * Real.sin (c * α)) α := by
  have hm : HasDerivAt (fun x : ℝ ↦ c * x) c α := by
    simpa using (hasDerivAt_id α).const_mul c
  have h := (Real.hasDerivAt_cos (c * α)).comp α hm
  rw [show -Real.sin (c * α) * c = -c * Real.sin (c * α) by ring] at h
  exact h

section CriticalBaseAngle

/-- The function $g(\alpha) = \sin(7\alpha) - \sin(3\alpha) + \sin(\alpha)$ whose unique root in
$(\pi/4, 3\pi/10)$ is the critical base angle. -/
noncomputable def criticalAngleFn (α : ℝ) : ℝ :=
  Real.sin (7 * α) - Real.sin (3 * α) + Real.sin α

lemma criticalAngleFn_def (α : ℝ) :
    criticalAngleFn α = Real.sin (7 * α) - Real.sin (3 * α) + Real.sin α :=
  rfl

/-- Derivative of `criticalAngleFn` at any real `α`. -/
theorem hasDerivAt_criticalAngleFn (α : ℝ) :
    HasDerivAt criticalAngleFn (7 * Real.cos (7 * α) - 3 * Real.cos (3 * α) + Real.cos α) α := by
  convert ((hasDerivAt_sin_mul 7 α).sub (hasDerivAt_sin_mul 3 α)).add (Real.hasDerivAt_sin α)
  ext x
  exact (criticalAngleFn_def x).symm

/-- On $(\pi/4, 3\pi/10)$, the derivative of `criticalAngleFn` is strictly positive. -/
theorem criticalAngleFn_deriv_pos {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    0 < 7 * Real.cos (7 * α) - 3 * Real.cos (3 * α) + Real.cos α := by
  have hpi := Real.pi_pos
  have hcos7 : 0 < Real.cos (7 * α) := by
    have hshift : Real.cos (7 * α) = Real.cos (7 * α - 2 * π) := by
      rw [← Real.cos_add_two_pi (7 * α - 2 * π), sub_add_cancel]
    rw [hshift]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hcos3 : Real.cos (3 * α) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1]) (by linarith [hα.2])
  have hcos1 : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
  linarith

/-- `criticalAngleFn` is strictly increasing on $[\pi/4, 3\pi/10]$. -/
theorem strictMonoOn_criticalAngleFn :
    StrictMonoOn criticalAngleFn (Icc (π / 4) (3 * π / 10)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact fun x _ ↦ (hasDerivAt_criticalAngleFn x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_criticalAngleFn x).deriv]
    exact criticalAngleFn_deriv_pos hx

/-- At $\alpha = \pi/4$, `criticalAngleFn (π / 4) < 0`. -/
theorem criticalAngleFn_pi_div_four : criticalAngleFn (π / 4) < 0 := by
  have h7 : Real.sin (7 * (π / 4)) = -Real.sin (π / 4) := by
    rw [show 7 * (π / 4) = -(π / 4) + 2 * π by ring, Real.sin_add_two_pi, Real.sin_neg]
  have h3 : Real.sin (3 * (π / 4)) = Real.sin (π / 4) := by
    rw [show 3 * (π / 4) = π - π / 4 by ring, Real.sin_pi_sub]
  rw [criticalAngleFn_def, h7, h3]
  have hpos : 0 < Real.sin (π / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  linarith

/-- At $\alpha = 2\pi/7$, `0 < criticalAngleFn (2 * π / 7)`. -/
theorem criticalAngleFn_two_pi_div_seven : 0 < criticalAngleFn (2 * π / 7) := by
  have h7 : Real.sin (7 * (2 * π / 7)) = 0 := by
    rw [show 7 * (2 * π / 7) = 2 * π by ring, Real.sin_two_pi]
  have h3 : Real.sin (3 * (2 * π / 7)) = Real.sin (π / 7) := by
    rw [show 3 * (2 * π / 7) = π - π / 7 by ring, Real.sin_pi_sub]
  rw [criticalAngleFn_def, h7, h3, zero_sub]
  have hlt : Real.sin (π / 7) < Real.sin (2 * π / 7) :=
    Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos])
  linarith

/-- At $\alpha = 3\pi/10$, `0 < criticalAngleFn (3 * π / 10)`. -/
theorem criticalAngleFn_three_pi_div_ten : 0 < criticalAngleFn (3 * π / 10) := by
  have h7 : Real.sin (7 * (3 * π / 10)) = Real.sin (π / 10) := by
    rw [show 7 * (3 * π / 10) = π / 10 + 2 * π by ring, Real.sin_add_two_pi]
  have h3 : Real.sin (3 * (3 * π / 10)) = Real.sin (π / 10) := by
    rw [show 3 * (3 * π / 10) = π - π / 10 by ring, Real.sin_pi_sub]
  rw [criticalAngleFn_def, h7, h3, sub_self, zero_add]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- There exists a unique $\alpha \in (\pi/4, 3\pi/10)$ satisfying `criticalAngleFn α = 0`. -/
theorem existsUnique_criticalBaseAngle :
    ∃! α, α ∈ Ioo (π / 4) (3 * π / 10) ∧ criticalAngleFn α = 0 := by
  have hle : π / 4 ≤ 3 * π / 10 := by linarith [Real.pi_pos]
  have hcont : ContinuousOn criticalAngleFn (Icc (π / 4) (3 * π / 10)) := fun x _ ↦
    (hasDerivAt_criticalAngleFn x).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Icc (criticalAngleFn (π / 4)) (criticalAngleFn (3 * π / 10)) :=
    ⟨criticalAngleFn_pi_div_four.le, criticalAngleFn_three_pi_div_ten.le⟩
  obtain ⟨α, hα_icc, hα_eq⟩ := intermediate_value_Icc hle hcont hmem
  have hne_l : α ≠ π / 4 := by rintro rfl; exact criticalAngleFn_pi_div_four.ne hα_eq
  have hne_r : α ≠ 3 * π / 10 := by rintro rfl; exact criticalAngleFn_three_pi_div_ten.ne' hα_eq
  have hα_ioo : α ∈ Ioo (π / 4) (3 * π / 10) :=
    ⟨lt_of_le_of_ne hα_icc.1 hne_l.symm, lt_of_le_of_ne hα_icc.2 hne_r⟩
  exact ⟨α, ⟨hα_ioo, hα_eq⟩, fun β ⟨hβ_ioo, hβ_eq⟩ ↦ strictMonoOn_criticalAngleFn.injOn
    (Ioo_subset_Icc_self hβ_ioo) (Ioo_subset_Icc_self hα_ioo) (hβ_eq.trans hα_eq.symm)⟩

/-- The critical base angle $\alpha_* \in (\pi/4, 2\pi/7)$ given as the unique root of
`criticalAngleFn` in $(\pi/4, 3\pi/10)$. -/
noncomputable def criticalBaseAngle : ℝ :=
  existsUnique_criticalBaseAngle.choose

/-- `criticalBaseAngle` lies in the wide interval $(\pi/4, 3\pi/10)$. -/
theorem criticalBaseAngle_mem_wide_Ioo :
    criticalBaseAngle ∈ Ioo (π / 4) (3 * π / 10) :=
  existsUnique_criticalBaseAngle.choose_spec.1.1

/-- `criticalBaseAngle` is a root of `criticalAngleFn`. -/
@[simp, grind =]
theorem criticalAngleFn_criticalBaseAngle : criticalAngleFn criticalBaseAngle = 0 :=
  existsUnique_criticalBaseAngle.choose_spec.1.2

/-- `criticalBaseAngle` lies in $(\pi/4, 2\pi/7)$. -/
theorem criticalBaseAngle_mem_Ioo : criticalBaseAngle ∈ Ioo (π / 4) (2 * π / 7) := by
  refine ⟨criticalBaseAngle_mem_wide_Ioo.1, ?_⟩
  by_contra hle; push Not at hle
  have h27 : (2 * π / 7) ∈ Icc (π / 4) (3 * π / 10) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmono := strictMonoOn_criticalAngleFn.monotoneOn
    h27 (Ioo_subset_Icc_self criticalBaseAngle_mem_wide_Ioo) hle
  linarith [criticalAngleFn_two_pi_div_seven, criticalAngleFn_criticalBaseAngle]

/-- Any root of `criticalAngleFn` in $(\pi/4, 3\pi/10)$ equals `criticalBaseAngle`. -/
theorem criticalBaseAngle_unique {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10))
    (h0 : criticalAngleFn α = 0) : α = criticalBaseAngle :=
  existsUnique_criticalBaseAngle.choose_spec.2 α ⟨hα, h0⟩

/-- On $(\alpha_*, 3\pi/10)$, `criticalAngleFn` is strictly positive. -/
theorem criticalAngleFn_pos_of_gt {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    0 < criticalAngleFn α := by
  have hα_icc : α ∈ Icc (π / 4) (3 * π / 10) :=
    ⟨(criticalBaseAngle_mem_wide_Ioo.1.trans hα.1).le, hα.2.le⟩
  simpa only [criticalAngleFn_criticalBaseAngle] using strictMonoOn_criticalAngleFn
    (Ioo_subset_Icc_self criticalBaseAngle_mem_wide_Ioo) hα_icc hα.1

/-- On $(\pi/4, \alpha_*)$, `criticalAngleFn` is strictly negative. -/
theorem criticalAngleFn_neg_of_lt {α : ℝ} (hα : α ∈ Ioo (π / 4) criticalBaseAngle) :
    criticalAngleFn α < 0 := by
  have hα_icc : α ∈ Icc (π / 4) (3 * π / 10) :=
    ⟨hα.1.le, (hα.2.trans criticalBaseAngle_mem_wide_Ioo.2).le⟩
  simpa only [criticalAngleFn_criticalBaseAngle] using strictMonoOn_criticalAngleFn
    hα_icc (Ioo_subset_Icc_self criticalBaseAngle_mem_wide_Ioo) hα.2

/-- The concrete witness base angle $\pi \sqrt{3} / 6$. -/
noncomputable def canonicalBaseAngle : ℝ :=
  π * Real.sqrt 3 / 6

lemma canonicalBaseAngle_def : canonicalBaseAngle = π * Real.sqrt 3 / 6 :=
  rfl

/-- The canonical base angle $\pi \sqrt{3} / 6$ belongs to $(\alpha_*, 3\pi/10)$. -/
theorem canonicalBaseAngle_mem_Ioo : canonicalBaseAngle ∈ Ioo criticalBaseAngle (3 * π / 10) := by
  have hpi := Real.pi_pos
  have hsqrt_gt : (12 : ℝ) / 7 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by positivity)]; norm_num
  have hsqrt_lt : Real.sqrt 3 < (9 : ℝ) / 5 := by
    rw [Real.sqrt_lt' (by positivity)]; norm_num
  have hleft : criticalBaseAngle < canonicalBaseAngle := calc
    criticalBaseAngle < 2 * π / 7 := criticalBaseAngle_mem_Ioo.2
    _ = π * (12 / 7) / 6 := by ring
    _ < π * Real.sqrt 3 / 6 := by nlinarith
  have hright : canonicalBaseAngle < 3 * π / 10 := calc
    canonicalBaseAngle = π * Real.sqrt 3 / 6 := rfl
    _ < π * (9 / 5) / 6 := by nlinarith
    _ = 3 * π / 10 := by ring
  exact ⟨hleft, hright⟩

/-- `canonicalBaseAngle / π` is algebraic over `ℚ`. -/
theorem isAlgebraic_canonicalBaseAngle_div_pi : IsAlgebraic ℚ (canonicalBaseAngle / π) := by
  rw [canonicalBaseAngle_def]
  have heq : π * Real.sqrt 3 / 6 / π = Real.sqrt 3 * ((1 / 6 : ℚ) : ℝ) := by
    field_simp [Real.pi_ne_zero]; norm_num
  rw [heq]
  have hsqrt3 : IsAlgebraic ℚ (Real.sqrt 3) :=
    IsAlgebraic.of_pow two_pos (by
      rw [Real.sq_sqrt (by norm_num)]
      exact_mod_cast isAlgebraic_natCast (R := ℚ) (A := ℝ) 3)
  exact hsqrt3.mul (isAlgebraic_algebraMap (1 / 6 : ℚ))

/-- `canonicalBaseAngle / π` is irrational. -/
theorem irrational_canonicalBaseAngle_div_pi : Irrational (canonicalBaseAngle / π) := by
  rw [canonicalBaseAngle_def]
  have heq : π * Real.sqrt 3 / 6 / π = Real.sqrt 3 / ((6 : ℚ) : ℝ) := by
    field_simp [Real.pi_ne_zero]; norm_num
  rw [heq]
  have hirr3 : Irrational (Real.sqrt 3) := by
    simpa using irrational_sqrt_natCast_iff.mpr Nat.prime_three.not_isSquare
  simpa [div_eq_mul_inv] using hirr3.div_ratCast (by norm_num : (6 : ℚ) ≠ 0)

end CriticalBaseAngle

section InductionAngle

/-- The induction-angle defining function
$g(\alpha, \phi) = \sin(6\alpha + \phi) - \sin(2\alpha + \phi) + \sin(\phi)$. -/
noncomputable def inductionAngleEqFn (α φ : ℝ) : ℝ :=
  Real.sin (6 * α + φ) - Real.sin (2 * α + φ) + Real.sin φ

lemma inductionAngleEqFn_def (α φ : ℝ) :
    inductionAngleEqFn α φ = Real.sin (6 * α + φ) - Real.sin (2 * α + φ) + Real.sin φ :=
  rfl

/-- Fourier expansion of `inductionAngleEqFn` as a linear combination of $\sin\phi$ and
$\cos\phi$. -/
theorem inductionAngleEqFn_eq_linear (α φ : ℝ) :
    inductionAngleEqFn α φ =
      (Real.cos (6 * α) - Real.cos (2 * α) + 1) * Real.sin φ +
        (Real.sin (6 * α) - Real.sin (2 * α)) * Real.cos φ := by
  rw [inductionAngleEqFn_def, Real.sin_add, Real.sin_add]
  ring

/-- On $[\pi/4, 3\pi/10]$, the cosine coefficient $\sin(6\alpha) - \sin(2\alpha)$ is strictly
negative. -/
theorem sin_six_mul_sub_sin_two_mul_neg {α : ℝ} (hα : α ∈ Icc (π / 4) (3 * π / 10)) :
    Real.sin (6 * α) - Real.sin (2 * α) < 0 := by
  have hpi := Real.pi_pos
  have hprod : Real.sin (6 * α) - Real.sin (2 * α) = 2 * Real.sin (2 * α) * Real.cos (4 * α) := by
    rw [Real.sin_sub_sin]; ring_nf
  rw [hprod]
  have hsin2 : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
  have hcos4 : Real.cos (4 * α) < 0 := by
    rw [show Real.cos (4 * α) = -Real.cos (4 * α - π) by
      rw [← Real.cos_add_pi (4 * α - π), sub_add_cancel], neg_lt_zero]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
  nlinarith

/-- Explicit smooth closed-form induction angle $\phi_*(\alpha)$ solving
`inductionAngleEqFn α φ = 0` on $(0, \pi)$ for $\alpha \in [\pi/4, 3\pi/10]$. -/
noncomputable def inductionAngle (α : ℝ) : ℝ :=
  π / 2 + Real.arctan
    ((Real.cos (6 * α) - Real.cos (2 * α) + 1) / (Real.sin (6 * α) - Real.sin (2 * α)))

lemma inductionAngle_def (α : ℝ) :
    inductionAngle α =
      π / 2 + Real.arctan
        ((Real.cos (6 * α) - Real.cos (2 * α) + 1) / (Real.sin (6 * α) - Real.sin (2 * α))) :=
  rfl

/-- For every real $\alpha$, `inductionAngle α` lies in $(0, \pi)$. -/
theorem inductionAngle_mem_Ioo (α : ℝ) : inductionAngle α ∈ Ioo 0 π := by
  let u := (Real.cos (6 * α) - Real.cos (2 * α) + 1) / (Real.sin (6 * α) - Real.sin (2 * α))
  rw [inductionAngle_def]
  exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan u],
    by linarith [Real.arctan_lt_pi_div_two u]⟩

/-- For $\alpha \in [\pi/4, 3\pi/10]$, `inductionAngle α` solves `inductionAngleEqFn α φ = 0`. -/
@[simp]
theorem inductionAngleEqFn_inductionAngle {α : ℝ} (hα : α ∈ Icc (π / 4) (3 * π / 10)) :
    inductionAngleEqFn α (inductionAngle α) = 0 := by
  let A := Real.cos (6 * α) - Real.cos (2 * α) + 1
  let B := Real.sin (6 * α) - Real.sin (2 * α)
  have hB : B ≠ 0 := (sin_six_mul_sub_sin_two_mul_neg hα).ne
  rw [inductionAngleEqFn_eq_linear, inductionAngle_def]
  change A * Real.sin (π / 2 + Real.arctan (A / B)) + B * Real.cos (π / 2 + Real.arctan (A / B)) = 0
  have hsin : Real.sin (π / 2 + Real.arctan (A / B)) = 1 / √(1 + (A / B) ^ 2) := by
    rw [add_comm, Real.sin_add_pi_div_two, Real.cos_arctan]
  have hcos : Real.cos (π / 2 + Real.arctan (A / B)) = -(A / B / √(1 + (A / B) ^ 2)) := by
    rw [add_comm, Real.cos_add_pi_div_two, Real.sin_arctan]
  rw [hsin, hcos]
  field_simp [hB]
  ring

/-- Key trigonometric identity relating `inductionAngleEqFn α φ` to $\sin(\phi_*(\alpha) - \phi)$
for $\alpha \in [\pi/4, 3\pi/10]$. -/
theorem inductionAngleEqFn_mul_sin_inductionAngle {α : ℝ} (hα : α ∈ Icc (π / 4) (3 * π / 10))
    (φ : ℝ) :
    inductionAngleEqFn α φ * Real.sin (inductionAngle α) =
      (Real.sin (6 * α) - Real.sin (2 * α)) * Real.sin (inductionAngle α - φ) := by
  set φ₀ := inductionAngle α
  set A := Real.cos (6 * α) - Real.cos (2 * α) + 1
  set B := Real.sin (6 * α) - Real.sin (2 * α)
  have h0 : A * Real.sin φ₀ + B * Real.cos φ₀ = 0 := by
    simpa [inductionAngleEqFn_eq_linear, φ₀, A, B] using inductionAngleEqFn_inductionAngle hα
  rw [inductionAngleEqFn_eq_linear, Real.sin_sub]
  linear_combination Real.sin φ * h0

/-- Any solution $\phi \in (0, \pi)$ to `inductionAngleEqFn α φ = 0` for
$\alpha \in [\pi/4, 3\pi/10]$ equals `inductionAngle α`. -/
theorem inductionAngle_unique {α φ : ℝ} (hα : α ∈ Icc (π / 4) (3 * π / 10)) (hφ : φ ∈ Ioo 0 π)
    (h0 : inductionAngleEqFn α φ = 0) : φ = inductionAngle α := by
  have hid := inductionAngleEqFn_mul_sin_inductionAngle hα φ
  rw [h0, zero_mul] at hid
  have hB : Real.sin (6 * α) - Real.sin (2 * α) ≠ 0 := (sin_six_mul_sub_sin_two_mul_neg hα).ne
  have hsin0 : Real.sin (inductionAngle α - φ) = 0 := (mul_eq_zero.mp hid.symm).resolve_left hB
  have hmem := inductionAngle_mem_Ioo α
  rcases lt_trichotomy (inductionAngle α) φ with hlt | heq | hgt
  · have hneg : Real.sin (inductionAngle α - φ) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hmem.1, hφ.2])
    exact False.elim (hneg.ne hsin0)
  · exact heq.symm
  · have hpos : 0 < Real.sin (inductionAngle α - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hmem.2, hφ.1])
    exact False.elim (hpos.ne' hsin0)

/-- For every $\alpha \in [\pi/4, 3\pi/10]$, there exists a unique $\phi \in (0, \pi)$ solving
`inductionAngleEqFn α φ = 0`. -/
theorem existsUnique_inductionAngle {α : ℝ} (hα : α ∈ Icc (π / 4) (3 * π / 10)) :
    ∃! φ, φ ∈ Ioo 0 π ∧ inductionAngleEqFn α φ = 0 :=
  ⟨inductionAngle α, ⟨inductionAngle_mem_Ioo α, inductionAngleEqFn_inductionAngle hα⟩,
    fun _ ⟨hφ, h0⟩ ↦ inductionAngle_unique hα hφ h0⟩

/-- On $(0, \pi)$, `inductionAngleEqFn α φ < 0` holds if and only if `φ < inductionAngle α`. -/
theorem inductionAngleEqFn_neg_iff {α φ : ℝ} (hα : α ∈ Icc (π / 4) (3 * π / 10))
    (hφ : φ ∈ Ioo 0 π) : inductionAngleEqFn α φ < 0 ↔ φ < inductionAngle α := by
  have hmem := inductionAngle_mem_Ioo α
  have hsin_pos : 0 < Real.sin (inductionAngle α) := Real.sin_pos_of_mem_Ioo hmem
  have hB : Real.sin (6 * α) - Real.sin (2 * α) < 0 := sin_six_mul_sub_sin_two_mul_neg hα
  have hid := inductionAngleEqFn_mul_sin_inductionAngle hα φ
  constructor
  · intro hlt
    have hmul : (Real.sin (6 * α) - Real.sin (2 * α)) * Real.sin (inductionAngle α - φ) < 0 :=
      hid ▸ mul_neg_of_neg_of_pos hlt hsin_pos
    have hsin_diff : 0 < Real.sin (inductionAngle α - φ) := by nlinarith
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · rw [heq, sub_self, Real.sin_zero] at hsin_diff; exact lt_irrefl 0 hsin_diff
    · exact absurd hsin_diff (not_lt_of_gt
        (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hmem.1, hφ.2])))
  · intro hlt
    have hsin_diff : 0 < Real.sin (inductionAngle α - φ) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hmem.2, hφ.1])
    have hmul : inductionAngleEqFn α φ * Real.sin (inductionAngle α) < 0 :=
      hid.symm ▸ mul_neg_of_neg_of_pos hB hsin_diff
    nlinarith

/-- On $(0, \pi)$, `0 < inductionAngleEqFn α φ` holds if and only if `inductionAngle α < φ`. -/
theorem inductionAngleEqFn_pos_iff {α φ : ℝ} (hα : α ∈ Icc (π / 4) (3 * π / 10))
    (hφ : φ ∈ Ioo 0 π) : 0 < inductionAngleEqFn α φ ↔ inductionAngle α < φ := by
  have hmem := inductionAngle_mem_Ioo α
  have hsin_pos : 0 < Real.sin (inductionAngle α) := Real.sin_pos_of_mem_Ioo hmem
  have hB : Real.sin (6 * α) - Real.sin (2 * α) < 0 := sin_six_mul_sub_sin_two_mul_neg hα
  have hid := inductionAngleEqFn_mul_sin_inductionAngle hα φ
  constructor
  · intro hgt
    have hmul : 0 < (Real.sin (6 * α) - Real.sin (2 * α)) * Real.sin (inductionAngle α - φ) :=
      hid ▸ mul_pos hgt hsin_pos
    have hsin_diff : Real.sin (inductionAngle α - φ) < 0 := by nlinarith
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, sub_self, Real.sin_zero] at hsin_diff; exact lt_irrefl 0 hsin_diff
    · exact absurd hsin_diff (not_lt_of_gt
        (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hmem.2, hφ.1])))
  · intro hlt
    have hsin_diff : Real.sin (inductionAngle α - φ) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [hmem.1, hφ.2])
    have hmul : 0 < inductionAngleEqFn α φ * Real.sin (inductionAngle α) :=
      hid.symm ▸ mul_pos_of_neg_of_neg hB hsin_diff
    nlinarith

end InductionAngle

section InductionAngleBounds

/-- At the critical base angle $\alpha_*$, `inductionAngle α_* = α_*`. -/
theorem inductionAngle_criticalBaseAngle :
    inductionAngle criticalBaseAngle = criticalBaseAngle := by
  have hcrit_icc : criticalBaseAngle ∈ Icc (π / 4) (3 * π / 10) :=
    Ioo_subset_Icc_self criticalBaseAngle_mem_wide_Ioo
  have hcrit_ioo : criticalBaseAngle ∈ Ioo 0 π :=
    ⟨by linarith [criticalBaseAngle_mem_wide_Ioo.1, Real.pi_pos],
     by linarith [criticalBaseAngle_mem_wide_Ioo.2, Real.pi_pos]⟩
  have heq : inductionAngleEqFn criticalBaseAngle criticalBaseAngle = 0 := by
    have hfn : inductionAngleEqFn criticalBaseAngle criticalBaseAngle =
        criticalAngleFn criticalBaseAngle := by
      rw [inductionAngleEqFn_def, criticalAngleFn_def]; ring_nf
    rw [hfn, criticalAngleFn_criticalBaseAngle]
  exact (inductionAngle_unique hcrit_icc hcrit_ioo heq).symm

/-- For $\alpha \in (\pi/4, 3\pi/10)$, $\pi/2 < \alpha + \phi_*(\alpha)$. -/
theorem pi_div_two_lt_add_inductionAngle {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    π / 2 < α + inductionAngle α := by
  have hpi := Real.pi_pos
  have hφ : π / 2 - α ∈ Ioo 0 π := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hlt : π / 2 - α < inductionAngle α := by
    rw [← inductionAngleEqFn_neg_iff (Ioo_subset_Icc_self hα) hφ]
    have hcalc : inductionAngleEqFn α (π / 2 - α) = Real.cos (5 * α) := by
      rw [inductionAngleEqFn_def,
        show 6 * α + (π / 2 - α) = 5 * α + π / 2 by ring,
        show 2 * α + (π / 2 - α) = α + π / 2 by ring,
        show π / 2 - α = -α + π / 2 by ring,
        Real.sin_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_neg]
      ring
    rw [hcalc]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1]) (by linarith [hα.2])
  linarith

/-- For $\alpha \in (\pi/4, 3\pi/10)$, $6\alpha + \phi_*(\alpha) < 2\pi$. -/
theorem six_mul_add_inductionAngle_lt_two_pi {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    6 * α + inductionAngle α < 2 * π := by
  have hpi := Real.pi_pos
  have hφ : 2 * π - 6 * α ∈ Ioo 0 π := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hlt : inductionAngle α < 2 * π - 6 * α := by
    rw [← inductionAngleEqFn_pos_iff (Ioo_subset_Icc_self hα) hφ]
    have hcalc : inductionAngleEqFn α (2 * π - 6 * α) =
        -2 * Real.cos (5 * α) * Real.sin α := by
      rw [inductionAngleEqFn_def,
        show 6 * α + (2 * π - 6 * α) = 2 * π by ring,
        show 2 * α + (2 * π - 6 * α) = -(4 * α) + 2 * π by ring,
        show 2 * π - 6 * α = -(6 * α) + 2 * π by ring,
        Real.sin_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_neg, Real.sin_neg]
      have hsub : Real.sin (6 * α) - Real.sin (4 * α) = 2 * Real.cos (5 * α) * Real.sin α := by
        rw [Real.sin_sub_sin]; ring_nf
      linarith
    rw [hcalc]
    have hcos5 : Real.cos (5 * α) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1]) (by linarith [hα.2])
    have hsin1 : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
    nlinarith
  linarith

/-- For $\alpha \in (\pi/4, 3\pi/10)$, $\pi < 3\alpha + \phi_*(\alpha)$. -/
theorem pi_lt_three_mul_add_inductionAngle {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    π < 3 * α + inductionAngle α := by
  linarith [pi_div_two_lt_add_inductionAngle hα, hα.1]

/-- For $\alpha \in (\pi/4, 3\pi/10)$, $2\pi < 7\alpha + \phi_*(\alpha)$. -/
theorem two_pi_lt_seven_mul_add_inductionAngle {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    2 * π < 7 * α + inductionAngle α := by
  linarith [pi_div_two_lt_add_inductionAngle hα, hα.1]

/-- `inductionAngle` is strictly decreasing on $[\pi/4, 3\pi/10]$. -/
theorem strictAntiOn_inductionAngle :
    StrictAntiOn inductionAngle (Icc (π / 4) (3 * π / 10)) := by
  let A : ℝ → ℝ := fun α ↦ Real.cos (6 * α) - Real.cos (2 * α) + 1
  let B : ℝ → ℝ := fun α ↦ Real.sin (6 * α) - Real.sin (2 * α)
  let q : ℝ → ℝ := fun α ↦ A α / B α
  have hderiv : ∀ α, HasDerivAt A (-6 * Real.sin (6 * α) + 2 * Real.sin (2 * α)) α ∧
      HasDerivAt B (6 * Real.cos (6 * α) - 2 * Real.cos (2 * α)) α := fun α ↦
    ⟨(by
        convert ((hasDerivAt_cos_mul 6 α).sub (hasDerivAt_cos_mul 2 α)).add
          (hasDerivAt_const α (1 : ℝ)) using 1
        ring),
     (by convert (hasDerivAt_sin_mul 6 α).sub (hasDerivAt_sin_mul 2 α) using 1)⟩
  have hq_cont : ContinuousOn q (Icc (π / 4) (3 * π / 10)) := fun α hα ↦
    ((hderiv α).1.continuousAt.div (hderiv α).2.continuousAt
      (sin_six_mul_sub_sin_two_mul_neg hα).ne).continuousWithinAt
  have hq_anti : StrictAntiOn q (Icc (π / 4) (3 * π / 10)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hq_cont fun α hα ↦ ?_
    rw [interior_Icc] at hα
    have hpi := Real.pi_pos
    have hB : B α ≠ 0 := (sin_six_mul_sub_sin_two_mul_neg (Ioo_subset_Icc_self hα)).ne
    have hd : HasDerivAt q
        (((-6 * Real.sin (6 * α) + 2 * Real.sin (2 * α)) * B α -
          A α * (6 * Real.cos (6 * α) - 2 * Real.cos (2 * α))) / B α ^ 2) α := by
      convert (hderiv α).1.div (hderiv α).2 hB
    rw [hd.deriv]
    have h6sq := Real.sin_sq_add_cos_sq (6 * α)
    have h2sq := Real.sin_sq_add_cos_sq (2 * α)
    have h4cos : Real.cos (4 * α) =
        Real.cos (6 * α) * Real.cos (2 * α) + Real.sin (6 * α) * Real.sin (2 * α) := by
      rw [show 4 * α = 6 * α - 2 * α by ring, Real.cos_sub]
    have hnum_id :
        (-6 * Real.sin (6 * α) + 2 * Real.sin (2 * α)) * B α -
          A α * (6 * Real.cos (6 * α) - 2 * Real.cos (2 * α)) =
          -8 + 8 * Real.cos (4 * α) - 6 * Real.cos (6 * α) + 2 * Real.cos (2 * α) := by
      dsimp [A, B]; linear_combination -6 * h6sq - 2 * h2sq - 8 * h4cos
    have hcos4 : Real.cos (4 * α) < 0 := by
      rw [show Real.cos (4 * α) = -Real.cos (4 * α - π) by
        rw [← Real.cos_add_pi (4 * α - π), sub_add_cancel], neg_lt_zero]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hcos6 : 0 < Real.cos (6 * α) := by
      rw [show Real.cos (6 * α) = Real.cos (6 * α - 2 * π) by
        rw [← Real.cos_add_two_pi (6 * α - 2 * π), sub_add_cancel]]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩
    have hcos2 : Real.cos (2 * α) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1]) (by linarith [hα.2])
    exact div_neg_of_neg_of_pos (by rw [hnum_id]; linarith) (sq_pos_of_ne_zero hB)
  intro α hα β hβ hlt
  rw [inductionAngle_def, inductionAngle_def]
  linarith [Real.arctan_strictMono (hq_anti hα hβ hlt)]

/-- For $\alpha \in (\alpha_*, 3\pi/10)$, $\phi_*(\alpha) < \alpha$. -/
theorem inductionAngle_lt_self {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    inductionAngle α < α := by
  have hcrit_icc : criticalBaseAngle ∈ Icc (π / 4) (3 * π / 10) :=
    Ioo_subset_Icc_self criticalBaseAngle_mem_wide_Ioo
  have hα_icc : α ∈ Icc (π / 4) (3 * π / 10) :=
    ⟨(criticalBaseAngle_mem_wide_Ioo.1.trans hα.1).le, hα.2.le⟩
  calc inductionAngle α
    _ < inductionAngle criticalBaseAngle := strictAntiOn_inductionAngle hcrit_icc hα_icc hα.1
    _ = criticalBaseAngle := inductionAngle_criticalBaseAngle
    _ < α := hα.1

/-- Combined induction-angle bounds for $\alpha \in (\alpha_*, 3\pi/10)$. -/
theorem inductionAngle_bounds {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    0 < inductionAngle α ∧ inductionAngle α < α ∧ π / 2 < α + inductionAngle α ∧
      π < 3 * α + inductionAngle α ∧ 6 * α + inductionAngle α < 2 * π ∧
        2 * π < 7 * α + inductionAngle α := by
  have hwide : α ∈ Ioo (π / 4) (3 * π / 10) := ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩
  exact ⟨(inductionAngle_mem_Ioo α).1, inductionAngle_lt_self hα,
    pi_div_two_lt_add_inductionAngle hwide, pi_lt_three_mul_add_inductionAngle hwide,
    six_mul_add_inductionAngle_lt_two_pi hwide, two_pi_lt_seven_mul_add_inductionAngle hwide⟩

/-- For $\alpha \in (\alpha_*, 3\pi/10)$, $2\alpha + \phi_*(\alpha) < \pi$. -/
theorem two_mul_add_inductionAngle_lt_pi {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    2 * α + inductionAngle α < π := by
  have hwide : α ∈ Ioo (π / 4) (3 * π / 10) := ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩
  linarith [six_mul_add_inductionAngle_lt_two_pi hwide, hwide.1]

/-- For $\alpha \in (\alpha_*, 3\pi/10)$, $\cos(\alpha + \phi_*(\alpha)) < 0$. -/
theorem cos_add_inductionAngle_neg {α : ℝ} (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    Real.cos (α + inductionAngle α) < 0 := by
  have hwide : α ∈ Ioo (π / 4) (3 * π / 10) := ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩
  have h1 : π / 2 < α + inductionAngle α := pi_div_two_lt_add_inductionAngle hwide
  have h2 : α + inductionAngle α < π + π / 2 := by
    linarith [two_mul_add_inductionAngle_lt_pi hα, hwide.1, Real.pi_pos]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt h1 h2

/-- For $\alpha \in (\alpha_*, 3\pi/10)$, $\sin(3\alpha + \phi_*(\alpha)) < 0$. -/
theorem sin_three_mul_add_inductionAngle_neg {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    Real.sin (3 * α + inductionAngle α) < 0 := by
  have hpi := Real.pi_pos
  have hwide : α ∈ Ioo (π / 4) (3 * π / 10) := ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩
  rw [show Real.sin (3 * α + inductionAngle α) = -Real.sin (3 * α + inductionAngle α - π) by
    rw [← Real.sin_add_pi (3 * α + inductionAngle α - π), sub_add_cancel], neg_lt_zero]
  exact Real.sin_pos_of_pos_of_lt_pi
    (by linarith [pi_lt_three_mul_add_inductionAngle hwide])
    (by linarith [six_mul_add_inductionAngle_lt_two_pi hwide, hwide.1])

/-- For $\alpha \in (\alpha_*, 3\pi/10)$, $\cos(5\alpha + \phi_*(\alpha)) > 0$. -/
theorem cos_five_mul_add_inductionAngle_pos {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    0 < Real.cos (5 * α + inductionAngle α) := by
  have hpi := Real.pi_pos
  have hwide : α ∈ Ioo (π / 4) (3 * π / 10) := ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩
  rw [show Real.cos (5 * α + inductionAngle α) = Real.cos (5 * α + inductionAngle α - 2 * π) by
    rw [← Real.cos_add_two_pi (5 * α + inductionAngle α - 2 * π), sub_add_cancel]]
  exact Real.cos_pos_of_mem_Ioo
    ⟨by linarith [pi_div_two_lt_add_inductionAngle hwide, hwide.1],
     by linarith [six_mul_add_inductionAngle_lt_two_pi hwide, hwide.1]⟩

end InductionAngleBounds

section RotationNumber

/-- The rotation number $\omega(\alpha) = \cos(3\alpha) / (2\cos(\alpha)\cos(4\alpha))$ of the
induced map on the base of the isosceles triangle. -/
noncomputable def billiardRotNum (α : ℝ) : ℝ :=
  Real.cos (3 * α) / (2 * Real.cos α * Real.cos (4 * α))

lemma billiardRotNum_def (α : ℝ) :
    billiardRotNum α = Real.cos (3 * α) / (2 * Real.cos α * Real.cos (4 * α)) :=
  rfl

/-- The trigonometric ratio $\cos(5\alpha) / \cos(3\alpha)$. -/
noncomputable def cosFiveThreeRatio (α : ℝ) : ℝ :=
  Real.cos (5 * α) / Real.cos (3 * α)

lemma cosFiveThreeRatio_def (α : ℝ) :
    cosFiveThreeRatio α = Real.cos (5 * α) / Real.cos (3 * α) :=
  rfl

/-- On $(\pi/4, 3\pi/10)$, $\cos(\alpha) > 0$. -/
theorem cos_pos_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    0 < Real.cos α := by
  have hpi := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩

/-- On $(\pi/4, 3\pi/10)$, $\cos(3\alpha) < 0$. -/
theorem cos_three_mul_neg_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    Real.cos (3 * α) < 0 := by
  have hpi := Real.pi_pos
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1]) (by linarith [hα.2])

/-- On $(\pi/4, 3\pi/10)$, $\cos(4\alpha) < 0$. -/
theorem cos_four_mul_neg_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    Real.cos (4 * α) < 0 := by
  have hpi := Real.pi_pos
  rw [show Real.cos (4 * α) = -Real.cos (4 * α - π) by
    rw [← Real.cos_add_pi (4 * α - π), sub_add_cancel], neg_lt_zero]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1], by linarith [hα.2]⟩

/-- On $(\pi/4, 3\pi/10)$, $\cos(5\alpha) < 0$. -/
theorem cos_five_mul_neg_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    Real.cos (5 * α) < 0 := by
  have hpi := Real.pi_pos
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hα.1]) (by linarith [hα.2])

/-- On $(\pi/4, 3\pi/10)$, `cosFiveThreeRatio α > 0`. -/
theorem cosFiveThreeRatio_pos_of_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    0 < cosFiveThreeRatio α := by
  rw [cosFiveThreeRatio_def]
  exact div_pos_of_neg_of_neg (cos_five_mul_neg_of_mem_Ioo hα) (cos_three_mul_neg_of_mem_Ioo hα)

/-- Product-to-sum identity $2\cos(\alpha)\cos(4\alpha) = \cos(5\alpha) + \cos(3\alpha)$. -/
theorem two_mul_cos_mul_cos_four_mul (α : ℝ) :
    2 * Real.cos α * Real.cos (4 * α) = Real.cos (5 * α) + Real.cos (3 * α) := by
  rw [show 5 * α = 4 * α + α by ring, show 3 * α = 4 * α - α by ring,
    Real.cos_add, Real.cos_sub]
  ring

/-- On the entire admissible interval $(\alpha_*, 3\pi/10)$, the minus-sign variant
$2\cos(\alpha)\cos(4\alpha) = \cos(5\alpha) - \cos(3\alpha)$ fails identically. -/
theorem two_mul_cos_mul_cos_four_mul_ne_sub_of_mem_Ioo {α : ℝ}
    (hα : α ∈ Ioo criticalBaseAngle (3 * π / 10)) :
    2 * Real.cos α * Real.cos (4 * α) ≠ Real.cos (5 * α) - Real.cos (3 * α) := by
  intro heq
  have hplus := two_mul_cos_mul_cos_four_mul α
  have hcos3 : Real.cos (3 * α) < 0 :=
    cos_three_mul_neg_of_mem_Ioo ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1, hα.2⟩
  linarith

/-- Counterexample in $(\alpha_*, 3\pi/10)$ ($\alpha = 2\pi/7$) to the minus-sign variant
$2\cos(\alpha)\cos(4\alpha) = \cos(5\alpha) - \cos(3\alpha)$. -/
theorem two_mul_cos_mul_cos_four_mul_ne_sub_at_two_pi_div_seven :
    (2 * π / 7) ∈ Ioo criticalBaseAngle (3 * π / 10) ∧
      2 * Real.cos (2 * π / 7) * Real.cos (4 * (2 * π / 7)) ≠
        Real.cos (5 * (2 * π / 7)) - Real.cos (3 * (2 * π / 7)) := by
  have hmem : (2 * π / 7) ∈ Ioo criticalBaseAngle (3 * π / 10) :=
    ⟨criticalBaseAngle_mem_Ioo.2, by linarith [Real.pi_pos]⟩
  exact ⟨hmem, two_mul_cos_mul_cos_four_mul_ne_sub_of_mem_Ioo hmem⟩

/-- On $(\pi/4, 3\pi/10)$, $\omega(\alpha) = 1 / (\cos(5\alpha)/\cos(3\alpha) + 1)$. -/
theorem billiardRotNum_eq_inv_cosFiveThreeRatio_add_one {α : ℝ}
    (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    billiardRotNum α = 1 / (cosFiveThreeRatio α + 1) := by
  have hcos3 : Real.cos (3 * α) ≠ 0 := (cos_three_mul_neg_of_mem_Ioo hα).ne
  have hpos : 0 < cosFiveThreeRatio α + 1 := by linarith [cosFiveThreeRatio_pos_of_mem_Ioo hα]
  rw [billiardRotNum_def, two_mul_cos_mul_cos_four_mul, cosFiveThreeRatio_def]
  field_simp [hcos3, hpos.ne']

/-- On $(\pi/4, 3\pi/10)$, $\omega(\alpha) \in (0, 1)$. -/
theorem billiardRotNum_mem_Ioo {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    billiardRotNum α ∈ Ioo 0 1 := by
  rw [billiardRotNum_eq_inv_cosFiveThreeRatio_add_one hα]
  have hpos : 0 < cosFiveThreeRatio α := cosFiveThreeRatio_pos_of_mem_Ioo hα
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- `cosFiveThreeRatio` is continuous on $(\pi/4, 3\pi/10)$. -/
theorem continuousOn_cosFiveThreeRatio :
    ContinuousOn cosFiveThreeRatio (Ioo (π / 4) (3 * π / 10)) := by
  intro α hα
  have h5 : ContinuousAt (fun x : ℝ ↦ Real.cos (5 * x)) α :=
    Real.continuous_cos.continuousAt.comp (continuous_const.mul continuous_id).continuousAt
  have h3 : ContinuousAt (fun x : ℝ ↦ Real.cos (3 * x)) α :=
    Real.continuous_cos.continuousAt.comp (continuous_const.mul continuous_id).continuousAt
  exact (h5.div h3 (cos_three_mul_neg_of_mem_Ioo hα).ne).continuousWithinAt

/-- `cosFiveThreeRatio` is strictly decreasing on $(\pi/4, 3\pi/10)$. -/
theorem strictAntiOn_cosFiveThreeRatio :
    StrictAntiOn cosFiveThreeRatio (Ioo (π / 4) (3 * π / 10)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) continuousOn_cosFiveThreeRatio ?_
  intro α hα
  rw [interior_Ioo] at hα
  have hpi := Real.pi_pos
  have hcos3 : Real.cos (3 * α) ≠ 0 := (cos_three_mul_neg_of_mem_Ioo hα).ne
  have hdiv : HasDerivAt cosFiveThreeRatio
      ((-5 * Real.sin (5 * α) * Real.cos (3 * α) -
        Real.cos (5 * α) * (-3 * Real.sin (3 * α))) / Real.cos (3 * α) ^ 2) α := by
    convert (hasDerivAt_cos_mul 5 α).div (hasDerivAt_cos_mul 3 α) hcos3
    ext x
    exact (cosFiveThreeRatio_def x).symm
  rw [hdiv.deriv]
  have hnum_id :
      -5 * Real.sin (5 * α) * Real.cos (3 * α) -
        Real.cos (5 * α) * (-3 * Real.sin (3 * α)) =
        -4 * Real.sin (2 * α) - Real.sin (8 * α) := by
    have hs2 : Real.sin (2 * α) =
        Real.sin (5 * α) * Real.cos (3 * α) - Real.cos (5 * α) * Real.sin (3 * α) := by
      rw [show 2 * α = 5 * α - 3 * α by ring, Real.sin_sub]
    have hs8 : Real.sin (8 * α) =
        Real.sin (5 * α) * Real.cos (3 * α) + Real.cos (5 * α) * Real.sin (3 * α) := by
      rw [show 8 * α = 5 * α + 3 * α by ring, Real.sin_add]
    rw [hs2, hs8]; ring
  have hsin2 : 0 < Real.sin (2 * α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
  have hsin8 : 0 < Real.sin (8 * α) := by
    rw [show Real.sin (8 * α) = Real.sin (8 * α - 2 * π) by
      rw [← Real.sin_add_two_pi (8 * α - 2 * π), sub_add_cancel]]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2])
  have hnum_neg :
      -5 * Real.sin (5 * α) * Real.cos (3 * α) -
        Real.cos (5 * α) * (-3 * Real.sin (3 * α)) < 0 := by
    rw [hnum_id]; linarith
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_ne_zero hcos3)

/-- `billiardRotNum` is continuous on $(\pi/4, 3\pi/10)$. -/
theorem continuousOn_billiardRotNum :
    ContinuousOn billiardRotNum (Ioo (π / 4) (3 * π / 10)) := by
  intro α hα
  have hcos1 : ContinuousAt (fun x : ℝ ↦ Real.cos x) α := Real.continuous_cos.continuousAt
  have hcos3 : ContinuousAt (fun x : ℝ ↦ Real.cos (3 * x)) α :=
    Real.continuous_cos.continuousAt.comp (continuous_const.mul continuous_id).continuousAt
  have hcos4 : ContinuousAt (fun x : ℝ ↦ Real.cos (4 * x)) α :=
    Real.continuous_cos.continuousAt.comp (continuous_const.mul continuous_id).continuousAt
  have hden : 2 * Real.cos α * Real.cos (4 * α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (cos_pos_of_mem_Ioo hα).ne')
      (cos_four_mul_neg_of_mem_Ioo hα).ne
  exact (hcos3.div ((continuousAt_const.mul hcos1).mul hcos4) hden).continuousWithinAt

/-- `billiardRotNum` is strictly increasing on $(\pi/4, 3\pi/10)$. -/
theorem strictMonoOn_billiardRotNum :
    StrictMonoOn billiardRotNum (Ioo (π / 4) (3 * π / 10)) := by
  intro α hα β hβ hlt
  rw [billiardRotNum_eq_inv_cosFiveThreeRatio_add_one hα,
    billiardRotNum_eq_inv_cosFiveThreeRatio_add_one hβ]
  have hanti := strictAntiOn_cosFiveThreeRatio hα hβ hlt
  have hpos_β : 0 < cosFiveThreeRatio β + 1 := by linarith [cosFiveThreeRatio_pos_of_mem_Ioo hβ]
  exact one_div_lt_one_div_of_lt hpos_β (by linarith)

/-- For $\alpha \in (\pi/4, 3\pi/10)$, `billiardRotNum α` is irrational if and only if
`cosFiveThreeRatio α` is irrational. -/
theorem irrational_billiardRotNum_iff {α : ℝ} (hα : α ∈ Ioo (π / 4) (3 * π / 10)) :
    Irrational (billiardRotNum α) ↔ Irrational (cosFiveThreeRatio α) := by
  rw [billiardRotNum_eq_inv_cosFiveThreeRatio_add_one hα]
  have hne : cosFiveThreeRatio α + 1 ≠ 0 := by linarith [cosFiveThreeRatio_pos_of_mem_Ioo hα]
  constructor
  · intro h ⟨q, hq⟩
    have hq0 : (q : ℝ) + 1 ≠ 0 := by rw [hq]; exact hne
    have hq1 : q + 1 ≠ 0 := by exact_mod_cast hq0
    refine h ⟨(q + 1)⁻¹, ?_⟩
    push_cast; rw [hq, one_div]
  · intro h ⟨q, hq⟩
    have hq0 : q ≠ 0 := by
      rintro rfl
      rw [Rat.cast_zero] at hq
      exact absurd hq.symm (one_div_ne_zero hne)
    refine h ⟨q⁻¹ - 1, ?_⟩
    push_cast
    have heq : 1 / (cosFiveThreeRatio α + 1) = (q : ℝ) := hq.symm
    have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    field_simp [hne, hqR] at heq ⊢
    linarith

/-- The set of angles $\alpha \in (\alpha_*, 3\pi/10)$ with rational rotation number is
countable. -/
theorem countable_not_irrational_billiardRotNum :
    {α ∈ Ioo criticalBaseAngle (3 * π / 10) | ¬ Irrational (billiardRotNum α)}.Countable := by
  have hsub : {α ∈ Ioo criticalBaseAngle (3 * π / 10) | ¬ Irrational (billiardRotNum α)} ⊆
      Ioo (π / 4) (3 * π / 10) := fun α hα ↦
    ⟨criticalBaseAngle_mem_wide_Ioo.1.trans hα.1.1, hα.1.2⟩
  have hinj : InjOn billiardRotNum
      {α ∈ Ioo criticalBaseAngle (3 * π / 10) | ¬ Irrational (billiardRotNum α)} :=
    strictMonoOn_billiardRotNum.injOn.mono hsub
  have hmaps : MapsTo billiardRotNum
      {α ∈ Ioo criticalBaseAngle (3 * π / 10) | ¬ Irrational (billiardRotNum α)}
      (Set.range ((↑) : ℚ → ℝ)) := fun _ hα ↦ by
    by_contra hmem
    exact hα.2 hmem
  exact hmaps.countable_of_injOn hinj (Set.countable_range _)

/-- Gelfond--Schneider rationality criterion: if $\alpha/\pi$ is algebraic and irrational, then
$\cos(5\alpha)/\cos(3\alpha)$ is irrational. -/
theorem irrational_cosFiveThreeRatio_of_isAlgebraic_irrational {α : ℝ}
    (halg : IsAlgebraic ℚ (α / π)) (hirr : Irrational (α / π)) :
    Irrational (cosFiveThreeRatio α) := by
  intro ⟨q, hq⟩
  set β : ℂ := Complex.I * ((α / π : ℝ) : ℂ)
  have hI_alg : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow two_pos (by rw [Complex.I_sq]; exact (isAlgebraic_one (R := ℚ)).neg)
  have hβ_irr : ∀ r : ℚ, Complex.I * β ≠ r := by
    intro r hr
    have hI : Complex.I * β = -((α / π : ℝ) : ℂ) := by
      dsimp [β]; rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    have hre := congr_arg Complex.re (hI ▸ hr)
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.ratCast_re] at hre
    exact hirr ⟨-r, by push_cast; linarith⟩
  have htrans_exp : Transcendental ℚ (Complex.exp (β * Real.pi)) :=
    Complex.transcendental_rat_exp_mul_pi (hI_alg.mul halg.algebraMap) hβ_irr
  have hexp_eq : β * (Real.pi : ℂ) = (α : ℂ) * Complex.I := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp [β]; rw [Complex.ofReal_div]; field_simp [hpi]
  rw [hexp_eq] at htrans_exp
  set z : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hcos_nat : ∀ k : ℕ, Complex.cos ((k : ℂ) * (α : ℂ)) = (z ^ k + (z ^ k)⁻¹) / 2 := fun k ↦ by
    have h1 : Complex.exp ((k : ℂ) * (α : ℂ) * Complex.I) = z ^ k := by
      rw [mul_assoc, Complex.exp_nat_mul]
    have hneg : -((k : ℂ) * (α : ℂ)) * Complex.I = -((k : ℂ) * (α : ℂ) * Complex.I) := by ring
    rw [Complex.cos, h1, hneg, Complex.exp_neg, h1]
  have hcos3 : Real.cos (3 * α) ≠ 0 := by
    intro hc0
    have hcC : Complex.cos ((3 : ℕ) * (α : ℂ)) = 0 := by
      simpa [Complex.ofReal_cos, Complex.ofReal_mul] using congr_arg ((↑) : ℝ → ℂ) hc0
    rw [hcos_nat 3] at hcC
    have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
    have hz6 : z ^ 6 + 1 = 0 := by
      have hm := congr_arg (· * (2 * z ^ 3)) hcC
      field_simp [hz3] at hm
      linear_combination hm
    let Q : Polynomial ℚ := Polynomial.X ^ 6 + 1
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by
      have hc : Q.coeff 6 = 0 := by rw [h0, Polynomial.coeff_zero]
      simp [Q, Polynomial.coeff_one] at hc
    exact htrans_exp ⟨Q, hQ_ne, by simpa [Q] using hz6⟩
  have hratio : Real.cos (5 * α) = (q : ℝ) * Real.cos (3 * α) := by
    rw [cosFiveThreeRatio_def] at hq; exact (div_eq_iff hcos3).mp hq.symm
  have hratioC : Complex.cos (5 * (α : ℂ)) = (q : ℂ) * Complex.cos (3 * (α : ℂ)) := by
    simpa [Complex.ofReal_cos, Complex.ofReal_mul] using congr_arg ((↑) : ℝ → ℂ) hratio
  rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by norm_num, hcos_nat 5,
      show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, hcos_nat 3] at hratioC
  have hpoly_val : z ^ 10 - (q : ℂ) * z ^ 8 - (q : ℂ) * z ^ 2 + 1 = 0 := by
    have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
    have hz5 : z ^ 5 ≠ 0 := pow_ne_zero 5 hz0
    have hmul := congr_arg (· * (2 * z ^ 5)) hratioC
    field_simp [hz3, hz5] at hmul
    linear_combination hmul
  let P : Polynomial ℚ :=
    Polynomial.X ^ 10 - Polynomial.C q * Polynomial.X ^ 8 - Polynomial.C q * Polynomial.X ^ 2 + 1
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have hc : P.coeff 10 = 0 := by rw [h0, Polynomial.coeff_zero]
    simp [P, Polynomial.coeff_one] at hc
  exact htrans_exp ⟨P, hP_ne, by simpa [P] using hpoly_val⟩

/-- For $\alpha \in (\pi/4, 3\pi/10)$ with $\alpha/\pi$ algebraic and irrational, `billiardRotNum α`
is irrational. -/
theorem irrational_billiardRotNum_of_isAlgebraic_irrational {α : ℝ}
    (hα : α ∈ Ioo (π / 4) (3 * π / 10)) (halg : IsAlgebraic ℚ (α / π))
    (hirr : Irrational (α / π)) : Irrational (billiardRotNum α) :=
  (irrational_billiardRotNum_iff hα).mpr
    (irrational_cosFiveThreeRatio_of_isAlgebraic_irrational halg hirr)

/-- `cosFiveThreeRatio canonicalBaseAngle` is irrational. -/
theorem irrational_cosFiveThreeRatio_canonicalBaseAngle :
    Irrational (cosFiveThreeRatio canonicalBaseAngle) :=
  irrational_cosFiveThreeRatio_of_isAlgebraic_irrational
    isAlgebraic_canonicalBaseAngle_div_pi irrational_canonicalBaseAngle_div_pi

/-- `billiardRotNum canonicalBaseAngle` is irrational. -/
theorem irrational_billiardRotNum_canonicalBaseAngle :
    Irrational (billiardRotNum canonicalBaseAngle) :=
  irrational_billiardRotNum_of_isAlgebraic_irrational
    ⟨criticalBaseAngle_mem_wide_Ioo.1.trans canonicalBaseAngle_mem_Ioo.1,
     canonicalBaseAngle_mem_Ioo.2⟩
    isAlgebraic_canonicalBaseAngle_div_pi irrational_canonicalBaseAngle_div_pi

/-- Counterexample at the canonical intended-domain angle $\alpha = \pi\sqrt{3}/6$ (satisfying both
$\alpha \in (\alpha_*, 3\pi/10)$ and $\cos(5\alpha)/\cos(3\alpha) \notin \mathbb{Q}$) to the
minus-sign variant $2\cos(\alpha)\cos(4\alpha) = \cos(5\alpha) - \cos(3\alpha)$. -/
theorem two_mul_cos_mul_cos_four_mul_ne_sub_at_canonicalBaseAngle :
    canonicalBaseAngle ∈ Ioo criticalBaseAngle (3 * π / 10) ∧
      Irrational (cosFiveThreeRatio canonicalBaseAngle) ∧
      2 * Real.cos canonicalBaseAngle * Real.cos (4 * canonicalBaseAngle) ≠
        Real.cos (5 * canonicalBaseAngle) - Real.cos (3 * canonicalBaseAngle) :=
  ⟨canonicalBaseAngle_mem_Ioo, irrational_cosFiveThreeRatio_canonicalBaseAngle,
    two_mul_cos_mul_cos_four_mul_ne_sub_of_mem_Ioo canonicalBaseAngle_mem_Ioo⟩

end RotationNumber

end Papers.arxiv_2406_17734

end
