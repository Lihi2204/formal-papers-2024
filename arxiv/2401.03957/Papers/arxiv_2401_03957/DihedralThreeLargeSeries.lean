module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Stempak, "Genuinely sharp
   estimates for heat kernels on some planar cones being Weyl chambers", arXiv:2401.03957,
   https://arxiv.org/abs/2401.03957, DOI: https://doi.org/10.1016/j.jde.2024.05.052. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.03957/README.md.
-/

public import PaperLib.Analysis.PDE.WeylChamber.Comparability
public import Papers.arxiv_2401_03957.DihedralThreeSmall
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Large-Argument Decomposition and Homogeneous Series for the $I_2(3)$ Heat Kernel Ratio

Defines the large-argument domain `dihedralThreeLargeRegion` and its four-way partition into Cases
(A)–(D), records monotonicity lemmas for the exponential quotients `(1 - e^{-x}) / x` and
`(e^x - 1) / x`, and establishes the Case (A) homogeneous polynomial expansion
$S(s, X, Y) = (1 - s^2) X Y P(s, X, Y)$ with uniform M-test convergence and continuity.

## Main declarations

* `Papers.«arxiv-2401.03957».dihedralThreeLargeRegion`,
  `Papers.«arxiv-2401.03957».dihedralThreeSmall_union_large`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeCaseA`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeCaseB`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeCaseC`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeCaseD`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeCases_union`.
* `Papers.«arxiv-2401.03957».dihedralThreeExpNegQuot`,
  `Papers.«arxiv-2401.03957».dihedralThreeExpPosQuot`,
  `Papers.«arxiv-2401.03957».strictAntiOn_dihedralThreeExpNegQuot`,
  `Papers.«arxiv-2401.03957».dihedralThreeExpNegQuot_div_expPosQuot_le`,
  `Papers.«arxiv-2401.03957».one_sub_exp_neg_bounds_unit`.
* `Papers.«arxiv-2401.03957».dihedralThreeLargeS`,
  `Papers.«arxiv-2401.03957».dihedralThreeG_eq_dihedralThreeLargeS`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeRegionA`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeSm`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeQHat`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeQ`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargePm`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeP`,
  `Papers.«arxiv-2401.03957».continuous_dihedralThreeLargeP`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeS_eq`.

## Source correspondence & errata (`arXiv:2401.03957v1`)

* Section 5.2 (`\label{ssec:second}`), setup and Case (A) series expansion
  (`\eqref{A1}`–`\eqref{A2}`).
* Line 1188 prints an extra $2^m$ in $Q_{m,j}(s)$ ($Q_{3,1}(0) = 1 \ne 8$) and line 1200 omits
  the $4$ in the denominator ($P_3(s,X,Y) = (X+Y)/8 \ne 4(X+Y)$); repaired in
  `dihedralThreeLargeQ` and `dihedralThreeLargePm` and witnessed by
  `dihedralThreeLargeQ_three_one_zero_ne_eight` and `dihedralThreeLargePm_three_ne_four_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03957

open WeylChamber

/-! ### Large-argument region and four-part decomposition -/

section Regions

/-- Large-argument region $(-1, 1) \times \{(X, Y) \mid X > 0,\ Y > 0,\ 1 \le X + Y\}$. -/
def dihedralThreeLargeRegion : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 1 ≤ p.2.1 + p.2.2}

theorem dihedralThreeLargeRegion_def : dihedralThreeLargeRegion =
    {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 1 ≤ p.2.1 + p.2.2} := rfl

@[simp, grind =] theorem mem_dihedralThreeLargeRegion_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralThreeLargeRegion ↔ |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 1 ≤ p.2.1 + p.2.2 :=
  Iff.rfl

/-- Partition of `dihedralThreeTruncLayer` into small-argument and large-argument regions. -/
theorem dihedralThreeSmall_union_large :
    dihedralThreeSmallRegion ∪ dihedralThreeLargeRegion = dihedralThreeTruncLayer := by
  ext ⟨s, X, Y⟩
  simp only [Set.mem_union, mem_dihedralThreeSmallRegion_iff,
    mem_dihedralThreeLargeRegion_iff, mem_dihedralThreeTruncLayer_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩) (fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩),
    fun ⟨hs, hX, hY⟩ ↦ (lt_or_ge (X + Y) 1).imp (⟨hs, hX, hY, ·⟩) (⟨hs, hX, hY, ·⟩)⟩

/-- Subregion (A) of `dihedralThreeLargeRegion`: $(1 - s) X < 1$ and $(1 + s) Y < 1$. -/
def dihedralThreeLargeCaseA : Set (ℝ × ℝ × ℝ) :=
  {p ∈ dihedralThreeLargeRegion | (1 - p.1) * p.2.1 < 1 ∧ (1 + p.1) * p.2.2 < 1}

theorem dihedralThreeLargeCaseA_def : dihedralThreeLargeCaseA =
    {p ∈ dihedralThreeLargeRegion | (1 - p.1) * p.2.1 < 1 ∧ (1 + p.1) * p.2.2 < 1} := rfl

@[simp, grind =] theorem mem_dihedralThreeLargeCaseA_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralThreeLargeCaseA ↔
      p ∈ dihedralThreeLargeRegion ∧ (1 - p.1) * p.2.1 < 1 ∧ (1 + p.1) * p.2.2 < 1 := Iff.rfl

/-- Active non-vacuity witness inside `dihedralThreeLargeCaseA`. -/
theorem mem_dihedralThreeLargeCaseA_witness :
    (0, (3 : ℝ) / 4, (3 : ℝ) / 4) ∈ dihedralThreeLargeCaseA := by simp; norm_num

/-- Subregion (B) of `dihedralThreeLargeRegion`: $(1 - s) X < 1$ and $1 \le (1 + s) Y$. -/
def dihedralThreeLargeCaseB : Set (ℝ × ℝ × ℝ) :=
  {p ∈ dihedralThreeLargeRegion | (1 - p.1) * p.2.1 < 1 ∧ 1 ≤ (1 + p.1) * p.2.2}

theorem dihedralThreeLargeCaseB_def : dihedralThreeLargeCaseB =
    {p ∈ dihedralThreeLargeRegion | (1 - p.1) * p.2.1 < 1 ∧ 1 ≤ (1 + p.1) * p.2.2} := rfl

@[simp, grind =] theorem mem_dihedralThreeLargeCaseB_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralThreeLargeCaseB ↔
      p ∈ dihedralThreeLargeRegion ∧ (1 - p.1) * p.2.1 < 1 ∧ 1 ≤ (1 + p.1) * p.2.2 := Iff.rfl

/-- Active non-vacuity witness inside `dihedralThreeLargeCaseB`. -/
theorem mem_dihedralThreeLargeCaseB_witness :
    (0, (1 : ℝ) / 2, (1 : ℝ)) ∈ dihedralThreeLargeCaseB := by simp; norm_num

/-- Subregion (C) of `dihedralThreeLargeRegion`: $1 \le (1 - s) X$ and $(1 + s) Y < 1$. -/
def dihedralThreeLargeCaseC : Set (ℝ × ℝ × ℝ) :=
  {p ∈ dihedralThreeLargeRegion | 1 ≤ (1 - p.1) * p.2.1 ∧ (1 + p.1) * p.2.2 < 1}

theorem dihedralThreeLargeCaseC_def : dihedralThreeLargeCaseC =
    {p ∈ dihedralThreeLargeRegion | 1 ≤ (1 - p.1) * p.2.1 ∧ (1 + p.1) * p.2.2 < 1} := rfl

@[simp, grind =] theorem mem_dihedralThreeLargeCaseC_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralThreeLargeCaseC ↔
      p ∈ dihedralThreeLargeRegion ∧ 1 ≤ (1 - p.1) * p.2.1 ∧ (1 + p.1) * p.2.2 < 1 := Iff.rfl

/-- Active non-vacuity witness inside `dihedralThreeLargeCaseC`. -/
theorem mem_dihedralThreeLargeCaseC_witness :
    (0, (1 : ℝ), (1 : ℝ) / 2) ∈ dihedralThreeLargeCaseC := by simp; norm_num

/-- Subregion (D) of `dihedralThreeLargeRegion`: $1 \le (1 - s) X$ and $1 \le (1 + s) Y$. -/
def dihedralThreeLargeCaseD : Set (ℝ × ℝ × ℝ) :=
  {p ∈ dihedralThreeLargeRegion | 1 ≤ (1 - p.1) * p.2.1 ∧ 1 ≤ (1 + p.1) * p.2.2}

theorem dihedralThreeLargeCaseD_def : dihedralThreeLargeCaseD =
    {p ∈ dihedralThreeLargeRegion | 1 ≤ (1 - p.1) * p.2.1 ∧ 1 ≤ (1 + p.1) * p.2.2} := rfl

@[simp, grind =] theorem mem_dihedralThreeLargeCaseD_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralThreeLargeCaseD ↔
      p ∈ dihedralThreeLargeRegion ∧ 1 ≤ (1 - p.1) * p.2.1 ∧ 1 ≤ (1 + p.1) * p.2.2 := Iff.rfl

/-- Active non-vacuity witness inside `dihedralThreeLargeCaseD`. -/
theorem mem_dihedralThreeLargeCaseD_witness :
    (0, (1 : ℝ), (1 : ℝ)) ∈ dihedralThreeLargeCaseD := by simp

/-- The four subregions (A), (B), (C), and (D) cover `dihedralThreeLargeRegion`. -/
theorem dihedralThreeLargeCases_union :
    dihedralThreeLargeCaseA ∪ dihedralThreeLargeCaseB ∪
      dihedralThreeLargeCaseC ∪ dihedralThreeLargeCaseD = dihedralThreeLargeRegion := by
  ext p
  simp only [Set.mem_union, mem_dihedralThreeLargeCaseA_iff, mem_dihedralThreeLargeCaseB_iff,
    mem_dihedralThreeLargeCaseC_iff, mem_dihedralThreeLargeCaseD_iff]
  refine ⟨fun h ↦ by rcases h with ((h | h) | h) | h <;> exact h.1, fun hp ↦ ?_⟩
  rcases lt_or_ge ((1 - p.1) * p.2.1) 1 with h1 | h1 <;>
    rcases lt_or_ge ((1 + p.1) * p.2.2) 1 with h2 | h2
  · exact Or.inl (Or.inl (Or.inl ⟨hp, h1, h2⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hp, h1, h2⟩))
  · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
  · exact Or.inr ⟨hp, h1, h2⟩

end Regions

/-! ### Exponential quotient monotonicity helpers -/

section ExpQuotients

/-- Helper quotient $(1 - e^{-x}) / x$. -/
noncomputable def dihedralThreeExpNegQuot (x : ℝ) : ℝ := (1 - Real.exp (-x)) / x

theorem dihedralThreeExpNegQuot_def (x : ℝ) :
    dihedralThreeExpNegQuot x = (1 - Real.exp (-x)) / x := rfl

/-- Helper quotient $(e^x - 1) / x$. -/
noncomputable def dihedralThreeExpPosQuot (x : ℝ) : ℝ := (Real.exp x - 1) / x

theorem dihedralThreeExpPosQuot_def (x : ℝ) :
    dihedralThreeExpPosQuot x = (Real.exp x - 1) / x := rfl

theorem dihedralThreeExpNegQuot_pos {x : ℝ} (hx : 0 < x) :
    0 < dihedralThreeExpNegQuot x :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))) hx

theorem dihedralThreeExpNegQuot_lt_one {x : ℝ} (hx : 0 < x) :
    dihedralThreeExpNegQuot x < 1 := by
  rw [dihedralThreeExpNegQuot_def, div_lt_one hx]
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')]

theorem one_lt_dihedralThreeExpPosQuot {x : ℝ} (hx : 0 < x) :
    1 < dihedralThreeExpPosQuot x := by
  rw [dihedralThreeExpPosQuot_def, one_lt_div hx]
  linarith [Real.add_one_lt_exp hx.ne']

theorem dihedralThreeExpPosQuot_pos {x : ℝ} (hx : 0 < x) :
    0 < dihedralThreeExpPosQuot x :=
  zero_lt_one.trans (one_lt_dihedralThreeExpPosQuot hx)

theorem strictAntiOn_dihedralThreeExpNegQuot :
    StrictAntiOn dihedralThreeExpNegQuot (Set.Ioi 0) := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt dihedralThreeExpNegQuot
      ((Real.exp (-x) * x - (1 - Real.exp (-x))) / x ^ 2) x := fun x (hx : 0 < x) ↦
    ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_neg x).exp).congr_deriv (by ring)).div
      (hasDerivAt_id' x) hx.ne').congr_deriv (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx' : 0 < x := interior_subset hx
  have hmul : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hlt2 := mul_neg_of_pos_of_neg (Real.exp_pos (-x))
    (by linarith [Real.add_one_lt_exp hx'.ne'] : x + 1 - Real.exp x < 0)
  rw [(hd x hx').deriv]
  exact div_neg_of_neg_of_pos (by linear_combination hlt2 + hmul) (sq_pos_of_pos hx')

theorem strictMonoOn_dihedralThreeExpPosQuot :
    StrictMonoOn dihedralThreeExpPosQuot (Set.Ioi 0) := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt dihedralThreeExpPosQuot
      ((Real.exp x * x - (Real.exp x - 1)) / x ^ 2) x := fun x (hx : 0 < x) ↦
    ((((Real.hasDerivAt_exp x).fun_sub (hasDerivAt_const x 1)).congr_deriv (by ring)).div
      (hasDerivAt_id' x) hx.ne').congr_deriv (by ring)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx' : 0 < x := interior_subset hx
  have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hlt2 := mul_pos (Real.exp_pos x)
    (by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hx'.ne')] : 0 < Real.exp (-x) - (1 - x))
  rw [(hd x hx').deriv]; exact div_pos (by linear_combination hlt2 + hmul) (sq_pos_of_pos hx')

theorem dihedralThreeExpNegQuot_div_expPosQuot_le {c u v : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hv : 0 < v) (huv : c ≤ u + v) :
    dihedralThreeExpNegQuot u / dihedralThreeExpPosQuot v ≤
      max (1 / dihedralThreeExpPosQuot (c / 2)) (dihedralThreeExpNegQuot (c / 2)) ∧
      max (1 / dihedralThreeExpPosQuot (c / 2)) (dihedralThreeExpNegQuot (c / 2)) < 1 := by
  have hc2 : 0 < c / 2 := half_pos hc
  refine ⟨?_, max_lt ((div_lt_one (dihedralThreeExpPosQuot_pos hc2)).mpr
      (one_lt_dihedralThreeExpPosQuot hc2))
    (dihedralThreeExpNegQuot_lt_one hc2)⟩
  rcases le_or_gt (c / 2) v with hv_ge | hv_lt
  · exact le_trans (div_le_div_of_nonneg_right (dihedralThreeExpNegQuot_lt_one hu).le
        (dihedralThreeExpPosQuot_pos hv).le)
      ((one_div_le_one_div_of_le (dihedralThreeExpPosQuot_pos hc2)
        (strictMonoOn_dihedralThreeExpPosQuot.monotoneOn hc2 hv hv_ge)).trans (le_max_left _ _))
  · exact ((div_le_div_of_nonneg_right
        (strictAntiOn_dihedralThreeExpNegQuot.antitoneOn hc2 hu (by linarith))
        (dihedralThreeExpPosQuot_pos hv).le).trans
      ((div_le_div_of_nonneg_left (dihedralThreeExpNegQuot_pos hc2).le zero_lt_one
        (one_lt_dihedralThreeExpPosQuot hv).le).trans_eq (div_one _))).trans (le_max_right _ _)

theorem one_sub_exp_neg_bounds_unit {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 - Real.exp (-1)) * x ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  have hanti := strictAntiOn_dihedralThreeExpNegQuot.antitoneOn hx0 zero_lt_one hx1
  have hlt := (dihedralThreeExpNegQuot_lt_one hx0).le
  rw [dihedralThreeExpNegQuot_def, dihedralThreeExpNegQuot_def, div_one, le_div_iff₀ hx0] at hanti
  rw [dihedralThreeExpNegQuot_def, div_le_one hx0] at hlt; exact ⟨hanti, hlt⟩

end ExpQuotients

/-! ### Case (A): homogeneous series and rescaled numerator -/

section CaseASeries

/-- Rescaled numerator $S(s, X, Y)$ on the doubled arguments $(X, Y)$. -/
noncomputable def dihedralThreeLargeS (s X Y : ℝ) : ℝ :=
  1 - Real.exp (-(X + Y)) - Real.exp (-(1 - s) / 2 * X) * (1 - Real.exp (-Y)) -
    Real.exp (-(1 + s) / 2 * Y) * (1 - Real.exp (-X))

theorem dihedralThreeLargeS_def (s X Y : ℝ) : dihedralThreeLargeS s X Y =
    1 - Real.exp (-(X + Y)) - Real.exp (-(1 - s) / 2 * X) * (1 - Real.exp (-Y)) -
      Real.exp (-(1 + s) / 2 * Y) * (1 - Real.exp (-X)) := rfl

theorem two_mul_sinh_div_exp (u : ℝ) :
    2 * Real.sinh u / Real.exp u = 1 - Real.exp (-2 * u) := by
  rw [Real.sinh_eq]
  have he : Real.exp (-u) / Real.exp u = Real.exp (-2 * u) := by rw [← Real.exp_sub]; congr 1; ring
  rw [← he, ← div_self (Real.exp_pos u).ne']; ring

/-- Relation between `dihedralThreeG` at $(X / 2, Y / 2)$ and `dihedralThreeLargeS` at $(X, Y)$. -/
theorem dihedralThreeG_half_eq {s X Y : ℝ} (hXY : X + Y ≠ 0) :
    dihedralThreeG s (X / 2) (Y / 2) =
      dihedralThreeLargeS s X Y * Real.exp ((X + Y) / 2) / (2 * Real.sinh ((X + Y) / 2)) := by
  have hsinh : Real.sinh ((X + Y) / 2) ≠ 0 :=
    mt (fun h ↦ Real.sinh_strictMono.injective (h.trans Real.sinh_zero.symm))
      (div_ne_zero hXY two_ne_zero)
  have h1 := two_mul_sinh_div_exp ((X + Y) / 2)
  have h2 := two_mul_sinh_div_exp (Y / 2)
  have h3 := two_mul_sinh_div_exp (X / 2)
  rw [show -2 * ((X + Y) / 2) = -(X + Y) by ring] at h1
  rw [show -2 * (Y / 2) = -Y by ring] at h2; rw [show -2 * (X / 2) = -X by ring] at h3
  have heX : Real.exp (s * (X / 2)) / Real.exp ((X + Y) / 2) =
      Real.exp (-(1 - s) / 2 * X) / Real.exp (Y / 2) := by
    rw [← Real.exp_sub, ← Real.exp_sub]; congr 1; ring
  have heY : Real.exp (-s * (Y / 2)) / Real.exp ((X + Y) / 2) =
      Real.exp (-(1 + s) / 2 * Y) / Real.exp (X / 2) := by
    rw [← Real.exp_sub, ← Real.exp_sub]; congr 1; ring
  have hS : dihedralThreeLargeS s X Y =
      (2 * Real.sinh ((X + Y) / 2) / Real.exp ((X + Y) / 2)) *
        dihedralThreeG s (X / 2) (Y / 2) := by
    rw [dihedralThreeG_def, show X / 2 + Y / 2 = (X + Y) / 2 by ring, mul_sub, mul_one,
      show (2 * Real.sinh ((X + Y) / 2) / Real.exp ((X + Y) / 2)) *
        ((Real.exp (s * (X / 2)) * Real.sinh (Y / 2) +
          Real.exp (-s * (Y / 2)) * Real.sinh (X / 2)) / Real.sinh ((X + Y) / 2)) =
        (Real.exp (s * (X / 2)) / Real.exp ((X + Y) / 2)) * (2 * Real.sinh (Y / 2)) +
          (Real.exp (-s * (Y / 2)) / Real.exp ((X + Y) / 2)) * (2 * Real.sinh (X / 2)) by
        field_simp, h1, heX, heY, div_mul_comm, div_mul_comm (Real.exp _), h2, h3,
      dihedralThreeLargeS_def]; ring
  rw [hS]; field_simp [Real.exp_ne_zero]

/-- Relation between `dihedralThreeG` at $(X, Y)$ and `dihedralThreeLargeS` at $(2 X, 2 Y)$. -/
theorem dihedralThreeG_eq_dihedralThreeLargeS {s X Y : ℝ} (hXY : X + Y ≠ 0) :
    dihedralThreeG s X Y =
      dihedralThreeLargeS s (2 * X) (2 * Y) / (1 - Real.exp (-2 * (X + Y))) := by
  have h := dihedralThreeG_half_eq (s := s)
    (show 2 * X + 2 * Y ≠ 0 from by intro h0; apply hXY; linarith)
  rw [mul_div_cancel_left₀ X two_ne_zero, mul_div_cancel_left₀ Y two_ne_zero,
    show (2 * X + 2 * Y) / 2 = X + Y by ring] at h
  rw [h, ← two_mul_sinh_div_exp (X + Y), div_div_eq_mul_div, mul_div_assoc]

/-- Rescaled Case (A) domain with $2 \le X + Y$, $\frac{1-s}{2} X < 1$, and
$\frac{1+s}{2} Y < 1$. -/
def dihedralThreeLargeRegionA : Set (ℝ × ℝ × ℝ) :=
  {p | |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 2 ≤ p.2.1 + p.2.2 ∧
    (1 - p.1) / 2 * p.2.1 < 1 ∧ (1 + p.1) / 2 * p.2.2 < 1}

theorem dihedralThreeLargeRegionA_def : dihedralThreeLargeRegionA =
    {p : ℝ × ℝ × ℝ | |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 2 ≤ p.2.1 + p.2.2 ∧
      (1 - p.1) / 2 * p.2.1 < 1 ∧ (1 + p.1) / 2 * p.2.2 < 1} := rfl

@[simp, grind =] theorem mem_dihedralThreeLargeRegionA_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralThreeLargeRegionA ↔
      |p.1| < 1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ 2 ≤ p.2.1 + p.2.2 ∧
        (1 - p.1) / 2 * p.2.1 < 1 ∧ (1 + p.1) / 2 * p.2.2 < 1 := Iff.rfl

/-- Degree-$m$ homogeneous part $S_m(s, X, Y)$ in the Taylor series of `dihedralThreeLargeS`. -/
noncomputable def dihedralThreeLargeSm (m : ℕ) (s X Y : ℝ) : ℝ :=
  if m = 0 then 0
  else ∑ j ∈ Finset.range m,
      ((-(1 - s) / 2 * X) ^ j * (-Y) ^ (m - j) + (-(1 + s) / 2 * Y) ^ j * (-X) ^ (m - j)) /
        ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) -
    (-(X + Y)) ^ m / (m.factorial : ℝ)

theorem dihedralThreeLargeSm_def (m : ℕ) (s X Y : ℝ) : dihedralThreeLargeSm m s X Y =
    if m = 0 then 0
    else ∑ j ∈ Finset.range m,
        ((-(1 - s) / 2 * X) ^ j * (-Y) ^ (m - j) + (-(1 + s) / 2 * Y) ^ j * (-X) ^ (m - j)) /
          ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) -
      (-(X + Y)) ^ m / (m.factorial : ℝ) := rfl

@[simp, grind =] theorem dihedralThreeLargeSm_zero (s X Y : ℝ) :
    dihedralThreeLargeSm 0 s X Y = 0 := rfl

@[simp, grind =] theorem dihedralThreeLargeSm_one (s X Y : ℝ) :
    dihedralThreeLargeSm 1 s X Y = 0 := by simp [dihedralThreeLargeSm_def]

@[simp, grind =] theorem dihedralThreeLargeSm_two (s X Y : ℝ) :
    dihedralThreeLargeSm 2 s X Y = 0 := by
  simp [dihedralThreeLargeSm_def, Finset.sum_range_succ]; ring

/-- The homogeneous series $\sum_{m=0}^\infty S_m(s, X, Y)$ converges to `dihedralThreeLargeS`. -/
theorem hasSum_dihedralThreeLargeSm (s X Y : ℝ) :
    HasSum (fun m ↦ dihedralThreeLargeSm m s X Y) (dihedralThreeLargeS s X Y) := by
  let e0 : ℝ → ℕ → ℝ := fun y m ↦ if m = 0 then 0 else y ^ m / (m.factorial : ℝ)
  have hexp : ∀ y : ℝ, HasSum (fun m : ℕ ↦ y ^ m / (m.factorial : ℝ)) (Real.exp y) := fun y ↦
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp y
  have he0 : ∀ y : ℝ, HasSum (e0 y) (Real.exp y - 1) := fun y ↦
    ((hexp y).sub (hasSum_ite_eq 0 (1 : ℝ))).congr_fun fun m ↦ by
      by_cases hm : m = 0 <;> simp [e0, hm]
  have hsn : ∀ y : ℝ, Summable (fun m : ℕ ↦ ‖y ^ m / (m.factorial : ℝ)‖) := fun y ↦
    (Real.summable_pow_div_factorial |y|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have hsn0 : ∀ y : ℝ, Summable (fun m : ℕ ↦ ‖e0 y m‖) := fun y ↦
    (hsn y).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ by by_cases hm : m = 0 <;> simp [e0, hm]
  have hp1 := hasSum_sum_range_mul_of_summable_norm (hsn (-(1 - s) / 2 * X)) (hsn0 (-Y))
  have hp2 := hasSum_sum_range_mul_of_summable_norm (hsn (-(1 + s) / 2 * Y)) (hsn0 (-X))
  rw [(hexp (-(1 - s) / 2 * X)).tsum_eq, (he0 (-Y)).tsum_eq] at hp1
  rw [(hexp (-(1 + s) / 2 * Y)).tsum_eq, (he0 (-X)).tsum_eq] at hp2
  have htot := (hp1.add hp2).sub (he0 (-(X + Y)))
  rw [show Real.exp (-(1 - s) / 2 * X) * (Real.exp (-Y) - 1) +
    Real.exp (-(1 + s) / 2 * Y) * (Real.exp (-X) - 1) - (Real.exp (-(X + Y)) - 1) =
    dihedralThreeLargeS s X Y by rw [dihedralThreeLargeS_def]; ring] at htot
  refine htot.congr_fun fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp [dihedralThreeLargeSm_def, e0]
  · simp only [dihedralThreeLargeSm_def, hm, ↓reduceIte, e0, Finset.sum_range_succ, Nat.sub_self,
      mul_zero, add_zero, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : m - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
    simp only [hne, ↓reduceIte]; ring

/-- Auxiliary polynomial $\widehat{Q}_{m, j}(s) = ((1 - s)/2)^j + ((1 + s)/2)^{m - j} - 1$. -/
noncomputable def dihedralThreeLargeQHat (m j : ℕ) (s : ℝ) : ℝ :=
  ((1 - s) / 2) ^ j + ((1 + s) / 2) ^ (m - j) - 1

theorem dihedralThreeLargeQHat_def (m j : ℕ) (s : ℝ) :
    dihedralThreeLargeQHat m j s = ((1 - s) / 2) ^ j + ((1 + s) / 2) ^ (m - j) - 1 := rfl

/-- Polynomial factor $Q_{m, j}(s)$ in the homogeneous expansion of $S_m(s, X, Y)$. -/
noncomputable def dihedralThreeLargeQ (m j : ℕ) (s : ℝ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) *
    (∑ k ∈ Finset.range (m - j - 1), ((1 + s) / 2) ^ k +
      ∑ k ∈ Finset.range (j - 1), ((1 - s) / 2) ^ k)

theorem dihedralThreeLargeQ_def (m j : ℕ) (s : ℝ) : dihedralThreeLargeQ m j s =
    (-1 : ℝ) ^ (m + 1) *
      (∑ k ∈ Finset.range (m - j - 1), ((1 + s) / 2) ^ k +
        ∑ k ∈ Finset.range (j - 1), ((1 - s) / 2) ^ k) := rfl

private lemma one_sub_mul_geom_sum' (x : ℝ) (n : ℕ) :
    (1 - x) * ∑ k ∈ Finset.range n, x ^ k = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

/-- Exact polynomial identity $(1 - s^2) Q_{m, j}(s) = (-1)^m \cdot 4 \widehat{Q}_{m, j}(s)$
for $1 \le j < m$. -/
theorem dihedralThreeLargeQ_mul_one_sub_sq {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) (s : ℝ) :
    (1 - s ^ 2) * dihedralThreeLargeQ m j s =
      (-1 : ℝ) ^ m * 4 * dihedralThreeLargeQHat m j s := by
  set p : ℝ := (1 - s) / 2; set q : ℝ := (1 + s) / 2
  have hpq : p + q = 1 := by dsimp only [p, q]; ring
  have hq1 : p * (q * ∑ k ∈ Finset.range (m - j - 1), q ^ k) = q - q ^ (m - j) := by
    have h := one_sub_mul_geom_sum' q (m - j - 1); rw [show 1 - q = p by linarith] at h
    rw [mul_left_comm, h, mul_sub, mul_one, ← pow_succ', show m - j - 1 + 1 = m - j by omega]
  have hp1 : q * (p * ∑ k ∈ Finset.range (j - 1), p ^ k) = p - p ^ j := by
    have h := one_sub_mul_geom_sum' p (j - 1); rw [show 1 - p = q by linarith] at h
    rw [mul_left_comm, h, mul_sub, mul_one, ← pow_succ', show j - 1 + 1 = j by omega]
  rw [dihedralThreeLargeQ_def, dihedralThreeLargeQHat_def,
    show 1 - s ^ 2 = 4 * p * q by dsimp only [p, q]; ring]
  change 4 * p * q * ((-1 : ℝ) ^ (m + 1) *
      (∑ k ∈ Finset.range (m - j - 1), q ^ k + ∑ k ∈ Finset.range (j - 1), p ^ k)) =
    (-1 : ℝ) ^ m * 4 * (p ^ j + q ^ (m - j) - 1)
  rw [pow_succ (-1 : ℝ) m]; linear_combination 4 * (-1 : ℝ) ^ m * (-hq1 - hp1 - hpq)

/-- Quotient representation $Q_{m, j}(s) = (-1)^m \cdot 4 \widehat{Q}_{m, j}(s) / (1 - s^2)$. -/
theorem dihedralThreeLargeQ_eq_div {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) {s : ℝ}
    (hs : 1 - s ^ 2 ≠ 0) :
    dihedralThreeLargeQ m j s =
      (-1 : ℝ) ^ m * 4 * dihedralThreeLargeQHat m j s / (1 - s ^ 2) := by
  rw [eq_div_iff hs, mul_comm, dihedralThreeLargeQ_mul_one_sub_sq hj1 hjm]

/-- Reflection symmetry $Q_{m, m - j}(s) = Q_{m, j}(-s)$ for $1 \le j < m$. -/
theorem dihedralThreeLargeQ_sub {m j : ℕ} (hj1 : 1 ≤ j) (hjm : j < m) (s : ℝ) :
    dihedralThreeLargeQ m (m - j) s = dihedralThreeLargeQ m j (-s) := by
  rw [dihedralThreeLargeQ_def, dihedralThreeLargeQ_def, show m - (m - j) - 1 = j - 1 by omega,
    show (1 - -s) / 2 = (1 + s) / 2 by ring, show (1 + -s) / 2 = (1 - s) / 2 by ring]
  congr 1; exact add_comm _ _

/-- Evaluation $Q_{3, 1}(0) = 1$. -/
@[simp, grind =] theorem dihedralThreeLargeQ_three_one_zero : dihedralThreeLargeQ 3 1 0 = 1 := by
  simp [dihedralThreeLargeQ_def]; norm_num

/-- Counterexample witnessing $Q_{3, 1}(0) = 1 \ne 8$. -/
theorem dihedralThreeLargeQ_three_one_zero_ne_eight : dihedralThreeLargeQ 3 1 0 ≠ 8 := by
  rw [dihedralThreeLargeQ_three_one_zero]; norm_num

/-- Homogeneous polynomial $P_m(s, X, Y)$ of degree $m - 2$ in $(X, Y)$ for $m \ge 3$. -/
noncomputable def dihedralThreeLargePm (m : ℕ) (s X Y : ℝ) : ℝ :=
  if m < 3 then 0
  else ∑ j ∈ Finset.Ico 1 m,
    dihedralThreeLargeQ m j s * X ^ (j - 1) * Y ^ (m - j - 1) /
      (4 * (j.factorial : ℝ) * ((m - j).factorial : ℝ))

theorem dihedralThreeLargePm_def (m : ℕ) (s X Y : ℝ) : dihedralThreeLargePm m s X Y =
    if m < 3 then 0
    else ∑ j ∈ Finset.Ico 1 m,
      dihedralThreeLargeQ m j s * X ^ (j - 1) * Y ^ (m - j - 1) /
        (4 * (j.factorial : ℝ) * ((m - j).factorial : ℝ)) := rfl

/-- Evaluation $P_3(s, X, Y) = (X + Y) / 8$ for all $s, X, Y \in \mathbb{R}$. -/
@[simp, grind =] theorem dihedralThreeLargePm_three (s X Y : ℝ) :
    dihedralThreeLargePm 3 s X Y = (X + Y) / 8 := by
  rw [dihedralThreeLargePm_def, ite_eq_right_iff.mpr (by omega),
    show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp [dihedralThreeLargeQ_def]; ring

/-- Counterexample witnessing $P_3(0, 1, 1) = 1 / 4 \ne 4 (1 + 1) = 8$. -/
theorem dihedralThreeLargePm_three_ne_four_mul :
    dihedralThreeLargePm 3 0 1 1 ≠ 4 * (1 + 1) := by
  rw [dihedralThreeLargePm_three]; norm_num

private lemma dihedralThreeLargeSm_eq_qhat {m : ℕ} (hm : 3 ≤ m) (s X Y : ℝ) :
    dihedralThreeLargeSm m s X Y =
      (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (m - 1),
        ((((1 - s) / 2) ^ (k + 1) + ((1 + s) / 2) ^ (m - 1 - k) - 1) *
          X ^ (k + 1) * Y ^ (m - 1 - k)) /
          (((k + 1).factorial : ℝ) * ((m - 1 - k).factorial : ℝ)) := by
  let f : ℕ → ℝ → ℝ → ℝ := fun j A B ↦
    A ^ j * B ^ (m - j) / ((j.factorial : ℝ) * ((m - j).factorial : ℝ))
  have hsgn : ∀ (a A B : ℝ) {j : ℕ}, j ≤ m →
      (-a) ^ j * A ^ j * ((-1 : ℝ) ^ (m - j) * B ^ (m - j)) /
        ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) =
        (-1 : ℝ) ^ m * (a ^ j * f j A B) := fun a A B {j} hj ↦ by
    have h1p : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (m - j) = (-1 : ℝ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [neg_eq_neg_one_mul a, mul_pow]
    calc _ = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (m - j) * (a ^ j * f j A B) := by simp only [f]; ring
      _ = _ := by rw [h1p]
  have hbin : (-(X + Y)) ^ m / (m.factorial : ℝ) =
      (-1 : ℝ) ^ m * ∑ j ∈ Finset.range (m + 1), f j X Y := by
    rw [neg_eq_neg_one_mul (X + Y), mul_pow, mul_div_assoc, add_pow, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hch : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    simp only [f]; rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (X ^ j * Y ^ (m - j)) * hch
  have h1 : ∑ j ∈ Finset.range m,
      ((-(1 - s) / 2 * X) ^ j * (-Y) ^ (m - j) + (-(1 + s) / 2 * Y) ^ j * (-X) ^ (m - j)) /
        ((j.factorial : ℝ) * ((m - j).factorial : ℝ)) =
      (-1 : ℝ) ^ m * (Y ^ m / (m.factorial : ℝ) + X ^ m / (m.factorial : ℝ)) +
        (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (m - 1),
          (((1 - s) / 2) ^ (k + 1) * f (k + 1) X Y + ((1 + s) / 2) ^ (k + 1) * f (k + 1) Y X) := by
    rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ', add_comm]
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.sub_zero,
      show m - 1 + 1 = m by omega, neg_eq_neg_one_mul Y, neg_eq_neg_one_mul X, mul_pow]
    rw [Finset.mul_sum]; congr 1
    · ring
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m - 1 := Finset.mem_range.mp hk
      rw [add_div, show -(1 - s) / 2 = -((1 - s) / 2) by ring,
        show -(1 + s) / 2 = -((1 + s) / 2) by ring,
        hsgn ((1 - s) / 2) X Y (by omega), hsgn ((1 + s) / 2) Y X (by omega), ← mul_add]
  have h2 : ∑ j ∈ Finset.range (m + 1), f j X Y =
      (Y ^ m / (m.factorial : ℝ) + X ^ m / (m.factorial : ℝ)) +
        ∑ k ∈ Finset.range (m - 1), f (k + 1) X Y := by
    rw [Finset.sum_range_succ, show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [f, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, Nat.sub_zero, Nat.sub_self,
      mul_one, show m - 1 + 1 = m by omega]; ring
  have hrefl : ∑ k ∈ Finset.range (m - 1), ((1 + s) / 2) ^ (k + 1) * f (k + 1) Y X =
      ∑ k ∈ Finset.range (m - 1), ((1 + s) / 2) ^ (m - 1 - k) * f (k + 1) X Y := by
    rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m - 1 := Finset.mem_range.mp hk
    simp only [f, show m - 1 - 1 - k + 1 = m - 1 - k by omega,
      show m - (m - 1 - k) = k + 1 by omega, show m - (k + 1) = m - 1 - k by omega]; ring
  rw [dihedralThreeLargeSm_def, ite_eq_right_iff.mpr (by omega), h1, hbin, h2,
    Finset.sum_add_distrib, hrefl]
  calc _ = (-1 : ℝ) ^ m * ∑ k ∈ Finset.range (m - 1),
          (((1 - s) / 2) ^ (k + 1) * f (k + 1) X Y +
            ((1 + s) / 2) ^ (m - 1 - k) * f (k + 1) X Y - f (k + 1) X Y) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    _ = _ := by
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [f, show m - (k + 1) = m - 1 - k by omega]; ring

/-- Degree-$m$ homogeneous factorization $S_m(s, X, Y) = X Y (1 - s^2) P_m(s, X, Y)$ for
$m \ge 3$. -/
theorem dihedralThreeLargeSm_eq {m : ℕ} (hm : 3 ≤ m) (s X Y : ℝ) :
    dihedralThreeLargeSm m s X Y = X * Y * (1 - s ^ 2) * dihedralThreeLargePm m s X Y := by
  rw [dihedralThreeLargeSm_eq_qhat hm, dihedralThreeLargePm_def, ite_eq_right_iff.mpr (by omega),
    Finset.sum_Ico_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < m - 1 := Finset.mem_range.mp hk
  have hQ := dihedralThreeLargeQ_mul_one_sub_sq (m := m) (j := k + 1) (by omega) (by omega) s
  rw [dihedralThreeLargeQHat_def, show m - (k + 1) = m - 1 - k by omega] at hQ
  rw [show 1 + k = k + 1 by omega, show k + 1 - 1 = k by omega,
    show m - (k + 1) - 1 = m - 2 - k by omega, show m - (k + 1) = m - 1 - k by omega,
    pow_succ' X k, show Y ^ (m - 1 - k) = Y * Y ^ (m - 2 - k) by
      rw [← pow_succ', show m - 2 - k + 1 = m - 1 - k by omega], ← mul_div_assoc]
  linear_combination -(X * Y * X ^ k * Y ^ (m - 2 - k) /
    (4 * ((k + 1).factorial : ℝ) * ((m - 1 - k).factorial : ℝ))) * hQ

private lemma abs_dihedralThreeLargePm_le {r : ℝ} (hr : 1 ≤ r) {k : ℕ} {s X Y : ℝ}
    (hs : |s| ≤ r) (hX : |X| ≤ r) (hY : |Y| ≤ r) :
    |dihedralThreeLargePm (k + 3) s X Y| ≤ r * dihedralThreeSmallMajorant k r := by
  have hr0 : 0 ≤ r := by linarith
  have hs_pm : ∀ ε ∈ ({-1, 1} : Finset ℝ), |(1 + ε * s) / 2| ≤ r := fun ε hε ↦ by
    rcases Finset.mem_insert.mp hε with rfl | hε'
    · rw [abs_div, show |(2 : ℝ)| = 2 by norm_num, show 1 + -1 * s = 1 - s by ring]
      linarith [abs_sub (1 : ℝ) s, show |(1 : ℝ)| = 1 by norm_num]
    · rw [Finset.mem_singleton.mp hε', abs_div, show |(2 : ℝ)| = 2 by norm_num, one_mul]
      linarith [abs_add_le (1 : ℝ) s, show |(1 : ℝ)| = 1 by norm_num]
  have hsum_pow : ∀ x : ℝ, |x| ≤ r → ∀ N ≤ k + 1,
      |∑ i ∈ Finset.range N, x ^ i| ≤ (N : ℝ) * r ^ k := fun x hx N hN ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (r ^ k) fun i hi ↦ by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hx i).trans
        (pow_le_pow_right₀ hr (by have := Finset.mem_range.mp hi; omega))).trans_eq (by simp))
  have hQ_le : ∀ j ∈ Finset.Ico 1 (k + 3),
      |dihedralThreeLargeQ (k + 3) j s| ≤ ((k + 3 : ℕ) : ℝ) * r ^ k := fun j hj ↦ by
    obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
    rw [dihedralThreeLargeQ_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hcard : ((k + 3 - j - 1 : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k + 3 - j - 1) + (j - 1) ≤ k + 3)
    exact (abs_add_le _ _).trans ((add_le_add
      (hsum_pow ((1 + s) / 2) (by simpa using hs_pm 1 (by simp)) _ (by omega))
      (hsum_pow ((1 - s) / 2) (by simpa [sub_eq_add_neg] using hs_pm (-1) (by simp))
        _ (by omega))).trans
      ((by ring : _ = (((k + 3 - j - 1 : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ)) * r ^ k).trans_le
        (mul_le_mul_of_nonneg_right hcard (by positivity))))
  rw [dihedralThreeLargePm_def, ite_eq_right_iff.mpr (by omega), dihedralThreeSmallMajorant_def]
  have hterm : ∀ j ∈ Finset.Ico 1 (k + 3),
      |dihedralThreeLargeQ (k + 3) j s * X ^ (j - 1) * Y ^ (k + 3 - j - 1) /
        (4 * (j.factorial : ℝ) * ((k + 3 - j).factorial : ℝ))| ≤
      ((k + 3 : ℕ) : ℝ) * r ^ (2 * k + 1) / (((k + 2) / 2).factorial : ℝ) := fun j hj ↦ by
    obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
    have hfac : (((k + 2) / 2).factorial : ℝ) ≤
        4 * (j.factorial : ℝ) * ((k + 3 - j).factorial : ℝ) := by
      have h1 : (((k + 2) / 2).factorial : ℝ) ≤
          (j.factorial : ℝ) * ((k + 3 - j).factorial : ℝ) := by
        exact_mod_cast match le_max_iff.mp (by omega : (k + 2) / 2 ≤ max j (k + 3 - j)) with
          | Or.inl h => (Nat.factorial_le h).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
          | Or.inr h => (Nat.factorial_le h).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
      linarith [show 0 ≤ (j.factorial : ℝ) * ((k + 3 - j).factorial : ℝ) by positivity]
    have hXY : |X ^ (j - 1) * Y ^ (k + 3 - j - 1)| ≤ r ^ (k + 1) := by
      rw [abs_mul, abs_pow, abs_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hX _)
        (pow_le_pow_left₀ (abs_nonneg _) hY _) (by positivity) (by positivity)).trans_eq
        (by rw [← pow_add, show (j - 1) + (k + 3 - j - 1) = k + 1 by omega])
    rw [abs_div, mul_assoc (dihedralThreeLargeQ (k + 3) j s), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 4 * (j.factorial : ℝ) * ((k + 3 - j).factorial : ℝ))]
    refine (div_le_div₀ (by positivity) (mul_le_mul (hQ_le j hj) hXY (abs_nonneg _)
      (by positivity)) (by positivity) hfac).trans_eq ?_
    rw [mul_assoc, ← pow_add, show k + (k + 1) = 2 * k + 1 by omega]
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, Nat.card_Ico, show k + 3 - 1 = k + 2 by omega, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have hle : (k : ℝ) + 2 ≤ 2 * ((k : ℝ) + 3) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  rw [mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [pow_succ r (2 * k)]; push_cast; nlinarith [show 0 ≤ ((k : ℝ) + 3) * (r ^ (2 * k) * r) by
    positivity]

/-- Infinite series $P(s, X, Y) = \sum_{m=3}^\infty P_m(s, X, Y)$ on $\mathbb{R}^3$. -/
noncomputable def dihedralThreeLargeP (s X Y : ℝ) : ℝ :=
  ∑' k : ℕ, dihedralThreeLargePm (k + 3) s X Y

theorem dihedralThreeLargeP_def (s X Y : ℝ) :
    dihedralThreeLargeP s X Y = ∑' k : ℕ, dihedralThreeLargePm (k + 3) s X Y := rfl

/-- Pointwise summability of $\sum_{k=0}^\infty P_{k+3}(s, X, Y)$ on all of $\mathbb{R}^3$. -/
theorem summable_dihedralThreeLargePm (s X Y : ℝ) :
    Summable (fun k ↦ dihedralThreeLargePm (k + 3) s X Y) := by
  set r : ℝ := max (max |s| |X|) |Y| + 1
  have hr : 1 ≤ r := by linarith [abs_nonneg Y, le_max_right (max |s| |X|) |Y|]
  refine ((summable_dihedralThreeSmallMajorant r).mul_left r).of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs]
  exact abs_dihedralThreeLargePm_le hr
    (by linarith [le_max_left |s| |X|, le_max_left (max |s| |X|) |Y|])
    (by linarith [le_max_right |s| |X|, le_max_left (max |s| |X|) |Y|])
    (by linarith [le_max_right (max |s| |X|) |Y|])

private lemma continuous_dihedralThreeLargePm (m : ℕ) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ dihedralThreeLargePm m p.1 p.2.1 p.2.2) := by
  by_cases hm : m < 3
  · simp only [dihedralThreeLargePm_def, hm, ↓reduceIte]; exact continuous_const
  · simp only [dihedralThreeLargePm_def, hm, ↓reduceIte, dihedralThreeLargeQ_def]
    exact continuous_finsetSum _ fun _ _ ↦ by fun_prop

/-- The series sum `dihedralThreeLargeP` is continuous on all of $\mathbb{R}^3$. -/
theorem continuous_dihedralThreeLargeP :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ dihedralThreeLargeP p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]; intro p₀
  set r : ℝ := max (max |p₀.1| |p₀.2.1|) |p₀.2.2| + 1
  have hr : 1 ≤ r := by linarith [abs_nonneg p₀.2.2, le_max_right (max |p₀.1| |p₀.2.1|) |p₀.2.2|]
  let U : Set (ℝ × ℝ × ℝ) := Set.Ioo (-r) r ×ˢ (Set.Ioo (-r) r ×ˢ Set.Ioo (-r) r)
  have h1 : |p₀.1| < r := by
    linarith [le_max_left |p₀.1| |p₀.2.1|, le_max_left (max |p₀.1| |p₀.2.1|) |p₀.2.2|]
  have h2 : |p₀.2.1| < r := by
    linarith [le_max_right |p₀.1| |p₀.2.1|, le_max_left (max |p₀.1| |p₀.2.1|) |p₀.2.2|]
  have h3 : |p₀.2.2| < r := by linarith [le_max_right (max |p₀.1| |p₀.2.1|) |p₀.2.2|]
  have hp₀U : p₀ ∈ U := ⟨abs_lt.mp h1, ⟨abs_lt.mp h2, abs_lt.mp h3⟩⟩
  refine (continuousOn_tsum (fun k ↦ (continuous_dihedralThreeLargePm (k + 3)).continuousOn)
    ((summable_dihedralThreeSmallMajorant r).mul_left r) fun k p hp ↦ by
      simp only [Set.mem_prod, Set.mem_Ioo] at hp
      rw [Real.norm_eq_abs]
      exact abs_dihedralThreeLargePm_le hr
        (abs_lt.mpr hp.1).le (abs_lt.mpr hp.2.1).le (abs_lt.mpr hp.2.2).le
    ).continuousAt ((isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds hp₀U)

/-- Global factorization $S(s, X, Y) = (1 - s^2) X Y P(s, X, Y)$ on all of $\mathbb{R}^3$. -/
theorem dihedralThreeLargeS_eq (s X Y : ℝ) :
    dihedralThreeLargeS s X Y = (1 - s ^ 2) * X * Y * dihedralThreeLargeP s X Y := by
  have hS : HasSum (fun k ↦ dihedralThreeLargeSm (k + 3) s X Y) (dihedralThreeLargeS s X Y) := by
    simpa [Finset.sum_range_succ] using
      (hasSum_nat_add_iff' 3).mpr (hasSum_dihedralThreeLargeSm s X Y)
  have hP : HasSum (fun k ↦ (1 - s ^ 2) * X * Y * dihedralThreeLargePm (k + 3) s X Y)
      ((1 - s ^ 2) * X * Y * dihedralThreeLargeP s X Y) := by
    rw [dihedralThreeLargeP_def]; exact (summable_dihedralThreeLargePm s X Y).hasSum.mul_left _
  rw [show (fun k ↦ dihedralThreeLargeSm (k + 3) s X Y) =
      fun k ↦ (1 - s ^ 2) * X * Y * dihedralThreeLargePm (k + 3) s X Y from
    funext fun k ↦ (dihedralThreeLargeSm_eq (by omega) s X Y).trans (by ring)] at hS
  exact hS.unique hP

end CaseASeries

end Papers.arxiv_2401_03957
