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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2401_03957.DihedralThreeLargeCaseA
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Large-Argument Cases (B)–(D) and Global Comparability for $I_2(3)$

Establishes uniform comparability estimates for the reduced $I_2(3)$ Dirichlet heat-kernel ratio
`dihedralThreeG` on Cases (B), (C), and (D) of `dihedralThreeLargeRegion`, proves the sharp
corner bound and $s = 0$ equality witness on Case (D), and unites Cases (A)–(D) with
`isUniformlyComparableOn_dihedralThreeG_small` to obtain global two-sided comparability on
`dihedralThreeTruncLayer`.

## Main declarations

* `Papers.«arxiv-2401.03957».dihedralThreeLargeBondL`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeBondR`,
  `Papers.«arxiv-2401.03957».hasDerivAt_dihedralThreeG_X`,
  `Papers.«arxiv-2401.03957».dihedralThreeG_deriv_eq_bond`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeLargeBondL`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeLargeBondR`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_deriv_dihedralThreeG_caseB`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeG_caseB`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeG_caseC`.
* `Papers.«arxiv-2401.03957».dihedralThreeLargeF`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeF_le_corner`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeF_corner_eq`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeF_zero_one_one`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeF_corner_lt`,
  `Papers.«arxiv-2401.03957».dihedralThreeLargeF_corner_le`,
  `Papers.«arxiv-2401.03957».dihedralThreeG_bounds_caseD`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeG_caseD`,
  `Papers.«arxiv-2401.03957».isUniformlyComparableOn_dihedralThreeG`.

## Source correspondence & errata (`arXiv:2401.03957v1`)

* Section 5 (`\label{sec:dih2}`, `\eqref{est3}`, `\eqref{lala5}`) and Section 5.2
  (`\label{ssec:second}`, Cases (B)–(D), `\eqref{bond}`–`\eqref{bond3}`, `\eqref{bound2}`).
* `\eqref{bound2}` (line 1520) writes strict inequality $F_s(1/(1-s), 1/(1+s)) < (\cosh 1)^{-1}$,
  whereas equality holds at $s = 0$ (`dihedralThreeLargeF_zero_one_one`,
  `dihedralThreeLargeF_corner_le`).
-/

@[expose] public section

namespace Papers.arxiv_2401_03957

open WeylChamber

/-! ### Cases (B) and (C): derivative integration and swap symmetry -/

section CaseBC

/-- Auxiliary factor
$L(s, X, Y) = \frac{\sinh Y (e^{(1 + s)(X + Y)} - 1)}{e^{s Y} e^{2(X + Y)}}$ in the derivative
decomposition of $\partial_X G$. -/
noncomputable def dihedralThreeLargeBondL (s X Y : ℝ) : ℝ :=
  Real.sinh Y * (Real.exp ((1 + s) * (X + Y)) - 1) /
    (Real.exp (s * Y) * Real.exp (2 * (X + Y)))

theorem dihedralThreeLargeBondL_def (s X Y : ℝ) : dihedralThreeLargeBondL s X Y =
    Real.sinh Y * (Real.exp ((1 + s) * (X + Y)) - 1) /
      (Real.exp (s * Y) * Real.exp (2 * (X + Y))) := rfl

/-- Auxiliary factor
$R(s, X, Y) = 1 - \frac{1 + s}{1 - s} \frac{1 - e^{-(1 - s)(X + Y)}}{e^{(1 + s)(X + Y)} - 1}$ in
the derivative decomposition of $\partial_X G$. -/
noncomputable def dihedralThreeLargeBondR (s X Y : ℝ) : ℝ :=
  1 - (1 + s) / (1 - s) *
    ((1 - Real.exp (-(1 - s) * (X + Y))) / (Real.exp ((1 + s) * (X + Y)) - 1))

theorem dihedralThreeLargeBondR_def (s X Y : ℝ) : dihedralThreeLargeBondR s X Y =
    1 - (1 + s) / (1 - s) *
      ((1 - Real.exp (-(1 - s) * (X + Y))) / (Real.exp ((1 + s) * (X + Y)) - 1)) := rfl

/-- Partial derivative formula for $X \mapsto G(s, X, Y)$ whenever $X + Y \ne 0$. -/
theorem hasDerivAt_dihedralThreeG_X {s X Y : ℝ} (hXY : X + Y ≠ 0) :
    HasDerivAt (fun t ↦ dihedralThreeG s t Y)
      (Real.sinh Y / (Real.exp (s * Y) * Real.sinh (X + Y) ^ 2) *
        (Real.exp (s * (X + Y)) * (Real.cosh (X + Y) - s * Real.sinh (X + Y)) - 1)) X := by
  have hsinh : Real.sinh (X + Y) ≠ 0 :=
    mt (fun h ↦ Real.sinh_strictMono.injective (h.trans Real.sinh_zero.symm)) hXY
  have hd_num : HasDerivAt
      (fun t ↦ Real.exp (s * t) * Real.sinh Y + Real.exp (-s * Y) * Real.sinh t)
      (s * Real.exp (s * X) * Real.sinh Y + Real.exp (-s * Y) * Real.cosh X) X :=
    ((((hasDerivAt_id' X).const_mul s).exp.mul_const (Real.sinh Y)).congr_deriv (by ring)).fun_add
      (((Real.hasDerivAt_sinh X).const_mul (Real.exp (-s * Y))).congr_deriv (by ring))
  have hd_den : HasDerivAt (fun t ↦ Real.sinh (t + Y)) (Real.cosh (X + Y)) X :=
    (((hasDerivAt_id' X).fun_add (hasDerivAt_const X Y)).sinh).congr_deriv (by ring)
  simp_rw [dihedralThreeG_def]
  refine ((hasDerivAt_const X (1 : ℝ)).fun_sub (hd_num.div hd_den hsinh)).congr_deriv ?_
  have hsub : Real.cosh (X + Y) * Real.sinh X - Real.sinh (X + Y) * Real.cosh X =
      -Real.sinh Y := by
    have hs := Real.sinh_sub X (X + Y); rw [show X - (X + Y) = -Y by ring, Real.sinh_neg] at hs
    linarith
  have he2 : Real.exp (s * Y) * Real.exp (-s * Y) = 1 := by rw [← Real.exp_add]; simp
  have he3 : Real.exp (s * Y) * Real.exp (s * X) = Real.exp (s * (X + Y)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexpY : Real.exp (s * Y) ≠ 0 := (Real.exp_pos _).ne'
  rw [zero_sub]; simp only [neg_mul]; field_simp
  rw [mul_comm _ (Real.exp (s * Y)), show -(s * Y) = -s * Y by ring]
  linear_combination Real.sinh Y * (Real.cosh (X + Y) - s * Real.sinh (X + Y)) * he3 +
    (Real.cosh (X + Y) * Real.sinh X - Real.sinh (X + Y) * Real.cosh X) * he2 + hsub

private lemma bracket_eq_bond (s Z : ℝ) :
    Real.exp (s * Z) * (Real.cosh Z - s * Real.sinh Z) - 1 =
      (1 - s) / 2 * (Real.exp ((1 + s) * Z) - 1) -
        (1 + s) / 2 * (1 - Real.exp (-(1 - s) * Z)) := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have hp : Real.exp (s * Z) * Real.exp Z = Real.exp ((1 + s) * Z) := by
    rw [← Real.exp_add]; congr 1; ring
  have hm : Real.exp (s * Z) * Real.exp (-Z) = Real.exp (-(1 - s) * Z) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination ((1 - s) / 2) * hp + ((1 + s) / 2) * hm

/-- Algebraic factorization of the derivative profile on $|s| < 1$ and $X + Y > 0$ into
$\frac{1 - s}{2} \frac{e^{2(X+Y)}}{\sinh^2(X+Y)} L(s, X, Y) R(s, X, Y)$. -/
theorem dihedralThreeG_deriv_eq_bond {s X Y : ℝ} (hs : |s| < 1) (hXY : 0 < X + Y) :
    Real.sinh Y / (Real.exp (s * Y) * Real.sinh (X + Y) ^ 2) *
        (Real.exp (s * (X + Y)) * (Real.cosh (X + Y) - s * Real.sinh (X + Y)) - 1) =
      (1 - s) / 2 * (Real.exp (2 * (X + Y)) / Real.sinh (X + Y) ^ 2) *
        dihedralThreeLargeBondL s X Y * dihedralThreeLargeBondR s X Y := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have h1s : 1 - s ≠ 0 := by linarith
  have hexp1 : Real.exp ((1 + s) * (X + Y)) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hXY))).ne'
  have hsinh : Real.sinh (X + Y) ≠ 0 := (Real.sinh_pos_iff.mpr hXY).ne'
  have hexpY : Real.exp (s * Y) ≠ 0 := (Real.exp_pos _).ne'
  have hexp2 : Real.exp (2 * (X + Y)) ≠ 0 := (Real.exp_pos _).ne'
  set A := Real.exp ((1 + s) * (X + Y)) - 1
  set B := 1 - Real.exp (-(1 - s) * (X + Y))
  have hrhs : (1 - s) / 2 * (Real.exp (2 * (X + Y)) / Real.sinh (X + Y) ^ 2) *
      (Real.sinh Y * A / (Real.exp (s * Y) * Real.exp (2 * (X + Y)))) *
      (1 - (1 + s) / (1 - s) * (B / A)) =
      Real.sinh Y / (Real.exp (s * Y) * Real.sinh (X + Y) ^ 2) *
        ((1 - s) / 2 * A - (1 + s) / 2 * B) := by field_simp
  rw [dihedralThreeLargeBondL_def, dihedralThreeLargeBondR_def]
  change _ = (1 - s) / 2 * (Real.exp (2 * (X + Y)) / Real.sinh (X + Y) ^ 2) *
    (Real.sinh Y * A / (Real.exp (s * Y) * Real.exp (2 * (X + Y)))) *
    (1 - (1 + s) / (1 - s) * (B / A))
  rw [hrhs, bracket_eq_bond]

/-- Uniform comparability $L(s, X, Y) \simeq 1$ on `dihedralThreeLargeCaseB`. -/
theorem isUniformlyComparableOn_dihedralThreeLargeBondL :
    IsUniformlyComparableOn dihedralThreeLargeCaseB
      (fun p ↦ dihedralThreeLargeBondL p.1 p.2.1 p.2.2) (fun _ ↦ 1) := by
  rw [isUniformlyComparableOn_iff_exists_pos]
  have he1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  refine ⟨(1 - Real.exp (-1)) ^ 2 / (2 * Real.exp 1), 1 / 2, by positivity, by norm_num, ?_⟩
  rintro ⟨s, X, Y⟩ hp
  rw [mem_dihedralThreeLargeCaseB_iff, mem_dihedralThreeLargeRegion_iff] at hp; dsimp only at hp ⊢
  obtain ⟨⟨hs, hX, hY, _⟩, h1X, h1Y⟩ := hp; obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have h1s : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hY_half : 1 / 2 < Y := by
    have hlt : (1 + s) * Y < 2 * Y := mul_lt_mul_of_pos_right (by linarith) hY; linarith
  have h1psXY : 1 < (1 + s) * (X + Y) := by nlinarith
  have hrew : dihedralThreeLargeBondL s X Y =
      ((1 - Real.exp (-2 * Y)) / 2) * (1 - Real.exp (-(1 + s) * (X + Y))) *
        Real.exp (-(1 - s) * X) := by
    rw [dihedralThreeLargeBondL_def, ← two_mul_sinh_div_exp Y]
    have hexp_split : Real.exp (Y + (1 + s) * (X + Y)) =
        Real.exp (s * Y) * Real.exp (2 * (X + Y)) * Real.exp (-(1 - s) * X) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hexp_diff : (1 - Real.exp (-(1 + s) * (X + Y))) * Real.exp ((1 + s) * (X + Y)) =
        Real.exp ((1 + s) * (X + Y)) - 1 := by
      rw [sub_mul, one_mul, ← Real.exp_add,
        show -(1 + s) * (X + Y) + (1 + s) * (X + Y) = 0 by ring, Real.exp_zero]
    have hY_ne : Real.exp Y ≠ 0 := (Real.exp_pos Y).ne'
    have hsY_ne : Real.exp (s * Y) ≠ 0 := (Real.exp_pos _).ne'
    have h2_ne : Real.exp (2 * (X + Y)) ≠ 0 := (Real.exp_pos _).ne'
    rw [← hexp_diff, show 2 * Real.sinh Y / Real.exp Y / 2 *
        (1 - Real.exp (-(1 + s) * (X + Y))) * Real.exp (-(1 - s) * X) =
        Real.sinh Y * (1 - Real.exp (-(1 + s) * (X + Y))) * Real.exp (-(1 - s) * X) /
          Real.exp Y by ring,
      div_eq_div_iff (mul_ne_zero hsY_ne h2_ne) hY_ne]
    calc Real.sinh Y * ((1 - Real.exp (-(1 + s) * (X + Y))) * Real.exp ((1 + s) * (X + Y))) *
          Real.exp Y
        = Real.sinh Y * (1 - Real.exp (-(1 + s) * (X + Y))) *
            Real.exp (Y + (1 + s) * (X + Y)) := by rw [Real.exp_add]; ring
      _ = Real.sinh Y * (1 - Real.exp (-(1 + s) * (X + Y))) * Real.exp (-(1 - s) * X) *
            (Real.exp (s * Y) * Real.exp (2 * (X + Y))) := by rw [hexp_split]; ring
  rw [hrew]
  have hb1 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-2 * Y) ∧ 1 - Real.exp (-2 * Y) ≤ 1 :=
    ⟨by linarith [Real.exp_le_exp.mpr (by linarith : -2 * Y ≤ -1)],
     by linarith [Real.exp_pos (-2 * Y)]⟩
  have hb2 : 1 - Real.exp (-1) ≤ 1 - Real.exp (-(1 + s) * (X + Y)) ∧
      1 - Real.exp (-(1 + s) * (X + Y)) ≤ 1 :=
    ⟨by linarith [Real.exp_le_exp.mpr (by linarith : -(1 + s) * (X + Y) ≤ -1)],
     by linarith [Real.exp_pos (-(1 + s) * (X + Y))]⟩
  have hb3 : (Real.exp 1)⁻¹ ≤ Real.exp (-(1 - s) * X) ∧ Real.exp (-(1 - s) * X) ≤ 1 :=
    ⟨by rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith),
     Real.exp_le_one_iff.mpr (by nlinarith)⟩
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [mul_one, show (1 - Real.exp (-1)) ^ 2 / (2 * Real.exp 1) =
        ((1 - Real.exp (-1)) / 2) * (1 - Real.exp (-1)) * (Real.exp 1)⁻¹ by ring]
    exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hb1.1 (by norm_num))
      hb2.1 he1.le (div_nonneg (by linarith) (by norm_num)))
      hb3.1 (inv_nonneg.mpr (Real.exp_pos 1).le)
      (mul_nonneg (div_nonneg (by linarith) (by norm_num)) (by linarith [hb2.1]))
  · rw [mul_one]
    exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hb1.2 (by norm_num))
        hb2.2 (by linarith [hb2.1]) (by norm_num))
      hb3.2 (Real.exp_pos _).le (by norm_num)).trans_eq (by ring)

/-- Uniform comparability $R(s, X, Y) \simeq 1$ on `dihedralThreeLargeRegion` (all $|s| < 1$,
$X, Y > 0$, $X + Y \ge 1$). -/
theorem isUniformlyComparableOn_dihedralThreeLargeBondR :
    IsUniformlyComparableOn dihedralThreeLargeRegion
      (fun p ↦ dihedralThreeLargeBondR p.1 p.2.1 p.2.2) (fun _ ↦ 1) := by
  set ε : ℝ := max (1 / dihedralThreeExpPosQuot 1) (dihedralThreeExpNegQuot 1)
  have hε_lt : ε < 1 := by
    simpa [ε] using (dihedralThreeExpNegQuot_div_expPosQuot_le two_pos one_pos one_pos
      (by norm_num)).2
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨1 - ε, 1, sub_pos.mpr hε_lt, zero_lt_one, ?_⟩
  rintro ⟨s, X, Y⟩ hp; rw [mem_dihedralThreeLargeRegion_iff] at hp; dsimp only at hp ⊢
  obtain ⟨hs, hX, hY, hXY⟩ := hp; obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have h1s : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  have hZ : 0 < X + Y := add_pos hX hY
  set u := (1 - s) * (X + Y)
  set v := (1 + s) * (X + Y)
  have hu : 0 < u := mul_pos h1s hZ
  have hv : 0 < v := mul_pos h1ps hZ
  have hid : dihedralThreeLargeBondR s X Y =
      1 - dihedralThreeExpNegQuot u / dihedralThreeExpPosQuot v := by
    rw [dihedralThreeLargeBondR_def, dihedralThreeExpNegQuot_def, dihedralThreeExpPosQuot_def]
    dsimp only [u, v]
    have hZ_ne : X + Y ≠ 0 := hZ.ne'; have h1s_ne : 1 - s ≠ 0 := h1s.ne'
    have h1ps_ne : 1 + s ≠ 0 := h1ps.ne'
    have hev_ne : Real.exp ((1 + s) * (X + Y)) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hv)).ne'
    rw [show -(1 - s) * (X + Y) = -((1 - s) * (X + Y)) by ring]; field_simp
  rw [hid]
  have hb := (dihedralThreeExpNegQuot_div_expPosQuot_le two_pos hu hv
    (by dsimp only [u, v]; linarith)).1
  rw [show (2 : ℝ) / 2 = 1 by norm_num] at hb
  refine ⟨zero_lt_one, ?_, ?_⟩ <;> rw [mul_one] <;>
    linarith [div_pos (dihedralThreeExpNegQuot_pos hu) (dihedralThreeExpPosQuot_pos hv)]

/-- Uniform comparability $\partial_X G(s, X, Y) \simeq 1 - s$ on `dihedralThreeLargeCaseB`. -/
theorem isUniformlyComparableOn_deriv_dihedralThreeG_caseB :
    IsUniformlyComparableOn dihedralThreeLargeCaseB
      (fun p ↦ deriv (fun t ↦ dihedralThreeG p.1 t p.2.2) p.2.1)
      (fun p ↦ 1 - p.1) := by
  have hsinh2 : IsUniformlyComparableOn dihedralThreeLargeCaseB
      (fun p ↦ Real.exp (2 * (p.2.1 + p.2.2)) / Real.sinh (p.2.1 + p.2.2) ^ 2) (fun _ ↦ 1) := by
    rw [isUniformlyComparableOn_iff_exists_pos]
    have he2 : 0 < 1 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    refine ⟨4, 4 / (1 - Real.exp (-2)) ^ 2, by norm_num, by positivity, ?_⟩
    rintro ⟨s, X, Y⟩ hp
    rw [mem_dihedralThreeLargeCaseB_iff, mem_dihedralThreeLargeRegion_iff] at hp
    dsimp only at hp ⊢; obtain ⟨⟨_, hX, hY, hXY⟩, _, _⟩ := hp
    have hZ : 0 < X + Y := add_pos hX hY
    have h1Z : 0 < 1 - Real.exp (-2 * (X + Y)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hrew : Real.exp (2 * (X + Y)) / Real.sinh (X + Y) ^ 2 =
        4 / (1 - Real.exp (-2 * (X + Y))) ^ 2 := by
      have hsq := congrArg (· ^ 2) (two_mul_sinh_div_exp (X + Y))
      rw [div_pow, mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (X + Y) = 2 * (X + Y) by
        push_cast; ring, div_eq_iff (Real.exp_pos _).ne'] at hsq
      rw [div_eq_div_iff (sq_pos_of_pos (Real.sinh_pos_iff.mpr hZ)).ne'
        (sq_pos_of_pos h1Z).ne']; linarith
    rw [hrew]
    have h1_lo : 1 - Real.exp (-2) ≤ 1 - Real.exp (-2 * (X + Y)) := by
      linarith [Real.exp_le_exp.mpr (by linarith : -2 * (X + Y) ≤ -2)]
    refine ⟨zero_lt_one, ?_, ?_⟩ <;> rw [mul_one]
    · rw [le_div_iff₀ (sq_pos_of_pos h1Z)]
      nlinarith [show 1 - Real.exp (-2 * (X + Y)) ≤ 1 by linarith [Real.exp_pos (-2 * (X + Y))]]
    · exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos he2)
        (pow_le_pow_left₀ he2.le h1_lo 2)
  have h1s : IsUniformlyComparableOn dihedralThreeLargeCaseB
      (fun p ↦ (1 - p.1) / 2) (fun p ↦ 1 - p.1) := by
    rw [isUniformlyComparableOn_iff_exists_pos]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, fun p hp ↦ ?_⟩
    rw [mem_dihedralThreeLargeCaseB_iff, mem_dihedralThreeLargeRegion_iff] at hp
    have hs := abs_lt.mp hp.1.1; exact ⟨by linarith, by linarith, by linarith⟩
  refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun p _ ↦ by ring)).mp
    (((h1s.mul hsinh2).mul isUniformlyComparableOn_dihedralThreeLargeBondL).mul
      (isUniformlyComparableOn_dihedralThreeLargeBondR.mono_set fun _ hp ↦ hp.1))
  rw [mem_dihedralThreeLargeCaseB_iff, mem_dihedralThreeLargeRegion_iff] at hp
  obtain ⟨⟨hs, hX, hY, _⟩, _, _⟩ := hp; have hZ : 0 < p.2.1 + p.2.2 := add_pos hX hY
  rw [(hasDerivAt_dihedralThreeG_X hZ.ne').deriv, dihedralThreeG_deriv_eq_bond hs hZ]

private lemma dihedralThreeG_zero_left (s Y : ℝ) (hY : 0 < Y) : dihedralThreeG s 0 Y = 0 := by
  rw [dihedralThreeG_def, mul_zero, Real.exp_zero, one_mul, Real.sinh_zero, mul_zero, add_zero,
    zero_add, div_self (Real.sinh_pos_iff.mpr hY).ne', sub_self]

private lemma dihedralThreeG_small_bdry_bounds {C_s : ℝ} (hCs : 1 ≤ C_s)
    (hs_comp : ∀ p ∈ dihedralThreeSmallRegion,
      C_s⁻¹ * (((1 - p.1) * p.2.1 / ((1 - p.1) * p.2.1 + 1)) *
        ((1 + p.1) * p.2.2 / ((1 + p.1) * p.2.2 + 1))) ≤ dihedralThreeG p.1 p.2.1 p.2.2 ∧
      dihedralThreeG p.1 p.2.1 p.2.2 ≤
        C_s * (((1 - p.1) * p.2.1 / ((1 - p.1) * p.2.1 + 1)) *
          ((1 + p.1) * p.2.2 / ((1 + p.1) * p.2.2 + 1))))
    {s Y : ℝ} (hs : |s| < 1) (hY : 0 < Y) (hY1 : Y < 1) (h1Y : 1 ≤ (1 + s) * Y) :
    (C_s * 4)⁻¹ * ((1 - s) * (1 - Y)) ≤ dihedralThreeG s (1 - Y) Y ∧
      dihedralThreeG s (1 - Y) Y ≤ C_s * ((1 - s) * (1 - Y)) := by
  have h1s : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
  have h1ps : 0 < 1 + s := by linarith [(abs_lt.mp hs).1]
  have h1Y_pos : 0 < 1 - Y := sub_pos.mpr hY1
  have hs_pos : 0 < s := by nlinarith
  have h1sY : (1 - s) * (1 - Y) < 1 := by nlinarith
  have hCs_pos : 0 < C_s := zero_lt_one.trans_le hCs
  have hbd : ∀ t ∈ Set.Ioo (0 : ℝ) (1 - Y),
      (C_s * 4)⁻¹ * ((1 - s) * t) ≤ dihedralThreeG s t Y ∧
        dihedralThreeG s t Y ≤ C_s * ((1 - s) * t) := fun t ⟨ht0, ht1⟩ ↦ by
    obtain ⟨hlo, hhi⟩ := hs_comp (s, t, Y) ⟨hs, ht0, hY, by linarith⟩; dsimp only at hlo hhi
    have ht_lt : (1 - s) * t < 1 := by nlinarith
    have h1s_t : 0 < (1 - s) * t := mul_pos h1s ht0
    have hmul_lo : ((1 - s) * t / 2) * (1 / 2) ≤
        ((1 - s) * t / ((1 - s) * t + 1)) * ((1 + s) * Y / ((1 + s) * Y + 1)) :=
      mul_le_mul (div_le_div_of_nonneg_left h1s_t.le (by linarith) (by linarith))
        (by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith)
        (by norm_num) (by positivity)
    have hmul_hi : ((1 - s) * t / ((1 - s) * t + 1)) * ((1 + s) * Y / ((1 + s) * Y + 1)) ≤
        ((1 - s) * t) * 1 :=
      mul_le_mul (div_le_self h1s_t.le (by linarith))
        (by rw [div_le_one (by linarith)]; linarith) (by positivity) (by positivity)
    refine ⟨?_, ?_⟩
    · calc (C_s * 4)⁻¹ * ((1 - s) * t) = C_s⁻¹ * (((1 - s) * t / 2) * (1 / 2)) := by ring
        _ ≤ C_s⁻¹ * (((1 - s) * t / ((1 - s) * t + 1)) * ((1 + s) * Y / ((1 + s) * Y + 1))) :=
            mul_le_mul_of_nonneg_left hmul_lo (inv_nonneg.mpr hCs_pos.le)
        _ ≤ dihedralThreeG s t Y := hlo
    · nlinarith [mul_le_mul_of_nonneg_left hmul_hi hCs_pos.le]
  let seq : ℕ → ℝ := fun n ↦ (1 - Y) * (1 - 1 / ((n : ℝ) + 2))
  have hmem_seq : ∀ n, seq n ∈ Set.Ioo (0 : ℝ) (1 - Y) := fun n ↦ by
    have hinv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hinv_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨mul_pos h1Y_pos (by linarith), by nlinarith⟩
  have hinv_t : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds (1 - Y)) := by
    simpa [seq] using (tendsto_const_nhds (x := 1 - Y)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_t)
  have hG_cont :=
    (hasDerivAt_dihedralThreeG_X (s := s) (by linarith : (1 - Y) + Y ≠ 0)).continuousAt
  have hlin_cont : ContinuousAt (fun t ↦ (1 - s) * t) (1 - Y) :=
    continuousAt_const.mul continuousAt_id
  refine ⟨le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (hlin_cont.tendsto.comp hseq_tend))
      (hG_cont.tendsto.comp hseq_tend) (Filter.Eventually.of_forall fun n ↦ (hbd _ (hmem_seq n)).1),
    le_of_tendsto_of_tendsto (hG_cont.tendsto.comp hseq_tend)
      (tendsto_const_nhds.mul (hlin_cont.tendsto.comp hseq_tend))
      (Filter.Eventually.of_forall fun n ↦ (hbd _ (hmem_seq n)).2)⟩

/-- Case (B) comparability: $G(s, X, Y) \simeq (1 - s) X$ on `dihedralThreeLargeCaseB`. -/
theorem isUniformlyComparableOn_dihedralThreeG_caseB :
    IsUniformlyComparableOn dihedralThreeLargeCaseB
      (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2)
      (fun p ↦ (1 - p.1) * p.2.1) := by
  obtain ⟨C_d, hCd, hderiv⟩ := isUniformlyComparableOn_deriv_dihedralThreeG_caseB
  obtain ⟨C_s, hCs, hsmall⟩ := isUniformlyComparableOn_dihedralThreeG_small
  have hCd0 : 0 < C_d := zero_lt_one.trans_le hCd
  have hCs0 : 0 < C_s := zero_lt_one.trans_le hCs
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨min C_d⁻¹ (C_s * 4)⁻¹, max C_d C_s, lt_min (inv_pos.mpr hCd0) (by positivity),
    lt_of_lt_of_le zero_lt_one (le_trans hCd (le_max_left _ _)), ?_⟩
  rintro ⟨s, X, Y⟩ hp; rw [mem_dihedralThreeLargeCaseB_iff, mem_dihedralThreeLargeRegion_iff] at hp
  dsimp only at hp ⊢; obtain ⟨⟨hs, hX, hY, hXY⟩, h1X, h1Y⟩ := hp
  have h1s : 0 < 1 - s := by linarith [(abs_lt.mp hs).2]
  have h1sX_pos : 0 < (1 - s) * X := mul_pos h1s hX
  have hmvt : ∀ a b : ℝ, 0 ≤ a → a < b → 1 ≤ a + Y → (1 - s) * b < 1 →
      C_d⁻¹ * ((1 - s) * (b - a)) ≤ dihedralThreeG s b Y - dihedralThreeG s a Y ∧
        dihedralThreeG s b Y - dihedralThreeG s a Y ≤ C_d * ((1 - s) * (b - a)) :=
    fun a b ha hab haY hbX ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ dihedralThreeG s t Y)
      (fun t ↦ deriv (fun u ↦ dihedralThreeG s u Y) t) hab
      (fun t ht ↦ (hasDerivAt_dihedralThreeG_X
        (by linarith [ht.1, hY] : t + Y ≠ 0)).continuousAt.continuousWithinAt)
      fun t ht ↦ by
        have hd := hasDerivAt_dihedralThreeG_X (s := s) (by linarith [ht.1, hY] : t + Y ≠ 0)
        exact hd.deriv.symm ▸ hd
    have hξ_mem : (s, ξ, Y) ∈ dihedralThreeLargeCaseB := by
      rw [mem_dihedralThreeLargeCaseB_iff, mem_dihedralThreeLargeRegion_iff]
      refine ⟨⟨hs, lt_of_le_of_lt ha hξ.1, hY, by linarith [hξ.1]⟩, by nlinarith [hξ.2], h1Y⟩
    obtain ⟨_, hd_lo, hd_hi⟩ := hderiv (s, ξ, Y) hξ_mem; dsimp only at hd_lo hd_hi
    rw [hslope, le_div_iff₀ (sub_pos.mpr hab)] at hd_lo
    rw [hslope, div_le_iff₀ (sub_pos.mpr hab)] at hd_hi
    exact ⟨by nlinarith, by nlinarith⟩
  rcases le_or_gt 1 Y with hY1 | hY1
  · obtain ⟨hlo, hhi⟩ := hmvt 0 X le_rfl hX (by linarith) h1X
    rw [dihedralThreeG_zero_left s Y hY, sub_zero, sub_zero] at hlo hhi
    exact ⟨h1sX_pos, (mul_le_mul_of_nonneg_right (min_le_left _ _) h1sX_pos.le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h1sX_pos.le)⟩
  · have hbd0 := dihedralThreeG_small_bdry_bounds hCs
      (fun p hp ↦ ⟨(hsmall p hp).2.1, (hsmall p hp).2.2⟩) hs hY hY1 h1Y
    rcases eq_or_lt_of_le (show 1 - Y ≤ X by linarith) with hEq | hLt
    · rw [← hEq]; have h1sY : 0 < (1 - s) * (1 - Y) := mul_pos h1s (sub_pos.mpr hY1)
      exact ⟨by rwa [hEq], (mul_le_mul_of_nonneg_right (min_le_right _ _) h1sY.le).trans hbd0.1,
        hbd0.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h1sY.le)⟩
    · obtain ⟨hlo, hhi⟩ := hmvt (1 - Y) X (by linarith) hLt (by linarith) h1X
      refine ⟨h1sX_pos, ?_, ?_⟩ <;>
        linarith [mul_le_mul_of_nonneg_right (min_le_right C_d⁻¹ (C_s * 4)⁻¹)
          (mul_pos h1s (sub_pos.mpr hY1)).le,
          mul_le_mul_of_nonneg_right (min_le_left C_d⁻¹ (C_s * 4)⁻¹)
            (mul_pos h1s (sub_pos.mpr hLt)).le,
          mul_le_mul_of_nonneg_right (le_max_right C_d C_s) (mul_pos h1s (sub_pos.mpr hY1)).le,
          mul_le_mul_of_nonneg_right (le_max_left C_d C_s) (mul_pos h1s (sub_pos.mpr hLt)).le]

/-- Case (C) comparability: $G(s, X, Y) \simeq (1 + s) Y$ on `dihedralThreeLargeCaseC`. -/
theorem isUniformlyComparableOn_dihedralThreeG_caseC :
    IsUniformlyComparableOn dihedralThreeLargeCaseC
      (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2)
      (fun p ↦ (1 + p.1) * p.2.2) := by
  let sw : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (-p.1, p.2.2, p.2.1)
  have hmaps : Set.MapsTo sw dihedralThreeLargeCaseC dihedralThreeLargeCaseB := by
    rintro ⟨s, X, Y⟩ hp
    rw [mem_dihedralThreeLargeCaseC_iff, mem_dihedralThreeLargeRegion_iff] at hp
    obtain ⟨⟨hs, hX, hY, hXY⟩, h1X, h1Y⟩ := hp
    rw [mem_dihedralThreeLargeCaseB_iff, mem_dihedralThreeLargeRegion_iff]
    refine ⟨⟨by rwa [abs_neg], hY, hX, by linarith⟩, ?_, ?_⟩ <;> dsimp only [sw] <;> linarith
  refine (IsUniformlyComparableOn.congr (fun p _ ↦ ?_) (fun p _ ↦ by dsimp only [sw]; ring)).mp
    (isUniformlyComparableOn_dihedralThreeG_caseB.comp_mapsTo hmaps)
  dsimp only [Function.comp_apply, sw]; simpa [neg_neg] using dihedralThreeG_swap (-p.1) p.2.1 p.2.2

end CaseBC

/-! ### Case (D) and global comparability on the truncated layer -/

section CaseDAndGlobal

/-- Ratio subtracted from $1$ in `dihedralThreeG`:
$F_s(X, Y) = \frac{e^{s X} \sinh Y + e^{-s Y} \sinh X}{\sinh(X + Y)}$. -/
noncomputable def dihedralThreeLargeF (s X Y : ℝ) : ℝ :=
  (Real.exp (s * X) * Real.sinh Y + Real.exp (-s * Y) * Real.sinh X) / Real.sinh (X + Y)

theorem dihedralThreeLargeF_def (s X Y : ℝ) : dihedralThreeLargeF s X Y =
    (Real.exp (s * X) * Real.sinh Y + Real.exp (-s * Y) * Real.sinh X) / Real.sinh (X + Y) := rfl

/-- Symmetry $F_{-s}(Y, X) = F_s(X, Y)$. -/
theorem dihedralThreeLargeF_swap (s X Y : ℝ) :
    dihedralThreeLargeF (-s) Y X = dihedralThreeLargeF s X Y := by
  simp only [dihedralThreeLargeF_def, neg_neg, add_comm Y X]; ring

/-- Relation $G(s, X, Y) = 1 - F_s(X, Y)$. -/
theorem dihedralThreeG_eq_one_sub_F (s X Y : ℝ) :
    dihedralThreeG s X Y = 1 - dihedralThreeLargeF s X Y := by
  rw [dihedralThreeG_def, dihedralThreeLargeF_def]

private lemma hasDerivAt_dihedralThreeLargeF_X {s X Y : ℝ} (hXY : X + Y ≠ 0) :
    HasDerivAt (fun t ↦ dihedralThreeLargeF s t Y)
      (Real.sinh Y / Real.exp (s * Y) *
        (1 - Real.exp (s * (X + Y)) * (Real.cosh (X + Y) - s * Real.sinh (X + Y))) /
          Real.sinh (X + Y) ^ 2) X := by
  have hd := (hasDerivAt_const X (1 : ℝ)).fun_sub (hasDerivAt_dihedralThreeG_X (s := s) hXY)
  rw [show (fun t ↦ 1 - dihedralThreeG s t Y) = fun t ↦ dihedralThreeLargeF s t Y from
    funext fun t ↦ by rw [dihedralThreeG_eq_one_sub_F]; ring] at hd
  exact hd.congr_deriv (by ring)

private lemma one_lt_exp_cosh_sub_mul_sinh_of_caseD {r Z : ℝ} (hr : |r| < 1)
    (hZ : 2 / (1 - r ^ 2) ≤ Z) : 1 < Real.exp (r * Z) * (Real.cosh Z - r * Real.sinh Z) := by
  obtain ⟨hr_lo, hr_hi⟩ := abs_lt.mp hr
  have h1r : 0 < 1 - r := by linarith
  have h1pr : 0 < 1 + r := by linarith
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hZ0 : 0 < 2 / (1 - r ^ 2) := by positivity
  have hid : ∀ t : ℝ, Real.exp (r * t) * (Real.cosh t - r * Real.sinh t) =
      (1 - r) / 2 * Real.exp ((1 + r) * t) + (1 + r) / 2 * Real.exp (-(1 - r) * t) := fun t ↦ by
    rw [Real.cosh_eq, Real.sinh_eq]
    have h1 : Real.exp (r * t) * Real.exp t = Real.exp ((1 + r) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (r * t) * Real.exp (-t) = Real.exp (-(1 - r) * t) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination ((1 - r) / 2) * h1 + ((1 + r) / 2) * h2
  have hmono : MonotoneOn (fun t : ℝ ↦ Real.exp (r * t) * (Real.cosh t - r * Real.sinh t))
      (Set.Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun x ↦ Real.exp (r * x) * (Real.cosh x - r * Real.sinh x))
        ((1 - r ^ 2) / 2 * (Real.exp ((1 + r) * t) - Real.exp (-(1 - r) * t))) t := fun t ↦ by
      simp_rw [hid]
      refine ((((hasDerivAt_id' t).const_mul (1 + r)).exp.const_mul ((1 - r) / 2)).fun_add
        (((hasDerivAt_id' t).const_mul (-(1 - r))).exp.const_mul ((1 + r) / 2))).congr_deriv ?_
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht; rw [(hd t).deriv]; have ht0 : 0 < t := ht
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have hle := hmono (Set.mem_Ici.mpr hZ0.le) (Set.mem_Ici.mpr (lt_of_lt_of_le hZ0 hZ).le) hZ
  have hm := mul_lt_mul_of_pos_left (Real.add_one_lt_exp (div_pos two_pos h1r).ne')
    (by positivity : 0 < (1 - r) / 2)
  rw [mul_add, mul_one, show (1 - r) / 2 * (2 / (1 - r)) = 1 by field_simp] at hm
  have ha : (1 + r) * (2 / (1 - r ^ 2)) = 2 / (1 - r) := by
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]; field_simp
  dsimp only at hle; rw [hid (2 / (1 - r ^ 2)), ha] at hle
  linarith [mul_pos (by linarith : 0 < (1 + r) / 2) (Real.exp_pos (-(1 - r) * (2 / (1 - r ^ 2))))]

/-- Monotonicity of $F_s(X, Y)$ in $X$ and $Y$ on Case (D) for $|s| < 1$, yielding
$F_s(X, Y) \le F_s(1 / (1 - s), 1 / (1 + s))$. -/
theorem dihedralThreeLargeF_le_corner {s X Y : ℝ} (hs : |s| < 1) (hX : 1 ≤ (1 - s) * X)
    (hY : 1 ≤ (1 + s) * Y) :
    dihedralThreeLargeF s X Y ≤ dihedralThreeLargeF s (1 / (1 - s)) (1 / (1 + s)) := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs; have h1s : 0 < 1 - s := by linarith
  have hanti_X : ∀ s₀ X₀ Y₀ : ℝ, |s₀| < 1 → 1 ≤ (1 + s₀) * Y₀ → 1 ≤ (1 - s₀) * X₀ →
      dihedralThreeLargeF s₀ X₀ Y₀ ≤ dihedralThreeLargeF s₀ (1 / (1 - s₀)) Y₀ := by
    intro s₀ X₀ Y₀ hs₀ hY₀ hX₀; obtain ⟨hs₀_lo, hs₀_hi⟩ := abs_lt.mp hs₀
    have h1s₀ : 0 < 1 - s₀ := by linarith
    have h1ps₀ : 0 < 1 + s₀ := by linarith
    have hY₀_ge : 1 / (1 + s₀) ≤ Y₀ := (div_le_iff₀ h1ps₀).mpr (by linarith)
    have hX₀_ge : 1 / (1 - s₀) ≤ X₀ := (div_le_iff₀ h1s₀).mpr (by linarith)
    have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le (div_pos one_pos h1ps₀) hY₀_ge
    have h1s₀_pos : 0 < 1 / (1 - s₀) := div_pos one_pos h1s₀
    have hanti : AntitoneOn (fun t ↦ dihedralThreeLargeF s₀ t Y₀) (Set.Ici (1 / (1 - s₀))) :=
      antitoneOn_of_deriv_nonpos (convex_Ici (1 / (1 - s₀)))
        (fun t (ht : 1 / (1 - s₀) ≤ t) ↦ (hasDerivAt_dihedralThreeLargeF_X
          (by linarith [hY₀_pos, h1s₀_pos] : t + Y₀ ≠ 0)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hasDerivAt_dihedralThreeLargeF_X
          (by have := interior_subset ht
              linarith [hY₀_pos, h1s₀_pos, Set.mem_Ici.mp this] :
            t + Y₀ ≠ 0)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Ici] at ht; have ht_gt : 1 / (1 - s₀) < t := ht
          have hsum₀ : 1 / (1 - s₀) + 1 / (1 + s₀) = 2 / (1 - s₀ ^ 2) := by
            have hne : 1 - s₀ ^ 2 ≠ 0 := by nlinarith
            have h1s₀' : 1 - s₀ ≠ 0 := h1s₀.ne'
            have h1ps₀' : 1 + s₀ ≠ 0 := h1ps₀.ne'
            field_simp; ring
          have hlt := one_lt_exp_cosh_sub_mul_sinh_of_caseD hs₀
            (by linarith : 2 / (1 - s₀ ^ 2) ≤ t + Y₀)
          rw [(hasDerivAt_dihedralThreeLargeF_X (by linarith [hY₀_pos, h1s₀_pos])).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
            (div_nonneg (Real.sinh_pos_iff.mpr hY₀_pos).le (Real.exp_pos _).le) (by linarith))
            (sq_nonneg _)
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hX₀_ge) hX₀_ge
  have h1 := hanti_X s X Y hs hY hX
  have h2 := hanti_X (-s) Y (1 / (1 - s)) (by rwa [abs_neg])
    (by rw [show 1 + -s = 1 - s by ring, mul_one_div_cancel h1s.ne']) (by linarith)
  rw [dihedralThreeLargeF_swap, dihedralThreeLargeF_swap, show 1 - -s = 1 + s by ring] at h2
  exact h1.trans h2

/-- Exact evaluation at the corner $(1 / (1 - s), 1 / (1 + s))$:
$F_s(1 / (1 - s), 1 / (1 + s)) =
e^{-1} \left(1 + \frac{2 \sinh(1/(1 - s)) \sinh(1/(1 + s))}{\sinh(1/(1 - s) + 1/(1 + s))}\right)$.
-/
theorem dihedralThreeLargeF_corner_eq {s : ℝ} (hs : |s| < 1) :
    dihedralThreeLargeF s (1 / (1 - s)) (1 / (1 + s)) =
      Real.exp (-1) * (1 + 2 * Real.sinh (1 / (1 - s)) * Real.sinh (1 / (1 + s)) /
        Real.sinh (1 / (1 - s) + 1 / (1 + s))) := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have h1s : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  set a : ℝ := 1 / (1 - s); set b : ℝ := 1 / (1 + s)
  have hsa : s * a = a - 1 := by dsimp only [a]; field_simp; ring
  have hsb : -s * b = b - 1 := by
    dsimp only [b]; have h1ps' : 1 + s ≠ 0 := h1ps.ne'; field_simp; ring
  have hsinh_ab : Real.sinh (a + b) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (add_pos (div_pos one_pos h1s) (div_pos one_pos h1ps))).ne'
  rw [dihedralThreeLargeF_def, hsa, hsb, Real.exp_sub, Real.exp_sub, Real.exp_neg,
    show Real.exp a / Real.exp 1 * Real.sinh b + Real.exp b / Real.exp 1 * Real.sinh a =
      (Real.exp 1)⁻¹ * (Real.exp a * Real.sinh b + Real.exp b * Real.sinh a) by ring,
    show Real.exp a * Real.sinh b + Real.exp b * Real.sinh a =
      Real.sinh (a + b) + 2 * Real.sinh a * Real.sinh b by
      rw [Real.sinh_add, ← Real.cosh_add_sinh a, ← Real.cosh_add_sinh b]; ring,
    mul_div_assoc]
  congr 1; field_simp

/-- Corner equality witness at $s = 0$: $F_0(1, 1) = (\cosh 1)^{-1}$. -/
theorem dihedralThreeLargeF_zero_one_one :
    dihedralThreeLargeF 0 1 1 = (Real.cosh 1)⁻¹ := by
  have h := dihedralThreeLargeF_corner_eq (s := 0) (by norm_num)
  rw [sub_zero, add_zero, div_one, show (1 : ℝ) + 1 = 2 * 1 by norm_num, Real.sinh_two_mul] at h
  have hs1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  have hc1 : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [h, show 1 + 2 * Real.sinh 1 * Real.sinh 1 / (2 * Real.sinh 1 * Real.cosh 1) =
      (Real.cosh 1 + Real.sinh 1) / Real.cosh 1 by field_simp,
    Real.cosh_add_sinh 1, Real.exp_neg]
  field_simp

/-- Strict corner inequality $F_s(1 / (1 - s), 1 / (1 + s)) < (\cosh 1)^{-1}$ for
$0 < |s| < 1$. -/
theorem dihedralThreeLargeF_corner_lt {s : ℝ} (hs : |s| < 1) (hs0 : s ≠ 0) :
    dihedralThreeLargeF s (1 / (1 - s)) (1 / (1 + s)) < (Real.cosh 1)⁻¹ := by
  let φ : ℝ → ℝ := fun u ↦ Real.cosh (1 / (1 + u)) / Real.sinh (1 / (1 + u)) +
    Real.cosh (1 / (1 - u)) / Real.sinh (1 / (1 - u))
  have hφ_even : ∀ u, φ (-u) = φ u := fun u ↦ by
    dsimp only [φ]; rw [show 1 + -u = 1 - u by ring, sub_neg_eq_add, add_comm]
  have hφ_strict : StrictMonoOn φ (Set.Ico 0 1) := by
    have hd_cot : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ Real.cosh x / Real.sinh x)
        (-(1 / Real.sinh t ^ 2)) t := fun t (ht : 0 < t) ↦ by
      have hs_ne : Real.sinh t ≠ 0 := (Real.sinh_pos_iff.mpr ht).ne'
      refine ((Real.hasDerivAt_cosh t).div (Real.hasDerivAt_sinh t) hs_ne).congr_deriv ?_
      have hid := Real.cosh_sq_sub_sinh_sq t
      have hs2 : Real.sinh t ^ 2 ≠ 0 := (sq_pos_of_pos (Real.sinh_pos_iff.mpr ht)).ne'
      field_simp; linear_combination -hid
    have hd_φ : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt φ
        (1 / ((1 + u) ^ 2 * Real.sinh (1 / (1 + u)) ^ 2) -
          1 / ((1 - u) ^ 2 * Real.sinh (1 / (1 - u)) ^ 2)) u := fun u ⟨hu0, hu1⟩ ↦ by
      have h1pu : 0 < 1 + u := by linarith
      have h1mu : 0 < 1 - u := by linarith
      have hd_inv1 : HasDerivAt (fun x : ℝ ↦ 1 / (1 + x)) (-(1 / (1 + u) ^ 2)) u :=
        (((hasDerivAt_const u (1 : ℝ)).fun_add
            (hasDerivAt_id' u)).inv h1pu.ne').congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ one_div (1 + x))
          |>.congr_deriv (by have := h1pu.ne'; field_simp; ring)
      have hd_inv2 : HasDerivAt (fun x : ℝ ↦ 1 / (1 - x)) (1 / (1 - u) ^ 2) u :=
        (((hasDerivAt_const u (1 : ℝ)).fun_sub
            (hasDerivAt_id' u)).inv h1mu.ne').congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ one_div (1 - x))
          |>.congr_deriv (by have := h1mu.ne'; field_simp; ring)
      refine (((hd_cot (1 / (1 + u)) (div_pos one_pos h1pu)).comp u hd_inv1).fun_add
        ((hd_cot (1 / (1 - u)) (div_pos one_pos h1mu)).comp u hd_inv2)).congr_deriv ?_
      have hs1_ne : Real.sinh (1 / (1 + u)) ≠ 0 :=
        (Real.sinh_pos_iff.mpr (div_pos one_pos h1pu)).ne'
      have hs2_ne : Real.sinh (1 / (1 - u)) ≠ 0 :=
        (Real.sinh_pos_iff.mpr (div_pos one_pos h1mu)).ne'
      have h1pu_ne : 1 + u ≠ 0 := h1pu.ne'
      have h1mu_ne : 1 - u ≠ 0 := h1mu.ne'
      field_simp; ring
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun u hu ↦ (hd_φ u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
    rw [interior_Ico] at hu; obtain ⟨hu0, hu1⟩ := hu
    have h1pu : 0 < 1 + u := by linarith
    have h1mu : 0 < 1 - u := by linarith
    have hsm := strictMonoOn_sinh_div_self (div_pos one_pos h1pu) (div_pos one_pos h1mu)
      (one_div_lt_one_div_of_lt h1mu (by linarith))
    have hL : Real.sinh (1 / (1 + u)) / (1 / (1 + u)) = (1 + u) * Real.sinh (1 / (1 + u)) := by
      have hne : 1 + u ≠ 0 := h1pu.ne'; field_simp
    have hR : Real.sinh (1 / (1 - u)) / (1 / (1 - u)) = (1 - u) * Real.sinh (1 / (1 - u)) := by
      have hne : 1 - u ≠ 0 := h1mu.ne'; field_simp
    dsimp only at hsm
    have hsq : (1 + u) * Real.sinh (1 / (1 + u)) < (1 - u) * Real.sinh (1 / (1 - u)) := by
      linarith
    have hposL : 0 < (1 + u) * Real.sinh (1 / (1 + u)) :=
      mul_pos h1pu (Real.sinh_pos_iff.mpr (div_pos one_pos h1pu))
    have hsq2 : (1 + u) ^ 2 * Real.sinh (1 / (1 + u)) ^ 2 <
        (1 - u) ^ 2 * Real.sinh (1 / (1 - u)) ^ 2 := by nlinarith
    rw [(hd_φ u ⟨hu0.le, hu1⟩).deriv]
    linarith [one_div_lt_one_div_of_lt (mul_pos (sq_pos_of_pos h1pu)
      (sq_pos_of_pos (Real.sinh_pos_iff.mpr (div_pos one_pos h1pu)))) hsq2]
  have hcoth : 2 * (Real.cosh 1 / Real.sinh 1) < φ s := by
    have h0 : φ 0 = 2 * (Real.cosh 1 / Real.sinh 1) := by dsimp only [φ]; norm_num; ring
    rw [← h0]; rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
    · rw [← hφ_even s]; exact hφ_strict ⟨le_rfl, zero_lt_one⟩
        ⟨by linarith, by linarith [(abs_lt.mp hs).1]⟩ (neg_pos.mpr hs_neg)
    · exact hφ_strict ⟨le_rfl, zero_lt_one⟩ ⟨hs_pos.le, (abs_lt.mp hs).2⟩ hs_pos
  obtain ⟨hs_lo, hs_hi⟩ := abs_lt.mp hs
  have h1s : 0 < 1 - s := by linarith
  have h1ps : 0 < 1 + s := by linarith
  set a : ℝ := 1 / (1 - s); set b : ℝ := 1 / (1 + s)
  have ha : 0 < a := div_pos one_pos h1s
  have hb : 0 < b := div_pos one_pos h1ps
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hs1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hφ_eq : φ s = Real.sinh (a + b) / (Real.sinh a * Real.sinh b) := by
    dsimp only [φ, a, b]; rw [Real.sinh_add]; field_simp
  rw [hφ_eq] at hcoth
  have hrecip : Real.sinh a * Real.sinh b / Real.sinh (a + b) <
      Real.sinh 1 / (2 * Real.cosh 1) := by
    rw [div_lt_div_iff₀ (Real.sinh_pos_iff.mpr (add_pos ha hb))
      (mul_pos two_pos (Real.cosh_pos 1))]
    have hmul := mul_lt_mul_of_pos_right hcoth (mul_pos (mul_pos hsa hsb) hs1)
    have hL : 2 * (Real.cosh 1 / Real.sinh 1) * (Real.sinh a * Real.sinh b * Real.sinh 1) =
        2 * Real.cosh 1 * (Real.sinh a * Real.sinh b) := by field_simp
    have hR : Real.sinh (a + b) / (Real.sinh a * Real.sinh b) *
        (Real.sinh a * Real.sinh b * Real.sinh 1) = Real.sinh (a + b) * Real.sinh 1 := by
      field_simp
    linarith
  rw [dihedralThreeLargeF_corner_eq hs]
  have hmul : Real.exp (-1) * (1 + 2 * Real.sinh a * Real.sinh b / Real.sinh (a + b)) <
      Real.exp (-1) * (1 + 2 * (Real.sinh 1 / (2 * Real.cosh 1))) := by
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos (-1))
    rw [add_lt_add_iff_left, mul_assoc 2, mul_div_assoc]
    exact mul_lt_mul_of_pos_left hrecip two_pos
  refine hmul.trans_eq ?_
  have hc1 : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [show 1 + 2 * (Real.sinh 1 / (2 * Real.cosh 1)) =
      (Real.cosh 1 + Real.sinh 1) / Real.cosh 1 by field_simp, Real.cosh_add_sinh 1, Real.exp_neg]
  field_simp

/-- Sharp corner bound on Case (D): for $|s| < 1$,
$F_s(1 / (1 - s), 1 / (1 + s)) \le (\cosh 1)^{-1}$. -/
theorem dihedralThreeLargeF_corner_le {s : ℝ} (hs : |s| < 1) :
    dihedralThreeLargeF s (1 / (1 - s)) (1 / (1 + s)) ≤ (Real.cosh 1)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simpa using dihedralThreeLargeF_zero_one_one.le
  · exact (dihedralThreeLargeF_corner_lt hs hs0).le

/-- Uniform two-sided bounds on $G$ in Case (D): for all $(s, X, Y) \in \mathrm{Case\ (D)}$,
$1 - (\cosh 1)^{-1} \le G(s, X, Y) < 1$. -/
theorem dihedralThreeG_bounds_caseD {s X Y : ℝ} (hp : (s, X, Y) ∈ dihedralThreeLargeCaseD) :
    1 - (Real.cosh 1)⁻¹ ≤ dihedralThreeG s X Y ∧ dihedralThreeG s X Y < 1 := by
  rw [mem_dihedralThreeLargeCaseD_iff, mem_dihedralThreeLargeRegion_iff] at hp
  obtain ⟨⟨hs, hX, hY, _⟩, h1X, h1Y⟩ := hp
  have hF_le := (dihedralThreeLargeF_le_corner hs h1X h1Y).trans (dihedralThreeLargeF_corner_le hs)
  have hF_pos : 0 < dihedralThreeLargeF s X Y := by
    rw [dihedralThreeLargeF_def]
    exact div_pos (add_pos (mul_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr hY))
      (mul_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr hX)))
      (Real.sinh_pos_iff.mpr (add_pos hX hY))
  rw [dihedralThreeG_eq_one_sub_F]; exact ⟨by linarith, by linarith⟩

/-- Case (D) comparability: $G(s, X, Y) \simeq 1$ on `dihedralThreeLargeCaseD`. -/
theorem isUniformlyComparableOn_dihedralThreeG_caseD :
    IsUniformlyComparableOn dihedralThreeLargeCaseD
      (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2) (fun _ ↦ 1) := by
  rw [isUniformlyComparableOn_iff_exists_pos]
  have hc1 : 1 < Real.cosh 1 := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_lt_exp one_ne_zero, Real.add_one_lt_exp (neg_ne_zero.mpr one_ne_zero)]
  refine ⟨1 - (Real.cosh 1)⁻¹, 1, sub_pos.mpr ((inv_lt_one_iff₀).mpr (Or.inr hc1)),
    zero_lt_one, fun p hp ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := dihedralThreeG_bounds_caseD (s := p.1) (X := p.2.1) (Y := p.2.2) hp
  exact ⟨zero_lt_one, by linarith, by linarith⟩

/-- Global uniform comparability on the full truncated layer $\mathcal{L}_{\mathrm{tr}}$:
$G(s, X, Y) \simeq \frac{(1 - s) X}{(1 - s) X + 1} \frac{(1 + s) Y}{(1 + s) Y + 1}$ on
`dihedralThreeTruncLayer`. -/
theorem isUniformlyComparableOn_dihedralThreeG :
    IsUniformlyComparableOn dihedralThreeTruncLayer (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2)
      (fun p ↦ ((1 - p.1) * p.2.1 / ((1 - p.1) * p.2.1 + 1)) *
        ((1 + p.1) * p.2.2 / ((1 + p.1) * p.2.2 + 1))) := by
  have hrat_lt : ∀ {S : Set (ℝ × ℝ × ℝ)} {g : ℝ × ℝ × ℝ → ℝ},
      (∀ p ∈ S, 0 < g p ∧ g p < 2) → IsUniformlyComparableOn S g (fun p ↦ g p / (g p + 1)) := by
    intro S g h; rw [isUniformlyComparableOn_iff_exists_pos]
    refine ⟨1, 3, zero_lt_one, by norm_num, fun p hp ↦ ?_⟩
    obtain ⟨h0, h2⟩ := h p hp; have hd : 0 < g p + 1 := by linarith
    exact ⟨div_pos h0 hd, by rw [one_mul, div_le_iff₀ hd]; nlinarith,
      by rw [mul_div_assoc', le_div_iff₀ hd]; nlinarith⟩
  have hrat_ge : ∀ {S : Set (ℝ × ℝ × ℝ)} {g : ℝ × ℝ × ℝ → ℝ},
      (∀ p ∈ S, 1 ≤ g p) → IsUniformlyComparableOn S (fun _ ↦ 1) (fun p ↦ g p / (g p + 1)) := by
    intro S g h; rw [isUniformlyComparableOn_iff_exists_pos]
    refine ⟨1, 2, zero_lt_one, by norm_num, fun p hp ↦ ?_⟩
    have hg := h p hp
    exact ⟨div_pos (by linarith) (by linarith), by rw [one_mul, div_le_one (by linarith)]; linarith,
      by rw [mul_div_assoc', le_div_iff₀ (by linarith)]; linarith⟩
  have hA : IsUniformlyComparableOn dihedralThreeLargeCaseA
      (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2)
      (fun p ↦ ((1 - p.1) * p.2.1 / ((1 - p.1) * p.2.1 + 1)) *
        ((1 + p.1) * p.2.2 / ((1 + p.1) * p.2.2 + 1))) :=
    isUniformlyComparableOn_dihedralThreeG_caseA.trans
      ((IsUniformlyComparableOn.congr (fun p _ ↦ by ring) (fun _ _ ↦ rfl)).mp
        ((hrat_lt fun p hp ↦ by
          rw [mem_dihedralThreeLargeCaseA_iff, mem_dihedralThreeLargeRegion_iff] at hp
          exact ⟨mul_pos (by linarith [(abs_lt.mp hp.1.1).2]) hp.1.2.1, by linarith⟩).mul
         (hrat_lt fun p hp ↦ by
          rw [mem_dihedralThreeLargeCaseA_iff, mem_dihedralThreeLargeRegion_iff] at hp
          exact ⟨mul_pos (by linarith [(abs_lt.mp hp.1.1).1]) hp.1.2.2.1, by linarith⟩)))
  have hB : IsUniformlyComparableOn dihedralThreeLargeCaseB
      (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2)
      (fun p ↦ ((1 - p.1) * p.2.1 / ((1 - p.1) * p.2.1 + 1)) *
        ((1 + p.1) * p.2.2 / ((1 + p.1) * p.2.2 + 1))) :=
    isUniformlyComparableOn_dihedralThreeG_caseB.trans
      ((IsUniformlyComparableOn.congr (fun _ _ ↦ mul_one _) (fun _ _ ↦ rfl)).mp
        ((hrat_lt fun p hp ↦ by
          rw [mem_dihedralThreeLargeCaseB_iff, mem_dihedralThreeLargeRegion_iff] at hp
          exact ⟨mul_pos (by linarith [(abs_lt.mp hp.1.1).2]) hp.1.2.1, by linarith⟩).mul
         (hrat_ge (S := dihedralThreeLargeCaseB) fun _ hp ↦ hp.2.2)))
  have hC : IsUniformlyComparableOn dihedralThreeLargeCaseC
      (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2)
      (fun p ↦ ((1 - p.1) * p.2.1 / ((1 - p.1) * p.2.1 + 1)) *
        ((1 + p.1) * p.2.2 / ((1 + p.1) * p.2.2 + 1))) :=
    isUniformlyComparableOn_dihedralThreeG_caseC.trans
      ((IsUniformlyComparableOn.congr (fun _ _ ↦ one_mul _) (fun _ _ ↦ rfl)).mp
        ((hrat_ge (S := dihedralThreeLargeCaseC) fun _ hp ↦ hp.2.1).mul
         (hrat_lt fun p hp ↦ by
          rw [mem_dihedralThreeLargeCaseC_iff, mem_dihedralThreeLargeRegion_iff] at hp
          exact ⟨mul_pos (by linarith [(abs_lt.mp hp.1.1).1]) hp.1.2.2.1, by linarith⟩)))
  have hD : IsUniformlyComparableOn dihedralThreeLargeCaseD
      (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2)
      (fun p ↦ ((1 - p.1) * p.2.1 / ((1 - p.1) * p.2.1 + 1)) *
        ((1 + p.1) * p.2.2 / ((1 + p.1) * p.2.2 + 1))) :=
    isUniformlyComparableOn_dihedralThreeG_caseD.trans
      ((IsUniformlyComparableOn.congr (fun _ _ ↦ one_mul _) (fun _ _ ↦ rfl)).mp
        ((hrat_ge (S := dihedralThreeLargeCaseD) fun _ hp ↦ hp.2.1).mul
         (hrat_ge (S := dihedralThreeLargeCaseD) fun _ hp ↦ hp.2.2)))
  have hLarge : IsUniformlyComparableOn dihedralThreeLargeRegion
      (fun p ↦ dihedralThreeG p.1 p.2.1 p.2.2)
      (fun p ↦ ((1 - p.1) * p.2.1 / ((1 - p.1) * p.2.1 + 1)) *
        ((1 + p.1) * p.2.2 / ((1 + p.1) * p.2.2 + 1))) := by
    rw [← dihedralThreeLargeCases_union, IsUniformlyComparableOn.union_iff,
      IsUniformlyComparableOn.union_iff, IsUniformlyComparableOn.union_iff]
    exact ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩
  rw [← dihedralThreeSmall_union_large, IsUniformlyComparableOn.union_iff]
  exact ⟨isUniformlyComparableOn_dihedralThreeG_small, hLarge⟩

end CaseDAndGlobal

end Papers.arxiv_2401_03957
