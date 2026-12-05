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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Reduced Ratio $G(s, X, Y)$, Lemma 4.3, and Claim 1 on $I_2(4)$

Defines `dihedralFourG` and `dihedralFourLayer` from Section 4.3 (`\label{sec:es}`) of
`main.tex` (`arXiv:2401.03957v1`), proves Lemma 4.3
(`\label{lem:bas}` via `strictAntiOn_sinh_mul_div_sinh`), positivity, monotonicity, boundary
limits (including the L639 erratum), and **Claim 1 (`\eqref{cl3}`)** via `\eqref{duo}` and
`\eqref{duo2}` (including M-test continuity of `dihedralFourP` and L721 erratum $P_1 = 8/3 \ne 16$).

## Main declarations

* `Papers.«arxiv-2401.03957».dihedralFourG`, `Papers.«arxiv-2401.03957».dihedralFourLayer`,
  `Papers.«arxiv-2401.03957».strictMonoOn_sinh_div_sinh_mul`, `dihedralFourG_pos`,
  `strictMonoOn_dihedralFourG_X`, `strictAntiOn_dihedralFourG_Y`, boundary limits,
  `not_tendsto_dihedralFourG_s_zero_right_zero`.
* `Papers.«arxiv-2401.03957».dihedralFourSmallRegion`, `dihedralFourS`, `dihedralFourP`,
  `continuous_dihedralFourP`, `dihedralFourPm_one`, `isUniformlyComparableOn_dihedralFourG_claim1`.
-/

public section

namespace Papers.arxiv_2401_03957

open WeylChamber

/-! ### Core ratio $G(s, X, Y)$, Lemma 4.3, monotonicity, and boundary limits -/

section CoreAndLimits

/-- Reduced $I_2(4)$ kernel ratio
$G(s, X, Y) = 1 - \frac{\sinh(s X) \sinh Y}{\sinh X \sinh(s Y)}$ (`main.tex:583`). -/
noncomputable def dihedralFourG (s X Y : ℝ) : ℝ :=
  1 - (Real.sinh (s * X) * Real.sinh Y) / (Real.sinh X * Real.sinh (s * Y))

theorem dihedralFourG_def (s X Y : ℝ) : dihedralFourG s X Y =
    1 - (Real.sinh (s * X) * Real.sinh Y) / (Real.sinh X * Real.sinh (s * Y)) := by rfl

theorem dihedralFourG_eq_div {s X Y : ℝ} (hX : X ≠ 0) (hsY : s * Y ≠ 0) :
    dihedralFourG s X Y =
      (Real.sinh X * Real.sinh (s * Y) - Real.sinh (s * X) * Real.sinh Y) /
        (Real.sinh X * Real.sinh (s * Y)) := by
  rw [dihedralFourG_def, one_sub_div (mul_ne_zero (mt Real.sinh_eq_zero.mp hX)
    (mt Real.sinh_eq_zero.mp hsY))]

theorem dihedralFourG_lt_one {s X Y : ℝ} (hs0 : 0 < s) (hX : 0 < X) (hY : 0 < Y) :
    dihedralFourG s X Y < 1 := by
  rw [dihedralFourG_def]
  have hpos : 0 < (Real.sinh (s * X) * Real.sinh Y) / (Real.sinh X * Real.sinh (s * Y)) :=
    div_pos (mul_pos (Real.sinh_pos_iff.mpr (mul_pos hs0 hX)) (Real.sinh_pos_iff.mpr hY))
      (mul_pos (Real.sinh_pos_iff.mpr hX) (Real.sinh_pos_iff.mpr (mul_pos hs0 hY)))
  linarith

theorem dihedralFourG_self {s Y : ℝ} (hs : s ≠ 0) (hY : Y ≠ 0) :
    dihedralFourG s Y Y = 0 := by
  rw [dihedralFourG_def, mul_comm (Real.sinh (s * Y)) (Real.sinh Y),
    div_self (mul_ne_zero (mt Real.sinh_eq_zero.mp hY)
      (mt Real.sinh_eq_zero.mp (mul_ne_zero hs hY))), sub_self]

/-- Parameter domain $\{(s, X, Y) \in \mathbb{R}^3 \mid 0 < s < 1,\ 0 < Y < X\}$. -/
def dihedralFourLayer : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1}

theorem dihedralFourLayer_def : dihedralFourLayer =
    {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1} := by rfl

@[simp, grind =] theorem mem_dihedralFourLayer_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralFourLayer ↔ 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1 := by
  rw [dihedralFourLayer_def]; exact Iff.rfl

theorem mem_dihedralFourLayer_witness :
    ((1 : ℝ) / 2, (2 : ℝ), (1 : ℝ)) ∈ dihedralFourLayer ∧
      ((1 : ℝ) / 2, (1 : ℝ), (2 : ℝ)) ∉ dihedralFourLayer := by simp; norm_num

/-- Dual monotonicity (`main.tex:645`, via Lemma 4.3 `\label{lem:bas}`): $u \mapsto \frac{\sinh u}
{\sinh(s u)}$ is strictly increasing on $(0, \infty)$ for $s \in (0, 1)$. -/
theorem strictMonoOn_sinh_div_sinh_mul {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun u : ℝ ↦ Real.sinh u / Real.sinh (s * u)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hlt := strictAntiOn_sinh_mul_div_sinh hs ha hb hab; dsimp only at hlt
  have hpb : 0 < Real.sinh (s * b) / Real.sinh b :=
    div_pos (Real.sinh_pos_iff.mpr (mul_pos hs.1 (Set.mem_Ioi.mp hb)))
      (Real.sinh_pos_iff.mpr (Set.mem_Ioi.mp hb))
  simpa only [inv_div] using inv_strictAnti₀ hpb hlt

/-- Positivity (`main.tex:630`, from Lemma 4.3 `\label{lem:bas}`): $0 < G(s, X, Y)$ on
`dihedralFourLayer`. -/
theorem dihedralFourG_pos {s X Y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hY : 0 < Y) (hYX : Y < X) :
    0 < dihedralFourG s X Y := by
  have hlt := strictAntiOn_sinh_mul_div_sinh ⟨hs0, hs1⟩ (Set.mem_Ioi.mpr hY)
    (Set.mem_Ioi.mpr (hY.trans hYX)) hYX; dsimp only at hlt
  have hr : 0 < Real.sinh Y / Real.sinh (s * Y) :=
    div_pos (Real.sinh_pos_iff.mpr hY) (Real.sinh_pos_iff.mpr (mul_pos hs0 hY))
  have hm := mul_lt_mul_of_pos_right hlt hr
  have h1 : Real.sinh (s * Y) / Real.sinh Y * (Real.sinh Y / Real.sinh (s * Y)) = 1 := by
    have ha : Real.sinh Y ≠ 0 := (Real.sinh_pos_iff.mpr hY).ne'
    have hb : Real.sinh (s * Y) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hs0 hY)).ne'
    field_simp
  rw [dihedralFourG_def, ← div_mul_div_comm]; linarith

/-- Monotonicity in $X$ (`main.tex:642–643`): strictly increasing on $(0, \infty)$ (hence on
$(Y, \infty)$). -/
theorem strictMonoOn_dihedralFourG_X {s Y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hY : 0 < Y) :
    StrictMonoOn (fun X : ℝ ↦ dihedralFourG s X Y) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hm := mul_lt_mul_of_pos_right (strictAntiOn_sinh_mul_div_sinh ⟨hs0, hs1⟩ ha hb hab)
    (div_pos (Real.sinh_pos_iff.mpr hY) (Real.sinh_pos_iff.mpr (mul_pos hs0 hY)))
  simp only [dihedralFourG_def, ← div_mul_div_comm]; dsimp only at hm; linarith

/-- Monotonicity in $Y$ (`main.tex:643–644`): strictly decreasing on $(0, \infty)$ (hence on
$(0, X)$). -/
theorem strictAntiOn_dihedralFourG_Y {s X : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hX : 0 < X) :
    StrictAntiOn (fun Y : ℝ ↦ dihedralFourG s X Y) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hm := mul_lt_mul_of_pos_left (strictMonoOn_sinh_div_sinh_mul ⟨hs0, hs1⟩ ha hb hab)
    (div_pos (Real.sinh_pos_iff.mpr (mul_pos hs0 hX)) (Real.sinh_pos_iff.mpr hX))
  simp only [dihedralFourG_def, ← div_mul_div_comm]; dsimp only at hm; linarith

/-- Boundary limit $G(s, Y^+, Y) = 0$ (`main.tex:635`). -/
theorem tendsto_dihedralFourG_X_right {s Y : ℝ} (hs : 0 < s) (hY : 0 < Y) :
    Filter.Tendsto (fun X ↦ dihedralFourG s X Y) (nhdsWithin Y (Set.Ioi Y)) (nhds 0) := by
  have hc : ContinuousAt (fun X ↦ dihedralFourG s X Y) Y := by
    simp only [dihedralFourG_def]
    exact continuousAt_const.sub (((Real.continuous_sinh.continuousAt.comp
      (continuousAt_const.mul continuousAt_id)).mul continuousAt_const).div
      (Real.continuous_sinh.continuousAt.mul continuousAt_const)
      (mul_pos (Real.sinh_pos_iff.mpr hY) (Real.sinh_pos_iff.mpr (mul_pos hs hY))).ne')
  rw [← dihedralFourG_self hs.ne' hY.ne']
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Boundary limit $G(s, X, X^-) = 0$ (`main.tex:635`). -/
theorem tendsto_dihedralFourG_Y_left {s X : ℝ} (hs : 0 < s) (hX : 0 < X) :
    Filter.Tendsto (fun Y ↦ dihedralFourG s X Y) (nhdsWithin X (Set.Iio X)) (nhds 0) := by
  have hc : ContinuousAt (fun Y ↦ dihedralFourG s X Y) X := by
    simp only [dihedralFourG_def]
    exact continuousAt_const.sub ((continuousAt_const.mul Real.continuous_sinh.continuousAt).div
      (continuousAt_const.mul (Real.continuous_sinh.continuousAt.comp
        (continuousAt_const.mul continuousAt_id)))
      (mul_pos (Real.sinh_pos_iff.mpr hX) (Real.sinh_pos_iff.mpr (mul_pos hs hX))).ne')
  rw [← dihedralFourG_self hs.ne' hX.ne']
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Asymptotic limit $G(s, \infty, Y) = 1$ (`main.tex:643`). -/
theorem tendsto_dihedralFourG_X_atTop {s Y : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hY : 0 < Y) :
    Filter.Tendsto (fun X ↦ dihedralFourG s X Y) Filter.atTop (nhds 1) := by
  have hexp_lim : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun X : ℝ ↦ Real.exp (-c * X)) Filter.atTop (nhds 0) := fun c hc ↦
    (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id))).congr fun _ ↦ by
        dsimp; congr 1; ring
  have hev : (fun X : ℝ ↦ Real.exp (-(1 - s) * X) *
      ((1 - Real.exp (-(2 * s * X))) / (1 - Real.exp (-(2 * X))))) =ᶠ[Filter.atTop]
      (fun X ↦ Real.sinh (s * X) / Real.sinh X) := by
    filter_upwards [Filter.eventually_gt_atTop Y] with X hX
    have hX0 : 0 < X := hY.trans hX
    have h12 : 1 - Real.exp (-(2 * X)) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
    have h2 : ∀ a : ℝ, Real.exp (-(2 * a)) = Real.exp (-a) / Real.exp a := fun a ↦ by
      rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add]; congr 1; ring
    have hc : Real.exp (-(1 - s) * X) = Real.exp (s * X) / Real.exp X := by
      rw [eq_div_iff (Real.exp_pos _).ne', ← Real.exp_add]; congr 1; ring
    rw [Real.sinh_eq, Real.sinh_eq, show -(2 * s * X) = -(2 * (s * X)) by ring, h2, h2, hc]
    field_simp
  have h1 : Filter.Tendsto (fun X : ℝ ↦ 1 - Real.exp (-(2 * s * X))) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((hexp_lim (2 * s) (by positivity)).congr fun _ ↦ by congr 2; ring)
  have h2 : Filter.Tendsto (fun X : ℝ ↦ 1 - Real.exp (-(2 * X))) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hexp_lim 2 two_pos)
  have hratio : Filter.Tendsto (fun X ↦ Real.sinh (s * X) / Real.sinh X) Filter.atTop (nhds 0) := by
    simpa using ((hexp_lim (1 - s) (sub_pos.mpr hs1)).mul (h1.div h2 one_ne_zero)).congr' hev
  exact (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hratio.mul tendsto_const_nhds) :
    Filter.Tendsto (fun X ↦ 1 - (Real.sinh (s * X) / Real.sinh X) *
      (Real.sinh Y / Real.sinh (s * Y))) Filter.atTop (nhds 1)).congr fun X ↦ by
        simp only [dihedralFourG_def]; ring

/-- Boundary limit $G(1^-, X, Y) = 0$ (`main.tex:639`). -/
theorem tendsto_dihedralFourG_one_left {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Filter.Tendsto (fun s ↦ dihedralFourG s X Y) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hc : ContinuousAt (fun s ↦ dihedralFourG s X Y) 1 := by
    simp only [dihedralFourG_def]
    exact continuousAt_const.sub (((Real.continuous_sinh.continuousAt.comp
      (continuousAt_id.mul continuousAt_const)).mul continuousAt_const).div
      (continuousAt_const.mul (Real.continuous_sinh.continuousAt.comp
        (continuousAt_id.mul continuousAt_const)))
      (mul_pos (Real.sinh_pos_iff.mpr hX) (Real.sinh_pos_iff.mpr (by linarith))).ne')
  have h1 : dihedralFourG 1 X Y = 0 := by
    have ha : Real.sinh X ≠ 0 := (Real.sinh_pos_iff.mpr hX).ne'
    have hb : Real.sinh Y ≠ 0 := (Real.sinh_pos_iff.mpr hY).ne'
    rw [dihedralFourG_def, one_mul, one_mul]; field_simp; ring
  exact h1 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_sinh_mul_div_zero {c : ℝ} (hc : c ≠ 0) :
    Filter.Tendsto (fun u : ℝ ↦ Real.sinh (c * u) / (c * u))
      (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 1) := by
  have hsinc : Filter.Tendsto (fun u : ℝ ↦ Real.sinh u / u)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have hd : Filter.Tendsto (slope Real.sinh 0) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      simpa [Real.cosh_zero] using (Real.hasDerivAt_sinh 0).tendsto_slope
    exact hd.congr fun u ↦ by simp [slope_def_field]
  have h0 : Filter.Tendsto (fun u : ℝ ↦ c * u) (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
    have hmul : ContinuousAt (fun u : ℝ ↦ c * u) 0 := continuousAt_const.mul continuousAt_id
    simpa using hmul.tendsto.mono_left nhdsWithin_le_nhds
  exact hsinc.comp <| tendsto_nhdsWithin_iff.mpr
    ⟨h0, eventually_nhdsWithin_of_forall fun _ hu ↦ Set.mem_compl_singleton_iff.mpr
      (mul_ne_zero hc (Set.mem_Ioi.mp hu).ne')⟩

/-- Boundary limit $G(s, X, 0^+) = 1 - \frac{\sinh(s X)}{s \sinh X}$ (`main.tex:644`). -/
theorem tendsto_dihedralFourG_Y_zero_right {s X : ℝ} (hs : 0 < s) (hX : 0 < X) :
    Filter.Tendsto (fun Y ↦ dihedralFourG s X Y) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 - Real.sinh (s * X) / (s * Real.sinh X))) := by
  have hev : (fun Y : ℝ ↦ 1 - (Real.sinh (s * X) / (s * Real.sinh X)) *
      ((Real.sinh (1 * Y) / (1 * Y)) / (Real.sinh (s * Y) / (s * Y)))) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] (fun Y ↦ dihedralFourG s X Y) := by
    refine eventually_nhdsWithin_of_forall fun Y hY ↦ ?_
    have hY0 : Y ≠ 0 := (Set.mem_Ioi.mp hY).ne'; have hs0 : s ≠ 0 := hs.ne'
    have hsX : Real.sinh X ≠ 0 := (Real.sinh_pos_iff.mpr hX).ne'
    have hsY : Real.sinh (s * Y) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hs (Set.mem_Ioi.mp hY))).ne'
    simp only [dihedralFourG_def]; field_simp
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := Real.sinh (s * X) / (s * Real.sinh X))).mul
      ((tendsto_sinh_mul_div_zero one_ne_zero).div (tendsto_sinh_mul_div_zero hs.ne') one_ne_zero))
  simpa only [div_one, mul_one] using hlim.congr' hev

/-- Repaired boundary limit at $s \to 0^+$ (`main.tex:639`):
$\lim_{s \to 0^+} G(s, X, Y) = 1 - \frac{X \sinh Y}{Y \sinh X}$. -/
theorem tendsto_dihedralFourG_s_zero_right {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Filter.Tendsto (fun s ↦ dihedralFourG s X Y) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (1 - (X * Real.sinh Y) / (Y * Real.sinh X))) := by
  have hev : (fun s : ℝ ↦ 1 - ((X * Real.sinh Y) / (Y * Real.sinh X)) *
      ((Real.sinh (X * s) / (X * s)) / (Real.sinh (Y * s) / (Y * s)))) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] (fun s ↦ dihedralFourG s X Y) := by
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    have hs0 : s ≠ 0 := (Set.mem_Ioi.mp hs).ne'; have hX0 : X ≠ 0 := hX.ne'
    have hY0 : Y ≠ 0 := hY.ne'; have hsX : Real.sinh X ≠ 0 := (Real.sinh_pos_iff.mpr hX).ne'
    have hsY : Real.sinh (s * Y) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos (Set.mem_Ioi.mp hs) hY)).ne'
    simp only [dihedralFourG_def, mul_comm s X, mul_comm s Y]; field_simp
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (X * Real.sinh Y) / (Y * Real.sinh X))).mul
      ((tendsto_sinh_mul_div_zero hX.ne').div (tendsto_sinh_mul_div_zero hY.ne') one_ne_zero))
  simpa only [div_one, mul_one] using hlim.congr' hev

theorem dihedralFourG_s_zero_limit_pos {X Y : ℝ} (hY : 0 < Y) (hYX : Y < X) :
    0 < 1 - (X * Real.sinh Y) / (Y * Real.sinh X) := by
  have hlt := strictMonoOn_sinh_div_self (Set.mem_Ioi.mpr hY)
    (Set.mem_Ioi.mpr (hY.trans hYX)) hYX; dsimp only at hlt
  rw [sub_pos, div_lt_one (mul_pos hY (Real.sinh_pos_iff.mpr (hY.trans hYX))),
    div_lt_div_iff₀ hY (hY.trans hYX)] at *; linarith

/-- Refutation of `main.tex:639` for all $0 < Y < X$: $G(s, X, Y) \not\to 0$ as $s \to 0^+$. -/
theorem not_tendsto_dihedralFourG_s_zero_right_zero {X Y : ℝ} (hY : 0 < Y) (hYX : Y < X) :
    ¬ Filter.Tendsto (fun s ↦ dihedralFourG s X Y) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro h0
  have heq := tendsto_nhds_unique (tendsto_dihedralFourG_s_zero_right (hY.trans hYX) hY) h0
  linarith [dihedralFourG_s_zero_limit_pos hY hYX]

/-- Explicit counterexample at $(X, Y) = (2, 1)$:
$\lim_{s \to 0^+} G(s, 2, 1) = 1 - (\cosh 1)^{-1} \ne 0$. -/
theorem dihedralFourG_s_zero_limit_two_one_ne :
    1 - (2 * Real.sinh 1) / (1 * Real.sinh 2) = 1 - (Real.cosh 1)⁻¹ ∧
      1 - (2 * Real.sinh 1) / (1 * Real.sinh 2) ≠ 0 := by
  have hs1 : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr zero_lt_one).ne'
  have hc1 : Real.cosh 1 ≠ 0 := (Real.cosh_pos 1).ne'
  exact ⟨by rw [show (2 : ℝ) = 2 * 1 by norm_num, Real.sinh_two_mul]; field_simp,
    (dihedralFourG_s_zero_limit_pos (X := 2) (Y := 1) zero_lt_one one_lt_two).ne'⟩

end CoreAndLimits

/-! ### Claim 1 (`\eqref{cl3}`): power series $S$, $P_m$, $P$, continuity, and Claim 1 bound -/

section Claim1

/-- Claim 1 parameter region `0 < s < 1`, `0 < Y < X ≤ 1`. -/
def dihedralFourSmallRegion : Set (ℝ × ℝ × ℝ) := {p ∈ dihedralFourLayer | p.2.1 ≤ 1}

theorem dihedralFourSmallRegion_def : dihedralFourSmallRegion =
    {p ∈ dihedralFourLayer | p.2.1 ≤ 1} := by rfl

@[simp, grind =] theorem mem_dihedralFourSmallRegion_iff {p : ℝ × ℝ × ℝ} :
    p ∈ dihedralFourSmallRegion ↔
      0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1 ∧ p.2.1 ≤ 1 := by
  rw [dihedralFourSmallRegion_def]; simp [and_assoc]

/-- Analytic sinc-hyperbolic quotient `sinh u / u` extended continuously by `1` at `0`. -/
noncomputable def dihedralFourSinhDiv (u : ℝ) : ℝ := if u = 0 then 1 else Real.sinh u / u

theorem dihedralFourSinhDiv_def (u : ℝ) :
    dihedralFourSinhDiv u = if u = 0 then 1 else Real.sinh u / u := by rfl

@[simp] theorem dihedralFourSinhDiv_zero : dihedralFourSinhDiv 0 = 1 := by
  simp [dihedralFourSinhDiv_def]

theorem dihedralFourSinhDiv_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    dihedralFourSinhDiv u = Real.sinh u / u := by
  rw [dihedralFourSinhDiv_def, ite_eq_right_iff]; exact fun h ↦ absurd h hu

private lemma mul_dihedralFourSinhDiv (u : ℝ) : u * dihedralFourSinhDiv u = Real.sinh u := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [dihedralFourSinhDiv_of_ne_zero hu, mul_div_cancel₀ _ hu]

/-- Reduced Claim 1 function $S(s, X, Y)$ (`\eqref{duo2}`, `main.tex:665`) on $\mathbb{R}^3$. -/
noncomputable def dihedralFourS (s X Y : ℝ) : ℝ :=
  dihedralFourSinhDiv ((1 + s) * (X + Y)) * dihedralFourSinhDiv ((1 - s) * (X - Y)) -
    dihedralFourSinhDiv ((1 - s) * (X + Y)) * dihedralFourSinhDiv ((1 + s) * (X - Y))

theorem dihedralFourS_def (s X Y : ℝ) : dihedralFourS s X Y =
    dihedralFourSinhDiv ((1 + s) * (X + Y)) * dihedralFourSinhDiv ((1 - s) * (X - Y)) -
      dihedralFourSinhDiv ((1 - s) * (X + Y)) *
        dihedralFourSinhDiv ((1 + s) * (X - Y)) := by rfl

theorem sinh_mul_sinh_sub_eq_mul_dihedralFourS (s X Y : ℝ) :
    Real.sinh (2 * X) * Real.sinh (s * (2 * Y)) -
        Real.sinh (s * (2 * X)) * Real.sinh (2 * Y) =
      (1 - s ^ 2) * (X ^ 2 - Y ^ 2) * dihedralFourS s X Y := by
  have h1 := Real.cosh_add (2 * X) (s * (2 * Y)); have h2 := Real.cosh_sub (2 * X) (s * (2 * Y))
  have h3 := Real.cosh_add (s * (2 * X)) (2 * Y); have h4 := Real.cosh_sub (s * (2 * X)) (2 * Y)
  have hc1a := Real.cosh_add ((1 + s) * (X + Y)) ((1 - s) * (X - Y))
  have hc1b := Real.cosh_sub ((1 + s) * (X + Y)) ((1 - s) * (X - Y))
  have hc2a := Real.cosh_add ((1 - s) * (X + Y)) ((1 + s) * (X - Y))
  have hc2b := Real.cosh_sub ((1 - s) * (X + Y)) ((1 + s) * (X - Y))
  rw [show (1 + s) * (X + Y) + (1 - s) * (X - Y) = 2 * X + s * (2 * Y) by ring] at hc1a
  rw [show (1 + s) * (X + Y) - (1 - s) * (X - Y) = s * (2 * X) + 2 * Y by ring] at hc1b
  rw [show (1 - s) * (X + Y) + (1 + s) * (X - Y) = 2 * X - s * (2 * Y) by ring] at hc2a
  rw [show (1 - s) * (X + Y) - (1 + s) * (X - Y) = -(s * (2 * X) - 2 * Y) by ring,
    Real.cosh_neg] at hc2b
  rw [show Real.sinh (2 * X) * Real.sinh (s * (2 * Y)) -
      Real.sinh (s * (2 * X)) * Real.sinh (2 * Y) =
      Real.sinh ((1 + s) * (X + Y)) * Real.sinh ((1 - s) * (X - Y)) -
        Real.sinh ((1 - s) * (X + Y)) * Real.sinh ((1 + s) * (X - Y)) by linarith,
    dihedralFourS_def, ← mul_dihedralFourSinhDiv ((1 + s) * (X + Y)),
    ← mul_dihedralFourSinhDiv ((1 - s) * (X - Y)),
    ← mul_dihedralFourSinhDiv ((1 - s) * (X + Y)),
    ← mul_dihedralFourSinhDiv ((1 + s) * (X - Y))]; ring

/-- Symmetric binomial difference `(X + Y)^(2j)(X - Y)^(2k) - (X + Y)^(2k)(X - Y)^(2j)`. -/
def dihedralFourPjk (j k : ℕ) (X Y : ℝ) : ℝ :=
  (X + Y) ^ (2 * j) * (X - Y) ^ (2 * k) - (X + Y) ^ (2 * k) * (X - Y) ^ (2 * j)

theorem dihedralFourPjk_def (j k : ℕ) (X Y : ℝ) : dihedralFourPjk j k X Y =
    (X + Y) ^ (2 * j) * (X - Y) ^ (2 * k) - (X + Y) ^ (2 * k) * (X - Y) ^ (2 * j) := by rfl

/-- Reduced polynomial factor $\widehat{P}_{j,k}(X, Y)$ after factoring out `X * Y`. -/
noncomputable def dihedralFourPHat (j k : ℕ) (X Y : ℝ) : ℝ :=
  if j < k then -((X ^ 2 - Y ^ 2) ^ (2 * j) * (2 * ∑ l ∈ Finset.range (k - j),
    ((2 * (k - j)).choose (2 * l + 1) : ℝ) * X ^ (2 * (k - j - 1 - l)) * Y ^ (2 * l)))
  else if k < j then (X ^ 2 - Y ^ 2) ^ (2 * k) * (2 * ∑ l ∈ Finset.range (j - k),
    ((2 * (j - k)).choose (2 * l + 1) : ℝ) * X ^ (2 * (j - k - 1 - l)) * Y ^ (2 * l))
  else 0

theorem dihedralFourPHat_def (j k : ℕ) (X Y : ℝ) : dihedralFourPHat j k X Y =
    if j < k then -((X ^ 2 - Y ^ 2) ^ (2 * j) * (2 * ∑ l ∈ Finset.range (k - j),
      ((2 * (k - j)).choose (2 * l + 1) : ℝ) * X ^ (2 * (k - j - 1 - l)) * Y ^ (2 * l)))
    else if k < j then (X ^ 2 - Y ^ 2) ^ (2 * k) * (2 * ∑ l ∈ Finset.range (j - k),
      ((2 * (j - k)).choose (2 * l + 1) : ℝ) * X ^ (2 * (j - k - 1 - l)) * Y ^ (2 * l))
    else 0 := by rfl

private lemma sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.range (2 * n), f a = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; ring

private lemma add_pow_sub_sub_pow (d : ℕ) (X Y : ℝ) :
    (X + Y) ^ (2 * d) - (X - Y) ^ (2 * d) =
      X * Y * (2 * ∑ l ∈ Finset.range d,
        ((2 * d).choose (2 * l + 1) : ℝ) * X ^ (2 * (d - 1 - l)) * Y ^ (2 * l)) := by
  rw [add_comm X Y, add_pow Y X (2 * d), sub_eq_add_neg X Y, add_comm X (-Y),
    add_pow (-Y) X (2 * d), ← Finset.sum_sub_distrib, Finset.sum_range_succ,
    (even_two_mul d).neg_pow, sub_self, add_zero, sum_range_two_mul]
  have hstep : ∀ l ∈ Finset.range d,
      (Y ^ (2 * l) * X ^ (2 * d - 2 * l) * ((2 * d).choose (2 * l) : ℝ) -
        (-Y) ^ (2 * l) * X ^ (2 * d - 2 * l) * ((2 * d).choose (2 * l) : ℝ)) +
      (Y ^ (2 * l + 1) * X ^ (2 * d - (2 * l + 1)) * ((2 * d).choose (2 * l + 1) : ℝ) -
        (-Y) ^ (2 * l + 1) * X ^ (2 * d - (2 * l + 1)) * ((2 * d).choose (2 * l + 1) : ℝ)) =
      X * Y * (2 * (((2 * d).choose (2 * l + 1) : ℝ) * X ^ (2 * (d - 1 - l)) * Y ^ (2 * l))) := by
    intro l hl; have hl_lt : l < d := Finset.mem_range.mp hl
    rw [(even_two_mul l).neg_pow, sub_self, zero_add,
      (show Odd (2 * l + 1) from ⟨l, rfl⟩).neg_pow,
      show 2 * d - (2 * l + 1) = 2 * (d - 1 - l) + 1 by omega, pow_succ, pow_succ]; ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, ← Finset.mul_sum]

theorem dihedralFourPjk_eq_mul_PHat (j k : ℕ) (X Y : ℝ) :
    dihedralFourPjk j k X Y = X * Y * dihedralFourPHat j k X Y := by
  rw [dihedralFourPjk_def, dihedralFourPHat_def]; split_ifs with hjk hkj
  · rw [show (X + Y) ^ (2 * j) * (X - Y) ^ (2 * k) - (X + Y) ^ (2 * k) * (X - Y) ^ (2 * j) =
        -((X ^ 2 - Y ^ 2) ^ (2 * j) * ((X + Y) ^ (2 * (k - j)) - (X - Y) ^ (2 * (k - j)))) by
      rw [show 2 * k = 2 * j + 2 * (k - j) by omega, pow_add, pow_add,
        show X ^ 2 - Y ^ 2 = (X + Y) * (X - Y) by ring, mul_pow]; ring,
      add_pow_sub_sub_pow (k - j) X Y]; ring
  · rw [show (X + Y) ^ (2 * j) * (X - Y) ^ (2 * k) - (X + Y) ^ (2 * k) * (X - Y) ^ (2 * j) =
        (X ^ 2 - Y ^ 2) ^ (2 * k) * ((X + Y) ^ (2 * (j - k)) - (X - Y) ^ (2 * (j - k))) by
      rw [show 2 * j = 2 * k + 2 * (j - k) by omega, pow_add, pow_add,
        show X ^ 2 - Y ^ 2 = (X + Y) * (X - Y) by ring, mul_pow]; ring,
      add_pow_sub_sub_pow (j - k) X Y]; ring
  · have : j = k := by omega
    subst this; ring

/-- Factorial denominator inverse `((2j + 1)! (2k + 1)!)⁻¹` in the $I_2(4)$ Claim 1 series. -/
noncomputable def dihedralFourCoeff (j k : ℕ) : ℝ :=
  (((2 * j + 1).factorial : ℝ) * ((2 * k + 1).factorial : ℝ))⁻¹

theorem dihedralFourCoeff_def (j k : ℕ) : dihedralFourCoeff j k =
    (((2 * j + 1).factorial : ℝ) * ((2 * k + 1).factorial : ℝ))⁻¹ := by rfl

/-- Degree-$2m$ homogeneous series term $S_m(s, X, Y)$ of `dihedralFourS`. -/
noncomputable def dihedralFourSm (m : ℕ) (s X Y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), dihedralFourCoeff j (m - j) *
    ((1 + s) ^ (2 * j) * (1 - s) ^ (2 * (m - j)) *
        (X + Y) ^ (2 * j) * (X - Y) ^ (2 * (m - j)) -
      (1 - s) ^ (2 * j) * (1 + s) ^ (2 * (m - j)) *
        (X + Y) ^ (2 * j) * (X - Y) ^ (2 * (m - j)))

theorem dihedralFourSm_def (m : ℕ) (s X Y : ℝ) : dihedralFourSm m s X Y =
    ∑ j ∈ Finset.range (m + 1), dihedralFourCoeff j (m - j) *
      ((1 + s) ^ (2 * j) * (1 - s) ^ (2 * (m - j)) *
          (X + Y) ^ (2 * j) * (X - Y) ^ (2 * (m - j)) -
        (1 - s) ^ (2 * j) * (1 + s) ^ (2 * (m - j)) *
          (X + Y) ^ (2 * j) * (X - Y) ^ (2 * (m - j))) := by rfl

/-- Reduced Claim 1 polynomial series summand $P_m(s, X, Y)$ (`main.tex:715`). -/
noncomputable def dihedralFourPm (m : ℕ) (s X Y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range ((m + 1) / 2), dihedralFourCoeff j (m - j) *
    dihedralFourPHat j (m - j) X Y * dihedralFourPHat j (m - j) 1 s

theorem dihedralFourPm_def (m : ℕ) (s X Y : ℝ) : dihedralFourPm m s X Y =
    ∑ j ∈ Finset.range ((m + 1) / 2), dihedralFourCoeff j (m - j) *
      dihedralFourPHat j (m - j) X Y * dihedralFourPHat j (m - j) 1 s := by rfl

private lemma hasSum_dihedralFourSinhDiv (u : ℝ) :
    HasSum (fun n : ℕ ↦ u ^ (2 * n) / ((2 * n + 1).factorial : ℝ)) (dihedralFourSinhDiv u) := by
  by_cases hu : u = 0
  · subst hu; rw [dihedralFourSinhDiv_zero]
    exact (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun n ↦ by cases n <;> simp
  · rw [dihedralFourSinhDiv_of_ne_zero hu, div_eq_inv_mul]
    exact ((Real.hasSum_sinh u).mul_left u⁻¹).congr_fun fun n ↦ by rw [pow_succ]; field_simp

private lemma summable_norm_dihedralFourSinhDiv (u : ℝ) :
    Summable fun n : ℕ ↦ ‖u ^ (2 * n) / ((2 * n + 1).factorial : ℝ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial (|u| ^ 2))
  rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast, ← pow_mul]
  refine div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg u) (2 * n)) (by positivity) ?_
  exact_mod_cast Nat.factorial_le (by omega : n ≤ 2 * n + 1)

theorem hasSum_dihedralFourSm (s X Y : ℝ) :
    HasSum (fun m : ℕ ↦ dihedralFourSm m s X Y) (dihedralFourS s X Y) := by
  have h1 := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_dihedralFourSinhDiv ((1 + s) * (X + Y)))
    (summable_norm_dihedralFourSinhDiv ((1 - s) * (X - Y)))
  have h2 := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_dihedralFourSinhDiv ((1 - s) * (X + Y)))
    (summable_norm_dihedralFourSinhDiv ((1 + s) * (X - Y)))
  rw [(hasSum_dihedralFourSinhDiv _).tsum_eq, (hasSum_dihedralFourSinhDiv _).tsum_eq] at h1 h2
  rw [dihedralFourS_def]; refine (h1.sub h2).congr_fun fun m ↦ ?_
  rw [dihedralFourSm_def, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dihedralFourCoeff_def, mul_pow, mul_pow, mul_pow, mul_pow]; field_simp

private lemma sum_range_succ_symm (m : ℕ) (f : ℕ → ℝ) (hsymm : ∀ j ≤ m, f (m - j) = f j)
    (heven : Even m → f (m / 2) = 0) :
    ∑ j ∈ Finset.range (m + 1), f j = 2 * ∑ j ∈ Finset.range ((m + 1) / 2), f j := by
  rcases Nat.even_or_odd m with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hsplit := Finset.sum_eq_sum_Ico_succ_bot (by omega : h < h + h + 1) f
    have hzero : f h = 0 := by simpa [show (h + h) / 2 = h by omega] using heven ⟨h, rfl⟩
    have hr : ∑ j ∈ Finset.Ico (h + 1) (h + h + 1), f j = ∑ j ∈ Finset.range h, f j := by
      rw [Finset.sum_Ico_eq_sum_range, show h + h + 1 - (h + 1) = h by omega,
        ← Finset.sum_range_reflect (fun k ↦ f (h + 1 + k)) h]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        rw [show h + 1 + (h - 1 - k) = (h + h) - k by omega, hsymm k (by omega)]
    rw [show (h + h + 1) / 2 = h by omega,
      ← Finset.sum_range_add_sum_Ico f (by omega : h ≤ h + h + 1), hsplit, hzero, zero_add, hr]
    ring
  · have hr : ∑ j ∈ Finset.Ico (h + 1) (2 * h + 1 + 1), f j =
        ∑ j ∈ Finset.range (h + 1), f j := by
      rw [Finset.sum_Ico_eq_sum_range, show 2 * h + 1 + 1 - (h + 1) = h + 1 by omega,
        ← Finset.sum_range_reflect (fun k ↦ f (h + 1 + k)) (h + 1)]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hk' := Finset.mem_range.mp hk
        rw [show h + 1 + (h + 1 - 1 - k) = (2 * h + 1) - k by omega, hsymm k (by omega)]
    rw [show (2 * h + 1 + 1) / 2 = h + 1 by omega,
      ← Finset.sum_range_add_sum_Ico f (by omega : h + 1 ≤ 2 * h + 1 + 1), hr]; ring

theorem dihedralFourSm_eq_mul_Pm (m : ℕ) (s X Y : ℝ) :
    dihedralFourSm m s X Y = s * X * Y * dihedralFourPm m s X Y := by
  have h1 : dihedralFourSm m s X Y = ∑ j ∈ Finset.range (m + 1),
      dihedralFourCoeff j (m - j) * ((1 + s) ^ (2 * j) * (1 - s) ^ (2 * (m - j)) *
        dihedralFourPjk j (m - j) X Y) := by
    rw [dihedralFourSm_def]; simp_rw [mul_sub, Finset.sum_sub_distrib]
    nth_rw 2 [← Finset.sum_range_reflect _ (m + 1)]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
    simp only [dihedralFourCoeff_def, dihedralFourPjk_def]; ring
  let f : ℕ → ℝ := fun j ↦ dihedralFourCoeff j (m - j) *
    dihedralFourPjk j (m - j) X Y * dihedralFourPjk j (m - j) 1 s
  have h2 : 2 * dihedralFourSm m s X Y = ∑ j ∈ Finset.range (m + 1), f j := by
    rw [h1, two_mul]; nth_rw 2 [← Finset.sum_range_reflect _ (m + 1)]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
    simp only [f, dihedralFourCoeff_def, dihedralFourPjk_def]; ring
  have hsymm : ∀ j ≤ m, f (m - j) = f j := fun j hj ↦ by
    simp only [f, show m - (m - j) = j by omega, dihedralFourCoeff_def, dihedralFourPjk_def]; ring
  have heven : Even m → f (m / 2) = 0 := fun ⟨h, hh⟩ ↦ by
    subst hh; simp only [f, show h + h - (h + h) / 2 = (h + h) / 2 by omega,
      dihedralFourPjk_def, sub_self, mul_zero]
  rw [sum_range_succ_symm m f hsymm heven] at h2
  have hfactor : ∑ j ∈ Finset.range ((m + 1) / 2), f j = s * X * Y * dihedralFourPm m s X Y := by
    rw [dihedralFourPm_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]; rw [dihedralFourPjk_eq_mul_PHat, dihedralFourPjk_eq_mul_PHat]; ring
  linarith

/-- Uniformly convergent series $P(s, X, Y) = \sum_{m=1}^{\infty} P_m(s, X, Y)$
(`main.tex:719`). -/
noncomputable def dihedralFourP (s X Y : ℝ) : ℝ := ∑' m : ℕ, dihedralFourPm m s X Y

theorem dihedralFourP_def (s X Y : ℝ) :
    dihedralFourP s X Y = ∑' m : ℕ, dihedralFourPm m s X Y := by rfl

private lemma abs_dihedralFourPHat_le {j k : ℕ} (hjk : j < k) {a b R : ℝ}
    (hR : 1 ≤ R) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    |dihedralFourPHat j k a b| ≤ 2 * (4 * R ^ 4) ^ k := by
  rw [dihedralFourPHat_def]; split_ifs; set d := k - j
  have hab : |a ^ 2 - b ^ 2| ≤ 2 * R ^ 2 :=
    (abs_sub _ _).trans (by rw [abs_pow, abs_pow]; nlinarith [abs_nonneg a, abs_nonneg b])
  have hp1 : |a ^ 2 - b ^ 2| ^ (2 * j) ≤ (4 * R ^ 4) ^ j := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hab (2 * j)).trans ?_
    rw [pow_mul (2 * R ^ 2) 2 j, mul_pow, ← pow_mul]; norm_num
  have hsum_le : |∑ l ∈ Finset.range d,
      ((2 * d).choose (2 * l + 1) : ℝ) * a ^ (2 * (d - 1 - l)) * b ^ (2 * l)| ≤
      (4 * R ^ 4) ^ d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ l ∈ Finset.range d,
        |((2 * d).choose (2 * l + 1) : ℝ) * a ^ (2 * (d - 1 - l)) * b ^ (2 * l)| ≤
        ((2 * d).choose (2 * l + 1) : ℝ) * R ^ (2 * d) := by
      intro l hl; have hl' := Finset.mem_range.mp hl
      rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, abs_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc |a| ^ (2 * (d - 1 - l)) * |b| ^ (2 * l) ≤ R ^ (2 * (d - 1 - l)) * R ^ (2 * l) := by
            gcongr
        _ = R ^ (2 * (d - 1)) := by rw [← pow_add]; congr 1; omega
        _ ≤ R ^ (2 * d) := pow_le_pow_right₀ hR (by omega)
    refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.sum_mul]
    have hbin : ∑ l ∈ Finset.range d, ((2 * d).choose (2 * l + 1) : ℝ) ≤ (2 : ℝ) ^ (2 * d) := by
      have htot : (∑ i ∈ Finset.range (2 * d + 1), ((2 * d).choose i : ℝ)) =
          (2 : ℝ) ^ (2 * d) := by exact_mod_cast Nat.sum_range_choose (2 * d)
      rw [← htot, Finset.sum_range_succ, sum_range_two_mul]
      exact le_add_of_le_of_nonneg
        (Finset.sum_le_sum fun l _ ↦ le_add_of_nonneg_left (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have h24 : (2 : ℝ) ^ (2 * d) * R ^ (2 * d) = (4 * R ^ 2) ^ d := by
      rw [pow_mul (2 : ℝ) 2 d, pow_mul R 2 d, ← mul_pow]; norm_num
    have hR24 : 4 * R ^ 2 ≤ 4 * R ^ 4 := by have := one_le_pow₀ hR (n := 2); nlinarith [sq_nonneg R]
    exact (mul_le_mul_of_nonneg_right hbin (by positivity)).trans
      (h24 ▸ pow_le_pow_left₀ (by positivity) hR24 d)
  rw [abs_neg, abs_mul, abs_mul, abs_two, abs_pow]
  calc |a ^ 2 - b ^ 2| ^ (2 * j) * (2 * |∑ l ∈ Finset.range d,
        ((2 * d).choose (2 * l + 1) : ℝ) * a ^ (2 * (d - 1 - l)) * b ^ (2 * l)|)
      ≤ (4 * R ^ 4) ^ j * (2 * (4 * R ^ 4) ^ d) := by gcongr
    _ = 2 * (4 * R ^ 4) ^ k := by
      rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← pow_add]; congr 3; omega

private lemma abs_dihedralFourPm_le {m : ℕ} {s X Y R : ℝ}
    (hR : 1 ≤ R) (hs : |s| ≤ R) (hX : |X| ≤ R) (hY : |Y| ≤ R) :
    |dihedralFourPm m s X Y| ≤ 4 * ((16 * R ^ 8) ^ m / (m.factorial : ℝ)) := by
  rw [dihedralFourPm_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h4R4 : 1 ≤ 4 * R ^ 4 := by have := one_le_pow₀ hR (n := 4); linarith
  have hterm : ∀ j ∈ Finset.range ((m + 1) / 2),
      |dihedralFourCoeff j (m - j) * dihedralFourPHat j (m - j) X Y *
        dihedralFourPHat j (m - j) 1 s| ≤
      4 * (16 * R ^ 8) ^ m / ((m + 1).factorial : ℝ) := by
    intro j hj; have hjlt : j < m - j := by have := Finset.mem_range.mp hj; omega
    have hcoeff : dihedralFourCoeff j (m - j) ≤ ((m + 1).factorial : ℝ)⁻¹ := by
      rw [dihedralFourCoeff_def]; refine inv_anti₀ (by positivity) ?_
      exact_mod_cast show (m + 1).factorial ≤
          (2 * j + 1).factorial * (2 * (m - j) + 1).factorial by
        rcases le_total (m + 1) (2 * j + 1) with hle | _
        · exact (Nat.factorial_le hle).trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
        · exact (Nat.factorial_le (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
    have hP1 := (abs_dihedralFourPHat_le hjlt hR hX hY).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h4R4 (Nat.sub_le m j)) two_pos.le)
    have hP2 := (abs_dihedralFourPHat_le hjlt hR (by rw [abs_one]; exact hR) hs).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h4R4 (Nat.sub_le m j)) two_pos.le)
    rw [abs_mul, abs_mul, abs_of_nonneg (by rw [dihedralFourCoeff_def]; positivity)]
    calc dihedralFourCoeff j (m - j) * |dihedralFourPHat j (m - j) X Y| *
          |dihedralFourPHat j (m - j) 1 s|
        ≤ ((m + 1).factorial : ℝ)⁻¹ * (2 * (4 * R ^ 4) ^ m) * (2 * (4 * R ^ 4) ^ m) := by gcongr
      _ = 4 * (16 * R ^ 8) ^ m / ((m + 1).factorial : ℝ) := by
          rw [mul_assoc, mul_mul_mul_comm, ← mul_pow,
            show (4 * R ^ 4) * (4 * R ^ 4) = 16 * R ^ 8 by ring, div_eq_inv_mul]; ring
  calc ∑ j ∈ Finset.range ((m + 1) / 2), |dihedralFourCoeff j (m - j) *
        dihedralFourPHat j (m - j) X Y * dihedralFourPHat j (m - j) 1 s|
      ≤ (((m + 1) / 2 : ℕ) : ℝ) * (4 * (16 * R ^ 8) ^ m / ((m + 1).factorial : ℝ)) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
    _ ≤ ((m + 1 : ℕ) : ℝ) * (4 * (16 * R ^ 8) ^ m / ((m + 1).factorial : ℝ)) := by
        gcongr; exact_mod_cast (show (m + 1) / 2 ≤ m + 1 by omega)
    _ = 4 * ((16 * R ^ 8) ^ m / (m.factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; have hm : (m.factorial : ℝ) ≠ 0 := by positivity
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp

theorem summable_dihedralFourPm (s X Y : ℝ) : Summable (fun m : ℕ ↦ dihedralFourPm m s X Y) := by
  let R : ℝ := max 1 (max |s| (max |X| |Y|))
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (16 * R ^ 8)).mul_left 4) ?_
  intro m; rw [Real.norm_eq_abs]
  exact abs_dihedralFourPm_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private lemma continuous_sum_range {α : Type*} [TopologicalSpace α] (n : ℕ) (f : ℕ → α → ℝ)
    (hf : ∀ i ∈ Finset.range n, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ Finset.range n, f i x) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))).add
      (hf k (Finset.mem_range.mpr (Nat.lt_succ_self k)))

/-- Continuity of $P(s, X, Y)$ on $\mathbb{R}^3$ via the Weierstrass M-test (`main.tex:721`). -/
theorem continuous_dihedralFourP :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ dihedralFourP p.1 p.2.1 p.2.2) := by
  rw [continuous_iff_continuousAt]; intro p₀; let R : ℝ := max 1 (‖p₀‖ + 1)
  have hcont_m : ∀ m : ℕ, Continuous (fun p : ℝ × ℝ × ℝ ↦ dihedralFourPm m p.1 p.2.1 p.2.2) := by
    intro m; simp only [dihedralFourPm_def]
    refine continuous_sum_range ((m + 1) / 2) _ fun j _ ↦ ?_
    have hcHat : ∀ a b : ℝ × ℝ × ℝ → ℝ, Continuous a → Continuous b →
        Continuous (fun p ↦ dihedralFourPHat j (m - j) (a p) (b p)) := by
      intro a b ha hb; simp only [dihedralFourPHat_def]; split_ifs
      · exact ((((ha.pow 2).sub (hb.pow 2)).pow _).mul (continuous_const.mul
          (continuous_sum_range _ _ fun _ _ ↦ (continuous_const.mul (ha.pow _)).mul
            (hb.pow _)))).neg
      · exact (((ha.pow 2).sub (hb.pow 2)).pow _).mul (continuous_const.mul
          (continuous_sum_range _ _ fun _ _ ↦ (continuous_const.mul (ha.pow _)).mul (hb.pow _)))
      · exact continuous_const
    exact (continuous_const.mul (hcHat (fun p ↦ p.2.1) (fun p ↦ p.2.2)
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))).mul
      (hcHat (fun _ ↦ 1) (fun p ↦ p.1) continuous_const continuous_fst)
  have hcon : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ dihedralFourP p.1 p.2.1 p.2.2)
      (Metric.ball 0 R) := by
    simp only [dihedralFourP_def]
    refine continuousOn_tsum (fun m ↦ (hcont_m m).continuousOn)
      ((Real.summable_pow_div_factorial (16 * R ^ 8)).mul_left 4) fun m p hp ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hp; rw [Real.norm_eq_abs]
    exact abs_dihedralFourPm_le (le_max_left _ _) ((norm_fst_le p).trans hp.le)
      ((norm_fst_le p.2).trans ((norm_snd_le p).trans hp.le))
      ((norm_snd_le p.2).trans ((norm_snd_le p).trans hp.le))
  exact hcon.continuousAt (Metric.isOpen_ball.mem_nhds (by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)))

theorem dihedralFourS_eq_mul_P (s X Y : ℝ) :
    dihedralFourS s X Y = s * X * Y * dihedralFourP s X Y := by
  rw [← (hasSum_dihedralFourSm s X Y).tsum_eq, dihedralFourP_def, ← tsum_mul_left]
  exact tsum_congr fun m ↦ dihedralFourSm_eq_mul_Pm m s X Y

@[simp] theorem dihedralFourPm_zero (s X Y : ℝ) : dihedralFourPm 0 s X Y = 0 := by
  simp [dihedralFourPm_def]

/-- Exact value $P_1(s, X, Y) = 8 / 3$ (`main.tex:721` erratum: prints $16$). -/
theorem dihedralFourPm_one (s X Y : ℝ) : dihedralFourPm 1 s X Y = 8 / 3 := by
  simp [dihedralFourPm_def, dihedralFourCoeff_def, dihedralFourPHat_def]; norm_num

theorem dihedralFourP_one_erratum_ne (s X Y : ℝ) : dihedralFourPm 1 s X Y ≠ 16 := by
  rw [dihedralFourPm_one]; norm_num

private lemma dihedralFourPHat_nonpos_of_lt {j k : ℕ} (hjk : j < k) {a b : ℝ}
    (hb : 0 ≤ b) (hba : b ≤ a) : dihedralFourPHat j k a b ≤ 0 := by
  rw [dihedralFourPHat_def]; split_ifs; rw [neg_nonpos]
  refine mul_nonneg (pow_nonneg (by nlinarith) _) (mul_nonneg two_pos.le
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (hb.trans hba) _)) (pow_nonneg hb _)))

private lemma dihedralFourPm_nonneg (m : ℕ) {s X Y : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) :
    0 ≤ dihedralFourPm m s X Y := by
  rw [dihedralFourPm_def]; refine Finset.sum_nonneg fun j hj ↦ ?_
  have hjlt : j < m - j := by have := Finset.mem_range.mp hj; omega
  have hc : 0 ≤ dihedralFourCoeff j (m - j) := by rw [dihedralFourCoeff_def]; positivity
  rw [mul_assoc]
  exact mul_nonneg hc (mul_nonneg_of_nonpos_of_nonpos (dihedralFourPHat_nonpos_of_lt hjlt hY0 hYX)
    (dihedralFourPHat_nonpos_of_lt hjlt hs0 hs1))

theorem dihedralFourP_bounds {s X Y : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hX1 : X ≤ 1) :
    8 / 3 ≤ dihedralFourP s X Y ∧ dihedralFourP s X Y ≤ 4 * Real.exp 16 := by
  have hsum := summable_dihedralFourPm s X Y
  have hsum1 : Summable (fun m : ℕ ↦ dihedralFourPm (m + 1) s X Y) :=
    hsum.comp_injective Nat.succ_injective
  have h1 : 8 / 3 ≤ dihedralFourP s X Y := by
    rw [dihedralFourP_def, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add,
      dihedralFourPm_zero, zero_add, dihedralFourPm_one]
    exact le_add_of_nonneg_right (tsum_nonneg fun m ↦ dihedralFourPm_nonneg (m + 2) hs0 hs1 hY0 hYX)
  have hexp : HasSum (fun m : ℕ ↦ 4 * ((16 : ℝ) ^ m / (m.factorial : ℝ))) (4 * Real.exp 16) :=
    (((by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]; exact
      (Real.summable_pow_div_factorial 16 |>.congr fun m ↦ by ring).hasSum :
        HasSum (fun m : ℕ ↦ ((m.factorial : ℝ))⁻¹ * (16 : ℝ) ^ m) (Real.exp 16))).mul_left
      4).congr_fun fun m ↦ by ring
  have h2 : dihedralFourP s X Y ≤ 4 * Real.exp 16 := by
    rw [dihedralFourP_def, ← hexp.tsum_eq]
    refine hsum.tsum_le_tsum (fun m ↦ (le_abs_self _).trans ?_) hexp.summable
    simpa using abs_dihedralFourPm_le (R := 1) le_rfl (abs_le.mpr ⟨by linarith, hs1⟩)
      (abs_le.mpr ⟨by linarith, hX1⟩) (abs_le.mpr ⟨by linarith, hYX.trans hX1⟩)
  exact ⟨h1, h2⟩

/-- Uniform comparability `\eqref{duo2}`: $S(s, X, Y) \simeq s X Y$ on
`dihedralFourSmallRegion`. -/
theorem isUniformlyComparableOn_dihedralFourS_claim1 :
    IsUniformlyComparableOn dihedralFourSmallRegion
      (fun p ↦ dihedralFourS p.1 p.2.1 p.2.2) (fun p ↦ p.1 * p.2.1 * p.2.2) := by
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨8 / 3, 4 * Real.exp 16, by norm_num, by positivity, fun p hp ↦ ?_⟩
  obtain ⟨hs0, hs1, hY0, hYX, hX1⟩ := mem_dihedralFourSmallRegion_iff.mp hp
  obtain ⟨hlo, hhi⟩ := dihedralFourP_bounds hs0.le hs1.le hY0.le hYX.le hX1
  have hpos : 0 < p.1 * p.2.1 * p.2.2 := mul_pos (mul_pos hs0 (hY0.trans hYX)) hY0
  rw [dihedralFourS_eq_mul_P, mul_comm (p.1 * p.2.1 * p.2.2) _]
  exact ⟨hpos, mul_le_mul_of_nonneg_right hlo hpos.le, mul_le_mul_of_nonneg_right hhi hpos.le⟩

/-- Uniform comparability `\eqref{duo}` on `dihedralFourSmallRegion`. -/
theorem isUniformlyComparableOn_sinh_sub_claim1 :
    IsUniformlyComparableOn dihedralFourSmallRegion
      (fun p ↦ Real.sinh p.2.1 * Real.sinh (p.1 * p.2.2) -
        Real.sinh (p.1 * p.2.1) * Real.sinh p.2.2)
      (fun p ↦ p.1 * (1 - p.1) * (p.2.1 - p.2.2) * p.2.1 ^ 2 * p.2.2) := by
  let S := dihedralFourSmallRegion
  have hS : IsUniformlyComparableOn S
      (fun p ↦ dihedralFourS p.1 (p.2.1 / 2) (p.2.2 / 2)) (fun p ↦ p.1 * p.2.1 * p.2.2) := by
    have hcomp := isUniformlyComparableOn_dihedralFourS_claim1.comp_mapsTo
      (f := fun p : ℝ × ℝ × ℝ ↦ (p.1, p.2.1 / 2, p.2.2 / 2)) (T := S) fun p hp ↦ by
        obtain ⟨h1, h2, h3, h4, h5⟩ := mem_dihedralFourSmallRegion_iff.mp hp
        exact mem_dihedralFourSmallRegion_iff.mpr ⟨h1, h2, by linarith, by linarith, by linarith⟩
    have hscale : IsUniformlyComparableOn S
        (fun p ↦ (1 / 4 : ℝ) * (p.1 * p.2.1 * p.2.2)) (fun p ↦ p.1 * p.2.1 * p.2.2) :=
      (IsUniformlyComparableOn.refl fun p (hp : p ∈ S) ↦
        let ⟨h1, _, h3, h4, _⟩ := mem_dihedralFourSmallRegion_iff.mp hp
        mul_pos (mul_pos h1 (h3.trans h4)) h3).const_mul_left (c := 1 / 4) (by norm_num)
    exact hcomp.trans ((IsUniformlyComparableOn.congr (fun _ _ ↦ by dsimp; ring)
      (fun _ _ ↦ rfl)).mp hscale)
  have h1s : IsUniformlyComparableOn S (fun p ↦ (1 + p.1) / 4) (fun _ ↦ 1) :=
    ⟨4, by norm_num, fun p hp ↦ let ⟨h1, h2, _⟩ := mem_dihedralFourSmallRegion_iff.mp hp
      ⟨zero_lt_one, by linarith, by linarith⟩⟩
  have hXY : IsUniformlyComparableOn S (fun p ↦ p.2.1 + p.2.2) (fun p ↦ p.2.1) :=
    ⟨2, by norm_num, fun p hp ↦ let ⟨_, _, h3, h4, _⟩ := mem_dihedralFourSmallRegion_iff.mp hp
      ⟨h3.trans h4, by linarith, by linarith⟩⟩
  have hrest := IsUniformlyComparableOn.refl fun p (hp : p ∈ S) ↦
    let ⟨_, h2, _, h4, _⟩ := mem_dihedralFourSmallRegion_iff.mp hp
    mul_pos (sub_pos.mpr h2) (sub_pos.mpr h4)
  refine (IsUniformlyComparableOn.congr (fun p _ ↦ ?_) (fun _ _ ↦ by ring)).mp
    ((hrest.mul hXY).mul (h1s.mul hS))
  have hid := sinh_mul_sinh_sub_eq_mul_dihedralFourS p.1 (p.2.1 / 2) (p.2.2 / 2)
  rw [show 2 * (p.2.1 / 2) = p.2.1 by ring, show 2 * (p.2.2 / 2) = p.2.2 by ring] at hid
  rw [hid]; ring

private lemma isUniformlyComparableOn_sinh_Ioc_one {S : Set (ℝ × ℝ × ℝ)} (f : ℝ × ℝ × ℝ → ℝ)
    (hf0 : ∀ p ∈ S, 0 < f p) (hf1 : ∀ p ∈ S, f p ≤ 1) :
    IsUniformlyComparableOn S (fun p ↦ Real.sinh (f p)) f := by
  rw [isUniformlyComparableOn_iff_exists_pos]
  refine ⟨1, Real.sinh 1, zero_lt_one, Real.sinh_pos_iff.mpr zero_lt_one, fun p hp ↦ ?_⟩
  have hpos := hf0 p hp; have hle := hf1 p hp
  have hmono : Real.sinh (f p) / f p ≤ Real.sinh 1 / 1 := (eq_or_lt_of_le hle).elim
    (fun h ↦ by rw [h]) fun h ↦
      (strictMonoOn_sinh_div_self (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr zero_lt_one) h).le
  rw [div_one] at hmono
  exact ⟨hpos, by linarith [Real.self_le_sinh_iff.mpr hpos.le], (div_le_iff₀ hpos).mp hmono⟩

/-- **Claim 1 (`\eqref{cl3}`)**: $G(s, X, Y) \simeq (1 - s)(X - Y) X$ on
`dihedralFourSmallRegion`. -/
theorem isUniformlyComparableOn_dihedralFourG_claim1 :
    IsUniformlyComparableOn dihedralFourSmallRegion
      (fun p ↦ dihedralFourG p.1 p.2.1 p.2.2) (fun p ↦ (1 - p.1) * (p.2.1 - p.2.2) * p.2.1) := by
  let S := dihedralFourSmallRegion
  have hX := isUniformlyComparableOn_sinh_Ioc_one (S := S) (fun p ↦ p.2.1)
    (fun p hp ↦ let ⟨_, _, h3, h4, _⟩ := mem_dihedralFourSmallRegion_iff.mp hp; h3.trans h4)
    (fun p hp ↦ (mem_dihedralFourSmallRegion_iff.mp hp).2.2.2.2)
  have hsY := isUniformlyComparableOn_sinh_Ioc_one (S := S) (fun p ↦ p.1 * p.2.2)
    (fun p hp ↦ let ⟨h1, _, h3, _⟩ := mem_dihedralFourSmallRegion_iff.mp hp; mul_pos h1 h3)
    (fun p hp ↦ by obtain ⟨h1, h2, h3, h4, h5⟩ := mem_dihedralFourSmallRegion_iff.mp hp; nlinarith)
  refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun p hp ↦ ?_)).mp
    (isUniformlyComparableOn_sinh_sub_claim1.div (hX.mul hsY))
  · obtain ⟨h1, _, h3, h4, _⟩ := mem_dihedralFourSmallRegion_iff.mp hp
    exact (dihedralFourG_eq_div (h3.trans h4).ne' (mul_pos h1 h3).ne').symm
  · obtain ⟨h1, _, h3, h4, _⟩ := mem_dihedralFourSmallRegion_iff.mp hp
    have h1' : p.1 ≠ 0 := h1.ne'; have hX' : p.2.1 ≠ 0 := (h3.trans h4).ne'
    have h3' : p.2.2 ≠ 0 := h3.ne'; field_simp

end Claim1

end Papers.arxiv_2401_03957
