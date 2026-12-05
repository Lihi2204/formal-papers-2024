module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2401_15941.PositivityLimiters

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized TVB Minmod Limiters in 1D and 2D

Formalization under standard Lean axioms of the 1D and 2D generalized TVB minmod limiters from
Section 3.5 (lines 743–809) of Zheng, Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29),
reusing `NumericalAnalysis.FiniteVolume.minmod`, including exact cell-mean conservation on 1D and
2D $\mathcal{Q}^1$ elements and a $\mathcal{Q}^2$ witness confirming the high-order limiter
conservation note in Example 4.3 (line 1069).

## Main declarations

- **Multi-argument `minmod` and TVB `minmod` limiters**: `minmod3`, `minmod4`, `minmod3_eq_sign`,
  `minmod4_eq_sign`, `minmod3_ne_minmod4_witness`, `exists_minmod3_ne_minmod4`, `tvbMinmod4`,
  `tvbMinmod3`, `tvbMinmod4_eq_self_of_abs_le`, `tvbMinmod3_eq_self_of_abs_le`,
  `abs_tvbMinmod4_le`, `abs_tvbMinmod3_le`.
- **1D and 2D generalized TVB limiters**: `tvbLimiter1D`, `tvbLimiter1D_conserves_mean`,
  `tvbLimiter1D_after_pp_conserves_mean`, `tvbLimiter1D_const`, `tvbLimiter1D_linear_unmodified_eq`,
  `tvbLimiter1D_affine_exact`, `tvbLimiter1D_literal_troubled_witness`, `tvbLimiter2D`,
  `tvbLimiter2D_const`, `tvbLimiter2D_conserves_mean`, `tvbLimiter2D_q1_conserves_mean`,
  `tvbLimiter2D_bilinear_unmodified_eq`, `tvbLimiter2D_q2_nonconservative_witness`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Section 3.5, lines 743–762: 1D generalized TVB minmod limiter.
  - Section 3.5, lines 788–809: 2D generalized TVB minmod limiter.

## Formalization Notes

- **4-argument vs. 3-argument `minmod` (line 755)**: the LHS reads $\mathrm{minmod}(a, b, c, d)$
  (matching lines 745–746, 791–792, 800–801), whereas the RHS uses only $(a, b, c)$ and omits $d$
  (witnessed by `minmod3_ne_minmod4_witness`).
- **Troubled-cell test against endpoint values vs. deviations (lines 758, 794, 803)**: the prose
  compares modified deviations against raw endpoint values instead of unmodified cell-average
  deviations (`tvbLimiter1D_literal_troubled_witness`).
-/

public section

namespace Papers.arxiv_2401_15941

open MeasureTheory Set NumericalAnalysis.FiniteVolume

section IntegralHelpers

private lemma tvb_intervalIntegral_linear_centered (x_c h a c : ℝ) (hh : h ≠ 0) :
    (∫ x in (x_c - h / 2)..(x_c + h / 2), (a + c * ((x - x_c) / h))) = h * a := by
  let F : ℝ → ℝ := fun x ↦ a * x + c * ((x - x_c) * (x - x_c)) / (2 * h)
  have hderiv : ∀ x ∈ Set.uIcc (x_c - h / 2) (x_c + h / 2),
      HasDerivAt F (a + c * ((x - x_c) / h)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have hlin : HasDerivAt (fun t : ℝ ↦ t - x_c) 1 x := (hasDerivAt_id x).sub_const x_c
    have h2 : HasDerivAt (fun t : ℝ ↦ c * ((t - x_c) * (t - x_c)) / (2 * h))
        (c * ((x - x_c) / h)) x :=
      (((hlin.fun_mul hlin).const_mul c).div_const (2 * h)).congr_deriv <| by
        field_simp [hh]; ring
    exact h1.add h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F]; field_simp [hh]; ring

private lemma tvb_intervalIntegral_bilinear_centered (x_c y_c hx hy uBar c₁ c₂ : ℝ)
    (hhx : hx ≠ 0) (hhy : hy ≠ 0) :
    (∫ x in (x_c - hx / 2)..(x_c + hx / 2), ∫ y in (y_c - hy / 2)..(y_c + hy / 2),
      (uBar + c₁ * ((x - x_c) / hx) + c₂ * ((y - y_c) / hy))) = hx * hy * uBar := by
  have hinner : ∀ x : ℝ, (∫ y in (y_c - hy / 2)..(y_c + hy / 2),
      (uBar + c₁ * ((x - x_c) / hx) + c₂ * ((y - y_c) / hy))) =
      hy * uBar + (hy * c₁) * ((x - x_c) / hx) := fun x ↦ by
    rw [tvb_intervalIntegral_linear_centered y_c hy _ c₂ hhy]; ring
  simp_rw [hinner, tvb_intervalIntegral_linear_centered x_c hx (hy * uBar) (hy * c₁) hhx]
  ring

end IntegralHelpers

/-! ### Multi-Argument Minmod and TVB Minmod Limiters -/

section MinmodOperators

/-- Three-argument `minmod` limiter: returns the common-sign minimum-magnitude argument if
$a, b, c$ share strict sign, and $0$ otherwise. Defined via
`NumericalAnalysis.FiniteVolume.minmod`. -/
noncomputable def minmod3 (a b c : ℝ) : ℝ := minmod (minmod a b) c

/-- Four-argument `minmod` limiter: returns the common-sign minimum-magnitude argument if
$a, b, c, d$ share strict sign, and $0$ otherwise. Defined via
`NumericalAnalysis.FiniteVolume.minmod`. -/
noncomputable def minmod4 (a b c d : ℝ) : ℝ := minmod (minmod3 a b c) d

/-- Definitional unfolding of `minmod3`. -/
theorem minmod3_def (a b c : ℝ) : minmod3 a b c = minmod (minmod a b) c := by rfl

/-- Definitional unfolding of `minmod4`. -/
theorem minmod4_def (a b c d : ℝ) : minmod4 a b c d = minmod (minmod3 a b c) d := by rfl

private lemma minmod_eq_sign_min_abs {x y : ℝ} (h : 0 < x * y) :
    minmod x y = Real.sign x * min |x| |y| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hy : y < 0 := neg_of_mul_pos_right h hx.le
    rw [minmod_def]
    simp only [not_lt.mpr hx.le, false_and, ↓reduceIte, hx, hy, and_self,
      Real.sign_of_neg hx, neg_one_mul, abs_of_neg hx, abs_of_neg hy, min_def, max_def]
    split_ifs <;> linarith
  · exfalso; simp at h
  · have hy : 0 < y := pos_of_mul_pos_right h hx.le
    rw [minmod_def]
    simp only [hx, hy, and_self, ↓reduceIte, Real.sign_of_pos hx, one_mul,
      abs_of_pos hx, abs_of_pos hy]

/-- Explicit sign-and-minimum representation of `minmod3`:
$\mathrm{sign}(a)\min(|a|, |b|, |c|)$ if $ab > 0$ and $ac > 0$, and $0$ otherwise. -/
theorem minmod3_eq_sign (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a * b ∧ 0 < a * c then Real.sign a * min |a| (min |b| |c|) else 0 := by
  rw [minmod3_def]
  by_cases h : 0 < a * b ∧ 0 < a * c
  · simp only [h.1, h.2, and_self, ↓reduceIte]
    have ha : a ≠ 0 := fun h0 ↦ by simp [h0] at h
    have hb : b ≠ 0 := fun h0 ↦ by simp [h0] at h
    have hm_pos : 0 < min |a| |b| := lt_min (abs_pos.mpr ha) (abs_pos.mpr hb)
    have hmc : 0 < (Real.sign a * min |a| |b|) * c := by
      rcases lt_or_gt_of_ne ha with han | hap
      · rw [Real.sign_of_neg han, neg_one_mul]
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos hm_pos) (neg_of_mul_pos_right h.2 han.le)
      · rw [Real.sign_of_pos hap, one_mul]
        exact mul_pos hm_pos (pos_of_mul_pos_right h.2 hap.le)
    rw [minmod_eq_sign_min_abs h.1, minmod_eq_sign_min_abs hmc]
    rcases lt_or_gt_of_ne ha with han | hap
    · rw [Real.sign_of_neg han, neg_one_mul, Real.sign_of_neg (neg_neg_of_pos hm_pos),
        abs_neg, abs_of_pos hm_pos, min_assoc]
    · rw [Real.sign_of_pos hap, one_mul, Real.sign_of_pos hm_pos, abs_of_pos hm_pos, min_assoc]
  · simp only [h, ↓reduceIte]
    by_cases hab : 0 < a * b
    · have hac : a * c ≤ 0 := not_lt.mp fun hc ↦ h ⟨hab, hc⟩
      rcases le_or_gt 0 a with ha | ha
      · have hap : 0 < a := lt_of_le_of_ne ha (fun h0 ↦ by simp [← h0] at hab)
        exact minmod_eq_zero_of_mul_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (minmod_nonneg_of_nonneg ha) (nonpos_of_mul_nonpos_right hac hap))
      · exact minmod_eq_zero_of_mul_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (minmod_nonpos_of_nonpos ha.le) (nonneg_of_mul_nonpos_right hac ha))
    · rw [minmod_eq_zero_of_mul_nonpos (not_lt.mp hab), minmod_zero_left]

/-- Explicit sign-and-minimum representation of `minmod4`:
$\mathrm{sign}(a)\min(|a|, |b|, |c|, |d|)$ if $ab > 0$, $ac > 0$, and $ad > 0$, and $0$
otherwise. -/
theorem minmod4_eq_sign (a b c d : ℝ) :
    minmod4 a b c d =
      if 0 < a * b ∧ 0 < a * c ∧ 0 < a * d then
        Real.sign a * min |a| (min |b| (min |c| |d|))
      else 0 := by
  rw [minmod4_def, minmod3_eq_sign]
  by_cases h4 : 0 < a * b ∧ 0 < a * c ∧ 0 < a * d
  · simp only [h4.1, h4.2.1, h4.2.2, and_self, ↓reduceIte]
    have ha : a ≠ 0 := fun h0 ↦ by simp [h0] at h4
    have hb : b ≠ 0 := fun h0 ↦ by simp [h0] at h4
    have hc : c ≠ 0 := fun h0 ↦ by simp [h0] at h4
    have hm_pos : 0 < min |a| (min |b| |c|) :=
      lt_min (abs_pos.mpr ha) (lt_min (abs_pos.mpr hb) (abs_pos.mpr hc))
    have hmd : 0 < (Real.sign a * min |a| (min |b| |c|)) * d := by
      rcases lt_or_gt_of_ne ha with han | hap
      · rw [Real.sign_of_neg han, neg_one_mul]
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos hm_pos) (neg_of_mul_pos_right h4.2.2 han.le)
      · rw [Real.sign_of_pos hap, one_mul]
        exact mul_pos hm_pos (pos_of_mul_pos_right h4.2.2 hap.le)
    rw [minmod_eq_sign_min_abs hmd]
    rcases lt_or_gt_of_ne ha with han | hap
    · rw [Real.sign_of_neg han, neg_one_mul, Real.sign_of_neg (neg_neg_of_pos hm_pos),
        abs_neg, abs_of_pos hm_pos, min_assoc, min_assoc]
    · simp_rw [Real.sign_of_pos hap, one_mul, Real.sign_of_pos hm_pos, one_mul]
      rw [abs_of_pos hm_pos, min_assoc, min_assoc]
  · simp only [h4, ↓reduceIte]
    by_cases h3 : 0 < a * b ∧ 0 < a * c
    · simp only [h3.1, h3.2, and_self, ↓reduceIte]
      have had : a * d ≤ 0 := not_lt.mp fun hlt ↦ h4 ⟨h3.1, h3.2, hlt⟩
      rcases le_or_gt 0 a with ha | ha
      · have hap : 0 < a := lt_of_le_of_ne ha (fun h0 ↦ by simp [← h0] at h3)
        have hm0 : 0 ≤ Real.sign a * min |a| (min |b| |c|) := by
          rw [Real.sign_of_pos hap, one_mul]
          exact le_min (abs_nonneg a) (le_min (abs_nonneg b) (abs_nonneg c))
        exact minmod_eq_zero_of_mul_nonpos
          (mul_nonpos_of_nonneg_of_nonpos hm0 (nonpos_of_mul_nonpos_right had hap))
      · have hm0 : Real.sign a * min |a| (min |b| |c|) ≤ 0 := by
          rw [Real.sign_of_neg ha, neg_one_mul]
          exact neg_nonpos.mpr (le_min (abs_nonneg a) (le_min (abs_nonneg b) (abs_nonneg c)))
        exact minmod_eq_zero_of_mul_nonpos
          (mul_nonpos_of_nonpos_of_nonneg hm0 (nonneg_of_mul_nonpos_right had ha))
    · simp only [h3, ↓reduceIte, minmod_zero_left]

@[simp, grind =] theorem minmod3_zero_left (b c : ℝ) : minmod3 0 b c = 0 := by
  rw [minmod3_def, minmod_zero_left, minmod_zero_left]

@[simp, grind =] theorem minmod4_zero_left (b c d : ℝ) : minmod4 0 b c d = 0 := by
  rw [minmod4_def, minmod3_zero_left, minmod_zero_left]

/-- Oddness of `minmod3`. -/
theorem minmod3_neg (a b c : ℝ) : minmod3 (-a) (-b) (-c) = -minmod3 a b c := by
  rw [minmod3_def, minmod3_def, minmod_neg, minmod_neg]

/-- Oddness of `minmod4`. -/
theorem minmod4_neg (a b c d : ℝ) : minmod4 (-a) (-b) (-c) (-d) = -minmod4 a b c d := by
  rw [minmod4_def, minmod4_def, minmod3_neg, minmod_neg]

/-- Idempotence of `minmod3`. -/
@[simp, grind =] theorem minmod3_self (a : ℝ) : minmod3 a a a = a := by
  rw [minmod3_def, minmod_self, minmod_self]

/-- Idempotence of `minmod4`. -/
@[simp, grind =] theorem minmod4_self (a : ℝ) : minmod4 a a a a = a := by
  rw [minmod4_def, minmod3_self, minmod_self]

/-- Magnitude contraction bound for `minmod3`. -/
theorem abs_minmod3_le_min (a b c : ℝ) : |minmod3 a b c| ≤ min |a| (min |b| |c|) := by
  rw [minmod3_def]
  have h1 := abs_minmod_le_min (minmod a b) c; have h2 := abs_minmod_le_min a b
  exact le_min (h1.trans ((min_le_left _ _).trans (h2.trans (min_le_left _ _))))
    (le_min (h1.trans ((min_le_left _ _).trans (h2.trans (min_le_right _ _))))
      (h1.trans (min_le_right _ _)))

/-- Magnitude contraction against the first argument of `minmod3`. -/
theorem abs_minmod3_le_left (a b c : ℝ) : |minmod3 a b c| ≤ |a| :=
  (abs_minmod3_le_min a b c).trans (min_le_left _ _)

/-- Magnitude contraction bound for `minmod4`. -/
theorem abs_minmod4_le_min (a b c d : ℝ) :
    |minmod4 a b c d| ≤ min |a| (min |b| (min |c| |d|)) := by
  rw [minmod4_def]
  have h1 := abs_minmod_le_min (minmod3 a b c) d; have h2 := abs_minmod3_le_min a b c
  have h2b := h2.trans (min_le_right _ _)
  exact le_min (h1.trans ((min_le_left _ _).trans (h2.trans (min_le_left _ _))))
    (le_min (h1.trans ((min_le_left _ _).trans (h2b.trans (min_le_left _ _))))
      (le_min (h1.trans ((min_le_left _ _).trans (h2b.trans (min_le_right _ _))))
        (h1.trans (min_le_right _ _))))

/-- Magnitude contraction against the first argument of `minmod4`. -/
theorem abs_minmod4_le_left (a b c d : ℝ) : |minmod4 a b c d| ≤ |a| :=
  (abs_minmod4_le_min a b c d).trans (min_le_left _ _)

/-- Nonnegativity preservation for `minmod3`. -/
theorem minmod3_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) : 0 ≤ minmod3 a b c :=
  minmod3_def a b c ▸ minmod_nonneg_of_nonneg (minmod_nonneg_of_nonneg ha)

/-- Nonpositivity preservation for `minmod3`. -/
theorem minmod3_nonpos_of_nonpos {a : ℝ} (ha : a ≤ 0) (b c : ℝ) : minmod3 a b c ≤ 0 :=
  minmod3_def a b c ▸ minmod_nonpos_of_nonpos (minmod_nonpos_of_nonpos ha)

/-- Nonnegativity preservation for `minmod4`. -/
theorem minmod4_nonneg_of_nonneg {a : ℝ} (ha : 0 ≤ a) (b c d : ℝ) : 0 ≤ minmod4 a b c d :=
  minmod4_def a b c d ▸ minmod_nonneg_of_nonneg (minmod3_nonneg_of_nonneg ha b c)

/-- Nonpositivity preservation for `minmod4`. -/
theorem minmod4_nonpos_of_nonpos {a : ℝ} (ha : a ≤ 0) (b c d : ℝ) : minmod4 a b c d ≤ 0 :=
  minmod4_def a b c d ▸ minmod_nonpos_of_nonpos (minmod3_nonpos_of_nonpos ha b c)

/-- Concrete separation witness between three-argument and four-argument `minmod`:
`minmod3 1 1 1 = 1` whereas `minmod4 1 1 1 (-1) = 0` (and `minmod4 1 1 1 (1 / 2) = 1 / 2`). -/
theorem minmod3_ne_minmod4_witness :
    minmod3 1 1 1 ≠ minmod4 1 1 1 (-1) ∧ minmod3 1 1 1 ≠ minmod4 1 1 1 (1 / 2) := by
  have h3 : minmod3 1 1 1 = 1 := minmod3_self 1
  have h4a : minmod4 1 1 1 (-1) = 0 := by rw [minmod4_eq_sign]; norm_num
  have h4b : minmod4 1 1 1 (1 / 2) = 1 / 2 := by rw [minmod4_eq_sign]; norm_num
  exact ⟨by linarith, by linarith⟩

/-- Existence witness showing `minmod3` and `minmod4` are distinct functions. -/
theorem exists_minmod3_ne_minmod4 : ∃ a b c d : ℝ, minmod3 a b c ≠ minmod4 a b c d :=
  ⟨1, 1, 1, -1, minmod3_ne_minmod4_witness.1⟩

/-- Four-argument generalized TVB minmod limiter. -/
noncomputable def tvbMinmod4 (M h a b c d : ℝ) : ℝ :=
  if |a| ≤ M * h ^ 2 then a else minmod4 a b c d

/-- Three-argument generalized TVB minmod limiter. -/
noncomputable def tvbMinmod3 (M h a b c : ℝ) : ℝ :=
  if |a| ≤ M * h ^ 2 then a else minmod3 a b c

/-- Definitional unfolding of `tvbMinmod4`. -/
theorem tvbMinmod4_def (M h a b c d : ℝ) :
    tvbMinmod4 M h a b c d = if |a| ≤ M * h ^ 2 then a else minmod4 a b c d := by
  rfl

/-- Definitional unfolding of `tvbMinmod3`. -/
theorem tvbMinmod3_def (M h a b c : ℝ) :
    tvbMinmod3 M h a b c = if |a| ≤ M * h ^ 2 then a else minmod3 a b c := by
  rfl

/-- In the TVB smooth-extremum zone $|a| \le M h^2$, `tvbMinmod4` returns $a$ unmodified. -/
theorem tvbMinmod4_eq_self_of_abs_le {M h a : ℝ} (ha : |a| ≤ M * h ^ 2) (b c d : ℝ) :
    tvbMinmod4 M h a b c d = a := by rw [tvbMinmod4_def]; simp only [ha, ↓reduceIte]

/-- In the TVB smooth-extremum zone $|a| \le M h^2$, `tvbMinmod3` returns $a$ unmodified. -/
theorem tvbMinmod3_eq_self_of_abs_le {M h a : ℝ} (ha : |a| ≤ M * h ^ 2) (b c : ℝ) :
    tvbMinmod3 M h a b c = a := by rw [tvbMinmod3_def]; simp only [ha, ↓reduceIte]

/-- Contraction bound $|\mathrm{TVB\_minmod4}(M, h, a, b, c, d)| \le |a|$. -/
theorem abs_tvbMinmod4_le (M h a b c d : ℝ) : |tvbMinmod4 M h a b c d| ≤ |a| := by
  rw [tvbMinmod4_def]; split_ifs <;> [exact le_rfl; exact abs_minmod4_le_left a b c d]

/-- Contraction bound $|\mathrm{TVB\_minmod3}(M, h, a, b, c)| \le |a|$. -/
theorem abs_tvbMinmod3_le (M h a b c : ℝ) : |tvbMinmod3 M h a b c| ≤ |a| := by
  rw [tvbMinmod3_def]; split_ifs <;> [exact le_rfl; exact abs_minmod3_le_left a b c]

@[simp, grind =] theorem tvbMinmod4_zero (M h b c d : ℝ) : tvbMinmod4 M h 0 b c d = 0 := by
  rw [tvbMinmod4_def]; split_ifs <;> simp

@[simp, grind =] theorem tvbMinmod3_zero (M h b c : ℝ) : tvbMinmod3 M h 0 b c = 0 := by
  rw [tvbMinmod3_def]; split_ifs <;> simp

/-- Oddness of `tvbMinmod4`. -/
theorem tvbMinmod4_neg (M h a b c d : ℝ) :
    tvbMinmod4 M h (-a) (-b) (-c) (-d) = -tvbMinmod4 M h a b c d := by
  rw [tvbMinmod4_def, tvbMinmod4_def, abs_neg]; split_ifs <;> [rfl; exact minmod4_neg a b c d]

/-- Oddness of `tvbMinmod3`. -/
theorem tvbMinmod3_neg (M h a b c : ℝ) :
    tvbMinmod3 M h (-a) (-b) (-c) = -tvbMinmod3 M h a b c := by
  rw [tvbMinmod3_def, tvbMinmod3_def, abs_neg]; split_ifs <;> [rfl; exact minmod3_neg a b c]

end MinmodOperators

/-! ### 1D and 2D Generalized TVB Limiters -/

section TVBLimiters

/-- 1D generalized TVB limiter on cell $[x_c - h/2, x_c + h/2]$ with cell averages
`(uBarL, uBar, uBarR)`, TVB parameters `(M, θ)`, and local function `u`. -/
noncomputable def tvbLimiter1D (M θ x_c h uBarL uBar uBarR : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  let b := (θ / 2) * (uBar - uBarL); let c := (θ / 2) * (uBarR - uBar)
  let d := (1 / 4) * (uBarR - uBarL)
  let dL := uBar - u (x_c - h / 2); let dR := u (x_c + h / 2) - uBar
  let dLMod := tvbMinmod4 M h dL b c d; let dRMod := tvbMinmod4 M h dR b c d
  if dLMod ≠ dL ∨ dRMod ≠ dR then uBar + (dRMod + dLMod) * ((x - x_c) / h) else u x

/-- Definitional unfolding of `tvbLimiter1D`. -/
theorem tvbLimiter1D_def (M θ x_c h uBarL uBar uBarR : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    tvbLimiter1D M θ x_c h uBarL uBar uBarR u x =
      let b := (θ / 2) * (uBar - uBarL); let c := (θ / 2) * (uBarR - uBar)
      let d := (1 / 4) * (uBarR - uBarL)
      let dL := uBar - u (x_c - h / 2); let dR := u (x_c + h / 2) - uBar
      let dLMod := tvbMinmod4 M h dL b c d; let dRMod := tvbMinmod4 M h dR b c d
      if dLMod ≠ dL ∨ dRMod ≠ dR then uBar + (dRMod + dLMod) * ((x - x_c) / h) else u x := by
  rfl

/-- Exact 1D cell-average conservation for `tvbLimiter1D`. -/
theorem tvbLimiter1D_conserves_mean {M θ x_c h uBarL uBar uBarR : ℝ} {u : ℝ → ℝ}
    (hh : 0 < h) (hmean : (∫ x in (x_c - h / 2)..(x_c + h / 2), u x) = h * uBar) :
    (∫ x in (x_c - h / 2)..(x_c + h / 2),
      tvbLimiter1D M θ x_c h uBarL uBar uBarR u x) = h * uBar := by
  simp only [tvbLimiter1D_def]
  split_ifs <;> [exact tvb_intervalIntegral_linear_centered x_c h uBar _ hh.ne'; exact hmean]

/-- Applying the 1D positivity-preserving limiter `ppLimiter1D` followed by `tvbLimiter1D`
exactly conserves the cell average whenever $u_{\mathrm{cold}} \le \bar{u}$. -/
theorem tvbLimiter1D_after_pp_conserves_mean {M θ x_c h uBarL uBar uBarR α uCold : ℝ}
    (pts : Finset ℝ) {u : ℝ → ℝ} (hh : 0 < h) (havg : uCold ≤ uBar)
    (hmean : (∫ x in (x_c - h / 2)..(x_c + h / 2), u x) = h * uBar) :
    (∫ x in (x_c - h / 2)..(x_c + h / 2),
      tvbLimiter1D M θ x_c h uBarL uBar uBarR
        (ppLimiter1D x_c h uBar α uCold pts u) x) = h * uBar :=
  tvbLimiter1D_conserves_mean hh (ppLimiter1D_conserves_mean_of_ge pts hh havg hmean)

/-- `tvbLimiter1D` preserves constant functions identically. -/
theorem tvbLimiter1D_const (M θ x_c h uBarL uBar uBarR x : ℝ) :
    tvbLimiter1D M θ x_c h uBarL uBar uBarR (fun _ ↦ uBar) x = uBar := by simp [tvbLimiter1D_def]

/-- Linear exactness of `tvbLimiter1D` when the linear cell deviations are unmodified by
`tvbMinmod4`. -/
theorem tvbLimiter1D_linear_unmodified_eq {M θ x_c h uBarL uBar uBarR α : ℝ} (hh : h ≠ 0)
    (hunmod : tvbMinmod4 M h (α / 2) ((θ / 2) * (uBar - uBarL)) ((θ / 2) * (uBarR - uBar))
      ((1 / 4) * (uBarR - uBarL)) = α / 2) (x : ℝ) :
    tvbLimiter1D M θ x_c h uBarL uBar uBarR (fun t ↦ uBar + α * ((t - x_c) / h)) x =
      uBar + α * ((x - x_c) / h) := by
  have hdL : uBar - (uBar + α * (((x_c - h / 2) - x_c) / h)) = α / 2 := by
    field_simp [hh]; ring
  have hdR : (uBar + α * (((x_c + h / 2) - x_c) / h)) - uBar = α / 2 := by
    field_simp [hh]; ring
  rw [tvbLimiter1D_def]; dsimp only; rw [hdL, hdR, hunmod]; simp

/-- Unconditional affine exactness of `tvbLimiter1D` for $\theta \ge 1$ on an affine grid state
$(\bar{u} - \alpha, \bar{u}, \bar{u} + \alpha)$, explaining the parameter choice $\theta = 1.5$ and
$\frac{1}{4}(\bar{u}_{j+1} - \bar{u}_{j-1})$. -/
theorem tvbLimiter1D_affine_exact {M θ x_c h uBar α : ℝ} (hh : h ≠ 0) (hθ : 1 ≤ θ) (x : ℝ) :
    tvbLimiter1D M θ x_c h (uBar - α) uBar (uBar + α)
      (fun t ↦ uBar + α * ((t - x_c) / h)) x = uBar + α * ((x - x_c) / h) := by
  have hunmod : ∀ s ≥ (0 : ℝ),
      tvbMinmod4 M h (s / 2) ((θ / 2) * s) ((θ / 2) * s) ((1 / 4) * (2 * s)) = s / 2 := by
    intro s hs
    rw [tvbMinmod4_def]; split_ifs
    · rfl
    · rcases eq_or_lt_of_le hs with rfl | hsp
      · simp
      · have hθp : 0 < θ / 2 := by linarith
        have hb : 0 < (s / 2) * ((θ / 2) * s) := mul_pos (by linarith) (mul_pos hθp hsp)
        have hd : 0 < (s / 2) * ((1 / 4) * (2 * s)) := mul_pos (by linarith) (by linarith)
        have habs : |s / 2| ≤ |(θ / 2) * s| := by
          rw [abs_of_pos (by linarith : 0 < s / 2), abs_of_pos (mul_pos hθp hsp)]
          nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ θ / 2) hsp.le]
        rw [minmod4_eq_sign]
        simp only [hb, hd, and_self, ↓reduceIte, Real.sign_of_pos (by linarith : 0 < s / 2),
          one_mul]
        rw [show (1 / 4 : ℝ) * (2 * s) = s / 2 by ring,
          min_eq_left (le_min habs (le_min habs le_rfl)), abs_of_pos (by linarith : 0 < s / 2)]
  refine tvbLimiter1D_linear_unmodified_eq hh ?_ x
  rw [show uBar - (uBar - α) = α by ring, show (uBar + α) - uBar = α by ring,
    show (uBar + α) - (uBar - α) = 2 * α by ring]
  rcases le_or_gt 0 α with hα | hα
  · exact hunmod α hα
  · have hneg := tvbMinmod4_neg M h ((-α) / 2) ((θ / 2) * (-α)) ((θ / 2) * (-α))
      ((1 / 4) * (2 * (-α)))
    rw [hunmod (-α) (by linarith)] at hneg
    have h' : tvbMinmod4 M h (α / 2) ((θ / 2) * α) ((θ / 2) * α) ((1 / 4) * (2 * α)) =
        -((-α) / 2) := by convert hneg using 2 <;> ring
    linarith

/-- Witness separating the deviation-based troubled-cell test from comparing modified deviations
against raw endpoint values: on the smooth quadratic $u(x) = 1 + x^2 - 1/12$ on $[-1/2, 1/2]$ with
$\bar{u} = 1$, $M = 1$, $h = 1$, both deviations equal $-1/6$ and $1/6$ (within $M h^2 = 1$), so
`tvbMinmod4` leaves them unmodified and `tvbLimiter1D` preserves $u$, whereas the modified
deviation $-1/6$ differs from the raw endpoint value $u(-1/2) = 7/6$. -/
theorem tvbLimiter1D_literal_troubled_witness :
    let u : ℝ → ℝ := fun x ↦ 1 + (x ^ 2 - 1 / 12)
    let dL : ℝ := 1 - u (0 - 1 / 2)
    let dLMod := tvbMinmod4 1 1 dL ((3 / 4) * (1 - 1)) ((3 / 4) * (1 - 1)) ((1 / 4) * (1 - 1))
    dLMod = dL ∧ dLMod ≠ u (0 - 1 / 2) ∧ tvbLimiter1D 1 (3 / 2) 0 1 1 1 1 u 0 = u 0 := by
  let u : ℝ → ℝ := fun x ↦ 1 + (x ^ 2 - 1 / 12)
  have hdL : (1 : ℝ) - u (0 - 1 / 2) = -1 / 6 := by dsimp [u]; norm_num
  have hdR : u (0 + 1 / 2) - 1 = 1 / 6 := by dsimp [u]; norm_num
  have hmod : tvbMinmod4 1 1 (-1 / 6) 0 0 0 = -1 / 6 :=
    tvbMinmod4_eq_self_of_abs_le (by norm_num) 0 0 0
  have hmodR : tvbMinmod4 1 1 (1 / 6) 0 0 0 = 1 / 6 :=
    tvbMinmod4_eq_self_of_abs_le (by norm_num) 0 0 0
  have h0a : ((3 / 4 : ℝ) * (1 - 1)) = 0 := by norm_num
  have h0b : ((1 / 4 : ℝ) * (1 - 1)) = 0 := by norm_num
  have h0c : (((3 / 2 : ℝ) / 2) * (1 - 1)) = 0 := by norm_num
  refine ⟨by dsimp only; rw [hdL, h0a, h0b, hmod],
    by dsimp only; rw [hdL, h0a, h0b, hmod]; dsimp [u]; norm_num, ?_⟩
  rw [tvbLimiter1D_def]; dsimp only; rw [hdL, hdR, h0c, h0b, hmod, hmodR]; simp

/-- 2D generalized TVB limiter combining directional 1D TVB limiters along $x = x_c$ ($w^1(y)$) and
$y = y_c$ ($w^2(x)$) via $w^1(y) + w^2(x) - \bar{u}_{i,j}$. -/
noncomputable def tvbLimiter2D (M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN : ℝ)
    (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  let bY := (θ / 2) * (uBar - uBarS); let cY := (θ / 2) * (uBarN - uBar)
  let dY := (1 / 4) * (uBarN - uBarS)
  let dBot := uBar - u x_c (y_c - hy / 2); let dTop := u x_c (y_c + hy / 2) - uBar
  let dBotMod := tvbMinmod4 M hTvb dBot bY cY dY
  let dTopMod := tvbMinmod4 M hTvb dTop bY cY dY
  let troubledY := dBotMod ≠ dBot ∨ dTopMod ≠ dTop
  let w1 := if troubledY then uBar + (dTopMod + dBotMod) * ((y - y_c) / hy) else u x_c y
  let bX := (θ / 2) * (uBar - uBarW); let cX := (θ / 2) * (uBarE - uBar)
  let dX := (1 / 4) * (uBarE - uBarW)
  let dLeft := uBar - u (x_c - hx / 2) y_c; let dRight := u (x_c + hx / 2) y_c - uBar
  let dLeftMod := tvbMinmod4 M hTvb dLeft bX cX dX
  let dRightMod := tvbMinmod4 M hTvb dRight bX cX dX
  let troubledX := dLeftMod ≠ dLeft ∨ dRightMod ≠ dRight
  let w2 := if troubledX then uBar + (dRightMod + dLeftMod) * ((x - x_c) / hx) else u x y_c
  if troubledY ∨ troubledX then w1 + w2 - uBar else u x y

/-- Definitional unfolding of `tvbLimiter2D`. -/
theorem tvbLimiter2D_def (M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN : ℝ)
    (u : ℝ → ℝ → ℝ) (x y : ℝ) :
    tvbLimiter2D M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN u x y =
      let bY := (θ / 2) * (uBar - uBarS); let cY := (θ / 2) * (uBarN - uBar)
      let dY := (1 / 4) * (uBarN - uBarS)
      let dBot := uBar - u x_c (y_c - hy / 2); let dTop := u x_c (y_c + hy / 2) - uBar
      let dBotMod := tvbMinmod4 M hTvb dBot bY cY dY
      let dTopMod := tvbMinmod4 M hTvb dTop bY cY dY
      let troubledY := dBotMod ≠ dBot ∨ dTopMod ≠ dTop
      let w1 := if troubledY then uBar + (dTopMod + dBotMod) * ((y - y_c) / hy) else u x_c y
      let bX := (θ / 2) * (uBar - uBarW); let cX := (θ / 2) * (uBarE - uBar)
      let dX := (1 / 4) * (uBarE - uBarW)
      let dLeft := uBar - u (x_c - hx / 2) y_c; let dRight := u (x_c + hx / 2) y_c - uBar
      let dLeftMod := tvbMinmod4 M hTvb dLeft bX cX dX
      let dRightMod := tvbMinmod4 M hTvb dRight bX cX dX
      let troubledX := dLeftMod ≠ dLeft ∨ dRightMod ≠ dRight
      let w2 := if troubledX then uBar + (dRightMod + dLeftMod) * ((x - x_c) / hx) else u x y_c
      if troubledY ∨ troubledX then w1 + w2 - uBar else u x y := by
  rfl

/-- `tvbLimiter2D` preserves constant functions identically. -/
theorem tvbLimiter2D_const (M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN x y : ℝ) :
    tvbLimiter2D M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN (fun _ _ ↦ uBar) x y =
      uBar := by simp [tvbLimiter2D_def]

/-- Exact 2D cell-average conservation for `tvbLimiter2D` whenever `u` and its centerline slices
$u(x_c, \cdot)$ and $u(\cdot, y_c)$ have cell average $\bar{u}$ (and $u(x_c, \cdot)$ is
interval-integrable). -/
theorem tvbLimiter2D_conserves_mean {M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN : ℝ}
    {u : ℝ → ℝ → ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (hintY : IntervalIntegrable (fun y ↦ u x_c y) volume (y_c - hy / 2) (y_c + hy / 2))
    (hmean : (∫ x in (x_c - hx / 2)..(x_c + hx / 2),
      ∫ y in (y_c - hy / 2)..(y_c + hy / 2), u x y) = hx * hy * uBar)
    (hsliceY : (∫ y in (y_c - hy / 2)..(y_c + hy / 2), u x_c y) = hy * uBar)
    (hsliceX : (∫ x in (x_c - hx / 2)..(x_c + hx / 2), u x y_c) = hx * uBar) :
    (∫ x in (x_c - hx / 2)..(x_c + hx / 2), ∫ y in (y_c - hy / 2)..(y_c + hy / 2),
      tvbLimiter2D M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN u x y) =
      hx * hy * uBar := by
  let dBot := uBar - u x_c (y_c - hy / 2); let dTop := u x_c (y_c + hy / 2) - uBar
  let dBotMod := tvbMinmod4 M hTvb dBot ((θ / 2) * (uBar - uBarS)) ((θ / 2) * (uBarN - uBar))
    ((1 / 4) * (uBarN - uBarS))
  let dTopMod := tvbMinmod4 M hTvb dTop ((θ / 2) * (uBar - uBarS)) ((θ / 2) * (uBarN - uBar))
    ((1 / 4) * (uBarN - uBarS))
  let dLeft := uBar - u (x_c - hx / 2) y_c; let dRight := u (x_c + hx / 2) y_c - uBar
  let dLeftMod := tvbMinmod4 M hTvb dLeft ((θ / 2) * (uBar - uBarW)) ((θ / 2) * (uBarE - uBar))
    ((1 / 4) * (uBarE - uBarW))
  let dRightMod := tvbMinmod4 M hTvb dRight ((θ / 2) * (uBar - uBarW))
    ((θ / 2) * (uBarE - uBar)) ((1 / 4) * (uBarE - uBarW))
  simp_rw [tvbLimiter2D_def]
  change (∫ x in (x_c - hx / 2)..(x_c + hx / 2), ∫ y in (y_c - hy / 2)..(y_c + hy / 2),
    if (dBotMod ≠ dBot ∨ dTopMod ≠ dTop) ∨ (dLeftMod ≠ dLeft ∨ dRightMod ≠ dRight) then
      (if dBotMod ≠ dBot ∨ dTopMod ≠ dTop then uBar + (dTopMod + dBotMod) * ((y - y_c) / hy)
        else u x_c y) +
      (if dLeftMod ≠ dLeft ∨ dRightMod ≠ dRight then
        uBar + (dRightMod + dLeftMod) * ((x - x_c) / hx) else u x y_c) - uBar
    else u x y) = hx * hy * uBar
  by_cases hY : dBotMod ≠ dBot ∨ dTopMod ≠ dTop <;>
    by_cases hX : dLeftMod ≠ dLeft ∨ dRightMod ≠ dRight
  · simp only [hY, hX, or_self, ↓reduceIte]
    simp_rw [show ∀ x y : ℝ, uBar + (dTopMod + dBotMod) * ((y - y_c) / hy) +
        (uBar + (dRightMod + dLeftMod) * ((x - x_c) / hx)) - uBar =
      uBar + (dRightMod + dLeftMod) * ((x - x_c) / hx) +
        (dTopMod + dBotMod) * ((y - y_c) / hy) by intro x y; ring]
    exact tvb_intervalIntegral_bilinear_centered x_c y_c hx hy uBar _ _ hhx.ne' hhy.ne'
  · simp only [hY, hX, or_false, ↓reduceIte]
    have hinner : ∀ x : ℝ, (∫ y in (y_c - hy / 2)..(y_c + hy / 2),
          uBar + (dTopMod + dBotMod) * ((y - y_c) / hy) + u x y_c - uBar) =
          hy * u x y_c := fun x ↦ by
      simp_rw [show ∀ y : ℝ, uBar + (dTopMod + dBotMod) * ((y - y_c) / hy) + u x y_c - uBar =
          u x y_c + (dTopMod + dBotMod) * ((y - y_c) / hy) by intro y; ring]
      exact tvb_intervalIntegral_linear_centered y_c hy (u x y_c) (dTopMod + dBotMod) hhy.ne'
    simp_rw [hinner]; rw [intervalIntegral.integral_const_mul, hsliceX]; ring
  · simp only [hY, hX, false_or, ↓reduceIte]
    have hinner : ∀ x : ℝ, (∫ y in (y_c - hy / 2)..(y_c + hy / 2),
          u x_c y + (uBar + (dRightMod + dLeftMod) * ((x - x_c) / hx)) - uBar) =
          hy * (uBar + (dRightMod + dLeftMod) * ((x - x_c) / hx)) := fun x ↦ by
      simp_rw [show ∀ y : ℝ,
          u x_c y + (uBar + (dRightMod + dLeftMod) * ((x - x_c) / hx)) - uBar =
          u x_c y + (dRightMod + dLeftMod) * ((x - x_c) / hx) by intro y; ring]
      rw [intervalIntegral.integral_add hintY intervalIntegrable_const, hsliceY,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul,
      tvb_intervalIntegral_linear_centered x_c hx uBar (dRightMod + dLeftMod) hhx.ne']; ring
  · simp only [hY, hX, or_self, ↓reduceIte]; exact hmean

/-- Exact 2D cell-average conservation for `tvbLimiter2D` on any bilinear polynomial
$u(x, y) = \bar{u} + \alpha_1 \psi_x + \alpha_2 \psi_y + \alpha_{12} \psi_x \psi_y \in
\mathcal{Q}^1$. -/
theorem tvbLimiter2D_q1_conserves_mean
    {M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN α₁ α₂ α₁₂ : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) :
    let u : ℝ → ℝ → ℝ := fun x y ↦
      uBar + α₁ * ((x - x_c) / hx) + α₂ * ((y - y_c) / hy) +
        α₁₂ * ((x - x_c) / hx) * ((y - y_c) / hy)
    (∫ x in (x_c - hx / 2)..(x_c + hx / 2), ∫ y in (y_c - hy / 2)..(y_c + hy / 2),
      tvbLimiter2D M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN u x y) =
      hx * hy * uBar := by
  let u : ℝ → ℝ → ℝ := fun x y ↦
    uBar + α₁ * ((x - x_c) / hx) + α₂ * ((y - y_c) / hy) +
      α₁₂ * ((x - x_c) / hx) * ((y - y_c) / hy)
  have hintY : IntervalIntegrable (fun y ↦ u x_c y) volume (y_c - hy / 2) (y_c + hy / 2) :=
    Continuous.intervalIntegrable (by dsimp [u]; fun_prop) _ _
  have hsliceY : (∫ y in (y_c - hy / 2)..(y_c + hy / 2), u x_c y) = hy * uBar := by
    simp_rw [show ∀ y : ℝ, u x_c y = uBar + α₂ * ((y - y_c) / hy) by intro y; dsimp [u]; ring]
    exact tvb_intervalIntegral_linear_centered y_c hy uBar α₂ hhy.ne'
  have hsliceX : (∫ x in (x_c - hx / 2)..(x_c + hx / 2), u x y_c) = hx * uBar := by
    simp_rw [show ∀ x : ℝ, u x y_c = uBar + α₁ * ((x - x_c) / hx) by intro x; dsimp [u]; ring]
    exact tvb_intervalIntegral_linear_centered x_c hx uBar α₁ hhx.ne'
  have hmean : (∫ x in (x_c - hx / 2)..(x_c + hx / 2),
      ∫ y in (y_c - hy / 2)..(y_c + hy / 2), u x y) = hx * hy * uBar := by
    have hinner : ∀ x, (∫ y in (y_c - hy / 2)..(y_c + hy / 2), u x y) =
        hy * uBar + (hy * α₁) * ((x - x_c) / hx) := fun x ↦ by
      simp_rw [show ∀ y : ℝ, u x y = (uBar + α₁ * ((x - x_c) / hx)) +
        (α₂ + α₁₂ * ((x - x_c) / hx)) * ((y - y_c) / hy) by intro y; dsimp [u]; ring]
      rw [tvb_intervalIntegral_linear_centered y_c hy _ _ hhy.ne']; ring
    simp_rw [hinner, tvb_intervalIntegral_linear_centered x_c hx (hy * uBar) (hy * α₁) hhx.ne']
    ring
  exact tvbLimiter2D_conserves_mean hhx hhy hintY hmean hsliceY hsliceX

/-- Bilinear exactness of `tvbLimiter2D` on a $\mathcal{P}^1$ state when directional deviations are
unmodified by `tvbMinmod4`. -/
theorem tvbLimiter2D_bilinear_unmodified_eq
    {M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN α₁ α₂ : ℝ} (hhx : hx ≠ 0) (hhy : hy ≠ 0)
    (hunmodY : tvbMinmod4 M hTvb (α₂ / 2) ((θ / 2) * (uBar - uBarS))
      ((θ / 2) * (uBarN - uBar)) ((1 / 4) * (uBarN - uBarS)) = α₂ / 2)
    (hunmodX : tvbMinmod4 M hTvb (α₁ / 2) ((θ / 2) * (uBar - uBarW))
      ((θ / 2) * (uBarE - uBar)) ((1 / 4) * (uBarE - uBarW)) = α₁ / 2)
    (x y : ℝ) :
    tvbLimiter2D M θ hTvb x_c y_c hx hy uBar uBarW uBarE uBarS uBarN
      (fun s t ↦ uBar + α₁ * ((s - x_c) / hx) + α₂ * ((t - y_c) / hy)) x y =
      uBar + α₁ * ((x - x_c) / hx) + α₂ * ((y - y_c) / hy) := by
  have hdBot :
      uBar - (uBar + α₁ * ((x_c - x_c) / hx) + α₂ * (((y_c - hy / 2) - y_c) / hy)) =
      α₂ / 2 := by field_simp [hhy]; ring
  have hdTop :
      (uBar + α₁ * ((x_c - x_c) / hx) + α₂ * (((y_c + hy / 2) - y_c) / hy)) - uBar =
      α₂ / 2 := by field_simp [hhy]; ring
  have hdLeft :
      uBar - (uBar + α₁ * (((x_c - hx / 2) - x_c) / hx) + α₂ * ((y_c - y_c) / hy)) =
      α₁ / 2 := by field_simp [hhx]; ring
  have hdRight :
      (uBar + α₁ * (((x_c + hx / 2) - x_c) / hx) + α₂ * ((y_c - y_c) / hy)) - uBar =
      α₁ / 2 := by field_simp [hhx]; ring
  rw [tvbLimiter2D_def]; dsimp only; rw [hdBot, hdTop, hdLeft, hdRight, hunmodY, hunmodX]; simp

/-- Witness showing that for a $\mathcal{Q}^2$ polynomial $u(x, y) = y^2 - 1/12$ on
$[-1/2, 1/2]^2$ ($\bar{u} = 0$) flagged as troubled only in $y$, the literal 2D formula
$w^1(y) + w^2(x) - \bar{u}$ alters the 2D cell integral from $0$ to $-1/12$. -/
theorem tvbLimiter2D_q2_nonconservative_witness :
    (∫ _x in ((-1 : ℝ) / 2)..(1 / 2 : ℝ),
      ∫ y in ((-1 : ℝ) / 2)..(1 / 2 : ℝ), y ^ 2 - 1 / 12) = 0 ∧
      (∫ x in ((-1 : ℝ) / 2)..(1 / 2 : ℝ), ∫ y in ((-1 : ℝ) / 2)..(1 / 2 : ℝ),
        tvbLimiter2D (1 / 10) (3 / 2) 1 0 0 1 1 0 0 0 0 0
          (fun _ y ↦ y ^ 2 - 1 / 12) x y) = -1 / 12 := by
  let u : ℝ → ℝ → ℝ := fun _ y ↦ y ^ 2 - 1 / 12
  have hu_int : (∫ y in ((-1 : ℝ) / 2)..(1 / 2 : ℝ), y ^ 2 - 1 / 12) = 0 := by
    have hd : ∀ y ∈ Set.uIcc ((-1 : ℝ) / 2) (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ ↦ t * (t * t) / 3 - t / 12) (y ^ 2 - 1 / 12) y := fun y _ ↦ by
      have hi := hasDerivAt_id y
      exact (((hi.fun_mul (hi.fun_mul hi)).div_const 3).sub (hi.div_const 12)).congr_deriv
        (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]; norm_num
  have hu_2d : (∫ _x in ((-1 : ℝ) / 2)..(1 / 2 : ℝ),
      ∫ y in ((-1 : ℝ) / 2)..(1 / 2 : ℝ), y ^ 2 - 1 / 12) = 0 := by
    simp_rw [hu_int, intervalIntegral.integral_zero]
  have hdBot : (0 : ℝ) - u 0 (0 - 1 / 2) = -1 / 6 := by dsimp [u]; norm_num
  have hdTop : u 0 (0 + 1 / 2) - 0 = 1 / 6 := by dsimp [u]; norm_num
  have hdLeft : (0 : ℝ) - u (0 - 1 / 2) 0 = 1 / 12 := by dsimp [u]; norm_num
  have hdRight : u (0 + 1 / 2) 0 - 0 = -1 / 12 := by dsimp [u]; norm_num
  have hmBot : tvbMinmod4 (1 / 10) 1 (-1 / 6) 0 0 0 = 0 := by
    rw [tvbMinmod4_def]; split_ifs <;> [norm_num at *; (rw [minmod4_eq_sign]; norm_num)]
  have hmTop : tvbMinmod4 (1 / 10) 1 (1 / 6) 0 0 0 = 0 := by
    rw [tvbMinmod4_def]; split_ifs <;> [norm_num at *; (rw [minmod4_eq_sign]; norm_num)]
  have hmLeft : tvbMinmod4 (1 / 10) 1 (1 / 12) 0 0 0 = 1 / 12 :=
    tvbMinmod4_eq_self_of_abs_le (by norm_num) 0 0 0
  have hmRight : tvbMinmod4 (1 / 10) 1 (-1 / 12) 0 0 0 = -1 / 12 :=
    tvbMinmod4_eq_self_of_abs_le (by norm_num) 0 0 0
  have hval : ∀ x y : ℝ,
      tvbLimiter2D (1 / 10) (3 / 2) 1 0 0 1 1 0 0 0 0 0 (fun _ y ↦ y ^ 2 - 1 / 12) x y =
        -1 / 12 := fun x y ↦ by
    change tvbLimiter2D (1 / 10) (3 / 2) 1 0 0 1 1 0 0 0 0 0 u x y = -1 / 12
    rw [tvbLimiter2D_def]; dsimp only
    have h0 : ((3 / 2 : ℝ) / 2) * (0 - 0) = 0 := by norm_num
    have h1 : (1 / 4 : ℝ) * (0 - 0) = 0 := by norm_num
    rw [h0, h1, hdBot, hdTop, hdLeft, hdRight, hmBot, hmTop, hmLeft, hmRight]
    split_ifs <;> norm_num [u] at *
  refine ⟨hu_2d, ?_⟩
  simp_rw [hval, intervalIntegral.integral_const, smul_eq_mul]; norm_num

end TVBLimiters

end Papers.arxiv_2401_15941
