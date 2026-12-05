module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Mark Spivakovsky, Serge
   Tabachnikov, "Cusps of caustics by reflection in ellipses", arXiv:2406.11074,
   https://arxiv.org/abs/2406.11074, DOI: https://doi.org/10.1112/jlms.70033. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Circle Billiard Twist Angle, Inflection Algebra, and 3-Jet Non-Degeneracy

Pure algebraic, analytic, and 3-jet calculus core of Sections 4.2 and 4.3 of *Cusps of caustics by
reflection in ellipses* (`main.tex`), formalized independently of
geometric caustic interfaces for direct bridging to the circular billiard map and ordinary cusps.

## Main declarations

* **Twist angle and derivatives**: `Papers.arxiv_2406_11074.circleTwistAngle`,
  `Papers.arxiv_2406_11074.analyticAt_circleTwistAngle`,
  `Papers.arxiv_2406_11074.contDiffOn_circleTwistAngle`,
  `Papers.arxiv_2406_11074.hasDerivAt_circleTwistAngle`,
  `Papers.arxiv_2406_11074.deriv_circleTwistAngle`,
  `Papers.arxiv_2406_11074.deriv_deriv_circleTwistAngle`,
  `Papers.arxiv_2406_11074.deriv_deriv_circleTwistAngle_eq_rpow`,
  `Papers.arxiv_2406_11074.deriv_deriv_deriv_circleTwistAngle`,
  `Papers.arxiv_2406_11074.deriv_deriv_deriv_circleTwistAngle_zero`,
  `Papers.arxiv_2406_11074.deriv_deriv_deriv_circleTwistAngle_comp_sin_zero`.
* **Inflection factorization and uniqueness**: `Papers.arxiv_2406_11074.circleInflectionQuad`,
  `Papers.arxiv_2406_11074.circleInflectionQuad_discriminant`,
  `Papers.arxiv_2406_11074.circleInflectionQuad_pos_of_two_le`,
  `Papers.arxiv_2406_11074.circleInflectionQuad_ne_zero`,
  `Papers.arxiv_2406_11074.circle_inflection_eq_iff_factorized`,
  `Papers.arxiv_2406_11074.no_other_solutions_circle_inflection`,
  `Papers.arxiv_2406_11074.pencilSupport`,
  `Papers.arxiv_2406_11074.circleInflectionRes`,
  `Papers.arxiv_2406_11074.circleInflectionRes_eq_zero_iff`,
  `Papers.arxiv_2406_11074.circleInflectionRes_polar_eq_zero_iff`.
* **Wronskian derivatives and 3-jet reparametrizations**:
  `Papers.arxiv_2406_11074.circlePencilTwistAngle`,
  `Papers.arxiv_2406_11074.circlePencilWronskian`,
  `Papers.arxiv_2406_11074.circlePencilWronskian_eq_circleInflectionRes`,
  `Papers.arxiv_2406_11074.deriv_circlePencilWronskian_zero`,
  `Papers.arxiv_2406_11074.deriv_circlePencilWronskian_pi`,
  `Papers.arxiv_2406_11074.deriv_circlePencilWronskian_pi_div_two`,
  `Papers.arxiv_2406_11074.deriv_circlePencilWronskian_neg_pi_div_two` (with `*_ne_zero`
  corollaries and
  general rotated `Papers.arxiv_2406_11074.deriv_circlePencilWronskian_polar_ne_zero`),
  `Papers.arxiv_2406_11074.circleJet_zero_nonvertical_reparam`,
  `Papers.arxiv_2406_11074.circleJet_zero_nonvertical_mismatch`,
  `Papers.arxiv_2406_11074.circleJet_zero_vertical_reparam`,
  `Papers.arxiv_2406_11074.circleJet_pi_div_two_reparam`.

## Source correspondence

Corresponds to `main.tex`, Section 4:
* `\label{lemma:pencil}` / `\label{eq:line}`: `Papers.arxiv_2406_11074.pencilSupport`,
  `Papers.arxiv_2406_11074.pencilSupport_polar`.
* `\label{eq:abn}`: `Papers.arxiv_2406_11074.circle_inflection_eq_iff_factorized`,
  `Papers.arxiv_2406_11074.no_other_solutions_circle_inflection`.
* `\label{eq:quad}`: `Papers.arxiv_2406_11074.circleInflectionQuad`,
  `Papers.arxiv_2406_11074.circleInflectionQuad_discriminant`,
  `Papers.arxiv_2406_11074.circleInflectionQuad_ne_zero`.
* `\label{eq:jinf}`, `\label{eq:jet6}`:
  `Papers.arxiv_2406_11074.deriv_deriv_deriv_circleTwistAngle_comp_sin_zero`,
  `Papers.arxiv_2406_11074.deriv_circlePencilWronskian_zero`,
  `Papers.arxiv_2406_11074.deriv_circlePencilWronskian_pi`,
  `Papers.arxiv_2406_11074.deriv_circlePencilWronskian_pi_div_two`,
  `Papers.arxiv_2406_11074.deriv_circlePencilWronskian_neg_pi_div_two`,
  `Papers.arxiv_2406_11074.circleJet_zero_nonvertical_reparam`,
  `Papers.arxiv_2406_11074.circleJet_zero_nonvertical_mismatch`,
  `Papers.arxiv_2406_11074.circleJet_zero_vertical_reparam`,
  `Papers.arxiv_2406_11074.circleJet_pi_div_two_reparam`.

## Formalization Notes

In `main.tex` Section 4.3 (line 771), the prose writes
$p = a \cos \alpha$ for $O = (a, 0)$, whereas Lemma `\ref{lemma:pencil}` (`\eqref{eq:line}`),
the expansion at $r_0 = (0, 0)$ ($p(\varepsilon) = a\varepsilon - \frac{a}{6}\varepsilon^3$),
and the expansion at $r_0 = (\pi/2, a)$ ($p = a\sin\alpha$) all use $p(\alpha) = a\sin\alpha$.
This module consistently uses `pencilSupport a 0 α = a * Real.sin α`.
-/

@[expose] public section

open scoped ContDiff

namespace Papers.arxiv_2406_11074

/-! ### 1. Circle billiard twist angle and derivatives -/

section TwistAngle

/-- Circle billiard twist angle $\phi_n(p) = 2 n \arccos p$ for $n$ reflections inside the unit
circle in signed-distance coordinates $(\alpha, p)$. -/
noncomputable def circleTwistAngle (n : ℕ) (p : ℝ) : ℝ :=
  2 * (n : ℝ) * Real.arccos p

/-- Definitional unfolding of `Papers.arxiv_2406_11074.circleTwistAngle`. -/
theorem circleTwistAngle_def (n : ℕ) (p : ℝ) :
    circleTwistAngle n p = 2 * (n : ℝ) * Real.arccos p :=
  rfl

@[simp, grind =]
theorem circleTwistAngle_zero_left (p : ℝ) : circleTwistAngle 0 p = 0 := by
  simp [circleTwistAngle]

@[simp, grind =]
theorem circleTwistAngle_zero_right (n : ℕ) : circleTwistAngle n 0 = (n : ℝ) * Real.pi := by
  rw [circleTwistAngle, Real.arccos_zero]
  ring

@[simp, grind =]
theorem circleTwistAngle_one (n : ℕ) : circleTwistAngle n 1 = 0 := by
  simp [circleTwistAngle]

@[simp, grind =]
theorem circleTwistAngle_neg_one (n : ℕ) : circleTwistAngle n (-1) = 2 * (n : ℝ) * Real.pi := by
  simp [circleTwistAngle]

private theorem one_sub_sq_pos_of_abs_lt_one {p : ℝ} (hp : |p| < 1) : 0 < 1 - p ^ 2 := by
  nlinarith [abs_lt.mp hp]

private theorem rpow_three_halves_eq_mul_sqrt {u : ℝ} (hu : 0 ≤ u) :
    u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
  rw [show (3 : ℝ) / 2 = (1 : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add' hu (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- Real analyticity of `circleTwistAngle n` at any $p$ with $|p| < 1$. -/
theorem analyticAt_circleTwistAngle (n : ℕ) {p : ℝ} (hp : |p| < 1) :
    AnalyticAt ℝ (circleTwistAngle n) p := by
  have hlt := abs_lt.mp hp
  exact (contDiffAt_const.mul (Real.contDiffAt_arccos (by linarith) (by linarith))).analyticAt

/-- Smoothness ($C^\infty$) of `circleTwistAngle n` on the open interval $(-1, 1)$. -/
theorem contDiffOn_circleTwistAngle (n : ℕ) :
    ContDiffOn ℝ ∞ (circleTwistAngle n) (Set.Ioo (-1) 1) := fun p hp ↦
  (contDiffAt_const.mul
    (Real.contDiffAt_arccos (by linarith [hp.1]) (by linarith [hp.2]))).contDiffWithinAt

/-- Exact first derivative of `circleTwistAngle n` at $|p| < 1$. -/
theorem hasDerivAt_circleTwistAngle (n : ℕ) {p : ℝ} (hp : |p| < 1) :
    HasDerivAt (circleTwistAngle n) (-2 * (n : ℝ) / Real.sqrt (1 - p ^ 2)) p := by
  have hlt := abs_lt.mp hp
  have h := (Real.hasDerivAt_arccos (by linarith) (by linarith)).const_mul (2 * (n : ℝ))
  have heq : 2 * (n : ℝ) * -(1 / Real.sqrt (1 - p ^ 2)) = -2 * (n : ℝ) / Real.sqrt (1 - p ^ 2) := by
    ring
  rwa [heq] at h

/-- Closed-form first derivative $\phi_n'(p) = -2n / \sqrt{1 - p^2}$ on $|p| < 1$. -/
theorem deriv_circleTwistAngle (n : ℕ) {p : ℝ} (hp : |p| < 1) :
    deriv (circleTwistAngle n) p = -2 * (n : ℝ) / Real.sqrt (1 - p ^ 2) :=
  (hasDerivAt_circleTwistAngle n hp).deriv

private theorem hasDerivAt_one_sub_sq_sqrt {p : ℝ} (hp : |p| < 1) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2)) (-p / Real.sqrt (1 - p ^ 2)) p := by
  have hu : 0 < 1 - p ^ 2 := one_sub_sq_pos_of_abs_lt_one hp
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * p) p := by
    convert (hasDerivAt_pow 2 p).const_sub (1 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ ((1 : ℝ) / 2))
      ((1 / 2 : ℝ) * (1 - p ^ 2) ^ ((1 : ℝ) / 2 - 1) * (-2 * p)) p := by
    have hr := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2) (Or.inl hu.ne')).comp p h1
    exact hr
  rw [funext fun x ↦ Real.sqrt_eq_rpow (1 - x ^ 2)]
  have hpow : (1 - p ^ 2) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (1 - p ^ 2))⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hu.le, Real.sqrt_eq_rpow]
  have hval : (1 / 2 : ℝ) * (1 - p ^ 2) ^ ((1 : ℝ) / 2 - 1) * (-2 * p) =
      -p / Real.sqrt (1 - p ^ 2) := by rw [hpow]; ring
  rwa [hval] at h2

/-- Exact second derivative of `circleTwistAngle n` at $|p| < 1$ written with
$(1 - p^2)\sqrt{1 - p^2}$. -/
theorem hasDerivAt_deriv_circleTwistAngle (n : ℕ) {p : ℝ} (hp : |p| < 1) :
    HasDerivAt (deriv (circleTwistAngle n))
      (-2 * (n : ℝ) * p / ((1 - p ^ 2) * Real.sqrt (1 - p ^ 2))) p := by
  have hu : 0 < 1 - p ^ 2 := one_sub_sq_pos_of_abs_lt_one hp
  have hsq : Real.sqrt (1 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have h1 := (hasDerivAt_const p (-2 * (n : ℝ))).div (hasDerivAt_one_sub_sq_sqrt hp) hsq
  have hval : (0 * Real.sqrt (1 - p ^ 2) - (-2 * (n : ℝ)) * (-p / Real.sqrt (1 - p ^ 2))) /
      (Real.sqrt (1 - p ^ 2)) ^ 2 =
      -2 * (n : ℝ) * p / ((1 - p ^ 2) * Real.sqrt (1 - p ^ 2)) := by
    rw [Real.sq_sqrt hu.le]; field_simp [hsq, hu.ne']; ring
  have hev : deriv (circleTwistAngle n) =ᶠ[nhds p]
      fun x : ℝ ↦ -2 * (n : ℝ) / Real.sqrt (1 - x ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hp)] with x hx
    exact deriv_circleTwistAngle n (abs_lt.mpr hx)
  exact (hval ▸ h1).congr_of_eventuallyEq hev

/-- Closed-form second derivative
$\phi_n''(p) = -2 n p / ((1 - p^2)\sqrt{1 - p^2})$ for $|p| < 1$. -/
theorem deriv_deriv_circleTwistAngle (n : ℕ) {p : ℝ} (hp : |p| < 1) :
    deriv (deriv (circleTwistAngle n)) p =
      -2 * (n : ℝ) * p / ((1 - p ^ 2) * Real.sqrt (1 - p ^ 2)) :=
  (hasDerivAt_deriv_circleTwistAngle n hp).deriv

/-- Closed-form second derivative
$\phi_n''(p) = -2 n p / (1 - p^2)^{3/2}$ for $|p| < 1$. -/
theorem deriv_deriv_circleTwistAngle_eq_rpow (n : ℕ) {p : ℝ} (hp : |p| < 1) :
    deriv (deriv (circleTwistAngle n)) p =
      -2 * (n : ℝ) * p / (1 - p ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [deriv_deriv_circleTwistAngle n hp,
    rpow_three_halves_eq_mul_sqrt (one_sub_sq_pos_of_abs_lt_one hp).le]

/-- Exact third derivative of `circleTwistAngle n` at $|p| < 1$. -/
theorem hasDerivAt_deriv_deriv_circleTwistAngle (n : ℕ) {p : ℝ} (hp : |p| < 1) :
    HasDerivAt (deriv (deriv (circleTwistAngle n)))
      (-2 * (n : ℝ) * (1 + 2 * p ^ 2) / ((1 - p ^ 2) ^ 2 * Real.sqrt (1 - p ^ 2))) p := by
  have hu : 0 < 1 - p ^ 2 := one_sub_sq_pos_of_abs_lt_one hp
  have hsq : Real.sqrt (1 - p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hnum : HasDerivAt (fun x : ℝ ↦ -2 * (n : ℝ) * x) (-2 * (n : ℝ)) p := by
    simpa using (hasDerivAt_id p).const_mul (-2 * (n : ℝ))
  have hden : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) * Real.sqrt (1 - x ^ 2))
      ((-2 * p) * Real.sqrt (1 - p ^ 2) + (1 - p ^ 2) * (-p / Real.sqrt (1 - p ^ 2))) p := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * p) p := by
      simpa using (hasDerivAt_pow 2 p).const_sub (1 : ℝ)
    exact hlin.mul (hasDerivAt_one_sub_sq_sqrt hp)
  have hquot := hnum.div hden (mul_ne_zero hu.ne' hsq)
  have hval :
      (-2 * (n : ℝ) * ((1 - p ^ 2) * Real.sqrt (1 - p ^ 2)) -
        (-2 * (n : ℝ) * p) *
          ((-2 * p) * Real.sqrt (1 - p ^ 2) + (1 - p ^ 2) * (-p / Real.sqrt (1 - p ^ 2)))) /
        ((1 - p ^ 2) * Real.sqrt (1 - p ^ 2)) ^ 2 =
      -2 * (n : ℝ) * (1 + 2 * p ^ 2) / ((1 - p ^ 2) ^ 2 * Real.sqrt (1 - p ^ 2)) := by
    have hsq2 : Real.sqrt (1 - p ^ 2) ^ 2 = 1 - p ^ 2 := Real.sq_sqrt hu.le
    field_simp [hsq, hu.ne']; rw [hsq2]; ring
  have hev : deriv (deriv (circleTwistAngle n)) =ᶠ[nhds p]
      fun x : ℝ ↦ -2 * (n : ℝ) * x / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hp)] with x hx
    exact deriv_deriv_circleTwistAngle n (abs_lt.mpr hx)
  exact (hval ▸ hquot).congr_of_eventuallyEq hev

/-- Closed-form third derivative of `circleTwistAngle n` on $|p| < 1$. -/
theorem deriv_deriv_deriv_circleTwistAngle (n : ℕ) {p : ℝ} (hp : |p| < 1) :
    deriv (deriv (deriv (circleTwistAngle n))) p =
      -2 * (n : ℝ) * (1 + 2 * p ^ 2) / ((1 - p ^ 2) ^ 2 * Real.sqrt (1 - p ^ 2)) :=
  (hasDerivAt_deriv_deriv_circleTwistAngle n hp).deriv

/-- Third derivative of `circleTwistAngle n` at $p = 0$: $\phi_n'''(0) = -2n$. -/
theorem deriv_deriv_deriv_circleTwistAngle_zero (n : ℕ) :
    deriv (deriv (deriv (circleTwistAngle n))) 0 = -2 * (n : ℝ) := by
  simpa using deriv_deriv_deriv_circleTwistAngle n (p := 0) (by norm_num)

/-- Exact third derivative at $\varepsilon = 0$ of
$\varepsilon \mapsto 2n\arccos(a\sin\varepsilon)$, yielding $2 n a (1 - a^2)$ (whose $1/3!$
Taylor coefficient is $\frac{na(1-a^2)}{3}$). -/
theorem deriv_deriv_deriv_circleTwistAngle_comp_sin_zero (n : ℕ) {a : ℝ} (ha : |a| < 1) :
    deriv (deriv (deriv (fun ε : ℝ ↦ circleTwistAngle n (a * Real.sin ε)))) 0 =
      2 * (n : ℝ) * a * (1 - a ^ 2) := by
  have hbound : ∀ ε : ℝ, |a * Real.sin ε| < 1 := fun ε ↦ by
    rw [abs_mul]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ε) (abs_nonneg a)) (by rwa [mul_one])
  have hsin_d : ∀ ε : ℝ, HasDerivAt (fun t : ℝ ↦ a * Real.sin t) (a * Real.cos ε) ε :=
    fun ε ↦ (Real.hasDerivAt_sin ε).const_mul a
  have h1 : ∀ ε : ℝ, HasDerivAt (fun t : ℝ ↦ circleTwistAngle n (a * Real.sin t))
      ((-2 * (n : ℝ) / Real.sqrt (1 - (a * Real.sin ε) ^ 2)) * (a * Real.cos ε)) ε := fun ε ↦
    (hasDerivAt_circleTwistAngle n (hbound ε)).comp (h := fun t ↦ a * Real.sin t) ε (hsin_d ε)
  have hd1 : deriv (fun t : ℝ ↦ circleTwistAngle n (a * Real.sin t)) =
      fun ε : ℝ ↦ -2 * (n : ℝ) * a * Real.cos ε / Real.sqrt (1 - (a * Real.sin ε) ^ 2) := by
    ext ε; rw [(h1 ε).deriv]; ring
  have hsq_deriv : ∀ ε : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - (a * Real.sin t) ^ 2))
      (-(a * Real.sin ε) / Real.sqrt (1 - (a * Real.sin ε) ^ 2) * (a * Real.cos ε)) ε := fun ε ↦
    (hasDerivAt_one_sub_sq_sqrt (hbound ε)).comp (h := fun t ↦ a * Real.sin t) ε (hsin_d ε)
  have h2 : ∀ ε : ℝ,
      HasDerivAt (fun t : ℝ ↦ -2 * (n : ℝ) * a * Real.cos t / Real.sqrt (1 - (a * Real.sin t) ^ 2))
        (2 * (n : ℝ) * a * (1 - a ^ 2) * Real.sin ε /
          ((1 - (a * Real.sin ε) ^ 2) * Real.sqrt (1 - (a * Real.sin ε) ^ 2))) ε := fun ε ↦ by
    have hu : 0 < 1 - (a * Real.sin ε) ^ 2 := one_sub_sq_pos_of_abs_lt_one (hbound ε)
    have hsq_ne : Real.sqrt (1 - (a * Real.sin ε) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    have hq := ((Real.hasDerivAt_cos ε).const_mul (-2 * (n : ℝ) * a)).div (hsq_deriv ε) hsq_ne
    have hval :
        (-2 * (n : ℝ) * a * -Real.sin ε * Real.sqrt (1 - (a * Real.sin ε) ^ 2) -
          -2 * (n : ℝ) * a * Real.cos ε *
            (-(a * Real.sin ε) / Real.sqrt (1 - (a * Real.sin ε) ^ 2) * (a * Real.cos ε))) /
          Real.sqrt (1 - (a * Real.sin ε) ^ 2) ^ 2 =
        2 * (n : ℝ) * a * (1 - a ^ 2) * Real.sin ε /
          ((1 - (a * Real.sin ε) ^ 2) * Real.sqrt (1 - (a * Real.sin ε) ^ 2)) := by
      set s := Real.sqrt (1 - (a * Real.sin ε) ^ 2)
      have hs2 : s ^ 2 = 1 - (a * Real.sin ε) ^ 2 := Real.sq_sqrt hu.le
      have hsc : Real.cos ε ^ 2 = 1 - Real.sin ε ^ 2 := by linarith [Real.sin_sq_add_cos_sq ε]
      rw [← hs2]; field_simp [show s ≠ 0 from hsq_ne]; rw [hs2, hsc]; ring
    exact hval ▸ hq
  rw [show deriv (deriv (fun t : ℝ ↦ circleTwistAngle n (a * Real.sin t))) =
      fun ε : ℝ ↦ 2 * (n : ℝ) * a * (1 - a ^ 2) * Real.sin ε /
        ((1 - (a * Real.sin ε) ^ 2) * Real.sqrt (1 - (a * Real.sin ε) ^ 2)) from by
    rw [hd1]; exact funext fun ε ↦ (h2 ε).deriv]
  have hnum0 := (Real.hasDerivAt_sin 0).const_mul (2 * (n : ℝ) * a * (1 - a ^ 2))
  have hinner0 : HasDerivAt (fun t : ℝ ↦ 1 - (a * Real.sin t) ^ 2)
      (-2 * (a * Real.sin 0) * (a * Real.cos 0)) 0 := by
    convert ((hsin_d 0).pow 2).const_sub (1 : ℝ) using 1; ring
  have hq0 : HasDerivAt
      (fun ε : ℝ ↦ 2 * (n : ℝ) * a * (1 - a ^ 2) * Real.sin ε /
        ((1 - (a * Real.sin ε) ^ 2) * Real.sqrt (1 - (a * Real.sin ε) ^ 2))) _ 0 :=
    hnum0.div (hinner0.mul (hsq_deriv 0)) (by norm_num)
  rw [hq0.deriv]
  simp
end TwistAngle

/-! ### 2. Inflection equation factorization and uniqueness (Section 4.2) -/

section InflectionAlgebra

/-- Quadratic polynomial $(4 n^2 - 1) x^2 - 6 n x + 3$ governing off-axis inflection candidates
under circular billiard reflection. -/
def circleInflectionQuad (n : ℕ) (x : ℝ) : ℝ :=
  (4 * (n : ℝ) ^ 2 - 1) * x ^ 2 - 6 * (n : ℝ) * x + 3

/-- Definitional unfolding of `Papers.arxiv_2406_11074.circleInflectionQuad`. -/
theorem circleInflectionQuad_def (n : ℕ) (x : ℝ) :
    circleInflectionQuad n x = (4 * (n : ℝ) ^ 2 - 1) * x ^ 2 - 6 * (n : ℝ) * x + 3 :=
  rfl

@[simp, grind =]
theorem circleInflectionQuad_zero_right (n : ℕ) : circleInflectionQuad n 0 = 3 := by
  simp [circleInflectionQuad]

@[simp, grind =]
theorem circleInflectionQuad_one (x : ℝ) : circleInflectionQuad 1 x = 3 * (x - 1) ^ 2 := by
  rw [circleInflectionQuad]
  ring

/-- Discriminant of `circleInflectionQuad n`: $(-6n)^2 - 4(4n^2 - 1) \cdot 3 = 12(1 - n^2)$. -/
theorem circleInflectionQuad_discriminant (n : ℕ) :
    (-6 * (n : ℝ)) ^ 2 - 4 * (4 * (n : ℝ) ^ 2 - 1) * 3 = 12 * (1 - (n : ℝ) ^ 2) := by
  ring

/-- Completed-square identity for `circleInflectionQuad n`:
$(4n^2 - 1) \cdot \mathrm{quad}_n(x) = ((4n^2 - 1) x - 3n)^2 + 3(n^2 - 1)$. -/
theorem mul_circleInflectionQuad_eq_sq_add (n : ℕ) (x : ℝ) :
    (4 * (n : ℝ) ^ 2 - 1) * circleInflectionQuad n x =
      ((4 * (n : ℝ) ^ 2 - 1) * x - 3 * (n : ℝ)) ^ 2 + 3 * ((n : ℝ) ^ 2 - 1) := by
  rw [circleInflectionQuad]
  ring

/-- For $n \ge 2$, `circleInflectionQuad n x` is strictly positive for all $x \in \mathbb{R}$. -/
theorem circleInflectionQuad_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    0 < circleInflectionQuad n x := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlead : 0 < 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
  have hrhs : 0 < ((4 * (n : ℝ) ^ 2 - 1) * x - 3 * (n : ℝ)) ^ 2 + 3 * ((n : ℝ) ^ 2 - 1) := by
    have hsq : 0 ≤ ((4 * (n : ℝ) ^ 2 - 1) * x - 3 * (n : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  have hmul : 0 < (4 * (n : ℝ) ^ 2 - 1) * circleInflectionQuad n x := by
    rw [mul_circleInflectionQuad_eq_sq_add]
    exact hrhs
  nlinarith

/-- For $n \ge 1$ and $x \ne 1$, `circleInflectionQuad n x > 0`. -/
theorem circleInflectionQuad_pos_of_ne_one {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 1) :
    0 < circleInflectionQuad n x := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [circleInflectionQuad_one]
    have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hx
    positivity
  · exact circleInflectionQuad_pos_of_two_le hgt x

/-- For $n \ge 1$ and $|x| < 1$, `circleInflectionQuad n x ≠ 0`. -/
theorem circleInflectionQuad_ne_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : |x| < 1) :
    circleInflectionQuad n x ≠ 0 :=
  (circleInflectionQuad_pos_of_ne_one hn (by linarith [(abs_lt.mp hx).2])).ne'

/-- Positive witness for `circleInflectionQuad`: at $n = 1, x = 1$ the quadratic vanishes. -/
theorem exists_circleInflectionQuad_eq_zero : ∃ x : ℝ, circleInflectionQuad 1 x = 0 :=
  ⟨1, by simp⟩

/-- Negative witness for `circleInflectionQuad`: at $n = 1, x = 0$ the quadratic is nonzero. -/
theorem exists_circleInflectionQuad_ne_zero : ∃ x : ℝ, circleInflectionQuad 1 x ≠ 0 :=
  ⟨0, by simp⟩

/-- Exact algebraic factorization of the circular billiard inflection equation: for
$a^2 + b^2 < 1$, the difference between the left and right sides factors as
$2 n a b / \sqrt{1 - b^2}$ times `circleInflectionQuad n (a / √(1 - b^2))`. -/
theorem circle_inflection_sub_eq_factorized (n : ℕ) {a b : ℝ} (hab : a ^ 2 + b ^ 2 < 1) :
    (b - b * (1 - 2 * a * (n : ℝ) / Real.sqrt (1 - b ^ 2)) ^ 3) -
      2 * a ^ 3 * b * (n : ℝ) / (1 - b ^ 2) ^ ((3 : ℝ) / 2) =
    2 * (n : ℝ) * b * (a / Real.sqrt (1 - b ^ 2)) *
      circleInflectionQuad n (a / Real.sqrt (1 - b ^ 2)) := by
  have hb : 0 < 1 - b ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  rw [rpow_three_halves_eq_mul_sqrt hb.le, circleInflectionQuad]
  set s := Real.sqrt (1 - b ^ 2)
  have hsq2 : s ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hb.le
  rw [← hsq2]
  field_simp [hsq]
  ring

/-- Factorization equivalence for the circular billiard inflection equation: for $n \ge 1$ and
$a^2 + b^2 < 1$, $b - b(1 - 2an/\sqrt{1 - b^2})^3 = 2a^3bn/(1 - b^2)^{3/2}$ holds if and only if
$a = 0$, $b = 0$, or `circleInflectionQuad n (a / √(1 - b^2)) = 0`. -/
theorem circle_inflection_eq_iff_factorized {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 < 1) :
    b - b * (1 - 2 * a * (n : ℝ) / Real.sqrt (1 - b ^ 2)) ^ 3 =
        2 * a ^ 3 * b * (n : ℝ) / (1 - b ^ 2) ^ ((3 : ℝ) / 2) ↔
      a = 0 ∨ b = 0 ∨ circleInflectionQuad n (a / Real.sqrt (1 - b ^ 2)) = 0 := by
  have hb : 0 < 1 - b ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 - b ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [← sub_eq_zero, circle_inflection_sub_eq_factorized n hab]
  simp only [mul_eq_zero, div_eq_zero_iff, hsq, or_false, hn0, OfNat.ofNat_ne_zero, false_or]
  tauto

/-- Uniqueness of circular billiard inflection solutions: for $n \ge 1$ and $a^2 + b^2 < 1$,
$b - b(1 - 2an/\sqrt{1 - b^2})^3 = 2a^3bn/(1 - b^2)^{3/2}$ holds if and only if $a = 0$ or
$b = 0$. -/
theorem no_other_solutions_circle_inflection {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 < 1) :
    b - b * (1 - 2 * a * (n : ℝ) / Real.sqrt (1 - b ^ 2)) ^ 3 =
        2 * a ^ 3 * b * (n : ℝ) / (1 - b ^ 2) ^ ((3 : ℝ) / 2) ↔
      a = 0 ∨ b = 0 := by
  rw [circle_inflection_eq_iff_factorized hn hab]
  have hb : 0 < 1 - b ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - b ^ 2) := Real.sqrt_pos.mpr hb
  have hx : |a / Real.sqrt (1 - b ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hsq_pos, div_lt_one hsq_pos]
    have hlt : a ^ 2 < 1 - b ^ 2 := by linarith
    have hsq_a : |a| ^ 2 < (Real.sqrt (1 - b ^ 2)) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hb.le]
      exact hlt
    nlinarith [abs_nonneg a]
  have hq : circleInflectionQuad n (a / Real.sqrt (1 - b ^ 2)) ≠ 0 :=
    circleInflectionQuad_ne_zero hn hx
  simp [hq]

/-- Support function $p(\alpha) = a \sin \alpha - b \cos \alpha$ of the pencil of oriented lines
passing through $(a, b) \in \mathbb{R}^2$. -/
noncomputable def pencilSupport (a b α : ℝ) : ℝ :=
  a * Real.sin α - b * Real.cos α

/-- Definitional unfolding of `Papers.arxiv_2406_11074.pencilSupport`. -/
theorem pencilSupport_def (a b α : ℝ) :
    pencilSupport a b α = a * Real.sin α - b * Real.cos α :=
  rfl

@[simp, grind =]
theorem pencilSupport_zero_left (a α : ℝ) : pencilSupport a 0 α = a * Real.sin α := by
  simp [pencilSupport]

@[simp, grind =]
theorem pencilSupport_zero_angle (a b : ℝ) : pencilSupport a b 0 = -b := by
  simp [pencilSupport]

/-- Polar-coordinate expression $p(\alpha) = r \sin(\alpha - \theta)$ for the pencil support
function through $(r \cos\theta, r \sin\theta)$. -/
theorem pencilSupport_polar (r θ α : ℝ) :
    pencilSupport (r * Real.cos θ) (r * Real.sin θ) α = r * Real.sin (α - θ) := by
  rw [pencilSupport, Real.sin_sub]; ring

/-- First derivative of `pencilSupport a b` with respect to angle $\alpha$. -/
theorem hasDerivAt_pencilSupport (a b α : ℝ) :
    HasDerivAt (pencilSupport a b) (a * Real.cos α + b * Real.sin α) α := by
  have hsub := ((Real.hasDerivAt_sin α).const_mul a).sub ((Real.hasDerivAt_cos α).const_mul b)
  have heq : a * Real.cos α - b * (-Real.sin α) = a * Real.cos α + b * Real.sin α := by ring
  rwa [heq] at hsub

/-- Closed-form first derivative $p'(\alpha) = a \cos \alpha + b \sin \alpha$. -/
theorem deriv_pencilSupport (a b α : ℝ) :
    deriv (pencilSupport a b) α = a * Real.cos α + b * Real.sin α :=
  (hasDerivAt_pencilSupport a b α).deriv

/-- Second derivative of `pencilSupport a b`: $p''(\alpha) = -p(\alpha)$. -/
theorem hasDerivAt_deriv_pencilSupport (a b α : ℝ) :
    HasDerivAt (deriv (pencilSupport a b)) (-pencilSupport a b α) α := by
  rw [funext (deriv_pencilSupport a b)]
  convert ((Real.hasDerivAt_cos α).const_mul a).add ((Real.hasDerivAt_sin α).const_mul b) using 1
  rw [pencilSupport]; ring

/-- Harmonic differential equation $p''(\alpha) = -p(\alpha)$ for `pencilSupport a b`. -/
theorem deriv_deriv_pencilSupport (a b α : ℝ) :
    deriv (deriv (pencilSupport a b)) α = -pencilSupport a b α :=
  (hasDerivAt_deriv_pencilSupport a b α).deriv

/-- Euclidean norm conservation $p'(\alpha)^2 + p(\alpha)^2 = a^2 + b^2$ along the pencil. -/
theorem deriv_pencilSupport_sq_add_pencilSupport_sq (a b α : ℝ) :
    (deriv (pencilSupport a b) α) ^ 2 + (pencilSupport a b α) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [deriv_pencilSupport, pencilSupport]
  nlinarith [Real.sin_sq_add_cos_sq α, sq_nonneg a, sq_nonneg b]

/-- Strict unit-bound $|p(\alpha)| < 1$ for any interior point $a^2 + b^2 < 1$. -/
theorem abs_pencilSupport_lt_one {a b : ℝ} (hab : a ^ 2 + b ^ 2 < 1) (α : ℝ) :
    |pencilSupport a b α| < 1 := by
  have hsq : (pencilSupport a b α) ^ 2 < 1 := by
    nlinarith [deriv_pencilSupport_sq_add_pencilSupport_sq a b α,
      sq_nonneg (deriv (pencilSupport a b) α)]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

/-- Angle-dependent circular billiard inflection residual along
$p(\alpha) = a\sin\alpha - b\cos\alpha$:
$R_n(a, b, \alpha) = p''(\alpha) + p(\alpha)(1 + p'(\alpha)\phi_n'(p(\alpha)))^3
  - p'(\alpha)^3 \phi_n''(p(\alpha))$,
written with explicit derivatives of $\phi_n(p) = 2 n \arccos p$. -/
noncomputable def circleInflectionRes (n : ℕ) (a b α : ℝ) : ℝ :=
  -pencilSupport a b α +
    pencilSupport a b α *
      (1 + deriv (pencilSupport a b) α *
        (-2 * (n : ℝ) / Real.sqrt (1 - (pencilSupport a b α) ^ 2))) ^ 3 -
    (deriv (pencilSupport a b) α) ^ 3 *
      (-2 * (n : ℝ) * pencilSupport a b α / (1 - (pencilSupport a b α) ^ 2) ^ ((3 : ℝ) / 2))

/-- Definitional unfolding of `Papers.arxiv_2406_11074.circleInflectionRes`. -/
theorem circleInflectionRes_def (n : ℕ) (a b α : ℝ) :
    circleInflectionRes n a b α =
      -pencilSupport a b α +
        pencilSupport a b α *
          (1 + deriv (pencilSupport a b) α *
            (-2 * (n : ℝ) / Real.sqrt (1 - (pencilSupport a b α) ^ 2))) ^ 3 -
        (deriv (pencilSupport a b) α) ^ 3 *
          (-2 * (n : ℝ) * pencilSupport a b α /
            (1 - (pencilSupport a b α) ^ 2) ^ ((3 : ℝ) / 2)) :=
  rfl

@[simp, grind =]
theorem circleInflectionRes_origin (n : ℕ) (α : ℝ) : circleInflectionRes n 0 0 α = 0 := by
  simp [circleInflectionRes, pencilSupport]

/-- Exact rotated characterization of all inflection angles for any source $(a, b)$ strictly
inside the unit circle: `circleInflectionRes n a b α = 0` holds if and only if
$p(\alpha) = 0$ or $p'(\alpha) = 0$. -/
theorem circleInflectionRes_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 < 1) (α : ℝ) :
    circleInflectionRes n a b α = 0 ↔
      pencilSupport a b α = 0 ∨ deriv (pencilSupport a b) α = 0 := by
  let a' := deriv (pencilSupport a b) α
  let b' := -pencilSupport a b α
  have hab' : a' ^ 2 + b' ^ 2 < 1 := by
    nlinarith [deriv_pencilSupport_sq_add_pencilSupport_sq a b α]
  have hres : circleInflectionRes n a b α =
      (b' - b' * (1 - 2 * a' * (n : ℝ) / Real.sqrt (1 - b' ^ 2)) ^ 3) -
        2 * a' ^ 3 * b' * (n : ℝ) / (1 - b' ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [circleInflectionRes]; dsimp only [a', b']; rw [neg_sq]; ring
  rw [hres, sub_eq_zero, no_other_solutions_circle_inflection hn hab']
  dsimp only [a', b']; simp [or_comm]

/-- Polar characterization of the exact four inflection directions modulo $2\pi$ for a non-central
interior point $O = (r \cos\theta, r \sin\theta)$ with $0 < r < 1$: the inflection rays are
precisely $\alpha \equiv \theta, \theta + \pi, \theta + \pi/2, \theta - \pi/2 \pmod{2\pi}$. -/
theorem circleInflectionRes_polar_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (θ α : ℝ) :
    circleInflectionRes n (r * Real.cos θ) (r * Real.sin θ) α = 0 ↔
      (α : Real.Angle) = (θ : Real.Angle) ∨
      (α : Real.Angle) = ((θ + Real.pi : ℝ) : Real.Angle) ∨
      (α : Real.Angle) = ((θ + Real.pi / 2 : ℝ) : Real.Angle) ∨
      (α : Real.Angle) = ((θ - Real.pi / 2 : ℝ) : Real.Angle) := by
  have hab : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1 := by
    have hsc := Real.sin_sq_add_cos_sq θ
    have heq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
        r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    rw [heq, hsc, mul_one]; nlinarith
  rw [circleInflectionRes_eq_zero_iff hn hab α, pencilSupport_polar]
  have hdp : deriv (pencilSupport (r * Real.cos θ) (r * Real.sin θ)) α =
      r * Real.cos (α - θ) := by rw [deriv_pencilSupport, Real.cos_sub]; ring
  rw [hdp, mul_eq_zero, mul_eq_zero]
  simp only [hr0.ne', false_or]
  rw [← Real.Angle.sin_coe, Real.Angle.sin_eq_zero_iff,
    ← Real.Angle.cos_coe, Real.Angle.cos_eq_zero_iff]
  have hsub_eq : ∀ c : ℝ,
      ((α - θ : ℝ) : Real.Angle) = (c : Real.Angle) ↔
      (α : Real.Angle) = ((θ + c : ℝ) : Real.Angle) := fun c ↦ by
    rw [Real.Angle.coe_sub, Real.Angle.coe_add, sub_eq_iff_eq_add']
  rw [show (0 : Real.Angle) = ((0 : ℝ) : Real.Angle) from rfl, hsub_eq 0, hsub_eq Real.pi,
    hsub_eq (Real.pi / 2), hsub_eq (-Real.pi / 2)]
  simp only [add_zero, sub_eq_add_neg, neg_div]
  tauto

end InflectionAlgebra

/-! ### 3. Wronskian derivatives and 3-jet reparametrizations (Section 4.3) -/

section ThirdJetAndWronskian

/-- Twisted ray direction $\tilde\alpha(\alpha) = \alpha + 2 n \arccos(p(\alpha))$ of the
$n$-th reflection of the pencil of rays through $(a, b)$. -/
noncomputable def circlePencilTwistAngle (n : ℕ) (a b α : ℝ) : ℝ :=
  α + circleTwistAngle n (pencilSupport a b α)

/-- Definitional unfolding of `Papers.arxiv_2406_11074.circlePencilTwistAngle`. -/
theorem circlePencilTwistAngle_def (n : ℕ) (a b α : ℝ) :
    circlePencilTwistAngle n a b α = α + circleTwistAngle n (pencilSupport a b α) :=
  rfl

@[simp, grind =]
theorem circlePencilTwistAngle_zero_bounce (a b α : ℝ) :
    circlePencilTwistAngle 0 a b α = α := by
  simp [circlePencilTwistAngle]

/-- Phase-space inflection Wronskian
$W(\alpha) = \tilde\alpha'(\alpha) p''(\alpha) - \tilde\alpha''(\alpha) p'(\alpha)
  + p(\alpha) (\tilde\alpha'(\alpha))^3$
of the $n$-th reflected pencil curve $\alpha \mapsto (\tilde\alpha(\alpha), p(\alpha))$. -/
noncomputable def circlePencilWronskian (n : ℕ) (a b α : ℝ) : ℝ :=
  deriv (circlePencilTwistAngle n a b) α * deriv (deriv (pencilSupport a b)) α -
    deriv (deriv (circlePencilTwistAngle n a b)) α * deriv (pencilSupport a b) α +
    pencilSupport a b α * (deriv (circlePencilTwistAngle n a b) α) ^ 3

/-- Definitional unfolding of `Papers.arxiv_2406_11074.circlePencilWronskian`. -/
theorem circlePencilWronskian_def (n : ℕ) (a b α : ℝ) :
    circlePencilWronskian n a b α =
      deriv (circlePencilTwistAngle n a b) α * deriv (deriv (pencilSupport a b)) α -
        deriv (deriv (circlePencilTwistAngle n a b)) α * deriv (pencilSupport a b) α +
        pencilSupport a b α * (deriv (circlePencilTwistAngle n a b) α) ^ 3 :=
  rfl

@[simp, grind =]
theorem circlePencilWronskian_zero_bounce (a b α : ℝ) :
    circlePencilWronskian 0 a b α = 0 := by
  have htw : circlePencilTwistAngle 0 a b = id := funext (circlePencilTwistAngle_zero_bounce a b)
  rw [circlePencilWronskian, htw, deriv_id', deriv_const, deriv_deriv_pencilSupport]
  ring

/-- Exact first derivative of `circlePencilTwistAngle n a b`. -/
theorem hasDerivAt_circlePencilTwistAngle (n : ℕ) {a b : ℝ} (hab : a ^ 2 + b ^ 2 < 1) (α : ℝ) :
    HasDerivAt (circlePencilTwistAngle n a b)
      (1 + (-2 * (n : ℝ) / Real.sqrt (1 - (pencilSupport a b α) ^ 2)) *
        deriv (pencilSupport a b) α) α := by
  have hdp := hasDerivAt_pencilSupport a b α
  rw [← deriv_pencilSupport a b α] at hdp
  exact (hasDerivAt_id α).add
    ((hasDerivAt_circleTwistAngle n (abs_pencilSupport_lt_one hab α)).comp α hdp)

/-- Closed-form first derivative of `circlePencilTwistAngle n a b`. -/
theorem deriv_circlePencilTwistAngle (n : ℕ) {a b : ℝ} (hab : a ^ 2 + b ^ 2 < 1) (α : ℝ) :
    deriv (circlePencilTwistAngle n a b) α =
      1 + (-2 * (n : ℝ) / Real.sqrt (1 - (pencilSupport a b α) ^ 2)) *
        deriv (pencilSupport a b) α :=
  (hasDerivAt_circlePencilTwistAngle n hab α).deriv

/-- Exact second derivative of `circlePencilTwistAngle n a b`. -/
theorem hasDerivAt_deriv_circlePencilTwistAngle (n : ℕ) {a b : ℝ} (hab : a ^ 2 + b ^ 2 < 1)
    (α : ℝ) :
    HasDerivAt (deriv (circlePencilTwistAngle n a b))
      ((-2 * (n : ℝ) * pencilSupport a b α /
          ((1 - (pencilSupport a b α) ^ 2) * Real.sqrt (1 - (pencilSupport a b α) ^ 2))) *
          (deriv (pencilSupport a b) α) ^ 2 +
        (-2 * (n : ℝ) / Real.sqrt (1 - (pencilSupport a b α) ^ 2)) *
          (-pencilSupport a b α)) α := by
  rw [show deriv (circlePencilTwistAngle n a b) =
      fun t ↦ 1 + deriv (circleTwistAngle n) (pencilSupport a b t) *
        deriv (pencilSupport a b) t from funext fun t ↦ by
    rw [deriv_circlePencilTwistAngle n hab t,
      deriv_circleTwistAngle n (abs_pencilSupport_lt_one hab t)]]
  have hp : |pencilSupport a b α| < 1 := abs_pencilSupport_lt_one hab α
  have hdp := hasDerivAt_pencilSupport a b α
  rw [← deriv_pencilSupport a b α] at hdp
  have hphi' : HasDerivAt (fun t ↦ deriv (circleTwistAngle n) (pencilSupport a b t))
      ((-2 * (n : ℝ) * pencilSupport a b α /
          ((1 - (pencilSupport a b α) ^ 2) * Real.sqrt (1 - (pencilSupport a b α) ^ 2))) *
        deriv (pencilSupport a b) α) α :=
    (hasDerivAt_deriv_circleTwistAngle n hp).comp α hdp
  have hadd := (hphi'.mul (hasDerivAt_deriv_pencilSupport a b α)).const_add (1 : ℝ)
  rw [deriv_circleTwistAngle n hp] at hadd
  convert hadd using 1; ring

/-- Closed-form second derivative of `circlePencilTwistAngle n a b`. -/
theorem deriv_deriv_circlePencilTwistAngle (n : ℕ) {a b : ℝ} (hab : a ^ 2 + b ^ 2 < 1) (α : ℝ) :
    deriv (deriv (circlePencilTwistAngle n a b)) α =
      (-2 * (n : ℝ) * pencilSupport a b α /
          ((1 - (pencilSupport a b α) ^ 2) * Real.sqrt (1 - (pencilSupport a b α) ^ 2))) *
          (deriv (pencilSupport a b) α) ^ 2 +
        (-2 * (n : ℝ) / Real.sqrt (1 - (pencilSupport a b α) ^ 2)) *
          (-pencilSupport a b α) :=
  (hasDerivAt_deriv_circlePencilTwistAngle n hab α).deriv

/-- Exact identity between the phase-space inflection Wronskian `circlePencilWronskian` and the
explicit inflection residual `circleInflectionRes`. -/
theorem circlePencilWronskian_eq_circleInflectionRes (n : ℕ) {a b : ℝ} (hab : a ^ 2 + b ^ 2 < 1)
    (α : ℝ) :
    circlePencilWronskian n a b α = circleInflectionRes n a b α := by
  have hu : 0 < 1 - (pencilSupport a b α) ^ 2 :=
    one_sub_sq_pos_of_abs_lt_one (abs_pencilSupport_lt_one hab α)
  rw [circlePencilWronskian, circleInflectionRes, deriv_circlePencilTwistAngle n hab α,
    deriv_deriv_circlePencilTwistAngle n hab α, deriv_deriv_pencilSupport a b α,
    rpow_three_halves_eq_mul_sqrt hu.le]
  ring

/-- Rotation invariance of `circlePencilWronskian`: translating the angle by $\theta$ equals the
Wronskian of the rotated source point. -/
theorem circlePencilWronskian_polar_shift (n : ℕ) (r θ α : ℝ) :
    circlePencilWronskian n (r * Real.cos θ) (r * Real.sin θ) (α + θ) =
      circlePencilWronskian n r 0 α := by
  have hp_eq : pencilSupport (r * Real.cos θ) (r * Real.sin θ) =
      fun t ↦ pencilSupport r 0 (t - θ) :=
    funext fun t ↦ by rw [pencilSupport_polar, pencilSupport_zero_left]
  have hdp_eq : deriv (pencilSupport (r * Real.cos θ) (r * Real.sin θ)) =
      fun t ↦ deriv (pencilSupport r 0) (t - θ) :=
    funext fun t ↦ by rw [deriv_pencilSupport, deriv_pencilSupport, Real.cos_sub]; ring
  have hddp_eq : deriv (deriv (pencilSupport (r * Real.cos θ) (r * Real.sin θ))) =
      fun t ↦ deriv (deriv (pencilSupport r 0)) (t - θ) :=
    funext fun t ↦ by
      rw [deriv_deriv_pencilSupport, deriv_deriv_pencilSupport, pencilSupport_polar,
        pencilSupport_zero_left]
  have htw_eq : circlePencilTwistAngle n (r * Real.cos θ) (r * Real.sin θ) =
      fun t ↦ θ + circlePencilTwistAngle n r 0 (t - θ) :=
    funext fun t ↦ by
      rw [circlePencilTwistAngle, circlePencilTwistAngle, pencilSupport_polar,
        pencilSupport_zero_left]; ring
  have hdtw_eq : deriv (circlePencilTwistAngle n (r * Real.cos θ) (r * Real.sin θ)) =
      fun t ↦ deriv (circlePencilTwistAngle n r 0) (t - θ) :=
    funext fun t ↦ by rw [htw_eq, deriv_const_add, deriv_comp_sub_const]
  have hddtw_eq : deriv (deriv (circlePencilTwistAngle n (r * Real.cos θ) (r * Real.sin θ))) =
      fun t ↦ deriv (deriv (circlePencilTwistAngle n r 0)) (t - θ) :=
    funext fun t ↦ by rw [hdtw_eq, deriv_comp_sub_const]
  rw [circlePencilWronskian, circlePencilWronskian, hddp_eq, hdp_eq, hp_eq, hddtw_eq, hdtw_eq]
  simp only [add_sub_cancel_right]

/-- Exact factorization of `circlePencilWronskian n a 0 α` for an on-axis source $O = (a, 0)$
with $|a| < 1$:
$W(\alpha) = -2 n a^2 \sin\alpha \cos\alpha
  \cdot \mathrm{quad}_n(a\cos\alpha / \sqrt{1 - a^2\sin^2\alpha}) / \sqrt{1 - a^2\sin^2\alpha}$. -/
theorem circlePencilWronskian_on_axis_eq (n : ℕ) {a : ℝ} (ha : |a| < 1) (α : ℝ) :
    circlePencilWronskian n a 0 α =
      -2 * (n : ℝ) * (a * Real.sin α) *
        (a * Real.cos α / Real.sqrt (1 - (a * Real.sin α) ^ 2)) *
        circleInflectionQuad n (a * Real.cos α / Real.sqrt (1 - (a * Real.sin α) ^ 2)) := by
  have hab : a ^ 2 + (0 : ℝ) ^ 2 < 1 := by nlinarith [abs_lt.mp ha]
  rw [circlePencilWronskian_eq_circleInflectionRes n hab α]
  have hfact := circle_inflection_sub_eq_factorized n (a := a * Real.cos α)
    (b := -(a * Real.sin α)) (by
      have hsc := Real.sin_sq_add_cos_sq α
      have hsum : (a * Real.cos α) ^ 2 + (-(a * Real.sin α)) ^ 2 =
          a ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
      rw [hsum, hsc, mul_one]; nlinarith [abs_lt.mp ha])
  have hres : circleInflectionRes n a 0 α =
      (-(a * Real.sin α) -
        -(a * Real.sin α) *
          (1 - 2 * (a * Real.cos α) * (n : ℝ) / Real.sqrt (1 - (-(a * Real.sin α)) ^ 2)) ^ 3) -
      2 * (a * Real.cos α) ^ 3 * (-(a * Real.sin α)) * (n : ℝ) /
        (1 - (-(a * Real.sin α)) ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [circleInflectionRes, pencilSupport_zero_left, deriv_pencilSupport, neg_sq]; ring
  rw [hres, hfact, neg_sq]; ring

private theorem continuousAt_circlePencilFactor (n : ℕ) {a : ℝ} (ha : |a| < 1) (α : ℝ) :
    ContinuousAt
      (fun t : ℝ ↦
        (-2 * (n : ℝ) * a ^ 2 / Real.sqrt (1 - (a * Real.sin t) ^ 2)) *
          circleInflectionQuad n (a * Real.cos t / Real.sqrt (1 - (a * Real.sin t) ^ 2))) α := by
  have hsin_lt : |a * Real.sin α| < 1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one α) (abs_nonneg a)) (by rwa [mul_one])
  have hsq_ne : Real.sqrt (1 - (a * Real.sin α) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one hsin_lt)).ne'
  have hsq_cont : ContinuousAt (fun t : ℝ ↦ Real.sqrt (1 - (a * Real.sin t) ^ 2)) α :=
    ((continuous_const.sub ((continuous_const.mul Real.continuous_sin).pow 2)).sqrt).continuousAt
  have hx_cont : ContinuousAt (fun t : ℝ ↦ a * Real.cos t / Real.sqrt (1 - (a * Real.sin t) ^ 2))
      α :=
    (continuous_const.mul Real.continuous_cos).continuousAt.div hsq_cont hsq_ne
  have hq_cont : ContinuousAt (circleInflectionQuad n)
      (a * Real.cos α / Real.sqrt (1 - (a * Real.sin α) ^ 2)) := by
    unfold circleInflectionQuad; fun_prop
  exact (continuousAt_const.div hsq_cont hsq_ne).mul
    (hq_cont.comp (f := fun t : ℝ ↦ a * Real.cos t / Real.sqrt (1 - (a * Real.sin t) ^ 2)) hx_cont)

private theorem hasDerivAt_mul_zero_of_continuousAt {f g : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) (hf0 : f x = 0) (hg : ContinuousAt g x) :
    HasDerivAt (fun t ↦ f t * g t) (f' * g x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine ((hasDerivAt_iff_tendsto_slope.mp hf).mul (hg.tendsto.mono_left nhdsWithin_le_nhds)).congr'
    ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [slope_def_field, hf0, zero_mul, sub_zero]
  ring

private theorem deriv_circlePencilWronskian_on_axis_at_zero_trig (n : ℕ) {a : ℝ} (ha : |a| < 1)
    {α : ℝ} (hzero : Real.sin α * Real.cos α = 0) :
    deriv (circlePencilWronskian n a 0) α =
      (Real.cos α ^ 2 - Real.sin α ^ 2) *
        ((-2 * (n : ℝ) * a ^ 2 / Real.sqrt (1 - (a * Real.sin α) ^ 2)) *
          circleInflectionQuad n (a * Real.cos α / Real.sqrt (1 - (a * Real.sin α) ^ 2))) := by
  have hfun : circlePencilWronskian n a 0 = fun t ↦
      (Real.sin t * Real.cos t) *
        ((-2 * (n : ℝ) * a ^ 2 / Real.sqrt (1 - (a * Real.sin t) ^ 2)) *
          circleInflectionQuad n (a * Real.cos t / Real.sqrt (1 - (a * Real.sin t) ^ 2))) := by
    ext t; rw [circlePencilWronskian_on_axis_eq n ha t]; ring
  rw [hfun]
  have htrig : HasDerivAt (fun t ↦ Real.sin t * Real.cos t)
      (Real.cos α ^ 2 - Real.sin α ^ 2) α := by
    convert (Real.hasDerivAt_sin α).mul (Real.hasDerivAt_cos α) using 1; ring
  exact (hasDerivAt_mul_zero_of_continuousAt htrig hzero
    (continuousAt_circlePencilFactor n ha α)).deriv

/-- Exact Wronskian derivative at $\alpha_0 = 0$ for $O = (a, 0)$ with $|a| < 1$:
$W'(0) = -2 n a^2 ((4n^2 - 1) a^2 - 6na + 3)$. -/
theorem deriv_circlePencilWronskian_zero (n : ℕ) {a : ℝ} (ha : |a| < 1) :
    deriv (circlePencilWronskian n a 0) 0 = -2 * (n : ℝ) * a ^ 2 * circleInflectionQuad n a := by
  simpa using deriv_circlePencilWronskian_on_axis_at_zero_trig n ha (α := 0) (by simp)

/-- Exact Wronskian derivative at $\alpha_0 = \pi$ for $O = (a, 0)$ with $|a| < 1$:
$W'(\pi) = -2 n a^2 ((4n^2 - 1) a^2 + 6na + 3)$. -/
theorem deriv_circlePencilWronskian_pi (n : ℕ) {a : ℝ} (ha : |a| < 1) :
    deriv (circlePencilWronskian n a 0) Real.pi =
      -2 * (n : ℝ) * a ^ 2 * circleInflectionQuad n (-a) := by
  simpa using deriv_circlePencilWronskian_on_axis_at_zero_trig n ha (α := Real.pi) (by simp)

/-- Exact Wronskian derivative at $\alpha_0 = \pi / 2$ for $O = (a, 0)$ with $|a| < 1$:
$W'(\pi / 2) = 6 n a^2 / \sqrt{1 - a^2}$. -/
theorem deriv_circlePencilWronskian_pi_div_two (n : ℕ) {a : ℝ} (ha : |a| < 1) :
    deriv (circlePencilWronskian n a 0) (Real.pi / 2) =
      6 * (n : ℝ) * a ^ 2 / Real.sqrt (1 - a ^ 2) := by
  have h := deriv_circlePencilWronskian_on_axis_at_zero_trig n ha (α := Real.pi / 2) (by simp)
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two] at h; rw [h]
  simp only [zero_pow (by norm_num : 2 ≠ 0), one_pow, zero_sub, mul_one, mul_zero, zero_div,
    circleInflectionQuad, sub_zero, zero_add]; ring

/-- Exact Wronskian derivative at $\alpha_0 = -\pi / 2$ for $O = (a, 0)$ with $|a| < 1$:
$W'(-\pi / 2) = 6 n a^2 / \sqrt{1 - a^2}$. -/
theorem deriv_circlePencilWronskian_neg_pi_div_two (n : ℕ) {a : ℝ} (ha : |a| < 1) :
    deriv (circlePencilWronskian n a 0) (-(Real.pi / 2)) =
      6 * (n : ℝ) * a ^ 2 / Real.sqrt (1 - a ^ 2) := by
  have h := deriv_circlePencilWronskian_on_axis_at_zero_trig n ha (α := -(Real.pi / 2)) (by simp)
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two] at h; rw [h]
  simp only [zero_pow (by norm_num : 2 ≠ 0), neg_sq, one_pow, zero_sub, mul_neg, mul_one,
    mul_zero, zero_div, circleInflectionQuad, sub_zero, zero_add]; ring

private theorem nat_cast_ne_zero_of_one_le {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) ≠ 0 := by
  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Non-vanishing of the Wronskian derivative at $\alpha_0 = 0$ (ordinary inflection). -/
theorem deriv_circlePencilWronskian_zero_ne_zero {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : |a| < 1) :
    deriv (circlePencilWronskian n a 0) 0 ≠ 0 := by
  rw [deriv_circlePencilWronskian_zero n ha1]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (nat_cast_ne_zero_of_one_le hn)) (pow_ne_zero 2 ha0))
    (circleInflectionQuad_ne_zero hn ha1)

/-- Non-vanishing of the Wronskian derivative at $\alpha_0 = \pi$ (ordinary inflection). -/
theorem deriv_circlePencilWronskian_pi_ne_zero {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : |a| < 1) :
    deriv (circlePencilWronskian n a 0) Real.pi ≠ 0 := by
  rw [deriv_circlePencilWronskian_pi n ha1]
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (nat_cast_ne_zero_of_one_le hn)) (pow_ne_zero 2 ha0))
    (circleInflectionQuad_ne_zero hn (by simpa using ha1 : |-a| < 1))

/-- Non-vanishing of the Wronskian derivative at $\alpha_0 = \pi / 2$ (ordinary inflection). -/
theorem deriv_circlePencilWronskian_pi_div_two_ne_zero {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : |a| < 1) :
    deriv (circlePencilWronskian n a 0) (Real.pi / 2) ≠ 0 := by
  rw [deriv_circlePencilWronskian_pi_div_two n ha1]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (nat_cast_ne_zero_of_one_le hn)) (pow_ne_zero 2 ha0))
    (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one ha1)).ne'

/-- Non-vanishing of the Wronskian derivative at $\alpha_0 = -\pi / 2$ (ordinary inflection). -/
theorem deriv_circlePencilWronskian_neg_pi_div_two_ne_zero {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : |a| < 1) :
    deriv (circlePencilWronskian n a 0) (-(Real.pi / 2)) ≠ 0 := by
  rw [deriv_circlePencilWronskian_neg_pi_div_two n ha1]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (nat_cast_ne_zero_of_one_le hn)) (pow_ne_zero 2 ha0))
    (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one ha1)).ne'

private theorem polar_sq_sum (r θ : ℝ) : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
    r ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) by ring, Real.sin_sq_add_cos_sq, mul_one]

/-- General rotated non-vanishing of the Wronskian derivative at every inflection angle of a
non-central interior point $O = (r \cos \theta, r \sin \theta)$ with $0 < r < 1$ and $n \ge 1$. -/
theorem deriv_circlePencilWronskian_polar_ne_zero {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (θ α : ℝ)
    (hinf : circlePencilWronskian n (r * Real.cos θ) (r * Real.sin θ) α = 0) :
    deriv (circlePencilWronskian n (r * Real.cos θ) (r * Real.sin θ)) α ≠ 0 := by
  have hab : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1 := by
    rw [polar_sq_sum]; nlinarith
  have hr_abs : |r| < 1 := by rwa [abs_of_pos hr0]
  have hshift_fn : circlePencilWronskian n (r * Real.cos θ) (r * Real.sin θ) =
      fun t ↦ circlePencilWronskian n r 0 (t - θ) := funext fun t ↦ by
    simpa only [sub_add_cancel] using circlePencilWronskian_polar_shift n r θ (t - θ)
  rw [hshift_fn, deriv_comp_sub_const]
  have hres0 : circleInflectionRes n (r * Real.cos θ) (r * Real.sin θ) α = 0 := by
    rwa [← circlePencilWronskian_eq_circleInflectionRes n hab α]
  have htrig0 : Real.sin (α - θ) * Real.cos (α - θ) = 0 := by
    rw [circleInflectionRes_eq_zero_iff hn hab α, pencilSupport_polar, deriv_pencilSupport] at hres0
    have hcos_eq : r * Real.cos θ * Real.cos α + r * Real.sin θ * Real.sin α =
        r * Real.cos (α - θ) := by rw [Real.cos_sub]; ring
    rw [hcos_eq] at hres0
    rcases hres0 with h1 | h2
    · simp [(mul_eq_zero.mp h1).resolve_left hr0.ne']
    · simp [(mul_eq_zero.mp h2).resolve_left hr0.ne']
  rw [deriv_circlePencilWronskian_on_axis_at_zero_trig n hr_abs htrig0]
  have hcos_sin_ne : Real.cos (α - θ) ^ 2 - Real.sin (α - θ) ^ 2 ≠ 0 := by
    have hsc := Real.sin_sq_add_cos_sq (α - θ)
    rcases mul_eq_zero.mp htrig0 with hs | hc
    · rw [hs] at hsc ⊢; nlinarith
    · rw [hc] at hsc ⊢; nlinarith
  have hsin_lt : |r * Real.sin (α - θ)| < 1 := by
    rw [abs_mul, abs_of_pos hr0]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hr0.le) (by rwa [mul_one])
  have hu : 0 < 1 - (r * Real.sin (α - θ)) ^ 2 := one_sub_sq_pos_of_abs_lt_one hsin_lt
  have hsq_pos : 0 < Real.sqrt (1 - (r * Real.sin (α - θ)) ^ 2) := Real.sqrt_pos.mpr hu
  have hx_lt : |r * Real.cos (α - θ) / Real.sqrt (1 - (r * Real.sin (α - θ)) ^ 2)| < 1 := by
    rw [abs_div, abs_of_pos hsq_pos, div_lt_one hsq_pos]
    have hlt : (r * Real.cos (α - θ)) ^ 2 < 1 - (r * Real.sin (α - θ)) ^ 2 := by
      nlinarith [polar_sq_sum r (α - θ)]
    have hsq_r : |r * Real.cos (α - θ)| ^ 2 <
        (Real.sqrt (1 - (r * Real.sin (α - θ)) ^ 2)) ^ 2 := by
      rwa [sq_abs, Real.sq_sqrt hu.le]
    nlinarith [abs_nonneg (r * Real.cos (α - θ))]
  exact mul_ne_zero hcos_sin_ne
    (mul_ne_zero
      (div_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (nat_cast_ne_zero_of_one_le hn))
          (pow_ne_zero 2 hr0.ne')) hsq_pos.ne')
      (circleInflectionQuad_ne_zero hn hx_lt))

/-! #### Explicit 3-jet reparametrization identities -/

/-- Explicit 3-jet inversion at $r_0 = (0, 0)$ in the non-vertical case $1 - 2na \ne 0$:
substituting $\varepsilon = \frac{\tilde\varepsilon}{1 - 2na}
- \frac{na(1 - a^2)}{3(1 - 2na)^4}\tilde\varepsilon^3$ into
$\tilde\alpha_3(\varepsilon) = (1 - 2na)\varepsilon + \frac{na(1 - a^2)}{3}\varepsilon^3$ and
$p_3(\varepsilon) = a\varepsilon - \frac{a}{6}\varepsilon^3$ reproduces
$\tilde\varepsilon + O(\tilde\varepsilon^5)$ and $\frac{a}{1 - 2na}\tilde\varepsilon
- \frac{a(1 - 2na^3)}{6(1 - 2na)^4}\tilde\varepsilon^3 + O(\tilde\varepsilon^5)$. -/
theorem circleJet_zero_nonvertical_reparam (n : ℕ) {a : ℝ} (h1 : 1 - 2 * (n : ℝ) * a ≠ 0)
    (e : ℝ) :
    let c := 1 - 2 * (n : ℝ) * a
    let d := (n : ℝ) * a * (1 - a ^ 2) / (3 * c ^ 4)
    let ε := e / c - (n : ℝ) * a * (1 - a ^ 2) * e ^ 3 / (3 * c ^ 4)
    (c * ε + (n : ℝ) * a * (1 - a ^ 2) / 3 * ε ^ 3) - e =
      e ^ 5 * ((n : ℝ) * a * (1 - a ^ 2) / 3 *
        (-3 * (1 / c) ^ 2 * d + 3 * (1 / c) * d ^ 2 * e ^ 2 - d ^ 3 * e ^ 4)) ∧
    (a * ε - a / 6 * ε ^ 3) - (a / c * e - a * (1 - 2 * (n : ℝ) * a ^ 3) / (6 * c ^ 4) * e ^ 3) =
      e ^ 5 * (-(a / 6) *
        (-3 * (1 / c) ^ 2 * d + 3 * (1 / c) * d ^ 2 * e ^ 2 - d ^ 3 * e ^ 4)) := by
  dsimp only; constructor <;> field_simp [h1] <;> ring

/-- Exact 3-jet contact mismatch at $r_0 = (0, 0)$ in the non-vertical case: the difference
between the cubic coefficient of the reparametrized 3-jet and that of the tangent pencil curve
$p(\alpha) = \frac{a}{1 - 2na}\sin(\alpha - n\pi)$ factors through `circleInflectionQuad n a`,
and therefore never vanishes for $n \ge 1$ and $0 < |a| < 1$. -/
theorem circleJet_zero_nonvertical_mismatch {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    (ha0 : a ≠ 0) (ha1 : |a| < 1) (h1 : 1 - 2 * (n : ℝ) * a ≠ 0) :
    a * (1 - 2 * (n : ℝ) * a ^ 3) / (1 - 2 * (n : ℝ) * a) ^ 4 - a / (1 - 2 * (n : ℝ) * a) =
      2 * (n : ℝ) * a ^ 2 * circleInflectionQuad n a / (1 - 2 * (n : ℝ) * a) ^ 4 ∧
    a * (1 - 2 * (n : ℝ) * a ^ 3) / (1 - 2 * (n : ℝ) * a) ^ 4 ≠ a / (1 - 2 * (n : ℝ) * a) := by
  have heq :
      a * (1 - 2 * (n : ℝ) * a ^ 3) / (1 - 2 * (n : ℝ) * a) ^ 4 - a / (1 - 2 * (n : ℝ) * a) =
        2 * (n : ℝ) * a ^ 2 * circleInflectionQuad n a / (1 - 2 * (n : ℝ) * a) ^ 4 := by
    rw [circleInflectionQuad]; field_simp [h1]; ring
  refine ⟨heq, ?_⟩
  rw [← sub_ne_zero, heq]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (nat_cast_ne_zero_of_one_le hn))
      (pow_ne_zero 2 ha0)) (circleInflectionQuad_ne_zero hn ha1))
    (pow_ne_zero 4 h1)

/-- Explicit 3-jet inversion at $r_0 = (0, 0)$ in the vertical tangent case $1 - 2na = 0$:
substituting $\varepsilon = \frac{\tilde\varepsilon}{a} + \frac{\tilde\varepsilon^3}{6a^3}$ into
$p_3(\varepsilon) = a\varepsilon - \frac{a}{6}\varepsilon^3$ and
$\tilde\alpha_3(\varepsilon) = \frac{1 - a^2}{6}\varepsilon^3$ yields
$\tilde\varepsilon + O(\tilde\varepsilon^5)$ and
$\frac{1 - a^2}{6a^3}\tilde\varepsilon^3 + O(\tilde\varepsilon^5)$, with non-vanishing cubic
coefficient $\frac{1 - a^2}{6a^3} \ne 0$ for $0 < |a| < 1$. -/
theorem circleJet_zero_vertical_reparam {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| < 1) (e : ℝ) :
    let ε := e / a + e ^ 3 / (6 * a ^ 3)
    (a * ε - a / 6 * ε ^ 3) - e =
      e ^ 5 * (-(1 / (12 * a ^ 4)) - e ^ 2 / (72 * a ^ 6) - e ^ 4 / (1296 * a ^ 8)) ∧
    ((1 - a ^ 2) / 6 * ε ^ 3) - (1 - a ^ 2) / (6 * a ^ 3) * e ^ 3 =
      e ^ 5 * ((1 - a ^ 2) / 6 *
        (1 / (2 * a ^ 5) + e ^ 2 / (12 * a ^ 7) + e ^ 4 / (216 * a ^ 9))) ∧
    (1 - a ^ 2) / (6 * a ^ 3) ≠ 0 := by
  dsimp only
  exact ⟨by field_simp [ha0]; ring, by field_simp [ha0]; ring,
    div_ne_zero (one_sub_sq_pos_of_abs_lt_one ha1).ne'
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha0))⟩

/-- Explicit 3-jet inversion at $r_0 = (\pi/2, a)$: letting $c = \frac{a n}{\sqrt{1 - a^2}}$ and
substituting $\varepsilon = \tilde\varepsilon - c \tilde\varepsilon^2 + 2 c^2 \tilde\varepsilon^3$
into $\tilde\alpha_3(\varepsilon) = \varepsilon + c \varepsilon^2$ and
$p_3(\varepsilon) = a - \frac{a}{2}\varepsilon^2$ gives
$\tilde\varepsilon + O(\tilde\varepsilon^4)$ and
$a - \frac{a}{2}\tilde\varepsilon^2
  + \frac{a^2 n}{\sqrt{1 - a^2}}\tilde\varepsilon^3 + O(\tilde\varepsilon^4)$,
with non-vanishing cubic contact defect $\frac{a^2 n}{\sqrt{1 - a^2}} \ne 0$ for $n \ge 1$ and
$0 < |a| < 1$. -/
theorem circleJet_pi_div_two_reparam {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha0 : a ≠ 0) (ha1 : |a| < 1)
    (e : ℝ) :
    let c := a * (n : ℝ) / Real.sqrt (1 - a ^ 2)
    let ε := e - c * e ^ 2 + 2 * c ^ 2 * e ^ 3
    (ε + c * ε ^ 2) - e =
      e ^ 4 * (5 * c ^ 3 - 4 * c ^ 4 * e + 4 * c ^ 5 * e ^ 2) ∧
    (a - a / 2 * ε ^ 2) -
        (a - a / 2 * e ^ 2 + a ^ 2 * (n : ℝ) / Real.sqrt (1 - a ^ 2) * e ^ 3) =
      e ^ 4 * (-(a / 2) * (5 * c ^ 2 - 4 * c ^ 3 * e + 4 * c ^ 4 * e ^ 2)) ∧
    a ^ 2 * (n : ℝ) / Real.sqrt (1 - a ^ 2) ≠ 0 := by
  dsimp only
  have hsq : Real.sqrt (1 - a ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one ha1)).ne'
  refine ⟨by ring, by field_simp [hsq]; ring,
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) (nat_cast_ne_zero_of_one_le hn)) hsq⟩

end ThirdJetAndWronskian

end Papers.arxiv_2406_11074
