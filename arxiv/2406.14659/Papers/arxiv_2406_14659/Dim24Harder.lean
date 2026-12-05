module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14659.Dim24AuxInequalities
public import Papers.arxiv_2406_14659.Dim24EasyHard

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# `24`-Dimensional Harder Inequality and Main Theorem 1.2 (`\widetilde{\mathcal{L}}_{1, 0}`, `g`)

Completes Section 6.3 and proves Main Theorem 1.2 (`\label{thm:d24ineq}`) of `arXiv:2406.14659`
under standard Lean axioms: `\widetilde{\mathcal{L}}_{1, 0}` (`Ltilde10_d24`)
and `g` (`g_d24`), the derivative `hasDerivAt_g_d24`, endpoint positivity
`Ltilde10_d24_three_pi_div_ten_pos`, Serre derivative identities `\label{eqn:S18}` (`S18_identity`)
and `imagAxisSerreDeriv_thirty_Ltilde10_d24`, anti-Serre positivity `Ltilde10_d24_pos_on_Ioc` on
`(0, 3\pi / 10]`, cusp limit `tendsto_g_d24_nhdsGT_zero` as `t \to 0^+`, Proposition 6.6
(`prop_d24harder`, `\label{prop:d24harder}`, `\label{eqn:d24ineq3new2}`), `\label{eqn:d24ineq3new}`
and `\label{eqn:d24ineq3}` (`d24ineq3new`, `d24ineq3`), and Theorem 1.2 (`thm_d24ineq`).

## Main declarations

- `Ltilde10_d24`, `g_d24`, `hasDerivAt_g_d24`, `Ltilde10_d24_three_pi_div_ten_pos`.
- `S18_identity`, `imagAxisSerreDeriv_thirty_Ltilde10_d24`, `Ltilde10_d24_pos_on_Ioc`.
- `tendsto_g_d24_nhdsGT_zero`, `strictMonoOn_g_d24_Ioc`, `g_d24_pos_on_Ioc`, `prop_d24harder`,
  `d24ineq3new2`.
- `d24ineq3new_strict`, `d24ineq3new`, `d24ineq3_strict`, `d24ineq3`, `thm_d24ineq`.
- Source: `main.tex` (`arXiv:2406.14659`), §1 (Theorem 1.2) and
  §6.3 (Proposition 6.6). Errata: None.
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Derivative
open scoped MatrixGroups ModularForm Manifold

namespace Papers.arxiv_2406_14659

/-! ### 1. Definitions of `\widetilde{\mathcal{L}}_{1, 0}` and `g`, Derivative, and Endpoint Sign -/

/-- Modified imaginary-axis Wronskian `\widetilde{\mathcal{L}}_{1, 0}(it)` (`0` for `t \le 0`). -/
noncomputable def Ltilde10_d24 (t : ℝ) : ℝ :=
  if ht : 0 < t then (L10_d24 (imagAxis t ht)).re -
    725760 * (ModularForm.discriminant (imagAxis t ht)).re *
      ((serreDerivative 12 G_d24 (imagAxis t ht)).re *
          (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2)) -
        (G_d24 (imagAxis t ht)).re *
          (3 / (2 * Real.pi ^ 2 * t ^ 4) - 10 / (3 * Real.pi ^ 3 * t ^ 3)))
  else 0

/-- Defining equation for `Ltilde10_d24`. -/
theorem Ltilde10_d24_def (t : ℝ) : Ltilde10_d24 t =
    if ht : 0 < t then (L10_d24 (imagAxis t ht)).re -
      725760 * (ModularForm.discriminant (imagAxis t ht)).re *
        ((serreDerivative 12 G_d24 (imagAxis t ht)).re *
            (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2)) -
          (G_d24 (imagAxis t ht)).re *
            (3 / (2 * Real.pi ^ 2 * t ^ 4) - 10 / (3 * Real.pi ^ 3 * t ^ 3)))
    else 0 := by rfl

/-- Formula for `Ltilde10_d24 t` on `(0, \infty)`. -/
theorem Ltilde10_d24_of_pos {t : ℝ} (ht : 0 < t) : Ltilde10_d24 t =
    (L10_d24 (imagAxis t ht)).re - 725760 * (ModularForm.discriminant (imagAxis t ht)).re *
      ((serreDerivative 12 G_d24 (imagAxis t ht)).re *
          (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2)) -
        (G_d24 (imagAxis t ht)).re *
          (3 / (2 * Real.pi ^ 2 * t ^ 4) - 10 / (3 * Real.pi ^ 3 * t ^ 3))) := by
  simp [Ltilde10_d24_def, ht]

/-- Vanishing `Ltilde10_d24 t = 0` for `t \le 0`. -/
theorem Ltilde10_d24_of_nonpos {t : ℝ} (ht : t ≤ 0) : Ltilde10_d24 t = 0 := by
  simp [Ltilde10_d24_def, not_lt.mpr ht]

/-- Evaluation `Ltilde10_d24 0 = 0`. -/
@[simp] theorem Ltilde10_d24_zero : Ltilde10_d24 0 = 0 := Ltilde10_d24_of_nonpos le_rfl

/-- Modified normalized quotient difference function `g(t)` (`0` for `t \le 0`). -/
noncomputable def g_d24 (t : ℝ) : ℝ :=
  if ht : 0 < t then 432 / Real.pi ^ 2 - (F_d24 (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re -
    (725760 * (ModularForm.discriminant (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re) *
      (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2))
  else 0

/-- Defining equation for `g_d24`. -/
theorem g_d24_def (t : ℝ) : g_d24 t =
    if ht : 0 < t then 432 / Real.pi ^ 2 - (F_d24 (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re -
      (725760 * (ModularForm.discriminant (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re) *
        (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2))
    else 0 := by rfl

/-- Formula for `g_d24 t` on `(0, \infty)`. -/
theorem g_d24_of_pos {t : ℝ} (ht : 0 < t) : g_d24 t =
    432 / Real.pi ^ 2 - (F_d24 (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re -
      (725760 * (ModularForm.discriminant (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re) *
        (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2)) := by simp [g_d24_def, ht]

/-- Vanishing `g_d24 t = 0` for `t \le 0`. -/
theorem g_d24_of_nonpos {t : ℝ} (ht : t ≤ 0) : g_d24 t = 0 := by simp [g_d24_def, not_lt.mpr ht]

/-- Evaluation `g_d24 0 = 0`. -/
@[simp] theorem g_d24_zero : g_d24 0 = 0 := g_d24_of_nonpos le_rfl

private noncomputable def ratPoly1 (u : ℝ) : ℝ :=
  1 / (Real.pi * u ^ 3) - 10 / (3 * Real.pi ^ 2 * u ^ 2)
private noncomputable def ratPoly2 (u : ℝ) : ℝ :=
  3 / (2 * Real.pi ^ 2 * u ^ 4) - 10 / (3 * Real.pi ^ 3 * u ^ 3)
private noncomputable def ratPoly3 (u : ℝ) : ℝ :=
  3 / (Real.pi ^ 3 * u ^ 5) - 5 / (Real.pi ^ 4 * u ^ 4)

private lemma hasDerivAt_ratPoly1 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt ratPoly1 (-2 * Real.pi * ratPoly2 t) t := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 := (hasDerivAt_const t (1 : ℝ)).div ((hasDerivAt_pow 3 t).const_mul Real.pi)
    (mul_ne_zero hpi (pow_ne_zero 3 ht))
  have h2 := (hasDerivAt_const t (10 : ℝ)).div ((hasDerivAt_pow 2 t).const_mul (3 * Real.pi ^ 2))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)) (pow_ne_zero 2 ht))
  refine (h1.sub h2).congr_deriv ?_; simp only [ratPoly2, Nat.cast_ofNat]; field_simp; ring

private lemma hasDerivAt_ratPoly2 {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt ratPoly2 (-2 * Real.pi * ratPoly3 t) t := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 := (hasDerivAt_const t (3 : ℝ)).div ((hasDerivAt_pow 4 t).const_mul (2 * Real.pi ^ 2))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)) (pow_ne_zero 4 ht))
  have h2 := (hasDerivAt_const t (10 : ℝ)).div ((hasDerivAt_pow 3 t).const_mul (3 * Real.pi ^ 3))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hpi)) (pow_ne_zero 3 ht))
  refine (h1.sub h2).congr_deriv ?_; simp only [ratPoly3, Nat.cast_ofNat]; field_simp; ring

private lemma mdiff_F_d24 : MDiff F_d24 :=
  mdifferentiable_of_mem_quasiModularSubmodule F_d24_mem_quasiModularSubmodule
private lemma mdiff_G_d24 : MDiff G_d24 :=
  mdifferentiable_of_mem_quasiModularSubmodule G_d24_mem_quasiModularSubmodule

private lemma serreDerivative_twelve_G_d24_re {t : ℝ} (ht : 0 < t) :
    (serreDerivative 12 G_d24 (imagAxis t ht)).re =
      (D G_d24 (imagAxis t ht)).re - e2ImagAxis t * (G_d24 (imagAxis t ht)).re := by
  rw [serreDerivative_apply, E2_imagAxis_eq_ofReal ht]
  have h12 : (12 : ℂ) * 12⁻¹ * (e2ImagAxis t : ℂ) * G_d24 (imagAxis t ht) =
      (e2ImagAxis t : ℂ) * G_d24 (imagAxis t ht) := by ring
  rw [h12, Complex.sub_re, Complex.re_ofReal_mul]

/-- Derivative of `g(t)` along `(0, \infty)`:
`g'(t) = 2\pi \widetilde{\mathcal{L}}_{1, 0}(it) / G(it)^2`. -/
theorem hasDerivAt_g_d24 {t : ℝ} (ht : 0 < t) :
    HasDerivAt g_d24 (2 * Real.pi * Ltilde10_d24 t / (G_d24 (imagAxis t ht)).re ^ 2) t := by
  set f_re : ℝ → ℝ := fun u ↦ if hu : 0 < u then (F_d24 (imagAxis u hu)).re else 0
  set g_re : ℝ → ℝ := fun u ↦ if hu : 0 < u then (G_d24 (imagAxis u hu)).re else 0
  have hg_pos : 0 < g_re t := by
    simp only [g_re, ht, ↓reduceDIte]; exact isImagAxisPos_G_d24.re_pos t ht
  have hdf := hasDerivAt_re_comp_imagAxis mdiff_F_d24 ht
  have hdg := hasDerivAt_re_comp_imagAxis mdiff_G_d24 ht
  have hd_all := ((hasDerivAt_const t (432 / Real.pi ^ 2)).sub (hdf.div hdg hg_pos.ne')).sub
    ((((hasDerivAt_deltaImagAxis ht).const_mul 725760).div hdg hg_pos.ne').mul
      (hasDerivAt_ratPoly1 ht.ne'))
  refine (hd_all.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    simp only [Pi.sub_apply, Pi.div_apply, Pi.mul_apply, ratPoly1, hu, ↓reduceDIte,
      g_d24_of_pos hu, deltaImagAxis_of_pos hu]
  · have hL10 : (L10_d24 (imagAxis t ht)).re =
        (D F_d24 (imagAxis t ht)).re * (G_d24 (imagAxis t ht)).re -
          (F_d24 (imagAxis t ht)).re * (D G_d24 (imagAxis t ht)).re := by
      rw [L10_d24_apply, Complex.sub_re, Complex.mul_re, Complex.mul_re,
        isImagAxisPos_F_d24.im_eq_zero t ht, isImagAxisPos_G_d24.im_eq_zero t ht]; ring
    simp only [Pi.div_apply, ht, ↓reduceDIte]
    rw [Ltilde10_d24_of_pos ht, hL10, serreDerivative_twelve_G_d24_re ht, deltaImagAxis_of_pos ht]
    simp only [ratPoly1, ratPoly2]
    have hg_ne : (G_d24 (imagAxis t ht)).re ≠ 0 := (isImagAxisPos_G_d24.re_pos t ht).ne'
    field_simp; ring

/-- Endpoint positivity `\widetilde{\mathcal{L}}_{1, 0}(3\pi i / 10) > 0`. -/
theorem Ltilde10_d24_three_pi_div_ten_pos : 0 < Ltilde10_d24 (3 * Real.pi / 10) := by
  set t₀ : ℝ := 3 * Real.pi / 10; have ht₀ : 0 < t₀ := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hp0 : 1 / (Real.pi * t₀ ^ 3) - 10 / (3 * Real.pi ^ 2 * t₀ ^ 2) = 0 := by
    simp only [t₀]; field_simp; ring
  have hq0 : 3 / (2 * Real.pi ^ 2 * t₀ ^ 4) - 10 / (3 * Real.pi ^ 3 * t₀ ^ 3) =
      5000 / (81 * Real.pi ^ 6) := by simp only [t₀]; field_simp; ring
  rw [Ltilde10_d24_of_pos ht₀, hp0, hq0, mul_zero, zero_sub, mul_neg, sub_neg_eq_add]
  exact add_pos (isImagAxisPos_L10_d24.re_pos t₀ ht₀)
    (mul_pos (mul_pos (by positivity) (isImagAxisPos_discriminant.re_pos t₀ ht₀))
      (mul_pos (isImagAxisPos_G_d24.re_pos t₀ ht₀) (by positivity)))

/-! ### 2. Serre Derivative Identities `\label{eqn:S18}` and Anti-Serre Positivity -/

private lemma serreDerivative_fourteen_serreDerivative_twelve_G_d24 :
    serreDerivative 14 (serreDerivative 12 G_d24) -
        (1 / 3 : ℂ) • (EisensteinSeries.E2 * serreDerivative 12 G_d24) =
      (1 / 24 : ℂ) •
        (((37 : ℂ) • (ModularForm.E₄ : ℍ → ℂ) - EisensteinSeries.E2 ^ 2) * G_d24) := by
  have hS14G : MDiff (serreDerivative 14 G_d24) := serreDerivative_mdifferentiable 14 mdiff_G_d24
  have hE2G : MDiff (EisensteinSeries.E2 * G_d24) := E2_mdifferentiable.mul mdiff_G_d24
  have hsplit : serreDerivative 12 G_d24 =
      serreDerivative 14 G_d24 + (1 / 6 : ℂ) • (EisensteinSeries.E2 * G_d24) := by
    ext z; simp only [serreDerivative_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have h1 : serreDerivative 14 (serreDerivative 14 G_d24) = iteratedSerreDerivative 14 2 G_d24 +
      (1 / 6 : ℂ) • (EisensteinSeries.E2 * serreDerivative 14 G_d24) := by
    rw [iteratedSerreDerivative_two]
    ext z; simp only [serreDerivative_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have h2 : serreDerivative 14 (EisensteinSeries.E2 * G_d24) =
      serreDerivative 2 EisensteinSeries.E2 * G_d24 +
        EisensteinSeries.E2 * serreDerivative 12 G_d24 := by
    rw [show (14 : ℂ) = 2 + 12 by norm_num]
    exact serreDerivative_mul 2 12 E2_mdifferentiable mdiff_G_d24
  have hE2 : serreDerivative 2 EisensteinSeries.E2 =
      (-1 / 12 : ℂ) • (EisensteinSeries.E2 ^ 2 + (ModularForm.E₄ : ℍ → ℂ)) := by
    ext z; simp only [serreDerivative_apply, normalizedDerivOfComplex_E₂, Pi.sub_apply,
      Pi.smul_apply, Pi.add_apply, Pi.pow_apply, smul_eq_mul]; ring
  rw [hsplit, serreDerivative_add 14 hS14G (hE2G.const_smul _),
    serreDerivative_smul 14 _ hE2G, h1, d24ssg, h2, hE2, hsplit]
  ext z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-- Weight-`18` imaginary-axis Serre derivative identity for the `G`-bracket in `Ltilde10_d24`. -/
theorem S18_identity {t : ℝ} (ht : 0 < t) :
    imagAxisSerreDeriv 18
      (fun u : ℝ ↦ if hu : 0 < u then
        (serreDerivative 12 G_d24 (imagAxis u hu)).re *
          (1 / (Real.pi * u ^ 3) - 10 / (3 * Real.pi ^ 2 * u ^ 2)) -
        (G_d24 (imagAxis u hu)).re *
          (3 / (2 * Real.pi ^ 2 * u ^ 4) - 10 / (3 * Real.pi ^ 3 * u ^ 3))
      else 0) t =
    ((37 * (ModularForm.E₄ (imagAxis t ht)).re - e2ImagAxis t ^ 2) / 24 *
        (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2)) +
      e2ImagAxis t * (3 / (4 * Real.pi ^ 2 * t ^ 4) - 5 / (3 * Real.pi ^ 3 * t ^ 3)) -
      (3 / (Real.pi ^ 3 * t ^ 5) - 5 / (Real.pi ^ 4 * t ^ 4))) *
      (G_d24 (imagAxis t ht)).re := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  set g_re : ℝ → ℝ := fun u ↦ if hu : 0 < u then (G_d24 (imagAxis u hu)).re else 0
  set s12g_re : ℝ → ℝ := fun u ↦
    if hu : 0 < u then (serreDerivative 12 G_d24 (imagAxis u hu)).re else 0
  have hS12_md : MDiff (serreDerivative 12 G_d24) := serreDerivative_mdifferentiable 12 mdiff_G_d24
  have hg_diff := (hasDerivAt_re_comp_imagAxis mdiff_G_d24 ht).differentiableAt
  have hs12_diff := (hasDerivAt_re_comp_imagAxis hS12_md ht).differentiableAt
  have hp_diff := (hasDerivAt_ratPoly1 ht.ne').differentiableAt
  have hq_diff := (hasDerivAt_ratPoly2 ht.ne').differentiableAt
  have hm1 : DifferentiableAt ℝ (fun u ↦ s12g_re u * ratPoly1 u) t := hs12_diff.mul hp_diff
  have hm2 : DifferentiableAt ℝ (fun u ↦ g_re u * ratPoly2 u) t := hg_diff.mul hq_diff
  have hev : (fun u : ℝ ↦ if hu : 0 < u then
        (serreDerivative 12 G_d24 (imagAxis u hu)).re *
          (1 / (Real.pi * u ^ 3) - 10 / (3 * Real.pi ^ 2 * u ^ 2)) -
        (G_d24 (imagAxis u hu)).re *
          (3 / (2 * Real.pi ^ 2 * u ^ 4) - 10 / (3 * Real.pi ^ 3 * u ^ 3))
      else 0) =ᶠ[𝓝 t] fun u ↦ s12g_re u * ratPoly1 u - g_re u * ratPoly2 u := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    simp only [s12g_re, g_re, ratPoly1, ratPoly2, hu, ↓reduceDIte]
  rw [imagAxisSerreDeriv_congr_nhds 18 hev, imagAxisSerreDeriv_sub 18 hm1 hm2,
    show (18 : ℝ) = 14 + 4 by norm_num, imagAxisSerreDeriv_mul 14 4 hs12_diff hp_diff,
    show (14 : ℝ) + 4 = 12 + 6 by norm_num, imagAxisSerreDeriv_mul 12 6 hg_diff hq_diff]
  have hs14 : imagAxisSerreDeriv 14 s12g_re t =
      (serreDerivative 14 (serreDerivative 12 G_d24) (imagAxis t ht)).re := by
    simpa [s12g_re] using imagAxisSerreDeriv_re_comp_imagAxis hS12_md 14 ht
  have hs12 : imagAxisSerreDeriv 12 g_re t = (serreDerivative 12 G_d24 (imagAxis t ht)).re := by
    simpa [g_re] using imagAxisSerreDeriv_re_comp_imagAxis mdiff_G_d24 12 ht
  have hp_serre : imagAxisSerreDeriv 4 ratPoly1 t =
      ratPoly2 t - (1 / 3) * e2ImagAxis t * ratPoly1 t := by
    rw [imagAxisSerreDeriv_of_hasDerivAt 4 (hasDerivAt_ratPoly1 ht.ne')]; field_simp; ring
  have hq_serre : imagAxisSerreDeriv 6 ratPoly2 t =
      ratPoly3 t - (1 / 2) * e2ImagAxis t * ratPoly2 t := by
    rw [imagAxisSerreDeriv_of_hasDerivAt 6 (hasDerivAt_ratPoly2 ht.ne')]; field_simp; ring
  have hcomb : (serreDerivative 14 (serreDerivative 12 G_d24) (imagAxis t ht)).re -
      (1 / 3) * e2ImagAxis t * (serreDerivative 12 G_d24 (imagAxis t ht)).re =
      (37 * (ModularForm.E₄ (imagAxis t ht)).re - e2ImagAxis t ^ 2) / 24 *
        (G_d24 (imagAxis t ht)).re := by
    have hc := congrArg Complex.re
      (congrFun serreDerivative_fourteen_serreDerivative_twelve_G_d24 (imagAxis t ht))
    obtain ⟨e4, _, he4⟩ := isImagAxisPos_E4 t ht; obtain ⟨gv, _, hgv⟩ := isImagAxisPos_G_d24 t ht
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul,
      E2_imagAxis_eq_ofReal ht, he4, hgv] at hc ⊢
    rw [show (1 / 3 : ℂ) * ((e2ImagAxis t : ℂ) * serreDerivative 12 G_d24 (imagAxis t ht)) =
        ((1 / 3 * e2ImagAxis t : ℝ) : ℂ) * serreDerivative 12 G_d24 (imagAxis t ht) by
          push_cast; ring,
      show (1 / 24 : ℂ) * ((37 * (e4 : ℂ) - (e2ImagAxis t : ℂ) ^ 2) * (gv : ℂ)) =
        (((37 * e4 - e2ImagAxis t ^ 2) / 24 * gv : ℝ) : ℂ) by push_cast; ring,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hc
    simpa [Complex.ofReal_re] using hc
  rw [hs14, hs12, hp_serre, hq_serre]; simp only [ht, ↓reduceDIte]
  rw [show (serreDerivative 14 (serreDerivative 12 G_d24) (imagAxis t ht)).re * ratPoly1 t +
      (serreDerivative 12 G_d24 (imagAxis t ht)).re *
        (ratPoly2 t - 1 / 3 * e2ImagAxis t * ratPoly1 t) -
      ((serreDerivative 12 G_d24 (imagAxis t ht)).re * ratPoly2 t +
        (G_d24 (imagAxis t ht)).re * (ratPoly3 t - 1 / 2 * e2ImagAxis t * ratPoly2 t)) =
      ((serreDerivative 14 (serreDerivative 12 G_d24) (imagAxis t ht)).re -
        1 / 3 * e2ImagAxis t * (serreDerivative 12 G_d24 (imagAxis t ht)).re) * ratPoly1 t +
      (G_d24 (imagAxis t ht)).re * (1 / 2 * e2ImagAxis t * ratPoly2 t - ratPoly3 t) by ring, hcomb]
  simp only [ratPoly1, ratPoly2, ratPoly3]; ring

private lemma differentiableAt_Ltilde10_d24_bracket {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (fun u : ℝ ↦ if hu : 0 < u then
      (serreDerivative 12 G_d24 (imagAxis u hu)).re *
        (1 / (Real.pi * u ^ 3) - 10 / (3 * Real.pi ^ 2 * u ^ 2)) -
      (G_d24 (imagAxis u hu)).re * (3 / (2 * Real.pi ^ 2 * u ^ 4) - 10 / (3 * Real.pi ^ 3 * u ^ 3))
    else 0) t := by
  have hs12 := (hasDerivAt_re_comp_imagAxis
    (serreDerivative_mdifferentiable 12 mdiff_G_d24) ht).differentiableAt
  have hg := (hasDerivAt_re_comp_imagAxis mdiff_G_d24 ht).differentiableAt
  refine ((hs12.mul (hasDerivAt_ratPoly1 ht.ne').differentiableAt).sub
    (hg.mul (hasDerivAt_ratPoly2 ht.ne').differentiableAt)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
  simp only [Pi.sub_apply, Pi.mul_apply, hu, ↓reduceDIte, ratPoly1, ratPoly2]

private lemma differentiableAt_Ltilde10_d24 {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ Ltilde10_d24 t := by
  have hL10 := (hasDerivAt_re_comp_imagAxis
    (mdifferentiable_of_mem_quasiModularSubmodule L10_d24_mem_quasiModularSubmodule)
    ht).differentiableAt
  have hΔ := (hasDerivAt_deltaImagAxis ht).differentiableAt
  refine (hL10.sub ((hΔ.mul (differentiableAt_Ltilde10_d24_bracket ht)).const_mul
    725760)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
  simp only [Pi.sub_apply, Pi.mul_apply, hu, ↓reduceDIte, Ltilde10_d24_of_pos hu,
    deltaImagAxis_of_pos hu]; ring

/-- Factorization `\partial_{30} \widetilde{\mathcal{L}}_{1, 0}(it) =
725760 \Delta(it) G(it) h(t)` for `t > 0`. -/
theorem imagAxisSerreDeriv_thirty_Ltilde10_d24 {t : ℝ} (ht : 0 < t) :
    imagAxisSerreDeriv 30 Ltilde10_d24 t =
      725760 * deltaImagAxis t * (G_d24 (imagAxis t ht)).re * h_d24 t := by
  set l10_re : ℝ → ℝ := fun u ↦ if hu : 0 < u then (L10_d24 (imagAxis u hu)).re else 0
  set brk : ℝ → ℝ := fun u ↦ if hu : 0 < u then
    (serreDerivative 12 G_d24 (imagAxis u hu)).re *
      (1 / (Real.pi * u ^ 3) - 10 / (3 * Real.pi ^ 2 * u ^ 2)) -
    (G_d24 (imagAxis u hu)).re * (3 / (2 * Real.pi ^ 2 * u ^ 4) - 10 / (3 * Real.pi ^ 3 * u ^ 3))
  else 0
  have hL10_md := mdifferentiable_of_mem_quasiModularSubmodule L10_d24_mem_quasiModularSubmodule
  have hl10_diff : DifferentiableAt ℝ l10_re t :=
    (hasDerivAt_re_comp_imagAxis hL10_md ht).differentiableAt
  have hbrk_diff : DifferentiableAt ℝ brk t := differentiableAt_Ltilde10_d24_bracket ht
  have hrhs_diff : DifferentiableAt ℝ (fun u ↦ 725760 * (deltaImagAxis u * brk u)) t :=
    ((hasDerivAt_deltaImagAxis ht).differentiableAt.mul hbrk_diff).const_mul 725760
  have hev : Ltilde10_d24 =ᶠ[𝓝 t] fun u ↦ l10_re u - 725760 * (deltaImagAxis u * brk u) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
    simp only [l10_re, brk, hu, ↓reduceDIte, Ltilde10_d24_of_pos hu, deltaImagAxis_of_pos hu]; ring
  have hL20 : imagAxisSerreDeriv 30 l10_re t =
      725760 * 7560 * deltaImagAxis t * (X8_2 (imagAxis t ht)).re * (G_d24 (imagAxis t ht)).re := by
    have hs := imagAxisSerreDeriv_re_comp_imagAxis hL10_md 30 ht
    simp only [l10_re]
    rw [hs, show ((30 : ℝ) : ℂ) = 30 by norm_num, ← L20_d24_apply, congrFun d24L20 (imagAxis t ht)]
    obtain ⟨x8, _, hx8⟩ := isImagAxisPos_X8_2 t ht; obtain ⟨gv, _, hgv⟩ := isImagAxisPos_G_d24 t ht
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, discriminant_imagAxis_eq_ofReal ht,
      hx8, hgv]
    have hcast : ((2 ^ 11 * 3 ^ 7 * 5 ^ 2 * 7 ^ 2 : ℕ) : ℂ) * (deltaImagAxis t * x8 * gv) =
        ((725760 * 7560 * deltaImagAxis t * x8 * gv : ℝ) : ℂ) := by push_cast; norm_num; ring
    rw [hcast, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
  rw [imagAxisSerreDeriv_congr_nhds 30 hev, imagAxisSerreDeriv_sub 30 hl10_diff hrhs_diff,
    imagAxisSerreDeriv_const_mul 30 725760 _ t,
    imagAxisSerreDeriv_deltaImagAxis_mul 30 ht hbrk_diff,
    show (30 : ℝ) - 12 = 18 by norm_num, hL20, S18_identity ht, h_d24_of_pos ht]; ring

/-- Strict positivity `\widetilde{\mathcal{L}}_{1, 0}(it) > 0` for all `t \in (0, 3\pi / 10]`
via anti-Serre positivity (`antiSerre_pos_on_Ioc`) and `h_d24_pos_on_Ioc`. -/
theorem Ltilde10_d24_pos_on_Ioc {t : ℝ} (ht : t ∈ Set.Ioc 0 (3 * Real.pi / 10)) :
    0 < Ltilde10_d24 t := by
  refine antiSerre_pos_on_Ioc (k := 30)
    (fun u hu ↦ (differentiableAt_Ltilde10_d24 hu.1).continuousAt.continuousWithinAt)
    (fun u hu ↦ (differentiableAt_Ltilde10_d24 hu.1).differentiableWithinAt)
    Ltilde10_d24_three_pi_div_ten_pos (fun u hu ↦ ?_) t ht
  rw [imagAxisSerreDeriv_thirty_Ltilde10_d24 hu.1]
  exact mul_pos (mul_pos (mul_pos (by positivity) (deltaImagAxis_pos hu.1))
    (isImagAxisPos_G_d24.re_pos u hu.1)) (h_d24_pos_on_Ioc ⟨hu.1, hu.2.le⟩)

/-! ### 3. Cusp Limit as `t \to 0^+`, Proposition 6.6 (`\label{prop:d24harder}`), and `(29)` -/

/-- Right-hand cusp limit `\lim_{t \to 0^+} g(t) = 0`. -/
theorem tendsto_g_d24_nhdsGT_zero : Tendsto g_d24 (𝓝[>] 0) (𝓝 0) := by
  have hΔ_mem : (ModularForm.discriminant : ℍ → ℂ) ∈ ModularForm.quasiModularSubmodule ⊤ 12 0 :=
    (isPosQuasiModular_iff.mp discriminant_posQuasiModular_not_completelyPos.1).1
  have hΔ1 := tendsto_pow_mul_cusp_quasiModular_atTop (by trivial) hΔ_mem
    TauCeti.ModularForm.discriminant_qExpansion_coeff_zero 1
  have hΔ0 := tendsto_pow_mul_cusp_quasiModular_atTop (by trivial) hΔ_mem
    TauCeti.ModularForm.discriminant_qExpansion_coeff_zero 0
  have toAxis {A : ℍ → ℂ} {c : ℂ} (h : Tendsto A atImInfty (𝓝 c)) :
      Tendsto (fun t : ℝ ↦ if ht : 0 < t then A (imagAxis t ht) else 0) atTop (𝓝 c) :=
    (h.comp tendsto_imagAxis_atImInfty).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; simp [ht])
  have hH2 := toAxis tendsto_H2_atImInfty; have hH4 := toAxis tendsto_H4_atImInfty
  have hnum := ((hΔ1.const_mul (1 / (Real.pi : ℂ))).sub
    (hΔ0.const_mul (10 / (3 * (Real.pi : ℂ) ^ 2)))).const_mul (725760 : ℂ)
  have hden := (hH4.pow 5).mul ((((hH4.pow 2).const_mul 2).add ((hH4.mul hH2).const_mul 7)).add
    ((hH2.pow 2).const_mul 7))
  have hthird_inv : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      (725760 * ModularForm.discriminant (imagAxis (1 / t) (one_div_pos.mpr ht)) /
          G_d24 (imagAxis (1 / t) (one_div_pos.mpr ht))) *
        (1 / ((Real.pi : ℂ) * ((1 / t : ℝ) : ℂ) ^ 3) -
          10 / (3 * (Real.pi : ℂ) ^ 2 * ((1 / t : ℝ) : ℂ) ^ 2))
      else 0) atTop (𝓝 0) := by
    have hdiv := hnum.div hden (by norm_num)
    rw [show (725760 : ℂ) * (1 / (Real.pi : ℂ) * 0 - 10 / (3 * (Real.pi : ℂ) ^ 2) * 0) /
        (1 ^ 5 * (2 * 1 ^ 2 + 7 * (1 * 0) + 7 * 0 ^ 2)) = 0 by norm_num] at hdiv
    refine hdiv.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Pi.div_apply, ht, ↓reduceDIte, discriminant_imagAxis_inv t ht,
      G_d24_imagAxis_inv t ht, pow_one, pow_zero, one_mul, Complex.ofReal_div, Complex.ofReal_one]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [← mul_div_mul_left _ _ (pow_ne_zero 14 ht_ne)]
    have hnum_eq : (t : ℂ) ^ 14 * ((725760 : ℂ) * (1 / (Real.pi : ℂ) *
          ((t : ℂ) * ModularForm.discriminant (imagAxis t ht)) -
          10 / (3 * (Real.pi : ℂ) ^ 2) * ModularForm.discriminant (imagAxis t ht))) =
        (725760 * ((t : ℂ) ^ 12 * ModularForm.discriminant (imagAxis t ht))) *
          (1 / ((Real.pi : ℂ) * (1 / (t : ℂ)) ^ 3) -
            10 / (3 * (Real.pi : ℂ) ^ 2 * (1 / (t : ℂ)) ^ 2)) := by field_simp
    rw [hnum_eq, mul_div_right_comm]; congr 2; ring
  have hthird_c : Tendsto (fun u : ℝ ↦ if hu : 0 < u then
      (725760 * ModularForm.discriminant (imagAxis u hu) / G_d24 (imagAxis u hu)) *
        (1 / ((Real.pi : ℂ) * (u : ℂ) ^ 3) - 10 / (3 * (Real.pi : ℂ) ^ 2 * (u : ℂ) ^ 2))
      else 0) (𝓝[>] 0) (𝓝 0) :=
    (hthird_inv.comp tendsto_inv_nhdsGT_zero).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      simp [Function.comp_apply, hu, inv_pos.mpr hu, one_div]
  have hthird : Tendsto (fun u : ℝ ↦ if hu : 0 < u then
      (725760 * (ModularForm.discriminant (imagAxis u hu)).re / (G_d24 (imagAxis u hu)).re) *
        (1 / (Real.pi * u ^ 3) - 10 / (3 * Real.pi ^ 2 * u ^ 2))
      else 0) (𝓝[>] 0) (𝓝 0) := by
    have hc := Complex.continuous_re.continuousAt.tendsto.comp hthird_c
    rw [Complex.zero_re] at hc; refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    obtain ⟨dv, _, hdv⟩ := isImagAxisPos_discriminant u hu
    obtain ⟨gv, _, hgv⟩ := isImagAxisPos_G_d24 u hu
    simp only [Function.comp_apply, hu, ↓reduceDIte, hdv, hgv]; norm_cast
  have hfirst : Tendsto (fun u : ℝ ↦ if hu : 0 < u then
      432 / Real.pi ^ 2 - (F_d24 (imagAxis u hu)).re / (G_d24 (imagAxis u hu)).re else 0)
      (𝓝[>] 0) (𝓝 0) := by
    have hs := tendsto_const_nhds (x := 432 / Real.pi ^ 2).sub prop_d24limit
    rw [sub_self] at hs; refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); simp [hu]
  have hall := hfirst.sub hthird; rw [sub_zero] at hall; refine hall.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); simp [hu, g_d24_of_pos hu]

/-- Strict monotonicity of `g_d24` on `(0, 3\pi / 10]`. -/
theorem strictMonoOn_g_d24_Ioc : StrictMonoOn g_d24 (Set.Ioc 0 (3 * Real.pi / 10)) := by
  have hcont : ContinuousOn g_d24 (Set.Ioc 0 (3 * Real.pi / 10)) :=
    fun t ht ↦ (hasDerivAt_g_d24 ht.1).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (3 * Real.pi / 10)) hcont fun t ht ↦ ?_
  rw [interior_Ioc] at ht; rw [(hasDerivAt_g_d24 ht.1).deriv]
  exact div_pos (mul_pos (by positivity) (Ltilde10_d24_pos_on_Ioc ⟨ht.1, ht.2.le⟩))
    (sq_pos_of_pos (isImagAxisPos_G_d24.re_pos t ht.1))

/-- Strict positivity `g(t) > 0` for all `t \in (0, 3\pi / 10]`. -/
theorem g_d24_pos_on_Ioc {t : ℝ} (ht : t ∈ Set.Ioc 0 (3 * Real.pi / 10)) : 0 < g_d24 t := by
  have ht2 : t / 2 ∈ Set.Ioc 0 (3 * Real.pi / 10) :=
    ⟨half_pos ht.1, (half_lt_self ht.1).le.trans ht.2⟩
  have hge0 : 0 ≤ g_d24 (t / 2) := le_of_tendsto tendsto_g_d24_nhdsGT_zero <| by
    filter_upwards [Ioo_mem_nhdsGT (half_pos ht.1)] with u hu
    exact (strictMonoOn_g_d24_Ioc ⟨hu.1, hu.2.le.trans ht2.2⟩ ht2 hu.2).le
  exact lt_of_le_of_lt hge0 (strictMonoOn_g_d24_Ioc ht2 ht (half_lt_self ht.1))

/-- Monotonicity, right cusp limit `0`, and strict positivity of `g` on `(0, 3\pi / 10]` and
`(0, 3\pi / 10)`. -/
theorem prop_d24harder :
    StrictMonoOn g_d24 (Set.Ioc 0 (3 * Real.pi / 10)) ∧
      Tendsto g_d24 (𝓝[>] 0) (𝓝 0) ∧
      ∀ t ∈ Set.Ioo 0 (3 * Real.pi / 10), 0 < g_d24 t :=
  ⟨strictMonoOn_g_d24_Ioc, tendsto_g_d24_nhdsGT_zero,
    fun _ ht ↦ g_d24_pos_on_Ioc ⟨ht.1, ht.2.le⟩⟩

/-- Reduced homogeneous-weight inequality for `0 < t < 3\pi / 10`. -/
theorem d24ineq3new2 {t : ℝ} (ht : 0 < t) (hlt : t < 3 * Real.pi / 10) :
    (ModularForm.discriminant (imagAxis t ht)).im = 0 ∧
      (725760 * (ModularForm.discriminant (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re) *
          (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2)) <
        432 / Real.pi ^ 2 - (F_d24 (imagAxis t ht)).re / (G_d24 (imagAxis t ht)).re := by
  have hg := prop_d24harder.2.2 t ⟨ht, hlt⟩
  exact ⟨isImagAxisPos_discriminant.im_eq_zero t ht, by rwa [g_d24_of_pos ht, sub_pos] at hg⟩

/-! ### 4. Harder `24`-Dimensional Inequality and Main Theorem 1.2 (`\label{thm:d24ineq}`) -/

/-- Strict normalized third `24`-dimensional inequality for all `t \ge 1`. -/
theorem d24ineq3new_strict {t : ℝ} (ht : 1 ≤ t) :
    (ModularForm.discriminant (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).im =
        0 ∧
      (725760 / Real.pi) * Real.exp (2 * Real.pi * t) * (t - 10 / (3 * Real.pi)) <
        t ^ 10 * (-(F_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re /
            (ModularForm.discriminant
              (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re ^ 2 +
          (432 / Real.pi ^ 2) *
            ((G_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re /
              (ModularForm.discriminant
                (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re ^ 2)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht; have hu : 0 < 1 / t := one_div_pos.mpr ht0
  refine ⟨isImagAxisPos_discriminant.im_eq_zero (1 / t) hu, ?_⟩
  set Δu := (ModularForm.discriminant (imagAxis (1 / t) hu)).re
  have hΔu : 0 < Δu := isImagAxisPos_discriminant.re_pos (1 / t) hu
  rcases le_or_gt t (10 / (3 * Real.pi)) with hle | hgt
  · have hrhs_nonpos :
        (725760 / Real.pi) * Real.exp (2 * Real.pi * t) * (t - 10 / (3 * Real.pi)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
    have hnum_pos : 0 < -(F_d24 (imagAxis (1 / t) hu)).re +
        (432 / Real.pi ^ 2) * (G_d24 (imagAxis (1 / t) hu)).re := by linarith [d24ineq2new hu]
    have hlhs_pos : 0 < t ^ 10 * (-(F_d24 (imagAxis (1 / t) hu)).re / Δu ^ 2 +
        (432 / Real.pi ^ 2) * ((G_d24 (imagAxis (1 / t) hu)).re / Δu ^ 2)) := by
      rw [show -(F_d24 (imagAxis (1 / t) hu)).re / Δu ^ 2 +
          (432 / Real.pi ^ 2) * ((G_d24 (imagAxis (1 / t) hu)).re / Δu ^ 2) =
          (-(F_d24 (imagAxis (1 / t) hu)).re +
            (432 / Real.pi ^ 2) * (G_d24 (imagAxis (1 / t) hu)).re) / Δu ^ 2 by ring]
      exact mul_pos (pow_pos ht0 10) (div_pos hnum_pos (sq_pos_of_pos hΔu))
    exact hrhs_nonpos.trans_lt hlhs_pos
  · have hu_lt : 1 / t < 3 * Real.pi / 10 := by
      have h1 := one_div_lt_one_div_of_lt (by positivity : 0 < 10 / (3 * Real.pi)) hgt
      rwa [one_div_div] at h1
    have hineq2 := (d24ineq3new2 hu hu_lt).2
    set Gu := (G_d24 (imagAxis (1 / t) hu)).re
    have hGu : 0 < Gu := isImagAxisPos_G_d24.re_pos (1 / t) hu
    set Δt := (ModularForm.discriminant (imagAxis t ht0)).re
    have hΔt : 0 < Δt := isImagAxisPos_discriminant.re_pos t ht0
    have hΔ_inv : Δu = t ^ 12 * Δt := by
      dsimp only [Δu, Δt]; rw [← deltaImagAxis_of_pos hu, ← deltaImagAxis_of_pos ht0]
      exact deltaImagAxis_inv ht0
    have hexp_lt : Real.exp (2 * Real.pi * t) < 1 / Δt := (lt_div_iff₀ hΔt).mpr <| by
      calc Real.exp (2 * Real.pi * t) * Δt
          < Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) :=
            mul_lt_mul_of_pos_left (discriminant_imagAxis_lt_exp t ht0).2 (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hstep1 : (725760 / Real.pi) * Real.exp (2 * Real.pi * t) * (t - 10 / (3 * Real.pi)) <
        (725760 / Real.pi) * (1 / Δt) * (t - 10 / (3 * Real.pi)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp_lt (by positivity)) (sub_pos.mpr hgt)
    have hmul := mul_lt_mul_of_pos_right hineq2
      (div_pos (mul_pos (pow_pos ht0 10) hGu) (sq_pos_of_pos hΔu))
    have hlhs_eq : (725760 * Δu / Gu) *
          (1 / (Real.pi * (1 / t) ^ 3) - 10 / (3 * Real.pi ^ 2 * (1 / t) ^ 2)) *
          (t ^ 10 * Gu / Δu ^ 2) =
        (725760 / Real.pi) * (1 / Δt) * (t - 10 / (3 * Real.pi)) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have ht_ne : t ≠ 0 := ht0.ne'
      have hGu_ne : Gu ≠ 0 := hGu.ne'; have hΔt_ne : Δt ≠ 0 := hΔt.ne'
      rw [hΔ_inv]; field_simp
    have hrhs_eq : (432 / Real.pi ^ 2 - (F_d24 (imagAxis (1 / t) hu)).re / Gu) *
          (t ^ 10 * Gu / Δu ^ 2) =
        t ^ 10 * (-(F_d24 (imagAxis (1 / t) hu)).re / Δu ^ 2 +
          (432 / Real.pi ^ 2) * (Gu / Δu ^ 2)) := by
      have hGu_ne : Gu ≠ 0 := hGu.ne'; have hΔu_ne : Δu ≠ 0 := hΔu.ne'; field_simp; ring
    rw [hlhs_eq, hrhs_eq] at hmul; exact hstep1.trans hmul

/-- Normalized third `24`-dimensional inequality for all `t \ge 1`. -/
theorem d24ineq3new {t : ℝ} (ht : 1 ≤ t) :
    (725760 / Real.pi) * Real.exp (2 * Real.pi * t) * (t - 10 / (3 * Real.pi)) ≤
      t ^ 10 * (-(F_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re /
          (ModularForm.discriminant
            (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re ^ 2 +
        (432 / Real.pi ^ 2) *
          ((G_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re /
            (ModularForm.discriminant
              (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re ^ 2)) :=
  (d24ineq3new_strict ht).2.le

private lemma varphi_psiS_d24_re_eq_div {u : ℝ} (hu : 0 < u) :
    (varphi_d24 (imagAxis u hu)).re =
        -(F_d24 (imagAxis u hu)).re / (ModularForm.discriminant (imagAxis u hu)).re ^ 2 ∧
      (psiS_d24 (imagAxis u hu)).re =
        -(G_d24 (imagAxis u hu)).re / (ModularForm.discriminant (imagAxis u hu)).re ^ 2 := by
  have hφ := congrArg Complex.re (varphi_d24_eq_neg_F_d24_div_discriminant_sq (imagAxis u hu))
  have hψ := congrArg Complex.re (psiS_d24_eq_neg_G_d24_div_discriminant_sq (imagAxis u hu))
  rw [discriminant_imagAxis_eq_ofReal hu,
    show -F_d24 (imagAxis u hu) / (deltaImagAxis u : ℂ) ^ 2 =
      ((-1 / deltaImagAxis u ^ 2 : ℝ) : ℂ) * F_d24 (imagAxis u hu) by push_cast; ring,
    Complex.re_ofReal_mul, deltaImagAxis_of_pos hu] at hφ
  rw [discriminant_imagAxis_eq_ofReal hu,
    show -G_d24 (imagAxis u hu) / (deltaImagAxis u : ℂ) ^ 2 =
      ((-1 / deltaImagAxis u ^ 2 : ℝ) : ℂ) * G_d24 (imagAxis u hu) by push_cast; ring,
    Complex.re_ofReal_mul, deltaImagAxis_of_pos hu] at hψ
  exact ⟨by rw [hφ]; ring, by rw [hψ]; ring⟩

/-- Reality and strict third `24`-dimensional inequality for all `t \ge 1`. -/
theorem d24ineq3_strict {t : ℝ} (ht : 1 ≤ t) :
    (varphi_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).im = 0 ∧
      (psiS_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).im = 0 ∧
      (725760 / Real.pi) * Real.exp (2 * Real.pi * t) * (t - 10 / (3 * Real.pi)) <
        t ^ 10 * ((varphi_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re -
          (432 / Real.pi ^ 2) *
            (psiS_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re) := by
  have hu : 0 < 1 / t := one_div_pos.mpr (zero_lt_one.trans_le ht)
  obtain ⟨hφ, hψ⟩ := varphi_psiS_d24_re_eq_div hu
  refine ⟨(d24ineq1 hu).1, (d24ineq1 hu).2.1, ?_⟩
  rw [hφ, hψ, show -(F_d24 (imagAxis (1 / t) hu)).re /
        (ModularForm.discriminant (imagAxis (1 / t) hu)).re ^ 2 -
      (432 / Real.pi ^ 2) * (-(G_d24 (imagAxis (1 / t) hu)).re /
        (ModularForm.discriminant (imagAxis (1 / t) hu)).re ^ 2) =
      -(F_d24 (imagAxis (1 / t) hu)).re /
        (ModularForm.discriminant (imagAxis (1 / t) hu)).re ^ 2 +
      (432 / Real.pi ^ 2) * ((G_d24 (imagAxis (1 / t) hu)).re /
        (ModularForm.discriminant (imagAxis (1 / t) hu)).re ^ 2) by ring]
  exact (d24ineq3new_strict ht).2

/-- Third `24`-dimensional inequality for all `t \ge 1`. -/
theorem d24ineq3 {t : ℝ} (ht : 1 ≤ t) :
    (725760 / Real.pi) * Real.exp (2 * Real.pi * t) * (t - 10 / (3 * Real.pi)) ≤
      t ^ 10 * ((varphi_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re -
        (432 / Real.pi ^ 2) *
          (psiS_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re) :=
  (d24ineq3_strict ht).2.2.le

/-- All three `24`-dimensional modular form inequalities along the positive imaginary axis:
`\varphi(it)` and `\psi_S(it)` are real-valued, satisfy
`\varphi(it) + (432 / \pi^2) \psi_S(it) < 0` and `\varphi(it) - (432 / \pi^2) \psi_S(it) > 0`
for all `t > 0`, and satisfy `(725760 / \pi) e^{2\pi t} (t - 10 / (3\pi)) \le
t^{10} (\varphi(i / t) - (432 / \pi^2) \psi_S(i / t))` for all `t \ge 1`. -/
theorem thm_d24ineq :
    (∀ (t : ℝ) (ht : 0 < t),
      (varphi_d24 (imagAxis t ht)).im = 0 ∧ (psiS_d24 (imagAxis t ht)).im = 0) ∧
    (∀ (t : ℝ) (ht : 0 < t),
      (varphi_d24 (imagAxis t ht)).re + (432 / Real.pi ^ 2) * (psiS_d24 (imagAxis t ht)).re < 0) ∧
    (∀ (t : ℝ) (ht : 0 < t),
      0 < (varphi_d24 (imagAxis t ht)).re -
        (432 / Real.pi ^ 2) * (psiS_d24 (imagAxis t ht)).re) ∧
    (∀ (t : ℝ) (ht : 1 ≤ t),
      (725760 / Real.pi) * Real.exp (2 * Real.pi * t) * (t - 10 / (3 * Real.pi)) ≤
        t ^ 10 * ((varphi_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re -
          (432 / Real.pi ^ 2) *
            (psiS_d24 (imagAxis (1 / t) (one_div_pos.mpr (zero_lt_one.trans_le ht)))).re)) :=
  ⟨fun _ ht ↦ ⟨(d24ineq1 ht).1, (d24ineq1 ht).2.1⟩, fun _ ht ↦ (d24ineq1 ht).2.2,
    fun _ ht ↦ (d24ineq2 ht).2.2, fun _ ht ↦ d24ineq3 ht⟩

end Papers.arxiv_2406_14659
