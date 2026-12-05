module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Coefficient bounds for starlike functions associated with Gregory coefficients",
   arXiv:2412.09127v1, https://arxiv.org/abs/2412.09127. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur

import Papers.arxiv_2412_09127.DiscQuadraticBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Carathéodory Coefficient Functionals of Ravichandran–Verma and Ali

Formalizes the fourth- and third-order Carathéodory coefficient functional inequalities cited in
Section 4 of M. B. Ahamed and S. Mandal, *Coefficient bounds for starlike functions associated
with Gregory coefficients* (`arXiv:2412.09127v1`,
`San-Aha-25-04-2024.tex`):

- **Lemma 4.1**: Ravichandran–Verma's fourth-order Carathéodory coefficient
  bound (*C. R. Math. Acad. Sci. Paris* **353** (2015), 505–510).
- **Lemma 4.2**: Ali's cubic Carathéodory coefficient bound
  (*Bull. Malays. Math. Sci. Soc.* **26** (2003), 63–71).

## Main declarations

- `Papers.arxiv_2412_09127.norm_ravichandranVerma_functional_le`: sharp upper bound `≤ 2` for the
  fourth-order Carathéodory functional `l c₁⁴ + a c₂² + 2 b c₁ c₃ - (3/2) β c₁² c₂ - c₄`.
- `Papers.arxiv_2412_09127.norm_ali_cubic_functional_le`: sharp upper bound `≤ 2` for the cubic
  Carathéodory functional `c₃ - 2 B c₁ c₂ + D c₁³`.

## Source correspondence

In `San-Aha-25-04-2024.tex` (`arXiv:2412.09127v1`):

- `\label{lem-4.1}` (Section 4):
  `Papers.arxiv_2412_09127.norm_ravichandranVerma_functional_le`.
- `\label{lem-4.2}` (Section 4):
  `Papers.arxiv_2412_09127.norm_ali_cubic_functional_le`.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2412_09127

/-! ### Lemma 4.1: Ravichandran–Verma fourth-order Carathéodory functional -/

section RavichandranVerma

private lemma iteratedDeriv_comp_const_mul_zero (u : ℂ) (p : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n (fun z ↦ p (u * z)) 0 = u ^ n * iteratedDeriv n p 0 := by
  by_cases hu : u = 0
  · subst hu
    cases n with
    | zero => simp
    | succ m =>
      have hconst : (fun z : ℂ ↦ p (0 * z)) = Function.const ℂ (p 0) :=
        funext fun _ ↦ by simp
      rw [hconst, zero_pow (Nat.succ_ne_zero m), zero_mul, iteratedDeriv_succ']
      have hd : deriv (Function.const ℂ (p 0)) = Function.const ℂ 0 :=
        funext fun z ↦ deriv_const z (p 0)
      rw [hd]
      cases m with
      | zero => simp
      | succ k =>
        rw [iteratedDeriv_succ']
        have hd0 : deriv (Function.const ℂ (0 : ℂ)) = Function.const ℂ 0 :=
          funext fun z ↦ deriv_const z 0
        rw [hd0]
        simp
  · suffices h : ∀ z : ℂ, iteratedDeriv n (fun w ↦ p (u * w)) z =
        u ^ n * iteratedDeriv n p (u * z) by
      simpa using h 0
    induction n with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      have hfun : iteratedDeriv m (fun w ↦ p (u * w)) = fun w ↦ u ^ m * iteratedDeriv m p (u * w) :=
        funext ih
      rw [iteratedDeriv_succ, hfun, deriv_const_mul_field, iteratedDeriv_succ]
      have hd : deriv (fun w ↦ iteratedDeriv m p (u * w)) z =
          deriv (iteratedDeriv m p) (u * z) * u := by
        by_cases hdiff : DifferentiableAt ℂ (iteratedDeriv m p) (u * z)
        · simpa [Function.comp_def] using
            (hdiff.hasDerivAt.comp z ((hasDerivAt_id z).const_mul u)).deriv
        · have hnot : ¬ DifferentiableAt ℂ (fun w ↦ iteratedDeriv m p (u * w)) z := by
            intro hcon
            have heq : iteratedDeriv m p = fun y ↦ iteratedDeriv m p (u * (u⁻¹ * y)) :=
              funext fun y ↦ by simp [mul_inv_cancel_left₀ hu]
            have hc : DifferentiableAt ℂ (fun y ↦ iteratedDeriv m p (u * (u⁻¹ * y))) (u * z) := by
              have h1 : DifferentiableAt ℂ (fun y : ℂ ↦ u⁻¹ * y) (u * z) :=
                differentiableAt_id.const_mul u⁻¹
              have h2 : DifferentiableAt ℂ (fun w ↦ iteratedDeriv m p (u * w))
                  (u⁻¹ * (u * z)) := by
                rw [inv_mul_cancel_left₀ hu]
                exact hcon
              exact h2.comp (u * z) h1
            rw [heq] at hdiff
            exact hdiff hc
          rw [deriv_zero_of_not_differentiableAt hdiff, deriv_zero_of_not_differentiableAt hnot,
            zero_mul]
      rw [hd, pow_succ]
      ring

private lemma rv_pointwise_unit_circle_identity (b p1r p1i Y2 x y : ℝ)
    (hxy : x ^ 2 + y ^ 2 = 1) :
    let P := p1r ^ 2 - p1i ^ 2
    let Q := 2 * p1r * p1i
    let r2 := p1r ^ 2 + p1i ^ 2
    let s := Y2 - 2 * b * Q
    2 * (2 * x * y - 2 * b * (p1r * y + p1i * x) - s) ^ 2 =
      1 - (x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4) +
        4 * b * (p1r * (x ^ 3 - 3 * x * y ^ 2) - p1i * (3 * x ^ 2 * y - y ^ 3)) -
        4 * b * (p1r * x + p1i * y) + 4 * b ^ 2 * r2 -
        4 * b ^ 2 * (P * (x ^ 2 - y ^ 2) - Q * (2 * x * y)) +
        2 * s ^ 2 - 4 * s * (2 * x * y - 2 * b * (p1r * y + p1i * x)) := by
  intro P Q r2 s
  dsimp only [P, Q, r2, s]
  linear_combination
    (4 * b ^ 2 * p1i ^ 2 + 4 * b ^ 2 * p1r ^ 2 - 4 * b * p1i * y - 4 * b * p1r * x +
      x ^ 2 + y ^ 2 + 1) * hxy

private lemma rv_herglotz_moment_ineq (μ : Measure Circle) [IsProbabilityMeasure μ] (b : ℝ) :
    let p₁ := Complex.circleMoment μ 1
    let p₂ := Complex.circleMoment μ 2
    let p₃ := Complex.circleMoment μ 3
    let p₄ := Complex.circleMoment μ 4
    0 ≤ 1 - p₄.re + 4 * b * (p₁ * p₃).re - 4 * b * (1 - b) * ‖p₁‖ ^ 2 -
      4 * b ^ 2 * (p₁ ^ 2 * p₂).re - 2 * (p₂.im - 2 * b * (p₁ ^ 2).im) ^ 2 := by
  intro p₁ p₂ p₃ p₄
  let w : Circle → ℂ := fun ζ ↦ starRingEnd ℂ (ζ : ℂ)
  have hw_cont : Continuous w := by fun_prop
  have hw_norm : ∀ ζ : Circle, ‖w ζ‖ = 1 := fun ζ ↦ by
    simp [w, Circle.norm_coe]
  have hw_sq : ∀ ζ : Circle, (w ζ).re ^ 2 + (w ζ).im ^ 2 = 1 := fun ζ ↦ by
    have h := Complex.sq_norm (w ζ)
    rw [hw_norm ζ, one_pow, Complex.normSq_apply] at h
    linarith
  have hint_pow : ∀ n : ℕ, Integrable (fun ζ : Circle ↦ (w ζ) ^ n) μ := fun n ↦
    (hw_cont.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp_re : ∀ n : ℕ, (Complex.circleMoment μ n).re = ∫ ζ : Circle, ((w ζ) ^ n).re ∂μ :=
    fun n ↦ by
      rw [Complex.circleMoment_def]
      exact (Complex.reCLM.integral_comp_comm (hint_pow n)).symm
  have hp_im : ∀ n : ℕ, (Complex.circleMoment μ n).im = ∫ ζ : Circle, ((w ζ) ^ n).im ∂μ :=
    fun n ↦ by
      rw [Complex.circleMoment_def]
      exact (Complex.imCLM.integral_comp_comm (hint_pow n)).symm
  set p1r : ℝ := p₁.re
  set p1i : ℝ := p₁.im
  set Y2 : ℝ := p₂.im
  set P : ℝ := p1r ^ 2 - p1i ^ 2
  set Q : ℝ := 2 * p1r * p1i
  set r2 : ℝ := p1r ^ 2 + p1i ^ 2
  set s : ℝ := Y2 - 2 * b * Q
  have hp1_sq_re : (p₁ ^ 2).re = P := by
    dsimp [P, p1r, p1i]; simp [pow_two]
  have hp1_sq_im : (p₁ ^ 2).im = Q := by
    dsimp [Q, p1r, p1i]; simp [pow_two]; ring
  have hp1_norm_sq : ‖p₁‖ ^ 2 = r2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [r2, p1r, p1i]; ring
  let g : Circle → ℝ := fun ζ ↦
    2 * (2 * (w ζ).re * (w ζ).im - 2 * b * (p1r * (w ζ).im + p1i * (w ζ).re) - s) ^ 2
  have hg_cont : Continuous g := by fun_prop
  have hg_nonneg : 0 ≤ ∫ ζ : Circle, g ζ ∂μ :=
    integral_nonneg fun ζ ↦ by dsimp [g]; positivity
  have h1_re : ∫ ζ : Circle, (w ζ).re ∂μ = p1r := by simpa [p₁, p1r, w] using (hp_re 1).symm
  have h1_im : ∫ ζ : Circle, (w ζ).im ∂μ = p1i := by simpa [p₁, p1i, w] using (hp_im 1).symm
  have h2_re : ∫ ζ : Circle, ((w ζ) ^ 2).re ∂μ = p₂.re := by simpa [p₂, w] using (hp_re 2).symm
  have h2_im : ∫ ζ : Circle, ((w ζ) ^ 2).im ∂μ = Y2 := by simpa [p₂, Y2, w] using (hp_im 2).symm
  have h3_re : ∫ ζ : Circle, ((w ζ) ^ 3).re ∂μ = p₃.re := by simpa [p₃, w] using (hp_re 3).symm
  have h3_im : ∫ ζ : Circle, ((w ζ) ^ 3).im ∂μ = p₃.im := by simpa [p₃, w] using (hp_im 3).symm
  have h4_re : ∫ ζ : Circle, ((w ζ) ^ 4).re ∂μ = p₄.re := by simpa [p₄, w] using (hp_re 4).symm
  let c_const : ℝ := 1 + 4 * b ^ 2 * r2 + 2 * s ^ 2
  let h_fun : Circle → ℝ := fun ζ ↦
    c_const - ((w ζ) ^ 4).re +
      4 * b * (p1r * ((w ζ) ^ 3).re - p1i * ((w ζ) ^ 3).im) -
      (4 * b * p1r - 8 * b * s * p1i) * (w ζ).re -
      (4 * b * p1i - 8 * b * s * p1r) * (w ζ).im -
      4 * b ^ 2 * P * ((w ζ) ^ 2).re +
      (4 * b ^ 2 * Q - 4 * s) * ((w ζ) ^ 2).im
  have hgh : g = h_fun := funext fun ζ ↦ by
    have hid := rv_pointwise_unit_circle_identity b p1r p1i Y2 (w ζ).re (w ζ).im (hw_sq ζ)
    have hw2r : ((w ζ) ^ 2).re = (w ζ).re ^ 2 - (w ζ).im ^ 2 := by simp [pow_two]
    have hw2i : ((w ζ) ^ 2).im = 2 * (w ζ).re * (w ζ).im := by simp [pow_two]; ring
    have hw3r : ((w ζ) ^ 3).re = (w ζ).re ^ 3 - 3 * (w ζ).re * (w ζ).im ^ 2 := by
      simp [pow_succ]; ring
    have hw3i : ((w ζ) ^ 3).im = 3 * (w ζ).re ^ 2 * (w ζ).im - (w ζ).im ^ 3 := by
      simp [pow_succ]; ring
    have hw4r : ((w ζ) ^ 4).re =
        (w ζ).re ^ 4 - 6 * (w ζ).re ^ 2 * (w ζ).im ^ 2 + (w ζ).im ^ 4 := by
      simp [pow_succ]; ring
    dsimp only [g, h_fun, c_const]
    rw [hw2r, hw2i, hw3r, hw3i, hw4r]
    dsimp only [P, Q, r2, s] at hid ⊢
    linarith
  have hi_re : ∀ n : ℕ, Integrable (fun ζ : Circle ↦ ((w ζ) ^ n).re) μ := fun n ↦
    Complex.reCLM.integrable_comp (hint_pow n)
  have hi_im : ∀ n : ℕ, Integrable (fun ζ : Circle ↦ ((w ζ) ^ n).im) μ := fun n ↦
    Complex.imCLM.integrable_comp (hint_pow n)
  have hi1_re : Integrable (fun ζ : Circle ↦ (w ζ).re) μ := by simpa using hi_re 1
  have hi1_im : Integrable (fun ζ : Circle ↦ (w ζ).im) μ := by simpa using hi_im 1
  have hint_eq : ∫ ζ : Circle, h_fun ζ ∂μ =
      c_const - p₄.re + 4 * b * (p1r * p₃.re - p1i * p₃.im) -
        (4 * b * p1r - 8 * b * s * p1i) * p1r -
        (4 * b * p1i - 8 * b * s * p1r) * p1i -
        4 * b ^ 2 * P * p₂.re + (4 * b ^ 2 * Q - 4 * s) * Y2 := by
    let f1 : Circle → ℝ := fun ζ ↦ c_const - ((w ζ) ^ 4).re
    let f2 : Circle → ℝ := fun ζ ↦ 4 * b * (p1r * ((w ζ) ^ 3).re - p1i * ((w ζ) ^ 3).im)
    let f3 : Circle → ℝ := fun ζ ↦
      -((4 * b * p1r - 8 * b * s * p1i) * (w ζ).re +
        (4 * b * p1i - 8 * b * s * p1r) * (w ζ).im)
    let f4 : Circle → ℝ := fun ζ ↦
      -4 * b ^ 2 * P * ((w ζ) ^ 2).re + (4 * b ^ 2 * Q - 4 * s) * ((w ζ) ^ 2).im
    have hdecomp : h_fun = (f1 + f2) + (f3 + f4) := funext fun ζ ↦ by
      dsimp [h_fun, f1, f2, f3, f4]; ring
    have hf1_i : Integrable f1 μ := (integrable_const c_const).sub (hi_re 4)
    have hf2_i : Integrable f2 μ :=
      ((hi_re 3).const_mul p1r |>.sub ((hi_im 3).const_mul p1i)).const_mul (4 * b)
    have hf3_i : Integrable f3 μ :=
      ((hi1_re.const_mul _).add (hi1_im.const_mul _)).neg
    have hf4_i : Integrable f4 μ :=
      ((hi_re 2).const_mul _).add ((hi_im 2).const_mul _)
    rw [hdecomp]
    change ∫ ζ : Circle, ((f1 + f2) ζ + (f3 + f4) ζ) ∂μ = _
    rw [integral_add (hf1_i.add hf2_i) (hf3_i.add hf4_i)]
    change (∫ ζ : Circle, (f1 ζ + f2 ζ) ∂μ) + (∫ ζ : Circle, (f3 ζ + f4 ζ) ∂μ) = _
    rw [integral_add hf1_i hf2_i, integral_add hf3_i hf4_i]
    have i1 : ∫ ζ : Circle, f1 ζ ∂μ = c_const - p₄.re := by
      dsimp [f1]
      rw [integral_sub (integrable_const c_const) (hi_re 4), integral_const, probReal_univ,
        one_smul, h4_re]
    have i2 : ∫ ζ : Circle, f2 ζ ∂μ = 4 * b * (p1r * p₃.re - p1i * p₃.im) := by
      dsimp [f2]
      rw [integral_const_mul, integral_sub ((hi_re 3).const_mul _) ((hi_im 3).const_mul _),
        integral_const_mul, integral_const_mul, h3_re, h3_im]
    have i3 : ∫ ζ : Circle, f3 ζ ∂μ =
        -((4 * b * p1r - 8 * b * s * p1i) * p1r +
          (4 * b * p1i - 8 * b * s * p1r) * p1i) := by
      dsimp [f3]
      rw [integral_neg, integral_add (hi1_re.const_mul _) (hi1_im.const_mul _),
        integral_const_mul, integral_const_mul, h1_re, h1_im]
    have i4 : ∫ ζ : Circle, f4 ζ ∂μ =
        -4 * b ^ 2 * P * p₂.re + (4 * b ^ 2 * Q - 4 * s) * Y2 := by
      dsimp [f4]
      rw [integral_add ((hi_re 2).const_mul _) ((hi_im 2).const_mul _),
        integral_const_mul, integral_const_mul, h2_re, h2_im]
    rw [i1, i2, i3, i4]
    ring
  rw [hgh, hint_eq] at hg_nonneg
  have hp13 : (p₁ * p₃).re = p1r * p₃.re - p1i * p₃.im := by
    simp [Complex.mul_re, p1r, p1i]
  have hp12_2 : (p₁ ^ 2 * p₂).re = P * p₂.re - Q * Y2 := by
    rw [Complex.mul_re, hp1_sq_re, hp1_sq_im]
  rw [hp13, hp12_2, hp1_norm_sq, hp1_sq_im]
  dsimp only [c_const, s, Q, r2] at hg_nonneg ⊢
  linarith

private lemma rv_sos_algebraic_nonneg {l a b β P Q r2 X2 Y2 : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hRV : 8 * a * (1 - a) * ((b * β - 2 * l) ^ 2 + (b * (a + b) - β) ^ 2) +
      b * (1 - b) * (β - 2 * a * b) ^ 2 ≤ 4 * a * b ^ 2 * (1 - a) * (1 - b) ^ 2)
    (hr2_0 : 0 ≤ r2) (hr2_1 : r2 ≤ 1) (hPQ : P ^ 2 + Q ^ 2 = r2 ^ 2)
    (hXY : X2 ^ 2 + Y2 ^ 2 ≤ 1) :
    0 ≤ 4 * b * (1 - b) * r2 + (4 * b ^ 2 - 6 * β) * (P * X2 - Q * Y2) +
      2 * (Y2 - 2 * b * Q) ^ 2 + 2 * a * (X2 ^ 2 - Y2 ^ 2) + 8 * l * (P ^ 2 - Q ^ 2) := by
  have ha1' : 0 < 1 - a := by linarith
  have hb1' : 0 < 1 - b := by linarith
  rcases hr2_0.eq_or_lt with hr2_eq | hr2_pos
  · subst hr2_eq
    have hP0 : P = 0 := by
      have : P ^ 2 ≤ 0 := by linarith [sq_nonneg Q]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg P))
    have hQ0 : Q = 0 := by
      have : Q ^ 2 ≤ 0 := by linarith [sq_nonneg P]
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg Q))
    subst hP0; subst hQ0
    have h1 : 0 ≤ 2 * a * X2 ^ 2 + 2 * (1 - a) * Y2 ^ 2 := by positivity
    linarith [show 4 * b * (1 - b) * 0 + (4 * b ^ 2 - 6 * β) * (0 * X2 - 0 * Y2) +
        2 * (Y2 - 2 * b * 0) ^ 2 + 2 * a * (X2 ^ 2 - Y2 ^ 2) + 8 * l * (0 ^ 2 - 0 ^ 2) =
      2 * a * X2 ^ 2 + 2 * (1 - a) * Y2 ^ 2 by ring]
  · let X := b * β - 2 * l
    let Y := b * (a + b) - β
    let Z := β - 2 * a * b
    let k₁ := 2 * b + Z / (2 * a)
    let k₂ := 2 * b - Z / (2 * (1 - a))
    let RV := 4 * a * (1 - a) * b ^ 2 * (1 - b) ^ 2 - 8 * a * (1 - a) * (X ^ 2 + Y ^ 2) -
      b * (1 - b) * Z ^ 2
    let V := 4 * b * (1 - b) * r2 + (4 * b ^ 2 - 6 * β) * (P * X2 - Q * Y2) +
      2 * (Y2 - 2 * b * Q) ^ 2 + 2 * a * (X2 ^ 2 - Y2 ^ 2) + 8 * l * (P ^ 2 - Q ^ 2)
    have hden_pos : 0 < 2 * a * (1 - a) * b * (1 - b) * r2 := by positivity
    suffices hmul : 0 ≤ 2 * a * (1 - a) * b * (1 - b) * r2 * V from
      nonneg_of_mul_nonneg_right hmul hden_pos
    have hid : 2 * a * (1 - a) * b * (1 - b) * r2 * V =
        2 * a * (1 - a) * b * (1 - b) * r2 *
          (2 * a * (X2 - k₁ * P) ^ 2 + 2 * (1 - a) * (Y2 - k₂ * Q) ^ 2) +
        r2 ^ 2 * RV +
        2 * a * (1 - a) * ((2 * X * r2 - b * (1 - b) * (P ^ 2 - Q ^ 2)) ^ 2 +
          (2 * Y * r2 + b * (1 - b) * (P * X2 - Q * Y2)) ^ 2) +
        2 * a * (1 - a) * b ^ 2 * (1 - b) ^ 2 *
          (2 * r2 ^ 2 - (P ^ 2 - Q ^ 2) ^ 2 - (P * X2 - Q * Y2) ^ 2) +
        b * (1 - b) * Z ^ 2 * (r2 ^ 2 - r2 * ((1 - a) * P ^ 2 + a * Q ^ 2)) := by
      dsimp only [V, RV, k₁, k₂, X, Y, Z]
      field_simp [ha0.ne', ha1'.ne']
      ring
    rw [hid]
    have hRV_nn : 0 ≤ RV := by dsimp [RV, X, Y, Z]; linarith
    have hr2_pow : r2 ^ 4 ≤ r2 ^ 2 := by
      have h1 : r2 ^ 2 ≤ 1 := by
        have := mul_nonneg (show 0 ≤ 1 - r2 by linarith) (show 0 ≤ 1 + r2 by linarith)
        linarith [show (1 - r2) * (1 + r2) = 1 - r2 ^ 2 by ring]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg r2)
      linarith [show r2 ^ 2 * r2 ^ 2 = r2 ^ 4 by ring, mul_one (r2 ^ 2)]
    have hPQ_diff_sq : (P ^ 2 - Q ^ 2) ^ 2 ≤ r2 ^ 2 := by
      have h1 : (P ^ 2 - Q ^ 2) ^ 2 ≤ (P ^ 2 + Q ^ 2) ^ 2 := by
        have := mul_nonneg (sq_nonneg P) (sq_nonneg Q)
        linarith [show (P ^ 2 + Q ^ 2) ^ 2 - (P ^ 2 - Q ^ 2) ^ 2 = 4 * (P ^ 2 * Q ^ 2) by ring]
      rw [hPQ] at h1
      linarith [show (r2 ^ 2) ^ 2 = r2 ^ 4 by ring]
    have hPXY_sq : (P * X2 - Q * Y2) ^ 2 ≤ r2 ^ 2 := by
      have hcs : (P * X2 - Q * Y2) ^ 2 ≤ (P ^ 2 + Q ^ 2) * (X2 ^ 2 + Y2 ^ 2) := by
        linarith [sq_nonneg (P * Y2 + Q * X2),
          show (P ^ 2 + Q ^ 2) * (X2 ^ 2 + Y2 ^ 2) - (P * X2 - Q * Y2) ^ 2 =
            (P * Y2 + Q * X2) ^ 2 by ring]
      rw [hPQ] at hcs
      exact hcs.trans (mul_le_of_le_one_right (sq_nonneg r2) hXY)
    have haPQ : (1 - a) * P ^ 2 + a * Q ^ 2 ≤ r2 := by
      have h1 : (1 - a) * P ^ 2 + a * Q ^ 2 ≤ P ^ 2 + Q ^ 2 := by
        have hp := mul_nonneg ha0.le (sq_nonneg P)
        have hq := mul_nonneg ha1'.le (sq_nonneg Q)
        linarith [show P ^ 2 + Q ^ 2 - ((1 - a) * P ^ 2 + a * Q ^ 2) =
          a * P ^ 2 + (1 - a) * Q ^ 2 by ring]
      rw [hPQ] at h1
      have h2 : r2 ^ 2 ≤ r2 := by
        simpa [pow_two] using mul_le_of_le_one_right hr2_0 hr2_1
      linarith
    have ht1 : 0 ≤ 2 * a * (1 - a) * b * (1 - b) * r2 *
        (2 * a * (X2 - k₁ * P) ^ 2 + 2 * (1 - a) * (Y2 - k₂ * Q) ^ 2) := by positivity
    have ht2 : 0 ≤ r2 ^ 2 * RV := mul_nonneg (sq_nonneg r2) hRV_nn
    have ht3 : 0 ≤ 2 * a * (1 - a) * ((2 * X * r2 - b * (1 - b) * (P ^ 2 - Q ^ 2)) ^ 2 +
        (2 * Y * r2 + b * (1 - b) * (P * X2 - Q * Y2)) ^ 2) := by positivity
    have ht4 : 0 ≤ 2 * a * (1 - a) * b ^ 2 * (1 - b) ^ 2 *
        (2 * r2 ^ 2 - (P ^ 2 - Q ^ 2) ^ 2 - (P * X2 - Q * Y2) ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    have ht5 : 0 ≤ b * (1 - b) * Z ^ 2 * (r2 ^ 2 - r2 * ((1 - a) * P ^ 2 + a * Q ^ 2)) := by
      refine mul_nonneg (by positivity) ?_
      have hm := mul_le_mul_of_nonneg_left haPQ hr2_0
      linarith [show r2 * r2 = r2 ^ 2 by ring]
    linarith

/-- **Ravichandran–Verma fourth-order Carathéodory coefficient inequality.**
For every normalized Carathéodory function `p` and real parameters `l, a, b, β` satisfying
`0 < a < 1`, `0 < b < 1`, and
`8 a (1 - a) ((b β - 2 l)² + (b (a + b) - β)²) + b (1 - b) (β - 2 a b)² ≤ 4 a b² (1 - a) (1 - b)²`,
the initial Taylor coefficients `c_k = iteratedDeriv k p 0 / k!` satisfy
`‖l c₁⁴ + a c₂² + 2 b c₁ c₃ - (3 / 2) β c₁² c₂ - c₄‖ ≤ 2`. -/
theorem norm_ravichandranVerma_functional_le {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {l a b β : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hRV : 8 * a * (1 - a) * ((b * β - 2 * l) ^ 2 + (b * (a + b) - β) ^ 2) +
      b * (1 - b) * (β - 2 * a * b) ^ 2 ≤ 4 * a * b ^ 2 * (1 - a) * (1 - b) ^ 2) :
    ‖(l : ℂ) * (deriv p 0) ^ 4 + (a : ℂ) * (iteratedDeriv 2 p 0 / 2) ^ 2 +
      2 * (b : ℂ) * deriv p 0 * (iteratedDeriv 3 p 0 / 6) -
      (3 / 2 : ℂ) * (β : ℂ) * (deriv p 0) ^ 2 * (iteratedDeriv 2 p 0 / 2) -
      iteratedDeriv 4 p 0 / 24‖ ≤ 2 := by
  let L : ℂ := (l : ℂ) * (deriv p 0) ^ 4 + (a : ℂ) * (iteratedDeriv 2 p 0 / 2) ^ 2 +
    2 * (b : ℂ) * deriv p 0 * (iteratedDeriv 3 p 0 / 6) -
    (3 / 2 : ℂ) * (β : ℂ) * (deriv p 0) ^ 2 * (iteratedDeriv 2 p 0 / 2) -
    iteratedDeriv 4 p 0 / 24
  change ‖L‖ ≤ 2
  by_cases hL0 : L = 0
  · rw [hL0, norm_zero]; norm_num
  · let θ : ℝ := (-Complex.arg (-L)) / 4
    let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hu4 : u ^ 4 * (-L) = (‖L‖ : ℂ) := by
      have harg := Complex.norm_mul_exp_arg_mul_I (-L)
      have hu_pow : u ^ 4 = (Complex.exp ((Complex.arg (-L) : ℂ) * Complex.I))⁻¹ := by
        dsimp [u, θ]
        rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [hu_pow]
      conv_lhs => rhs; rw [← harg]
      rw [norm_neg]
      field_simp [Complex.exp_ne_zero _]
    let q : ℂ → ℂ := fun z ↦ p (u * z)
    have hq : Complex.IsNormalizedCaratheodory q := hp.comp_mul hu_norm.le
    have hq1 : deriv q 0 = u * deriv p 0 := hp.deriv_comp_mul_zero u
    have hq2 : iteratedDeriv 2 q 0 / 2 = u ^ 2 * (iteratedDeriv 2 p 0 / 2) :=
      hp.iteratedDeriv_two_comp_mul_zero_div_two u
    have hq3 : iteratedDeriv 3 q 0 / 6 = u ^ 3 * (iteratedDeriv 3 p 0 / 6) := by
      rw [iteratedDeriv_comp_const_mul_zero u p 3, mul_div_assoc]
    have hq4 : iteratedDeriv 4 q 0 / 24 = u ^ 4 * (iteratedDeriv 4 p 0 / 24) := by
      rw [iteratedDeriv_comp_const_mul_zero u p 4, mul_div_assoc]
    obtain ⟨μ, hμ_prob, hq_eq⟩ := Complex.exists_isProbabilityMeasure_herglotzTransform_eq hq
    have hev : q =ᶠ[𝓝 (0 : ℂ)] μ.herglotzTransform :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball 0 1, isOpen_ball.mem_nhds (mem_ball_self one_pos), hq_eq⟩
    have hm1 : deriv q 0 = 2 * Complex.circleMoment μ 1 := by
      have h := Complex.iteratedDeriv_herglotzTransform_zero_div_factorial μ (le_rfl : 1 ≤ 1)
      rw [← hev.iteratedDeriv_eq 1, iteratedDeriv_one] at h
      simpa using h
    have hm2 : iteratedDeriv 2 q 0 / 2 = 2 * Complex.circleMoment μ 2 := by
      have h := Complex.iteratedDeriv_herglotzTransform_zero_div_factorial μ (by decide : 1 ≤ 2)
      rw [← hev.iteratedDeriv_eq 2] at h
      simpa [Nat.factorial] using h
    have hm3 : iteratedDeriv 3 q 0 / 6 = 2 * Complex.circleMoment μ 3 := by
      have h := Complex.iteratedDeriv_herglotzTransform_zero_div_factorial μ (by decide : 1 ≤ 3)
      rw [← hev.iteratedDeriv_eq 3] at h
      simpa [Nat.factorial] using h
    have hm4 : iteratedDeriv 4 q 0 / 24 = 2 * Complex.circleMoment μ 4 := by
      have h := Complex.iteratedDeriv_herglotzTransform_zero_div_factorial μ (by decide : 1 ≤ 4)
      rw [← hev.iteratedDeriv_eq 4] at h
      simpa [Nat.factorial] using h
    let p₁ := Complex.circleMoment μ 1
    let p₂ := Complex.circleMoment μ 2
    let p₃ := Complex.circleMoment μ 3
    let p₄ := Complex.circleMoment μ 4
    have hLq : u ^ 4 * (-L) =
        ((2 : ℝ) : ℂ) * (p₄ - ((4 * b : ℝ) : ℂ) * (p₁ * p₃) - ((2 * a : ℝ) : ℂ) * p₂ ^ 2 +
          ((6 * β : ℝ) : ℂ) * (p₁ ^ 2 * p₂) - ((8 * l : ℝ) : ℂ) * p₁ ^ 4) := by
      have hscale : u ^ 4 * (-L) =
          iteratedDeriv 4 q 0 / 24 - 2 * (b : ℂ) * deriv q 0 * (iteratedDeriv 3 q 0 / 6) -
            (a : ℂ) * (iteratedDeriv 2 q 0 / 2) ^ 2 +
            (3 / 2 : ℂ) * (β : ℂ) * (deriv q 0) ^ 2 * (iteratedDeriv 2 q 0 / 2) -
            (l : ℂ) * (deriv q 0) ^ 4 := by
        dsimp only [L]
        rw [hq1, hq2, hq3, hq4]
        ring
      rw [hscale, hm1, hm2, hm3, hm4]
      dsimp only [p₁, p₂, p₃, p₄]
      push_cast
      ring
    have hre_eq : ‖L‖ =
        2 * (p₄.re - 4 * b * (p₁ * p₃).re - 2 * a * (p₂ ^ 2).re +
          6 * β * (p₁ ^ 2 * p₂).re - 8 * l * (p₁ ^ 4).re) := by
      have h2 := congrArg Complex.re hLq
      rw [hu4, Complex.ofReal_re] at h2
      refine h2.trans ?_
      simp
    have hherg := rv_herglotz_moment_ineq μ b
    dsimp only [p₁, p₂, p₃, p₄] at hherg
    let P : ℝ := (p₁ ^ 2).re
    let Q : ℝ := (p₁ ^ 2).im
    let r2 : ℝ := ‖p₁‖ ^ 2
    let X2 : ℝ := p₂.re
    let Y2 : ℝ := p₂.im
    have hr2_0 : 0 ≤ r2 := sq_nonneg ‖p₁‖
    have hr2_1 : r2 ≤ 1 := by
      have hp1_le := Complex.norm_circleMoment_le_one μ 1
      have := mul_nonneg (show 0 ≤ 1 - ‖p₁‖ by linarith)
        (show 0 ≤ 1 + ‖p₁‖ by linarith [norm_nonneg p₁])
      dsimp [r2]
      linarith [show (1 - ‖p₁‖) * (1 + ‖p₁‖) = 1 - ‖p₁‖ ^ 2 by ring]
    have hPQ : P ^ 2 + Q ^ 2 = r2 ^ 2 := by
      have h1 : P ^ 2 + Q ^ 2 = ‖p₁ ^ 2‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [P, Q]; ring
      rw [h1, norm_pow]
    have hXY : X2 ^ 2 + Y2 ^ 2 ≤ 1 := by
      have hp2_le := Complex.norm_circleMoment_le_one μ 2
      have h1 : X2 ^ 2 + Y2 ^ 2 = ‖p₂‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [X2, Y2]; ring
      have := mul_nonneg (show 0 ≤ 1 - ‖p₂‖ by linarith)
        (show 0 ≤ 1 + ‖p₂‖ by linarith [norm_nonneg p₂])
      linarith [show (1 - ‖p₂‖) * (1 + ‖p₂‖) = 1 - ‖p₂‖ ^ 2 by ring]
    have hp2_sq_re : (p₂ ^ 2).re = X2 ^ 2 - Y2 ^ 2 := by
      dsimp [X2, Y2]; simp [pow_two]
    have hp1_4_re : (p₁ ^ 4).re = P ^ 2 - Q ^ 2 := by
      have : p₁ ^ 4 = (p₁ ^ 2) ^ 2 := by ring
      rw [this]; dsimp [P, Q]; simp [pow_two]
    have hp12_p2_re : (p₁ ^ 2 * p₂).re = P * X2 - Q * Y2 := by
      rw [Complex.mul_re]
    have hsos := rv_sos_algebraic_nonneg ha0 ha1 hb0 hb1 hRV hr2_0 hr2_1 hPQ hXY
    rw [hre_eq, hp2_sq_re, hp1_4_re]
    rw [hp12_p2_re] at hherg ⊢
    change 0 ≤ 1 - p₄.re + 4 * b * (p₁ * p₃).re - 4 * b * (1 - b) * r2 -
      4 * b ^ 2 * (P * X2 - Q * Y2) - 2 * (Y2 - 2 * b * Q) ^ 2 at hherg
    linarith

end RavichandranVerma

/-! ### Lemma 4.2: Ali's cubic Carathéodory functional via `choKimSugawaY` -/

section AliCubic

private lemma ali_poly_f_nonneg {q r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ 2 * q ^ 2 * r ^ 3 + 2 * q * r ^ 3 - 2 * q * r - r + 1 := by
  by_cases hr_mid : r ≤ 11 / 20
  · have hq2 : r ^ 2 * (2 + q) ≤ 1 := by
      have hr2 : r ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := (sq_le_sq₀ hr0 (by norm_num)).mpr hr_mid
      have h2q : 2 + q ≤ 3 := by linarith
      have hm := mul_le_mul hr2 h2q (by linarith) (by norm_num)
      linarith
    have hid : 2 * q ^ 2 * r ^ 3 + 2 * q * r ^ 3 - 2 * q * r - r + 1 =
        (1 + r) * (2 * r - 1) ^ 2 + 2 * r * (1 - q) * (1 - r ^ 2 * (2 + q)) := by ring
    rw [hid]
    have h1 : 0 ≤ (1 + r) * (2 * r - 1) ^ 2 := by positivity
    have h2 : 0 ≤ 2 * r * (1 - q) * (1 - r ^ 2 * (2 + q)) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  · push Not at hr_mid
    have hr3_pos : 0 < 2 * r ^ 3 := by positivity
    suffices hmul : 0 ≤ 2 * r ^ 3 * (2 * q ^ 2 * r ^ 3 + 2 * q * r ^ 3 - 2 * q * r - r + 1) from
      nonneg_of_mul_nonneg_right hmul hr3_pos
    have hid : 2 * r ^ 3 * (2 * q ^ 2 * r ^ 3 + 2 * q * r ^ 3 - 2 * q * r - r + 1) =
        (2 * r ^ 3 * q - r * (1 - r ^ 2)) ^ 2 +
          r ^ 2 * (1 - r) * (r ^ 3 + r ^ 2 + r - 1) := by ring
    rw [hid]
    have hcub : 0 ≤ r ^ 3 + r ^ 2 + r - 1 := by
      have hr2 : (11 / 20 : ℝ) ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (by norm_num) hr0).mpr hr_mid.le
      have hr3 : (11 / 20 : ℝ) * (11 / 20) ^ 2 ≤ r * r ^ 2 :=
        mul_le_mul hr_mid.le hr2 (by norm_num) hr0
      linarith [show r * r ^ 2 = r ^ 3 by ring]
    have h2 : 0 ≤ r ^ 2 * (1 - r) * (r ^ 3 + r ^ 2 + r - 1) :=
      mul_nonneg (mul_nonneg (sq_nonneg r) (by linarith)) hcub
    linarith [sq_nonneg (2 * r ^ 3 * q - r * (1 - r ^ 2))]

private lemma ali_choKimSugawa_R3_bound {p₀ q r : ℝ}
    (hp₀_pos : 0 < p₀) (hp₀_le : p₀ ≤ 2) (hq0 : 0 ≤ q) (hq_sq : 4 * q ^ 2 - 2 ≤ p₀)
    (hr_pos : 0 < r) (hr_lt : r < 1)
    (hnotR2 : ¬ (|(p₀ / 2 * r ^ 3 / (1 - r ^ 2)) * (2 * q * r)| ≤
      |-r| * (|2 * q * r| - 4 * |p₀ / 2 * r ^ 3 / (1 - r ^ 2)|))) :
    let A := p₀ / 2 * r ^ 3 / (1 - r ^ 2)
    let B' := 2 * q * r
    let C := -r
    (1 - r ^ 2) * ((|C| + |A|) * Real.sqrt (1 - B' ^ 2 / (4 * A * C))) ≤ 1 := by
  intro A B' C
  let w : ℝ := 1 - r ^ 2
  let u : ℝ := p₀ * r ^ 2
  have hw_pos : 0 < w := by
    dsimp [w]
    have := mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)
    linarith [show (1 - r) * (1 + r) = 1 - r ^ 2 by ring]
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have habsA : |A| = u * r / (2 * w) := by
    rw [abs_of_pos hA_pos]; dsimp [A, u, w]; field_simp [hw_pos.ne']
  have habsB : |B'| = 2 * q * r := abs_of_nonneg (by dsimp [B']; positivity)
  have habsC : |C| = r := by dsimp [C]; rw [abs_neg, abs_of_pos hr_pos]
  have hnotR2' : 2 * w * q < 2 * u + u * q := by
    push Not at hnotR2
    change |C| * (|B'| - 4 * |A|) < |A * B'| at hnotR2
    rw [habsB, habsA, habsC, abs_mul, habsA, habsB] at hnotR2
    have h1 := mul_lt_mul_of_pos_left hnotR2 (show 0 < w / r ^ 2 by positivity)
    have hlhs : w / r ^ 2 * (r * (2 * q * r - 4 * (u * r / (2 * w)))) = 2 * w * q - 2 * u := by
      field_simp [hr_pos.ne', hw_pos.ne']; ring
    have hrhs : w / r ^ 2 * (u * r / (2 * w) * (2 * q * r)) = u * q := by
      field_simp [hr_pos.ne', hw_pos.ne']
    linarith
  have hrad_eq : 1 - B' ^ 2 / (4 * A * C) = (u + 2 * w * q ^ 2) / u := by
    dsimp [A, B', C, u, w]
    field_simp [hp₀_pos.ne', hr_pos.ne', hw_pos.ne']
    ring
  have hrad_nn : 0 ≤ 1 - B' ^ 2 / (4 * A * C) := by rw [hrad_eq]; positivity
  set S : ℝ := (1 - r ^ 2) * ((|C| + |A|) * Real.sqrt (1 - B' ^ 2 / (4 * A * C)))
  have hS_nn : 0 ≤ S := by
    dsimp [S]
    exact mul_nonneg hw_pos.le (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  suffices hS_sq : S ^ 2 ≤ 1 ^ 2 from (sq_le_sq₀ hS_nn zero_le_one).mp hS_sq
  have hS_sq_eq : 4 * u * S ^ 2 = r ^ 2 * (2 * w + u) ^ 2 * (u + 2 * w * q ^ 2) := by
    dsimp [S]
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad_nn, habsC, habsA, hrad_eq]
    change 4 * u * (w ^ 2 * ((r + u * r / (2 * w)) ^ 2 * ((u + 2 * w * q ^ 2) / u))) = _
    field_simp [hu_pos.ne', hw_pos.ne']
    ring
  set qlim : ℝ := Real.sqrt ((p₀ + 2) / 4)
  have hqlim_pos : 0 < qlim := Real.sqrt_pos.mpr (by positivity)
  have hqlim_sq : qlim ^ 2 = (p₀ + 2) / 4 := Real.sq_sqrt (by positivity)
  have hqlim_le1 : qlim ≤ 1 := by
    have : qlim ^ 2 ≤ 1 ^ 2 := by rw [hqlim_sq]; linarith
    exact (sq_le_sq₀ hqlim_pos.le zero_le_one).mp this
  by_cases hcase : (2 * w - u) * qlim ≤ 2 * u
  · have hu_ge : w / 2 ≤ u := by
      by_cases h2wu : 2 * w - u ≤ 0
      · linarith
      · push Not at h2wu
        have hqlim_gt : 2 / 3 < qlim := by
          have hsq : (2 / 3 : ℝ) ^ 2 < qlim ^ 2 := by rw [hqlim_sq]; linarith
          by_contra hle; push Not at hle
          have := (sq_le_sq₀ hqlim_pos.le (by norm_num)).mpr hle
          linarith
        have hm := mul_lt_mul_of_pos_left hqlim_gt h2wu
        linarith
    have hu_le : u ≤ 2 * (1 - w) := by
      dsimp [u, w]
      have hm := mul_le_mul_of_nonneg_right hp₀_le (sq_nonneg r)
      linarith
    have hw_le : w ≤ 4 / 5 := by linarith
    have hmono : r ^ 2 * (2 * w + u) ^ 2 * (u + 2 * w * q ^ 2) ≤
        r ^ 2 * (2 * w + u) ^ 2 * (u + 2 * w * ((p₀ + 2) / 4)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : q ^ 2 ≤ (p₀ + 2) / 4 := by linarith
      linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * w by positivity)]
    let G : ℝ := u ^ 2 * (2 - w) + 4 * u * (1 + w - w ^ 2) - 4 * w ^ 3
    have hid_G : r ^ 2 * (2 * w + u) ^ 2 * (u + 2 * w * ((p₀ + 2) / 4)) - 4 * u =
        r ^ 2 * (p₀ - 2) * G / 2 := by
      dsimp [G, u, w]
      ring
    have hG_nn : 0 ≤ G := by
      have hid2 : 4 * G = w * (4 - 5 * w) * (5 * w + 2) +
          (2 * u - w) * (4 * u * (1 - w / 2) + 8 + 10 * w - 9 * w ^ 2) := by
        dsimp [G]; ring
      have ht1 : 0 ≤ w * (4 - 5 * w) * (5 * w + 2) :=
        mul_nonneg (mul_nonneg hw_pos.le (by linarith)) (by linarith)
      have ht2 : 0 ≤ (2 * u - w) * (4 * u * (1 - w / 2) + 8 + 10 * w - 9 * w ^ 2) := by
        refine mul_nonneg (by linarith) ?_
        have h1 : 0 ≤ 4 * u * (1 - w / 2) := mul_nonneg (by positivity) (by linarith)
        have h2 : 9 * w ^ 2 ≤ 9 * w := by
          have := mul_le_mul_of_nonneg_left (show w ≤ 1 by linarith) (show 0 ≤ 9 * w by positivity)
          linarith [show 9 * w * w = 9 * w ^ 2 by ring, mul_one (9 * w)]
        linarith
      linarith
    have hprod_np : r ^ 2 * (p₀ - 2) * G / 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (by linarith)) hG_nn) (by norm_num)
    have h4u : 4 * u * S ^ 2 ≤ 4 * u * 1 ^ 2 := by linarith
    exact le_of_mul_le_mul_left h4u (by positivity)
  · push Not at hcase
    have h2wu_pos : 0 < 2 * w - u := by
      by_contra hle; push Not at hle
      have : (2 * w - u) * qlim ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hqlim_pos.le
      linarith
    let qm : ℝ := 2 * u / (2 * w - u)
    have hqm_pos : 0 < qm := by dsimp [qm]; positivity
    have hq_lt_qm : q < qm := by
      dsimp [qm]
      rw [lt_div_iff₀ h2wu_pos]
      linarith
    have hqm_lt_qlim : qm < qlim := by
      dsimp [qm]
      rw [div_lt_iff₀ h2wu_pos]
      linarith
    have hqm_le1 : qm ≤ 1 := hqm_lt_qlim.le.trans hqlim_le1
    have hp0_ge_qm : 4 * qm ^ 2 - 2 ≤ p₀ := by
      have hsq : qm ^ 2 ≤ qlim ^ 2 := (sq_le_sq₀ hqm_pos.le hqlim_pos.le).mpr hqm_lt_qlim.le
      rw [hqlim_sq] at hsq
      linarith
    have hmono : r ^ 2 * (2 * w + u) ^ 2 * (u + 2 * w * q ^ 2) ≤
        r ^ 2 * (2 * w + u) ^ 2 * (u + 2 * w * qm ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsq : q ^ 2 ≤ qm ^ 2 := (sq_le_sq₀ hq0 hqm_pos.le).mpr hq_lt_qm.le
      linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 2 * w by positivity)]
    let R2m : ℝ := -(u * r) / 2 + 2 * qm * r * w + r * w
    have hid_qm : r ^ 2 * (2 * w + u) ^ 2 * (u + 2 * w * qm ^ 2) = 4 * u * R2m ^ 2 := by
      dsimp [R2m, qm]
      field_simp [h2wu_pos.ne']
      ring
    have hR2m_nn : 0 ≤ R2m := by
      have hqm_eq : (2 * w - u) * qm = 2 * u := mul_div_cancel₀ (2 * u) h2wu_pos.ne'
      have h1 : R2m = r * (w * (2 * qm + 1) - u / 2) := by dsimp [R2m]; ring
      rw [h1]
      refine mul_nonneg hr_pos.le ?_
      linarith [mul_pos hu_pos hqm_pos]
    have hR2m_le1 : R2m ≤ 1 := by
      have hf := ali_poly_f_nonneg hqm_pos.le hqm_le1 hr_pos.le hr_lt.le
      have hp_term : (4 * qm ^ 2 - 2) * r ^ 3 ≤ u * r := by
        have := mul_le_mul_of_nonneg_right hp0_ge_qm (by positivity : 0 ≤ r ^ 3)
        dsimp [u]
        linarith [show p₀ * r ^ 3 = p₀ * r ^ 2 * r by ring]
      dsimp [R2m, w]
      linarith [show 1 - (-(4 * qm ^ 2 - 2) * r ^ 3 / 2 + 2 * qm * r * (1 - r ^ 2) +
          r * (1 - r ^ 2)) = 2 * qm ^ 2 * r ^ 3 + 2 * qm * r ^ 3 - 2 * qm * r - r + 1 by ring]
    have hR2m_sq : R2m ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ hR2m_nn zero_le_one).mpr hR2m_le1
    have h4u : 4 * u * S ^ 2 ≤ 4 * u * 1 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hR2m_sq (show 0 ≤ 4 * u by positivity)
      linarith
    exact le_of_mul_le_mul_left h4u (by positivity)

private lemma ali_choKimSugawa_bound {B D r : ℝ}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hBD1 : B * (2 * B - 1) ≤ D) (hBD2 : D ≤ B)
    (hr_pos : 0 < r) (hr_lt : r < 1) :
    let p₀ := 2 - 8 * B + 8 * D
    let q₀ := 1 - 2 * B
    (1 - r ^ 2) * choKimSugawaY (p₀ / 2 * r ^ 3 / (1 - r ^ 2)) (2 * q₀ * r) (-r) ≤ 1 := by
  intro p₀ q₀
  have hp₀_ge : 4 * q₀ ^ 2 - 2 ≤ p₀ := by dsimp [p₀, q₀]; linarith
  have hp₀_le : p₀ ≤ 2 := by dsimp [p₀]; linarith
  set q : ℝ := |q₀|
  have hq0 : 0 ≤ q := abs_nonneg q₀
  have hq1 : q ≤ 1 := abs_le.mpr ⟨by dsimp [q₀]; linarith, by dsimp [q₀]; linarith⟩
  have hq_sq : 4 * q ^ 2 - 2 ≤ p₀ := by rw [sq_abs]; exact hp₀_ge
  have hw_pos : 0 < 1 - r ^ 2 := by
    have := mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)
    linarith [show (1 - r) * (1 + r) = 1 - r ^ 2 by ring]
  let A : ℝ := p₀ / 2 * r ^ 3 / (1 - r ^ 2)
  let B' : ℝ := 2 * q₀ * r
  let C : ℝ := -r
  have habsB : |B'| = 2 * q * r := by
    dsimp [B', q]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hr_pos]
  have hB'_sq : B' ^ 2 = 4 * q ^ 2 * r ^ 2 := by
    dsimp [B', q]; rw [sq_abs q₀]; ring
  have habsC : |C| = r := by dsimp [C]; rw [abs_neg, abs_of_pos hr_pos]
  by_cases hp₀_sign : p₀ ≤ 0
  · have hA_np : A ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) hw_pos.le
    have hAC_nn : 0 ≤ A * C := mul_nonneg_of_nonpos_of_nonpos hA_np (by dsimp [C]; linarith)
    have habsA : |A| = (-p₀ / 2) * r ^ 3 / (1 - r ^ 2) := by
      rw [abs_of_nonpos hA_np]; dsimp [A]; ring
    rw [choKimSugawaY_of_mul_nonneg hAC_nn]
    split_ifs with hB_cond
    · rw [habsA, habsB, habsC]
      have hsimp : (1 - r ^ 2) * ((-p₀ / 2) * r ^ 3 / (1 - r ^ 2) + 2 * q * r + r) =
          -p₀ * r ^ 3 / 2 + 2 * q * r * (1 - r ^ 2) + r * (1 - r ^ 2) := by
        field_simp [hw_pos.ne']
      rw [hsimp]
      have hf := ali_poly_f_nonneg hq0 hq1 hr_pos.le hr_lt.le
      have hp_term : (4 * q ^ 2 - 2) * r ^ 3 ≤ p₀ * r ^ 3 :=
        mul_le_mul_of_nonneg_right hq_sq (by positivity)
      linarith [show 1 - (-(4 * q ^ 2 - 2) * r ^ 3 / 2 + 2 * q * r * (1 - r ^ 2) +
          r * (1 - r ^ 2)) = 2 * q ^ 2 * r ^ 3 + 2 * q * r ^ 3 - 2 * q * r - r + 1 by ring]
    · rw [habsA, hB'_sq, habsC]
      have h1r : 1 - r ≠ 0 := by linarith
      have hsimp : (1 - r ^ 2) * (1 + (-p₀ / 2) * r ^ 3 / (1 - r ^ 2) +
          4 * q ^ 2 * r ^ 2 / (4 * (1 - r))) =
          1 - r ^ 2 * (p₀ * r - 2 * q ^ 2 * r - 2 * q ^ 2 + 2) / 2 := by
        field_simp [hw_pos.ne', h1r]
        ring
      rw [hsimp]
      have hnn : 0 ≤ r ^ 2 * (1 - q ^ 2) * (1 - r) :=
        mul_nonneg (mul_nonneg (sq_nonneg r) (by nlinarith)) (by linarith)
      have hp_term : (4 * q ^ 2 - 2) * r ≤ p₀ * r := mul_le_mul_of_nonneg_right hq_sq hr_pos.le
      have h1 : 2 * (1 - q ^ 2) * (1 - r) ≤ p₀ * r - 2 * q ^ 2 * r - 2 * q ^ 2 + 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg r)
      linarith
  · push Not at hp₀_sign
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hAC_neg : A * C < 0 := mul_neg_of_pos_of_neg hA_pos (by dsimp [C]; linarith)
    have habsA : |A| = p₀ / 2 * r ^ 3 / (1 - r ^ 2) := abs_of_pos hA_pos
    rw [choKimSugawaY_of_mul_neg hAC_neg]
    split_ifs with h1 h2
    · rw [habsA, hB'_sq, habsC]
      have h1r : 1 - r ≠ 0 := by linarith
      have hsimp : (1 - r ^ 2) * (1 - p₀ / 2 * r ^ 3 / (1 - r ^ 2) +
          4 * q ^ 2 * r ^ 2 / (4 * (1 - r))) =
          1 - r ^ 2 * (p₀ * r - 2 * q ^ 2 * r - 2 * q ^ 2 + 2) / 2 := by
        field_simp [hw_pos.ne', h1r]
        ring
      rw [hsimp]
      have hnn : 0 ≤ r ^ 2 * (1 - q ^ 2) * (1 - r) :=
        mul_nonneg (mul_nonneg (sq_nonneg r) (by nlinarith)) (by linarith)
      have hp_term : (4 * q ^ 2 - 2) * r ≤ p₀ * r := mul_le_mul_of_nonneg_right hq_sq hr_pos.le
      have hm1 : 2 * (1 - q ^ 2) * (1 - r) ≤ p₀ * r - 2 * q ^ 2 * r - 2 * q ^ 2 + 2 := by linarith
      have hm2 := mul_le_mul_of_nonneg_left hm1 (sq_nonneg r)
      linarith
    · rw [habsA, hB'_sq, habsC]
      have h1pr : 1 + r ≠ 0 := by linarith
      have hsimp : (1 - r ^ 2) * (1 + p₀ / 2 * r ^ 3 / (1 - r ^ 2) +
          4 * q ^ 2 * r ^ 2 / (4 * (1 + r))) =
          1 + r ^ 2 * (p₀ * r - 2 * q ^ 2 * r + 2 * q ^ 2 - 2) / 2 := by
        field_simp [hw_pos.ne', h1pr]
        ring
      rw [hsimp]
      have hnn : 0 ≤ r ^ 2 * (1 - q ^ 2) * (1 - r) :=
        mul_nonneg (mul_nonneg (sq_nonneg r) (by nlinarith)) (by linarith)
      have hp_term : p₀ * r ≤ 2 * r := mul_le_mul_of_nonneg_right hp₀_le hr_pos.le
      have hm1 : p₀ * r - 2 * q ^ 2 * r + 2 * q ^ 2 - 2 ≤ -(2 * (1 - q ^ 2) * (1 - r)) := by
        linarith
      have hm2 := mul_le_mul_of_nonneg_left hm1 (sq_nonneg r)
      linarith
    · rw [choKimSugawaR_def]
      split_ifs with hR1 hR2
      · rw [habsA, habsB, habsC]
        have hsimp : (1 - r ^ 2) * (p₀ / 2 * r ^ 3 / (1 - r ^ 2) + 2 * q * r - r) =
            p₀ * r ^ 3 / 2 + 2 * q * r * (1 - r ^ 2) - r * (1 - r ^ 2) := by
          field_simp [hw_pos.ne']
        rw [hsimp]
        have hp_term : p₀ * r ^ 3 ≤ 2 * r ^ 3 :=
          mul_le_mul_of_nonneg_right hp₀_le (by positivity)
        have hnn : 0 ≤ (1 - r) * (1 + 2 * (1 - q) * (r + r ^ 2)) :=
          mul_nonneg (by linarith)
            (add_nonneg zero_le_one (mul_nonneg (by linarith) (by positivity)))
        linarith [show 1 - (2 * r ^ 3 / 2 + 2 * q * r * (1 - r ^ 2) - r * (1 - r ^ 2)) =
          (1 - r) * (1 + 2 * (1 - q) * (r + r ^ 2)) by ring]
      · rw [habsA, habsB, habsC]
        have hsimp : (1 - r ^ 2) * (-p₀ / 2 * r ^ 3 / (1 - r ^ 2) + 2 * q * r + r) =
            -p₀ * r ^ 3 / 2 + 2 * q * r * (1 - r ^ 2) + r * (1 - r ^ 2) := by
          field_simp [hw_pos.ne']
        have hneg_eq : -(p₀ / 2 * r ^ 3 / (1 - r ^ 2)) = -p₀ / 2 * r ^ 3 / (1 - r ^ 2) := by ring
        rw [hneg_eq, hsimp]
        have hf := ali_poly_f_nonneg hq0 hq1 hr_pos.le hr_lt.le
        have hp_term : (4 * q ^ 2 - 2) * r ^ 3 ≤ p₀ * r ^ 3 :=
          mul_le_mul_of_nonneg_right hq_sq (by positivity)
        linarith [show 1 - (-(4 * q ^ 2 - 2) * r ^ 3 / 2 + 2 * q * r * (1 - r ^ 2) +
            r * (1 - r ^ 2)) = 2 * q ^ 2 * r ^ 3 + 2 * q * r ^ 3 - 2 * q * r - r + 1 by ring]
      · have hnotR2_q : ¬ (|(p₀ / 2 * r ^ 3 / (1 - r ^ 2)) * (2 * q * r)| ≤
            |-r| * (|2 * q * r| - 4 * |p₀ / 2 * r ^ 3 / (1 - r ^ 2)|)) := by
          intro hcon
          apply hR2
          have hB_abs_eq : |2 * q * r| = |B'| := by
            rw [habsB, abs_of_nonneg (by positivity)]
          rw [abs_mul, hB_abs_eq] at hcon
          rwa [abs_mul]
        have hB'_eq : B' ^ 2 = (2 * q * r) ^ 2 := by rw [hB'_sq]; ring
        dsimp only [A, B', C]
        rw [hB'_eq]
        exact ali_choKimSugawa_R3_bound hp₀_sign hp₀_le hq0 hq_sq hr_pos hr_lt hnotR2_q

/-- **Ali's cubic Carathéodory coefficient inequality.** For every normalized
Carathéodory function `p` and real parameters `B, D` satisfying `0 ≤ B ≤ 1` and
`B * (2 * B - 1) ≤ D ≤ B`, the Taylor coefficients `c₁ = deriv p 0`,
`c₂ = iteratedDeriv 2 p 0 / 2`, and `c₃ = iteratedDeriv 3 p 0 / 6` satisfy
`‖c₃ - 2 * B * c₁ * c₂ + D * c₁ ^ 3‖ ≤ 2`. -/
theorem norm_ali_cubic_functional_le {p : ℂ → ℂ}
    (hp : Complex.IsNormalizedCaratheodory p) {B D : ℝ}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hBD1 : B * (2 * B - 1) ≤ D) (hBD2 : D ≤ B) :
    ‖iteratedDeriv 3 p 0 / 6 - 2 * (B : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
      (D : ℂ) * (deriv p 0) ^ 3‖ ≤ 2 := by
  obtain ⟨t₁, t₂, t₃, ht₁, ht₂, ht₃, hc₁, hc₂, hc₃⟩ := hp.exists_coeff_one_two_three_repr
  set r : ℝ := ‖t₁‖
  have hr0 : 0 ≤ r := norm_nonneg t₁
  let u : ℂ := if t₁ = 0 then 1 else t₁ / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    by_cases h0 : t₁ = 0
    · simp [u, h0]
    · simp only [u, h0, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0]
      exact div_self (norm_ne_zero_iff.mpr h0)
  have ht₁_eq : t₁ = (r : ℂ) * u := by
    by_cases h0 : t₁ = 0
    · simp [u, h0, r]
    · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      simp only [u, h0, ↓reduceIte]
      exact (mul_div_cancel₀ t₁ hr_ne).symm
  have hconj_t₁ : starRingEnd ℂ t₁ = (r : ℂ) * starRingEnd ℂ u := by
    rw [ht₁_eq, map_mul, Complex.conj_ofReal]
  have hu_conj : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
    norm_num
  let ζ : ℂ := (starRingEnd ℂ u) ^ 2 * t₂
  let η : ℂ := (starRingEnd ℂ u) ^ 3 * t₃
  have hζ_norm : ‖ζ‖ = ‖t₂‖ := by
    simp [ζ, norm_pow, hu_norm]
  have hη_norm : ‖η‖ = ‖t₃‖ := by
    simp [η, norm_pow, hu_norm]
  have ht₂_eq : t₂ = u ^ 2 * ζ := by
    dsimp only [ζ]
    linear_combination -(t₂ * (u * starRingEnd ℂ u + 1)) * hu_conj
  have ht₃_eq : t₃ = u ^ 3 * η := by
    dsimp only [η]
    linear_combination -(t₃ * ((u * starRingEnd ℂ u) ^ 2 + u * starRingEnd ℂ u + 1)) * hu_conj
  have hrew : iteratedDeriv 3 p 0 / 6 - 2 * (B : ℂ) * deriv p 0 * (iteratedDeriv 2 p 0 / 2) +
      (D : ℂ) * (deriv p 0) ^ 3 =
    u ^ 3 * ((((2 - 8 * B + 8 * D) * r ^ 3 : ℝ) : ℂ) +
      ((4 * (1 - 2 * B) * (1 - r ^ 2) * r : ℝ) : ℂ) * ζ +
      ((-2 * (1 - r ^ 2) * r : ℝ) : ℂ) * ζ ^ 2 +
      ((2 * (1 - r ^ 2) * (1 - ‖ζ‖ ^ 2) : ℝ) : ℂ) * η) := by
    rw [hc₁, hc₂, hc₃, hconj_t₁, ht₁_eq, ht₂_eq, ht₃_eq]
    have hcast2 : ((1 - ‖u ^ 2 * ζ‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
      rw [norm_mul, norm_pow, hu_norm, one_pow, one_mul]
    rw [hcast2]
    push_cast
    linear_combination 2 * ((r : ℂ) ^ 3 - (r : ℂ)) * u ^ 3 * ζ ^ 2 * hu_conj
  rw [hrew, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
  have hζ_le1 : ‖ζ‖ ≤ 1 := by rw [hζ_norm]; exact ht₂
  have hη_le1 : ‖η‖ ≤ 1 := by rw [hη_norm]; exact ht₃
  have htri :
      ‖(((2 - 8 * B + 8 * D) * r ^ 3 : ℝ) : ℂ) +
          ((4 * (1 - 2 * B) * (1 - r ^ 2) * r : ℝ) : ℂ) * ζ +
          ((-2 * (1 - r ^ 2) * r : ℝ) : ℂ) * ζ ^ 2 +
          ((2 * (1 - r ^ 2) * (1 - ‖ζ‖ ^ 2) : ℝ) : ℂ) * η‖ ≤
        ‖(((2 - 8 * B + 8 * D) * r ^ 3 : ℝ) : ℂ) +
          ((4 * (1 - 2 * B) * (1 - r ^ 2) * r : ℝ) : ℂ) * ζ +
          ((-2 * (1 - r ^ 2) * r : ℝ) : ℂ) * ζ ^ 2‖ +
          2 * (1 - r ^ 2) * (1 - ‖ζ‖ ^ 2) := by
    refine (norm_add_le _ _).trans ?_
    gcongr
    have h1 : 0 ≤ 1 - r ^ 2 := by
      have := mul_nonneg (show 0 ≤ 1 - r by linarith) (show 0 ≤ 1 + r by linarith)
      linarith [show (1 - r) * (1 + r) = 1 - r ^ 2 by ring]
    have h2 : 0 ≤ 1 - ‖ζ‖ ^ 2 := by
      have := mul_nonneg (show 0 ≤ 1 - ‖ζ‖ by linarith)
        (show 0 ≤ 1 + ‖ζ‖ by linarith [norm_nonneg ζ])
      linarith [show (1 - ‖ζ‖) * (1 + ‖ζ‖) = 1 - ‖ζ‖ ^ 2 by ring]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hη_le1
  refine htri.trans ?_
  rcases hr0.eq_or_lt with hr_zero | hr_pos
  · rw [← hr_zero]
    simp only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
      Complex.ofReal_zero, zero_mul, add_zero, norm_zero, zero_add, mul_one]
    linarith [sq_nonneg ‖ζ‖]
  · rcases ht₁.eq_or_lt with hr_one | hr_lt
    · rw [hr_one]
      simp only [one_pow, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      refine abs_le.mpr ⟨?_, ?_⟩
      · nlinarith [sq_nonneg (2 * B - 1)]
      · linarith
    · let p₀ : ℝ := 2 - 8 * B + 8 * D
      let q₀ : ℝ := 1 - 2 * B
      let A : ℝ := p₀ / 2 * r ^ 3 / (1 - r ^ 2)
      let B' : ℝ := 2 * q₀ * r
      let C : ℝ := -r
      have hw_pos : 0 < 1 - r ^ 2 := by
        have := mul_pos (show 0 < 1 - r by linarith) (show 0 < 1 + r by linarith)
        linarith [show (1 - r) * (1 + r) = 1 - r ^ 2 by ring]
      have hw_ne : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
        have : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
        simpa using this
      have hpull : (((2 - 8 * B + 8 * D) * r ^ 3 : ℝ) : ℂ) +
          ((4 * (1 - 2 * B) * (1 - r ^ 2) * r : ℝ) : ℂ) * ζ +
          ((-2 * (1 - r ^ 2) * r : ℝ) : ℂ) * ζ ^ 2 =
          ((2 * (1 - r ^ 2) : ℝ) : ℂ) * ((A : ℂ) + (B' : ℂ) * ζ + (C : ℂ) * ζ ^ 2) := by
        dsimp [A, B', C, p₀, q₀]
        push_cast
        field_simp [hw_ne]
        ring
      have hnorm_pull : ‖(((2 - 8 * B + 8 * D) * r ^ 3 : ℝ) : ℂ) +
          ((4 * (1 - 2 * B) * (1 - r ^ 2) * r : ℝ) : ℂ) * ζ +
          ((-2 * (1 - r ^ 2) * r : ℝ) : ℂ) * ζ ^ 2‖ =
          2 * (1 - r ^ 2) * ‖(A : ℂ) + (B' : ℂ) * ζ + (C : ℂ) * ζ ^ 2‖ := by
        rw [hpull, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnorm_pull]
      have hζ_mem : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hζ_le1
      have hY := norm_add_mul_add_mul_sq_add_one_sub_norm_sq_le_choKimSugawaY
        (A := A) (B := B') (C := C) hζ_mem
      have hmain := ali_choKimSugawa_bound hB0 hB1 hBD1 hBD2 hr_pos hr_lt
      have hscale := mul_le_mul_of_nonneg_left hY (show 0 ≤ 2 * (1 - r ^ 2) by positivity)
      dsimp only [A, B', C, p₀, q₀] at hscale
      linarith

end AliCubic

end Papers.arxiv_2412_09127

end
