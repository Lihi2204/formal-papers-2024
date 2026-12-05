module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei D. Polyanin, Nikolay A. Kudryashov,
   "Exact solutions and reductions of nonlinear Schr\"odinger equations with delay",
   arXiv:2411.19349 (v1), https://arxiv.org/abs/2411.19349v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19349.Defs
public import Papers.arxiv_2411_19349.Transformations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Compiled Source Discrepancies in `arXiv:2411.19349v1`

This module formalizes concrete counterexamples on genuine carriers for the four mathematical
discrepancies in `main.tex` (`arXiv:2411.19349v1`) documented in
`README.md#formalization-notes`:

1. **Erratum 1 (`Section 3.4, 2°`)**: `r(z) = β_n |sin(σ_n z + C_4)|` is not
   differentiable at nodal points (`z = 0` for `β = 1, σ = 1, C_4 = 0`), whereas the signed
   amplitude `r(z) = β_n sin(σ_n z + C_4)` is smooth everywhere.
2. **Erratum 2 (`Section 5.1, 3°`)**: for `F(|u|, |ū|) = |u|^2 - |ū|^2`
   (`f(z) = z`, `g(w) = w^2`), the linear-amplitude formula `\label{equ07}` fails to satisfy
   `\label{eq01}` even on the positive-amplitude region `r > 0, r̄ > 0`.
3. **Erratum 3 (`Section 5.1, 6°`)**: for `F(|u|, |ū|) = f(g(|ū|) / g(|u|))`, (a) non-homogeneous
   `g(w) = w + 1` breaks separation of variables in `\label{equ11}`–`\label{equ13}`, and (b) the
   periodic dispersion relation `\label{equ07y}` uses `f(0)` instead of `f(1)`.
4. **Erratum 4 (`Section 5.2, 2°`)**: `b₁ = 1, b₂ = 0, b₃ = 1` satisfies
   `b₁^2 - 4 b₁ b₂ ≥ 0`, yet `|u|^2 + |ū|^2` cannot be factored over `ℝ` as
   `b (|u| - c₁ |ū|)(|u| - c₂ |ū|)`.

## Main declarations

- `Papers.arxiv_2411_19349.erratum1_abs_sin_not_differentiableAt_zero`,
  `Papers.arxiv_2411_19349.erratum1_signed_sin_differentiable`
- `Papers.arxiv_2411_19349.erratum2_linear_ansatz_residual_ne_zero`,
  `Papers.arxiv_2411_19349.erratum2_not_isDelayNlsSolOn`
- `Papers.arxiv_2411_19349.erratum3a_separated_ansatz_not_zero_at_both`,
  `Papers.arxiv_2411_19349.erratum3a_no_separated_delayNlsSol`,
  `Papers.arxiv_2411_19349.erratum3b_f0_shift_residual_ne_zero`,
  `Papers.arxiv_2411_19349.erratum3b_f1_shift_isDelayNlsSolOn`
- `Papers.arxiv_2411_19349.erratum4_discriminant_nonneg`,
  `Papers.arxiv_2411_19349.erratum4_sum_of_squares_not_factored`

## Source correspondence

- `main.tex` (`arXiv:2411.19349v1`), Section 3.4 (`2°`, line 546), Section 5.1 (`3°`, lines
  698–700; `6°`,
  lines 800–805), and Section 5.2 (`2°`, lines 853–854).

## Formalization Notes

- `README.md#formalization-notes`, Errata 1–4.
-/

open scoped Topology

public section

namespace Papers.arxiv_2411_19349

/-! ### Erratum 1: Nodal non-differentiability of `|sin z|` (`Section 3.4, 2°`) -/

private lemma abs_sin_eventuallyEq_right :
    (fun z : ℝ ↦ |Real.sin z|) =ᶠ[𝓝[≥] (0 : ℝ)] Real.sin := by
  have hmem : Set.Icc (0 : ℝ) Real.pi ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Iio Real.pi, isOpen_Iio, Real.pi_pos, fun _ ⟨h1, h2⟩ ↦ ⟨h2, le_of_lt h1⟩⟩
  exact Filter.eventuallyEq_of_mem hmem fun z hz ↦ abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hz)

private lemma abs_sin_eventuallyEq_left :
    (fun z : ℝ ↦ |Real.sin z|) =ᶠ[𝓝[≤] (0 : ℝ)] fun z : ℝ ↦ -Real.sin z := by
  have hmem : Set.Icc (-Real.pi) (0 : ℝ) ∈ 𝓝[≤] (0 : ℝ) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Ioi (-Real.pi), isOpen_Ioi, neg_lt_zero.mpr Real.pi_pos,
      fun _ ⟨h1, h2⟩ ↦ ⟨le_of_lt h1, h2⟩⟩
  refine Filter.eventuallyEq_of_mem hmem fun z hz ↦ abs_of_nonpos ?_
  have hneg : 0 ≤ Real.sin (-z) :=
    Real.sin_nonneg_of_mem_Icc ⟨neg_nonneg.mpr hz.2, neg_le.mp hz.1⟩
  rw [Real.sin_neg] at hneg
  linarith

/-- For `β = 1, σ = 1, C₄ = 0`, the absolute-value profile `r(z) = |sin z|` in `\label{eq09a**}`
has left derivative `-1` and right derivative `+1` at `z = 0`, so it is not differentiable at the
nodal point `z = 0` and cannot be a classical `C²` solution of `\label{eq09**}`. -/
theorem erratum1_abs_sin_not_differentiableAt_zero :
    ¬ DifferentiableAt ℝ (fun z : ℝ ↦ |Real.sin z|) 0 := by
  intro hd
  have hright : HasDerivWithinAt (fun z : ℝ ↦ |Real.sin z|) (Real.cos 0) (Set.Ici 0) 0 :=
    (Real.hasDerivAt_sin 0).hasDerivWithinAt.congr_of_eventuallyEq
      abs_sin_eventuallyEq_right (by simp)
  have hleft : HasDerivWithinAt (fun z : ℝ ↦ |Real.sin z|) (-Real.cos 0) (Set.Iic 0) 0 :=
    (Real.hasDerivAt_sin 0).neg.hasDerivWithinAt.congr_of_eventuallyEq
      abs_sin_eventuallyEq_left (by simp)
  have hd_right : deriv (fun z : ℝ ↦ |Real.sin z|) 0 = Real.cos 0 :=
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hd_left : deriv (fun z : ℝ ↦ |Real.sin z|) 0 = -Real.cos 0 :=
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
  rw [Real.cos_zero] at hd_right hd_left
  linarith

/-- By contrast, removing the absolute-value bars gives the smooth signed amplitude
`r(z) = β sin(σ z + C₄)`, which is differentiable everywhere on `ℝ`. -/
theorem erratum1_signed_sin_differentiable (β σ C₄ : ℝ) :
    Differentiable ℝ (fun z : ℝ ↦ β * Real.sin (σ * z + C₄)) :=
  (Real.differentiable_sin.comp ((differentiable_id.const_mul σ).add_const C₄)).const_mul β

/-! ### Erratum 2: Linear ansatz failure for `F(|u|, |ū|) = |u|² - |ū|²` (`Section 5.1, 3°`) -/

private lemma affine_1d_partials (a b c x t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ a * x + b * s + c) t ∧
    DifferentiableAt ℝ (fun y : ℝ ↦ a * y + b * t + c) x ∧
    DifferentiableAt ℝ (fun y : ℝ ↦ rdx (fun z s ↦ a * z + b * s + c) y t) x ∧
    rdt (fun z s ↦ a * z + b * s + c) x t = b ∧
    rdx (fun z s ↦ a * z + b * s + c) x t = a ∧
    rdxx (fun z s ↦ a * z + b * s + c) x t = 0 := by
  have ht : HasDerivAt (fun s : ℝ ↦ a * x + b * s + c) b t := by
    simpa using (((hasDerivAt_id t).const_mul b).const_add (a * x)).add_const c
  have hx : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ a * z + b * t + c) a y := fun y ↦ by
    simpa using (((hasDerivAt_id y).const_mul a).add_const (b * t)).add_const c
  have hdx_eq : (fun y : ℝ ↦ rdx (fun z s ↦ a * z + b * s + c) y t) = fun _ : ℝ ↦ a := by
    ext y; rw [rdx_apply]; exact (hx y).deriv
  refine ⟨ht.differentiableAt, (hx x).differentiableAt, ?_, ?_, ?_, ?_⟩
  · rw [hdx_eq]; exact differentiableAt_const a
  · rw [rdt_apply]; exact ht.deriv
  · rw [rdx_apply]; exact (hx x).deriv
  · rw [rdxx_apply, hdx_eq]; exact deriv_const x a

/-- For `F(z₁, z₂) = z₁² - z₂²` (`f(z) = z`, `g(w) = w²`, `b = 1`) and `k = τ = C₁ = C₂ = 1`,
`C₃ = C₄ = 0`, the linear-amplitude ansatz `\label{equ07}` has residual `18 exp(-3 i) ≠ 0` at
`(x, t) = (3, 0)`, even though `r(3, 0) = 3 > 0` and `r(3, -1) = 1 > 0`. -/
theorem erratum2_linear_ansatz_residual_ne_zero :
    delayNlsResidual 1 1 (fun z₁ z₂ ↦ z₁ ^ 2 - z₂ ^ 2)
      (polarAnsatz (fun x t ↦ x + 2 * t) (fun x t ↦ -x + t)) 3 0 ≠ 0 := by
  have hr_eq : (fun x t : ℝ ↦ x + 2 * t) = fun x t ↦ 1 * x + 2 * t + 0 := by ext; ring
  have hφ_eq : (fun x t : ℝ ↦ -x + t) = fun x t ↦ (-1) * x + 1 * t + 0 := by ext; ring
  rw [hr_eq, hφ_eq]
  obtain ⟨hrt, hrx, hrxx, _, _, hxx_val⟩ := affine_1d_partials 1 2 0 3 0
  obtain ⟨hφt, hφx, hφxx, hφt_val, hφx_val, _⟩ := affine_1d_partials (-1) 1 0 3 0
  have hbridge := delayNlsResidual_polarAnsatz_of_nonneg 1 1 (fun z₁ z₂ ↦ z₁ ^ 2 - z₂ ^ 2)
    (r := fun x t ↦ 1 * x + 2 * t + 0) (φ := fun x t ↦ (-1) * x + 1 * t + 0)
    hrt hφt (Filter.Eventually.of_forall fun y ↦ (affine_1d_partials 1 2 0 y 0).2.1)
    (Filter.Eventually.of_forall fun y ↦ (affine_1d_partials (-1) 1 0 y 0).2.1) hrxx hφxx
    (by norm_num) (by norm_num)
  have hres1 : polarRealSystemRes1 1 1 (fun z₁ z₂ ↦ z₁ ^ 2 - z₂ ^ 2)
      (fun x t ↦ 1 * x + 2 * t + 0) (fun x t ↦ (-1) * x + 1 * t + 0) 3 0 = 18 := by
    rw [polarRealSystemRes1_apply, hφt_val, hxx_val, hφx_val]; norm_num
  rw [hbridge, hres1]
  intro hzero
  have hre := congr_arg Complex.re ((mul_eq_zero.mp hzero).resolve_right (Complex.exp_ne_zero _))
  norm_num at hre

/-- Consequently, the linear-amplitude ansatz `\label{equ07}` is not a solution of `\label{eq01}`
for `F(|u|, |ū|) = |u|² - |ū|²` even when restricted to the positive-amplitude open domain
`{ (x, t) | 0 < x + 2 t ∧ 0 < x + 2 (t - 1) }`. -/
theorem erratum2_not_isDelayNlsSolOn :
    ¬ IsDelayNlsSolOn 1 1 (fun z₁ z₂ ↦ z₁ ^ 2 - z₂ ^ 2)
      { p : ℝ × ℝ | 0 < p.1 + 2 * p.2 ∧ 0 < p.1 + 2 * (p.2 - 1) }
      (polarAnsatz (fun x t ↦ x + 2 * t) (fun x t ↦ -x + t)) := by
  rw [isDelayNlsSolOn_def]
  intro hsol
  exact erratum2_linear_ansatz_residual_ne_zero (hsol 3 0 (by norm_num)).2.2.2

/-! ### Erratum 3: Obstructions for `F(|u|, |ū|) = f(g(|ū|) / g(|u|))` (`Section 5.1, 6°`) -/

private lemma exp_one_ratio_ne :
    (Real.exp 1 + 1) / 2 ≠ (Real.exp 1 * Real.exp 1 + 1) / (Real.exp 1 + 1) := by
  intro hratio
  have he_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hden : Real.exp 1 + 1 ≠ 0 := by linarith
  have hcross : (Real.exp 1 + 1) * (Real.exp 1 + 1) = 2 * (Real.exp 1 * Real.exp 1 + 1) := by
    field_simp [hden] at hratio; linarith
  nlinarith

/-- For `F(z₁, z₂) = (z₂ + 1) / (z₁ + 1)` (`f(z) = z`, `g(w) = w + 1`) and the separated amplitude
`r(x, t) = exp(x) exp(-t)` (`C₂ = C₃ = 1`), no phase `φ(x, t) = d(t)` independent of `x` can
make `polarRealSystemRes1` vanish at both `(0, 0)` and `(1, 0)`. -/
theorem erratum3a_separated_ansatz_not_zero_at_both (d : ℝ → ℝ) :
    ¬ (polarRealSystemRes1 1 1 (fun z₁ z₂ ↦ (z₂ + 1) / (z₁ + 1))
        (fun x t ↦ Real.exp x * Real.exp (-t)) (fun _x t ↦ d t) 0 0 = 0 ∧
      polarRealSystemRes1 1 1 (fun z₁ z₂ ↦ (z₂ + 1) / (z₁ + 1))
        (fun x t ↦ Real.exp x * Real.exp (-t)) (fun _x t ↦ d t) 1 0 = 0) := by
  rintro ⟨h0, h1⟩
  have heval : ∀ x : ℝ, polarRealSystemRes1 1 1 (fun z₁ z₂ ↦ (z₂ + 1) / (z₁ + 1))
      (fun x t ↦ Real.exp x * Real.exp (-t)) (fun _x t ↦ d t) x 0 =
      Real.exp x * (-deriv d 0 + 1 + (Real.exp x * Real.exp 1 + 1) / (Real.exp x + 1)) := by
    intro x
    have hdx_r : (fun y : ℝ ↦ rdx (fun z s ↦ Real.exp z * Real.exp (-s)) y 0) =
        fun y : ℝ ↦ Real.exp y * Real.exp (-0) := by
      ext y; rw [rdx_apply]; exact ((Real.hasDerivAt_exp y).mul_const _).deriv
    have hxx : rdxx (fun z s ↦ Real.exp z * Real.exp (-s)) x 0 = Real.exp x * Real.exp (-0) := by
      rw [rdxx_apply, hdx_r]; exact ((Real.hasDerivAt_exp x).mul_const _).deriv
    have hdx_φ : rdx (fun _x t ↦ d t) x 0 = 0 := by rw [rdx_apply]; exact deriv_const x (d 0)
    rw [polarRealSystemRes1_apply, rdt_apply, hxx, hdx_φ]
    simp only [neg_zero, Real.exp_zero, mul_one, zero_sub, neg_neg]; ring
  rw [heval 0, Real.exp_zero, one_mul, one_mul] at h0
  rw [heval 1] at h1
  have h1' : -deriv d 0 + 1 + (Real.exp 1 * Real.exp 1 + 1) / (Real.exp 1 + 1) = 0 :=
    (mul_eq_zero.mp h1).resolve_left (Real.exp_ne_zero 1)
  exact exp_one_ratio_ne (by linarith)

/-- Consequently, there is no `x`-independent phase `d : ℝ → ℝ` for which
`u(x, t) = exp(x) exp(-t) exp(i d(t))` is a global classical solution of `\label{eq01}` with
`F(|u|, |ū|) = (|ū| + 1) / (|u| + 1)`. -/
theorem erratum3a_no_separated_delayNlsSol :
    ¬ ∃ d : ℝ → ℝ, IsDelayNlsSol 1 1 (fun z₁ z₂ ↦ (z₂ + 1) / (z₁ + 1))
      (polarAnsatz (fun x t ↦ Real.exp x * Real.exp (-t)) (fun _x t ↦ d t)) := by
  rintro ⟨d, hsol⟩
  rw [isDelayNlsSol_def, isDelayNlsSolOn_def] at hsol
  let g : ℝ → ℂ := fun s ↦ (Real.exp (-s) : ℂ) * Complex.exp ((d s : ℂ) * Complex.I)
  have hu : ∀ x s : ℝ, polarAnsatz (fun x t ↦ Real.exp x * Real.exp (-t))
      (fun _x t ↦ d t) x s = (Real.exp x : ℂ) * g s := by
    intro x s; simp only [polarAnsatz_apply, g, Complex.ofReal_mul]; ring
  have hpt : ∀ x : ℝ, Complex.I * deriv g 0 + g 0 +
      (((Real.exp x * Real.exp 1 + 1) / (Real.exp x + 1) : ℝ) : ℂ) * g 0 = 0 := by
    intro x
    have hdt : dt (polarAnsatz (fun x t ↦ Real.exp x * Real.exp (-t)) (fun _x t ↦ d t)) x 0 =
        (Real.exp x : ℂ) * deriv g 0 := by
      rw [dt_apply, show (fun s ↦ polarAnsatz (fun x t ↦ Real.exp x * Real.exp (-t))
        (fun _x t ↦ d t) x s) = fun s ↦ (Real.exp x : ℂ) * g s from funext (hu x),
        deriv_const_mul_field]
    have hdx : ∀ y : ℝ, dx (polarAnsatz (fun x t ↦ Real.exp x * Real.exp (-t))
        (fun _x t ↦ d t)) y 0 = (Real.exp y : ℂ) * g 0 := fun y ↦ by
      rw [dx_apply, show (fun z ↦ polarAnsatz (fun x t ↦ Real.exp x * Real.exp (-t))
        (fun _x t ↦ d t) z 0) = fun z ↦ (Real.exp z : ℂ) * g 0 from funext (fun z ↦ hu z 0),
        deriv_mul_const_field, (Real.hasDerivAt_exp y).ofReal_comp.deriv]
    have hdxx : dxx (polarAnsatz (fun x t ↦ Real.exp x * Real.exp (-t)) (fun _x t ↦ d t)) x 0 =
        (Real.exp x : ℂ) * g 0 := by
      rw [dxx_apply, funext hdx, deriv_mul_const_field, (Real.hasDerivAt_exp x).ofReal_comp.deriv]
    have h := (hsol x 0 trivial).2.2.2
    rw [delayNlsResidual_apply, hdt, hdxx, norm_polarAnsatz, norm_polarAnsatz,
      abs_of_nonneg (mul_nonneg (Real.exp_nonneg x) (Real.exp_nonneg (-0))),
      abs_of_nonneg (mul_nonneg (Real.exp_nonneg x) (Real.exp_nonneg (-(0 - 1)))), hu x 0] at h
    simp only [neg_zero, Real.exp_zero, mul_one, zero_sub, neg_neg, Complex.ofReal_one,
      one_mul] at h
    have hfac : (Real.exp x : ℂ) * (Complex.I * deriv g 0 + g 0 +
        (((Real.exp x * Real.exp 1 + 1) / (Real.exp x + 1) : ℝ) : ℂ) * g 0) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp hfac).resolve_left (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero x))
  have h0 := hpt 0; have h1 := hpt 1
  simp only [Real.exp_zero, one_mul] at h0 h1
  rw [one_add_one_eq_two] at h0
  have hg0 : g 0 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero (-0))) (Complex.exp_ne_zero _)
  have hdiff : ((((Real.exp 1 + 1) / 2 : ℝ) : ℂ) -
      (((Real.exp 1 * Real.exp 1 + 1) / (Real.exp 1 + 1) : ℝ) : ℂ)) * g 0 = 0 := by
    linear_combination h0 - h1
  exact exp_one_ratio_ne (Complex.ofReal_injective
    (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hg0)))

private lemma sin_x_partials (x t : ℝ) :
    DifferentiableAt ℝ (fun _s : ℝ ↦ Real.sin x) t ∧
    DifferentiableAt ℝ (fun y : ℝ ↦ Real.sin y) x ∧
    DifferentiableAt ℝ (fun y : ℝ ↦ rdx (fun z _s ↦ Real.sin z) y t) x ∧
    rdxx (fun z _s ↦ Real.sin z) x t = -Real.sin x := by
  have hdx_eq : (fun y : ℝ ↦ rdx (fun z _s ↦ Real.sin z) y t) = Real.cos := by
    ext y; rw [rdx_apply]; exact (Real.hasDerivAt_sin y).deriv
  refine ⟨differentiableAt_const _, (Real.hasDerivAt_sin x).differentiableAt, ?_, ?_⟩
  · rw [hdx_eq]; exact (Real.hasDerivAt_cos x).differentiableAt
  · rw [rdxx_apply, hdx_eq]; exact (Real.hasDerivAt_cos x).deriv

/-- Using `B₀ = -1 + f(0) = -1` from `\label{equ07y}` (`3°`) for `f(z) = z`, `g(w) = w`,
`k = τ = C₁ = C₂ = 1`, `C₃ = C₄ = 0`, `n = 0` produces a nonzero residual `1 ≠ 0` at
`(x, t) = (π / 2, 0)`. -/
theorem erratum3b_f0_shift_residual_ne_zero :
    delayNlsResidual 1 1 (fun z₁ z₂ ↦ z₂ / z₁)
      (polarAnsatz (fun x _t ↦ Real.sin x) (fun _x t ↦ (-1 : ℝ) * t)) (Real.pi / 2) 0 ≠ 0 := by
  have hφ_eq : (fun _x t : ℝ ↦ (-1 : ℝ) * t) = fun x t ↦ 0 * x + (-1) * t + 0 := by ext; ring
  rw [hφ_eq]
  obtain ⟨hrt, hrx, hrxx, hxx_val⟩ := sin_x_partials (Real.pi / 2) 0
  obtain ⟨hφt, hφx, hφxx, hφt_val, hφx_val, _⟩ := affine_1d_partials 0 (-1) 0 (Real.pi / 2) 0
  have hbridge := delayNlsResidual_polarAnsatz_of_nonneg 1 1 (fun z₁ z₂ ↦ z₂ / z₁)
    (r := fun x _t ↦ Real.sin x) (φ := fun x t ↦ 0 * x + (-1) * t + 0)
    hrt hφt (Filter.Eventually.of_forall fun y ↦ (sin_x_partials y 0).2.1)
    (Filter.Eventually.of_forall fun y ↦ (affine_1d_partials 0 (-1) 0 y 0).2.1) hrxx hφxx
    (by simp [Real.sin_pi_div_two]) (by simp [Real.sin_pi_div_two])
  have hres1 : polarRealSystemRes1 1 1 (fun z₁ z₂ ↦ z₂ / z₁)
      (fun x _t ↦ Real.sin x) (fun x t ↦ 0 * x + (-1) * t + 0) (Real.pi / 2) 0 = 1 := by
    rw [polarRealSystemRes1_apply, hφt_val, hxx_val, hφx_val]; simp
  rw [hbridge, hres1]
  intro hzero
  have hre := congr_arg Complex.re ((mul_eq_zero.mp hzero).resolve_right (Complex.exp_ne_zero _))
  norm_num at hre

/-- Replacing `f(0)` by `f(1)` (`B₀ = -1 + f(1) = 0`, as in `\label{equ07yy}` of `5°`) yields a
classical solution on `{ (x, t) | 0 < sin x }`. -/
theorem erratum3b_f1_shift_isDelayNlsSolOn :
    IsDelayNlsSolOn 1 1 (fun z₁ z₂ ↦ z₂ / z₁) { p : ℝ × ℝ | 0 < Real.sin p.1 }
      (polarAnsatz (fun x _t ↦ Real.sin x) (fun _x t ↦ (0 : ℝ) * t)) := by
  have hφ_eq : (fun _x t : ℝ ↦ (0 : ℝ) * t) = fun x t ↦ 0 * x + 0 * t + 0 := by ext; ring
  rw [hφ_eq]
  refine isDelayNlsSolOn_polarAnsatz_of_isPolarSystemSolOn
    (isOpen_lt continuous_const (Real.continuous_sin.comp continuous_fst)) ?_
    (fun x t hx ↦ ⟨le_of_lt hx, le_of_lt hx⟩)
  rw [isPolarSystemSolOn_def]
  intro x t hx
  have hx' : 0 < Real.sin x := hx
  obtain ⟨hrt, hrx, hrxx, hxx_val⟩ := sin_x_partials x t
  obtain ⟨hφt, hφx, hφxx, hφt_val, hφx_val, hφxx_val⟩ := affine_1d_partials 0 0 0 x t
  refine ⟨hrt, hφt, hrx, hrxx, hφx, hφxx, ?_, ?_⟩
  · rw [polarRealSystemRes1_apply, hφt_val, hxx_val, hφx_val, div_self (ne_of_gt hx')]; ring
  · rw [polarRealSystemRes2_apply, rdt_apply, deriv_const t (Real.sin x), hφx_val, hφxx_val]; ring

/-! ### Erratum 4: Misstated factorization discriminant (`Section 5.2, 2°`) -/

/-- The coefficients `b₁ = 1, b₂ = 0, b₃ = 1` satisfy the paper's stated inequality
`b₁² - 4 b₁ b₂ ≥ 0`. -/
theorem erratum4_discriminant_nonneg : (1 : ℝ) ^ 2 - 4 * 1 * 0 ≥ 0 := by norm_num

/-- Yet the quadratic potential `|u|² + |ū|²` (`b₁ = 1, b₂ = 0, b₃ = 1`) cannot be factored over `ℝ`
in the form `b (|u| - c₁ |ū|)(|u| - c₂ |ū|)`, since the true real discriminant
is `b₂² - 4 b₁ b₃ = -4 < 0`. -/
theorem erratum4_sum_of_squares_not_factored :
    ¬ ∃ b c₁ c₂ : ℝ, ∀ z₁ z₂ : ℝ,
      (1 : ℝ) * z₁ ^ 2 + 0 * z₁ * z₂ + 1 * z₂ ^ 2 = b * (z₁ - c₁ * z₂) * (z₁ - c₂ * z₂) := by
  rintro ⟨b, c₁, c₂, h⟩
  have h10 := h 1 0
  norm_num at h10
  have hc1 := h c₁ 1
  rw [← h10] at hc1
  have hsq : 0 ≤ c₁ ^ 2 := sq_nonneg c₁
  linarith

end Papers.arxiv_2411_19349
