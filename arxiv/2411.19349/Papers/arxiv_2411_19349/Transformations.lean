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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Transformations and Polar Reduction for Nonlinear Schrödinger Equations with Delay

This module formalizes the six-parameter scaling, shift, and phase-rotation transformation and the
polar amplitude-phase decomposition for the one-dimensional nonlinear Schrödinger equation with
constant or variable time delay.

## Main declarations

- `Papers.arxiv_2411_19349.scaledPhaseField`: six-parameter scaling, shift, and phase rotation
  `u(x, t) = U((x - C₂)/C₁, (t - C₄)/C₃) exp(i (C₅ (t - C₄)/C₃ + C₆))`.
- `Papers.arxiv_2411_19349.delayNlsResidual_scaledPhaseField`,
  `Papers.arxiv_2411_19349.isDelayNlsSol_scaledPhaseField_iff`: exact residual transformation and
  solution equivalence under scaling, shifts, and phase rotations.
- `Papers.arxiv_2411_19349.dt_polarAnsatz`, `Papers.arxiv_2411_19349.dx_polarAnsatz`,
  `Papers.arxiv_2411_19349.dxx_polarAnsatz`: partial derivatives of `u = r exp(i φ)`.
- `Papers.arxiv_2411_19349.polar_lhs_identity`,
  `Papers.arxiv_2411_19349.polar_var_lhs_identity`,
  `Papers.arxiv_2411_19349.isDelayNlsSolOn_polarAnsatz_iff`,
  `Papers.arxiv_2411_19349.isDelayNlsVarSolOn_polarAnsatz_iff`,
  `Papers.arxiv_2411_19349.isDelayNlsSolOn_polarAnsatz_of_sq_potential`: algebraic residual
  identities and solution equivalences between the complex delay nonlinear Schrödinger equation and
  the coupled real polar PDE system (for constant and variable delay, and signed amplitudes when
  the potential depends only on squared moduli).

## Source correspondence

- `main.tex` (`arXiv:2411.19349v1`), Section 2.2 (`1°`,
  `\label{eq01*}`–`\label{eq01**}`, and `2°`, `\label{eq02}`–`\label{eq04}`), together with the
  variable-delay extensions used in Remarks 3–4 and Section 4.

## Formalization Notes

None.
-/

open scoped Topology

public section

namespace Papers.arxiv_2411_19349

/-! ### Private calculus helpers -/

private lemma hasDerivAt_ofReal_apply {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun y : ℝ ↦ (f y : ℂ)) ((deriv f x : ℝ) : ℂ) x :=
  hf.hasDerivAt.ofReal_comp

private lemma hasDerivAt_exp_ofReal_mul_I {φ : ℝ → ℝ} {x : ℝ} (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp ((φ y : ℂ) * Complex.I))
      (Complex.I * ((deriv φ x : ℝ) : ℂ) * Complex.exp ((φ x : ℂ) * Complex.I)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (φ y : ℂ) * Complex.I)
      (((deriv φ x : ℝ) : ℂ) * Complex.I) x :=
    (hasDerivAt_ofReal_apply hφ).mul_const Complex.I
  have hcomp : HasDerivAt (fun y : ℝ ↦ Complex.exp ((φ y : ℂ) * Complex.I))
      ((((deriv φ x : ℝ) : ℂ) * Complex.I) • Complex.exp ((φ x : ℂ) * Complex.I)) x :=
    (Complex.hasDerivAt_exp ((φ x : ℂ) * Complex.I)).scomp x h1
  convert hcomp using 1; rw [smul_eq_mul]; ring

private lemma hasDerivAt_polar_1d {r φ : ℝ → ℝ} {x : ℝ}
    (hr : DifferentiableAt ℝ r x) (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun y : ℝ ↦ (r y : ℂ) * Complex.exp ((φ y : ℂ) * Complex.I))
      ((((deriv r x : ℝ) : ℂ) + Complex.I * (r x : ℂ) * ((deriv φ x : ℝ) : ℂ)) *
        Complex.exp ((φ x : ℂ) * Complex.I)) x := by
  convert (hasDerivAt_ofReal_apply hr).mul (hasDerivAt_exp_ofReal_mul_I hφ) using 1; ring

private lemma hasDerivAt_affine_div (a b c : ℝ) : HasDerivAt (fun y : ℝ ↦ (y - b) / a) a⁻¹ c := by
  simpa [one_div] using ((hasDerivAt_id c).sub_const b).div_const a

private lemma affine_div_eval {a b X : ℝ} (ha : a ≠ 0) : ((a * X + b) - b) / a = X := by
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ ha]

private lemma affine_mul_div_add {a b x : ℝ} (ha : a ≠ 0) : a * ((x - b) / a) + b = x := by
  rw [mul_div_cancel₀ _ ha, sub_add_cancel]

private lemma deriv_comp_affine_div {g : ℝ → ℂ} {a b X : ℝ} (ha : a ≠ 0)
    (hg : DifferentiableAt ℝ g X) :
    deriv (fun y : ℝ ↦ g ((y - b) / a)) (a * X + b) = (a : ℂ)⁻¹ * deriv g X := by
  have hg' : HasDerivAt g (deriv g X) (((a * X + b) - b) / a) := by
    rw [affine_div_eval ha]; exact hg.hasDerivAt
  have hcomp : HasDerivAt (fun y : ℝ ↦ g ((y - b) / a)) ((a⁻¹ : ℝ) • deriv g X) (a * X + b) :=
    hg'.scomp (a * X + b) (hasDerivAt_affine_div a b (a * X + b))
  rw [hcomp.deriv, Complex.real_smul, Complex.ofReal_inv]

private lemma differentiableAt_comp_affine_div {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {g : ℝ → α} {a b X : ℝ} (ha : a ≠ 0) (hg : DifferentiableAt ℝ g X) :
    DifferentiableAt ℝ (fun y : ℝ ↦ g ((y - b) / a)) (a * X + b) := by
  have hg' : DifferentiableAt ℝ g (((a * X + b) - b) / a) := by
    rw [affine_div_eval ha]; exact hg
  exact hg'.comp (a * X + b) (hasDerivAt_affine_div a b (a * X + b)).differentiableAt

private lemma polarSystemRes_eq_zero_of_mul_exp_eq_zero {A B φ : ℝ}
    (h : ((A : ℂ) + Complex.I * (B : ℂ)) * Complex.exp ((φ : ℂ) * Complex.I) = 0) :
    A = 0 ∧ B = 0 := by
  have h0 := (mul_eq_zero.mp h).resolve_right (Complex.exp_ne_zero _)
  exact ⟨by simpa using congr_arg Complex.re h0, by simpa using congr_arg Complex.im h0⟩

/-! ### Section 2.2 ($1^\circ$): Scaling, shift, and phase transformation -/

/-- Six-parameter scaling, space-time shift, and linear phase rotation transforming `U(X, T)` into
`u(x, t) = U((x - C₂)/C₁, (t - C₄)/C₃) exp(i (C₅ (t - C₄)/C₃ + C₆))`. -/
@[expose] noncomputable def scaledPhaseField (C₁ C₂ C₃ C₄ C₅ C₆ : ℝ)
    (U : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  U ((x - C₂) / C₁) ((t - C₄) / C₃) *
    Complex.exp (((C₅ * ((t - C₄) / C₃) + C₆ : ℝ) : ℂ) * Complex.I)

@[simp, grind =]
theorem scaledPhaseField_apply (C₁ C₂ C₃ C₄ C₅ C₆ : ℝ) (U : ℝ → ℝ → ℂ) (x t : ℝ) :
    scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U x t =
      U ((x - C₂) / C₁) ((t - C₄) / C₃) *
        Complex.exp (((C₅ * ((t - C₄) / C₃) + C₆ : ℝ) : ℂ) * Complex.I) := rfl

/-- Evaluation of `scaledPhaseField` at `(C₁ * X + C₂, C₃ * T + C₄)`. -/
theorem scaledPhaseField_eval_affine {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) (U : ℝ → ℝ → ℂ) (X T : ℝ) :
    scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U (C₁ * X + C₂) (C₃ * T + C₄) =
      U X T * Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
  rw [scaledPhaseField_apply, affine_div_eval hC₁, affine_div_eval hC₃]

/-- Norm invariance of `scaledPhaseField` at `(C₁ * X + C₂, C₃ * T + C₄)`. -/
theorem norm_scaledPhaseField_eval_affine {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) (U : ℝ → ℝ → ℂ) (X T : ℝ) :
    ‖scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U (C₁ * X + C₂) (C₃ * T + C₄)‖ = ‖U X T‖ := by
  rw [scaledPhaseField_eval_affine hC₁ hC₃, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Time differentiability of `scaledPhaseField` at `(C₁ * X + C₂, C₃ * T + C₄)`. -/
theorem differentiableAt_scaledPhaseField_time {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) {U : ℝ → ℝ → ℂ} {X T : ℝ} (hUT : DifferentiableAt ℝ (fun S ↦ U X S) T) :
    DifferentiableAt ℝ
      (fun s ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U (C₁ * X + C₂) s) (C₃ * T + C₄) := by
  have hphase : DifferentiableAt ℝ (fun s : ℝ ↦ C₅ * ((s - C₄) / C₃) + C₆) (C₃ * T + C₄) :=
    ((hasDerivAt_affine_div C₃ C₄ (C₃ * T + C₄)).differentiableAt.const_mul C₅).add_const C₆
  have heq : (fun s ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U (C₁ * X + C₂) s) =
      fun s ↦ U X ((s - C₄) / C₃) *
        Complex.exp (((C₅ * ((s - C₄) / C₃) + C₆ : ℝ) : ℂ) * Complex.I) := by
    ext s; rw [scaledPhaseField_apply, affine_div_eval hC₁]
  rw [heq]; exact (differentiableAt_comp_affine_div (b := C₄) hC₃ hUT).mul
    (hasDerivAt_exp_ofReal_mul_I hphase).differentiableAt

/-- First time derivative of `scaledPhaseField` at `(C₁ * X + C₂, C₃ * T + C₄)`. -/
theorem dt_scaledPhaseField {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) {U : ℝ → ℝ → ℂ} {X T : ℝ} (hUT : DifferentiableAt ℝ (fun S ↦ U X S) T) :
    dt (scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U) (C₁ * X + C₂) (C₃ * T + C₄) =
      (C₃ : ℂ)⁻¹ * (dt U X T + Complex.I * (C₅ : ℂ) * U X T) *
        Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
  rw [dt_apply, dt_apply]
  have hUT' : HasDerivAt (fun S ↦ U X S) (deriv (fun S ↦ U X S) T) (((C₃ * T + C₄) - C₄) / C₃) := by
    rw [affine_div_eval hC₃]; exact hUT.hasDerivAt
  have hUcomp : HasDerivAt (fun s ↦ U X ((s - C₄) / C₃))
      ((C₃⁻¹ : ℝ) • deriv (fun S ↦ U X S) T) (C₃ * T + C₄) :=
    hUT'.scomp (C₃ * T + C₄) (hasDerivAt_affine_div C₃ C₄ (C₃ * T + C₄))
  have hphase : HasDerivAt (fun s : ℝ ↦ C₅ * ((s - C₄) / C₃) + C₆)
      (C₅ * C₃⁻¹) (C₃ * T + C₄) := by
    simpa using ((hasDerivAt_affine_div C₃ C₄ (C₃ * T + C₄)).const_mul C₅).add_const C₆
  have hexp : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (((C₅ * ((s - C₄) / C₃) + C₆ : ℝ) : ℂ) * Complex.I))
      (Complex.I * ((C₅ * C₃⁻¹ : ℝ) : ℂ) *
        Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I)) (C₃ * T + C₄) := by
    have h0 := hasDerivAt_exp_ofReal_mul_I hphase.differentiableAt
    rw [hphase.deriv, affine_div_eval hC₃] at h0; exact h0
  have heq : (fun s ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U (C₁ * X + C₂) s) =
      fun s ↦ U X ((s - C₄) / C₃) *
        Complex.exp (((C₅ * ((s - C₄) / C₃) + C₆ : ℝ) : ℂ) * Complex.I) := by
    ext s; rw [scaledPhaseField_apply, affine_div_eval hC₁]
  rw [heq]; convert (hUcomp.mul hexp).deriv using 1
  rw [affine_div_eval hC₃, Complex.real_smul]; push_cast; ring

/-- Spatial differentiability of `scaledPhaseField` at `(C₁ * X + C₂, C₃ * T + C₄)`. -/
theorem differentiableAt_scaledPhaseField_space {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) {U : ℝ → ℝ → ℂ} {X T : ℝ} (hUX : DifferentiableAt ℝ (fun Y ↦ U Y T) X) :
    DifferentiableAt ℝ
      (fun y ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U y (C₃ * T + C₄)) (C₁ * X + C₂) := by
  have heq : (fun y ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U y (C₃ * T + C₄)) =
      fun y ↦ U ((y - C₂) / C₁) T * Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
    ext y; rw [scaledPhaseField_apply, affine_div_eval hC₃]
  rw [heq]; exact (differentiableAt_comp_affine_div (b := C₂) hC₁ hUX).mul_const _

/-- First spatial derivative of `scaledPhaseField` at `(C₁ * X + C₂, C₃ * T + C₄)`. -/
theorem dx_scaledPhaseField {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) {U : ℝ → ℝ → ℂ} {X T : ℝ} (hUX : DifferentiableAt ℝ (fun Y ↦ U Y T) X) :
    dx (scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U) (C₁ * X + C₂) (C₃ * T + C₄) =
      (C₁ : ℂ)⁻¹ * dx U X T * Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
  rw [dx_apply, dx_apply]
  have heq : (fun y ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U y (C₃ * T + C₄)) =
      fun y ↦ U ((y - C₂) / C₁) T * Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
    ext y; rw [scaledPhaseField_apply, affine_div_eval hC₃]
  rw [heq, deriv_mul_const_field, deriv_comp_affine_div hC₁ hUX]

private lemma unscale_differentiableAt_time {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) {U : ℝ → ℝ → ℂ} {X T : ℝ}
    (ht : DifferentiableAt ℝ
      (fun s ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U (C₁ * X + C₂) s) (C₃ * T + C₄)) :
    DifferentiableAt ℝ (fun S ↦ U X S) T := by
  have hcomp : DifferentiableAt ℝ
      (fun S ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U (C₁ * X + C₂) (C₃ * S + C₄)) T :=
    ht.comp T ((differentiableAt_id.const_mul C₃).add_const C₄)
  have hphase : DifferentiableAt ℝ (fun S : ℝ ↦ -(C₅ * S + C₆)) T :=
    ((differentiableAt_id.const_mul C₅).add_const C₆).neg
  convert hcomp.mul (hasDerivAt_exp_ofReal_mul_I hphase).differentiableAt using 1
  ext S; dsimp only [Pi.mul_apply]
  rw [scaledPhaseField_eval_affine hC₁ hC₃, mul_assoc, ← Complex.exp_add, ← add_mul,
    ← Complex.ofReal_add, add_neg_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

private lemma unscale_space_const_phase {C₁ C₂ : ℝ} (hC₁ : C₁ ≠ 0) (a c : ℂ) (ha : a ≠ 0)
    (hc : c ≠ 0) {g : ℝ → ℂ} {X : ℝ}
    (hg : DifferentiableAt ℝ (fun y ↦ a * g ((y - C₂) / C₁) * c) (C₁ * X + C₂)) :
    DifferentiableAt ℝ g X := by
  have hcomp : DifferentiableAt ℝ (fun Y ↦ a * g ((C₁ * Y + C₂ - C₂) / C₁) * c) X :=
    hg.comp X ((differentiableAt_id.const_mul C₁).add_const C₂)
  simp only [affine_div_eval hC₁] at hcomp
  convert (hcomp.mul_const c⁻¹).const_mul a⁻¹ using 1
  ext Y; rw [mul_assoc, mul_inv_cancel₀ hc, mul_one, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]

private lemma unscale_differentiableAt_space {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) {U : ℝ → ℝ → ℂ} {X T : ℝ}
    (hx : DifferentiableAt ℝ
      (fun y ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U y (C₃ * T + C₄)) (C₁ * X + C₂)) :
    DifferentiableAt ℝ (fun Y ↦ U Y T) X := by
  have heq : (fun y ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U y (C₃ * T + C₄)) =
      fun y ↦ (1 : ℂ) * U ((y - C₂) / C₁) T *
        Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
    ext y; rw [scaledPhaseField_apply, affine_div_eval hC₃, one_mul]
  rw [heq] at hx; exact unscale_space_const_phase hC₁ 1 _ one_ne_zero (Complex.exp_ne_zero _) hx

private lemma dx_scaledPhaseField_eq {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) (U : ℝ → ℝ → ℂ) (y T : ℝ) :
    dx (scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U) y (C₃ * T + C₄) =
      (C₁ : ℂ)⁻¹ * dx U ((y - C₂) / C₁) T *
        Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
  by_cases hUy : DifferentiableAt ℝ (fun Y ↦ U Y T) ((y - C₂) / C₁)
  · have hy : y = C₁ * ((y - C₂) / C₁) + C₂ := (affine_mul_div_add (b := C₂) (x := y) hC₁).symm
    rw [hy, dx_scaledPhaseField hC₁ hC₃ C₅ C₆ hUy, affine_div_eval hC₁]
  · have hnot : ¬ DifferentiableAt ℝ
        (fun z ↦ scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U z (C₃ * T + C₄)) y := by
      intro hd; rw [← affine_mul_div_add (b := C₂) (x := y) hC₁] at hd
      exact hUy (unscale_differentiableAt_space hC₁ hC₃ C₅ C₆ hd)
    rw [dx_apply, dx_apply, deriv_zero_of_not_differentiableAt hnot,
      deriv_zero_of_not_differentiableAt hUy, mul_zero, zero_mul]

/-- Differentiability of `dx (scaledPhaseField ...)` in space at `(C₁ * X + C₂, C₃ * T + C₄)`. -/
theorem differentiableAt_dx_scaledPhaseField_space {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) {U : ℝ → ℝ → ℂ} {X T : ℝ}
    (hUXX : DifferentiableAt ℝ (fun Y ↦ dx U Y T) X) :
    DifferentiableAt ℝ
      (fun y ↦ dx (scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U) y (C₃ * T + C₄)) (C₁ * X + C₂) := by
  have heq : (fun y ↦ dx (scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U) y (C₃ * T + C₄)) =
      fun y ↦ (C₁ : ℂ)⁻¹ * dx U ((y - C₂) / C₁) T *
        Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
    ext y; exact dx_scaledPhaseField_eq hC₁ hC₃ C₅ C₆ U y T
  rw [heq]; exact ((differentiableAt_comp_affine_div (b := C₂) hC₁ hUXX).const_mul _).mul_const _

/-- Second spatial derivative of `scaledPhaseField` at `(C₁ * X + C₂, C₃ * T + C₄)`. -/
theorem dxx_scaledPhaseField {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ : ℝ) {U : ℝ → ℝ → ℂ} {X T : ℝ}
    (hUXX : DifferentiableAt ℝ (fun Y ↦ dx U Y T) X) :
    dxx (scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U) (C₁ * X + C₂) (C₃ * T + C₄) =
      ((C₁ : ℂ)⁻¹) ^ 2 * dxx U X T * Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
  rw [dxx_apply, dxx_apply]
  have heq : (fun y ↦ dx (scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U) y (C₃ * T + C₄)) =
      fun y ↦ (C₁ : ℂ)⁻¹ * dx U ((y - C₂) / C₁) T *
        Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
    ext y; exact dx_scaledPhaseField_eq hC₁ hC₃ C₅ C₆ U y T
  rw [heq, deriv_mul_const_field, deriv_const_mul_field, deriv_comp_affine_div hC₁ hUXX]; ring

/-- Exact residual transformation law under scaling, shifts, and phase rotations. -/
theorem delayNlsResidual_scaledPhaseField {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ k τ : ℝ) (F : ℝ → ℝ → ℝ) {U : ℝ → ℝ → ℂ} {X T : ℝ}
    (hUT : DifferentiableAt ℝ (fun S ↦ U X S) T)
    (hUXX : DifferentiableAt ℝ (fun Y ↦ dx U Y T) X) :
    delayNlsResidual k τ F (scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U)
        (C₁ * X + C₂) (C₃ * T + C₄) =
      (C₃ : ℂ)⁻¹ * Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) *
        delayNlsResidual (k * C₃ * C₁⁻¹ ^ 2) (τ / C₃) (fun z₁ z₂ ↦ C₃ * F z₁ z₂ - C₅) U X T := by
  have hdelay : C₃ * T + C₄ - τ = C₃ * (T - τ / C₃) + C₄ := by field_simp [hC₃]; ring
  rw [delayNlsResidual_apply, delayNlsResidual_apply,
    dt_scaledPhaseField hC₁ hC₃ C₅ C₆ hUT, dxx_scaledPhaseField hC₁ hC₃ C₅ C₆ hUXX,
    norm_scaledPhaseField_eval_affine hC₁ hC₃, hdelay,
    norm_scaledPhaseField_eval_affine hC₁ hC₃, scaledPhaseField_eval_affine hC₁ hC₃]
  have hC₃c : (C₃ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC₃
  have hi2 : Complex.I * (Complex.I * (C₅ : ℂ)) = -(C₅ : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  push_cast; field_simp [hC₃c]; linear_combination U X T * hi2

/-- Global solution equivalence under the six-parameter scaling, shift, and phase transformation. -/
theorem isDelayNlsSol_scaledPhaseField_iff {C₁ C₂ C₃ C₄ : ℝ} (hC₁ : C₁ ≠ 0) (hC₃ : C₃ ≠ 0)
    (C₅ C₆ k τ : ℝ) (F : ℝ → ℝ → ℝ) (U : ℝ → ℝ → ℂ) :
    IsDelayNlsSol k τ F (scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U) ↔
      IsDelayNlsSol (k * C₃ * C₁⁻¹ ^ 2) (τ / C₃) (fun z₁ z₂ ↦ C₃ * F z₁ z₂ - C₅) U := by
  rw [isDelayNlsSol_def, isDelayNlsSolOn_def, isDelayNlsSol_def, isDelayNlsSolOn_def]
  refine ⟨fun h X T _ ↦ ?_, fun h x t _ ↦ ?_⟩
  · obtain ⟨ht, hx, hxx, hres⟩ := h (C₁ * X + C₂) (C₃ * T + C₄) trivial
    have hUT := unscale_differentiableAt_time hC₁ hC₃ C₅ C₆ ht
    have hUX := unscale_differentiableAt_space hC₁ hC₃ C₅ C₆ hx
    have hUXX : DifferentiableAt ℝ (fun Y ↦ dx U Y T) X := by
      have heq : (fun y ↦ dx (scaledPhaseField C₁ C₂ C₃ C₄ C₅ C₆ U) y (C₃ * T + C₄)) =
          fun y ↦ (C₁ : ℂ)⁻¹ * dx U ((y - C₂) / C₁) T *
            Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) := by
        ext y; exact dx_scaledPhaseField_eq hC₁ hC₃ C₅ C₆ U y T
      rw [heq] at hxx; exact unscale_space_const_phase hC₁ _ _
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr hC₁)) (Complex.exp_ne_zero _) hxx
    rw [delayNlsResidual_scaledPhaseField hC₁ hC₃ C₅ C₆ k τ F hUT hUXX] at hres
    have hpref : (C₃ : ℂ)⁻¹ * Complex.exp (((C₅ * T + C₆ : ℝ) : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hC₃)) (Complex.exp_ne_zero _)
    exact ⟨hUT, hUX, hUXX, (mul_eq_zero.mp hres).resolve_left hpref⟩
  · obtain ⟨hUT, hUX, hUXX, hres⟩ := h ((x - C₂) / C₁) ((t - C₄) / C₃) trivial
    rw [← affine_mul_div_add (b := C₂) (x := x) hC₁, ← affine_mul_div_add (b := C₄) (x := t) hC₃]
    refine ⟨differentiableAt_scaledPhaseField_time hC₁ hC₃ C₅ C₆ hUT,
      differentiableAt_scaledPhaseField_space hC₁ hC₃ C₅ C₆ hUX,
      differentiableAt_dx_scaledPhaseField_space hC₁ hC₃ C₅ C₆ hUXX, ?_⟩
    rw [delayNlsResidual_scaledPhaseField hC₁ hC₃ C₅ C₆ k τ F hUT hUXX, hres, mul_zero]

/-! ### Section 2.2 ($2^\circ$): Polar amplitude-phase derivatives and reduction -/

/-- Modulus of `polarAnsatz r φ x t`. -/
theorem norm_polarAnsatz (r φ : ℝ → ℝ → ℝ) (x t : ℝ) : ‖polarAnsatz r φ x t‖ = |r x t| := by
  rw [polarAnsatz_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Squared modulus of `polarAnsatz r φ x t`, valid for signed `r`. -/
theorem norm_sq_polarAnsatz (r φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    ‖polarAnsatz r φ x t‖ ^ 2 = (r x t) ^ 2 := by
  rw [norm_polarAnsatz, sq_abs]

/-- Modulus of `polarAnsatz r φ` when `0 ≤ r x t`. -/
theorem norm_polarAnsatz_of_nonneg {r : ℝ → ℝ → ℝ} {x t : ℝ} (hr : 0 ≤ r x t) (φ : ℝ → ℝ → ℝ) :
    ‖polarAnsatz r φ x t‖ = r x t := by rw [norm_polarAnsatz, abs_of_nonneg hr]

/-- Time differentiability of `polarAnsatz r φ`. -/
theorem differentiableAt_polarAnsatz_time {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrt : DifferentiableAt ℝ (fun s ↦ r x s) t) (hφt : DifferentiableAt ℝ (fun s ↦ φ x s) t) :
    DifferentiableAt ℝ (fun s ↦ polarAnsatz r φ x s) t :=
  (hasDerivAt_polar_1d hrt hφt).differentiableAt

/-- Spatial differentiability of `polarAnsatz r φ`. -/
theorem differentiableAt_polarAnsatz_space {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrx : DifferentiableAt ℝ (fun y ↦ r y t) x) (hφx : DifferentiableAt ℝ (fun y ↦ φ y t) x) :
    DifferentiableAt ℝ (fun y ↦ polarAnsatz r φ y t) x :=
  (hasDerivAt_polar_1d hrx hφx).differentiableAt

/-- First partial time derivative `(r e^{i φ})_t = (r_t + i r φ_t) e^{i φ}`. -/
theorem dt_polarAnsatz {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrt : DifferentiableAt ℝ (fun s ↦ r x s) t) (hφt : DifferentiableAt ℝ (fun s ↦ φ x s) t) :
    dt (polarAnsatz r φ) x t =
      ((rdt r x t : ℂ) + Complex.I * (r x t : ℂ) * (rdt φ x t : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I) := by
  rw [dt_apply, rdt_apply, rdt_apply]; exact (hasDerivAt_polar_1d hrt hφt).deriv

/-- First partial spatial derivative `(r e^{i φ})_x = (r_x + i r φ_x) e^{i φ}`. -/
theorem dx_polarAnsatz {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrx : DifferentiableAt ℝ (fun y ↦ r y t) x) (hφx : DifferentiableAt ℝ (fun y ↦ φ y t) x) :
    dx (polarAnsatz r φ) x t =
      ((rdx r x t : ℂ) + Complex.I * (r x t : ℂ) * (rdx φ x t : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I) := by
  rw [dx_apply, rdx_apply, rdx_apply]; exact (hasDerivAt_polar_1d hrx hφx).deriv

private lemma hasDerivAt_dx_polar_1d {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrx0 : DifferentiableAt ℝ (fun y ↦ r y t) x) (hφx0 : DifferentiableAt ℝ (fun y ↦ φ y t) x)
    (hrxx : DifferentiableAt ℝ (fun y ↦ rdx r y t) x)
    (hφxx : DifferentiableAt ℝ (fun y ↦ rdx φ y t) x) :
    HasDerivAt
      (fun y : ℝ ↦ ((rdx r y t : ℂ) + Complex.I * (r y t : ℂ) * (rdx φ y t : ℂ)) *
        Complex.exp ((φ y t : ℂ) * Complex.I))
      ((((rdxx r x t - r x t * (rdx φ x t) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * rdx r x t * rdx φ x t + r x t * rdxx φ x t : ℝ) : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (rdx r y t : ℂ)) (rdxx r x t : ℂ) x := by
    rw [rdxx_apply]; exact hasDerivAt_ofReal_apply hrxx
  have h2 : HasDerivAt (fun y : ℝ ↦ (r y t : ℂ) * (rdx φ y t : ℂ))
      ((rdx r x t : ℂ) * (rdx φ x t : ℂ) + (r x t : ℂ) * (rdxx φ x t : ℂ)) x := by
    rw [rdx_apply, rdxx_apply]
    exact (hasDerivAt_ofReal_apply hrx0).mul (hasDerivAt_ofReal_apply hφxx)
  have hpref : HasDerivAt
      (fun y : ℝ ↦ (rdx r y t : ℂ) + Complex.I * (r y t : ℂ) * (rdx φ y t : ℂ))
      ((rdxx r x t : ℂ) +
        Complex.I * ((rdx r x t : ℂ) * (rdx φ x t : ℂ) + (r x t : ℂ) * (rdxx φ x t : ℂ))) x := by
    convert h1.add (h2.const_mul Complex.I) using 1; ext y; dsimp; ring
  have hprod := hpref.mul (hasDerivAt_exp_ofReal_mul_I hφx0)
  simp only [← rdx_apply] at hprod; convert hprod using 1
  have hi2 : Complex.I ^ 2 * ((r x t : ℂ) * (rdx φ x t : ℂ) ^ 2) =
      -((r x t : ℂ) * (rdx φ x t : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  push_cast; linear_combination -(Complex.exp ((φ x t : ℂ) * Complex.I)) * hi2

private lemma dx_polarAnsatz_eventuallyEq {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y)
    (hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y) :
    (fun y ↦ dx (polarAnsatz r φ) y t) =ᶠ[𝓝 x]
      fun y ↦ ((rdx r y t : ℂ) + Complex.I * (r y t : ℂ) * (rdx φ y t : ℂ)) *
        Complex.exp ((φ y t : ℂ) * Complex.I) := by
  filter_upwards [hrx, hφx] with y hry hφy; exact dx_polarAnsatz hry hφy

/-- Spatial differentiability of `dx (polarAnsatz r φ)` near `x`. -/
theorem differentiableAt_dx_polarAnsatz_space {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y)
    (hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hrxx : DifferentiableAt ℝ (fun y ↦ rdx r y t) x)
    (hφxx : DifferentiableAt ℝ (fun y ↦ rdx φ y t) x) :
    DifferentiableAt ℝ (fun y ↦ dx (polarAnsatz r φ) y t) x :=
  (hasDerivAt_dx_polar_1d hrx.self_of_nhds hφx.self_of_nhds
    hrxx hφxx).differentiableAt.congr_of_eventuallyEq (dx_polarAnsatz_eventuallyEq hrx hφx)

/-- Second partial spatial derivative
`(r e^{i φ})_{xx} = [r_{xx} - r φ_x^2 + i (2 r_x φ_x + r φ_{xx})] e^{i φ}`. -/
theorem dxx_polarAnsatz {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y)
    (hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hrxx : DifferentiableAt ℝ (fun y ↦ rdx r y t) x)
    (hφxx : DifferentiableAt ℝ (fun y ↦ rdx φ y t) x) :
    dxx (polarAnsatz r φ) x t =
      (((rdxx r x t - r x t * (rdx φ x t) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((2 * rdx r x t * rdx φ x t + r x t * rdxx φ x t : ℝ) : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I) := by
  rw [dxx_apply, (dx_polarAnsatz_eventuallyEq hrx hφx).deriv_eq]
  exact (hasDerivAt_dx_polar_1d hrx.self_of_nhds hφx.self_of_nhds hrxx hφxx).deriv

/-- Algebraic polar decomposition of `i u_t + k u_{xx} + F(r, r̄) u` for constant delay `τ`. -/
theorem polar_lhs_identity (k τ : ℝ) (F : ℝ → ℝ → ℝ) {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrt : DifferentiableAt ℝ (fun s ↦ r x s) t) (hφt : DifferentiableAt ℝ (fun s ↦ φ x s) t)
    (hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y)
    (hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hrxx : DifferentiableAt ℝ (fun y ↦ rdx r y t) x)
    (hφxx : DifferentiableAt ℝ (fun y ↦ rdx φ y t) x) :
    Complex.I * dt (polarAnsatz r φ) x t + (k : ℂ) * dxx (polarAnsatz r φ) x t +
        (F (r x t) (r x (t - τ)) : ℂ) * polarAnsatz r φ x t =
      ((polarRealSystemRes1 k τ F r φ x t : ℂ) +
          Complex.I * (polarRealSystemRes2 k r φ x t : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I) := by
  rw [dt_polarAnsatz hrt hφt, dxx_polarAnsatz hrx hφx hrxx hφxx, polarAnsatz_apply,
    polarRealSystemRes1_apply, polarRealSystemRes2_apply]
  have hi2 : Complex.I * (Complex.I * ((r x t : ℂ) * (rdt φ x t : ℂ))) =
      -((r x t : ℂ) * (rdt φ x t : ℂ)) := by rw [← mul_assoc, Complex.I_mul_I]; ring
  push_cast; linear_combination Complex.exp ((φ x t : ℂ) * Complex.I) * hi2

/-- Algebraic polar decomposition of `i u_t + k u_{xx} + F(r, r̄) u` for variable delay `τ(x, t)`.
-/
theorem polar_var_lhs_identity (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrt : DifferentiableAt ℝ (fun s ↦ r x s) t) (hφt : DifferentiableAt ℝ (fun s ↦ φ x s) t)
    (hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y)
    (hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hrxx : DifferentiableAt ℝ (fun y ↦ rdx r y t) x)
    (hφxx : DifferentiableAt ℝ (fun y ↦ rdx φ y t) x) :
    Complex.I * dt (polarAnsatz r φ) x t + (k : ℂ) * dxx (polarAnsatz r φ) x t +
        (F (r x t) (r x (t - τ x t)) : ℂ) * polarAnsatz r φ x t =
      ((polarRealVarSystemRes1 k τ F r φ x t : ℂ) +
          Complex.I * (polarRealSystemRes2 k r φ x t : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I) := by
  simpa [polarRealSystemRes1_apply, polarRealVarSystemRes1_apply] using
    polar_lhs_identity k (τ x t) F hrt hφt hrx hφx hrxx hφxx

/-- Pointwise residual identity between `delayNlsResidual` and the polar system for `r ≥ 0`. -/
theorem delayNlsResidual_polarAnsatz_of_nonneg (k τ : ℝ) (F : ℝ → ℝ → ℝ)
    {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrt : DifferentiableAt ℝ (fun s ↦ r x s) t) (hφt : DifferentiableAt ℝ (fun s ↦ φ x s) t)
    (hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y)
    (hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hrxx : DifferentiableAt ℝ (fun y ↦ rdx r y t) x)
    (hφxx : DifferentiableAt ℝ (fun y ↦ rdx φ y t) x)
    (hr0 : 0 ≤ r x t) (hrτ : 0 ≤ r x (t - τ)) :
    delayNlsResidual k τ F (polarAnsatz r φ) x t =
      ((polarRealSystemRes1 k τ F r φ x t : ℂ) +
          Complex.I * (polarRealSystemRes2 k r φ x t : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I) := by
  rw [delayNlsResidual_apply, norm_polarAnsatz_of_nonneg hr0, norm_polarAnsatz_of_nonneg hrτ]
  exact polar_lhs_identity k τ F hrt hφt hrx hφx hrxx hφxx

/-- Pointwise residual identity between `delayNlsVarResidual` and the variable-delay polar system
for `r ≥ 0`. -/
theorem delayNlsVarResidual_polarAnsatz_of_nonneg (k : ℝ) (τ : ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    {r φ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hrt : DifferentiableAt ℝ (fun s ↦ r x s) t) (hφt : DifferentiableAt ℝ (fun s ↦ φ x s) t)
    (hrx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y)
    (hφx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y)
    (hrxx : DifferentiableAt ℝ (fun y ↦ rdx r y t) x)
    (hφxx : DifferentiableAt ℝ (fun y ↦ rdx φ y t) x)
    (hr0 : 0 ≤ r x t) (hrτ : 0 ≤ r x (t - τ x t)) :
    delayNlsVarResidual k τ F (polarAnsatz r φ) x t =
      ((polarRealVarSystemRes1 k τ F r φ x t : ℂ) +
          Complex.I * (polarRealSystemRes2 k r φ x t : ℂ)) *
        Complex.exp ((φ x t : ℂ) * Complex.I) := by
  rw [delayNlsVarResidual_apply, norm_polarAnsatz_of_nonneg hr0, norm_polarAnsatz_of_nonneg hrτ]
  exact polar_var_lhs_identity k τ F hrt hφt hrx hφx hrxx hφxx

private def IsPolarSmoothOn (D : Set (ℝ × ℝ)) (r φ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ D →
    DifferentiableAt ℝ (fun s ↦ r x s) t ∧ DifferentiableAt ℝ (fun s ↦ φ x s) t ∧
    DifferentiableAt ℝ (fun y ↦ r y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx r y t) x ∧
    DifferentiableAt ℝ (fun y ↦ φ y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx φ y t) x

private lemma isPolarSmoothOn_nhds {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {r φ : ℝ → ℝ → ℝ} (hsmooth : IsPolarSmoothOn D r φ) {x t : ℝ} (hxt : (x, t) ∈ D) :
    (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y) ∧
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y) := by
  have hmem : ∀ᶠ y in 𝓝 x, (y, t) ∈ D :=
    (hD.preimage (Continuous.prodMk_left t)).mem_nhds hxt
  exact ⟨hmem.mono fun y hyt ↦ (hsmooth y t hyt).2.2.1,
    hmem.mono fun y hyt ↦ (hsmooth y t hyt).2.2.2.2.1⟩

private lemma polarAnsatz_solOn_core {D : Set (ℝ × ℝ)} (hD : IsOpen D) {r φ : ℝ → ℝ → ℝ}
    {res1 res2 : ℝ → ℝ → ℝ} {res : (ℝ → ℝ → ℂ) → ℝ → ℝ → ℂ}
    (hpol : ∀ x t : ℝ, (x, t) ∈ D →
      DifferentiableAt ℝ (fun s ↦ r x s) t ∧ DifferentiableAt ℝ (fun s ↦ φ x s) t ∧
      DifferentiableAt ℝ (fun y ↦ r y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx r y t) x ∧
      DifferentiableAt ℝ (fun y ↦ φ y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx φ y t) x ∧
      res1 x t = 0 ∧ res2 x t = 0)
    (hbridge : ∀ x t : ℝ, (x, t) ∈ D →
      DifferentiableAt ℝ (fun s ↦ r x s) t → DifferentiableAt ℝ (fun s ↦ φ x s) t →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y) →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y) →
      DifferentiableAt ℝ (fun y ↦ rdx r y t) x → DifferentiableAt ℝ (fun y ↦ rdx φ y t) x →
      res (polarAnsatz r φ) x t =
        ((res1 x t : ℂ) + Complex.I * (res2 x t : ℂ)) * Complex.exp ((φ x t : ℂ) * Complex.I)) :
    ∀ x t : ℝ, (x, t) ∈ D →
      DifferentiableAt ℝ (fun s ↦ polarAnsatz r φ x s) t ∧
      DifferentiableAt ℝ (fun y ↦ polarAnsatz r φ y t) x ∧
      DifferentiableAt ℝ (fun y ↦ dx (polarAnsatz r φ) y t) x ∧
      res (polarAnsatz r φ) x t = 0 := by
  have hsmooth : IsPolarSmoothOn D r φ := fun x t hxt ↦ by
    obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := hpol x t hxt; exact ⟨h1, h2, h3, h4, h5, h6⟩
  intro x t hxt
  obtain ⟨hrt, hφt, hrx0, hrxx, hφx0, hφxx, hres1, hres2⟩ := hpol x t hxt
  obtain ⟨hrx, hφx⟩ := isPolarSmoothOn_nhds hD hsmooth hxt
  refine ⟨differentiableAt_polarAnsatz_time hrt hφt, differentiableAt_polarAnsatz_space hrx0 hφx0,
    differentiableAt_dx_polarAnsatz_space hrx hφx hrxx hφxx, ?_⟩
  rw [hbridge x t hxt hrt hφt hrx hφx hrxx hφxx, hres1, hres2]; simp

private lemma polarSystemSolOn_of_solOn_core {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {r φ : ℝ → ℝ → ℝ} {res1 res2 : ℝ → ℝ → ℝ} {res : (ℝ → ℝ → ℂ) → ℝ → ℝ → ℂ}
    (hdiff : IsPolarSmoothOn D r φ)
    (hsol : ∀ x t : ℝ, (x, t) ∈ D →
      DifferentiableAt ℝ (fun s ↦ polarAnsatz r φ x s) t ∧
      DifferentiableAt ℝ (fun y ↦ polarAnsatz r φ y t) x ∧
      DifferentiableAt ℝ (fun y ↦ dx (polarAnsatz r φ) y t) x ∧
      res (polarAnsatz r φ) x t = 0)
    (hbridge : ∀ x t : ℝ, (x, t) ∈ D →
      DifferentiableAt ℝ (fun s ↦ r x s) t → DifferentiableAt ℝ (fun s ↦ φ x s) t →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ r z t) y) →
      (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ φ z t) y) →
      DifferentiableAt ℝ (fun y ↦ rdx r y t) x → DifferentiableAt ℝ (fun y ↦ rdx φ y t) x →
      res (polarAnsatz r φ) x t =
        ((res1 x t : ℂ) + Complex.I * (res2 x t : ℂ)) * Complex.exp ((φ x t : ℂ) * Complex.I)) :
    ∀ x t : ℝ, (x, t) ∈ D →
      DifferentiableAt ℝ (fun s ↦ r x s) t ∧ DifferentiableAt ℝ (fun s ↦ φ x s) t ∧
      DifferentiableAt ℝ (fun y ↦ r y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx r y t) x ∧
      DifferentiableAt ℝ (fun y ↦ φ y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx φ y t) x ∧
      res1 x t = 0 ∧ res2 x t = 0 := by
  intro x t hxt
  obtain ⟨hrt, hφt, hrx0, hrxx, hφx0, hφxx⟩ := hdiff x t hxt
  obtain ⟨hrx, hφx⟩ := isPolarSmoothOn_nhds hD hdiff hxt
  have hres := (hsol x t hxt).2.2.2
  rw [hbridge x t hxt hrt hφt hrx hφx hrxx hφxx] at hres
  obtain ⟨hres1, hres2⟩ := polarSystemRes_eq_zero_of_mul_exp_eq_zero hres
  exact ⟨hrt, hφt, hrx0, hrxx, hφx0, hφxx, hres1, hres2⟩

/-- Forward polar reduction on an open domain `D` for constant delay `τ` when `r ≥ 0`. -/
theorem isDelayNlsSolOn_polarAnsatz_of_isPolarSystemSolOn {k τ : ℝ} {F : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {r φ : ℝ → ℝ → ℝ}
    (hpol : IsPolarSystemSolOn k τ F D r φ)
    (hnonneg : ∀ x t : ℝ, (x, t) ∈ D → 0 ≤ r x t ∧ 0 ≤ r x (t - τ)) :
    IsDelayNlsSolOn k τ F D (polarAnsatz r φ) := by
  rw [isPolarSystemSolOn_def] at hpol; rw [isDelayNlsSolOn_def]
  exact polarAnsatz_solOn_core hD hpol fun x t hxt hrt hφt hrx hφx hrxx hφxx ↦
    delayNlsResidual_polarAnsatz_of_nonneg k τ F hrt hφt hrx hφx hrxx hφxx
      (hnonneg x t hxt).1 (hnonneg x t hxt).2

/-- Equivalence on an open domain `D` between the constant-delay nonlinear Schrödinger equation
for `u = r exp(i φ)` and the coupled real polar system for `(r, φ)` when `r ≥ 0`. -/
theorem isDelayNlsSolOn_polarAnsatz_iff {k τ : ℝ} {F : ℝ → ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {r φ : ℝ → ℝ → ℝ}
    (hdiff : ∀ x t : ℝ, (x, t) ∈ D →
      DifferentiableAt ℝ (fun s ↦ r x s) t ∧ DifferentiableAt ℝ (fun s ↦ φ x s) t ∧
      DifferentiableAt ℝ (fun y ↦ r y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx r y t) x ∧
      DifferentiableAt ℝ (fun y ↦ φ y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx φ y t) x)
    (hnonneg : ∀ x t : ℝ, (x, t) ∈ D → 0 ≤ r x t ∧ 0 ≤ r x (t - τ)) :
    IsDelayNlsSolOn k τ F D (polarAnsatz r φ) ↔ IsPolarSystemSolOn k τ F D r φ := by
  refine ⟨fun hsol ↦ ?_,
    fun hpol ↦ isDelayNlsSolOn_polarAnsatz_of_isPolarSystemSolOn hD hpol hnonneg⟩
  rw [isDelayNlsSolOn_def] at hsol; rw [isPolarSystemSolOn_def]
  exact polarSystemSolOn_of_solOn_core hD hdiff hsol fun x t hxt hrt hφt hrx hφx hrxx hφxx ↦
    delayNlsResidual_polarAnsatz_of_nonneg k τ F hrt hφt hrx hφx hrxx hφxx
      (hnonneg x t hxt).1 (hnonneg x t hxt).2

/-- Global equivalence on `ℝ × ℝ` between the constant-delay nonlinear Schrödinger equation for
`u = r exp(i φ)` and the coupled real polar system for `(r, φ)` when `r ≥ 0`. -/
theorem isDelayNlsSol_polarAnsatz_iff {k τ : ℝ} {F : ℝ → ℝ → ℝ} {r φ : ℝ → ℝ → ℝ}
    (hdiff : ∀ x t : ℝ,
      DifferentiableAt ℝ (fun s ↦ r x s) t ∧ DifferentiableAt ℝ (fun s ↦ φ x s) t ∧
      DifferentiableAt ℝ (fun y ↦ r y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx r y t) x ∧
      DifferentiableAt ℝ (fun y ↦ φ y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx φ y t) x)
    (hnonneg : ∀ x t : ℝ, 0 ≤ r x t) :
    IsDelayNlsSol k τ F (polarAnsatz r φ) ↔ IsPolarSystemSol k τ F r φ := by
  rw [isDelayNlsSol_def, isPolarSystemSol_def]
  exact isDelayNlsSolOn_polarAnsatz_iff isOpen_univ (fun x t _ ↦ hdiff x t)
    (fun x t _ ↦ ⟨hnonneg x t, hnonneg x (t - τ)⟩)

/-- Variable-delay forward polar reduction on an open domain `D` when `r ≥ 0`. -/
theorem isDelayNlsVarSolOn_polarAnsatz_of_isPolarVarSystemSolOn {k : ℝ} {τ : ℝ → ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) {r φ : ℝ → ℝ → ℝ}
    (hpol : IsPolarVarSystemSolOn k τ F D r φ)
    (hnonneg : ∀ x t : ℝ, (x, t) ∈ D → 0 ≤ r x t ∧ 0 ≤ r x (t - τ x t)) :
    IsDelayNlsVarSolOn k τ F D (polarAnsatz r φ) := by
  rw [isPolarVarSystemSolOn_def] at hpol; rw [isDelayNlsVarSolOn_def]
  exact polarAnsatz_solOn_core hD hpol fun x t hxt hrt hφt hrx hφx hrxx hφxx ↦
    delayNlsVarResidual_polarAnsatz_of_nonneg k τ F hrt hφt hrx hφx hrxx hφxx
      (hnonneg x t hxt).1 (hnonneg x t hxt).2

/-- Variable-delay equivalence on an open domain `D` between the nonlinear Schrödinger equation
for `u = r exp(i φ)` and the coupled real polar system for `(r, φ)` when `r ≥ 0`. -/
theorem isDelayNlsVarSolOn_polarAnsatz_iff {k : ℝ} {τ : ℝ → ℝ → ℝ}
    {F : ℝ → ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) {r φ : ℝ → ℝ → ℝ}
    (hdiff : ∀ x t : ℝ, (x, t) ∈ D →
      DifferentiableAt ℝ (fun s ↦ r x s) t ∧ DifferentiableAt ℝ (fun s ↦ φ x s) t ∧
      DifferentiableAt ℝ (fun y ↦ r y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx r y t) x ∧
      DifferentiableAt ℝ (fun y ↦ φ y t) x ∧ DifferentiableAt ℝ (fun y ↦ rdx φ y t) x)
    (hnonneg : ∀ x t : ℝ, (x, t) ∈ D → 0 ≤ r x t ∧ 0 ≤ r x (t - τ x t)) :
    IsDelayNlsVarSolOn k τ F D (polarAnsatz r φ) ↔ IsPolarVarSystemSolOn k τ F D r φ := by
  refine ⟨fun hsol ↦ ?_,
    fun hpol ↦ isDelayNlsVarSolOn_polarAnsatz_of_isPolarVarSystemSolOn hD hpol hnonneg⟩
  rw [isDelayNlsVarSolOn_def] at hsol; rw [isPolarVarSystemSolOn_def]
  exact polarSystemSolOn_of_solOn_core hD hdiff hsol fun x t hxt hrt hφt hrx hφx hrxx hφxx ↦
    delayNlsVarResidual_polarAnsatz_of_nonneg k τ F hrt hφt hrx hφx hrxx hφxx
      (hnonneg x t hxt).1 (hnonneg x t hxt).2

/-- When `F(z₁, z₂) = G(z₁², z₂²)`, any classical solution `(r, φ)` of the constant-delay polar
system on an open domain `D` solves the delay nonlinear Schrödinger equation without sign
restriction on `r`. -/
theorem isDelayNlsSolOn_polarAnsatz_of_sq_potential {k τ : ℝ} {F G : ℝ → ℝ → ℝ}
    (hFG : ∀ z₁ z₂ : ℝ, F z₁ z₂ = G (z₁ ^ 2) (z₂ ^ 2))
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {r φ : ℝ → ℝ → ℝ}
    (hpol : IsPolarSystemSolOn k τ F D r φ) :
    IsDelayNlsSolOn k τ F D (polarAnsatz r φ) := by
  rw [isPolarSystemSolOn_def] at hpol; rw [isDelayNlsSolOn_def]
  refine polarAnsatz_solOn_core hD hpol fun x t _ hrt hφt hrx hφx hrxx hφxx ↦ ?_
  rw [delayNlsResidual_apply, hFG ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ)‖,
    norm_sq_polarAnsatz, norm_sq_polarAnsatz, ← hFG (r x t) (r x (t - τ))]
  exact polar_lhs_identity k τ F hrt hφt hrx hφx hrxx hφxx

/-- Variable-delay version of `isDelayNlsSolOn_polarAnsatz_of_sq_potential` for squared-amplitude
potentials `F(z₁, z₂) = G(z₁², z₂²)` without sign restriction on `r`. -/
theorem isDelayNlsVarSolOn_polarAnsatz_of_sq_potential {k : ℝ} {τ : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → ℝ}
    (hFG : ∀ z₁ z₂ : ℝ, F z₁ z₂ = G (z₁ ^ 2) (z₂ ^ 2))
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {r φ : ℝ → ℝ → ℝ}
    (hpol : IsPolarVarSystemSolOn k τ F D r φ) :
    IsDelayNlsVarSolOn k τ F D (polarAnsatz r φ) := by
  rw [isPolarVarSystemSolOn_def] at hpol; rw [isDelayNlsVarSolOn_def]
  refine polarAnsatz_solOn_core hD hpol fun x t _ hrt hφt hrx hφx hrxx hφxx ↦ ?_
  rw [delayNlsVarResidual_apply, hFG ‖polarAnsatz r φ x t‖ ‖polarAnsatz r φ x (t - τ x t)‖,
    norm_sq_polarAnsatz, norm_sq_polarAnsatz, ← hFG (r x t) (r x (t - τ x t))]
  exact polar_var_lhs_identity k τ F hrt hφt hrx hφx hrxx hφxx

end Papers.arxiv_2411_19349
