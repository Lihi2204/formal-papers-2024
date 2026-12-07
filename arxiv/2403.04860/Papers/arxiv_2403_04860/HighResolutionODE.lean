module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hedy Attouch, Jalal Fadili, and Vyacheslav
   Kungurtsev, "The stochastic Ravine accelerated gradient method with general extrapolation
   coefficients", arXiv:2403.04860 (v2), https://arxiv.org/abs/2403.04860. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2403_04860.AlgorithmEquivalence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability

/-!
# Dynamic Tuning and High-Resolution ODE of the Ravine Method (`arxiv-2403.04860`)

Dynamic parameter tuning, implicit time discretization equivalence, proximal characterization of
the implicit gradient step, discrete second-order Ravine equations, and the `O(h ^ 2)`
high-resolution ODE approximation theorem with Hessian-driven damping (together with the
counterexample for the literal statement typo `γ_k = h γ((k+1)h)`) from Section 3 of Hedy Attouch,
Jalal Fadili, and Vyacheslav Kungurtsev, *"The stochastic Ravine accelerated gradient method with
general extrapolation coefficients"* (`arXiv:2403.04860v2`).

## Main declarations

- `Papers.«arxiv-2403.04860».implicitDiscretization_iff_basic_eq_one`,
  `Papers.«arxiv-2403.04860».basic_eq_one_iff_basic_eq_two`,
  `Papers.«arxiv-2403.04860».implicitDiscretization_iff_basic_eq_two`: algebraic equivalence of
  the implicit time discretization equations for `(IGS)_{\gamma}` with `s = h ^ 2`.
- `Papers.«arxiv-2403.04860».gradient_step_eq_iff_isMinOn`: proximal characterization of the
  implicit gradient step for convex differentiable objectives.
- `Papers.«arxiv-2403.04860».one_sub_mul_div_mul_self`,
  `Papers.«arxiv-2403.04860».remark_ravine_viscosity_coeff`: scale-invariance of `1 - h (α / (kh))`
  and viscosity-coefficient identity.
- `Papers.«arxiv-2403.04860».IsRAGSeq.ravine_second_order_eq`,
  `Papers.«arxiv-2403.04860».IsRAGSeq.ravine_second_order_eq_shift`,
  `Papers.«arxiv-2403.04860».IsRAGSeq.ravine_second_order_div_eq`: discrete second-order Ravine
  equations.
- `Papers.«arxiv-2403.04860».ravineHighResODE`,
  `Papers.«arxiv-2403.04860».ravineDiscreteNormOp`,
  `Papers.«arxiv-2403.04860».IsRAGSeq.ravineDiscreteNormOp_eq_zero`,
  `Papers.«arxiv-2403.04860».ravine_highResolution_ode_isBigO`: Hessian-damped high-resolution ODE
  operator, normalized discrete Ravine operator, and `O(h ^ 2)` approximation theorem.
- `Papers.«arxiv-2403.04860».not_isBigO_ravineDiscreteNormOp_of_literal_gamma`: counterexample
  showing the `O(h ^ 2)` high-resolution limit fails under the literal coefficient `h * γ t`
  (missing `1 - `).

## Source correspondence

From `main.tex` (`arXiv:2403.04860v2`):
- Implicit time discretization and proximal step (`\label{basic-eq-1}`, `\label{basic-eq-2}`,
  `\label{basic-eq-3}`, lines 544–599):
  `Papers.«arxiv-2403.04860».implicitDiscretization_iff_basic_eq_one`,
  `Papers.«arxiv-2403.04860».basic_eq_one_iff_basic_eq_two`,
  `Papers.«arxiv-2403.04860».implicitDiscretization_iff_basic_eq_two`,
  `Papers.«arxiv-2403.04860».gradient_step_eq_iff_isMinOn`,
  `Papers.«arxiv-2403.04860».one_sub_mul_div_mul_self`.
- Discrete second-order Ravine equations (`\label{dyn-Rav-1c}`, `\label{dyn-Rav-1cc}`,
  `\label{dyn-Rav-1cd}`, lines 646–676):
  `Papers.«arxiv-2403.04860».IsRAGSeq.ravine_second_order_eq`,
  `Papers.«arxiv-2403.04860».IsRAGSeq.ravine_second_order_eq_shift`,
  `Papers.«arxiv-2403.04860».IsRAGSeq.ravine_second_order_div_eq`.
- High-resolution ODE (`\label{highresolution}`, `\label{edo101}`,
  `\label{eq:discrete_28_12_2021}`, lines 624–742):
  `Papers.«arxiv-2403.04860».ravineHighResODE`,
  `Papers.«arxiv-2403.04860».ravineDiscreteNormOp`,
  `Papers.«arxiv-2403.04860».ravineDiscreteNormOp_eq_zero_iff`,
  `Papers.«arxiv-2403.04860».IsRAGSeq.ravineDiscreteNormOp_eq_zero`,
  `Papers.«arxiv-2403.04860».ravine_highResolution_ode_isBigO`.
- Viscosity coefficient identity (lines 747–755):
  `Papers.«arxiv-2403.04860».remark_ravine_viscosity_coeff`.

## Formalization notes

- In `main.tex` line 625 (Theorem 2, `arXiv:2403.04860v2`), the theorem statement
  prints `\gamma_k = h \gamma ((k+1)h)`, omitting the leading `1 - ` that appears immediately
  above in line 599 and in the proof on lines 644 and 726 (`\gamma_k = 1 - h \gamma ((k+1)h)`).
  Under the literal coefficient `h \gamma ((k+1)h)`, the normalized discrete Ravine operator
  diverges at order `1 / h` as `h → 0⁺`
  (`Papers.«arxiv-2403.04860».not_isBigO_ravineDiscreteNormOp_of_literal_gamma`), whereas the
  intended coefficient `1 - h \gamma t` yields the `O(h ^ 2)` high-resolution approximation
  (`Papers.«arxiv-2403.04860».ravine_highResolution_ode_isBigO`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_04860

open Filter Asymptotics
open scoped Topology Nat

section HighResolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Dynamic tuning and proximal discretization (Section 3.1) -/

/-- Algebraic equivalence between the implicit time discretization of `(IGS)_{\gamma}` with
`s = h ^ 2` (`h ≠ 0`) and the first-difference equation
`(x_{k+1} - x_k) - (x_k - x_{k-1}) + h γ(k h) (x_k - x_{k-1}) + s ∇f(x_{k+1}) = 0`. -/
theorem implicitDiscretization_iff_basic_eq_one {f : H → ℝ} {γ : ℝ → ℝ} {x : ℕ → H}
    {s h : ℝ} (hs : s = h ^ 2) (hh : h ≠ 0) (k : ℕ) :
    ((1 / h ^ 2) • (x (k + 1) - (2 : ℝ) • x k + x (k - 1)) +
        γ ((k : ℝ) * h) • ((1 / h) • (x k - x (k - 1))) +
        gradient f (x (k + 1)) = 0) ↔
      ((x (k + 1) - x k) - (x k - x (k - 1)) +
          (h * γ ((k : ℝ) * h)) • (x k - x (k - 1)) +
          s • gradient f (x (k + 1)) = 0) := by
  subst hs
  have h1 : h ^ 2 * (1 / h ^ 2) = 1 := by field_simp
  have h2 : h ^ 2 * γ ((k : ℝ) * h) * (1 / h) = h * γ ((k : ℝ) * h) := by field_simp
  have h3 : (1 / h ^ 2) * (h * γ ((k : ℝ) * h)) = γ ((k : ℝ) * h) * (1 / h) := by field_simp
  have h4 : (1 / h ^ 2) * h ^ 2 = 1 := by field_simp
  constructor <;> intro heq
  · have hscaled := congrArg (h ^ 2 • ·) heq
    rw [smul_zero] at hscaled
    rw [← hscaled, smul_add, smul_add, smul_smul, smul_smul, smul_smul, h1, one_smul, h2]
    module
  · have hscaled := congrArg ((1 / h ^ 2) • ·) heq
    rw [smul_zero] at hscaled
    rw [← hscaled, smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, h3, h4, one_smul]
    module

/-- Algebraic equivalence between the difference-form implicit discretization and the extrapolated
proximal-step equation `x_{k+1} + s ∇f(x_{k+1}) = x_k + (1 - h γ(k h)) (x_k - x_{k-1})`. -/
theorem basic_eq_one_iff_basic_eq_two {f : H → ℝ} {γ : ℝ → ℝ} {x : ℕ → H}
    (s h : ℝ) (k : ℕ) :
    ((x (k + 1) - x k) - (x k - x (k - 1)) +
        (h * γ ((k : ℝ) * h)) • (x k - x (k - 1)) +
        s • gradient f (x (k + 1)) = 0) ↔
      (x (k + 1) + s • gradient f (x (k + 1)) =
        x k + (1 - h * γ ((k : ℝ) * h)) • (x k - x (k - 1))) := by
  constructor <;> intro heq
  · rw [← sub_eq_zero, ← heq]
    module
  · rw [← sub_eq_zero] at heq
    rw [← heq]
    module

/-- Direct algebraic equivalence between the implicit time discretization of `(IGS)_{\gamma}` and
the extrapolated gradient equation for `s = h ^ 2` (`h ≠ 0`). -/
theorem implicitDiscretization_iff_basic_eq_two {f : H → ℝ} {γ : ℝ → ℝ} {x : ℕ → H}
    {s h : ℝ} (hs : s = h ^ 2) (hh : h ≠ 0) (k : ℕ) :
    ((1 / h ^ 2) • (x (k + 1) - (2 : ℝ) • x k + x (k - 1)) +
        γ ((k : ℝ) * h) • ((1 / h) • (x k - x (k - 1))) +
        gradient f (x (k + 1)) = 0) ↔
      (x (k + 1) + s • gradient f (x (k + 1)) =
        x k + (1 - h * γ ((k : ℝ) * h)) • (x k - x (k - 1))) :=
  (implicitDiscretization_iff_basic_eq_one hs hh k).trans
    (basic_eq_one_iff_basic_eq_two s h k)

/-- Proximal characterization of the implicit gradient step: for a convex differentiable
function `f : H → ℝ` and `s > 0`, `x + s • ∇f(x) = z` if and only if `x` minimizes
`u ↦ f u + (1 / (2 * s)) * ‖u - z‖ ^ 2` on `H`. -/
theorem gradient_step_eq_iff_isMinOn {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hfd : Differentiable ℝ f) {s : ℝ} (hs : 0 < s) (x z : H) :
    x + s • gradient f x = z ↔
      IsMinOn (fun u ↦ f u + (1 / (2 * s)) * ‖u - z‖ ^ 2) Set.univ x := by
  constructor
  · intro hx u _
    have hgrad_eq : gradient f x = (1 / s) • (z - x) := by
      have : s • gradient f x = z - x := eq_sub_of_add_eq' hx
      rw [← this, smul_smul, one_div_mul_cancel hs.ne', one_smul]
    have hconv : inner ℝ (gradient f x) (u - x) ≤ f u - f x :=
      hf.inner_gradient_sub_le (hfd x) u
    rw [hgrad_eq, real_inner_smul_left] at hconv
    have hnorm : ‖u - z‖ ^ 2 = ‖u - x‖ ^ 2 - 2 * inner ℝ (z - x) (u - x) + ‖x - z‖ ^ 2 := by
      have hsub : u - z = (u - x) - (z - x) := by abel
      rw [hsub, norm_sub_sq_real, norm_sub_rev z x, real_inner_comm (u - x) (z - x)]
    have hpos : 0 ≤ (1 / (2 * s)) * ‖u - x‖ ^ 2 := by positivity
    have hq : (1 / (2 * s)) * ‖u - z‖ ^ 2 =
        (1 / (2 * s)) * ‖x - z‖ ^ 2 + (1 / (2 * s)) * ‖u - x‖ ^ 2 -
          (1 / s) * inner ℝ (z - x) (u - x) := by
      rw [hnorm]
      field_simp [hs.ne']
      ring
    calc
      f x + (1 / (2 * s)) * ‖x - z‖ ^ 2
        ≤ f x + (1 / (2 * s)) * ‖x - z‖ ^ 2 + (1 / (2 * s)) * ‖u - x‖ ^ 2 :=
          le_add_of_nonneg_right hpos
      _ ≤ f u + (1 / (2 * s)) * ‖u - z‖ ^ 2 := by
          rw [hq]
          linarith
  · intro hmin
    have hloc : IsLocalMin (fun u ↦ f u + (1 / (2 * s)) * ‖u - z‖ ^ 2) x :=
      hmin.isLocalMin Filter.univ_mem
    have hquad : HasFDerivAt (fun u ↦ (1 / (2 * s)) * ‖u - z‖ ^ 2)
        (InnerProductSpace.toDual ℝ H ((1 / s) • (x - z))) x := by
      have hsq : HasGradientAt (fun u ↦ ‖u - z‖ ^ 2) ((2 : ℝ) • (x - z)) x :=
        TauCeti.hasGradientAt_norm_sq_sub z x
      have hconst := hsq.hasFDerivAt.const_mul (1 / (2 * s))
      convert hconst using 1
      ext v
      simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
        smul_eq_mul, real_inner_smul_left]
      field_simp [hs.ne']
    have hsum : HasFDerivAt (fun u ↦ f u + (1 / (2 * s)) * ‖u - z‖ ^ 2)
        (InnerProductSpace.toDual ℝ H (gradient f x + (1 / s) • (x - z))) x := by
      have hadd := (hfd x).hasGradientAt.hasFDerivAt.add hquad
      convert hadd using 1
      rw [map_add]
    have hzero : gradient f x + (1 / s) • (x - z) = 0 :=
      (InnerProductSpace.toDual ℝ H).injective <| by
        simpa only [map_zero] using hloc.hasFDerivAt_eq_zero hsum
    have hscaled : s • (gradient f x + (1 / s) • (x - z)) = 0 := by
      rw [hzero, smul_zero]
    rw [smul_add, smul_smul, mul_one_div_cancel hs.ne', one_smul] at hscaled
    exact eq_of_sub_eq_zero (by rw [← hscaled]; abel)

/-- Scale-invariance of the dynamic tuning parameter `1 - h * (α / (k * h))` for `h ≠ 0` and
`k ≠ 0`. -/
theorem one_sub_mul_div_mul_self (α h : ℝ) {k : ℕ} (hh : h ≠ 0) (hk : k ≠ 0) :
    1 - h * (α / ((k : ℝ) * h)) = 1 - α / (k : ℝ) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp

/-- Viscosity coefficient identity `2 * (1 - γ_k) / (h * (1 + γ_k)) = α / (h * (k + 1 - α / 2))`
for `γ_k = 1 - α / (k + 1)` whenever `h ≠ 0` and `1 + γ_k ≠ 0`. -/
theorem remark_ravine_viscosity_coeff (α h : ℝ) (k : ℕ) (hh : h ≠ 0)
    (hγ : 1 + (1 - α / ((k : ℝ) + 1)) ≠ 0) :
    2 * (1 - (1 - α / ((k : ℝ) + 1))) / (h * (1 + (1 - α / ((k : ℝ) + 1)))) =
      α / (h * ((k : ℝ) + 1 - α / 2)) := by
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hden : (k : ℝ) + 1 - α / 2 ≠ 0 := by
    intro h0
    apply hγ
    have hα : α = 2 * ((k : ℝ) + 1) := by linarith
    rw [hα]
    field_simp
    ring
  field_simp
  ring

/-! ### Discrete second-order Ravine equations and high-resolution ODE (Section 3.2) -/

/-- Discrete second-order Ravine equation for a `(RAG)_{\gamma_k}` sequence with constant step
size `s = h ^ 2` (`h ≠ 0`) and `k ≥ 2`. -/
theorem IsRAGSeq.ravine_second_order_eq {f : H → ℝ} {γ : ℕ → ℝ} {y w : ℕ → H}
    {h : ℝ} (hs : IsRAGSeq f (fun _ ↦ h ^ 2) γ y w) (hh : h ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    (1 / h ^ 2) • (y (k + 1) - (2 : ℝ) • y k + y (k - 1)) +
        ((1 - γ k) / h ^ 2) • (y k - y (k - 1)) +
        gradient f (y k) + γ k • (gradient f (y k) - gradient f (y (k - 1))) = 0 := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : 1 ≤ k - 1 := by omega
  have hwk : w k = y k - h ^ 2 • gradient f (y k) := hs.w_eq hk1
  have hwp : w (k - 1) = y (k - 1) - h ^ 2 • gradient f (y (k - 1)) := hs.w_eq hk0
  have hy : y (k + 1) = w k + γ k • (w k - w (k - 1)) := hs.y_succ hk1
  have hcleared :
      (y (k + 1) - (2 : ℝ) • y k + y (k - 1)) + (1 - γ k) • (y k - y (k - 1)) +
          h ^ 2 • gradient f (y k) + (γ k * h ^ 2) • (gradient f (y k) - gradient f (y (k - 1))) =
        0 := by
    rw [hy, hwk, hwp]
    module
  have hscaled := congrArg ((1 / h ^ 2) • ·) hcleared
  rw [smul_zero] at hscaled
  rw [← hscaled]
  have c1 : (1 / h ^ 2) * (1 - γ k) = (1 - γ k) / h ^ 2 := by ring
  have c2 : (1 / h ^ 2) * h ^ 2 = 1 := by field_simp
  have c3 : (1 / h ^ 2) * (γ k * h ^ 2) = γ k := by field_simp
  simp only [smul_add, smul_smul, c1, c2, c3, one_smul]

/-- Equivalent shifted-velocity form of the discrete second-order Ravine equation for
`s = h ^ 2` (`h ≠ 0`) and `k ≥ 2`. -/
theorem IsRAGSeq.ravine_second_order_eq_shift {f : H → ℝ} {γ : ℕ → ℝ} {y w : ℕ → H}
    {h : ℝ} (hs : IsRAGSeq f (fun _ ↦ h ^ 2) γ y w) (hh : h ≠ 0) {k : ℕ} (hk : 2 ≤ k) :
    (γ k / h ^ 2) • (y (k + 1) - (2 : ℝ) • y k + y (k - 1)) +
        ((1 - γ k) / h ^ 2) • (y (k + 1) - y k) +
        gradient f (y k) + γ k • (gradient f (y k) - gradient f (y (k - 1))) = 0 := by
  rw [← hs.ravine_second_order_eq hh hk]
  have c1 : γ k / h ^ 2 = (1 / h ^ 2) * γ k := by ring
  have c2 : (1 - γ k) / h ^ 2 = (1 / h ^ 2) * (1 - γ k) := by ring
  rw [c1, c2, ← smul_smul (1 / h ^ 2) (γ k), ← smul_smul (1 / h ^ 2) (1 - γ k)]
  module

/-- Divided discrete second-order Ravine equation when `h ≠ 0`, `γ k ≠ 0`, and `k ≥ 2`. -/
theorem IsRAGSeq.ravine_second_order_div_eq {f : H → ℝ} {γ : ℕ → ℝ} {y w : ℕ → H}
    {h : ℝ} (hs : IsRAGSeq f (fun _ ↦ h ^ 2) γ y w) (hh : h ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (hγ : γ k ≠ 0) :
    (1 / h ^ 2) • (y (k + 1) - (2 : ℝ) • y k + y (k - 1)) +
        ((1 - γ k) / (h * γ k)) • ((1 / h) • (y (k + 1) - y k)) +
        (1 / γ k) • gradient f (y k) + (gradient f (y k) - gradient f (y (k - 1))) = 0 := by
  have hscaled := congrArg ((1 / γ k) • ·) (hs.ravine_second_order_eq_shift hh hk)
  rw [smul_zero] at hscaled
  rw [← hscaled]
  have c1 : (1 / γ k) * (γ k / h ^ 2) = 1 / h ^ 2 := by field_simp
  have c2 : (1 / γ k) * ((1 - γ k) / h ^ 2) = ((1 - γ k) / (h * γ k)) * (1 / h) := by field_simp
  have c3 : (1 / γ k) * γ k = 1 := by field_simp
  simp only [smul_add, smul_smul, c1, c2, c3, one_smul]

/-- Continuous-time high-resolution ODE operator with Hessian-driven damping:
`Y''(t) + γ(t) (1 + (√s / 2) γ(t)) Y'(t) + √s D(∇f)(Y(t))(Y'(t)) + (1 + (√s / 2) γ(t)) ∇f(Y(t))`. -/
def ravineHighResODE (f : H → ℝ) (γ : ℝ → ℝ) (s : ℝ) (Y : ℝ → H) (t : ℝ) : H :=
  deriv (deriv Y) t + (γ t * (1 + (Real.sqrt s / 2) * γ t)) • deriv Y t +
    Real.sqrt s • fderiv ℝ (gradient f) (Y t) (deriv Y t) +
    (1 + (Real.sqrt s / 2) * γ t) • gradient f (Y t)

theorem ravineHighResODE_def (f : H → ℝ) (γ : ℝ → ℝ) (s : ℝ) (Y : ℝ → H) :
    ravineHighResODE f γ s Y = fun t ↦
      deriv (deriv Y) t + (γ t * (1 + (Real.sqrt s / 2) * γ t)) • deriv Y t +
        Real.sqrt s • fderiv ℝ (gradient f) (Y t) (deriv Y t) +
        (1 + (Real.sqrt s / 2) * γ t) • gradient f (Y t) := by
  rfl

@[simp, grind =]
theorem ravineHighResODE_apply (f : H → ℝ) (γ : ℝ → ℝ) (s : ℝ) (Y : ℝ → H) (t : ℝ) :
    ravineHighResODE f γ s Y t =
      deriv (deriv Y) t + (γ t * (1 + (Real.sqrt s / 2) * γ t)) • deriv Y t +
        Real.sqrt s • fderiv ℝ (gradient f) (Y t) (deriv Y t) +
        (1 + (Real.sqrt s / 2) * γ t) • gradient f (Y t) := by
  rfl

/-- Normalized discrete Ravine operator obtained by scaling the discrete second-order Ravine
difference operator by `2 / (1 + γ_h)` along a curve `Y` with step `h`. -/
def ravineDiscreteNormOp (f : H → ℝ) (Y : ℝ → H) (t h γ_h : ℝ) : H :=
  (2 / (1 + γ_h)) •
    ((γ_h / h ^ 2) • (Y (t + h) - (2 : ℝ) • Y t + Y (t - h)) +
      ((1 - γ_h) / h ^ 2) • (Y (t + h) - Y t) +
      gradient f (Y t) + γ_h • (gradient f (Y t) - gradient f (Y (t - h))))

theorem ravineDiscreteNormOp_def (f : H → ℝ) (Y : ℝ → H) (t h γ_h : ℝ) :
    ravineDiscreteNormOp f Y t h γ_h =
      (2 / (1 + γ_h)) •
        ((γ_h / h ^ 2) • (Y (t + h) - (2 : ℝ) • Y t + Y (t - h)) +
          ((1 - γ_h) / h ^ 2) • (Y (t + h) - Y t) +
          gradient f (Y t) + γ_h • (gradient f (Y t) - gradient f (Y (t - h)))) := by
  rfl

/-- When `1 + γ_h ≠ 0`, vanishing of `ravineDiscreteNormOp` is equivalent to vanishing of the
unnormalized discrete second-order Ravine operator. -/
theorem ravineDiscreteNormOp_eq_zero_iff {f : H → ℝ} {Y : ℝ → H} {t h γ_h : ℝ}
    (hγ : 1 + γ_h ≠ 0) :
    ravineDiscreteNormOp f Y t h γ_h = 0 ↔
      (γ_h / h ^ 2) • (Y (t + h) - (2 : ℝ) • Y t + Y (t - h)) +
        ((1 - γ_h) / h ^ 2) • (Y (t + h) - Y t) +
        gradient f (Y t) + γ_h • (gradient f (Y t) - gradient f (Y (t - h))) = 0 := by
  rw [ravineDiscreteNormOp_def, smul_eq_zero]
  have hc : (2 / (1 + γ_h)) ≠ 0 := div_ne_zero two_ne_zero hγ
  simp [hc]

/-- Along any `(RAG)_{\gamma_k}` sequence sampled as `y_m = Y ((m + 1) * h)` (`h ≠ 0`),
`ravineDiscreteNormOp` vanishes at `t = (k + 1) * h` for all `k ≥ 2` with `1 + γ_k ≠ 0`. -/
theorem IsRAGSeq.ravineDiscreteNormOp_eq_zero {f : H → ℝ} {γ : ℕ → ℝ} {y w : ℕ → H}
    {Y : ℝ → H} {h : ℝ} (hs : IsRAGSeq f (fun _ ↦ h ^ 2) γ y w)
    (hy : ∀ m : ℕ, y m = Y ((m + 1 : ℝ) * h)) (hh : h ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (hγ : 1 + γ k ≠ 0) :
    ravineDiscreteNormOp f Y ((k + 1 : ℝ) * h) h (γ k) = 0 := by
  rw [ravineDiscreteNormOp_eq_zero_iff hγ]
  have hsucc : ((k + 1 : ℝ) * h) + h = ((k + 1 : ℕ) + 1 : ℝ) * h := by
    push_cast
    ring
  have hprev : ((k + 1 : ℝ) * h) - h = ((k - 1 : ℕ) + 1 : ℝ) * h := by
    have hk1 : (k - 1 : ℕ) + 1 = k := Nat.sub_add_cancel (by omega)
    calc
      (k + 1 : ℝ) * h - h = (k : ℝ) * h := by ring
      _ = (((k - 1 : ℕ) + 1 : ℕ) : ℝ) * h := by rw [hk1]
      _ = ((k - 1 : ℕ) + 1 : ℝ) * h := by push_cast; rfl
  rw [hsucc, hprev, ← hy (k + 1), ← hy k, ← hy (k - 1)]
  exact hs.ravine_second_order_eq_shift hh hk

private lemma contDiffAt_taylor_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {n : ℕ} (hg : ContDiffAt ℝ (n + 1 : ℕ) g 0) :
    (fun h : ℝ ↦ g h -
      ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * h ^ k) • iteratedDeriv k g 0) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ (n + 1)) := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hsub : Set.Icc (0 : ℝ) (δ / 2) ⊆ u := fun x hx ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact lt_of_le_of_lt hx.2 (half_lt_self hδ)
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (hgu.mono hsub)
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < δ / 2)] with h hh
  have hmem : h ∈ Set.Icc 0 (δ / 2) := ⟨hh.1.le, hh.2.le⟩
  have hpoly : taylorWithinEval g n (Set.Icc 0 (δ / 2)) 0 h =
      ∑ k ∈ Finset.range (n + 1), ((k ! : ℝ)⁻¹ * h ^ k) • iteratedDeriv k g 0 := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : (k : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans n.le_succ
    rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Icc (by positivity : (0 : ℝ) < δ / 2))
      (hg.of_le hk_le) (Set.left_mem_Icc.mpr (by positivity))]
  have hbound := hC h hmem
  rw [hpoly, sub_zero] at hbound
  have hnorm : ‖h ^ (n + 1)‖ = h ^ (n + 1) := by
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 _)]
  rw [hnorm]
  exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hh.1.le _))

private lemma taylor_second_diff_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → E} {t : ℝ} (hY : ContDiffAt ℝ 4 Y t) :
    (fun h : ℝ ↦
      Y (t + h) - (2 : ℝ) • Y t + Y (t - h) - h ^ 2 • deriv (deriv Y) t) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 4) := by
  have hY4 : ContDiffAt ℝ (3 + 1 : ℕ) Y t := hY.of_le (by norm_num)
  have hplus_cd : ContDiffAt ℝ (3 + 1 : ℕ) (fun h ↦ Y (t + h)) 0 := by
    have ha : ContDiffAt ℝ (3 + 1 : ℕ) (fun h : ℝ ↦ t + h) 0 :=
      (contDiff_const.add contDiff_id).contDiffAt
    have hYt : ContDiffAt ℝ (3 + 1 : ℕ) Y (t + 0) := by simpa only [add_zero] using hY4
    exact hYt.comp 0 ha
  have hminus_cd : ContDiffAt ℝ (3 + 1 : ℕ) (fun h ↦ Y (t - h)) 0 := by
    have hs : ContDiffAt ℝ (3 + 1 : ℕ) (fun h : ℝ ↦ t - h) 0 :=
      (contDiff_const.sub contDiff_id).contDiffAt
    have hYt : ContDiffAt ℝ (3 + 1 : ℕ) Y (t - 0) := by simpa only [sub_zero] using hY4
    exact hYt.comp 0 hs
  have hp := contDiffAt_taylor_isBigO (n := 3) hplus_cd
  have hm := contDiffAt_taylor_isBigO (n := 3) hminus_cd
  have hsum := hp.add hm
  refine hsum.congr' (.of_forall fun h ↦ ?_) EventuallyEq.rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_sub,
    iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial, Nat.cast_one,
    inv_one, pow_zero, pow_one, mul_one, add_zero, sub_zero, one_smul, neg_smul]
  have h2 : iteratedDeriv 2 Y t = deriv (deriv Y) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2]
  push_cast
  module

private lemma taylor_first_diff_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → E} {t : ℝ} (hY : ContDiffAt ℝ 4 Y t) :
    (fun h : ℝ ↦
      Y (t + h) - Y t - h • deriv Y t - (1 / 2 * h ^ 2) • deriv (deriv Y) t) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 3) := by
  have hY3 : ContDiffAt ℝ (2 + 1 : ℕ) Y t := hY.of_le (by norm_num)
  have hplus_cd : ContDiffAt ℝ (2 + 1 : ℕ) (fun h ↦ Y (t + h)) 0 := by
    have ha : ContDiffAt ℝ (2 + 1 : ℕ) (fun h : ℝ ↦ t + h) 0 :=
      (contDiff_const.add contDiff_id).contDiffAt
    have hYt : ContDiffAt ℝ (2 + 1 : ℕ) Y (t + 0) := by simpa only [add_zero] using hY3
    exact hYt.comp 0 ha
  refine (contDiffAt_taylor_isBigO (n := 2) hplus_cd).congr' (.of_forall fun h ↦ ?_)
    EventuallyEq.rfl
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    iteratedDeriv_comp_const_add, iteratedDeriv_zero, iteratedDeriv_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, pow_zero, pow_one, mul_one, add_zero, one_smul]
  have h2 : iteratedDeriv 2 Y t = deriv (deriv Y) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, one_div]
  module

private lemma taylor_grad_back_isBigO {f : H → ℝ} {Y : ℝ → H} {t : ℝ}
    (hf : ContDiff ℝ 3 f) (hY : ContDiffAt ℝ 4 Y t) :
    (fun h : ℝ ↦
      gradient f (Y (t - h)) -
        (gradient f (Y t) - h • fderiv ℝ (gradient f) (Y t) (deriv Y t))) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) := by
  let G : ℝ → H := fun s ↦ gradient f (Y s)
  have hgf : ContDiff ℝ 2 (gradient f) := hf.gradient_right (m := 2) (by norm_num)
  have hY2 : ContDiffAt ℝ 2 Y t := hY.of_le (by norm_num)
  have hG : ContDiffAt ℝ (1 + 1 : ℕ) G t := hgf.contDiffAt.comp t hY2
  have hGm : ContDiffAt ℝ (1 + 1 : ℕ) (fun h ↦ G (t - h)) 0 := by
    have hs : ContDiffAt ℝ (1 + 1 : ℕ) (fun h : ℝ ↦ t - h) 0 :=
      (contDiff_const.sub contDiff_id).contDiffAt
    have hGt : ContDiffAt ℝ (1 + 1 : ℕ) G (t - 0) := by simpa only [sub_zero] using hG
    exact hGt.comp 0 hs
  have hdG : deriv G t = fderiv ℝ (gradient f) (Y t) (deriv Y t) := by
    have h1 : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) (Y t)) (Y t) :=
      (hgf.differentiable (by norm_num) (Y t)).hasFDerivAt
    have h2 : HasDerivAt Y (deriv Y t) t := (hY.differentiableAt (by norm_num)).hasDerivAt
    exact (h1.comp_hasDerivAt t h2).deriv
  refine (contDiffAt_taylor_isBigO (n := 1) hGm).congr' (.of_forall fun h ↦ ?_)
    EventuallyEq.rfl
  have h0 : iteratedDeriv 0 (fun h ↦ G (t - h)) 0 = gradient f (Y t) := by
    simp [G]
  have h1 : iteratedDeriv 1 (fun h ↦ G (t - h)) 0 = - fderiv ℝ (gradient f) (Y t) (deriv Y t) := by
    have hc := congrFun (iteratedDeriv_comp_const_sub 1 G t) 0
    simpa [iteratedDeriv_one, sub_zero, hdG] using hc
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    h0, h1, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
    mul_one, one_smul]
  dsimp only [G]
  module

private lemma ravine_discrete_inner_isBigO {f : H → ℝ} {Y : ℝ → H} {t : ℝ} (c : ℝ)
    (hf : ContDiff ℝ 3 f) (hY : ContDiffAt ℝ 4 Y t) :
    (fun h : ℝ ↦
      (((1 - h * c) / h ^ 2) • (Y (t + h) - (2 : ℝ) • Y t + Y (t - h)) +
          ((1 - (1 - h * c)) / h ^ 2) • (Y (t + h) - Y t) +
          gradient f (Y t) + (1 - h * c) • (gradient f (Y t) - gradient f (Y (t - h)))) -
        ((1 - h * c / 2) • deriv (deriv Y) t + c • deriv Y t + gradient f (Y t) +
          h • fderiv ℝ (gradient f) (Y t) (deriv Y t))) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) := by
  set y2 := deriv (deriv Y) t
  set y1 := deriv Y t
  set g0 := gradient f (Y t)
  set g1 := fderiv ℝ (gradient f) (Y t) (deriv Y t)
  have hinv_h2 : (fun h : ℝ ↦ (1 / h ^ 2)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ (h ^ 2)⁻¹) :=
    (isBigO_refl _ _).congr' (.of_forall fun h ↦ by simp [one_div]) EventuallyEq.rfl
  have hT1 : (fun h : ℝ ↦
      (1 / h ^ 2) • (Y (t + h) - (2 : ℝ) • Y t + Y (t - h)) - y2) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) := by
    refine (hinv_h2.smul (taylor_second_diff_isBigO hY)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hh0 : h ≠ 0 := hh.ne'
      simp only [smul_sub, smul_smul]
      rw [show (1 / h ^ 2) * h ^ 2 = 1 by field_simp, one_smul]
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hh0 : h ≠ 0 := hh.ne'
      simp only [smul_eq_mul]
      field_simp
  have hcoeff : (fun h : ℝ ↦ 1 - h * c) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.isBigO).mono
      nhdsWithin_le_nhds
  have hT1_scaled : (fun h : ℝ ↦
      ((1 - h * c) / h ^ 2) • (Y (t + h) - (2 : ℝ) • Y t + Y (t - h)) - (1 - h * c) • y2) =O[
      𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    refine (hcoeff.smul hT1).congr' (.of_forall fun h ↦ ?_) (.of_forall fun h ↦ by simp)
    simp only [smul_sub, smul_smul, mul_one_div]
  have hT2 : (fun h : ℝ ↦
      ((1 - (1 - h * c)) / h ^ 2) • (Y (t + h) - Y t) - (c • y1 + (h * c / 2) • y2)) =O[
      𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    have hinv_h : (fun h : ℝ ↦ c / h) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h⁻¹) := by
      refine IsBigO.of_bound |c| (.of_forall fun h ↦ ?_)
      simp only [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, le_refl]
    refine (hinv_h.smul (taylor_first_diff_isBigO hY)).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hh0 : h ≠ 0 := hh.ne'
      have h1 : (1 - (1 - h * c)) / h ^ 2 = c / h := by field_simp; ring
      have h2 : (c / h) * h = c := by field_simp
      have h3 : (c / h) * (1 / 2 * h ^ 2) = h * c / 2 := by field_simp
      simp only [smul_sub, smul_smul, h1, h2, h3]
      module
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      have hh0 : h ≠ 0 := hh.ne'
      simp only [smul_eq_mul]
      field_simp
  have hT3 : (fun h : ℝ ↦
      (1 - h * c) • (gradient f (Y t) - gradient f (Y (t - h))) - h • g1) =O[𝓝[>] (0 : ℝ)]
      (fun h : ℝ ↦ h ^ 2) := by
    have hdiff : (fun h : ℝ ↦ (gradient f (Y t) - gradient f (Y (t - h))) - h • g1) =O[
        𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
      refine (taylor_grad_back_isBigO hf hY).neg_left.congr_left fun h ↦ ?_
      dsimp only [g0, g1]
      module
    have hmain := (hcoeff.smul hdiff).congr_right fun h ↦ one_smul ℝ (h ^ 2)
    have hquad : (fun h : ℝ ↦ (- (h ^ 2 * c)) • g1) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
      refine IsBigO.of_bound (|c| * ‖g1‖) (.of_forall fun h ↦ ?_)
      simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, sq_abs]
      rw [mul_assoc, mul_comm (h ^ 2) (|c| * ‖g1‖)]
    refine (hmain.add hquad).congr_left fun h ↦ ?_
    simp only [smul_sub, smul_smul]
    module
  refine ((hT1_scaled.add hT2).add hT3).congr_left fun h ↦ ?_
  dsimp only [g0, g1, y1, y2]
  have hys : (1 - h * c) • y2 + (h * c / 2) • y2 = (1 - h * c / 2) • y2 := by
    rw [← add_smul]
    congr 1
    ring
  calc
    (((1 - h * c) / h ^ 2) • (Y (t + h) - (2 : ℝ) • Y t + Y (t - h)) - (1 - h * c) • y2) +
        (((1 - (1 - h * c)) / h ^ 2) • (Y (t + h) - Y t) - (c • y1 + (h * c / 2) • y2)) +
        ((1 - h * c) • (g0 - gradient f (Y (t - h))) - h • g1)
      = ((1 - h * c) / h ^ 2) • (Y (t + h) - (2 : ℝ) • Y t + Y (t - h)) +
          ((1 - (1 - h * c)) / h ^ 2) • (Y (t + h) - Y t) + g0 +
          (1 - h * c) • (g0 - gradient f (Y (t - h))) -
          (((1 - h * c) • y2 + (h * c / 2) • y2) + c • y1 + g0 + h • g1) := by module
    _ = _ := by rw [hys]

/-- High-resolution ODE approximation: for `f : H → ℝ` of class `C³`, `Y : ℝ → H` of class `C⁴`
at `t`, and any damping profile `γ : ℝ → ℝ`, the normalized discrete Ravine operator with
coefficient `γ_h = 1 - h * γ t` approximates `ravineHighResODE f γ (h ^ 2) Y t` to order
`O(h ^ 2)` as `h → 0⁺`. -/
theorem ravine_highResolution_ode_isBigO {f : H → ℝ} {γ : ℝ → ℝ} {Y : ℝ → H} {t : ℝ}
    (hf : ContDiff ℝ 3 f) (hY : ContDiffAt ℝ 4 Y t) :
    (fun h : ℝ ↦
      ravineDiscreteNormOp f Y t h (1 - h * γ t) -
        ravineHighResODE f γ (h ^ 2) Y t) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  set c := γ t
  set y2 := deriv (deriv Y) t
  set y1 := deriv Y t
  set g0 := gradient f (Y t)
  set g1 := fderiv ℝ (gradient f) (Y t) (deriv Y t)
  have hinner := ravine_discrete_inner_isBigO c hf hY
  have hden_ev : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), 1 / 2 ≤ 1 - h * c / 2 := by
    have hcont : ContinuousAt (fun h : ℝ ↦ 1 - h * c / 2) 0 := by fun_prop
    have hlim : Tendsto (fun h : ℝ ↦ 1 - h * c / 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using hcont.mono_left nhdsWithin_le_nhds
    exact hlim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hα_bdd : (fun h : ℝ ↦ 2 / (1 + (1 - h * c))) =O[𝓝[>] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hden_ev] with h hh
    have hpos : 0 < 1 - h * c / 2 := by linarith
    have heq : 2 / (1 + (1 - h * c)) = 1 / (1 - h * c / 2) := by
      have : 1 + (1 - h * c) = 2 * (1 - h * c / 2) := by ring
      rw [this, div_mul_eq_div_div, div_self two_ne_zero]
    rw [heq, Real.norm_eq_abs, norm_one, mul_one, one_div, abs_inv, abs_of_pos hpos]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hpart1 : (fun h : ℝ ↦
      ravineDiscreteNormOp f Y t h (1 - h * c) -
        (2 / (1 + (1 - h * c))) • ((1 - h * c / 2) • y2 + c • y1 + g0 + h • g1)) =O[
      𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    refine (hα_bdd.smul hinner).congr' (.of_forall fun h ↦ ?_) (.of_forall fun h ↦ by simp)
    dsimp only
    rw [ravineDiscreteNormOp_def, smul_sub]
  have hrem_fac : (fun h : ℝ ↦ h ^ 2 / (1 - h * c / 2)) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hden_ev] with h hh
    have hpos : 0 < 1 - h * c / 2 := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hpos, div_eq_mul_inv, mul_comm]
    gcongr
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hpart2 : (fun h : ℝ ↦
      (2 / (1 + (1 - h * c))) • ((1 - h * c / 2) • y2 + c • y1 + g0 + h • g1) -
        ravineHighResODE f γ (h ^ 2) Y t) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
    have hvec : (fun h : ℝ ↦
        (h ^ 2 / (1 - h * c / 2)) •
          ((c ^ 3 / 4) • y1 + (c / 2) • g1 + (c ^ 2 / 4) • g0)) =O[𝓝[>] (0 : ℝ)]
        (fun h : ℝ ↦ h ^ 2) := by
      have hc_norm :
          (fun _ : ℝ ↦ (c ^ 3 / 4) • y1 + (c / 2) • g1 + (c ^ 2 / 4) • g0) =O[𝓝[>] (0 : ℝ)]
            (fun _ : ℝ ↦ (1 : ℝ)) := isBigO_const_one ℝ _ _
      simpa using hrem_fac.smul hc_norm
    refine hvec.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin, hden_ev] with h (hh : 0 < h) hhden
    have hpos : 0 < 1 - h * c / 2 := by linarith
    have hne : 1 - h * γ t / 2 ≠ 0 := by dsimp only [c] at hpos; linarith
    have h2ne : 2 - h * γ t ≠ 0 := by linarith
    have hα : 2 / (1 + (1 - h * c)) = 1 / (1 - h * c / 2) := by
      have : 1 + (1 - h * c) = 2 * (1 - h * c / 2) := by ring
      rw [this, div_mul_eq_div_div, div_self two_ne_zero]
    rw [ravineHighResODE_apply, Real.sqrt_sq hh.le, hα]
    dsimp only [c, y2, y1, g0, g1]
    simp only [smul_add, smul_smul]
    have e_y2 : (1 / (1 - h * γ t / 2)) * (1 - h * γ t / 2) = 1 := by field_simp
    have e_y1 : (1 / (1 - h * γ t / 2)) * γ t - γ t * (1 + h / 2 * γ t) =
        (h ^ 2 / (1 - h * γ t / 2)) * (γ t ^ 3 / 4) := by field_simp [h2ne]; ring
    have e_g1 : (1 / (1 - h * γ t / 2)) * h - h =
        (h ^ 2 / (1 - h * γ t / 2)) * (γ t / 2) := by field_simp [h2ne]; ring
    have e_g0 : (1 / (1 - h * γ t / 2)) - (1 + h / 2 * γ t) =
        (h ^ 2 / (1 - h * γ t / 2)) * (γ t ^ 2 / 4) := by field_simp [h2ne]; ring
    have hgoal :
        ((1 / (1 - h * γ t / 2)) * (1 - h * γ t / 2)) • deriv (deriv Y) t +
            ((1 / (1 - h * γ t / 2)) * γ t) • deriv Y t +
            (1 / (1 - h * γ t / 2)) • gradient f (Y t) +
            ((1 / (1 - h * γ t / 2)) * h) • fderiv ℝ (gradient f) (Y t) (deriv Y t) -
          (deriv (deriv Y) t + (γ t * (1 + h / 2 * γ t)) • deriv Y t +
            h • fderiv ℝ (gradient f) (Y t) (deriv Y t) +
            (1 + h / 2 * γ t) • gradient f (Y t))
        = (h ^ 2 / (1 - h * γ t / 2) * (γ t ^ 3 / 4)) • deriv Y t +
            (h ^ 2 / (1 - h * γ t / 2) * (γ t / 2)) • fderiv ℝ (gradient f) (Y t) (deriv Y t) +
            (h ^ 2 / (1 - h * γ t / 2) * (γ t ^ 2 / 4)) • gradient f (Y t) := by
      calc
        ((1 / (1 - h * γ t / 2)) * (1 - h * γ t / 2)) • deriv (deriv Y) t +
            ((1 / (1 - h * γ t / 2)) * γ t) • deriv Y t +
            (1 / (1 - h * γ t / 2)) • gradient f (Y t) +
            ((1 / (1 - h * γ t / 2)) * h) • fderiv ℝ (gradient f) (Y t) (deriv Y t) -
            (deriv (deriv Y) t + (γ t * (1 + h / 2 * γ t)) • deriv Y t +
              h • fderiv ℝ (gradient f) (Y t) (deriv Y t) +
              (1 + h / 2 * γ t) • gradient f (Y t))
          = ((1 / (1 - h * γ t / 2)) * (1 - h * γ t / 2) - 1) • deriv (deriv Y) t +
              ((1 / (1 - h * γ t / 2)) * γ t - γ t * (1 + h / 2 * γ t)) • deriv Y t +
              ((1 / (1 - h * γ t / 2)) * h - h) • fderiv ℝ (gradient f) (Y t) (deriv Y t) +
              ((1 / (1 - h * γ t / 2)) - (1 + h / 2 * γ t)) • gradient f (Y t) := by module
        _ = _ := by rw [e_y2, sub_self, zero_smul, zero_add, e_y1, e_g1, e_g0]
    simpa only [one_div] using hgoal.symm
  exact (hpart1.add hpart2).congr_left fun h ↦ by module

/-- Counterexample for the literal coefficient `h * γ 1` (missing `1 - `): on `H = ℝ` with
`f y = (1 / 2) * y ^ 2`, `γ _ = 1`, and `Y = id`, `ravineDiscreteNormOp f Y 1 h (h * γ 1)`
diverges as `2 / h` as `h → 0⁺`, so the difference with `ravineHighResODE` is not `O(h ^ 2)`. -/
theorem not_isBigO_ravineDiscreteNormOp_of_literal_gamma :
    let f : ℝ → ℝ := fun y ↦ (1 / 2 : ℝ) * y ^ 2
    let γ : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    let Y : ℝ → ℝ := id
    ¬ ((fun h : ℝ ↦
        ravineDiscreteNormOp f Y 1 h (h * γ 1) -
          ravineHighResODE f γ (h ^ 2) Y 1) =O[𝓝[>] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2)) := by
  intro f γ Y hbig
  have hgrad : gradient f = id := by
    ext y
    have hd : HasDerivAt f y y := by
      have := (hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ)
      convert this using 1
      ring
    exact hd.hasGradientAt.gradient
  have hfderiv : fderiv ℝ (gradient f) 1 1 = (1 : ℝ) := by
    rw [hgrad, fderiv_id]
    rfl
  have hderiv1 : deriv Y 1 = (1 : ℝ) := by simp [Y]
  have hderiv2 : deriv (deriv Y) 1 = (0 : ℝ) := by
    have : deriv Y = fun _ ↦ (1 : ℝ) := by ext x; simp [Y]
    rw [this, deriv_const']
  obtain ⟨C, hC⟩ := hbig.bound
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h < min 1 (1 / (|C| + 5)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).eventually
      (gt_mem_nhds (by positivity))
  obtain ⟨h, ⟨hhC, hh0⟩, hhsmall⟩ :=
    ((hC.and self_mem_nhdsWithin).and hsmall).exists
  have hh1 : h < 1 := lt_of_lt_of_le hhsmall (min_le_left _ _)
  have hhC_lt : h < 1 / (|C| + 5) := lt_of_lt_of_le hhsmall (min_le_right _ _)
  have hdisc : ravineDiscreteNormOp f Y 1 h (h * γ 1) = (2 / (1 + h)) * (1 / h + h ^ 2) := by
    rw [ravineDiscreteNormOp_def]
    dsimp only [f, γ, Y]
    rw [hgrad]
    simp only [id_eq, smul_eq_mul, mul_one]
    field_simp [hh0.ne']
    ring
  have hode : ravineHighResODE f γ (h ^ 2) Y 1 = 2 + 2 * h := by
    rw [ravineHighResODE_apply, Real.sqrt_sq hh0.le]
    dsimp only [γ, Y] at *
    simp only [id_eq]
    rw [hderiv2, hderiv1, hfderiv, hgrad]
    simp only [id_eq, smul_eq_mul]
    ring
  have hlower : 1 / h - 4 ≤ |ravineDiscreteNormOp f Y 1 h (h * γ 1) -
      ravineHighResODE f γ (h ^ 2) Y 1| := by
    rw [hdisc, hode]
    have hpos1 : 1 < 2 / (1 + h) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hpos2 : 1 / h ≤ 1 / h + h ^ 2 := le_add_of_nonneg_right (sq_nonneg h)
    have hpos3 : (0 : ℝ) < 1 / h := one_div_pos.mpr hh0
    have hbig_disc : 1 / h < (2 / (1 + h)) * (1 / h + h ^ 2) := by
      nlinarith
    have hlt_ode : 2 + 2 * h < 4 := by linarith
    have hsub_pos : 1 / h - 4 ≤ (2 / (1 + h)) * (1 / h + h ^ 2) - (2 + 2 * h) := by linarith
    exact hsub_pos.trans (le_abs_self _)
  have hupper : |ravineDiscreteNormOp f Y 1 h (h * γ 1) -
      ravineHighResODE f γ (h ^ 2) Y 1| ≤ |C| := by
    have hle : ‖ravineDiscreteNormOp f Y 1 h (h * γ 1) -
        ravineHighResODE f γ (h ^ 2) Y 1‖ ≤ C * ‖h ^ 2‖ := hhC
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)] at hle
    have hsq1 : h ^ 2 ≤ 1 := by nlinarith
    have hC_pos : 0 ≤ C := by
      have : 0 ≤ C * h ^ 2 := (abs_nonneg _).trans hle
      exact nonneg_of_mul_nonneg_left this (pow_pos hh0 2)
    calc
      _ ≤ C * h ^ 2 := hle
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hsq1 hC_pos
      _ = |C| := by rw [mul_one, abs_of_nonneg hC_pos]
  have hinv_gt : |C| + 5 < 1 / h := (lt_div_iff₀ hh0).mpr <| by
    have := (lt_div_iff₀ (by positivity : 0 < |C| + 5)).mp hhC_lt
    linarith
  linarith

end HighResolution

end Papers.arxiv_2403_04860
