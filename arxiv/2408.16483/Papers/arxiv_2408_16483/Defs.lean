module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Lassuyt, Emma Vancayseele, Wouter
   Deleersnyder, David Dudal, Sebbe Stouten, Koen Van Den Abeele, "A Novel Interpolation-Based
   Method for Solving the One-Dimensional Wave Equation on a Domain with a Moving Boundary",
   arXiv:2408.16483, https://arxiv.org/abs/2408.16483, DOI:
   https://doi.org/10.1007/s00033-025-02499-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Problem Description and Conformal Coordinate Transformation for the Moving-Boundary Wave Equation

This module formalizes Section 2 of `arXiv:2408.16483`
(*A Novel Interpolation-Based Method for Solving the One-Dimensional Wave Equation on a Domain
with a Moving Boundary* by Michiel Lassuyt, Emma Vancayseele, Wouter Deleersnyder, David Dudal,
Sebbe Stouten, and Koen Van Den Abeele):

1. The one-dimensional wave equation system on a moving domain $0 \le x \le L(t)$,
   $0 \le t \le t_{\max}$ with homogeneous Dirichlet boundary conditions and initial data $(f, g)$.
2. The d'Alembert traveling-wave decomposition $u(x, t) = v(t + x) + w(t - x)$.
3. Moore's conformal coordinate transformation $\tau + s = R(t + x)$, $\tau - s = R(t - x)$ and
the moving-boundary difference equation
   $R(t + L(t)) - R(t - L(t)) = 2$.
4. The conformal transformation identity for the one-dimensional wave operator
   $\partial_x^2 - \partial_t^2 = R'(t - x) R'(t + x) (\partial_s^2 - \partial_\tau^2)$
   for arbitrary $C^2$ fields $U(s, \tau)$ and its null-coordinate equivalence.
5. The complex eigenmode expansion, generalized Fourier
   coefficients $C_n$, the transformed Fourier integrand $\psi_n(y)$, the change-of-variables
   identity relating $C_n$ to $\psi_n$,
   and the initial-boundary compatibility conditions,
   including continuity of the $2$-periodic extension of $\psi_n$ at $y = R(-L(0))$.

## Main declarations

- `Papers.arxiv_2408_16483.IsMovingBoundaryWaveSolution`: the moving-boundary wave system.
- `Papers.arxiv_2408_16483.dAlembertWave`: traveling-wave representation $v(t + x) + w(t - x)$.
- `Papers.arxiv_2408_16483.conformalS`, `Papers.arxiv_2408_16483.conformalTau`: Moore's
  conformal coordinates $(s, \tau)$.
- `Papers.arxiv_2408_16483.SatisfiesRCondition`: the condition $R(t + L(t)) - R(t - L(t)) = 2$.
- `Papers.arxiv_2408_16483.waveOperator_fromNullCoords`,
  `Papers.arxiv_2408_16483.waveOperator_conformal_pullback`,
  `Papers.arxiv_2408_16483.waveOperator_conformal_pullback_dAlembert`,
  `Papers.arxiv_2408_16483.waveOperator_conformal_pullback_nonvacuous`: conformal invariance of
  the wave operator for arbitrary $C^2$ fields under $(x, t) \mapsto (s, \tau)$.
- `Papers.arxiv_2408_16483.eigenmodeXT`, `Papers.arxiv_2408_16483.truncatedEigenmodeWave`,
  `Papers.arxiv_2408_16483.seriesEigenmodeWave`: eigenmode solutions and their boundary
  vanishing properties.
- `Papers.arxiv_2408_16483.fourierCoeffC`, `Papers.arxiv_2408_16483.fourierPsi`,
  `Papers.arxiv_2408_16483.fourierCoeffC_eq_integral_fourierPsi`,
  `Papers.arxiv_2408_16483.InitialBoundaryCompatible`,
  `Papers.arxiv_2408_16483.fourierPsi_boundary_eq_of_compatible`: Fourier coefficients, change
  of variables, and periodic boundary continuity.

## Source correspondence

- `\label{sec:problem_description}` (`main.tex:59-121`)
- `\label{eq:wave-equation_system}` (`main.tex:61-69`)
- `\label{eq:R(t+-x)}` (`main.tex:79-82`)
- `\label{eq:R_condition}` (`main.tex:84-86`)
- `\label{eq:u_with_coef_c_n}` (`main.tex:98-100`)
- `\label{eq:c_n}` (`main.tex:102-104`)
- `\label{eq:fourier_series}` (`main.tex:106-108`)
- `\label{eq:initial_cond_pos_velo}` (`main.tex:110-117`)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16483

open Real Complex MeasureTheory Set

/-! ### 1. Differential Operators and the Moving-Boundary Wave System -/

/-- First partial derivative $\frac{\partial u}{\partial x}(x, t)$ of a space-time field
$u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def partialX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun x' ↦ u x' t) x

lemma partialX_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX u x t = deriv (fun x' ↦ u x' t) x := by
  rfl

/-- First partial derivative $\frac{\partial u}{\partial t}(x, t)$ of a space-time field
$u : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def partialT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t' ↦ u x t') t

lemma partialT_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT u x t = deriv (fun t' ↦ u x t') t := by
  rfl

/-- Second spatial partial derivative $\frac{\partial^2 u}{\partial x^2}(x, t)$. -/
noncomputable def partialXX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun x' ↦ partialX u x' t) x

lemma partialXX_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = deriv (fun x' ↦ partialX u x' t) x := by
  rfl

/-- Second temporal partial derivative $\frac{\partial^2 u}{\partial t^2}(x, t)$. -/
noncomputable def partialTT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun t' ↦ partialT u x t') t

lemma partialTT_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialTT u x t = deriv (fun t' ↦ partialT u x t') t := by
  rfl

/-- The one-dimensional wave operator
$\left(\frac{\partial^2}{\partial x^2} - \frac{\partial^2}{\partial t^2}\right) u(x, t)$
with unit wave speed. -/
noncomputable def waveOperator (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialXX u x t - partialTT u x t

lemma waveOperator_def (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    waveOperator u x t = partialXX u x t - partialTT u x t := by
  rfl

/-- A space-time displacement field $u(x, t)$ solves the one-dimensional moving-boundary wave
system on $0 \le x \le L(t)$, $0 \le t \le t_{\max}$ with
homogeneous Dirichlet boundary conditions at $x = 0$ and $x = L(t)$ and initial displacement $f$
and velocity $g$ on $[0, L(0)]$. -/
def IsMovingBoundaryWaveSolution (u : ℝ → ℝ → ℝ) (L f g : ℝ → ℝ) (tMax : ℝ) : Prop :=
  (∀ t ∈ Icc 0 tMax, ∀ x ∈ Icc 0 (L t), partialXX u x t = partialTT u x t) ∧
  (∀ t ∈ Icc 0 tMax, u 0 t = 0) ∧
  (∀ t ∈ Icc 0 tMax, u (L t) t = 0) ∧
  (∀ x ∈ Icc 0 (L 0), u x 0 = f x) ∧
  (∀ x ∈ Icc 0 (L 0), partialT u x 0 = g x)

lemma isMovingBoundaryWaveSolution_def (u : ℝ → ℝ → ℝ) (L f g : ℝ → ℝ) (tMax : ℝ) :
    IsMovingBoundaryWaveSolution u L f g tMax ↔
      (∀ t ∈ Icc 0 tMax, ∀ x ∈ Icc 0 (L t), partialXX u x t = partialTT u x t) ∧
      (∀ t ∈ Icc 0 tMax, u 0 t = 0) ∧
      (∀ t ∈ Icc 0 tMax, u (L t) t = 0) ∧
      (∀ x ∈ Icc 0 (L 0), u x 0 = f x) ∧
      (∀ x ∈ Icc 0 (L 0), partialT u x 0 = g x) := by
  rfl

@[simp]
lemma isMovingBoundaryWaveSolution_iff (u : ℝ → ℝ → ℝ) (L f g : ℝ → ℝ) (tMax : ℝ) :
    IsMovingBoundaryWaveSolution u L f g tMax ↔
      (∀ t ∈ Icc 0 tMax, ∀ x ∈ Icc 0 (L t), partialXX u x t = partialTT u x t) ∧
      (∀ t ∈ Icc 0 tMax, u 0 t = 0) ∧
      (∀ t ∈ Icc 0 tMax, u (L t) t = 0) ∧
      (∀ x ∈ Icc 0 (L 0), u x 0 = f x) ∧
      (∀ x ∈ Icc 0 (L 0), partialT u x 0 = g x) := by
  rfl

/-! ### 2. D'Alembert Traveling-Wave Solution -/

/-- The general d'Alembert wave superposition $u(x, t) = v(t + x) + w(t - x)$ (`main.tex:78`). -/
noncomputable def dAlembertWave (v w : ℝ → ℝ) (x t : ℝ) : ℝ :=
  v (t + x) + w (t - x)

lemma dAlembertWave_def (v w : ℝ → ℝ) (x t : ℝ) :
    dAlembertWave v w x t = v (t + x) + w (t - x) := by
  rfl

/-- Spatial derivative of $u(x, t) = v(t + x) + w(t - x)$:
$\frac{\partial u}{\partial x}(x, t) = v'(t + x) - w'(t - x)$. -/
theorem partialX_dAlembertWave {v w : ℝ → ℝ} (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (x t : ℝ) :
    partialX (dAlembertWave v w) x t = deriv v (t + x) - deriv w (t - x) := by
  have h1 : HasDerivAt (fun x' ↦ v (t + x')) (deriv v (t + x) * 1) x :=
    HasDerivAt.comp x (hv (t + x)).hasDerivAt ((hasDerivAt_id' x).const_add t)
  have h2 : HasDerivAt (fun x' ↦ w (t - x')) (deriv w (t - x) * (-1)) x :=
    HasDerivAt.comp x (hw (t - x)).hasDerivAt ((hasDerivAt_id' x).const_sub t)
  have h12 : HasDerivAt (fun x' ↦ dAlembertWave v w x' t)
      (deriv v (t + x) * 1 + deriv w (t - x) * (-1)) x := h1.add h2
  rw [partialX_def, h12.deriv]
  ring

/-- Temporal derivative of $u(x, t) = v(t + x) + w(t - x)$:
$\frac{\partial u}{\partial t}(x, t) = v'(t + x) + w'(t - x)$. -/
theorem partialT_dAlembertWave {v w : ℝ → ℝ} (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (x t : ℝ) :
    partialT (dAlembertWave v w) x t = deriv v (t + x) + deriv w (t - x) := by
  have h1 : HasDerivAt (fun t' ↦ v (t' + x)) (deriv v (t + x) * 1) t :=
    HasDerivAt.comp t (hv (t + x)).hasDerivAt ((hasDerivAt_id' t).add_const x)
  have h2 : HasDerivAt (fun t' ↦ w (t' - x)) (deriv w (t - x) * 1) t :=
    HasDerivAt.comp t (hw (t - x)).hasDerivAt ((hasDerivAt_id' t).sub_const x)
  have h12 : HasDerivAt (fun t' ↦ dAlembertWave v w x t')
      (deriv v (t + x) * 1 + deriv w (t - x) * 1) t := h1.add h2
  rw [partialT_def, h12.deriv]
  ring

/-- Second spatial derivative of $u(x, t) = v(t + x) + w(t - x)$:
$\frac{\partial^2 u}{\partial x^2}(x, t) = v''(t + x) + w''(t - x)$. -/
theorem partialXX_dAlembertWave {v w : ℝ → ℝ}
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (hv' : Differentiable ℝ (deriv v)) (hw' : Differentiable ℝ (deriv w)) (x t : ℝ) :
    partialXX (dAlembertWave v w) x t =
      deriv (deriv v) (t + x) + deriv (deriv w) (t - x) := by
  have hfun : (fun x' ↦ partialX (dAlembertWave v w) x' t) =
      (fun x' ↦ deriv v (t + x') - deriv w (t - x')) := by
    ext x'
    exact partialX_dAlembertWave hv hw x' t
  rw [partialXX_def, hfun]
  have h1 : HasDerivAt (fun x' ↦ deriv v (t + x')) (deriv (deriv v) (t + x) * 1) x :=
    HasDerivAt.comp x (hv' (t + x)).hasDerivAt ((hasDerivAt_id' x).const_add t)
  have h2 : HasDerivAt (fun x' ↦ deriv w (t - x')) (deriv (deriv w) (t - x) * (-1)) x :=
    HasDerivAt.comp x (hw' (t - x)).hasDerivAt ((hasDerivAt_id' x).const_sub t)
  have h12 : HasDerivAt (fun x' ↦ deriv v (t + x') - deriv w (t - x'))
      (deriv (deriv v) (t + x) * 1 - deriv (deriv w) (t - x) * (-1)) x := h1.sub h2
  rw [h12.deriv]
  ring

/-- Second temporal derivative of $u(x, t) = v(t + x) + w(t - x)$:
$\frac{\partial^2 u}{\partial t^2}(x, t) = v''(t + x) + w''(t - x)$. -/
theorem partialTT_dAlembertWave {v w : ℝ → ℝ}
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (hv' : Differentiable ℝ (deriv v)) (hw' : Differentiable ℝ (deriv w)) (x t : ℝ) :
    partialTT (dAlembertWave v w) x t =
      deriv (deriv v) (t + x) + deriv (deriv w) (t - x) := by
  have hfun : (fun t' ↦ partialT (dAlembertWave v w) x t') =
      (fun t' ↦ deriv v (t' + x) + deriv w (t' - x)) := by
    ext t'
    exact partialT_dAlembertWave hv hw x t'
  rw [partialTT_def, hfun]
  have h1 : HasDerivAt ((deriv v) ∘ fun t' ↦ t' + x) (deriv (deriv v) (t + x) * 1) t :=
    (hv' (t + x)).hasDerivAt.comp t ((hasDerivAt_id' t).add_const x)
  have h2 : HasDerivAt ((deriv w) ∘ fun t' ↦ t' - x) (deriv (deriv w) (t - x) * 1) t :=
    (hw' (t - x)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const x)
  have h12 : HasDerivAt (fun t' ↦ deriv v (t' + x) + deriv w (t' - x))
      (deriv (deriv v) (t + x) * 1 + deriv (deriv w) (t - x) * 1) t := h1.add h2
  rw [h12.deriv]
  ring

/-- Every twice-differentiable d'Alembert superposition $u(x, t) = v(t + x) + w(t - x)$ satisfies
the one-dimensional wave equation $\partial_{xx} u = \partial_{tt} u$ (`main.tex:78`). -/
theorem partialXX_eq_partialTT_dAlembertWave {v w : ℝ → ℝ}
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (hv' : Differentiable ℝ (deriv v)) (hw' : Differentiable ℝ (deriv w)) (x t : ℝ) :
    partialXX (dAlembertWave v w) x t = partialTT (dAlembertWave v w) x t := by
  rw [partialXX_dAlembertWave hv hw hv' hw', partialTT_dAlembertWave hv hw hv' hw']

/-- The wave operator vanishes identically on any twice-differentiable d'Alembert wave
$u(x, t) = v(t + x) + w(t - x)$. -/
theorem waveOperator_dAlembertWave {v w : ℝ → ℝ}
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (hv' : Differentiable ℝ (deriv v)) (hw' : Differentiable ℝ (deriv w)) (x t : ℝ) :
    waveOperator (dAlembertWave v w) x t = 0 := by
  rw [waveOperator_def, partialXX_eq_partialTT_dAlembertWave hv hw hv' hw', sub_self]

/-! ### 3. Moore's Conformal Coordinate Transformation and Boundary Equation -/

/-- Moore's conformal time coordinate $\tau(x, t) = \frac{R(t + x) + R(t - x)}{2}$ defined by
$\tau + s = R(t + x)$ and $\tau - s = R(t - x)$. -/
noncomputable def conformalTau (R : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (R (t + x) + R (t - x)) / 2

lemma conformalTau_def (R : ℝ → ℝ) (x t : ℝ) :
    conformalTau R x t = (R (t + x) + R (t - x)) / 2 := by
  rfl

/-- Moore's conformal spatial coordinate $s(x, t) = \frac{R(t + x) - R(t - x)}{2}$ defined by
$\tau + s = R(t + x)$ and $\tau - s = R(t - x)$. -/
noncomputable def conformalS (R : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (R (t + x) - R (t - x)) / 2

lemma conformalS_def (R : ℝ → ℝ) (x t : ℝ) :
    conformalS R x t = (R (t + x) - R (t - x)) / 2 := by
  rfl

/-- First characteristic identity $\tau(x, t) + s(x, t) = R(t + x)$. -/
@[simp]
theorem conformalTau_add_conformalS (R : ℝ → ℝ) (x t : ℝ) :
    conformalTau R x t + conformalS R x t = R (t + x) := by
  rw [conformalTau_def, conformalS_def]
  ring

/-- Second characteristic identity $\tau(x, t) - s(x, t) = R(t - x)$. -/
@[simp]
theorem conformalTau_sub_conformalS (R : ℝ → ℝ) (x t : ℝ) :
    conformalTau R x t - conformalS R x t = R (t - x) := by
  rw [conformalTau_def, conformalS_def]
  ring

/-- At the fixed left boundary $x = 0$, the conformal spatial coordinate $s(0, t)$ vanishes
identically (`main.tex:83`). -/
@[simp]
theorem conformalS_zero (R : ℝ → ℝ) (t : ℝ) :
    conformalS R 0 t = 0 := by
  simp [conformalS_def]

/-- The fundamental moving-boundary difference equation $R(t + L(t)) - R(t - L(t)) = 2$ for all
$t \in \mathbb{R}$. -/
def SatisfiesRCondition (R L : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, R (t + L t) - R (t - L t) = 2

lemma satisfiesRCondition_def (R L : ℝ → ℝ) :
    SatisfiesRCondition R L ↔ ∀ t : ℝ, R (t + L t) - R (t - L t) = 2 := by
  rfl

@[simp]
lemma satisfiesRCondition_iff (R L : ℝ → ℝ) :
    SatisfiesRCondition R L ↔ ∀ t : ℝ, R (t + L t) - R (t - L t) = 2 := by
  rfl

/-- The moving-boundary difference equation $R(t + L(t)) - R(t - L(t)) = 2$ restricted to a time
domain $I \subseteq \mathbb{R}$. -/
def SatisfiesRConditionOn (R L : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, R (t + L t) - R (t - L t) = 2

lemma satisfiesRConditionOn_def (R L : ℝ → ℝ) (I : Set ℝ) :
    SatisfiesRConditionOn R L I ↔ ∀ t ∈ I, R (t + L t) - R (t - L t) = 2 := by
  rfl

@[simp]
lemma satisfiesRConditionOn_iff (R L : ℝ → ℝ) (I : Set ℝ) :
    SatisfiesRConditionOn R L I ↔ ∀ t ∈ I, R (t + L t) - R (t - L t) = 2 := by
  rfl

/-- Mapping the moving right boundary $x = L(t)$ to $s = 1$ is equivalent to the difference
equation $R(t + L(t)) - R(t - L(t)) = 2$ (`\label{eq:R_condition}`, `main.tex:83-86`). -/
theorem conformalS_eq_one_iff (R L : ℝ → ℝ) (t : ℝ) :
    conformalS R (L t) t = 1 ↔ R (t + L t) - R (t - L t) = 2 := by
  rw [conformalS_def]
  constructor <;> intro h <;> linarith

/-- If $R$ is strictly increasing and $R(t + L(t)) - R(t - L(t)) = 2$, then for every
$x \in (0, L(t))$ the conformal coordinate $s(x, t)$ lies strictly in $(0, 1)$, and
$x \mapsto s(x, t)$ is strictly increasing (`main.tex:87`). -/
theorem conformalS_strictMono_and_mem_Ioo {R L : ℝ → ℝ} (hR : StrictMono R) (t : ℝ)
    (hBC : R (t + L t) - R (t - L t) = 2) :
    StrictMono (fun x ↦ conformalS R x t) ∧
      ∀ x ∈ Ioo 0 (L t), conformalS R x t ∈ Ioo (0 : ℝ) 1 := by
  have hmono : StrictMono (fun x ↦ conformalS R x t) := by
    intro x₁ x₂ hx
    simp only [conformalS_def]
    have hplus : R (t + x₁) < R (t + x₂) := hR (by linarith)
    have hminus : R (t - x₂) < R (t - x₁) := hR (by linarith)
    linarith
  refine ⟨hmono, ?_⟩
  intro x hx
  have h0 : conformalS R 0 t < conformalS R x t := hmono hx.1
  have h1 : conformalS R x t < conformalS R (L t) t := hmono hx.2
  rw [conformalS_zero] at h0
  rw [(conformalS_eq_one_iff R L t).mpr hBC] at h1
  exact ⟨h0, h1⟩

/-! ### 4. Conformal Invariance of the One-Dimensional Wave Operator -/

/-- Pullback of a function $U(s, \tau)$ in conformal coordinates to physical coordinates $(x, t)$
via $s = \text{conformalS } R\ x\ t$ and $\tau = \text{conformalTau } R\ x\ t$. -/
noncomputable def conformalPullback (R : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  U (conformalS R x t) (conformalTau R x t)

lemma conformalPullback_def (R : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (x t : ℝ) :
    conformalPullback R U x t = U (conformalS R x t) (conformalTau R x t) := by
  rfl

/-- Null-coordinate representation of a field $U(s, \tau) = \Phi(\tau + s, \tau - s)$ in
$(s, \tau)$-space. -/
noncomputable def fromNullCoords (Φ : ℝ → ℝ → ℝ) (s τ : ℝ) : ℝ :=
  Φ (τ + s) (τ - s)

lemma fromNullCoords_def (Φ : ℝ → ℝ → ℝ) (s τ : ℝ) :
    fromNullCoords Φ s τ = Φ (τ + s) (τ - s) := by
  rfl

/-- Under Moore's conformal transformation $\tau + s = R(t + x)$, $\tau - s = R(t - x)$, the
pullback of $U(s, \tau) = \Phi(\tau + s, \tau - s)$ is $\Phi(R(t + x), R(t - x))$. -/
@[simp]
theorem conformalPullback_fromNullCoords (R : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (x t : ℝ) :
    conformalPullback R (fromNullCoords Φ) x t = Φ (R (t + x)) (R (t - x)) := by
  rw [conformalPullback_def, fromNullCoords_def, conformalTau_add_conformalS,
    conformalTau_sub_conformalS]

/-- The mixed characteristic derivative $-4 \frac{\partial^2 \Phi}{\partial \eta_+ \partial \eta_-}$
representing the wave operator
$\frac{\partial^2}{\partial s^2} - \frac{\partial^2}{\partial \tau^2}$ in characteristic
coordinates $(\eta_+, \eta_-) = (\tau + s, \tau - s)$. -/
noncomputable def nullWaveOperator (Φ : ℝ → ℝ → ℝ) (ηPlus ηMinus : ℝ) : ℝ :=
  -4 * deriv (fun a ↦ deriv (fun b ↦ Φ a b) ηMinus) ηPlus

lemma nullWaveOperator_def (Φ : ℝ → ℝ → ℝ) (ηPlus ηMinus : ℝ) :
    nullWaveOperator Φ ηPlus ηMinus =
      -4 * deriv (fun a ↦ deriv (fun b ↦ Φ a b) ηMinus) ηPlus := by
  rfl

/-- Conformal transformation law for the wave operator in characteristic coordinates
(`main.tex:89-92`):
pulling back $\Phi(\eta_+, \eta_-)$ via $\eta_+ = R(\xi_+)$ and $\eta_- = R(\xi_-)$ transforms the
characteristic wave operator by the factor $R'(\xi_-) R'(\xi_+)$. -/
theorem nullWaveOperator_comp_R {R : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} (hR : Differentiable ℝ R)
    (hΦ₁ : ∀ a, Differentiable ℝ (fun b ↦ Φ a b))
    (hΦ₂ : ∀ b, Differentiable ℝ (fun a ↦ deriv (fun b' ↦ Φ a b') b))
    (x t : ℝ) :
    nullWaveOperator (fun ξPlus ξMinus ↦ Φ (R ξPlus) (R ξMinus)) (t + x) (t - x) =
      deriv R (t - x) * deriv R (t + x) *
        nullWaveOperator Φ (R (t + x)) (R (t - x)) := by
  have hinner : ∀ a : ℝ,
      deriv (fun b ↦ Φ (R a) (R b)) (t - x) =
        deriv (fun b ↦ Φ (R a) b) (R (t - x)) * deriv R (t - x) := by
    intro a
    exact deriv_comp (t - x) (hΦ₁ (R a) (R (t - x))) (hR (t - x))
  have houter :
      deriv (fun a ↦ deriv (fun b ↦ Φ (R a) (R b)) (t - x)) (t + x) =
        (deriv (fun a ↦ deriv (fun b ↦ Φ a b) (R (t - x))) (R (t + x)) *
          deriv R (t + x)) * deriv R (t - x) := by
    have hfun : (fun a ↦ deriv (fun b ↦ Φ (R a) (R b)) (t - x)) =
        (fun a ↦ deriv (fun b ↦ Φ (R a) b) (R (t - x)) * deriv R (t - x)) := by
      ext a
      exact hinner a
    rw [hfun, deriv_mul_const]
    · congr 1
      exact deriv_comp (t + x) (hΦ₂ (R (t - x)) (R (t + x))) (hR (t + x))
    · exact ((hΦ₂ (R (t - x)) (R (t + x))).comp (t + x) (hR (t + x)))
  simp only [nullWaveOperator_def, houter]
  ring

private lemma contDiff_bivar_fderiv_eval {U : ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (v : ℝ × ℝ) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry U) p v) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry U)) :=
    hU.fderiv_right (by norm_num)
  exact (hfd.differentiable (by norm_num)).clm_apply (differentiable_const v)

private lemma hasDerivAt_bivar_comp {U : ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U))
    {γ₁ γ₂ : ℝ → ℝ} {d₁ d₂ z : ℝ}
    (hγ₁ : HasDerivAt γ₁ d₁ z) (hγ₂ : HasDerivAt γ₂ d₂ z) :
    HasDerivAt (fun w ↦ U (γ₁ w) (γ₂ w))
      (fderiv ℝ (Function.uncurry U) (γ₁ z, γ₂ z) (1, 0) * d₁ +
        fderiv ℝ (Function.uncurry U) (γ₁ z, γ₂ z) (0, 1) * d₂) z := by
  have hF : HasFDerivAt (Function.uncurry U)
      (fderiv ℝ (Function.uncurry U) (γ₁ z, γ₂ z)) (γ₁ z, γ₂ z) :=
    (hU.differentiable (by norm_num) (γ₁ z, γ₂ z)).hasFDerivAt
  have hγ : HasDerivAt (fun w ↦ (γ₁ w, γ₂ w)) (d₁, d₂) z := hγ₁.prodMk hγ₂
  have hcomp : HasDerivAt (Function.uncurry U ∘ fun w ↦ (γ₁ w, γ₂ w))
      (fderiv ℝ (Function.uncurry U) (γ₁ z, γ₂ z) (d₁, d₂)) z :=
    hF.comp_hasDerivAt z hγ
  have hdecomp : (d₁, d₂) = d₁ • ((1 : ℝ), (0 : ℝ)) + d₂ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval : fderiv ℝ (Function.uncurry U) (γ₁ z, γ₂ z) (d₁, d₂) =
      fderiv ℝ (Function.uncurry U) (γ₁ z, γ₂ z) (1, 0) * d₁ +
        fderiv ℝ (Function.uncurry U) (γ₁ z, γ₂ z) (0, 1) * d₂ := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hval] at hcomp
  exact hcomp

private lemma hasDerivAt_bivar_second_comp {U : ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U))
    {γ₁ γ₂ : ℝ → ℝ}
    (hγ₁ : Differentiable ℝ γ₁) (hγ₂ : Differentiable ℝ γ₂)
    {dd₁ dd₂ z : ℝ}
    (hγ₁' : HasDerivAt (deriv γ₁) dd₁ z) (hγ₂' : HasDerivAt (deriv γ₂) dd₂ z) :
    let F := Function.uncurry U
    let D₁ := fun p : ℝ × ℝ ↦ fderiv ℝ F p (1, 0)
    let D₂ := fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1)
    let p := (γ₁ z, γ₂ z)
    deriv (deriv (fun w ↦ U (γ₁ w) (γ₂ w))) z =
      (fderiv ℝ D₁ p (1, 0) * deriv γ₁ z + fderiv ℝ D₁ p (0, 1) * deriv γ₂ z) * deriv γ₁ z +
      D₁ p * dd₁ +
      (fderiv ℝ D₂ p (1, 0) * deriv γ₁ z + fderiv ℝ D₂ p (0, 1) * deriv γ₂ z) * deriv γ₂ z +
      D₂ p * dd₂ := by
  intro F D₁ D₂ p
  have hfun : deriv (fun w ↦ U (γ₁ w) (γ₂ w)) =
      fun w ↦ D₁ (γ₁ w, γ₂ w) * deriv γ₁ w + D₂ (γ₁ w, γ₂ w) * deriv γ₂ w := by
    ext w
    exact (hasDerivAt_bivar_comp hU (hγ₁ w).hasDerivAt (hγ₂ w).hasDerivAt).deriv
  rw [hfun]
  have hγ : HasDerivAt (fun w ↦ (γ₁ w, γ₂ w)) (deriv γ₁ z, deriv γ₂ z) z :=
    (hγ₁ z).hasDerivAt.prodMk (hγ₂ z).hasDerivAt
  have hdecomp : (deriv γ₁ z, deriv γ₂ z) =
      deriv γ₁ z • ((1 : ℝ), (0 : ℝ)) + deriv γ₂ z • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hD₁ : HasDerivAt (fun w ↦ D₁ (γ₁ w, γ₂ w))
      (fderiv ℝ D₁ p (1, 0) * deriv γ₁ z + fderiv ℝ D₁ p (0, 1) * deriv γ₂ z) z := by
    have hcomp := (contDiff_bivar_fderiv_eval hU (1, 0) p).hasFDerivAt.comp_hasDerivAt z hγ
    have hval : fderiv ℝ D₁ p (deriv γ₁ z, deriv γ₂ z) =
        fderiv ℝ D₁ p (1, 0) * deriv γ₁ z + fderiv ℝ D₁ p (0, 1) * deriv γ₂ z := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rwa [hval] at hcomp
  have hD₂ : HasDerivAt (fun w ↦ D₂ (γ₁ w, γ₂ w))
      (fderiv ℝ D₂ p (1, 0) * deriv γ₁ z + fderiv ℝ D₂ p (0, 1) * deriv γ₂ z) z := by
    have hcomp := (contDiff_bivar_fderiv_eval hU (0, 1) p).hasFDerivAt.comp_hasDerivAt z hγ
    have hval : fderiv ℝ D₂ p (deriv γ₁ z, deriv γ₂ z) =
        fderiv ℝ D₂ p (1, 0) * deriv γ₁ z + fderiv ℝ D₂ p (0, 1) * deriv γ₂ z := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rwa [hval] at hcomp
  have htot : HasDerivAt
      (fun w ↦ D₁ (γ₁ w, γ₂ w) * deriv γ₁ w + D₂ (γ₁ w, γ₂ w) * deriv γ₂ w)
      (((fderiv ℝ D₁ p (1, 0) * deriv γ₁ z + fderiv ℝ D₁ p (0, 1) * deriv γ₂ z) * deriv γ₁ z +
          D₁ p * dd₁) +
        ((fderiv ℝ D₂ p (1, 0) * deriv γ₁ z + fderiv ℝ D₂ p (0, 1) * deriv γ₂ z) * deriv γ₂ z +
          D₂ p * dd₂)) z :=
    (hD₁.mul hγ₁').add (hD₂.mul hγ₂')
  rw [htot.deriv]
  ring

private lemma partialXX_eq_fderiv {U : ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (s τ : ℝ) :
    partialXX U s τ =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry U) p (1, 0)) (s, τ) (1, 0) := by
  rw [partialXX_def]
  have h1 : (fun s' ↦ partialX U s' τ) =
      deriv (fun s' ↦ U s' τ) := by
    ext s'
    exact partialX_def U s' τ
  rw [h1]
  have hid : deriv (fun s' : ℝ ↦ s') = fun _ ↦ 1 := deriv_id''
  have hconst : deriv (fun _ : ℝ ↦ τ) = fun _ ↦ 0 := by ext; exact deriv_const _ τ
  have h2 := hasDerivAt_bivar_second_comp hU (γ₁ := fun s' : ℝ ↦ s') (γ₂ := fun _ : ℝ ↦ τ)
    differentiable_id (differentiable_const τ) (z := s) (dd₁ := 0) (dd₂ := 0)
    (by rw [hid]; exact hasDerivAt_const s 1)
    (by rw [hconst]; exact hasDerivAt_const s 0)
  rw [hid, hconst] at h2
  simpa using h2

private lemma partialTT_eq_fderiv {U : ℝ → ℝ → ℝ}
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (s τ : ℝ) :
    partialTT U s τ =
      fderiv ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry U) p (0, 1)) (s, τ) (0, 1) := by
  rw [partialTT_def]
  have h1 : (fun τ' ↦ partialT U s τ') =
      deriv (fun τ' ↦ U s τ') := by
    ext τ'
    exact partialT_def U s τ'
  rw [h1]
  have hid : deriv (fun τ' : ℝ ↦ τ') = fun _ ↦ 1 := deriv_id''
  have hconst : deriv (fun _ : ℝ ↦ s) = fun _ ↦ 0 := by ext; exact deriv_const _ s
  have h2 := hasDerivAt_bivar_second_comp hU (γ₁ := fun _ : ℝ ↦ s) (γ₂ := fun τ' : ℝ ↦ τ')
    (differentiable_const s) differentiable_id (z := τ) (dd₁ := 0) (dd₂ := 0)
    (by rw [hconst]; exact hasDerivAt_const τ 0)
    (by rw [hid]; exact hasDerivAt_const τ 1)
  rw [hid, hconst] at h2
  simpa using h2

/-- Equivalence of the physical wave operator $\partial_s^2 - \partial_\tau^2$ and the
characteristic null wave operator $-4 \frac{\partial^2 \Phi}{\partial \eta_+ \partial \eta_-}$
for any $C^2$ field $\Phi(\eta_+, \eta_-)$ pulled back via $U(s, \tau) = \Phi(\tau + s, \tau - s)$
(`main.tex:89-92`). -/
theorem waveOperator_fromNullCoords {Φ : ℝ → ℝ → ℝ}
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (s τ : ℝ) :
    waveOperator (fromNullCoords Φ) s τ = nullWaveOperator Φ (τ + s) (τ - s) := by
  have hXX : partialXX (fromNullCoords Φ) s τ =
      deriv (deriv (fun s' ↦ Φ (τ + s') (τ - s'))) s := by
    rw [partialXX_def]
    congr 1
  have hTT : partialTT (fromNullCoords Φ) s τ =
      deriv (deriv (fun τ' ↦ Φ (τ' + s) (τ' - s))) τ := by
    rw [partialTT_def]
    congr 1
  have hγx1 : deriv (fun s' : ℝ ↦ τ + s') = fun _ ↦ 1 := by
    ext w
    exact ((hasDerivAt_id' w).const_add τ).deriv
  have hγx2 : deriv (fun s' : ℝ ↦ τ - s') = fun _ ↦ -1 := by
    ext w
    exact ((hasDerivAt_id' w).const_sub τ).deriv
  have hγt1 : deriv (fun τ' : ℝ ↦ τ' + s) = fun _ ↦ 1 := by
    ext w
    exact ((hasDerivAt_id' w).add_const s).deriv
  have hγt2 : deriv (fun τ' : ℝ ↦ τ' - s) = fun _ ↦ 1 := by
    ext w
    exact ((hasDerivAt_id' w).sub_const s).deriv
  have hXX_val := hasDerivAt_bivar_second_comp hΦ
    (γ₁ := fun s' : ℝ ↦ τ + s') (γ₂ := fun s' : ℝ ↦ τ - s')
    ((differentiable_const τ).add differentiable_id)
    ((differentiable_const τ).sub differentiable_id)
    (z := s) (dd₁ := 0) (dd₂ := 0)
    (by rw [hγx1]; exact hasDerivAt_const s 1)
    (by rw [hγx2]; exact hasDerivAt_const s (-1))
  have hTT_val := hasDerivAt_bivar_second_comp hΦ
    (γ₁ := fun τ' : ℝ ↦ τ' + s) (γ₂ := fun τ' : ℝ ↦ τ' - s)
    (differentiable_id.add (differentiable_const s))
    (differentiable_id.sub (differentiable_const s))
    (z := τ) (dd₁ := 0) (dd₂ := 0)
    (by rw [hγt1]; exact hasDerivAt_const τ 1)
    (by rw [hγt2]; exact hasDerivAt_const τ 1)
  rw [hγx1, hγx2] at hXX_val
  rw [hγt1, hγt2] at hTT_val
  set F := Function.uncurry Φ
  set D₁ := fun p : ℝ × ℝ ↦ fderiv ℝ F p (1, 0)
  set D₂ := fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1)
  set p := (τ + s, τ - s)
  have hsymm : fderiv ℝ D₁ p (0, 1) = fderiv ℝ D₂ p (1, 0) := by
    have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ F) := hΦ.fderiv_right (by norm_num)
    have hfd1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) p) p :=
      (hfd_c1.differentiable (by norm_num) p).hasFDerivAt
    have hD1_eq : fderiv ℝ D₁ p (0, 1) = fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) := by
      have hclm := (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp p hfd1
      have hD1_comp : D₁ = (ContinuousLinearMap.apply ℝ ℝ (1, 0)) ∘ fderiv ℝ F := rfl
      rw [hD1_comp, hclm.fderiv]
      rfl
    have hD2_eq : fderiv ℝ D₂ p (1, 0) = fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1) := by
      have hclm := (ContinuousLinearMap.apply ℝ ℝ (0, 1)).hasFDerivAt.comp p hfd1
      have hD2_comp : D₂ = (ContinuousLinearMap.apply ℝ ℝ (0, 1)) ∘ fderiv ℝ F := rfl
      rw [hD2_comp, hclm.fderiv]
      rfl
    rw [hD1_eq, hD2_eq]
    have hss := (hΦ.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
    exact hss.eq (0, 1) (1, 0)
  have hmixed : deriv (fun a ↦ deriv (fun b ↦ Φ a b) (τ - s)) (τ + s) =
      fderiv ℝ D₂ p (1, 0) := by
    have hinner : (fun a ↦ deriv (fun b ↦ Φ a b) (τ - s)) = fun a ↦ D₂ (a, τ - s) := by
      ext a
      have hd := hasDerivAt_bivar_comp hΦ (hasDerivAt_const (τ - s) a) (hasDerivAt_id' (τ - s))
      simp only [mul_zero, zero_add, mul_one] at hd
      exact hd.deriv
    rw [hinner]
    have hline : HasDerivAt (fun a : ℝ ↦ (a, τ - s)) (1, 0) (τ + s) :=
      (hasDerivAt_id' (τ + s)).prodMk (hasDerivAt_const (τ + s) (τ - s))
    have hcomp := (contDiff_bivar_fderiv_eval hΦ (0, 1) p).hasFDerivAt.comp_hasDerivAt (τ + s) hline
    exact hcomp.deriv
  rw [waveOperator_def, hXX, hTT, hXX_val, hTT_val, nullWaveOperator_def, hmixed, hsymm]
  ring

/-- General $C^2$ conformal transformation law for the one-dimensional wave operator
(`main.tex:89-92`): for any $C^2$ field $U(s, \tau)$ and twice-differentiable conformal map $R$,
$$\left(\frac{\partial^2}{\partial x^2} - \frac{\partial^2}{\partial t^2}\right)
  U(s(x, t), \tau(x, t))
  = R'(t - x) R'(t + x)
    \left(\frac{\partial^2}{\partial s^2} - \frac{\partial^2}{\partial \tau^2}\right)
    U(s(x, t), \tau(x, t)).$$ -/
theorem waveOperator_conformal_pullback {R : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (hR : Differentiable ℝ R) (hR' : Differentiable ℝ (deriv R))
    (hU : ContDiff ℝ 2 (Function.uncurry U)) (x t : ℝ) :
    waveOperator (conformalPullback R U) x t =
      deriv R (t - x) * deriv R (t + x) *
        waveOperator U (conformalS R x t) (conformalTau R x t) := by
  have hSx_diff : Differentiable ℝ (fun x' ↦ conformalS R x' t) :=
    ((hR.comp ((differentiable_const t).add differentiable_id)).sub
      (hR.comp ((differentiable_const t).sub differentiable_id))).div_const 2
  have hTx_diff : Differentiable ℝ (fun x' ↦ conformalTau R x' t) :=
    ((hR.comp ((differentiable_const t).add differentiable_id)).add
      (hR.comp ((differentiable_const t).sub differentiable_id))).div_const 2
  have hSt_diff : Differentiable ℝ (fun t' ↦ conformalS R x t') :=
    ((hR.comp (differentiable_id.add (differentiable_const x))).sub
      (hR.comp (differentiable_id.sub (differentiable_const x)))).div_const 2
  have hTt_diff : Differentiable ℝ (fun t' ↦ conformalTau R x t') :=
    ((hR.comp (differentiable_id.add (differentiable_const x))).add
      (hR.comp (differentiable_id.sub (differentiable_const x)))).div_const 2
  have hdSx : deriv (fun x' ↦ conformalS R x' t) =
      fun x' ↦ (deriv R (t + x') + deriv R (t - x')) / 2 := by
    ext x'
    have h1 : HasDerivAt (fun w ↦ R (t + w)) (deriv R (t + x') * 1) x' :=
      HasDerivAt.comp x' (hR (t + x')).hasDerivAt ((hasDerivAt_id' x').const_add t)
    have h2 : HasDerivAt (fun w ↦ R (t - w)) (deriv R (t - x') * (-1)) x' :=
      HasDerivAt.comp x' (hR (t - x')).hasDerivAt ((hasDerivAt_id' x').const_sub t)
    have h12 : HasDerivAt (fun x' ↦ conformalS R x' t)
        ((deriv R (t + x') * 1 - deriv R (t - x') * (-1)) / 2) x' :=
      (h1.sub h2).div_const 2
    rw [h12.deriv]
    ring
  have hdTx : deriv (fun x' ↦ conformalTau R x' t) =
      fun x' ↦ (deriv R (t + x') - deriv R (t - x')) / 2 := by
    ext x'
    have h1 : HasDerivAt (fun w ↦ R (t + w)) (deriv R (t + x') * 1) x' :=
      HasDerivAt.comp x' (hR (t + x')).hasDerivAt ((hasDerivAt_id' x').const_add t)
    have h2 : HasDerivAt (fun w ↦ R (t - w)) (deriv R (t - x') * (-1)) x' :=
      HasDerivAt.comp x' (hR (t - x')).hasDerivAt ((hasDerivAt_id' x').const_sub t)
    have h12 : HasDerivAt (fun x' ↦ conformalTau R x' t)
        ((deriv R (t + x') * 1 + deriv R (t - x') * (-1)) / 2) x' :=
      (h1.add h2).div_const 2
    rw [h12.deriv]
    ring
  have hdSt : deriv (fun t' ↦ conformalS R x t') =
      fun t' ↦ (deriv R (t' + x) - deriv R (t' - x)) / 2 := by
    ext t'
    have h1 : HasDerivAt (fun w ↦ R (w + x)) (deriv R (t' + x) * 1) t' :=
      HasDerivAt.comp t' (hR (t' + x)).hasDerivAt ((hasDerivAt_id' t').add_const x)
    have h2 : HasDerivAt (fun w ↦ R (w - x)) (deriv R (t' - x) * 1) t' :=
      HasDerivAt.comp t' (hR (t' - x)).hasDerivAt ((hasDerivAt_id' t').sub_const x)
    have h12 : HasDerivAt (fun t' ↦ conformalS R x t')
        ((deriv R (t' + x) * 1 - deriv R (t' - x) * 1) / 2) t' :=
      (h1.sub h2).div_const 2
    rw [h12.deriv]
    ring
  have hdTt : deriv (fun t' ↦ conformalTau R x t') =
      fun t' ↦ (deriv R (t' + x) + deriv R (t' - x)) / 2 := by
    ext t'
    have h1 : HasDerivAt (fun w ↦ R (w + x)) (deriv R (t' + x) * 1) t' :=
      HasDerivAt.comp t' (hR (t' + x)).hasDerivAt ((hasDerivAt_id' t').add_const x)
    have h2 : HasDerivAt (fun w ↦ R (w - x)) (deriv R (t' - x) * 1) t' :=
      HasDerivAt.comp t' (hR (t' - x)).hasDerivAt ((hasDerivAt_id' t').sub_const x)
    have h12 : HasDerivAt (fun t' ↦ conformalTau R x t')
        ((deriv R (t' + x) * 1 + deriv R (t' - x) * 1) / 2) t' :=
      (h1.add h2).div_const 2
    rw [h12.deriv]
    ring
  have hddSx : HasDerivAt (deriv (fun x' ↦ conformalS R x' t))
      ((deriv (deriv R) (t + x) - deriv (deriv R) (t - x)) / 2) x := by
    rw [hdSx]
    have h1 : HasDerivAt (fun w ↦ deriv R (t + w)) (deriv (deriv R) (t + x) * 1) x :=
      HasDerivAt.comp x (hR' (t + x)).hasDerivAt ((hasDerivAt_id' x).const_add t)
    have h2 : HasDerivAt (fun w ↦ deriv R (t - w)) (deriv (deriv R) (t - x) * (-1)) x :=
      HasDerivAt.comp x (hR' (t - x)).hasDerivAt ((hasDerivAt_id' x).const_sub t)
    convert (h1.add h2).div_const 2 using 1
    ring
  have hddTx : HasDerivAt (deriv (fun x' ↦ conformalTau R x' t))
      ((deriv (deriv R) (t + x) + deriv (deriv R) (t - x)) / 2) x := by
    rw [hdTx]
    have h1 : HasDerivAt (fun w ↦ deriv R (t + w)) (deriv (deriv R) (t + x) * 1) x :=
      HasDerivAt.comp x (hR' (t + x)).hasDerivAt ((hasDerivAt_id' x).const_add t)
    have h2 : HasDerivAt (fun w ↦ deriv R (t - w)) (deriv (deriv R) (t - x) * (-1)) x :=
      HasDerivAt.comp x (hR' (t - x)).hasDerivAt ((hasDerivAt_id' x).const_sub t)
    convert (h1.sub h2).div_const 2 using 1
    ring
  have hddSt : HasDerivAt (deriv (fun t' ↦ conformalS R x t'))
      ((deriv (deriv R) (t + x) - deriv (deriv R) (t - x)) / 2) t := by
    rw [hdSt]
    have h1 : HasDerivAt (fun w ↦ deriv R (w + x)) (deriv (deriv R) (t + x) * 1) t :=
      HasDerivAt.comp (h₂ := deriv R) (h := fun w ↦ w + x) t
        (hR' (t + x)).hasDerivAt ((hasDerivAt_id' t).add_const x)
    have h2 : HasDerivAt (fun w ↦ deriv R (w - x)) (deriv (deriv R) (t - x) * 1) t :=
      HasDerivAt.comp (h₂ := deriv R) (h := fun w ↦ w - x) t
        (hR' (t - x)).hasDerivAt ((hasDerivAt_id' t).sub_const x)
    convert (h1.sub h2).div_const 2 using 1
    ring
  have hddTt : HasDerivAt (deriv (fun t' ↦ conformalTau R x t'))
      ((deriv (deriv R) (t + x) + deriv (deriv R) (t - x)) / 2) t := by
    rw [hdTt]
    have h1 : HasDerivAt (fun w ↦ deriv R (w + x)) (deriv (deriv R) (t + x) * 1) t :=
      HasDerivAt.comp (h₂ := deriv R) (h := fun w ↦ w + x) t
        (hR' (t + x)).hasDerivAt ((hasDerivAt_id' t).add_const x)
    have h2 : HasDerivAt (fun w ↦ deriv R (w - x)) (deriv (deriv R) (t - x) * 1) t :=
      HasDerivAt.comp (h₂ := deriv R) (h := fun w ↦ w - x) t
        (hR' (t - x)).hasDerivAt ((hasDerivAt_id' t).sub_const x)
    convert (h1.add h2).div_const 2 using 1
    ring
  have hXX : partialXX (conformalPullback R U) x t =
      deriv (deriv (fun x' ↦ U (conformalS R x' t) (conformalTau R x' t))) x := by
    rw [partialXX_def]
    congr 1
  have hTT : partialTT (conformalPullback R U) x t =
      deriv (deriv (fun t' ↦ U (conformalS R x t') (conformalTau R x t'))) t := by
    rw [partialTT_def]
    congr 1
  have hXX_val := hasDerivAt_bivar_second_comp hU hSx_diff hTx_diff hddSx hddTx
  have hTT_val := hasDerivAt_bivar_second_comp hU hSt_diff hTt_diff hddSt hddTt
  rw [hdSx, hdTx] at hXX_val
  rw [hdSt, hdTt] at hTT_val
  rw [waveOperator_def, hXX, hTT, hXX_val, hTT_val, waveOperator_def,
    partialXX_eq_fderiv hU, partialTT_eq_fderiv hU]
  ring

/-- Conformal invariance of the wave operator $\partial_x^2 - \partial_t^2$ specialized to
traveling-wave d'Alembert solutions $U(s, \tau) = V(\tau + s) + W(\tau - s)$ (`main.tex:89-92`). -/
theorem waveOperator_conformal_pullback_dAlembert {R V W : ℝ → ℝ}
    (hR : Differentiable ℝ R) (hR' : Differentiable ℝ (deriv R))
    (hV : Differentiable ℝ V) (hV' : Differentiable ℝ (deriv V))
    (hW : Differentiable ℝ W) (hW' : Differentiable ℝ (deriv W))
    (x t : ℝ) :
    waveOperator (conformalPullback R (dAlembertWave V W)) x t =
      deriv R (t - x) * deriv R (t + x) *
        waveOperator (dAlembertWave V W) (conformalS R x t) (conformalTau R x t) := by
  have hpull : conformalPullback R (dAlembertWave V W) =
      dAlembertWave (V ∘ R) (W ∘ R) := by
    ext x' t'
    rw [conformalPullback_def, dAlembertWave_def, dAlembertWave_def,
      conformalTau_add_conformalS, conformalTau_sub_conformalS]
    rfl
  have hVR : Differentiable ℝ (V ∘ R) := hV.comp hR
  have hWR : Differentiable ℝ (W ∘ R) := hW.comp hR
  have hVR' : Differentiable ℝ (deriv (V ∘ R)) := by
    have hEq : deriv (V ∘ R) = fun ξ ↦ deriv V (R ξ) * deriv R ξ := by
      ext ξ
      exact deriv_comp ξ (hV (R ξ)) (hR ξ)
    rw [hEq]
    exact (hV'.comp hR).mul hR'
  have hWR' : Differentiable ℝ (deriv (W ∘ R)) := by
    have hEq : deriv (W ∘ R) = fun ξ ↦ deriv W (R ξ) * deriv R ξ := by
      ext ξ
      exact deriv_comp ξ (hW (R ξ)) (hR ξ)
    rw [hEq]
    exact (hW'.comp hR).mul hR'
  rw [hpull, waveOperator_dAlembertWave hVR hWR hVR' hWR',
    waveOperator_dAlembertWave hV hW hV' hW', mul_zero]

/-- Non-vacuous witness for `waveOperator_conformal_pullback`: on $R(\xi) = 2\xi$ and
$U(s, \tau) = s^2$, the pullback satisfies $(\partial_x^2 - \partial_t^2)(U \circ (s, \tau))(0, 0)
= R'(0) R'(0) (\partial_s^2 - \partial_\tau^2) U(0, 0) = 2 \cdot 2 \cdot 2 = 8 \ne 0$. -/
theorem waveOperator_conformal_pullback_nonvacuous :
    let R : ℝ → ℝ := fun ξ ↦ 2 * ξ
    let U : ℝ → ℝ → ℝ := fun s _ ↦ s ^ 2
    waveOperator (conformalPullback R U) 0 0 = 8 ∧
      waveOperator U (conformalS R 0 0) (conformalTau R 0 0) = 2 ∧
      deriv R (0 - 0) * deriv R (0 + 0) = 4 := by
  dsimp only
  have hR : Differentiable ℝ (fun ξ : ℝ ↦ 2 * ξ) := (differentiable_const 2).mul differentiable_id
  have hdR : deriv (fun ξ : ℝ ↦ 2 * ξ) = fun _ ↦ 2 := by
    ext ξ
    have h : HasDerivAt (fun ξ : ℝ ↦ 2 * ξ) 2 ξ := by
      convert (hasDerivAt_id' ξ).const_mul (2 : ℝ) using 1
      ring
    exact h.deriv
  have hR' : Differentiable ℝ (deriv (fun ξ : ℝ ↦ 2 * ξ)) := by
    rw [hdR]
    exact differentiable_const 2
  have hU : ContDiff ℝ 2 (Function.uncurry (fun s (_ : ℝ) ↦ s ^ 2)) :=
    (contDiff_fst : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.1)).pow 2
  have hU_val : waveOperator (fun s _ ↦ s ^ 2) (conformalS (fun ξ ↦ 2 * ξ) 0 0)
      (conformalTau (fun ξ ↦ 2 * ξ) 0 0) = 2 := by
    rw [waveOperator_def, partialXX_def, partialTT_def]
    have hpx : (fun x' ↦ partialX (fun s _ ↦ s ^ 2) x' (conformalTau (fun ξ ↦ 2 * ξ) 0 0)) =
        fun x' ↦ 2 * x' := by
      ext x'
      rw [partialX_def]
      have h : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * x') x' := by
        have hsq : (fun s : ℝ ↦ s ^ 2) = fun s : ℝ ↦ s * s := by ext s; ring
        rw [hsq]
        convert (hasDerivAt_id' x').mul (hasDerivAt_id' x') using 1
        ring
      exact h.deriv
    have hpt : (fun t' ↦ partialT (fun s _ ↦ s ^ 2) (conformalS (fun ξ ↦ 2 * ξ) 0 0) t') =
        fun _ ↦ 0 := by
      ext t'
      rw [partialT_def]
      exact deriv_const t' _
    rw [hpx, hpt, hdR, deriv_const]
    norm_num
  have hfac : deriv (fun ξ : ℝ ↦ 2 * ξ) (0 - 0) * deriv (fun ξ : ℝ ↦ 2 * ξ) (0 + 0) = 4 := by
    rw [hdR]
    norm_num
  have hpb := waveOperator_conformal_pullback hR hR' hU 0 0
  rw [hU_val, hfac] at hpb
  refine ⟨by linarith, hU_val, hfac⟩

/-! ### 5. Eigenmode Expansion in $(s, \tau)$ and $(x, t)$ Coordinates -/

/-- The $n$-th separated eigenmode in conformal coordinates $(s, \tau)$ (`main.tex:95`):
$e^{-i n \pi (\tau - s)} - e^{-i n \pi (\tau + s)}$. -/
noncomputable def eigenmodeST (n : ℤ) (s τ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * ((τ - s : ℝ) : ℂ)) -
    Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * ((τ + s : ℝ) : ℂ))

lemma eigenmodeST_def (n : ℤ) (s τ : ℝ) :
    eigenmodeST n s τ =
      Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * ((τ - s : ℝ) : ℂ)) -
        Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * ((τ + s : ℝ) : ℂ)) := by
  rfl

/-- The $n$-th eigenmode in physical coordinates $(x, t)$:
$e^{-i n \pi R(t - x)} - e^{-i n \pi R(t + x)}$. -/
noncomputable def eigenmodeXT (R : ℝ → ℝ) (n : ℤ) (x t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * (R (t - x) : ℂ)) -
    Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * (R (t + x) : ℂ))

lemma eigenmodeXT_def (R : ℝ → ℝ) (n : ℤ) (x t : ℝ) :
    eigenmodeXT R n x t =
      Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * (R (t - x) : ℂ)) -
        Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * (R (t + x) : ℂ)) := by
  rfl

/-- Substituting $\tau \pm s = R(t \pm x)$ transforms `eigenmodeST` directly into `eigenmodeXT`
(`main.tex:95-99`). -/
@[simp]
theorem eigenmodeST_conformal (R : ℝ → ℝ) (n : ℤ) (x t : ℝ) :
    eigenmodeST n (conformalS R x t) (conformalTau R x t) = eigenmodeXT R n x t := by
  rw [eigenmodeST_def, eigenmodeXT_def, conformalTau_sub_conformalS, conformalTau_add_conformalS]

/-- Truncated eigenmode wave solution (`\label{eq:u_with_coef_c_n}`, `main.tex:374`):
$\sum_{n = -n_{\max}, n \ne 0}^{n_{\max}} C_n (e^{-i n \pi R(t - x)} - e^{-i n \pi R(t + x)})$. -/
noncomputable def truncatedEigenmodeWave (R : ℝ → ℝ) (C : ℤ → ℂ) (nMax : ℕ) (x t : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc (-(nMax : ℤ)) (nMax : ℤ)).erase 0, C n * eigenmodeXT R n x t

lemma truncatedEigenmodeWave_def (R : ℝ → ℝ) (C : ℤ → ℂ) (nMax : ℕ) (x t : ℝ) :
    truncatedEigenmodeWave R C nMax x t =
      ∑ n ∈ (Finset.Icc (-(nMax : ℤ)) (nMax : ℤ)).erase 0, C n * eigenmodeXT R n x t := by
  rfl

/-- Infinite series eigenmode wave solution:
$\sum_{n \in \mathbb{Z} \setminus \{0\}} C_n (e^{-i n \pi R(t - x)} - e^{-i n \pi R(t + x)})$. -/
noncomputable def seriesEigenmodeWave (R : ℝ → ℝ) (C : ℤ → ℂ) (x t : ℝ) : ℂ :=
  ∑' n : {n : ℤ // n ≠ 0}, C n.1 * eigenmodeXT R n.1 x t

lemma seriesEigenmodeWave_def (R : ℝ → ℝ) (C : ℤ → ℂ) (x t : ℝ) :
    seriesEigenmodeWave R C x t =
      ∑' n : {n : ℤ // n ≠ 0}, C n.1 * eigenmodeXT R n.1 x t := by
  rfl

/-- Each eigenmode vanishes identically at the fixed left boundary $x = 0$. -/
@[simp]
theorem eigenmodeXT_zero_left (R : ℝ → ℝ) (n : ℤ) (t : ℝ) :
    eigenmodeXT R n 0 t = 0 := by
  simp [eigenmodeXT_def]

/-- If $R(t + L(t)) - R(t - L(t)) = 2$, then each eigenmode vanishes at the moving right boundary
$x = L(t)$. -/
theorem eigenmodeXT_right_boundary {R L : ℝ → ℝ} (n : ℤ) (t : ℝ)
    (hBC : R (t + L t) - R (t - L t) = 2) :
    eigenmodeXT R n (L t) t = 0 := by
  rw [eigenmodeXT_def]
  have hRplus : R (t + L t) = R (t - L t) + 2 := by linarith
  rw [hRplus, Complex.ofReal_add, Complex.ofReal_ofNat]
  have hexp :
      -Complex.I * (n : ℂ) * (Real.pi : ℂ) * ((R (t - L t) : ℂ) + 2) =
        -Complex.I * (n : ℂ) * (Real.pi : ℂ) * (R (t - L t) : ℂ) +
          (-n : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]

/-- The truncated eigenmode series satisfies the homogeneous Dirichlet boundary conditions at
$x = 0$ and $x = L(t)$ whenever $R(t + L(t)) - R(t - L(t)) = 2$. -/
theorem truncatedEigenmodeWave_boundary {R L : ℝ → ℝ} (C : ℤ → ℂ) (nMax : ℕ) (t : ℝ)
    (hBC : R (t + L t) - R (t - L t) = 2) :
    truncatedEigenmodeWave R C nMax 0 t = 0 ∧
      truncatedEigenmodeWave R C nMax (L t) t = 0 := by
  refine ⟨by simp [truncatedEigenmodeWave_def], ?_⟩
  simp [truncatedEigenmodeWave_def, eigenmodeXT_right_boundary _ t hBC]

/-- The infinite eigenmode series satisfies the homogeneous Dirichlet boundary conditions at
$x = 0$ and $x = L(t)$ whenever $R(t + L(t)) - R(t - L(t)) = 2$. -/
theorem seriesEigenmodeWave_boundary {R L : ℝ → ℝ} (C : ℤ → ℂ) (t : ℝ)
    (hBC : R (t + L t) - R (t - L t) = 2) :
    seriesEigenmodeWave R C 0 t = 0 ∧
      seriesEigenmodeWave R C (L t) t = 0 := by
  refine ⟨by simp [seriesEigenmodeWave_def], ?_⟩
  simp [seriesEigenmodeWave_def, eigenmodeXT_right_boundary _ t hBC]

/-! ### 6. Generalized Fourier Coefficients and Initial-Boundary Compatibility -/

/-- The generalized Fourier coefficient
$C_n = \frac{-i}{4 \pi n} \int_{-L_0}^{L_0} (f'(x) + g(x)) e^{i \pi n R(x)} \, dx$. -/
noncomputable def fourierCoeffC (R f g : ℝ → ℝ) (L₀ : ℝ) (n : ℤ) : ℂ :=
  (-Complex.I / (4 * (Real.pi : ℂ) * (n : ℂ))) *
    ∫ x in (-L₀)..L₀,
      ((deriv f x + g x : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ) * (R x : ℂ))

lemma fourierCoeffC_def (R f g : ℝ → ℝ) (L₀ : ℝ) (n : ℤ) :
    fourierCoeffC R f g L₀ n =
      (-Complex.I / (4 * (Real.pi : ℂ) * (n : ℂ))) *
        ∫ x in (-L₀)..L₀,
          ((deriv f x + g x : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ) * (R x : ℂ)) := by
  rfl

/-- The transformed function
$\psi_n(y) = \frac{-i}{\pi n} \frac{f'(R^{-1}(y)) + g(R^{-1}(y))}{2 R'(R^{-1}(y))}$
on $y \in [R(-L(0)), 2 + R(-L(0))]$ whose Fourier coefficients give $C_{-n}$. -/
noncomputable def fourierPsi (R Rinv f g : ℝ → ℝ) (n : ℤ) (y : ℝ) : ℂ :=
  (-Complex.I / ((Real.pi : ℂ) * (n : ℂ))) *
    (((deriv f (Rinv y) + g (Rinv y)) / (2 * deriv R (Rinv y)) : ℝ) : ℂ)

lemma fourierPsi_def (R Rinv f g : ℝ → ℝ) (n : ℤ) (y : ℝ) :
    fourierPsi R Rinv f g n y =
      (-Complex.I / ((Real.pi : ℂ) * (n : ℂ))) *
        (((deriv f (Rinv y) + g (Rinv y)) / (2 * deriv R (Rinv y)) : ℝ) : ℂ) := by
  rfl

/-- Compatibility conditions between the initial data $(f, g)$ and the homogeneous Dirichlet
boundary conditions at $x = 0$ and $x = L(t)$ at $t = 0$:
$f(0) = 0$, $g(0) = 0$, $f(L(0)) = 0$, and $g(L(0)) = -\dot{L}(0) f'(L(0))$. -/
def InitialBoundaryCompatible (L f g : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ g 0 = 0 ∧ f (L 0) = 0 ∧ g (L 0) = -deriv L 0 * deriv f (L 0)

lemma initialBoundaryCompatible_def (L f g : ℝ → ℝ) :
    InitialBoundaryCompatible L f g ↔
      f 0 = 0 ∧ g 0 = 0 ∧ f (L 0) = 0 ∧ g (L 0) = -deriv L 0 * deriv f (L 0) := by
  rfl

@[simp]
lemma initialBoundaryCompatible_iff (L f g : ℝ → ℝ) :
    InitialBoundaryCompatible L f g ↔
      f 0 = 0 ∧ g 0 = 0 ∧ f (L 0) = 0 ∧ g (L 0) = -deriv L 0 * deriv f (L 0) := by
  rfl

/-- Under the odd extensions of $f$ and $g$ to $[-L(0), L(0)]$ (so $f'(-L(0)) = f'(L(0))$ and
$g(-L(0)) = -g(L(0))$) and the differentiated conformal boundary condition at $t = 0$,
$(1 + \dot{L}(0)) R'(L(0)) = (1 - \dot{L}(0)) R'(-L(0))$, the compatibility condition
$g(L(0)) = -\dot{L}(0) f'(L(0))$ guarantees that $\psi_n(R(-L(0))) = \psi_n(2 + R(-L(0)))$,
so the $2$-periodic extension of $\psi_n$ is continuous at the boundary $y = R(-L(0))$
(`main.tex:107-119`). -/
theorem fourierPsi_boundary_eq_of_compatible {R Rinv L f g : ℝ → ℝ} (n : ℤ)
    (hCompat : InitialBoundaryCompatible L f g)
    (hR0 : R (L 0) - R (-L 0) = 2)
    (hRderiv : (1 + deriv L 0) * deriv R (L 0) = (1 - deriv L 0) * deriv R (-L 0))
    (hRpos : deriv R (L 0) ≠ 0) (hRneg : deriv R (-L 0) ≠ 0)
    (hRinvNeg : Rinv (R (-L 0)) = -L 0)
    (hRinvPos : Rinv (R (L 0)) = L 0)
    (hfEven : deriv f (-L 0) = deriv f (L 0))
    (hgOdd : g (-L 0) = -g (L 0)) :
    fourierPsi R Rinv f g n (R (-L 0)) = fourierPsi R Rinv f g n (2 + R (-L 0)) := by
  have hRL : 2 + R (-L 0) = R (L 0) := by linarith
  rw [hRL, fourierPsi_def, fourierPsi_def, hRinvNeg, hRinvPos, hfEven, hgOdd, hCompat.2.2.2]
  have h1 : (deriv f (L 0) + -(-deriv L 0 * deriv f (L 0))) * (2 * deriv R (L 0)) =
      2 * deriv f (L 0) * ((1 + deriv L 0) * deriv R (L 0)) := by ring
  have h2 : (deriv f (L 0) + -deriv L 0 * deriv f (L 0)) * (2 * deriv R (-L 0)) =
      2 * deriv f (L 0) * ((1 - deriv L 0) * deriv R (-L 0)) := by ring
  have h3 : (deriv f (L 0) + -(-deriv L 0 * deriv f (L 0))) / (2 * deriv R (-L 0)) =
      (deriv f (L 0) + -deriv L 0 * deriv f (L 0)) / (2 * deriv R (L 0)) := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hRneg) (mul_ne_zero two_ne_zero hRpos)]
    rw [h1, h2, hRderiv]
  rw [h3]

/-- Change of variables $y = R(x)$ relating the generalized Fourier coefficient $C_n$ to the
transformed integrand $\psi_n(y)$ (`\label{eq:fourier_series}`,
`main.tex:105-108`):
$$C_n = \frac{1}{2} \int_{R(-L(0))}^{2 + R(-L(0))} \psi_n(y)\, e^{i \pi n y}\, dy.$$ -/
theorem fourierCoeffC_eq_integral_fourierPsi {R Rinv L f g : ℝ → ℝ} (n : ℤ)
    (hR0 : R (L 0) - R (-L 0) = 2)
    (hRdiff : ∀ x ∈ Set.uIcc (-L 0) (L 0), HasDerivAt R (deriv R x) x)
    (hR'_cont : ContinuousOn (deriv R) (Set.uIcc (-L 0) (L 0)))
    (hR'_ne : ∀ x ∈ Set.uIcc (-L 0) (L 0), deriv R x ≠ 0)
    (hRinv : ∀ x ∈ Set.uIcc (-L 0) (L 0), Rinv (R x) = x)
    (hPsi_cont : ContinuousOn (fun y ↦ fourierPsi R Rinv f g n y *
      Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ)))
      (R '' Set.uIcc (-L 0) (L 0))) :
    fourierCoeffC R f g (L 0) n =
      (1 / 2 : ℂ) * ∫ y in (R (-L 0))..(2 + R (-L 0)),
        fourierPsi R Rinv f g n y *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ)) := by
  set F : ℝ → ℂ := fun y ↦
    fourierPsi R Rinv f g n y * Complex.exp (Complex.I * (Real.pi : ℂ) * (n : ℂ) * (y : ℂ))
  have hRL : 2 + R (-L 0) = R (L 0) := by linarith
  have hF_re_cont : ContinuousOn (fun y ↦ (F y).re) (R '' Set.uIcc (-L 0) (L 0)) :=
    Complex.continuous_re.comp_continuousOn hPsi_cont
  have hF_im_cont : ContinuousOn (fun y ↦ (F y).im) (R '' Set.uIcc (-L 0) (L 0)) :=
    Complex.continuous_im.comp_continuousOn hPsi_cont
  have hsub_re :
      (∫ x in (-L 0)..(L 0), (F (R x)).re * deriv R x) =
        ∫ y in (R (-L 0))..(R (L 0)), (F y).re :=
    intervalIntegral.integral_comp_mul_deriv' hRdiff hR'_cont hF_re_cont
  have hsub_im :
      (∫ x in (-L 0)..(L 0), (F (R x)).im * deriv R x) =
        ∫ y in (R (-L 0))..(R (L 0)), (F y).im :=
    intervalIntegral.integral_comp_mul_deriv' hRdiff hR'_cont hF_im_cont
  have hR_cont : ContinuousOn R (Set.uIcc (-L 0) (L 0)) :=
    fun x hx ↦ (hRdiff x hx).continuousAt.continuousWithinAt
  have hFR_cont :
      ContinuousOn (fun x ↦ F (R x) * Complex.ofReal (deriv R x)) (Set.uIcc (-L 0) (L 0)) :=
    (hPsi_cont.comp hR_cont (Set.mapsTo_image R _)).mul
      (Complex.continuous_ofReal.comp_continuousOn hR'_cont)
  have hInt_L :
      IntervalIntegrable (fun x ↦ F (R x) * Complex.ofReal (deriv R x)) volume (-L 0) (L 0) :=
    hFR_cont.intervalIntegrable
  have hR_img_sub : Set.uIcc (R (-L 0)) (R (L 0)) ⊆ R '' Set.uIcc (-L 0) (L 0) := by
    have hconn : IsConnected (R '' Set.uIcc (-L 0) (L 0)) :=
      (isConnected_Icc min_le_max).image R hR_cont
    have hle : R (-L 0) ≤ R (L 0) := by linarith
    rw [Set.uIcc_of_le hle]
    exact hconn.Icc_subset
      (Set.mem_image_of_mem R Set.left_mem_uIcc)
      (Set.mem_image_of_mem R Set.right_mem_uIcc)
  have hInt_R : IntervalIntegrable F volume (R (-L 0)) (R (L 0)) :=
    (hPsi_cont.mono hR_img_sub).intervalIntegrable
  have hsubC :
      (∫ x in (-L 0)..(L 0), F (R x) * Complex.ofReal (deriv R x)) =
        ∫ y in (R (-L 0))..(R (L 0)), F y := by
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
        ← Complex.reCLM.intervalIntegral_comp_comm hInt_L,
        ← Complex.reCLM.intervalIntegral_comp_comm hInt_R]
      simpa [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        using hsub_re
    · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply,
        ← Complex.imCLM.intervalIntegral_comp_comm hInt_L,
        ← Complex.imCLM.intervalIntegral_comp_comm hInt_R]
      simpa [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        using hsub_im
  rw [hRL, ← hsubC, ← intervalIntegral.integral_const_mul, fourierCoeffC_def,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
  have hRinvx : Rinv (R x) = x := hRinv x hx
  have hR'x : Complex.ofReal (deriv R x) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR'_ne x hx)
  simp only [F, fourierPsi_def, hRinvx]
  push_cast
  field_simp [hR'x]
  ring

end Papers.arxiv_2408_16483
