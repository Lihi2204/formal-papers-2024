module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Garcia-Sanchez, Ana Maria Mancho,
   Makrina Agaoglou, Stephen Wiggins, "New links between invariant dynamical structures and
   uncertainty quantification", arXiv:2401.14760 (v1), https://arxiv.org/abs/2401.14760v1, DOI:
   https://doi.org/10.1016/j.physd.2023.133826. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14760/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Forward and Backward Lagrangian Uncertainty Quantification

This module defines the dynamical-system, uncertainty-quantification, invariant-manifold, and
Lagrangian-descriptor objects introduced in García-Sánchez, Mancho, Agaoglou, and Wiggins,
*New links between invariant dynamical structures and uncertainty quantification*,
`arXiv:2401.14760v1` (`P25.tex`).

## Main declarations

- `Papers.arxiv_2401_14760.forwardUQ`: forward-time Lagrangian uncertainty measure
  $L_{UQ}(\mathbf{X}_0, t_0, \tau, p) = \sum_{i=1}^n |x_i(t_0 + \tau) - x_i^*|^p$.
- `Papers.arxiv_2401_14760.backwardUQ`: backward-time Lagrangian uncertainty measure
  $L_{BUQ}(\mathbf{X}_1, t_1, \tau, p) = \sum_{i=1}^n |x_i(t_1 - \tau) - x_i^*|^p$.
- `Papers.arxiv_2401_14760.backwardUQEucl`: Euclidean backward-time Lagrangian uncertainty
  measure $L_{BUQ}^{\mathrm{Eucl}}(\mathbf{X}_1, t_1, \tau) =
  (\sum_{i=1}^n |x_i(t_1 - \tau) - x_i^*|^2)^{1/2}$.
- `Papers.arxiv_2401_14760.saddleVectorField`, `Papers.arxiv_2401_14760.saddleFlow`,
  `Papers.arxiv_2401_14760.saddleStableManifold`,
  `Papers.arxiv_2401_14760.saddleUnstableManifold`: the linear hyperbolic saddle ODE
  $\dot{x} = \lambda x$, $\dot{y} = -\lambda y$ ($\lambda > 0$), its explicit flow, and its
  stable and unstable manifolds $W^s(0,0)$ and $W^u(0,0)$.
- `Papers.arxiv_2401_14760.saddleForwardUQ`, `Papers.arxiv_2401_14760.saddleBackwardUQ`:
  forward and backward uncertainty measures evaluated along trajectories of the linear saddle.
- `Papers.arxiv_2401_14760.sphericalSurfaceVelocity`: ocean surface longitude-latitude velocity
  field $(\dot{\lambda}, \dot{\phi}) = (u/(R\cos\phi), v/R)$.
- `Papers.arxiv_2401_14760.lagrangianDescriptor`,
  `Papers.arxiv_2401_14760.backwardLagrangianDescriptor`,
  `Papers.arxiv_2401_14760.forwardLagrangianDescriptor`: total, backward, and forward
  Lagrangian descriptors $M$, $M^{(b)}$, and $M^{(f)}$.

## Source correspondence

- `P25.tex` Eq. `\eqref{v(t)}`, `\eqref{eq:UQ1}`, `\eqref{eq:BUQ}`, `\eqref{eq:BUQ2}`,
  `\eqref{eq:saddle}`, `\eqref{v(t)s}`, `\eqref{eq:Mp_function}`, `\eqref{eq:split}`,
  `\eqref{eq:saddleap}`, `\eqref{eq:saddlesolution}`, `\eqref{manifold: stable saddle}`,
  `\eqref{manifold: unstable saddle}`, and `\eqref{LUQsaddle}`.

## Formalization Notes

- In `P25.tex` Eq. `\eqref{eq:BUQ}`, the side condition prints `${\bf X}_0\in \mathbb{R}^n$` for
  the argument ${\bf X}_1`; we evaluate at the trajectory state $\mathbf{x}(t_1 - \tau)$.
- In `P25.tex` Eq. `\eqref{eq:split}`, the Euclidean norm bars around $\mathbf{v}$ are omitted
  in display typography when splitting Eq. `\eqref{eq:Mp_function}`; we retain $\|\mathbf{v}\|$.
-/

public section

namespace Papers.arxiv_2401_14760

/-- Forward-time Lagrangian uncertainty quantification $L_{UQ}$ along a trajectory
`x : ℝ → Fin n → ℝ` relative to a target state `xStar : Fin n → ℝ`, evaluated over horizon `τ`
from initial time `t₀` with exponent `p`:
$$L_{UQ} = \sum_{i=1}^n |x_i(t_0 + \tau) - x_i^*|^p.$$ -/
noncomputable def forwardUQ {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ)
    (t₀ τ p : ℝ) : ℝ :=
  ∑ i : Fin n, |x (t₀ + τ) i - xStar i| ^ p

theorem forwardUQ_def {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ) (t₀ τ p : ℝ) :
    forwardUQ x xStar t₀ τ p = ∑ i : Fin n, |x (t₀ + τ) i - xStar i| ^ p := by
  unfold forwardUQ
  rfl

/-- Backward-time Lagrangian uncertainty quantification $L_{BUQ}$ along a trajectory
`x : ℝ → Fin n → ℝ` relative to a past target state `xStar : Fin n → ℝ`, evaluated backward
over horizon `τ` from observation time `t₁` with exponent `p`:
$$L_{BUQ} = \sum_{i=1}^n |x_i(t_1 - \tau) - x_i^*|^p.$$ -/
noncomputable def backwardUQ {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ)
    (t₁ τ p : ℝ) : ℝ :=
  ∑ i : Fin n, |x (t₁ - τ) i - xStar i| ^ p

theorem backwardUQ_def {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ) (t₁ τ p : ℝ) :
    backwardUQ x xStar t₁ τ p = ∑ i : Fin n, |x (t₁ - τ) i - xStar i| ^ p := by
  unfold backwardUQ
  rfl

/-- Euclidean backward-time Lagrangian uncertainty quantification $L_{BUQ}^{\mathrm{Eucl}}$
along a trajectory `x : ℝ → Fin n → ℝ` relative to a target state `xStar : Fin n → ℝ`:
$$L_{BUQ}^{\mathrm{Eucl}} = \left(\sum_{i=1}^n |x_i(t_1 - \tau) - x_i^*|^2\right)^{1/2}.$$ -/
noncomputable def backwardUQEucl {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ)
    (t₁ τ : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, |x (t₁ - τ) i - xStar i| ^ (2 : ℕ))

theorem backwardUQEucl_def {n : ℕ} (x : ℝ → Fin n → ℝ) (xStar : Fin n → ℝ) (t₁ τ : ℝ) :
    backwardUQEucl x xStar t₁ τ =
      Real.sqrt (∑ i : Fin n, |x (t₁ - τ) i - xStar i| ^ (2 : ℕ)) := by
  unfold backwardUQEucl
  rfl

/-- Planar autonomous linear hyperbolic saddle vector field $\mathbf{v}_\lambda(x, y) =
(\lambda x, -\lambda y)$. -/
def saddleVectorField (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lam * p.1, -lam * p.2)

@[simp]
theorem saddleVectorField_apply (lam x y : ℝ) :
    saddleVectorField lam (x, y) = (lam * x, -lam * y) := by
  unfold saddleVectorField
  rfl

/-- Explicit solution flow $\Phi_\lambda(x_1, y_1, t_1, t) =
(x_1 e^{\lambda(t - t_1)}, y_1 e^{-\lambda(t - t_1)})$ of the planar linear saddle system
passing through $(x_1, y_1)$ at time $t_1$. -/
noncomputable def saddleFlow (lam x₁ y₁ t₁ t : ℝ) : ℝ × ℝ :=
  (x₁ * Real.exp (lam * (t - t₁)), y₁ * Real.exp (-lam * (t - t₁)))

@[simp]
theorem saddleFlow_apply (lam x₁ y₁ t₁ t : ℝ) :
    saddleFlow lam x₁ y₁ t₁ t =
      (x₁ * Real.exp (lam * (t - t₁)), y₁ * Real.exp (-lam * (t - t₁))) := by
  unfold saddleFlow
  rfl

/-- Stable manifold $W^s(0,0) = \{(x, y) \in \mathbb{R}^2 \mid x = 0 \wedge y \neq 0\}$ of the
hyperbolic fixed point $(0,0)$ of the linear saddle system with $\lambda > 0$. -/
def saddleStableManifold : Set (ℝ × ℝ) :=
  {p | p.1 = 0 ∧ p.2 ≠ 0}

@[simp]
theorem mem_saddleStableManifold_iff (p : ℝ × ℝ) :
    p ∈ saddleStableManifold ↔ p.1 = 0 ∧ p.2 ≠ 0 := by
  unfold saddleStableManifold
  rfl

/-- Unstable manifold $W^u(0,0) = \{(x, y) \in \mathbb{R}^2 \mid x \neq 0 \wedge y = 0\}$ of the
hyperbolic fixed point $(0,0)$ of the linear saddle system with $\lambda > 0$. -/
def saddleUnstableManifold : Set (ℝ × ℝ) :=
  {p | p.1 ≠ 0 ∧ p.2 = 0}

@[simp]
theorem mem_saddleUnstableManifold_iff (p : ℝ × ℝ) :
    p ∈ saddleUnstableManifold ↔ p.1 ≠ 0 ∧ p.2 = 0 := by
  unfold saddleUnstableManifold
  rfl

/-- Forward uncertainty measure $L_{UQ}$ evaluated along the trajectory of `saddleVectorField lam`
starting at `(x₀, y₀)` at time `t₀` over horizon `τ` with target `(xStar, yStar)` and exponent
`p`. -/
noncomputable def saddleForwardUQ (lam x₀ y₀ xStar yStar t₀ τ p : ℝ) : ℝ :=
  forwardUQ
    (fun t (i : Fin 2) =>
      if i = (0 : Fin 2) then (saddleFlow lam x₀ y₀ t₀ t).1 else (saddleFlow lam x₀ y₀ t₀ t).2)
    (fun (i : Fin 2) => if i = (0 : Fin 2) then xStar else yStar)
    t₀ τ p

@[simp]
theorem saddleForwardUQ_apply (lam x₀ y₀ xStar yStar t₀ τ p : ℝ) :
    saddleForwardUQ lam x₀ y₀ xStar yStar t₀ τ p =
      |x₀ * Real.exp (lam * τ) - xStar| ^ p + |y₀ * Real.exp (-lam * τ) - yStar| ^ p := by
  unfold saddleForwardUQ
  rw [forwardUQ_def, Fin.sum_univ_two]
  simp

/-- Backward uncertainty measure $L_{BUQ}$ evaluated along the trajectory of
`saddleVectorField lam` passing through `(x₁, y₁)` at time `t₁` over backward horizon `τ`
with target `(xStar, yStar)` and exponent `p`. -/
noncomputable def saddleBackwardUQ (lam x₁ y₁ xStar yStar t₁ τ p : ℝ) : ℝ :=
  backwardUQ
    (fun t (i : Fin 2) =>
      if i = (0 : Fin 2) then (saddleFlow lam x₁ y₁ t₁ t).1 else (saddleFlow lam x₁ y₁ t₁ t).2)
    (fun (i : Fin 2) => if i = (0 : Fin 2) then xStar else yStar)
    t₁ τ p

@[simp]
theorem saddleBackwardUQ_apply (lam x₁ y₁ xStar yStar t₁ τ p : ℝ) :
    saddleBackwardUQ lam x₁ y₁ xStar yStar t₁ τ p =
      |x₁ * Real.exp (-lam * τ) - xStar| ^ p + |y₁ * Real.exp (lam * τ) - yStar| ^ p := by
  have h1 : t₁ - τ - t₁ = -τ := by ring
  unfold saddleBackwardUQ
  rw [backwardUQ_def, Fin.sum_univ_two]
  simp [h1]

/-- Ocean surface velocity field in longitude-latitude coordinates $(\lambda, \phi)$ on a sphere
of radius $R > 0$ driven by zonal velocity $u(\lambda, \phi, t)$ and meridional velocity
$v(\lambda, \phi, t)$:
$$\left(\frac{u(\lambda, \phi, t)}{R \cos\phi}, \frac{v(\lambda, \phi, t)}{R}\right).$$ -/
noncomputable def sphericalSurfaceVelocity (R : ℝ) (u v : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) (pos : ℝ × ℝ) : ℝ × ℝ :=
  (u pos.1 pos.2 t / (R * Real.cos pos.2), v pos.1 pos.2 t / R)

@[simp]
theorem sphericalSurfaceVelocity_apply (R : ℝ) (u v : ℝ → ℝ → ℝ → ℝ) (t lam phi : ℝ) :
    sphericalSurfaceVelocity R u v t (lam, phi) =
      (u lam phi t / (R * Real.cos phi), v lam phi t / R) := by
  unfold sphericalSurfaceVelocity
  rfl

/-- Backward-time Lagrangian descriptor $M^{(b)}(\mathbf{x}, t_0, \tau) =
\int_{t_0 - \tau}^{t_0} \|\mathbf{v}(\mathbf{x}(t), t)\| \, dt$ measuring Euclidean arclength
along a trajectory `x` driven by a time-dependent velocity field `v`. -/
noncomputable def backwardLagrangianDescriptor {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ τ : ℝ) : ℝ :=
  ∫ t in (t₀ - τ)..t₀, ‖v (x t) t‖

theorem backwardLagrangianDescriptor_def {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ τ : ℝ) :
    backwardLagrangianDescriptor x v t₀ τ = ∫ t in (t₀ - τ)..t₀, ‖v (x t) t‖ := by
  unfold backwardLagrangianDescriptor
  rfl

/-- Forward-time Lagrangian descriptor $M^{(f)}(\mathbf{x}, t_0, \tau) =
\int_{t_0}^{t_0 + \tau} \|\mathbf{v}(\mathbf{x}(t), t)\| \, dt$ measuring Euclidean arclength
along a trajectory `x` driven by a time-dependent velocity field `v`. -/
noncomputable def forwardLagrangianDescriptor {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ τ : ℝ) : ℝ :=
  ∫ t in t₀..(t₀ + τ), ‖v (x t) t‖

theorem forwardLagrangianDescriptor_def {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ τ : ℝ) :
    forwardLagrangianDescriptor x v t₀ τ = ∫ t in t₀..(t₀ + τ), ‖v (x t) t‖ := by
  unfold forwardLagrangianDescriptor
  rfl

/-- Total Lagrangian descriptor $M(\mathbf{x}, t_0, \tau) =
\int_{t_0 - \tau}^{t_0 + \tau} \|\mathbf{v}(\mathbf{x}(t), t)\| \, dt$ measuring Euclidean
arclength along a trajectory `x` over $[t_0 - \tau, t_0 + \tau]$. -/
noncomputable def lagrangianDescriptor {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ τ : ℝ) : ℝ :=
  ∫ t in (t₀ - τ)..(t₀ + τ), ‖v (x t) t‖

theorem lagrangianDescriptor_def {n : ℕ}
    (x : ℝ → EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (t₀ τ : ℝ) :
    lagrangianDescriptor x v t₀ τ = ∫ t in (t₀ - τ)..(t₀ + τ), ‖v (x t) t‖ := by
  unfold lagrangianDescriptor
  rfl

end Papers.arxiv_2401_14760
