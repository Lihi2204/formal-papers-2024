module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Herty, Kai Hinzmann, Siegfried
   Müller, and Ferdinand Thein, "Numerical Boundary Control of Multi-Dimensional Hyperbolic
   Equations", arXiv:2410.21890 (v1), https://arxiv.org/abs/2410.21890. Original paper copyright
   (c) 2024 Michael Herty, Kai Hinzmann, Siegfried Müller, and Ferdinand Thein, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Viscous Scalar Boundary Control Problem and Perturbed Lyapunov Decay

This module formalizes the continuous scalar advection-diffusion initial-boundary value problem on
a multi-dimensional axis-aligned box $\Omega = [\overline{\mathbf{a}}, \overline{\mathbf{b}}]
\subset \mathbb{R}^d$ and proves the perturbed exponential decay estimate for the exponentially
weighted $L^2$ Lyapunov functional under dissipative boundary feedback control.

## Main declarations

* `Papers.arxiv_2410_21890.boxDomain`: the closed axis-aligned rectangular domain
  $\Omega = \prod_{k=1}^d [\overline{a}_k, \overline{b}_k] \subset \mathbb{R}^d$.
* `Papers.arxiv_2410_21890.leftBoundaryFace`, `Papers.arxiv_2410_21890.rightBoundaryFace`: the
  coordinate boundary surfaces $x_k = \overline{a}_k$ and $x_k = \overline{b}_k$ of `boxDomain`.
* `Papers.arxiv_2410_21890.viscousInflowBoundaryFace`,
  `Papers.arxiv_2410_21890.viscousInflowBoundary`,
  `Papers.arxiv_2410_21890.outflowRegularFace`: the inflow Dirichlet faces $\Gamma^-_k$, their
  union $\Gamma^-$, and the smooth outflow facets $\Gamma^+_k$ on which the outer unit normal is
  uniquely defined.
* `Papers.arxiv_2410_21890.opposingRightPoint`: the opposing point
  $\mathbf{x}_R^k = \mathbf{x}_L^k + (\overline{b}_k - \overline{a}_k)\mathbf{e}_k$ on the right
  boundary face associated with a left-face point $\mathbf{x}_L^k$.
* `Papers.arxiv_2410_21890.literalOpposingRightPoint`: the literal shifted point
  $\mathbf{x}_L^k - (\overline{b}_k - \overline{a}_k)\mathbf{e}_k$ appearing in the preprint text.
* `Papers.arxiv_2410_21890.spatialPartial`, `Papers.arxiv_2410_21890.spatialSecondPartial`:
  first and pure second spatial partial derivatives $\partial_{x_k}$ and $\partial_{x_k, x_k}$.
* `Papers.arxiv_2410_21890.isViscousIBVPSolution`: classical solution predicate for the scalar
  advection-diffusion initial-boundary value problem with inflow Dirichlet control and outflow
  Neumann data.
* `Papers.arxiv_2410_21890.viscousLyapunov`: the exponentially weighted $L^2$ Lyapunov functional
  $L(t) = \int_{\Omega} w(t, \mathbf{x})^2 \exp(\mu(\mathbf{x}))\,d\mathbf{x}$.
* `Papers.arxiv_2410_21890.viscousResidual`: the diffusion residual
  $R(t; \overline{q}) = \int_{\Omega} 2\overline{q}\,w(t, \mathbf{x})\exp(\mu(\mathbf{x}))
  \Delta w(t, \mathbf{x})\,d\mathbf{x}$.
* `Papers.arxiv_2410_21890.viscousBoundaryFeedback`: dissipative inflow boundary feedback
  condition comparing opposing points on the left and right coordinate faces.
* `Papers.arxiv_2410_21890.hasDerivAt_viscousLyapunov_of_pde`,
  `Papers.arxiv_2410_21890.integral_advection_divergence_nonneg`,
  `Papers.arxiv_2410_21890.deriv_viscousLyapunov_le`: differentiation under the box integral,
  Gaussian divergence nonnegativity under inflow feedback, and differential Lyapunov inequality
  $\frac{d}{dt} L(t) \le -C_L L(t) + R(t; \overline{q})$.
* `Papers.arxiv_2410_21890.viscousLyapunov_le_of_pde`,
  `Papers.arxiv_2410_21890.viscousLyapunov_le_of_ibvp`: integrated Grönwall-type Lyapunov bound
  $L(t) \le \exp(-C_L t) L(0) + \int_0^t R(s; \overline{q}) \exp(-C_L (t - s))\,ds$.
* `Papers.arxiv_2410_21890.viscousResidual_zero`,
  `Papers.arxiv_2410_21890.viscousLyapunov_le_of_inviscid`: vanishing of $R(t; 0)$ and recovery of
  pure exponential decay when $\overline{q} = 0$.
* `Papers.arxiv_2410_21890.exists_viscous_ibvp_witness`: non-degenerate intended-domain
  inhabitation witness satisfying all viscous IBVP, weight, and feedback hypotheses with $L(0) > 0$
  and $R(0; \overline{q}) > 0$.
* `Papers.arxiv_2410_21890.not_viscousLyapunov_le_of_literalOpposingRightPoint`: counterexample
  showing that using the literal minus sign $\mathbf{x}_R^k = \mathbf{x}_L^k -
  (\overline{b}_k - \overline{a}_k)\mathbf{e}_k$ refutes the Lyapunov decay bound under all
  standing assumptions.

## Source correspondence

Formalizes Section 2.1 (`\label{subsec:ControlProblemViscous}`, lines 403–558) of
`arXiv:2410.21890v1`:

* Problem (`\label{prob:IBVP-Diff}`, eqs. `\label{eq:IBVP-Diff}`):
  `Papers.arxiv_2410_21890.isViscousIBVPSolution`.
* Equation `\label{eq:1D_cont_Lyapunov}`: `Papers.arxiv_2410_21890.viscousLyapunov`.
* Equation `\label{eq:1D_Bed_mu_diffusion}`: weight condition hypothesis in
  `Papers.arxiv_2410_21890.viscousLyapunov_le_of_pde` and
  `Papers.arxiv_2410_21890.viscousLyapunov_le_of_ibvp`.
* Equation `\label{eq:1D_Bed_u_diffusion}`: `Papers.arxiv_2410_21890.viscousBoundaryFeedback`.
* Lemma 2.5 (`\label{la:decay_pde_with_diffusion}`, eqs. `\label{eq:Proof1D_diff_dL}`):
  `Papers.arxiv_2410_21890.hasDerivAt_viscousLyapunov_of_pde`,
  `Papers.arxiv_2410_21890.integral_advection_divergence_nonneg`,
  `Papers.arxiv_2410_21890.deriv_viscousLyapunov_le`,
  `Papers.arxiv_2410_21890.viscousLyapunov_le_of_pde`, and
  `Papers.arxiv_2410_21890.viscousLyapunov_le_of_ibvp`.
* Remark 2.6 (lines 547–557): `Papers.arxiv_2410_21890.viscousResidual_zero` and
  `Papers.arxiv_2410_21890.viscousLyapunov_le_of_inviscid`.

## Formalization Notes

In `arXiv:2410.21890v1`, Section 2.1, Lemma 2.5, line 477 writes the opposing right-boundary point
as $\mathbf{x}_R^k = \mathbf{x}_L^k - (\overline{b}_k - \overline{a}_k)\mathbf{e}_k$ for
$\mathbf{x}_L^k$ on the left boundary $x_k = \overline{a}_k$. Because $\overline{b}_k >
\overline{a}_k$, subtracting $(\overline{b}_k - \overline{a}_k)\mathbf{e}_k$ moves outside $\Omega$
to coordinate $2\overline{a}_k - \overline{b}_k$ rather than to the right boundary $x_k =
\overline{b}_k$ used in the Gaussian divergence step (lines 512–525). With the literal minus sign,
the constant function $w(t, x) = 1$ on $[0, 1]$ with $a_1 = 1$, $\overline{q} = 1$, $C_L = 1$, and
$\mu(x) = -x_1$ satisfies all standing assumptions and the literal feedback inequality $1 \le e$,
yet $L(t) = L(0) > 0$ and $R(t; 1) = 0$ violate the claimed decay bound for all $t > 0$
(`Papers.arxiv_2410_21890.not_viscousLyapunov_le_of_literalOpposingRightPoint`). Replacing $-$
by $+$ in `Papers.arxiv_2410_21890.opposingRightPoint` repairs the statement and matches the
proof.
-/

@[expose] public section

namespace Papers.arxiv_2410_21890

open MeasureTheory Set Filter Finset
open scoped Topology intervalIntegral ContDiff

section Geometry

variable {d : ℕ}

/-- The closed axis-aligned rectangular domain
$\Omega = \prod_{k=1}^d [\overline{a}_k, \overline{b}_k] \subset \mathbb{R}^d$. -/
def boxDomain (aBar bBar : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k ↦ Set.Icc (aBar k) (bBar k)

theorem boxDomain_def (aBar bBar : Fin d → ℝ) :
    boxDomain aBar bBar = Set.pi Set.univ fun k ↦ Set.Icc (aBar k) (bBar k) :=
  rfl

@[simp]
theorem mem_boxDomain {aBar bBar x : Fin d → ℝ} :
    x ∈ boxDomain aBar bBar ↔ ∀ k, x k ∈ Set.Icc (aBar k) (bBar k) := by
  simp only [boxDomain, Set.mem_univ_pi]

/-- `boxDomain aBar bBar` agrees with the pointwise interval `Set.Icc aBar bBar`. -/
theorem boxDomain_eq_Icc (aBar bBar : Fin d → ℝ) :
    boxDomain aBar bBar = Set.Icc aBar bBar := by
  simp [boxDomain]

/-- The left coordinate boundary face $\{x \in \Omega \mid x_k = \overline{a}_k\}$. -/
def leftBoundaryFace (aBar bBar : Fin d → ℝ) (k : Fin d) : Set (Fin d → ℝ) :=
  {x ∈ boxDomain aBar bBar | x k = aBar k}

theorem leftBoundaryFace_def (aBar bBar : Fin d → ℝ) (k : Fin d) :
    leftBoundaryFace aBar bBar k = {x ∈ boxDomain aBar bBar | x k = aBar k} :=
  rfl

@[simp]
theorem mem_leftBoundaryFace {aBar bBar : Fin d → ℝ} {k : Fin d} {x : Fin d → ℝ} :
    x ∈ leftBoundaryFace aBar bBar k ↔ x ∈ boxDomain aBar bBar ∧ x k = aBar k :=
  Iff.rfl

/-- The right coordinate boundary face $\{x \in \Omega \mid x_k = \overline{b}_k\}$. -/
def rightBoundaryFace (aBar bBar : Fin d → ℝ) (k : Fin d) : Set (Fin d → ℝ) :=
  {x ∈ boxDomain aBar bBar | x k = bBar k}

theorem rightBoundaryFace_def (aBar bBar : Fin d → ℝ) (k : Fin d) :
    rightBoundaryFace aBar bBar k = {x ∈ boxDomain aBar bBar | x k = bBar k} :=
  rfl

@[simp]
theorem mem_rightBoundaryFace {aBar bBar : Fin d → ℝ} {k : Fin d} {x : Fin d → ℝ} :
    x ∈ rightBoundaryFace aBar bBar k ↔ x ∈ boxDomain aBar bBar ∧ x k = bBar k :=
  Iff.rfl

/-- The inflow boundary face in coordinate direction `k`: the left face when `0 < a k`, the right
face when `a k < 0`, and empty when `a k = 0`. -/
noncomputable def viscousInflowBoundaryFace (aBar bBar a : Fin d → ℝ) (k : Fin d) :
    Set (Fin d → ℝ) :=
  if 0 < a k then leftBoundaryFace aBar bBar k
  else if a k < 0 then rightBoundaryFace aBar bBar k
  else ∅

theorem viscousInflowBoundaryFace_def (aBar bBar a : Fin d → ℝ) (k : Fin d) :
    viscousInflowBoundaryFace aBar bBar a k =
      if 0 < a k then leftBoundaryFace aBar bBar k
      else if a k < 0 then rightBoundaryFace aBar bBar k
      else ∅ :=
  rfl

/-- When `0 < a k`, the `k`-th inflow boundary face is `leftBoundaryFace`. -/
theorem viscousInflowBoundaryFace_of_pos {aBar bBar a : Fin d → ℝ} {k : Fin d} (ha : 0 < a k) :
    viscousInflowBoundaryFace aBar bBar a k = leftBoundaryFace aBar bBar k := by
  simp [viscousInflowBoundaryFace, ha]

/-- When `a k < 0`, the `k`-th inflow boundary face is `rightBoundaryFace`. -/
theorem viscousInflowBoundaryFace_of_neg {aBar bBar a : Fin d → ℝ} {k : Fin d} (ha : a k < 0) :
    viscousInflowBoundaryFace aBar bBar a k = rightBoundaryFace aBar bBar k := by
  simp [viscousInflowBoundaryFace, not_lt.mpr ha.le, ha]

/-- The inflow boundary $\Gamma^- = \bigcup_{k=1}^d \Gamma^-_k$ of `boxDomain`. -/
noncomputable def viscousInflowBoundary (aBar bBar a : Fin d → ℝ) : Set (Fin d → ℝ) :=
  ⋃ k : Fin d, viscousInflowBoundaryFace aBar bBar a k

theorem viscousInflowBoundary_def (aBar bBar a : Fin d → ℝ) :
    viscousInflowBoundary aBar bBar a = ⋃ k : Fin d, viscousInflowBoundaryFace aBar bBar a k :=
  rfl

@[simp]
theorem mem_viscousInflowBoundary {aBar bBar a : Fin d → ℝ} {x : Fin d → ℝ} :
    x ∈ viscousInflowBoundary aBar bBar a ↔
      ∃ k : Fin d, x ∈ viscousInflowBoundaryFace aBar bBar a k :=
  Set.mem_iUnion

/-- The smooth outflow facet in coordinate direction `k`, consisting of interior points of the
right face when `0 < a k` and interior points of the left face when `a k < 0`. -/
noncomputable def outflowRegularFace (aBar bBar a : Fin d → ℝ) (k : Fin d) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ |
    x ∈ (if 0 < a k then rightBoundaryFace aBar bBar k
          else if a k < 0 then leftBoundaryFace aBar bBar k
          else ∅) ∧
      ∀ j, j ≠ k → x j ∈ Set.Ioo (aBar j) (bBar j)}

theorem outflowRegularFace_def (aBar bBar a : Fin d → ℝ) (k : Fin d) :
    outflowRegularFace aBar bBar a k =
      {x : Fin d → ℝ |
        x ∈ (if 0 < a k then rightBoundaryFace aBar bBar k
              else if a k < 0 then leftBoundaryFace aBar bBar k
              else ∅) ∧
          ∀ j, j ≠ k → x j ∈ Set.Ioo (aBar j) (bBar j)} :=
  rfl

/-- The opposing point $\mathbf{x}_R^k = \mathbf{x}_L^k + (\overline{b}_k - \overline{a}_k)
\mathbf{e}_k$ on the right boundary face corresponding to a left-face point $\mathbf{x}_L^k$. -/
noncomputable def opposingRightPoint (aBar bBar : Fin d → ℝ) (k : Fin d)
    (xL : Fin d → ℝ) : Fin d → ℝ :=
  xL + (bBar k - aBar k) • Pi.single k (1 : ℝ)

theorem opposingRightPoint_def (aBar bBar : Fin d → ℝ) (k : Fin d) (xL : Fin d → ℝ) :
    opposingRightPoint aBar bBar k xL = xL + (bBar k - aBar k) • Pi.single k (1 : ℝ) :=
  rfl

@[simp]
theorem opposingRightPoint_apply_same (aBar bBar : Fin d → ℝ) (k : Fin d)
    {xL : Fin d → ℝ} (hxL : xL k = aBar k) :
    opposingRightPoint aBar bBar k xL k = bBar k := by
  simp [opposingRightPoint, hxL]

@[simp]
theorem opposingRightPoint_apply_ne (aBar bBar : Fin d → ℝ) {k j : Fin d}
    (xL : Fin d → ℝ) (hjk : j ≠ k) :
    opposingRightPoint aBar bBar k xL j = xL j := by
  simp [opposingRightPoint, Pi.single_eq_of_ne hjk]

/-- When `xL` lies on the `k`-th left boundary face of a valid box, `opposingRightPoint` lies on
the `k`-th right boundary face. -/
theorem opposingRightPoint_mem_rightBoundaryFace {aBar bBar : Fin d → ℝ}
    (hab : ∀ j, aBar j ≤ bBar j) {k : Fin d} {xL : Fin d → ℝ}
    (hxL : xL ∈ leftBoundaryFace aBar bBar k) :
    opposingRightPoint aBar bBar k xL ∈ rightBoundaryFace aBar bBar k := by
  refine ⟨mem_boxDomain.mpr fun j ↦ ?_, opposingRightPoint_apply_same aBar bBar k hxL.2⟩
  by_cases hjk : j = k
  · subst hjk
    simp [hxL.2, hab j]
  · rw [opposingRightPoint_apply_ne aBar bBar xL hjk]
    exact mem_boxDomain.mp hxL.1 j

/-- The literal point $\mathbf{x}_L^k - (\overline{b}_k - \overline{a}_k)\mathbf{e}_k$ with a
minus sign, which shifts a left-face point outside `boxDomain` whenever `aBar k < bBar k`. -/
noncomputable def literalOpposingRightPoint (aBar bBar : Fin d → ℝ) (k : Fin d)
    (xL : Fin d → ℝ) : Fin d → ℝ :=
  xL - (bBar k - aBar k) • Pi.single k (1 : ℝ)

theorem literalOpposingRightPoint_def (aBar bBar : Fin d → ℝ) (k : Fin d) (xL : Fin d → ℝ) :
    literalOpposingRightPoint aBar bBar k xL = xL - (bBar k - aBar k) • Pi.single k (1 : ℝ) :=
  rfl

/-- For any non-degenerate coordinate interval `aBar k < bBar k`, `literalOpposingRightPoint`
maps every point on `leftBoundaryFace aBar bBar k` strictly outside `boxDomain aBar bBar`. -/
theorem literalOpposingRightPoint_notMem_boxDomain {aBar bBar : Fin d → ℝ} {k : Fin d}
    (hk : aBar k < bBar k) {xL : Fin d → ℝ} (hxL : xL ∈ leftBoundaryFace aBar bBar k) :
    literalOpposingRightPoint aBar bBar k xL ∉ boxDomain aBar bBar := by
  intro hmem
  have hk_mem := (mem_boxDomain.mp hmem k).1
  have hval : literalOpposingRightPoint aBar bBar k xL k = 2 * aBar k - bBar k := by
    simp [literalOpposingRightPoint, hxL.2]
    ring
  rw [hval] at hk_mem
  linarith

end Geometry

section OperatorsAndProblem

variable {d : ℕ}

/-- The first spatial partial derivative $\partial_{x_k} \varphi(\mathbf{x})$ in coordinate
direction `k`, defined via the Fréchet derivative evaluated along `Pi.single k 1`. -/
noncomputable def spatialPartial (k : Fin d) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ φ x (Pi.single k 1)

theorem spatialPartial_def (k : Fin d) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    spatialPartial k φ x = fderiv ℝ φ x (Pi.single k 1) :=
  rfl

/-- The pure second spatial partial derivative $\partial_{x_k, x_k} \varphi(\mathbf{x})$ in
coordinate direction `k`. -/
noncomputable def spatialSecondPartial (k : Fin d) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  spatialPartial k (spatialPartial k φ) x

theorem spatialSecondPartial_def (k : Fin d) (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    spatialSecondPartial k φ x = spatialPartial k (spatialPartial k φ) x :=
  rfl

@[simp]
theorem spatialPartial_const (k : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    spatialPartial k (fun _ ↦ c) x = 0 := by
  simp [spatialPartial]

@[simp]
theorem spatialSecondPartial_const (k : Fin d) (c : ℝ) (x : Fin d → ℝ) :
    spatialSecondPartial k (fun _ ↦ c) x = 0 := by
  have h : spatialPartial k (fun _ : Fin d → ℝ ↦ c) = fun _ ↦ 0 :=
    funext (spatialPartial_const k c)
  simp [spatialSecondPartial, h]

/-- Classical solution predicate for the scalar advection-diffusion initial-boundary value problem
on $[0, T) \times \Omega$ with advection vector `a` (`∀ k, a k ≠ 0`), positive viscosity
`0 < qBar`, initial data `w0` on `boxDomain`, Dirichlet control `u` on `viscousInflowBoundary`,
and outer normal derivative data `wbn` on `outflowRegularFace`. -/
def isViscousIBVPSolution (aBar bBar a : Fin d → ℝ) (qBar T : ℝ)
    (w0 : (Fin d → ℝ) → ℝ) (u wbn w : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ k, aBar k < bBar k) ∧
    (∀ k, a k ≠ 0) ∧
    0 < qBar ∧
    (∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      deriv (w · x) t + ∑ k : Fin d, a k * spatialPartial k (w t) x =
        qBar * ∑ k : Fin d, spatialSecondPartial k (w t) x) ∧
    (∀ x ∈ boxDomain aBar bBar, w 0 x = w0 x) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ x ∈ viscousInflowBoundary aBar bBar a, w t x = u t x) ∧
    (∀ t ∈ Set.Ico 0 T, ∀ k : Fin d, ∀ x ∈ outflowRegularFace aBar bBar a k,
      (if 0 < a k then spatialPartial k (w t) x else -spatialPartial k (w t) x) = wbn t x)

theorem isViscousIBVPSolution_def (aBar bBar a : Fin d → ℝ) (qBar T : ℝ)
    (w0 : (Fin d → ℝ) → ℝ) (u wbn w : ℝ → (Fin d → ℝ) → ℝ) :
    isViscousIBVPSolution aBar bBar a qBar T w0 u wbn w ↔
      (∀ k, aBar k < bBar k) ∧
        (∀ k, a k ≠ 0) ∧
        0 < qBar ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
          deriv (w · x) t + ∑ k : Fin d, a k * spatialPartial k (w t) x =
            qBar * ∑ k : Fin d, spatialSecondPartial k (w t) x) ∧
        (∀ x ∈ boxDomain aBar bBar, w 0 x = w0 x) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ x ∈ viscousInflowBoundary aBar bBar a, w t x = u t x) ∧
        (∀ t ∈ Set.Ico 0 T, ∀ k : Fin d, ∀ x ∈ outflowRegularFace aBar bBar a k,
          (if 0 < a k then spatialPartial k (w t) x else -spatialPartial k (w t) x) = wbn t x) :=
  Iff.rfl

/-- The exponentially weighted $L^2$ Lyapunov functional
$L(t) = \int_{\Omega} w(t, \mathbf{x})^2 \exp(\mu(\mathbf{x}))\,d\mathbf{x}$. -/
noncomputable def viscousLyapunov (aBar bBar : Fin d → ℝ) (μ : (Fin d → ℝ) → ℝ)
    (w : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in boxDomain aBar bBar, w t x ^ 2 * Real.exp (μ x)

theorem viscousLyapunov_def (aBar bBar : Fin d → ℝ) (μ : (Fin d → ℝ) → ℝ)
    (w : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) :
    viscousLyapunov aBar bBar μ w t =
      ∫ x in boxDomain aBar bBar, w t x ^ 2 * Real.exp (μ x) :=
  rfl

/-- The diffusion residual functional
$R(t; \overline{q}) = \int_{\Omega} 2\overline{q}\,w(t, \mathbf{x})\exp(\mu(\mathbf{x}))
\sum_{k=1}^d \partial_{x_k, x_k} w(t, \mathbf{x})\,d\mathbf{x}$. -/
noncomputable def viscousResidual (aBar bBar : Fin d → ℝ) (μ : (Fin d → ℝ) → ℝ)
    (w : ℝ → (Fin d → ℝ) → ℝ) (qBar t : ℝ) : ℝ :=
  ∫ x in boxDomain aBar bBar,
    2 * qBar * w t x * Real.exp (μ x) * ∑ k : Fin d, spatialSecondPartial k (w t) x

theorem viscousResidual_def (aBar bBar : Fin d → ℝ) (μ : (Fin d → ℝ) → ℝ)
    (w : ℝ → (Fin d → ℝ) → ℝ) (qBar t : ℝ) :
    viscousResidual aBar bBar μ w qBar t =
      ∫ x in boxDomain aBar bBar,
        2 * qBar * w t x * Real.exp (μ x) * ∑ k : Fin d, spatialSecondPartial k (w t) x :=
  rfl

/-- When the viscosity coefficient vanishes (`qBar = 0`), the diffusion residual `viscousResidual`
is identically zero. -/
@[simp]
theorem viscousResidual_zero (aBar bBar : Fin d → ℝ) (μ : (Fin d → ℝ) → ℝ)
    (w : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) :
    viscousResidual aBar bBar μ w 0 t = 0 := by
  simp [viscousResidual]

/-- Dissipative inflow boundary feedback condition comparing each left-face point `xL` against its
opposing right-face point `opposingRightPoint aBar bBar k xL`. -/
def viscousBoundaryFeedback (aBar bBar a : Fin d → ℝ) (T : ℝ)
    (μ : (Fin d → ℝ) → ℝ) (u w : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Set.Ico 0 T, ∀ k : Fin d, ∀ xL ∈ leftBoundaryFace aBar bBar k,
    let xR := opposingRightPoint aBar bBar k xL
    (0 < a k → u t xL ^ 2 * Real.exp (μ xL) ≤ w t xR ^ 2 * Real.exp (μ xR)) ∧
      (a k < 0 → u t xR ^ 2 * Real.exp (μ xR) ≤ w t xL ^ 2 * Real.exp (μ xL))

theorem viscousBoundaryFeedback_def (aBar bBar a : Fin d → ℝ) (T : ℝ)
    (μ : (Fin d → ℝ) → ℝ) (u w : ℝ → (Fin d → ℝ) → ℝ) :
    viscousBoundaryFeedback aBar bBar a T μ u w ↔
      ∀ t ∈ Set.Ico 0 T, ∀ k : Fin d, ∀ xL ∈ leftBoundaryFace aBar bBar k,
        let xR := opposingRightPoint aBar bBar k xL
        (0 < a k → u t xL ^ 2 * Real.exp (μ xL) ≤ w t xR ^ 2 * Real.exp (μ xR)) ∧
          (a k < 0 → u t xR ^ 2 * Real.exp (μ xR) ≤ w t xL ^ 2 * Real.exp (μ xL)) :=
  Iff.rfl

/-- Literal boundary feedback condition formed with the minus-sign point
`literalOpposingRightPoint aBar bBar k xL`. -/
def literalViscousBoundaryFeedback (aBar bBar a : Fin d → ℝ) (T : ℝ)
    (μ : (Fin d → ℝ) → ℝ) (u w : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Set.Ico 0 T, ∀ k : Fin d, ∀ xL ∈ leftBoundaryFace aBar bBar k,
    let xR := literalOpposingRightPoint aBar bBar k xL
    (0 < a k → u t xL ^ 2 * Real.exp (μ xL) ≤ w t xR ^ 2 * Real.exp (μ xR)) ∧
      (a k < 0 → u t xR ^ 2 * Real.exp (μ xR) ≤ w t xL ^ 2 * Real.exp (μ xL))

theorem literalViscousBoundaryFeedback_def (aBar bBar a : Fin d → ℝ) (T : ℝ)
    (μ : (Fin d → ℝ) → ℝ) (u w : ℝ → (Fin d → ℝ) → ℝ) :
    literalViscousBoundaryFeedback aBar bBar a T μ u w ↔
      ∀ t ∈ Set.Ico 0 T, ∀ k : Fin d, ∀ xL ∈ leftBoundaryFace aBar bBar k,
        let xR := literalOpposingRightPoint aBar bBar k xL
        (0 < a k → u t xL ^ 2 * Real.exp (μ xL) ≤ w t xR ^ 2 * Real.exp (μ xR)) ∧
          (a k < 0 → u t xR ^ 2 * Real.exp (μ xR) ≤ w t xL ^ 2 * Real.exp (μ xL)) :=
  Iff.rfl

end OperatorsAndProblem

section DecayProof

variable {d : ℕ}

private theorem isCompact_boxDomain (aBar bBar : Fin d → ℝ) :
    IsCompact (boxDomain aBar bBar) := by
  rw [boxDomain_eq_Icc]
  exact isCompact_Icc

private theorem measurableSet_boxDomain (aBar bBar : Fin d → ℝ) :
    MeasurableSet (boxDomain aBar bBar) := by
  rw [boxDomain_eq_Icc]
  exact measurableSet_Icc

private theorem volume_boxDomain_ne_top (aBar bBar : Fin d → ℝ) :
    volume (boxDomain aBar bBar) ≠ ⊤ :=
  (isCompact_boxDomain aBar bBar).measure_lt_top.ne

private theorem insertNth_lower_mem_leftBoundaryFace {n : ℕ} {aBar bBar : Fin (n + 1) → ℝ}
    (hab : ∀ k, aBar k ≤ bBar k) (i : Fin (n + 1)) {y : Fin n → ℝ}
    (hy : y ∈ Set.Icc (aBar ∘ i.succAbove) (bBar ∘ i.succAbove)) :
    i.insertNth (α := fun _ ↦ ℝ) (aBar i) y ∈ leftBoundaryFace aBar bBar i := by
  refine ⟨mem_boxDomain.mpr fun j ↦ ?_, by simp⟩
  by_cases hji : j = i
  · subst hji
    simp [hab j]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
    simpa [Fin.insertNth_apply_succAbove] using ⟨hy.1 m, hy.2 m⟩

private theorem opposingRightPoint_insertNth_lower {n : ℕ} (aBar bBar : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (y : Fin n → ℝ) :
    opposingRightPoint aBar bBar i (i.insertNth (α := fun _ ↦ ℝ) (aBar i) y) =
      i.insertNth (α := fun _ ↦ ℝ) (bBar i) y := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [opposingRightPoint]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
    simp [opposingRightPoint]

private theorem continuous_insertNth_const {n : ℕ} (k : Fin (n + 1)) (c : ℝ) :
    Continuous (k.insertNth (α := fun _ ↦ ℝ) c) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simpa using continuous_const
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hjk
    simpa [Fin.insertNth_apply_succAbove] using continuous_apply m

private theorem spatialPartial_mul {φ ψ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (k : Fin d)
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    spatialPartial k (fun y ↦ φ y * ψ y) x =
      φ x * spatialPartial k ψ x + spatialPartial k φ x * ψ x := by
  have h := (hφ.hasFDerivAt.fun_mul hψ.hasFDerivAt).fderiv
  have happ := DFunLike.congr_fun h (Pi.single k 1)
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at happ
  rw [spatialPartial, spatialPartial, spatialPartial, happ]
  ring

private theorem spatialPartial_sq {φ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (k : Fin d)
    (hφ : DifferentiableAt ℝ φ x) :
    spatialPartial k (fun y ↦ φ y ^ 2) x = 2 * φ x * spatialPartial k φ x := by
  have h : (fun y ↦ φ y ^ 2) = fun y ↦ φ y * φ y := by ext y; ring
  rw [h, spatialPartial_mul k hφ hφ]
  ring

private theorem spatialPartial_exp {μ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (k : Fin d)
    (hμ : DifferentiableAt ℝ μ x) :
    spatialPartial k (fun y ↦ Real.exp (μ y)) x = Real.exp (μ x) * spatialPartial k μ x := by
  have h := hμ.hasFDerivAt.exp.fderiv
  simpa [spatialPartial, mul_comm] using DFunLike.congr_fun h (Pi.single k 1)

private theorem spatialPartial_const_mul {φ : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (c : ℝ) (k : Fin d) (hφ : DifferentiableAt ℝ φ x) :
    spatialPartial k (fun y ↦ c * φ y) x = c * spatialPartial k φ x := by
  have h := (hφ.hasFDerivAt.const_mul c).fderiv
  have happ := DFunLike.congr_fun h (Pi.single k 1)
  simpa [spatialPartial] using happ

private theorem advection_product_identity {a : Fin d → ℝ} {φ μ : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hφ : DifferentiableAt ℝ φ x) (hμ : DifferentiableAt ℝ μ x) :
    2 * φ x * Real.exp (μ x) * (∑ k : Fin d, a k * spatialPartial k φ x) =
      (∑ k : Fin d, spatialPartial k (fun y ↦ a k * (φ y ^ 2 * Real.exp (μ y))) x) -
        φ x ^ 2 * Real.exp (μ x) * (∑ k : Fin d, a k * spatialPartial k μ x) := by
  have hsq : DifferentiableAt ℝ (fun y ↦ φ y ^ 2) x := by
    convert hφ.fun_mul hφ using 1
    ext y
    simp [sq]
  have hexp : DifferentiableAt ℝ (fun y ↦ Real.exp (μ y)) x := hμ.exp
  have hterm : ∀ k : Fin d,
      spatialPartial k (fun y ↦ a k * (φ y ^ 2 * Real.exp (μ y))) x =
        2 * φ x * Real.exp (μ x) * (a k * spatialPartial k φ x) +
          φ x ^ 2 * Real.exp (μ x) * (a k * spatialPartial k μ x) := by
    intro k
    rw [spatialPartial_const_mul (a k) k (hsq.fun_mul hexp), spatialPartial_mul k hsq hexp,
      spatialPartial_sq k hφ, spatialPartial_exp k hμ]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem open_nhd_of_contDiffAt_w {T : ℝ} {aBar bBar : Fin d → ℝ}
    {w : ℝ → (Fin d → ℝ) → ℝ}
    (hw : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      ContDiffAt ℝ 2 (Function.uncurry w) (t, x)) :
    ∃ U : Set (ℝ × (Fin d → ℝ)), IsOpen U ∧
      Set.Ico 0 T ×ˢ boxDomain aBar bBar ⊆ U ∧
      ContDiffOn ℝ 2 (Function.uncurry w) U := by
  let U : Set (ℝ × (Fin d → ℝ)) := {p | ContDiffAt ℝ 2 (Function.uncurry w) p}
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp ↦ hp.eventually (by simp)
  exact ⟨U, hU_open, fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hw t ht x hx, hU_open.contDiffOn_iff.mpr fun _ hp ↦ hp⟩

private theorem open_nhd_of_contDiffAt_one {aBar bBar : Fin d → ℝ} {φ : (Fin d → ℝ) → ℝ}
    (hφ : ∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 φ x) :
    ∃ V : Set (Fin d → ℝ), IsOpen V ∧ boxDomain aBar bBar ⊆ V ∧ ContDiffOn ℝ 1 φ V := by
  let V : Set (Fin d → ℝ) := {x | ContDiffAt ℝ 1 φ x}
  have hV_open : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx ↦ hx.eventually (by simp)
  exact ⟨V, hV_open, fun x hx ↦ hφ x hx, hV_open.contDiffOn_iff.mpr fun _ hx ↦ hx⟩

private theorem continuousOn_spatialSecondPartial_uncurry {U : Set (ℝ × (Fin d → ℝ))}
    (hU_open : IsOpen U) {w : ℝ → (Fin d → ℝ) → ℝ}
    (hwU : ContDiffOn ℝ 2 (Function.uncurry w) U) (k : Fin d) :
    ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ spatialSecondPartial k (w p.1) p.2) U := by
  let v : ℝ × (Fin d → ℝ) := (0, Pi.single k 1)
  let ev : ((ℝ × (Fin d → ℝ)) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  let g1 : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ ev (fderiv ℝ (Function.uncurry w) p)
  have hg1_cd : ContDiffOn ℝ 1 g1 U :=
    ev.contDiff.comp_contDiffOn (hwU.fderiv_of_isOpen hU_open (m := 1) (by norm_num))
  let g2 : ℝ × (Fin d → ℝ) → ℝ := fun p ↦ ev (fderiv ℝ g1 p)
  have hg2_cont : ContinuousOn g2 U :=
    ev.continuous.comp_continuousOn (hg1_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl)
  refine hg2_cont.congr ?_
  rintro ⟨t, x⟩ htx
  have hinr (y : Fin d → ℝ) :=
    (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y)
  have h1_eq : spatialPartial k (w t) =ᶠ[𝓝 x] fun y ↦ g1 (t, y) := by
    have hmem : (fun y ↦ (t, y)) ⁻¹' U ∈ 𝓝 x :=
      ((continuous_const.prodMk continuous_id).continuousAt).preimage_mem_nhds
        (hU_open.mem_nhds htx)
    filter_upwards [hmem] with y hy
    have hdiff : DifferentiableAt ℝ (Function.uncurry w) (t, y) :=
      (hwU.contDiffAt (hU_open.mem_nhds hy)).differentiableAt (by simp)
    have hcomp := (hdiff.hasFDerivAt.comp y (hinr y)).fderiv
    have happ := DFunLike.congr_fun hcomp (Pi.single k 1)
    have hfun : Function.uncurry w ∘ (fun z ↦ (t, z)) = w t := rfl
    rw [hfun] at happ
    simpa [spatialPartial, g1, ev, v] using happ
  have hdiff_g1 : DifferentiableAt ℝ g1 (t, x) :=
    (hg1_cd.contDiffAt (hU_open.mem_nhds htx)).differentiableAt (by simp)
  have hcomp2 := (hdiff_g1.hasFDerivAt.comp x (hinr x)).fderiv
  have happ2 := DFunLike.congr_fun hcomp2 (Pi.single k 1)
  have hgfun : g1 ∘ (fun z ↦ (t, z)) = fun y ↦ g1 (t, y) := rfl
  rw [hgfun] at happ2
  calc
    spatialSecondPartial k (w t) x
        = fderiv ℝ (fun y ↦ g1 (t, y)) x (Pi.single k 1) := by
          rw [spatialSecondPartial, spatialPartial, h1_eq.fderiv_eq]
    _ = g2 (t, x) := by
          simpa [g2, ev, v] using happ2

private theorem continuousOn_viscousResidual {T : ℝ} {aBar bBar : Fin d → ℝ}
    {μ : (Fin d → ℝ) → ℝ} {w : ℝ → (Fin d → ℝ) → ℝ} (qBar : ℝ)
    (hw : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      ContDiffAt ℝ 2 (Function.uncurry w) (t, x))
    (hμ : ∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 μ x) :
    ContinuousOn (viscousResidual aBar bBar μ w qBar) (Set.Ico 0 T) := by
  obtain ⟨U, hU_open, hU_sub, hwU⟩ := open_nhd_of_contDiffAt_w hw
  obtain ⟨V, _, hV_sub, hμV⟩ := open_nhd_of_contDiffAt_one hμ
  intro t₀ ht₀
  apply ContinuousAt.continuousWithinAt
  have hsub_t₀ : ({t₀} : Set ℝ) ×ˢ boxDomain aBar bBar ⊆ U := by
    rintro ⟨t, x⟩ ⟨rfl, hx⟩
    exact hU_sub ⟨ht₀, hx⟩
  obtain ⟨u, v, hu_open, _, htu, hboxv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_boxDomain aBar bBar) hU_open hsub_t₀
  have ht₀u : t₀ ∈ u := htu (mem_singleton t₀)
  have hu_box : u ×ˢ boxDomain aBar bBar ⊆ U := (prod_mono_right hboxv).trans huv
  let F : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦
    2 * qBar * w t x * Real.exp (μ x) * ∑ k : Fin d, spatialSecondPartial k (w t) x
  have hw_cont : ContinuousOn (Function.uncurry w) (u ×ˢ boxDomain aBar bBar) :=
    hwU.continuousOn.mono hu_box
  have hexp_cont : ContinuousOn (fun p : ℝ × (Fin d → ℝ) ↦ Real.exp (μ p.2))
      (u ×ˢ boxDomain aBar bBar) :=
    Real.continuous_exp.comp_continuousOn
      ((hμV.continuousOn.mono hV_sub).comp continuousOn_snd fun _ hp ↦ hp.2)
  have hsum_cont : ContinuousOn
      (fun p : ℝ × (Fin d → ℝ) ↦ ∑ k : Fin d, spatialSecondPartial k (w p.1) p.2)
      (u ×ˢ boxDomain aBar bBar) :=
    continuousOn_finsetSum _ fun k _ ↦
      (continuousOn_spatialSecondPartial_uncurry hU_open hwU k).mono hu_box
  have hF_cd0 : ContDiffOn ℝ (0 : ℕ∞) (Function.uncurry F) (u ×ˢ boxDomain aBar bBar) := by
    change ContDiffOn ℝ 0 (Function.uncurry F) (u ×ˢ boxDomain aBar bBar)
    rw [contDiffOn_zero]
    exact ((continuousOn_const.mul hw_cont).mul hexp_cont).mul hsum_cont
  have hparam : ContDiffOn ℝ (0 : ℕ∞) (viscousResidual aBar bBar μ w qBar) u :=
    hF_cd0.parametric_integral hu_open (isCompact_boxDomain aBar bBar) Subset.rfl
      (volume_boxDomain_ne_top aBar bBar)
  have hparam0 : ContDiffOn ℝ 0 (viscousResidual aBar bBar μ w qBar) u := hparam
  exact (contDiffOn_zero.mp hparam0).continuousAt (hu_open.mem_nhds ht₀u)

private theorem hasDerivAt_viscousLyapunov {T : ℝ} {aBar bBar : Fin d → ℝ}
    {μ : (Fin d → ℝ) → ℝ} {w : ℝ → (Fin d → ℝ) → ℝ}
    (hw : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      ContDiffAt ℝ 2 (Function.uncurry w) (t, x))
    (hμ : ∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 μ x)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivAt (viscousLyapunov aBar bBar μ w)
      (∫ x in boxDomain aBar bBar, 2 * w t x * deriv (w · x) t * Real.exp (μ x)) t := by
  obtain ⟨U, hU_open, hU_sub, hwU⟩ := open_nhd_of_contDiffAt_w hw
  obtain ⟨V, _, hV_sub, hμV⟩ := open_nhd_of_contDiffAt_one hμ
  have hsub_t : ({t} : Set ℝ) ×ˢ boxDomain aBar bBar ⊆ U := by
    rintro ⟨s, x⟩ ⟨rfl, hx⟩
    exact hU_sub ⟨ht, hx⟩
  obtain ⟨u, v, hu_open, _, htu, hboxv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_boxDomain aBar bBar) hU_open hsub_t
  have htu_mem : t ∈ u := htu (mem_singleton t)
  have hu_box : u ×ˢ boxDomain aBar bBar ⊆ U := (prod_mono_right hboxv).trans huv
  let F : ℝ → (Fin d → ℝ) → ℝ := fun s x ↦ w s x ^ 2 * Real.exp (μ x)
  have hw_cd1 : ContDiffOn ℝ 1 (Function.uncurry w) (u ×ˢ boxDomain aBar bBar) :=
    (hwU.of_le (by norm_num)).mono hu_box
  have hexp_cd1 : ContDiffOn ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ Real.exp (μ p.2))
      (u ×ˢ boxDomain aBar bBar) :=
    ((hμV.mono hV_sub).comp (contDiffOn_snd (s := u ×ˢ boxDomain aBar bBar))
      (fun _ hp ↦ hp.2)).exp
  have hF_cd1 : ContDiffOn ℝ 1 (Function.uncurry F) (u ×ˢ boxDomain aBar bBar) :=
    (hw_cd1.pow 2).mul hexp_cd1
  have hFD := hasFDerivAt_integral_of_contDiffOn (hu_open.mem_nhds htu_mem)
    (isCompact_boxDomain aBar bBar) (volume_boxDomain_ne_top aBar bBar) Subset.rfl hF_cd1
  have hD := hFD.hasDerivAt
  have hF'_cont : ContinuousOn (fun x : Fin d → ℝ ↦ fderiv ℝ (fun s ↦ F s x) t)
      (boxDomain aBar bBar) :=
    ((hF_cd1.fderiv_left hu_open (n := 0)).continuousOn).comp
      (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨htu_mem, hx⟩
  have hF'_int : IntegrableOn (fun x : Fin d → ℝ ↦ fderiv ℝ (fun s ↦ F s x) t)
      (boxDomain aBar bBar) :=
    hF'_cont.integrableOn_compact (isCompact_boxDomain aBar bBar)
  have hval : (∫ x in boxDomain aBar bBar, fderiv ℝ (fun s ↦ F s x) t) 1 =
      ∫ x in boxDomain aBar bBar, 2 * w t x * deriv (w · x) t * Real.exp (μ x) := by
    rw [ContinuousLinearMap.integral_apply hF'_int]
    refine setIntegral_congr_fun (measurableSet_boxDomain aBar bBar) fun x hx ↦ ?_
    have hdiff_t : DifferentiableAt ℝ (w · x) t := by
      have hd_unc : DifferentiableAt ℝ (Function.uncurry w) (t, x) :=
        (hw t ht x hx).differentiableAt (by simp)
      exact hd_unc.comp t ((hasDerivAt_id t).differentiableAt.prodMk (differentiableAt_const x))
    have hd_sq : HasDerivAt (fun s ↦ w s x ^ 2) (2 * w t x * deriv (w · x) t) t := by
      have hmul := hdiff_t.hasDerivAt.mul hdiff_t.hasDerivAt
      have hfn : (fun s ↦ w s x ^ 2) = (w · x) * (w · x) := by ext s; simp [sq]
      rw [hfn]
      convert hmul using 1
      ring
    have hdF : HasDerivAt (fun s ↦ F s x) (2 * w t x * deriv (w · x) t * Real.exp (μ x)) t :=
      hd_sq.mul_const (Real.exp (μ x))
    simpa using DFunLike.congr_fun hdF.hasFDerivAt.fderiv 1
  rwa [hval] at hD

/-- Differentiation under the box integral combined with the advection-diffusion PDE yields the
time derivative of `viscousLyapunov` on $[0, T)$. -/
theorem hasDerivAt_viscousLyapunov_of_pde {aBar bBar a : Fin d → ℝ} {qBar T : ℝ}
    {μ : (Fin d → ℝ) → ℝ} {w : ℝ → (Fin d → ℝ) → ℝ}
    (hw : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      ContDiffAt ℝ 2 (Function.uncurry w) (t, x))
    (hμ : ∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 μ x)
    (hpde : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      deriv (w · x) t + ∑ k : Fin d, a k * spatialPartial k (w t) x =
        qBar * ∑ k : Fin d, spatialSecondPartial k (w t) x)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    HasDerivAt (viscousLyapunov aBar bBar μ w)
      (-2 * ∫ x in boxDomain aBar bBar,
        ((∑ k : Fin d, a k * spatialPartial k (w t) x) -
          qBar * ∑ k : Fin d, spatialSecondPartial k (w t) x) * w t x * Real.exp (μ x)) t := by
  have hd := hasDerivAt_viscousLyapunov hw hμ ht
  convert hd using 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (measurableSet_boxDomain aBar bBar) fun x hx ↦ ?_
  have hpde_tx := hpde t ht x hx
  have hdt : deriv (w · x) t =
      qBar * (∑ k : Fin d, spatialSecondPartial k (w t) x) -
        ∑ k : Fin d, a k * spatialPartial k (w t) x := by
    linarith
  rw [hdt]
  ring

/-- Under the inflow Dirichlet condition `w = u` and the dissipative boundary feedback inequality
`viscousBoundaryFeedback`, the box integral of the advection flux divergence
$\nabla \cdot (\mathbf{a} w^2 e^\mu)$ is nonnegative. -/
theorem integral_advection_divergence_nonneg {aBar bBar a : Fin d → ℝ} {T : ℝ}
    {μ : (Fin d → ℝ) → ℝ} {u w : ℝ → (Fin d → ℝ) → ℝ}
    (hab : ∀ k, aBar k ≤ bBar k)
    (hw : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      ContDiffAt ℝ 2 (Function.uncurry w) (t, x))
    (hμ : ∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 μ x)
    (hbc : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ viscousInflowBoundary aBar bBar a, w t x = u t x)
    (hfb : viscousBoundaryFeedback aBar bBar a T μ u w)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    0 ≤ ∫ x in boxDomain aBar bBar,
      ∑ k : Fin d, spatialPartial k (fun y ↦ a k * (w t y ^ 2 * Real.exp (μ y))) x := by
  cases d with
  | zero => simp
  | succ n =>
    let Φ : (Fin (n + 1) → ℝ) → ℝ := fun y ↦ w t y ^ 2 * Real.exp (μ y)
    let f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun k y ↦ a k * Φ y
    have hΦ_at : ∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 Φ x := by
      intro x hx
      have hwt : ContDiffAt ℝ 1 (w t) x :=
        ((hw t ht x hx).of_le (by norm_num)).comp x (contDiffAt_const.prodMk contDiffAt_id)
      exact (hwt.pow 2).mul (hμ x hx).exp
    obtain ⟨W, hW_open, hW_sub, hΦW⟩ := open_nhd_of_contDiffAt_one hΦ_at
    have hfW : ∀ k, ContDiffOn ℝ 1 (f k) W := fun k ↦ contDiffOn_const.mul hΦW
    have hIcc_sub : Set.Icc aBar bBar ⊆ W := by rwa [← boxDomain_eq_Icc]
    have hHc : ∀ k, ContinuousOn (f k) (Set.Icc aBar bBar) :=
      fun k ↦ (hfW k).continuousOn.mono hIcc_sub
    have hHd : ∀ x ∈ (Set.pi Set.univ fun k ↦ Set.Ioo (aBar k) (bBar k)) \ (∅ : Set _),
        ∀ k, HasFDerivAt (f k) (fderiv ℝ (f k) x) x := by
      intro x hx k
      have hxW : x ∈ W :=
        hIcc_sub ⟨fun j ↦ (hx.1 j trivial).1.le, fun j ↦ (hx.1 j trivial).2.le⟩
      exact ((hfW k).contDiffAt (hW_open.mem_nhds hxW)).differentiableAt_one.hasFDerivAt
    have hdiv_cont : ContinuousOn
        (fun x ↦ ∑ k : Fin (n + 1), fderiv ℝ (f k) x (Pi.single k 1)) (Set.Icc aBar bBar) := by
      refine continuousOn_finsetSum _ fun k _ ↦ ?_
      let evk : ((Fin (n + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)
      exact evk.continuous.comp_continuousOn
        (((hfW k).continuousOn_fderiv_of_isOpen hW_open le_rfl).mono hIcc_sub)
    have hHi : IntegrableOn
        (fun x ↦ ∑ k : Fin (n + 1), fderiv ℝ (f k) x (Pi.single k 1)) (Set.Icc aBar bBar) :=
      hdiv_cont.integrableOn_compact isCompact_Icc
    rw [boxDomain_eq_Icc]
    change 0 ≤ ∫ x in Set.Icc aBar bBar, ∑ k : Fin (n + 1), fderiv ℝ (f k) x (Pi.single k 1)
    rw [MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' aBar bBar hab f
      (fun k x ↦ fderiv ℝ (f k) x) ∅ countable_empty hHc hHd hHi]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    let faceSet : Set (Fin n → ℝ) := Set.Icc (aBar ∘ k.succAbove) (bBar ∘ k.succAbove)
    have hcont_upper :
        ContinuousOn (fun y ↦ f k (k.insertNth (α := fun _ ↦ ℝ) (bBar k) y)) faceSet := by
      refine (hHc k).comp (continuous_insertNth_const k (bBar k)).continuousOn ?_
      intro y hy
      rw [← boxDomain_eq_Icc, ← opposingRightPoint_insertNth_lower]
      exact (opposingRightPoint_mem_rightBoundaryFace hab
        (insertNth_lower_mem_leftBoundaryFace hab k hy)).1
    have hcont_lower :
        ContinuousOn (fun y ↦ f k (k.insertNth (α := fun _ ↦ ℝ) (aBar k) y)) faceSet := by
      refine (hHc k).comp (continuous_insertNth_const k (aBar k)).continuousOn ?_
      intro y hy
      rw [← boxDomain_eq_Icc]
      exact (insertNth_lower_mem_leftBoundaryFace hab k hy).1
    rw [← integral_sub (hcont_upper.integrableOn_compact isCompact_Icc)
      (hcont_lower.integrableOn_compact isCompact_Icc)]
    refine setIntegral_nonneg measurableSet_Icc fun y hy ↦ ?_
    let xL : Fin (n + 1) → ℝ := k.insertNth (α := fun _ ↦ ℝ) (aBar k) y
    have hxL : xL ∈ leftBoundaryFace aBar bBar k := insertNth_lower_mem_leftBoundaryFace hab k hy
    have hxR_eq : k.insertNth (α := fun _ ↦ ℝ) (bBar k) y = opposingRightPoint aBar bBar k xL :=
      (opposingRightPoint_insertNth_lower aBar bBar k y).symm
    have hxR : opposingRightPoint aBar bBar k xL ∈ rightBoundaryFace aBar bBar k :=
      opposingRightPoint_mem_rightBoundaryFace hab hxL
    change 0 ≤ a k * Φ (k.insertNth (α := fun _ ↦ ℝ) (bBar k) y) - a k * Φ xL
    rw [hxR_eq, ← mul_sub]
    rcases lt_trichotomy (a k) 0 with hneg | hzero | hpos
    · have hin : opposingRightPoint aBar bBar k xL ∈ viscousInflowBoundary aBar bBar a :=
        mem_viscousInflowBoundary.mpr ⟨k, by rwa [viscousInflowBoundaryFace_of_neg hneg]⟩
      have hw_eq : w t (opposingRightPoint aBar bBar k xL) =
          u t (opposingRightPoint aBar bBar k xL) := hbc t ht _ hin
      have hle := (hfb t ht k xL hxL).2 hneg
      have hΦ_le : Φ (opposingRightPoint aBar bBar k xL) ≤ Φ xL := by
        simpa [Φ, hw_eq] using hle
      exact mul_nonneg_of_nonpos_of_nonpos hneg.le (sub_nonpos.mpr hΦ_le)
    · simp [hzero]
    · have hin : xL ∈ viscousInflowBoundary aBar bBar a :=
        mem_viscousInflowBoundary.mpr ⟨k, by rwa [viscousInflowBoundaryFace_of_pos hpos]⟩
      have hw_eq : w t xL = u t xL := hbc t ht xL hin
      have hle := (hfb t ht k xL hxL).1 hpos
      have hΦ_le : Φ xL ≤ Φ (opposingRightPoint aBar bBar k xL) := by
        simpa [Φ, hw_eq] using hle
      exact mul_nonneg hpos.le (sub_nonneg.mpr hΦ_le)

/-- Differential Lyapunov inequality $\frac{d}{dt} L(t) \le -C_L L(t) + R(t; \overline{q})$ on
$[0, T)$ for solutions of the advection-diffusion PDE satisfying the exponential weight identity
$\mathbf{a} \cdot \nabla \mu = -C_L$ and dissipative inflow boundary feedback. -/
theorem deriv_viscousLyapunov_le {aBar bBar a : Fin d → ℝ} {qBar T C_L : ℝ}
    {μ : (Fin d → ℝ) → ℝ} {u w : ℝ → (Fin d → ℝ) → ℝ}
    (hab : ∀ k, aBar k ≤ bBar k)
    (hw : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      ContDiffAt ℝ 2 (Function.uncurry w) (t, x))
    (hμ : ∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 μ x)
    (hpde : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      deriv (w · x) t + ∑ k : Fin d, a k * spatialPartial k (w t) x =
        qBar * ∑ k : Fin d, spatialSecondPartial k (w t) x)
    (hbc : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ viscousInflowBoundary aBar bBar a, w t x = u t x)
    (hμ_eq : ∀ x ∈ boxDomain aBar bBar, ∑ k : Fin d, a k * spatialPartial k μ x = -C_L)
    (hfb : viscousBoundaryFeedback aBar bBar a T μ u w)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    deriv (viscousLyapunov aBar bBar μ w) t ≤
      -C_L * viscousLyapunov aBar bBar μ w t + viscousResidual aBar bBar μ w qBar t := by
  obtain ⟨U, hU_open, hU_sub, hwU⟩ := open_nhd_of_contDiffAt_w hw
  obtain ⟨V, hV_open, hV_sub, hμV⟩ := open_nhd_of_contDiffAt_one hμ
  have hd := (hasDerivAt_viscousLyapunov_of_pde hw hμ hpde ht).deriv
  rw [hd]
  let divTerm : (Fin d → ℝ) → ℝ :=
    fun x ↦ ∑ k : Fin d, spatialPartial k (fun y ↦ a k * (w t y ^ 2 * Real.exp (μ y))) x
  let lyapTerm : (Fin d → ℝ) → ℝ := fun x ↦ -C_L * (w t x ^ 2 * Real.exp (μ x))
  let resTerm : (Fin d → ℝ) → ℝ :=
    fun x ↦ 2 * qBar * w t x * Real.exp (μ x) * ∑ k : Fin d, spatialSecondPartial k (w t) x
  have hwt_cd1 : ContDiffOn ℝ 1 (w t) (boxDomain aBar bBar) := by
    have hsub : boxDomain aBar bBar ⊆ (fun y ↦ (t, y)) ⁻¹' U := fun x hx ↦ hU_sub ⟨ht, hx⟩
    exact ((hwU.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id).contDiffOn hsub)
  have hdiv_int : IntegrableOn divTerm (boxDomain aBar bBar) := by
    have hΦ_at : ∀ x ∈ boxDomain aBar bBar,
        ContDiffAt ℝ 1 (fun y ↦ w t y ^ 2 * Real.exp (μ y)) x := by
      intro x hx
      have hwt_at : ContDiffAt ℝ 1 (w t) x :=
        ((hw t ht x hx).of_le (by norm_num)).comp x (contDiffAt_const.prodMk contDiffAt_id)
      exact (hwt_at.pow 2).mul (hμ x hx).exp
    obtain ⟨W, hW_open, hW_sub, hΦW⟩ := open_nhd_of_contDiffAt_one hΦ_at
    refine (continuousOn_finsetSum _ fun k _ ↦ ?_).integrableOn_compact
      (isCompact_boxDomain aBar bBar)
    let evk : ((Fin d → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)
    exact evk.continuous.comp_continuousOn
      (((contDiffOn_const.mul hΦW).continuousOn_fderiv_of_isOpen hW_open le_rfl).mono hW_sub)
  have hlyap_int : IntegrableOn (fun x ↦ w t x ^ 2 * Real.exp (μ x)) (boxDomain aBar bBar) :=
    ((hwt_cd1.continuousOn.pow 2).mul
      (Real.continuous_exp.comp_continuousOn (hμV.continuousOn.mono hV_sub))).integrableOn_compact
      (isCompact_boxDomain aBar bBar)
  have hres_int : IntegrableOn resTerm (boxDomain aBar bBar) := by
    have hsum : ContinuousOn (fun x ↦ ∑ k : Fin d, spatialSecondPartial k (w t) x)
        (boxDomain aBar bBar) :=
      continuousOn_finsetSum _ fun k _ ↦
        (continuousOn_spatialSecondPartial_uncurry hU_open hwU k).comp
          (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ hU_sub ⟨ht, hx⟩
    exact (((continuousOn_const.mul hwt_cd1.continuousOn).mul
      (Real.continuous_exp.comp_continuousOn (hμV.continuousOn.mono hV_sub))).mul
      hsum).integrableOn_compact (isCompact_boxDomain aBar bBar)
  have hcongr :
      -2 * (∫ x in boxDomain aBar bBar,
        ((∑ k : Fin d, a k * spatialPartial k (w t) x) -
          qBar * ∑ k : Fin d, spatialSecondPartial k (w t) x) * w t x * Real.exp (μ x)) =
      ∫ x in boxDomain aBar bBar, (-divTerm x + lyapTerm x + resTerm x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxDomain aBar bBar) fun x hx ↦ ?_
    have hwt_diff : DifferentiableAt ℝ (w t) x :=
      ((hw t ht x hx).differentiableAt (by simp)).comp x
        ((differentiableAt_const t).prodMk (differentiableAt_id (𝕜 := ℝ) (E := Fin d → ℝ)))
    have hμ_diff : DifferentiableAt ℝ μ x :=
      (hμV.contDiffAt (hV_open.mem_nhds (hV_sub hx))).differentiableAt_one
    have hadv := advection_product_identity (a := a) hwt_diff hμ_diff
    rw [hμ_eq x hx] at hadv
    dsimp only [divTerm, lyapTerm, resTerm]
    linarith
  have h12_int : IntegrableOn (fun x ↦ -divTerm x + lyapTerm x) (boxDomain aBar bBar) :=
    hdiv_int.neg.add (hlyap_int.const_mul (-C_L))
  rw [hcongr, integral_add h12_int hres_int,
    integral_add (f := fun x ↦ -divTerm x) (g := lyapTerm) hdiv_int.neg
      (hlyap_int.const_mul (-C_L)),
    integral_neg, integral_const_mul]
  have hdiv_nonneg := integral_advection_divergence_nonneg hab hw hμ hbc hfb ht
  dsimp only [viscousLyapunov, viscousResidual, resTerm]
  linarith

/-- Perturbed Lyapunov decay bound for classical solutions of the scalar advection-diffusion PDE on
$[0, T) \times \Omega$ under dissipative inflow boundary feedback:
$$L(t) \le \exp(-C_L t) L(0) + \int_0^t R(s; \overline{q}) \exp(-C_L (t - s))\,ds.$$ -/
theorem viscousLyapunov_le_of_pde {aBar bBar a : Fin d → ℝ} {qBar T C_L : ℝ}
    {μ : (Fin d → ℝ) → ℝ} {u w : ℝ → (Fin d → ℝ) → ℝ}
    (hab : ∀ k, aBar k ≤ bBar k)
    (hw : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      ContDiffAt ℝ 2 (Function.uncurry w) (t, x))
    (hμ : ∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 μ x)
    (hpde : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      deriv (w · x) t + ∑ k : Fin d, a k * spatialPartial k (w t) x =
        qBar * ∑ k : Fin d, spatialSecondPartial k (w t) x)
    (hbc : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ viscousInflowBoundary aBar bBar a, w t x = u t x)
    (hμ_eq : ∀ x ∈ boxDomain aBar bBar, ∑ k : Fin d, a k * spatialPartial k μ x = -C_L)
    (hfb : viscousBoundaryFeedback aBar bBar a T μ u w)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    viscousLyapunov aBar bBar μ w t ≤
      Real.exp (-C_L * t) * viscousLyapunov aBar bBar μ w 0 +
        ∫ s in 0..t, viscousResidual aBar bBar μ w qBar s * Real.exp (-C_L * (t - s)) := by
  let L := viscousLyapunov aBar bBar μ w
  let R := viscousResidual aBar bBar μ w qBar
  have hsub_Ico : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hL_cont : ContinuousOn L (Set.Icc 0 t) := fun s hs ↦
    (hasDerivAt_viscousLyapunov hw hμ (hsub_Ico hs)).continuousAt.continuousWithinAt
  have hR_cont : ContinuousOn R (Set.Ico 0 T) := continuousOn_viscousResidual qBar hw hμ
  let g : ℝ → ℝ := fun τ ↦ R τ * Real.exp (C_L * τ)
  have hg_cont : ContinuousOn g (Set.Ico 0 T) :=
    hR_cont.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))
  have hg_uIcc : IntegrableOn g (uIcc 0 t) := by
    rw [uIcc_of_le ht.1]
    exact (hg_cont.mono hsub_Ico).integrableOn_compact isCompact_Icc
  have hprim_cont : ContinuousOn (fun s ↦ ∫ τ in 0..s, g τ) (Set.Icc 0 t) := by
    simpa [uIcc_of_le ht.1] using
      (intervalIntegral.continuousOn_primitive_interval (μ := volume) hg_uIcc)
  let G : ℝ → ℝ := fun s ↦ Real.exp (C_L * s) * L s - ∫ τ in 0..s, g τ
  have hG_cont : ContinuousOn G (Set.Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hL_cont).sub
      hprim_cont
  let G' : ℝ → ℝ := fun s ↦ Real.exp (C_L * s) * (deriv L s + C_L * L s - R s)
  have hG_deriv :
      ∀ s ∈ interior (Set.Icc 0 t), HasDerivWithinAt G (G' s) (interior (Set.Icc 0 t)) s := by
    rw [interior_Icc]
    intro s hs
    have hs_IooT : s ∈ Set.Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hs_IcoT : s ∈ Set.Ico 0 T := ⟨hs.1.le, hs_IooT.2⟩
    have hL_d : HasDerivAt L (deriv L s) s :=
      (hasDerivAt_viscousLyapunov hw hμ hs_IcoT).differentiableAt.hasDerivAt
    have hexp_d : HasDerivAt (fun r ↦ Real.exp (C_L * r)) (C_L * Real.exp (C_L * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul C_L).exp
    have hprod_d : HasDerivAt (fun r ↦ Real.exp (C_L * r) * L r)
        (C_L * Real.exp (C_L * s) * L s + Real.exp (C_L * s) * deriv L s) s :=
      hexp_d.mul hL_d
    have hsub_uIcc : uIcc 0 s ⊆ uIcc 0 t := by
      rw [uIcc_of_le hs.1.le, uIcc_of_le ht.1]
      exact Icc_subset_Icc_right hs.2.le
    have hprim_d : HasDerivAt (fun r ↦ ∫ τ in 0..r, g τ) (g s) s := by
      refine intervalIntegral.integral_hasDerivAt_right
        (hg_uIcc.mono_set hsub_uIcc).intervalIntegrable ?_ ?_
      · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hg_cont.mono Ioo_subset_Ico_self) s hs_IooT
      · exact (hg_cont.mono Ioo_subset_Ico_self).continuousAt (isOpen_Ioo.mem_nhds hs_IooT)
    refine ((hprod_d.sub hprim_d).congr_deriv ?_).hasDerivWithinAt
    dsimp only [G', g]
    ring
  have hG'_nonpos : ∀ s ∈ interior (Set.Icc 0 t), G' s ≤ 0 := by
    rw [interior_Icc]
    intro s hs
    have hs_IcoT : s ∈ Set.Ico 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hle := deriv_viscousLyapunov_le hab hw hμ hpde hbc hμ_eq hfb hs_IcoT
    have hneg : deriv L s + C_L * L s - R s ≤ 0 := by
      dsimp only [L, R]
      linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hneg
  have hant := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hG_cont hG_deriv hG'_nonpos
  have hGt_le : G t ≤ G 0 := hant (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have hG0 : G 0 = L 0 := by simp [G]
  rw [hG0] at hGt_le
  have hmul := mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mp hGt_le) (Real.exp_nonneg (-C_L * t))
  have hcancel : Real.exp (-C_L * t) * (Real.exp (C_L * t) * L t) = L t := by
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  have hint_eq : Real.exp (-C_L * t) * (∫ τ in 0..t, g τ) =
      ∫ s in 0..t, R s * Real.exp (-C_L * (t - s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [g]
    rw [mul_left_comm (Real.exp (-C_L * t)), ← Real.exp_add]
    congr 2
    ring
  linarith [hcancel, hint_eq]

/-- Perturbed Lyapunov decay bound specialized directly to a classical solution of the viscous
scalar initial-boundary value problem `isViscousIBVPSolution`. -/
theorem viscousLyapunov_le_of_ibvp {aBar bBar a : Fin d → ℝ} {qBar T C_L : ℝ}
    {w0 μ : (Fin d → ℝ) → ℝ} {u wbn w : ℝ → (Fin d → ℝ) → ℝ}
    (hibvp : isViscousIBVPSolution aBar bBar a qBar T w0 u wbn w)
    (hw : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      ContDiffAt ℝ 2 (Function.uncurry w) (t, x))
    (hμ : ∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 μ x)
    (hμ_eq : ∀ x ∈ boxDomain aBar bBar, ∑ k : Fin d, a k * spatialPartial k μ x = -C_L)
    (hfb : viscousBoundaryFeedback aBar bBar a T μ u w)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    viscousLyapunov aBar bBar μ w t ≤
      Real.exp (-C_L * t) * (∫ x in boxDomain aBar bBar, w0 x ^ 2 * Real.exp (μ x)) +
        ∫ s in 0..t, viscousResidual aBar bBar μ w qBar s * Real.exp (-C_L * (t - s)) := by
  rcases hibvp with ⟨hab, _, _, hpde, hic, hbc, _⟩
  have hL0 : viscousLyapunov aBar bBar μ w 0 =
      ∫ x in boxDomain aBar bBar, w0 x ^ 2 * Real.exp (μ x) :=
    setIntegral_congr_fun (measurableSet_boxDomain aBar bBar) fun x hx ↦ by rw [hic x hx]
  rw [← hL0]
  exact viscousLyapunov_le_of_pde (fun k ↦ (hab k).le) hw hμ hpde hbc hμ_eq hfb ht

/-- Inviscid specialization (`qBar = 0`): when the viscosity coefficient vanishes, the residual
integral disappears and `viscousLyapunov` decays exponentially at rate `C_L > 0`. -/
theorem viscousLyapunov_le_of_inviscid {aBar bBar a : Fin d → ℝ} {T C_L : ℝ}
    {μ : (Fin d → ℝ) → ℝ} {u w : ℝ → (Fin d → ℝ) → ℝ}
    (hab : ∀ k, aBar k ≤ bBar k)
    (hCL : 0 < C_L)
    (hw : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      ContDiffAt ℝ 2 (Function.uncurry w) (t, x))
    (hμ : ∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 μ x)
    (hpde : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      deriv (w · x) t + ∑ k : Fin d, a k * spatialPartial k (w t) x = 0)
    (hbc : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ viscousInflowBoundary aBar bBar a, w t x = u t x)
    (hμ_eq : ∀ x ∈ boxDomain aBar bBar, ∑ k : Fin d, a k * spatialPartial k μ x = -C_L)
    (hfb : viscousBoundaryFeedback aBar bBar a T μ u w) :
    ∃ C > 0, ∀ t ∈ Set.Ico 0 T,
      viscousLyapunov aBar bBar μ w t ≤ Real.exp (-C * t) * viscousLyapunov aBar bBar μ w 0 := by
  refine ⟨C_L, hCL, fun t ht ↦ ?_⟩
  have hpde0 : ∀ s ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
      deriv (w · x) s + ∑ k : Fin d, a k * spatialPartial k (w s) x =
        0 * ∑ k : Fin d, spatialSecondPartial k (w s) x := by
    intro s hs x hx
    simp [hpde s hs x hx]
  have h := viscousLyapunov_le_of_pde hab hw hμ hpde0 hbc hμ_eq hfb ht
  simpa [viscousResidual_zero] using h

end DecayProof

section WitnessesAndErrata

private theorem spatialPartial_neg_coord0 (x : Fin 1 → ℝ) :
    spatialPartial 0 (fun y : Fin 1 → ℝ ↦ -y 0) x = -1 := by
  have hd : HasFDerivAt (fun y : Fin 1 → ℝ ↦ -y 0)
      (-(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))) x :=
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)).neg
  simpa [spatialPartial] using DFunLike.congr_fun hd.fderiv (Pi.single 0 1)

private theorem spatialPartial_exp_coord0_sub (t : ℝ) (x : Fin 1 → ℝ) :
    spatialPartial 0 (fun y : Fin 1 → ℝ ↦ Real.exp (y 0 - t)) x = Real.exp (x 0 - t) := by
  have hlin : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0 - t)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) x := by
    simpa using ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)).sub_const t
  have hexp := hlin.exp.fderiv
  simpa [spatialPartial] using DFunLike.congr_fun hexp (Pi.single 0 1)

private theorem spatialSecondPartial_exp_coord0_sub (t : ℝ) (x : Fin 1 → ℝ) :
    spatialSecondPartial 0 (fun y : Fin 1 → ℝ ↦ Real.exp (y 0 - t)) x = Real.exp (x 0 - t) := by
  have h1 : spatialPartial 0 (fun y : Fin 1 → ℝ ↦ Real.exp (y 0 - t)) =
      fun y : Fin 1 → ℝ ↦ Real.exp (y 0 - t) := by
    ext y
    exact spatialPartial_exp_coord0_sub t y
  rw [spatialSecondPartial, h1, spatialPartial_exp_coord0_sub]

private theorem unitBox1D_volume_eq_one :
    volume (boxDomain (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))) = 1 := by
  rw [boxDomain_eq_Icc, Real.volume_Icc_pi]
  simp

/-- Non-degenerate intended-domain inhabitation witness: on $\Omega = [0, 1] \subset \mathbb{R}^1$
with $a_1 = 2$, $\overline{q} = 1$, $T = 2$, $C_L = 2$, $\mu(x) = -x_1$, and smooth decaying
solution $w(t, x) = \exp(x_1 - t)$, all hypotheses of `isViscousIBVPSolution`, the weight condition
$\mathbf{a} \cdot \nabla \mu = -C_L$, and `viscousBoundaryFeedback` hold simultaneously with
strictly positive initial Lyapunov energy $L(0) > 0$ and strictly positive diffusion residual
$R(0; 1) > 0$. -/
theorem exists_viscous_ibvp_witness :
    ∃ (aBar bBar a : Fin 1 → ℝ) (qBar T C_L : ℝ) (w0 μ : (Fin 1 → ℝ) → ℝ)
      (u wbn w : ℝ → (Fin 1 → ℝ) → ℝ),
      0 < T ∧ 0 < C_L ∧
      isViscousIBVPSolution aBar bBar a qBar T w0 u wbn w ∧
      (∀ t ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
        ContDiffAt ℝ 2 (Function.uncurry w) (t, x)) ∧
      (∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 μ x) ∧
      (∀ x ∈ boxDomain aBar bBar, ∑ k : Fin 1, a k * spatialPartial k μ x = -C_L) ∧
      viscousBoundaryFeedback aBar bBar a T μ u w ∧
      0 < viscousLyapunov aBar bBar μ w 0 ∧
      0 < viscousResidual aBar bBar μ w qBar 0 := by
  let aBar : Fin 1 → ℝ := fun _ ↦ 0
  let bBar : Fin 1 → ℝ := fun _ ↦ 1
  let a : Fin 1 → ℝ := fun _ ↦ 2
  let μ : (Fin 1 → ℝ) → ℝ := fun x ↦ -x 0
  let w : ℝ → (Fin 1 → ℝ) → ℝ := fun t x ↦ Real.exp (x 0 - t)
  let w0 : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.exp (x 0)
  have hw_smooth : ContDiff ℝ 2 (Function.uncurry w) := by
    change ContDiff ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ Real.exp (p.2 0 - p.1))
    fun_prop
  have hμ_smooth : ContDiff ℝ 1 μ := by
    change ContDiff ℝ 1 (fun x : Fin 1 → ℝ ↦ -x 0)
    fun_prop
  refine ⟨aBar, bBar, a, 1, 2, 2, w0, μ, w, w, w, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro t _ x _
      have hdt : HasDerivAt (w · x) (-Real.exp (x 0 - t)) t := by
        simpa [w] using (((hasDerivAt_const t (x 0)).sub (hasDerivAt_id t)).exp)
      rw [hdt.deriv, Fin.sum_univ_one, Fin.sum_univ_one,
        spatialPartial_exp_coord0_sub, spatialSecondPartial_exp_coord0_sub]
      dsimp only [a]
      ring
    · intro x _
      simp [w, w0]
    · intro _ _ _ _
      rfl
    · intro t _ k _
      fin_cases k
      have ha0 : (0 : ℝ) < a 0 := by norm_num [a]
      simp [ha0, w, spatialPartial_exp_coord0_sub]
  · intro t _ x _
    exact hw_smooth.contDiffAt
  · intro x _
    exact hμ_smooth.contDiffAt
  · intro x _
    rw [Fin.sum_univ_one, spatialPartial_neg_coord0]
    norm_num [a]
  · intro t _ k xL hxL
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    refine ⟨fun _ ↦ ?_, fun hneg ↦ absurd hneg (by norm_num [a])⟩
    have hxL0 : xL 0 = 0 := hxL.2
    have hxR0 : opposingRightPoint aBar bBar 0 xL 0 = 1 :=
      opposingRightPoint_apply_same aBar bBar 0 hxL.2
    dsimp only [w, μ]
    rw [hxL0, hxR0]
    have hle : Real.exp (0 - t) ^ 2 * Real.exp (-0) ≤
        Real.exp (1 - t) ^ 2 * Real.exp (-1) := by
      have h1 : Real.exp (0 - t) ^ 2 * Real.exp (-0) = Real.exp (-2 * t) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have h2 : Real.exp (1 - t) ^ 2 * Real.exp (-1) = Real.exp (1 - 2 * t) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [h1, h2]
      exact Real.exp_le_exp.mpr (by linarith)
    exact hle
  · dsimp only [viscousLyapunov]
    have hcont : ContinuousOn (fun x : Fin 1 → ℝ ↦ w 0 x ^ 2 * Real.exp (μ x))
        (boxDomain aBar bBar) := by
      change ContinuousOn (fun x : Fin 1 → ℝ ↦ Real.exp (x 0 - 0) ^ 2 * Real.exp (-x 0))
        (boxDomain aBar bBar)
      fun_prop
    have hlow : ∀ x ∈ boxDomain aBar bBar, (1 : ℝ) ≤ w 0 x ^ 2 * Real.exp (μ x) := by
      intro x hx
      have hx0 : 0 ≤ x 0 := (mem_boxDomain.mp hx 0).1
      have hsimp : w 0 x ^ 2 * Real.exp (μ x) = Real.exp (x 0) := by
        dsimp only [w, μ]
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [hsimp]
      exact Real.one_le_exp hx0
    have hge := setIntegral_mono_on (integrableOn_const (volume_boxDomain_ne_top aBar bBar))
      (hcont.integrableOn_compact (isCompact_boxDomain aBar bBar))
      (measurableSet_boxDomain aBar bBar) hlow
    have hconst : (∫ _ in boxDomain aBar bBar, (1 : ℝ)) = 1 := by
      simp [Measure.real, aBar, bBar, unitBox1D_volume_eq_one]
    linarith
  · dsimp only [viscousResidual]
    have hrew : ∀ x : Fin 1 → ℝ,
        2 * 1 * w 0 x * Real.exp (μ x) * (∑ k : Fin 1, spatialSecondPartial k (w 0) x) =
          2 * Real.exp (x 0) := by
      intro x
      rw [Fin.sum_univ_one, spatialSecondPartial_exp_coord0_sub]
      dsimp only [w, μ]
      have hexp : Real.exp (x 0 - 0) * Real.exp (-x 0) * Real.exp (x 0 - 0) = Real.exp (x 0) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      linarith
    simp_rw [hrew]
    have hcont : ContinuousOn (fun x : Fin 1 → ℝ ↦ 2 * Real.exp (x 0)) (boxDomain aBar bBar) := by
      fun_prop
    have hlow : ∀ x ∈ boxDomain aBar bBar, (2 : ℝ) ≤ 2 * Real.exp (x 0) := by
      intro x hx
      have hx0 : 0 ≤ x 0 := (mem_boxDomain.mp hx 0).1
      linarith [Real.one_le_exp hx0]
    have hge := setIntegral_mono_on (integrableOn_const (volume_boxDomain_ne_top aBar bBar))
      (hcont.integrableOn_compact (isCompact_boxDomain aBar bBar))
      (measurableSet_boxDomain aBar bBar) hlow
    have hconst : (∫ _ in boxDomain aBar bBar, (2 : ℝ)) = 2 := by
      simp [Measure.real, aBar, bBar, unitBox1D_volume_eq_one]
    linarith

/-- Counterexample to the literal minus-sign opposing-point formula
$\mathbf{x}_R^k = \mathbf{x}_L^k - (\overline{b}_k - \overline{a}_k)\mathbf{e}_k$: on
$\Omega = [0, 1] \subset \mathbb{R}^1$ with $a_1 = 1$, $\overline{q} = 1$, $T = 2$, $C_L = 1$,
$\mu(x) = -x_1$, and constant solution $w(t, x) = 1$, all hypotheses of `isViscousIBVPSolution`,
the weight identity $\mathbf{a} \cdot \nabla \mu = -C_L$, and `literalViscousBoundaryFeedback` hold,
yet at $t = 1 \in [0, T)$ the perturbed Lyapunov bound fails strictly. -/
theorem not_viscousLyapunov_le_of_literalOpposingRightPoint :
    ∃ (aBar bBar a : Fin 1 → ℝ) (qBar T C_L : ℝ) (w0 μ : (Fin 1 → ℝ) → ℝ)
      (u wbn w : ℝ → (Fin 1 → ℝ) → ℝ) (t : ℝ),
      0 < T ∧ 0 < C_L ∧ t ∈ Set.Ico 0 T ∧
      isViscousIBVPSolution aBar bBar a qBar T w0 u wbn w ∧
      (∀ s ∈ Set.Ico 0 T, ∀ x ∈ boxDomain aBar bBar,
        ContDiffAt ℝ 2 (Function.uncurry w) (s, x)) ∧
      (∀ x ∈ boxDomain aBar bBar, ContDiffAt ℝ 1 μ x) ∧
      (∀ x ∈ boxDomain aBar bBar, ∑ k : Fin 1, a k * spatialPartial k μ x = -C_L) ∧
      literalViscousBoundaryFeedback aBar bBar a T μ u w ∧
      ¬ (viscousLyapunov aBar bBar μ w t ≤
          Real.exp (-C_L * t) * viscousLyapunov aBar bBar μ w 0 +
            ∫ s in 0..t, viscousResidual aBar bBar μ w qBar s * Real.exp (-C_L * (t - s))) := by
  let aBar : Fin 1 → ℝ := fun _ ↦ 0
  let bBar : Fin 1 → ℝ := fun _ ↦ 1
  let a : Fin 1 → ℝ := fun _ ↦ 1
  let μ : (Fin 1 → ℝ) → ℝ := fun x ↦ -x 0
  let w : ℝ → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
  let w0 : (Fin 1 → ℝ) → ℝ := fun _ ↦ 1
  let wbn : ℝ → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 0
  have hμ_smooth : ContDiff ℝ 1 μ := by
    change ContDiff ℝ 1 (fun x : Fin 1 → ℝ ↦ -x 0)
    fun_prop
  refine ⟨aBar, bBar, a, 1, 2, 1, w0, μ, w, wbn, w, 1,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro s _ x _
      simp [w]
    · intro _ _
      rfl
    · intro _ _ _ _
      rfl
    · intro s _ k _
      fin_cases k
      simp [a, w, wbn]
  · intro _ _ _ _
    exact contDiffAt_const
  · intro x _
    exact hμ_smooth.contDiffAt
  · intro x _
    rw [Fin.sum_univ_one, spatialPartial_neg_coord0]
    norm_num [a]
  · intro s _ k xL hxL
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    refine ⟨fun _ ↦ ?_, fun hneg ↦ absurd hneg (by norm_num [a])⟩
    have hxL0 : xL 0 = 0 := hxL.2
    have hxR0 : literalOpposingRightPoint aBar bBar 0 xL 0 = -1 := by
      simp [literalOpposingRightPoint, hxL0, aBar, bBar]
    dsimp only [w, μ]
    rw [hxL0, hxR0]
    simp
  · push Not
    have hres_zero : ∀ s : ℝ, viscousResidual aBar bBar μ w 1 s = 0 := by
      intro s
      simp [viscousResidual, w]
    simp_rw [hres_zero, zero_mul, intervalIntegral.integral_zero, add_zero]
    have hL_eq : viscousLyapunov aBar bBar μ w 1 = viscousLyapunov aBar bBar μ w 0 := rfl
    rw [hL_eq]
    have hL0_pos : 0 < viscousLyapunov aBar bBar μ w 0 := by
      dsimp only [viscousLyapunov, w, μ]
      have hcont : ContinuousOn (fun x : Fin 1 → ℝ ↦ 1 ^ 2 * Real.exp (-x 0))
          (boxDomain aBar bBar) := by
        fun_prop
      have hlow : ∀ x ∈ boxDomain aBar bBar,
          Real.exp (-1) ≤ 1 ^ 2 * Real.exp (-x 0) := by
        intro x hx
        have hx1 : x 0 ≤ 1 := (mem_boxDomain.mp hx 0).2
        simpa using Real.exp_le_exp.mpr (by linarith)
      have hge := setIntegral_mono_on (integrableOn_const (volume_boxDomain_ne_top aBar bBar))
        (hcont.integrableOn_compact (isCompact_boxDomain aBar bBar))
        (measurableSet_boxDomain aBar bBar) hlow
      have hconst : (∫ _ in boxDomain aBar bBar, Real.exp (-1)) = Real.exp (-1) := by
        simp [Measure.real, aBar, bBar, unitBox1D_volume_eq_one]
      linarith [Real.exp_pos (-1)]
    have hexp_lt : Real.exp (-1 * 1) < 1 := by simp
    nlinarith

end WitnessesAndErrata

end Papers.arxiv_2410_21890
