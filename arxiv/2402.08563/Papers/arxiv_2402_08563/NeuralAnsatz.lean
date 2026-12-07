module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Mukherjee, Melissa M. Stadt, Lena
   Podina, Mohammad Kohandel, Jun Liu, "Denoising Diffusion Restoration Tackles Forward and
   Inverse Problems for the Laplace Operator", arXiv:2402.08563 (v2),
   https://arxiv.org/abs/2402.08563v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2402_08563.LaplaceDefs
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.MLP.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Neural-Network Dirichlet Boundary Ansatz and Three-Hidden-Layer $\tanh$ MLP

This module formalizes the neural-network dataset construction for the 2D Dirichlet Poisson
problem $\Delta u = f$ on the unit square $\Omega = [0, 1]^2$ with homogeneous Dirichlet boundary
condition $u = 0$ on $\partial\Omega$:

1. **Dirichlet boundary envelope**: the 1D factor $e_1(x) = x(1 - x)$ and the 2D envelope
   $E(x, y) = x(1 - x) y(1 - y)$, which vanishes on $\partial\Omega$, is positive on $(0, 1)^2$,
   is smooth ($C^\omega$), and has exact Laplacian $\Delta E(x, y) = -2y(1 - y) - 2x(1 - x)$.
2. **Neural-network boundary ansatz**: $u(x, y) = g(x, y) x(1 - x) y(1 - y)$ satisfies $u = 0$ on
   $\partial\Omega$ for every $g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, preserves $C^2$
   and $C^n$ regularity, and solves the genuine $C^2$ Dirichlet Poisson problem with forcing
   $f = \Delta u$ whenever $g \in C^2([0, 1]^2)$.
3. **Hyperbolic tangent activation and arbitrary-width three-hidden-layer MLP**:
   using the canonical `TauCeti.Neuromanifold.MLPSpec` carrier, `threeHiddenLayerTanhSpec d₁ d₂ d₃`
   and `ThreeHiddenLayerTanhNet d₁ d₂ d₃` model a general 3-hidden-layer neural network
   $g_{\mathrm{NN}} : \mathbb{R}^2 \to \mathbb{R}$ with $\tanh$ hidden activations and scalar linear
   readout. We prove $C^\omega$ smoothness for arbitrary `MLPSpec ℝ L` realizations with smooth
   activations (`contDiff_mlpspec_realize`), deduce smoothness, differentiability, and genuine
   $C^2$ Dirichlet Poisson solutions for $g_{\mathrm{NN}}$ and $u = g_{\mathrm{NN}} \cdot E$, and
   provide a concrete non-degenerate width-$(2, 2, 2)$ witness.

## Main declarations

* `Papers.arxiv_2402_08563.dirichletEnvelope1D`, `Papers.arxiv_2402_08563.dirichletEnvelope`:
  1D and 2D Dirichlet boundary envelopes, derivatives, Laplacian, and $C^\omega$ smoothness.
* `Papers.arxiv_2402_08563.nnBoundaryAnsatz`, `Papers.arxiv_2402_08563.nnBoundaryForcing`,
  `Papers.arxiv_2402_08563.isPoissonSolution_nnBoundaryAnsatz`: boundary ansatz, forcing, and
  genuine $C^2$ Dirichlet Poisson solution theorem.
* `Papers.arxiv_2402_08563.tanhActivation`,
  `Papers.arxiv_2402_08563.threeHiddenLayerTanhSpec`,
  `Papers.arxiv_2402_08563.ThreeHiddenLayerTanhNet`,
  `Papers.arxiv_2402_08563.evalThreeHiddenLayerTanh`,
  `Papers.arxiv_2402_08563.contDiff_mlpspec_realize`,
  `Papers.arxiv_2402_08563.isPoissonSolution_threeHiddenLayerTanhNet`: $\tanh$ activation,
  canonical `MLPSpec` 3-hidden-layer MLP, smoothness, and Poisson solution theorem.
* `Papers.arxiv_2402_08563.sampleThreeHiddenLayerTanhNet`,
  `Papers.arxiv_2402_08563.sampleThreeHiddenLayerTanhNet_ansatz_center_pos`,
  `Papers.arxiv_2402_08563.isPoissonSolution_sampleThreeHiddenLayerTanhNet`: non-degenerate
  width-$(2, 2, 2)$ witness.

## Source correspondence

* `sec:data` (`colt2024-sample.tex:324-336`): analytical and neural-network dataset generation.
* `sec:nn_data` (`colt2024-sample.tex:673-689`): `dirichletEnvelope1D`, `dirichletEnvelope`,
  `nnBoundaryAnsatz`, `nnBoundaryForcing`, `isPoissonSolution_nnBoundaryAnsatz`, `tanhActivation`,
  `threeHiddenLayerTanhSpec`, `ThreeHiddenLayerTanhNet`, `evalThreeHiddenLayerTanh`,
  `isPoissonSolution_threeHiddenLayerTanhNet`.

## Formalization notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_08563

open Set

/-! ### 1. One- and Two-Dimensional Dirichlet Boundary Envelopes -/

/-- The 1D Dirichlet boundary factor $e_1(x) = x(1 - x)$, vanishing at $0$ and $1$. -/
def dirichletEnvelope1D (x : ℝ) : ℝ :=
  x * (1 - x)

theorem dirichletEnvelope1D_def (x : ℝ) : dirichletEnvelope1D x = x * (1 - x) := by rfl

@[simp]
theorem dirichletEnvelope1D_zero : dirichletEnvelope1D 0 = 0 := by
  simp [dirichletEnvelope1D_def]

@[simp]
theorem dirichletEnvelope1D_one : dirichletEnvelope1D 1 = 0 := by
  simp [dirichletEnvelope1D_def]

/-- Symmetry of the 1D Dirichlet envelope factor under $x \mapsto 1 - x$. -/
theorem dirichletEnvelope1D_symm (x : ℝ) : dirichletEnvelope1D (1 - x) = dirichletEnvelope1D x := by
  rw [dirichletEnvelope1D_def, dirichletEnvelope1D_def]
  ring

/-- The 1D Dirichlet envelope factor $x(1 - x)$ is nonnegative on $[0, 1]$. -/
theorem dirichletEnvelope1D_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ dirichletEnvelope1D x := by
  rw [dirichletEnvelope1D_def]
  exact mul_nonneg hx0 (sub_nonneg.mpr hx1)

/-- The 1D Dirichlet envelope factor $x(1 - x)$ is strictly positive on $(0, 1)$. -/
theorem dirichletEnvelope1D_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < dirichletEnvelope1D x := by
  rw [dirichletEnvelope1D_def]
  exact mul_pos hx0 (sub_pos.mpr hx1)

/-- First derivative $\frac{d}{dx}[x(1 - x)] = 1 - 2x$. -/
theorem hasDerivAt_dirichletEnvelope1D (x : ℝ) :
    HasDerivAt dirichletEnvelope1D (1 - 2 * x) x := by
  rw [show dirichletEnvelope1D = fun t : ℝ ↦ t * (1 - t) from funext dirichletEnvelope1D_def]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  convert hid.fun_mul ((hasDerivAt_const x (1 : ℝ)).fun_sub hid) using 1
  ring

/-- First derivative of `dirichletEnvelope1D`: $e_1'(x) = 1 - 2x$. -/
theorem deriv_dirichletEnvelope1D (x : ℝ) : deriv dirichletEnvelope1D x = 1 - 2 * x :=
  (hasDerivAt_dirichletEnvelope1D x).deriv

/-- Second derivative $\frac{d^2}{dx^2}[x(1 - x)] = -2$. -/
theorem hasDerivAt_deriv_dirichletEnvelope1D (x : ℝ) :
    HasDerivAt (deriv dirichletEnvelope1D) (-2) x := by
  rw [show deriv dirichletEnvelope1D = fun t : ℝ ↦ 1 - 2 * t from funext deriv_dirichletEnvelope1D]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  convert (hasDerivAt_const x (1 : ℝ)).sub (hid.const_mul (2 : ℝ)) using 1
  ring

/-- Second derivative of `dirichletEnvelope1D`: $e_1''(x) = -2$. -/
theorem deriv2_dirichletEnvelope1D (x : ℝ) : deriv (deriv dirichletEnvelope1D) x = -2 :=
  (hasDerivAt_deriv_dirichletEnvelope1D x).deriv

/-- The 1D Dirichlet envelope factor $e_1(x) = x(1 - x)$ is smooth ($C^\omega$) on $\mathbb{R}$. -/
theorem contDiff_dirichletEnvelope1D : ContDiff ℝ ⊤ dirichletEnvelope1D := by
  rw [show dirichletEnvelope1D = fun t : ℝ ↦ t * (1 - t) from funext dirichletEnvelope1D_def]
  exact contDiff_id.mul (contDiff_const.sub contDiff_id)

/-- The 2D Dirichlet boundary envelope $E(x, y) = x(1 - x)y(1 - y)$ on $\mathbb{R}^2$. -/
def dirichletEnvelope (p : ℝ × ℝ) : ℝ :=
  p.1 * (1 - p.1) * p.2 * (1 - p.2)

theorem dirichletEnvelope_def (p : ℝ × ℝ) :
    dirichletEnvelope p = p.1 * (1 - p.1) * p.2 * (1 - p.2) := by rfl

/-- Factorization of the 2D Dirichlet boundary envelope: $E(x, y) = e_1(x) e_1(y)$. -/
theorem dirichletEnvelope_eq_mul (p : ℝ × ℝ) :
    dirichletEnvelope p = dirichletEnvelope1D p.1 * dirichletEnvelope1D p.2 := by
  rw [dirichletEnvelope_def, dirichletEnvelope1D_def, dirichletEnvelope1D_def]
  ring

/-- Symmetry of the 2D Dirichlet boundary envelope under coordinate swap $(x, y) \mapsto (y, x)$. -/
theorem dirichletEnvelope_swap (p : ℝ × ℝ) : dirichletEnvelope p.swap = dirichletEnvelope p := by
  rw [dirichletEnvelope_def, dirichletEnvelope_def]
  dsimp [Prod.swap]
  ring

/-- The 2D Dirichlet boundary envelope vanishes on the entire boundary $\partial\Omega$. -/
theorem dirichletEnvelope_isDirichletZero : IsDirichletZero dirichletEnvelope := by
  rw [isDirichletZero_iff]
  intro p hp
  rw [mem_unitSquareBoundary_iff] at hp
  rw [dirichletEnvelope_eq_mul]
  rcases hp.2 with h | h | h | h <;> simp [h]

/-- On the unit square $\Omega = [0, 1]^2$, the Dirichlet boundary envelope is nonnegative. -/
theorem dirichletEnvelope_nonneg_on_unitSquare {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    0 ≤ dirichletEnvelope p := by
  rw [mem_unitSquare_iff] at hp
  rw [dirichletEnvelope_eq_mul]
  exact mul_nonneg (dirichletEnvelope1D_nonneg hp.1.1 hp.1.2)
    (dirichletEnvelope1D_nonneg hp.2.1 hp.2.2)

/-- On the open interior $(0, 1)^2$, the Dirichlet boundary envelope is strictly positive. -/
theorem dirichletEnvelope_pos_on_interior {p : ℝ × ℝ} (hp : p ∈ unitSquareInterior) :
    0 < dirichletEnvelope p := by
  rw [mem_unitSquareInterior_iff] at hp
  rw [dirichletEnvelope_eq_mul]
  exact mul_pos (dirichletEnvelope1D_pos hp.1.1 hp.1.2) (dirichletEnvelope1D_pos hp.2.1 hp.2.2)

/-- Value of the Dirichlet boundary envelope at the center $(1/2, 1/2)$ of the unit square. -/
theorem dirichletEnvelope_center : dirichletEnvelope (1 / 2, 1 / 2) = 1 / 16 := by
  rw [dirichletEnvelope_def]
  norm_num

/-- The 2D Dirichlet boundary envelope $E(x, y) = x(1 - x)y(1 - y)$ is smooth ($C^\omega$) on
$\mathbb{R}^2$. -/
theorem contDiff_dirichletEnvelope : ContDiff ℝ ⊤ dirichletEnvelope := by
  rw [show dirichletEnvelope = fun q ↦ dirichletEnvelope1D q.1 * dirichletEnvelope1D q.2 from
    funext dirichletEnvelope_eq_mul]
  exact (contDiff_dirichletEnvelope1D.comp contDiff_fst).mul
    (contDiff_dirichletEnvelope1D.comp contDiff_snd)

/-- First partial derivative $\partial_x [x(1 - x)y(1 - y)] = (1 - 2x)y(1 - y)$. -/
theorem partialX_dirichletEnvelope (p : ℝ × ℝ) :
    partialX dirichletEnvelope p = (1 - 2 * p.1) * p.2 * (1 - p.2) := by
  rw [show dirichletEnvelope = fun q ↦ dirichletEnvelope1D q.1 * dirichletEnvelope1D q.2 from
    funext dirichletEnvelope_eq_mul, partialX_mul_separable, deriv_dirichletEnvelope1D,
    dirichletEnvelope1D_def]
  ring

/-- First partial derivative $\partial_y [x(1 - x)y(1 - y)] = x(1 - x)(1 - 2y)$. -/
theorem partialY_dirichletEnvelope (p : ℝ × ℝ) :
    partialY dirichletEnvelope p = p.1 * (1 - p.1) * (1 - 2 * p.2) := by
  rw [show dirichletEnvelope = fun q ↦ dirichletEnvelope1D q.1 * dirichletEnvelope1D q.2 from
    funext dirichletEnvelope_eq_mul, partialY_mul_separable, deriv_dirichletEnvelope1D,
    dirichletEnvelope1D_def]

/-- Second partial derivative $\partial_x^2 [x(1 - x)y(1 - y)] = -2y(1 - y)$. -/
theorem partialXX_dirichletEnvelope (p : ℝ × ℝ) :
    partialXX dirichletEnvelope p = -2 * p.2 * (1 - p.2) := by
  rw [show dirichletEnvelope = fun q ↦ dirichletEnvelope1D q.1 * dirichletEnvelope1D q.2 from
    funext dirichletEnvelope_eq_mul, partialXX_mul_separable, deriv2_dirichletEnvelope1D,
    dirichletEnvelope1D_def]
  ring

/-- Second partial derivative $\partial_y^2 [x(1 - x)y(1 - y)] = -2x(1 - x)$. -/
theorem partialYY_dirichletEnvelope (p : ℝ × ℝ) :
    partialYY dirichletEnvelope p = -2 * p.1 * (1 - p.1) := by
  rw [show dirichletEnvelope = fun q ↦ dirichletEnvelope1D q.1 * dirichletEnvelope1D q.2 from
    funext dirichletEnvelope_eq_mul, partialYY_mul_separable, deriv2_dirichletEnvelope1D,
    dirichletEnvelope1D_def]
  ring

/-- Exact 2D Laplacian $\Delta [x(1 - x)y(1 - y)] = -2y(1 - y) - 2x(1 - x)$. -/
theorem laplacian2D_dirichletEnvelope (p : ℝ × ℝ) :
    laplacian2D dirichletEnvelope p = -2 * p.2 * (1 - p.2) - 2 * p.1 * (1 - p.1) := by
  rw [laplacian2D_def, partialXX_dirichletEnvelope, partialYY_dirichletEnvelope]
  ring

/-! ### 2. Neural-Network Dirichlet Boundary Ansatz and $C^2$ Poisson Solutions -/

/-- The neural-network Dirichlet boundary ansatz
$u(x, y) = g_{\mathrm{NN}}(x, y) x(1 - x) y(1 - y)$ enforcing $u = 0$ on $\partial\Omega$. -/
def nnBoundaryAnsatz (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  g p * p.1 * (1 - p.1) * p.2 * (1 - p.2)

theorem nnBoundaryAnsatz_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nnBoundaryAnsatz g p = g p * p.1 * (1 - p.1) * p.2 * (1 - p.2) := by rfl

/-- Factorization of `nnBoundaryAnsatz` as the product of $g$ with `dirichletEnvelope`. -/
theorem nnBoundaryAnsatz_eq_mul_dirichletEnvelope (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nnBoundaryAnsatz g p = g p * dirichletEnvelope p := by
  rw [nnBoundaryAnsatz_def, dirichletEnvelope_def]
  ring

/-- For every $g : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, the boundary ansatz vanishes on
$\partial\Omega$. -/
theorem nnBoundaryAnsatz_isDirichletZero (g : ℝ × ℝ → ℝ) :
    IsDirichletZero (nnBoundaryAnsatz g) := by
  rw [isDirichletZero_iff]
  intro p hp
  rw [nnBoundaryAnsatz_eq_mul_dirichletEnvelope,
    isDirichletZero_iff.mp dirichletEnvelope_isDirichletZero p hp, mul_zero]

/-- If $g \in C^2([0, 1]^2)$, then `nnBoundaryAnsatz g` is $C^2$ on $[0, 1]^2$. -/
theorem contDiffOn_nnBoundaryAnsatz {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare) :
    ContDiffOn ℝ 2 (nnBoundaryAnsatz g) unitSquare := by
  rw [show nnBoundaryAnsatz g = fun q ↦ g q * dirichletEnvelope q from
    funext (nnBoundaryAnsatz_eq_mul_dirichletEnvelope g)]
  exact hg.mul (contDiff_dirichletEnvelope.of_le le_top).contDiffOn

/-- If $g$ is $C^n$ on $\mathbb{R}^2$, then `nnBoundaryAnsatz g` is also $C^n$ on $\mathbb{R}^2$. -/
theorem contDiff_nnBoundaryAnsatz {g : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (nnBoundaryAnsatz g) := by
  rw [show nnBoundaryAnsatz g = fun q ↦ g q * dirichletEnvelope q from
    funext (nnBoundaryAnsatz_eq_mul_dirichletEnvelope g)]
  exact hg.mul (contDiff_dirichletEnvelope.of_le le_top)

/-- The forcing term $f = \Delta u$ associated to the neural-network boundary ansatz. -/
noncomputable def nnBoundaryForcing (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  laplacian2D (nnBoundaryAnsatz g) p

theorem nnBoundaryForcing_def (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nnBoundaryForcing g p = laplacian2D (nnBoundaryAnsatz g) p := by rfl

/-- For the constant network $g \equiv 1$, the boundary forcing equals $\Delta E$. -/
theorem nnBoundaryForcing_const_one (p : ℝ × ℝ) :
    nnBoundaryForcing (fun _ ↦ 1) p = -2 * p.2 * (1 - p.2) - 2 * p.1 * (1 - p.1) := by
  have h1 : nnBoundaryAnsatz (fun _ ↦ 1) = dirichletEnvelope := by
    ext q
    simp [nnBoundaryAnsatz_eq_mul_dirichletEnvelope]
  rw [nnBoundaryForcing_def, h1, laplacian2D_dirichletEnvelope]

/-- For any $g \in C^2([0, 1]^2)$, `(nnBoundaryAnsatz g, nnBoundaryForcing g)` is a classical
$C^2$ solution of the 2D Dirichlet Poisson problem on $[0, 1]^2$. -/
theorem isPoissonSolution_nnBoundaryAnsatz {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g unitSquare) :
    IsPoissonSolution (nnBoundaryAnsatz g) (nnBoundaryForcing g) :=
  isPoissonSolution_of_contDiffOn (contDiffOn_nnBoundaryAnsatz hg)
    (nnBoundaryAnsatz_isDirichletZero g) (fun _ _ ↦ rfl)

/-! ### 3. Hyperbolic Tangent Activation and Arbitrary-Width 3-Hidden-Layer MLP -/

/-- The hyperbolic tangent activation function $\tanh(x) = \frac{e^x - e^{-x}}{e^x + e^{-x}}$,
matching `TauCeti.Neuromanifold.tanhActivation`. -/
noncomputable def tanhActivation (x : ℝ) : ℝ :=
  Real.tanh x

theorem tanhActivation_def (x : ℝ) : tanhActivation x = Real.tanh x := by rfl

/-- Relation between `tanhActivation` and `TauCeti.Neuromanifold.tanhActivation`. -/
theorem tanhActivation_eq_neuromanifold {ι : Type*} (p : PUnit) (v : ι → ℝ) (i : ι) :
    tanhActivation (v i) = TauCeti.Neuromanifold.tanhActivation p v i := by
  rw [tanhActivation_def, TauCeti.Neuromanifold.tanhActivation_apply]

/-- Exponential quotient representation of `tanhActivation`. -/
theorem tanhActivation_eq_exp (x : ℝ) :
    tanhActivation x = (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) :=
  Real.tanh_eq x

@[simp]
theorem tanhActivation_zero : tanhActivation 0 = 0 :=
  Real.tanh_zero

/-- The $\tanh$ activation function is strictly positive on $(0, \infty)$. -/
theorem tanhActivation_pos {x : ℝ} (hx : 0 < x) : 0 < tanhActivation x := by
  rw [tanhActivation_def, ← Real.tanh_zero]
  exact Real.tanh_strictMono hx

/-- First derivative $\frac{d}{dx}\tanh(x) = 1 - \tanh^2(x)$ at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_tanhActivation (x : ℝ) :
    HasDerivAt tanhActivation (1 - (tanhActivation x) ^ 2) x := by
  rw [show tanhActivation = Real.tanh from funext tanhActivation_def, Real.one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh x

/-- Derivative of `tanhActivation`: $\tanh'(x) = 1 - \tanh^2(x)$. -/
theorem deriv_tanhActivation (x : ℝ) : deriv tanhActivation x = 1 - (tanhActivation x) ^ 2 :=
  (hasDerivAt_tanhActivation x).deriv

/-- The $\tanh$ activation function is smooth ($C^\omega$) everywhere on $\mathbb{R}$. -/
theorem contDiff_tanhActivation : ContDiff ℝ ⊤ tanhActivation := by
  rw [show tanhActivation = Real.tanh from funext tanhActivation_def]
  exact Real.contDiff_tanh

/-- The $\tanh$ activation function is differentiable everywhere on $\mathbb{R}$. -/
theorem differentiable_tanhActivation : Differentiable ℝ tanhActivation :=
  fun x ↦ (hasDerivAt_tanhActivation x).differentiableAt

/-- Any layer activation of an `MLPSpec ℝ L` is smooth of order `n` when every hidden activation is
smooth of order `n`. -/
theorem contDiff_mlpspec_layerActivation {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    {n : WithTop ℕ∞} (hact : ∀ j, ContDiff ℝ n (A.activation j)) (i : Fin L) :
    ContDiff ℝ n (A.layerActivation i) := by
  by_cases hi : i.val + 1 < L
  · rw [A.layerActivation_of_lt i hi]
    exact hact ⟨i.val, by omega⟩
  · rw [A.layerActivation_of_val_add_one_eq i (by omega)]
    exact contDiff_id

/-- Every prefix evaluation `A.evalPrefix θ · i` of an arbitrary `TauCeti.Neuromanifold.MLPSpec`
with `ContDiff ℝ n` hidden activations is `ContDiff ℝ n` on `Fin (A.width 0) → ℝ`. -/
theorem contDiff_mlpspec_evalPrefix {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) {n : WithTop ℕ∞} (hact : ∀ j, ContDiff ℝ n (A.activation j))
    (i : Fin (L + 1)) :
    ContDiff ℝ n (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x i) := by
  induction i using Fin.induction with
  | zero =>
    rw [show (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x 0) = id from
      funext fun x ↦ A.evalPrefix_zero θ x]
    exact contDiff_id
  | succ k ih =>
    rw [show (fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x k.succ) =
        fun x j ↦ A.layerActivation k
          ((Matrix.mulVec (θ k).1 (A.evalPrefix θ x k.castSucc)) j + (θ k).2 j)
      from funext fun x ↦ A.evalPrefix_succ θ x k]
    rw [contDiff_pi]
    intro j
    have hmul : ContDiff ℝ n
        (fun x : Fin (A.width 0) → ℝ ↦
          (Matrix.mulVec (θ k).1 (A.evalPrefix θ x k.castSucc)) j) := by
      simp_rw [Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
      exact ContDiff.sum fun r _ ↦
        contDiff_const.mul ((contDiff_apply ℝ (fun _ ↦ ℝ) r).comp ih)
    exact (contDiff_mlpspec_layerActivation A hact k).comp (hmul.add contDiff_const)

/-- The realization map `A.realize θ` of any `TauCeti.Neuromanifold.MLPSpec` with smooth hidden
activations is `ContDiff ℝ n` (in particular $C^\omega$ for `n = ⊤`) on `Fin (A.width 0) → ℝ`. -/
theorem contDiff_mlpspec_realize {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (θ : A.Parameters) {n : WithTop ℕ∞} (hact : ∀ j, ContDiff ℝ n (A.activation j)) :
    ContDiff ℝ n (A.realize θ) := by
  rw [show A.realize θ = fun x : Fin (A.width 0) → ℝ ↦ A.evalPrefix θ x (Fin.last L) from
    funext (A.realize_def θ)]
  exact contDiff_mlpspec_evalPrefix A θ hact (Fin.last L)

/-- Canonical 3-hidden-layer $\tanh$ MLP specification with input dimension $2$, hidden widths
$(d_1, d_2, d_3)$, and scalar linear readout (`TauCeti.Neuromanifold.MLPSpec`). -/
@[expose] noncomputable def threeHiddenLayerTanhSpec (d₁ d₂ d₃ : ℕ) :
    TauCeti.Neuromanifold.MLPSpec ℝ 4 where
  width := ![2, d₁, d₂, d₃, 1]
  activation := fun _ ↦ Real.tanh

theorem threeHiddenLayerTanhSpec_width (d₁ d₂ d₃ : ℕ) :
    (threeHiddenLayerTanhSpec d₁ d₂ d₃).width = ![2, d₁, d₂, d₃, 1] := by
  rfl

theorem threeHiddenLayerTanhSpec_activation (d₁ d₂ d₃ : ℕ) (j : Fin 3) :
    (threeHiddenLayerTanhSpec d₁ d₂ d₃).activation j = Real.tanh := by
  rfl

/-- Parameter space of an arbitrary-width 3-hidden-layer $\tanh$ MLP on $\mathbb{R}^2$. -/
abbrev ThreeHiddenLayerTanhNet (d₁ d₂ d₃ : ℕ) : Type :=
  (threeHiddenLayerTanhSpec d₁ d₂ d₃).Parameters

/-- Forward scalar evaluation $g_{\mathrm{NN}}(x, y) : \mathbb{R}^2 \to \mathbb{R}$ of a
three-hidden-layer $\tanh$ MLP via `TauCeti.Neuromanifold.MLPSpec.realize`. -/
noncomputable def evalThreeHiddenLayerTanh {d₁ d₂ d₃ : ℕ}
    (net : ThreeHiddenLayerTanhNet d₁ d₂ d₃) (p : ℝ × ℝ) : ℝ :=
  (threeHiddenLayerTanhSpec d₁ d₂ d₃).realize net ![p.1, p.2] ⟨0,
    by simp [threeHiddenLayerTanhSpec]⟩

theorem evalThreeHiddenLayerTanh_def {d₁ d₂ d₃ : ℕ}
    (net : ThreeHiddenLayerTanhNet d₁ d₂ d₃) (p : ℝ × ℝ) :
    evalThreeHiddenLayerTanh net p =
      (threeHiddenLayerTanhSpec d₁ d₂ d₃).realize net ![p.1, p.2]
        ⟨0, by simp [threeHiddenLayerTanhSpec]⟩ := by
  rfl

/-- Coordinate embedding $p \mapsto ![p.1, p.2]$ from $\mathbb{R} \times \mathbb{R}$ into
`Fin 2 → ℝ` is smooth ($C^\omega$). -/
private theorem contDiff_pairToFin2 :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd

/-- Every arbitrary-width three-hidden-layer $\tanh$ network is smooth ($C^\omega$) on
$\mathbb{R}^2$. -/
theorem contDiff_evalThreeHiddenLayerTanh {d₁ d₂ d₃ : ℕ}
    (net : ThreeHiddenLayerTanhNet d₁ d₂ d₃) :
    ContDiff ℝ ⊤ (evalThreeHiddenLayerTanh net) := by
  rw [show evalThreeHiddenLayerTanh net = fun p : ℝ × ℝ ↦
      (threeHiddenLayerTanhSpec d₁ d₂ d₃).realize net ![p.1, p.2]
        ⟨0, by simp [threeHiddenLayerTanhSpec]⟩ from
    funext (evalThreeHiddenLayerTanh_def net)]
  have hreal : ContDiff ℝ ⊤ ((threeHiddenLayerTanhSpec d₁ d₂ d₃).realize net) :=
    contDiff_mlpspec_realize (threeHiddenLayerTanhSpec d₁ d₂ d₃) net fun j ↦ by
      rw [threeHiddenLayerTanhSpec_activation]
      exact Real.contDiff_tanh
  exact (contDiff_apply ℝ (fun _ ↦ ℝ) ⟨0, by simp [threeHiddenLayerTanhSpec]⟩).comp
    (hreal.comp contDiff_pairToFin2)

/-- Every arbitrary-width three-hidden-layer $\tanh$ network is differentiable on $\mathbb{R}^2$. -/
theorem differentiable_evalThreeHiddenLayerTanh {d₁ d₂ d₃ : ℕ}
    (net : ThreeHiddenLayerTanhNet d₁ d₂ d₃) :
    Differentiable ℝ (evalThreeHiddenLayerTanh net) :=
  (contDiff_evalThreeHiddenLayerTanh net).differentiable (by simp)

/-- The Dirichlet boundary ansatz of any three-hidden-layer $\tanh$ network is smooth ($C^\omega$)
on $\mathbb{R}^2$. -/
theorem contDiff_nnBoundaryAnsatz_threeHiddenLayerTanhNet {d₁ d₂ d₃ : ℕ}
    (net : ThreeHiddenLayerTanhNet d₁ d₂ d₃) :
    ContDiff ℝ ⊤ (nnBoundaryAnsatz (evalThreeHiddenLayerTanh net)) :=
  contDiff_nnBoundaryAnsatz (contDiff_evalThreeHiddenLayerTanh net)

/-- The Dirichlet boundary ansatz of any three-hidden-layer $\tanh$ network is differentiable
everywhere on $\mathbb{R}^2$. -/
theorem differentiable_nnBoundaryAnsatz_threeHiddenLayerTanhNet {d₁ d₂ d₃ : ℕ}
    (net : ThreeHiddenLayerTanhNet d₁ d₂ d₃) :
    Differentiable ℝ (nnBoundaryAnsatz (evalThreeHiddenLayerTanh net)) :=
  (contDiff_nnBoundaryAnsatz_threeHiddenLayerTanhNet net).differentiable (by simp)

/-- Every arbitrary-width three-hidden-layer $\tanh$ network produces a classical $C^2$ solution of
the 2D Dirichlet Poisson problem on $[0, 1]^2$. -/
theorem isPoissonSolution_threeHiddenLayerTanhNet {d₁ d₂ d₃ : ℕ}
    (net : ThreeHiddenLayerTanhNet d₁ d₂ d₃) :
    IsPoissonSolution (nnBoundaryAnsatz (evalThreeHiddenLayerTanh net))
      (nnBoundaryForcing (evalThreeHiddenLayerTanh net)) :=
  isPoissonSolution_nnBoundaryAnsatz
    ((contDiff_evalThreeHiddenLayerTanh net).of_le le_top).contDiffOn

/-! ### 4. Concrete Non-Degenerate Width-$(2, 2, 2)$ Witness -/

/-- A concrete non-degenerate width-$(2, 2, 2)$ three-hidden-layer $\tanh$ neural network with
strictly positive weights and zero readout bias. -/
noncomputable def sampleThreeHiddenLayerTanhNet : ThreeHiddenLayerTanhNet 2 2 2
  | ⟨0, _⟩ => (Matrix.of ![ ![1, 1 / 2], ![1 / 2, 1] ], ![1 / 4, 1 / 2])
  | ⟨1, _⟩ => (Matrix.of ![ ![1, 1 / 2], ![1 / 2, 1] ], ![0, 1 / 4])
  | ⟨2, _⟩ => (Matrix.of ![ ![1, 1 / 2], ![1 / 2, 1] ], ![1 / 4, 0])
  | ⟨3, _⟩ => (Matrix.of ![ ![1, 1 / 2] ], ![0])

/-- Width of `threeHiddenLayerTanhSpec d₁ d₂ d₃` at input layer `0`. -/
private theorem spec_width_0 (d₁ d₂ d₃ : ℕ) :
    (threeHiddenLayerTanhSpec d₁ d₂ d₃).width 0 = 2 := by
  simp [threeHiddenLayerTanhSpec]

/-- Width of `threeHiddenLayerTanhSpec 2 2 2` at layer `i`. -/
private theorem sample_width_1 : (threeHiddenLayerTanhSpec 2 2 2).width 1 = 2 := by
  simp [threeHiddenLayerTanhSpec]

private theorem sample_width_2 : (threeHiddenLayerTanhSpec 2 2 2).width 2 = 2 := by
  simp [threeHiddenLayerTanhSpec]

private theorem sample_width_3 : (threeHiddenLayerTanhSpec 2 2 2).width 3 = 2 := by
  simp [threeHiddenLayerTanhSpec]

private theorem sample_width_4 :
    (threeHiddenLayerTanhSpec 2 2 2).width (Fin.last 4) = 1 := by
  simp [threeHiddenLayerTanhSpec]

/-- Explicit entry formula for layer 0 of `sampleThreeHiddenLayerTanhNet`. -/
private theorem sampleNet_0_eq (v : Fin ((threeHiddenLayerTanhSpec 2 2 2).width 0) → ℝ)
    (i : Fin 2) :
    (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v 1
        (Fin.cast sample_width_1.symm i) =
      Real.tanh
        (((![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] : Fin 2 → Fin 2 → ℝ) i 0) *
            v (Fin.cast (spec_width_0 2 2 2).symm 0) +
         ((![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] : Fin 2 → Fin 2 → ℝ) i 1) *
            v (Fin.cast (spec_width_0 2 2 2).symm 1) +
         (![(1 / 4 : ℝ), 1 / 2] : Fin 2 → ℝ) i) := by
  have h1 := congrFun (TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ
    (threeHiddenLayerTanhSpec 2 2 2) sampleThreeHiddenLayerTanhNet v 0)
    (Fin.cast sample_width_1.symm i)
  rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt _ _ (by decide),
    threeHiddenLayerTanhSpec_activation] at h1
  simp only [Fin.castSucc_zero, TauCeti.Neuromanifold.MLPSpec.evalPrefix_zero] at h1
  change (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v 1
      (Fin.cast sample_width_1.symm i) =
    Real.tanh ((Matrix.mulVec (sampleThreeHiddenLayerTanhNet 0).1 v)
      (Fin.cast sample_width_1.symm i) +
      (sampleThreeHiddenLayerTanhNet 0).2 (Fin.cast sample_width_1.symm i)) at h1
  rw [h1]
  congr 1
  rw [Matrix.mulVec_apply, dotProduct]
  have hsum :
      (∑ r : Fin ((threeHiddenLayerTanhSpec 2 2 2).width (0 : Fin 4).castSucc),
          (sampleThreeHiddenLayerTanhNet 0).1.row (Fin.cast sample_width_1.symm i) r * v r) =
        ∑ r : Fin 2,
          (![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] : Fin 2 → Fin 2 → ℝ) i r *
            v (Fin.cast (spec_width_0 2 2 2).symm r) :=
    Fintype.sum_equiv (finCongr (spec_width_0 2 2 2)).symm _ _ fun r ↦ rfl
  rw [hsum, Fin.sum_univ_two]
  rfl

/-- Explicit entry formula for layer 1 of `sampleThreeHiddenLayerTanhNet`. -/
private theorem sampleNet_1_eq (v : Fin ((threeHiddenLayerTanhSpec 2 2 2).width 0) → ℝ)
    (j : Fin 2) :
    (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v 2
        (Fin.cast sample_width_2.symm j) =
      Real.tanh
        (((![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] : Fin 2 → Fin 2 → ℝ) j 0) *
            (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v 1
              (Fin.cast sample_width_1.symm 0) +
         ((![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] : Fin 2 → Fin 2 → ℝ) j 1) *
            (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v 1
              (Fin.cast sample_width_1.symm 1) +
         (![(0 : ℝ), 1 / 4] : Fin 2 → ℝ) j) := by
  have h2 := congrFun (TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ
    (threeHiddenLayerTanhSpec 2 2 2) sampleThreeHiddenLayerTanhNet v 1)
    (Fin.cast sample_width_2.symm j)
  rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt _ _ (by decide),
    threeHiddenLayerTanhSpec_activation] at h2
  refine h2.trans (congrArg Real.tanh ?_)
  rw [Matrix.mulVec_apply, dotProduct]
  have hsum :
      (∑ r : Fin ((threeHiddenLayerTanhSpec 2 2 2).width (1 : Fin 4).castSucc),
          (sampleThreeHiddenLayerTanhNet 1).1.row (Fin.cast sample_width_2.symm j) r *
            (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v
              (1 : Fin 4).castSucc r) =
        ∑ r : Fin 2,
          (![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] : Fin 2 → Fin 2 → ℝ) j r *
            (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v 1
              (Fin.cast sample_width_1.symm r) :=
    Fintype.sum_equiv (finCongr sample_width_1).symm _ _ fun r ↦ rfl
  rw [hsum, Fin.sum_univ_two]
  rfl

/-- Explicit entry formula for layer 2 of `sampleThreeHiddenLayerTanhNet`. -/
private theorem sampleNet_2_eq (v : Fin ((threeHiddenLayerTanhSpec 2 2 2).width 0) → ℝ)
    (k : Fin 2) :
    (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v 3
        (Fin.cast sample_width_3.symm k) =
      Real.tanh
        (((![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] : Fin 2 → Fin 2 → ℝ) k 0) *
            (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v 2
              (Fin.cast sample_width_2.symm 0) +
         ((![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] : Fin 2 → Fin 2 → ℝ) k 1) *
            (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v 2
              (Fin.cast sample_width_2.symm 1) +
         (![(1 / 4 : ℝ), 0] : Fin 2 → ℝ) k) := by
  have h3 := congrFun (TauCeti.Neuromanifold.MLPSpec.evalPrefix_succ
    (threeHiddenLayerTanhSpec 2 2 2) sampleThreeHiddenLayerTanhNet v 2)
    (Fin.cast sample_width_3.symm k)
  rw [TauCeti.Neuromanifold.MLPSpec.layerActivation_of_lt _ _ (by decide),
    threeHiddenLayerTanhSpec_activation] at h3
  refine h3.trans (congrArg Real.tanh ?_)
  rw [Matrix.mulVec_apply, dotProduct]
  have hsum :
      (∑ r : Fin ((threeHiddenLayerTanhSpec 2 2 2).width (2 : Fin 4).castSucc),
          (sampleThreeHiddenLayerTanhNet 2).1.row (Fin.cast sample_width_3.symm k) r *
            (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v
              (2 : Fin 4).castSucc r) =
        ∑ r : Fin 2,
          (![![(1 : ℝ), 1 / 2], ![1 / 2, 1]] : Fin 2 → Fin 2 → ℝ) k r *
            (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet v 2
              (Fin.cast sample_width_2.symm r) :=
    Fintype.sum_equiv (finCongr sample_width_2).symm _ _ fun r ↦ rfl
  rw [hsum, Fin.sum_univ_two]
  rfl

/-- Explicit readout formula for `sampleThreeHiddenLayerTanhNet`. -/
private theorem sampleNet_eval_eq (p : ℝ × ℝ) :
    evalThreeHiddenLayerTanh sampleThreeHiddenLayerTanhNet p =
      1 * (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet
          ![p.1, p.2] 3 (Fin.cast sample_width_3.symm 0) +
        (1 / 2) * (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet
          ![p.1, p.2] 3 (Fin.cast sample_width_3.symm 1) := by
  have h4 := congrFun (TauCeti.Neuromanifold.MLPSpec.realize_succ
    (threeHiddenLayerTanhSpec 2 2 2) sampleThreeHiddenLayerTanhNet ![p.1, p.2])
    ⟨0, by simp [threeHiddenLayerTanhSpec]⟩
  have heq : evalThreeHiddenLayerTanh sampleThreeHiddenLayerTanhNet p =
      (threeHiddenLayerTanhSpec 2 2 2).realize sampleThreeHiddenLayerTanhNet ![p.1, p.2]
        ⟨0, by simp [threeHiddenLayerTanhSpec]⟩ := rfl
  rw [heq, h4, Pi.add_apply, Matrix.mulVec_apply, dotProduct]
  have hsum :
      (∑ r : Fin ((threeHiddenLayerTanhSpec 2 2 2).width (Fin.last 3).castSucc),
          (sampleThreeHiddenLayerTanhNet (Fin.last 3)).1.row
            ⟨0, by simp [threeHiddenLayerTanhSpec]⟩ r *
            (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet
              ![p.1, p.2] (Fin.last 3).castSucc r) =
        ∑ r : Fin 2,
          (![(1 : ℝ), 1 / 2] : Fin 2 → ℝ) r *
            (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet
              ![p.1, p.2] 3 (Fin.cast sample_width_3.symm r) :=
    Fintype.sum_equiv (finCongr sample_width_3).symm _ _ fun r ↦ rfl
  rw [hsum, Fin.sum_univ_two]
  have hbias : (sampleThreeHiddenLayerTanhNet (Fin.last 3)).2
      ⟨0, by simp [threeHiddenLayerTanhSpec]⟩ = 0 := rfl
  rw [hbias, add_zero]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- At the center $(1/2, 1/2)$, the boundary ansatz induced by `sampleThreeHiddenLayerTanhNet` is
strictly positive, witnessing non-degeneracy of the three-hidden-layer $\tanh$ Poisson ansatz. -/
theorem sampleThreeHiddenLayerTanhNet_ansatz_center_pos :
    0 < nnBoundaryAnsatz (evalThreeHiddenLayerTanh sampleThreeHiddenLayerTanhNet)
      (1 / 2, 1 / 2) := by
  let x₀ : Fin ((threeHiddenLayerTanhSpec 2 2 2).width 0) → ℝ := ![1 / 2, 1 / 2]
  have hx₀0 : x₀ (Fin.cast (spec_width_0 2 2 2).symm 0) = 1 / 2 := rfl
  have hx₀1 : x₀ (Fin.cast (spec_width_0 2 2 2).symm 1) = 1 / 2 := rfl
  have hh₁ : ∀ i : Fin 2,
      0 < (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet x₀ 1
        (Fin.cast sample_width_1.symm i) := by
    intro i
    rw [sampleNet_0_eq, hx₀0, hx₀1, ← Real.tanh_zero]
    apply Real.tanh_strictMono
    fin_cases i <;> simp <;> norm_num
  have hh₂ : ∀ j : Fin 2,
      0 < (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet x₀ 2
        (Fin.cast sample_width_2.symm j) := by
    intro j
    rw [sampleNet_1_eq, ← Real.tanh_zero]
    apply Real.tanh_strictMono
    have h10 := hh₁ 0
    have h11 := hh₁ 1
    fin_cases j <;> simp <;> linarith
  have hh₃ : ∀ k : Fin 2,
      0 < (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet x₀ 3
        (Fin.cast sample_width_3.symm k) := by
    intro k
    rw [sampleNet_2_eq, ← Real.tanh_zero]
    apply Real.tanh_strictMono
    have h20 := hh₂ 0
    have h21 := hh₂ 1
    fin_cases k <;> simp <;> linarith
  have heval : 0 < evalThreeHiddenLayerTanh sampleThreeHiddenLayerTanhNet (1 / 2, 1 / 2) := by
    rw [sampleNet_eval_eq]
    have h30 := hh₃ 0
    have h31 := hh₃ 1
    change 0 < 1 * (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet x₀ 3
        (Fin.cast sample_width_3.symm 0) +
      (1 / 2) * (threeHiddenLayerTanhSpec 2 2 2).evalPrefix sampleThreeHiddenLayerTanhNet x₀ 3
        (Fin.cast sample_width_3.symm 1)
    linarith
  rw [nnBoundaryAnsatz_eq_mul_dirichletEnvelope, dirichletEnvelope_center]
  positivity

/-- The concrete width-$(2, 2, 2)$ network `sampleThreeHiddenLayerTanhNet` yields a classical $C^2$
solution of the 2D Dirichlet Poisson problem on $[0, 1]^2$. -/
theorem isPoissonSolution_sampleThreeHiddenLayerTanhNet :
    IsPoissonSolution (nnBoundaryAnsatz (evalThreeHiddenLayerTanh sampleThreeHiddenLayerTanhNet))
      (nnBoundaryForcing (evalThreeHiddenLayerTanh sampleThreeHiddenLayerTanhNet)) :=
  isPoissonSolution_threeHiddenLayerTanhNet sampleThreeHiddenLayerTanhNet

end Papers.arxiv_2402_08563
