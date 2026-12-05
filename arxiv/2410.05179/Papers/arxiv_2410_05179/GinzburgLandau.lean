module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mia Kyler, Eugene B. Kolomeisky,
   "Sarma-Bogomol'nyi equations in superconductivity", arXiv:2410.05179 (v1),
   https://arxiv.org/abs/2410.05179v1, DOI: https://doi.org/10.1007/s10948-025-07071-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Ginzburg-Landau Free Energy, Madelung Representation, and Length Scales

Formalizes Section II ("Statement of the problem", `sarma4.tex:47–102`) of Kyler and Kolomeisky,
*Sarma-Bogomol'nyi equations in superconductivity* (`arXiv:2410.05179v1`):

* 3D differential operators (`partialDeriv3D`, `cPartialDeriv3D`, `grad3D`, `div3D`, `curl3D`,
  `laplacian3D`, `covariantGrad3D`, `covariantLaplacian3D`) defined via Mathlib's `deriv` along
  coordinate slices on `Fin 3 → ℝ`.
* Eq. (1) (`\label{GL_functional}`, `sarma4.tex:50–55`): the Ginzburg-Landau (GL) free energy
  density `glFreeEnergyDensity3D` and volume integral `glFreeEnergyFunctional3D`, with magnetic
  field $\mathbf{H} = \nabla \times \mathbf{A}$ (`magneticField3D`).
* Eq. (2) (`\label{GL_equation}`, `sarma4.tex:60–62`): the first Ginzburg-Landau field equation
  `glEquationLHS3D` / `GLFieldEquation3D`.
* Eq. (3) (`\label{Ampere's_law}`, `sarma4.tex:64–66`): the supercurrent density
  `supercurrentDensity3D` and Ampère's law `AmpereLaw3D`.
* Eq. (4) (`\label{Madelung}`, `sarma4.tex:69–71`): the Madelung wave-function representation
  $\Psi(\mathbf{r}) = \sqrt{n(\mathbf{r})} e^{i\theta(\mathbf{r})}$ (`madelungWaveFunction`).
* Eq. (5) (`\label{GL_Madelung}`, `sarma4.tex:74–76`) and Eq. (6) (`\label{flow_velocity}`,
  `sarma4.tex:79–81`): the superconductive flow velocity `flowVelocity3D`, the Madelung free
  energy functional `glMadelungDensity3D` / `glMadelungFunctional3D`, and the equivalence theorem
  `glFreeEnergyDensity3D_madelung_eq` / `glFreeEnergyFunctional3D_madelung_eq`.
* Eqs. (7)–(9) (`\label{GL_equation_Madelung}`, `sarma4.tex:84–94`): the hydrodynamic GL
  equations in the
  Madelung representation (`MadelungGLEquation3D`, `StationaryContinuity3D`,
  `MadelungAmpereLaw3D`) and their equivalence with Eqs. (2) and (3) under the Madelung transform
  (`supercurrentDensity3D_madelung_eq`, `ampereLaw3D_madelung_iff`,
  `glFieldEquation3D_madelung_iff`).
* Eq. (10) (`\label{parameters}`, `sarma4.tex:99–101`): the coherence length $\xi$
  (`coherenceLength`), London penetration depth $\lambda$ (`londonDepth`), Ginzburg-Landau
  parameter $\kappa = \lambda / \xi$ (`glParameter`), and the Bogomol'nyi critical value
  $\kappa = 1/\sqrt{2}$ (`bogomolnyiPoint`).

## Main declarations

* `Papers.arxiv_2410_05179.glFreeEnergyDensity3D`
* `Papers.arxiv_2410_05179.glFreeEnergyFunctional3D`
* `Papers.arxiv_2410_05179.GLFieldEquation3D`
* `Papers.arxiv_2410_05179.AmpereLaw3D`
* `Papers.arxiv_2410_05179.madelungWaveFunction`
* `Papers.arxiv_2410_05179.flowVelocity3D`
* `Papers.arxiv_2410_05179.glFreeEnergyDensity3D_madelung_eq`
* `Papers.arxiv_2410_05179.supercurrentDensity3D_madelung_eq`
* `Papers.arxiv_2410_05179.ampereLaw3D_madelung_iff`
* `Papers.arxiv_2410_05179.glFieldEquation3D_madelung_iff`
* `Papers.arxiv_2410_05179.coherenceLength`
* `Papers.arxiv_2410_05179.londonDepth`
* `Papers.arxiv_2410_05179.glParameter`
* `Papers.arxiv_2410_05179.bogomolnyiPoint`
-/

public section

namespace Papers.arxiv_2410_05179

open MeasureTheory Complex Real Filter
open scoped BigOperators Topology

private lemma normSq_exp_I_mul_ofReal (x : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow]

/-! ### 3D Differential Operators via Coordinate-Slice Derivatives -/

/-- Partial derivative $\partial_i f(\mathbf{r})$ of a real scalar field $f : (\mathrm{Fin}\,3 \to
\mathbb{R}) \to \mathbb{R}$ with respect to coordinate $i \in \{0, 1, 2\}$, defined via Mathlib's
1D derivative `deriv` along the $i$-th coordinate line. -/
noncomputable def partialDeriv3D (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update r i t)) (r i)

theorem partialDeriv3D_def (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) :
    partialDeriv3D i f r = deriv (fun t : ℝ => f (Function.update r i t)) (r i) := by
  rfl

/-- Partial derivative $\partial_i \Psi(\mathbf{r})$ of a complex scalar field
$\Psi : (\mathrm{Fin}\,3 \to \mathbb{R}) \to \mathbb{C}$ with respect to coordinate
$i \in \{0, 1, 2\}$. -/
noncomputable def cPartialDeriv3D (i : Fin 3) (Ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) : ℂ :=
  deriv (fun t : ℝ => Ψ (Function.update r i t)) (r i)

theorem cPartialDeriv3D_def (i : Fin 3) (Ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) :
    cPartialDeriv3D i Ψ r = deriv (fun t : ℝ => Ψ (Function.update r i t)) (r i) := by
  rfl

/-- 3D gradient $\nabla f(\mathbf{r})$ of a real scalar field. -/
noncomputable def grad3D (f : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => partialDeriv3D i f r

@[simp]
theorem grad3D_apply (f : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    grad3D f r i = partialDeriv3D i f r := by
  rfl

/-- 3D divergence $\nabla \cdot \mathbf{V}(\mathbf{r}) = \sum_{i=0}^{2} \partial_i V_i(\mathbf{r})$
of a real vector field. -/
noncomputable def div3D (V : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, partialDeriv3D i (fun x => V x i) r

theorem div3D_def (V : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    div3D V r = ∑ i : Fin 3, partialDeriv3D i (fun x => V x i) r := by
  rfl

/-- 3D curl $(\nabla \times \mathbf{A})(\mathbf{r})$ of a real vector field
$\mathbf{A} : (\mathrm{Fin}\,3 \to \mathbb{R}) \to \mathrm{Fin}\,3 \to \mathbb{R}$. -/
noncomputable def curl3D (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv3D 1 (fun x => A x 2) r - partialDeriv3D 2 (fun x => A x 1) r,
    partialDeriv3D 2 (fun x => A x 0) r - partialDeriv3D 0 (fun x => A x 2) r,
    partialDeriv3D 0 (fun x => A x 1) r - partialDeriv3D 1 (fun x => A x 0) r]

@[simp]
theorem curl3D_zero (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    curl3D A r 0 =
      partialDeriv3D 1 (fun x => A x 2) r - partialDeriv3D 2 (fun x => A x 1) r := by
  rfl

@[simp]
theorem curl3D_one (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    curl3D A r 1 =
      partialDeriv3D 2 (fun x => A x 0) r - partialDeriv3D 0 (fun x => A x 2) r := by
  rfl

@[simp]
theorem curl3D_two (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    curl3D A r 2 =
      partialDeriv3D 0 (fun x => A x 1) r - partialDeriv3D 1 (fun x => A x 0) r := by
  rfl

/-- 3D scalar Laplacian $\nabla^2 f(\mathbf{r}) = \sum_{i=0}^{2} \partial_i^2 f(\mathbf{r})$. -/
noncomputable def laplacian3D (f : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, partialDeriv3D i (partialDeriv3D i f) r

theorem laplacian3D_def (f : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) :
    laplacian3D f r = ∑ i : Fin 3, partialDeriv3D i (partialDeriv3D i f) r := by
  rfl

/-- Euclidean squared norm $\mathbf{v}^2 = \sum_{i=0}^{2} v_i^2$ of a real 3-vector. -/
def dotSq3D (v : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, (v i) ^ 2

theorem dotSq3D_def (v : Fin 3 → ℝ) : dotSq3D v = ∑ i : Fin 3, (v i) ^ 2 := by
  rfl

theorem dotSq3D_nonneg (v : Fin 3 → ℝ) : 0 ≤ dotSq3D v :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (v i))

/-- Hermitian squared norm $|\mathbf{w}|^2 = \sum_{i=0}^{2} |w_i|^2$ of a complex 3-vector. -/
noncomputable def cNormSq3D (w : Fin 3 → ℂ) : ℝ :=
  ∑ i : Fin 3, Complex.normSq (w i)

theorem cNormSq3D_def (w : Fin 3 → ℂ) :
    cNormSq3D w = ∑ i : Fin 3, Complex.normSq (w i) := by
  rfl

theorem cNormSq3D_nonneg (w : Fin 3 → ℂ) : 0 ≤ cNormSq3D w :=
  Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (w i))

/-- Gauge-covariant gradient $\left(\nabla - \frac{ie}{\hbar c}\mathbf{A}\right)\Psi(\mathbf{r})$
appearing in Eq. (1) (`\label{GL_functional}`, `sarma4.tex:52`). -/
noncomputable def covariantGrad3D (ℏ e c : ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) : Fin 3 → ℂ :=
  fun i => cPartialDeriv3D i Ψ r - (Complex.I * ((e / (ℏ * c) : ℝ) : ℂ) * (A r i : ℂ)) * Ψ r

@[simp]
theorem covariantGrad3D_apply (ℏ e c : ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) (i : Fin 3) :
    covariantGrad3D ℏ e c A Ψ r i =
      cPartialDeriv3D i Ψ r -
        (Complex.I * ((e / (ℏ * c) : ℝ) : ℂ) * (A r i : ℂ)) * Ψ r := by
  rfl

/-- Gauge-covariant Laplacian $\left(\nabla - \frac{ie}{\hbar c}\mathbf{A}\right)^2\Psi(\mathbf{r})$
appearing in the first Ginzburg-Landau equation, Eq. (2) (`\label{GL_equation}`, `sarma4.tex:61`).
-/
noncomputable def covariantLaplacian3D (ℏ e c : ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) : ℂ :=
  ∑ i : Fin 3,
    (cPartialDeriv3D i (fun x => covariantGrad3D ℏ e c A Ψ x i) r -
      (Complex.I * ((e / (ℏ * c) : ℝ) : ℂ) * (A r i : ℂ)) * covariantGrad3D ℏ e c A Ψ r i)

theorem covariantLaplacian3D_def (ℏ e c : ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) :
    covariantLaplacian3D ℏ e c A Ψ r =
      ∑ i : Fin 3,
        (cPartialDeriv3D i (fun x => covariantGrad3D ℏ e c A Ψ x i) r -
          (Complex.I * ((e / (ℏ * c) : ℝ) : ℂ) * (A r i : ℂ)) *
            covariantGrad3D ℏ e c A Ψ r i) := by
  rfl

/-! ### Ginzburg-Landau Free Energy and Field Equations (Eqs. 1–3) -/

/-- Magnetic field $\mathbf{H} = \nabla \times \mathbf{A}$, Eq. (1) (`\label{GL_functional}`,
`sarma4.tex:54`). -/
noncomputable def magneticField3D (A : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    (Fin 3 → ℝ) → Fin 3 → ℝ :=
  curl3D A

@[simp]
theorem magneticField3D_apply (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    magneticField3D A r i = curl3D A r i := by
  rfl

/-- Ginzburg-Landau free energy density integrand of Eq. (1) (`\label{GL_functional}`,
`sarma4.tex:51–55`):
$$\frac{\hbar^2}{2m}\left|\left(\nabla - \frac{ie}{\hbar c}\mathbf{A}\right)\Psi\right|^2
  + \frac{ms^2}{2n_0}(|\Psi|^2 - n_0)^2 + \frac{\mathbf{H}^2}{8\pi}.$$ -/
noncomputable def glFreeEnergyDensity3D (ℏ m e c n₀ s : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : ℝ :=
  (ℏ ^ 2 / (2 * m)) * cNormSq3D (covariantGrad3D ℏ e c A Ψ r) +
    (m * s ^ 2 / (2 * n₀)) * (Complex.normSq (Ψ r) - n₀) ^ 2 +
    dotSq3D (magneticField3D A r) / (8 * Real.pi)

theorem glFreeEnergyDensity3D_def (ℏ m e c n₀ s : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    glFreeEnergyDensity3D ℏ m e c n₀ s Ψ A r =
      (ℏ ^ 2 / (2 * m)) * cNormSq3D (covariantGrad3D ℏ e c A Ψ r) +
        (m * s ^ 2 / (2 * n₀)) * (Complex.normSq (Ψ r) - n₀) ^ 2 +
        dotSq3D (magneticField3D A r) / (8 * Real.pi) := by
  rfl

/-- The Ginzburg-Landau free energy density is non-negative for positive mass $m > 0$ and
equilibrium density $n_0 > 0$. -/
theorem glFreeEnergyDensity3D_nonneg {ℏ m e c n₀ s : ℝ} (hm : 0 < m) (hn₀ : 0 < n₀)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    0 ≤ glFreeEnergyDensity3D ℏ m e c n₀ s Ψ A r := by
  unfold glFreeEnergyDensity3D
  have h1 : 0 ≤ (ℏ ^ 2 / (2 * m)) * cNormSq3D (covariantGrad3D ℏ e c A Ψ r) :=
    mul_nonneg (div_nonneg (sq_nonneg ℏ) (by positivity)) (cNormSq3D_nonneg _)
  have h2 : 0 ≤ (m * s ^ 2 / (2 * n₀)) * (Complex.normSq (Ψ r) - n₀) ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg hm.le (sq_nonneg s)) (by positivity)) (sq_nonneg _)
  have h3 : 0 ≤ dotSq3D (magneticField3D A r) / (8 * Real.pi) :=
    div_nonneg (dotSq3D_nonneg _) (by positivity)
  linarith

/-- Ginzburg-Landau free energy functional $\mathcal{F} = \int_\Omega \mathcal{F}_{\mathrm{density}}
dV$, Eq. (1) (`\label{GL_functional}`, `sarma4.tex:51–55`). -/
noncomputable def glFreeEnergyFunctional3D (ℏ m e c n₀ s : ℝ)
    (Ω : Set (Fin 3 → ℝ)) (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) : ℝ :=
  ∫ r in Ω, glFreeEnergyDensity3D ℏ m e c n₀ s Ψ A r

theorem glFreeEnergyFunctional3D_def (ℏ m e c n₀ s : ℝ)
    (Ω : Set (Fin 3 → ℝ)) (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    glFreeEnergyFunctional3D ℏ m e c n₀ s Ω Ψ A =
      ∫ r in Ω, glFreeEnergyDensity3D ℏ m e c n₀ s Ψ A r := by
  rfl

/-- Left-hand side of the first Ginzburg-Landau equation, Eq. (2) (`\label{GL_equation}`,
`sarma4.tex:60–62`):
$$\left[ -\frac{\hbar^2}{2m}\left(\nabla - \frac{ie}{\hbar c}\mathbf{A}\right)^2
  + \frac{ms^2}{n_0}(|\Psi|^2 - n_0) \right]\Psi.$$ -/
noncomputable def glEquationLHS3D (ℏ m e c n₀ s : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : ℂ :=
  -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * covariantLaplacian3D ℏ e c A Ψ r +
    (((m * s ^ 2 / n₀) * (Complex.normSq (Ψ r) - n₀) : ℝ) : ℂ) * Ψ r

theorem glEquationLHS3D_def (ℏ m e c n₀ s : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    glEquationLHS3D ℏ m e c n₀ s Ψ A r =
      -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * covariantLaplacian3D ℏ e c A Ψ r +
        (((m * s ^ 2 / n₀) * (Complex.normSq (Ψ r) - n₀) : ℝ) : ℂ) * Ψ r := by
  rfl

/-- First Ginzburg-Landau field equation at point $\mathbf{r}$, Eq. (2) (`\label{GL_equation}`,
`sarma4.tex:60–62`). -/
def GLFieldEquation3D (ℏ m e c n₀ s : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : Prop :=
  glEquationLHS3D ℏ m e c n₀ s Ψ A r = 0

@[simp]
theorem glFieldEquation3D_iff (ℏ m e c n₀ s : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    GLFieldEquation3D ℏ m e c n₀ s Ψ A r ↔ glEquationLHS3D ℏ m e c n₀ s Ψ A r = 0 := by
  rfl

/-- Supercurrent density $\mathbf{j}$ in Eq. (3) (`\label{Ampere's_law}`, `sarma4.tex:65`):
$$\mathbf{j} = \frac{ie\hbar}{2m}(\Psi\nabla\Psi^* - \Psi^*\nabla\Psi)
  - \frac{e^2}{mc}|\Psi|^2\mathbf{A}.$$
(Note: `sarma4.tex:65` prints a typographical `h` for `\hbar` in `\frac{ieh}{2m}`, while Eqs. (1),
(2), (6), and (30) use `\hbar` consistently.) -/
noncomputable def supercurrentDensity3D (ℏ m e c : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ((Complex.I * ((e * ℏ / (2 * m) : ℝ) : ℂ)) *
    (Ψ r * starRingEnd ℂ (cPartialDeriv3D i Ψ r) -
      starRingEnd ℂ (Ψ r) * cPartialDeriv3D i Ψ r)).re -
    (e ^ 2 / (m * c)) * Complex.normSq (Ψ r) * A r i

theorem supercurrentDensity3D_def (ℏ m e c : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    supercurrentDensity3D ℏ m e c Ψ A r i =
      ((Complex.I * ((e * ℏ / (2 * m) : ℝ) : ℂ)) *
        (Ψ r * starRingEnd ℂ (cPartialDeriv3D i Ψ r) -
          starRingEnd ℂ (Ψ r) * cPartialDeriv3D i Ψ r)).re -
        (e ^ 2 / (m * c)) * Complex.normSq (Ψ r) * A r i := by
  rfl

/-- The complex paramagnetic current term $\frac{ie\hbar}{2m}(\Psi\nabla\Psi^* - \Psi^*\nabla\Psi)$
in Eq. (3) has zero imaginary part, confirming that `supercurrentDensity3D` is intrinsically real.
-/
theorem im_paramagneticCurrentTerm_eq_zero (ℏ m e : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) (i : Fin 3) :
    ((Complex.I * ((e * ℏ / (2 * m) : ℝ) : ℂ)) *
      (Ψ r * starRingEnd ℂ (cPartialDeriv3D i Ψ r) -
        starRingEnd ℂ (Ψ r) * cPartialDeriv3D i Ψ r)).im = 0 := by
  set c : ℝ := e * ℏ / (2 * m)
  simp [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]

/-- Ampère's law $\nabla \times \mathbf{H} = \frac{4\pi}{c}\mathbf{j}$, Eq. (3)
(`\label{Ampere's_law}`, `sarma4.tex:64–66`). -/
def AmpereLaw3D (ℏ m e c : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 3,
    curl3D (magneticField3D A) r i = (4 * Real.pi / c) * supercurrentDensity3D ℏ m e c Ψ A r i

@[simp]
theorem ampereLaw3D_iff (ℏ m e c : ℝ)
    (Ψ : (Fin 3 → ℝ) → ℂ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    AmpereLaw3D ℏ m e c Ψ A r ↔
      ∀ i : Fin 3,
        curl3D (magneticField3D A) r i =
          (4 * Real.pi / c) * supercurrentDensity3D ℏ m e c Ψ A r i := by
  rfl

/-! ### Madelung Representation and Flow Velocity (Eqs. 4–9) -/

/-- Madelung representation of the macroscopic wave function, Eq. (4) (`\label{Madelung}`,
`sarma4.tex:69–71`):
$$\Psi(\mathbf{r}) = \sqrt{n(\mathbf{r})} e^{i\theta(\mathbf{r})}.$$ -/
noncomputable def madelungWaveFunction (n θ : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) : ℂ :=
  (Real.sqrt (n r) : ℂ) * Complex.exp (Complex.I * (θ r : ℂ))

@[simp]
theorem madelungWaveFunction_apply (n θ : (Fin 3 → ℝ) → ℝ) (r : Fin 3 → ℝ) :
    madelungWaveFunction n θ r =
      (Real.sqrt (n r) : ℂ) * Complex.exp (Complex.I * (θ r : ℂ)) := by
  rfl

/-- Under the Madelung representation (Eq. 4), the number density $|\Psi(\mathbf{r})|^2$ equals
$n(\mathbf{r})$ whenever $n(\mathbf{r}) \ge 0$ (`sarma4.tex:72`). -/
theorem normSq_madelungWaveFunction {n θ : (Fin 3 → ℝ) → ℝ} {r : Fin 3 → ℝ} (hn : 0 ≤ n r) :
    Complex.normSq (madelungWaveFunction n θ r) = n r := by
  rw [madelungWaveFunction_apply, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hn,
    normSq_exp_I_mul_ofReal, mul_one]

/-- Superconductive flow velocity $\mathbf{v} = \frac{\hbar}{m}\left(\nabla\theta -
\frac{e}{\hbar c}\mathbf{A}\right)$, Eq. (6) (`\label{flow_velocity}`, `sarma4.tex:79–81`). -/
noncomputable def flowVelocity3D (ℏ m e c : ℝ)
    (θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (ℏ / m) * (partialDeriv3D i θ r - (e / (ℏ * c)) * A r i)

@[simp]
theorem flowVelocity3D_apply (ℏ m e c : ℝ)
    (θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    flowVelocity3D ℏ m e c θ A r i =
      (ℏ / m) * (partialDeriv3D i θ r - (e / (ℏ * c)) * A r i) := by
  rfl

/-- Ginzburg-Landau free energy density in the Madelung representation, Eq. (5)
(`\label{GL_Madelung}`, `sarma4.tex:74–76`):
$$\frac{\hbar^2}{2m}(\nabla\sqrt{n})^2 + \frac{mn\mathbf{v}^2}{2}
  + \frac{ms^2}{2n_0}(n - n_0)^2 + \frac{\mathbf{H}^2}{8\pi}.$$ -/
noncomputable def glMadelungDensity3D (ℏ m e c n₀ s : ℝ)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : ℝ :=
  (ℏ ^ 2 / (2 * m)) * dotSq3D (grad3D (fun x => Real.sqrt (n x)) r) +
    m * n r * dotSq3D (flowVelocity3D ℏ m e c θ A r) / 2 +
    (m * s ^ 2 / (2 * n₀)) * (n r - n₀) ^ 2 +
    dotSq3D (magneticField3D A r) / (8 * Real.pi)

theorem glMadelungDensity3D_def (ℏ m e c n₀ s : ℝ)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    glMadelungDensity3D ℏ m e c n₀ s n θ A r =
      (ℏ ^ 2 / (2 * m)) * dotSq3D (grad3D (fun x => Real.sqrt (n x)) r) +
        m * n r * dotSq3D (flowVelocity3D ℏ m e c θ A r) / 2 +
        (m * s ^ 2 / (2 * n₀)) * (n r - n₀) ^ 2 +
        dotSq3D (magneticField3D A r) / (8 * Real.pi) := by
  rfl

/-- Ginzburg-Landau free energy functional in the Madelung representation, Eq. (5)
(`\label{GL_Madelung}`, `sarma4.tex:74–76`). -/
noncomputable def glMadelungFunctional3D (ℏ m e c n₀ s : ℝ)
    (Ω : Set (Fin 3 → ℝ)) (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) : ℝ :=
  ∫ r in Ω, glMadelungDensity3D ℏ m e c n₀ s n θ A r

theorem glMadelungFunctional3D_def (ℏ m e c n₀ s : ℝ)
    (Ω : Set (Fin 3 → ℝ)) (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    glMadelungFunctional3D ℏ m e c n₀ s Ω n θ A =
      ∫ r in Ω, glMadelungDensity3D ℏ m e c n₀ s n θ A r := by
  rfl

/-- Coordinate partial derivative of the Madelung wave function $\Psi = \sqrt{n} e^{i\theta}$:
$$\partial_i\left(\sqrt{n} e^{i\theta}\right)
  = \left(\partial_i\sqrt{n} + i\sqrt{n}\,\partial_i\theta\right) e^{i\theta}.$$ -/
theorem cPartialDeriv3D_madelungWaveFunction (i : Fin 3) (n θ : (Fin 3 → ℝ) → ℝ)
    (r : Fin 3 → ℝ)
    (hSqrt : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (n (Function.update r i t))) (r i))
    (hθ : DifferentiableAt ℝ (fun t : ℝ => θ (Function.update r i t)) (r i)) :
    cPartialDeriv3D i (madelungWaveFunction n θ) r =
      ((partialDeriv3D i (fun x => Real.sqrt (n x)) r : ℂ) +
        Complex.I * (Real.sqrt (n r) : ℂ) * (partialDeriv3D i θ r : ℂ)) *
      Complex.exp (Complex.I * (θ r : ℂ)) := by
  unfold cPartialDeriv3D partialDeriv3D madelungWaveFunction
  have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt (n (Function.update r i t)) : ℂ))
      ((deriv (fun t : ℝ => Real.sqrt (n (Function.update r i t))) (r i) : ℝ) : ℂ) (r i) :=
    hSqrt.hasDerivAt.ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => Complex.I * (θ (Function.update r i t) : ℂ))
      (Complex.I * ((deriv (fun t : ℝ => θ (Function.update r i t)) (r i) : ℝ) : ℂ)) (r i) :=
    hθ.hasDerivAt.ofReal_comp.const_mul Complex.I
  have h3 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (θ (Function.update r i t) : ℂ)))
      (Complex.exp (Complex.I * (θ r : ℂ)) *
        (Complex.I * ((deriv (fun t : ℝ => θ (Function.update r i t)) (r i) : ℝ) : ℂ))) (r i) := by
    have h3' := h2.cexp
    simpa only [Function.update_eq_self] using h3'
  have hmul := h1.mul h3
  have hderiv :
      deriv (fun t : ℝ => (Real.sqrt (n (Function.update r i t)) : ℂ) *
        Complex.exp (Complex.I * (θ (Function.update r i t) : ℂ))) (r i) =
      ((deriv (fun t : ℝ => Real.sqrt (n (Function.update r i t))) (r i) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (θ r : ℂ)) +
        (Real.sqrt (n r) : ℂ) *
          (Complex.exp (Complex.I * (θ r : ℂ)) *
            (Complex.I * ((deriv (fun t : ℝ => θ (Function.update r i t)) (r i) : ℝ) : ℂ))) := by
    have hd := hmul.deriv
    simp only [Function.update_eq_self] at hd
    exact hd
  rw [hderiv]
  ring

/-- Gauge-covariant gradient of the Madelung wave function $\Psi = \sqrt{n} e^{i\theta}$ expressed
in terms of $\nabla\sqrt{n}$ and the superconductive flow velocity $\mathbf{v}$ (Eq. 6):
$$\left(\partial_i - \frac{ie}{\hbar c}A_i\right)\left(\sqrt{n}e^{i\theta}\right)
  = \left(\partial_i\sqrt{n} + i\frac{m}{\hbar}\sqrt{n}\,v_i\right)e^{i\theta}.$$ -/
theorem covariantGrad3D_madelungWaveFunction {ℏ m e c : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (i : Fin 3) (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ)
    (hSqrt : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (n (Function.update r i t))) (r i))
    (hθ : DifferentiableAt ℝ (fun t : ℝ => θ (Function.update r i t)) (r i)) :
    covariantGrad3D ℏ e c A (madelungWaveFunction n θ) r i =
      ((partialDeriv3D i (fun x => Real.sqrt (n x)) r : ℂ) +
        Complex.I * ((m / ℏ : ℝ) : ℂ) * (Real.sqrt (n r) : ℂ) *
          (flowVelocity3D ℏ m e c θ A r i : ℂ)) *
      Complex.exp (Complex.I * (θ r : ℂ)) := by
  rw [covariantGrad3D_apply, cPartialDeriv3D_madelungWaveFunction i n θ r hSqrt hθ,
    madelungWaveFunction_apply, flowVelocity3D_apply]
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  push_cast
  field_simp [hℏC, hmC]
  ring

/-- Squared modulus of the $i$-th component of the covariant gradient of the Madelung wave function:
$$\left|\left(\partial_i - \frac{ie}{\hbar c}A_i\right)\left(\sqrt{n}e^{i\theta}\right)\right|^2
  = (\partial_i\sqrt{n})^2 + \frac{m^2}{\hbar^2} n v_i^2.$$ -/
theorem normSq_covariantGrad3D_madelungWaveFunction {ℏ m e c : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (i : Fin 3) (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ)
    (hn : 0 ≤ n r)
    (hSqrt : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (n (Function.update r i t))) (r i))
    (hθ : DifferentiableAt ℝ (fun t : ℝ => θ (Function.update r i t)) (r i)) :
    Complex.normSq (covariantGrad3D ℏ e c A (madelungWaveFunction n θ) r i) =
      (partialDeriv3D i (fun x => Real.sqrt (n x)) r) ^ 2 +
        (m / ℏ) ^ 2 * n r * (flowVelocity3D ℏ m e c θ A r i) ^ 2 := by
  rw [covariantGrad3D_madelungWaveFunction hℏ hm i n θ A r hSqrt hθ, map_mul,
    normSq_exp_I_mul_ofReal, mul_one]
  set a : ℝ := partialDeriv3D i (fun x => Real.sqrt (n x)) r
  set b : ℝ := (m / ℏ) * Real.sqrt (n r) * flowVelocity3D ℏ m e c θ A r i
  have hrew :
      (a : ℂ) + Complex.I * ((m / ℏ : ℝ) : ℂ) * (Real.sqrt (n r) : ℂ) *
        (flowVelocity3D ℏ m e c θ A r i : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
    simp only [b]
    push_cast
    ring
  rw [hrew, Complex.normSq_add_mul_I]
  calc
    a ^ 2 + b ^ 2 = a ^ 2 + (m / ℏ) ^ 2 * (Real.sqrt (n r) * Real.sqrt (n r)) *
        (flowVelocity3D ℏ m e c θ A r i) ^ 2 := by
      simp only [b]
      ring
    _ = a ^ 2 + (m / ℏ) ^ 2 * n r * (flowVelocity3D ℏ m e c θ A r i) ^ 2 := by
      rw [Real.mul_self_sqrt hn]

/-- Equivalence of the Ginzburg-Landau free energy density (Eq. 1) and the Madelung free energy
density (Eq. 5) under the Madelung representation $\Psi = \sqrt{n} e^{i\theta}$
(`sarma4.tex:72–76`). -/
theorem glFreeEnergyDensity3D_madelung_eq {ℏ m e c n₀ s : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ)
    (hn : 0 ≤ n r)
    (hSqrt : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (n (Function.update r i t))) (r i))
    (hθ : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => θ (Function.update r i t)) (r i)) :
    glFreeEnergyDensity3D ℏ m e c n₀ s (madelungWaveFunction n θ) A r =
      glMadelungDensity3D ℏ m e c n₀ s n θ A r := by
  unfold glFreeEnergyDensity3D glMadelungDensity3D cNormSq3D dotSq3D grad3D
  rw [normSq_madelungWaveFunction hn]
  have hsum :
      (∑ i : Fin 3, Complex.normSq (covariantGrad3D ℏ e c A (madelungWaveFunction n θ) r i)) =
        (∑ i : Fin 3, (partialDeriv3D i (fun x => Real.sqrt (n x)) r) ^ 2) +
          (m / ℏ) ^ 2 * n r * (∑ i : Fin 3, (flowVelocity3D ℏ m e c θ A r i) ^ 2) := by
    calc
      (∑ i : Fin 3, Complex.normSq (covariantGrad3D ℏ e c A (madelungWaveFunction n θ) r i)) =
          ∑ i : Fin 3, ((partialDeriv3D i (fun x => Real.sqrt (n x)) r) ^ 2 +
            (m / ℏ) ^ 2 * n r * (flowVelocity3D ℏ m e c θ A r i) ^ 2) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact normSq_covariantGrad3D_madelungWaveFunction hℏ hm i n θ A r hn (hSqrt i) (hθ i)
      _ = (∑ i : Fin 3, (partialDeriv3D i (fun x => Real.sqrt (n x)) r) ^ 2) +
            (m / ℏ) ^ 2 * n r * (∑ i : Fin 3, (flowVelocity3D ℏ m e c θ A r i) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  field_simp [hℏ, hm]

/-- Equivalence of the volume-integrated Ginzburg-Landau free energy functional (Eq. 1) and the
Madelung free energy functional (Eq. 5) over a domain $\Omega \subseteq \mathbb{R}^3$
(`sarma4.tex:72–76`). -/
theorem glFreeEnergyFunctional3D_madelung_eq {ℏ m e c n₀ s : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (Ω : Set (Fin 3 → ℝ)) (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hn : ∀ r, 0 ≤ n r)
    (hSqrt : ∀ r (i : Fin 3),
      DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (n (Function.update r i t))) (r i))
    (hθ : ∀ r (i : Fin 3),
      DifferentiableAt ℝ (fun t : ℝ => θ (Function.update r i t)) (r i)) :
    glFreeEnergyFunctional3D ℏ m e c n₀ s Ω (madelungWaveFunction n θ) A =
      glMadelungFunctional3D ℏ m e c n₀ s Ω n θ A := by
  unfold glFreeEnergyFunctional3D glMadelungFunctional3D
  have hfun :
      glFreeEnergyDensity3D ℏ m e c n₀ s (madelungWaveFunction n θ) A =
        glMadelungDensity3D ℏ m e c n₀ s n θ A := by
    funext r
    exact glFreeEnergyDensity3D_madelung_eq hℏ hm n θ A r (hn r) (hSqrt r) (hθ r)
  rw [hfun]

/-! ### Hydrodynamic Ginzburg-Landau Equations in the Madelung Representation (Eqs. 7–9) -/

/-- Left-hand side of the Ginzburg-Landau equation in the Madelung representation, Eq. (7)
(`\label{GL_equation_Madelung}`, `sarma4.tex:84–86`):
$$\frac{m\mathbf{v}^2}{2} + \frac{ms^2}{n_0}(n - n_0)
  - \frac{\hbar^2}{2m}\frac{\nabla^2\sqrt{n}}{\sqrt{n}}.$$ -/
noncomputable def madelungGLEquationLHS3D (ℏ m e c n₀ s : ℝ)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : ℝ :=
  m * dotSq3D (flowVelocity3D ℏ m e c θ A r) / 2 +
    (m * s ^ 2 / n₀) * (n r - n₀) -
    (ℏ ^ 2 / (2 * m)) * (laplacian3D (fun x => Real.sqrt (n x)) r / Real.sqrt (n r))

theorem madelungGLEquationLHS3D_def (ℏ m e c n₀ s : ℝ)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    madelungGLEquationLHS3D ℏ m e c n₀ s n θ A r =
      m * dotSq3D (flowVelocity3D ℏ m e c θ A r) / 2 +
        (m * s ^ 2 / n₀) * (n r - n₀) -
        (ℏ ^ 2 / (2 * m)) * (laplacian3D (fun x => Real.sqrt (n x)) r / Real.sqrt (n r)) := by
  rfl

/-- First Ginzburg-Landau equation in the Madelung representation, Eq. (7)
(`\label{GL_equation_Madelung}`, `sarma4.tex:84–86`). -/
def MadelungGLEquation3D (ℏ m e c n₀ s : ℝ)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : Prop :=
  madelungGLEquationLHS3D ℏ m e c n₀ s n θ A r = 0

@[simp]
theorem madelungGLEquation3D_iff (ℏ m e c n₀ s : ℝ)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    MadelungGLEquation3D ℏ m e c n₀ s n θ A r ↔
      madelungGLEquationLHS3D ℏ m e c n₀ s n θ A r = 0 := by
  rfl

/-- Stationary continuity equation $\nabla \cdot (n\mathbf{v}) = 0$, Eq. (8)
(`\label{stationary_continuity}`, `sarma4.tex:88–90`). -/
def StationaryContinuity3D (ℏ m e c : ℝ)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : Prop :=
  div3D (fun x i => n x * flowVelocity3D ℏ m e c θ A x i) r = 0

@[simp]
theorem stationaryContinuity3D_iff (ℏ m e c : ℝ)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    StationaryContinuity3D ℏ m e c n θ A r ↔
      div3D (fun x i => n x * flowVelocity3D ℏ m e c θ A x i) r = 0 := by
  rfl

/-- Ampère's law in the Madelung representation,
$\nabla \times \mathbf{H} = \frac{4\pi}{c}en\mathbf{v}$, Eq. (9) (`\label{Ampere's_law_Madelung}`,
`sarma4.tex:92–94`). -/
def MadelungAmpereLaw3D (ℏ m e c : ℝ)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 3,
    curl3D (magneticField3D A) r i =
      (4 * Real.pi / c) * e * n r * flowVelocity3D ℏ m e c θ A r i

@[simp]
theorem madelungAmpereLaw3D_iff (ℏ m e c : ℝ)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) :
    MadelungAmpereLaw3D ℏ m e c n θ A r ↔
      ∀ i : Fin 3,
        curl3D (magneticField3D A) r i =
          (4 * Real.pi / c) * e * n r * flowVelocity3D ℏ m e c θ A r i := by
  rfl

/-- Under the Madelung representation $\Psi = \sqrt{n} e^{i\theta}$, the supercurrent density
$\mathbf{j}$ (Eq. 3) simplifies to $\mathbf{j} = e n \mathbf{v}$ (`sarma4.tex:92–94`). -/
theorem supercurrentDensity3D_madelung_eq {ℏ m e c : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ) (i : Fin 3)
    (hn : 0 ≤ n r)
    (hSqrt : DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (n (Function.update r i t))) (r i))
    (hθ : DifferentiableAt ℝ (fun t : ℝ => θ (Function.update r i t)) (r i)) :
    supercurrentDensity3D ℏ m e c (madelungWaveFunction n θ) A r i =
      e * n r * flowVelocity3D ℏ m e c θ A r i := by
  rw [supercurrentDensity3D_def, cPartialDeriv3D_madelungWaveFunction i n θ r hSqrt hθ,
    normSq_madelungWaveFunction hn, madelungWaveFunction_apply, flowVelocity3D_apply]
  set z : ℂ := Complex.exp (Complex.I * (θ r : ℂ))
  set a : ℝ := Real.sqrt (n r)
  set da : ℝ := partialDeriv3D i (fun x => Real.sqrt (n x)) r
  set dθ : ℝ := partialDeriv3D i θ r
  have hzz : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, normSq_exp_I_mul_ofReal]
    norm_num
  have hdiff :
      (a : ℂ) * z * starRingEnd ℂ (((da : ℂ) + Complex.I * (a : ℂ) * (dθ : ℂ)) * z) -
        starRingEnd ℂ ((a : ℂ) * z) * (((da : ℂ) + Complex.I * (a : ℂ) * (dθ : ℂ)) * z) =
      -2 * Complex.I * ((a * a : ℝ) : ℂ) * (dθ : ℂ) := by
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    calc
      (a : ℂ) * z * (((da : ℂ) + -Complex.I * (a : ℂ) * (dθ : ℂ)) * starRingEnd ℂ z) -
          (a : ℂ) * starRingEnd ℂ z * (((da : ℂ) + Complex.I * (a : ℂ) * (dθ : ℂ)) * z) =
        (-2 * Complex.I * (a : ℂ) * (a : ℂ) * (dθ : ℂ)) * (z * starRingEnd ℂ z) := by ring
      _ = -2 * Complex.I * ((a * a : ℝ) : ℂ) * (dθ : ℂ) := by
        rw [hzz, mul_one]
        push_cast
        ring
  rw [hdiff]
  have ha2 : a * a = n r := Real.mul_self_sqrt hn
  rw [ha2]
  have hre :
      (Complex.I * ((e * ℏ / (2 * m) : ℝ) : ℂ) *
        (-2 * Complex.I * (n r : ℂ) * (dθ : ℂ))).re = (e * ℏ / m) * n r * dθ := by
    have hI :
        Complex.I * ((e * ℏ / (2 * m) : ℝ) : ℂ) *
          (-2 * Complex.I * (n r : ℂ) * (dθ : ℂ)) =
        (((e * ℏ / m) * n r * dθ : ℝ) : ℂ) := by
      have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
      push_cast
      have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
      calc
        Complex.I * (e * ℏ / (2 * m)) * (-2 * Complex.I * n r * dθ) =
            -(Complex.I * Complex.I) * (e * ℏ / m * n r * dθ) := by
          field_simp [hmC]
        _ = e * ℏ / m * n r * dθ := by
          rw [hI2]
          ring
    rw [hI, Complex.ofReal_re]
  rw [hre]
  field_simp [hℏ, hm]

/-- Equivalence of Ampère's law (Eq. 3) for $\Psi = \sqrt{n} e^{i\theta}$ and Ampère's law in the
Madelung representation (Eq. 9) (`sarma4.tex:82–94`). -/
theorem ampereLaw3D_madelung_iff {ℏ m e c : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ)
    (hn : 0 ≤ n r)
    (hSqrt : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (n (Function.update r i t))) (r i))
    (hθ : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => θ (Function.update r i t)) (r i)) :
    AmpereLaw3D ℏ m e c (madelungWaveFunction n θ) A r ↔
      MadelungAmpereLaw3D ℏ m e c n θ A r := by
  simp only [ampereLaw3D_iff, madelungAmpereLaw3D_iff]
  refine forall_congr' (fun i => ?_)
  rw [supercurrentDensity3D_madelung_eq hℏ hm n θ A r i hn (hSqrt i) (hθ i)]
  constructor <;> intro h <;> linarith

/-- Decomposition of the gauge-covariant Laplacian of $\Psi = \sqrt{n} e^{i\theta}$ into its real
part $\nabla^2\sqrt{n} - \frac{m^2}{\hbar^2}\sqrt{n}\mathbf{v}^2$ and imaginary part
$\frac{m}{\hbar}\frac{\nabla\cdot(n\mathbf{v})}{\sqrt{n}}$ (`sarma4.tex:82–90`). -/
theorem covariantLaplacian3D_madelung_eq {ℏ m e c : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ)
    (hn : 0 < n r)
    (hn_nhds : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (r i), 0 ≤ n (Function.update r i t))
    (hD2Sqrt : ∀ i : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ => partialDeriv3D i (fun y => Real.sqrt (n y)) (Function.update r i t)) (r i))
    (hDSqrt_nhds : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (r i),
      DifferentiableAt ℝ (fun u : ℝ => Real.sqrt (n (Function.update r i u))) t)
    (hDV : ∀ i : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ => flowVelocity3D ℏ m e c θ A (Function.update r i t) i) (r i))
    (hθ_nhds : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (r i),
      DifferentiableAt ℝ (fun u : ℝ => θ (Function.update r i u)) t) :
    covariantLaplacian3D ℏ e c A (madelungWaveFunction n θ) r =
      (((laplacian3D (fun x => Real.sqrt (n x)) r -
          (m / ℏ) ^ 2 * Real.sqrt (n r) * dotSq3D (flowVelocity3D ℏ m e c θ A r) : ℝ) : ℂ) +
        Complex.I * (((m / ℏ) *
          (div3D (fun x i => n x * flowVelocity3D ℏ m e c θ A x i) r /
            Real.sqrt (n r)) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (θ r : ℂ)) := by
  have hDSqrt : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => Real.sqrt (n (Function.update r i t))) (r i) :=
    fun i => (hDSqrt_nhds i).self_of_nhds
  have hθ : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => θ (Function.update r i t)) (r i) :=
    fun i => (hθ_nhds i).self_of_nhds
  have hGradEq : ∀ i : Fin 3,
      cPartialDeriv3D i (fun x => covariantGrad3D ℏ e c A (madelungWaveFunction n θ) x i) r =
        cPartialDeriv3D i (fun x =>
          ((partialDeriv3D i (fun y => Real.sqrt (n y)) x : ℂ) +
            Complex.I * ((m / ℏ : ℝ) : ℂ) * (Real.sqrt (n x) : ℂ) *
              (flowVelocity3D ℏ m e c θ A x i : ℂ)) *
          Complex.exp (Complex.I * (θ x : ℂ))) r := by
    intro i
    rw [cPartialDeriv3D_def, cPartialDeriv3D_def]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hDSqrt_nhds i, hθ_nhds i] with t htS htθ
    have hupd : ∀ u : ℝ, Function.update (Function.update r i t) i u = Function.update r i u :=
      fun u => Function.update_idem t u r
    have htS' : DifferentiableAt ℝ
        (fun u : ℝ => Real.sqrt (n (Function.update (Function.update r i t) i u)))
        (Function.update r i t i) := by
      simpa only [hupd, Function.update_self] using htS
    have htθ' : DifferentiableAt ℝ
        (fun u : ℝ => θ (Function.update (Function.update r i t) i u))
        (Function.update r i t i) := by
      simpa only [hupd, Function.update_self] using htθ
    exact covariantGrad3D_madelungWaveFunction hℏ hm i n θ A (Function.update r i t) htS' htθ'
  have hNV : ∀ i : Fin 3,
      partialDeriv3D i (fun x => n x * flowVelocity3D ℏ m e c θ A x i) r =
        2 * Real.sqrt (n r) * partialDeriv3D i (fun x => Real.sqrt (n x)) r *
          flowVelocity3D ℏ m e c θ A r i +
        n r * partialDeriv3D i (fun x => flowVelocity3D ℏ m e c θ A x i) r := by
    intro i
    have hnsq : (fun t : ℝ => n (Function.update r i t)) =ᶠ[𝓝 (r i)]
        fun t : ℝ => Real.sqrt (n (Function.update r i t)) *
          Real.sqrt (n (Function.update r i t)) := by
      filter_upwards [hn_nhds i] with t ht
      exact (Real.mul_self_sqrt ht).symm
    have hd_sq : HasDerivAt
        (fun t : ℝ => Real.sqrt (n (Function.update r i t)) *
          Real.sqrt (n (Function.update r i t)))
        (2 * Real.sqrt (n r) * partialDeriv3D i (fun x => Real.sqrt (n x)) r) (r i) := by
      have h := (hDSqrt i).hasDerivAt.mul (hDSqrt i).hasDerivAt
      refine h.congr_deriv ?_
      simp only [Function.update_eq_self, partialDeriv3D_def]
      ring
    have hd_n : HasDerivAt (fun t : ℝ => n (Function.update r i t))
        (2 * Real.sqrt (n r) * partialDeriv3D i (fun x => Real.sqrt (n x)) r) (r i) :=
      hd_sq.congr_of_eventuallyEq hnsq
    have hmul := hd_n.mul (hDV i).hasDerivAt
    have hd := hmul.deriv
    change deriv (fun t : ℝ =>
        n (Function.update r i t) * flowVelocity3D ℏ m e c θ A (Function.update r i t) i) (r i) =
      _ at hd
    rw [partialDeriv3D_def, hd]
    simp only [Function.update_eq_self, partialDeriv3D_def]
  unfold covariantLaplacian3D laplacian3D dotSq3D div3D
  have hsqrt_pos : 0 < Real.sqrt (n r) := Real.sqrt_pos.mpr hn
  have hsqrt_ne : Real.sqrt (n r) ≠ 0 := hsqrt_pos.ne'
  have hterm : ∀ i : Fin 3,
      cPartialDeriv3D i (fun x => covariantGrad3D ℏ e c A (madelungWaveFunction n θ) x i) r -
        (Complex.I * ((e / (ℏ * c) : ℝ) : ℂ) * (A r i : ℂ)) *
          covariantGrad3D ℏ e c A (madelungWaveFunction n θ) r i =
      (((partialDeriv3D i (partialDeriv3D i (fun x => Real.sqrt (n x))) r -
          (m / ℏ) ^ 2 * Real.sqrt (n r) * (flowVelocity3D ℏ m e c θ A r i) ^ 2 : ℝ) : ℂ) +
        Complex.I * (((m / ℏ) *
          (partialDeriv3D i (fun x => n x * flowVelocity3D ℏ m e c θ A x i) r /
            Real.sqrt (n r)) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (θ r : ℂ)) := by
    intro i
    rw [hGradEq i, covariantGrad3D_madelungWaveFunction hℏ hm i n θ A r (hDSqrt i) (hθ i)]
    let f1 : ℝ → ℝ := fun t => partialDeriv3D i (fun y => Real.sqrt (n y)) (Function.update r i t)
    let f2 : ℝ → ℝ := fun t => Real.sqrt (n (Function.update r i t))
    let f3 : ℝ → ℝ := fun t => flowVelocity3D ℏ m e c θ A (Function.update r i t) i
    let fθ : ℝ → ℝ := fun t => θ (Function.update r i t)
    have hf1 : HasDerivAt (fun t : ℝ => (f1 t : ℂ)) ((deriv f1 (r i) : ℝ) : ℂ) (r i) :=
      (hD2Sqrt i).hasDerivAt.ofReal_comp
    have hf2 : HasDerivAt (fun t : ℝ => (f2 t : ℂ)) ((deriv f2 (r i) : ℝ) : ℂ) (r i) :=
      (hDSqrt i).hasDerivAt.ofReal_comp
    have hf3 : HasDerivAt (fun t : ℝ => (f3 t : ℂ)) ((deriv f3 (r i) : ℝ) : ℂ) (r i) :=
      (hDV i).hasDerivAt.ofReal_comp
    have hf23 : HasDerivAt
        (fun t : ℝ => Complex.I * ((m / ℏ : ℝ) : ℂ) * (f2 t : ℂ) * (f3 t : ℂ))
        (Complex.I * ((m / ℏ : ℝ) : ℂ) *
          (((deriv f2 (r i) : ℝ) : ℂ) * (f3 (r i) : ℂ) +
            (f2 (r i) : ℂ) * ((deriv f3 (r i) : ℝ) : ℂ))) (r i) := by
      have h := (hf2.mul hf3).const_mul (Complex.I * ((m / ℏ : ℝ) : ℂ))
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by
        change Complex.I * ((m / ℏ : ℝ) : ℂ) * (f2 t : ℂ) * (f3 t : ℂ) =
          Complex.I * ((m / ℏ : ℝ) : ℂ) * ((f2 t : ℂ) * (f3 t : ℂ))
        ring))
    have hf123 := hf1.add hf23
    have hfθ : HasDerivAt (fun t : ℝ => Complex.I * (fθ t : ℂ))
        (Complex.I * ((deriv fθ (r i) : ℝ) : ℂ)) (r i) :=
      (hθ i).hasDerivAt.ofReal_comp.const_mul Complex.I
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (fθ t : ℂ)))
        (Complex.exp (Complex.I * (fθ (r i) : ℂ)) *
          (Complex.I * ((deriv fθ (r i) : ℝ) : ℂ))) (r i) :=
      hfθ.cexp
    have hprod := hf123.mul hexp
    have hcderiv :
        cPartialDeriv3D i (fun x =>
          ((partialDeriv3D i (fun y => Real.sqrt (n y)) x : ℂ) +
            Complex.I * ((m / ℏ : ℝ) : ℂ) * (Real.sqrt (n x) : ℂ) *
              (flowVelocity3D ℏ m e c θ A x i : ℂ)) *
          Complex.exp (Complex.I * (θ x : ℂ))) r =
        (((deriv f1 (r i) : ℝ) : ℂ) +
          Complex.I * ((m / ℏ : ℝ) : ℂ) *
            (((deriv f2 (r i) : ℝ) : ℂ) * (f3 (r i) : ℂ) +
              (f2 (r i) : ℂ) * ((deriv f3 (r i) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (fθ (r i) : ℂ)) +
        ((f1 (r i) : ℂ) +
          Complex.I * ((m / ℏ : ℝ) : ℂ) * (f2 (r i) : ℂ) * (f3 (r i) : ℂ)) *
          (Complex.exp (Complex.I * (fθ (r i) : ℂ)) *
            (Complex.I * ((deriv fθ (r i) : ℝ) : ℂ))) := by
      exact hprod.deriv
    rw [hcderiv]
    have hf1_val : f1 (r i) = partialDeriv3D i (fun y => Real.sqrt (n y)) r := by
      simp [f1]
    have hf2_val : f2 (r i) = Real.sqrt (n r) := by
      simp [f2]
    have hf3_val : f3 (r i) = flowVelocity3D ℏ m e c θ A r i := by
      simp [f3]
    have hfθ_val : fθ (r i) = θ r := by
      simp [fθ]
    have hdf1_val : deriv f1 (r i) =
        partialDeriv3D i (partialDeriv3D i (fun x => Real.sqrt (n x))) r := rfl
    have hdf2_val : deriv f2 (r i) = partialDeriv3D i (fun x => Real.sqrt (n x)) r := rfl
    have hdf3_val : deriv f3 (r i) =
        partialDeriv3D i (fun x => flowVelocity3D ℏ m e c θ A x i) r := rfl
    have hdfθ_val : deriv fθ (r i) = partialDeriv3D i θ r := rfl
    rw [hf1_val, hf2_val, hf3_val, hfθ_val, hdf1_val, hdf2_val, hdf3_val, hdfθ_val, hNV i]
    have hv_def :
        partialDeriv3D i θ r - e / (ℏ * c) * A r i =
          (m / ℏ) * flowVelocity3D ℏ m e c θ A r i := by
      rw [flowVelocity3D_apply]
      field_simp [hℏ, hm]
    have htheta_sub :
        (partialDeriv3D i θ r : ℂ) - ((e / (ℏ * c) : ℝ) : ℂ) * (A r i : ℂ) =
          ((m / ℏ : ℝ) : ℂ) * (flowVelocity3D ℏ m e c θ A r i : ℂ) := by
      exact_mod_cast hv_def
    have hdiv_nv :
        (2 * Real.sqrt (n r) * partialDeriv3D i (fun x => Real.sqrt (n x)) r *
            flowVelocity3D ℏ m e c θ A r i +
          n r * partialDeriv3D i (fun x => flowVelocity3D ℏ m e c θ A x i) r) /
          Real.sqrt (n r) =
        2 * partialDeriv3D i (fun x => Real.sqrt (n x)) r * flowVelocity3D ℏ m e c θ A r i +
          Real.sqrt (n r) * partialDeriv3D i (fun x => flowVelocity3D ℏ m e c θ A x i) r := by
      have hn_eq : n r = Real.sqrt (n r) * Real.sqrt (n r) := (Real.mul_self_sqrt hn.le).symm
      rw [div_eq_iff hsqrt_ne]
      linear_combination
        partialDeriv3D i (fun x => flowVelocity3D ℏ m e c θ A x i) r * hn_eq
    rw [hdiv_nv]
    have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    set d2s : ℂ := (partialDeriv3D i (partialDeriv3D i (fun x => Real.sqrt (n x))) r : ℂ)
    set ds : ℂ := (partialDeriv3D i (fun x => Real.sqrt (n x)) r : ℂ)
    set dv : ℂ := (partialDeriv3D i (fun x => flowVelocity3D ℏ m e c θ A x i) r : ℂ)
    set dθ : ℂ := (partialDeriv3D i θ r : ℂ)
    set s : ℂ := (Real.sqrt (n r) : ℂ)
    set v : ℂ := (flowVelocity3D ℏ m e c θ A r i : ℂ)
    set k : ℂ := ((m / ℏ : ℝ) : ℂ)
    set aC : ℂ := ((e / (ℏ * c) : ℝ) : ℂ) * (A r i : ℂ)
    set E : ℂ := Complex.exp (Complex.I * (θ r : ℂ))
    have htheta' : dθ - aC = k * v := htheta_sub
    have hcast :
        (((partialDeriv3D i (partialDeriv3D i (fun x => Real.sqrt (n x))) r -
            (m / ℏ) ^ 2 * Real.sqrt (n r) * (flowVelocity3D ℏ m e c θ A r i) ^ 2 : ℝ) : ℂ) +
          Complex.I * (((m / ℏ) *
            (2 * partialDeriv3D i (fun x => Real.sqrt (n x)) r * flowVelocity3D ℏ m e c θ A r i +
              Real.sqrt (n r) *
                partialDeriv3D i (fun x => flowVelocity3D ℏ m e c θ A x i) r) : ℝ) : ℂ)) * E =
        ((d2s - k ^ 2 * s * v ^ 2) + Complex.I * (k * (2 * ds * v + s * dv))) * E := by
      simp only [d2s, ds, dv, s, v, k, E]
      push_cast
      ring
    rw [hcast]
    have hassoc :
        Complex.I * ((e / (ℏ * c) : ℝ) : ℂ) * (A r i : ℂ) = Complex.I * aC := by
      simp only [aC]; ring
    rw [hassoc]
    change (d2s + Complex.I * k * (ds * v + s * dv)) * E +
        (ds + Complex.I * k * s * v) * (E * (Complex.I * dθ)) -
        Complex.I * aC * ((ds + Complex.I * k * s * v) * E) = _
    calc
      (d2s + Complex.I * k * (ds * v + s * dv)) * E +
          (ds + Complex.I * k * s * v) * (E * (Complex.I * dθ)) -
          Complex.I * aC * ((ds + Complex.I * k * s * v) * E) =
        (d2s + Complex.I * k * (ds * v + s * dv) +
          Complex.I * (dθ - aC) * (ds + Complex.I * k * s * v)) * E := by ring
      _ = (d2s + Complex.I * k * (ds * v + s * dv) +
            Complex.I * (k * v) * (ds + Complex.I * k * s * v)) * E := by rw [htheta']
      _ = ((d2s - k ^ 2 * s * v ^ 2) + Complex.I * (k * (2 * ds * v + s * dv))) * E := by
        linear_combination (k ^ 2 * s * v ^ 2 * E) * hI2
  calc
    (∑ i : Fin 3,
      (cPartialDeriv3D i (fun x => covariantGrad3D ℏ e c A (madelungWaveFunction n θ) x i) r -
        (Complex.I * ((e / (ℏ * c) : ℝ) : ℂ) * (A r i : ℂ)) *
          covariantGrad3D ℏ e c A (madelungWaveFunction n θ) r i)) =
      ∑ i : Fin 3,
        ((((partialDeriv3D i (partialDeriv3D i (fun x => Real.sqrt (n x))) r -
            (m / ℏ) ^ 2 * Real.sqrt (n r) * (flowVelocity3D ℏ m e c θ A r i) ^ 2 : ℝ) : ℂ) +
          Complex.I * (((m / ℏ) *
            (partialDeriv3D i (fun x => n x * flowVelocity3D ℏ m e c θ A x i) r /
              Real.sqrt (n r)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (θ r : ℂ))) := by
      refine Finset.sum_congr rfl (fun i _ => hterm i)
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      push_cast
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_div]

/-- Substitution of the Madelung wave function $\Psi = \sqrt{n} e^{i\theta}$ (Eq. 4) into the first
Ginzburg-Landau equation (Eq. 2) shows that it holds if and only if both the Madelung GL equation
(Eq. 7) and the stationary continuity equation $\nabla \cdot (n\mathbf{v}) = 0$ (Eq. 8) hold
(`sarma4.tex:82–90`). -/
theorem glFieldEquation3D_madelung_iff {ℏ m e c n₀ s : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (n θ : (Fin 3 → ℝ) → ℝ) (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : Fin 3 → ℝ)
    (hn : 0 < n r)
    (hn_nhds : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (r i), 0 ≤ n (Function.update r i t))
    (hD2Sqrt : ∀ i : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ => partialDeriv3D i (fun y => Real.sqrt (n y)) (Function.update r i t)) (r i))
    (hDSqrt_nhds : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (r i),
      DifferentiableAt ℝ (fun u : ℝ => Real.sqrt (n (Function.update r i u))) t)
    (hDV : ∀ i : Fin 3,
      DifferentiableAt ℝ
        (fun t : ℝ => flowVelocity3D ℏ m e c θ A (Function.update r i t) i) (r i))
    (hθ_nhds : ∀ i : Fin 3, ∀ᶠ t in 𝓝 (r i),
      DifferentiableAt ℝ (fun u : ℝ => θ (Function.update r i u)) t) :
    GLFieldEquation3D ℏ m e c n₀ s (madelungWaveFunction n θ) A r ↔
      MadelungGLEquation3D ℏ m e c n₀ s n θ A r ∧
        StationaryContinuity3D ℏ m e c n θ A r := by
  rw [glFieldEquation3D_iff, madelungGLEquation3D_iff, stationaryContinuity3D_iff]
  unfold glEquationLHS3D
  rw [covariantLaplacian3D_madelung_eq hℏ hm n θ A r hn hn_nhds hD2Sqrt hDSqrt_nhds hDV hθ_nhds,
    normSq_madelungWaveFunction hn.le, madelungWaveFunction_apply]
  have hsqrt_pos : 0 < Real.sqrt (n r) := Real.sqrt_pos.mpr hn
  have hsqrt_ne : Real.sqrt (n r) ≠ 0 := hsqrt_pos.ne'
  have hexp_ne : Complex.exp (Complex.I * (θ r : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hrew :
      -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          ((((laplacian3D (fun x => Real.sqrt (n x)) r -
              (m / ℏ) ^ 2 * Real.sqrt (n r) * dotSq3D (flowVelocity3D ℏ m e c θ A r) : ℝ) : ℂ) +
            Complex.I * (((m / ℏ) *
              (div3D (fun x i => n x * flowVelocity3D ℏ m e c θ A x i) r /
                Real.sqrt (n r)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (θ r : ℂ))) +
        (((m * s ^ 2 / n₀) * (n r - n₀) : ℝ) : ℂ) *
          ((Real.sqrt (n r) : ℂ) * Complex.exp (Complex.I * (θ r : ℂ))) =
      (((madelungGLEquationLHS3D ℏ m e c n₀ s n θ A r * Real.sqrt (n r) : ℝ) : ℂ) +
        ((-(ℏ / 2) * (div3D (fun x i => n x * flowVelocity3D ℏ m e c θ A x i) r /
          Real.sqrt (n r)) : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.I * (θ r : ℂ)) := by
    unfold madelungGLEquationLHS3D
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
    have hsqrtC : (Real.sqrt (n r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_ne
    push_cast
    field_simp [hℏC, hmC, hsqrtC]
    ring
  rw [hrew, mul_eq_zero, or_iff_left hexp_ne]
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
    mul_zero, mul_one, add_zero, zero_add, sub_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : madelungGLEquationLHS3D ℏ m e c n₀ s n θ A r = 0 := by
      cases mul_eq_zero.mp h1 with
      | inl h => exact h
      | inr h => exact False.elim (hsqrt_ne h)
    have h2' : div3D (fun x i => n x * flowVelocity3D ℏ m e c θ A x i) r = 0 := by
      have hℏ2 : -(ℏ / 2) ≠ 0 := by
        intro hc
        apply hℏ
        linarith
      cases mul_eq_zero.mp h2 with
      | inl h => exact False.elim (hℏ2 h)
      | inr h =>
        exact (div_eq_zero_iff.mp h).resolve_right hsqrt_ne
    exact ⟨h1', h2'⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-! ### Length Scales and the Ginzburg-Landau Parameter (Eq. 10) -/

/-- Squared coherence length $\xi^2 = \frac{\hbar^2}{2m^2s^2}$, Eq. (10) (`\label{parameters}`,
`sarma4.tex:100`). -/
noncomputable def coherenceLengthSq (ℏ m s : ℝ) : ℝ :=
  ℏ ^ 2 / (2 * m ^ 2 * s ^ 2)

theorem coherenceLengthSq_def (ℏ m s : ℝ) :
    coherenceLengthSq ℏ m s = ℏ ^ 2 / (2 * m ^ 2 * s ^ 2) := by
  rfl

/-- Coherence length $\xi = \sqrt{\frac{\hbar^2}{2m^2s^2}}$, Eq. (10) (`\label{parameters}`,
`sarma4.tex:100`). -/
noncomputable def coherenceLength (ℏ m s : ℝ) : ℝ :=
  Real.sqrt (coherenceLengthSq ℏ m s)

theorem coherenceLength_def (ℏ m s : ℝ) :
    coherenceLength ℏ m s = Real.sqrt (coherenceLengthSq ℏ m s) := by
  rfl

/-- Squared London penetration depth $\lambda^2 = \frac{mc^2}{4\pi n_0 e^2}$, Eq. (10)
(`\label{parameters}`, `sarma4.tex:100`). -/
noncomputable def londonDepthSq (m c n₀ e : ℝ) : ℝ :=
  m * c ^ 2 / (4 * Real.pi * n₀ * e ^ 2)

theorem londonDepthSq_def (m c n₀ e : ℝ) :
    londonDepthSq m c n₀ e = m * c ^ 2 / (4 * Real.pi * n₀ * e ^ 2) := by
  rfl

/-- London penetration depth $\lambda = \sqrt{\frac{mc^2}{4\pi n_0 e^2}}$, Eq. (10)
(`\label{parameters}`, `sarma4.tex:100`). -/
noncomputable def londonDepth (m c n₀ e : ℝ) : ℝ :=
  Real.sqrt (londonDepthSq m c n₀ e)

theorem londonDepth_def (m c n₀ e : ℝ) :
    londonDepth m c n₀ e = Real.sqrt (londonDepthSq m c n₀ e) := by
  rfl

/-- Ginzburg-Landau parameter $\kappa = \frac{\lambda}{\xi}$, Eq. (10) (`\label{parameters}`,
`sarma4.tex:100`). -/
noncomputable def glParameter (ℏ m e c n₀ s : ℝ) : ℝ :=
  londonDepth m c n₀ e / coherenceLength ℏ m s

theorem glParameter_def (ℏ m e c n₀ s : ℝ) :
    glParameter ℏ m e c n₀ s = londonDepth m c n₀ e / coherenceLength ℏ m s := by
  rfl

/-- The Bogomol'nyi critical value $\kappa = 1/\sqrt{2}$ of the Ginzburg-Landau parameter separating
type-I ($\kappa < 1/\sqrt{2}$) and type-II ($\kappa > 1/\sqrt{2}$) superconductors
(`sarma4.tex:37, 199, 289, 321`). -/
noncomputable def bogomolnyiPoint : ℝ :=
  1 / Real.sqrt 2

theorem bogomolnyiPoint_def : bogomolnyiPoint = 1 / Real.sqrt 2 := by
  rfl

@[simp]
theorem bogomolnyiPoint_sq : bogomolnyiPoint ^ 2 = 1 / 2 := by
  rw [bogomolnyiPoint_def, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

@[simp]
theorem sqrt_two_mul_bogomolnyiPoint : Real.sqrt 2 * bogomolnyiPoint = 1 := by
  rw [bogomolnyiPoint_def, mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num))]

theorem bogomolnyiPoint_pos : 0 < bogomolnyiPoint := by
  rw [bogomolnyiPoint_def]
  positivity

theorem coherenceLengthSq_pos {ℏ m s : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0) (hs : s ≠ 0) :
    0 < coherenceLengthSq ℏ m s := by
  unfold coherenceLengthSq
  positivity

theorem coherenceLength_pos {ℏ m s : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0) (hs : s ≠ 0) :
    0 < coherenceLength ℏ m s :=
  Real.sqrt_pos.mpr (coherenceLengthSq_pos hℏ hm hs)

@[simp]
theorem coherenceLength_sq (ℏ m s : ℝ) :
    coherenceLength ℏ m s ^ 2 = coherenceLengthSq ℏ m s := by
  unfold coherenceLength coherenceLengthSq
  exact Real.sq_sqrt (by positivity)

theorem londonDepthSq_pos {m c n₀ e : ℝ} (hm : 0 < m) (hc : c ≠ 0) (hn₀ : 0 < n₀) (he : e ≠ 0) :
    0 < londonDepthSq m c n₀ e := by
  unfold londonDepthSq
  positivity

theorem londonDepth_pos {m c n₀ e : ℝ} (hm : 0 < m) (hc : c ≠ 0) (hn₀ : 0 < n₀) (he : e ≠ 0) :
    0 < londonDepth m c n₀ e :=
  Real.sqrt_pos.mpr (londonDepthSq_pos hm hc hn₀ he)

@[simp]
theorem londonDepth_sq {m c n₀ e : ℝ} (hm : 0 ≤ m) (hn₀ : 0 ≤ n₀) :
    londonDepth m c n₀ e ^ 2 = londonDepthSq m c n₀ e := by
  unfold londonDepth londonDepthSq
  exact Real.sq_sqrt (by positivity)

theorem glParameter_pos {ℏ m e c n₀ s : ℝ}
    (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : 0 < n₀) (hs : s ≠ 0) :
    0 < glParameter ℏ m e c n₀ s :=
  div_pos (londonDepth_pos hm hc hn₀ he) (coherenceLength_pos hℏ hm.ne' hs)

/-- Explicit expression for $\kappa^2 = \frac{\lambda^2}{\xi^2} =
\frac{m^3 s^2 c^2}{2\pi n_0 e^2 \hbar^2}$ from Eq. (10) (`\label{parameters}`, `sarma4.tex:100`). -/
theorem glParameter_sq {ℏ m e c n₀ s : ℝ}
    (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hn₀ : 0 < n₀) (hs : s ≠ 0) :
    glParameter ℏ m e c n₀ s ^ 2 =
      (m ^ 3 * s ^ 2 * c ^ 2) / (2 * Real.pi * n₀ * e ^ 2 * ℏ ^ 2) := by
  rw [glParameter_def, div_pow, londonDepth_sq hm.le hn₀.le, coherenceLength_sq]
  unfold londonDepthSq coherenceLengthSq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm' : m ≠ 0 := hm.ne'
  have hn₀' : n₀ ≠ 0 := hn₀.ne'
  field_simp [hℏ, hm', he, hn₀', hs, hpi]
  ring

/-- Characterization of the Bogomol'nyi point $\kappa = 1/\sqrt{2}$ in terms of the physical
parameters $(m, s, c, n_0, e, \hbar)$ of Eq. (10):
$$\kappa = \frac{1}{\sqrt{2}} \iff m^3 s^2 c^2 = \pi n_0 e^2 \hbar^2.$$ -/
theorem glParameter_eq_bogomolnyiPoint_iff {ℏ m e c n₀ s : ℝ}
    (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : 0 < n₀) (hs : s ≠ 0) :
    glParameter ℏ m e c n₀ s = bogomolnyiPoint ↔
      m ^ 3 * s ^ 2 * c ^ 2 = Real.pi * n₀ * e ^ 2 * ℏ ^ 2 := by
  have hκ_pos : 0 < glParameter ℏ m e c n₀ s := glParameter_pos hℏ hm he hc hn₀ hs
  have hb_pos : 0 < bogomolnyiPoint := bogomolnyiPoint_pos
  have hsq_iff :
      glParameter ℏ m e c n₀ s = bogomolnyiPoint ↔
        glParameter ℏ m e c n₀ s ^ 2 = bogomolnyiPoint ^ 2 := by
    constructor
    · intro h; rw [h]
    · intro h
      nlinarith [sq_nonneg (glParameter ℏ m e c n₀ s - bogomolnyiPoint)]
  rw [hsq_iff, glParameter_sq hℏ hm he hn₀ hs, bogomolnyiPoint_sq]
  have hdenom : 2 * Real.pi * n₀ * e ^ 2 * ℏ ^ 2 ≠ 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    positivity
  rw [div_eq_div_iff hdenom (by norm_num)]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2410_05179
