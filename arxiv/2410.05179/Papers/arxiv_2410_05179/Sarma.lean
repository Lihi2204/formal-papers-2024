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

public import Papers.arxiv_2410_05179.Bogomolnyi

/-!
# Sarma's Operator Method

Formalizes Section V ("Sarma's operator method", `sarma4.tex:225–296`) of Kyler and Kolomeisky,
*Sarma-Bogomol'nyi equations in superconductivity* (`arXiv:2410.05179v1`):

* 2D differential operators (`partialX2D`, `partialY2D`, `cPartialX2D`, `cPartialY2D`,
  `magneticField2D`) and $z$-independent 3D lifts (`lift2DWave`, `lift2DVectorPotential`).
* Eq. (28) (`\label{kinetic_momentum}`, `sarma4.tex:229–231`): kinetic momentum operators
  $\hat{\Pi}_x = -i\hbar\partial_x - \frac{e}{c} A_x$ and
  $\hat{\Pi}_y = -i\hbar\partial_y - \frac{e}{c} A_y$ (`kineticMomentumX`, `kineticMomentumY`).
* Eqs. (29)–(30) (`\label{GL_equation_Sarma}`, `sarma4.tex:232–240`):
  2D Ginzburg-Landau equation (`GLFieldEquation2DSarma`), 2D Ampère's law (`AmpereLaw2DSarma`),
  and exact equivalence with the 3D equations (Eqs. 2–3) for $z$-independent planar fields
  (`magneticField3D_lift2D`, `glFieldEquation3D_iff_2DSarma`, `ampereLaw3D_iff_2DSarma`).
* Eq. (31) (`\label{raising_lowering}`, `sarma4.tex:243–245`): Sarma raising and lowering operators
  $\hat{\Pi}^\pm = \hat{\Pi}_x \pm i\hat{\Pi}_y$ (`sarmaOp`, with `σ = 1` for $\hat{\Pi}^+$ and
  `σ = -1` for $\hat{\Pi}^-$).
* Eq. (32) (`\label{kinetic_momentum_square}`, `sarma4.tex:248–250`): the fundamental operator
  identity $(\hat{\Pi}_x^2 + \hat{\Pi}_y^2)\Psi = \hat{\Pi}^\mp \hat{\Pi}^\pm \Psi \pm
  \frac{e\hbar}{c} H \Psi$ (`kineticMomentum_commutator`, `kineticMomentumSq_eq_sarmaOp`).
* Eqs. (33)–(34) (`\label{S1}`, `sarma4.tex:253–260`): the general 2D
  Sarma-Bogomol'nyi equations $\hat{\Pi}^\pm \Psi = 0$ (`SarmaBogomolnyiEq1`) and
  $\pm\frac{e\hbar}{2mc} H + \frac{ms^2}{n_0}(|\Psi|^2 - n_0) = 0$ (`SarmaBogomolnyiEq2`),
  together with the local reduction of Eq. (29) to Eq. (34) (`sarma_implies_glEquation2D`).
* Eqs. (35)–(39) (`\label{complex_Ampere}`, `sarma4.tex:264–291`): complex Ampère's law
  (`complexAmpereLaw_iff`), explicit form of $\hat{\Pi}^\pm \Psi = 0$ (`sarmaEq1_explicit_iff`),
  independent differentiation of Eq. (34) (`independent_complexGradH_eq`), consistency of both
  upper-sign (`σ = 1`) and lower-sign (`σ = -1`) SB equations with Ampère's law uniquely at the
  Bogomol'nyi point $\kappa = 1/\sqrt{2}$ (`sarma_ampere_consistency_iff`), and automatic
  satisfaction of both 2D and lifted 3D GL field equations without flux quantization
  (`sarma_solves_gl_at_bogomolnyiPoint`, `sarma_solves_gl3D_at_bogomolnyiPoint`).
* Joint non-vacuity witnesses (`nonvacuity_bogomolnyi_sarma_uniform_state`,
  `nonvacuity_bogomolnyi_sarma_nondegenerate`): explicit solutions at $\kappa = 1/\sqrt{2}$,
  including a non-degenerate spatially varying configuration with
  $\Psi(0,0)(\hat{\Pi}^{-\sigma}\Psi(0,0))^* \neq 0$.

## Main declarations

* `Papers.arxiv_2410_05179.kineticMomentumX`
* `Papers.arxiv_2410_05179.kineticMomentumY`
* `Papers.arxiv_2410_05179.sarmaOp`
* `Papers.arxiv_2410_05179.glFieldEquation3D_iff_2DSarma`
* `Papers.arxiv_2410_05179.ampereLaw3D_iff_2DSarma`
* `Papers.arxiv_2410_05179.kineticMomentumSq_eq_sarmaOp`
* `Papers.arxiv_2410_05179.SarmaBogomolnyiEq1`
* `Papers.arxiv_2410_05179.SarmaBogomolnyiEq2`
* `Papers.arxiv_2410_05179.sarma_implies_glEquation2D`
* `Papers.arxiv_2410_05179.complexAmpereLaw_iff`
* `Papers.arxiv_2410_05179.sarma_ampere_consistency_iff`
* `Papers.arxiv_2410_05179.sarma_solves_gl_at_bogomolnyiPoint`
* `Papers.arxiv_2410_05179.sarma_solves_gl3D_at_bogomolnyiPoint`
* `Papers.arxiv_2410_05179.nonvacuity_bogomolnyi_sarma_uniform_state`
* `Papers.arxiv_2410_05179.nonvacuity_bogomolnyi_sarma_nondegenerate`
-/

public section

namespace Papers.arxiv_2410_05179

open MeasureTheory Complex Real Filter Topology

/-! ### 2D Differential Operators and Kinetic Momentum Operators (Eqs. 28–31) -/

/-- 2D partial derivative $\partial_x f(x, y)$ of a real scalar field $f : \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$. -/
noncomputable def partialX2D (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t : ℝ => f (t, p.2)) p.1

theorem partialX2D_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialX2D f p = deriv (fun t : ℝ => f (t, p.2)) p.1 := by
  rfl

/-- 2D partial derivative $\partial_y f(x, y)$ of a real scalar field $f : \mathbb{R} \times
\mathbb{R} \to \mathbb{R}$. -/
noncomputable def partialY2D (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun t : ℝ => f (p.1, t)) p.2

theorem partialY2D_def (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialY2D f p = deriv (fun t : ℝ => f (p.1, t)) p.2 := by
  rfl

/-- 2D partial derivative $\partial_x \Psi(x, y)$ of a complex scalar field
$\Psi : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$. -/
noncomputable def cPartialX2D (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun t : ℝ => Ψ (t, p.2)) p.1

theorem cPartialX2D_def (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    cPartialX2D Ψ p = deriv (fun t : ℝ => Ψ (t, p.2)) p.1 := by
  rfl

/-- 2D partial derivative $\partial_y \Psi(x, y)$ of a complex scalar field
$\Psi : \mathbb{R} \times \mathbb{R} \to \mathbb{C}$. -/
noncomputable def cPartialY2D (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun t : ℝ => Ψ (p.1, t)) p.2

theorem cPartialY2D_def (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    cPartialY2D Ψ p = deriv (fun t : ℝ => Ψ (p.1, t)) p.2 := by
  rfl

/-- Out-of-plane magnetic field $H(x, y) = \partial_x A_y - \partial_y A_x$ for a planar vector
potential $(A_x, A_y)$ (`sarma4.tex:232`). -/
noncomputable def magneticField2D (Ax Ay : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialX2D Ay p - partialY2D Ax p

theorem magneticField2D_def (Ax Ay : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    magneticField2D Ax Ay p = partialX2D Ay p - partialY2D Ax p := by
  rfl

/-- $x$-component of the kinetic momentum operator, Eq. (28) (`\label{kinetic_momentum}`,
`sarma4.tex:229–231`):
$$\hat{\Pi}_x \Psi = -i\hbar \frac{\partial\Psi}{\partial x} - \frac{e}{c} A_x \Psi.$$ -/
noncomputable def kineticMomentumX (ℏ e c : ℝ) (Ax : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  -(Complex.I * (ℏ : ℂ)) * cPartialX2D Ψ p - ((e / c : ℝ) : ℂ) * (Ax p : ℂ) * Ψ p

theorem kineticMomentumX_def (ℏ e c : ℝ) (Ax : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    kineticMomentumX ℏ e c Ax Ψ p =
      -(Complex.I * (ℏ : ℂ)) * cPartialX2D Ψ p - ((e / c : ℝ) : ℂ) * (Ax p : ℂ) * Ψ p := by
  rfl

/-- $y$-component of the kinetic momentum operator, Eq. (28) (`\label{kinetic_momentum}`,
`sarma4.tex:229–231`):
$$\hat{\Pi}_y \Psi = -i\hbar \frac{\partial\Psi}{\partial y} - \frac{e}{c} A_y \Psi.$$ -/
noncomputable def kineticMomentumY (ℏ e c : ℝ) (Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  -(Complex.I * (ℏ : ℂ)) * cPartialY2D Ψ p - ((e / c : ℝ) : ℂ) * (Ay p : ℂ) * Ψ p

theorem kineticMomentumY_def (ℏ e c : ℝ) (Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    kineticMomentumY ℏ e c Ay Ψ p =
      -(Complex.I * (ℏ : ℂ)) * cPartialY2D Ψ p - ((e / c : ℝ) : ℂ) * (Ay p : ℂ) * Ψ p := by
  rfl

/-- Sarma raising (`σ = 1`) and lowering (`σ = -1`) operators, Eq. (31)
(`\label{raising_lowering}`, `sarma4.tex:243–245`):
$$\hat{\Pi}^\pm = \hat{\Pi}_x \pm i\hat{\Pi}_y.$$ -/
noncomputable def sarmaOp (σ : ℝ) (ℏ e c : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  kineticMomentumX ℏ e c Ax Ψ p + (σ : ℂ) * Complex.I * kineticMomentumY ℏ e c Ay Ψ p

theorem sarmaOp_def (σ : ℝ) (ℏ e c : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    sarmaOp σ ℏ e c Ax Ay Ψ p =
      kineticMomentumX ℏ e c Ax Ψ p + (σ : ℂ) * Complex.I * kineticMomentumY ℏ e c Ay Ψ p := by
  rfl

/-! ### 2D Ginzburg-Landau Equations in Sarma Form (Eqs. 29–30) -/

/-- First 2D Ginzburg-Landau equation written in terms of the kinetic momentum operators, Eq. (29)
(`\label{GL_equation_Sarma}`, `sarma4.tex:234–236`):
$$\left[\frac{1}{2m}(\hat{\Pi}_x^2 + \hat{\Pi}_y^2)
  + \frac{ms^2}{n_0}(|\Psi|^2 - n_0)\right]\Psi = 0.$$ -/
def GLFieldEquation2DSarma (ℏ m e c n₀ s : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : Prop :=
  ((1 / (2 * m) : ℝ) : ℂ) *
      (kineticMomentumX ℏ e c Ax (kineticMomentumX ℏ e c Ax Ψ) p +
        kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) p) +
    (((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) : ℝ) : ℂ) * Ψ p = 0

@[simp]
theorem glFieldEquation2DSarma_iff (ℏ m e c n₀ s : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) :
    GLFieldEquation2DSarma ℏ m e c n₀ s Ax Ay Ψ p ↔
      ((1 / (2 * m) : ℝ) : ℂ) *
          (kineticMomentumX ℏ e c Ax (kineticMomentumX ℏ e c Ax Ψ) p +
            kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) p) +
        (((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) : ℝ) : ℂ) * Ψ p = 0 := by
  rfl

/-- 2D Ampère's law in Sarma's kinetic-momentum form, Eq. (30) (`\label{Ampere's_law_Sarma}`,
`sarma4.tex:238–240`): for $\mathbf{H} = H(x,y)\mathbf{e}_z$,
$$\frac{\partial H}{\partial y} = \frac{2\pi e}{mc}\left[\Psi^*\hat{\Pi}_x\Psi +
  \Psi(\hat{\Pi}_x\Psi)^*\right], \qquad
-\frac{\partial H}{\partial x} = \frac{2\pi e}{mc}\left[\Psi^*\hat{\Pi}_y\Psi +
  \Psi(\hat{\Pi}_y\Psi)^*\right].$$ -/
def AmpereLaw2DSarma (ℏ m e c : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : Prop :=
  (partialY2D (magneticField2D Ax Ay) p : ℂ) =
      ((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
        (starRingEnd ℂ (Ψ p) * kineticMomentumX ℏ e c Ax Ψ p +
          Ψ p * starRingEnd ℂ (kineticMomentumX ℏ e c Ax Ψ p)) ∧
  (-(partialX2D (magneticField2D Ax Ay) p) : ℂ) =
      ((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
        (starRingEnd ℂ (Ψ p) * kineticMomentumY ℏ e c Ay Ψ p +
          Ψ p * starRingEnd ℂ (kineticMomentumY ℏ e c Ay Ψ p))

@[simp]
theorem ampereLaw2DSarma_iff (ℏ m e c : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) :
    AmpereLaw2DSarma ℏ m e c Ax Ay Ψ p ↔
      (partialY2D (magneticField2D Ax Ay) p : ℂ) =
        ((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
          (starRingEnd ℂ (Ψ p) * kineticMomentumX ℏ e c Ax Ψ p +
            Ψ p * starRingEnd ℂ (kineticMomentumX ℏ e c Ax Ψ p)) ∧
      (-(partialX2D (magneticField2D Ax Ay) p) : ℂ) =
        ((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
          (starRingEnd ℂ (Ψ p) * kineticMomentumY ℏ e c Ay Ψ p +
            Ψ p * starRingEnd ℂ (kineticMomentumY ℏ e c Ay Ψ p)) := by
  rfl

/-! ### Reduction of 3D GL Equations (Eqs. 2–3) to 2D Sarma Form (Eqs. 29–30) -/

/-- Lift a planar 2D wave function $\Psi(x, y)$ to a $z$-independent 3D wave function
$\Psi_{3\mathrm{D}}(x, y, z) = \Psi(x, y)$ (`sarma4.tex:232`). -/
def lift2DWave (Ψ : ℝ × ℝ → ℂ) (r : Fin 3 → ℝ) : ℂ :=
  Ψ (r 0, r 1)

@[simp]
theorem lift2DWave_apply (Ψ : ℝ × ℝ → ℂ) (r : Fin 3 → ℝ) :
    lift2DWave Ψ r = Ψ (r 0, r 1) := by
  rfl

/-- Lift a planar 2D vector potential $(A_x(x, y), A_y(x, y))$ to a $z$-independent 3D vector
potential $\mathbf{A}_{3\mathrm{D}}(x, y, z) = (A_x(x, y), A_y(x, y), 0)$ (`sarma4.tex:232`). -/
def lift2DVectorPotential (Ax Ay : ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Ax (r 0, r 1), Ay (r 0, r 1), 0]

@[simp]
theorem lift2DVectorPotential_zero (Ax Ay : ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) :
    lift2DVectorPotential Ax Ay r 0 = Ax (r 0, r 1) := by
  rfl

@[simp]
theorem lift2DVectorPotential_one (Ax Ay : ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) :
    lift2DVectorPotential Ax Ay r 1 = Ay (r 0, r 1) := by
  rfl

@[simp]
theorem lift2DVectorPotential_two (Ax Ay : ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) :
    lift2DVectorPotential Ax Ay r 2 = 0 := by
  rfl

private lemma partialDeriv3D_lift2D_zero (f : ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) :
    partialDeriv3D 0 (fun x => f (x 0, x 1)) r = partialX2D f (r 0, r 1) := by
  rw [partialDeriv3D_def, partialX2D_def]
  congr 1

private lemma partialDeriv3D_lift2D_one (f : ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) :
    partialDeriv3D 1 (fun x => f (x 0, x 1)) r = partialY2D f (r 0, r 1) := by
  rw [partialDeriv3D_def, partialY2D_def]
  congr 1

private lemma partialDeriv3D_lift2D_two (f : ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) :
    partialDeriv3D 2 (fun x => f (x 0, x 1)) r = 0 := by
  rw [partialDeriv3D_def]
  have hfun : (fun t : ℝ => f (Function.update r 2 t 0, Function.update r 2 t 1)) =
      fun _ => f (r 0, r 1) := by
    funext t; simp
  rw [hfun, deriv_const]

private lemma cPartialDeriv3D_lift2D_zero (Ψ : ℝ × ℝ → ℂ) (r : Fin 3 → ℝ) :
    cPartialDeriv3D 0 (lift2DWave Ψ) r = cPartialX2D Ψ (r 0, r 1) := by
  rw [cPartialDeriv3D_def, cPartialX2D_def]
  congr 1

private lemma cPartialDeriv3D_lift2D_one (Ψ : ℝ × ℝ → ℂ) (r : Fin 3 → ℝ) :
    cPartialDeriv3D 1 (lift2DWave Ψ) r = cPartialY2D Ψ (r 0, r 1) := by
  rw [cPartialDeriv3D_def, cPartialY2D_def]
  congr 1

private lemma cPartialDeriv3D_lift2D_two (Ψ : ℝ × ℝ → ℂ) (r : Fin 3 → ℝ) :
    cPartialDeriv3D 2 (lift2DWave Ψ) r = 0 := by
  rw [cPartialDeriv3D_def]
  have hfun : (fun t : ℝ => lift2DWave Ψ (Function.update r 2 t)) = fun _ => Ψ (r 0, r 1) := by
    funext t; simp [lift2DWave_apply]
  rw [hfun, deriv_const]

/-- A $z$-independent planar vector potential $\mathbf{A} = (A_x(x,y), A_y(x,y), 0)$ produces a
magnetic field pointing purely along the $z$-axis: $\mathbf{H} = H(x,y)\mathbf{e}_z$ with
$H = \partial_x A_y - \partial_y A_x$ (`sarma4.tex:232`). -/
theorem magneticField3D_lift2D (Ax Ay : ℝ × ℝ → ℝ) (r : Fin 3 → ℝ) :
    magneticField3D (lift2DVectorPotential Ax Ay) r =
      ![0, 0, magneticField2D Ax Ay (r 0, r 1)] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, magneticField3D_apply, curl3D_zero,
      lift2DVectorPotential_two, lift2DVectorPotential_one, Matrix.cons_val_zero]
    rw [partialDeriv3D_def, deriv_const, partialDeriv3D_lift2D_two, sub_self]
  · simp only [Fin.mk_one, Fin.isValue, magneticField3D_apply, curl3D_one,
      lift2DVectorPotential_zero, lift2DVectorPotential_two, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [partialDeriv3D_lift2D_two, partialDeriv3D_def, deriv_const, sub_self]
  · simp only [Fin.reduceFinMk, Fin.isValue, magneticField3D_apply, curl3D_two,
      lift2DVectorPotential_one, lift2DVectorPotential_zero, Matrix.cons_val]
    rw [partialDeriv3D_lift2D_zero, partialDeriv3D_lift2D_one, magneticField2D_def]

/-- Relation between the 3D gauge-covariant gradient of a $z$-independent planar field and the
2D kinetic momentum operators (Eq. 28, `sarma4.tex:229–235`). -/
theorem covariantGrad3D_lift2D {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e c : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (Ψ : ℝ × ℝ → ℂ) (r : Fin 3 → ℝ) :
    covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) r 0 =
        (Complex.I / (ℏ : ℂ)) * kineticMomentumX ℏ e c Ax Ψ (r 0, r 1) ∧
      covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) r 1 =
        (Complex.I / (ℏ : ℂ)) * kineticMomentumY ℏ e c Ay Ψ (r 0, r 1) ∧
      covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) r 2 = 0 := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [covariantGrad3D_apply, cPartialDeriv3D_lift2D_zero, lift2DVectorPotential_zero,
      lift2DWave_apply, kineticMomentumX_def]
    push_cast
    field_simp [hℏC]
    linear_combination ((ℏ : ℂ) * cPartialX2D Ψ (r 0, r 1)) * hI2
  · rw [covariantGrad3D_apply, cPartialDeriv3D_lift2D_one, lift2DVectorPotential_one,
      lift2DWave_apply, kineticMomentumY_def]
    push_cast
    field_simp [hℏC]
    linear_combination ((ℏ : ℂ) * cPartialY2D Ψ (r 0, r 1)) * hI2
  · rw [covariantGrad3D_apply, cPartialDeriv3D_lift2D_two, lift2DVectorPotential_two]
    simp

/-- For $z$-independent planar fields $\Psi(x,y)$ and $\mathbf{A} = (A_x(x,y), A_y(x,y), 0)$,
the 3D first Ginzburg-Landau equation (Eq. 2) is equivalent to the 2D kinetic-momentum GL
equation (Eq. 29, `sarma4.tex:232–236`). -/
theorem glFieldEquation3D_iff_2DSarma {ℏ : ℝ} (hℏ : ℏ ≠ 0) (m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (r : Fin 3 → ℝ) :
    GLFieldEquation3D ℏ m e c n₀ s (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r ↔
      GLFieldEquation2DSarma ℏ m e c n₀ s Ax Ay Ψ (r 0, r 1) := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have h0 :
      cPartialDeriv3D 0
          (fun x => covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) x 0) r -
        Complex.I * ((e / (ℏ * c) : ℝ) : ℂ) * (lift2DVectorPotential Ax Ay r 0 : ℂ) *
          covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) r 0 =
      -(1 / (ℏ : ℂ) ^ 2) *
        kineticMomentumX ℏ e c Ax (kineticMomentumX ℏ e c Ax Ψ) (r 0, r 1) := by
    have hfun : (fun x : Fin 3 → ℝ =>
        covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) x 0) =
        fun x => (Complex.I / (ℏ : ℂ)) * kineticMomentumX ℏ e c Ax Ψ (x 0, x 1) := by
      funext x; exact (covariantGrad3D_lift2D hℏ e c Ax Ay Ψ x).1
    rw [hfun, (covariantGrad3D_lift2D hℏ e c Ax Ay Ψ r).1, cPartialDeriv3D_def]
    have hslice : (fun t : ℝ =>
        (Complex.I / (ℏ : ℂ)) *
          kineticMomentumX ℏ e c Ax Ψ (Function.update r 0 t 0, Function.update r 0 t 1)) =
        fun t : ℝ => (Complex.I / (ℏ : ℂ)) * kineticMomentumX ℏ e c Ax Ψ (t, r 1) := by
      funext t; simp
    rw [hslice, deriv_const_mul_field, lift2DVectorPotential_zero,
      kineticMomentumX_def (Ψ := kineticMomentumX ℏ e c Ax Ψ), cPartialX2D_def]
    push_cast
    field_simp [hℏC]
    linear_combination
      -(((e : ℂ) / (c : ℂ)) * (Ax (r 0, r 1) : ℂ) * kineticMomentumX ℏ e c Ax Ψ (r 0, r 1)) * hI2
  have h1 :
      cPartialDeriv3D 1
          (fun x => covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) x 1) r -
        Complex.I * ((e / (ℏ * c) : ℝ) : ℂ) * (lift2DVectorPotential Ax Ay r 1 : ℂ) *
          covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) r 1 =
      -(1 / (ℏ : ℂ) ^ 2) *
        kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) (r 0, r 1) := by
    have hfun : (fun x : Fin 3 → ℝ =>
        covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) x 1) =
        fun x => (Complex.I / (ℏ : ℂ)) * kineticMomentumY ℏ e c Ay Ψ (x 0, x 1) := by
      funext x; exact (covariantGrad3D_lift2D hℏ e c Ax Ay Ψ x).2.1
    rw [hfun, (covariantGrad3D_lift2D hℏ e c Ax Ay Ψ r).2.1, cPartialDeriv3D_def]
    have hslice : (fun t : ℝ =>
        (Complex.I / (ℏ : ℂ)) *
          kineticMomentumY ℏ e c Ay Ψ (Function.update r 1 t 0, Function.update r 1 t 1)) =
        fun t : ℝ => (Complex.I / (ℏ : ℂ)) * kineticMomentumY ℏ e c Ay Ψ (r 0, t) := by
      funext t; simp
    rw [hslice, deriv_const_mul_field, lift2DVectorPotential_one,
      kineticMomentumY_def (Ψ := kineticMomentumY ℏ e c Ay Ψ), cPartialY2D_def]
    push_cast
    field_simp [hℏC]
    linear_combination
      -(((e : ℂ) / (c : ℂ)) * (Ay (r 0, r 1) : ℂ) * kineticMomentumY ℏ e c Ay Ψ (r 0, r 1)) * hI2
  have h2 :
      cPartialDeriv3D 2
          (fun x => covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) x 2) r -
        Complex.I * ((e / (ℏ * c) : ℝ) : ℂ) * (lift2DVectorPotential Ax Ay r 2 : ℂ) *
          covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) r 2 = 0 := by
    have hfun : (fun x : Fin 3 → ℝ =>
        covariantGrad3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) x 2) = fun _ => 0 := by
      funext x; exact (covariantGrad3D_lift2D hℏ e c Ax Ay Ψ x).2.2
    rw [hfun, cPartialDeriv3D_def, deriv_const, lift2DVectorPotential_two]
    simp
  have hLap :
      covariantLaplacian3D ℏ e c (lift2DVectorPotential Ax Ay) (lift2DWave Ψ) r =
        -(1 / (ℏ : ℂ) ^ 2) *
          (kineticMomentumX ℏ e c Ax (kineticMomentumX ℏ e c Ax Ψ) (r 0, r 1) +
            kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) (r 0, r 1)) := by
    rw [covariantLaplacian3D_def, Fin.sum_univ_three, h0, h1, h2]
    ring
  rw [glFieldEquation3D_iff, glEquationLHS3D_def, glFieldEquation2DSarma_iff, hLap,
    lift2DWave_apply]
  have hrew :
      -((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) *
          (-(1 / (ℏ : ℂ) ^ 2) *
            (kineticMomentumX ℏ e c Ax (kineticMomentumX ℏ e c Ax Ψ) (r 0, r 1) +
              kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) (r 0, r 1))) =
        ((1 / (2 * m) : ℝ) : ℂ) *
          (kineticMomentumX ℏ e c Ax (kineticMomentumX ℏ e c Ax Ψ) (r 0, r 1) +
            kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) (r 0, r 1)) := by
    push_cast
    field_simp [hℏC]
  rw [hrew]

/-- For $z$-independent planar fields $\Psi(x,y)$ and $\mathbf{A} = (A_x(x,y), A_y(x,y), 0)$,
3D Ampère's law (Eq. 3) is equivalent to 2D Ampère's law in Sarma kinetic-momentum form
(Eq. 30, `sarma4.tex:232–240`). -/
theorem ampereLaw3D_iff_2DSarma (ℏ m e c : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (r : Fin 3 → ℝ) :
    AmpereLaw3D ℏ m e c (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r ↔
      AmpereLaw2DSarma ℏ m e c Ax Ay Ψ (r 0, r 1) := by
  have hHfun : magneticField3D (lift2DVectorPotential Ax Ay) =
      fun x => ![0, 0, magneticField2D Ax Ay (x 0, x 1)] := by
    funext x; exact magneticField3D_lift2D Ax Ay x
  have hH2 : (fun x : Fin 3 → ℝ => magneticField3D (lift2DVectorPotential Ax Ay) x 2) =
      fun x => magneticField2D Ax Ay (x 0, x 1) := by
    funext x; rw [hHfun]; rfl
  have hH1 : (fun x : Fin 3 → ℝ => magneticField3D (lift2DVectorPotential Ax Ay) x 1) =
      fun _ => 0 := by
    funext x; rw [hHfun]; rfl
  have hH0 : (fun x : Fin 3 → ℝ => magneticField3D (lift2DVectorPotential Ax Ay) x 0) =
      fun _ => 0 := by
    funext x; rw [hHfun]; rfl
  have hcurl0 :
      curl3D (magneticField3D (lift2DVectorPotential Ax Ay)) r 0 =
        partialY2D (magneticField2D Ax Ay) (r 0, r 1) := by
    rw [curl3D_zero, hH2, hH1, partialDeriv3D_lift2D_one, partialDeriv3D_def, deriv_const, sub_zero]
  have hcurl1 :
      curl3D (magneticField3D (lift2DVectorPotential Ax Ay)) r 1 =
        -partialX2D (magneticField2D Ax Ay) (r 0, r 1) := by
    rw [curl3D_one, hH0, hH2, partialDeriv3D_def, deriv_const, partialDeriv3D_lift2D_zero, zero_sub]
  have hcurl2 :
      curl3D (magneticField3D (lift2DVectorPotential Ax Ay)) r 2 = 0 := by
    rw [curl3D_two, hH1, hH0, partialDeriv3D_def, deriv_const, partialDeriv3D_def, deriv_const,
      sub_self]
  have hcur0 :
      ((4 * Real.pi / c *
          supercurrentDensity3D ℏ m e c (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r 0 : ℝ) : ℂ) =
        ((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
          (starRingEnd ℂ (Ψ (r 0, r 1)) * kineticMomentumX ℏ e c Ax Ψ (r 0, r 1) +
            Ψ (r 0, r 1) * starRingEnd ℂ (kineticMomentumX ℏ e c Ax Ψ (r 0, r 1))) := by
    have him := im_paramagneticCurrentTerm_eq_zero ℏ m e (lift2DWave Ψ) r 0
    have hre :
        (((Complex.I * ((e * ℏ / (2 * m) : ℝ) : ℂ)) *
          (lift2DWave Ψ r * starRingEnd ℂ (cPartialDeriv3D 0 (lift2DWave Ψ) r) -
            starRingEnd ℂ (lift2DWave Ψ r) * cPartialDeriv3D 0 (lift2DWave Ψ) r)).re : ℂ) =
        (Complex.I * ((e * ℏ / (2 * m) : ℝ) : ℂ)) *
          (lift2DWave Ψ r * starRingEnd ℂ (cPartialDeriv3D 0 (lift2DWave Ψ) r) -
            starRingEnd ℂ (lift2DWave Ψ r) * cPartialDeriv3D 0 (lift2DWave Ψ) r) :=
      Complex.ext (by simp) (by simp only [Complex.ofReal_im]; exact him.symm)
    rw [supercurrentDensity3D_def, Complex.ofReal_mul, Complex.ofReal_sub, hre]
    rw [cPartialDeriv3D_lift2D_zero, lift2DWave_apply, lift2DVectorPotential_zero,
      kineticMomentumX_def]
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hcur1 :
      ((4 * Real.pi / c *
          supercurrentDensity3D ℏ m e c (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r 1 : ℝ) : ℂ) =
        ((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
          (starRingEnd ℂ (Ψ (r 0, r 1)) * kineticMomentumY ℏ e c Ay Ψ (r 0, r 1) +
            Ψ (r 0, r 1) * starRingEnd ℂ (kineticMomentumY ℏ e c Ay Ψ (r 0, r 1))) := by
    have him := im_paramagneticCurrentTerm_eq_zero ℏ m e (lift2DWave Ψ) r 1
    have hre :
        (((Complex.I * ((e * ℏ / (2 * m) : ℝ) : ℂ)) *
          (lift2DWave Ψ r * starRingEnd ℂ (cPartialDeriv3D 1 (lift2DWave Ψ) r) -
            starRingEnd ℂ (lift2DWave Ψ r) * cPartialDeriv3D 1 (lift2DWave Ψ) r)).re : ℂ) =
        (Complex.I * ((e * ℏ / (2 * m) : ℝ) : ℂ)) *
          (lift2DWave Ψ r * starRingEnd ℂ (cPartialDeriv3D 1 (lift2DWave Ψ) r) -
            starRingEnd ℂ (lift2DWave Ψ r) * cPartialDeriv3D 1 (lift2DWave Ψ) r) :=
      Complex.ext (by simp) (by simp only [Complex.ofReal_im]; exact him.symm)
    rw [supercurrentDensity3D_def, Complex.ofReal_mul, Complex.ofReal_sub, hre]
    rw [cPartialDeriv3D_lift2D_one, lift2DWave_apply, lift2DVectorPotential_one,
      kineticMomentumY_def]
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hcur2 :
      supercurrentDensity3D ℏ m e c (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r 2 = 0 := by
    rw [supercurrentDensity3D_def, cPartialDeriv3D_lift2D_two, lift2DVectorPotential_two]
    simp
  rw [ampereLaw3D_iff, ampereLaw2DSarma_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h 0; rw [hcurl0] at h0; rw [← hcur0]; exact_mod_cast h0
    · have h1 := h 1; rw [hcurl1] at h1; rw [← hcur1]; exact_mod_cast h1
  · rintro ⟨hx, hy⟩ i
    fin_cases i
    · change curl3D (magneticField3D (lift2DVectorPotential Ax Ay)) r 0 =
        4 * Real.pi / c *
          supercurrentDensity3D ℏ m e c (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r 0
      rw [hcurl0]; rw [← hcur0] at hx; exact Complex.ofReal_injective hx
    · change curl3D (magneticField3D (lift2DVectorPotential Ax Ay)) r 1 =
        4 * Real.pi / c *
          supercurrentDensity3D ℏ m e c (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r 1
      rw [hcurl1]; rw [← hcur1, ← Complex.ofReal_neg] at hy; exact Complex.ofReal_injective hy
    · change curl3D (magneticField3D (lift2DVectorPotential Ax Ay)) r 2 =
        4 * Real.pi / c *
          supercurrentDensity3D ℏ m e c (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r 2
      rw [hcurl2, hcur2, mul_zero]

/-! ### Fundamental Operator Identity (Eq. 32) -/

/-- Commutator identity for the kinetic momentum operators:
$$(\hat{\Pi}_x \hat{\Pi}_y - \hat{\Pi}_y \hat{\Pi}_x)\Psi
  = \frac{i e \hbar}{c} H \Psi$$
assuming smoothness (equality of mixed partial derivatives $\partial_x\partial_y\Psi =
\partial_y\partial_x\Psi$) (`sarma4.tex:246–250`). -/
theorem kineticMomentum_commutator (ℏ e c : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ)
    (hDiffAxY : DifferentiableAt ℝ (fun t : ℝ => Ax (p.1, t)) p.2)
    (hDiffAyX : DifferentiableAt ℝ (fun t : ℝ => Ay (t, p.2)) p.1)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΨXY : DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, p.2)) p.1)
    (hDiffΨYX : DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (p.1, t)) p.2)
    (hSchwarz : cPartialX2D (cPartialY2D Ψ) p = cPartialY2D (cPartialX2D Ψ) p) :
    kineticMomentumX ℏ e c Ax (kineticMomentumY ℏ e c Ay Ψ) p -
        kineticMomentumY ℏ e c Ay (kineticMomentumX ℏ e c Ax Ψ) p =
      Complex.I * ((e * ℏ / c : ℝ) : ℂ) * (magneticField2D Ax Ay p : ℂ) * Ψ p := by
  rw [kineticMomentumX_def, kineticMomentumY_def, kineticMomentumY_def, kineticMomentumX_def,
    magneticField2D_def]
  have h1 :
      cPartialX2D (kineticMomentumY ℏ e c Ay Ψ) p =
        -(Complex.I * (ℏ : ℂ)) * cPartialX2D (cPartialY2D Ψ) p -
          ((e / c : ℝ) : ℂ) *
            ((partialX2D Ay p : ℂ) * Ψ p + (Ay p : ℂ) * cPartialX2D Ψ p) := by
    rw [cPartialX2D_def]
    have hfun : (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, p.2)) =
        fun t : ℝ =>
          -(Complex.I * (ℏ : ℂ)) * cPartialY2D Ψ (t, p.2) -
            ((e / c : ℝ) : ℂ) * ((Ay (t, p.2) : ℂ) * Ψ (t, p.2)) := by
      funext t; rw [kineticMomentumY_def]; ring
    rw [hfun]
    have hd1 : HasDerivAt (fun t : ℝ => -(Complex.I * (ℏ : ℂ)) * cPartialY2D Ψ (t, p.2))
        (-(Complex.I * (ℏ : ℂ)) * cPartialX2D (cPartialY2D Ψ) p) p.1 :=
      hDiffΨXY.hasDerivAt.const_mul (-(Complex.I * (ℏ : ℂ)))
    have hdAy : HasDerivAt (fun t : ℝ => (Ay (t, p.2) : ℂ))
        ((partialX2D Ay p : ℝ) : ℂ) p.1 := hDiffAyX.hasDerivAt.ofReal_comp
    have hdΨ : HasDerivAt (fun t : ℝ => Ψ (t, p.2)) (cPartialX2D Ψ p) p.1 := hDiffΨX.hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ => ((e / c : ℝ) : ℂ) * ((Ay (t, p.2) : ℂ) * Ψ (t, p.2)))
        (((e / c : ℝ) : ℂ) * ((partialX2D Ay p : ℂ) * Ψ p + (Ay p : ℂ) * cPartialX2D Ψ p)) p.1 := by
      have h := (hdAy.mul hdΨ).const_mul ((e / c : ℝ) : ℂ)
      exact h
    exact (hd1.sub hd2).deriv
  have h2 :
      cPartialY2D (kineticMomentumX ℏ e c Ax Ψ) p =
        -(Complex.I * (ℏ : ℂ)) * cPartialY2D (cPartialX2D Ψ) p -
          ((e / c : ℝ) : ℂ) *
            ((partialY2D Ax p : ℂ) * Ψ p + (Ax p : ℂ) * cPartialY2D Ψ p) := by
    rw [cPartialY2D_def]
    have hfun : (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t)) =
        fun t : ℝ =>
          -(Complex.I * (ℏ : ℂ)) * cPartialX2D Ψ (p.1, t) -
            ((e / c : ℝ) : ℂ) * ((Ax (p.1, t) : ℂ) * Ψ (p.1, t)) := by
      funext t; rw [kineticMomentumX_def]; ring
    rw [hfun]
    have hd1 : HasDerivAt (fun t : ℝ => -(Complex.I * (ℏ : ℂ)) * cPartialX2D Ψ (p.1, t))
        (-(Complex.I * (ℏ : ℂ)) * cPartialY2D (cPartialX2D Ψ) p) p.2 :=
      hDiffΨYX.hasDerivAt.const_mul (-(Complex.I * (ℏ : ℂ)))
    have hdAx : HasDerivAt (fun t : ℝ => (Ax (p.1, t) : ℂ))
        ((partialY2D Ax p : ℝ) : ℂ) p.2 := hDiffAxY.hasDerivAt.ofReal_comp
    have hdΨ : HasDerivAt (fun t : ℝ => Ψ (p.1, t)) (cPartialY2D Ψ p) p.2 := hDiffΨY.hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ => ((e / c : ℝ) : ℂ) * ((Ax (p.1, t) : ℂ) * Ψ (p.1, t)))
        (((e / c : ℝ) : ℂ) * ((partialY2D Ax p : ℂ) * Ψ p + (Ax p : ℂ) * cPartialY2D Ψ p)) p.2 := by
      have h := (hdAx.mul hdΨ).const_mul ((e / c : ℝ) : ℂ)
      exact h
    exact (hd1.sub hd2).deriv
  rw [h1, h2, hSchwarz]
  push_cast
  ring

/-- Fundamental Sarma-Bogomol'nyi operator identity, Eq. (32) (`\label{kinetic_momentum_square}`,
`sarma4.tex:248–250`): for $\sigma \in \{+1, -1\}$ ($\sigma^2 = 1$),
$$(\hat{\Pi}_x^2 + \hat{\Pi}_y^2)\Psi = \hat{\Pi}^{-\sigma}\hat{\Pi}^{\sigma}\Psi
  + \sigma \frac{e\hbar}{c} H \Psi.$$ -/
theorem kineticMomentumSq_eq_sarmaOp {σ : ℝ} (hσ : σ ^ 2 = 1) (ℏ e c : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffAxY : DifferentiableAt ℝ (fun t : ℝ => Ax (p.1, t)) p.2)
    (hDiffAyX : DifferentiableAt ℝ (fun t : ℝ => Ay (t, p.2)) p.1)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΨXY : DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, p.2)) p.1)
    (hDiffΨYX : DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (p.1, t)) p.2)
    (hDiffPixX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, p.2)) p.1)
    (hDiffPixY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t)) p.2)
    (hDiffPiyY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2)
    (hSchwarz : cPartialX2D (cPartialY2D Ψ) p = cPartialY2D (cPartialX2D Ψ) p) :
    kineticMomentumX ℏ e c Ax (kineticMomentumX ℏ e c Ax Ψ) p +
        kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) p =
      sarmaOp (-σ) ℏ e c Ax Ay (sarmaOp σ ℏ e c Ax Ay Ψ) p +
        (σ : ℂ) * ((e * ℏ / c : ℝ) : ℂ) * (magneticField2D Ax Ay p : ℂ) * Ψ p := by
  have hLinX :
      kineticMomentumX ℏ e c Ax (sarmaOp σ ℏ e c Ax Ay Ψ) p =
        kineticMomentumX ℏ e c Ax (kineticMomentumX ℏ e c Ax Ψ) p +
          (σ : ℂ) * Complex.I * kineticMomentumX ℏ e c Ax (kineticMomentumY ℏ e c Ay Ψ) p := by
    rw [kineticMomentumX_def (Ψ := sarmaOp σ ℏ e c Ax Ay Ψ),
      kineticMomentumX_def (Ψ := kineticMomentumX ℏ e c Ax Ψ),
      kineticMomentumX_def (Ψ := kineticMomentumY ℏ e c Ay Ψ)]
    have hc : cPartialX2D (sarmaOp σ ℏ e c Ax Ay Ψ) p =
        cPartialX2D (kineticMomentumX ℏ e c Ax Ψ) p +
          (σ : ℂ) * Complex.I * cPartialX2D (kineticMomentumY ℏ e c Ay Ψ) p := by
      rw [cPartialX2D_def]
      have hfun : (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (t, p.2)) =
          fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2) +
            (σ : ℂ) * Complex.I * kineticMomentumY ℏ e c Ay Ψ (t, p.2) := by
        funext t; rw [sarmaOp_def]
      rw [hfun]
      exact (hDiffPixX.hasDerivAt.add (hDiffPiyX.hasDerivAt.const_mul ((σ : ℂ) * Complex.I))).deriv
    rw [hc, sarmaOp_def]
    ring
  have hLinY :
      kineticMomentumY ℏ e c Ay (sarmaOp σ ℏ e c Ax Ay Ψ) p =
        kineticMomentumY ℏ e c Ay (kineticMomentumX ℏ e c Ax Ψ) p +
          (σ : ℂ) * Complex.I * kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) p := by
    rw [kineticMomentumY_def (Ψ := sarmaOp σ ℏ e c Ax Ay Ψ),
      kineticMomentumY_def (Ψ := kineticMomentumX ℏ e c Ax Ψ),
      kineticMomentumY_def (Ψ := kineticMomentumY ℏ e c Ay Ψ)]
    have hc : cPartialY2D (sarmaOp σ ℏ e c Ax Ay Ψ) p =
        cPartialY2D (kineticMomentumX ℏ e c Ax Ψ) p +
          (σ : ℂ) * Complex.I * cPartialY2D (kineticMomentumY ℏ e c Ay Ψ) p := by
      rw [cPartialY2D_def]
      have hfun : (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (p.1, t)) =
          fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t) +
            (σ : ℂ) * Complex.I * kineticMomentumY ℏ e c Ay Ψ (p.1, t) := by
        funext t; rw [sarmaOp_def]
      rw [hfun]
      exact (hDiffPixY.hasDerivAt.add (hDiffPiyY.hasDerivAt.const_mul ((σ : ℂ) * Complex.I))).deriv
    rw [hc, sarmaOp_def]
    ring
  rw [sarmaOp_def, hLinX, hLinY]
  have hcomm := kineticMomentum_commutator ℏ e c Ax Ay Ψ p hDiffAxY hDiffAyX hDiffΨX hDiffΨY
    hDiffΨXY hDiffΨYX hSchwarz
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  push_cast at hcomm ⊢
  linear_combination
    -((σ : ℂ) * Complex.I) * hcomm +
    kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) p * ((σ : ℂ) ^ 2 * hI2 - hσC) -
    ((σ : ℂ) * ((e : ℂ) * (ℏ : ℂ) / (c : ℂ)) * (magneticField2D Ax Ay p : ℂ) * Ψ p) * hI2

/-! ### General 2D Sarma-Bogomol'nyi Equations (Eqs. 33–39) -/

/-- First general 2D Sarma-Bogomol'nyi equation, Eq. (33) (`\label{S1}`, `sarma4.tex:253–255`):
$\hat{\Pi}^\pm \Psi = 0$. -/
def SarmaBogomolnyiEq1 (σ : ℝ) (ℏ e c : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : Prop :=
  sarmaOp σ ℏ e c Ax Ay Ψ p = 0

@[simp]
theorem sarmaBogomolnyiEq1_iff (σ : ℝ) (ℏ e c : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) :
    SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ p ↔ sarmaOp σ ℏ e c Ax Ay Ψ p = 0 := by
  rfl

/-- Second general 2D Sarma-Bogomol'nyi equation, Eq. (34) (`\label{S2}`, `sarma4.tex:258–260`):
$$\pm \frac{e\hbar}{2mc} H + \frac{ms^2}{n_0}(|\Psi|^2 - n_0) = 0.$$ -/
def SarmaBogomolnyiEq2 (σ : ℝ) (ℏ m e c n₀ s : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : Prop :=
  σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p +
    (m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) = 0

@[simp]
theorem sarmaBogomolnyiEq2_iff (σ : ℝ) (ℏ m e c n₀ s : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) :
    SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ p ↔
      σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p +
        (m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) = 0 := by
  rfl

/-- Reduction of the first Ginzburg-Landau equation (Eq. 29) under Sarma's condition
$\hat{\Pi}^\pm \Psi = 0$ (Eq. 33) (`sarma4.tex:251–260`): whenever $\hat{\Pi}^\pm \Psi = 0$
in a neighborhood of $p$, Eq. (29) reduces to $\left[\pm\frac{e\hbar}{2mc}H +
\frac{ms^2}{n_0}(|\Psi|^2 - n_0)\right]\Psi = 0$, so Eqs. (33) and (34) imply Eq. (29). -/
theorem sarma_implies_glEquation2D {σ : ℝ} (hσ : σ ^ 2 = 1) (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffAxY : DifferentiableAt ℝ (fun t : ℝ => Ax (p.1, t)) p.2)
    (hDiffAyX : DifferentiableAt ℝ (fun t : ℝ => Ay (t, p.2)) p.1)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΨXY : DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, p.2)) p.1)
    (hDiffΨYX : DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (p.1, t)) p.2)
    (hDiffPixX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, p.2)) p.1)
    (hDiffPixY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t)) p.2)
    (hDiffPiyY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2)
    (hSchwarz : cPartialX2D (cPartialY2D Ψ) p = cPartialY2D (cPartialX2D Ψ) p)
    (hSB1_X : ∀ᶠ t in 𝓝 p.1, SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ (t, p.2))
    (hSB1_Y : ∀ᶠ t in 𝓝 p.2, SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ (p.1, t))
    (hSB2 : SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ p) :
    GLFieldEquation2DSarma ℏ m e c n₀ s Ax Ay Ψ p := by
  rw [glFieldEquation2DSarma_iff]
  rw [kineticMomentumSq_eq_sarmaOp hσ ℏ e c Ax Ay Ψ p hDiffAxY hDiffAyX hDiffΨX hDiffΨY
    hDiffΨXY hDiffΨYX hDiffPixX hDiffPiyX hDiffPixY hDiffPiyY hSchwarz]
  have hS0 : sarmaOp (-σ) ℏ e c Ax Ay (sarmaOp σ ℏ e c Ax Ay Ψ) p = 0 := by
    rw [sarmaOp_def, kineticMomentumX_def, kineticMomentumY_def, cPartialX2D_def, cPartialY2D_def]
    have hx : (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (t, p.2)) =ᶠ[𝓝 p.1] fun _ => 0 := by
      filter_upwards [hSB1_X] with t ht
      exact (sarmaBogomolnyiEq1_iff σ ℏ e c Ax Ay Ψ (t, p.2)).mp ht
    have hy : (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (p.1, t)) =ᶠ[𝓝 p.2] fun _ => 0 := by
      filter_upwards [hSB1_Y] with t ht
      exact (sarmaBogomolnyiEq1_iff σ ℏ e c Ax Ay Ψ (p.1, t)).mp ht
    have hp0 : sarmaOp σ ℏ e c Ax Ay Ψ p = 0 :=
      (sarmaBogomolnyiEq1_iff σ ℏ e c Ax Ay Ψ p).mp hSB1_X.self_of_nhds
    rw [hx.deriv_eq, hy.deriv_eq, hp0, deriv_const, deriv_const]
    ring
  rw [hS0, zero_add]
  have hSB2C :
      ((σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p +
        (m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) : ℝ) : ℂ) = 0 := by
    exact_mod_cast (sarmaBogomolnyiEq2_iff σ ℏ m e c n₀ s Ax Ay Ψ p).mp hSB2
  have hfac :
      ((1 / (2 * m) : ℝ) : ℂ) *
          ((σ : ℂ) * ((e * ℏ / c : ℝ) : ℂ) * (magneticField2D Ax Ay p : ℂ) * Ψ p) +
        (((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) : ℝ) : ℂ) * Ψ p =
      ((σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p +
        (m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) : ℝ) : ℂ) * Ψ p := by
    push_cast
    ring
  rw [hfac, hSB2C, zero_mul]

/-- Complex formulation of 2D Ampère's law, Eq. (35) (`\label{complex_Ampere}`,
`sarma4.tex:264–267`): for $\sigma \in \{+1, -1\}$, Ampère's law (Eq. 30) holds if and only if
$$\frac{\partial H}{\partial y} - \sigma i \frac{\partial H}{\partial x}
  = \frac{2\pi e}{mc}\left[\Psi^* \hat{\Pi}^\sigma \Psi
    + \Psi (\hat{\Pi}^{-\sigma}\Psi)^*\right].$$ -/
theorem complexAmpereLaw_iff {σ : ℝ} (hσ : σ ^ 2 = 1) (ℏ m e c : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    AmpereLaw2DSarma ℏ m e c Ax Ay Ψ p ↔
      (partialY2D (magneticField2D Ax Ay) p : ℂ) -
          (σ : ℂ) * Complex.I * (partialX2D (magneticField2D Ax Ay) p : ℂ) =
        ((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
          (starRingEnd ℂ (Ψ p) * sarmaOp σ ℏ e c Ax Ay Ψ p +
            Ψ p * starRingEnd ℂ (sarmaOp (-σ) ℏ e c Ax Ay Ψ p)) := by
  have hσne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have hRHS_split :
      ((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
          (starRingEnd ℂ (Ψ p) * sarmaOp σ ℏ e c Ax Ay Ψ p +
            Ψ p * starRingEnd ℂ (sarmaOp (-σ) ℏ e c Ax Ay Ψ p)) =
      ((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
          (starRingEnd ℂ (Ψ p) * kineticMomentumX ℏ e c Ax Ψ p +
            Ψ p * starRingEnd ℂ (kineticMomentumX ℏ e c Ax Ψ p)) +
      (σ : ℂ) * Complex.I *
        (((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
          (starRingEnd ℂ (Ψ p) * kineticMomentumY ℏ e c Ay Ψ p +
            Ψ p * starRingEnd ℂ (kineticMomentumY ℏ e c Ay Ψ p))) := by
    rw [sarmaOp_def, sarmaOp_def]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, map_neg]
    ring
  rw [ampereLaw2DSarma_iff, hRHS_split]
  set k : ℝ := 2 * Real.pi * e / (m * c)
  set zx : ℂ := starRingEnd ℂ (Ψ p) * kineticMomentumX ℏ e c Ax Ψ p
  set zy : ℂ := starRingEnd ℂ (Ψ p) * kineticMomentumY ℏ e c Ay Ψ p
  have hrealX : (zx + starRingEnd ℂ zx).im = 0 := by
    simp [Complex.add_im, Complex.conj_im]
  have hrealY : (zy + starRingEnd ℂ zy).im = 0 := by
    simp [Complex.add_im, Complex.conj_im]
  have hconjX : Ψ p * starRingEnd ℂ (kineticMomentumX ℏ e c Ax Ψ p) = starRingEnd ℂ zx := by
    simp [zx, map_mul, mul_comm]
  have hconjY : Ψ p * starRingEnd ℂ (kineticMomentumY ℏ e c Ay Ψ p) = starRingEnd ℂ zy := by
    simp [zy, map_mul, mul_comm]
  change ((partialY2D (magneticField2D Ax Ay) p : ℂ) =
        (k : ℂ) * (zx + Ψ p * starRingEnd ℂ (kineticMomentumX ℏ e c Ax Ψ p)) ∧
      (-(partialX2D (magneticField2D Ax Ay) p) : ℂ) =
        (k : ℂ) * (zy + Ψ p * starRingEnd ℂ (kineticMomentumY ℏ e c Ay Ψ p))) ↔
      (partialY2D (magneticField2D Ax Ay) p : ℂ) -
        (σ : ℂ) * Complex.I * (partialX2D (magneticField2D Ax Ay) p : ℂ) =
      (k : ℂ) * (zx + Ψ p * starRingEnd ℂ (kineticMomentumX ℏ e c Ax Ψ p)) +
      (σ : ℂ) * Complex.I *
        ((k : ℂ) * (zy + Ψ p * starRingEnd ℂ (kineticMomentumY ℏ e c Ay Ψ p)))
  rw [hconjX, hconjY]
  constructor
  · rintro ⟨hx, hy⟩
    rw [← hx, ← hy]
    ring
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, hrealX, hrealY] at hre him
    constructor
    · apply Complex.ext
      · simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.add_re, hrealX]
        linarith
      · simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, hrealX]
        ring
    · apply Complex.ext
      · simp only [Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.add_re, hrealY]
        have h1 : σ * (-(partialX2D (magneticField2D Ax Ay) p)) =
            σ * (k * (zy.re + (starRingEnd ℂ zy).re)) := by
          linarith
        have h2 : -(partialX2D (magneticField2D Ax Ay) p) = k * (zy.re + (starRingEnd ℂ zy).re) :=
          mul_left_cancel₀ hσne h1
        linarith
      · simp only [Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, hrealY]
        ring

/-- Explicit PDE form of the first Sarma-Bogomol'nyi equation $\hat{\Pi}^\sigma \Psi = 0$,
Eq. (38) (`\label{explicitS1}`, `sarma4.tex:280–283`): for $\sigma \in \{+1, -1\}$ and
$\hbar \neq 0$,
$$\hat{\Pi}^\sigma \Psi = 0 \iff
  \frac{\partial\Psi}{\partial y} - \sigma i \frac{\partial\Psi}{\partial x}
  = \sigma \frac{e}{\hbar c} (A_x + \sigma i A_y) \Psi.$$ -/
theorem sarmaEq1_explicit_iff {σ : ℝ} (hσ : σ ^ 2 = 1) {ℏ e c : ℝ} (hℏ : ℏ ≠ 0)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ p ↔
      cPartialY2D Ψ p - (σ : ℂ) * Complex.I * cPartialX2D Ψ p =
        (σ : ℂ) * ((e / (ℏ * c) : ℝ) : ℂ) *
          ((Ax p : ℂ) + (σ : ℂ) * Complex.I * (Ay p : ℂ)) * Ψ p := by
  rw [sarmaBogomolnyiEq1_iff, sarmaOp_def, kineticMomentumX_def, kineticMomentumY_def]
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hσne : (σ : ℂ) ≠ 0 := by
    intro h; rw [h] at hσC; norm_num at hσC
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hfac :
      -(Complex.I * (ℏ : ℂ)) * cPartialX2D Ψ p - ((e / c : ℝ) : ℂ) * (Ax p : ℂ) * Ψ p +
        (σ : ℂ) * Complex.I *
          (-(Complex.I * (ℏ : ℂ)) * cPartialY2D Ψ p - ((e / c : ℝ) : ℂ) * (Ay p : ℂ) * Ψ p) =
      ((σ : ℂ) * (ℏ : ℂ)) *
        ((cPartialY2D Ψ p - (σ : ℂ) * Complex.I * cPartialX2D Ψ p) -
          (σ : ℂ) * ((e / (ℏ * c) : ℝ) : ℂ) *
            ((Ax p : ℂ) + (σ : ℂ) * Complex.I * (Ay p : ℂ)) * Ψ p) := by
    push_cast
    field_simp [hℏC]
    linear_combination
      -(cPartialY2D Ψ p * (σ : ℂ) * (ℏ : ℂ) * hI2) +
      (cPartialX2D Ψ p * Complex.I * (ℏ : ℂ) * hσC) +
      (((e : ℂ) / (c : ℂ)) * (Ax p : ℂ) * Ψ p * hσC) +
      (((e : ℂ) / (c : ℂ)) * (Ay p : ℂ) * Ψ p * (σ : ℂ) * Complex.I * hσC)
  rw [hfac, mul_eq_zero, or_iff_right (mul_ne_zero hσne hℏC), sub_eq_zero]

/-- Independent computation of $\partial_y H - \sigma i \partial_x H$ by differentiating the second
SB equation (Eq. 34) and substituting the explicit first SB equation (Eq. 38), yielding Eqs. (37)
and (39) (`\label{independent1}`, `sarma4.tex:273–288`):
$$\frac{\partial H}{\partial y} - \sigma i \frac{\partial H}{\partial x}
  = \frac{2 m^2 s^2 c}{n_0 e \hbar^2} \Psi (\hat{\Pi}^{-\sigma} \Psi)^*.$$ -/
theorem independent_complexGradH_eq {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ℏ m e c n₀ s : ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : n₀ ≠ 0)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hSB1 : SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ p)
    (hSB2_X : ∀ᶠ t in 𝓝 p.1, SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ (t, p.2))
    (hSB2_Y : ∀ᶠ t in 𝓝 p.2, SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ (p.1, t)) :
    (partialY2D (magneticField2D Ax Ay) p : ℂ) -
        (σ : ℂ) * Complex.I * (partialX2D (magneticField2D Ax Ay) p : ℂ) =
      ((2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ ^ 2) : ℝ) : ℂ) *
        Ψ p * starRingEnd ℂ (sarmaOp (-σ) ℏ e c Ax Ay Ψ p) := by
  have hσne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have hcoef : σ * (e * ℏ / (2 * m * c)) ≠ 0 := by
    have h1 : e * ℏ / (2 * m * c) ≠ 0 :=
      div_ne_zero (mul_ne_zero he hℏ) (mul_ne_zero (mul_ne_zero (by norm_num) hm) hc)
    exact mul_ne_zero hσne h1
  -- Solve Eq. (34) for H along x- and y-slices:
  have hH_expr : ∀ q : ℝ × ℝ,
      SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ q →
      magneticField2D Ax Ay q =
        -σ * (2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ)) * (Complex.normSq (Ψ q) - n₀) := by
    intro q hq
    rw [sarmaBogomolnyiEq2_iff] at hq
    have hmul := congrArg (σ * (2 * m * c / (e * ℏ)) * ·) hq
    field_simp [hℏ, hm, he, hc, hn₀] at hmul ⊢
    linear_combination σ * hmul - (e * ℏ * magneticField2D Ax Ay q * n₀) * hσ
  -- Derivative of normSq (Ψ) along x and y slices:
  have hd_normSq_X :
      deriv (fun t : ℝ => Complex.normSq (Ψ (t, p.2))) p.1 =
        (starRingEnd ℂ (Ψ p) * cPartialX2D Ψ p + Ψ p * starRingEnd ℂ (cPartialX2D Ψ p)).re := by
    have hre : HasDerivAt (fun t : ℝ => (Ψ (t, p.2)).re) (cPartialX2D Ψ p).re p.1 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1 hDiffΨX.hasDerivAt
    have him : HasDerivAt (fun t : ℝ => (Ψ (t, p.2)).im) (cPartialX2D Ψ p).im p.1 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1 hDiffΨX.hasDerivAt
    have hfun : (fun t : ℝ => Complex.normSq (Ψ (t, p.2))) =
        fun t : ℝ => (Ψ (t, p.2)).re ^ 2 + (Ψ (t, p.2)).im ^ 2 := by
      funext t; rw [Complex.normSq_apply]; ring
    have hd := ((hre.pow 2).add (him.pow 2)).deriv
    change deriv (fun t : ℝ => (Ψ (t, p.2)).re ^ 2 + (Ψ (t, p.2)).im ^ 2) p.1 = _ at hd
    rw [hfun, hd]
    simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hd_normSq_Y :
      deriv (fun t : ℝ => Complex.normSq (Ψ (p.1, t))) p.2 =
        (starRingEnd ℂ (Ψ p) * cPartialY2D Ψ p + Ψ p * starRingEnd ℂ (cPartialY2D Ψ p)).re := by
    have hre : HasDerivAt (fun t : ℝ => (Ψ (p.1, t)).re) (cPartialY2D Ψ p).re p.2 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2 hDiffΨY.hasDerivAt
    have him : HasDerivAt (fun t : ℝ => (Ψ (p.1, t)).im) (cPartialY2D Ψ p).im p.2 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 hDiffΨY.hasDerivAt
    have hfun : (fun t : ℝ => Complex.normSq (Ψ (p.1, t))) =
        fun t : ℝ => (Ψ (p.1, t)).re ^ 2 + (Ψ (p.1, t)).im ^ 2 := by
      funext t; rw [Complex.normSq_apply]; ring
    have hd := ((hre.pow 2).add (him.pow 2)).deriv
    change deriv (fun t : ℝ => (Ψ (p.1, t)).re ^ 2 + (Ψ (p.1, t)).im ^ 2) p.2 = _ at hd
    rw [hfun, hd]
    simp [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  -- Complex equality of derivative of normSq:
  have hreal_sum_X :
      ((starRingEnd ℂ (Ψ p) * cPartialX2D Ψ p +
        Ψ p * starRingEnd ℂ (cPartialX2D Ψ p)).re : ℂ) =
      starRingEnd ℂ (Ψ p) * cPartialX2D Ψ p + Ψ p * starRingEnd ℂ (cPartialX2D Ψ p) := by
    apply Complex.ext
    · simp
    · simp [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hreal_sum_Y :
      ((starRingEnd ℂ (Ψ p) * cPartialY2D Ψ p +
        Ψ p * starRingEnd ℂ (cPartialY2D Ψ p)).re : ℂ) =
      starRingEnd ℂ (Ψ p) * cPartialY2D Ψ p + Ψ p * starRingEnd ℂ (cPartialY2D Ψ p) := by
    apply Complex.ext
    · simp
    · simp [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  -- Compute ∂_x H and ∂_y H:
  have hdHX :
      partialX2D (magneticField2D Ax Ay) p =
        -σ * (2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ)) *
          (starRingEnd ℂ (Ψ p) * cPartialX2D Ψ p + Ψ p * starRingEnd ℂ (cPartialX2D Ψ p)).re := by
    rw [partialX2D_def]
    have hfun : (fun t : ℝ => magneticField2D Ax Ay (t, p.2)) =ᶠ[𝓝 p.1]
        fun t : ℝ => -σ * (2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ)) *
          (Complex.normSq (Ψ (t, p.2)) - n₀) := by
      filter_upwards [hSB2_X] with t ht
      exact hH_expr (t, p.2) ht
    rw [hfun.deriv_eq]
    have hre : DifferentiableAt ℝ (fun t : ℝ => (Ψ (t, p.2)).re) p.1 :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1 hDiffΨX.hasDerivAt).differentiableAt
    have him : DifferentiableAt ℝ (fun t : ℝ => (Ψ (t, p.2)).im) p.1 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1 hDiffΨX.hasDerivAt).differentiableAt
    have hdn : DifferentiableAt ℝ (fun t : ℝ => Complex.normSq (Ψ (t, p.2))) p.1 := by
      have hf : (fun t : ℝ => Complex.normSq (Ψ (t, p.2))) =
          fun t : ℝ => (Ψ (t, p.2)).re ^ 2 + (Ψ (t, p.2)).im ^ 2 := by
        funext t; rw [Complex.normSq_apply]; ring
      rw [hf]
      exact (hre.pow 2).add (him.pow 2)
    rw [deriv_const_mul _ (hdn.sub_const n₀), deriv_sub_const, hd_normSq_X]
  have hdHY :
      partialY2D (magneticField2D Ax Ay) p =
        -σ * (2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ)) *
          (starRingEnd ℂ (Ψ p) * cPartialY2D Ψ p + Ψ p * starRingEnd ℂ (cPartialY2D Ψ p)).re := by
    rw [partialY2D_def]
    have hfun : (fun t : ℝ => magneticField2D Ax Ay (p.1, t)) =ᶠ[𝓝 p.2]
        fun t : ℝ => -σ * (2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ)) *
          (Complex.normSq (Ψ (p.1, t)) - n₀) := by
      filter_upwards [hSB2_Y] with t ht
      exact hH_expr (p.1, t) ht
    rw [hfun.deriv_eq]
    have hre : DifferentiableAt ℝ (fun t : ℝ => (Ψ (p.1, t)).re) p.2 :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2 hDiffΨY.hasDerivAt).differentiableAt
    have him : DifferentiableAt ℝ (fun t : ℝ => (Ψ (p.1, t)).im) p.2 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 hDiffΨY.hasDerivAt).differentiableAt
    have hdn : DifferentiableAt ℝ (fun t : ℝ => Complex.normSq (Ψ (p.1, t))) p.2 := by
      have hf : (fun t : ℝ => Complex.normSq (Ψ (p.1, t))) =
          fun t : ℝ => (Ψ (p.1, t)).re ^ 2 + (Ψ (p.1, t)).im ^ 2 := by
        funext t; rw [Complex.normSq_apply]; ring
      rw [hf]
      exact (hre.pow 2).add (him.pow 2)
    rw [deriv_const_mul _ (hdn.sub_const n₀), deriv_sub_const, hd_normSq_Y]
  rw [hdHY, hdHX]
  push_cast
  rw [hreal_sum_X, hreal_sum_Y]
  -- Substitute explicit Eq. (38):
  have hS1 := (sarmaEq1_explicit_iff hσ hℏ Ax Ay Ψ p).mp hSB1
  rw [sarmaOp_def, kineticMomentumX_def, kineticMomentumY_def]
  simp only [map_add, map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hn₀C : (n₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn₀
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  calc
    -(σ : ℂ) * (2 * (m : ℂ) ^ 2 * (s : ℂ) ^ 2 * (c : ℂ) / ((n₀ : ℂ) * (e : ℂ) * (ℏ : ℂ))) *
        (starRingEnd ℂ (Ψ p) * cPartialY2D Ψ p + Ψ p * starRingEnd ℂ (cPartialY2D Ψ p)) -
      (σ : ℂ) * Complex.I *
        (-(σ : ℂ) * (2 * (m : ℂ) ^ 2 * (s : ℂ) ^ 2 * (c : ℂ) / ((n₀ : ℂ) * (e : ℂ) * (ℏ : ℂ))) *
          (starRingEnd ℂ (Ψ p) * cPartialX2D Ψ p + Ψ p * starRingEnd ℂ (cPartialX2D Ψ p))) =
      -(((σ : ℂ) * (2 * (m : ℂ) ^ 2 * (s : ℂ) ^ 2 * (c : ℂ) / ((n₀ : ℂ) * (e : ℂ) * (ℏ : ℂ)))) *
        (starRingEnd ℂ (Ψ p) * (cPartialY2D Ψ p - (σ : ℂ) * Complex.I * cPartialX2D Ψ p) +
          Ψ p * (starRingEnd ℂ (cPartialY2D Ψ p) -
            (σ : ℂ) * Complex.I * starRingEnd ℂ (cPartialX2D Ψ p)))) := by
      ring
    _ = -(((σ : ℂ) * (2 * (m : ℂ) ^ 2 * (s : ℂ) ^ 2 * (c : ℂ) / ((n₀ : ℂ) * (e : ℂ) * (ℏ : ℂ)))) *
          (starRingEnd ℂ (Ψ p) *
              ((σ : ℂ) * ((e / (ℏ * c) : ℝ) : ℂ) *
                ((Ax p : ℂ) + (σ : ℂ) * Complex.I * (Ay p : ℂ)) * Ψ p) +
            Ψ p * (starRingEnd ℂ (cPartialY2D Ψ p) -
              (σ : ℂ) * Complex.I * starRingEnd ℂ (cPartialX2D Ψ p)))) := by
      rw [hS1]
    _ = _ := by
      push_cast
      field_simp [hℏC, hmC, heC, hcC, hn₀C]
      linear_combination
        ((s : ℂ) ^ 2 * Ψ p * starRingEnd ℂ (cPartialX2D Ψ p) * Complex.I * (c : ℂ) * (ℏ : ℂ) *
          hσC) -
        ((s : ℂ) ^ 2 * Ψ p * starRingEnd ℂ (cPartialY2D Ψ p) * (σ : ℂ) * (c : ℂ) * (ℏ : ℂ) *
          hI2) -
        ((s : ℂ) ^ 2 * Ψ p * starRingEnd ℂ (Ψ p) * (e : ℂ) * (Ax p : ℂ) * hσC) -
        ((s : ℂ) ^ 2 * Ψ p * starRingEnd ℂ (Ψ p) * (e : ℂ) * (Ay p : ℂ) * (σ : ℂ) * Complex.I *
          hσC)

/-- Consistency of the Sarma-Bogomol'nyi equations (Eqs. 33–34) with Ampère's law (Eq. 30),
`sarma4.tex:289–291`: when $\Psi(p) (\hat{\Pi}^{-\sigma}\Psi(p))^* \neq 0$, Eqs. (33)–(34) are
consistent with Ampère's law if and only if $\kappa = 1/\sqrt{2}$ (the Bogomol'nyi point). -/
theorem sarma_ampere_consistency_iff {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ℏ m e c n₀ s : ℝ}
    (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : 0 < n₀) (hs : s ≠ 0)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hSB1 : SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ p)
    (hSB2_X : ∀ᶠ t in 𝓝 p.1, SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ (t, p.2))
    (hSB2_Y : ∀ᶠ t in 𝓝 p.2, SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ (p.1, t))
    (hne : Ψ p * starRingEnd ℂ (sarmaOp (-σ) ℏ e c Ax Ay Ψ p) ≠ 0) :
    AmpereLaw2DSarma ℏ m e c Ax Ay Ψ p ↔ glParameter ℏ m e c n₀ s = bogomolnyiPoint := by
  rw [complexAmpereLaw_iff hσ ℏ m e c Ax Ay Ψ p,
    independent_complexGradH_eq hσ hℏ hm.ne' he hc hn₀.ne' Ax Ay Ψ p hDiffΨX hDiffΨY hSB1 hSB2_X
      hSB2_Y,
    (sarmaBogomolnyiEq1_iff σ ℏ e c Ax Ay Ψ p).mp hSB1, mul_zero, zero_add]
  have heq :
      ((2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ ^ 2) : ℝ) : ℂ) *
          (Ψ p * starRingEnd ℂ (sarmaOp (-σ) ℏ e c Ax Ay Ψ p)) =
        ((2 * Real.pi * e / (m * c) : ℝ) : ℂ) *
          (Ψ p * starRingEnd ℂ (sarmaOp (-σ) ℏ e c Ax Ay Ψ p)) ↔
      2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ ^ 2) = 2 * Real.pi * e / (m * c) := by
    rw [mul_left_inj' hne, Complex.ofReal_inj]
  have hrw :
      ((2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ ^ 2) : ℝ) : ℂ) *
          Ψ p * starRingEnd ℂ (sarmaOp (-σ) ℏ e c Ax Ay Ψ p) =
      ((2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ ^ 2) : ℝ) : ℂ) *
          (Ψ p * starRingEnd ℂ (sarmaOp (-σ) ℏ e c Ax Ay Ψ p)) := by
    ring
  rw [hrw, heq, glParameter_eq_bogomolnyiPoint_iff hℏ hm he hc hn₀ hs]
  have hd1 : n₀ * e * ℏ ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hn₀.ne' he) (pow_ne_zero 2 hℏ)
  have hd2 : m * c ≠ 0 := mul_ne_zero hm.ne' hc
  rw [div_eq_div_iff hd1 hd2]
  constructor <;> intro h <;> linarith

/-- At the Bogomol'nyi point $\kappa = 1/\sqrt{2}$, any smooth solution of either sign branch
($\sigma = +1$ or $\sigma = -1$) of the general 2D Sarma-Bogomol'nyi equations (Eqs. 33–34)
in a neighborhood of $p$ automatically satisfies both 2D Ginzburg-Landau equations (Eqs. 29–30),
without assuming cylindrical symmetry or flux quantization (`sarma4.tex:289–291, 333`). -/
theorem sarma_solves_gl_at_bogomolnyiPoint {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ℏ m e c n₀ s : ℝ}
    (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : 0 < n₀) (hs : s ≠ 0)
    (hκ : glParameter ℏ m e c n₀ s = bogomolnyiPoint)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffAxY : DifferentiableAt ℝ (fun t : ℝ => Ax (p.1, t)) p.2)
    (hDiffAyX : DifferentiableAt ℝ (fun t : ℝ => Ay (t, p.2)) p.1)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΨXY : DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, p.2)) p.1)
    (hDiffΨYX : DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (p.1, t)) p.2)
    (hDiffPixX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, p.2)) p.1)
    (hDiffPixY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t)) p.2)
    (hDiffPiyY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2)
    (hSchwarz : cPartialX2D (cPartialY2D Ψ) p = cPartialY2D (cPartialX2D Ψ) p)
    (hSB1_X : ∀ᶠ t in 𝓝 p.1, SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ (t, p.2))
    (hSB1_Y : ∀ᶠ t in 𝓝 p.2, SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ (p.1, t))
    (hSB2_X : ∀ᶠ t in 𝓝 p.1, SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ (t, p.2))
    (hSB2_Y : ∀ᶠ t in 𝓝 p.2, SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ (p.1, t)) :
    GLFieldEquation2DSarma ℏ m e c n₀ s Ax Ay Ψ p ∧ AmpereLaw2DSarma ℏ m e c Ax Ay Ψ p := by
  have hSB1 : SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ p := hSB1_X.self_of_nhds
  have hSB2 : SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ p := hSB2_X.self_of_nhds
  refine ⟨sarma_implies_glEquation2D hσ ℏ m e c n₀ s Ax Ay Ψ p hDiffAxY hDiffAyX hDiffΨX hDiffΨY
      hDiffΨXY hDiffΨYX hDiffPixX hDiffPiyX hDiffPixY hDiffPiyY hSchwarz hSB1_X hSB1_Y hSB2, ?_⟩
  rw [complexAmpereLaw_iff hσ ℏ m e c Ax Ay Ψ p,
    independent_complexGradH_eq hσ hℏ hm.ne' he hc hn₀.ne' Ax Ay Ψ p hDiffΨX hDiffΨY hSB1 hSB2_X
      hSB2_Y,
    (sarmaBogomolnyiEq1_iff σ ℏ e c Ax Ay Ψ p).mp hSB1, mul_zero, zero_add]
  have hparam := (glParameter_eq_bogomolnyiPoint_iff hℏ hm he hc hn₀ hs).mp hκ
  have hcoeff : 2 * m ^ 2 * s ^ 2 * c / (n₀ * e * ℏ ^ 2) = 2 * Real.pi * e / (m * c) := by
    have hd1 : n₀ * e * ℏ ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hn₀.ne' he) (pow_ne_zero 2 hℏ)
    have hd2 : m * c ≠ 0 := mul_ne_zero hm.ne' hc
    rw [div_eq_div_iff hd1 hd2]
    linarith
  rw [hcoeff]
  ring

/-- 3D corollary of `sarma_solves_gl_at_bogomolnyiPoint`: at $\kappa = 1/\sqrt{2}$, the
$z$-independent 3D lift of any smooth planar solution of either sign branch of Eqs. (33)–(34)
solves both 3D Ginzburg-Landau equations (Eqs. 2–3, `sarma4.tex:232–240, 289–291`). -/
theorem sarma_solves_gl3D_at_bogomolnyiPoint {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ℏ m e c n₀ s : ℝ}
    (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : 0 < n₀) (hs : s ≠ 0)
    (hκ : glParameter ℏ m e c n₀ s = bogomolnyiPoint)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (r : Fin 3 → ℝ)
    (hDiffAxY : DifferentiableAt ℝ (fun t : ℝ => Ax (r 0, t)) (r 1))
    (hDiffAyX : DifferentiableAt ℝ (fun t : ℝ => Ay (t, r 1)) (r 0))
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, r 1)) (r 0))
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (r 0, t)) (r 1))
    (hDiffΨXY : DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, r 1)) (r 0))
    (hDiffΨYX : DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (r 0, t)) (r 1))
    (hDiffPixX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, r 1)) (r 0))
    (hDiffPiyX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, r 1)) (r 0))
    (hDiffPixY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (r 0, t)) (r 1))
    (hDiffPiyY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (r 0, t)) (r 1))
    (hSchwarz : cPartialX2D (cPartialY2D Ψ) (r 0, r 1) = cPartialY2D (cPartialX2D Ψ) (r 0, r 1))
    (hSB1_X : ∀ᶠ t in 𝓝 (r 0), SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ (t, r 1))
    (hSB1_Y : ∀ᶠ t in 𝓝 (r 1), SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ (r 0, t))
    (hSB2_X : ∀ᶠ t in 𝓝 (r 0), SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ (t, r 1))
    (hSB2_Y : ∀ᶠ t in 𝓝 (r 1), SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ (r 0, t)) :
    GLFieldEquation3D ℏ m e c n₀ s (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r ∧
      AmpereLaw3D ℏ m e c (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r := by
  have h2D := sarma_solves_gl_at_bogomolnyiPoint hσ hℏ hm he hc hn₀ hs hκ Ax Ay Ψ (r 0, r 1)
    hDiffAxY hDiffAyX hDiffΨX hDiffΨY hDiffΨXY hDiffΨYX hDiffPixX hDiffPiyX hDiffPixY hDiffPiyY
    hSchwarz hSB1_X hSB1_Y hSB2_X hSB2_Y
  exact ⟨(glFieldEquation3D_iff_2DSarma hℏ m e c n₀ s Ax Ay Ψ r).mpr h2D.1,
    (ampereLaw3D_iff_2DSarma ℏ m e c Ax Ay Ψ r).mpr h2D.2⟩

/-! ### Non-Vacuity Witnesses at the Bogomol'nyi Point -/

/-- Joint non-vacuity witness on the intended physical domain: with $\hbar = m = e = c = n_0 = 1$
and $s = \sqrt{\pi}$, the Ginzburg-Landau parameter satisfies $\kappa = 1/\sqrt{2}$ (the
Bogomol'nyi point), and the uniform superconducting condensate $\Psi(x, y) = 1$,
$\mathbf{A}(x, y) = (0, 0)$ (zero magnetic flux, $l = 0$) satisfies both sign branches of the
general 2D Sarma-Bogomol'nyi equations (Eqs. 33–34) and both 2D Ginzburg-Landau field equations
(Eqs. 29–30). -/
theorem nonvacuity_bogomolnyi_sarma_uniform_state (σ : ℝ) (hσ : σ ^ 2 = 1) (p : ℝ × ℝ) :
    glParameter 1 1 1 1 1 (Real.sqrt Real.pi) = bogomolnyiPoint ∧
      SarmaBogomolnyiEq1 σ 1 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 1) p ∧
      SarmaBogomolnyiEq2 σ 1 1 1 1 1 (Real.sqrt Real.pi) (fun _ => 0) (fun _ => 0) (fun _ => 1) p ∧
      GLFieldEquation2DSarma 1 1 1 1 1 (Real.sqrt Real.pi)
        (fun _ => 0) (fun _ => 0) (fun _ => 1) p ∧
      AmpereLaw2DSarma 1 1 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 1) p := by
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hκ : glParameter 1 1 1 1 1 (Real.sqrt Real.pi) = bogomolnyiPoint := by
    rw [glParameter_eq_bogomolnyiPoint_iff one_ne_zero zero_lt_one one_ne_zero one_ne_zero
      zero_lt_one hs_pos.ne', Real.sq_sqrt Real.pi_pos.le]
    ring
  have hSB1 : ∀ q : ℝ × ℝ, SarmaBogomolnyiEq1 σ 1 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 1) q := by
    intro q
    rw [sarmaBogomolnyiEq1_iff, sarmaOp_def, kineticMomentumX_def, kineticMomentumY_def,
      cPartialX2D_def, cPartialY2D_def, deriv_const, deriv_const]
    simp
  have hSB2 : ∀ q : ℝ × ℝ,
      SarmaBogomolnyiEq2 σ 1 1 1 1 1 (Real.sqrt Real.pi)
        (fun _ => 0) (fun _ => 0) (fun _ => 1) q := by
    intro q
    rw [sarmaBogomolnyiEq2_iff, magneticField2D_def, partialX2D_def, partialY2D_def,
      deriv_const, deriv_const]
    simp
  have hGL := sarma_solves_gl_at_bogomolnyiPoint hσ one_ne_zero zero_lt_one one_ne_zero
    one_ne_zero zero_lt_one hs_pos.ne' hκ (fun _ => 0) (fun _ => 0) (fun _ => 1) p
    (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _)
    (by simp [cPartialY2D_def]) (by simp [cPartialX2D_def])
    (by simp [kineticMomentumX_def, cPartialX2D_def])
    (by simp [kineticMomentumY_def, cPartialY2D_def])
    (by simp [kineticMomentumX_def, cPartialX2D_def])
    (by simp [kineticMomentumY_def, cPartialY2D_def])
    (by simp [cPartialX2D_def, cPartialY2D_def])
    (Filter.Eventually.of_forall (fun t => hSB1 (t, p.2)))
    (Filter.Eventually.of_forall (fun t => hSB1 (p.1, t)))
    (Filter.Eventually.of_forall (fun t => hSB2 (t, p.2)))
    (Filter.Eventually.of_forall (fun t => hSB2 (p.1, t)))
  exact ⟨hκ, hSB1 p, hSB2 p, hGL.1, hGL.2⟩

/-- Non-degenerate spatially varying joint witness for `sarma_ampere_consistency_iff`: at
$\hbar = m = e = c = n_0 = 1$, $s = \sqrt{\pi}$ ($\kappa = 1/\sqrt{2}$), with
$\Psi(x,y) = e^{-x}$, $A_x(x,y) = 0$, and $A_y(x,y) = \sigma(1 + \pi(e^{-2x} - 1) + 2\pi x)$
for either sign $\sigma^2 = 1$, the second SB equation (Eq. 34) holds globally on $\mathbb{R}^2$,
the first SB equation (Eq. 33) and Ampère's law (Eq. 30) hold at $p = (0,0)$, and the
non-degeneracy condition $\Psi(0,0)(\hat{\Pi}^{-\sigma}\Psi(0,0))^* \neq 0$ holds strictly. -/
theorem nonvacuity_bogomolnyi_sarma_nondegenerate (σ : ℝ) (hσ : σ ^ 2 = 1) :
    let Ψ : ℝ × ℝ → ℂ := fun q => (Real.exp (-q.1) : ℂ)
    let Ax : ℝ × ℝ → ℝ := fun _ => 0
    let Ay : ℝ × ℝ → ℝ := fun q => σ * (1 + Real.pi * (Real.exp (-2 * q.1) - 1) + 2 * Real.pi * q.1)
    glParameter 1 1 1 1 1 (Real.sqrt Real.pi) = bogomolnyiPoint ∧
      SarmaBogomolnyiEq1 σ 1 1 1 Ax Ay Ψ (0, 0) ∧
      (∀ q : ℝ × ℝ, SarmaBogomolnyiEq2 σ 1 1 1 1 1 (Real.sqrt Real.pi) Ax Ay Ψ q) ∧
      Ψ (0, 0) * starRingEnd ℂ (sarmaOp (-σ) 1 1 1 Ax Ay Ψ (0, 0)) ≠ 0 ∧
      AmpereLaw2DSarma 1 1 1 1 Ax Ay Ψ (0, 0) := by
  intro Ψ Ax Ay
  have hs_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hκ : glParameter 1 1 1 1 1 (Real.sqrt Real.pi) = bogomolnyiPoint := by
    rw [glParameter_eq_bogomolnyiPoint_iff one_ne_zero zero_lt_one one_ne_zero one_ne_zero
      zero_lt_one hs_pos.ne', Real.sq_sqrt Real.pi_pos.le]
    ring
  have hdΨX_at : ∀ q : ℝ × ℝ,
      HasDerivAt (fun t : ℝ => Ψ (t, q.2)) (-(Real.exp (-q.1) : ℂ)) q.1 := by
    intro q
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) q.1 := (hasDerivAt_id q.1).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-q.1) * (-1)) q.1 := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => (Real.exp (-t) : ℂ))
        ((Real.exp (-q.1) * (-1) : ℝ) : ℂ) q.1 :=
      h2.ofReal_comp
    refine h3.congr_deriv ?_
    push_cast; ring
  have hDiffΨY0 : DifferentiableAt ℝ (fun t : ℝ => Ψ ((0, 0).1, t)) (0, 0).2 := by
    simpa only [Ψ] using (differentiableAt_const (c := (Real.exp (-(0 : ℝ)) : ℂ)))
  have hPx0 : kineticMomentumX 1 1 1 Ax Ψ (0, 0) = Complex.I := by
    rw [kineticMomentumX_def, cPartialX2D_def, (hdΨX_at (0, 0)).deriv]
    simp [Ax]
  have hPy0 : kineticMomentumY 1 1 1 Ay Ψ (0, 0) = -(σ : ℂ) := by
    rw [kineticMomentumY_def, cPartialY2D_def]
    simp only [Ψ, deriv_const]
    simp [Ay]
  have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
  have hSB1 : SarmaBogomolnyiEq1 σ 1 1 1 Ax Ay Ψ (0, 0) := by
    rw [sarmaBogomolnyiEq1_iff, sarmaOp_def, hPx0, hPy0]
    linear_combination -Complex.I * hσC
  have hne : Ψ (0, 0) * starRingEnd ℂ (sarmaOp (-σ) 1 1 1 Ax Ay Ψ (0, 0)) ≠ 0 := by
    have hSneg : sarmaOp (-σ) 1 1 1 Ax Ay Ψ (0, 0) = 2 * Complex.I := by
      rw [sarmaOp_def, hPx0, hPy0]
      push_cast
      linear_combination Complex.I * hσC
    rw [hSneg]
    simp only [Ψ, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul, map_mul, map_ofNat,
      Complex.conj_I]
    intro h0
    have him := congrArg Complex.im h0
    norm_num at him
  have hSB2 : ∀ q : ℝ × ℝ, SarmaBogomolnyiEq2 σ 1 1 1 1 1 (Real.sqrt Real.pi) Ax Ay Ψ q := by
    intro q
    have hdAy : HasDerivAt (fun t : ℝ => Ay (t, q.2))
        (σ * (-2 * Real.pi * Real.exp (-2 * q.1) + 2 * Real.pi)) q.1 := by
      have h1 : HasDerivAt (fun t : ℝ => -2 * t) (-2) q.1 := by
        simpa using (hasDerivAt_id q.1).const_mul (-2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-2 * t) - 1)
          (Real.exp (-2 * q.1) * (-2)) q.1 := h1.exp.sub_const 1
      have h3 : HasDerivAt (fun t : ℝ => 1 + Real.pi * (Real.exp (-2 * t) - 1))
          (Real.pi * (Real.exp (-2 * q.1) * (-2))) q.1 := (h2.const_mul Real.pi).const_add 1
      have h4 : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) q.1 := by
        simpa using (hasDerivAt_id q.1).const_mul (2 * Real.pi)
      have h5 := (h3.add h4).const_mul σ
      refine h5.congr_deriv ?_
      ring
    have hH : magneticField2D Ax Ay q = σ * (-2 * Real.pi * Real.exp (-2 * q.1) + 2 * Real.pi) := by
      rw [magneticField2D_def, partialX2D_def, partialY2D_def, hdAy.deriv, deriv_const, sub_zero]
    have hnorm : Complex.normSq (Ψ q) = Real.exp (-2 * q.1) := by
      simp only [Ψ, Complex.normSq_ofReal]
      rw [← Real.exp_add]
      ring_nf
    rw [sarmaBogomolnyiEq2_iff, hH, hnorm, Real.sq_sqrt Real.pi_pos.le]
    linear_combination (-Real.pi * Real.exp (-2 * q.1) + Real.pi) * hσ
  have hAmp : AmpereLaw2DSarma 1 1 1 1 Ax Ay Ψ (0, 0) :=
    (sarma_ampere_consistency_iff hσ one_ne_zero zero_lt_one one_ne_zero one_ne_zero zero_lt_one
      hs_pos.ne' Ax Ay Ψ (0, 0) (hdΨX_at (0, 0)).differentiableAt hDiffΨY0 hSB1
      (Filter.Eventually.of_forall (fun t => hSB2 (t, 0)))
      (Filter.Eventually.of_forall (fun t => hSB2 (0, t))) hne).mpr hκ
  exact ⟨hκ, hSB1, hSB2, hne, hAmp⟩

end Papers.arxiv_2410_05179
