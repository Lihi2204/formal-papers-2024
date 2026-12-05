module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brittany A. Erickson, "Approximating
   Analytic Spectra of Hyperbolic Systems with Summation-by-Parts Finite Difference Operators",
   arXiv:2412.05399, https://arxiv.org/abs/2412.05399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2412_05399.DiscreteSBPEstimates
public import Papers.arxiv_2412_05399.GoverningEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Manufactured Solutions, Table 1 Verification Regimes, and Grid Error Bounds

Formalization of the manufactured analytic solution `\eqref{eqn: manuf}`, Table 1 parameter
cases `1a`–`4b` (`\label{table1}`), the Gaussian initial condition `f_2`, and well-posedness of
the discrete $\mathbf{H}$-norm relative error from Section 6 (`\label{sec:verification}`) of
Brittany A. Erickson, *Approximating Analytic Spectra of Hyperbolic Systems with Summation-by-Parts
Finite Difference Operators* (`arXiv:2412.05399v3`, 2025-08-12), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.05399».manufSol`, `Papers.«arxiv-2412.05399».manufSource`,
  `Papers.«arxiv-2412.05399».manufBCLeft`, `Papers.«arxiv-2412.05399».manufBCRight`.
- `Papers.«arxiv-2412.05399».isCharHyperbolicSol_manufSol`,
  `Papers.«arxiv-2412.05399».charBCHolds_manufSol`,
  `Papers.«arxiv-2412.05399».charICHolds_manufSol`.
- `Papers.«arxiv-2412.05399».Table1Case`, `Papers.«arxiv-2412.05399».table1A`,
  `Papers.«arxiv-2412.05399».table1B`, `Papers.«arxiv-2412.05399».table1C`,
  `Papers.«arxiv-2412.05399».table1D`, `Papers.«arxiv-2412.05399».table1CBar`,
  `Papers.«arxiv-2412.05399».table1FinalTime`, `Papers.«arxiv-2412.05399».table1ReflCoeff`,
  `Papers.«arxiv-2412.05399».table1Length`, `Papers.«arxiv-2412.05399».table1CBar_pos`,
  `Papers.«arxiv-2412.05399».table1_isCharHyperbolicSol_manufSol`,
  `Papers.«arxiv-2412.05399».table1_charBCHolds_manufSol`.
- `Papers.«arxiv-2412.05399».gaussianPulse`, `Papers.«arxiv-2412.05399».table1GaussianIC`,
  `Papers.«arxiv-2412.05399».gaussianPulse_pos`, `Papers.«arxiv-2412.05399».gaussianPulse_le_one`,
  `Papers.«arxiv-2412.05399».manufGridSol`, `Papers.«arxiv-2412.05399».manufGridSol_ne_zero`,
  `Papers.«arxiv-2412.05399».twoCompHNorm_manufGridSol_pos`,
  `Papers.«arxiv-2412.05399».discreteError_manufGridSol_eq_mul_discreteRelativeError`.

## Source correspondence

- `main.tex`, Section 6 (`\label{sec:verification}`):
  - Manufactured solution (`\eqref{eqn: manuf}`): `manufSol`, `manufSource`, `manufBCLeft`,
    `manufBCRight`, `isCharHyperbolicSol_manufSol`, `charBCHolds_manufSol`,
    `charICHolds_manufSol`.
  - Table 1 (`\label{table1}`): `Table1Case`, `table1A`–`table1D`, `table1CBar`,
    `table1FinalTime`, `table1ReflCoeff`, `table1Length`, `table1CBar_pos`,
    `table1_isCharHyperbolicSol_manufSol`, `table1_charBCHolds_manufSol`.
  - Gaussian IC and discrete error norms: `gaussianPulse`, `table1GaussianIC`, `gaussianPulse_pos`,
    `gaussianPulse_le_one`, `manufGridSol`, `manufGridSol_ne_zero`,
    `twoCompHNorm_manufGridSol_pos`, `discreteError_manufGridSol_eq_mul_discreteRelativeError`.
-/

public section

namespace Papers.arxiv_2412_05399

open Set
open scoped Matrix

/-! ### 1. Manufactured Solution and Verification of PDE, Boundary, and Initial Conditions -/

section ManufacturedSolution

/-- Manufactured analytic solution $W^*(x, t) = [\sin(\pi x - t),\, \cos(2\pi x + t)]^T$ from
`\eqref{eqn: manuf}`. -/
noncomputable def manufSol (x t : ℝ) : Fin 2 → ℝ :=
  ![Real.sin (Real.pi * x - t), Real.cos (2 * Real.pi * x + t)]

theorem manufSol_def :
    manufSol = fun x t ↦ ![Real.sin (Real.pi * x - t), Real.cos (2 * Real.pi * x + t)] := by
  rfl

theorem manufSol_apply (x t : ℝ) :
    manufSol x t = ![Real.sin (Real.pi * x - t), Real.cos (2 * Real.pi * x + t)] := by rfl

/-- First component $w^*_1(x, t) = \sin(\pi x - t)$ of the manufactured solution. -/
@[simp, grind =]
theorem manufSol_apply_zero (x t : ℝ) : manufSol x t 0 = Real.sin (Real.pi * x - t) := by rfl

/-- Second component $w^*_2(x, t) = \cos(2\pi x + t)$ of the manufactured solution. -/
@[simp, grind =]
theorem manufSol_apply_one (x t : ℝ) : manufSol x t 1 = Real.cos (2 * Real.pi * x + t) := by rfl

/-- Manufactured source vector $\tilde{F}(x, t) = [\tilde{F}_1(x, t),\, \tilde{F}_2(x, t)]^T$
associated with `manufSol` for arbitrary wave speed $\bar{c}$ and coupling matrix
$\tilde{B} = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$. -/
noncomputable def manufSource (a b c d cBar : ℝ → ℝ) (x t : ℝ) : Fin 2 → ℝ :=
  ![-(1 + cBar x * Real.pi) * Real.cos (Real.pi * x - t) -
      a x * Real.sin (Real.pi * x - t) - b x * Real.cos (2 * Real.pi * x + t),
    -(1 + 2 * cBar x * Real.pi) * Real.sin (2 * Real.pi * x + t) -
      c x * Real.sin (Real.pi * x - t) - d x * Real.cos (2 * Real.pi * x + t)]

theorem manufSource_def (a b c d cBar : ℝ → ℝ) :
    manufSource a b c d cBar = fun x t ↦
      ![-(1 + cBar x * Real.pi) * Real.cos (Real.pi * x - t) -
          a x * Real.sin (Real.pi * x - t) - b x * Real.cos (2 * Real.pi * x + t),
        -(1 + 2 * cBar x * Real.pi) * Real.sin (2 * Real.pi * x + t) -
          c x * Real.sin (Real.pi * x - t) - d x * Real.cos (2 * Real.pi * x + t)] := by
  rfl

theorem manufSource_apply (a b c d cBar : ℝ → ℝ) (x t : ℝ) :
    manufSource a b c d cBar x t =
      ![-(1 + cBar x * Real.pi) * Real.cos (Real.pi * x - t) -
          a x * Real.sin (Real.pi * x - t) - b x * Real.cos (2 * Real.pi * x + t),
        -(1 + 2 * cBar x * Real.pi) * Real.sin (2 * Real.pi * x + t) -
          c x * Real.sin (Real.pi * x - t) - d x * Real.cos (2 * Real.pi * x + t)] := by
  rfl

/-- First component $\tilde{F}_1(x, t)$ of `manufSource`. -/
@[simp, grind =]
theorem manufSource_apply_zero (a b c d cBar : ℝ → ℝ) (x t : ℝ) :
    manufSource a b c d cBar x t 0 =
      -((1 + cBar x * Real.pi) * Real.cos (Real.pi * x - t)) -
        a x * Real.sin (Real.pi * x - t) - b x * Real.cos (2 * Real.pi * x + t) := by
  rw [manufSource_apply]; dsimp; rw [neg_mul]

/-- Second component $\tilde{F}_2(x, t)$ of `manufSource`. -/
@[simp, grind =]
theorem manufSource_apply_one (a b c d cBar : ℝ → ℝ) (x t : ℝ) :
    manufSource a b c d cBar x t 1 =
      -((1 + 2 * cBar x * Real.pi) * Real.sin (2 * Real.pi * x + t)) -
        c x * Real.sin (Real.pi * x - t) - d x * Real.cos (2 * Real.pi * x + t) := by
  rw [manufSource_apply]; dsimp; rw [neg_mul]

/-- Left characteristic boundary datum $h_0(t) = \cos(t) + R_0 \sin(t)$ matching `manufSol` at
$x = 0$. -/
noncomputable def manufBCLeft (R₀ : ℝ) (t : ℝ) : ℝ := Real.cos t + R₀ * Real.sin t

theorem manufBCLeft_def (R₀ : ℝ) : manufBCLeft R₀ = fun t ↦ Real.cos t + R₀ * Real.sin t := by
  rfl

@[simp, grind =]
theorem manufBCLeft_apply (R₀ t : ℝ) :
    manufBCLeft R₀ t = Real.cos t + R₀ * Real.sin t := by rfl

/-- Right characteristic boundary datum $h_L(t) = \sin(\pi L - t) - R_L \cos(2\pi L + t)$
matching `manufSol` at $x = L$. -/
noncomputable def manufBCRight (R_L L : ℝ) (t : ℝ) : ℝ :=
  Real.sin (Real.pi * L - t) - R_L * Real.cos (2 * Real.pi * L + t)

theorem manufBCRight_def (R_L L : ℝ) :
    manufBCRight R_L L = fun t ↦
      Real.sin (Real.pi * L - t) - R_L * Real.cos (2 * Real.pi * L + t) := by rfl

@[simp, grind =]
theorem manufBCRight_apply (R_L L t : ℝ) :
    manufBCRight R_L L t =
      Real.sin (Real.pi * L - t) - R_L * Real.cos (2 * Real.pi * L + t) := by rfl

/-- Temporal derivative of `manufSol` at `(x, t)`. -/
theorem hasDerivAt_manufSol_time (x t : ℝ) :
    HasDerivAt (fun τ ↦ manufSol x τ)
      ![-Real.cos (Real.pi * x - t), -Real.sin (2 * Real.pi * x + t)] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> dsimp
  · simpa using ((hasDerivAt_id' t).const_sub (Real.pi * x)).sin
  · simpa using ((hasDerivAt_id' t).const_add (2 * Real.pi * x)).cos

/-- Spatial derivative of `manufSol` at `(x, t)`. -/
theorem hasDerivAt_manufSol_space (x t : ℝ) :
    HasDerivAt (fun ξ ↦ manufSol ξ t)
      ![Real.pi * Real.cos (Real.pi * x - t),
        -(2 * Real.pi) * Real.sin (2 * Real.pi * x + t)] x := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> dsimp
  · simpa [mul_comm] using
      (((hasDerivAt_id' x).const_mul Real.pi).sub_const t).sin
  · simpa [mul_assoc, mul_comm, mul_left_comm, neg_mul] using
      (((hasDerivAt_id' x).const_mul (2 * Real.pi)).add_const t).cos

/-- The manufactured function `manufSol` is a classical solution to the characteristic hyperbolic
system $W_t + \Lambda(x) W_x = \tilde{B}(x) W + \tilde{F}(x, t)$ on $[0, L] \times [0, \infty)$
for arbitrary wave speed $\bar{c}$, arbitrary coupling entries $a, b, c, d$, and any domain
length $L$. -/
theorem isCharHyperbolicSol_manufSol (a b c d cBar : ℝ → ℝ) (L : ℝ) :
    IsCharHyperbolicSol cBar (fun x ↦ Matrix.of ![![a x, b x], ![c x, d x]])
      (manufSource a b c d cBar) L manufSol := by
  rw [isCharHyperbolicSol_iff]
  intro x _ t _
  refine ⟨![-Real.cos (Real.pi * x - t), -Real.sin (2 * Real.pi * x + t)],
    ![Real.pi * Real.cos (Real.pi * x - t), -(2 * Real.pi) * Real.sin (2 * Real.pi * x + t)],
    hasDerivAt_manufSol_time x t, hasDerivAt_manufSol_space x t, ?_⟩
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, manufSource_apply]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, manufSource_apply]; ring

/-- The manufactured function `manufSol` satisfies the characteristic boundary conditions
`\eqref{eqn: char_bc}` with `manufBCLeft R₀` and `manufBCRight R_L L` for arbitrary reflection
coefficients `R₀, R_L` and domain length `L`. -/
theorem charBCHolds_manufSol (R₀ R_L L : ℝ) :
    CharBCHolds R₀ R_L (manufBCLeft R₀) (manufBCRight R_L L) L manufSol := by
  rw [charBCHolds_iff]
  intro t _
  constructor <;> simp

/-- The manufactured function `manufSol` satisfies the characteristic initial condition
`\eqref{eqn: char_ic}` for initial datum `fun x ↦ manufSol x 0`. -/
theorem charICHolds_manufSol (L : ℝ) :
    CharICHolds (fun x ↦ manufSol x 0) L manufSol := by
  rw [charICHolds_iff]
  intro _ _
  rfl

end ManufacturedSolution

/-! ### 2. Table 1 Parameter Cases 1a–4b -/

section Table1Cases

/-- The eight parameter regimes `1a`–`4b` from Table 1 (`\label{table1}`) of Section 5. -/
inductive Table1Case
  /-- Constant-coefficient dissipative regime (`a = -0.7`, `d = -1.3`). -/
  | case1a
  /-- Constant-coefficient growth regime (`a = 0.7`, `d = 1.3`). -/
  | case1b
  /-- Constant-coefficient coupled regime (`a = 1`, `b = -3`, `c = 3`, `d = -5`). -/
  | case2a
  /-- Constant-coefficient coupled regime (`a = 2`, `b = 3`, `c = 2`, `d = 4`). -/
  | case2b
  /-- Variable-coefficient uncoupled regime (`a = -0.7 - x`, `d = -1.3 + 0.1x`). -/
  | case3a
  /-- Variable-coefficient uncoupled regime (`a = 0.7 + x`, `d = 1.3 + 0.1x`). -/
  | case3b
  /-- Variable-coefficient coupled regime (`a = x`, `b = -3x`, `c = 3x`, `d = -5x`). -/
  | case4a
  /-- Variable-coefficient coupled regime (`a = 2 + x`, `b = 3x`, `c = 2x`, `d = -1 + 4x`). -/
  | case4b
  deriving DecidableEq, Repr

/-- Coupling entry $a(x)$ from Table 1 (`\label{table1}`). -/
noncomputable def table1A (k : Table1Case) (x : ℝ) : ℝ :=
  match k with
  | .case1a => -7 / 10
  | .case1b => 7 / 10
  | .case2a => 1
  | .case2b => 2
  | .case3a => -7 / 10 - x
  | .case3b => 7 / 10 + x
  | .case4a => x
  | .case4b => 2 + x

theorem table1A_def (k : Table1Case) :
    table1A k = fun x ↦
      match k with
      | .case1a => -7 / 10
      | .case1b => 7 / 10
      | .case2a => 1
      | .case2b => 2
      | .case3a => -7 / 10 - x
      | .case3b => 7 / 10 + x
      | .case4a => x
      | .case4b => 2 + x := by
  funext x; cases k <;> rfl

@[simp, grind =] theorem table1A_case1a (x : ℝ) : table1A .case1a x = -(7 / 10) := by
  simp [table1A]; ring
@[simp, grind =] theorem table1A_case1b (x : ℝ) : table1A .case1b x = 7 / 10 := by rfl
@[simp, grind =] theorem table1A_case2a (x : ℝ) : table1A .case2a x = 1 := by rfl
@[simp, grind =] theorem table1A_case2b (x : ℝ) : table1A .case2b x = 2 := by rfl
@[simp, grind =] theorem table1A_case3a (x : ℝ) : table1A .case3a x = -(7 / 10) - x := by
  simp [table1A]; ring
@[simp, grind =] theorem table1A_case3b (x : ℝ) : table1A .case3b x = 7 / 10 + x := by rfl
@[simp, grind =] theorem table1A_case4a (x : ℝ) : table1A .case4a x = x := by rfl
@[simp, grind =] theorem table1A_case4b (x : ℝ) : table1A .case4b x = 2 + x := by rfl

/-- Coupling entry $b(x)$ from Table 1 (`\label{table1}`). -/
def table1B (k : Table1Case) (x : ℝ) : ℝ :=
  match k with
  | .case1a => 0
  | .case1b => 0
  | .case2a => -3
  | .case2b => 3
  | .case3a => 0
  | .case3b => 0
  | .case4a => -3 * x
  | .case4b => 3 * x

theorem table1B_def (k : Table1Case) :
    table1B k = fun x ↦
      match k with
      | .case1a => 0
      | .case1b => 0
      | .case2a => -3
      | .case2b => 3
      | .case3a => 0
      | .case3b => 0
      | .case4a => -3 * x
      | .case4b => 3 * x := by
  funext x; cases k <;> rfl

@[simp, grind =] theorem table1B_case1a (x : ℝ) : table1B .case1a x = 0 := by rfl
@[simp, grind =] theorem table1B_case1b (x : ℝ) : table1B .case1b x = 0 := by rfl
@[simp, grind =] theorem table1B_case2a (x : ℝ) : table1B .case2a x = -3 := by rfl
@[simp, grind =] theorem table1B_case2b (x : ℝ) : table1B .case2b x = 3 := by rfl
@[simp, grind =] theorem table1B_case3a (x : ℝ) : table1B .case3a x = 0 := by rfl
@[simp, grind =] theorem table1B_case3b (x : ℝ) : table1B .case3b x = 0 := by rfl
@[simp, grind =] theorem table1B_case4a (x : ℝ) : table1B .case4a x = -(3 * x) := by
  simp [table1B]
@[simp, grind =] theorem table1B_case4b (x : ℝ) : table1B .case4b x = 3 * x := by rfl

/-- Coupling entry $c(x)$ from Table 1 (`\label{table1}`). -/
def table1C (k : Table1Case) (x : ℝ) : ℝ :=
  match k with
  | .case1a => 0
  | .case1b => 0
  | .case2a => 3
  | .case2b => 2
  | .case3a => 0
  | .case3b => 0
  | .case4a => 3 * x
  | .case4b => 2 * x

theorem table1C_def (k : Table1Case) :
    table1C k = fun x ↦
      match k with
      | .case1a => 0
      | .case1b => 0
      | .case2a => 3
      | .case2b => 2
      | .case3a => 0
      | .case3b => 0
      | .case4a => 3 * x
      | .case4b => 2 * x := by
  funext x; cases k <;> rfl

@[simp, grind =] theorem table1C_case1a (x : ℝ) : table1C .case1a x = 0 := by rfl
@[simp, grind =] theorem table1C_case1b (x : ℝ) : table1C .case1b x = 0 := by rfl
@[simp, grind =] theorem table1C_case2a (x : ℝ) : table1C .case2a x = 3 := by rfl
@[simp, grind =] theorem table1C_case2b (x : ℝ) : table1C .case2b x = 2 := by rfl
@[simp, grind =] theorem table1C_case3a (x : ℝ) : table1C .case3a x = 0 := by rfl
@[simp, grind =] theorem table1C_case3b (x : ℝ) : table1C .case3b x = 0 := by rfl
@[simp, grind =] theorem table1C_case4a (x : ℝ) : table1C .case4a x = 3 * x := by rfl
@[simp, grind =] theorem table1C_case4b (x : ℝ) : table1C .case4b x = 2 * x := by rfl

/-- Coupling entry $d(x)$ from Table 1 (`\label{table1}`). -/
noncomputable def table1D (k : Table1Case) (x : ℝ) : ℝ :=
  match k with
  | .case1a => -13 / 10
  | .case1b => 13 / 10
  | .case2a => -5
  | .case2b => 4
  | .case3a => -13 / 10 + (1 / 10) * x
  | .case3b => 13 / 10 + (1 / 10) * x
  | .case4a => -5 * x
  | .case4b => -1 + 4 * x

theorem table1D_def (k : Table1Case) :
    table1D k = fun x ↦
      match k with
      | .case1a => -13 / 10
      | .case1b => 13 / 10
      | .case2a => -5
      | .case2b => 4
      | .case3a => -13 / 10 + (1 / 10) * x
      | .case3b => 13 / 10 + (1 / 10) * x
      | .case4a => -5 * x
      | .case4b => -1 + 4 * x := by
  funext x; cases k <;> rfl

@[simp, grind =] theorem table1D_case1a (x : ℝ) : table1D .case1a x = -(13 / 10) := by
  simp [table1D]; ring
@[simp, grind =] theorem table1D_case1b (x : ℝ) : table1D .case1b x = 13 / 10 := by rfl
@[simp, grind =] theorem table1D_case2a (x : ℝ) : table1D .case2a x = -5 := by rfl
@[simp, grind =] theorem table1D_case2b (x : ℝ) : table1D .case2b x = 4 := by rfl
@[simp, grind =] theorem table1D_case3a (x : ℝ) :
    table1D .case3a x = -(13 / 10) + (10 : ℝ)⁻¹ * x := by
  simp [table1D]; ring
@[simp, grind =] theorem table1D_case3b (x : ℝ) :
    table1D .case3b x = 13 / 10 + (10 : ℝ)⁻¹ * x := by
  simp [table1D]
@[simp, grind =] theorem table1D_case4a (x : ℝ) : table1D .case4a x = -(5 * x) := by
  simp [table1D]
@[simp, grind =] theorem table1D_case4b (x : ℝ) : table1D .case4b x = -1 + 4 * x := by rfl

/-- Wave speed $\bar{c}(x)$ from Table 1 (`\label{table1}`). -/
noncomputable def table1CBar (k : Table1Case) (x : ℝ) : ℝ :=
  match k with
  | .case1a => 12 / 10
  | .case1b => 12 / 10
  | .case2a => 12 / 10
  | .case2b => 12 / 10
  | .case3a => 12 / 10 + (5 / 10) * x
  | .case3b => 12 / 10 + (5 / 10) * x
  | .case4a => 12 / 10 + (5 / 10) * x
  | .case4b => 12 / 10 + (5 / 10) * x

theorem table1CBar_def (k : Table1Case) :
    table1CBar k = fun x ↦
      match k with
      | .case1a => 12 / 10
      | .case1b => 12 / 10
      | .case2a => 12 / 10
      | .case2b => 12 / 10
      | .case3a => 12 / 10 + (5 / 10) * x
      | .case3b => 12 / 10 + (5 / 10) * x
      | .case4a => 12 / 10 + (5 / 10) * x
      | .case4b => 12 / 10 + (5 / 10) * x := by
  funext x; cases k <;> rfl

@[simp, grind =] theorem table1CBar_case1a (x : ℝ) : table1CBar .case1a x = 12 / 10 := by rfl
@[simp, grind =] theorem table1CBar_case1b (x : ℝ) : table1CBar .case1b x = 12 / 10 := by rfl
@[simp, grind =] theorem table1CBar_case2a (x : ℝ) : table1CBar .case2a x = 12 / 10 := by rfl
@[simp, grind =] theorem table1CBar_case2b (x : ℝ) : table1CBar .case2b x = 12 / 10 := by rfl
@[simp, grind =] theorem table1CBar_case3a (x : ℝ) :
    table1CBar .case3a x = 12 / 10 + 5 / 10 * x := by
  simp [table1CBar]
@[simp, grind =] theorem table1CBar_case3b (x : ℝ) :
    table1CBar .case3b x = 12 / 10 + 5 / 10 * x := by
  simp [table1CBar]
@[simp, grind =] theorem table1CBar_case4a (x : ℝ) :
    table1CBar .case4a x = 12 / 10 + 5 / 10 * x := by
  simp [table1CBar]
@[simp, grind =] theorem table1CBar_case4b (x : ℝ) :
    table1CBar .case4b x = 12 / 10 + 5 / 10 * x := by
  simp [table1CBar]

/-- Simulation final time $T$ in Section 5 (`T = 3` for Case 1, `T = 0.1` for Cases 2–4). -/
noncomputable def table1FinalTime (k : Table1Case) : ℝ :=
  match k with
  | .case1a => 3
  | .case1b => 3
  | .case2a => 1 / 10
  | .case2b => 1 / 10
  | .case3a => 1 / 10
  | .case3b => 1 / 10
  | .case4a => 1 / 10
  | .case4b => 1 / 10

theorem table1FinalTime_def :
    table1FinalTime = fun k ↦
      match k with
      | .case1a => 3
      | .case1b => 3
      | .case2a => 1 / 10
      | .case2b => 1 / 10
      | .case3a => 1 / 10
      | .case3b => 1 / 10
      | .case4a => 1 / 10
      | .case4b => 1 / 10 := by
  funext k; cases k <;> rfl

@[simp, grind =] theorem table1FinalTime_case1a : table1FinalTime .case1a = 3 := by rfl
@[simp, grind =] theorem table1FinalTime_case1b : table1FinalTime .case1b = 3 := by rfl
@[simp, grind =] theorem table1FinalTime_case2a : table1FinalTime .case2a = (10 : ℝ)⁻¹ := by
  simp [table1FinalTime]
@[simp, grind =] theorem table1FinalTime_case2b : table1FinalTime .case2b = (10 : ℝ)⁻¹ := by
  simp [table1FinalTime]
@[simp, grind =] theorem table1FinalTime_case3a : table1FinalTime .case3a = (10 : ℝ)⁻¹ := by
  simp [table1FinalTime]
@[simp, grind =] theorem table1FinalTime_case3b : table1FinalTime .case3b = (10 : ℝ)⁻¹ := by
  simp [table1FinalTime]
@[simp, grind =] theorem table1FinalTime_case4a : table1FinalTime .case4a = (10 : ℝ)⁻¹ := by
  simp [table1FinalTime]
@[simp, grind =] theorem table1FinalTime_case4b : table1FinalTime .case4b = (10 : ℝ)⁻¹ := by
  simp [table1FinalTime]

/-- Common boundary reflection coefficient $R_0 = R_L = 1$ used in Section 5. -/
def table1ReflCoeff : ℝ := 1

theorem table1ReflCoeff_def : table1ReflCoeff = 1 := by rfl

@[simp, grind =] theorem table1ReflCoeff_eq : table1ReflCoeff = 1 := by rfl

/-- Domain length $L = 2$ used in Section 5. -/
def table1Length : ℝ := 2

theorem table1Length_def : table1Length = 2 := by rfl

@[simp, grind =] theorem table1Length_eq : table1Length = 2 := by rfl

/-- Positivity of `table1FinalTime k` for every case `k`. -/
theorem table1FinalTime_pos (k : Table1Case) : 0 < table1FinalTime k := by
  cases k <;> simp

/-- Positivity of the Table 1 domain length `table1Length`. -/
theorem table1Length_pos : 0 < table1Length := by simp

/-- The Section 5 reflection coefficient lies in `[-1, 1]`. -/
theorem table1ReflCoeff_mem_Icc : table1ReflCoeff ∈ Icc (-1) 1 := by simp

/-- Strict positivity of the wave speed $\bar{c}(x)$ on $[0, L]$ for all eight Table 1 cases. -/
theorem table1CBar_pos (k : Table1Case) (x : ℝ) (hx : x ∈ Icc 0 table1Length) :
    0 < table1CBar k x := by
  have hx0 : 0 ≤ x := hx.1
  cases k <;> simp <;> linarith

/-- Every Table 1 parameter regime `1a`–`4b` yields a classical solution `manufSol` of the
characteristic hyperbolic PDE on $[0, 2] \times [0, \infty)$ with source `manufSource`. -/
theorem table1_isCharHyperbolicSol_manufSol (k : Table1Case) :
    IsCharHyperbolicSol (table1CBar k)
      (fun x ↦ Matrix.of ![![table1A k x, table1B k x], ![table1C k x, table1D k x]])
      (manufSource (table1A k) (table1B k) (table1C k) (table1D k) (table1CBar k))
      table1Length manufSol :=
  isCharHyperbolicSol_manufSol (table1A k) (table1B k) (table1C k) (table1D k)
    (table1CBar k) table1Length

/-- Every Table 1 parameter regime satisfies the characteristic boundary conditions for
`manufSol` with $R_0 = R_L = 1$ and $L = 2$. -/
theorem table1_charBCHolds_manufSol :
    CharBCHolds table1ReflCoeff table1ReflCoeff (manufBCLeft table1ReflCoeff)
      (manufBCRight table1ReflCoeff table1Length) table1Length manufSol :=
  charBCHolds_manufSol table1ReflCoeff table1ReflCoeff table1Length

/-- Joint non-vacuity and energy stability instantiation: for every Table 1 regime `k` and any
uniform centered SBP discretization with `1 ≤ N`, the boundary wave speeds are positive,
reflection coefficients lie in `[-1, 1]`, and the discrete energy stability inequality holds up to
`table1FinalTime k`. -/
theorem table1_sbpEnergy_uniformCentered_le_exp_mul_zero (k : Table1Case) {N : ℕ} (hN : 1 ≤ N)
    {W : ℝ → Fin 2 × Fin (N + 1) → ℝ}
    (hW : ∀ s ∈ Ici (0 : ℝ), HasDerivAt W (semiDiscreteOp (uniformTrapWeights table1Length N)
      (uniformCenteredDiff table1Length N) (fun i ↦ table1A k (uniformGrid table1Length N i))
      (fun i ↦ table1B k (uniformGrid table1Length N i))
      (fun i ↦ table1C k (uniformGrid table1Length N i))
      (fun i ↦ table1D k (uniformGrid table1Length N i))
      (fun i ↦ table1CBar k (uniformGrid table1Length N i))
      table1ReflCoeff table1ReflCoeff
      (-(table1CBar k (uniformGrid table1Length N 0)))
      (-(table1CBar k (uniformGrid table1Length N (Fin.last N)))) *ᵥ W s) s) :
    sbpEnergy (uniformTrapWeights table1Length N) (W (table1FinalTime k)) ≤
      Real.exp ((2 * sbpMatrixHNorm (uniformTrapWeights table1Length N)
        (isFSBPOperator_uniformCenteredDiff hN table1Length_pos).weight_pos
        (couplingBlock (fun i ↦ table1A k (uniformGrid table1Length N i))
          (fun i ↦ table1B k (uniformGrid table1Length N i))
          (fun i ↦ table1C k (uniformGrid table1Length N i))
          (fun i ↦ table1D k (uniformGrid table1Length N i))) +
        sbpMatrixHNorm (uniformTrapWeights table1Length N)
          (isFSBPOperator_uniformCenteredDiff hN table1Length_pos).weight_pos
          (waveSpeedDerivBlock (uniformCenteredDiff table1Length N)
            (fun i ↦ table1CBar k (uniformGrid table1Length N i)))) *
        table1FinalTime k) *
      sbpEnergy (uniformTrapWeights table1Length N) (W 0) := by
  have hgrid := isClosedGrid_uniformGrid hN table1Length_pos
  have hc0 : 0 ≤ table1CBar k (uniformGrid table1Length N 0) :=
    (table1CBar_pos k _ (hgrid.mem_Icc 0)).le
  have hcL : 0 ≤ table1CBar k (uniformGrid table1Length N (Fin.last N)) :=
    (table1CBar_pos k _ (hgrid.mem_Icc (Fin.last N))).le
  exact (sbpEnergy_uniformCentered_le_exp_mul_zero hN table1Length_pos
    (fun i ↦ table1A k (uniformGrid table1Length N i))
    (fun i ↦ table1B k (uniformGrid table1Length N i))
    (fun i ↦ table1C k (uniformGrid table1Length N i))
    (fun i ↦ table1D k (uniformGrid table1Length N i))
    (fun i ↦ table1CBar k (uniformGrid table1Length N i))
    table1ReflCoeff table1ReflCoeff hc0 hcL table1ReflCoeff_mem_Icc table1ReflCoeff_mem_Icc hW
    (table1FinalTime_pos k).le).1

end Table1Cases

/-! ### 3. Gaussian Initial Condition and Grid Error Well-Posedness -/

section GaussianAndGridError

/-- Gaussian initial pulse $f_2(x) = \exp\bigl(-(x - L/2)^2 / \sigma^2\bigr)$ centered at the
domain midpoint $L / 2$ (Section 5, line 559). -/
noncomputable def gaussianPulse (L σ x : ℝ) : ℝ :=
  Real.exp (-((x - L / 2) ^ 2) / σ ^ 2)

theorem gaussianPulse_def (L σ : ℝ) :
    gaussianPulse L σ = fun x ↦ Real.exp (-((x - L / 2) ^ 2) / σ ^ 2) := by rfl

@[simp, grind =]
theorem gaussianPulse_apply (L σ x : ℝ) :
    gaussianPulse L σ x = Real.exp (-((x - L / 2) ^ 2 / σ ^ 2)) := by
  rw [gaussianPulse, neg_div]

/-- Section 5 Gaussian initial datum for Cases 1 and 3 with $L = 2$ and $\sigma = 0.2 = 1/5$. -/
noncomputable def table1GaussianIC : ℝ → ℝ := gaussianPulse 2 (1 / 5)

theorem table1GaussianIC_def : table1GaussianIC = gaussianPulse 2 (1 / 5) := by rfl

@[simp, grind =]
theorem table1GaussianIC_apply (x : ℝ) :
    table1GaussianIC x = Real.exp (-((x - 1) ^ 2 * 25)) := by
  simp only [table1GaussianIC_def, gaussianPulse_apply]
  norm_num; ring

/-- Strict positivity of `gaussianPulse` everywhere on $\mathbb{R}$. -/
theorem gaussianPulse_pos (L σ x : ℝ) : 0 < gaussianPulse L σ x :=
  Real.exp_pos _

/-- Upper bound `gaussianPulse L σ x ≤ 1` everywhere on $\mathbb{R}$. -/
theorem gaussianPulse_le_one (L σ x : ℝ) : gaussianPulse L σ x ≤ 1 := by
  rw [gaussianPulse_apply, Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Strict positivity of `table1GaussianIC`. -/
theorem table1GaussianIC_pos (x : ℝ) : 0 < table1GaussianIC x :=
  gaussianPulse_pos 2 (1 / 5) x

/-- Upper bound `table1GaussianIC x ≤ 1`. -/
theorem table1GaussianIC_le_one (x : ℝ) : table1GaussianIC x ≤ 1 :=
  gaussianPulse_le_one 2 (1 / 5) x

/-- The Section 5 Gaussian pulse attains its peak value `1` at the midpoint $x = 1$. -/
theorem table1GaussianIC_at_midpoint : table1GaussianIC 1 = 1 := by simp

/-- Stacked grid evaluation $W^*(\cdot, t)$ of the manufactured solution `manufSol` on
`uniformGrid L N`. -/
noncomputable def manufGridSol (L : ℝ) (N : ℕ) (t : ℝ) : Fin 2 × Fin (N + 1) → ℝ :=
  fun k ↦ manufSol (uniformGrid L N k.2) t k.1

theorem manufGridSol_def (L : ℝ) (N : ℕ) (t : ℝ) :
    manufGridSol L N t = fun k ↦ manufSol (uniformGrid L N k.2) t k.1 := by rfl

@[simp, grind =]
theorem manufGridSol_apply (L : ℝ) (N : ℕ) (t : ℝ) (k : Fin 2 × Fin (N + 1)) :
    manufGridSol L N t k = manufSol (uniformGrid L N k.2) t k.1 := by rfl

/-- At the left boundary node $x_0 = 0$, the Euclidean norm squared of `manufGridSol` equals
$\sin^2(t) + \cos^2(t) = 1$ for every time $t$. -/
theorem manufGridSol_boundary_sq_sum (L : ℝ) (N : ℕ) (t : ℝ) :
    manufGridSol L N t (0, 0) ^ 2 + manufGridSol L N t (1, 0) ^ 2 = 1 := by
  simp only [manufGridSol_apply, uniformGrid_def, Fin.val_zero, CharP.cast_eq_zero, zero_mul,
    mul_zero, manufSol_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, zero_add,
    Real.sin_neg]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- The grid-sampled manufactured solution `manufGridSol L N t` is never the zero vector, for any
domain length $L$, node count $N$, and time $t$. -/
theorem manufGridSol_ne_zero (L : ℝ) (N : ℕ) (t : ℝ) : manufGridSol L N t ≠ 0 := by
  intro hzero
  have h0 : manufGridSol L N t (0, 0) = 0 := congrFun hzero (0, 0)
  have h1 : manufGridSol L N t (1, 0) = 0 := congrFun hzero (1, 0)
  have hsq := manufGridSol_boundary_sq_sum L N t
  rw [h0, h1] at hsq
  norm_num at hsq

/-- Strict positivity of the discrete $\mathbf{H}$-norm $\|W^*(\cdot, t)\|_{\mathbf{H}}$ under
trapezoidal weights whenever $1 \le N$ and $0 < L$. -/
theorem twoCompHNorm_manufGridSol_pos {L : ℝ} {N : ℕ} (hN : 1 ≤ N) (hL : 0 < L) (t : ℝ) :
    0 < twoCompHNorm (uniformTrapWeights L N) (manufGridSol L N t) := by
  refine lt_of_le_of_ne (twoCompHNorm_nonneg _ _) (Ne.symm ?_)
  rw [ne_eq, twoCompHNorm_eq_zero_iff (uniformTrapWeights_pos hN hL)]
  exact manufGridSol_ne_zero L N t

/-- Exact identity relating the absolute discrete error $E(t)$ and the relative discrete error
$\tilde{E}$ at `manufGridSol L N t` under trapezoidal weights whenever $1 \le N$ and $0 < L$. -/
theorem discreteError_manufGridSol_eq_mul_discreteRelativeError {L : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hL : 0 < L) (t : ℝ) (W : Fin 2 × Fin (N + 1) → ℝ) :
    discreteError (uniformTrapWeights L N) (manufGridSol L N t) W =
      discreteRelativeError (uniformTrapWeights L N) (manufGridSol L N t) W *
        twoCompHNorm (uniformTrapWeights L N) (manufGridSol L N t) :=
  discreteError_eq_mul_discreteRelativeError (uniformTrapWeights_pos hN hL)
    (manufGridSol_ne_zero L N t) W

end GaussianAndGridError

end Papers.arxiv_2412_05399
