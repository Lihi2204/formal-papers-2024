module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raman Goyal, Dhrubajit Chowdhury, Shantanu
   Rane, "System Design Approach for Control of Differentially Private Dynamical Systems",
   arXiv:2403.08065 (v1), https://arxiv.org/abs/2403.08065v1, DOI:
   https://doi.org/10.23919/ACC60939.2024.10644971. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.OutputFeedbackLMI
public import PaperLib.Optimization.Control.ZeroOrderHold

import Papers.arxiv_2403_08065.UnstableEstimatorDesign
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Four-Area IEEE New England 39-Bus Load Frequency Control Network and ZOH Discretization

This module formalizes the four-area Load Frequency Control (LFC) power-grid benchmark derived
from a network-reduced IEEE New England 39-bus system, its nonlinear swing-turbine dynamics, its
12-state continuous-time linearization, its grounded graph-Laplacian measurement model, its
zero-order hold (ZOH) discretization, open-loop non-Schur-stability of the uniform rotor-angle
mode, and joint controller–observer LMI feasibility witnesses on open-loop unstable plants:

1. **Generator and tie-line network parameters**: exact rational inertia constants `lfcInertia`,
   damping coefficients `lfcDamping`, frequency-droop constants `lfcDroop`, turbine time constants
   `lfcTurbineTau`, and symmetric tie-line susceptance matrix `lfcSusceptance` with positivity and
   symmetry proofs.
2. **Nonlinear swing-turbine ODE and 12-state linearization**: state indexing over
   `Fin 4 × Fin 3` (with equivalence `lfcStateEquiv : (Fin 4 × Fin 3) ≃ Fin 12`), the nonlinear
   right-hand side `lfcNonlinearRHS`, continuous-time LTI matrices `lfcContA`, `lfcContB`,
   `lfcContD`, and exact Fréchet differentiability at the origin
   `hasFDerivAt_lfcNonlinearRHS_zero`.
3. **Grounded graph-Laplacian output and performance matrices**: `lfcGroundedLaplacian` (grounded
   at the reference angle of area 4), its exact sum-of-squares quadratic form and positive
   definiteness `lfcGroundedLaplacian_posDef`, output matrix `lfcOutputC` (`lfcOutputC_mulVec_eq`),
   and turbine-power performance matrix `lfcPerfCz`.
4. **Zero-order hold discretization and open-loop instability**: ZOH matrices `lfcDiscA`,
   `lfcDiscB`, `lfcDiscD`, exact piecewise-$C^1$ trajectory matching `lfc_zoh_step_exact` and
   `lfc_zoh_step_of_hasDerivAt`, and open-loop non-Schur-stability `not_isSchurStable_lfcDiscA`
   for every sampling period via the synchronous rotor-angle mode `syncAngleVec`.
5. **Joint controller–observer LMI feasibility witnesses**: `exists_jointCoDesign_witness` and
   `exists_relativeDegreeThree_jointCoDesign_witness`.

## Main declarations

- `Papers.arxiv_2403_08065.lfcInertia`, `Papers.arxiv_2403_08065.lfcDamping`,
  `Papers.arxiv_2403_08065.lfcDroop`, `Papers.arxiv_2403_08065.lfcTurbineTau`,
  `Papers.arxiv_2403_08065.lfcSusceptance`.
- `Papers.arxiv_2403_08065.lfcStateEquiv`, `Papers.arxiv_2403_08065.lfcNonlinearRHS`,
  `Papers.arxiv_2403_08065.lfcContA`, `Papers.arxiv_2403_08065.lfcContB`,
  `Papers.arxiv_2403_08065.lfcContD`,
  `Papers.arxiv_2403_08065.hasFDerivAt_lfcNonlinearRHS_zero`.
- `Papers.arxiv_2403_08065.lfcGroundedLaplacian`,
  `Papers.arxiv_2403_08065.lfcGroundedLaplacian_posDef`, `Papers.arxiv_2403_08065.lfcOutputC`,
  `Papers.arxiv_2403_08065.lfcOutputC_mulVec_eq`, `Papers.arxiv_2403_08065.lfcPerfCz`.
- `Papers.arxiv_2403_08065.lfcDiscA`, `Papers.arxiv_2403_08065.lfcDiscB`,
  `Papers.arxiv_2403_08065.lfcDiscD`, `Papers.arxiv_2403_08065.lfc_zoh_step_exact`,
  `Papers.arxiv_2403_08065.syncAngleVec`,
  `Papers.arxiv_2403_08065.not_isSchurStable_lfcDiscA`.
- `Papers.arxiv_2403_08065.exists_jointCoDesign_witness`,
  `Papers.arxiv_2403_08065.exists_relativeDegreeThree_jointCoDesign_witness`.

## Source correspondence

Formalizes Section 5 (Simulation Results) of `main.tex`
(`arXiv:2403.08065v1`, compiled lines 671–750), including the generator and tie-line parameters
in the network parameters table, the swing-turbine differential equations, the 12-state linearized
and zero-order hold discretized LTI models, and the grounded graph-Laplacian output equations.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2403_08065

/-! ### 1. Table 1 Generator and Tie-Line Parameters -/

section NetworkParameters

/-- Generator inertia constants $M_i$ (in seconds) for the four control areas. -/
@[expose] def lfcInertia : Fin 4 → ℝ :=
  ![1667 / 10000, 2222 / 10000, 16 / 100, 1304 / 10000]

/-- Definitional expression for `lfcInertia`. -/
theorem lfcInertia_def :
    lfcInertia = ![1667 / 10000, 2222 / 10000, 16 / 100, 1304 / 10000] := rfl

/-- Pointwise evaluation of `lfcInertia`. -/
@[simp, grind =]
lemma lfcInertia_apply (i : Fin 4) :
    lfcInertia i = (![1667 / 10000, 2222 / 10000, 16 / 100, 1304 / 10000] : Fin 4 → ℝ) i := rfl

/-- Every area inertia constant $M_i$ is strictly positive. -/
theorem lfcInertia_pos (i : Fin 4) : 0 < lfcInertia i := by
  fin_cases i <;> norm_num

/-- Load-damping coefficients $D_i$ for the four control areas. -/
@[expose] def lfcDamping : Fin 4 → ℝ :=
  ![83 / 10000, 88 / 10000, 80 / 10000, 88 / 10000]

/-- Definitional expression for `lfcDamping`. -/
theorem lfcDamping_def :
    lfcDamping = ![83 / 10000, 88 / 10000, 80 / 10000, 88 / 10000] := rfl

/-- Pointwise evaluation of `lfcDamping`. -/
@[simp, grind =]
lemma lfcDamping_apply (i : Fin 4) :
    lfcDamping i = (![83 / 10000, 88 / 10000, 80 / 10000, 88 / 10000] : Fin 4 → ℝ) i := rfl

/-- Every area damping coefficient $D_i$ is strictly positive. -/
theorem lfcDamping_pos (i : Fin 4) : 0 < lfcDamping i := by
  fin_cases i <;> norm_num

/-- Governor speed-droop constants $R_i$ for the four control areas. -/
@[expose] def lfcDroop : Fin 4 → ℝ :=
  ![24 / 10, 27 / 10, 25 / 10, 2]

/-- Definitional expression for `lfcDroop`. -/
theorem lfcDroop_def :
    lfcDroop = ![24 / 10, 27 / 10, 25 / 10, 2] := rfl

/-- Pointwise evaluation of `lfcDroop`. -/
@[simp, grind =]
lemma lfcDroop_apply (i : Fin 4) :
    lfcDroop i = (![24 / 10, 27 / 10, 25 / 10, 2] : Fin 4 → ℝ) i := rfl

/-- Every area speed-droop constant $R_i$ is strictly positive. -/
theorem lfcDroop_pos (i : Fin 4) : 0 < lfcDroop i := by
  fin_cases i <;> norm_num

/-- Non-reheat turbine time constants $\tau_{t_i}$ for the four control areas. -/
@[expose] def lfcTurbineTau : Fin 4 → ℝ :=
  ![3 / 10, 33 / 100, 35 / 100, 375 / 1000]

/-- Definitional expression for `lfcTurbineTau`. -/
theorem lfcTurbineTau_def :
    lfcTurbineTau = ![3 / 10, 33 / 100, 35 / 100, 375 / 1000] := rfl

/-- Pointwise evaluation of `lfcTurbineTau`. -/
@[simp, grind =]
lemma lfcTurbineTau_apply (i : Fin 4) :
    lfcTurbineTau i = (![3 / 10, 33 / 100, 35 / 100, 375 / 1000] : Fin 4 → ℝ) i := rfl

/-- Every area turbine time constant $\tau_{t_i}$ is strictly positive. -/
theorem lfcTurbineTau_pos (i : Fin 4) : 0 < lfcTurbineTau i := by
  fin_cases i <;> norm_num

/-- Symmetric tie-line power-flow susceptance matrix $B \in M_4(\mathbb{R})$ (in p.u. with unit
terminal voltages $V_i = V_j = 1$): $B_{01} = B_{02} = B_{12} = B_{03} = 0.545$ and $0$
otherwise. -/
@[expose] def lfcSusceptance : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![0, 545 / 1000, 545 / 1000, 545 / 1000],
      ![545 / 1000, 0, 545 / 1000, 0],
      ![545 / 1000, 545 / 1000, 0, 0],
      ![545 / 1000, 0, 0, 0]]

/-- Definitional expression for `lfcSusceptance`. -/
theorem lfcSusceptance_def :
    lfcSusceptance =
      Matrix.of
        ![![0, 545 / 1000, 545 / 1000, 545 / 1000],
          ![545 / 1000, 0, 545 / 1000, 0],
          ![545 / 1000, 545 / 1000, 0, 0],
          ![545 / 1000, 0, 0, 0]] := rfl

/-- Entrywise evaluation of `lfcSusceptance`. -/
@[simp, grind =]
lemma lfcSusceptance_apply (i j : Fin 4) :
    lfcSusceptance i j =
      (![![0, 545 / 1000, 545 / 1000, 545 / 1000],
         ![545 / 1000, 0, 545 / 1000, 0],
         ![545 / 1000, 545 / 1000, 0, 0],
         ![545 / 1000, 0, 0, 0]] : Fin 4 → Fin 4 → ℝ) i j := rfl

/-- The tie-line susceptance matrix `lfcSusceptance` is symmetric ($B^\top = B$). -/
theorem lfcSusceptance_isSymm : lfcSusceptance.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every entry of `lfcSusceptance` is nonnegative. -/
theorem lfcSusceptance_nonneg (i j : Fin 4) : 0 ≤ lfcSusceptance i j := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Diagonal entries of `lfcSusceptance` vanish ($B_{ii} = 0$). -/
theorem lfcSusceptance_diag (i : Fin 4) : lfcSusceptance i i = 0 := by
  fin_cases i <;> simp

end NetworkParameters

/-! ### 2. Nonlinear 4-Area Swing-Turbine ODE and Linearized 12-State LTI Matrices -/

section NonlinearAndLinearizedDynamics

/-- Canonical state-coordinate equivalence `(Fin 4 × Fin 3) ≃ Fin 12` ordering the 12 states as
$[\theta_0, \omega_0, P_{t_0}, \dots, \theta_3, \omega_3, P_{t_3}]^\top$. -/
@[expose] def lfcStateEquiv : (Fin 4 × Fin 3) ≃ Fin 12 :=
  finProdFinEquiv

/-- Definitional expression for `lfcStateEquiv`. -/
theorem lfcStateEquiv_def : lfcStateEquiv = finProdFinEquiv := rfl

/-- Pointwise evaluation of `lfcStateEquiv`. -/
@[simp, grind =]
lemma lfcStateEquiv_apply (p : Fin 4 × Fin 3) :
    lfcStateEquiv p = finProdFinEquiv p := rfl

/-- Nonlinear continuous-time 4-area swing-turbine vector field $\dot{x} = f(x, u, w)$ on
`(Fin 4 × Fin 3) → ℝ`, where `x (i, 0)` is rotor angle $\theta_i$, `x (i, 1)` is frequency
deviation $\omega_i$, and `x (i, 2)` is turbine mechanical power $P_{t_i}$. -/
@[expose] def lfcNonlinearRHS (x : (Fin 4 × Fin 3) → ℝ) (u w : Fin 4 → ℝ) (p : Fin 4 × Fin 3) : ℝ :=
  if p.2 = 0 then x (p.1, 1)
  else if p.2 = 1 then
    (-lfcDamping p.1 * x (p.1, 1) -
      ∑ j : Fin 4, lfcSusceptance p.1 j * Real.sin (x (p.1, 0) - x (j, 0)) +
      x (p.1, 2) + w p.1) / lfcInertia p.1
  else
    (-x (p.1, 2) - (lfcDroop p.1)⁻¹ * x (p.1, 1) + u p.1) / lfcTurbineTau p.1

/-- Definitional expression for `lfcNonlinearRHS`. -/
theorem lfcNonlinearRHS_def (x : (Fin 4 × Fin 3) → ℝ) (u w : Fin 4 → ℝ) :
    lfcNonlinearRHS x u w = fun p : Fin 4 × Fin 3 ↦
      if p.2 = 0 then x (p.1, 1)
      else if p.2 = 1 then
        (-lfcDamping p.1 * x (p.1, 1) -
          ∑ j : Fin 4, lfcSusceptance p.1 j * Real.sin (x (p.1, 0) - x (j, 0)) +
          x (p.1, 2) + w p.1) / lfcInertia p.1
      else
        (-x (p.1, 2) - (lfcDroop p.1)⁻¹ * x (p.1, 1) + u p.1) / lfcTurbineTau p.1 := rfl

/-- Pointwise evaluation of `lfcNonlinearRHS`. -/
@[simp, grind =]
lemma lfcNonlinearRHS_apply (x : (Fin 4 × Fin 3) → ℝ) (u w : Fin 4 → ℝ)
    (p : Fin 4 × Fin 3) :
    lfcNonlinearRHS x u w p =
      if p.2 = 0 then x (p.1, 1)
      else if p.2 = 1 then
        (-lfcDamping p.1 * x (p.1, 1) -
          ∑ j : Fin 4, lfcSusceptance p.1 j * Real.sin (x (p.1, 0) - x (j, 0)) +
          x (p.1, 2) + w p.1) / lfcInertia p.1
      else
        (-x (p.1, 2) - (lfcDroop p.1)⁻¹ * x (p.1, 1) + u p.1) / lfcTurbineTau p.1 := rfl

/-- Rotor-angle rate component `(i, 0)` of `lfcNonlinearRHS`. -/
theorem lfcNonlinearRHS_zero (x : (Fin 4 × Fin 3) → ℝ) (u w : Fin 4 → ℝ) (i : Fin 4) :
    lfcNonlinearRHS x u w (i, 0) = x (i, 1) := by
  simp

/-- Frequency-deviation rate component `(i, 1)` of `lfcNonlinearRHS`. -/
theorem lfcNonlinearRHS_one (x : (Fin 4 × Fin 3) → ℝ) (u w : Fin 4 → ℝ) (i : Fin 4) :
    lfcNonlinearRHS x u w (i, 1) =
      (-lfcDamping i * x (i, 1) -
        ∑ j : Fin 4, lfcSusceptance i j * Real.sin (x (i, 0) - x (j, 0)) +
        x (i, 2) + w i) / lfcInertia i := by
  simp

/-- Turbine-power rate component `(i, 2)` of `lfcNonlinearRHS`. -/
theorem lfcNonlinearRHS_two (x : (Fin 4 × Fin 3) → ℝ) (u w : Fin 4 → ℝ) (i : Fin 4) :
    lfcNonlinearRHS x u w (i, 2) =
      (-x (i, 2) - (lfcDroop i)⁻¹ * x (i, 1) + u i) / lfcTurbineTau i := by
  simp

/-- The origin `x = 0` is an equilibrium of `lfcNonlinearRHS` under zero input and disturbance. -/
theorem lfcNonlinearRHS_eq_zero : lfcNonlinearRHS 0 0 0 = 0 := by
  ext ⟨i, r⟩
  fin_cases r <;> simp

/-- Linearized continuous-time state matrix $A_c \in M_{12}(\mathbb{R})$ (indexed by
`Fin 4 × Fin 3`) of the 4-area LFC network around the synchronous equilibrium $x = 0$. -/
@[expose] def lfcContA : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ :=
  Matrix.of fun p q ↦
    if p.2 = 0 then
      if p.1 = q.1 ∧ q.2 = 1 then 1 else 0
    else if p.2 = 1 then
      if q.2 = 0 then
        ((if p.1 = q.1 then -(∑ k : Fin 4, lfcSusceptance p.1 k) else 0) +
          lfcSusceptance p.1 q.1) / lfcInertia p.1
      else if q.2 = 1 then
        if p.1 = q.1 then -lfcDamping p.1 / lfcInertia p.1 else 0
      else
        if p.1 = q.1 then (lfcInertia p.1)⁻¹ else 0
    else
      if q.2 = 1 then
        if p.1 = q.1 then -((lfcDroop p.1)⁻¹ / lfcTurbineTau p.1) else 0
      else if q.2 = 2 then
        if p.1 = q.1 then -(lfcTurbineTau p.1)⁻¹ else 0
      else 0

/-- Definitional expression for `lfcContA`. -/
theorem lfcContA_def :
    lfcContA =
      Matrix.of fun p q : Fin 4 × Fin 3 ↦
        if p.2 = 0 then
          if p.1 = q.1 ∧ q.2 = 1 then 1 else 0
        else if p.2 = 1 then
          if q.2 = 0 then
            ((if p.1 = q.1 then -(∑ k : Fin 4, lfcSusceptance p.1 k) else 0) +
              lfcSusceptance p.1 q.1) / lfcInertia p.1
          else if q.2 = 1 then
            if p.1 = q.1 then -lfcDamping p.1 / lfcInertia p.1 else 0
          else
            if p.1 = q.1 then (lfcInertia p.1)⁻¹ else 0
        else
          if q.2 = 1 then
            if p.1 = q.1 then -((lfcDroop p.1)⁻¹ / lfcTurbineTau p.1) else 0
          else if q.2 = 2 then
            if p.1 = q.1 then -(lfcTurbineTau p.1)⁻¹ else 0
          else 0 := rfl

/-- Entrywise evaluation of `lfcContA`. -/
@[simp, grind =]
lemma lfcContA_apply (p q : Fin 4 × Fin 3) :
    lfcContA p q =
      if p.2 = 0 then
        if p.1 = q.1 ∧ q.2 = 1 then 1 else 0
      else if p.2 = 1 then
        if q.2 = 0 then
          ((if p.1 = q.1 then -(∑ k : Fin 4, lfcSusceptance p.1 k) else 0) +
            lfcSusceptance p.1 q.1) / lfcInertia p.1
        else if q.2 = 1 then
          if p.1 = q.1 then -lfcDamping p.1 / lfcInertia p.1 else 0
        else
          if p.1 = q.1 then (lfcInertia p.1)⁻¹ else 0
      else
        if q.2 = 1 then
          if p.1 = q.1 then -((lfcDroop p.1)⁻¹ / lfcTurbineTau p.1) else 0
        else if q.2 = 2 then
          if p.1 = q.1 then -(lfcTurbineTau p.1)⁻¹ else 0
        else 0 := rfl

/-- Rotor-angle row `(i, 0)` of `lfcContA *ᵥ v` equals `v (i, 1)`. -/
theorem lfcContA_mulVec_zero (v : (Fin 4 × Fin 3) → ℝ) (i : Fin 4) :
    (lfcContA *ᵥ v) (i, 0) = v (i, 1) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three]

/-- Frequency-deviation row `(i, 1)` of `lfcContA *ᵥ v`. -/
theorem lfcContA_mulVec_one (v : (Fin 4 × Fin 3) → ℝ) (i : Fin 4) :
    (lfcContA *ᵥ v) (i, 1) =
      (-lfcDamping i * v (i, 1) -
        ∑ j : Fin 4, lfcSusceptance i j * (v (i, 0) - v (j, 0)) +
        v (i, 2)) / lfcInertia i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_three]
  simp only [lfcContA_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, div_eq_mul_inv, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  have hpull :
      (∑ x : Fin 4, lfcSusceptance i x * (lfcInertia i)⁻¹ * v (x, 0)) =
        (lfcInertia i)⁻¹ * ∑ x : Fin 4, lfcSusceptance i x * v (x, 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hpull]
  ring

/-- Turbine-power row `(i, 2)` of `lfcContA *ᵥ v`. -/
theorem lfcContA_mulVec_two (v : (Fin 4 × Fin 3) → ℝ) (i : Fin 4) :
    (lfcContA *ᵥ v) (i, 2) =
      (-v (i, 2) - (lfcDroop i)⁻¹ * v (i, 1)) / lfcTurbineTau i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, lfcContA_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    zero_mul, zero_add, ite_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ]
  ring

/-- Linearized continuous-time control input matrix $B_c$ mapping area governor commands $u_i$
to turbine-power rates $\dot{P}_{t_i}$ with weight $\tau_{t_i}^{-1}$. -/
@[expose] def lfcContB : Matrix (Fin 4 × Fin 3) (Fin 4) ℝ :=
  Matrix.of fun p j ↦ if p.1 = j ∧ p.2 = 2 then (lfcTurbineTau p.1)⁻¹ else 0

/-- Definitional expression for `lfcContB`. -/
theorem lfcContB_def :
    lfcContB = Matrix.of fun p : Fin 4 × Fin 3 ↦ fun j : Fin 4 ↦
      if p.1 = j ∧ p.2 = 2 then (lfcTurbineTau p.1)⁻¹ else 0 := rfl

/-- Entrywise evaluation of `lfcContB`. -/
@[simp, grind =]
lemma lfcContB_apply (p : Fin 4 × Fin 3) (j : Fin 4) :
    lfcContB p j = if p.1 = j ∧ p.2 = 2 then (lfcTurbineTau p.1)⁻¹ else 0 := rfl

/-- Rotor-angle row `(i, 0)` of `lfcContB *ᵥ u` vanishes. -/
theorem lfcContB_mulVec_zero (u : Fin 4 → ℝ) (i : Fin 4) :
    (lfcContB *ᵥ u) (i, 0) = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Frequency-deviation row `(i, 1)` of `lfcContB *ᵥ u` vanishes. -/
theorem lfcContB_mulVec_one (u : Fin 4 → ℝ) (i : Fin 4) :
    (lfcContB *ᵥ u) (i, 1) = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Turbine-power row `(i, 2)` of `lfcContB *ᵥ u` equals `(lfcTurbineTau i)⁻¹ * u i`. -/
theorem lfcContB_mulVec_two (u : Fin 4 → ℝ) (i : Fin 4) :
    (lfcContB *ᵥ u) (i, 2) = (lfcTurbineTau i)⁻¹ * u i := by
  simp [Matrix.mulVec, dotProduct]

/-- Linearized continuous-time load-disturbance matrix $D$ mapping area power demand disturbances
$w_{p_i}$ to frequency-deviation rates $\dot{\omega}_i$ with weight $M_i^{-1}$. -/
@[expose] def lfcContD : Matrix (Fin 4 × Fin 3) (Fin 4) ℝ :=
  Matrix.of fun p j ↦ if p.1 = j ∧ p.2 = 1 then (lfcInertia p.1)⁻¹ else 0

/-- Definitional expression for `lfcContD`. -/
theorem lfcContD_def :
    lfcContD = Matrix.of fun p : Fin 4 × Fin 3 ↦ fun j : Fin 4 ↦
      if p.1 = j ∧ p.2 = 1 then (lfcInertia p.1)⁻¹ else 0 := rfl

/-- Entrywise evaluation of `lfcContD`. -/
@[simp, grind =]
lemma lfcContD_apply (p : Fin 4 × Fin 3) (j : Fin 4) :
    lfcContD p j = if p.1 = j ∧ p.2 = 1 then (lfcInertia p.1)⁻¹ else 0 := rfl

/-- Rotor-angle row `(i, 0)` of `lfcContD *ᵥ w` vanishes. -/
theorem lfcContD_mulVec_zero (w : Fin 4 → ℝ) (i : Fin 4) :
    (lfcContD *ᵥ w) (i, 0) = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Frequency-deviation row `(i, 1)` of `lfcContD *ᵥ w` equals `(lfcInertia i)⁻¹ * w i`. -/
theorem lfcContD_mulVec_one (w : Fin 4 → ℝ) (i : Fin 4) :
    (lfcContD *ᵥ w) (i, 1) = (lfcInertia i)⁻¹ * w i := by
  simp [Matrix.mulVec, dotProduct]

/-- Turbine-power row `(i, 2)` of `lfcContD *ᵥ w` vanishes. -/
theorem lfcContD_mulVec_two (w : Fin 4 → ℝ) (i : Fin 4) :
    (lfcContD *ᵥ w) (i, 2) = 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- **Exact Fréchet linearization at the synchronous equilibrium**: the Fréchet derivative of
`x ↦ lfcNonlinearRHS x 0 0` at `0` equals `(lfcContA.mulVecLin).toContinuousLinearMap`. -/
theorem hasFDerivAt_lfcNonlinearRHS_zero :
    HasFDerivAt (fun x : (Fin 4 × Fin 3) → ℝ ↦ lfcNonlinearRHS x 0 0)
      (lfcContA.mulVecLin).toContinuousLinearMap 0 := by
  have hpi :
      (lfcContA.mulVecLin).toContinuousLinearMap =
        ContinuousLinearMap.pi
          (fun p ↦ ContinuousLinearMap.proj (R := ℝ) p ∘L
            (lfcContA.mulVecLin).toContinuousLinearMap) := by
    ext v p
    simp
  rw [hpi, hasFDerivAt_pi]
  rintro ⟨i, r⟩
  let proj : (Fin 4 × Fin 3) → ((Fin 4 × Fin 3) → ℝ) →L[ℝ] ℝ :=
    fun p ↦ ContinuousLinearMap.proj (R := ℝ) p
  have hproj : ∀ p : Fin 4 × Fin 3,
      HasFDerivAt (fun x : (Fin 4 × Fin 3) → ℝ ↦ x p) (proj p) 0 :=
    fun p ↦ (proj p).hasFDerivAt
  have h0 : HasFDerivAt (fun _ : (Fin 4 × Fin 3) → ℝ ↦ (0 : ℝ))
      (0 : ((Fin 4 × Fin 3) → ℝ) →L[ℝ] ℝ) 0 :=
    hasFDerivAt_const (0 : ℝ) 0
  fin_cases r
  · have hcomp0 :
        HasFDerivAt (fun x : (Fin 4 × Fin 3) → ℝ ↦ lfcNonlinearRHS x 0 0 (i, 0))
          (proj (i, 1)) 0 := by
      simpa only [lfcNonlinearRHS_zero] using hproj (i, 1)
    refine hcomp0.congr_fderiv ?_
    ext v
    simp [proj, lfcContA_mulVec_zero]
  · have hsin : ∀ j : Fin 4,
        HasFDerivAt (fun x : (Fin 4 × Fin 3) → ℝ ↦
          lfcSusceptance i j * Real.sin (x (i, 0) - x (j, 0)))
          (lfcSusceptance i j • (proj (i, 0) - proj (j, 0))) 0 := fun j ↦ by
      have harg :
          HasFDerivAt (fun x : (Fin 4 × Fin 3) → ℝ ↦ x (i, 0) - x (j, 0))
            (proj (i, 0) - proj (j, 0)) 0 :=
        (hproj (i, 0)).sub (hproj (j, 0))
      have hs :
          HasFDerivAt (fun x : (Fin 4 × Fin 3) → ℝ ↦ Real.sin (x (i, 0) - x (j, 0)))
            (proj (i, 0) - proj (j, 0)) 0 :=
        harg.sin.congr_fderiv (by simp)
      exact hs.const_mul (lfcSusceptance i j)
    have hsum :
        HasFDerivAt
          (fun x : (Fin 4 × Fin 3) → ℝ ↦
            ∑ j : Fin 4, lfcSusceptance i j * Real.sin (x (i, 0) - x (j, 0)))
          (∑ j : Fin 4, lfcSusceptance i j • (proj (i, 0) - proj (j, 0))) 0 := by
      convert HasFDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦ hsin j using 1
      ext x
      simp [Finset.sum_apply]
    have hnum :
        HasFDerivAt
          (fun x : (Fin 4 × Fin 3) → ℝ ↦
            -lfcDamping i * x (i, 1) -
              ∑ j : Fin 4, lfcSusceptance i j * Real.sin (x (i, 0) - x (j, 0)) +
              x (i, 2) + (0 : ℝ))
          ((-lfcDamping i • proj (i, 1) -
              ∑ j : Fin 4, lfcSusceptance i j • (proj (i, 0) - proj (j, 0))) +
            proj (i, 2) + 0) 0 :=
      ((((hproj (i, 1)).const_mul (-lfcDamping i)).sub hsum).add
        (hproj (i, 2))).add h0
    have hraw := hnum.const_mul (lfcInertia i)⁻¹
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
    · simp [div_eq_inv_mul]
    · ext v
      change _ = (lfcContA *ᵥ v) (i, 1)
      rw [lfcContA_mulVec_one]
      simp [proj, div_eq_inv_mul]
      ring
  · have hnum :
        HasFDerivAt
          (fun x : (Fin 4 × Fin 3) → ℝ ↦
            -x (i, 2) - (lfcDroop i)⁻¹ * x (i, 1) + (0 : ℝ))
          ((-proj (i, 2) - (lfcDroop i)⁻¹ • proj (i, 1)) + 0) 0 :=
      ((hproj (i, 2)).neg.sub ((hproj (i, 1)).const_mul (lfcDroop i)⁻¹)).add h0
    have hraw := hnum.const_mul (lfcTurbineTau i)⁻¹
    refine (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
    · simp [div_eq_inv_mul]
    · ext v
      change _ = (lfcContA *ᵥ v) (i, 2)
      rw [lfcContA_mulVec_two]
      simp [proj, div_eq_inv_mul]

end NonlinearAndLinearizedDynamics

/-! ### 3. Grounded Graph-Laplacian Output Matrix and Regulated Performance Matrix -/

section OutputAndPerformanceMatrices

/-- Grounded graph-Laplacian rotor-angle measurement matrix $L_g \in M_4(\mathbb{R})$ with
tie-line incidences on $\{0,1\}, \{0,2\}, \{0,3\}, \{1,2\}$ and area 4 grounded against
$\theta_{\mathrm{ref}} = 0$. -/
@[expose] def lfcGroundedLaplacian : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![3, -1, -1, -1],
      ![-1, 2, -1, 0],
      ![-1, -1, 2, 0],
      ![-1, 0, 0, 2]]

/-- Definitional expression for `lfcGroundedLaplacian`. -/
theorem lfcGroundedLaplacian_def :
    lfcGroundedLaplacian =
      Matrix.of
        ![![3, -1, -1, -1],
          ![-1, 2, -1, 0],
          ![-1, -1, 2, 0],
          ![-1, 0, 0, 2]] := rfl

/-- Entrywise evaluation of `lfcGroundedLaplacian`. -/
@[simp, grind =]
lemma lfcGroundedLaplacian_apply (i j : Fin 4) :
    lfcGroundedLaplacian i j =
      (![![3, -1, -1, -1],
         ![-1, 2, -1, 0],
         ![-1, -1, 2, 0],
         ![-1, 0, 0, 2]] : Fin 4 → Fin 4 → ℝ) i j := rfl

/-- The grounded graph-Laplacian `lfcGroundedLaplacian` is symmetric ($L_g^\top = L_g$). -/
theorem lfcGroundedLaplacian_isSymm : lfcGroundedLaplacian.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Exact sum-of-squares decomposition of the grounded graph-Laplacian quadratic form:
$x^\top L_g x = (x_0 - x_1)^2 + (x_0 - x_2)^2 + (x_0 - x_3)^2 + (x_1 - x_2)^2 + x_3^2$. -/
theorem lfcGroundedLaplacian_dotProduct_mulVec (x : Fin 4 → ℝ) :
    x ⬝ᵥ (lfcGroundedLaplacian *ᵥ x) =
      (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 0 - x 3) ^ 2 + (x 1 - x 2) ^ 2 + x 3 ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, lfcGroundedLaplacian_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The grounded graph-Laplacian `lfcGroundedLaplacian` is strictly positive definite. -/
theorem lfcGroundedLaplacian_posDef : lfcGroundedLaplacian.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos lfcGroundedLaplacian_isSymm fun x hx ↦ ?_
  rw [star_trivial, lfcGroundedLaplacian_dotProduct_mulVec]
  by_contra! hle
  have hsq01 : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg _
  have hsq02 : 0 ≤ (x 0 - x 2) ^ 2 := sq_nonneg _
  have hsq03 : 0 ≤ (x 0 - x 3) ^ 2 := sq_nonneg _
  have hsq12 : 0 ≤ (x 1 - x 2) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ x 3 ^ 2 := sq_nonneg _
  have hx3 : x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx03 : x 0 - x 3 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx01 : x 0 - x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hx02 : x 0 - x 2 = 0 := sq_eq_zero_iff.mp (by linarith)
  exact hx (funext fun i ↦ by fin_cases i <;> simp <;> linarith)

/-- Measurement output matrix $C \in M_{4 \times 12}(\mathbb{R})$ applying `lfcGroundedLaplacian`
to the four rotor angles $\theta_i = x_{(i, 0)}$. -/
@[expose] def lfcOutputC : Matrix (Fin 4) (Fin 4 × Fin 3) ℝ :=
  Matrix.of fun i q ↦ if q.2 = 0 then lfcGroundedLaplacian i q.1 else 0

/-- Definitional expression for `lfcOutputC`. -/
theorem lfcOutputC_def :
    lfcOutputC =
      Matrix.of fun (i : Fin 4) (q : Fin 4 × Fin 3) ↦
        if q.2 = 0 then lfcGroundedLaplacian i q.1 else 0 := rfl

/-- Entrywise evaluation of `lfcOutputC`. -/
@[simp, grind =]
lemma lfcOutputC_apply (i : Fin 4) (q : Fin 4 × Fin 3) :
    lfcOutputC i q = if q.2 = 0 then lfcGroundedLaplacian i q.1 else 0 := rfl

/-- Exact tie-line angle-difference measurement equations for `lfcOutputC *ᵥ x` grounded at
$\theta_{\mathrm{ref}} = 0$. -/
theorem lfcOutputC_mulVec_eq (x : (Fin 4 × Fin 3) → ℝ) :
    (lfcOutputC *ᵥ x) 0 =
        (x (0, 0) - x (1, 0)) + (x (0, 0) - x (2, 0)) + (x (0, 0) - x (3, 0)) ∧
      (lfcOutputC *ᵥ x) 1 = (x (1, 0) - x (2, 0)) + (x (1, 0) - x (0, 0)) ∧
      (lfcOutputC *ᵥ x) 2 = (x (2, 0) - x (0, 0)) + (x (2, 0) - x (1, 0)) ∧
      (lfcOutputC *ᵥ x) 3 = (x (3, 0) - x (0, 0)) + x (3, 0) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_four, lfcOutputC_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul,
    add_zero, lfcGroundedLaplacian_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Regulated performance output matrix $C_z \in M_{4 \times 12}(\mathbb{R})$ extracting the four
turbine mechanical powers $z_t = [P_{t_0}, P_{t_1}, P_{t_2}, P_{t_3}]^\top$. -/
@[expose] def lfcPerfCz : Matrix (Fin 4) (Fin 4 × Fin 3) ℝ :=
  Matrix.of fun i q ↦ if q.1 = i ∧ q.2 = 2 then 1 else 0

/-- Definitional expression for `lfcPerfCz`. -/
theorem lfcPerfCz_def :
    lfcPerfCz =
      Matrix.of fun (i : Fin 4) (q : Fin 4 × Fin 3) ↦
        if q.1 = i ∧ q.2 = 2 then 1 else 0 := rfl

/-- Entrywise evaluation of `lfcPerfCz`. -/
@[simp, grind =]
lemma lfcPerfCz_apply (i : Fin 4) (q : Fin 4 × Fin 3) :
    lfcPerfCz i q = if q.1 = i ∧ q.2 = 2 then 1 else 0 := rfl

/-- Evaluation of `lfcPerfCz *ᵥ x` at area `i`: `(lfcPerfCz *ᵥ x) i = x (i, 2)`. -/
@[simp, grind =]
theorem lfcPerfCz_mulVec (x : (Fin 4 × Fin 3) → ℝ) (i : Fin 4) :
    (lfcPerfCz *ᵥ x) i = x (i, 2) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp [Fin.sum_univ_three]

end OutputAndPerformanceMatrices

/-! ### 4. Zero-Order Hold Discretization and Open-Loop Non-Schur-Stability -/

section ZeroOrderHoldAndStability

/-- Zero-order hold discrete-time state-transition matrix $A(\Delta t) = e^{A_c \Delta t}$ of
the linearized 4-area LFC system. -/
@[expose] noncomputable def lfcDiscA (dt : ℝ) : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ :=
  Dynamics.zohStateMat lfcContA dt

/-- Definitional expression for `lfcDiscA`. -/
theorem lfcDiscA_def (dt : ℝ) : lfcDiscA dt = Dynamics.zohStateMat lfcContA dt := rfl

/-- Evaluation of `lfcDiscA` in terms of `Dynamics.zohStateMat`. -/
@[simp, grind =]
lemma lfcDiscA_apply (dt : ℝ) : lfcDiscA dt = Dynamics.zohStateMat lfcContA dt := rfl

/-- At sampling period $\Delta t = 0$, `lfcDiscA 0` equals the identity matrix. -/
theorem lfcDiscA_zero : lfcDiscA 0 = 1 := by
  rw [lfcDiscA_apply, Dynamics.zohStateMat_zero]

/-- Zero-order hold discrete-time control input matrix $B(\Delta t)$ of the linearized 4-area
LFC system. -/
@[expose] noncomputable def lfcDiscB (dt : ℝ) : Matrix (Fin 4 × Fin 3) (Fin 4) ℝ :=
  Dynamics.zohInputMat lfcContA lfcContB dt

/-- Definitional expression for `lfcDiscB`. -/
theorem lfcDiscB_def (dt : ℝ) : lfcDiscB dt = Dynamics.zohInputMat lfcContA lfcContB dt := rfl

/-- Evaluation of `lfcDiscB` in terms of `Dynamics.zohInputMat`. -/
@[simp, grind =]
lemma lfcDiscB_apply (dt : ℝ) : lfcDiscB dt = Dynamics.zohInputMat lfcContA lfcContB dt := rfl

/-- Integral representation $B(\Delta t) = \bigl(\int_0^{\Delta t} e^{A_c \tau}\,d\tau\bigr) B_c$
for `lfcDiscB`. -/
theorem lfcDiscB_eq_integral_exp_mul (dt : ℝ) :
    lfcDiscB dt = (∫ τ in (0 : ℝ)..dt, NormedSpace.exp (τ • lfcContA)) * lfcContB := by
  rw [lfcDiscB_apply, Dynamics.zohInputMat_eq_integral_exp_mul]

/-- Zero-order hold discrete-time disturbance input matrix $D(\Delta t)$ of the linearized
4-area LFC system. -/
@[expose] noncomputable def lfcDiscD (dt : ℝ) : Matrix (Fin 4 × Fin 3) (Fin 4) ℝ :=
  Dynamics.zohInputMat lfcContA lfcContD dt

/-- Definitional expression for `lfcDiscD`. -/
theorem lfcDiscD_def (dt : ℝ) : lfcDiscD dt = Dynamics.zohInputMat lfcContA lfcContD dt := rfl

/-- Evaluation of `lfcDiscD` in terms of `Dynamics.zohInputMat`. -/
@[simp, grind =]
lemma lfcDiscD_apply (dt : ℝ) : lfcDiscD dt = Dynamics.zohInputMat lfcContA lfcContD dt := rfl

/-- Integral representation $D(\Delta t) = \bigl(\int_0^{\Delta t} e^{A_c \tau}\,d\tau\bigr) D$
for `lfcDiscD`. -/
theorem lfcDiscD_eq_integral_exp_mul (dt : ℝ) :
    lfcDiscD dt = (∫ τ in (0 : ℝ)..dt, NormedSpace.exp (τ • lfcContA)) * lfcContD := by
  rw [lfcDiscD_apply, Dynamics.zohInputMat_eq_integral_exp_mul]

private lemma zohInputMat_fromCols_lfc (dt : ℝ) :
    Dynamics.zohInputMat lfcContA (Matrix.fromCols lfcContB lfcContD) dt =
      Matrix.fromCols (lfcDiscB dt) (lfcDiscD dt) := by
  rw [Dynamics.zohInputMat_eq_integral_exp_mul, Matrix.mul_fromCols,
    ← lfcDiscB_eq_integral_exp_mul, ← lfcDiscD_eq_integral_exp_mul]

private lemma fromCols_mulVec_elim {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (B : Matrix m n₁ ℝ) (D : Matrix m n₂ ℝ) (u : n₁ → ℝ) (w : n₂ → ℝ) :
    Matrix.fromCols B D *ᵥ Sum.elim u w = B *ᵥ u + D *ᵥ w := by
  ext i
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma piecewiseConstFun_elim (a b : ℝ) (N : ℕ) (u w : ℕ → Fin 4 → ℝ) (t : ℝ) :
    Dynamics.piecewiseConstFun a b N (fun k ↦ Sum.elim (u k) (w k)) t =
      Sum.elim (Dynamics.piecewiseConstFun a b N u t)
        (Dynamics.piecewiseConstFun a b N w t) := by
  simp only [Dynamics.piecewiseConstFun_apply]

/-- **Uniqueness of single-step ZOH matching for arbitrary piecewise-$C^1$ LFC trajectories**:
any continuous curve `x` on `[0, T]` solving
$\dot{x}(t) = A_c x(t) + B_c u_{\mathrm{pc}}(t) + D w_{\mathrm{pc}}(t)$ away from grid nodes
satisfies the exact ZOH recurrence at every step `k < N`. -/
theorem lfc_zoh_step_of_hasDerivAt {T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    {x : ℝ → (Fin 4 × Fin 3) → ℝ} {u w : ℕ → Fin 4 → ℝ}
    (hx : ContinuousOn x (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T \ (Dynamics.gridNodesFinset 0 T N : Set ℝ),
      HasDerivAt x
        (lfcContA *ᵥ x t +
          lfcContB *ᵥ Dynamics.piecewiseConstFun 0 T N u t +
          lfcContD *ᵥ Dynamics.piecewiseConstFun 0 T N w t) t) :
    let dt : ℝ := Dynamics.timeGridStep 0 T N
    ∀ k < N,
      x (((k : ℝ) + 1) * dt) =
        lfcDiscA dt *ᵥ x ((k : ℝ) * dt) +
          lfcDiscB dt *ᵥ u k + lfcDiscD dt *ᵥ w k := by
  intro dt k hk
  let B_aug : Matrix (Fin 4 × Fin 3) (Fin 4 ⊕ Fin 4) ℝ := Matrix.fromCols lfcContB lfcContD
  let uw : ℕ → Fin 4 ⊕ Fin 4 → ℝ := fun m ↦ Sum.elim (u m) (w m)
  have hderiv' : ∀ t ∈ Set.Ioo (0 : ℝ) T \ (Dynamics.gridNodesFinset 0 T N : Set ℝ),
      HasDerivAt x (lfcContA *ᵥ x t + B_aug *ᵥ Dynamics.piecewiseConstFun 0 T N uw t) t := by
    intro t ht
    refine (hderiv t ht).congr_deriv ?_
    rw [piecewiseConstFun_elim, fromCols_mulVec_elim, add_assoc]
  have hstep := Dynamics.eq_zoh_step_of_piecewiseConstFun hT hx hderiv' k hk
  have hk_node : Dynamics.timeGridNode 0 T N k = (k : ℝ) * dt := by
    rw [Dynamics.timeGridNode_apply, zero_add]
  have hk1_node : Dynamics.timeGridNode 0 T N (k + 1) = ((k : ℝ) + 1) * dt := by
    rw [Dynamics.timeGridNode_apply, zero_add, Nat.cast_add, Nat.cast_one]
  change x (Dynamics.timeGridNode 0 T N (k + 1)) =
    Dynamics.zohStateMat lfcContA dt *ᵥ x (Dynamics.timeGridNode 0 T N k) +
      Dynamics.zohInputMat lfcContA B_aug dt *ᵥ uw k at hstep
  rw [hk_node, hk1_node, zohInputMat_fromCols_lfc, fromCols_mulVec_elim] at hstep
  rw [hstep, ← lfcDiscA_apply, add_assoc]

/-- **Exact piecewise-$C^1$ existence and ZOH discretization for the 12-state LFC system**: for any
horizon `T > 0`, step count `N > 0`, initial state `x₀`, staircase control `u`, and staircase
disturbance `w`, the sampling step `dt = T / N` is strictly positive and there exists a continuous
trajectory `x` on `[0, T]` with `x 0 = x₀` solving
$\dot{x}(t) = A_c x(t) + B_c u_{\mathrm{pc}}(t) + D w_{\mathrm{pc}}(t)$ off the grid nodes such
that `x ((k + 1) * dt) = lfcDiscA dt *ᵥ x (k * dt) + lfcDiscB dt *ᵥ u k + lfcDiscD dt *ᵥ w k`
for every `k < N`. -/
theorem lfc_zoh_step_exact {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N)
    (x₀ : (Fin 4 × Fin 3) → ℝ) (u w : ℕ → Fin 4 → ℝ) :
    let dt : ℝ := Dynamics.timeGridStep 0 T N
    0 < dt ∧
      ∃ x : ℝ → (Fin 4 × Fin 3) → ℝ,
        x 0 = x₀ ∧
        ContinuousOn x (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) T \ (Dynamics.gridNodesFinset 0 T N : Set ℝ),
          HasDerivAt x
            (lfcContA *ᵥ x t +
              lfcContB *ᵥ Dynamics.piecewiseConstFun 0 T N u t +
              lfcContD *ᵥ Dynamics.piecewiseConstFun 0 T N w t) t) ∧
        (∀ k < N,
          x (((k : ℝ) + 1) * dt) =
            lfcDiscA dt *ᵥ x ((k : ℝ) * dt) +
              lfcDiscB dt *ᵥ u k + lfcDiscD dt *ᵥ w k) := by
  intro dt
  refine ⟨Dynamics.timeGridStep_pos hT hN, ?_⟩
  let B_aug : Matrix (Fin 4 × Fin 3) (Fin 4 ⊕ Fin 4) ℝ := Matrix.fromCols lfcContB lfcContD
  let uw : ℕ → Fin 4 ⊕ Fin 4 → ℝ := fun k ↦ Sum.elim (u k) (w k)
  obtain ⟨hx_cont, hderiv, htraj⟩ :=
    Dynamics.hasDerivAt_linearVariationOfConstants_piecewiseConstFun
      lfcContA B_aug hT.le N x₀ uw
  let f : ℝ → (Fin 4 × Fin 3) → ℝ :=
    fun t ↦ B_aug *ᵥ Dynamics.piecewiseConstFun 0 T N uw t
  let x : ℝ → (Fin 4 × Fin 3) → ℝ := Matrix.linearVariationOfConstants lfcContA f 0 x₀
  refine ⟨x, Matrix.linearVariationOfConstants_self lfcContA f 0 x₀, hx_cont, ?_, ?_⟩
  · intro t ht
    refine (hderiv t ht).congr_deriv ?_
    change lfcContA *ᵥ x t + B_aug *ᵥ Dynamics.piecewiseConstFun 0 T N uw t =
      lfcContA *ᵥ x t +
        lfcContB *ᵥ Dynamics.piecewiseConstFun 0 T N u t +
        lfcContD *ᵥ Dynamics.piecewiseConstFun 0 T N w t
    rw [piecewiseConstFun_elim, fromCols_mulVec_elim, add_assoc]
  · intro k hk
    have hk_node : Dynamics.timeGridNode 0 T N k = (k : ℝ) * dt := by
      rw [Dynamics.timeGridNode_apply, zero_add]
    have hk1_node : Dynamics.timeGridNode 0 T N (k + 1) = ((k : ℝ) + 1) * dt := by
      rw [Dynamics.timeGridNode_apply, zero_add, Nat.cast_add, Nat.cast_one]
    have htk := htraj k hk.le
    have htk1 := htraj (k + 1) hk
    change x (Dynamics.timeGridNode 0 T N k) =
      Matrix.controlTrajectory (Dynamics.zohStateMat lfcContA dt)
        (Dynamics.zohInputMat lfcContA B_aug dt) x₀ uw k at htk
    change x (Dynamics.timeGridNode 0 T N (k + 1)) =
      Matrix.controlTrajectory (Dynamics.zohStateMat lfcContA dt)
        (Dynamics.zohInputMat lfcContA B_aug dt) x₀ uw (k + 1) at htk1
    rw [hk_node] at htk
    rw [hk1_node, Matrix.controlTrajectory_succ, ← htk] at htk1
    change x (((k : ℝ) + 1) * dt) =
      Dynamics.zohStateMat lfcContA dt *ᵥ x ((k : ℝ) * dt) +
        Dynamics.zohInputMat lfcContA B_aug dt *ᵥ uw k at htk1
    rw [zohInputMat_fromCols_lfc, fromCols_mulVec_elim] at htk1
    rw [htk1, ← lfcDiscA_apply, add_assoc]

/-- Uniform synchronous rotor-angle shift vector $v_{\mathrm{sync}} \in \mathbb{R}^{12}$ with
`1` on all four rotor angles `(i, 0)` and `0` on all frequency deviations and turbine powers. -/
@[expose] def syncAngleVec (p : Fin 4 × Fin 3) : ℝ :=
  if p.2 = 0 then 1 else 0

/-- Definitional expression for `syncAngleVec`. -/
theorem syncAngleVec_def :
    syncAngleVec = fun p : Fin 4 × Fin 3 ↦ if p.2 = 0 then 1 else 0 := rfl

/-- Pointwise evaluation of `syncAngleVec`. -/
@[simp, grind =]
lemma syncAngleVec_apply (p : Fin 4 × Fin 3) :
    syncAngleVec p = if p.2 = 0 then 1 else 0 := rfl

/-- The uniform rotor-angle shift `syncAngleVec` lies in the kernel of `lfcContA`
($A_c v_{\mathrm{sync}} = 0$). -/
theorem lfcContA_mulVec_syncAngleVec : lfcContA *ᵥ syncAngleVec = 0 := by
  ext ⟨i, r⟩
  fin_cases r
  · simp [lfcContA_mulVec_zero]
  · simp [lfcContA_mulVec_one]
  · simp [lfcContA_mulVec_two]

/-- For every sampling period `dt : ℝ`, `syncAngleVec` is an eigenvector of `lfcDiscA dt` with
eigenvalue `1` ($e^{A_c \Delta t} v_{\mathrm{sync}} = v_{\mathrm{sync}}$). -/
theorem lfcDiscA_mulVec_syncAngleVec (dt : ℝ) :
    lfcDiscA dt *ᵥ syncAngleVec = syncAngleVec := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ lfcDiscA s *ᵥ syncAngleVec) 0 t := by
    intro t
    have hd := Dynamics.hasDerivAt_zohStateMat_mulVec lfcContA syncAngleVec t
    have hzero : (lfcContA * Dynamics.zohStateMat lfcContA t) *ᵥ syncAngleVec = 0 := by
      rw [(Dynamics.commute_zohStateMat lfcContA t).eq, ← Matrix.mulVec_mulVec,
        lfcContA_mulVec_syncAngleVec, Matrix.mulVec_zero]
    rw [hzero] at hd
    exact hd
  have hconst : (fun s : ℝ ↦ lfcDiscA s *ᵥ syncAngleVec) dt =
      (fun s : ℝ ↦ lfcDiscA s *ᵥ syncAngleVec) 0 :=
    is_const_of_deriv_eq_zero
      (fun t ↦ (hderiv t).differentiableAt) (fun t ↦ (hderiv t).deriv) dt 0
  simpa [lfcDiscA_zero] using hconst

private lemma lfcDiscA_pow_mulVec_syncAngleVec (dt : ℝ) (k : ℕ) :
    (lfcDiscA dt ^ k) *ᵥ syncAngleVec = syncAngleVec := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, lfcDiscA_mulVec_syncAngleVec, ih]

/-- **Open-loop non-Schur-stability of the discretized 4-area LFC network**: because the uniform
rotor-angle shift `syncAngleVec` is fixed by `lfcDiscA dt` for every sampling period `dt : ℝ`,
`(lfcDiscA dt) ^ k` never converges to `0` as `k → ∞`. -/
theorem not_isSchurStable_lfcDiscA (dt : ℝ) : ¬ (lfcDiscA dt).IsSchurStable := by
  intro hstab
  rw [Matrix.isSchurStable_iff] at hstab
  have heval : Continuous fun M : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ ↦
      (M *ᵥ syncAngleVec) (0, (0 : Fin 3)) := by
    change Continuous fun M : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ ↦
      ∑ q : Fin 4 × Fin 3, M (0, (0 : Fin 3)) q * syncAngleVec q
    fun_prop
  have hlim : Filter.Tendsto
      (fun k : ℕ ↦ ((lfcDiscA dt ^ k) *ᵥ syncAngleVec) (0, (0 : Fin 3)))
      Filter.atTop (nhds 0) := by
    have hcomp := (heval.tendsto 0).comp hstab
    simpa only [Function.comp_def, Matrix.zero_mulVec, Pi.zero_apply] using hcomp
  have hconst : ∀ k : ℕ,
      ((lfcDiscA dt ^ k) *ᵥ syncAngleVec) (0, (0 : Fin 3)) = (1 : ℝ) := fun k ↦ by
    rw [lfcDiscA_pow_mulVec_syncAngleVec, syncAngleVec_apply]
    simp
  exact one_ne_zero (tendsto_nhds_unique
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1))
    (hlim.congr hconst))

end ZeroOrderHoldAndStability

/-! ### 5. Joint Co-Design LMI Feasibility Witnesses on Open-Loop Unstable Plants -/

section JointCoDesignWitnesses

/-- **Joint controller–observer LMI feasibility witness on an open-loop unstable plant**:
there exist an open-loop unstable discrete-time plant `(A, B, C, D, C_z)`, symmetric
positive-definite covariance variables `(X, Y, Z_bar, E_bar, Y_hat)`, strictly positive-definite
noise covariances `(W, V)` and privacy precision matrices `(Γ_w, Γ_v)` (corresponding to input and
output privacy covariances `W_p = Γ_w⁻¹` and `V_p = Γ_v⁻¹`), and linearized gains `(Q, F, L, Z_hat)`
such that `Dynamics.closedLoopGainLMI`, `Dynamics.closedLoopPerfLMI`, `Dynamics.observerLMI`
(with direct-sensor noise matrix `M_noise = Matrix.fromCols D B` and inverse noise covariance
`W_inv = Matrix.fromBlocks (Matrix.fromBlocks W⁻¹ 0 0 Γ_w) 0 0 V⁻¹`), and
`Matrix.fromBlocks E_bar 1 1 Y_hat` are all strictly positive definite and both the reconstructed
dynamic controller closed-loop matrix and the observer error matrix are Schur stable. -/
theorem exists_jointCoDesign_witness :
    ∃ (A B C D C_z : Matrix (Fin 2) (Fin 2) ℝ)
      (X Y S U Q F L Z_bar : Matrix (Fin 2) (Fin 2) ℝ)
      (W V Γ_w Γ_v : Matrix (Fin 2) (Fin 2) ℝ)
      (Y_hat Z_hat E_bar : Matrix (Fin 2) (Fin 2) ℝ),
      let M_noise := Matrix.fromCols D B
      let W_inv := Matrix.fromBlocks (Matrix.fromBlocks W⁻¹ 0 0 Γ_w) 0 0 V⁻¹
      ¬ A.IsSchurStable ∧ X.IsSymm ∧ Y.IsSymm ∧
      W.PosDef ∧ V.PosDef ∧ Γ_w.PosDef ∧ Γ_v.PosDef ∧
      IsUnit S ∧ IsUnit U ∧ Y * X + S * U = 1 ∧ Y_hat.PosDef ∧ W_inv.PosDef ∧
      (Dynamics.closedLoopGainLMI A B C D X Y Q F L W Γ_w⁻¹ V Γ_v⁻¹).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (Dynamics.observerLMI A C M_noise Y_hat Z_hat W_inv).PosDef ∧
      (Matrix.fromBlocks E_bar 1 1 Y_hat).PosDef ∧
      (Dynamics.closedLoopAugA A B C
        (S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹)
        (S⁻¹ * F) (L * U⁻¹)).IsSchurStable ∧
      (A - (Y_hat⁻¹ * Z_hat) * C).IsSchurStable := by
  obtain ⟨A, B, C, D, C_z, X, Y, S, U, Q, F, L, Z_bar, E_bar, Y_hat, Z_hat, W, V, Γ_w, Γ_v,
    hA, hX, hY, hW, hV, hΓw, hΓv, hS, hU, hYX, hYhat, hgain, hperf, hbound, _, hsens, _,
    hcl_stab, herr_stab, _⟩ := exists_corollary1_and_corollary2_feasible_fin_two
  have hzero1 : (0 : Matrix (Fin 2) (Fin 2) ℝ) = (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ :=
    Matrix.transpose_zero.symm
  have hzero2 :
      (0 : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ) = (0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ)ᵀ :=
    Matrix.transpose_zero.symm
  have h11 : (Matrix.fromBlocks W⁻¹ (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 Γ_w).PosDef := by
    nth_rw 2 [hzero1]
    rw [Matrix.PosDef.fromBlocks₂₂_posDef W⁻¹ 0 hΓw]
    simpa using hW.inv
  have hWinv_pos :
      (Matrix.fromBlocks (Matrix.fromBlocks W⁻¹ 0 0 Γ_w) 0 0 V⁻¹).PosDef := by
    rw [hzero2, Matrix.PosDef.fromBlocks₂₂_posDef _ 0 hV.inv]
    simpa using h11
  have hobs :
      (Dynamics.observerLMI A C (Matrix.fromCols D B) Y_hat Z_hat
        (Matrix.fromBlocks (Matrix.fromBlocks W⁻¹ 0 0 Γ_w) 0 0 V⁻¹)).PosDef :=
    (sensorEstGainLMI_posDef_iff_observerLMI A B C D Y_hat Z_hat W V Γ_w).mp hsens
  exact ⟨A, B, C, D, C_z, X, Y, S, U, Q, F, L, Z_bar, W, V, Γ_w, Γ_v, Y_hat, Z_hat, E_bar,
    hA, hX, hY, hW, hV, hΓw, hΓv, hS, hU, hYX, hYhat, hWinv_pos,
    hgain, hperf, hobs, hbound, hcl_stab, herr_stab⟩

private lemma posDef_fin_three_of_quadratic {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : M.IsSymm) (hPos : ∀ x : Fin 3 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) :
    M.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ by
    rw [star_trivial]
    exact hPos x hx

private def witnessA3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 0; 0, 1, 1; 0, 0, 1]

private def witnessAAt3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2, 1, 0; 1, 2, 1; 0, 1, 1]

private lemma witnessA3_mul_transpose : witnessA3 * witnessA3ᵀ = witnessAAt3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessA3, witnessAAt3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma witnessA3_pow_zero_zero (k : ℕ) :
    (witnessA3 ^ k) 0 0 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, ih]
    simp [witnessA3]

private lemma not_isSchurStable_witnessA3 : ¬ witnessA3.IsSchurStable := by
  intro hstab
  rw [Matrix.isSchurStable_iff] at hstab
  have h00 : Filter.Tendsto (fun k : ℕ ↦ (witnessA3 ^ k) 0 0) Filter.atTop (nhds 0) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hstab) 0)) 0
  exact one_ne_zero (tendsto_nhds_unique
    (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (1 : ℝ)) Filter.atTop (nhds 1))
    (h00.congr witnessA3_pow_zero_zero))

private lemma witnessM22_posDef :
    ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 / 2 : ℝ) • witnessAAt3).PosDef := by
  refine posDef_fin_three_of_quadratic ?_ fun v hv ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessAAt3]
  · have hquad :
        v ⬝ᵥ (((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 / 2 : ℝ) • witnessAAt3) *ᵥ v) =
          ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 +
            3 * v 0 ^ 2 + 2 * v 1 ^ 2 + 4 * v 2 ^ 2) / 2 := by
      simp only [witnessAAt3, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      ring
    rw [hquad]
    by_contra! hle
    have h01 : 0 ≤ (v 0 - v 1) ^ 2 := sq_nonneg _
    have h12 : 0 ≤ (v 1 - v 2) ^ 2 := sq_nonneg _
    have h0 : 0 ≤ v 0 ^ 2 := sq_nonneg _
    have h1 : 0 ≤ v 1 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ v 2 ^ 2 := sq_nonneg _
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv2 : v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hv0; exact hv1; exact hv2])

private lemma witnessM22_sub_one_posSemidef :
    (((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 / 2 : ℝ) • witnessAAt3) -
      (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessAAt3]
  · have hquad :
        star v ⬝ᵥ
          ((((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 / 2 : ℝ) • witnessAAt3) -
            (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ v) =
          ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + v 0 ^ 2 + 2 * v 2 ^ 2) / 2 := by
      simp only [witnessAAt3, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, star_trivial]
      norm_num
      ring
    rw [hquad]
    positivity

private lemma witnessSchur_sub_posSemidef :
    (((63 / 16 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (4 / 15 : ℝ) • witnessAAt3) -
      (9 / 16 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (277 / 120 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  let K : Matrix (Fin 3) (Fin 3) ℝ := !![2, -1, 0; -1, 2, -1; 0, -1, 3]
  have hsimp :
      ((63 / 16 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (4 / 15 : ℝ) • witnessAAt3) -
        (9 / 16 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        (277 / 120 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = (4 / 15 : ℝ) • K := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessAAt3, K, Matrix.sub_apply, Matrix.smul_apply] <;> norm_num
  rw [hsimp]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [K]
  · have hquad : star v ⬝ᵥ (((4 / 15 : ℝ) • K) *ᵥ v) =
        (4 / 15 : ℝ) * ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 + v 0 ^ 2 + 2 * v 2 ^ 2) := by
      simp only [K, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.smul_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, star_trivial]
      norm_num
      ring
    rw [hquad]
    positivity

private lemma witnessGain_posDef :
    (Dynamics.closedLoopGainLMI witnessA3
      (1 : Matrix (Fin 3) (Fin 3) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (1 : Matrix (Fin 3) (Fin 3) ℝ) ((4 : ℝ) • 1) ((4 : ℝ) • 1) 0
      ((-4 : ℝ) • witnessA3) ((-4 : ℝ) • witnessA3)
      ((1 / 32 : ℝ) • 1) ((1 / 32 : ℝ) • 1) ((1 / 64 : ℝ) • 1) ((1 / 64 : ℝ) • 1)).PosDef := by
  let I3 : Matrix (Fin 3) (Fin 3) ℝ := 1
  let X := (4 : ℝ) • I3
  let F := (-4 : ℝ) • witnessA3
  let W := (1 / 32 : ℝ) • I3
  let W_p := (1 / 64 : ℝ) • I3
  let X_hat := Matrix.fromBlocks X 1 1 X
  let A_hat :=
    Matrix.fromBlocks (witnessA3 * X + I3 * F) witnessA3 (0 : Matrix (Fin 3) (Fin 3) ℝ)
      (X * witnessA3 + F * I3)
  let B_hat :=
    Matrix.fromBlocks (Matrix.fromCols I3 I3) 0
      (Matrix.fromCols (X * I3) (X * I3)) (Matrix.fromCols F F)
  let W_cl := Dynamics.closedLoopNoiseCov W W W_p W_p
  let W_cl_inv := Dynamics.closedLoopNoiseCov W⁻¹ W⁻¹ W_p⁻¹ W_p⁻¹
  have hX_pos : X.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hW_pos : W.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hWp_pos : W_p.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hXinv : X⁻¹ = (1 / 4 : ℝ) • I3 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, I3]
  have hWinv : W⁻¹ = (32 : ℝ) • I3 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, I3]
  have hWpinv : W_p⁻¹ = (64 : ℝ) • I3 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [W_p, I3]
  have hX_hat : X_hat.PosDef := by
    dsimp [X_hat]
    nth_rw 2 [← Matrix.transpose_one (α := ℝ) (n := Fin 3)]
    rw [Matrix.PosDef.fromBlocks₂₂_posDef X 1 hX_pos, hXinv,
      show X - 1 * ((1 / 4 : ℝ) • I3) * 1ᵀ = (15 / 4 : ℝ) • I3 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X, I3]; all_goals norm_num]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hW_cl_inv : W_cl_inv.PosDef :=
    Dynamics.posDef_closedLoopNoiseCov hW_pos.inv hW_pos.inv hWp_pos.inv hWp_pos.inv
  have hW_cl_inv_eq : W_cl_inv⁻¹ = W_cl := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp only [W_cl_inv, W_cl]
    rw [Dynamics.closedLoopNoiseCov_apply, Dynamics.closedLoopNoiseCov_apply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have h1 : Matrix.fromBlocks W⁻¹ (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 W⁻¹ *
        Matrix.fromBlocks W 0 0 W = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hWinv]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [W, I3]
    have h2 : Matrix.fromBlocks W_p⁻¹ (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 W_p⁻¹ *
        Matrix.fromBlocks W_p 0 0 W_p = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hWpinv]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [W_p, I3]
    rw [h1, h2, Matrix.fromBlocks_one]
  have htr_B :
      Matrix.fromCols B_hatᵀ
          (0 : Matrix ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) (Fin 3 ⊕ Fin 3) ℝ) =
        (Matrix.fromRows B_hat
          (0 : Matrix (Fin 3 ⊕ Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) ℝ))ᵀ := by
    rw [Matrix.transpose_fromRows, Matrix.transpose_zero]
  rw [Dynamics.closedLoopGainLMI_apply]
  change (Matrix.fromBlocks (Matrix.fromBlocks X_hat A_hat A_hatᵀ X_hat)
    (Matrix.fromRows B_hat 0) (Matrix.fromCols B_hatᵀ 0) W_cl_inv).PosDef
  rw [htr_B, Matrix.PosDef.fromBlocks₂₂_posDef _ _ hW_cl_inv, hW_cl_inv_eq]
  have hprod :
      (Matrix.fromRows B_hat
          (0 : Matrix (Fin 3 ⊕ Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) ℝ)) *
        W_cl *
        (Matrix.fromRows B_hat
          (0 : Matrix (Fin 3 ⊕ Fin 3) ((Fin 3 ⊕ Fin 3) ⊕ (Fin 3 ⊕ Fin 3)) ℝ))ᵀ =
        Matrix.fromBlocks (B_hat * W_cl * B_hatᵀ) 0 0 0 := by
    rw [Matrix.transpose_fromRows, Matrix.transpose_zero, Matrix.fromRows_mul,
      Matrix.fromRows_mul_fromCols]
    simp [Matrix.mul_assoc]
  rw [hprod, show Matrix.fromBlocks X_hat A_hat A_hatᵀ X_hat -
      Matrix.fromBlocks (B_hat * W_cl * B_hatᵀ) 0 0 0 =
      Matrix.fromBlocks (X_hat - B_hat * W_cl * B_hatᵀ) A_hat A_hatᵀ X_hat by
    ext (i | i) (j | j) <;> simp,
    Matrix.PosDef.fromBlocks₂₂_posDef _ A_hat hX_hat]
  have hAterm : A_hat * X_hat⁻¹ * A_hatᵀ =
      Matrix.fromBlocks ((4 / 15 : ℝ) • witnessAAt3) 0 0 0 := by
    have hAhat' : A_hat = Matrix.fromBlocks 0 witnessA3 0 0 := by
      simp only [A_hat]
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [witnessA3, X, F, I3]
    rw [hAhat', show X_hat⁻¹ = Matrix.fromBlocks ((4 / 15 : ℝ) • I3) ((-(1 / 15 : ℝ)) • I3)
        ((-(1 / 15 : ℝ)) • I3) ((4 / 15 : ℝ) • I3) by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.fromBlocks_multiply]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [X, I3] <;> norm_num,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul]
    dsimp [I3]
    rw [Matrix.mul_one, witnessA3_mul_transpose]
  have hBterm : B_hat * W_cl * B_hatᵀ =
      Matrix.fromBlocks ((1 / 16 : ℝ) • I3) ((1 / 4 : ℝ) • I3) ((1 / 4 : ℝ) • I3)
        ((1 : ℝ) • I3 + (1 / 2 : ℝ) • witnessAAt3) := by
    rw [show B_hat * W_cl =
        Matrix.fromBlocks (Matrix.fromCols ((1 / 32 : ℝ) • I3) ((1 / 32 : ℝ) • I3)) 0
          (Matrix.fromCols ((1 / 8 : ℝ) • I3) ((1 / 8 : ℝ) • I3))
          (Matrix.fromCols ((-(1 / 16 : ℝ)) • witnessA3) ((-(1 / 16 : ℝ)) • witnessA3)) by
      rw [show W_cl = Dynamics.closedLoopNoiseCov W W W_p W_p from rfl,
        Dynamics.closedLoopNoiseCov_apply]
      dsimp [B_hat]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.fromCols_mul_fromBlocks, Matrix.mul_smul, Matrix.smul_mul, W, X, F, W_p]
      congr 1 <;> ext i (j | j) <;> simp [I3] <;> ring]
    dsimp [B_hat, X, F, I3]
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.transpose_fromCols,
      Matrix.fromCols_mul_fromRows, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, witnessA3_mul_transpose]
    congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [witnessAAt3] <;> norm_num)
  let M₁₁ : Matrix (Fin 3) (Fin 3) ℝ := (63 / 16 : ℝ) • I3 - (4 / 15 : ℝ) • witnessAAt3
  let M₂₂ : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ) • I3 - (1 / 2 : ℝ) • witnessAAt3
  have hdiff_eq : X_hat - B_hat * W_cl * B_hatᵀ - A_hat * X_hat⁻¹ * A_hatᵀ =
      Matrix.fromBlocks M₁₁ ((3 / 4 : ℝ) • I3) ((3 / 4 : ℝ) • I3) M₂₂ := by
    rw [hBterm, hAterm]
    dsimp [M₁₁, M₂₂, X_hat, X, I3]
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [witnessAAt3] <;> norm_num
  rw [hdiff_eq]
  have hM₂₂ : M₂₂.PosDef := witnessM22_posDef
  have h12 : ((3 / 4 : ℝ) • I3)ᵀ = (3 / 4 : ℝ) • I3 := by simp [I3]
  nth_rw 2 [← h12]
  rw [Matrix.PosDef.fromBlocks₂₂_posDef M₁₁ ((3 / 4 : ℝ) • I3) hM₂₂, h12]
  have hinv_le : ((1 : ℝ) • I3 - M₂₂⁻¹).PosSemidef := by
    have hone_inv : ((1 : ℝ) • I3)⁻¹ = (1 : ℝ) • I3 := by simp [I3]
    have hinv := Matrix.PosDef.inv_le_inv_of_le
      (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1))
      witnessM22_sub_one_posSemidef
    change (((1 : ℝ) • I3)⁻¹ - M₂₂⁻¹).PosSemidef at hinv
    rwa [hone_inv] at hinv
  have hcancel :
      ((3 / 4 : ℝ) • I3) * M₂₂⁻¹ * ((3 / 4 : ℝ) • I3) +
        (9 / 16 : ℝ) • ((1 : ℝ) • I3 - M₂₂⁻¹) = (9 / 16 : ℝ) • I3 := by
    dsimp [I3]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_sub,
      smul_smul]
    norm_num
  have hsum_psd :
      ((M₁₁ - ((3 / 4 : ℝ) • I3) * M₂₂⁻¹ * ((3 / 4 : ℝ) • I3)) -
        (277 / 120 : ℝ) • I3).PosSemidef := by
    have hid :
        (M₁₁ - ((3 / 4 : ℝ) • I3) * M₂₂⁻¹ * ((3 / 4 : ℝ) • I3)) - (277 / 120 : ℝ) • I3 =
          (M₁₁ - (9 / 16 : ℝ) • I3 - (277 / 120 : ℝ) • I3) +
            (9 / 16 : ℝ) • ((1 : ℝ) • I3 - M₂₂⁻¹) := by
      rw [← hcancel]
      abel
    rw [hid]
    exact witnessSchur_sub_posSemidef.add (hinv_le.smul (by norm_num))
  exact Matrix.posDef_of_posDef_of_posSemidef_sub
    (Matrix.PosDef.one.smul (by norm_num)) hsum_psd

private lemma witnessObs_posDef :
    (Dynamics.observerLMI witnessA3 (1 : Matrix (Fin 3) (Fin 3) ℝ)
      (Matrix.fromCols (1 : Matrix (Fin 3) (Fin 3) ℝ) 1)
      ((4 : ℝ) • 1) ((4 : ℝ) • witnessA3)
      (Matrix.fromBlocks (Matrix.fromBlocks ((1 / 32 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹
        0 0 ((1 / 32 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹)
        0 0 ((1 / 64 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹)).PosDef := by
  let I3 : Matrix (Fin 3) (Fin 3) ℝ := 1
  let X := (4 : ℝ) • I3
  let W := (1 / 32 : ℝ) • I3
  let V := (1 / 64 : ℝ) • I3
  let Z_hat := (4 : ℝ) • witnessA3
  let M_noise := Matrix.fromCols I3 I3
  let W_inv := Matrix.fromBlocks (Matrix.fromBlocks W⁻¹ 0 0 W⁻¹) 0 0 V⁻¹
  have hX_pos : X.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hW_pos : W.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hV_pos : V.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hWinv_pos : W_inv.PosDef := by
    have hzero3 : (0 : Matrix (Fin 3) (Fin 3) ℝ) = (0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ :=
      Matrix.transpose_zero.symm
    have hzero6 :
        (0 : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ) = (0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3) ℝ)ᵀ :=
      Matrix.transpose_zero.symm
    have h11 : (Matrix.fromBlocks W⁻¹ (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 W⁻¹).PosDef := by
      nth_rw 2 [hzero3]
      rw [Matrix.PosDef.fromBlocks₂₂_posDef W⁻¹ 0 hW_pos.inv]
      simpa using hW_pos.inv
    change (Matrix.fromBlocks (Matrix.fromBlocks W⁻¹ 0 0 W⁻¹) 0 0 V⁻¹).PosDef
    rw [hzero6, Matrix.PosDef.fromBlocks₂₂_posDef _ 0 hV_pos.inv]
    simpa using h11
  have hXinv : X⁻¹ = (1 / 4 : ℝ) • I3 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, I3]
  have hWinv : W⁻¹ = (32 : ℝ) • I3 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, I3]
  have hVinv : V⁻¹ = (64 : ℝ) • I3 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, I3]
  have hobs_iff := Dynamics.observerLMI_posDef_iff_lyapunov
    witnessA3 I3 M_noise X Z_hat witnessA3 W_inv hX_pos hWinv_pos (by simp [Z_hat, X, I3])
  dsimp only at hobs_iff
  rw [hobs_iff, hXinv]
  have hWinv_inv : W_inv⁻¹ = Matrix.fromBlocks (Matrix.fromBlocks W 0 0 W) 0 0 V := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have hblk : Matrix.fromBlocks W⁻¹ (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 W⁻¹ *
        Matrix.fromBlocks W 0 0 W = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hWinv]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [W, I3]
    have hV_mul : V⁻¹ * V = 1 := by
      rw [hVinv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [V, I3]
    rw [hblk, hV_mul, Matrix.fromBlocks_one]
  have hnoise_quad :
      Dynamics.observerNoiseMat M_noise witnessA3 * W_inv⁻¹ *
        (Dynamics.observerNoiseMat M_noise witnessA3)ᵀ =
        (1 / 16 : ℝ) • I3 + (1 / 64 : ℝ) • (witnessA3 * witnessA3ᵀ) := by
    rw [hWinv_inv, Dynamics.observerNoiseMat_apply]
    have hL :
        fromCols (fromCols I3 I3) (-witnessA3) *
            Matrix.fromBlocks (Matrix.fromBlocks W 0 0 W) 0 0 V =
          fromCols (fromCols (I3 * W) (I3 * W)) (-(witnessA3 * V)) := by
      rw [Matrix.fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero, add_zero, zero_add]
      rw [Matrix.fromCols_mul_fromBlocks]
      simp
    change fromCols (fromCols I3 I3) (-witnessA3) *
        Matrix.fromBlocks (Matrix.fromBlocks W 0 0 W) 0 0 V *
        (fromCols (fromCols I3 I3) (-witnessA3))ᵀ = _
    rw [hL, Matrix.transpose_fromCols, Matrix.transpose_fromCols, Matrix.transpose_neg,
      Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows]
    simp only [Matrix.neg_mul, Matrix.mul_one, Matrix.transpose_one,
      Matrix.mul_smul, I3, W, V]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hnoise_quad, witnessA3_mul_transpose]
  refine posDef_fin_three_of_quadratic ?_ fun v hv ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessAAt3, I3]
  · have hAA : witnessA3 - witnessA3 * I3 = 0 := by simp [I3]
    have hquad :
        v ⬝ᵥ (((1 / 4 : ℝ) • I3 -
            (witnessA3 - witnessA3 * I3) * ((1 / 4 : ℝ) • I3) * (witnessA3 - witnessA3 * I3)ᵀ -
            ((1 / 16 : ℝ) • I3 + (1 / 64 : ℝ) • witnessAAt3)) *ᵥ v) =
          ((v 0 - v 1) ^ 2 + (v 1 - v 2) ^ 2 +
            9 * v 0 ^ 2 + 8 * v 1 ^ 2 + 10 * v 2 ^ 2) / 64 := by
      rw [hAA]
      simp only [witnessAAt3, I3, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.sub_apply,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      ring
    rw [hquad]
    by_contra! hle
    have h01 : 0 ≤ (v 0 - v 1) ^ 2 := sq_nonneg _
    have h12 : 0 ≤ (v 1 - v 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ v 2 ^ 2 := sq_nonneg _
    have h0 : 0 ≤ v 0 ^ 2 := sq_nonneg _
    have h1 : 0 ≤ v 1 ^ 2 := sq_nonneg _
    have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv1 : v 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hv2 : v 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hv0; exact hv1; exact hv2])

/-- **Relative-degree-3 electromechanical chain joint co-design LMI witness**: for the 3-state
open-loop unstable discrete integrator chain `A = !![1, 1, 0; 0, 1, 1; 0, 0, 1]` modeling
single-area rotor-angle, frequency, and turbine-power integration (`¬ A.IsSchurStable`) with the
observer noise matrix `fromCols D B`, inverse noise covariance
`fromBlocks (fromBlocks W⁻¹ 0 0 W_p⁻¹) 0 0 V⁻¹`, and aligned closed-loop covariance tuple
`(W, W_p, V, V_p)`, all closed-loop controller, regulated-performance, and observer LMIs are
jointly strictly positive definite and both the closed-loop state matrix and the observer error
matrix are Schur stable. -/
theorem exists_relativeDegreeThree_jointCoDesign_witness :
    ∃ (A B C D C_z : Matrix (Fin 3) (Fin 3) ℝ)
      (X Y S U Q F L Z_bar : Matrix (Fin 3) (Fin 3) ℝ)
      (W V W_p V_p : Matrix (Fin 3) (Fin 3) ℝ)
      (Y_hat Z_hat E_bar : Matrix (Fin 3) (Fin 3) ℝ),
      let M_noise := Matrix.fromCols D B
      let W_inv := Matrix.fromBlocks (Matrix.fromBlocks W⁻¹ 0 0 W_p⁻¹) 0 0 V⁻¹
      ¬ A.IsSchurStable ∧ X.IsSymm ∧ Y.IsSymm ∧
      W.PosDef ∧ V.PosDef ∧ W_p.PosDef ∧ V_p.PosDef ∧
      IsUnit S ∧ IsUnit U ∧ Y * X + S * U = 1 ∧ Y_hat.PosDef ∧ W_inv.PosDef ∧
      (Dynamics.closedLoopGainLMI A B C D X Y Q F L W W_p V V_p).PosDef ∧
      (Dynamics.closedLoopPerfLMI Z_bar C_z X Y).PosDef ∧
      (Dynamics.observerLMI A C M_noise Y_hat Z_hat W_inv).PosDef ∧
      (Matrix.fromBlocks E_bar 1 1 Y_hat).PosDef ∧
      (Dynamics.closedLoopAugA A B C
        (S⁻¹ * (Q - Y * A * X - F * C * X - Y * B * L) * U⁻¹)
        (S⁻¹ * F) (L * U⁻¹)).IsSchurStable ∧
      (A - (Y_hat⁻¹ * Z_hat) * C).IsSchurStable := by
  let I3 : Matrix (Fin 3) (Fin 3) ℝ := 1
  let X := (4 : ℝ) • I3
  let U := (-(15 / 4 : ℝ)) • I3
  let F := (-4 : ℝ) • witnessA3
  let Z_bar := (5 : ℝ) • I3
  let W := (1 / 32 : ℝ) • I3
  let V := (1 / 64 : ℝ) • I3
  let Z_hat := (4 : ℝ) • witnessA3
  let M_noise := Matrix.fromCols I3 I3
  let W_inv := Matrix.fromBlocks (Matrix.fromBlocks W⁻¹ 0 0 W⁻¹) 0 0 V⁻¹
  have hX_symm : X.IsSymm := by simp [X, I3, Matrix.IsSymm]
  have hW_pos : W.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hV_pos : V.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hX_pos : X.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hU_pos : ((15 / 4 : ℝ) • I3).PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hU_unit : IsUnit U := by
    rw [show U = -((15 / 4 : ℝ) • I3) by simp [U, neg_smul]]
    exact hU_pos.isUnit.neg
  have hXX : X * X + X * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, U, I3] <;> norm_num
  have hWinv_pos : W_inv.PosDef := by
    have hzero3 : (0 : Matrix (Fin 3) (Fin 3) ℝ) = (0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ :=
      Matrix.transpose_zero.symm
    have hzero6 :
        (0 : Matrix (Fin 3) (Fin 3 ⊕ Fin 3) ℝ) = (0 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3) ℝ)ᵀ :=
      Matrix.transpose_zero.symm
    have h11 : (Matrix.fromBlocks W⁻¹ (0 : Matrix (Fin 3) (Fin 3) ℝ) 0 W⁻¹).PosDef := by
      nth_rw 2 [hzero3]
      rw [Matrix.PosDef.fromBlocks₂₂_posDef W⁻¹ 0 hW_pos.inv]
      simpa using hW_pos.inv
    change (Matrix.fromBlocks (Matrix.fromBlocks W⁻¹ 0 0 W⁻¹) 0 0 V⁻¹).PosDef
    rw [hzero6, Matrix.PosDef.fromBlocks₂₂_posDef _ 0 hV_pos.inv]
    simpa using h11
  have hXinv_eq : X⁻¹ = (1 / 4 : ℝ) • I3 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, I3]
  have hX_hat : (Matrix.fromBlocks X 1 1 X).PosDef := by
    nth_rw 2 [← Matrix.transpose_one (α := ℝ) (n := Fin 3)]
    rw [Matrix.PosDef.fromBlocks₂₂_posDef X 1 hX_pos, hXinv_eq,
      show X - 1 * ((1 / 4 : ℝ) • I3) * 1ᵀ = (15 / 4 : ℝ) • I3 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [X, I3]; all_goals norm_num]
    exact hU_pos
  have hgain : (Dynamics.closedLoopGainLMI witnessA3 I3 I3 I3 X X 0 F F W W V V).PosDef :=
    witnessGain_posDef
  have hgain_iff := (Dynamics.closedLoopGainLMI_posDef_iff_lyapunov
    witnessA3 I3 I3 I3 X X X U 0 F F W W V V
    hX_symm hX_symm hW_pos hW_pos hV_pos hV_pos hX_pos.isUnit hU_unit hXX).mp hgain
  have hperf : (Dynamics.closedLoopPerfLMI Z_bar I3 X X).PosDef := by
    rw [Dynamics.closedLoopPerfLMI_posDef_iff_sub_and_fromBlocks Z_bar I3 X X hX_symm]
    refine ⟨?_, hX_hat⟩
    rw [show Z_bar - I3 * X * I3ᵀ = I3 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z_bar, X, I3] <;> norm_num]
    exact Matrix.PosDef.one
  have hobs : (Dynamics.observerLMI witnessA3 I3 M_noise X Z_hat W_inv).PosDef :=
    witnessObs_posDef
  have herr : (Matrix.fromBlocks I3 1 1 X).PosDef := by
    rw [Dynamics.observerErrorBoundLMI_posDef_iff I3 X hX_pos, hXinv_eq]
    nth_rw 1 [← one_smul ℝ I3]
    rw [← sub_smul, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num]
    exact Matrix.PosDef.one.smul (by norm_num)
  have hcl_stab :
      (Dynamics.closedLoopAugA witnessA3 I3 I3
        (X⁻¹ * (0 - X * witnessA3 * X - F * I3 * X - X * I3 * F) * U⁻¹)
        (X⁻¹ * F) (F * U⁻¹)).IsSchurStable :=
    Dynamics.isSchurStable_closedLoopAugA_of_lyapunov hgain_iff.2
      (Dynamics.posDef_closedLoopNoiseCov hW_pos hW_pos hV_pos hV_pos).posSemidef hgain_iff.1
  have hobs_stab : (witnessA3 - (X⁻¹ * Z_hat) * I3).IsSchurStable := by
    have hZ : Z_hat = X * witnessA3 := by simp [Z_hat, X, I3]
    rw [hZ, hXinv_eq, show (1 / 4 : ℝ) • I3 * (X * witnessA3) = witnessA3 by
      dsimp [X, I3]
      simp only [Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      norm_num]
    exact Dynamics.isSchurStable_sub_mul_of_observerLMI
      witnessA3 I3 M_noise X Z_hat witnessA3 W_inv hX_pos hWinv_pos hZ hobs
  exact ⟨witnessA3, I3, I3, I3, I3, X, X, X, U, 0, F, F, Z_bar, W, V, W, V, X, Z_hat, I3,
    not_isSchurStable_witnessA3, hX_symm, hX_symm, hW_pos, hV_pos, hW_pos, hV_pos,
    hX_pos.isUnit, hU_unit, hXX, hX_pos, hWinv_pos, hgain, hperf, hobs, herr, hcl_stab, hobs_stab⟩

end JointCoDesignWitnesses

end Papers.arxiv_2403_08065
