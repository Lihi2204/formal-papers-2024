module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Klein, Benjamin Sanderse, Pedro
   Costa, Rene Pecnik, Ruud Henkes, "Entropy-Stable Model Reduction of One-Dimensional
   Hyperbolic Systems using Rational Quadratic Manifolds", arXiv:2407.12627v1,
   https://arxiv.org/abs/2407.12627v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12627.BurgersShallowWater
public import Papers.arxiv_2407_12627.CompressibleEuler
public import Papers.arxiv_2407_12627.ManifoldROM
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Order.Interval.Set.UnorderedInterval

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Formalization Notes Counterexamples and Segment-MVT Companion for `arXiv:2407.12627v1`

This module formalizes genuine-carrier counterexamples to two errata present in the compiled
source of Klein, Sanderse, Costa, Pecnik, and Henkes (`arXiv:2407.12627v1`), proved under
standard Lean axioms:

1. **Erratum 1 (`sections/Experiments.tex`, lines 344–346)**:
   The displayed inverse entropy-variable formula `eulerInverseSource` for the 1D compressible
   Euler equations contains two sign errors (`- [η₀ - (1/2) η₁² / η₂]` in the exponential and
   `-η₁` in the momentum component). At `γ = 7 / 5` and `u = ![1, 1, 3]`, the repaired map
   `eulerInverse` recovers `u`, whereas `eulerInverseSource` fails both left- and right-inverse
   identities (and in general negates the velocity ratio `u₁ / p` whenever `1 < γ` and `η₂ < 0`).
2. **Erratum 2 (`sections/ROM.tex`, lines 120–124)**:
   To bound `‖u_r - ũ_r‖_{Ω_h}`, the source writes a single-point vector mean-value equality
   `u_r - u(J J† η_r) = (∂u/∂η)(θ) (I - J J†) η_r` with `θ_i ∈ [(u_r)_i, (ũ_r)_i]` and
   substitutes `(∂u/∂η)(θ) = (∂²s/∂u²)⁻¹(θ)` at the same `θ`. On the genuine 1D shallow water
   system with `g = 3`, `N = 2` cells, `Δx = ![1, 1]`, `r = 1`,
   `J (k, i) 0 = ![![1, 5], ![2, 0]]`, and `η_r (k, i) = ![![1, 1], ![0, 1]]`, every standing
   hypothesis holds while all single-point vector MVT interpretations fail simultaneously:
   `(∂²s/∂u²)⁻¹(θ)` on the `u`-box and `u`-segment, `(∂u/∂η)(θ)` on the `u`-box and `u`-segment,
   and `(∂u/∂η)(θ)` on the `η`-box and `η`-segment. A positive companion theorem confirms that the
   target weighted-norm inequality holds unconditionally via the segment mean-value theorem.
-/

public section

namespace Papers.arxiv_2407_12627

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

/-! ### 1. Erratum 1: Compressible Euler Inverse Entropy-Variable Formula -/

/-- Verbatim inverse entropy-variable formula displayed in `Experiments.tex` (lines 344–346),
containing two sign errors relative to `eulerInverse`. -/
noncomputable def eulerInverseSource (γ : ℝ) (η : Fin 3 → ℝ) : Fin 3 → ℝ :=
  Real.exp (γ / (1 - γ) - (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) •
    ![(-η 2) ^ (1 / (1 - γ)),
      -η 1 * (-η 2) ^ (γ / (1 - γ)),
      ((2⁻¹ : ℝ) * (η 1) ^ 2 - η 2 / (γ - 1)) * (-η 2) ^ ((2 * γ - 1) / (1 - γ))]

/-- Definitional equation for `eulerInverseSource`. -/
theorem eulerInverseSource_def (γ : ℝ) :
    eulerInverseSource γ = fun η ↦
      Real.exp (γ / (1 - γ) - (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) •
        ![(-η 2) ^ (1 / (1 - γ)),
          -η 1 * (-η 2) ^ (γ / (1 - γ)),
          ((2⁻¹ : ℝ) * (η 1) ^ 2 - η 2 / (γ - 1)) * (-η 2) ^ ((2 * γ - 1) / (1 - γ))] := by rfl

/-- Density (0th) component of `eulerInverseSource`. -/
@[simp] theorem eulerInverseSource_apply_zero (γ : ℝ) (η : Fin 3 → ℝ) :
    eulerInverseSource γ η 0 =
      Real.exp (γ / (1 - γ) - (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) *
        (-η 2) ^ (1 / (1 - γ)) := by rfl

/-- Momentum (1st) component of `eulerInverseSource`. -/
@[simp] theorem eulerInverseSource_apply_one (γ : ℝ) (η : Fin 3 → ℝ) :
    eulerInverseSource γ η 1 =
      Real.exp (γ / (1 - γ) - (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) *
        (-η 1 * (-η 2) ^ (γ / (1 - γ))) := by rfl

/-- Energy (2nd) component of `eulerInverseSource`. -/
@[simp] theorem eulerInverseSource_apply_two (γ : ℝ) (η : Fin 3 → ℝ) :
    eulerInverseSource γ η 2 =
      Real.exp (γ / (1 - γ) - (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2)) *
        (((2⁻¹ : ℝ) * (η 1) ^ 2 - η 2 / (γ - 1)) * (-η 2) ^ ((2 * γ - 1) / (1 - γ))) := by rfl

/-- Exact relation between `eulerInverseSource` and the repaired `eulerInverse`: both sign errors
correspond to evaluating `eulerInverse` at `![(η 1) ^ 2 / η 2 - η 0, -η 1, η 2]`. -/
theorem eulerInverseSource_eq_eulerInverse (γ : ℝ) (η : Fin 3 → ℝ) :
    eulerInverseSource γ η = eulerInverse γ ![(η 1) ^ 2 / η 2 - η 0, -η 1, η 2] := by
  have hexp : γ / (1 - γ) - (η 0 - (2⁻¹ : ℝ) * (η 1) ^ 2 / η 2) =
      γ / (1 - γ) + (((η 1) ^ 2 / η 2 - η 0) - (2⁻¹ : ℝ) * (-η 1) ^ 2 / η 2) := by
    rw [neg_sq]; ring
  ext i; fin_cases i
  · simp [hexp]
  · simp [hexp]
  · simp [hexp]

/-- Whenever `1 < γ` and `η 2 < 0`, `eulerInverseSource γ η` still lies in `eulerDomain γ`. -/
theorem eulerInverseSource_mem_domain {γ : ℝ} (hγ : 1 < γ) {η : Fin 3 → ℝ} (hη : η 2 < 0) :
    eulerInverseSource γ η ∈ eulerDomain γ := by
  rw [eulerInverseSource_eq_eulerInverse]
  exact eulerInverse_mem_domain hγ (by simpa using hη)

/-- Exact evaluation `eulerEntropyVar γ (eulerInverseSource γ η)` for `1 < γ` and `η 2 < 0`,
exhibiting the flipped sign in component `1` and shifted component `0`. -/
theorem eulerEntropyVar_eulerInverseSource {γ : ℝ} (hγ : 1 < γ) {η : Fin 3 → ℝ} (hη : η 2 < 0) :
    eulerEntropyVar γ (eulerInverseSource γ η) = ![(η 1) ^ 2 / η 2 - η 0, -η 1, η 2] := by
  rw [eulerInverseSource_eq_eulerInverse]
  exact eulerEntropyVar_eulerInverse hγ (by simpa using hη)

/-- General right-inverse failure of `eulerInverseSource`: for any `1 < γ` and any `η` with
`η 2 < 0` and `η 1 ≠ 0`, `eulerEntropyVar γ (eulerInverseSource γ η) ≠ η`. -/
theorem eulerEntropyVar_eulerInverseSource_ne {γ : ℝ} (hγ : 1 < γ) {η : Fin 3 → ℝ}
    (hη2 : η 2 < 0) (hη1 : η 1 ≠ 0) : eulerEntropyVar γ (eulerInverseSource γ η) ≠ η := by
  intro heq
  have h1 := congrFun heq 1
  rw [eulerEntropyVar_eulerInverseSource hγ hη2] at h1
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
  exact hη1 (by linarith)

/-- Witness pressure evaluation: `eulerPressure (7 / 5) ![1, 1, 3] = 1`. -/
theorem eulerPressure_witness : eulerPressure (7 / 5) ![1, 1, 3] = 1 := by
  rw [eulerPressure_apply]
  norm_num

/-- Witness state `![1, 1, 3]` belongs to `eulerDomain (7 / 5)`. -/
theorem eulerDomain_witness : ![1, 1, (3 : ℝ)] ∈ eulerDomain (7 / 5) := by
  rw [mem_eulerDomain_iff, eulerPressure_witness]
  norm_num

/-- Witness entropy variables: `eulerEntropyVar (7 / 5) ![1, 1, 3] = ![3, 1, -1]`. -/
theorem eulerEntropyVar_witness : eulerEntropyVar (7 / 5) ![1, 1, 3] = ![3, 1, -1] := by
  have hspec : eulerSpecificEntropy (7 / 5) ![1, 1, 3] = 0 := by
    rw [eulerSpecificEntropy_apply, eulerPressure_witness]
    simp [Real.one_rpow]
  ext i; fin_cases i
  · rw [Fin.zero_eta, eulerEntropyVar_apply_zero, hspec, eulerPressure_witness]; norm_num
  · rw [Fin.mk_one, eulerEntropyVar_apply_one, eulerPressure_witness]; norm_num
  · change eulerEntropyVar (7 / 5) ![1, 1, 3] 2 = ![3, 1, (-1 : ℝ)] 2
    rw [eulerEntropyVar_apply_two, eulerPressure_witness]; norm_num

/-- Repaired inverse map `eulerInverse` recovers `![1, 1, 3]` at `γ = 7 / 5`. -/
theorem eulerInverse_witness :
    eulerInverse (7 / 5) (eulerEntropyVar (7 / 5) ![1, 1, 3]) = ![1, 1, 3] :=
  eulerInverse_eulerEntropyVar (by norm_num) eulerDomain_witness

/-- Explicit evaluation of `eulerInverseSource (7 / 5) ![3, 1, -1]`. -/
theorem eulerInverseSource_witness_eq :
    eulerInverseSource (7 / 5) ![3, 1, -1] =
      ![Real.exp (-7), -Real.exp (-7), 3 * Real.exp (-7)] := by
  have h0 : (![3, 1, (-1 : ℝ)] : Fin 3 → ℝ) 0 = 3 := rfl
  have h1 : (![3, 1, (-1 : ℝ)] : Fin 3 → ℝ) 1 = 1 := rfl
  have h2 : (![3, 1, (-1 : ℝ)] : Fin 3 → ℝ) 2 = -1 := rfl
  have hexp : (7 / 5 : ℝ) / (1 - 7 / 5) - (3 - (2⁻¹ : ℝ) * 1 ^ 2 / (-1)) = -7 := by norm_num
  ext i; fin_cases i
  · change eulerInverseSource (7 / 5) ![3, 1, -1] 0 =
      ![Real.exp (-7), -Real.exp (-7), 3 * Real.exp (-7)] 0
    rw [eulerInverseSource_apply_zero, h0, h1, h2, hexp]; norm_num
  · change eulerInverseSource (7 / 5) ![3, 1, -1] 1 =
      ![Real.exp (-7), -Real.exp (-7), 3 * Real.exp (-7)] 1
    rw [eulerInverseSource_apply_one, h0, h1, h2, hexp]; norm_num
  · change eulerInverseSource (7 / 5) ![3, 1, -1] 2 =
      ![Real.exp (-7), -Real.exp (-7), 3 * Real.exp (-7)] 2
    rw [eulerInverseSource_apply_two, h0, h1, h2, hexp]; norm_num; ring_nf

/-- Component 0 mismatch of `eulerInverseSource` on the Euler witness: `Real.exp (-7) ≠ 1`. -/
theorem eulerInverseSource_witness_zero :
    eulerInverseSource (7 / 5) (eulerEntropyVar (7 / 5) ![1, 1, 3]) 0 = Real.exp (-7) ∧
      Real.exp (-7) ≠ 1 := by
  rw [eulerEntropyVar_witness, eulerInverseSource_witness_eq]
  refine ⟨rfl, ?_⟩
  exact ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Component 1 sign flip of `eulerInverseSource` on the Euler witness: `-Real.exp (-7) < 0`
versus `u 1 = 1 > 0`. -/
theorem eulerInverseSource_witness_one :
    eulerInverseSource (7 / 5) (eulerEntropyVar (7 / 5) ![1, 1, 3]) 1 = -Real.exp (-7) ∧
      eulerInverseSource (7 / 5) (eulerEntropyVar (7 / 5) ![1, 1, 3]) 1 < 0 ∧
      0 < (![1, 1, (3 : ℝ)] : Fin 3 → ℝ) 1 := by
  rw [eulerEntropyVar_witness, eulerInverseSource_witness_eq]
  refine ⟨rfl, ?_, by norm_num⟩
  simp [Real.exp_pos]

/-- Failure of `eulerInverseSource` as a left inverse at `γ = 7 / 5` and `u = ![1, 1, 3]`. -/
theorem eulerInverseSource_ne_left_inverse :
    eulerInverseSource (7 / 5) (eulerEntropyVar (7 / 5) ![1, 1, 3]) ≠ ![1, 1, 3] := by
  intro heq
  have h1 := congrFun heq 1
  obtain ⟨_, hneg, hpos⟩ := eulerInverseSource_witness_one
  rw [h1] at hneg
  linarith

/-- Right-inverse failure of `eulerInverseSource` at `γ = 7 / 5` and `η = ![3, 1, -1]`. -/
theorem eulerEntropyVar_eulerInverseSource_witness :
    eulerEntropyVar (7 / 5) (eulerInverseSource (7 / 5) ![3, 1, -1]) = ![-4, -1, -1] := by
  rw [eulerEntropyVar_eulerInverseSource (by norm_num) (by norm_num)]
  ext i; fin_cases i <;> norm_num

/-- Explicit inequality showing `eulerInverseSource` fails the right-inverse property at
`γ = 7 / 5` and `η = ![3, 1, -1]`. -/
theorem eulerEntropyVar_eulerInverseSource_ne_right_inverse :
    eulerEntropyVar (7 / 5) (eulerInverseSource (7 / 5) ![3, 1, -1]) ≠ ![3, 1, -1] :=
  eulerEntropyVar_eulerInverseSource_ne (by norm_num) (by norm_num) (by norm_num)

/-! ### 2. Block-Diagonal Shallow Water Operators and Positive Segment-MVT Companion -/

/-- Block-diagonal grid inverse Jacobian `∂u_h/∂η_h` for 1D shallow water on `N` cells. -/
noncomputable def gridInverseJacobian {N : ℕ} (g : ℝ) (θ : Fin 2 × Fin N → ℝ) :
    Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ :=
  fun p q ↦ if p.2 = q.2 then shallowWaterInverseJacobian g (cellState θ p.2) p.1 q.1 else 0

/-- Definitional equation for `gridInverseJacobian`. -/
theorem gridInverseJacobian_def {N : ℕ} (g : ℝ) (θ : Fin 2 × Fin N → ℝ) :
    gridInverseJacobian g θ = fun p q ↦
      if p.2 = q.2 then shallowWaterInverseJacobian g (cellState θ p.2) p.1 q.1 else 0 := by rfl

/-- Entrywise evaluation of `gridInverseJacobian`. -/
@[simp] theorem gridInverseJacobian_apply {N : ℕ} (g : ℝ) (θ : Fin 2 × Fin N → ℝ)
    (p q : Fin 2 × Fin N) :
    gridInverseJacobian g θ p q =
      if p.2 = q.2 then shallowWaterInverseJacobian g (cellState θ p.2) p.1 q.1 else 0 := by rfl

private theorem blockDiag_mulVec_apply {N : ℕ} (B : Fin N → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 2 × Fin N → ℝ) (k : Fin 2) (i : Fin N) :
    ((Matrix.of fun p q : Fin 2 × Fin N ↦ if p.2 = q.2 then B p.2 p.1 q.1 else 0) *ᵥ v)
      (k, i) = (B i *ᵥ cellState v i) k := by
  simp only [Matrix.mulVec, Matrix.of_apply, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [ite_mul, Finset.sum_ite_eq, cellState_apply]

/-- Matrix-vector action of `gridInverseJacobian` reduces cellwise to
`shallowWaterInverseJacobian`. -/
@[simp] theorem gridInverseJacobian_mulVec_apply {N : ℕ} (g : ℝ) (θ v : Fin 2 × Fin N → ℝ)
    (k : Fin 2) (i : Fin N) :
    (gridInverseJacobian g θ *ᵥ v) (k, i) =
      (shallowWaterInverseJacobian g (cellState θ i) *ᵥ cellState v i) k :=
  blockDiag_mulVec_apply (fun j ↦ shallowWaterInverseJacobian g (cellState θ j)) v k i

/-- Cell-state view of `gridInverseJacobian g θ *ᵥ v`. -/
theorem cellState_gridInverseJacobian_mulVec {N : ℕ} (g : ℝ) (θ v : Fin 2 × Fin N → ℝ)
    (i : Fin N) :
    cellState (gridInverseJacobian g θ *ᵥ v) i =
      shallowWaterInverseJacobian g (cellState θ i) *ᵥ cellState v i :=
  funext fun k ↦ by rw [cellState_apply, gridInverseJacobian_mulVec_apply]

/-- Block-diagonal grid inverse entropy Hessian `(∂²s/∂u²)⁻¹` for 1D shallow water on
`N` cells. -/
noncomputable def gridInvEntropyHessian {N : ℕ} (g : ℝ) (θ : Fin 2 × Fin N → ℝ) :
    Matrix (Fin 2 × Fin N) (Fin 2 × Fin N) ℝ :=
  fun p q ↦ if p.2 = q.2 then (shallowWaterEntropyHessian g (cellState θ p.2))⁻¹ p.1 q.1 else 0

/-- Definitional equation for `gridInvEntropyHessian`. -/
theorem gridInvEntropyHessian_def {N : ℕ} (g : ℝ) (θ : Fin 2 × Fin N → ℝ) :
    gridInvEntropyHessian g θ = fun p q ↦
      if p.2 = q.2 then (shallowWaterEntropyHessian g (cellState θ p.2))⁻¹ p.1 q.1 else 0 := by
  rfl

/-- Entrywise evaluation of `gridInvEntropyHessian`. -/
@[simp] theorem gridInvEntropyHessian_apply {N : ℕ} (g : ℝ) (θ : Fin 2 × Fin N → ℝ)
    (p q : Fin 2 × Fin N) :
    gridInvEntropyHessian g θ p q =
      if p.2 = q.2 then (shallowWaterEntropyHessian g (cellState θ p.2))⁻¹ p.1 q.1 else 0 := by
  rfl

/-- Matrix-vector action of `gridInvEntropyHessian` reduces cellwise to
`(shallowWaterEntropyHessian g (cellState θ i))⁻¹`. -/
@[simp] theorem gridInvEntropyHessian_mulVec_apply {N : ℕ} (g : ℝ) (θ v : Fin 2 × Fin N → ℝ)
    (k : Fin 2) (i : Fin N) :
    (gridInvEntropyHessian g θ *ᵥ v) (k, i) =
      ((shallowWaterEntropyHessian g (cellState θ i))⁻¹ *ᵥ cellState v i) k :=
  blockDiag_mulVec_apply (fun j ↦ (shallowWaterEntropyHessian g (cellState θ j))⁻¹) v k i

/-- Cell-state view of `gridInvEntropyHessian g θ *ᵥ v`. -/
theorem cellState_gridInvEntropyHessian_mulVec {N : ℕ} (g : ℝ) (θ v : Fin 2 × Fin N → ℝ)
    (i : Fin N) :
    cellState (gridInvEntropyHessian g θ *ᵥ v) i =
      (shallowWaterEntropyHessian g (cellState θ i))⁻¹ *ᵥ cellState v i :=
  funext fun k ↦ by rw [cellState_apply, gridInvEntropyHessian_mulVec_apply]

/-- On `shallowWaterDomain^N` with `0 < g`, `gridInvEntropyHessian g θ` equals
`gridInverseJacobian g (gridEntropyVars (shallowWaterEntropyVar g) θ)`. -/
theorem gridInvEntropyHessian_eq_gridInverseJacobian {N : ℕ} {g : ℝ} (hg : 0 < g)
    {θ : Fin 2 × Fin N → ℝ} (hθ : ∀ i : Fin N, cellState θ i ∈ shallowWaterDomain) :
    gridInvEntropyHessian g θ =
      gridInverseJacobian g (gridEntropyVars (shallowWaterEntropyVar g) θ) := by
  ext p q
  simp only [gridInvEntropyHessian_apply, gridInverseJacobian_apply]
  split_ifs with hpq
  · have hinv : (shallowWaterEntropyHessian g (cellState θ p.2))⁻¹ =
        shallowWaterInverseJacobian g (shallowWaterEntropyVar g (cellState θ p.2)) :=
      Matrix.inv_eq_left_inv (shallowWaterInverseJacobian_mul_hessian hg (hθ p.2))
    have hcell : cellState (gridEntropyVars (shallowWaterEntropyVar g) θ) p.2 =
        shallowWaterEntropyVar g (cellState θ p.2) :=
      funext fun k ↦ by rw [cellState_apply, gridEntropyVars_apply]
    rw [hcell, hinv]
  · rfl

/-- Fréchet differentiability of the gridwise shallow-water inverse map
`gridEntropyVars (shallowWaterInverse g)` with derivative `gridInverseJacobian g θ`. -/
theorem hasFDerivAt_gridShallowWaterInverse {N : ℕ} {g : ℝ} (hg : 0 < g)
    (θ : Fin 2 × Fin N → ℝ) :
    HasFDerivAt (gridEntropyVars (shallowWaterInverse g))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (gridInverseJacobian g θ))) θ := by
  let cellCLM : Fin N → (Fin 2 × Fin N → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun i ↦
    ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × Fin N ↦ ℝ) (k, i)
  have hcell_eq : ∀ (i : Fin N) (w : Fin 2 × Fin N → ℝ), cellCLM i w = cellState w i :=
    fun _ _ ↦ funext fun _ ↦ by simp [cellCLM, cellState_apply]
  have heq : gridEntropyVars (shallowWaterInverse g) =
      fun w p ↦ shallowWaterInverse g (cellCLM p.2 w) p.1 :=
    funext fun w ↦ funext fun p ↦ by rw [gridEntropyVars_apply, hcell_eq]
  rw [heq, hasFDerivAt_pi']
  intro p
  have hcomp : HasFDerivAt (fun w ↦ shallowWaterInverse g (cellCLM p.2 w))
      ((LinearMap.toContinuousLinearMap
          (Matrix.toLin' (shallowWaterInverseJacobian g (cellCLM p.2 θ)))).comp
        (cellCLM p.2)) θ :=
    (hasFDerivAt_shallowWaterInverse hg (cellCLM p.2 θ)).comp θ (cellCLM p.2).hasFDerivAt
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) p.1).hasFDerivAt.comp
    θ hcomp
  refine hproj.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, hcell_eq]
  exact (gridInverseJacobian_mulVec_apply g θ v p.1 p.2).symm

/-- Positive segment-MVT companion theorem (`ROM.tex`, lines 120–124): although single-point
vector MVT equality fails, the `Ω_h`-weighted projection error bound holds unconditionally via
segment MVT for `gridEntropyVars (shallowWaterInverse g)`. -/
theorem weightedNorm_gridShallowWaterInverse_sub_le {N r : ℕ} {g C : ℝ} {Δx : Fin N → ℝ}
    (hg : 0 < g) (hΔx : ∀ i : Fin N, 0 < Δx i) (J : Matrix (Fin 2 × Fin N) (Fin r) ℝ)
    (η_r : Fin 2 × Fin N → ℝ)
    (hBound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Matrix.singleMetricStretching (omegaSqrt 2 Δx)
        (gridInverseJacobian g ((1 - t) • ((J * omegaDagger Δx J) *ᵥ η_r) + t • η_r)) ≤ C) :
    let ηTilde := (J * omegaDagger Δx J) *ᵥ η_r
    let u_r := gridEntropyVars (shallowWaterInverse g) η_r
    let uTilde := gridEntropyVars (shallowWaterInverse g) ηTilde
    Matrix.weightedNorm (omegaH 2 Δx) (WithLp.toLp 2 (u_r - uTilde)) ≤
      C * Matrix.weightedNorm (omegaH 2 Δx)
        (WithLp.toLp 2 ((1 - J * omegaDagger Δx J) *ᵥ η_r)) := by
  intro ηTilde u_r uTilde
  have hΔx_nn : ∀ i : Fin N, 0 ≤ Δx i := fun i ↦ (hΔx i).le
  have hM : (omegaSqrt 2 Δx)ᵀ * omegaSqrt 2 Δx = omegaH 2 Δx :=
    omegaSqrt_transpose_mul_self 2 hΔx_nn
  have hA : IsUnit (omegaSqrt 2 Δx) := by
    rw [omegaSqrt_eq_diagonal]
    exact (Matrix.PosDef.diagonal fun p : Fin 2 × Fin N ↦ Real.sqrt_pos.mpr (hΔx p.2)).isUnit
  let γ : ℝ → Fin 2 × Fin N → ℝ := fun t ↦ (1 - t) • ηTilde + t • η_r
  let φ : ℝ → EuclideanSpace ℝ (Fin 2 × Fin N) := fun t ↦
    (omegaSqrt 2 Δx).toEuclideanLin
      (WithLp.toLp 2 (gridEntropyVars (shallowWaterInverse g) (γ t)))
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (η_r - ηTilde) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) • ηTilde) ((-1 : ℝ) • ηTilde) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const ηTilde
    have h2 : HasDerivAt (fun τ : ℝ ↦ τ • η_r) ((1 : ℝ) • η_r) t :=
      (hasDerivAt_id t).smul_const η_r
    convert h1.add h2 using 1
    ext p; simp; ring
  have htoLp_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ ↦ WithLp.toLp 2 (gridEntropyVars (shallowWaterInverse g) (γ τ)))
        (WithLp.toLp 2 (gridInverseJacobian g (γ t) *ᵥ (η_r - ηTilde))) t := fun t ↦ by
    let e : (Fin 2 × Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin N) :=
      (EuclideanSpace.equiv (Fin 2 × Fin N) ℝ).symm.toContinuousLinearMap
    have hinv := ((hasFDerivAt_gridShallowWaterInverse hg (γ t)).comp_hasDerivAt t (hγ_deriv t))
    exact e.hasFDerivAt.comp_hasDerivAt t hinv
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ ((omegaSqrt 2 Δx).toEuclideanLin
        (WithLp.toLp 2 (gridInverseJacobian g (γ t) *ᵥ (η_r - ηTilde)))) t := fun t ↦
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (omegaSqrt 2 Δx)).hasFDerivAt.comp_hasDerivAt t
      (htoLp_deriv t)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt
  have hφ_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖(omegaSqrt 2 Δx).toEuclideanLin
        (WithLp.toLp 2 (gridInverseJacobian g (γ t) *ᵥ (η_r - ηTilde)))‖ ≤
        C * Matrix.weightedNorm (omegaH 2 Δx) (WithLp.toLp 2 (η_r - ηTilde)) := by
    intro t ht
    have hstretch := Matrix.weightedNorm_toEuclideanLin_le_stretchingFactor_mul hM hM hA
      (gridInverseJacobian g (γ t)) (WithLp.toLp 2 (η_r - ηTilde))
    rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hM, Matrix.stretchingFactor_self] at hstretch
    have heq : (gridInverseJacobian g (γ t)).toEuclideanLin (WithLp.toLp 2 (η_r - ηTilde)) =
        WithLp.toLp 2 (gridInverseJacobian g (γ t) *ᵥ (η_r - ηTilde)) := rfl
    rw [heq] at hstretch
    exact hstretch.trans (mul_le_mul_of_nonneg_right
      (hBound t (Set.Ico_subset_Icc_self ht)) (Matrix.weightedNorm_nonneg _ _))
  have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hφ_cont
    (fun t ht ↦ (hφ_deriv t).hasDerivWithinAt) hφ_bound 1 (Set.right_mem_Icc.mpr zero_le_one)
  have hφ_sub : φ 1 - φ 0 = (omegaSqrt 2 Δx).toEuclideanLin (WithLp.toLp 2 (u_r - uTilde)) := by
    have hγ1 : γ 1 = η_r := by ext p; simp [γ]
    have hγ0 : γ 0 = ηTilde := by ext p; simp [γ]
    simp only [φ, hγ1, hγ0, ← map_sub]
    rfl
  have hη_diff : η_r - ηTilde = (1 - J * omegaDagger Δx J) *ᵥ η_r := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [hφ_sub, sub_zero, mul_one, ← weightedNorm_omegaH_eq_norm_omegaSqrt 2 hΔx_nn] at hmvt
  rwa [← hη_diff]

/-- Inverse-Hessian form of `weightedNorm_gridShallowWaterInverse_sub_le` when `0 < g` and the
entire segment `(1 - t) • η̃_r + t • η_r` lies in `shallowWaterInverseDomain g`. -/
theorem weightedNorm_gridShallowWaterInverse_sub_le_invHessian {N r : ℕ} {g C : ℝ}
    {Δx : Fin N → ℝ} (hg : 0 < g) (hΔx : ∀ i : Fin N, 0 < Δx i)
    (J : Matrix (Fin 2 × Fin N) (Fin r) ℝ) (η_r : Fin 2 × Fin N → ℝ)
    (hdom : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin N,
      cellState ((1 - t) • ((J * omegaDagger Δx J) *ᵥ η_r) + t • η_r) i ∈
        shallowWaterInverseDomain g)
    (hBound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Matrix.singleMetricStretching (omegaSqrt 2 Δx)
        (gridInvEntropyHessian g
          (gridEntropyVars (shallowWaterInverse g)
            ((1 - t) • ((J * omegaDagger Δx J) *ᵥ η_r) + t • η_r))) ≤ C) :
    let ηTilde := (J * omegaDagger Δx J) *ᵥ η_r
    let u_r := gridEntropyVars (shallowWaterInverse g) η_r
    let uTilde := gridEntropyVars (shallowWaterInverse g) ηTilde
    Matrix.weightedNorm (omegaH 2 Δx) (WithLp.toLp 2 (u_r - uTilde)) ≤
      C * Matrix.weightedNorm (omegaH 2 Δx)
        (WithLp.toLp 2 ((1 - J * omegaDagger Δx J) *ᵥ η_r)) := by
  refine weightedNorm_gridShallowWaterInverse_sub_le hg hΔx J η_r fun t ht ↦ ?_
  set ηt := (1 - t) • ((J * omegaDagger Δx J) *ᵥ η_r) + t • η_r
  have hcell : ∀ i : Fin N,
      cellState (gridEntropyVars (shallowWaterInverse g) ηt) i =
        shallowWaterInverse g (cellState ηt i) := fun i ↦
    funext fun k ↦ by rw [cellState_apply, gridEntropyVars_apply]
  have hu_dom : ∀ i : Fin N,
      cellState (gridEntropyVars (shallowWaterInverse g) ηt) i ∈ shallowWaterDomain := fun i ↦ by
    rw [hcell i]
    exact shallowWaterInverse_mem_domain (hdom t ht i)
  have hη_eq : gridEntropyVars (shallowWaterEntropyVar g)
      (gridEntropyVars (shallowWaterInverse g) ηt) = ηt := by
    ext ⟨k, i⟩
    rw [gridEntropyVars_apply, hcell i,
      shallowWaterEntropyVar_shallowWaterInverse hg (hdom t ht i), cellState_apply]
  have hJ_eq := gridInvEntropyHessian_eq_gridInverseJacobian hg hu_dom
  rw [hη_eq] at hJ_eq
  simpa only [← hJ_eq] using hBound t ht

/-! ### 3. Erratum 2: Simultaneous Counterexample on 1D Shallow Water (`N = 2`) -/

/-- Cell widths `Δx = ![1, 1]` for the two-cell 1D shallow water witness. -/
def swWitnessDx : Fin 2 → ℝ := ![1, 1]

/-- Definitional equation for `swWitnessDx`. -/
theorem swWitnessDx_def : swWitnessDx = ![1, 1] := by rfl

/-- Coordinatewise evaluation of `swWitnessDx`. -/
@[simp] theorem swWitnessDx_apply (i : Fin 2) : swWitnessDx i = 1 := by
  fin_cases i <;> rfl

/-- Full-column-rank manifold Jacobian `J ∈ ℝ^{(2×2)×1}` with entries
`J (k, i) 0 = ![![1, 5], ![2, 0]] k i`. -/
def swWitnessJ : Matrix (Fin 2 × Fin 2) (Fin 1) ℝ :=
  Matrix.of fun p _ ↦ ![![1, 5], ![2, 0]] p.1 p.2

/-- Definitional equation for `swWitnessJ`. -/
theorem swWitnessJ_def :
    swWitnessJ = Matrix.of fun p _ ↦ ![![1, 5], ![2, 0]] p.1 p.2 := by rfl

/-- Cell 0, variable 0 entry of `swWitnessJ`. -/
@[simp] theorem swWitnessJ_apply_zero_zero : swWitnessJ (0, 0) 0 = 1 := by rfl

/-- Cell 0, variable 1 entry of `swWitnessJ`. -/
@[simp] theorem swWitnessJ_apply_one_zero : swWitnessJ (1, 0) 0 = 2 := by rfl

/-- Cell 1, variable 0 entry of `swWitnessJ`. -/
@[simp] theorem swWitnessJ_apply_zero_one : swWitnessJ (0, 1) 0 = 5 := by rfl

/-- Cell 1, variable 1 entry of `swWitnessJ`. -/
@[simp] theorem swWitnessJ_apply_one_one : swWitnessJ (1, 1) 0 = 0 := by rfl

/-- Reduced-manifold entropy variables `η_r` with cell 0 `[1, 0]` and cell 1 `[1, 1]`. -/
def swWitnessEta : Fin 2 × Fin 2 → ℝ := fun p ↦ ![![1, 1], ![0, 1]] p.1 p.2

/-- Definitional equation for `swWitnessEta`. -/
theorem swWitnessEta_def :
    swWitnessEta = fun p : Fin 2 × Fin 2 ↦ ![![1, 1], ![0, 1]] p.1 p.2 := by rfl

/-- Cell 0, variable 0 entry of `swWitnessEta`. -/
@[simp] theorem swWitnessEta_apply_zero_zero : swWitnessEta (0, 0) = 1 := by rfl

/-- Cell 0, variable 1 entry of `swWitnessEta`. -/
@[simp] theorem swWitnessEta_apply_one_zero : swWitnessEta (1, 0) = 0 := by rfl

/-- Cell 1, variable 0 entry of `swWitnessEta`. -/
@[simp] theorem swWitnessEta_apply_zero_one : swWitnessEta (0, 1) = 1 := by rfl

/-- Cell 1, variable 1 entry of `swWitnessEta`. -/
@[simp] theorem swWitnessEta_apply_one_one : swWitnessEta (1, 1) = 1 := by rfl

/-- Tangent-space projected entropy variables `η̃_r = (J J†) η_r`: cell 0 `[1/5, 2/5]` and
cell 1 `[1, 0]`. -/
noncomputable def swWitnessEtaTilde : Fin 2 × Fin 2 → ℝ :=
  fun p ↦ ![![(1 / 5 : ℝ), 1], ![2 / 5, 0]] p.1 p.2

/-- Definitional equation for `swWitnessEtaTilde`. -/
theorem swWitnessEtaTilde_def :
    swWitnessEtaTilde = fun p : Fin 2 × Fin 2 ↦ ![![(1 / 5 : ℝ), 1], ![2 / 5, 0]] p.1 p.2 := by
  rfl

/-- Cell 0, variable 0 entry of `swWitnessEtaTilde`. -/
@[simp] theorem swWitnessEtaTilde_apply_zero_zero : swWitnessEtaTilde (0, 0) = 1 / 5 := by rfl

/-- Cell 0, variable 1 entry of `swWitnessEtaTilde`. -/
@[simp] theorem swWitnessEtaTilde_apply_one_zero : swWitnessEtaTilde (1, 0) = 2 / 5 := by rfl

/-- Cell 1, variable 0 entry of `swWitnessEtaTilde`. -/
@[simp] theorem swWitnessEtaTilde_apply_zero_one : swWitnessEtaTilde (0, 1) = 1 := by rfl

/-- Cell 1, variable 1 entry of `swWitnessEtaTilde`. -/
@[simp] theorem swWitnessEtaTilde_apply_one_one : swWitnessEtaTilde (1, 1) = 0 := by rfl

/-- Conserved state `u_r = u(η_r)` at `g = 3`: cell 0 `[1/3, 0]` and cell 1 `[1/2, 1/2]`. -/
noncomputable def swWitnessU : Fin 2 × Fin 2 → ℝ :=
  fun p ↦ ![![(1 / 3 : ℝ), 1 / 2], ![0, 1 / 2]] p.1 p.2

/-- Definitional equation for `swWitnessU`. -/
theorem swWitnessU_def :
    swWitnessU = fun p : Fin 2 × Fin 2 ↦ ![![(1 / 3 : ℝ), 1 / 2], ![0, 1 / 2]] p.1 p.2 := by rfl

/-- Cell 0, variable 0 entry of `swWitnessU`. -/
@[simp] theorem swWitnessU_apply_zero_zero : swWitnessU (0, 0) = 1 / 3 := by rfl

/-- Cell 0, variable 1 entry of `swWitnessU`. -/
@[simp] theorem swWitnessU_apply_one_zero : swWitnessU (1, 0) = 0 := by rfl

/-- Cell 1, variable 0 entry of `swWitnessU`. -/
@[simp] theorem swWitnessU_apply_zero_one : swWitnessU (0, 1) = 1 / 2 := by rfl

/-- Cell 1, variable 1 entry of `swWitnessU`. -/
@[simp] theorem swWitnessU_apply_one_one : swWitnessU (1, 1) = 1 / 2 := by rfl

/-- Entropy-projected conserved state `ũ_r = u(η̃_r)` at `g = 3`: cell 0 `[7/75, 14/375]` and
cell 1 `[1/3, 0]`. -/
noncomputable def swWitnessUTilde : Fin 2 × Fin 2 → ℝ :=
  fun p ↦ ![![(7 / 75 : ℝ), 1 / 3], ![14 / 375, 0]] p.1 p.2

/-- Definitional equation for `swWitnessUTilde`. -/
theorem swWitnessUTilde_def :
    swWitnessUTilde =
      fun p : Fin 2 × Fin 2 ↦ ![![(7 / 75 : ℝ), 1 / 3], ![14 / 375, 0]] p.1 p.2 := by rfl

/-- Cell 0, variable 0 entry of `swWitnessUTilde`. -/
@[simp] theorem swWitnessUTilde_apply_zero_zero : swWitnessUTilde (0, 0) = 7 / 75 := by rfl

/-- Cell 0, variable 1 entry of `swWitnessUTilde`. -/
@[simp] theorem swWitnessUTilde_apply_one_zero : swWitnessUTilde (1, 0) = 14 / 375 := by rfl

/-- Cell 1, variable 0 entry of `swWitnessUTilde`. -/
@[simp] theorem swWitnessUTilde_apply_zero_one : swWitnessUTilde (0, 1) = 1 / 3 := by rfl

/-- Cell 1, variable 1 entry of `swWitnessUTilde`. -/
@[simp] theorem swWitnessUTilde_apply_one_one : swWitnessUTilde (1, 1) = 0 := by rfl

/-- Every cell width in `swWitnessDx` is strictly positive. -/
theorem swWitnessDx_pos (i : Fin 2) : 0 < swWitnessDx i := by
  simp

/-- `swWitnessJ.mulVec` is injective (full column rank). -/
theorem swWitnessJ_injective : Function.Injective swWitnessJ.mulVec := by
  intro c₁ c₂ h
  have h0 := congrFun h (0, 0)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, swWitnessJ_apply_zero_zero] at h0
  ext j
  rw [Fin.fin_one_eq_zero j]
  linarith

/-- Explicit weighted Gram matrix evaluation `Jᵀ Ω_h J = !![30]`. -/
theorem swWitnessGram_eq :
    swWitnessJᵀ * omegaH 2 swWitnessDx * swWitnessJ = Matrix.of (fun _ _ ↦ (30 : ℝ)) := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, Fintype.sum_prod_type]
  norm_num

/-- Exact tangent-space projection identity `(J J†) η_r = η̃_r` on the witness. -/
theorem swWitnessEtaTilde_eq :
    (swWitnessJ * omegaDagger swWitnessDx swWitnessJ) *ᵥ swWitnessEta = swWitnessEtaTilde := by
  have hgram_inv : (swWitnessJᵀ * omegaH 2 swWitnessDx * swWitnessJ)⁻¹ =
      Matrix.of (fun _ _ ↦ (30⁻¹ : ℝ)) := by
    rw [swWitnessGram_eq]
    refine Matrix.inv_eq_left_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  rw [omegaDagger_def]
  ext ⟨k, i⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
    Fin.sum_univ_two, hgram_inv, Matrix.of_apply, Matrix.transpose_apply, omegaH_apply]
  fin_cases k <;> fin_cases i <;> simp <;> norm_num

/-- Exact residual projection identity `η_r - η̃_r = (I - J J†) η_r` on the witness. -/
theorem swWitnessEta_sub_etaTilde_eq :
    swWitnessEta - swWitnessEtaTilde =
      (1 - swWitnessJ * omegaDagger swWitnessDx swWitnessJ) *ᵥ swWitnessEta := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, swWitnessEtaTilde_eq]

/-- `swWitnessU` lies cellwise in `shallowWaterDomain`. -/
theorem swWitnessU_mem_domain (i : Fin 2) : cellState swWitnessU i ∈ shallowWaterDomain := by
  fin_cases i <;> simp [mem_shallowWaterDomain_iff]

/-- `swWitnessUTilde` lies cellwise in `shallowWaterDomain`. -/
theorem swWitnessUTilde_mem_domain (i : Fin 2) :
    cellState swWitnessUTilde i ∈ shallowWaterDomain := by
  fin_cases i <;> simp [mem_shallowWaterDomain_iff]

/-- Forward entropy-variable relation `η_h(u_r) = η_r` on the shallow water witness at `g = 3`. -/
theorem swWitness_gridEntropyVars_u :
    gridEntropyVars (shallowWaterEntropyVar 3) swWitnessU = swWitnessEta := by
  ext ⟨k, i⟩
  fin_cases k <;> fin_cases i <;> simp [gridEntropyVars_apply, cellState_apply]
  norm_num

/-- Forward entropy-variable relation `η_h(ũ_r) = η̃_r` on the shallow water witness at
`g = 3`. -/
theorem swWitness_gridEntropyVars_uTilde :
    gridEntropyVars (shallowWaterEntropyVar 3) swWitnessUTilde = swWitnessEtaTilde := by
  ext ⟨k, i⟩
  fin_cases k <;> fin_cases i <;> simp [gridEntropyVars_apply, cellState_apply]
  all_goals norm_num

/-- Inverse map recovery `u(η_r) = u_r` on the shallow water witness at `g = 3`. -/
theorem swWitness_gridShallowWaterInverse_eta :
    gridEntropyVars (shallowWaterInverse 3) swWitnessEta = swWitnessU := by
  ext ⟨k, i⟩
  fin_cases k <;> fin_cases i <;> simp [gridEntropyVars_apply, cellState_apply]
  all_goals norm_num

/-- Inverse map recovery `u(η̃_r) = ũ_r` on the shallow water witness at `g = 3`. -/
theorem swWitness_gridShallowWaterInverse_etaTilde :
    gridEntropyVars (shallowWaterInverse 3) swWitnessEtaTilde = swWitnessUTilde := by
  ext ⟨k, i⟩
  fin_cases k <;> fin_cases i <;> simp [gridEntropyVars_apply, cellState_apply]
  all_goals norm_num

/-- Every point in the coordinatewise `u`-box `Set.uIcc (ũ_r p) (u_r p)` lies cellwise in
`shallowWaterDomain`. -/
theorem swWitness_uBox_mem_domain {θ : Fin 2 × Fin 2 → ℝ}
    (hθ : ∀ p, θ p ∈ Set.uIcc (swWitnessUTilde p) (swWitnessU p)) (i : Fin 2) :
    cellState θ i ∈ shallowWaterDomain := by
  rw [mem_shallowWaterDomain_iff, cellState_apply]
  fin_cases i
  · rw [Fin.zero_eta]
    have h := Set.mem_uIcc.mp (hθ (0, 0))
    simp only [swWitnessUTilde_apply_zero_zero, swWitnessU_apply_zero_zero] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  · rw [Fin.mk_one]
    have h := Set.mem_uIcc.mp (hθ (0, 1))
    simp only [swWitnessUTilde_apply_zero_one, swWitnessU_apply_zero_one] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

/-- Algebraic pinning in cell 0 for the inverse-Hessian MVT equation: any `θ` with
`cellState θ 0 ∈ shallowWaterDomain` satisfying
`gridInvEntropyHessian 3 θ *ᵥ (η_r - η̃_r) = u_r - ũ_r` has `θ (0, 0) = 16 / 75` and
`θ (1, 0) = 16 / 375`. -/
theorem swWitness_invHessian_cell0_sol {θ : Fin 2 × Fin 2 → ℝ}
    (hdom : cellState θ 0 ∈ shallowWaterDomain)
    (heq : gridInvEntropyHessian 3 θ *ᵥ (swWitnessEta - swWitnessEtaTilde) =
      swWitnessU - swWitnessUTilde) :
    θ (0, 0) = 16 / 75 ∧ θ (1, 0) = 16 / 375 := by
  have hunit : IsUnit (shallowWaterEntropyHessian 3 (cellState θ 0)) :=
    (posDef_shallowWaterEntropyHessian (by norm_num) hdom).isUnit
  have hcell : (shallowWaterEntropyHessian 3 (cellState θ 0))⁻¹ *ᵥ
      cellState (swWitnessEta - swWitnessEtaTilde) 0 =
      cellState (swWitnessU - swWitnessUTilde) 0 := by
    rw [← cellState_gridInvEntropyHessian_mulVec, heq]
  have hmul := congrArg (shallowWaterEntropyHessian 3 (cellState θ 0) *ᵥ ·) hcell
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
    Matrix.one_mulVec] at hmul
  have hr0 := congrFun hmul 0
  have hr1 := congrFun hmul 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    shallowWaterEntropyHessian_apply_zero_zero, shallowWaterEntropyHessian_apply_zero_one,
    shallowWaterEntropyHessian_apply_one_zero, shallowWaterEntropyHessian_apply_one_one,
    cellState_apply, Pi.sub_apply, swWitnessU_apply_zero_zero, swWitnessUTilde_apply_zero_zero,
    swWitnessU_apply_one_zero, swWitnessUTilde_apply_one_zero, swWitnessEta_apply_zero_zero,
    swWitnessEtaTilde_apply_zero_zero, swWitnessEta_apply_one_zero,
    swWitnessEtaTilde_apply_one_zero] at hr0 hr1
  have hh_pos : 0 < θ (0, 0) := by
    simpa only [cellState_apply] using (mem_shallowWaterDomain_iff _).mp hdom
  have hh_ne : θ (0, 0) ≠ 0 := hh_pos.ne'
  have hv_rel : θ (1, 0) / θ (0, 0) = 1 / 5 := by
    have hcomb : (3 + θ (1, 0) ^ 2 / θ (0, 0) ^ 3) * (1 / 3 - 7 / 75) +
        -(θ (1, 0)) / θ (0, 0) ^ 2 * (0 - 14 / 375) +
        (θ (1, 0) / θ (0, 0)) * (-(θ (1, 0)) / θ (0, 0) ^ 2 * (1 / 3 - 7 / 75) +
          (θ (0, 0))⁻¹ * (0 - 14 / 375)) = 1 - 1 / 5 + (θ (1, 0) / θ (0, 0)) * (0 - 2 / 5) := by
      rw [hr0, hr1]
    have hsimp : (3 + θ (1, 0) ^ 2 / θ (0, 0) ^ 3) * (1 / 3 - 7 / 75) +
        -(θ (1, 0)) / θ (0, 0) ^ 2 * (0 - 14 / 375) +
        (θ (1, 0) / θ (0, 0)) * (-(θ (1, 0)) / θ (0, 0) ^ 2 * (1 / 3 - 7 / 75) +
          (θ (0, 0))⁻¹ * (0 - 14 / 375)) = 18 / 25 := by
      field_simp; ring
    rw [hsimp] at hcomb
    linarith
  have hm_eq : θ (1, 0) = θ (0, 0) / 5 := by
    calc θ (1, 0) = θ (0, 0) * (θ (1, 0) / θ (0, 0)) := by field_simp
      _ = θ (0, 0) / 5 := by rw [hv_rel]; ring
  have hh_eq : θ (0, 0) = 16 / 75 := by
    rw [hm_eq] at hr1
    field_simp at hr1
    linarith
  refine ⟨hh_eq, ?_⟩
  rw [hm_eq, hh_eq]; norm_num

/-- Failure of interpretation (a): there is no `θ` in the coordinatewise `u`-box satisfying
`gridInvEntropyHessian 3 θ *ᵥ (η_r - η̃_r) = u_r - ũ_r` (cell 0 forces `θ (1, 0) = 16 / 375`
exceeding `max 0 (14 / 375) = 14 / 375`). -/
theorem swWitness_not_exists_invHessian_uBox :
    ¬ ∃ θ : Fin 2 × Fin 2 → ℝ,
      (∀ p, θ p ∈ Set.uIcc (swWitnessUTilde p) (swWitnessU p)) ∧
      gridInvEntropyHessian 3 θ *ᵥ (swWitnessEta - swWitnessEtaTilde) =
        swWitnessU - swWitnessUTilde := by
  rintro ⟨θ, hθ, heq⟩
  have hm := (swWitness_invHessian_cell0_sol (swWitness_uBox_mem_domain hθ 0) heq).2
  have hbox := Set.mem_uIcc.mp (hθ (1, 0))
  simp only [swWitnessUTilde_apply_one_zero, swWitnessU_apply_one_zero, hm] at hbox
  rcases hbox with ⟨_, hle⟩ | ⟨_, hle⟩ <;> norm_num at hle

/-- Domain-explicit form of `swWitness_not_exists_invHessian_uBox`. -/
theorem swWitness_not_exists_invHessian_domain_uBox :
    ¬ ∃ θ : Fin 2 × Fin 2 → ℝ,
      (∀ i, cellState θ i ∈ shallowWaterDomain) ∧
      (∀ p, θ p ∈ Set.uIcc (swWitnessUTilde p) (swWitnessU p)) ∧
      gridInvEntropyHessian 3 θ *ᵥ (swWitnessEta - swWitnessEtaTilde) =
        swWitnessU - swWitnessUTilde := by
  rintro ⟨θ, _, hθ, heq⟩
  exact swWitness_not_exists_invHessian_uBox ⟨θ, hθ, heq⟩

private theorem segment_mem_uIcc {ι : Type*} {x y θ : ι → ℝ}
    (hθ : θ ∈ segment ℝ x y) (p : ι) : θ p ∈ Set.uIcc (x p) (y p) := by
  rw [segment_eq_image] at hθ
  rcases hθ with ⟨t, ht, rfl⟩
  dsimp only
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases le_total (x p) (y p) with hxy | hyx
  · refine Set.mem_uIcc_of_le ?_ ?_ <;> nlinarith [ht.1, ht.2]
  · refine Set.mem_uIcc_of_ge ?_ ?_ <;> nlinarith [ht.1, ht.2]

/-- Failure of inverse-Hessian single-point MVT on `segment ℝ ũ_r u_r`. -/
theorem swWitness_not_exists_invHessian_uSegment :
    ¬ ∃ θ ∈ segment ℝ swWitnessUTilde swWitnessU,
      gridInvEntropyHessian 3 θ *ᵥ (swWitnessEta - swWitnessEtaTilde) =
        swWitnessU - swWitnessUTilde := by
  rintro ⟨θ, hseg, heq⟩
  exact swWitness_not_exists_invHessian_uBox ⟨θ, fun p ↦ segment_mem_uIcc hseg p, heq⟩

/-- Algebraic pinning in cell 0 for the inverse-Jacobian MVT equation: any `θ` satisfying
`gridInverseJacobian 3 θ *ᵥ (η_r - η̃_r) = u_r - ũ_r` has `θ (0, 0) = 31 / 50` and
`θ (1, 0) = 1 / 5`. -/
theorem swWitness_invJacobian_cell0_sol {θ : Fin 2 × Fin 2 → ℝ}
    (heq : gridInverseJacobian 3 θ *ᵥ (swWitnessEta - swWitnessEtaTilde) =
      swWitnessU - swWitnessUTilde) :
    θ (0, 0) = 31 / 50 ∧ θ (1, 0) = 1 / 5 := by
  have h0 := congrFun heq (0, 0)
  have h1 := congrFun heq (1, 0)
  rw [gridInverseJacobian_mulVec_apply] at h0 h1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    shallowWaterInverseJacobian_apply_zero_zero, shallowWaterInverseJacobian_apply_zero_one,
    shallowWaterInverseJacobian_apply_one_zero, shallowWaterInverseJacobian_apply_one_one,
    cellState_apply, Pi.sub_apply, swWitnessEta_apply_zero_zero,
    swWitnessEtaTilde_apply_zero_zero, swWitnessEta_apply_one_zero,
    swWitnessEtaTilde_apply_one_zero, swWitnessU_apply_zero_zero,
    swWitnessUTilde_apply_zero_zero, swWitnessU_apply_one_zero,
    swWitnessUTilde_apply_one_zero] at h0 h1
  have hθ1 : θ (1, 0) = 1 / 5 := by linarith
  rw [hθ1] at h1
  have hθ0 : θ (0, 0) = 31 / 50 := by linarith
  exact ⟨hθ0, hθ1⟩

/-- Algebraic pinning in cell 1 for the inverse-Jacobian MVT equation: any `θ` satisfying
`gridInverseJacobian 3 θ *ᵥ (η_r - η̃_r) = u_r - ũ_r` has `θ (0, 1) = 9 / 8` and
`θ (1, 1) = 1 / 2`. -/
theorem swWitness_invJacobian_cell1_sol {θ : Fin 2 × Fin 2 → ℝ}
    (heq : gridInverseJacobian 3 θ *ᵥ (swWitnessEta - swWitnessEtaTilde) =
      swWitnessU - swWitnessUTilde) :
    θ (0, 1) = 9 / 8 ∧ θ (1, 1) = 1 / 2 := by
  have h0 := congrFun heq (0, 1)
  have h1 := congrFun heq (1, 1)
  rw [gridInverseJacobian_mulVec_apply] at h0 h1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    shallowWaterInverseJacobian_apply_zero_zero, shallowWaterInverseJacobian_apply_zero_one,
    shallowWaterInverseJacobian_apply_one_zero, shallowWaterInverseJacobian_apply_one_one,
    cellState_apply, Pi.sub_apply, swWitnessEta_apply_zero_one, swWitnessEtaTilde_apply_zero_one,
    swWitnessEta_apply_one_one, swWitnessEtaTilde_apply_one_one, swWitnessU_apply_zero_one,
    swWitnessUTilde_apply_zero_one, swWitnessU_apply_one_one,
    swWitnessUTilde_apply_one_one] at h0 h1
  have hθ1 : θ (1, 1) = 1 / 2 := by linarith
  rw [hθ1] at h1
  have hθ0 : θ (0, 1) = 9 / 8 := by linarith
  exact ⟨hθ0, hθ1⟩

/-- Failure of interpretation (b): there is no `θ` in the coordinatewise `u`-box satisfying
`gridInverseJacobian 3 θ *ᵥ (η_r - η̃_r) = u_r - ũ_r` (violated at `(0, 0)`, `(1, 0)`, and
`(0, 1)`). -/
theorem swWitness_not_exists_invJacobian_uBox :
    ¬ ∃ θ : Fin 2 × Fin 2 → ℝ,
      (∀ p, θ p ∈ Set.uIcc (swWitnessUTilde p) (swWitnessU p)) ∧
      gridInverseJacobian 3 θ *ᵥ (swWitnessEta - swWitnessEtaTilde) =
        swWitnessU - swWitnessUTilde := by
  rintro ⟨θ, hθ, heq⟩
  have h0 := (swWitness_invJacobian_cell0_sol heq).1
  have hbox := Set.mem_uIcc.mp (hθ (0, 0))
  simp only [swWitnessUTilde_apply_zero_zero, swWitnessU_apply_zero_zero, h0] at hbox
  rcases hbox with ⟨_, hle⟩ | ⟨_, hle⟩ <;> norm_num at hle

/-- Failure of inverse-Jacobian single-point MVT on `segment ℝ ũ_r u_r`. -/
theorem swWitness_not_exists_invJacobian_uSegment :
    ¬ ∃ θ ∈ segment ℝ swWitnessUTilde swWitnessU,
      gridInverseJacobian 3 θ *ᵥ (swWitnessEta - swWitnessEtaTilde) =
        swWitnessU - swWitnessUTilde := by
  rintro ⟨θ, hseg, heq⟩
  exact swWitness_not_exists_invJacobian_uBox ⟨θ, fun p ↦ segment_mem_uIcc hseg p, heq⟩

/-- Failure of interpretation (c): there is no `θ` in the coordinatewise `η`-box satisfying
`gridInverseJacobian 3 θ *ᵥ (η_r - η̃_r) = u_r - ũ_r` (cell 1 forces `θ (0, 1) = 9 / 8`, outside
`Set.uIcc 1 1 = {1}`). -/
theorem swWitness_not_exists_invJacobian_etaBox :
    ¬ ∃ θ : Fin 2 × Fin 2 → ℝ,
      (∀ p, θ p ∈ Set.uIcc (swWitnessEtaTilde p) (swWitnessEta p)) ∧
      gridInverseJacobian 3 θ *ᵥ (swWitnessEta - swWitnessEtaTilde) =
        swWitnessU - swWitnessUTilde := by
  rintro ⟨θ, hθ, heq⟩
  have h0 := (swWitness_invJacobian_cell1_sol heq).1
  have hbox := Set.mem_uIcc.mp (hθ (0, 1))
  simp only [swWitnessEtaTilde_apply_zero_one, swWitnessEta_apply_zero_one, h0] at hbox
  rcases hbox with ⟨_, hle⟩ | ⟨_, hle⟩ <;> norm_num at hle

/-- Failure of inverse-Jacobian single-point MVT on `segment ℝ η̃_r η_r`. -/
theorem swWitness_not_exists_invJacobian_etaSegment :
    ¬ ∃ θ ∈ segment ℝ swWitnessEtaTilde swWitnessEta,
      gridInverseJacobian 3 θ *ᵥ (swWitnessEta - swWitnessEtaTilde) =
        swWitnessU - swWitnessUTilde := by
  rintro ⟨θ, hseg, heq⟩
  exact swWitness_not_exists_invJacobian_etaBox ⟨θ, fun p ↦ segment_mem_uIcc hseg p, heq⟩

/-- Every point on the `η`-segment between `swWitnessEtaTilde` and `swWitnessEta` stays inside
`shallowWaterInverseDomain 3`. -/
theorem swWitness_etaSegment_mem_inverseDomain {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    cellState ((1 - t) • swWitnessEtaTilde + t • swWitnessEta) i ∈
      shallowWaterInverseDomain 3 := by
  rw [mem_shallowWaterInverseDomain_iff, cellState_apply, cellState_apply]
  fin_cases i
  · rw [Fin.zero_eta]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, swWitnessEtaTilde_apply_zero_zero,
      swWitnessEta_apply_zero_zero, swWitnessEtaTilde_apply_one_zero, swWitnessEta_apply_one_zero]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hnum : 0 < 2 * ((1 - t) * (1 / 5) + t * 1) + ((1 - t) * (2 / 5) + t * 0) ^ 2 := by
      nlinarith [sq_nonneg ((1 - t) * (2 / 5 : ℝ) + t * 0)]
    linarith
  · rw [Fin.mk_one]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, swWitnessEtaTilde_apply_zero_one,
      swWitnessEta_apply_zero_one, swWitnessEtaTilde_apply_one_one, swWitnessEta_apply_one_one]
    have hnum : 0 < 2 * ((1 - t) * 1 + t * 1) + ((1 - t) * 0 + t * 1) ^ 2 := by
      nlinarith [sq_nonneg t]
    linarith

private theorem l2_opNorm_le_of_sum_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {C : ℝ} (hC : 0 ≤ C) (hsum : ∑ p, ∑ q, A p q ^ 2 ≤ C ^ 2) :
    ‖A‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
  have hxnorm : ∑ q : ι, x.ofLp q ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).trans
      LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    have hcs : ∀ p : ι, (∑ q : ι, A p q * x q) ^ 2 ≤
        (∑ q : ι, A p q ^ 2) * ∑ q : ι, x q ^ 2 := fun p ↦
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q ↦ A p q) (fun q ↦ x q)
    calc ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).trans
            LinearMap.toContinuousLinearMap A) x‖ ^ 2
        = ∑ p : ι, (∑ q : ι, A p q * x q) ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ p : ι, (∑ q : ι, A p q ^ 2) * ∑ q : ι, x q ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ hcs p
      _ = (∑ p : ι, ∑ q : ι, A p q ^ 2) * ∑ q : ι, x q ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ C ^ 2 * ‖x‖ ^ 2 := by
            rw [hxnorm]
            exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
      _ = (C * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (((Matrix.toEuclideanLin (𝕜 := ℝ) (m := ι) (n := ι)).trans
    LinearMap.toContinuousLinearMap A) x), mul_nonneg hC (norm_nonneg x)]

/-- Positive companion check on the exact `N = 2` shallow water witness: while single-point
vector MVT equality fails, the segment-MVT weighted-norm inequality holds with `C = 3 / 2`. -/
theorem swWitness_weightedNorm_sub_le :
    Matrix.weightedNorm (omegaH 2 swWitnessDx) (WithLp.toLp 2 (swWitnessU - swWitnessUTilde)) ≤
      (3 / 2 : ℝ) * Matrix.weightedNorm (omegaH 2 swWitnessDx)
        (WithLp.toLp 2
          ((1 - swWitnessJ * omegaDagger swWitnessDx swWitnessJ) *ᵥ swWitnessEta)) := by
  have hω1 : omegaSqrt 2 swWitnessDx = 1 := by
    rw [omegaSqrt_eq_diagonal]
    ext p q
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [← swWitness_gridShallowWaterInverse_eta, ← swWitness_gridShallowWaterInverse_etaTilde,
    ← swWitnessEtaTilde_eq]
  refine weightedNorm_gridShallowWaterInverse_sub_le (by norm_num : (0 : ℝ) < 3)
    swWitnessDx_pos swWitnessJ swWitnessEta fun t ht ↦ ?_
  rw [swWitnessEtaTilde_eq, Matrix.singleMetricStretching_def, hω1, inv_one, Matrix.one_mul,
    Matrix.mul_one]
  refine l2_opNorm_le_of_sum_sq_le (C := 3 / 2) (by norm_num) ?_
  set ηt := (1 - t) • swWitnessEtaTilde + t • swWitnessEta
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h00 : ηt (0, 0) = (1 + 4 * t) / 5 := by
    simp only [ηt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, swWitnessEtaTilde_apply_zero_zero,
      swWitnessEta_apply_zero_zero]
    ring
  have h10 : ηt (1, 0) = 2 * (1 - t) / 5 := by
    simp only [ηt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, swWitnessEtaTilde_apply_one_zero,
      swWitnessEta_apply_one_zero]
    ring
  have h01 : ηt (0, 1) = 1 := by
    simp only [ηt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, swWitnessEtaTilde_apply_zero_one,
      swWitnessEta_apply_zero_one]
    ring
  have h11 : ηt (1, 1) = t := by
    simp only [ηt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, swWitnessEtaTilde_apply_one_one,
      swWitnessEta_apply_one_one]
    ring
  have h_b01_sq : (2 * (1 - t) / 5 / 3) ^ 2 ≤ (2 / 15 : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ 2 * (1 - t) / 5 / 3 := by linarith
    have hle : 2 * (1 - t) / 5 / 3 ≤ 2 / 15 := by linarith
    nlinarith
  have h_b0_diag_sq :
      ((2 * ((1 + 4 * t) / 5) + (2 * (1 - t) / 5) ^ 2) / (2 * 3) +
        (2 * (1 - t) / 5) ^ 2 / 3) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith
    have h1t_nn : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
    have hnonneg : 0 ≤ (2 * ((1 + 4 * t) / 5) + (2 * (1 - t) / 5) ^ 2) / (2 * 3) +
        (2 * (1 - t) / 5) ^ 2 / 3 := by nlinarith
    have hle : (2 * ((1 + 4 * t) / 5) + (2 * (1 - t) / 5) ^ 2) / (2 * 3) +
        (2 * (1 - t) / 5) ^ 2 / 3 ≤ 1 / 2 := by nlinarith
    nlinarith
  have h_b11_sq : (t / 3) ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ t / 3 := by linarith
    have hle : t / 3 ≤ 1 / 3 := by linarith
    nlinarith
  have h_b1_diag_sq : ((2 * 1 + t ^ 2) / (2 * 3) + t ^ 2 / 3) ^ 2 ≤ (5 / 6 : ℝ) ^ 2 := by
    have htsq : t ^ 2 ≤ 1 := by nlinarith
    have htsq_nn : 0 ≤ t ^ 2 := sq_nonneg _
    have hnonneg : 0 ≤ (2 * 1 + t ^ 2) / (2 * 3) + t ^ 2 / 3 := by nlinarith
    have hle : (2 * 1 + t ^ 2) / (2 * 3) + t ^ 2 / 3 ≤ 5 / 6 := by nlinarith
    nlinarith
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, gridInverseJacobian_apply, cellState_apply,
    shallowWaterInverseJacobian_apply_zero_zero, shallowWaterInverseJacobian_apply_zero_one,
    shallowWaterInverseJacobian_apply_one_zero, shallowWaterInverseJacobian_apply_one_one,
    h00, h10, h01, h11]
  norm_num at *
  linarith

end Papers.arxiv_2407_12627
