module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamad H. Kazma, Ahmad F. Taha,
   "Multilinear Extensions in Submodular Optimization for Optimal Sensor Scheduling in Nonlinear
   Networks", arXiv:2408.03833, https://arxiv.org/abs/2408.03833. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03833.SubmodularObservability

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Combustion Reaction Network, Open-Lifted Observer, and Nonlinear Witnesses

This module formalizes Section 5 of Kazma and Taha (`arXiv:2408.03833`) under standard Lean axioms:

1. **Combustion reaction network ODE dynamics**: stoichiometric
   matrix `combustionStoichMatrix`, polynomial reaction vector field `combustionRhs`, time-domain
   solution predicate `IsCombustionTrajectory` on an arbitrary interval `I : Set ℝ`, equilibrium
   characterization, and two nonconstant, nonvanishing nonlinear quadratic reaction ODE witnesses
   (`isCombustionTrajectory_nonlinReaction_finiteHorizon` on `[0, 1 / 2]` and
   `isCombustionTrajectory_dissipativeReaction_Ici` on `[0, ∞)`).
2. **Open-lifted nonlinear state estimation observer**: GRI30 constants,
   multiplicative initial-state perturbations, open-lifted residual `liftedObserverResidual` and
   least-squares objective `liftedObserverObj`, global minimality of the true initial state
   (`isMinOn_liftedObserverObj`), and the exact Gauss–Newton Jacobian–Gramian identity
   (`toMatrix'_fderiv_liftedObserverResidual`).
3. **Explicit 2-species nonlinear reaction network witnesses**: explicit 2-step variational
   transition matrix `varStateTransition_nonlinReaction_one`, diagonal sensor Gramian atoms
   `sensorGramianAtom_nonlinReactionSensors`, joint polymatroid non-vacuity witness
   `nonlinReaction_metrics_polymatroid`, and rank-deficient real `log det` counterexamples
   (`nonlinReaction_varObsLogDetReal_not_monotone_and_not_isSubmodular` and
   `forall_const_exists_varObsLogDetExt_not_monotone_and_not_isSubmodular`).
-/

public section

namespace Papers.arxiv_2408_03833

open Matrix

section CombustionObserver

/-- Stoichiometric matrix $\Theta = [w_{ji} - q_{ji}]$. -/
def combustionStoichMatrix {nx nr : ℕ} (w q : Matrix (Fin nx) (Fin nr) ℝ) :
    Matrix (Fin nx) (Fin nr) ℝ :=
  w - q

/-- Definitional formula for `combustionStoichMatrix`. -/
theorem combustionStoichMatrix_def {nx nr : ℕ} (w q : Matrix (Fin nx) (Fin nr) ℝ) :
    combustionStoichMatrix w q = w - q := by rfl

/-- Combustion reaction ODE vector field $\Theta \boldsymbol{\psi}(\mathbf{x})$. -/
def combustionRhs {nx nr : ℕ} (Theta : Matrix (Fin nx) (Fin nr) ℝ)
    (psi : (Fin nx → ℝ) → (Fin nr → ℝ)) (x : Fin nx → ℝ) : Fin nx → ℝ :=
  Theta *ᵥ psi x

/-- Definitional formula for `combustionRhs`. -/
theorem combustionRhs_def {nx nr : ℕ} (Theta : Matrix (Fin nx) (Fin nr) ℝ)
    (psi : (Fin nx → ℝ) → (Fin nr → ℝ)) :
    combustionRhs Theta psi = fun x ↦ Theta *ᵥ psi x := by rfl

/-- Pointwise evaluation of `combustionRhs`. -/
@[simp, grind =]
theorem combustionRhs_apply {nx nr : ℕ} (Theta : Matrix (Fin nx) (Fin nr) ℝ)
    (psi : (Fin nx → ℝ) → (Fin nr → ℝ)) (x : Fin nx → ℝ) :
    combustionRhs Theta psi x = Theta *ᵥ psi x := by rfl

/-- Continuous-time solution predicate
$\dot{\mathbf{x}}(t) = \Theta \boldsymbol{\psi}(\mathbf{x}(t))$ on a time domain `I : Set ℝ`. -/
def IsCombustionTrajectory {nx nr : ℕ} (Theta : Matrix (Fin nx) (Fin nr) ℝ)
    (psi : (Fin nx → ℝ) → (Fin nr → ℝ)) (I : Set ℝ) (x : ℝ → Fin nx → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (combustionRhs Theta psi (x t)) t

/-- Definitional formula for `IsCombustionTrajectory`. -/
theorem isCombustionTrajectory_def {nx nr : ℕ} (Theta : Matrix (Fin nx) (Fin nr) ℝ)
    (psi : (Fin nx → ℝ) → (Fin nr → ℝ)) (I : Set ℝ) (x : ℝ → Fin nx → ℝ) :
    IsCombustionTrajectory Theta psi I x =
      ∀ t ∈ I, HasDerivAt x (combustionRhs Theta psi (x t)) t := by rfl

/-- Characterization of `IsCombustionTrajectory`. -/
theorem isCombustionTrajectory_iff {nx nr : ℕ} (Theta : Matrix (Fin nx) (Fin nr) ℝ)
    (psi : (Fin nx → ℝ) → (Fin nr → ℝ)) (I : Set ℝ) (x : ℝ → Fin nx → ℝ) :
    IsCombustionTrajectory Theta psi I x ↔
      ∀ t ∈ I, HasDerivAt x (Theta *ᵥ psi (x t)) t := by
  simp only [IsCombustionTrajectory, combustionRhs_apply]

/-- Equilibrium witness for `IsCombustionTrajectory`. -/
theorem isCombustionTrajectory_const_of_eq_zero {nx nr : ℕ} (Theta : Matrix (Fin nx) (Fin nr) ℝ)
    {psi : (Fin nx → ℝ) → (Fin nr → ℝ)} (I : Set ℝ) {x₀ : Fin nx → ℝ} (hx₀ : psi x₀ = 0) :
    IsCombustionTrajectory Theta psi I (fun _ ↦ x₀) := fun t _ ↦ by
  have hrhs : combustionRhs Theta psi x₀ = 0 := by simp [combustionRhs_apply, hx₀]
  rw [hrhs]
  exact hasDerivAt_const t x₀

/-- Nonconstant, nonvanishing finite-horizon nonlinear combustion ODE witness on `[0, 1 / 2]`
for `Theta = 1` and quadratic reaction rate `psi x = ![x 0 * x 1, x 1 ^ 2]`. -/
theorem isCombustionTrajectory_nonlinReaction_finiteHorizon :
    let psi : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 * x 1, x 1 ^ 2]
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![1 / (1 - t), 1 / (1 - t)]
    IsCombustionTrajectory (1 : Matrix (Fin 2) (Fin 2) ℝ) psi (Set.Icc 0 (1 / 2)) x ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), psi (x t) ≠ 0) ∧
      x 0 ≠ x (1 / 2) := by
  intro psi x
  refine ⟨fun t ht ↦ ?_, fun t ht h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hne : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hinv : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) / (1 - s)) (1 / (1 - t) ^ 2) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).fun_div hsub hne
      have hval : ((0 : ℝ) * (1 - t) - 1 * (-1)) / (1 - t) ^ 2 = 1 / (1 - t) ^ 2 := by ring
      rwa [hval] at h
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [x, combustionRhs_apply, psi, sq, mul_inv] using hinv
    · simpa [x, combustionRhs_apply, psi, inv_pow] using hinv
  · have hpos : (0 : ℝ) < 1 - t := by linarith [ht.2]
    have h1 : psi (x t) 1 = 0 := congrFun h0 1
    simp only [psi, x, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have hne : (1 / (1 - t)) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero one_ne_zero hpos.ne')
    exact hne h1
  · have h1 := congrFun h0 0
    simp only [x, Matrix.cons_val_zero] at h1
    norm_num at h1

/-- Global nonconstant, nonvanishing dissipative nonlinear combustion ODE witness on `[0, ∞)`
for `Theta = combustionStoichMatrix 0 1 = -1` and `psi x = ![x 0 * x 1, x 1 ^ 2]`. -/
theorem isCombustionTrajectory_dissipativeReaction_Ici :
    let psi : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 * x 1, x 1 ^ 2]
    let x : ℝ → Fin 2 → ℝ := fun t ↦ ![1 / (1 + t), 1 / (1 + t)]
    IsCombustionTrajectory (combustionStoichMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) 1)
        psi (Set.Ici 0) x ∧
      (∀ t ∈ Set.Ici (0 : ℝ), psi (x t) ≠ 0) ∧
      x 0 ≠ x 1 := by
  intro psi x
  refine ⟨fun t ht ↦ ?_, fun t ht h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hne : (1 : ℝ) + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have hadd : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hinv : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) / (1 + s)) (-(1 / (1 + t) ^ 2)) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).fun_div hadd hne
      have hval : ((0 : ℝ) * (1 + t) - 1 * 1) / (1 + t) ^ 2 = -(1 / (1 + t) ^ 2) := by ring
      rwa [hval] at h
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [x, combustionRhs_apply, combustionStoichMatrix_def, psi, neg_mulVec, sq, mul_inv]
        using hinv
    · simpa [x, combustionRhs_apply, combustionStoichMatrix_def, psi, neg_mulVec, inv_pow]
        using hinv
  · have hpos : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.mp ht]
    have h1 : psi (x t) 1 = 0 := congrFun h0 1
    simp only [psi, x, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have hne : (1 / (1 + t)) ^ 2 ≠ 0 := pow_ne_zero 2 (div_ne_zero one_ne_zero hpos.ne')
    exact hne h1
  · have h1 := congrFun h0 0
    simp only [x, Matrix.cons_val_zero] at h1
    norm_num at h1

/-- Number of chemical species in the natural gas combustion reaction network (`n_x = 53`). -/
def gri30Species : ℕ := 53

/-- Number of chemical reactions in the natural gas combustion reaction network (`N_r = 325`). -/
def gri30Reactions : ℕ := 325

/-- Discrete observation window horizon (`N = 1000`). -/
def gri30Horizon : ℕ := 1000

/-- Discretization time constant (`T = 10^{-12}`). -/
def gri30Step : ℝ := 1e-12

/-- Positivity of `gri30Step`. -/
theorem gri30Step_pos : 0 < gri30Step := by norm_num [gri30Step]

/-- Multiplicative initial-state disturbance $(1 + \alpha_d)\mathbf{x}_0$. -/
def perturbedInitState {nx : ℕ} (alpha : ℝ) (x₀ : Fin nx → ℝ) : Fin nx → ℝ := (1 + alpha) • x₀

/-- Definitional formula for `perturbedInitState`. -/
theorem perturbedInitState_def {nx : ℕ} (alpha : ℝ) (x₀ : Fin nx → ℝ) :
    perturbedInitState alpha x₀ = (1 + alpha) • x₀ := by rfl

/-- Pointwise evaluation of `perturbedInitState`. -/
@[simp, grind =]
theorem perturbedInitState_apply {nx : ℕ} (alpha : ℝ) (x₀ : Fin nx → ℝ) (i : Fin nx) :
    perturbedInitState alpha x₀ i = (1 + alpha) * x₀ i := by rfl

/-- Open-lifted observer residual $\mathbf{g}(\tilde{\mathbf{x}}_0)_k = \tilde{\mathbf{y}}_k -
\tilde{C}\mathbf{x}_k(\tilde{\mathbf{x}}_0)$. -/
def liftedObserverResidual {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (yMeas : Fin N → Fin ny → ℝ) (x0Hat : Fin nx → ℝ) (k : Fin N) : Fin ny → ℝ :=
  yMeas k - measTraj C fTilde x0Hat k.1

/-- Definitional formula for `liftedObserverResidual`. -/
theorem liftedObserverResidual_def {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (yMeas : Fin N → Fin ny → ℝ) (x0Hat : Fin nx → ℝ) :
    liftedObserverResidual C fTilde yMeas x0Hat =
      fun k ↦ yMeas k - measTraj C fTilde x0Hat k.1 := by rfl

/-- Pointwise evaluation of `liftedObserverResidual`. -/
@[simp, grind =]
theorem liftedObserverResidual_apply {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (yMeas : Fin N → Fin ny → ℝ) (x0Hat : Fin nx → ℝ) (k : Fin N) :
    liftedObserverResidual C fTilde yMeas x0Hat k = yMeas k - measTraj C fTilde x0Hat k.1 := by
  rfl

/-- Least-squares observer objective $\mathbf{g}(\tilde{\mathbf{x}}_0)^\top
\mathbf{g}(\tilde{\mathbf{x}}_0)$. -/
def liftedObserverObj {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (yMeas : Fin N → Fin ny → ℝ) (x0Hat : Fin nx → ℝ) : ℝ :=
  ∑ k : Fin N,
    liftedObserverResidual C fTilde yMeas x0Hat k ⬝ᵥ
      liftedObserverResidual C fTilde yMeas x0Hat k

/-- Pointwise evaluation of `liftedObserverObj`. -/
@[simp, grind =]
theorem liftedObserverObj_apply {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (yMeas : Fin N → Fin ny → ℝ) (x0Hat : Fin nx → ℝ) :
    liftedObserverObj C fTilde yMeas x0Hat =
      ∑ k : Fin N,
        liftedObserverResidual C fTilde yMeas x0Hat k ⬝ᵥ
          liftedObserverResidual C fTilde yMeas x0Hat k := by rfl

/-- Box constraints $\tilde{\mathbf{x}}_0^l \le \tilde{\mathbf{x}}_0 \le \tilde{\mathbf{x}}_0^u$. -/
def initStateBox {nx : ℕ} (xLo xHi : Fin nx → ℝ) : Set (Fin nx → ℝ) :=
  {x : Fin nx → ℝ | ∀ i, xLo i ≤ x i ∧ x i ≤ xHi i}

/-- Definitional formula for `initStateBox`. -/
theorem initStateBox_def {nx : ℕ} (xLo xHi : Fin nx → ℝ) :
    initStateBox xLo xHi = {x : Fin nx → ℝ | ∀ i, xLo i ≤ x i ∧ x i ≤ xHi i} := by rfl

/-- Membership characterization for `initStateBox`. -/
@[simp]
theorem mem_initStateBox_iff {nx : ℕ} (x xLo xHi : Fin nx → ℝ) :
    x ∈ initStateBox xLo xHi ↔ ∀ i, xLo i ≤ x i ∧ x i ≤ xHi i := by exact Iff.rfl

/-- Relative $\ell_2$ estimation error $\|\mathbf{x}_{\mathrm{actual}} -
\tilde{\mathbf{x}}\|_2 / \|\mathbf{x}_{\mathrm{actual}}\|_2$. -/
noncomputable def relEstimationErr {nx : ℕ} (xActual xEst : Fin nx → ℝ) : ℝ :=
  Real.sqrt ((xActual - xEst) ⬝ᵥ (xActual - xEst)) / Real.sqrt (xActual ⬝ᵥ xActual)

/-- Definitional formula for `relEstimationErr`. -/
theorem relEstimationErr_def {nx : ℕ} (xActual xEst : Fin nx → ℝ) :
    relEstimationErr xActual xEst =
      Real.sqrt ((xActual - xEst) ⬝ᵥ (xActual - xEst)) / Real.sqrt (xActual ⬝ᵥ xActual) := by
  rfl

/-- Nonnegativity of `relEstimationErr`. -/
theorem relEstimationErr_nonneg {nx : ℕ} (xActual xEst : Fin nx → ℝ) :
    0 ≤ relEstimationErr xActual xEst :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- Exact recovery yields zero estimation error. -/
@[simp]
theorem relEstimationErr_self {nx : ℕ} (xActual : Fin nx → ℝ) :
    relEstimationErr xActual xActual = 0 := by simp [relEstimationErr_def]

/-- Relative estimation error of `(1 + alpha) • x₀` equals `|alpha|` for `x₀ ≠ 0`. -/
theorem relEstimationErr_perturbedInitState {nx : ℕ} (alpha : ℝ) {x₀ : Fin nx → ℝ}
    (hx₀ : x₀ ≠ 0) :
    relEstimationErr x₀ (perturbedInitState alpha x₀) = |alpha| := by
  have hdiff : x₀ - perturbedInitState alpha x₀ = (-alpha) • x₀ := by
    ext i; simp [perturbedInitState_apply]; ring
  have hpos : 0 < x₀ ⬝ᵥ x₀ := by
    have hne : x₀ ⬝ᵥ x₀ ≠ 0 := fun h0 ↦ hx₀ <| by
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x₀ j)).mp h0
        i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    exact lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (x₀ j)) hne.symm
  have hdot : ((-alpha) • x₀) ⬝ᵥ ((-alpha) • x₀) = alpha ^ 2 * (x₀ ⬝ᵥ x₀) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hsqrt_pos : 0 < Real.sqrt (x₀ ⬝ᵥ x₀) := Real.sqrt_pos.mpr hpos
  rw [relEstimationErr_def, hdiff, hdot, Real.sqrt_mul (sq_nonneg alpha), Real.sqrt_sq_eq_abs]
  field_simp [hsqrt_pos.ne']

/-- Nonnegativity of `liftedObserverObj`. -/
theorem liftedObserverObj_nonneg {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (yMeas : Fin N → Fin ny → ℝ) (x0Hat : Fin nx → ℝ) :
    0 ≤ liftedObserverObj C fTilde yMeas x0Hat :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Zero-objective characterization for arbitrary measurements `yMeas`. -/
theorem liftedObserverObj_eq_zero_iff_gen {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (yMeas : Fin N → Fin ny → ℝ) (x0Hat : Fin nx → ℝ) :
    liftedObserverObj C fTilde yMeas x0Hat = 0 ↔
      ∀ k : Fin N, measTraj C fTilde x0Hat k.1 = yMeas k := by
  have hk_nonneg : ∀ k : Fin N, 0 ≤ liftedObserverResidual C fTilde yMeas x0Hat k ⬝ᵥ
      liftedObserverResidual C fTilde yMeas x0Hat k :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [liftedObserverObj_apply, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hk_nonneg k]
  refine ⟨fun h k ↦ ?_, fun h k _ ↦ ?_⟩
  · have hk := h k (Finset.mem_univ k)
    dsimp only [dotProduct] at hk
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _] at hk
    ext r
    have hr := mul_self_eq_zero.mp (hk r (Finset.mem_univ r))
    rw [liftedObserverResidual_apply, Pi.sub_apply, sub_eq_zero] at hr
    exact hr.symm
  · rw [liftedObserverResidual_apply, h k, sub_self, dotProduct_zero]

/-- Exact noiseless characterization: `liftedObserverObj` vanishes iff `x0Hat` reproduces all
measurements generated by `x0`. -/
theorem liftedObserverObj_eq_zero_iff {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (x0 x0Hat : Fin nx → ℝ) :
    liftedObserverObj C fTilde (fun k : Fin N ↦ measTraj C fTilde x0 k.1) x0Hat = 0 ↔
      ∀ k : Fin N, measTraj C fTilde x0Hat k.1 = measTraj C fTilde x0 k.1 :=
  liftedObserverObj_eq_zero_iff_gen C fTilde (fun k : Fin N ↦ measTraj C fTilde x0 k.1) x0Hat

/-- `liftedObserverObj` evaluates to `0` at the true initial state `x0`. -/
theorem liftedObserverObj_self {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (x0 : Fin nx → ℝ) :
    liftedObserverObj C fTilde (fun k : Fin N ↦ measTraj C fTilde x0 k.1) x0 = 0 :=
  (liftedObserverObj_eq_zero_iff C fTilde x0 x0).mpr fun _ ↦ rfl

/-- The true initial state `x0` is a global minimizer of `liftedObserverObj` on any box
`initStateBox xLo xHi`. -/
theorem isMinOn_liftedObserverObj {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) (fTilde : (Fin nx → ℝ) → (Fin nx → ℝ))
    (x0 xLo xHi : Fin nx → ℝ) :
    IsMinOn (liftedObserverObj C fTilde (fun k : Fin N ↦ measTraj C fTilde x0 k.1))
      (initStateBox xLo xHi) x0 := by
  intro x _
  rw [liftedObserverObj_self]
  exact liftedObserverObj_nonneg C fTilde (fun k : Fin N ↦ measTraj C fTilde x0 k.1) x

/-- **Gauss–Newton Jacobian–Gramian Link**: the Fréchet derivative matrix of the stacked
open-lifted residual at `x0` is `-varObsMatrix C fTilde x0 N`, and its normal matrix is
`varObsGramian C fTilde x0 N`. -/
theorem toMatrix'_fderiv_liftedObserverResidual {nx ny N : ℕ}
    (C : Matrix (Fin ny) (Fin nx) ℝ) {fTilde : (Fin nx → ℝ) → (Fin nx → ℝ)}
    (yMeas : Fin N → Fin ny → ℝ) {x0 : Fin nx → ℝ}
    (hf : ∀ i < N, DifferentiableAt ℝ fTilde (stateTraj fTilde x0 i)) :
    let g : (Fin nx → ℝ) → (Fin N × Fin ny → ℝ) :=
      fun x0Hat p ↦ liftedObserverResidual C fTilde yMeas x0Hat p.1 p.2
    DifferentiableAt ℝ g x0 ∧
      LinearMap.toMatrix' (fderiv ℝ g x0).toLinearMap = -varObsMatrix C fTilde x0 N ∧
      (LinearMap.toMatrix' (fderiv ℝ g x0).toLinearMap)ᵀ *
        LinearMap.toMatrix' (fderiv ℝ g x0).toLinearMap = varObsGramian C fTilde x0 N := by
  intro g
  have hg : HasFDerivAt g
      (ContinuousLinearMap.pi fun p : Fin N × Fin ny ↦
        -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ny ↦ ℝ) p.2).comp
          (fderiv ℝ (fun z ↦ measTraj C fTilde z p.1.1) x0)) x0 := by
    refine hasFDerivAt_pi.mpr fun p ↦ ?_
    have hm := (hasFDerivAt_and_toMatrix'_fderiv_measTraj C
      fun i hi ↦ hf i (lt_trans hi p.1.2)).1
    have hproj := ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ny ↦ ℝ) p.2)
      (x := measTraj C fTilde x0 p.1.1)
    have hsub := (hasFDerivAt_const (yMeas p.1 p.2) x0).sub (hproj.comp x0 hm)
    rw [zero_sub] at hsub
    exact hsub
  have hmat : LinearMap.toMatrix' (fderiv ℝ g x0).toLinearMap = -varObsMatrix C fTilde x0 N := by
    rw [hg.fderiv]
    ext p j
    have hMY := (hasFDerivAt_and_toMatrix'_fderiv_measTraj C
      fun i hi ↦ hf i (lt_trans hi p.1.2)).2
    have hcol : (fderiv ℝ (fun z ↦ measTraj C fTilde z p.1.1) x0) (Pi.single j 1) =
        varMeasTransition C fTilde x0 p.1.1 *ᵥ Pi.single j 1 := by
      change (fderiv ℝ (fun z ↦ measTraj C fTilde z p.1.1) x0).toLinearMap (Pi.single j 1) = _
      rw [← LinearMap.toMatrix'_mulVec, hMY]
    have hval : (fderiv ℝ (fun z ↦ measTraj C fTilde z p.1.1) x0) (Pi.single j 1) p.2 =
        varMeasTransition C fTilde x0 p.1.1 p.2 j := by
      rw [hcol]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    change (ContinuousLinearMap.pi fun q : Fin N × Fin ny ↦
        -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ny ↦ ℝ) q.2).comp
          (fderiv ℝ (fun z ↦ measTraj C fTilde z q.1.1) x0)) (Pi.single j 1) p =
      -(varObsMatrix C fTilde x0 N p j)
    rw [ContinuousLinearMap.pi_apply, neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, hval, varObsMatrix_apply]
  refine ⟨hg.differentiableAt, hmat, ?_⟩
  rw [hmat, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    varObsMatrix_transpose_mul_self]

/-! #### Explicit Nonlinear Quadratic Reaction Network Witness -/

/-- Genuine 2-species nonlinear polynomial vector field `![x 0 * x 1, x 1 ^ 2]` via
`combustionRhs`. -/
def nonlinReactionField : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  combustionRhs (1 : Matrix (Fin 2) (Fin 2) ℝ) fun x ↦ ![x 0 * x 1, x 1 ^ 2]

/-- Pointwise evaluation of `nonlinReactionField`. -/
theorem nonlinReactionField_apply (x : Fin 2 → ℝ) :
    nonlinReactionField x = ![x 0 * x 1, x 1 ^ 2] := by
  ext i; fin_cases i <;> simp [nonlinReactionField, combustionRhs_apply]

/-- Nominal initial state `x₀ = ![0, -(1 / 4)]` for the 2-species nonlinear reaction witness. -/
@[expose] noncomputable def nonlinReactionX0 : Fin 2 → ℝ := ![0, -(1 / 4 : ℝ)]

/-- Three sensor rows on the 2-species nonlinear witness. -/
noncomputable def nonlinReactionSensors : Fin 3 → (Fin 2 → ℝ) :=
  ![ ![1 / 4, 0], ![0, 1 / 4], ![0, 4] ]

/-- Definitional formula for `nonlinReactionSensors`. -/
theorem nonlinReactionSensors_def :
    nonlinReactionSensors = ![ ![1 / 4, 0], ![0, 1 / 4], ![0, 4] ] := by rfl

/-- Compact forward-invariance of `nonlinReactionField` on `[-1 / 2, 0]^2` containing
`nonlinReactionX0 = ![0, -(1 / 4)]`. -/
theorem nonlinReaction_compact_forwardInvariant :
    let K := initStateBox ![-(1 / 2 : ℝ), -(1 / 2)] ![0, 0]
    IsCompact K ∧ IsForwardInvariant nonlinReactionField K ∧ nonlinReactionX0 ∈ K ∧
      ∀ k : ℕ, stateTraj nonlinReactionField nonlinReactionX0 k ∈ K := by
  intro K
  have hKeq : K = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-(1 / 2 : ℝ)) 0 := by
    ext x
    simp only [K, mem_initStateBox_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · fin_cases i
      · simpa using h 0
      · simpa using h 1
    · fin_cases i
      · simpa using h 0
      · simpa using h 1
  have hKcomp : IsCompact K := by
    rw [hKeq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKinv : IsForwardInvariant nonlinReactionField K := by
    intro x hx
    rw [mem_initStateBox_iff] at hx ⊢
    have h0 := hx 0
    have h1 := hx 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    intro i
    fin_cases i
    · change -(1 / 2 : ℝ) ≤ dtStep nonlinReactionField x 0 ∧ dtStep nonlinReactionField x 0 ≤ 0
      simp only [dtStep_apply, Pi.add_apply, nonlinReactionField_apply, Matrix.cons_val_zero]
      constructor <;> nlinarith
    · change -(1 / 2 : ℝ) ≤ dtStep nonlinReactionField x 1 ∧ dtStep nonlinReactionField x 1 ≤ 0
      simp only [dtStep_apply, Pi.add_apply, nonlinReactionField_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      constructor <;> nlinarith
  have hx0 : nonlinReactionX0 ∈ K := by
    rw [mem_initStateBox_iff]
    intro i
    fin_cases i
    · simp [nonlinReactionX0]
    · simp [nonlinReactionX0]
      norm_num
  exact ⟨hKcomp, hKinv, hx0,
    fun k ↦ stateTraj_mem_of_isForwardInvariant hKinv Set.Subset.rfl hx0 k⟩

private lemma hasFDerivAt_nonlinReactionField_x0 :
    HasFDerivAt nonlinReactionField
      (ContinuousLinearMap.pi
        ![-(1 / 4 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0,
          -(1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1])
      nonlinReactionX0 := by
  have hfun : nonlinReactionField = fun x : Fin 2 → ℝ ↦ ![x 0 * x 1, x 1 ^ 2] :=
    funext nonlinReactionField_apply
  rw [hfun, hasFDerivAt_pi]
  intro i
  fin_cases i
  · have h0 := ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) (x := nonlinReactionX0)
    have h1 := ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) (x := nonlinReactionX0)
    have hmul : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0 * x 1)
        (nonlinReactionX0 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
          nonlinReactionX0 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
        nonlinReactionX0 :=
      h0.fun_mul h1
    simpa [nonlinReactionX0] using hmul
  · have h1 := ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) (x := nonlinReactionX0)
    have hsq : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1 * x 1)
        (nonlinReactionX0 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
          nonlinReactionX0 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
        nonlinReactionX0 :=
      h1.fun_mul h1
    have hfun1 : (fun x : Fin 2 → ℝ ↦ x 1 ^ 2) = fun x ↦ x 1 * x 1 := by ext x; ring
    have hcoeff :
        nonlinReactionX0 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
          nonlinReactionX0 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 =
        -(1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 := by
      rw [← add_smul]
      congr 1
      simp only [nonlinReactionX0, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    change HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 1 ^ 2)
      (-(1 / 2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)
      nonlinReactionX0
    rw [hfun1, ← hcoeff]
    exact hsq

/-- First-step variational transition matrix `Φ₀¹(x₀) = diag(3 / 4, 1 / 2)` on
`nonlinReactionField`. -/
theorem varStateTransition_nonlinReaction_one :
    varStateTransition nonlinReactionField nonlinReactionX0 1 =
      Matrix.diagonal ![3 / 4, 1 / 2] := by
  have hJ : stepJacobian nonlinReactionField nonlinReactionX0 =
      Matrix.diagonal ![3 / 4, 1 / 2] := by
    rw [stepJacobian_def, hasFDerivAt_nonlinReactionField_x0.fderiv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix'_apply] <;> norm_num
  rw [varStateTransition_succ, stateTraj_zero, hJ, varStateTransition_zero, Matrix.mul_one]

private lemma sensorGramianAtom_nonlinReaction_zero (u : ℝ) :
    sensorGramianAtom nonlinReactionField (fun _ : Unit ↦ ![u, 0]) nonlinReactionX0 2 () =
      Matrix.diagonal ![(25 / 16) * u ^ 2, 0] := by
  rw [sensorGramianAtom_def, Finset.sum_range_succ, Finset.sum_range_one,
    varStateTransition_zero, varStateTransition_nonlinReaction_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; ring

private lemma sensorGramianAtom_nonlinReaction_one (v : ℝ) :
    sensorGramianAtom nonlinReactionField (fun _ : Unit ↦ ![0, v]) nonlinReactionX0 2 () =
      Matrix.diagonal ![0, (5 / 4) * v ^ 2] := by
  rw [sensorGramianAtom_def, Finset.sum_range_succ, Finset.sum_range_one,
    varStateTransition_zero, varStateTransition_nonlinReaction_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; ring

/-- Explicit diagonal values of the 2-step sensor Gramian atoms on `nonlinReactionField` with
`nonlinReactionSensors` at `nonlinReactionX0`. -/
theorem sensorGramianAtom_nonlinReactionSensors (j : Fin 3) :
    sensorGramianAtom nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 j =
      (![Matrix.diagonal ![(25 / 256 : ℝ), 0], Matrix.diagonal ![0, (5 / 64 : ℝ)],
        Matrix.diagonal ![0, (20 : ℝ)]] : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) j := by
  have hunit : ∀ (w : Fin 2 → ℝ), nonlinReactionSensors j = w →
      sensorGramianAtom nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 j =
        sensorGramianAtom nonlinReactionField (fun _ : Unit ↦ w) nonlinReactionX0 2 () := by
    intro w hw; simp [sensorGramianAtom_def, hw]
  fin_cases j
  · rw [hunit ![1 / 4, 0] rfl, sensorGramianAtom_nonlinReaction_zero (1 / 4)]
    ext p q; fin_cases p <;> fin_cases q <;> simp; norm_num
  · rw [hunit ![0, 1 / 4] rfl, sensorGramianAtom_nonlinReaction_one (1 / 4)]
    ext p q; fin_cases p <;> fin_cases q <;> simp; norm_num
  · rw [hunit ![0, 4] rfl, sensorGramianAtom_nonlinReaction_one 4]
    ext p q; fin_cases p <;> fin_cases q <;> simp; norm_num

/-- **Non-vacuity witness on a genuine nonlinear polynomial system**: on `nonlinReactionField`
(`nx = 2, N = 2`), all observability polymatroid and `EReal` submodularity properties hold. -/
theorem nonlinReaction_metrics_polymatroid :
    IsPolymatroidFn (varObsTraceFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2) ∧
      IsPolymatroidFn (varObsRankFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2) ∧
      IsPolymatroidFn
        (varObsRegLogDetFn (1 : Matrix (Fin 2) (Fin 2) ℝ) nonlinReactionField
          nonlinReactionSensors nonlinReactionX0 2) ∧
      TauCeti.IsSubmodular
        (varObsLogDetERealFn nonlinReactionField nonlinReactionSensors nonlinReactionX0 2) :=
  ⟨isPolymatroidFn_varObsTraceFn _ _ _ _,
   isPolymatroidFn_varObsRankFn _ _ _ _,
   isPolymatroidFn_varObsRegLogDetFn Matrix.PosDef.one _ _ _ _,
   isSubmodular_varObsLogDetERealFn _ _ _ _⟩

private lemma posDef_diag2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Matrix.diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> simpa using ‹_›

private lemma not_posDef_diag2_right_zero (a : ℝ) :
    ¬ (Matrix.diagonal ![a, 0] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [Matrix.posDef_diagonal_iff]; push Not; exact ⟨1, by simp⟩

private lemma not_posDef_diag2_left_zero (b : ℝ) :
    ¬ (Matrix.diagonal ![0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  rw [Matrix.posDef_diagonal_iff]; push Not; exact ⟨0, by simp⟩

private lemma not_posDef_zero2 : ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  have h0 : (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h0]; exact not_posDef_diag2_right_zero 0

/-- **Genuine nonlinear counterexample for totalized real `log det`**:
on `nonlinReactionField` starting inside the compact forward-invariant box `[-1 / 2, 0]^2`,
`S ↦ Real.log (paramVarObsGramian ... S).det` fails both monotonicity and submodularity on
rank-deficient subsets. -/
theorem nonlinReaction_varObsLogDetReal_not_monotone_and_not_isSubmodular :
    (∃ K, IsCompact K ∧ IsForwardInvariant nonlinReactionField K ∧
        ∀ k, stateTraj nonlinReactionField nonlinReactionX0 k ∈ K) ∧
      ¬ Monotone (fun S : Finset (Fin 3) ↦
        Real.log (paramVarObsGramian nonlinReactionField nonlinReactionSensors
          nonlinReactionX0 2 S).det) ∧
      ¬ TauCeti.IsSubmodular (fun S : Finset (Fin 3) ↦
        Real.log (paramVarObsGramian nonlinReactionField nonlinReactionSensors
          nonlinReactionX0 2 S).det) := by
  have hsum01 :
      paramVarObsGramian nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 {0, 1} =
        Matrix.diagonal ![(25 / 256 : ℝ), (5 / 64 : ℝ)] := by
    rw [paramVarObsGramian_def, Finset.sum_pair (by decide),
      sensorGramianAtom_nonlinReactionSensors 0, sensorGramianAtom_nonlinReactionSensors 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsum02 :
      paramVarObsGramian nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 {0, 2} =
        Matrix.diagonal ![(25 / 256 : ℝ), (20 : ℝ)] := by
    rw [paramVarObsGramian_def, Finset.sum_pair (by decide),
      sensorGramianAtom_nonlinReactionSensors 0, sensorGramianAtom_nonlinReactionSensors 2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsum0 :
      paramVarObsGramian nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 {0} =
        Matrix.diagonal ![(25 / 256 : ℝ), 0] := by
    rw [paramVarObsGramian_singleton, sensorGramianAtom_nonlinReactionSensors 0]; simp
  have hsum2 :
      paramVarObsGramian nonlinReactionField nonlinReactionSensors nonlinReactionX0 2 {2} =
        Matrix.diagonal ![0, (20 : ℝ)] := by
    rw [paramVarObsGramian_singleton, sensorGramianAtom_nonlinReactionSensors 2]; simp
  obtain ⟨hKcomp, hKinv, _, hKtraj⟩ := nonlinReaction_compact_forwardInvariant
  refine ⟨⟨_, hKcomp, hKinv, hKtraj⟩, ?_, ?_⟩
  · intro hmono
    have hle := hmono (Finset.empty_subset ({0, 1} : Finset (Fin 3)))
    dsimp only at hle
    rw [paramVarObsGramian_empty, Matrix.det_zero, Real.log_zero, hsum01, Matrix.det_diagonal,
      Fin.prod_univ_two] at hle
    have hneg : Real.log ((25 / 256 : ℝ) * (5 / 64 : ℝ)) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    linarith
  · intro hsub
    have h := hsub.apply ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3))
    have hU : ({0} : Finset (Fin 3)) ⊔ {2} = {0, 2} := by decide
    have hI : ({0} : Finset (Fin 3)) ⊓ {2} = ∅ := by decide
    rw [hU, hI, paramVarObsGramian_empty, Matrix.det_zero, Real.log_zero, hsum02, hsum0, hsum2,
      Matrix.det_diagonal, Matrix.det_diagonal, Matrix.det_diagonal, Fin.prod_univ_two,
      Fin.prod_univ_two, Fin.prod_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
      zero_mul, Real.log_zero, add_zero] at h
    have hpos : 0 < Real.log ((25 / 256 : ℝ) * (20 : ℝ)) := Real.log_pos (by norm_num)
    linarith

/-- **Universal real-constant obstruction on the variational Gramian**: for every finite constant
`c₀ : ℝ` assigned to singular variational Gramians, there is a sensor family on
`nonlinReactionField` (whose trajectory stays inside the compact forward-invariant box
`[-1 / 2, 0]^2`) for which the resulting real `log det` fails both monotonicity and
submodularity. -/
theorem forall_const_exists_varObsLogDetExt_not_monotone_and_not_isSubmodular (c₀ : ℝ)
    [DecidablePred (Matrix.PosDef : Matrix (Fin 2) (Fin 2) ℝ → Prop)] :
    (∃ K, IsCompact K ∧ IsForwardInvariant nonlinReactionField K ∧
        ∀ k, stateTraj nonlinReactionField nonlinReactionX0 k ∈ K) ∧
      ∃ c : Fin 3 → (Fin 2 → ℝ),
        ¬ Monotone (fun S : Finset (Fin 3) ↦
            if (paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 S).PosDef then
              Real.log (paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 S).det
            else c₀) ∧
        ¬ TauCeti.IsSubmodular (fun S : Finset (Fin 3) ↦
            if (paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 S).PosDef then
              Real.log (paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 S).det
            else c₀) := by
  let a : ℝ := Real.exp (-|c₀| - 1)
  let b : ℝ := Real.exp (2 * |c₀| + 2)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  let u₀ : ℝ := Real.sqrt (a / (25 / 16))
  let v₁ : ℝ := Real.sqrt (a / (5 / 4))
  let v₂ : ℝ := Real.sqrt (b / (5 / 4))
  let c : Fin 3 → (Fin 2 → ℝ) := ![ ![u₀, 0], ![0, v₁], ![0, v₂] ]
  have ha25 : (25 / 16 : ℝ) * u₀ ^ 2 = a := by rw [Real.sq_sqrt (by positivity)]; ring
  have ha5 : (5 / 4 : ℝ) * v₁ ^ 2 = a := by rw [Real.sq_sqrt (by positivity)]; ring
  have hb5 : (5 / 4 : ℝ) * v₂ ^ 2 = b := by rw [Real.sq_sqrt (by positivity)]; ring
  have hatom : ∀ j : Fin 3,
      sensorGramianAtom nonlinReactionField c nonlinReactionX0 2 j =
        (![Matrix.diagonal ![a, 0], Matrix.diagonal ![0, a], Matrix.diagonal ![0, b]] :
          Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) j := by
    intro j
    have hu : ∀ (w : Fin 2 → ℝ), c j = w →
        sensorGramianAtom nonlinReactionField c nonlinReactionX0 2 j =
          sensorGramianAtom nonlinReactionField (fun _ : Unit ↦ w) nonlinReactionX0 2 () := by
      intro w hw; simp [sensorGramianAtom_def, hw]
    fin_cases j
    · rw [hu ![u₀, 0] rfl, sensorGramianAtom_nonlinReaction_zero u₀, ha25]; simp
    · rw [hu ![0, v₁] rfl, sensorGramianAtom_nonlinReaction_one v₁, ha5]; simp
    · rw [hu ![0, v₂] rfl, sensorGramianAtom_nonlinReaction_one v₂, hb5]; simp
  have hsum01 : paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 {0, 1} =
      Matrix.diagonal ![a, a] := by
    rw [paramVarObsGramian_def, Finset.sum_pair (by decide), hatom 0, hatom 1]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsum02 : paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 {0, 2} =
      Matrix.diagonal ![a, b] := by
    rw [paramVarObsGramian_def, Finset.sum_pair (by decide), hatom 0, hatom 2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsum0 : paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 {0} =
      Matrix.diagonal ![a, 0] := by rw [paramVarObsGramian_singleton, hatom 0]; simp
  have hsum2 : paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 {2} =
      Matrix.diagonal ![0, b] := by rw [paramVarObsGramian_singleton, hatom 2]; simp
  obtain ⟨hKcomp, hKinv, _, hKtraj⟩ := nonlinReaction_compact_forwardInvariant
  refine ⟨⟨_, hKcomp, hKinv, hKtraj⟩, c, fun hmono ↦ ?_, fun hsub ↦ ?_⟩
  · have hle := hmono (Finset.empty_subset ({0, 1} : Finset (Fin 3)))
    dsimp only at hle
    have hnpdE : ¬ (paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 ∅).PosDef := by
      rw [paramVarObsGramian_empty]; exact not_posDef_zero2
    have hpd01 : (paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 {0, 1}).PosDef :=
      hsum01 ▸ posDef_diag2 ha ha
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnpdE,
      ite_eq_left_iff.mpr fun h ↦ absurd hpd01 h, hsum01, Matrix.det_diagonal,
      Fin.prod_univ_two] at hle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    have hlog : Real.log (a * a) = 2 * (-|c₀| - 1) := by
      rw [Real.log_mul ha.ne' ha.ne', Real.log_exp]; ring
    rw [hlog] at hle
    linarith [neg_abs_le c₀, le_abs_self c₀]
  · have h := hsub.apply ({0} : Finset (Fin 3)) ({2} : Finset (Fin 3))
    have hU : ({0} : Finset (Fin 3)) ⊔ {2} = {0, 2} := by decide
    have hI : ({0} : Finset (Fin 3)) ⊓ {2} = ∅ := by decide
    rw [hU, hI] at h
    have hpd02 : (paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 {0, 2}).PosDef :=
      hsum02 ▸ posDef_diag2 ha hb
    have hnpdE : ¬ (paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 ∅).PosDef := by
      rw [paramVarObsGramian_empty]; exact not_posDef_zero2
    have hnpd0 : ¬ (paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 {0}).PosDef :=
      hsum0 ▸ not_posDef_diag2_right_zero a
    have hnpd2 : ¬ (paramVarObsGramian nonlinReactionField c nonlinReactionX0 2 {2}).PosDef :=
      hsum2 ▸ not_posDef_diag2_left_zero b
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hpd02 h,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnpdE,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnpd0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnpd2,
      hsum02, Matrix.det_diagonal, Fin.prod_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
    have hlog : Real.log (a * b) = |c₀| + 1 := by
      rw [Real.log_mul ha.ne' hb.ne', Real.log_exp, Real.log_exp]; ring
    rw [hlog] at h
    linarith [le_abs_self c₀]

end CombustionObserver

end Papers.arxiv_2408_03833
