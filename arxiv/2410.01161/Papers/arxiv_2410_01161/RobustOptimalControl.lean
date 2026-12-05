module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Syed A. Shah, Anatoly
   Zlotnik, Andrei Piryatinski, "Robust Quantum Gate Preparation in Open Environments",
   arXiv:2410.01161v2, https://arxiv.org/abs/2410.01161v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01161.LegendreGalerkin
public import Papers.arxiv_2410_01161.LindbladVectorization
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.AtTopBot.Field

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Robust Open-Loop Quantum Control, Time Discretization, and Reduction to GRAPE

Formalizes Section III (`\label{sec:control_algorithm}`) and the Legendre coefficient recovery
relation of Baker, Shah, Zlotnik, and Piryatinski:
1. Bivariate Legendre-Galerkin mode extraction (`\label{eq:expansion_coefficients}`), skew-symmetry
   of closed-system ($\gamma = 0$) two-qubit and tensor-Galerkin generators, and orthogonality /
   Euclidean-norm preservation of discrete-time step propagators $U_k = \exp(\Delta t\, G_k)$.
2. Control problem formulation (`\label{eq:initial_cond}`, `\label{eq:control_inequalities}`,
   `\label{eq:ocp}`), equivalence of inner-product and Euclidean-error objectives on constant-norm
   trajectories, piecewise-constant time discretization (`\label{eq:unitary_matrix}`,
   `\label{eq:unitary_evolution}`), exact propagator chain-rule sensitivity
   (`\label{eq:unitary_evolution_derivative}`), commuting-generator exponential derivative
   (`\label{eq:approx_derivative}`), and approximate GRAPE Jacobian $Q$
   (`\label{eq:linear_transition}`).
3. Iterative quadratic programs (`\label{eq:quadratic_program_inner_prod}` and
   `\label{eq:quadratic_program_error}`), closed-form global optimality and uniqueness of the
   gradient ascent update $\delta\vec{u} = \lambda^{-1} Q^\top \vec{x}_T$ and Levenberg update
   $\delta\vec{u} = -(Q^\top Q + \lambda I)^{-1} Q^\top (\vec{x}_K - \vec{x}_T)$ for all
   $\lambda > 0$, vanishing perturbation norm as $\lambda \to \infty$, and Proposition 1
   (`proposition_1_reduction_to_grape_and_levenberg`) establishing exact reduction to GRAPE and
   Levenberg updates when $N_\alpha = N_\beta = 0$ and signal constraints are relaxed.

## Main declarations

- `Papers.«arxiv-2410.01161».integral_truncatedLegendreState_mul`: orthonormal Legendre mode
  recovery (`\label{eq:expansion_coefficients}`).
- `Papers.«arxiv-2410.01161».galerkinStepGenerator_zero_decoherence_transpose`,
  `stepPropagator_transpose_mul_self_of_skewSymm`, `discreteTerminalState_dotProduct_self`:
  skew-symmetry and orthogonality of closed-system step propagators.
- `Papers.«arxiv-2410.01161».ControlChannel`, `DiscreteControl`, `IsAdmissibleControl`,
  `stepPropagator`, `discreteTerminalState`, `hasDerivAt_discreteTerminalState_update`,
  `hasDerivAt_exp_add_smul_of_commute`, `grapeSensitivityCol`, `grapeJacobian`: discrete-time
  propagators and GRAPE sensitivity Jacobian.
- `Papers.«arxiv-2410.01161».innerProdObjective`, `errorNormSqObjective`,
  `innerProdObjective_le_iff_errorNormSqObjective_le`: objective equivalence theorem.
- `Papers.«arxiv-2410.01161».qpInnerProdObj`, `grapeGradientUpdate`,
  `isGlobalMax_grapeGradientUpdate`, `qpErrorObj`, `levenbergUpdate`,
  `isGlobalMin_levenbergUpdate`, `proposition_1_reduction_to_grape_and_levenberg`: unconstrained
  QP optimality and reduction to GRAPE.

## Source correspondence

- `ACC2024.tex`:
  - Eq. `\label{eq:expansion_coefficients}`: `integral_truncatedLegendreState_mul`.
  - Section `\label{sec:control_algorithm}`, Subsection "Control Formulation"
    (`\label{eq:initial_cond}`, `\label{eq:control_inequalities}`, `\label{eq:ocp}`):
    `IsAdmissibleControl`, `innerProdObjective`, `errorNormSqObjective`,
    `innerProdObjective_le_iff_errorNormSqObjective_le`.
  - Subsection "Time Discretization and Linearization" (`\label{eq:unitary_matrix}`,
    `\label{eq:unitary_evolution}`, `\label{eq:unitary_evolution_derivative}`,
    `\label{eq:approx_derivative}`, `\label{eq:linear_transition}`): `stepPropagator`,
    `discreteTerminalState`, `hasDerivAt_discreteTerminalState_update`,
    `hasDerivAt_exp_add_smul_of_commute`, `grapeSensitivityCol`, `grapeJacobian`.
  - Subsection "Iterative Quadratic Programming" (`\label{eq:quadratic_program_inner_prod}`,
    `\label{eq:quadratic_program_error}`, Proposition 1): `qpInnerProdObj`, `grapeGradientUpdate`,
    `isGlobalMax_grapeGradientUpdate`, `qpErrorObj`, `levenbergUpdate`,
    `isGlobalMin_levenbergUpdate`, `proposition_1_reduction_to_grape_and_levenberg`.

-/

public section

open Matrix Filter
open scoped Kronecker Topology

namespace Papers.arxiv_2410_01161

/-! ### 1. Bivariate Legendre Mode Extraction and Closed-System Skew-Symmetry -/

/-- Orthonormal Legendre mode extraction (`ACC2024.tex`, `\label{eq:expansion_coefficients}`):
integrating a truncated bivariate Legendre expansion against $L_p(a) L_q(b)$ over $[-1, 1]^2$
recovers the $(p, q)$ mode vector $\vec{x}_{p,q}$. -/
theorem integral_truncatedLegendreState_mul {Nα Nβ : ℕ} {ι : Type*}
    (x : GalerkinIdx Nα Nβ ι → ℝ) (p : Fin (Nα + 1)) (q : Fin (Nβ + 1)) (r : ι) :
    (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
      truncatedLegendreState x a b r * stdLegendreBasis p.1 a * stdLegendreBasis q.1 b) =
    x ((p, q), r) := by
  have hinner : ∀ a : ℝ,
      (∫ b in (-1 : ℝ)..1,
        truncatedLegendreState x a b r * stdLegendreBasis p.1 a * stdLegendreBasis q.1 b) =
      ∑ p' : Fin (Nα + 1),
        (x ((p', q), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) := by
    intro a
    have hexp : (fun b : ℝ ↦
        truncatedLegendreState x a b r * stdLegendreBasis p.1 a * stdLegendreBasis q.1 b) =
        fun b : ℝ ↦ ∑ p' : Fin (Nα + 1), ∑ q' : Fin (Nβ + 1),
          (x ((p', q'), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) *
            (stdLegendreBasis q'.1 b * stdLegendreBasis q.1 b) := by
      ext b
      rw [truncatedLegendreState_def, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ ↦ by ring
    have hint_b : ∀ (p' : Fin (Nα + 1)) (q' : Fin (Nβ + 1)),
        IntervalIntegrable (fun b : ℝ ↦
          (x ((p', q'), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) *
            (stdLegendreBasis q'.1 b * stdLegendreBasis q.1 b))
          MeasureTheory.volume (-1) 1 := fun p' q' ↦
      (continuous_const.mul ((continuous_stdLegendreBasis _).mul
        (continuous_stdLegendreBasis _))).intervalIntegrable _ _
    have hint_p' : ∀ p' : Fin (Nα + 1),
        IntervalIntegrable (fun b : ℝ ↦ ∑ q' : Fin (Nβ + 1),
          (x ((p', q'), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) *
            (stdLegendreBasis q'.1 b * stdLegendreBasis q.1 b))
          MeasureTheory.volume (-1) 1 := by
      intro p'
      have hsum : (∑ q' : Fin (Nβ + 1), fun b : ℝ ↦
            (x ((p', q'), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) *
              (stdLegendreBasis q'.1 b * stdLegendreBasis q.1 b)) =
          fun b : ℝ ↦ ∑ q' : Fin (Nβ + 1),
            (x ((p', q'), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) *
              (stdLegendreBasis q'.1 b * stdLegendreBasis q.1 b) := by
        ext b; simp [Finset.sum_apply]
      rw [← hsum]
      exact IntervalIntegrable.sum Finset.univ fun q' _ ↦ hint_b p' q'
    rw [hexp, intervalIntegral.integral_finsetSum fun p' _ ↦ hint_p' p']
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun q' _ ↦ hint_b p' q']
    have hq : (∑ q' : Fin (Nβ + 1), ∫ b in (-1 : ℝ)..1,
          (x ((p', q'), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) *
            (stdLegendreBasis q'.1 b * stdLegendreBasis q.1 b)) =
          ∑ q' : Fin (Nβ + 1),
            (if q' = q then
              x ((p', q), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a
            else 0) := by
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_stdLegendreBasis_mul q'.1 q.1]
      by_cases hqq' : q' = q
      · subst hqq'; simp
      · have hne : q'.1 ≠ q.1 := Fin.val_ne_of_ne hqq'
        simp [hqq', hne]
    rw [hq, Finset.sum_ite_eq' Finset.univ q]
    simp
  simp_rw [hinner]
  have hint_a : ∀ p' : Fin (Nα + 1),
      IntervalIntegrable (fun a : ℝ ↦
        x ((p', q), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a)
        MeasureTheory.volume (-1) 1 := fun p' ↦
    ((continuous_const.mul (continuous_stdLegendreBasis _)).mul
      (continuous_stdLegendreBasis _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum fun p' _ ↦ hint_a p']
  have hp : (∑ p' : Fin (Nα + 1), ∫ a in (-1 : ℝ)..1,
        x ((p', q), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) =
        ∑ p' : Fin (Nα + 1), if p' = p then x ((p, q), r) else 0 := by
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    have hmul : (fun a : ℝ ↦ x ((p', q), r) * stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) =
        fun a : ℝ ↦ x ((p', q), r) * (stdLegendreBasis p'.1 a * stdLegendreBasis p.1 a) := by
      ext a; ring
    rw [hmul, intervalIntegral.integral_const_mul, integral_stdLegendreBasis_mul p'.1 p.1]
    by_cases hpp' : p' = p
    · subst hpp'; simp
    · have hne : p'.1 ≠ p.1 := Fin.val_ne_of_ne hpp'
      simp [hpp', hne]
  rw [hp, Finset.sum_ite_eq' Finset.univ p]
  simp

/-- The Kronecker product of a symmetric matrix and a skew-symmetric matrix is skew-symmetric. -/
theorem kronecker_transpose_of_isSymm_of_skewSymm {m n : Type*}
    {C : Matrix m m ℝ} (hC : C.IsSymm) {M : Matrix n n ℝ} (hM : Mᵀ = -M) :
    (C ⊗ₖ M)ᵀ = -(C ⊗ₖ M) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have hCij : C j₁ i₁ = C i₁ j₁ := congrFun (congrFun hC.eq i₁) j₁
  have hMij : M j₂ i₂ = -M i₂ j₂ := congrFun (congrFun hM i₂) j₂
  simp [transpose_apply, kroneckerMap_apply, hCij, hMij]

/-- At $\gamma = 0$, the Legendre-Galerkin drift matrix $A$ is skew-symmetric. -/
theorem galerkinDriftMat_zero_decoherence_transpose (Nα Nβ : ℕ) (αMin αMax J : ℝ) :
    (galerkinDriftMat Nα Nβ αMin αMax (trueDriftMat J 0))ᵀ =
      -galerkinDriftMat Nα Nβ αMin αMax (trueDriftMat J 0) := by
  have hsym : ((legendreTridiagMat Nα αMin αMax) ⊗ₖ
      (1 : Matrix (Fin (Nβ + 1)) (Fin (Nβ + 1)) ℝ)).IsSymm := by
    ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    have hp : legendreTridiagMat Nα αMin αMax p₂ p₁ = legendreTridiagMat Nα αMin αMax p₁ p₂ :=
      congrFun (congrFun (legendreTridiagMat_isSymm Nα αMin αMax).eq p₁) p₂
    simp [transpose_apply, kroneckerMap_apply, Matrix.one_apply, hp, eq_comm]
  exact kronecker_transpose_of_isSymm_of_skewSymm hsym (trueDriftMat_zero_transpose J)

/-- For any skew-symmetric control matrix $\mathcal{B}$, the Legendre-Galerkin control matrix
$B_n^m$ is skew-symmetric. -/
theorem galerkinCtrlMat_transpose_of_skewSymm (Nα Nβ : ℕ) (βMin βMax : ℝ) {ι : Type*}
    {ℬ : Matrix ι ι ℝ} (hℬ : ℬᵀ = -ℬ) :
    (galerkinCtrlMat Nα Nβ βMin βMax ℬ)ᵀ = -galerkinCtrlMat Nα Nβ βMin βMax ℬ := by
  have hsym : ((1 : Matrix (Fin (Nα + 1)) (Fin (Nα + 1)) ℝ) ⊗ₖ
      (legendreTridiagMat Nβ βMin βMax)).IsSymm := by
    ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    have hq : legendreTridiagMat Nβ βMin βMax q₂ q₁ = legendreTridiagMat Nβ βMin βMax q₁ q₂ :=
      congrFun (congrFun (legendreTridiagMat_isSymm Nβ βMin βMax).eq q₁) q₂
    simp [transpose_apply, kroneckerMap_apply, Matrix.one_apply, hq, eq_comm]
  exact kronecker_transpose_of_isSymm_of_skewSymm hsym hℬ

/-! ### 2. Discrete-Time Bilinear Control System, Propagators, and GRAPE Jacobian -/

/-- Index type for the four local electromagnetic control signals $(u_1^x, u_1^y, u_2^x, u_2^y)$. -/
inductive ControlChannel : Type
  | u1x
  | u1y
  | u2x
  | u2y
  deriving DecidableEq

instance : Fintype ControlChannel where
  elems := {.u1x, .u1y, .u2x, .u2y}
  complete c := by cases c <;> simp

/-- Piecewise-constant discrete control signal $\vec{u} \in \mathbb{R}^{4K}$ over $K$ uniform
time steps of duration $\Delta t = T / K$. -/
abbrev DiscreteControl (K : ℕ) := Fin K → ControlChannel → ℝ

/-- Equivalence flattening `DiscreteControl K` to `(Fin K × ControlChannel) → ℝ`. -/
def discreteControlEquiv (K : ℕ) : DiscreteControl K ≃ (Fin K × ControlChannel → ℝ) where
  toFun u p := u p.1 p.2
  invFun v k c := v (k, c)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Signal amplitude and discrete slew-rate restrictions (`ACC2024.tex`,
`\label{eq:control_inequalities}`):
$u_{\min} \le u_n^m(t_k) \le u_{\max}$ for all $k$ and
$\Delta u_{\min} \Delta t \le u_n^m(t_{k+1}) - u_n^m(t_k) \le \Delta u_{\max} \Delta t$ for
$k + 1 < K$. -/
def IsAdmissibleControl {K : ℕ} (uMin uMax duMin duMax Δt : ℝ) (u : DiscreteControl K) : Prop :=
  (∀ (k : Fin K) (c : ControlChannel), uMin ≤ u k c ∧ u k c ≤ uMax) ∧
  (∀ (k : ℕ) (hk : k + 1 < K) (c : ControlChannel),
    duMin * Δt ≤ u ⟨k + 1, hk⟩ c - u ⟨k, by omega⟩ c ∧
    u ⟨k + 1, hk⟩ c - u ⟨k, by omega⟩ c ≤ duMax * Δt)

/-- Unfolding characterization of `IsAdmissibleControl`. -/
@[simp]
theorem isAdmissibleControl_iff {K : ℕ} (uMin uMax duMin duMax Δt : ℝ) (u : DiscreteControl K) :
    IsAdmissibleControl uMin uMax duMin duMax Δt u ↔
      (∀ (k : Fin K) (c : ControlChannel), uMin ≤ u k c ∧ u k c ≤ uMax) ∧
      (∀ (k : ℕ) (hk : k + 1 < K) (c : ControlChannel),
        duMin * Δt ≤ u ⟨k + 1, hk⟩ c - u ⟨k, by omega⟩ c ∧
        u ⟨k + 1, hk⟩ c - u ⟨k, by omega⟩ c ≤ duMax * Δt) :=
  Iff.rfl

/-- Generator matrix $G_k = A + \sum_{c} u_{k, c} B_c$ on time interval $[t_k, t_{k+1})$. -/
def stepGenerator {ι : Type*} (A : Matrix ι ι ℝ) (B : ControlChannel → Matrix ι ι ℝ)
    (uk : ControlChannel → ℝ) : Matrix ι ι ℝ :=
  A + ∑ c : ControlChannel, uk c • B c

/-- Step matrix exponential propagator (`ACC2024.tex`, `\label{eq:unitary_matrix}`):
$$U_k = \exp\!\left(\Delta t \left(A + \sum_{c} u_{k, c} B_c\right)\right).$$ -/
noncomputable def stepPropagator {ι : Type*} [Fintype ι] [DecidableEq ι] (Δt : ℝ)
    (A : Matrix ι ι ℝ) (B : ControlChannel → Matrix ι ι ℝ)
    (uk : ControlChannel → ℝ) : Matrix ι ι ℝ :=
  NormedSpace.exp (Δt • stepGenerator A B uk)

/-- Whenever a real generator matrix $G$ is skew-symmetric ($G^\top = -G$), its matrix exponential
$U = \exp(\Delta t\, G)$ is orthogonal: $U^\top U = I$. -/
theorem exp_smul_transpose_mul_self_of_skewSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δt : ℝ) {G : Matrix ι ι ℝ} (hG : Gᵀ = -G) :
    (NormedSpace.exp (Δt • G))ᵀ * NormedSpace.exp (Δt • G) = 1 := by
  have hcomm : Commute (-(Δt • G)) (Δt • G) := (Commute.refl (Δt • G)).neg_left
  rw [← Matrix.exp_transpose, transpose_smul, hG, smul_neg,
    ← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]

/-- Discrete-time state trajectory $\vec{x}_m = U_{m-1} \cdots U_0 \vec{x}_0$ at step $m \le K$
(`ACC2024.tex`, `\label{eq:unitary_evolution}`). -/
def discreteStateAt {ι : Type*} [Fintype ι] (K : ℕ) (U : Fin K → Matrix ι ι ℝ)
    (x0 : ι → ℝ) : ℕ → ι → ℝ
  | 0 => x0
  | m + 1 => if hm : m < K then U ⟨m, hm⟩ *ᵥ discreteStateAt K U x0 m else discreteStateAt K U x0 m

/-- Terminal discrete-time state $\vec{x}_K = U_{K-1} U_{K-2} \cdots U_0 \vec{x}_0$
(`ACC2024.tex`, `\label{eq:unitary_evolution}`). -/
def discreteTerminalState {ι : Type*} [Fintype ι] (K : ℕ) (U : Fin K → Matrix ι ι ℝ)
    (x0 : ι → ℝ) : ι → ℝ :=
  discreteStateAt K U x0 K

/-- If every step propagator $U_k$ is orthogonal ($U_k^\top U_k = I$), then the terminal state
$\vec{x}_K$ preserves the Euclidean norm squared of the initial state $\vec{x}_0$. -/
theorem discreteTerminalState_dotProduct_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (U : Fin K → Matrix ι ι ℝ)
    (hU : ∀ k : Fin K, (U k)ᵀ * U k = 1) (x0 : ι → ℝ) :
    discreteTerminalState K U x0 ⬝ᵥ discreteTerminalState K U x0 = x0 ⬝ᵥ x0 := by
  suffices h : ∀ m : ℕ, discreteStateAt K U x0 m ⬝ᵥ discreteStateAt K U x0 m = x0 ⬝ᵥ x0 from h K
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [discreteStateAt]
    split_ifs with hm
    · calc (U ⟨m, hm⟩ *ᵥ discreteStateAt K U x0 m) ⬝ᵥ (U ⟨m, hm⟩ *ᵥ discreteStateAt K U x0 m)
          = discreteStateAt K U x0 m ⬝ᵥ
              (((U ⟨m, hm⟩)ᵀ * U ⟨m, hm⟩) *ᵥ discreteStateAt K U x0 m) := by
            rw [← mulVec_mulVec, dotProduct_mulVec _ (U ⟨m, hm⟩)ᵀ,
              ← mulVec_transpose, transpose_transpose]
        _ = discreteStateAt K U x0 m ⬝ᵥ discreteStateAt K U x0 m := by
            rw [hU ⟨m, hm⟩, one_mulVec]
        _ = x0 ⬝ᵥ x0 := ih
    · exact ih

/-- Prefix propagator product $U_{m-1} \cdots U_0$ for $m \le K$. -/
def propagatorPrefix {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ℕ)
    (U : Fin K → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | m + 1 => if hm : m < K then U ⟨m, hm⟩ * propagatorPrefix K U m else propagatorPrefix K U m

/-- Suffix propagator product $U_{K-1} \cdots U_m$ for $m \le K$. -/
def propagatorSuffix {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (K : ℕ) → (Fin K → Matrix ι ι ℝ) → ℕ → Matrix ι ι ℝ
  | 0, _, _ => 1
  | K + 1, U, m =>
    if m ≤ K then U (Fin.last K) * propagatorSuffix K (fun j ↦ U j.castSucc) m else 1

private lemma discreteStateAt_eq_propagatorPrefix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (U : Fin K → Matrix ι ι ℝ) (x0 : ι → ℝ) (m : ℕ) :
    discreteStateAt K U x0 m = propagatorPrefix K U m *ᵥ x0 := by
  induction m with
  | zero => simp [discreteStateAt, propagatorPrefix]
  | succ m ih =>
    simp only [discreteStateAt, propagatorPrefix]
    split_ifs with hm
    · rw [ih, mulVec_mulVec]
    · exact ih

private lemma propagatorPrefix_eq_of_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (U V : Fin K → Matrix ι ι ℝ) (m : ℕ)
    (hUV : ∀ j : Fin K, j.1 < m → U j = V j) :
    propagatorPrefix K U m = propagatorPrefix K V m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [propagatorPrefix]
    split_ifs with hm
    · rw [hUV ⟨m, hm⟩ (Nat.lt_succ_self m),
        ih fun j hj ↦ hUV j (Nat.lt_succ_of_lt hj)]
    · exact ih fun j hj ↦ hUV j (Nat.lt_succ_of_lt hj)

private lemma propagatorSuffix_eq_of_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (U V : Fin K → Matrix ι ι ℝ) (m : ℕ)
    (hUV : ∀ j : Fin K, m ≤ j.1 → U j = V j) :
    propagatorSuffix K U m = propagatorSuffix K V m := by
  induction K generalizing m with
  | zero => rfl
  | succ K ih =>
    simp only [propagatorSuffix]
    split_ifs with hm
    · rw [hUV (Fin.last K) hm, ih (fun j ↦ U j.castSucc) (fun j ↦ V j.castSucc) m
        fun j hj ↦ hUV j.castSucc hj]
    · rfl

private lemma propagatorPrefix_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (U : Fin K → Matrix ι ι ℝ) (k : Fin K) (m : ℕ) (hkm : k.1 < m) (hmK : m ≤ K) :
    propagatorPrefix K U m =
      propagatorSuffix m (fun j ↦ U ⟨j.1, lt_of_lt_of_le j.2 hmK⟩) (k.1 + 1) *
        U k * propagatorPrefix K U k.1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hm_lt : m < K := Nat.lt_of_succ_le hmK
    simp only [propagatorPrefix, hm_lt, ↓reduceDIte, propagatorSuffix]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · have hle : k.1 + 1 ≤ m := hlt
      simp only [hle, ↓reduceIte]
      rw [ih hlt (le_of_lt hm_lt), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      rfl
    · have hnotle : ¬ (k.1 + 1 ≤ k.1) := by omega
      simp only [hnotle, ↓reduceIte, Matrix.one_mul]

/-- Exact factorization of the total propagator product around step `k`:
$U_{K-1} \cdots U_0 = (U_{K-1} \cdots U_{k+1}) \, U_k \, (U_{k-1} \cdots U_0)$. -/
theorem discreteTerminalState_eq_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (U : Fin K → Matrix ι ι ℝ) (k : Fin K) (x0 : ι → ℝ) :
    discreteTerminalState K U x0 =
      (propagatorSuffix K U (k.1 + 1) * U k * propagatorPrefix K U k.1) *ᵥ x0 := by
  rw [discreteTerminalState, discreteStateAt_eq_propagatorPrefix_mulVec,
    propagatorPrefix_split K U k K k.2 (le_refl K)]

/-- **Exact Single-Step Propagator Sensitivity (`ACC2024.tex`,
`\label{eq:unitary_evolution_derivative}`)**:
when the $k$-th step propagator $M(s)$ varies smoothly while all other step propagators $U_j$
($j \ne k$) are held fixed,
$$\frac{d \vec{x}_K}{d s} = U_{K-1} \cdots U_{k+1} \frac{d M}{d s} U_{k-1} \cdots U_0 \vec{x}_0.$$
-/
theorem hasDerivAt_discreteTerminalState_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (U : Fin K → Matrix ι ι ℝ) (k : Fin K) (x0 : ι → ℝ)
    (M dM : ℝ → Matrix ι ι ℝ) (s0 : ℝ) (hM : HasDerivAt (M ·) (dM s0) s0) :
    HasDerivAt (fun s ↦ discreteTerminalState K (Function.update U k (M s)) x0)
      ((propagatorSuffix K U (k.1 + 1) * dM s0 * propagatorPrefix K U k.1) *ᵥ x0) s0 := by
  let basisVec : ι → ι → ι → ℝ := fun i j ↦
    (propagatorSuffix K U (k.1 + 1) * Matrix.single i j (1 : ℝ) *
      propagatorPrefix K U k.1) *ᵥ x0
  have hdecomp : ∀ A : Matrix ι ι ℝ,
      (propagatorSuffix K U (k.1 + 1) * A * propagatorPrefix K U k.1) *ᵥ x0 =
        ∑ i : ι, ∑ j : ι, A i j • basisVec i j := by
    intro A
    have hA : A = ∑ i : ι, ∑ j : ι, A i j • Matrix.single i j (1 : ℝ) := by
      ext a b
      simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_lhs => rw [hA]
    simp only [basisVec, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      sum_mulVec, smul_mulVec]
  have hfun : (fun s ↦ discreteTerminalState K (Function.update U k (M s)) x0) =
      fun s ↦ ∑ i : ι, ∑ j : ι, M s i j • basisVec i j := by
    ext s
    rw [discreteTerminalState_eq_factor K (Function.update U k (M s)) k x0]
    have hpre : propagatorPrefix K (Function.update U k (M s)) k.1 = propagatorPrefix K U k.1 :=
      propagatorPrefix_eq_of_lt K _ _ k.1 fun j hj ↦
        Function.update_of_ne (Fin.ne_of_lt hj) _ _
    have hsuf : propagatorSuffix K (Function.update U k (M s)) (k.1 + 1) =
        propagatorSuffix K U (k.1 + 1) :=
      propagatorSuffix_eq_of_ge K _ _ (k.1 + 1) fun j hj ↦
        Function.update_of_ne (Fin.ne_of_gt hj) _ _
    rw [hpre, hsuf, Function.update_self, hdecomp]
  have hM' : HasDerivAt (fun s (i : ι) (j : ι) ↦ M s i j) (fun (i : ι) (j : ι) ↦ dM s0 i j) s0 :=
    hM
  have hMi : ∀ i : ι, HasDerivAt (fun s (j : ι) ↦ M s i j) (fun (j : ι) ↦ dM s0 i j) s0 :=
    fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ (ι → ℝ)) i).hasFDerivAt.comp_hasDerivAt
        s0 hM'
  have hMij : ∀ i j : ι, HasDerivAt (fun s ↦ M s i j) (dM s0 i j) s0 :=
    fun i j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
        s0 (hMi i)
  have hsum_fn : (∑ i : ι, ∑ j : ι, fun y : ℝ ↦ M y i j • basisVec i j) =
      fun s : ℝ ↦ ∑ i : ι, ∑ j : ι, M s i j • basisVec i j := by
    ext s a; simp [Finset.sum_apply]
  rw [hfun, hdecomp, ← hsum_fn]
  exact HasDerivAt.sum fun i _ ↦ HasDerivAt.sum fun j _ ↦ (hMij i j).smul_const (basisVec i j)

/-- **Exact Exponential Derivative in the Commuting Regime (`ACC2024.tex`,
`\label{eq:approx_derivative}`)**: when $[G, B] = 0$, the directional derivative of
$\exp(\Delta t (G + s B))$ at $s = 0$ is identically $\Delta t\, B \exp(\Delta t\, G)$. -/
theorem hasDerivAt_exp_add_smul_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Δt : ℝ) {G B : Matrix ι ι ℝ} (hGB : Commute G B) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (Δt • (G + s • B)))
      (Δt • (B * NormedSpace.exp (Δt • G))) 0 := by
  open scoped Matrix.Norms.Operator in
  have hcomm : ∀ s : ℝ, Commute (Δt • G) ((s * Δt) • B) := fun s ↦
    (hGB.smul_left Δt).smul_right (s * Δt)
  have heq : (fun s : ℝ ↦ NormedSpace.exp (Δt • (G + s • B))) =
      fun s : ℝ ↦ NormedSpace.exp ((s * Δt) • B) * NormedSpace.exp (Δt • G) := by
    ext s
    have harg : Δt • (G + s • B) = Δt • G + (s * Δt) • B := by
      rw [smul_add, smul_smul, mul_comm]
    rw [harg, Matrix.exp_add_of_commute _ _ (hcomm s), (hcomm s).exp.eq]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ s * Δt) Δt 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const Δt
  have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s * Δt) • B))
      (Δt • (B * NormedSpace.exp (((0 : ℝ) * Δt) • B))) 0 :=
    HasDerivAt.scomp (0 : ℝ) (g₁ := fun u : ℝ ↦ NormedSpace.exp (u • B))
      (hasDerivAt_exp_smul_const' B ((0 : ℝ) * Δt)) h1
  have h3 := h2.mul_const (NormedSpace.exp (Δt • G))
  have h0 : (0 : ℝ) * Δt = 0 := zero_mul Δt
  rw [h0, zero_smul, NormedSpace.exp_zero, Matrix.mul_one, smul_mul_assoc] at h3
  exact h3

/-- Approximate GRAPE sensitivity column (`ACC2024.tex`, `\label{eq:approx_derivative}`):
$$\frac{\widetilde{\partial \vec{x}_K}}{\partial u_n^m(t_k)} =
U_{K-1} \cdots U_{k+1} (\Delta t\, B_n^m U_k) U_{k-1} \cdots U_0 \vec{x}_0.$$ -/
noncomputable def grapeSensitivityCol {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (Δt : ℝ) (A : Matrix ι ι ℝ) (B : ControlChannel → Matrix ι ι ℝ)
    (u : DiscreteControl K) (x0 : ι → ℝ) (k : Fin K) (c : ControlChannel) : ι → ℝ :=
  let U : Fin K → Matrix ι ι ℝ := fun j ↦ stepPropagator Δt A B (u j)
  (propagatorSuffix K U (k.1 + 1) * (Δt • (B c * U k)) * propagatorPrefix K U k.1) *ᵥ x0

/-- Approximate $N \times 4K$ GRAPE Jacobian matrix $Q = [Q_0, Q_1, \dots, Q_{K-1}]$
(`ACC2024.tex`, Eq. (18)). -/
noncomputable def grapeJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (Δt : ℝ) (A : Matrix ι ι ℝ) (B : ControlChannel → Matrix ι ι ℝ)
    (u : DiscreteControl K) (x0 : ι → ℝ) :
    Matrix ι (Fin K × ControlChannel) ℝ :=
  Matrix.of fun i p ↦ grapeSensitivityCol K Δt A B u x0 p.1 p.2 i

/-- Linearized terminal state perturbation $\delta \vec{x}_K = Q \, \delta \vec{u}$
(`ACC2024.tex`, `\label{eq:linear_transition}`). -/
def linearizedTerminalUpdate {ι m : Type*} [Fintype m]
    (Q : Matrix ι m ℝ) (δu : m → ℝ) : ι → ℝ :=
  Q *ᵥ δu

/-! ### 3. Optimal Control Objectives and Equivalence Theorem -/

/-- Inner-product minimization objective $-\langle \vec{x}_T | \vec{x}_K \rangle$
(`ACC2024.tex`, `\label{eq:ocp}`). -/
def innerProdObjective {ι : Type*} [Fintype ι] (xT xK : ι → ℝ) : ℝ :=
  -(xT ⬝ᵥ xK)

/-- Squared Euclidean error objective $\|\vec{x}_K - \vec{x}_T\|_2^2$
(`ACC2024.tex`, `\label{eq:ocp}`). -/
def errorNormSqObjective {ι : Type*} [Fintype ι] (xT xK : ι → ℝ) : ℝ :=
  (xK - xT) ⬝ᵥ (xK - xT)

/-- Exact Euclidean expansion connecting the squared error and inner-product objectives:
$$\|\vec{x}_K - \vec{x}_T\|_2^2 = \|\vec{x}_K\|_2^2 + \|\vec{x}_T\|_2^2 -
2\langle \vec{x}_T, \vec{x}_K \rangle.$$ -/
theorem errorNormSqObjective_eq {ι : Type*} [Fintype ι] (xT xK : ι → ℝ) :
    errorNormSqObjective xT xK =
      (xK ⬝ᵥ xK) + (xT ⬝ᵥ xT) + 2 * innerProdObjective xT xK := by
  simp only [errorNormSqObjective, innerProdObjective, dotProduct, Pi.sub_apply]
  calc ∑ i : ι, (xK i - xT i) * (xK i - xT i)
      = ∑ i : ι, (xK i * xK i + xT i * xT i + 2 * -(xT i * xK i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : ι, xK i * xK i) + (∑ i : ι, xT i * xT i) +
          2 * -(∑ i : ι, xT i * xK i) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_neg_distrib]

/-- **Objective Equivalence Theorem (`ACC2024.tex`, Section III-A)**:
whenever two terminal states $\vec{x}_{K,1}, \vec{x}_{K,2}$ have equal Euclidean norm squared
(in particular, for any two controls in a closed quantum system $\gamma = 0$), minimizing
$-\langle \vec{x}_T | \vec{x}_K \rangle$ is equivalent to minimizing
$\|\vec{x}_K - \vec{x}_T\|_2^2$. -/
theorem innerProdObjective_le_iff_errorNormSqObjective_le {ι : Type*} [Fintype ι]
    (xT xK₁ xK₂ : ι → ℝ) (hnorm : xK₁ ⬝ᵥ xK₁ = xK₂ ⬝ᵥ xK₂) :
    innerProdObjective xT xK₁ ≤ innerProdObjective xT xK₂ ↔
      errorNormSqObjective xT xK₁ ≤ errorNormSqObjective xT xK₂ := by
  rw [errorNormSqObjective_eq xT xK₁, errorNormSqObjective_eq xT xK₂, hnorm]
  constructor <;> intro h <;> linarith

/-! ### 4. Iterative Quadratic Programs, Global Optimality, and Proposition 1 -/

/-- Inner-product quadratic program objective (`ACC2024.tex`,
`\label{eq:quadratic_program_inner_prod}`):
$$J_{\mathrm{ip}}(\delta\vec{u}) = \langle \vec{x}_T | Q \, \delta\vec{u} \rangle -
\frac{1}{2}\lambda \|\delta\vec{u}\|_2^2.$$ -/
noncomputable def qpInnerProdObj {ι m : Type*} [Fintype ι] [Fintype m]
    (Q : Matrix ι m ℝ) (xT : ι → ℝ) (lam : ℝ) (du : m → ℝ) : ℝ :=
  (xT ⬝ᵥ (Q *ᵥ du)) - (1 / 2) * lam * (du ⬝ᵥ du)

/-- Unconstrained GRAPE gradient ascent perturbation (`ACC2024.tex`, Eq. (22)):
$$\delta \vec{u}_{\mathrm{grad}} = \frac{1}{\lambda} Q^\top \vec{x}_T.$$ -/
noncomputable def grapeGradientUpdate {ι m : Type*} [Fintype ι]
    (Q : Matrix ι m ℝ) (xT : ι → ℝ) (lam : ℝ) : m → ℝ :=
  lam⁻¹ • (Qᵀ *ᵥ xT)

/-- Exact quadratic completion-of-squares identity for `qpInnerProdObj` around
`grapeGradientUpdate`. -/
theorem qpInnerProdObj_sub_eq {ι m : Type*} [Fintype ι] [Fintype m]
    (Q : Matrix ι m ℝ) (xT : ι → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (du : m → ℝ) :
    qpInnerProdObj Q xT lam (grapeGradientUpdate Q xT lam) - qpInnerProdObj Q xT lam du =
      (lam / 2) * ((du - grapeGradientUpdate Q xT lam) ⬝ᵥ
        (du - grapeGradientUpdate Q xT lam)) := by
  set u0 : m → ℝ := grapeGradientUpdate Q xT lam
  have hu0 : lam • u0 = Qᵀ *ᵥ xT := by
    simp [u0, grapeGradientUpdate, smul_smul, mul_inv_cancel₀ hlam]
  have hlin : xT ⬝ᵥ (Q *ᵥ du) = (lam • u0) ⬝ᵥ du := by
    rw [hu0, dotProduct_mulVec xT Q du, ← mulVec_transpose Q xT]
  have hlin0 : xT ⬝ᵥ (Q *ᵥ u0) = (lam • u0) ⬝ᵥ u0 := by
    rw [hu0, dotProduct_mulVec xT Q u0, ← mulVec_transpose Q xT]
  rw [qpInnerProdObj, qpInnerProdObj, hlin, hlin0]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Global Optimality and Uniqueness of the GRAPE Gradient Update (`ACC2024.tex`, Eq. (22))**:
for every $\lambda > 0$, $\delta\vec{u}_{\mathrm{grad}} = \lambda^{-1} Q^\top \vec{x}_T$ is the
unique global maximizer of $J_{\mathrm{ip}}(\delta\vec{u})$ over all unconstrained perturbations. -/
theorem isGlobalMax_grapeGradientUpdate {ι m : Type*} [Fintype ι] [Fintype m]
    (Q : Matrix ι m ℝ) (xT : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) (du : m → ℝ) :
    qpInnerProdObj Q xT lam du ≤ qpInnerProdObj Q xT lam (grapeGradientUpdate Q xT lam) ∧
    (qpInnerProdObj Q xT lam du = qpInnerProdObj Q xT lam (grapeGradientUpdate Q xT lam) ↔
      du = grapeGradientUpdate Q xT lam) := by
  have hdiff := qpInnerProdObj_sub_eq Q xT (ne_of_gt hlam) du
  set d := du - grapeGradientUpdate Q xT lam
  have hnonneg : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (d j)
  constructor
  · have hpos : 0 ≤ (lam / 2) * (d ⬝ᵥ d) := mul_nonneg (by linarith) hnonneg
    linarith
  · constructor
    · intro heq
      have hzero : (lam / 2) * (d ⬝ᵥ d) = 0 := by linarith
      have hd0 : d ⬝ᵥ d = 0 := (mul_eq_zero.mp hzero).resolve_left (by linarith)
      have hall : ∀ j ∈ (Finset.univ : Finset m), d j * d j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (d j)).mp hd0
      ext j
      have hj := mul_self_eq_zero.mp (hall j (Finset.mem_univ j))
      exact sub_eq_zero.mp hj
    · intro h; subst h; rfl

/-- Induced-error quadratic program objective (`ACC2024.tex`,
`\label{eq:quadratic_program_error}`):
$$J_{\mathrm{err}}(\delta\vec{u}) = \frac{1}{2}\|Q\,\delta\vec{u} + \vec{x}_K - \vec{x}_T\|_2^2 +
\frac{1}{2}\lambda \|\delta\vec{u}\|_2^2.$$ -/
noncomputable def qpErrorObj {ι m : Type*} [Fintype ι] [Fintype m]
    (Q : Matrix ι m ℝ) (xK xT : ι → ℝ) (lam : ℝ) (du : m → ℝ) : ℝ :=
  (1 / 2) * ((Q *ᵥ du + xK - xT) ⬝ᵥ (Q *ᵥ du + xK - xT)) + (1 / 2) * lam * (du ⬝ᵥ du)

private lemma posDef_transpose_mul_self_add_smul_one {ι m : Type*} [Fintype ι] [Finite m]
    [DecidableEq m] (Q : Matrix ι m ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Qᵀ * Q + lam • (1 : Matrix m m ℝ)).PosDef := by
  have := Fintype.ofFinite m
  have hpsd : (Qᵀ * Q).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Q
  have hpd : (lam • (1 : Matrix m m ℝ)).PosDef := Matrix.PosDef.one.smul hlam
  rw [add_comm]
  exact hpd.add_posSemidef hpsd

private lemma isUnit_transpose_mul_self_add_smul_one {ι m : Type*} [Fintype ι] [Fintype m]
    [DecidableEq m] (Q : Matrix ι m ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Qᵀ * Q + lam • (1 : Matrix m m ℝ)) :=
  (posDef_transpose_mul_self_add_smul_one Q hlam).isUnit

/-- Unconstrained Levenberg damping update (`ACC2024.tex`, Eq. (23)):
$$\delta \vec{u}_{\mathrm{Lev}} = -(Q^\top Q + \lambda I)^{-1} Q^\top (\vec{x}_K - \vec{x}_T).$$ -/
noncomputable def levenbergUpdate {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (Q : Matrix ι m ℝ) (xK xT : ι → ℝ) (lam : ℝ) : m → ℝ :=
  -((Qᵀ * Q + lam • (1 : Matrix m m ℝ))⁻¹ *ᵥ (Qᵀ *ᵥ (xK - xT)))

/-- Exact normal equation satisfied by `levenbergUpdate` for all $\lambda > 0$:
$$(Q^\top Q + \lambda I)\,\delta\vec{u}_{\mathrm{Lev}} = -Q^\top (\vec{x}_K - \vec{x}_T).$$ -/
theorem normalEq_levenbergUpdate {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (Q : Matrix ι m ℝ) (xK xT : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (Qᵀ * Q + lam • (1 : Matrix m m ℝ)) *ᵥ levenbergUpdate Q xK xT lam =
      -(Qᵀ *ᵥ (xK - xT)) := by
  have hunit := isUnit_transpose_mul_self_add_smul_one Q hlam
  have hinv := (Qᵀ * Q + lam • (1 : Matrix m m ℝ)).mul_nonsing_inv
    ((Qᵀ * Q + lam • (1 : Matrix m m ℝ)).isUnit_iff_isUnit_det.mp hunit)
  simp only [levenbergUpdate, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, hinv,
    Matrix.one_mul]

/-- Exact quadratic completion-of-squares identity for `qpErrorObj` around `levenbergUpdate`. -/
theorem qpErrorObj_sub_eq {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (Q : Matrix ι m ℝ) (xK xT : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) (du : m → ℝ) :
    qpErrorObj Q xK xT lam du - qpErrorObj Q xK xT lam (levenbergUpdate Q xK xT lam) =
      (1 / 2) * ((Q *ᵥ (du - levenbergUpdate Q xK xT lam)) ⬝ᵥ
        (Q *ᵥ (du - levenbergUpdate Q xK xT lam))) +
      (lam / 2) * ((du - levenbergUpdate Q xK xT lam) ⬝ᵥ
        (du - levenbergUpdate Q xK xT lam)) := by
  set u0 : m → ℝ := levenbergUpdate Q xK xT lam
  set d : m → ℝ := du - u0
  set r0 : ι → ℝ := Q *ᵥ u0 + xK - xT
  have hdu : du = u0 + d := by simp [d]
  have hr : Q *ᵥ du + xK - xT = r0 + Q *ᵥ d := by
    rw [hdu, mulVec_add]
    ext i; simp [r0]; ring
  have horth : (Q *ᵥ d) ⬝ᵥ r0 + lam * (d ⬝ᵥ u0) = 0 := by
    have hnorm := normalEq_levenbergUpdate Q xK xT hlam
    have h1 : (Q *ᵥ d) ⬝ᵥ r0 = d ⬝ᵥ (Qᵀ *ᵥ (Q *ᵥ u0)) + d ⬝ᵥ (Qᵀ *ᵥ (xK - xT)) := by
      have hr0 : r0 = Q *ᵥ u0 + (xK - xT) := by ext i; simp [r0]; ring
      rw [hr0, dotProduct_add,
        dotProduct_mulVec d Qᵀ (Q *ᵥ u0), ← mulVec_transpose Qᵀ d,
        dotProduct_mulVec d Qᵀ (xK - xT), ← mulVec_transpose Qᵀ d, transpose_transpose]
    have h2 : d ⬝ᵥ ((Qᵀ * Q + lam • (1 : Matrix m m ℝ)) *ᵥ u0) =
        d ⬝ᵥ (-(Qᵀ *ᵥ (xK - xT))) := congrArg (dotProduct d) hnorm
    rw [add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_neg, smul_eq_mul] at h2
    linarith
  rw [qpErrorObj, qpErrorObj, hr, hdu]
  simp only [dotProduct_add, add_dotProduct, dotProduct_comm r0 (Q *ᵥ d), dotProduct_comm u0 d]
  linarith

/-- **Global Optimality and Uniqueness of the Levenberg Update (`ACC2024.tex`, Eq. (23))**:
for every $\lambda > 0$, $\delta\vec{u}_{\mathrm{Lev}} = -(Q^\top Q + \lambda I)^{-1} Q^\top
(\vec{x}_K - \vec{x}_T)$ is the unique global minimizer of $J_{\mathrm{err}}(\delta\vec{u})$. -/
theorem isGlobalMin_levenbergUpdate {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (Q : Matrix ι m ℝ) (xK xT : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) (du : m → ℝ) :
    qpErrorObj Q xK xT lam (levenbergUpdate Q xK xT lam) ≤ qpErrorObj Q xK xT lam du ∧
    (qpErrorObj Q xK xT lam du = qpErrorObj Q xK xT lam (levenbergUpdate Q xK xT lam) ↔
      du = levenbergUpdate Q xK xT lam) := by
  have hdiff := qpErrorObj_sub_eq Q xK xT hlam du
  set d := du - levenbergUpdate Q xK xT lam
  have hd_nonneg : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (d j)
  have hQd_nonneg : 0 ≤ (Q *ᵥ d) ⬝ᵥ (Q *ᵥ d) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((Q *ᵥ d) i)
  constructor
  · have h1 : 0 ≤ (1 / 2 : ℝ) * ((Q *ᵥ d) ⬝ᵥ (Q *ᵥ d)) := mul_nonneg (by norm_num) hQd_nonneg
    have h2 : 0 ≤ (lam / 2) * (d ⬝ᵥ d) := mul_nonneg (by linarith) hd_nonneg
    linarith
  · constructor
    · intro heq
      have hsum0 : (1 / 2 : ℝ) * ((Q *ᵥ d) ⬝ᵥ (Q *ᵥ d)) + (lam / 2) * (d ⬝ᵥ d) = 0 := by
        linarith
      have h1 : 0 ≤ (1 / 2 : ℝ) * ((Q *ᵥ d) ⬝ᵥ (Q *ᵥ d)) := mul_nonneg (by norm_num) hQd_nonneg
      have h2 : 0 ≤ (lam / 2) * (d ⬝ᵥ d) := mul_nonneg (by linarith) hd_nonneg
      have hzero : (lam / 2) * (d ⬝ᵥ d) = 0 := by linarith
      have hd0 : d ⬝ᵥ d = 0 := (mul_eq_zero.mp hzero).resolve_left (by linarith)
      have hall : ∀ j ∈ (Finset.univ : Finset m), d j * d j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (d j)).mp hd0
      ext j
      have hj := mul_self_eq_zero.mp (hall j (Finset.mem_univ j))
      exact sub_eq_zero.mp hj
    · intro h; subst h; rfl

/-- Step-size decay bound for the Levenberg update (`ACC2024.tex`, line 287):
for $\lambda > 0$, $\|\delta\vec{u}_{\mathrm{Lev}}(\lambda)\|_2^2 \le \lambda^{-2}
\|Q^\top(\vec{x}_K - \vec{x}_T)\|_2^2$, hence $\|\delta\vec{u}_{\mathrm{Lev}}(\lambda)\|_2^2 \to 0$
as $\lambda \to \infty$. -/
theorem normSq_levenbergUpdate_le {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (Q : Matrix ι m ℝ) (xK xT : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (levenbergUpdate Q xK xT lam ⬝ᵥ levenbergUpdate Q xK xT lam) ≤
      lam⁻¹ ^ 2 * ((Qᵀ *ᵥ (xK - xT)) ⬝ᵥ (Qᵀ *ᵥ (xK - xT))) := by
  set u0 := levenbergUpdate Q xK xT lam
  set g := Qᵀ *ᵥ (xK - xT)
  have hnorm : (Qᵀ * Q) *ᵥ u0 + lam • u0 = -g := by
    have h := normalEq_levenbergUpdate Q xK xT hlam
    simpa [add_mulVec, smul_mulVec] using h
  have hdot : (Q *ᵥ u0) ⬝ᵥ (Q *ᵥ u0) + lam * (u0 ⬝ᵥ u0) = -(u0 ⬝ᵥ g) := by
    have h1 := congrArg (dotProduct u0) hnorm
    rw [dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec u0 Qᵀ (Q *ᵥ u0),
      ← mulVec_transpose Qᵀ u0, dotProduct_smul, dotProduct_neg, smul_eq_mul] at h1
    exact h1
  have hQ_nonneg : 0 ≤ (Q *ᵥ u0) ⬝ᵥ (Q *ᵥ u0) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((Q *ᵥ u0) i)
  have hcs : -(u0 ⬝ᵥ g) ≤ lam / 2 * (u0 ⬝ᵥ u0) + (2 * lam)⁻¹ * (g ⬝ᵥ g) := by
    have hsq : 0 ≤ ∑ j : m, (lam * u0 j + g j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hexp : ∑ j : m, (lam * u0 j + g j) ^ 2 =
        lam ^ 2 * (u0 ⬝ᵥ u0) + 2 * lam * (u0 ⬝ᵥ g) + (g ⬝ᵥ g) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp] at hsq
    have hmul : (2 * lam)⁻¹ * (lam ^ 2 * (u0 ⬝ᵥ u0) + 2 * lam * (u0 ⬝ᵥ g) + (g ⬝ᵥ g)) ≥ 0 :=
      mul_nonneg (inv_nonneg.mpr (by linarith)) hsq
    have hsimp : (2 * lam)⁻¹ * (lam ^ 2 * (u0 ⬝ᵥ u0) + 2 * lam * (u0 ⬝ᵥ g) + (g ⬝ᵥ g)) =
        lam / 2 * (u0 ⬝ᵥ u0) + (u0 ⬝ᵥ g) + (2 * lam)⁻¹ * (g ⬝ᵥ g) := by
      field_simp [ne_of_gt hlam]
    linarith
  have hbound : lam * (u0 ⬝ᵥ u0) ≤ lam⁻¹ * (g ⬝ᵥ g) := by
    have h2lam : (2 * lam)⁻¹ = (1 / 2 : ℝ) * lam⁻¹ := by field_simp [ne_of_gt hlam]
    rw [h2lam] at hcs
    linarith
  calc u0 ⬝ᵥ u0 = lam⁻¹ * (lam * (u0 ⬝ᵥ u0)) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam), one_mul]
    _ ≤ lam⁻¹ * (lam⁻¹ * (g ⬝ᵥ g)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (le_of_lt hlam))
    _ = lam⁻¹ ^ 2 * (g ⬝ᵥ g) := by ring

/-- Both the gradient update and the Levenberg update converge to zero as $\lambda \to \infty$
(`ACC2024.tex`, line 287). -/
theorem tendsto_normSq_updates_atTop {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq m]
    (Q : Matrix ι m ℝ) (xK xT : ι → ℝ) :
    Tendsto (fun lam ↦ grapeGradientUpdate Q xT lam ⬝ᵥ grapeGradientUpdate Q xT lam)
      atTop (𝓝 0) ∧
    Tendsto (fun lam ↦ levenbergUpdate Q xK xT lam ⬝ᵥ levenbergUpdate Q xK xT lam)
      atTop (𝓝 0) := by
  have hinv_sq : Tendsto (fun lam : ℝ ↦ lam⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hgrad_eq : (fun lam ↦ grapeGradientUpdate Q xT lam ⬝ᵥ grapeGradientUpdate Q xT lam) =
      fun lam ↦ lam⁻¹ ^ 2 * ((Qᵀ *ᵥ xT) ⬝ᵥ (Qᵀ *ᵥ xT)) := by
    ext lam
    simp only [grapeGradientUpdate, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · rw [hgrad_eq]
    simpa using hinv_sq.mul_const ((Qᵀ *ᵥ xT) ⬝ᵥ (Qᵀ *ᵥ xT))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hinv_sq.mul_const ((Qᵀ *ᵥ (xK - xT)) ⬝ᵥ (Qᵀ *ᵥ (xK - xT))))
      (Eventually.of_forall fun lam ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _)
      (?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    simpa [inv_pow] using normSq_levenbergUpdate_le Q xK xT hlam

private lemma propagatorPrefix_submatrix {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (K : ℕ)
    (U1 : Fin K → Matrix ι₁ ι₁ ℝ) (U2 : Fin K → Matrix ι₂ ι₂ ℝ)
    (hU12 : ∀ j, U1 j = (U2 j).submatrix e e) (m : ℕ) :
    propagatorPrefix K U1 m = (propagatorPrefix K U2 m).submatrix e e := by
  induction m with
  | zero =>
    ext i j; simp [propagatorPrefix, Matrix.one_apply, e.injective.eq_iff]
  | succ m ih =>
    simp only [propagatorPrefix]
    split_ifs with hm
    · rw [hU12 ⟨m, hm⟩, ih]
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact e.sum_comp fun r ↦ U2 ⟨m, hm⟩ (e i) r * propagatorPrefix K U2 m r (e j)
    · exact ih

private lemma propagatorSuffix_submatrix {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) :
    ∀ (K : ℕ) (U1 : Fin K → Matrix ι₁ ι₁ ℝ) (U2 : Fin K → Matrix ι₂ ι₂ ℝ),
    (∀ j, U1 j = (U2 j).submatrix e e) →
    ∀ m, propagatorSuffix K U1 m = (propagatorSuffix K U2 m).submatrix e e
  | 0, _, _, _, _ => by
    ext i j; simp [propagatorSuffix, Matrix.one_apply, e.injective.eq_iff]
  | K + 1, U1, U2, hU12, m => by
    simp only [propagatorSuffix]
    split_ifs with hm
    · rw [hU12 (Fin.last K),
        propagatorSuffix_submatrix e K (fun j ↦ U1 j.castSucc) (fun j ↦ U2 j.castSucc)
          (fun j ↦ hU12 j.castSucc) m]
      ext i j
      simp only [Matrix.mul_apply, Matrix.submatrix_apply]
      exact e.sum_comp fun r ↦
        U2 (Fin.last K) (e i) r * propagatorSuffix K (fun j ↦ U2 j.castSucc) m r (e j)
    · ext i j; simp [Matrix.one_apply, e.injective.eq_iff]

/-- **Proposition 1 (`ACC2024.tex`, lines 288–290)**:
Suppose that:
1. the robustness polynomial expansion is bypassed by choosing $N_\alpha = N_\beta = 0$ in Eq. (10)
   (so under `singletonGalerkinEquiv`, the system matrices $A, B_n^m$ reduce to the nominal
   single-system GRAPE matrices $\overline{\alpha}\mathcal{A}$ and
   $\overline{\beta}\mathcal{B}_n^m$, yielding the nominal GRAPE Jacobian $Q_{\mathrm{GRAPE}}$),
   and
2. signal restrictions are removed from the quadratic programs (20)–(21).

Then for every regulation parameter $\lambda > 0$, the unique global optimal solutions of the
unconstrained inner-product QP (20) and induced-error QP (21) are equal to the GRAPE gradient
ascent update $\frac{1}{\lambda} Q_{\mathrm{GRAPE}}^\top \vec{x}_T$ and the Levenberg update
$-(Q_{\mathrm{GRAPE}}^\top Q_{\mathrm{GRAPE}} + \lambda I)^{-1} Q_{\mathrm{GRAPE}}^\top
(\vec{x}_K - \vec{x}_T)$, respectively. -/
theorem proposition_1_reduction_to_grape_and_levenberg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (αMin αMax βMin βMax : ℝ) (𝒜 : Matrix ι ι ℝ) (ℬ : ControlChannel → Matrix ι ι ℝ)
    (K : ℕ) (Δt : ℝ) (u : DiscreteControl K) (x0 xT : ι → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    let e := singletonGalerkinEquiv ι
    let A0 := galerkinDriftMat 0 0 αMin αMax 𝒜
    let B0 : ControlChannel → Matrix (GalerkinIdx 0 0 ι) (GalerkinIdx 0 0 ι) ℝ :=
      fun c ↦ galerkinCtrlMat 0 0 βMin βMax (ℬ c)
    let x0_gal : GalerkinIdx 0 0 ι → ℝ := x0 ∘ e
    let xT_gal : GalerkinIdx 0 0 ι → ℝ := xT ∘ e
    let Q_gal := grapeJacobian K Δt A0 B0 u x0_gal
    let xK_gal := discreteTerminalState K (fun k ↦ stepPropagator Δt A0 B0 (u k)) x0_gal
    let A_nom := paramMid αMin αMax • 𝒜
    let B_nom : ControlChannel → Matrix ι ι ℝ := fun c ↦ paramMid βMin βMax • ℬ c
    let Q_grape := grapeJacobian K Δt A_nom B_nom u x0
    let xK_nom := discreteTerminalState K (fun k ↦ stepPropagator Δt A_nom B_nom (u k)) x0
    Q_gal = Q_grape.submatrix e (Equiv.refl (Fin K × ControlChannel)) ∧
    xK_gal = xK_nom ∘ e ∧
    (∀ du : Fin K × ControlChannel → ℝ,
      qpInnerProdObj Q_gal xT_gal lam du ≤
        qpInnerProdObj Q_gal xT_gal lam (grapeGradientUpdate Q_grape xT lam) ∧
      (qpInnerProdObj Q_gal xT_gal lam du =
          qpInnerProdObj Q_gal xT_gal lam (grapeGradientUpdate Q_grape xT lam) ↔
        du = grapeGradientUpdate Q_grape xT lam)) ∧
    (∀ du : Fin K × ControlChannel → ℝ,
      qpErrorObj Q_gal xK_gal xT_gal lam (levenbergUpdate Q_grape xK_nom xT lam) ≤
        qpErrorObj Q_gal xK_gal xT_gal lam du ∧
      (qpErrorObj Q_gal xK_gal xT_gal lam du =
          qpErrorObj Q_gal xK_gal xT_gal lam (levenbergUpdate Q_grape xK_nom xT lam) ↔
        du = levenbergUpdate Q_grape xK_nom xT lam)) := by
  intro e A0 B0 x0_gal xT_gal Q_gal xK_gal A_nom B_nom Q_grape xK_nom
  have hA : A0 = A_nom.submatrix e e := by
    have h1 := galerkinDriftMat_zero_zero αMin αMax 𝒜
    ext idx₁ idx₂
    have h2 := congrFun (congrFun h1 (e idx₁)) (e idx₂)
    simpa [A0, A_nom, e, Matrix.reindex_apply, Matrix.submatrix_apply] using h2
  have hB : ∀ c, B0 c = (B_nom c).submatrix e e := by
    intro c
    have h1 := galerkinCtrlMat_zero_zero βMin βMax (ℬ c)
    ext idx₁ idx₂
    have h2 := congrFun (congrFun h1 (e idx₁)) (e idx₂)
    simpa [B0, B_nom, e, Matrix.reindex_apply, Matrix.submatrix_apply] using h2
  have hU : ∀ k : Fin K,
      stepPropagator Δt A0 B0 (u k) = (stepPropagator Δt A_nom B_nom (u k)).submatrix e e := by
    intro k
    have hgen : Δt • stepGenerator A0 B0 (u k) =
        (Δt • stepGenerator A_nom B_nom (u k)).submatrix e e := by
      ext idx₁ idx₂
      simp [stepGenerator, hA, hB, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.submatrix_apply, mul_add]
    have hre : Δt • stepGenerator A0 B0 (u k) =
        Matrix.reindexAlgEquiv ℝ ℝ e.symm (Δt • stepGenerator A_nom B_nom (u k)) := by
      rw [hgen]; ext i j; simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    have hexp :
        Matrix.reindexAlgEquiv ℝ ℝ e.symm
          (NormedSpace.exp (Δt • stepGenerator A_nom B_nom (u k))) =
          NormedSpace.exp
            (Matrix.reindexAlgEquiv ℝ ℝ e.symm (Δt • stepGenerator A_nom B_nom (u k))) := by
      open scoped Matrix.Norms.Operator in
      exact NormedSpace.map_exp (Matrix.reindexAlgEquiv ℝ ℝ e.symm)
        (LinearMap.continuous_of_finiteDimensional
          (Matrix.reindexAlgEquiv ℝ ℝ e.symm).toLinearMap)
        (Δt • stepGenerator A_nom B_nom (u k))
    change NormedSpace.exp (Δt • stepGenerator A0 B0 (u k)) =
      (NormedSpace.exp (Δt • stepGenerator A_nom B_nom (u k))).submatrix e e
    rw [hre, ← hexp]
    ext i j; simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
  have hQ : Q_gal = Q_grape.submatrix e (Equiv.refl (Fin K × ControlChannel)) := by
    ext idx p
    simp only [Q_gal, Q_grape, grapeJacobian, grapeSensitivityCol, Matrix.of_apply,
      Matrix.submatrix_apply, Equiv.refl_apply]
    rw [propagatorSuffix_submatrix e K _ _ hU (p.1.1 + 1), hB p.2, hU p.1,
      propagatorPrefix_submatrix e K _ _ hU p.1.1]
    simp only [mulVec, dotProduct, Matrix.mul_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      x0_gal, Function.comp_apply]
    simp_rw [← e.sum_comp]
  have hxK : xK_gal = xK_nom ∘ e := by
    ext idx
    simp only [xK_gal, xK_nom, discreteTerminalState, discreteStateAt_eq_propagatorPrefix_mulVec,
      propagatorPrefix_submatrix e K _ _ hU K, mulVec, dotProduct, Matrix.submatrix_apply,
      x0_gal, Function.comp_apply]
    exact e.sum_comp fun r ↦ propagatorPrefix K (fun k ↦ stepPropagator Δt A_nom B_nom (u k)) K
      (e idx) r * x0 r
  have hgrad_eq : grapeGradientUpdate Q_gal xT_gal lam = grapeGradientUpdate Q_grape xT lam := by
    ext p
    simp only [grapeGradientUpdate, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      transpose_apply, hQ, Matrix.submatrix_apply, Equiv.refl_apply, xT_gal, Function.comp_apply]
    congr 1
    exact e.sum_comp fun r ↦ Q_grape r p * xT r
  have hlev_eq : levenbergUpdate Q_gal xK_gal xT_gal lam =
      levenbergUpdate Q_grape xK_nom xT lam := by
    have hQtQ : Q_galᵀ * Q_gal = Q_grapeᵀ * Q_grape := by
      ext p q
      simp only [Matrix.mul_apply, transpose_apply, hQ, Matrix.submatrix_apply, Equiv.refl_apply]
      exact e.sum_comp fun r ↦ Q_grape r p * Q_grape r q
    have hQtr : Q_galᵀ *ᵥ (xK_gal - xT_gal) = Q_grapeᵀ *ᵥ (xK_nom - xT) := by
      ext p
      simp only [mulVec, dotProduct, transpose_apply, hQ, Matrix.submatrix_apply,
        Equiv.refl_apply, Pi.sub_apply, hxK, xT_gal, Function.comp_apply]
      exact e.sum_comp fun r ↦ Q_grape r p * (xK_nom r - xT r)
    simp only [levenbergUpdate, hQtQ, hQtr]
  refine ⟨hQ, hxK, ?_, ?_⟩
  · intro du
    rw [← hgrad_eq]
    exact isGlobalMax_grapeGradientUpdate Q_gal xT_gal hlam du
  · intro du
    rw [← hlev_eq]
    exact isGlobalMin_levenbergUpdate Q_gal xK_gal xT_gal hlam du

end Papers.arxiv_2410_01161
