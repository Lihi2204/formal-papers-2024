module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur, Bassam Bamieh, "An
   Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
   arXiv:2408.08390, https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Karthik Chikmagalur and Bassam Bamieh,
"An Implicit Function Method for Computing the Stability Boundaries of Hill's Equation",
arXiv:2408.08390 (v1), https://arxiv.org/abs/2408.08390v1. Original paper copyright (c) 2024
Karthik Chikmagalur and Bassam Bamieh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2408_08390/README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.ODE.HamiltonianRiccati
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Hill's Equation, Symplectic State-Transition Matrix, and Liouville Identity

This module formalizes the scalar and first-order companion formulations of Hill's equation, its
two-parameter state-transition matrix $\Theta(t, s; a, \epsilon)$ and monodromy matrix
$\Theta(2\pi, 0; a, \epsilon)$, Hamiltonian Lie-algebra membership of the companion generator,
symplecticity of the propagator and monodromy matrix in $\mathrm{Sp}(2, \mathbb{R})$, and
Liouville's determinant identity $\det \Theta(t, s; a, \epsilon) = 1$.

## Main declarations

* `hillPotential`, `IsHillSolution`, `hillStateVec`, `hillGenerator`, `hillSTM`, `hillMonodromy`:
  the Hill spring-constant profile $a + \epsilon p(t)$, scalar second-order Hill solutions,
  first-order companion state vector and generator, two-time state-transition matrix
  $\Theta(t, s; a, \epsilon)$, and monodromy matrix $\Theta(2\pi, 0; a, \epsilon)$.
* `toSymplecticIdx`, `isHamiltonianGenerator_toSymplecticIdx_iff`,
  `toSymplecticIdx_mem_symplecticGroup_iff`, `isHamiltonianGenerator_hillGenerator`,
  `hillSTM_mem_symplecticGroup`, `hillMonodromy_mem_symplecticGroup`, `det_hillSTM_eq_one`,
  `det_hillMonodromy_eq_one`, `deriv_det_hillSTM_div_det_eq_trace`: symplectic block reindexing,
  Hamiltonian Lie-algebra membership, symplecticity of the Hill propagator and monodromy matrix,
  and Liouville's trace-determinant identity.

## Source correspondence

* Source file: `stability_plot_method.tex`.
* `\label{sec:application-to-hill-ode}`, `\label{eq:hill-ode}`:
  `hillPotential`, `IsHillSolution`.
* `\label{sec:hill-equation-properties}`, `\label{eq:hill-ode-1st-order}`:
  `hillStateVec`, `hillGenerator`, `hasDerivAt_hillStateVec_iff`, `hillSTM`,
  `hillStateVec_eq_hillSTM_mulVec`, `hillMonodromy`, `toSymplecticIdx`,
  `isHamiltonianGenerator_hillGenerator`, `hillSTM_mem_symplecticGroup`, `det_hillSTM_eq_one`,
  `deriv_det_hillSTM_div_det_eq_trace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_08390

open Set Filter
open scoped Matrix Matrix.Norms.Operator Topology

/-! ### 1. Hill Potential, Scalar Second-Order ODE, and First-Order Companion System -/

/-- The time-dependent spring-constant potential $q(t) = a + \epsilon p(t)$ of Hill's equation
$\ddot{\theta} + (a + \epsilon p(t)) \theta = 0$. -/
def hillPotential (p : ℝ → ℝ) (a ε t : ℝ) : ℝ :=
  a + ε * p t

/-- Function-level unfolding of `hillPotential`. -/
theorem hillPotential_def (p : ℝ → ℝ) (a ε : ℝ) :
    hillPotential p a ε = fun t ↦ a + ε * p t := by rfl

/-- Pointwise evaluation of `hillPotential`. -/
@[simp, grind =]
theorem hillPotential_apply (p : ℝ → ℝ) (a ε t : ℝ) :
    hillPotential p a ε t = a + ε * p t := by rfl

/-- Continuity of `p` implies continuity of `hillPotential p a ε`. -/
theorem continuous_hillPotential {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    Continuous (hillPotential p a ε) :=
  continuous_const.add (continuous_const.mul hp)

/-- Periodicity of `p` with period `T` implies `T`-periodicity of `hillPotential`. -/
theorem periodic_hillPotential {p : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic p T) (a ε : ℝ) :
    Function.Periodic (hillPotential p a ε) T := fun t ↦ by
  simp [hper t]

/-- Predicate asserting that a scalar trajectory $\theta : \mathbb{R} \to \mathbb{R}$ solves Hill's
second-order differential equation $\ddot{\theta}(t) + (a + \epsilon p(t)) \theta(t) = 0$ on all of
$\mathbb{R}$. -/
def IsHillSolution (p : ℝ → ℝ) (a ε : ℝ) (θ : ℝ → ℝ) : Prop :=
  ∃ θ' : ℝ → ℝ, (∀ t, HasDerivAt θ (θ' t) t) ∧ ∀ t, HasDerivAt θ' (-(a + ε * p t) * θ t) t

/-- Unfolded existential definition of `IsHillSolution`. -/
theorem isHillSolution_def (p : ℝ → ℝ) (a ε : ℝ) (θ : ℝ → ℝ) :
    IsHillSolution p a ε θ =
      (∃ θ' : ℝ → ℝ, (∀ t, HasDerivAt θ (θ' t) t) ∧
        ∀ t, HasDerivAt θ' (-(a + ε * p t) * θ t) t) := by rfl

/-- Equivalence unfolding `IsHillSolution`. -/
@[simp, grind =]
theorem isHillSolution_iff {p : ℝ → ℝ} {a ε : ℝ} {θ : ℝ → ℝ} :
    IsHillSolution p a ε θ ↔
      ∃ θ' : ℝ → ℝ, (∀ t, HasDerivAt θ (θ' t) t) ∧
        ∀ t, HasDerivAt θ' (-(a + ε * p t) * θ t) t := by rfl

/-- The two-component state vector $[\theta(t), \dot{\theta}(t)]^{\mathsf{T}} : \mathrm{Fin}\,2 \to
\mathbb{R}$ associated with position profile $\theta$ and velocity profile $\theta'$. -/
def hillStateVec (θ θ' : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then θ t else θ' t

/-- Unfolded definition of `hillStateVec`. -/
theorem hillStateVec_def (θ θ' : ℝ → ℝ) (t : ℝ) :
    hillStateVec θ θ' t = fun i ↦ if i = 0 then θ t else θ' t := by rfl

/-- Componentwise evaluation of `hillStateVec`. -/
@[simp, grind =]
theorem hillStateVec_apply (θ θ' : ℝ → ℝ) (t : ℝ) (i : Fin 2) :
    hillStateVec θ θ' t i = if i = 0 then θ t else θ' t := by rfl

/-- The first-order companion generator matrix $A(t; a, \epsilon) = \begin{bmatrix} 0 & 1 \\
-a - \epsilon p(t) & 0 \end{bmatrix}$ of Hill's equation. -/
def hillGenerator (p : ℝ → ℝ) (a ε t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.hillCompanionMatrix (hillPotential p a ε) t

/-- Function-level unfolding of `hillGenerator` in terms of `Matrix.hillCompanionMatrix`. -/
theorem hillGenerator_def (p : ℝ → ℝ) (a ε : ℝ) :
    hillGenerator p a ε = Matrix.hillCompanionMatrix (hillPotential p a ε) := by rfl

/-- Entrywise evaluation of `hillGenerator`. -/
@[simp, grind =]
theorem hillGenerator_apply (p : ℝ → ℝ) (a ε t : ℝ) (i j : Fin 2) :
    hillGenerator p a ε t i j =
      if i = 0 then (if j = 0 then 0 else 1)
      else (if j = 0 then -(a + ε * p t) else 0) := by
  rw [hillGenerator, Matrix.hillCompanionMatrix_apply, hillPotential_apply]

/-- The Hill companion generator has zero trace at every time. -/
@[simp]
theorem trace_hillGenerator (p : ℝ → ℝ) (a ε t : ℝ) :
    (hillGenerator p a ε t).trace = 0 := by
  rw [hillGenerator, Matrix.trace_hillCompanionMatrix]

/-- Continuity of `p` implies continuity of the matrix path `t ↦ hillGenerator p a ε t`. -/
theorem continuous_hillGenerator {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    Continuous (hillGenerator p a ε) :=
  Matrix.continuous_hillCompanionMatrix (continuous_hillPotential hp a ε)

/-- `T`-periodicity of `p` implies `T`-periodicity of `t ↦ hillGenerator p a ε t`. -/
theorem periodic_hillGenerator {p : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic p T) (a ε : ℝ) :
    Function.Periodic (hillGenerator p a ε) T :=
  Matrix.periodic_hillCompanionMatrix (periodic_hillPotential hper a ε)

/-- Equivalence between the scalar second-order Hill system $\dot{\theta} = \theta'$,
$\dot{\theta}' = -(a + \epsilon p(t)) \theta$ and the first-order companion vector ODE
$\frac{\mathrm{d}}{\mathrm{d}t}[\theta, \theta']^{\mathsf{T}} = A(t; a, \epsilon)
[\theta, \theta']^{\mathsf{T}}$. -/
theorem hasDerivAt_hillStateVec_iff (p : ℝ → ℝ) (a ε : ℝ) (θ θ' : ℝ → ℝ) :
    (∀ t, HasDerivAt θ (θ' t) t ∧ HasDerivAt θ' (-(a + ε * p t) * θ t) t) ↔
      ∀ t, HasDerivAt (hillStateVec θ θ') (hillGenerator p a ε t *ᵥ hillStateVec θ θ' t) t := by
  refine forall_congr' fun t ↦ ?_
  rw [hasDerivAt_pi]
  constructor
  · rintro ⟨h0, h1⟩ i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using h1
  · exact fun hi ↦ ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi 0,
      by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using hi 1⟩

/-- The two-parameter state-transition matrix $\Theta(t, s; a, \epsilon)$ of Hill's equation,
defined via `TauCeti.linearPropagator (hillGenerator p a ε) t s`. -/
noncomputable def hillSTM (p : ℝ → ℝ) (t s a ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.linearPropagator (hillGenerator p a ε) t s

/-- Unfolded `TauCeti.linearPropagator` definition of `hillSTM`. -/
theorem hillSTM_def (p : ℝ → ℝ) (t s a ε : ℝ) :
    hillSTM p t s a ε = TauCeti.linearPropagator (hillGenerator p a ε) t s := by rfl

/-- At coinciding times, `hillSTM` evaluates to the identity matrix `1`. -/
@[simp]
theorem hillSTM_self {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    hillSTM p t t a ε = 1 := by
  rw [hillSTM_def, TauCeti.linearPropagator_self (continuous_hillGenerator hp a ε)]

/-- Anchoring `hillSTM` at initial time `0` recovers `TauCeti.dysonSeriesLeft`. -/
theorem hillSTM_zero_right (p : ℝ → ℝ) (t a ε : ℝ) :
    hillSTM p t 0 a ε = TauCeti.dysonSeriesLeft (hillGenerator p a ε) t := by
  rw [hillSTM_def, TauCeti.linearPropagator_zero_right]

/-- Forward matrix differential equation $\dot{\Theta}(t, s; a, \epsilon) =
A(t; a, \epsilon)\,\Theta(t, s; a, \epsilon)$ for Hill's state-transition matrix. -/
theorem hasDerivAt_hillSTM {p : ℝ → ℝ} (hp : Continuous p) (t s a ε : ℝ) :
    HasDerivAt (fun τ ↦ hillSTM p τ s a ε) (hillGenerator p a ε t * hillSTM p t s a ε) t :=
  TauCeti.hasDerivAt_linearPropagator_left (continuous_hillGenerator hp a ε) t s

/-- State-transition propagation of solutions of Hill's equation from initial time $0$:
$[\theta(t), \dot{\theta}(t)]^{\mathsf{T}} = \Theta(t, 0; a, \epsilon)
[\theta(0), \dot{\theta}(0)]^{\mathsf{T}}$. -/
theorem hillStateVec_eq_hillSTM_mulVec {p : ℝ → ℝ} (hp : Continuous p) {a ε : ℝ} {θ θ' : ℝ → ℝ}
    (hθ : ∀ t, HasDerivAt θ (θ' t) t ∧ HasDerivAt θ' (-(a + ε * p t) * θ t) t) (t : ℝ) :
    hillStateVec θ θ' t = hillSTM p t 0 a ε *ᵥ hillStateVec θ θ' 0 := by
  rw [hillSTM_zero_right]
  exact TauCeti.eq_dysonSeriesLeft_mulVec (continuous_hillGenerator hp a ε)
    ((hasDerivAt_hillStateVec_iff p a ε θ θ').1 hθ) t

/-- The monodromy matrix $\Theta(2\pi, 0; a, \epsilon)$ of Hill's equation evaluated over one
forcing period $2\pi$. -/
noncomputable def hillMonodromy (p : ℝ → ℝ) (a ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  hillSTM p (2 * Real.pi) 0 a ε

/-- Unfolded definition of `hillMonodromy`. -/
theorem hillMonodromy_def (p : ℝ → ℝ) (a ε : ℝ) :
    hillMonodromy p a ε = hillSTM p (2 * Real.pi) 0 a ε := by rfl

/-- The trace of `hillMonodromy` agrees with `TauCeti.hillDiscriminant` over period $2\pi$. -/
theorem trace_hillMonodromy_eq_hillDiscriminant (p : ℝ → ℝ) (a ε : ℝ) :
    (hillMonodromy p a ε).trace = TauCeti.hillDiscriminant (hillGenerator p a ε) (2 * Real.pi) := by
  rw [hillMonodromy_def, hillSTM_zero_right, TauCeti.hillDiscriminant_def]

/-! ### 2. Hamiltonian Structure, Symplecticity, and Liouville Determinant Identity -/

/-- Algebra-equivalence reindexing from `Matrix (Fin 2) (Fin 2) ℝ` to the `2 × 2` symplectic block
carrier `Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ` via `finSumFinEquiv.symm`. -/
def toSymplecticIdx (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv.symm M

/-- Unfolded `Matrix.reindexAlgEquiv` definition of `toSymplecticIdx`. -/
theorem toSymplecticIdx_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    toSymplecticIdx M = Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv.symm M := by rfl

/-- Entrywise evaluation of `toSymplecticIdx`. -/
@[simp, grind =]
theorem toSymplecticIdx_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 1 ⊕ Fin 1) :
    toSymplecticIdx M i j = M (finSumFinEquiv i) (finSumFinEquiv j) := by rfl

/-- `toSymplecticIdx` maps the identity matrix to `1`. -/
@[simp]
theorem toSymplecticIdx_one : toSymplecticIdx 1 = 1 :=
  map_one (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv.symm)

/-- `toSymplecticIdx` maps the zero matrix to `0`. -/
@[simp]
theorem toSymplecticIdx_zero : toSymplecticIdx 0 = 0 :=
  map_zero (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv.symm)

/-- `toSymplecticIdx` preserves matrix multiplication. -/
@[simp]
theorem toSymplecticIdx_mul (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    toSymplecticIdx (M * N) = toSymplecticIdx M * toSymplecticIdx N :=
  map_mul (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv.symm) M N

/-- `toSymplecticIdx` preserves matrix addition. -/
@[simp]
theorem toSymplecticIdx_add (M N : Matrix (Fin 2) (Fin 2) ℝ) :
    toSymplecticIdx (M + N) = toSymplecticIdx M + toSymplecticIdx N :=
  map_add (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv.symm) M N

/-- `toSymplecticIdx` preserves scalar multiplication. -/
@[simp]
theorem toSymplecticIdx_smul (c : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    toSymplecticIdx (c • M) = c • toSymplecticIdx M :=
  map_smul (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv.symm) c M

/-- `toSymplecticIdx` preserves the determinant. -/
@[simp]
theorem det_toSymplecticIdx (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (toSymplecticIdx M).det = M.det := by
  simp [toSymplecticIdx]

private lemma finSumFinEquiv_inl_zero :
    finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0) = (0 : Fin 2) := rfl

private lemma finSumFinEquiv_inr_zero :
    finSumFinEquiv (m := 1) (n := 1) (Sum.inr 0) = (1 : Fin 2) := rfl

/-- `toSymplecticIdx` preserves the trace. -/
@[simp]
theorem trace_toSymplecticIdx (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (toSymplecticIdx M).trace = M.trace := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, toSymplecticIdx_apply, finSumFinEquiv_inl_zero,
    finSumFinEquiv_inr_zero]

/-- `toSymplecticIdx` commutes with matrix transposition. -/
@[simp]
theorem transpose_toSymplecticIdx (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (toSymplecticIdx M)ᵀ = toSymplecticIdx Mᵀ := Matrix.ext fun _ _ ↦ rfl

/-- A `2 × 2` real matrix belongs to the planar symplectic Lie algebra `sp(2, ℝ)` (after block
reindexing) if and only if its trace vanishes. -/
theorem isHamiltonianGenerator_toSymplecticIdx_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.IsHamiltonianGenerator (toSymplecticIdx M) ↔ M.trace = 0 := by
  have hblk : toSymplecticIdx M = Matrix.hamiltonianBlock
      (Matrix.of fun _ _ : Fin 1 ↦ M 0 0)
      (Matrix.of fun _ _ : Fin 1 ↦ -M 0 1)
      (Matrix.of fun _ _ : Fin 1 ↦ -M 1 0) +
      Matrix.fromBlocks 0 0 0 (Matrix.of fun _ _ : Fin 1 ↦ M 0 0 + M 1 1) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j
    · simp [Matrix.hamiltonianBlock_def, finSumFinEquiv_inl_zero]
    · simp [Matrix.hamiltonianBlock_def, finSumFinEquiv_inl_zero, finSumFinEquiv_inr_zero]
    · simp [Matrix.hamiltonianBlock_def, finSumFinEquiv_inl_zero, finSumFinEquiv_inr_zero]
    · simp [Matrix.hamiltonianBlock_def, finSumFinEquiv_inr_zero]
  have hH0 : Matrix.IsHamiltonianGenerator (Matrix.hamiltonianBlock
      (Matrix.of fun _ _ : Fin 1 ↦ M 0 0)
      (Matrix.of fun _ _ : Fin 1 ↦ -M 0 1)
      (Matrix.of fun _ _ : Fin 1 ↦ -M 1 0)) := by
    rw [Matrix.isHamiltonianGenerator_hamiltonianBlock_iff]
    exact ⟨Matrix.IsSymm.ext fun _ _ ↦ rfl, Matrix.IsSymm.ext fun _ _ ↦ rfl⟩
  rw [Matrix.trace_fin_two]
  constructor
  · intro h
    have hrem : Matrix.IsHamiltonianGenerator
        (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
          (Matrix.of fun _ _ : Fin 1 ↦ M 0 0 + M 1 1)) := by
      have hsub := hH0.neg.add h
      rwa [hblk, neg_add_cancel_left] at hsub
    rw [Matrix.isHamiltonianGenerator_iff, Matrix.J, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      ← Matrix.fromBlocks_zero, Matrix.fromBlocks_inj] at hrem
    have h01 := congrFun (congrFun hrem.2.1 0) 0
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
      Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply, Matrix.of_apply, Matrix.zero_apply] at h01
    linarith
  · intro htr
    rw [hblk, htr]
    have hz : (Matrix.of fun _ _ : Fin 1 ↦ (0 : ℝ)) = 0 := by ext; rfl
    rw [hz, Matrix.fromBlocks_zero, add_zero]
    exact hH0

/-- A `2 × 2` real matrix belongs to the symplectic group `Sp(2, ℝ)` (after block reindexing) if
and only if its determinant equals `1`. -/
theorem toSymplecticIdx_mem_symplecticGroup_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    toSymplecticIdx M ∈ Matrix.symplecticGroup (Fin 1) ℝ ↔ M.det = 1 := by
  have hblk : toSymplecticIdx M = Matrix.fromBlocks
      (Matrix.of fun _ _ : Fin 1 ↦ M 0 0)
      (Matrix.of fun _ _ : Fin 1 ↦ M 0 1)
      (Matrix.of fun _ _ : Fin 1 ↦ M 1 0)
      (Matrix.of fun _ _ : Fin 1 ↦ M 1 1) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [finSumFinEquiv_inl_zero, finSumFinEquiv_inr_zero]
  rw [hblk, SymplecticGroup.mem_iff, Matrix.J, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj,
    Matrix.det_fin_two]
  have hmul (a b : ℝ) :
      (Matrix.of fun _ _ : Fin 1 ↦ a) * (Matrix.of fun _ _ : Fin 1 ↦ b) =
        Matrix.of fun _ _ : Fin 1 ↦ a * b := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ : Fin 1 ↦ 1 := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hneg (a : ℝ) : -(Matrix.of fun _ _ : Fin 1 ↦ a) = Matrix.of fun _ _ : Fin 1 ↦ -a := by
    ext i j; rfl
  have htr1 (a : ℝ) : (Matrix.of fun _ _ : Fin 1 ↦ a)ᵀ = Matrix.of fun _ _ : Fin 1 ↦ a := rfl
  simp only [Matrix.mul_zero, zero_add, add_zero, h1, hneg, htr1, hmul]
  constructor
  · intro h
    have h12 := congrFun (congrFun h.2.1 0) 0
    simp only [Matrix.add_apply, Matrix.of_apply] at h12
    linarith
  · intro hdet
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply] <;> linarith

/-- The Hill companion generator $A(t; a, \epsilon)$ is a Hamiltonian Lie-algebra generator at
every time $t \in \mathbb{R}$. -/
theorem isHamiltonianGenerator_hillGenerator (p : ℝ → ℝ) (a ε t : ℝ) :
    Matrix.IsHamiltonianGenerator (toSymplecticIdx (hillGenerator p a ε t)) :=
  (isHamiltonianGenerator_toSymplecticIdx_iff _).2 (trace_hillGenerator p a ε t)

/-- For continuous forcing `p`, the two-time Hill state-transition matrix
$\Theta(t, s; a, \epsilon)$ has determinant $1$ for all $t, s, a, \epsilon \in \mathbb{R}$. -/
theorem det_hillSTM_eq_one {p : ℝ → ℝ} (hp : Continuous p) (t s a ε : ℝ) :
    (hillSTM p t s a ε).det = 1 := by
  rw [hillSTM_def, TauCeti.det_linearPropagator_matrix (continuous_hillGenerator hp a ε) t s]
  simp [trace_hillGenerator]

/-- For continuous forcing `p`, the monodromy matrix $\Theta(2\pi, 0; a, \epsilon)$ has determinant
$1$. -/
theorem det_hillMonodromy_eq_one {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    (hillMonodromy p a ε).det = 1 :=
  hillMonodromy_def p a ε ▸ det_hillSTM_eq_one hp (2 * Real.pi) 0 a ε

/-- For continuous forcing `p`, the Hill state-transition matrix $\Theta(t, s; a, \epsilon)$ lies
in the symplectic group `Matrix.symplecticGroup (Fin 1) ℝ` (derived via
`Matrix.linearPropagator_mem_symplecticGroup` and Hamiltonian generator propagation). -/
theorem hillSTM_mem_symplecticGroup {p : ℝ → ℝ} (hp : Continuous p) (t s a ε : ℝ) :
    toSymplecticIdx (hillSTM p t s a ε) ∈ Matrix.symplecticGroup (Fin 1) ℝ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    LinearMap.mkContinuous
      { toFun := toSymplecticIdx
        map_add' := toSymplecticIdx_add
        map_smul' := toSymplecticIdx_smul }
      1 fun M ↦ by
        rw [one_mul, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
        exact_mod_cast Finset.sup_le fun r _ ↦ by
          change (∑ c : Fin 1 ⊕ Fin 1, ‖toSymplecticIdx M r c‖₊) ≤ _
          rw [show (∑ c : Fin 1 ⊕ Fin 1, ‖toSymplecticIdx M r c‖₊) =
              ∑ c : Fin 2, ‖M (finSumFinEquiv r) c‖₊ from
            Equiv.sum_comp (finSumFinEquiv (m := 1) (n := 1)) fun c ↦ ‖M (finSumFinEquiv r) c‖₊]
          exact Finset.le_sup (f := fun i : Fin 2 ↦ ∑ c : Fin 2, ‖M i c‖₊)
            (Finset.mem_univ (finSumFinEquiv r))
  have hcont_symp : Continuous (fun τ ↦ L (hillGenerator p a ε τ)) :=
    L.continuous.comp (continuous_hillGenerator hp a ε)
  have hY : ∀ τ, HasDerivAt (fun u ↦ L (hillSTM p u s a ε))
      (L (hillGenerator p a ε τ) * L (hillSTM p τ s a ε)) τ := fun τ ↦
    (L.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_hillSTM hp τ s a ε)).congr_deriv
      (toSymplecticIdx_mul _ _)
  have heq := TauCeti.eq_linearPropagator_mul hcont_symp hY t s
  have hLs : L (hillSTM p s s a ε) = 1 := by
    change toSymplecticIdx (hillSTM p s s a ε) = 1
    rw [hillSTM_self hp s a ε, toSymplecticIdx_one]
  rw [hLs, mul_one] at heq
  change L (hillSTM p t s a ε) ∈ Matrix.symplecticGroup (Fin 1) ℝ
  rw [heq]
  exact Matrix.linearPropagator_mem_symplecticGroup hcont_symp
    (isHamiltonianGenerator_hillGenerator p a ε) t s

/-- For continuous forcing `p`, the monodromy matrix $\Theta(2\pi, 0; a, \epsilon)$ belongs to
`Matrix.symplecticGroup (Fin 1) ℝ`. -/
theorem hillMonodromy_mem_symplecticGroup {p : ℝ → ℝ} (hp : Continuous p) (a ε : ℝ) :
    toSymplecticIdx (hillMonodromy p a ε) ∈ Matrix.symplecticGroup (Fin 1) ℝ :=
  hillMonodromy_def p a ε ▸ hillSTM_mem_symplecticGroup hp (2 * Real.pi) 0 a ε

/-- Explicit Liouville logarithmic-derivative calculation for $\Theta(t, 0; a, \epsilon)$:
$\frac{1}{\det \Theta(t, 0)} \frac{\mathrm{d}\det \Theta(t, 0)}{\mathrm{d}t} =
\mathrm{Tr}\{(A(t) \Theta(t, 0)) \Theta(t, 0)^{-1}\}$. -/
theorem deriv_det_hillSTM_div_det_eq_trace {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    deriv (fun τ ↦ (hillSTM p τ 0 a ε).det) t / (hillSTM p t 0 a ε).det =
      ((hillGenerator p a ε t * hillSTM p t 0 a ε) * (hillSTM p t 0 a ε)⁻¹).trace := by
  have hd := Matrix.hasDerivAt_det_of_mul_left (hasDerivAt_hillSTM hp t 0 a ε)
  have hdet : IsUnit (hillSTM p t 0 a ε).det := det_hillSTM_eq_one hp t 0 a ε ▸ isUnit_one
  rw [hd.deriv, mul_div_cancel_right₀ _ hdet.ne_zero, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Cancellation $\mathrm{Tr}\{(A(t)\Theta(t, 0))\Theta(t, 0)^{-1}\} = \mathrm{Tr}\{A(t)\}$ in the
Liouville calculation for Hill's equation. -/
theorem trace_hillGenerator_mul_hillSTM_mul_inv {p : ℝ → ℝ} (hp : Continuous p) (t a ε : ℝ) :
    ((hillGenerator p a ε t * hillSTM p t 0 a ε) * (hillSTM p t 0 a ε)⁻¹).trace =
      (hillGenerator p a ε t).trace := by
  have hdet : IsUnit (hillSTM p t 0 a ε).det := det_hillSTM_eq_one hp t 0 a ε ▸ isUnit_one
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Vanishing of $\mathrm{Tr}\{(A(t)\Theta(t, 0))\Theta(t, 0)^{-1}\} = 0$ for Hill's equation. -/
theorem trace_hillGenerator_mul_hillSTM_mul_inv_eq_zero {p : ℝ → ℝ} (hp : Continuous p)
    (t a ε : ℝ) :
    ((hillGenerator p a ε t * hillSTM p t 0 a ε) * (hillSTM p t 0 a ε)⁻¹).trace = 0 := by
  rw [trace_hillGenerator_mul_hillSTM_mul_inv hp, trace_hillGenerator]

end Papers.arxiv_2408_08390

end
