module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agissilaos Athanassoulis, Theodoros
   Katsaounis, Irene Kyza, "Efficient numerical approximations for a non-conservative Nonlinear
   Schrodinger equation appearing in wind-forced ocean waves", arXiv:2401.16835,
   https://arxiv.org/abs/2401.16835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16835.FiniteElementSpaces
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Relaxation Numerical Scheme and Discrete Balance Laws

This module formalizes the linearly implicit relaxation time-stepping scheme and its discrete
mass and energy balance laws for the non-conservative nonlinear Schrödinger equation (NCNLS)
$$\mathrm{i} u_t + p(t)\Delta u + q(t)|u|^2 u + \mathrm{i} r(t) u = 0$$
on a bounded open domain $\Omega \subset \mathbb{R}^d$ with homogeneous Dirichlet boundary
conditions (`main.tex`, Sections 3.1–3.3 and 5.1):

1. **Discrete time grid and finite-difference operators (`TimeGrid`, `discreteBackwardDiff`,
   `discreteMidpoint`)**: non-uniform temporal grid $0 = t_0 < t_1 < \dots$, variable steps
   $k_n = t_{n+1} - t_n$ with ghost step $k_{-1} = k_0$, midpoint times
   $t_{n+1/2} = (t_{n+1} + t_n)/2$, backward difference quotient
   $\bar{\partial} U^n = (U^{n+1} - U^n)/k_n$, and midpoint average
   $U^{n+1/2} = (U^{n+1} + U^n)/2$.
2. **Time-discrete and fully-discrete relaxation schemes (`IsTimeDiscreteRelaxationStep`,
   `IsFullyDiscreteRelaxationStep`, `fdRelaxation_constStep_iff`,
   `phi_isRealValued_of_fdRelaxation`)**: coupled updates for $(U_h^n, \Phi_h^{n-1/2})$ on
   `ComplexDirichletFESpace hmesh ℓ`, specialization to constant time steps, and preservation of
   real-valuedness for the auxiliary relaxation field $\Phi_h^{n+1/2}$.
3. **Local discrete mass balance (`discreteMass`, `fdRelaxation_local_mass_balance`,
   `fdRelaxation_mass_backward_diff`, `fdRelaxation_mass_conserved`)**: exact step-by-step mass
   balance $\mathcal{M}_h^{n+1} = \mathcal{M}_h^n - 2 k_n r_{n+1/2} \|U_h^{n+1/2}\|_{L^2}^2$
   and conservative limit $r \equiv 0$.
4. **Local discrete energy balance (`discreteKineticEnergy`, `relaxationDiscretePotentialEnergy`,
   `inner_two_normSq_sub_self`, `fdRelaxation_local_energy_balance_varStep`,
   `fdRelaxation_local_energy_balance`, `fdRelaxation_energy_conserved`)**: exact step-by-step
   kinetic and relaxation potential energy balance law, Remark 3.2's potential identity, and
   conservative energy invariance when $r \equiv 0$ with constant $p, q$.
5. **Runge–Kutta stage reformulation, improved initialization, and non-vacuity
   (`IsRelaxationRKStageStep`, `fdRelaxation_constStep_iff_rkStage`, `ImprovedRelaxationInit`,
   `exists_nontrivial_fdRelaxation_step`)**: equivalence with the two-stage implementation,
   half-step initialization preserving real-valuedness of $\Phi_h^{1/2}$, and a concrete nontrivial
   damped step witness in $1\mathrm{D}$.

## Formalization Notes

1. **Energy balance signs (`\eqref{debl}`)**: In `arXiv:2401.16835`, display equation
   `\eqref{debl}` writes $+\frac{1}{4} q_{n+1/2} \bar{\partial}(\mathcal{E}_{p,h}^n)$ on the
   left-hand side and $+r_{n+1/2}(\dots)$ on the right-hand side, propagating the sign slip from
   the continuous energy balance `\eqref{ebl}` (`ContinuousBalance.lean`). Taking imaginary parts
   of the tested relaxation scheme yields
   $-\mathrm{Im}(\mathrm{i} q_{n+1/2} \int_\Omega \Phi_h^{n+1/2} U_h^{n+1/2}
   \bar{\partial}\bar{U}_h^n \, dx) = -\frac{1}{4} q_{n+1/2} \bar{\partial}(\mathcal{E}_{p,h}^n)$
   and $\mathrm{Im}(r_{n+1/2} \int_\Omega U_h^{n+1/2} \bar{\partial}\bar{U}_h^n \, dx) =
   r_{n+1/2}(p_{n+1/2}\|\nabla U_h^{n+1/2}\|^2 -
   q_{n+1/2}\int_\Omega \Phi_h^{n+1/2}|U_h^{n+1/2}|^2\,dx)$ on the left-hand side, so moving
   the damping term to the right-hand side gives the exact balance law
   $\frac{1}{2} p_{n+1/2} \bar{\partial}(\mathcal{E}_{\kappa,h}^n) -
   \frac{1}{4} q_{n+1/2} \bar{\partial}(\mathcal{E}_{p,h}^n) =
   -r_{n+1/2}\bigl(p_{n+1/2}\|\nabla U_h^{n+1/2}\|^2 -
   q_{n+1/2}\int_\Omega \Phi_h^{n+1/2}|U_h^{n+1/2}|^2\,dx\bigr)$, matching the continuous
   balance law `continuous_energy_balance` in `ContinuousBalance.lean`.
2. **Equal-step condition in `\eqref{debl}`**: Substituting the relaxation update for
   $\Phi_h^{n-1/2} - \Phi_h^{n+1/2}$ into `\eqref{debl}` requires equal consecutive time steps
   $k_{n-1} = k_n$; for general steps $k_{n-1}, k_n$, the identity carries the additional
   remainder $-\frac{q_{n+1/2}(k_n - k_{n-1})}{4 k_n (k_n + k_{n-1})}
   \|\Phi_h^{n+1/2} - \Phi_h^{n-1/2}\|_{L^2}^2$ (`fdRelaxation_local_energy_balance_varStep`),
   which vanishes when $k_{n-1} = k_n$ (`fdRelaxation_local_energy_balance`).
3. **Runge–Kutta stage right-hand side (`\eqref{FDrelax2}`)**: Display equation `\eqref{FDrelax2}`
   prints $k U_h^n$ on the right-hand side of the stage equation for $U_h^{n+1/2}$. Multiplying
   $\bar{\partial} U_h^n = \frac{2}{k}(U_h^{n+1/2} - U_h^n)$ in `\eqref{FDrelax1}` by
   $\frac{k}{2}$ produces $U_h^n$ (without the factor $k$); `IsRelaxationRKStageStep` uses the
   consistent right-hand side $U_h^n$.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16835

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Discrete Time Grid and Difference/Midpoint Operators -/

section TimeGridAndOperators

/-- Non-uniform temporal grid `0 = t_0 < t_1 < ...` with variable step sizes
`k_n = t_{n+1} - t_n` and ghost step `k_{-1} = k_0`. -/
structure TimeGrid where
  /-- Grid node times `t_n`. -/
  node : ℕ → ℝ
  /-- Initial time `t_0 = 0`. -/
  node_zero : node 0 = 0
  /-- Strict monotonicity `t_n < t_{n+1}`. -/
  strictMono : StrictMono node

namespace TimeGrid

/-- Variable time step `k_n = t_{n+1} - t_n`. -/
@[expose]
def step (G : TimeGrid) (n : ℕ) : ℝ := G.node (n + 1) - G.node n

theorem step_def (G : TimeGrid) : G.step = fun n ↦ G.node (n + 1) - G.node n := rfl

@[simp, grind =]
theorem step_apply (G : TimeGrid) (n : ℕ) : G.step n = G.node (n + 1) - G.node n := rfl

theorem step_pos (G : TimeGrid) (n : ℕ) : 0 < G.step n :=
  sub_pos.mpr (G.strictMono (Nat.lt_succ_self n))

theorem step_ne_zero (G : TimeGrid) (n : ℕ) : G.step n ≠ 0 := (G.step_pos n).ne'

/-- Preceding time step `k_{n-1}` with ghost initialization `k_{-1} = k_0`. -/
@[expose]
def prevStep (G : TimeGrid) : ℕ → ℝ
  | 0 => G.step 0
  | n + 1 => G.step n

@[simp, grind =]
theorem prevStep_zero (G : TimeGrid) : G.prevStep 0 = G.step 0 := rfl

@[simp, grind =]
theorem prevStep_succ (G : TimeGrid) (n : ℕ) : G.prevStep (n + 1) = G.step n := rfl

theorem prevStep_pos (G : TimeGrid) (n : ℕ) : 0 < G.prevStep n := by
  cases n with
  | zero => exact G.step_pos 0
  | succ n => exact G.step_pos n

theorem prevStep_ne_zero (G : TimeGrid) (n : ℕ) : G.prevStep n ≠ 0 := (G.prevStep_pos n).ne'

theorem step_add_prevStep_pos (G : TimeGrid) (n : ℕ) : 0 < G.step n + G.prevStep n :=
  add_pos (G.step_pos n) (G.prevStep_pos n)

theorem step_add_prevStep_ne_zero (G : TimeGrid) (n : ℕ) : G.step n + G.prevStep n ≠ 0 :=
  (G.step_add_prevStep_pos n).ne'

/-- Midpoint time `t_{n+1/2} = (t_{n+1} + t_n) / 2`. -/
@[expose]
def midpoint (G : TimeGrid) (n : ℕ) : ℝ := (G.node (n + 1) + G.node n) / 2

theorem midpoint_def (G : TimeGrid) : G.midpoint = fun n ↦ (G.node (n + 1) + G.node n) / 2 := rfl

@[simp, grind =]
theorem midpoint_apply (G : TimeGrid) (n : ℕ) :
    G.midpoint n = (G.node (n + 1) + G.node n) / 2 := rfl

end TimeGrid

/-- Discrete backward difference quotient `\bar{\partial} U^n = (U^{n+1} - U^n) / k_n`. -/
@[expose]
def discreteBackwardDiff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℝ) (u_curr u_next : V) : V :=
  k⁻¹ • (u_next - u_curr)

theorem discreteBackwardDiff_def {V : Type*} [AddCommGroup V] [Module ℝ V] :
    @discreteBackwardDiff V _ _ = fun k u_curr u_next ↦ k⁻¹ • (u_next - u_curr) := rfl

@[simp, grind =]
theorem discreteBackwardDiff_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (k : ℝ) (u_curr u_next : V) :
    discreteBackwardDiff k u_curr u_next = k⁻¹ • (u_next - u_curr) := rfl

/-- Discrete midpoint average `U^{n+1/2} = (U^{n+1} + U^n) / 2`. -/
@[expose]
def discreteMidpoint {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u_curr u_next : V) : V :=
  (1 / 2 : ℝ) • (u_next + u_curr)

theorem discreteMidpoint_def {V : Type*} [AddCommGroup V] [Module ℝ V] :
    @discreteMidpoint V _ _ = fun u_curr u_next ↦ (1 / 2 : ℝ) • (u_next + u_curr) := rfl

@[simp, grind =]
theorem discreteMidpoint_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u_curr u_next : V) :
    discreteMidpoint u_curr u_next = (1 / 2 : ℝ) • (u_next + u_curr) := rfl

theorem discreteBackwardDiff_real (k a b : ℝ) :
    discreteBackwardDiff k a b = (b - a) / k := by
  rw [discreteBackwardDiff_apply, smul_eq_mul, div_eq_inv_mul]

theorem discreteMidpoint_real (a b : ℝ) :
    discreteMidpoint a b = (b + a) / 2 := by
  rw [discreteMidpoint_apply, smul_eq_mul]
  ring

theorem discreteBackwardDiff_complex (k : ℝ) (z w : ℂ) :
    discreteBackwardDiff k z w = ((k⁻¹ : ℝ) : ℂ) * (w - z) := by
  rw [discreteBackwardDiff_apply, Complex.real_smul]

theorem discreteMidpoint_complex (z w : ℂ) :
    discreteMidpoint z w = ((1 / 2 : ℝ) : ℂ) * (w + z) := by
  rw [discreteMidpoint_apply, Complex.real_smul]

end TimeGridAndOperators

/-! ### 2. Time-Discrete and Fully-Discrete Relaxation Schemes -/

section RelaxationSchemes

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Single time step of the semi-discrete relaxation scheme (`\eqref{TDrelax}`) on `Ω`. -/
@[expose]
def IsTimeDiscreteRelaxationStep (Ω : Set Euc[d])
    (k_prev k p_mid q_mid r_mid : ℝ)
    (U_curr U_next ΔU_mid : Euc[d] → ℂ) (Φ_curr Φ_next : Euc[d] → ℝ) : Prop :=
  (∀ x ∈ Ω,
    (k_prev / (k + k_prev)) * Φ_next x + (k / (k + k_prev)) * Φ_curr x = ‖U_curr x‖ ^ 2) ∧
  (∀ x ∈ Ω,
    discreteBackwardDiff k (U_curr x) (U_next x) -
      Complex.I * (p_mid : ℂ) * ΔU_mid x -
      Complex.I * (q_mid : ℂ) * (Φ_next x : ℂ) * discreteMidpoint (U_curr x) (U_next x) +
      (r_mid : ℂ) * discreteMidpoint (U_curr x) (U_next x) = 0)

omit [NeZero d] in
theorem isTimeDiscreteRelaxationStep_def (Ω : Set Euc[d]) :
    @IsTimeDiscreteRelaxationStep d Ω =
      fun (k_prev k p_mid q_mid r_mid : ℝ)
        (U_curr U_next ΔU_mid : Euc[d] → ℂ) (Φ_curr Φ_next : Euc[d] → ℝ) ↦
        (∀ x ∈ Ω,
          (k_prev / (k + k_prev)) * Φ_next x + (k / (k + k_prev)) * Φ_curr x =
            ‖U_curr x‖ ^ 2) ∧
        (∀ x ∈ Ω,
          discreteBackwardDiff k (U_curr x) (U_next x) -
            Complex.I * (p_mid : ℂ) * ΔU_mid x -
            Complex.I * (q_mid : ℂ) * (Φ_next x : ℂ) * discreteMidpoint (U_curr x) (U_next x) +
            (r_mid : ℂ) * discreteMidpoint (U_curr x) (U_next x) = 0) := rfl

/-- Single time step of the fully-discrete relaxation scheme (`\eqref{FDrelax}`), relating
`(U_curr, Φ_curr) = (U_h^n, Φ_h^{n-1/2})` and `(U_next, Φ_next) = (U_h^{n+1}, Φ_h^{n+1/2})`. -/
@[expose]
def IsFullyDiscreteRelaxationStep
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (k_prev k p_mid q_mid r_mid : ℝ)
    (U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ) : Prop :=
  ((k_prev / (k + k_prev)) : ℂ) • Φ_next + ((k / (k + k_prev)) : ℂ) • Φ_curr =
      l2Projection hmesh ℓ (fun x ↦ ((‖U_curr x‖ ^ 2 : ℝ) : ℂ)) ∧
    discreteBackwardDiff k U_curr U_next +
      Complex.I • ((p_mid : ℂ) •
        negDiscreteLaplacian_of_fe hmesh ℓ (discreteMidpoint U_curr U_next)) -
      Complex.I • ((q_mid : ℂ) •
        l2Projection hmesh ℓ (fun x ↦ Φ_next x * discreteMidpoint U_curr U_next x)) +
      ((r_mid : ℂ) • discreteMidpoint U_curr U_next) = 0

theorem isFullyDiscreteRelaxationStep_def
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ) :
    IsFullyDiscreteRelaxationStep hmesh ℓ =
      fun (k_prev k p_mid q_mid r_mid : ℝ)
        (U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ) ↦
        ((k_prev / (k + k_prev)) : ℂ) • Φ_next + ((k / (k + k_prev)) : ℂ) • Φ_curr =
            l2Projection hmesh ℓ (fun x ↦ ((‖U_curr x‖ ^ 2 : ℝ) : ℂ)) ∧
          discreteBackwardDiff k U_curr U_next +
            Complex.I • ((p_mid : ℂ) •
              negDiscreteLaplacian_of_fe hmesh ℓ (discreteMidpoint U_curr U_next)) -
            Complex.I • ((q_mid : ℂ) •
              l2Projection hmesh ℓ (fun x ↦ Φ_next x * discreteMidpoint U_curr U_next x)) +
            ((r_mid : ℂ) • discreteMidpoint U_curr U_next) = 0 := rfl

/-- Multi-step solution predicate for the fully-discrete relaxation scheme on a `TimeGrid`
for `0 ≤ n < N`. -/
@[expose]
def IsFullyDiscreteRelaxationSol
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (G : TimeGrid) (p q r : ℝ → ℝ) (N : ℕ)
    (U Φ : ℕ → ComplexDirichletFESpace hmesh ℓ) : Prop :=
  ∀ n < N, IsFullyDiscreteRelaxationStep hmesh ℓ (G.prevStep n) (G.step n)
    (p (G.midpoint n)) (q (G.midpoint n)) (r (G.midpoint n))
    (U n) (U (n + 1)) (Φ n) (Φ (n + 1))

theorem isFullyDiscreteRelaxationSol_def
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ) :
    IsFullyDiscreteRelaxationSol hmesh ℓ =
      fun G p q r N U Φ ↦ ∀ n < N, IsFullyDiscreteRelaxationStep hmesh ℓ
        (G.prevStep n) (G.step n) (p (G.midpoint n)) (q (G.midpoint n)) (r (G.midpoint n))
        (U n) (U (n + 1)) (Φ n) (Φ (n + 1)) := rfl

/-- Constant-timestep equivalence (`\eqref{FDrelax1}`): when `k_prev = k ≠ 0`, the relaxation
weight equation reduces to `Φ_next = 2 • 𝒫_h(|U_curr|^2) - Φ_curr`. -/
theorem fdRelaxation_constStep_iff
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k p_mid q_mid r_mid : ℝ} (hk : k ≠ 0)
    {U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ} :
    IsFullyDiscreteRelaxationStep hmesh ℓ k k p_mid q_mid r_mid
      U_curr U_next Φ_curr Φ_next ↔
    Φ_next = (2 : ℂ) • l2Projection hmesh ℓ (fun x ↦ ((‖U_curr x‖ ^ 2 : ℝ) : ℂ)) - Φ_curr ∧
    discreteBackwardDiff k U_curr U_next +
      Complex.I • ((p_mid : ℂ) •
        negDiscreteLaplacian_of_fe hmesh ℓ (discreteMidpoint U_curr U_next)) -
      Complex.I • ((q_mid : ℂ) •
        l2Projection hmesh ℓ (fun x ↦ Φ_next x * discreteMidpoint U_curr U_next x)) +
      ((r_mid : ℂ) • discreteMidpoint U_curr U_next) = 0 := by
  have hk2 : k + k ≠ 0 := by
    intro h
    apply hk
    linarith
  have hhalf_real : k / (k + k) = 1 / 2 := by
    field_simp [hk, hk2]
    norm_num
  have hhalf : ((k / (k + k)) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_div, hhalf_real]
  refine and_congr_left fun _ ↦ ?_
  rw [hhalf]
  constructor
  · intro h
    have h2 := congrArg ((2 : ℂ) • ·) h
    have hlhs : (2 : ℂ) • (((1 / 2 : ℝ) : ℂ) • Φ_next + ((1 / 2 : ℝ) : ℂ) • Φ_curr) =
        Φ_next + Φ_curr := by
      rw [smul_add, smul_smul, smul_smul]
      norm_num
    rw [hlhs] at h2
    exact eq_sub_of_add_eq h2
  · intro h
    rw [h, smul_sub, smul_smul]
    norm_num

/-- Preservation of real-valuedness of `Φ` across a single relaxation step. -/
theorem phi_next_isRealValued_of_step
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k_prev k p_mid q_mid r_mid : ℝ} (hk_prev : k_prev ≠ 0) (hk_sum : k + k_prev ≠ 0)
    {U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsFullyDiscreteRelaxationStep hmesh ℓ k_prev k p_mid q_mid r_mid
      U_curr U_next Φ_curr Φ_next)
    (hΦ_curr : Φ_curr.isRealValued) :
    Φ_next.isRealValued := by
  have hproj : (l2Projection hmesh ℓ (fun x ↦ ((‖U_curr x‖ ^ 2 : ℝ) : ℂ))).isRealValued :=
    l2Projection_isRealValued hmesh ℓ (.of_forall fun _ ↦ Complex.ofReal_im _)
  have him := congrArg ComplexDirichletFESpace.im hstep.1
  rw [← Complex.ofReal_add, ← Complex.ofReal_div, ← Complex.ofReal_div] at him
  simp only [ComplexDirichletFESpace.im_add, ComplexDirichletFESpace.im_smul,
    Complex.ofReal_re, Complex.ofReal_im, zero_smul, add_zero,
    (ComplexDirichletFESpace.isRealValued_iff_im_eq_zero Φ_curr).mp hΦ_curr,
    (ComplexDirichletFESpace.isRealValued_iff_im_eq_zero _).mp hproj, smul_zero] at him
  rw [ComplexDirichletFESpace.isRealValued_iff_im_eq_zero]
  exact (smul_eq_zero.mp him).resolve_left (div_ne_zero hk_prev hk_sum)

/-- Preservation of real-valuedness of `Φ n` for all `n ≤ N` along a fully-discrete relaxation
solution starting from a real-valued `Φ 0`. -/
theorem phi_isRealValued_of_fdRelaxation
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {G : TimeGrid} {p q r : ℝ → ℝ} {N : ℕ}
    {U Φ : ℕ → ComplexDirichletFESpace hmesh ℓ}
    (hsol : IsFullyDiscreteRelaxationSol hmesh ℓ G p q r N U Φ)
    (hΦ0 : (Φ 0).isRealValued) :
    ∀ n ≤ N, (Φ n).isRealValued := by
  intro n hn
  induction n with
  | zero => exact hΦ0
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hn
    exact phi_next_isRealValued_of_step (G.prevStep_ne_zero m) (G.step_add_prevStep_ne_zero m)
      (hsol m hm) (ih (Nat.le_of_lt hm))

end RelaxationSchemes

/-! ### 3. Lemma 3.1: Local Discrete Mass Balance -/

section DiscreteMassBalance

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

omit [NeZero d] in
private lemma memLp_two_of_continuousOn_closure
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {v : Euc[d] → ℂ} (hv : ContinuousOn v (closure Ω)) :
    MemLp v 2 (volume.restrict Ω) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
  exact (TauCeti.memLp_top_of_continuousOn_closure (Ω := ⟨Ω, hmesh.isOpen⟩) volume
    hmesh.isBounded hv).mono_exponent (μ := volume.restrict Ω) le_top

omit [NeZero d] in
private lemma integrableOn_of_continuousOn_closure
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {f : Euc[d] → ℝ} (hf : ContinuousOn f (closure Ω)) :
    IntegrableOn f Ω volume :=
  (hf.integrableOn_compact hmesh.isCompact_closure).mono_set subset_closure

/-- Discrete mass functional `\mathcal{M}_h^n = \|U_h^n\|_{L^2(\Omega)}^2`. -/
@[expose]
def discreteMass {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (u : ComplexDirichletFESpace hmesh ℓ) : ℝ :=
  ‖u‖ ^ 2

theorem discreteMass_def {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ} :
    @discreteMass d _ Ω mesh σ Q hmesh ℓ = fun u ↦ ‖u‖ ^ 2 := rfl

@[simp, grind =]
theorem discreteMass_apply {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (u : ComplexDirichletFESpace hmesh ℓ) :
    discreteMass u = ‖u‖ ^ 2 := rfl

theorem discreteMass_nonneg {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (u : ComplexDirichletFESpace hmesh ℓ) : 0 ≤ discreteMass u :=
  sq_nonneg _

theorem discreteMass_eq_setIntegral {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (u : ComplexDirichletFESpace hmesh ℓ) :
    discreteMass u = ∫ x in Ω, ‖u x‖ ^ 2 :=
  ComplexDirichletFESpace.norm_sq_eq_setIntegral u

private lemma re_inner_midpoint_backwardDiff
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (k : ℝ) (U_curr U_next : ComplexDirichletFESpace hmesh ℓ) :
    (⟪discreteMidpoint U_curr U_next, discreteBackwardDiff k U_curr U_next⟫_ℂ).re =
      (1 / (2 * k)) * (‖U_next‖ ^ 2 - ‖U_curr‖ ^ 2) := by
  have hm : discreteMidpoint U_curr U_next = ((1 / 2 : ℝ) : ℂ) • (U_next + U_curr) := by
    rw [discreteMidpoint_apply, ← IsScalarTower.algebraMap_smul ℂ]
    rfl
  have hd : discreteBackwardDiff k U_curr U_next = ((k⁻¹ : ℝ) : ℂ) • (U_next - U_curr) := by
    rw [discreteBackwardDiff_apply, ← IsScalarTower.algebraMap_smul ℂ]
    rfl
  rw [hm, hd, inner_smul_left, inner_smul_right]
  have hconj : starRingEnd ℂ ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  rw [hconj, ← mul_assoc, ← Complex.ofReal_mul]
  have hexp : ⟪U_next + U_curr, U_next - U_curr⟫_ℂ =
      ⟪U_next, U_next⟫_ℂ - ⟪U_next, U_curr⟫_ℂ + ⟪U_curr, U_next⟫_ℂ - ⟪U_curr, U_curr⟫_ℂ := by
    rw [inner_add_left, inner_sub_right, inner_sub_right]
    ring
  rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h1 : ⟪U_next, U_next⟫_ℂ = ((‖U_next‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪U_next, U_next⟫_ℂ = algebraMap ℝ ℂ (‖U_next‖ ^ 2)
    exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) U_next
  have h2 : ⟪U_curr, U_curr⟫_ℂ = ((‖U_curr‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪U_curr, U_curr⟫_ℂ = algebraMap ℝ ℂ (‖U_curr‖ ^ 2)
    exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) U_curr
  have h3 : (⟪U_curr, U_next⟫_ℂ).re = (⟪U_next, U_curr⟫_ℂ).re := by
    rw [← inner_conj_symm U_next U_curr, Complex.conj_re]
  simp only [Complex.sub_re, Complex.add_re, h1, h2, Complex.ofReal_re, h3]
  have hcoeff : (1 / 2 : ℝ) * k⁻¹ = 1 / (2 * k) := by ring
  rw [hcoeff]
  ring

private lemma inner_midpoint_proj_phi_mul_midpoint
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (Φ_next U_half : ComplexDirichletFESpace hmesh ℓ) (hΦ : Φ_next.isRealValued) :
    ⟪U_half, l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x)⟫_ℂ =
      ((∫ x in Ω, (Φ_next x).re * ‖U_half x‖ ^ 2 : ℝ) : ℂ) := by
  have hv : MemLp (fun x ↦ Φ_next x * U_half x) 2 (volume.restrict Ω) :=
    memLp_two_of_continuousOn_closure hmesh
      (Φ_next.continuousOn_closure.mul U_half.continuousOn_closure)
  rw [ComplexDirichletFESpace.inner_def]
  have hcomm : (∫ x in Ω, starRingEnd ℂ (U_half x) *
      l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x) x) =
      ∫ x in Ω, l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x) x *
        starRingEnd ℂ (U_half x) :=
    setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ mul_comm _ _
  rw [hcomm, l2Projection_spec_complex hmesh ℓ hv U_half]
  have hΦ_real : ∀ x : Euc[d], Φ_next x = ((Φ_next x).re : ℂ) := by
    intro x
    apply Complex.ext
    · rfl
    · simp [(ComplexDirichletFESpace.isRealValued_iff_im_eq_zero Φ_next).mp hΦ]
  have hpt : (fun x : Euc[d] ↦ (Φ_next x * U_half x) * starRingEnd ℂ (U_half x)) =
      fun x ↦ Complex.ofRealCLM ((Φ_next x).re * ‖U_half x‖ ^ 2) := by
    ext x
    rw [mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, hΦ_real x, ← Complex.ofReal_mul]
    rfl
  have hint : IntegrableOn (fun x ↦ (Φ_next x).re * ‖U_half x‖ ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hmesh
      ((Complex.continuous_re.comp_continuousOn Φ_next.continuousOn_closure).mul
        (U_half.continuousOn_closure.norm.pow 2))
  rw [hpt, Complex.ofRealCLM.integral_comp_comm hint]
  rfl

/-- **Lemma 3.1** (Local Discrete Mass Balance, `\eqref{dmbl}`): a step of the fully-discrete
relaxation scheme with real-valued `Φ_next` satisfies
`\mathcal{M}_h^{n+1} = \mathcal{M}_h^n - 2 k_n r_{n+1/2} \|U_h^{n+1/2}\|^2`. -/
theorem fdRelaxation_local_mass_balance
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k_prev k p_mid q_mid r_mid : ℝ} (hk : k ≠ 0)
    {U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsFullyDiscreteRelaxationStep hmesh ℓ k_prev k p_mid q_mid r_mid
      U_curr U_next Φ_curr Φ_next)
    (hΦ_next : Φ_next.isRealValued) :
    discreteMass U_next =
      discreteMass U_curr - 2 * k * r_mid * discreteMass (discreteMidpoint U_curr U_next) := by
  set U_half := discreteMidpoint U_curr U_next
  set dU := discreteBackwardDiff k U_curr U_next
  have hinner0 : ⟪U_half, dU +
      Complex.I • ((p_mid : ℂ) • negDiscreteLaplacian_of_fe hmesh ℓ U_half) -
      Complex.I • ((q_mid : ℂ) • l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x)) +
      ((r_mid : ℂ) • U_half)⟫_ℂ = 0 := by
    rw [hstep.2, inner_zero_right]
  rw [inner_add_right, inner_sub_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    at hinner0
  have hlap : ⟪U_half, negDiscreteLaplacian_of_fe hmesh ℓ U_half⟫_ℂ = (U_half.gradNormSq : ℂ) := by
    rw [ComplexDirichletFESpace.inner_def]
    have hcomm : (∫ x in Ω, starRingEnd ℂ (U_half x) *
        negDiscreteLaplacian_of_fe hmesh ℓ U_half x) =
        ∫ x in Ω, negDiscreteLaplacian_of_fe hmesh ℓ U_half x * starRingEnd ℂ (U_half x) :=
      setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ mul_comm _ _
    rw [hcomm, negDiscreteLaplacian_of_fe_self]
  have hproj := inner_midpoint_proj_phi_mul_midpoint Φ_next U_half hΦ_next
  have hself : ⟪U_half, U_half⟫_ℂ = ((‖U_half‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪U_half, U_half⟫_ℂ = algebraMap ℝ ℂ (‖U_half‖ ^ 2)
    exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) U_half
  rw [hlap, hproj, hself, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    at hinner0
  have hre := congrArg Complex.re hinner0
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_zero, add_zero] at hre
  rw [re_inner_midpoint_backwardDiff] at hre
  have hmul := congrArg (fun x : ℝ ↦ (2 * k) * x) hre
  have h2k : (2 * k) * (1 / (2 * k)) = 1 := by field_simp [hk]
  simp only [mul_zero] at hmul
  have hlin : ‖U_next‖ ^ 2 - ‖U_curr‖ ^ 2 + 2 * k * r_mid * ‖U_half‖ ^ 2 = 0 := by
    calc ‖U_next‖ ^ 2 - ‖U_curr‖ ^ 2 + 2 * k * r_mid * ‖U_half‖ ^ 2
        = (2 * k) * ((1 / (2 * k)) * (‖U_next‖ ^ 2 - ‖U_curr‖ ^ 2) + r_mid * ‖U_half‖ ^ 2) := by
          rw [mul_add, ← mul_assoc, h2k, one_mul]
          ring
      _ = 0 := hmul
  rw [discreteMass_apply, discreteMass_apply, discreteMass_apply]
  linarith

/-- Backward difference form of Lemma 3.1 (Remark 3.2):
`\bar{\partial} \mathcal{M}_h^n = -2 r_{n+1/2} \|U_h^{n+1/2}\|^2`. -/
theorem fdRelaxation_mass_backward_diff
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k_prev k p_mid q_mid r_mid : ℝ} (hk : k ≠ 0)
    {U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsFullyDiscreteRelaxationStep hmesh ℓ k_prev k p_mid q_mid r_mid
      U_curr U_next Φ_curr Φ_next)
    (hΦ_next : Φ_next.isRealValued) :
    discreteBackwardDiff k (discreteMass U_curr) (discreteMass U_next) =
      -2 * r_mid * discreteMass (discreteMidpoint U_curr U_next) := by
  rw [discreteBackwardDiff_real, fdRelaxation_local_mass_balance hk hstep hΦ_next]
  field_simp [hk]
  ring

/-- Global discrete mass conservation in the conservative limit `r ≡ 0` (Remark 3.1):
`\mathcal{M}_h^n = \mathcal{M}_h^0` for all `n ≤ N`. -/
theorem fdRelaxation_mass_conserved
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {G : TimeGrid} {p q r : ℝ → ℝ} {N : ℕ}
    {U Φ : ℕ → ComplexDirichletFESpace hmesh ℓ}
    (hsol : IsFullyDiscreteRelaxationSol hmesh ℓ G p q r N U Φ)
    (hΦ0 : (Φ 0).isRealValued)
    {n : ℕ} (hn : n ≤ N) (hr : ∀ m < n, r (G.midpoint m) = 0) :
    discreteMass (U n) = discreteMass (U 0) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hn
    have hΦ_succ : (Φ (m + 1)).isRealValued :=
      phi_isRealValued_of_fdRelaxation hsol hΦ0 (m + 1) hn
    rw [fdRelaxation_local_mass_balance (G.step_ne_zero m) (hsol m hm) hΦ_succ,
      hr m (Nat.lt_succ_self m), mul_zero, zero_mul, sub_zero]
    exact ih (Nat.le_of_lt hm) fun j hj ↦ hr j (Nat.lt_succ_of_lt hj)

end DiscreteMassBalance

/-! ### 4. Lemma 3.2: Local Discrete Energy Balance -/

section DiscreteEnergyBalance

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Discrete kinetic energy `\mathcal{E}_{\kappa,h}^n = \|\nabla_h U_h^n\|_{L^2(\Omega)}^2`. -/
@[expose]
def discreteKineticEnergy {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (u : ComplexDirichletFESpace hmesh ℓ) : ℝ :=
  u.gradNormSq

theorem discreteKineticEnergy_def {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ} :
    @discreteKineticEnergy d _ Ω mesh σ Q hmesh ℓ = fun u ↦ u.gradNormSq := rfl

@[simp, grind =]
theorem discreteKineticEnergy_apply {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (u : ComplexDirichletFESpace hmesh ℓ) :
    discreteKineticEnergy u = u.gradNormSq := rfl

/-- First discrete potential energy term
`\mathcal{E}_{p_1,h}^n = \int_\Omega |\Phi_h^{n-1/2}|^2`. -/
@[expose]
def discretePotentialEnergy1 {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (Φ_prev : ComplexDirichletFESpace hmesh ℓ) : ℝ :=
  ∫ x in Ω, ‖Φ_prev x‖ ^ 2

theorem discretePotentialEnergy1_def {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ} :
    @discretePotentialEnergy1 d _ Ω mesh σ Q hmesh ℓ =
      fun Φ_prev ↦ ∫ x in Ω, ‖Φ_prev x‖ ^ 2 := rfl

@[simp, grind =]
theorem discretePotentialEnergy1_apply {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (Φ_prev : ComplexDirichletFESpace hmesh ℓ) :
    discretePotentialEnergy1 Φ_prev = ∫ x in Ω, ‖Φ_prev x‖ ^ 2 := rfl

/-- Second discrete potential energy term
`\mathcal{E}_{p_2,h}^n = \int_\Omega \mathrm{Re}(\Phi_h^{n-1/2}) |U_h^n|^2`. -/
@[expose]
def discretePotentialEnergy2 {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (Φ_prev u : ComplexDirichletFESpace hmesh ℓ) : ℝ :=
  ∫ x in Ω, (Φ_prev x).re * ‖u x‖ ^ 2

theorem discretePotentialEnergy2_def {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ} :
    @discretePotentialEnergy2 d _ Ω mesh σ Q hmesh ℓ =
      fun Φ_prev u ↦ ∫ x in Ω, (Φ_prev x).re * ‖u x‖ ^ 2 := rfl

@[simp, grind =]
theorem discretePotentialEnergy2_apply {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (Φ_prev u : ComplexDirichletFESpace hmesh ℓ) :
    discretePotentialEnergy2 Φ_prev u = ∫ x in Ω, (Φ_prev x).re * ‖u x‖ ^ 2 := rfl

/-- Discrete relaxation potential energy
`\mathcal{E}_{p,h}^n = 2 \mathcal{E}_{p_2,h}^n - \mathcal{E}_{p_1,h}^n`. -/
@[expose]
def relaxationDiscretePotentialEnergy {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (Φ_prev u : ComplexDirichletFESpace hmesh ℓ) : ℝ :=
  2 * discretePotentialEnergy2 Φ_prev u - discretePotentialEnergy1 Φ_prev

theorem relaxationDiscretePotentialEnergy_def
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ} :
    @relaxationDiscretePotentialEnergy d _ Ω mesh σ Q hmesh ℓ =
      fun Φ_prev u ↦ 2 * discretePotentialEnergy2 Φ_prev u - discretePotentialEnergy1 Φ_prev := rfl

@[simp, grind =]
theorem relaxationDiscretePotentialEnergy_apply
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (Φ_prev u : ComplexDirichletFESpace hmesh ℓ) :
    relaxationDiscretePotentialEnergy Φ_prev u =
      2 * discretePotentialEnergy2 Φ_prev u - discretePotentialEnergy1 Φ_prev := rfl

/-- Discrete Hamiltonian energy
`\mathcal{E}_h^n(p_0, q_0) = \frac{1}{2} p_0 \mathcal{E}_{\kappa,h}^n -
\frac{1}{4} q_0 \mathcal{E}_{p,h}^n`. -/
@[expose]
def relaxationDiscreteTotalEnergy {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (p₀ q₀ : ℝ) (Φ_prev u : ComplexDirichletFESpace hmesh ℓ) : ℝ :=
  (1 / 2 : ℝ) * p₀ * discreteKineticEnergy u -
    (1 / 4 : ℝ) * q₀ * relaxationDiscretePotentialEnergy Φ_prev u

theorem relaxationDiscreteTotalEnergy_def
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ} :
    @relaxationDiscreteTotalEnergy d _ Ω mesh σ Q hmesh ℓ =
      fun p₀ q₀ Φ_prev u ↦
        (1 / 2 : ℝ) * p₀ * discreteKineticEnergy u -
          (1 / 4 : ℝ) * q₀ * relaxationDiscretePotentialEnergy Φ_prev u := rfl

@[simp, grind =]
theorem relaxationDiscreteTotalEnergy_apply
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (p₀ q₀ : ℝ) (Φ_prev u : ComplexDirichletFESpace hmesh ℓ) :
    relaxationDiscreteTotalEnergy p₀ q₀ Φ_prev u =
      (1 / 2 : ℝ) * p₀ * discreteKineticEnergy u -
        (1 / 4 : ℝ) * q₀ * relaxationDiscretePotentialEnergy Φ_prev u := rfl

/-- Pointwise identity from Remark 3.2: `(2 |u|^2 - |u|^2) |u|^2 = |u|^4`. -/
theorem inner_two_normSq_sub_self (u : ℂ) :
    (2 * ‖u‖ ^ 2 - ‖u‖ ^ 2) * ‖u‖ ^ 2 = ‖u‖ ^ 4 := by
  ring

private lemma gradFE_backwardDiff
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (k : ℝ) (U_curr U_next : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    (discreteBackwardDiff k U_curr U_next).gradFE x =
      ((k⁻¹ : ℝ) : ℂ) • (U_next.gradFE x - U_curr.gradFE x) := by
  rw [discreteBackwardDiff_apply, ← IsScalarTower.algebraMap_smul ℂ,
    ComplexDirichletFESpace.gradFE_smul, ComplexDirichletFESpace.gradFE_sub]
  rfl

private lemma gradFE_midpoint
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (U_curr U_next : ComplexDirichletFESpace hmesh ℓ) (x : Euc[d]) :
    (discreteMidpoint U_curr U_next).gradFE x =
      ((1 / 2 : ℝ) : ℂ) • (U_next.gradFE x + U_curr.gradFE x) := by
  rw [discreteMidpoint_apply, ← IsScalarTower.algebraMap_smul ℂ,
    ComplexDirichletFESpace.gradFE_smul, ComplexDirichletFESpace.gradFE_add]
  rfl

private lemma aestronglyMeasurable_gradFE
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (u : ComplexDirichletFESpace hmesh ℓ) :
    AEStronglyMeasurable (fun x ↦ u.gradFE x) (volume.restrict Ω) := by
  have hre := (FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM
      (u.re : FiniteElement.ConformingScalarFE hmesh ℓ))).aestronglyMeasurable
  have him := (FiniteElement.memLp_piecewiseGrad hmesh
    (FiniteElement.ConformingFE.toSubmoduleLM
      (u.im : FiniteElement.ConformingScalarFE hmesh ℓ))).aestronglyMeasurable
  have hdecomp : (fun x : Euc[d] ↦ u.gradFE x) =
      fun x ↦ ∑ j : Fin d, ((u.gradFE x).ofLp j) • EuclideanSpace.single j (1 : ℂ) := by
    ext x j
    simp [Pi.single_apply]
  rw [hdecomp]
  refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
  have hj_re : AEStronglyMeasurable
      (fun x : Euc[d] ↦ (((u.re : FiniteElement.ConformingScalarFE hmesh ℓ).grad x).ofLp j : ℂ))
      (volume.restrict Ω) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((EuclideanSpace.proj j).continuous).comp_aestronglyMeasurable hre)
  have hj_im : AEStronglyMeasurable
      (fun x : Euc[d] ↦
        Complex.I * (((u.im : FiniteElement.ConformingScalarFE hmesh ℓ).grad x).ofLp j : ℂ))
      (volume.restrict Ω) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (((EuclideanSpace.proj j).continuous).comp_aestronglyMeasurable him)).const_mul Complex.I
  exact (hj_re.add hj_im).smul_const _

private lemma re_inner_backwardDiff_negLaplacian_midpoint
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    (k : ℝ) (U_curr U_next : ComplexDirichletFESpace hmesh ℓ) :
    (⟪discreteBackwardDiff k U_curr U_next,
      negDiscreteLaplacian_of_fe hmesh ℓ (discreteMidpoint U_curr U_next)⟫_ℂ).re =
      (1 / (2 * k)) * (U_next.gradNormSq - U_curr.gradNormSq) := by
  set U_half := discreteMidpoint U_curr U_next
  set dU := discreteBackwardDiff k U_curr U_next
  rw [← inner_conj_symm, Complex.conj_re, ComplexDirichletFESpace.inner_def]
  have hconj_int :
      (∫ x in Ω, starRingEnd ℂ (negDiscreteLaplacian_of_fe hmesh ℓ U_half x) * dU x).re =
      (∫ x in Ω, negDiscreteLaplacian_of_fe hmesh ℓ U_half x * starRingEnd ℂ (dU x)).re := by
    rw [← Complex.conj_re, ← integral_conj]
    congr 1
    refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
    simp [mul_comm]
  rw [hconj_int, negDiscreteLaplacian_of_fe_spec_complex]
  have hint : IntegrableOn (fun x ↦ ⟪dU.gradFE x, U_half.gradFE x⟫_ℂ) Ω volume := by
    refine ((dU.integrableOn_norm_gradFE_sq.add U_half.integrableOn_norm_gradFE_sq).mono'
      ((aestronglyMeasurable_gradFE dU).inner (aestronglyMeasurable_gradFE U_half)) ?_)
    filter_upwards with x
    calc ‖⟪dU.gradFE x, U_half.gradFE x⟫_ℂ‖
        ≤ ‖dU.gradFE x‖ * ‖U_half.gradFE x‖ := norm_inner_le_norm _ _
      _ ≤ ‖dU.gradFE x‖ ^ 2 + ‖U_half.gradFE x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖dU.gradFE x‖ - ‖U_half.gradFE x‖),
            norm_nonneg (dU.gradFE x), norm_nonneg (U_half.gradFE x)]
  have hcomm : (∫ x in Ω, ⟪dU.gradFE x, U_half.gradFE x⟫_ℂ).re =
      ∫ x in Ω, (⟪dU.gradFE x, U_half.gradFE x⟫_ℂ).re := by
    change Complex.reCLM (∫ x in Ω, ⟪dU.gradFE x, U_half.gradFE x⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm hint]
    rfl
  rw [hcomm]
  have hpt : (fun x : Euc[d] ↦ (⟪dU.gradFE x, U_half.gradFE x⟫_ℂ).re) =
      fun x ↦ (1 / (2 * k)) * (‖U_next.gradFE x‖ ^ 2 - ‖U_curr.gradFE x‖ ^ 2) := by
    ext x
    rw [gradFE_backwardDiff, gradFE_midpoint, inner_smul_left, inner_smul_right]
    have hconj : starRingEnd ℂ ((k⁻¹ : ℝ) : ℂ) = ((k⁻¹ : ℝ) : ℂ) := Complex.conj_ofReal _
    rw [hconj, ← mul_assoc, ← Complex.ofReal_mul]
    have hexp : ⟪U_next.gradFE x - U_curr.gradFE x, U_next.gradFE x + U_curr.gradFE x⟫_ℂ =
        ⟪U_next.gradFE x, U_next.gradFE x⟫_ℂ + ⟪U_next.gradFE x, U_curr.gradFE x⟫_ℂ -
          ⟪U_curr.gradFE x, U_next.gradFE x⟫_ℂ - ⟪U_curr.gradFE x, U_curr.gradFE x⟫_ℂ := by
      rw [inner_sub_left, inner_add_right, inner_add_right]
      ring
    rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have h1 : ⟪U_next.gradFE x, U_next.gradFE x⟫_ℂ = ((‖U_next.gradFE x‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪U_next.gradFE x, U_next.gradFE x⟫_ℂ = algebraMap ℝ ℂ (‖U_next.gradFE x‖ ^ 2)
      exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U_next.gradFE x)
    have h2 : ⟪U_curr.gradFE x, U_curr.gradFE x⟫_ℂ = ((‖U_curr.gradFE x‖ ^ 2 : ℝ) : ℂ) := by
      change ⟪U_curr.gradFE x, U_curr.gradFE x⟫_ℂ = algebraMap ℝ ℂ (‖U_curr.gradFE x‖ ^ 2)
      exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U_curr.gradFE x)
    have h3 : (⟪U_curr.gradFE x, U_next.gradFE x⟫_ℂ).re =
        (⟪U_next.gradFE x, U_curr.gradFE x⟫_ℂ).re := by
      rw [← inner_conj_symm (U_next.gradFE x) (U_curr.gradFE x), Complex.conj_re]
    simp only [Complex.sub_re, Complex.add_re, h1, h2, Complex.ofReal_re, h3]
    have hcoeff : k⁻¹ * (1 / 2 : ℝ) = 1 / (2 * k) := by ring
    rw [hcoeff]
    ring
  rw [hpt, integral_const_mul,
    integral_sub U_next.integrableOn_norm_gradFE_sq U_curr.integrableOn_norm_gradFE_sq,
    ComplexDirichletFESpace.gradNormSq_def, ComplexDirichletFESpace.gradNormSq_def]

private lemma integral_phi_diff_mul_norm_sq
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k_prev k p_mid q_mid r_mid : ℝ} (hk_sum : k + k_prev ≠ 0)
    {U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsFullyDiscreteRelaxationStep hmesh ℓ k_prev k p_mid q_mid r_mid
      U_curr U_next Φ_curr Φ_next)
    (hΦ_curr : Φ_curr.isRealValued) (hΦ_next : Φ_next.isRealValued) :
    (∫ x in Ω, ((Φ_curr x).re - (Φ_next x).re) * ‖U_curr x‖ ^ 2) =
      -(1 / 2 : ℝ) * (discretePotentialEnergy1 Φ_next - discretePotentialEnergy1 Φ_curr) +
        ((k - k_prev) / (2 * (k + k_prev))) * discreteMass (Φ_next - Φ_curr) := by
  let ψ : ComplexDirichletFESpace hmesh ℓ := Φ_curr - Φ_next
  have hΦc_real : ∀ x : Euc[d], Φ_curr x = ((Φ_curr x).re : ℂ) := fun x ↦ by
    apply Complex.ext
    · rfl
    · simp [(ComplexDirichletFESpace.isRealValued_iff_im_eq_zero Φ_curr).mp hΦ_curr]
  have hΦn_real : ∀ x : Euc[d], Φ_next x = ((Φ_next x).re : ℂ) := fun x ↦ by
    apply Complex.ext
    · rfl
    · simp [(ComplexDirichletFESpace.isRealValued_iff_im_eq_zero Φ_next).mp hΦ_next]
  have hψ_star : ∀ x : Euc[d], starRingEnd ℂ (ψ x) = (((Φ_curr x).re - (Φ_next x).re : ℝ) : ℂ) :=
    fun x ↦ by
      dsimp only [ψ]
      rw [ComplexDirichletFESpace.coe_sub, Pi.sub_apply, hΦc_real x, hΦn_real x,
        ← Complex.ofReal_sub, Complex.conj_ofReal]
      simp only [Complex.ofReal_re]
  have hv : MemLp (fun x ↦ ((‖U_curr x‖ ^ 2 : ℝ) : ℂ)) 2 (volume.restrict Ω) :=
    memLp_two_of_continuousOn_closure hmesh
      (Complex.continuous_ofReal.comp_continuousOn (U_curr.continuousOn_closure.norm.pow 2))
  have hproj := l2Projection_spec_complex hmesh ℓ hv ψ
  rw [← hstep.1] at hproj
  have hlhs_pt : (fun x : Euc[d] ↦
      (((k_prev / (k + k_prev)) : ℂ) • Φ_next + ((k / (k + k_prev)) : ℂ) • Φ_curr) x *
        starRingEnd ℂ (ψ x)) =
      fun x ↦ Complex.ofRealCLM
        (((k_prev / (k + k_prev)) * (Φ_next x).re + (k / (k + k_prev)) * (Φ_curr x).re) *
          ((Φ_curr x).re - (Φ_next x).re)) := by
    ext x
    rw [ComplexDirichletFESpace.coe_add, Pi.add_apply, ComplexDirichletFESpace.coe_smul,
      ComplexDirichletFESpace.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      hΦn_real x, hΦc_real x, hψ_star x]
    simp only [Complex.ofRealCLM_apply]
    push_cast
    simp only [Complex.ofReal_re]
  have hrhs_pt : (fun x : Euc[d] ↦ ((‖U_curr x‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (ψ x)) =
      fun x ↦ Complex.ofRealCLM (((Φ_curr x).re - (Φ_next x).re) * ‖U_curr x‖ ^ 2) := by
    ext x
    rw [hψ_star x]
    simp only [Complex.ofRealCLM_apply]
    push_cast
    ring
  have hint_l : IntegrableOn (fun x ↦
      ((k_prev / (k + k_prev)) * (Φ_next x).re + (k / (k + k_prev)) * (Φ_curr x).re) *
        ((Φ_curr x).re - (Φ_next x).re)) Ω volume :=
    integrableOn_of_continuousOn_closure hmesh
      (((continuousOn_const.mul
          (Complex.continuous_re.comp_continuousOn Φ_next.continuousOn_closure)).add
        (continuousOn_const.mul
          (Complex.continuous_re.comp_continuousOn Φ_curr.continuousOn_closure))).mul
        ((Complex.continuous_re.comp_continuousOn Φ_curr.continuousOn_closure).sub
          (Complex.continuous_re.comp_continuousOn Φ_next.continuousOn_closure)))
  have hint_r : IntegrableOn (fun x ↦ ((Φ_curr x).re - (Φ_next x).re) * ‖U_curr x‖ ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hmesh
      (((Complex.continuous_re.comp_continuousOn Φ_curr.continuousOn_closure).sub
        (Complex.continuous_re.comp_continuousOn Φ_next.continuousOn_closure)).mul
        (U_curr.continuousOn_closure.norm.pow 2))
  rw [hlhs_pt, hrhs_pt, Complex.ofRealCLM.integral_comp_comm hint_l,
    Complex.ofRealCLM.integral_comp_comm hint_r] at hproj
  have hreal_eq := congrArg Complex.re hproj
  simp only [Complex.ofRealCLM_apply, Complex.ofReal_re] at hreal_eq
  rw [← hreal_eq]
  have hnorm_fn : ∀ u : ComplexDirichletFESpace hmesh ℓ, u.isRealValued →
      ∀ x : Euc[d], ‖u x‖ ^ 2 = (u x).re ^ 2 := fun u hu x ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [(ComplexDirichletFESpace.isRealValued_iff_im_eq_zero u).mp hu, sq]
  have hdiff_real : (Φ_next - Φ_curr).isRealValued := by
    rw [ComplexDirichletFESpace.isRealValued_iff_im_eq_zero, ComplexDirichletFESpace.im_sub,
      (ComplexDirichletFESpace.isRealValued_iff_im_eq_zero Φ_next).mp hΦ_next,
      (ComplexDirichletFESpace.isRealValued_iff_im_eq_zero Φ_curr).mp hΦ_curr, sub_zero]
  rw [discretePotentialEnergy1_apply, discretePotentialEnergy1_apply, discreteMass_eq_setIntegral]
  have h1 : (∫ x in Ω, ‖Φ_next x‖ ^ 2) = ∫ x in Ω, (Φ_next x).re ^ 2 :=
    setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ hnorm_fn Φ_next hΦ_next x
  have h2 : (∫ x in Ω, ‖Φ_curr x‖ ^ 2) = ∫ x in Ω, (Φ_curr x).re ^ 2 :=
    setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ hnorm_fn Φ_curr hΦ_curr x
  have h3 : (∫ x in Ω, ‖(Φ_next - Φ_curr) x‖ ^ 2) =
      ∫ x in Ω, ((Φ_next x).re - (Φ_curr x).re) ^ 2 :=
    setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ by
      rw [hnorm_fn (Φ_next - Φ_curr) hdiff_real x]
      simp
  rw [h1, h2, h3]
  have hint_n2 : IntegrableOn (fun x ↦ (Φ_next x).re ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hmesh
      ((Complex.continuous_re.comp_continuousOn Φ_next.continuousOn_closure).pow 2)
  have hint_c2 : IntegrableOn (fun x ↦ (Φ_curr x).re ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hmesh
      ((Complex.continuous_re.comp_continuousOn Φ_curr.continuousOn_closure).pow 2)
  have hint_diff2 : IntegrableOn (fun x ↦ ((Φ_next x).re - (Φ_curr x).re) ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hmesh
      (((Complex.continuous_re.comp_continuousOn Φ_next.continuousOn_closure).sub
        (Complex.continuous_re.comp_continuousOn Φ_curr.continuousOn_closure)).pow 2)
  rw [← integral_sub hint_n2 hint_c2, ← integral_const_mul, ← integral_const_mul]
  have hcomb_int :
      (∫ x in Ω, -(1 / 2 : ℝ) * ((Φ_next x).re ^ 2 - (Φ_curr x).re ^ 2)) +
        (∫ x in Ω, ((k - k_prev) / (2 * (k + k_prev))) * ((Φ_next x).re - (Φ_curr x).re) ^ 2) =
      ∫ x in Ω, (-(1 / 2 : ℝ) * ((Φ_next x).re ^ 2 - (Φ_curr x).re ^ 2) +
        ((k - k_prev) / (2 * (k + k_prev))) * ((Φ_next x).re - (Φ_curr x).re) ^ 2) :=
    (integral_add ((hint_n2.sub hint_c2).const_mul _) (hint_diff2.const_mul _)).symm
  rw [hcomb_int]
  refine setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ ?_
  field_simp [hk_sum]
  ring

private lemma re_inner_backwardDiff_proj_phi_mul_midpoint
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k_prev k p_mid q_mid r_mid : ℝ} (hk : k ≠ 0) (hk_sum : k + k_prev ≠ 0)
    {U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsFullyDiscreteRelaxationStep hmesh ℓ k_prev k p_mid q_mid r_mid
      U_curr U_next Φ_curr Φ_next)
    (hΦ_curr : Φ_curr.isRealValued) (hΦ_next : Φ_next.isRealValued) :
    (⟪discreteBackwardDiff k U_curr U_next,
      l2Projection hmesh ℓ
        (fun x ↦ Φ_next x * discreteMidpoint U_curr U_next x)⟫_ℂ).re =
      (1 / 4 : ℝ) *
        discreteBackwardDiff k
          (relaxationDiscretePotentialEnergy Φ_curr U_curr)
          (relaxationDiscretePotentialEnergy Φ_next U_next) +
      ((k - k_prev) / (4 * k * (k + k_prev))) *
        discreteMass (Φ_next - Φ_curr) := by
  set U_half := discreteMidpoint U_curr U_next
  set dU := discreteBackwardDiff k U_curr U_next
  have hv : MemLp (fun x ↦ Φ_next x * U_half x) 2 (volume.restrict Ω) :=
    memLp_two_of_continuousOn_closure hmesh
      (Φ_next.continuousOn_closure.mul U_half.continuousOn_closure)
  rw [ComplexDirichletFESpace.inner_def]
  have hcomm : (∫ x in Ω, starRingEnd ℂ (dU x) *
      l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x) x) =
      ∫ x in Ω, l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x) x *
        starRingEnd ℂ (dU x) :=
    setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ mul_comm _ _
  rw [hcomm, l2Projection_spec_complex hmesh ℓ hv dU]
  have hint_c : IntegrableOn (fun x ↦ Φ_next x * U_half x * starRingEnd ℂ (dU x)) Ω volume :=
    (((Φ_next.continuousOn_closure.mul U_half.continuousOn_closure).mul
      (Complex.continuous_conj.comp_continuousOn dU.continuousOn_closure)).integrableOn_compact
        hmesh.isCompact_closure).mono_set subset_closure
  have hre_int : (∫ x in Ω, Φ_next x * U_half x * starRingEnd ℂ (dU x)).re =
      ∫ x in Ω, (Φ_next x * U_half x * starRingEnd ℂ (dU x)).re := by
    change Complex.reCLM (∫ x in Ω, Φ_next x * U_half x * starRingEnd ℂ (dU x)) = _
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    rfl
  rw [hre_int]
  have hΦn_real : ∀ x : Euc[d], Φ_next x = ((Φ_next x).re : ℂ) := fun x ↦ by
    apply Complex.ext
    · rfl
    · simp [(ComplexDirichletFESpace.isRealValued_iff_im_eq_zero Φ_next).mp hΦ_next]
  have hpt : (fun x : Euc[d] ↦ (Φ_next x * U_half x * starRingEnd ℂ (dU x)).re) =
      fun x ↦ (1 / (2 * k)) *
        (((Φ_next x).re * ‖U_next x‖ ^ 2 - (Φ_curr x).re * ‖U_curr x‖ ^ 2) +
          ((Φ_curr x).re - (Φ_next x).re) * ‖U_curr x‖ ^ 2) := by
    ext x
    have hm : U_half x = ((1 / 2 : ℝ) : ℂ) * (U_next x + U_curr x) := by
      dsimp only [U_half]
      rw [discreteMidpoint_apply, ComplexDirichletFESpace.coe_smul_real,
        ComplexDirichletFESpace.coe_add, Pi.smul_apply, Pi.add_apply, Complex.real_smul]
    have hd : starRingEnd ℂ (dU x) = ((k⁻¹ : ℝ) : ℂ) *
        (starRingEnd ℂ (U_next x) - starRingEnd ℂ (U_curr x)) := by
      dsimp only [dU]
      rw [discreteBackwardDiff_apply, ComplexDirichletFESpace.coe_smul_real,
        ComplexDirichletFESpace.coe_sub, Pi.smul_apply, Pi.sub_apply, Complex.real_smul,
        map_mul, Complex.conj_ofReal, map_sub]
    rw [hm, hd, hΦn_real x]
    have hprod : ((Φ_next x).re : ℂ) * (((1 / 2 : ℝ) : ℂ) * (U_next x + U_curr x)) *
        (((k⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (U_next x) - starRingEnd ℂ (U_curr x))) =
        (((1 / (2 * k)) * (Φ_next x).re : ℝ) : ℂ) *
          (((‖U_next x‖ ^ 2 - ‖U_curr x‖ ^ 2 : ℝ) : ℂ) +
            (U_curr x * starRingEnd ℂ (U_next x) - U_next x * starRingEnd ℂ (U_curr x))) := by
      have h1 : U_next x * starRingEnd ℂ (U_next x) = ((‖U_next x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have h2 : U_curr x * starRingEnd ℂ (U_curr x) = ((‖U_curr x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have hcoeff : (((1 / (2 * k)) * (Φ_next x).re : ℝ) : ℂ) =
          ((Φ_next x).re : ℂ) * ((1 / 2 : ℝ) : ℂ) * ((k⁻¹ : ℝ) : ℂ) := by
        push_cast
        ring
      calc ((Φ_next x).re : ℂ) * (((1 / 2 : ℝ) : ℂ) * (U_next x + U_curr x)) *
            (((k⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (U_next x) - starRingEnd ℂ (U_curr x)))
          = ((Φ_next x).re : ℂ) * ((1 / 2 : ℝ) : ℂ) * ((k⁻¹ : ℝ) : ℂ) *
              (U_next x * starRingEnd ℂ (U_next x) - U_curr x * starRingEnd ℂ (U_curr x) +
                (U_curr x * starRingEnd ℂ (U_next x) - U_next x * starRingEnd ℂ (U_curr x))) := by
            ring
        _ = (((1 / (2 * k)) * (Φ_next x).re : ℝ) : ℂ) *
              (((‖U_next x‖ ^ 2 - ‖U_curr x‖ ^ 2 : ℝ) : ℂ) +
                (U_curr x * starRingEnd ℂ (U_next x) - U_next x * starRingEnd ℂ (U_curr x))) := by
            rw [← hcoeff, h1, h2, Complex.ofReal_sub]
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.ofReal_re, Complex.sub_re]
    have hconj_re : (U_curr x * starRingEnd ℂ (U_next x)).re =
        (U_next x * starRingEnd ℂ (U_curr x)).re := by
      have hs := congrArg Complex.re
        (map_mul (starRingEnd ℂ) (U_next x) (starRingEnd ℂ (U_curr x)))
      simp only [Complex.conj_re, starRingEnd_self_apply] at hs
      rw [hs, mul_comm]
    rw [hconj_re, sub_self, add_zero]
    simp only [Complex.ofReal_re]
    ring
  rw [hpt, integral_const_mul]
  have hint1 : IntegrableOn
      (fun x ↦ (Φ_next x).re * ‖U_next x‖ ^ 2 - (Φ_curr x).re * ‖U_curr x‖ ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hmesh
      (((Complex.continuous_re.comp_continuousOn Φ_next.continuousOn_closure).mul
          (U_next.continuousOn_closure.norm.pow 2)).sub
        ((Complex.continuous_re.comp_continuousOn Φ_curr.continuousOn_closure).mul
          (U_curr.continuousOn_closure.norm.pow 2)))
  have hint2 : IntegrableOn (fun x ↦ ((Φ_curr x).re - (Φ_next x).re) * ‖U_curr x‖ ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hmesh
      (((Complex.continuous_re.comp_continuousOn Φ_curr.continuousOn_closure).sub
          (Complex.continuous_re.comp_continuousOn Φ_next.continuousOn_closure)).mul
        (U_curr.continuousOn_closure.norm.pow 2))
  have hint_n : IntegrableOn (fun x ↦ (Φ_next x).re * ‖U_next x‖ ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hmesh
      ((Complex.continuous_re.comp_continuousOn Φ_next.continuousOn_closure).mul
        (U_next.continuousOn_closure.norm.pow 2))
  have hint_c_norm : IntegrableOn (fun x ↦ (Φ_curr x).re * ‖U_curr x‖ ^ 2) Ω volume :=
    integrableOn_of_continuousOn_closure hmesh
      ((Complex.continuous_re.comp_continuousOn Φ_curr.continuousOn_closure).mul
        (U_curr.continuousOn_closure.norm.pow 2))
  rw [integral_add hint1 hint2, integral_sub hint_n hint_c_norm,
    integral_phi_diff_mul_norm_sq hk_sum hstep hΦ_curr hΦ_next,
    discreteBackwardDiff_real, relaxationDiscretePotentialEnergy_apply,
    relaxationDiscretePotentialEnergy_apply, discretePotentialEnergy2_apply,
    discretePotentialEnergy2_apply]
  field_simp [hk, hk_sum]
  ring

private lemma im_inner_backwardDiff_midpoint
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k_prev k p_mid q_mid r_mid : ℝ}
    {U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsFullyDiscreteRelaxationStep hmesh ℓ k_prev k p_mid q_mid r_mid
      U_curr U_next Φ_curr Φ_next)
    (hΦ_next : Φ_next.isRealValued) :
    (⟪discreteBackwardDiff k U_curr U_next, discreteMidpoint U_curr U_next⟫_ℂ).im =
      p_mid * discreteKineticEnergy (discreteMidpoint U_curr U_next) -
        q_mid * ∫ x in Ω, (Φ_next x).re * ‖discreteMidpoint U_curr U_next x‖ ^ 2 := by
  set U_half := discreteMidpoint U_curr U_next
  set dU := discreteBackwardDiff k U_curr U_next
  have hdU_eq : dU =
      -(Complex.I • ((p_mid : ℂ) • negDiscreteLaplacian_of_fe hmesh ℓ U_half)) +
        Complex.I • ((q_mid : ℂ) • l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x)) -
        ((r_mid : ℂ) • U_half) := by
    have h0 := hstep.2
    calc dU = (dU + Complex.I • ((p_mid : ℂ) • negDiscreteLaplacian_of_fe hmesh ℓ U_half) -
          Complex.I • ((q_mid : ℂ) • l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x)) +
          ((r_mid : ℂ) • U_half)) -
          Complex.I • ((p_mid : ℂ) • negDiscreteLaplacian_of_fe hmesh ℓ U_half) +
          Complex.I • ((q_mid : ℂ) • l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x)) -
          ((r_mid : ℂ) • U_half) := by abel
      _ = 0 - Complex.I • ((p_mid : ℂ) • negDiscreteLaplacian_of_fe hmesh ℓ U_half) +
          Complex.I • ((q_mid : ℂ) • l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x)) -
          ((r_mid : ℂ) • U_half) := by rw [h0]
      _ = -(Complex.I • ((p_mid : ℂ) • negDiscreteLaplacian_of_fe hmesh ℓ U_half)) +
          Complex.I • ((q_mid : ℂ) • l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x)) -
          ((r_mid : ℂ) • U_half) := by abel
  rw [← inner_conj_symm, Complex.conj_im, hdU_eq,
    inner_sub_right, inner_add_right, inner_neg_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
  have hlap : ⟪U_half, negDiscreteLaplacian_of_fe hmesh ℓ U_half⟫_ℂ = (U_half.gradNormSq : ℂ) := by
    rw [ComplexDirichletFESpace.inner_def]
    have hcomm : (∫ x in Ω, starRingEnd ℂ (U_half x) *
        negDiscreteLaplacian_of_fe hmesh ℓ U_half x) =
        ∫ x in Ω, negDiscreteLaplacian_of_fe hmesh ℓ U_half x * starRingEnd ℂ (U_half x) :=
      setIntegral_congr_fun hmesh.isOpen.measurableSet fun x _ ↦ mul_comm _ _
    rw [hcomm, negDiscreteLaplacian_of_fe_self]
  have hproj := inner_midpoint_proj_phi_mul_midpoint Φ_next U_half hΦ_next
  have hself : ⟪U_half, U_half⟫_ℂ = ((‖U_half‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪U_half, U_half⟫_ℂ = algebraMap ℝ ℂ (‖U_half‖ ^ 2)
    exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) U_half
  rw [hlap, hproj, hself, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  simp only [Complex.sub_im, Complex.add_im, Complex.neg_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, one_mul, zero_add, discreteKineticEnergy_apply]
  ring

/-- Variable-timestep local discrete energy balance law: for any step of `\eqref{FDrelax}` with
`k ≠ 0`, `k_prev ≠ 0`, `k + k_prev ≠ 0`, and real-valued `Φ_curr`,
`\frac{1}{2} p_{n+1/2} \bar{\partial}(\mathcal{E}_{\kappa,h}^n) -
\frac{1}{4} q_{n+1/2} \bar{\partial}(\mathcal{E}_{p,h}^n) -
\frac{q_{n+1/2}(k_n - k_{n-1})}{4 k_n (k_n + k_{n-1})} \|\Phi_h^{n+1/2} - \Phi_h^{n-1/2}\|^2 =
-r_{n+1/2}(p_{n+1/2}\|\nabla_h U_h^{n+1/2}\|^2 -
q_{n+1/2}\int_\Omega \Phi_h^{n+1/2}|U_h^{n+1/2}|^2 dx)`. -/
theorem fdRelaxation_local_energy_balance_varStep
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k_prev k p_mid q_mid r_mid : ℝ}
    (hk : k ≠ 0) (hk_prev : k_prev ≠ 0) (hk_sum : k + k_prev ≠ 0)
    {U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsFullyDiscreteRelaxationStep hmesh ℓ k_prev k p_mid q_mid r_mid
      U_curr U_next Φ_curr Φ_next)
    (hΦ_curr : Φ_curr.isRealValued) :
    (1 / 2 : ℝ) * p_mid *
        discreteBackwardDiff k (discreteKineticEnergy U_curr) (discreteKineticEnergy U_next) -
      (1 / 4 : ℝ) * q_mid *
        discreteBackwardDiff k
          (relaxationDiscretePotentialEnergy Φ_curr U_curr)
          (relaxationDiscretePotentialEnergy Φ_next U_next) -
      (q_mid * (k - k_prev) / (4 * k * (k + k_prev))) *
        discreteMass (Φ_next - Φ_curr) =
    -r_mid *
      (p_mid * discreteKineticEnergy (discreteMidpoint U_curr U_next) -
        q_mid * ∫ x in Ω, (Φ_next x).re * ‖discreteMidpoint U_curr U_next x‖ ^ 2) := by
  have hΦ_next : Φ_next.isRealValued :=
    phi_next_isRealValued_of_step hk_prev hk_sum hstep hΦ_curr
  have hinner0 : ⟪discreteBackwardDiff k U_curr U_next,
      discreteBackwardDiff k U_curr U_next +
      Complex.I • ((p_mid : ℂ) •
        negDiscreteLaplacian_of_fe hmesh ℓ (discreteMidpoint U_curr U_next)) -
      Complex.I • ((q_mid : ℂ) •
        l2Projection hmesh ℓ
          (fun x ↦ Φ_next x * discreteMidpoint U_curr U_next x)) +
      ((r_mid : ℂ) • discreteMidpoint U_curr U_next)⟫_ℂ = 0 := by
    rw [hstep.2, inner_zero_right]
  rw [inner_add_right, inner_sub_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    at hinner0
  have hd_self :
      ⟪discreteBackwardDiff k U_curr U_next, discreteBackwardDiff k U_curr U_next⟫_ℂ =
        ((‖discreteBackwardDiff k U_curr U_next‖ ^ 2 : ℝ) : ℂ) := by
    change ⟪discreteBackwardDiff k U_curr U_next, discreteBackwardDiff k U_curr U_next⟫_ℂ =
      algebraMap ℝ ℂ (‖discreteBackwardDiff k U_curr U_next‖ ^ 2)
    exact_mod_cast inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (discreteBackwardDiff k U_curr U_next)
  rw [hd_self] at hinner0
  have him := congrArg Complex.im hinner0
  simp only [Complex.zero_im, Complex.add_im, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.mul_re, zero_mul, one_mul, add_zero, zero_add, sub_zero] at him
  rw [re_inner_backwardDiff_negLaplacian_midpoint,
    re_inner_backwardDiff_proj_phi_mul_midpoint hk hk_sum hstep hΦ_curr hΦ_next,
    im_inner_backwardDiff_midpoint hstep hΦ_next] at him
  rw [discreteKineticEnergy_apply, discreteKineticEnergy_apply, discreteBackwardDiff_real]
  have halg : p_mid * (1 / (2 * k) * (U_next.gradNormSq - U_curr.gradNormSq)) =
      (1 / 2 : ℝ) * p_mid * ((U_next.gradNormSq - U_curr.gradNormSq) / k) := by
    ring
  rw [halg] at him
  ring_nf at him ⊢
  linear_combination him

/-- **Lemma 3.2** (Local Discrete Energy Balance, `\eqref{debl}`): for equal consecutive steps
`k_prev = k ≠ 0` and real-valued `Φ_curr`,
`\frac{1}{2} p_{n+1/2} \bar{\partial}(\mathcal{E}_{\kappa,h}^n) -
\frac{1}{4} q_{n+1/2} \bar{\partial}(\mathcal{E}_{p,h}^n) =
-r_{n+1/2}(p_{n+1/2}\|\nabla_h U_h^{n+1/2}\|^2 -
q_{n+1/2}\int_\Omega \Phi_h^{n+1/2}|U_h^{n+1/2}|^2 dx)`. -/
theorem fdRelaxation_local_energy_balance
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k p_mid q_mid r_mid : ℝ} (hk : k ≠ 0)
    {U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ}
    (hstep : IsFullyDiscreteRelaxationStep hmesh ℓ k k p_mid q_mid r_mid
      U_curr U_next Φ_curr Φ_next)
    (hΦ_curr : Φ_curr.isRealValued) :
    (1 / 2 : ℝ) * p_mid *
        discreteBackwardDiff k (discreteKineticEnergy U_curr) (discreteKineticEnergy U_next) -
      (1 / 4 : ℝ) * q_mid *
        discreteBackwardDiff k
          (relaxationDiscretePotentialEnergy Φ_curr U_curr)
          (relaxationDiscretePotentialEnergy Φ_next U_next) =
    -r_mid *
      (p_mid * discreteKineticEnergy (discreteMidpoint U_curr U_next) -
        q_mid * ∫ x in Ω, (Φ_next x).re * ‖discreteMidpoint U_curr U_next x‖ ^ 2) := by
  have hk_sum : k + k ≠ 0 := by
    intro h
    apply hk
    linarith
  have hvar := fdRelaxation_local_energy_balance_varStep hk hk hk_sum hstep hΦ_curr
  rw [sub_self, mul_zero, zero_div, zero_mul, sub_zero] at hvar
  exact hvar

/-- Global discrete energy conservation for a uniform-timestep relaxation solution in the
conservative constant-coefficient limit (`p ≡ p₀`, `q ≡ q₀`, `r ≡ 0`). -/
theorem fdRelaxation_energy_conserved
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {G : TimeGrid} {p q r : ℝ → ℝ} {N : ℕ} {k p₀ q₀ : ℝ}
    {U Φ : ℕ → ComplexDirichletFESpace hmesh ℓ}
    (hG : ∀ n, G.step n = k)
    (hsol : IsFullyDiscreteRelaxationSol hmesh ℓ G p q r N U Φ)
    (hΦ0 : (Φ 0).isRealValued)
    {n : ℕ} (hn : n ≤ N)
    (hp : ∀ m < n, p (G.midpoint m) = p₀)
    (hq : ∀ m < n, q (G.midpoint m) = q₀)
    (hr : ∀ m < n, r (G.midpoint m) = 0) :
    relaxationDiscreteTotalEnergy p₀ q₀ (Φ n) (U n) =
      relaxationDiscreteTotalEnergy p₀ q₀ (Φ 0) (U 0) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_le hn
    have hprev : G.prevStep m = k := by
      cases m with
      | zero => exact hG 0
      | succ j => exact hG j
    have hstep_m : IsFullyDiscreteRelaxationStep hmesh ℓ k k p₀ q₀ 0
        (U m) (U (m + 1)) (Φ m) (Φ (m + 1)) := by
      have hs := hsol m hm
      rwa [hprev, hG m, hp m (Nat.lt_succ_self m), hq m (Nat.lt_succ_self m),
        hr m (Nat.lt_succ_self m)] at hs
    have hk : k ≠ 0 := hG m ▸ G.step_ne_zero m
    have hΦm : (Φ m).isRealValued :=
      phi_isRealValued_of_fdRelaxation hsol hΦ0 m (Nat.le_of_lt hm)
    have hbal := fdRelaxation_local_energy_balance hk hstep_m hΦm
    rw [neg_zero, zero_mul, discreteBackwardDiff_real, discreteBackwardDiff_real] at hbal
    have hstep_eq : relaxationDiscreteTotalEnergy p₀ q₀ (Φ (m + 1)) (U (m + 1)) =
        relaxationDiscreteTotalEnergy p₀ q₀ (Φ m) (U m) := by
      rw [relaxationDiscreteTotalEnergy_apply, relaxationDiscreteTotalEnergy_apply]
      have hmul := congrArg (fun x : ℝ ↦ k * x) hbal
      simp only [mul_zero] at hmul
      have h1 : k * ((1 / 2 : ℝ) * p₀ *
          ((discreteKineticEnergy (U (m + 1)) - discreteKineticEnergy (U m)) / k)) =
          (1 / 2 : ℝ) * p₀ * (discreteKineticEnergy (U (m + 1)) - discreteKineticEnergy (U m)) := by
        field_simp [hk]
      have h2 : k * ((1 / 4 : ℝ) * q₀ *
          ((relaxationDiscretePotentialEnergy (Φ (m + 1)) (U (m + 1)) -
            relaxationDiscretePotentialEnergy (Φ m) (U m)) / k)) =
          (1 / 4 : ℝ) * q₀ *
            (relaxationDiscretePotentialEnergy (Φ (m + 1)) (U (m + 1)) -
              relaxationDiscretePotentialEnergy (Φ m) (U m)) := by
        field_simp [hk]
      rw [mul_sub, h1, h2] at hmul
      linarith
    rw [hstep_eq]
    exact ih (Nat.le_of_lt hm)
      (fun j hj ↦ hp j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hq j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hr j (Nat.lt_succ_of_lt hj))

end DiscreteEnergyBalance

/-! ### 5. Section 5.1 Stage Reformulation, Improved Initialization, and Non-Vacuity -/

section StageReformulationAndInit

variable {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}

/-- Runge–Kutta stage reformulation (`\eqref{FDrelax2}`, with consistent RHS `U_curr`) of the
constant-timestep fully-discrete relaxation scheme. -/
@[expose]
def IsRelaxationRKStageStep
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (k p_mid q_mid r_mid : ℝ)
    (U_curr U_half U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ) : Prop :=
  Φ_next = (2 : ℂ) • l2Projection hmesh ℓ (fun x ↦ ((‖U_curr x‖ ^ 2 : ℝ) : ℂ)) - Φ_curr ∧
  ((1 + (k / 2) * r_mid : ℝ) : ℂ) • U_half +
    Complex.I • (((k / 2) * p_mid : ℝ) • negDiscreteLaplacian_of_fe hmesh ℓ U_half) -
    Complex.I • (((k / 2) * q_mid : ℝ) •
      l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x)) = U_curr ∧
  U_next = (2 : ℂ) • U_half - U_curr

theorem isRelaxationRKStageStep_def
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ) :
    IsRelaxationRKStageStep hmesh ℓ =
      fun (k p_mid q_mid r_mid : ℝ)
        (U_curr U_half U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ) ↦
        Φ_next = (2 : ℂ) • l2Projection hmesh ℓ (fun x ↦ ((‖U_curr x‖ ^ 2 : ℝ) : ℂ)) - Φ_curr ∧
        ((1 + (k / 2) * r_mid : ℝ) : ℂ) • U_half +
          Complex.I • (((k / 2) * p_mid : ℝ) • negDiscreteLaplacian_of_fe hmesh ℓ U_half) -
          Complex.I • (((k / 2) * q_mid : ℝ) •
            l2Projection hmesh ℓ (fun x ↦ Φ_next x * U_half x)) = U_curr ∧
        U_next = (2 : ℂ) • U_half - U_curr := rfl

/-- Equivalence between the constant-timestep fully-discrete relaxation step (`\eqref{FDrelax1}`)
and the Runge–Kutta stage step (`\eqref{FDrelax2}`) for `k ≠ 0`. -/
theorem fdRelaxation_constStep_iff_rkStage
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k p_mid q_mid r_mid : ℝ} (hk : k ≠ 0)
    {U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh ℓ} :
    IsFullyDiscreteRelaxationStep hmesh ℓ k k p_mid q_mid r_mid
      U_curr U_next Φ_curr Φ_next ↔
    ∃ U_half : ComplexDirichletFESpace hmesh ℓ,
      IsRelaxationRKStageStep hmesh ℓ k p_mid q_mid r_mid
        U_curr U_half U_next Φ_curr Φ_next := by
  rw [fdRelaxation_constStep_iff hk]
  constructor
  · rintro ⟨hΦ, hU⟩
    set U_half := discreteMidpoint U_curr U_next
    refine ⟨U_half, hΦ, ?_, ?_⟩
    · have hU_pt := fun x : Euc[d] ↦ congrArg (fun u : ComplexDirichletFESpace hmesh ℓ ↦ u x) hU
      apply DFunLike.coe_injective
      ext x
      have hx := hU_pt x
      have hUx : U_half x = ((1 / 2 : ℝ) : ℂ) * (U_next x + U_curr x) := by
        simp only [U_half, discreteMidpoint_apply, ComplexDirichletFESpace.coe_smul_real,
          ComplexDirichletFESpace.coe_add, Pi.smul_apply, Pi.add_apply, Complex.real_smul]
      simp only [discreteBackwardDiff_apply,
        ComplexDirichletFESpace.coe_add, ComplexDirichletFESpace.coe_sub,
        ComplexDirichletFESpace.coe_smul, ComplexDirichletFESpace.coe_smul_real,
        ComplexDirichletFESpace.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, Complex.real_smul] at hx ⊢
      rw [hUx] at hx ⊢
      push_cast at hx ⊢
      have hmul : ((k : ℂ) / 2) *
          ((k : ℂ)⁻¹ * (U_next x - U_curr x) +
            Complex.I * ((p_mid : ℂ) * negDiscreteLaplacian_of_fe hmesh ℓ U_half x) -
            Complex.I * ((q_mid : ℂ) *
              l2Projection hmesh ℓ (fun y ↦ Φ_next y * U_half y) x) +
            (r_mid : ℂ) * ((1 / 2) * (U_next x + U_curr x))) = 0 := by
        rw [hx, mul_zero]
      have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
      field_simp [hk_c] at hmul ⊢
      linear_combination hmul
    · apply DFunLike.coe_injective
      ext x
      simp only [U_half, discreteMidpoint_apply, ComplexDirichletFESpace.coe_sub,
        ComplexDirichletFESpace.coe_smul, ComplexDirichletFESpace.coe_smul_real,
        ComplexDirichletFESpace.coe_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, Complex.real_smul]
      push_cast
      ring
  · rintro ⟨U_half, hΦ, hstage, hnext⟩
    refine ⟨hΦ, ?_⟩
    have hmid : discreteMidpoint U_curr U_next = U_half := by
      apply DFunLike.coe_injective
      ext x
      have hnx := congrArg (fun u : ComplexDirichletFESpace hmesh ℓ ↦ u x) hnext
      simp only [discreteMidpoint_apply, ComplexDirichletFESpace.coe_smul_real,
        ComplexDirichletFESpace.coe_add, ComplexDirichletFESpace.coe_sub,
        ComplexDirichletFESpace.coe_smul, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
        smul_eq_mul, Complex.real_smul] at hnx ⊢
      rw [hnx]
      push_cast
      ring
    rw [hmid]
    have hst_pt := fun x : Euc[d] ↦ congrArg (fun u : ComplexDirichletFESpace hmesh ℓ ↦ u x) hstage
    have hnx_pt := fun x : Euc[d] ↦ congrArg (fun u : ComplexDirichletFESpace hmesh ℓ ↦ u x) hnext
    apply DFunLike.coe_injective
    ext x
    have hsx := hst_pt x
    have hnx := hnx_pt x
    simp only [discreteBackwardDiff_apply, ComplexDirichletFESpace.coe_add,
      ComplexDirichletFESpace.coe_sub, ComplexDirichletFESpace.coe_smul,
      ComplexDirichletFESpace.coe_smul_real, ComplexDirichletFESpace.coe_zero,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Complex.real_smul] at hsx hnx ⊢
    rw [hnx]
    push_cast at hsx ⊢
    have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hmul : (2 / (k : ℂ)) *
        ((1 + (k : ℂ) / 2 * (r_mid : ℂ)) * U_half x +
          Complex.I * ((k : ℂ) / 2 * (p_mid : ℂ) * negDiscreteLaplacian_of_fe hmesh ℓ U_half x) -
          Complex.I * ((k : ℂ) / 2 * (q_mid : ℂ) *
            l2Projection hmesh ℓ (fun y ↦ Φ_next y * U_half y) x) - U_curr x) = 0 := by
      rw [sub_eq_zero.mpr hsx, mul_zero]
    field_simp [hk_c] at hmul ⊢
    linear_combination hmul

/-- Improved initialization procedure (`main.tex`, Section 5.1) for the constant-timestep
relaxation scheme:
1. `U 0 = 𝒫_h u₀`;
2. perform a half-step `k / 2` with naive initialization `Φ_{-1/4} = 𝒫_h(|u₀|^2)` to obtain
   `U_half`;
3. set `Φ 1 = 𝒫_h(|U_half|^2)` (representing `\Phi_h^{1/2}`);
4. advance from `U 0` to `U 1` using `Φ 1`. -/
@[expose]
def ImprovedRelaxationInit
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (ℓ : ℕ)
    (k p_quarter q_quarter r_quarter p_half q_half r_half : ℝ)
    (u₀ : Euc[d] → ℂ)
    (U Φ : ℕ → ComplexDirichletFESpace hmesh ℓ) : Prop :=
  U 0 = l2Projection hmesh ℓ u₀ ∧
  ∃ (Φ_quarter U_quarter U_half U_stage : ComplexDirichletFESpace hmesh ℓ),
    IsRelaxationRKStageStep hmesh ℓ (k / 2) p_quarter q_quarter r_quarter
      (U 0) U_quarter U_half
      (l2Projection hmesh ℓ (fun x ↦ ((‖u₀ x‖ ^ 2 : ℝ) : ℂ))) Φ_quarter ∧
    Φ 1 = l2Projection hmesh ℓ (fun x ↦ ((‖U_half x‖ ^ 2 : ℝ) : ℂ)) ∧
    ((1 + (k / 2) * r_half : ℝ) : ℂ) • U_stage +
      Complex.I • (((k / 2) * p_half : ℝ) • negDiscreteLaplacian_of_fe hmesh ℓ U_stage) -
      Complex.I • (((k / 2) * q_half : ℝ) •
        l2Projection hmesh ℓ (fun x ↦ Φ 1 x * U_stage x)) = U 0 ∧
    U 1 = (2 : ℂ) • U_stage - U 0

/-- Under `ImprovedRelaxationInit`, `Φ 1` (`\Phi_h^{1/2}`) is automatically real-valued. -/
theorem improvedRelaxationInit_phi_one_isRealValued
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k p_quarter q_quarter r_quarter p_half q_half r_half : ℝ}
    {u₀ : Euc[d] → ℂ} {U Φ : ℕ → ComplexDirichletFESpace hmesh ℓ}
    (hinit : ImprovedRelaxationInit hmesh ℓ k p_quarter q_quarter r_quarter
      p_half q_half r_half u₀ U Φ) :
    (Φ 1).isRealValued := by
  obtain ⟨_, _, _, U_half, _, _, hΦ1, _, _⟩ := hinit
  rw [hΦ1]
  exact l2Projection_isRealValued hmesh ℓ (.of_forall fun _ ↦ Complex.ofReal_im _)

/-- Under `ImprovedRelaxationInit` followed by constant-timestep relaxation steps for
`1 ≤ n < N`, `Φ n` is real-valued for all `1 ≤ n ≤ N`, so Lemmas 3.1 and 3.2 apply at every
step `n ≥ 1`. -/
theorem improvedRelaxationInit_phi_isRealValued
    {hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q} {ℓ : ℕ}
    {k p_quarter q_quarter r_quarter p_half q_half r_half : ℝ} (hk : k ≠ 0)
    {u₀ : Euc[d] → ℂ} {p q r : ℝ → ℝ} {N : ℕ}
    {U Φ : ℕ → ComplexDirichletFESpace hmesh ℓ}
    (hinit : ImprovedRelaxationInit hmesh ℓ k p_quarter q_quarter r_quarter
      p_half q_half r_half u₀ U Φ)
    (hsteps : ∀ n, 1 ≤ n → n < N →
      IsFullyDiscreteRelaxationStep hmesh ℓ k k (p n) (q n) (r n)
        (U n) (U (n + 1)) (Φ n) (Φ (n + 1))) :
    ∀ n, 1 ≤ n → n ≤ N → (Φ n).isRealValued := by
  have hk2 : k + k ≠ 0 := by
    intro h
    apply hk
    linarith
  intro n hn1 hnN
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact improvedRelaxationInit_phi_one_isRealValued hinit
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hmN : m < N := Nat.lt_of_succ_le hnN
      exact phi_next_isRealValued_of_step hk hk2 (hsteps m hm1 hmN) (ih hm1 (Nat.le_of_lt hmN))

/-- **Non-vacuity witness**: constructs a nontrivial damped step of the fully-discrete relaxation
scheme on `ComplexDirichletFESpace hmesh 2` in `1D` (`U_curr ≠ 0`, `U_next ≠ 0`, `k = 1`, `r = 1`),
jointly satisfying all hypotheses of Lemmas 3.1 and 3.2 together with nontrivial mass decay. -/
theorem exists_nontrivial_fdRelaxation_step :
    ∃ (Ω : Set Euc[1]) (mesh : Finset MeshSimplex[1]) (σ Q : ℝ)
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
      (U_curr U_next Φ_curr Φ_next : ComplexDirichletFESpace hmesh 2),
      U_curr ≠ 0 ∧ U_next ≠ 0 ∧
      Φ_curr.isRealValued ∧ Φ_next.isRealValued ∧
      IsFullyDiscreteRelaxationStep hmesh 2 1 1 0 0 1 U_curr U_next Φ_curr Φ_next ∧
      discreteMass U_next < discreteMass U_curr := by
  obtain ⟨Ω, mesh, σ, Q, hmesh, _, hcomplex⟩ := exists_nonempty_realDirichletFESpace_1d
  obtain ⟨a, b, hne⟩ := hcomplex
  obtain ⟨U_curr, hU_curr⟩ : ∃ u : ComplexDirichletFESpace hmesh 2, u ≠ 0 := by
    by_cases ha : a = 0
    · exact ⟨b, fun hb ↦ hne (ha.trans hb.symm)⟩
    · exact ⟨a, ha⟩
  let U_next : ComplexDirichletFESpace hmesh 2 := ((1 / 3 : ℝ) : ℂ) • U_curr
  let Φ_curr : ComplexDirichletFESpace hmesh 2 :=
    l2Projection hmesh 2 (fun x ↦ ((‖U_curr x‖ ^ 2 : ℝ) : ℂ))
  have hU_next : U_next ≠ 0 := by
    intro h0
    have hcoeff : ((1 / 3 : ℝ) : ℂ) ≠ 0 := by norm_num
    exact hU_curr ((smul_eq_zero.mp h0).resolve_left hcoeff)
  have hΦ : Φ_curr.isRealValued :=
    l2Projection_isRealValued hmesh 2 (.of_forall fun _ ↦ Complex.ofReal_im _)
  have hstep : IsFullyDiscreteRelaxationStep hmesh 2 1 1 0 0 1 U_curr U_next Φ_curr Φ_curr := by
    refine ⟨?_, ?_⟩
    · apply DFunLike.coe_injective
      ext x
      dsimp only [Φ_curr]
      simp only [ComplexDirichletFESpace.coe_add, ComplexDirichletFESpace.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · apply DFunLike.coe_injective
      ext x
      simp only [U_next, discreteBackwardDiff_apply, discreteMidpoint_apply,
        ComplexDirichletFESpace.coe_add, ComplexDirichletFESpace.coe_sub,
        ComplexDirichletFESpace.coe_smul, ComplexDirichletFESpace.coe_smul_real,
        ComplexDirichletFESpace.coe_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, Complex.real_smul]
      push_cast
      ring
  have hmass_pos : 0 < discreteMass U_curr := by
    rw [discreteMass_apply]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hU_curr)
  have hmass_decay : discreteMass U_next < discreteMass U_curr := by
    rw [discreteMass_apply] at hmass_pos
    rw [discreteMass_apply, discreteMass_apply]
    have hnorm : ‖U_next‖ = (1 / 3 : ℝ) * ‖U_curr‖ := by
      simp only [U_next, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    rw [hnorm]
    nlinarith
  exact ⟨Ω, mesh, σ, Q, hmesh, U_curr, U_next, Φ_curr, Φ_curr,
    hU_curr, hU_next, hΦ, hΦ, hstep, hmass_decay⟩

end StageReformulationAndInit

end Papers.arxiv_2401_16835

end
