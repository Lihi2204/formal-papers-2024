module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sushil Chhetri, Krishna Kiran Vamsi Dasu, K
   N Kavya, Sharath B N, Uma Shankar S, Somashekar N, Vineet Kumar Chadda, "Optimal Intervention
   Strategies and Cost-effectiveness Analysis study of Tuberculosis with reference to TPT,
   Malnutrition and Diabetes Management", arXiv:2405.16500, https://arxiv.org/abs/2405.16500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16500.OptimalControl
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

import PaperLib.Optimization.Control.CaratheodoryPontryagin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pontryagin Maximum Principle Characterization and Aggregate Intervention Strategies

Formalization of Sections 3.2 and 3.3 (and the cost-functional specializations of Section 5) of
Chhetri et al. (`arXiv:2405.16500`):

1. **Pontryagin Hamiltonian and adjoint system**: `tbHamiltonian`, `tbAdjointRHS`, and
   `IsTBAdjointSolution` define the normal Pontryagin Hamiltonian `H = L + ⟨λ, f⟩`, the five
   costate differential equations `dλ_i/dt = -∂H/∂x_i` (`i = 0, …, 4`), and the terminal
   transversality conditions `λ_i(T) = 0`, together with exact coordinate partial derivatives and
   the bilinear state-variation identity.
2. **Stationarity and clamped optimal control characterization**: `tbControlTargetComp`,
   `tbOptimalControl`, `hasDerivAt_tbHamiltonian_control`, `tbHamiltonian_tbOptimalControl_le`,
   and `tbHamiltonian_le_iff_eq_tbOptimalControl` establish `∂H/∂u_k = 0` on the interior and
   prove that the nine clamped feedback expressions `min (max (λ_j x_j / (2 A_r)) 0) u_{k,max}`
   belong to `admissibleControlSet B` and uniquely minimize `u ↦ tbHamiltonian p w x lam u` over
   `admissibleControlSet B`.
3. **Pontryagin Maximum Principle necessity and full optimality system**:
   `pontryagin_tbOptimalControl_necessity` derives a unique backward Carathéodory adjoint
   trajectory `lam` with `lam T = 0`, a.e. Hamiltonian minimization, and a.e. feedback equality
   `u_star t = tbOptimalControl w B (x_star t) (lam t)` from any optimal `IsAdmissibleTBProcess`;
   `exists_tbOptimalControl_with_adjoint` combines Theorem 4 (`exists_tbOptimalControl`) with PMP
   necessity to obtain a classical solution `(x_star, u_star, lam)` with `u_star` continuous on
   `[0, T]`, `IsTBAdjointSolution p T x_star u_star lam`, and pointwise clamped optimal control on
   all of `[0, T]`.
4. **Aggregate single and multiple intervention strategies & cost specializations**:
   `tbAggregateTPT`, `tbAggregateMN`, `tbAggregateD`, and specializations of `tbCostFunctional`
   to zero intervention and TPT-only intervention.

## Main declarations

- `tbHamiltonian`, `tbHamiltonian_eq_expanded`, `tbHamiltonian_eq_zero_add_sum`
- `tbAdjointRHS`, `IsTBAdjointSolution`, `hasDerivAt_tbHamiltonian_coord0`–`coord4`,
  `tbHamiltonian_sub_state`
- `tbControlTargetComp`, `tbOptimalControl`, `tbOptimalControl_0`–`tbOptimalControl_8`,
  `tbOptimalControl_mem_admissibleControlSet`, `hasDerivAt_tbHamiltonian_control`,
  `tbHamiltonian_tbOptimalControl_le`, `tbHamiltonian_le_iff_eq_tbOptimalControl`
- `pontryagin_tbOptimalControl_necessity`, `exists_tbOptimalControl_with_adjoint`
- `tbAggregateTPT`, `tbAggregateMN`, `tbAggregateD`, `tbCostFunctional_zero_control`,
  `tbCostFunctional_tpt_only`

## Source correspondence

- Section 3.2 (`H`, `λ_c`, `(3.13)`–`(3.22)`, `∂H/∂u_i = 0`, `μ_{1T}^*`–`μ_{3D}^*`):
  `tbHamiltonian`, `tbAdjointRHS`, `IsTBAdjointSolution`, `hasDerivAt_tbHamiltonian_coord0`–
  `coord4`, `hasDerivAt_tbHamiltonian_control`, `tbOptimalControl`,
  `tbHamiltonian_le_iff_eq_tbOptimalControl`, `pontryagin_tbOptimalControl_necessity`,
  `exists_tbOptimalControl_with_adjoint`.
- Section 3.3 (`μ_T^*`, `μ_T^* + μ_M^*`, `μ_T^* + μ_M^* + μ_D^*`): `tbAggregateTPT`,
  `tbAggregateMN`, `tbAggregateD`.
- Section 5 (`(5.2)`–`(5.3)`): `tbCostFunctional_zero_control`, `tbCostFunctional_tpt_only`.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2405_16500

private lemma sum_fin9 (f : Fin 9 → ℝ) :
    (∑ k : Fin 9, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  change f 0 + (f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8) = _
  ring

private lemma fin5_cases {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (i : Fin 5) : P i := by
  fin_cases i <;> assumption

private lemma fin9_cases {P : Fin 9 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (k : Fin 9) : P k := by
  fin_cases k <;> assumption

/-! ## §3.2 Pontryagin Hamiltonian and Adjoint Costate System -/

section HamiltonianAndAdjoint

/-- Normal Pontryagin Hamiltonian `L(x, u) + ⟨lam, f(x, u)⟩` for the controlled tuberculosis
model on `EuclideanSpace ℝ (Fin 5)`. -/
@[expose] noncomputable def tbHamiltonian (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) : ℝ :=
  Dynamics.pontryaginHamiltonian (fun _ y v ↦ tbControlledVF p v y)
    (fun _ y v ↦ tbLagrangian w y v) 0 x lam u

/-- Defining equality for `tbHamiltonian`. -/
theorem tbHamiltonian_def (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    tbHamiltonian p w x lam u =
      Dynamics.pontryaginHamiltonian (fun _ y v ↦ tbControlledVF p v y)
        (fun _ y v ↦ tbLagrangian w y v) 0 x lam u := rfl

/-- Evaluation formula for `tbHamiltonian`. -/
@[grind =]
theorem tbHamiltonian_apply (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    tbHamiltonian p w x lam u =
      tbLagrangian w x u + inner ℝ lam (tbControlledVF p u x) := rfl

/-- Expanded coordinate formula for `tbHamiltonian` in terms of `x 0..4`, `lam 0..4`, and
`u 0..8`. -/
theorem tbHamiltonian_eq_expanded (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    tbHamiltonian p w x lam u =
      w.A1 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) +
      w.A2 * (u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2) +
      w.A3 * (u 6 ^ 2 + u 7 ^ 2 + u 8 ^ 2) +
      (x 1 + x 2 + x 3) +
      lam 0 * (p.b - (p.lambda1 + p.mu1) * x 0 - p.lambda2 * x 1 * x 0) +
      lam 1 * (p.lambda2 * x 1 * x 0 - (p.lambda3 + u 0 + u 3 + u 6 + p.mu2) * x 1) +
      lam 2 * (p.lambda1 * x 0 + p.lambda3 * x 1 -
        (p.lambda4 + u 1 + u 4 + u 7 + p.mu3 + p.sigma) * x 2 + p.lambda6 * x 3 + p.lambda7 * x 4) +
      lam 3 * (p.lambda4 * x 2 - (p.lambda5 + p.lambda6 + u 2 + u 5 + u 8 + p.mu4) * x 3) +
      lam 4 * (p.lambda5 * x 3 - (p.lambda7 + p.mu5) * x 4) := by
  rw [tbHamiltonian_apply p w, tbLagrangian_apply w, PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, tbControlledVF_apply_0, tbControlledVF_apply_1,
    tbControlledVF_apply_2, tbControlledVF_apply_3, tbControlledVF_apply_4]
  ring

/-- Right-hand side of the five Pontryagin adjoint (costate) ODEs `dλ_i/dt = -∂H/∂x_i` for
`(U, T_l, T_d, T_t, R)` at indices `0, 1, 2, 3, 4` (with the repaired `+ lam 2 * p.lambda6` term
in the `T_t` adjoint equation). -/
@[expose] def tbAdjointRHS (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![
    lam 0 * (p.lambda1 + p.mu1 + p.lambda2 * x 1) - lam 1 * p.lambda2 * x 1 - lam 2 * p.lambda1,
    -(1 - lam 0 * p.lambda2 * x 0 + lam 1 * p.lambda2 * x 0 -
      lam 1 * (p.lambda3 + u 0 + u 3 + u 6 + p.mu2) + lam 2 * p.lambda3),
    -(1 - lam 2 * (p.lambda4 + u 1 + u 4 + u 7 + p.mu3 + p.sigma) + lam 3 * p.lambda4),
    -(1 - lam 3 * (p.lambda5 + p.lambda6 + u 2 + u 5 + u 8 + p.mu4) +
      lam 2 * p.lambda6 + lam 4 * p.lambda5),
    lam 4 * (p.lambda7 + p.mu5) - lam 2 * p.lambda7
  ]

/-- Defining equality for `tbAdjointRHS`. -/
theorem tbAdjointRHS_def (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 5)) :
    tbAdjointRHS p x u lam = WithLp.toLp 2 ![
      lam 0 * (p.lambda1 + p.mu1 + p.lambda2 * x 1) - lam 1 * p.lambda2 * x 1 - lam 2 * p.lambda1,
      -(1 - lam 0 * p.lambda2 * x 0 + lam 1 * p.lambda2 * x 0 -
        lam 1 * (p.lambda3 + u 0 + u 3 + u 6 + p.mu2) + lam 2 * p.lambda3),
      -(1 - lam 2 * (p.lambda4 + u 1 + u 4 + u 7 + p.mu3 + p.sigma) + lam 3 * p.lambda4),
      -(1 - lam 3 * (p.lambda5 + p.lambda6 + u 2 + u 5 + u 8 + p.mu4) +
        lam 2 * p.lambda6 + lam 4 * p.lambda5),
      lam 4 * (p.lambda7 + p.mu5) - lam 2 * p.lambda7
    ] := rfl

/-- Zeroth coordinate (`dλ_U/dt`) of `tbAdjointRHS`. -/
@[simp, grind =]
theorem tbAdjointRHS_apply_0 (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 5)) :
    tbAdjointRHS p x u lam 0 =
      lam 0 * (p.lambda1 + p.mu1 + p.lambda2 * x 1) - lam 1 * p.lambda2 * x 1 -
        lam 2 * p.lambda1 := rfl

/-- First coordinate (`dλ_{T_l}/dt`) of `tbAdjointRHS`. -/
@[simp, grind =]
theorem tbAdjointRHS_apply_1 (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 5)) :
    tbAdjointRHS p x u lam 1 =
      -(1 - lam 0 * p.lambda2 * x 0 + lam 1 * p.lambda2 * x 0 -
        lam 1 * (p.lambda3 + u 0 + u 3 + u 6 + p.mu2) + lam 2 * p.lambda3) := rfl

/-- Second coordinate (`dλ_{T_d}/dt`) of `tbAdjointRHS`. -/
@[simp, grind =]
theorem tbAdjointRHS_apply_2 (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 5)) :
    tbAdjointRHS p x u lam 2 =
      -(1 - lam 2 * (p.lambda4 + u 1 + u 4 + u 7 + p.mu3 + p.sigma) + lam 3 * p.lambda4) := rfl

/-- Third coordinate (`dλ_{T_t}/dt`) of `tbAdjointRHS`. -/
@[simp, grind =]
theorem tbAdjointRHS_apply_3 (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 5)) :
    tbAdjointRHS p x u lam 3 =
      -(1 - lam 3 * (p.lambda5 + p.lambda6 + u 2 + u 5 + u 8 + p.mu4) +
        lam 2 * p.lambda6 + lam 4 * p.lambda5) := rfl

/-- Fourth coordinate (`dλ_R/dt`) of `tbAdjointRHS`. -/
@[simp, grind =]
theorem tbAdjointRHS_apply_4 (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ)
    (lam : EuclideanSpace ℝ (Fin 5)) :
    tbAdjointRHS p x u lam 4 = lam 4 * (p.lambda7 + p.mu5) - lam 2 * p.lambda7 := rfl

/-- A costate trajectory `lam : ℝ → EuclideanSpace ℝ (Fin 5)` is an **adjoint solution** on
`[0, T]` associated with `(x, u)` if it is continuous on `[0, T]`, solves
`lam'(t) = tbAdjointRHS p (x t) (u t) (lam t)` on `(0, T)`, and satisfies the terminal
transversality condition `lam T = 0`. -/
@[expose] def IsTBAdjointSolution (p : TBParams) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 5)) (u : ℝ → Fin 9 → ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin 5)) : Prop :=
  ContinuousOn lam (Icc 0 T) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt lam (tbAdjointRHS p (x t) (u t) (lam t)) t) ∧
    lam T = 0

/-- Defining equality for `IsTBAdjointSolution`. -/
theorem isTBAdjointSolution_def (p : TBParams) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 5)) (u : ℝ → Fin 9 → ℝ)
    (lam : ℝ → EuclideanSpace ℝ (Fin 5)) :
    IsTBAdjointSolution p T x u lam =
      (ContinuousOn lam (Icc 0 T) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt lam (tbAdjointRHS p (x t) (u t) (lam t)) t) ∧
        lam T = 0) := rfl

/-- Unfolding equivalence for `IsTBAdjointSolution`. -/
@[grind =]
theorem isTBAdjointSolution_iff {p : TBParams} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → Fin 9 → ℝ}
    {lam : ℝ → EuclideanSpace ℝ (Fin 5)} :
    IsTBAdjointSolution p T x u lam ↔
      ContinuousOn lam (Icc 0 T) ∧
        (∀ t ∈ Ioo 0 T, HasDerivAt lam (tbAdjointRHS p (x t) (u t) (lam t)) t) ∧
        lam T = 0 := Iff.rfl

/-- Every coordinate `lam T i` (`i : Fin 5`) of an adjoint solution vanishes at terminal time
`T`. -/
theorem IsTBAdjointSolution.apply_T_eq_zero {p : TBParams} {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → Fin 9 → ℝ}
    {lam : ℝ → EuclideanSpace ℝ (Fin 5)} (hlam : IsTBAdjointSolution p T x u lam) (i : Fin 5) :
    lam T i = 0 := by
  rw [hlam.2.2, PiLp.zero_apply]

/-- Partial derivative `∂H/∂U` of `tbHamiltonian` at `x 0` equals `-tbAdjointRHS p x u lam 0`. -/
theorem hasDerivAt_tbHamiltonian_coord0 (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    HasDerivAt
      (fun s ↦ tbHamiltonian p w (WithLp.toLp 2 ![s, x 1, x 2, x 3, x 4]) lam u)
      (-tbAdjointRHS p x u lam 0) (x 0) := by
  let c : ℝ := -tbAdjointRHS p x u lam 0
  let a : ℝ := tbHamiltonian p w (WithLp.toLp 2 ![0, x 1, x 2, x 3, x 4]) lam u
  have heq : (fun s ↦ tbHamiltonian p w (WithLp.toLp 2 ![s, x 1, x 2, x 3, x 4]) lam u) =
      fun s ↦ c * s + a := by
    funext s
    simp only [tbHamiltonian_eq_expanded, tbAdjointRHS_apply_0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.tail_cons, Matrix.head_cons, c, a]
    ring
  rw [heq]
  simpa only [mul_one, add_zero] using ((hasDerivAt_id' (x 0)).const_mul c).add_const a

/-- Partial derivative `∂H/∂T_l` of `tbHamiltonian` at `x 1` equals `-tbAdjointRHS p x u lam 1`. -/
theorem hasDerivAt_tbHamiltonian_coord1 (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    HasDerivAt
      (fun s ↦ tbHamiltonian p w (WithLp.toLp 2 ![x 0, s, x 2, x 3, x 4]) lam u)
      (-tbAdjointRHS p x u lam 1) (x 1) := by
  let c : ℝ := -tbAdjointRHS p x u lam 1
  let a : ℝ := tbHamiltonian p w (WithLp.toLp 2 ![x 0, 0, x 2, x 3, x 4]) lam u
  have heq : (fun s ↦ tbHamiltonian p w (WithLp.toLp 2 ![x 0, s, x 2, x 3, x 4]) lam u) =
      fun s ↦ c * s + a := by
    funext s
    simp only [tbHamiltonian_eq_expanded, tbAdjointRHS_apply_1, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.tail_cons, Matrix.head_cons, c, a]
    ring
  rw [heq]
  simpa only [mul_one, add_zero] using ((hasDerivAt_id' (x 1)).const_mul c).add_const a

/-- Partial derivative `∂H/∂T_d` of `tbHamiltonian` at `x 2` equals `-tbAdjointRHS p x u lam 2`. -/
theorem hasDerivAt_tbHamiltonian_coord2 (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    HasDerivAt
      (fun s ↦ tbHamiltonian p w (WithLp.toLp 2 ![x 0, x 1, s, x 3, x 4]) lam u)
      (-tbAdjointRHS p x u lam 2) (x 2) := by
  let c : ℝ := -tbAdjointRHS p x u lam 2
  let a : ℝ := tbHamiltonian p w (WithLp.toLp 2 ![x 0, x 1, 0, x 3, x 4]) lam u
  have heq : (fun s ↦ tbHamiltonian p w (WithLp.toLp 2 ![x 0, x 1, s, x 3, x 4]) lam u) =
      fun s ↦ c * s + a := by
    funext s
    simp only [tbHamiltonian_eq_expanded, tbAdjointRHS_apply_2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.tail_cons, Matrix.head_cons, c, a]
    ring
  rw [heq]
  simpa only [mul_one, add_zero] using ((hasDerivAt_id' (x 2)).const_mul c).add_const a

/-- Partial derivative `∂H/∂T_t` of `tbHamiltonian` at `x 3` equals `-tbAdjointRHS p x u lam 3`. -/
theorem hasDerivAt_tbHamiltonian_coord3 (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    HasDerivAt
      (fun s ↦ tbHamiltonian p w (WithLp.toLp 2 ![x 0, x 1, x 2, s, x 4]) lam u)
      (-tbAdjointRHS p x u lam 3) (x 3) := by
  let c : ℝ := -tbAdjointRHS p x u lam 3
  let a : ℝ := tbHamiltonian p w (WithLp.toLp 2 ![x 0, x 1, x 2, 0, x 4]) lam u
  have heq : (fun s ↦ tbHamiltonian p w (WithLp.toLp 2 ![x 0, x 1, x 2, s, x 4]) lam u) =
      fun s ↦ c * s + a := by
    funext s
    simp only [tbHamiltonian_eq_expanded, tbAdjointRHS_apply_3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.tail_cons, Matrix.head_cons, c, a]
    ring
  rw [heq]
  simpa only [mul_one, add_zero] using ((hasDerivAt_id' (x 3)).const_mul c).add_const a

/-- Partial derivative `∂H/∂R` of `tbHamiltonian` at `x 4` equals `-tbAdjointRHS p x u lam 4`. -/
theorem hasDerivAt_tbHamiltonian_coord4 (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    HasDerivAt
      (fun s ↦ tbHamiltonian p w (WithLp.toLp 2 ![x 0, x 1, x 2, x 3, s]) lam u)
      (-tbAdjointRHS p x u lam 4) (x 4) := by
  let c : ℝ := -tbAdjointRHS p x u lam 4
  let a : ℝ := tbHamiltonian p w (WithLp.toLp 2 ![x 0, x 1, x 2, x 3, 0]) lam u
  have heq : (fun s ↦ tbHamiltonian p w (WithLp.toLp 2 ![x 0, x 1, x 2, x 3, s]) lam u) =
      fun s ↦ c * s + a := by
    funext s
    simp only [tbHamiltonian_eq_expanded, tbAdjointRHS_apply_4, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.tail_cons, Matrix.head_cons, c, a]
    ring
  rw [heq]
  simpa only [mul_one, add_zero] using ((hasDerivAt_id' (x 4)).const_mul c).add_const a

/-- Exact state-difference identity for `tbHamiltonian`: the linear variation is
`-⟨tbAdjointRHS p x u lam, y - x⟩` and the sole nonlinear remainder comes from the bilinear
`U * T_l` incidence term. -/
theorem tbHamiltonian_sub_state (p : TBParams) (w : CostWeights)
    (x y lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    tbHamiltonian p w y lam u - tbHamiltonian p w x lam u =
      -inner ℝ (tbAdjointRHS p x u lam) (y - x) +
        (lam 1 - lam 0) * p.lambda2 * (y 0 - x 0) * (y 1 - x 1) := by
  rw [tbHamiltonian_eq_expanded p w, tbHamiltonian_eq_expanded p w,
    PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, tbAdjointRHS_apply_0,
    tbAdjointRHS_apply_1, tbAdjointRHS_apply_2, tbAdjointRHS_apply_3, tbAdjointRHS_apply_4]
  ring

end HamiltonianAndAdjoint

/-! ## §3.2–3.3 Control Separation, Stationarity, and Clamped Optimal Controls -/

section ControlCharacterization

/-- Target infected compartment index (`1` for `T_l`, `2` for `T_d`, `3` for `T_t`) acted upon by
control channel `k : Fin 9`. -/
@[expose] def tbControlTargetComp (k : Fin 9) : Fin 5 :=
  if k.val % 3 = 0 then 1 else if k.val % 3 = 1 then 2 else 3

/-- Defining equality for `tbControlTargetComp`. -/
theorem tbControlTargetComp_def (k : Fin 9) :
    tbControlTargetComp k = if k.val % 3 = 0 then 1 else if k.val % 3 = 1 then 2 else 3 := rfl

/-- `tbControlTargetComp` at `k = 0` (`μ_{1T}`) equals `1` (`T_l`). -/
@[simp] theorem tbControlTargetComp_0 : tbControlTargetComp 0 = 1 := rfl
/-- `tbControlTargetComp` at `k = 1` (`μ_{2T}`) equals `2` (`T_d`). -/
@[simp] theorem tbControlTargetComp_1 : tbControlTargetComp 1 = 2 := rfl
/-- `tbControlTargetComp` at `k = 2` (`μ_{3T}`) equals `3` (`T_t`). -/
@[simp] theorem tbControlTargetComp_2 : tbControlTargetComp 2 = 3 := rfl
/-- `tbControlTargetComp` at `k = 3` (`μ_{1M}`) equals `1` (`T_l`). -/
@[simp] theorem tbControlTargetComp_3 : tbControlTargetComp 3 = 1 := rfl
/-- `tbControlTargetComp` at `k = 4` (`μ_{2M}`) equals `2` (`T_d`). -/
@[simp] theorem tbControlTargetComp_4 : tbControlTargetComp 4 = 2 := rfl
/-- `tbControlTargetComp` at `k = 5` (`μ_{3M}`) equals `3` (`T_t`). -/
@[simp] theorem tbControlTargetComp_5 : tbControlTargetComp 5 = 3 := rfl
/-- `tbControlTargetComp` at `k = 6` (`μ_{1D}`) equals `1` (`T_l`). -/
@[simp] theorem tbControlTargetComp_6 : tbControlTargetComp 6 = 1 := rfl
/-- `tbControlTargetComp` at `k = 7` (`μ_{2D}`) equals `2` (`T_d`). -/
@[simp] theorem tbControlTargetComp_7 : tbControlTargetComp 7 = 2 := rfl
/-- `tbControlTargetComp` at `k = 8` (`μ_{3D}`) equals `3` (`T_t`). -/
@[simp] theorem tbControlTargetComp_8 : tbControlTargetComp 8 = 3 := rfl

/-- Channelwise separable decomposition of `tbHamiltonian` in the control vector `u`. -/
theorem tbHamiltonian_eq_zero_add_sum (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) :
    tbHamiltonian p w x lam u =
      tbHamiltonian p w x lam 0 +
        ∑ k : Fin 9, (w.weightAt k * u k ^ 2 -
          lam (tbControlTargetComp k) * x (tbControlTargetComp k) * u k) := by
  rw [tbHamiltonian_eq_expanded p w, tbHamiltonian_eq_expanded p w, sum_fin9]
  simp only [Pi.zero_apply, CostWeights.weightAt_0 w, CostWeights.weightAt_1 w,
    CostWeights.weightAt_2 w, CostWeights.weightAt_3 w, CostWeights.weightAt_4 w,
    CostWeights.weightAt_5 w, CostWeights.weightAt_6 w, CostWeights.weightAt_7 w,
    CostWeights.weightAt_8 w, tbControlTargetComp_0, tbControlTargetComp_1, tbControlTargetComp_2,
    tbControlTargetComp_3, tbControlTargetComp_4, tbControlTargetComp_5,
    tbControlTargetComp_6, tbControlTargetComp_7, tbControlTargetComp_8]
  ring

/-- Partial derivative `∂H/∂u_k` of `tbHamiltonian` with respect to the `k`-th control channel
equals `2 * w.weightAt k * u k - lam (tbControlTargetComp k) * x (tbControlTargetComp k)`. -/
theorem hasDerivAt_tbHamiltonian_control (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ) (k : Fin 9) :
    HasDerivAt (fun s ↦ tbHamiltonian p w x lam (Function.update u k s))
      (2 * w.weightAt k * u k - lam (tbControlTargetComp k) * x (tbControlTargetComp k))
      (u k) := by
  let a : ℝ := w.weightAt k
  let b : ℝ := lam (tbControlTargetComp k) * x (tbControlTargetComp k)
  let rest : ℝ := tbHamiltonian p w x lam 0 +
    ∑ j ∈ Finset.univ.erase k,
      (w.weightAt j * u j ^ 2 - lam (tbControlTargetComp j) * x (tbControlTargetComp j) * u j)
  have heq : (fun s ↦ tbHamiltonian p w x lam (Function.update u k s)) =
      fun s ↦ a * s ^ 2 - b * s + rest := by
    funext s
    rw [tbHamiltonian_eq_zero_add_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [Function.update_self, a, b, rest]
    have hsum :
        ∑ j ∈ Finset.univ.erase k,
          (w.weightAt j * (Function.update u k s j) ^ 2 -
            lam (tbControlTargetComp j) * x (tbControlTargetComp j) * Function.update u k s j) =
        ∑ j ∈ Finset.univ.erase k,
          (w.weightAt j * u j ^ 2 -
            lam (tbControlTargetComp j) * x (tbControlTargetComp j) * u j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hsum]
    ring
  rw [heq]
  have hd := (((hasDerivAt_pow 2 (u k)).const_mul a).sub
    ((hasDerivAt_id' (u k)).const_mul b)).add_const rest
  refine hd.congr_deriv ?_
  dsimp only [a, b]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- Interior stationarity equivalence `∂H/∂u_k = 0` iff
`u_val = lam (tbControlTargetComp k) * x (tbControlTargetComp k) / (2 * w.weightAt k)`. -/
theorem tbHamiltonian_control_deriv_eq_zero_iff (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (k : Fin 9) (u_val : ℝ) :
    2 * w.weightAt k * u_val - lam (tbControlTargetComp k) * x (tbControlTargetComp k) = 0 ↔
      u_val = lam (tbControlTargetComp k) * x (tbControlTargetComp k) / (2 * w.weightAt k) := by
  have hw : 2 * w.weightAt k ≠ 0 := by linarith [w.weightAt_pos k]
  rw [sub_eq_zero, eq_div_iff hw]
  constructor <;> intro h <;> linarith

/-- Explicit Pontryagin feedback characterization `u^* = (μ_{1T}^*, …, μ_{3D}^*)` clamping the
interior stationary point onto `[0, B.umax k]`. -/
@[expose] noncomputable def tbOptimalControl (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) (k : Fin 9) : ℝ :=
  min (max (lam (tbControlTargetComp k) * x (tbControlTargetComp k) / (2 * w.weightAt k)) 0)
    (B.umax k)

/-- Defining equality for `tbOptimalControl`. -/
theorem tbOptimalControl_def (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) (k : Fin 9) :
    tbOptimalControl w B x lam k =
      min (max (lam (tbControlTargetComp k) * x (tbControlTargetComp k) / (2 * w.weightAt k)) 0)
        (B.umax k) := rfl

/-- Optimal TPT control on `T_l` (`μ_{1T}^*`). -/
@[simp] theorem tbOptimalControl_0 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 0 = min (max (lam 1 * x 1 / (2 * w.A1)) 0) (B.umax 0) := by
  simp [tbOptimalControl_def w B]

/-- Optimal TPT control on `T_d` (`μ_{2T}^*`). -/
@[simp] theorem tbOptimalControl_1 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 1 = min (max (lam 2 * x 2 / (2 * w.A1)) 0) (B.umax 1) := by
  simp [tbOptimalControl_def w B]

/-- Optimal TPT control on `T_t` (`μ_{3T}^*`). -/
@[simp] theorem tbOptimalControl_2 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 2 = min (max (lam 3 * x 3 / (2 * w.A1)) 0) (B.umax 2) := by
  simp [tbOptimalControl_def w B]

/-- Optimal malnutrition control on `T_l` (`μ_{1M}^*`). -/
@[simp] theorem tbOptimalControl_3 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 3 = min (max (lam 1 * x 1 / (2 * w.A2)) 0) (B.umax 3) := by
  simp [tbOptimalControl_def w B]

/-- Optimal malnutrition control on `T_d` (`μ_{2M}^*`). -/
@[simp] theorem tbOptimalControl_4 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 4 = min (max (lam 2 * x 2 / (2 * w.A2)) 0) (B.umax 4) := by
  simp [tbOptimalControl_def w B]

/-- Optimal malnutrition control on `T_t` (`μ_{3M}^*`). -/
@[simp] theorem tbOptimalControl_5 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 5 = min (max (lam 3 * x 3 / (2 * w.A2)) 0) (B.umax 5) := by
  simp [tbOptimalControl_def w B]

/-- Optimal diabetes control on `T_l` (`μ_{1D}^*`). -/
@[simp] theorem tbOptimalControl_6 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 6 = min (max (lam 1 * x 1 / (2 * w.A3)) 0) (B.umax 6) := by
  simp [tbOptimalControl_def w B]

/-- Optimal diabetes control on `T_d` (`μ_{2D}^*`). -/
@[simp] theorem tbOptimalControl_7 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 7 = min (max (lam 2 * x 2 / (2 * w.A3)) 0) (B.umax 7) := by
  simp [tbOptimalControl_def w B]

/-- Optimal diabetes control on `T_t` (`μ_{3D}^*`). -/
@[simp] theorem tbOptimalControl_8 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 8 = min (max (lam 3 * x 3 / (2 * w.A3)) 0) (B.umax 8) := by
  simp [tbOptimalControl_def w B]

/-- `tbOptimalControl w B x lam` lies in the admissible control box `admissibleControlSet B`. -/
theorem tbOptimalControl_mem_admissibleControlSet (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam ∈ admissibleControlSet B := by
  rw [mem_admissibleControlSet_iff]
  intro k
  rw [tbOptimalControl_def]
  exact ⟨le_min (le_max_right _ _) (B.nonneg k), min_le_right _ _⟩

private lemma quad_clamp_min_le {a b umax v : ℝ} (ha : 0 < a) (humax : 0 ≤ umax)
    (hv0 : 0 ≤ v) (hvmax : v ≤ umax) :
    let ustar := min (max (b / (2 * a)) 0) umax
    a * ustar ^ 2 - b * ustar ≤ a * v ^ 2 - b * v := by
  intro ustar
  have h1 : (2 * a * ustar - b) * (v - ustar) ≥ 0 := by
    dsimp only [ustar]
    rcases le_total (b / (2 * a)) 0 with hle0 | hgt0
    · have hmax : max (b / (2 * a)) 0 = 0 := max_eq_right hle0
      have hmin : min (max (b / (2 * a)) 0) umax = 0 := by rw [hmax, min_eq_left humax]
      rw [hmin]
      have hb : b ≤ 0 := (div_nonpos_iff.mp hle0).elim (fun h ↦ by linarith) (fun h ↦ h.1)
      nlinarith
    · have hmax : max (b / (2 * a)) 0 = b / (2 * a) := max_eq_left hgt0
      rcases le_total (b / (2 * a)) umax with hlemax | hgtmax
      · have hmin : min (max (b / (2 * a)) 0) umax = b / (2 * a) := by
          rw [hmax, min_eq_left hlemax]
        rw [hmin]
        have hzero : 2 * a * (b / (2 * a)) - b = 0 := by field_simp; ring
        rw [hzero, zero_mul]
      · have hmin : min (max (b / (2 * a)) 0) umax = umax := by
          rw [hmax, min_eq_right hgtmax]
        rw [hmin]
        have hb : umax * (2 * a) ≤ b := (le_div_iff₀ (show (0 : ℝ) < 2 * a by linarith)).mp hgtmax
        nlinarith
  have hid : (a * v ^ 2 - b * v) - (a * ustar ^ 2 - b * ustar) =
      (2 * a * ustar - b) * (v - ustar) + a * (v - ustar) ^ 2 := by ring
  nlinarith [sq_nonneg (v - ustar)]

private lemma quad_clamp_min_eq_iff {a b umax v : ℝ} (ha : 0 < a) (humax : 0 ≤ umax)
    (hv0 : 0 ≤ v) (hvmax : v ≤ umax) :
    let ustar := min (max (b / (2 * a)) 0) umax
    a * ustar ^ 2 - b * ustar = a * v ^ 2 - b * v ↔ v = ustar := by
  intro ustar
  constructor
  · intro heq
    have h1 : (2 * a * ustar - b) * (v - ustar) ≥ 0 := by
      dsimp only [ustar]
      rcases le_total (b / (2 * a)) 0 with hle0 | hgt0
      · have hmax : max (b / (2 * a)) 0 = 0 := max_eq_right hle0
        have hmin : min (max (b / (2 * a)) 0) umax = 0 := by rw [hmax, min_eq_left humax]
        rw [hmin]
        have hb : b ≤ 0 := (div_nonpos_iff.mp hle0).elim (fun h ↦ by linarith) (fun h ↦ h.1)
        nlinarith
      · have hmax : max (b / (2 * a)) 0 = b / (2 * a) := max_eq_left hgt0
        rcases le_total (b / (2 * a)) umax with hlemax | hgtmax
        · have hmin : min (max (b / (2 * a)) 0) umax = b / (2 * a) := by
            rw [hmax, min_eq_left hlemax]
          rw [hmin]
          have hzero : 2 * a * (b / (2 * a)) - b = 0 := by field_simp; ring
          rw [hzero, zero_mul]
        · have hmin : min (max (b / (2 * a)) 0) umax = umax := by
            rw [hmax, min_eq_right hgtmax]
          rw [hmin]
          have hb : umax * (2 * a) ≤ b := (le_div_iff₀ (show (0 : ℝ) < 2 * a by linarith)).mp hgtmax
          nlinarith
    have hid : (a * v ^ 2 - b * v) - (a * ustar ^ 2 - b * ustar) =
        (2 * a * ustar - b) * (v - ustar) + a * (v - ustar) ^ 2 := by ring
    have hsq : (v - ustar) ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · rintro rfl; rfl

/-- **Pointwise Hamiltonian minimization**: `tbOptimalControl w B x lam` minimizes
`u ↦ tbHamiltonian p w x lam u` over `admissibleControlSet B`. -/
theorem tbHamiltonian_tbOptimalControl_le (p : TBParams) (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) {u : Fin 9 → ℝ} (hu : u ∈ admissibleControlSet B) :
    tbHamiltonian p w x lam (tbOptimalControl w B x lam) ≤ tbHamiltonian p w x lam u := by
  rw [mem_admissibleControlSet_iff] at hu
  conv_lhs => rw [tbHamiltonian_eq_zero_add_sum]
  conv_rhs => rw [tbHamiltonian_eq_zero_add_sum]
  refine add_le_add le_rfl (Finset.sum_le_sum fun k _ ↦ ?_)
  exact quad_clamp_min_le (w.weightAt_pos k) (B.nonneg k) (hu k).1 (hu k).2

/-- **Necessary and sufficient optimal control characterization**: an admissible control
`u ∈ admissibleControlSet B` minimizes `v ↦ tbHamiltonian p w x lam v` over
`admissibleControlSet B` if and only if `u = tbOptimalControl w B x lam`. -/
theorem tbHamiltonian_le_iff_eq_tbOptimalControl (p : TBParams) (w : CostWeights)
    (B : ControlBounds) (x lam : EuclideanSpace ℝ (Fin 5)) {u : Fin 9 → ℝ}
    (hu : u ∈ admissibleControlSet B) :
    (∀ v ∈ admissibleControlSet B, tbHamiltonian p w x lam u ≤ tbHamiltonian p w x lam v) ↔
      u = tbOptimalControl w B x lam := by
  constructor
  · intro hmin
    have hle1 :=
      hmin (tbOptimalControl w B x lam) (tbOptimalControl_mem_admissibleControlSet w B x lam)
    have hle2 := tbHamiltonian_tbOptimalControl_le p w B x lam hu
    have heq : tbHamiltonian p w x lam (tbOptimalControl w B x lam) = tbHamiltonian p w x lam u :=
      le_antisymm hle2 hle1
    conv_lhs at heq => rw [tbHamiltonian_eq_zero_add_sum]
    conv_rhs at heq => rw [tbHamiltonian_eq_zero_add_sum]
    rw [add_right_inj] at heq
    rw [mem_admissibleControlSet_iff] at hu
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun k _ ↦
      quad_clamp_min_le (w.weightAt_pos k) (B.nonneg k) (hu k).1 (hu k).2).mp heq
    ext k
    rw [tbOptimalControl_def]
    exact (quad_clamp_min_eq_iff (w.weightAt_pos k) (B.nonneg k) (hu k).1 (hu k).2).mp
      (hterm_eq k (Finset.mem_univ k))
  · rintro rfl _ hv
    exact tbHamiltonian_tbOptimalControl_le p w B x lam hv

/-- Aggregate TPT intervention effort `μ_T = μ_{1T} + μ_{2T} + μ_{3T}`. -/
@[expose] def tbAggregateTPT (u : Fin 9 → ℝ) : ℝ := u 0 + u 1 + u 2

/-- Defining equality for `tbAggregateTPT`. -/
theorem tbAggregateTPT_def (u : Fin 9 → ℝ) : tbAggregateTPT u = u 0 + u 1 + u 2 := rfl

/-- Aggregate malnutrition intervention effort `μ_M = μ_{1M} + μ_{2M} + μ_{3M}`. -/
@[expose] def tbAggregateMN (u : Fin 9 → ℝ) : ℝ := u 3 + u 4 + u 5

/-- Defining equality for `tbAggregateMN`. -/
theorem tbAggregateMN_def (u : Fin 9 → ℝ) : tbAggregateMN u = u 3 + u 4 + u 5 := rfl

/-- Aggregate diabetes intervention effort `μ_D = μ_{1D} + μ_{2D} + μ_{3D}`. -/
@[expose] def tbAggregateD (u : Fin 9 → ℝ) : ℝ := u 6 + u 7 + u 8

/-- Defining equality for `tbAggregateD`. -/
theorem tbAggregateD_def (u : Fin 9 → ℝ) : tbAggregateD u = u 6 + u 7 + u 8 := rfl

/-- Sum of all three aggregate intervention efforts equals `∑ k : Fin 9, u k`. -/
theorem tbAggregateTPT_add_MN_add_D (u : Fin 9 → ℝ) :
    tbAggregateTPT u + tbAggregateMN u + tbAggregateD u = ∑ k : Fin 9, u k := by
  rw [tbAggregateTPT_def, tbAggregateMN_def, tbAggregateD_def, sum_fin9]
  ring

/-- Explicit formula for the optimal single TPT strategy `μ_T^*`. -/
theorem tbAggregateTPT_optimal (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbAggregateTPT (tbOptimalControl w B x lam) =
      min (max (lam 1 * x 1 / (2 * w.A1)) 0) (B.umax 0) +
      min (max (lam 2 * x 2 / (2 * w.A1)) 0) (B.umax 1) +
      min (max (lam 3 * x 3 / (2 * w.A1)) 0) (B.umax 2) := by
  simp [tbAggregateTPT_def, tbOptimalControl_0 w B, tbOptimalControl_1 w B, tbOptimalControl_2 w B]

/-- Explicit formula for the optimal combined TPT and MN strategy `μ_T^* + μ_M^*`. -/
theorem tbAggregateTPT_add_MN_optimal (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbAggregateTPT (tbOptimalControl w B x lam) + tbAggregateMN (tbOptimalControl w B x lam) =
      min (max (lam 1 * x 1 / (2 * w.A1)) 0) (B.umax 0) +
      min (max (lam 2 * x 2 / (2 * w.A1)) 0) (B.umax 1) +
      min (max (lam 3 * x 3 / (2 * w.A1)) 0) (B.umax 2) +
      min (max (lam 1 * x 1 / (2 * w.A2)) 0) (B.umax 3) +
      min (max (lam 2 * x 2 / (2 * w.A2)) 0) (B.umax 4) +
      min (max (lam 3 * x 3 / (2 * w.A2)) 0) (B.umax 5) := by
  simp [tbAggregateTPT_def, tbAggregateMN_def, tbOptimalControl_def w B]; ring

/-- Explicit formula for the optimal triple strategy `μ_T^* + μ_M^* + μ_D^*`. -/
theorem tbAggregateTPT_add_MN_add_D_optimal (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbAggregateTPT (tbOptimalControl w B x lam) +
      tbAggregateMN (tbOptimalControl w B x lam) +
      tbAggregateD (tbOptimalControl w B x lam) =
      min (max (lam 1 * x 1 / (2 * w.A1)) 0) (B.umax 0) +
      min (max (lam 2 * x 2 / (2 * w.A1)) 0) (B.umax 1) +
      min (max (lam 3 * x 3 / (2 * w.A1)) 0) (B.umax 2) +
      min (max (lam 1 * x 1 / (2 * w.A2)) 0) (B.umax 3) +
      min (max (lam 2 * x 2 / (2 * w.A2)) 0) (B.umax 4) +
      min (max (lam 3 * x 3 / (2 * w.A2)) 0) (B.umax 5) +
      min (max (lam 1 * x 1 / (2 * w.A3)) 0) (B.umax 6) +
      min (max (lam 2 * x 2 / (2 * w.A3)) 0) (B.umax 7) +
      min (max (lam 3 * x 3 / (2 * w.A3)) 0) (B.umax 8) := by
  simp [tbAggregateTPT_def, tbAggregateMN_def, tbAggregateD_def, tbOptimalControl_def w B]; ring

/-- Cost functional under zero control reduces to the pure disease-prevalence integral
`∫ t in 0..T, (x t 1 + x t 2 + x t 3)`. -/
theorem tbCostFunctional_zero_control (w : CostWeights) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 5)) :
    tbCostFunctional w T x 0 = ∫ t in (0 : ℝ)..T, (x t 1 + x t 2 + x t 3) := by
  rw [tbCostFunctional_apply w]
  simp_rw [tbLagrangian_apply w]
  simp

/-- Cost functional when only TPT controls (`k ∈ {0, 1, 2}`) are active reduces to
`∫ t in 0..T, (w.A1 * (u t 0 ^ 2 + u t 1 ^ 2 + u t 2 ^ 2) + x t 1 + x t 2 + x t 3)`. -/
theorem tbCostFunctional_tpt_only (w : CostWeights) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 5)) {u : ℝ → Fin 9 → ℝ}
    (hMN : ∀ t, u t 3 = 0 ∧ u t 4 = 0 ∧ u t 5 = 0)
    (hD : ∀ t, u t 6 = 0 ∧ u t 7 = 0 ∧ u t 8 = 0) :
    tbCostFunctional w T x u =
      ∫ t in (0 : ℝ)..T,
        (w.A1 * (u t 0 ^ 2 + u t 1 ^ 2 + u t 2 ^ 2) + x t 1 + x t 2 + x t 3) := by
  rw [tbCostFunctional_apply]
  congr 1
  funext t
  rcases hMN t with ⟨h3, h4, h5⟩
  rcases hD t with ⟨h6, h7, h8⟩
  simp only [tbLagrangian_apply, h3, h4, h5, h6, h7, h8]
  ring

end ControlCharacterization

/-! ## §3.2 Pontryagin Maximum Principle Necessity and Full Optimality System -/

section PontryaginNecessity

open Bornology Filter Topology
open scoped Gradient InnerProductSpace

/-- Local Borel measurable space instance on `EuclideanSpace ℝ (Fin 9)` for Section 3.2 PMP. -/
private local instance instMeasurableSpaceEuclid9 :
    MeasurableSpace (EuclideanSpace ℝ (Fin 9)) :=
  borel (EuclideanSpace ℝ (Fin 9))

/-- Local Borel space instance on `EuclideanSpace ℝ (Fin 9)` for Section 3.2 PMP. -/
private local instance instBorelSpaceEuclid9 : BorelSpace (EuclideanSpace ℝ (Fin 9)) := ⟨rfl⟩

private lemma contDiff_tbDriftVF (p : TBParams) : ContDiff ℝ 1 (tbDriftVF p) := by
  let proj : Fin 5 → EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hproj (j : Fin 5) : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 5) ↦ x j) :=
    (proj j).contDiff
  let g : EuclideanSpace ℝ (Fin 5) → Fin 5 → ℝ := fun x i ↦
    match i with
    | 0 => p.b - (p.lambda1 + p.mu1) * x 0 - p.lambda2 * x 1 * x 0
    | 1 => p.lambda2 * x 1 * x 0 - (p.lambda3 + p.mu2) * x 1
    | 2 => p.lambda1 * x 0 + p.lambda3 * x 1 -
      (p.lambda4 + p.mu3 + p.sigma) * x 2 + p.lambda6 * x 3 + p.lambda7 * x 4
    | 3 => p.lambda4 * x 2 - (p.lambda5 + p.lambda6 + p.mu4) * x 3
    | 4 => p.lambda5 * x 3 - (p.lambda7 + p.mu5) * x 4
  have hg : ContDiff ℝ 1 g := contDiff_pi.mpr fun i ↦ by
    fin_cases i <;> dsimp only [g]
    · exact ((contDiff_const.sub (contDiff_const.mul (hproj 0))).sub
        ((contDiff_const.mul (hproj 1)).mul (hproj 0)))
    · exact ((contDiff_const.mul (hproj 1)).mul (hproj 0)).sub (contDiff_const.mul (hproj 1))
    · exact (((((contDiff_const.mul (hproj 0)).add (contDiff_const.mul (hproj 1))).sub
        (contDiff_const.mul (hproj 2))).add (contDiff_const.mul (hproj 3))).add
        (contDiff_const.mul (hproj 4)))
    · exact (contDiff_const.mul (hproj 2)).sub (contDiff_const.mul (hproj 3))
    · exact (contDiff_const.mul (hproj 3)).sub (contDiff_const.mul (hproj 4))
  have heq : tbDriftVF p = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm ∘ g := by
    ext x i; fin_cases i <;> simp [g, tbDriftVF_def]
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.contDiff.comp hg

private noncomputable def tbControlLinOp :
    EuclideanSpace ℝ (Fin 5) →L[ℝ]
      (EuclideanSpace ℝ (Fin 9) →L[ℝ] EuclideanSpace ℝ (Fin 5)) :=
  ∑ k : Fin 9,
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 9))
      (EuclideanSpace ℝ (Fin 5)) (EuclideanSpace.proj k)).comp (tbControlDirLin k)

private lemma tbControlLinOp_apply (x : EuclideanSpace ℝ (Fin 5))
    (u : EuclideanSpace ℝ (Fin 9)) :
    tbControlLinOp x u = ∑ k : Fin 9, u k • tbControlDirections k x := by
  simp [tbControlLinOp, tbControlDirLin_apply]

private lemma contDiff_tbLagrangian_prod (w : CostWeights) :
    ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 9) ↦
      tbLagrangian w z.1 (fun k ↦ z.2 k)) := by
  have hx (i : Fin 5) : ContDiff ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 9) ↦ z.1 i) :=
    ((EuclideanSpace.proj i).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 9)))).contDiff
  have hu (k : Fin 9) : ContDiff ℝ 1
      (fun z : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 9) ↦ z.2 k) :=
    ((EuclideanSpace.proj k).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 9)))).contDiff
  simp only [tbLagrangian_apply]
  exact (((contDiff_const.mul ((((hu 0).pow 2).add ((hu 1).pow 2)).add ((hu 2).pow 2))).add
    (contDiff_const.mul ((((hu 3).pow 2).add ((hu 4).pow 2)).add ((hu 5).pow 2)))).add
    (contDiff_const.mul ((((hu 6).pow 2).add ((hu 7).pow 2)).add ((hu 8).pow 2)))).add
    (((hx 1).add (hx 2)).add (hx 3))

private lemma tbHamiltonian_adjoint_grad_eq (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) (u : EuclideanSpace ℝ (Fin 9)) :
    (fderiv ℝ (fun y ↦ tbDriftVF p y + tbControlLinOp y u) x).adjoint lam +
        gradient (fun y ↦ tbLagrangian w y (fun k ↦ u k)) x =
      -tbAdjointRHS p x (fun k ↦ u k) lam := by
  have hH_fderiv : HasFDerivAt
      (fun y ↦ tbHamiltonian p w y lam (fun k ↦ u k))
      (innerSL ℝ (-tbAdjointRHS p x (fun k ↦ u k) lam)) x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hsq_o : (fun h : EuclideanSpace ℝ (Fin 5) ↦ ‖h‖ ^ 2) =o[𝓝 0] (fun h ↦ h) :=
      Asymptotics.isLittleO_iff.mpr fun {ε} hε ↦
        Metric.eventually_nhds_iff.mpr ⟨ε, hε, fun {h} hh ↦ by
          rw [dist_zero_right] at hh
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
          exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)⟩
    refine Asymptotics.IsBigO.trans_isLittleO ?_ hsq_o
    refine Asymptotics.isBigO_iff.mpr ⟨|(lam 1 - lam 0) * p.lambda2| + 1,
      Eventually.of_forall fun h ↦ ?_⟩
    have hsub := tbHamiltonian_sub_state p w x (x + h) lam (fun k ↦ u k)
    have hdx0 : (x + h) 0 - x 0 = h 0 := add_sub_cancel_left (x 0) (h 0)
    have hdx1 : (x + h) 1 - x 1 = h 1 := add_sub_cancel_left (x 1) (h 1)
    rw [add_sub_cancel_left] at hsub
    rw [hsub, hdx0, hdx1, innerSL_apply_apply, inner_neg_left, add_sub_cancel_left]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h‖)]
    have h0 : |h 0| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h 0
    have h1 : |h 1| ≤ ‖h‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le h 1
    calc |lam 1 - lam 0| * |p.lambda2| * |h 0| * |h 1|
      _ ≤ |lam 1 - lam 0| * |p.lambda2| * (‖h‖ * ‖h‖) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul h0 h1 (abs_nonneg _) (norm_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ (|lam 1 - lam 0| * |p.lambda2| + 1) * ‖h‖ ^ 2 := by
          rw [sq]; nlinarith [mul_nonneg (norm_nonneg h) (norm_nonneg h)]
  have hd_lin : Differentiable ℝ (fun y ↦ tbControlLinOp y u) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 5)) u).comp tbControlLinOp).differentiable
  have hdF : DifferentiableAt ℝ (fun y ↦ tbDriftVF p y + tbControlLinOp y u) x :=
    ((contDiff_tbDriftVF p).differentiable one_ne_zero x).add (hd_lin x)
  have hdL : DifferentiableAt ℝ (fun y ↦ tbLagrangian w y (fun k ↦ u k)) x :=
    ((contDiff_tbLagrangian_prod w).comp (contDiff_id.prodMk contDiff_const)).differentiable
      one_ne_zero x
  have h1 : HasFDerivAt (fun y ↦ tbLagrangian w y (fun k ↦ u k))
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))
        (gradient (fun y ↦ tbLagrangian w y (fun k ↦ u k)) x)) x :=
    hdL.hasGradientAt.hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ ⟪lam, tbDriftVF p y + tbControlLinOp y u⟫_ℝ)
      ((innerSL ℝ lam).comp (fderiv ℝ (fun y ↦ tbDriftVF p y + tbControlLinOp y u) x)) x :=
    (innerSL ℝ lam).hasFDerivAt.comp x hdF.hasFDerivAt
  have h12 : HasFDerivAt (fun y ↦ tbHamiltonian p w y lam (fun k ↦ u k))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 5))
        (gradient (fun y ↦ tbLagrangian w y (fun k ↦ u k)) x)) +
        (innerSL ℝ lam).comp (fderiv ℝ (fun y ↦ tbDriftVF p y + tbControlLinOp y u) x)) x := by
    refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [tbHamiltonian_apply, tbControlledVF_def, tbControlLinOp_apply]
  have huniq := h12.unique hH_fderiv
  refine ext_inner_right ℝ fun dy ↦ ?_
  have hdy := congrArg (fun φ : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ ↦ φ dy) huniq
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, inner_add_left, add_comm] using hdy

private lemma tbHamiltonian_le_of_lp_min (p : TBParams) (w : CostWeights)
    (x lam : EuclideanSpace ℝ (Fin 5)) {u_star : Fin 9 → ℝ}
    {u_lp v_lp : EuclideanSpace ℝ (Fin 9)}
    (hu_eq : ∀ k, (u_lp : Fin 9 → ℝ) k = u_star k)
    (hpt : Dynamics.pontryaginHamiltonian (fun _ y w' ↦ tbDriftVF p y + tbControlLinOp y w')
      (fun _ y w' ↦ tbLagrangian w y (fun k ↦ w' k)) 0 x lam u_lp ≤
      Dynamics.pontryaginHamiltonian (fun _ y w' ↦ tbDriftVF p y + tbControlLinOp y w')
      (fun _ y w' ↦ tbLagrangian w y (fun k ↦ w' k)) 0 x lam v_lp) :
    tbHamiltonian p w x lam u_star ≤ tbHamiltonian p w x lam (fun k ↦ v_lp k) := by
  simp only [Dynamics.pontryaginHamiltonian_apply] at hpt
  have hl : tbHamiltonian p w x lam u_star =
      tbLagrangian w x (fun k ↦ u_lp k) +
        ⟪lam, tbDriftVF p x + tbControlLinOp x u_lp⟫_ℝ := by
    rw [tbHamiltonian_apply, tbControlledVF_def, tbControlLinOp_apply]
    simp only [hu_eq]
  have hr : tbHamiltonian p w x lam (fun k ↦ v_lp k) =
      tbLagrangian w x (fun k ↦ v_lp k) +
        ⟪lam, tbDriftVF p x + tbControlLinOp x v_lp⟫_ℝ := by
    rw [tbHamiltonian_apply, tbControlledVF_def, tbControlLinOp_apply]
  linarith

/-- **Pontryagin Maximum Principle necessity for `(3.1)`–`(3.5)`**: for any `p.Nonneg`, `B`,
`w`, `T ≥ 0`, `x₀ ∈ ODE.nonnegOrthant (Fin 5)`, and any admissible optimal pair `(x_star, u_star)`
minimizing `tbCostFunctional w T` over all `IsAdmissibleTBProcess p B T x₀`, there exists a unique
backward Carathéodory costate trajectory `lam : ℝ → EuclideanSpace ℝ (Fin 5)` solving
`dλ/dt = tbAdjointRHS p (x_star t) (u_star t) (lam t)` a.e. on `[0, T]` with terminal
transversality `lam T = 0`, satisfying pointwise Hamiltonian minimization
`tbHamiltonian p w (x_star t) (lam t) (u_star t) ≤ tbHamiltonian p w (x_star t) (lam t) v` for
all `v ∈ admissibleControlSet B` a.e., and hence matching the clamped optimal feedback
`u_star t = tbOptimalControl w B (x_star t) (lam t)` a.e. on `[0, T]`. -/
theorem pontryagin_tbOptimalControl_necessity (p : TBParams) (hp : p.Nonneg)
    (B : ControlBounds) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 5))
    {x_star : ℝ → EuclideanSpace ℝ (Fin 5)} {u_star : ℝ → Fin 9 → ℝ}
    (hadm : IsAdmissibleTBProcess p B T x₀ x_star u_star)
    (hopt : ∀ x u, IsAdmissibleTBProcess p B T x₀ x u →
      tbCostFunctional w T x_star u_star ≤ tbCostFunctional w T x u) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 5),
      AbsolutelyContinuousOnInterval lam 0 T ∧
      ContinuousOn lam (Icc 0 T) ∧
      lam T = 0 ∧
      (∀ t ∈ Icc 0 T,
        lam t = -∫ s in t..T, tbAdjointRHS p (x_star s) (u_star s) (lam s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt lam (tbAdjointRHS p (x_star t) (u_star t) (lam t)) t) ∧
      (∀ q : ℝ → EuclideanSpace ℝ (Fin 5), ContinuousOn q (Icc 0 T) →
        (∀ t ∈ Icc 0 T,
          q t = -∫ s in t..T, tbAdjointRHS p (x_star s) (u_star s) (q s)) →
        EqOn q lam (Icc 0 T)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ admissibleControlSet B,
        tbHamiltonian p w (x_star t) (lam t) (u_star t) ≤
          tbHamiltonian p w (x_star t) (lam t) v) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        u_star t = tbOptimalControl w B (x_star t) (lam t)) := by
  let U : Set (EuclideanSpace ℝ (Fin 9)) := {v | (fun k ↦ v k) ∈ admissibleControlSet B}
  have hU_conv : Convex ℝ U := fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦
    convex_admissibleControlSet B hv₁ hv₂ ha hb hab
  have hU_bdd : IsBounded U := by
    refine isBounded_iff_forall_norm_le.mpr ⟨∑ k : Fin 9, B.umax k, fun v hv ↦ ?_⟩
    rw [mem_ofPred_eq, mem_admissibleControlSet_iff] at hv
    rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun k _ ↦ B.nonneg k),
      EuclideanSpace.real_norm_sq_eq]
    calc ∑ k : Fin 9, (v k) ^ 2
      _ ≤ ∑ k : Fin 9, B.umax k ^ 2 := Finset.sum_le_sum fun k _ ↦
          pow_le_pow_left₀ (hv k).1 (hv k).2 2
      _ ≤ (∑ k : Fin 9, B.umax k) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ B.nonneg k
  let clampLp : (Fin 9 → ℝ) → EuclideanSpace ℝ (Fin 9) := fun v ↦
    WithLp.toLp 2 (fun k ↦ (Set.projIcc 0 (B.umax k) (B.nonneg k) (v k) : ℝ))
  have hclamp_cont : Continuous clampLp :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 9 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun k ↦ continuous_subtype_val.comp
        ((LipschitzWith.projIcc (B.nonneg k)).continuous.comp (continuous_apply k)))
  let u_lp : ℝ → EuclideanSpace ℝ (Fin 9) := fun t ↦ clampLp (u_star t)
  have hu_lp_meas : AEStronglyMeasurable u_lp (volume.restrict (Icc 0 T)) :=
    hclamp_cont.comp_aestronglyMeasurable hadm.1
  have hu_lp_adm : ODE.IsAdmissibleControlOn U 0 T u_lp :=
    ⟨hu_lp_meas.aemeasurable, fun t _ ↦ mem_admissibleControlSet_iff.mpr fun k ↦
      (Set.projIcc 0 (B.umax k) (B.nonneg k) _).property⟩
  have hu_lp_ae : (fun t k ↦ u_lp t k) =ᵐ[volume.restrict (Icc 0 T)] u_star := by
    filter_upwards [hadm.2.1] with t ht
    ext k
    exact congrArg Subtype.val
      (Set.projIcc_of_mem (B.nonneg k) ((mem_admissibleControlSet_iff.mp ht) k))
  let L : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 9) → ℝ :=
    fun z ↦ tbLagrangian w z.1 (fun k ↦ z.2 k)
  have hL_c1 : ContDiff ℝ 1 L := contDiff_tbLagrangian_prod w
  have hL_conv : ∀ x, ConvexOn ℝ U (fun v ↦ L (x, v)) := fun x ↦ by
    refine ⟨hU_conv, fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_⟩
    exact (convexOn_tbLagrangian w B x).2 hv₁ hv₂ ha hb hab
  have hx_star_sol : ∀ t ∈ Icc 0 T, x_star t = x₀ +
      ∫ s in (0 : ℝ)..t, (tbDriftVF p (x_star s) + tbControlLinOp (x_star s) (u_lp s)) := by
    intro t ht
    have heq := hadm.2.2.2.2.2 t ht
    rw [heq]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_lp_ae] with s hsu hs
    have hsk : ∀ k, (u_lp s).ofLp k = u_star s k := fun k ↦ congrFun (hsu (hsub hs)) k
    rw [tbControlledVF_def, tbControlLinOp_apply]
    simp only [hsk]
  have hopt_lp : ∀ (x : ℝ → EuclideanSpace ℝ (Fin 5)) (u : ℝ → EuclideanSpace ℝ (Fin 9)),
      ODE.IsAdmissibleControlOn U 0 T u → ContinuousOn x (Icc 0 T) →
      (∀ t ∈ Icc 0 T,
        x t = x₀ + ∫ s in (0 : ℝ)..t, (tbDriftVF p (x s) + tbControlLinOp (x s) (u s))) →
      (∫ t in (0 : ℝ)..T, L (x_star t, u_lp t)) ≤ ∫ t in (0 : ℝ)..T, L (x t, u t) := by
    intro x u hu hx_cont hx_sol
    have hx0 : x 0 = x₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hx_sol 0 (left_mem_Icc.mpr hT)
    have hu_meas : AEStronglyMeasurable (fun t k ↦ u t k) (volume.restrict (Icc 0 T)) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 9 ↦ ℝ)).continuous.comp_aestronglyMeasurable
        hu.aestronglyMeasurable
    have hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 T), (fun k ↦ u t k) ∈ admissibleControlSet B :=
      Eventually.mono (ae_restrict_mem measurableSet_Icc) fun t ht ↦ hu.2 t ht
    have hx_eq : ∀ t ∈ Icc 0 T,
        x t = x 0 + ∫ s in (0 : ℝ)..t, tbControlledVF p (fun k ↦ u s k) (x s) := by
      intro t ht
      rw [hx0, hx_sol t ht]
      congr 1
      refine intervalIntegral.integral_congr (fun s _ ↦ ?_)
      rw [tbControlledVF_def, tbControlLinOp_apply]
    have hx_nn := tbControlledVF_mem_nonnegOrthant hp hT hu_meas hu_mem hx_cont (hx0 ▸ hx₀) hx_eq
    have hadm_xu : IsAdmissibleTBProcess p B T x₀ x (fun t k ↦ u t k) :=
      ⟨hu_meas, hu_mem, hx_cont, hx0, hx_nn, fun t ht ↦ hx0 ▸ hx_eq t ht⟩
    have hcost := hopt x (fun t k ↦ u t k) hadm_xu
    rw [tbCostFunctional_apply, tbCostFunctional_apply] at hcost
    have hstar_eq : (∫ t in (0 : ℝ)..T, L (x_star t, u_lp t)) =
        ∫ t in (0 : ℝ)..T, tbLagrangian w (x_star t) (u_star t) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hT]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_lp_ae] with t ht htm
      dsimp only [L]
      rw [ht (Ioc_subset_Icc_self htm)]
    simpa only [hstar_eq] using hcost
  obtain ⟨lam, hlam_ac, hlam_T, hlam_sol, hlam_deriv, hlam_uniq, -, hmin⟩ :=
    ODE.pontryagin_controlAffine_freeEndpoint hT hU_conv hU_bdd (contDiff_tbDriftVF p)
      tbControlLinOp.contDiff hL_c1 hL_conv hu_lp_adm hadm.2.2.1 hx_star_sol hopt_lp
  have h_ae_sub (q : ℝ → EuclideanSpace ℝ (Fin 5)) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ s in t..T, ((fderiv ℝ (fun y ↦ tbDriftVF p y + tbControlLinOp y (u_lp s))
          (x_star s)).adjoint (q s) +
        gradient (fun y ↦ L (y, u_lp s)) (x_star s))) =
      -∫ s in t..T, tbAdjointRHS p (x_star s) (u_star s) (q s) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.2]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_lp_ae] with s hs_eq hs
    have hs_Icc : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
    rw [tbHamiltonian_adjoint_grad_eq, hs_eq hs_Icc]
  refine ⟨lam, hlam_ac, uIcc_of_le hT ▸ hlam_ac.continuousOn, hlam_T, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hlam_sol t ht, h_ae_sub lam t ht]
  · filter_upwards [hlam_deriv, hu_lp_ae, ae_restrict_mem measurableSet_Icc] with t hdt htu _
    have hid := tbHamiltonian_adjoint_grad_eq p w (x_star t) (lam t) (u_lp t)
    have hneg : -((fderiv ℝ (fun y ↦ tbDriftVF p y + tbControlLinOp y (u_lp t))
        (x_star t)).adjoint (lam t)) -
        gradient (fun y ↦ L (y, u_lp t)) (x_star t) =
        tbAdjointRHS p (x_star t) (u_star t) (lam t) := by
      have h1 := congrArg Neg.neg hid
      dsimp only [L] at hdt ⊢
      rw [neg_add_rev, neg_neg] at h1
      rw [← htu, ← h1]; abel
    rwa [hneg] at hdt
  · intro q hq_cont hq_eq t ht
    refine hlam_uniq q hq_cont (fun s hs ↦ ?_) ht
    rw [hq_eq s hs, h_ae_sub q s hs]
  · filter_upwards [hmin, hu_lp_ae] with t hmin_t htu_lp v hv
    exact tbHamiltonian_le_of_lp_min p w (x_star t) (lam t) (fun k ↦ congrFun htu_lp k)
      (hmin_t (WithLp.toLp 2 v) hv)
  · filter_upwards [hmin, hadm.2.1, hu_lp_ae] with t hmin_t htu htu_lp
    exact (tbHamiltonian_le_iff_eq_tbOptimalControl p w B (x_star t) (lam t) htu).mp
      fun v hv ↦ tbHamiltonian_le_of_lp_min p w (x_star t) (lam t) (fun k ↦ congrFun htu_lp k)
        (hmin_t (WithLp.toLp 2 v) hv)

private lemma continuousOn_tbControlledVF_comp (p : TBParams) {s : Set ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → Fin 9 → ℝ}
    (hx : ContinuousOn x s) (hu : ContinuousOn u s) :
    ContinuousOn (fun t ↦ tbControlledVF p (u t) (x t)) s := by
  have hdrift : ContinuousOn (fun t ↦ tbDriftVF p (x t)) s :=
    (contDiff_tbDriftVF p).continuous.comp_continuousOn hx
  have hctrl : ContinuousOn (fun t ↦ ∑ k : Fin 9, u t k • tbControlDirections k (x t)) s := by
    have hterm (k : Fin 9) : ContinuousOn (fun t ↦ u t k • tbControlDirections k (x t)) s := by
      have hu_k : ContinuousOn (fun t ↦ u t k) s := (continuous_apply k).comp_continuousOn hu
      have hd_k : ContinuousOn (fun t ↦ tbControlDirections k (x t)) s := by
        have hlin_k : (fun t ↦ tbControlDirections k (x t)) = fun t ↦ tbControlDirLin k (x t) := by
          ext t i; rw [tbControlDirLin_apply]
        rw [hlin_k]
        exact (tbControlDirLin k).continuous.comp_continuousOn hx
      exact hu_k.smul hd_k
    have hsum : ∀ F : Finset (Fin 9),
        ContinuousOn (fun t ↦ ∑ k ∈ F, u t k • tbControlDirections k (x t)) s := by
      intro F
      induction F using Finset.induction with
      | empty => simp only [Finset.sum_empty]; exact continuousOn_const
      | insert a s' ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hterm a).add ih
    exact hsum Finset.univ
  simp only [tbControlledVF_def]
  exact ContinuousOn.add hdrift hctrl

private lemma continuousOn_tbAdjointRHS_comp (p : TBParams) {s : Set ℝ}
    {x lam : ℝ → EuclideanSpace ℝ (Fin 5)} {u : ℝ → Fin 9 → ℝ}
    (hx : ContinuousOn x s) (hlam : ContinuousOn lam s) (hu : ContinuousOn u s) :
    ContinuousOn (fun t ↦ tbAdjointRHS p (x t) (u t) (lam t)) s := by
  have hx_c (i : Fin 5) : ContinuousOn (fun t ↦ x t i) s :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hx
  have hlam_c (i : Fin 5) : ContinuousOn (fun t ↦ lam t i) s :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn hlam
  have hu_c (k : Fin 9) : ContinuousOn (fun t ↦ u t k) s :=
    (continuous_apply k).comp_continuousOn hu
  have hpi : ContinuousOn (fun t i ↦ tbAdjointRHS p (x t) (u t) (lam t) i) s := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact (((hlam_c 0).mul ((continuousOn_const.add continuousOn_const).add
        (continuousOn_const.mul (hx_c 1)))).sub
        (((hlam_c 1).mul continuousOn_const).mul (hx_c 1))).sub
        ((hlam_c 2).mul continuousOn_const)
    · exact (((((continuousOn_const.sub (((hlam_c 0).mul continuousOn_const).mul (hx_c 0))).add
        (((hlam_c 1).mul continuousOn_const).mul (hx_c 0))).sub
        ((hlam_c 1).mul ((((continuousOn_const.add (hu_c 0)).add (hu_c 3)).add (hu_c 6)).add
          continuousOn_const))).add ((hlam_c 2).mul continuousOn_const))).neg
    · exact (((continuousOn_const.sub ((hlam_c 2).mul
        (((((continuousOn_const.add (hu_c 1)).add (hu_c 4)).add (hu_c 7)).add
          continuousOn_const).add continuousOn_const))).add
        ((hlam_c 3).mul continuousOn_const))).neg
    · exact ((((continuousOn_const.sub ((hlam_c 3).mul
        ((((((continuousOn_const.add continuousOn_const).add (hu_c 2)).add (hu_c 5)).add
          (hu_c 8)).add continuousOn_const)))).add
        ((hlam_c 2).mul continuousOn_const)).add ((hlam_c 4).mul continuousOn_const))).neg
    · exact ((hlam_c 4).mul continuousOn_const).sub ((hlam_c 2).mul continuousOn_const)
  have heq : (fun t ↦ tbAdjointRHS p (x t) (u t) (lam t)) =
      fun t ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm
        (fun i ↦ tbAdjointRHS p (x t) (u t) (lam t) i) := by
    ext t i; rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.continuous.comp_continuousOn hpi

private lemma hasDerivAt_of_eq_add_intervalIntegral {T : ℝ}
    {y g : ℝ → EuclideanSpace ℝ (Fin 5)} {y₀ : EuclideanSpace ℝ (Fin 5)}
    (hg : ContinuousOn g (Icc 0 T))
    (hy : ∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Ioo 0 T, HasDerivAt y (g t) t := fun t ht ↦ by
  have hint : IntervalIntegrable g volume 0 t :=
    (hg.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
  have hsmf : StronglyMeasurableAtFilter g (𝓝 t) volume :=
    (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hcont_at : ContinuousAt g t := hg.continuousAt (Icc_mem_nhds ht.1 ht.2)
  exact ((intervalIntegral.integral_hasDerivAt_right hint hsmf hcont_at).const_add y₀
    ).congr_of_eventuallyEq (Eventually.mono (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ hy s hs)

/-- **Full Pontryagin optimality system (Theorem 4 + Section 3.2 PMP necessity and feedback
characterization)**: whenever `p.Nonneg`, `0 ≤ T`, and `x₀ ∈ ODE.nonnegOrthant (Fin 5)`, there
exist an optimal admissible pair `(x_star, u_star)` with `u_star` continuous on `[0, T]` and an
adjoint costate trajectory `lam` such that:
1. `(x_star, u_star)` is an `IsAdmissibleTBProcess` minimizing `tbCostFunctional w T` over all
   admissible processes and satisfies `x_star'(t) = tbControlledVF p (u_star t) (x_star t)`
   classically for all `t ∈ (0, T)`;
2. `lam` satisfies `IsTBAdjointSolution p T x_star u_star lam` (continuous on `[0, T]`, classical
   `HasDerivAt` solution to `(3.18)`–`(3.22)` at every `t ∈ (0, T)`, and `lam T = 0`);
3. for every `t ∈ [0, T]`, `u_star t = tbOptimalControl w B (x_star t) (lam t)` and minimizes
   `v ↦ tbHamiltonian p w (x_star t) (lam t) v` over `admissibleControlSet B`. -/
theorem exists_tbOptimalControl_with_adjoint (p : TBParams) (hp : p.Nonneg)
    (B : ControlBounds) (w : CostWeights) {T : ℝ} (hT : 0 ≤ T)
    {x₀ : EuclideanSpace ℝ (Fin 5)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 5)) :
    ∃ (x_star : ℝ → EuclideanSpace ℝ (Fin 5)) (u_star : ℝ → Fin 9 → ℝ)
      (lam : ℝ → EuclideanSpace ℝ (Fin 5)),
      IsAdmissibleTBProcess p B T x₀ x_star u_star ∧
      ContinuousOn u_star (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, u_star t ∈ admissibleControlSet B) ∧
      AbsolutelyContinuousOnInterval x_star 0 T ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x_star (tbControlledVF p (u_star t) (x_star t)) t) ∧
      IsTBAdjointSolution p T x_star u_star lam ∧
      (∀ t ∈ Icc 0 T, u_star t = tbOptimalControl w B (x_star t) (lam t)) ∧
      (∀ t ∈ Icc 0 T, ∀ v ∈ admissibleControlSet B,
        tbHamiltonian p w (x_star t) (lam t) (u_star t) ≤
          tbHamiltonian p w (x_star t) (lam t) v) ∧
      (∀ x u, IsAdmissibleTBProcess p B T x₀ x u →
        tbCostFunctional w T x_star u_star ≤ tbCostFunctional w T x u) := by
  obtain ⟨x_star, u0, hadm0, -, hx_ac, -, hopt0⟩ :=
    exists_tbOptimalControl p hp B w hT hx₀
  obtain ⟨lam, -, hlam_cont, hlam_T, hlam_int, -, -, -, hu0_ae⟩ :=
    pontryagin_tbOptimalControl_necessity p hp B w hT hx₀ hadm0 hopt0
  let u_star : ℝ → Fin 9 → ℝ := fun t ↦ tbOptimalControl w B (x_star t) (lam t)
  have hu_cont : ContinuousOn u_star (Icc 0 T) := by
    refine continuousOn_pi.mpr fun k ↦ ?_
    have hlam_k : ContinuousOn (fun t ↦ lam t (tbControlTargetComp k)) (Icc 0 T) :=
      (EuclideanSpace.proj (tbControlTargetComp k)).continuous.comp_continuousOn hlam_cont
    have hx_k : ContinuousOn (fun t ↦ x_star t (tbControlTargetComp k)) (Icc 0 T) :=
      (EuclideanSpace.proj (tbControlTargetComp k)).continuous.comp_continuousOn hadm0.2.2.1
    have hraw : ContinuousOn (fun t ↦ lam t (tbControlTargetComp k) *
        x_star t (tbControlTargetComp k) / (2 * w.weightAt k)) (Icc 0 T) :=
      (hlam_k.mul hx_k).div_const (2 * w.weightAt k)
    exact continuous_min.comp_continuousOn
      ((continuous_max.comp_continuousOn (hraw.prodMk continuousOn_const)).prodMk
        continuousOn_const)
  have hu_mem : ∀ t, u_star t ∈ admissibleControlSet B := fun t ↦
    tbOptimalControl_mem_admissibleControlSet w B (x_star t) (lam t)
  have hu_meas : AEStronglyMeasurable u_star (volume.restrict (Icc 0 T)) :=
    hu_cont.aestronglyMeasurable measurableSet_Icc
  have hu_ae : u_star =ᵐ[volume.restrict (Icc 0 T)] u0 := EventuallyEq.symm hu0_ae
  have hx_eq : ∀ t ∈ Icc 0 T, x_star t = x₀ +
      ∫ s in (0 : ℝ)..t, tbControlledVF p (u_star s) (x_star s) := by
    intro t ht
    rw [hadm0.2.2.2.2.2 t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le ht.1]
    have hsub : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae] with s hsu hs
    rw [hsu (hsub hs)]
  have hadm_star : IsAdmissibleTBProcess p B T x₀ x_star u_star :=
    ⟨hu_meas, Eventually.of_forall hu_mem, hadm0.2.2.1, hadm0.2.2.2.1, hadm0.2.2.2.2.1, hx_eq⟩
  have hvf_cont : ContinuousOn (fun s ↦ tbControlledVF p (u_star s) (x_star s)) (Icc 0 T) :=
    continuousOn_tbControlledVF_comp p hadm0.2.2.1 hu_cont
  have hx_deriv_Ioo := hasDerivAt_of_eq_add_intervalIntegral hvf_cont hx_eq
  have hrh_cont : ContinuousOn (fun s ↦ tbAdjointRHS p (x_star s) (u_star s) (lam s)) (Icc 0 T) :=
    continuousOn_tbAdjointRHS_comp p hadm0.2.2.1 hlam_cont hu_cont
  have hlam_eq_fwd : ∀ t ∈ Icc 0 T,
      lam t = lam 0 + ∫ s in (0 : ℝ)..t, tbAdjointRHS p (x_star s) (u_star s) (lam s) := by
    intro t ht
    have hsub_int (a b : ℝ) (hab : a ≤ b) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
        (∫ s in a..b, tbAdjointRHS p (x_star s) (u_star s) (lam s)) =
        ∫ s in a..b, tbAdjointRHS p (x_star s) (u0 s) (lam s) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hab]
      have hsub : Ioc a b ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2)
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae] with s hsu hs
      rw [hsu (hsub hs)]
    have hlam0 := hlam_int 0 (left_mem_Icc.mpr hT)
    have hlamt := hlam_int t ht
    rw [← hsub_int 0 T hT (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT)] at hlam0
    rw [← hsub_int t T ht.2 ht (right_mem_Icc.mpr hT)] at hlamt
    have hi0t : IntervalIntegrable (fun s ↦ tbAdjointRHS p (x_star s) (u_star s) (lam s))
        volume 0 t :=
      (hrh_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hitT : IntervalIntegrable (fun s ↦ tbAdjointRHS p (x_star s) (u_star s) (lam s))
        volume t T :=
      (hrh_cont.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi0t hitT
    rw [hlamt, hlam0]; abel_nf; rw [← hsplit]; abel
  have hlam_deriv_Ioo := hasDerivAt_of_eq_add_intervalIntegral hrh_cont hlam_eq_fwd
  have hcost_eq : tbCostFunctional w T x_star u_star = tbCostFunctional w T x_star u0 := by
    rw [tbCostFunctional_apply, tbCostFunctional_apply]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hT]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae] with s hsu hs
    rw [hsu (Ioc_subset_Icc_self hs)]
  refine ⟨x_star, u_star, lam, hadm_star, hu_cont, fun t _ ↦ hu_mem t, hx_ac, hx_deriv_Ioo,
    ⟨hlam_cont, hlam_deriv_Ioo, hlam_T⟩, fun t _ ↦ rfl,
    fun t _ v hv ↦ tbHamiltonian_tbOptimalControl_le p w B (x_star t) (lam t) hv,
    fun x u hadm ↦ hcost_eq ▸ hopt0 x u hadm⟩

end PontryaginNecessity

attribute [nolint defsWithUnderscore]
  tbHamiltonian tbAdjointRHS IsTBAdjointSolution tbControlTargetComp tbOptimalControl
  tbAggregateTPT tbAggregateMN tbAggregateD

end Papers.arxiv_2405_16500
