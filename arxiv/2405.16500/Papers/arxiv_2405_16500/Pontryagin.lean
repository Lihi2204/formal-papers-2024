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

public import Papers.arxiv_2405_16500.Defs
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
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
3. **Aggregate single and multiple intervention strategies & cost specializations**:
   `tbAggregateTPT`, `tbAggregateMN`, `tbAggregateD`, and specializations of `tbCostFunctional`
   to zero intervention and TPT-only intervention.

## Main declarations

- `tbHamiltonian`, `tbHamiltonian_eq_expanded`, `tbHamiltonian_eq_zero_add_sum`
- `tbAdjointRHS`, `IsTBAdjointSolution`, `hasDerivAt_tbHamiltonian_coord0`–`coord4`,
  `tbHamiltonian_sub_state`
- `tbControlTargetComp`, `tbOptimalControl`, `tbOptimalControl_0`–`tbOptimalControl_8`,
  `tbOptimalControl_mem_admissibleControlSet`, `hasDerivAt_tbHamiltonian_control`,
  `tbHamiltonian_tbOptimalControl_le`, `tbHamiltonian_le_iff_eq_tbOptimalControl`
- `tbAggregateTPT`, `tbAggregateMN`, `tbAggregateD`, `tbCostFunctional_zero_control`,
  `tbCostFunctional_tpt_only`

## Source correspondence

- Section 3.2 (`H`, `λ_c`, `(3.13)`–`(3.22)`, `∂H/∂u_i = 0`, `μ_{1T}^*`–`μ_{3D}^*`):
  `tbHamiltonian`, `tbAdjointRHS`, `IsTBAdjointSolution`, `hasDerivAt_tbHamiltonian_coord0`–
  `coord4`, `hasDerivAt_tbHamiltonian_control`, `tbOptimalControl`,
  `tbHamiltonian_le_iff_eq_tbOptimalControl`.
- Section 3.3 (`μ_T^*`, `μ_T^* + μ_M^*`, `μ_T^* + μ_M^* + μ_D^*`): `tbAggregateTPT`,
  `tbAggregateMN`, `tbAggregateD`.
- Section 5 (`(5.2)`–`(5.3)`): `tbCostFunctional_zero_control`, `tbCostFunctional_tpt_only`.
-/

@[expose] public section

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
noncomputable def tbHamiltonian (p : TBParams) (w : CostWeights)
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
@[simp, grind =]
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
  rw [tbHamiltonian_apply, tbLagrangian_apply, PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, tbControlledVF_apply_0, tbControlledVF_apply_1,
    tbControlledVF_apply_2, tbControlledVF_apply_3, tbControlledVF_apply_4]
  ring

/-- Right-hand side of the five Pontryagin adjoint (costate) ODEs `dλ_i/dt = -∂H/∂x_i` for
`(U, T_l, T_d, T_t, R)` at indices `0, 1, 2, 3, 4` (with the repaired `+ lam 2 * p.lambda6` term
in the `T_t` adjoint equation). -/
def tbAdjointRHS (p : TBParams) (x : EuclideanSpace ℝ (Fin 5)) (u : Fin 9 → ℝ)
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
def IsTBAdjointSolution (p : TBParams) (T : ℝ)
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
@[simp, grind =]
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
  rw [tbHamiltonian_eq_expanded, tbHamiltonian_eq_expanded, PiLp.inner_apply, Fin.sum_univ_five]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, tbAdjointRHS_apply_0,
    tbAdjointRHS_apply_1, tbAdjointRHS_apply_2, tbAdjointRHS_apply_3, tbAdjointRHS_apply_4]
  ring

end HamiltonianAndAdjoint

/-! ## §3.2–3.3 Control Separation, Stationarity, and Clamped Optimal Controls -/

section ControlCharacterization

/-- Target infected compartment index (`1` for `T_l`, `2` for `T_d`, `3` for `T_t`) acted upon by
control channel `k : Fin 9`. -/
def tbControlTargetComp (k : Fin 9) : Fin 5 :=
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
  rw [tbHamiltonian_eq_expanded, tbHamiltonian_eq_expanded, sum_fin9]
  simp only [Pi.zero_apply, CostWeights.weightAt_0, CostWeights.weightAt_1, CostWeights.weightAt_2,
    CostWeights.weightAt_3, CostWeights.weightAt_4, CostWeights.weightAt_5,
    CostWeights.weightAt_6, CostWeights.weightAt_7, CostWeights.weightAt_8,
    tbControlTargetComp_0, tbControlTargetComp_1, tbControlTargetComp_2,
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
noncomputable def tbOptimalControl (w : CostWeights) (B : ControlBounds)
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
  simp [tbOptimalControl_def]

/-- Optimal TPT control on `T_d` (`μ_{2T}^*`). -/
@[simp] theorem tbOptimalControl_1 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 1 = min (max (lam 2 * x 2 / (2 * w.A1)) 0) (B.umax 1) := by
  simp [tbOptimalControl_def]

/-- Optimal TPT control on `T_t` (`μ_{3T}^*`). -/
@[simp] theorem tbOptimalControl_2 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 2 = min (max (lam 3 * x 3 / (2 * w.A1)) 0) (B.umax 2) := by
  simp [tbOptimalControl_def]

/-- Optimal malnutrition control on `T_l` (`μ_{1M}^*`). -/
@[simp] theorem tbOptimalControl_3 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 3 = min (max (lam 1 * x 1 / (2 * w.A2)) 0) (B.umax 3) := by
  simp [tbOptimalControl_def]

/-- Optimal malnutrition control on `T_d` (`μ_{2M}^*`). -/
@[simp] theorem tbOptimalControl_4 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 4 = min (max (lam 2 * x 2 / (2 * w.A2)) 0) (B.umax 4) := by
  simp [tbOptimalControl_def]

/-- Optimal malnutrition control on `T_t` (`μ_{3M}^*`). -/
@[simp] theorem tbOptimalControl_5 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 5 = min (max (lam 3 * x 3 / (2 * w.A2)) 0) (B.umax 5) := by
  simp [tbOptimalControl_def]

/-- Optimal diabetes control on `T_l` (`μ_{1D}^*`). -/
@[simp] theorem tbOptimalControl_6 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 6 = min (max (lam 1 * x 1 / (2 * w.A3)) 0) (B.umax 6) := by
  simp [tbOptimalControl_def]

/-- Optimal diabetes control on `T_d` (`μ_{2D}^*`). -/
@[simp] theorem tbOptimalControl_7 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 7 = min (max (lam 2 * x 2 / (2 * w.A3)) 0) (B.umax 7) := by
  simp [tbOptimalControl_def]

/-- Optimal diabetes control on `T_t` (`μ_{3D}^*`). -/
@[simp] theorem tbOptimalControl_8 (w : CostWeights) (B : ControlBounds)
    (x lam : EuclideanSpace ℝ (Fin 5)) :
    tbOptimalControl w B x lam 8 = min (max (lam 3 * x 3 / (2 * w.A3)) 0) (B.umax 8) := by
  simp [tbOptimalControl_def]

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
def tbAggregateTPT (u : Fin 9 → ℝ) : ℝ := u 0 + u 1 + u 2

/-- Defining equality for `tbAggregateTPT`. -/
theorem tbAggregateTPT_def (u : Fin 9 → ℝ) : tbAggregateTPT u = u 0 + u 1 + u 2 := rfl

/-- Aggregate malnutrition intervention effort `μ_M = μ_{1M} + μ_{2M} + μ_{3M}`. -/
def tbAggregateMN (u : Fin 9 → ℝ) : ℝ := u 3 + u 4 + u 5

/-- Defining equality for `tbAggregateMN`. -/
theorem tbAggregateMN_def (u : Fin 9 → ℝ) : tbAggregateMN u = u 3 + u 4 + u 5 := rfl

/-- Aggregate diabetes intervention effort `μ_D = μ_{1D} + μ_{2D} + μ_{3D}`. -/
def tbAggregateD (u : Fin 9 → ℝ) : ℝ := u 6 + u 7 + u 8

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
  simp [tbAggregateTPT_def]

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
  simp [tbAggregateTPT_def, tbAggregateMN_def]; ring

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
  simp [tbAggregateTPT_def, tbAggregateMN_def, tbAggregateD_def]; ring

/-- Cost functional under zero control reduces to the pure disease-prevalence integral
`∫ t in 0..T, (x t 1 + x t 2 + x t 3)`. -/
theorem tbCostFunctional_zero_control (w : CostWeights) (T : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 5)) :
    tbCostFunctional w T x 0 = ∫ t in (0 : ℝ)..T, (x t 1 + x t 2 + x t 3) := by
  simp [tbCostFunctional_apply, tbLagrangian_apply]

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

end Papers.arxiv_2405_16500
