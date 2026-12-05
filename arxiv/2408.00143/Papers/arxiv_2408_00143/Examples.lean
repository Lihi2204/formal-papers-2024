module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargav Karamched, Jack Schmidt, David
   Murrugarra, "Observability of complex systems via conserved quantities", arXiv:2408.00143v2,
   https://arxiv.org/abs/2408.00143v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00143.Basic
public import Papers.arxiv_2408_00143.SIRModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worked Case Studies: Linear System and Lotka–Volterra Predator–Prey Dynamics

This module formalizes the two worked examples from Bhargav Karamched, Jack Schmidt, and David
Murrugarra, *"Observability of complex systems via conserved quantities"* (`arXiv:2408.00143`,
Appendices A and B), verified under standard Lean axioms:

1. **Two-variable linear system (Appendix A)**:
   - Explicit global trajectory family `toySol` for the linear vector field `toyField`, initial
     condition verification, and uniqueness of forward-time trajectories.
   - Explicit observability contrast: state coordinate `R` (`x 0`) is unobservable on `Set.univ`
     (`not_isObservableOn_toy_R`), whereas `S` (`x 1`) is observable on `Set.univ` for `a ≠ 0`
     (`isObservableOn_toy_S`) with explicit initial-state recovery (`toy_recover_from_S`).
   - Algebraic Kalman observability matrices `toyObsMatrixR` (determinant `0`) and `toyObsMatrixS`
     (determinant `a`, invertible for `a ≠ 0`).
   - Conservation of `toyConserved x = x 0 + x 1`, the reduced vector field `toyReducedField`,
     source-node reversal in the inference digraph (`isSourceNode_toyField_iff` vs.
     `isSourceNode_toyReducedField_iff`), observability of `R` on each conserved level set
     (`isObservableOn_toy_R_on_levelSet`), and complete classification of continuous conserved
     quantities (`toy_conserved_classification`).
2. **Lotka–Volterra predator–prey system (Appendix B)**:
   - The predator–prey vector field `lvField`, explicit initial-state recovery formulas away from
     the coordinate axes (`lv_recover_m0_of_r`, `lv_recover_r0_of_m`), and explicit global
     boundary trajectories along the `m`-axis (`lvRAxisSol`) and `r`-axis (`lvMAxisSol`) showing
     failure of global observability at zero population (`lv_degenerate_r_axis`,
     `lv_degenerate_m_axis`).
   - Linearization around the positive coexistence equilibrium `lvEquilibrium` with Jacobian
     `lvJacobianEq`, exact quadratic remainder identities (`lvField_sub_linearization_fst`,
     `lvField_sub_linearization_snd`), and full-rank Kalman observability matrices
     `lvObsMatrixR` and `lvObsMatrixM`.
   - Completeness of the inference digraph (`lv_inferenceDigraph_complete`, no source nodes),
     constancy of the logarithmic conserved quantity `lvConserved` along positive trajectories
     (`lvConserved_const_along_pos_traj`), and strict global maximization of `lvConserved` at the
     coexistence equilibrium (`lvConserved_le_equilibrium`, `lvConserved_lt_equilibrium_of_ne`).

## Source correspondence

Compiled source `revision.tex` (`arXiv:2408.00143`):
- Appendix A (`\label{toy-example}`, Eqs. `\ref{eq:toy}` and `\ref{eq:red_toy}`):
  `toyField`, `toySol`, `toySol_unique`, `not_isObservableOn_toy_R`, `isObservableOn_toy_S`,
  `toy_recover_from_S`, `toyObsMatrixR`, `toyObsMatrixS`, `toyConserved`, `toyReducedField`,
  `isSourceNode_toyField_iff`, `isSourceNode_toyReducedField_iff`,
  `isObservableOn_toy_R_on_levelSet`, `toy_conserved_classification`.
- Appendix B (`\label{not-useful}`, Eq. `\ref{eq:useless}`):
  `lvField`, `lv_recover_m0_of_r`, `lv_degenerate_r_axis`, `lv_recover_r0_of_m`,
  `lv_degenerate_m_axis`, `lvEquilibrium`, `lvJacobianEq`, `lvField_sub_linearization_fst`,
  `lvField_sub_linearization_snd`, `lvObsMatrixR`, `lvObsMatrixM`,
  `lv_inferenceDigraph_complete`, `lvConserved`, `lvConserved_const_along_pos_traj`,
  `lvConserved_le_equilibrium`, `lvConserved_lt_equilibrium_of_ne`.

## Formalization notes

See `README.md#formalization-notes` (§4) and `section ErrataCounterexamples`: in Appendix B
(line 622), the Lotka–Volterra conserved quantity `h(r, m) = R ln m + M ln r - Dm - Br` attains
its strict global maximum at `(M / B, R / D)`, so non-equilibrium trajectories satisfy
`C < h(M / B, R / D)` rather than `C > h(M / B, R / D)`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2408_00143

/-! ### Internal Calculus Helpers -/

section Helpers

/-- Coordinatewise characterization of `HasDerivAt` for curves into `Fin n → ℝ`. -/
private theorem hasDerivAt_pi_iff {n : ℕ} {f : ℝ → Fin n → ℝ} {f' : Fin n → ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  have hpi :
      ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i)) =
        ContinuousLinearMap.toSpanSingleton ℝ f' := by
    ext
    simp
  rw [hasDerivAt_iff_hasFDerivAt, ← hpi, hasFDerivAt_pi]
  exact forall_congr' fun _ ↦ hasDerivAt_iff_hasFDerivAt.symm

/-- If a real-valued function `φ` has derivative `0` at every point of `[0, t]` (`0 < t`), then
`φ t = φ 0`. -/
private theorem eq_zero_of_hasDerivAt_Icc_zero (φ : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (hderiv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt φ 0 s) :
    φ t = φ 0 := by
  have hdiffOn : DifferentiableOn ℝ φ (Icc (0 : ℝ) t) :=
    fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt
  refine (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero hdiffOn
    (fun s hs ↦ ?_) (right_mem_Icc.mpr (le_of_lt ht)) (left_mem_Icc.mpr (le_of_lt ht))
  rw [(hderiv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc ht s hs)]
  simp

/-- Derivative of `s ↦ c * Real.exp (k * s)` at `s` is `k * (c * Real.exp (k * s))`. -/
private theorem hasDerivAt_const_mul_exp_mul (c k s : ℝ) :
    HasDerivAt (fun r ↦ c * Real.exp (k * r)) (k * (c * Real.exp (k * s))) s := by
  have hlin : HasDerivAt (fun r ↦ k * r) k s := by
    simpa using (hasDerivAt_id s).const_mul k
  have hexp : HasDerivAt (fun r ↦ Real.exp (k * r)) (Real.exp (k * s) * k) s :=
    (Real.hasDerivAt_exp (k * s)).comp s hlin
  convert hexp.const_mul c using 1
  ring

end Helpers

/-! ### Appendix A: Two-Variable Linear System -/

section ToyLinearSystem

/-- The two-variable linear vector field `f(R, S) = (a * R, -a * R)`. -/
def toyField (a : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![a * x 0, -a * x 0]

@[simp]
theorem toyField_zero (a : ℝ) (x : Fin 2 → ℝ) :
    toyField a x 0 = a * x 0 :=
  rfl

@[simp]
theorem toyField_one (a : ℝ) (x : Fin 2 → ℝ) :
    toyField a x 1 = -a * x 0 :=
  rfl

/-- Explicit solution trajectory `t ↦ (R₀ e^{a t}, S₀ + R₀ - R₀ e^{a t})` of `toyField a`. -/
noncomputable def toySol (a : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![x₀ 0 * Real.exp (a * t), x₀ 1 + x₀ 0 - x₀ 0 * Real.exp (a * t)]

@[simp]
theorem toySol_zero (a : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    toySol a x₀ t 0 = x₀ 0 * Real.exp (a * t) :=
  rfl

@[simp]
theorem toySol_one (a : ℝ) (x₀ : Fin 2 → ℝ) (t : ℝ) :
    toySol a x₀ t 1 = x₀ 1 + x₀ 0 - x₀ 0 * Real.exp (a * t) :=
  rfl

/-- At `t = 0`, `toySol a x₀` equals the initial state `x₀`. -/
@[simp]
theorem toySol_init (a : ℝ) (x₀ : Fin 2 → ℝ) :
    toySol a x₀ 0 = x₀ := by
  ext i
  fin_cases i <;> simp

/-- `toySol a x₀` is a global trajectory of `toyField a` for every parameter `a` and initial
state `x₀`. -/
theorem toySol_isGlobalTrajectory (a : ℝ) (x₀ : Fin 2 → ℝ) :
    IsGlobalTrajectory (toyField a) (toySol a x₀) := by
  intro t
  rw [hasDerivAt_pi_iff]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, toySol_zero, toyField_zero]
    exact hasDerivAt_const_mul_exp_mul (x₀ 0) a t
  · simp only [Fin.mk_one, Fin.isValue, toySol_one, toyField_one, toySol_zero]
    have hconst : HasDerivAt (fun _ : ℝ ↦ x₀ 1 + x₀ 0) 0 t := hasDerivAt_const t (x₀ 1 + x₀ 0)
    have hexp := hasDerivAt_const_mul_exp_mul (x₀ 0) a t
    convert hconst.sub hexp using 1
    ring

/-- Uniqueness of forward-time trajectories of `toyField a`: any forward-time trajectory `x`
with `x 0 = x₀` coincides with `toySol a x₀ t` for all `t ≥ 0`. -/
theorem toySol_unique {a : ℝ} {x₀ : Fin 2 → ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : IsTrajectory (toyField a) x) (hinit : x 0 = x₀) {t : ℝ} (ht : 0 ≤ t) :
    x t = toySol a x₀ t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [hinit, toySol_init]
  · have hx0 : ∀ s ≥ (0 : ℝ), HasDerivAt (fun r ↦ x r 0) (a * x s 0) s :=
      fun s hs ↦ by simpa [toyField] using (hasDerivAt_pi_iff.mp (hx s hs)) 0
    have hx1 : ∀ s ≥ (0 : ℝ), HasDerivAt (fun r ↦ x r 1) (-a * x s 0) s :=
      fun s hs ↦ by simpa [toyField] using (hasDerivAt_pi_iff.mp (hx s hs)) 1
    have hprod : x t 0 * Real.exp (-a * t) = x 0 0 * Real.exp (-a * 0) := by
      refine eq_zero_of_hasDerivAt_Icc_zero (fun r ↦ x r 0 * Real.exp (-a * r)) hlt fun s hs ↦ ?_
      have hexp : HasDerivAt (fun r ↦ Real.exp (-a * r)) (-a * Real.exp (-a * s)) s := by
        simpa using hasDerivAt_const_mul_exp_mul 1 (-a) s
      convert (hx0 s hs.1).mul hexp using 1
      ring
    have hsum : x t 0 + x t 1 = x 0 0 + x 0 1 := by
      refine eq_zero_of_hasDerivAt_Icc_zero (fun r ↦ x r 0 + x r 1) hlt fun s hs ↦ ?_
      convert (hx0 s hs.1).add (hx1 s hs.1) using 1
      ring
    rw [hinit] at hprod hsum
    simp only [mul_zero, Real.exp_zero, mul_one] at hprod
    have hxt0 : x t 0 = x₀ 0 * Real.exp (a * t) := by
      have hmul := congrArg (· * Real.exp (a * t)) hprod
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    have hxt1 : x t 1 = x₀ 1 + x₀ 0 - x₀ 0 * Real.exp (a * t) := by
      linarith
    ext i
    fin_cases i
    · exact hxt0
    · exact hxt1

/-- Observing `R` (`x 0`) alone does not make `toySol a` observable on `Set.univ`, since
`![0, 0]` and `![0, 1]` generate identical `R`-trajectories. -/
theorem not_isObservableOn_toy_R (a : ℝ) :
    ¬ IsObservableOn (toySol a) (fun x ↦ x 0) Set.univ := by
  intro hobs
  have heq :
      nonnegOutputTrajectory (toySol a) (fun x ↦ x 0) ![0, 0] =
        nonnegOutputTrajectory (toySol a) (fun x ↦ x 0) ![0, 1] := by
    ext ⟨t, _⟩
    simp [toySol]
  have h01 : (![0, 0] : Fin 2 → ℝ) = ![0, 1] :=
    hobs (Set.mem_univ _) (Set.mem_univ _) heq
  have h1 := congrFun h01 1
  simp at h1

/-- Explicit initial-state recovery from `y(t) = S(t)` when `a ≠ 0`:
`S₀ = y(0)` and `R₀ = -y'(0) / a`. -/
theorem toy_recover_from_S {a : ℝ} (ha : a ≠ 0) (x₀ : Fin 2 → ℝ) :
    x₀ 1 = toySol a x₀ 0 1 ∧
      x₀ 0 = -deriv (fun t ↦ toySol a x₀ t 1) 0 / a := by
  refine ⟨by simp [toySol], ?_⟩
  have hderiv : HasDerivAt (fun t ↦ toySol a x₀ t 1) (-a * x₀ 0) 0 := by
    have h := (hasDerivAt_pi_iff.mp (toySol_isGlobalTrajectory a x₀ 0)) 1
    simpa [toyField, toySol] using h
  rw [hderiv.deriv]
  field_simp

/-- Observing `S` (`x 1`) makes `toySol a` globally observable on `Set.univ` whenever `a ≠ 0`. -/
theorem isObservableOn_toy_S {a : ℝ} (ha : a ≠ 0) :
    IsObservableOn (toySol a) (fun x ↦ x 1) Set.univ := by
  intro x₁ _ x₂ _ heq
  have h0 : x₁ 1 = x₂ 1 := by
    have h := congrFun heq ⟨0, le_rfl⟩
    simpa [toySol] using h
  have h1 : x₁ 0 = x₂ 0 := by
    have h := congrFun heq ⟨1, zero_le_one⟩
    simp only [nonnegOutputTrajectory_apply, toySol_one, mul_one] at h
    have hmul : x₁ 0 * (1 - Real.exp a) = x₂ 0 * (1 - Real.exp a) := by
      linarith
    have hexp_ne : 1 - Real.exp a ≠ 0 :=
      sub_ne_zero.mpr fun h1a ↦ ha (Real.exp_injective (h1a.symm.trans Real.exp_zero.symm))
    exact mul_right_cancel₀ hexp_ne hmul
  ext i
  fin_cases i
  · exact h1
  · exact h0

/-- Kalman observability matrix `[[1, 0], [a, 0]]` for `toyField a` with output `g(R, S) = R`. -/
def toyObsMatrixR (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => a
    | 1, 1 => 0

@[simp]
theorem toyObsMatrixR_apply (a : ℝ) (i j : Fin 2) :
    toyObsMatrixR a i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => a
      | 1, 1 => 0 :=
  rfl

/-- Kalman observability matrix `[[0, 1], [-a, 0]]` for `toyField a` with output `g(R, S) = S`. -/
def toyObsMatrixS (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -a
    | 1, 1 => 0

@[simp]
theorem toyObsMatrixS_apply (a : ℝ) (i j : Fin 2) :
    toyObsMatrixS a i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -a
      | 1, 1 => 0 :=
  rfl

/-- The Kalman observability matrix for output `R` has determinant `0`. -/
@[simp]
theorem toyObsMatrixR_det (a : ℝ) :
    (toyObsMatrixR a).det = 0 := by
  rw [Matrix.det_fin_two]
  simp [toyObsMatrixR]

/-- The Kalman observability matrix for output `S` has determinant `a`. -/
@[simp]
theorem toyObsMatrixS_det (a : ℝ) :
    (toyObsMatrixS a).det = a := by
  rw [Matrix.det_fin_two]
  simp [toyObsMatrixS]

/-- When `a ≠ 0`, `toyObsMatrixS a` has invertible determinant. -/
theorem toyObsMatrixS_isUnit_det {a : ℝ} (ha : a ≠ 0) :
    IsUnit (toyObsMatrixS a).det := by
  rw [toyObsMatrixS_det]
  exact ha.isUnit

/-- The conserved total quantity `h(R, S) = R + S` of the two-variable linear system. -/
def toyConserved (x : Fin 2 → ℝ) : ℝ :=
  x 0 + x 1

@[simp]
theorem toyConserved_apply (x : Fin 2 → ℝ) :
    toyConserved x = x 0 + x 1 :=
  rfl

/-- `toyConserved` is a conserved quantity of `toyField a` for every `a`. -/
theorem toyConserved_isConservedQuantity (a : ℝ) :
    IsConservedQuantity (toyField a) toyConserved := by
  refine isConservedQuantity_of_isConservedByFDeriv (fun z ↦ ?_) (fun z ↦ ?_)
  · exact ((differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℝ id z)) 0).add
      ((differentiableAt_pi.mp (differentiableAt_id : DifferentiableAt ℝ id z)) 1)
  · have hlin : toyConserved =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 :
          (Fin 2 → ℝ) →L[ℝ] ℝ) := by
      ext y
      rfl
    rw [hlin, ContinuousLinearMap.fderiv]
    simp [toyField]

/-- Reduced vector field `(a (Q₀ - S), -a (Q₀ - S))` obtained by substituting `R = Q₀ - S`. -/
def toyReducedField (a Q0 : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![a * (Q0 - x 1), -a * (Q0 - x 1)]

@[simp]
theorem toyReducedField_zero (a Q0 : ℝ) (x : Fin 2 → ℝ) :
    toyReducedField a Q0 x 0 = a * (Q0 - x 1) :=
  rfl

@[simp]
theorem toyReducedField_one (a Q0 : ℝ) (x : Fin 2 → ℝ) :
    toyReducedField a Q0 x 1 = -a * (Q0 - x 1) :=
  rfl

/-- On the level set `R + S = Q₀`, `toyReducedField a Q0` agrees with `toyField a`. -/
theorem toyReducedField_eq_toyField_on_levelSet (a Q0 : ℝ) {x : Fin 2 → ℝ}
    (hx : toyConserved x = Q0) :
    toyReducedField a Q0 x = toyField a x := by
  have hsub : Q0 - x 1 = x 0 := by
    dsimp [toyConserved] at hx
    linarith
  ext i
  fin_cases i <;> simp [toyReducedField, toyField, hsub]

/-- In the original inference digraph of `toyField a` (`a ≠ 0`), `S` (`1`) is the unique source
node. -/
theorem isSourceNode_toyField_iff {a : ℝ} (ha : a ≠ 0) (j : Fin 2) :
    isSourceNode (inferenceDigraph (toyField a)) j ↔ j = 1 := by
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, iff_false]
    intro hsrc
    refine hsrc 0 ⟨![0, 0], 1, ?_⟩
    simp [toyField, ha]
  · simp only [Fin.mk_one, Fin.isValue, iff_true]
    rw [isSourceNode_inferenceDigraph_iff]
    intro i x v
    fin_cases i <;> simp [toyField]

/-- After rewriting with `R + S = Q₀`, `R` (`0`) becomes the unique source node of the reduced
inference digraph (`a ≠ 0`). -/
theorem isSourceNode_toyReducedField_iff {a : ℝ} (ha : a ≠ 0) (Q0 : ℝ) (j : Fin 2) :
    isSourceNode (inferenceDigraph (toyReducedField a Q0)) j ↔ j = 0 := by
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, iff_true]
    rw [isSourceNode_inferenceDigraph_iff]
    intro i x v
    fin_cases i <;> simp [toyReducedField]
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, iff_false]
    intro hsrc
    refine hsrc 0 ⟨![0, Q0], Q0 + 1, ?_⟩
    simp [toyReducedField, ha]

/-- Given the conserved value `toyConserved x = Q₀`, observing `R` (`x 0`) suffices to uniquely
determine the initial state. -/
theorem isObservableOn_toy_R_on_levelSet (a Q0 : ℝ) :
    IsObservableOn (toySol a) (fun x ↦ x 0) {x | toyConserved x = Q0} := by
  intro x₁ hx₁ x₂ hx₂ heq
  have h0 : x₁ 0 = x₂ 0 := by
    have h := congrFun heq ⟨0, le_rfl⟩
    simpa [toySol] using h
  have h1 : x₁ 1 = x₂ 1 := by
    change x₁ 0 + x₁ 1 = Q0 at hx₁
    change x₂ 0 + x₂ 1 = Q0 at hx₂
    linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Explicit initial-state recovery from `y(t) = R(t)` and the conserved total `Q₀ = R₀ + S₀`
when `a ≠ 0`: `R₀ = y(0)` and `S₀ = Q₀ - y'(0) / a`. -/
theorem toy_recover_from_R_and_conserved {a Q0 : ℝ} (ha : a ≠ 0) {x₀ : Fin 2 → ℝ}
    (hQ : toyConserved x₀ = Q0) :
    x₀ 0 = toySol a x₀ 0 0 ∧
      x₀ 1 = Q0 - deriv (fun t ↦ toySol a x₀ t 0) 0 / a := by
  refine ⟨by simp [toySol], ?_⟩
  have hderiv : HasDerivAt (fun t ↦ toySol a x₀ t 0) (a * x₀ 0) 0 := by
    have h := (hasDerivAt_pi_iff.mp (toySol_isGlobalTrajectory a x₀ 0)) 0
    simpa [toyField, toySol] using h
  rw [hderiv.deriv]
  have hsub : Q0 - x₀ 0 = x₀ 1 := by
    dsimp [toyConserved] at hQ
    linarith
  field_simp
  linarith

/-- Classification of continuous conserved quantities for `toyField a` (`a ≠ 0`): any continuous
function constant along all trajectories `toySol a x₀` factors through `x ↦ x 0 + x 1`. -/
theorem toy_conserved_classification {a : ℝ} (ha : a ≠ 0) {h : (Fin 2 → ℝ) → ℝ}
    (hcont : Continuous h)
    (hconst : ∀ (x₀ : Fin 2 → ℝ) (t : ℝ), h (toySol a x₀ t) = h x₀) :
    ∀ x : Fin 2 → ℝ, h x = h ![0, x 0 + x 1] := by
  intro x
  have hlim_of_exp : ∀ {F : Filter ℝ},
      Tendsto (fun t : ℝ ↦ Real.exp (a * t)) F (𝓝 0) →
        Tendsto (toySol a x) F (𝓝 ![0, x 0 + x 1]) := by
    intro F hexp
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [toySol] using hexp.const_mul (x 0)
    · have h1 : Tendsto (fun t : ℝ ↦ x 1 + x 0 - x 0 * Real.exp (a * t)) F
          (𝓝 (x 1 + x 0 - x 0 * 0)) :=
        tendsto_const_nhds.sub (hexp.const_mul (x 0))
      have h1' : Tendsto (fun t : ℝ ↦ x 1 + x 0 - x 0 * Real.exp (a * t)) F (𝓝 (x 0 + x 1)) := by
        convert h1 using 2
        ring
      exact h1'
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg ha_neg tendsto_id)
    have htraj := hlim_of_exp hexp
    have h1 : Tendsto (fun t : ℝ ↦ h (toySol a x t)) atTop (𝓝 (h ![0, x 0 + x 1])) :=
      hcont.continuousAt.tendsto.comp htraj
    have h2 : Tendsto (fun t : ℝ ↦ h (toySol a x t)) atTop (𝓝 (h x)) := by
      simp_rw [hconst x]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h2 h1
  · exact absurd rfl ha
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (a * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot ha_pos tendsto_id)
    have htraj := hlim_of_exp hexp
    have h1 : Tendsto (fun t : ℝ ↦ h (toySol a x t)) atBot (𝓝 (h ![0, x 0 + x 1])) :=
      hcont.continuousAt.tendsto.comp htraj
    have h2 : Tendsto (fun t : ℝ ↦ h (toySol a x t)) atBot (𝓝 (h x)) := by
      simp_rw [hconst x]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique h2 h1

end ToyLinearSystem

/-! ### Appendix B: Lotka–Volterra Predator–Prey System -/

section LotkaVolterraSystem

/-- The Lotka–Volterra predator–prey vector field `(R r - D r m, B r m - M m)`. -/
def lvField (R D B M : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![R * x 0 - D * x 0 * x 1, B * x 0 * x 1 - M * x 1]

@[simp]
theorem lvField_zero (R D B M : ℝ) (x : Fin 2 → ℝ) :
    lvField R D B M x 0 = R * x 0 - D * x 0 * x 1 :=
  rfl

@[simp]
theorem lvField_one (R D B M : ℝ) (x : Fin 2 → ℝ) :
    lvField R D B M x 1 = B * x 0 * x 1 - M * x 1 :=
  rfl

/-- Explicit recovery of initial predator population `m₀` from `r₀ ≠ 0` and `dr/dt(0)`. -/
theorem lv_recover_m0_of_r {R D r₀ m₀ : ℝ} (hD : D ≠ 0) (hr₀ : r₀ ≠ 0) :
    m₀ = R / D - (R * r₀ - D * r₀ * m₀) / (D * r₀) := by
  field_simp
  ring

/-- Explicit boundary trajectory `t ↦ (0, m₀ e^{-M t})` on the `m`-axis (`r ≡ 0`). -/
noncomputable def lvRAxisSol (M m₀ t : ℝ) : Fin 2 → ℝ :=
  ![0, m₀ * Real.exp (-M * t)]

@[simp]
theorem lvRAxisSol_zero (M m₀ t : ℝ) :
    lvRAxisSol M m₀ t 0 = 0 :=
  rfl

@[simp]
theorem lvRAxisSol_one (M m₀ t : ℝ) :
    lvRAxisSol M m₀ t 1 = m₀ * Real.exp (-M * t) :=
  rfl

/-- At `t = 0`, `lvRAxisSol M m₀` starts at `![0, m₀]`. -/
@[simp]
theorem lvRAxisSol_init (M m₀ : ℝ) :
    lvRAxisSol M m₀ 0 = ![0, m₀] := by
  ext i
  fin_cases i <;> simp

/-- `lvRAxisSol M m₀` is a global trajectory of `lvField R D B M` for all `R, D, B, M, m₀`. -/
theorem lvRAxisSol_isGlobalTrajectory (R D B M m₀ : ℝ) :
    IsGlobalTrajectory (lvField R D B M) (lvRAxisSol M m₀) := by
  intro t
  rw [hasDerivAt_pi_iff]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, lvRAxisSol_zero, lvField_zero, mul_zero, zero_mul,
      sub_self]
    exact hasDerivAt_const t (0 : ℝ)
  · simp only [Fin.mk_one, Fin.isValue, lvRAxisSol_one, lvField_one, lvRAxisSol_zero]
    convert hasDerivAt_const_mul_exp_mul m₀ (-M) t using 1
    ring

/-- Degenerate `r = 0` boundary regime: `![0, 0]` and `![0, 1]` are distinct initial states whose
global trajectories `lvRAxisSol M 0` and `lvRAxisSol M 1` have identical `r`-coordinates (`≡ 0`). -/
theorem lv_degenerate_r_axis (M : ℝ) :
    lvRAxisSol M 0 0 = ![0, 0] ∧
      lvRAxisSol M 1 0 = ![0, 1] ∧
      (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] ∧
      ∀ t : ℝ, lvRAxisSol M 0 t 0 = lvRAxisSol M 1 t 0 := by
  refine ⟨lvRAxisSol_init M 0, lvRAxisSol_init M 1, ?_, fun _ ↦ rfl⟩
  intro h
  have h1 := congrFun h 1
  simp at h1

/-- Explicit recovery of initial prey population `r₀` from `m₀ ≠ 0` and `dm/dt(0)`. -/
theorem lv_recover_r0_of_m {B M r₀ m₀ : ℝ} (hB : B ≠ 0) (hm₀ : m₀ ≠ 0) :
    r₀ = M / B + (B * r₀ * m₀ - M * m₀) / (B * m₀) := by
  field_simp
  ring

/-- Explicit boundary trajectory `t ↦ (r₀ e^{R t}, 0)` on the `r`-axis (`m ≡ 0`). -/
noncomputable def lvMAxisSol (R r₀ t : ℝ) : Fin 2 → ℝ :=
  ![r₀ * Real.exp (R * t), 0]

@[simp]
theorem lvMAxisSol_zero (R r₀ t : ℝ) :
    lvMAxisSol R r₀ t 0 = r₀ * Real.exp (R * t) :=
  rfl

@[simp]
theorem lvMAxisSol_one (R r₀ t : ℝ) :
    lvMAxisSol R r₀ t 1 = 0 :=
  rfl

/-- At `t = 0`, `lvMAxisSol R r₀` starts at `![r₀, 0]`. -/
@[simp]
theorem lvMAxisSol_init (R r₀ : ℝ) :
    lvMAxisSol R r₀ 0 = ![r₀, 0] := by
  ext i
  fin_cases i <;> simp

/-- `lvMAxisSol R r₀` is a global trajectory of `lvField R D B M` for all `R, D, B, M, r₀`. -/
theorem lvMAxisSol_isGlobalTrajectory (R D B M r₀ : ℝ) :
    IsGlobalTrajectory (lvField R D B M) (lvMAxisSol R r₀) := by
  intro t
  rw [hasDerivAt_pi_iff]
  intro i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, lvMAxisSol_zero, lvField_zero, lvMAxisSol_one]
    convert hasDerivAt_const_mul_exp_mul r₀ R t using 1
    ring
  · simp only [Fin.mk_one, Fin.isValue, lvMAxisSol_one, lvField_one, mul_zero, sub_self]
    exact hasDerivAt_const t (0 : ℝ)

/-- Degenerate `m = 0` boundary regime: `![0, 0]` and `![1, 0]` are distinct initial states whose
global trajectories `lvMAxisSol R 0` and `lvMAxisSol R 1` have identical `m`-coordinates (`≡ 0`). -/
theorem lv_degenerate_m_axis (R : ℝ) :
    lvMAxisSol R 0 0 = ![0, 0] ∧
      lvMAxisSol R 1 0 = ![1, 0] ∧
      (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] ∧
      ∀ t : ℝ, lvMAxisSol R 0 t 1 = lvMAxisSol R 1 t 1 := by
  refine ⟨lvMAxisSol_init R 0, lvMAxisSol_init R 1, ?_, fun _ ↦ rfl⟩
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- Coexistence equilibrium `(M / B, R / D)` of the Lotka–Volterra system. -/
noncomputable def lvEquilibrium (R D B M : ℝ) : Fin 2 → ℝ :=
  ![M / B, R / D]

@[simp]
theorem lvEquilibrium_zero (R D B M : ℝ) :
    lvEquilibrium R D B M 0 = M / B :=
  rfl

@[simp]
theorem lvEquilibrium_one (R D B M : ℝ) :
    lvEquilibrium R D B M 1 = R / D :=
  rfl

/-- `lvEquilibrium R D B M` is an equilibrium of `lvField R D B M` whenever `B ≠ 0` and `D ≠ 0`. -/
theorem lvField_equilibrium_eq_zero {R D B M : ℝ} (hB : B ≠ 0) (hD : D ≠ 0) :
    lvField R D B M (lvEquilibrium R D B M) = 0 := by
  ext i
  fin_cases i <;> simp [lvField, lvEquilibrium] <;> field_simp <;> ring

/-- Jacobian matrix `[[0, -D * M / B], [B * R / D, 0]]` of `lvField R D B M` at
`lvEquilibrium R D B M`. -/
noncomputable def lvJacobianEq (R D B M : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -D * M / B
    | 1, 0 => B * R / D
    | 1, 1 => 0

@[simp]
theorem lvJacobianEq_apply (R D B M : ℝ) (i j : Fin 2) :
    lvJacobianEq R D B M i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => -D * M / B
      | 1, 0 => B * R / D
      | 1, 1 => 0 :=
  rfl

/-- First component of the exact quadratic remainder of `lvField` around `lvEquilibrium`:
`f₀(M/B + x₁, R/D + x₂) - (A x)₀ = -D x₁ x₂`. -/
theorem lvField_sub_linearization_fst {R D B M : ℝ} (hB : B ≠ 0) (hD : D ≠ 0) (x₁ x₂ : ℝ) :
    lvField R D B M (lvEquilibrium R D B M + ![x₁, x₂]) 0 -
      (lvJacobianEq R D B M *ᵥ ![x₁, x₂]) 0 = -D * x₁ * x₂ := by
  simp only [lvField_zero, Pi.add_apply, lvEquilibrium_zero, Matrix.cons_val_zero,
    lvEquilibrium_one, Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    lvJacobianEq_apply]
  field_simp
  ring

/-- Second component of the exact quadratic remainder of `lvField` around `lvEquilibrium`:
`f₁(M/B + x₁, R/D + x₂) - (A x)₁ = B x₁ x₂`. -/
theorem lvField_sub_linearization_snd {R D B M : ℝ} (hB : B ≠ 0) (hD : D ≠ 0) (x₁ x₂ : ℝ) :
    lvField R D B M (lvEquilibrium R D B M + ![x₁, x₂]) 1 -
      (lvJacobianEq R D B M *ᵥ ![x₁, x₂]) 1 = B * x₁ * x₂ := by
  simp only [lvField_one, Pi.add_apply, lvEquilibrium_zero, Matrix.cons_val_zero,
    lvEquilibrium_one, Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    lvJacobianEq_apply]
  field_simp
  ring

/-- Kalman observability matrix `[[1, 0], [0, -D * M / B]]` for the linearized Lotka–Volterra
system with output `g(r, m) = r`. -/
noncomputable def lvObsMatrixR (D B M : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -D * M / B

@[simp]
theorem lvObsMatrixR_apply (D B M : ℝ) (i j : Fin 2) :
    lvObsMatrixR D B M i j =
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => -D * M / B :=
  rfl

/-- Kalman observability matrix `[[0, 1], [B * R / D, 0]]` for the linearized Lotka–Volterra
system with output `g(r, m) = m`. -/
noncomputable def lvObsMatrixM (R D B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => B * R / D
    | 1, 1 => 0

@[simp]
theorem lvObsMatrixM_apply (R D B : ℝ) (i j : Fin 2) :
    lvObsMatrixM R D B i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => B * R / D
      | 1, 1 => 0 :=
  rfl

/-- Determinant of the linearized observability matrix for output `r`. -/
@[simp]
theorem lvObsMatrixR_det (D B M : ℝ) :
    (lvObsMatrixR D B M).det = -D * M / B := by
  rw [Matrix.det_fin_two]
  simp [lvObsMatrixR]

/-- Determinant of the linearized observability matrix for output `m`. -/
@[simp]
theorem lvObsMatrixM_det (R D B : ℝ) :
    (lvObsMatrixM R D B).det = -B * R / D := by
  rw [Matrix.det_fin_two]
  simp [lvObsMatrixM]
  ring

/-- For nonzero parameters `D, B, M ≠ 0`, `lvObsMatrixR D B M` has invertible determinant. -/
theorem lvObsMatrixR_isUnit_det {D B M : ℝ} (hD : D ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0) :
    IsUnit (lvObsMatrixR D B M).det := by
  rw [lvObsMatrixR_det]
  exact (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hD) hM) hB).isUnit

/-- For nonzero parameters `R, D, B ≠ 0`, `lvObsMatrixM R D B` has invertible determinant. -/
theorem lvObsMatrixM_isUnit_det {R D B : ℝ} (hR : R ≠ 0) (hD : D ≠ 0) (hB : B ≠ 0) :
    IsUnit (lvObsMatrixM R D B).det := by
  rw [lvObsMatrixM_det]
  exact (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hB) hR) hD).isUnit

/-- For positive parameters `R, D, B, M > 0`, the inference digraph of `lvField R D B M` is the
complete directed graph on `Fin 2` (all four edges, including both self-loops, are present). -/
theorem lv_inferenceDigraph_complete {R D B M : ℝ}
    (hR : 0 < R) (hD : 0 < D) (hB : 0 < B) (hM : 0 < M) (i j : Fin 2) :
    (inferenceDigraph (lvField R D B M)).Adj i j := by
  fin_cases i <;> fin_cases j
  · refine ⟨![0, 0], 1, ?_⟩
    simp [lvField, ne_of_gt hR]
  · refine ⟨![1, 0], 1, ?_⟩
    simp [lvField, ne_of_gt hD]
  · refine ⟨![0, 1], 1, ?_⟩
    simp [lvField, ne_of_gt hB]
  · refine ⟨![0, 0], 1, ?_⟩
    simp [lvField, ne_of_gt hM]

/-- Consequently, `inferenceDigraph (lvField R D B M)` has no source nodes when `R, D, B, M > 0`. -/
theorem lv_not_isSourceNode {R D B M : ℝ}
    (hR : 0 < R) (hD : 0 < D) (hB : 0 < B) (hM : 0 < M) (j : Fin 2) :
    ¬ isSourceNode (inferenceDigraph (lvField R D B M)) j :=
  fun hsrc ↦ hsrc 0 (lv_inferenceDigraph_complete hR hD hB hM 0 j)

/-- Classical Lotka–Volterra logarithmic conserved quantity
`h(r, m) = R log m + M log r - D m - B r`. -/
noncomputable def lvConserved (R D B M : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  R * Real.log (x 1) + M * Real.log (x 0) - D * x 1 - B * x 0

@[simp]
theorem lvConserved_apply (R D B M : ℝ) (x : Fin 2 → ℝ) :
    lvConserved R D B M x =
      R * Real.log (x 1) + M * Real.log (x 0) - D * x 1 - B * x 0 :=
  rfl

/-- Orthogonality of the coordinate gradient `(M / r - B, R / m - D)` of `lvConserved` to
`lvField R D B M (r, m)` for `r ≠ 0` and `m ≠ 0`. -/
theorem lvConserved_grad_dot_zero (R D B M : ℝ) {x : Fin 2 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    (M / x 0 - B) * lvField R D B M x 0 + (R / x 1 - D) * lvField R D B M x 1 = 0 := by
  simp only [lvField_zero, lvField_one]
  field_simp
  ring

/-- `lvConserved R D B M` is constant along any trajectory `x` of `lvField R D B M` remaining in
the strictly positive quadrant `r > 0, m > 0` on `[0, t]`. -/
theorem lvConserved_const_along_pos_traj {R D B M : ℝ} {x : ℝ → Fin 2 → ℝ}
    (hx : IsTrajectory (lvField R D B M) x) {t : ℝ} (ht : 0 ≤ t)
    (hpos : ∀ s ∈ Icc (0 : ℝ) t, 0 < x s 0 ∧ 0 < x s 1) :
    lvConserved R D B M (x t) = lvConserved R D B M (x 0) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rfl
  · refine eq_zero_of_hasDerivAt_Icc_zero (fun r ↦ lvConserved R D B M (x r)) hlt fun s hs ↦ ?_
    obtain ⟨hs0, hs1⟩ := hpos s hs
    have hx0 : HasDerivAt (fun r ↦ x r 0) (lvField R D B M (x s) 0) s :=
      (hasDerivAt_pi_iff.mp (hx s hs.1)) 0
    have hx1 : HasDerivAt (fun r ↦ x r 1) (lvField R D B M (x s) 1) s :=
      (hasDerivAt_pi_iff.mp (hx s hs.1)) 1
    have hlog0 : HasDerivAt (fun r ↦ M * Real.log (x r 0))
        (M * ((x s 0)⁻¹ * lvField R D B M (x s) 0)) s :=
      (HasDerivAt.comp (h₂ := Real.log) s (Real.hasDerivAt_log (ne_of_gt hs0)) hx0).const_mul M
    have hlog1 : HasDerivAt (fun r ↦ R * Real.log (x r 1))
        (R * ((x s 1)⁻¹ * lvField R D B M (x s) 1)) s :=
      (HasDerivAt.comp (h₂ := Real.log) s (Real.hasDerivAt_log (ne_of_gt hs1)) hx1).const_mul R
    have hlin0 : HasDerivAt (fun r ↦ B * x r 0) (B * lvField R D B M (x s) 0) s :=
      hx0.const_mul B
    have hlin1 : HasDerivAt (fun r ↦ D * x r 1) (D * lvField R D B M (x s) 1) s :=
      hx1.const_mul D
    have hcomb := ((hlog1.add hlog0).sub hlin1).sub hlin0
    have horth := lvConserved_grad_dot_zero R D B M (ne_of_gt hs0) (ne_of_gt hs1)
    have hderiv_eq :
        R * ((x s 1)⁻¹ * lvField R D B M (x s) 1) +
          M * ((x s 0)⁻¹ * lvField R D B M (x s) 0) -
          D * lvField R D B M (x s) 1 - B * lvField R D B M (x s) 0 = 0 := by
      calc
        R * ((x s 1)⁻¹ * lvField R D B M (x s) 1) +
            M * ((x s 0)⁻¹ * lvField R D B M (x s) 0) -
            D * lvField R D B M (x s) 1 - B * lvField R D B M (x s) 0
          = (M / x s 0 - B) * lvField R D B M (x s) 0 +
              (R / x s 1 - D) * lvField R D B M (x s) 1 := by
            simp only [div_eq_mul_inv]
            ring
        _ = 0 := horth
    rwa [hderiv_eq] at hcomb

/-- One-variable log-linear upper bound `c * log y - k * y ≤ c * log (c / k) - k * (c / k)`
for `c > 0, k > 0, y > 0`. -/
private theorem mul_log_sub_mul_le {c k y : ℝ} (hc : 0 < c) (hk : 0 < k) (hy : 0 < y) :
    c * Real.log y - k * y ≤ c * Real.log (c / k) - k * (c / k) := by
  have hck : 0 < c / k := div_pos hc hk
  have hratio : 0 < y / (c / k) := div_pos hy hck
  have hlog : Real.log y - Real.log (c / k) ≤ y / (c / k) - 1 := by
    rw [← Real.log_div (ne_of_gt hy) (ne_of_gt hck)]
    exact Real.log_le_sub_one_of_pos hratio
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hc)
  have hident : c * (y / (c / k) - 1) = k * y - k * (c / k) := by
    field_simp
  linarith

/-- Strict one-variable log-linear upper bound when `y ≠ c / k`. -/
private theorem mul_log_sub_mul_lt {c k y : ℝ} (hc : 0 < c) (hk : 0 < k) (hy : 0 < y)
    (hne : y ≠ c / k) :
    c * Real.log y - k * y < c * Real.log (c / k) - k * (c / k) := by
  have hck : 0 < c / k := div_pos hc hk
  have hratio_pos : 0 < y / (c / k) := div_pos hy hck
  have hratio_ne : y / (c / k) ≠ 1 := by
    intro heq
    exact hne ((div_eq_one_iff_eq (ne_of_gt hck)).mp heq)
  have hlog : Real.log y - Real.log (c / k) < y / (c / k) - 1 := by
    rw [← Real.log_div (ne_of_gt hy) (ne_of_gt hck)]
    exact Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
  have hmul := mul_lt_mul_of_pos_left hlog hc
  have hident : c * (y / (c / k) - 1) = k * y - k * (c / k) := by
    field_simp
  linarith

/-- In the positive quadrant `r > 0, m > 0`, `lvConserved R D B M` attains its global maximum at
the coexistence equilibrium `lvEquilibrium R D B M = (M / B, R / D)`. -/
theorem lvConserved_le_equilibrium {R D B M r m : ℝ}
    (hR : 0 < R) (hD : 0 < D) (hB : 0 < B) (hM : 0 < M) (hr : 0 < r) (hm : 0 < m) :
    lvConserved R D B M ![r, m] ≤ lvConserved R D B M (lvEquilibrium R D B M) := by
  have hm_le := mul_log_sub_mul_le hR hD hm
  have hr_le := mul_log_sub_mul_le hM hB hr
  simp only [lvConserved_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    lvEquilibrium_one, lvEquilibrium_zero]
  linarith

/-- Strict inequality: `lvConserved R D B M ![r, m] < lvConserved R D B M (lvEquilibrium R D B M)`
for every positive state `![r, m]` distinct from `lvEquilibrium R D B M`. -/
theorem lvConserved_lt_equilibrium_of_ne {R D B M r m : ℝ}
    (hR : 0 < R) (hD : 0 < D) (hB : 0 < B) (hM : 0 < M) (hr : 0 < r) (hm : 0 < m)
    (hne : (![r, m] : Fin 2 → ℝ) ≠ lvEquilibrium R D B M) :
    lvConserved R D B M ![r, m] < lvConserved R D B M (lvEquilibrium R D B M) := by
  have hcoord : r ≠ M / B ∨ m ≠ R / D := by
    by_contra hboth
    push Not at hboth
    apply hne
    ext i
    fin_cases i
    · exact hboth.1
    · exact hboth.2
  simp only [lvConserved_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    lvEquilibrium_one, lvEquilibrium_zero]
  rcases hcoord with hr_ne | hm_ne
  · have hr_lt := mul_log_sub_mul_lt hM hB hr hr_ne
    have hm_le := mul_log_sub_mul_le hR hD hm
    linarith
  · have hr_le := mul_log_sub_mul_le hM hB hr
    have hm_lt := mul_log_sub_mul_lt hR hD hm hm_ne
    linarith

end LotkaVolterraSystem

/-! ### Counterexamples for source statement discrepancies (`README.md#formalization-notes`) -/

section ErrataCounterexamples

/-- Counterexample to applying Theorem `\label{main_thm}` globally on `ℝ²` without restricting to a
level set of the conserved quantity: for the two-variable linear system `dx/dt = (R, -R)` with
conserved quantity `G(R, S) = R + S` (`∂G/∂S = 1`, `∂G/∂R = 1`), no map `gHat : ℝ → Y` depending
only on `R` can make `(R, S) ↦ gHat R` observable on `Set.univ`. -/
theorem erratum_main_thm_global_counterexample {Y : Type*} (gHat : ℝ → Y) :
    ¬ IsObservableOn (toySol 1) (fun x : Fin 2 → ℝ ↦ gHat (x 0)) Set.univ := by
  intro hobs
  have heq : nonnegOutputTrajectory (toySol 1) (fun x : Fin 2 → ℝ ↦ gHat (x 0)) ![0, 0] =
      nonnegOutputTrajectory (toySol 1) (fun x : Fin 2 → ℝ ↦ gHat (x 0)) ![0, 1] := by
    ext ⟨t, _⟩
    simp
  have h01 : (![0, 0] : Fin 2 → ℝ) = ![0, 1] := hobs (Set.mem_univ _) (Set.mem_univ _) heq
  have h1 := congrFun h01 1
  norm_num at h1

/-- Counterexample to the preimage formula `S = c / (lam * β * b) + lam / β` in Section 3.1
(line 330): at `β = 1`, `lam = 2`, and target `(a, b, c) = (0, 2, 4)`, evaluating `sirPhi 1 2` at
the candidate `(4 / (2 * 1 * 2) + 2 / 1, 2 / 2, 0) = (3, 1, 0)` yields third coordinate `2 ≠ 4`,
whereas `sirPhiInv 1 2 ![0, 2, 4] = ![4, 1, 0]` maps to `![0, 2, 4]`. -/
theorem erratum_sir_surjectivity_formula_counterexample :
    sirPhi 1 2 ![4 / (2 * 1 * 2) + 2 / 1, 2 / 2, 0] 2 ≠ 4 ∧
      sirPhi 1 2 (sirPhiInv 1 2 ![0, 2, 4]) = ![0, 2, 4] := by
  refine ⟨?_, ?_⟩
  · simp
    norm_num
  · ext i
    fin_cases i <;> simp
    norm_num

/-- Counterexample to the full-rank claim for the reduced SIR Jacobian `sirPsiReducedJacobian`
for all `β ≠ 0` and `lam ≠ 0` (Section 3.1, Eq. `\ref{eq:jacobian_embedding}`): at `β = 1`,
`lam = 1`, `N = 0`, and state `x = ![0, -1, 1]` (which satisfies `x 0 + x 1 + x 2 = N` and
`x 1 ≠ 0`), `(sirPsiReducedJacobian 1 1 0 ![0, -1, 1]).det = 0`. -/
theorem erratum_sir_reduced_jacobian_counterexample :
    sirTotalPop (![0, -1, 1] : Fin 3 → ℝ) = 0 ∧
      (![0, -1, 1] : Fin 3 → ℝ) 1 ≠ 0 ∧
      (sirPsiReducedJacobian 1 1 0 ![0, -1, 1]).det = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [sirTotalPop_apply]
  · simp
  · rw [det_sirPsiReducedJacobian]
    norm_num

/-- Counterexample to the reversed inequality `C > h(M / B, R / D)` in Appendix B (line 622) for
the Lotka–Volterra conserved quantity `lvConserved`: at `R = D = B = M = 1` and `(r, m) = (2, 1)`,
`lvConserved 1 1 1 1 ![2, 1] < lvConserved 1 1 1 1 (lvEquilibrium 1 1 1 1)`. -/
theorem erratum_lv_level_set_inequality_counterexample :
    lvConserved 1 1 1 1 ![2, 1] < lvConserved 1 1 1 1 (lvEquilibrium 1 1 1 1) :=
  lvConserved_lt_equilibrium_of_ne zero_lt_one zero_lt_one zero_lt_one zero_lt_one
    zero_lt_two zero_lt_one (by
      intro heq
      have h0 := congrFun heq 0
      simp [lvEquilibrium_zero] at h0)

end ErrataCounterexamples

end Papers.arxiv_2408_00143
