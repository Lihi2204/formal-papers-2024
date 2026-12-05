/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lahcen El Bourkhissi, Ion Necoara,
   "Complexity of linearized quadratic penalty for optimization with nonlinear equality
   constraints", arXiv:2402.15639 (v2), https://arxiv.org/abs/2402.15639, DOI:
   https://doi.org/10.1007/s10898-024-01456-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2402_15639.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Linearized Quadratic Penalty Method: Nonlinear Program Bridge and Non-Vacuity Witness

Bridges equality-constrained `Optimization.NonlinearProgram` instances to the vector-constraint
formulation (`IsFirstOrderSol` and adjoint-injectivity LICQ) of `Defs.lean`, and constructs a
genuine nonconvex quartic-objective, quadratic-constrained witness on `EuclideanSpace ℝ (Fin 2)`
jointly satisfying all standing assumptions (`Assumption1`, `Assumption2`, `Assumption3`,
`IsLQPSequence`, `adaptiveBetaBound`, `IsFirstOrderSol`, and `HasSmoothKLAt`).

## Main declarations

* `Papers.arxiv_2402_15639.constraintVec`,
  `Papers.arxiv_2402_15639.hasLICQ_iff_injective_adjoint`,
  `Papers.arxiv_2402_15639.exists_isKKTPoint_iff_isFirstOrderSol`:
  canonical equivalence between `Optimization.NonlinearProgram E (Fin m) Empty` and the
  Hilbert-space equality-constraint formulation of `Defs.lean`.
* `Papers.arxiv_2402_15639.exObj`, `Papers.arxiv_2402_15639.exCon`,
  `Papers.arxiv_2402_15639.exSet`, `Papers.arxiv_2402_15639.xStar`:
  nonconvex quartic objective on the unit circle in `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2402_15639.nonvacuity_lqp_nonconvex_fin2`:
  joint non-vacuity witness for all standing hypotheses of the LQP convergence and complexity
  theory, including the Kurdyka-Lojasiewicz property with exponent `1 / 2`.
* `Papers.arxiv_2402_15639.nonvacuity_kl_unit_profile_fin2`:
  scaled nonconvex witness jointly satisfying all hypotheses of Theorem `\label{corollary}`,
  Part 2 (`KLRates.lean`) with `ν = 1 / 2` and the unit-coefficient desingularizing profile
  `s ↦ s ^ (1 - 1 / 2)`.

## Source correspondence

Supports the equality-constrained nonlinear program formulation (Section 2, eq.
`\eqref{eq1}`, Assumptions 1-3, Lemma 1, Definitions 1-2) and Algorithm 1 (Section 3, eq.
`\eqref{eq_assu}`) of
`revision4_corrected.tex` (`arXiv:2402.15639v2`) under standard
Lean axioms.

## Formalization notes

Uses the repaired convexified `Assumption2` from `Defs.lean`; see `README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2402_15639

open Filter Metric Set Topology
open scoped RealInnerProductSpace BigOperators

noncomputable section

/-! ### Canonical `Optimization.NonlinearProgram` bridge -/

section NonlinearProgramBridge

/-- Vector-valued equality constraint map `x ↦ (P.eqCon 0 x, …, P.eqCon (m - 1) x)` in
`EuclideanSpace ℝ (Fin m)` associated with an equality-constrained `NonlinearProgram`. -/
def constraintVec {E : Type*} {m : ℕ}
    (P : Optimization.NonlinearProgram E (Fin m) Empty) (x : E) :
    EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ P.eqCon i x)

/-- Definitional unfolding of `constraintVec`. -/
theorem constraintVec_def {E : Type*} {m : ℕ}
    (P : Optimization.NonlinearProgram E (Fin m) Empty) :
    constraintVec P = fun x ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ P.eqCon i x) := by
  rfl

@[simp]
theorem constraintVec_apply {E : Type*} {m : ℕ}
    (P : Optimization.NonlinearProgram E (Fin m) Empty) (x : E) (i : Fin m) :
    constraintVec P x i = P.eqCon i x := by
  rfl

section Deriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet derivative of `constraintVec P` at `x` when every component constraint is
differentiable at `x`. -/
theorem hasFDerivAt_constraintVec {m : ℕ}
    (P : Optimization.NonlinearProgram E (Fin m) Empty) {x : E}
    (hEq : ∀ i : Fin m, DifferentiableAt ℝ (P.eqCon i) x) :
    HasFDerivAt (constraintVec P)
      ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ fderiv ℝ (P.eqCon i) x)) x := by
  have hpi : HasFDerivAt (fun y : E ↦ fun i : Fin m ↦ P.eqCon i y)
      (ContinuousLinearMap.pi fun i ↦ fderiv ℝ (P.eqCon i) x) x :=
    hasFDerivAt_pi.2 fun i ↦ (hEq i).hasFDerivAt
  have heq : constraintVec P =
      (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap ∘
        (fun y : E ↦ fun i : Fin m ↦ P.eqCon i y) := by
    ext y i
    rfl
  rw [heq]
  exact ((EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp x hpi

/-- Explicit coordinate formula for `fderiv ℝ (constraintVec P) x`. -/
theorem fderiv_constraintVec_apply {m : ℕ}
    (P : Optimization.NonlinearProgram E (Fin m) Empty) {x : E}
    (hEq : ∀ i : Fin m, DifferentiableAt ℝ (P.eqCon i) x) (v : E) (i : Fin m) :
    fderiv ℝ (constraintVec P) x v i = fderiv ℝ (P.eqCon i) x v := by
  rw [(hasFDerivAt_constraintVec P hEq).fderiv]
  rfl

end Deriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Explicit adjoint formula for `fderiv ℝ (constraintVec P) x`:
`J_F(x)^* λ = ∑ i, λ_i • ∇(P.eqCon i)(x)`. -/
theorem adjoint_fderiv_constraintVec_apply {m : ℕ}
    (P : Optimization.NonlinearProgram E (Fin m) Empty) {x : E}
    (hEq : ∀ i : Fin m, DifferentiableAt ℝ (P.eqCon i) x)
    (lam : EuclideanSpace ℝ (Fin m)) :
    (fderiv ℝ (constraintVec P) x).adjoint lam =
      ∑ i : Fin m, lam i • gradient (P.eqCon i) x := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_constraintVec_apply P hEq v i, real_inner_smul_left, real_inner_eq_re_inner]
  have hgrad : fderiv ℝ (P.eqCon i) x v = ⟪gradient (P.eqCon i) x, v⟫ := by
    rw [(hEq i).hasGradientAt.hasFDerivAt.fderiv]
    rfl
  rw [hgrad]
  simp [mul_comm]

/-- LICQ for an equality-constrained `Optimization.NonlinearProgram E (Fin m) Empty` is
equivalent to injectivity of `(fderiv ℝ (constraintVec P) x).adjoint`. -/
theorem hasLICQ_iff_injective_adjoint {m : ℕ}
    (P : Optimization.NonlinearProgram E (Fin m) Empty) {x : E}
    (hEq : ∀ i : Fin m, DifferentiableAt ℝ (P.eqCon i) x) :
    P.HasLICQ x ↔ Function.Injective (fderiv ℝ (constraintVec P) x).adjoint := by
  rw [P.hasLICQ_iff_forall_sum_eq_zero x, injective_iff_map_eq_zero]
  constructor
  · intro hlicq lam hlam
    have hsum_grad : ∑ i : Fin m, lam i • gradient (P.eqCon i) x = 0 := by
      rwa [← adjoint_fderiv_constraintVec_apply P hEq lam]
    have hsum_fderiv : (∑ i : Fin m, lam i • fderiv ℝ (P.eqCon i) x) +
        (∑ j : Empty, (isEmptyElim j : ℝ) • fderiv ℝ (P.ineqCon j) x) = 0 := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      have hmap := congr_arg (InnerProductSpace.toDual ℝ E) hsum_grad
      simpa [map_sum, map_smul] using hmap
    have hzero := (hlicq (fun i ↦ lam i) isEmptyElim (fun j ↦ j.elim) hsum_fderiv).1
    ext i
    exact congr_fun hzero i
  · intro hinj μ lam _ hsum
    refine ⟨?_, funext fun j ↦ j.elim⟩
    have hsum_eq : ∑ i : Fin m, μ i • fderiv ℝ (P.eqCon i) x = 0 := by
      simpa using hsum
    have hsum_grad : ∑ i : Fin m, μ i • gradient (P.eqCon i) x = 0 := by
      apply (InnerProductSpace.toDual ℝ E).injective
      simpa [map_sum, map_smul] using hsum_eq
    let v : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm μ
    have hv0 : v = 0 := by
      apply hinj
      rw [adjoint_fderiv_constraintVec_apply P hEq v]
      exact hsum_grad
    ext i
    exact congr_fun (congr_arg WithLp.ofLp hv0) i

/-- Existence of KKT multipliers for `Optimization.NonlinearProgram E (Fin m) Empty` is
equivalent to `IsFirstOrderSol P.obj (constraintVec P) x`. -/
theorem exists_isKKTPoint_iff_isFirstOrderSol {m : ℕ}
    (P : Optimization.NonlinearProgram E (Fin m) Empty) {x : E}
    (hEq : ∀ i : Fin m, DifferentiableAt ℝ (P.eqCon i) x) :
    (∃ μ : Fin m → ℝ, P.IsKKTPoint x μ isEmptyElim) ↔
      IsFirstOrderSol P.obj (constraintVec P) x := by
  constructor
  · rintro ⟨μ, hkkt⟩
    rw [P.isKKTPoint_iff_gradient x μ isEmptyElim] at hkkt
    rcases hkkt with ⟨hfeas, _, _, hstat⟩
    let lam : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ -μ i)
    refine ⟨lam, ?_, ?_⟩
    · rw [adjoint_fderiv_constraintVec_apply P hEq lam]
      have hstat' : gradient P.obj x - ∑ i : Fin m, μ i • gradient (P.eqCon i) x = 0 := by
        simpa using hstat
      have hneg : ∑ i : Fin m, lam i • gradient (P.eqCon i) x =
          -(∑ i : Fin m, μ i • gradient (P.eqCon i) x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (-μ i) • gradient (P.eqCon i) x = -(μ i • gradient (P.eqCon i) x)
        rw [neg_smul]
      rw [hneg, ← sub_eq_add_neg]
      exact hstat'
    · ext i
      exact hfeas.1 i
  · rintro ⟨lam, hstat, hfeas⟩
    refine ⟨fun i ↦ -(lam i), ?_⟩
    rw [P.isKKTPoint_iff_gradient]
    refine ⟨⟨fun i ↦ ?_, fun j ↦ j.elim⟩, fun j ↦ j.elim, fun j ↦ j.elim, ?_⟩
    · have hi := congr_fun (congr_arg WithLp.ofLp hfeas) i
      simpa [constraintVec_apply] using hi
    · rw [adjoint_fderiv_constraintVec_apply P hEq lam] at hstat
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      have hneg : ∑ i : Fin m, (-lam i) • gradient (P.eqCon i) x =
          -(∑ i : Fin m, lam i • gradient (P.eqCon i) x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [neg_smul]
      rw [hneg, sub_neg_eq_add]
      exact hstat

end NonlinearProgramBridge

/-! ### Non-vacuity witness on a nonconvex nonlinear problem in `EuclideanSpace ℝ (Fin 2)` -/

section NonconvexFin2Witness

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 := EuclideanSpace.proj (𝕜 := ℝ) i

/-- Nonconvex quartic objective `f(x_0, x_1) = ((x_0 - 1)^2 - 1/4)^2 + x_1^2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def exObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x 0 - 1) ^ 2 - 1 / 4) ^ 2 + (x 1) ^ 2

/-- Definitional unfolding of `exObj`. -/
theorem exObj_def :
    exObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ ((x 0 - 1) ^ 2 - 1 / 4) ^ 2 + (x 1) ^ 2 := by
  rfl

@[simp]
theorem exObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exObj x = ((x 0 - 1) ^ 2 - 1 / 4) ^ 2 + (x 1) ^ 2 := by
  rfl

/-- Nonlinear circle equality constraint `F(x_0, x_1) = x_0^2 + x_1^2 - 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
def exCon (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 - 1

/-- Definitional unfolding of `exCon`. -/
theorem exCon_def : exCon = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + (x 1) ^ 2 - 1 := by
  rfl

@[simp]
theorem exCon_apply (x : EuclideanSpace ℝ (Fin 2)) :
    exCon x = (x 0) ^ 2 + (x 1) ^ 2 - 1 := by
  rfl

/-- Compact convex box `[1/2, 2] × [-1, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def exSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1}

/-- Definitional unfolding of `exSet`. -/
theorem exSet_def :
    exSet = {x : EuclideanSpace ℝ (Fin 2) |
      (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1} := by
  rfl

@[simp]
theorem mem_exSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ exSet ↔ (1 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 2 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 := by
  rfl

/-- Stationary KKT point `(1, 0)` on the unit circle in `EuclideanSpace ℝ (Fin 2)`. -/
def xStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Definitional unfolding of `xStar`. -/
theorem xStar_def : xStar = WithLp.toLp 2 ![1, 0] := by rfl

@[simp]
theorem xStar_apply_zero : xStar 0 = 1 := by rfl

@[simp]
theorem xStar_apply_one : xStar 1 = 0 := by rfl

private lemma r2_norm_sq (x : R2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma r2_inner (x y : R2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

private lemma exCon_eq_norm_sq_sub (x : R2) : exCon x = ‖x‖ ^ 2 - 1 := by
  rw [exCon_apply, r2_norm_sq]

/-- `exObj` is `C^2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_exObj : ContDiff ℝ 2 exObj := by
  rw [exObj_def]
  exact (((((proj2 0).contDiff.sub contDiff_const).pow 2).sub contDiff_const).pow 2).add
    ((proj2 1).contDiff.pow 2)

/-- `exCon` is `C^2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_exCon : ContDiff ℝ 2 exCon := by
  rw [exCon_def]
  exact (((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)).sub contDiff_const

/-- `exObj` is genuinely nonconvex on `exSet`. -/
theorem not_convexOn_exObj : ¬ ConvexOn ℝ exSet exObj := by
  intro hconv
  let a : R2 := WithLp.toLp 2 ![1 / 2, 0]
  let b : R2 := WithLp.toLp 2 ![3 / 2, 0]
  have ha : a ∈ exSet := by
    rw [mem_exSet_iff]
    norm_num [a]
  have hb : b ∈ exSet := by
    rw [mem_exSet_iff]
    norm_num [b]
  have hineq := hconv.2 ha hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = xStar := by
    ext i
    fin_cases i <;> norm_num [a, b, xStar]
  rw [hmid] at hineq
  have hx : exObj xStar = (1 / 16 : ℝ) := by norm_num [exObj_apply]
  have hva : exObj a = 0 := by norm_num [exObj_apply, a]
  have hvb : exObj b = 0 := by norm_num [exObj_apply, b]
  rw [hx, hva, hvb] at hineq
  norm_num at hineq

private lemma hasGradientAt_exObj (x : R2) :
    HasGradientAt exObj (WithLp.toLp 2 ![4 * (x 0 - 1) ^ 3 - (x 0 - 1), 2 * x 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt, exObj_def]
  have h0 : HasFDerivAt (fun y : R2 ↦ ((y 0 - 1) ^ 2 - 1 / 4) ^ 2)
      ((4 * (x 0 - 1) ^ 3 - (x 0 - 1)) • proj2 0) x := by
    have h1 := (((((proj2 0).hasFDerivAt (x := x)).sub_const (1 : ℝ)).pow 2).sub_const
      (1 / 4 : ℝ)).pow 2
    have hf' : (2 • ((proj2 0 x - 1) ^ 2 - 1 / 4) ^ (2 - 1)) •
        ((2 • (proj2 0 x - 1) ^ (2 - 1)) • proj2 0) =
        (4 * (x 0 - 1) ^ 3 - (x 0 - 1)) • proj2 0 := by
      ext v
      simp [proj2]
      ring
    rwa [hf'] at h1
  have h1 : HasFDerivAt (fun y : R2 ↦ (y 1) ^ 2) ((2 * x 1) • proj2 1) x := by
    have h2 := ((proj2 1).hasFDerivAt (x := x)).pow 2
    have hf' : (2 • (proj2 1) x ^ (2 - 1)) • proj2 1 = (2 * x 1) • proj2 1 := by
      ext v
      simp [proj2]
    rwa [hf'] at h2
  convert h0.add h1 using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, r2_inner, add_apply,
    smul_apply, smul_eq_mul, proj2]
  simp

private lemma gradient_exObj (x : R2) :
    gradient exObj x = WithLp.toLp 2 ![4 * (x 0 - 1) ^ 3 - (x 0 - 1), 2 * x 1] :=
  (hasGradientAt_exObj x).gradient

private lemma hasFDerivAt_exCon (x : R2) :
    HasFDerivAt exCon (innerSL ℝ ((2 : ℝ) • x)) x := by
  have heq : exCon = fun y : R2 ↦ ‖y‖ ^ 2 - 1 := funext exCon_eq_norm_sq_sub
  rw [heq]
  have hsq : HasFDerivAt (fun y : R2 ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasFDerivAt_id x).norm_sq
  convert hsq.sub_const (1 : ℝ) using 1
  ext v
  simp

private lemma fderiv_exCon (x : R2) :
    fderiv ℝ exCon x = innerSL ℝ ((2 : ℝ) • x) :=
  (hasFDerivAt_exCon x).fderiv

private lemma adjoint_fderiv_exCon (x : R2) (t : ℝ) :
    (fderiv ℝ exCon x).adjoint t = (2 * t) • x := by
  rw [fderiv_exCon]
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [innerSL_apply_apply, real_inner_smul_left, RCLike.inner_apply, conj_trivial]
  ring

/-- `Assumption1` holds for `exObj` (every sublevel set is compact). -/
theorem assumption1_ex : Assumption1 exObj := by
  refine assumption1_of_sublevel_subset_closedBall contDiff_exObj.continuous fun α ↦ ?_
  refine ⟨Real.sqrt (max 0 (4 * α + 10)), fun x hx ↦ ?_⟩
  rw [exObj_apply] at hx
  have hlb : (x 0) ^ 2 / 4 + (x 1) ^ 2 / 4 - 5 / 2 ≤
      ((x 0 - 1) ^ 2 - 1 / 4) ^ 2 + (x 1) ^ 2 := by
    nlinarith [sq_nonneg ((x 0 - 1) ^ 2 - 1 / 2), sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
  have hsq : ‖x‖ ^ 2 ≤ max 0 (4 * α + 10) := by
    rw [r2_norm_sq]
    exact le_trans (by linarith) (le_max_right 0 (4 * α + 10))
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (max 0 (4 * α + 10)) := Real.sqrt_le_sqrt hsq

/-- `Assumption2` holds for `(exObj, exCon)` on the compact convex box `exSet` with
constants `M_F = 5`, `L_f = 11`, `L_F = 2`. -/
theorem assumption2_ex : Assumption2 exObj exCon exSet 5 11 2 := by
  have hconv : Convex ℝ exSet := by
    intro x hx y hy a b ha hb hab
    rw [mem_exSet_iff] at hx hy ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (1 / 2 : ℝ) ≤ a * x 0 + b * y 0; nlinarith
    · change a * x 0 + b * y 0 ≤ 2; nlinarith
    · change -1 ≤ a * x 1 + b * y 1; nlinarith
    · change a * x 1 + b * y 1 ≤ 1; nlinarith
  have hcomp : IsCompact exSet := by
    have hclosed : IsClosed exSet := by
      have heq : exSet =
          ({x : R2 | (1 / 2 : ℝ) ≤ proj2 0 x} ∩ {x : R2 | proj2 0 x ≤ 2}) ∩
          ({x : R2 | -1 ≤ proj2 1 x} ∩ {x : R2 | proj2 1 x ≤ 1}) := by
        ext x
        simp [exSet_def, proj2, and_assoc]
      rw [heq]
      exact ((isClosed_le continuous_const (proj2 0).continuous).inter
        (isClosed_le (proj2 0).continuous continuous_const)).inter
        ((isClosed_le continuous_const (proj2 1).continuous).inter
        (isClosed_le (proj2 1).continuous continuous_const))
    have hsub : exSet ⊆ Metric.closedBall (0 : R2) 3 := by
      intro x hx
      rw [mem_exSet_iff] at hx
      rw [Metric.mem_closedBall, dist_zero_right]
      have hr : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := r2_norm_sq x
      nlinarith [norm_nonneg x]
    exact (isCompact_closedBall (0 : R2) 3).of_isClosed_subset hclosed hsub
  refine ⟨hconv, hcomp, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [mem_exSet_iff] at hx hy
    set u₁ : ℝ := x 0 - 1
    set u₂ : ℝ := y 0 - 1
    set c : ℝ := 4 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2) - 1
    have hu₁ : -(1 / 2 : ℝ) ≤ u₁ ∧ u₁ ≤ 1 := by constructor <;> linarith [hx.1, hx.2.1]
    have hu₂ : -(1 / 2 : ℝ) ≤ u₂ ∧ u₂ ≤ 1 := by constructor <;> linarith [hy.1, hy.2.1]
    have hquad_nonneg : 0 ≤ u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 := by
      nlinarith [sq_nonneg (u₁ + u₂ / 2), sq_nonneg u₂]
    have hquad_le : u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 ≤ 3 := by
      have h1 : u₁ ^ 2 ≤ 1 := by nlinarith [hu₁.1, hu₁.2]
      have h2 : u₂ ^ 2 ≤ 1 := by nlinarith [hu₂.1, hu₂.2]
      nlinarith [sq_nonneg (u₁ - u₂)]
    have hc_sq : c ^ 2 ≤ 121 := by
      have hc_lo : -11 ≤ c := by dsimp [c]; linarith
      have hc_hi : c ≤ 11 := by dsimp [c]; linarith
      nlinarith
    have hcoord0 : (gradient exObj x - gradient exObj y) 0 = (x 0 - y 0) * c := by
      simp only [gradient_exObj, PiLp.sub_apply, Matrix.cons_val_zero]
      dsimp [c, u₁, u₂]
      ring
    have hcoord1 : (gradient exObj x - gradient exObj y) 1 = 2 * (x 1 - y 1) := by
      simp only [gradient_exObj, PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hsq : ‖gradient exObj x - gradient exObj y‖ ^ 2 ≤ (11 * ‖x - y‖) ^ 2 := by
      rw [r2_norm_sq, hcoord0, hcoord1, mul_pow (11 : ℝ), r2_norm_sq]
      have h0 : ((x 0 - y 0) * c) ^ 2 ≤ 121 * (x 0 - y 0) ^ 2 := by
        rw [mul_pow]
        nlinarith [sq_nonneg (x 0 - y 0)]
      have h1 : (2 * (x 1 - y 1)) ^ 2 ≤ 121 * (x 1 - y 1) ^ 2 := by
        nlinarith [sq_nonneg (x 1 - y 1)]
      simp only [PiLp.sub_apply]
      linarith
    nlinarith [norm_nonneg (gradient exObj x - gradient exObj y), norm_nonneg (x - y)]
  · intro x hx
    rw [mem_exSet_iff] at hx
    rw [fderiv_exCon, innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hr : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := r2_norm_sq x
    nlinarith [norm_nonneg x]
  · intro x _ y _
    rw [fderiv_exCon, fderiv_exCon, ← map_sub, innerSL_apply_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
  · intro x hx t₁ t₂ ht
    rw [mem_exSet_iff] at hx
    rw [adjoint_fderiv_exCon, adjoint_fderiv_exCon] at ht
    have h0 := congr_arg (fun z : R2 ↦ z 0) ht
    simp only [PiLp.smul_apply, smul_eq_mul] at h0
    have hx0 : x 0 ≠ 0 := by linarith
    nlinarith

/-- `Assumption3` holds for `(exObj, exCon)` with `ᾱ = 83`. -/
theorem assumption3_ex : Assumption3 exObj exCon 83 := by
  intro x hx
  rw [exCon_apply, Real.norm_eq_abs] at hx
  have hle : (x 0) ^ 2 + (x 1) ^ 2 ≤ 2 := by linarith [(abs_le.1 hx).2]
  have hx0_sq : (x 0) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (x 1)]
  have hx1_sq : (x 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (x 0)]
  have hu_sq : (x 0 - 1) ^ 2 ≤ 9 := by nlinarith [hx0_sq, sq_nonneg (x 0 + 1)]
  have hw_sq : ((x 0 - 1) ^ 2 - 1 / 4) ^ 2 ≤ 81 := by
    nlinarith [hu_sq, sq_nonneg (x 0 - 1)]
  rw [exObj_apply]
  linarith [hw_sq, hx1_sq]

/-- Global infimum `\bar{f} = \inf_x exObj(x) = 0`. -/
theorem fInf_ex : fInf exObj = 0 := by
  rw [fInf_def]
  apply le_antisymm
  · have hbdd : BddBelow (Set.range exObj) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x, rfl⟩
      rw [exObj_apply]
      positivity
    refine csInf_le hbdd ⟨WithLp.toLp 2 ![1 / 2, 0], ?_⟩
    norm_num [exObj_apply]
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    rw [exObj_apply]
    positivity

/-- `xStar = (1, 0)` is an exact first-order (KKT) solution for `(exObj, exCon)`. -/
theorem isFirstOrderSol_ex : IsFirstOrderSol exObj exCon xStar := by
  refine ⟨0, ?_, by norm_num [exCon_apply]⟩
  rw [map_zero, add_zero, gradient_exObj]
  ext i
  fin_cases i <;> norm_num

/-- `xStar` is a fixed point of `lqpStep exObj exCon 6 200`, yielding a constant LQP sequence. -/
theorem isLQPSequence_ex :
    IsLQPSequence exObj exCon 6 1 (fun _ ↦ xStar) (fun _ ↦ 200) := by
  have hpg : penaltyGrad exObj exCon 6 xStar = 0 := by
    rw [penaltyGrad_apply, show exCon xStar = 0 by norm_num [exCon_apply], map_zero, smul_zero,
      add_zero, gradient_exObj]
    ext i
    fin_cases i <;> norm_num
  have hstep : lqpStep exObj exCon 6 200 xStar = xStar := by
    have h0 : lqpOp exCon 6 200 xStar (lqpStep exObj exCon 6 200 xStar - xStar) =
        lqpOp exCon 6 200 xStar 0 := by
      rw [lqpOp_lqpStep_sub (by norm_num) (by norm_num), hpg, neg_zero, map_zero]
    exact sub_eq_zero.1 (lqpOp_injective (by norm_num) (by norm_num) xStar h0)
  refine ⟨by norm_num, by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ hstep.symm, fun _ ↦ ?_⟩
  simp [penaltyFn_apply]

private lemma kl_grad_sq_lower_bound {u v : ℝ} (huv : u ^ 2 + v ^ 2 < 1 / 400) :
    (1 / 5 : ℝ) * (u ^ 2 + v ^ 2) ≤
      ((23 + 36 * u + 16 * u ^ 2 + 12 * v ^ 2) * u + 12 * v ^ 2) ^ 2 +
      ((2 + 24 * u + 12 * u ^ 2 + 12 * v ^ 2) * v) ^ 2 := by
  have hu_lo : -(1 / 20 : ℝ) < u := by nlinarith only [huv, sq_nonneg v]
  have hv_sq : v ^ 2 < 1 / 400 := by linarith only [huv, sq_nonneg u]
  set c0 : ℝ := 23 + 36 * u + 16 * u ^ 2 + 12 * v ^ 2
  set c1 : ℝ := 2 + 24 * u + 12 * u ^ 2 + 12 * v ^ 2
  have hc0 : 20 ≤ c0 := by dsimp [c0]; linarith only [hu_lo, sq_nonneg u, sq_nonneg v]
  have hc1 : 4 / 5 ≤ c1 := by dsimp [c1]; linarith only [hu_lo, sq_nonneg u, sq_nonneg v]
  have h1sq : (16 / 25 : ℝ) * v ^ 2 ≤ (c1 * v) ^ 2 := by
    have hc1sq : (16 / 25 : ℝ) ≤ c1 ^ 2 := by nlinarith only [hc1]
    have hmul : (16 / 25 : ℝ) * v ^ 2 ≤ c1 ^ 2 * v ^ 2 :=
      mul_le_mul_of_nonneg_right hc1sq (sq_nonneg v)
    linarith only [hmul, show (c1 * v) ^ 2 = c1 ^ 2 * v ^ 2 by ring]
  by_cases hu0 : 0 ≤ u
  · have hlin : 20 * u ≤ c0 * u + 12 * v ^ 2 := by
      have hmul : 20 * u ≤ c0 * u := mul_le_mul_of_nonneg_right hc0 hu0
      linarith only [hmul, sq_nonneg v]
    have h0sq : 400 * u ^ 2 ≤ (c0 * u + 12 * v ^ 2) ^ 2 := by nlinarith only [hlin, hu0]
    linarith only [h0sq, h1sq, sq_nonneg u, sq_nonneg v]
  · push Not at hu0
    by_cases hcase : 12 * v ^ 2 ≤ -10 * u
    · have hlin : c0 * u + 12 * v ^ 2 ≤ 10 * u := by
        have hmul : c0 * u ≤ 20 * u := mul_le_mul_of_nonpos_right hc0 hu0.le
        linarith only [hmul, hcase]
      have h0sq : 100 * u ^ 2 ≤ (c0 * u + 12 * v ^ 2) ^ 2 := by nlinarith only [hlin, hu0]
      linarith only [h0sq, h1sq, sq_nonneg u, sq_nonneg v]
    · push Not at hcase
      have h1 : 100 * u ^ 2 ≤ 144 * v ^ 4 := by
        have hpos : 0 < -10 * u := by linarith only [hu0]
        have hsq : (-10 * u) ^ 2 ≤ (12 * v ^ 2) ^ 2 := by nlinarith only [hcase, hpos]
        linarith only [hsq, show (-10 * u) ^ 2 = 100 * u ^ 2 by ring,
          show (12 * v ^ 2) ^ 2 = 144 * v ^ 4 by ring]
      have h2 : v ^ 4 ≤ (1 / 400) * v ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hv_sq.le (sq_nonneg v)
        linarith only [hmul, show v ^ 2 * v ^ 2 = v ^ 4 by ring]
      have hu_sq_le : u ^ 2 ≤ v ^ 2 := by linarith only [h1, h2, sq_nonneg v]
      linarith only [h1sq, hu_sq_le, sq_nonneg (c0 * u + 12 * v ^ 2), sq_nonneg v]

/-- The penalty objective `penaltyFn exObj exCon 6` satisfies the smooth Kurdyka-Lojasiewicz
property at `xStar` with desingularizing function `TauCeti.lojasiewiczProfile 12 (1 / 2)`
(exponent `1 / 2`). -/
theorem hasSmoothKLAt_ex :
    HasSmoothKLAt (penaltyFn exObj exCon 6) xStar
      (TauCeti.lojasiewiczProfile 12 (1 / 2)) := by
  refine ⟨1 / 20, 1, by norm_num,
    TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos (by norm_num) (by norm_num),
    fun y hy ↦ by rw [Set.mem_singleton_iff.1 hy], ?_⟩
  intro y hy x hxdist hgt _
  rw [Set.mem_singleton_iff.1 hy] at hxdist
  have hP0 : penaltyFn exObj exCon 6 xStar = 1 / 16 := by
    norm_num [penaltyFn_apply, exObj_apply, exCon_apply]
  rw [hP0] at hgt ⊢
  have hpos : 0 < penaltyFn exObj exCon 6 x - 1 / 16 := sub_pos.2 hgt
  let u : ℝ := x 0 - 1
  let v : ℝ := x 1
  have hdist_sq : u ^ 2 + v ^ 2 < 1 / 400 := by
    have hnorm_sq : ‖x - xStar‖ ^ 2 = u ^ 2 + v ^ 2 := by
      rw [r2_norm_sq]
      simp [u, v, xStar]
    rw [← hnorm_sq]
    nlinarith only [hxdist, norm_nonneg (x - xStar)]
  have hP_le : penaltyFn exObj exCon 6 x - 1 / 16 ≤ 13 * (u ^ 2 + v ^ 2) := by
    rw [penaltyFn_apply, exObj_apply, exCon_apply, Real.norm_eq_abs, sq_abs]
    have hF : (x 0) ^ 2 + (x 1) ^ 2 - 1 = 2 * u + (u ^ 2 + v ^ 2) := by dsimp [u, v]; ring
    rw [hF]
    have hexp :
        ((u ^ 2 - 1 / 4) ^ 2 + v ^ 2 + (6 / 2) * (2 * u + (u ^ 2 + v ^ 2)) ^ 2) - 1 / 16 =
          (23 / 2) * u ^ 2 + v ^ 2 + u ^ 4 + 12 * u * (u ^ 2 + v ^ 2) +
            3 * (u ^ 2 + v ^ 2) ^ 2 := by
      ring
    have hsq1 : u ^ 4 ≤ (1 / 400) * (u ^ 2 + v ^ 2) := by
      nlinarith only [hdist_sq, sq_nonneg u, sq_nonneg v, sq_nonneg (u * v)]
    have hsq2 : 12 * u * (u ^ 2 + v ^ 2) ≤ (3 / 5) * (u ^ 2 + v ^ 2) := by
      have hu_hi : u < 1 / 20 := by nlinarith only [hdist_sq, sq_nonneg v]
      nlinarith only [hu_hi, sq_nonneg u, sq_nonneg v]
    have hsq3 : (u ^ 2 + v ^ 2) ^ 2 ≤ (1 / 400) * (u ^ 2 + v ^ 2) := by
      nlinarith only [hdist_sq, sq_nonneg u, sq_nonneg v]
    change ((u ^ 2 - 1 / 4) ^ 2 + v ^ 2 +
        (6 / 2) * (2 * u + (u ^ 2 + v ^ 2)) ^ 2) - 1 / 16 ≤ 13 * (u ^ 2 + v ^ 2)
    linarith only [hexp, hsq1, hsq2, hsq3, sq_nonneg u, sq_nonneg v]
  have hgrad_eq : gradient (penaltyFn exObj exCon 6) x = penaltyGrad exObj exCon 6 x :=
    gradient_penaltyFn (contDiff_exObj.differentiable (by simp) x)
      (contDiff_exCon.differentiable (by simp) x)
  have hgnorm_sq : (1 / 5 : ℝ) * (u ^ 2 + v ^ 2) ≤
      ‖gradient (penaltyFn exObj exCon 6) x‖ ^ 2 := by
    rw [hgrad_eq, r2_norm_sq]
    have hg0 : penaltyGrad exObj exCon 6 x 0 =
        (23 + 36 * u + 16 * u ^ 2 + 12 * v ^ 2) * u + 12 * v ^ 2 := by
      rw [penaltyGrad_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_exObj,
        adjoint_fderiv_exCon, exCon_apply, Matrix.cons_val_zero]
      have hx0 : x 0 = u + 1 := by dsimp [u]; ring
      rw [hx0]
      dsimp [v]
      ring
    have hg1 : penaltyGrad exObj exCon 6 x 1 =
        (2 + 24 * u + 12 * u ^ 2 + 12 * v ^ 2) * v := by
      rw [penaltyGrad_apply]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_exObj,
        adjoint_fderiv_exCon, exCon_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hx0 : x 0 = u + 1 := by dsimp [u]; ring
      rw [hx0]
      dsimp [v]
      ring
    rw [hg0, hg1]
    exact kl_grad_sq_lower_bound hdist_sq
  rw [TauCeti.deriv_lojasiewiczProfile (by norm_num) hpos]
  have hrpow : (penaltyFn exObj exCon 6 x - 1 / 16) ^ (-(1 / 2 : ℝ)) =
      (Real.sqrt (penaltyFn exObj exCon 6 x - 1 / 16))⁻¹ := by
    rw [Real.rpow_neg hpos.le, Real.sqrt_eq_rpow]
  rw [hrpow]
  have hsqrt_pos : 0 < Real.sqrt (penaltyFn exObj exCon 6 x - 1 / 16) := Real.sqrt_pos.2 hpos
  have hsqrt_le : Real.sqrt (penaltyFn exObj exCon 6 x - 1 / 16) ≤
      12 * ‖gradient (penaltyFn exObj exCon 6) x‖ := by
    have hsq : penaltyFn exObj exCon 6 x - 1 / 16 ≤
        (12 * ‖gradient (penaltyFn exObj exCon 6) x‖) ^ 2 := by
      linarith only [hP_le, hgnorm_sq, sq_nonneg ‖gradient (penaltyFn exObj exCon 6) x‖]
    calc Real.sqrt (penaltyFn exObj exCon 6 x - 1 / 16)
        ≤ Real.sqrt ((12 * ‖gradient (penaltyFn exObj exCon 6) x‖) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = 12 * ‖gradient (penaltyFn exObj exCon 6) x‖ :=
          Real.sqrt_sq (by positivity)
  have hmul : 1 ≤ (Real.sqrt (penaltyFn exObj exCon 6 x - 1 / 16))⁻¹ *
      (12 * ‖gradient (penaltyFn exObj exCon 6) x‖) := by
    rw [inv_mul_eq_div, one_le_div hsqrt_pos]
    exact hsqrt_le
  linarith only [hmul]

/-- Adaptive regularization threshold `\eqref{eq_assu}` for `exObj`, `exCon` at `ρ = 6` is
bounded by `β̄ = 200`. -/
theorem adaptiveBetaBound_ex :
    adaptiveBetaBound 11 2 6 (fInf exObj) (83 + 1 / 2) ≤ 200 := by
  rw [adaptiveBetaBound_apply, fInf_ex]
  have h1 : Real.sqrt (2 * 6) ≤ 4 := by
    calc Real.sqrt (2 * 6) ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 4 := Real.sqrt_sq (by norm_num)
  have h2 : Real.sqrt (83 + 1 / 2 - 0) ≤ 10 := by
    calc Real.sqrt (83 + 1 / 2 - 0) ≤ Real.sqrt (10 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 10 := Real.sqrt_sq (by norm_num)
  have hprod : Real.sqrt (2 * 6) * Real.sqrt (83 + 1 / 2 - 0) ≤ 4 * 10 :=
    mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num)
  linarith

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the nonconvex quartic objective
`exObj` with nonlinear circle constraint `exCon` on the compact convex box `exSet`, simultaneously
satisfying all standing hypotheses (`ContDiff ℝ 2`, nonconvexity, `Assumption1`, `Assumption2`,
`Assumption3`, initial feasibility bound, `IsLQPSequence`, iterate invariance in `exSet`,
adaptive regularization threshold `adaptiveBetaBound`, `IsFirstOrderSol`, and `HasSmoothKLAt`). -/
theorem nonvacuity_lqp_nonconvex_fin2 :
    ContDiff ℝ 2 exObj ∧ ContDiff ℝ 2 exCon ∧ ¬ ConvexOn ℝ exSet exObj ∧
      Assumption1 exObj ∧
      Assumption2 exObj exCon exSet 5 11 2 ∧
      Assumption3 exObj exCon 83 ∧
      0 < (1 / 2 : ℝ) ∧ (1 : ℝ) ≤ 6 ∧
      ‖exCon xStar‖ ^ 2 ≤ min 1 (2 * (1 / 2) / 6) ∧
      IsLQPSequence exObj exCon 6 1 (fun _ ↦ xStar) (fun _ ↦ 200) ∧
      (∀ k : ℕ, (fun _ : ℕ ↦ xStar) k ∈ exSet) ∧
      (∀ k ≥ 1, (fun _ : ℕ ↦ (200 : ℝ)) k ≤ 200) ∧
      adaptiveBetaBound 11 2 6 (fInf exObj) (83 + 1 / 2) ≤ 200 ∧
      IsFirstOrderSol exObj exCon xStar ∧
      HasSmoothKLAt (penaltyFn exObj exCon 6) xStar
        (TauCeti.lojasiewiczProfile 12 (1 / 2)) :=
  ⟨contDiff_exObj, contDiff_exCon, not_convexOn_exObj, assumption1_ex, assumption2_ex,
    assumption3_ex, by norm_num, by norm_num, by norm_num [exCon_apply], isLQPSequence_ex,
    fun _ ↦ by rw [mem_exSet_iff]; norm_num,
    fun _ _ ↦ le_rfl,
    adaptiveBetaBound_ex, isFirstOrderSol_ex, hasSmoothKLAt_ex⟩

private lemma gradient_const_mul {g : R2 → ℝ} (c : ℝ) {x : R2}
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ c * g y) x = c • gradient g x := by
  have h : HasGradientAt (fun y ↦ c * g y) (c • gradient g x) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact hg.hasGradientAt.hasFDerivAt.const_mul c
  exact h.gradient

private lemma fderiv_const_mul {g : R2 → ℝ} (c : ℝ) {x : R2}
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ c * g y) x = c • fderiv ℝ g x :=
  (hg.hasFDerivAt.const_mul c).fderiv

private lemma lojasiewiczProfile_half_eq_rpow {r : ℝ} (hr : 0 ≤ r) :
    TauCeti.lojasiewiczProfile (1 / 2) (1 / 2) r = r ^ (1 - (1 / 2 : ℝ)) := by
  rw [TauCeti.lojasiewiczProfile_eq_mul_rpow_of_nonneg (by norm_num) hr,
    show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, one_mul]

private lemma hasDerivAt_rpow_half {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) ((1 / 2 : ℝ) * r ^ (-(1 / 2 : ℝ))) r := by
  refine (TauCeti.hasDerivAt_lojasiewiczProfile (c := 1 / 2) (θ := 1 / 2)
    (by norm_num) hr).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs
  exact (lojasiewiczProfile_half_eq_rpow hs.le).symm

private lemma isDesingularizingOn_rpow_half {τ : ℝ} (hτ : 0 < τ) :
    TauCeti.IsDesingularizingOn τ (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) := by
  have hdes := TauCeti.isDesingularizingOn_lojasiewiczProfile hτ
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 1)
  have heq : Set.EqOn (TauCeti.lojasiewiczProfile (1 / 2) (1 / 2))
      (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) (Set.Ico 0 τ) :=
    fun _ hr ↦ lojasiewiczProfile_half_eq_rpow hr.1
  refine ⟨hτ, Real.zero_rpow (by norm_num), hdes.continuousOn.congr heq.symm,
    hdes.concaveOn.congr heq, fun r hr ↦ ?_⟩
  have hd := hasDerivAt_rpow_half hr.1
  exact ⟨hd.differentiableAt, hd.deriv.symm ▸ mul_pos (by norm_num) (Real.rpow_pos_of_pos hr.1 _)⟩

private lemma penaltyFn_scaled_eq (x : R2) :
    penaltyFn (fun y ↦ 576 * exObj y) (fun y ↦ 24 * exCon y) 6 x =
      576 * penaltyFn exObj exCon 6 x := by
  simp only [penaltyFn_apply, Real.norm_eq_abs, abs_mul]
  have h24 : |(24 : ℝ)| = 24 := by norm_num
  rw [h24]
  ring

private lemma hasSmoothKLAt_scaled :
    HasSmoothKLAt (penaltyFn (fun y ↦ 576 * exObj y) (fun y ↦ 24 * exCon y) 6) xStar
      (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) := by
  obtain ⟨ε, τ, hε_pos, hdes_ex, _, hkl_ex⟩ := hasSmoothKLAt_ex
  have hτ_pos : 0 < τ := hdes_ex.eta_pos
  refine ⟨ε, 576 * τ, hε_pos, isDesingularizingOn_rpow_half (by positivity),
    fun y hy ↦ by rw [Set.mem_singleton_iff.1 hy], ?_⟩
  intro y hy x hxdist hgt hlt
  rw [Set.mem_singleton_iff.1 hy] at hxdist
  have hP_eq : penaltyFn (fun y ↦ 576 * exObj y) (fun y ↦ 24 * exCon y) 6 =
      fun y ↦ 576 * penaltyFn exObj exCon 6 y := funext penaltyFn_scaled_eq
  have hgt_ex : penaltyFn exObj exCon 6 xStar < penaltyFn exObj exCon 6 x := by
    rw [penaltyFn_scaled_eq, penaltyFn_scaled_eq] at hgt
    linarith
  have hlt_ex : penaltyFn exObj exCon 6 x < penaltyFn exObj exCon 6 xStar + τ := by
    rw [penaltyFn_scaled_eq, penaltyFn_scaled_eq] at hlt
    linarith
  have hkl := hkl_ex xStar (Set.mem_singleton xStar) x hxdist hgt_ex hlt_ex
  have hd_pos : 0 < penaltyFn exObj exCon 6 x - penaltyFn exObj exCon 6 xStar := sub_pos.2 hgt_ex
  rw [TauCeti.deriv_lojasiewiczProfile (by norm_num) hd_pos] at hkl
  have hdiffP : DifferentiableAt ℝ (penaltyFn exObj exCon 6) x :=
    (hasGradientAt_penaltyFn (contDiff_exObj.differentiable (by simp) x)
      (contDiff_exCon.differentiable (by simp) x)).differentiableAt
  have hgrad : gradient (penaltyFn (fun y ↦ 576 * exObj y) (fun y ↦ 24 * exCon y) 6) x =
      (576 : ℝ) • gradient (penaltyFn exObj exCon 6) x := by
    rw [hP_eq]
    exact gradient_const_mul 576 hdiffP
  have hsub :
      penaltyFn (fun y ↦ 576 * exObj y) (fun y ↦ 24 * exCon y) 6 x -
        penaltyFn (fun y ↦ 576 * exObj y) (fun y ↦ 24 * exCon y) 6 xStar =
      576 * (penaltyFn exObj exCon 6 x - penaltyFn exObj exCon 6 xStar) := by
    rw [penaltyFn_scaled_eq, penaltyFn_scaled_eq]
    ring
  rw [hsub, (hasDerivAt_rpow_half (mul_pos (by norm_num) hd_pos)).deriv, hgrad, norm_smul,
    Real.norm_of_nonneg (by norm_num), Real.mul_rpow (by norm_num) hd_pos.le]
  have h576 : (576 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 24 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
      show (576 : ℝ) = 24 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h576]
  have hmul :
      1 / 2 * (1 / 24 * (penaltyFn exObj exCon 6 x - penaltyFn exObj exCon 6 xStar) ^
        (-(1 / 2 : ℝ))) * (576 * ‖gradient (penaltyFn exObj exCon 6) x‖) =
      12 * (penaltyFn exObj exCon 6 x - penaltyFn exObj exCon 6 xStar) ^ (-(1 / 2 : ℝ)) *
        ‖gradient (penaltyFn exObj exCon 6) x‖ := by
    ring
  rw [hmul]
  exact hkl

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for the scaled nonconvex problem
`(f̃, F̃) = (576 * exObj, 24 * exCon)` on `exSet`, simultaneously satisfying all hypotheses of
Theorem `\label{corollary}`, Part 2 (`KLRates.lean`) with `ν = 1 / 2` and the exact
unit-coefficient desingularizing profile `s ↦ s ^ (1 - 1 / 2)`. -/
theorem nonvacuity_kl_unit_profile_fin2 :
    let fS : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 576 * exObj x
    let FS : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 24 * exCon x
    ContDiff ℝ 2 fS ∧ ContDiff ℝ 2 FS ∧ ¬ ConvexOn ℝ exSet fS ∧
      Assumption1 fS ∧
      Assumption2 fS FS exSet 120 6336 48 ∧
      Assumption3 fS FS (576 * 83) ∧
      0 < (1 / 2 : ℝ) ∧ (1 : ℝ) ≤ 6 ∧
      ‖FS xStar‖ ^ 2 ≤ min 1 (2 * (1 / 2) / 6) ∧
      IsLQPSequence fS FS 6 576 (fun _ ↦ xStar) (fun _ ↦ 576 * 200) ∧
      (∀ k : ℕ, (fun _ : ℕ ↦ xStar) k ∈ exSet) ∧
      (∀ k ≥ 1, (fun _ : ℕ ↦ (576 * 200 : ℝ)) k ≤ 576 * 200) ∧
      adaptiveBetaBound 6336 48 6 (fInf fS) (576 * 83 + 1 / 2) ≤ 576 * 200 ∧
      IsFirstOrderSol fS FS xStar ∧
      HasSmoothKLAt (penaltyFn fS FS 6) xStar (fun s : ℝ ↦ s ^ (1 - (1 / 2 : ℝ))) := by
  intro fS FS
  have hcd_f : ContDiff ℝ 2 fS := contDiff_const.mul contDiff_exObj
  have hcd_F : ContDiff ℝ 2 FS := contDiff_const.mul contDiff_exCon
  have hnonconv : ¬ ConvexOn ℝ exSet fS := by
    intro hconv
    have hsmul : ConvexOn ℝ exSet ((1 / 576 : ℝ) • fS) := hconv.smul (by norm_num)
    have heq : ((1 / 576 : ℝ) • fS) = exObj := by
      ext x
      simp [fS]
    rw [heq] at hsmul
    exact not_convexOn_exObj hsmul
  have h1 : Assumption1 fS := by
    intro α
    have heq : {x : R2 | fS x ≤ α} = {x : R2 | exObj x ≤ α / 576} := by
      ext x
      simp only [Set.mem_ofPred_eq, fS]
      constructor <;> intro hx <;> linarith
    rw [heq]
    exact assumption1_ex (α / 576)
  have hgrad_fS : ∀ x : R2, gradient fS x = (576 : ℝ) • gradient exObj x := fun x ↦
    gradient_const_mul 576 (contDiff_exObj.differentiable (by simp) x)
  have hfderiv_FS : ∀ x : R2, fderiv ℝ FS x = (24 : ℝ) • fderiv ℝ exCon x := fun x ↦
    fderiv_const_mul 24 (contDiff_exCon.differentiable (by simp) x)
  have h2 : Assumption2 fS FS exSet 120 6336 48 := by
    rcases assumption2_ex with ⟨hconv, hcomp, _, _, _, hLf, hMF, hLF, hinj⟩
    refine ⟨hconv, hcomp, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      rw [hgrad_fS x, hgrad_fS y, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h := hLf x hx y hy
      linarith
    · intro x hx
      rw [hfderiv_FS x, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h := hMF x hx
      linarith
    · intro x hx y hy
      rw [hfderiv_FS x, hfderiv_FS y, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
      have h := hLF x hx y hy
      linarith
    · intro x hx t₁ t₂ ht
      rw [hfderiv_FS x, map_smul] at ht
      have ht' : (fderiv ℝ exCon x).adjoint t₁ = (fderiv ℝ exCon x).adjoint t₂ :=
        smul_right_injective R2 (show (24 : ℝ) ≠ 0 by norm_num) ht
      exact hinj x hx ht'
  have h3 : Assumption3 fS FS (576 * 83) := by
    intro x hx
    have hnorm : 24 * ‖exCon x‖ ≤ 1 := by
      simpa [FS, Real.norm_eq_abs, abs_mul] using hx
    have hle : exObj x ≤ 83 := assumption3_ex x (by linarith [norm_nonneg (exCon x)])
    change 576 * exObj x ≤ 576 * 83
    linarith
  have hgrad0 : gradient fS xStar = 0 := by
    rw [hgrad_fS, gradient_exObj]
    ext i
    fin_cases i <;> norm_num
  have hF0 : FS xStar = 0 := by norm_num [FS, exCon_apply]
  have hlqp : IsLQPSequence fS FS 6 576 (fun _ ↦ xStar) (fun _ ↦ 576 * 200) := by
    have hpg : penaltyGrad fS FS 6 xStar = 0 := by
      rw [penaltyGrad_apply, hgrad0, hF0, map_zero, smul_zero, add_zero]
    have hstep : lqpStep fS FS 6 (576 * 200) xStar = xStar := by
      have h0 : lqpOp FS 6 (576 * 200) xStar (lqpStep fS FS 6 (576 * 200) xStar - xStar) =
          lqpOp FS 6 (576 * 200) xStar 0 := by
        rw [lqpOp_lqpStep_sub (by norm_num) (by norm_num), hpg, neg_zero, map_zero]
      exact sub_eq_zero.1 (lqpOp_injective (by norm_num) (by norm_num) xStar h0)
    refine ⟨by norm_num, by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ hstep.symm, fun _ ↦ ?_⟩
    simp [penaltyFn_apply]
  have hfInf : fInf fS = 0 := by
    rw [fInf_def]
    apply le_antisymm
    · have hbdd : BddBelow (Set.range fS) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨x, rfl⟩
        change 0 ≤ 576 * exObj x
        rw [exObj_apply]
        positivity
      refine csInf_le hbdd ⟨WithLp.toLp 2 ![1 / 2, 0], ?_⟩
      norm_num [fS, exObj_apply]
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      change 0 ≤ 576 * exObj x
      rw [exObj_apply]
      positivity
  have hbeta : adaptiveBetaBound 6336 48 6 (fInf fS) (576 * 83 + 1 / 2) ≤ 576 * 200 := by
    rw [adaptiveBetaBound_apply, hfInf]
    have hsq1 : Real.sqrt (2 * 6) ≤ 4 := by
      calc Real.sqrt (2 * 6) ≤ Real.sqrt (4 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 4 := Real.sqrt_sq (by norm_num)
    have hsq2 : Real.sqrt (576 * 83 + 1 / 2 - 0) ≤ 240 := by
      calc Real.sqrt (576 * 83 + 1 / 2 - 0) ≤ Real.sqrt (240 ^ 2) :=
            Real.sqrt_le_sqrt (by norm_num)
        _ = 240 := Real.sqrt_sq (by norm_num)
    have hprod : Real.sqrt (2 * 6) * Real.sqrt (576 * 83 + 1 / 2 - 0) ≤ 4 * 240 :=
      mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by norm_num)
    linarith
  have hfos : IsFirstOrderSol fS FS xStar :=
    ⟨0, by rw [map_zero, add_zero, hgrad0], hF0⟩
  exact ⟨hcd_f, hcd_F, hnonconv, h1, h2, h3, by norm_num, by norm_num,
    by rw [hF0]; norm_num, hlqp,
    fun _ ↦ by rw [mem_exSet_iff]; norm_num,
    fun _ _ ↦ le_rfl,
    hbeta, hfos, hasSmoothKLAt_scaled⟩

end NonconvexFin2Witness

end

end Papers.arxiv_2402_15639
