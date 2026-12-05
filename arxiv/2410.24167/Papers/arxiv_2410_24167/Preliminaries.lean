module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Bosso, Marco Borghesi, Andrea
   Iannelli, Giuseppe Notarstefano, Andrew R. Teel, "Derivative-Free Data-Driven Control of
   Continuous-Time Linear Time-Invariant Systems", arXiv:2410.24167,
   https://arxiv.org/abs/2410.24167. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Hautus
import PaperLib.Optimization.FeedbackLinearization.Brunovsky
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Shared Control-Theoretic Preliminaries for Derivative-Free Data-Driven Control

This module develops the shared continuous-time LTI control foundations for the formalization of
Alessandro Bosso, Marco Borghesi, Andrea Iannelli, Giuseppe Notarstefano, and Andrew R. Teel,
*Derivative-Free Data-Driven Control of Continuous-Time Linear Time-Invariant Systems*
(`arXiv:2410.24167`), proved under standard Lean axioms on top of `Mathlib`, `TauCeti`, and
`PaperLib`:

1. **Continuous-time LTI trajectories and global exponential stability**: finite-horizon `[0, T]`
   and global `ℝ` input-state and input-output trajectory predicates
   (`IsInputStateTrajectoryOn`, `IsInputStateTrajectory`, `IsInputOutputTrajectoryOn`,
   `IsInputOutputTrajectory`), uniqueness of exponential scalar and diagonal solutions on `[0, T]`
   and `ℝ`, and global exponential stability `IsGloballyExpStable` deduced from Hurwitz stability.
2. **Sampled data batches and excitation**: column-sampled batch matrices `sampleBatch`, the
   stacked rank excitation condition `IsExcitingBatch`, and exact algebraic batch identities along
   continuous-time LTI trajectories.
3. **De Persis–Tesi data-driven LMI soundness and feasibility**: the state-feedback data LMI
   `IsDePersisTesiLMISol`, closed-loop Lyapunov factorization and Hurwitz stability soundness
   (`dePersisTesi_lmi_sound`), a general right-inverse construction for full-row-rank matrices
   over a field (`exists_right_inv_of_rank_eq_card_height`), and LMI feasibility under continuous
   stabilizability and excitation (`dePersisTesi_lmi_feasible`).
4. **Similarity invariance and Kalman observable subsystem ODE correspondence**: conjugation
   invariance of controllability, observability, Hurwitz stability, and continuous stabilizability,
   together with trajectory projection and continuous-input trajectory lifting along the Kalman
   observable quotient projection.

## Main declarations

- `IsInputStateTrajectoryOn`, `IsInputStateTrajectory`, `IsInputOutputTrajectoryOn`,
  `IsInputOutputTrajectory`, `IsGloballyExpStable`, `IsGloballyExpStable.of_isHurwitzStable`.
- `hasDerivWithinAt_exp_smul_eq`, `hasDerivWithinAt_diagonal_exp_eq`,
  `hasDerivAt_exp_smul_eq`, `hasDerivAt_diagonal_exp_eq`.
- `sampleBatch`, `IsExcitingBatch`, `sampleBatch_mulVec_add_mulVec`,
  `sampleBatch_eq_add_of_isInputStateTrajectoryOn`.
- `IsDePersisTesiLMISol`, `dePersisTesi_lyapunov_eq`, `dePersisTesi_lmi_sound`,
  `exists_right_inv_of_rank_eq_card_height`, `dePersisTesi_lmi_feasible`.
- `isHurwitzStable_conj_iff`, `isControllable_conj_iff`, `isObservable_conj_iff`,
  `isContinuousStabilizable_conj_iff`, `kalmanObservable_isInputStateTrajectory`,
  `kalmanObservable_isInputOutputTrajectory`, `exists_kalmanObservable_lift`,
  `exists_kalmanObservable_lift_on`.

## Source correspondence

Corresponds to `arxiv_continuous_time_data_driven.tex`,
Section `\ref{sec:problem}` (`\eqref{eq:plant_state}`, `\eqref{eq:batches}`,
`\eqref{eq:K}`, `\eqref{eq:LMI}`), together with the global exponential stability, similarity
invariance, and Kalman observable subsystem correspondence tools used in Sections
`\ref{sec:state_feedback}` and `\ref{sec:output_feedback}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_24167

open Matrix

/-! ### 1. Continuous-Time LTI Trajectories and Global Exponential Stability -/

section Trajectories

/-- A state curve `x : ℝ → n → ℝ` is an **input-state trajectory** on `[0, T]` of
`x'(t) = A x(t) + B u(t)` under input `u : ℝ → m → ℝ` if `HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t)
(Set.Icc 0 T) t` holds for every `t ∈ Set.Icc 0 T`. -/
def IsInputStateTrajectoryOn {n m : Type*} [Fintype n] [Fintype m]
    (T : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Icc 0 T) t

/-- Definitional unfolding of `IsInputStateTrajectoryOn`. -/
theorem isInputStateTrajectoryOn_def {n m : Type*} [Fintype n] [Fintype m]
    (T : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) :
    IsInputStateTrajectoryOn T A B u x =
      (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Icc 0 T) t) :=
  rfl

/-- Characterization of `IsInputStateTrajectoryOn`. -/
@[grind =]
theorem isInputStateTrajectoryOn_iff {n m : Type*} [Fintype n] [Fintype m]
    {T : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} :
    IsInputStateTrajectoryOn T A B u x ↔
      ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt x (A *ᵥ x t + B *ᵥ u t) (Set.Icc 0 T) t :=
  Iff.rfl

/-- A state curve `x : ℝ → n → ℝ` is a **global input-state trajectory** of
`x'(t) = A x(t) + B u(t)` under input `u : ℝ → m → ℝ` if `HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t`
holds for every `t : ℝ`. -/
def IsInputStateTrajectory {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t

/-- Definitional unfolding of `IsInputStateTrajectory`. -/
theorem isInputStateTrajectory_def {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) :
    IsInputStateTrajectory A B u x = (∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) :=
  rfl

/-- Characterization of `IsInputStateTrajectory`. -/
@[grind =]
theorem isInputStateTrajectory_iff {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} :
    IsInputStateTrajectory A B u x ↔ ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t :=
  Iff.rfl

/-- `IsInputStateTrajectory A B u x` agrees with `ODE.IsLinearSol` for
`LinearMap.toContinuousLinearMap A.mulVecLin` and forcing `fun t ↦ B *ᵥ u t`. -/
theorem isInputStateTrajectory_iff_isLinearSol {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u : ℝ → m → ℝ} {x : ℝ → n → ℝ} :
    IsInputStateTrajectory A B u x ↔
      ODE.IsLinearSol (LinearMap.toContinuousLinearMap A.mulVecLin) (fun t ↦ B *ᵥ u t) x := by
  rw [isInputStateTrajectory_iff, ODE.isLinearSol_iff]
  rfl

/-- Every global input-state trajectory restricts to an input-state trajectory on `[0, T]`. -/
theorem IsInputStateTrajectory.on {n m : Type*} [Fintype n] [Fintype m]
    {T : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u : ℝ → m → ℝ} {x : ℝ → n → ℝ}
    (hx : IsInputStateTrajectory A B u x) :
    IsInputStateTrajectoryOn T A B u x :=
  fun t _ ↦ (hx t).hasDerivWithinAt

/-- An output curve `y : ℝ → p → ℝ` is an **input-output trajectory** on `[0, T]` of `(A, B, C)`
under input `u` if there exists an input-state trajectory `x` on `[0, T]` such that
`y t = C *ᵥ x t` for all `t ∈ Set.Icc 0 T`. -/
def IsInputOutputTrajectoryOn {n m p : Type*} [Fintype n] [Fintype m]
    (T : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (u : ℝ → m → ℝ) (y : ℝ → p → ℝ) : Prop :=
  ∃ x : ℝ → n → ℝ, IsInputStateTrajectoryOn T A B u x ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, y t = C *ᵥ x t

/-- Definitional unfolding of `IsInputOutputTrajectoryOn`. -/
theorem isInputOutputTrajectoryOn_def {n m p : Type*} [Fintype n] [Fintype m]
    (T : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (u : ℝ → m → ℝ) (y : ℝ → p → ℝ) :
    IsInputOutputTrajectoryOn T A B C u y =
      (∃ x : ℝ → n → ℝ,
        IsInputStateTrajectoryOn T A B u x ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, y t = C *ᵥ x t) :=
  rfl

/-- Characterization of `IsInputOutputTrajectoryOn`. -/
@[grind =]
theorem isInputOutputTrajectoryOn_iff {n m p : Type*} [Fintype n] [Fintype m]
    {T : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {u : ℝ → m → ℝ} {y : ℝ → p → ℝ} :
    IsInputOutputTrajectoryOn T A B C u y ↔
      ∃ x : ℝ → n → ℝ,
        IsInputStateTrajectoryOn T A B u x ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, y t = C *ᵥ x t :=
  Iff.rfl

/-- An output curve `y : ℝ → p → ℝ` is a **global input-output trajectory** of `(A, B, C)` under
input `u` if there exists a global input-state trajectory `x` such that `y t = C *ᵥ x t` for all
`t : ℝ`. -/
def IsInputOutputTrajectory {n m p : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (u : ℝ → m → ℝ) (y : ℝ → p → ℝ) : Prop :=
  ∃ x : ℝ → n → ℝ, IsInputStateTrajectory A B u x ∧ ∀ t : ℝ, y t = C *ᵥ x t

/-- Definitional unfolding of `IsInputOutputTrajectory`. -/
theorem isInputOutputTrajectory_def {n m p : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (u : ℝ → m → ℝ) (y : ℝ → p → ℝ) :
    IsInputOutputTrajectory A B C u y =
      (∃ x : ℝ → n → ℝ, IsInputStateTrajectory A B u x ∧ ∀ t : ℝ, y t = C *ᵥ x t) :=
  rfl

/-- Characterization of `IsInputOutputTrajectory`. -/
@[grind =]
theorem isInputOutputTrajectory_iff {n m p : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {u : ℝ → m → ℝ} {y : ℝ → p → ℝ} :
    IsInputOutputTrajectory A B C u y ↔
      ∃ x : ℝ → n → ℝ, IsInputStateTrajectory A B u x ∧ ∀ t : ℝ, y t = C *ᵥ x t :=
  Iff.rfl

/-- Every global input-output trajectory restricts to an input-output trajectory on `[0, T]`. -/
theorem IsInputOutputTrajectory.on {n m p : Type*} [Fintype n] [Fintype m]
    {T : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {u : ℝ → m → ℝ} {y : ℝ → p → ℝ} (hy : IsInputOutputTrajectory A B C u y) :
    IsInputOutputTrajectoryOn T A B C u y := by
  obtain ⟨x, hx, hxy⟩ := hy
  exact ⟨x, hx.on, fun t _ ↦ hxy t⟩

/-- Uniqueness of solutions to `f'(t) = a • f(t)` on `[0, T]` with `0 ≤ T`:
every solution satisfies `f t = Real.exp (a * t) • f 0` for all `t ∈ Set.Icc 0 T`. -/
theorem hasDerivWithinAt_exp_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T a : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt f (a • f t) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    f t = Real.exp (a * t) • f 0 := by
  let g : ℝ → E := fun s ↦ Real.exp (-a * s) • f s
  have hg : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt g 0 (Set.Icc 0 T) s := by
    intro s hs
    have hlin : HasDerivAt (fun τ : ℝ ↦ (-a) * τ) (-a) s := by
      simpa using (hasDerivAt_id s).const_mul (-a)
    have h1 : HasDerivWithinAt (fun τ ↦ Real.exp (-a * τ))
        (Real.exp (-a * s) * (-a)) (Set.Icc 0 T) s :=
      ((Real.hasDerivAt_exp ((-a) * s)).comp s hlin).hasDerivWithinAt
    have hsmul := h1.smul (hf s hs)
    refine hsmul.congr_deriv ?_
    rw [smul_smul, ← add_smul]
    convert zero_smul ℝ (f s)
    ring
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) T, ‖(0 : E)‖ ≤ (0 : ℝ) := fun _ _ ↦ by simp
  have hnorm : ‖g t - g 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound
      ⟨le_rfl, hT⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  have hg_eq : Real.exp (-a * t) • f t = f 0 := by simpa [g] using hnorm
  calc
    f t = Real.exp (a * t) • (Real.exp (-a * t) • f t) := by
      rw [smul_smul, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero, one_smul]
    _ = Real.exp (a * t) • f 0 := by rw [hg_eq]

/-- Uniqueness of global solutions to `f'(t) = a • f(t)`:
every solution satisfies `f t = Real.exp (a * t) • f 0` for all `t : ℝ`. -/
theorem hasDerivAt_exp_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} {f : ℝ → E} (hf : ∀ t : ℝ, HasDerivAt f (a • f t) t) (t : ℝ) :
    f t = Real.exp (a * t) • f 0 := by
  let g : ℝ → E := fun s ↦ Real.exp (-a * s) • f s
  have hlin (s : ℝ) : HasDerivAt (fun τ : ℝ ↦ (-a) * τ) (-a) s := by
    simpa using (hasDerivAt_id s).const_mul (-a)
  have h1 (s : ℝ) : HasDerivAt (fun τ ↦ Real.exp (-a * τ)) (Real.exp (-a * s) * (-a)) s :=
    (Real.hasDerivAt_exp ((-a) * s)).comp s (hlin s)
  have hdiff : Differentiable ℝ g := fun s ↦ ((h1 s).smul (hf s)).differentiableAt
  have hderiv : ∀ s : ℝ, deriv g s = 0 := fun s ↦ by
    have hsmul : HasDerivAt g 0 s := ((h1 s).smul (hf s)).congr_deriv (by
      rw [smul_smul, ← add_smul]
      convert zero_smul ℝ (f s)
      ring)
    exact hsmul.deriv
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero hdiff hderiv t 0
  have hg_eq : Real.exp (-a * t) • f t = f 0 := by simpa [g] using hconst
  calc
    f t = Real.exp (a * t) • (Real.exp (-a * t) • f t) := by
      rw [smul_smul, ← Real.exp_add, show a * t + -a * t = 0 by ring, Real.exp_zero, one_smul]
    _ = Real.exp (a * t) • f 0 := by rw [hg_eq]

/-- Uniqueness on `[0, T]` for diagonal linear systems `χ'(t) = diagonal d *ᵥ χ(t)`:
each coordinate satisfies `χ t i = Real.exp (d i * t) * χ 0 i` for `t ∈ Set.Icc 0 T`. -/
theorem hasDerivWithinAt_diagonal_exp_eq {n : Type*} [Fintype n] [DecidableEq n]
    {T : ℝ} (hT : 0 ≤ T) (d : n → ℝ) {χ : ℝ → n → ℝ}
    (hχ : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt χ (Matrix.diagonal d *ᵥ χ t) (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (i : n) :
    χ t i = Real.exp (d i * t) * χ 0 i := by
  have hcoord : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun τ ↦ χ τ i) (d i • χ s i) (Set.Icc 0 T) s := by
    intro s hs
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivWithinAt s (hχ s hs)
    simpa [Function.comp_def, Matrix.mulVec_diagonal, smul_eq_mul] using hd
  simpa [smul_eq_mul] using hasDerivWithinAt_exp_smul_eq hT hcoord ht

/-- Uniqueness on `ℝ` for diagonal linear systems `χ'(t) = diagonal d *ᵥ χ(t)`:
each coordinate satisfies `χ t i = Real.exp (d i * t) * χ 0 i` for all `t : ℝ`. -/
theorem hasDerivAt_diagonal_exp_eq {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) {χ : ℝ → n → ℝ} (hχ : ∀ t : ℝ, HasDerivAt χ (Matrix.diagonal d *ᵥ χ t) t)
    (t : ℝ) (i : n) :
    χ t i = Real.exp (d i * t) * χ 0 i := by
  have hcoord : ∀ s : ℝ, HasDerivAt (fun τ ↦ χ τ i) (d i • χ s i) s := fun s ↦ by
    have hd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivAt s (hχ s)
    simpa [Function.comp_def, Matrix.mulVec_diagonal, smul_eq_mul] using hd
  simpa [smul_eq_mul] using hasDerivAt_exp_smul_eq hcoord t

/-- A real square matrix `M : Matrix ι ι ℝ` defines a **globally exponentially stable** linear
system `x' = M *ᵥ x` if there exist uniform constants `K > 0` and `α > 0` such that every global
solution satisfies `‖x t‖ ≤ K * Real.exp (-α * t) * ‖x 0‖` for all `t ≥ 0`. -/
def IsGloballyExpStable {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ x : ℝ → ι → ℝ,
    (∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t) → ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ K * Real.exp (-α * t) * ‖x 0‖

/-- Definitional unfolding of `IsGloballyExpStable`. -/
theorem isGloballyExpStable_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    IsGloballyExpStable M =
      (∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ x : ℝ → ι → ℝ,
        (∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t) →
          ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ K * Real.exp (-α * t) * ‖x 0‖) :=
  rfl

/-- Characterization of `IsGloballyExpStable`. -/
@[grind =]
theorem isGloballyExpStable_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    IsGloballyExpStable M ↔
      ∃ K α : ℝ, 0 < K ∧ 0 < α ∧ ∀ x : ℝ → ι → ℝ,
        (∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t) →
          ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ K * Real.exp (-α * t) * ‖x 0‖ :=
  Iff.rfl

/-- Every Hurwitz-stable matrix defines a globally exponentially stable linear ODE. -/
theorem isGloballyExpStable_of_isHurwitzStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHurwitzStable) :
    IsGloballyExpStable M := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hM.exists_exp_decay
  exact ⟨K, α, hK, hα, fun x hx t ht ↦ hdecay t ht x hx⟩

/-- Global exponential stability implies asymptotic convergence of every solution to `0`. -/
theorem IsGloballyExpStable.tendsto_atTop_zero {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsGloballyExpStable M) {x : ℝ → ι → ℝ} (hx : ∀ t : ℝ, HasDerivAt x (M *ᵥ x t) t) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hM
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0‖) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact hdecay x hx t ht
  · have harg : Filter.Tendsto (fun t : ℝ ↦ -α * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
    have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp harg
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0‖

end Trajectories

/-! ### 2. Sampled Data Batches and Excitation -/

section SampledBatches

/-- Finite batch matrix `[f(0), f(T_s), …, f((N - 1) T_s)] ∈ ℝ^{|ι| × N}` obtained by sampling
a signal `f : ℝ → ι → ℝ` at period `T_s`. -/
def sampleBatch {ι : Type*} (T_s : ℝ) (N : ℕ) (f : ℝ → ι → ℝ) : Matrix ι (Fin N) ℝ :=
  Matrix.of fun (i : ι) (k : Fin N) ↦ f ((k : ℝ) * T_s) i

/-- Definitional unfolding of `sampleBatch`. -/
theorem sampleBatch_def {ι : Type*} (T_s : ℝ) (N : ℕ) (f : ℝ → ι → ℝ) :
    sampleBatch T_s N f = Matrix.of fun (i : ι) (k : Fin N) ↦ f ((k : ℝ) * T_s) i :=
  rfl

/-- Entrywise evaluation of `sampleBatch`. -/
@[simp, grind =]
theorem sampleBatch_apply {ι : Type*} (T_s : ℝ) (N : ℕ) (f : ℝ → ι → ℝ) (i : ι) (k : Fin N) :
    sampleBatch T_s N f i k = f ((k : ℝ) * T_s) i :=
  rfl

/-- `sampleBatch` commutes with left multiplication by a matrix. -/
theorem mul_sampleBatch {ι κ : Type*} [Fintype κ] (T_s : ℝ) (N : ℕ)
    (M : Matrix ι κ ℝ) (f : ℝ → κ → ℝ) :
    M * sampleBatch T_s N f = sampleBatch T_s N (fun t ↦ M *ᵥ f t) := by
  ext i k
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- `sampleBatch` is additive in the sampled signal. -/
theorem sampleBatch_add {ι : Type*} (T_s : ℝ) (N : ℕ) (f g : ℝ → ι → ℝ) :
    sampleBatch T_s N (fun t ↦ f t + g t) = sampleBatch T_s N f + sampleBatch T_s N g := by
  ext i k
  simp

/-- `sampleBatch` commutes with left matrix-vector action and addition:
`sampleBatch T_s N (fun t ↦ A *ᵥ x t + B *ᵥ u t) = A * sampleBatch T_s N x +
B * sampleBatch T_s N u`. -/
theorem sampleBatch_mulVec_add_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (T_s : ℝ) (N : ℕ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (u : ℝ → m → ℝ) (x : ℝ → n → ℝ) :
    sampleBatch T_s N (fun t ↦ A *ᵥ x t + B *ᵥ u t) =
      A * sampleBatch T_s N x + B * sampleBatch T_s N u := by
  rw [sampleBatch_add, mul_sampleBatch, mul_sampleBatch]

/-- Stacking two sampled batches `fromRows (sampleBatch T_s N f) (sampleBatch T_s N g)` equals
sampling `Sum.elim f g`. -/
theorem fromRows_sampleBatch {ι₁ ι₂ : Type*} (T_s : ℝ) (N : ℕ)
    (f : ℝ → ι₁ → ℝ) (g : ℝ → ι₂ → ℝ) :
    Matrix.fromRows (sampleBatch T_s N f) (sampleBatch T_s N g) =
      sampleBatch T_s N (fun t ↦ Sum.elim (f t) (g t)) := by
  ext (i | j) k <;> simp

/-- Every sample instant `(k : ℝ) * T_s` lies in `[0, T]` when `0 ≤ T_s` and `(N : ℝ) * T_s ≤ T`. -/
theorem sampleTime_mem_Icc {T T_s : ℝ} {N : ℕ} (hTs : 0 ≤ T_s) (hNT : (N : ℝ) * T_s ≤ T)
    (k : Fin N) :
    (k : ℝ) * T_s ∈ Set.Icc (0 : ℝ) T := by
  have hk_lt : (k : ℝ) < N := Nat.cast_lt.mpr k.isLt
  have hkT : (k : ℝ) * T_s ≤ (N : ℝ) * T_s := mul_le_mul_of_nonneg_right hk_lt.le hTs
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hTs, hkT.trans hNT⟩

/-- Exact algebraic batch equation for an input-state trajectory on `[0, T]`:
whenever `x'` gives the `[0, T]`-derivative of `x` at the sample instants `(k : ℝ) * T_s`,
`sampleBatch T_s N x' = A * sampleBatch T_s N x + B * sampleBatch T_s N u` (provided `0 < T` so
that `Set.Icc 0 T` has `UniqueDiffOn`, or when `N = 0`). -/
theorem sampleBatch_eq_add_of_isInputStateTrajectoryOn {n m : Type*} [Fintype n] [Fintype m]
    {T T_s : ℝ} {N : ℕ} (hTs : 0 < T_s) (hNT : (N : ℝ) * T_s ≤ T)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u : ℝ → m → ℝ} {x x' : ℝ → n → ℝ}
    (hx : IsInputStateTrajectoryOn T A B u x)
    (hx' : ∀ k : Fin N, HasDerivWithinAt x (x' ((k : ℝ) * T_s)) (Set.Icc 0 T) ((k : ℝ) * T_s)) :
    sampleBatch T_s N x' = A * sampleBatch T_s N x + B * sampleBatch T_s N u := by
  rcases eq_or_ne N 0 with rfl | hN
  · ext i k; exact Fin.elim0 k
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hT_pos : 0 < T := lt_of_lt_of_le (mul_pos hN_pos hTs) hNT
    have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT_pos
    have hcol : ∀ k : Fin N,
        x' ((k : ℝ) * T_s) = A *ᵥ x ((k : ℝ) * T_s) + B *ᵥ u ((k : ℝ) * T_s) := by
      intro k
      have hkmem := sampleTime_mem_Icc hTs.le hNT k
      exact ((hx' k).derivWithin (hud _ hkmem)).symm.trans
        ((hx _ hkmem).derivWithin (hud _ hkmem))
    rw [← sampleBatch_mulVec_add_mulVec]
    ext i k
    simpa [sampleBatch] using congrFun (hcol k) i

/-- Exact algebraic batch equation when the derivative curve `x'` is defined globally on `ℝ`. -/
theorem sampleBatch_eq_add_of_isInputStateTrajectory {n m : Type*} [Fintype n] [Fintype m]
    (T_s : ℝ) (N : ℕ) {A : Matrix n n ℝ} {B : Matrix n m ℝ} {u : ℝ → m → ℝ} {x x' : ℝ → n → ℝ}
    (hx : IsInputStateTrajectory A B u x)
    (hx' : ∀ k : Fin N, HasDerivAt x (x' ((k : ℝ) * T_s)) ((k : ℝ) * T_s)) :
    sampleBatch T_s N x' = A * sampleBatch T_s N x + B * sampleBatch T_s N u := by
  rw [← sampleBatch_mulVec_add_mulVec]
  ext i k
  have heq : x' ((k : ℝ) * T_s) = A *ᵥ x ((k : ℝ) * T_s) + B *ᵥ u ((k : ℝ) * T_s) :=
    (hx' k).unique (hx ((k : ℝ) * T_s))
  simpa [sampleBatch] using congrFun heq i

/-- A sampled state-input data batch `(X, U)` with `X ∈ ℝ^{n × N}` and `U ∈ ℝ^{m × N}` is
**exciting** if the stacked matrix `fromRows X U` has full row rank `n + m`. -/
def IsExcitingBatch {n m N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ)
    (U : Matrix (Fin m) (Fin N) ℝ) : Prop :=
  (Matrix.fromRows X U).rank = n + m

/-- Definitional unfolding of `IsExcitingBatch`. -/
theorem isExcitingBatch_def {n m N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ)
    (U : Matrix (Fin m) (Fin N) ℝ) :
    IsExcitingBatch X U = ((Matrix.fromRows X U).rank = n + m) :=
  rfl

/-- Characterization of `IsExcitingBatch`. -/
@[grind =]
theorem isExcitingBatch_iff {n m N : ℕ} {X : Matrix (Fin n) (Fin N) ℝ}
    {U : Matrix (Fin m) (Fin N) ℝ} :
    IsExcitingBatch X U ↔ (Matrix.fromRows X U).rank = n + m :=
  Iff.rfl

/-- Excitation is equivalent to surjectivity of `(Matrix.fromRows X U).mulVec`. -/
theorem isExcitingBatch_iff_mulVec_surjective {n m N : ℕ} {X : Matrix (Fin n) (Fin N) ℝ}
    {U : Matrix (Fin m) (Fin N) ℝ} :
    IsExcitingBatch X U ↔ Function.Surjective (Matrix.fromRows X U).mulVec := by
  rw [isExcitingBatch_iff, Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]

end SampledBatches

/-! ### 3. De Persis–Tesi LMI Soundness and Feasibility -/

section DePersisTesiLMI

/-- A matrix `Q ∈ ℝ^{N × n}` solves the **De Persis–Tesi data-driven stabilization LMI** for
batch pair `(X, X_dot)` with `X, X_dot ∈ ℝ^{n × N}` if `-(X_dot * Q + Qᵀ * X_dotᵀ)` and `X * Q`
are both positive definite (which automatically enforces symmetry `X * Q = (X * Q)ᵀ`). -/
def IsDePersisTesiLMISol {n N : ℕ} (X X_dot : Matrix (Fin n) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n) ℝ) : Prop :=
  (-(X_dot * Q + Qᵀ * X_dotᵀ)).PosDef ∧ (X * Q).PosDef

/-- Definitional unfolding of `IsDePersisTesiLMISol`. -/
theorem isDePersisTesiLMISol_def {n N : ℕ} (X X_dot : Matrix (Fin n) (Fin N) ℝ)
    (Q : Matrix (Fin N) (Fin n) ℝ) :
    IsDePersisTesiLMISol X X_dot Q =
      ((-(X_dot * Q + Qᵀ * X_dotᵀ)).PosDef ∧ (X * Q).PosDef) :=
  rfl

/-- Characterization of `IsDePersisTesiLMISol`. -/
@[grind =]
theorem isDePersisTesiLMISol_iff {n N : ℕ} {X X_dot : Matrix (Fin n) (Fin N) ℝ}
    {Q : Matrix (Fin N) (Fin n) ℝ} :
    IsDePersisTesiLMISol X X_dot Q ↔
      (-(X_dot * Q + Qᵀ * X_dotᵀ)).PosDef ∧ (X * Q).PosDef :=
  Iff.rfl

/-- Any solution `Q` of the De Persis–Tesi LMI satisfies `X * Q = (X * Q)ᵀ`. -/
theorem IsDePersisTesiLMISol.isSymm_mul {n N : ℕ} {X X_dot : Matrix (Fin n) (Fin N) ℝ}
    {Q : Matrix (Fin N) (Fin n) ℝ} (hQ : IsDePersisTesiLMISol X X_dot Q) :
    (X * Q).IsSymm :=
  hQ.2.isHermitian.isSymm

/-- Any solution `Q` of the De Persis–Tesi LMI makes `X * Q` invertible (`IsUnit (X * Q).det`). -/
theorem IsDePersisTesiLMISol.isUnit_det_mul {n N : ℕ} {X X_dot : Matrix (Fin n) (Fin N) ℝ}
    {Q : Matrix (Fin N) (Fin n) ℝ} (hQ : IsDePersisTesiLMISol X X_dot Q) :
    IsUnit (X * Q).det :=
  (Matrix.isUnit_iff_isUnit_det (X * Q)).mp hQ.2.isUnit

/-- **Algebraic closed-loop Lyapunov identity for the De Persis–Tesi gain**:
if `X_dot = A * X + B * U`, `X * Q` is symmetric and invertible, and `K = U * Q * (X * Q)⁻¹`, then
`(A + B * K) * (X * Q) + (X * Q) * (A + B * K)ᵀ = X_dot * Q + Qᵀ * X_dotᵀ`. -/
theorem dePersisTesi_lyapunov_eq {n m N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X X_dot : Matrix (Fin n) (Fin N) ℝ} {U : Matrix (Fin m) (Fin N) ℝ}
    {Q : Matrix (Fin N) (Fin n) ℝ}
    (hXdot : X_dot = A * X + B * U)
    (hsymm : (X * Q).IsSymm) (hunit : IsUnit (X * Q).det) :
    let K : Matrix (Fin m) (Fin n) ℝ := U * Q * (X * Q)⁻¹
    (A + B * K) * (X * Q) + (X * Q) * (A + B * K)ᵀ = X_dot * Q + Qᵀ * X_dotᵀ := by
  intro K
  have hinv_mul : (X * Q)⁻¹ * (X * Q) = 1 := Matrix.nonsing_inv_mul (X * Q) hunit
  have hmul_inv : (X * Q) * (X * Q)⁻¹ = 1 := Matrix.mul_nonsing_inv (X * Q) hunit
  have hinv_symm : ((X * Q)⁻¹).IsSymm := hsymm.inv
  have hBK : (B * K) * (X * Q) = B * U * Q := by
    calc
      (B * (U * Q * (X * Q)⁻¹)) * (X * Q)
          = B * U * Q * ((X * Q)⁻¹ * (X * Q)) := by simp only [Matrix.mul_assoc]
      _ = B * U * Q := by rw [hinv_mul, Matrix.mul_one]
  have hKBt : (X * Q) * (B * K)ᵀ = Qᵀ * Uᵀ * Bᵀ := by
    calc
      (X * Q) * (B * (U * Q * (X * Q)⁻¹))ᵀ
          = ((X * Q) * (X * Q)⁻¹) * (Qᵀ * Uᵀ * Bᵀ) := by
            simp only [Matrix.transpose_mul, hinv_symm.eq, Matrix.mul_assoc]
      _ = Qᵀ * Uᵀ * Bᵀ := by rw [hmul_inv, Matrix.one_mul]
  calc
    (A + B * K) * (X * Q) + (X * Q) * (A + B * K)ᵀ
        = (A * (X * Q) + (B * K) * (X * Q)) + ((X * Q) * Aᵀ + (X * Q) * (B * K)ᵀ) := by
          rw [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]
    _ = (A * X * Q + B * U * Q) + (Qᵀ * Xᵀ * Aᵀ + Qᵀ * Uᵀ * Bᵀ) := by
          rw [hBK, hKBt]
          conv_lhs => rhs; lhs; rw [← hsymm.eq, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = (A * X + B * U) * Q + Qᵀ * (A * X + B * U)ᵀ := by
          simp only [Matrix.add_mul, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_add,
            Matrix.mul_assoc]
    _ = X_dot * Q + Qᵀ * X_dotᵀ := by rw [hXdot]

/-- **Soundness of the De Persis–Tesi LMI**:
if `X_dot = A * X + B * U` and `IsDePersisTesiLMISol X X_dot Q`, then `X * Q` is invertible and
`K = U * Q * (X * Q)⁻¹` renders `A + B * K` Hurwitz stable. -/
theorem dePersisTesi_lmi_sound {n m N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X X_dot : Matrix (Fin n) (Fin N) ℝ} {U : Matrix (Fin m) (Fin N) ℝ}
    {Q : Matrix (Fin N) (Fin n) ℝ}
    (hXdot : X_dot = A * X + B * U)
    (hQ : IsDePersisTesiLMISol X X_dot Q) :
    IsUnit (X * Q).det ∧ (A + B * (U * Q * (X * Q)⁻¹)).IsHurwitzStable := by
  refine ⟨hQ.isUnit_det_mul, ?_⟩
  have hlyap :
      (-((A + B * (U * Q * (X * Q)⁻¹)) * (X * Q) +
          (X * Q) * (A + B * (U * Q * (X * Q)⁻¹))ᵀ)).PosDef := by
    rw [dePersisTesi_lyapunov_eq hXdot hQ.isSymm_mul hQ.isUnit_det_mul]
    exact hQ.1
  exact Matrix.isHurwitzStable_of_posDef_lyapunov_right hQ.2 hlyap

/-- Over any field `K`, a matrix `M : Matrix ι κ K` with full row rank `M.rank = Fintype.card ι`
has surjective `M.mulVec`, and for every `W : Matrix ι ρ K` there exists a right factorization
`Q₀ : Matrix κ ρ K` with `M * Q₀ = W`. -/
theorem exists_right_inv_of_rank_eq_card_height {K ι κ ρ : Type*} [Field K]
    [Fintype ι] [Fintype κ]
    (M : Matrix ι κ K) (hM : M.rank = Fintype.card ι) (W : Matrix ι ρ K) :
    Function.Surjective M.mulVec ∧ ∃ Q₀ : Matrix κ ρ K, M * Q₀ = W := by
  have hsurj : Function.Surjective M.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hM
  refine ⟨hsurj, ?_⟩
  choose col pre using fun j : ρ ↦ hsurj (fun i ↦ W i j)
  refine ⟨Matrix.of fun k j ↦ col j k, ?_⟩
  ext i j
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (pre j) i

/-- Every square matrix `M` over a commutative ring `R` forms a controllable pair `(M, 1)`. -/
theorem isControllable_one {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) :
    M.IsControllable (1 : Matrix ι ι R) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro v
  simpa using Matrix.mulVec_mem_reachableSubmodule M (1 : Matrix ι ι R) v

/-- **Feasibility of the De Persis–Tesi LMI**:
if `(A, B)` is continuously stabilizable, `X_dot = A * X + B * U`, and `(X, U)` is exciting, then
there exists `Q : Matrix (Fin N) (Fin n) ℝ` satisfying `IsDePersisTesiLMISol X X_dot Q`. -/
theorem dePersisTesi_lmi_feasible {n m N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X X_dot : Matrix (Fin n) (Fin N) ℝ} {U : Matrix (Fin m) (Fin N) ℝ}
    (hstab : Matrix.IsContinuousStabilizable A B)
    (hXdot : X_dot = A * X + B * U)
    (hexc : IsExcitingBatch X U) :
    ∃ Q : Matrix (Fin N) (Fin n) ℝ, IsDePersisTesiLMISol X X_dot Q := by
  obtain ⟨K₀, hK₀⟩ := Matrix.isContinuousStabilizable_iff.mp hstab
  let Acl : Matrix (Fin n) (Fin n) ℝ := A + B * K₀
  let P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.infiniteControllabilityGramian Acl (1 : Matrix (Fin n) (Fin n) ℝ)
  have hP_pos : P.PosDef := hK₀.posDef_infiniteControllabilityGramian (isControllable_one Acl)
  have hP_symm : P.IsSymm := hP_pos.isHermitian.isSymm
  have hP_lyap : Acl * P + P * Aclᵀ = -1 := by
    dsimp only [Acl, P]
    simpa [Matrix.transpose_one, Matrix.mul_one] using
      hK₀.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix (Fin n) (Fin n) ℝ)
  have hrank : (Matrix.fromRows X U).rank = Fintype.card (Fin n ⊕ Fin m) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hexc
  obtain ⟨_, Q₀, hQ₀⟩ := exists_right_inv_of_rank_eq_card_height (Matrix.fromRows X U) hrank
    (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K₀)
  have hXQ₀ : X * Q₀ = 1 := by
    rw [Matrix.fromRows_mul] at hQ₀
    exact congrArg Matrix.toRows₁ hQ₀
  have hUQ₀ : U * Q₀ = K₀ := by
    rw [Matrix.fromRows_mul] at hQ₀
    exact congrArg Matrix.toRows₂ hQ₀
  refine ⟨Q₀ * P, ?_, ?_⟩
  · have hXQ : X * (Q₀ * P) = P := by
      rw [← Matrix.mul_assoc, hXQ₀, Matrix.one_mul]
    have hXdotQ : X_dot * (Q₀ * P) = Acl * P := by
      calc
        X_dot * (Q₀ * P) = (A * X + B * U) * Q₀ * P := by rw [hXdot, Matrix.mul_assoc]
        _ = (A * (X * Q₀) + B * (U * Q₀)) * P := by
          rw [Matrix.add_mul, Matrix.mul_assoc A X Q₀, Matrix.mul_assoc B U Q₀]
        _ = Acl * P := by rw [hXQ₀, hUQ₀, Matrix.mul_one]
    have hQTXdotT : (Q₀ * P)ᵀ * X_dotᵀ = P * Aclᵀ := by
      calc
        (Q₀ * P)ᵀ * X_dotᵀ = (X_dot * (Q₀ * P))ᵀ := by rw [← Matrix.transpose_mul]
        _ = (Acl * P)ᵀ := by rw [hXdotQ]
        _ = P * Aclᵀ := by rw [Matrix.transpose_mul, hP_symm.eq]
    rw [hXdotQ, hQTXdotT, hP_lyap, neg_neg]
    exact Matrix.PosDef.one
  · rw [← Matrix.mul_assoc, hXQ₀, Matrix.one_mul]
    exact hP_pos

end DePersisTesiLMI

/-! ### 4. Similarity Invariance and Kalman Observable Subsystem Correspondence -/

section SimilarityInvariance

/-- Hurwitz stability is invariant under left-conjugation `P * M * P⁻¹` when `IsUnit P.det`. -/
theorem isHurwitzStable_conj_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M P : Matrix ι ι ℝ} (hP : IsUnit P.det) :
    (P * M * P⁻¹).IsHurwitzStable ↔ M.IsHurwitzStable := by
  have hchar : (P * M * P⁻¹).charpoly = M.charpoly := by
    rw [Matrix.charpoly_mul_comm (P * M) P⁻¹, ← Matrix.mul_assoc P⁻¹ P M,
      Matrix.nonsing_inv_mul P hP, Matrix.one_mul]
  simp only [Matrix.isHurwitzStable_iff, hchar]

/-- Controllability over a field is invariant under similarity `(P * A * P⁻¹, P * B)` when
`IsUnit P.det`. -/
theorem isControllable_conj_iff {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι K} {B : Matrix ι κ K} {P : Matrix ι ι K} (hP : IsUnit P.det) :
    (P * A * P⁻¹).IsControllable (P * B) ↔ A.IsControllable B := by
  have hP_inv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hPP_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hbij : Function.Bijective P.mulVec := by
    have hL : Function.LeftInverse P⁻¹.mulVec P.mulVec := fun v ↦ by
      rw [Matrix.mulVec_mulVec, hP_inv, Matrix.one_mulVec]
    have hR : Function.RightInverse P⁻¹.mulVec P.mulVec := fun v ↦ by
      rw [Matrix.mulVec_mulVec, hPP_inv, Matrix.one_mulVec]
    exact ⟨hL.injective, hR.surjective⟩
  have hpow : ∀ k : ℕ, (P * A * P⁻¹) ^ k * (P * B) = P * A ^ k * B := by
    intro k
    induction k with
    | zero => simp [Matrix.mul_assoc]
    | succ k ih =>
      calc
        (P * A * P⁻¹) ^ (k + 1) * (P * B)
            = (P * A * P⁻¹) * ((P * A * P⁻¹) ^ k * (P * B)) := by
              rw [pow_succ', Matrix.mul_assoc]
        _ = (P * A * P⁻¹) * (P * A ^ k * B) := by rw [ih]
        _ = P * A * (P⁻¹ * P) * A ^ k * B := by simp only [Matrix.mul_assoc]
        _ = P * A ^ (k + 1) * B := by
          rw [hP_inv, Matrix.mul_one, pow_succ', Matrix.mul_assoc P A (A ^ k), Matrix.mul_assoc]
  have hsub :
      Matrix.reachableSubmodule (P * A * P⁻¹) (P * B) =
        Submodule.map P.mulVecLin (Matrix.reachableSubmodule A B) := by
    rw [Matrix.reachableSubmodule_def, Matrix.reachableSubmodule_def, Submodule.map_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [hpow k, Matrix.mul_assoc P (A ^ k) B, Matrix.mulVecLin_mul, LinearMap.range_comp]
  rw [Matrix.isControllable_iff, Matrix.isControllable_iff, hsub]
  constructor
  · intro htop
    have htop' :
        Submodule.map P.mulVecLin (A.reachableSubmodule B) = Submodule.map P.mulVecLin ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr hbij.surjective, htop]
    exact Submodule.map_injective_of_injective hbij.injective htop'
  · intro htop
    rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr hbij.surjective]

/-- Observability over a field is invariant under similarity `(P * A * P⁻¹, C * P⁻¹)` when
`IsUnit P.det`. -/
theorem isObservable_conj_iff {K ι ρ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} {C : Matrix ρ ι K} {P : Matrix ι ι K} (hP : IsUnit P.det) :
    (P * A * P⁻¹).IsObservable (C * P⁻¹) ↔ A.IsObservable C := by
  have hP_inv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hPP_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hpow : ∀ k : ℕ, (C * P⁻¹) * (P * A * P⁻¹) ^ k = C * A ^ k * P⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        (C * P⁻¹) * (P * A * P⁻¹) ^ (k + 1)
            = ((C * P⁻¹) * (P * A * P⁻¹) ^ k) * (P * A * P⁻¹) := by
              rw [pow_succ, ← Matrix.mul_assoc]
        _ = (C * A ^ k * P⁻¹) * (P * A * P⁻¹) := by rw [ih]
        _ = C * A ^ k * (P⁻¹ * P) * A * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = C * A ^ (k + 1) * P⁻¹ := by
          rw [hP_inv, Matrix.mul_one, pow_succ, Matrix.mul_assoc C (A ^ k) A]
  simp only [Matrix.isObservable_iff_forall_eq_zero]
  constructor
  · intro h x hx
    have hPx : P *ᵥ x = 0 := h (P *ᵥ x) fun k ↦ by
      calc
        (C * P⁻¹ * (P * A * P⁻¹) ^ k) *ᵥ (P *ᵥ x)
            = (C * A ^ k * P⁻¹) *ᵥ (P *ᵥ x) := by rw [hpow k]
        _ = (C * A ^ k * P⁻¹ * P) *ᵥ x := by rw [Matrix.mulVec_mulVec]
        _ = (C * A ^ k * (P⁻¹ * P)) *ᵥ x := by rw [Matrix.mul_assoc (C * A ^ k) P⁻¹ P]
        _ = (C * A ^ k) *ᵥ x := by rw [hP_inv, Matrix.mul_one]
        _ = 0 := hx k
    calc
      x = (P⁻¹ * P) *ᵥ x := by rw [hP_inv, Matrix.one_mulVec]
      _ = P⁻¹ *ᵥ (P *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hPx, Matrix.mulVec_zero]
  · intro h y hy
    have hPinv_y : P⁻¹ *ᵥ y = 0 := h (P⁻¹ *ᵥ y) fun k ↦ by
      calc
        (C * A ^ k) *ᵥ (P⁻¹ *ᵥ y)
            = (C * A ^ k * P⁻¹) *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = (C * P⁻¹ * (P * A * P⁻¹) ^ k) *ᵥ y := by rw [← hpow k]
        _ = 0 := hy k
    calc
      y = (P * P⁻¹) *ᵥ y := by rw [hPP_inv, Matrix.one_mulVec]
      _ = P *ᵥ (P⁻¹ *ᵥ y) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hPinv_y, Matrix.mulVec_zero]

/-- Continuous stabilizability is invariant under similarity `(P * A * P⁻¹, P * B)` when
`IsUnit P.det`. -/
theorem isContinuousStabilizable_conj_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {P : Matrix ι ι ℝ} (hP : IsUnit P.det) :
    Matrix.IsContinuousStabilizable (P * A * P⁻¹) (P * B) ↔
      Matrix.IsContinuousStabilizable A B := by
  have hP_inv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hPP_inv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  simp only [Matrix.isContinuousStabilizable_iff]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K * P, ?_⟩
    have hconj : P * (A + B * (K * P)) * P⁻¹ = P * A * P⁻¹ + (P * B) * K := by
      calc
        P * (A + B * (K * P)) * P⁻¹
            = P * A * P⁻¹ + P * B * K * (P * P⁻¹) := by
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = P * A * P⁻¹ + (P * B) * K := by rw [hPP_inv, Matrix.mul_one]
    rwa [← isHurwitzStable_conj_iff hP, hconj]
  · rintro ⟨K, hK⟩
    refine ⟨K * P⁻¹, ?_⟩
    have hconj : P * A * P⁻¹ + (P * B) * (K * P⁻¹) = P * (A + B * K) * P⁻¹ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rwa [hconj, isHurwitzStable_conj_iff hP]

end SimilarityInvariance

section KalmanSubsystem

/-- Helper: `HasDerivAt` is preserved by linear matrix-vector multiplication `M *ᵥ ·`. -/
theorem hasDerivAt_mulVec {d r : Type*} [Fintype d]
    (M : Matrix r d ℝ) {x : ℝ → d → ℝ} {x' : d → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ M *ᵥ x s) (M *ᵥ x') t := by
  have hcoord : ∀ i : r, HasDerivAt (fun s ↦ (M *ᵥ x s) i) ((M *ᵥ x') i) t := fun i ↦ by
    have hsum : ∀ j : d, HasDerivAt (fun s ↦ M i j * x s j) (M i j * x' j) t := fun j ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d ↦ ℝ) j).hasFDerivAt
        (x := x t)).comp_hasDerivAt (𝕜 := ℝ) t hx).const_mul (M i j)
    simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦ hsum j
  convert (hasFDerivAt_pi.mpr fun i ↦ (hcoord i).hasFDerivAt).hasDerivAt
  ext i
  simp

/-- Helper: `HasDerivWithinAt` is preserved by linear matrix-vector multiplication `M *ᵥ ·`. -/
theorem hasDerivWithinAt_mulVec {d r : Type*} [Fintype d]
    (M : Matrix r d ℝ) {x : ℝ → d → ℝ} {x' : d → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun τ ↦ M *ᵥ x τ) (M *ᵥ x') s t := by
  have hcoord : ∀ i : r, HasDerivWithinAt (fun τ ↦ (M *ᵥ x τ) i) ((M *ᵥ x') i) s t := fun i ↦ by
    have hsum : ∀ j : d, HasDerivWithinAt (fun τ ↦ M i j * x τ j) (M i j * x' j) s t := fun j ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d ↦ ℝ) j).hasFDerivWithinAt
        (x := x t) (s := Set.univ)).comp_hasDerivWithinAt
        (𝕜 := ℝ) t hx (Set.subset_univ _)).const_mul (M i j)
    simpa [Matrix.mulVec, dotProduct] using HasDerivWithinAt.fun_sum fun j _ ↦ hsum j
  convert (hasFDerivWithinAt_pi.mpr fun i ↦ (hcoord i).hasFDerivWithinAt).hasDerivWithinAt
  ext i
  simp

/-- **Kalman observable subsystem projection (global)**: if `P₂ * F = M₃ * P₂` and `C = G₁ * P₂`,
then projecting any global trajectory `ζ` of `(F, G)` via `z t := P₂ *ᵥ ζ t` yields a global
input-state trajectory of `(M₃, P₂ * G)` with identical output `G₁ *ᵥ z t = C *ᵥ ζ t`. -/
theorem kalmanObservable_isInputStateTrajectory {d r m : Type*}
    [Fintype d] [Fintype r] [Fintype m]
    {F : Matrix d d ℝ} {G : Matrix d m ℝ}
    {P₂ : Matrix r d ℝ} {M₃ : Matrix r r ℝ}
    (hPF : P₂ * F = M₃ * P₂)
    {u : ℝ → m → ℝ} {ζ : ℝ → d → ℝ} (hζ : IsInputStateTrajectory F G u ζ) :
    IsInputStateTrajectory M₃ (P₂ * G) u (fun t ↦ P₂ *ᵥ ζ t) := by
  intro t
  have hd := hasDerivAt_mulVec P₂ (hζ t)
  refine hd.congr_deriv ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hPF, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- **Kalman observable subsystem output equivalence (global)**: if `P₂ * F = M₃ * P₂` and
`C = G₁ * P₂`, then the output `C *ᵥ ζ` of any global trajectory of `(F, G)` is an input-output
trajectory of `(M₃, P₂ * G, G₁)`. -/
theorem kalmanObservable_isInputOutputTrajectory {d r m p : Type*}
    [Fintype d] [Fintype r] [Fintype m]
    {F : Matrix d d ℝ} {G : Matrix d m ℝ} {C : Matrix p d ℝ}
    {P₂ : Matrix r d ℝ} {M₃ : Matrix r r ℝ} {G₁ : Matrix p r ℝ}
    (hPF : P₂ * F = M₃ * P₂) (hC : C = G₁ * P₂)
    {u : ℝ → m → ℝ} {ζ : ℝ → d → ℝ} (hζ : IsInputStateTrajectory F G u ζ) :
    IsInputOutputTrajectory M₃ (P₂ * G) G₁ u (fun t ↦ C *ᵥ ζ t) :=
  ⟨fun t ↦ P₂ *ᵥ ζ t, kalmanObservable_isInputStateTrajectory hPF hζ,
    fun t ↦ by rw [hC, Matrix.mulVec_mulVec]⟩

/-- **Kalman observable subsystem projection (on `[0, T]`)**: if `P₂ * F = M₃ * P₂`, then
projecting any trajectory `ζ` of `(F, G)` on `[0, T]` via `z t := P₂ *ᵥ ζ t` yields an
input-state trajectory of `(M₃, P₂ * G)` on `[0, T]`. -/
theorem kalmanObservable_isInputStateTrajectoryOn {d r m : Type*}
    [Fintype d] [Fintype r] [Fintype m]
    {T : ℝ} {F : Matrix d d ℝ} {G : Matrix d m ℝ}
    {P₂ : Matrix r d ℝ} {M₃ : Matrix r r ℝ}
    (hPF : P₂ * F = M₃ * P₂)
    {u : ℝ → m → ℝ} {ζ : ℝ → d → ℝ} (hζ : IsInputStateTrajectoryOn T F G u ζ) :
    IsInputStateTrajectoryOn T M₃ (P₂ * G) u (fun t ↦ P₂ *ᵥ ζ t) := by
  intro t ht
  have hd := hasDerivWithinAt_mulVec P₂ (hζ t ht)
  refine hd.congr_deriv ?_
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hPF, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]

/-- **Kalman observable subsystem lifting (global)**:
if `P₂ * F = M₃ * P₂`, `P₂.mulVec` is surjective, `u` is continuous, and `z` is a global
input-state trajectory of `(M₃, P₂ * G)` under `u`, then there exists a global input-state
trajectory `ζ` of `(F, G)` under `u` satisfying `P₂ *ᵥ ζ t = z t` for all `t : ℝ`. -/
theorem exists_kalmanObservable_lift {d r m : Type*}
    [Fintype d] [Fintype r] [Fintype m]
    {F : Matrix d d ℝ} {G : Matrix d m ℝ}
    {P₂ : Matrix r d ℝ} {M₃ : Matrix r r ℝ}
    (hsurj : Function.Surjective P₂.mulVec)
    (hPF : P₂ * F = M₃ * P₂)
    {u : ℝ → m → ℝ} (hu : Continuous u)
    {z : ℝ → r → ℝ} (hz : IsInputStateTrajectory M₃ (P₂ * G) u z) :
    ∃ ζ : ℝ → d → ℝ, IsInputStateTrajectory F G u ζ ∧ ∀ t : ℝ, P₂ *ᵥ ζ t = z t := by
  obtain ⟨ζ₀, hζ₀⟩ := hsurj (z 0)
  have hcont : Continuous (fun t ↦ G *ᵥ u t) :=
    G.mulVecLin.toContinuousLinearMap.continuous.comp hu
  obtain ⟨ζ, ⟨hζ_init, hζ_sol⟩, _⟩ :=
    ODE.existsUnique_isLinearSol_at (LinearMap.toContinuousLinearMap F.mulVecLin) hcont ζ₀ 0
  have hζ : IsInputStateTrajectory F G u ζ :=
    isInputStateTrajectory_iff_isLinearSol.mpr hζ_sol
  have hz_proj : IsInputStateTrajectory M₃ (P₂ * G) u (fun t ↦ P₂ *ᵥ ζ t) :=
    kalmanObservable_isInputStateTrajectory hPF hζ
  have hw_hom :
      ODE.IsLinearSol (LinearMap.toContinuousLinearMap M₃.mulVecLin) 0
        (fun t ↦ P₂ *ᵥ ζ t - z t) :=
    (isInputStateTrajectory_iff_isLinearSol.mp hz).sub_hom
      (isInputStateTrajectory_iff_isLinearSol.mp hz_proj)
  refine ⟨ζ, hζ, fun t ↦ ?_⟩
  have hw_eq := ODE.eq_exp_smul_of_isLinearSol_zero hw_hom t 0
  have hw0 : P₂ *ᵥ ζ 0 - z 0 = 0 := by rw [hζ_init, hζ₀, sub_self]
  rw [hw0, map_zero] at hw_eq
  exact sub_eq_zero.mp hw_eq

/-- **Kalman observable subsystem lifting (on `[0, T]`)**:
if `0 ≤ T`, `P₂ * F = M₃ * P₂`, `P₂.mulVec` is surjective, `u` is continuous on `[0, T]`, and
`z` is an input-state trajectory of `(M₃, P₂ * G)` on `[0, T]` under `u`, then there exists a
global input-state trajectory `ζ` of `(F, G)` under the clamped continuous extension of `u` (hence
an input-state trajectory of `(F, G)` on `[0, T]` under `u`) such that `P₂ *ᵥ ζ t = z t` for all
`t ∈ Set.Icc 0 T`. -/
theorem exists_kalmanObservable_lift_on {d r m : Type*}
    [Fintype d] [Fintype r] [Fintype m]
    {T : ℝ} (hT : 0 ≤ T)
    {F : Matrix d d ℝ} {G : Matrix d m ℝ}
    {P₂ : Matrix r d ℝ} {M₃ : Matrix r r ℝ}
    (hsurj : Function.Surjective P₂.mulVec)
    (hPF : P₂ * F = M₃ * P₂)
    {u : ℝ → m → ℝ} (hu : ContinuousOn u (Set.Icc 0 T))
    {z : ℝ → r → ℝ} (hz : IsInputStateTrajectoryOn T M₃ (P₂ * G) u z) :
    ∃ ζ : ℝ → d → ℝ, IsInputStateTrajectoryOn T F G u ζ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, P₂ *ᵥ ζ t = z t := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min t T)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) T := fun t ↦
    ⟨le_max_left 0 _, max_le hT (min_le_right t T)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc (0 : ℝ) T, clamp t = t := fun t ht ↦ by
    simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
  let u_ext : ℝ → m → ℝ := fun t ↦ u (clamp t)
  have hu_ext_cont : Continuous u_ext := hu.comp_continuous hclamp_cont hclamp_mem
  obtain ⟨ζ₀, hζ₀⟩ := hsurj (z 0)
  have hcont : Continuous (fun t ↦ G *ᵥ u_ext t) :=
    G.mulVecLin.toContinuousLinearMap.continuous.comp hu_ext_cont
  obtain ⟨ζ, ⟨hζ_init, hζ_sol⟩, _⟩ :=
    ODE.existsUnique_isLinearSol_at (LinearMap.toContinuousLinearMap F.mulVecLin) hcont ζ₀ 0
  have hζ_ext : IsInputStateTrajectory F G u_ext ζ :=
    isInputStateTrajectory_iff_isLinearSol.mpr hζ_sol
  have hζ_on : IsInputStateTrajectoryOn T F G u ζ := by
    intro t ht
    have hd := (hζ_ext t).hasDerivWithinAt (s := Set.Icc (0 : ℝ) T)
    simpa [u_ext, hclamp_eq t ht] using hd
  let w : ℝ → r → ℝ := fun t ↦ P₂ *ᵥ ζ t - z t
  have hw_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt w (M₃ *ᵥ w t) (Set.Icc 0 T) t := by
    intro t ht
    have hproj := kalmanObservable_isInputStateTrajectoryOn hPF hζ_on t ht
    refine ((hproj).sub (hz t ht)).congr_deriv ?_
    simp [w, Matrix.mulVec_sub]
  -- Energy decay on `[0, T]`: `φ(t) = ∑ i, (w t i)^2` satisfies `φ'(t) ≤ C * φ(t)` with `φ(0) = 0`.
  let C : ℝ := 2 * (Fintype.card r : ℝ) * (∑ i : r, ∑ j : r, |M₃ i j| + 1)
  let φ : ℝ → ℝ := fun t ↦ ∑ i : r, (w t i) ^ 2
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt φ (∑ i : r, 2 * w t i * (M₃ *ᵥ w t) i) (Set.Icc 0 T) t := by
    intro t ht
    have hterm : ∀ i : r,
        HasDerivWithinAt (fun τ ↦ (w τ i) ^ 2) (2 * w t i * (M₃ *ᵥ w t) i) (Set.Icc 0 T) t := by
      intro i
      have hwi : HasDerivWithinAt (fun τ ↦ w τ i) ((M₃ *ᵥ w t) i) (Set.Icc 0 T) t :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : r ↦ ℝ) i).hasFDerivWithinAt
          (x := w t) (s := Set.univ)).comp_hasDerivWithinAt
          (𝕜 := ℝ) t (hw_deriv t ht) (Set.subset_univ _)
      simpa [mul_comm, mul_left_comm, mul_assoc] using hwi.fun_pow 2
    exact HasDerivWithinAt.fun_sum fun i _ ↦ hterm i
  have hw_zero : ∀ t ∈ Set.Icc (0 : ℝ) T, w t = 0 := by
    intro t ht
    rcases isEmpty_or_nonempty r with hr | hne
    · ext i; exact isEmptyElim i
    · have : Nonempty r := hne
      have hC_pos' : 0 < C := by
        dsimp [C]
        have hcard : (0 : ℝ) < Fintype.card r := Nat.cast_pos.mpr Fintype.card_pos
        positivity
      let Mmax : ℝ := ∑ i : r, ∑ j : r, |M₃ i j| + 1
      have hle_energy : ∀ s ∈ Set.Icc (0 : ℝ) T,
          ∑ i : r, 2 * w s i * (M₃ *ᵥ w s) i ≤ C * φ s := by
        intro s _
        have hrow : ∀ i : r, 2 * w s i * (M₃ *ᵥ w s) i ≤ 2 * Mmax * φ s := by
          intro i
          have hwi_le : 2 * |w s i| * |(M₃ *ᵥ w s) i| ≤ 2 * Mmax * φ s := by
            calc
              2 * |w s i| * |(M₃ *ᵥ w s) i|
                  = 2 * |w s i| * |∑ j : r, M₃ i j * w s j| := rfl
              _ ≤ 2 * |w s i| * (∑ j : r, |M₃ i j| * |w s j|) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                simpa [abs_mul] using
                  Finset.abs_sum_le_sum_abs (fun j ↦ M₃ i j * w s j) Finset.univ
              _ = ∑ j : r, |M₃ i j| * (2 * |w s i| * |w s j|) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              _ ≤ ∑ j : r, |M₃ i j| * ((w s i) ^ 2 + (w s j) ^ 2) := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                nlinarith [sq_nonneg (|w s i| - |w s j|), sq_abs (w s i), sq_abs (w s j)]
              _ ≤ ∑ j : r, |M₃ i j| * (φ s + φ s) := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hi_le : (w s i) ^ 2 ≤ φ s :=
                  Finset.single_le_sum (f := fun k : r ↦ (w s k) ^ 2)
                    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
                have hj_le : (w s j) ^ 2 ≤ φ s :=
                  Finset.single_le_sum (f := fun k : r ↦ (w s k) ^ 2)
                    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
                linarith
              _ = 2 * (∑ j : r, |M₃ i j|) * φ s := by
                rw [← Finset.sum_mul]; ring
              _ ≤ 2 * Mmax * φ s := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
                have hi : ∑ j' : r, |M₃ i j'| ≤ ∑ i' : r, ∑ j' : r, |M₃ i' j'| :=
                  Finset.single_le_sum (f := fun i' : r ↦ ∑ j' : r, |M₃ i' j'|)
                    (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _)
                    (Finset.mem_univ i)
                dsimp [Mmax]
                linarith
          calc
            2 * w s i * (M₃ *ᵥ w s) i ≤ |2 * w s i * (M₃ *ᵥ w s) i| := le_abs_self _
            _ = 2 * |w s i| * |(M₃ *ᵥ w s) i| := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * Mmax * φ s := hwi_le
        calc
          ∑ i : r, 2 * w s i * (M₃ *ᵥ w s) i ≤ ∑ _i : r, 2 * Mmax * φ s :=
            Finset.sum_le_sum fun i _ ↦ hrow i
          _ = C * φ s := by simp [C, Mmax]; ring
      let ψ : ℝ → ℝ := fun s ↦ Real.exp (-C * s) * φ s
      have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
          HasDerivWithinAt ψ
            (Real.exp (-C * s) * (∑ i : r, 2 * w s i * (M₃ *ᵥ w s) i - C * φ s))
            (Set.Icc 0 T) s := by
        intro s hs
        have hlin : HasDerivAt (fun τ : ℝ ↦ (-C) * τ) (-C) s := by
          simpa using (hasDerivAt_id s).const_mul (-C)
        have hexp : HasDerivWithinAt (fun τ : ℝ ↦ Real.exp (-C * τ))
            (Real.exp (-C * s) * (-C)) (Set.Icc 0 T) s :=
          ((Real.hasDerivAt_exp ((-C) * s)).comp s hlin).hasDerivWithinAt
        refine (hexp.mul (hφ_deriv s hs)).congr_deriv ?_
        ring
      have hψ_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) T,
          Real.exp (-C * s) * (∑ i : r, 2 * w s i * (M₃ *ᵥ w s) i - C * φ s) ≤ 0 := by
        intro s hs
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hle_energy s hs))
      have hψ_le : ψ t ≤ ψ 0 :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) T)
          (fun s hs ↦ (hψ_deriv s hs).continuousWithinAt)
          (fun s hs ↦ (hψ_deriv s (interior_subset hs)).mono interior_subset)
          (fun s hs ↦ hψ_nonpos s (interior_subset hs))
          ⟨le_rfl, hT⟩ ht ht.1
      have hw0 : w 0 = 0 := by simp [w, hζ_init, hζ₀]
      have hψ0 : ψ 0 = 0 := by simp [ψ, φ, hw0]
      rw [hψ0] at hψ_le
      have hφ_nonneg : 0 ≤ φ t := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
      have hφ_le_zero : φ t ≤ 0 :=
        nonpos_of_mul_nonpos_right hψ_le (Real.exp_pos _)
      have hφ_zero : φ t = 0 := le_antisymm hφ_le_zero hφ_nonneg
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)] at hφ_zero
      ext i
      exact sq_eq_zero_iff.mp (hφ_zero i (Finset.mem_univ i))
  exact ⟨ζ, hζ_on, fun t ht ↦ sub_eq_zero.mp (hw_zero t ht)⟩

end KalmanSubsystem

end Papers.arxiv_2410_24167
