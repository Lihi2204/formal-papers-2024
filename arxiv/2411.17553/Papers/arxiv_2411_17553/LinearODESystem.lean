module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurij Salmaniw, Alexander P Browning,
   "Structural identifiability of linear-in-parameter parabolic PDEs through auxiliary elliptic
   operators", arXiv:2411.17553, https://arxiv.org/abs/2411.17553. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Structural Identifiability of Fully Observed Linear Constant-Coefficient ODE Systems

This module formalizes the linear constant-coefficient ordinary differential equation prototype
and its structural identifiability analysis via commuting singular perturbations under standard
Lean axioms:

1. **Linear homogeneous ODE initial-value problem and matrix-exponential fundamental solution**:
   `IsLinearODEIVPSol`, `IsGlobalLinearODEIVPSol`, and `odeExpSol`, together with differentiability
   (`hasDerivAt_odeExpSol`), semigroup additivity (`odeExpSol_add_time`), existence
   (`isLinearODEIVPSol_odeExpSol`), and initial-value uniqueness
   (`eq_odeExpSol_of_isLinearODEIVPSol`, `isLinearODEIVPSol_unique`).
2. **Parameter distinguishability and single-experiment identifiability**:
   `AreODEIndistinguishable`, `AreODEDistinguishable`, `IsODEIdentifiableFrom`, and equivalence
   between trajectory indistinguishability and shared classical solutions
   (`areODEIndistinguishable_iff_simultaneous_sol`).
3. **Commuting singular perturbation criterion**: nontrivial kernel existence for singular
   matrices (`exists_ker_ne_zero_of_not_isUnit`), invariance of the matrix-exponential trajectory
   inside the kernel of a commuting matrix (`mul_odeExpSol_eq_zero_of_commute_ker`), and
   simultaneous solvability with parameter indistinguishability
   (`ode_simultaneous_sol_of_commute_ker`, `ode_simultaneous_sol_of_det_eq_zero`).
4. **Planar centralizer characterization and concrete indistinguishable pairs**:
   `example1Matrix`, its closed-form general solution `example1GenSol` (`odeExpSol_example1Matrix`),
   exact two-parameter centralizer characterization `commute_example1Matrix_iff` via
   `example1Commutant`, singular kernel non-identifiability (`example1_indistinguishable`), and
   the planar indistinguishable pair `fig1aMatrix1`, `fig1aMatrix2`, `fig1aInitial`
   (`fig1a_indistinguishable`).

## Main declarations

* `Papers.«arxiv-2411.17553».IsLinearODEIVPSol`,
  `Papers.«arxiv-2411.17553».IsGlobalLinearODEIVPSol`,
  `Papers.«arxiv-2411.17553».odeExpSol`,
  `Papers.«arxiv-2411.17553».hasDerivAt_odeExpSol`,
  `Papers.«arxiv-2411.17553».isLinearODEIVPSol_odeExpSol`,
  `Papers.«arxiv-2411.17553».eq_odeExpSol_of_isLinearODEIVPSol`.
* `Papers.«arxiv-2411.17553».AreODEIndistinguishable`,
  `Papers.«arxiv-2411.17553».AreODEDistinguishable`,
  `Papers.«arxiv-2411.17553».IsODEIdentifiableFrom`,
  `Papers.«arxiv-2411.17553».areODEIndistinguishable_iff_simultaneous_sol`.
* `Papers.«arxiv-2411.17553».ode_simultaneous_sol_of_commute_ker`,
  `Papers.«arxiv-2411.17553».ode_simultaneous_sol_of_det_eq_zero`.
* `Papers.«arxiv-2411.17553».example1Matrix`,
  `Papers.«arxiv-2411.17553».example1GenSol`,
  `Papers.«arxiv-2411.17553».example1Commutant`,
  `Papers.«arxiv-2411.17553».odeExpSol_example1Matrix`,
  `Papers.«arxiv-2411.17553».commute_example1Matrix_iff`,
  `Papers.«arxiv-2411.17553».example1_indistinguishable`,
  `Papers.«arxiv-2411.17553».fig1a_indistinguishable`.

## Source correspondence

Formalizes `arXiv:2411.17553` (version in `main.tex`), Section 1
Figure 1a (`\label{fig1}`) and Section 2 (`\label{secODEs}`):
* `\label{eq:linear_homogeneous_ODE_proto}` — `IsLinearODEIVPSol`, `IsGlobalLinearODEIVPSol`,
  `odeExpSol`, `hasDerivAt_odeExpSol`, `isLinearODEIVPSol_odeExpSol`,
  `eq_odeExpSol_of_isLinearODEIVPSol`, `AreODEIndistinguishable`, `AreODEDistinguishable`,
  `IsODEIdentifiableFrom`.
* `\label{prop:ODE_prop_1}` — `exists_ker_ne_zero_of_not_isUnit`,
  `mul_odeExpSol_eq_zero_of_commute_ker`, `ode_simultaneous_sol_of_commute_ker`,
  `ode_simultaneous_sol_of_det_eq_zero`.
* Example 2.1 — `example1Matrix`, `example1GenSol`, `odeExpSol_example1Matrix`,
  `example1Commutant`, `commute_example1Matrix_iff`, `det_example1Commutant`,
  `example1Commutant_ne_zero_and_a_ne_zero`, `example1_indistinguishable` (note that
  `example1Commutant_ne_zero_and_a_ne_zero` verifies that any nonzero pair $(a, b)$ satisfying
  $a(a + 2b) - 3b^2 = 0$ automatically has $a \neq 0$, justifying division by $a$).
* Fig. 1a — `fig1aMatrix1`, `fig1aMatrix2`, `fig1aInitial`, `fig1a_indistinguishable`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_17553

open Matrix NormedSpace

/-! ### Private Matrix-Exponential Bridge to Endomorphism Banach Algebra -/

private def matToEndCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃ₐ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
  Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap (Fin n → ℝ))

private lemma matToEndCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matToEndCLM n M v = M *ᵥ v := by
  rfl

private lemma matToEndCLM_exp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    matToEndCLM n (NormedSpace.exp M) = NormedSpace.exp (matToEndCLM n M) := by
  let e := matToEndCLM n
  have hcont : Continuous e.symm.toLinearMap :=
    e.symm.toLinearMap.continuous_of_finiteDimensional
  have hsum_clm :
      HasSum (fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • (e M) ^ k) (NormedSpace.exp (e M)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (e M)
  have hsum_mat :
      HasSum (fun k : ℕ ↦ e.symm ((Nat.factorial k : ℝ)⁻¹ • (e M) ^ k))
        (e.symm (NormedSpace.exp (e M))) :=
    hsum_clm.map e.symm.toLinearMap.toAddMonoidHom hcont
  have hterm : (fun k : ℕ ↦ e.symm ((Nat.factorial k : ℝ)⁻¹ • (e M) ^ k)) =
      fun k : ℕ ↦ (Nat.factorial k : ℝ)⁻¹ • M ^ k := by
    funext k
    rw [map_smul, map_pow, e.symm_apply_apply]
  rw [hterm] at hsum_mat
  have hexp : NormedSpace.exp M = e.symm (NormedSpace.exp (e M)) := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ) M, hsum_mat.tsum_eq]
  simpa [e] using congrArg e hexp

private lemma exp_mulVec_eq_exp_matToEndCLM {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    NormedSpace.exp M *ᵥ v = (NormedSpace.exp (matToEndCLM n M)) v := by
  rw [← matToEndCLM_apply, matToEndCLM_exp]

private lemma eq_of_hasDerivAt_zero_on_Ici {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0))
    (hderiv : ∀ t : ℝ, 0 < t → HasDerivAt f 0 t)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 := by
  have hsub : Set.Icc 0 t ⊆ Set.Ici 0 := fun s hs ↦ hs.1
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (hcont.mono hsub) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv s hs.1).deriv]
  have hanti : AntitoneOn f (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hcont.mono hsub) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hderiv s hs.1).deriv]
  exact le_antisymm (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

/-! ### Linear Homogeneous ODE Initial-Value Problem and Matrix Exponential -/

/-- A trajectory `X : ℝ → Fin n → ℝ` is a classical solution to the homogeneous linear ODE
initial-value problem $\dot{X}(t) = M X(t)$ ($t > 0$) with $X(0) = X_0$ and continuity on
$[0, \infty)$. -/
def IsLinearODEIVPSol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Fin n → ℝ) (X : ℝ → Fin n → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → HasDerivAt X (M *ᵥ X t) t) ∧
    ContinuousOn X (Set.Ici 0) ∧ X 0 = X₀

/-- Unapplied definitional equality for `IsLinearODEIVPSol`. -/
theorem isLinearODEIVPSol_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Fin n → ℝ) (X : ℝ → Fin n → ℝ) :
    IsLinearODEIVPSol M X₀ X =
      ((∀ t : ℝ, 0 < t → HasDerivAt X (M *ᵥ X t) t) ∧
        ContinuousOn X (Set.Ici 0) ∧ X 0 = X₀) := by
  rfl

@[simp, grind =]
theorem isLinearODEIVPSol_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Fin n → ℝ) (X : ℝ → Fin n → ℝ) :
    IsLinearODEIVPSol M X₀ X ↔
      (∀ t : ℝ, 0 < t → HasDerivAt X (M *ᵥ X t) t) ∧
        ContinuousOn X (Set.Ici 0) ∧ X 0 = X₀ := by
  exact Iff.rfl

/-- Global whole-line variant of the linear homogeneous ODE initial-value problem:
$\dot{X}(t) = M X(t)$ for all $t \in \mathbb{R}$ and $X(0) = X_0$. -/
def IsGlobalLinearODEIVPSol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Fin n → ℝ) (X : ℝ → Fin n → ℝ) : Prop :=
  (∀ t : ℝ, HasDerivAt X (M *ᵥ X t) t) ∧ X 0 = X₀

/-- Unapplied definitional equality for `IsGlobalLinearODEIVPSol`. -/
theorem isGlobalLinearODEIVPSol_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Fin n → ℝ) (X : ℝ → Fin n → ℝ) :
    IsGlobalLinearODEIVPSol M X₀ X =
      ((∀ t : ℝ, HasDerivAt X (M *ᵥ X t) t) ∧ X 0 = X₀) := by
  rfl

@[simp, grind =]
theorem isGlobalLinearODEIVPSol_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Fin n → ℝ) (X : ℝ → Fin n → ℝ) :
    IsGlobalLinearODEIVPSol M X₀ X ↔
      (∀ t : ℝ, HasDerivAt X (M *ᵥ X t) t) ∧ X 0 = X₀ := by
  exact Iff.rfl

/-- Every global linear ODE solution on $\mathbb{R}$ restricts to a forward-time initial-value
solution on $[0, \infty)$. -/
theorem IsGlobalLinearODEIVPSol.isLinearODEIVPSol {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {X₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ}
    (hX : IsGlobalLinearODEIVPSol M X₀ X) : IsLinearODEIVPSol M X₀ X := by
  have hcont : Continuous X :=
    continuous_iff_continuousAt.mpr fun t ↦ (hX.1 t).continuousAt
  exact ⟨fun t _ ↦ hX.1 t, hcont.continuousOn, hX.2⟩

/-- The matrix-exponential fundamental trajectory $X(t) = \mathrm{e}^{t M} X_0$ of the homogeneous
linear ODE system $\dot{X} = M X$ with initial state $X_0$. -/
def odeExpSol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  NormedSpace.exp (t • M) *ᵥ X₀

/-- Unapplied definitional equality for `odeExpSol`. -/
theorem odeExpSol_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    odeExpSol M X₀ = fun t ↦ NormedSpace.exp (t • M) *ᵥ X₀ := by
  rfl

@[simp, grind =]
theorem odeExpSol_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Fin n → ℝ) (t : ℝ) :
    odeExpSol M X₀ t = NormedSpace.exp (t • M) *ᵥ X₀ := by
  rfl

/-- At time $t = 0$, the matrix-exponential trajectory equals the initial condition $X_0$. -/
theorem odeExpSol_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    odeExpSol M X₀ 0 = X₀ := by
  simp

/-- For the zero coefficient matrix, the trajectory remains identically equal to $X_0$. -/
theorem odeExpSol_zero_matrix {n : ℕ} (X₀ : Fin n → ℝ) (t : ℝ) :
    odeExpSol (0 : Matrix (Fin n) (Fin n) ℝ) X₀ t = X₀ := by
  simp

/-- From the zero initial state, the trajectory vanishes at every time $t$. -/
theorem odeExpSol_zero_ic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    odeExpSol M (0 : Fin n → ℝ) t = 0 := by
  simp

/-- One-parameter semigroup law
$\mathrm{e}^{(s + t)M} X_0 = \mathrm{e}^{s M} (\mathrm{e}^{t M} X_0)$ for `odeExpSol`. -/
theorem odeExpSol_add_time {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Fin n → ℝ) (s t : ℝ) :
    odeExpSol M X₀ (s + t) = odeExpSol M (odeExpSol M X₀ t) s := by
  have hcomm : Commute (s • M) (t • M) := ((Commute.refl M).smul_left s).smul_right t
  rw [odeExpSol_apply, odeExpSol_apply, odeExpSol_apply, add_smul,
    Matrix.exp_add_of_commute _ _ hcomm, Matrix.mulVec_mulVec]

/-- Time derivative of the matrix-exponential trajectory:
$\frac{\mathrm{d}}{\mathrm{d}t}(\mathrm{e}^{t M} X_0) = M (\mathrm{e}^{t M} X_0)$. -/
theorem hasDerivAt_odeExpSol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (odeExpSol M X₀) (M *ᵥ odeExpSol M X₀ t) t := by
  let L := matToEndCLM n M
  let ev : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.apply ℝ (Fin n → ℝ) X₀
  have hfun : odeExpSol M X₀ = fun s : ℝ ↦ ev (NormedSpace.exp (s • L)) := by
    ext s i
    rw [odeExpSol_apply, exp_mulVec_eq_exp_matToEndCLM, map_smul]
    rfl
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L))
      (L * NormedSpace.exp (t • L)) t :=
    hasDerivAt_exp_smul_const' L t
  have hcomp : HasDerivAt (fun s : ℝ ↦ ev (NormedSpace.exp (s • L)))
      (ev (L * NormedSpace.exp (t • L))) t :=
    ev.hasFDerivAt.comp_hasDerivAt t hexp
  have hval : ev (L * NormedSpace.exp (t • L)) = M *ᵥ odeExpSol M X₀ t := by
    change L (NormedSpace.exp (t • L) X₀) = M *ᵥ odeExpSol M X₀ t
    rw [odeExpSol_apply, exp_mulVec_eq_exp_matToEndCLM, map_smul]
    rfl
  rw [hval] at hcomp
  exact hcomp.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)

/-- Continuity of the matrix-exponential trajectory `odeExpSol M X₀` on $\mathbb{R}$. -/
theorem continuous_odeExpSol {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    Continuous (odeExpSol M X₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_odeExpSol M X₀ t).continuousAt

/-- The matrix-exponential trajectory solves the global linear ODE initial-value problem on
$\mathbb{R}$. -/
theorem isGlobalLinearODEIVPSol_odeExpSol {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    IsGlobalLinearODEIVPSol M X₀ (odeExpSol M X₀) :=
  ⟨hasDerivAt_odeExpSol M X₀, odeExpSol_zero M X₀⟩

/-- The matrix-exponential trajectory solves the forward-time linear ODE initial-value problem on
$[0, \infty)$. -/
theorem isLinearODEIVPSol_odeExpSol {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    IsLinearODEIVPSol M X₀ (odeExpSol M X₀) :=
  (isGlobalLinearODEIVPSol_odeExpSol M X₀).isLinearODEIVPSol

/-- Forward-time uniqueness for the linear homogeneous ODE initial-value problem: every classical
solution `X` of `IsLinearODEIVPSol M X₀ X` agrees with `odeExpSol M X₀` for all $t \ge 0$. -/
theorem eq_odeExpSol_of_isLinearODEIVPSol {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {X₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ}
    (hX : IsLinearODEIVPSol M X₀ X) {t : ℝ} (ht : 0 ≤ t) :
    X t = odeExpSol M X₀ t := by
  let L := matToEndCLM n M
  let B : ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.id ℝ ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
  let U : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun s ↦ NormedSpace.exp (s • (-L))
  let Y : ℝ → Fin n → ℝ := fun s ↦ B (U s) (X s)
  have hU_deriv : ∀ s : ℝ, HasDerivAt U (NormedSpace.exp (s • (-L)) * (-L)) s :=
    fun s ↦ hasDerivAt_exp_smul_const (-L) s
  have hU_cont : Continuous U :=
    continuous_iff_continuousAt.mpr fun s ↦ (hU_deriv s).continuousAt
  have hY_cont : ContinuousOn Y (Set.Ici 0) :=
    B.isBoundedBilinearMap.continuous.comp_continuousOn (hU_cont.continuousOn.prodMk hX.2.1)
  have hY_deriv : ∀ s : ℝ, 0 < s → HasDerivAt Y 0 s := by
    intro s hs
    have hbil := B.hasDerivAt_of_bilinear (fun _ ↦ hU_deriv s) (fun _ ↦ hX.1 s hs)
    have hzero : B (U s) (M *ᵥ X s) + B (NormedSpace.exp (s • (-L)) * (-L)) (X s) = 0 := by
      change (NormedSpace.exp (s • (-L))) (L (X s)) +
        (NormedSpace.exp (s • (-L))) (-(L (X s))) = 0
      rw [map_neg, add_neg_cancel]
    rwa [hzero] at hbil
  have hYt : Y t = Y 0 := by
    ext i
    have hi_cont : ContinuousOn (fun s ↦ Y s i) (Set.Ici 0) :=
      (continuous_apply i).comp_continuousOn hY_cont
    have hi_deriv : ∀ s : ℝ, 0 < s → HasDerivAt (fun r ↦ Y r i) 0 s :=
      fun s hs ↦ (hasDerivAt_pi.mp (hY_deriv s hs)) i
    exact eq_of_hasDerivAt_zero_on_Ici hi_cont hi_deriv ht
  have hY0 : Y 0 = X₀ := by
    simp [Y, B, U, hX.2.2]
  have hYt_eq : NormedSpace.exp ((-t) • M) *ᵥ X t = X₀ := by
    have h1 : Y t = NormedSpace.exp ((-t) • M) *ᵥ X t := by
      rw [exp_mulVec_eq_exp_matToEndCLM, map_smul, neg_smul, ← smul_neg]
      rfl
    rw [← h1, hYt, hY0]
  calc
    X t = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ X t := (Matrix.one_mulVec (X t)).symm
    _ = NormedSpace.exp (t • M + (-t) • M) *ᵥ X t := by
          rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    _ = NormedSpace.exp (t • M) *ᵥ (NormedSpace.exp ((-t) • M) *ᵥ X t) := by
          rw [Matrix.exp_add_of_commute _ _ (((Commute.refl M).smul_left t).smul_right (-t)),
            Matrix.mulVec_mulVec]
    _ = odeExpSol M X₀ t := by rw [hYt_eq, odeExpSol_apply]

/-- Whole-line uniqueness for global solutions of $\dot{X} = M X$, $X(0) = X_0$. -/
theorem eq_odeExpSol_of_isGlobalLinearODEIVPSol {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {X₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ}
    (hX : IsGlobalLinearODEIVPSol M X₀ X) (t : ℝ) :
    X t = odeExpSol M X₀ t := by
  rcases le_total 0 t with ht | ht
  · exact eq_odeExpSol_of_isLinearODEIVPSol hX.isLinearODEIVPSol ht
  · let Z : ℝ → Fin n → ℝ := fun s ↦ X (-s)
    have hZ : IsGlobalLinearODEIVPSol (-M) X₀ Z := by
      refine ⟨fun s ↦ ?_, by simp [Z, hX.2]⟩
      have hd : HasDerivAt Z ((-1 : ℝ) • (M *ᵥ X (-s))) s :=
        (hX.1 (-s)).scomp s (hasDerivAt_id' s).neg
      simpa only [neg_one_smul, Matrix.neg_mulVec] using hd
    have hZt := eq_odeExpSol_of_isLinearODEIVPSol hZ.isLinearODEIVPSol (neg_nonneg.mpr ht)
    simpa [Z, odeExpSol_apply, smul_neg, neg_smul] using hZt

/-- Two classical solutions of `IsLinearODEIVPSol M X₀` coincide for all $t \ge 0$. -/
theorem isLinearODEIVPSol_unique {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {X₀ : Fin n → ℝ} {X Y : ℝ → Fin n → ℝ}
    (hX : IsLinearODEIVPSol M X₀ X) (hY : IsLinearODEIVPSol M X₀ Y)
    {t : ℝ} (ht : 0 ≤ t) : X t = Y t :=
  (eq_odeExpSol_of_isLinearODEIVPSol hX ht).trans
    (eq_odeExpSol_of_isLinearODEIVPSol hY ht).symm

/-! ### ODE Parameter Distinguishability and Identifiability -/

/-- Two distinct coefficient matrices `M₁` and `M₂` are indistinguishable with respect to an
initial condition `X₀` if their forward trajectories coincide at every $t \ge 0$. -/
def AreODEIndistinguishable {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) : Prop :=
  M₁ ≠ M₂ ∧ ∀ t : ℝ, 0 ≤ t → odeExpSol M₁ X₀ t = odeExpSol M₂ X₀ t

/-- Unapplied definitional equality for `AreODEIndistinguishable`. -/
theorem areODEIndistinguishable_def {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    AreODEIndistinguishable M₁ M₂ X₀ =
      (M₁ ≠ M₂ ∧ ∀ t : ℝ, 0 ≤ t → odeExpSol M₁ X₀ t = odeExpSol M₂ X₀ t) := by
  rfl

@[simp, grind =]
theorem areODEIndistinguishable_iff {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    AreODEIndistinguishable M₁ M₂ X₀ ↔
      M₁ ≠ M₂ ∧ ∀ t : ℝ, 0 ≤ t → odeExpSol M₁ X₀ t = odeExpSol M₂ X₀ t := by
  exact Iff.rfl

/-- Two distinct coefficient matrices `M₁` and `M₂` are distinguishable with respect to `X₀` if
their forward trajectories differ at some time $t > 0$. -/
def AreODEDistinguishable {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) : Prop :=
  M₁ ≠ M₂ ∧ ∃ t : ℝ, 0 < t ∧ odeExpSol M₁ X₀ t ≠ odeExpSol M₂ X₀ t

/-- Unapplied definitional equality for `AreODEDistinguishable`. -/
theorem areODEDistinguishable_def {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    AreODEDistinguishable M₁ M₂ X₀ =
      (M₁ ≠ M₂ ∧ ∃ t : ℝ, 0 < t ∧ odeExpSol M₁ X₀ t ≠ odeExpSol M₂ X₀ t) := by
  rfl

@[simp, grind =]
theorem areODEDistinguishable_iff {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    AreODEDistinguishable M₁ M₂ X₀ ↔
      M₁ ≠ M₂ ∧ ∃ t : ℝ, 0 < t ∧ odeExpSol M₁ X₀ t ≠ odeExpSol M₂ X₀ t := by
  exact Iff.rfl

/-- Negation duality between `AreODEDistinguishable` and `AreODEIndistinguishable` for distinct
matrices `M₁ ≠ M₂`. -/
theorem areODEDistinguishable_iff_not_indistinguishable {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (hM : M₁ ≠ M₂) (X₀ : Fin n → ℝ) :
    AreODEDistinguishable M₁ M₂ X₀ ↔ ¬ AreODEIndistinguishable M₁ M₂ X₀ := by
  constructor
  · rintro ⟨_, t, ht, hne⟩ ⟨_, hall⟩
    exact hne (hall t ht.le)
  · intro hnot
    refine ⟨hM, ?_⟩
    by_contra! hall
    apply hnot
    refine ⟨hM, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · exact hall t ht_pos

/-- Equivalence between `AreODEIndistinguishable M₁ M₂ X₀` and existence of a single forward-time
trajectory simultaneously solving both ODE initial-value problems. -/
theorem areODEIndistinguishable_iff_simultaneous_sol {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → ℝ) :
    AreODEIndistinguishable M₁ M₂ X₀ ↔
      M₁ ≠ M₂ ∧ ∃ X : ℝ → Fin n → ℝ,
        IsLinearODEIVPSol M₁ X₀ X ∧ IsLinearODEIVPSol M₂ X₀ X := by
  constructor
  · rintro ⟨hM, heq⟩
    refine ⟨hM, odeExpSol M₁ X₀, isLinearODEIVPSol_odeExpSol M₁ X₀, ?_⟩
    refine ⟨fun t ht ↦ ?_, (continuous_odeExpSol M₁ X₀).continuousOn, odeExpSol_zero M₁ X₀⟩
    have hev : odeExpSol M₁ X₀ =ᶠ[nhds t] odeExpSol M₂ X₀ := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact heq s (le_of_lt hs)
    rw [heq t ht.le]
    exact (hasDerivAt_odeExpSol M₂ X₀ t).congr_of_eventuallyEq hev
  · rintro ⟨hM, X, hX₁, hX₂⟩
    refine ⟨hM, fun t ht ↦ ?_⟩
    rw [← eq_odeExpSol_of_isLinearODEIVPSol hX₁ ht, eq_odeExpSol_of_isLinearODEIVPSol hX₂ ht]

/-- Single-experiment structural identifiability of the linear ODE family on a parameter set `Γ`
from initial state `X₀`: every pair of distinct matrices in `Γ` is distinguishable from `X₀`. -/
def IsODEIdentifiableFrom {n : ℕ}
    (Γ : Set (Matrix (Fin n) (Fin n) ℝ)) (X₀ : Fin n → ℝ) : Prop :=
  ∀ M₁ ∈ Γ, ∀ M₂ ∈ Γ, M₁ ≠ M₂ → ∃ t : ℝ, 0 < t ∧ odeExpSol M₁ X₀ t ≠ odeExpSol M₂ X₀ t

/-- Unapplied definitional equality for `IsODEIdentifiableFrom`. -/
theorem isODEIdentifiableFrom_def {n : ℕ}
    (Γ : Set (Matrix (Fin n) (Fin n) ℝ)) (X₀ : Fin n → ℝ) :
    IsODEIdentifiableFrom Γ X₀ =
      (∀ M₁ ∈ Γ, ∀ M₂ ∈ Γ, M₁ ≠ M₂ →
        ∃ t : ℝ, 0 < t ∧ odeExpSol M₁ X₀ t ≠ odeExpSol M₂ X₀ t) := by
  rfl

@[simp, grind =]
theorem isODEIdentifiableFrom_iff {n : ℕ}
    (Γ : Set (Matrix (Fin n) (Fin n) ℝ)) (X₀ : Fin n → ℝ) :
    IsODEIdentifiableFrom Γ X₀ ↔
      ∀ M₁ ∈ Γ, ∀ M₂ ∈ Γ, M₁ ≠ M₂ →
        ∃ t : ℝ, 0 < t ∧ odeExpSol M₁ X₀ t ≠ odeExpSol M₂ X₀ t := by
  exact Iff.rfl

/-- Any pair of indistinguishable matrices in `Γ` refutes identifiability on `Γ`. -/
theorem not_isODEIdentifiableFrom_of_indistinguishable {n : ℕ}
    {Γ : Set (Matrix (Fin n) (Fin n) ℝ)} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} {X₀ : Fin n → ℝ}
    (h₁ : M₁ ∈ Γ) (h₂ : M₂ ∈ Γ) (hind : AreODEIndistinguishable M₁ M₂ X₀) :
    ¬ IsODEIdentifiableFrom Γ X₀ := by
  intro hid
  obtain ⟨t, ht, hne⟩ := hid M₁ h₁ M₂ h₂ hind.1
  exact hne (hind.2 t ht.le)

/-! ### Commuting Singular Perturbation Criterion -/

/-- Every singular square real matrix admits a nonzero kernel vector $X_0 \neq 0$ with
$M X_0 = 0$. -/
theorem exists_ker_ne_zero_of_not_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h_sing : ¬ IsUnit M) : ∃ X₀ : Fin n → ℝ, X₀ ≠ 0 ∧ M *ᵥ X₀ = 0 := by
  have hdet_not_unit : ¬ IsUnit M.det := mt (Matrix.isUnit_iff_isUnit_det M).mpr h_sing
  have hdet_zero : M.det = 0 := by
    simpa [isUnit_iff_ne_zero] using hdet_not_unit
  exact Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero

/-- If `M₁` commutes with `M` and $M X_0 = 0$, then the trajectory $\mathrm{e}^{t M_1} X_0$ stays
in $\ker(M)$ for all $t \in \mathbb{R}$. -/
theorem mul_odeExpSol_eq_zero_of_commute_ker {n : ℕ}
    {M₁ M : Matrix (Fin n) (Fin n) ℝ} (h_comm : Commute M₁ M)
    {X₀ : Fin n → ℝ} (h_ker : M *ᵥ X₀ = 0) (t : ℝ) :
    M *ᵥ odeExpSol M₁ X₀ t = 0 := by
  have hexp_comm : Commute M (NormedSpace.exp (t • M₁)) :=
    (h_comm.smul_left t).symm.exp_right
  rw [odeExpSol_apply, Matrix.mulVec_mulVec, hexp_comm.eq, ← Matrix.mulVec_mulVec, h_ker,
    Matrix.mulVec_zero]

/-- If `M₁` commutes with `M` and $M X_0 = 0$, then the trajectories generated by `M₁` and
`M₁ + M` from `X₀` coincide at every $t \in \mathbb{R}$, proved by differentiating
$\mathrm{e}^{t M_1} X_0$ and subtracting $M \mathrm{e}^{t M_1} X_0 = \mathrm{e}^{t M_1} M X_0 = 0$.
-/
theorem odeExpSol_add_eq_of_commute_ker {n : ℕ}
    {M₁ M : Matrix (Fin n) (Fin n) ℝ} (h_comm : Commute M₁ M)
    {X₀ : Fin n → ℝ} (h_ker : M *ᵥ X₀ = 0) :
    odeExpSol (M₁ + M) X₀ = odeExpSol M₁ X₀ := by
  have hglobal : IsGlobalLinearODEIVPSol (M₁ + M) X₀ (odeExpSol M₁ X₀) := by
    refine ⟨fun t ↦ ?_, odeExpSol_zero M₁ X₀⟩
    have hker_t := mul_odeExpSol_eq_zero_of_commute_ker h_comm h_ker t
    have hrhs : (M₁ + M) *ᵥ odeExpSol M₁ X₀ t = M₁ *ᵥ odeExpSol M₁ X₀ t := by
      rw [Matrix.add_mulVec, hker_t, add_zero]
    rw [hrhs]
    exact hasDerivAt_odeExpSol M₁ X₀ t
  funext t
  exact (eq_odeExpSol_of_isGlobalLinearODEIVPSol hglobal t).symm

/-- Commuting singular perturbation criterion for linear ODE systems: if `M` is singular, nonzero,
and commutes with `M₁`, then $\ker(M)$ contains a nonzero initial condition, and for every
$X_0 \in \ker(M)$ the matrix $M_2 = M_1 + M$ is distinct from $M_1$, generates the identical
trajectory on $\mathbb{R}$, shares the forward-time IVP solution $\mathrm{e}^{t M_1} X_0$, and is
indistinguishable from $M_1$ with respect to $X_0$. -/
theorem ode_simultaneous_sol_of_commute_ker {n : ℕ}
    {M₁ M : Matrix (Fin n) (Fin n) ℝ}
    (h_sing : ¬ IsUnit M) (h_ne : M ≠ 0) (h_comm : Commute M₁ M) :
    (∃ X₀ : Fin n → ℝ, X₀ ≠ 0 ∧ M *ᵥ X₀ = 0) ∧
      ∀ X₀ : Fin n → ℝ, M *ᵥ X₀ = 0 →
        M₁ + M ≠ M₁ ∧
          odeExpSol M₁ X₀ = odeExpSol (M₁ + M) X₀ ∧
          IsLinearODEIVPSol M₁ X₀ (odeExpSol M₁ X₀) ∧
          IsLinearODEIVPSol (M₁ + M) X₀ (odeExpSol M₁ X₀) ∧
          AreODEIndistinguishable M₁ (M₁ + M) X₀ := by
  refine ⟨exists_ker_ne_zero_of_not_isUnit h_sing, fun X₀ h_ker ↦ ?_⟩
  have hM₂_ne : M₁ + M ≠ M₁ := by
    intro heq
    exact h_ne (add_left_cancel (heq.trans (add_zero M₁).symm))
  have hsol_eq : odeExpSol M₁ X₀ = odeExpSol (M₁ + M) X₀ :=
    (odeExpSol_add_eq_of_commute_ker h_comm h_ker).symm
  refine ⟨hM₂_ne, hsol_eq, isLinearODEIVPSol_odeExpSol M₁ X₀, ?_, ?_⟩
  · rw [hsol_eq]
    exact isLinearODEIVPSol_odeExpSol (M₁ + M) X₀
  · exact ⟨hM₂_ne.symm, fun t _ ↦ congrFun hsol_eq t⟩

/-- Determinant-zero formulation of the commuting singular perturbation criterion: if
$\det(M) = 0$, $M \neq 0$, and $M_1 M = M M_1$, then $\ker(M)$ contains a nonzero vector and every
$X_0 \in \ker(M)$ renders $M_1$ and $M_1 + M$ indistinguishable. -/
theorem ode_simultaneous_sol_of_det_eq_zero {n : ℕ}
    {M₁ M : Matrix (Fin n) (Fin n) ℝ}
    (h_det : M.det = 0) (h_ne : M ≠ 0) (h_comm : Commute M₁ M) :
    (∃ X₀ : Fin n → ℝ, X₀ ≠ 0 ∧ M *ᵥ X₀ = 0) ∧
      ∀ X₀ : Fin n → ℝ, M *ᵥ X₀ = 0 →
        M₁ + M ≠ M₁ ∧
          odeExpSol M₁ X₀ = odeExpSol (M₁ + M) X₀ ∧
          IsLinearODEIVPSol M₁ X₀ (odeExpSol M₁ X₀) ∧
          IsLinearODEIVPSol (M₁ + M) X₀ (odeExpSol M₁ X₀) ∧
          AreODEIndistinguishable M₁ (M₁ + M) X₀ := by
  have h_sing : ¬ IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, h_det]
    exact not_isUnit_zero
  exact ode_simultaneous_sol_of_commute_ker h_sing h_ne h_comm

/-! ### Planar Centralizer Example and Indistinguishable Trajectories -/

/-- The planar coefficient matrix $M_1 = \begin{pmatrix} 2 & 3 \\ 1 & 4 \end{pmatrix}$. -/
def example1Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, 3], ![1, 4]]

/-- Closed-form two-parameter trajectory
$X(t) = (c_1 \mathrm{e}^{5t} - 3 c_2 \mathrm{e}^t,
  c_1 \mathrm{e}^{5t} + c_2 \mathrm{e}^t)^\intercal$ for `example1Matrix`. -/
def example1GenSol (c₁ c₂ t : ℝ) : Fin 2 → ℝ :=
  ![c₁ * Real.exp (5 * t) - 3 * c₂ * Real.exp t,
    c₁ * Real.exp (5 * t) + c₂ * Real.exp t]

/-- Unapplied definitional equality for `example1GenSol`. -/
theorem example1GenSol_def (c₁ c₂ : ℝ) :
    example1GenSol c₁ c₂ = fun t ↦
      ![c₁ * Real.exp (5 * t) - 3 * c₂ * Real.exp t,
        c₁ * Real.exp (5 * t) + c₂ * Real.exp t] := by
  rfl

@[simp, grind =]
theorem example1GenSol_apply (c₁ c₂ t : ℝ) :
    example1GenSol c₁ c₂ t =
      ![c₁ * Real.exp (5 * t) - 3 * c₂ * Real.exp t,
        c₁ * Real.exp (5 * t) + c₂ * Real.exp t] := by
  rfl

/-- Every `example1GenSol c₁ c₂` solves the global planar ODE $\dot{X} = M_1 X$ with initial
condition $(c_1 - 3 c_2, c_1 + c_2)^\intercal$. -/
theorem isGlobalLinearODEIVPSol_example1GenSol (c₁ c₂ : ℝ) :
    IsGlobalLinearODEIVPSol example1Matrix ![c₁ - 3 * c₂, c₁ + c₂]
      (example1GenSol c₁ c₂) := by
  refine ⟨fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
  · have hexp5 : HasDerivAt (fun s : ℝ ↦ Real.exp (5 * s)) (5 * Real.exp (5 * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 5 * s) 5 t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (5 : ℝ)
      simpa only [mul_comm (Real.exp _)] using hlin.exp
    have hexp1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    fin_cases i
    · have hd0 : HasDerivAt (fun s : ℝ ↦ c₁ * Real.exp (5 * s) - 3 * c₂ * Real.exp s)
          (c₁ * (5 * Real.exp (5 * t)) - 3 * c₂ * Real.exp t) t :=
        (hexp5.const_mul c₁).sub (hexp1.const_mul (3 * c₂))
      refine hd0.congr_deriv ?_
      change c₁ * (5 * Real.exp (5 * t)) - 3 * c₂ * Real.exp t =
        (example1Matrix *ᵥ example1GenSol c₁ c₂ t) 0
      dsimp only [example1Matrix, example1GenSol, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two]
      dsimp
      ring
    · have hd1 : HasDerivAt (fun s : ℝ ↦ c₁ * Real.exp (5 * s) + c₂ * Real.exp s)
          (c₁ * (5 * Real.exp (5 * t)) + c₂ * Real.exp t) t :=
        (hexp5.const_mul c₁).add (hexp1.const_mul c₂)
      refine hd1.congr_deriv ?_
      change c₁ * (5 * Real.exp (5 * t)) + c₂ * Real.exp t =
        (example1Matrix *ᵥ example1GenSol c₁ c₂ t) 1
      dsimp only [example1Matrix, example1GenSol, Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_two]
      dsimp
      ring
  · ext i
    fin_cases i <;> simp [example1GenSol]

/-- Explicit matrix-exponential solution formula for `example1Matrix` in terms of the initial
condition $X_0 = (x_1(0), x_2(0))^\intercal$, with $c_1 = (x_1(0) + 3 x_2(0)) / 4$ and
$c_2 = (x_2(0) - x_1(0)) / 4$. -/
theorem odeExpSol_example1Matrix (X₀ : Fin 2 → ℝ) (t : ℝ) :
    odeExpSol example1Matrix X₀ t =
      example1GenSol ((X₀ 0 + 3 * X₀ 1) / 4) ((X₀ 1 - X₀ 0) / 4) t := by
  let c₁ := (X₀ 0 + 3 * X₀ 1) / 4
  let c₂ := (X₀ 1 - X₀ 0) / 4
  have hic : ![c₁ - 3 * c₂, c₁ + c₂] = X₀ := by
    ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, c₁, c₂] <;>
      ring
  have hsol := isGlobalLinearODEIVPSol_example1GenSol c₁ c₂
  rw [hic] at hsol
  exact (eq_odeExpSol_of_isGlobalLinearODEIVPSol hsol t).symm

/-- Two-parameter centralizer family
$M(a, b) = \begin{pmatrix} a & 3b \\ b & a + 2b \end{pmatrix}$ of `example1Matrix`. -/
def example1Commutant (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![a, 3 * b], ![b, a + 2 * b]]

/-- Exact characterization of the centralizer of `example1Matrix` in $\mathbb{R}^{2 \times 2}$:
$M_1 M = M M_1$ holds if and only if $M = \mathrm{example1Commutant}(a, b)$ for some
$a, b \in \mathbb{R}$. -/
theorem commute_example1Matrix_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Commute example1Matrix M ↔ ∃ a b : ℝ, M = example1Commutant a b := by
  constructor
  · intro hcomm
    have hmul : example1Matrix * M = M * example1Matrix := hcomm.eq
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) hmul
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0) hmul
    simp only [example1Matrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h10
    refine ⟨M 0 0, M 1 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, example1Commutant, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      linarith
  · rintro ⟨a, b, rfl⟩
    rw [Commute, SemiconjBy]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, example1Matrix, example1Commutant, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      ring

/-- Determinant of `example1Commutant a b`: $\det M(a, b) = a(a + 2b) - 3b^2$. -/
theorem det_example1Commutant (a b : ℝ) :
    (example1Commutant a b).det = a * (a + 2 * b) - 3 * b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [example1Commutant, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Any nontrivial pair $(a, b) \neq (0, 0)$ satisfying the singularity relation
$a(a + 2b) - 3b^2 = 0$ automatically has $a \neq 0$, a nonzero matrix `example1Commutant a b`,
and non-invertibility. -/
theorem example1Commutant_ne_zero_and_a_ne_zero {a b : ℝ}
    (h_nontriv : a ≠ 0 ∨ b ≠ 0) (h_det : a * (a + 2 * b) - 3 * b ^ 2 = 0) :
    a ≠ 0 ∧ example1Commutant a b ≠ 0 ∧ ¬ IsUnit (example1Commutant a b) := by
  have ha : a ≠ 0 := by
    intro ha0
    subst ha0
    have hb0 : b = 0 := by nlinarith
    rcases h_nontriv with h | h
    · exact h rfl
    · exact h hb0
  have hM_ne : example1Commutant a b ≠ 0 := by
    intro h0
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h0
    exact ha (by simpa [example1Commutant] using h00)
  have h_sing : ¬ IsUnit (example1Commutant a b) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_example1Commutant, h_det]
    exact not_isUnit_zero
  exact ⟨ha, hM_ne, h_sing⟩

/-- Complete verification of the planar commuting-kernel construction: for any nontrivial pair
$(a, b)$ with $a(a + 2b) - 3b^2 = 0$ and any $x_2 \in \mathbb{R}$, the initial vector
$X_0 = (-(3b / a) x_2, x_2)^\intercal$ lies in $\ker M(a, b)$ and makes `example1Matrix` and
`example1Matrix + example1Commutant a b` indistinguishable. -/
theorem example1_indistinguishable {a b : ℝ}
    (h_nontriv : a ≠ 0 ∨ b ≠ 0) (h_det : a * (a + 2 * b) - 3 * b ^ 2 = 0) (x₂ : ℝ) :
    let X₀ : Fin 2 → ℝ := ![-(3 * b / a) * x₂, x₂]
    example1Commutant a b *ᵥ X₀ = 0 ∧
      odeExpSol example1Matrix X₀ =
        odeExpSol (example1Matrix + example1Commutant a b) X₀ ∧
      AreODEIndistinguishable example1Matrix
        (example1Matrix + example1Commutant a b) X₀ := by
  intro X₀
  obtain ⟨ha, hM_ne, h_sing⟩ := example1Commutant_ne_zero_and_a_ne_zero h_nontriv h_det
  have h_comm : Commute example1Matrix (example1Commutant a b) :=
    (commute_example1Matrix_iff _).mpr ⟨a, b, rfl⟩
  have h_ker : example1Commutant a b *ᵥ X₀ = 0 := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, example1Commutant, X₀, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply]
      field_simp [ha]
      ring
    · simp only [Fin.mk_one, example1Commutant, X₀, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.zero_apply]
      have hrow : b * (-(3 * b / a) * x₂) + (a + 2 * b) * x₂ =
          ((a * (a + 2 * b) - 3 * b ^ 2) / a) * x₂ := by
        field_simp [ha]
        ring
      rw [hrow, h_det, zero_div, zero_mul]
  have hprop := (ode_simultaneous_sol_of_commute_ker h_sing hM_ne h_comm).2 X₀ h_ker
  exact ⟨h_ker, hprop.2.1, hprop.2.2.2.2⟩

/-- First planar matrix $M_1 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ in the introductory
indistinguishable-trajectory illustration. -/
def fig1aMatrix1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, 1]]

/-- Second planar matrix $M_2 = \begin{pmatrix} 2 & -1 \\ 1 & 0 \end{pmatrix}$ in the introductory
indistinguishable-trajectory illustration. -/
def fig1aMatrix2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2, -1], ![1, 0]]

/-- Initial vector $X_0 = (1, 1)^\intercal$ for `fig1aMatrix1` and `fig1aMatrix2`. -/
def fig1aInitial : Fin 2 → ℝ :=
  ![1, 1]

/-- Distinctness and identical exponential trajectories $(\mathrm{e}^t, \mathrm{e}^t)^\intercal$
for `fig1aMatrix1` and `fig1aMatrix2` starting from `fig1aInitial`. -/
theorem fig1a_indistinguishable :
    fig1aMatrix1 ≠ fig1aMatrix2 ∧
      (∀ t : ℝ, odeExpSol fig1aMatrix1 fig1aInitial t = ![Real.exp t, Real.exp t]) ∧
      (∀ t : ℝ, odeExpSol fig1aMatrix2 fig1aInitial t = ![Real.exp t, Real.exp t]) ∧
      AreODEIndistinguishable fig1aMatrix1 fig1aMatrix2 fig1aInitial := by
  have hne : fig1aMatrix1 ≠ fig1aMatrix2 := by
    intro h
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0) h
    norm_num [fig1aMatrix1, fig1aMatrix2] at h00
  let sol : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp t, Real.exp t]
  have hsol1 : IsGlobalLinearODEIVPSol fig1aMatrix1 fig1aInitial sol := by
    refine ⟨fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i <;>
        simpa [Fin.zero_eta, Fin.mk_one, fig1aMatrix1, sol, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] using Real.hasDerivAt_exp t
    · ext i
      fin_cases i <;> simp [sol, fig1aInitial]
  have hsol2 : IsGlobalLinearODEIVPSol fig1aMatrix2 fig1aInitial sol := by
    refine ⟨fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_, ?_⟩
    · fin_cases i
      · refine (Real.hasDerivAt_exp t).congr_deriv ?_
        change Real.exp t = (fig1aMatrix2 *ᵥ sol t) 0
        dsimp only [fig1aMatrix2, sol, Matrix.mulVec, dotProduct]
        rw [Fin.sum_univ_two]
        dsimp
        ring
      · simpa [Fin.mk_one, fig1aMatrix2, sol, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two] using Real.hasDerivAt_exp t
    · ext i
      fin_cases i <;> simp [sol, fig1aInitial]
  have heq1 : ∀ t : ℝ, odeExpSol fig1aMatrix1 fig1aInitial t = ![Real.exp t, Real.exp t] :=
    fun t ↦ (eq_odeExpSol_of_isGlobalLinearODEIVPSol hsol1 t).symm
  have heq2 : ∀ t : ℝ, odeExpSol fig1aMatrix2 fig1aInitial t = ![Real.exp t, Real.exp t] :=
    fun t ↦ (eq_odeExpSol_of_isGlobalLinearODEIVPSol hsol2 t).symm
  exact ⟨hne, heq1, heq2, hne, fun t _ ↦ (heq1 t).trans (heq2 t).symm⟩

end Papers.arxiv_2411_17553
