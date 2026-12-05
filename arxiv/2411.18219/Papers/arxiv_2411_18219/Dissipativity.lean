/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Florian Dörfler, "On analysis
   of open optimization algorithms", arXiv:2411.18219, https://arxiv.org/abs/2411.18219.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18219.LMIs
public import PaperLib.Analysis.Matrix.HermitianInverse

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incremental Dissipativity, Contraction, and LMI Certificates

This module formalizes Section 4.2, Section 5 (Steps 1–4), and the Section 5.2 eigenvalue
overshoot bound from Jaap Eising and Florian Dörfler, *"On analysis of open optimization
algorithms"* (`arXiv:2411.18219`).

## Main declarations

* **Quadratic storage bounds & continuity**: `quadStorage_norm_sq_bounds`,
  `continuous_quadStorage`.
* **Section 4.2 LMI certificates**:
  `ClosedLinearSystem.isIncrementallyDissipative_of_LMI`,
  `ClosedLinearSystem.isStrictlyIncrementallyDissipative_of_LMI`,
  `ClosedLinearSystem.isExpIncrementallyDissipative_of_LMI`.
* **Contraction implications (`\eqref{eq: nonexp}`–`\eqref{eq:stric contraction}`)**:
  `isNonexpansive_of_isIncrementallyDissipative_nonpos`,
  `isContracting_of_isStrictlyIncrementallyDissipative_nonpos`,
  `isExpContracting_of_isExpIncrementallyDissipative_nonpos`, and `ClosedLinearSystem`
  specializations.
* **Convergence of contracting systems**:
  `quadStorage_le_pow_mul_of_isExpContracting`, `tendsto_sub_zero_of_isExpContracting`,
  `existsUnique_fixedPoint_of_quadStorage_contracting`,
  `tendsto_fixedPoint_of_isContracting_continuous`.
* **Section 5 Steps 1–4 open-algorithm LMI certificates (`\eqref{eq:diss open opt}`)**:
  `OpenLinearSystem.isExpIncrementallyDissipative_of_LMI`,
  `OpenLinearSystem.isIncrementallyDissipative_of_LMI`,
  `OpenLinearSystem.isStrictlyIncrementallyDissipative_of_LMI`.
* **Section 5.2 overshoot bound**:
  `norm_sub_sq_le_pow_mul_cond_of_isExpContracting`,
  `norm_sub_stationary_sq_le_pow_mul_cond`.

## Source correspondence

Read against `onlineopt.tex` (`arXiv:2411.18219`):
* Section 4.2 (`\label{lem:LMI}`, `\label{eq:dissipation}`–`\label{eq:stric contraction}`):
  LMI dissipativity certificates, contraction implications, and fixed-point convergence.
* Section 5:
  open-algorithm dissipativity certificates from `openAlgorithmLMI`.
* Section 5.2 (overshoot inequality): `quadStorage_norm_sq_bounds`,
  `norm_sub_sq_le_pow_mul_cond_of_isExpContracting`,
  `norm_sub_stationary_sq_le_pow_mul_cond`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2411_18219

/-! ### Quadratic storage spectral bounds and continuity -/

section QuadraticBounds

private lemma dotProduct_self_eq_norm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  simpa only [quadForm_apply, one_mulVec] using quadForm_one v

/-- Two-sided Rayleigh quotient spectral bounds for `quadStorage P` when `P` is Hermitian
on a nonempty dimension `n`: `λ_min(P) * ‖v‖² ≤ vᵀ P v ≤ λ_max(P) * ‖v‖²`. -/
theorem quadStorage_norm_sq_bounds {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    hP.minEigenvalue * ‖v‖ ^ 2 ≤ quadStorage P v ∧
      quadStorage P v ≤ hP.maxEigenvalue * ‖v‖ ^ 2 := by
  rw [quadStorage_apply, ← dotProduct_self_eq_norm_sq v]
  exact ⟨hP.minEigenvalue_mul_dotProduct_le v.ofLp, hP.dotProduct_le_maxEigenvalue_mul v.ofLp⟩

/-- Continuity of the quadratic storage function `quadStorage P` on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_quadStorage {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadStorage P) := by
  have hform : (quadStorage P : EuclideanSpace ℝ (Fin n) → ℝ) =
      fun v ↦ ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) P v⟫_ℝ := by
    ext v
    rw [quadStorage_apply, inner_toEuclideanCLM]
  rw [hform]
  exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) P).continuous

end QuadraticBounds

/-! ### Section 4.2 LMI certificates (`lem:LMI` and variants) -/

section LinearSystemLMIs

private lemma closedLinearSystem_sub_step {n m p : ℕ} (sys : ClosedLinearSystem n m p)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin n)} {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin m)}
    {y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin p)}
    (h₁ : sys.IsTrajectory x₁ u₁ y₁) (h₂ : sys.IsTrajectory x₂ u₂ y₂) (k : ℕ) :
    x₁ (k + 1) - x₂ (k + 1) =
      WithLp.toLp 2 (sys.A *ᵥ (x₁ k - x₂ k).ofLp + sys.B *ᵥ (u₁ k - u₂ k).ofLp) ∧
    y₁ k - y₂ k =
      WithLp.toLp 2 (sys.C *ᵥ (x₁ k - x₂ k).ofLp + sys.D *ᵥ (u₁ k - u₂ k).ofLp) := by
  obtain ⟨hx, hy⟩ := (sys.isTrajectory_iff _ _ _).mp (h₁.sub h₂) k
  exact ⟨WithLp.ofLp_injective 2 (by simpa only [Pi.sub_apply, WithLp.ofLp_toLp] using hx),
    WithLp.ofLp_injective 2 (by simpa only [Pi.sub_apply, WithLp.ofLp_toLp] using hy)⟩

/-- Lemma `lem:LMI`: if `P ⪰ 0` and `dissipativityLMI sys P S ⪰ 0`, then `sys` is
incrementally dissipative with respect to supply `quadSupply S` and storage `quadStorage P`. -/
theorem ClosedLinearSystem.isIncrementallyDissipative_of_LMI {n m p : ℕ}
    (sys : ClosedLinearSystem n m p) {P : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ}
    (hP : P.PosSemidef) (hLMI : (dissipativityLMI sys P S).PosSemidef) :
    IsIncrementallyDissipative sys.IsTrajectory (quadSupply S) (quadStorage P) := by
  rw [isIncrementallyDissipative_iff]
  refine ⟨quadStorage_nonneg hP, fun x₁ u₁ y₁ x₂ u₂ y₂ h₁ h₂ k ↦ ?_⟩
  obtain ⟨hx_eq, hy_eq⟩ := closedLinearSystem_sub_step sys h₁ h₂ k
  have hnonneg := quadForm_nonneg_of_posSemidef hLMI (stackVec (x₁ k - x₂ k) (u₁ k - u₂ k))
  rw [quadForm_dissipativityLMI, ← hx_eq, ← hy_eq] at hnonneg
  linarith

/-- Strict LMI variant of Lemma `lem:LMI` (`\eqref{eq:dissipation-strict}`): if `P ⪰ 0` and
`dissipativityLMI sys P S ≻ 0`, then `sys` is strictly incrementally dissipative. -/
theorem ClosedLinearSystem.isStrictlyIncrementallyDissipative_of_LMI {n m p : ℕ}
    (sys : ClosedLinearSystem n m p) {P : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ}
    (hP : P.PosSemidef) (hLMI : (dissipativityLMI sys P S).PosDef) :
    IsStrictlyIncrementallyDissipative sys.IsTrajectory (quadSupply S) (quadStorage P) := by
  rw [isStrictlyIncrementallyDissipative_def]
  refine ⟨quadStorage_nonneg hP, fun x₁ u₁ y₁ x₂ u₂ y₂ h₁ h₂ k hne ↦ ?_⟩
  obtain ⟨hx_eq, hy_eq⟩ := closedLinearSystem_sub_step sys h₁ h₂ k
  have hstack_ne : stackVec (x₁ k - x₂ k) (u₁ k - u₂ k) ≠ 0 := by
    intro h0
    rw [stackVec_eq_zero_iff] at h0
    exact hne (sub_eq_zero.mp h0.1)
  have hpos := quadForm_pos_of_posDef hLMI hstack_ne
  rw [quadForm_dissipativityLMI, ← hx_eq, ← hy_eq] at hpos
  linarith

/-- Exponential LMI variant of Lemma `lem:LMI` (`\eqref{eq:dissipation-exp}`): if `P ⪰ 0` and
`expDissipativityLMI sys P S γ ⪰ 0`, then `sys` is `γ`-exponentially incrementally
dissipative. -/
theorem ClosedLinearSystem.isExpIncrementallyDissipative_of_LMI {n m p : ℕ}
    (sys : ClosedLinearSystem n m p) {P : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ} {γ : ℝ}
    (hP : P.PosSemidef) (hLMI : (expDissipativityLMI sys P S γ).PosSemidef) :
    IsExpIncrementallyDissipative sys.IsTrajectory (quadSupply S) (quadStorage P) γ := by
  rw [isExpIncrementallyDissipative_iff]
  refine ⟨quadStorage_nonneg hP, fun x₁ u₁ y₁ x₂ u₂ y₂ h₁ h₂ k ↦ ?_⟩
  obtain ⟨hx_eq, hy_eq⟩ := closedLinearSystem_sub_step sys h₁ h₂ k
  have hnonneg := quadForm_nonneg_of_posSemidef hLMI (stackVec (x₁ k - x₂ k) (u₁ k - u₂ k))
  rw [quadForm_expDissipativityLMI, ← hx_eq, ← hy_eq] at hnonneg
  linarith

end LinearSystemLMIs

/-! ### Contraction implications (`\eqref{eq: nonexp}`–`\eqref{eq:stric contraction}`) -/

section ContractionImplications

/-- Incremental dissipativity with a positive-definite storage `V` and nonpositive supply on
trajectories implies non-expansiveness (`\eqref{eq: nonexp}`). -/
theorem isNonexpansive_of_isIncrementallyDissipative_nonpos {X U Y : Type*}
    [Zero X] [Sub X] [Sub U] [Sub Y]
    {IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop} {s : Y → U → ℝ} {V : X → ℝ}
    (hdiss : IsIncrementallyDissipative IsTraj s V)
    (hVpos : ∀ Δx : X, Δx ≠ 0 → 0 < V Δx) (hVzero : V 0 = 0)
    (hs : ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
      ∀ k : ℕ, s (y₁ k - y₂ k) (u₁ k - u₂ k) ≤ 0) :
    IsNonexpansive (fun x ↦ ∃ u y, IsTraj x u y) V := by
  rw [isNonexpansive_def]
  rw [isIncrementallyDissipative_iff] at hdiss
  refine ⟨hVpos, hVzero, fun x₁ x₂ ⟨u₁, y₁, h₁⟩ ⟨u₂, y₂, h₂⟩ k ↦ ?_⟩
  exact (hdiss.2 x₁ u₁ y₁ x₂ u₂ y₂ h₁ h₂ k).trans (hs x₁ u₁ y₁ x₂ u₂ y₂ h₁ h₂ k)

/-- Strict incremental dissipativity with a positive-definite storage `V` and nonpositive supply
on trajectories implies strict contraction (`\eqref{eq: contr}`). -/
theorem isContracting_of_isStrictlyIncrementallyDissipative_nonpos {X U Y : Type*}
    [Zero X] [Sub X] [Sub U] [Sub Y]
    {IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop} {s : Y → U → ℝ} {V : X → ℝ}
    (hdiss : IsStrictlyIncrementallyDissipative IsTraj s V)
    (hVpos : ∀ Δx : X, Δx ≠ 0 → 0 < V Δx) (hVzero : V 0 = 0)
    (hs : ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
      ∀ k : ℕ, s (y₁ k - y₂ k) (u₁ k - u₂ k) ≤ 0) :
    IsContracting (fun x ↦ ∃ u y, IsTraj x u y) V := by
  rw [isContracting_def]
  rw [isStrictlyIncrementallyDissipative_def] at hdiss
  refine ⟨hVpos, hVzero, fun x₁ x₂ ⟨u₁, y₁, h₁⟩ ⟨u₂, y₂, h₂⟩ k hne ↦ ?_⟩
  exact (hdiss.2 x₁ u₁ y₁ x₂ u₂ y₂ h₁ h₂ k hne).trans_le (hs x₁ u₁ y₁ x₂ u₂ y₂ h₁ h₂ k)

/-- Exponential incremental dissipativity with `0 < γ < 1`, positive-definite storage `V`, and
nonpositive supply on trajectories implies exponential contraction
(`\eqref{eq:stric contraction}`). -/
theorem isExpContracting_of_isExpIncrementallyDissipative_nonpos {X U Y : Type*}
    [Zero X] [Sub X] [Sub U] [Sub Y]
    {IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop} {s : Y → U → ℝ} {V : X → ℝ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hdiss : IsExpIncrementallyDissipative IsTraj s V γ)
    (hVpos : ∀ Δx : X, Δx ≠ 0 → 0 < V Δx) (hVzero : V 0 = 0)
    (hs : ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
      ∀ k : ℕ, s (y₁ k - y₂ k) (u₁ k - u₂ k) ≤ 0) :
    IsExpContracting (fun x ↦ ∃ u y, IsTraj x u y) V γ := by
  rw [isExpContracting_iff]
  rw [isExpIncrementallyDissipative_iff] at hdiss
  refine ⟨hγ₀, hγ₁, hVpos, hVzero, fun x₁ x₂ ⟨u₁, y₁, h₁⟩ ⟨u₂, y₂, h₂⟩ k ↦ ?_⟩
  exact (hdiss.2 x₁ u₁ y₁ x₂ u₂ y₂ h₁ h₂ k).trans (hs x₁ u₁ y₁ x₂ u₂ y₂ h₁ h₂ k)

/-- Specialization of non-expansiveness to a `ClosedLinearSystem` with `P ≻ 0` and
`quadSupply S ≤ 0`. -/
theorem ClosedLinearSystem.isNonexpansive_of_isIncrementallyDissipative {n m p : ℕ}
    (sys : ClosedLinearSystem n m p) {P : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ}
    (hP : P.PosDef)
    (hdiss : IsIncrementallyDissipative sys.IsTrajectory (quadSupply S) (quadStorage P))
    (hS : ∀ Δy Δu, quadSupply S Δy Δu ≤ 0) :
    IsNonexpansive (fun x ↦ ∃ u y, sys.IsTrajectory x u y) (quadStorage P) :=
  isNonexpansive_of_isIncrementallyDissipative_nonpos hdiss
    (fun _ h ↦ quadStorage_pos hP h) (quadStorage_zero P) fun _ _ _ _ _ _ _ _ _ ↦ hS _ _

/-- Specialization of strict contraction to a `ClosedLinearSystem` with `P ≻ 0` and
`quadSupply S ≤ 0`. -/
theorem ClosedLinearSystem.isContracting_of_isStrictlyIncrementallyDissipative {n m p : ℕ}
    (sys : ClosedLinearSystem n m p) {P : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ}
    (hP : P.PosDef)
    (hdiss : IsStrictlyIncrementallyDissipative sys.IsTrajectory (quadSupply S) (quadStorage P))
    (hS : ∀ Δy Δu, quadSupply S Δy Δu ≤ 0) :
    IsContracting (fun x ↦ ∃ u y, sys.IsTrajectory x u y) (quadStorage P) :=
  isContracting_of_isStrictlyIncrementallyDissipative_nonpos hdiss
    (fun _ h ↦ quadStorage_pos hP h) (quadStorage_zero P) fun _ _ _ _ _ _ _ _ _ ↦ hS _ _

/-- Specialization of exponential contraction to a `ClosedLinearSystem` with `P ≻ 0` and
`quadSupply S ≤ 0`. -/
theorem ClosedLinearSystem.isExpContracting_of_isExpIncrementallyDissipative {n m p : ℕ}
    (sys : ClosedLinearSystem n m p) {P : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hP : P.PosDef)
    (hdiss : IsExpIncrementallyDissipative sys.IsTrajectory (quadSupply S) (quadStorage P) γ)
    (hS : ∀ Δy Δu, quadSupply S Δy Δu ≤ 0) :
    IsExpContracting (fun x ↦ ∃ u y, sys.IsTrajectory x u y) (quadStorage P) γ :=
  isExpContracting_of_isExpIncrementallyDissipative_nonpos hγ₀ hγ₁ hdiss
    (fun _ h ↦ quadStorage_pos hP h) (quadStorage_zero P) fun _ _ _ _ _ _ _ _ _ ↦ hS _ _

/-- LMI certificate for non-expansiveness of a `ClosedLinearSystem` with `P ≻ 0` and
`quadSupply S ≤ 0`. -/
theorem ClosedLinearSystem.isNonexpansive_of_LMI {n m p : ℕ}
    (sys : ClosedLinearSystem n m p) {P : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ}
    (hP : P.PosDef) (hLMI : (dissipativityLMI sys P S).PosSemidef)
    (hS : ∀ Δy Δu, quadSupply S Δy Δu ≤ 0) :
    IsNonexpansive (fun x ↦ ∃ u y, sys.IsTrajectory x u y) (quadStorage P) :=
  sys.isNonexpansive_of_isIncrementallyDissipative hP
    (sys.isIncrementallyDissipative_of_LMI hP.posSemidef hLMI) hS

/-- LMI certificate for strict contraction of a `ClosedLinearSystem` with `P ≻ 0` and
`quadSupply S ≤ 0`. -/
theorem ClosedLinearSystem.isContracting_of_LMI {n m p : ℕ}
    (sys : ClosedLinearSystem n m p) {P : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ}
    (hP : P.PosDef) (hLMI : (dissipativityLMI sys P S).PosDef)
    (hS : ∀ Δy Δu, quadSupply S Δy Δu ≤ 0) :
    IsContracting (fun x ↦ ∃ u y, sys.IsTrajectory x u y) (quadStorage P) :=
  sys.isContracting_of_isStrictlyIncrementallyDissipative hP
    (sys.isStrictlyIncrementallyDissipative_of_LMI hP.posSemidef hLMI) hS

/-- LMI certificate for exponential contraction of a `ClosedLinearSystem` with `P ≻ 0` and
`quadSupply S ≤ 0`. -/
theorem ClosedLinearSystem.isExpContracting_of_LMI {n m p : ℕ}
    (sys : ClosedLinearSystem n m p) {P : Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ} {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hP : P.PosDef)
    (hLMI : (expDissipativityLMI sys P S γ).PosSemidef)
    (hS : ∀ Δy Δu, quadSupply S Δy Δu ≤ 0) :
    IsExpContracting (fun x ↦ ∃ u y, sys.IsTrajectory x u y) (quadStorage P) γ :=
  sys.isExpContracting_of_isExpIncrementallyDissipative hγ₀ hγ₁ hP
    (sys.isExpIncrementallyDissipative_of_LMI hP.posSemidef hLMI) hS

end ContractionImplications

/-! ### Convergence of contracting and exponentially contracting systems -/

section Convergence

/-- Exponential decay of the quadratic storage `quadStorage P (x₁ k - x₂ k)` along two state
trajectories of an exponentially contracting system. -/
theorem quadStorage_le_pow_mul_of_isExpContracting {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {IsStateTraj : (ℕ → EuclideanSpace ℝ (Fin n)) → Prop} {γ : ℝ}
    (hP : P.PosDef) (hcontr : IsExpContracting IsStateTraj (quadStorage P) γ)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hx₁ : IsStateTraj x₁) (hx₂ : IsStateTraj x₂)
    (k : ℕ) :
    quadStorage P (x₁ k - x₂ k) ≤ γ ^ k * quadStorage P (x₁ 0 - x₂ 0) := by
  rw [isExpContracting_iff] at hcontr
  obtain ⟨hγ₀, -, -, -, hstep⟩ := hcontr
  have h0 : 0 ≤ quadStorage P (x₁ 0 - x₂ 0) := quadStorage_nonneg hP.posSemidef _
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : quadStorage P (x₁ (k + 1) - x₂ (k + 1)) ≤ γ * quadStorage P (x₁ k - x₂ k) := by
      linarith [hstep x₁ x₂ hx₁ hx₂ k]
    calc quadStorage P (x₁ (k + 1) - x₂ (k + 1))
        ≤ γ * quadStorage P (x₁ k - x₂ k) := hk
      _ ≤ γ * (γ ^ k * quadStorage P (x₁ 0 - x₂ 0)) := mul_le_mul_of_nonneg_left ih hγ₀.le
      _ = γ ^ (k + 1) * quadStorage P (x₁ 0 - x₂ 0) := by ring

private lemma tendsto_zero_of_norm_sq_tendsto_zero {n : ℕ}
    {u : ℕ → EuclideanSpace ℝ (Fin n)}
    (hu : Filter.Tendsto (fun k ↦ ‖u k‖ ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hnorm : Filter.Tendsto (fun k ↦ ‖u k‖) Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun k ↦ Real.sqrt (‖u k‖ ^ 2)) Filter.atTop
        (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp hu
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private lemma tendsto_sub_zero_of_quadStorage_tendsto_zero {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {u : ℕ → EuclideanSpace ℝ (Fin n)}
    (hu : Filter.Tendsto (fun k ↦ quadStorage P (u k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hmin : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hbound : ∀ k, 0 ≤ ‖u k‖ ^ 2 ∧
      ‖u k‖ ^ 2 ≤ quadStorage P (u k) / hP.isHermitian.minEigenvalue := fun k ↦
    ⟨sq_nonneg _, (le_div_iff₀ hmin).mpr (by
      simpa only [mul_comm] using (quadStorage_norm_sq_bounds hP.isHermitian (u k)).1)⟩
  have hdiv : Filter.Tendsto (fun k ↦ quadStorage P (u k) / hP.isHermitian.minEigenvalue)
      Filter.atTop (nhds 0) := by
    simpa only [zero_div] using hu.div_const hP.isHermitian.minEigenvalue
  exact tendsto_zero_of_norm_sq_tendsto_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun k ↦ (hbound k).1) (fun k ↦ (hbound k).2))

/-- Any two state trajectories of an exponentially contracting system with `P ≻ 0` satisfy
`x₁ k - x₂ k → 0` as `k → ∞`. -/
theorem tendsto_sub_zero_of_isExpContracting {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {IsStateTraj : (ℕ → EuclideanSpace ℝ (Fin n)) → Prop} {γ : ℝ}
    (hP : P.PosDef) (hcontr : IsExpContracting IsStateTraj (quadStorage P) γ)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hx₁ : IsStateTraj x₁) (hx₂ : IsStateTraj x₂) :
    Filter.Tendsto (fun k ↦ x₁ k - x₂ k) Filter.atTop (nhds 0) := by
  cases n with
  | zero =>
    have hzero : (fun k ↦ x₁ k - x₂ k) = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    rw [hzero]
    exact tendsto_const_nhds
  | succ m =>
    have hcontr' := hcontr
    rw [isExpContracting_iff] at hcontr'
    obtain ⟨hγ₀, hγ₁, -, -, -⟩ := hcontr'
    have hpow : Filter.Tendsto (fun k ↦ γ ^ k * quadStorage P (x₁ 0 - x₂ 0))
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀.le hγ₁).mul_const _
    have hquad : Filter.Tendsto (fun k ↦ quadStorage P (x₁ k - x₂ k)) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun k ↦ quadStorage_nonneg hP.posSemidef _)
        (fun k ↦ quadStorage_le_pow_mul_of_isExpContracting hP hcontr hx₁ hx₂ k)
    exact tendsto_sub_zero_of_quadStorage_tendsto_zero hP hquad

private lemma quadStorage_iterate_sub_le {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ x y, quadStorage P (F x - F y) ≤ γ * quadStorage P (x - y))
    (x y : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    quadStorage P (F^[k] x - F^[k] y) ≤ γ ^ k * quadStorage P (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc quadStorage P (F^[k + 1] x - F^[k + 1] y)
        = quadStorage P (F (F^[k] x) - F (F^[k] y)) := by
          simp only [Function.iterate_succ_apply']
      _ ≤ γ * quadStorage P (F^[k] x - F^[k] y) := hF (F^[k] x) (F^[k] y)
      _ ≤ γ * (γ ^ k * quadStorage P (x - y)) := mul_le_mul_of_nonneg_left ih hγ₀
      _ = γ ^ (k + 1) * quadStorage P (x - y) := by ring

private lemma continuous_of_quadStorage_contracting {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    (hP : P.PosDef) (hγ₀ : 0 ≤ γ)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ x y, quadStorage P (F x - F y) ≤ γ * quadStorage P (x - y)) :
    Continuous F := by
  have hmin : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hmax : 0 ≤ hP.isHermitian.maxEigenvalue :=
    hmin.le.trans hP.isHermitian.minEigenvalue_le_maxEigenvalue
  set L : ℝ := Real.sqrt (γ * hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  refine continuous_iff_continuousAt.mpr fun x₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun {x} hx ↦ ?_⟩
  have hsq : ‖F x - F x₀‖ ^ 2 ≤ L ^ 2 * ‖x - x₀‖ ^ 2 := by
    have h1 := (quadStorage_norm_sq_bounds hP.isHermitian (F x - F x₀)).1
    have h2 := hF x x₀
    have h3 := (quadStorage_norm_sq_bounds hP.isHermitian (x - x₀)).2
    have h4 : hP.isHermitian.minEigenvalue * ‖F x - F x₀‖ ^ 2 ≤
        γ * (hP.isHermitian.maxEigenvalue * ‖x - x₀‖ ^ 2) :=
      h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hγ₀))
    have hLsq : L ^ 2 = γ * hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue :=
      Real.sq_sqrt (div_nonneg (mul_nonneg hγ₀ hmax) hmin.le)
    rw [hLsq, div_mul_eq_mul_div, le_div_iff₀ hmin]
    nlinarith
  have hle : dist (F x) (F x₀) ≤ L * dist x x₀ := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsq' : ‖F x - F x₀‖ ^ 2 ≤ (L * ‖x - x₀‖) ^ 2 := by nlinarith
    exact le_of_sq_le_sq hsq' (mul_nonneg hL (norm_nonneg _))
  calc dist (F x) (F x₀)
      ≤ L * dist x x₀ := hle
    _ ≤ L * (ε / (L + 1)) := by gcongr
    _ < (L + 1) * (ε / (L + 1)) := by
      have hpos : 0 < ε / (L + 1) := div_pos hε (by linarith)
      nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Banach-style fixed-point theorem in the `quadStorage P` contraction metric (`P ≻ 0`,
`0 ≤ γ < 1`): `F` has a unique fixed point `xStar`, every orbit `F^[k] x₀` converges to
`xStar`, and `quadStorage P (F^[k] x₀ - xStar) ≤ γ ^ k * quadStorage P (x₀ - xStar)`. -/
theorem existsUnique_fixedPoint_of_quadStorage_contracting {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ}
    (hP : P.PosDef) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ∀ x y, quadStorage P (F x - F y) ≤ γ * quadStorage P (x - y)) :
    (∃! xStar, F xStar = xStar) ∧
    ∀ xStar, F xStar = xStar → ∀ x₀,
      Filter.Tendsto (fun k ↦ F^[k] x₀) Filter.atTop (nhds xStar) ∧
      ∀ k : ℕ, quadStorage P (F^[k] x₀ - xStar) ≤ γ ^ k * quadStorage P (x₀ - xStar) := by
  cases n with
  | zero =>
    refine ⟨⟨0, Subsingleton.elim _ _, fun y _ ↦ Subsingleton.elim y 0⟩,
      fun xStar _ x₀ ↦ ⟨?_, fun k ↦ ?_⟩⟩
    · have hconst : (fun k ↦ F^[k] x₀) = fun _ ↦ xStar := funext fun _ ↦ Subsingleton.elim _ _
      rw [hconst]
      exact tendsto_const_nhds
    · rw [Subsingleton.elim (F^[k] x₀ - xStar) 0, Subsingleton.elim (x₀ - xStar) 0,
        quadStorage_zero, mul_zero]
  | succ m =>
    have hmin : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
    have huniq : ∀ x y, F x = x → F y = y → x = y := by
      intro x y hx hy
      have hle : quadStorage P (x - y) ≤ γ * quadStorage P (x - y) := by
        simpa only [hx, hy] using hF x y
      have hnonneg : 0 ≤ quadStorage P (x - y) := quadStorage_nonneg hP.posSemidef _
      have hzero : quadStorage P (x - y) = 0 := by nlinarith
      rw [quadStorage_def, quadForm_eq_zero_iff_of_posDef hP] at hzero
      exact sub_eq_zero.mp hzero
    have hex : ∃ xStar, F xStar = xStar := by
      set r : ℝ := Real.sqrt γ
      set C : ℝ := Real.sqrt (quadStorage P (F 0 - 0) / hP.isHermitian.minEigenvalue)
      have hr_lt : r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using hγ₁)
      have hC_nonneg : 0 ≤ C := Real.sqrt_nonneg _
      have hstep : ∀ k : ℕ, dist (F^[k] 0) (F^[k + 1] 0) ≤ C * r ^ k := by
        intro k
        have hq : quadStorage P (F^[k + 1] 0 - F^[k] 0) ≤ γ ^ k * quadStorage P (F 0 - 0) := by
          simpa only [Function.iterate_succ_apply, Function.iterate_one] using
            quadStorage_iterate_sub_le hγ₀ hF (F 0) 0 k
        have hmin_bound := (quadStorage_norm_sq_bounds hP.isHermitian (F^[k + 1] 0 - F^[k] 0)).1
        have hsq : ‖F^[k + 1] 0 - F^[k] 0‖ ^ 2 ≤
            (quadStorage P (F 0 - 0) / hP.isHermitian.minEigenvalue) * γ ^ k := by
          rw [mul_comm _ (γ ^ k), ← mul_div_assoc]
          exact (le_div_iff₀ hmin).mpr (by linarith)
        have hCsq : C ^ 2 = quadStorage P (F 0 - 0) / hP.isHermitian.minEigenvalue :=
          Real.sq_sqrt (div_nonneg (quadStorage_nonneg hP.posSemidef _) hmin.le)
        have hrsq : (r ^ k) ^ 2 = γ ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hγ₀]
        have hsq' : ‖F^[k + 1] 0 - F^[k] 0‖ ^ 2 ≤ (C * r ^ k) ^ 2 := by
          rw [mul_pow, hCsq, hrsq]
          exact hsq
        rw [dist_comm, dist_eq_norm]
        exact le_of_sq_le_sq hsq' (mul_nonneg hC_nonneg (pow_nonneg (Real.sqrt_nonneg γ) k))
      have hcauchy : CauchySeq (fun k ↦ F^[k] (0 : EuclideanSpace ℝ (Fin (m + 1)))) :=
        cauchySeq_of_le_geometric r C hr_lt hstep
      obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hFcont : Continuous F := continuous_of_quadStorage_contracting hP hγ₀ hF
      have h1 : Filter.Tendsto (fun k ↦ F^[k + 1] (0 : EuclideanSpace ℝ (Fin (m + 1))))
          Filter.atTop (nhds (F xStar)) := by
        simpa only [Function.iterate_succ_apply', Function.comp_def] using
          (hFcont.continuousAt.tendsto).comp hxStar
      have h2 : Filter.Tendsto (fun k ↦ F^[k + 1] (0 : EuclideanSpace ℝ (Fin (m + 1))))
          Filter.atTop (nhds xStar) :=
        (Filter.tendsto_add_atTop_iff_nat 1).mpr hxStar
      exact ⟨xStar, tendsto_nhds_unique h1 h2⟩
    obtain ⟨xStar₀, hxStar₀⟩ := hex
    refine ⟨⟨xStar₀, hxStar₀, fun y hy ↦ huniq y xStar₀ hy hxStar₀⟩,
      fun xStar hxStar x₀ ↦ ?_⟩
    have hdecay : ∀ k : ℕ,
        quadStorage P (F^[k] x₀ - xStar) ≤ γ ^ k * quadStorage P (x₀ - xStar) := by
      intro k
      have hfix : F^[k] xStar = xStar := Function.iterate_fixed hxStar k
      simpa only [hfix] using quadStorage_iterate_sub_le hγ₀ hF x₀ xStar k
    have hpow : Filter.Tendsto (fun k ↦ γ ^ k * quadStorage P (x₀ - xStar))
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const _
    have hquad : Filter.Tendsto (fun k ↦ quadStorage P (F^[k] x₀ - xStar))
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
        (fun k ↦ quadStorage_nonneg hP.posSemidef _) hdecay
    have hsub := tendsto_sub_zero_of_quadStorage_tendsto_zero hP hquad
    have htend : Filter.Tendsto (fun k ↦ F^[k] x₀) Filter.atTop (nhds xStar) := by
      simpa only [sub_add_cancel, zero_add] using hsub.add_const xStar
    exact ⟨htend, hdecay⟩

/-- Global asymptotic convergence to a fixed point `xStar` for a continuous map `F` that is
strictly contracting in `quadStorage P` (`P ≻ 0`), via compactness of closed balls in
`EuclideanSpace ℝ (Fin n)`. -/
theorem tendsto_fixedPoint_of_isContracting_continuous {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hP : P.PosDef) (hFcont : Continuous F)
    (hFcontr : ∀ x y, x ≠ y → quadStorage P (F x - F y) < quadStorage P (x - y))
    (hxStar : F xStar = xStar) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun k ↦ F^[k] x₀) Filter.atTop (nhds xStar) := by
  cases n with
  | zero =>
    have hconst : (fun k ↦ F^[k] x₀) = fun _ ↦ xStar := funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]
    exact tendsto_const_nhds
  | succ m =>
    let v : ℕ → ℝ := fun k ↦ quadStorage P (F^[k] x₀ - xStar)
    have hstep : ∀ k : ℕ, v (k + 1) ≤ v k := by
      intro k
      by_cases h : F^[k] x₀ = xStar
      · simp only [v, Function.iterate_succ_apply', h, hxStar, le_refl]
      · have hlt := hFcontr (F^[k] x₀) xStar h
        simpa only [v, Function.iterate_succ_apply', hxStar] using hlt.le
    have hv_anti : Antitone v := antitone_nat_of_succ_le hstep
    have hv_nonneg : ∀ k : ℕ, 0 ≤ v k := fun k ↦ quadStorage_nonneg hP.posSemidef _
    have hbdd : BddBelow (Set.range v) := ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ hv_nonneg k⟩
    set L : ℝ := ⨅ k : ℕ, v k
    have hv_tendsto : Filter.Tendsto v Filter.atTop (nhds L) :=
      tendsto_atTop_ciInf hv_anti hbdd
    have hmin : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
    set R : ℝ := Real.sqrt (v 0 / hP.isHermitian.minEigenvalue)
    have hball : ∀ k : ℕ, F^[k] x₀ ∈ Metric.closedBall xStar R := by
      intro k
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : hP.isHermitian.minEigenvalue * ‖F^[k] x₀ - xStar‖ ^ 2 ≤ v k :=
        (quadStorage_norm_sq_bounds hP.isHermitian (F^[k] x₀ - xStar)).1
      have h2 : v k ≤ v 0 := hv_anti (Nat.zero_le k)
      have hsq : ‖F^[k] x₀ - xStar‖ ^ 2 ≤ v 0 / hP.isHermitian.minEigenvalue :=
        (le_div_iff₀ hmin).mpr (by linarith)
      exact Real.le_sqrt_of_sq_le hsq
    obtain ⟨z, -, φ, hφ_mono, hφ_tendsto⟩ :=
      (isCompact_closedBall xStar R).tendsto_subseq hball
    have hcont_V : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
        quadStorage P (x - xStar)) :=
      (continuous_quadStorage P).comp (continuous_id.sub continuous_const)
    have hLz : quadStorage P (z - xStar) = L := by
      have h1 : Filter.Tendsto (fun j ↦ v (φ j)) Filter.atTop (nhds (quadStorage P (z - xStar))) :=
        (hcont_V.continuousAt.tendsto).comp hφ_tendsto
      have h2 : Filter.Tendsto (fun j ↦ v (φ j)) Filter.atTop (nhds L) :=
        hv_tendsto.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hLFz : quadStorage P (F z - xStar) = L := by
      have hφ1 : Filter.Tendsto (fun j ↦ F^[φ j + 1] x₀) Filter.atTop (nhds (F z)) := by
        simpa only [Function.iterate_succ_apply', Function.comp_def] using
          (hFcont.continuousAt.tendsto).comp hφ_tendsto
      have h1 : Filter.Tendsto (fun j ↦ v (φ j + 1)) Filter.atTop
          (nhds (quadStorage P (F z - xStar))) :=
        (hcont_V.continuousAt.tendsto).comp hφ1
      have h2 : Filter.Tendsto (fun j ↦ v (φ j + 1)) Filter.atTop (nhds L) :=
        hv_tendsto.comp
          (Filter.tendsto_atTop_mono (fun j ↦ Nat.le_add_right (φ j) 1) hφ_mono.tendsto_atTop)
      exact tendsto_nhds_unique h1 h2
    have hz_eq : z = xStar := by
      by_contra hne
      have hlt := hFcontr z xStar hne
      rw [hxStar, hLFz, hLz] at hlt
      exact lt_irrefl L hlt
    have hL0 : L = 0 := by
      rw [← hLz, hz_eq, sub_self, quadStorage_zero]
    rw [hL0] at hv_tendsto
    have hsub := tendsto_sub_zero_of_quadStorage_tendsto_zero hP hv_tendsto
    simpa only [sub_add_cancel, zero_add] using hsub.add_const xStar

end Convergence

/-! ### Section 5 Steps 1–4: Open optimization algorithm LMI certificates -/

section OpenAlgorithmLMIs

private lemma openLinearSystem_sub_step {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    {x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin n)} {d₁ d₂ : ℕ → EuclideanSpace ℝ (Fin m_d)}
    {z₁ z₂ : ℕ → EuclideanSpace ℝ (Fin p_z)}
    (hx₁ : sys.IsExtAlgTrajectory φ x₁ d₁ z₁) (hx₂ : sys.IsExtAlgTrajectory φ x₂ d₂ z₂)
    (k : ℕ) :
    ∃ (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin m_u)) (y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin p_y)),
      u₁ k = φ (y₁ k) ∧ u₂ k = φ (y₂ k) ∧
      x₁ (k + 1) - x₂ (k + 1) = WithLp.toLp 2
        (sys.A *ᵥ (x₁ k - x₂ k).ofLp + sys.B₁ *ᵥ (u₁ k - u₂ k).ofLp +
          sys.B₂ *ᵥ (d₁ k - d₂ k).ofLp) ∧
      y₁ k - y₂ k = WithLp.toLp 2
        (sys.C₁ *ᵥ (x₁ k - x₂ k).ofLp + sys.D₁₁ *ᵥ (u₁ k - u₂ k).ofLp +
          sys.D₁₂ *ᵥ (d₁ k - d₂ k).ofLp) ∧
      z₁ k - z₂ k = WithLp.toLp 2
        (sys.C₂ *ᵥ (x₁ k - x₂ k).ofLp + sys.D₂₁ *ᵥ (u₁ k - u₂ k).ofLp +
          sys.D₂₂ *ᵥ (d₁ k - d₂ k).ofLp) := by
  rw [OpenLinearSystem.isExtAlgTrajectory_def] at hx₁ hx₂
  obtain ⟨u₁, y₁, h₁⟩ := hx₁
  obtain ⟨u₂, y₂, h₂⟩ := hx₂
  rw [OpenLinearSystem.isOpenAlgTrajectory_iff] at h₁ h₂
  obtain ⟨htraj₁, hu₁⟩ := h₁
  obtain ⟨htraj₂, hu₂⟩ := h₂
  obtain ⟨hx, hy, hz⟩ := (sys.isTrajectory_iff _ _ _ _ _).mp (htraj₁.sub htraj₂) k
  refine ⟨u₁, u₂, y₁, y₂, hu₁ k, hu₂ k, ?_, ?_, ?_⟩
  · exact WithLp.ofLp_injective 2 (by simpa only [Pi.sub_apply, WithLp.ofLp_toLp] using hx)
  · exact WithLp.ofLp_injective 2 (by simpa only [Pi.sub_apply, WithLp.ofLp_toLp] using hy)
  · exact WithLp.ofLp_injective 2 (by simpa only [Pi.sub_apply, WithLp.ofLp_toLp] using hz)

/-- Section 5 Steps 1–4 (exponential form): if `P ⪰ 0`, `0 ≤ λ`, the oracle satisfies
`quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0` (`\eqref{eq:Sphi}`), and
`openAlgorithmLMI sys P S_φ S_ext γ λ ⪰ 0`, then the open optimization algorithm `(sys, φ)` is
`γ`-exponentially incrementally dissipative with respect to `quadSupply S_ext` and
`quadStorage P`. -/
theorem OpenLinearSystem.isExpIncrementallyDissipative_of_LMI {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {S_ext : Matrix (Fin p_z ⊕ Fin m_d) (Fin p_z ⊕ Fin m_d) ℝ}
    {γ lam : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosSemidef) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (openAlgorithmLMI sys P S_φ S_ext γ lam).PosSemidef) :
    IsExpIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (quadSupply S_ext) (quadStorage P) γ := by
  rw [isExpIncrementallyDissipative_iff]
  refine ⟨quadStorage_nonneg hP, fun x₁ d₁ z₁ x₂ d₂ z₂ hx₁ hx₂ k ↦ ?_⟩
  obtain ⟨u₁, u₂, y₁, y₂, hu₁, hu₂, hx_eq, hy_eq, hz_eq⟩ :=
    openLinearSystem_sub_step sys hx₁ hx₂ k
  have hnonneg := quadForm_nonneg_of_posSemidef hLMI
    (stackVec (x₁ k - x₂ k) (stackVec (u₁ k - u₂ k) (d₁ k - d₂ k)))
  rw [quadForm_openAlgorithmLMI, ← hx_eq, ← hy_eq, ← hz_eq] at hnonneg
  have horacle : quadSupply S_φ (y₁ k - y₂ k) (u₁ k - u₂ k) ≤ 0 := by
    simpa only [hu₁, hu₂] using hφ (y₁ k) (y₂ k)
  have hlam_oracle : lam * quadSupply S_φ (y₁ k - y₂ k) (u₁ k - u₂ k) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam horacle
  linarith

/-- Section 5 Steps 1–4 (`\eqref{eq:diss open opt}`): with `γ = 1`, if `P ⪰ 0`, `0 ≤ λ`, the
oracle satisfies `\eqref{eq:Sphi}`, and `openAlgorithmLMI sys P S_φ S_ext 1 λ ⪰ 0`, then the
open algorithm `(sys, φ)` is incrementally dissipative with respect to `quadSupply S_ext` and
`quadStorage P`. -/
theorem OpenLinearSystem.isIncrementallyDissipative_of_LMI {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {S_ext : Matrix (Fin p_z ⊕ Fin m_d) (Fin p_z ⊕ Fin m_d) ℝ}
    {lam : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosSemidef) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (openAlgorithmLMI sys P S_φ S_ext 1 lam).PosSemidef) :
    IsIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (quadSupply S_ext) (quadStorage P) := by
  have hexp := sys.isExpIncrementallyDissipative_of_LMI hP hlam hφ hLMI
  rw [isExpIncrementallyDissipative_iff] at hexp
  rw [isIncrementallyDissipative_iff]
  refine ⟨hexp.1, fun x₁ d₁ z₁ x₂ d₂ z₂ hx₁ hx₂ k ↦ ?_⟩
  simpa only [one_mul] using hexp.2 x₁ d₁ z₁ x₂ d₂ z₂ hx₁ hx₂ k

/-- Section 5 Steps 1–4 (strict form): if `P ⪰ 0`, `0 ≤ λ`, the oracle satisfies
`\eqref{eq:Sphi}`, and `openAlgorithmLMI sys P S_φ S_ext 1 λ ≻ 0`, then the open algorithm
`(sys, φ)` is strictly incrementally dissipative with respect to `quadSupply S_ext` and
`quadStorage P`. -/
theorem OpenLinearSystem.isStrictlyIncrementallyDissipative_of_LMI {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    {P : Matrix (Fin n) (Fin n) ℝ}
    {S_φ : Matrix (Fin p_y ⊕ Fin m_u) (Fin p_y ⊕ Fin m_u) ℝ}
    {S_ext : Matrix (Fin p_z ⊕ Fin m_d) (Fin p_z ⊕ Fin m_d) ℝ}
    {lam : ℝ} {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    (hP : P.PosSemidef) (hlam : 0 ≤ lam)
    (hφ : ∀ y₁ y₂, quadSupply S_φ (y₁ - y₂) (φ y₁ - φ y₂) ≤ 0)
    (hLMI : (openAlgorithmLMI sys P S_φ S_ext 1 lam).PosDef) :
    IsStrictlyIncrementallyDissipative (fun x d z ↦ sys.IsExtAlgTrajectory φ x d z)
      (quadSupply S_ext) (quadStorage P) := by
  rw [isStrictlyIncrementallyDissipative_def]
  refine ⟨quadStorage_nonneg hP, fun x₁ d₁ z₁ x₂ d₂ z₂ hx₁ hx₂ k hne ↦ ?_⟩
  obtain ⟨u₁, u₂, y₁, y₂, hu₁, hu₂, hx_eq, hy_eq, hz_eq⟩ :=
    openLinearSystem_sub_step sys hx₁ hx₂ k
  have hstack_ne : stackVec (x₁ k - x₂ k) (stackVec (u₁ k - u₂ k) (d₁ k - d₂ k)) ≠ 0 := by
    intro h0
    rw [stackVec_eq_zero_iff] at h0
    exact hne (sub_eq_zero.mp h0.1)
  have hpos := quadForm_pos_of_posDef hLMI hstack_ne
  rw [quadForm_openAlgorithmLMI, ← hx_eq, ← hy_eq, ← hz_eq, one_mul] at hpos
  have horacle : quadSupply S_φ (y₁ k - y₂ k) (u₁ k - u₂ k) ≤ 0 := by
    simpa only [hu₁, hu₂] using hφ (y₁ k) (y₂ k)
  have hlam_oracle : lam * quadSupply S_φ (y₁ k - y₂ k) (u₁ k - u₂ k) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam horacle
  linarith

end OpenAlgorithmLMIs

/-! ### Section 5.2 Eigenvalue overshoot bound -/

section Overshoot

/-- Section 5.2 overshoot bound: for an exponentially contracting trajectory family in
`quadStorage P` (`P ≻ 0`, `NeZero n`) with rate `γ`,
`‖x₁ k - x₂ k‖² ≤ γ ^ k * (λ_max(P) / λ_min(P)) * ‖x₁ 0 - x₂ 0‖²`. -/
theorem norm_sub_sq_le_pow_mul_cond_of_isExpContracting {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ}
    {IsStateTraj : (ℕ → EuclideanSpace ℝ (Fin n)) → Prop} {γ : ℝ}
    (hP : P.PosDef) (hcontr : IsExpContracting IsStateTraj (quadStorage P) γ)
    {x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hx₁ : IsStateTraj x₁) (hx₂ : IsStateTraj x₂) :
    ∀ k : ℕ, ‖x₁ k - x₂ k‖ ^ 2 ≤
      γ ^ k * (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        ‖x₁ 0 - x₂ 0‖ ^ 2 := by
  intro k
  have hmin : 0 < hP.isHermitian.minEigenvalue := hP.minEigenvalue_pos
  have hγ₀ : 0 ≤ γ := by
    rw [isExpContracting_iff] at hcontr
    exact hcontr.1.le
  have h1 : hP.isHermitian.minEigenvalue * ‖x₁ k - x₂ k‖ ^ 2 ≤ quadStorage P (x₁ k - x₂ k) :=
    (quadStorage_norm_sq_bounds hP.isHermitian (x₁ k - x₂ k)).1
  have h2 : quadStorage P (x₁ k - x₂ k) ≤ γ ^ k * quadStorage P (x₁ 0 - x₂ 0) :=
    quadStorage_le_pow_mul_of_isExpContracting hP hcontr hx₁ hx₂ k
  have h3 : quadStorage P (x₁ 0 - x₂ 0) ≤ hP.isHermitian.maxEigenvalue * ‖x₁ 0 - x₂ 0‖ ^ 2 :=
    (quadStorage_norm_sq_bounds hP.isHermitian (x₁ 0 - x₂ 0)).2
  have h4 : hP.isHermitian.minEigenvalue * ‖x₁ k - x₂ k‖ ^ 2 ≤
      γ ^ k * (hP.isHermitian.maxEigenvalue * ‖x₁ 0 - x₂ 0‖ ^ 2) :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (pow_nonneg hγ₀ k)))
  have h5 : ‖x₁ k - x₂ k‖ ^ 2 ≤
      (γ ^ k * (hP.isHermitian.maxEigenvalue * ‖x₁ 0 - x₂ 0‖ ^ 2)) /
        hP.isHermitian.minEigenvalue :=
    (le_div_iff₀ hmin).mpr (by linarith)
  calc ‖x₁ k - x₂ k‖ ^ 2
      ≤ (γ ^ k * (hP.isHermitian.maxEigenvalue * ‖x₁ 0 - x₂ 0‖ ^ 2)) /
          hP.isHermitian.minEigenvalue := h5
    _ = γ ^ k * (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
          ‖x₁ 0 - x₂ 0‖ ^ 2 := by ring

/-- Section 5.2 overshoot bound towards a stationary point `xStar`:
`‖x k - xStar‖² ≤ γ ^ k * (λ_max(P) / λ_min(P)) * ‖x 0 - xStar‖²`. -/
theorem norm_sub_stationary_sq_le_pow_mul_cond {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ}
    {IsStateTraj : (ℕ → EuclideanSpace ℝ (Fin n)) → Prop} {γ : ℝ}
    (hP : P.PosDef) (hcontr : IsExpContracting IsStateTraj (quadStorage P) γ)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx : IsStateTraj x) (hxStar : IsStateTraj (fun _ ↦ xStar)) :
    ∀ k : ℕ, ‖x k - xStar‖ ^ 2 ≤
      γ ^ k * (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue) *
        ‖x 0 - xStar‖ ^ 2 :=
  norm_sub_sq_le_pow_mul_cond_of_isExpContracting hP hcontr hx hxStar

end Overshoot

end Papers.arxiv_2411_18219
