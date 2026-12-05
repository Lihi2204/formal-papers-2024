module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Dibakar Ghosh, Kevin
   O'Keeffe, "On forced swarmalators that move in higher-dimensional spaces", arXiv:2411.17336
   (v1), https://arxiv.org/abs/2411.17336v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2411_17336.Models
public import Papers.arxiv_2411_17336.BlockSpectra

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General ODE Jacobian and Linear Stability of the Pinned State (`arXiv:2411.17336`)

This module formalizes the general Fréchet and partial derivatives of the normalized
$p$-dimensional periodic-BC swarmalator vector field and the linear stability analysis of the
pinned state in Sections IV.A.1, IV.B.1, and Table 2 (`table2`) of Anwar, Ghosh, and O'Keeffe
(`arXiv:2411.17336v1`, `main-v2.tex`) for arbitrary `p : ℕ` plus `p = 1, 2, 3` specializations
(the split-pinned and unequal-cluster analysis continues in `SplitPinnedAnalysis.lean`):

1. **General Fréchet and partial derivatives of the normalized periodic-BC vector field**:
   `normPeriodicVectorField` on `((Fin p × Fin N) ⊕ Fin N) → ℝ` is Fréchet differentiable at
   every `(x, θ)` with Jacobian matrix `normPeriodicJacobian p N K F x θ`, yielding exact
   `HasDerivAt` partial derivatives along coordinate perturbations `Function.update`.
2. **Pinned state (`p : ℕ`, `N > 0`)**:
   `pinnedStateConfig N p C` (`x i d = C d`, `θ i = 0`) is unconditionally an equilibrium
   (`isPeriodicEquilibrium_pinned`) with Jacobian `pinnedJacobian p N K F` ($p$ blocks of
   `pinnedSpatialBlock N` and phase block `pinnedPhaseBlock p N K F`), exact characteristic
   polynomial and root multiset, and stability/zero-eigenvalue bifurcation `-(p : ℝ) * K < F`
   (`pinned_stability_iff`, `pinned_zero_bifurcation`, `2d_pinned_critical`,
   `3d_pinned_critical`, `table2`).

## Main declarations

- `Papers.arxiv_2411_17336.normPeriodicVectorField`, `normPeriodicJacobian`,
  `hasFDerivAt_normPeriodicVectorField`, `hasDerivAt_normPeriodicSpatialRHS_spatial`,
  `hasDerivAt_normPeriodicSpatialRHS_phase`, `hasDerivAt_normPeriodicPhaseRHS_spatial`,
  `hasDerivAt_normPeriodicPhaseRHS_phase`.
- `Papers.arxiv_2411_17336.pinnedStateConfig`, `isPeriodicEquilibrium_pinned`,
  `pinnedJacobian`, `charpoly_pinnedJacobian`, `roots_charpoly_pinnedJacobian`,
  `pinned_stability_iff`, `pinned_zero_bifurcation`.

## Source correspondence

- `main-v2.tex` Section IV.A.1 (Eqs. (7)–(12), lines 341–390), Section IV.B.1
  (Eqs. (25)–(27), lines 495–515), and Table 2 (`table2`, lines 558–577).

## Formalization Notes

None for the general Jacobian computation and pinned-state analysis in this module.
-/

public section

namespace Papers.arxiv_2411_17336

open Matrix Polynomial

/-! ### 1. State-space packing, block-diagonal matrices, and general ODE Jacobian -/

/-- Unpack spatial coordinates `Fin N → Fin p → ℝ` from a state vector on
`(Fin p × Fin N) ⊕ Fin N`. -/
def stateSpatial {p N : ℕ} (z : ((Fin p × Fin N) ⊕ Fin N) → ℝ) : Fin N → Fin p → ℝ :=
  fun i d ↦ z (Sum.inl (d, i))

/-- Unpack phase coordinates `Fin N → ℝ` from a state vector on `(Fin p × Fin N) ⊕ Fin N`. -/
def statePhase {p N : ℕ} (z : ((Fin p × Fin N) ⊕ Fin N) → ℝ) : Fin N → ℝ :=
  fun i ↦ z (Sum.inr i)

/-- Pack `(x, θ)` into a state vector on `(Fin p × Fin N) ⊕ Fin N`. -/
def packState {p N : ℕ} (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) :
    ((Fin p × Fin N) ⊕ Fin N) → ℝ :=
  Sum.elim (fun a ↦ x a.2 a.1) θ

theorem stateSpatial_def {p N : ℕ} (z : ((Fin p × Fin N) ⊕ Fin N) → ℝ) :
    stateSpatial z = fun i d ↦ z (Sum.inl (d, i)) := by
  unfold stateSpatial; rfl

theorem statePhase_def {p N : ℕ} (z : ((Fin p × Fin N) ⊕ Fin N) → ℝ) :
    statePhase z = fun i ↦ z (Sum.inr i) := by
  unfold statePhase; rfl

theorem packState_def {p N : ℕ} (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) :
    packState x θ = Sum.elim (fun a ↦ x a.2 a.1) θ := by
  unfold packState; rfl

@[simp]
theorem stateSpatial_packState {p N : ℕ} (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) :
    stateSpatial (packState x θ) = x := by
  ext i d; simp [stateSpatial_def, packState_def]

@[simp]
theorem statePhase_packState {p N : ℕ} (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) :
    statePhase (packState x θ) = θ := by
  ext i; simp [statePhase_def, packState_def]

@[simp]
theorem packState_apply_inl {p N : ℕ} (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ)
    (d : Fin p) (i : Fin N) : packState x θ (Sum.inl (d, i)) = x i d := by
  simp [packState_def]

@[simp]
theorem packState_apply_inr {p N : ℕ} (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    packState x θ (Sum.inr i) = θ i := by
  simp [packState_def]

/-- Bundled normalized autonomous $p$-dimensional periodic-BC swarmalator vector field on
`((Fin p × Fin N) ⊕ Fin N) → ℝ`. -/
noncomputable def normPeriodicVectorField (p N : ℕ) (K F : ℝ)
    (z : ((Fin p × Fin N) ⊕ Fin N) → ℝ) : ((Fin p × Fin N) ⊕ Fin N) → ℝ :=
  Sum.elim
    (fun a ↦ normPeriodicSpatialRHS (stateSpatial z) (statePhase z) a.2 a.1)
    (fun i ↦ normPeriodicPhaseRHS K F (stateSpatial z) (statePhase z) i)

theorem normPeriodicVectorField_def (p N : ℕ) (K F : ℝ)
    (z : ((Fin p × Fin N) ⊕ Fin N) → ℝ) :
    normPeriodicVectorField p N K F z =
      Sum.elim
        (fun a ↦ normPeriodicSpatialRHS (stateSpatial z) (statePhase z) a.2 a.1)
        (fun i ↦ normPeriodicPhaseRHS K F (stateSpatial z) (statePhase z) i) := by
  unfold normPeriodicVectorField; rfl

@[simp]
theorem normPeriodicVectorField_apply_inl (p N : ℕ) (K F : ℝ)
    (z : ((Fin p × Fin N) ⊕ Fin N) → ℝ) (d : Fin p) (i : Fin N) :
    normPeriodicVectorField p N K F z (Sum.inl (d, i)) =
      normPeriodicSpatialRHS (stateSpatial z) (statePhase z) i d := by
  simp [normPeriodicVectorField_def]

@[simp]
theorem normPeriodicVectorField_apply_inr (p N : ℕ) (K F : ℝ)
    (z : ((Fin p × Fin N) ⊕ Fin N) → ℝ) (i : Fin N) :
    normPeriodicVectorField p N K F z (Sum.inr i) =
      normPeriodicPhaseRHS K F (stateSpatial z) (statePhase z) i := by
  simp [normPeriodicVectorField_def]

/-- Block-diagonal matrix on `Fin p × Fin N` consisting of `p` identical diagonal copies of
`M : Matrix (Fin N) (Fin N) ℝ`. -/
def spatialBlockDiag (p N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin p × Fin N) (Fin p × Fin N) ℝ :=
  Matrix.of fun a b ↦ if a.1 = b.1 then M a.2 b.2 else 0

theorem spatialBlockDiag_def (p N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) :
    spatialBlockDiag p N M = Matrix.of fun a b ↦ if a.1 = b.1 then M a.2 b.2 else 0 := by
  unfold spatialBlockDiag; rfl

@[simp]
theorem spatialBlockDiag_apply (p N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ)
    (a b : Fin p × Fin N) :
    spatialBlockDiag p N M a b = if a.1 = b.1 then M a.2 b.2 else 0 := by
  rw [spatialBlockDiag_def, Matrix.of_apply]

private def prodFinSuccEquiv (p N : ℕ) :
    Fin (p + 1) × Fin N ≃ Fin N ⊕ (Fin p × Fin N) where
  toFun a := if h : a.1 = 0 then Sum.inl a.2 else Sum.inr (a.1.pred h, a.2)
  invFun
    | Sum.inl i => (0, i)
    | Sum.inr b => (b.1.succ, b.2)
  left_inv a := by
    rcases a with ⟨d, i⟩
    by_cases h : d = 0
    · subst h; rfl
    · simp [h]
  right_inv x := by
    rcases x with i | ⟨d, i⟩
    · simp
    · simp [Fin.succ_ne_zero]

/-- Characteristic polynomial of `p` identical `N × N` diagonal blocks equals `M.charpoly ^ p`. -/
theorem charpoly_spatialBlockDiag (p N : ℕ) (M : Matrix (Fin N) (Fin N) ℝ) :
    (spatialBlockDiag p N M).charpoly = M.charpoly ^ p := by
  induction p with
  | zero =>
    have h1 : (spatialBlockDiag 0 N M).charpoly = 1 := by
      rw [Matrix.charpoly, Matrix.det_isEmpty]
    rw [h1, pow_zero]
  | succ p ih =>
    have hreind :
        Matrix.reindex (prodFinSuccEquiv p N) (prodFinSuccEquiv p N)
            (spatialBlockDiag (p + 1) N M) =
          Matrix.fromBlocks M 0 0 (spatialBlockDiag p N M) := by
      ext (i | ⟨d₁, i⟩) (j | ⟨d₂, j⟩)
      · simp [prodFinSuccEquiv]
      · simp [prodFinSuccEquiv, (Fin.succ_ne_zero d₂).symm]
      · simp [prodFinSuccEquiv, Fin.succ_ne_zero d₁]
      · simp [prodFinSuccEquiv, Fin.succ_inj]
    rw [← Matrix.charpoly_reindex (prodFinSuccEquiv p N), hreind,
      Matrix.charpoly_fromBlocks_zero₁₂, ih, pow_succ']

/-- Exact Jacobian matrix of `normPeriodicVectorField p N K F` at an arbitrary configuration
`(x, θ)`. -/
noncomputable def normPeriodicJacobian (p N : ℕ) (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) :
    Matrix ((Fin p × Fin N) ⊕ Fin N) ((Fin p × Fin N) ⊕ Fin N) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun (a b : Fin p × Fin N) ↦
      if a.1 = b.1 then
        if a.2 = b.2 then
          -(N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase a.2,
            Real.cos (x j a.1 - x a.2 a.1) * Real.cos (θ j - θ a.2)
        else
          (N : ℝ)⁻¹ * Real.cos (x b.2 a.1 - x a.2 a.1) * Real.cos (θ b.2 - θ a.2)
      else 0)
    (Matrix.of fun (a : Fin p × Fin N) (k : Fin N) ↦
      if a.2 = k then
        (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (x j a.1 - x a.2 a.1) * Real.sin (θ j - θ a.2)
      else
        -(N : ℝ)⁻¹ * Real.sin (x k a.1 - x a.2 a.1) * Real.sin (θ k - θ a.2))
    (Matrix.of fun (i : Fin N) (b : Fin p × Fin N) ↦
      if i = b.2 then
        (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.sin (x j b.1 - x i b.1)
      else
        -(K / (N : ℝ)) * Real.sin (θ b.2 - θ i) * Real.sin (x b.2 b.1 - x i b.1))
    (Matrix.of fun (i k : Fin N) ↦
      if i = k then
        -F * Real.cos (θ i) - (K / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i,
          Real.cos (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d)
      else
        (K / (N : ℝ)) * Real.cos (θ k - θ i) * ∑ d : Fin p, Real.cos (x k d - x i d))

theorem normPeriodicJacobian_def (p N : ℕ) (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) :
    normPeriodicJacobian p N K F x θ =
      Matrix.fromBlocks
        (Matrix.of fun (a b : Fin p × Fin N) ↦
          if a.1 = b.1 then
            if a.2 = b.2 then
              -(N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase a.2,
                Real.cos (x j a.1 - x a.2 a.1) * Real.cos (θ j - θ a.2)
            else
              (N : ℝ)⁻¹ * Real.cos (x b.2 a.1 - x a.2 a.1) * Real.cos (θ b.2 - θ a.2)
          else 0)
        (Matrix.of fun (a : Fin p × Fin N) (k : Fin N) ↦
          if a.2 = k then
            (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (x j a.1 - x a.2 a.1) * Real.sin (θ j - θ a.2)
          else
            -(N : ℝ)⁻¹ * Real.sin (x k a.1 - x a.2 a.1) * Real.sin (θ k - θ a.2))
        (Matrix.of fun (i : Fin N) (b : Fin p × Fin N) ↦
          if i = b.2 then
            (K / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.sin (x j b.1 - x i b.1)
          else
            -(K / (N : ℝ)) * Real.sin (θ b.2 - θ i) * Real.sin (x b.2 b.1 - x i b.1))
        (Matrix.of fun (i k : Fin N) ↦
          if i = k then
            -F * Real.cos (θ i) - (K / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i,
              Real.cos (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d)
          else
            (K / (N : ℝ)) * Real.cos (θ k - θ i) * ∑ d : Fin p, Real.cos (x k d - x i d)) := by
  unfold normPeriodicJacobian; rfl

private lemma sum_erase_eq_sum_of_zero {N : ℕ} {h : Fin N → ℝ} (i : Fin N) (hi : h i = 0) :
    (∑ j ∈ Finset.univ.erase i, h j) = ∑ j : Fin N, h j := by
  rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ i), hi, zero_add]

private lemma sum_laplacian_mul {N : ℕ} (f v : Fin N → ℝ) (i : Fin N) :
    (∑ k : Fin N, (if i = k then -(∑ j ∈ Finset.univ.erase i, f j) else f k) * v k) =
      ∑ j : Fin N, f j * (v j - v i) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have h1 :
      (∑ k ∈ Finset.univ.erase i,
          (if i = k then -(∑ j ∈ Finset.univ.erase i, f j) else f k) * v k) =
        ∑ k ∈ Finset.univ.erase i, f k * v k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hk).1]
  have h2 :
      (∑ j : Fin N, f j * (v j - v i)) = ∑ j ∈ Finset.univ.erase i, f j * (v j - v i) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp
  rw [h1, h2, neg_mul, Finset.sum_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma mulVec_normPeriodicJacobian_inl {p N : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ)
    (v : ((Fin p × Fin N) ⊕ Fin N) → ℝ) (d : Fin p) (i : Fin N) :
    (normPeriodicJacobian p N K F x θ *ᵥ v) (Sum.inl (d, i)) =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        (Real.cos (x j d - x i d) * Real.cos (θ j - θ i) *
            (v (Sum.inl (d, j)) - v (Sum.inl (d, i))) -
          Real.sin (x j d - x i d) * Real.sin (θ j - θ i) *
            (v (Sum.inr j) - v (Sum.inr i))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hL :
      (∑ e : Fin p, ∑ k : Fin N,
          normPeriodicJacobian p N K F x θ (Sum.inl (d, i)) (Sum.inl (e, k)) *
            v (Sum.inl (e, k))) =
        (N : ℝ)⁻¹ * ∑ j : Fin N,
          Real.cos (x j d - x i d) * Real.cos (θ j - θ i) *
            (v (Sum.inl (d, j)) - v (Sum.inl (d, i))) := by
    have hsingle :
        (∑ e : Fin p, ∑ k : Fin N,
            normPeriodicJacobian p N K F x θ (Sum.inl (d, i)) (Sum.inl (e, k)) *
              v (Sum.inl (e, k))) =
          ∑ k : Fin N,
            normPeriodicJacobian p N K F x θ (Sum.inl (d, i)) (Sum.inl (d, k)) *
              v (Sum.inl (d, k)) :=
      Finset.sum_eq_single d
        (fun e _ hed ↦ Finset.sum_eq_zero fun k _ ↦ by simp [normPeriodicJacobian_def, hed.symm])
        (fun hd ↦ absurd (Finset.mem_univ d) hd)
    rw [hsingle]
    let f : Fin N → ℝ := fun j ↦
      (N : ℝ)⁻¹ * (Real.cos (x j d - x i d) * Real.cos (θ j - θ i))
    have hcoeff : ∀ k : Fin N,
        normPeriodicJacobian p N K F x θ (Sum.inl (d, i)) (Sum.inl (d, k)) =
          if i = k then -(∑ j ∈ Finset.univ.erase i, f j) else f k := fun k ↦ by
      simp only [normPeriodicJacobian_def, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, ↓reduceIte,
        f]
      split_ifs
      · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    simp_rw [hcoeff, sum_laplacian_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [f]; ring
  have hR :
      (∑ k : Fin N,
          normPeriodicJacobian p N K F x θ (Sum.inl (d, i)) (Sum.inr k) * v (Sum.inr k)) =
        -((N : ℝ)⁻¹ * ∑ j : Fin N,
          Real.sin (x j d - x i d) * Real.sin (θ j - θ i) * (v (Sum.inr j) - v (Sum.inr i))) := by
    let g : Fin N → ℝ := fun j ↦
      -(N : ℝ)⁻¹ * (Real.sin (x j d - x i d) * Real.sin (θ j - θ i))
    have herase := sum_erase_eq_sum_of_zero
      (h := fun j ↦ Real.sin (x j d - x i d) * Real.sin (θ j - θ i)) i (by simp)
    have hcoeff : ∀ k : Fin N,
        normPeriodicJacobian p N K F x θ (Sum.inl (d, i)) (Sum.inr k) =
          if i = k then -(∑ j ∈ Finset.univ.erase i, g j) else g k := fun k ↦ by
      simp only [normPeriodicJacobian_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, g]
      split_ifs
      · rw [← herase, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    simp_rw [hcoeff, sum_laplacian_mul]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [g]; ring
  rw [hL, hR, Finset.sum_sub_distrib, mul_sub]; ring

private lemma mulVec_normPeriodicJacobian_inr {p N : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ)
    (v : ((Fin p × Fin N) ⊕ Fin N) → ℝ) (i : Fin N) :
    (normPeriodicJacobian p N K F x θ *ᵥ v) (Sum.inr i) =
      -F * (Real.cos (θ i) * v (Sum.inr i)) +
        (K / (N : ℝ)) * ∑ j : Fin N,
          (Real.cos (θ j - θ i) * (v (Sum.inr j) - v (Sum.inr i)) *
              (∑ d : Fin p, Real.cos (x j d - x i d)) +
            Real.sin (θ j - θ i) * ∑ d : Fin p,
              (-Real.sin (x j d - x i d) * (v (Sum.inl (d, j)) - v (Sum.inl (d, i))))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hL :
      (∑ e : Fin p, ∑ k : Fin N,
          normPeriodicJacobian p N K F x θ (Sum.inr i) (Sum.inl (e, k)) * v (Sum.inl (e, k))) =
        (K / (N : ℝ)) * ∑ j : Fin N,
          Real.sin (θ j - θ i) * ∑ d : Fin p,
            (-Real.sin (x j d - x i d) * (v (Sum.inl (d, j)) - v (Sum.inl (d, i)))) := by
    have hinner : ∀ e : Fin p,
        (∑ k : Fin N,
            normPeriodicJacobian p N K F x θ (Sum.inr i) (Sum.inl (e, k)) *
              v (Sum.inl (e, k))) =
          ∑ j : Fin N,
            (-(K / (N : ℝ)) * Real.sin (θ j - θ i) * Real.sin (x j e - x i e)) *
              (v (Sum.inl (e, j)) - v (Sum.inl (e, i))) := fun e ↦ by
      let g : Fin N → ℝ := fun j ↦
        -(K / (N : ℝ)) * Real.sin (θ j - θ i) * Real.sin (x j e - x i e)
      have herase := sum_erase_eq_sum_of_zero
        (h := fun j ↦ Real.sin (θ j - θ i) * Real.sin (x j e - x i e)) i (by simp)
      have hcoeff : ∀ k : Fin N,
          normPeriodicJacobian p N K F x θ (Sum.inr i) (Sum.inl (e, k)) =
            if i = k then -(∑ j ∈ Finset.univ.erase i, g j) else g k := fun k ↦ by
        simp only [normPeriodicJacobian_def, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, g]
        split_ifs
        · rw [← herase, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        · ring
      simp_rw [hcoeff]
      exact sum_laplacian_mul g (fun j ↦ v (Sum.inl (e, j))) i
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  have hR :
      (∑ k : Fin N, normPeriodicJacobian p N K F x θ (Sum.inr i) (Sum.inr k) * v (Sum.inr k)) =
        -F * (Real.cos (θ i) * v (Sum.inr i)) +
          (K / (N : ℝ)) * ∑ j : Fin N,
            Real.cos (θ j - θ i) * (v (Sum.inr j) - v (Sum.inr i)) *
              (∑ d : Fin p, Real.cos (x j d - x i d)) := by
    let f : Fin N → ℝ := fun j ↦
      (K / (N : ℝ)) * Real.cos (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d)
    have hsplit1 :
        (∑ k : Fin N,
            normPeriodicJacobian p N K F x θ (Sum.inr i) (Sum.inr k) * v (Sum.inr k)) =
          ∑ k : Fin N,
            ((if i = k then -F * Real.cos (θ i) else 0) +
              (if i = k then -(∑ j ∈ Finset.univ.erase i, f j) else f k)) * v (Sum.inr k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      simp only [normPeriodicJacobian_def, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, f]
      split_ifs
      · rw [Finset.mul_sum, sub_eq_add_neg]
        congr 2
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · ring
    rw [hsplit1]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hfirst :
        (∑ k : Fin N, (if i = k then -F * Real.cos (θ i) else 0) * v (Sum.inr k)) =
          -F * Real.cos (θ i) * v (Sum.inr i) := by
      simp
    rw [hfirst, sum_laplacian_mul f (fun j ↦ v (Sum.inr j)) i, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ ↦ by simp only [f]; ring
  rw [hL, hR, Finset.sum_add_distrib, mul_add]; ring

private lemma hasFDerivAt_finset_sum {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (u : Finset ι)
    (A : ι → E → F) (A' : ι → E →L[ℝ] F) (x : E)
    (h : ∀ i ∈ u, HasFDerivAt (A i) (A' i) x) :
    HasFDerivAt (fun z ↦ ∑ i ∈ u, A i z) (∑ i ∈ u, A' i) x := by
  have hs := HasFDerivAt.sum (u := u) h
  have hfun : (∑ i ∈ u, A i) = fun z ↦ ∑ i ∈ u, A i z := by ext z; exact Finset.sum_apply z u A
  rwa [hfun] at hs

/-- Total Fréchet derivative (`HasFDerivAt`) of the normalized $p$-dimensional periodic-BC
swarmalator vector field at an arbitrary state `z₀`. -/
theorem hasFDerivAt_normPeriodicVectorField (p N : ℕ) (K F : ℝ)
    (z₀ : ((Fin p × Fin N) ⊕ Fin N) → ℝ) :
    HasFDerivAt (normPeriodicVectorField p N K F)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (normPeriodicJacobian p N K F (stateSpatial z₀) (statePhase z₀)))) z₀ := by
  let V := ((Fin p × Fin N) ⊕ Fin N) → ℝ
  let π : ((Fin p × Fin N) ⊕ Fin N) → (V →L[ℝ] ℝ) :=
    fun a ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a
  refine hasFDerivAt_pi'.mpr fun a ↦ ?_
  rcases a with ⟨d, i⟩ | i
  · have hterm :
        ∀ j : Fin N,
          HasFDerivAt
            (fun z : V ↦ Real.sin (z (Sum.inl (d, j)) - z (Sum.inl (d, i))) *
              Real.cos (z (Sum.inr j) - z (Sum.inr i)))
            (Real.sin (z₀ (Sum.inl (d, j)) - z₀ (Sum.inl (d, i))) •
                (-Real.sin (z₀ (Sum.inr j) - z₀ (Sum.inr i)) •
                  (π (Sum.inr j) - π (Sum.inr i))) +
              Real.cos (z₀ (Sum.inr j) - z₀ (Sum.inr i)) •
                (Real.cos (z₀ (Sum.inl (d, j)) - z₀ (Sum.inl (d, i))) •
                  (π (Sum.inl (d, j)) - π (Sum.inl (d, i)))))
            z₀ := fun j ↦
      ((π (Sum.inl (d, j))).hasFDerivAt.sub (π (Sum.inl (d, i))).hasFDerivAt).sin.mul
        ((π (Sum.inr j)).hasFDerivAt.sub (π (Sum.inr i)).hasFDerivAt).cos
    have hsum := (hasFDerivAt_finset_sum Finset.univ _ _ z₀ fun j _ ↦ hterm j).const_mul (N : ℝ)⁻¹
    have hfun :
        (fun z : V ↦ normPeriodicVectorField p N K F z (Sum.inl (d, i))) =
          fun z : V ↦ (N : ℝ)⁻¹ * ∑ j : Fin N,
            Real.sin (z (Sum.inl (d, j)) - z (Sum.inl (d, i))) *
              Real.cos (z (Sum.inr j) - z (Sum.inr i)) := by
      ext z; simp [normPeriodicSpatialRHS_def, stateSpatial_def, statePhase_def]
    rw [hfun]
    convert hsum using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      mulVec_normPeriodicJacobian_inl, smul_apply, sum_apply, add_apply, sub_apply,
      smul_eq_mul, π, stateSpatial_def, statePhase_def]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hforce :
        HasFDerivAt (fun z : V ↦ -F * Real.sin (z (Sum.inr i)))
          (-F • (Real.cos (z₀ (Sum.inr i)) • π (Sum.inr i))) z₀ :=
      ((π (Sum.inr i)).hasFDerivAt.sin).const_mul (-F)
    have hpair :
        ∀ j : Fin N,
          HasFDerivAt
            (fun z : V ↦ Real.sin (z (Sum.inr j) - z (Sum.inr i)) *
              ∑ d : Fin p, Real.cos (z (Sum.inl (d, j)) - z (Sum.inl (d, i))))
            (Real.sin (z₀ (Sum.inr j) - z₀ (Sum.inr i)) •
                ∑ d : Fin p,
                  (-Real.sin (z₀ (Sum.inl (d, j)) - z₀ (Sum.inl (d, i))) •
                    (π (Sum.inl (d, j)) - π (Sum.inl (d, i)))) +
              (∑ d : Fin p, Real.cos (z₀ (Sum.inl (d, j)) - z₀ (Sum.inl (d, i)))) •
                (Real.cos (z₀ (Sum.inr j) - z₀ (Sum.inr i)) •
                  (π (Sum.inr j) - π (Sum.inr i))))
            z₀ := fun j ↦
      ((π (Sum.inr j)).hasFDerivAt.sub (π (Sum.inr i)).hasFDerivAt).sin.mul
        (hasFDerivAt_finset_sum Finset.univ _ _ z₀ fun d _ ↦
          ((π (Sum.inl (d, j))).hasFDerivAt.sub (π (Sum.inl (d, i))).hasFDerivAt).cos)
    have htot :=
      hforce.add ((hasFDerivAt_finset_sum Finset.univ _ _ z₀ fun j _ ↦ hpair j).const_mul
        (K / (N : ℝ)))
    have hfun :
        (fun z : V ↦ normPeriodicVectorField p N K F z (Sum.inr i)) =
          fun z : V ↦ -F * Real.sin (z (Sum.inr i)) +
            (K / (N : ℝ)) * ∑ j : Fin N,
              Real.sin (z (Sum.inr j) - z (Sum.inr i)) *
                ∑ d : Fin p, Real.cos (z (Sum.inl (d, j)) - z (Sum.inl (d, i))) := by
      ext z; simp [normPeriodicPhaseRHS_def, stateSpatial_def, statePhase_def]
    rw [hfun]
    convert htot using 1
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      mulVec_normPeriodicJacobian_inr, add_apply, smul_apply, sum_apply, sub_apply,
      smul_eq_mul, π, statePhase_def, stateSpatial_def]
    rw [neg_mul]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hasDerivAt_normPeriodicVectorField_update {p N : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (a b : (Fin p × Fin N) ⊕ Fin N) :
    HasDerivAt
      (fun s : ℝ ↦
        normPeriodicVectorField p N K F (Function.update (packState x θ) b s) a)
      (normPeriodicJacobian p N K F x θ a b) (packState x θ b) := by
  let V := ((Fin p × Fin N) ⊕ Fin N) → ℝ
  have hF :
      HasFDerivAt (fun z : V ↦ normPeriodicVectorField p N K F z a)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) a).comp
          (LinearMap.toContinuousLinearMap
            (Matrix.toLin' (normPeriodicJacobian p N K F x θ))))
        (Function.update (packState x θ) b (packState x θ b)) := by
    rw [Function.update_eq_self]
    have hpi := (hasFDerivAt_pi'.mp (hasFDerivAt_normPeriodicVectorField p N K F (packState x θ))) a
    simpa [stateSpatial_packState, statePhase_packState] using hpi
  have hd := hF.comp_hasDerivAt (packState x θ b)
    (hasDerivAt_update (packState x θ) b (packState x θ b))
  refine hd.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap']
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  simp [Pi.single_apply]

private lemma stateSpatial_update_inl {p N : ℕ} (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ)
    (e : Fin p) (k : Fin N) (s : ℝ) :
    stateSpatial (Function.update (packState x θ) (Sum.inl (e, k)) s) =
      Function.update x k (Function.update (x k) e s) := by
  ext i d; rw [stateSpatial_def]
  by_cases hi : i = k
  · subst hi; by_cases hd : d = e <;> simp [hd]
  · have hne : Sum.inl (d, i) ≠ (Sum.inl (e, k) : (Fin p × Fin N) ⊕ Fin N) :=
      fun h ↦ hi (congrArg Prod.snd (Sum.inl.inj h))
    simp [hne, hi]

private lemma statePhase_update_inl {p N : ℕ} (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ)
    (e : Fin p) (k : Fin N) (s : ℝ) :
    statePhase (Function.update (packState x θ) (Sum.inl (e, k)) s) = θ := by
  ext i; simp [statePhase_def]

private lemma stateSpatial_update_inr {p N : ℕ} (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ)
    (k : Fin N) (s : ℝ) :
    stateSpatial (Function.update (packState x θ) (Sum.inr k) s) = x := by
  ext i d; simp [stateSpatial_def]

private lemma statePhase_update_inr {p N : ℕ} (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ)
    (k : Fin N) (s : ℝ) :
    statePhase (Function.update (packState x θ) (Sum.inr k) s) = Function.update θ k s := by
  ext i; by_cases hi : i = k <;> simp [statePhase_def, hi]

/-- General `HasDerivAt` partial derivative of `normPeriodicSpatialRHS` wrt `x k e`. -/
theorem hasDerivAt_normPeriodicSpatialRHS_spatial {p N : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i k : Fin N) (d e : Fin p) :
    HasDerivAt
      (fun s : ℝ ↦ normPeriodicSpatialRHS (Function.update x k (Function.update (x k) e s)) θ i d)
      (normPeriodicJacobian p N K F x θ (Sum.inl (d, i)) (Sum.inl (e, k))) (x k e) := by
  simpa [normPeriodicVectorField_apply_inl, stateSpatial_update_inl, statePhase_update_inl,
    packState_apply_inl] using
    hasDerivAt_normPeriodicVectorField_update K F x θ (Sum.inl (d, i)) (Sum.inl (e, k))

/-- General `HasDerivAt` partial derivative of `normPeriodicSpatialRHS` wrt `θ k`. -/
theorem hasDerivAt_normPeriodicSpatialRHS_phase {p N : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i k : Fin N) (d : Fin p) :
    HasDerivAt
      (fun s : ℝ ↦ normPeriodicSpatialRHS x (Function.update θ k s) i d)
      (normPeriodicJacobian p N K F x θ (Sum.inl (d, i)) (Sum.inr k)) (θ k) := by
  simpa [normPeriodicVectorField_apply_inl, stateSpatial_update_inr, statePhase_update_inr,
    packState_apply_inr] using
    hasDerivAt_normPeriodicVectorField_update K F x θ (Sum.inl (d, i)) (Sum.inr k)

/-- General `HasDerivAt` partial derivative of `normPeriodicPhaseRHS` wrt `x k e`. -/
theorem hasDerivAt_normPeriodicPhaseRHS_spatial {p N : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i k : Fin N) (e : Fin p) :
    HasDerivAt
      (fun s : ℝ ↦ normPeriodicPhaseRHS K F (Function.update x k (Function.update (x k) e s)) θ i)
      (normPeriodicJacobian p N K F x θ (Sum.inr i) (Sum.inl (e, k))) (x k e) := by
  simpa [normPeriodicVectorField_apply_inr, stateSpatial_update_inl, statePhase_update_inl,
    packState_apply_inl] using
    hasDerivAt_normPeriodicVectorField_update K F x θ (Sum.inr i) (Sum.inl (e, k))

/-- General `HasDerivAt` partial derivative of `normPeriodicPhaseRHS` wrt `θ k`. -/
theorem hasDerivAt_normPeriodicPhaseRHS_phase {p N : ℕ} (K F : ℝ)
    (x : Fin N → Fin p → ℝ) (θ : Fin N → ℝ) (i k : Fin N) :
    HasDerivAt
      (fun s : ℝ ↦ normPeriodicPhaseRHS K F x (Function.update θ k s) i)
      (normPeriodicJacobian p N K F x θ (Sum.inr i) (Sum.inr k)) (θ k) := by
  simpa [normPeriodicVectorField_apply_inr, stateSpatial_update_inr, statePhase_update_inr,
    packState_apply_inr] using
    hasDerivAt_normPeriodicVectorField_update K F x θ (Sum.inr i) (Sum.inr k)

/-! ### 2. Pinned state in $p$ dimensions (`Mpinned`, `2d_pinned_critical`, `3d_pinned_critical`) -/

/-- Pinned-state configuration with constant positions `x i d = C d` and synchronized phases
`θ i = 0` (`main-v2.tex:345, 499`). -/
def pinnedStateConfig (N p : ℕ) (C : Fin p → ℝ) :
    (Fin N → Fin p → ℝ) × (Fin N → ℝ) :=
  (fun _ d ↦ C d, fun _ ↦ 0)

theorem pinnedStateConfig_def (N p : ℕ) (C : Fin p → ℝ) :
    pinnedStateConfig N p C = (fun _ d ↦ C d, fun _ ↦ 0) := by
  unfold pinnedStateConfig; rfl

@[simp]
theorem pinnedStateConfig_fst (N p : ℕ) (C : Fin p → ℝ) :
    (pinnedStateConfig N p C).1 = fun _ d ↦ C d := by
  rw [pinnedStateConfig_def]

@[simp]
theorem pinnedStateConfig_snd (N p : ℕ) (C : Fin p → ℝ) :
    (pinnedStateConfig N p C).2 = fun _ ↦ 0 := by
  rw [pinnedStateConfig_def]

/-- The pinned configuration `(fun _ d ↦ C d, fun _ ↦ 0)` is an equilibrium of the normalized
periodic-BC model for all `K F : ℝ` and `C : Fin p → ℝ`. -/
theorem isPeriodicEquilibrium_pinned (N : ℕ) {p : ℕ} (K F : ℝ) (C : Fin p → ℝ) :
    IsPeriodicEquilibrium K F (fun (_ : Fin N) d ↦ C d) (fun _ ↦ 0) := by
  simp [isPeriodicEquilibrium_iff, normPeriodicSpatialRHS_def, normPeriodicPhaseRHS_def]

theorem isPeriodicEquilibrium_pinnedStateConfig {N p : ℕ} (K F : ℝ) (C : Fin p → ℝ) :
    IsPeriodicEquilibrium K F (pinnedStateConfig N p C).1 (pinnedStateConfig N p C).2 := by
  simpa using isPeriodicEquilibrium_pinned N K F C

/-- Full block-diagonal Jacobian `M_pinned` of the $p$-dimensional periodic-BC model at the
pinned state (`Mpinned`, Eq. (8), `main-v2.tex:348, 501`). -/
noncomputable def pinnedJacobian (p N : ℕ) (K F : ℝ) :
    Matrix ((Fin p × Fin N) ⊕ Fin N) ((Fin p × Fin N) ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (spatialBlockDiag p N (pinnedSpatialBlock N)) 0 0 (pinnedPhaseBlock p N K F)

theorem pinnedJacobian_def (p N : ℕ) (K F : ℝ) :
    pinnedJacobian p N K F =
      Matrix.fromBlocks
        (spatialBlockDiag p N (pinnedSpatialBlock N)) 0 0 (pinnedPhaseBlock p N K F) := by
  unfold pinnedJacobian; rfl

@[simp]
theorem pinnedJacobian_apply_inl_inl (p N : ℕ) (K F : ℝ) (a b : Fin p × Fin N) :
    pinnedJacobian p N K F (Sum.inl a) (Sum.inl b) =
      if a.1 = b.1 then pinnedSpatialBlock N a.2 b.2 else 0 := by
  simp [pinnedJacobian_def]

@[simp]
theorem pinnedJacobian_apply_inl_inr (p N : ℕ) (K F : ℝ) (a : Fin p × Fin N) (k : Fin N) :
    pinnedJacobian p N K F (Sum.inl a) (Sum.inr k) = 0 := by
  simp [pinnedJacobian_def]

@[simp]
theorem pinnedJacobian_apply_inr_inl (p N : ℕ) (K F : ℝ) (i : Fin N) (b : Fin p × Fin N) :
    pinnedJacobian p N K F (Sum.inr i) (Sum.inl b) = 0 := by
  simp [pinnedJacobian_def]

@[simp]
theorem pinnedJacobian_apply_inr_inr (p N : ℕ) (K F : ℝ) (i k : Fin N) :
    pinnedJacobian p N K F (Sum.inr i) (Sum.inr k) = pinnedPhaseBlock p N K F i k := by
  simp [pinnedJacobian_def]

/-- Exact equality between `normPeriodicJacobian` at the pinned state and `pinnedJacobian`. -/
theorem normPeriodicJacobian_pinned (p N : ℕ) (K F : ℝ) (C : Fin p → ℝ) :
    normPeriodicJacobian p N K F (fun _ d ↦ C d) (fun _ ↦ 0) = pinnedJacobian p N K F := by
  ext a b
  rcases a with ⟨d, i⟩ | i <;> rcases b with ⟨e, k⟩ | k
  · simp only [normPeriodicJacobian_def, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, sub_self,
      Real.cos_zero, mul_one, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pinnedJacobian_apply_inl_inl,
      pinnedSpatialBlock_apply]
    split_ifs <;> ring
  · simp [normPeriodicJacobian_def]
  · simp [normPeriodicJacobian_def]
  · simp only [normPeriodicJacobian_def, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Real.cos_zero,
      sub_self, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _), pinnedJacobian_apply_inr_inr,
      pinnedPhaseBlock_apply]
    split_ifs <;> ring

/-- Total Fréchet derivative (`HasFDerivAt`) of `normPeriodicVectorField` at the pinned state
equals `pinnedJacobian p N K F`. -/
theorem hasFDerivAt_normPeriodicVectorField_pinned (p N : ℕ) (K F : ℝ) (C : Fin p → ℝ) :
    HasFDerivAt (normPeriodicVectorField p N K F)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (pinnedJacobian p N K F)))
      (packState (fun _ d ↦ C d) (fun _ ↦ 0)) := by
  have h := hasFDerivAt_normPeriodicVectorField p N K F (packState (fun _ d ↦ C d) (fun _ ↦ 0))
  simpa [stateSpatial_packState, statePhase_packState, normPeriodicJacobian_pinned] using h

/-- Exact spatial-wrt-spatial partial derivative (`HasDerivAt`) at the pinned state. -/
theorem hasDerivAt_normPeriodicSpatialRHS_spatial_pinned {p N : ℕ} (K F : ℝ) (C : Fin p → ℝ)
    (i k : Fin N) (d e : Fin p) :
    HasDerivAt
      (fun s : ℝ ↦
        normPeriodicSpatialRHS
          (Function.update (fun _ ↦ C) k (Function.update C e s)) (fun _ ↦ 0) i d)
      (pinnedJacobian p N K F (Sum.inl (d, i)) (Sum.inl (e, k))) (C e) := by
  simpa [normPeriodicJacobian_pinned] using
    hasDerivAt_normPeriodicSpatialRHS_spatial K F (fun _ ↦ C) (fun _ ↦ 0) i k d e

/-- Exact spatial-wrt-phase partial derivative (`HasDerivAt`) at the pinned state (vanishes). -/
theorem hasDerivAt_normPeriodicSpatialRHS_phase_pinned {p N : ℕ} (K F : ℝ) (C : Fin p → ℝ)
    (i k : Fin N) (d : Fin p) :
    HasDerivAt
      (fun s : ℝ ↦ normPeriodicSpatialRHS (fun _ ↦ C) (Function.update (fun _ ↦ 0) k s) i d)
      0 0 := by
  simpa [normPeriodicJacobian_pinned] using
    hasDerivAt_normPeriodicSpatialRHS_phase K F (fun _ ↦ C) (fun _ ↦ 0) i k d

/-- Exact phase-wrt-spatial partial derivative (`HasDerivAt`) at the pinned state (vanishes). -/
theorem hasDerivAt_normPeriodicPhaseRHS_spatial_pinned {p N : ℕ} (K F : ℝ) (C : Fin p → ℝ)
    (i k : Fin N) (e : Fin p) :
    HasDerivAt
      (fun s : ℝ ↦
        normPeriodicPhaseRHS K F
          (Function.update (fun _ ↦ C) k (Function.update C e s)) (fun _ ↦ 0) i)
      0 (C e) := by
  simpa [normPeriodicJacobian_pinned] using
    hasDerivAt_normPeriodicPhaseRHS_spatial K F (fun _ ↦ C) (fun _ ↦ 0) i k e

/-- Exact phase-wrt-phase partial derivative (`HasDerivAt`) at the pinned state. -/
theorem hasDerivAt_normPeriodicPhaseRHS_phase_pinned {p N : ℕ} (K F : ℝ) (C : Fin p → ℝ)
    (i k : Fin N) :
    HasDerivAt
      (fun s : ℝ ↦ normPeriodicPhaseRHS K F (fun _ ↦ C) (Function.update (fun _ ↦ 0) k s) i)
      (pinnedPhaseBlock p N K F i k) 0 := by
  simpa [normPeriodicJacobian_pinned] using
    hasDerivAt_normPeriodicPhaseRHS_phase K F (fun _ ↦ C) (fun _ ↦ 0) i k

/-- Translational zero eigenvector of `pinnedSpatialBlock N` corresponding to continuous shift
invariance `normPeriodicSpatialRHS_add_spatial`. -/
theorem pinnedSpatialBlock_mulVec_one (N : ℕ) (hN : 0 < N) :
    pinnedSpatialBlock N *ᵥ (fun _ ↦ 1) = 0 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  ext i
  simp only [Matrix.mulVec, dotProduct, pinnedSpatialBlock_apply, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hconst :
      (∑ j ∈ Finset.univ.erase i, if i = j then -(((N - 1 : ℕ) : ℝ) / (N : ℝ)) else (N : ℝ)⁻¹) =
        ∑ _j ∈ Finset.univ.erase i, (N : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
  rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_ne]; ring

/-- Characteristic polynomial of `pinnedJacobian p N K F` for `N > 0`:
$\det(X I - M_{\text{pinned}}) = (X(X+1)^{N-1})^p (X+F)(X+F+pK)^{N-1}$. -/
theorem charpoly_pinnedJacobian (p : ℕ) {N : ℕ} (hN : 0 < N) (K F : ℝ) :
    (pinnedJacobian p N K F).charpoly =
      (Polynomial.X * (Polynomial.X + 1) ^ (N - 1)) ^ p *
        ((Polynomial.X + Polynomial.C F) *
          (Polynomial.X + Polynomial.C (F + (p : ℝ) * K)) ^ (N - 1)) := by
  rw [pinnedJacobian_def, Matrix.charpoly_fromBlocks_zero₁₂, charpoly_spatialBlockDiag,
    charpoly_pinnedSpatialBlock hN, charpoly_pinnedPhaseBlock p hN K F]

/-- Exact eigenvalue root multiset of `pinnedJacobian p N K F` for `N > 0`:
`0` (mult `p`), `-1` (mult `p * (N - 1)`), `-F` (mult `1`), and `-(F + p * K)` (mult `N - 1`). -/
theorem roots_charpoly_pinnedJacobian (p : ℕ) {N : ℕ} (hN : 0 < N) (K F : ℝ) :
    (pinnedJacobian p N K F).charpoly.roots =
      Multiset.replicate p 0 + Multiset.replicate (p * (N - 1)) (-1) +
        {-F} + Multiset.replicate (N - 1) (-(F + (p : ℝ) * K)) := by
  have hx : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hx1 : ((Polynomial.X + 1 : ℝ[X]) ^ (N - 1)) ≠ 0 :=
    pow_ne_zero _ (by simpa only [← map_one Polynomial.C] using Polynomial.X_add_C_ne_zero (1 : ℝ))
  have hS : (Polynomial.X * (Polynomial.X + 1) ^ (N - 1)) ^ p ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hx hx1)
  have hP : (Polynomial.X + Polynomial.C F) *
      (Polynomial.X + Polynomial.C (F + (p : ℝ) * K)) ^ (N - 1) ≠ 0 :=
    mul_ne_zero (Polynomial.X_add_C_ne_zero F) (pow_ne_zero _ (Polynomial.X_add_C_ne_zero _))
  have hroots_one : (Polynomial.X + 1 : ℝ[X]).roots = {-1} := by
    simpa only [← map_one Polynomial.C] using Polynomial.roots_X_add_C (1 : ℝ)
  rw [charpoly_pinnedJacobian p hN K F, Polynomial.roots_mul (mul_ne_zero hS hP),
    Polynomial.roots_pow, Polynomial.roots_mul (mul_ne_zero hx hx1), Polynomial.roots_X,
    Polynomial.roots_pow, hroots_one, Polynomial.roots_mul hP, Polynomial.roots_X_add_C,
    Polynomial.roots_pow, Polynomial.roots_X_add_C, smul_add, Multiset.nsmul_singleton,
    Multiset.nsmul_singleton, Multiset.nsmul_replicate, Multiset.nsmul_singleton]
  ac_rfl

/-- All non-symmetry pinned eigenvalues (`-1` mult `p * (N - 1)`, `-F` mult `1`, `-(F + p * K)`
mult `N - 1`) are strictly negative iff `-(p : ℝ) * K < F` (`table2`). -/
theorem pinned_nonSymmetry_roots_lt_zero_iff (p : ℕ) {N : ℕ} (hN : 2 ≤ N) {K F : ℝ}
    (hF : 0 < F) :
    (∀ μ ∈ Multiset.replicate (p * (N - 1)) (-1) + {-F} +
        Multiset.replicate (N - 1) (-(F + (p : ℝ) * K)), μ < 0) ↔
      -(p : ℝ) * K < F := by
  have hN1_ne : N - 1 ≠ 0 := by omega
  constructor
  · intro hneg
    have hmem : -(F + (p : ℝ) * K) ∈
        Multiset.replicate (p * (N - 1)) (-1) + {-F} +
          Multiset.replicate (N - 1) (-(F + (p : ℝ) * K)) := by
      simp [Multiset.mem_replicate, hN1_ne]
    linarith [hneg _ hmem]
  · intro hstab μ hμ
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hμ
    rcases hμ with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> linarith

theorem pinned_phaseBlock_roots_lt_zero_iff {p N : ℕ} (hN : 2 ≤ N) {K F : ℝ} (hF : 0 < F) :
    (∀ μ ∈ (pinnedPhaseBlock p N K F).charpoly.roots, μ < 0) ↔ -(p : ℝ) * K < F := by
  have hN_pos : 0 < N := by omega
  have hN1_ne : N - 1 ≠ 0 := by omega
  have hP : (Polynomial.X + Polynomial.C F) *
      (Polynomial.X + Polynomial.C (F + (p : ℝ) * K)) ^ (N - 1) ≠ 0 :=
    mul_ne_zero (Polynomial.X_add_C_ne_zero F) (pow_ne_zero _ (Polynomial.X_add_C_ne_zero _))
  rw [charpoly_pinnedPhaseBlock p hN_pos K F, Polynomial.roots_mul hP,
    Polynomial.roots_X_add_C, Polynomial.roots_pow, Polynomial.roots_X_add_C,
    Multiset.nsmul_singleton]
  constructor
  · intro hneg
    have hmem : -(F + (p : ℝ) * K) ∈ {-F} + Multiset.replicate (N - 1) (-(F + (p : ℝ) * K)) := by
      simp [Multiset.mem_replicate, hN1_ne]
    linarith [hneg _ hmem]
  · intro hstab μ hμ
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hμ
    rcases hμ with rfl | ⟨_, rfl⟩ <;> linarith

/-- **Zero-eigenvalue bifurcation of the pinned state** along `F = -(p : ℝ) * K`. -/
theorem pinned_zero_bifurcation (p : ℕ) {N : ℕ} (hN : 2 ≤ N) {K F : ℝ} (hF : 0 < F) :
    (F = -(p : ℝ) * K →
      (pinnedJacobian p N K F).charpoly.roots.count 0 = p + (N - 1)) ∧
    (-(p : ℝ) * K < F →
      (pinnedJacobian p N K F).charpoly.roots.count 0 = p ∧
        ∀ μ ∈ (pinnedJacobian p N K F).charpoly.roots, μ ≤ 0) ∧
    (F < -(p : ℝ) * K →
      -(F + (p : ℝ) * K) ∈ (pinnedJacobian p N K F).charpoly.roots ∧
        0 < -(F + (p : ℝ) * K)) := by
  have hN_pos : 0 < N := by omega
  have hN1_ne : N - 1 ≠ 0 := by omega
  have hF_ne : F ≠ 0 := hF.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro hcrit
    have hz : -(F + (p : ℝ) * K) = 0 := by linarith
    rw [roots_charpoly_pinnedJacobian p hN_pos K F, hz]
    simp [Multiset.count_add, Multiset.count_replicate, hF_ne]
  · intro hstab
    have hFK0 : -(↑p * K) + -F ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · rw [roots_charpoly_pinnedJacobian p hN_pos K F]
      simp [Multiset.count_add, Multiset.count_replicate, hF_ne, hFK0]
    · intro μ hμ
      rw [roots_charpoly_pinnedJacobian p hN_pos K F] at hμ
      simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hμ
      rcases hμ with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩ <;> linarith
  · intro hunstab
    refine ⟨?_, by linarith⟩
    rw [roots_charpoly_pinnedJacobian p hN_pos K F]
    simp [Multiset.mem_replicate, hN1_ne]

/-- **Pinned state linear stability (`table2`)**: for `2 ≤ N` and `0 < F`, all Jacobian
eigenvalues are nonpositive with `0` having exact multiplicity `p` (from the `p` spatial shifts)
iff `-(p : ℝ) * K < F`. -/
theorem pinned_stability_iff (p : ℕ) {N : ℕ} (hN : 2 ≤ N) {K F : ℝ} (hF : 0 < F) :
    ((pinnedJacobian p N K F).charpoly.roots.count 0 = p ∧
        ∀ μ ∈ (pinnedJacobian p N K F).charpoly.roots, μ ≤ 0) ↔
      -(p : ℝ) * K < F := by
  have hN_pos : 0 < N := by omega
  have hN1_ne : N - 1 ≠ 0 := by omega
  constructor
  · rintro ⟨hcnt, hle⟩
    have hmem : -(F + (p : ℝ) * K) ∈ (pinnedJacobian p N K F).charpoly.roots := by
      rw [roots_charpoly_pinnedJacobian p hN_pos K F]
      simp [Multiset.mem_replicate, hN1_ne]
    have hle0 := hle _ hmem
    by_contra hnot
    have hcrit : F = -(p : ℝ) * K := by linarith
    have hcnt' := (pinned_zero_bifurcation p hN hF).1 hcrit
    omega
  · exact (pinned_zero_bifurcation p hN hF).2.1

/-! #### Explicit 1D, 2D, and 3D pinned-state corollaries (`Eqs. (7)–(12), (25)–(27)`) -/

theorem roots_charpoly_pinnedJacobian_1D {N : ℕ} (hN : 0 < N) (K F : ℝ) :
    (pinnedJacobian 1 N K F).charpoly.roots =
      {0} + Multiset.replicate (N - 1) (-1) + {-F} + Multiset.replicate (N - 1) (-(F + K)) := by
  simpa using roots_charpoly_pinnedJacobian 1 hN K F

theorem pinned_stability_iff_1D {N : ℕ} (hN : 2 ≤ N) {K F : ℝ} (hF : 0 < F) :
    (∀ μ ∈ (pinnedPhaseBlock 1 N K F).charpoly.roots, μ < 0) ↔ -K < F := by
  simpa using pinned_phaseBlock_roots_lt_zero_iff (p := 1) hN hF

theorem roots_charpoly_pinnedJacobian_2D {N : ℕ} (hN : 0 < N) (K F : ℝ) :
    (pinnedJacobian 2 N K F).charpoly.roots =
      Multiset.replicate 2 0 + Multiset.replicate (2 * N - 2) (-1) +
        {-F} + Multiset.replicate (N - 1) (-(F + 2 * K)) := by
  have hmul : 2 * (N - 1) = 2 * N - 2 := by omega
  simpa [hmul] using roots_charpoly_pinnedJacobian 2 hN K F

theorem pinned_stability_iff_2D {N : ℕ} (hN : 2 ≤ N) {K F : ℝ} (hF : 0 < F) :
    (∀ μ ∈ (pinnedPhaseBlock 2 N K F).charpoly.roots, μ < 0) ↔ -2 * K < F := by
  simpa [neg_mul] using pinned_phaseBlock_roots_lt_zero_iff (p := 2) hN hF

theorem roots_charpoly_pinnedJacobian_3D {N : ℕ} (hN : 0 < N) (K F : ℝ) :
    (pinnedJacobian 3 N K F).charpoly.roots =
      Multiset.replicate 3 0 + Multiset.replicate (3 * N - 3) (-1) +
        {-F} + Multiset.replicate (N - 1) (-(F + 3 * K)) := by
  have hmul : 3 * (N - 1) = 3 * N - 3 := by omega
  simpa [hmul] using roots_charpoly_pinnedJacobian 3 hN K F

theorem pinned_stability_iff_3D {N : ℕ} (hN : 2 ≤ N) {K F : ℝ} (hF : 0 < F) :
    (∀ μ ∈ (pinnedPhaseBlock 3 N K F).charpoly.roots, μ < 0) ↔ -3 * K < F := by
  simpa [neg_mul] using pinned_phaseBlock_roots_lt_zero_iff (p := 3) hN hF

/-- Root multiset of the $p$-fold spatial block `(spatialBlockDiag p N (pinnedSpatialBlock N))`
for `N > 0`: `0` (mult `p`) and `-1` (mult `p * (N - 1)`). -/
theorem roots_charpoly_spatialBlockDiag_pinned (p : ℕ) {N : ℕ} (hN : 0 < N) :
    (spatialBlockDiag p N (pinnedSpatialBlock N)).charpoly.roots =
      Multiset.replicate p 0 + Multiset.replicate (p * (N - 1)) (-1) := by
  have hx : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hx1 : ((Polynomial.X + 1 : ℝ[X]) ^ (N - 1)) ≠ 0 :=
    pow_ne_zero _ (by simpa only [← map_one Polynomial.C] using Polynomial.X_add_C_ne_zero (1 : ℝ))
  have hroots_one : (Polynomial.X + 1 : ℝ[X]).roots = {-1} := by
    simpa only [← map_one Polynomial.C] using Polynomial.roots_X_add_C (1 : ℝ)
  rw [charpoly_spatialBlockDiag, charpoly_pinnedSpatialBlock hN, Polynomial.roots_pow,
    Polynomial.roots_mul (mul_ne_zero hx hx1), Polynomial.roots_X, Polynomial.roots_pow,
    hroots_one, smul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton,
    Multiset.nsmul_replicate]

end Papers.arxiv_2411_17336

end
