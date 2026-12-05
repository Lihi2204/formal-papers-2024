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

public import Papers.arxiv_2411_17336.BlockSpectra
public import Papers.arxiv_2411_17336.PinnedAnalysis
public import Papers.arxiv_2411_17336.SyncDotsEquilibrium

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Block

/-!
# Sync-Dots Jacobian and Exact Partial Derivative Verification

This module defines the block-structured $(p + 1)(2m) \times (p + 1)(2m)$ Jacobian matrix
`syncDotsJacobian` at the equal-cluster one-axis sync-dots equilibrium
`syncDotsOneAxisConfig p m C Δ₀` and proves that every entry equals the exact partial derivative
(`HasDerivAt`) of `normPeriodicSpatialRHS` and `normPeriodicPhaseRHS` along the coordinate
perturbations `perturbSpatial` and `perturbPhase`.

## Main declarations

- `Papers.arxiv_2411_17336.perturbSpatial`, `perturbPhase`: single-coordinate perturbations.
- `Papers.arxiv_2411_17336.syncDotsDecoupledSpatialBlock`, `syncDotsThetaClusterBlock`,
  `syncDotsSpatialBlock`, `syncDotsCouplingXTheta`, `syncDotsCouplingThetaX`,
  `syncDotsPhaseBlock`, `syncDotsJacobian`: exact block-matrix representation of the Jacobian.
- `Papers.arxiv_2411_17336.hasDerivAt_normPeriodicSpatialRHS_perturbSpatial`,
  `hasDerivAt_normPeriodicSpatialRHS_perturbPhase`,
  `hasDerivAt_normPeriodicPhaseRHS_perturbSpatial`,
  `hasDerivAt_normPeriodicPhaseRHS_perturbPhase`: `HasDerivAt` verification of all four blocks.

## Source correspondence

- `main-v2.tex` Section IV.A.3 (2D sync dots Jacobian) and Section IV.B.3 (3D sync dots Jacobian).

## Formalization Notes

None in this module; see `ErrataCounterexamples.lean` and `SyncDotsStability.lean` for the
$-1 < K < 0$ transverse stability boundary.
-/

public section

namespace Papers.arxiv_2411_17336

open Matrix

/-- Perturb spatial coordinate `(k, e)` of `x` by `t`. -/
def perturbSpatial {N p : ℕ} (x : Fin N → Fin p → ℝ) (k : Fin N) (e : Fin p)
    (t : ℝ) : Fin N → Fin p → ℝ :=
  Function.update x k (Function.update (x k) e (x k e + t))

theorem perturbSpatial_def {N p : ℕ} (x : Fin N → Fin p → ℝ) (k : Fin N) (e : Fin p)
    (t : ℝ) :
    perturbSpatial x k e t = Function.update x k (Function.update (x k) e (x k e + t)) := by
  unfold perturbSpatial; rfl

@[simp]
theorem perturbSpatial_apply {N p : ℕ} (x : Fin N → Fin p → ℝ) (k : Fin N) (e : Fin p)
    (t : ℝ) (j : Fin N) (d : Fin p) :
    perturbSpatial x k e t j d = if j = k ∧ d = e then x k e + t else x j d := by
  rw [perturbSpatial_def]
  by_cases hj : j = k
  · subst hj
    by_cases hd : d = e <;> simp [hd]
  · simp [hj]

/-- Perturb phase coordinate `k` of `θ` by `t`. -/
def perturbPhase {N : ℕ} (θ : Fin N → ℝ) (k : Fin N) (t : ℝ) : Fin N → ℝ :=
  Function.update θ k (θ k + t)

theorem perturbPhase_def {N : ℕ} (θ : Fin N → ℝ) (k : Fin N) (t : ℝ) :
    perturbPhase θ k t = Function.update θ k (θ k + t) := by
  unfold perturbPhase; rfl

@[simp]
theorem perturbPhase_apply {N : ℕ} (θ : Fin N → ℝ) (k : Fin N) (t : ℝ) (j : Fin N) :
    perturbPhase θ k t j = if j = k then θ k + t else θ j := by
  rw [perturbPhase_def]
  by_cases hj : j = k <;> simp [hj]

/-- Single-cluster $m \times m$ spatial Jacobian block with diagonal `-(m - 1) / (2m)` and
off-diagonal `1 / (2m)`. -/
noncomputable def syncDotsDecoupledSpatialBlock (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  uniformCouplingMatrix m (-(((m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ))) (((m + m : ℕ) : ℝ)⁻¹)

theorem syncDotsDecoupledSpatialBlock_def (m : ℕ) :
    syncDotsDecoupledSpatialBlock m =
      uniformCouplingMatrix m (-(((m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)))
        (((m + m : ℕ) : ℝ)⁻¹) := by
  unfold syncDotsDecoupledSpatialBlock; rfl

@[simp]
theorem syncDotsDecoupledSpatialBlock_apply (m : ℕ) (i j : Fin m) :
    syncDotsDecoupledSpatialBlock m i j =
      if i = j then -(((m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)) else ((m + m : ℕ) : ℝ)⁻¹ :=
  uniformCouplingMatrix_apply _ _ _ i j

/-- Single-cluster $m \times m$ phase Jacobian block at `syncDotsOneAxisConfig`. -/
noncomputable def syncDotsThetaClusterBlock (p m : ℕ) (K F : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  uniformCouplingMatrix m
    (-(F / Real.sqrt 2) - (p : ℝ) * K * (((m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)))
    ((p : ℝ) * K / ((m + m : ℕ) : ℝ))

theorem syncDotsThetaClusterBlock_def (p m : ℕ) (K F : ℝ) :
    syncDotsThetaClusterBlock p m K F =
      uniformCouplingMatrix m
        (-(F / Real.sqrt 2) - (p : ℝ) * K * (((m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ)))
        ((p : ℝ) * K / ((m + m : ℕ) : ℝ)) := by
  unfold syncDotsThetaClusterBlock; rfl

@[simp]
theorem syncDotsThetaClusterBlock_apply (p m : ℕ) (K F : ℝ) (i j : Fin m) :
    syncDotsThetaClusterBlock p m K F i j =
      if i = j then -(F / Real.sqrt 2) - (p : ℝ) * K * (((m - 1 : ℕ) : ℝ) / ((m + m : ℕ) : ℝ))
      else (p : ℝ) * K / ((m + m : ℕ) : ℝ) :=
  uniformCouplingMatrix_apply _ _ _ i j

/-- Two-cluster $(2m) \times (2m)$ spatial Jacobian block along each spatial coordinate. -/
noncomputable def syncDotsSpatialBlock (m : ℕ) : Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (syncDotsDecoupledSpatialBlock m) 0 0 (syncDotsDecoupledSpatialBlock m))

/-- Two-cluster $(2m) \times (2m)$ cross-coupling block $\partial \dot{x}_0 / \partial \theta$. -/
noncomputable def syncDotsCouplingXTheta (m : ℕ) (Δ₀ : ℝ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  let s : ℝ := Real.sin Δ₀
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((s / 2) • (1 : Matrix (Fin m) (Fin m) ℝ))
      ((-(s / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
      ((-(s / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
      ((s / 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))

/-- Two-cluster $(2m) \times (2m)$ cross-coupling block $\partial \dot{\theta} / \partial x_0$. -/
noncomputable def syncDotsCouplingThetaX (m : ℕ) (K Δ₀ : ℝ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  let ks : ℝ := K * Real.sin Δ₀
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((ks / 2) • (1 : Matrix (Fin m) (Fin m) ℝ))
      ((-(ks / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
      ((-(ks / ((m + m : ℕ) : ℝ))) • Matrix.allOnes (Fin m) (Fin m) ℝ)
      ((ks / 2) • (1 : Matrix (Fin m) (Fin m) ℝ)))

/-- Two-cluster $(2m) \times (2m)$ phase Jacobian block
$\partial \dot{\theta} / \partial \theta$. -/
noncomputable def syncDotsPhaseBlock (p m : ℕ) (K F : ℝ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (syncDotsThetaClusterBlock p m K F) 0 0
      (syncDotsThetaClusterBlock p m K F))

/-- Full $(p + 1)(2m) \times (p + 1)(2m)$ Jacobian matrix at `syncDotsOneAxisConfig p m C Δ₀`,
indexed by `(Fin p × Fin (m + m)) ⊕ Fin (m + m)`. -/
noncomputable def syncDotsJacobian (p m : ℕ) (K F Δ₀ : ℝ) :
    Matrix ((Fin p × Fin (m + m)) ⊕ Fin (m + m))
      ((Fin p × Fin (m + m)) ⊕ Fin (m + m)) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun (di ek : Fin p × Fin (m + m)) ↦
      if di.1 = ek.1 then syncDotsSpatialBlock m di.2 ek.2 else 0)
    (Matrix.of fun (di : Fin p × Fin (m + m)) (k : Fin (m + m)) ↦
      if (di.1 : ℕ) = 0 then syncDotsCouplingXTheta m Δ₀ di.2 k else 0)
    (Matrix.of fun (i : Fin (m + m)) (ek : Fin p × Fin (m + m)) ↦
      if (ek.1 : ℕ) = 0 then syncDotsCouplingThetaX m K Δ₀ i ek.2 else 0)
    (syncDotsPhaseBlock p m K F)

theorem syncDotsJacobian_def (p m : ℕ) (K F Δ₀ : ℝ) :
    syncDotsJacobian p m K F Δ₀ =
      Matrix.fromBlocks
        (Matrix.of fun (di ek : Fin p × Fin (m + m)) ↦
          if di.1 = ek.1 then syncDotsSpatialBlock m di.2 ek.2 else 0)
        (Matrix.of fun (di : Fin p × Fin (m + m)) (k : Fin (m + m)) ↦
          if (di.1 : ℕ) = 0 then syncDotsCouplingXTheta m Δ₀ di.2 k else 0)
        (Matrix.of fun (i : Fin (m + m)) (ek : Fin p × Fin (m + m)) ↦
          if (ek.1 : ℕ) = 0 then syncDotsCouplingThetaX m K Δ₀ i ek.2 else 0)
        (syncDotsPhaseBlock p m K F) := by
  unfold syncDotsJacobian; rfl

theorem syncDotsSpatialBlock_eq (m : ℕ) (x y : Fin m ⊕ Fin m) :
    syncDotsSpatialBlock m (finSumFinEquiv x) (finSumFinEquiv y) =
      match x, y with
      | Sum.inl i, Sum.inl k => syncDotsDecoupledSpatialBlock m i k
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr i, Sum.inr k => syncDotsDecoupledSpatialBlock m i k := by
  unfold syncDotsSpatialBlock
  cases x <;> cases y <;> simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

theorem syncDotsCouplingXTheta_eq (m : ℕ) (Δ₀ : ℝ) (x y : Fin m ⊕ Fin m) :
    syncDotsCouplingXTheta m Δ₀ (finSumFinEquiv x) (finSumFinEquiv y) =
      match x, y with
      | Sum.inl i, Sum.inl k => if i = k then Real.sin Δ₀ / 2 else 0
      | Sum.inl _, Sum.inr _ => -(Real.sin Δ₀ / ((m + m : ℕ) : ℝ))
      | Sum.inr _, Sum.inl _ => -(Real.sin Δ₀ / ((m + m : ℕ) : ℝ))
      | Sum.inr i, Sum.inr k => if i = k then Real.sin Δ₀ / 2 else 0 := by
  unfold syncDotsCouplingXTheta
  cases x <;> cases y <;> simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
    Matrix.allOnes_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem syncDotsCouplingThetaX_eq (m : ℕ) (K Δ₀ : ℝ) (x y : Fin m ⊕ Fin m) :
    syncDotsCouplingThetaX m K Δ₀ (finSumFinEquiv x) (finSumFinEquiv y) =
      match x, y with
      | Sum.inl i, Sum.inl k => if i = k then K * Real.sin Δ₀ / 2 else 0
      | Sum.inl _, Sum.inr _ => -(K * Real.sin Δ₀ / ((m + m : ℕ) : ℝ))
      | Sum.inr _, Sum.inl _ => -(K * Real.sin Δ₀ / ((m + m : ℕ) : ℝ))
      | Sum.inr i, Sum.inr k => if i = k then K * Real.sin Δ₀ / 2 else 0 := by
  unfold syncDotsCouplingThetaX
  cases x <;> cases y <;> simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply,
    Matrix.allOnes_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem syncDotsPhaseBlock_eq (p m : ℕ) (K F : ℝ) (x y : Fin m ⊕ Fin m) :
    syncDotsPhaseBlock p m K F (finSumFinEquiv x) (finSumFinEquiv y) =
      match x, y with
      | Sum.inl i, Sum.inl k => syncDotsThetaClusterBlock p m K F i k
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr _, Sum.inl _ => 0
      | Sum.inr i, Sum.inr k => syncDotsThetaClusterBlock p m K F i k := by
  unfold syncDotsPhaseBlock
  cases x <;> cases y <;> simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

private lemma cos_pi_div_two_sub : Real.cos (Real.pi / 4 - -(Real.pi / 4)) = 0 := by
  have h : Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 := by ring
  rw [h, Real.cos_pi_div_two]

private lemma cos_neg_pi_div_two_sub : Real.cos (-(Real.pi / 4) - Real.pi / 4) = 0 := by
  have h : -(Real.pi / 4) - Real.pi / 4 = -(Real.pi / 2) := by ring
  rw [h, Real.cos_neg, Real.cos_pi_div_two]

private lemma sin_pi_div_two_sub : Real.sin (Real.pi / 4 - -(Real.pi / 4)) = 1 := by
  have h : Real.pi / 4 - -(Real.pi / 4) = Real.pi / 2 := by ring
  rw [h, Real.sin_pi_div_two]

private lemma sin_neg_pi_div_two_sub : Real.sin (-(Real.pi / 4) - Real.pi / 4) = -1 := by
  have h : -(Real.pi / 4) - Real.pi / 4 = -(Real.pi / 2) := by ring
  rw [h, Real.sin_neg, Real.sin_pi_div_two]

private lemma cos_pi_div_four_eq : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
  rw [Real.cos_pi_div_four]
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hsqrt]
  norm_num [Real.sq_sqrt]

private lemma hasDerivAt_ite_shift (c : ℝ) (p : Bool) :
    HasDerivAt (fun t : ℝ ↦ if p then c + t else c) (if p then 1 else 0) 0 := by
  cases p
  · simpa using hasDerivAt_const (0 : ℝ) c
  · simpa using (hasDerivAt_id (0 : ℝ)).const_add c

private lemma hasDerivAt_sin_shift_diff {N : ℕ} (u : Fin N → ℝ) (i k j : Fin N) :
    HasDerivAt
      (fun t : ℝ ↦ Real.sin ((if j = k then u k + t else u j) -
        (if i = k then u k + t else u i)))
      (Real.cos (u j - u i) * ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := by
  have hj := hasDerivAt_ite_shift (u j) (decide (j = k))
  have hi := hasDerivAt_ite_shift (u i) (decide (i = k))
  have hsub : HasDerivAt
      (fun t : ℝ ↦ (if j = k then u k + t else u j) - (if i = k then u k + t else u i))
      ((if j = k then 1 else 0) - (if i = k then 1 else 0)) 0 := by
    convert hj.fun_sub hi using 1
    · ext t; by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik]
    · by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik]
  convert hsub.sin using 1
  by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik]

private lemma hasDerivAt_cos_shift_diff {N : ℕ} (u : Fin N → ℝ) (i k j : Fin N) :
    HasDerivAt
      (fun t : ℝ ↦ Real.cos ((if j = k then u k + t else u j) -
        (if i = k then u k + t else u i)))
      (-Real.sin (u j - u i) * ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := by
  have hj := hasDerivAt_ite_shift (u j) (decide (j = k))
  have hi := hasDerivAt_ite_shift (u i) (decide (i = k))
  have hsub : HasDerivAt
      (fun t : ℝ ↦ (if j = k then u k + t else u j) - (if i = k then u k + t else u i))
      ((if j = k then 1 else 0) - (if i = k then 1 else 0)) 0 := by
    convert hj.fun_sub hi using 1
    · ext t; by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik]
    · by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik]
  convert hsub.cos using 1
  by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik]

private lemma hasDerivAt_sum_cos_perturbSpatial {N p : ℕ} (x : Fin N → Fin p → ℝ)
    (i k j : Fin N) (e : Fin p) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ d : Fin p,
        Real.cos (perturbSpatial x k e t j d - perturbSpatial x k e t i d))
      (-Real.sin (x j e - x i e) * ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := by
  have hterm : ∀ d : Fin p, HasDerivAt
      (fun t : ℝ ↦ Real.cos (perturbSpatial x k e t j d - perturbSpatial x k e t i d))
      (if d = e then
        -Real.sin (x j e - x i e) * ((if j = k then 1 else 0) - (if i = k then 1 else 0))
       else 0) 0 := fun d ↦ by
    by_cases hde : d = e
    · subst hde
      convert hasDerivAt_cos_shift_diff (fun a ↦ x a d) i k j using 1
      · ext t; simp [perturbSpatial_apply]
      · simp
    · simp only [perturbSpatial_apply, hde, and_false, ↓reduceIte]
      exact hasDerivAt_const 0 _
  have hsum :
      HasDerivAt
        (fun t : ℝ ↦ ∑ d : Fin p,
          Real.cos (perturbSpatial x k e t j d - perturbSpatial x k e t i d))
        (if d_match : True then
          -Real.sin (x j e - x i e) * ((if j = k then 1 else 0) - (if i = k then 1 else 0))
         else 0) 0 := by
    have h0 := HasDerivAt.sum (u := Finset.univ) fun d (_ : d ∈ Finset.univ) ↦ hterm d
    convert h0 using 1
    · ext t; simp
    · simp
  simpa using hsum

private lemma sum_mul_indicator_sub {N : ℕ} (g : Fin N → ℝ) (i k : Fin N) :
    (∑ j : Fin N, g j * ((if j = k then (1 : ℝ) else 0) - (if i = k then 1 else 0))) =
      g k - (if i = k then ∑ j : Fin N, g j else 0) := by
  have h1 : ∀ j : Fin N,
      g j * ((if j = k then (1 : ℝ) else 0) - (if i = k then 1 else 0)) =
        (if j = k then g k else 0) - (if i = k then g j else 0) := fun j ↦ by
    by_cases hjk : j = k <;> by_cases hik : i = k <;> simp [hjk, hik]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hik : i = k <;> simp [hik]

private lemma oneAxis_fst_inl (p m : ℕ) (C : Fin p → ℝ) (Δ₀ : ℝ) (i : Fin m) (d : Fin p) :
    (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv (Sum.inl i)) d = C d := by
  simp only [syncDotsOneAxisConfig_fst, finSumFinEquiv_apply_left, syncDotsPos_castAdd]

private lemma oneAxis_fst_inr (p m : ℕ) (C : Fin p → ℝ) (Δ₀ : ℝ) (i : Fin m) (d : Fin p) :
    (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv (Sum.inr i)) d =
      C d + oneAxisDelta p Δ₀ d := by
  simp only [syncDotsOneAxisConfig_fst, finSumFinEquiv_apply_right, syncDotsPos_natAdd]

private lemma oneAxis_snd_inl (p m : ℕ) (C : Fin p → ℝ) (Δ₀ : ℝ) (i : Fin m) :
    (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv (Sum.inl i)) = -(Real.pi / 4) := by
  simp only [syncDotsOneAxisConfig_snd, finSumFinEquiv_apply_left, syncDotsPhase_castAdd]

private lemma oneAxis_snd_inr (p m : ℕ) (C : Fin p → ℝ) (Δ₀ : ℝ) (i : Fin m) :
    (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv (Sum.inr i)) = Real.pi / 4 := by
  simp only [syncDotsOneAxisConfig_snd, finSumFinEquiv_apply_right, syncDotsPhase_natAdd]

private lemma oneAxis_sum_cos_prod {p m : ℕ} (C : Fin p → ℝ) (Δ₀ : ℝ) (xi : Fin m ⊕ Fin m)
    (d : Fin p) :
    (∑ j : Fin (m + m),
      Real.cos ((syncDotsOneAxisConfig p m C Δ₀).1 j d -
          (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) d) *
        Real.cos ((syncDotsOneAxisConfig p m C Δ₀).2 j -
          (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi))) = (m : ℝ) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  rcases xi with i₀ | i₀
  · simp only [oneAxis_fst_inl, oneAxis_snd_inl, oneAxis_snd_inr, sub_self, Real.cos_zero,
      mul_one, cos_pi_div_two_sub, mul_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_zero]
  · simp only [oneAxis_fst_inr, oneAxis_snd_inl, oneAxis_snd_inr, sub_self, Real.cos_zero,
      mul_one, cos_neg_pi_div_two_sub, mul_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, zero_add]

private lemma oneAxis_sum_neg_sin {p m : ℕ} (C : Fin p → ℝ) (Δ₀ : ℝ) (xi : Fin m ⊕ Fin m)
    {d : Fin p} (hd0 : (d : ℕ) = 0) :
    (∑ j : Fin (m + m),
      -Real.sin ((syncDotsOneAxisConfig p m C Δ₀).1 j d -
          (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) d) *
        Real.sin ((syncDotsOneAxisConfig p m C Δ₀).2 j -
          (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi))) = -(m : ℝ) * Real.sin Δ₀ := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  rcases xi with i₀ | i₀
  · simp only [oneAxis_fst_inl, oneAxis_fst_inr, oneAxis_snd_inl, oneAxis_snd_inr,
      oneAxisDelta_apply, hd0, ↓reduceIte, sub_self, Real.sin_zero, neg_zero, zero_mul,
      Finset.sum_const_zero, add_sub_cancel_left, sin_pi_div_two_sub, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
    ring
  · simp only [oneAxis_fst_inl, oneAxis_fst_inr, oneAxis_snd_inl, oneAxis_snd_inr,
      oneAxisDelta_apply, hd0, ↓reduceIte, sub_add_cancel_left, Real.sin_neg,
      sin_neg_pi_div_two_sub, neg_neg, sub_self, Real.sin_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private lemma oneAxis_sum_cos_phase {p m : ℕ} (C : Fin p → ℝ) (Δ₀ : ℝ) (xi : Fin m ⊕ Fin m) :
    (∑ j : Fin (m + m),
      Real.cos ((syncDotsOneAxisConfig p m C Δ₀).2 j -
          (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi)) *
        ∑ d : Fin p, Real.cos ((syncDotsOneAxisConfig p m C Δ₀).1 j d -
          (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) d)) = (m : ℝ) * (p : ℝ) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  rcases xi with i₀ | i₀
  · simp only [oneAxis_fst_inl, oneAxis_snd_inl, oneAxis_snd_inr, sub_self, Real.cos_zero,
      cos_pi_div_two_sub, zero_mul, Finset.sum_const_zero, add_zero, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [oneAxis_fst_inr, oneAxis_snd_inl, oneAxis_snd_inr, sub_self, Real.cos_zero,
      cos_neg_pi_div_two_sub, zero_mul, Finset.sum_const_zero, zero_add, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Exact `(x_d, x_e)` block of the Jacobian at `syncDotsOneAxisConfig p m C Δ₀`, proved via
`HasDerivAt` along `perturbSpatial`. -/
theorem hasDerivAt_normPeriodicSpatialRHS_perturbSpatial (p m : ℕ) (K F : ℝ)
    (C : Fin p → ℝ) (Δ₀ : ℝ) (i k : Fin (m + m)) (d e : Fin p) :
    HasDerivAt
      (fun t ↦ normPeriodicSpatialRHS
        (perturbSpatial (syncDotsOneAxisConfig p m C Δ₀).1 k e t)
        (syncDotsOneAxisConfig p m C Δ₀).2 i d)
      (syncDotsJacobian p m K F Δ₀ (Sum.inl (d, i)) (Sum.inl (e, k))) 0 := by
  set x := (syncDotsOneAxisConfig p m C Δ₀).1
  set θ := (syncDotsOneAxisConfig p m C Δ₀).2
  simp only [syncDotsJacobian, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
  by_cases hde : d = e
  · subst hde
    simp only [↓reduceIte]
    have hterm : ∀ j : Fin (m + m), HasDerivAt
        (fun t ↦ Real.sin (perturbSpatial x k d t j d - perturbSpatial x k d t i d) *
          Real.cos (θ j - θ i))
        (Real.cos (x j d - x i d) * Real.cos (θ j - θ i) *
          ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := fun j ↦ by
      convert (hasDerivAt_sin_shift_diff (fun a ↦ x a d) i k j).mul_const
        (Real.cos (θ j - θ i)) using 1 <;> [ext t; ring]
      simp [perturbSpatial_apply]
    have hsum : HasDerivAt (fun t ↦ normPeriodicSpatialRHS (perturbSpatial x k d t) θ i d)
        (((m + m : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + m),
          Real.cos (x j d - x i d) * Real.cos (θ j - θ i) *
            ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := by
      simpa only [normPeriodicSpatialRHS_def, Finset.sum_apply] using
        (HasDerivAt.sum (u := Finset.univ) fun (j : Fin (m + m)) _ ↦ hterm j).const_mul
          (((m + m : ℕ) : ℝ)⁻¹)
    convert hsum using 1
    rw [sum_mul_indicator_sub]
    obtain ⟨xi, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨xk, rfl⟩ := finSumFinEquiv.surjective k
    rw [oneAxis_sum_cos_prod, syncDotsSpatialBlock_eq]
    rcases xi with i₀ | i₀ <;> rcases xk with k₀ | k₀
    · dsimp only [x, θ]
      simp only [oneAxis_fst_inl, oneAxis_snd_inl, sub_self, Real.cos_zero, mul_one,
        finSumFinEquiv.apply_eq_iff_eq, Sum.inl.injEq, syncDotsDecoupledSpatialBlock_apply]
      by_cases hik : i₀ = k₀
      · subst hik; simp only [↓reduceIte]
        have hm_pos : 0 < m := Fin.pos i₀
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [Nat.cast_sub hm_pos, Nat.cast_one]; push_cast; field_simp [hm_ne]; ring
      · simp [hik]
    · dsimp only [x, θ]
      simp only [oneAxis_fst_inr, oneAxis_fst_inl, oneAxis_snd_inr, oneAxis_snd_inl,
        cos_pi_div_two_sub, mul_zero, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte,
        sub_zero]
    · dsimp only [x, θ]
      simp only [oneAxis_fst_inl, oneAxis_fst_inr, oneAxis_snd_inl, oneAxis_snd_inr,
        cos_neg_pi_div_two_sub, mul_zero, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte,
        sub_zero]
    · dsimp only [x, θ]
      simp only [oneAxis_fst_inr, oneAxis_snd_inr, sub_self, Real.cos_zero, mul_one,
        finSumFinEquiv.apply_eq_iff_eq, Sum.inr.injEq, syncDotsDecoupledSpatialBlock_apply]
      by_cases hik : i₀ = k₀
      · subst hik; simp only [↓reduceIte]
        have hm_pos : 0 < m := Fin.pos i₀
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [Nat.cast_sub hm_pos, Nat.cast_one]; push_cast; field_simp [hm_ne]; ring
      · simp [hik]
  · simp only [hde, ↓reduceIte]
    have hconst : (fun t ↦ normPeriodicSpatialRHS (perturbSpatial x k e t) θ i d) =
        fun _ ↦ normPeriodicSpatialRHS x θ i d := by
      ext t
      simp only [normPeriodicSpatialRHS_def, perturbSpatial_apply, hde, and_false, ↓reduceIte]
    rw [hconst]; exact hasDerivAt_const 0 _

/-- Exact `(x_d, θ)` block of the Jacobian at `syncDotsOneAxisConfig p m C Δ₀`, proved via
`HasDerivAt` along `perturbPhase`. -/
theorem hasDerivAt_normPeriodicSpatialRHS_perturbPhase (p m : ℕ) (K F : ℝ)
    (C : Fin p → ℝ) (Δ₀ : ℝ) (i k : Fin (m + m)) (d : Fin p) :
    HasDerivAt
      (fun t ↦ normPeriodicSpatialRHS (syncDotsOneAxisConfig p m C Δ₀).1
        (perturbPhase (syncDotsOneAxisConfig p m C Δ₀).2 k t) i d)
      (syncDotsJacobian p m K F Δ₀ (Sum.inl (d, i)) (Sum.inr k)) 0 := by
  set x := (syncDotsOneAxisConfig p m C Δ₀).1
  set θ := (syncDotsOneAxisConfig p m C Δ₀).2
  simp only [syncDotsJacobian, Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
  have hterm : ∀ j : Fin (m + m),
      HasDerivAt
        (fun t ↦ Real.sin (x j d - x i d) *
          Real.cos (perturbPhase θ k t j - perturbPhase θ k t i))
        ((-Real.sin (x j d - x i d) * Real.sin (θ j - θ i)) *
          ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := fun j ↦ by
    have hc := hasDerivAt_cos_shift_diff θ i k j
    convert hc.const_mul (Real.sin (x j d - x i d)) using 1
    · ext t; simp [perturbPhase_apply]
    · ring
  have hsum : HasDerivAt (fun t ↦ normPeriodicSpatialRHS x (perturbPhase θ k t) i d)
      (((m + m : ℕ) : ℝ)⁻¹ * ∑ j : Fin (m + m),
        (-Real.sin (x j d - x i d) * Real.sin (θ j - θ i)) *
          ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := by
    simpa only [normPeriodicSpatialRHS_def, Finset.sum_apply] using
      (HasDerivAt.sum fun j _ ↦ hterm j).const_mul (((m + m : ℕ) : ℝ)⁻¹)
  convert hsum using 1
  rw [sum_mul_indicator_sub]
  obtain ⟨xi, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨xk, rfl⟩ := finSumFinEquiv.surjective k
  rw [syncDotsCouplingXTheta_eq]
  by_cases hd0 : (d : ℕ) = 0
  · simp only [hd0, ↓reduceIte]
    have hsum_sin :
        (∑ j : Fin (m + m), -Real.sin (x j d - x (finSumFinEquiv xi) d) *
          Real.sin (θ j - θ (finSumFinEquiv xi))) = -(m : ℝ) * Real.sin Δ₀ := by
      simpa only [x, θ] using oneAxis_sum_neg_sin C Δ₀ xi hd0
    rw [hsum_sin]
    rcases xi with i₀ | i₀ <;> rcases xk with k₀ | k₀
    · dsimp only [x, θ]
      simp only [oneAxis_fst_inl, finSumFinEquiv.apply_eq_iff_eq, Sum.inl.injEq, sub_self,
        Real.sin_zero, neg_zero, zero_mul]
      by_cases hik : i₀ = k₀
      · subst hik; simp only [↓reduceIte]
        have hm_pos : 0 < m := Fin.pos i₀
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        push_cast; field_simp [hm_ne]; ring
      · simp [hik]
    · dsimp only [x, θ]
      simp only [oneAxis_fst_inr, oneAxis_fst_inl, oneAxis_snd_inr, oneAxis_snd_inl,
        oneAxisDelta_apply, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, hd0,
        add_sub_cancel_left, sin_pi_div_two_sub]
      ring
    · dsimp only [x, θ]
      simp only [oneAxis_fst_inl, oneAxis_fst_inr, oneAxis_snd_inl, oneAxis_snd_inr,
        oneAxisDelta_apply, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, hd0,
        sub_add_cancel_left, Real.sin_neg, sin_neg_pi_div_two_sub]
      ring
    · dsimp only [x, θ]
      simp only [oneAxis_fst_inr, finSumFinEquiv.apply_eq_iff_eq, Sum.inr.injEq, sub_self,
        Real.sin_zero, neg_zero, zero_mul]
      by_cases hik : i₀ = k₀
      · subst hik; simp only [↓reduceIte]
        have hm_pos : 0 < m := Fin.pos i₀
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        push_cast; field_simp [hm_ne]; ring
      · simp [hik]
  · simp only [hd0, ↓reduceIte]
    have hxconst : ∀ j : Fin (m + m), x j d = C d := fun j ↦ by
      obtain ⟨xj, rfl⟩ := finSumFinEquiv.surjective j
      rcases xj with j₀ | j₀
      · exact oneAxis_fst_inl p m C Δ₀ j₀ d
      · simp only [x, oneAxis_fst_inr, oneAxisDelta_apply, hd0, ↓reduceIte, add_zero]
    simp [hxconst]

/-- Exact `(θ, x_e)` block of the Jacobian at `syncDotsOneAxisConfig p m C Δ₀`, proved via
`HasDerivAt` along `perturbSpatial`. -/
theorem hasDerivAt_normPeriodicPhaseRHS_perturbSpatial (p m : ℕ) (K F : ℝ)
    (C : Fin p → ℝ) (Δ₀ : ℝ) (i k : Fin (m + m)) (e : Fin p) :
    HasDerivAt
      (fun t ↦ normPeriodicPhaseRHS K F
        (perturbSpatial (syncDotsOneAxisConfig p m C Δ₀).1 k e t)
        (syncDotsOneAxisConfig p m C Δ₀).2 i)
      (syncDotsJacobian p m K F Δ₀ (Sum.inr i) (Sum.inl (e, k))) 0 := by
  set x := (syncDotsOneAxisConfig p m C Δ₀).1
  set θ := (syncDotsOneAxisConfig p m C Δ₀).2
  simp only [syncDotsJacobian, Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
  have hterm : ∀ j : Fin (m + m),
      HasDerivAt
        (fun t ↦ Real.sin (θ j - θ i) *
          ∑ d : Fin p, Real.cos (perturbSpatial x k e t j d - perturbSpatial x k e t i d))
        ((-Real.sin (θ j - θ i) * Real.sin (x j e - x i e)) *
          ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := fun j ↦ by
    convert (hasDerivAt_sum_cos_perturbSpatial x i k j e).const_mul (Real.sin (θ j - θ i)) using 1
    ring
  have hfull : HasDerivAt (fun t ↦ normPeriodicPhaseRHS K F (perturbSpatial x k e t) θ i)
      (0 + K / ((m + m : ℕ) : ℝ) * ∑ j : Fin (m + m),
        (-Real.sin (θ j - θ i) * Real.sin (x j e - x i e)) *
          ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := by
    have hsum := (HasDerivAt.sum (u := Finset.univ) fun (j : Fin (m + m)) _ ↦ hterm j).const_mul
      (K / ((m + m : ℕ) : ℝ))
    simpa only [normPeriodicPhaseRHS_def, Finset.sum_apply] using
      (hasDerivAt_const (0 : ℝ) (-F * Real.sin (θ i))).fun_add hsum
  convert hfull using 1
  rw [zero_add, sum_mul_indicator_sub]
  obtain ⟨xi, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨xk, rfl⟩ := finSumFinEquiv.surjective k
  rw [syncDotsCouplingThetaX_eq]
  by_cases he0 : (e : ℕ) = 0
  · simp only [he0, ↓reduceIte]
    have hsum_sin :
        (∑ j : Fin (m + m), -Real.sin (θ j - θ (finSumFinEquiv xi)) *
          Real.sin (x j e - x (finSumFinEquiv xi) e)) = -(m : ℝ) * Real.sin Δ₀ := by
      have hcomm :
          (∑ j : Fin (m + m), -Real.sin (θ j - θ (finSumFinEquiv xi)) *
            Real.sin (x j e - x (finSumFinEquiv xi) e)) =
          ∑ j : Fin (m + m), -Real.sin (x j e - x (finSumFinEquiv xi) e) *
            Real.sin (θ j - θ (finSumFinEquiv xi)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomm]
      simpa only [x, θ] using oneAxis_sum_neg_sin C Δ₀ xi he0
    rw [hsum_sin]
    rcases xi with i₀ | i₀ <;> rcases xk with k₀ | k₀
    · dsimp only [x, θ]
      simp only [oneAxis_snd_inl, finSumFinEquiv.apply_eq_iff_eq, Sum.inl.injEq, sub_self,
        Real.sin_zero, neg_zero, zero_mul]
      by_cases hik : i₀ = k₀
      · subst hik; simp only [↓reduceIte]
        have hm_pos : 0 < m := Fin.pos i₀
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        push_cast; field_simp [hm_ne]; ring
      · simp [hik]
    · dsimp only [x, θ]
      simp only [oneAxis_fst_inr, oneAxis_fst_inl, oneAxis_snd_inr, oneAxis_snd_inl,
        oneAxisDelta_apply, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, he0,
        add_sub_cancel_left, sin_pi_div_two_sub]
      ring
    · dsimp only [x, θ]
      simp only [oneAxis_fst_inl, oneAxis_fst_inr, oneAxis_snd_inl, oneAxis_snd_inr,
        oneAxisDelta_apply, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, he0,
        sub_add_cancel_left, Real.sin_neg, sin_neg_pi_div_two_sub]
      ring
    · dsimp only [x, θ]
      simp only [oneAxis_snd_inr, finSumFinEquiv.apply_eq_iff_eq, Sum.inr.injEq, sub_self,
        Real.sin_zero, neg_zero, zero_mul]
      by_cases hik : i₀ = k₀
      · subst hik; simp only [↓reduceIte]
        have hm_pos : 0 < m := Fin.pos i₀
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        push_cast; field_simp [hm_ne]; ring
      · simp [hik]
  · simp only [he0, ↓reduceIte]
    have hxconst : ∀ j : Fin (m + m), x j e = C e := fun j ↦ by
      obtain ⟨xj, rfl⟩ := finSumFinEquiv.surjective j
      rcases xj with j₀ | j₀
      · exact oneAxis_fst_inl p m C Δ₀ j₀ e
      · simp only [x, oneAxis_fst_inr, oneAxisDelta_apply, he0, ↓reduceIte, add_zero]
    simp [hxconst]

/-- Exact `(θ, θ)` block of the Jacobian at `syncDotsOneAxisConfig p m C Δ₀`, proved via
`HasDerivAt` along `perturbPhase`. -/
theorem hasDerivAt_normPeriodicPhaseRHS_perturbPhase (p m : ℕ) (K F : ℝ)
    (C : Fin p → ℝ) (Δ₀ : ℝ) (i k : Fin (m + m)) :
    HasDerivAt
      (fun t ↦ normPeriodicPhaseRHS K F (syncDotsOneAxisConfig p m C Δ₀).1
        (perturbPhase (syncDotsOneAxisConfig p m C Δ₀).2 k t) i)
      (syncDotsJacobian p m K F Δ₀ (Sum.inr i) (Sum.inr k)) 0 := by
  set x := (syncDotsOneAxisConfig p m C Δ₀).1
  set θ := (syncDotsOneAxisConfig p m C Δ₀).2
  simp only [syncDotsJacobian, Matrix.fromBlocks_apply₂₂]
  have hforce : HasDerivAt (fun t ↦ -F * Real.sin (perturbPhase θ k t i))
      (if i = k then -F * Real.cos (θ i) else 0) 0 := by
    by_cases hik : i = k
    · subst hik
      have hs := ((hasDerivAt_id (0 : ℝ)).const_add (θ i)).sin.const_mul (-F)
      convert hs using 1 <;> [ext t; simp]
      simp [perturbPhase_apply]
    · simp only [perturbPhase_apply, hik, ↓reduceIte]
      exact hasDerivAt_const 0 _
  have hterm : ∀ j : Fin (m + m),
      HasDerivAt
        (fun t ↦ Real.sin (perturbPhase θ k t j - perturbPhase θ k t i) *
          ∑ d : Fin p, Real.cos (x j d - x i d))
        ((Real.cos (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d)) *
          ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := fun j ↦ by
    have hs := hasDerivAt_sin_shift_diff θ i k j
    convert hs.mul_const (∑ d : Fin p, Real.cos (x j d - x i d)) using 1
    · ext t; simp [perturbPhase_apply]
    · ring
  have hfull : HasDerivAt (fun t ↦ normPeriodicPhaseRHS K F x (perturbPhase θ k t) i)
      ((if i = k then -F * Real.cos (θ i) else 0) +
        K / ((m + m : ℕ) : ℝ) * ∑ j : Fin (m + m),
          (Real.cos (θ j - θ i) * ∑ d : Fin p, Real.cos (x j d - x i d)) *
            ((if j = k then 1 else 0) - (if i = k then 1 else 0))) 0 := by
    simpa only [normPeriodicPhaseRHS_def, Finset.sum_apply] using
      hforce.fun_add
        ((HasDerivAt.sum (u := Finset.univ) fun (j : Fin (m + m)) _ ↦ hterm j).const_mul
          (K / ((m + m : ℕ) : ℝ)))
  convert hfull using 1
  rw [sum_mul_indicator_sub]
  obtain ⟨xi, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨xk, rfl⟩ := finSumFinEquiv.surjective k
  have hsum_cos :
      (∑ j : Fin (m + m), Real.cos (θ j - θ (finSumFinEquiv xi)) *
        ∑ d : Fin p, Real.cos (x j d - x (finSumFinEquiv xi) d)) = (m : ℝ) * (p : ℝ) := by
    simpa only [x, θ] using oneAxis_sum_cos_phase C Δ₀ xi
  rw [hsum_cos, syncDotsPhaseBlock_eq]
  rcases xi with i₀ | i₀ <;> rcases xk with k₀ | k₀
  · dsimp only [x, θ]
    simp only [oneAxis_fst_inl, oneAxis_snd_inl, finSumFinEquiv.apply_eq_iff_eq, Sum.inl.injEq,
      Real.cos_neg, cos_pi_div_four_eq, sub_self, Real.cos_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, syncDotsThetaClusterBlock_apply]
    by_cases hik : i₀ = k₀
    · subst hik; simp only [↓reduceIte]
      have hm_pos : 0 < m := Fin.pos i₀
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [Nat.cast_sub hm_pos, Nat.cast_one]; push_cast; field_simp [hm_ne]; ring
    · simp only [hik, ↓reduceIte, zero_add, sub_zero]; ring
  · dsimp only [x, θ]
    simp only [oneAxis_snd_inr, oneAxis_snd_inl, cos_pi_div_two_sub, zero_mul, mul_zero,
      finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, zero_add, sub_zero]
  · dsimp only [x, θ]
    simp only [oneAxis_snd_inl, oneAxis_snd_inr, cos_neg_pi_div_two_sub, zero_mul, mul_zero,
      finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, zero_add, sub_zero]
  · dsimp only [x, θ]
    simp only [oneAxis_fst_inr, oneAxis_snd_inr, finSumFinEquiv.apply_eq_iff_eq, Sum.inr.injEq,
      cos_pi_div_four_eq, sub_self, Real.cos_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, syncDotsThetaClusterBlock_apply]
    by_cases hik : i₀ = k₀
    · subst hik; simp only [↓reduceIte]
      have hm_pos : 0 < m := Fin.pos i₀
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      rw [Nat.cast_sub hm_pos, Nat.cast_one]; push_cast; field_simp [hm_ne]; ring
    · simp only [hik, ↓reduceIte, zero_add, sub_zero]; ring

/-- Exact identification of `normPeriodicJacobian` at the one-axis sync-dots configuration
`syncDotsOneAxisConfig p m C Δ₀` with `syncDotsJacobian p m K F Δ₀`. -/
theorem normPeriodicJacobian_syncDotsOneAxis (p m : ℕ) (K F : ℝ) (C : Fin p → ℝ) (Δ₀ : ℝ) :
    normPeriodicJacobian p (m + m) K F (syncDotsOneAxisConfig p m C Δ₀).1
        (syncDotsOneAxisConfig p m C Δ₀).2 =
      syncDotsJacobian p m K F Δ₀ := by
  ext a b
  rcases a with ⟨d, i⟩ | i <;> rcases b with ⟨e, k⟩ | k
  · obtain ⟨xi, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨xk, rfl⟩ := finSumFinEquiv.surjective k
    simp only [normPeriodicJacobian_def, syncDotsJacobian, Matrix.fromBlocks_apply₁₁,
      Matrix.of_apply]
    by_cases hde : d = e
    · subst hde
      simp only [↓reduceIte, syncDotsSpatialBlock_eq]
      have hfull := oneAxis_sum_cos_prod C Δ₀ xi d
      have herase :
          (∑ j ∈ Finset.univ.erase (finSumFinEquiv xi),
            Real.cos ((syncDotsOneAxisConfig p m C Δ₀).1 j d -
                (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) d) *
              Real.cos ((syncDotsOneAxisConfig p m C Δ₀).2 j -
                (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi))) = (m : ℝ) - 1 := by
        have hadd := Finset.add_sum_erase Finset.univ
          (fun j ↦ Real.cos ((syncDotsOneAxisConfig p m C Δ₀).1 j d -
              (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) d) *
            Real.cos ((syncDotsOneAxisConfig p m C Δ₀).2 j -
              (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi)))
          (Finset.mem_univ (finSumFinEquiv xi))
        simp only [sub_self, Real.cos_zero, mul_one] at hadd
        linarith
      rw [herase]
      rcases xi with i₀ | i₀ <;> rcases xk with k₀ | k₀
      · simp only [oneAxis_fst_inl, oneAxis_snd_inl, finSumFinEquiv.apply_eq_iff_eq,
          Sum.inl.injEq, sub_self, Real.cos_zero, mul_one, syncDotsDecoupledSpatialBlock_apply]
        by_cases hik : i₀ = k₀
        · subst hik; simp only [↓reduceIte]
          have hm_pos : 0 < m := Fin.pos i₀
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          rw [Nat.cast_sub hm_pos, Nat.cast_one]; push_cast; field_simp [hm_ne]
        · simp [hik]
      · simp only [oneAxis_fst_inr, oneAxis_fst_inl, oneAxis_snd_inr, oneAxis_snd_inl,
          cos_pi_div_two_sub, mul_zero, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte]
      · simp only [oneAxis_fst_inl, oneAxis_fst_inr, oneAxis_snd_inl, oneAxis_snd_inr,
          cos_neg_pi_div_two_sub, mul_zero, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq,
          ↓reduceIte]
      · simp only [oneAxis_fst_inr, oneAxis_snd_inr, finSumFinEquiv.apply_eq_iff_eq,
          Sum.inr.injEq, sub_self, Real.cos_zero, mul_one, syncDotsDecoupledSpatialBlock_apply]
        by_cases hik : i₀ = k₀
        · subst hik; simp only [↓reduceIte]
          have hm_pos : 0 < m := Fin.pos i₀
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          rw [Nat.cast_sub hm_pos, Nat.cast_one]; push_cast; field_simp [hm_ne]
        · simp [hik]
    · simp only [hde, ↓reduceIte]
  · obtain ⟨xi, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨xk, rfl⟩ := finSumFinEquiv.surjective k
    simp only [normPeriodicJacobian_def, syncDotsJacobian, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply, syncDotsCouplingXTheta_eq]
    by_cases hd0 : (d : ℕ) = 0
    · simp only [hd0, ↓reduceIte]
      have hsum_sin :
          (∑ j : Fin (m + m),
            Real.sin ((syncDotsOneAxisConfig p m C Δ₀).1 j d -
                (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) d) *
              Real.sin ((syncDotsOneAxisConfig p m C Δ₀).2 j -
                (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi))) =
            (m : ℝ) * Real.sin Δ₀ := by
        have hneg :
            (∑ j : Fin (m + m),
              -Real.sin ((syncDotsOneAxisConfig p m C Δ₀).1 j d -
                  (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) d) *
                Real.sin ((syncDotsOneAxisConfig p m C Δ₀).2 j -
                  (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi))) =
              -(∑ j : Fin (m + m),
                Real.sin ((syncDotsOneAxisConfig p m C Δ₀).1 j d -
                    (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) d) *
                  Real.sin ((syncDotsOneAxisConfig p m C Δ₀).2 j -
                    (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith [oneAxis_sum_neg_sin C Δ₀ xi hd0]
      rw [hsum_sin]
      rcases xi with i₀ | i₀ <;> rcases xk with k₀ | k₀
      · simp only [oneAxis_fst_inl, oneAxis_snd_inl, finSumFinEquiv.apply_eq_iff_eq,
          Sum.inl.injEq, sub_self, Real.sin_zero, mul_zero]
        by_cases hik : i₀ = k₀
        · subst hik; simp only [↓reduceIte]
          have hm_pos : 0 < m := Fin.pos i₀
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          push_cast; field_simp [hm_ne]; ring
        · simp [hik]
      · simp only [oneAxis_fst_inr, oneAxis_fst_inl, oneAxis_snd_inr, oneAxis_snd_inl,
          oneAxisDelta_apply, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, hd0,
          add_sub_cancel_left, sin_pi_div_two_sub]
        ring
      · simp only [oneAxis_fst_inl, oneAxis_fst_inr, oneAxis_snd_inl, oneAxis_snd_inr,
          oneAxisDelta_apply, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, hd0,
          sub_add_cancel_left, Real.sin_neg, sin_neg_pi_div_two_sub]
        ring
      · simp only [oneAxis_fst_inr, oneAxis_snd_inr, finSumFinEquiv.apply_eq_iff_eq,
          Sum.inr.injEq, sub_self, Real.sin_zero, mul_zero]
        by_cases hik : i₀ = k₀
        · subst hik; simp only [↓reduceIte]
          have hm_pos : 0 < m := Fin.pos i₀
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          push_cast; field_simp [hm_ne]; ring
        · simp [hik]
    · simp only [hd0, ↓reduceIte]
      have hxconst : ∀ j : Fin (m + m),
          (syncDotsOneAxisConfig p m C Δ₀).1 j d = C d := fun j ↦ by
        obtain ⟨xj, rfl⟩ := finSumFinEquiv.surjective j
        rcases xj with j₀ | j₀
        · exact oneAxis_fst_inl p m C Δ₀ j₀ d
        · simp only [oneAxis_fst_inr, oneAxisDelta_apply, hd0, ↓reduceIte, add_zero]
      simp [hxconst]
  · obtain ⟨xi, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨xk, rfl⟩ := finSumFinEquiv.surjective k
    simp only [normPeriodicJacobian_def, syncDotsJacobian, Matrix.fromBlocks_apply₂₁,
      Matrix.of_apply, syncDotsCouplingThetaX_eq]
    by_cases he0 : (e : ℕ) = 0
    · simp only [he0, ↓reduceIte]
      have hsum_sin :
          (∑ j : Fin (m + m),
            Real.sin ((syncDotsOneAxisConfig p m C Δ₀).2 j -
                (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi)) *
              Real.sin ((syncDotsOneAxisConfig p m C Δ₀).1 j e -
                (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) e)) =
            (m : ℝ) * Real.sin Δ₀ := by
        have hneg :
            (∑ j : Fin (m + m),
              -Real.sin ((syncDotsOneAxisConfig p m C Δ₀).1 j e -
                  (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) e) *
                Real.sin ((syncDotsOneAxisConfig p m C Δ₀).2 j -
                  (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi))) =
              -(∑ j : Fin (m + m),
                Real.sin ((syncDotsOneAxisConfig p m C Δ₀).2 j -
                    (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi)) *
                  Real.sin ((syncDotsOneAxisConfig p m C Δ₀).1 j e -
                    (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) e)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith [oneAxis_sum_neg_sin C Δ₀ xi he0]
      rw [hsum_sin]
      rcases xi with i₀ | i₀ <;> rcases xk with k₀ | k₀
      · simp only [oneAxis_fst_inl, oneAxis_snd_inl, finSumFinEquiv.apply_eq_iff_eq,
          Sum.inl.injEq, sub_self, Real.sin_zero, mul_zero]
        by_cases hik : i₀ = k₀
        · subst hik; simp only [↓reduceIte]
          have hm_pos : 0 < m := Fin.pos i₀
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          push_cast; field_simp [hm_ne]; ring
        · simp [hik]
      · simp only [oneAxis_fst_inr, oneAxis_fst_inl, oneAxis_snd_inr, oneAxis_snd_inl,
          oneAxisDelta_apply, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, he0,
          add_sub_cancel_left, sin_pi_div_two_sub]
        ring
      · simp only [oneAxis_fst_inl, oneAxis_fst_inr, oneAxis_snd_inl, oneAxis_snd_inr,
          oneAxisDelta_apply, finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte, he0,
          sub_add_cancel_left, Real.sin_neg, sin_neg_pi_div_two_sub]
        ring
      · simp only [oneAxis_fst_inr, oneAxis_snd_inr, finSumFinEquiv.apply_eq_iff_eq,
          Sum.inr.injEq, sub_self, Real.sin_zero, mul_zero]
        by_cases hik : i₀ = k₀
        · subst hik; simp only [↓reduceIte]
          have hm_pos : 0 < m := Fin.pos i₀
          have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
          push_cast; field_simp [hm_ne]; ring
        · simp [hik]
    · simp only [he0, ↓reduceIte]
      have hxconst : ∀ j : Fin (m + m),
          (syncDotsOneAxisConfig p m C Δ₀).1 j e = C e := fun j ↦ by
        obtain ⟨xj, rfl⟩ := finSumFinEquiv.surjective j
        rcases xj with j₀ | j₀
        · exact oneAxis_fst_inl p m C Δ₀ j₀ e
        · simp only [oneAxis_fst_inr, oneAxisDelta_apply, he0, ↓reduceIte, add_zero]
      simp [hxconst]
  · obtain ⟨xi, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨xk, rfl⟩ := finSumFinEquiv.surjective k
    simp only [normPeriodicJacobian_def, syncDotsJacobian, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, syncDotsPhaseBlock_eq]
    have hfull := oneAxis_sum_cos_phase C Δ₀ xi
    have herase :
        (∑ j ∈ Finset.univ.erase (finSumFinEquiv xi),
          Real.cos ((syncDotsOneAxisConfig p m C Δ₀).2 j -
              (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi)) *
            ∑ d : Fin p,
              Real.cos ((syncDotsOneAxisConfig p m C Δ₀).1 j d -
                (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) d)) =
          ((m : ℝ) - 1) * (p : ℝ) := by
      have hadd := Finset.add_sum_erase Finset.univ
        (fun j ↦ Real.cos ((syncDotsOneAxisConfig p m C Δ₀).2 j -
            (syncDotsOneAxisConfig p m C Δ₀).2 (finSumFinEquiv xi)) *
          ∑ d : Fin p,
            Real.cos ((syncDotsOneAxisConfig p m C Δ₀).1 j d -
              (syncDotsOneAxisConfig p m C Δ₀).1 (finSumFinEquiv xi) d))
        (Finset.mem_univ (finSumFinEquiv xi))
      simp only [sub_self, Real.cos_zero, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one] at hadd
      linarith
    rw [herase]
    rcases xi with i₀ | i₀ <;> rcases xk with k₀ | k₀
    · simp only [oneAxis_fst_inl, oneAxis_snd_inl, finSumFinEquiv.apply_eq_iff_eq, Sum.inl.injEq,
        Real.cos_neg, cos_pi_div_four_eq, sub_self, Real.cos_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, syncDotsThetaClusterBlock_apply]
      by_cases hik : i₀ = k₀
      · subst hik; simp only [↓reduceIte]
        have hm_pos : 0 < m := Fin.pos i₀
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [Nat.cast_sub hm_pos, Nat.cast_one]; push_cast; field_simp [hm_ne]
      · simp [hik]; ring
    · simp only [oneAxis_snd_inr, oneAxis_snd_inl, cos_pi_div_two_sub, mul_zero, zero_mul,
        finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte]
    · simp only [oneAxis_snd_inl, oneAxis_snd_inr, cos_neg_pi_div_two_sub, mul_zero, zero_mul,
        finSumFinEquiv.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte]
    · simp only [oneAxis_fst_inr, oneAxis_snd_inr, finSumFinEquiv.apply_eq_iff_eq, Sum.inr.injEq,
        cos_pi_div_four_eq, sub_self, Real.cos_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, syncDotsThetaClusterBlock_apply]
      by_cases hik : i₀ = k₀
      · subst hik; simp only [↓reduceIte]
        have hm_pos : 0 < m := Fin.pos i₀
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        rw [Nat.cast_sub hm_pos, Nat.cast_one]; push_cast; field_simp [hm_ne]
      · simp [hik]; ring

/-- Total Fréchet derivative (`HasFDerivAt`) of `normPeriodicVectorField` at the one-axis
sync-dots configuration equals `syncDotsJacobian p m K F Δ₀`. -/
theorem hasFDerivAt_normPeriodicVectorField_syncDotsOneAxis (p m : ℕ) (K F : ℝ)
    (C : Fin p → ℝ) (Δ₀ : ℝ) :
    HasFDerivAt (normPeriodicVectorField p (m + m) K F)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (syncDotsJacobian p m K F Δ₀)))
      (packState (syncDotsOneAxisConfig p m C Δ₀).1 (syncDotsOneAxisConfig p m C Δ₀).2) := by
  have h := hasFDerivAt_normPeriodicVectorField p (m + m) K F
    (packState (syncDotsOneAxisConfig p m C Δ₀).1 (syncDotsOneAxisConfig p m C Δ₀).2)
  rw [stateSpatial_packState, statePhase_packState, normPeriodicJacobian_syncDotsOneAxis] at h
  exact h

end Papers.arxiv_2411_17336

end
