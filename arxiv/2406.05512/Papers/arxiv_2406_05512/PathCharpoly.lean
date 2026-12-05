module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05512.TridiagonalCharpoly

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Explicit Characteristic Polynomial Coefficients of Path-Graph Laplacians

This module derives the closed-form coefficients of the characteristic polynomial of `-L_n`
and `L_n` for `SimpleGraph.pathGraph n` (`arXiv:2406.05512v1`), together with the constant
and linear coefficients of the boundary and interior principal-minor polynomials
`pathBoundaryPsi` and `pathInteriorPhi`, proved under standard Lean axioms.

## Main declarations

- **Principal minor characteristic polynomials**:
  `charpoly_submatrix_castLE_lapMatrix_pathGraph`,
  `charpoly_submatrix_interior_lapMatrix_pathGraph`,
  `charpoly_lapMatrix_pathGraph_eq_mul_pathInteriorPhi`.
- **Explicit path-graph Laplacian coefficients**: `charpoly_neg_lapMatrix_pathGraph_coeff`,
  `charpoly_neg_lapMatrix_pathGraph_coeff_zero`, `charpoly_neg_lapMatrix_pathGraph_coeff_one`,
  `charpoly_neg_lapMatrix_pathGraph_coeff_two`,
  `charpoly_neg_lapMatrix_pathGraph_coeff_three`,
  `charpoly_neg_lapMatrix_pathGraph_coeff_pred`, `charpoly_neg_lapMatrix_pathGraph_coeff_top`,
  `charpoly_lapMatrix_pathGraph_coeff_zero`, `charpoly_lapMatrix_pathGraph_coeff_one`,
  `charpoly_lapMatrix_pathGraph_coeff_two`.
- **Low-degree minor coefficients**: `pathBoundaryPsi_coeff_zero`,
  `pathBoundaryPsi_coeff_one`, `pathInteriorPhi_coeff_zero`, `pathInteriorPhi_coeff_one`,
  `pathInteriorPhiSigned_coeff_zero_of_ge_neg_two`.

## Source correspondence

Corresponds to `proofs.tex`:
- `\label{prp:characteristic:path:explicit}` -> `charpoly_neg_lapMatrix_pathGraph_coeff`,
  `charpoly_neg_lapMatrix_pathGraph_coeff_zero`, `charpoly_neg_lapMatrix_pathGraph_coeff_one`,
  `charpoly_neg_lapMatrix_pathGraph_coeff_two`,
  `charpoly_neg_lapMatrix_pathGraph_coeff_three`,
  `charpoly_neg_lapMatrix_pathGraph_coeff_pred`, `charpoly_neg_lapMatrix_pathGraph_coeff_top`,
  `charpoly_lapMatrix_pathGraph_coeff_zero`, `charpoly_lapMatrix_pathGraph_coeff_one`,
  `charpoly_lapMatrix_pathGraph_coeff_two`.

-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2406_05512

open Matrix Polynomial SimpleGraph

section PathCoefficients

private noncomputable def pathMu : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X + 2
  | m + 2 => (Polynomial.X + 2) * pathMu (m + 1) - pathMu m

private lemma pathMu_zero : pathMu 0 = 1 := rfl
private lemma pathMu_one : pathMu 1 = Polynomial.X + 2 := rfl
private lemma pathMu_add_two (m : ℕ) :
    pathMu (m + 2) = (Polynomial.X + 2) * pathMu (m + 1) - pathMu m := rfl

private lemma tridiag_apply {R : Type*} [Zero R] {m : ℕ} (a : Fin m → R)
    (b c : Fin (m - 1) → R) (i j : Fin m) :
    Matrix.tridiag m a b c i j =
      if i = j then a i
      else if h₁ : i.1 + 1 = j.1 then c ⟨i.1, by omega⟩
      else if h₂ : j.1 + 1 = i.1 then b ⟨j.1, by omega⟩
      else 0 := by
  rw [Matrix.tridiag_def, Matrix.of_apply]

/-- Leading `m × m` principal submatrix of `(pathGraph n).lapMatrix ℝ` has characteristic
polynomial `pathBoundaryPsi m` for every `m < n`. -/
theorem charpoly_submatrix_castLE_lapMatrix_pathGraph {m n : ℕ} (hm : m < n) :
    (((pathGraph n).lapMatrix ℝ).submatrix (Fin.castLE hm.le) (Fin.castLE hm.le)).charpoly =
      pathBoundaryPsi m := by
  rcases Nat.lt_trichotomy n 2 with hn2 | rfl | hn2
  · have : m = 0 := by omega
    subst this
    simp
  · have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl
    · simp
    · rw [lapMatrix_pathGraph_eq_tridiag (le_refl 2), submatrix_castLE_tridiag hm.le]
      simp [Matrix.charpoly]
  · rw [lapMatrix_pathGraph_eq_tridiag (by omega : 2 ≤ n),
      submatrix_castLE_tridiag hm.le]
    have hgen : Matrix.tridiag m
        (fun i : Fin m ↦ if (Fin.castLE hm.le i).1 = 0 ∨ (Fin.castLE hm.le i).1 + 1 = n
          then (1 : ℝ) else 2)
        (fun _ ↦ -1) (fun _ ↦ -1) =
        Matrix.tridiag m (fun i : Fin m ↦ if i.1 = 0 then (1 : ℝ) else 2)
          (fun _ ↦ -1) (fun _ ↦ -1) := by
      ext i j
      rw [tridiag_apply, tridiag_apply]
      by_cases hij : i = j
      · subst hij
        have hlt : i.1 + 1 ≠ n := by omega
        simp [Fin.val_castLE, hlt]
      · simp [hij]
    have hgen' :
        (Matrix.tridiag m (fun i : Fin m ↦ if i.1 = 0 then (1 : ℝ) else 2)
          (fun _ ↦ -1) (fun _ ↦ -1)).charpoly =
        (Matrix.tridiag m (fun i : Fin m ↦ if i.1 = 0 then (1 : ℝ) else 2)
          (fun i : Fin (m - 1) ↦ (-1 : ℝ))
          (fun i : Fin (m - 1) ↦ (-1 : ℝ))).charpoly := rfl
    rw [hgen, hgen', charpoly_tridiag_eq_seqCharpoly
      (fun i ↦ if i = 0 then (1 : ℝ) else 2) (fun _ ↦ -1) (fun _ ↦ -1),
      ← pathBoundaryPsi_eq_seqCharpoly]

/-- Contiguous interior `m × m` principal submatrix (starting at `a` with `1 ≤ a` and
`a + m < n`) of `(pathGraph n).lapMatrix ℝ` has characteristic polynomial
`pathInteriorPhi m`. -/
theorem charpoly_submatrix_interior_lapMatrix_pathGraph {a m n : ℕ} (ha : 1 ≤ a)
    (han : a + m < n) :
    (((pathGraph n).lapMatrix ℝ).submatrix
      (fun i : Fin m ↦ ⟨a + i.1, by omega⟩)
      (fun i : Fin m ↦ ⟨a + i.1, by omega⟩)).charpoly = pathInteriorPhi m := by
  have hn : 2 ≤ n := by omega
  have hsub : ((pathGraph n).lapMatrix ℝ).submatrix
      (fun i : Fin m ↦ ⟨a + i.1, by omega⟩)
      (fun i : Fin m ↦ ⟨a + i.1, by omega⟩) =
      Matrix.tridiag m (fun _ ↦ (2 : ℝ)) (fun _ ↦ -1) (fun _ ↦ -1) := by
    ext i j
    rw [Matrix.submatrix_apply, lapMatrix_pathGraph_eq_tridiag hn,
      tridiag_apply, tridiag_apply]
    by_cases hij : i = j
    · subst hij
      have hneq1 : a + i.1 ≠ 0 := by omega
      have hneq2 : a + i.1 + 1 ≠ n := by omega
      have hite : (if a + i.1 = 0 ∨ a + i.1 + 1 = n then (1 : ℝ) else 2) = 2 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hneq1, hneq2⟩)
      simp only [↓reduceIte]
      exact hite
    · have hne' : (⟨a + i.1, by omega⟩ : Fin n) ≠ ⟨a + j.1, by omega⟩ := by
        intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
      simp only [hij, hne', ↓reduceIte]
      split_ifs <;> first | rfl | omega
  have hsub' : (Matrix.tridiag m (fun _ ↦ (2 : ℝ)) (fun _ ↦ -1) (fun _ ↦ -1)).charpoly =
      (Matrix.tridiag m (fun i : Fin m ↦ (2 : ℝ))
        (fun i : Fin (m - 1) ↦ (-1 : ℝ)) (fun i : Fin (m - 1) ↦ (-1 : ℝ))).charpoly := rfl
  rw [hsub, hsub',
    charpoly_tridiag_eq_seqCharpoly (fun _ ↦ (2 : ℝ)) (fun _ ↦ -1) (fun _ ↦ -1),
    ← pathInteriorPhi_eq_seqCharpoly]

/-- Characteristic polynomial of `(pathGraph n).lapMatrix ℝ` equals
`X * pathInteriorPhi (n - 1)` for all `n ≥ 1`. -/
theorem charpoly_lapMatrix_pathGraph_eq_mul_pathInteriorPhi {n : ℕ} (hn : 1 ≤ n) :
    ((pathGraph n).lapMatrix ℝ).charpoly = Polynomial.X * pathInteriorPhi (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [Matrix.charpoly, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix]
  · rw [lapMatrix_pathGraph_eq_tridiag hn2]
    have hgen := charpoly_tridiag_eq_seqCharpoly
      (fun i ↦ if i = 0 ∨ i + 1 = n then (1 : ℝ) else 2) (fun _ ↦ -1) (fun _ ↦ -1) n
    have hmat : Matrix.tridiag n
        (fun i : Fin n ↦ if i.1 = 0 ∨ i.1 + 1 = n then (1 : ℝ) else 2)
        (fun _ ↦ -1) (fun _ ↦ -1) =
        Matrix.tridiag n (fun i : Fin n ↦ if i.1 = 0 ∨ i.1 + 1 = n then (1 : ℝ) else 2)
          (fun i : Fin (n - 1) ↦ (-1 : ℝ)) (fun i : Fin (n - 1) ↦ (-1 : ℝ)) := rfl
    rw [hmat, hgen]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    rw [seqCharpoly_add_two]
    have hlast : (if m + 1 = 0 ∨ m + 1 + 1 = m + 2 then (1 : ℝ) else 2) = 1 := by
      rw [ite_eq_left_iff]; intro h; exact absurd (Or.inr rfl) h
    have h1 : seqCharpoly (fun i ↦ if i = 0 ∨ i + 1 = m + 2 then (1 : ℝ) else 2)
        (fun _ ↦ -1) (fun _ ↦ -1) (m + 1) = pathBoundaryPsi (m + 1) := by
      rw [pathBoundaryPsi_eq_seqCharpoly]
      exact seqCharpoly_congr_of_lt
        (fun i hi ↦ by
          by_cases h0 : i = 0
          · simp [h0]
          · simp [h0, show i ≠ m + 1 by omega])
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have h0 : seqCharpoly (fun i ↦ if i = 0 ∨ i + 1 = m + 2 then (1 : ℝ) else 2)
        (fun _ ↦ -1) (fun _ ↦ -1) m = pathBoundaryPsi m := by
      rw [pathBoundaryPsi_eq_seqCharpoly]
      exact seqCharpoly_congr_of_lt
        (fun i hi ↦ by
          by_cases h0 : i = 0
          · simp [h0]
          · simp [h0, show i ≠ m + 1 by omega])
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [hlast, h1, h0, show m + 2 - 1 = m + 1 by omega]
    norm_num [Polynomial.C_ofNat]
    rcases m with _ | m'
    · simp; ring
    · rw [pathBoundaryPsi_eq_add_pathInteriorPhi (by omega),
        pathBoundaryPsi_eq_add_pathInteriorPhi (by omega),
        pathInteriorPhi_add_two]
      simp only [Nat.add_sub_cancel]
      ring

private lemma charpoly_neg_matrix_eq {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) :
    (-A).charpoly = (-1 : R[X]) ^ m * A.charpoly.comp (-Polynomial.X) := by
  have hcomp : (-A).charmatrix =
      -(A.charmatrix.map (Polynomial.compRingHom (-Polynomial.X))) := by
    ext i j
    rw [Matrix.neg_apply, Matrix.map_apply]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix_apply_eq]
      ring
    · simp [Matrix.charmatrix_apply_ne _ _ _ hij]
  rw [Matrix.charpoly, hcomp, Matrix.det_neg, Fintype.card_fin]
  congr 1
  have hdet := RingHom.map_det (Polynomial.compRingHom (-Polynomial.X)) A.charmatrix
  rw [RingHom.mapMatrix_apply] at hdet
  exact hdet.symm

private lemma pathInteriorPhi_comp_neg_X (m : ℕ) :
    (-1 : ℝ[X]) ^ m * (pathInteriorPhi m).comp (-Polynomial.X) = pathMu m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [pathMu_zero]
  | one =>
    simp [pathMu_one]
    ring
  | more k ih0 ih1 =>
    rw [pathInteriorPhi_add_two, pathMu_add_two]
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.ofNat_comp,
      Polynomial.X_comp]
    rw [← ih1, ← ih0]
    rw [pow_add, pow_add, pow_one]
    ring

private lemma charpoly_neg_lapMatrix_pathGraph_eq_mul_pathMu {n : ℕ} (hn : 1 ≤ n) :
    (-(pathGraph n).lapMatrix ℝ).charpoly = Polynomial.X * pathMu (n - 1) := by
  rw [charpoly_neg_matrix_eq, charpoly_lapMatrix_pathGraph_eq_mul_pathInteriorPhi hn,
    Polynomial.mul_comp, Polynomial.X_comp]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 1 - 1 = m by omega, pow_succ]
  calc
    (-1 : ℝ[X]) ^ m * -1 * (-Polynomial.X * (pathInteriorPhi m).comp (-Polynomial.X)) =
        Polynomial.X * ((-1 : ℝ[X]) ^ m * (pathInteriorPhi m).comp (-Polynomial.X)) := by ring
    _ = Polynomial.X * pathMu m := by rw [pathInteriorPhi_comp_neg_X m]

private lemma pathMu_coeff_eq_choose (m k : ℕ) :
    (pathMu m).coeff k = (Nat.choose (m + 1 + k) (2 * k + 1) : ℝ) := by
  induction m using Nat.twoStepInduction generalizing k with
  | zero =>
    rw [pathMu_zero, Polynomial.coeff_one]
    rcases k with _ | k'
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | one =>
    rw [pathMu_one, Polynomial.coeff_add, Polynomial.coeff_X]
    have h2 : ((2 : ℝ[X]).coeff k) = if k = 0 then 2 else 0 := by
      rw [show (2 : ℝ[X]) = Polynomial.C (2 : ℝ) from rfl, Polynomial.coeff_C]
    rw [h2]
    rcases k with _ | k'
    · simp
    · rcases k' with _ | k''
      · simp
      · simp only [show k'' + 1 + 1 ≠ 0 by omega, ↓reduceIte, add_zero]
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp
  | more m ih0 ih1 =>
    rw [pathMu_add_two, add_mul, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_ofNat_mul, ih0]
    rcases k with _ | k'
    · simp only [Polynomial.coeff_X_mul_zero, zero_add, ih1 0, mul_zero,
        Nat.choose_one_right]
      push_cast; ring
    · rw [Polynomial.coeff_X_mul, ih1 (k' + 1), ih1 k']
      have hpas1 : Nat.choose (m + 2 + 1 + (k' + 1)) (2 * (k' + 1) + 1) =
          Nat.choose (m + 2 + (k' + 1)) (2 * (k' + 1) + 1) +
            Nat.choose (m + 2 + (k' + 1)) (2 * k' + 2) := by
        rw [show m + 2 + 1 + (k' + 1) = (m + 2 + (k' + 1)) + 1 by omega,
          show 2 * (k' + 1) + 1 = (2 * k' + 2) + 1 by omega, Nat.choose_succ_succ]
        ring
      have hpas2 : Nat.choose (m + 1 + 1 + (k' + 1)) (2 * (k' + 1) + 1) =
          Nat.choose (m + 1 + (k' + 1)) (2 * (k' + 1) + 1) +
            Nat.choose (m + 1 + (k' + 1)) (2 * k' + 2) := by
        rw [show m + 1 + 1 + (k' + 1) = (m + 1 + (k' + 1)) + 1 by omega,
          show 2 * (k' + 1) + 1 = (2 * k' + 2) + 1 by omega, Nat.choose_succ_succ]
        ring
      have hpas3 : Nat.choose (m + 2 + (k' + 1)) (2 * k' + 2) =
          Nat.choose (m + 1 + (k' + 1)) (2 * k' + 2) +
            Nat.choose (m + 1 + (k' + 1)) (2 * k' + 1) := by
        rw [show m + 2 + (k' + 1) = (m + 1 + (k' + 1)) + 1 by omega,
          show 2 * k' + 2 = (2 * k' + 1) + 1 by omega, Nat.choose_succ_succ]
        ring
      have hEqNat : Nat.choose (m + 1 + (k' + 1)) (2 * (k' + 1) + 1) +
          Nat.choose (m + 2 + 1 + (k' + 1)) (2 * (k' + 1) + 1) =
          Nat.choose (m + 1 + 1 + k') (2 * k' + 1) +
            2 * Nat.choose (m + 1 + 1 + (k' + 1)) (2 * (k' + 1) + 1) := by
        have hidx1 : m + 1 + 1 + k' = m + 1 + (k' + 1) := by omega
        have hidx2 : m + 1 + 1 + (k' + 1) = m + 2 + (k' + 1) := by omega
        rw [hpas1, hpas3, hidx1, hidx2]
        rw [hidx2] at hpas2
        omega
      have hEqReal := congrArg (Nat.cast (R := ℝ)) hEqNat
      push_cast at hEqReal
      linarith

/-- Complete closed-form formula for every coefficient of
`(-(pathGraph n).lapMatrix ℝ).charpoly` for `1 ≤ n`: the coefficient of `X^(k+1)` is
`Nat.choose (n + k) (2 * k + 1)` and the constant term is `0`. -/
theorem charpoly_neg_lapMatrix_pathGraph_coeff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (-(pathGraph n).lapMatrix ℝ).charpoly.coeff k =
      if k = 0 then 0 else (Nat.choose (n + (k - 1)) (2 * (k - 1) + 1) : ℝ) := by
  rw [charpoly_neg_lapMatrix_pathGraph_eq_mul_pathMu hn]
  cases k with
  | zero => simp
  | succ k' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Polynomial.coeff_X_mul, pathMu_coeff_eq_choose]
    congr 1; congr 1; omega

/-- Constant term of `(-(pathGraph n).lapMatrix ℝ).charpoly` is `0` (`2 ≤ n`). -/
theorem charpoly_neg_lapMatrix_pathGraph_coeff_zero {n : ℕ} (hn : 2 ≤ n) :
    (-(pathGraph n).lapMatrix ℝ).charpoly.coeff 0 = 0 := by
  rw [charpoly_neg_lapMatrix_pathGraph_coeff (by omega) 0]; simp

/-- Linear coefficient of `(-(pathGraph n).lapMatrix ℝ).charpoly` is `n` (`2 ≤ n`). -/
theorem charpoly_neg_lapMatrix_pathGraph_coeff_one {n : ℕ} (hn : 2 ≤ n) :
    (-(pathGraph n).lapMatrix ℝ).charpoly.coeff 1 = (n : ℝ) := by
  rw [charpoly_neg_lapMatrix_pathGraph_coeff (by omega) 1]; simp

/-- Quadratic coefficient of `(-(pathGraph n).lapMatrix ℝ).charpoly` is `n * (n^2 - 1) / 6`
(`2 ≤ n`). -/
theorem charpoly_neg_lapMatrix_pathGraph_coeff_two {n : ℕ} (hn : 2 ≤ n) :
    (-(pathGraph n).lapMatrix ℝ).charpoly.coeff 2 = (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6 := by
  rw [charpoly_neg_lapMatrix_pathGraph_coeff (by omega) 2]
  simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd]
  have hmul : 6 * Nat.choose (n + 1) 3 = (n + 1) * n * (n - 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h
    simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega, Nat.factorial] at h
    linarith
  have hmulR := congrArg (Nat.cast (R := ℝ)) hmul
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)] at hmulR
  push_cast at hmulR
  linarith

/-- Cubic coefficient of `(-(pathGraph n).lapMatrix ℝ).charpoly` is
`n * (n^2 - 1) * (n^2 - 4) / 120` (`3 ≤ n`). -/
theorem charpoly_neg_lapMatrix_pathGraph_coeff_three {n : ℕ} (hn : 3 ≤ n) :
    (-(pathGraph n).lapMatrix ℝ).charpoly.coeff 3 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) * ((n : ℝ) ^ 2 - 4) / 120 := by
  rw [charpoly_neg_lapMatrix_pathGraph_coeff (by omega) 3]
  simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd]
  have hmul : 120 * Nat.choose (n + 2) 5 =
      (n + 2) * (n + 1) * n * (n - 1) * (n - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 5
    iterate 4 rw [Nat.descFactorial_succ] at h
    rw [Nat.descFactorial_one] at h
    simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
      show n + 2 - 3 = n - 1 by omega, show n + 2 - 4 = n - 2 by omega, Nat.factorial] at h
    linarith
  have hmulR := congrArg (Nat.cast (R := ℝ)) hmul
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)] at hmulR
  push_cast at hmulR
  linarith

/-- Subleading coefficient of `(-(pathGraph n).lapMatrix ℝ).charpoly` is `2 * (n - 1)`
(`2 ≤ n`). -/
theorem charpoly_neg_lapMatrix_pathGraph_coeff_pred {n : ℕ} (hn : 2 ≤ n) :
    (-(pathGraph n).lapMatrix ℝ).charpoly.coeff (n - 1) = 2 * ((n : ℝ) - 1) := by
  rw [charpoly_neg_lapMatrix_pathGraph_coeff (by omega) (n - 1)]
  have hne : n - 1 ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  have h1 : n + (n - 1 - 1) = 2 * (n - 1) := by omega
  have h2 : 2 * (n - 1 - 1) + 1 = 2 * (n - 1) - 1 := by omega
  rw [h1, h2]
  have hsym : Nat.choose (2 * (n - 1)) (2 * (n - 1) - 1) = 2 * (n - 1) := by
    rw [show 2 * (n - 1) = (2 * (n - 1) - 1) + 1 by omega]
    simp [Nat.choose_succ_self_right]
  rw [hsym, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
  norm_num

/-- Leading coefficient of `(-(pathGraph n).lapMatrix ℝ).charpoly` is `1` (`2 ≤ n`). -/
theorem charpoly_neg_lapMatrix_pathGraph_coeff_top {n : ℕ} (hn : 2 ≤ n) :
    (-(pathGraph n).lapMatrix ℝ).charpoly.coeff n = 1 := by
  rw [charpoly_neg_lapMatrix_pathGraph_coeff (by omega) n]
  have hne : n ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    show n + (n - 1) = 2 * (n - 1) + 1 by omega, Nat.choose_self]
  simp

private lemma coeff_comp_neg_X {R : Type*} [CommRing R] (p : R[X]) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1 : R) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp [Polynomial.add_comp, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp,
      show (-Polynomial.X) ^ n = (-1 : R[X]) ^ n * Polynomial.X ^ n
        from by rw [neg_eq_neg_one_mul, mul_pow],
      show Polynomial.C a * ((-1 : R[X]) ^ n * Polynomial.X ^ n) =
        Polynomial.C (a * (-1 : R) ^ n) * Polynomial.X ^ n by simp; ring,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial,
      Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · simp

private lemma coeff_charpoly_lapMatrix_eq_neg_one_pow_mul {n : ℕ} (k : ℕ) :
    ((pathGraph n).lapMatrix ℝ).charpoly.coeff k =
      (-1 : ℝ) ^ (n + k) * (-(pathGraph n).lapMatrix ℝ).charpoly.coeff k := by
  have h := charpoly_neg_matrix_eq (-(pathGraph n).lapMatrix ℝ)
  rw [neg_neg] at h
  rw [h, show (-1 : ℝ[X]) ^ n = Polynomial.C ((-1 : ℝ) ^ n) by simp,
    Polynomial.coeff_C_mul, coeff_comp_neg_X, ← mul_assoc, ← pow_add]

/-- Signed constant term of `((pathGraph n).lapMatrix ℝ).charpoly` for `2 ≤ n`. -/
theorem charpoly_lapMatrix_pathGraph_coeff_zero {n : ℕ} (hn : 2 ≤ n) :
    ((pathGraph n).lapMatrix ℝ).charpoly.coeff 0 = 0 := by
  rw [coeff_charpoly_lapMatrix_eq_neg_one_pow_mul,
    charpoly_neg_lapMatrix_pathGraph_coeff_zero hn, mul_zero]

/-- Signed linear coefficient of `((pathGraph n).lapMatrix ℝ).charpoly` for `2 ≤ n`:
`(-1)^(n - 1) * n`. -/
theorem charpoly_lapMatrix_pathGraph_coeff_one {n : ℕ} (hn : 2 ≤ n) :
    ((pathGraph n).lapMatrix ℝ).charpoly.coeff 1 = (-1 : ℝ) ^ (n - 1) * (n : ℝ) := by
  rw [coeff_charpoly_lapMatrix_eq_neg_one_pow_mul,
    charpoly_neg_lapMatrix_pathGraph_coeff_one hn]
  have hpow : (-1 : ℝ) ^ (n + 1) = (-1 : ℝ) ^ (n - 1) := by
    rw [show n + 1 = (n - 1) + 2 by omega, pow_add, neg_one_sq, mul_one]
  rw [hpow]

/-- Signed quadratic coefficient of `((pathGraph n).lapMatrix ℝ).charpoly` for `2 ≤ n`:
`(-1)^(n - 2) * (n * (n^2 - 1) / 6)`. -/
theorem charpoly_lapMatrix_pathGraph_coeff_two {n : ℕ} (hn : 2 ≤ n) :
    ((pathGraph n).lapMatrix ℝ).charpoly.coeff 2 =
      (-1 : ℝ) ^ (n - 2) * ((n : ℝ) * ((n : ℝ) ^ 2 - 1) / 6) := by
  rw [coeff_charpoly_lapMatrix_eq_neg_one_pow_mul,
    charpoly_neg_lapMatrix_pathGraph_coeff_two hn]
  have hpow : (-1 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ (n - 2) := by
    rw [show n + 2 = (n - 2) + 4 by omega, pow_add,
      show (-1 : ℝ) ^ 4 = 1 by norm_num, mul_one]
  rw [hpow]

/-! ### Low-Degree Coefficients of `pathInteriorPhi` and `pathBoundaryPsi` -/

/-- Constant term of `pathInteriorPhi m`: `(-1)^m * (m + 1)`. -/
theorem pathInteriorPhi_coeff_zero (m : ℕ) :
    (pathInteriorPhi m).coeff 0 = (-1 : ℝ) ^ m * ((m : ℝ) + 1) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff 0) (pathInteriorPhi_comp_neg_X m)
  rw [show (-1 : ℝ[X]) ^ m = Polynomial.C ((-1 : ℝ) ^ m) by simp,
    Polynomial.coeff_C_mul, coeff_comp_neg_X, pow_zero, one_mul,
    pathMu_coeff_eq_choose m 0] at h
  simp only [Nat.add_zero, mul_zero, zero_add, Nat.choose_one_right, Nat.cast_add,
    Nat.cast_one] at h
  have h1 : (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * (pathInteriorPhi m).coeff 0) =
      (-1 : ℝ) ^ m * ((m : ℝ) + 1) := by rw [h]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul] at h1
  exact h1

/-- Linear coefficient of `pathInteriorPhi m`:
`(-1)^(m - 1) * m * (m + 1) * (m + 2) / 6` (equal to `0` at `m = 0`). -/
theorem pathInteriorPhi_coeff_one (m : ℕ) :
    (pathInteriorPhi m).coeff 1 =
      (-1 : ℝ) ^ (m + 1) * ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 6) := by
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff 1) (pathInteriorPhi_comp_neg_X m)
  rw [show (-1 : ℝ[X]) ^ m = Polynomial.C ((-1 : ℝ) ^ m) by simp,
    Polynomial.coeff_C_mul, coeff_comp_neg_X, pow_one,
    pathMu_coeff_eq_choose m 1] at h
  have hmul : 6 * Nat.choose (m + 2) 3 = (m + 2) * (m + 1) * m := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at hd
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      Nat.factorial] at hd
    linarith
  have hmulR := congrArg (Nat.cast (R := ℝ)) hmul
  push_cast at hmulR
  have hch : (Nat.choose (m + 1 + 1) (2 * 1 + 1) : ℝ) =
      ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 6) := by
    rw [show m + 1 + 1 = m + 2 by omega, show 2 * 1 + 1 = 3 by omega]
    linarith
  rw [hch] at h
  have h1 : (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ m * (-1 * (pathInteriorPhi m).coeff 1)) =
      (-1 : ℝ) ^ (m + 1) * ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) / 6) := by rw [h]
  have hsign : (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ m * (-1 * (pathInteriorPhi m).coeff 1)) =
      (pathInteriorPhi m).coeff 1 := by
    rw [pow_succ,
      show (-1 : ℝ) ^ m * -1 * ((-1 : ℝ) ^ m * (-1 * (pathInteriorPhi m).coeff 1)) =
        ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (pathInteriorPhi m).coeff 1 by ring,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  linarith

/-- Constant term of `pathBoundaryPsi m`: `(-1)^m`. -/
theorem pathBoundaryPsi_coeff_zero (m : ℕ) :
    (pathBoundaryPsi m).coeff 0 = (-1 : ℝ) ^ m := by
  rcases m with _ | m'
  · simp
  · rw [pathBoundaryPsi_eq_add_pathInteriorPhi (by omega), Polynomial.coeff_add,
      Nat.add_sub_cancel, pathInteriorPhi_coeff_zero, pathInteriorPhi_coeff_zero, pow_succ]
    push_cast
    ring

/-- Linear coefficient of `pathBoundaryPsi m`:
`(-1)^(m + 1) * (m * (m + 1) / 2)`. -/
theorem pathBoundaryPsi_coeff_one (m : ℕ) :
    (pathBoundaryPsi m).coeff 1 = (-1 : ℝ) ^ (m + 1) * ((m : ℝ) * ((m : ℝ) + 1) / 2) := by
  rcases m with _ | m'
  · simp [Polynomial.coeff_one]
  · rw [pathBoundaryPsi_eq_add_pathInteriorPhi (by omega), Polynomial.coeff_add,
      Nat.add_sub_cancel, pathInteriorPhi_coeff_one, pathInteriorPhi_coeff_one]
    rw [show m' + 1 + 1 = (m' + 1) + 1 by rfl, pow_succ (-1 : ℝ) (m' + 1)]
    push_cast
    ring

/-- Constant term of `pathInteriorPhiSigned k` for all `k ≥ -2`: `(-1)^k * (k + 1)` written
for `k = (m : ℤ) - r`. -/
theorem pathInteriorPhiSigned_coeff_zero_of_ge_neg_two {k : ℤ} (hk : -2 ≤ k) :
    (pathInteriorPhiSigned k).coeff 0 =
      (if Even k then (1 : ℝ) else -1) * ((k : ℝ) + 1) := by
  by_cases h0 : 0 ≤ k
  · lift k to ℕ using h0
    rw [pathInteriorPhiSigned_ofNat, pathInteriorPhi_coeff_zero]
    simp only [Int.even_natCast, Int.cast_natCast]
    by_cases he : Even k
    · simp [he, Even.neg_one_pow he]
    · have ho : Odd k := Nat.not_even_iff_odd.mp he
      simp [he, Odd.neg_one_pow ho]
  · interval_cases k
    · norm_num [pathInteriorPhiSigned_neg_two]
    · norm_num [pathInteriorPhiSigned_neg_one]

end PathCoefficients

end Papers.arxiv_2406_05512
