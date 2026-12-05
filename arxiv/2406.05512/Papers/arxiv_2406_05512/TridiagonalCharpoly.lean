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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Tridiagonal
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tridiagonal Characteristic Polynomials and Path-Graph Minor Sequences

This module formalizes the general `m × m` tridiagonal characteristic polynomial recurrence
on canonical `Matrix.tridiag` (`PaperLib.NumericalAnalysis.LinearAlgebra.Tridiagonal`) and
the boundary pseudo-Toeplitz (`pathBoundaryPsi`) and interior Toeplitz (`pathInteriorPhi`)
polynomial sequences associated with `SimpleGraph.pathGraph n` from `arXiv:2406.05512v1`,
proved under standard Lean axioms.

## Main declarations

- **General tridiagonal characteristic polynomial**: `submatrix_castLE_tridiag`,
  `charpoly_tridiag_zero`, `charpoly_tridiag_one`, `charpoly_tridiag_add_two`.
- **Infinite tridiagonal recurrence & split identity**: `seqCharpoly`,
  `charpoly_tridiag_eq_seqCharpoly`, `seqCharpoly_congr_of_lt`, `seqCharpoly_split`.
- **Path-graph boundary and interior sequences**: `pathBoundaryPsi`, `pathBoundaryPsiNeg`,
  `pathInteriorPhi`, `pathInteriorPhiSigned`, `pathBoundaryPsi_eq_seqCharpoly`,
  `pathInteriorPhi_eq_seqCharpoly`, `pathBoundaryPsi_eq_add_pathInteriorPhi`,
  `pathBoundaryPsi_rev_eq`, `pathGraph_degree_eq`, `lapMatrix_pathGraph_eq_tridiag`.

## Source correspondence

Corresponds to `proofs.tex`:
- `\label{prop:characteristic:Tri}` -> `charpoly_tridiag_zero`, `charpoly_tridiag_one`,
  `charpoly_tridiag_add_two`.

## Formalization notes

None in this module (errata for perturbed path characteristic polynomials appear in
`PerturbedCharpoly.lean`).
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2406_05512

open Matrix Polynomial SimpleGraph

/-! ### 1. General Tridiagonal Characteristic Polynomial Recurrence -/

section TridiagCharpoly

variable {R : Type*}

private lemma tridiag_apply [Zero R] {m : ℕ} (a : Fin m → R) (b c : Fin (m - 1) → R)
    (i j : Fin m) :
    Matrix.tridiag m a b c i j =
      if i = j then a i
      else if h₁ : i.1 + 1 = j.1 then c ⟨i.1, by omega⟩
      else if h₂ : j.1 + 1 = i.1 then b ⟨j.1, by omega⟩
      else 0 := by rfl

/-- Leading principal `k × k` submatrix stability for `Matrix.tridiag`. -/
theorem submatrix_castLE_tridiag [Zero R] {k m : ℕ} (hk : k ≤ m)
    (a : Fin m → R) (b c : Fin (m - 1) → R) :
    (Matrix.tridiag m a b c).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      Matrix.tridiag k (fun i ↦ a (Fin.castLE hk i))
        (fun i ↦ b ⟨i.1, by omega⟩) (fun i ↦ c ⟨i.1, by omega⟩) := by
  ext i j
  simp only [Matrix.submatrix_apply, tridiag_apply, Fin.val_castLE]
  have heq : (Fin.castLE hk i = Fin.castLE hk j) ↔ (i = j) :=
    (Fin.castLE_injective hk).eq_iff
  split_ifs with h1 h2 h3 h4 h5 <;> simp_all [Fin.ext_iff]

/-- Characteristic polynomial of the `0 × 0` tridiagonal matrix is `1`. -/
theorem charpoly_tridiag_zero [CommRing R] (a : Fin 0 → R) (b c : Fin (0 - 1) → R) :
    (Matrix.tridiag 0 a b c).charpoly = 1 :=
  Matrix.charpoly_isEmpty

/-- Characteristic polynomial of the `1 × 1` tridiagonal matrix is `X - C (a 0)`. -/
theorem charpoly_tridiag_one [CommRing R] (a : Fin 1 → R) (b c : Fin (1 - 1) → R) :
    (Matrix.tridiag 1 a b c).charpoly = Polynomial.X - Polynomial.C (a 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq,
    Matrix.tridiag_apply_self]

private lemma submatrix_last_tridiag_charmatrix [CommRing R] {m : ℕ}
    (a : Fin (m + 1) → R) (b c : Fin m → R) :
    ((Matrix.tridiag (m + 1) a b c).charmatrix.submatrix
        (Fin.last m).succAbove (Fin.last m).succAbove) =
      (Matrix.tridiag m (fun i ↦ a i.castSucc)
        (fun i ↦ b ⟨i.1, by omega⟩) (fun i ↦ c ⟨i.1, by omega⟩)).charmatrix := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.charmatrix_apply_eq, Matrix.tridiag_apply_self]
  · have hcast : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective _ h)
    rw [Matrix.charmatrix_apply_ne _ _ _ hcast, Matrix.charmatrix_apply_ne _ _ _ hij]
    congr 2
    rw [tridiag_apply, tridiag_apply]
    simp only [hcast, hij, ↓reduceIte, Fin.val_castSucc]

/-- Three-term recurrence for the characteristic polynomial of a general `(m + 2) × (m + 2)`
tridiagonal matrix over any commutative ring `R`. -/
theorem charpoly_tridiag_add_two [CommRing R] (m : ℕ)
    (a : Fin (m + 2) → R) (b c : Fin ((m + 2) - 1) → R) :
    (Matrix.tridiag (m + 2) a b c).charpoly =
      (Polynomial.X - Polynomial.C (a (Fin.last (m + 1)))) *
          (Matrix.tridiag (m + 1) (fun i ↦ a i.castSucc)
            (fun i ↦ b ⟨i.1, by omega⟩) (fun i ↦ c ⟨i.1, by omega⟩)).charpoly -
        Polynomial.C (b (Fin.last m) * c (Fin.last m)) *
          (Matrix.tridiag m (fun i ↦ a i.castSucc.castSucc)
            (fun i ↦ b ⟨i.1, by omega⟩) (fun i ↦ c ⟨i.1, by omega⟩)).charpoly := by
  set b' : Fin (m + 1) → R := fun i ↦ b ⟨i.1, by omega⟩
  set c' : Fin (m + 1) → R := fun i ↦ c ⟨i.1, by omega⟩
  have hQeq : Matrix.tridiag (m + 2) a b c = Matrix.tridiag (m + 2) a b' c' := by
    ext i j; simp [tridiag_apply, b', c']
  rw [hQeq, Matrix.charpoly, Matrix.det_succ_row _ (Fin.last (m + 1)), Fin.sum_univ_castSucc]
  set M := (Matrix.tridiag (m + 2) a b' c').charmatrix
  have hM_last_diag : M (Fin.last (m + 1)) (Fin.last (m + 1)) =
      Polynomial.X - Polynomial.C (a (Fin.last (m + 1))) := by
    simp [M, Matrix.charmatrix_apply_eq]
  have hM_last_prev : M (Fin.last (m + 1)) (Fin.last m).castSucc =
      -Polynomial.C (b' (Fin.last m)) := by
    have hne : Fin.last (m + 1) ≠ (Fin.last m).castSucc := by
      intro h; have := congrArg Fin.val h; simp at this
    dsimp only [M]
    rw [Matrix.charmatrix_apply_ne _ _ _ hne]
    congr 2
    have hsub : Fin.last (m + 1) = (⟨(Fin.last m).1 + 1, by omega⟩ : Fin (m + 2)) := by
      ext; simp
    have hsub2 : (Fin.last m).castSucc = (⟨(Fin.last m).1, by omega⟩ : Fin (m + 2)) := by
      ext; simp
    rw [hsub, hsub2, Matrix.tridiag_subdiag]
  have hM_last_zero : ∀ j : Fin (m + 1), j ≠ Fin.last m →
      M (Fin.last (m + 1)) j.castSucc = 0 := by
    intro j hj
    have hne : Fin.last (m + 1) ≠ j.castSucc := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hjlt : j.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h ↦ hj (Fin.ext h))
    dsimp only [M]
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.tridiag_apply_of_not_adj _ _ _ hne]
    · simp
    · simp; omega
    · simp; omega
  have hsum_cast : (∑ i : Fin (m + 1),
      (-1 : R[X]) ^ ((Fin.last (m + 1) : ℕ) + (i.castSucc : ℕ)) *
        M (Fin.last (m + 1)) i.castSucc *
        (M.submatrix (Fin.last (m + 1)).succAbove i.castSucc.succAbove).det) =
      (-1 : R[X]) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) *
        M (Fin.last (m + 1)) (Fin.last m).castSucc *
        (M.submatrix (Fin.last (m + 1)).succAbove (Fin.last m).castSucc.succAbove).det := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · intro j _ hj
      simp [hM_last_zero j hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hminor_diag : (M.submatrix (Fin.last (m + 1)).succAbove
      (Fin.last (m + 1)).succAbove).det =
      (Matrix.tridiag (m + 1) (fun i ↦ a i.castSucc)
        (fun i ↦ b ⟨i.1, by omega⟩) (fun i ↦ c ⟨i.1, by omega⟩)).charpoly := by
    rw [show M.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove =
        (Matrix.tridiag (m + 1) (fun i ↦ a i.castSucc)
          (fun i ↦ b' ⟨i.1, by omega⟩) (fun i ↦ c' ⟨i.1, by omega⟩)).charmatrix from
      submatrix_last_tridiag_charmatrix a b' c']
    simp [Matrix.charpoly, b', c']
  have hminor_off : (M.submatrix (Fin.last (m + 1)).succAbove
      (Fin.last m).castSucc.succAbove).det =
      (-Polynomial.C (c' (Fin.last m))) *
        (Matrix.tridiag m (fun i ↦ a i.castSucc.castSucc)
          (fun i ↦ b ⟨i.1, by omega⟩) (fun i ↦ c ⟨i.1, by omega⟩)).charpoly := by
    set B := M.submatrix (Fin.last (m + 1)).succAbove (Fin.last m).castSucc.succAbove
    rw [Matrix.det_succ_column B (Fin.last m), Fin.sum_univ_castSucc]
    have hB_last_last : B (Fin.last m) (Fin.last m) = -Polynomial.C (c' (Fin.last m)) := by
      have hsucc1 : (Fin.last (m + 1)).succAbove (Fin.last m) = (Fin.last m).castSucc :=
        Fin.succAbove_last_apply _
      have hsucc2 : (Fin.last m).castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
        rw [Fin.succAbove_of_lt_succ _ _ (by simp [Fin.lt_def]), Fin.succ_last]
      have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := by
        intro h; have := congrArg Fin.val h; simp at this
      change M ((Fin.last (m + 1)).succAbove (Fin.last m))
        ((Fin.last m).castSucc.succAbove (Fin.last m)) = -Polynomial.C (c' (Fin.last m))
      rw [hsucc1, hsucc2]
      dsimp only [M]
      rw [Matrix.charmatrix_apply_ne _ _ _ hne]
      congr 2
      have hsup1 : (Fin.last m).castSucc = (⟨(Fin.last m).1, by omega⟩ : Fin (m + 2)) := by
        ext; simp
      have hsup2 : Fin.last (m + 1) = (⟨(Fin.last m).1 + 1, by omega⟩ : Fin (m + 2)) := by
        ext; simp
      rw [hsup1, hsup2, Matrix.tridiag_superdiag]
    have hB_col_zero : ∀ i : Fin m, B i.castSucc (Fin.last m) = 0 := by
      intro i
      have hsucc1 : (Fin.last (m + 1)).succAbove i.castSucc = i.castSucc.castSucc :=
        Fin.succAbove_last_apply _
      have hsucc2 : (Fin.last m).castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
        rw [Fin.succAbove_of_lt_succ _ _ (by simp [Fin.lt_def]), Fin.succ_last]
      have hne : i.castSucc.castSucc ≠ Fin.last (m + 1) := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      change M ((Fin.last (m + 1)).succAbove i.castSucc)
        ((Fin.last m).castSucc.succAbove (Fin.last m)) = 0
      rw [hsucc1, hsucc2]
      dsimp only [M]
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, Matrix.tridiag_apply_of_not_adj _ _ _ hne]
      · simp
      · simp; omega
      · simp; omega
    have hsumB : (∑ i : Fin m,
        (-1 : R[X]) ^ ((i.castSucc : ℕ) + (Fin.last m : ℕ)) *
          B i.castSucc (Fin.last m) *
          (B.submatrix i.castSucc.succAbove (Fin.last m).succAbove).det) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hB_col_zero i]
    have hBsub : B.submatrix (Fin.last m).succAbove (Fin.last m).succAbove =
        (Matrix.tridiag m (fun i ↦ a i.castSucc.castSucc)
          (fun i ↦ b ⟨i.1, by omega⟩) (fun i ↦ c ⟨i.1, by omega⟩)).charmatrix := by
      ext i j
      have h1 : (Fin.last (m + 1)).succAbove ((Fin.last m).succAbove i) =
          i.castSucc.castSucc := by
        rw [Fin.succAbove_last_apply, Fin.succAbove_last_apply]
      have h2 : (Fin.last m).castSucc.succAbove ((Fin.last m).succAbove j) =
          j.castSucc.castSucc := by
        rw [Fin.succAbove_last_apply, Fin.succAbove_of_castSucc_lt]
        simp [Fin.lt_def]
      have hMij : B.submatrix (Fin.last m).succAbove (Fin.last m).succAbove i j =
          M ((Fin.last (m + 1)).succAbove ((Fin.last m).succAbove i))
            ((Fin.last m).castSucc.succAbove ((Fin.last m).succAbove j)) := rfl
      rw [hMij, h1, h2]
      by_cases hij : i = j
      · subst hij
        dsimp only [M]
        simp [Matrix.charmatrix_apply_eq]
      · have hcast : i.castSucc.castSucc ≠ j.castSucc.castSucc :=
          fun h ↦ hij (Fin.castSucc_injective _ (Fin.castSucc_injective _ h))
        dsimp only [M]
        rw [Matrix.charmatrix_apply_ne _ _ _ hcast, Matrix.charmatrix_apply_ne _ _ _ hij]
        congr 2
        rw [tridiag_apply, tridiag_apply]
        simp only [hcast, hij, ↓reduceIte, Fin.val_castSucc]
        split_ifs <;> simp [b', c']
    rw [hsumB, zero_add, hB_last_last, hBsub, ← Matrix.charpoly]
    simp only [Fin.val_last]
    have hpow1 : (-1 : R[X]) ^ (m + m) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hpow1, one_mul]
  rw [hsum_cast, hM_last_diag, hM_last_prev, hminor_diag, hminor_off]
  have hpow_diag : (-1 : R[X]) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) = 1 := by
    simp [← two_mul, pow_mul]
  have hpow_off :
      (-1 : R[X]) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) = -1 := by
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [show m + 1 + m = 2 * m + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpow_diag, one_mul, hpow_off]
  simp only [b', c', Fin.val_last, map_mul]
  have hbf : b ⟨m, Nat.lt_succ_self m⟩ = b (Fin.last m) := rfl
  have hcf : c ⟨m, Nat.lt_succ_self m⟩ = c (Fin.last m) := rfl
  rw [hbf, hcf]
  ring

end TridiagCharpoly

/-! ### 2. Infinite Tridiagonal Recurrence, Split Identity, and Path Sequences -/

section PathSequences

/-- Recursive characteristic-polynomial sequence for a general infinite tridiagonal matrix
with diagonal `d : ℕ → R`, subdiagonal `b : ℕ → R`, and superdiagonal `c : ℕ → R`. -/
noncomputable def seqCharpoly {R : Type*} [CommRing R] (d b c : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C (d 0)
  | m + 2 =>
    (Polynomial.X - Polynomial.C (d (m + 1))) * seqCharpoly d b c (m + 1) -
      Polynomial.C (b m * c m) * seqCharpoly d b c m

@[simp]
theorem seqCharpoly_zero {R : Type*} [CommRing R] (d b c : ℕ → R) :
    seqCharpoly d b c 0 = 1 := by rfl

@[simp]
theorem seqCharpoly_one {R : Type*} [CommRing R] (d b c : ℕ → R) :
    seqCharpoly d b c 1 = Polynomial.X - Polynomial.C (d 0) := by rfl

@[simp]
theorem seqCharpoly_add_two {R : Type*} [CommRing R] (d b c : ℕ → R) (m : ℕ) :
    seqCharpoly d b c (m + 2) =
      (Polynomial.X - Polynomial.C (d (m + 1))) * seqCharpoly d b c (m + 1) -
        Polynomial.C (b m * c m) * seqCharpoly d b c m := by rfl

/-- Identification of `(Matrix.tridiag m ...).charpoly` with `seqCharpoly d b c m`. -/
theorem charpoly_tridiag_eq_seqCharpoly {R : Type*} [CommRing R]
    (d b c : ℕ → R) (m : ℕ) :
    (Matrix.tridiag m (fun i ↦ d i.1) (fun i ↦ b i.1) (fun i ↦ c i.1)).charpoly =
      seqCharpoly d b c m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [charpoly_tridiag_one]
  | more k ih0 ih1 =>
    rw [charpoly_tridiag_add_two, seqCharpoly_add_two]
    have h1 : Matrix.tridiag (k + 1) (fun i : Fin (k + 1) ↦ d i.castSucc.1)
        (fun i ↦ b (⟨i.1, by omega⟩ : Fin (k + 1)).1)
        (fun i ↦ c (⟨i.1, by omega⟩ : Fin (k + 1)).1) =
        Matrix.tridiag (k + 1) (fun i ↦ d i.1) (fun i ↦ b i.1) (fun i ↦ c i.1) := by
      ext i j; simp [tridiag_apply]
    have h0 : Matrix.tridiag k (fun i : Fin k ↦ d i.castSucc.castSucc.1)
        (fun i ↦ b (⟨i.1, by omega⟩ : Fin (k + 1)).1)
        (fun i ↦ c (⟨i.1, by omega⟩ : Fin (k + 1)).1) =
        Matrix.tridiag k (fun i ↦ d i.1) (fun i ↦ b i.1) (fun i ↦ c i.1) := by
      ext i j; simp [tridiag_apply]
    rw [h1, h0, ih0, ih1]
    simp [Fin.val_last]

/-- `seqCharpoly d b c m` depends only on `d i` (`i < m`) and `b i, c i` (`i + 1 < m`). -/
theorem seqCharpoly_congr_of_lt {R : Type*} [CommRing R]
    {d₁ d₂ b₁ b₂ c₁ c₂ : ℕ → R} {m : ℕ}
    (hd : ∀ i < m, d₁ i = d₂ i)
    (hb : ∀ i, i + 1 < m → b₁ i = b₂ i)
    (hc : ∀ i, i + 1 < m → c₁ i = c₂ i) :
    seqCharpoly d₁ b₁ c₁ m = seqCharpoly d₂ b₂ c₂ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hd 0 (by omega)]
  | more k ih0 ih1 =>
    rw [seqCharpoly_add_two, seqCharpoly_add_two]
    rw [ih0 (fun i hi ↦ hd i (by omega)) (fun i hi ↦ hb i (by omega))
        (fun i hi ↦ hc i (by omega)),
      ih1 (fun i hi ↦ hd i (by omega)) (fun i hi ↦ hb i (by omega))
        (fun i hi ↦ hc i (by omega)),
      hd (k + 1) (by omega), hb k (by omega), hc k (by omega)]

/-- Interior pivot expansion of `seqCharpoly d b c (p + 1 + r)` around index `p`. -/
theorem seqCharpoly_split {R : Type*} [CommRing R]
    (d b c : ℕ → R) (p r : ℕ) :
    seqCharpoly d b c (p + 1 + r) =
      (Polynomial.X - Polynomial.C (d p)) * seqCharpoly d b c p *
          seqCharpoly (fun k ↦ d (p + 1 + k)) (fun k ↦ b (p + 1 + k))
            (fun k ↦ c (p + 1 + k)) r -
        (if 1 ≤ p then
          Polynomial.C (b (p - 1) * c (p - 1)) * seqCharpoly d b c (p - 1) *
            seqCharpoly (fun k ↦ d (p + 1 + k)) (fun k ↦ b (p + 1 + k))
              (fun k ↦ c (p + 1 + k)) r
        else 0) -
        (if 1 ≤ r then
          Polynomial.C (b p * c p) * seqCharpoly d b c p *
            seqCharpoly (fun k ↦ d (p + 2 + k)) (fun k ↦ b (p + 2 + k))
              (fun k ↦ c (p + 2 + k)) (r - 1)
        else 0) := by
  induction r using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.add_zero, seqCharpoly_zero, mul_one]
    split_ifs with h1 <;> try omega
    · obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' h1
      simp only [Nat.add_sub_cancel, seqCharpoly_add_two]; ring
    · have : p = 0 := by omega
      subst this; simp
  | one =>
    simp only [Nat.add_zero, Nat.sub_self, seqCharpoly_zero, mul_one, seqCharpoly_one]
    rw [show p + 1 + 1 = p + 2 by omega, seqCharpoly_add_two]
    split_ifs with h1 h2 <;> try omega
    · obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' h1
      simp only [Nat.add_sub_cancel, seqCharpoly_add_two]; ring
    · have : p = 0 := by omega
      subst this; rw [seqCharpoly_one, seqCharpoly_zero]; ring
  | more k ih0 ih1 =>
    have h0' := ih0
    have h1' := ih1
    rw [show p + 1 + (k + 2) = (p + 1 + k) + 2 by omega, seqCharpoly_add_two]
    have hp1 : p + 1 + k + 1 = p + 1 + (k + 1) := by omega
    rw [hp1, h1', h0']
    rcases k with _ | k'
    · have hsh2 : seqCharpoly (fun j ↦ d (p + 1 + j)) (fun j ↦ b (p + 1 + j))
          (fun j ↦ c (p + 1 + j)) 2 =
          (Polynomial.X - Polynomial.C (d (p + 2))) *
            (Polynomial.X - Polynomial.C (d (p + 1))) -
          Polynomial.C (b (p + 1) * c (p + 1)) := by
        rw [seqCharpoly_add_two, seqCharpoly_one, seqCharpoly_zero, mul_one]
      have hsh3 : seqCharpoly (fun j ↦ d (p + 2 + j)) (fun j ↦ b (p + 2 + j))
          (fun j ↦ c (p + 2 + j)) 1 =
          Polynomial.X - Polynomial.C (d (p + 2)) :=
        seqCharpoly_one _ _ _
      have hsh1' : seqCharpoly (fun j ↦ d (p + 1 + j)) (fun j ↦ b (p + 1 + j))
          (fun j ↦ c (p + 1 + j)) 1 =
          Polynomial.X - Polynomial.C (d (p + 1)) :=
        seqCharpoly_one _ _ _
      simp only [Nat.add_zero, show (0 : ℕ) + 1 = 1 by rfl, show (1 : ℕ) + 1 = 2 by rfl,
        Nat.sub_self, seqCharpoly_zero]
      rw [hsh1', hsh2, hsh3, show p + 1 + 1 = p + 2 by omega]
      split_ifs <;> first | omega | ring
    · have hk11 : k' + 1 + 1 = k' + 2 := by omega
      have hk12 : k' + 1 + 2 = k' + 3 := by omega
      have hk1m : k' + 1 - 1 = k' := by omega
      have hk2m : k' + 2 - 1 = k' + 1 := by omega
      have hk3m : k' + 3 - 1 = k' + 2 := by omega
      have hsh1 : seqCharpoly (fun j ↦ d (p + 1 + j)) (fun j ↦ b (p + 1 + j))
          (fun j ↦ c (p + 1 + j)) (k' + 3) =
          (Polynomial.X - Polynomial.C (d (p + 1 + (k' + 2)))) *
            seqCharpoly (fun j ↦ d (p + 1 + j)) (fun j ↦ b (p + 1 + j))
              (fun j ↦ c (p + 1 + j)) (k' + 2) -
          Polynomial.C (b (p + 1 + (k' + 1)) * c (p + 1 + (k' + 1))) *
            seqCharpoly (fun j ↦ d (p + 1 + j)) (fun j ↦ b (p + 1 + j))
              (fun j ↦ c (p + 1 + j)) (k' + 1) :=
        seqCharpoly_add_two _ _ _ (k' + 1)
      have hsh2 : seqCharpoly (fun j ↦ d (p + 2 + j)) (fun j ↦ b (p + 2 + j))
          (fun j ↦ c (p + 2 + j)) (k' + 2) =
          (Polynomial.X - Polynomial.C (d (p + 1 + (k' + 2)))) *
            seqCharpoly (fun j ↦ d (p + 2 + j)) (fun j ↦ b (p + 2 + j))
              (fun j ↦ c (p + 2 + j)) (k' + 1) -
          Polynomial.C (b (p + 1 + (k' + 1)) * c (p + 1 + (k' + 1))) *
            seqCharpoly (fun j ↦ d (p + 2 + j)) (fun j ↦ b (p + 2 + j))
              (fun j ↦ c (p + 2 + j)) k' := by
        rw [seqCharpoly_add_two]
        have heq1 : p + 2 + (k' + 1) = p + 1 + (k' + 2) := by omega
        have heq2 : p + 2 + k' = p + 1 + (k' + 1) := by omega
        rw [heq1, heq2]
      rw [hk11, hk12, hk1m, hk2m, hk3m, show k' + 1 + 1 + 1 = k' + 3 by omega, hsh1, hsh2]
      split_ifs <;> first | omega | ring

/-- Boundary pseudo-Toeplitz polynomial sequence `ψ_m` for the leading principal submatrices
of `(pathGraph n).lapMatrix ℝ`: `ψ_0 = 1`, `ψ_1 = X - 1`, and
`ψ_{m+2} = (X - 2) ψ_{m+1} - ψ_m`. -/
noncomputable def pathBoundaryPsi : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X - 1
  | m + 2 => (Polynomial.X - 2) * pathBoundaryPsi (m + 1) - pathBoundaryPsi m

@[simp]
theorem pathBoundaryPsi_zero : pathBoundaryPsi 0 = 1 := by rfl

@[simp]
theorem pathBoundaryPsi_one : pathBoundaryPsi 1 = Polynomial.X - 1 := by rfl

@[simp]
theorem pathBoundaryPsi_add_two (m : ℕ) :
    pathBoundaryPsi (m + 2) =
      (Polynomial.X - 2) * pathBoundaryPsi (m + 1) - pathBoundaryPsi m := by rfl

/-- Explicit value `ψ_2 = (X - 2)(X - 1) - 1`. -/
theorem pathBoundaryPsi_two :
    pathBoundaryPsi 2 = (Polynomial.X - 2) * (Polynomial.X - 1) - 1 := by rfl

/-- `ℤ`-indexed extension of `pathBoundaryPsi`, taking value `0` on negative integers. -/
noncomputable def pathBoundaryPsiNeg (k : ℤ) : ℝ[X] :=
  if 0 ≤ k then pathBoundaryPsi k.toNat else 0

/-- Definitional unfolding of `pathBoundaryPsiNeg`. -/
theorem pathBoundaryPsiNeg_def (k : ℤ) :
    pathBoundaryPsiNeg k = if 0 ≤ k then pathBoundaryPsi k.toNat else 0 := by rfl

@[simp]
theorem pathBoundaryPsiNeg_ofNat (m : ℕ) :
    pathBoundaryPsiNeg (m : ℤ) = pathBoundaryPsi m := by
  simp [pathBoundaryPsiNeg_def]

@[simp]
theorem pathBoundaryPsiNeg_neg (k : ℤ) (hk : k < 0) : pathBoundaryPsiNeg k = 0 := by
  simp [pathBoundaryPsiNeg_def, not_le.mpr hk]

/-- Interior Toeplitz characteristic polynomial sequence `φ_m` for contiguous interior
principal submatrices of `(pathGraph n).lapMatrix ℝ`: `φ_0 = 1`, `φ_1 = X - 2`, and
`φ_{m+2} = (X - 2) φ_{m+1} - φ_m`. -/
noncomputable def pathInteriorPhi : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X - 2
  | m + 2 => (Polynomial.X - 2) * pathInteriorPhi (m + 1) - pathInteriorPhi m

@[simp]
theorem pathInteriorPhi_zero : pathInteriorPhi 0 = 1 := by rfl

@[simp]
theorem pathInteriorPhi_one : pathInteriorPhi 1 = Polynomial.X - 2 := by rfl

@[simp]
theorem pathInteriorPhi_add_two (m : ℕ) :
    pathInteriorPhi (m + 2) =
      (Polynomial.X - 2) * pathInteriorPhi (m + 1) - pathInteriorPhi m := by rfl

/-- `ℤ`-indexed signed extension of `pathInteriorPhi`, setting `φ_{-1} = 0` and
`φ_{-2} = -1` so adjacent double perturbations (`m = 0`) match separated ones (`m ≥ 1`). -/
noncomputable def pathInteriorPhiSigned (k : ℤ) : ℝ[X] :=
  if 0 ≤ k then pathInteriorPhi k.toNat
  else if k = -2 then -1
  else 0

/-- Definitional unfolding of `pathInteriorPhiSigned`. -/
theorem pathInteriorPhiSigned_def (k : ℤ) :
    pathInteriorPhiSigned k =
      if 0 ≤ k then pathInteriorPhi k.toNat else if k = -2 then -1 else 0 := by rfl

@[simp]
theorem pathInteriorPhiSigned_ofNat (m : ℕ) :
    pathInteriorPhiSigned (m : ℤ) = pathInteriorPhi m := by
  simp [pathInteriorPhiSigned_def]

@[simp]
theorem pathInteriorPhiSigned_neg_one : pathInteriorPhiSigned (-1) = 0 := by
  simp [pathInteriorPhiSigned_def]

@[simp]
theorem pathInteriorPhiSigned_neg_two : pathInteriorPhiSigned (-2) = -1 := by
  simp [pathInteriorPhiSigned_def]

/-- Representation of `pathBoundaryPsi` via `seqCharpoly` with diagonal `(1, 2, 2, ...)`. -/
theorem pathBoundaryPsi_eq_seqCharpoly (m : ℕ) :
    pathBoundaryPsi m =
      seqCharpoly (fun i ↦ if i = 0 then (1 : ℝ) else 2) (fun _ ↦ -1) (fun _ ↦ -1) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [pathBoundaryPsi_add_two, seqCharpoly_add_two, ih0, ih1]
    have h1 : (if k + 1 = 0 then (1 : ℝ) else 2) = 2 := by simp
    rw [h1]
    norm_num [Polynomial.C_ofNat]

/-- Representation of `pathInteriorPhi` via `seqCharpoly` with constant diagonal `2`. -/
theorem pathInteriorPhi_eq_seqCharpoly (m : ℕ) :
    pathInteriorPhi m = seqCharpoly (fun _ ↦ (2 : ℝ)) (fun _ ↦ -1) (fun _ ↦ -1) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp; norm_num [Polynomial.C_ofNat]
  | more k ih0 ih1 =>
    rw [pathInteriorPhi_add_two, seqCharpoly_add_two, ih0, ih1]
    norm_num [Polynomial.C_ofNat]

/-- Relation `ψ_m = φ_m + φ_{m - 1}` for all `1 ≤ m`. -/
theorem pathBoundaryPsi_eq_add_pathInteriorPhi {m : ℕ} (hm : 1 ≤ m) :
    pathBoundaryPsi m = pathInteriorPhi m + pathInteriorPhi (m - 1) := by
  have haux : ∀ k : ℕ,
      pathBoundaryPsi (k + 1) = pathInteriorPhi (k + 1) + pathInteriorPhi k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp; ring
    | one => rw [pathBoundaryPsi_add_two, pathInteriorPhi_add_two]; simp; ring
    | more j ih0 ih1 =>
      have hj2 : j + 2 + 1 = (j + 1) + 2 := by omega
      have hj1 : j + 1 + 1 = j + 2 := by omega
      have hphi : pathInteriorPhi (j + 3) =
          (Polynomial.X - 2) * pathInteriorPhi (j + 2) - pathInteriorPhi (j + 1) :=
        pathInteriorPhi_add_two (j + 1)
      have hphi2 : pathInteriorPhi (j + 2) =
          (Polynomial.X - 2) * pathInteriorPhi (j + 1) - pathInteriorPhi j :=
        pathInteriorPhi_add_two j
      rw [hj2, pathBoundaryPsi_add_two, hj1, ih1, ih0, show j + 1 + 2 = j + 3 by omega, hphi,
        hphi2]
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using haux k

/-- Trailing-boundary invariance: `seqCharpoly` with diagonal `(2, ..., 2, 1)` equals
`pathBoundaryPsi m`. -/
theorem pathBoundaryPsi_rev_eq (m : ℕ) :
    seqCharpoly (fun k ↦ if k + 1 = m then (1 : ℝ) else 2) (fun _ ↦ -1) (fun _ ↦ -1) m =
      pathBoundaryPsi m := by
  rcases m with _ | m'
  · simp
  · rcases m' with _ | m''
    · simp [seqCharpoly_one]
    · rw [seqCharpoly_add_two]
      have h1 : (if m'' + 1 + 1 = m'' + 1 + 1 then (1 : ℝ) else 2) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      have h0 : seqCharpoly (fun k ↦ if k + 1 = m'' + 1 + 1 then (1 : ℝ) else 2)
          (fun _ ↦ -1) (fun _ ↦ -1) m'' = pathInteriorPhi m'' := by
        rw [pathInteriorPhi_eq_seqCharpoly]
        exact seqCharpoly_congr_of_lt
          (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have h1' : seqCharpoly (fun k ↦ if k + 1 = m'' + 1 + 1 then (1 : ℝ) else 2)
          (fun _ ↦ -1) (fun _ ↦ -1) (m'' + 1) = pathInteriorPhi (m'' + 1) := by
        rw [pathInteriorPhi_eq_seqCharpoly]
        exact seqCharpoly_congr_of_lt
          (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      rw [h1, h0, h1']
      have hrec : pathBoundaryPsi (m'' + 2) =
          (Polynomial.X - 1) * pathInteriorPhi (m'' + 1) - pathInteriorPhi m'' := by
        rw [pathBoundaryPsi_eq_add_pathInteriorPhi (by omega), pathInteriorPhi_add_two]
        rw [show m'' + 1 + 1 - 1 = m'' + 1 by omega]
        ring
      rw [hrec]
      simp only [mul_neg, neg_neg, mul_one, map_one]
      ring

/-- Degree of vertex `i` in `pathGraph n` (`2 ≤ n`): `1` at the two endpoints and `2` in the
interior. -/
theorem pathGraph_degree_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ((pathGraph n).degree i : ℝ) = if i.1 = 0 ∨ i.1 + 1 = n then 1 else 2 := by
  have hcard : (pathGraph n).degree i = if i.1 = 0 ∨ i.1 + 1 = n then 1 else 2 := by
    rw [SimpleGraph.degree]
    by_cases h0 : i.1 = 0
    · have hset : (pathGraph n).neighborFinset i = {⟨1, by omega⟩} := by
        ext j
        simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h0) h]
    · by_cases hlast : i.1 + 1 = n
      · have hset : (pathGraph n).neighborFinset i = {⟨n - 2, by omega⟩} := by
          ext j
          simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [hset, Finset.card_singleton, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hlast) h]
      · have hne : (⟨i.1 - 1, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hset : (pathGraph n).neighborFinset i =
            {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
          ext j
          simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hset, Finset.card_pair hne,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨h0, hlast⟩)]
  rw [hcard]
  split_ifs <;> norm_num

/-- Representation of `(pathGraph n).lapMatrix ℝ` (`2 ≤ n`) as `Matrix.tridiag`. -/
theorem lapMatrix_pathGraph_eq_tridiag {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).lapMatrix ℝ =
      Matrix.tridiag n (fun i ↦ if i.1 = 0 ∨ i.1 + 1 = n then (1 : ℝ) else 2)
        (fun _ ↦ -1) (fun _ ↦ -1) := by
  ext i j
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply, tridiag_apply]
  by_cases hij : i = j
  · subst hij
    simp [pathGraph_degree_eq hn i]
  · simp only [hij, ↓reduceIte, zero_sub]
    by_cases h1 : i.1 + 1 = j.1
    · have hadj : (pathGraph n).Adj i j := by rw [pathGraph_adj]; left; exact h1
      simp [h1, hadj]
    · by_cases h2 : j.1 + 1 = i.1
      · have hadj : (pathGraph n).Adj i j := by rw [pathGraph_adj]; right; exact h2
        simp [h1, h2, hadj]
      · have hnadj : ¬ (pathGraph n).Adj i j := by
          rw [pathGraph_adj]; omega
        simp [h1, h2, hnadj]

end PathSequences

end Papers.arxiv_2406_05512
