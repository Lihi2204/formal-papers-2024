module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Corbo Esposito, Rosa Fera,
   Francesco Romeo, "OliVier: an Oil and Vinegar based cryptosystem", arXiv:2405.08375v1,
   https://arxiv.org/abs/2405.08375v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08375/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# MinRank Problem and Support Minors Modeling

This module formalizes Subsection 2.2 of Corbo Esposito, Fera, and Romeo (`arXiv:2405.08375v1`):
the MinRank problem, matrix rank factorization `M = R * C`, Support Minors vanishing of all
`(r + 1)`-minors of stacked row matrices `Cⱼ`, bilinear Laplace expansion in MinRank scalars and
maximal minors `c_T`, linearization conditions, optimal column puncturing `n' = 2r + 2`, and
complexity formulas.

## Main declarations

* `Papers.arxiv_2405_08375.IsMinRankSolution`: non-trivial linear combination `∑ᵢ λᵢ Mᵢ` of rank
  at most `r`.
* `Papers.arxiv_2405_08375.rank_le_iff_exists_factorization`: `rank(A) ≤ r` iff `A = R * C` for
  an `m × r` matrix `R` and an `r × n` matrix `C`.
* `Papers.arxiv_2405_08375.stackedRowMatrix`, `supportMinors_det_eq_zero`,
  `supportMinors_bilinear_expansion`, `supportMinors_bilinear_eq_zero_zmod2`: vanishing and Laplace
  bilinear expansion of all `(r + 1)`-minors of `Cⱼ`.
* `Papers.arxiv_2405_08375.minRankLinearizable`, `puncturedWidth_minimal`,
  `supportMinorsComplexity`: Equation `(3)`, minimality of `n' = 2r + 2`,
  and Equation `(4)`.

## Source correspondence

* MinRank problem and Support Minors modeling (`main.tex:429-454`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08375

open scoped Matrix

/-- A non-trivial vector `lam ∈ K^k \ {0}` solves the MinRank instance `(M₁, ..., M_k, r)` if
`rank(∑ᵢ lamᵢ Mᵢ) ≤ r` (`main.tex:430-431`). -/
def IsMinRankSolution {K : Type*} [Field K] {m n k : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) K) (r : ℕ) (lam : Fin k → K) : Prop :=
  lam ≠ 0 ∧ (∑ i : Fin k, lam i • M i).rank ≤ r

lemma isMinRankSolution_iff {K : Type*} [Field K] {m n k : ℕ}
    {M : Fin k → Matrix (Fin m) (Fin n) K} {r : ℕ} {lam : Fin k → K} :
    IsMinRankSolution M r lam ↔ lam ≠ 0 ∧ (∑ i : Fin k, lam i • M i).rank ≤ r := Iff.rfl

/-- Rank factorization (`main.tex:432-436`): `rank(A) ≤ r` if and only if `A = R * C` for an
`m × r` matrix `R` and an `r × n` matrix `C`. -/
theorem rank_le_iff_exists_factorization {K : Type*} [Field K] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    A.rank ≤ r ↔
      ∃ (R : Matrix (Fin m) (Fin r) K) (C : Matrix (Fin r) (Fin n) K), A = R * C := by
  constructor
  · intro hrank
    set W := LinearMap.range A.mulVecLin
    set d := Module.finrank K W
    have hd_le : d ≤ r := hrank
    let bW : Module.Basis (Fin d) K W := Module.finBasis K W
    let R : Matrix (Fin m) (Fin r) K :=
      Matrix.of fun i l ↦ if hl : l.1 < d then (bW ⟨l.1, hl⟩).1 i else 0
    let C : Matrix (Fin r) (Fin n) K :=
      Matrix.of fun l j ↦
        if hl : l.1 < d then
          bW.repr ⟨A.col j, ⟨Pi.single j 1, by simp [Matrix.col]⟩⟩ ⟨l.1, hl⟩
        else 0
    refine ⟨R, C, ?_⟩
    ext i j
    simp only [Matrix.mul_apply, R, C, Matrix.of_apply]
    let colW : W := ⟨A.col j, ⟨Pi.single j 1, by simp [Matrix.col]⟩⟩
    have hexp : A i j = (∑ t : Fin d, bW.repr colW t • bW t).1 i := by
      rw [bW.sum_repr colW]
      rfl
    rw [hexp, Submodule.coe_sum, Finset.sum_apply]
    symm
    have hsplit : (∑ l : Fin r,
        (if hl : l.1 < d then (bW ⟨l.1, hl⟩).1 i else 0) *
          (if hl : l.1 < d then bW.repr colW ⟨l.1, hl⟩ else 0)) =
        ∑ t : Fin d, (bW t).1 i * bW.repr colW t := by
      let emb : Fin d ↪ Fin r := ⟨Fin.castLE hd_le, Fin.castLE_injective hd_le⟩
      have hsub : (∑ l : Fin r,
          (if hl : l.1 < d then (bW ⟨l.1, hl⟩).1 i else 0) *
            (if hl : l.1 < d then bW.repr colW ⟨l.1, hl⟩ else 0)) =
          ∑ l ∈ Finset.univ.map emb,
            (if hl : l.1 < d then (bW ⟨l.1, hl⟩).1 i else 0) *
              (if hl : l.1 < d then bW.repr colW ⟨l.1, hl⟩ else 0) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro l _ hl_not
        have hge : ¬ l.1 < d := fun hlt ↦
          hl_not (Finset.mem_map.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hge]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [emb, t.isLt]
    rw [hsplit]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  · rintro ⟨R, C, rfl⟩
    exact (Matrix.rank_mul_le_left R C).trans (Matrix.rank_le_width R)

/-- The `(r + 1) × n` matrix `Cⱼ` obtained by stacking row `j` of `A` above `C`
(`main.tex:438-443`). -/
def stackedRowMatrix {R : Type*} {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (C : Matrix (Fin r) (Fin n) R) (j : Fin m) :
    Matrix (Fin (r + 1)) (Fin n) R :=
  Matrix.of (Fin.cases (A j) fun i ↦ C i)

@[simp]
lemma stackedRowMatrix_zero {R : Type*} {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (C : Matrix (Fin r) (Fin n) R) (j : Fin m) (col : Fin n) :
    stackedRowMatrix A C j 0 col = A j col := by rfl

@[simp]
lemma stackedRowMatrix_succ {R : Type*} {m r n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (C : Matrix (Fin r) (Fin n) R) (j : Fin m)
    (i : Fin r) (col : Fin n) :
    stackedRowMatrix A C j i.succ col = C i col := by rfl

/-- When `A = R * C`, every `(r + 1) × (r + 1)` minor of `stackedRowMatrix A C j` vanishes
(`main.tex:437-444`). -/
theorem supportMinors_det_eq_zero {K : Type*} [Field K] {m r n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} {R : Matrix (Fin m) (Fin r) K} {C : Matrix (Fin r) (Fin n) K}
    (hA : A = R * C) (j : Fin m) (cols : Fin (r + 1) → Fin n) :
    ((stackedRowMatrix A C j).submatrix id cols).det = 0 := by
  let L : Matrix (Fin (r + 1)) (Fin r) K :=
    Matrix.of (Fin.cases (R j) fun i ↦ Pi.single i 1)
  have hfac : stackedRowMatrix A C j = L * C := by
    ext p q
    refine Fin.cases ?_ (fun i ↦ ?_) p
    · simp [stackedRowMatrix, L, hA, Matrix.mul_apply]
    · simp [stackedRowMatrix, L, Matrix.mul_apply, Pi.single_apply]
  have hrk : ((stackedRowMatrix A C j).submatrix id cols).rank ≤ r := by
    calc ((stackedRowMatrix A C j).submatrix id cols).rank
      _ ≤ (stackedRowMatrix A C j).rank := Matrix.rank_submatrix_le _ _ _
      _ = (L * C).rank := by rw [hfac]
      _ ≤ L.rank := Matrix.rank_mul_le_left L C
      _ ≤ r := Matrix.rank_le_width L
  by_contra hdet
  have hfull := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin] at hfull
  omega

/-- Bilinear Laplace expansion of every `(r + 1)`-minor of `Cⱼ` in terms of the MinRank
coefficients `lam` and the `r`-minors `c_T` of `C` (`main.tex:443-445`). -/
theorem supportMinors_bilinear_expansion {R : Type*} [CommRing R] {m n k r : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) R) (lam : Fin k → R)
    (C : Matrix (Fin r) (Fin n) R) (j : Fin m) (cols : Fin (r + 1) → Fin n) :
    ((stackedRowMatrix (∑ i : Fin k, lam i • M i) C j).submatrix id cols).det =
      ∑ p : Fin (r + 1), (-1 : R) ^ (p : ℕ) *
        (∑ i : Fin k, lam i * M i j (cols p)) *
        (C.submatrix id (cols ∘ p.succAbove)).det := by
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsub : ((stackedRowMatrix (∑ i : Fin k, lam i • M i) C j).submatrix id cols).submatrix
      Fin.succ p.succAbove = C.submatrix id (cols ∘ p.succAbove) := by
    ext u v
    rfl
  rw [hsub]
  simp [Matrix.submatrix_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Over `𝔽₂`, every `(r + 1)`-minor of `Cⱼ` for a factorized MinRank solution
`∑ᵢ lamᵢ Mᵢ = R * C` gives the sign-free bilinear relation
`∑_{p} (∑ᵢ lamᵢ Mᵢ(j, cols p)) c_{cols \ p} = 0`. -/
theorem supportMinors_bilinear_eq_zero_zmod2 {m n k r : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) (ZMod 2)) (lam : Fin k → ZMod 2)
    (R : Matrix (Fin m) (Fin r) (ZMod 2)) (C : Matrix (Fin r) (Fin n) (ZMod 2))
    (hfac : ∑ i : Fin k, lam i • M i = R * C)
    (j : Fin m) (cols : Fin (r + 1) → Fin n) :
    ∑ p : Fin (r + 1),
      (∑ i : Fin k, lam i * M i j (cols p)) *
        (C.submatrix id (cols ∘ p.succAbove)).det = 0 := by
  have h0 : ((stackedRowMatrix (∑ i : Fin k, lam i • M i) C j).submatrix id cols).det = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact supportMinors_det_eq_zero hfac j cols
  rw [← h0, supportMinors_bilinear_expansion]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  rw [hneg1, one_pow, one_mul]

/-- The Support Minors linearization condition `m * binom(n, r + 1) ≥ K * binom(n, r) - 1`, written
without truncated subtraction as `K * binom(n, r) ≤ m * binom(n, r + 1) + 1`
(`main.tex:446-448`). -/
def minRankLinearizable (m n k r : ℕ) : Prop :=
  k * n.choose r ≤ m * n.choose (r + 1) + 1

/-- For `K = m + 1` with `1 ≤ r` and `r + 1 ≤ m`, punctured width `n' = 2r + 2` satisfies
`minRankLinearizable` while `n' = 2r + 1` does not (`main.tex:450`). -/
theorem puncturedWidth_minimal {m r : ℕ} (hr : 1 ≤ r) (hm : r + 1 ≤ m) :
    minRankLinearizable m (2 * r + 2) (m + 1) r ∧
      ¬ minRankLinearizable m (2 * r + 1) (m + 1) r := by
  constructor
  · unfold minRankLinearizable
    have hid : (2 * r + 2).choose (r + 1) * (r + 1) = (2 * r + 2).choose r * (r + 2) := by
      have h := Nat.choose_succ_right_eq (2 * r + 2) r
      simpa [show 2 * r + 2 - r = r + 2 by omega] using h
    have hineq : (m + 1) * (r + 1) ≤ m * (r + 2) := by nlinarith
    have hmul : (m + 1) * (2 * r + 2).choose r * (r + 1) ≤
        m * (2 * r + 2).choose (r + 1) * (r + 1) := by
      calc (m + 1) * (2 * r + 2).choose r * (r + 1)
        _ = (2 * r + 2).choose r * ((m + 1) * (r + 1)) := by ring
        _ ≤ (2 * r + 2).choose r * (m * (r + 2)) := Nat.mul_le_mul_left _ hineq
        _ = m * ((2 * r + 2).choose r * (r + 2)) := by ring
        _ = m * ((2 * r + 2).choose (r + 1) * (r + 1)) := by rw [← hid]
        _ = m * (2 * r + 2).choose (r + 1) * (r + 1) := by ring
    have hle : (m + 1) * (2 * r + 2).choose r ≤ m * (2 * r + 2).choose (r + 1) :=
      Nat.le_of_mul_le_mul_right hmul (by omega)
    omega
  · unfold minRankLinearizable
    have hsym : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
      have h := Nat.choose_symm (show r ≤ 2 * r + 1 by omega)
      have hsub : 2 * r + 1 - r = r + 1 := by omega
      rw [hsub] at h
      exact h
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have hsplit : (2 * (k + 1) + 1).choose (k + 1) =
        (2 * (k + 1)).choose k + (2 * (k + 1)).choose (k + 1) :=
      Nat.choose_succ_succ (2 * (k + 1)) k
    have hp1 : 0 < (2 * (k + 1)).choose k := Nat.choose_pos (by omega)
    have hp2 : 0 < (2 * (k + 1)).choose (k + 1) := Nat.choose_pos (by omega)
    have hgt1 : 2 ≤ (2 * (k + 1) + 1).choose (k + 1) := by omega
    rw [hsym]
    nlinarith

/-- Leading algebraic complexity term `K^3 * (r + 1) * binom(2r + 2, r)^2` of punctured Support
Minors (`main.tex:451-453`). -/
def supportMinorsComplexity (k r : ℕ) : ℕ :=
  k ^ 3 * (r + 1) * ((2 * r + 2).choose r) ^ 2

lemma supportMinorsComplexity_def (k r : ℕ) :
    supportMinorsComplexity k r = k ^ 3 * (r + 1) * ((2 * r + 2).choose r) ^ 2 := by rfl

end Papers.arxiv_2405_08375

end
