module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v1,
   https://arxiv.org/abs/2406.06942v1, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TubalTensor.Algebra

/-!
# Finite-Difference Tensor Algebras: Statement Discrepancy, Counterexamples, and Closed Forms

Formalization of Appendix B (`\label{sec:underlyingStructure}`, Table 2
`\label{tab:underlyingStructure}`, Row 4: Finite Difference) of Elizabeth Newman and Katherine
Keegan, *Optimal Matrix-Mimetic Tensor Algebras via Variable Projection* (`arXiv:2406.06942`),
analyzing the underlying matrix subalgebra `TubalArray.tubalAlgMatrix D a` induced by both upper-
and lower-bidiagonal conventions of the finite-difference matrix `D = bidiag(1, -1)`.

## Main declarations

* **Upper band extraction and bidiagonal difference matrices**:
  * `triuBand`, `upperTriOnes`, `upperBidiagDiff`, `lowerBidiagDiff`.
  * `det_upperTriOnes`, `det_upperBidiagDiff`, `det_lowerBidiagDiff`, `inv_upperBidiagDiff`,
    `inv_upperTriOnes`, `inv_lowerBidiagDiff`: unimodularity and exact triangular inverses.
* **Candidate formula from Table 2, Row 4 and universal non-commutativity obstruction**:
  * `paperFiniteDiffFormula`, `paperFiniteDiffFormula_fin_three`: the displayed matrix family
    `2 • triuBand (Matrix.vecMulVec 1 a) 0 - Matrix.diagonal a` matching
    `[[a 0, 2 * a 1, 2 * a 2], [0, a 1, 2 * a 2], [0, 0, a 2]]` at `n = 3`.
  * `paperFiniteDiffFormula_mul_ne_comm`,
    `not_exists_isUnit_det_forall_tubalAlgMatrix_eq_paperFiniteDiffFormula`: for every `n ≥ 2`
    over any characteristic-zero commutative ring `R`, `paperFiniteDiffFormula` fails to commute
    on the first two standard basis tubes, so no invertible matrix `M` realizes it via
    `TubalArray.tubalAlgMatrix M`.
* **Direct `Fin 3` counterexamples over `ℝ` and sharp repaired closed-form algebras**:
  * `tubalAlgMatrix_upperBidiagDiff`, `tubalAlgMatrix_upperBidiagDiff_fin_three`,
    `tubalAlgMatrix_lowerBidiagDiff`, `tubalAlgMatrix_lowerBidiagDiff_fin_three`: exact closed-form
    underlying algebras for all `n : ℕ` over any commutative ring `R`, plus `3 × 3` specializations.
  * `tubalAlgMatrix_upperBidiagDiff_ne_paperFiniteDiffFormula_fin_three`,
    `tubalAlgMatrix_lowerBidiagDiff_ne_paperFiniteDiffFormula_fin_three`: concrete `3 × 3`
    counterexamples over `ℝ` at `a = ![1, 1, 0]` under both bidiagonal conventions.
  * `exists_distinct_finiteDiff_tubalAlgMatrix_fin_three_real`: non-vacuity witness on `Fin 3`
    over `ℝ`.

## Source correspondence

* `sections/S_01_underlying_algebra.tex` (`arXiv:2406.06942`):
  * Appendix B (`\label{sec:underlyingStructure}`, Table 2 `\label{tab:underlyingStructure}`,
    Row 4, line 27): `triuBand`, `upperBidiagDiff`, `lowerBidiagDiff`, `paperFiniteDiffFormula`,
    `tubalAlgMatrix_upperBidiagDiff`, `tubalAlgMatrix_upperBidiagDiff_fin_three`,
    `tubalAlgMatrix_lowerBidiagDiff`, `tubalAlgMatrix_lowerBidiagDiff_fin_three`.

## Formalization notes

* **Statement discrepancy in Appendix B, Table 2, Row 4**
  (`sections/S_01_underlying_algebra.tex`, line 27,
  `arXiv:2406.06942`):
  1. Apart from a minor typographical `\bfb` in `2 \myTriu(\bfb \mathbf{1}\bfa^\top) - \diag(\bfa)`,
     the displayed candidate `2 \myTriu(\mathbf{1}\bfa^\top) - \diag(\bfa)` (with `3 × 3` display
     `[[a₁, 2a₂, 2a₃], [0, a₂, 2a₃], [0, 0, a₃]]`) differs from `R_D[a] = D⁻¹ diag(D a) D` under
     both upper and lower conventions of `\bfD = \myBidiag(1, -1)`: at `a = ![1, 1, 0]` on `Fin 3`
     over `ℝ`, `R_D[a]` has `(0, 0)`-entry `0 ≠ 1` in the upper convention and `(0, 1)`-entry
     `0 ≠ 2` in the lower convention.
  2. More generally, for every `n ≥ 2` over any `[CommRing R] [CharZero R]`, the matrices
     `paperFiniteDiffFormula a` do not commute on `e₀` and `e₁` (`(A * B) 0 1 = 2` while
     `(B * A) 0 1 = 0`), whereas `TubalArray.tubalAlgMatrix M` is commutative for every invertible
     `M`; hence no invertible `M` realizes the displayed formula.
  3. The exact closed-form algebras `tubalAlgMatrix_upperBidiagDiff` and
     `tubalAlgMatrix_lowerBidiagDiff` (and their `3 × 3` specializations) are proved for all
     `n : ℕ` over any commutative ring `R`.
-/

@[expose] public section

namespace Papers.arxiv_2406_06942

open TubalTensor TubalTensor.TubalArray Matrix
open scoped Matrix

/-! ### 1. Upper Band Extraction, Backward-Summation Matrix, and Bidiagonal Differences -/

section BidiagonalMatrices

/-- Upper-triangular band extraction `triuBand A k`: retains entries `(i, j)` with
`k ≤ (j.val : ℤ) - (i.val : ℤ)` (`k = 0` is the main diagonal; `k = 1` is the first
superdiagonal). -/
def triuBand {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun (i j : Fin n) ↦ if k ≤ (j.val : ℤ) - (i.val : ℤ) then A i j else 0

theorem triuBand_def {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) (k : ℤ) :
    triuBand A k =
      Matrix.of fun (i j : Fin n) ↦ if k ≤ (j.val : ℤ) - (i.val : ℤ) then A i j else 0 := rfl

@[simp, grind =] theorem triuBand_apply {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℤ) (i j : Fin n) :
    triuBand A k i j = if k ≤ (j.val : ℤ) - (i.val : ℤ) then A i j else 0 := rfl

/-- Upper-triangular all-ones backward-summation matrix `upperTriOnes n R`, with `1` for `i ≤ j`
and `0` otherwise. -/
def upperTriOnes (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0

theorem upperTriOnes_def (n : ℕ) (R : Type*) [Zero R] [One R] :
    upperTriOnes n R = Matrix.of fun i j ↦ if i ≤ j then 1 else 0 := rfl

@[simp, grind =] theorem upperTriOnes_apply (n : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    upperTriOnes n R i j = if i ≤ j then 1 else 0 := rfl

/-- Lower-bidiagonal backward-difference matrix `lowerBidiagDiff n R`, with `1` on the main
diagonal (`i = j`), `-1` on the first subdiagonal (`i.val = j.val + 1`), and `0` elsewhere. -/
def lowerBidiagDiff (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if i.val = j.val + 1 then -1 else 0

theorem lowerBidiagDiff_def (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R] :
    lowerBidiagDiff n R =
      Matrix.of fun i j ↦ if i = j then 1 else if i.val = j.val + 1 then -1 else 0 := rfl

@[simp, grind =] theorem lowerBidiagDiff_apply (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R]
    (i j : Fin n) :
    lowerBidiagDiff n R i j = if i = j then 1 else if i.val = j.val + 1 then -1 else 0 := rfl

/-- Upper-bidiagonal forward-difference matrix `upperBidiagDiff n R`, with `1` on the main
diagonal (`i = j`), `-1` on the first superdiagonal (`j.val = i.val + 1`), and `0` elsewhere. -/
def upperBidiagDiff (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i = j then 1 else if j.val = i.val + 1 then -1 else 0

theorem upperBidiagDiff_def (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R] :
    upperBidiagDiff n R =
      Matrix.of fun i j ↦ if i = j then 1 else if j.val = i.val + 1 then -1 else 0 := rfl

@[simp, grind =] theorem upperBidiagDiff_apply (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R]
    (i j : Fin n) :
    upperBidiagDiff n R i j = if i = j then 1 else if j.val = i.val + 1 then -1 else 0 := rfl

@[simp, grind =] theorem transpose_lowerBidiagDiff (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R] :
    (lowerBidiagDiff n R)ᵀ = upperBidiagDiff n R := by
  ext i j; simp [eq_comm]

@[simp, grind =] theorem transpose_upperBidiagDiff (n : ℕ) (R : Type*) [Zero R] [One R] [Neg R] :
    (upperBidiagDiff n R)ᵀ = lowerBidiagDiff n R := by
  ext i j; simp [eq_comm]

private lemma mul_lowerBidiagDiff_apply {n : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (A * lowerBidiagDiff n R) i j =
      A i j - if h : j.val + 1 < n then A i ⟨j.val + 1, h⟩ else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · let j' : Fin n := ⟨j.val + 1, h⟩
    have hjj' : j ≠ j' := fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp [j'] at hv; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjj'.symm, Finset.mem_univ j'⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase j).erase j', A i k * lowerBidiagDiff n R k j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases Finset.mem_erase.mp hk with ⟨hkj', hk2⟩
      have hkval : k.val ≠ j.val + 1 := fun hv ↦ hkj' (Fin.ext hv)
      simp [(Finset.mem_erase.mp hk2).1, hkval]
    rw [hrest, add_zero]
    have hj'ne : j' ≠ j := hjj'.symm
    simp only [lowerBidiagDiff_apply, ↓reduceIte, mul_one, hj'ne, j', mul_neg, sub_eq_add_neg]
  · rw [sub_zero, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; have hkval : k.val ≠ j.val + 1 := by have := k.isLt; omega
      simp [hkj, hkval]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))

private lemma mul_upperBidiagDiff_apply {n : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (A * upperBidiagDiff n R) i j =
      A i j - if 0 < j.val then A i ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
        else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · let j' : Fin n := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hjj' : j ≠ j' := fun heq ↦ by have hv := congr_arg Fin.val heq; dsimp [j'] at hv; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjj'.symm, Finset.mem_univ j'⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase j).erase j', A i k * upperBidiagDiff n R k j = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rcases Finset.mem_erase.mp hk with ⟨hkj', hk2⟩
      have hkval : j.val ≠ k.val + 1 := fun hv ↦ hkj' (Fin.ext (by dsimp [j']; omega))
      simp [(Finset.mem_erase.mp hk2).1, hkval]
    rw [hrest, add_zero]
    have hj'ne : j' ≠ j := hjj'.symm
    have hj'add : j.val = j'.val + 1 := by dsimp [j']; omega
    rw [upperBidiagDiff_apply, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, mul_one,
      upperBidiagDiff_apply, ite_eq_right_iff.mpr fun hc ↦ (hj'ne hc).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc hj'add).elim, mul_neg, mul_one, sub_eq_add_neg]
  · rw [sub_zero, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; have hkval : j.val ≠ k.val + 1 := by omega
      simp [hkj, hkval]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))

section CommRingBidiag
variable (n : ℕ) (R : Type*) [CommRing R]

/-- The upper all-ones matrix `upperTriOnes n R` is unimodular: `(upperTriOnes n R).det = 1`. -/
@[simp, grind =] theorem det_upperTriOnes : (upperTriOnes n R).det = 1 := by
  have hlow : (upperTriOnes n R)ᵀ.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij; simp [not_le.mpr hij']
  rw [← Matrix.det_transpose, Matrix.det_of_isLowerTriangular _ hlow]; simp

/-- `upperTriOnes n R` has unit determinant over any commutative ring. -/
theorem isUnit_det_upperTriOnes : IsUnit (upperTriOnes n R).det := by simp

/-- The lower-bidiagonal difference matrix `lowerBidiagDiff n R` has determinant `1`. -/
@[simp, grind =] theorem det_lowerBidiagDiff : (lowerBidiagDiff n R).det = 1 := by
  have hlow : (lowerBidiagDiff n R).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    have hval : i.val ≠ j.val + 1 := by have := Fin.lt_def.mp hij'; omega
    simp [hij'.ne, hval]
  rw [Matrix.det_of_isLowerTriangular _ hlow]; simp

/-- `lowerBidiagDiff n R` has unit determinant over any commutative ring. -/
theorem isUnit_det_lowerBidiagDiff : IsUnit (lowerBidiagDiff n R).det := by simp

/-- The upper-bidiagonal difference matrix `upperBidiagDiff n R` has determinant `1`. -/
@[simp, grind =] theorem det_upperBidiagDiff : (upperBidiagDiff n R).det = 1 := by
  rw [← transpose_lowerBidiagDiff, Matrix.det_transpose, det_lowerBidiagDiff]

/-- `upperBidiagDiff n R` has unit determinant over any commutative ring. -/
theorem isUnit_det_upperBidiagDiff : IsUnit (upperBidiagDiff n R).det := by simp

/-- `(upperTriOnes n R)ᵀ * lowerBidiagDiff n R = 1` over any commutative ring. -/
theorem transpose_upperTriOnes_mul_lowerBidiagDiff :
    (upperTriOnes n R)ᵀ * lowerBidiagDiff n R = 1 := by
  ext i j; rw [mul_lowerBidiagDiff_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, upperTriOnes_apply, Fin.le_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_lt : i.val < j.val := Fin.lt_def.mp hij
    split_ifs with h1 h2 h3 <;> try omega
    all_goals simp
  · simp only [le_refl, ↓reduceIte]; split_ifs with h1 h2 <;> [omega; simp; simp]
  · have hji_lt : j.val < i.val := Fin.lt_def.mp hji
    have hlt : j.val + 1 < n := Nat.lt_of_le_of_lt hji_lt i.isLt
    simp only [hji_lt.le, ↓reduceIte, hlt, dite_true, hji.ne']
    split_ifs with h2 <;> [simp; omega]

/-- `lowerBidiagDiff n R * (upperTriOnes n R)ᵀ = 1` over any commutative ring. -/
theorem lowerBidiagDiff_mul_transpose_upperTriOnes :
    lowerBidiagDiff n R * (upperTriOnes n R)ᵀ = 1 :=
  mul_eq_one_comm.mp (transpose_upperTriOnes_mul_lowerBidiagDiff n R)

/-- `upperBidiagDiff n R * upperTriOnes n R = 1` over any commutative ring. -/
theorem upperBidiagDiff_mul_upperTriOnes : upperBidiagDiff n R * upperTriOnes n R = 1 := by
  rw [← transpose_lowerBidiagDiff, ← Matrix.transpose_transpose (upperTriOnes n R),
    ← Matrix.transpose_mul, transpose_upperTriOnes_mul_lowerBidiagDiff, Matrix.transpose_one]

/-- `upperTriOnes n R * upperBidiagDiff n R = 1` over any commutative ring. -/
theorem upperTriOnes_mul_upperBidiagDiff : upperTriOnes n R * upperBidiagDiff n R = 1 :=
  mul_eq_one_comm.mp (upperBidiagDiff_mul_upperTriOnes n R)

/-- Explicit inverse `(lowerBidiagDiff n R)⁻¹ = (upperTriOnes n R)ᵀ`. -/
@[simp, grind =] theorem inv_lowerBidiagDiff : (lowerBidiagDiff n R)⁻¹ = (upperTriOnes n R)ᵀ :=
  Matrix.inv_eq_right_inv (lowerBidiagDiff_mul_transpose_upperTriOnes n R)

/-- Explicit inverse `(upperBidiagDiff n R)⁻¹ = upperTriOnes n R`. -/
@[simp, grind =] theorem inv_upperBidiagDiff : (upperBidiagDiff n R)⁻¹ = upperTriOnes n R :=
  Matrix.inv_eq_right_inv (upperBidiagDiff_mul_upperTriOnes n R)

/-- Explicit inverse `(upperTriOnes n R)⁻¹ = upperBidiagDiff n R`. -/
@[simp, grind =] theorem inv_upperTriOnes : (upperTriOnes n R)⁻¹ = upperBidiagDiff n R :=
  Matrix.inv_eq_right_inv (upperTriOnes_mul_upperBidiagDiff n R)

end CommRingBidiag
end BidiagonalMatrices

/-! ### 2. Candidate Formula from Appendix B, Row 4 & Non-Commutativity Obstruction -/

section CandidateFormulaAndImpossibility

/-- Candidate finite-difference matrix formula
`(2 : R) • triuBand (Matrix.vecMulVec 1 a) 0 - Matrix.diagonal a`, matching
`[[a 0, 2 * a 1, 2 * a 2], [0, a 1, 2 * a 2], [0, 0, a 2]]` at `n = 3`. -/
def paperFiniteDiffFormula {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  (2 : R) • triuBand (Matrix.vecMulVec (1 : Fin n → R) a) 0 - Matrix.diagonal a

theorem paperFiniteDiffFormula_def {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    paperFiniteDiffFormula a =
      (2 : R) • triuBand (Matrix.vecMulVec (1 : Fin n → R) a) 0 - Matrix.diagonal a := rfl

@[simp, grind =] theorem paperFiniteDiffFormula_apply {n : ℕ} {R : Type*} [CommRing R]
    (a : Fin n → R) (i j : Fin n) :
    paperFiniteDiffFormula a i j = if i < j then 2 * a j else if i = j then a i else 0 := by
  rw [paperFiniteDiffFormula_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, triuBand_apply, Matrix.vecMulVec_apply,
    Pi.one_apply, one_mul, smul_eq_mul, Matrix.diagonal_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, hij.le, hij.ne]
  · simp only [lt_irrefl, ↓reduceIte, sub_self, le_refl]; ring
  · simp [not_lt.mpr hji.le, not_le.mpr hji, hji.ne']

/-- At `n = 3`, `paperFiniteDiffFormula a` equals
`[[a 0, 2 * a 1, 2 * a 2], [0, a 1, 2 * a 2], [0, 0, a 2]]`. -/
theorem paperFiniteDiffFormula_fin_three {R : Type*} [CommRing R] (a : Fin 3 → R) :
    paperFiniteDiffFormula a =
      Matrix.of ![![a 0, 2 * a 1, 2 * a 2], ![0, a 1, 2 * a 2], ![0, 0, a 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For every `n ≥ 2` and any characteristic-zero commutative ring `R`, `paperFiniteDiffFormula`
fails to commute on the first two standard basis vectors `Pi.single i₀ 1` and `Pi.single i₁ 1`. -/
theorem paperFiniteDiffFormula_mul_ne_comm {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R]
    [CharZero R] :
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    paperFiniteDiffFormula (Pi.single i₀ (1 : R)) *
        paperFiniteDiffFormula (Pi.single i₁ (1 : R)) ≠
      paperFiniteDiffFormula (Pi.single i₁ (1 : R)) *
        paperFiniteDiffFormula (Pi.single i₀ (1 : R)) := by
  intro i₀ i₁ hcomm
  have hi₀₁ : i₀ < i₁ := Fin.lt_def.mpr (by dsimp [i₀, i₁]; omega)
  have hentry := congr_fun (congr_fun hcomm i₀) i₁
  have hlhs : (paperFiniteDiffFormula (Pi.single i₀ (1 : R)) *
      paperFiniteDiffFormula (Pi.single i₁ (1 : R))) i₀ i₁ = 2 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
    · simp [hi₀₁]
    · intro k _ hk
      have hzero : paperFiniteDiffFormula (Pi.single i₀ (1 : R)) i₀ k = 0 := by
        rw [paperFiniteDiffFormula_apply]; split_ifs with hlt heq
        · simp [Pi.single_eq_of_ne hk]
        · exact False.elim (hk heq.symm)
        · rfl
      rw [hzero, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
  have hrhs : (paperFiniteDiffFormula (Pi.single i₁ (1 : R)) *
      paperFiniteDiffFormula (Pi.single i₀ (1 : R))) i₀ i₁ = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hzero : paperFiniteDiffFormula (Pi.single i₀ (1 : R)) k i₁ = 0 := by
      rw [paperFiniteDiffFormula_apply]; split_ifs with hlt heq
      · simp [Pi.single_eq_of_ne hi₀₁.ne']
      · subst heq; simp [Pi.single_eq_of_ne hi₀₁.ne']
      · rfl
    rw [hzero, mul_zero]
  rw [hlhs, hrhs] at hentry; exact two_ne_zero hentry

/-- Universal algebraic impossibility theorem: for every `n ≥ 2` and every characteristic-zero
commutative ring `R`, no invertible matrix `M : Matrix (Fin n) (Fin n) R` satisfies
`∀ a, tubalAlgMatrix M a = paperFiniteDiffFormula a`. -/
theorem not_exists_isUnit_det_forall_tubalAlgMatrix_eq_paperFiniteDiffFormula
    {n : ℕ} (hn : 2 ≤ n) (R : Type*) [CommRing R] [CharZero R] :
    ¬ ∃ M : Matrix (Fin n) (Fin n) R, IsUnit M.det ∧
        ∀ a : Fin n → R, tubalAlgMatrix M a = paperFiniteDiffFormula a := by
  rintro ⟨M, hM, hall⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hcomm := tubalAlgMatrix_mul_comm hM (Pi.single i₀ (1 : R)) (Pi.single i₁ (1 : R))
  rw [hall, hall] at hcomm
  exact paperFiniteDiffFormula_mul_ne_comm hn hcomm

end CandidateFormulaAndImpossibility

/-! ### 3. Direct `Fin 3` Counterexamples over `ℝ` & Repaired Closed-Form Algebras -/

section RepairedFiniteDiff

/-- Exact closed-form underlying tubal algebra matrix for the upper-bidiagonal forward-difference
transform `D = upperBidiagDiff n R` over any commutative ring `R`:
* `0` strictly below the diagonal (`j < i`),
* `(D *ᵥ a) i` on the diagonal (`i = j`),
* `(D *ᵥ a) j - (D *ᵥ a) ⟨j.val - 1, _⟩` strictly above the diagonal (`i < j`). -/
theorem tubalAlgMatrix_upperBidiagDiff {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    tubalAlgMatrix (upperBidiagDiff n R) a = Matrix.of fun i j ↦
      if i < j then
        (upperBidiagDiff n R *ᵥ a) j -
          (upperBidiagDiff n R *ᵥ a)
            ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      else if i = j then
        (upperBidiagDiff n R *ᵥ a) i
      else 0 := by
  rw [tubalAlgMatrix_def, inv_upperBidiagDiff]; ext i j
  rw [mul_upperBidiagDiff_apply, Matrix.of_apply]
  simp only [Matrix.mul_diagonal, upperTriOnes_apply, ite_mul, one_mul, zero_mul, Fin.le_def]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hij_lt : i.val < j.val := Fin.lt_def.mp hij
    have hj_pos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le i.val) hij_lt
    have hij' : i.val ≤ j.val - 1 := by omega
    simp [hij, hij_lt.le, hj_pos, hij']
  · simp only [lt_irrefl, ↓reduceIte, le_refl]
    split_ifs with h1 h2 <;> [omega; simp; simp]
  · have hji_lt : j.val < i.val := Fin.lt_def.mp hji
    have hnot1 : ¬ i.val ≤ j.val := by omega
    simp only [not_lt.mpr hji.le, ↓reduceIte, hji.ne', hnot1, zero_sub, neg_eq_zero]
    split_ifs with h1 h2 <;> [omega; rfl; rfl]

/-- Explicit `3 × 3` repaired matrix form of `tubalAlgMatrix (upperBidiagDiff 3 R) a`. -/
theorem tubalAlgMatrix_upperBidiagDiff_fin_three {R : Type*} [CommRing R] (a : Fin 3 → R) :
    tubalAlgMatrix (upperBidiagDiff 3 R) a = Matrix.of
      ![![a 0 - a 1, -a 0 + 2 * a 1 - a 2, -a 1 + 2 * a 2],
        ![0, a 1 - a 2, -a 1 + 2 * a 2],
        ![0, 0, a 2]] := by
  rw [tubalAlgMatrix_upperBidiagDiff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Exact closed-form underlying tubal algebra matrix for the lower-bidiagonal backward-difference
transform `B = lowerBidiagDiff n R` over any commutative ring `R`:
* `0` strictly above the diagonal (`i < j`),
* `(B *ᵥ a) i` on the diagonal (`i = j`),
* `(B *ᵥ a) j - (B *ᵥ a) ⟨j.val + 1, _⟩` strictly below the diagonal (`j < i`). -/
theorem tubalAlgMatrix_lowerBidiagDiff {n : ℕ} {R : Type*} [CommRing R] (a : Fin n → R) :
    tubalAlgMatrix (lowerBidiagDiff n R) a = Matrix.of fun i j ↦
      if hlt : j < i then
        (lowerBidiagDiff n R *ᵥ a) j -
          (lowerBidiagDiff n R *ᵥ a)
            ⟨j.val + 1, Nat.lt_of_le_of_lt (Fin.lt_def.mp hlt) i.isLt⟩
      else if i = j then
        (lowerBidiagDiff n R *ᵥ a) i
      else 0 := by
  rw [tubalAlgMatrix_def, inv_lowerBidiagDiff]; ext i j
  rw [mul_lowerBidiagDiff_apply, Matrix.of_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, upperTriOnes_apply, ite_mul, one_mul,
    zero_mul, Fin.le_def]
  rcases lt_trichotomy j i with hji | rfl | hij
  · have hji_lt : j.val < i.val := Fin.lt_def.mp hji
    have hj_lt : j.val + 1 < n := Nat.lt_of_le_of_lt hji_lt i.isLt
    have hj'_le : j.val + 1 ≤ i.val := hji_lt
    simp [hji, hji_lt.le, hj_lt, hj'_le]
  · simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte, le_refl]
    split_ifs with h1 h2 <;> [omega; simp; simp]
  · have hij_lt : i.val < j.val := Fin.lt_def.mp hij
    have hnot1 : ¬ j.val ≤ i.val := by omega
    simp only [not_lt.mpr hij.le, ↓reduceDIte, hij.ne, ↓reduceIte, hnot1, zero_sub, neg_eq_zero]
    split_ifs with h1 h2 <;> [omega; rfl; rfl]

/-- Explicit `3 × 3` repaired matrix form of `tubalAlgMatrix (lowerBidiagDiff 3 R) a`. -/
theorem tubalAlgMatrix_lowerBidiagDiff_fin_three {R : Type*} [CommRing R] (a : Fin 3 → R) :
    tubalAlgMatrix (lowerBidiagDiff 3 R) a = Matrix.of
      ![![a 0, 0, 0],
        ![2 * a 0 - a 1, a 1 - a 0, 0],
        ![2 * a 0 - a 1, 2 * a 1 - a 0 - a 2, a 2 - a 1]] := by
  rw [tubalAlgMatrix_lowerBidiagDiff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Direct `3 × 3` counterexample over `ℝ` refuting `paperFiniteDiffFormula` for the
upper-bidiagonal finite-difference matrix `upperBidiagDiff 3 ℝ` at `a = ![1, 1, 0]`. -/
theorem tubalAlgMatrix_upperBidiagDiff_ne_paperFiniteDiffFormula_fin_three :
    tubalAlgMatrix (upperBidiagDiff 3 ℝ) (![1, 1, 0] : Fin 3 → ℝ) ≠
      paperFiniteDiffFormula (![1, 1, 0] : Fin 3 → ℝ) := by
  intro h; have h00 := congr_fun (congr_fun h 0) 0
  rw [tubalAlgMatrix_upperBidiagDiff_fin_three, paperFiniteDiffFormula_fin_three] at h00
  norm_num at h00

/-- Direct `3 × 3` counterexample over `ℝ` refuting `paperFiniteDiffFormula` for the
lower-bidiagonal finite-difference matrix `lowerBidiagDiff 3 ℝ` at `a = ![1, 1, 0]`. -/
theorem tubalAlgMatrix_lowerBidiagDiff_ne_paperFiniteDiffFormula_fin_three :
    tubalAlgMatrix (lowerBidiagDiff 3 ℝ) (![1, 1, 0] : Fin 3 → ℝ) ≠
      paperFiniteDiffFormula (![1, 1, 0] : Fin 3 → ℝ) := by
  intro h; have h01 := congr_fun (congr_fun h 0) 1
  rw [tubalAlgMatrix_lowerBidiagDiff_fin_three, paperFiniteDiffFormula_fin_three] at h01
  norm_num at h01

/-- Non-vacuity witness on `Fin 3` over `ℝ`: `upperBidiagDiff 3 ℝ` and `lowerBidiagDiff 3 ℝ` both
have unit determinant and induce distinct, non-diagonal commuting matrix algebras at
`a = ![1, 3, 2]`. -/
theorem exists_distinct_finiteDiff_tubalAlgMatrix_fin_three_real :
    ∃ a : Fin 3 → ℝ,
      IsUnit (upperBidiagDiff 3 ℝ).det ∧
      IsUnit (lowerBidiagDiff 3 ℝ).det ∧
      tubalAlgMatrix (upperBidiagDiff 3 ℝ) a ≠
        tubalAlgMatrix (lowerBidiagDiff 3 ℝ) a ∧
      ¬ (tubalAlgMatrix (upperBidiagDiff 3 ℝ) a).IsDiag ∧
      ¬ (tubalAlgMatrix (lowerBidiagDiff 3 ℝ) a).IsDiag := by
  refine ⟨![1, 3, 2], isUnit_det_upperBidiagDiff 3 ℝ, isUnit_det_lowerBidiagDiff 3 ℝ,
    ?_, fun hup ↦ ?_, fun hlow ↦ ?_⟩
  · intro h; have h01 := congr_fun (congr_fun h 0) 1
    rw [tubalAlgMatrix_upperBidiagDiff_fin_three, tubalAlgMatrix_lowerBidiagDiff_fin_three] at h01
    norm_num at h01
  · have h01 : tubalAlgMatrix (upperBidiagDiff 3 ℝ) (![1, 3, 2] : Fin 3 → ℝ) 0 1 = 0 :=
      hup (by decide : (0 : Fin 3) ≠ 1)
    rw [tubalAlgMatrix_upperBidiagDiff_fin_three] at h01
    norm_num at h01
  · have h10 : tubalAlgMatrix (lowerBidiagDiff 3 ℝ) (![1, 3, 2] : Fin 3 → ℝ) 1 0 = 0 :=
      hlow (by decide : (1 : Fin 3) ≠ 0)
    rw [tubalAlgMatrix_lowerBidiagDiff_fin_three] at h10
    norm_num at h10

end RepairedFiniteDiff

end Papers.arxiv_2406_06942
