module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arturo Niño, María Camila Ramírez, and Armando Reyes, "A first approach to the Burchnall-Chaundy
theory for quadratic algebras having PBW bases", arXiv:2401.10023 (v1),
https://arxiv.org/abs/2401.10023. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.10023/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Papers.arxiv_2401_10023.Basic

/-!
# Determinant Polynomials, Resultants, and Subresultants in $Q(a, b, c)$

This module formalizes determinant polynomials of rectangular matrices over $R[x]$, determinant
polynomials of finite sequences in the quadratic algebra $Q(a, b, c)$, last-column cofactor
expansions with left $R[x]$-multiplication, and the noncommutative $y$-resultant and subresultants.

## Main declarations

- `QuadraticSkewAlgebra.detPolySubmatrix`, `QuadraticSkewAlgebra.detPoly`: determinant polynomial
  $|M| = \sum_{i = 0}^{w - r} \det(M_i) y^i$ of an $r \times w$ matrix $M$ over $R[x]$.
- `QuadraticSkewAlgebra.baseLastZero`, `QuadraticSkewAlgebra.lastColCofactor`,
  `QuadraticSkewAlgebra.lastColDet`: cofactor expansion along the last column with left
  multiplication by elements of $R[x]$.
- `QuadraticSkewAlgebra.detPoly_eq_lastColDet`: equivalence between the determinant polynomial
  $|M|$ and its last-column cofactor expansion.
- `QuadraticSkewAlgebra.seqMatrix`, `QuadraticSkewAlgebra.seqMaxYDeg`,
  `QuadraticSkewAlgebra.seqColWidth`, `QuadraticSkewAlgebra.seqDetPoly`,
  `QuadraticSkewAlgebra.seqDetPoly_eq_lastColDet`: normal-form coefficient matrix $M(G)$,
  determinant polynomial $|G|$ of a sequence $G$ in $Q(a, b, c)$, and its cofactor formula.
- `QuadraticSkewAlgebra.resSeq`, `QuadraticSkewAlgebra.yResultant`,
  `QuadraticSkewAlgebra.resLeftMult₁`, `QuadraticSkewAlgebra.resLeftMult₂`,
  `QuadraticSkewAlgebra.yResultant_eq_resLeftMult`, `QuadraticSkewAlgebra.yResultant_eq_add_mul`:
  the $y$-resultant $\mathrm{Res}(f, g)$ and its Bézout-type left-multiplier identity in
  $Q(a, b, c)$.
- `QuadraticSkewAlgebra.subresSeq`, `QuadraticSkewAlgebra.subresultant`,
  `QuadraticSkewAlgebra.blockRevPerm`, `QuadraticSkewAlgebra.subresultant_zero_eq`: the $l$-th
  subresultant $\mathrm{sRes}_l(f, g)$ and the signed relation between $\mathrm{sRes}_0(f, g)$
  and $\mathrm{Res}(f, g)$.

## Source correspondence

- Section 4:
  - Definition 4.1 (matrix determinant polynomial): `detPolySubmatrix`, `detPoly`.
  - Proposition 4.2: `detPoly_eq_lastColDet`.
  - Definition 4.3 and Proposition 4.4 (sequence determinant polynomial and cofactor formula):
    `seqMatrix`, `seqDetPoly`, `seqDetPoly_eq_lastColDet`.
  - Definition 4.5 (resultant): `resSeq`, `yResultant`.
  - Proposition 4.6 (resultant expansion): `resLeftMult₁`, `resLeftMult₂`,
    `yResultant_eq_resLeftMult`, `yResultant_eq_add_mul`.
  - Definition 4.8 and following remark (subresultants and degree-zero comparison): `subresSeq`,
    `subresultant`, `subresultant_zero_eq`.

## Formalization notes

- In Proposition 4.6 (Section 4), the left multipliers in $\mathrm{Res}(f, g) = F_1 f + F_2 g$
  lie in $Q(a, b, c)$ rather than $R[x]$, because cofactor expansion along the last column
  $(f, y f, \dots, y^{m - 1} f, g, y g, \dots, y^{n - 1} g)^\top$ produces combinations of the form
  $\sum_{k = 0}^{m - 1} c_k(x) y^k f + \sum_{j = 0}^{n - 1} d_j(x) y^j g$; see `resLeftMult₁`,
  `resLeftMult₂`, and `yResultant_eq_resLeftMult`.
- In Definition 4.3 and Proposition 4.4 (as well as the display in Proposition 4.2), an $r \times r$
  determinant has $r - 1$ leading coefficient columns spanning $y$-degrees
  $d, d - 1, \dots, d - r + 2$ (rather than $d - r + 1$, with row $i$ recording the
  $y$-coefficients of $g_i$). When the maximum $y$-degree $d$ satisfies $d + 1 < r$ (which can
  occur for resultant sequences when leading powers of $y$ drop in degree), `seqColWidth` pads
  $M(G)$ on the left with zero higher-degree columns to width $\max(d + 1, r)$, yielding $|G| = 0$
  whenever $1 < r$ (`seqDetPoly_eq_zero_of_maxYDeg_add_one_lt`).
- In the remark following Definition 4.8, reversing the two row blocks $(f, \dots, y^{m - 1} f)$
  and $(g, \dots, y^{n - 1} g)$ introduces the permutation sign
  $(-1)^{m(m - 1)/2 + n(n - 1)/2}$ where $m = \deg_y g$ and $n = \deg_y f$; see
  `subresultant_zero_eq`.
-/

public section

noncomputable section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2401_10023

namespace QuadraticSkewAlgebra

/-! ### Determinant polynomial of a rectangular matrix over $R[x]$ -/

section MatrixDetPoly

variable {R : Type*} [CommRing R]

/-- The $i$-th $r \times r$ submatrix $M_i$ of an $r \times w$ matrix $M$ over $R[x]$
($0 < r \le w$, $0 \le i \le w - r$), retaining the first $r - 1$ columns of $M$ and placing column
$w - 1 - i$ of $M$ in the last column. -/
def detPolySubmatrix {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w)
    (i : Fin (w - r + 1)) : Matrix (Fin r) (Fin r) R[X] :=
  Matrix.of fun row col ↦
    if col.1 < r - 1 then
      M row (Fin.castLE hrw col)
    else
      M row ⟨w - 1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt (lt_of_lt_of_le hr hrw) Nat.zero_lt_one)⟩

theorem detPolySubmatrix_def {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (i : Fin (w - r + 1)) :
    detPolySubmatrix M hr hrw i =
      Matrix.of fun row col ↦
        if col.1 < r - 1 then
          M row (Fin.castLE hrw col)
        else
          M row ⟨w - 1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
            (Nat.sub_lt (lt_of_lt_of_le hr hrw) Nat.zero_lt_one)⟩ := by
  rfl

@[simp]
theorem detPolySubmatrix_apply {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (i : Fin (w - r + 1)) (row col : Fin r) :
    detPolySubmatrix M hr hrw i row col =
      if col.1 < r - 1 then
        M row (Fin.castLE hrw col)
      else
        M row ⟨w - 1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt (lt_of_lt_of_le hr hrw) Nat.zero_lt_one)⟩ := by
  rfl

theorem detPolySubmatrix_apply_of_lt {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (i : Fin (w - r + 1)) (row : Fin r) {col : Fin r}
    (hcol : col.1 < r - 1) :
    detPolySubmatrix M hr hrw i row col = M row (Fin.castLE hrw col) := by
  simp [hcol]

theorem detPolySubmatrix_apply_last {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (i : Fin (w - r + 1)) (row : Fin r) :
    detPolySubmatrix M hr hrw i row ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ =
      M row ⟨w - 1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt (lt_of_lt_of_le hr hrw) Nat.zero_lt_one)⟩ := by
  simp

theorem detPolySubmatrix_submatrix_row_perm {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (σ : Equiv.Perm (Fin r)) (i : Fin (w - r + 1)) :
    detPolySubmatrix (M.submatrix σ id) hr hrw i =
      (detPolySubmatrix M hr hrw i).submatrix σ id := by
  ext row col
  simp [detPolySubmatrix_apply]

variable (R) (a b c : R) in
/-- The determinant polynomial $|M| = \sum_{i = 0}^{w - r} \det(M_i)(x) y^i \in Q(a, b, c)$ of an
$r \times w$ matrix $M$ over $R[x]$ with $0 < r \le w$. -/
def detPoly {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w) :
    QuadraticSkewAlgebra R a b c :=
  ∑ i : Fin (w - r + 1),
    xAlgHom R a b c (Matrix.det (detPolySubmatrix M hr hrw i)) * y R a b c ^ i.1

variable {a b c : R}

theorem detPoly_def {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w) :
    detPoly R a b c M hr hrw =
      ∑ i : Fin (w - r + 1),
        xAlgHom R a b c (Matrix.det (detPolySubmatrix M hr hrw i)) * y R a b c ^ i.1 := by
  rfl

/-- If one of the first $r - 1$ columns of $M$ vanishes identically, then its determinant
polynomial $|M|$ is zero. -/
theorem detPoly_eq_zero_of_col_zero {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) {j : Fin w} (hj : j.1 < r - 1) (hzero : ∀ row, M row j = 0) :
    detPoly R a b c M hr hrw = 0 := by
  rw [detPoly_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hjr : j.1 < r := by omega
  have hdet : (detPolySubmatrix M hr hrw i).det = 0 := by
    refine Matrix.det_eq_zero_of_column_eq_zero ⟨j.1, hjr⟩ fun row ↦ ?_
    rw [detPolySubmatrix_apply_of_lt M hr hrw i row hj]
    have hcast : Fin.castLE hrw ⟨j.1, hjr⟩ = j := Fin.ext rfl
    rw [hcast, hzero row]
  rw [hdet, map_zero, zero_mul]

/-- Permuting the rows of $M$ by $\sigma \in S_r$ scales $|M|$ by $\mathrm{sign}(\sigma)$. -/
theorem detPoly_submatrix_row_perm {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (σ : Equiv.Perm (Fin r)) :
    detPoly R a b c (M.submatrix σ id) hr hrw =
      (Equiv.Perm.sign σ : ℤ) • detPoly R a b c M hr hrw := by
  rw [detPoly_def, detPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [detPolySubmatrix_submatrix_row_perm, Matrix.det_permute, ← zsmul_eq_mul, map_zsmul,
    zsmul_eq_mul, zsmul_eq_mul, mul_assoc]

/-- Under a PBW basis, the $j$-th $y$-coefficient of $|M|$ for $j \le w - r$ is $\det(M_j)$. -/
theorem yCoeff_detPoly_of_lt (hpbw : HasPBWBasis R a b c) {r w : ℕ}
    (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w) {j : ℕ} (hj : j < w - r + 1) :
    yCoeff hpbw j (detPoly R a b c M hr hrw) = (detPolySubmatrix M hr hrw ⟨j, hj⟩).det := by
  rw [detPoly_def, map_sum, Finset.sum_eq_single ⟨j, hj⟩]
  · simp [yCoeff_xAlgHom_mul_y_pow]
  · intro i _ hi
    have hne : i.1 ≠ j := fun h ↦ hi (Fin.ext h)
    simp [yCoeff_xAlgHom_mul_y_pow, hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Under a PBW basis, all $y$-coefficients of $|M|$ above degree $w - r$ vanish. -/
theorem yCoeff_detPoly_eq_zero_of_gt (hpbw : HasPBWBasis R a b c) {r w : ℕ}
    (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w) {j : ℕ} (hj : w - r < j) :
    yCoeff hpbw j (detPoly R a b c M hr hrw) = 0 := by
  rw [detPoly_def, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hne : i.1 ≠ j := by omega
  simp [yCoeff_xAlgHom_mul_y_pow, hne]

/-- Under a PBW basis, the $y$-degree of $|M|$ is at most $w - r$. -/
theorem yDeg_detPoly_le (hpbw : HasPBWBasis R a b c) {r w : ℕ}
    (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w) :
    yDeg hpbw (detPoly R a b c M hr hrw) ≤ w - r :=
  yDeg_le_of_yCoeff_eq_zero hpbw fun _ hj ↦ yCoeff_detPoly_eq_zero_of_gt hpbw M hr hrw hj

end MatrixDetPoly

/-! ### Last-column cofactor expansion with left $R[x]$-multiplication -/

section CofactorExpansion

variable {R : Type*} [CommRing R]

/-- The $r \times r$ matrix obtained from the first $r - 1$ columns of $M$ and a zero column in
the last position `r - 1`. -/
def baseLastZero {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w) :
    Matrix (Fin r) (Fin r) R[X] :=
  Matrix.updateCol (Matrix.of fun row col ↦ M row (Fin.castLE hrw col))
    ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ 0

theorem baseLastZero_def {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w) :
    baseLastZero M hr hrw =
      Matrix.updateCol (Matrix.of fun row col ↦ M row (Fin.castLE hrw col))
        ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ 0 := by
  rfl

@[simp]
theorem baseLastZero_apply {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (row col : Fin r) :
    baseLastZero M hr hrw row col =
      if col.1 < r - 1 then M row (Fin.castLE hrw col) else 0 := by
  rw [baseLastZero_def, Matrix.updateCol_apply]
  split_ifs with h1 h2
  · exfalso
    have heq : col.1 = r - 1 := congrArg Fin.val h1
    omega
  · rfl
  · rfl
  · exfalso
    apply h1
    apply Fin.ext
    dsimp
    have hlt := col.isLt
    omega

/-- The $(k, r - 1)$-cofactor of `baseLastZero M hr hrw` in $R[x]$, computed via `Matrix.cramer`
on the $k$-th standard basis vector. -/
def lastColCofactor {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w)
    (k : Fin r) : R[X] :=
  Matrix.cramer (baseLastZero M hr hrw) (Pi.single k 1) ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩

theorem lastColCofactor_def {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (k : Fin r) :
    lastColCofactor M hr hrw k =
      Matrix.cramer (baseLastZero M hr hrw) (Pi.single k 1)
        ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := by
  rfl

/-- Determinant expansion along the last column `r - 1` of `baseLastZero M hr hrw` updated by an
arbitrary column vector `v : Fin r → R[X]`. -/
theorem det_updateCol_last {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (v : Fin r → R[X]) :
    ((baseLastZero M hr hrw).updateCol ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ v).det =
      ∑ k : Fin r, lastColCofactor M hr hrw k * v k := by
  let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  change Matrix.cramer (baseLastZero M hr hrw) v lastIdx = _
  have hv : v = ∑ k : Fin r, v k • (Pi.single k 1 : Fin r → R[X]) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, lastColCofactor_def]

/-- Orthogonality of the last-column cofactors against any of the first $r - 1$ columns of $M$. -/
theorem sum_lastColCofactor_mul_col_eq_zero {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) {j : Fin w} (hj : j.1 < r - 1) :
    ∑ k : Fin r, lastColCofactor M hr hrw k * M k j = 0 := by
  rw [← det_updateCol_last M hr hrw (fun k ↦ M k j)]
  let j' : Fin r := ⟨j.1, by omega⟩
  let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
  have hne : j' ≠ lastIdx := by
    intro h
    have hval : j.1 = r - 1 := congrArg Fin.val h
    omega
  refine Matrix.det_zero_of_column_eq hne fun k ↦ ?_
  rw [Matrix.updateCol_ne hne, Matrix.updateCol_self, baseLastZero_apply]
  simp only [j', hj, ↓reduceIte]
  have hcast : Fin.castLE hrw ⟨j.1, by omega⟩ = j := Fin.ext rfl
  rw [hcast]

theorem detPolySubmatrix_eq_updateCol_baseLastZero {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (i : Fin (w - r + 1)) :
    detPolySubmatrix M hr hrw i =
      (baseLastZero M hr hrw).updateCol ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
        (fun row ↦ M row ⟨w - 1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt (lt_of_lt_of_le hr hrw) Nat.zero_lt_one)⟩) := by
  ext row col
  rw [detPolySubmatrix_apply, Matrix.updateCol_apply, baseLastZero_apply]
  by_cases hlt : col.1 < r - 1
  · have hne : col ≠ ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := by
      intro h
      have hval : col.1 = r - 1 := congrArg Fin.val h
      omega
    simp [hlt, hne]
  · have heq : col = ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := by
      apply Fin.ext
      dsimp
      have hc := col.isLt
      omega
    simp [heq]

/-- Cofactor expansion of $\det(M_i)$ along its last column. -/
theorem det_detPolySubmatrix_eq_sum_lastColCofactor {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (i : Fin (w - r + 1)) :
    (detPolySubmatrix M hr hrw i).det =
      ∑ k : Fin r, lastColCofactor M hr hrw k *
        M k ⟨w - 1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt (lt_of_lt_of_le hr hrw) Nat.zero_lt_one)⟩ := by
  rw [detPolySubmatrix_eq_updateCol_baseLastZero, det_updateCol_last]

variable (R) (a b c : R) in
/-- Cofactor determinant in $Q(a, b, c)$ obtained by expanding along a last column of entries
`H : Fin r → Q(a, b, c)` with the $R[x]$-cofactors of the first $r - 1$ columns of $M$ multiplied
on the left. -/
def lastColDet {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w)
    (H : Fin r → QuadraticSkewAlgebra R a b c) : QuadraticSkewAlgebra R a b c :=
  ∑ k : Fin r, xAlgHom R a b c (lastColCofactor M hr hrw k) * H k

variable {a b c : R}

theorem lastColDet_def {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w)
    (H : Fin r → QuadraticSkewAlgebra R a b c) :
    lastColDet R a b c M hr hrw H =
      ∑ k : Fin r, xAlgHom R a b c (lastColCofactor M hr hrw k) * H k := by
  rfl

@[simp]
theorem lastColDet_zero {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w) :
    lastColDet R a b c M hr hrw 0 = 0 := by
  simp [lastColDet_def]

theorem lastColDet_add {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w)
    (H₁ H₂ : Fin r → QuadraticSkewAlgebra R a b c) :
    lastColDet R a b c M hr hrw (H₁ + H₂) =
      lastColDet R a b c M hr hrw H₁ + lastColDet R a b c M hr hrw H₂ := by
  simp only [lastColDet_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem lastColDet_smul {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w)
    (s : R) (H : Fin r → QuadraticSkewAlgebra R a b c) :
    lastColDet R a b c M hr hrw (s • H) = s • lastColDet R a b c M hr hrw H := by
  simp only [lastColDet_def, Pi.smul_apply, mul_smul_comm, Finset.smul_sum]

theorem lastColDet_mul_right {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) (H : Fin r → QuadraticSkewAlgebra R a b c)
    (q : QuadraticSkewAlgebra R a b c) :
    lastColDet R a b c M hr hrw (fun k ↦ H k * q) = lastColDet R a b c M hr hrw H * q := by
  simp only [lastColDet_def, Finset.sum_mul, mul_assoc]

/-- When the last-column vector comes from $R[x]$ via `xAlgHom`, `lastColDet` agrees with the
embedded commutative determinant in $R[x]$. -/
theorem lastColDet_xAlgHom {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X]) (hr : 0 < r) (hrw : r ≤ w)
    (v : Fin r → R[X]) :
    lastColDet R a b c M hr hrw (fun k ↦ xAlgHom R a b c (v k)) =
      xAlgHom R a b c
        (((baseLastZero M hr hrw).updateCol ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ v).det) := by
  rw [lastColDet_def, det_updateCol_last, map_sum]
  simp_rw [map_mul]

/-- Explicit $2 \times 2$ formula for `lastColDet`: for $r = 2 \le w$, expanding along the second
column gives $m_{0, 0}(x) H_1 - m_{1, 0}(x) H_0$. -/
theorem lastColDet_fin_two {w : ℕ} (M : Matrix (Fin 2) (Fin w) R[X]) (hrw : 2 ≤ w)
    (H : Fin 2 → QuadraticSkewAlgebra R a b c) :
    lastColDet R a b c M (by decide : 0 < 2) hrw H =
      xAlgHom R a b c (M 0 (Fin.castLE hrw 0)) * H 1 -
        xAlgHom R a b c (M 1 (Fin.castLE hrw 0)) * H 0 := by
  rw [lastColDet_def, Fin.sum_univ_two]
  have hc0 : lastColCofactor M (by decide : 0 < 2) hrw 0 = -M 1 (Fin.castLE hrw 0) := by
    rw [lastColCofactor_def, Matrix.cramer_apply, Matrix.det_fin_two]
    simp [baseLastZero_apply]
  have hc1 : lastColCofactor M (by decide : 0 < 2) hrw 1 = M 0 (Fin.castLE hrw 0) := by
    rw [lastColCofactor_def, Matrix.cramer_apply, Matrix.det_fin_two]
    simp [baseLastZero_apply]
  rw [hc0, hc1, map_neg, neg_mul, sub_eq_add_neg, add_comm]

/-- For any $r \times w$ matrix $M$ over $R[x]$ with $0 < r \le w$, its determinant polynomial
$|M|$ equals the cofactor expansion along the last column with row polynomials
$H_{\mathrm{row}} = \sum_{j = 0}^{w - 1} m_{\mathrm{row}, j}(x) y^{w - 1 - j}$. -/
theorem detPoly_eq_lastColDet {r w : ℕ} (M : Matrix (Fin r) (Fin w) R[X])
    (hr : 0 < r) (hrw : r ≤ w) :
    detPoly R a b c M hr hrw =
      lastColDet R a b c M hr hrw
        (fun row ↦ ∑ j : Fin w, xAlgHom R a b c (M row j) * y R a b c ^ (w - 1 - j.1)) := by
  classical
  have hexpand :
      lastColDet R a b c M hr hrw
          (fun row ↦ ∑ j : Fin w, xAlgHom R a b c (M row j) * y R a b c ^ (w - 1 - j.1)) =
        ∑ j : Fin w,
          xAlgHom R a b c (∑ k : Fin r, lastColCofactor M hr hrw k * M k j) *
            y R a b c ^ (w - 1 - j.1) := by
    rw [lastColDet_def]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, map_sum]
  rw [hexpand]
  let emb : Fin (w - r + 1) → Fin w := fun i ↦
    ⟨w - 1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (lt_of_lt_of_le hr hrw) Nat.zero_lt_one)⟩
  have hemb_inj : Function.Injective emb := by
    intro i₁ i₂ h
    have hval : w - 1 - i₁.1 = w - 1 - i₂.1 := congrArg Fin.val h
    ext
    omega
  let term : Fin w → QuadraticSkewAlgebra R a b c := fun j ↦
    xAlgHom R a b c (∑ k : Fin r, lastColCofactor M hr hrw k * M k j) *
      y R a b c ^ (w - 1 - j.1)
  have hsub : ∑ j ∈ Finset.univ.image emb, term j = ∑ j : Fin w, term j := by
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot ↦ ?_
    have hjlt : j.1 < r - 1 := by
      by_contra hge
      apply hjnot
      refine Finset.mem_image.mpr ⟨⟨w - 1 - j.1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp [emb]
      omega
    simp only [term, sum_lastColCofactor_mul_col_eq_zero M hr hrw hjlt, map_zero, zero_mul]
  rw [← hsub, Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h), detPoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [term, emb]
  have hexp : w - 1 - (w - 1 - i.1) = i.1 := by omega
  rw [hexp, det_detPolySubmatrix_eq_sum_lastColCofactor]

end CofactorExpansion

/-! ### Determinant polynomial of a sequence in $Q(a, b, c)$ -/

section SequenceDetPoly

variable {R : Type*} [CommRing R] {a b c : R}

/-- The $r \times w$ coefficient matrix $M(G)$ of a sequence $G = (g_0, \dots, g_{r - 1})$ in
$Q(a, b, c)$ over a PBW basis, whose `(row, col)` entry is the normal-form $R[x]$-coefficient of
$y^{w - 1 - \mathrm{col}}$ in `G row`. -/
def seqMatrix (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (w : ℕ) : Matrix (Fin r) (Fin w) R[X] :=
  Matrix.of fun row col ↦ yCoeff hpbw (w - 1 - col.1) (G row)

theorem seqMatrix_def (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (w : ℕ) :
    seqMatrix hpbw G w = Matrix.of fun row col ↦ yCoeff hpbw (w - 1 - col.1) (G row) := by
  rfl

@[simp]
theorem seqMatrix_apply (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (w : ℕ) (row : Fin r) (col : Fin w) :
    seqMatrix hpbw G w row col = yCoeff hpbw (w - 1 - col.1) (G row) := by
  rfl

/-- Maximum $y$-degree $d = \max_k \deg_y(G_k)$ of a finite sequence $G$ in $Q(a, b, c)$. -/
def seqMaxYDeg (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) : ℕ :=
  Finset.univ.sup fun k ↦ yDeg hpbw (G k)

theorem seqMaxYDeg_def (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) :
    seqMaxYDeg hpbw G = Finset.univ.sup fun k ↦ yDeg hpbw (G k) := by
  rfl

theorem yDeg_le_seqMaxYDeg (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (k : Fin r) :
    yDeg hpbw (G k) ≤ seqMaxYDeg hpbw G := by
  exact Finset.le_sup (f := fun i ↦ yDeg hpbw (G i)) (Finset.mem_univ k)

/-- Column width $\max(d + 1, r)$ of the normal-form matrix $M(G)$, padding on the left with zero
higher-$y$-degree columns whenever $d + 1 < r$. -/
@[expose]
def seqColWidth (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) : ℕ :=
  max (seqMaxYDeg hpbw G + 1) r

theorem seqColWidth_def (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) :
    seqColWidth hpbw G = max (seqMaxYDeg hpbw G + 1) r :=
  rfl

theorem le_seqColWidth (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) :
    r ≤ seqColWidth hpbw G :=
  le_max_right _ _

theorem yDeg_lt_seqColWidth (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (k : Fin r) :
    yDeg hpbw (G k) < seqColWidth hpbw G :=
  lt_of_lt_of_le (Nat.lt_succ_of_le (yDeg_le_seqMaxYDeg hpbw G k)) (le_max_left _ _)

/-- The determinant polynomial $|G| = |M(G)| \in Q(a, b, c)$ associated to a nonempty finite
sequence $G = (g_0, \dots, g_{r - 1})$ in $Q(a, b, c)$. -/
def seqDetPoly (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (hr : 0 < r) : QuadraticSkewAlgebra R a b c :=
  detPoly R a b c (seqMatrix hpbw G (seqColWidth hpbw G)) hr (le_seqColWidth hpbw G)

theorem seqDetPoly_def (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (hr : 0 < r) :
    seqDetPoly hpbw G hr =
      detPoly R a b c (seqMatrix hpbw G (seqColWidth hpbw G)) hr (le_seqColWidth hpbw G) := by
  rfl

/-- For any column width $w \ge r$ strictly exceeding the $y$-degrees of all entries of $G$, the
determinant polynomial of `seqMatrix hpbw G w` equals the last-column cofactor expansion with $G$
in the last column. -/
theorem detPoly_seqMatrix_eq_lastColDet (hpbw : HasPBWBasis R a b c) {r w : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (hr : 0 < r) (hrw : r ≤ w)
    (hw : ∀ k, yDeg hpbw (G k) < w) :
    detPoly R a b c (seqMatrix hpbw G w) hr hrw =
      lastColDet R a b c (seqMatrix hpbw G w) hr hrw G := by
  rw [detPoly_eq_lastColDet]
  congr 1
  ext row
  have hw_pos : 0 < w := lt_of_lt_of_le hr hrw
  have hbij :
      ∑ col : Fin w,
          xAlgHom R a b c (seqMatrix hpbw G w row col) * y R a b c ^ (w - 1 - col.1) =
        ∑ j ∈ Finset.range w,
          xAlgHom R a b c (yCoeff hpbw j (G row)) * y R a b c ^ j := by
    refine Finset.sum_bij (fun col _ ↦ w - 1 - col.1) ?_ ?_ ?_ ?_
    · intro col _
      rw [Finset.mem_range]
      omega
    · intro col₁ _ col₂ _ h
      ext
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨⟨w - 1 - j, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro col _
      simp
  rw [hbij]
  have hw_eq : w = (w - 1) + 1 := by omega
  rw [hw_eq]
  refine sum_range_xAlgHom_yCoeff_eq hpbw fun j hj ↦ yCoeff_eq_zero_of_yDeg_lt hpbw ?_
  have hdeg := hw row
  omega

/-- Cofactor formula for the determinant polynomial $|G|$ of a sequence $G$ in $Q(a, b, c)$:
$|G|$ equals the $r \times r$ determinant whose first $r - 1$ columns hold the leading normal-form
$y$-coefficients of $G$ and whose last column is $G$. -/
theorem seqDetPoly_eq_lastColDet (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (hr : 0 < r) :
    seqDetPoly hpbw G hr =
      lastColDet R a b c (seqMatrix hpbw G (seqColWidth hpbw G)) hr (le_seqColWidth hpbw G) G :=
  detPoly_seqMatrix_eq_lastColDet hpbw G hr (le_seqColWidth hpbw G) (yDeg_lt_seqColWidth hpbw G)

/-- Whenever $1 < r$ and the maximum $y$-degree $d$ of $G$ satisfies $d + 1 < r$, the padded first
column of $M(G)$ vanishes and hence $|G| = 0$. -/
theorem seqDetPoly_eq_zero_of_maxYDeg_add_one_lt (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (hr : 0 < r) (hr1 : 1 < r)
    (hdeg : seqMaxYDeg hpbw G + 1 < r) :
    seqDetPoly hpbw G hr = 0 := by
  rw [seqDetPoly_def]
  let j0 : Fin (seqColWidth hpbw G) := ⟨0, lt_of_lt_of_le hr (le_seqColWidth hpbw G)⟩
  have hj0 : j0.1 < r - 1 := by
    change 0 < r - 1
    omega
  refine detPoly_eq_zero_of_col_zero _ hr (le_seqColWidth hpbw G) hj0 fun row ↦ ?_
  rw [seqMatrix_apply]
  have hw : seqColWidth hpbw G = r := max_eq_right (le_of_lt hdeg)
  refine yCoeff_eq_zero_of_yDeg_lt hpbw ?_
  have hrow := yDeg_le_seqMaxYDeg hpbw G row
  change yDeg hpbw (G row) < seqColWidth hpbw G - 1 - 0
  omega

private theorem detPoly_seqMatrix_congr (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (H : Fin r → QuadraticSkewAlgebra R a b c) (hr : 0 < r)
    {w₁ w₂ : ℕ} (hw : w₁ = w₂) (hrw₁ : r ≤ w₁) (hrw₂ : r ≤ w₂) :
    detPoly R a b c (seqMatrix hpbw H w₁) hr hrw₁ =
      detPoly R a b c (seqMatrix hpbw H w₂) hr hrw₂ := by
  subst hw
  rfl

/-- Permuting a sequence $G$ by $\sigma \in S_r$ multiplies its determinant polynomial $|G|$ by
$\mathrm{sign}(\sigma)$. -/
theorem seqDetPoly_comp_perm (hpbw : HasPBWBasis R a b c) {r : ℕ}
    (G : Fin r → QuadraticSkewAlgebra R a b c) (hr : 0 < r) (σ : Equiv.Perm (Fin r)) :
    seqDetPoly hpbw (G ∘ σ) hr = (Equiv.Perm.sign σ : ℤ) • seqDetPoly hpbw G hr := by
  have hmax : seqMaxYDeg hpbw (G ∘ σ) = seqMaxYDeg hpbw G := by
    apply le_antisymm
    · exact Finset.sup_le fun k _ ↦ yDeg_le_seqMaxYDeg hpbw G (σ k)
    · refine Finset.sup_le fun k _ ↦ ?_
      simpa using yDeg_le_seqMaxYDeg hpbw (G ∘ σ) (σ.symm k)
  have hwidth : seqColWidth hpbw (G ∘ σ) = seqColWidth hpbw G := by
    rw [seqColWidth_def, seqColWidth_def, hmax]
  rw [seqDetPoly_def, seqDetPoly_def,
    detPoly_seqMatrix_congr hpbw (G ∘ σ) hr hwidth
      (le_seqColWidth hpbw (G ∘ σ)) (le_seqColWidth hpbw G)]
  have hsub :
      seqMatrix hpbw (G ∘ σ) (seqColWidth hpbw G) =
        (seqMatrix hpbw G (seqColWidth hpbw G)).submatrix σ id := rfl
  rw [hsub, detPoly_submatrix_row_perm]

end SequenceDetPoly

/-! ### The $y$-resultant $\mathrm{Res}(f, g)$ and its left-multiplier expansion -/

section Resultant

variable {R : Type*} [CommRing R] {a b c : R}

/-- The Sylvester-type sequence $(f, y f, \dots, y^{m - 1} f, g, y g, \dots, y^{n - 1} g)$ of
length $m + n$ in $Q(a, b, c)$. -/
def resSeq (f g : QuadraticSkewAlgebra R a b c) (m n : ℕ) :
    Fin (m + n) → QuadraticSkewAlgebra R a b c :=
  Fin.addCases (fun k : Fin m ↦ y R a b c ^ k.1 * f) (fun j : Fin n ↦ y R a b c ^ j.1 * g)

theorem resSeq_def (f g : QuadraticSkewAlgebra R a b c) (m n : ℕ) :
    resSeq f g m n =
      Fin.addCases (fun k : Fin m ↦ y R a b c ^ k.1 * f) (fun j : Fin n ↦ y R a b c ^ j.1 * g) := by
  rfl

@[simp]
theorem resSeq_castAdd (f g : QuadraticSkewAlgebra R a b c) (m n : ℕ) (k : Fin m) :
    resSeq f g m n (Fin.castAdd n k) = y R a b c ^ k.1 * f := by
  simp [resSeq_def]

@[simp]
theorem resSeq_natAdd (f g : QuadraticSkewAlgebra R a b c) (m n : ℕ) (j : Fin n) :
    resSeq f g m n (Fin.natAdd m j) = y R a b c ^ j.1 * g := by
  simp [resSeq_def]

/-- The $y$-resultant $\mathrm{Res}(f, g) \in Q(a, b, c)$ of two elements $f, g \in Q(a, b, c)$
with respect to a PBW basis, defined as the determinant polynomial of
$(f, y f, \dots, y^{m - 1} f, g, y g, \dots, y^{n - 1} g)$ where $n = \deg_y f$ and
$m = \deg_y g$ (and `0` when $m + n = 0$). -/
def yResultant (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) : QuadraticSkewAlgebra R a b c :=
  if h : 0 < yDeg hpbw g + yDeg hpbw f then
    seqDetPoly hpbw (resSeq f g (yDeg hpbw g) (yDeg hpbw f)) h
  else
    0

theorem yResultant_def (hpbw : HasPBWBasis R a b c) (f g : QuadraticSkewAlgebra R a b c) :
    yResultant hpbw f g =
      if h : 0 < yDeg hpbw g + yDeg hpbw f then
        seqDetPoly hpbw (resSeq f g (yDeg hpbw g) (yDeg hpbw f)) h
      else
        0 := by
  rfl

theorem yResultant_of_pos (hpbw : HasPBWBasis R a b c) {f g : QuadraticSkewAlgebra R a b c}
    (h : 0 < yDeg hpbw g + yDeg hpbw f) :
    yResultant hpbw f g = seqDetPoly hpbw (resSeq f g (yDeg hpbw g) (yDeg hpbw f)) h := by
  simp [yResultant_def, h]

theorem yResultant_of_eq_zero (hpbw : HasPBWBasis R a b c) {f g : QuadraticSkewAlgebra R a b c}
    (h : yDeg hpbw g + yDeg hpbw f = 0) :
    yResultant hpbw f g = 0 := by
  have hnot : ¬ 0 < yDeg hpbw g + yDeg hpbw f := by omega
  simp [yResultant_def, hnot]

/-- Explicit first left multiplier $F_1 \in Q(a, b, c)$ in the cofactor expansion
$\mathrm{Res}(f, g) = F_1 f + F_2 g$, formed from the first $\deg_y g$ last-column cofactors of
the resultant sequence matrix. -/
def resLeftMult₁ (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) : QuadraticSkewAlgebra R a b c :=
  if h : 0 < yDeg hpbw g + yDeg hpbw f then
    let seq := resSeq f g (yDeg hpbw g) (yDeg hpbw f)
    let M := seqMatrix hpbw seq (seqColWidth hpbw seq)
    ∑ k : Fin (yDeg hpbw g),
      xAlgHom R a b c
        (lastColCofactor M h (le_seqColWidth hpbw seq) (Fin.castAdd (yDeg hpbw f) k)) *
        y R a b c ^ k.1
  else
    0

/-- Explicit second left multiplier $F_2 \in Q(a, b, c)$ in the cofactor expansion
$\mathrm{Res}(f, g) = F_1 f + F_2 g$, formed from the last $\deg_y f$ last-column cofactors of
the resultant sequence matrix. -/
def resLeftMult₂ (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) : QuadraticSkewAlgebra R a b c :=
  if h : 0 < yDeg hpbw g + yDeg hpbw f then
    let seq := resSeq f g (yDeg hpbw g) (yDeg hpbw f)
    let M := seqMatrix hpbw seq (seqColWidth hpbw seq)
    ∑ j : Fin (yDeg hpbw f),
      xAlgHom R a b c
        (lastColCofactor M h (le_seqColWidth hpbw seq) (Fin.natAdd (yDeg hpbw g) j)) *
        y R a b c ^ j.1
  else
    0

theorem resLeftMult₁_def (hpbw : HasPBWBasis R a b c) (f g : QuadraticSkewAlgebra R a b c) :
    resLeftMult₁ hpbw f g =
      if h : 0 < yDeg hpbw g + yDeg hpbw f then
        let seq := resSeq f g (yDeg hpbw g) (yDeg hpbw f)
        let M := seqMatrix hpbw seq (seqColWidth hpbw seq)
        ∑ k : Fin (yDeg hpbw g),
          xAlgHom R a b c
            (lastColCofactor M h (le_seqColWidth hpbw seq) (Fin.castAdd (yDeg hpbw f) k)) *
            y R a b c ^ k.1
      else
        0 := by
  rfl

theorem resLeftMult₂_def (hpbw : HasPBWBasis R a b c) (f g : QuadraticSkewAlgebra R a b c) :
    resLeftMult₂ hpbw f g =
      if h : 0 < yDeg hpbw g + yDeg hpbw f then
        let seq := resSeq f g (yDeg hpbw g) (yDeg hpbw f)
        let M := seqMatrix hpbw seq (seqColWidth hpbw seq)
        ∑ j : Fin (yDeg hpbw f),
          xAlgHom R a b c
            (lastColCofactor M h (le_seqColWidth hpbw seq) (Fin.natAdd (yDeg hpbw g) j)) *
            y R a b c ^ j.1
      else
        0 := by
  rfl

/-- Explicit Bézout-type left-multiplier identity
$\mathrm{Res}(f, g) = F_1 f + F_2 g$ in $Q(a, b, c)$. -/
theorem yResultant_eq_resLeftMult (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) :
    yResultant hpbw f g = resLeftMult₁ hpbw f g * f + resLeftMult₂ hpbw f g * g := by
  rw [yResultant_def, resLeftMult₁_def, resLeftMult₂_def]
  split_ifs with h
  · rw [seqDetPoly_eq_lastColDet, lastColDet_def, Fin.sum_univ_add]
    simp_rw [resSeq_castAdd, resSeq_natAdd, ← mul_assoc, ← Finset.sum_mul]
  · simp

/-- For any two elements $f, g \in Q(a, b, c)$, their $y$-resultant lies in the left ideal
$Q(a, b, c) f + Q(a, b, c) g$. -/
theorem yResultant_eq_add_mul (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) :
    ∃ F₁ F₂ : QuadraticSkewAlgebra R a b c, yResultant hpbw f g = F₁ * f + F₂ * g :=
  ⟨resLeftMult₁ hpbw f g, resLeftMult₂ hpbw f g, yResultant_eq_resLeftMult hpbw f g⟩

/-- If $1 < \deg_y g + \deg_y f$ and every entry of the resultant sequence has $y$-degree strictly
less than $\deg_y g + \deg_y f - 1$, then $\mathrm{Res}(f, g) = 0$. -/
theorem yResultant_eq_zero_of_maxYDeg_lt (hpbw : HasPBWBasis R a b c)
    {f g : QuadraticSkewAlgebra R a b c} (h1 : 1 < yDeg hpbw g + yDeg hpbw f)
    (hdeg : ∀ k, yDeg hpbw (resSeq f g (yDeg hpbw g) (yDeg hpbw f) k) + 1 <
      yDeg hpbw g + yDeg hpbw f) :
    yResultant hpbw f g = 0 := by
  have h0 : 0 < yDeg hpbw g + yDeg hpbw f := Nat.zero_lt_of_lt h1
  rw [yResultant_of_pos hpbw h0]
  refine seqDetPoly_eq_zero_of_maxYDeg_add_one_lt hpbw _ h0 h1 ?_
  have hsup : seqMaxYDeg hpbw (resSeq f g (yDeg hpbw g) (yDeg hpbw f)) ≤
      yDeg hpbw g + yDeg hpbw f - 2 := by
    refine Finset.sup_le fun k _ ↦ ?_
    have hk := hdeg k
    omega
  omega

end Resultant

/-! ### Subresultants $\mathrm{sRes}_l(f, g)$ and comparison at $l = 0$ -/

section Subresultant

variable {R : Type*} [CommRing R] {a b c : R}

/-- The $l$-th subresultant sequence
$(y^{m - l - 1} f, \dots, y f, f, y^{n - l - 1} g, \dots, y g, g)$ of length
$(m - l) + (n - l)$ in $Q(a, b, c)$. -/
def subresSeq (f g : QuadraticSkewAlgebra R a b c) (m n l : ℕ) :
    Fin ((m - l) + (n - l)) → QuadraticSkewAlgebra R a b c :=
  Fin.addCases
    (fun k : Fin (m - l) ↦ y R a b c ^ (m - l - 1 - k.1) * f)
    (fun j : Fin (n - l) ↦ y R a b c ^ (n - l - 1 - j.1) * g)

theorem subresSeq_def (f g : QuadraticSkewAlgebra R a b c) (m n l : ℕ) :
    subresSeq f g m n l =
      Fin.addCases
        (fun k : Fin (m - l) ↦ y R a b c ^ (m - l - 1 - k.1) * f)
        (fun j : Fin (n - l) ↦ y R a b c ^ (n - l - 1 - j.1) * g) := by
  rfl

@[simp]
theorem subresSeq_castAdd (f g : QuadraticSkewAlgebra R a b c) (m n l : ℕ) (k : Fin (m - l)) :
    subresSeq f g m n l (Fin.castAdd (n - l) k) = y R a b c ^ (m - l - 1 - k.1) * f := by
  simp [subresSeq_def]

@[simp]
theorem subresSeq_natAdd (f g : QuadraticSkewAlgebra R a b c) (m n l : ℕ) (j : Fin (n - l)) :
    subresSeq f g m n l (Fin.natAdd (m - l) j) = y R a b c ^ (n - l - 1 - j.1) * g := by
  simp [subresSeq_def]

/-- The $l$-th subresultant $\mathrm{sRes}_l(f, g) \in Q(a, b, c)$ of two elements
$f, g \in Q(a, b, c)$ with respect to a PBW basis (returning `0` when
$(\deg_y g - l) + (\deg_y f - l) = 0$). -/
def subresultant (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (l : ℕ) : QuadraticSkewAlgebra R a b c :=
  if h : 0 < (yDeg hpbw g - l) + (yDeg hpbw f - l) then
    seqDetPoly hpbw (subresSeq f g (yDeg hpbw g) (yDeg hpbw f) l) h
  else
    0

theorem subresultant_def (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (l : ℕ) :
    subresultant hpbw f g l =
      if h : 0 < (yDeg hpbw g - l) + (yDeg hpbw f - l) then
        seqDetPoly hpbw (subresSeq f g (yDeg hpbw g) (yDeg hpbw f) l) h
      else
        0 := by
  rfl

theorem subresultant_of_pos (hpbw : HasPBWBasis R a b c)
    {f g : QuadraticSkewAlgebra R a b c} {l : ℕ}
    (h : 0 < (yDeg hpbw g - l) + (yDeg hpbw f - l)) :
    subresultant hpbw f g l =
      seqDetPoly hpbw (subresSeq f g (yDeg hpbw g) (yDeg hpbw f) l) h := by
  simp [subresultant_def, h]

/-- Cofactor expansion formula for the $l$-th subresultant $\mathrm{sRes}_l(f, g)$ when
$0 < (\deg_y g - l) + (\deg_y f - l)$. -/
theorem subresultant_eq_lastColDet (hpbw : HasPBWBasis R a b c)
    {f g : QuadraticSkewAlgebra R a b c} {l : ℕ}
    (h : 0 < (yDeg hpbw g - l) + (yDeg hpbw f - l)) :
    let seq := subresSeq f g (yDeg hpbw g) (yDeg hpbw f) l
    subresultant hpbw f g l =
      lastColDet R a b c (seqMatrix hpbw seq (seqColWidth hpbw seq)) h
        (le_seqColWidth hpbw seq) seq := by
  dsimp only
  rw [subresultant_of_pos hpbw h, seqDetPoly_eq_lastColDet]

/-- Every subresultant $\mathrm{sRes}_l(f, g)$ lies in $Q(a, b, c) f + Q(a, b, c) g$. -/
theorem subresultant_eq_add_mul (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) (l : ℕ) :
    ∃ F₁ F₂ : QuadraticSkewAlgebra R a b c, subresultant hpbw f g l = F₁ * f + F₂ * g := by
  rw [subresultant_def]
  split_ifs with h
  · let seq := subresSeq f g (yDeg hpbw g) (yDeg hpbw f) l
    let M := seqMatrix hpbw seq (seqColWidth hpbw seq)
    refine ⟨∑ k : Fin (yDeg hpbw g - l),
        xAlgHom R a b c
          (lastColCofactor M h (le_seqColWidth hpbw seq) (Fin.castAdd (yDeg hpbw f - l) k)) *
          y R a b c ^ (yDeg hpbw g - l - 1 - k.1),
      ∑ j : Fin (yDeg hpbw f - l),
        xAlgHom R a b c
          (lastColCofactor M h (le_seqColWidth hpbw seq) (Fin.natAdd (yDeg hpbw g - l) j)) *
          y R a b c ^ (yDeg hpbw f - l - 1 - j.1), ?_⟩
    rw [seqDetPoly_eq_lastColDet, lastColDet_def, Fin.sum_univ_add]
    simp_rw [subresSeq_castAdd, subresSeq_natAdd, ← mul_assoc, ← Finset.sum_mul]
    rfl
  · exact ⟨0, 0, by simp⟩

/-- The permutation of `Fin (m + n)` that reverses the first `m` indices and independently reverses
the remaining `n` indices. -/
def blockRevPerm (m n : ℕ) : Equiv.Perm (Fin (m + n)) :=
  Equiv.permCongr finSumFinEquiv (Equiv.Perm.sumCongr Fin.revPerm Fin.revPerm)

theorem blockRevPerm_castAdd (m n : ℕ) (k : Fin m) :
    blockRevPerm m n (Fin.castAdd n k) = Fin.castAdd n k.rev := by
  simp [blockRevPerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_apply_left]

theorem blockRevPerm_natAdd (m n : ℕ) (j : Fin n) :
    blockRevPerm m n (Fin.natAdd m j) = Fin.natAdd m j.rev := by
  simp [blockRevPerm, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd,
    finSumFinEquiv_apply_right]

theorem subresSeq_zero_eq_comp_blockRevPerm (f g : QuadraticSkewAlgebra R a b c) (m n : ℕ) :
    subresSeq f g m n 0 = resSeq f g m n ∘ blockRevPerm m n := by
  change Fin.addCases
      (fun k : Fin m ↦ y R a b c ^ (m - 1 - k.1) * f)
      (fun j : Fin n ↦ y R a b c ^ (n - 1 - j.1) * g) =
    resSeq f g m n ∘ blockRevPerm m n
  ext idx
  refine Fin.addCases (fun k ↦ ?_) (fun j ↦ ?_) idx
  · rw [Function.comp_apply, Fin.addCases_left, blockRevPerm_castAdd, resSeq_castAdd, Fin.val_rev]
    have hk : m - 1 - k.1 = m - (k.1 + 1) := by omega
    rw [hk]
  · rw [Function.comp_apply, Fin.addCases_right, blockRevPerm_natAdd, resSeq_natAdd, Fin.val_rev]
    have hj : n - 1 - j.1 = n - (j.1 + 1) := by omega
    rw [hj]

private theorem sign_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := n)) = (-1) ^ (n * (n - 1) / 2) := by
  induction n with
  | zero =>
    have h1 : (Fin.revPerm : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
    simp [h1]
  | succ k ih =>
    have hdecomp :
        finRotate (k + 1) * (Fin.revPerm : Equiv.Perm (Fin (k + 1))) =
          Equiv.Perm.decomposeFin.symm (0, Fin.revPerm) := by
      refine Equiv.Perm.ext fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · rw [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_succ,
          Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
          Fin.revPerm_apply]
        apply Fin.ext
        rw [coe_finRotate_of_ne_last, Fin.val_castSucc, Fin.val_succ]
        exact Fin.castSucc_ne_last _
    have hsign := congrArg Equiv.Perm.sign hdecomp
    simp only [map_mul, sign_finRotate, Nat.add_sub_cancel, Equiv.Perm.decomposeFin.symm_sign,
      ↓reduceIte, one_mul, ih] at hsign
    have hinv : (-1 : ℤˣ) ^ k * (-1 : ℤˣ) ^ k = 1 := by
      rw [← mul_pow]
      simp
    have hrev :
        Equiv.Perm.sign (Fin.revPerm (n := k + 1)) = (-1) ^ k * (-1) ^ (k * (k - 1) / 2) := by
      calc
        Equiv.Perm.sign (Fin.revPerm (n := k + 1))
            = 1 * Equiv.Perm.sign (Fin.revPerm (n := k + 1)) := (one_mul _).symm
        _ = ((-1 : ℤˣ) ^ k * (-1 : ℤˣ) ^ k) * Equiv.Perm.sign (Fin.revPerm (n := k + 1)) := by
            rw [hinv]
        _ = (-1 : ℤˣ) ^ k * ((-1 : ℤˣ) ^ k * Equiv.Perm.sign (Fin.revPerm (n := k + 1))) :=
            mul_assoc _ _ _
        _ = (-1 : ℤˣ) ^ k * (-1) ^ (k * (k - 1) / 2) := by rw [hsign]
    rw [hrev, ← pow_add, Nat.add_sub_cancel]
    congr 1
    rcases k with _ | m
    · rfl
    · have hmul : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [Nat.add_sub_cancel m 1, hmul, Nat.add_mul_div_left _ _ (by positivity), add_comm]

/-- Sign of `blockRevPerm m n`: $(-1)^{m(m - 1)/2 + n(n - 1)/2}$. -/
theorem sign_blockRevPerm (m n : ℕ) :
    Equiv.Perm.sign (blockRevPerm m n) =
      (-1) ^ (m * (m - 1) / 2 + n * (n - 1) / 2) := by
  rw [blockRevPerm, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, sign_revPerm,
    sign_revPerm, ← pow_add]

/-- The $0$-th subresultant $\mathrm{sRes}_0(f, g)$ equals $\mathrm{Res}(f, g)$ multiplied by the
sign of `blockRevPerm (yDeg hpbw g) (yDeg hpbw f)`. -/
theorem subresultant_zero_eq_sign_smul (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) :
    subresultant hpbw f g 0 =
      (Equiv.Perm.sign (blockRevPerm (yDeg hpbw g) (yDeg hpbw f)) : ℤ) • yResultant hpbw f g := by
  rw [subresultant_def, yResultant_def]
  simp only [Nat.sub_zero]
  split_ifs with h
  · rw [subresSeq_zero_eq_comp_blockRevPerm, seqDetPoly_comp_perm]
  · simp

/-- Exact signed relation between the $0$-th subresultant and the resultant:
$\mathrm{sRes}_0(f, g) = (-1)^{m(m - 1)/2 + n(n - 1)/2} \mathrm{Res}(f, g)$ where
$m = \deg_y g$ and $n = \deg_y f$. -/
theorem subresultant_zero_eq (hpbw : HasPBWBasis R a b c)
    (f g : QuadraticSkewAlgebra R a b c) :
    subresultant hpbw f g 0 =
      ((-1 : ℤ) ^
        (yDeg hpbw g * (yDeg hpbw g - 1) / 2 + yDeg hpbw f * (yDeg hpbw f - 1) / 2)) •
        yResultant hpbw f g := by
  rw [subresultant_zero_eq_sign_smul, sign_blockRevPerm]
  simp

end Subresultant

end QuadraticSkewAlgebra

end Papers.arxiv_2401_10023
