module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sommariva, M. Vianello, "Random sampling
   and polynomial-free interpolation by Generalized MultiQuadrics", arXiv:2404.10117,
   https://arxiv.org/abs/2404.10117. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Multiquadric
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Generalized Multiquadric Kernels and Quadratic Determinant Expansion

This module develops the Generalized MultiQuadrics (GMQ) radial profile, kernel, interpolation
matrix, augmented matrix, and the algebraic block-matrix determinant decomposition over an
arbitrary commutative ring, following A. Sommariva and M. Vianello,
*"Random sampling and polynomial-free interpolation by Generalized MultiQuadrics"*
(`main.tex`).

## Main declarations

* **Generic bordered block-matrix identities**:
  * `Papers.arxiv_2404_10117.gmqBlockMatrix`, `Papers.arxiv_2404_10117.gmqBlockMatrix_isSymm`,
    `Papers.arxiv_2404_10117.det_gmqBlockMatrix`,
    `Papers.arxiv_2404_10117.det_gmqBlockMatrix_zero_split`: the symmetric doubly-bordered matrix
    determinant expansion as a quadratic polynomial in the off-diagonal corner entry $t$, together
    with the constant-plus-quadratic split of the $t = 0$ term over any commutative ring.
* **Generalized multiquadric profile and kernel**:
  * `Papers.arxiv_2404_10117.gmqPhi`, `Papers.arxiv_2404_10117.gmqPhi_pos`,
    `Papers.arxiv_2404_10117.gmqPhi_gt_one_of_pos`,
    `Papers.arxiv_2404_10117.gmqPhi_one_eq_unnormalizedMultiquadric`: the GMQ radial profile
    $\phi(r) = (1 + (\varepsilon r)^{2k})^\beta$ (Eq. (1)) and its $k = 1$ specialization to
    `RadialBasis.unnormalizedMultiquadric`.
  * `Papers.arxiv_2404_10117.gmqKernel`, `Papers.arxiv_2404_10117.gmqKernel_symm`,
    `Papers.arxiv_2404_10117.gmqKernel_one_eq_unnormalizedMultiquadricKernel`: the GMQ kernel
    $K_{k,\varepsilon,\beta}(x, y) = \phi(\|x - y\|)$ on seminormed and normed groups.
* **Interpolation matrices and augmented determinant expansion**:
  * `Papers.arxiv_2404_10117.gmqMatrix`, `Papers.arxiv_2404_10117.gmqMatrix_isSymm`,
    `Papers.arxiv_2404_10117.gmqMatrix_one_det`, `Papers.arxiv_2404_10117.det_gmqMatrix_reindex`:
    the GMQ interpolation matrix $V_n$ (Eq. (2)), the $n = 1$ determinant base case
    $\det(V_1) = 1$, and node-permutation invariance.
  * `Papers.arxiv_2404_10117.gmqAugMatrix`, `Papers.arxiv_2404_10117.gmqAugMatrix_snoc`,
    `Papers.arxiv_2404_10117.det_gmqAugMatrix_reindex`,
    `Papers.arxiv_2404_10117.gmqAugMatrix_eq_gmqBlockMatrix`: the augmented matrix $A(z)$
    satisfying $A(x_{n+1}) = V_{n+1}$ and node-permutation invariance.
  * `Papers.arxiv_2404_10117.gmqCoeffA`, `Papers.arxiv_2404_10117.gmqFunA`,
    `Papers.arxiv_2404_10117.gmqFunB`, `Papers.arxiv_2404_10117.gmqFunA_mem_span`,
    `Papers.arxiv_2404_10117.gmqFunA_apply_init`,
    `Papers.arxiv_2404_10117.gmqFunB_mem_span_one_add_prod`,
    `Papers.arxiv_2404_10117.det_gmqAugMatrix_eq`, `Papers.arxiv_2404_10117.det_gmqMatrix_two`,
    `Papers.arxiv_2404_10117.det_gmqMatrix_two_lt_zero`,
    `det_gmqMatrix_two_ne_zero`, `gmqCoeffA_ne_zero`:
    the GMQ quadratic determinant expansion (Eq. (3)), nonvanishing of $a$ and $\det(V_2)$, and
    span membership of $a$ and $b$.

## Source correspondence

`main.tex` (lines 1–290):
* Eq. (1): `Papers.arxiv_2404_10117.gmqPhi`,
  `Papers.arxiv_2404_10117.gmqPhi_one_eq_unnormalizedMultiquadric`,
  `Papers.arxiv_2404_10117.gmqKernel`.
* Eq. (2): `Papers.arxiv_2404_10117.gmqMatrix`, `Papers.arxiv_2404_10117.gmqMatrix_one_det`,
  `Papers.arxiv_2404_10117.gmqAugMatrix`, `Papers.arxiv_2404_10117.gmqAugMatrix_snoc`.
* Eq. (3): `Papers.arxiv_2404_10117.gmqBlockMatrix`, `Papers.arxiv_2404_10117.det_gmqBlockMatrix`,
  `Papers.arxiv_2404_10117.det_gmqBlockMatrix_zero_split`, `Papers.arxiv_2404_10117.gmqCoeffA`,
  `Papers.arxiv_2404_10117.gmqFunA`, `Papers.arxiv_2404_10117.gmqFunB`,
  `Papers.arxiv_2404_10117.gmqFunA_mem_span`,
  `Papers.arxiv_2404_10117.gmqFunB_mem_span_one_add_prod`,
  `Papers.arxiv_2404_10117.det_gmqAugMatrix_eq`,
  `Papers.arxiv_2404_10117.det_gmqMatrix_two_ne_zero`, `Papers.arxiv_2404_10117.gmqCoeffA_ne_zero`.
-/

public section

open scoped Matrix
open RadialBasis

namespace Papers.arxiv_2404_10117

/-! ### Generic symmetric doubly-bordered block matrix identities -/

section BlockMatrix

private def borderMatrix {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (z w : Fin n → R) (d : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.snoc (fun i : Fin n ↦ Fin.snoc (A i) (w i)) (Fin.snoc z d))

@[simp]
private lemma borderMatrix_apply_castSucc_castSucc {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (z w : Fin n → R) (d : R) (i j : Fin n) :
    borderMatrix A z w d i.castSucc j.castSucc = A i j := by
  simp [borderMatrix]

@[simp]
private lemma borderMatrix_apply_castSucc_last {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (z w : Fin n → R) (d : R) (i : Fin n) :
    borderMatrix A z w d i.castSucc (Fin.last n) = w i := by
  simp [borderMatrix]

@[simp]
private lemma borderMatrix_apply_last_castSucc {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (z w : Fin n → R) (d : R) (j : Fin n) :
    borderMatrix A z w d (Fin.last n) j.castSucc = z j := by
  simp [borderMatrix]

@[simp]
private lemma borderMatrix_apply_last_last {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (z w : Fin n → R) (d : R) :
    borderMatrix A z w d (Fin.last n) (Fin.last n) = d := by
  simp [borderMatrix]

private lemma borderMatrix_transpose {n : ℕ} {R : Type*}
    (A : Matrix (Fin n) (Fin n) R) (z w : Fin n → R) (d : R) :
    (borderMatrix A z w d)ᵀ = borderMatrix Aᵀ w z d := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

private lemma borderMatrix_isSymm {n : ℕ} {R : Type*} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsSymm) (u : Fin n → R) (d : R) :
    (borderMatrix A u u d).IsSymm := by
  rw [Matrix.IsSymm, borderMatrix_transpose, hA.eq]

private lemma borderMatrix_updateRow_last {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (z w z' : Fin n → R) (d d' : R) :
    (borderMatrix A z w d).updateRow (Fin.last n) (Fin.snoc z' d') =
      borderMatrix A z' w d' := by
  ext r c
  induction r using Fin.lastCases with
  | last => induction c using Fin.lastCases <;> simp
  | cast r =>
    rw [Matrix.updateRow_ne (Fin.castSucc_lt_last r).ne]
    induction c using Fin.lastCases <;> simp

private lemma borderMatrix_updateCol_last {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (z w w' : Fin n → R) (d d' : R) :
    (borderMatrix A z w d).updateCol (Fin.last n) (Fin.snoc w' d') =
      borderMatrix A z w' d' := by
  ext r c
  induction c using Fin.lastCases with
  | last => induction r using Fin.lastCases <;> simp
  | cast c =>
    rw [Matrix.updateCol_ne (Fin.castSucc_lt_last c).ne]
    induction r using Fin.lastCases <;> simp

private lemma snoc_add_snoc {n : ℕ} {R : Type*} [Add R] (a b : Fin n → R) (c d : R) :
    (Fin.snoc a c : Fin (n + 1) → R) + Fin.snoc b d = Fin.snoc (a + b) (c + d) := by
  ext i
  induction i using Fin.lastCases <;> simp

private lemma smul_snoc {n : ℕ} {R : Type*} [SMul R R] (t : R) (a : Fin n → R) (c : R) :
    t • (Fin.snoc a c : Fin (n + 1) → R) = Fin.snoc (t • a) (t • c) := by
  ext i
  induction i using Fin.lastCases <;> simp

private lemma det_borderMatrix_one_left {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (w : Fin n → R) :
    (borderMatrix A 0 w 1).det = A.det := by
  rw [Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc]
  have hzero : ∀ j : Fin n,
      (-1 : R) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) *
          borderMatrix A 0 w 1 (Fin.last n) j.castSucc *
          ((borderMatrix A 0 w 1).submatrix (Fin.last n).succAbove j.castSucc.succAbove).det =
        0 := fun j ↦ by simp
  simp only [hzero, Finset.sum_const_zero, zero_add, borderMatrix_apply_last_last, mul_one]
  have hpow : (-1 : R) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
    simp [Fin.val_last, ← two_mul, pow_mul]
  rw [hpow, one_mul]
  congr 1
  ext i j
  simp [Fin.succAbove_last]

private lemma det_borderMatrix_one_right {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (z : Fin n → R) :
    (borderMatrix A z 0 1).det = A.det := by
  rw [← Matrix.det_transpose, borderMatrix_transpose, det_borderMatrix_one_left,
    Matrix.det_transpose]

private lemma det_updateRow_finset_sum {ι α : Type*} [Fintype α] [DecidableEq α]
    {R : Type*} [CommRing R] (M : Matrix α α R) (j : α) (s : Finset ι) (f : ι → α → R) :
    (M.updateRow j (∑ i ∈ s, f i)).det = ∑ i ∈ s, (M.updateRow j (f i)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero j (fun c ↦ by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateRow_add, ih]

private lemma det_borderMatrix_zero {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (z w : Fin n → R) :
    (borderMatrix A z w 0).det = -∑ i : Fin n, z i * (A.adjugate *ᵥ w) i := by
  classical
  let B := borderMatrix A z w 0
  have hrow : B = B.updateRow (Fin.last n) (∑ i : Fin n, z i • Pi.single i.castSucc (1 : R)) := by
    ext r c
    induction r using Fin.lastCases with
    | last =>
      rw [Matrix.updateRow_self]
      induction c using Fin.lastCases with
      | last => simp [B, (Fin.castSucc_lt_last _).ne]
      | cast j => simp [B, Pi.single_apply, Fin.castSucc_inj]
    | cast r => rw [Matrix.updateRow_ne (Fin.castSucc_lt_last r).ne]
  change B.det = _
  rw [hrow, det_updateRow_finset_sum]
  simp_rw [Matrix.det_updateRow_smul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let P := B.updateRow (Fin.last n) (Pi.single i.castSucc (1 : R))
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i.castSucc (Fin.last n)
  have hne : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
  have hperm : (P.submatrix id σ).det = -P.det := by
    rw [← Matrix.det_transpose (P.submatrix id σ), Matrix.transpose_submatrix,
      Matrix.det_permute, Matrix.det_transpose, Equiv.Perm.sign_swap hne]
    simp
  have hsucc : (P.submatrix id σ).det = (A.adjugate *ᵥ w) i := by
    rw [Matrix.det_succ_row (P.submatrix id σ) (Fin.last n), Fin.sum_univ_castSucc]
    have hzero : ∀ j : Fin n,
        (-1 : R) ^ ((Fin.last n : ℕ) + (j.castSucc : ℕ)) *
            (P.submatrix id σ) (Fin.last n) j.castSucc *
            (((P.submatrix id σ).submatrix (Fin.last n).succAbove j.castSucc.succAbove).det) =
          0 := by
      intro j
      have hj_ne : σ j.castSucc ≠ i.castSucc := by
        intro heq
        have := σ.injective (heq.trans (Equiv.swap_apply_right i.castSucc (Fin.last n)).symm)
        exact (Fin.castSucc_lt_last j).ne this
      simp [P, Matrix.updateRow_self, hj_ne]
    simp only [hzero, Finset.sum_const_zero, zero_add]
    have hlast : (P.submatrix id σ) (Fin.last n) (Fin.last n) = 1 := by
      simp [P, σ, Matrix.updateRow_self]
    have hpow : (-1 : R) ^ ((Fin.last n : ℕ) + (Fin.last n : ℕ)) = 1 := by
      simp [Fin.val_last, ← two_mul, pow_mul]
    rw [hlast, hpow, mul_one, one_mul]
    have hminor :
        ((P.submatrix id σ).submatrix (Fin.last n).succAbove (Fin.last n).succAbove) =
          A.updateCol i w := by
      ext r c
      simp only [Matrix.submatrix_apply, id_eq, Fin.succAbove_last]
      by_cases hci : c = i
      · subst hci
        simp [P, σ, B, Matrix.updateCol_self]
      · have hci' : c.castSucc ≠ i.castSucc := fun h ↦ hci (Fin.castSucc_inj.mp h)
        have hcl' : c.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last c).ne
        have hswap : σ c.castSucc = c.castSucc := Equiv.swap_apply_of_ne_of_ne hci' hcl'
        simp [P, B, hswap, Matrix.updateCol_ne hci]
    rw [hminor, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  change z i * P.det = -(z i * (A.adjugate *ᵥ w) i)
  rw [← hsucc, hperm, mul_neg, neg_neg]

/-- The symmetric $(m + 2) \times (m + 2)$ doubly-bordered block matrix
$$
\begin{pmatrix}
M & u & v \\
u^{\mathsf{T}} & 1 & t \\
v^{\mathsf{T}} & t & 1
\end{pmatrix}
$$
constructed from `M : Matrix (Fin m) (Fin m) R`, border vectors `u v : Fin m → R`, and
off-diagonal entry `t : R`. -/
def gmqBlockMatrix {m : ℕ} {R : Type*} [One R] (M : Matrix (Fin m) (Fin m) R)
    (u v : Fin m → R) (t : R) : Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
    Matrix.of (Fin.snoc (fun i : Fin m ↦ Fin.snoc (M i) (u i)) (Fin.snoc u 1))
  let w : Fin (m + 1) → R := Fin.snoc v t
  Matrix.of (Fin.snoc (fun i : Fin (m + 1) ↦ Fin.snoc (M₁ i) (w i)) (Fin.snoc w 1))

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqBlockMatrix`. -/
theorem gmqBlockMatrix_def {m : ℕ} {R : Type*} [One R] (M : Matrix (Fin m) (Fin m) R)
    (u v : Fin m → R) (t : R) :
    gmqBlockMatrix M u v t =
      let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
        Matrix.of (Fin.snoc (fun i : Fin m ↦ Fin.snoc (M i) (u i)) (Fin.snoc u 1))
      let w : Fin (m + 1) → R := Fin.snoc v t
      Matrix.of (Fin.snoc (fun i : Fin (m + 1) ↦ Fin.snoc (M₁ i) (w i)) (Fin.snoc w 1)) := by
  rfl

@[simp]
theorem gmqBlockMatrix_apply_castSucc_castSucc {m : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (t : R) (i j : Fin m) :
    gmqBlockMatrix M u v t i.castSucc.castSucc j.castSucc.castSucc = M i j := by
  simp [gmqBlockMatrix]

@[simp]
theorem gmqBlockMatrix_apply_castSucc_penult {m : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (t : R) (i : Fin m) :
    gmqBlockMatrix M u v t i.castSucc.castSucc (Fin.last m).castSucc = u i := by
  simp [gmqBlockMatrix]

@[simp]
theorem gmqBlockMatrix_apply_penult_castSucc {m : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (t : R) (j : Fin m) :
    gmqBlockMatrix M u v t (Fin.last m).castSucc j.castSucc.castSucc = u j := by
  simp [gmqBlockMatrix]

@[simp]
theorem gmqBlockMatrix_apply_penult_penult {m : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (t : R) :
    gmqBlockMatrix M u v t (Fin.last m).castSucc (Fin.last m).castSucc = 1 := by
  simp [gmqBlockMatrix]

@[simp]
theorem gmqBlockMatrix_apply_castSucc_last {m : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (t : R) (i : Fin m) :
    gmqBlockMatrix M u v t i.castSucc.castSucc (Fin.last (m + 1)) = v i := by
  simp [gmqBlockMatrix]

@[simp]
theorem gmqBlockMatrix_apply_last_castSucc {m : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (t : R) (j : Fin m) :
    gmqBlockMatrix M u v t (Fin.last (m + 1)) j.castSucc.castSucc = v j := by
  simp [gmqBlockMatrix]

@[simp]
theorem gmqBlockMatrix_apply_penult_last {m : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (t : R) :
    gmqBlockMatrix M u v t (Fin.last m).castSucc (Fin.last (m + 1)) = t := by
  simp [gmqBlockMatrix]

@[simp]
theorem gmqBlockMatrix_apply_last_penult {m : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (t : R) :
    gmqBlockMatrix M u v t (Fin.last (m + 1)) (Fin.last m).castSucc = t := by
  simp [gmqBlockMatrix]

@[simp]
theorem gmqBlockMatrix_apply_last_last {m : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (t : R) :
    gmqBlockMatrix M u v t (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
  simp [gmqBlockMatrix]

private lemma gmqBlockMatrix_eq_borderMatrix {m : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) (t : R) :
    gmqBlockMatrix M u v t =
      borderMatrix (borderMatrix M u u 1) (Fin.snoc v t) (Fin.snoc v t) 1 := by
  rfl

/-- `Papers.arxiv_2404_10117.gmqBlockMatrix M u v t` is symmetric whenever `M` is symmetric. -/
theorem gmqBlockMatrix_isSymm {m : ℕ} {R : Type*} [One R] {M : Matrix (Fin m) (Fin m) R}
    (hM : M.IsSymm) (u v : Fin m → R) (t : R) :
    (gmqBlockMatrix M u v t).IsSymm :=
  borderMatrix_isSymm (borderMatrix_isSymm hM u 1) (Fin.snoc v t) 1

private lemma det_borderMatrix_penult_row {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (u : Fin m → R) (w' : Fin (m + 1) → R) :
    (borderMatrix (borderMatrix M u u 1) (Pi.single (Fin.last m) 1) w' 0).det =
      -(borderMatrix M u (fun i ↦ w' i.castSucc) (w' (Fin.last m))).det := by
  let M₁ := borderMatrix M u u 1
  let C := borderMatrix M₁ (Pi.single (Fin.last m) 1) w' 0
  rw [Matrix.det_succ_row C (Fin.last (m + 1)), Fin.sum_univ_castSucc]
  have hlast_col :
      (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (Fin.last (m + 1) : ℕ)) *
          C (Fin.last (m + 1)) (Fin.last (m + 1)) *
          (C.submatrix (Fin.last (m + 1)).succAbove (Fin.last (m + 1)).succAbove).det =
        0 := by
    simp [C]
  rw [hlast_col, add_zero, Fin.sum_univ_castSucc]
  have hcast_zero : ∑ j : Fin m,
      (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (j.castSucc.castSucc : ℕ)) *
          C (Fin.last (m + 1)) j.castSucc.castSucc *
          (C.submatrix (Fin.last (m + 1)).succAbove j.castSucc.castSucc.succAbove).det =
        0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last j).ne
    simp [C, hne]
  rw [hcast_zero, zero_add]
  have hpow : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).castSucc : ℕ)) = -1 := by
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [show m + 1 + m = 2 * m + 1 by omega, pow_add, pow_mul]
    norm_num
  have hcent : C (Fin.last (m + 1)) (Fin.last m).castSucc = 1 := by
    simp [C]
  rw [hpow, hcent, mul_one, neg_one_mul]
  refine congrArg (fun X : Matrix (Fin (m + 1)) (Fin (m + 1)) R ↦ -X.det) ?_
  ext r c
  simp only [C, Matrix.submatrix_apply, Fin.succAbove_last]
  induction c using Fin.lastCases with
  | last =>
    have hsucc : (Fin.last m).castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
      rw [Fin.succAbove_castSucc_self, Fin.succ_last]
    rw [hsucc]
    induction r using Fin.lastCases <;> simp [M₁]
  | cast c =>
    have hsucc : (Fin.last m).castSucc.succAbove c.castSucc = c.castSucc.castSucc :=
      Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last c)
    rw [hsucc]
    induction r using Fin.lastCases <;> simp [M₁]

/-- **Quadratic determinant expansion** for the symmetric doubly-bordered matrix
`Papers.arxiv_2404_10117.gmqBlockMatrix M u v t` over any commutative ring `R`:
$$\det(B(t)) = -\det(M)\,t^2 + 2\bigl(\sum_j (\mathrm{adj}(M) u)_j v_j\bigr)\,t + \det(B(0)).$$ -/
theorem det_gmqBlockMatrix {m : ℕ} {R : Type*} [CommRing R]
    {M : Matrix (Fin m) (Fin m) R} (hM : M.IsSymm) (u v : Fin m → R) (t : R) :
    (gmqBlockMatrix M u v t).det =
      -M.det * t ^ 2 + (2 * ∑ j : Fin m, (M.adjugate *ᵥ u) j * v j) * t +
        (gmqBlockMatrix M u v 0).det := by
  classical
  let M₁ := borderMatrix M u u 1
  let e : Fin (m + 1) → R := Pi.single (Fin.last m) 1
  have he_snoc : (Fin.snoc v t : Fin (m + 1) → R) = Fin.snoc v 0 + t • e := by
    ext i
    induction i using Fin.lastCases <;> simp [e]
  have hrow_vec : (Fin.snoc (Fin.snoc v t : Fin (m + 1) → R) (1 : R) : Fin (m + 2) → R) =
      Fin.snoc (Fin.snoc v (0 : R) : Fin (m + 1) → R) 1 + t • Fin.snoc e 0 := by
    rw [he_snoc, smul_snoc, smul_zero, snoc_add_snoc, add_zero]
  have hcol_vec1 : (Fin.snoc (Fin.snoc v t : Fin (m + 1) → R) (1 : R) : Fin (m + 2) → R) =
      Fin.snoc (Fin.snoc v (0 : R) : Fin (m + 1) → R) 1 + t • Fin.snoc e 0 := hrow_vec
  have hcol_vec0 : (Fin.snoc (Fin.snoc v t : Fin (m + 1) → R) (0 : R) : Fin (m + 2) → R) =
      Fin.snoc (Fin.snoc v (0 : R) : Fin (m + 1) → R) 0 + t • Fin.snoc e 0 := by
    rw [he_snoc, smul_snoc, smul_zero, snoc_add_snoc, add_zero]
  have hdet1 : (borderMatrix M₁ (Fin.snoc v t) (Fin.snoc v t) 1).det =
      (borderMatrix M₁ (Fin.snoc v 0) (Fin.snoc v t) 1).det +
        t * (borderMatrix M₁ e (Fin.snoc v t) 0).det := by
    rw [← borderMatrix_updateRow_last M₁ (Fin.snoc v 0) (Fin.snoc v t) (Fin.snoc v t) 1 1,
      hrow_vec, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      borderMatrix_updateRow_last, borderMatrix_updateRow_last]
  have hdet2 : (borderMatrix M₁ (Fin.snoc v 0) (Fin.snoc v t) 1).det =
      (borderMatrix M₁ (Fin.snoc v 0) (Fin.snoc v 0) 1).det +
        t * (borderMatrix M₁ (Fin.snoc v 0) e 0).det := by
    rw [← borderMatrix_updateCol_last M₁ (Fin.snoc v 0) (Fin.snoc v 0) (Fin.snoc v t) 1 1,
      hcol_vec1, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      borderMatrix_updateCol_last, borderMatrix_updateCol_last]
  have hdet3 : (borderMatrix M₁ e (Fin.snoc v t) 0).det =
      (borderMatrix M₁ e (Fin.snoc v 0) 0).det + t * (borderMatrix M₁ e e 0).det := by
    rw [← borderMatrix_updateCol_last M₁ e (Fin.snoc v 0) (Fin.snoc v t) 0 0,
      hcol_vec0, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      borderMatrix_updateCol_last, borderMatrix_updateCol_last]
  have hE_det : (borderMatrix M₁ e e 0).det = -M.det := by
    rw [det_borderMatrix_penult_row]
    have hsub : borderMatrix M u (fun i : Fin m ↦ e i.castSucc) (e (Fin.last m)) =
        borderMatrix M u 0 1 := by
      congr 1
      · ext i; simp [e, (Fin.castSucc_lt_last i).ne]
      · simp [e]
    rw [hsub, det_borderMatrix_one_right]
  have hsymm_adj : ∑ i : Fin m, u i * (M.adjugate *ᵥ v) i =
      ∑ j : Fin m, (M.adjugate *ᵥ u) j * v j := by
    have hadj : M.adjugateᵀ = M.adjugate := by
      rw [Matrix.adjugate_transpose, hM.eq]
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : M.adjugate i j = M.adjugate j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hadj j) i
    rw [hij]
    ring
  have hC₀_det : (borderMatrix M₁ e (Fin.snoc v 0) 0).det =
      ∑ j : Fin m, (M.adjugate *ᵥ u) j * v j := by
    rw [det_borderMatrix_penult_row]
    have hsub : borderMatrix M u
        (fun i : Fin m ↦ (Fin.snoc v (0 : R) : Fin (m + 1) → R) i.castSucc)
        ((Fin.snoc v (0 : R) : Fin (m + 1) → R) (Fin.last m)) =
        borderMatrix M u v 0 := by
      congr 1
      · ext i; simp
      · simp
    rw [hsub, det_borderMatrix_zero, neg_neg, hsymm_adj]
  have hD_det : (borderMatrix M₁ (Fin.snoc v 0) e 0).det =
      (borderMatrix M₁ e (Fin.snoc v 0) 0).det := by
    rw [← Matrix.det_transpose, borderMatrix_transpose, (borderMatrix_isSymm hM u 1).eq]
  rw [gmqBlockMatrix_eq_borderMatrix, gmqBlockMatrix_eq_borderMatrix, hdet1, hdet2, hdet3,
    hE_det, hD_det, hC₀_det]
  ring

/-- **Zero-corner decomposition**: over any commutative ring `R`, `(gmqBlockMatrix M u v 0).det`
splits into the constant `(gmqBlockMatrix M u 0 0).det` plus a pure quadratic form in `v` (with
zero linear term). -/
theorem det_gmqBlockMatrix_zero_split {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) :
    (gmqBlockMatrix M u v 0).det =
      (gmqBlockMatrix M u 0 0).det -
        ∑ i : Fin m, ∑ j : Fin m,
          ((gmqBlockMatrix M u 0 0).submatrix Fin.castSucc Fin.castSucc).adjugate
            i.castSucc j.castSucc * (v i * v j) := by
  let M₁ := borderMatrix M u u 1
  have hrow : (Fin.snoc (Fin.snoc v (0 : R) : Fin (m + 1) → R) (1 : R) : Fin (m + 2) → R) =
      Fin.snoc (0 : Fin (m + 1) → R) 1 +
        Fin.snoc (Fin.snoc v (0 : R) : Fin (m + 1) → R) 0 := by
    rw [snoc_add_snoc, zero_add, add_zero]
  have hsplit : (borderMatrix M₁ (Fin.snoc v 0) (Fin.snoc v 0) 1).det =
      (borderMatrix M₁ 0 (Fin.snoc v 0) 1).det +
        (borderMatrix M₁ (Fin.snoc v 0) (Fin.snoc v 0) 0).det := by
    rw [← borderMatrix_updateRow_last M₁ 0 (Fin.snoc v 0) (Fin.snoc v 0) 1 1,
      hrow, Matrix.det_updateRow_add, borderMatrix_updateRow_last, borderMatrix_updateRow_last]
  have hconst : (borderMatrix M₁ 0 (Fin.snoc v 0) 1).det = (gmqBlockMatrix M u 0 0).det := by
    have h0 : gmqBlockMatrix M u 0 0 = borderMatrix M₁ 0 0 1 := by
      rw [gmqBlockMatrix_eq_borderMatrix]
      congr 1 <;> ext i <;> induction i using Fin.lastCases <;> simp
    rw [det_borderMatrix_one_left, h0, det_borderMatrix_one_left]
  have hquad : (borderMatrix M₁ (Fin.snoc v 0) (Fin.snoc v 0) 0).det =
      -∑ i : Fin m, ∑ j : Fin m, M₁.adjugate i.castSucc j.castSucc * (v i * v j) := by
    rw [det_borderMatrix_zero]
    congr 1
    rw [Fin.sum_univ_castSucc]
    have hlast_i : (Fin.snoc v (0 : R) : Fin (m + 1) → R) (Fin.last m) *
        (M₁.adjugate *ᵥ (Fin.snoc v (0 : R) : Fin (m + 1) → R)) (Fin.last m) = 0 := by
      simp
    rw [hlast_i, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.snoc_castSucc, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      Fin.snoc_last, mul_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hM₁ : (gmqBlockMatrix M u 0 0).submatrix Fin.castSucc Fin.castSucc = M₁ := by
    ext i j
    simp [gmqBlockMatrix_eq_borderMatrix, borderMatrix, M₁]
  rw [gmqBlockMatrix_eq_borderMatrix, hsplit, hconst, hquad, hM₁, sub_eq_add_neg]

end BlockMatrix

/-! ### Generalized Multiquadric profile, kernel, interpolation matrix, and expansion -/

section Profile

/-- The Generalized MultiQuadrics (GMQ) radial profile
$\phi(r) = (1 + (\varepsilon r)^{2k})^\beta$. -/
noncomputable def gmqPhi (k : ℕ) (ε β r : ℝ) : ℝ :=
  (1 + (ε * r) ^ (2 * k)) ^ β

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqPhi`. -/
theorem gmqPhi_def (k : ℕ) (ε β r : ℝ) :
    gmqPhi k ε β r = (1 + (ε * r) ^ (2 * k)) ^ β := by rfl

@[simp, grind =]
theorem gmqPhi_zero {k : ℕ} (hk : 1 ≤ k) (ε β : ℝ) : gmqPhi k ε β 0 = 1 := by
  have h2k : 2 * k ≠ 0 := by omega
  simp [gmqPhi, h2k]

@[simp, grind =]
theorem gmqPhi_neg (k : ℕ) (ε β r : ℝ) : gmqPhi k ε β (-r) = gmqPhi k ε β r := by
  have heven : Even (2 * k) := even_two_mul k
  simp [gmqPhi, mul_neg, heven.neg_pow]

/-- Strict positivity of `Papers.arxiv_2404_10117.gmqPhi` for all parameters `k, ε, β, r`. -/
theorem gmqPhi_pos (k : ℕ) (ε β r : ℝ) : 0 < gmqPhi k ε β r := by
  have hnonneg : 0 ≤ (ε * r) ^ (2 * k) := by
    rw [mul_comm 2 k, pow_mul]
    exact sq_nonneg ((ε * r) ^ k)
  exact Real.rpow_pos_of_pos (by linarith) β

/-- Strict lower bound `1 < gmqPhi k ε β r` when `0 < ε`, `0 < β`, and `0 < r`. -/
theorem gmqPhi_gt_one_of_pos {k : ℕ} {ε β r : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) (hr : 0 < r) : 1 < gmqPhi k ε β r := by
  have hpow : 0 < (ε * r) ^ (2 * k) := pow_pos (mul_pos hε hr) (2 * k)
  exact Real.one_lt_rpow (by linarith) hβ

/-- Specialization at $k = 1$: `gmqPhi 1 ε β r` matches
`unnormalizedMultiquadric (2 * β) 1 (ε * r)`. -/
theorem gmqPhi_one_eq_unnormalizedMultiquadric (ε β r : ℝ) :
    gmqPhi 1 ε β r = unnormalizedMultiquadric (2 * β) 1 (ε * r) := by
  rw [gmqPhi_def, unnormalizedMultiquadric_def]
  norm_num

end Profile

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The Generalized MultiQuadrics radial kernel $K_{k,\varepsilon,\beta}(x, y) = \phi(\|x - y\|)$
on a seminormed additive commutative group. -/
noncomputable def gmqKernel (k : ℕ) (ε β : ℝ) (x y : E) : ℝ :=
  gmqPhi k ε β ‖x - y‖

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqKernel`. -/
theorem gmqKernel_def (k : ℕ) (ε β : ℝ) (x y : E) :
    gmqKernel k ε β x y = gmqPhi k ε β ‖x - y‖ := by rfl

@[simp, grind =]
theorem gmqKernel_self {k : ℕ} (hk : 1 ≤ k) (ε β : ℝ) (x : E) :
    gmqKernel k ε β x x = 1 := by
  simp [gmqKernel, hk]

/-- Symmetry of the GMQ kernel: `gmqKernel k ε β x y = gmqKernel k ε β y x`. -/
theorem gmqKernel_symm (k : ℕ) (ε β : ℝ) (x y : E) :
    gmqKernel k ε β x y = gmqKernel k ε β y x := by
  rw [gmqKernel, gmqKernel, norm_sub_rev]

/-- Strict positivity of `Papers.arxiv_2404_10117.gmqKernel`. -/
theorem gmqKernel_pos (k : ℕ) (ε β : ℝ) (x y : E) : 0 < gmqKernel k ε β x y :=
  gmqPhi_pos k ε β ‖x - y‖

/-- Expresses `Papers.arxiv_2404_10117.gmqKernel` in terms of the squared norm `‖x - y‖ ^ 2`. -/
theorem gmqKernel_eq_sq_pow (k : ℕ) (ε β : ℝ) (x y : E) :
    gmqKernel k ε β x y = (1 + ε ^ (2 * k) * (‖x - y‖ ^ 2) ^ k) ^ β := by
  rw [gmqKernel_def, gmqPhi_def, mul_pow, pow_mul ‖x - y‖ 2 k]

/-- At $k = 1$ and $\varepsilon = 1$, `gmqKernel` agrees with `unnormalizedMultiquadricKernel`. -/
theorem gmqKernel_one_one_eq_unnormalizedMultiquadricKernel (β : ℝ) (x y : E) :
    gmqKernel 1 1 β x y = unnormalizedMultiquadricKernel (2 * β) 1 x y := by
  rw [gmqKernel_def, unnormalizedMultiquadricKernel_def, gmqPhi_one_eq_unnormalizedMultiquadric,
    one_mul]

/-- At $k = 1$ on a normed space over $\mathbb{R}$, `gmqKernel 1 ε β x y` agrees with
`unnormalizedMultiquadricKernel (2 * β) 1 (ε • x) (ε • y)`. -/
theorem gmqKernel_one_eq_unnormalizedMultiquadricKernel [NormedSpace ℝ E]
    (ε β : ℝ) (x y : E) :
    gmqKernel 1 ε β x y = unnormalizedMultiquadricKernel (2 * β) 1 (ε • x) (ε • y) := by
  rw [gmqKernel_def, unnormalizedMultiquadricKernel_def, gmqPhi_one_eq_unnormalizedMultiquadric,
    unnormalizedMultiquadric_def, unnormalizedMultiquadric_def, ← smul_sub, norm_smul,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]

/-- The $n \times n$ GMQ interpolation matrix $V_n = [K_{k,\varepsilon,\beta}(x_i, x_j)]$. -/
noncomputable def gmqMatrix {n : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin n → E) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ gmqKernel k ε β (x i) (x j)

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqMatrix`. -/
theorem gmqMatrix_def {n : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin n → E) :
    gmqMatrix k ε β x = Matrix.of fun i j ↦ gmqKernel k ε β (x i) (x j) := by rfl

@[simp, grind =]
theorem gmqMatrix_apply {n : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin n → E) (i j : Fin n) :
    gmqMatrix k ε β x i j = gmqKernel k ε β (x i) (x j) := by rfl

/-- The GMQ interpolation matrix `gmqMatrix k ε β x` is symmetric. -/
theorem gmqMatrix_isSymm {n : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin n → E) :
    (gmqMatrix k ε β x).IsSymm := by
  ext i j
  simp [gmqKernel_symm]

/-- Base case $n = 1$: $\det(V_1) = 1$ whenever $1 \le k$. -/
theorem gmqMatrix_one_det {k : ℕ} (hk : 1 ≤ k) (ε β : ℝ) (x : Fin 1 → E) :
    (gmqMatrix k ε β x).det = 1 := by
  rw [Matrix.det_fin_one, gmqMatrix_apply, gmqKernel_self hk]

/-- Permuting the sample nodes leaves the GMQ interpolation determinant unchanged. -/
theorem det_gmqMatrix_reindex {n : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin n → E) (e : Fin n ≃ Fin n) :
    (gmqMatrix k ε β (x ∘ e)).det = (gmqMatrix k ε β x).det := by
  have hsub : gmqMatrix k ε β (x ∘ e) = (gmqMatrix k ε β x).submatrix e e := by
    ext i j; simp
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- The $(m + 2) \times (m + 2)$ augmented GMQ matrix $A(z) = V_{m+2}(x_0, \dots, x_m, z)$. -/
noncomputable def gmqAugMatrix {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) (z : E) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
  gmqMatrix k ε β (Fin.snoc x z)

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqAugMatrix`. -/
theorem gmqAugMatrix_def {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) (z : E) :
    gmqAugMatrix k ε β x z = gmqMatrix k ε β (Fin.snoc x z) := by rfl

/-- Evaluating the augmented matrix $A(z)$ at $z = x_{m+1}$ recovers $V_{m+2}$. -/
@[simp]
theorem gmqAugMatrix_snoc {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 2) → E) :
    gmqAugMatrix k ε β (Fin.init x) (x (Fin.last (m + 1))) = gmqMatrix k ε β x := by
  rw [gmqAugMatrix_def, Fin.snoc_init_self]

/-- Permuting the first $m + 1$ nodes preserves the determinant of
`Papers.arxiv_2404_10117.gmqAugMatrix`. -/
theorem det_gmqAugMatrix_reindex {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) (z : E)
    (e : Fin (m + 1) ≃ Fin (m + 1)) :
    (gmqAugMatrix k ε β (x ∘ e) z).det = (gmqAugMatrix k ε β x z).det := by
  let e' : Fin (m + 2) ≃ Fin (m + 2) :=
    { toFun := Fin.lastCases (Fin.last (m + 1)) fun i ↦ (e i).castSucc
      invFun := Fin.lastCases (Fin.last (m + 1)) fun i ↦ (e.symm i).castSucc
      left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
      right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
  have hcomp : Fin.snoc (x ∘ e) z = (Fin.snoc x z) ∘ e' := by
    ext i
    induction i using Fin.lastCases with
    | last => simp [e']
    | cast i => simp [e']
  rw [gmqAugMatrix_def, gmqAugMatrix_def, hcomp, det_gmqMatrix_reindex]

/-- Identification of `Papers.arxiv_2404_10117.gmqAugMatrix` with
`Papers.arxiv_2404_10117.gmqBlockMatrix` for `1 ≤ k`. -/
theorem gmqAugMatrix_eq_gmqBlockMatrix {m : ℕ} {k : ℕ} (hk : 1 ≤ k) (ε β : ℝ)
    (x : Fin (m + 1) → E) (z : E) :
    gmqAugMatrix k ε β x z =
      gmqBlockMatrix (gmqMatrix k ε β (Fin.init x))
        (fun i ↦ gmqKernel k ε β (x i.castSucc) (x (Fin.last m)))
        (fun i ↦ gmqKernel k ε β z (x i.castSucc))
        (gmqKernel k ε β z (x (Fin.last m))) := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [gmqAugMatrix, hk]
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp [gmqAugMatrix]
      | cast j => simp [gmqAugMatrix]
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [gmqAugMatrix, gmqKernel_symm]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [gmqAugMatrix, hk]
        | cast j => simp [gmqAugMatrix, gmqKernel_symm]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [gmqAugMatrix, gmqKernel_symm]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp [gmqAugMatrix]
        | cast j => simp [gmqAugMatrix, Fin.init]

/-- The coefficient vector $2\,(\mathrm{adj}(V_m) u)$ of the linear term $a(z)$ in the quadratic
expansion of $\det(A(z))$. -/
noncomputable def gmqCoeffA {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) : Fin m → ℝ :=
  fun j ↦ 2 * ((gmqMatrix k ε β (Fin.init x)).adjugate *ᵥ
    fun i ↦ gmqKernel k ε β (x i.castSucc) (x (Fin.last m))) j

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqCoeffA`. -/
theorem gmqCoeffA_def {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) :
    gmqCoeffA k ε β x = fun j ↦ 2 * ((gmqMatrix k ε β (Fin.init x)).adjugate *ᵥ
      fun i ↦ gmqKernel k ε β (x i.castSucc) (x (Fin.last m))) j := by rfl

/-- The linear-coefficient function $a(z) = \sum_{j < m} (2\,\mathrm{adj}(V_m) u)_j \phi_j(z)$ in
the quadratic expansion of $\det(A(z))$. -/
noncomputable def gmqFunA {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) (z : E) : ℝ :=
  ∑ j : Fin m, gmqCoeffA k ε β x j * gmqKernel k ε β z (x j.castSucc)

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqFunA`. -/
theorem gmqFunA_def {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) (z : E) :
    gmqFunA k ε β x z =
      ∑ j : Fin m, gmqCoeffA k ε β x j * gmqKernel k ε β z (x j.castSucc) := by rfl

/-- The function `gmqFunA k ε β x` lies in $\mathrm{span}\{\phi_0, \dots, \phi_{m-1}\}$. -/
theorem gmqFunA_mem_span {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) :
    gmqFunA k ε β x ∈
      Submodule.span ℝ (Set.range fun j : Fin m ↦ fun z ↦ gmqKernel k ε β z (x j.castSucc)) := by
  have heq : gmqFunA k ε β x =
      ∑ j : Fin m, gmqCoeffA k ε β x j • (fun z ↦ gmqKernel k ε β z (x j.castSucc)) := by
    ext z
    simp [gmqFunA]
  rw [heq]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Evaluating `Papers.arxiv_2404_10117.gmqFunA` at a base node `x i.castSucc` (`i : Fin m`)
simplifies via $V_m\,\mathrm{adj}(V_m) = \det(V_m) I$ to
$2 \det(V_m)\,K_{k,\varepsilon,\beta}(x_i, x_m)$. -/
theorem gmqFunA_apply_init {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) (i : Fin m) :
    gmqFunA k ε β x (x i.castSucc) =
      2 * (gmqMatrix k ε β (Fin.init x)).det *
        gmqKernel k ε β (x i.castSucc) (x (Fin.last m)) := by
  let M := gmqMatrix k ε β (Fin.init x)
  let u : Fin m → ℝ := fun j ↦ gmqKernel k ε β (x j.castSucc) (x (Fin.last m))
  have hrow : gmqFunA k ε β x (x i.castSucc) = 2 * (M *ᵥ (M.adjugate *ᵥ u)) i := by
    rw [gmqFunA_def]
    simp only [gmqCoeffA, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hsym : gmqKernel k ε β (x i.castSucc) (x j.castSucc) = M i j := by
      simp [M, Fin.init]
    rw [← hsym]
    dsimp only [M, u]
    ring
  rw [hrow, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [M, u, mul_assoc]

/-- The trailing function $b(z) = \det(B(0))$ in the quadratic expansion of $\det(A(z))$. -/
noncomputable def gmqFunB {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) (z : E) : ℝ :=
  (gmqBlockMatrix (gmqMatrix k ε β (Fin.init x))
    (fun i ↦ gmqKernel k ε β (x i.castSucc) (x (Fin.last m)))
    (fun i ↦ gmqKernel k ε β z (x i.castSucc)) 0).det

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqFunB`. -/
theorem gmqFunB_def {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) (z : E) :
    gmqFunB k ε β x z =
      (gmqBlockMatrix (gmqMatrix k ε β (Fin.init x))
        (fun i ↦ gmqKernel k ε β (x i.castSucc) (x (Fin.last m)))
        (fun i ↦ gmqKernel k ε β z (x i.castSucc)) 0).det := by rfl

/-- The function `gmqFunB k ε β x` lies in
$\mathrm{span}(\{1\} \cup \{\phi_i \phi_j : i, j < m\})$. -/
theorem gmqFunB_mem_span_one_add_prod {m : ℕ} (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E) :
    gmqFunB k ε β x ∈ Submodule.span ℝ
      (Set.insert (1 : E → ℝ)
        (Set.range fun p : Fin m × Fin m ↦
          fun z ↦ gmqKernel k ε β z (x p.1.castSucc) * gmqKernel k ε β z (x p.2.castSucc))) := by
  let M := gmqMatrix k ε β (Fin.init x)
  let u : Fin m → ℝ := fun i ↦ gmqKernel k ε β (x i.castSucc) (x (Fin.last m))
  let c₀ : ℝ := (gmqBlockMatrix M u 0 0).det
  let c₁ : Fin m → Fin m → ℝ := fun i j ↦
    ((gmqBlockMatrix M u 0 0).submatrix Fin.castSucc Fin.castSucc).adjugate
      i.castSucc j.castSucc
  have heq : gmqFunB k ε β x =
      c₀ • (1 : E → ℝ) - ∑ i : Fin m, ∑ j : Fin m,
        c₁ i j • (fun z ↦ gmqKernel k ε β z (x i.castSucc) *
          gmqKernel k ε β z (x j.castSucc)) := by
    ext z
    rw [gmqFunB_def]
    simpa [M, u, c₀, c₁] using
      det_gmqBlockMatrix_zero_split M u (fun i ↦ gmqKernel k ε β z (x i.castSucc))
  rw [heq]
  refine Submodule.sub_mem _ ?_ ?_
  · exact Submodule.smul_mem _ c₀ (Submodule.subset_span (Set.mem_insert _ _))
  · refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.smul_mem _ (c₁ i j)
      (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩))

/-- **Quadratic determinant identity** for the augmented GMQ interpolation matrix:
$$
\det(A(z)) = -\det(V_m)\,\phi_m(z)^2 + a(z)\,\phi_m(z) + b(z)
$$
whenever `1 ≤ k`. -/
theorem det_gmqAugMatrix_eq {m : ℕ} {k : ℕ} (hk : 1 ≤ k) (ε β : ℝ)
    (x : Fin (m + 1) → E) (z : E) :
    (gmqAugMatrix k ε β x z).det =
      -(gmqMatrix k ε β (Fin.init x)).det * gmqKernel k ε β z (x (Fin.last m)) ^ 2 +
        gmqFunA k ε β x z * gmqKernel k ε β z (x (Fin.last m)) +
        gmqFunB k ε β x z := by
  rw [gmqAugMatrix_eq_gmqBlockMatrix hk,
    det_gmqBlockMatrix (gmqMatrix_isSymm k ε β (Fin.init x))]
  have hA : (2 * ∑ j : Fin m,
      ((gmqMatrix k ε β (Fin.init x)).adjugate *ᵥ
        fun i ↦ gmqKernel k ε β (x i.castSucc) (x (Fin.last m))) j *
        gmqKernel k ε β z (x j.castSucc)) = gmqFunA k ε β x z := by
    rw [gmqFunA_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [gmqCoeffA, mul_assoc]
  rw [hA, gmqFunB_def]

/-- Exact determinant formula for $2 \times 2$ GMQ matrices when $1 \le k$:
$\det(V_2) = 1 - K(x_0, x_1)^2$. -/
theorem det_gmqMatrix_two {k : ℕ} (hk : 1 ≤ k) (ε β : ℝ) (x : Fin 2 → E) :
    (gmqMatrix k ε β x).det = 1 - gmqKernel k ε β (x 0) (x 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [hk, gmqKernel_symm, sq]

/-- Nonvanishing of `Papers.arxiv_2404_10117.gmqCoeffA` when `1 ≤ m` and `det(V_m) ≠ 0`. -/
theorem gmqCoeffA_ne_zero {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (ε β : ℝ) (x : Fin (m + 1) → E)
    (hdet : (gmqMatrix k ε β (Fin.init x)).det ≠ 0) :
    gmqCoeffA k ε β x ≠ 0 := by
  intro hzero
  let M := gmqMatrix k ε β (Fin.init x)
  let u : Fin m → ℝ := fun i ↦ gmqKernel k ε β (x i.castSucc) (x (Fin.last m))
  have hadj_u : M.adjugate *ᵥ u = 0 := by
    ext j
    have hj : gmqCoeffA k ε β x j = 0 := congrFun hzero j
    rw [gmqCoeffA] at hj
    exact (mul_eq_zero.mp hj).resolve_left two_ne_zero
  have hmul : M.det • u = 0 := by
    calc
      M.det • u = (M.det • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ u := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (M * M.adjugate) *ᵥ u := by rw [Matrix.mul_adjugate]
      _ = M *ᵥ (M.adjugate *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hadj_u, Matrix.mulVec_zero]
  let i₀ : Fin m := ⟨0, hm⟩
  have hi₀ : M.det * u i₀ = 0 := congrFun hmul i₀
  have hu0 : u i₀ = 0 := (mul_eq_zero.mp hi₀).resolve_left hdet
  exact (gmqKernel_pos k ε β (x i₀.castSucc) (x (Fin.last m))).ne' hu0

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E]

/-- For distinct points $x_0 \ne x_1$ in a normed group with $1 \le k$, $\varepsilon > 0$,
and $\beta > 0$, the $2 \times 2$ GMQ matrix has strictly negative determinant. -/
theorem det_gmqMatrix_two_lt_zero {k : ℕ} (hk : 1 ≤ k) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    {x : Fin 2 → E} (hx : x 0 ≠ x 1) :
    (gmqMatrix k ε β x).det < 0 := by
  rw [det_gmqMatrix_two hk]
  have hr : 0 < ‖x 0 - x 1‖ := norm_sub_pos_iff.mpr hx
  have hgt : 1 < gmqKernel k ε β (x 0) (x 1) := gmqPhi_gt_one_of_pos hε hβ hr
  nlinarith

/-- For distinct points $x_0 \ne x_1$ in a normed group with $1 \le k$, $\varepsilon > 0$,
and $\beta > 0$, the $2 \times 2$ GMQ matrix is nonsingular. -/
theorem det_gmqMatrix_two_ne_zero {k : ℕ} (hk : 1 ≤ k) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β)
    {x : Fin 2 → E} (hx : x 0 ≠ x 1) :
    (gmqMatrix k ε β x).det ≠ 0 :=
  (det_gmqMatrix_two_lt_zero hk hε hβ hx).ne

end Normed

end Papers.arxiv_2404_10117
