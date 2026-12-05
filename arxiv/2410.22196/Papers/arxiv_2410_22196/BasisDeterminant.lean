module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alex Kalbach, Ted Chinburg,
"LLL Algorithm for Lattice Basis Reduction", arXiv:2410.22196 (v1),
https://arxiv.org/abs/2410.22196v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_22196.Defs

/-!
# Basis Determinant, Size Function, and Scalar Multiplication Equivariance

Formalization of the basis determinant `D(B) = √(det(Bᵀ B))`, its Gram–Schmidt norm-product formula
for square and rectangular bases, the prefix-determinant size function `S(B)`, Gram–Schmidt norm
bounds and adjacent-swap norm monotonicity, and equivariance of Gram–Schmidt orthogonalization,
LLL reduction predicates, `D(B)`, and `S(B)` under positive scalar multiplication from Section 4 of
Alex Kalbach and Ted Chinburg, *LLL Algorithm for Lattice Basis Reduction* (`arXiv:2410.22196v1`).

## Main declarations

- **Basis matrix and determinant**: `Papers.arxiv_2410_22196.basisMatrix`,
  `Papers.arxiv_2410_22196.transpose_mul_basisMatrix_apply`,
  `Papers.arxiv_2410_22196.basisDet`, `Papers.arxiv_2410_22196.basisDet_nonneg`,
  `Papers.arxiv_2410_22196.det_transpose_mul_basisMatrix_nonneg`.
- **Gram–Schmidt product formula for the basis determinant**:
  `Papers.arxiv_2410_22196.det_gram_basisMatrix_eq_prod_gsoVec_norm_sq`,
  `Papers.arxiv_2410_22196.basisDet_square_eq_abs_det`,
  `Papers.arxiv_2410_22196.basisDet_square_eq_prod_gsoVec_norm`,
  `Papers.arxiv_2410_22196.basisDet_eq_prod_gsoVec_norm`,
  `Papers.arxiv_2410_22196.basisDet_pos`.
- **Prefix bases and size function**: `Papers.arxiv_2410_22196.prefixBasis`,
  `Papers.arxiv_2410_22196.gsoVec_prefixBasis`, `Papers.arxiv_2410_22196.basisSize`,
  `Papers.arxiv_2410_22196.basisSize_eq_prod_prod_gsoVec_norm_sq`,
  `Papers.arxiv_2410_22196.basisSize_eq_of_gsoVec_eq`,
  `Papers.arxiv_2410_22196.basisSize_pos`,
  `Papers.arxiv_2410_22196.basisSize_colVec_eq_lllPotential`.
- **Gram–Schmidt norm bounds and size upper bound**:
  `Papers.arxiv_2410_22196.norm_gsoVec_le_norm`,
  `Papers.arxiv_2410_22196.gsoVec_swap_norm_sq_le_max`,
  `Papers.arxiv_2410_22196.basisSize_le_max_norm_pow`.
- **Scalar-multiplication equivariance and invariance**:
  `Papers.arxiv_2410_22196.gsoVec_smul`, `Papers.arxiv_2410_22196.gsoMu_smul`,
  `Papers.arxiv_2410_22196.isSizeReduced_smul_iff`,
  `Papers.arxiv_2410_22196.isLovaszReduced_smul_iff`,
  `Papers.arxiv_2410_22196.isDeltaLLLReduced_smul_iff`,
  `Papers.arxiv_2410_22196.basisDet_smul`, `Papers.arxiv_2410_22196.basisSize_smul`.

## Source correspondence

Corresponds to Section 4 of `main.tex` (`arXiv:2410.22196v1`):
- Definition 4.1 (`main.tex:399-404`): `Papers.arxiv_2410_22196.basisMatrix`,
  `Papers.arxiv_2410_22196.basisDet`, `Papers.arxiv_2410_22196.basisDet_nonneg`,
  `Papers.arxiv_2410_22196.det_transpose_mul_basisMatrix_nonneg`.
- Lemma 4.2 (`main.tex:407-470`): `Papers.arxiv_2410_22196.basisDet_square_eq_abs_det`,
  `Papers.arxiv_2410_22196.basisDet_square_eq_prod_gsoVec_norm`.
- Proposition 4.3 (`main.tex:472-517`): `Papers.arxiv_2410_22196.basisDet_eq_prod_gsoVec_norm`,
  `Papers.arxiv_2410_22196.basisDet_pos`.
- Size function `S(B)` (`main.tex:519-540`): `Papers.arxiv_2410_22196.prefixBasis`,
  `Papers.arxiv_2410_22196.basisSize`,
  `Papers.arxiv_2410_22196.basisSize_eq_prod_prod_gsoVec_norm_sq`.
- Lemma 4.7 and size upper bound (`main.tex:581-596`):
  `Papers.arxiv_2410_22196.norm_gsoVec_le_norm`,
  `Papers.arxiv_2410_22196.basisSize_le_max_norm_pow`.
- Lemma 4.8 and scalar-multiplication invariance (`main.tex:612-626`):
  `Papers.arxiv_2410_22196.gsoVec_smul`, `Papers.arxiv_2410_22196.gsoMu_smul`,
  `Papers.arxiv_2410_22196.isDeltaLLLReduced_smul_iff`,
  `Papers.arxiv_2410_22196.basisDet_smul`, `Papers.arxiv_2410_22196.basisSize_smul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_22196

open ZLattice
open scoped Matrix

/-! ## Basis Matrix and Determinant -/

/-- The `k × n` real matrix whose columns are the vectors of an indexed family
`B : Fin n → EuclideanSpace ℝ (Fin k)`. -/
def basisMatrix {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) : Matrix (Fin k) (Fin n) ℝ :=
  Matrix.of fun r j ↦ B j r

/-- Definitional equality unfolding `basisMatrix`. -/
theorem basisMatrix_def {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    basisMatrix B = Matrix.of fun r j ↦ B j r := rfl

/-- Entry `(r, j)` of `basisMatrix B` is the `r`-th coordinate of the `j`-th vector `B j`. -/
@[simp, grind =]
theorem basisMatrix_apply {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) (r : Fin k) (j : Fin n) :
    basisMatrix B r j = B j r := rfl

/-- Entry `(i, j)` of the Gram matrix `(basisMatrix B)ᵀ * basisMatrix B` equals the Euclidean inner
product `⟪B i, B j⟫`. -/
theorem transpose_mul_basisMatrix_apply {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k))
    (i j : Fin n) : ((basisMatrix B)ᵀ * basisMatrix B) i j = inner ℝ (B i) (B j) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, mul_comm]

/-- The determinant `D(B) = √(det(Bᵀ B))` of an indexed family
`B : Fin n → EuclideanSpace ℝ (Fin k)`. -/
noncomputable def basisDet {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) : ℝ :=
  Real.sqrt ((basisMatrix B)ᵀ * basisMatrix B).det

/-- Definitional equality unfolding `basisDet`. -/
theorem basisDet_def {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    basisDet B = Real.sqrt ((basisMatrix B)ᵀ * basisMatrix B).det := rfl

/-- The basis determinant `basisDet B` is always nonnegative. -/
theorem basisDet_nonneg {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) : 0 ≤ basisDet B :=
  Real.sqrt_nonneg _

/-! ## Gram–Schmidt Product Formula for the Basis Determinant -/

/-- For every indexed family `B : Fin n → EuclideanSpace ℝ (Fin k)`, the Gram determinant
`det((basisMatrix B)ᵀ * basisMatrix B)` equals the product of the squared norms of the Gram–Schmidt
orthogonalized vectors `gsoVec B i`. -/
theorem det_gram_basisMatrix_eq_prod_gsoVec_norm_sq {n k : ℕ}
    (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    ((basisMatrix B)ᵀ * basisMatrix B).det = ∏ i : Fin n, ‖gsoVec B i‖ ^ 2 := by
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if i < j then gsoMu B j i else if i = j then 1 else 0
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i ↦ ‖gsoVec B i‖ ^ 2
  have hcol : ∀ j : Fin n, B j = ∑ i : Fin n, R i j • gsoVec B i := fun j ↦ by
    have hIic : ∑ i : Fin n, R i j • gsoVec B i = ∑ i ∈ Finset.Iic j, R i j • gsoVec B i :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have hgt : j < i := not_le.mp (by simpa using hi)
        simp [R, not_lt_of_gt hgt, hgt.ne']).symm
    have hIic_eq : Finset.Iic j = insert j (Finset.Iio j) := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt
    rw [hIic, hIic_eq, Finset.sum_insert (by simp), show R j j = 1 by simp [R], one_smul,
      eq_gsoVec_add_sum B j]
    congr 1
    exact (Finset.sum_congr rfl fun i hi ↦ by simp [R, Finset.mem_Iio.mp hi]).symm
  have hgram : (basisMatrix B)ᵀ * basisMatrix B = Rᵀ * D * R := by
    ext p q
    rw [transpose_mul_basisMatrix_apply, hcol p, hcol q, sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hsum : ∑ i : Fin n, ∑ r : Fin n,
        R i p * (R r q * inner ℝ (gsoVec B i) (gsoVec B r)) =
        ∑ i : Fin n, R i p * (R i q * ‖gsoVec B i‖ ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq]
        · intro r _ hri; rw [gsoVec_orthogonal B hri.symm, mul_zero, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, D, Matrix.diagonal_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hR_det : R.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun i j hji ↦ by
      change j < i at hji; simp [R, not_lt_of_gt hji, hji.ne']]
    exact Finset.prod_eq_one fun i _ ↦ by simp [R]
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hR_det, one_mul, mul_one,
    Matrix.det_diagonal]

/-- The Gram determinant `det((basisMatrix B)ᵀ * basisMatrix B)` is always nonnegative, certifying
that the square root in `basisDet B` acts on a nonnegative real argument. -/
theorem det_transpose_mul_basisMatrix_nonneg {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    0 ≤ ((basisMatrix B)ᵀ * basisMatrix B).det := by
  rw [det_gram_basisMatrix_eq_prod_gsoVec_norm_sq]
  exact Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

/-- When `B : Fin n → EuclideanSpace ℝ (Fin n)` has as many vectors as ambient coordinates,
`basisDet B` equals the absolute value of `det(basisMatrix B)`. -/
theorem basisDet_square_eq_abs_det {n : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin n)) :
    basisDet B = |(basisMatrix B).det| := by
  rw [basisDet_def, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

/-- For a square family `B : Fin n → EuclideanSpace ℝ (Fin n)`, the basis determinant `basisDet B`
equals the product of the norms of its Gram–Schmidt orthogonalized vectors. -/
theorem basisDet_square_eq_prod_gsoVec_norm {n : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin n)) :
    basisDet B = ∏ i : Fin n, ‖gsoVec B i‖ := by
  rw [basisDet_def, det_gram_basisMatrix_eq_prod_gsoVec_norm_sq, Finset.prod_pow,
    Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]

/-- For every indexed family `B : Fin n → EuclideanSpace ℝ (Fin k)` of any ambient dimension `k`,
the basis determinant `basisDet B` equals the product of the norms of its Gram–Schmidt
orthogonalized vectors. -/
theorem basisDet_eq_prod_gsoVec_norm {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    basisDet B = ∏ i : Fin n, ‖gsoVec B i‖ := by
  rw [basisDet_def, det_gram_basisMatrix_eq_prod_gsoVec_norm_sq, Finset.prod_pow,
    Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]

/-- A linearly independent family `B : Fin n → EuclideanSpace ℝ (Fin k)` has strictly positive
basis determinant `0 < basisDet B`. -/
theorem basisDet_pos {n k : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : LinearIndependent ℝ B) : 0 < basisDet B := by
  rw [basisDet_eq_prod_gsoVec_norm]
  exact Finset.prod_pos fun i _ ↦ norm_pos_iff.mpr (gsoVec_ne_zero hB i)

/-! ## Prefix Basis and Size Function -/

/-- The `(i + 1)`-element prefix `(B 0, …, B i)` of an indexed family `B : Fin n → E`. -/
def prefixBasis {n : ℕ} {E : Type*} (B : Fin n → E) (i : Fin n) : Fin (i.1 + 1) → E :=
  fun j ↦ B (Fin.castLE (Nat.succ_le_of_lt i.2) j)

/-- Definitional equality unfolding `prefixBasis`. -/
theorem prefixBasis_def {n : ℕ} {E : Type*} (B : Fin n → E) (i : Fin n) :
    prefixBasis B i = fun j ↦ B (Fin.castLE (Nat.succ_le_of_lt i.2) j) := rfl

/-- Evaluating `prefixBasis B i` at `j` returns `B` at `Fin.castLE _ j`. -/
@[simp, grind =]
theorem prefixBasis_apply {n : ℕ} {E : Type*} (B : Fin n → E) (i : Fin n) (j : Fin (i.1 + 1)) :
    prefixBasis B i j = B (Fin.castLE (Nat.succ_le_of_lt i.2) j) := rfl

/-- Gram–Schmidt orthogonalization commutes with taking prefixes: the `j`-th Gram–Schmidt vector of
`prefixBasis B i` coincides with the corresponding Gram–Schmidt vector of `B`. -/
theorem gsoVec_prefixBasis {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin n → E) (i : Fin n) (j : Fin (i.1 + 1)) :
    gsoVec (prefixBasis B i) j = gsoVec B (Fin.castLE (Nat.succ_le_of_lt i.2) j) := by
  have hi : i.1 + 1 ≤ n := Nat.succ_le_of_lt i.2
  suffices h : ∀ (m : ℕ) (hm : m < i.1 + 1),
      gsoVec (prefixBasis B i) ⟨m, hm⟩ = gsoVec B (Fin.castLE hi ⟨m, hm⟩) from h j.1 j.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rw [gsoVec_eq_sub_sum, gsoVec_eq_sub_sum, prefixBasis_apply]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ Fin.castLE hi r)
      (fun r hr ↦ Finset.mem_Iio.mpr
        (Fin.lt_def.mpr (show r.1 < m from Fin.lt_def.mp (Finset.mem_Iio.mp hr))))
      (fun _ _ _ _ h ↦ Fin.castLE_injective hi h)
      (fun s hs ↦ by
        have hs' : s.1 < m := Fin.lt_def.mp (Finset.mem_Iio.mp hs)
        exact ⟨⟨s.1, lt_trans hs' hm⟩, Finset.mem_Iio.mpr (Fin.lt_def.mpr hs'), Fin.ext rfl⟩)
      (fun r hr ↦ ?_)
    have hrm : r.1 < m := Fin.lt_def.mp (Finset.mem_Iio.mp hr)
    have hr_eq : gsoVec (prefixBasis B i) r = gsoVec B (Fin.castLE hi r) := ih r.1 hrm r.2
    rw [gsoMu_def, gsoMu_def, prefixBasis_apply, hr_eq]

/-- The basis size `S(B) = ∏_{i < n} D(B_0, …, B_i)²` of an indexed family
`B : Fin n → EuclideanSpace ℝ (Fin k)`. -/
noncomputable def basisSize {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∏ i : Fin n, basisDet (prefixBasis B i) ^ 2

/-- Definitional equality unfolding `basisSize`. -/
theorem basisSize_def {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    basisSize B = ∏ i : Fin n, basisDet (prefixBasis B i) ^ 2 := rfl

/-- Double-product expansion of `basisSize B` in terms of the squared norms of the Gram–Schmidt
orthogonalized vectors of `B`. -/
theorem basisSize_eq_prod_prod_gsoVec_norm_sq {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    basisSize B =
      ∏ i : Fin n, ∏ j : Fin (i.1 + 1), ‖gsoVec B (Fin.castLE (Nat.succ_le_of_lt i.2) j)‖ ^ 2 := by
  rw [basisSize_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [basisDet_eq_prod_gsoVec_norm, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [gsoVec_prefixBasis]

/-- Any two families `B, B' : Fin n → EuclideanSpace ℝ (Fin k)` with identical Gram–Schmidt
orthogonalized vectors have equal size `basisSize B' = basisSize B`. -/
theorem basisSize_eq_of_gsoVec_eq {n k : ℕ} {B B' : Fin n → EuclideanSpace ℝ (Fin k)}
    (h : gsoVec B' = gsoVec B) : basisSize B' = basisSize B := by
  rw [basisSize_eq_prod_prod_gsoVec_norm_sq, basisSize_eq_prod_prod_gsoVec_norm_sq, h]

/-- A linearly independent family `B : Fin n → EuclideanSpace ℝ (Fin k)` has strictly positive
basis size `0 < basisSize B`. -/
theorem basisSize_pos {n k : ℕ} {B : Fin n → EuclideanSpace ℝ (Fin k)}
    (hB : LinearIndependent ℝ B) : 0 < basisSize B := by
  rw [basisSize_eq_prod_prod_gsoVec_norm_sq]
  exact Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ gsoVec_norm_sq_pos hB _

/-- For an integer matrix `M : Matrix (Fin k) (Fin n) ℤ` with linearly independent columns, the
real-valued size `basisSize M.colVec` equals the natural-number LLL potential `M.lllPotential`. -/
theorem basisSize_colVec_eq_lllPotential {n k : ℕ}
    (M : Matrix (Fin k) (Fin n) ℤ) (hM : LinearIndependent ℝ M.colVec) :
    basisSize M.colVec = (M.lllPotential : ℝ) := by
  change basisSize M.colVec =
    ((∏ i : Fin n, (M.gramPrefix (i.1 + 1) (Nat.succ_le_of_lt i.2)).det.toNat : ℕ) : ℝ)
  rw [basisSize_eq_prod_prod_gsoVec_norm_sq, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hdet := M.det_gramPrefix_eq_prod_gsoVec_norm_sq (i.1 + 1) (Nat.succ_le_of_lt i.2)
  have hpos : (0 : ℝ) < ((M.gramPrefix (i.1 + 1) (Nat.succ_le_of_lt i.2)).det : ℝ) := by
    rw [hdet]
    exact Finset.prod_pos fun _ _ ↦ gsoVec_norm_sq_pos hM _
  rw [← hdet]
  exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast hpos.le)).symm

/-! ## Gram–Schmidt Norm Bounds and Size Upper Bound -/

/-- Every Gram–Schmidt orthogonalized vector `gsoVec B i` has norm at most the norm of the
corresponding input vector `B i`. -/
theorem norm_gsoVec_le_norm {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin d → E) (i : Fin d) : ‖gsoVec B i‖ ≤ ‖B i‖ := by
  have horth : inner ℝ (gsoVec B i) (∑ j ∈ Finset.Iio i, gsoMu B i j • gsoVec B j) = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_right, gsoVec_orthogonal B (Finset.mem_Iio.mp hj).ne', mul_zero]
  have hsq : ‖gsoVec B i‖ ^ 2 ≤ ‖B i‖ ^ 2 := by
    conv_rhs => rw [eq_gsoVec_add_sum B i]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma gsoVec_eq_of_image_Iio_eq {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B B' : Fin d → E} {r : Fin d}
    (himg : B' '' Set.Iio r = B '' Set.Iio r) (hr : B' r = B r) :
    gsoVec B' r = gsoVec B r := by
  have hspan_gso : ∀ b : Fin d → E,
      Submodule.span ℝ (gsoVec b '' Set.Iio r) = Submodule.span ℝ (b '' Set.Iio r) := fun b ↦ by
    rw [show gsoVec b = InnerProductSpace.gramSchmidt ℝ b from funext (gsoVec_def b)]
    exact InnerProductSpace.span_gramSchmidt_Iio ℝ b r
  have hsub : ∀ b : Fin d → E, b r - gsoVec b r ∈ Submodule.span ℝ (b '' Set.Iio r) := fun b ↦ by
    rw [← hspan_gso b, show b r - gsoVec b r = ∑ j ∈ Finset.Iio r, gsoMu b r j • gsoVec b j by
      rw [eq_gsoVec_add_sum b r, add_sub_cancel_left]]
    exact Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have hspan : Submodule.span ℝ (B' '' Set.Iio r) = Submodule.span ℝ (B '' Set.Iio r) := by
    rw [himg]
  have hmem : gsoVec B r - gsoVec B' r ∈ Submodule.span ℝ (B '' Set.Iio r) := by
    rw [show gsoVec B r - gsoVec B' r = (B' r - gsoVec B' r) - (B r - gsoVec B r) by rw [hr]; abel]
    exact Submodule.sub_mem _ (hspan ▸ hsub B') (hsub B)
  have horth : ∀ {b : Fin d → E} {w : E},
      w ∈ Submodule.span ℝ (b '' Set.Iio r) → inner ℝ w (gsoVec b r) = 0 := by
    intro b w hw
    rw [← hspan_gso b] at hw
    induction hw using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨j, hj, rfl⟩; exact gsoVec_orthogonal b hj.ne
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
  have hzero : inner ℝ (gsoVec B r - gsoVec B' r) (gsoVec B r - gsoVec B' r) = 0 := by
    rw [inner_sub_right, horth hmem, horth (hspan.symm ▸ hmem), sub_self]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hzero)).symm

/-- When the Lovász ordering condition fails at an adjacent pair `(k, k + 1)` with parameter
`δ ≤ 1`, swapping `B k` and `B (k + 1)` never increases any squared Gram–Schmidt norm above
`max (‖gsoVec B r‖²) (‖gsoVec B k‖²)`. -/
theorem gsoVec_swap_norm_sq_le_max {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Fin d → E} (hB : LinearIndependent ℝ B)
    {δ : ℝ} (hδ : δ ≤ 1) {k : Fin d} (hk : k.1 + 1 < d)
    (hfail : ‖gsoVec B ⟨k.1 + 1, hk⟩‖ ^ 2 < (δ - gsoMu B ⟨k.1 + 1, hk⟩ k ^ 2) * ‖gsoVec B k‖ ^ 2)
    (r : Fin d) :
    ‖gsoVec (B ∘ Equiv.swap k ⟨k.1 + 1, hk⟩) r‖ ^ 2 ≤
      max (‖gsoVec B r‖ ^ 2) (‖gsoVec B k‖ ^ 2) := by
  let k₁ : Fin d := ⟨k.1 + 1, hk⟩
  let σ := Equiv.swap k k₁
  by_cases hrk : r = k
  · subst hrk
    have hlt : ‖gsoVec (B ∘ σ) r‖ ^ 2 < ‖gsoVec B r‖ ^ 2 := by
      rw [gsoVec_swap_norm_sq_left B hk]
      have h1 : δ * ‖gsoVec B r‖ ^ 2 ≤ 1 * ‖gsoVec B r‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
      linarith
    exact le_max_of_le_left hlt.le
  · by_cases hrk1 : r = k₁
    · subst hrk1
      have hpos : 0 < ‖gsoVec (B ∘ σ) k‖ ^ 2 :=
        gsoVec_norm_sq_pos (hB.comp _ σ.injective) k
      have hge : ‖gsoVec B k₁‖ ^ 2 ≤ ‖gsoVec (B ∘ σ) k‖ ^ 2 := by
        rw [gsoVec_swap_norm_sq_left B hk]
        exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hprod := gsoVec_swap_prod_norm_sq B hk hB
      have hmul : ‖gsoVec (B ∘ σ) k‖ ^ 2 * ‖gsoVec (B ∘ σ) k₁‖ ^ 2 ≤
          ‖gsoVec (B ∘ σ) k‖ ^ 2 * ‖gsoVec B k‖ ^ 2 := by
        calc ‖gsoVec (B ∘ σ) k‖ ^ 2 * ‖gsoVec (B ∘ σ) k₁‖ ^ 2
            = ‖gsoVec B k‖ ^ 2 * ‖gsoVec B k₁‖ ^ 2 := hprod
          _ ≤ ‖gsoVec B k‖ ^ 2 * ‖gsoVec (B ∘ σ) k‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hge (sq_nonneg _)
          _ = ‖gsoVec (B ∘ σ) k‖ ^ 2 * ‖gsoVec B k‖ ^ 2 := mul_comm _ _
      exact le_max_of_le_right (le_of_mul_le_mul_left hmul hpos)
    · have hmem : ∀ j : Fin d, j < r → σ j < r := fun j hj ↦ by
        by_cases hjk : j = k
        · subst hjk
          have hne : r.1 ≠ j.1 + 1 := fun h ↦ hrk1 (Fin.ext h)
          have hjr : j.1 < r.1 := hj
          dsimp only [σ, k₁]
          rw [Equiv.swap_apply_left, Fin.lt_def]
          change j.1 + 1 < r.1
          omega
        · by_cases hjk1 : j = k₁
          · subst hjk1
            have hjr : k.1 + 1 < r.1 := hj
            dsimp only [σ]
            rw [Equiv.swap_apply_right, Fin.lt_def]
            omega
          · dsimp only [σ]
            rw [Equiv.swap_apply_of_ne_of_ne hjk hjk1]
            exact hj
      have heq : gsoVec (B ∘ σ) r = gsoVec B r := by
        refine gsoVec_eq_of_image_Iio_eq (Set.Subset.antisymm ?_ ?_) (show B (σ r) = B r by
          dsimp only [σ]; rw [Equiv.swap_apply_of_ne_of_ne hrk hrk1])
        · rintro _ ⟨j, hj, rfl⟩
          exact ⟨σ j, hmem j hj, rfl⟩
        · rintro _ ⟨j, hj, rfl⟩
          exact ⟨σ j, hmem j hj, by dsimp only [Function.comp, σ]; rw [Equiv.swap_apply_self]⟩
      rw [heq]
      exact le_max_left _ _

private lemma sum_two_mul_succ (n : ℕ) : ∑ i : Fin n, 2 * (i.1 + 1) = n ^ 2 + n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- For any nonempty indexed family `B : Fin n → EuclideanSpace ℝ (Fin k)` (`0 < n`), the size
`basisSize B` is bounded above by `(max_{j < n} ‖B j‖) ^ (n² + n)`. -/
theorem basisSize_le_max_norm_pow {n k : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin k)) (hn : 0 < n) :
    basisSize B ≤
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun j ↦ ‖B j‖) ^ (n ^ 2 + n) := by
  let hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let M : ℝ := Finset.univ.sup' hne fun j ↦ ‖B j‖
  rw [basisSize_eq_prod_prod_gsoVec_norm_sq, ← sum_two_mul_succ n, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) fun i _ ↦ ?_
  calc ∏ j : Fin (i.1 + 1), ‖gsoVec B (Fin.castLE (Nat.succ_le_of_lt i.2) j)‖ ^ 2
      ≤ ∏ _j : Fin (i.1 + 1), M ^ 2 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun j _ ↦ by
          have hle : ‖gsoVec B (Fin.castLE (Nat.succ_le_of_lt i.2) j)‖ ≤ M :=
            (norm_gsoVec_le_norm B _).trans (Finset.le_sup' (fun r ↦ ‖B r‖) (Finset.mem_univ _))
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (M ^ 2) ^ (i.1 + 1) := by rw [Finset.prod_const, Finset.card_fin]
    _ = M ^ (2 * (i.1 + 1)) := by rw [← pow_mul]

/-! ## Scalar Multiplication Equivariance and Invariance -/

private lemma inner_smul_div_norm_smul_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℝ} (hc : c ≠ 0) (u v : E) :
    inner ℝ (c • u) (c • v) / ‖c • v‖ ^ 2 = inner ℝ u v / ‖v‖ ^ 2 := by
  rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- Gram–Schmidt orthogonalization is homogeneous of degree `1` under real scalar multiplication:
`gsoVec (c • B) = c • gsoVec B`. -/
theorem gsoVec_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (B : Fin d → E) : gsoVec (c • B) = c • gsoVec B := by
  by_cases hc : c = 0
  · subst hc
    ext i
    simp only [zero_smul, Pi.zero_apply, gsoVec_def, InnerProductSpace.gramSchmidt_zero]
  · suffices h : ∀ (m : ℕ) (hm : m < d), gsoVec (c • B) ⟨m, hm⟩ = c • gsoVec B ⟨m, hm⟩ by
      ext i; exact h i.1 i.2
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let i : Fin d := ⟨m, hm⟩
      rw [gsoVec_eq_sub_sum (c • B) i, gsoVec_eq_sub_sum B i, smul_sub, Finset.smul_sum,
        Pi.smul_apply]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_eq : gsoVec (c • B) j = c • gsoVec B j :=
        ih j.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hj)) j.2
      rw [gsoMu_def, gsoMu_def, Pi.smul_apply, hj_eq, inner_smul_div_norm_smul_sq hc,
        smul_comm]

/-- Nonzero scalar multiplication leaves all Gram–Schmidt projection coefficients invariant:
`gsoMu (c • B) i j = gsoMu B i j` for `c ≠ 0`. -/
theorem gsoMu_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (B : Fin d → E) (i j : Fin d) :
    gsoMu (c • B) i j = gsoMu B i j := by
  rw [gsoMu_def, gsoMu_def, gsoVec_smul, Pi.smul_apply, Pi.smul_apply]
  exact inner_smul_div_norm_smul_sq hc (B i) (gsoVec B j)

/-- Size reduction is invariant under nonzero real scalar multiplication. -/
theorem isSizeReduced_smul_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (B : Fin d → E) :
    IsSizeReduced (c • B) ↔ IsSizeReduced B := by
  simp only [isSizeReduced_iff, gsoMu_smul hc]

/-- Lovász reduction with parameter `δ` is invariant under nonzero real scalar multiplication. -/
theorem isLovaszReduced_smul_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (B : Fin d → E) :
    IsLovaszReduced δ (c • B) ↔ IsLovaszReduced δ B := by
  rw [isLovaszReduced_iff, isLovaszReduced_iff, isSizeReduced_smul_iff hc]
  refine and_congr_right' (forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_)
  rw [gsoMu_smul hc, gsoVec_smul]
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [show (δ - gsoMu B ⟨i.1 + 1, hi⟩ i ^ 2) * (c ^ 2 * ‖gsoVec B i‖ ^ 2) =
      c ^ 2 * ((δ - gsoMu B ⟨i.1 + 1, hi⟩ i ^ 2) * ‖gsoVec B i‖ ^ 2) by ring]
  exact mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hc)

/-- `δ`-LLL reduction is invariant under nonzero real scalar multiplication. -/
theorem isDeltaLLLReduced_smul_iff {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : c ≠ 0) (δ : ℝ) (B : Fin d → E) :
    IsDeltaLLLReduced δ (c • B) ↔ IsDeltaLLLReduced δ B := by
  rw [isDeltaLLLReduced_iff, isDeltaLLLReduced_iff, isLovaszReduced_smul_iff hc]

/-- Scaling a family `B : Fin n → EuclideanSpace ℝ (Fin k)` by `c ≥ 0` scales its determinant
`basisDet` by `c ^ n`. -/
theorem basisDet_smul {n k : ℕ} {c : ℝ} (hc : 0 ≤ c) (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    basisDet (c • B) = c ^ n * basisDet B := by
  rw [basisDet_eq_prod_gsoVec_norm, basisDet_eq_prod_gsoVec_norm, gsoVec_smul]
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

/-- Scaling a family `B : Fin n → EuclideanSpace ℝ (Fin k)` by `c ≥ 0` scales its prefix-determinant
size `basisSize` by `c ^ (n² + n)`. -/
theorem basisSize_smul {n k : ℕ} {c : ℝ} (hc : 0 ≤ c) (B : Fin n → EuclideanSpace ℝ (Fin k)) :
    basisSize (c • B) = c ^ (n ^ 2 + n) * basisSize B := by
  rw [basisSize_def, basisSize_def]
  have hprod : ∏ i : Fin n, basisDet (prefixBasis (c • B) i) ^ 2 =
      ∏ i : Fin n, (c ^ (2 * (i.1 + 1)) * basisDet (prefixBasis B i) ^ 2) :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hp : prefixBasis (c • B) i = c • prefixBasis B i := rfl
      rw [hp, basisDet_smul hc, mul_pow, ← pow_mul, mul_comm (i.1 + 1) 2]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_two_mul_succ]

end Papers.arxiv_2410_22196
